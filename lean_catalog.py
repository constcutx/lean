#!/usr/bin/env python3.10
# -*- coding: utf-8 -*-
"""lean_catalog.py — каталогизатор деклараций Lean-библиотеки ath/lean.

Назначение
----------
Сканирует все ``*.lean`` в ``ath/lean/`` (кроме ``lakefile.lean`` — это конфиг
сборки lake, а не математика; служебная директория ``.lake`` не содержит
``*.lean`` в корне задачи) и извлекает объявления видов
``theorem | lemma | def | abbrev | structure | instance | class | inductive``
с полным (namespace-квалифицированным) именем, типом (сигнатурой до ``:=`` /
тела по образцу) и номером строки.

Считает декларации: по файлам, суммарно, по смысловым группам.
Генерирует два артефакта:

  * ``ath/docs/final/lean_catalog.md``        — красивый каталог по группам;
  * ``ath/lean/lean_declarations_full.md``    — полный индекс деклараций.

Метод
-----
* Комментарии Lean (``--`` до конца строки, вложенные ``/- ... -/``, включая
  doc-комментарии ``/--`` и ``/-!``) вырезаются ДО анализа; нумерация строк
  при этом сохраняется. Функция ``strip_lean_comments`` адаптирована из
  ``ath/lean/sorry_audit.py`` (проверенный инструмент проекта).
* namespace-контекст — стек: ``namespace X`` кладётся, ``section`` тоже
  (секции не добавляют префикс, но их надо снимать по ``end``), ``end`` /
  ``end X`` снимает верхний/найденный уровень.
* Тип декларации собирается из остатка строки после имени и последующих строк
  (до 12) вплоть до ``:=`` (или ``where`` для структур/инстансов, или до
  тела по образцу ``| ...``); пробелы схлопываются, длина ограничивается
  в индексе.
* Группа файла — по правилам RULES (эвристика по имени файла + уточнения по
  первым строкам для нескольких файлов; см. ``--dump-groups``).
* rc (компиляция) — самый свежий из реестров проекта, где файл упомянут
  (RC_SOURCES), иначе маркер ``rc = 0`` в головных комментариях файла.
* Аудит ``sorry / admit / axiom / native_decide`` — подсчёт по ОЧИЩЕННОМУ от
  комментариев коду (строгий метод; слова в пояснениях не считаются).

Запуск (cwd любой):
    python3.10 ath/lean/lean_catalog.py                  # артефакты + сводка
    python3.10 ath/lean/lean_catalog.py --dump-groups    # + раскладка по группам
    python3.10 ath/lean/lean_catalog.py --quiet          # без печати таблиц
"""
import collections
import datetime
import glob
import json
import os
import re
import sys

ATH = os.path.dirname(os.path.abspath(__file__))          # .../ath/lean
ROOT = os.path.dirname(ATH)                               # .../ath
DOCS_FINAL = os.path.join(ROOT, 'docs', 'final')
OUT_CATALOG = os.path.join(DOCS_FINAL, 'lean_catalog.md')
OUT_FULL = os.path.join(ATH, 'lean_declarations_full.md')

SKIP_FILES = {'lakefile.lean'}          # конфиг lake, не библиотека
DECL_KINDS = ('theorem', 'lemma', 'def', 'abbrev',
              'structure', 'instance', 'class', 'inductive')


# --------------------------------------------------------------------------
# 1. Комментарии
# --------------------------------------------------------------------------
def strip_lean_comments(text):
    """Вырезает комментарии Lean, сохраняя нумерацию строк (адаптировано из sorry_audit.py).

    Поддерживаются: ``--`` до конца строки; блочные ``/- ... -/``, в том числе
    вложенные, doc ``/-- ... -/`` и ``/-! ... -/``; строки сохраняются (пустые либо
    с пробелами вместо вырезанного фрагмента).
    """
    out = []
    i, n = 0, len(text)
    in_block = False
    while i < n:
        c = text[i]
        if in_block:
            if c == '-' and i + 1 < n and text[i + 1] == '/':
                in_block = False
                out.append('  ')
                i += 2
            elif c == '/' and i + 1 < n and text[i + 1] == '-':
                depth = 1
                j = i + 2
                while j < n and depth > 0:
                    if text[j] == '/' and j + 1 < n and text[j + 1] == '-':
                        depth += 1
                        j += 2
                    elif text[j] == '-' and j + 1 < n and text[j + 1] == '/':
                        depth -= 1
                        j += 2
                    else:
                        j += 1
                out.append(' ' * (j - i))
                i = j
            else:
                out.append('\n' if c == '\n' else ' ')
                i += 1
        else:
            if c == '-' and i + 1 < n and text[i + 1] == '-':
                while i < n and text[i] != '\n':
                    i += 1
            elif c == '/' and i + 1 < n and text[i + 1] == '-':
                in_block = True
                out.append(' ')
                i += 2
            else:
                out.append(c)
                i += 1
    return ''.join(out)


# --------------------------------------------------------------------------
# 2. Парсер деклараций
# --------------------------------------------------------------------------
DECL_RE = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:noncomputable|private|protected|scoped|local|unsafe|partial)\s+)*'
    r'(theorem|lemma|def|abbrev|structure|instance|class|inductive)\b(.*)$')
NS_RE = re.compile(r'^\s*namespace\s+(\S+)')
SEC_RE = re.compile(r'^\s*section(?:\s+(\S+))?\s*$')
END_RE = re.compile(r'^\s*end(?:\s+(\S+))?\s*$')
# начало НОВОГО смыслового блока — прерывает сбор типа
STOPSIG = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:noncomputable|private|protected|scoped|local|unsafe|partial)\s+)*'
    r'(?:namespace|section|end|theorem|lemma|def|abbrev|structure|instance|class|'
    r'inductive|example|open|variable|attribute|local|scoped|#)\b')
NAME_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.!?]*)")


def parse_name(rest):
    """Имя после ключевого слова. Для анонимных instance возвращает '(anon)'."""
    s = rest.lstrip()
    if not s or s[0] in ':{[(':
        return '(anon)', s
    m = NAME_RE.match(s)
    if m:
        return m.group(1), s[m.end():]
    # unicode-имя или нестандарт: берём первый токен до пробела/скобки
    m2 = re.match(r"^([^\s:(\[{]+)", s)
    if m2:
        return m2.group(1).rstrip(':'), s[m2.end():]
    return '(anon)', s


def extract_type(lines, i, rest_after_name, kind, cap=12):
    """Собирает тип декларации на строке i (0-based).

    Склеивает остаток строки и до `cap` следующих строк, пока не встретит
    ``:=`` (тело), ``where`` (для структур/инстансов) или начало тела по
    образцу (строка, начинающаяся с ``|``), либо новый смысловой блок.
    """
    pieces = [rest_after_name]
    joined = rest_after_name
    for j in range(i + 1, min(i + 1 + cap, len(lines))):
        nxt = lines[j]
        if STOPSIG.match(nxt) or nxt.lstrip().startswith('|'):
            break
        pieces.append(nxt)
        joined = ' '.join(pieces)
        if ':=' in joined:
            break
        if kind in ('structure', 'class', 'instance') and re.search(r'\bwhere\b', joined):
            break
    joined = ' '.join(pieces)
    cut = joined.find(':=')
    if cut >= 0:
        joined = joined[:cut]
    elif kind in ('structure', 'class', 'instance'):
        m = re.search(r'\bwhere\b', joined)
        if m:
            joined = joined[:m.start()]
    typ = re.sub(r'\s+', ' ', joined).strip()
    if typ.startswith(': '):
        typ = typ[2:]
    elif typ.startswith(':'):
        typ = typ[1:].lstrip()
    return typ


def parse_lean_file(path):
    """Разбирает один .lean: декларации, namespace'ы, аудит-счётчики."""
    raw = open(path, encoding='utf-8', errors='replace').read()
    code = strip_lean_comments(raw)
    lines = code.split('\n')

    decls = []
    ns_stack = []          # [('ns'|'sec', имя)]
    ns_seen = []

    for i, line in enumerate(lines):
        m_end = END_RE.match(line)
        if m_end:
            name = m_end.group(1)
            if ns_stack:
                if name:
                    hit = None
                    for k in range(len(ns_stack) - 1, -1, -1):
                        if ns_stack[k][1] == name:
                            hit = k
                            break
                    if hit is not None:
                        del ns_stack[hit:]
                    else:
                        ns_stack.pop()
                else:
                    ns_stack.pop()
            continue
        m_ns = NS_RE.match(line)
        if m_ns:
            ns_stack.append(('ns', m_ns.group(1)))
            ns_seen.append(ns_stack[-1][1])
            continue
        m_sec = SEC_RE.match(line)
        if m_sec:
            ns_stack.append(('sec', m_sec.group(1) or ''))
            continue
        m = DECL_RE.match(line)
        if not m:
            continue
        kind, rest = m.group(1), m.group(2)
        name, after = parse_name(rest)
        typ = extract_type(lines, i, after, kind)
        prefix = [nm for tag, nm in ns_stack if tag == 'ns']
        full = '.'.join(prefix + [name]) if prefix else name
        decls.append({'line': i + 1, 'kind': kind, 'name': name,
                      'full': full, 'type': typ})

    counters = {
        'sorry': len(re.findall(r'\bsorry\b', code)),
        'admit': len(re.findall(r'\badmit\b', code)),
        'axiom': len(re.findall(r'\baxiom\b', code)),            # слово axiom (не axioms)
        'axiom_decl': len(re.findall(r'^\s*axiom\b', code, re.M)),  # объявление axiom
        'axioms_ref': len(re.findall(r'#print\s+axioms', code)),    # ссылки #print axioms
        'native_decide': len(re.findall(r'\bnative_decide\b', code)),
    }
    return {
        'file': os.path.basename(path),
        'path': path,
        'lines': raw.count('\n') + 1,
        'namespaces': ns_seen,
        'decls': decls,
        'counters': counters,
    }


# --------------------------------------------------------------------------
# 3. Группы (RULES): упорядочены — первое совпадение выигрывает
# --------------------------------------------------------------------------
# (группа, [(человекочитаемый шаблон, скомпилированный regex), ...], примечание)
GROUP_RULES = [
    ('Пробы', [('probe_ax*', re.compile(r'^probe_ax'))], 'kernel-сертификаты волн'),
    ('Зигмонди', [('zsigmondy*', re.compile(r'^zsigmondy')),
                  ('witness_more', re.compile(r'^witness_more$')),
                  ('x_alt_half*', re.compile(r'^x_alt_half')),
                  ('analytic_special7', re.compile(r'^analytic_special7$'))],
     'зигмонди-база-10, LTE-ядро, полушаг'),
    ('DFT-3 и числа классов', [('x_alt*', re.compile(r'^x_alt')),
                               ('conv_*', re.compile(r'^conv_')),
                               ('param_*', re.compile(r'^param_')),
                               ('k5p_*', re.compile(r'^k5p_')),
                               ('k2p_*', re.compile(r'^k2p_')),
                               ('dirichlet*', re.compile(r'^dirichlet')),
                               ('witness*', re.compile(r'^witness')),
                               ('x_13z*', re.compile(r'^x_13z')),
                               ('digits_rests', re.compile(r'^digits_rests$')),
                               ('dft3_base2', re.compile(r'^dft3_base2$'))],
     'X_{T/2}, h−-конвейеры, числа классов (K7/K11/K19/K23, p23)'),
    ('Суммы: Dedekind/BHK/Maillet', [('dedekind*', re.compile(r'^dedekind')),
                                     ('bkh*', re.compile(r'^bkh')),
                                     ('maillet*', re.compile(r'^maillet'))],
     'дзета Дедекинда, BHK-формула, Майе'),
    ('Гаусс/CRT/Rudnick', [('octal_spike', re.compile(r'^octal_spike$')),
                           ('quad_generic', re.compile(r'^quad_generic$')),
                           ('rudnick_fq', re.compile(r'^rudnick_fq$')),
                           ('theorem_12*', re.compile(r'^theorem_12')),
                           ('gauss*', re.compile(r'^gauss'))],
     'знак гауссовых сумм, CRT, F_q[x]-разряды'),
    ('Окталь/δ-суммы', [('octal*', re.compile(r'^octal')),
                        ('giri_octal', re.compile(r'^giri_octal$'))],
     'взвешенные δ-суммы восьмеричных классов'),
    ('Variance/распределение', [('variance*', re.compile(r'^variance'))],
     'дисперсия/распределение'),
    ('Survey/Girstmair', [('giri_*', re.compile(r'^giri_')),
                          ('alt2015*', re.compile(r'^alt2015'))],
     'обзоры Герстмайра (1982/1997/2025)'),
    ('Цифры F1/F1x', [('f1_*', re.compile(r'^f1_')),
                      ('f2_*', re.compile(r'^f2_')),
                      ('first_full_digit', re.compile(r'^first_full_digit$')),
                      ('free_digits', re.compile(r'^free_digits$'))],
     'цифра P, свободные цифры (пул F1/F2)'),
    ('Рептенды', [('reptend*', re.compile(r'^reptend')),
                  ('nth*', re.compile(r'^nth'))],
     'n-е рептенды'),
    ('Бинарные/суммы цифр', [('binary*', re.compile(r'^binary')),
                            ('sum_digits*', re.compile(r'^sum_digits'))],
     'бинарные циклические числа и суммы цифр'),
    ('Анализ: Лежандр/вейвлеты', [('legendre*', re.compile(r'^legendre')),
                                 ('wavelet*', re.compile(r'^wavelet'))],
     'преобразование Лежандра, Хаар/CWT, Моро—Фенхель'),
    ('Прочее/инфра', [('все оставшиеся', re.compile(r'.*'))],
     'midy*, cyclic_*, orbit*, coeff_identity*, аналитические конвейеры, инфра'),
]


def classify(fname):
    module = fname[:-5] if fname.endswith('.lean') else fname
    for group, pats, _ in GROUP_RULES:
        for _disp, rx in pats:
            if rx.search(module):
                return group
    return 'Прочее/инфра'


# --------------------------------------------------------------------------
# 4. Реестр rc (самый свежий источник выигрывает)
# --------------------------------------------------------------------------
def _parse_md_generic(path, known):
    """Строки ``... X.lean | ... | 0/1 | ...``: rc — первая ячейка 0/1 после имени."""
    res = {}
    try:
        text = open(path, encoding='utf-8', errors='replace').read()
    except OSError:
        return res
    for line in text.split('\n'):
        if '.lean' not in line or '|' not in line:
            continue
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        for i, c in enumerate(cells):
            if re.fullmatch(r'[A-Za-z0-9_]+\.lean', c) and c[:-5] in known:
                for c2 in cells[i + 1:i + 6]:
                    if c2 in ('0', '1'):
                        res[c] = int(c2)
                        break
                break
    return res


def _parse_md_bare(path, known):
    """Строки ``module|0|время|`` (модуль без .lean)."""
    res = {}
    try:
        text = open(path, encoding='utf-8', errors='replace').read()
    except OSError:
        return res
    for line in text.split('\n'):
        m = re.match(r'^([A-Za-z0-9_]+)\|([01])\|', line.strip())
        if m and m.group(1) in known:
            res[m.group(1) + '.lean'] = int(m.group(2))
    return res


def _parse_md_replay(path, known):
    """``| N | module | 0 | sec |`` и ``| module | 0 | sec |`` (модуль без .lean)."""
    res = {}
    try:
        text = open(path, encoding='utf-8', errors='replace').read()
    except OSError:
        return res
    for line in text.split('\n'):
        if '|' not in line:
            continue
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) >= 3 and cells[0].isdigit() and cells[1] in known and cells[2] in ('0', '1'):
            res[cells[1] + '.lean'] = int(cells[2])
        elif len(cells) >= 2 and cells[0] in known and cells[1] in ('0', '1'):
            res[cells[0] + '.lean'] = int(cells[1])
    return res


def _parse_md_waves(path, known):
    """Таблица с колонкой-заголовком rc=0: все перечисленные файлы rc=0."""
    res = {}
    try:
        text = open(path, encoding='utf-8', errors='replace').read()
    except OSError:
        return res
    for line in text.split('\n'):
        m = re.match(r'^\s*\|\s*([A-Za-z0-9_]+\.lean)\s*\|', line)
        if m and m.group(1)[:-5] in known:
            res[m.group(1)] = 0
    return res


def _parse_lstatus(path, known):
    """LEAN_STATUS.md §1: ``| file.lean | namespace | что доказывает | rc (время) |``."""
    res = {}
    try:
        text = open(path, encoding='utf-8', errors='replace').read()
    except OSError:
        return res
    for line in text.split('\n'):
        if '.lean' not in line or '|' not in line:
            continue
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if not cells or not re.fullmatch(r'[A-Za-z0-9_]+\.lean', cells[0]):
            continue
        if cells[0][:-5] not in known:
            continue
        for cand in reversed(cells[1:]):
            m = re.match(r'^(\d+)\b', cand)
            if m:
                res[cells[0]] = int(m.group(1))
                break
    return res


def _parse_json(path, known):
    res = {}
    try:
        data = json.load(open(path, encoding='utf-8'))
    except (OSError, ValueError):
        return res
    if isinstance(data, list):
        for e in data:
            if isinstance(e, dict) and e.get('file') and e.get('rc') is not None:
                f = e['file'] if e['file'].endswith('.lean') else e['file'] + '.lean'
                if f[:-5] in known:
                    try:
                        res[f] = int(e['rc'])
                    except (TypeError, ValueError):
                        pass
    return res


# порядок: от свежих к старым
RC_SOURCES = [
    ('W59/60',  'ath/docs/WAVES59_60_STATUS.md',          _parse_md_waves),
    ('LSTATUS', 'ath/lean/LEAN_STATUS.md',                _parse_lstatus),
    ('RESTORE', 'ath/docs/RESTORE_VERIFICATION_20260912.md', _parse_md_generic),
    ('REPLAY10', 'ath/docs/COMPILE_FULL_REPLAY_20260910.md', _parse_md_generic),
    ('REPL10b', 'ath/docs/COMPILE_REPLAY_FINAL_20260910.md', _parse_md_replay),
    ('CHK09',   'ath/docs/COMPILE_CHECK_20260909.md',     _parse_md_generic),
    ('MAIN09',  'ath/docs/COMPILE_CHECK_MAIN_20260909.md', _parse_md_bare),
    ('FINAL',   'ath/lean/FINAL_STATUS.md',               _parse_md_generic),
    ('PM08',    'ath/docs/COMPILE_POSTMERGE.md',          _parse_md_generic),
    ('M1json',  'ath/lean/compile_final.json',            _parse_json),
    ('cbjson',  'ath/lean/compile_results.json',          _parse_json),
    ('CS2',     'ath/lean/COMPILE_STATUS2.md',            _parse_md_generic),
    ('CS1',     'ath/lean/COMPILE_STATUS.md',             _parse_md_generic),
]


PROJ = os.path.dirname(ROOT)          # корень проекта (/home/cc/src/wmw)


def build_rc_registry(lean_files):
    """file -> {'rc': int, 'tag': str, 'n0': int} + диагностика по источникам.

    Приоритет: сначала «прогонные» источники компиляций (COMPILE_*-отчёты и json),
    затем справочные (LEAN_STATUS §1, COMPILE_STATUS*). Внутри каждого эшелона —
    от свежих к старым. n0 — сколько источников (всех) дают rc=0.
    """
    known = {f[:-5] for f in lean_files}
    regs = []
    diag = []
    for tag, rel, fn in RC_SOURCES:
        d = fn(os.path.join(PROJ, rel), known)
        regs.append((tag, d))
        diag.append((tag, len(d)))
    secondary = {'LSTATUS', 'CS2', 'CS1'}
    primary = [(t, d) for t, d in regs if t not in secondary]
    rest = [(t, d) for t, d in regs if t in secondary]
    out = {}
    for f in lean_files:
        n0 = sum(1 for _tag, d in regs if d.get(f) == 0)
        pick = None
        for tag, d in primary + rest:
            if f in d:
                pick = (tag, d[f])
                break
        if pick is None:
            continue
        out[f] = {'rc': pick[1], 'tag': pick[0], 'n0': n0}
    return out, diag


def header_rc(path):
    """Маркер ``rc = 0`` в первых 150 строках (головные комментарии)."""
    try:
        with open(path, encoding='utf-8', errors='replace') as fh:
            head = ''.join([next(fh, '') for _ in range(150)])
    except OSError:
        return None
    m = re.search(r'\brc\s*[:=]\s*(\d)\b', head)
    return int(m.group(1)) if m else None


# --------------------------------------------------------------------------
# 5. Ключевые имена (эвристика для каталога)
# --------------------------------------------------------------------------
KEY_KEYWORDS = [
    ('main', 3.0), ('master', 3.0), ('ultimate', 3.0), ('final', 2.5),
    ('goal', 2.0), ('classification', 2.0), ('involution', 2.0),
    ('classNumber', 2.0), ('hminus', 2.0), ('zsigmondy', 2.0),
    ('reptend', 1.8), ('spike', 1.8), ('closed', 1.5), ('exists', 1.5),
    ('formula', 1.5), ('full', 1.5), ('bridge', 1.0), ('theorem', 1.0),
    ('_eq', 0.7), ('iff', 0.7), ('sum', 0.6), ('digit', 0.6),
]
KEY_BAD = ('aux', 'helper', 'tmp', 'test', 'scratch', 'debug', 'dummy', '_pre', 'stub')
KIND_W = {'theorem': 4.0, 'lemma': 3.0, 'structure': 2.5, 'class': 2.5,
          'inductive': 2.5, 'def': 2.0, 'abbrev': 1.6, 'instance': 1.0}


def key_score(d):
    name = d['name']
    s = KIND_W.get(d['kind'], 1.0)
    for kw, pts in KEY_KEYWORDS:
        if kw.lower() in name.lower():
            s += pts
    low = name.lower()
    for bad in KEY_BAD:
        if bad in low:
            s -= 2.0
    if name == '(anon)':
        s -= 5.0
    return s


def key_names(decls, limit=10):
    """Самые «значимые» имена файла (3–10): вид + ключевые слова имени.

    Если короткое имя в файле дублируется — выводится полное (namespace-квалифицированное).
    """
    if not decls:
        return []
    ranked = sorted(decls, key=lambda d: (-key_score(d), d['line']))[:limit]
    ranked.sort(key=lambda d: d['line'])
    counts = collections.Counter(d['name'] for d in decls)
    seen, out = set(), []
    for d in ranked:
        disp = d['name'] if counts[d['name']] == 1 else d['full']
        if disp in seen:
            continue
        seen.add(disp)
        out.append(disp)
    return out


# --------------------------------------------------------------------------
# 6. Обход и агрегация
# --------------------------------------------------------------------------
def collect(lean_dir):
    files = sorted(f for f in os.listdir(lean_dir)
                   if f.endswith('.lean') and f not in SKIP_FILES)
    data = [parse_lean_file(os.path.join(lean_dir, f)) for f in files]
    return files, data


def md_escape(s):
    return (s or '').replace('|', '\\|').replace('\n', ' ').strip()


def fmt_status(rc_info):
    if rc_info is None:
        return '—'
    rc = rc_info['rc']
    tag = rc_info.get('tag', '?')
    n0 = rc_info.get('n0') or 0
    if rc == 0:
        extra = ' +%d' % (n0 - 1) if n0 > 1 else ''
        return '✅ rc=0 (%s%s)' % (tag, extra)
    return '❌ rc=%s (%s)' % (rc, tag)


def summary_counts(decls):
    c = {k: 0 for k in DECL_KINDS}
    for d in decls:
        c[d['kind']] += 1
    return c


# --------------------------------------------------------------------------
# 7. Артефакты
# --------------------------------------------------------------------------
def write_catalog(data, files, rc, stamp):
    groups = {}
    for d in data:
        groups.setdefault(classify(d['file']), []).append(d)

    tot_files = len(data)
    tot_decls = sum(len(d['decls']) for d in data)
    kinds = summary_counts([dd for d in data for dd in d['decls']])

    L = []
    L.append('# Каталог Lean-деклараций (`ath/lean`)')
    L.append('')
    L.append('> **Дата:** %s · **Скрипт:** `ath/lean/lean_catalog.py` · '
             '**Файлов:** %d (все `*.lean`, кроме `lakefile.lean`).' % (stamp, tot_files))
    L.append('> Перезапуск: `python3.10 ath/lean/lean_catalog.py` '
             '(артефакты перезаписываются; опции `--dump-groups`, `--dump-files`, `--quiet`).')
    L.append('>')
    L.append('> Метод: комментарии Lean (`--`, вложенные `/- -/`) вырезаются до анализа; '
             'namespace-стек; тип = сигнатура до `:=`; группировка файла — по правилам скрипта '
             '(`GROUP_RULES`, см. `--dump-groups`); ключевые имена — эвристика по виду '
             'декларации и словам имени.')
    L.append('>')
    L.append('> rc: приоритет — «прогонные» реестры компиляций (COMPILE_*-отчёты 08–13.09, '
             'FINAL_STATUS, `compile_*.json`, RESTORE, WAVES59-60), затем справочник '
             'LEAN_STATUS §1 и COMPILE_STATUS*; при конфликте побеждает отчёт прогона '
             '(например, `x_alt_reduce` — rc=0 в полном replay 10.09 против ранней пометки '
             'standalone-FAIL). «—» — файл не отражён ни в одном реестре (новые волны).')
    L.append('')
    L.append('## Сводка')
    L.append('')
    L.append('| Метрика | Значение |')
    L.append('|---|---|')
    L.append('| Файлов `*.lean` | **%d** |' % tot_files)
    L.append('| Деклараций всего | **%d** |' % tot_decls)
    L.append('| theorem | %d |' % kinds['theorem'])
    L.append('| lemma | %d |' % kinds['lemma'])
    L.append('| def | %d |' % kinds['def'])
    L.append('| abbrev | %d |' % kinds['abbrev'])
    L.append('| instance | %d |' % kinds['instance'])
    L.append('| structure / class / inductive | %d / %d / %d |' %
             (kinds['structure'], kinds['class'], kinds['inductive']))
    L.append('| Деклараций на файл (в среднем) | %.1f |' % (tot_decls / max(tot_files, 1)))
    audit_bad = [d['file'] for d in data
                 if d['counters']['sorry'] or d['counters']['admit'] or d['counters']['axiom_decl']]
    n_nd = sum(1 for d in data if d['counters']['native_decide'])
    L.append('| Файлов с sorry/admit/axiom-декларацией вне комментариев | **%d** |' % len(audit_bad))
    L.append('| Файлов с тактикой `native_decide` (штатная, не заглушка) | %d |' % n_nd)
    L.append('')

    # группы: суммарная таблица
    L.append('## Статистика по группам')
    L.append('')
    L.append('| # | Группа | Файлов | theorem | lemma | def | abbrev | instance | Всего |')
    L.append('|---|---|---|---|---|---|---|---|---|')
    order = [g for g, _p, _n in GROUP_RULES]
    for i, g in enumerate(order, 1):
        gd = groups.get(g, [])
        k = summary_counts([dd for d in gd for dd in d['decls']])
        total = sum(k.values())
        L.append('| %d | %s | %d | %d | %d | %d | %d | %d | **%d** |' %
                 (i, g, len(gd), k['theorem'], k['lemma'], k['def'],
                  k['abbrev'], k['instance'], total))
    L.append('| | **ИТОГО** | **%d** | %d | %d | %d | %d | %d | **%d** |' %
             (tot_files, kinds['theorem'], kinds['lemma'], kinds['def'],
              kinds['abbrev'], kinds['instance'], tot_decls))
    L.append('')

    # топ файлов
    top = sorted(data, key=lambda d: -len(d['decls']))[:12]
    L.append('## Топ-12 файлов по числу деклараций')
    L.append('')
    L.append('| # | Файл | Группа | Деклараций |')
    L.append('|---|---|---|---|')
    for i, d in enumerate(top, 1):
        L.append('| %d | `%s` | %s | %d |' %
                 (i, d['file'], classify(d['file']), len(d['decls'])))
    L.append('')

    # секции групп
    L.append('## Группы')
    L.append('')
    for i, g in enumerate(order, 1):
        gd = sorted(groups.get(g, []), key=lambda d: d['file'])
        n_decl = sum(len(d['decls']) for d in gd)
        note = next((n for gg, _p, n in GROUP_RULES if gg == g), '')
        pats = ' · '.join(d for gg, ps, _n in GROUP_RULES if gg == g for d, _r in ps)
        L.append('### %d. %s' % (i, g))
        L.append('')
        L.append('*файлов: %d · деклараций: %d · правило: %s%s*' %
                 (len(gd), n_decl, pats, (' — ' + note) if note else ''))
        L.append('')
        L.append('| Файл | Декл. | Ключевые имена | Статус |')
        L.append('|---|---:|---|---|')
        for d in gd:
            names = key_names(d['decls'])
            names_cell = ', '.join('`%s`' % md_escape(n) for n in names) if names else '—'
            L.append('| `%s` | %d | %s | %s |' %
                     (d['file'], len(d['decls']), names_cell,
                      fmt_status(rc.get(d['file']))))
        if g == 'Пробы':
            certs = ['`%s` (%d)' % (d['file'], d['counters']['axioms_ref'])
                     for d in gd if d['counters']['axioms_ref']]
            if certs:
                L.append('')
                L.append('_Файлы-сертификаты не объявляют теорем: они печатают `#print axioms` '
                         'для ключевых теорем волн — всего проверок: %d (%s)._'
                         % (sum(d['counters']['axioms_ref'] for d in gd), ', '.join(certs)))
        L.append('')

    # аудит
    L.append('## Аудит: sorry / axiom / native_decide вне комментариев')
    L.append('')
    L.append('Метод: подсчёт по коду, очищенному от комментариев (не grep по сырому '
             'тексту) — слова в пояснениях и docstring не считаются. Проверено файлов: **%d**.'
             % tot_files)
    L.append('')
    L.append('| Категория | Вхождений | Файлов | Смысл |')
    L.append('|---|---:|---:|---|')
    audit_rows = [
        ('`sorry`', 'sorry', 'заглушка доказательства — должно быть 0'),
        ('`admit`', 'admit', 'заглушка доказательства — должно быть 0'),
        ('`axiom` (слово)', 'axiom', 'точное слово `axiom` (без `axioms`)'),
        ('`axiom`-декларации', 'axiom_decl', 'объявление `axiom …` — должно быть 0'),
        ('`#print axioms`', 'axioms_ref', 'ссылки-сертификаты (`probe_ax*`), не декларации'),
        ('`native_decide`', 'native_decide', 'вычислительная тактика (не заглушка)'),
    ]
    for label, akey, sense in audit_rows:
        n_tok = sum(d['counters'][akey] for d in data)
        n_files = sum(1 for d in data if d['counters'][akey])
        L.append('| %s | %d | %d | %s |' % (label, n_tok, n_files, sense))
    L.append('')
    if audit_bad:
        L.append('⚠️ Файлы с ненулевыми «заглушечными» счётчиками: ' +
                 ', '.join('`%s`' % f for f in audit_bad) + '.')
    else:
        L.append('✅ **0 файлов** с `sorry`/`admit`/`axiom`-декларациями вне комментариев '
                 '(ожидание «0 файлов с sorry» выполнено). `native_decide` — штатная '
                 'вычислительная тактика Lean в %d файлах (не заглушка; сведения для аудита).' % n_nd)
    L.append('')

    open(OUT_CATALOG, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
    return OUT_CATALOG, tot_files, tot_decls, kinds, groups, audit_bad


def write_full_index(data, stamp, rc):
    L = []
    L.append('# Полный индекс деклараций `ath/lean`')
    L.append('')
    tot = sum(len(d['decls']) for d in data)
    L.append('> Дата: %s · файлов: **%d** · деклараций: **%d** · '
             'формат строки: имя | вид | тип | строка.' % (stamp, len(data), tot))
    L.append('> Сгенерировано `ath/lean/lean_catalog.py` (комментарии вырезаны, '
             'namespace-контекст учтён).')
    L.append('')
    for d in data:
        L.append('## `%s`' % d['file'])
        meta = 'деклараций: **%d**' % len(d['decls'])
        if d['namespaces']:
            uniq = []
            for nm in d['namespaces']:
                if nm not in uniq:
                    uniq.append(nm)
            meta += ' · namespace: ' + ', '.join('`%s`' % md_escape(n) for n in uniq[:8])
            if len(uniq) > 8:
                meta += ' …'
        meta += ' · строк: %d' % d['lines']
        st = fmt_status(rc.get(d['file']))
        if st != '—':
            meta += ' · %s' % st
        L.append('')
        L.append(meta)
        L.append('')
        if not d['decls']:
            L.append('_нет деклараций анализируемых видов_')
            L.append('')
            continue
        L.append('| имя | вид | тип | строка |')
        L.append('|---|---|---|---:|')
        for dd in d['decls']:
            typ = md_escape(dd['type'] or '—')
            if len(typ) > 200:
                typ = typ[:197] + '…'
            L.append('| `%s` | %s | %s | %d |' %
                     (md_escape(dd['full']), dd['kind'], typ, dd['line']))
        L.append('')
    open(OUT_FULL, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
    return OUT_FULL


# --------------------------------------------------------------------------
# 8. main
# --------------------------------------------------------------------------
def main(argv):
    dump = '--dump-groups' in argv
    dump_files = '--dump-files' in argv
    quiet = '--quiet' in argv
    stamp = datetime.datetime.now().strftime('%Y-%m-%d %H:%M')

    files, data = collect(ATH)
    rc, diag = build_rc_registry(files)
    # fallback: маркер rc=0 в шапке файла
    rc_hdr = 0
    for d in data:
        if d['file'] not in rc:
            v = header_rc(d['path'])
            if v is not None:
                rc[d['file']] = {'rc': v, 'tag': 'шапка', 'n0': 1 if v == 0 else 0}
                rc_hdr += 1

    out_cat, nf, nd, kinds, groups, audit_bad = write_catalog(data, files, rc, stamp)
    out_full = write_full_index(data, stamp, rc)

    if not quiet:
        print('lean_catalog: файлов=%d деклараций=%d (thm=%d lem=%d def=%d '
              'abbrev=%d inst=%d)' % (nf, nd, kinds['theorem'], kinds['lemma'],
                                      kinds['def'], kinds['abbrev'], kinds['instance']))
        print('rc-реестры:', ', '.join('%s=%d' % (t, n) for t, n in diag),
              '| rc из шапок:', rc_hdr)
        n_known = sum(1 for f in files if f in rc)
        print('rc известен у %d/%d файлов' % (n_known, len(files)))
        print('аудит: файлов с sorry/axiom/native_decide/admit вне комментариев:',
              len(audit_bad))
        order = [g for g, _p, _n in GROUP_RULES]
        print('группы:')
        for g in order:
            gd = groups.get(g, [])
            print('  %-28s файлов=%3d декл=%5d' %
                  (g, len(gd), sum(len(d['decls']) for d in gd)))
        print('-> ', out_cat)
        print('-> ', out_full)
        if dump:
            print('\n--dump-groups--')
            for d in sorted(data, key=lambda x: (classify(x['file']), x['file'])):
                print('  %-34s %s' % (d['file'], classify(d['file'])))
        if dump_files:
            print('\n--dump-files-- (файл: деклараций [thm/lem/def/abbrev/inst])')
            for d in sorted(data, key=lambda x: -len(x['decls'])):
                k = summary_counts(d['decls'])
                print('  %-34s %4d  [%d/%d/%d/%d/%d]' % (
                    d['file'], len(d['decls']),
                    k['theorem'], k['lemma'], k['def'], k['abbrev'], k['instance']))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
