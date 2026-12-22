#!/usr/bin/env python3.10
"""lean_stats.py — статический анализ ath/lean/*.lean для волны 6 (срез).

На каждый файл считает:
  * размер (байт) и mtime;
  * кол-во вхождений токенов sorry / admit (тела доказательств-заглушек);
  * кол-во деклараций axiom / constant / opaque (не-конструктивные примитивы);
  * список namespace'ов (открывающих строк) и top-level деклараций
    (namespace/end/theorem/lemma/def/abbrev/instance/structure/class/inductive/
     axiom/opaque/example/#check/#eval/...);
  * итог: {file: {size, mtime, sorry, admit, axiom, const_decl, opaque_decl,
                  namespaces: [...], decls: {kind: count}, names: [только
                  топ-уровневые имена деклараций]}}.

Комментарии (-- и /- -/) и строковые литералы вырезаются ДО подсчёта токенов,
чтобы слова "sorry" в пояснениях не давали ложных срабатываний.

Запуск: python3.10 ath/lean/lean_stats.py  ->  пишет ath/lean/wave6_stats.json
"""
import os, re, json, datetime, sys

ATH = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(ATH, 'wave6_stats.json')

def strip_comments(src):
    # Lean: '--' до конца строки; '/-' ... '-/' блочные (в т.ч. '/-!' и '/--' doc,
    # вложимые — учитываем глубину). Порядок: сначала '--' (на позиции '/' не
    # совпадёт), затем '/-' — любой вариант (/-!, /--, /-).
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        if depth == 0 and src.startswith('--', i):
            j = src.find('\n', i)
            if j < 0:
                break
            i = j
        elif src.startswith('/-', i):
            depth += 1
            i += 2
        elif depth > 0 and src.startswith('-/', i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return ''.join(out)

# токены-декларации: kind -> regex захвата имени (compile с re.M — ^ по строкам)
DECL_RE = [
    ('namespace', re.compile(r'^\s*namespace\s+([A-Za-z0-9_.]+)', re.M)),
    ('end',       re.compile(r'^\s*end\s+([A-Za-z0-9_.]*)', re.M)),
    ('theorem',   re.compile(r'^\s*theorem\s+([A-Za-z0-9_]+)', re.M)),
    ('lemma',     re.compile(r'^\s*lemma\s+([A-Za-z0-9_]+)', re.M)),
    ('def',       re.compile(r'^\s*(?:noncomputable\s+)?def\s+([A-Za-z0-9_]+)', re.M)),
    ('abbrev',    re.compile(r'^\s*abbrev\s+([A-Za-z0-9_]+)', re.M)),
    ('instance',  re.compile(r'^\s*instance\s+([A-Za-z0-9_]+)', re.M)),
    ('structure', re.compile(r'^\s*structure\s+([A-Za-z0-9_]+)', re.M)),
    ('class',     re.compile(r'^\s*class\s+([A-Za-z0-9_]+)', re.M)),
    ('inductive', re.compile(r'^\s*inductive\s+([A-Za-z0-9_]+)', re.M)),
    ('axiom',     re.compile(r'^\s*axiom\s+([A-Za-z0-9_]+)', re.M)),
    ('constant',  re.compile(r'^\s*(?:unsafe\s+)?constant\s+([A-Za-z0-9_]+)', re.M)),
    ('opaque',    re.compile(r'^\s*(?:noncomputable\s+)?opaque\s+([A-Za-z0-9_]+)', re.M)),
    ('example',   re.compile(r'^\s*example\s*:', re.M)),
    ('#check',    re.compile(r'^\s*#check\s', re.M)),
    ('#eval',     re.compile(r'^\s*#eval\s', re.M)),
    ('#reduce',   re.compile(r'^\s*#reduce\s', re.M)),
    ('#print',    re.compile(r'^\s*#print\s', re.M)),
]

def analyze(path):
    src = open(path, encoding='utf-8').read()
    clean = strip_comments(src)
    st = os.stat(path)
    stats = {
        'size': st.st_size,
        'mtime': datetime.datetime.fromtimestamp(st.st_mtime).strftime('%m-%d %H:%M:%S'),
        'sorry': len(re.findall(r'\bsorry\b', clean)),
        'admit': len(re.findall(r'\badmit\b', clean)),
        'axiom': len(re.findall(r'\baxiom\b', clean)),
        'constant_decl': len(re.findall(r'^\s*(?:unsafe\s+)?constant\b', clean, re.M)),
        'opaque_decl': len(re.findall(r'^\s*(?:noncomputable\s+)?opaque\b', clean, re.M)),
        'namespaces': [],
        'decls': {},
        'names': [],
    }
    for kind, rx in DECL_RE:
        for m in rx.finditer(clean):
            if kind == 'namespace':
                stats['namespaces'].append(m.group(1))
            elif kind in ('end', 'example', '#check', '#eval', '#reduce', '#print'):
                stats['decls'][kind] = stats['decls'].get(kind, 0) + 1
            else:
                stats['decls'][kind] = stats['decls'].get(kind, 0) + 1
                stats['names'].append(m.group(1))
    return stats

def main():
    files = sorted(f for f in os.listdir(ATH) if f.endswith('.lean'))
    res = {}
    for f in files:
        res[f] = analyze(os.path.join(ATH, f))
    json.dump(res, open(OUT, 'w'), indent=1, ensure_ascii=False)
    # краткая печать
    hdr = '%-24s %7s %5s %5s %5s %5s %5s  %s' % ('file', 'size', 'sorry', 'admit', 'axiom', 'opaque', 'cst', 'namespaces')
    print(hdr)
    tot = {'sorry': 0, 'admit': 0}
    for f, s in res.items():
        tot['sorry'] += s['sorry']; tot['admit'] += s['admit']
        print('%-24s %7d %5d %5d %5d %5d %5d  %s' % (
            f, s['size'], s['sorry'], s['admit'], s['axiom'], s['opaque_decl'],
            s['constant_decl'], ','.join(s['namespaces'])[:60]))
    print('TOTAL files=%d sorry=%d admit=%d' % (len(res), tot['sorry'], tot['admit']))
    print('-> written', OUT)

if __name__ == '__main__':
    sys.exit(main())
