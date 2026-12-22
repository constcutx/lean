#!/usr/bin/env python3
"""compile_all_postmerge.py - полный прогон компиляции ath/lean/*.lean после merge.

Запуск (cwd = ath/lean):
    python3 compile_all_postmerge.py            # полный многопроходный прогон + отчёт
    python3 compile_all_postmerge.py --oleans   # только пересборка olean-зависимостей
    python3 compile_all_postmerge.py --main     # только основной прогон (без olean-фазы)
    python3 compile_all_postmerge.py --report   # только генерация отчёта из state

Механика (Linux; ath/lean - lake-проект lean_test + mathlib):
  * компиляция: /home/cc/.elan/bin/lake env lean <f>   (cwd=ath/lean); rc=0 => OK.
    Импорты sibling-модулей резолвятся через LEAN_PATH (`.lake/build/lib/lean` + mathlib),
    который строит `lake env`.
  * запись olean: lake env lean -o .lake/build/lib/lean/<M>.olean <M>.lean
  * compile_set = ath/lean/*.lean минус lakefile.lean и маски-исключения
    (в имени: tmp/probe/check/test/scratch) - временные/отладочные файлы.
  * ФАЗА OLEAN (каждый проход, сначала): транзитивное замыкание sibling-импортов
    compile_set (включая исключённых доноров вроде p23_*_tmp). Для каждого модуля
    замыкания пересобрать .olean, если он отсутствует, исходник изменился (sha1) или
    модуль в FORCE-списке (в 1-м проходе; объединённые после merge x_alt_half,
    witness_more, x_alt_half_pre, conv_s4). Порядок - топологический (листья первыми).
    Без этого основной прогон падает на `import` (нет/устарел .olean).
  * ФАЗА MAIN (каждый проход): скомпилировать те файлы compile_set, чей исходник
    изменился с момента последнего успеха или чей прошлый результат != OK.
    timeout 700 c/файл (>=10 мин => TIMEOUT, продолжаем дальше).
  * МНОГОПРОХОДНОСТЬ: дерево ath/lean может дописываться (merge-волны). Каждый проход
    заново снимает список файлов и sha1; перед компиляцией файла и после неё снимается
    sha1 - если файл менялся ВО ВРЕМЯ компиляции, результат помечается CHANGED и
    перекомпилируется в следующем проходе. Сходимость: проход без единой компиляции.
    Максимум MAX_PASSES проходов; при недостижении сходимости отчёт это фиксирует.
  * Прогресс: /tmp/compile_postmerge_progress.log; ошибки: /tmp/compile_postmerge_errors/;
    state (sha1/результаты): /tmp/compile_postmerge_state.json - всё вне ath/.
  * Отчёт: ath/docs/COMPILE_POSTMERGE.md (таблица файл/rc/сек, FAIL с первыми
    500 симв. ошибки, TIMEOUT, рекомендации).
"""
import hashlib, json, os, subprocess, sys, time, datetime

ATH       = os.path.dirname(os.path.abspath(__file__))       # .../ath/lean
LEAN      = '/home/cc/.elan/bin/lean'
LAKE      = '/home/cc/.elan/bin/lake'
OLEAN_REL = '.lake/build/lib/lean'
OLEAN_ABS = os.path.join(ATH, OLEAN_REL)
TIMEOUT   = 700
MAX_PASSES = 8
EXCL_SUBSTR = ('tmp', 'probe', 'check', 'test', 'scratch')
FORCE_OLEAN = ('x_alt_half', 'witness_more', 'x_alt_half_pre', 'conv_s4')  # pass 1
STATE_JSON = '/tmp/compile_postmerge_state.json'
PROGRESS   = '/tmp/compile_postmerge_progress.log'
ERR_DIR    = '/tmp/compile_postmerge_errors'
REPORT     = os.path.join(os.path.dirname(ATH), 'docs', 'COMPILE_POSTMERGE.md')
VERBOSE_ERR = 300

def log(msg):
    line = '%s %s' % (datetime.datetime.now().strftime('%H:%M:%S'), msg)
    print(line, flush=True)
    try:
        with open(PROGRESS, 'a') as fh:
            fh.write(line + '\n')
    except Exception:
        pass

def sha1f(path):
    try:
        h = hashlib.sha1()
        with open(path, 'rb') as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b''):
                h.update(chunk)
        return h.hexdigest()
    except OSError:
        return None

def parse_imports(path):
    """import-ы из головы файла (до первого объявления/не-комментария)."""
    imps = []
    try:
        with open(path, encoding='utf-8', errors='replace') as fh:
            for i, raw in enumerate(fh):
                if i > 600:
                    break
                s = raw.strip()
                if not s:
                    continue
                if s.startswith('import '):
                    imps += [t.strip() for t in s[7:].split(',') if t.strip()]
                    continue
                if s.startswith(('-', '/', '#')):
                    continue
                # первое слово, не похожее на объявление-продолжение => стоп
                if any(s.startswith(k) for k in
                       ('open ', 'namespace', 'noncomputable', 'set_option',
                        'universe', 'variable', 'section', 'attribute', 'local',
                        'private', 'export', 'protected', 'macro', 'elab',
                        'syntax', 'initialize', 'register', 'builtin', 'scoped')):
                    continue
                break
    except OSError:
        pass
    return imps

def listing():
    files = sorted(f for f in os.listdir(ATH) if f.endswith('.lean'))
    compile_set = [f for f in files if f != 'lakefile.lean'
                   and not any(m in f for m in EXCL_SUBSTR)]
    excl = [f for f in files if f != 'lakefile.lean' and f not in compile_set]
    return files, compile_set, excl

def imports_of(files):
    """модуль -> set(файлы-импортёры из files); sibling-модуль -> файл-исходник."""
    imp = {}
    src = {}
    for f in files:
        p = os.path.join(ATH, f)
        for t in parse_imports(p):
            imp.setdefault(t, set()).add(f)
            if t + '.lean' in files:
                src[t] = t + '.lean'
    return imp, src

def closure(compile_set, imp, src):
    """модули (sibling), достижимые из compile_set по импортам."""
    need, seen = set(), set()
    stack = list(compile_set)
    while stack:
        f = stack.pop()
        if f in seen:
            continue
        seen.add(f)
        for t in parse_imports(os.path.join(ATH, f)):
            if t + '.lean' in os.listdir(ATH) and t not in need:
                need.add(t)
                stack.append(t + '.lean')
    return need

def topo(mods, src):
    order, seen = [], set()
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        s = src.get(m)
        if s:
            for t in parse_imports(os.path.join(ATH, s)):
                if t in mods:
                    visit(t)
        order.append(m)
    for m in sorted(mods):
        visit(m)
    return order

def run_cmd(cmd, timeout):
    t0 = time.time()
    try:
        r = subprocess.run(cmd, cwd=ATH, capture_output=True, text=True, timeout=timeout)
        return r.returncode, time.time() - t0, r.stderr or ''
    except subprocess.TimeoutExpired:
        return 'TIMEOUT', time.time() - t0, 'timeout after %ss' % timeout

def save_err(name, err):
    try:
        with open(os.path.join(ERR_DIR, name), 'w') as fh:
            fh.write((err or '')[-20000:])
    except OSError:
        pass

def phase_oleans(state, files, compile_set, imp, src, pass_no):
    """Пересборка .olean модулей замыкания импортов compile_set.
    Возвращает список модулей, пересобранных успешно (rc=0) в этом проходе."""
    need = closure(compile_set, imp, src)
    for m in FORCE_OLEAN:            # FORCE-модули могут быть листьями (их никто не
        need.add(m)                  # импортирует, напр. x_alt_half_pre) - всё равно rebuild
    allsrc = dict(src)               # полная карта модуль->исходник: src покрывает только
    for f in files:                  # импортируемые кем-то модули
        allsrc.setdefault(f[:-5], f)
    rebuilt_ok = []
    rebuilt = 0
    for m in topo(need, allsrc):
        s = allsrc[m]
        op = os.path.join(OLEAN_ABS, m + '.olean')
        sh = sha1f(os.path.join(ATH, s))
        if sh is None:
            continue
        prev = state['olean'].get(m)
        want = (m in FORCE_OLEAN and pass_no == 1) or not os.path.exists(op) or \
               prev is None or prev.get('hash') != sh or prev.get('status') != 'OK'
        if not want:
            continue
        # (первичный запуск без истории: при отсутствии записи в state, но свежем olean -
        #  olean уже соответствует исходнику => не пересобираем; это покрыто prev is None
        #  только для файлов, никогда не бывших в state, - тогда полагаемся на mtime)
        if prev is None and os.path.exists(op):
            want = os.path.getmtime(os.path.join(ATH, s)) > os.path.getmtime(op) + 2 \
                   or (m in FORCE_OLEAN and pass_no == 1)
        if not want:
            continue
        hs = sha1f(os.path.join(ATH, s))   # повторно: вдруг менялся между снятиями
        log('OLEAN p%d %-22s <- %s' % (pass_no, m + '.olean', s))
        rc, dt, err = run_cmd([LAKE, 'env', LEAN, '-o', os.path.join(OLEAN_REL, m + '.olean'), s], TIMEOUT)
        hs2 = sha1f(os.path.join(ATH, s))
        if hs is not None and hs2 is not None and hs != hs2:
            log('OLEAN %-9s %s rc=%s (CHANGED mid-build, будет повторён)' % ('CHANGED', m, rc))
            state['olean'][m] = {'hash': hs2, 'status': 'CHANGED', 'rc': None, 'sec': round(dt, 1)}
            continue
        status = 'OK' if rc == 0 else ('TIMEOUT' if rc == 'TIMEOUT' else 'FAIL')
        state['olean'][m] = {'hash': hs2, 'status': status, 'rc': rc if isinstance(rc, int) else None,
                             'sec': round(dt, 1), 'pass': pass_no}
        log('OLEAN %-9s %-22s rc=%s %.0fs' % (status, m, rc, dt))
        if status != 'OK':
            save_err(m + '.olean.err', err)
            log('  ERR: %s' % ' '.join((err or '').split())[:VERBOSE_ERR])
        else:
            rebuilt += 1
            rebuilt_ok.append(m)
    return rebuilt_ok

def phase_main(state, files, compile_set, pass_no, rebuilt_mods=()):
    """Компиляция compile_set: изменившиеся + не-OK прошлых проходов + прямые импортёры
    модулей, чей .olean пересобран в этом проходе. -> число компиляций."""
    rebuilt = set(rebuilt_mods)
    forced = []
    for f in compile_set:
        for t in parse_imports(os.path.join(ATH, f)):
            if t in rebuilt:
                forced.append(f)
                break
    if forced:
        log('MAIN p%d: перекомпиляция прямых импортёров изменённых модулей: %s'
            % (pass_no, ', '.join(sorted(set(forced)))))
    done = 0
    for i, f in enumerate(compile_set, 1):
        p = os.path.join(ATH, f)
        sh = sha1f(p)
        if sh is None:
            log('MAIN p%d %s: файл недоступен, пропуск' % (pass_no, f))
            continue
        prev = state['files'].get(f)
        if f not in forced and prev and prev.get('status') == 'OK' and prev.get('hash') == sh:
            continue            # уже OK, исходник не менялся, зависимости не трогались
        log('MAIN p%d [%d/%d] %s' % (pass_no, i, len(compile_set), f))
        rc, dt, err = run_cmd([LAKE, 'env', LEAN, f], TIMEOUT)
        sh2 = sha1f(p)
        if sh is not None and sh2 is not None and sh != sh2:
            log('MAIN %-8s %-40s (CHANGED mid-compile -> повторим)' % ('CHANGED', f))
            state['files'][f] = {'status': 'CHANGED', 'rc': None, 'sec': round(dt, 1),
                                 'hash': sh2, 'pass': pass_no}
            done += 1
            continue
        status = 'OK' if rc == 0 else ('TIMEOUT' if rc == 'TIMEOUT' else 'FAIL')
        state['files'][f] = {'status': status, 'rc': rc if isinstance(rc, int) else None,
                             'sec': round(dt, 1), 'hash': sh2, 'pass': pass_no}
        log('MAIN %-8s %-40s rc=%s %.0fs' % (status, f, rc, dt))
        done += 1
        if status == 'FAIL':
            save_err(f + '.err', err)
            log('  ERR: %s' % ' '.join((err or '').split())[:VERBOSE_ERR])
    return done

def write_report(state, compile_set_now, excl_now):
    mains = state['files']
    oleans = state['olean']
    total = len(compile_set_now)
    rows = [mains.get(f) or {'status': 'NOT-RUN', 'rc': None, 'sec': 0} for f in compile_set_now]
    ok = sum(1 for r in rows if r['status'] == 'OK')
    fails = [(compile_set_now[i], rows[i]) for i in range(total) if rows[i]['status'] == 'FAIL']
    tos = [(compile_set_now[i], rows[i]) for i in range(total) if rows[i]['status'] == 'TIMEOUT']
    chg = [(compile_set_now[i], rows[i]) for i in range(total) if rows[i]['status'] == 'CHANGED']
    notrun = [(compile_set_now[i], rows[i]) for i in range(total) if rows[i]['status'] == 'NOT-RUN']
    now = datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S')
    try:
        ver = subprocess.run([LEAN, '--version'], capture_output=True, text=True,
                             timeout=30).stdout.strip().splitlines()[0]
    except Exception:
        ver = 'n/a'
    L = ['# COMPILE_POSTMERGE - полный прогон компиляции ath/lean (после merge)', '']
    L.append('* Дата отчёта: %s' % now)
    L.append('* Lean: `%s`' % ver)
    L.append('* Команда: `%s env lean <f>` (cwd=`ath/lean`), timeout %d c/файл; '
             'olean: `lean -o .lake/build/lib/lean/<M>.olean <M>.lean`' % (LAKE, TIMEOUT))
    L.append('* Скрипт: `ath/lean/compile_all_postmerge.py` (многопроходный, sha1-контроль)')
    L.append('')
    L.append('## Итог')
    L.append('')
    L.append('* Файлов в compile_set: **%d**; **rc=0: %d**; FAIL: **%d**; TIMEOUT: %d; '
             'CHANGED(не сошёлся): %d; NOT-RUN: %d' % (total, ok, len(fails), len(tos), len(chg), len(notrun)))
    if chg or notrun:
        L.append('* ⚠️ Дерево ath/lean менялось во время прогона (merge-волны/другие процессы): '
                 'файлы не успели скомпилироваться в неизменном виде. Список: ' +
                 ', '.join('%s[%s]' % (f, r['status']) for f, r in chg + notrun) +
                 '. Повтори `python3 compile_all_postmerge.py` после стабилизации дерева.')
    L.append('')
    L.append('## 1. Olean-фаза (пересборка импорт-зависимостей)')
    L.append('')
    if oleans:
        L.append('| модуль | статус | rc | сек | проход |')
        L.append('|---|---|---|---|---|')
        for m, r in sorted(oleans.items()):
            L.append('| %s | %s | %s | %s | %s |' % (m, r['status'], r['rc'], r['sec'], r.get('pass', '')))
        bad = {m: r for m, r in oleans.items() if r['status'] not in ('OK',)}
        if bad:
            L.append('')
            L.append('Проблемы olean-фазы (stderr: `/tmp/compile_postmerge_errors/<mod>.olean.err`):')
            for m, r in sorted(bad.items()):
                L.append('* **%s** rc=%s (%s)' % (m, r['rc'], r['status']))
    else:
        L.append('_пересборок не было (все .olean свежие)_')
    L.append('')
    L.append('## 2. Основной прогон: файл / rc / статус / сек')
    L.append('')
    L.append('| файл | rc | статус | сек | проход |')
    L.append('|---|---|---|---|---|')
    for f, r in sorted(zip(compile_set_now, rows)):
        L.append('| %s | %s | %s | %s | %s |' % (f, r['rc'], r['status'], r['sec'], r.get('pass', '')))
    L.append('')
    L.append('## 3. FAIL (первые 500 символов ошибки)')
    L.append('')
    if not fails:
        L.append('_нет_')
    for f, r in fails:
        L.append('### %s (rc=%s, %.0fs)' % (f, r['rc'], r['sec']))
        L.append('')
        try:
            txt = open(os.path.join(ERR_DIR, f + '.err'), encoding='utf-8', errors='replace').read()
            head = ' '.join(txt.split())[:500]
        except Exception:
            head = '(stderr не сохранён)'
        L.append('```')
        L.append(head)
        L.append('```')
        L.append('')
    L.append('## 4. TIMEOUT (>%d c)' % TIMEOUT)
    L.append('')
    if not tos:
        L.append('_нет_')
    for f, r in tos:
        L.append('* %s (%.0fs)' % (f, r['sec']))
    L.append('')
    L.append('## 5. Исключено из compile_set (временные; маски в имени: tmp/probe/check/test/scratch)')
    L.append('')
    L.append(', '.join(sorted(excl_now)) or '_нет_')
    L.append('')
    L.append('_Примечание: исключённые файлы, от которых зависят файлы compile_set '
             '(например p23_final_assemble -> p23_*_tmp), участвуют в olean-фазе как доноры._')
    L.append('')
    L.append('## 5а. Файлы, упомянутые в постановке, но отсутствующие в ath/lean на момент прогона')
    L.append('')
    absent = [f for f in ('x_alt_half_full.lean', 'witness_xh13.lean')
              if not os.path.exists(os.path.join(ATH, f))]
    L.append((', '.join(absent) + ' — не в дереве, не проверялись (проверка неприменима).')
             if absent else '_все упомянутые файлы присутствуют_')
    L.append('')
    L.append('')
    L.append('## 6. Рекомендации')
    L.append('')
    if fails or tos or chg or notrun:
        for f, r in fails + tos:
            L.append('* **%s**: правь файл, затем `python3 compile_all_postmerge.py` '
                     '(olean-фаза и повторная компиляция подхватят изменение).' % f)
        if chg or notrun:
            L.append('* Дерево нестабильно: дождись окончания записи файлов в ath/lean, '
                     'затем повтори прогон полностью.')
    else:
        L.append('* Все файлы compile_set компилируются rc=0. Объединённые после merge '
                 '`x_alt_half`, `witness_more`, `x_alt_half_pre`, `conv_s4` и их потребители '
                 '(`x_alt_k3/k4/kn/half_n/kn_n/master_cn`, `GIRSTMAIR_DEMO`, `analytic_*`) — OK.')
    os.makedirs(os.path.dirname(REPORT), exist_ok=True)
    with open(REPORT, 'w') as fh:
        fh.write('\n'.join(L) + '\n')
    return REPORT

def load_state():
    if os.path.exists(STATE_JSON):
        try:
            with open(STATE_JSON) as fh:
                return json.load(fh)
        except Exception:
            pass
    return {'olean': {}, 'files': {}}

def main():
    os.makedirs(ERR_DIR, exist_ok=True)
    only = None
    for a in ('--oleans', '--main', '--report'):
        if a in sys.argv:
            only = a[2:]
    state = load_state()
    if only == 'report':
        files, compile_set, excl = listing()
        rep = write_report(state, compile_set, excl)
        print('REPORT: %s' % rep)
        return 0
    log('=' * 74)
    log('compile_all_postmerge: LEAN=%s ATH=%s' % (LEAN, ATH))
    for pass_no in range(1, MAX_PASSES + 1):
        files, compile_set, excl = listing()
        imp, src = imports_of(files)
        log('--- pass %d: .lean файлов=%d, compile_set=%d, исключено=%d ---'
            % (pass_no, len(files), len(compile_set), len(excl)))
        o = []
        if only in (None, 'oleans'):
            o = phase_oleans(state, files, compile_set, imp, src, pass_no)
        m = 0
        if only in (None, 'main'):
            m = phase_main(state, files, compile_set, pass_no, o)
        log('pass %d: olean-rebuilds=%d, main-compiles=%d' % (pass_no, len(o), m))
        with open(STATE_JSON, 'w') as fh:
            json.dump(state, fh, indent=1)
        if only:
            break
        if len(o) == 0 and m == 0:
            log('дерево стабильно: сходимость достигнута на pass %d' % pass_no)
            break
        if pass_no == MAX_PASSES:
            log('ВНИМАНИЕ: лимит проходов (%d) исчерпан - дерево продолжало меняться' % MAX_PASSES)
    if only in (None, 'report'):
        files, compile_set, excl = listing()
        rep = write_report(state, compile_set, excl)
        log('REPORT: %s' % rep)
    return 0

if __name__ == '__main__':
    sys.exit(main())
