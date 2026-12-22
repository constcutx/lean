#!/usr/bin/env python3.10
"""sorry_audit.py - sorry/admit/axiom audit + top-level declaration names for ath/lean/*.lean.

Usage:  python3.10 ath/lean/sorry_audit.py [file.lean ...]   (default: all *.lean except lakefile.lean)
Output: prints per-file table + writes ath/lean/sorry_audit.json (for COMPILE_STATUS2.md).
"""
import json, os, re, sys

ATH_DIR = os.path.dirname(os.path.abspath(__file__))
SKIP = {'lakefile.lean'}

# --- lexer-ish line processing: strip comments (Lean 4: -- line, /- -/ block, incl. doc-comments /-- and /-! -/) ---
def strip_lean_comments(text):
    out = []
    i, n = 0, len(text)
    in_block = False
    while i < n:
        c = text[i]
        if in_block:
            if c == '-' and i + 1 < n and text[i + 1] == '/':
                # close current block
                in_block = False
                out.append('  ')
                i += 2
            elif c == '/' and i + 1 < n and text[i + 1] == '-':
                # nested block open: skip whole nested block, keep blanks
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
                # skip one char, keep line numbering
                if c == '\n':
                    out.append('\n')
                else:
                    out.append(' ')
                i += 1
        else:
            if c == '-' and i + 1 < n and text[i + 1] == '-':
                while i < n and text[i] != '\n':
                    i += 1
            elif c == '/' and i + 1 < n and text[i + 1] == '-':
                in_block = True
                # handled at top of loop next iteration: emit spaces for the opening too
                out.append(' ')
                i += 2
            else:
                out.append(c)
                i += 1
    return ''.join(out)

WORD_RE = re.compile(r'\bsorry\b')
ADMIT_RE = re.compile(r'\badmit\b')
AXIOM_RE = re.compile(r'\baxiom\b')
# declaration starters at top level (col 0) or indented (inside namespace but that's fine)
DECL_RE = re.compile(
    r'^\s*(?:(?:noncomputable|protected|private|unsafe|scoped|open|export|mutual|partial|opaque|abbrev|instance)\s+)*'
    r'(namespace|section|def|lemma|theorem|axiom|opaque|abbrev|instance|structure|class|inductive|example|#check|#eval|#print)\b')
NAME_RE = re.compile(r'^([A-Za-z_][A-Za-z0-9_]*)\s*(?:[(:{=]|$)')


def audit(path):
    text = open(path, encoding='utf-8', errors='replace').read()
    code = strip_lean_comments(text)
    lines = code.split('\n')
    sorry_hits, admit_hits, axiom_hits = [], [], []
    for ln, line in enumerate(lines, 1):
        for rx, hits in ((WORD_RE, sorry_hits), (ADMIT_RE, admit_hits), (AXIOM_RE, axiom_hits)):
            if rx.search(line):
                hits.append(ln)
    # top-level names: namespace stack; declarations that are really at nesting depth 0 (modulo namespaces)
    decls = []          # list of (ln, kind, fullname)
    ns_stack = []
    for ln, line in enumerate(lines, 1):
        m = DECL_RE.match(line)
        if not m:
            continue
        kind = m.group(1)
        rest = line[m.end():]
        if kind == 'namespace':
            nm = rest.split()[0].strip() if rest.split() else ''
            if nm and nm != '_':
                ns_stack.append(nm.rstrip('.'))
            continue
        if kind == 'section':
            # sections don't affect names, but may have binder args; skip
            continue
        nm_m = NAME_RE.match(rest.lstrip())
        nm = nm_m.group(1) if nm_m else '?'
        full = '.'.join(ns_stack + [nm]) if ns_stack else nm
        decls.append((ln, kind, full))
    return {
        'file': os.path.basename(path),
        'size': os.path.getsize(path),
        'n_sorry': len(sorry_hits), 'sorry_lines': sorry_hits[:20],
        'n_admit': len(admit_hits), 'admit_lines': admit_hits[:20],
        'n_axiom': len(axiom_hits), 'axiom_lines': axiom_hits[:20],
        'clean': len(sorry_hits) == 0,
        'n_decls': len(decls),
        'decls': decls,
    }


def main():
    files = sys.argv[1:] or sorted(f for f in os.listdir(ATH_DIR)
                                   if f.endswith('.lean') and f not in SKIP)
    results = []
    for f in files:
        results.append(audit(os.path.join(ATH_DIR, f)))
    out_json = os.path.join(ATH_DIR, 'sorry_audit.json')
    with open(out_json, 'w') as fh:
        json.dump(results, fh, indent=1)
    hdr = '%-22s %7s %6s %6s %6s %6s' % ('file', 'size', 'sorry', 'admit', 'axiom', 'decls')
    print(hdr)
    print('-' * len(hdr))
    for r in results:
        print('%-22s %7d %6d %6d %6d %6d  %s' % (
            r['file'], r['size'], r['n_sorry'], r['n_admit'], r['n_axiom'],
            r['n_decls'], '' if r['clean'] else '<-- HAS SORRY'))
    print('\nTop-level names per file (line: kind fullname), sorry/admit/axiom lines in [brackets]:')
    for r in results:
        print('\n== %s ==' % r['file'])
        flags = []
        if r['n_sorry']:
            flags.append('sorry@%s' % r['sorry_lines'])
        if r['n_admit']:
            flags.append('admit@%s' % r['admit_lines'])
        if r['n_axiom']:
            flags.append('axiom@%s' % r['axiom_lines'])
        if flags:
            print('  !! ' + '; '.join(flags))
        for ln, kind, full in r['decls']:
            print('  %4d: %-10s %s' % (ln, kind, full))


if __name__ == '__main__':
    main()
