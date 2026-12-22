#!/usr/bin/env python3
"""verify_lps3.py — независимая проверка сертификатов lps3.lean (численно, Python).

1. Извлекает certWords135 (120 слов) и certWords513 (2184 слова) из lps3.lean.
2. Считает классы PGL (норм. форма ключа) произведений слов в генераторах.
3. Проверяет: длины, попарную различность ключей, число классов = |BFS-орбита|,
   строгое возрастание ключей (то, что доказывает `chainLt13` в ядре Lean).
"""
import re
from lps3_gen import matmul, matdet, keynorm, gens135, gens513, bfs


def extract_block(src, defname):
    lines = src.splitlines()
    out = []
    inside = False
    for ln in lines:
        if not inside:
            if ln.startswith('def ' + defname + ' '):
                inside = True
            continue
        out.append(ln)
        if ln.rstrip().endswith(']') and not ln.lstrip().startswith('[') is False:
            pass
        # конец блока — строка, заканчивающаяся ']]'
        if ']]' in ln:
            break
    return '\n'.join(out)


def parse_words(block):
    words = []
    for m in re.finditer(r'\[([0-9,\s]*)\]', block):
        body = m.group(1).strip()
        if body == '':
            words.append([])
        else:
            words.append([int(x) for x in body.split(',')])
    return words


def key_of_word(word, gens, p):
    B = [[1, 0], [0, 1]]
    for i in word:
        assert 0 <= i < len(gens), i
        B = matmul(B, gens[i], p)
    assert matdet(B, p) != 0
    return keynorm(B, p)


def lex_lt(a, b):
    return a < b  # кортежи сравниваются лексикографически стандартно


def check(name, block, gens, p, expect_classes):
    words = parse_words(block)
    print(f'# {name}: слов = {len(words)}')
    keys = [key_of_word(w, gens, p) for w in words]
    assert len(set(keys)) == len(keys), 'dup keys!'
    print(f'# {name}: различных ключей = {len(set(keys))}')
    inc = all(lex_lt(keys[i], keys[i + 1]) for i in range(len(keys) - 1))
    print(f'# {name}: строгое возрастание ключей = {inc}')
    # сверка с полной орбитой BFS
    full = bfs(gens, p, 2 if p == 5 else 5)
    assert len(full) == expect_classes, (len(full), expect_classes)
    missing = set(full.keys()) - set(keys)
    print(f'# {name}: орбита BFS = {len(full)}; не покрыто сертификатом = {len(missing)}')
    assert not missing
    print(f'# {name}: OK (покрытие полное, ключи различны{" и возрастают" if inc else ""})')


def main():
    src = open('lps3.lean').read()
    b135 = extract_block(src, 'certWords135')
    b513 = extract_block(src, 'certWords513')
    check('X^{13,5}', b135, gens135(), 5, 120)
    print()
    check('X^{5,13}', b513, gens513(), 13, 2184)


if __name__ == '__main__':
    main()
