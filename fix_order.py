#!/usr/bin/env python3.10
"""fix_order.py: переносит СЕКЦИЮ F4 (mk0-леммы) в конец witness_p23.lean
(после KD-части, перед финальным end WitnessP23), т.к. она ссылается на KD-леммы."""
W = 'ath/lean/witness_p23.lean'
with open(W, encoding='utf-8') as f:
    lines = f.read().splitlines()

# маркеры F4-блока
start_marker = '-- СЕКЦИЯ F4: классы идеалов'
end_marker = '-- ВЛИТО из kd23_tmp.lean'
start = end = None
for i, line in enumerate(lines):
    if start_marker in line:
        start = i - 1  # строка '-- ====...' перед маркером
    if end_marker in line and start is not None:
        end = i
        break
assert start is not None and end is not None, (start, end)
# отступ до начала: строка start должна быть '-- ===' разделителем
block = lines[start:end]
# убрать возможные пустые строки в начале блока
while block and block[0].strip() == '':
    block.pop(0)
rest = lines[:start] + lines[end:]

# вставить block перед последним 'end WitnessP23'
idx = None
for i in range(len(rest) - 1, -1, -1):
    if rest[i].strip() == 'end WitnessP23':
        idx = i
        break
assert idx is not None
merged = rest[:idx] + block + rest[idx:]
with open(W, 'w', encoding='utf-8') as f:
    f.write('\n'.join(merged) + '\n')
print(f'moved F4 block ({len(block)} lines) to end, before line {idx + 1}')
