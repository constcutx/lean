#!/usr/bin/env python3.10
"""merge_kd.py: вливает содержимое kd23_tmp.lean (без import/namespace-обвязки)
в witness_p23.lean перед его финальным 'end WitnessP23'."""
import os

KD = 'ath/lean/kd23_tmp.lean'
W = 'ath/lean/witness_p23.lean'

with open(KD, encoding='utf-8') as f:
    kd = f.read().splitlines()

# ищем начало контента: строка '-- ====...' после 'namespace WitnessP23'
start = None
for i, line in enumerate(kd):
    if line.strip() == 'namespace WitnessP23':
        start = i + 2  # пропустить пустую строку после namespace
        break
if start is None:
    raise SystemExit('namespace not found in kd23_tmp')
# убрать последнюю строку 'end WitnessP23'
end = None
for i in range(len(kd) - 1, -1, -1):
    if kd[i].strip() == 'end WitnessP23':
        end = i
        break
if end is None:
    raise SystemExit('end not found in kd23_tmp')
content = kd[start:end]
# убрать хвостовые пустые строки
while content and content[-1].strip() == '':
    content.pop()

with open(W, encoding='utf-8') as f:
    w = f.read().splitlines()

# найти последний 'end WitnessP23'
idx = None
for i in range(len(w) - 1, -1, -1):
    if w[i].strip() == 'end WitnessP23':
        idx = i
        break
if idx is None:
    raise SystemExit('end WitnessP23 not found in witness_p23')

# добавить разделитель-комментарий
sep = ['', '-- =====================================================================', '-- ВЛИТО из kd23_tmp.lean (Kummer-Dedekind часть, субагент 1788860966_a893a8)', '-- =====================================================================']
merged = w[:idx] + sep + content + w[idx:]
with open(W, 'w', encoding='utf-8') as f:
    f.write('\n'.join(merged) + '\n')

print(f'merged: inserted {len(content)} lines before line {idx + 1}')
