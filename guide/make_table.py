"""Table of the reading guide from the outputs of check_steps.py (A0 ... A6)."""
import re, math
rows = []
for i in range(7):
    t = open(f'guide/checks_A{i}.txt').read(); g = lambda p: re.search(p, t)[1]; z = lambda x: re.sub(r'^0\.', '.', x)
    e = round(math.log10(float(g(r' N=([\d.e+]+) ')))); m = format(int(g(r' m=(\d+)')), ',').replace(',', '{,}'); l = z('%g' % float(g(r' l=([\d.]+)'))); q = g(r'sqrt N=([\d.]+)')
    v = [z('%.2f' % float(g(p))) for p in (r'TV0 ([\d.]+)', r'TVh ([\d.]+)', r'LR ([\d.]+)', r'Lam ([\d.]+)')]+[z('%.3f' % float(g(r'ask ([\d.]+)')))]+[z('%.2f' % float(g(p))) for p in (r'power ([\d.]+)', r'limit ([\d.]+)')]
    rows.append(f'$10^{e}$ & {m} & {l} & {q} & '+' & '.join(v)+r'\\'+(r'\midrule' if i == 3 else ''))
open('guide/checks_table.tex', 'w').write('\n'.join(rows)+'\n'); print('\n'.join(rows))
