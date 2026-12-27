"""Reads out/ and pilot/ and writes the table bodies used by the paper (tables/*.tex) and all numbers quoted in the text (tables/numbers.txt)."""
import glob, json, numpy as np, collections, sys, os
os.makedirs('tables', exist_ok=True); log = open('tables/numbers.txt', 'w')
def say(*a): print(*a); print(*a, file=log)
d2 = lambda x: f'{x:.2f}'.lstrip('0') if abs(x) < .995 else f'{x:.2f}'
d3 = lambda x: f'{x:.3f}'.lstrip('0')
num = lambda n: f'{int(n):,}'.replace(',', '{,}')
def write(name, rows): open(f'tables/{name}.tex', 'w').write('\n'.join(rows)+'\n')
# ---- one question
def oneq(pat):
    A = collections.OrderedDict(); runs = 0; head = ''
    for f in sorted(glob.glob(f'out/oneq_{pat}_[0-9].txt')):
        L = open(f).read().split('\n'); head = L[0]; runs += int(head.split('runs=')[1].split()[0])
        for l in L[2:]:
            if l: k, *v = l.split(';'); v = np.array(v, float); A[k] = A.get(k, 0)+np.r_[v[:4], v[4]*v[0]]
    return A, runs, head
ENV = {'always': .804, 't>1.645': None}
from scipy.stats import norm
s_ = norm.sf(1.645); ENV = {'always': norm.sf(1.6449-2.5), 't>1.645': norm.sf(norm.isf(.05*norm.sf(1.6449))-2.5)/norm.sf(1.6449-2.5)}; rows = []
w = np.linspace(-8, 14, 220001); f0 = norm.sf((1.6449-np.sqrt(.5)*w)/np.sqrt(.5))*norm.pdf(w); f1 = f0*np.exp(2.5*w-3.125); up = np.cumsum(f0[::-1])[::-1]; HALF = f1[up <= .05*up[0]].sum()/f1.sum()      # Theorem 4(b) with f = 1/2 for t > 1.645
for N, m, sh in ((10**5, 5000, '5'), (10**6, 20000, '2'), (10**7, 100000, '1'), (10**8, 600000, '.6'), (2000, 1000, '50'), (10**4, 5000, '50'), (10**5, 50000, '50')):
    A, runs, head = oneq(f'power_{N}_{m}')
    if not A: continue
    if N == 2000: rows.append('\\midrule')
    th = head.split('theory_always=')[1]; say(f'one question N={N} m={m} runs={runs} predicted (always) {th}')
    for i, k in enumerate(('always', 't>1.645')):
        a = A[k]; r = a[1:4]/a[0]; say(f'   {k:8s} asks {a[0]/runs:.3f} exact {r[0]:.3f} completed {r[1]:.3f} split {r[2]:.3f} se {np.sqrt(.25/a[0]):.3f} | names and confirms: exact {a[1]/runs:.3f} completed {a[2]/runs:.3f} split {a[3]/runs:.3f} kept {a[4]/a[0]:.0f}')
        rows.append((f'{num(N)} & {sh}\\%' if i == 0 else ' & ')+f' & {"always" if i == 0 else "if $t>1.645$"} & {d2(a[0]/runs)} & {d2(r[0])} & {d2(r[1])} & {d2(r[2])} & {d2(HALF if sh == "50" and k != "always" else ENV[k])}\\\\')
write('one', rows)
rows = []
for law, nm in (('two-point', 'Two values'), ('skewed-5-point', 'Skewed'), ('rare-loss', 'Rare large loss')):
    A, runs, head = oneq(f'size_{law}')
    if not A: continue
    say('size', law, runs)
    for i, (k, lab) in enumerate((('always', 'always'), ('t>0.5', '$t>0.5$'), ('t>1.645', '$t>1.645$'), ('adversary (parity)', 'parity'), ('low variance & t>0', 'small second moment, $t>0$'), ('hides big wins (t<1)', '$t<1$'))):
        if k not in A: rows.append(f' & {lab} & 0 & & & & \\\\'); continue
        a = A[k]; r = a[1:4]/a[0]; se = np.sqrt(.0475/a[0]); say(f'   {k:22s} asks {a[0]/runs:.3f} exact {r[0]:.4f} completed {r[1]:.4f} split {r[2]:.4f} se {se:.4f}'); rows.append(f'{nm if i == 0 else ""} & {lab} & {d2(a[0]/runs)} & {d3(r[0])} & {d3(r[1])} & {d3(r[2])} & {d3(se)}\\\\')
    rows.append('\\midrule')
write('size', rows[:-1])
# ---- unstable agent
C = (0, -1, -2, -3); U = {c: np.sum([np.loadtxt(f)[:5] for f in glob.glob(f'out/unstable_{c}_[0-9].txt')], 0) for c in C}; n_ = {c: len(glob.glob(f'out/unstable_{c}_[0-9].txt')) for c in C}
if all(n_[c] for c in C):
    T = {c: oneq(f'unstable_{c}')[0]['unstable'] for c in C if oneq(f'unstable_{c}')[0]}
    write('unstable', ['Reruns on subsamples, limit $b/n\\to0$ & '+' & '.join(d3(U[c][4]/n_[c]) for c in C)+'\\\\', 'Same, $n=10{,}000$, $b=500$: corrected $p$-value & '+' & '.join(d3(U[c][2]/U[c][1]) for c in C)+'\\\\', 'Same: upper confidence bound & '+' & '.join(d3(U[c][3]/U[c][1]) for c in C)+'\\\\', 'Secret tilt, $8{,}000+2{,}000$ rows (theory: $.050$) & '+' & '.join(d3(T[c][1]/T[c][0]) for c in C)+'\\\\'])
    for c in C: say(f'unstable c={c} asked {U[c][1]:.0f} limit {U[c][4]/n_[c]:.4f} corrected {U[c][2]/U[c][1]:.4f} upper {U[c][3]/U[c][1]:.4f} (se {np.sqrt(U[c][2]/U[c][1]*(1-U[c][2]/U[c][1])/U[c][1]):.4f}, {np.sqrt(U[c][3]/U[c][1]*(1-U[c][3]/U[c][1])/U[c][1]):.4f}) | tilt {T[c][1]/T[c][0]:.4f} (se {np.sqrt(.0475/T[c][0]):.4f}, {T[c][0]:.0f} cases)')
# ---- limit of a search
L = np.genfromtxt('out/limit.csv', delimiter=',', names=True); rows = []
for r in L:
    e = 60/r['return_median']; e = round(e, -2) if e < 10**4 else round(e, -3)
    if r['h'] == 3.5: rows.append(f"{num(r['K'])} & {d2(r['tilt'])} & {d2(r['split'])} & {d2(r['bonferroni'])} & {num(e)}\\\\")
    say('limit', dict(zip(L.dtype.names, r)), 'reruns for 60 kept', e)
write('limit', rows)
# ---- searching agent, finite samples
rows = []; lim = open('out/limit_design.txt').read()
for N, m, sh in ((4000, 1200, 30), (20000, 8000, 40), (100000, 22000, 22), (10**6, 70000, 7)):
    o = {h: np.concatenate([np.loadtxt(f) for f in sorted(glob.glob(f'out/search_{N}_{m}_{h}_*.csv'))]) for h in ('3.5', '0')}
    a, z = o['3.5'], o['0']; n = len(a); ask = a[:, 6] > 0; f = lambda c: a[:, c].mean(); se = lambda c: a[:, c].std(ddof=1)/np.sqrt(n); za = z[:, 6] > 0; df = lambda c, e: f'{np.mean(a[:, c]-a[:, e]):.3f} ({np.std(a[:, c]-a[:, e], ddof=1)/np.sqrt(n):.3f})'
    rows.append(f'{num(N)} & {sh}\\% & {d2(f(8))} & {d2(f(10))} & {d2(f(3))} & {d2(f(5))} & {num(round(np.median(a[ask, 12]), -2))} & {d3(z[za, 7].mean())} & {d3(z[za, 9].mean())}\\\\')
    say(f'search N={N} m={m} runs={n}, {len(z)}: exact {f(8):.3f} completed {f(10):.3f} split {f(3):.3f} bonf {f(5):.3f} se<= {max(se(c) for c in (8,10,3,5)):.3f}; same data: exact-split {df(8, 3)} completed-split {df(10, 3)} exact-bonferroni {df(8, 5)} | asks {ask.mean():.2f}, return median {np.median(a[ask,11]):.4f} mean {a[ask,11].mean():.4f}, reruns median {np.median(a[ask,12]):.0f} mean {a[ask,12].mean():.0f}, reached 60 among asked {a[ask,13].mean():.2f} | null: asks {za.mean():.2f} n={za.sum()} exact {z[za, 7].mean():.4f} completed {z[za, 9].mean():.4f} split {z[z[:,1]>0,2].mean():.4f} se {np.sqrt(.0475/za.sum()):.4f} bonferroni {z[:,4].mean():.4f}, given t > 1.645 {z[z[:,0]>0,4].mean():.4f}')
write('search', rows)
# ---- program search over 10,615 pairs
G = {}
for m, e in ((2000, 1), (2000, 0), (5000, 1)):
    F = sorted(glob.glob(f'pilot/out/grid_{m}_{e}_*.npy'))
    if not F: continue
    o = np.concatenate([np.load(f) for f in F]); n = len(o); g = lambda x: f'{x.mean():.3f} ({x.std(ddof=1)/np.sqrt(n):.3f})'; a, b, c = (o[:, 8], o[:, 9], o[:, 10]) if e else (1, 1, 1)
    G[m, e] = [n]+[g(x) for x in (o[:, 0]*a, o[:, 1]*a, o[:, 6]*b, o[:, 7]*c, o[:, 2], o[:, 3]*a, o[:, 4]*a, o[:, 5])]
    say(f'program search, secret {m}, {"effect: names a true effect and confirms" if e else "no effect: rejects"}, {n} runs | plain exact {g(o[:,0]*a)} completed {g(o[:,1]*a)} return {g(o[:,2])} | weighted exact {g(o[:,3]*a)} completed {g(o[:,4]*a)} return {g(o[:,5])} | split {g(o[:,6]*b)} Bonferroni {g(o[:,7]*c)}')
if (2000, 1) in G and (5000, 1) in G:
    f = lambda x: ' '.join(y.replace('0.', '.') for y in x.split())
    write('grid', [f'{nm} & {f(G[2000, 1][i])} & {f(G[5000, 1][i])}\\\\' for i, nm in ((1, 'Exact'), (2, 'Completed'), (6, 'Exact, weighted reruns'), (7, 'Completed, weighted reruns'), (3, 'Half split'), (4, 'Bonferroni, all rows'))]+['\\midrule', f'Share of reruns that return & {f(G[2000, 1][5])} & {f(G[5000, 1][5])}\\\\', f'Same, weighted & {f(G[2000, 1][8])} & {f(G[5000, 1][8])}\\\\', f'Experiments & {G[2000, 1][0]} & {G[5000, 1][0]}\\\\'])
# ---- weighted reruns
for h in ('2.5', '0'):
    o = np.array([np.loadtxt(f) for f in glob.glob(f'out/weighted_{h}_[0-9].txt')])
    if len(o): n = o[:, 0].sum(); say(f'weighted reruns h={h}: {n:.0f} cases, plain {o[:,1].sum()/n:.3f} weighted {o[:,2].sum()/n:.3f} (se {np.sqrt(.25/n):.3f}) return {o[:,3].mean():.3f} -> {o[:,4].mean():.3f}')
