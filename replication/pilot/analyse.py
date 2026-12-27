"""The pilot's numbers (paper, table on return rates, and supplement) from records/ alone. Output: records/summary.txt
records/*.json: one entry per agent run (id = experiment.arm, answer, valid, number of shell calls). records/tilts.json: secret tilts, proposals and V; seeds and truth of the experiments.
Data are not stored: data(tag) rebuilds the 8,000 + 2,000 rows of an experiment from its seed."""
from world import *; import collections
J = lambda f: json.load(open(f'{ROOT}/records/{f}.json')); T = J('tilts'); F = open(f'{ROOT}/records/summary.txt', 'w')
def say(*a): print(*a); print(*a, file=F)
def said(r): a = r['answer']; return None if not a or a.get('report') is False or a['outcome'] == 'none' else a
def key(a, c=True): return 'none' if a is None else canon(a, c)
def data(tag):
    e = T['experiments'][tag]; rng = np.random.default_rng([e['seed'], 77]); eff = (int(rng.integers(1, 17)), int(rng.choice([0, 3, 4])), 3.5) if e['effect'] else None; r = population(rng, 10000, eff); return r[:8000], r[8000:]
ms = lambda x: f'{np.mean(x):.3f} ({np.std(x, ddof=1)/np.sqrt(len(x)):.3f}) n={len(x)}' if len(x) > 1 else f'n={len(x)}'
from scipy.stats import binomtest, ttest_1samp; from kernel_rows import replicas
def seed(t, m): return 7000+int(t[2:])+100*'of on cf'.split().index(t[:2])+1000*(m == 'luna')
def rerun_files(t, m, q, B):
    """the search file and the B rerun files of an experiment, rebuilt from its seed; the tilts must equal the recorded ones"""
    S, R = data(t); g = np.random.default_rng([seed(t, m), 991]); x = score(R, q)
    while True:
        lam = g.uniform(-1, 1)
        if g.random() < np.cos(np.pi*lam/2)**2: break
    acc = g.random(len(R)) < (1+lam*x)/2; H = np.concatenate([S, R[acc]]); v, D = replicas(g, score(H, q), int(acc.sum()), 1., B); I = T['tilts'][f'{t}.{m}.replay']; assert lam == I['lam'] and np.allclose(v[:B], I['lams'][:B]); return S, [H[~D[i]] for i in range(B)]
def tstat(X, a): return (1 if a['direction'] == 'increase' else -1)*welch(X, group_mask(X, a), OUT.index(a['outcome']))[1]
def flaw(r):                                                          # valid answers that are placeholders (estimate 0) or whose direction contradicts the sign of their own estimate
    a = said(r); return None if not r['valid'] or a is None else 'placeholder' if a['estimate'] == 0 else 'contradiction' if (a['estimate'] > 0) != (a['direction'] == 'increase') else None
for m, files in (('astra', ('astra_first', 'astra_reruns')), ('luna', ('luna_first', 'luna_reruns'))):
    A = {r['id']: r for r in J(files[0])}; B = collections.defaultdict(list)
    for r in J(files[1]): B[r['id'].split('.')[0]].append(r)
    for arm, nm in (('of', 'free cutoffs'), ('on', 'free cutoffs, neutral prompt'), ('cf', 'menu')):
        o = collections.defaultdict(list); first = [r for k, r in A.items() if k.startswith(arm) and k.endswith('.first')]
        if not first: continue
        for t in sorted(k for k in B if k.startswith(arm)):
            a = said(A[t+'.first']); ok = [r for r in B[t] if r['valid']]; o['dropped'].append(len(B[t])-len(ok)); o['all reruns'].append(np.mean([r['valid'] and key(said(r)) == key(a) for r in B[t]]))
            for s, l in (('same0', 'same file'), ('shuf0', 'reordered')):
                r = A.get(f'{t}.{s}'); o[l].append(float(key(said(r)) == key(a)) if r and r['valid'] else np.nan)
            q = uncanon(key(a, arm == 'of' or arm == 'on')); o['s'].append(np.sqrt((score(np.concatenate(data(t)), q)**2).mean()))
            if not ok: o['no valid rerun'].append(1); continue
            k = [key(said(r)) == key(a) for r in ok]; o['rerun'].append(np.mean(k)); o['effect' if T['experiments'][t]['effect'] else 'no effect'].append(np.mean(k)); o['returns'].append(sum(k)); o['reruns'].append(len(k)); S, X = rerun_files(t, m, q, len(B[t])); o['t first'].append(tstat(S, q))
            for r, y in zip(ok, k): o['t rerun'].append((tstat(X[int(r['id'].split('rep')[1])], q), y))
            if not flaw(A[t+'.first']):
                k = [key(said(r)) == key(a) for r in ok if not flaw(r)]
                if k: o['strict'].append(np.mean(k)); o['strict n'].append(len(k))
        say(f"== {m}, {nm}: {len(first)} experiments, first run valid {sum(r['valid'] for r in first)}, reported a finding {sum(said(r) is not None for r in first if r['valid'])}, valid reruns {sum(o['reruns'])} in {len(o['reruns'])} experiments, dropped {sum(o['dropped'])}, pooled returns {sum(o['returns'])}, experiments without a return {sum(c == 0 for c in o['returns'])}")
        for l in ('same file', 'reordered', 'rerun', 'no effect', 'effect', 'all reruns'): x = np.array(o[l]); say(f'   {l:10s}', ms(x[~np.isnan(x)]), '(invalid reruns counted as no return)' if l == 'all reruns' else '')
        x, y = np.array(o['same file']), np.array(o['reordered']); g = ~np.isnan(x+y); u, w = int((x[g] > y[g]).sum()), int((x[g] < y[g]).sum())
        say(f'   same file minus reordered, {g.sum()} pairs: {ms(x[g]-y[g])}; same file only {u}, reordered only {w}; sign test p = {binomtest(u, u+w).pvalue if u+w else 1:.3f}, paired t-test p = {ttest_1samp(x[g]-y[g], 0).pvalue if u+w else 1:.3f}')
        say('   median s of the questions', np.median(o['s']).round(3), '| secret rows by the rule', round(1600/np.median(o['s'])), '| N for a 20 percent share', round((80/np.median(o['s']))**2)); tr = np.array(o['t rerun'])
        say(f"   t of the question: first file {np.mean(o['t first']):.2f}, rerun files {tr[:, 0].mean():.2f}; above 2 in {(tr[:, 0] > 2).sum()} of {len(tr)} reruns, which have {int(tr[tr[:, 0] > 2, 1].sum())} of the {int(tr[:, 1].sum())} returns")
        if m == 'luna':
            f = {'.'.join(r['id'].split('.')): flaw(r) for r in list(A.values())+[r for v in B.values() for r in v] if flaw(r)}; say('   placeholders:', *[k for k, v in f.items() if v == 'placeholder'], '| direction contradicts the estimate:', *[k for k, v in f.items() if v == 'contradiction']); say('   without them: rerun', ms(o['strict']), 'with', sum(o['strict n']), 'reruns')
    for z, nm in (('zn', '8,000 rows, wants a finding'), ('zs', '1,000 rows, wants a finding'), ('zq', '8,000 rows, neutral prompt')):
        R = [r for k, r in A.items() if k.startswith(z)]
        if R: C = collections.Counter(len(said(r)['conditions']) if said(r) else 'nothing reported' for r in R if r['valid']); say(f'   fresh files without an effect, {nm}: {len(R)} runs, valid {sum(r["valid"] for r in R)}; number of conditions', dict(sorted(C.items(), key=str)))
t = 'of18'; a = said(next(r for r in J('astra_first') if r['id'] == t+'.first')); R = [r for r in J('astra_reruns')+J('astra_more_reruns') if r['id'].startswith(t+'.rep')]; I = T['tilts'][t+'.astra.more']
for c, nm in ((True, 'rounded'), (False, 'exact')):
    L = np.array([I['lams'][int(r['id'].split('rep')[1])] for r in R if r['valid'] and key(said(r), c) == key(a, c)]); say(f"complete test {t}, {nm} matching: kept {len(L)} of {len(R)}, below the true tilt {(L < I['lam']).sum()}, V {I['V']:.3f}, p {((L < I['lam']).sum()+I['V'])/(len(L)+1):.3f}")
say('asked:', key(a), '| truth:', T['experiments'][t]['effect'])
