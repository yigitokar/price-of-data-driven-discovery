"""The four samplers used in this package against full enumeration of K_{H,d}: pools of 7 rows (d = 3, all 35 subsets, 6 ranges of lambda, the cos^2 density). Rows with equal scores are told apart where the sampler does so.
Then the two row-level samplers on a pool of 3,000 rows, against the mean and variance of lambda from the exact marginal density (Poisson-binomial recursion on a grid of 401 values). Output: out/check_kernel.txt"""
import sys, itertools as it, numpy as np; from scipy.stats import chi2; sys.path.insert(0, 'pilot')
import search_rct as s, one_question as o; from kernel_rows import replicas, replicas_zero
rng = np.random.default_rng(4); l, d, B = .9, 3, 200000; e = np.linspace(-l, l, 7); g = np.linspace(-l, l, 60001); g = (g[1:]+g[:-1])/2; bn = np.digitize(g, e)-1; pr = np.cos(np.pi*g/2/l)**2; F = open('out/check_kernel.txt', 'w')
def say(*a): print(*a); print(*a, file=F)
def compare(name, x, lab, L, D):                                      # x: scores of the 7 rows, lab: labels (rows with the same label are not told apart), D: counts by label
    P = {}; L, D = L[:B], D[:B]
    for c in it.combinations(range(7), 3):
        w = pr*np.prod([1+g*x[i] for i in c], 0); k = tuple(np.bincount([lab[i] for i in c], minlength=max(lab)+1))
        for b in range(6): P[k, b] = P.get((k, b), 0)+w[bn == b].sum()
    z = sum(P.values()); O = {}
    for k, j in zip(map(tuple, D), np.digitize(L, e)-1): O[k, j] = O.get((k, j), 0)+1
    assert set(O) <= set(P); n = len(L); c = sum((O.get(k, 0)-n*v/z)**2/(n*v/z) for k, v in P.items()); say(f'{name}: {n} draws, chi-square {c:.1f} on {len(P)-1} df, p = {chi2.sf(c, len(P)-1):.3f}')
x = s.X[:, 0]; nz, zr = np.where(x != 0)[0], np.where(x == 0)[0]; cells = [nz[0], nz[5], nz[40], nz[90], zr[0], zr[1], zr[1]]; H = np.bincount(cells, minlength=1024); L, D = s.kernel(rng, H, x, d, l, B); u = np.unique(cells); compare('search_rct.kernel', x[cells], [int(np.where(u == c)[0][0]) for c in cells], L, D[:, u])
q = o.Sim('skewed 5-point', 10, 5, 0, l, 5); H = np.array([[1, 0], [1, 0], [0, 1], [1, 1], [1, 1]]); L, S = q.replicas(H, d, B); compare('one_question.replicas', np.repeat(q.v, H.sum(1)), [0, 2, 5, 6, 7, 8, 9], L, (H-S).reshape(B, -1))
y = np.array([.9, -.8, .5, -.3, .1, 0, 0]); L, D = replicas(rng, y, d, l, B, nC=4); compare('kernel_rows.replicas', y, list(range(7)), L, D.astype(int)); L, D = replicas_zero(rng, y, d, l, B); compare('kernel_rows.replicas_zero', y, list(range(7)), L, D.astype(int))
y = np.where(rng.random(3000) < .3, rng.uniform(-1, 1, 3000), 0); p = .2; v = np.linspace(-l, l, 401)[1:-1]; pi = p*(1+np.outer(v, y))/(1+p*np.outer(v, y)); Q = np.zeros((len(v), 602)); Q[:, 0] = 1
for i in range(3000): Q[:, 1:601] = Q[:, 1:601]*(1-pi[:, i:i+1])+Q[:, :600]*pi[:, i:i+1]; Q[:, 0] *= 1-pi[:, i]
w = np.log1p(p*np.outer(v, y)).sum(1); w = np.exp(w-w.max())*np.cos(np.pi*v/2/l)**2*Q[:, 600]; w /= w.sum(); m1 = w@v; m2 = w@(v-m1)**2
for nm, f, B in (('replicas', replicas, 6000), ('replicas_zero', replicas_zero, 30000)):
    L, D = f(rng, y, 600, l, B); assert (D.sum(1) == 600).all(); r = (L-m1)**2; say(f'kernel_rows.{nm}, 3,000 rows, {len(L)} draws: mean of lambda {L.mean():.4f}, exact {m1:.4f} ({(L.mean()-m1)/np.sqrt(m2/len(L)):.2f} standard errors); variance {r.mean():.4f}, exact {m2:.4f} ({(r.mean()-m2)/(r.std()/np.sqrt(len(L))):.2f})')
