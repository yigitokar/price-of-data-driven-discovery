"""Finite samples, an agent that searches 24 questions in a randomized experiment (paper, table "search").
Four yes/no attributes (8 subgroups) x three outcomes; the agent names the question with the largest t-statistic if it exceeds 1.645.
Every variable takes few values, so files are stored as counts over 1,024 cells and all draws are exact; the cost does not depend on N.
Kernel K_{H,d}: rows with score 0 have acceptance probability p = d/|H| whatever lambda is, so the other rows are drawn first and the number of zero rows is accepted with
a binomial probability divided by its maximum, which is free of lambda. Rows are then spread over cells by (exact) multivariate hypergeometric draws.
usage: search_rct.py N m h seed runs   ->  out/search_N_m_h_seed.csv   (one line per run)"""
import sys, itertools as it, numpy as np
from scipy.special import gammaln
from scipy.stats import norm
A = np.array(list(it.product(*[(0, 1)]*4))); SP = np.array([.03, .1, .25, 1.]); PS = np.array([.35, .35, .2, .1]); TS = np.array([.2, .45, .7, .95]); PT = np.array([.2, .3, .3, .2])
CELL = [(a, t, y, i, j) for a in range(16) for t in (-1, 1) for y in (0, 1) for i in range(4) for j in range(4)]; at, T, Y, I, J = (np.array(x) for x in zip(*CELL)); c = np.array([.3, SP@PS, TS@PT]); b = np.maximum(c, 1-c)
Yk = np.stack([Y, SP[I], TS[J]], 1); R = (Yk-c)*T[:, None]/b; M = np.concatenate([A[at], 1-A[at]], 1); X = (R[:, :, None]*M[:, None, :]).reshape(len(CELL), 24)      # question = (outcome, subgroup), outcome 0 = yes/no
def law(eff): p = np.where(Y == 1, .3+eff*T*(A[at, 0] == 1), .7-eff*T*(A[at, 0] == 1)); return p*PS[I]*PT[J]/32
S1 = np.sqrt(law(0.)@X[:, 0]**2); TRUE = np.zeros(24, bool); TRUE[:8] = True; TRUE[4] = False          # the effect sits in subgroup attribute-0 = 1; every yes/no question except its complement has a true effect
def lb(n, k): return gammaln(n+1)-gammaln(k+1)-gammaln(n-k+1)
def pick(n):                                                          # n: (..., cells) counts
    t = (n@X)/np.sqrt(n@X**2); q = t.argmax(-1); return np.where(np.take_along_axis(t, q[..., None], -1)[..., 0] > 1.645, q, -1)
def secret(rng, l):
    while True:
        x = rng.uniform(-l, l)
        if rng.random() < np.cos(np.pi*x/2/l)**2: return x
def spread(rng, h, k):                                                # k (B) rows out of the cells h, at random
    out = np.zeros((len(k), len(h)), int); left, tot = k.copy(), h.sum()
    for i, a in enumerate(h[:-1]): tot -= a; out[:, i] = rng.hypergeometric(a, tot, left) if a else 0; left = left-out[:, i]
    out[:, -1] = left; return out
def kernel(rng, H, x, d, l, B):
    """B exact draws (lambda, D as cell counts) from K_{H,d} for the score x"""
    N = H.sum(); p = d/N; val, inv = np.unique(x, return_inverse=True); h = np.bincount(inv, H).astype(int); z = int(np.where(val == 0)[0][0]); o = np.arange(len(val)) != z; n0 = h[z]
    g = np.linspace(-l, l, 801); dl = g[1]-g[0]; ll = lambda u: (h*np.log1p(p*np.outer(u, val))).sum(1); dv = (h*p*val/(1+p*np.outer(g, val))).sum(1); U = (ll(g)+np.maximum(dv, 0)*dl)[:-1]; w = np.exp(U-U.max()); w /= w.sum()
    k0 = min(int(np.floor((n0+1)*p)), n0); f = lambda k: lb(n0, k)+k*np.log(p)+(n0-k)*np.log1p(-p); top = f(k0); L, K, got = [], [], 0
    while got < B:
        j = rng.choice(len(w), 8*B, p=w); u = g[j]+rng.random(8*B)*dl; u = u[(np.log(rng.random(8*B)) < ll(u)-U[j]) & (rng.random(8*B) < np.cos(np.pi*u/2/l)**2)]
        pi = p*(1+np.outer(u, val[o]))/(1+p*np.outer(u, val[o])); k = rng.binomial(h[o], pi); r = d-k.sum(1); ok = (r >= 0) & (r <= n0); u, k, r = u[ok], k[ok], r[ok]; a = f(r)-top; assert (a <= 1e-9).all(); s = np.log(rng.random(len(r))) < a
        F = np.zeros((s.sum(), len(val)), int); F[:, o] = k[s]; F[:, z] = r[s]; L.append(u[s]); K.append(F); got += s.sum()
    L, K = np.concatenate(L)[:B], np.concatenate(K)[:B]; D = np.zeros((B, len(H)), int)
    for v in range(len(val)): i = np.where((inv == v) & (H > 0))[0]; D[:, i] = spread(rng, H[i], K[:, v]) if len(i) else 0
    return L, D
def one(rng, N, m, h, want=60, cap=12000, step=1000):
    """All methods see the same N rows. The tilt tests use the proposals up to the 60th that is kept, or 12,000 proposals."""
    eff = h*S1/np.sqrt(N)*2*b[0]; pr = law(eff); real = TRUE & (h > 0); n = N-m                                                 # E X_q = eff/(2 b) in the affected subgroup: h full-sample standard errors (s.e. under the null)
    S, Rm = rng.multinomial(n, pr), rng.multinomial(m, pr); full = S+Rm; a = spread(rng, full, np.array([N//2]))[0]; e = full-a; q = int(pick(a)); sp = q >= 0 and e@X[:, q] > 1.645*np.sqrt(e@X[:, q]**2)
    t = (full@X)/np.sqrt(full@X**2); qb = int(t.argmax()); bf = t[qb] > norm.isf(.05/24); out = [t[qb] > 1.645, q >= 0, sp, sp and real[q], bf, bf and real[qb]]
    q = int(pick(S))
    if q < 0: return out+[0]*8
    x = X[:, q]; l = min(1., (2*np.pi**2*N**2/(m**3*.05))**(1/3)); cc = 1/(1+l); lam = secret(rng, l); D = rng.binomial(Rm, cc*(1+lam*x)); d = int(D.sum()); H = S+D; k = m-d; W = (Rm-D)@x; ks, done, kept = [], 0, 0; assert d > 0
    while done < cap and kept < want:
        L, Ds = kernel(rng, H, x, d, l, step); at = np.where(pick(H-Ds) == q)[0]
        if kept+len(at) >= want: at = at[:want-kept]; done += int(at[-1])+1
        else: done += step
        ks.append(L[at]); kept += len(at)
    v = np.concatenate(ks); u = rng.random(); s2, s3 = Rm@x**2/m, Rm@x**3/m; mean = -v/l*s2; var = np.maximum(s2-v/l*s3-mean**2, 0); Ws = k*mean+np.sqrt(k*var)*rng.standard_normal(len(v)); assert len(v) <= want
    ex, co = ((v < lam).sum()+u)/(len(v)+1) <= .05, ((Ws > W).sum()+u*(1+(Ws == W).sum()))/(len(v)+1) <= .05
    return out+[1, ex, ex and real[q], co, co and real[q], len(v)/done, done, len(v) >= want]
if __name__ == '__main__':
    N, m, h, seed, runs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); rng = np.random.default_rng([N, m, int(10*h), seed])
    np.savetxt(f'out/search_{N}_{m}_{h:g}_{seed}.csv', np.array([one(rng, N, m, h) for _ in range(runs)], float), fmt='%.6g', header='full_asks,split_asks,split_rejects,split_true,bonf_rejects,bonf_true,asks,exact_rejects,exact_true,completed_rejects,completed_true,return,reruns,reached60')
