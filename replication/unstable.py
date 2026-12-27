"""Paper, table "unstable": size given that the question is asked, nominal .05, of the rerun correction of arXiv 2611.23174 for an agent with a fixed raw cutoff.
n = 10,000 rows, score 1 / -.25 (prob .2 / .8, a null), independent feature W ~ Bern(.37); the agent asks iff mean(W) > tau or t > 1.645; the full-sample mean of W lies -c standard errors below tau (c <= 0).
Reruns: subsamples of b = 500 rows without replacement, 100 per stratum. (i) limit b/n -> 0, unlimited reruns (closed form); (ii) corrected p-value, their eq. (12); (iii) their decision rule in the
simulations: reject if the one-sided 95% upper bound for the corrected p-value is below .05 (their Section 3.5: signed root of the likelihood ratio, Berger-Boos region with beta = .005).
usage: unstable.py c seed files   -> out/unstable_c_seed.txt: c, asked, rejections of (ii), rejections of (iii), limit (i), rejections of (iii) if only t = .05 were tested"""
import sys, numpy as np
from scipy.stats import norm, binom, beta as Be
n, b, B, pw, bt, g2 = 10000, 500, 100, .37, .005, .05; K = np.arange(B+1); X_1, X_0 = np.meshgrid(K, K, indexing='ij'); LEVELS = (.05, .055, .06, .07, .08, .1, .12, .15, .2, .25, .3, .4, .5, .6, .7, .8, .9)
t = lambda k, N: (k-.25*(N-k))/(.5*np.sqrt(N))
def ll(k, a): a = np.clip(a, 1e-12, 1-1e-12); return k*np.log(a)+(B-k)*np.log1p(-a)
def root(R):                                                          # signed root S(x1, x0) of the likelihood ratio for a1 = R a0; large values: a1/a0 above R
    lo, hi = np.zeros(X_1.shape), np.full(X_1.shape, min(1., 1/R))
    for _ in range(50): m = (lo+hi)/2; d = (X_1+X_0)/np.maximum(m, 1e-300)-(B-X_1)*R/np.maximum(1-R*m, 1e-300)-(B-X_0)/np.maximum(1-m, 1e-300); lo, hi = np.where(d > 0, m, lo), np.where(d > 0, hi, m)
    m = (lo+hi)/2; lr = 2*(ll(X_1, X_1/B)+ll(X_0, X_0/B)-ll(X_1, R*m)-ll(X_0, m)); return np.sign(X_1-R*X_0)*np.sqrt(np.maximum(lr, 0))
def tail(E, a1, a0): return np.einsum('ki,ij,kj->k', binom.pmf(K, B, a1[:, None]), E, binom.pmf(K, B, a0[:, None]))
def p_plus(u, X1, X0, tt, check=False):
    """p-value of H: corrected p >= tt, that is, a1/a0 >= R = tt(1-u)/(u(1-tt)): beta + sup over the part of the confidence rectangle with a1 >= R a0 of P(S <= observed S).
    {S <= s} is a decreasing set in x1 and an increasing one in x0 (asserted), so for given a0 the sup is at the smallest a1, and along a1 = l1 it is at the largest a0."""
    R = tt*(1-u)/(u*(1-tt)); q = bt/4; cp = lambda k: (Be.ppf(q, k, B-k+1) if k else 0., Be.ppf(1-q, k+1, B-k) if k < B else 1.); (l1, h1), (l0, h0) = cp(X1), cp(X0)
    if R*l0 > h1: return bt
    S = root(R); E = S <= S[X1, X0]+1e-9; assert (E[1:] <= E[:-1]).all() and (E[:, 1:] >= E[:, :-1]).all()
    top = min(h0, h1/R); lo = min(max(l0, l1/R), top); a0 = np.linspace(lo, top, 801); v = tail(E, np.clip(np.maximum(R*a0, l1), 0, 1), a0); i = v.argmax(); best = v[i]
    if best > 1e-4: a0 = np.linspace(a0[max(i-1, 0)], a0[min(i+1, 800)], 201); best = max(best, tail(E, np.clip(np.maximum(R*a0, l1), 0, 1), a0).max())
    return min(1., bt+best)
def upper_rejects(u, X1, X0):                                         # the bound is the largest level in the acceptance set, so all levels from .05 on have to be rejected; we check those in LEVELS, an approximation (check_levels.py)
    if X1+X0 == 0: return False, False
    if p_plus(u, X1, X0, .05) >= g2: return False, False
    return all(p_plus(u, X1, X0, tt) < g2 for tt in LEVELS[1:]), True
if __name__ == '__main__':
    c, seed, M = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = np.random.default_rng([seed, int(-10*c)]); a = norm.sf(1.645); lim = .05*(1+a)/(2*(norm.cdf(c)+a*norm.cdf(-c)))
    if c == 0: assert abs(p_plus(norm.sf(2.), 100, 53, .05)-.0534) < 1e-3                   # example from an AI check: an earlier version rejected here although p > .05
    tau = pw-c*np.sqrt(pw*(1-pw)/n); k = rng.binomial(n, .2, M); w1 = rng.binomial(k, pw); w0 = rng.binomial(n-k, pw); T = t(k, n); I = np.where((T > 1.645) | ((w1+w0)/n > tau))[0]; r = np.zeros(3)
    for j in I:
        u = norm.sf(T[j]); kt, kb = [], []
        while len(kt) < B or len(kb) < B: d = rng.hypergeometric(k[j], n-k[j], b, int(1.3*B/max(min(u, 1-u), 1e-3))+50); lo = norm.sf(t(d, b)) <= u; kt = np.r_[kt, d[lo]][:B]; kb = np.r_[kb, d[~lo]][:B]
        def asks(s): s = s.astype(int); y = rng.hypergeometric(w1[j], k[j]-w1[j], s)+rng.hypergeometric(w0[j], n-k[j]-w0[j], b-s); return int(((t(s, b) > 1.645) | (y/b > tau)).sum())
        X1, X0 = asks(kt), asks(kb); hit = u*X1 <= .05*(u*X1+(1-u)*X0) and X1+X0 > 0; r += (hit, *(upper_rejects(u, X1, X0) if hit else (False, False)))      # the bound is at least the estimate
    open(f'out/unstable_{c:g}_{seed}.txt', 'w').write(f'{c:g} {len(I)} {r[0]:.0f} {r[1]:.0f} {lim:.6f} {r[2]:.0f}\n')
