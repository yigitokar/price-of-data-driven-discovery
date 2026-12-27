"""How much does the grid of 17 levels in unstable.py matter? The files that the grid rejects are checked again on 180 levels (steps of .0005 up to .1, .01 up to .9). usage: check_levels.py c seed files"""
import sys, numpy as np, unstable as U
from scipy.stats import norm
c, seed, M = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); L = np.r_[np.arange(.05, .1, .0005), np.arange(.1, .9, .01)]; rng = np.random.default_rng([seed, int(-10*c)]); n, b, B, pw = U.n, U.b, U.B, U.pw
tau = pw-c*np.sqrt(pw*(1-pw)/n); k = rng.binomial(n, .2, M); w1 = rng.binomial(k, pw); w0 = rng.binomial(n-k, pw); T = U.t(k, n); I = np.where((T > 1.645) | ((w1+w0)/n > tau))[0]; r = np.zeros(2, int)
for j in I:                                                            # the same random numbers as unstable.py
    u = norm.sf(T[j]); kt, kb = [], []
    while len(kt) < B or len(kb) < B: d = rng.hypergeometric(k[j], n-k[j], b, int(1.3*B/max(min(u, 1-u), 1e-3))+50); lo = norm.sf(U.t(d, b)) <= u; kt = np.r_[kt, d[lo]][:B]; kb = np.r_[kb, d[~lo]][:B]
    def asks(s): s = s.astype(int); y = rng.hypergeometric(w1[j], k[j]-w1[j], s)+rng.hypergeometric(w0[j], n-k[j]-w0[j], b-s); return int(((U.t(s, b) > 1.645) | (y/b > tau)).sum())
    X1, X0 = asks(kt), asks(kb)
    if u*X1 <= .05*(u*X1+(1-u)*X0) and X1+X0 > 0 and U.upper_rejects(u, X1, X0)[0]: r += (1, all(U.p_plus(u, X1, X0, x) < .05 for x in L))
open(f'out/levels_{c:g}_{seed}.txt', 'w').write(f'{c:g} {len(I)} {r[0]} {r[1]}\n'); print(f'Delta={c:g} asked {len(I)}: rejected on 17 levels {r[0]}, on {len(L)} levels {r[1]}')
