"""Draws from the kernel K_{H,d} for a pool of rows with continuous scores: lambda from g(lambda) prod_H(1+p lambda X) by a gridded envelope, independent Bernoulli draws on all rows but a block C,
the remaining count accepted with its Poisson-binomial probability over a bound taken on a grid of lambda (asserted), then C exactly given its sum by backward recursion."""
import numpy as np
def replicas(rng, x, d, l, B, nC=150):
    L = len(x); p = d/L; g = np.linspace(-l, l, 401); dl = g[1]-g[0]; ll = lambda v: np.log1p(p*np.outer(v, x)).sum(1); dv = (p*x/(1+p*np.outer(g, x))).sum(1); U = (ll(g)+np.maximum(dv, 0)*dl)[:-1]
    q = np.exp(U-U.max()); q /= q.sum(); C = rng.choice(L, nC, False); A = np.setdiff1d(np.arange(L), C); xA, xC = x[A], x[C]
    def pmf(lam):                                                                                             # forward tables F[i][:, s] = P(first i of C sum to s)
        pi = p*(1+np.outer(lam, xC))/(1+p*np.outer(lam, xC)); F = np.zeros((nC+1, len(lam), nC+1)); F[0, :, 0] = 1
        for i in range(nC): F[i+1] = F[i]*(1-pi[:, i:i+1]); F[i+1, :, 1:] += F[i, :, :-1]*pi[:, i:i+1]
        return pi, F
    M = pmf(np.linspace(-l, l, 9))[1][nC].max()*1.03; lams, out, got = [], [], 0
    while got < B:
        j = rng.choice(len(q), 700, p=q); v = g[j]+rng.random(700)*dl; v = v[(np.log(rng.random(700)) < ll(v)-U[j]) & (rng.random(700) < np.cos(np.pi*v/2/l)**2)]
        pi = (p*(1+np.outer(v, xA))/(1+p*np.outer(v, xA))).astype(np.float32); b = rng.random(pi.shape, dtype=np.float32) < pi; r = d-b.sum(1); ok = (r >= 0) & (r <= nC); v, b, r = v[ok], b[ok], r[ok]
        if not len(v): continue
        pc, F = pmf(v); a = F[nC, np.arange(len(v)), r]/M; assert a.max() <= 1; k = rng.random(len(v)) < a; v, b, r, pc, F = v[k], b[k], r[k].copy(), pc[k], F[:, k]; bc = np.zeros((len(v), nC), bool); I = np.arange(len(v))
        for i in range(nC-1, -1, -1): w = np.where(r > 0, F[i, I, np.maximum(r-1, 0)]*pc[:, i]/F[i+1, I, r], 0); bc[:, i] = rng.random(len(v)) < w; r = r-bc[:, i]
        D = np.zeros((len(v), L), bool); D[:, A] = b; D[:, C] = bc; lams.append(v); out.append(D); got += len(v)
    return np.concatenate(lams), np.concatenate(out)
def replicas_zero(rng, x, d, l, B, batch=700):
    """The same law when many scores are zero: those rows have acceptance probability p whatever lambda is, so their number is accepted with its binomial probability over the maximum, and the rows are then a random subset."""
    from scipy.special import gammaln
    L = len(x); p = d/L; Z = np.where(x == 0)[0]; A = np.where(x != 0)[0]; xA = x[A]; n0 = len(Z); lp = lambda k: gammaln(n0+1)-gammaln(k+1)-gammaln(n0-k+1)+k*np.log(p)+(n0-k)*np.log1p(-p); top = lp(np.arange(n0+1)).max()
    g = np.linspace(-l, l, 401); dl = g[1]-g[0]; ll = lambda v: np.log1p(p*np.outer(v, xA)).sum(1); dv = (p*xA/(1+p*np.outer(g, xA))).sum(1); U = (ll(g)+np.maximum(dv, 0)*dl)[:-1]; q = np.exp(U-U.max()); q /= q.sum(); lams, out, got = [], [], 0
    while got < B:
        j = rng.choice(len(q), batch, p=q); v = g[j]+rng.random(batch)*dl; v = v[(np.log(rng.random(batch)) < ll(v)-U[j]) & (rng.random(batch) < np.cos(np.pi*v/2/l)**2)]
        pi = (p*(1+np.outer(v, xA))/(1+p*np.outer(v, xA))).astype(np.float32); b = rng.random(pi.shape, dtype=np.float32) < pi; r = d-b.sum(1); ok = (r >= 0) & (r <= n0); v, b, r = v[ok], b[ok], r[ok]
        a = lp(r)-top; assert (a <= 1e-9).all(); k = np.log(rng.random(len(v))) < a; v, b, r = v[k], b[k], r[k]; D = np.zeros((len(v), L), bool); D[:, A] = b
        for i in range(len(v)): D[i, rng.choice(Z, r[i], False)] = True
        lams.append(v); out.append(D); got += len(v)
    return np.concatenate(lams), np.concatenate(out)
def prior(rng, l, B): v = rng.uniform(-l, l, 3*B+50); return v[rng.random(len(v)) < np.cos(np.pi*v/2/l)**2][:B]
def draws(rng, x, d, l, B):
    if d == 0: return prior(rng, l, B), np.zeros((B, len(x)), bool)          # nothing was mixed in
    return (replicas_zero if (x == 0).sum() >= 300 else replicas)(rng, x, d, l, B)
