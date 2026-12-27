"""One question with a score that takes few values (paper, tables "one question" and "unstable", size checks). Files are counts over cells (score value, flag W), all draws are exact.
Agent, secret tilt and kernel as in Protocol 1; cos^2 secret; range l from the rule in the paper; the "completed" test also ranks the sum of the rejected secret scores.
usage: one_question.py power N m runs seed | size law runs seed | unstable c runs seed   -> out/oneq_*.txt"""
import numpy as np, sys, time
from scipy.special import gammaln
from scipy.stats import norm
LAWS = {"two-point": (np.array([1., -.25]), np.array([.2, .8])),
        "skewed 5-point": (np.array([1., .4, .05, -.1, -.2]), None), "rare loss": (np.array([.06, -.06, .3, -1.]), None)}
def null_law(name):
    v, p = LAWS[name]
    if p is None:
        p = {"skewed 5-point": np.array([.04, .08, .2, .3, 0.]), "rare loss": np.array([.45, 0., .1, 0.])}[name]
        k = [i for i in range(len(v)) if p[i] == 0]                       # solve the free cells for total mass 1 and mean 0
        if len(k) == 1: p[k[0]] = 1-p.sum(); v = v.copy(); v[k[0]] = -(p*np.where(np.arange(len(v)) == k[0], 0, v)).sum()/p[k[0]]
        else: A = np.array([[1, 1], v[k]]); p[k] = np.linalg.solve(A, [1-p.sum(), -(p*v).sum()])
    assert abs(p.sum()-1) < 1e-12 and abs(p@v) < 1e-12 and (p > 0).all(); return v, p
def lbin(n, k): return gammaln(n+1)-gammaln(k+1)-gammaln(n-k+1)
class Sim:
    def __init__(s, law, n, m, h, l, seed):
        s.rng = np.random.default_rng(seed); s.v, p0 = null_law(law); s.sd = np.sqrt(p0@s.v**2); s.n, s.m, s.l = n, m, l
        s.p = p0*(1+h/(s.sd*np.sqrt(n+m))*s.v); s.p /= s.p.sum(); s.k4 = p0@s.v**4-s.sd**4   # local mean shift of h s.e. (all rows)
    kind = 'cos2'
    def prior(s, x): return np.cos(np.pi*x/2/s.l)**2 if s.kind == 'cos2' else np.ones_like(x)
    def secret(s):
        while True:
            x = s.rng.uniform(-s.l, s.l)
            if s.rng.random() < s.prior(np.array([x]))[0]: return x
    def draw(s, k): c = s.rng.multinomial(k, s.p); w = s.rng.binomial(c, .37); return np.stack([c-w, w], -1)
    def agents(s, C):                                                      # C: (..., V, 2) counts of the search file
        val = C.sum(-1); t = (val@s.v)/(s.sd*np.sqrt(s.n)); par = C[..., 1].sum(-1) % 2 == 0; u = (val@s.v**2-s.n*s.sd**2)/np.sqrt(s.n*max(s.k4, 1e-9))
        return {"always": np.ones_like(t, bool), "t>0.5": t > .5, "t>1.645": t > 1.645, "adversary (parity)": np.where(par, (t > 1.2) & (t < 2.4), t > 1.645),
                "low variance & t>0": (u < 0) & (t > 0), "hides big wins (t<1)": t < 1}
    def replicas(s, H, d, B):
        rng, v, l = s.rng, s.v, s.l; Hv = H.sum(-1); L = Hv.sum()
        if d == 0: return np.array([s.secret() for _ in range(B)]), np.broadcast_to(H, (B,)+H.shape)            # nothing was mixed in
        assert d < L, 'the search file must have at least one row'
        p = d/L; g = np.linspace(-l, l, 301); dl = g[1]-g[0]
        ll = lambda x: (Hv[:, None]*np.log1p(p*v[:, None]*x)).sum(0); dv = (Hv[:, None]*p*v[:, None]/(1+p*v[:, None]*g)).sum(0)
        U = np.minimum(ll(g)+np.maximum(dv, 0)*dl, np.inf)[:-1]; q = np.exp(U-U.max()); q /= q.sum(); big = int(np.argmax(Hv)); oth = [i for i in range(len(v)) if i != big]
        # exact target: g(lam) prod_i C(H_i,k_i)(1+lam v_i)^k_i on sum k = d. The last cell is accepted with pmf/M, M free of lam (else lam would be reweighted).
        pe = p*(1+np.array([-l, l])*v[big])/(1+p*np.array([-l, l])*v[big]); n0 = Hv[big]; ks = np.clip(np.array([np.floor((n0+1)*pe.min())-1, np.ceil((n0+1)*pe.max())]), 0, n0)
        xl = lambda a, b: np.where(a > 0, a*np.log(np.maximum(b, 1e-300)), 0.); logM = max(lbin(n0, k0)+xl(k0, k0/n0)+xl(n0-k0, 1-k0/n0) for k0 in ks)
        lam, K = [], []; got = 0
        while got < B:
            j = rng.choice(len(q), 4*B, p=q); x = g[j]+rng.random(4*B)*dl; x = x[np.log(rng.random(4*B)) < ll(x)-U[j]]; x = x[rng.random(len(x)) < s.prior(x)]
            pi = p*(1+x[:, None]*v)/(1+p*x[:, None]*v); k = np.zeros((len(x), len(v)), int); k[:, oth] = rng.binomial(Hv[oth], pi[:, oth]); r = d-k.sum(1); ok = (r >= 0) & (r <= n0)
            f = lbin(n0, np.clip(r, 0, n0))+r*np.log(pi[:, big])+(n0-r)*np.log1p(-pi[:, big]); a = np.where(ok, f-logM, -np.inf); assert (a <= 1e-9).all()
            keep = np.log(rng.random(len(x))) < a; k[:, big] = r; lam.append(x[keep]); K.append(k[keep]); got += keep.sum()
        lam = np.concatenate(lam)[:B]; K = np.concatenate(K)[:B]; w1 = rng.hypergeometric(np.broadcast_to(H[:, 1], K.shape), np.broadcast_to(H[:, 0], K.shape), K)
        return lam, H-np.stack([K-w1, w1], -1)
class Full(Sim):
    def one(s, B):
        v, rng = s.v, s.rng; S = s.draw(s.n); R = s.draw(s.m); lam = s.secret(); c = 1/(1+s.l); D = rng.binomial(R, c*(1+lam*v[:, None])); d = int(D.sum()); k = s.m-d
        A0 = {a: bool(x) for a, x in s.agents(S).items()}; ls, Ss = s.replicas(S+D, d, B); A = s.agents(Ss); r = R.sum(-1)/s.m; s2, k3 = r@v**2, r@v**3
        mean = -c*ls*s2/(1-c); var = s2-c*ls*k3/(1-c)-mean**2; Ys = k*mean+np.sqrt(np.maximum(k*var, 0))*rng.standard_normal(len(ls)); Y = (R-D).sum(-1)@v
        t = (R.sum(-1)@v)/np.sqrt(s.m*s2); sp = t > norm.isf(.05); out = {}
        for a in A0:
            if A0[a]:
                q = A[a]; K = q.sum(); u = rng.random(); out[a] = (((ls[q] < lam).sum()+u)/(K+1) <= .05, ((Ys[q] > Y).sum()+u*(1+(Ys[q] == Y).sum()))/(K+1) <= .05, sp, K)
        return out
def rule(n, m, sd):                                              # range of the secret that balances rejected rows (~l) and edge loss (~pi^2 s^2/l^2)
    N = n+m; return min(1., (2*np.pi**2/((m/N)**3*N*sd**2))**(1/3))
def theory(n, m, l, sd, h, kind="cos2", al=.05):                 # limit power of the exact test if the agent always reports
    d = m/(1+l); s_ = np.sqrt(n+d)/(d*sd); x = np.linspace(-l, l, 1201); g = np.cos(np.pi*x/2/l)**2 if kind == "cos2" else np.ones_like(x); g /= g.sum()
    y = np.linspace(-l-6*s_-h*s_, l+6*s_, 1500); de = h*s_*np.sqrt((n+d)/(n+m)); f0 = g*norm.pdf((y[:, None]-x)/s_); f1 = g*norm.pdf((y[:, None]-x-de)/s_)
    C = np.cumsum(f0, 1)/np.maximum(f0.sum(1, keepdims=True), 1e-300); P0 = np.c_[np.zeros(len(y)), C[:, :-1]]; phi = np.clip((al-P0)/np.maximum(C-P0, 1e-300), 0, 1)
    return (phi*f1).sum()/f1.sum()
class Unstable(Full):
    c = 0.                                                            # full-sample mean of the flag, in standard errors from the cutoff
    def agents(s, C): w = C[..., 1].sum(-1); z = (w-s.n*.37)/np.sqrt(s.n*.37*.63)+s.c*np.sqrt(s.n/(s.n+s.m)); t = (C.sum(-1)@s.v)/(s.sd*np.sqrt(s.n)); return {"unstable": (z > 0) | (t > 1.645)}
def collect(s, runs, B):
    acc = {}
    for _ in range(runs):
        for k, x in s.one(B).items(): acc.setdefault(k, []).append(x)
    return acc
if __name__ == "__main__":
    kind = sys.argv[1]
    if kind == "power": N, m, runs, seed = map(int, sys.argv[2:6]); law, h, B, tag = "two-point", 2.5, 2500, f"power_{N}_{m}_{seed}"
    if kind == "size": law, runs, seed = sys.argv[2].replace("_", " "), int(sys.argv[3]), int(sys.argv[4]); N, m, h, B, tag = 10000, 3000, 0, 2500, f"size_{law.replace(' ', '-')}_{seed}"
    if kind == "unstable": c, runs, seed = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); law, N, m, h, B, tag = "two-point", 10000, 2000, 0, 3000, f"unstable_{c:g}_{seed}"
    C = Unstable if kind == "unstable" else Full; key = [seed, N, m, int(10*h), 7]; s = C(law, N-m, m, h, .5, key); l = {"rare loss": .95}.get(law) or rule(N-m, m, s.sd); s = C(law, N-m, m, h, l, key)
    if kind == "unstable": s.c = c
    acc = collect(s, runs, B)
    with open(f"out/oneq_{tag}.txt", "w") as f:
        f.write(f"# {law} N={N} secret={m} h={h} l={l:.3f} runs={runs} proposals={B} theory_always={theory(N-m, m, l, s.sd, h) if kind == 'power' else 0:.3f}\n# agent;asked;exact;completed;split;kept\n")
        for k, x in acc.items(): x = np.array(x, float); f.write(f"{k};{len(x)};{x[:,0].sum():.0f};{x[:,1].sum():.0f};{x[:,2].sum():.0f};{x[:,3].mean():.1f}\n")
