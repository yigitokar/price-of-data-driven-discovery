"""Finite-sample checks of single steps in the proof of Theorem 4 (not of the theorem itself, and not a proof).
Score: X = 1 or -1/4 with null probabilities .2, .8 (mean 0, s = .5); under P the weights are tilted by 1 + h X/(s sqrt N), h = 2.5. Secret density cos^2.
With a two-point score the pool is a pair of counts, so the kernel K_{H,d} (its marginal in lambda, the law of the search statistic, the likelihood ratio) is computed
without simulation, up to a grid in lambda. Only the pools themselves are drawn. Run with A0, ..., A6 (one design each), B, C or I0, ..., I7 (power identity, small file, other seeds); output: guide/checks_*.txt.
A: steps of Lemmas A2-A4 and of part (b), for the agent that asks when Z_S > 1.645. Medians over pools drawn under P, 90 percent quantiles in brackets.
   TV0: total variation between the law of t under K and N(0,1).  TVh: the same under P and N(h,1).  LR: largest |log r_mu + lambda d mu| on the range.  Lam: |log Lambda| (pool likelihood ratio).
   ask: integral of |pi_H - pi| phi.  Power: E over pools of the numerator / E of the denominator in the power identity; simulated: protocol runs with the ideal test; limit: Theorem 4(b).
   identity: z-scores of (what happened in the run) minus (its conditional expectation given the pool by the power identity), for the event 'asked and rejected' and for 'asked'."""
import numpy as np, sys, warnings; warnings.filterwarnings('ignore', message='.*encountered in matmul')   # spurious on macOS; every result is asserted finite below
from scipy.stats import norm
from scipy.special import gammaln
from scipy.optimize import brentq
rng = np.random.default_rng(20261227); X = np.array([1., -.25]); P0 = np.array([.2, .8]); s, h, al, za = .5, 2.5, .05, norm.ppf(.95); beta0 = .25
part = sys.argv[1]; out = open(f'guide/checks_{part}.txt', 'w')
def say(*a): print(*a, flush=True); print(*a, file=out, flush=True)
class Design:
    def __init__(z, N, m, l, zero=False):
        z.N, z.m, z.l, z.n = N, m, l, N-m; z.mu0 = 0 if zero else h*s/np.sqrt(N); z.w = P0*(1+z.mu0*X/beta0); z.mu = z.w@X; z.beta = z.w@X**2; z.c = 1/(1+l)
        z.hN = z.mu*np.sqrt(N)/s; u = np.linspace(-1, 1, 2001); z.lam = l*(u[1:]+u[:-1])/2; z.dl = l*(u[1]-u[0]); z.g = np.cos(np.pi*z.lam/2/l)**2
    def draw(z):                                                              # steps 1-3 of the protocol under P, with the true tilt from cos^2
        while True:
            u = rng.uniform(-1, 1)
            if rng.random() < np.cos(np.pi*u/2)**2: break
        l0 = u*z.l; S = rng.multinomial(z.n, z.w); R = rng.multinomial(z.m, z.w); D = rng.binomial(R, z.c*(1+l0*X)); return l0, S, D
class Pool:
    def __init__(o, z, H, d):
        o.z, o.H, o.d = z, H, d; o.nb = H.sum(); p = o.p = d/o.nb; L = z.lam; o.tau = 1/(p*s*np.sqrt(z.N)); q = 1+p*np.outer(L, X); o.pi = p*(1+np.outer(L, X))/q
        o.G = (H*X/q).sum(1); G = lambda x: (H*X/(1+p*x*X)).sum(); a, b = G(-z.l), G(z.l); o.interior = a > 0 > b; o.lh = brentq(G, -z.l, z.l) if o.interior else (-z.l if a <= 0 else z.l)
        o.t = (o.lh-L)/o.tau; mean1 = H[0]*o.pi[:, 0]; v = H[0]*o.pi[:, 0]*(1-o.pi[:, 0]); v2 = H[1]*o.pi[:, 1]*(1-o.pi[:, 1]); o.v = v+v2
        cen = d*o.pi[:, 0]*H[0]/(o.pi@H); w = int(7*np.sqrt((v*v2/(v+v2)).max())+20); o.J = np.round(cen).astype(int)[:, None]+np.arange(-w, w+1)[None]            # accepted rows with X = 1
        j = np.arange(o.J.min(), o.J.max()+1); ok = (j >= 0) & (j <= H[0]) & (d-j >= 0) & (d-j <= H[1]); jj = np.where(ok, j, np.clip(d-H[1], 0, None)+1)
        lc = np.where(ok, gammaln(H[0]+1)-gammaln(jj+1)-gammaln(H[0]-jj+1)+gammaln(H[1]+1)-gammaln(d-jj+1)-gammaln(H[1]-d+jj+1), -np.inf)[o.J-j[0]]
        a0, b0, a1, b1 = np.log(o.pi[:, :1]), np.log1p(-o.pi[:, :1]), np.log(o.pi[:, 1:]), np.log1p(-o.pi[:, 1:]); o.Qj = np.exp(lc+o.J*a0+(H[0]-o.J)*b0+(d-o.J)*a1+(H[1]-d+o.J)*b1); o.Q = o.Qj.sum(1); o.logM = (H*np.log(q)).sum(1)
        k = np.log(np.maximum(z.g, 1e-300))+o.logM+np.log(np.maximum(o.Q, 1e-300)); k = np.exp(k-k.max()); o.k = k/k.sum(); o.logr = (z.m-d)*np.log1p(-L*z.mu/z.l); r = np.exp(o.logr-o.logr.max()); o.kP = o.k*r/(o.k@r); o.dt = z.dl/o.tau
        o.logEr = np.log(o.k@r)+o.logr.max(); assert np.isfinite([o.k.sum(), o.kP.sum(), o.logEr]).all()
    def tv(o, f, shift): e = np.concatenate([o.t+o.dt/2, o.t[-1:]-o.dt/2]); q = norm.cdf(e[:-1]-shift)-norm.cdf(e[1:]-shift); return (np.abs(f-q).sum()+1-q.sum())/2
    def ask(o, rule):                                                          # pi_H(t): probability that the search statistic of the rebuilt file is in T, given lambda
        J = o.J; S1 = o.H[0]-J; S2 = o.H[1]-(o.d-J); Z = (S1*X[0]+S2*X[1])/(s*np.sqrt(o.z.n)); return (o.Qj*rule(Z)).sum(1)/np.maximum(o.Q, 1e-300)      # Q underflows only where the kernel has no mass
def tail(k, a):                                                                # rejection probability in each cell for the level-a test that rejects small lambda (cells are ordered by lambda)
    if not k.sum() > 0: return np.zeros_like(k)                                # the agent never asks on files from this pool
    c = np.cumsum(k)/k.sum(); prev = c-k/k.sum(); return np.clip((a-prev)/np.maximum(c-prev, 1e-300), 0, 1)
def limit(f, cut, lo=-9, hi=14, n=400001):
    t = np.linspace(lo, hi, n); p = norm.cdf((np.sqrt(f)*t-cut)/np.sqrt(1-f)) if f < 1 else (t > cut)*1.; a = p*norm.pdf(t); c = np.cumsum(a[::-1])[::-1]; i = c <= al*c[0]; b = p*norm.pdf(t-h); return b[i].sum()/b.sum()
rule = lambda Z: (Z > 1.645)*1.
def block(rows, B):
    for f, N, m, l in rows:
        z = Design(N, m, l); R = []; num = den = 0; T0 = []; ID = []; sim = [0, 0]
        for b in range(B):
            l0, S, D = z.draw(); H = S+D; d = D.sum(); o = Pool(z, H, d); pi = o.ask(rule); ff = z.n/N if f < 1 else 1; pt = norm.cdf((np.sqrt(ff)*o.t-1.645)/np.sqrt(1-ff)) if f < 1 else (o.t > 1.645)*1.
            logL = (H*(-np.log(1-z.mu*X/z.beta)+np.log(1-z.mu**2/z.beta))).sum()+o.logEr
            LR = np.abs(o.logr+z.lam*d*z.mu).max(); idn = np.abs(-z.lam*d*z.mu-(-o.lh*d*z.mu+z.hN*(o.nb/N)*o.t)).max(); assert idn < 1e-8
            assert np.abs(o.pi@H-d-o.p*(1-o.p)*z.lam*o.G).max() < 1e-6*max(1, d)     # (A.mean)
            rej = tail(pi*o.k, al); e1, e2 = (rej*pi*o.kP).sum(), (pi*o.kP).sum(); assert np.isfinite([e1, e2]).all(); num += e1; den += e2; T0.append((o.lh-l0)/o.tau)
            R.append((o.tv(o.k, 0), o.tv(o.kP, h), LR, abs(logL), (np.abs(pi-pt)*norm.pdf(o.t)).sum()*o.dt, o.interior))
            if rule((S@X)/(s*np.sqrt(z.n))): sim[1] += 1; sim[0] += rej[min(int((l0+l)/z.dl), len(rej)-1)]
            a1 = float(rule((S@X)/(s*np.sqrt(z.n)))); ID.append((a1*rej[min(int((l0+l)/z.dl), len(rej)-1)]-e1, a1-e2))
        ID = np.array(ID); z1 = ID.mean(0)/ID.std(0)*np.sqrt(B); R = np.array(R, float); q = lambda i: f'{np.median(R[:, i]):.5f} [{np.quantile(R[:, i], .9):.5f}]'; T0 = np.array(T0); pw = sim[0]/sim[1]
        if part[0] == 'I': say(f'   sums over pools: difference {ID.sum(0)[0]:.4f} {ID.sum(0)[1]:.4f}, squares about the mean {ID.var(0)[0]*B:.4f} {ID.var(0)[1]*B:.4f}')
        say(f'   n/N={z.n/N:.2f} N={N:.0e} m={m} l={l:.3f} | l m/sqrt N={l*m/N**.5:.1f}, l m/N={l*m/N:.3f} | TV0 {q(0)} TVh {q(1)} LR {q(2)} Lam {q(3)} ask {q(4)} | t0 mean {T0.mean():.2f} sd {T0.std():.2f} | power {num/den:.3f}, simulated {pw:.3f} ({(pw*(1-pw)/sim[1])**.5:.3f}), limit {limit(f if f == 1 else z.n/N, 1.645):.3f} | interior {R[:, 5].mean():.2f} | identity: z = {z1[0]:.2f} (numerator), {z1[1]:.2f} (denominator), {B} pools')
ROWS = [(1, 10**4, 1000, .5), (1, 10**5, 5623, .5), (1, 10**6, 31623, .5), (1, 10**7, 177828, .5), (.5, 10**4, 5000, .2), (.5, 10**5, 50000, .1), (.5, 10**6, 500000, .05)]
if part[0] == 'A': block([ROWS[int(part[1])]], int(sys.argv[2]) if len(sys.argv) > 2 else (5000, 2000, 1200, 500, 4000, 1500, 500)[int(part[1])])
if part[0] == 'I': rng = np.random.default_rng(100+int(part[1:])); block([(.5, 400, 200, .5)], 5000)     # the power identity holds for every N: a small file, many pools
if part == 'B':
    say('B. Part (c): the inequality  int chi pi phi(.-h) - alpha int pi phi(.-h) >= alpha(1-alpha) b_h L^2 / 2  for random step functions pi, and the numbers.')
    def gap(pi, u, hh):                                                            # pi on cells of (0,1) with edges u; G_h exact
        G = norm.cdf(norm.ppf(u)-hh); dG = np.diff(G); du = np.diff(u); a = pi*du; L = a.sum(); c = np.cumsum(a[::-1])[::-1]; r = np.clip((al*L-(c-a))/np.maximum(a, 1e-300), 0, 1)
        # inside the boundary cell the rejection region is the upper part of the cell
        j = np.argmax((r > 0) & (r < 1)) if ((r > 0) & (r < 1)).any() else None; num = (np.where(r == 1, 1, 0)*pi*dG).sum()
        if j is not None: x = u[j+1]-r[j]*du[j]; num += pi[j]*(G[j+1]-norm.cdf(norm.ppf(x)-hh))
        return num-al*(pi*dG).sum(), L
    for hh in (.5, 1, 2.5):
        b = hh*np.sqrt(2*np.pi)*np.exp(-hh**2); w = 9e9; used = 0
        for i in range(40000):
            k = rng.integers(1, 9); e = np.sort(rng.random(k-1)); u = np.concatenate([[0], e, [1]]); pi = rng.random(k)**rng.integers(0, 4); pi[rng.random(k) < .3] = 0
            if pi.sum() == 0: continue
            used += 1; gp, L = gap(pi, u, hh); w = min(w, gp/(.5*al*(1-al)*b*L*L)) if L > 1e-6 else w
        c = norm.cdf(-hh); sharp = [gap(np.array([0., 1, 0]), np.array([0, c*(1-e/2), c*(1+e/2), 1]), hh) for e in (.1, .01, .001)]; sharp = [gp/(.5*al*(1-al)*b*L*L) for gp, L in sharp]
        say(f'   h={hh}: ratio for the indicator of an interval around u = Phi(-h) of length .1, .01, .001 times u: '+', '.join(f'{x:.4f}' for x in sharp))
        say(f'   h={hh}: smallest ratio of the two sides in {used} draws {w:.4f} (must be at least 1); closed-form lower bound for rho=.75: {al+.5*al*(1-al)*.75**2*b:.5f}')
if part == 'C':
    say('C. Part (d): m = C sqrt N, l = 1, so the secret stays spread out. Largest error of the density of u = lambda/l against gbar(u) exp(r Y u - r^2 u^2/2), relative to the maximum, and of r_mu against exp(-h r u).')
    for N, C in ((10**4, 8), (10**6, 8), (10**8, 8)):
        m = int(C*N**.5); z = Design(N, m, 1.); E = []
        for b in range(200):
            l0, S, D = z.draw(); H = S+D; o = Pool(z, H, D.sum()); r = C*s*z.c; u = z.lam; Y = H@X/(s*N**.5); a = z.g*np.exp(r*Y*u-r*r*u*u/2); a /= a.sum(); E.append((np.abs(a-o.k).max()/a.max(), np.abs(np.exp(o.logr)-np.exp(-h*r*u)).max()))
        E = np.median(E, 0); say(f'   N={N:.0e} m={m}: density {E[0]:.3f}, r_mu {E[1]:.3f} (exp(hr) = {np.exp(h*r):.0f} is its scale)')
