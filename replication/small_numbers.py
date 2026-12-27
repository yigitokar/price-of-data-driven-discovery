"""Numbers quoted in the text that need no simulation. Output: out/small_numbers.txt
floor: B(alpha, rho, h) of Theorem 4(c). For a given probability L of naming q, the worst pi is the indicator of an interval of null probability L (moving mass towards the threshold lowers
the rejected part and raises the part that is not rejected), so B is a linear-fractional program over laws of intervals with mean length >= rho; an optimal law has at most two atoms (supplement)."""
import numpy as np; from scipy.stats import norm; from scipy.optimize import linprog; from one_question import theory
F = open('out/small_numbers.txt', 'w'); z = norm.isf(.05); h = 2.5
def say(*a): print(*a); print(*a, file=F)
for mu in (.05, .02): say(f'secret rows for power .8 against the agent of Theorem 1, mu = {mu}: {int(np.ceil(np.log(16)/np.log1p(mu)))}; within the design {int(np.ceil(np.log(16)/np.log1p(2*mu)))}')
G = lambda u: norm.cdf(norm.ppf(np.clip(u, 0, 1))-h)
def floor(rho, M):                                                     # primal: at most two intervals on a grid of step 1/M (an upper bound for B)
    g = np.linspace(0, 1, M+1); i, k = np.triu_indices(M+1, 1); L = g[k]-g[i]; num = G(g[k])-G(g[i]+.95*L); den = G(g[k])-G(g[i]); r = linprog(num, A_ub=[rho-L], b_ub=[0], A_eq=[den], b_eq=[1], method='highs'); w = np.where(r.x > 1e-9)[0]; return r.fun, [(round(g[i[a]], 4), round(g[k[a]], 4)) for a in w]
for rho in (.9, .75, .5, .25): v = [floor(rho, M) for M in (200, 400, 800)]; say(f'floor B(.05, {rho}, 2.5): grids of 200, 400, 800 steps {v[0][0]:.5f} {v[1][0]:.5f} {v[2][0]:.5f}, intervals of u = Phi(w) {v[2][1]}; lower bound in the theorem {.05+.5*.05*.95*rho**2*h*np.sqrt(2*np.pi)*np.exp(-h**2):.4f}')
def limit4b(f, b):                                                     # Theorem 4(b): the agent names q if Z_S > b
    w = np.linspace(-8, 14, 220001); d = w[1]-w[0]; pi = norm.sf((b-np.sqrt(f)*w)/np.sqrt(1-f)) if f < 1 else (w > b)*1.; p0 = pi*norm.pdf(w); t = np.cumsum(p0[::-1])[::-1]; k = t <= .05*t[0]; p1 = pi*norm.pdf(w-h); return p1[k].sum()/p1.sum(), p1.sum()*d
for f in (1., .5): a = limit4b(f, 1.645); s_ = norm.sf(z-h*np.sqrt(1-f)); say(f'agent t > 1.645, h = 2.5, share f = {f} searched: limit power {a[0]:.3f}, asks {a[1]:.3f}, asks and confirms {a[0]*a[1]:.3f}; split on the rest {s_:.3f}, asks and confirms {s_*a[1]:.3f}')
for K in (1, 24, 120, 1000, 10000): say(f'Bonferroni, {K} independent questions, no effect: probability of rejecting given that a question is named {(1-(1-.05/K)**K)/(1-.95**K):.3f}')
full = norm.sf(z-h)
for r in (4, 6, 8, 12, 16): N = 10**10; s = .5; m = int(2*r*np.sqrt(N)/s); p = theory(N-m, m, 1., s, h); say(f'range/tau = {r}: m = {2*r} sqrt(N)/s, power {p:.3f}, share of full power {p/full:.3f}, second-order formula {1-.5*h*norm.pdf(h-z)*np.pi**2/r**2/full:.3f}')
x = np.linspace(-6, 11, 3401); w = norm.pdf(x-h); w /= w.sum(); u = norm.sf(x); ideal = full
from scipy.stats import binom
for K in (20, 60, 200): a = .05*(K+1); j = np.arange(K+1); b = np.clip(a-j, 0, 1); pr = np.array([(b*binom.pmf(j, K, x)).sum() for x in u]); say(f'{K} kept proposals, always-asking agent: power {(pr*w).sum():.3f} (ideal {ideal:.3f})')
