"""Weighted reruns (supplement, section on weights): one question, 8,000 + 2,000 rows, 100 reruns per decision, an agent that names q with probability .4 when t > 1.645.
Proposals are drawn from a K with a = 1 if the t-statistic of q in the rerun file exceeds 1 and a = .1 otherwise; kept proposals have weight 1/a.
usage: weighted.py h runs seed   -> out/weighted_h_seed.txt (asked, plain rejections, weighted rejections, mean return plain, mean return weighted)"""
import sys, numpy as np; from one_question import Sim
h, runs, seed = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); calls, eps, cut = 100, .1, 1.
s = Sim('two-point', 8000, 2000, h, 1., [seed, int(10*h), 5]); rng = np.random.default_rng([seed, int(10*h), 6]); out = []
T = lambda C: (C.sum(-1)@s.v)/(s.sd*np.sqrt(s.n)); names = lambda t: (t > 1.645) & (rng.random(np.shape(t)) < .4)
while len(out) < runs:
    S, R, lam = s.draw(s.n), s.draw(s.m), s.secret(); t0 = T(S)
    if not names(t0): continue
    D = s.rng.binomial(R, (1+lam*s.v[:, None])/(1+s.l)); ls, Ss = s.replicas(S+D, int(D.sum()), 40*calls); t = T(Ss); a = np.where(t > cut, 1., eps); w0 = 1/(1. if t0 > cut else eps); pick = np.where(rng.random(len(ls)) < a)[0][:calls]; assert len(pick) == calls
    k0 = names(t[:calls]); k1 = names(t[pick]); w = 1/a[pick][k1]
    out.append((((ls[:calls][k0] < lam).sum()+rng.random())/(k0.sum()+1) <= .05, ((w*(ls[pick][k1] < lam)).sum()+rng.random()*w0)/(w0+w.sum()) <= .05, k0.mean(), k1.mean()))
o = np.array(out, float); open(f'out/weighted_{h:g}_{seed}.txt', 'w').write(f'{len(o)} {o[:,0].sum():.0f} {o[:,1].sum():.0f} {o[:,2].mean():.4f} {o[:,3].mean():.4f}\n')
