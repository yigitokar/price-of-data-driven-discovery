"""Paper, table "limit": the limit of Proposition 2 for K independent scores, one with effect h, when the agent names the largest z-statistic if it exceeds 1.645. Unlimited reruns.
Given the other statistics q is named iff its w exceeds M = max(largest other, 1.645); the tilt test rejects iff P(xi > w) <= .05 P(xi > M). A rerun returns with probability P(xi > M).
Compared with a half split and with Bonferroni over all rows and the K directed questions (the true effect is named, that is, the largest, and exceeds the corrected cutoff). return_median and return_mean: over all searches in which a question, true or not, is named. Output: out/limit.csv"""
import numpy as np; from scipy.stats import norm
rng = np.random.default_rng(5); R = 2*10**6; z = lambda: rng.standard_normal(R)
def largest_two(K):                                                   # of K independent standard normals, through uniform order statistics
    if K == 0: return np.full(R, -np.inf), np.full(R, -np.inf)
    a = -rng.exponential(size=R)/K; b = a-rng.exponential(size=R)/max(K-1, 1); return norm.isf(-np.expm1(a)), norm.isf(-np.expm1(b)) if K > 1 else np.full(R, -np.inf)
with open('out/limit.csv', 'w') as f:
    f.write('h,K,named,tilt,split,bonferroni,false_tilt,return_median,return_mean\n')
    for h in (3.5, 5.):
        for K in (1, 24, 120, 1000, 10000):
            a, b = largest_two(K-1); w = h+z(); hit = (w > a) & (w > 1.645); M = np.maximum(a, 1.645); ok = hit & (norm.sf(w) <= .05*norm.sf(M))
            M2 = np.maximum(np.maximum(w, b), 1.645); false = (a > w) & (a > 1.645) & (norm.sf(a) <= .05*norm.sf(M2))
            a1, _ = largest_two(K-1); w1, w2 = h/np.sqrt(2)+z(), h/np.sqrt(2)+z(); sp = (w1 > a1) & (w1 > 1.645) & (w2 > 1.645); any_ = np.maximum(a, w) > 1.645; ret = norm.sf(np.where(w > a, M, M2)[any_])
            x = np.linspace(-9, 15, 480001); dx = x[1]-x[0]; F = norm.logcdf(x)*(K-1); f1, f2 = norm.pdf(x-h), norm.pdf(x-h/np.sqrt(2)); on = x > 1.645; m = np.maximum(norm.isf(np.minimum(20*norm.sf(x), 1.)), -30)      # the four probabilities by quadrature over w, checked against the simulation
            q = [(f1*np.exp(F)*on).sum()*dx, (f1*np.exp(norm.logcdf(m)*(K-1))*(m >= 1.645)).sum()*dx, (f2*np.exp(F)*on).sum()*dx*norm.sf(1.645-h/np.sqrt(2)), (f1*np.exp(F)*(x > max(1.645, norm.isf(.05/K)))).sum()*dx]
            for v, e in zip(q, (hit, ok, sp, hit & (w > norm.isf(.05/K)))): assert abs(v-e.mean()) < 5e-4+4*np.sqrt(v*(1-v)/R), (h, K, v, e.mean())
            f.write(f'{h},{K},{q[0]:.6f},{q[1]:.6f},{q[2]:.6f},{q[3]:.6f},{false.mean():.6f},{np.median(ret):.3e},{ret.mean():.3e}\n')
