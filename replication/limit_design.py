"""The limit of Proposition 2 for the 24 correlated questions of the experiment in table "search" (unlimited reruns, vanishing secret share), and the loss from stopping at 60 kept reruns or at 12,000 reruns.
Output: out/limit_design.txt"""
import numpy as np, warnings; warnings.filterwarnings('ignore'); import search_rct as s; from scipy.stats import norm
rng = np.random.default_rng(8); p = s.law(0.); S = s.X.T@(p[:, None]*s.X); sd = np.sqrt(np.diag(S)); r = S/np.outer(sd, sd); e = 1e-5; h = (s.law(e)@s.X)/sd; h = 3.5*h/h[0]; w, V = np.linalg.eigh(r); A = V*np.sqrt(np.maximum(w, 0)); R = 20000; g = np.linspace(-6, 9, 3001); out = []
Y = h+rng.standard_normal((R, 24))@A.T; q = Y.argmax(1); ok = Y.max(1) > 1.645
for i in np.where(ok)[0]:
    j = q[i]; Q = Y[i]-r[:, j]*Y[i, j]; Z = Q+np.outer(g, r[:, j]); T = (Z.argmax(1) == j) & (Z[:, j] > 1.645); f = T*norm.pdf(g); F = f[g >= Y[i, j]].sum()/f.sum(); ret = f.sum()*(g[1]-g[0]); k = rng.binomial(60, min(F, 1.)); K = min(60, rng.binomial(12000, ret)); u = rng.random(); out.append((s.TRUE[j], F <= .05, (k+u)/61 <= .05, ret, (rng.binomial(K, min(F, 1.))+u)/(K+1) <= .05, K == 60))
o = np.array(out, float); n = R; stop = np.minimum(np.random.default_rng(9).negative_binomial(60, np.clip(o[:, 3], 1e-9, 1))+60, 12000); f = lambda x: f'{x.sum()/n:.3f}'
Y1 = h/np.sqrt(2)+rng.standard_normal((200000, 24))@A.T; Y2 = h/np.sqrt(2)+rng.standard_normal((200000, 24))@A.T; q1 = Y1.argmax(1); sp = ((Y1.max(1) > 1.645) & (Y2[np.arange(200000), q1] > 1.645) & s.TRUE[q1]).mean(); YB = h+rng.standard_normal((200000, 24))@A.T; bf = ((YB.max(1) > norm.isf(.05/24)) & s.TRUE[YB.argmax(1)]).mean()
t = f'smallest eigenvalue {w.min():.3g}; names a true effect and confirms it: unlimited reruns {f(o[:,0]*o[:,1])}, 60 kept {f(o[:,0]*o[:,2])}, 60 kept or 12,000 reruns {f(o[:,0]*o[:,4])} (share that reach 60: {o[:,5].mean():.3f}), half split {sp:.3f}, Bonferroni {bf:.3f}; return rate median {np.median(o[:,3]):.4f}, reruns until the 60th kept or 12,000: median {np.median(stop):.0f}, share below .005 {np.mean(o[:,3]<.005):.3f}'
print(t); open('out/limit_design.txt', 'w').write(t+'\n')
