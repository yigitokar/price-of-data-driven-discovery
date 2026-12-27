"""grid_search.py seed effect(0/1) runs secret: a program that searches 10,615 outcome-group pairs, N = 10,000; exactly 500 reruns per decision, plain and weighted
(a = 1 if the t-statistic of the question in the rerun file exceeds 2.5, else .05; proposals are drawn until 500 are accepted).
New experiments from the design of the pilot, except that the size of the effect and the outcomes of people who get a job because of the programme come from an independent sample of 400,000 people,
so that the rows are i.i.d. The program computes its statistics from integer sums, so its answer depends on the file only and not on how the sums were obtained.
Columns: plain exact, plain completed, plain return, weighted exact, weighted completed, weighted return, half split, Bonferroni, truth of the three named questions (tilt, split, Bonferroni), candidates drawn for the weighted reruns.
Range of the secret: the rule with planning value s^2 = .1. Bonferroni: |t| above the normal quantile for .025/10,615. "True": positive direction, the affected outcome (if employment: also hours and earnings), and a group that overlaps the affected one."""
from world import *; from kernel_rows import draws; from mech import C, OK; from scipy.stats import norm
sd, eff, runs, m = map(int, sys.argv[1:5]); N, B, EPS, CUT = 10000, 500, .05, 2.5; n = N-m; L = min(1., (2*np.pi**2*N**2/(m**3*.1))**(1/3)); rng = np.random.default_rng([sd, m, eff, 2]); out = []; SC = np.array([1, 1, 100, 100, 1.])
EXT = population(np.random.default_rng(77), 400000)
def people(e):
    if e is None: return population(rng, N)
    r = population(rng, N); g, k, h = e; Me = masks(EXT[:, 1:10])[:, g] > 0; Y = EXT[:, 10:]; s = np.sqrt(np.mean((Me*(Y[:, k]-CEN[k])/BD[k])**2)); d = 2*BD[k]*h*s/(np.sqrt(N)*Me.mean()); on = (masks(r[:, 1:10])[:, g] > 0) & (r[:, 0] == 1)
    if k == 0: J = np.where(Y[:, 0] == 1)[0]; flip = np.where(on & (r[:, 10] == 0) & (rng.random(N) < d/(1-Y[Me, 0].mean())))[0]; r[flip, 10:13] = Y[rng.choice(J, len(flip)), :3]
    else: q = SC[k]; r[on, 10+k] = np.minimum(np.floor(r[on, 10+k]*q+d*q+rng.random(on.sum()))/q, HI[k])
    return r
P2 = len(C)//2; assert all(C[2*i][::2] == C[2*i+1][::2] and C[2*i][1] == '>=' for i in range(P2))
class File:
    """0/1 conditions and integer outcomes of some rows; sums over any subset are exact integers below 2^53"""
    def __init__(f, H):
        Z = H[:, 1:10]; f.M = np.stack([Z[:, BASE.index(v)] >= c for v, op, c in C[::2]], 1).astype(float); f.T = H[:, 0] == 1; Y = np.rint(H[:, 10:]*SC); assert np.abs(Y-H[:, 10:]*SC).max() < 1e-6; f.W = np.concatenate([np.ones((len(H), 1)), Y, Y*Y], 1); f.all = f.sums(np.ones(len(H), bool))
    def sums(f, sel):                                                  # for the 35 conditions ">=": sums of W over the rows that meet both; ("<" follows by subtraction)
        o = []
        for arm in (f.T, ~f.T): i = np.where(sel & arm)[0]; A = f.M[i]; W = f.W[i]; o += [(A.T@(A[:, None, :]*W[:, :, None]).reshape(len(i), -1)).reshape(P2, 11, P2).transpose(1, 0, 2), W.T@A, W.sum(0)]
        return o
    def without(f, D): return [a-b for a, b in zip(f.all, f.sums(D))]
def table(g, r, s):                                                       # all 70 x 70 pairs of conditions, in the order of C
    o = np.empty((11, 2*P2, 2*P2)); o[:, ::2, ::2] = g; o[:, ::2, 1::2] = r[:, :, None]-g; o[:, 1::2, ::2] = r[:, None, :]-g; o[:, 1::2, 1::2] = s[:, None, None]-r[:, :, None]-r[:, None, :]+g; return o
def program(P):
    a, b, ta, tb = table(*P[:3]), table(*P[3:]), P[2], P[5]; bst = (0, ''); na, nb = np.maximum(a[0], 1), np.maximum(b[0], 1); ok = OK & (a[0]+b[0] >= 400)
    for k in range(5):
        ma, mb = a[1+k]/na, b[1+k]/nb; t = np.where(ok, (ma-mb)/np.sqrt(np.maximum((a[6+k]/na-ma**2)/na+(b[6+k]/nb-mb**2)/nb, 1e-12)), 0); i, j = np.unravel_index(np.abs(t).argmax(), t.shape)
        if abs(t[i, j]) > bst[0]: bst = (abs(t[i, j]), f"{OUT[k]}|{'&'.join(sorted({f'{C[x][0]}{C[x][1]}{C[x][2]:g}' for x in (i, j)}))}|{'increase' if t[i, j] > 0 else 'decrease'}")
        e1, e2 = ta[1+k]/ta[0], tb[1+k]/tb[0]; e = (e1-e2)/np.sqrt((ta[6+k]/ta[0]-e1**2)/ta[0]+(tb[6+k]/tb[0]-e2**2)/tb[0])
        if abs(e) > bst[0]: bst = (abs(e), f"{OUT[k]}|everyone|{'increase' if e > 0 else 'decrease'}")
    return bst
if __name__ == '__main__':
    for run in range(runs):
        e = (int(rng.integers(1, 17)), int(rng.choice([0, 3, 4])), 3.5) if eff else None; r = people(e); S, R = r[:n], r[n:]
        def true(q): return bool(eff) and q['direction'] == 'increase' and (OUT.index(q['outcome']) == e[1] or (e[1] == 0 and OUT.index(q['outcome']) < 3)) and (group_mask(r, q) & (masks(r[:, 1:10])[:, e[0]] > 0)).any()
        q1 = program(File(r[:N//2]).all)[1]; x = score(r[N//2:], uncanon(q1)); sp = x.sum() > 1.645*np.sqrt((x**2).sum()); t, qb = program(File(r).all); bf = t > norm.isf(.025/10615); q = program(File(S).all)[1]; Q = uncanon(q); x = score(R, Q)
        while True:
            lam = rng.uniform(-L, L)
            if rng.random() < np.cos(np.pi*lam/2/L)**2: break
        acc = rng.random(m) < (1+lam*x)/(1+L); k = (~acc).sum(); H = np.concatenate([S, R[acc]]); F = File(H); sc = score(H, Q); xs = score(S, Q); w0 = 1. if round(xs.sum()/np.sqrt((xs**2).sum()), 9) > CUT else 1/EPS; V = [[], []]; W = [[], []]; done = [0, 0]; drawn = 0
        if run == 0: chk = np.r_[np.zeros(n, bool), np.ones(int(acc.sum()), bool)]; assert all((u == v).all() for u, v in zip(F.without(chk), File(S).all))
        while min(done) < B:
            v, D = draws(rng, sc, int(acc.sum()), L, 500)
            a = np.where(np.round((sc.sum()-D@sc)/np.sqrt((sc**2).sum()-D@sc**2), 9) > CUT, 1., EPS); take = rng.random(len(v)) < a; drawn += len(v) if done[1] < B else 0
            for i in range(len(v)):
                use = [done[0] < B, done[1] < B and take[i]]
                if any(use):
                    hit = program(F.without(D[i]))[1] == q
                    for arm in (0, 1):
                        if use[arm]:
                            done[arm] += 1
                            if hit: V[arm].append(v[i]); W[arm].append(1/a[i] if arm else 1.)
        s2, k3, Y, res = (x**2).mean(), (x**3).mean(), x[~acc].sum(), []
        for arm, W0 in ((0, 1.), (1, w0)):
            vk, wk = np.array(V[arm]), np.array(W[arm]); mean = -vk/L*s2; var = np.maximum(s2-vk/L*k3-mean**2, 0); Ys = k*mean+np.sqrt(k*var)*rng.standard_normal(len(vk)); u = rng.random()
            res += [(wk[vk < lam].sum()+u*W0)/(wk.sum()+W0) <= .05, (wk[Ys > Y].sum()+u*(W0+wk[Ys == Y].sum()))/(wk.sum()+W0) <= .05, len(vk)/B]
        out.append(res+[sp, bf, true(Q), true(uncanon(q1)), true(uncanon(qb)), drawn]); np.save(f'{ROOT}/out/grid_{m}_{eff}_{sd}.npy', np.array(out, float))
