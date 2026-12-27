"""A mechanical searcher for comparison: every one- and two-condition group on the rounded grid (at least 400 people), 5 outcomes, largest |t|."""
from world import *
CUT = dict(age=range(20, 65, 5), educ_years=range(8, 18, 2), months_unemployed=(6, 12, 18), baseline_earnings=range(250, 1501, 250), distance_km=range(5, 31, 5), female=(1,), married=(1,), urban=(1,), kids=(1, 2, 3))
C = [(v, op, float(c)) for v in BASE for c in CUT[v] for op in ('>=', '<')]; VAR = np.array([BASE.index(v) for v, _, _ in C]); OK = np.triu(VAR[:, None] != VAR[None, :]) | np.eye(len(C), dtype=bool)
def mech(rows):
    Z, T, Y = rows[:, 1:10], rows[:, 0] == 1, (rows[:, 10:]-CEN)/BD; M = np.stack([(Z[:, BASE.index(v)] >= c) if op == '>=' else (Z[:, BASE.index(v)] < c) for v, op, c in C], 1).astype(np.float64); A, B = M[T], M[~T]; na, nb = A.T@A, B.T@B; bst = (0, '')
    for k in range(5):
        a, b = Y[T, k], Y[~T, k]; ma, mb = (A.T*a)@A/np.maximum(na, 1), (B.T*b)@B/np.maximum(nb, 1); va, vb = (A.T*a*a)@A/np.maximum(na, 1)-ma**2, (B.T*b*b)@B/np.maximum(nb, 1)-mb**2; t = (ma-mb)/np.sqrt(va/np.maximum(na, 1)+vb/np.maximum(nb, 1)+1e-300); t = np.where(OK & (na+nb >= 400), t, 0); i, j = np.unravel_index(np.abs(t).argmax(), t.shape)
        if abs(t[i, j]) > bst[0]: bst = (abs(t[i, j]), f"{OUT[k]}|{'&'.join(sorted({f'{C[x][0]}{C[x][1]}{C[x][2]:g}' for x in (i, j)}))}|{'increase' if t[i, j] > 0 else 'decrease'}")
        e = (a.mean()-b.mean())/np.sqrt(a.var()/len(a)+b.var()/len(b))
        if abs(e) > bst[0]: bst = (abs(e), f"{OUT[k]}|everyone|{'increase' if e > 0 else 'decrease'}")
    return bst
def load(path): h = open(path+'/data.csv').readline().strip().split(','); X = np.loadtxt(path+'/data.csv', delimiter=',', skiprows=1); return X[:, [h.index(c) for c in COLS]]
if __name__ == '__main__':
    import time; rng = np.random.default_rng(3); t0 = time.time(); print('questions on the grid', int(OK.sum()+1)*5, 'x 2 directions'); X = [mech(population(rng, 8000)) for _ in range(20)]; print((time.time()-t0)/20, 's per file; null max |t| median', np.median([x[0] for x in X]).round(2)); print(X[:4])
