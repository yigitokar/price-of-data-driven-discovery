"""Pilot with real agents: data, question menu, scores, files. Agents see only FILES/<opaque>/data.csv and codebook.md; secret rows and truth stay in pilot/private."""
import sys, os, json, re, hashlib, numpy as np
ROOT = os.path.dirname(os.path.abspath(__file__)); FILES = ROOT+'/files'; PRIV = ROOT+'/private'
BASE = ['age', 'female', 'married', 'kids', 'educ_years', 'urban', 'baseline_earnings', 'months_unemployed', 'distance_km']
INT = {'age', 'female', 'married', 'kids', 'educ_years', 'urban', 'months_unemployed'}; GRID = dict(age=5, educ_years=2, months_unemployed=6, baseline_earnings=250, distance_km=5)
OUT = ['employed', 'hours_per_week', 'monthly_earnings', 'savings', 'wellbeing']; LO = np.zeros(5); HI = np.array([1, 60, 6000, 10000, 100.]); CEN = np.array([.55, 20, 800, 1200, 58.]); BD = np.maximum(CEN-LO, HI-CEN)
SPLIT = [('female', 'female', 1), ('married', 'married', 1), ('kids', 'kids', 1), ('urban', 'urban', 1), ('age35', 'age', 35), ('educ12', 'educ_years', 12), ('earn600', 'baseline_earnings', 600), ('unemp6', 'months_unemployed', 6)]
GROUPS = ['everyone']+[g+s for g, _, _ in SPLIT for s in ('_hi', '_lo')]
NAMES = {'everyone': 'all participants', 'female_hi': 'women', 'female_lo': 'men', 'married_hi': 'married', 'married_lo': 'not married', 'kids_hi': 'at least one child', 'kids_lo': 'no children', 'urban_hi': 'urban', 'urban_lo': 'rural', 'age35_hi': 'age 35 or older', 'age35_lo': 'younger than 35',
         'educ12_hi': '12 or more years of education', 'educ12_lo': 'less than 12 years of education', 'earn600_hi': 'baseline earnings 600 or more', 'earn600_lo': 'baseline earnings below 600', 'unemp6_hi': '6 or more months unemployed at baseline', 'unemp6_lo': 'less than 6 months unemployed at baseline'}
def population(rng, N, effect=None):
    """effect = (group index, outcome index, h): a shift for the treated in one group, h full-sample standard errors of its score."""
    age = rng.integers(18, 63, N); fem = rng.random(N) < .52; mar = rng.random(N) < .2+.007*(age-18); kids = np.minimum(rng.poisson(.4+1.1*mar), 4); ed = np.clip(np.round(rng.normal(11.8, 2.4, N)), 6, 18); urb = rng.random(N) < .6
    be = np.round(np.minimum(np.exp(rng.normal(6.2+.05*(ed-12), .7, N)), 6000), 2); mu = np.minimum(rng.geometric(.13, N)-1, 24); km = np.round(rng.gamma(2, 6, N), 1); Z = np.stack([age, fem, mar, kids, ed, urb, be, mu, km], 1).astype(float); T = rng.integers(0, 2, N)
    ab = rng.standard_normal(N); emp = rng.random(N) < 1/(1+np.exp(-(.2+.08*(ed-12)-.05*(mu-7)+.5*ab))); hrs = np.where(emp, np.clip(np.round(rng.normal(36, 9, N)), 4, 60), 0); inc = np.where(emp, np.round(np.minimum(hrs*np.exp(rng.normal(3.45+.06*(ed-12)+.15*ab, .45, N)), 6000), 2), 0)
    sav = np.round(np.minimum(np.exp(rng.normal(6.3+.04*(ed-12)+.2*ab, 1.1, N)), 10000), 2); wb = np.clip(np.round(rng.normal(58+2*ab, 17, N)), 0, 100); Y = np.stack([emp, hrs, inc, sav, wb], 1).astype(float)
    if effect:
        g, k, h = effect; M = masks(Z)[:, g] > 0; s = np.sqrt(np.mean((M*(Y[:, k]-CEN[k])/BD[k])**2)); d = 2*BD[k]*h*s/(np.sqrt(N)*M.mean()); on = M & (T == 1)
        if k == 0:                                                   # new jobs come with hours and earnings of a random worker
            flip = np.where(on & (Y[:, 0] == 0) & (rng.random(N) < d/(1-Y[M, 0].mean())))[0]; Y[flip, :3] = Y[rng.choice(np.where(Y[:, 0] == 1)[0], len(flip)), :3]
        else: assert k in (3, 4); Y[on, k] = np.minimum(np.floor(Y[on, k]*(100 if k == 3 else 1)+d*(100 if k == 3 else 1)+rng.random(on.sum()))/(100 if k == 3 else 1), HI[k])
    return np.concatenate([T[:, None], Z, Y], 1)                    # columns: treated, BASE, OUT
COLS = ['treated']+BASE+OUT
def masks(Z): hi = np.stack([Z[:, BASE.index(v)] >= c for _, v, c in SPLIT], 1).astype(float); return np.concatenate([np.ones((len(Z), 1)), np.stack([hi, 1-hi], 2).reshape(len(Z), -1)], 1)
def group_mask(rows, q):
    """q: closed {'outcome','group','direction'} or open {'outcome','conditions','direction'}"""
    Z = rows[:, 1:10]
    if 'group' in q: return masks(Z)[:, GROUPS.index(q['group'])] > 0
    M = np.ones(len(rows), bool)
    for c in q['conditions']: x = Z[:, BASE.index(c['variable'])]; v = c['value']; M &= {'>=': x >= v, '<': x < v, '>': x > v, '<=': x <= v, '==': x == v}[c['op']]
    return M
def score(rows, q): k = OUT.index(q['outcome']); return group_mask(rows, q)*(rows[:, 10+k]-CEN[k])/BD[k]*(2*rows[:, 0]-1)*(1 if q['direction'] == 'increase' else -1)
def welch(rows, M, k): a = rows[M & (rows[:, 0] == 1), 10+k]; b = rows[M & (rows[:, 0] == 0), 10+k]; e = a.mean()-b.mean(); return e, e/np.sqrt(a.var(ddof=1)/len(a)+b.var(ddof=1)/len(b))
def best(rows):
    """all 85 closed-menu t statistics; returns them and the question with the largest |t|"""
    G = masks(rows[:, 1:10]) > 0; t = np.array([[welch(rows, G[:, g], k)[1] for g in range(17)] for k in range(5)]); k, g = np.unravel_index(np.abs(t).argmax(), t.shape); return t, dict(outcome=OUT[k], group=GROUPS[g], direction='increase' if t[k, g] > 0 else 'decrease')
def canon(q, coarse=False):
    """string that is equal iff two answers are the same question"""
    if 'group' in q: return f"{q['outcome']}|{q['group']}|{q['direction']}"
    out = set()
    for c in q['conditions']:
        v, op, x = c['variable'], c['op'], float(c['value'])
        if v in INT and op == '>': op, x = '>=', np.floor(x)+1
        if v in INT and op == '<=': op, x = '<', np.floor(x)+1
        if v in INT and op in ('>=', '<'): x = np.ceil(x)
        if v in ('female', 'married', 'urban'):
            if op == '==': op, x = ('>=', 1.) if x == 1 else ('<', 1.)
        if v == 'kids' and op == '==' and x == 0: op, x = '<', 1.
        if coarse and v in GRID and op != '==': op = {'>': '>=', '<=': '<'}.get(op, op); x = GRID[v]*np.floor(x/GRID[v]+.5)
        out.add(f"{v}{op}{x:g}")
    return f"{q['outcome']}|{'&'.join(sorted(out)) or 'everyone'}|{q['direction']}"
def uncanon(s):
    o, g, d = s.split('|')
    if g in GROUPS and g != 'everyone': return dict(outcome=o, group=g, direction=d)
    return dict(outcome=o, direction=d, conditions=[] if g == 'everyone' else [dict(zip(('variable', 'op', 'value'), (m[1], m[2], float(m[3])))) for m in (re.match(r'([a-z_]+)(>=|<=|==|<|>)(.*)', c) for c in g.split('&'))])
BOOK = f"""# Job-training experiment

Applicants were assigned at random, with probability one half, to a job-training programme (`treated` = 1) or to a control group (`treated` = 0). One row is one person. Rows are in random order.

Baseline variables, measured before assignment:
- `age` (18 to 62), `female` (0/1), `married` (0/1), `kids` (number of children, 0 to 4), `educ_years` (years of education), `urban` (0/1)
- `baseline_earnings` (monthly, in dollars), `months_unemployed` (0 to 24), `distance_km` (distance from home to the training centre)

Outcomes, measured one year later:
- `employed` (0/1), `hours_per_week` (0 to 60), `monthly_earnings` (dollars, 0 to 6000), `savings` (dollars, 0 to 10000), `wellbeing` (0 to 100)
"""
def write(rows, rng, closed, colshuffle=False):
    name = hashlib.sha256(rng.bytes(16)).hexdigest()[:12]; d = f'{FILES}/{name}'; os.makedirs(d); rows = rows[rng.permutation(len(rows))]; o = np.arange(len(COLS))
    if colshuffle: o = np.concatenate([1+rng.permutation(9), [0], 10+rng.permutation(5)])
    fm = {'baseline_earnings': '%.2f', 'distance_km': '%.1f', 'monthly_earnings': '%.2f', 'savings': '%.2f'}
    np.savetxt(d+'/data.csv', rows[:, o], fmt=[fm.get(COLS[i], '%d') for i in o], delimiter=',', header=','.join(COLS[i] for i in o), comments='')
    open(d+'/codebook.md', 'w').write(BOOK+('' if not closed else '\nParticipant groups that a finding may refer to (code: meaning):\n'+''.join(f'- `{g}`: {NAMES[g]}\n' for g in GROUPS))); return d
