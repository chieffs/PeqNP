import itertools, re, subprocess
cls = []
for line in open('nae5_tab.txt'):
    m = re.match(r'clause (\d+): (.*)', line)
    if m: cls.append(tuple((int(t[1:]), 1 if t[0] == '-' else 0) for t in m.group(2).split()))
def cc(c):
    c = tuple(sorted(c)); s0 = c[0][1]; return tuple((v, s ^ s0) for v, s in c)
idx = {c: i for i, c in enumerate(cls)}
syms = [(p, f) for p in itertools.permutations(range(5)) for f in range(32)]
def act(g, i):
    p, f = g; return idx[cc(tuple((p[v], s ^ (f >> v & 1)) for v, s in cls[i]))]
c2, c3 = 0, 20
for c in (c2, c3):
    stab = [g for g in syms if act(g, c) == c]
    seen, reps = set(), []
    for j in range(len(cls)):
        if j == c or j in seen: continue
        orb = {act(g, j) for g in stab}; seen |= orb; reps.append((j, len(orb)))
    print('start', c, 'stabilizer', len(stab), 'orbit reps of other clauses:', reps)
    open('reps_%d.txt' % c, 'w').write(' '.join(str(j) for j, _ in reps))
