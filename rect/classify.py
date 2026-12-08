"""Orbits of the maximal all-0 rectangles of the 31x31 table under all its symmetries (PGL(3,5) and a duality),
with a geometric description of each orbit's representative."""
import random, itertools, collections
from plane import *
random.seed(3)
def tab(p):
    T = []
    for byte in range(4):
        t = [0] * 256
        for v in range(256):
            m = 0
            for b in range(8):
                if v >> b & 1 and byte * 8 + b < N: m |= 1 << p[byte * 8 + b]
            t[v] = m
        T.append(t)
    return T
pm = lambda T, x: T[0][x & 255] | T[1][(x >> 8) & 255] | T[2][(x >> 16) & 255] | T[3][(x >> 24) & 255]
gens = []
while len(gens) < 2:
    A = [[random.randrange(q) for _ in range(3)] for _ in range(3)]
    if det(A): rp, cp = perm_of(A); gens.append(('m', tab(rp), tab(cp)))
# duality: find a, b with M[i][j] = M[(a j + b) % N][(a i + b) % N]
a, b = next((a, b) for a in range(1, N) for b in range(N) if all(M[i][j] == M[(a*j+b)%N][(a*i+b)%N] for i in range(N) for j in range(N)))
dl = [(a * j + b) % N for j in range(N)]       # column j -> row dl[j]; row i -> column dl[i]
TD = tab(dl)
rects = [tuple(map(int, l.split())) for l in open('rects.txt').read().split('\n')[1:] if l.strip()]
idx = {r: i for i, r in enumerate(rects)}
parent = list(range(len(rects)))
def find(x):
    while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
    return x
for i, (A_, B_) in enumerate(rects):
    for _, TR, TC in gens:
        j = idx[(pm(TR, A_), pm(TC, B_))]
        ri, rj = find(i), find(j)
        if ri != rj: parent[ri] = rj
    j = idx[(pm(TD, B_), pm(TD, A_))]          # dual: lines become points
    ri, rj = find(i), find(j)
    if ri != rj: parent[ri] = rj
orb = collections.defaultdict(list)
for i in range(len(rects)): orb[find(i)].append(i)
pc = lambda x: bin(x).count('1')
def collinear(pts):
    return len(pts) < 3 or all(det([PTS[R2P[x]] for x in t]) == 0 for t in itertools.combinations(pts, 3))
def describe(Amask):
    P = [i for i in range(N) if Amask >> i & 1]
    if len(P) > 12: return f'{len(P)} points'
    # count collinear triples
    tri = sum(1 for t in itertools.combinations(P, 3) if det([PTS[R2P[x]] for x in t]) == 0)
    return f'{len(P)} points, {tri} collinear triples' + (' (an arc: no three on a line)' if tri == 0 else '') + (' (all on one line)' if collinear(P) and len(P) > 2 else '')
rows = []
for r, members in orb.items():
    A_, B_ = rects[members[0]]
    # pick the member with fewer points for the description
    best = min((rects[m] for m in members), key=lambda x: pc(x[0]))
    rows.append((pc(best[0]) * pc(best[1]), len(members), pc(best[0]), pc(best[1]), describe(best[0])))
rows.sort(reverse=True)
print('orbits under all symmetries:', len(rows))
for area, size, p, l, d in rows[:25]:
    print(f'area {area:3d} = {p} points x {l} lines   orbit size {size:7d}   points: {d}')
