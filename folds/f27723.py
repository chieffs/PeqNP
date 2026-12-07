import itertools
Cl = [[0, 2, 4], [2, 6, 8], [4, 8, 10], [8, 12, 14], [12, 16, 18], [2, 18, 20], [22, 6, 20], [22, 2, 12], [6, 4, 14], [4, 12, 20], [2, 16, 14], [6, 10, 18], [22, 4, 18], [0, 8, 20]]
E = [tuple(l // 2 for l in c) for c in Cl]
assert all(l % 2 == 0 for c in Cl for l in c)
n = 12
def colorable(edges, nv):
    for a in range(1 << nv):
        if all(len({(a >> v) & 1 for v in e}) > 1 for e in edges): return True
    return False
print('Cl 2-colorable:', colorable(E, n))
# minimal non-2-colorable subsets of edges
mins = []
for r in range(1, 15):
    for T in itertools.combinations(range(14), r):
        if any(set(m) <= set(T) for m in mins): continue
        if not colorable([E[i] for i in T], n): mins.append(T)
print('minimal non-2-colorable edge subsets:', len(mins), [len(m) for m in mins][:20])
for m in mins[:10]:
    vs = sorted({v for i in m for v in E[i]})
    print(m, 'edges', len(m), 'vertices', len(vs))
