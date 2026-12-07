import itertools, sys
Cl = [[0, 2, 4], [2, 6, 8], [4, 8, 10], [8, 12, 14], [12, 16, 18], [2, 18, 20], [22, 6, 20], [22, 2, 12], [6, 4, 14], [4, 12, 20], [2, 16, 14], [6, 10, 18], [22, 4, 18], [0, 8, 20]]
E = [tuple(l // 2 for l in c) for c in Cl]
def colorable(edges, nv):
    for a in range(1 << (nv - 1)):
        if all(len({(a >> v) & 1 for v in e}) > 1 for e in edges): return True
    return False
def minimal(edges, nv):
    return all(colorable(edges[:i] + edges[i + 1:], nv) for i in range(len(edges)))
def partitions(l):
    if not l: yield []; return
    for p in partitions(l[1:]):
        for i in range(len(p)): yield p[:i] + [[l[0]] + p[i]] + p[i + 1:]
        yield [[l[0]]] + p
def search(edges_img, extra):
    """edges_img: list of Cl edge indices (Cp edges); split occurrences into 12+extra vertices"""
    occ = {}
    for ci, d in enumerate(edges_img):
        for p, v in enumerate(E[d]): occ.setdefault(v, []).append((ci, p))
    vs = sorted(occ)
    found = []
    def go(i, left, assign, nv):
        if i == len(vs):
            if left: return
            G = [[None] * 3 for _ in edges_img]
            for (ci, p), u in assign.items(): G[ci][p] = u
            # a Cp edge needs 3 distinct vertices (they map to distinct Cl vertices, so automatic)
            G = [tuple(g) for g in G]
            if not colorable(G, nv) and minimal(G, nv): found.append(G)
            return
        for part in partitions(occ[vs[i]]):
            e = len(part) - 1
            if e > left: continue
            a2 = dict(assign)
            for b, blk in enumerate(part):
                for o in blk: a2[o] = nv + b
            go(i + 1, left - e, a2, nv + len(part))
            if found: return
    go(0, extra, {}, 0)
    return found
k = int(sys.argv[1])
if k == 14:
    r = search(list(range(14)), 2); print('k=14 folds:', len(r), r[:1])
elif k == 15:
    for e in range(14):
        r = search(list(range(14)) + [e], 3)
        print('k=15 dup', e, 'folds:', len(r), r[:1], flush=True)
        if r: break
