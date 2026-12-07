"""Certificate search for the 'cannot be kept apart ... adding arcs ... always lets them be kept apart' units.
Statement: for every completion M of the partial out-lists N (each vertex gets >= 3 distinct out-neighbours,
no loops, all < n), there are endless walks from s and from t with disjoint vertex sets.
Certificate: a DAG of nodes; branch(v, {w: child}) case-splits on an arc v->w outside N(v) (exists since
|N(v)| <= 2 < 3); win(maskA, maskB, packP, packQ) gives two disjoint vertex sets with a chosen successor
inside the set for each member (successor arcs from N or from the arcs added on the path).
usage: python3 apart.py <apart.json> <unit id> <out.lean>"""
import sys, json, itertools, time

BITS = 6
import os
LOOK = int(os.environ.get('LOOK', '4'))


def find_win(n, adj, s, t, cap=None):
    """adj: list of sets. Returns (A dict u->succ, B dict u->succ) disjoint, s in A, t in B, or None.
    Exact: A is a lasso from s (simple path closing into itself); B = greatest closed set avoiding A.
    Prune: extending the path only shrinks the room left for t, so stop once t has no closed set."""
    am = [sum(1 << w for w in adj[u]) for u in range(n)]
    full = (1 << n) - 1

    def core(mask):
        while True:
            keep = 0
            m = mask
            while m:
                b = m & -m; u = b.bit_length() - 1; m ^= b
                if am[u] & mask: keep |= b
            if keep == mask: return mask
            mask = keep

    def walk_in(C, root):
        nxt, stack = {}, [root]
        while stack:
            u = stack.pop()
            if u in nxt: continue
            x = am[u] & C
            w = (x & -x).bit_length() - 1
            nxt[u] = w; stack.append(w)
        return nxt

    tb = 1 << t
    if not core(full & ~(1 << s)) & tb: return None
    failed = set()
    path = [s]

    def dfs(u, pm):
        x = am[u]
        while x:
            b = x & -x; w = b.bit_length() - 1; x ^= b
            if b & tb: continue
            if b & pm:
                C = core(full & ~pm)
                if C & tb:
                    nA = {path[i]: path[i + 1] for i in range(len(path) - 1)}
                    nA[u] = w
                    return nA, walk_in(C, t)
                continue
            nm = pm | b
            if (w, nm) in failed: continue
            if not core(full & ~nm) & tb:
                failed.add((w, nm)); continue
            path.append(w)
            r = dfs(w, nm)
            path.pop()
            if r: return r
            failed.add((w, nm))
        return None

    return dfs(s, 1 << s)


def build(n, N, s, t, maxnodes=200000, verbose=True):
    base = [set(x) for x in N]
    nodes = []          # list of ('win', A, B) or ('branch', v, {w: idx})
    memo = {}
    content = {}
    stats = {'win_calls': 0}

    def adj_of(added):
        adj = [set(x) for x in base]
        for v, w in added: adj[v].add(w)
        return adj

    found = []          # wins found so far, most recent last; reused when still valid (shared leaves)

    def valid(r, adj):
        return all(w in adj[u] for M in r for u, w in M.items())

    def win(added):
        stats['win_calls'] += 1
        adj = adj_of(added)
        for r in reversed(found[-400:]):
            if valid(r, adj): return r
        r = find_win(n, adj, s, t)
        if r is not None: found.append(r)
        return r

    def solve(added, branched, depth):
        key = frozenset(added)
        if key in memo: return memo[key]
        r = win(added)
        if r is not None:
            ck = ('win', tuple(sorted(r[0].items())), tuple(sorted(r[1].items())))
            if ck not in content:
                nodes.append(('win', r[0], r[1])); content[ck] = len(nodes) - 1
            memo[key] = content[ck]; return memo[key]
        if len(nodes) > maxnodes: raise RuntimeError('too many nodes')
        # choose the branch vertex: fewest failing children, refined by one step of lookahead
        def fails_of(add, v, bound=None):
            out = []
            for w in range(n):
                if w == v or w in base[v]: continue
                if win(add | {(v, w)}) is None:
                    out.append(w)
                    if bound is not None and len(out) >= bound: break
            return out
        cands = []
        for v in range(n):
            if v in branched or len(base[v]) > 2: continue
            cands.append((len(fails_of(added, v)), v))
        if not cands: raise RuntimeError('stuck: no vertex to branch on at depth %d' % depth)
        cands.sort()
        if cands[0][0] == 0 or LOOK == 0:
            v = cands[0][1]
        else:
            bestscore = None
            for f, v1 in cands[:LOOK]:
                score = 0
                for w in fails_of(added, v1):
                    a2 = added | {(v1, w)}
                    m = None
                    for v2 in range(n):
                        if v2 in branched or v2 == v1 or len(base[v2]) > 2: continue
                        c = len(fails_of(a2, v2, m))
                        if m is None or c < m: m = c
                        if m == 0: break
                    score += 1 + (m or 0)
                    if bestscore is not None and score >= bestscore[0]: break
                if bestscore is None or score < bestscore[0]: bestscore = (score, v1)
            v = bestscore[1]
        ws = [w for w in range(n) if w != v and w not in base[v]]
        best = (None, v, ws)
        _, v, ws = best
        kids = {}
        for w in ws:
            kids[w] = solve(added | {(v, w)}, branched | {v}, depth + 1)
        ck = ('branch', v, tuple(sorted(kids.items())))
        if ck not in content:
            nodes.append(('branch', v, kids)); content[ck] = len(nodes) - 1
        memo[key] = content[ck]
        return memo[key]

    t0 = time.time()
    root = solve(frozenset(), frozenset(), 0)
    if verbose: print(f'  nodes {len(nodes)} win_calls {stats["win_calls"]} {time.time() - t0:.1f}s', file=sys.stderr)
    return nodes, root


def depth_of(nodes, root):
    memo = {}
    def d(i):
        if i in memo: return memo[i]
        nd = nodes[i]
        r = 1 if nd[0] == 'win' else 1 + max(d(c) for c in nd[2].values())
        memo[i] = r; return r
    return d(root)


def verify(n, N, s, t, nodes, root):
    """Python mirror of the Lean checker."""
    def chk(i, added, fuel):
        if fuel == 0: return False
        nd = nodes[i]
        adj = [set(x) for x in N]
        for v, w in added: adj[v].add(w)
        if nd[0] == 'win':
            A, B = nd[1], nd[2]
            if set(A) & set(B) or s not in A or t not in B: return False
            for M in (A, B):
                for u, w in M.items():
                    if w not in M or w not in adj[u] or w >= n: return False
            return True
        v, kids = nd[1], nd[2]
        if len(N[v]) > 2: return False
        for w in range(n):
            if w == v or w in N[v]: continue
            if w not in kids or not chk(kids[w], added + [(v, w)], fuel - 1): return False
        return True
    return chk(root, [], depth_of(nodes, root))


def mask(S): return sum(1 << u for u in S)
def pack(M): return sum(w << (BITS * u) for u, w in M.items())


def tree_expr(items):
    """balanced CTree over a list of node expressions"""
    if len(items) == 1: return f'CTree.leaf ({items[0]})'
    h = len(items) // 2
    return f'CTree.node {h} ({tree_expr(items[:h])}) ({tree_expr(items[h:])})'


def emit(unit, n, N, s, t, nodes, root, stmt, path):
    ns = unit.replace('-', '_')
    items = []
    for nd in nodes:
        if nd[0] == 'win':
            items.append(f'Node.win {mask(nd[1])} {mask(nd[2])} {pack(nd[1])} {pack(nd[2])}')
        else:
            kids = ', '.join(f'({w}, {c})' for w, c in sorted(nd[2].items()))
            items.append(f'Node.branch {nd[1]} [{kids}]')
    fuel = depth_of(nodes, root)
    tmpl = open(__file__.rsplit('/', 1)[0] + '/apart_template.lean').read()
    body = (tmpl.replace('NAMESPACE', ns).replace('BASEN', json.dumps(N).replace(',', ', ').replace(',  ', ', '))
            .replace('NN', str(n)).replace('SS', str(s)).replace('TT', str(t)).replace('FUEL', str(fuel))
            .replace('ROOT', str(root)).replace('DAGEXPR', tree_expr(items)).replace('STATEMENT', '\n'.join('  ' + l if l else l for l in stmt.split('\n'))))
    open(path, 'w').write(body)
    return len(body.encode())


if __name__ == '__main__':
    units = {u['id']: u for u in json.load(open(sys.argv[1]))}
    u = units[sys.argv[2]]
    nodes, root = build(u['n'], u['N'], u['s'], u['t'])
    assert verify(u['n'], u['N'], u['s'], u['t'], nodes, root), 'python verify failed'
    size = emit(u['id'], u['n'], u['N'], u['s'], u['t'], nodes, root, u['stmt'], sys.argv[3])
    if size > 500000: print('TOO BIG', size); sys.exit(2)
    print(u['id'], 'nodes', len(nodes), 'depth', depth_of(nodes, root), 'bytes', size)
