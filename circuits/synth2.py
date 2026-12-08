#!/usr/bin/env python3
"""Exact synthesis of fan-in-two AND/OR(/NOT) circuits by SAT, DIMACS out, for external solvers (CaDiCaL)
and cube-and-conquer.  Circuit: inputs 0..n-1, gate j is wire n+j and reads earlier wires only (ReadsBack);
the last gate is the output.  Constraints: right on the given rows; at most MAXNOT NOT gates.
Symmetry breaking (each keeps some circuit of least size whenever one exists):
  * binary gates read two different wires, first source below second;
  * every gate but the last is read by a later gate;
  * a NOT gate does not read a NOT gate;
  * adjacent independent gates (gate j+1 does not read wire n+j) have nondecreasing first source.
usage (library): build(n, rows, s, maxnot) -> (clauses, nvars, decode); see __main__ for the CLI:
  synth2.py rep TABLE NL NR s maxnot out.cnf      (Represents: rows with one left and one right input on)
  synth2.py tt  TABLE n s maxnot out.cnf          (full truth table of n inputs, bit index = sum x_i 2^i)
Writes out.cnf and out.cnf.map (json: how to decode a model)."""
import sys, json, itertools

def build(n, rows, s, maxnot, strong=False):
    """rows: list of (input bits tuple, target bool)."""
    top = [0]
    def new():
        top[0] += 1; return top[0]
    cl = []
    T = new(); cl.append([T])
    R = len(rows)
    val = {}
    for i in range(n):
        for r, (x, _) in enumerate(rows): val[i, r] = T if x[i] else -T
    OPS = ['and', 'or', 'not'] if maxnot > 0 else ['and', 'or']
    op = {}; a = {}; b = {}; Aord = {}
    for j in range(s):
        w = n + j
        for o in OPS: op[j, o] = new()
        cl.append([op[j, o] for o in OPS])
        for o1, o2 in itertools.combinations(OPS, 2): cl.append([-op[j, o1], -op[j, o2]])
        for i in range(w): a[j, i] = new(); b[j, i] = new()
        cl.append([a[j, i] for i in range(w)]); cl.append([b[j, i] for i in range(w)])
        for i1, i2 in itertools.combinations(range(w), 2):
            cl.append([-a[j, i1], -a[j, i2]]); cl.append([-b[j, i1], -b[j, i2]])
        # binary: first < second; NOT: second = first
        for i in range(w):
            for k in range(i + 1):
                for o in ('and', 'or'): cl.append([-op[j, o], -a[j, i], -b[j, k]])
            if 'not' in OPS: cl.append([-op[j, 'not'], -a[j, i], b[j, i]])
        # order variables Aord[j,i] <-> first source >= i
        for i in range(w + 1): Aord[j, i] = new()
        for i in range(w + 1):
            ks = [a[j, k] for k in range(i, w)]
            cl.append([-Aord[j, i]] + ks)
            for k in ks: cl.append([Aord[j, i], -k])
        # values
        for r in range(R):
            v = new(); val[w, r] = v
            va, vb = new(), new()
            for i in range(w):
                cl += [[-a[j, i], -va, val[i, r]], [-a[j, i], va, -val[i, r]],
                       [-b[j, i], -vb, val[i, r]], [-b[j, i], vb, -val[i, r]]]
            cl += [[-op[j, 'and'], -v, va], [-op[j, 'and'], -v, vb], [-op[j, 'and'], v, -va, -vb],
                   [-op[j, 'or'], v, -va], [-op[j, 'or'], v, -vb], [-op[j, 'or'], -v, va, vb]]
            if 'not' in OPS: cl += [[-op[j, 'not'], v, va], [-op[j, 'not'], -v, -va]]
    # output = last gate
    for r, (_, t) in enumerate(rows): cl.append([val[n + s - 1, r] if t else -val[n + s - 1, r]])
    # every gate but the last is read
    for j in range(s - 1):
        w = n + j
        cl.append([a[k, w] for k in range(j + 1, s)] + [b[k, w] for k in range(j + 1, s)])
    if 'not' in OPS:
        # at most maxnot NOT gates (sequential counter for maxnot = 1, else pairwise-free cardinality)
        nots = [op[j, 'not'] for j in range(s)]
        if maxnot == 1:
            for x, y in itertools.combinations(nots, 2): cl.append([-x, -y])
        elif maxnot < s:
            from pysat.card import CardEnc, EncType
            enc = CardEnc.atmost(nots, maxnot, top_id=top[0], encoding=EncType.seqcounter)
            cl += enc.clauses; top[0] = max(top[0], enc.nv)
        # a NOT gate does not read a NOT gate
        for j in range(s):
            for k in range(j):
                cl.append([-op[j, 'not'], -a[j, n + k], -op[k, 'not']])
    # adjacent independent gates: nondecreasing first source
    for j in range(s - 1):
        w = n + j
        for i in range(1, w + 1):
            cl.append([a[j + 1, w], b[j + 1, w], -Aord[j, i], Aord[j + 1, i]])
    if strong:
        # (sound when sizes are searched in increasing order: a SMALLEST circuit has none of these)
        # every gate differs from every earlier wire and from both constants on the rows
        R_ = len(rows)
        for j in range(s):
            w = n + j
            for k in range(w):
                d = [new() for _ in range(R_)]
                for r in range(R_):      # d_r -> (val[w,r] != val[k,r])
                    cl.append([-d[r], val[w, r], val[k, r]]); cl.append([-d[r], -val[w, r], -val[k, r]])
                cl.append(d)
            cl.append([val[w, r] for r in range(R_)])          # not constant false
            cl.append([-val[w, r] for r in range(R_)])         # not constant true
        # full lexicographic order (first source, second source, op) of adjacent independent gates
        Bord = {}
        for j in range(s):
            w = n + j
            for i in range(w + 1):
                Bord[j, i] = new(); ks = [b[j, k] for k in range(i, w)]
                cl.append([-Bord[j, i]] + ks)
                for k in ks: cl.append([Bord[j, i], -k])
        oi = {o: t for t, o in enumerate(OPS)}
        for j in range(s - 1):
            w = n + j
            for i in range(w):
                # first sources equal (= i) and independent -> second source of j <= second source of j+1
                for t in range(1, w + 1):
                    cl.append([a[j + 1, w], b[j + 1, w], -a[j, i], -a[j + 1, i], -Bord[j, t], Bord[j + 1, t]])
                # first and second sources equal -> op of j <= op of j+1 (and < or)
                for k in range(w):
                    for o1 in OPS:
                        for o2 in OPS:
                            if oi[o1] > oi[o2]:
                                cl.append([a[j + 1, w], b[j + 1, w], -a[j, i], -a[j + 1, i], -b[j, k], -b[j + 1, k], -op[j, o1], -op[j + 1, o2]])
    mp = {'n': n, 's': s, 'ops': OPS, 'op': {f'{j},{o}': op[j, o] for (j, o) in op},
          'a': {f'{j},{i}': a[j, i] for (j, i) in a}, 'b': {f'{j},{i}': b[j, i] for (j, i) in b}}
    return cl, top[0], mp

def decode(mp, model):
    m = set(l for l in model if l > 0)
    n, s = mp['n'], mp['s']
    gates = []
    for j in range(s):
        o = next(o for o in mp['ops'] if mp['op'][f'{j},{o}'] in m)
        ai = next(i for i in range(n + j) if mp['a'][f'{j},{i}'] in m)
        bi = next(i for i in range(n + j) if mp['b'][f'{j},{i}'] in m)
        gates.append((o, [ai] if o == 'not' else [ai, bi]))
    return gates

def simulate(n, gates, x):
    w = list(x)
    for o, ins in gates:
        w.append(w[ins[0]] and w[ins[1]] if o == 'and' else (w[ins[0]] or w[ins[1]]) if o == 'or' else (not w[ins[0]]))
    return w[-1]

def rep_rows(T, NL, NR):
    rows = []
    for u in range(NL):
        for v in range(NR):
            x = [False] * (NL + NR); x[u] = True; x[NL + v] = True
            rows.append((tuple(x), bool((T >> (NR * u + v)) & 1)))
    return rows

if __name__ == '__main__':
    sys.argv = [x for x in sys.argv if x != '--strong'] + (['--strong'] if '--strong' in sys.argv else [])
    kind = sys.argv[1]
    if kind == 'rep':
        T, NL, NR, s, mx, out = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
        n, rows = NL + NR, rep_rows(T, NL, NR)
    else:
        T, n, s, mx, out = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
        rows = [(tuple(bool(r >> i & 1) for i in range(n)), bool(T >> r & 1)) for r in range(1 << n)]
    cl, nv, mp = build(n, rows, s, mx, strong=('--strong' in sys.argv))
    with open(out, 'w') as f:
        f.write(f'p cnf {nv} {len(cl)}\n')
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    mp['rows'] = rows
    json.dump(mp, open(out + '.map', 'w'))
    print('vars', nv, 'clauses', len(cl))
