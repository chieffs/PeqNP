"""Fill the merged L-lib-28392 ring-refutation checker (main of open-goat/pequalnp-proofs, Apache-2.0) with a
derivation from `wres ring k m s t W derfile`, for a row stating that Cls (Ring k m) s t has a width-W refutation.
usage: gen_ring.py <unit id> k m s t W <derfile> <out.lean>
The template is read from $PNP_REPO/lean/PEqualNP/Outside/L_lib_28392.lean (default ~/pequalnp/pequalnp-proofs).
The final statement is the template's with the parameters replaced; `tools/pnp.sh check` compares it with the row."""
import os
import sys, json, math
uid, k, m, s, t, W, der, out = sys.argv[1], *map(int, sys.argv[2:7]), sys.argv[7], sys.argv[8]
REPO = os.environ.get('PNP_REPO', os.path.expanduser('~/pequalnp/pequalnp-proofs'))
src = open(os.path.join(REPO, 'lean/PEqualNP/Outside/L_lib_28392.lean')).read()
src = src.replace('set_option maxRecDepth 2000000 in\ndef resProof', 'set_option maxRecDepth 2000000 in\nset_option maxHeartbeats 0 in\ndef resProof')
stmt = None
ns = uid.replace('-', '_')
n = k * m
N = []
for v in range(n):
    l = [(v // m) * m + (v % m + 1) % m]
    if (v % m) % 2 == 0 and v // m + 1 < k: l.append(v + m)
    if (v % m) % 2 == 1 and 1 <= v // m: l.append(v - m)
    N.append(l)
init = [[2 * s], [2 * t + 1]] + [[2 * v + 1] + [2 * y for y in N[v]] for v in range(n)] + [[2 * v] + [2 * y + 1 for y in N[v]] for v in range(n)]
where = {}
for i, c in enumerate(init): where.setdefault(frozenset(c), i)
rows = []
for line in open(der):
    a, b = line.split('|'); i, lits = a.split(':'); p1, p2, x = map(int, b.split())
    rows.append((int(i), tuple(map(int, lits.split())), p1, p2, x))
idmap = {}
steps = []
nxt = len(init)
for i, c, p1, p2, x in rows:
    if p1 < 0:
        idmap[i] = where[frozenset(c)]
    else:
        steps.append((list(c), idmap[p1], idmap[p2], x)); idmap[i] = nxt; nxt += 1
assert steps[-1][0] == []
depth = max(1, math.ceil(math.log2(nxt)))
proof = 'def resProof : List (List ℕ × ℕ × ℕ × ℕ) := [' + ','.join(f'([{",".join(map(str, c))}],{a},{b},{x})' for c, a, b, x in steps) + ']'
lines = src.split('\n')
lines = [proof if l.startswith('def resProof') else l for l in lines]
body = '\n'.join(lines)
reps = [('L_lib_28392', ns), ('def depth : ℕ := 10', f'def depth : ℕ := {depth}'), ('ringN 5 14', f'ringN {k} {m}'),
        ('[[2 * 0], [2 * 7 + 1]]', f'[[2 * {s}], [2 * {t} + 1]]'), ('toFinsetCl [2 * 0] = {(0, true)}', f'toFinsetCl [2 * {s}] = {{({s}, true)}}'),
        ('toFinsetCl [2 * 7 + 1] = {(7, false)}', f'toFinsetCl [2 * {t} + 1] = {{({t}, false)}}'),
        ('(cl.length ≤ 4)', f'(cl.length ≤ {W})'), ('.card ≤ 4 →', f'.card ≤ {W} →'), ('Der (Cls (Ring 5 14) 0 7) 4 ∅', f'Der (Cls (Ring {k} {m}) {s} {t}) {W} ∅')]
for a, b in reps:
    assert a in body, a
    body = body.replace(a, b)
# final theorem: use the record's statement verbatim
if stmt is None: open(out, 'w').write(body); print(uid, 'steps', len(steps), 'depth', depth, 'bytes', len(body.encode())); sys.exit()
head, tail = body.split(f'theorem PEqualNP.Outside.{ns} : (\n', 1)
proofpart = tail.split('\n  ) := by', 1)[1]
body = head + f'theorem PEqualNP.Outside.{ns} : (\n' + '\n'.join('  ' + l if l else l for l in stmt.split('\n')) + '\n  ) := by' + proofpart
open(out, 'w').write(body)
print(uid, 'steps', len(steps), 'depth', depth, 'bytes', len(body.encode()))
