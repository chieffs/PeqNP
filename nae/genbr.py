"""Per-branch witness data and Lean text for the split search of L-lib-26128.
Writes gen/branches.lean: for each start s in (0, 20) and each first-level candidate i, a witness number
W_s_i (witnesses of that subtree, packed 33 bits each in search order), a theorem br_s_i, and the root
lemma rootOK_s covering all 60 candidates. usage: genbr.py [dev]"""
import sys
sys.set_int_max_str_digits(0)
src = open('gen26128.py').read().split("out = []")[0]
src = src.replace("tab, witf, outd = sys.argv[1], sys.argv[2], sys.argv[3]", "tab, witf, outd = 'nae5_tab.txt', 'naewit.txt', 'gen'")
exec(src)
dev = len(sys.argv) > 1 and sys.argv[1] == 'dev'

def collect(ch, out):
    c1 = orK(ch)
    if c1 == FULL:
        if len(ch) == 8:
            W = wit[tuple(sorted(ch))]
            assert good(ch, W)
            packed = 0
            for k, (v, B) in enumerate(W):
                pos = sum(1 << t for t in range(8) if ch[t] in B)
                packed += (v + 8 * pos) << (11 * k)
            out.append(packed)
        return
    if len(ch) == 8: return
    a0 = next(a for a in range(32) if not c1 >> a & 1)
    for i in range(NC):
        if K[i] >> a0 & 1 and privOK([i] + ch): collect([i] + ch, out)

lines = []
total = 0
for s in (0, 20):
    c1 = K[s]
    a0 = next(a for a in range(32) if not c1 >> a & 1)
    branches = []
    for i in range(NC):
        if K[i] >> a0 & 1 and privOK([i, s]):
            out = []
            collect([i, s], out)
            total += len(out)
            wn = sum(w << (33 * t) for t, w in enumerate(out))
            branches.append(i)
            lines.append('def W%d_%d : ℕ := %d\n' % (s, i, wn))
            lines.append('set_option maxRecDepth 100000 in\ntheorem br%d_%d : (search 7 [%d, %d] W%d_%d).isSome = true := by\n  %s\n'
                         % (s, i, i, s, s, i, 'sorry' if dev else 'decide +kernel'))
    lines.append('set_option maxRecDepth 100000 in\ntheorem rootOK%d : ∀ i, i < 60 → candOK [%d] (findZ (orK [%d])) i = true →\n'
                 '    ∃ wl wl\', search 7 [i, %d] wl = some wl\' := by\n  intro i hi hc\n  interval_cases i\n' % (s, s, s, s))
    for i in range(NC):
        if i in branches:
            lines.append('  · exact ⟨W%d_%d, Option.isSome_iff_exists.mp br%d_%d⟩\n' % (s, i, s, i))
        else:
            lines.append('  · exact absurd hc (by decide +kernel)\n')
    lines.append('')
print('witnesses', total)
open('gen/branches.lean', 'w').write('\n'.join(lines))
