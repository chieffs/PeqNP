#!/usr/bin/env python3
"""Inline a Lean module and its PEqualNP library imports into one file.

For judge closures that allow only `import Mathlib` and a few Defs modules: the library modules a
proof needs are copied in dependency order, each wrapped in its own `section` so that `open`,
`local notation`, `variable` and `set_option` stay local; unclosed sections/namespaces are closed;
private names that repeat across modules are renamed.

usage: flatten.py LEANDIR ROOTMODULE OUT.lean [--allow PEqualNP.Defs.Base,PEqualNP.Defs.Classes]
       [--tail FILE]   (text appended at the end, e.g. the target theorem)
       [--subst MOD=A,B]  (treat `import MOD` as `import A`, `import B`, e.g. an umbrella import)
"""
import re, sys, os
leandir, root, out = sys.argv[1], sys.argv[2], sys.argv[3]
allow = {'PEqualNP.Defs.Base', 'PEqualNP.Defs.Classes'}
tail = ''
subst = {}
a = sys.argv[4:]
while a:
    if a[0] == '--allow': allow = set(a[1].split(',')); a = a[2:]
    elif a[0] == '--tail': tail = open(a[1]).read(); a = a[2:]
    elif a[0] == '--subst':
        k, v = a[1].split('='); subst[k] = v.split(','); a = a[2:]
    else: sys.exit('bad arg ' + a[0])

def path(m): return os.path.join(leandir, *m.split('.')) + '.lean'
IMP = re.compile(r'^import\s+(\S+)\s*$', re.M)
order, seen, extern = [], set(), set()
def visit(m):
    if m in seen: return
    seen.add(m)
    if not m.startswith('PEqualNP') or m in allow:
        extern.add(m); return
    for d in IMP.findall(open(path(m)).read()):
        for e in subst.get(d, [d]): visit(e)
    order.append(m)
visit(root)
bad = [m for m in extern if m.startswith('PEqualNP') and m not in allow]
if bad: sys.exit('not allowed and not inlinable: %s' % bad)

PRIV = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?private\s+(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)', re.M)
privseen = {}
body = []
for i, m in enumerate(order):
    s = IMP.sub('', open(path(m)).read())
    # a private name is visible only in its own module, so a module-unique suffix is always safe;
    # in one flattened file the private names of different modules would otherwise clash
    for name in sorted(set(PRIV.findall(s)), key=len, reverse=True):
        new = '%s_fl%d' % (name.replace('.', '_'), i)
        s = re.sub(r'(?<![\w.\'])' + re.escape(name) + r'(?![\w\'])', new, s)
    stack = []
    for line in s.split('\n'):
        t = line.strip()
        mm = re.match(r'^(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$', t)
        if mm: stack.append(('section', mm.group(1))); continue
        mm = re.match(r'^namespace\s+(\S+)\s*$', t)
        if mm: stack.append(('namespace', mm.group(1))); continue
        if re.match(r'^mutual\s*$', t): stack.append(('mutual', None)); continue
        if re.match(r'^end(\s+\S+)?\s*$', t) and stack: stack.pop()
    closers = []
    for kind, name in reversed(stack):
        closers.append('end' if kind == 'mutual' or name is None else 'end ' + name)
    body.append('-- ===== inlined: %s =====\nsection\n%s\n%s\nend\n' % (m, s.strip('\n'), '\n'.join(closers)))
hdr = ''.join('import %s\n' % m for m in sorted(extern, key=lambda x: (x != 'Mathlib', x)) if m == 'Mathlib' or m in allow)
if 'import Mathlib\n' not in hdr: hdr = 'import Mathlib\n' + hdr
open(out, 'w').write(hdr + '\n' + '\n'.join(body) + '\n' + tail)
print('%d modules inlined, %d lines -> %s' % (len(order), sum(b.count('\n') for b in body), out), file=sys.stderr)
