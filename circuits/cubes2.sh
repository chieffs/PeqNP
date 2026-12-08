#!/bin/bash
# cubes2.sh TAG KIND ARGS... -- TIMEOUT : cube-and-conquer on the first source of the output gate (one cube per
# source wire); stops every solver as soon as one cube is SAT and decodes the circuit.
#   KIND=tt: ARGS = TABLE n s maxnot     KIND=rep: ARGS = TABLE NL NR s maxnot
TAG=$1; KIND=$2; shift 2
if [ "$KIND" = tt ]; then T=$1; NN=$2; S=$3; MX=$4; TO=$5; ../venv/bin/python ../synth2.py tt $T $NN $S $MX $TAG.cnf > /dev/null
else T=$1; NL=$2; NR=$3; S=$4; MX=$5; TO=$6; NN=$((NL+NR)); ../venv/bin/python ../synth2.py rep $T $NL $NR $S $MX $TAG.cnf > /dev/null; fi
../venv/bin/python - "$TAG" "$S" "$NN" <<'PY'
import json,sys
tag,s,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
mp=json.load(open(tag+'.cnf.map')); base=open(tag+'.cnf').read().split('\n',1)
nv,nc=map(int,base[0].split()[2:4]); j=s-1
for i in range(n+j):
    u=mp['a'][f'{j},{i}']
    open(f'{tag}.c{i}.cnf','w').write(f'p cnf {nv} {nc+1}\n'+base[1]+f'{u} 0\n')
PY
rm -f $TAG.res
ls $TAG.c*.cnf | xargs -P 10 -I{} sh -c 'timeout '$TO' ../../ext/cadical/build/cadical -q {} > {}.out; r=$?; echo "{} $r" >> '$TAG'.res; if [ $r = 10 ]; then pkill -f "cadical -q '$TAG'.c" ; fi'
echo DONE >> $TAG.res
for f in $TAG.c*.cnf.out; do if grep -q "^s SATISFIABLE" $f; then ../venv/bin/python - "$TAG" "$f" <<'PY'
import json,sys
sys.path.insert(0,'..')
from synth2 import decode, simulate
tag,f=sys.argv[1],sys.argv[2]
mp=json.load(open(tag+'.cnf.map'))
model=[int(t) for l in open(f) if l.startswith('v') for t in l.split()[1:]]
g=decode(mp,model)
ok=all(simulate(mp['n'],g,x)==t for x,t in mp['rows'])
open(tag+'.circuit.json','w').write(json.dumps(g))
print('FOUND', len(g), 'gates, verified', ok, g)
PY
fi; done >> $TAG.res
