#!/bin/bash
# cubes.sh TAG T NL NR s maxnot timeout : cube-and-conquer on the position of the NOT gate (none, or gate j)
TAG=$1; T=$2; NL=$3; NR=$4; S=$5; MX=$6; TO=$7
cd /home/karma/pequalnp/solver/syn
../venv/bin/python ../synth2.py rep $T $NL $NR $S $MX $TAG.cnf > /dev/null
../venv/bin/python - "$TAG" "$S" <<'PY'
import json,sys
tag,s=sys.argv[1],int(sys.argv[2])
mp=json.load(open(tag+'.cnf.map')); base=open(tag+'.cnf').read().split('\n',1)
nv,nc=map(int,base[0].split()[2:4])
cubes=[('none',[-mp['op'][f'{j},not'] for j in range(s)])]+[(f'not{j}',[mp['op'][f'{j},not']]) for j in range(s)]
for name,units in cubes:
    open(f'{tag}.{name}.cnf','w').write(f'p cnf {nv} {nc+len(units)}\n'+base[1]+''.join(f'{u} 0\n' for u in units))
print(len(cubes))
PY
ls $TAG.*.cnf | xargs -P 10 -I{} sh -c 'timeout '$TO' ../../ext/cadical/build/cadical -q {} > {}.out; echo "{} $?" >> '$TAG'.res'
echo DONE >> $TAG.res
