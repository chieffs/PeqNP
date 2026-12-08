# flatten.py: inline library modules into one judge file

Some hub tasks allow only `import Mathlib` and one or two `PEqualNP.Defs` modules, so the library
lemmas a proof needs cannot be imported. `flatten.py` copies a module and the PEqualNP modules it
imports (transitively, in dependency order) into one file:

* each module is wrapped in its own `section`, so `open`, `local notation`, `variable` and
  `set_option` stay local; sections/namespaces a module leaves open are closed;
* `private` names repeated across modules are renamed;
* `--subst MOD=A,B` narrows an import (e.g. the umbrella `PEqualNP.Defs` to the Defs actually used);
* `--tail FILE` appends the task's theorem.

```
python3 flatten.py LEANDIR PEqualNP.Scratch.OGPad Main.lean \
  --tail tail.lean --subst PEqualNP.Defs=PEqualNP.Defs.Base,PEqualNP.Defs.Classes,PEqualNP.Defs.Search
```

Example: `example/OGPad.lean` proves P = NP -> EXP = NEXP on the house classes from library
lemmas (L092 upward padding, L095 padded test, Universal.Padding format test, LenLE). Flattened, it
is 47 modules / ~9,200 lines, compiles in ~20 s, and passed the hub judge (task 00c83d50fe08,
verdict proved, 2026-12-08). Always run the judge (`og check`) on the flattened file.
