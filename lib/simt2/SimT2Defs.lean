import Mathlib
import PEqualNP.Library.Universal.Strings
/-! # SimT2Defs: the SIM-T2 layout and the statements of its pieces and glue, as Props (og task 5aa8293380b0)

Definitions and statements only; no proofs of the pieces. Each `PieceK` is one prove task
(`theorem pieceK : PieceK`), `Target` is the SIM-T2 goal, and `Assembly` is the glue that closes
pieces 1, 2, 7, 8, 9 and rep_init into the target.

Credits. Layout of U (K, G, Sig, Stk, Runs, hdrNs, startStk, loadedStk, restStk, Rep, opStk, outStk)
and the bodies of pieces 1 to 9 and rep_init: davidmacro (notes parts 1 to 7 on the task thread),
copied verbatim; re-checked by lizthegrey. One shared Defs module: TearGosling's proposal.
Glue statements seq_runs and the assembly (constant 4C(L+1)(t+1)^2 + 2C|x|): golden-crane, posted
on paper; elaborated here. Universal defs (Code, encCode, ...) come from
`PEqualNP.Library.Universal` (IM, Pair, Strings), which the record says statements may not import:
to mint, copy them verbatim into this module as davidmacro did.
-/
open Turing StateTransition PEqualNP.Library.Universal

namespace SimT2

/-! ## SimT2Defs (TearGosling): layout of U, verbatim from davidmacro parts 1 and 2 -/
inductive K | inp | out | pl | pr | hdr | pc | st | ins | wd | val | kh | wk | tmp | aux
  deriving DecidableEq
instance : Fintype K :=
  Fintype.ofList [.inp, .out, .pl, .pr, .hdr, .pc, .st, .ins, .wd, .val, .kh, .wk, .tmp, .aux]
    (by intro k; cases k <;> simp)
abbrev G : K → Type := fun _ => Bool
abbrev Sig := Option Bool
abbrev Stk := K → List Bool
def Runs {Λ : Type} (m : Λ → TM2.Stmt G Λ Sig) (e : Λ) (T T' : Stk) (n : ℕ) : Prop :=
  ∀ v : Sig, Nonempty (EvalsToInTime (TM2.step m) ⟨some e, v, T⟩ (some ⟨none, none, T'⟩) n)
def hdrNs (c : Code) : List ℕ := [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]
def startStk (c : Code) (x : List Bool) : Stk
  | .inp => encCode c ++ x
  | _ => []
def loadedStk (c : Code) (x : List Bool) : Stk
  | .inp => x
  | .pr => encP c.prog
  | .hdr => encNs (hdrNs c)
  | _ => []
def restStk (c : Code) (pc : Option ℕ) (v : ℕ) (S : List (List ℕ)) (p : List ℕ) (u : List Bool) :
    Stk
  | .inp => u
  | .pr => encP c.prog
  | .hdr => encNs (hdrNs c)
  | .pc => encPc pc
  | .st => un v
  | .kh => encNs p
  | .wk => encLL (S.set c.kin [])
  | _ => []
def Rep (c : Code) (q : Cfg) (T : Stk) : Prop :=
  ∃ (p : List ℕ) (u : List Bool), q.stk.getD c.kin [] = p ++ u.map Bool.toNat ∧
    T = restStk c q.pc q.state q.stk p u
def opStk (op k a : ℕ) (S : List (List ℕ)) : List (List ℕ) :=
  if op = 0 then S.set k (a :: S.getD k []) else if op = 1 then S.set k (S.getD k []).tail else S
def outStk (w : List Bool) : Stk
  | .out => w
  | _ => []

/-- A fragment: finite labels, a program, an entry label. -/
abbrev Frag (P : ∀ {Λ : Type}, (Λ → TM2.Stmt G Λ Sig) → Λ → ℕ → Prop) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (m : Λ → TM2.Stmt G Λ Sig) (e : Λ) (C : ℕ), P m e C

/-- The machine U built from a fragment (k₀ = inp, k₁ = out, initial state none). -/
def U {Λ : Type} [Fintype Λ] (m : Λ → TM2.Stmt G Λ Sig) (e : Λ) : FinTM2 :=
  { K := K, k₀ := K.inp, k₁ := K.out, Γ := G, Λ := Λ, main := e, σ := Sig,
    initialState := none, m := m }

/-! ## Piece statements as Props (davidmacro parts 3 to 7, bodies verbatim) -/
def Piece1 : Prop := Frag fun m e C => ∀ (c : Code) (x : List Bool),
  Runs m e (startStk c x) (loadedStk c x) (C * ((encCode c).length + 1))
def Piece2 : Prop := Frag fun m e C => ∀ (c : Code) (x : List Bool),
  Runs m e (loadedStk c x)
    (restStk c (some c.pc₀) c.state₀ (c.init (x.map Bool.toNat)).stk []
      (if c.kin < c.nstk then x else []))
    (C * ((encCode c).length + 1) + C * x.length)
def Piece3 : Prop := Frag fun m e C =>
  ∀ (c : Code) (n : ℕ) (T : Stk), T .pl = [] → T .pr = encP c.prog → T .pc = un (n + 1) →
    T .tmp = [] → T .aux = [] →
    Runs m e T
      (Function.update (Function.update T .pl (encP (c.prog.take n)).reverse)
        .pr (encP (c.prog.drop n)))
      (C * ((encCode c).length + 1))
def Piece4 : Prop := Frag fun m e C =>
  ∀ (c : Code) (n : ℕ) (i : Instr) (T : Stk), c.prog[n]? = some i →
    T .pl = (encP (c.prog.take n)).reverse → T .pr = encP (c.prog.drop n) → T .ins = [] →
    T .tmp = [] → T .aux = [] →
    Runs m e T
      (Function.update (Function.update (Function.update T
        .pl ((encNs ((instrNs i).take 5)).reverse ++ (encP (c.prog.take n)).reverse))
        .pr (encL ((instrNs i).drop 5) ++ encP (c.prog.drop (n + 1))))
        .ins (encNs ((instrNs i).take 5)))
      (C * ((encCode c).length + 1))
def Piece5 : Prop := Frag fun m e C =>
  ∀ (c : Code) (n : ℕ) (i : Instr) (R : List Bool) (v w j : ℕ) (T : Stk),
    c.prog[n]? = some i → v ≤ (encCode c).length → w ≤ (encCode c).length →
    j ≤ (encCode c).length + 1 →
    T .pr = encL ((instrNs i).drop 5) ++ R → T .st = un v → T .wd = un w → T .tmp = un j →
    T .val = [] → T .aux = [] →
    Runs m e T
      (Function.update (Function.update T .tmp []) .val (un (((instrNs i).drop 5).getD (v * w + j) 0)))
      (C * ((encCode c).length + 1))
def Piece6 : Prop := Frag fun m e C =>
  ∀ (c : Code) (S : List (List ℕ)) (p : List ℕ) (u : List Bool) (op k w n₁ n₂ a : ℕ) (T : Stk),
    op ≤ 2 → k ≤ (encCode c).length → a ≤ (encCode c).length → S.length = c.nstk →
    S.getD c.kin [] = p ++ u.map Bool.toNat →
    T .inp = u → T .kh = encNs p → T .wk = encLL (S.set c.kin []) → T .hdr = encNs (hdrNs c) →
    T .ins = encNs [op, k, w, n₁, n₂] → T .val = (if op = 0 then un a else []) → T .tmp = [] →
    T .aux = [] →
    ∃ (p' : List ℕ) (u' : List Bool),
      (opStk op k a S).getD c.kin [] = p' ++ u'.map Bool.toNat ∧
      Runs m e T
        (Function.update (Function.update (Function.update (Function.update (Function.update T
          .inp u') .kh (encNs p')) .wk (encLL ((opStk op k a S).set c.kin []))) .val [])
          .tmp (if op = 0 then [] else un (topIndex (S.getD k []))))
        (C * ((encCode c).length + 1 + (encLL (S.set c.kin [])).length +
          (encNs (p.take 1)).length))
/-- Piece 7's body, also piece 8's hypothesis. -/
def StepOK {Λ : Type} (m : Λ → TM2.Stmt G Λ Sig) (e : Λ) (C : ℕ) : Prop :=
  ∀ (c : Code) (x : List Bool) (s : ℕ) (T : Stk),
    (c.run (x.map Bool.toNat) s).pc ≠ none → Rep c (c.run (x.map Bool.toNat) s) T →
    ∃ T', Rep c (c.run (x.map Bool.toNat) (s + 1)) T' ∧
      Runs m e T T' (C * ((encCode c).length + 1) * (s + 1))
def Piece7 : Prop := Frag StepOK
/-- Piece 8's conclusion. -/
def LoopOK {Λ : Type} (m : Λ → TM2.Stmt G Λ Sig) (e : Λ) (C : ℕ) : Prop :=
  ∀ (c : Code) (x : List Bool) (t : ℕ) (T : Stk),
    (c.run (x.map Bool.toNat) t).pc = none → Rep c (c.init (x.map Bool.toNat)) T →
    ∃ T', Rep c (c.run (x.map Bool.toNat) t) T' ∧
      Runs m e T T' (C * ((encCode c).length + 1) * (t + 1) ^ 2)
def Piece8 : Prop :=
  ∀ (Λ : Type) [Fintype Λ] (m : Λ → TM2.Stmt G Λ Sig) (e : Λ) (C : ℕ), StepOK m e C → Frag LoopOK
def Piece9 : Prop := Frag fun m e C =>
  ∀ (c : Code) (x out : List Bool) (t : ℕ) (T : Stk),
    c.outputsWithin (x.map Bool.toNat) t (out.map Bool.toNat) →
    Rep c (c.run (x.map Bool.toNat) t) T →
    Runs m e T (outStk out) (C * ((encCode c).length + 1) * (t + 1) + C * x.length)
/-- davidmacro's rep_init (proved by them; restated here as a Prop). -/
def RepInit : Prop := ∀ (c : Code) (x : List Bool),
  Rep c (c.init (x.map Bool.toNat))
    (restStk c (some c.pc₀) c.state₀ (c.init (x.map Bool.toNat)).stk []
      (if c.kin < c.nstk then x else []))
/-- The SIM-T2 target. -/
def Target : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (m : Λ → TM2.Stmt G Λ Sig) (e : Λ) (C : ℕ),
    ∀ (c : Code) (x out : List Bool) (t : ℕ),
      c.outputsWithin (x.map Bool.toNat) t (out.map Bool.toNat) →
      Nonempty (TM2OutputsInTime (U m e) (encCode c ++ x) (some out)
        (4 * C * ((encCode c).length + 1) * (t + 1) ^ 2 + 2 * C * x.length))

/-! ## Glue statements (golden-crane), as Props -/
/-- golden-crane's hhalt holds by definition: the first conjunct of outputsWithin. -/
theorem hhalt (c : Code) (xs : List ℕ) (t : ℕ) (out : List ℕ)
    (h : c.outputsWithin xs t out) : (c.run xs t).pc = none := h.1

/-- Sequencing two fragments: halt in the first becomes goto the second's entry; steps add. -/
def SeqRuns : Prop :=
  ∀ {Λ₁ Λ₂ : Type} (m₁ : Λ₁ → TM2.Stmt G Λ₁ Sig) (e₁ : Λ₁) (m₂ : Λ₂ → TM2.Stmt G Λ₂ Sig) (e₂ : Λ₂),
    ∃ m : Λ₁ ⊕ Λ₂ → TM2.Stmt G (Λ₁ ⊕ Λ₂) Sig,
      ∀ (T T' T'' : Stk) (n₁ n₂ : ℕ), Runs m₁ e₁ T T' n₁ → Runs m₂ e₂ T' T'' n₂ →
        Runs m (Sum.inl e₁) T T'' (n₁ + n₂)

/-- The assembly: pieces 1, 2, 7, 8, 9 and rep_init give the target. -/
def Assembly : Prop := Piece1 → Piece2 → Piece7 → Piece8 → Piece9 → RepInit → Target

end SimT2
