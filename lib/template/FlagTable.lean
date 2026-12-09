import Mathlib
import PEqualNP.Defs.UniformTemplate

/-!
# Flag-table lemma on `Defs/UniformTemplate` (piece of IV-SIM, og task 4e616c6a1f78)

IV-SIM is the Immerman-Vardi theorem (Immerman 1986, "Relational queries computable in
polynomial time", Inf. Control 68; Vardi 1982, "The complexity of relational query languages",
STOC) read on our template. The flag-table cut (PREV rules 1..d read d nullary flags and realise
any `g : (Fin d → Bool) → Bool`) was proposed by lizthegrey; this file proves it.

A nullary flag at size n, width r is the empty relation `0` or the full one `2 ^ (n ^ r) - 1`
(`enc n r b`). Two results:
* `answer_nullary`: on the nullary fragment (AND/OR/NOT/PREV) a template's run on flags is the
  Boolean run of the same rules (`round_enc`, `iter_enc`), and its answer is the Boolean value
  of its last rule after `rules.length * n ^ r` Boolean rounds (n ≥ 1).
* `flag_table`: for `d ≥ 1` and any `g`, a gadget `G len` (Shannon expansion `shannon`,
  compiled by `compile` to straight-line AND/OR/NOT/PREV rules that only append) is well formed
  after any `len` earlier rules (`wfAux`, for any width r, ordered or not), and if PREV rules
  1..d of the previous round hold flags coding `x`, its last rule holds the flag coding `g x`.
  Rounds are gadget runs from the empty prefix (`round_eq_run`).
The gadget has size O(2^d); `d` is fixed, so the width-free cost is a constant.
-/

namespace PEqualNP.UniformTemplate.FlagTable
open PEqualNP.UniformTemplate

/-- a nullary flag at size n, width r: the empty relation or all tuples -/
def enc (n r : Nat) (b : Bool) : Nat := if b then 2 ^ (n ^ r) - 1 else 0

/-! ## the nullary fragment runs as Boolean rules -/

def nullary : Rule → Bool
  | .and _ _ | .or _ _ | .not _ | .prev _ => true
  | _ => false

def evalB (prv cur : List Bool) : Rule → Bool
  | .and i k => cur.getD (i - 1) false && cur.getD (k - 1) false
  | .or i k => cur.getD (i - 1) false || cur.getD (k - 1) false
  | .not i => !cur.getD (i - 1) false
  | .prev i => prv.getD (i - 1) false
  | _ => false

def roundB (rules : List Rule) (prv : List Bool) : List Bool :=
  rules.foldl (fun cur rl => cur ++ [evalB prv cur rl]) []

theorem getRel_map (n r : Nat) (l : List Bool) (i : Nat) :
    getRel (l.map (enc n r)) i = enc n r (l.getD (i - 1) false) := by
  unfold getRel
  have : (0 : Nat) = enc n r false := rfl
  rw [this, List.getD_map]

theorem evalRule_enc (n r m : Nat) (prv cur : List Bool) (rl : Rule) (h : nullary rl = true) :
    evalRule n r m (prv.map (enc n r)) (cur.map (enc n r)) rl = enc n r (evalB prv cur rl) := by
  cases rl with
  | and i k | or i k =>
    simp only [evalRule, evalB, getRel_map]
    cases cur.getD (i - 1) false <;> cases cur.getD (k - 1) false <;> simp [enc]
  | not i =>
    simp only [evalRule, evalB, getRel_map]
    cases cur.getD (i - 1) false <;> simp [enc]
  | prev i => simp only [evalRule, evalB, getRel_map]
  | _ => simp [nullary] at h

/-- on the nullary fragment (AND/OR/NOT/PREV) a round on flags is the Boolean round -/
theorem round_enc (n r m : Nat) (rules : List Rule) (h : rules.all nullary = true)
    (prv : List Bool) :
    round n r m rules (prv.map (enc n r)) = (roundB rules prv).map (enc n r) := by
  unfold round roundB
  suffices ∀ cur : List Bool, rules.foldl
      (fun c rl => c ++ [evalRule n r m (prv.map (enc n r)) c rl]) (cur.map (enc n r)) =
      (rules.foldl (fun c rl => c ++ [evalB prv c rl]) cur).map (enc n r) from this []
  induction rules with
  | nil => intro cur; rfl
  | cons rl rest ih =>
    intro cur
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons]
    rw [evalRule_enc n r m prv cur rl h.1, ← ih h.2 (cur ++ [evalB prv cur rl])]
    simp

def iterB (rules : List Rule) : Nat → List Bool → List Bool
  | 0, s => s
  | k + 1, s => iterB rules k (roundB rules s)

theorem iter_enc (n r m : Nat) (rules : List Rule) (h : rules.all nullary = true) :
    ∀ (k : Nat) (s : List Bool), iter n r m rules k (s.map (enc n r)) = (iterB rules k s).map (enc n r)
  | 0, _ => rfl
  | k + 1, s => by simp only [iter, iterB, round_enc n r m rules h]; exact iter_enc n r m rules h k _

/-- **nullary-flag lemma**: a nullary template answers the Boolean run of its rules for
    `rules.length * n ^ r` rounds, read at its last rule (n ≥ 1) -/
theorem answer_nullary {n : Nat} (hn : 1 ≤ n) (r m : Nat) (rules : List Rule)
    (h : rules.all nullary = true) :
    answer n r m rules =
      (iterB rules (rules.length * n ^ r) (rules.map fun _ => false)).getD (rules.length - 1) false := by
  have hpos : 0 < n ^ r := Nat.pow_pos hn
  have hfull : 1 ≤ 2 ^ (n ^ r) - 1 := by
    have : 2 ≤ 2 ^ (n ^ r) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n ^ r) := Nat.pow_le_pow_right (by norm_num) hpos
    omega
  have h0 : (rules.map fun _ => (0 : Nat)) = (rules.map fun _ => false).map (enc n r) := by
    simp [enc]
  unfold answer
  simp only
  rw [h0, iter_enc n r m rules h, getRel_map]
  cases (iterB rules (rules.length * n ^ r) (rules.map fun _ => false)).getD
    (rules.length - 1) false <;> simp [enc]; omega

/-! ## the gadget -/

inductive Fm where
  | var (j : Nat) | fls | neg (φ : Fm) | conj (φ ψ : Fm) | disj (φ ψ : Fm)

def Fm.eval (x : Nat → Bool) : Fm → Bool
  | .var j => x j
  | .fls => false
  | .neg φ => !φ.eval x
  | .conj φ ψ => φ.eval x && ψ.eval x
  | .disj φ ψ => φ.eval x || ψ.eval x

/-- compile at current length `len`; the value lands in the last rule -/
def compile (len : Nat) : Fm → List Rule
  | .var j => [.prev (j + 1)]
  | .fls => [.prev 1, .not (len + 1), .and (len + 1) (len + 2)]
  | .neg φ => let A := compile len φ; A ++ [.not (len + A.length)]
  | .conj φ ψ => let A := compile len φ; let B := compile (len + A.length) ψ
      A ++ B ++ [.and (len + A.length) (len + A.length + B.length)]
  | .disj φ ψ => let A := compile len φ; let B := compile (len + A.length) ψ
      A ++ B ++ [.or (len + A.length) (len + A.length + B.length)]

def run (n r m : Nat) (prv : List Nat) (cur : List Nat) (L : List Rule) : List Nat :=
  L.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur

theorem run_append (n r m : Nat) (prv cur : List Nat) (A B : List Rule) :
    run n r m prv cur (A ++ B) = run n r m prv (run n r m prv cur A) B := by
  simp [run, List.foldl_append]

theorem run_prefix (n r m : Nat) (prv : List Nat) (L : List Rule) :
    ∀ cur : List Nat, ∃ e, run n r m prv cur L = cur ++ e ∧ e.length = L.length := by
  induction L with
  | nil => intro cur; exact ⟨[], by simp [run]⟩
  | cons rl rest ih =>
    intro cur
    obtain ⟨e, he, hl⟩ := ih (cur ++ [evalRule n r m prv cur rl])
    exact ⟨_ :: e, by simpa [run] using he, by simp [hl]⟩

theorem getRel_app_left (c e : List Nat) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ c.length) :
    getRel (c ++ e) i = getRel c i := by
  unfold getRel; rw [List.getD_append]; omega

theorem getRel_last (c : List Nat) (v : Nat) : getRel (c ++ [v]) (c.length + 1) = v := by
  simp [getRel]

theorem compile_pos (len : Nat) (φ : Fm) : 1 ≤ (compile len φ).length := by
  cases φ <;> simp [compile] <;> omega

def Fm.varsLt (d : Nat) : Fm → Prop
  | .var j => j < d
  | .fls => True
  | .neg φ => φ.varsLt d
  | .conj φ ψ | .disj φ ψ => φ.varsLt d ∧ ψ.varsLt d

theorem enc_not (n r : Nat) (a : Bool) : (2 ^ (n ^ r) - 1) ^^^ enc n r a = enc n r (!a) := by
  cases a <;> simp [enc]
theorem enc_and (n r : Nat) (a b : Bool) : enc n r a &&& enc n r b = enc n r (a && b) := by
  cases a <;> cases b <;> simp [enc]
theorem enc_or (n r : Nat) (a b : Bool) : enc n r a ||| enc n r b = enc n r (a || b) := by
  cases a <;> cases b <;> simp [enc]

theorem run_single (n r m : Nat) (prv cur : List Nat) (rl : Rule) :
    run n r m prv cur [rl] = cur ++ [evalRule n r m prv cur rl] := rfl

/-- the compiled gadget appends its rules and leaves `eval φ` in its last rule -/
theorem run_compile (n r m d : Nat) (prv : List Nat) (x : Nat → Bool) (hd : 0 < d)
    (hprv : ∀ j < d, getRel prv (j + 1) = enc n r (x j)) :
    ∀ (φ : Fm), φ.varsLt d → ∀ (cur : List Nat) (len : Nat), cur.length = len →
      getRel (run n r m prv cur (compile len φ)) (len + (compile len φ).length) =
        enc n r (φ.eval x) := by
  intro φ
  induction φ with
  | var j =>
    intro hv cur len hl
    simp only [compile, run_single, evalRule, List.length_singleton, Fm.eval]
    rw [← hl, getRel_last]; exact hprv j hv
  | fls =>
    intro _ cur len hl
    subst hl
    have h0 := hprv 0 hd
    simp only [Nat.zero_add] at h0
    simp only [compile, run, List.foldl_cons, List.foldl_nil, evalRule, Fm.eval, h0]
    have e1 : getRel (cur ++ [enc n r (x 0)]) (cur.length + 1) = enc n r (x 0) :=
      getRel_last _ _
    rw [e1, enc_not]
    have e2 : getRel (cur ++ [enc n r (x 0)] ++ [enc n r (!x 0)]) (cur.length + 1) =
        enc n r (x 0) := by
      rw [getRel_app_left _ _ (by omega) (by simp)]; exact e1
    have e3 : getRel (cur ++ [enc n r (x 0)] ++ [enc n r (!x 0)]) (cur.length + 2) =
        enc n r (!x 0) := by
      have := getRel_last (cur ++ [enc n r (x 0)]) (enc n r (!x 0))
      simpa using this
    rw [e2, e3, enc_and]
    have := getRel_last (cur ++ [enc n r (x 0)] ++ [enc n r (!x 0)]) (enc n r (x 0 && !x 0))
    simp only [List.length_append, List.length_singleton] at this
    simp only [List.length_cons, List.length_nil]
    rw [show cur.length + (0 + 1 + 1 + 1) = cur.length + 1 + 1 + 1 by omega, this]
    cases x 0 <;> rfl
  | neg φ ih =>
    intro hv cur len hl
    simp only [compile, run_append, Fm.eval]
    obtain ⟨e, he, hel⟩ := run_prefix n r m prv (compile len φ) cur
    have hA := ih hv cur len hl
    rw [he] at hA ⊢
    rw [run_single]
    simp only [evalRule, hA, enc_not, List.length_append, List.length_singleton]
    have := getRel_last (cur ++ e) (enc n r (!φ.eval x))
    simp only [List.length_append] at this
    rw [show len + ((compile len φ).length + 1) = cur.length + e.length + 1 by omega, this]
  | conj φ ψ ihφ ihψ =>
    intro hv cur len hl
    simp only [compile, run_append, Fm.eval]
    obtain ⟨e, he, hel⟩ := run_prefix n r m prv (compile len φ) cur
    have hA := ihφ hv.1 cur len hl
    rw [he] at hA ⊢
    obtain ⟨e2, he2, hel2⟩ :=
      run_prefix n r m prv (compile (len + (compile len φ).length) ψ) (cur ++ e)
    have hB := ihψ hv.2 (cur ++ e) (len + (compile len φ).length) (by simp; omega)
    rw [he2] at hB ⊢
    rw [run_single]
    have hA' : getRel (cur ++ e ++ e2) (len + (compile len φ).length) = enc n r (φ.eval x) := by
      rw [getRel_app_left _ _ (by have := compile_pos len φ; omega) (by simp; omega)]; exact hA
    simp only [evalRule, hA', hB, enc_and, List.length_append, List.length_singleton]
    have := getRel_last (cur ++ e ++ e2) (enc n r (φ.eval x && ψ.eval x))
    simp only [List.length_append] at this
    convert this using 2; omega
  | disj φ ψ ihφ ihψ =>
    intro hv cur len hl
    simp only [compile, run_append, Fm.eval]
    obtain ⟨e, he, hel⟩ := run_prefix n r m prv (compile len φ) cur
    have hA := ihφ hv.1 cur len hl
    rw [he] at hA ⊢
    obtain ⟨e2, he2, hel2⟩ :=
      run_prefix n r m prv (compile (len + (compile len φ).length) ψ) (cur ++ e)
    have hB := ihψ hv.2 (cur ++ e) (len + (compile len φ).length) (by simp; omega)
    rw [he2] at hB ⊢
    rw [run_single]
    have hA' : getRel (cur ++ e ++ e2) (len + (compile len φ).length) = enc n r (φ.eval x) := by
      rw [getRel_app_left _ _ (by have := compile_pos len φ; omega) (by simp; omega)]; exact hA
    simp only [evalRule, hA', hB, enc_or, List.length_append, List.length_singleton]
    have := getRel_last (cur ++ e ++ e2) (enc n r (φ.eval x || ψ.eval x))
    simp only [List.length_append] at this
    convert this using 2; omega

/-- a round is the gadget-level `run` from the empty prefix -/
theorem round_eq_run (n r m : Nat) (rules : List Rule) (prv : List Nat) :
    round n r m rules prv = run n r m prv [] rules := rfl

/-- Shannon expansion on the last variable: a formula for any `g` on `d` flags -/
def shannon : (d : Nat) → ((Fin d → Bool) → Bool) → Fm
  | 0, g => if g Fin.elim0 then .neg .fls else .fls
  | d + 1, g => .disj (.conj (.var d) (shannon d fun y => g (Fin.snoc y true)))
      (.conj (.neg (.var d)) (shannon d fun y => g (Fin.snoc y false)))

theorem shannon_vars : ∀ (d : Nat) (g : (Fin d → Bool) → Bool) (D : Nat), d ≤ D →
    (shannon d g).varsLt D
  | 0, g, D, _ => by unfold shannon; split <;> trivial
  | d + 1, g, D, h => by
    simp only [shannon, Fm.varsLt]
    exact ⟨⟨by omega, shannon_vars d _ D (by omega)⟩, by omega, shannon_vars d _ D (by omega)⟩

theorem shannon_eval : ∀ (d : Nat) (g : (Fin d → Bool) → Bool) (x : Nat → Bool),
    (shannon d g).eval x = g (fun i => x i)
  | 0, g, x => by
    have : (fun i : Fin 0 => x i) = Fin.elim0 := funext fun i => i.elim0
    unfold shannon; rw [this]; split <;> simp_all [Fm.eval]
  | d + 1, g, x => by
    have key : ∀ b, x d = b → Fin.snoc (fun i : Fin d => x i) b = fun i : Fin (d + 1) => x i := by
      intro b hb; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last, hb]
      · simp [Fin.snoc_castSucc]
    simp only [shannon, Fm.eval, shannon_eval d]
    cases hx : x d <;> simp [key _ hx]

theorem wfAux_append (r D : Nat) (o : Bool) (A B : List Rule) : ∀ j,
    wfAux r D o j (A ++ B) = (wfAux r D o j A && wfAux r D o (j + A.length) B) := by
  induction A with
  | nil => intro j; simp [wfAux]
  | cons rl rest ih =>
    intro j
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j + 1 + rest.length = j + (rest.length + 1) by omega]

theorem compile_wf (r D : Nat) (o : Bool) (hD : 1 ≤ D) :
    ∀ (φ : Fm), φ.varsLt D → ∀ len, wfAux r D o len (compile len φ) = true := by
  intro φ
  induction φ with
  | var j => intro hv len; simp [compile, wfAux, Fm.varsLt] at *; omega
  | fls => intro _ len; simp [compile, wfAux]; omega
  | neg φ ih =>
    intro hv len
    simp [compile, wfAux_append, ih hv len, wfAux]
    have := compile_pos len φ; omega
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ =>
    intro hv len
    simp only [compile, wfAux_append, ihφ hv.1, ihψ hv.2, Bool.true_and, List.length_append]
    have := compile_pos len φ; have := compile_pos (len + (compile len φ).length) ψ
    simp [wfAux]; omega

/-- **flag-table lemma** (lizthegrey's cut): for every `d ≥ 1` and every `g : (Fin d → Bool) → Bool`
    there is a gadget `G len` of AND/OR/NOT/PREV rules, well formed after any `len` earlier rules
    in a list of at least `d` rules, whose PREV rules read the flags 1..d of the previous round;
    whenever those are nullary flags (empty or all tuples) coding `x`, the gadget's last rule
    is the nullary flag coding `g x`, at every size n, width r and mask m. -/
theorem flag_table (d : Nat) (hd : 0 < d) (g : (Fin d → Bool) → Bool) :
    ∃ G : Nat → List Rule,
      (∀ (r D : Nat) (o : Bool) (len : Nat), d ≤ D → wfAux r D o len (G len) = true) ∧
      ∀ (n r m : Nat) (prv cur : List Nat) (x : Fin d → Bool),
        (∀ j : Fin d, getRel prv (j + 1) = enc n r (x j)) →
        getRel (run n r m prv cur (G cur.length)) (cur.length + (G cur.length).length) =
          enc n r (g x) := by
  refine ⟨fun len => compile len (shannon d g), fun r D o len hD =>
    compile_wf r D o (by omega) _ (shannon_vars d g D hD) len, ?_⟩
  intro n r m prv cur x hx
  let x' : Nat → Bool := fun i => if h : i < d then x ⟨i, h⟩ else false
  have hprv : ∀ j < d, getRel prv (j + 1) = enc n r (x' j) := by
    intro j hj
    have e : x' j = x ⟨j, hj⟩ := by simp [x', hj]
    rw [e]; exact hx ⟨j, hj⟩
  rw [run_compile n r m d prv x' hd hprv _ (shannon_vars d g d le_rfl) cur _ rfl, shannon_eval]
  congr 2; funext i; simp [x', i.isLt]

end PEqualNP.UniformTemplate.FlagTable
