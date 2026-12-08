import Mathlib
import PEqualNP.Defs.Base

namespace OG.StkChk941

open Turing

/-- Stack alphabets: stack `false` is the input (ops), stack `true` is the work stack, which
also carries the one-symbol answer at the end. -/
@[reducible] def Γ : Bool → Type
  | false => Bool ⊕ Bool
  | true => Bool

/-- State: ok flag, last input symbol read, last work symbol popped. -/
abbrev σ : Type := Bool × Option (Bool ⊕ Bool) × Option Bool

def isPush : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _) => true
  | _ => false

def val : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b
  | none => false

/-- Label `false`: read one op and simulate it (only while ok); at end of input go to `true`. -/
def mA : TM2.Stmt Γ Bool σ :=
  TM2.Stmt.pop false (fun v o => (v.1, o, none)) <|
  TM2.Stmt.branch (fun v => v.2.1.isNone)
    (TM2.Stmt.goto fun _ => true)
    (TM2.Stmt.branch (fun v => v.1 && isPush v.2.1)
      (TM2.Stmt.push true (fun v => (val v.2.1 : Bool)) (TM2.Stmt.goto fun _ => false))
      (TM2.Stmt.branch (fun v => v.1)
        (TM2.Stmt.pop true (fun v o => (decide (o = some (val v.2.1)), none, none))
          (TM2.Stmt.goto fun _ => false))
        (TM2.Stmt.goto fun _ => false)))

/-- Label `true`: drain the work stack, then write the ok flag and halt. -/
def mC : TM2.Stmt Γ Bool σ :=
  TM2.Stmt.pop true (fun v o => (v.1, none, o)) <|
  TM2.Stmt.branch (fun v => v.2.2.isNone)
    (TM2.Stmt.push true (fun v => (v.1 : Bool))
      (TM2.Stmt.load (fun _ => (true, none, none)) TM2.Stmt.halt))
    (TM2.Stmt.goto fun _ => true)

def m : Bool → TM2.Stmt Γ Bool σ
  | false => mA
  | true => mC

@[reducible] def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := Γ
  Λ := Bool
  main := false
  σ := σ
  initialState := (true, none, none)
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := m

def st (a : List (Bool ⊕ Bool)) (w : List Bool) : ∀ k, List (Γ k)
  | false => a
  | true => w

theorem upd_f (a a' : List (Bool ⊕ Bool)) (w : List Bool) :
    Function.update (st a w) false a' = st a' w := by
  funext k; cases k <;> rfl

theorem upd_t (a : List (Bool ⊕ Bool)) (w w' : List Bool) :
    Function.update (st a w) true w' = st a w' := by
  funext k; cases k <;> rfl

/-- Abstract model of the run. -/
def run : Bool → List Bool → List (Bool ⊕ Bool) → Bool × List Bool
  | ok, s, [] => (ok, s)
  | true, s, Sum.inl b :: ops => run true (b :: s) ops
  | true, s, Sum.inr b :: ops => run (decide (s.head? = some b)) s.tail ops
  | false, s, _ :: ops => run false s ops

theorem run_len : ∀ (ops : List (Bool ⊕ Bool)) (ok : Bool) (s : List Bool),
    (run ok s ops).2.length ≤ s.length + ops.length
  | [], ok, s => by simp [run]
  | Sum.inl b :: ops, true, s => by
    have := run_len ops true (b :: s); simp [run] at *; omega
  | Sum.inr b :: ops, true, s => by
    have := run_len ops (decide (s.head? = some b)) s.tail; simp [run] at *; omega
  | o :: ops, false, s => by
    have := run_len ops false s
    cases o <;> simp [run] at * <;> omega

theorem run_false : ∀ (ops : List (Bool ⊕ Bool)) (s : List Bool), (run false s ops).1 = false
  | [], s => rfl
  | o :: ops, s => by cases o <;> simp [run, run_false ops s]

abbrev F (s : List Bool) (o : Bool ⊕ Bool) : Option (List Bool) :=
  Sum.elim (fun a ↦ some (a :: s)) (fun a ↦ if s.head? = some a then some s.tail else none) o

theorem run_true : ∀ (ops : List (Bool ⊕ Bool)) (s : List Bool),
    (run true s ops).1 = (ops.foldlM F s).isSome
  | [], s => rfl
  | Sum.inl b :: ops, s => by simp [run, run_true ops]
  | Sum.inr b :: ops, s => by
    by_cases h : s.head? = some b
    · simp [run, h, run_true ops]
    · simp [run, h, run_false]

abbrev Cfg : Type := TM2.Cfg Γ Bool σ

theorem loopA : ∀ (ops : List (Bool ⊕ Bool)) (ok : Bool) (s : List Bool) (x : Option (Bool ⊕ Bool))
    (y : Option Bool),
    (flip bind (TM2.step m))^[ops.length + 1] (some (⟨some false, (ok, x, y), st ops s⟩ : Cfg)) =
      some ⟨some true, ((run ok s ops).1, none, none), st [] (run ok s ops).2⟩
  | [], ok, s, x, y => by
    simp [flip, TM2.step, m, mA, TM2.stepAux, st, upd_f, run]
  | Sum.inl b :: ops, true, s, x, y => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (TM2.step m) (some (⟨some false, (true, x, y), st (Sum.inl b :: ops) s⟩ : Cfg))
        = some ⟨some false, (true, some (Sum.inl b), none), st ops (b :: s)⟩ := by
      simp [flip, TM2.step, m, mA, TM2.stepAux, st, upd_f, upd_t, isPush, val]
    rw [h1, loopA ops true (b :: s)]; rfl
  | Sum.inr b :: ops, true, s, x, y => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (TM2.step m) (some (⟨some false, (true, x, y), st (Sum.inr b :: ops) s⟩ : Cfg))
        = some ⟨some false, (decide (s.head? = some b), none, none), st ops s.tail⟩ := by
      simp [flip, TM2.step, m, mA, TM2.stepAux, st, upd_f, upd_t, isPush, val]
    rw [h1, loopA ops]; rfl
  | o :: ops, false, s, x, y => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (TM2.step m) (some (⟨some false, (false, x, y), st (o :: ops) s⟩ : Cfg))
        = some ⟨some false, (false, some o, none), st ops s⟩ := by
      cases o <;> simp [flip, TM2.step, m, mA, TM2.stepAux, st, upd_f, upd_t, isPush, val]
    rw [h1, loopA ops]; cases o <;> rfl

theorem loopC : ∀ (w : List Bool) (ok : Bool) (y : Option Bool),
    (flip bind (TM2.step m))^[w.length + 1] (some (⟨some true, (ok, none, y), st [] w⟩ : Cfg)) =
      some ⟨none, (true, none, none), st [] [ok]⟩
  | [], ok, y => by
    simp [flip, TM2.step, m, mC, TM2.stepAux, st, upd_t]
  | b :: w, ok, y => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (TM2.step m) (some (⟨some true, (ok, none, y), st [] (b :: w)⟩ : Cfg))
        = some ⟨some true, (ok, none, some b), st [] w⟩ := by
      simp [flip, TM2.step, m, mC, TM2.stepAux, st, upd_t]
    rw [h1, loopC w]

theorem init_eq (l : List (Bool ⊕ Bool)) :
    (initList tm l : Cfg) = ⟨some false, (true, none, none), st l []⟩ := by
  simp only [initList]
  congr 1
  funext k; cases k <;> rfl

theorem halt_eq (b : Bool) :
    (haltList tm [b] : Cfg) = ⟨none, (true, none, none), st [] [b]⟩ := by
  simp only [haltList]
  congr 1
  funext k; cases k <;> rfl

theorem key (a : List (Bool ⊕ Bool)) :
    (flip bind (TM2.step m))^[(run true [] a).2.length + 1 + (a.length + 1)]
      (some (initList tm a)) = some (haltList tm [(run true [] a).1]) := by
  rw [init_eq, halt_eq, Function.iterate_add_apply, loopA, loopC]; rfl

end OG.StkChk941

open OG.StkChk941 Turing in
theorem OG.S941a7fe6510713849cb1fd510ed5cf6a : ∃ K : ℕ, PEqualNP.Library.DecidableInTime (fun l : List (Bool ⊕ Bool) ↦ l) {ops : List (Bool ⊕ Bool) | ops.foldlM (fun (s : List Bool) (o : Bool ⊕ Bool) ↦ Sum.elim (fun a ↦ some (a :: s)) (fun a ↦ if s.head? = some a then some s.tail else none) o) [] ≠ none} (fun n ↦ K * n + K) := by
  refine ⟨3, fun ops => (run true [] ops).1, ?_, ?_⟩
  · intro a
    show a.foldlM F [] ≠ none ↔ (run true [] a).1 = true
    rw [run_true]; cases a.foldlM F [] <;> simp
  · refine ⟨{
      tm := tm
      inputAlphabet := Equiv.refl _
      outputAlphabet := Equiv.refl _
      time := fun n => 3 * n + 3
      outputsFun := fun a =>
        { steps := (run true [] a).2.length + 1 + (a.length + 1)
          evals_in_steps := ?_
          steps_le_m := ?_ } }, fun _ => le_rfl⟩
    · have hin : List.map (Equiv.refl (tm.Γ tm.k₀)).invFun a = a := List.map_id a
      rw [hin]
      exact key a
    · have := run_len a true []
      simp at this ⊢; omega
