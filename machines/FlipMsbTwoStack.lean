import Mathlib

/-! Two-stack FinTM2 (k₀ = k₁ = stack `false`): pass 1 reverses the input onto stack `true`,
pass 2 pops pairs back with a one-bit lookahead flag (flips the data bit just before each
`[false,false]` terminator). Time 2n+2. Pattern reusable for any pair-local reversed-scan rewrite.
Task 4b16b26a788a (SST-TM2-FLIP-MSB). -/

namespace FlipMsbTM

open Turing

/-- Stack contents: `false` is the input/output stack, `true` the temporary one. -/
def stk (O T : List Bool) : ∀ _ : Bool, List Bool := fun k => Bool.rec O T k

abbrev St := Bool × Option Bool

def prog : Fin 3 → TM2.Stmt (fun _ : Bool => Bool) (Fin 3) St
  | 0 => .pop false (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push true (fun s => s.2.getD false) (.goto fun _ => 0))
        (.goto fun _ => 1))
  | 1 => .pop true (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push false (fun s => xor s.1 (s.2.getD false)) (.goto fun _ => 2))
        (.load (fun _ => (false, none)) .halt))
  | 2 => .pop true (fun s o => (s.1, o))
      (.push false (fun s => s.2.getD false)
        (.load (fun s => (!(s.2.getD false), s.2)) (.goto fun _ => 1)))

def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Fin 3
  main := 0
  σ := St
  initialState := (false, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog

def F : TM2ComputableAux Bool Bool where
  tm := tm
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

abbrev C := TM2.Cfg (fun _ : Bool => Bool) (Fin 3) St

theorem upd0 (O T : List Bool) (x : List Bool) :
    Function.update (stk O T) false x = stk x T := by
  funext k; cases k <;> simp [stk, Function.update]

theorem upd1 (O T : List Bool) (x : List Bool) :
    Function.update (stk O T) true x = stk O x := by
  funext k; cases k <;> simp [stk, Function.update]

theorem pass1 : ∀ (L T : List Bool) (s : St),
    (flip bind (TM2.step prog))^[L.length + 1] (some (⟨some 0, s, stk L T⟩ : C)) =
      some ⟨some 1, (s.1, none), stk [] (L.reverse ++ T)⟩
  | [], T, s => by
      simp [flip, TM2.step, TM2.stepAux, prog, stk, upd0, upd1]
  | a :: L, T, s => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : flip bind (TM2.step prog) (some (⟨some 0, s, stk (a :: L) T⟩ : C)) =
          some ⟨some 0, (s.1, some a), stk L (a :: T)⟩ := by
        simp [flip, TM2.step, TM2.stepAux, prog, stk, upd0, upd1]
      rw [h, pass1 L (a :: T)]
      simp

def rev2 : Bool → List (Bool × Bool) → List Bool → List Bool
  | _, [], O => O
  | f, (a, c) :: P, O => rev2 (!c) P (c :: xor f a :: O)

def flat (P : List (Bool × Bool)) : List Bool := P.flatMap fun p => [p.1, p.2]

theorem pass2 : ∀ (P : List (Bool × Bool)) (f : Bool) (o : Option Bool) (O : List Bool),
    (flip bind (TM2.step prog))^[2 * P.length + 1] (some (⟨some 1, (f, o), stk O (flat P)⟩ : C)) =
      some ⟨none, (false, none), stk (rev2 f P O) []⟩
  | [], f, o, O => by
      simp [flip, TM2.step, TM2.stepAux, prog, stk, flat, rev2]
  | (a, c) :: P, f, o, O => by
      rw [show 2 * ((a, c) :: P).length + 1 = (2 * P.length + 1) + 1 + 1 by simp; ring,
        Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 : flip bind (TM2.step prog) (some (⟨some 1, (f, o), stk O (flat ((a, c) :: P))⟩ : C)) =
          some ⟨some 2, (f, some a), stk (xor f a :: O) (c :: flat P)⟩ := by
        simp [flip, TM2.step, TM2.stepAux, prog, stk, upd0, upd1, flat]
      have h2 : flip bind (TM2.step prog) (some (⟨some 2, (f, some a), stk (xor f a :: O) (c :: flat P)⟩ : C)) =
          some ⟨some 1, (!c, some c), stk (c :: xor f a :: O) (flat P)⟩ := by
        simp [flip, TM2.step, TM2.stepAux, prog, stk, upd0, upd1, flat]
      rw [h1, h2, pass2 P (!c) (some c)]
      rfl


def fm : List Bool → List Bool := fun bs => match bs.reverse with | [] => [] | b :: rest => ((!b) :: rest).reverse
def eRec : Bool × List Bool → List Bool := fun p => (p.1 :: p.2).flatMap (fun b => [true, b]) ++ [false, false]
def eList : List (Bool × List Bool) → List Bool := fun xs => xs.flatMap eRec

def recP (p : Bool × List Bool) : List (Bool × Bool) :=
  (false, false) :: (p.1 :: p.2).reverse.map (fun b => (b, true))

theorem rev2_data : ∀ (r : List Bool) (rest : List (Bool × Bool)) (O : List Bool),
    rev2 false (r.map (fun b => (b, true)) ++ rest) O =
      rev2 false rest (r.reverse.flatMap (fun b => [true, b]) ++ O)
  | [], rest, O => by simp
  | b :: r, rest, O => by
      simp only [List.map_cons, List.cons_append, rev2, Bool.not_true, Bool.false_xor]
      rw [rev2_data r rest]
      simp

theorem fm_snoc (i : List Bool) (z : Bool) : fm (i ++ [z]) = i ++ [!z] := by
  simp [fm]

theorem rev2_rec (p : Bool × List Bool) (hp : p.2 ≠ []) (rest : List (Bool × Bool)) (O : List Bool) :
    rev2 false (recP p ++ rest) O = rev2 false rest (eRec (p.1, fm p.2) ++ O) := by
  obtain ⟨a, bs⟩ := p
  rcases List.eq_nil_or_concat bs with h | ⟨i, z, rfl⟩
  · exact absurd h hp
  simp only [List.concat_eq_append, fm_snoc, recP]
  rw [show (a :: (i ++ [z])).reverse = z :: (a :: i).reverse by simp]
  simp only [List.map_cons, List.cons_append, rev2, Bool.not_false, Bool.not_true,
    Bool.false_xor, Bool.true_xor]
  rw [rev2_data]
  congr 1
  simp [eRec]


def allP (xs : List (Bool × List Bool)) : List (Bool × Bool) := xs.reverse.flatMap recP

theorem flat_recP (p : Bool × List Bool) : flat (recP p) = (eRec p).reverse := by
  obtain ⟨a, bs⟩ := p
  simp only [flat, recP, eRec, List.reverse_append, List.flatMap_cons, List.flatMap_map,
    List.reverse_flatMap]
  simp [Function.comp_def]

theorem flat_allP (xs : List (Bool × List Bool)) : flat (allP xs) = (eList xs).reverse := by
  simp only [flat, allP, eList, List.flatMap_assoc, List.reverse_flatMap]
  congr 1; funext p
  exact flat_recP p

theorem rev2_allP (m : ℕ) (hm : 1 ≤ m) : ∀ (xs : List (Bool × List Bool)),
    (∀ p ∈ xs, p.2.length = m) → ∀ O : List Bool,
    rev2 false (allP xs) O = eList (xs.map fun p => (p.1, fm p.2)) ++ O := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _ O; simp [allP, rev2, eList]
  | append_singleton ys p ih =>
    intro h O
    have hp : p.2 ≠ [] := by
      intro h0; have := h p (by simp); rw [h0] at this; simp at this; omega
    have hP : allP (ys ++ [p]) = recP p ++ allP ys := by simp [allP]
    rw [hP, rev2_rec p hp, ih (fun q hq => h q (by simp [hq]))]
    simp [eList]

theorem run (m : ℕ) (hm : 1 ≤ m) (xs : List (Bool × List Bool)) (hxs : ∀ p ∈ xs, p.2.length = m) :
    (flip bind (TM2.step prog))^[(eList xs).length + 1 + (2 * (allP xs).length + 1)]
      (some (⟨some 0, (false, none), stk (eList xs) []⟩ : C)) =
    some ⟨none, (false, none), stk (eList (xs.map fun p => (p.1, fm p.2))) []⟩ := by
  rw [Nat.add_comm, Function.iterate_add_apply, pass1, List.append_nil, ← flat_allP, pass2,
    rev2_allP m hm xs hxs]
  simp

end FlipMsbTM

open FlipMsbTM in
theorem OG.S547f06b48a51ddf1e16be6892b2357a8 : let flipMsb : List Bool → List Bool := fun bs => match bs.reverse with | [] => [] | b :: rest => ((!b) :: rest).reverse; let encBit : Bool → List Bool := fun b => [true, b]; let encRec : Bool × List Bool → List Bool := fun p => (p.1 :: p.2).flatMap encBit ++ [false, false]; let encList : List (Bool × List Bool) → List Bool := fun xs => xs.flatMap encRec; ∃ (F : Turing.TM2ComputableAux Bool Bool) (D : ℕ), ∀ (m : ℕ) (xs : List (Bool × List Bool)), 1 ≤ m → (∀ p ∈ xs, p.2.length = m) → Nonempty (Turing.TM2OutputsInTime F.tm ((encList xs).map F.inputAlphabet.invFun) (some ((encList (xs.map (fun p => (p.1, flipMsb p.2)))).map F.outputAlphabet.invFun)) (D * (encList xs).length + D)) := by
  intro flipMsb encBit encRec encList
  refine ⟨FlipMsbTM.F, 2, fun m xs hm hxs => ?_⟩
  change Nonempty (Turing.TM2OutputsInTime tm ((eList xs).map id) (some ((eList (xs.map fun p => (p.1, fm p.2))).map id)) (2 * (eList xs).length + 2))
  have hinit : Turing.initList tm ((eList xs).map id) = (⟨some 0, (false, none), stk (eList xs) []⟩ : C) := by
    simp only [Turing.initList]; congr 1; funext k; cases k <;> first | rfl | exact List.map_id _
  have hhalt : Turing.haltList tm ((eList (xs.map fun p => (p.1, fm p.2))).map id) =
      (⟨none, (false, none), stk (eList (xs.map fun p => (p.1, fm p.2))) []⟩ : C) := by
    simp only [Turing.haltList]; congr 1; funext k; cases k <;> first | rfl | exact List.map_id _
  have hlen : (eList xs).length = 2 * (allP xs).length := by
    have := congrArg List.length (flat_allP xs)
    rw [List.length_reverse] at this
    rw [← this]; simp [flat]; ring
  refine ⟨⟨⟨(eList xs).length + 1 + (2 * (allP xs).length + 1), ?_⟩, ?_⟩⟩
  swap
  · show _ + 1 + _ ≤ _
    omega
  rw [Option.map_some, hinit, hhalt]
  exact run m hm xs hxs
