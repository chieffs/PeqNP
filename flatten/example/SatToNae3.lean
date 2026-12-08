import PEqualNP.Library.SearchHelpers.KSatHard
import PEqualNP.Library.L026

/-!
# SAT reduces to NAE 3SAT: the Karp split with its unit clauses widened by a false variable

`split` (KSatHardSplit) never uses variable 0. Each unit clause `(a)` becomes `(a, a, z)` with the
literal `z = (0, true)`; the three-literal clauses stay. Under an assignment with variable 0 false,
NAE of `(a, a, z)` is `a`; NAE is invariant under complementing the assignment, so variable 0 may
be taken false. The canonical values `y (m+1) = y m && !l` make every chain clause NAE.
-/

namespace OGNae

open PEqualNP.Search PEqualNP.Library PEqualNP.Library.Universal PEqualNP.Library.Machines
  PEqualNP.Library.SearchHelpers.SatV PEqualNP.Library.SearchHelpers.KSat.Hard
  PEqualNP.Library.SearchHelpers.Tab.StepW

local notation "CPTs" => ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

theorem cptE {f f' : List Bool → List Bool} (h : CPTs f) (e : ∀ a, f a = f' a) : CPTs f' := by
  obtain rfl : f = f' := funext e
  exact h

def zl : Literal := (0, true)

def chainN (m : ℕ) : Clause → CNF
  | [] => [[(Y m, false), (Y m, false), zl], [(Y (m + 1), true), (Y (m + 1), true), zl]]
  | l :: c => [(Y m, false), (X l.1, l.2), (Y (m + 1), true)] :: chainN (m + 1) c

def splitFromN (m : ℕ) : CNF → CNF
  | [] => []
  | c :: φ => chainN m c ++ splitFromN (m + c.length + 1) φ

def splitN (φ : CNF) : CNF := [(Y 0, true), (Y 0, true), zl] :: splitFromN 0 φ

def NAE (τ : Assignment) (ψ : CNF) : Prop :=
  ∀ c ∈ ψ, Clause.eval τ c = true ∧ c.all (Literal.eval τ) = false

/-! ### Width three -/

theorem width_chainN (m : ℕ) (c : Clause) : ∀ d ∈ chainN m c, d.length = 3 := by
  induction c generalizing m with
  | nil => intro d hd; simp only [chainN, List.mem_cons, List.not_mem_nil, or_false] at hd
           rcases hd with rfl | rfl <;> rfl
  | cons l c ih =>
    intro d hd
    simp only [chainN, List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · exact ih _ d hd

theorem width_splitN (φ : CNF) : ∀ d ∈ splitN φ, d.length = 3 := by
  have : ∀ m, ∀ d ∈ splitFromN m φ, d.length = 3 := by
    induction φ with
    | nil => intro m d hd; simp [splitFromN] at hd
    | cons c φ ih =>
      intro m d hd
      simp only [splitFromN, List.mem_append] at hd
      rcases hd with hd | hd
      · exact width_chainN _ _ d hd
      · exact ih _ d hd
  intro d hd
  simp only [splitN, List.mem_cons] at hd
  rcases hd with rfl | hd
  · rfl
  · exact this 0 d hd

/-! ### NAE solution gives a solution of `split` -/

theorem Y_ne_zero (m : ℕ) : Y m ≠ 0 := by unfold Y; positivity
theorem X_ne_zero (i : ℕ) : X i ≠ 0 := by unfold X; omega

theorem chainN_to_chain (τ : Assignment) (hz : τ 0 = false) (c : Clause) : ∀ m : ℕ,
    (∀ d ∈ chainN m c, Clause.eval τ d = true) → CNF.eval τ (chain m c) = true := by
  induction c with
  | nil =>
    intro m h
    have h1 := h [(Y m, false), (Y m, false), zl] (by simp [chainN])
    have h2 := h [(Y (m + 1), true), (Y (m + 1), true), zl] (by simp [chainN])
    simp [chainN, chain, CNF.eval, Clause.eval, Literal.eval, zl, hz] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  | cons l c ih =>
    intro m h
    rw [chain, eval_cons, Bool.and_eq_true]
    exact ⟨h _ (List.mem_cons_self), ih (m + 1) (fun d hd => h d (List.mem_cons_of_mem _ hd))⟩

theorem splitFromN_to (τ : Assignment) (hz : τ 0 = false) (φ : CNF) : ∀ m,
    (∀ d ∈ splitFromN m φ, Clause.eval τ d = true) → CNF.eval τ (splitFrom m φ) = true := by
  induction φ with
  | nil => intro m _; rfl
  | cons c φ ih =>
    intro m h
    rw [splitFrom, eval_append, Bool.and_eq_true]
    exact ⟨chainN_to_chain τ hz c m (fun d hd => h d (List.mem_append_left _ hd)),
      ih _ (fun d hd => h d (List.mem_append_right _ hd))⟩

theorem splitN_to_split (τ : Assignment) (hz : τ 0 = false) (φ : CNF)
    (h : ∀ d ∈ splitN φ, Clause.eval τ d = true) : CNF.eval τ (split φ) = true := by
  rw [split, eval_cons, Bool.and_eq_true]
  refine ⟨?_, splitFromN_to τ hz φ 0 (fun d hd => h d (List.mem_cons_of_mem _ hd))⟩
  have := h [(Y 0, true), (Y 0, true), zl] List.mem_cons_self
  simpa [Clause.eval, Literal.eval, zl, hz] using this

theorem compl_eval (τ : Assignment) (l : Literal) :
    Literal.eval (fun v => !τ v) l = !Literal.eval τ l := by
  simp only [Literal.eval]; cases τ l.1 <;> cases l.2 <;> rfl

theorem nae_compl (τ : Assignment) (ψ : CNF) (h : NAE τ ψ) : NAE (fun v => !τ v) ψ := by
  intro c hc
  obtain ⟨h1, h2⟩ := h c hc
  simp only [Clause.eval, compl_eval] at h1 ⊢
  constructor
  · rw [List.any_eq_true]
    rw [List.all_eq_false] at h2
    obtain ⟨x, hx, hx2⟩ := h2
    exact ⟨x, hx, by rw [compl_eval]; simpa using hx2⟩
  · rw [List.all_eq_false]
    rw [List.any_eq_true] at h1
    obtain ⟨x, hx, hx2⟩ := h1
    exact ⟨x, hx, by rw [compl_eval]; simp [hx2]⟩

theorem sound (φ : CNF) (τ : Assignment) (h : NAE τ (splitN φ)) : Satisfiable φ := by
  rcases hz : τ 0 with _ | _
  · exact (satisfiable_split φ).1 ⟨τ, splitN_to_split τ hz φ (fun d hd => (h d hd).1)⟩
  · have h' := nae_compl τ _ h
    exact (satisfiable_split φ).1 ⟨_, splitN_to_split (fun v => !τ v) (by simp [hz]) φ
      (fun d hd => (h' d hd).1)⟩

/-! ### A solution of `φ` gives an NAE solution -/

def mkZ (σ : Assignment) (t : ℕ → Bool) : Assignment := fun v => if v = 0 then false else mk σ t v

theorem mkZ_X (σ : Assignment) (t : ℕ → Bool) (i : ℕ) : mkZ σ t (X i) = σ i := by
  simp [mkZ, X_ne_zero, mk_X]
theorem mkZ_Y (σ : Assignment) (t : ℕ → Bool) (m : ℕ) : mkZ σ t (Y m) = t m := by
  simp [mkZ, Y_ne_zero, mk_Y]
theorem mkZ_0 (σ : Assignment) (t : ℕ → Bool) : mkZ σ t 0 = false := by simp [mkZ]

theorem chainN_complete (σ : Assignment) (c : Clause) : ∀ (m : ℕ) (t : ℕ → Bool) (a : Bool),
    (∀ j ≤ c.length, t (m + j) = (a && cv σ c j)) → t (m + c.length + 1) = true →
    (a = true → Clause.eval σ c = true) → NAE (mkZ σ t) (chainN m c) := by
  induction c with
  | nil =>
    intro m t a ht hend ha
    have h0 := ht 0 (le_refl _)
    have ha' : a = false := by
      cases a
      · rfl
      · simpa [Clause.eval] using ha rfl
    rw [ha'] at h0
    simp only [Nat.add_zero, Bool.false_and] at h0
    simp only [List.length_nil, Nat.add_zero] at hend
    intro d hd
    simp only [chainN, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp [Clause.eval, Literal.eval, mkZ_Y, mkZ_0, zl, h0, hend]
  | cons l c ih =>
    intro m t a ht hend ha
    have h0 := ht 0 (Nat.zero_le _)
    simp only [Nat.add_zero, cv, Bool.and_true] at h0
    have h1 := ht 1 (by simp)
    simp only [cv, cv_zero, Bool.and_true] at h1
    intro d hd
    simp only [chainN, List.mem_cons] at hd
    rcases hd with rfl | hd
    · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, List.all_cons, List.all_nil,
        Bool.and_true, Literal.eval, mkZ_Y, mkZ_X, h0, h1]
      cases a <;> cases hl : (σ l.1 == l.2) <;> simp
    · refine ih (m + 1) t (a && !Literal.eval σ l) ?_ ?_ ?_ d hd
      · intro j hj
        have := ht (j + 1) (by simpa using hj)
        rw [show m + 1 + j = m + (j + 1) by omega, this, cv, Bool.and_assoc]
      · rw [show m + 1 + c.length + 1 = m + (l :: c).length + 1 by
          simp only [List.length_cons]; omega]
        exact hend
      · intro h
        rw [Bool.and_eq_true] at h
        have := ha h.1
        rw [ceval_cons] at this
        cases hl : Literal.eval σ l
        · simpa [hl] using this
        · simp [hl] at h

theorem splitFromN_complete (σ : Assignment) (φ : CNF) : ∀ (m : ℕ) (t : ℕ → Bool),
    (∀ j, t (m + j) = tv σ φ j) → CNF.eval σ φ = true → NAE (mkZ σ t) (splitFromN m φ) := by
  induction φ with
  | nil => intro m t _ _ d hd; simp [splitFromN] at hd
  | cons c φ ih =>
    intro m t ht h
    rw [eval_cons, Bool.and_eq_true] at h
    intro d hd
    simp only [splitFromN, List.mem_append] at hd
    rcases hd with hd | hd
    · refine chainN_complete σ c m t true ?_ ?_ (fun _ => h.1) d hd
      · intro j hj
        rw [ht j, tv]
        simp only [hj, ↓reduceIte, Bool.true_and]
      · have e : ¬ c.length + 1 ≤ c.length := by omega
        rw [show m + c.length + 1 = m + (c.length + 1) by omega, ht, tv]
        simp only [e, ↓reduceIte]
        rw [show c.length + 1 - c.length - 1 = 0 by omega, tv_zero]
    · refine ih _ t ?_ h.2 d hd
      intro j
      have e : ¬ c.length + 1 + j ≤ c.length := by omega
      rw [show m + c.length + 1 + j = m + (c.length + 1 + j) by omega, ht, tv]
      simp only [e, ↓reduceIte]
      rw [show c.length + 1 + j - c.length - 1 = j by omega]

theorem complete (φ : CNF) (h : Satisfiable φ) : ∃ τ, NAE τ (splitN φ) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨mkZ σ (tv σ φ), ?_⟩
  intro d hd
  simp only [splitN, List.mem_cons] at hd
  rcases hd with rfl | hd
  · simp [Clause.eval, Literal.eval, mkZ_Y, mkZ_0, zl, tv_zero]
  · exact splitFromN_complete σ φ 0 _ (fun j => by rw [Nat.zero_add]) hσ d hd

/-! ### The string map -/

def zc : List Bool := encodeLiteral zl ++ [false, false]

def outN (i r : List Bool) : List Bool :=
  sel r [] (sel (bflag (isEnd r))
    (litY false i ++ (litX (headI r) ++ (litY true (true :: i) ++ [false, false])))
    (litY false i ++ (litY false i ++ (zc ++ (litY true (true :: i) ++ (litY true (true :: i) ++ zc))))))

theorem outN_nil (i : List Bool) : outN i [] = [] := by simp [outN, sel]

theorem outN_lit (m : ℕ) (l : Literal) (rest : List Bool) :
    outN (un m) (encodeLiteral l ++ rest) =
      encodeClause [(Y m, false), (X l.1, l.2), (Y (m + 1), true)] := by
  have hne : encodeLiteral l ++ rest ≠ [] := by simp [encodeLiteral_eq]
  unfold outN
  rw [← un_succ, litY_un, litY_un, isEnd_lit, headI_lit, litX_lit]
  simp [sel, bflag, encodeClause, hne]

theorem outN_end (m : ℕ) (rest : List Bool) :
    outN (un m) (false :: false :: rest) =
      encodeCNF [[(Y m, false), (Y m, false), zl], [(Y (m + 1), true), (Y (m + 1), true), zl]] := by
  unfold outN
  rw [← un_succ, litY_un, litY_un]
  simp [sel, bflag, isEnd, encodeCNF, encodeClause, zc]

def walkN : ℕ → ℕ → List Bool → List Bool
  | 0, _, _ => []
  | n + 1, m, r => outN (un m) r ++ walkN n (m + 1) (dropI r)

theorem walkN_nil (n : ℕ) : ∀ m : ℕ, walkN n m [] = [] := by
  induction n with
  | zero => intro m; rfl
  | succ n ih => intro m; simp [walkN, outN_nil, dropI, ih]

theorem walkN_range (n : ℕ) : ∀ (m : ℕ) (r : List Bool),
    (List.range n).flatMap (fun i => outN (un (m + i)) (dropI^[i] r)) = walkN n m r := by
  induction n with
  | zero => intro m r; rfl
  | succ n ih =>
    intro m r
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, walkN, ← ih]
    congr 1
    refine List.flatMap_congr ?_
    intro i _
    rw [show m + (i + 1) = m + 1 + i by omega, Function.iterate_succ_apply]

theorem walkN_clause (c : Clause) : ∀ (k m : ℕ) (rest : List Bool),
    walkN (k + (c.length + 1)) m (encodeClause c ++ rest) =
      encodeCNF (chainN m c) ++ walkN k (m + c.length + 1) rest := by
  induction c with
  | nil =>
    intro k m rest
    have e : encodeClause [] ++ rest = false :: false :: rest := by simp [encodeClause]
    rw [e]
    show outN (un m) (false :: false :: rest) ++ walkN k (m + 1) rest = _
    rw [outN_end]
    rfl
  | cons l c ih =>
    intro k m rest
    have e : encodeClause (l :: c) ++ rest = encodeLiteral l ++ (encodeClause c ++ rest) := by
      simp [encodeClause]
    rw [e]
    show outN (un m) (encodeLiteral l ++ (encodeClause c ++ rest)) ++
      walkN (k + (c.length + 1)) (m + 1) (dropI (encodeLiteral l ++ (encodeClause c ++ rest))) = _
    rw [outN_lit, dropI_lit, ih, chainN, enc_cons, List.append_assoc,
      show m + 1 + c.length + 1 = m + (l :: c).length + 1 by
        simp only [List.length_cons]; omega]

theorem walkN_cnf (φ : CNF) : ∀ k m : ℕ,
    walkN (k + nIt φ) m (encodeCNF φ) = encodeCNF (splitFromN m φ) := by
  induction φ with
  | nil => intro k m; exact walkN_nil _ _
  | cons c φ ih =>
    intro k m
    rw [nIt, ← Nat.add_assoc, enc_cons, walkN_clause, ih, splitFromN, enc_append]

def GN (x : List Bool) : List Bool :=
  (List.range x.length).flatMap fun i => outN (un i) (dropI^[i] x)

theorem GN_enc (φ : CNF) : GN (encodeCNF φ) = encodeCNF (splitFromN 0 φ) := by
  have h := walkN_range (encodeCNF φ).length 0 (encodeCNF φ)
  simp only [Nat.zero_add] at h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (nIt_le φ)
  rw [GN, h, hk, Nat.add_comm, walkN_cnf]

def gN (x : List Bool) : List Bool :=
  sel (bflag (wfB x)) [false] (encodeClause [(Y 0, true), (Y 0, true), zl] ++ GN x)

theorem gN_enc (φ : CNF) : gN (encodeCNF φ) = encodeCNF (splitN φ) := by
  have h : wfB (encodeCNF φ) = true := (wfB_iff _).2 ⟨φ, rfl⟩
  rw [gN, h, GN_enc, splitN, enc_cons]
  simp [sel, bflag]

theorem gN_not (x : List Bool) (h : wfB x = false) : gN x = [false] := by
  rw [gN, h]
  simp [sel, bflag]

/-! ### Polynomial time -/

theorem cpt_outN {I R : List Bool → List Bool} (hI : CPTs I) (hR : CPTs R) :
    CPTs (fun s => outN (I s) (R s)) := by
  have hEnd : CPTs (fun s => bflag (isEnd (R s))) :=
    cptE (cpt_comp hR cpt_isEndF) (fun _ => rfl)
  have hH : CPTs (fun s => headI (R s)) := cpt_comp hR cpt_headI
  have hI1 : CPTs (fun s => true :: I s) := cpt_cons1 true hI
  have hT : CPTs (fun s => litY true (true :: I s) ++ [false, false]) :=
    cpt_app2 (cpt_litY true hI1) (cpt_const [false, false])
  have hE : CPTs (fun s => litY false (I s) ++ (litY false (I s) ++ (zc ++
      (litY true (true :: I s) ++ (litY true (true :: I s) ++ zc))))) :=
    cpt_app2 (cpt_litY false hI) (cpt_app2 (cpt_litY false hI) (cpt_app2 (cpt_const zc)
      (cpt_app2 (cpt_litY true hI1) (cpt_app2 (cpt_litY true hI1) (cpt_const zc)))))
  exact cptE (cpt_sel hR (cpt_const []) (cpt_sel hEnd
    (cpt_app2 (cpt_litY false hI) (cpt_app2 (cpt_litX hH) hT)) hE))
    (fun _ => rfl)

def rndN (y : List Bool) : List Bool :=
  outN (unpairB y).1 (dropI^[(unpairB y).1.length] (unpairB y).2)

theorem cpt_rndN : CPTs rndN :=
  cpt_outN cpt_unpairB1 (cpt_iterLen cpt_dropI dropI_length cpt_unpairB1 cpt_unpairB2)

theorem cpt_GN : CPTs GN :=
  cptE (cpt_flatMapRange cpt_rndN cpt_id cpt_id) (fun x => by
    simp only [rndN, unpairB_pairB, un_length]
    rfl)

theorem cpt_gN : CPTs gN :=
  cptE (cpt_sel cpt_wfF (cpt_const [false])
    (cpt_app2 (cpt_const (encodeClause [(Y 0, true), (Y 0, true), zl])) cpt_GN)) (fun _ => rfl)

theorem main : PEqualNP.Library.PolyTimeReducible PEqualNP.Search.SAT
    {x : List Bool | ∃ φ : CNF, (∀ c ∈ φ, c.length = 3) ∧ encodeCNF φ = x ∧
      ∃ σ : Assignment, ∀ c ∈ φ, Clause.eval σ c = true ∧ c.all (Literal.eval σ) = false} := by
  refine ⟨gN, cpt_gN, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨φ, rfl, hs⟩
    obtain ⟨τ, hτ⟩ := complete φ hs
    exact ⟨splitN φ, width_splitN φ, (gN_enc φ).symm, τ, hτ⟩
  · rintro ⟨ψ, -, he, τ, hτ⟩
    cases hw : wfB x with
    | false =>
      rw [gN_not x hw] at he
      exact absurd he (not_enc_false ψ)
    | true =>
      obtain ⟨φ, rfl⟩ := (wfB_iff x).1 hw
      rw [gN_enc φ] at he
      obtain rfl := PEqualNP.Library.L026 he
      exact ⟨φ, rfl, sound φ τ hτ⟩

end OGNae
