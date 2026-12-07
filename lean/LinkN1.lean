import PEqualNP.Library.LRAT.PromiseN
import PEqualNP.Defs

/-!
# Refusal certificates for circuits with AT MOST ONE NOT gate

`fNot1 n s` adds to the NOT encoding `LinkN.enc2` the clauses "gates `j < k` are not both NOT"
(operation `3`). The link: a circuit with at most one NOT gate gives a model with at most one
gate of operation `3` (`notsLe1_ofCirc`); the normal-form argument of `LinkN2.exists_nf2` is redone
among such models only (`exists_nf2Q`, for any property kept by the three moves): moving a gate to
the front makes it padding and shifts the others, swapping sources keeps every operation, and
exchanging adjacent gates permutes them, so at most one NOT gate stays at most one.
`promiseN1_lower` and `repN1_lower_mask` turn one unsatisfiable formula into the floor for circuits
with at most one NOT gate.
-/

namespace PEqualNP.Library.LRAT.LinkN

/-! ## The normal-form argument among models with a property kept by the moves -/

/-- A model of least `meas2` is in normal form (the argument of `exists_nf`, with `meas2`). -/
theorem nf_of_min2Q {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (Q : Model → Prop)
    (hQmv : ∀ d t, d < s → Q (mv n s M d t)) (hQsw : ∀ j, Q (sw M j)) (hv : Valid n s g R M)
    (hmin : ∀ M', Valid n s g R M' → Q M' → meas2 n s M' < meas2 n s M → False) : NF n s M := by
  classical
  have hmv : ∀ d t, d < s → TgtOk n d t →
      (M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) →
      (¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) → False := by
    intro d t hd ht htr hpos
    have hv' := valid_mv hv hd ht htr
    exact hmin _ hv' (hQmv d t hd) (meas2_mv hv hv' hd hpos)
  have htriv : ∀ d < s, ¬ M.pad n d →
      (∃ t, TgtOk n d t ∧ ∀ r, R r → M.w d r = tval n M d t r) → False := by
    intro d hd hnp ⟨t, ht, hw⟩
    exact hmv d t hd ht (fun _ => hw) (Or.inl hnp)
  have padOp : ∀ j < s, M.op j = 2 → M.pad n j := by
    intro j hj h2
    by_contra hnp
    exact htriv j hj hnp (op2_triv hv hj h2)
  have noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j := by
    intro j hj hnp
    by_contra hc
    have hF : M.s1 j = n + j ∨ M.s2 j = n + j := by tauto
    refine htriv j hj hnp (false_src hv hj ?_)
    rcases hF with h | h
    · exact Or.inl fun r _ => by rw [h]; simp [Model.sv]
    · exact Or.inr fun r _ => by rw [h]; simp [Model.sv]
  have padRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i := by
    intro j hj i hi hpi
    by_contra hc
    have hT : M.s1 j = n + i ∨ M.s2 j = n + i := by tauto
    have hnp : ¬ M.pad n j := fun hp' => by
      rcases hT with h | h
      · have := hp'.2.1; omega
      · have := hp'.2.2; omega
    have e : ∀ r, R r → M.sv n j (n + i) r = true := by
      intro r hr
      unfold Model.sv
      simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
        show n + i - n = i by omega]
      exact pad_w hv (by omega) hpi hr
    refine htriv j hj hnp (true_src hv hj ?_)
    rcases hT with h | h
    · exact Or.inl fun r hr => by rw [h]; exact e r hr
    · exact Or.inr fun r hr => by rw [h]; exact e r hr
  have notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i := by
    intro j hj i hi h3 hi3 he
    exact htriv j hj (fun hp => by have := hp.1; omega) (notnot_triv hv hj hi h3 hi3 he)
  have ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j) := by
    intro j hj hnp
    by_contra hc
    by_cases he : M.s1 j = M.s2 j
    · exact htriv j hj hnp (same_src hv hj (fun h3 => hc (Or.inr ⟨h3, he⟩)) he)
    · exact hmin _ (valid_sw hv j) (hQsw j) (meas2_sw hv hj (by omega))
  have pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j := by
    intro j hj hp1
    by_contra hnp
    exact hmv (j + 1) 1 hj (Or.inr (Or.inl rfl))
      (fun _ r hr => by rw [pad_w hv hj hp1 hr]; simp [tval]) (Or.inr ⟨j, by omega, hnp⟩)
  have rd : ∀ j < s, ¬ M.pad n j → M.Read n s j := by
    intro j hj hnp
    by_contra hc
    exact hmv j 0 hj (Or.inl rfl) (fun h => absurd h hc) (Or.inl hnp)
  refine {
    pre := pre
    padOp := padOp
    noF := noF
    noPadRd := padRd
    ord := ord
    notNot := notNot
    used := ?_
    out := ?_ }
  · intro j hj hnp
    rcases rd j (by omega) hnp with h | h
    · exact h
    · exfalso
      by_cases hl : M.pad n (s - 1)
      · have hall : ∀ m, m < s → M.pad n (s - 1 - m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hl
          | succ m ih =>
            intro hm
            have := pre (s - 1 - (m + 1)) (by omega)
              (by rw [show s - 1 - (m + 1) + 1 = s - 1 - m by omega]; exact ih (by omega))
            exact this
        exact hnp (by
          have := hall (s - 1 - j) (by omega)
          rwa [show s - 1 - (s - 1 - j) = j by omega] at this)
      · rcases rd (s - 1) (by omega) hl with ⟨i, hi1, hi2, _⟩ | h'
        · omega
        · omega
  · intro hs
    by_cases h6 : M.pad n (s - 1)
    · exact Or.inr h6
    · rcases rd (s - 1) (by omega) h6 with ⟨j, hj1, hj2, _⟩ | h
      · omega
      · left; omega

/-- A model of least `meas2` is lexicographically ordered. -/
theorem lex_of_min2Q {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (Q : Model → Prop)
    (hQmv : ∀ d t, d < s → Q (mv n s M d t)) (hQsw : ∀ j, Q (sw M j))
    (hQxsw : ∀ j, j + 1 < s → Q (xsw n M j)) (hv : Valid n s g R M)
    (hmin : ∀ M', Valid n s g R M' → Q M' → meas2 n s M' < meas2 n s M → False) : LexNF n s M := by
  have hnf := nf_of_min2Q Q hQmv hQsw hv hmin
  intro j hj hnp ha hb
  have hnp1 : ¬ M.pad n (j + 1) := fun h => hnp (hnf.pre j hj h)
  have f0 := hnf.noF j (by omega) hnp
  have f1 := hnf.noF (j + 1) hj hnp1
  have l1 := hv.s1_le j (by omega)
  have l2 := hv.s2_le j (by omega)
  have l3 := hv.s1_le (j + 1) hj
  have l4 := hv.s2_le (j + 1) hj
  have h1 : M.s1 j < n + j := by omega
  have h2 : M.s2 j < n + j := by omega
  have h3 : M.s1 (j + 1) < n + j := by omega
  have h4 : M.s2 (j + 1) < n + j := by omega
  have o0 := hv.op_lt j (by omega)
  have o1 := hv.op_lt (j + 1) hj
  have o0' : M.op j ≠ 2 := fun h => hnp (hnf.padOp j (by omega) h)
  have o1' : M.op (j + 1) ≠ 2 := fun h => hnp1 (hnf.padOp (j + 1) hj h)
  -- a strictly smaller key at `j + 1` contradicts minimality through `xsw`
  have hx : lexKey n s M (j + 1) < lexKey n s M j → False := fun hlt =>
    hmin _ (valid_xsw hv hj h1 h2 h3 h4) (hQxsw j hj) (meas2_xsw hv hj h1 h2 h3 h4 hlt)
  have hK : ∀ y z : ℕ, y < n + j → z < 4 → y * 4 + z < 4 * (n + s + 1) := by
    intro y z hy hz; omega
  by_contra hc
  rcases lt_trichotomy (M.s1 j) (M.s1 (j + 1)) with e1 | e1 | e1
  · exact hc (Or.inl e1)
  · rcases lt_trichotomy (M.s2 j) (M.s2 (j + 1)) with e2 | e2 | e2
    · exact hc (Or.inr ⟨e1, Or.inl e2⟩)
    · by_cases e3 : M.op j = M.op (j + 1)
      · -- gate `j + 1` is a copy of wire `n + j`
        have hw : ∀ r, R r → M.w (j + 1) r = M.sv n (j + 1) (n + j) r := by
          intro r hr
          have hs : ∀ k, k < n + j → M.sv n (j + 1) k r = M.sv n j k r := by
            intro k hk
            unfold Model.sv
            by_cases h6 : k < n
            · simp [h6]
            · simp only [if_neg h6, if_pos hk, if_pos (show k < n + (j + 1) by omega)]
          rw [hv.w_eq (j + 1) hj r hr, hs _ h3, hs _ h4, ← e1, ← e2, ← e3,
            ← hv.w_eq j (by omega) r hr]
          unfold Model.sv
          simp only [if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + (j + 1) by omega),
            show n + j - n = j by omega]
        obtain ⟨t, ht, htw⟩ := copy_tgt hv hj (k := n + j) (by omega) hw
        have hv' := valid_mv hv hj ht (fun _ => htw)
        exact hmin _ hv' (hQmv (j + 1) t hj) (meas2_mv hv hv' hj (Or.inl hnp1))
      · have q0 := hnf.ord j (by omega) hnp
        have q1 := hnf.ord (j + 1) hj hnp1
        have n0 := hv.not_eq j (by omega)
        have n1 := hv.not_eq (j + 1) hj
        have : M.op j = 0 ∧ M.op (j + 1) = 1 ∨ M.op (j + 1) < M.op j := by omega
        rcases this with h | h
        · exact hc (Or.inr ⟨e1, Or.inr ⟨e2, h⟩⟩)
        · apply hx
          unfold lexKey
          exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h⟩⟩)
    · apply hx
      unfold lexKey
      exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inr ⟨e1.symm, Or.inl e2⟩)
  · apply hx
    unfold lexKey
    exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inl e1)

/-- Among valid models with a property `Q` kept by the moves, there is one in normal form and
lexicographically ordered that still has `Q`. -/
theorem exists_nf2Q {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (Q : Model → Prop)
    (hmv : ∀ M d t, Q M → d < s → Q (mv n s M d t)) (hsw : ∀ M j, Q M → Q (sw M j))
    (hxsw : ∀ M j, Q M → j + 1 < s → Q (xsw n M j)) (h : ∃ M, Valid n s g R M ∧ Q M) :
    ∃ M, Valid n s g R M ∧ Q M ∧ NF n s M ∧ LexNF n s M := by
  classical
  have hex : ∃ m, ∃ M, (Valid n s g R M ∧ Q M) ∧ meas2 n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, ⟨hv, hq⟩, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid n s g R M' → Q M' → meas2 n s M' < meas2 n s M → False := by
    intro M' h1 h2 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', ⟨h1, h2⟩, rfl⟩
  exact ⟨M, hv, hq, nf_of_min2Q Q (fun d t hd => hmv M d t hq hd) (fun j => hsw M j hq) hv hmin,
    lex_of_min2Q Q (fun d t hd => hmv M d t hq hd) (fun j => hsw M j hq)
      (fun j hj => hxsw M j hq hj) hv hmin⟩

/-! ## At most one NOT gate -/

/-- No two gates below `s` both have operation `3` (NOT). -/
def NotsLe1 (s : ℕ) (M : Model) : Prop :=
  ∀ j k, j < k → k < s → M.op j = 3 → M.op k = 3 → False

theorem notsLe1_key {s : ℕ} {M : Model} (h : NotsLe1 s M) {x y : ℕ} (hxy : x ≠ y) (hx : x < s)
    (hy : y < s) (h1 : M.op x = 3) (h2 : M.op y = 3) : False := by
  rcases Nat.lt_or_gt_of_ne hxy with h' | h'
  · exact h x y h' hy h1 h2
  · exact h y x h' hx h2 h1

theorem notsLe1_sw {s : ℕ} {M : Model} (h : NotsLe1 s M) (j : ℕ) : NotsLe1 s (sw M j) :=
  fun a b hab hb h1 h2 => h a b hab hb h1 h2

theorem notsLe1_xsw {n s : ℕ} {M : Model} {j : ℕ} (h : NotsLe1 s M) (hj : j + 1 < s) :
    NotsLe1 s (xsw n M j) := by
  intro a b hab hb ha hb3
  simp only [xsw] at ha hb3
  split_ifs at ha hb3 <;>
    first
    | omega
    | exact notsLe1_key h (by omega) (by omega) (by omega) ha hb3

theorem notsLe1_mv {n s : ℕ} {M : Model} {d t : ℕ} (h : NotsLe1 s M) (hd : d < s) :
    NotsLe1 s (mv n s M d t) := by
  intro a b hab hb ha hb3
  simp only [mv] at ha hb3
  split_ifs at ha hb3 <;>
    first
    | omega
    | exact notsLe1_key h (by omega) (by omega) (by omega) ha hb3

open PEqualNP.CircuitLowerBounds in
theorem code_op3 (n : ℕ) (g : Gate) (j : ℕ) (h : (code n g j).1 = 3) : g.op = GateOp.not := by
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [code] at h ⊢

open PEqualNP.CircuitLowerBounds in
/-- A circuit in which no two gates are NOT gates gives a model with at most one NOT gate. -/
theorem notsLe1_ofCirc (n s : ℕ) (C : Circuit)
    (hnot : ∀ j k, j < k → k < C.gates.length → (C.gates.getD j ⟨.and, []⟩).op = .not →
      (C.gates.getD k ⟨.and, []⟩).op = .not → False) : NotsLe1 s (ofCirc n s C) := by
  intro a b hab hb ha hb3
  simp only [ofCirc] at ha hb3
  have ga := code_op3 n _ a ha
  have gb := code_op3 n _ b hb3
  have hbl : b < C.gates.length := by
    by_contra hc
    simp [gateAt, List.getD_eq_getElem?_getD, show C.gates.length ≤ b by omega] at gb
  exact hnot a b hab hbl ga gb

/-- The clauses "gates `j < k` are not both NOT". -/
def fNot1 (n s : ℕ) : List (List ℕ) :=
  (pairs s).map fun p => [Q (ix n s 0 p.1 3), Q (ix n s 0 p.2 3)]

theorem mem_pairs' {a b m : ℕ} (h : (a, b) ∈ pairs m) : a < b ∧ b < m := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨c, hc, d, hd, rfl, rfl⟩ := h
  exact ⟨hd, hc⟩

theorem s_fNot1 {n s : ℕ} {M : Model} (h : NotsLe1 s M) :
    ∀ c ∈ fNot1 n s, ClauseSat (val n s M) c := by
  intro c hc
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hab, hbs⟩ := mem_pairs' hp
  have hw : 3 < wd n s := by unfold wd; have := Nat.one_le_two_pow (n := n); omega
  have va := val_ix n s M (kd := 0) (j := a) (a := 3) (by omega) hw
  have vb := val_ix n s M (kd := 0) (j := b) (a := 3) (by omega) hw
  by_cases h3 : M.op a = 3
  · refine ⟨Q (ix n s 0 b 3), by simp, ?_⟩
    rw [litVal_Q, vb]
    have : M.op b ≠ 3 := fun h' => h a b hab hbs h3 h'
    simp [meaning, this]
  · refine ⟨Q (ix n s 0 a 3), by simp, ?_⟩
    rw [litVal_Q, va]
    simp [meaning, h3]

end PEqualNP.Library.LRAT.LinkN

namespace PEqualNP.Library.LRAT.PromiseN1
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN PEqualNP.Represents

/-- No two gates of `C` are NOT gates. -/
def AtMostOneNot (C : Circuit) : Prop :=
  ∀ j k, j < k → k < C.gates.length → (C.gates.getD j ⟨.and, []⟩).op = .not →
    (C.gates.getD k ⟨.and, []⟩).op = .not → False

/-- A circuit of AND, OR and NOT gates of fan-in at most two, with at most one NOT gate, right on
the listed rows, has more than `s` gates when `enc2 n s g rows ++ fNot1 n s` is unsatisfiable. -/
theorem promiseN1_lower (n s : ℕ) (g : ℕ → Bool) (rows : List ℕ) (hrows : ∀ r ∈ rows, r < 2 ^ n)
    (hU : ¬ FormulaSat (enc2 n s g rows ++ fNot1 n s)) (C : Circuit) (hC : FanInTwo C)
    (hnot : AtMostOneNot C)
    (hev : ∀ r ∈ rows, C.eval (List.ofFn fun i : Fin n => r.testBit i) = g r) :
    s + 1 ≤ C.size := by
  by_contra h
  have hv := valid_ofCirc n s g (· ∈ rows) C hC (by simp only [Circuit.size] at h; omega)
    (fun r hr => hev r hr)
  obtain ⟨M, hM, hq, hnf, hlx⟩ := exists_nf2Q (NotsLe1 s)
    (fun _ _ _ hq hd => notsLe1_mv hq hd) (fun _ j hq => notsLe1_sw hq j)
    (fun _ _ hq hj => notsLe1_xsw hq hj) ⟨_, hv, notsLe1_ofCirc n s C hnot⟩
  refine hU ⟨val n s M, fun c hc => ?_⟩
  rcases List.mem_append.1 hc with h1 | h1
  · exact enc2_sat hrows hM hnf hlx c h1
  · exact s_fNot1 hq c h1

attribute [local instance] PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq in
/-- `notCount C ≤ 1` (the NOT count of `PEqualNP.NotBracket`) gives `AtMostOneNot C`. -/
theorem atMostOneNot_of_notCount (C : Circuit) (h : PEqualNP.NotBracket.notCount C ≤ 1) :
    AtMostOneNot C := by
  intro j k hjk hk hj hk'
  unfold PEqualNP.NotBracket.notCount at h
  have key : ∀ (l : List Gate) (j k : ℕ), j < k → k < l.length →
      (l.getD j ⟨.and, []⟩).op = .not → (l.getD k ⟨.and, []⟩).op = .not →
      2 ≤ (l.filter fun g : Gate => decide (g.op = GateOp.not)).length := by
    intro l
    induction l with
    | nil => intro j k _ hk; simp at hk
    | cons x xs ih =>
      intro j k hjk hk hj hk'
      cases j with
      | zero =>
        simp at hj
        have hx : (x :: xs).filter (fun g : Gate => decide (g.op = GateOp.not)) =
            x :: xs.filter (fun g : Gate => decide (g.op = GateOp.not)) := by simp [hj]
        rw [hx, List.length_cons]
        have : 0 < (xs.filter fun g : Gate => decide (g.op = GateOp.not)).length := by
          apply List.length_pos_of_mem (a := xs.getD (k - 1) ⟨.and, []⟩)
          simp only [List.mem_filter, decide_eq_true_eq]
          refine ⟨?_, ?_⟩
          · simp only [List.length_cons] at hk
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_mem _
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simpa using hk'
        omega
      | succ j =>
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have := ih j k' (by omega) (by simpa using hk) (by simpa using hj) (by simpa using hk')
        have hle : (xs.filter fun g : Gate => decide (g.op = GateOp.not)).length ≤
            ((x :: xs).filter fun g : Gate => decide (g.op = GateOp.not)).length := by
          by_cases hx : x.op = GateOp.not <;> simp [List.filter_cons, hx]
        omega
  have := key C.gates j k hjk hk hj hk'
  omega

/-- No circuit with at most one NOT gate of at most `s` gates represents `A`, when the NOT encoding
on the representing rows with `fNot1` is unsatisfiable. -/
theorem repN1_lower {n m : ℕ} (A : Fin n → Fin m → Bool) (s : ℕ) (g : ℕ → Bool)
    (hg : ∀ (u : Fin n) (v : Fin m), g (Promise.repRow n u v) = A u v)
    (hU : ¬ FormulaSat (enc2 (n + m) s g (Promise.repRows n m) ++ fNot1 (n + m) s)) :
    ¬ ∃ C : Circuit, FanInTwo C ∧ AtMostOneNot C ∧ C.size ≤ s ∧ Represents A C := by
  rintro ⟨C, hC, hn, hs, hr⟩
  have hmem : ∀ r ∈ Promise.repRows n m, ∃ (u : Fin n) (v : Fin m), Promise.repRow n u v = r := by
    intro r hr'
    simpa [Promise.repRows] using hr'
  have hrow : ∀ r ∈ Promise.repRows n m, r < 2 ^ (n + m) := by
    intro r hr'
    obtain ⟨u, v, rfl⟩ := hmem r hr'
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [Promise.repRow_testBit u.2]
    have := u.2; have := v.2
    simp; omega
  have := promiseN1_lower (n + m) s g (Promise.repRows n m) hrow hU C hC hn (by
    intro r hr'
    obtain ⟨u, v, rfl⟩ := hmem r hr'
    rw [Promise.repRow_eq, hr, hg])
  omega

/-- The mask form: bit `m * u + v` of `M` says whether left `u` and right `v` are joined. -/
theorem repN1_lower_mask (n m M s : ℕ)
    (hU : ¬ FormulaSat (enc2 (n + m) s (Promise.gMask n m M) (Promise.repRows n m) ++
      fNot1 (n + m) s)) :
    ¬ ∃ C : Circuit, FanInTwo C ∧ AtMostOneNot C ∧ C.size ≤ s ∧
      Represents (fun (u : Fin n) (v : Fin m) => M.testBit (m * u + v)) C :=
  repN1_lower (n := n) (m := m) (fun u v => M.testBit (m * u + v)) s (Promise.gMask n m M)
    (fun u v => Promise.gMask_row (n := n) (m := m) M u v) hU

end PEqualNP.Library.LRAT.PromiseN1
