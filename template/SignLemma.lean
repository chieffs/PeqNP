import Mathlib
import PEqualNP.Defs.UniformTemplate

namespace OGMono

open PEqualNP.UniformTemplate

lemma testBit_maskOf_aux (l : List ℕ) (p : ℕ → Bool) (acc : ℕ) (t : ℕ) :
    (l.foldl (fun a s => if p s then a ||| (1 <<< s) else a) acc).testBit t =
      (acc.testBit t || (t ∈ l && p t)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases htx : t = x
      · subst htx; simp [hpx]
      · have hbf : (decide (x ≤ t) && (1 : ℕ).testBit (t - x)) = false := by
          by_cases hle : x ≤ t
          · have hne0 : t - x ≠ 0 := by omega
            have h0 : (1 : ℕ).testBit (t - x) = false := by
              have : 2 ≤ 2 ^ (t - x) := Nat.le_self_pow hne0 2
              exact Nat.testBit_lt_two_pow (by omega)
            simp [hle, h0]
          · simp [hle]
        simp [htx, hbf]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
      by_cases htx : t = x
      · subst htx; simp [hpxf]
      · simp [htx]

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [testBit_maskOf_aux]
  simp [List.mem_range]

/-! A rule list with no NOT rule is monotone in the edge mask: every relation only gains tuples
when edges are added. Its answer on the empty graph on 4 vertices therefore carries over to K4,
while threeCol separates them, so no such list decides three-colourability. -/

def Sub (a b : ℕ) : Prop := ∀ t, a.testBit t = true → b.testBit t = true
def Bnd (N a : ℕ) : Prop := ∀ t, N ≤ t → a.testBit t = false
def LSub (l l' : List ℕ) : Prop := ∀ i, Sub (getRel l i) (getRel l' i)
def LBnd (N : ℕ) (l : List ℕ) : Prop := ∀ i, Bnd N (getRel l i)

lemma sub_maskOf (N : ℕ) (p q : ℕ → Bool) (h : ∀ t, t < N → p t = true → q t = true) :
    Sub (maskOf N p) (maskOf N q) := by
  intro t ht
  rw [testBit_maskOf] at ht ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  exact ⟨ht.1, h t ht.1 ht.2⟩

lemma bnd_maskOf (N : ℕ) (p : ℕ → Bool) : Bnd N (maskOf N p) := by
  intro t ht
  rw [testBit_maskOf]
  simp [show ¬ t < N by omega]

lemma adj_mono {m m' : ℕ} (hm : Sub m m') (u v : ℕ) : adj m u v = true → adj m' u v = true := by
  unfold adj
  simp only [Bool.and_eq_true]
  exact fun ⟨h1, h2⟩ => ⟨h1, hm _ h2⟩

lemma getRel_snoc (l : List ℕ) (x i : ℕ) :
    getRel (l ++ [x]) i = if i - 1 < l.length then getRel l i else if i - 1 = l.length then x else 0 := by
  unfold getRel
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · rw [List.getD_append_right _ _ _ _ (by omega), h2, Nat.sub_self]; rfl
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_eq_default]
    simp; omega

lemma lsub_snoc {l l' : List ℕ} {x x' : ℕ} (hl : l.length = l'.length) (h : LSub l l') (hx : Sub x x') :
    LSub (l ++ [x]) (l' ++ [x']) := by
  intro i
  rw [getRel_snoc, getRel_snoc, ← hl]
  split_ifs
  · exact h i
  · exact hx
  · exact fun _ h => h

lemma lbnd_snoc {N : ℕ} {l : List ℕ} {x : ℕ} (h : LBnd N l) (hx : Bnd N x) : LBnd N (l ++ [x]) := by
  intro i
  rw [getRel_snoc]
  split_ifs
  · exact h i
  · exact hx
  · intro t _; simp

lemma eval_bnd (n r m : ℕ) {prv cur : List ℕ} (hp : LBnd (n ^ r) prv) (hc : LBnd (n ^ r) cur)
    (rl : Rule) : Bnd (n ^ r) (evalRule n r m prv cur rl) := by
  cases rl with
  | E a b => exact bnd_maskOf _ _
  | eq a b => exact bnd_maskOf _ _
  | lt a b => exact bnd_maskOf _ _
  | and i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_and, hc i t ht, Bool.false_and]
  | or i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_or, hc i t ht, hc k t ht, Bool.or_false]
  | ex a i => exact bnd_maskOf _ _
  | not i =>
    intro t ht
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hc i t ht]
    simp; omega
  | prev i => exact hp i

lemma getRel_zeros (l : List Rule) (i : ℕ) : getRel (l.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : (l.map fun _ => 0)[i - 1]? with
  | none => rfl
  | some v =>
    have hv := List.mem_of_getElem? h
    simp at hv
    exact hv.2

theorem threeCol_empty4 : threeCol 4 0 = true := by decide
theorem threeCol_K4 : threeCol 4 63 = false := by decide


/-! ## The sign lemma: a labelling of rules as monotone (Mon) or antitone (Anti) in the edge mask -/

def MonOK (Mon Anti : ℕ → Prop) : Rule → Prop
  | .E _ _ => True
  | .eq _ _ => True
  | .lt _ _ => True
  | .and i k => Mon i ∧ Mon k
  | .or i k => Mon i ∧ Mon k
  | .ex _ i => Mon i
  | .not i => Anti i
  | .prev i => Mon i

def AntiOK (Mon Anti : ℕ → Prop) : Rule → Prop
  | .E _ _ => False
  | .eq _ _ => True
  | .lt _ _ => True
  | .and i k => Anti i ∧ Anti k
  | .or i k => Anti i ∧ Anti k
  | .ex _ i => Anti i
  | .not i => Mon i
  | .prev i => Anti i

/-- the two relation lists (edge masks m ⊆ m') agree with the labelling -/
def Inv (N : ℕ) (Mon Anti : ℕ → Prop) (l l' : List ℕ) : Prop :=
  (∀ j, Mon j → Sub (getRel l j) (getRel l' j)) ∧ (∀ j, Anti j → Sub (getRel l' j) (getRel l j)) ∧
  LBnd N l ∧ LBnd N l'

lemma eval_mon (n r : ℕ) {m m' : ℕ} (hm : Sub m m') {Mon Anti : ℕ → Prop}
    {prv prv' cur cur' : List ℕ} (hp : Inv (n ^ r) Mon Anti prv prv') (hc : Inv (n ^ r) Mon Anti cur cur')
    (rl : Rule) (h : MonOK Mon Anti rl) :
    Sub (evalRule n r m prv cur rl) (evalRule n r m' prv' cur' rl) := by
  cases rl with
  | E a b => exact sub_maskOf _ _ _ fun t _ h => adj_mono hm _ _ h
  | eq a b => exact fun t h => h
  | lt a b => exact fun t h => h
  | and i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at ht ⊢
    exact ⟨hc.1 i h.1 t ht.1, hc.1 k h.2 t ht.2⟩
  | or i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inl (hc.1 i h.1 t ht)
    · exact Or.inr (hc.1 k h.2 t ht)
  | ex a i =>
    refine sub_maskOf _ _ _ fun t _ ht => ?_
    simp only [List.any_eq_true] at ht ⊢
    obtain ⟨v, hv, ht⟩ := ht
    exact ⟨v, hv, hc.1 i h _ ht⟩
  | not i =>
    intro t ht
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at ht ⊢
    have b1 := hc.2.2.1 i t
    have a1 := hc.2.1 i h t
    by_cases hN : t < n ^ r <;> cases h1 : (getRel cur i).testBit t <;>
      cases h2 : (getRel cur' i).testBit t <;> simp_all
  | prev i => exact hp.1 i h

lemma eval_anti (n r : ℕ) {m m' : ℕ} (hm : Sub m m') {Mon Anti : ℕ → Prop}
    {prv prv' cur cur' : List ℕ} (hp : Inv (n ^ r) Mon Anti prv prv') (hc : Inv (n ^ r) Mon Anti cur cur')
    (rl : Rule) (h : AntiOK Mon Anti rl) :
    Sub (evalRule n r m' prv' cur' rl) (evalRule n r m prv cur rl) := by
  cases rl with
  | E a b => exact absurd h id
  | eq a b => exact fun t h => h
  | lt a b => exact fun t h => h
  | and i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at ht ⊢
    exact ⟨hc.2.1 i h.1 t ht.1, hc.2.1 k h.2 t ht.2⟩
  | or i k =>
    intro t ht
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inl (hc.2.1 i h.1 t ht)
    · exact Or.inr (hc.2.1 k h.2 t ht)
  | ex a i =>
    refine sub_maskOf _ _ _ fun t _ ht => ?_
    simp only [List.any_eq_true] at ht ⊢
    obtain ⟨v, hv, ht⟩ := ht
    exact ⟨v, hv, hc.2.1 i h _ ht⟩
  | not i =>
    intro t ht
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at ht ⊢
    have b2 := hc.2.2.2 i t
    have a2 := hc.1 i h t
    by_cases hN : t < n ^ r <;> cases h1 : (getRel cur i).testBit t <;>
      cases h2 : (getRel cur' i).testBit t <;> simp_all
  | prev i => exact hp.2.1 i h

lemma fold_sign (n r : ℕ) {m m' : ℕ} (hm : Sub m m') {Mon Anti : ℕ → Prop} {prv prv' : List ℕ}
    (hp : Inv (n ^ r) Mon Anti prv prv') :
    ∀ (rules : List Rule) (cur cur' : List ℕ),
      (∀ q, q < rules.length → ∀ j, j - 1 = cur.length + q →
        (Mon j → MonOK Mon Anti (rules.getD q (.eq 1 1))) ∧ (Anti j → AntiOK Mon Anti (rules.getD q (.eq 1 1)))) →
      cur.length = cur'.length → Inv (n ^ r) Mon Anti cur cur' →
      Inv (n ^ r) Mon Anti (rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur)
        (rules.foldl (fun c rl => c ++ [evalRule n r m' prv' c rl]) cur') := by
  intro rules
  induction rules with
  | nil => intro cur cur' _ _ hc; exact hc
  | cons rl rest ih =>
    intro cur cur' hq hl hc
    simp only [List.foldl_cons]
    have hrl := fun j hj => hq 0 (by simp) j (by simpa using hj)
    refine ih _ _ (fun q hq' j hj => ?_) (by simp [hl]) ?_
    · have := hq (q + 1) (by simp; omega) j (by simp at hj ⊢; omega)
      simpa using this
    · refine ⟨fun j hj => ?_, fun j hj => ?_, lbnd_snoc hc.2.2.1 (eval_bnd n r m hp.2.2.1 hc.2.2.1 rl),
        lbnd_snoc hc.2.2.2 (eval_bnd n r m' hp.2.2.2 hc.2.2.2 rl)⟩
      · rw [getRel_snoc, getRel_snoc, ← hl]
        split_ifs with h1 h2
        · exact hc.1 j hj
        · exact eval_mon n r hm hp hc rl (by simpa using (hrl j h2).1 hj)
        · exact fun _ h => h
      · rw [getRel_snoc, getRel_snoc, ← hl]
        split_ifs with h1 h2
        · exact hc.2.1 j hj
        · exact eval_anti n r hm hp hc rl (by simpa using (hrl j h2).2 hj)
        · exact fun _ h => h

lemma inv_zeros (N : ℕ) (Mon Anti : ℕ → Prop) (rules : List Rule) :
    Inv N Mon Anti (rules.map fun _ => 0) (rules.map fun _ => 0) :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun i t _ => by rw [getRel_zeros]; simp,
    fun i t _ => by rw [getRel_zeros]; simp⟩

lemma iter_sign (n r : ℕ) {m m' : ℕ} (hm : Sub m m') {Mon Anti : ℕ → Prop} (rules : List Rule)
    (hcons : ∀ j, j - 1 < rules.length →
      (Mon j → MonOK Mon Anti (rules.getD (j - 1) (.eq 1 1))) ∧
      (Anti j → AntiOK Mon Anti (rules.getD (j - 1) (.eq 1 1)))) :
    ∀ k s s', Inv (n ^ r) Mon Anti s s' →
      Inv (n ^ r) Mon Anti (iter n r m rules k s) (iter n r m' rules k s') := by
  intro k
  induction k with
  | zero => intro s s' h; exact h
  | succ k ih =>
    intro s s' h
    refine ih _ _ (fold_sign n r hm h rules [] [] (fun q hq j hj => ?_) rfl
      ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun i t _ => by simp [getRel], fun i t _ => by simp [getRel]⟩)
    simp only [List.length_nil, zero_add] at hj
    have := hcons j (by omega)
    rw [hj] at this
    exact this

lemma answer_sign (n r : ℕ) {m m' : ℕ} (hm : Sub m m') {Mon Anti : ℕ → Prop} (rules : List Rule)
    (hcons : ∀ j, j - 1 < rules.length →
      (Mon j → MonOK Mon Anti (rules.getD (j - 1) (.eq 1 1))) ∧
      (Anti j → AntiOK Mon Anti (rules.getD (j - 1) (.eq 1 1))))
    (hlast : Mon rules.length) (h : answer n r m rules = true) : answer n r m' rules = true := by
  unfold answer at h ⊢
  simp only [beq_iff_eq] at h ⊢
  obtain ⟨h1, -, -, h2⟩ := iter_sign n r hm rules hcons (rules.length * n ^ r) _ _ (inv_zeros _ Mon Anti rules)
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < n ^ r
  · have := h1 rules.length hlast t (by rw [h, Nat.testBit_two_pow_sub_one]; simpa using ht)
    rw [this, Nat.testBit_two_pow_sub_one]; simpa using ht
  · rw [h2 rules.length t (by omega), Nat.testBit_two_pow_sub_one]; simpa using ht

/-- The sign lemma, edge-positive case: if the rules carry a labelling consistent with their
types (E monotone; eq, lt both; AND, OR, EXISTS, PREV inherit; NOT swaps) and the last rule is
labelled monotone, the list is wrong at n = 4 (empty graph versus K4). Lists with NOT are allowed. -/
theorem sign_main : ∀ (r : ℕ) (R : List Rule) (Mon Anti : ℕ → Prop),
    (∀ j, j - 1 < R.length →
      (Mon j → MonOK Mon Anti (R.getD (j - 1) (.eq 1 1))) ∧
      (Anti j → AntiOK Mon Anti (R.getD (j - 1) (.eq 1 1)))) →
    Mon R.length → ¬ (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, answer n r m R = threeCol n m) := by
  intro r R Mon Anti hcons hlast h
  have h1 := h 4 (by norm_num) 0
  have h2 := h 4 (by norm_num) 63
  rw [threeCol_empty4] at h1
  rw [threeCol_K4] at h2
  have := answer_sign 4 r (m := 0) (m' := 63) (fun t ht => by simp at ht) R hcons hlast h1
  rw [h2] at this
  exact Bool.false_ne_true this

end OGMono
