import Mathlib

/-!
# DEG4-REDUCE, gadget level: vertex splitting to maximum degree 4 preserving 3-colourability

Graph `G` is a symmetric relation on `ℕ` whose vertices are `v < n`.
Vertex `v` of `G` becomes `n` groups, one per possible neighbour `w < n` (no counting of neighbours,
so the construction is first-order with the order, as a fixed-width list needs):
  group `j` of `v` = `{s(v,j), m(v,j), s(v,j+1), x(v,j), y(v,j)}`,
  `x ~ y`, and `x`, `y` are both adjacent to the three vertices `s(v,j), m(v,j), s(v,j+1)`
  (so these three are forced to the one remaining colour: a `K2 ∨ 3·K1` forcing gadget),
  and the external edge `m(v,w) ~ m(w,v)` is present iff `G v w`.
Degrees: `s` ≤ 4, `m` ≤ 3, `x`,`y` = 4.
-/

namespace PEqualNP.Deg4Split

inductive Tag | s | m | x | y
  deriving DecidableEq

abbrev V := ℕ × ℕ × Tag

/-- one-directional edges of the split graph `G'` -/
inductive H (n : ℕ) (G : ℕ → ℕ → Prop) : V → V → Prop
  | sx {v i j : ℕ} : v < n → j < n → (i = j ∨ i = j + 1) → H n G (v, i, .s) (v, j, .x)
  | sy {v i j : ℕ} : v < n → j < n → (i = j ∨ i = j + 1) → H n G (v, i, .s) (v, j, .y)
  | mx {v j : ℕ} : v < n → j < n → H n G (v, j, .m) (v, j, .x)
  | my {v j : ℕ} : v < n → j < n → H n G (v, j, .m) (v, j, .y)
  | xy {v j : ℕ} : v < n → j < n → H n G (v, j, .x) (v, j, .y)
  | mm {v w : ℕ} : G v w → v < n → w < n → H n G (v, w, .m) (w, v, .m)

/-- the split graph `G'` (symmetric closure) -/
def A (n : ℕ) (G : ℕ → ℕ → Prop) (a b : V) : Prop := H n G a b ∨ H n G b a

theorem A_symm {n G a b} (h : A n G a b) : A n G b a := h.symm

/-! ### colourability preservation -/

theorem fin3_aux (z : Fin 3) : z ≠ z + 1 ∧ z ≠ z + 2 ∧ z + 1 ≠ z + 2 := by
  revert z; decide

theorem col_forward {n : ℕ} {G : ℕ → ℕ → Prop} (c : ℕ → Fin 3)
    (hc : ∀ v w, G v w → c v ≠ c w) :
    ∃ c' : V → Fin 3, ∀ a b, A n G a b → c' a ≠ c' b := by
  refine ⟨fun a => match a.2.2 with
    | .s => c a.1 | .m => c a.1 | .x => c a.1 + 1 | .y => c a.1 + 2, ?_⟩
  have key : ∀ a b, H n G a b → (fun a : V => match a.2.2 with
    | .s => c a.1 | .m => c a.1 | .x => c a.1 + 1 | .y => c a.1 + 2) a ≠
      (fun a : V => match a.2.2 with
    | .s => c a.1 | .m => c a.1 | .x => c a.1 + 1 | .y => c a.1 + 2) b := by
    intro a b h
    cases h with
    | sx _ _ _ => exact (fin3_aux _).1
    | sy _ _ _ => exact (fin3_aux _).2.1
    | mx _ _ => exact (fin3_aux _).1
    | my _ _ => exact (fin3_aux _).2.1
    | xy _ _ => exact (fin3_aux _).2.2
    | mm hG _ _ => exact hc _ _ ‹_›
  intro a b h
  rcases h with h | h
  · exact key a b h
  · exact (key b a h).symm

/-- three distinct-colour fact: two distinct colours `a ≠ b` leave one colour for `p`, `q` -/
theorem fin3_eq {a b p q : Fin 3} (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a)
    (hqb : q ≠ b) : p = q := by
  revert a b p q; decide

theorem col_backward {n : ℕ} {G : ℕ → ℕ → Prop} (c' : V → Fin 3)
    (hc : ∀ a b, A n G a b → c' a ≠ c' b) :
    ∃ c : ℕ → Fin 3, ∀ v w, G v w → v < n → w < n → c v ≠ c w := by
  refine ⟨fun v => c' (v, 0, .s), ?_⟩
  -- one group forces `s_j = m_j = s_{j+1}`
  have grp : ∀ v j, v < n → j < n →
      c' (v, j, .s) = c' (v, j, .m) ∧ c' (v, j, .s) = c' (v, j + 1, .s) := by
    intro v j hv hj
    have hxy : c' (v, j, .x) ≠ c' (v, j, .y) := hc _ _ (Or.inl (H.xy hv hj))
    have sx : ∀ i, (i = j ∨ i = j + 1) → c' (v, i, .s) ≠ c' (v, j, .x) :=
      fun i hi => hc _ _ (Or.inl (H.sx hv hj hi))
    have sy : ∀ i, (i = j ∨ i = j + 1) → c' (v, i, .s) ≠ c' (v, j, .y) :=
      fun i hi => hc _ _ (Or.inl (H.sy hv hj hi))
    have mx : c' (v, j, .m) ≠ c' (v, j, .x) := hc _ _ (Or.inl (H.mx hv hj))
    have my : c' (v, j, .m) ≠ c' (v, j, .y) := hc _ _ (Or.inl (H.my hv hj))
    exact ⟨fin3_eq hxy (sx j (Or.inl rfl)) (sy j (Or.inl rfl)) mx my,
      fin3_eq hxy (sx j (Or.inl rfl)) (sy j (Or.inl rfl))
        (sx (j + 1) (Or.inr rfl)) (sy (j + 1) (Or.inr rfl))⟩
  have chain : ∀ v, v < n → ∀ i, i ≤ n → c' (v, i, .s) = c' (v, 0, .s) := by
    intro v hv i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [← (grp v i hv (by omega)).2]; exact ih (by omega)
  intro v w hG hv hw
  have e1 : c' (v, 0, .s) = c' (v, w, .m) := by
    rw [← chain v hv w hw.le]; exact (grp v w hv hw).1
  have e2 : c' (w, 0, .s) = c' (w, v, .m) := by
    rw [← chain w hw v hv.le]; exact (grp w v hw hv).1
  show c' (v, 0, .s) ≠ c' (w, 0, .s)
  rw [e1, e2]
  exact hc _ _ (Or.inl (H.mm hG hv hw))

theorem colourable_iff {n : ℕ} {G : ℕ → ℕ → Prop} (hG : ∀ v w, G v w → v < n ∧ w < n) :
    (∃ c' : V → Fin 3, ∀ a b, A n G a b → c' a ≠ c' b) ↔
      ∃ c : ℕ → Fin 3, ∀ v w, G v w → c v ≠ c w := by
  constructor
  · intro ⟨c', h⟩
    obtain ⟨c, hc⟩ := col_backward (G := G) c' h
    exact ⟨c, fun v w hvw => hc v w hvw (hG v w hvw).1 (hG v w hvw).2⟩
  · intro ⟨c, h⟩
    exact col_forward c h

/-! ### maximum degree ≤ 4 -/

theorem degree_le_four (n : ℕ) (G : ℕ → ℕ → Prop) (a : V) :
    ∃ S : Finset V, S.card ≤ 4 ∧ ∀ b, A n G a b → b ∈ S := by
  classical
  obtain ⟨v, j, t⟩ := a
  cases t with
  | s =>
    refine ⟨{(v, j, .x), (v, j, .y), (v, j - 1, .x), (v, j - 1, .y)}, ?_, ?_⟩
    · exact (Finset.card_le_four)
    · intro b hb
      rcases hb with h | h
      · cases h with
        | @sx _ _ j' _ _ hi =>
          rcases hi with h | h
          · subst h; simp
          · have : j' = j - 1 := by omega
            subst this; simp
        | @sy _ _ j' _ _ hi =>
          rcases hi with h | h
          · subst h; simp
          · have : j' = j - 1 := by omega
            subst this; simp
      · cases h
  | m =>
    refine ⟨{(v, j, .x), (v, j, .y), (j, v, .m)}, ?_, ?_⟩
    · exact (Finset.card_le_three)
        |>.trans (by norm_num)
    · intro b hb
      rcases hb with h | h
      · cases h <;> simp
      · cases h <;> simp
  | x =>
    refine ⟨{(v, j, .s), (v, j + 1, .s), (v, j, .m), (v, j, .y)}, ?_, ?_⟩
    · exact (Finset.card_le_four)
    · intro b hb
      rcases hb with h | h
      · cases h; simp
      · cases h with
        | sx _ _ hi => rcases hi with rfl | rfl <;> simp
        | mx => simp
  | y =>
    refine ⟨{(v, j, .s), (v, j + 1, .s), (v, j, .m), (v, j, .x)}, ?_, ?_⟩
    · exact (Finset.card_le_four)
    · intro b hb
      rcases hb with h | h
      · cases h
      · cases h with
        | sy _ _ hi => rcases hi with rfl | rfl <;> simp
        | my => simp
        | xy => simp

end PEqualNP.Deg4Split

#print axioms PEqualNP.Deg4Split.colourable_iff
#print axioms PEqualNP.Deg4Split.degree_le_four
