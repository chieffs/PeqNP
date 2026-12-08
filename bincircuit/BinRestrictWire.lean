import PEqualNP.Scratch.BinRestrictConst

/-!
# WIRE-PROP on `BinaryCircuit`: substitution of an input by an earlier wire

Proposal by luizpersechini (hub question 91cba70c2630, case 3 of the Blum step following
Wegener, *The Complexity of Boolean Functions*, Thm 5.5). Only the opening of the proposal text
was visible ("for all n, C, i : Fin n, w : Nat, e : Bool, K : Finset (Fin C.gates.length),
s : Nat, with p x = Function.update x i (e != (C.wires (List.ofFn x)).getD w false) and g x
..."); the hypotheses below are the reconstruction: `w` is a wire other than input `i`, every
gate reading wire `i` comes after `w` (so `w` does not depend on `x i`), and every gate of `K`
comes after `w`. Same engine as CONST-PROP (`PEqualNP.Scratch.BinRestrict`).
-/

namespace PEqualNP.MetaComplexity.BinRestrict

open PEqualNP.MetaComplexity

/-- A wire computed before any reader of input `i` does not depend on `x i`. -/
theorem wire_indep (n : ℕ) (gs : List BinaryGate) (i : Fin n) (w : ℕ)
    (hno : ∀ j (hj : j < gs.length), n + j ≤ w → gs[j].left ≠ i.val ∧ gs[j].right ≠ i.val)
    (x : Fin n → Bool) (b : Bool) :
    ∀ u ≤ w, u ≠ i.val → (wl gs (List.ofFn (Function.update x i b))).getD u false =
      (wl gs (List.ofFn x)).getD u false := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro huw hui
  by_cases hun : u < n
  · rw [wl_input _ _ _ (by simpa using hun), wl_input _ _ _ (by simpa using hun),
      getD_ofFn _ _ hun, getD_ofFn _ _ hun, Function.update_of_ne (fun h => hui (by rw [← h]))]
  by_cases hum : u < n + gs.length
  · obtain ⟨j, rfl⟩ : ∃ j, u = n + j := ⟨u - n, by omega⟩
    have hj : j < gs.length := by omega
    have h1 := wl_gate gs (List.ofFn (Function.update x i b)) j hj
    have h2 := wl_gate gs (List.ofFn x) j hj
    simp only [List.length_ofFn] at h1 h2
    rw [h1, h2]
    obtain ⟨hl, hr⟩ := hno j hj huw
    have key : ∀ a, a ≠ i.val → rd gs (List.ofFn (Function.update x i b)) j a =
        rd gs (List.ofFn x) j a := by
      intro a ha
      unfold rd; simp only [List.length_ofFn]
      split_ifs with h
      · exact ih a h (by omega) ha
      · rfl
    rw [key _ hl, key _ hr]
  · rw [wl_out _ _ _ (by simp; omega), wl_out _ _ _ (by simp; omega)]

/-- **WIRE-PROP** (statement after luizpersechini, hub question 91cba70c2630; see header). -/
theorem wire_prop (n : ℕ) (C : BinaryCircuit) (i : Fin n) (w : ℕ) (e : Bool)
    (K : Finset (Fin C.gates.length)) (s : ℕ)
    (hwi : w ≠ i.val) (hwm : w < n + C.gates.length)
    (hrd : ∀ j : Fin C.gates.length,
      (C.gates[j].left = i.val ∨ C.gates[j].right = i.val) → w < n + j)
    (hKw : ∀ j ∈ K, w < n + j)
    (hnc : ∃ x y : Fin n → Bool,
      C.eval (List.ofFn (Function.update x i (e != (C.wires (List.ofFn x)).getD w false))) ≠
      C.eval (List.ofFn (Function.update y i (e != (C.wires (List.ofFn y)).getD w false))))
    (hlit : ∀ k : Fin n, (∃ x : Fin n → Bool,
        C.eval (List.ofFn (Function.update x i (e != (C.wires (List.ofFn x)).getD w false))) ≠
          x k) ∧
      (∃ x : Fin n → Bool,
        C.eval (List.ofFn (Function.update x i (e != (C.wires (List.ofFn x)).getD w false))) ≠
          !x k))
    (hK : ∀ j ∈ K, (∃ b : Bool, ∀ x : Fin n → Bool,
        (C.wires (List.ofFn (Function.update x i (e != (C.wires (List.ofFn x)).getD w false)))).getD
          (n + j) false = b) ∨
      ∃ t < n + j, ∃ e' : Bool, ∀ x : Fin n → Bool,
        (C.wires (List.ofFn (Function.update x i (e != (C.wires (List.ofFn x)).getD w false)))).getD
          (n + j) false =
        (e' != (C.wires (List.ofFn
          (Function.update x i (e != (C.wires (List.ofFn x)).getD w false)))).getD t false))
    (hs : C.size ≤ s + K.card) :
    HasBinarySize n
      (fun x => C.eval (List.ofFn (Function.update x i (e != (C.wires (List.ofFn x)).getD w false))))
      s := by
  classical
  let ρ : (Fin n → Bool) → (Fin n → Bool) :=
    fun x => Function.update x i (e != (C.wires (List.ofFn x)).getD w false)
  let Kn : Finset ℕ := K.map Fin.valEmbedding
  let keep : ℕ → Bool := fun u => if u < n then decide (u ≠ i.val) else decide (u - n ∉ Kn)
  let W : (Fin n → Bool) → ℕ → Bool := fun x u => (C.wires (List.ofFn (ρ x))).getD u false
  have hkg : ∀ j, keep (n + j) = decide (j ∉ Kn) := by intro j; simp [keep]
  have hKn : ∀ j, j ∈ Kn ↔ ∃ h : j < C.gates.length, (⟨j, h⟩ : Fin C.gates.length) ∈ K := by
    intro j; simp only [Kn, Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨h, hj⟩; exact ⟨_, hj, rfl⟩
  have hWin : ∀ x u (hu : u < n), W x u = ρ x ⟨u, hu⟩ := by
    intro x u hu
    simp only [W, wires_eq]
    rw [wl_input _ _ _ (by simpa using hu), getD_ofFn _ _ hu]
  have hkw : keep w = true := by
    by_cases hwn : w < n
    · simp [keep, hwn, hwi]
    · have : w - n ∉ Kn := by
        rw [hKn]; rintro ⟨h, hj⟩; have := hKw _ hj; simp at this; omega
      simp [keep, hwn, this]
  have hWw : ∀ x, W x w = (C.wires (List.ofFn x)).getD w false := by
    intro x
    exact wire_indep n C.gates i w (fun j hj hjw => ⟨fun h => by
        have := hrd ⟨j, hj⟩ (Or.inl h); simp at this; omega, fun h => by
        have := hrd ⟨j, hj⟩ (Or.inr h); simp at this; omega⟩) x _ w le_rfl hwi
  have rep : ∀ u, ∃ (φ : Bool → Bool) (v : ℕ), u < n + C.gates.length →
      (∀ x, W x u = φ (W x v)) ∧
      ((∃ b, ∀ p, φ p = b) ∨ ((∃ e, ∀ p, φ p = (e ^^ p)) ∧ keep v = true ∧
        (if u = i.val then v = w else v ≤ u))) ∧
      (keep u = true → φ = id ∧ v = u) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
    by_cases hk : keep u = true
    · have hui : u ≠ i.val := by
        intro h; subst h; simp [keep] at hk
      exact ⟨id, u, fun _ => ⟨fun _ => rfl,
        Or.inr ⟨⟨false, fun p => by simp⟩, hk, by simp [hui]⟩, fun _ => ⟨rfl, rfl⟩⟩⟩
    by_cases hun : u < n
    · have hui : u = i.val := by simpa [keep, hun] using hk
      refine ⟨fun p => e ^^ p, w, fun _ => ⟨fun x => ?_,
        Or.inr ⟨⟨e, fun _ => rfl⟩, hkw, by simp [hui]⟩, fun h => absurd h hk⟩⟩
      rw [hWin x u hun, hWw x]
      have : (⟨u, hun⟩ : Fin n) = i := Fin.ext hui
      simp only [ρ, this, Function.update_self]
    by_cases hum : u < n + C.gates.length
    · obtain ⟨j, rfl⟩ : ∃ j, u = n + j := ⟨u - n, by omega⟩
      have hjK : j ∈ Kn := by simpa [hkg] using hk
      obtain ⟨hj, hjK⟩ := (hKn j).1 hjK
      have hwj := hKw _ hjK
      rcases hK _ hjK with ⟨b, hb⟩ | ⟨t, ht, e', he⟩
      · exact ⟨fun _ => b, 0, fun _ => ⟨fun x => hb x, Or.inl ⟨b, fun _ => rfl⟩,
          fun h => absurd h hk⟩⟩
      · obtain ⟨φ, v, hφ⟩ := ih t ht
        obtain ⟨hsem, hstr, -⟩ := hφ (by simp at ht; omega)
        refine ⟨fun p => e' != φ p, v, fun _ => ⟨fun x => ?_, ?_, fun h => absurd h hk⟩⟩
        · show W x (n + j) = (e' != φ (W x v))
          rw [← hsem x]; exact he x
        · rcases hstr with ⟨b, hb⟩ | ⟨⟨e'', he''⟩, hk', hv⟩
          · exact Or.inl ⟨e' != b, fun p => by simp only [hb]⟩
          · refine Or.inr ⟨⟨e' ^^ e'', fun p => ?_⟩, hk', ?_⟩
            · simp only [he'']; cases e' <;> cases e'' <;> cases p <;> rfl
            · have hni : n + j ≠ i.val := by omega
              simp only [hni, if_false]
              simp at ht hwj
              split_ifs at hv <;> omega
    · exact ⟨id, u, fun h => absurd h hum⟩
  choose F V hFV using rep
  have hVlt : ∀ u, u < n + C.gates.length → keep (V u) = true →
      (if u = i.val then V u = w else V u ≤ u) → V u < n + C.gates.length := by
    intro u hu _ h; split_ifs at h <;> omega
  let out := C.output
  let pol : ℕ → Bool := fun u => decide (n ≤ u ∧ u = V out) && F out false
  have hpol : ∀ u < n, pol u = false := by
    intro u hu; simp [pol]; omega
  have hread : ∀ j (hj : j < C.gates.length), keep (n + j) = true → ∀ a,
      (a = C.gates[j].left ∨ a = C.gates[j].right) → a < n + j →
        (keep (V a) = true ∧ V a < n + j) ∨ ∀ p q, F a p = F a q := by
    intro j hj _ a hal ha
    obtain ⟨-, hstr, -⟩ := hFV a (by omega)
    rcases hstr with ⟨b, hb⟩ | ⟨-, hk, hv⟩
    · exact Or.inr fun p q => by rw [hb, hb]
    · refine Or.inl ⟨hk, ?_⟩
      split_ifs at hv with hai
      · have := hrd ⟨j, hj⟩ (by rcases hal with h | h; exacts [Or.inl (h.symm.trans hai), Or.inr (h.symm.trans hai)])
        simp at this; omega
      · omega
  have hout' : out < n + C.gates.length → (∀ b, F out b = false) ∨
      ((∀ b, F out b = (pol (V out) ^^ b)) ∧ keep (V out) = true ∧
        V out < n + C.gates.length) := by
    intro ho
    obtain ⟨hsem, hstr, -⟩ := hFV out ho
    obtain ⟨x₀, y₀, hne⟩ := hnc
    rcases hstr with ⟨b, hb⟩ | ⟨⟨e₁, he₁⟩, hk, hv⟩
    · exfalso; apply hne
      have h1 := hsem x₀; have h2 := hsem y₀
      rw [hb] at h1 h2
      show W x₀ out = W y₀ out
      rw [h1, h2]
    · by_cases hvn : V out < n
      · exfalso
        have hvi : V out ≠ i.val := by simpa [keep, hvn] using hk
        have hg : ∀ x, C.eval (List.ofFn (ρ x)) = (e₁ ^^ x ⟨V out, hvn⟩) := by
          intro x
          have h1 := hsem x
          rw [hWin x _ hvn, he₁] at h1
          simp only [ρ, Function.update_of_ne (fun h : (⟨V out, hvn⟩ : Fin n) = i =>
            hvi (by rw [← h]))] at h1
          exact h1
        obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hlit ⟨V out, hvn⟩
        cases e₁
        · exact hx₁ (by rw [show C.eval _ = _ from hg x₁]; simp)
        · exact hx₂ (by rw [show C.eval _ = _ from hg x₂]; simp)
      · refine Or.inr ⟨fun b => ?_, hk, hVlt out ho hk hv⟩
        have : pol (V out) = e₁ := by
          simp only [pol, he₁]; simp; omega
        rw [this, he₁]
  refine ⟨⟨ngates n C.gates keep pol F V, nout n C.gates keep pol F V out⟩, ?_, fun x => ?_⟩
  · show (ngates n C.gates keep pol F V).length ≤ s
    rw [ngates_length]
    have hsub : Kn ⊆ Finset.range C.gates.length := by
      intro j hj; obtain ⟨h, -⟩ := (hKn j).1 hj; exact Finset.mem_range.2 h
    have h1 := filter_compl_len C.gates.length Kn hsub
    have h2 : Kn.card = K.card := Finset.card_map _
    have h3 : cnt n keep C.gates.length =
        ((List.range C.gates.length).filter (fun j => decide (j ∉ Kn))).length := by
      unfold cnt; congr 1; exact List.filter_congr (fun j _ => hkg j)
    unfold BinaryCircuit.size at hs
    omega
  · have := compress_eval n C.gates keep pol F V hpol hread out hout' (List.ofFn (ρ x))
      (List.ofFn x) (by simp) (by simp) ?_ ?_
    · exact this
    · intro u hu hk
      have hui : u ≠ i.val := by simpa [keep, hu] using hk
      rw [getD_ofFn _ _ hu, getD_ofFn _ _ hu]
      simp only [ρ, Function.update_of_ne (fun h : (⟨u, hu⟩ : Fin n) = i => hui (by rw [← h]))]
    · intro u hu; exact (hFV u hu).1 x

end PEqualNP.MetaComplexity.BinRestrict
