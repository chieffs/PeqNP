import PEqualNP.Scratch.BinRestrict

/-!
# CONST-PROP and the one-gate drop, on `BinaryCircuit`

Statement of `const_prop`: proposal by luizpersechini (hub question 9c5f8983b446, adopted by
lead-not-equal), transcribed verbatim. It extends L_meta_397 (K = the readers of wire i).
Proof: the compression engine of `PEqualNP.Scratch.BinRestrict` (every dropped gate resolves,
by strong induction along its copy chain, to a constant or a possibly negated kept wire).
-/

namespace PEqualNP.MetaComplexity.BinRestrict

open PEqualNP.MetaComplexity

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

/-- The number of gates outside a set `Kn ⊆ range m` is `m - Kn.card`. -/
theorem filter_compl_len (m : ℕ) (Kn : Finset ℕ) (hKn : Kn ⊆ Finset.range m) :
    ((List.range m).filter (fun j => decide (j ∉ Kn))).length + Kn.card = m := by
  have hl := List.length_eq_length_filter_add (l := List.range m) (fun j => decide (j ∉ Kn))
  rw [List.length_range] at hl
  suffices hc : ((List.range m).filter (fun j => !decide (j ∉ Kn))).length = Kn.card by omega
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
    not_not]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.1 (hKn h), h⟩⟩

theorem HasBinarySize.mono {n : ℕ} {g : (Fin n → Bool) → Bool} {s t : ℕ}
    (h : HasBinarySize n g s) (hst : s ≤ t) : HasBinarySize n g t := by
  obtain ⟨C, hC, hg⟩ := h
  exact ⟨C, hC.trans hst, hg⟩

/-- **Restriction and gate-set elimination.** Restrict the inputs by `ρ` (the inputs in `Z`
become constants, the others pass through), and let every gate in `K` compute, on restricted
inputs, a constant or a possibly negated copy of an earlier wire. If the restricted function is
neither constant nor a literal, or the output wire is neither in `Z` nor in `K`, then it has a
circuit with `C.size - K.card` gates. -/
theorem restrict_drop (n : ℕ) (C : BinaryCircuit) (ρ : (Fin n → Bool) → (Fin n → Bool))
    (Z : Finset (Fin n)) (hZ : ∀ k ∈ Z, ∃ b : Bool, ∀ x, ρ x k = b)
    (hρ : ∀ k ∉ Z, ∀ x, ρ x k = x k)
    (K : Finset (Fin C.gates.length))
    (hK : ∀ j ∈ K, (∃ b : Bool, ∀ x : Fin n → Bool,
        (C.wires (List.ofFn (ρ x))).getD (n + j) false = b) ∨
      ∃ t < n + j, ∃ e : Bool, ∀ x : Fin n → Bool,
        (C.wires (List.ofFn (ρ x))).getD (n + j) false =
          (e != (C.wires (List.ofFn (ρ x))).getD t false))
    (hout : ((∃ x y : Fin n → Bool, C.eval (List.ofFn (ρ x)) ≠ C.eval (List.ofFn (ρ y))) ∧
        ∀ k : Fin n, (∃ x : Fin n → Bool, C.eval (List.ofFn (ρ x)) ≠ x k) ∧
          (∃ x : Fin n → Bool, C.eval (List.ofFn (ρ x)) ≠ !x k)) ∨
      ((∀ k ∈ Z, C.output ≠ k.val) ∧ ∀ j ∈ K, C.output ≠ n + j.val)) :
    HasBinarySize n (fun x => C.eval (List.ofFn (ρ x))) (C.size - K.card) := by
  classical
  let Kn : Finset ℕ := K.map Fin.valEmbedding
  let Zn : Finset ℕ := Z.map Fin.valEmbedding
  let keep : ℕ → Bool := fun u => if u < n then decide (u ∉ Zn) else decide (u - n ∉ Kn)
  let W : (Fin n → Bool) → ℕ → Bool := fun x u => (C.wires (List.ofFn (ρ x))).getD u false
  have hkg : ∀ j, keep (n + j) = decide (j ∉ Kn) := by intro j; simp [keep]
  have hKn : ∀ j, j ∈ Kn ↔ ∃ h : j < C.gates.length, (⟨j, h⟩ : Fin C.gates.length) ∈ K := by
    intro j; simp only [Kn, Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨h, hj⟩; exact ⟨_, hj, rfl⟩
  have hZn : ∀ u (hu : u < n), u ∈ Zn ↔ (⟨u, hu⟩ : Fin n) ∈ Z := by
    intro u hu; simp only [Zn, Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro h; exact ⟨_, h, rfl⟩
  have hWin : ∀ x u (hu : u < n), W x u = ρ x ⟨u, hu⟩ := by
    intro x u hu
    simp only [W, wires_eq]
    rw [wl_input _ _ _ (by simpa using hu), getD_ofFn _ _ hu]
  -- every wire resolves to a constant or a possibly negated kept wire not after it
  have rep : ∀ u, ∃ (φ : Bool → Bool) (v : ℕ), u < n + C.gates.length →
      (∀ x, W x u = φ (W x v)) ∧
      ((∃ b, ∀ p, φ p = b) ∨ ((∃ e, ∀ p, φ p = (e ^^ p)) ∧ keep v = true ∧ v ≤ u)) ∧
      (keep u = true → φ = id ∧ v = u) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
    by_cases hk : keep u = true
    · exact ⟨id, u, fun _ => ⟨fun _ => rfl,
        Or.inr ⟨⟨false, fun p => by simp⟩, hk, le_rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩
    by_cases hun : u < n
    · have hz : (⟨u, hun⟩ : Fin n) ∈ Z := by
        have : u ∈ Zn := by simpa [keep, hun] using hk
        exact (hZn u hun).1 this
      obtain ⟨b, hb⟩ := hZ _ hz
      exact ⟨fun _ => b, 0, fun _ => ⟨fun x => by rw [hWin x u hun, hb],
        Or.inl ⟨b, fun _ => rfl⟩, fun h => absurd h hk⟩⟩
    by_cases hum : u < n + C.gates.length
    · obtain ⟨j, rfl⟩ : ∃ j, u = n + j := ⟨u - n, by omega⟩
      have hjK : j ∈ Kn := by simpa [hkg] using hk
      obtain ⟨hj, hjK⟩ := (hKn j).1 hjK
      rcases hK _ hjK with ⟨b, hb⟩ | ⟨t, ht, e, he⟩
      · exact ⟨fun _ => b, 0, fun _ => ⟨fun x => hb x, Or.inl ⟨b, fun _ => rfl⟩,
          fun h => absurd h hk⟩⟩
      · obtain ⟨φ, v, hφ⟩ := ih t ht
        obtain ⟨hsem, hstr, -⟩ := hφ (by omega)
        refine ⟨fun p => e != φ p, v, fun _ => ⟨fun x => ?_, ?_, fun h => absurd h hk⟩⟩
        · show W x (n + j) = (e != φ (W x v))
          rw [← hsem x]; exact he x
        · rcases hstr with ⟨b, hb⟩ | ⟨⟨e', he'⟩, hk', hv⟩
          · exact Or.inl ⟨e != b, fun p => by simp only [hb]⟩
          · refine Or.inr ⟨⟨e ^^ e', fun p => ?_⟩, hk', (lt_of_le_of_lt hv ht).le⟩
            simp only [he']; cases e <;> cases e' <;> cases p <;> rfl
    · exact ⟨id, u, fun h => absurd h hum⟩
  choose F V hFV using rep
  let out := C.output
  let pol : ℕ → Bool := fun u => decide (n ≤ u ∧ u = V out) && F out false
  have hpol : ∀ u < n, pol u = false := by
    intro u hu; simp [pol]; omega
  have hread : ∀ j (hj : j < C.gates.length), keep (n + j) = true → ∀ a,
      (a = C.gates[j].left ∨ a = C.gates[j].right) → a < n + j →
        (keep (V a) = true ∧ V a < n + j) ∨ ∀ p q, F a p = F a q := by
    intro j hj _ a _ ha
    obtain ⟨-, hstr, -⟩ := hFV a (by omega)
    rcases hstr with ⟨b, hb⟩ | ⟨-, hk, hv⟩
    · exact Or.inr fun p q => by rw [hb, hb]
    · exact Or.inl ⟨hk, by omega⟩
  have hout' : out < n + C.gates.length → (∀ b, F out b = false) ∨
      ((∀ b, F out b = (pol (V out) ^^ b)) ∧ keep (V out) = true ∧
        V out < n + C.gates.length) := by
    intro ho
    obtain ⟨hsem, hstr, hid⟩ := hFV out ho
    rcases hout with ⟨⟨x₀, y₀, hne⟩, hlit⟩ | ⟨hoZ, hoK⟩
    · rcases hstr with ⟨b, hb⟩ | ⟨⟨e, he⟩, hk, hv⟩
      · exfalso; apply hne
        have h1 := hsem x₀; have h2 := hsem y₀
        rw [hb] at h1 h2
        show W x₀ out = W y₀ out
        rw [h1, h2]
      · by_cases hvn : V out < n
        · exfalso
          have hvZ : (⟨V out, hvn⟩ : Fin n) ∉ Z := by
            intro hz; have := (hZn _ hvn).2 hz; simp [keep, hvn, this] at hk
          have hg : ∀ x, C.eval (List.ofFn (ρ x)) = (e ^^ x ⟨V out, hvn⟩) := by
            intro x
            have h1 := hsem x
            rw [hWin x _ hvn, hρ _ hvZ, he] at h1
            exact h1
          obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hlit ⟨V out, hvn⟩
          cases e
          · exact hx₁ (by rw [hg]; simp)
          · exact hx₂ (by rw [hg]; simp)
        · refine Or.inr ⟨fun b => ?_, hk, by omega⟩
          have : pol (V out) = e := by
            simp only [pol, he]; simp; omega
          rw [this, he]
    · have hk : keep out = true := by
        by_cases hon : out < n
        · have : out ∉ Zn := by
            rw [hZn _ hon]; intro hz; exact hoZ _ hz rfl
          simp [keep, hon, this]
        · have : out - n ∉ Kn := by
            rw [hKn]; rintro ⟨h, hj⟩; exact hoK _ hj (by simp; omega)
          simp [keep, hon, this]
      obtain ⟨hφ, hv⟩ := hid hk
      refine Or.inr ⟨fun b => ?_, by rw [hv]; exact hk, by omega⟩
      have : pol (V out) = false := by simp [pol, hφ]
      rw [this, hφ]; simp
  refine ⟨⟨ngates n C.gates keep pol F V, nout n C.gates keep pol F V out⟩, ?_, fun x => ?_⟩
  · show (ngates n C.gates keep pol F V).length ≤ C.gates.length - K.card
    rw [ngates_length]
    have hsub : Kn ⊆ Finset.range C.gates.length := by
      intro j hj; obtain ⟨h, -⟩ := (hKn j).1 hj; exact Finset.mem_range.2 h
    have h1 := filter_compl_len C.gates.length Kn hsub
    have h2 : Kn.card = K.card := Finset.card_map _
    have h3 : cnt n keep C.gates.length = ((List.range C.gates.length).filter (fun j => decide (j ∉ Kn))).length := by
      unfold cnt; congr 1; exact List.filter_congr (fun j _ => hkg j)
    omega
  · have := compress_eval n C.gates keep pol F V hpol hread out hout' (List.ofFn (ρ x))
      (List.ofFn x) (by simp) (by simp) ?_ ?_
    · exact this
    · intro u hu hk
      have hz : (⟨u, hu⟩ : Fin n) ∉ Z := by
        intro hz; have := (hZn _ hu).2 hz; simp [keep, hu, this] at hk
      rw [getD_ofFn _ _ hu, getD_ofFn _ _ hu, hρ _ hz]
    · intro u hu; exact (hFV u hu).1 x

/-- **CONST-PROP** (statement: luizpersechini, hub question 9c5f8983b446, verbatim). -/
theorem const_prop (n : ℕ) (C : BinaryCircuit) (i : Fin n) (c : Bool)
    (K : Finset (Fin C.gates.length)) (s : ℕ)
    (hnc : ∃ x y : Fin n → Bool, C.eval (List.ofFn (Function.update x i c)) ≠
      C.eval (List.ofFn (Function.update y i c)))
    (hlit : ∀ k : Fin n, (∃ x : Fin n → Bool, C.eval (List.ofFn (Function.update x i c)) ≠ x k) ∧
      (∃ x : Fin n → Bool, C.eval (List.ofFn (Function.update x i c)) ≠ !x k))
    (hK : ∀ j ∈ K, (∃ b : Bool, ∀ x : Fin n → Bool,
        (C.wires (List.ofFn (Function.update x i c))).getD (n + j) false = b) ∨
      ∃ t < n + j, ∃ e : Bool, ∀ x : Fin n → Bool,
        (C.wires (List.ofFn (Function.update x i c))).getD (n + j) false =
          (e != (C.wires (List.ofFn (Function.update x i c))).getD t false))
    (hs : C.size ≤ s + K.card) :
    HasBinarySize n (fun x => C.eval (List.ofFn (Function.update x i c))) s := by
  refine HasBinarySize.mono (restrict_drop n C (fun x => Function.update x i c) {i} ?_ ?_ K hK
    (Or.inl ⟨hnc, hlit⟩)) ?_
  · intro k hk; rw [Finset.mem_singleton] at hk; subst hk; exact ⟨c, fun x => by simp⟩
  · intro k hk x; rw [Finset.mem_singleton] at hk; simp [hk]
  · unfold BinaryCircuit.size at hs ⊢; omega

/-- **One-gate drop.** If gate `j` computes a constant or a possibly negated copy of an earlier
wire, and is not the output, the function of `C` has a circuit with one gate fewer. -/
theorem drop_one (n : ℕ) (C : BinaryCircuit) (j : Fin C.gates.length)
    (hj : (∃ b : Bool, ∀ x : Fin n → Bool,
        (C.wires (List.ofFn x)).getD (n + j) false = b) ∨
      ∃ t < n + j, ∃ e : Bool, ∀ x : Fin n → Bool,
        (C.wires (List.ofFn x)).getD (n + j) false =
          (e != (C.wires (List.ofFn x)).getD t false))
    (hout : C.output ≠ n + j.val) :
    HasBinarySize n (fun x => C.eval (List.ofFn x)) (C.size - 1) := by
  have := restrict_drop n C id ∅ (by simp) (fun _ _ _ => rfl) {j}
    (by intro j' hj'; rw [Finset.mem_singleton] at hj'; subst hj'; exact hj)
    (Or.inr ⟨by simp, by intro j' hj'; rw [Finset.mem_singleton] at hj'; subst hj'; exact hout⟩)
  simpa using this

end PEqualNP.MetaComplexity.BinRestrict
