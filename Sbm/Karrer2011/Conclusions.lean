module

public import Sbm.Karrer2011.Model

/-! # Section V: what the degree-corrected blockmodel cannot do

The model cannot forbid any value of a degree: a vertex that can have an edge to another vertex
has every degree with positive probability. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Karrer2011

variable {n K : ℕ}

/-- **Section V** (`karrer2011:forbidden-degrees`): the degree-corrected blockmodel cannot model
degree sequences in which some values of the degree are forbidden: if vertex `i` has an edge of
positive mean to another vertex, it has every degree `d` with positive probability. -/
theorem conclusions_forbiddenDegrees {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) {i j : Fin n}
    (hij : i ≠ j) (hpos : 0 < θ i * θ j * ω (g i) (g j)) (d : ℕ) :
    0 < (sbmDC θ ω g).real {A | degree A i = d} := by
  have := isProbabilityMeasure_sbmDC θ ω g
  -- the multigraph with `d` edges between `i` and `j` and no other edge
  set A₀ : Fin n → Fin n → ℕ := fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then d else 0
    with hA₀def
  have hdiag : ∀ a, A₀ a a = 0 := by
    intro a
    simp only [hA₀def]
    rw [ite_eq_right]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hij rfl
  have hA₀ : IsAdj A₀ := by
    refine ⟨fun a b => ?_, fun a => by rw [hdiag]; exact Even.zero⟩
    simp only [hA₀def]
    split_ifs <;> tauto
  have hdeg : degree A₀ i = d := by
    unfold degree
    rw [sum_eq_single j]
    · simp [hA₀def]
    · intro b _ hb
      simp only [hA₀def]
      rw [ite_eq_right]
      rintro (⟨-, rfl⟩ | ⟨h, -⟩)
      · exact hb rfl
      · exact hij h
    · simp
  -- every factor of the likelihood of `A₀` is positive
  have hpow : ∀ a b, 0 < (θ a * θ b * ω (g a) (g b)) ^ A₀ a b := by
    intro a b
    simp only [hA₀def]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact pow_pos hpos d
      · rw [hsym]
        exact pow_pos (by linarith [hpos, mul_comm (θ a) (θ b)]) d
    · rw [pow_zero]; exact one_pos
  have hlik : 0 < likelihoodDC A₀ θ ω g := by
    unfold likelihoodDC
    refine mul_pos (prod_pos fun a _ => prod_pos fun b _ => ?_) (prod_pos fun a _ => ?_)
    · exact mul_pos (div_pos (hpow a b) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (Real.exp_pos _)
    · rw [hdiag]
      simp [Real.exp_pos]
  calc 0 < likelihoodDC A₀ θ ω g := hlik
    _ = (sbmDC θ ω g).real {A₀} := (equation14 hA₀ hθ hω g).symm
    _ ≤ (sbmDC θ ω g).real {A | degree A i = d} :=
      measureReal_mono (Set.singleton_subset_iff.mpr hdeg)

end Karrer2011
