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
  sorry

end Karrer2011
