module

public import Sbm.Peixoto2012.SimpleGraphs.SoftDegree

/-! # Sec. III B: the maximum of the entropy under the constraints

Maximizing the entropy (10) of the soft degree-corrected ensemble under the constraints (13)-(14)
gives the nonlinear system (12), with Lagrange multipliers `λ_rs` and `μ_(r,κ)`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- **Eqs. (12)-(14)** (`eq:fermi`, `eq:econst`, `eq:kconst`): at a maximizer of the entropy (10)
under the constraints (13)-(14), with every entry strictly between `0` and `n_a n_c`, there are
Lagrange multipliers `λ_rs` (symmetric) and `μ_(r,κ)` with
`x_(r,κ),(s,κ') = n_(r,κ) n_(s,κ') / (exp (λ_rs + μ_(r,κ) + μ_(s,κ')) + 1)`. -/
theorem equation12 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hn : ∀ a, 0 < n a) (hx : SoftConstraints κ n e x)
    (hint : ∀ a c, 0 < x a c ∧ x a c < n a * n c)
    (hmax : ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c ∧ y a c ≤ n a * n c) →
      softSimpleEntropy n y ≤ softSimpleEntropy n x) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, x a c = n a * n c / (exp (lam a.1 c.1 + mu a + mu c) + 1) := by
  sorry

end Peixoto2012
