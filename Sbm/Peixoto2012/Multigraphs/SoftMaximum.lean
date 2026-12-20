module

public import Sbm.Peixoto2012.Multigraphs.SoftDegree

/-! # Sec. IV A: the maximum of the multigraph entropy under the constraints

Maximizing the entropy (29) of the soft degree-corrected multigraph ensemble under the constraints
(13)-(14) gives the nonlinear system (30)-(32). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- **Eqs. (30)-(32)** (`eq:bose`): at a maximizer of the entropy (29) under the constraints
(13)-(14), with every entry positive, there are multipliers with
`x_(r,κ),(s,κ') = n_(r,κ) n_(s,κ') / (exp (λ_rs + μ_(r,κ) + μ_(s,κ')) - 1)`. -/
theorem equation30 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hn : ∀ a, 0 < n a) (hx : SoftConstraints κ n e x) (hint : ∀ a c, 0 < x a c)
    (hmax : ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c) →
      softMultigraphEntropy n y ≤ softMultigraphEntropy n x) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, x a c = n a * n c / (exp (lam a.1 c.1 + mu a + mu c) - 1) := by
  sorry

end Peixoto2012
