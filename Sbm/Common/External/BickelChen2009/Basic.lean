module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Bickel and Chen (2009): the likelihood modularity

P. J. Bickel and A. Chen, *A nonparametric view of network models and Newman–Girvan and other
modularities*, Proceedings of the National Academy of Sciences 106, 21068-21073 (2009),
section "Newman–Girvan and Likelihood Modularities".

For a fixed assignment `e` of the nodes to `K` communities, with `O_ab` the block sums of the
adjacency matrix (`O_aa` twice the number of edges inside community `a`) and `n_ab = n_a n_b`
for `a ≠ b`, `n_aa = n_a (n_a - 1)`, the conditional log-likelihood of the adjacency matrix under
the block model with edge probabilities `P` is
`(1/2) ∑_ab (O_ab log P_ab + (n_ab - O_ab) log (1 - P_ab))`, and maximizing it over `P` gives the
likelihood modularity `Q_LM = (1/2) ∑_ab n_ab τ(O_ab / n_ab)`,
`τ(x) = x log x + (1 - x) log (1 - x)`. -/

@[expose] public section

namespace External.BickelChen2009

open Finset Real

variable {K : Type*} [Fintype K]

/-- `τ(x) = x log x + (1 - x) log (1 - x)`. -/
noncomputable def tau (x : ℝ) : ℝ := x * log x + (1 - x) * log (1 - x)

/-- The conditional log-likelihood `(1/2) ∑_ab (O_ab log P_ab + (n_ab - O_ab) log (1 - P_ab))`. -/
noncomputable def logLikelihood (n O P : K → K → ℝ) : ℝ :=
  (1 / 2) * ∑ a, ∑ b, (O a b * log (P a b) + (n a b - O a b) * log (1 - P a b))

/-- The likelihood modularity `Q_LM = (1/2) ∑_ab n_ab τ(O_ab / n_ab)`. -/
noncomputable def likelihoodModularity (n O : K → K → ℝ) : ℝ :=
  (1 / 2) * ∑ a, ∑ b, n a b * tau (O a b / n a b)

/-- The likelihood modularity is the profile log-likelihood: for `0 ≤ O_ab ≤ n_ab`, the
log-likelihood with edge probabilities in `(0, 1)` is at most `Q_LM`, and it equals `Q_LM` at
`P = O / n` (with `0 log 0 = 0` when `O_ab ∈ {0, n_ab}`). -/
theorem profile (n O : K → K → ℝ) (hO : ∀ a b, 0 ≤ O a b ∧ O a b ≤ n a b) :
    (∀ P : K → K → ℝ, (∀ a b, 0 < P a b ∧ P a b < 1) →
      logLikelihood n O P ≤ likelihoodModularity n O) ∧
    logLikelihood n O (fun a b => O a b / n a b) = likelihoodModularity n O := by
  sorry

end External.BickelChen2009
