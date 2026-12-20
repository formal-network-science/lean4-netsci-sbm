module

public import Sbm.Peixoto2012.Detection.LogLikelihood
public import Sbm.Common.External.TrevesPanzeri1995.Basic

/-! # Sec. VI A: the bias of the log-likelihood, Eq. (64)

The first term of Eq. (60) is `2E` times the mutual information of the block labels at the two
ends of an edge, up to `-2E ln 2E` (`first_term_mi`). Computed from `N_s` sampled pairs, the
mutual information overestimates the true one by `(B - 1)² / (2 N_s) + O(1/N_s²)` (Treves and
Panzeri), so that, with the `N_s = E` edges as the samples, `L ≈ L* + (B - 1)²`. The paper does
not say what `N_s` is; `(B - 1)²` is the value for `N_s = E`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real Filter Asymptotics

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The mutual information of Eq. (63) is that of Treves and Panzeri, on the pairs of values. -/
theorem mutualInformation_eq_trevesPanzeri (p : β → β → ℝ) :
    mutualInformation p = External.TrevesPanzeri1995.mutualInformation (fun z => p z.1 z.2) := by
  sorry

/-- **Eq. (64)** (`eq:bias`): for a distribution `p` of the block pairs at the ends of an edge,
charging every pair, the mean upward bias of `2E` times the plug-in mutual information of
`N_s = E` sampled pairs is `(B - 1)² + O(1/E)`: `L* ≈ L - (B - 1)²`. -/
theorem equation64 (p : β × β → ℝ) (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    (fun E : ℕ => 2 * (E : ℝ) * (External.TrevesPanzeri1995.expectedPluginMI p E -
        External.TrevesPanzeri1995.mutualInformation p) - ((Fintype.card β : ℝ) - 1) ^ 2) =O[atTop]
      (fun E : ℕ => 1 / (E : ℝ)) := by
  sorry

end Peixoto2012
