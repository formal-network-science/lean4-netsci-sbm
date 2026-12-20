module

public import Sbm.Peixoto2012.SimpleGraphs.Standard

/-! # The canonical stochastic blockmodel (Secs. II, III A and VI)

The canonical ensemble puts an edge between two vertices of blocks `r` and `s` with probability
`w_rs`, independently. The paper uses it three times:

* Sec. II: the canonical and microcanonical ensembles become equivalent when the `e_rs` are large,
  "since fluctuations around the mean value can be neglected": a binomial count `e` with mean
  `M w` deviates from its mean by a fraction `δ` with probability at most `(1 - w)/(δ² M w)`;
* Sec. III A: Eq. (5) "has been derived by other means [by Bickel and Chen] (expressed as a
  log-likelihood function), for the canonical variant": the canonical log-likelihood, maximized
  over `w`, is minus the sum of `N_rs H(m_rs / N_rs)` over the block pairs, `m_rs` edges in
  `N_rs` places;
* Sec. VI: stochastic blockmodels "belong to the family of exponential random graphs": the
  canonical log-likelihood is affine in the block counts `e_rs`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- The relative fluctuations of a binomial count vanish (`claim:canonical_equiv`, Sec. II): the
probability that a count with `M` trials and probability `w` deviates from its mean `M w` by at
least `δ M w` is at most `(1 - w) / (δ² M w)`. -/
theorem canonical_equiv {M : ℕ} {w δ : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hδ : 0 < δ)
    (hM : 0 < M) :
    ∑ j ∈ (range (M + 1)).filter (fun j : ℕ => δ * (M * w) ≤ |(j : ℝ) - M * w|),
        (M.choose j : ℝ) * w ^ j * (1 - w) ^ (M - j) ≤
      (1 - w) / (δ ^ 2 * (M * w)) := by
  sorry

/-- The log-likelihood of a simple graph `G` in the canonical ensemble with edge probabilities
`w`: `∑_{i < j} (A_ij ln w_{b_i b_j} + (1 - A_ij) ln (1 - w_{b_i b_j}))`, written over ordered
pairs with a factor `1/2`. -/
noncomputable def canonicalLogLikelihood (b : V → β) (w : β → β → ℝ) (G : SimpleGraph V) : ℝ :=
  (1 / 2) * ∑ i, ∑ j with j ≠ i,
    ((simpleAdj G i j : ℝ) * log (w (b i) (b j)) +
      (1 - (simpleAdj G i j : ℝ)) * log (1 - w (b i) (b j)))

/-- The maximized canonical log-likelihood: minus
`∑_{r < s} n_r n_s H(e_rs / (n_r n_s)) + ∑_r C(n_r, 2) H((e_rr/2) / C(n_r, 2))`, written over
ordered pairs of blocks with a factor `1/2` off the diagonal. -/
noncomputable def profileLogLikelihood (b : V → β) (G : SimpleGraph V) : ℝ :=
  -((1 / 2) * ∑ r, ∑ s with s ≠ r, (blockSize b r * blockSize b s : ℝ) *
      binEntropy (blockEdges b (simpleAdj G) r s / (blockSize b r * blockSize b s)) +
    ∑ r, ((blockSize b r).choose 2 : ℝ) *
      binEntropy ((blockEdges b (simpleAdj G) r r / 2 : ℝ) / (blockSize b r).choose 2))

/-- Eq. (5) as the canonical log-likelihood (`claim:bickel_chen`, Sec. III A): over symmetric edge
probabilities in `(0, 1)` the canonical log-likelihood is at most the profile value, which the
maximum-likelihood probabilities `m_rs / N_rs` attain (with `0 ln 0 = 0` at the ends). -/
theorem bickel_chen (b : V → β) (G : SimpleGraph V) :
    (∀ w : β → β → ℝ, (∀ r s, w r s = w s r) → (∀ r s, 0 < w r s ∧ w r s < 1) →
      canonicalLogLikelihood b w G ≤ profileLogLikelihood b G) ∧
    canonicalLogLikelihood b
        (fun r s => if r = s then (blockEdges b (simpleAdj G) r r / 2 : ℝ) / (blockSize b r).choose 2
          else blockEdges b (simpleAdj G) r s / (blockSize b r * blockSize b s)) G =
      profileLogLikelihood b G := by
  sorry

/-- Stochastic blockmodels are exponential random graphs (`claim:ergm`, Sec. VI): the canonical
log-likelihood is `∑_rs θ_rs e_rs / 2 + c` with `θ_rs = ln (w_rs / (1 - w_rs))` and `c` not
depending on the graph. -/
theorem ergm (b : V → β) (w : β → β → ℝ) (hw : ∀ r s, 0 < w r s ∧ w r s < 1) :
    ∃ c : ℝ, ∀ G : SimpleGraph V,
      canonicalLogLikelihood b w G =
        (1 / 2) * ∑ r, ∑ s, log (w r s / (1 - w r s)) * blockEdges b (simpleAdj G) r s + c := by
  sorry

end Peixoto2012
