module

public import Sbm.Peixoto2012.SimpleGraphs.Standard
public import Sbm.Peixoto2012.Multigraphs.Count

/-! # Sec. IV: multigraphs, the standard stochastic blockmodel

Multigraphs have parallel edges and self-loops; a self-loop adds `2` to the diagonal of the
matrix of edge counts, so that `e_rr` is twice the number of edges inside block `r`, self-loops
included. The places for an edge inside block `r` are the `((n_r, 2)) = n_r (n_r + 1) / 2`
unordered pairs of vertices of `r`, self-pairs included.

The entropy of the ensemble of multigraphs with given block counts (the counts are in
`Sbm.Peixoto2012.Multigraphs.Count`): Eq. (24) with explicit error bounds, the expansion (25)
(with the factor `1/2` before the last sum, which the paper misprints), the sparse form (26), and
the directed ensemble, Eq. (28). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*}

/-- The error term of Eq. (24): `∑_rs (1 + 2 ln (1 + n_r n_s + e_rs)) + ∑_r e_rr / (2 n_r)`. -/
noncomputable def stirlingErrorMultigraph [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (1 + 2 * log (1 + n r * n s + e r s)) + ∑ r, (e r r : ℝ) / (2 * n r)

/-- The alternating series of Eq. (25):
`∑_rs n_r n_s ∑_{l ≥ 1} (-1)^{l+1} (e_rs/(n_r n_s))^{l+1} / (l (l+1))`. -/
noncomputable def alternatingSeriesSum [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (n r * n s : ℝ) *
    ∑' l : ℕ, (-1) ^ l * ((e r s : ℝ) / (n r * n s)) ^ (l + 2) / ((l + 1) * (l + 2))

section Entropy

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eq. (24)** (`eq:sm_exact`): `S_m = ln Ω ≅ (1/2) ∑_rs (n_r n_s + e_rs) H(n_r n_s / (n_r n_s +
e_rs))`, within `∑_rs (1 + 2 ln (1 + n_r n_s + e_rs)) + ∑_r e_rr / (2 n_r)`. The parameters are
those of a nonempty ensemble: no edge between blocks of which one is empty. -/
theorem equation24 (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hne : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    |log (multigraphCount b e) - compactMultigraph (blockSize b) e| ≤
      stirlingErrorMultigraph (blockSize b) e := by
  sorry

/-- **Eq. (28)** (`eq:dms`): `ln Ω ≅ ∑_rs (n_r n_s + e_rs) H(n_r n_s / (n_r n_s + e_rs))` for
directed multigraphs, within `∑_rs (1 + 2 ln (1 + n_r n_s + e_rs))`. -/
theorem equation28 (b : V → β) {e : β → β → ℕ}
    (hne : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    |log (directedMultigraphCount b e) - compactDirectedMultigraph (blockSize b) e| ≤
      ∑ r, ∑ s, (1 + 2 * log (1 + blockSize b r * blockSize b s + e r s)) := by
  sorry

end Entropy

section Expansion

variable [Fintype β]

/-- **Eq. (25)** (`eq:sm_expanded`): for `e_rs ≤ n_r n_s`, the right-hand side of Eq. (24) equals
`E - (1/2) ∑_rs e_rs ln (e_rs / (n_r n_s)) + (1/2) ∑_rs n_r n_s ∑_{l ≥ 1} (-1)^{l+1}
(e_rs/(n_r n_s))^{l+1} / (l (l+1))`. Misprint corrected: the paper omits the factor `1/2` before
the last sum (its Eq. (33) has it, and the derivation gives it). -/
theorem equation25 (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactMultigraph n e =
      undirectedEdges e - (1 / 2) * edgeLogSum n e + (1 / 2) * alternatingSeriesSum n e := by
  sorry

/-- **Eq. (26)** (`eq:sm`): dropping the last term of Eq. (25) gives Eq. (7); the dropped term
lies in `[0, (1/4) ∑_rs e_rs² / (n_r n_s)]`. -/
theorem equation26 (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    sparseSimple n e ≤ compactMultigraph n e ∧
      compactMultigraph n e ≤
        sparseSimple n e + (1 / 4) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) := by
  sorry

/-- The directed form of Eq. (25) (`claim:dir_multi_variants`), without the factor `1/2`. -/
theorem equation25_directed (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactDirectedMultigraph n e =
      directedEdges e - edgeLogSum n e + alternatingSeriesSum n e := by
  sorry

/-- The directed form of Eq. (26) (`claim:dir_multi_variants`). -/
theorem equation26_directed (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    sparseDirected n e ≤ compactDirectedMultigraph n e ∧
      compactDirectedMultigraph n e ≤
        sparseDirected n e + (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) := by
  sorry

end Expansion

end Peixoto2012
