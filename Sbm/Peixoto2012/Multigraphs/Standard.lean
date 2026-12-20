module

public import Sbm.Peixoto2012.SimpleGraphs.Standard

/-! # Sec. IV: multigraphs, the standard stochastic blockmodel

Multigraphs have parallel edges and self-loops; a self-loop adds `2` to the diagonal of the
matrix of edge counts, so that `e_rr` is twice the number of edges inside block `r`, self-loops
included. The places for an edge inside block `r` are the `((n_r, 2)) = n_r (n_r + 1) / 2`
unordered pairs of vertices of `r`, self-pairs included.

The count (Eqs. (22)-(23), (27)), its entropy (24) with explicit error bounds, the expansion (25)
(with the factor `1/2` before the last sum, which the paper misprints), the sparse form (26), the
vanishing fraction of multigraphs with repeated edges, and the directed ensemble (27)-(28). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*}

/-- The unordered pairs `{i, j}` (self-pairs included) with `i` in block `r` and `j` in block `s`:
the places for an edge between `r` and `s` in a multigraph. -/
noncomputable def multiBlockPairs [Fintype V] (b : V → β) (r s : β) : Finset (Sym2 V) := by
  classical exact {z | ∃ i j, z = s(i, j) ∧ b i = r ∧ b j = s}

/-- The error term of Eq. (24): `∑_rs (1 + 2 ln (1 + n_r n_s + e_rs)) + ∑_r e_rr / (2 n_r)`. -/
noncomputable def stirlingErrorMultigraph [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (1 + 2 * log (1 + n r * n s + e r s)) + ∑ r, (e r r : ℝ) / (2 * n r)

/-- The alternating series of Eq. (25):
`∑_rs n_r n_s ∑_{l ≥ 1} (-1)^{l+1} (e_rs/(n_r n_s))^{l+1} / (l (l+1))`. -/
noncomputable def alternatingSeriesSum [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (n r * n s : ℝ) *
    ∑' l : ℕ, (-1) ^ l * ((e r s : ℝ) / (n r * n s)) ^ (l + 2) / ((l + 1) * (l + 2))

/-- The number of `m`-combinations with repetition from a set of size `N` is
`((N, m)) = C(N + m - 1, m)` (`claim:multichoose`, Sec. IV). -/
theorem multichoose_card (α : Type*) [Fintype α] (m : ℕ) :
    Nat.card (Sym α m) = Nat.multichoose (Fintype.card α) m ∧
      Nat.multichoose (Fintype.card α) m = (Fintype.card α + m - 1).choose m := by
  sorry

section Count

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eq. (22)** (`eq:multi_edges`), between two blocks: `m` edges between blocks `r ≠ s` of a
multigraph can be placed in `Ω_rs = ((n_r n_s, m))` ways. -/
theorem equation22 (b : V → β) {r s : β} (hrs : r ≠ s) (m : ℕ) :
    Nat.card {M : Multiset (Sym2 V) // (∀ z ∈ M, z ∈ multiBlockPairs b r s) ∧ M.card = m} =
      Nat.multichoose (blockSize b r * blockSize b s) m := by
  sorry

/-- **Eq. (22)** (`eq:multi_edges`), inside a block: the `m = e_rr / 2` edges inside block `r`,
self-loops included, can be placed in `Ω_rr = (( ((n_r, 2)), m ))` ways. -/
theorem equation22_diag (b : V → β) (r : β) (m : ℕ) :
    Nat.card {M : Multiset (Sym2 V) // (∀ z ∈ M, z ∈ multiBlockPairs b r r) ∧ M.card = m} =
      Nat.multichoose (Nat.multichoose (blockSize b r) 2) m := by
  sorry

/-- **Eq. (23)** (`eq:omega_multi`): the number of multigraphs with block counts `e` is
`Ω = ∏_{r ≥ s} Ω_rs`. -/
theorem equation23 [LinearOrder β] (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) :
    multigraphCount b e =
      (∏ r, ∏ s with s < r, Nat.multichoose (blockSize b r * blockSize b s) (e r s)) *
        ∏ r, Nat.multichoose (Nat.multichoose (blockSize b r) 2) (e r r / 2) := by
  sorry

/-- **Eq. (27)** (`eq:omega_multi_dir`): the number of directed multigraphs with block counts
`e` is `∏_rs ((n_r n_s, e_rs))`. -/
theorem equation27 (b : V → β) (e : β → β → ℕ) :
    directedMultigraphCount b e =
      ∏ r, ∏ s, Nat.multichoose (blockSize b r * blockSize b s) (e r s) := by
  sorry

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

/-- In the sparse limit the probability of observing multiple edges vanishes
(`claim:multi_simple_same`): the fraction of the multigraphs of the ensemble with no repeated
edge (at most one edge between two vertices, at most one self-loop at a vertex) is at least
`1 - ∑_rs e_rs² / (n_r n_s)`. -/
theorem multi_simple_same (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hne : ∀ r s, blockSize b r * blockSize b s = 0 → e r s = 0) :
    1 - ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (blockSize b r * blockSize b s) ≤
      (Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ r s, blockEdges b A r s = e r s) ∧
          (∀ i j, i ≠ j → A i j ≤ 1) ∧ ∀ i, A i i ≤ 2} : ℝ) / multigraphCount b e := by
  sorry

/-- In the sparse limit the multigraph ensemble has the entropy of the multigraphs without
repeated edges up to `∑_rs e_rs² / (n_r n_s)` (`claim:multi_simple_same`), the order of the term
that Eq. (26) drops: when `e_rs ≤ n_r n_s / 2` and `e_rr ≤ n_r (n_r + 1) / 2`,
`ln #{no repeated edge} ≥ ln Ω - ∑_rs e_rs² / (n_r n_s)`. The probability of a repeated edge does
not vanish at a fixed mean degree; the paper's "since the probability of observing multiple edges
vanishes" holds when `∑_rs e_rs² / (n_r n_s) → 0` (`multi_simple_same`). -/
theorem multi_simple_same_entropy (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hoff : ∀ r s, r ≠ s → 2 * e r s ≤ blockSize b r * blockSize b s)
    (hdiag : ∀ r, 2 * e r r ≤ blockSize b r * (blockSize b r + 1)) :
    log (multigraphCount b e) - ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (blockSize b r * blockSize b s) ≤
      log (Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ r s, blockEdges b A r s = e r s) ∧
          (∀ i j, i ≠ j → A i j ≤ 1) ∧ ∀ i, A i i ≤ 2}) := by
  sorry

/-- The block counts of a multigraph add up to `∑_ij A_ij = 2E`, a self-loop counting `2`. -/
theorem sum_blockEdges_multigraph (b : V → β) (A : V → V → ℕ) :
    ∑ r, ∑ s, blockEdges b A r s = ∑ i, ∑ j, A i j := by
  sorry

end Count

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
