module

public import Sbm.Peixoto2012.SimpleGraphs.Count

/-! # Sec. IV: the number of multigraphs with given block counts

Eqs. (22)-(23) and (27), the counts of multigraphs and of directed multigraphs (parallel edges
and self-loops allowed, a self-loop adding `2` to the diagonal of an undirected multigraph), and
the comparison with the multigraphs without repeated edges. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*}

/-- The unordered pairs `{i, j}` (self-pairs included) with `i` in block `r` and `j` in block `s`:
the places for an edge between `r` and `s` in a multigraph. -/
noncomputable def multiBlockPairs [Fintype V] (b : V → β) (r s : β) : Finset (Sym2 V) := by
  classical exact {z | ∃ i j, z = s(i, j) ∧ b i = r ∧ b j = s}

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
end Peixoto2012
