module

public import Sbm.Peixoto2012.Defs
public import Mathlib.Data.Sym.Card

/-! # Sec. III A: the number of simple graphs with given block counts

Eqs. (1)-(2), the count of simple graphs, and Eq. (8), the count of directed graphs: as printed,
with self-loops (`Ω_rr = C(n_r², e_rr)`), and without them, as the paper's simple graphs are. -/

@[expose] public section

namespace Peixoto2012

open Finset

variable {V β : Type*}

/-- The unordered pairs `{i, j}` of distinct vertices with `i` in block `r` and `j` in block `s`:
the places for an edge between `r` and `s` in a simple graph. -/
noncomputable def blockPairs [Fintype V] (b : V → β) (r s : β) : Finset (Sym2 V) := by
  classical exact {z | ¬ z.IsDiag ∧ ∃ i j, z = s(i, j) ∧ b i = r ∧ b j = s}

section Count

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eq. (1)** (`eq:simle_edges`), between two blocks: the edges between blocks `r ≠ s` can be
chosen in `Ω_rs = C(n_r n_s, m)` ways when there are `m` of them. -/
theorem equation1 (b : V → β) {r s : β} (hrs : r ≠ s) (m : ℕ) :
    #((blockPairs b r s).powersetCard m) = (blockSize b r * blockSize b s).choose m := by
  sorry

/-- **Eq. (1)** (`eq:simle_edges`), inside a block: the `m = e_rr / 2` edges inside block `r` can
be chosen in `Ω_rr = C(C(n_r, 2), m)` ways. -/
theorem equation1_diag (b : V → β) (r : β) (m : ℕ) :
    #((blockPairs b r r).powersetCard m) = ((blockSize b r).choose 2).choose m := by
  sorry

/-- **Eq. (2)** (`eq:omega_prod`): the number of simple graphs with block counts `e` is
`Ω = ∏_{r ≥ s} Ω_rs`. -/
theorem equation2 [LinearOrder β] (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e) :
    simpleCount b e =
      (∏ r, ∏ s with s < r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, ((blockSize b r).choose 2).choose (e r r / 2) := by
  sorry

/-- **Eq. (8)** (`eq:omega_dir`), as printed: the number of directed graphs with block counts
`e`, at most one edge from each vertex to each vertex and self-loops allowed, is
`∏_rs C(n_r n_s, e_rs)`. -/
theorem equation8 (b : V → β) (e : β → β → ℕ) :
    digraphCount b e = ∏ r, ∏ s, (blockSize b r * blockSize b s).choose (e r s) := by
  sorry

/-- **Eq. (8)** (`eq:omega_dir`), for the paper's simple graphs (no self-loops): the diagonal
factors are `C(n_r (n_r - 1), e_rr)`. Correction of the printed `Ω_rr = C(n_r², e_rr)`, which
counts self-loops. -/
theorem equation8_loopless (b : V → β) (e : β → β → ℕ) :
    looplessDigraphCount b e =
      (∏ r, ∏ s with s ≠ r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, (blockSize b r * (blockSize b r - 1)).choose (e r r) := by
  sorry

/-- The block counts of a simple graph add up to twice its number of edges (`∑_rs e_rs = 2E`). -/
theorem sum_blockEdges_simpleAdj (b : V → β) (G : SimpleGraph V) :
    ∑ r, ∑ s, blockEdges b (simpleAdj G) r s = 2 * Nat.card G.edgeSet := by
  sorry

end Count

end Peixoto2012
