module

public import Sbm.Peixoto2012.SimpleGraphs.Count
public import Sbm.Common.Basic.Analysis.SpecialFunctions.BinaryEntropy

/-! # Sec. III A: simple graphs, the entropy of the standard stochastic blockmodel

The entropy of the ensemble of simple graphs with given block counts (the counts are in
`Sbm.Peixoto2012.SimpleGraphs.Count`): the compact form (5) with explicit error bounds for
Stirling's approximation, the expansion (6), the sparse form (7), and the directed ensembles
(Eq. (9)).

"`≅`" (Stirling) is stated as a two-sided bound with its error term written out, and "dropping the
last term" (sparse limit) as a bound on the dropped term. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*}

/-- `E = ∑_rs e_rs / 2`, the number of edges of an undirected graph with block counts `e`. -/
noncomputable def undirectedEdges [Fintype β] (e : β → β → ℕ) : ℝ := (∑ r, ∑ s, (e r s : ℝ)) / 2

/-- `E = ∑_rs e_rs`, the number of edges of a directed graph with block counts `e`. -/
noncomputable def directedEdges [Fintype β] (e : β → β → ℕ) : ℝ := ∑ r, ∑ s, (e r s : ℝ)

/-- `∑_rs e_rs ln (e_rs / (n_r n_s))`. -/
noncomputable def edgeLogSum [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (e r s : ℝ) * log (e r s / (n r * n s))

/-- `∑_rs n_r n_s ∑_{l ≥ 1} (e_rs / (n_r n_s))^{l+1} / (l (l+1))`. -/
noncomputable def densitySeriesSum [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, (n r * n s : ℝ) *
    ∑' l : ℕ, ((e r s : ℝ) / (n r * n s)) ^ (l + 2) / ((l + 1) * (l + 2))

/-- The right-hand side of Eq. (7): `E - (1/2) ∑_rs e_rs ln (e_rs / (n_r n_s))`. -/
noncomputable def sparseSimple [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  undirectedEdges e - (1 / 2) * edgeLogSum n e

/-- The directed form of Eq. (7): `E - ∑_rs e_rs ln (e_rs / (n_r n_s))`. -/
noncomputable def sparseDirected [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  directedEdges e - edgeLogSum n e

/-- The error term of Eq. (5):
`∑_rs ln (1 + n_r n_s) + ∑_r e_rr (1 + ln n_r) / (2 (n_r - 1))`. -/
noncomputable def stirlingErrorSimple [Fintype β] (n : β → ℕ) (e : β → β → ℕ) : ℝ :=
  ∑ r, ∑ s, log (1 + n r * n s) + ∑ r, (e r r : ℝ) * (1 + log (n r)) / (2 * ((n r : ℝ) - 1))

/-- **Eq. (3)** (`eq:h`): `H(x) = -x ln x - (1 - x) ln (1 - x)`. -/
theorem equation3 (x : ℝ) : binEntropy x = -x * log x - (1 - x) * log (1 - x) := by
  sorry

/-- **Eq. (4)** (`eq:hexp`): `H(x) = -x ln x + x - ∑_{l ≥ 1} x^{l+1} / (l (l+1))` for
`0 ≤ x ≤ 1`. -/
theorem equation4 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    binEntropy x = -x * log x + x - ∑' l : ℕ, x ^ (l + 2) / ((l + 1) * (l + 2)) := by
  sorry

/-- Stirling's approximation as the paper uses it (`eq:stirling_binom`, Sec. III A):
`ln C(N, m) ≅ N H(m / N)`, with `N H(m/N) - ln (N + 1) ≤ ln C(N, m) ≤ N H(m/N)`. -/
theorem stirling_binom {N m : ℕ} (h : m ≤ N) :
    N * binEntropy (m / N) - log (N + 1) ≤ log (N.choose m) ∧
      log (N.choose m) ≤ N * binEntropy (m / N) := by
  sorry

section Entropy

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eq. (5)** (`eq:ss`): `S_g = ln Ω ≅ (1/2) ∑_rs n_r n_s H(e_rs / (n_r n_s))`, with
`(5) - ∑_rs ln (1 + n_r n_s) - ∑_r e_rr (1 + ln n_r) / (2 (n_r - 1)) ≤ S_g ≤ (5)`: the first error
term is Stirling's, the second that of the paper's `n_r² / 2` for `C(n_r, 2)` on the diagonal. The
parameters are those of a nonempty ensemble: `e_rs ≤ n_r n_s` and `e_rr ≤ n_r (n_r - 1)`. -/
theorem equation5 (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (hoff : ∀ r s, r ≠ s → e r s ≤ blockSize b r * blockSize b s)
    (hdiag : ∀ r, e r r ≤ blockSize b r * (blockSize b r - 1)) :
    compactSimple (blockSize b) e - stirlingErrorSimple (blockSize b) e ≤ log (simpleCount b e) ∧
      log (simpleCount b e) ≤ compactSimple (blockSize b) e := by
  sorry

end Entropy

section Expansion

variable [Fintype β]

/-- **Eq. (6)** (`eq:ss_expanded`): the right-hand side of Eq. (5) equals
`E - (1/2) ∑_rs e_rs ln (e_rs / (n_r n_s)) - (1/2) ∑_rs n_r n_s ∑_{l ≥ 1} (e_rs/(n_r n_s))^{l+1} /
(l (l+1))`. -/
theorem equation6 (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactSimple n e =
      undirectedEdges e - (1 / 2) * edgeLogSum n e - (1 / 2) * densitySeriesSum n e := by
  sorry

/-- The last sum of Eq. (6) has terms of order `e_rs² / (n_r n_s)` (`claim:order_last`):
`e_rs² / (2 n_r n_s) ≤ n_r n_s ∑_{l ≥ 1} (e_rs/(n_r n_s))^{l+1} / (l (l+1)) ≤ e_rs² / (n_r n_s)`. -/
theorem order_last {nr ns ers : ℕ} (h : ers ≤ nr * ns) :
    (ers : ℝ) ^ 2 / (2 * (nr * ns)) ≤
        (nr * ns : ℝ) * ∑' l : ℕ, ((ers : ℝ) / (nr * ns)) ^ (l + 2) / ((l + 1) * (l + 2)) ∧
      (nr * ns : ℝ) * ∑' l : ℕ, ((ers : ℝ) / (nr * ns)) ^ (l + 2) / ((l + 1) * (l + 2)) ≤
        (ers : ℝ) ^ 2 / (nr * ns) := by
  sorry

/-- **Eq. (7)** (`eq:sss`): dropping the last term of Eq. (6) changes the right-hand side of
Eq. (5) by at most `(1/2) ∑_rs e_rs² / (n_r n_s)`, and only upward. -/
theorem equation7 (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactSimple n e ≤ sparseSimple n e ∧
      sparseSimple n e - (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) ≤
        compactSimple n e := by
  sorry

/-- In "locally dense" ensembles Eq. (7) neglects important contributions (`claim:locally_dense`):
the dropped term is at least `(1/4) ∑_rs e_rs² / (n_r n_s)`, of the order of `n_r n_s` when the
densities `e_rs / (n_r n_s)` are not small. -/
theorem locally_dense (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    (1 / 4) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) ≤ sparseSimple n e - compactSimple n e := by
  sorry

/-- The second term of Eq. (7) as a Kullback–Leibler divergence (`claim:kl_ndc`, as in
Karrer and Newman): with `p_rs = e_rs / 2E` and `q_rs = n_r n_s / N²`,
`(1/2) ∑_rs e_rs ln (e_rs / (n_r n_s)) = E ∑_rs p_rs ln (p_rs / q_rs) - E ln (N² / 2E)`. -/
theorem kl_ndc (n : β → ℕ) {e : β → β → ℕ} (hn : ∀ r s, 0 < e r s → 0 < n r * n s) :
    (1 / 2) * edgeLogSum n e =
      undirectedEdges e *
          ∑ r, ∑ s, (e r s / (2 * undirectedEdges e)) *
            log ((e r s / (2 * undirectedEdges e)) /
              ((n r * n s : ℝ) / (∑ t, (n t : ℝ)) ^ 2)) -
        undirectedEdges e * log ((∑ t, (n t : ℝ)) ^ 2 / (2 * undirectedEdges e)) := by
  sorry

/-- The directed form of Eq. (6) (`claim:dir_variants`): the same expansion without the factor
`1/2`. -/
theorem equation6_directed (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactDirected n e = directedEdges e - edgeLogSum n e - densitySeriesSum n e := by
  sorry

/-- The directed form of Eq. (7) (`claim:dir_variants`). -/
theorem equation7_directed (n : β → ℕ) {e : β → β → ℕ} (h : ∀ r s, e r s ≤ n r * n s) :
    compactDirected n e ≤ sparseDirected n e ∧
      sparseDirected n e - ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) ≤ compactDirected n e := by
  sorry

end Expansion

section Directed

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- **Eq. (9)** (`eq:dss`), for the directed ensemble of Eq. (8) as printed:
`(9) - ∑_rs ln (1 + n_r n_s) ≤ S_g ≤ (9)` with `(9) = ∑_rs n_r n_s H(e_rs / (n_r n_s))`. -/
theorem equation9 (b : V → β) {e : β → β → ℕ}
    (h : ∀ r s, e r s ≤ blockSize b r * blockSize b s) :
    compactDirected (blockSize b) e - ∑ r, ∑ s, log (1 + blockSize b r * blockSize b s) ≤
        log (digraphCount b e) ∧
      log (digraphCount b e) ≤ compactDirected (blockSize b) e := by
  sorry

/-- **Eq. (9)** (`eq:dss`), for loopless directed graphs:
`(9) - ∑_rs ln (1 + n_r n_s) - ∑_r e_rr (1 + ln n_r) / (n_r - 1) ≤ S_g ≤ (9)`. -/
theorem equation9_loopless (b : V → β) {e : β → β → ℕ}
    (hoff : ∀ r s, r ≠ s → e r s ≤ blockSize b r * blockSize b s)
    (hdiag : ∀ r, e r r ≤ blockSize b r * (blockSize b r - 1)) :
    compactDirected (blockSize b) e - ∑ r, ∑ s, log (1 + blockSize b r * blockSize b s) -
          ∑ r, (e r r : ℝ) * (1 + log (blockSize b r)) / ((blockSize b r : ℝ) - 1) ≤
        log (looplessDigraphCount b e) ∧
      log (looplessDigraphCount b e) ≤ compactDirected (blockSize b) e := by
  sorry

end Directed

end Peixoto2012
