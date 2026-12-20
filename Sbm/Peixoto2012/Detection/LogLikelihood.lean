module

public import Sbm.Peixoto2012.SimpleGraphs.SoftDegree
public import Mathlib.Data.Sym.Card

/-! # Sec. VI: the log-likelihood of blockmodel detection

The graph is given by its matrix of edge counts `A` (`A i i` twice the self-loops), the partition
by `b : V → β`; the degrees are `k_i = ∑_j A_ij`, and `e_rs`, `n_r`, `e_r = ∑_s e_rs` and the
moments `⟨k^j⟩_r = ∑_{i ∈ r} k_i^j / n_r` are those of the partition.

* Eq. (60): the log-likelihood with `L` terms of the series, and its relation to Eq. (16): it is
  `-2` times (16), with the series cut at `L`, plus a quantity that depends on the degrees only;
* with `L = 0` it is `∑_rs e_rs ln (e_rs / (e_r e_s))`, the objective of Karrer and Newman;
* its maximum does not decrease with `B`, and with one vertex per block the block counts are the
  adjacency matrix;
* relabelling the blocks does not change it (the label swaps of Sec. VI B);
* with blocks of vertices of one degree each, the classical limit (15) is exact and (16) is (10);
* Eq. (63), the mutual information, and the first term of (60) in its terms;
* the parameters of the full degree-corrected model (Sec. VI B). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- The degree `k_i = ∑_j A_ij`. -/
def matrixDegree (A : V → V → ℕ) (i : V) : ℕ := ∑ j, A i j

/-- `⟨k^j⟩_r = ∑_{i ∈ r} k_i^j / n_r`. -/
noncomputable def blockDegreeMoment (A : V → V → ℕ) (b : V → β) (r : β) (j : ℕ) : ℝ :=
  (∑ i with b i = r, (matrixDegree A i : ℝ) ^ j) / blockSize b r

/-- `e_r = ∑_s e_rs` of the partition `b`. -/
noncomputable def partitionBlockDegree (A : V → V → ℕ) (b : V → β) (r : β) : ℝ :=
  ∑ s, (blockEdges b A r s : ℝ)

/-- **Eq. (60)** (`eq:L`): `L(G | {b_i}) = ∑_rs e_rs ln (e_rs / (e_r e_s)) + ∑_rs n_r n_s
∑_{l=1}^{L} (e_rs / (e_r e_s))^{l+1} ⟨k^{l+1}⟩_r ⟨k^{l+1}⟩_s / (l (l+1))`. -/
noncomputable def logLikelihood (A : V → V → ℕ) (b : V → β) (L : ℕ) : ℝ :=
  ∑ r, ∑ s, (blockEdges b A r s : ℝ) *
      log (blockEdges b A r s / (partitionBlockDegree A b r * partitionBlockDegree A b s)) +
    ∑ r, ∑ s, (blockSize b r * blockSize b s : ℝ) *
      ∑ l ∈ range L, ((blockEdges b A r s : ℝ) /
          (partitionBlockDegree A b r * partitionBlockDegree A b s)) ^ (l + 2) *
        blockDegreeMoment A b r (l + 2) * blockDegreeMoment A b s (l + 2) / ((l + 1) * (l + 2))

/-- The right-hand side of Eq. (16) with its series cut after `L` terms. -/
noncomputable def softSimpleClassicalTrunc {K : Type*} [Fintype K] (L : ℕ) (κ : K → ℝ)
    (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  (∑ r, ∑ s, e r s) / 2 - ∑ k, (∑ r, n (r, k)) * κ k * log (κ k) -
    (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) -
    (1 / 2) * ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑ l ∈ range L, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))

/-- **Eq. (60)** (`eq:L`), its derivation from Eq. (16): with the expected degrees equal to the
degrees (refined blocks `(r, k)`, `k ≤ D`), `L(G | {b_i}) = -2 S_16 + c(G)` with
`c(G) = ∑_i k_i - 2 ∑_i k_i ln k_i`, which depends on the degrees only. The paper writes
`L = -S` with the partition-free terms dropped; Eq. (60) is `-2 S` with them dropped. -/
theorem equation60 (A : V → V → ℕ) (b : V → β) (L D : ℕ) (hD : ∀ i, matrixDegree A i ≤ D) :
    logLikelihood A b L =
      -2 * softSimpleClassicalTrunc L (fun k : Fin (D + 1) => (k : ℝ))
          (fun a => (#{i | b i = a.1 ∧ matrixDegree A i = a.2} : ℝ))
          (fun r s => (blockEdges b A r s : ℝ)) +
        (∑ i, (matrixDegree A i : ℝ) - 2 * ∑ i, (matrixDegree A i : ℝ) * log (matrixDegree A i)) := by
  sorry

/-- With `L = 0` (`claim:L0_karrer`), Eq. (60) is the objective of Karrer and Newman,
`∑_rs e_rs ln (e_rs / (e_r e_s))`. -/
theorem L0_karrer (A : V → V → ℕ) (b : V → β) :
    logLikelihood A b 0 =
      ∑ r, ∑ s, (blockEdges b A r s : ℝ) *
        log (blockEdges b A r s / (partitionBlockDegree A b r * partitionBlockDegree A b s)) := by
  sorry

/-- The maximum of `L` does not decrease with `B` (`claim:L_monotone_B`): a partition into `B`
blocks is a partition into `B + 1` blocks with an empty block, with the same log-likelihood. -/
theorem L_monotone_B (A : V → V → ℕ) {B : ℕ} (b : V → Fin B) (L : ℕ) :
    logLikelihood A (fun i => Fin.castSucc (b i)) L = logLikelihood A b L := by
  sorry

/-- With one vertex per block, the block counts are the adjacency matrix (`claim:L_monotone_B`). -/
theorem L_extreme (A : V → V → ℕ) {b : V → β} (hb : Function.Injective b) (i j : V) :
    blockEdges b A (b i) (b j) = A i j := by
  sorry

/-- Relabelling the blocks leaves the log-likelihood unchanged (`claim:label_swap`): in
particular the swaps `(r, d) ↔ (s, d)` of the auxiliary partition give equivalent block
structures. -/
theorem label_swap (A : V → V → ℕ) (b : V → β) (σ : Equiv.Perm β) (L : ℕ) :
    logLikelihood A (fun i => σ (b i)) L = logLikelihood A b L := by
  sorry

/-- With blocks of vertices of a single degree (`claim:degree_blocks_exact`, Sec. VI B), the
classical limit (15) reproduces the block counts, `e_rs n_r n_s κ_r κ_s / (e_r e_s) = e_rs`, and
Eq. (16) is Eq. (10) exactly. -/
theorem degree_blocks_exact {n κ : β → ℝ} {e : β → β → ℝ} (hn : ∀ r, 0 < n r)
    (hκ : ∀ r, 0 < κ r) (hsymm : ∀ r s, e r s = e s r) (he0 : ∀ r s, 0 ≤ e r s)
    (hrow : ∀ r, rowSum e r = κ r * n r) (hle : ∀ r s, e r s ≤ n r * n s) :
    (∀ r s, e r s * n r * n s * κ r * κ s / (rowSum e r * rowSum e s) = e r s) ∧
      softSimpleEntropy n e =
        (∑ r, ∑ s, e r s) / 2 - ∑ r, n r * κ r * log (κ r) -
          (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) -
          (1 / 2) * ∑ r, ∑ s, n r * n s *
            ∑' l : ℕ, (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
              κ r ^ (l + 2) * κ s ^ (l + 2) / ((l + 1) * (l + 2)) := by
  sorry

/-- The full degree-corrected model (`claim:param_count`, Sec. VI B): a symmetric matrix on the
`B K` refined blocks has `B K (B K + 1) / 2` independent entries. -/
theorem param_count (K : Type*) [Fintype K] [DecidableEq K] :
    Fintype.card (Sym2 (β × K)) =
      Fintype.card β * Fintype.card K * (Fintype.card β * Fintype.card K + 1) / 2 := by
  sorry

/-- **Eq. (63)** (`eq:mi`): the mutual information `∑_xy p_xy ln (p_xy / (p_x p_y))` of a joint
distribution `p` on `X × Y`. -/
noncomputable def mutualInformation {X Y : Type*} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * log (p x y / ((∑ y', p x y') * ∑ x', p x' y))

/-- The first term of Eq. (60) has the form of the mutual information (`claim:first_term_mi`,
Sec. VI A): with
`p_rs = e_rs / 2E`, `∑_rs e_rs ln (e_rs / (e_r e_s)) = 2E (I(p) - ln 2E)`. -/
theorem first_term_mi {e : β → β → ℝ} (hsymm : ∀ r s, e r s = e s r) (he0 : ∀ r s, 0 ≤ e r s)
    (hE : 0 < ∑ r, ∑ s, e r s) :
    ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) =
      (∑ r, ∑ s, e r s) *
        (mutualInformation (fun r s => e r s / ∑ t, ∑ u, e t u) - log (∑ r, ∑ s, e r s)) := by
  sorry

end Peixoto2012
