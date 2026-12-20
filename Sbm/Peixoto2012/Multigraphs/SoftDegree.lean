module

public import Sbm.Peixoto2012.Multigraphs.Standard
public import Sbm.Peixoto2012.SimpleGraphs.SoftDegree

/-! # Sec. IV A: multigraphs, degree-corrected ensembles with "soft" constraints

As for simple graphs (Sec. III B), on the refined blocks `(r, κ)`: Eq. (29) is Eq. (24) on the
refined blocks; maximizing it under (13)-(14) gives the system (30)-(32); at the classical limit
(15) it is Eq. (33), exactly; in the sparse limit (33) is (18) up to `ε E`; the simple and
multigraph ensembles differ already in the classical limit (the footnote on "fermionic" and
"bosonic" ensembles); and the directed form (34). -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- Eq. (29) as a function of a real matrix `x`:
`(1/2) ∑_ab (n_a n_b + x_ab) H(n_a n_b / (n_a n_b + x_ab))`. -/
noncomputable def softMultigraphEntropy {ι : Type*} [Fintype ι] (n : ι → ℝ) (x : ι → ι → ℝ) :
    ℝ :=
  (1 / 2) * ∑ a, ∑ c, (n a * n c + x a c) * binEntropy (n a * n c / (n a * n c + x a c))

/-- The directed form: `∑_ab (n_a n_b + x_ab) H(n_a n_b / (n_a n_b + x_ab))`. -/
noncomputable def softDirectedMultigraphEntropy {ι : Type*} [Fintype ι] (n : ι → ℝ)
    (x : ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ c, (n a * n c + x a c) * binEntropy (n a * n c / (n a * n c + x a c))

/-- The right-hand side of Eq. (33): Eq. (16) with the alternating series. -/
noncomputable def softMultigraphClassical (κ : K → ℝ) (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  (∑ r, ∑ s, e r s) / 2 - ∑ k, (∑ r, n (r, k)) * κ k * log (κ k) -
    (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) +
    (1 / 2) * ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))

/-- **Eq. (29)** (`eq:smd`): the soft degree-corrected multigraph ensemble is the standard one on
the refined blocks, so Eq. (24) holds for it. The paper prints `n_(n,κ)` for `n_(r,κ)`. -/
theorem equation29 {V : Type*} [Fintype V] [DecidableEq V] (b : V → β) (d : V → K)
    {e : β × K → β × K → ℕ} (he : IsUndirectedBlockMatrix e)
    (hne : ∀ a c, blockSize (fun i => (b i, d i)) a * blockSize (fun i => (b i, d i)) c = 0 →
      e a c = 0) :
    |log (multigraphCount (fun i => (b i, d i)) e) -
        compactMultigraph (blockSize (fun i => (b i, d i))) e| ≤
      stirlingErrorMultigraph (blockSize (fun i => (b i, d i))) e := by
  sorry

/-- The directed soft multigraph ensemble is the directed standard one on the refined blocks, so
Eq. (28) holds for it (`claim:dir_soft_multi`, "an expression equivalent to Eq. (29)"). -/
theorem equation29_directed {V : Type*} [Fintype V] [DecidableEq V] (b : V → β) (d : V → K)
    {e : β × K → β × K → ℕ}
    (hne : ∀ a c, blockSize (fun i => (b i, d i)) a * blockSize (fun i => (b i, d i)) c = 0 →
      e a c = 0) :
    |log (directedMultigraphCount (fun i => (b i, d i)) e) -
        compactDirectedMultigraph (blockSize (fun i => (b i, d i))) e| ≤
      ∑ a, ∑ c, (1 + 2 * log (1 + blockSize (fun i => (b i, d i)) a *
        blockSize (fun i => (b i, d i)) c + e a c)) := by
  sorry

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

/-- **Eq. (33)** (`eq:smsu`): at the classical limit (15), the entropy (29) equals the right-hand
side of Eq. (33), when every argument is at most `1` for the expected degrees present. The paper
says it uses "the series expansion given by Eq. (4)"; the alternating expansion of Eq. (25) is the
one that applies. -/
theorem equation33 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softMultigraphEntropy n (classicalLimit κ n e) = softMultigraphClassical κ n e := by
  sorry

/-- In the sparse limit (17), Eq. (33) is approximated by Eq. (18) (`claim:smsu_sparse`): they
differ by at most `ε E`. -/
theorem smsu_sparse {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    {ε : ℝ} (h17 : ∀ r s (l : ℕ), coarseSize n r * coarseSize n s *
      (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) ≤ ε * e r s) :
    |softMultigraphClassical κ n e - softSimpleSparse κ n e| ≤ ε * ((∑ r, ∑ s, e r s) / 2) := by
  sorry

/-- The classical limit does not make the simple and multigraph ensembles equivalent
(`fn:fermionic`, the footnote to Eq. (15)): (33) exceeds (16) by
`∑_rs n_r n_s ∑_{l odd} (e_rs/(e_r e_s))^{l+1} ⟨κ^{l+1}⟩_r ⟨κ^{l+1}⟩_s / (l (l+1)) > 0`; under the
sparsity condition (17) the difference is at most `2 ε E`. -/
theorem fermionic_bosonic {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softMultigraphClassical κ n e - softSimpleClassical κ n e =
        ∑ r, ∑ s, coarseSize n r * coarseSize n s *
          ∑' l : ℕ, (1 + (-1) ^ l) / 2 * (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
            degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2)) ∧
      softSimpleClassical κ n e < softMultigraphClassical κ n e ∧
      ∀ ε : ℝ, (∀ r s (l : ℕ), coarseSize n r * coarseSize n s *
          (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
            degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) ≤ ε * e r s) →
        softMultigraphClassical κ n e - softSimpleClassical κ n e ≤
          2 * ε * ((∑ r, ∑ s, e r s) / 2) := by
  sorry

section Directed

variable (κin κout : K → ℝ)

/-- The right-hand side of Eq. (34). -/
noncomputable def softDirectedMultigraphClassical (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  ∑ r, ∑ s, e r s - ∑ k, (∑ r, n (r, k)) * κout k * log (κout k) -
    ∑ k, (∑ r, n (r, k)) * κin k * log (κin k) -
    ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * ∑ t, e t s)) +
    ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (-1) ^ l * (e r s / (rowSum e r * ∑ t, e t s)) ^ (l + 2) *
        degreeMoment κout n r (l + 2) * degreeMoment κin n s (l + 2) / ((l + 1) * (l + 2))

/-- **Eq. (34)** (`eq:dmdu`): at the directed classical limit (20), the directed multigraph
entropy equals the right-hand side of Eq. (34), when every argument is at most `1`. -/
theorem equation34 {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParamsDirected κin κout n e)
    (h : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κout k * κin k' ≤ rowSum e r * ∑ t, e t s) :
    softDirectedMultigraphEntropy n (classicalLimitDirected κin κout n e) =
      softDirectedMultigraphClassical κin κout n e := by
  sorry

end Directed

end Peixoto2012
