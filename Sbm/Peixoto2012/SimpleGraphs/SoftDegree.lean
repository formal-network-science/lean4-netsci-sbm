module

public import Sbm.Peixoto2012.SimpleGraphs.Standard

/-! # Sec. III B: simple graphs, degree-corrected ensembles with "soft" constraints

The vertices are sorted into refined blocks `(r, k)`: `r` is the block and `k` the label of the
expected degree `κ k`. The ensemble is the standard one on the refined blocks, so its entropy is
Eq. (5) on them, Eq. (10). The rest of the section treats the entropy (10) as a function of a real
matrix `x` on the refined blocks:

* maximizing it under the constraints (13)-(14) gives the system (12) (Lagrange multipliers);
* the classical limit (15) solves the constraints exactly, in the Boltzmann form of (12);
* at (15), the entropy (10) is Eq. (16), exactly;
* under the sparsity condition (17), (16) is (18) up to `ε E`;
* the series in (16) converges exactly under (19).

The refined blocks are the type `β × K`; `n (r, k)` is the number of vertices of block `r` with
expected degree `κ k`, `n_r = ∑_k n (r, k)` and `⟨κ^j⟩_r = ∑_k n (r, k) κ_k^j / n_r`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- The right-hand side of Eq. (18):
`E - ∑_κ N_κ κ ln κ - (1/2) ∑_rs e_rs ln (e_rs/(e_r e_s))`. -/
noncomputable def softSimpleSparse (κ : K → ℝ) (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  (∑ r, ∑ s, e r s) / 2 - ∑ k, (∑ r, n (r, k)) * κ k * log (κ k) -
    (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s))

/-- **Eq. (10)** (`eq:ssd`): the soft degree-corrected ensemble is the standard ensemble on the
refined blocks `(r, κ)`, so Eq. (5) holds for it with the refined sizes and block counts. -/
theorem equation10 {V : Type*} [Fintype V] [DecidableEq V]
    (b : V → β) (d : V → K) {e : β × K → β × K → ℕ} (he : IsUndirectedBlockMatrix e)
    (hoff : ∀ a c, a ≠ c → e a c ≤ blockSize (fun i => (b i, d i)) a *
      blockSize (fun i => (b i, d i)) c)
    (hdiag : ∀ a, e a a ≤ blockSize (fun i => (b i, d i)) a *
      (blockSize (fun i => (b i, d i)) a - 1)) :
    compactSimple (blockSize (fun i => (b i, d i))) e -
        stirlingErrorSimple (blockSize (fun i => (b i, d i))) e ≤
      log (simpleCount (fun i => (b i, d i)) e) ∧
    log (simpleCount (fun i => (b i, d i)) e) ≤ compactSimple (blockSize (fun i => (b i, d i))) e := by
  sorry

/-- The average degree of the vertices of a refined block `(r, κ)` is exactly `κ`
(`claim:refined_mean_degree`, Sec. III B): in every graph of the refined ensemble, the degrees of
the vertices of a block add up to `e_(r,κ) = ∑_{sκ'} e_(r,κ),(s,κ')`, which the label requires to
be `κ n_(r,κ)`. -/
theorem refined_mean_degree {V : Type*} [Fintype V] [DecidableEq V] {γ : Type*} [Fintype γ]
    [DecidableEq γ] (b : V → γ) (G : SimpleGraph V) (a : γ) :
    ∑ i with b i = a, ∑ j, simpleAdj G i j = ∑ c, blockEdges b (simpleAdj G) a c := by
  sorry

/-- Each expected degree `κ_i` is the mean of the degree of `i` over the ensemble
(`claim:soft_expected_degree`, Sec. III B): over the simple graphs with refined block counts `e`,
the degree of a vertex of block `a` averages `e_a / n_a`. -/
theorem soft_expected_degree {V : Type*} [Fintype V] [DecidableEq V] {γ : Type*} [Fintype γ]
    [DecidableEq γ] (b : V → γ) (e : γ → γ → ℕ) (i : V) :
    (∑ G : {G : SimpleGraph V // ∀ r s, blockEdges b (simpleAdj G) r s = e r s},
        (∑ j, simpleAdj G.1 i j : ℝ)) =
      ((∑ c, (e (b i) c : ℝ)) / blockSize b (b i)) * simpleCount b e := by
  sorry

/-- An expected degree is at most the number of vertices (`claim:powerlaw_inconsistent`,
Sec. III B): under the constraint (14) with `0 ≤ x ≤ n n'`, `κ ≤ N`; a distribution of expected
degrees with diverging moments is incompatible with a simple-graph ensemble. -/
theorem kappa_le_size {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hx : SoftConstraints κ n e x) (hbox : ∀ a c, 0 ≤ x a c ∧ x a c ≤ n a * n c) {a : β × K}
    (ha : 0 < n a) : κ a.2 ≤ ∑ c, n c := by
  sorry

/-- **Eqs. (12)-(14)** (`eq:fermi`, `eq:econst`, `eq:kconst`): at a maximizer of the entropy (10)
under the constraints (13)-(14), with every entry strictly between `0` and `n_a n_c`, there are
Lagrange multipliers `λ_rs` (symmetric) and `μ_(r,κ)` with
`x_(r,κ),(s,κ') = n_(r,κ) n_(s,κ') / (exp (λ_rs + μ_(r,κ) + μ_(s,κ')) + 1)`. -/
theorem equation12 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hn : ∀ a, 0 < n a) (hx : SoftConstraints κ n e x)
    (hint : ∀ a c, 0 < x a c ∧ x a c < n a * n c)
    (hmax : ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c ∧ y a c ≤ n a * n c) →
      softSimpleEntropy n y ≤ softSimpleEntropy n x) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, x a c = n a * n c / (exp (lam a.1 c.1 + mu a + mu c) + 1) := by
  sorry

/-- The classical limit of the Fermi factor (Sec. III B):
`|1 / (exp t + 1) - exp (-t)| ≤ exp (-2t)`, so `1/(exp t + 1) ≅ exp (-t)` when `exp t ≫ 1`. -/
theorem fermi_classical (t : ℝ) :
    |1 / (exp t + 1) - exp (-t)| ≤ exp (-2 * t) := by
  sorry

/-- **Eq. (15)** (`eq:classical_limit`): the classical limit satisfies the constraints (13) and
(14) exactly, and it is of the Boltzmann form `n_a n_c exp (-(λ_rs + μ_a + μ_c))` that Eq. (12)
takes when `exp (λ + μ + μ') ≫ 1`, with `λ_rs = ln (e_r e_s / e_rs)` and `μ_(r,κ) = -ln κ`. -/
theorem equation15 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e) :
    SoftConstraints κ n e (classicalLimit κ n e) ∧
      ∀ a c, 0 < e a.1 c.1 → classicalLimit κ n e a c =
        n a * n c * exp (-(log (rowSum e a.1 * rowSum e c.1 / e a.1 c.1) +
          -log (κ a.2) + -log (κ c.2))) := by
  sorry

/-- **Eq. (16)** (`eq:ssdu`): at the classical limit (15), the entropy (10) equals the right-hand
side of Eq. (16), when every argument of `H` is at most `1` (Eq. (19)) for the expected degrees
present in the blocks. -/
theorem equation16 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    (h19 : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κ k * κ k' ≤ rowSum e r * rowSum e s) :
    softSimpleEntropy n (classicalLimit κ n e) = softSimpleClassical κ n e := by
  sorry

/-- **Eqs. (17)-(18)** (`eq:sparse_limit`, `eq:ssdu_sparse`): if every term of the sum in (16)
satisfies `n_r n_s (e_rs/(e_r e_s))^{l+1} ⟨κ^{l+1}⟩_r ⟨κ^{l+1}⟩_s ≤ ε e_rs` (Eq. (17), with `≪`
made `≤ ε`), then (16) and (18) differ by at most `ε E`. -/
theorem equation18 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    {ε : ℝ} (h17 : ∀ r s (l : ℕ), coarseSize n r * coarseSize n s *
      (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) ≤ ε * e r s) :
    |softSimpleClassical κ n e - softSimpleSparse κ n e| ≤ ε * ((∑ r, ∑ s, e r s) / 2) := by
  sorry

/-- In the limit (18), the partition and the expected degrees contribute independent terms
(`claim:independent_terms`): for a fixed block matrix, (18) depends on the expected degrees only
through the numbers `N_κ` of vertices of each expected degree. -/
theorem independent_terms (κ : K → ℝ) {n n' : β × K → ℝ} (e : β → β → ℝ)
    (hN : ∀ k, ∑ r, n (r, k) = ∑ r, n' (r, k)) :
    softSimpleSparse κ n e = softSimpleSparse κ n' e := by
  sorry

/-- The last term of Eq. (18) as a Kullback–Leibler divergence, and as a mutual information
(`claim:kl_dc`): with `p_rs = e_rs / 2E` and `p_r = e_r / 2E`,
`(1/2) ∑_rs e_rs ln (e_rs / (e_r e_s)) = E ∑_rs p_rs ln (p_rs / (p_r p_s)) - E ln (2E)`; the sum
is the Kullback–Leibler divergence of `p` from `p_r p_s`, and, `e` being symmetric, the mutual
information of the blocks at the two ends of a random edge. -/
theorem kl_dc {e : β → β → ℝ} (he : ∀ r s, 0 ≤ e r s) (hE : 0 < ∑ r, ∑ s, e r s)
    (hrow : ∀ r s, 0 < e r s → 0 < rowSum e r * rowSum e s) :
    (1 / 2) * ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * rowSum e s)) =
      ((∑ r, ∑ s, e r s) / 2) *
          ∑ r, ∑ s, (e r s / ∑ t, ∑ u, e t u) *
            log ((e r s / ∑ t, ∑ u, e t u) /
              ((rowSum e r / ∑ t, ∑ u, e t u) * (rowSum e s / ∑ t, ∑ u, e t u))) -
        ((∑ r, ∑ s, e r s) / 2) * log (∑ r, ∑ s, e r s) := by
  sorry

/-- Poisson expected degrees have `⟨κ^l⟩ = O(⟨κ⟩^l)` (`claim:poisson`): for each `l` there is `C`
with `∑_k k^l e^{-μ} μ^k / k! ≤ C μ^l` for every mean `μ ≥ 1`. -/
theorem poisson_moment_le (l : ℕ) :
    ∃ C : ℝ, ∀ μ : ℝ, 1 ≤ μ →
      ∑' k : ℕ, (k : ℝ) ^ l * (exp (-μ) * μ ^ k / k.factorial) ≤ C * μ ^ l := by
  sorry

/-- With `⟨κ^l⟩_r = ⟨κ⟩_r^l` (`claim:poisson_lhs`), the left-hand side of Eq. (17) is
`e_rs^{l+1} / (n_r n_s)^l`, which is at most `ε^l e_rs` when `e_rs ≤ ε n_r n_s`. -/
theorem poisson_lhs {nr ns er es ers ε : ℝ} (hnr : 0 < nr) (hns : 0 < ns) (her : 0 < er)
    (hes : 0 < es) (hers : 0 ≤ ers) (l : ℕ) :
    nr * ns * (ers / (er * es)) ^ (l + 1) * (er / nr) ^ (l + 1) * (es / ns) ^ (l + 1) =
        ers ^ (l + 1) / (nr * ns) ^ l ∧
      (0 ≤ ε → ers ≤ ε * (nr * ns) → ers ^ (l + 1) / (nr * ns) ^ l ≤ ε ^ l * ers) := by
  sorry

/-- For a power law `n_κ ∝ κ^{-γ}`, the `l`-th moment diverges exactly when `l ≥ γ - 1`
(`claim:powerlaw`). -/
theorem powerlaw_moment_diverges (l γ : ℝ) :
    ¬ Summable (fun k : ℕ => (k : ℝ) ^ l * (k : ℝ) ^ (-γ)) ↔ γ - 1 ≤ l := by
  sorry

/-- **Eq. (19)** (`eq:kk_const`): the argument `e_rs κ κ' / (e_r e_s)` of `H` is at most `1`
exactly when `κ κ' ≤ e_r e_s / e_rs`, and the series of block pair `(r, s)` in Eq. (16) converges
exactly when this holds for every pair of expected degrees present in `r` and in `s`; the text
after Eq. (19) says "Eq. (18) will only converge", the series being that of Eq. (16). -/
theorem equation19 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParams κ n e)
    {r s : β} (hrs : 0 < e r s) :
    (∀ k k', (e r s * κ k * κ k' / (rowSum e r * rowSum e s) ≤ 1 ↔
      κ k * κ k' ≤ rowSum e r * rowSum e s / e r s)) ∧
    (Summable (fun l : ℕ => (e r s / (rowSum e r * rowSum e s)) ^ (l + 2) *
        degreeMoment κ n r (l + 2) * degreeMoment κ n s (l + 2) / ((l + 1) * (l + 2))) ↔
      ∀ k k', 0 < n (r, k) → 0 < n (s, k') → κ k * κ k' ≤ rowSum e r * rowSum e s / e r s) := by
  sorry

section Directed

variable (κin κout : K → ℝ)

/-- The classical limit of the directed ensemble, Eq. (20):
`x_(r,κ⁻,κ⁺),(s,κ'⁻,κ'⁺) = e_rs n n' κ⁺ κ'⁻ / (e_r⁺ e_s⁻)`, the refined label `k` carrying the
expected in-degree `κin k` and out-degree `κout k`. -/
noncomputable def classicalLimitDirected (n : β × K → ℝ) (e : β → β → ℝ) :
    β × K → β × K → ℝ :=
  fun a c => e a.1 c.1 * n a * n c * κout a.2 * κin c.2 /
    (rowSum e a.1 * ∑ t, e t c.1)

/-- The directed form of Eq. (10): `∑_ab n_a n_b H(x_ab / (n_a n_b))`. -/
noncomputable def softDirectedEntropy {ι : Type*} [Fintype ι] (n : ι → ℝ) (x : ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, n a * n b * binEntropy (x a b / (n a * n b))

/-- The right-hand side of Eq. (21). -/
noncomputable def softDirectedClassical (n : β × K → ℝ) (e : β → β → ℝ) : ℝ :=
  ∑ r, ∑ s, e r s - ∑ k, (∑ r, n (r, k)) * κout k * log (κout k) -
    ∑ k, (∑ r, n (r, k)) * κin k * log (κin k) -
    ∑ r, ∑ s, e r s * log (e r s / (rowSum e r * ∑ t, e t s)) -
    ∑ r, ∑ s, coarseSize n r * coarseSize n s *
      ∑' l : ℕ, (e r s / (rowSum e r * ∑ t, e t s)) ^ (l + 2) *
        degreeMoment κout n r (l + 2) * degreeMoment κin n s (l + 2) / ((l + 1) * (l + 2))

/-- The standing assumptions of the directed soft ensemble. -/
structure SoftParamsDirected (n : β × K → ℝ) (e : β → β → ℝ) : Prop where
  size_nonneg : ∀ a, 0 ≤ n a
  in_pos : ∀ k, 0 < κin k
  out_pos : ∀ k, 0 < κout k
  nonneg : ∀ r s, 0 ≤ e r s
  out_pos' : ∀ r, 0 < rowSum e r
  in_pos' : ∀ s, 0 < ∑ t, e t s
  out_consistent : ∀ r, ∑ k, κout k * n (r, k) = rowSum e r
  in_consistent : ∀ s, ∑ k, κin k * n (s, k) = ∑ t, e t s

/-- The directed soft ensemble is the directed standard ensemble on the refined blocks
`(r, κ⁻, κ⁺)`, so Eq. (9) holds for it (`claim:dir_soft`, "an expression equivalent to
Eq. (10)"). -/
theorem equation10_directed {V : Type*} [Fintype V] [DecidableEq V] (b : V → β) (d : V → K)
    {e : β × K → β × K → ℕ}
    (h : ∀ a c, e a c ≤ blockSize (fun i => (b i, d i)) a * blockSize (fun i => (b i, d i)) c) :
    compactDirected (blockSize (fun i => (b i, d i))) e -
        ∑ a, ∑ c, log (1 + blockSize (fun i => (b i, d i)) a * blockSize (fun i => (b i, d i)) c) ≤
      log (digraphCount (fun i => (b i, d i)) e) ∧
    log (digraphCount (fun i => (b i, d i)) e) ≤
      compactDirected (blockSize (fun i => (b i, d i))) e := by
  sorry

/-- **Eq. (20)** (`eq:dcorr`): the directed classical limit satisfies the constraints exactly,
`∑_{κκ'} x = e_rs`, out-degrees `∑_c x_ac = κ⁺ n_a`, in-degrees `∑_a x_ac = κ⁻ n_c`, and has the
Boltzmann form `n_a n_c exp (-(λ_rs + μ⁺_a + μ⁻_c))`. -/
theorem equation20 {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParamsDirected κin κout n e) :
    (∀ r s, ∑ k, ∑ k', classicalLimitDirected κin κout n e (r, k) (s, k') = e r s) ∧
      (∀ a, ∑ c, classicalLimitDirected κin κout n e a c = κout a.2 * n a) ∧
      (∀ c, ∑ a, classicalLimitDirected κin κout n e a c = κin c.2 * n c) ∧
      ∀ a c, 0 < e a.1 c.1 → classicalLimitDirected κin κout n e a c =
        n a * n c * exp (-(log (rowSum e a.1 * (∑ t, e t c.1) / e a.1 c.1) +
          -log (κout a.2) + -log (κin c.2))) := by
  sorry

/-- **Eq. (21)** (`eq:dsmdu`): at the directed classical limit (20), the directed entropy equals
the right-hand side of Eq. (21), when every argument of `H` is at most `1`. -/
theorem equation21 {n : β × K → ℝ} {e : β → β → ℝ} (hp : SoftParamsDirected κin κout n e)
    (h : ∀ r s k k', 0 < n (r, k) → 0 < n (s, k') →
      e r s * κout k * κin k' ≤ rowSum e r * ∑ t, e t s) :
    softDirectedEntropy n (classicalLimitDirected κin κout n e) =
      softDirectedClassical κin κout n e := by
  sorry

end Directed

end Peixoto2012
