module

public import Sbm.Karrer2011.Regroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Section II: the standard stochastic blockmodel

The likelihood of the standard blockmodel regrouped by blocks (Eq. (2)), its logarithm (Eq. (4)),
its maximum over the parameters (Eq. (5)) and its value there, the objective `L(G | g)` of Eq. (6)
as the profile log-likelihood, its forms as a Kullback–Leibler divergence (Eqs. (7), (8)), and the
modularity with the two null models (Eqs. (9)–(13)). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Karrer2011

variable {n K : ℕ}

/-- The number of edges between groups `r` and `s`: the edges between vertices `i < j` whose
groups are `r` and `s` in either order, and, when `r = s`, the self-edges of the vertices of
`r`. -/
def edgesBetween (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r s : Fin K) : ℕ :=
  (∑ i, ∑ j with i < j, if s(g i, g j) = s(r, s) then A i j else 0) +
    if r = s then ∑ i with g i = r, A i i / 2 else 0

/-- `m_rs` split into the pairs `i < j` with `g_i = r`, `g_j = s`, the pairs `i < j` with
`g_j = r`, `g_i = s`, and the diagonal, for a symmetric `A`. -/
theorem ssbm_blockEdges_split {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (r s : Fin K) :
    blockEdges A g r s =
      (∑ i, ∑ j with i < j, if g i = r ∧ g j = s then A i j else 0) +
        (∑ i, ∑ j with i < j, if g j = r ∧ g i = s then A i j else 0) +
        ∑ i, if g i = r ∧ g i = s then A i i else 0 := by
  rw [blockEdges, sum_pairs_split]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA.1 j i]


/-- **Equation (3)** (`karrer2011:eq:defsmrs`): `m_rs` is the number of edges between groups `r`
and `s`, or twice that number if `r = s`. -/
theorem equation3 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) (r s : Fin K) :
    blockEdges A g r s = if r = s then 2 * edgesBetween A g r s else edgesBetween A g r s := by
  rw [ssbm_blockEdges_split hA, edgesBetween]
  split_ifs with hrs
  · subst hrs
    have h1 : (∑ i, ∑ j with i < j, if s(g i, g j) = s(r, r) then A i j else 0) =
        ∑ i, ∑ j with i < j, if g i = r ∧ g j = r then A i j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [Sym2.eq_iff]
    have h2 : ∀ i j, (if g j = r ∧ g i = r then A i j else 0) =
        if g i = r ∧ g j = r then A i j else 0 := by
      intro i j; simp [and_comm]
    have h3 : (∑ i, if g i = r ∧ g i = r then A i i else 0) = 2 * ∑ i with g i = r, A i i / 2 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [and_self]
      split_ifs
      · exact (Nat.mul_div_cancel' (even_iff_two_dvd.mp (hA.2 i))).symm
      · rfl
    simp_rw [h1, h2, h3]
    ring
  · have h1 : ∀ i j, (if s(g i, g j) = s(r, s) then A i j else 0) =
        (if g i = r ∧ g j = s then A i j else 0) + if g j = r ∧ g i = s then A i j else 0 := by
      intro i j
      simp only [Sym2.eq_iff]
      by_cases h : g i = r ∧ g j = s
      · have : ¬ (g j = r ∧ g i = s) := fun h' => hrs (h.1.symm.trans h'.2)
        simp [h, this, hrs, Ne.symm hrs]
      · by_cases h' : g j = r ∧ g i = s
        · simp [h, h'.1, h'.2, hrs, Ne.symm hrs]
        · have h'' : ¬ (g i = s ∧ g j = r) := fun h'' => h' ⟨h''.2, h''.1⟩
          simp [h, h', h'']
    have h3 : (∑ i, if g i = r ∧ g i = s then A i i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp only [ite_eq_right_iff]; exact fun h => absurd (h.1.symm.trans h.2) hrs
    have h4 : (∑ i, ∑ j with i < j, if s(g i, g j) = s(r, s) then A i j else 0) =
        ∑ i, ∑ j with i < j, ((if g i = r ∧ g j = s then A i j else 0) +
          if g j = r ∧ g i = s then A i j else 0) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    rw [h4, h3]
    simp only [Finset.sum_add_distrib, add_zero]

/-- `∑_ij A_ij = 2m`: each edge between `i ≠ j` counts in `A_ij` and in `A_ji`, and each
self-edge counts twice in `A_ii`. -/
theorem ssbm_sum_adj {A : Fin n → Fin n → ℕ} (hA : IsAdj A) :
    ∑ i, ∑ j, A i j = 2 * numEdges A := by
  rw [sum_pairs_split, numEdges, mul_add, Finset.mul_sum (s := univ) (f := fun i => A i i / 2)]
  have h1 : ∑ i, ∑ j with i < j, A j i = ∑ i, ∑ j with i < j, A i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hA.1 j i
  have h2 : ∀ i, 2 * (A i i / 2) = A i i := fun i =>
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (hA.2 i))
  simp_rw [h1, h2]
  ring

/-- `∑_rs m_rs = ∑_ij A_ij`: each pair `(i, j)` counts in `m_rs` for the one pair `(r, s)` of its
groups. -/
theorem ssbm_sum_blockEdges (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) :
    ∑ r, ∑ s, blockEdges A g r s = ∑ i, ∑ j, A i j :=
  (sum_pairs_by_groups g (fun _ _ i j => A i j)).symm

/-- **Section II** (`karrer2011:total-edges`): `m = ½ ∑_rs m_rs` is the number of edges of the
network. -/
theorem sectionII_totalEdges {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    2 * numEdges A = ∑ r, ∑ s, blockEdges A g r s := by
  rw [ssbm_sum_blockEdges, ssbm_sum_adj hA]

/-- **Equation (2)** (`karrer2011:eq:likely2`): for a symmetric `ω`, the likelihood of Eq. (1)
regrouped by blocks. -/
theorem equation2 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    likelihoodNDC A ω g =
      (normalizer A : ℝ)⁻¹ * ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) *
        Real.exp (-(1 / 2 * ((groupSize g r : ℝ) * groupSize g s * ω r s))) := by
  rw [likelihoodNDC, prod_poisson_pairs A (rate := fun i j => ω (g i) (g j)) (fun i j => hsym _ _),
    prod_lt_mul_prod_diag_eq_rpow hA hsym hω g, mul_assoc]
  congr 1
  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [sum_pairs_eq_sum_groupSize g ω, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [nsmul_eq_mul]; push_cast; ring

/-- `m_rs = m_sr`, for a symmetric `A`. -/
theorem ssbm_blockEdges_symm {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (r s : Fin K) : blockEdges A g r s = blockEdges A g s r := by
  unfold blockEdges
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA.1 j i]
  exact if_congr and_comm rfl rfl

/-- If `m_rs > 0`, the groups `r` and `s` are not empty. -/
theorem ssbm_groupSize_pos_of_blockEdges_pos {A : Fin n → Fin n → ℕ} {g : Fin n → Fin K}
    {r s : Fin K} (h : 0 < blockEdges A g r s) : 0 < groupSize g r ∧ 0 < groupSize g s := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hij : g i = r ∧ g j = s := by
    by_contra hc
    exact hj (by simp [hc])
  exact ⟨Finset.card_pos.mpr ⟨i, by simp [hij.1]⟩, Finset.card_pos.mpr ⟨j, by simp [hij.2]⟩⟩

/-- If `n_r n_s = 0`, then `m_rs = 0`. -/
theorem ssbm_blockEdges_eq_zero {A : Fin n → Fin n → ℕ} {g : Fin n → Fin K} {r s : Fin K}
    (h : (groupSize g r : ℝ) * groupSize g s = 0) : blockEdges A g r s = 0 := by
  by_contra hm
  obtain ⟨hr, hs⟩ := ssbm_groupSize_pos_of_blockEdges_pos (Nat.pos_of_ne_zero hm)
  have : (0 : ℝ) < (groupSize g r : ℝ) * groupSize g s := by positivity
  exact this.ne' h

/-- `ω̂_rs = ω̂_sr`, for a symmetric `A`. -/
theorem ssbm_omegaHatNDC_symm {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (r s : Fin K) : omegaHatNDC A g r s = omegaHatNDC A g s r := by
  unfold omegaHatNDC
  rw [ssbm_blockEdges_symm hA, mul_comm (groupSize g r : ℝ)]

/-- `ω̂_rs > 0` where `m_rs > 0`. -/
theorem ssbm_omegaHatNDC_pos {A : Fin n → Fin n → ℕ} {g : Fin n → Fin K} {r s : Fin K}
    (h : 0 < blockEdges A g r s) : 0 < omegaHatNDC A g r s := by
  obtain ⟨hr, hs⟩ := ssbm_groupSize_pos_of_blockEdges_pos h
  unfold omegaHatNDC
  positivity

/-- The normalizer `∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)!` is positive. -/
theorem ssbm_normalizer_pos (A : Fin n → Fin n → ℕ) : 0 < normalizer A := by
  unfold normalizer
  positivity

/-- The factor `ω^{m/2} exp(-½ c)` of a pair of groups in Eq. (2) is positive when `ω > 0` or
`m = 0`. -/
theorem ssbm_factor_pos {ω m c : ℝ} (hpos : m ≠ 0 → 0 < ω) :
    0 < ω ^ (m / 2) * Real.exp (-(1 / 2 * c)) := by
  by_cases hm : m = 0
  · simp [hm, Real.exp_pos]
  · exact mul_pos (Real.rpow_pos_of_pos (hpos hm) _) (Real.exp_pos _)

/-- The logarithm of the factor of a pair of groups in Eq. (2):
`log (ω^{m/2} exp(-½ c)) = (m/2) log ω - c/2`, when `ω > 0` or `m = 0`. -/
theorem ssbm_log_factor {ω m c : ℝ} (hpos : m ≠ 0 → 0 < ω) :
    Real.log (ω ^ (m / 2) * Real.exp (-(1 / 2 * c))) = m / 2 * Real.log ω - 1 / 2 * c := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [Real.log_mul (Real.rpow_pos_of_pos (hpos hm) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (hpos hm), Real.log_exp]
    ring

/-- The likelihood of the standard blockmodel is positive for a symmetric nonnegative `ω` that is
positive wherever `m_rs > 0`. -/
theorem ssbm_likelihoodNDC_pos {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K)
    (hpos : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s) : 0 < likelihoodNDC A ω g := by
  rw [equation2 hA hsym hω g]
  have hN : (0 : ℝ) < normalizer A := by exact_mod_cast ssbm_normalizer_pos A
  refine mul_pos (inv_pos.mpr hN) (Finset.prod_pos fun r _ => Finset.prod_pos fun s _ => ?_)
  refine ssbm_factor_pos fun hm => hpos r s (Nat.pos_of_ne_zero ?_)
  intro h0
  exact hm (by simp [h0])

/-- `ω̂_rs ≥ 0`. -/
theorem ssbm_omegaHatNDC_nonneg (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r s : Fin K) :
    0 ≤ omegaHatNDC A g r s := by
  unfold omegaHatNDC
  positivity

/-- The likelihood of the standard blockmodel at the parameters `ω̂` of Eq. (5) is positive. -/
theorem ssbm_likelihoodNDC_omegaHat_pos {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (g : Fin n → Fin K) : 0 < likelihoodNDC A (omegaHatNDC A g) g :=
  ssbm_likelihoodNDC_pos hA (ssbm_omegaHatNDC_symm hA g) (ssbm_omegaHatNDC_nonneg A g) g
    fun _ _ => ssbm_omegaHatNDC_pos

/-- The maximization of Eq. (5), term by term: for `c ≥ 0`, `w ≥ 0` and `m ≥ 0`, with `w > 0` and
`c > 0` when `m > 0`, the concave function `w ↦ m log w - c w` is largest at `ŵ = m / c`, where its
derivative `m / w - c` vanishes. For `m > 0` this is `m` times the tangent line of the logarithm at
`ŵ`, `log w ≤ log ŵ + w / ŵ - 1`. -/
theorem ssbm_term_le {m c w : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hw : 0 ≤ w) (hwpos : 0 < m → 0 < w)
    (hcpos : 0 < m → 0 < c) :
    m * Real.log w - c * w ≤ m * Real.log (m / c) - c * (m / c) := by
  rcases hm.eq_or_lt with h0 | hm'
  · subst h0
    simp only [zero_div, zero_mul, Real.log_zero, mul_zero, zero_sub, sub_zero, neg_nonpos]
    exact mul_nonneg hc hw
  · have hw' := hwpos hm'
    have hc' := hcpos hm'
    have hhat : 0 < m / c := div_pos hm' hc'
    have htan := Real.log_le_sub_one_of_pos (div_pos hw' hhat)
    rw [Real.log_div hw'.ne' hhat.ne'] at htan
    have h1 : m * (w / (m / c)) = c * w := by field_simp
    have h2 : c * (m / c) = m := by field_simp
    rw [h2]
    have := mul_le_mul_of_nonneg_left htan hm
    nlinarith [this, h1]

/-- **Equation (4)** (`karrer2011:eq:loglikely0`): the logarithm of the likelihood, up to a term
that depends on the multigraph alone. The paper writes `log P(G | ω, g)` for the right-hand side;
the identity holds for `2 log P(G | ω, g)`: the factor `1/2` that the paper drops is a factor,
not an additive constant. The maximum is at the same parameters. Stated for nonnegative `ω` that
is positive wherever `m_rs > 0`, which contains the paper's positive `ω` (where `log ω_rs` is
defined) and the maximum-likelihood `ω̂` of Eq. (5). -/
theorem equation4 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K)
    (hpos : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s) :
    2 * Real.log (likelihoodNDC A ω g) =
      (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) -
        (groupSize g r : ℝ) * groupSize g s * ω r s)) - 2 * Real.log (normalizer A) := by
  have hN : (0 : ℝ) < normalizer A := by exact_mod_cast ssbm_normalizer_pos A
  have hpos' : ∀ r s, (blockEdges A g r s : ℝ) ≠ 0 → 0 < ω r s := fun r s hm =>
    hpos r s (Nat.pos_of_ne_zero fun h0 => hm (by simp [h0]))
  have hfac : ∀ r s, 0 < ω r s ^ ((blockEdges A g r s : ℝ) / 2) *
      Real.exp (-(1 / 2 * ((groupSize g r : ℝ) * groupSize g s * ω r s))) :=
    fun r s => ssbm_factor_pos (hpos' r s)
  rw [equation2 hA hsym hω g, Real.log_mul (inv_pos.mpr hN).ne'
      (Finset.prod_pos fun r _ => Finset.prod_pos fun s _ => hfac r s).ne',
    Real.log_inv, Real.log_prod fun r _ => (Finset.prod_pos fun s _ => hfac r s).ne']
  simp_rw [Real.log_prod fun s _ => (hfac _ s).ne']
  have hlog : ∀ r s, Real.log (ω r s ^ ((blockEdges A g r s : ℝ) / 2) *
      Real.exp (-(1 / 2 * ((groupSize g r : ℝ) * groupSize g s * ω r s)))) =
      (blockEdges A g r s : ℝ) / 2 * Real.log (ω r s) -
        1 / 2 * ((groupSize g r : ℝ) * groupSize g s * ω r s) :=
    fun r s => ssbm_log_factor (hpos' r s)
  simp_rw [hlog]
  rw [mul_add, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have : ∀ r s, 2 * ((blockEdges A g r s : ℝ) / 2 * Real.log (ω r s) -
      1 / 2 * ((groupSize g r : ℝ) * groupSize g s * ω r s)) =
      (blockEdges A g r s : ℝ) * Real.log (ω r s) - (groupSize g r : ℝ) * groupSize g s * ω r s :=
    fun r s => by ring
  simp_rw [this]
  ring

/-- **Equation (5)** (`karrer2011:eq:5`): `ω̂_rs = m_rs / (n_r n_s)` maximizes the
likelihood of the standard blockmodel over the symmetric nonnegative parameters. -/
theorem equation5 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodNDC A ω g ≤ likelihoodNDC A (omegaHatNDC A g) g := by
  have hL' := ssbm_likelihoodNDC_omegaHat_pos hA g
  by_cases h : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s
  · have hL := ssbm_likelihoodNDC_pos hA hsym hω g h
    rw [← Real.log_le_log_iff hL hL']
    have e1 := equation4 hA hsym hω g h
    have e2 := equation4 hA (ssbm_omegaHatNDC_symm hA g) (ssbm_omegaHatNDC_nonneg A g) g
      fun _ _ => ssbm_omegaHatNDC_pos
    suffices hsum : (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) -
        (groupSize g r : ℝ) * groupSize g s * ω r s)) ≤
        ∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (omegaHatNDC A g r s) -
          (groupSize g r : ℝ) * groupSize g s * omegaHatNDC A g r s) by linarith
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
    have hpos : (0 : ℝ) < blockEdges A g r s → 0 < blockEdges A g r s := fun hm => by
      exact_mod_cast hm
    exact ssbm_term_le (by positivity) (by positivity) (hω r s) (fun hm => h r s (hpos hm))
      fun hm => by
        obtain ⟨hr, hs⟩ := ssbm_groupSize_pos_of_blockEdges_pos (hpos hm)
        positivity
  · push Not at h
    obtain ⟨r, s, hm, hω0⟩ := h
    have hz : ω r s = 0 := le_antisymm hω0 (hω r s)
    have hL0 : likelihoodNDC A ω g = 0 := by
      rw [equation2 hA hsym hω g]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ r)
        (Finset.prod_eq_zero (Finset.mem_univ s) ?_))
      rw [hz, Real.zero_rpow (by positivity), zero_mul]
    rw [hL0]
    exact hL'.le

/-- The parameters `ω̂` of Eq. (5) are symmetric and nonnegative. -/
theorem omegaHatNDC_symm_nonneg {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    (∀ r s, omegaHatNDC A g r s = omegaHatNDC A g s r) ∧ ∀ r s, 0 ≤ omegaHatNDC A g r s := by
  exact ⟨ssbm_omegaHatNDC_symm hA g, ssbm_omegaHatNDC_nonneg A g⟩

/-- **Section II** (`karrer2011:value-ndc`): the value of the right-hand side of Eq. (4) at
`ω̂` is `∑_rs m_rs log (m_rs / (n_r n_s)) - 2m`. -/
theorem sectionII_maxValue {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    ∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (omegaHatNDC A g r s) -
        (groupSize g r : ℝ) * groupSize g s * omegaHatNDC A g r s) =
      objectiveNDC A g - 2 * numEdges A := by
  simp_rw [Finset.sum_sub_distrib]
  have h1 : ∀ r s, (groupSize g r : ℝ) * groupSize g s * omegaHatNDC A g r s =
      blockEdges A g r s := by
    intro r s
    unfold omegaHatNDC
    by_cases h0 : (groupSize g r : ℝ) * groupSize g s = 0
    · rw [h0, ssbm_blockEdges_eq_zero h0]
      simp
    · exact mul_div_cancel₀ _ h0
  simp_rw [h1]
  have h2 : (∑ r, ∑ s, (blockEdges A g r s : ℝ)) = 2 * numEdges A := by
    exact_mod_cast (sectionII_totalEdges hA g).symm
  rw [h2]
  rfl

/-- **Equation (6)** (`karrer2011:eq:loglikely1`): the maximum of the log-likelihood over the
parameters is `L(G | g) / 2`, up to a term that depends on the multigraph alone. -/
theorem equation6 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    Real.log (likelihoodNDC A (omegaHatNDC A g) g) =
      objectiveNDC A g / 2 - numEdges A - Real.log (normalizer A) := by
  have e := equation4 hA (omegaHatNDC_symm_nonneg hA g).1 (omegaHatNDC_symm_nonneg hA g).2 g
    fun _ _ => ssbm_omegaHatNDC_pos
  rw [sectionII_maxValue hA g] at e
  linarith

/-- **Section II** (`karrer2011:profile-ndc`): the maximum of `L(G | g)` over the group
assignments gives the most likely assignment: an assignment `g` of largest objective, with its
parameters `ω̂`, maximizes the likelihood over all assignments and all symmetric nonnegative
parameters. -/
theorem sectionII_mostLikely {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {g : Fin n → Fin K}
    (hg : ∀ g' : Fin n → Fin K, objectiveNDC A g' ≤ objectiveNDC A g) (g' : Fin n → Fin K)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodNDC A ω g' ≤ likelihoodNDC A (omegaHatNDC A g) g := by
  refine (equation5 hA g' hsym hω).trans ?_
  rw [← Real.log_le_log_iff (ssbm_likelihoodNDC_omegaHat_pos hA g')
    (ssbm_likelihoodNDC_omegaHat_pos hA g), equation6 hA g', equation6 hA g]
  linarith [hg g']

/-- The Kullback–Leibler divergence `∑_rs p(r,s) log (p(r,s) / q(r,s))` of `p` from `q`, for
distributions on pairs of groups. -/
noncomputable def klDivergence (p q : Fin K → Fin K → ℝ) : ℝ :=
  ∑ r, ∑ s, p r s * Real.log (p r s / q r s)

/-- `p_1(r, s) = n_r n_s / n²`, the distribution of the groups at the ends of an edge placed at
random without regard for the groups. -/
noncomputable def randomEndDist (g : Fin n → Fin K) (r s : Fin K) : ℝ :=
  (groupSize g r : ℝ) * groupSize g s / (n : ℝ) ^ 2

/-- `∑_rs p_K(r, s) = ∑_rs m_rs / 2m = 1`, by `∑_rs m_rs = 2m`. -/
theorem ssbm_sum_edgeEndDist {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) : ∑ r, ∑ s, edgeEndDist A g r s = 1 := by
  have hM : (0 : ℝ) < 2 * numEdges A := by positivity
  unfold edgeEndDist
  simp_rw [← Finset.sum_div]
  rw [div_eq_one_iff_eq hM.ne']
  exact_mod_cast (sectionII_totalEdges hA g).symm

/-- `n_r ≤ n`. -/
theorem ssbm_groupSize_le (g : Fin n → Fin K) (r : Fin K) : groupSize g r ≤ n := by
  unfold groupSize
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `∑_r n_r = n`. -/
theorem ssbm_sum_groupSize (g : Fin n → Fin K) : ∑ r, groupSize g r = n := by
  unfold groupSize
  rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (g i))]
  simp

/-- A network with an edge has a vertex. -/
theorem ssbm_pos_of_numEdges_pos {A : Fin n → Fin n → ℕ} (hm : 0 < numEdges A) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [numEdges] at hm
  · exact h

/-- A term of the left-hand side of Eq. (7): `p_K(r,s) log (p_K(r,s) / (n_r n_s / n²))` is
`m_rs log (m_rs / (n_r n_s)) / 2m + p_K(r,s) log (n² / 2m)`, by
`log ((m_rs / 2m) / (n_r n_s / n²)) = log (m_rs / (n_r n_s)) + log (n² / 2m)` when `m_rs > 0`;
both sides are `0` when `m_rs = 0`. -/
theorem ssbm_kl_term {A : Fin n → Fin n → ℕ} (hm : 0 < numEdges A) (g : Fin n → Fin K)
    (r s : Fin K) :
    edgeEndDist A g r s *
        Real.log (edgeEndDist A g r s / ((groupSize g r : ℝ) * groupSize g s / (n : ℝ) ^ 2)) =
      (blockEdges A g r s : ℝ) *
          Real.log (blockEdges A g r s / ((groupSize g r : ℝ) * groupSize g s)) /
          (2 * numEdges A) +
        edgeEndDist A g r s * Real.log ((n : ℝ) ^ 2 / (2 * numEdges A)) := by
  unfold edgeEndDist
  rcases Nat.eq_zero_or_pos (blockEdges A g r s) with h0 | hpos
  · simp [h0]
  · obtain ⟨hr, hs⟩ := ssbm_groupSize_pos_of_blockEdges_pos hpos
    have hn : 0 < n := hr.trans_le (ssbm_groupSize_le g r)
    have hM : (0 : ℝ) < 2 * numEdges A := by positivity
    have hsplit : (blockEdges A g r s : ℝ) / (2 * numEdges A) /
        ((groupSize g r : ℝ) * groupSize g s / (n : ℝ) ^ 2) =
        (blockEdges A g r s : ℝ) / ((groupSize g r : ℝ) * groupSize g s) *
          ((n : ℝ) ^ 2 / (2 * numEdges A)) := by
      field_simp
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
    ring

/-- **Equation (7)** (`karrer2011:eq:kl`): `L(G | g)` up to a positive factor and an additive
constant, `∑_rs (m_rs / 2m) log ((m_rs / 2m) / (n_r n_s / n²)) = L(G | g) / 2m + log (n² / 2m)`. -/
theorem equation7 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    ∑ r, ∑ s, edgeEndDist A g r s *
        Real.log (edgeEndDist A g r s / ((groupSize g r : ℝ) * groupSize g s / (n : ℝ) ^ 2)) =
      objectiveNDC A g / (2 * numEdges A) + Real.log ((n : ℝ) ^ 2 / (2 * numEdges A)) := by
  simp_rw [ssbm_kl_term hm g, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    ssbm_sum_edgeEndDist hA hm g, one_mul]
  rfl

/-- **Equation (8)** (`karrer2011:eq:8`): the left-hand side of Eq. (7) is the Kullback–Leibler
divergence of `p_K` from `p_1`, which is a probability distribution. -/
theorem equation8 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    klDivergence (edgeEndDist A g) (randomEndDist g) =
        objectiveNDC A g / (2 * numEdges A) + Real.log ((n : ℝ) ^ 2 / (2 * numEdges A)) ∧
      ∑ r, ∑ s, randomEndDist g r s = 1 := by
  refine ⟨equation7 hA hm g, ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast ssbm_pos_of_numEdges_pos hm
  unfold randomEndDist
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum : (∑ r, (groupSize g r : ℝ)) = n := by exact_mod_cast ssbm_sum_groupSize g
  rw [hsum]
  field_simp

/-- **Section II** (`karrer2011:pk-edge`): `p_K(r, s) = m_rs / 2m` is the joint distribution of
the groups `X`, `Y` at the two ends of an edge chosen uniformly at random, `X` at an end chosen at
random: an edge between `i ≠ j` gives `(g_i, g_j)` and `(g_j, g_i)` with probability `1/2` each, a
self-edge at `i` gives `(g_i, g_i)`. In particular `∑_rs p_K(r, s) = 1`. -/
theorem sectionII_edgeEndDist {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    (∀ r s, edgeEndDist A g r s =
      ((∑ i, ∑ j with i < j, (A i j : ℝ) *
          ((if g i = r ∧ g j = s then 1 / 2 else 0) + (if g j = r ∧ g i = s then 1 / 2 else 0))) +
        ∑ i, ((A i i / 2 : ℕ) : ℝ) * (if g i = r ∧ g i = s then 1 else 0)) / numEdges A) ∧
      ∑ r, ∑ s, edgeEndDist A g r s = 1 := by
  refine ⟨fun r s => ?_, ssbm_sum_edgeEndDist hA hm g⟩
  have hsplit := congrArg (Nat.cast : ℕ → ℝ) (ssbm_blockEdges_split hA g r s)
  push_cast at hsplit
  have h1 : ∀ i j, (A i j : ℝ) *
      ((if g i = r ∧ g j = s then 1 / 2 else 0) + (if g j = r ∧ g i = s then 1 / 2 else 0)) =
      ((if g i = r ∧ g j = s then (A i j : ℝ) else 0) +
        if g j = r ∧ g i = s then (A i j : ℝ) else 0) / 2 := by
    intro i j
    split_ifs <;> ring
  have h2 : ∀ i, ((A i i / 2 : ℕ) : ℝ) * (if g i = r ∧ g i = s then 1 else 0) =
      (if g i = r ∧ g i = s then (A i i : ℝ) else 0) / 2 := by
    intro i
    rw [Nat.cast_div (even_iff_two_dvd.mp (hA.2 i)) two_ne_zero]
    split_ifs <;> push_cast <;> ring
  simp_rw [h1, h2, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [edgeEndDist, hsplit]
  have hM : (0 : ℝ) < numEdges A := by exact_mod_cast hm
  field_simp

/-- `∑_ij c δ_{g_i,r} δ_{g_j,s} = n_r n_s c`. -/
theorem ssbm_sum_indicator_const (g : Fin n → Fin K) (r s : Fin K) (c : ℝ) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then c else 0) = (groupSize g r : ℝ) * groupSize g s * c := by
  have hrow : ∀ i, (∑ j, if g i = r ∧ g j = s then c else 0) =
      if g i = r then (groupSize g s : ℝ) * c else 0 := by
    intro i
    split_ifs with hi
    · simp only [hi, true_and]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, groupSize]
    · simp [hi]
  simp_rw [hrow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← groupSize, mul_assoc]

/-- **Section II** (`karrer2011:p1-random`): `p_1(r, s)` is the expected distribution of the groups
at the ends of an edge when the edges are placed at random without regard for the groups: in the
blockmodel with a constant `ω = c > 0`, the expected number of edge ends `m_rs` over the expected
`2m` is `n_r n_s / n²`. -/
theorem sectionII_p1Random (hn : 0 < n) {c : ℝ} (hc : 0 < c) (g : Fin n → Fin K) (r s : Fin K) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then ∫ A, (A i j : ℝ) ∂(sbmNDC (fun _ _ => c) g) else 0) /
        (∑ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmNDC (fun _ _ => c) g)) =
      randomEndDist g r s := by
  have hmean := (sectionII_selfEdgeMean (ω := fun _ _ => c) (fun _ _ => rfl) (fun _ _ => hc.le)
    g).1
  simp_rw [hmean]
  rw [ssbm_sum_indicator_const]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold randomEndDist
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- **Section II** (`karrer2011:kl-asym`): the Kullback–Leibler divergence is not symmetric. -/
theorem sectionII_klNotSymm :
    ∃ p q : Fin 2 → Fin 2 → ℝ, (∀ r s, 0 < p r s) ∧ (∀ r s, 0 < q r s) ∧
      ∑ r, ∑ s, p r s = 1 ∧ ∑ r, ∑ s, q r s = 1 ∧ klDivergence p q ≠ klDivergence q p := by
  refine ⟨![![1 / 2, 1 / 4], ![1 / 8, 1 / 8]], ![![1 / 8, 1 / 2], ![1 / 4, 1 / 8]], ?_, ?_, ?_, ?_,
    ?_⟩
  · intro r s
    fin_cases r <;> fin_cases s <;> norm_num
  · intro r s
    fin_cases r <;> fin_cases s <;> norm_num
  · simp only [Fin.sum_univ_two]
    norm_num
  · simp only [Fin.sum_univ_two]
    norm_num
  · have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h12 : Real.log (1 / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have h14 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, h4]
    have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    simp only [klDivergence, Fin.sum_univ_two]
    norm_num [h4]
    rw [h12, h14]
    intro h
    linarith

/-- **Section II** (`karrer2011:kl-bits`): with logarithms to base 2, the Kullback–Leibler
divergence is the expected number of extra bits to encode `X` and `Y` with the code lengths
`-log₂ q` of the wrong distribution `q` instead of those of `p`: the cross-entropy minus the
entropy. -/
theorem sectionII_klBits {p q : Fin K → Fin K → ℝ} (hp : ∀ r s, 0 < p r s)
    (hq : ∀ r s, 0 < q r s) :
    (∑ r, ∑ s, p r s * -Real.logb 2 (q r s)) - (∑ r, ∑ s, p r s * -Real.logb 2 (p r s)) =
      klDivergence p q / Real.log 2 := by
  unfold klDivergence
  simp_rw [Real.logb, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Real.log_div (hp r s).ne' (hq r s).ne']
  ring

/-- The modularity `Q(g) = (1/2m) ∑_ij [A_ij - P_ij] δ(g_i, g_j)` with null model `P`, Eq. (9). -/
noncomputable def modularity (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K)
    (P : Fin n → Fin n → ℝ) : ℝ :=
  1 / (2 * numEdges A) * ∑ i, ∑ j, if g i = g j then (A i j - P i j) else 0

/-- The modularity with a null model `P` as a sum over the groups,
`Q(g) = ∑_r [p_K(r, r) - (1/2m) ∑_ij P_ij δ_{g_i,r} δ_{g_j,r}]`: the Kronecker delta
`δ(g_i, g_j)` is `∑_r δ_{g_i,r} δ_{g_j,r}`. -/
theorem ssbm_modularity_eq (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K)
    (P : Fin n → Fin n → ℝ) :
    modularity A g P =
      ∑ r, (edgeEndDist A g r r -
        (∑ i, ∑ j, if g i = r ∧ g j = r then P i j else 0) / (2 * numEdges A)) := by
  have hδ : ∀ i j (x : ℝ), (if g i = g j then x else 0) =
      ∑ r, if g i = r ∧ g j = r then x else 0 := by
    intro i j x
    rw [Finset.sum_eq_single (g i) (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
    by_cases h : g i = g j
    · simp [h]
    · simp [h, Ne.symm h]
  unfold modularity edgeEndDist
  simp_rw [hδ]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hite : ∀ i j, (if g i = r ∧ g j = r then (A i j : ℝ) - P i j else 0) =
      (if g i = r ∧ g j = r then (A i j : ℝ) else 0) - if g i = r ∧ g j = r then P i j else 0 := by
    intro i j
    split_ifs <;> ring
  simp_rw [hite, Finset.sum_sub_distrib]
  push_cast [blockEdges]
  ring

/-- **Equation (10)** (`karrer2011:eq:10`): with the constant null model `P_ij = 2m / n²` (the
constant with the network's expected number of edges), the modularity is
`∑_r [p_K(r, r) - p_1(r, r)]`. -/
theorem equation10 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    modularity A g (fun _ _ => 2 * numEdges A / (n : ℝ) ^ 2) =
      ∑ r, (edgeEndDist A g r r - randomEndDist g r r) := by
  rw [ssbm_modularity_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ssbm_sum_indicator_const]
  have hn : (0 : ℝ) < n := by exact_mod_cast ssbm_pos_of_numEdges_pos hm
  have hM : (0 : ℝ) < numEdges A := by exact_mod_cast hm
  unfold randomEndDist
  field_simp

/-- The pair `{i, j}` as an index `p` with `p.1 ≤ p.2` of the numbers of edges of
`poissonMultigraph`: `(i, j)` if `i ≤ j`, `(j, i)` otherwise. -/
def ssbm_pairOf (i j : Fin n) : {p : Fin n × Fin n // p.1 ≤ p.2} :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), (not_le.mp h).le⟩

/-- For `j ≠ i`, the entry `A_ij` of the adjacency matrix of the numbers of edges `c` is the
number of edges of the pair `{i, j}`. -/
theorem ssbm_adjOfCounts_pairOf (c : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ) {i j : Fin n}
    (hj : j ≠ i) : adjOfCounts c i j = c (ssbm_pairOf i j) := by
  unfold adjOfCounts ssbm_pairOf
  by_cases h : i ≤ j
  · simp [h, Ne.symm hj]
  · simp [h]

/-- The pair `{i, j}` of `j ≠ i` is not a self-pair. -/
theorem ssbm_pairOf_ne {i j : Fin n} (hj : j ≠ i) :
    (ssbm_pairOf i j).1.1 ≠ (ssbm_pairOf i j).1.2 := by
  unfold ssbm_pairOf
  by_cases h : i ≤ j
  · simp [h, Ne.symm hj]
  · simp [h, hj]

/-- The pairs `{i, j}`, `j ≠ i`, are distinct. -/
theorem ssbm_pairOf_injOn (i : Fin n) :
    Set.InjOn (ssbm_pairOf i) (univ.filter fun j => j ≠ i : Finset (Fin n)) := by
  intro j hj j' hj' heq
  have hj : j ≠ i := by simpa using hj
  have hj' : j' ≠ i := by simpa using hj'
  unfold ssbm_pairOf at heq
  by_cases h : i ≤ j <;> by_cases h' : i ≤ j' <;>
    simp only [h, h', dite_true, dite_false, Subtype.mk.injEq, Prod.mk.injEq] at heq
  · exact heq.2
  · exact absurd heq.1.symm hj'
  · exact absurd heq.1 hj
  · exact heq.1

/-- **Section II** (`karrer2011:er-poisson`): in the blockmodel with a constant `ω = c`, the
multigraph version of the Erdős–Rényi random graph, the number of edges from a vertex to the
other vertices is Poisson, of mean `(n - 1) c`. (Its degree also counts twice each self-edge,
whose number is Poisson of mean `c / 2`.) -/
theorem sectionII_erPoisson {c : ℝ} (hc : 0 ≤ c) (g : Fin n → Fin K) (i : Fin n) :
    (sbmNDC (fun _ _ => c) g).map (fun A => ∑ j with j ≠ i, A i j) =
      poissonMeasure (((n : ℝ) - 1) * c).toNNReal := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
  set S : Finset (Fin n) := univ.filter fun j => j ≠ i
  have hcomp : (fun A : Fin n → Fin n → ℕ => ∑ j with j ≠ i, A i j) ∘ adjOfCounts =
      fun c' => ∑ p ∈ S.image (ssbm_pairOf i), c' p := by
    funext c'
    rw [Function.comp_apply, Finset.sum_image (ssbm_pairOf_injOn i)]
    exact Finset.sum_congr rfl fun j hj =>
      ssbm_adjOfCounts_pairOf c' (Finset.mem_filter.mp hj).2
  unfold sbmNDC poissonMultigraph
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hcomp,
    map_sum_pi_poissonMeasure, Finset.sum_image (ssbm_pairOf_injOn i)]
  congr 1
  have hrate : ∀ j ∈ S,
      (if (ssbm_pairOf i j).1.1 = (ssbm_pairOf i j).1.2 then c / 2 else c).toNNReal =
        c.toNNReal := fun j hj => by
    simp [ssbm_pairOf_ne (Finset.mem_filter.mp hj).2]
  have hS : S.card = n - 1 := by
    rw [show S = univ.erase i from Finset.filter_ne' _ _,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hrate, Finset.sum_const, hS, nsmul_eq_mul]
  apply NNReal.eq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hc,
    Real.coe_toNNReal _ (mul_nonneg (by linarith) hc), NNReal.coe_natCast, Nat.cast_sub hn,
    Nat.cast_one]

/-- **Section II** (`karrer2011:degree-null`): the null model `P_ij = k_i k_j / 2m` fixes the
expected degrees to those of the network: `∑_j k_i k_j / 2m = k_i`. -/
theorem sectionII_degreeNullModel {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (i : Fin n) :
    ∑ j, (degree A i : ℝ) * degree A j / (2 * numEdges A) = degree A i := by
  have hsum : ∑ j, (degree A j : ℝ) = 2 * numEdges A := by
    exact_mod_cast ssbm_sum_adj hA
  have hM : (0 : ℝ) < numEdges A := by exact_mod_cast hm
  rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
  field_simp

/-- **Equation (11)** (`karrer2011:eq:11`): with the null model `P_ij = k_i k_j / 2m`, the
distribution of the groups at the ends of an edge is `κ_r κ_s / (2m)²`. -/
theorem equation11 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) (r s : Fin K) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then
        (degree A i : ℝ) * degree A j / (2 * numEdges A) else 0) / (2 * numEdges A) =
      (groupDegree A g r : ℝ) / (2 * numEdges A) * (groupDegree A g s / (2 * numEdges A)) := by
  have hterm : ∀ i j, (if g i = r ∧ g j = s then
      (degree A i : ℝ) * degree A j / (2 * numEdges A) else 0) =
      (if g i = r then (degree A i : ℝ) else 0) * (if g j = s then (degree A j : ℝ) else 0) /
        (2 * numEdges A) := by
    intro i j
    by_cases hi : g i = r <;> by_cases hj : g j = s <;> simp [hi, hj]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul_sum, ← Finset.sum_filter]
  push_cast [groupDegree]
  ring

/-- **Equation (12)** (`karrer2011:eq:defskappa`): `κ_r = ∑_s m_rs`, the number of edge ends
(stubs) at the vertices of group `r`, which counts two stubs for each edge inside `r`. -/
theorem equation12 (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r : Fin K) :
    groupDegree A g r = ∑ s, blockEdges A g r s := by
  unfold groupDegree blockEdges degree
  rw [Finset.sum_filter]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  by_cases hi : g i = r
  · simp [hi]
  · simp [hi]

/-- **Equation (13)** (`karrer2011:eq:13`): with the null model `P_ij = k_i k_j / 2m`, the
modularity is `∑_r [p_K(r, r) - p_degree(r, r)]`. -/
theorem equation13 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    modularity A g (fun i j => (degree A i : ℝ) * degree A j / (2 * numEdges A)) =
      ∑ r, (edgeEndDist A g r r -
        (groupDegree A g r : ℝ) / (2 * numEdges A) * (groupDegree A g r / (2 * numEdges A))) := by
  rw [ssbm_modularity_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [equation11 hA hm g r r]

end Karrer2011
