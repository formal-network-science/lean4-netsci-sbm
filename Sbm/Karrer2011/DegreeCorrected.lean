module

public import Sbm.Karrer2011.StandardSBM

/-! # Section III: the degree-corrected stochastic blockmodel

The scale of the degree parameters, the constraint of Eq. (15) and its meaning, the likelihood
regrouped by blocks (Eq. (16)), its logarithm (Eq. (17)), its maximum (Eq. (18)), the expected
block edge counts and degrees at the maximum (Eqs. (19), (20)), the value of the maximum
(Eqs. (21), (22)), the objective `L(G | g)` of Eq. (23) as the profile log-likelihood, and its form
as a mutual information (Eq. (24)). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Karrer2011

variable {n K : ℕ}

/-- `m_rs = m_sr` for a symmetric adjacency matrix. -/
theorem dc_blockEdges_comm {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (r s : Fin K) : blockEdges A g r s = blockEdges A g s r := by
  unfold blockEdges
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    if_congr and_comm (hA.1 j i) rfl

/-- `m_rs ≤ κ_r`: the stubs of group `r` include the `m_rs` stubs whose edges lead to group
`s`. -/
theorem dc_blockEdges_le_groupDegree (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r s : Fin K) :
    blockEdges A g r s ≤ groupDegree A g r := by
  rw [equation12]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- `k_i ≤ κ_{g_i}`. -/
theorem dc_degree_le_groupDegree (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) :
    degree A i ≤ groupDegree A g (g i) :=
  Finset.single_le_sum (f := degree A) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

/-- If `m_rs > 0`, then `κ_r > 0` and `κ_s > 0`. -/
theorem dc_groupDegree_pos_of_blockEdges_pos {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    {g : Fin n → Fin K} {r s : Fin K} (h : 0 < blockEdges A g r s) :
    0 < groupDegree A g r ∧ 0 < groupDegree A g s := by
  refine ⟨h.trans_le (dc_blockEdges_le_groupDegree A g r s), ?_⟩
  rw [dc_blockEdges_comm hA] at h
  exact h.trans_le (dc_blockEdges_le_groupDegree A g s r)

/-- A group of positive total degree has a vertex: `κ_r > 0` implies `n_r > 0`. -/
theorem dc_groupSize_pos_of_groupDegree_pos {A : Fin n → Fin n → ℕ} {g : Fin n → Fin K}
    {r : Fin K} (h : 0 < groupDegree A g r) : 0 < groupSize g r :=
  Finset.card_pos.mpr (Finset.nonempty_of_sum_ne_zero h.ne')

/-- The normalizer `∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)!` is positive. -/
theorem dc_normalizer_pos (A : Fin n → Fin n → ℕ) : 0 < normalizer A :=
  Nat.mul_pos (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.factorial_pos _)
    (Finset.prod_pos fun _ _ => Nat.mul_pos (pow_pos two_pos _) (Nat.factorial_pos _))

/-- `∑_j θ_j F(g_j) = ∑_s F(s) ∑_j θ_j δ_{g_j,s}`. -/
theorem dc_sum_mul_comp (θ : Fin n → ℝ) (g : Fin n → Fin K) (F : Fin K → ℝ) :
    ∑ j, θ j * F (g j) = ∑ s, F s * ∑ j with g j = s, θ j := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun j => θ j * F (g j))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2, mul_comm]

/-- `∑_ij a_i b_j δ_{g_i,r} δ_{g_j,s} = (∑_i a_i δ_{g_i,r}) (∑_j b_j δ_{g_j,s})`. -/
theorem dc_sum_sum_ite_mul (g : Fin n → Fin K) (r s : Fin K) (a b : Fin n → ℝ) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then a i * b j else 0) =
      (∑ i with g i = r, a i) * ∑ j with g j = s, b j := by
  rw [Finset.sum_mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  by_cases hi : g i = r <;> simp [hi]

/-- `∑_ij θ_i θ_j ω_{g_i g_j} = ∑_rs ω_rs (∑_i θ_i δ_{g_i,r}) (∑_j θ_j δ_{g_j,s})`. -/
theorem dc_sum_pairs_theta (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ) (g : Fin n → Fin K) :
    ∑ i, ∑ j, θ i * θ j * ω (g i) (g j) =
      ∑ r, ∑ s, ω r s * ((∑ i with g i = r, θ i) * ∑ j with g j = s, θ j) := by
  have h1 : ∀ i, ∑ j, θ i * θ j * ω (g i) (g j) =
      θ i * ∑ s, ω (g i) s * ∑ j with g j = s, θ j := by
    intro i
    rw [← dc_sum_mul_comp θ g (ω (g i)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [dc_sum_mul_comp θ g (fun r => ∑ s, ω r s * ∑ j with g j = s, θ j)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- Under the constraint (15), `∑_j θ_j ω_{r g_j} = ∑_s ω_rs`. -/
theorem dc_sum_theta_omega {θ : Fin n → ℝ} {g : Fin n → Fin K}
    (hsum : ∀ r, ∑ i with g i = r, θ i = 1) (ω : Fin K → Fin K → ℝ) (r : Fin K) :
    ∑ j, θ j * ω r (g j) = ∑ s, ω r s := by
  rw [dc_sum_mul_comp θ g (ω r)]
  simp [hsum]

/-- Under the constraint (15), `∑_ij θ_i θ_j ω_{g_i g_j} = ∑_rs ω_rs`. -/
theorem dc_exponent_of_sum {θ : Fin n → ℝ} {g : Fin n → Fin K}
    (hsum : ∀ r, ∑ i with g i = r, θ i = 1) (ω : Fin K → Fin K → ℝ) :
    ∑ i, ∑ j, θ i * θ j * ω (g i) (g j) = ∑ r, ∑ s, ω r s := by
  rw [dc_sum_pairs_theta]
  simp [hsum]

/-- `θ̂_i ≥ 0`. -/
theorem dc_thetaHat_nonneg (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) :
    0 ≤ thetaHat A g i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `θ̂_i > 0` when `k_i > 0`. -/
theorem dc_thetaHat_pos (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) {i : Fin n}
    (hi : 0 < degree A i) : 0 < thetaHat A g i :=
  div_pos (Nat.cast_pos.mpr hi)
    (Nat.cast_pos.mpr (hi.trans_le (dc_degree_le_groupDegree A g i)))

/-- `θ̂` satisfies the constraint (15) on a group of positive total degree:
`∑_i θ̂_i δ_{g_i,r} = κ_r / κ_r = 1`. -/
theorem dc_sum_thetaHat (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) {r : Fin K}
    (hr : 0 < groupDegree A g r) : ∑ i with g i = r, thetaHat A g i = 1 := by
  have h : ∀ i ∈ Finset.univ.filter (fun i => g i = r),
      thetaHat A g i = (degree A i : ℝ) / groupDegree A g r := by
    intro i hi
    rw [thetaHat, (Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, div_eq_one_iff_eq (Nat.cast_pos.mpr hr).ne',
    groupDegree, Nat.cast_sum]

/-- `ω̂` is symmetric. -/
theorem dc_omegaHatDC_symm {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (r s : Fin K) : omegaHatDC A g r s = omegaHatDC A g s r := by
  unfold omegaHatDC
  rw [dc_blockEdges_comm hA g r s]

/-- `ω̂ ≥ 0`. -/
theorem dc_omegaHatDC_nonneg (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r s : Fin K) :
    0 ≤ omegaHatDC A g r s :=
  Nat.cast_nonneg _

/-- `∑_ij θ̂_i θ̂_j ω̂_{g_i g_j} = ∑_rs ω̂_rs` for every assignment: a block with `m_rs > 0` joins
two groups of positive total degree, on which `θ̂` satisfies (15). -/
theorem dc_exponent_thetaHat {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    ∑ i, ∑ j, thetaHat A g i * thetaHat A g j * omegaHatDC A g (g i) (g j) =
      ∑ r, ∑ s, omegaHatDC A g r s := by
  rw [dc_sum_pairs_theta]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rcases Nat.eq_zero_or_pos (blockEdges A g r s) with h | h
  · simp [omegaHatDC, h]
  · obtain ⟨hr, hs⟩ := dc_groupDegree_pos_of_blockEdges_pos hA h
    rw [dc_sum_thetaHat A g hr, dc_sum_thetaHat A g hs, mul_one, mul_one]

/-- The likelihood of Eq. (14) regrouped by blocks, in the form of Eq. (16), for nonnegative
parameters, symmetric `ω`, and `∑_ij θ_i θ_j ω_{g_i g_j} = ∑_rs ω_rs`, which the constraint (15)
implies. -/
theorem dc_likelihoodDC_eq {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r)
    (hω : ∀ r s, 0 ≤ ω r s) {g : Fin n → Fin K}
    (hexp : ∑ i, ∑ j, θ i * θ j * ω (g i) (g j) = ∑ r, ∑ s, ω r s) :
    likelihoodDC A θ ω g =
      (normalizer A : ℝ)⁻¹ * (∏ i, θ i ^ degree A i) *
        ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) * Real.exp (-(1 / 2 * ω r s)) := by
  have hsq : ∀ i, θ i ^ 2 * ω (g i) (g i) = θ i * θ i * ω (g i) (g i) := fun i => by ring
  rw [likelihoodDC]
  simp_rw [hsq]
  rw [prod_poisson_pairs A (rate := fun i j => θ i * θ j * ω (g i) (g j))
    (fun i j => by rw [hsym (g i) (g j)]; ring)]
  have key : (∏ i, ∏ j with i < j, (θ i * θ j * ω (g i) (g j)) ^ A i j) *
      ∏ i, (θ i * θ i * ω (g i) (g i)) ^ (A i i / 2) =
      ((∏ i, ∏ j with i < j, (θ i * θ j) ^ A i j) * ∏ i, (θ i ^ 2) ^ (A i i / 2)) *
        ((∏ i, ∏ j with i < j, ω (g i) (g j) ^ A i j) * ∏ i, ω (g i) (g i) ^ (A i i / 2)) := by
    simp only [mul_pow, Finset.prod_mul_distrib, sq]; ring
  rw [key, prod_lt_mul_prod_diag_theta hA hθ, prod_lt_mul_prod_diag_eq_rpow hA hsym hω g, hexp]
  simp_rw [Finset.prod_mul_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  ring

/-- `θ_i^{k_i} > 0` when `θ_i > 0` wherever `k_i > 0`. -/
theorem dc_theta_pow_pos (A : Fin n → Fin n → ℕ) {θ : Fin n → ℝ}
    (hθpos : ∀ i, 0 < degree A i → 0 < θ i) (i : Fin n) : 0 < θ i ^ degree A i := by
  rcases Nat.eq_zero_or_pos (degree A i) with h | h
  · rw [h, pow_zero]; exact one_pos
  · exact pow_pos (hθpos i h) _

/-- `ω^{m/2} e^{-ω/2} > 0` when `ω > 0` if `m > 0`. -/
theorem dc_block_factor_pos {m : ℕ} {w : ℝ} (hpos : 0 < m → 0 < w) :
    0 < w ^ ((m : ℝ) / 2) * Real.exp (-(1 / 2 * w)) := by
  refine mul_pos ?_ (Real.exp_pos _)
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · exact Real.rpow_pos_of_pos (hpos h) _

/-- `log (ω^{m/2} e^{-ω/2}) = (m log ω - ω) / 2` when `ω > 0` if `m > 0`. -/
theorem dc_log_block_factor {m : ℕ} {w : ℝ} (hpos : 0 < m → 0 < w) :
    Real.log (w ^ ((m : ℝ) / 2) * Real.exp (-(1 / 2 * w))) = ((m : ℝ) * Real.log w - w) / 2 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]; ring
  · rw [Real.log_mul (Real.rpow_pos_of_pos (hpos h) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (hpos h), Real.log_exp]
    ring

/-- The likelihood is positive for nonnegative parameters with
`∑_ij θ_i θ_j ω_{g_i g_j} = ∑_rs ω_rs` that are positive wherever `k_i > 0` and `m_rs > 0`. -/
theorem dc_likelihoodDC_pos {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r)
    (hω : ∀ r s, 0 ≤ ω r s) {g : Fin n → Fin K}
    (hexp : ∑ i, ∑ j, θ i * θ j * ω (g i) (g j) = ∑ r, ∑ s, ω r s)
    (hθpos : ∀ i, 0 < degree A i → 0 < θ i)
    (hωpos : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s) :
    0 < likelihoodDC A θ ω g := by
  rw [dc_likelihoodDC_eq hA hθ hsym hω hexp]
  exact mul_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (dc_normalizer_pos A)))
    (Finset.prod_pos fun i _ => dc_theta_pow_pos A hθpos i))
    (Finset.prod_pos fun r _ => Finset.prod_pos fun s _ => dc_block_factor_pos (hωpos r s))

/-- Twice the logarithm of the likelihood in the regrouped form of Eq. (16), in the form of
Eq. (17), for parameters positive wherever `k_i > 0` and `m_rs > 0`. -/
theorem dc_two_log_regrouped (A : Fin n → Fin n → ℕ) {θ : Fin n → ℝ} {ω : Fin K → Fin K → ℝ}
    {g : Fin n → Fin K} (hθpos : ∀ i, 0 < degree A i → 0 < θ i)
    (hωpos : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s) :
    2 * Real.log ((normalizer A : ℝ)⁻¹ * (∏ i, θ i ^ degree A i) *
        ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) * Real.exp (-(1 / 2 * ω r s))) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (θ i)) +
        (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) - ω r s)) -
        2 * Real.log (normalizer A) := by
  have hN : (0 : ℝ) < (normalizer A : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (dc_normalizer_pos A))
  have hP : 0 < ∏ i, θ i ^ degree A i := Finset.prod_pos fun i _ => dc_theta_pow_pos A hθpos i
  have hQ : ∀ r, 0 < ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) * Real.exp (-(1 / 2 * ω r s)) :=
    fun r => Finset.prod_pos fun s _ => dc_block_factor_pos (hωpos r s)
  rw [Real.log_mul (mul_pos hN hP).ne'
    (Finset.prod_pos fun r _ => hQ r).ne', Real.log_mul hN.ne' hP.ne', Real.log_inv,
    Real.log_prod (fun i _ => (dc_theta_pow_pos A hθpos i).ne'),
    Real.log_prod (fun r _ => (hQ r).ne')]
  simp_rw [Real.log_pow]
  have hblock : ∀ r, Real.log (∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) *
      Real.exp (-(1 / 2 * ω r s))) =
      (∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) - ω r s)) / 2 := by
    intro r
    rw [Real.log_prod (fun s _ => (dc_block_factor_pos (hωpos r s)).ne'), Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => dc_log_block_factor (hωpos r s)
  simp_rw [hblock]
  rw [← Finset.sum_div]
  ring

/-- Twice the logarithm of the likelihood, in the form of Eq. (17), for nonnegative parameters,
symmetric `ω`, and `∑_ij θ_i θ_j ω_{g_i g_j} = ∑_rs ω_rs`, which the constraint (15) implies,
positive wherever `k_i > 0` and `m_rs > 0`. -/
theorem dc_two_log_likelihoodDC {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r)
    (hω : ∀ r s, 0 ≤ ω r s) {g : Fin n → Fin K}
    (hexp : ∑ i, ∑ j, θ i * θ j * ω (g i) (g j) = ∑ r, ∑ s, ω r s)
    (hθpos : ∀ i, 0 < degree A i → 0 < θ i)
    (hωpos : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s) :
    2 * Real.log (likelihoodDC A θ ω g) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (θ i)) +
        (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) - ω r s)) -
        2 * Real.log (normalizer A) := by
  rw [dc_likelihoodDC_eq hA hθ hsym hω hexp]
  exact dc_two_log_regrouped A hθpos hωpos

/-- The likelihood at `θ̂` and `ω̂` is positive, for every assignment. -/
theorem dc_likelihoodDC_hat_pos {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    0 < likelihoodDC A (thetaHat A g) (omegaHatDC A g) g :=
  dc_likelihoodDC_pos hA (dc_thetaHat_nonneg A g) (dc_omegaHatDC_symm hA g)
    (dc_omegaHatDC_nonneg A g) (dc_exponent_thetaHat hA g) (fun _ hi => dc_thetaHat_pos A g hi)
    (fun _ _ h => Nat.cast_pos.mpr h)

/-- The tangent line of the logarithm at `y > 0` lies above it: `log x ≤ log y + (x - y) / y`
for `x > 0`. -/
theorem dc_log_le_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ Real.log y + (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have e : x / y - 1 = (x - y) / y := by field_simp
  linarith

/-- For `θ ≥ 0`, positive where `k_i > 0`: `k_i log θ_i ≤ k_i log θ̂_i + κ_{g_i} (θ_i - θ̂_i)`, by
the tangent line of the logarithm at `θ̂_i` (where `k_i / θ̂_i = κ_{g_i}`). -/
theorem dc_degree_log_le (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hθpos : ∀ i, 0 < degree A i → 0 < θ i) (i : Fin n) :
    (degree A i : ℝ) * Real.log (θ i) ≤
      (degree A i : ℝ) * Real.log (thetaHat A g i) +
        (groupDegree A g (g i) : ℝ) * (θ i - thetaHat A g i) := by
  rcases Nat.eq_zero_or_pos (degree A i) with h | h
  · have ht : thetaHat A g i = 0 := by simp [thetaHat, h]
    rw [ht, h]
    simpa using mul_nonneg (Nat.cast_nonneg (groupDegree A g (g i))) (hθ i)
  · have hκ : (0 : ℝ) < groupDegree A g (g i) :=
      Nat.cast_pos.mpr (h.trans_le (dc_degree_le_groupDegree A g i))
    have ht := dc_thetaHat_pos A g (i := i) h
    have hk : (groupDegree A g (g i) : ℝ) = (degree A i : ℝ) / thetaHat A g i := by
      rw [thetaHat]
      field_simp
    calc (degree A i : ℝ) * Real.log (θ i)
        ≤ (degree A i : ℝ) *
            (Real.log (thetaHat A g i) + (θ i - thetaHat A g i) / thetaHat A g i) :=
          mul_le_mul_of_nonneg_left (dc_log_le_tangent (hθpos i h) ht) (Nat.cast_nonneg _)
      _ = _ := by rw [hk]; ring

/-- `m log ω - ω ≤ m log m - m` for `ω ≥ 0`, positive if `m > 0`: by the tangent line of the
logarithm at `m`, where the derivative `m / ω - 1` vanishes. -/
theorem dc_block_term_le {m : ℕ} {w : ℝ} (hw : 0 ≤ w) (hpos : 0 < m → 0 < w) :
    (m : ℝ) * Real.log w - w ≤ (m : ℝ) * Real.log m - m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h, hw]
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr h
    have h1 : (m : ℝ) * Real.log w ≤ m * (Real.log m + (w - m) / m) :=
      mul_le_mul_of_nonneg_left (dc_log_le_tangent (hpos h) hm) hm.le
    have h2 : (m : ℝ) * (Real.log m + (w - m) / m) = m * Real.log m + (w - m) := by
      rw [mul_add, mul_div_cancel₀ _ hm.ne']
    linarith

/-- **Section III** (`karrer2011:theta-scale`): the degree parameters are defined up to a factor
for each group, which the block parameters absorb: scaling `θ_i` by `c_{g_i} ≠ 0` and `ω_rs` by
`1 / (c_r c_s)` changes neither the model nor the likelihood. -/
theorem sectionIII_thetaScale (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ) (g : Fin n → Fin K)
    {c : Fin K → ℝ} (hc : ∀ r, c r ≠ 0) :
    sbmDC (fun i => c (g i) * θ i) (fun r s => ω r s / (c r * c s)) g = sbmDC θ ω g ∧
      ∀ A, likelihoodDC A (fun i => c (g i) * θ i) (fun r s => ω r s / (c r * c s)) g =
        likelihoodDC A θ ω g := by
  have h1 : ∀ i j, c (g i) * θ i * (c (g j) * θ j) * (ω (g i) (g j) / (c (g i) * c (g j))) =
      θ i * θ j * ω (g i) (g j) := by
    intro i j
    field_simp [hc (g i), hc (g j)]
  have h2 : ∀ i, (c (g i) * θ i) ^ 2 * (ω (g i) (g i) / (c (g i) * c (g i))) =
      θ i ^ 2 * ω (g i) (g i) := by
    intro i
    field_simp [hc (g i)]
  exact ⟨by simp only [sbmDC, h1, h2], fun A => by simp only [likelihoodDC, h1, h2]⟩

/-- **Equation (15)** (`karrer2011:eq:sumrule`): under the constraint `∑_i θ_i δ_{g_i,r} = 1`,
`θ_i` is the probability that an edge end in the group of `i` lands on `i`: the expected degree of
`i` is `θ_i` times the expected total degree `κ_{g_i}` of its group. -/
theorem equation15 {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) {g : Fin n → Fin K}
    (hsum : ∀ r, ∑ i with g i = r, θ i = 1) (i : Fin n) :
    ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC θ ω g) =
      θ i * ∑ i' with g i' = g i, ∑ j, ∫ A, (A i' j : ℝ) ∂(sbmDC θ ω g) := by
  simp_rw [sectionIII_meanAdj hθ hsym hω g]
  have hrow : ∀ i', ∑ j, θ i' * θ j * ω (g i') (g j) = θ i' * ∑ s, ω (g i') s := by
    intro i'
    rw [← dc_sum_theta_omega hsum ω (g i'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hgroup : ∑ i' with g i' = g i, ∑ j, θ i' * θ j * ω (g i') (g j) =
      ∑ i' with g i' = g i, θ i' * ∑ s, ω (g i) s :=
    Finset.sum_congr rfl fun i' hi' => by rw [hrow, (Finset.mem_filter.mp hi').2]
  rw [hrow, hgroup, ← Finset.sum_mul, hsum, one_mul]

/-- **Equation (16)** (`karrer2011:eq:dclikely1`): under the constraint (15), the likelihood of
Eq. (14) regrouped by blocks. -/
theorem equation16 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s)
    {g : Fin n → Fin K} (hsum : ∀ r, ∑ i with g i = r, θ i = 1) :
    likelihoodDC A θ ω g =
      (normalizer A : ℝ)⁻¹ * (∏ i, θ i ^ degree A i) *
        ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) * Real.exp (-(1 / 2 * ω r s)) := by
  exact dc_likelihoodDC_eq hA hθ hsym hω (dc_exponent_of_sum hsum ω)

/-- **Equation (17)** (`karrer2011:eq:dcloglikely1`): the logarithm of the likelihood under the
constraint (15), up to a term that depends on the multigraph alone. As for Eq. (4), the identity
holds for `2 log P(G | θ, ω, g)`, which the paper writes `log P(G | θ, ω, g)`. Stated for
nonnegative `θ` and `ω` that are positive wherever `k_i > 0` and `m_rs > 0`, which contains the
paper's positive parameters and the maximum-likelihood parameters of Eq. (18). -/
theorem equation17 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s)
    {g : Fin n → Fin K} (hsum : ∀ r, ∑ i with g i = r, θ i = 1)
    (hθpos : ∀ i, 0 < degree A i → 0 < θ i)
    (hωpos : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s) :
    2 * Real.log (likelihoodDC A θ ω g) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (θ i)) +
        (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) - ω r s)) -
        2 * Real.log (normalizer A) := by
  rw [equation16 hA hθ hsym hω hsum]
  exact dc_two_log_regrouped A hθpos hωpos

/-- **Equation (18)** (`karrer2011:eq:mlsoln`): `θ̂_i = k_i / κ_{g_i}` with `ω̂_rs = m_rs`
maximizes the likelihood over the nonnegative `θ` that satisfy the constraint (15) and the
symmetric nonnegative `ω`; when every group has a positive total degree, where `θ̂` is defined,
`θ̂` satisfies (15) itself. (The constraint (15) holds for no `θ` when a group is empty.) -/
theorem equation18 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    ((∀ r, 0 < groupDegree A g r) → ∀ r, ∑ i with g i = r, thetaHat A g i = 1) ∧
      ∀ (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ), (∀ i, 0 ≤ θ i) →
        (∀ r, ∑ i with g i = r, θ i = 1) → (∀ r s, ω r s = ω s r) → (∀ r s, 0 ≤ ω r s) →
        likelihoodDC A θ ω g ≤ likelihoodDC A (thetaHat A g) (omegaHatDC A g) g := by
  refine ⟨fun hκ r => dc_sum_thetaHat A g (hκ r), ?_⟩
  intro θ ω hθ hsum hsym hω
  have hLhat := dc_likelihoodDC_hat_pos hA g
  by_cases hpos : (∀ i, 0 < degree A i → 0 < θ i) ∧ ∀ r s, 0 < blockEdges A g r s → 0 < ω r s
  · obtain ⟨hθpos, hωpos⟩ := hpos
    have hL : 0 < likelihoodDC A θ ω g :=
      dc_likelihoodDC_pos hA hθ hsym hω (dc_exponent_of_sum hsum ω) hθpos hωpos
    rw [← Real.log_le_log_iff hL hLhat]
    -- Eq. (17) at `(θ, ω)` and at `(θ̂, ω̂)`; when a group has total degree `0`, the identity
    -- behind Eq. (17) at `(θ̂, ω̂)`, under `∑_ij θ̂_i θ̂_j ω̂_{g_i g_j} = ∑_rs ω̂_rs`.
    have h1 := equation17 hA hθ hsym hω hsum hθpos hωpos
    have h2 : 2 * Real.log (likelihoodDC A (thetaHat A g) (omegaHatDC A g) g) =
        2 * (∑ i, (degree A i : ℝ) * Real.log (thetaHat A g i)) +
          (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (omegaHatDC A g r s) -
            omegaHatDC A g r s)) - 2 * Real.log (normalizer A) := by
      by_cases hκ : ∀ r, 0 < groupDegree A g r
      · exact equation17 hA (dc_thetaHat_nonneg A g) (dc_omegaHatDC_symm hA g)
          (dc_omegaHatDC_nonneg A g) (fun r => dc_sum_thetaHat A g (hκ r))
          (fun _ hi => dc_thetaHat_pos A g hi) (fun _ _ h => Nat.cast_pos.mpr h)
      · exact dc_two_log_likelihoodDC hA (dc_thetaHat_nonneg A g) (dc_omegaHatDC_symm hA g)
          (dc_omegaHatDC_nonneg A g) (dc_exponent_thetaHat hA g)
          (fun _ hi => dc_thetaHat_pos A g hi) (fun _ _ h => Nat.cast_pos.mpr h)
    -- The degree parameters: the tangent line of the logarithm at `θ̂_i`, summed over each group,
    -- where `∑_i θ_i δ_{g_i,r} = ∑_i θ̂_i δ_{g_i,r} = 1` by (15).
    have hθle : ∑ i, (degree A i : ℝ) * Real.log (θ i) ≤
        ∑ i, (degree A i : ℝ) * Real.log (thetaHat A g i) := by
      have hzero : ∑ i, (groupDegree A g (g i) : ℝ) * (θ i - thetaHat A g i) = 0 := by
        have h := dc_sum_mul_comp (fun i => θ i - thetaHat A g i) g
          (fun r => (groupDegree A g r : ℝ))
        rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, h]
        refine Finset.sum_eq_zero fun r _ => ?_
        rcases Nat.eq_zero_or_pos (groupDegree A g r) with hr | hr
        · simp [hr]
        · rw [Finset.sum_sub_distrib, hsum r, dc_sum_thetaHat A g hr, sub_self, mul_zero]
      calc ∑ i, (degree A i : ℝ) * Real.log (θ i)
          ≤ ∑ i, ((degree A i : ℝ) * Real.log (thetaHat A g i) +
              (groupDegree A g (g i) : ℝ) * (θ i - thetaHat A g i)) :=
            Finset.sum_le_sum fun i _ => dc_degree_log_le A g hθ hθpos i
        _ = _ := by rw [Finset.sum_add_distrib, hzero, add_zero]
    -- The block parameters: `m log ω - ω ≤ m log m - m`.
    have hωle : ∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) - ω r s) ≤
        ∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (omegaHatDC A g r s) -
          omegaHatDC A g r s) :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
        dc_block_term_le (hω r s) (hωpos r s)
    linarith
  · -- A vertex with `k_i > 0` and `θ_i = 0`, or a block with `m_rs > 0` and `ω_rs = 0`: the
    -- likelihood is `0`.
    have hL0 : likelihoodDC A θ ω g = 0 := by
      rw [equation16 hA hθ hsym hω hsum]
      rcases not_and_or.mp hpos with h | h
      · push Not at h
        obtain ⟨i, hi, hθi⟩ := h
        have h0 : θ i = 0 := le_antisymm hθi (hθ i)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_pow hi.ne']), mul_zero,
          zero_mul]
      · push Not at h
        obtain ⟨r, s, hm, hωrs⟩ := h
        have h0 : ω r s = 0 := le_antisymm hωrs (hω r s)
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (Finset.prod_eq_zero (Finset.mem_univ s)
          (by rw [h0, Real.zero_rpow (div_pos (Nat.cast_pos.mpr hm) two_pos).ne', zero_mul])),
          mul_zero]
    rw [hL0]
    exact hLhat.le

/-- **Equation (19)** (`karrer2011:eq:19`): the maximum-likelihood parameters preserve the expected
numbers of edges between groups: `∑_ij ⟨A_ij⟩ δ_{g_i,r} δ_{g_j,s} = m_rs`. -/
theorem equation19 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) (r s : Fin K) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then
        ∫ A', (A' i j : ℝ) ∂(sbmDC (thetaHat A g) (omegaHatDC A g) g) else 0) =
      blockEdges A g r s := by
  simp_rw [sectionIII_meanAdj (dc_thetaHat_nonneg A g) (dc_omegaHatDC_symm hA g)
    (dc_omegaHatDC_nonneg A g) g]
  have h : ∀ i j, (if g i = r ∧ g j = s then
      thetaHat A g i * thetaHat A g j * omegaHatDC A g (g i) (g j) else 0) =
      (blockEdges A g r s : ℝ) / (groupDegree A g r * groupDegree A g s) *
        (if g i = r ∧ g j = s then (degree A i : ℝ) * degree A j else 0) := by
    intro i j
    split_ifs with hij
    · rw [thetaHat, thetaHat, omegaHatDC, hij.1, hij.2]
      ring
    · rw [mul_zero]
  simp_rw [h, ← Finset.mul_sum]
  rw [dc_sum_sum_ite_mul, ← Nat.cast_sum, ← Nat.cast_sum, ← groupDegree, ← groupDegree]
  rcases Nat.eq_zero_or_pos (blockEdges A g r s) with hm | hm
  · simp [hm]
  · obtain ⟨hr, hs⟩ := dc_groupDegree_pos_of_blockEdges_pos hA hm
    rw [div_mul_cancel₀ _
      (mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs) : (0 : ℝ) < _).ne']

/-- **Equation (20)** (`karrer2011:eq:20`): the maximum-likelihood parameters preserve the expected
degrees: `∑_j ⟨A_ij⟩ = k_i`. -/
theorem equation20 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) (i : Fin n) :
    ∑ j, ∫ A', (A' i j : ℝ) ∂(sbmDC (thetaHat A g) (omegaHatDC A g) g) = degree A i := by
  simp_rw [sectionIII_meanAdj (dc_thetaHat_nonneg A g) (dc_omegaHatDC_symm hA g)
    (dc_omegaHatDC_nonneg A g) g i]
  have h1 : ∑ j, thetaHat A g i * thetaHat A g j * omegaHatDC A g (g i) (g j) =
      thetaHat A g i * ∑ j, thetaHat A g j * omegaHatDC A g (g i) (g j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, dc_sum_mul_comp (thetaHat A g) g (omegaHatDC A g (g i))]
  have h2 : ∀ r, omegaHatDC A g (g i) r * ∑ j with g j = r, thetaHat A g j =
      blockEdges A g (g i) r := by
    intro r
    rcases Nat.eq_zero_or_pos (groupDegree A g r) with h | h
    · have hm : blockEdges A g (g i) r = 0 := by
        rw [dc_blockEdges_comm hA]
        exact Nat.eq_zero_of_le_zero (h ▸ dc_blockEdges_le_groupDegree A g r (g i))
      simp [omegaHatDC, hm]
    · rw [dc_sum_thetaHat A g h, mul_one, omegaHatDC]
  simp_rw [h2]
  rw [← Nat.cast_sum, ← equation12, thetaHat]
  rcases Nat.eq_zero_or_pos (groupDegree A g (g i)) with h | h
  · have hk : degree A i = 0 := Nat.eq_zero_of_le_zero (h ▸ dc_degree_le_groupDegree A g i)
    simp [hk]
  · rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr h : (0 : ℝ) < _).ne']

/-- **Section III** (`karrer2011:ndc-degree`): the standard blockmodel at its maximum-likelihood
parameters preserves the expected numbers of edges between groups, but gives every vertex of
group `r` the expected degree `κ_r / n_r`, ... -/
theorem sectionIII_ndcDegree {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    (∀ r s, (∑ i, ∑ j, if g i = r ∧ g j = s then
        ∫ A', (A' i j : ℝ) ∂(sbmNDC (omegaHatNDC A g) g) else 0) = blockEdges A g r s) ∧
      ∀ i, ∑ j, ∫ A', (A' i j : ℝ) ∂(sbmNDC (omegaHatNDC A g) g) =
        (groupDegree A g (g i) : ℝ) / groupSize g (g i) := by
  obtain ⟨hsym, hnn⟩ := omegaHatNDC_symm_nonneg hA g
  simp_rw [(sectionII_selfEdgeMean hsym hnn g).1]
  constructor
  · intro r s
    have h : ∀ i j, (if g i = r ∧ g j = s then omegaHatNDC A g (g i) (g j) else 0) =
        omegaHatNDC A g r s * (if g i = r ∧ g j = s then (1 : ℝ) * 1 else 0) := by
      intro i j
      split_ifs with hij
      · rw [hij.1, hij.2, mul_one, mul_one]
      · rw [mul_zero]
    simp_rw [h, ← Finset.mul_sum]
    rw [dc_sum_sum_ite_mul, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one, omegaHatNDC]
    rcases Nat.eq_zero_or_pos (blockEdges A g r s) with hm | hm
    · simp [hm]
    · obtain ⟨hr, hs⟩ := dc_groupDegree_pos_of_blockEdges_pos hA hm
      exact div_mul_cancel₀ _ (mul_pos
        (Nat.cast_pos.mpr (dc_groupSize_pos_of_groupDegree_pos hr))
        (Nat.cast_pos.mpr (dc_groupSize_pos_of_groupDegree_pos hs)) : (0 : ℝ) < _).ne'
  · intro i
    -- `∑_j m_{r g_j} / (n_r n_{g_j}) = ∑_s n_s m_rs / (n_r n_s) = ∑_s m_rs / n_r = κ_r / n_r`.
    have h1 : ∑ j, omegaHatNDC A g (g i) (g j) = ∑ j, (1 : ℝ) * omegaHatNDC A g (g i) (g j) := by
      simp only [one_mul]
    have h2 : ∀ s, omegaHatNDC A g (g i) s * ∑ j with g j = s, (1 : ℝ) =
        (blockEdges A g (g i) s : ℝ) / groupSize g (g i) := by
      intro s
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, omegaHatNDC]
      rcases Nat.eq_zero_or_pos (blockEdges A g (g i) s) with hm | hm
      · simp [hm]
      · have hs : (0 : ℝ) < groupSize g s := Nat.cast_pos.mpr
          (dc_groupSize_pos_of_groupDegree_pos (dc_groupDegree_pos_of_blockEdges_pos hA hm).2)
        change _ / (_ * (groupSize g s : ℝ)) * (groupSize g s : ℝ) = _
        rw [div_mul_eq_div_div, div_mul_cancel₀ _ hs.ne']
    rw [h1, dc_sum_mul_comp (fun _ => (1 : ℝ)) g (omegaHatNDC A g (g i))]
    simp_rw [h2]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← equation12]

/-- **Section III** (`karrer2011:ndc-degree-ne`): ... which need not be the degree: a path on three
vertices in one group. -/
theorem sectionIII_ndcDegree_ne :
    ∃ (A : Fin 3 → Fin 3 → ℕ) (g : Fin 3 → Fin 1) (i : Fin 3), IsAdj A ∧
      ∑ j, ∫ A', (A' i j : ℝ) ∂(sbmNDC (omegaHatNDC A g) g) ≠ degree A i := by
  let A : Fin 3 → Fin 3 → ℕ := fun i j => (i.val + j.val) % 2
  have hA : IsAdj A := by
    unfold IsAdj
    decide
  refine ⟨A, fun _ => 0, 0, hA, ?_⟩
  rw [(sectionIII_ndcDegree hA _).2 0]
  have h1 : groupDegree A (fun _ => (0 : Fin 1)) 0 = 4 := by decide
  have h2 : groupSize (fun _ : Fin 3 => (0 : Fin 1)) 0 = 3 := by decide
  have h3 : degree A 0 = 1 := by decide
  rw [h1, h2, h3]
  norm_num

/-- **Equation (21)** (`karrer2011:eq:logpg`): the maximum of the logarithm of the likelihood, at
the parameters of Eq. (18), in the form of Eq. (17) (twice the logarithm, plus the term
`2 log ∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)!` of the multigraph alone). -/
theorem equation21 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    2 * Real.log (likelihoodDC A (thetaHat A g) (omegaHatDC A g) g) +
        2 * Real.log (normalizer A) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (degree A i / groupDegree A g (g i))) +
        (∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (blockEdges A g r s)) -
        2 * numEdges A := by
  suffices h : 2 * Real.log (likelihoodDC A (thetaHat A g) (omegaHatDC A g) g) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (thetaHat A g i)) +
        (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (omegaHatDC A g r s) -
          omegaHatDC A g r s)) - 2 * Real.log (normalizer A) by
    -- `∑_rs ω̂_rs = ∑_rs m_rs = 2m`.
    have hm : (2 * numEdges A : ℝ) = ∑ r, ∑ s, (blockEdges A g r s : ℝ) := by
      exact_mod_cast sectionII_totalEdges hA g
    rw [h]
    simp only [omegaHatDC, thetaHat, Finset.sum_sub_distrib]
    rw [← hm]
    ring
  by_cases hκ : ∀ r, 0 < groupDegree A g r
  · -- Eq. (18) substituted into Eq. (17).
    exact equation17 hA (dc_thetaHat_nonneg A g) (dc_omegaHatDC_symm hA g)
      (dc_omegaHatDC_nonneg A g) ((equation18 hA g).1 hκ) (fun _ hi => dc_thetaHat_pos A g hi)
      (fun _ _ h => Nat.cast_pos.mpr h)
  · -- A group of total degree `0`: the identity behind Eq. (17), under
    -- `∑_ij θ̂_i θ̂_j ω̂_{g_i g_j} = ∑_rs ω̂_rs`.
    exact dc_two_log_likelihoodDC hA (dc_thetaHat_nonneg A g) (dc_omegaHatDC_symm hA g)
      (dc_omegaHatDC_nonneg A g) (dc_exponent_thetaHat hA g)
      (fun _ hi => dc_thetaHat_pos A g hi) (fun _ _ h => Nat.cast_pos.mpr h)

/-- **Equation (22)** (`karrer2011:eq:22`):
`2 ∑_i k_i log (k_i / κ_{g_i}) = 2 ∑_i k_i log k_i - ∑_rs m_rs log κ_r κ_s`. -/
theorem equation22 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    2 * (∑ i, (degree A i : ℝ) * Real.log (degree A i / groupDegree A g (g i))) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (degree A i)) -
        ∑ r, ∑ s, (blockEdges A g r s : ℝ) *
          Real.log ((groupDegree A g r : ℝ) * groupDegree A g s) := by
  -- `2 ∑_i k_i log (k_i / κ_{g_i}) = 2 ∑_i k_i log k_i - 2 ∑_i ∑_r k_i δ_{g_i,r} log κ_r`.
  have l1 : ∑ i, (degree A i : ℝ) * Real.log (degree A i / groupDegree A g (g i)) =
      ∑ i, (degree A i : ℝ) * Real.log (degree A i) -
        ∑ i, ∑ r, if g i = r then (degree A i : ℝ) * Real.log (groupDegree A g r) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_ite_eq]
    rcases Nat.eq_zero_or_pos (degree A i) with h | h
    · simp [h]
    · rw [Real.log_div (Nat.cast_pos.mpr h).ne'
        (Nat.cast_pos.mpr (h.trans_le (dc_degree_le_groupDegree A g i))).ne', mul_sub]
  -- `∑_i ∑_r k_i δ_{g_i,r} log κ_r = ∑_r κ_r log κ_r`.
  have l2 : (∑ i, ∑ r, if g i = r then (degree A i : ℝ) * Real.log (groupDegree A g r) else 0) =
      ∑ r, (groupDegree A g r : ℝ) * Real.log (groupDegree A g r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul, groupDegree, Nat.cast_sum]
  -- `∑_r κ_r log κ_r = ∑_rs m_rs log κ_r` and `∑_s κ_s log κ_s = ∑_rs m_rs log κ_s` (Eq. (12)).
  have l3r : ∑ r, (groupDegree A g r : ℝ) * Real.log (groupDegree A g r) =
      ∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (groupDegree A g r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [equation12, Nat.cast_sum, Finset.sum_mul]
  have l3s : ∑ s, (groupDegree A g s : ℝ) * Real.log (groupDegree A g s) =
      ∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (groupDegree A g s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [equation12, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [dc_blockEdges_comm hA g s r]
  have l3 : ∑ r, ∑ s, (blockEdges A g r s : ℝ) *
      Real.log ((groupDegree A g r : ℝ) * groupDegree A g s) =
      ∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (groupDegree A g r) +
        ∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (groupDegree A g s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases Nat.eq_zero_or_pos (blockEdges A g r s) with hm | hm
    · simp [hm]
    · obtain ⟨hr, hs⟩ := dc_groupDegree_pos_of_blockEdges_pos hA hm
      rw [Real.log_mul (Nat.cast_pos.mpr hr).ne' (Nat.cast_pos.mpr hs).ne', mul_add]
  rw [l1, l2, l3, ← l3r, ← l3s]
  ring

/-- **Equation (23)** (`karrer2011:eq:loglikely2`): the maximum of the log-likelihood of the
degree-corrected blockmodel, at `θ̂` and `ω̂`, is `L(G | g) / 2`, up to a term that depends on
the multigraph alone. -/
theorem equation23 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    Real.log (likelihoodDC A (thetaHat A g) (omegaHatDC A g) g) =
      objectiveDC A g / 2 + (∑ i, (degree A i : ℝ) * Real.log (degree A i)) - numEdges A -
        Real.log (normalizer A) := by
  have h21 := equation21 hA g
  have h22 := equation22 hA g
  have hobj : objectiveDC A g =
      ∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (blockEdges A g r s) -
        ∑ r, ∑ s, (blockEdges A g r s : ℝ) *
          Real.log ((groupDegree A g r : ℝ) * groupDegree A g s) := by
    rw [objectiveDC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases Nat.eq_zero_or_pos (blockEdges A g r s) with hm | hm
    · simp [hm]
    · obtain ⟨hr, hs⟩ := dc_groupDegree_pos_of_blockEdges_pos hA hm
      rw [Real.log_div (Nat.cast_pos.mpr hm).ne'
        (mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs) : (0 : ℝ) < _).ne', mul_sub]
  linarith

/-- **Section III** (`karrer2011:profile-dc`): the maximum of `L(G | g)` of Eq. (23) over the group
assignments gives the most likely assignment of the degree-corrected blockmodel: an assignment `g`
of largest objective whose groups all have a positive total degree (where `θ̂` is defined), with
its parameters `θ̂` and `ω̂`, maximizes the likelihood over all assignments and all parameters
under the constraint (15). -/
theorem sectionIII_mostLikely {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < groupDegree A g r)
    (hg : ∀ g' : Fin n → Fin K, objectiveDC A g' ≤ objectiveDC A g)
    (g' : Fin n → Fin K) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hsum : ∀ r, ∑ i with g' i = r, θ i = 1) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodDC A θ ω g' ≤ likelihoodDC A (thetaHat A g) (omegaHatDC A g) g := by
  refine ((equation18 hA g').2 θ ω hθ hsum hsym hω).trans ?_
  rw [← Real.log_le_log_iff (dc_likelihoodDC_hat_pos hA g') (dc_likelihoodDC_hat_pos hA g),
    equation23 hA g', equation23 hA g]
  linarith [hg g']

/-- `∑_rs m_rs log (m_rs / (w_r w_s))`, for group weights `w`. -/
noncomputable def blockObjective (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (w : Fin K → ℝ) : ℝ :=
  ∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (blockEdges A g r s / (w r * w s))

/-- **Section III** (`karrer2011:n-to-kappa`): the two objectives differ only by the weights of the
groups, the number of vertices `n_r` in Eq. (6) and the number of stubs `κ_r` in Eq. (23). -/
theorem sectionIII_nToKappa (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) :
    objectiveNDC A g = blockObjective A g (fun r => groupSize g r) ∧
      objectiveDC A g = blockObjective A g (fun r => groupDegree A g r) := by
  exact ⟨rfl, rfl⟩

/-- **Equation (24)** (`karrer2011:eq:24`): `L(G | g)` of Eq. (23) up to a positive factor and an
additive constant, as the Kullback–Leibler divergence of `p_K` from `p_degree`. -/
theorem equation24 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    klDivergence (edgeEndDist A g)
        (fun r s => (groupDegree A g r : ℝ) / (2 * numEdges A) *
          (groupDegree A g s / (2 * numEdges A))) =
      objectiveDC A g / (2 * numEdges A) + Real.log (2 * numEdges A) := by
  have hm' : (0 : ℝ) < 2 * numEdges A := by
    have : (0 : ℝ) < numEdges A := Nat.cast_pos.mpr hm
    linarith
  -- `∑_rs m_rs / 2m = 1`.
  have htot : ∑ r, ∑ s, edgeEndDist A g r s = 1 := by
    have h : (2 * numEdges A : ℝ) = ∑ r, ∑ s, (blockEdges A g r s : ℝ) := by
      exact_mod_cast sectionII_totalEdges hA g
    simp only [edgeEndDist]
    simp_rw [← Finset.sum_div]
    rw [← h, div_self hm'.ne']
  have hlog : Real.log (2 * numEdges A) =
      ∑ r, ∑ s, edgeEndDist A g r s * Real.log (2 * numEdges A) := by
    simp_rw [← Finset.sum_mul]
    rw [htot, one_mul]
  rw [klDivergence, objectiveDC, Finset.sum_div, hlog, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Nat.eq_zero_or_pos (blockEdges A g r s) with h0 | h0
  · simp [edgeEndDist, h0]
  · -- `log ((m_rs/2m) / ((κ_r/2m)(κ_s/2m))) = log (m_rs / (κ_r κ_s)) + log 2m`.
    obtain ⟨hr, hs⟩ := dc_groupDegree_pos_of_blockEdges_pos hA h0
    have hr' : (0 : ℝ) < groupDegree A g r := Nat.cast_pos.mpr hr
    have hs' : (0 : ℝ) < groupDegree A g s := Nat.cast_pos.mpr hs
    have h0' : (0 : ℝ) < blockEdges A g r s := Nat.cast_pos.mpr h0
    have e : edgeEndDist A g r s / ((groupDegree A g r : ℝ) / (2 * numEdges A) *
        (groupDegree A g s / (2 * numEdges A))) =
        (blockEdges A g r s : ℝ) / (groupDegree A g r * groupDegree A g s) * (2 * numEdges A) := by
      rw [edgeEndDist]
      field_simp
    rw [e, Real.log_mul (div_pos h0' (mul_pos hr' hs')).ne' hm'.ne', edgeEndDist]
    ring

/-- The total variation distance `½ ∑_rs |p(r,s) - q(r,s)|`. -/
noncomputable def tvDistance (p q : Fin K → Fin K → ℝ) : ℝ :=
  1 / 2 * ∑ r, ∑ s, |p r s - q r s|

/-- The `f`-divergence `∑_rs q(r,s) f(p(r,s) / q(r,s))`. -/
noncomputable def fDivergence (f : ℝ → ℝ) (p q : Fin K → Fin K → ℝ) : ℝ :=
  ∑ r, ∑ s, q r s * f (p r s / q r s)

/-- **Section III** (`karrer2011:f-div`): the Kullback–Leibler divergence and the total variation
distance are both `f`-divergences, for `f(t) = t log t` and `f(t) = |t - 1| / 2`, for `q > 0`. -/
theorem sectionIII_fDivergence {p q : Fin K → Fin K → ℝ} (hq : ∀ r s, 0 < q r s) :
    klDivergence p q = fDivergence (fun t => t * Real.log t) p q ∧
      tvDistance p q = fDivergence (fun t => |t - 1| / 2) p q := by
  constructor
  · unfold klDivergence fDivergence
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ (hq r s).ne']
  · unfold tvDistance fDivergence
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    beta_reduce
    rw [div_sub_one (hq r s).ne', abs_div, abs_of_pos (hq r s), mul_div_assoc',
      mul_div_cancel₀ _ (hq r s).ne']
    ring

/-- **Section III** (`karrer2011:mutual-info`): `p_degree` is the product of the marginals of
`p_K`, so the divergence of Eq. (24) is the mutual information of the groups at the two ends of a
random edge. -/
theorem sectionIII_mutualInfo {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    (∀ r, ∑ t, edgeEndDist A g r t = groupDegree A g r / (2 * numEdges A)) ∧
      (∀ s, ∑ t, edgeEndDist A g t s = groupDegree A g s / (2 * numEdges A)) ∧
      mutualInfo (edgeEndDist A g) = objectiveDC A g / (2 * numEdges A) +
        Real.log (2 * numEdges A) := by
  have h1 : ∀ r, ∑ t, edgeEndDist A g r t = groupDegree A g r / (2 * numEdges A) := by
    intro r
    simp only [edgeEndDist]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← equation12]
  have h2 : ∀ s, ∑ t, edgeEndDist A g t s = groupDegree A g s / (2 * numEdges A) := by
    intro s
    simp only [edgeEndDist]
    rw [← Finset.sum_div, ← Nat.cast_sum,
      Finset.sum_congr rfl fun t _ => dc_blockEdges_comm hA g t s, ← equation12]
  refine ⟨h1, h2, ?_⟩
  rw [← equation24 hA hm g, mutualInfo, klDivergence]
  simp_rw [h1, h2]

end Karrer2011
