module

public import Sbm.Karrer2011.DegreeCorrected
public import Sbm.Common.Basic.Probability.PoissonPi

/-! # Section IV: the normalized mutual information, networks of uniform degree, and the benchmarks

The normalized mutual information of two group assignments (Eq. (26)); the agreement of the two
objectives, up to a constant, on networks of uniform degree; and the parameters of the synthetic
benchmarks: expected degrees chosen freely, admissible block parameters, the random and planted
parts (Eqs. (27)–(30)), and the share of planted edges. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Karrer2011

variable {n K : ℕ}

/-- `p(X = r, Y = s) = n_rs / n`, the joint distribution of the group `X` of a random vertex in
the assignment `g` and its group `Y` in the assignment `h`. -/
noncomputable def jointDist (g h : Fin n → Fin K) (r s : Fin K) : ℝ :=
  (#{i | g i = r ∧ h i = s} : ℝ) / n

/-- The entropy `H = -∑_r p_r log p_r` of a distribution on `Fin K`. -/
noncomputable def entropy (p : Fin K → ℝ) : ℝ :=
  -∑ r, p r * Real.log (p r)

/-- The normalized mutual information `NMI(X, Y) = 2 MI(X, Y) / (H(X) + H(Y))` of two
assignments, Eq. (26). -/
noncomputable def nmi (g h : Fin n → Fin K) : ℝ :=
  2 * mutualInfo (jointDist g h) /
    (entropy (fun r => ∑ s, jointDist g h r s) + entropy (fun s => ∑ r, jointDist g h r s))

/-- For the assignment `σ ∘ g`, the joint distribution of the two groups of a random vertex is
concentrated on the graph of `σ`: `p(X = r, Y = s) = n_r / n` if `s = σ r`, else `0`. -/
theorem res_jointDist_perm (g : Fin n → Fin K) (σ : Equiv.Perm (Fin K)) (r s : Fin K) :
    jointDist g (σ ∘ g) r s = if σ r = s then (groupSize g r : ℝ) / n else 0 := by
  unfold jointDist groupSize
  split_ifs with h
  · congr 3
    ext i
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, and_iff_left_iff_imp]
    rintro rfl
    exact h
  · rw [div_eq_zero_iff]
    left
    norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro i - ⟨rfl, h'⟩
    exact h h'

/-- The entropy of a distribution on `Fin K` does not change when the groups are renamed. -/
theorem res_entropy_comp_perm (p : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    entropy (fun s => p (σ.symm s)) = entropy p := by
  unfold entropy
  rw [Equiv.sum_comp σ.symm (fun r => p r * Real.log (p r))]

/-- The entropy of the distribution `n_r / n` of the group of a random vertex is positive when two
vertices are in different groups. -/
theorem res_entropy_groupSize_pos {g : Fin n → Fin K} (hg : ∃ i j, g i ≠ g j) :
    0 < entropy fun r => (groupSize g r : ℝ) / n := by
  obtain ⟨i, j, hij⟩ := hg
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this
  have hle : ∀ r, groupSize g r ≤ n := fun r => by
    unfold groupSize
    exact (card_filter_le _ _).trans (by simp)
  -- every term `-p_r log p_r` is nonnegative
  have hterm : ∀ r, 0 ≤ -((groupSize g r : ℝ) / n * Real.log ((groupSize g r : ℝ) / n)) := by
    intro r
    have h1 : (groupSize g r : ℝ) / n ≤ 1 :=
      (div_le_one hn).mpr (by exact_mod_cast hle r)
    have h0 : 0 ≤ (groupSize g r : ℝ) / n := by positivity
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1))
  -- the term of the group of `i`, which neither contains all vertices nor is empty, is positive
  have hpos : 0 < -((groupSize g (g i) : ℝ) / n * Real.log ((groupSize g (g i) : ℝ) / n)) := by
    have hlt : groupSize g (g i) < n := by
      unfold groupSize
      calc #{k | g k = g i} < #(univ : Finset (Fin n)) :=
            card_lt_card ⟨filter_subset _ _, fun h => hij ?_⟩
        _ = n := by simp
      exact ((mem_filter.mp (h (mem_univ j))).2).symm
    have hpos' : 0 < groupSize g (g i) := by
      unfold groupSize
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
    have h0 : 0 < (groupSize g (g i) : ℝ) / n := by
      have : (0 : ℝ) < groupSize g (g i) := by exact_mod_cast hpos'
      positivity
    have h1 : (groupSize g (g i) : ℝ) / n < 1 :=
      (div_lt_one hn).mpr (by exact_mod_cast hlt)
    exact neg_pos.mpr (mul_neg_of_pos_of_neg h0 (Real.log_neg h0 h1))
  unfold entropy
  rw [← sum_neg_distrib]
  exact lt_of_lt_of_le hpos (single_le_sum (fun r _ => hterm r) (mem_univ (g i)))

/-- **Equation (26)** (`karrer2011:nmi-identical`): the normalized mutual information of two
identical assignments, up to the names of the groups, is one (when the vertices are not all in one
group, where it is `0 / 0`). -/
theorem equation26_identical {g : Fin n → Fin K} (σ : Equiv.Perm (Fin K))
    (hg : ∃ i j, g i ≠ g j) :
    nmi g (σ ∘ g) = 1 := by
  set p : Fin K → ℝ := fun r => (groupSize g r : ℝ) / n with hp
  -- the marginals: `X` has the distribution `p`, `Y` the distribution `p ∘ σ⁻¹`
  have hrow : ∀ r, ∑ s, jointDist g (σ ∘ g) r s = p r := by
    intro r
    simp_rw [res_jointDist_perm]
    rw [sum_ite_eq]
    simp [hp]
  have hcol : ∀ s, ∑ r, jointDist g (σ ∘ g) r s = p (σ.symm s) := by
    intro s
    simp_rw [res_jointDist_perm, ← Equiv.eq_symm_apply]
    rw [sum_ite_eq']
    simp [hp]
  -- `MI(X, Y) = H(X)`
  have hmi : mutualInfo (jointDist g (σ ∘ g)) = entropy p := by
    unfold mutualInfo entropy
    simp_rw [hrow, hcol]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_eq_single (σ r)]
    · rw [res_jointDist_perm, ite_eq_left rfl, Equiv.symm_apply_apply]
      change p r * Real.log (p r / (p r * p r)) = -(p r * Real.log (p r))
      by_cases h0 : p r = 0
      · rw [h0]; simp
      · rw [div_mul_cancel_left₀ h0, Real.log_inv, mul_neg]
    · intro s _ hs
      rw [res_jointDist_perm, ite_eq_right (Ne.symm hs), zero_mul]
    · simp
  -- `H(Y) = H(X)`
  have hY : entropy (fun s => ∑ r, jointDist g (σ ∘ g) r s) = entropy p := by
    simp_rw [hcol]
    exact res_entropy_comp_perm p σ
  have hX : entropy (fun r => ∑ s, jointDist g (σ ∘ g) r s) = entropy p := by
    simp_rw [hrow]
  have hH : entropy p ≠ 0 := (res_entropy_groupSize_pos hg).ne'
  unfold nmi
  rw [hmi, hX, hY, ← two_mul, div_self (mul_ne_zero two_ne_zero hH)]

/-- **Equation (26)** (`karrer2011:nmi-indep`): the normalized mutual information of two
uncorrelated assignments, `n_rs = n_r n_s / n`, is zero. -/
theorem equation26_independent {g h : Fin n → Fin K}
    (hind : ∀ r s, jointDist g h r s = (∑ t, jointDist g h r t) * ∑ t, jointDist g h t s) :
    nmi g h = 0 := by
  have hmi : mutualInfo (jointDist g h) = 0 := by
    unfold mutualInfo
    refine sum_eq_zero fun r _ => sum_eq_zero fun s _ => ?_
    rw [← hind r s]
    by_cases h0 : jointDist g h r s = 0
    · rw [h0, zero_mul]
    · rw [div_self h0, Real.log_one, mul_zero]
  unfold nmi
  rw [hmi, mul_zero, zero_div]

/-- A pair of groups with an edge between them has both groups nonempty. -/
theorem res_groupSize_ne_zero_of_blockEdges {A : Fin n → Fin n → ℕ} {g : Fin n → Fin K}
    {r s : Fin K} (h : blockEdges A g r s ≠ 0) : groupSize g r ≠ 0 ∧ groupSize g s ≠ 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  have hij : g i = r ∧ g j = s := by
    by_contra hc
    exact hj (ite_eq_right hc)
  unfold groupSize
  exact ⟨(card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hij.1⟩⟩).ne',
    (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hij.2⟩⟩).ne'⟩

/-- **Section IV** (`karrer2011:uniform-degree`): on a network in which every vertex has the same
degree `d > 0`, the objectives of the two blockmodels differ by a constant. -/
theorem sectionIV_uniformDegree {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ i, degree A i = d) (g : Fin n → Fin K) :
    objectiveDC A g = objectiveNDC A g - 4 * numEdges A * Real.log d := by
  -- `κ_r = d n_r`
  have hκ : ∀ r, (groupDegree A g r : ℝ) = d * groupSize g r := by
    intro r
    unfold groupDegree groupSize
    simp_rw [hdeg]
    rw [sum_const, smul_eq_mul]
    push_cast
    ring
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  -- `m_rs log (m_rs / (κ_r κ_s)) = m_rs log (m_rs / (n_r n_s)) - 2 m_rs log d`
  have hterm : ∀ r s, (blockEdges A g r s : ℝ) *
      Real.log (blockEdges A g r s / ((groupDegree A g r : ℝ) * groupDegree A g s)) =
      (blockEdges A g r s : ℝ) *
        Real.log (blockEdges A g r s / ((groupSize g r : ℝ) * groupSize g s)) -
        2 * Real.log d * blockEdges A g r s := by
    intro r s
    by_cases hm : blockEdges A g r s = 0
    · simp [hm]
    · obtain ⟨hr, hs⟩ := res_groupSize_ne_zero_of_blockEdges hm
      have hr' : (groupSize g r : ℝ) ≠ 0 := by exact_mod_cast hr
      have hs' : (groupSize g s : ℝ) ≠ 0 := by exact_mod_cast hs
      have hm' : (blockEdges A g r s : ℝ) ≠ 0 := by exact_mod_cast hm
      have hsplit : (blockEdges A g r s : ℝ) / (d * groupSize g r * (d * groupSize g s)) =
          blockEdges A g r s / (groupSize g r * groupSize g s) / d ^ 2 := by
        field_simp
      rw [hκ, hκ, hsplit, Real.log_div (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
  unfold objectiveDC objectiveNDC
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  have htot : (∑ r, ∑ s, (blockEdges A g r s : ℝ)) = 2 * numEdges A := by
    exact_mod_cast (sectionII_totalEdges hA g).symm
  rw [htot]
  ring

/-- The expected total degree `∑_i d_i δ_{g_i,r}` of group `r`, for expected degrees `d`. -/
def expectedGroupDegree (d : Fin n → ℝ) (g : Fin n → Fin K) (r : Fin K) : ℝ :=
  ∑ i with g i = r, d i

/-- `∑_r κ_r = ∑_i d_i`: the expected total degrees of the groups sum to that of all vertices. -/
theorem res_sum_expectedGroupDegree (d : Fin n → ℝ) (g : Fin n → Fin K) :
    ∑ r, expectedGroupDegree d g r = ∑ i, d i :=
  sum_fiberwise univ g d

/-- `∑_j θ_j F_{g_j} = ∑_s F_s ∑_{g_j = s} θ_j`: a sum over the vertices, regrouped by groups. -/
theorem res_sum_mul_comp (g : Fin n → Fin K) (θ : Fin n → ℝ) (F : Fin K → ℝ) :
    ∑ j, θ j * F (g j) = ∑ s, F s * ∑ j with g j = s, θ j := by
  rw [← sum_fiberwise univ g (fun j => θ j * F (g j))]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hj).2, mul_comm]

/-- `∑_ij θ_i θ_j F_{g_i g_j} = ∑_rs F_rs (∑_{g_i = r} θ_i) (∑_{g_j = s} θ_j)`. -/
theorem res_sum_pairs_mul (g : Fin n → Fin K) (θ : Fin n → ℝ) (F : Fin K → Fin K → ℝ) :
    ∑ i, ∑ j, θ i * θ j * F (g i) (g j) =
      ∑ r, ∑ s, F r s * (∑ i with g i = r, θ i) * ∑ j with g j = s, θ j := by
  have h1 : ∀ i, ∑ j, θ i * θ j * F (g i) (g j) =
      θ i * ∑ s, F (g i) s * ∑ j with g j = s, θ j := by
    intro i
    rw [← res_sum_mul_comp g θ (F (g i)), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [res_sum_mul_comp g θ (fun r => ∑ s, F r s * ∑ j with g j = s, θ j)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by ring

/-- `θ_i = d_i / κ_{g_i}` satisfies the constraint (15) in every group `r` with `κ_r ≠ 0`. -/
theorem res_sum_theta (d : Fin n → ℝ) (g : Fin n → Fin K) {r : Fin K}
    (hr : expectedGroupDegree d g r ≠ 0) :
    ∑ i with g i = r, d i / expectedGroupDegree d g (g i) = 1 := by
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], ← sum_div]
  exact div_self hr

/-- Block parameters admissible for the expected degrees `d` (Section IV): nonnegative,
symmetric, with `∑_s ω_rs = κ_r`. -/
def Admissible (d : Fin n → ℝ) (g : Fin n → Fin K) (ω : Fin K → Fin K → ℝ) : Prop :=
  (∀ r s, 0 ≤ ω r s) ∧ (∀ r s, ω r s = ω s r) ∧ ∀ r, ∑ s, ω r s = expectedGroupDegree d g r

/-- **Section IV** (`karrer2011:admissible-omega`): the expected degrees `d` can be chosen freely:
with `θ_i = d_i / κ_{g_i}` as in Eq. (18), which satisfies the constraint (15), and any admissible
`ω`, the expected degree of every vertex `i` is `d_i`. -/
theorem sectionIV_admissible {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < expectedGroupDegree d g r) {ω : Fin K → Fin K → ℝ} (hω : Admissible d g ω) :
    (∀ r, ∑ i with g i = r, d i / expectedGroupDegree d g (g i) = 1) ∧
      ∀ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC (fun i => d i / expectedGroupDegree d g (g i)) ω g) =
        d i := by
  set κ := expectedGroupDegree d g with hκdef
  set θ : Fin n → ℝ := fun i => d i / κ (g i) with hθdef
  -- `θ` satisfies the constraint (15)
  have hsum : ∀ r, ∑ i with g i = r, θ i = 1 := fun r => res_sum_theta d g (hκ r).ne'
  refine ⟨hsum, fun i => ?_⟩
  have hθ : ∀ i, 0 ≤ θ i := fun i => div_nonneg (hd i) (hκ _).le
  -- `⟨A_ij⟩ = θ_i θ_j ω_{g_i g_j}`, so the expected degree is
  -- `θ_i ∑_s ω_{g_i s} ∑_{g_j = s} θ_j = θ_i ∑_s ω_{g_i s} = θ_i κ_{g_i} = d_i`
  simp_rw [sectionIII_meanAdj hθ hω.2.1 hω.1 g i]
  calc ∑ j, θ i * θ j * ω (g i) (g j) = θ i * ∑ j, θ j * ω (g i) (g j) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ = θ i * ∑ s, ω (g i) s * ∑ j with g j = s, θ j := by
        rw [res_sum_mul_comp g θ (ω (g i))]
    _ = θ i * κ (g i) := by simp_rw [hsum, mul_one]; rw [hω.2.2]
    _ = d i := div_mul_cancel₀ (d i) (hκ (g i)).ne'

/-- **Section IV** (`karrer2011:theta-fixed`): the expected degrees fix `θ` through Eq. (18): if `θ`
satisfies the constraint (15) and the degree-corrected blockmodel with `θ` and `ω` has the expected
degrees `d`, then `θ_i = d_i / κ_{g_i}`. -/
theorem sectionIV_thetaFixed {d : Fin n → ℝ} {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < expectedGroupDegree d g r) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hsum : ∀ r, ∑ i with g i = r, θ i = 1) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s)
    (hdeg : ∀ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC θ ω g) = d i) (i : Fin n) :
    θ i = d i / expectedGroupDegree d g (g i) := by
  -- Eq. (15): `⟨k_i⟩ = θ_i ⟨κ_{g_i}⟩`, that is `d_i = θ_i κ_{g_i}`
  have h15 := equation15 hθ hsym hω hsum i
  simp_rw [hdeg] at h15
  exact eq_div_of_mul_eq (hκ (g i)).ne' h15.symm

/-- `ω^random_rs = κ_r κ_s / 2m`, with `2m = ∑_i d_i` (Section IV). -/
noncomputable def omegaRandom (d : Fin n → ℝ) (g : Fin n → Fin K) (r s : Fin K) : ℝ :=
  expectedGroupDegree d g r * expectedGroupDegree d g s / ∑ i, d i

/-- **Section IV** (`karrer2011:omega-random`): `ω^random` is the expected number of edge ends
between groups `r` and `s` in the random graph with expected degrees `d` (Chung–Lu: `A_ij` of mean
`d_i d_j / 2m`), and it is admissible. -/
theorem sectionIV_omegaRandom {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (hm : 0 < ∑ i, d i)
    (g : Fin n → Fin K) :
    (∀ r s, (∑ i, ∑ j, if g i = r ∧ g j = s then d i * d j / ∑ k, d k else 0) =
      omegaRandom d g r s) ∧ Admissible d g (omegaRandom d g) := by
  refine ⟨fun r s => ?_, fun r s => ?_, fun r s => ?_, fun r => ?_⟩
  · -- `∑_ij [g_i = r][g_j = s] d_i d_j / 2m = κ_r κ_s / 2m`
    unfold omegaRandom expectedGroupDegree
    rw [sum_mul_sum, sum_div, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div, sum_filter]
    split_ifs with hi
    · refine sum_congr rfl fun j _ => ?_
      simp [hi]
    · simp [hi]
  · unfold omegaRandom expectedGroupDegree
    exact div_nonneg (mul_nonneg (sum_nonneg fun i _ => hd i) (sum_nonneg fun i _ => hd i))
      (sum_nonneg fun i _ => hd i)
  · unfold omegaRandom
    rw [mul_comm]
  · -- `∑_s κ_r κ_s / 2m = κ_r`, since `∑_s κ_s = 2m`
    unfold omegaRandom
    rw [← sum_div, ← mul_sum, res_sum_expectedGroupDegree, mul_div_assoc, div_self hm.ne',
      mul_one]

/-- **Equation (27)** (`karrer2011:eq:27`): a mixture `λ ω^planted + (1 - λ) ω^random`,
`0 ≤ λ ≤ 1`, of admissible parameters is admissible. -/
theorem equation27 {d : Fin n → ℝ} {g : Fin n → Fin K} {ωp ωr : Fin K → Fin K → ℝ}
    (hp : Admissible d g ωp) (hr : Admissible d g ωr) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Admissible d g (fun r s => lam * ωp r s + (1 - lam) * ωr r s) := by
  refine ⟨fun r s => ?_, fun r s => ?_, fun r => ?_⟩
  · exact add_nonneg (mul_nonneg h0 (hp.1 r s)) (mul_nonneg (sub_nonneg.mpr h1) (hr.1 r s))
  · simp only [hp.2.1 r s, hr.2.1 r s]
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2.2, hr.2.2]
    ring

/-- In a Poisson multigraph, the entry `A i j` of a pair of rate `0` is `0` almost surely. -/
theorem res_poissonMultigraph_ne_zero {rate : Fin n → Fin n → ℝ} {i j : Fin n}
    (h : rate (min i j) (max i j) = 0) :
    poissonMultigraph rate {A | A i j ≠ 0} = 0 := by
  unfold poissonMultigraph
  rw [Measure.map_apply (measurable_of_countable _) .of_discrete]
  set p : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(min i j, max i j), min_le_max⟩ with hpdef
  -- `A i j` is `c p`, or `2 c p` on the diagonal
  have hsub : adjOfCounts ⁻¹' {A | A i j ≠ 0} ⊆ (fun c => c p) ⁻¹' {k | k ≠ 0} := by
    intro c hc hp
    apply hc
    simp only [adjOfCounts]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hpdef, min_eq_left hij.le, max_eq_right hij.le] at hp
      simp [hij.le, hij.ne, hp]
    · simp only [hpdef, min_self, max_self] at hp
      simp [hp]
    · simp only [hpdef, min_eq_right hij.le, max_eq_left hij.le] at hp
      simp [not_le.mpr hij, hp]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_pi_apply p) .of_discrete,
    (measurePreserving_eval _ p).map_eq]
  simp only [hpdef, h, Real.toNNReal_zero, poissonMeasure_zero]
  simp

/-- The diagonal planted structure of Eq. (28): `ω^planted_rs = κ_r` if `r = s`, else `0`. -/
def omegaDiag (d : Fin n → ℝ) (g : Fin n → Fin K) (r s : Fin K) : ℝ :=
  if r = s then expectedGroupDegree d g r else 0

/-- **Equation (28)** (`karrer2011:eq:diag`): the diagonal planted structure is admissible; at
`λ = 1` no edge is placed between communities; at `λ = 0` the edges are placed at random given the
expected degrees: `⟨A_ij⟩ = d_i d_j / 2m`. -/
theorem equation28 {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < expectedGroupDegree d g r) :
    Admissible d g (omegaDiag d g) ∧
      sbmDC (fun i => d i / expectedGroupDegree d g (g i)) (omegaDiag d g) g
          {A | ∃ i j, g i ≠ g j ∧ A i j ≠ 0} = 0 ∧
      ∀ i j, ∫ A, (A i j : ℝ) ∂(sbmDC (fun i => d i / expectedGroupDegree d g (g i))
          (omegaRandom d g) g) = d i * d j / ∑ k, d k := by
  refine ⟨⟨fun r s => ?_, fun r s => ?_, fun r => ?_⟩, ?_, fun i j => ?_⟩
  · unfold omegaDiag
    split_ifs
    · exact (hκ r).le
    · exact le_rfl
  · unfold omegaDiag
    by_cases h : r = s
    · subst h; rfl
    · simp [h, Ne.symm h]
  · unfold omegaDiag
    rw [sum_ite_eq]
    simp
  · -- `ω_rs = 0` for `r ≠ s`: the pairs in different groups have rate `0`, so no edge
    have hsub : {A : Fin n → Fin n → ℕ | ∃ i j, g i ≠ g j ∧ A i j ≠ 0} ⊆
        ⋃ i, ⋃ j, {A | g i ≠ g j ∧ A i j ≠ 0} := by
      rintro A ⟨i, j, h⟩
      exact Set.mem_iUnion₂.mpr ⟨i, j, h⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
    by_cases hij : g i = g j
    · simp [hij]
    · refine measure_mono_null (t := {A | A i j ≠ 0}) (fun A hA => hA.2) ?_
      unfold sbmDC
      apply res_poissonMultigraph_ne_zero
      have hne : i ≠ j := fun h => hij (h ▸ rfl)
      have hg : g (min i j) ≠ g (max i j) := by
        rcases le_total i j with h | h
        · rwa [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h]; exact Ne.symm hij
      have hne' : min i j ≠ max i j := fun h => hg (h ▸ rfl)
      simp [hne', omegaDiag, hg]
  · -- `⟨A_ij⟩ = θ_i θ_j κ_{g_i} κ_{g_j} / 2m = d_i d_j / 2m`
    have hm : 0 < ∑ k, d k := lt_of_lt_of_le (hκ (g i))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hd k)
    have hadm := (sectionIV_omegaRandom hd hm g).2
    rw [sectionIII_meanAdj (fun i => div_nonneg (hd i) (hκ _).le) hadm.2.1 hadm.1 g i j]
    unfold omegaRandom
    have hi := (hκ (g i)).ne'
    have hj := (hκ (g j)).ne'
    field_simp

/-- The core-periphery planted structure of Eq. (29), for two groups. -/
def omegaCorePeriphery (κ₁ κ₂ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![κ₁ - κ₂, κ₂], ![κ₂, 0]]

/-- **Equation (29)** (`karrer2011:eq:cp`): the core-periphery structure is admissible exactly when
`κ₁ ≥ κ₂`; at `λ = 1` the expected share of the edges that lie inside the groups is
`(κ₁ - κ₂) / (κ₁ + κ₂)`, small, an approximately bipartite network, when `κ₁ ≃ κ₂`. The share is that
of the expected edge ends `∑_ij ⟨A_ij⟩` with `g_i = g_j` among all of them. -/
theorem equation29 {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (g : Fin n → Fin 2) :
    let κ := expectedGroupDegree d g
    (Admissible d g (omegaCorePeriphery (κ 0) (κ 1)) ↔ κ 1 ≤ κ 0) ∧
      (0 < κ 1 → κ 1 ≤ κ 0 →
        (∑ i, ∑ j, if g i = g j then ∫ A, (A i j : ℝ) ∂(sbmDC (fun i => d i / κ (g i))
            (omegaCorePeriphery (κ 0) (κ 1)) g) else 0) /
          (∑ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC (fun i => d i / κ (g i))
            (omegaCorePeriphery (κ 0) (κ 1)) g)) =
          (κ 0 - κ 1) / (κ 0 + κ 1)) := by
  intro κ
  have hκ : ∀ r, 0 ≤ κ r := fun r => sum_nonneg fun i _ => hd i
  have hadm : Admissible d g (omegaCorePeriphery (κ 0) (κ 1)) ↔ κ 1 ≤ κ 0 := by
    constructor
    · intro h
      simpa [omegaCorePeriphery] using h.1 0 0
    · intro h
      refine ⟨fun r s => ?_, fun r s => ?_, fun r => ?_⟩
      · fin_cases r <;> fin_cases s <;> simp [omegaCorePeriphery, h, hκ 1]
      · fin_cases r <;> fin_cases s <;> rfl
      · fin_cases r <;> simp [omegaCorePeriphery, Fin.sum_univ_two, κ]
  refine ⟨hadm, fun h1 h10 => ?_⟩
  set ω := omegaCorePeriphery (κ 0) (κ 1) with hωdef
  set θ : Fin n → ℝ := fun i => d i / κ (g i) with hθdef
  have hA := hadm.mpr h10
  have hθ : ∀ i, 0 ≤ θ i := fun i => div_nonneg (hd i) (hκ _)
  have hpos : ∀ r, 0 < κ r := by
    intro r
    fin_cases r
    · exact lt_of_lt_of_le h1 h10
    · exact h1
  have hsum : ∀ r, ∑ i with g i = r, θ i = 1 := fun r => res_sum_theta d g (hpos r).ne'
  simp_rw [sectionIII_meanAdj hθ hA.2.1 hA.1 g]
  -- the edge ends inside the groups: `∑_r ω_rr = κ₁ - κ₂`
  have hnum : (∑ i, ∑ j, if g i = g j then θ i * θ j * ω (g i) (g j) else 0) = κ 0 - κ 1 := by
    set F : Fin 2 → Fin 2 → ℝ := fun r s => if r = s then ω r s else 0 with hFdef
    have h : ∀ i j, (if g i = g j then θ i * θ j * ω (g i) (g j) else 0) =
        θ i * θ j * F (g i) (g j) := by
      intro i j
      by_cases hij : g i = g j <;> simp [hFdef, hij]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j, res_sum_pairs_mul]
    simp [hsum, Fin.sum_univ_two, hFdef, hωdef, omegaCorePeriphery]
  -- all the edge ends: `∑_rs ω_rs = κ₁ + κ₂`
  have hden : (∑ i, ∑ j, θ i * θ j * ω (g i) (g j)) = κ 0 + κ 1 := by
    rw [res_sum_pairs_mul]
    simp [hsum, Fin.sum_univ_two, hωdef, omegaCorePeriphery]
  rw [hnum, hden]

/-- The hierarchical planted structure of Eq. (30), for three groups. -/
def omegaHierarchical (κ₁ κ₂ κ₃ a : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![κ₁ - a, a, 0], ![a, κ₂ - a, 0], ![0, 0, κ₃]]

/-- **Equation (30)** (`karrer2011:eq:hierarch`): the hierarchical structure is admissible when
`0 ≤ A ≤ min(κ₁, κ₂)`. -/
theorem equation30 {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (g : Fin n → Fin 3) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ min (expectedGroupDegree d g 0) (expectedGroupDegree d g 1)) :
    Admissible d g (omegaHierarchical (expectedGroupDegree d g 0) (expectedGroupDegree d g 1)
      (expectedGroupDegree d g 2) a) := by
  have hκ : ∀ r, 0 ≤ expectedGroupDegree d g r := fun r => sum_nonneg fun i _ => hd i
  have h0 : a ≤ expectedGroupDegree d g 0 := ha'.trans (min_le_left _ _)
  have h1 : a ≤ expectedGroupDegree d g 1 := ha'.trans (min_le_right _ _)
  refine ⟨fun r s => ?_, fun r s => ?_, fun r => ?_⟩
  · fin_cases r <;> fin_cases s <;> simp [omegaHierarchical, ha, h0, h1, hκ 2]
  · fin_cases r <;> fin_cases s <;> rfl
  · fin_cases r <;> simp [omegaHierarchical, Fin.sum_univ_three]

/-- `adjOfCounts` as an additive map: the adjacency matrix of the union of two multigraphs on the
same vertices, given by the numbers of edges of their pairs `i ≤ j`, is the sum of their adjacency
matrices. -/
def gen_adjOfCountsHom : ({p : Fin n × Fin n // p.1 ≤ p.2} → ℕ) →+ (Fin n → Fin n → ℕ) where
  toFun := adjOfCounts
  map_zero' := by funext i j; simp [adjOfCounts]
  map_add' c c' := by
    funext i j
    simp only [adjOfCounts, Pi.add_apply]
    split_ifs <;> ring

/-- The superposition of two independent Poisson multigraphs of nonnegative rates `rate₁` and
`rate₂` is the Poisson multigraph of rates `rate₁ + rate₂`. -/
theorem gen_poissonMultigraph_conv {rate₁ rate₂ : Fin n → Fin n → ℝ}
    (h₁ : ∀ i j, 0 ≤ rate₁ i j) (h₂ : ∀ i j, 0 ≤ rate₂ i j) :
    poissonMultigraph rate₁ ∗ poissonMultigraph rate₂ = poissonMultigraph (rate₁ + rate₂) := by
  have hmap := Measure.map_conv_addMonoidHom
    (μ := Measure.pi fun p : {p : Fin n × Fin n // p.1 ≤ p.2} =>
      poissonMeasure (rate₁ p.1.1 p.1.2).toNNReal)
    (ν := Measure.pi fun p : {p : Fin n × Fin n // p.1 ≤ p.2} =>
      poissonMeasure (rate₂ p.1.1 p.1.2).toNNReal)
    gen_adjOfCountsHom (measurable_of_countable _)
  have hcoe : ⇑(gen_adjOfCountsHom (n := n)) = adjOfCounts := rfl
  rw [hcoe] at hmap
  unfold poissonMultigraph
  have hrate : (fun p : {p : Fin n × Fin n // p.1 ≤ p.2} =>
      poissonMeasure ((rate₁ + rate₂) p.1.1 p.1.2).toNNReal) = fun p =>
      poissonMeasure ((rate₁ p.1.1 p.1.2).toNNReal + (rate₂ p.1.1 p.1.2).toNNReal) := by
    funext p
    rw [Pi.add_apply, Pi.add_apply, Real.toNNReal_add (h₁ _ _) (h₂ _ _)]
  rw [← hmap, pi_poissonMeasure_conv_pi_poissonMeasure, hrate]

/-- The superposition of two independent degree-corrected blockmodels with the same `θ ≥ 0` and
nonnegative block parameters `ω₁` and `ω₂` is the degree-corrected blockmodel with `ω₁ + ω₂`. -/
theorem gen_sbmDC_conv {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) {ω₁ ω₂ : Fin K → Fin K → ℝ}
    (h₁ : ∀ r s, 0 ≤ ω₁ r s) (h₂ : ∀ r s, 0 ≤ ω₂ r s) (g : Fin n → Fin K) :
    sbmDC θ ω₁ g ∗ sbmDC θ ω₂ g = sbmDC θ (fun r s => ω₁ r s + ω₂ r s) g := by
  have hrate : ∀ ω : Fin K → Fin K → ℝ, (∀ r s, 0 ≤ ω r s) → ∀ i j,
      0 ≤ (if i = j then θ i ^ 2 * ω (g i) (g i) / 2 else θ i * θ j * ω (g i) (g j)) :=
    fun ω hω i j => by
      split_ifs
      · exact div_nonneg (mul_nonneg (sq_nonneg _) (hω _ _)) zero_le_two
      · exact mul_nonneg (mul_nonneg (hθ _) (hθ _)) (hω _ _)
  unfold sbmDC
  rw [gen_poissonMultigraph_conv (hrate ω₁ h₁) (hrate ω₂ h₂)]
  congr 1
  funext i j
  simp only [Pi.add_apply]
  split_ifs <;> ring

/-- **Section IV** (`karrer2011:mixture-fraction`): in the mixture `λ ω^planted + (1 - λ) ω^random`
of admissible parameters, the edges are the superposition of independent planted and random edges,
and the expected number of planted edges at each vertex is `λ` times its expected degree `d_i`, so
the expected share of planted edges, at each vertex and in all, is `λ`. -/
theorem sectionIV_mixtureFraction {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < expectedGroupDegree d g r) {ωp ωr : Fin K → Fin K → ℝ}
    (hp : Admissible d g ωp) (hr : Admissible d g ωr) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let θ := fun i => d i / expectedGroupDegree d g (g i)
    (sbmDC θ (fun r s => lam * ωp r s) g) ∗ (sbmDC θ (fun r s => (1 - lam) * ωr r s) g) =
        sbmDC θ (fun r s => lam * ωp r s + (1 - lam) * ωr r s) g ∧
      ∀ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC θ (fun r s => lam * ωp r s) g) = lam * d i := by
  intro θ
  have hθ : ∀ i, 0 ≤ θ i := fun i => div_nonneg (hd i) (hκ _).le
  have hlamp : ∀ r s, 0 ≤ lam * ωp r s := fun r s => mul_nonneg h0 (hp.1 r s)
  refine ⟨gen_sbmDC_conv hθ hlamp (fun r s => mul_nonneg (sub_nonneg.mpr h1) (hr.1 r s)) g,
    fun i => ?_⟩
  -- `⟨A_ij⟩` is linear in `ω`, and the expected degree under `ω^planted` is `d_i`
  rw [← (sectionIV_admissible hd hκ hp).2 i, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sectionIII_meanAdj hθ (fun r s => congrArg (lam * ·) (hp.2.1 r s)) hlamp g i j,
    sectionIII_meanAdj hθ hp.2.1 hp.1 g i j]
  ring

end Karrer2011
