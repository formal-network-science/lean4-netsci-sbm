module

public import Sbm.Karrer2011.Defs
public import Sbm.Common.Basic.Probability.Poisson

/-! # The Poisson models as laws of adjacency matrices

The standard and the degree-corrected blockmodels are defined in `Sbm.Karrer2011.Defs` as laws of
adjacency matrices (`poissonMultigraph`): independent Poisson numbers of edges for the pairs
`i ≤ j`, collected into the matrix whose diagonal counts each self-edge twice. Here: the pairs'
numbers of edges and the adjacency matrices with even diagonal correspond one to one; the laws are
probability measures, carried by these matrices; their probabilities are the likelihoods of
Eqs. (1) and (14); and the mean of `A i j` is `ω_{g_i g_j}`, or `θ_i θ_j ω_{g_i g_j}`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Karrer2011

variable {n K : ℕ}

/-- The numbers of edges of the pairs `i ≤ j` of the multigraph of adjacency matrix `A`: `A i j`
between `i < j`, and `A i i / 2` self-edges at `i`. -/
def countsOfAdj (A : Fin n → Fin n → ℕ) : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ :=
  fun p => if p.1.1 = p.1.2 then A p.1.1 p.1.1 / 2 else A p.1.1 p.1.2

theorem isAdj_adjOfCounts (c : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ) : IsAdj (adjOfCounts c) := by
  constructor
  · intro i j
    unfold adjOfCounts
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.le, h.ne, not_le.mpr h]
    · rfl
    · simp [h.le, h.ne, not_le.mpr h]
  · intro i
    simp [adjOfCounts]

theorem countsOfAdj_adjOfCounts (c : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ) :
    countsOfAdj (adjOfCounts c) = c := by
  funext ⟨⟨i, j⟩, hij⟩
  simp only [countsOfAdj, adjOfCounts]
  by_cases h : i = j
  · subst h; simp
  · simp [h, hij]

theorem adjOfCounts_countsOfAdj {A : Fin n → Fin n → ℕ} (hA : IsAdj A) :
    adjOfCounts (countsOfAdj A) = A := by
  funext i j
  simp only [adjOfCounts, countsOfAdj]
  by_cases hij : i ≤ j
  · by_cases h : i = j
    · subst h; simp [Nat.mul_div_cancel' (even_iff_two_dvd.mp (hA.2 i))]
    · simp [hij, h]
  · have h : j ≠ i := fun h => hij (h ▸ le_rfl)
    simp [hij, h, hA.1 i j]

/-- A product over the pairs `i ≤ j`, split into the pairs `i < j` and the diagonal. -/
theorem prod_pairs_le {M : Type*} [CommMonoid M] (F : Fin n → Fin n → M) :
    ∏ p : {p : Fin n × Fin n // p.1 ≤ p.2}, F p.1.1 p.1.2 =
      (∏ i, ∏ j with i < j, F i j) * ∏ i, F i i := by
  classical
  rw [← Finset.prod_subtype (univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) (by simp)
    (fun p => F p.1 p.2)]
  have hsplit : (univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
        (univ.filter fun p : Fin n × Fin n => p.1 = p.2) := by
    ext p; simp [le_iff_lt_or_eq]
  rw [hsplit, Finset.prod_union]
  · congr 1
    · rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => (Finset.prod_filter _ _).symm
    · rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => by simp [Finset.prod_ite_eq]
  · rw [Finset.disjoint_filter]
    intro p _ h h'
    exact h.ne h'

instance isProbabilityMeasure_poissonMultigraph (rate : Fin n → Fin n → ℝ) :
    IsProbabilityMeasure (poissonMultigraph rate) := by
  unfold poissonMultigraph; infer_instance

/-- The degree-corrected blockmodel is a probability law. -/
theorem isProbabilityMeasure_sbmDC (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ) (g : Fin n → Fin K) :
    IsProbabilityMeasure (sbmDC θ ω g) := by
  unfold sbmDC; infer_instance

/-- The law `poissonMultigraph rate` is carried by adjacency matrices. -/
theorem ae_isAdj_poissonMultigraph (rate : Fin n → Fin n → ℝ) :
    ∀ᵐ A ∂(poissonMultigraph rate), IsAdj A := by
  unfold poissonMultigraph
  rw [ae_map_iff (measurable_of_countable _).aemeasurable (MeasurableSet.of_discrete)]
  exact Filter.Eventually.of_forall isAdj_adjOfCounts

theorem poissonMultigraph_apply_singleton (rate : Fin n → Fin n → ℝ) {A : Fin n → Fin n → ℕ}
    (hA : IsAdj A) :
    poissonMultigraph rate {A} =
      Measure.pi (fun p : {p : Fin n × Fin n // p.1 ≤ p.2} =>
        poissonMeasure (rate p.1.1 p.1.2).toNNReal) {countsOfAdj A} := by
  unfold poissonMultigraph
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton A)]
  congr 1
  ext c
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro rfl; exact (countsOfAdj_adjOfCounts c).symm
  · rintro rfl; exact adjOfCounts_countsOfAdj hA

/-- The probability of an adjacency matrix: the product of the Poisson probabilities of its
numbers of edges. -/
theorem poissonMultigraph_real_singleton {rate : Fin n → Fin n → ℝ} (hrate : ∀ i j, 0 ≤ rate i j)
    {A : Fin n → Fin n → ℕ} (hA : IsAdj A) :
    (poissonMultigraph rate).real {A} =
      (∏ i, ∏ j with i < j,
          Real.exp (-rate i j) * rate i j ^ A i j / (A i j).factorial) *
        ∏ i, Real.exp (-rate i i) * rate i i ^ (A i i / 2) / (A i i / 2).factorial := by
  rw [measureReal_def, poissonMultigraph_apply_singleton _ hA, Measure.pi_singleton,
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def, poissonMeasure_real_singleton, Real.coe_toNNReal _ (hrate _ _)]
  let F : Fin n → Fin n → ℝ := fun i j => Real.exp (-rate i j) *
    rate i j ^ (if i = j then A i i / 2 else A i j) /
      (if i = j then A i i / 2 else A i j).factorial
  have hF : ∀ p : {p : Fin n × Fin n // p.1 ≤ p.2},
      Real.exp (-rate p.1.1 p.1.2) * rate p.1.1 p.1.2 ^ countsOfAdj A p /
        (countsOfAdj A p).factorial = F p.1.1 p.1.2 := by
    rintro ⟨⟨i, j⟩, h⟩
    simp only [F, countsOfAdj]
  rw [Finset.prod_congr rfl fun p _ => hF p, prod_pairs_le F]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    have : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    simp [F, this]
  · simp [F]

/-- The mean of the entry `A i j`: the rate of the pair, twice the rate of self-edges on the
diagonal. -/
theorem integral_poissonMultigraph_apply {rate : Fin n → Fin n → ℝ} (hrate : ∀ i j, 0 ≤ rate i j)
    (i j : Fin n) :
    ∫ A, (A i j : ℝ) ∂(poissonMultigraph rate) =
      if i = j then 2 * rate i i else rate (min i j) (max i j) := by
  unfold poissonMultigraph
  rw [integral_map (measurable_of_countable _).aemeasurable .of_discrete]
  set p : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(min i j, max i j), min_le_max⟩
  have hc : ∀ c : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ,
      (adjOfCounts c i j : ℝ) = (if i = j then 2 else 1) * (c p : ℝ) := by
    intro c
    simp only [adjOfCounts, p]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.le, h.ne]
    · simp
    · simp [h.ne', not_le.mpr h, min_eq_right h.le, max_eq_left h.le]
  simp_rw [hc]
  rw [integral_const_mul]
  have hev : ∫ c : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ, (c p : ℝ) ∂(Measure.pi fun p =>
      poissonMeasure (rate p.1.1 p.1.2).toNNReal) = rate (min i j) (max i j) := by
    rw [← integral_map (measurable_pi_apply p).aemeasurable .of_discrete,
      (measurePreserving_eval _ p).map_eq, integral_natCast_poissonMeasure,
      Real.coe_toNNReal _ (hrate _ _)]
  rw [hev]
  split_ifs with h
  · subst h; simp
  · simp

/-- **Conclusions** (`karrer2011:integer-matrices`): the blockmodel is a model of matrices with
integer entries. A multigraph with self-edges, given by the numbers of edges of its pairs `i ≤ j`,
corresponds to exactly one symmetric matrix of natural numbers with even diagonal, its adjacency
matrix. -/
theorem conclusions_integerMatrices :
    Function.Bijective fun c : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ =>
      (⟨adjOfCounts c, isAdj_adjOfCounts c⟩ : {A : Fin n → Fin n → ℕ // IsAdj A}) := by
  refine ⟨fun c c' h => ?_, fun A => ⟨countsOfAdj A.1, Subtype.ext (adjOfCounts_countsOfAdj A.2)⟩⟩
  have h' := congrArg (fun A : {A : Fin n → Fin n → ℕ // IsAdj A} => countsOfAdj A.1) h
  simpa [countsOfAdj_adjOfCounts] using h'

/-- The mean number of self-edges at `i`: the rate `rate i i`. -/
theorem integral_poissonMultigraph_selfEdges {rate : Fin n → Fin n → ℝ}
    (hrate : ∀ i j, 0 ≤ rate i j) (i : Fin n) :
    ∫ A, ((A i i / 2 : ℕ) : ℝ) ∂(poissonMultigraph rate) = rate i i := by
  unfold poissonMultigraph
  rw [integral_map (measurable_of_countable _).aemeasurable .of_discrete]
  set p : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(i, i), le_rfl⟩
  have hc : ∀ c : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ,
      ((adjOfCounts c i i / 2 : ℕ) : ℝ) = (c p : ℝ) := by
    intro c
    simp [adjOfCounts, p]
  simp_rw [hc]
  rw [← integral_map (measurable_pi_apply p).aemeasurable .of_discrete,
    (measurePreserving_eval _ p).map_eq, integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (hrate _ _)]

/-- **Equation (1)** (`karrer2011:eq:likely1`): under the standard blockmodel, the probability of
the multigraph of adjacency matrix `A` is `P(G | ω, g)`. -/
theorem equation1 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    (sbmNDC ω g).real {A} = likelihoodNDC A ω g := by
  unfold sbmNDC
  rw [poissonMultigraph_real_singleton (fun i j => by
    split_ifs
    · exact div_nonneg (hω _ _) zero_le_two
    · exact hω _ _) hA]
  unfold likelihoodNDC
  congr 1
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    have : i ≠ j := (mem_filter.mp hj).2.ne
    simp only [this, ite_false]; ring
  · refine prod_congr rfl fun i _ => ?_
    simp only [ite_true]; ring

/-- **Equation (14)** (`karrer2011:eq:14`): under the degree-corrected blockmodel, the probability
of the multigraph of adjacency matrix `A` is `P(G | θ, ω, g)`. -/
theorem equation14 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {ω : Fin K → Fin K → ℝ} (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    (sbmDC θ ω g).real {A} = likelihoodDC A θ ω g := by
  unfold sbmDC
  rw [poissonMultigraph_real_singleton (fun i j => by
    split_ifs
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (hω _ _)) zero_le_two
    · exact mul_nonneg (mul_nonneg (hθ _) (hθ _)) (hω _ _)) hA]
  unfold likelihoodDC
  congr 1
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    have : i ≠ j := (mem_filter.mp hj).2.ne
    simp only [this, ite_false]; ring
  · refine prod_congr rfl fun i _ => ?_
    simp only [ite_true]; ring

/-- The mean of `A i j` for a rate that is symmetric off the diagonal. -/
theorem integral_poissonMultigraph_apply_of_symm {rate : Fin n → Fin n → ℝ}
    (hrate : ∀ i j, 0 ≤ rate i j) (hsym : ∀ i j, rate i j = rate j i) (i j : Fin n) :
    ∫ A, (A i j : ℝ) ∂(poissonMultigraph rate) = if i = j then 2 * rate i i else rate i j := by
  rw [integral_poissonMultigraph_apply hrate]
  split_ifs with h
  · rfl
  · rcases le_total i j with h' | h'
    · rw [min_eq_left h', max_eq_right h']
    · rw [min_eq_right h', max_eq_left h', hsym]

/-- **Section II** (`karrer2011:selfedge-mean`): in the standard blockmodel, `ω_rs` is the mean of
the entry `A_ij` for `i` in group `r` and `j` in group `s`, the diagonal included, and the mean
number of self-edges at a vertex of group `r` is `ω_rr / 2`. -/
theorem sectionII_selfEdgeMean {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r)
    (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    (∀ i j, ∫ A, (A i j : ℝ) ∂(sbmNDC ω g) = ω (g i) (g j)) ∧
      ∀ i, ∫ A, ((A i i / 2 : ℕ) : ℝ) ∂(sbmNDC ω g) = ω (g i) (g i) / 2 := by
  have hrate : ∀ i j, 0 ≤ (fun i j => if i = j then ω (g i) (g i) / 2 else ω (g i) (g j)) i j :=
    fun i j => by
      dsimp only; split_ifs
      · exact div_nonneg (hω _ _) zero_le_two
      · exact hω _ _
  have hrsym : ∀ i j, (fun i j => if i = j then ω (g i) (g i) / 2 else ω (g i) (g j)) i j =
      (fun i j => if i = j then ω (g i) (g i) / 2 else ω (g i) (g j)) j i := fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h, hsym]
  constructor
  · intro i j
    unfold sbmNDC
    rw [integral_poissonMultigraph_apply_of_symm hrate hrsym]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]
  · intro i
    unfold sbmNDC
    rw [integral_poissonMultigraph_selfEdges hrate]
    simp

/-- **Section III** (`karrer2011:dc-mean`): in the degree-corrected blockmodel, the mean of the
entry `A_ij` is `θ_i θ_j ω_{g_i g_j}`, the diagonal included. -/
theorem sectionIII_meanAdj {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) (i j : Fin n) :
    ∫ A, (A i j : ℝ) ∂(sbmDC θ ω g) = θ i * θ j * ω (g i) (g j) := by
  have hrate : ∀ i j, 0 ≤ (fun i j => if i = j then θ i ^ 2 * ω (g i) (g i) / 2
      else θ i * θ j * ω (g i) (g j)) i j := fun i j => by
    dsimp only; split_ifs
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (hω _ _)) zero_le_two
    · exact mul_nonneg (mul_nonneg (hθ _) (hθ _)) (hω _ _)
  have hrsym : ∀ i j, (fun i j => if i = j then θ i ^ 2 * ω (g i) (g i) / 2
      else θ i * θ j * ω (g i) (g j)) i j = (fun i j => if i = j then θ i ^ 2 * ω (g i) (g i) / 2
      else θ i * θ j * ω (g i) (g j)) j i := fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · simp only [h, Ne.symm h, ite_false, hsym (g i) (g j)]; ring
  unfold sbmDC
  rw [integral_poissonMultigraph_apply_of_symm hrate hrsym]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h]

end Karrer2011
