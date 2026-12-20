module

public import Sbm.Karrer2011.Model

/-! # Regrouping sums and products over pairs of vertices

The algebra that turns the likelihoods of Eqs. (1) and (14), products over the pairs `i < j` and
over the vertices, into the forms of Eqs. (2) and (16), products over the pairs of groups. The
lemmas:

- `prod_pairs_split`, `sum_pairs_split`: a product (sum) over all pairs, split into `i < j`,
  `j < i` and the diagonal; `prod_pairs_symm`: for a symmetric function, the square of the product
  over `i < j` times the diagonal; `sum_lt_add_half_diag`: for a symmetric function,
  `∑_{i<j} F_ij + ∑_i F_ii / 2 = ½ ∑_ij F_ij`;
- `prod_pairs_by_groups`, `sum_pairs_by_groups`: a product (sum) over all pairs, grouped by the
  groups of the two vertices; `prod_pow_adj_eq_prod_pow_blockEdges`:
  `∏_ij ω_{g_i g_j}^{A_ij} = ∏_rs ω_rs^{m_rs}`; `sum_pairs_eq_sum_groupSize`:
  `∑_ij f(g_i, g_j) = ∑_rs n_r n_s f(r, s)`;
- `sq_prod_lt_mul_prod_diag`: `(∏_{i<j} G_ij^{A_ij} ∏_i G_ii^{A_ii/2})² = ∏_ij G_ij^{A_ij}`;
- `prod_poisson_pairs`: the Poisson probabilities of the pairs regrouped into the normalizer, the
  rates and one exponential;
- `prod_lt_mul_prod_diag_eq_rpow`: `∏_{i<j} ω_{g_i g_j}^{A_ij} ∏_i ω_{g_i g_i}^{A_ii/2}
  = ∏_rs ω_rs^{m_rs/2}`; `prod_lt_mul_prod_diag_theta`:
  `∏_{i<j} (θ_i θ_j)^{A_ij} ∏_i (θ_i²)^{A_ii/2} = ∏_i θ_i^{k_i}`. -/

@[expose] public section

open Finset

namespace Karrer2011

variable {n K : ℕ}

/-- A product over all pairs, split into the pairs `i < j`, the pairs `j < i` and the diagonal. -/
@[to_additive /-- A sum over all pairs, split into the pairs `i < j`, the pairs `j < i` and the
diagonal. -/]
theorem prod_pairs_split {M : Type*} [CommMonoid M] (H : Fin n → Fin n → M) :
    ∏ i, ∏ j, H i j = (∏ i, ∏ j with i < j, H i j) * (∏ i, ∏ j with i < j, H j i) * ∏ i, H i i := by
  have hsplit : ∀ i, ∏ j, H i j = (∏ j with i < j, H i j) * (∏ j with j < i, H i j) * H i i := by
    intro i
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => i < j)]
    rw [← Finset.prod_filter_mul_prod_filter_not (univ.filter fun j => ¬ i < j) (fun j => j < i)]
    have : (univ.filter fun j => ¬ i < j).filter (fun j => ¬ j < i) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, not_lt]
      exact ⟨fun h => le_antisymm h.1 h.2, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
    rw [this, Finset.prod_singleton, Finset.filter_filter]
    have h2 : (univ.filter fun j => ¬ i < j ∧ j < i) = univ.filter fun j => j < i := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
    rw [h2, mul_assoc]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 2
  rw [Finset.prod_comm' (t' := univ) (s' := fun j => univ.filter fun i => j < i)]
  intro i j; simp

/-- For a symmetric `H`, a product over all pairs is the square of the product over the pairs
`i < j`, times the diagonal. -/
theorem prod_pairs_symm {M : Type*} [CommMonoid M] {H : Fin n → Fin n → M}
    (hH : ∀ i j, H i j = H j i) :
    ∏ i, ∏ j, H i j = (∏ i, ∏ j with i < j, H i j) ^ 2 * ∏ i, H i i := by
  rw [prod_pairs_split, sq]
  congr 2
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => (hH i j).symm

/-- For a symmetric `F`, a sum over the pairs `i < j` and half the diagonal is half the sum over
all pairs. -/
theorem sum_lt_add_half_diag {F : Fin n → Fin n → ℝ} (hF : ∀ i j, F i j = F j i) :
    (∑ i, ∑ j with i < j, F i j) + ∑ i, F i i / 2 = (1 / 2) * ∑ i, ∑ j, F i j := by
  rw [sum_pairs_split, ← Finset.sum_div]
  have : ∑ i, ∑ j with i < j, F j i = ∑ i, ∑ j with i < j, F i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hF i j).symm
  rw [this]; ring

/-- Grouping a product over all pairs of vertices by the groups of the two vertices. -/
@[to_additive /-- Grouping a sum over all pairs of vertices by the groups of the two vertices. -/]
theorem prod_pairs_by_groups {M : Type*} [CommMonoid M] (g : Fin n → Fin K)
    (F : Fin K → Fin K → Fin n → Fin n → M) :
    ∏ i, ∏ j, F (g i) (g j) i j =
      ∏ r, ∏ s, ∏ i, ∏ j, if g i = r ∧ g j = s then F r s i j else 1 := by
  have : ∀ i j, F (g i) (g j) i j =
      ∏ r, ∏ s, if g i = r ∧ g j = s then F r s i j else 1 := by
    intro i j
    rw [Finset.prod_eq_single (g i), Finset.prod_eq_single (g j)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
    · intro r _ hr; apply Finset.prod_eq_one; intro s _; simp [Ne.symm hr]
    · simp
  simp_rw [this]
  set X : Fin K → Fin K → Fin n → Fin n → M := fun r s i j =>
    if g i = r ∧ g j = s then F r s i j else 1
  calc ∏ i, ∏ j, ∏ r, ∏ s, X r s i j
      = ∏ i, ∏ r, ∏ j, ∏ s, X r s i j := Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = ∏ r, ∏ i, ∏ j, ∏ s, X r s i j := Finset.prod_comm
    _ = ∏ r, ∏ i, ∏ s, ∏ j, X r s i j :=
        Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = ∏ r, ∏ s, ∏ i, ∏ j, X r s i j := Finset.prod_congr rfl fun r _ => Finset.prod_comm

/-- `∏_ij ω_{g_i g_j}^{A_ij} = ∏_rs ω_rs^{m_rs}`. -/
theorem prod_pow_adj_eq_prod_pow_blockEdges {M : Type*} [CommMonoid M] (A : Fin n → Fin n → ℕ)
    (g : Fin n → Fin K) (ω : Fin K → Fin K → M) :
    ∏ i, ∏ j, ω (g i) (g j) ^ A i j = ∏ r, ∏ s, ω r s ^ blockEdges A g r s := by
  rw [prod_pairs_by_groups g (fun r s i j => ω r s ^ A i j)]
  refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => ?_
  rw [blockEdges, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- `∑_ij f(ω_{g_i g_j}) = ∑_rs n_r n_s f(ω_rs)`. -/
theorem sum_pairs_eq_sum_groupSize {M : Type*} [AddCommMonoid M] (g : Fin n → Fin K)
    (f : Fin K → Fin K → M) :
    ∑ i, ∑ j, f (g i) (g j) = ∑ r, ∑ s, (groupSize g r * groupSize g s) • f r s := by
  rw [sum_pairs_by_groups g (fun r s _ _ => f r s)]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∀ i, (∑ j, if g i = r ∧ g j = s then f r s else 0) =
      if g i = r then groupSize g s • f r s else 0 := by
    intro i
    split_ifs with hi
    · simp only [hi, true_and]
      rw [← Finset.sum_filter, Finset.sum_const, groupSize]
    · simp [hi]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, ← groupSize, smul_smul]

/-- For a symmetric nonnegative `G` and an adjacency matrix `A`, the product
`∏_{i<j} G_ij^{A_ij} ∏_i G_ii^{A_ii/2}` is the nonnegative square root of `∏_ij G_ij^{A_ij}`. -/
theorem sq_prod_lt_mul_prod_diag {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {G : Fin n → Fin n → ℝ}
    (hG : ∀ i j, G i j = G j i) :
    ((∏ i, ∏ j with i < j, G i j ^ A i j) * ∏ i, G i i ^ (A i i / 2)) ^ 2 =
      ∏ i, ∏ j, G i j ^ A i j := by
  rw [prod_pairs_symm (H := fun i j => G i j ^ A i j) (fun i j => by rw [hG, hA.1])]
  rw [mul_pow, ← Finset.prod_pow (s := univ) (f := fun i => G i i ^ (A i i / 2))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (hA.2 i))]

/-- A product of Poisson probabilities over the pairs `i < j`, and of the self-edges, regrouped:
the factorials into the normalizer, the rates into `∏_{i<j} λ_ij^{A_ij} ∏_i λ_ii^{A_ii/2}`, and the
exponentials into `exp(-½ ∑_ij λ_ij)`, for a symmetric rate `λ` whose self-edge rate is
`λ_ii / 2`. -/
theorem prod_poisson_pairs (A : Fin n → Fin n → ℕ) {rate : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, rate i j = rate j i) :
    (∏ i, ∏ j with i < j, rate i j ^ A i j / (A i j).factorial * Real.exp (-rate i j)) *
        ∏ i, (rate i i / 2) ^ (A i i / 2) / (A i i / 2).factorial * Real.exp (-(rate i i / 2)) =
      (normalizer A : ℝ)⁻¹ *
        ((∏ i, ∏ j with i < j, rate i j ^ A i j) * ∏ i, rate i i ^ (A i i / 2)) *
        Real.exp (-(1 / 2 * ∑ i, ∑ j, rate i j)) := by
  rw [← sum_lt_add_half_diag hsym, neg_add, Real.exp_add]
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  simp only [normalizer, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_mul_inv, mul_pow, inv_pow, mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring

/-- For a symmetric nonnegative `ω`, `∏_{i<j} ω_{g_i g_j}^{A_ij} ∏_i ω_{g_i g_i}^{A_ii/2}` regrouped by
blocks: `∏_rs ω_rs^{m_rs/2}`, a real power. -/
theorem prod_lt_mul_prod_diag_eq_rpow {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    (∏ i, ∏ j with i < j, ω (g i) (g j) ^ A i j) * ∏ i, ω (g i) (g i) ^ (A i i / 2) =
      ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) := by
  have h1 := sq_prod_lt_mul_prod_diag hA (G := fun i j => ω (g i) (g j)) (fun i j => hsym _ _)
  rw [prod_pow_adj_eq_prod_pow_blockEdges] at h1
  have h2 : (∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2)) ^ 2 =
      ∏ r, ∏ s, ω r s ^ blockEdges A g r s := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hω r s), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  refine (pow_left_inj₀ ?_ ?_ two_ne_zero).mp (h1.trans h2.symm)
  · exact mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => pow_nonneg (hω _ _) _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hω _ _) _)
  · exact Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun s _ => Real.rpow_nonneg (hω _ _) _

/-- For nonnegative `θ`, `∏_{i<j} (θ_i θ_j)^{A_ij} ∏_i (θ_i²)^{A_ii/2} = ∏_i θ_i^{k_i}`. -/
theorem prod_lt_mul_prod_diag_theta {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) :
    (∏ i, ∏ j with i < j, (θ i * θ j) ^ A i j) * ∏ i, (θ i ^ 2) ^ (A i i / 2) =
      ∏ i, θ i ^ degree A i := by
  have h1 := sq_prod_lt_mul_prod_diag hA (G := fun i j => θ i * θ j) (fun i j => mul_comm _ _)
  simp only [← sq] at h1
  have h2 : (∏ i, θ i ^ degree A i) ^ 2 = ∏ i, ∏ j, (θ i * θ j) ^ A i j := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm (f := fun i j => θ j ^ A i j)]
    simp_rw [Finset.prod_pow_eq_pow_sum, degree]
    rw [sq]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => hA.1 j i
  refine (pow_left_inj₀ ?_ ?_ two_ne_zero).mp (h1.trans h2.symm)
  · exact mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
      pow_nonneg (mul_nonneg (hθ _) (hθ _)) _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (sq_nonneg _) _)
  · exact Finset.prod_nonneg fun i _ => pow_nonneg (hθ _) _

end Karrer2011
