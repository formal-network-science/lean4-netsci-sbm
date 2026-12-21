module

public import NetSciSbm.ForMathlib.Algebra.OrderedPairs
public import NetworkScience.Multigraph.Blocks
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! # The likelihood of the Poisson degree-corrected stochastic block model

In the degree-corrected stochastic block model of Karrer and Newman (2011), the numbers of edges of
a multigraph are independent Poisson variables, of mean `θ_i θ_j ω_{b_i b_j}` between two vertices
`i` and `j` and `θ_i² ω_{b_i b_i} / 2` for the self-loops of `i`, with `ω` symmetric.

* `poissonLikelihood G b θ ω`: the probability of the multigraph `G`. With `θ = 1` it is the model
  without degree correction.
* `poissonLikelihood_eq`: it depends on `G` through its degrees, its block counts and a factor of
  `G` alone,
  `∏_i θ_i^{k_i} ∏_{r<s} ω_rs^{e_rs} e^{-ω_rs θ̂_r θ̂_s} ∏_r ω_rr^{e_rr/2} e^{-ω_rr θ̂_r²/2} /
  (∏_{i<j} A_ij! ∏_i A_ii!!)`, with `θ̂_r = ∑_{i ∈ r} θ_i` (Karrer and Newman 2011, Eqs. (14)-(16);
  Peixoto 2017, Eq. (46)).
* `poissonLikelihood_eq_exp_mul`: the same with the powers of `ω` and the means over the pairs of
  vertices, for any `ω`.
* `prod_mul_pow_adj`, `prod_pow_adj`, `sum_mul_rate`: the steps, the powers of `θ`, the powers of
  `ω`, and the means.

B. Karrer and M. E. J. Newman, *Stochastic blockmodels and community structure in networks*,
Physical Review E 83, 016107 (2011). T. P. Peixoto, *Nonparametric Bayesian inference of the
microcanonical stochastic block model*, Physical Review E 95, 012317 (2017). -/

@[expose] public section

open Finset NetworkScience

namespace NetSciSbm

variable {V β : Type*} [Fintype V] [LinearOrder V]

/-- The likelihood of the Poisson degree-corrected stochastic block model: independent Poisson
numbers of edges, of mean `θ_i θ_j ω_{b_i b_j}` between `i < j` and `θ_i² ω_{b_i b_i} / 2` of
self-loops at `i`, of which there are `A_ii / 2`. -/
noncomputable def poissonLikelihood (G : Multigraph V) (b : V → β) (θ : V → ℝ)
    (ω : β → β → ℝ) : ℝ :=
  (∏ i, ∏ j with i < j, Real.exp (-(θ i * θ j * ω (b i) (b j))) *
      (θ i * θ j * ω (b i) (b j)) ^ G.adj i j / (G.adj i j).factorial) *
    ∏ i, Real.exp (-(θ i ^ 2 * ω (b i) (b i) / 2)) *
      (θ i ^ 2 * ω (b i) (b i) / 2) ^ (G.adj i i / 2) / (G.adj i i / 2).factorial

/-- The powers of `θ` in the likelihood: `∏_{i<j} (θ_i θ_j)^{A_ij} ∏_i (θ_i²)^{A_ii/2} =
∏_i θ_i^{k_i}`. -/
theorem prod_mul_pow_adj {M : Type*} [CommMonoid M] (G : Multigraph V) (θ : V → M) :
    (∏ i, ∏ j with i < j, (θ i * θ j) ^ G.adj i j) * ∏ i, (θ i ^ 2) ^ (G.adj i i / 2) =
      ∏ i, θ i ^ G.degree i := by
  simp only [Multigraph.degree, ← prod_pow_eq_pow_sum]
  rw [Fintype.prod_prod_eq_prod_lt_mul]
  congr 1
  · exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [mul_pow, G.adj_comm j i]
  · exact prod_congr rfl fun i _ => by
      rw [← pow_mul, Nat.two_mul_div_two_of_even (G.even_adj_self i)]

/-- The likelihood of the Poisson degree-corrected stochastic block model, factored over the pairs
of vertices: `e^{-(∑_{i<j} θ_i θ_j ω_{b_i b_j} + ∑_i θ_i² ω_{b_i b_i} / 2)} ∏_i θ_i^{k_i}
∏_{i<j} ω_{b_i b_j}^{A_ij} ∏_i ω_{b_i b_i}^{A_ii/2} / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
theorem poissonLikelihood_eq_exp_mul (G : Multigraph V) (b : V → β) (θ : V → ℝ)
    (ω : β → β → ℝ) :
    poissonLikelihood G b θ ω =
      Real.exp (-(∑ i, ∑ j with i < j, θ i * θ j * ω (b i) (b j) +
          ∑ i, θ i ^ 2 * ω (b i) (b i) / 2)) *
        (∏ i, θ i ^ G.degree i) *
        ((∏ i, ∏ j with i < j, ω (b i) (b j) ^ G.adj i j) *
          ∏ i, ω (b i) (b i) ^ (G.adj i i / 2)) /
        ((∏ i, ∏ j with i < j, ((G.adj i j).factorial : ℝ)) *
          ∏ i, ((G.adj i i).doubleFactorial : ℝ)) := by
  -- the `A_ii / 2` self-loops of `i` contribute `(A_ii / 2)! 2^{A_ii / 2} = A_ii!!`
  have hdiag : ∀ i, Real.exp (-(θ i ^ 2 * ω (b i) (b i) / 2)) *
      (θ i ^ 2 * ω (b i) (b i) / 2) ^ (G.adj i i / 2) / ((G.adj i i / 2).factorial : ℝ) =
      Real.exp (-(θ i ^ 2 * ω (b i) (b i) / 2)) * ((θ i ^ 2) ^ (G.adj i i / 2) *
        ω (b i) (b i) ^ (G.adj i i / 2)) / ((G.adj i i).doubleFactorial : ℝ) := fun i => by
    rw [G.adj_self, Nat.mul_div_cancel_left _ two_pos, Nat.doubleFactorial_two_mul, div_pow,
      mul_pow]
    push_cast
    field_simp
  unfold poissonLikelihood
  simp only [← prod_mul_pow_adj G θ, hdiag, mul_pow _ (ω _ _), prod_div_distrib, prod_mul_distrib,
    neg_add, Real.exp_add, ← sum_neg_distrib, Real.exp_sum]
  ring

/-- The powers of a symmetric function of the blocks, as a product over the unordered pairs of
vertices. -/
private theorem prod_pow_adj_eq_prod_sym2 {M : Type*} [CommMonoid M] (G : Multigraph V) (b : V → β)
    {ω : β → β → M} (hω : ∀ r s, ω r s = ω s r) :
    (∏ i, ∏ j with i < j, ω (b i) (b j) ^ G.adj i j) * ∏ i, ω (b i) (b i) ^ (G.adj i i / 2) =
      ∏ z, Sym2.lift ⟨ω, hω⟩ (z.map b) ^ G.mult z := by
  rw [Fintype.prod_sym2_eq_prod_lt_mul]
  congr 1
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    rw [G.adj_of_ne (mem_filter.1 hj).2.ne]
    rfl
  · refine prod_congr rfl fun i _ => ?_
    rw [G.adj_self, Nat.mul_div_cancel_left _ two_pos]
    rfl

variable [Fintype β] [LinearOrder β]

/-- The powers of `ω` in the likelihood: for `ω` symmetric, `∏_{i<j} ω_{b_i b_j}^{A_ij}
∏_i ω_{b_i b_i}^{A_ii/2} = ∏_{r<s} ω_rs^{e_rs} ∏_r ω_rr^{e_rr/2}`. Each edge of `G` is an edge of
its quotient by `b`, between the blocks of its ends. -/
theorem prod_pow_adj {M : Type*} [CommMonoid M] (G : Multigraph V) (b : V → β) {ω : β → β → M}
    (hω : ∀ r s, ω r s = ω s r) :
    (∏ i, ∏ j with i < j, ω (b i) (b j) ^ G.adj i j) * ∏ i, ω (b i) (b i) ^ (G.adj i i / 2) =
      (∏ r, ∏ s with r < s, ω r s ^ G.blockEdges b r s) *
        ∏ r, ω r r ^ (G.blockEdges b r r / 2) := by
  have h := prod_pow_adj_eq_prod_sym2 (G.quotient b) id hω
  simp only [id, Multigraph.adj_quotient] at h
  rw [prod_pow_adj_eq_prod_sym2 G b hω, h, ← prod_fiberwise univ (Sym2.map b)]
  refine prod_congr rfl fun w _ => ?_
  rw [show Sym2.map (fun r : β => r) w = w from congrFun Sym2.map_id w, Multigraph.quotient,
    ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]

/-- The means in the likelihood: for `ω` symmetric, `∑_{i<j} θ_i θ_j ω_{b_i b_j} +
∑_i θ_i² ω_{b_i b_i} / 2 = ∑_{r<s} ω_rs θ̂_r θ̂_s + ∑_r ω_rr θ̂_r² / 2`, with
`θ̂_r = ∑_{i ∈ r} θ_i`. -/
theorem sum_mul_rate (b : V → β) (θ : V → ℝ) {ω : β → β → ℝ} (hω : ∀ r s, ω r s = ω s r) :
    ∑ i, ∑ j with i < j, θ i * θ j * ω (b i) (b j) + ∑ i, θ i ^ 2 * ω (b i) (b i) / 2 =
      ∑ r, ∑ s with r < s, ω r s * (∑ i with b i = r, θ i) * (∑ i with b i = s, θ i) +
        ∑ r, ω r r * (∑ i with b i = r, θ i) ^ 2 / 2 := by
  have h1 := Fintype.sum_lt_add_sum_diag_div_two (f := fun i j => θ i * θ j * ω (b i) (b j))
    fun i j => by rw [hω]; ring
  have h2 := Fintype.sum_lt_add_sum_diag_div_two
    (f := fun r s => ω r s * (∑ i with b i = r, θ i) * (∑ i with b i = s, θ i))
    fun r s => by rw [hω]; ring
  have h3 : ∑ i, ∑ j, θ i * θ j * ω (b i) (b j) =
      ∑ r, ∑ s, ω r s * (∑ i with b i = r, θ i) * (∑ i with b i = s, θ i) := by
    rw [← sum_fiberwise (M := ℝ) univ b]
    refine sum_congr rfl fun r _ => ?_
    simp_rw [mul_assoc (ω r _), sum_mul_sum, mul_sum]
    refine Eq.trans (sum_congr rfl fun i hi => ?_) sum_comm
    rw [← sum_fiberwise (M := ℝ) univ b]
    refine sum_congr rfl fun s _ => ?_
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]
    ring
  simp only [pow_two, ← mul_assoc] at h1 h2 ⊢
  rw [h1, h3, ← h2]

/-- **The likelihood of the Poisson degree-corrected stochastic block model** depends on the
multigraph through its degrees, its block counts and a factor of the multigraph alone:
`∏_i θ_i^{k_i} ∏_{r<s} ω_rs^{e_rs} e^{-ω_rs θ̂_r θ̂_s} ∏_r ω_rr^{e_rr/2} e^{-ω_rr θ̂_r²/2} /
(∏_{i<j} A_ij! ∏_i A_ii!!)`, with `θ̂_r = ∑_{i ∈ r} θ_i` and `ω` symmetric. -/
theorem poissonLikelihood_eq (G : Multigraph V) (b : V → β) (θ : V → ℝ) {ω : β → β → ℝ}
    (hω : ∀ r s, ω r s = ω s r) :
    poissonLikelihood G b θ ω =
      (∏ i, θ i ^ G.degree i) *
        ((∏ r, ∏ s with r < s, ω r s ^ G.blockEdges b r s *
            Real.exp (-(ω r s * (∑ i with b i = r, θ i) * (∑ i with b i = s, θ i)))) *
          ∏ r, ω r r ^ (G.blockEdges b r r / 2) *
            Real.exp (-(ω r r * (∑ i with b i = r, θ i) ^ 2 / 2))) /
        ((∏ i, ∏ j with i < j, ((G.adj i j).factorial : ℝ)) *
          ∏ i, ((G.adj i i).doubleFactorial : ℝ)) := by
  rw [poissonLikelihood_eq_exp_mul, sum_mul_rate b θ hω, prod_pow_adj G b hω]
  simp only [neg_add, Real.exp_add, ← sum_neg_distrib, Real.exp_sum, prod_mul_distrib]
  ring

end NetSciSbm
