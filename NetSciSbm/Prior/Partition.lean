module

public import NetSciSbm.ForMathlib.Combinatorics.Compositions
public import NetworkScience.ForMathlib.Probability.PoissonSplitting
public import NetworkScience.Partition.Basic

/-! # The nonparametric prior on the partitions of the vertices

The microcanonical inference of the stochastic block model draws the partition of the `N` vertices
in three steps (Peixoto 2017, Section III B): the number of blocks `B` uniformly in `1, …, N`, the
block sizes uniformly among the `C(N - 1, B - 1)` tuples of positive numbers that add up to `N`, and
the partition uniformly among the `N! / ∏_r n_r!` with these sizes.

* `card_blockSize_eq`: the partitions with the block sizes `n` number `N! / ∏_r n_r!`.
* `partitionPrior b`: the prior,
  `P(b) = ∏_r n_r! / N! ⋅ C(N - 1, B - 1)⁻¹ ⋅ 1/N` for a partition with no empty block, and `0`
  otherwise (Peixoto 2017, Eq. (23); Zhang and Peixoto 2020, Eq. (22)).
* `sum_partitionPrior`: the partitions into `B ≤ N` blocks have probability `1/N` together, and
  `sum_sum_partitionPrior`: the prior is a probability distribution.

T. P. Peixoto, *Nonparametric Bayesian inference of the microcanonical stochastic block model*,
Physical Review E 95, 012317 (2017). L. Zhang and T. P. Peixoto, *Statistical inference of
assortative community structures*, Physical Review Research 2, 043271 (2020). -/

@[expose] public section

open Finset NetworkScience

namespace NetSciSbm

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- The partitions of the vertices with the block sizes `n`, `∑_r n_r = N`, number
`N! / ∏_r n_r!`. -/
theorem card_blockSize_eq {n : β → ℕ} (hn : ∑ r, n r = Fintype.card V) :
    #{b : V → β | blockSize b = n} = Nat.multinomial univ n := by
  have h := ProbabilityTheory.card_countVec_eq (Fintype.card V) n
  rw [ite_eq_left hn] at h
  rw [← h]
  refine card_equiv ((Fintype.equivFin V).arrowCongr (Equiv.refl β)) fun b => ?_
  simp only [mem_filter, mem_univ, true_and]
  refine Eq.congr_left (funext fun r => ?_)
  exact card_equiv (Fintype.equivFin V) fun i => by simp

omit [DecidableEq V] [Fintype β] in
/-- A partition has no empty block when its block sizes are positive. -/
theorem blockSize_pos_iff_surjective {b : V → β} :
    (∀ r, 0 < blockSize b r) ↔ Function.Surjective b := by
  refine forall_congr' fun r => ?_
  rw [blockSize, card_pos]
  simp [Finset.Nonempty]

/-- The partitions with no empty block, each with the weight `∏_r n_r! / N!`, add up to the number
`C(N - 1, B - 1)` of tuples of `B` positive block sizes. -/
theorem sum_surjective_prod_factorial_div [Nonempty V] [Nonempty β] :
    ∑ b : V → β with Function.Surjective b,
        (∏ r, ((blockSize b r).factorial : ℝ)) / (Fintype.card V).factorial =
      ((Fintype.card V - 1).choose (Fintype.card β - 1) : ℝ) := by
  have hmaps : ∀ b ∈ ({b | Function.Surjective b} : Finset (V → β)), blockSize b ∈
      ({x ∈ piAntidiag (univ : Finset β) (Fintype.card V) | ∀ r, 0 < x r} : Finset (β → ℕ)) :=
    fun b hb => mem_filter.2 ⟨mem_piAntidiag.2 ⟨sum_blockSize b, fun r _ => mem_univ r⟩,
      blockSize_pos_iff_surjective.2 (mem_filter.1 hb).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps, ← card_piAntidiag_univ_filter_pos Fintype.card_pos,
    card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn, hpos⟩ := mem_filter.1 hn
  have hsum : ∑ r, n r = Fintype.card V := (mem_piAntidiag.1 hn).1
  have hfiber : ({b | Function.Surjective b} : Finset (V → β)).filter (blockSize · = n) =
      ({b | blockSize b = n} : Finset (V → β)) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact blockSize_pos_iff_surjective.1 hpos
  rw [hfiber, sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], sum_const,
    card_blockSize_eq hsum, nsmul_eq_mul, ← hsum, ← Nat.multinomial_spec univ n]
  have h1 : (∏ r, ((n r).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun r _ => by positivity
  have h2 : (Nat.multinomial univ n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos univ n).ne'
  push_cast
  field_simp

/-- The prior of the partition of the vertices into the blocks `β`,
`P(b) = ∏_r n_r! / N! ⋅ C(N - 1, B - 1)⁻¹ ⋅ 1/N`, for a partition with no empty block. The
partitions with an empty block have probability `0`. -/
noncomputable def partitionPrior (b : V → β) : ℝ :=
  open scoped Classical in
  if Function.Surjective b then
    (∏ r, ((blockSize b r).factorial : ℝ)) / (Fintype.card V).factorial /
      ((Fintype.card V - 1).choose (Fintype.card β - 1) : ℝ) / Fintype.card V
  else 0

/-- The partitions into `B` blocks, `1 ≤ B ≤ N`, have probability `1/N` together. -/
theorem sum_partitionPrior [Nonempty β] (h : Fintype.card β ≤ Fintype.card V) :
    ∑ b : V → β, partitionPrior b = 1 / Fintype.card V := by
  have hβ : 0 < Fintype.card β := Fintype.card_pos
  have : Nonempty V := Fintype.card_pos_iff.1 (hβ.trans_le h)
  have hC : ((Fintype.card V - 1).choose (Fintype.card β - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold partitionPrior
  rw [← sum_filter, ← sum_div, ← sum_div]
  convert congrArg (· / (Fintype.card V : ℝ)) (div_self hC) using 3
  rw [← sum_surjective_prod_factorial_div]

/-- **The prior is a probability distribution** on the partitions of the vertices into
`B = 1, …, N` labelled blocks. -/
theorem sum_sum_partitionPrior [Nonempty V] :
    ∑ B ∈ Icc 1 (Fintype.card V), ∑ b : V → Fin B, partitionPrior b = 1 := by
  have h : ∀ B ∈ Icc 1 (Fintype.card V), ∑ b : V → Fin B, partitionPrior b =
      1 / Fintype.card V := fun B hB => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hB
    have : Nonempty (Fin B) := ⟨⟨0, h1⟩⟩
    exact sum_partitionPrior (by rwa [Fintype.card_fin])
  rw [sum_congr rfl h, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

end NetSciSbm
