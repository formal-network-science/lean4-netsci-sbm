module

public import NetworkScience.Multigraph.Configuration
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The likelihood of the microcanonical degree-corrected stochastic block model

The microcanonical stochastic block model fixes the degrees `k` of the vertices and the block counts
`e` exactly: it draws uniformly a pairing of the half-edges, `k_i` of them at vertex `i`, among
those with the block counts `e`, and returns its multigraph (Peixoto 2017, Section II).

* `microLikelihood k b e G`: the probability of the multigraph `G`, `Ξ(G) / Ω(e)` when `G` has the
  degrees `k` and the block counts `e`, and `0` otherwise, with
  `Ξ(G) = ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)` pairings that make `G` (King 2004) among the
  `Ω(e) = ∏_r e_r! / (∏_{r<s} e_rs! ∏_r e_rr!!)` with the block counts `e` (Peixoto 2017,
  Eqs. (1)-(3)).
* `microLikelihood_eq_card_div_card`: it is the fraction of the pairings with block counts `e` that
  make `G`.
* `hasSum_microLikelihood`: it is a probability distribution on the multigraphs.

O. D. King, *Comment on "Subgraphs in random networks"*, Physical Review E 70, 058101 (2004).
T. P. Peixoto, *Nonparametric Bayesian inference of the microcanonical stochastic block model*,
Physical Review E 95, 012317 (2017). -/

@[expose] public section

open Finset Equiv.Perm NetworkScience

namespace NetSciSbm

variable {V β : Type*} [Fintype V] [LinearOrder V] [Fintype β] [LinearOrder β]

/-- The likelihood of the microcanonical degree-corrected stochastic block model with the degrees
`k` and the block counts `e`:
`∏_i k_i! ∏_{r<s} e_rs! ∏_r e_rr!! / (∏_{i<j} A_ij! ∏_i A_ii!! ∏_r e_r!)`, `e_r = ∑_s e_rs`, when
the multigraph has these degrees and block counts, and `0` otherwise. -/
noncomputable def microLikelihood (k : V → ℕ) (b : V → β) (e : β → β → ℕ) (G : Multigraph V) : ℝ :=
  if (∀ i, G.degree i = k i) ∧ ∀ r s, G.blockEdges b r s = e r s then
    (∏ i, ((k i).factorial : ℝ)) /
        ((∏ i, ∏ j with i < j, ((G.adj i j).factorial : ℝ)) *
          ∏ i, ((G.adj i i).doubleFactorial : ℝ)) /
      ((∏ r, ((∑ s, e r s).factorial : ℝ)) /
        ((∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) * ∏ r, ((e r r).doubleFactorial : ℝ)))
  else 0

/-- The half-edges of the vertices of degrees `k`: `k_i` at vertex `i`. -/
abbrev HalfEdge (k : V → ℕ) : Type _ := Σ i, Fin (k i)

/-- The pairings of the half-edges with the block counts `e`, those that the microcanonical model
draws from. -/
noncomputable def blockPairings (k : V → ℕ) (b : V → β) (e : β → β → ℕ) :
    Finset (Equiv.Perm (HalfEdge k)) :=
  open scoped Classical in {σ | IsPairing σ ∧ classPairCount (fun x => b x.1) σ = e}

/-- Vertex `i` has `k_i` half-edges. -/
theorem card_halfEdge_fst (k : V → ℕ) (i : V) : #{x : HalfEdge k | x.1 = i} = k i := by
  rw [card_filter, Fintype.sum_sigma]
  simp [apply_ite Finset.card]

omit [LinearOrder V] [Fintype β] in
/-- Block `r` has `∑_{i ∈ r} k_i` half-edges. -/
theorem card_halfEdge_block (k : V → ℕ) (b : V → β) (r : β) :
    #{x : HalfEdge k | b x.1 = r} = ∑ i with b i = r, k i := by
  rw [card_filter, Fintype.sum_sigma, sum_filter]
  simp [apply_ite Finset.card]

theorem mem_blockPairings {k : V → ℕ} {b : V → β} {e : β → β → ℕ} {σ : Equiv.Perm (HalfEdge k)} :
    σ ∈ blockPairings k b e ↔ IsPairing σ ∧ classPairCount (fun x => b x.1) σ = e := by
  simp [blockPairings]

/-- The number `Ω(e)` of the pairings with block counts `e`, multiplied out:
`Ω(e) ∏_{r<s} e_rs! ∏_r e_rr!! = ∏_r e_r!` (Peixoto 2017, Eq. (1)). -/
theorem card_blockPairings_mul {k : V → ℕ} {b : V → β} {e : β → β → ℕ}
    (hsymm : ∀ r s, e r s = e s r) (heven : ∀ r, Even (e r r))
    (hk : ∀ r, ∑ i with b i = r, k i = ∑ s, e r s) :
    #(blockPairings k b e) * (∏ r, ∏ s with r < s, (e r s).factorial) *
      ∏ r, (e r r).doubleFactorial = ∏ r, (∑ s, e r s).factorial := by
  have hrow : ∀ r, ∑ s, e r s = #{x : HalfEdge k | b x.1 = r} := fun r => by
    rw [card_halfEdge_block, hk]
  simp only [hrow]
  rw [← card_isPairing_classPairCount_mul (fun x : HalfEdge k => b x.1) hsymm heven hrow,
    ← Nat.card_eq_finsetCard]
  simp only [mem_blockPairings]

/-- The microcanonical likelihood of `G` is the fraction of the pairings with block counts `e`
whose multigraph is `G` (Peixoto 2017, Eq. (3)). -/
theorem microLikelihood_eq_card_div_card {k : V → ℕ} {b : V → β} {e : β → β → ℕ}
    (hsymm : ∀ r s, e r s = e s r) (heven : ∀ r, Even (e r r))
    (hk : ∀ r, ∑ i with b i = r, k i = ∑ s, e r s) (G : Multigraph V) [DecidableEq (Multigraph V)] :
    microLikelihood k b e G =
      (#{σ ∈ blockPairings k b e | Multigraph.ofPairing Sigma.fst σ = G} : ℝ) /
        #(blockPairings k b e) := by
  have hcomp : ∀ σ : Equiv.Perm (HalfEdge k), IsPairing σ → ∀ r s,
      (Multigraph.ofPairing Sigma.fst σ).blockEdges b r s =
        classPairCount (fun x => b x.1) σ r s := fun σ hσ r s =>
    Multigraph.blockEdges_ofPairing Sigma.fst b hσ r s
  unfold microLikelihood
  split_ifs with h
  · have hΩ := card_blockPairings_mul hsymm heven hk
    have hΞ := Multigraph.card_isPairing_ofPairing_eq (S := HalfEdge k) Sigma.fst G fun i => by
      rw [h.1, card_halfEdge_fst]
    have hcard : #{σ ∈ blockPairings k b e | Multigraph.ofPairing Sigma.fst σ = G} =
        Nat.card {σ : Equiv.Perm (HalfEdge k) //
          IsPairing σ ∧ Multigraph.ofPairing Sigma.fst σ = G} := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
      rw [mem_filter, mem_blockPairings]
      refine ⟨fun hσ => ⟨hσ.1.1, hσ.2⟩, fun hσ => ⟨⟨hσ.1, ?_⟩, hσ.2⟩⟩
      funext r s
      rw [← hcomp σ hσ.1, hσ.2, h.2]
    simp only [card_halfEdge_fst] at hΞ
    rw [hcard]
    have hΩ' : (∏ r, ((∑ s, e r s).factorial : ℝ)) = #(blockPairings k b e) *
        (∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) * ∏ r, ((e r r).doubleFactorial : ℝ) := by
      exact_mod_cast hΩ.symm
    have hΞ' : (∏ i, ((k i).factorial : ℝ)) = Nat.card {σ : Equiv.Perm (HalfEdge k) //
        IsPairing σ ∧ Multigraph.ofPairing Sigma.fst σ = G} *
          (∏ i, ∏ j with i < j, ((G.adj i j).factorial : ℝ)) *
            ∏ i, ((G.adj i i).doubleFactorial : ℝ) := by
      exact_mod_cast hΞ.symm
    have h1 : (∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ => by positivity
    have h2 : (∏ r, ((e r r).doubleFactorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun _ _ => by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have h3 : (∏ i, ∏ j with i < j, ((G.adj i j).factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ => by positivity
    have h4 : (∏ i, ((G.adj i i).doubleFactorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun _ _ => by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    rw [hΩ', hΞ', mul_assoc, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero h3 h4),
      mul_div_cancel_right₀ _ (mul_ne_zero h1 h2)]
  · rw [filter_eq_empty_iff.2, card_empty, Nat.cast_zero, zero_div]
    rintro σ hσ rfl
    obtain ⟨hσ, he⟩ := mem_blockPairings.1 hσ
    exact h ⟨fun i => by rw [Multigraph.degree_ofPairing _ hσ, card_halfEdge_fst],
      fun r s => by rw [hcomp σ hσ, he]⟩

/-- The microcanonical likelihood is a probability distribution on the multigraphs, when the block
counts `e` are symmetric with an even diagonal and the degrees of each block add up to its row
(Peixoto 2017, Eq. (3)). -/
theorem hasSum_microLikelihood {k : V → ℕ} {b : V → β} {e : β → β → ℕ}
    (hsymm : ∀ r s, e r s = e s r) (heven : ∀ r, Even (e r r))
    (hk : ∀ r, ∑ i with b i = r, k i = ∑ s, e r s) : HasSum (microLikelihood k b e) 1 := by
  classical
  have hpos : (#(blockPairings k b e) : ℝ) ≠ 0 := fun h0 => by
    have h := card_blockPairings_mul hsymm heven hk
    rw [Nat.cast_eq_zero.1 h0, zero_mul, zero_mul] at h
    exact (prod_pos fun r _ => Nat.factorial_pos (∑ s, e r s)).ne h
  have hsum : ∑ G ∈ (blockPairings k b e).image (Multigraph.ofPairing Sigma.fst),
      microLikelihood k b e G = 1 := by
    simp only [microLikelihood_eq_card_div_card hsymm heven hk, ← sum_div]
    rw [← Nat.cast_sum, ← card_eq_sum_card_image, div_self hpos]
  refine hsum ▸ hasSum_sum_of_ne_finset_zero fun G hG => ?_
  rw [microLikelihood_eq_card_div_card hsymm heven hk, filter_eq_empty_iff.2, card_empty,
    Nat.cast_zero, zero_div]
  exact fun σ hσ h => hG (mem_image.2 ⟨σ, hσ, h⟩)

end NetSciSbm
