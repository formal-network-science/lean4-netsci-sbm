module

public import NetworkScience.Multigraph.Configuration

/-! # The number of configurations with given block counts

`Multigraph.card_isPairing_blockEdges_eq`: the pairings of the half-edges whose multigraph has the
block counts `e` (symmetric, with an even diagonal, the row `r` adding up to the number `e_r` of
half-edges of block `r`) number `∏_r (e_r! / ∏_s e_rs!) ∏_{r < s} e_rs! ∏_r (e_rr - 1)!!`
(Peixoto 2012, Eqs. (37)–(39)): the half-edges of each block are sent to the blocks, `e_rs` of them
to block `s`, in `e_r! / ∏_s e_rs!` ways (Eq. (37)), and are then paired, in `e_rs!` ways between
two blocks and `(e_rr - 1)!!` ways inside a block (Eq. (38)). Divided by `∏_i k_i!`, it is the
paper's `Ω` of Eq. (39).

T. P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Physical Review E 85, 056122 (2012). -/

@[expose] public section

open Finset Equiv.Perm

namespace NetworkScience

namespace Multigraph

variable {S V β : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V] [Fintype β]

/-- **Peixoto (2012), Eqs. (37)–(39)**: the pairings of the half-edges `S`, the half-edge `x`
belonging to the vertex `v x`, whose multigraph has the block counts `e`, number
`∏_r (e_r! / ∏_s e_rs!) ∏_{r < s} e_rs! ∏_r (e_rr - 1)!!`, when `e` is symmetric with an even
diagonal and `e_r = ∑_s e_rs` is the number of half-edges of block `r`. -/
theorem card_isPairing_blockEdges_eq [LinearOrder β] (v : S → V) (b : V → β) {e : β → β → ℕ}
    (hsymm : ∀ r s, e r s = e s r) (heven : ∀ r, Even (e r r))
    (hrow : ∀ r, ∑ s, e r s = #{x | b (v x) = r}) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ ∀ r s, (ofPairing v σ).blockEdges b r s = e r s} =
      (∏ r, Nat.multinomial univ (e r)) * (∏ r, ∏ s with r < s, (e r s).factorial) *
        ∏ r, (e r r - 1).doubleFactorial := by
  rw [← card_isPairing_classPairCount (b ∘ v) hsymm heven hrow]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => and_congr_right fun hσ => ?_)
  simp only [blockEdges_ofPairing v b hσ, funext_iff]

end Multigraph

end NetworkScience
