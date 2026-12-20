module

public import Sbm.Common.External.Taylor1981.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Sec. VI A: the sampler of the test networks

The samples of Sec. VI are drawn with a Metropolis-Hastings chain on the simple graphs with a
given degree sequence: at each step two edges are chosen at random and their end points swapped,
a move that makes a parallel edge or a self-loop is rejected, and a move from `G` to `G'` is
accepted with probability `min (1, p(G') / p(G))`. The paper states that, the probabilities being
nonzero, the chain fulfills detailed balance, is ergodic, and so samples `p` after equilibrium.

The proposal picks an ordered pair of distinct edges, each with an orientation, uniformly; the
target `p` is any positive function (the paper's
`p ∝ ∑_ij A_ij e_{b_i b_j}` is printed as a sum). -/

@[expose] public section

namespace Peixoto2012

open Finset Filter Topology External.Taylor1981

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The simple graphs on `V` whose degrees are `k`. -/
def DegreeClass (k : V → ℕ) : Type _ :=
  {G : SimpleGraph V // ∀ i, Nat.card (G.neighborSet i) = k i}

noncomputable instance (k : V → ℕ) : Fintype (DegreeClass k) := by
  classical exact Subtype.fintype _

noncomputable instance (k : V → ℕ) : DecidableEq (DegreeClass k) := Classical.decEq _

/-- The proposals: ordered pairs of distinct edges `uv`, `xy` of `G`, with orientations, as
quadruples `(u, v, x, y)`. -/
noncomputable def proposals (G : SimpleGraph V) : Finset (V × V × V × V) := by
  classical exact {q | G.Adj q.1 q.2.1 ∧ G.Adj q.2.2.1 q.2.2.2 ∧ s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2)}

/-- The swap of the proposal `(u, v, x, y)` keeps the graph simple: `uy` and `xv` are not loops
and not edges of `G`. -/
def SwapValid (G : SimpleGraph V) (u v x y : V) : Prop :=
  u ≠ y ∧ x ≠ v ∧ ¬ G.Adj u y ∧ ¬ G.Adj x v

/-- The proposal kernel: the fraction of the proposals at `G` that swap it into `G'`, and, at
`G' = G`, of those that are rejected. -/
noncomputable def swapProposal (k : V → ℕ) (G G' : DegreeClass k) : ℝ := by
  classical exact
    ((#{q ∈ proposals G.1 | IsSwitching G.1 G'.1 q.1 q.2.1 q.2.2.1 q.2.2.2} : ℝ) +
        if G = G' then (#{q ∈ proposals G.1 | ¬ SwapValid G.1 q.1 q.2.1 q.2.2.1 q.2.2.2} : ℝ)
        else 0) / #(proposals G.1)

/-- The Metropolis-Hastings kernel with target `p`: a proposed move to `G' ≠ G` is accepted with
probability `min (1, p(G') / p(G))`. -/
noncomputable def mhKernel (k : V → ℕ) (p : DegreeClass k → ℝ) (G G' : DegreeClass k) : ℝ :=
  if G' = G then
    1 - ∑ H ∈ univ.erase G, swapProposal k G H * min 1 (p H / p G)
  else swapProposal k G G' * min 1 (p G' / p G)

/-- The proposal is symmetric: a swap is undone by a swap. -/
theorem swapProposal_symm (k : V → ℕ) (G G' : DegreeClass k) :
    swapProposal k G G' = swapProposal k G' G := by
  sorry

/-- The chain is a Markov chain: its kernel is nonnegative and its rows sum to `1`. -/
theorem mh_stochastic (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G) :
    (∀ G G', 0 ≤ mhKernel k p G G') ∧ ∀ G, ∑ G', mhKernel k p G G' = 1 := by
  sorry

/-- The chain fulfills detailed balance with respect to `p` (`claim:mh_detailed_balance`). -/
theorem mh_detailed_balance (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G)
    (G G' : DegreeClass k) :
    p G * mhKernel k p G G' = p G' * mhKernel k p G' G := by
  sorry

/-- The chain is ergodic (`claim:swap_ergodic`): some power of its kernel has every entry
positive (irreducible by the switching theorem of Taylor, and aperiodic). -/
theorem mh_ergodic (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G) :
    ∃ n : ℕ, ∀ G G', 0 < (Matrix.of (mhKernel k p) ^ n) G G' := by
  sorry

/-- After equilibrium is reached the chain samples `p` (`claim:swap_ergodic`): the `n`-step
transition probabilities tend to `p(G') / ∑_H p(H)`. -/
theorem mh_converges (k : V → ℕ) (p : DegreeClass k → ℝ) (hp : ∀ G, 0 < p G)
    (G G' : DegreeClass k) :
    Tendsto (fun n : ℕ => (Matrix.of (mhKernel k p) ^ n) G G') atTop
      (𝓝 (p G' / ∑ H, p H)) := by
  sorry

end Peixoto2012
