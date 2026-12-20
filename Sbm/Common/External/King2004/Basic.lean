module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # King (2004): the configurations that make a multigraph

O. D. King, *Comment on "Subgraphs in random networks"*, Physical Review E 70, 058101 (2004).

In the configuration model the half-edges ("stubs") of the vertices are paired uniformly at
random. A simple graph with degrees `k_i` comes from `∏_i k_i!` pairings, but a multigraph comes
from fewer: a vertex pair joined by `w_ij` parallel edges divides the number by `w_ij!`, and a
vertex with `w_ii` self-loops by `w_ii! 2^{w_ii}`, so that multigraphs are not equally likely.

Here the half-edges form a finite type `S`, the half-edge `s` belongs to the vertex `v s`, a
pairing is an involution of `S` with no fixed point, and `w i j` (for `i ≠ j`) is the number of
edges between `i` and `j`, `w i i` the number of self-loops at `i`. -/

@[expose] public section

namespace External.King2004

open Finset

variable {S V : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- A pairing of the half-edges: an involution with no fixed point. -/
def IsPairing (σ : Equiv.Perm S) : Prop := σ * σ = 1 ∧ ∀ s, σ s ≠ s

/-- The pairing `σ` makes the multigraph with `w i j` edges between `i ≠ j` and `w i i`
self-loops at `i`: `w i j` half-edges of `i` are paired with half-edges of `j`, and `2 w i i` with
half-edges of `i`. -/
def Makes (v : S → V) (σ : Equiv.Perm S) (w : V → V → ℕ) : Prop :=
  (∀ i j, i ≠ j → #{s | v s = i ∧ v (σ s) = j} = w i j) ∧
    ∀ i, #{s | v s = i ∧ v (σ s) = i} = 2 * w i i

/-- The number of pairings that make a multigraph `w` whose degrees are those of the half-edges is
`∏_i k_i! / (∏_{i < j} w_ij! ∏_i w_ii! 2^{w_ii})`. -/
theorem card_pairings_makes [LinearOrder V] (v : S → V) (w : V → V → ℕ)
    (hsymm : ∀ i j, w i j = w j i)
    (hdeg : ∀ i, (∑ j with j ≠ i, w i j) + 2 * w i i = #{s | v s = i}) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ Makes v σ w} *
        (∏ i, ∏ j with i < j, (w i j).factorial) * ∏ i, ((w i i).factorial * 2 ^ w i i) =
      ∏ i, (#{s | v s = i}).factorial := by
  sorry

end External.King2004
