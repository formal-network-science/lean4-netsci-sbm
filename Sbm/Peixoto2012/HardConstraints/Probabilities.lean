module

public import Sbm.Peixoto2012.HardConstraints.Configurations
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Sec. V: the probabilities of parallel edges and self-loops

The exact laws behind the heuristic of Sec. V, and their expansions for fixed degrees as the
number of half-edges grows:

* Eq. (36): in a uniformly random pairing of two sets of `n` half-edges, the number of the `a`
  half-edges of `i` paired with the `b` half-edges of `j` is hypergeometric; these laws are not
  independent across vertex pairs;
* Eqs. (46)-(47): the probability that a vertex with `k` of the `e` half-edges of a block has no
  self-loop in a uniformly random pairing; Eq. (51) for directed pairings;
* the law of the number of its self-loops, `P̂`;
* the expansions (48), (49), (52), (56), (57);
* the moments of a binomial number `k'` of half-edges (the paper's `⟨k'⟩`, `⟨k'²⟩`). -/

@[expose] public section

namespace Peixoto2012

open Finset Real Filter Asymptotics

/-- The hypergeometric law: `C(b, m) C(n - b, a - m) / C(n, a)` for `m ≤ a`, and `0` for
`m > a`. -/
noncomputable def hypergeomProb (n a b m : ℕ) : ℝ :=
  if m ≤ a then (b.choose m * (n - b).choose (a - m) : ℝ) / n.choose a else 0

/-- **Eq. (36)** (`eq:hypergeom`): for a uniformly random bijection `f` between two sets of `n`
half-edges, the number of the `a` half-edges of `A` sent into the `b` half-edges of `B` is
hypergeometric: `#{f | #(f(A) ∩ B) = m} = C(b, m) C(n - b, a - m) n! / C(n, a)`. -/
theorem equation36 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hXY : Fintype.card X = Fintype.card Y) (A : Finset X) (B : Finset Y) (m : ℕ) :
    (#{f : X ≃ Y | #{x ∈ A | f x ∈ B} = m} : ℝ) =
      hypergeomProb (Fintype.card X) (#A) (#B) m * (Fintype.card X).factorial := by
  sorry

/-- The laws (36) of different vertex pairs are not independent (`claim:not_independent`): with
four half-edges on each side, vertex `i` owning the half-edges `0, 1` and `i'` the half-edges
`2, 3` of one side, `j` and `j'` likewise on the other, "two edges between `i` and `j`" and "two
edges between `i'` and `j'`" each have probability `4/24`, but both together also have
probability `4/24`, not `(4/24)²`. -/
theorem not_independent :
    #{f : Fin 4 ≃ Fin 4 | #{x ∈ ({0, 1} : Finset (Fin 4)) | f x ∈ ({0, 1} : Finset (Fin 4))} = 2} *
        #{f : Fin 4 ≃ Fin 4 | #{x ∈ ({2, 3} : Finset (Fin 4)) | f x ∈ ({2, 3} : Finset (Fin 4))} = 2} ≠
      #{f : Fin 4 ≃ Fin 4 | #{x ∈ ({0, 1} : Finset (Fin 4)) | f x ∈ ({0, 1} : Finset (Fin 4))} = 2 ∧
          #{x ∈ ({2, 3} : Finset (Fin 4)) | f x ∈ ({2, 3} : Finset (Fin 4))} = 2} *
        Fintype.card (Fin 4 ≃ Fin 4) := by
  sorry

/-- `P_nl`, Eq. (47): `(e - k)! (e - 2k - 1)!! / ((e - 2k)! (e - 1)!!)`. -/
noncomputable def noLoopProb (e k : ℕ) : ℝ :=
  ((e - k).factorial * (e - 2 * k - 1).doubleFactorial : ℝ) /
    ((e - 2 * k).factorial * (e - 1).doubleFactorial)

/-- **Eq. (47)** (`eq:pnl`): in a uniformly random pairing of `e` half-edges (`e` even), the
probability that none of the `k` half-edges of a vertex (`2k ≤ e`) is paired with another of them
is `P_nl = (e - k)! (e - 2k - 1)!! / ((e - 2k)! (e - 1)!!)`. -/
theorem equation47 {T : Type*} [Fintype T] [DecidableEq T] (hT : Even (Fintype.card T))
    (K : Finset T) (hK : 2 * #K ≤ Fintype.card T) :
    (Nat.card {σ : Equiv.Perm T // IsPairing σ ∧ ∀ x ∈ K, σ x ∉ K} : ℝ) /
        Nat.card {σ : Equiv.Perm T // IsPairing σ} =
      noLoopProb (Fintype.card T) (#K) := by
  sorry

/-- **Eq. (46)** (`eq:pnl_product`): `P_nl = ((e - k)/(e - 1)) ((e - k - 1)/(e - 3)) ⋯ ((e - 2k + 1)/(e - 2k + 1))`,
the probability that the `k` half-edges, placed one after the other, avoid each other. -/
theorem equation46 {e k : ℕ} (he : Even e) (hk : 2 * k ≤ e) :
    noLoopProb e k = ∏ j ∈ range k, ((e - k - j : ℕ) : ℝ) / (e - 2 * j - 1 : ℕ) := by
  sorry

/-- **Eq. (48)** (`eq:lnp01`): for fixed numbers `a`, `b` of half-edges,
`ln [P(0) + P(1)] = -(2/n²) C(a, 2) C(b, 2) + O(1/n³)` as the number `n` of half-edges grows. -/
theorem equation48 (a b : ℕ) :
    (fun n : ℕ => log (hypergeomProb n a b 0 + hypergeomProb n a b 1) +
        2 * (a.choose 2 * b.choose 2 : ℝ) / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  sorry

/-- The number of pairs between the first `a` and the next `b` of `2n` half-edges in a uniformly
random pairing of all of them: the law of the number of edges between two vertices of the same
block, which Eqs. (45) and (55) use with the leading terms of (48) and (56). -/
noncomputable def withinPairProb (n a b m : ℕ) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Fin (2 * n)) // IsPairing σ ∧
      #{x : Fin (2 * n) | x.val < a ∧ a ≤ (σ x).val ∧ (σ x).val < a + b} = m} : ℝ) /
    (2 * n - 1).doubleFactorial

/-- Eq. (48) inside a block (`eq:lnp01_diag`): for fixed `a`, `b`, `ln [P(0) + P(1)] =
-(2/e_rr²) C(a, 2) C(b, 2) + O(1/e_rr³)` as the number `e_rr = 2n` of half-edges grows. -/
theorem equation48_diag (a b : ℕ) :
    (fun n : ℕ => log (withinPairProb n a b 0 + withinPairProb n a b 1) +
        2 * (a.choose 2 * b.choose 2 : ℝ) / (2 * n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  sorry

/-- **Eq. (49)** (`eq:lnpnl`): for a fixed number `k` of half-edges,
`ln P_nl = -(1/e_rr) C(k, 2) + O(1/e_rr²)` as the number `e_rr = 2m` of half-edges grows. The
paper prints `1/e_rs` for `1/e_rr`. -/
theorem equation49 (k : ℕ) :
    (fun m : ℕ => log (noLoopProb (2 * m) k) + (k.choose 2 : ℝ) / (2 * m)) =O[atTop]
      (fun m : ℕ => 1 / (m : ℝ) ^ 2) := by
  sorry

/-- The mean of `f(K)` for `K` binomial with `k` trials and success probability `p`. -/
noncomputable def binomialMean (f : ℕ → ℝ) (k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), f j * k.choose j * p ^ j * (1 - p) ^ (k - j)

/-- The moments of the binomial number `k'_i` of half-edges of `i` towards block `s`
(`claim:binomial_k`, Sec. V B): `⟨k'⟩ = k p` and `⟨k'(k' - 1)⟩ = k (k - 1) p²` with
`p = e_rs / e_r`, while `⟨k'²⟩ = k (k - 1) p² + k p`. The paper writes
`⟨k'²⟩ = k (k - 1) p²`; what its computation uses is `⟨k'(k' - 1)⟩`. -/
theorem binomial_k (k : ℕ) (p : ℝ) :
    binomialMean (fun j => j) k p = k * p ∧
      binomialMean (fun j => j * (j - 1)) k p = k * (k - 1) * p ^ 2 ∧
      binomialMean (fun j => j ^ 2) k p = k * (k - 1) * p ^ 2 + k * p := by
  sorry

/-- **Eq. (51)** (`eq:pnl_dir`): in a uniformly random bijection of the `e` out-half-edges of a
block to its `e` in-half-edges, a vertex with `k⁺` out- and `k⁻` in-half-edges has no self-loop
with probability `C(e - k⁺, k⁻) / C(e, k⁻)`. -/
theorem equation51 {e kout kin : ℕ} (h : kout + kin ≤ e) :
    hypergeomProb e kout kin 0 = ((e - kout).choose kin : ℝ) / e.choose kin := by
  sorry

/-- **Eq. (52)**: `ln P_nl = -k⁺ k⁻ / e_rr + O(1/e_rr²)` for fixed `k⁺`, `k⁻`. -/
theorem equation52 (kout kin : ℕ) :
    (fun e : ℕ => log (hypergeomProb e kout kin 0) + (kout * kin : ℝ) / e) =O[atTop]
      (fun e : ℕ => 1 / (e : ℝ) ^ 2) := by
  sorry

/-- `P̂(m)`: the probability that a vertex with `k` of the `e` half-edges of a block has exactly
`m` self-loops in a uniformly random pairing:
`C(k, 2m) (2m - 1)!! ((e - k)! / (e - 2k + 2m)!) (e - 2k + 2m - 1)!! / (e - 1)!!`. -/
noncomputable def loopProb (e k m : ℕ) : ℝ :=
  if 2 * m ≤ k then
    ((k.choose (2 * m)) * (2 * m - 1).doubleFactorial * ((e - k).factorial : ℝ) /
        (e - 2 * k + 2 * m).factorial * (e - 2 * k + 2 * m - 1).doubleFactorial) /
      (e - 1).doubleFactorial
  else 0

/-- `P̂(m)` is the law of the number of self-loops of the vertex. -/
theorem loopProb_spec {T : Type*} [Fintype T] [DecidableEq T] (hT : Even (Fintype.card T))
    (K : Finset T) (hK : 2 * #K ≤ Fintype.card T) (m : ℕ) :
    (Nat.card {σ : Equiv.Perm T // IsPairing σ ∧ #{x ∈ K | σ x ∈ K} = 2 * m} : ℝ) /
        Nat.card {σ : Equiv.Perm T // IsPairing σ} =
      loopProb (Fintype.card T) (#K) m := by
  sorry

/-- The law of self-loops (`claim:phat`, Sec. V C): `P̂(0) = P_nl`, `P̂(1) = C(k, 2)/e_rr +
O(1/e_rr²)` and `P̂(m) = O(1/e_rr^m)`, for fixed `k`, as `e_rr = 2n` grows. -/
theorem phat (k : ℕ) :
    (∀ e, loopProb e k 0 = noLoopProb e k) ∧
      (fun n : ℕ => loopProb (2 * n) k 1 - (k.choose 2 : ℝ) / (2 * n)) =O[atTop]
        (fun n : ℕ => 1 / (n : ℝ) ^ 2) ∧
      ∀ m : ℕ, (fun n : ℕ => loopProb (2 * n) k m) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ m) := by
  sorry

/-- **Eq. (56)** (`eq:lnmfact`): `ln ⟨m!⟩ = (2/n²) C(a, 2) C(b, 2) + O(1/n³)`, with
`⟨m!⟩ = ∑_m m! P(m)` over the hypergeometric law (36). -/
theorem equation56 (a b : ℕ) :
    (fun n : ℕ => log (∑ m ∈ range (a + 1), (m.factorial : ℝ) * hypergeomProb n a b m) -
        2 * (a.choose 2 * b.choose 2 : ℝ) / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  sorry

/-- Eq. (56) inside a block (`eq:lnmfact_diag`): `ln ⟨m!⟩ = (2/e_rr²) C(a, 2) C(b, 2) +
O(1/e_rr³)`. -/
theorem equation56_diag (a b : ℕ) :
    (fun n : ℕ => log (∑ m ∈ range (a + 1), (m.factorial : ℝ) * withinPairProb n a b m) -
        2 * (a.choose 2 * b.choose 2 : ℝ) / (2 * n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  sorry

/-- **Eq. (57)** (`eq:ln2mfact`): `ln ⟨(2m)!!⟩ = (1/e_rr) C(k, 2) + O(1/e_rr²)`, with
`⟨(2m)!!⟩ = ∑_m (2m)!! P̂(m)`. -/
theorem equation57 (k : ℕ) :
    (fun n : ℕ => log (∑ m ∈ range (k + 1), ((2 * m).doubleFactorial : ℝ) * loopProb (2 * n) k m) -
        (k.choose 2 : ℝ) / (2 * n)) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
  sorry

end Peixoto2012
