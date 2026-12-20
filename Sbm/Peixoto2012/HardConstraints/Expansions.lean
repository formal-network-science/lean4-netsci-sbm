module

public import Sbm.Peixoto2012.HardConstraints.Probabilities

/-! # Sec. V: the expansions of the probabilities of parallel edges and self-loops

For fixed degrees, as the number of half-edges grows: Eqs. (48), (49), (52), (56), (57), their
forms inside a block, and the law of the number of self-loops. -/

@[expose] public section

namespace Peixoto2012

open Finset Real Filter Asymptotics

/-- **Eq. (48)** (`eq:lnp01`): for fixed numbers `a`, `b` of half-edges,
`ln [P(0) + P(1)] = -(2/n²) C(a, 2) C(b, 2) + O(1/n³)` as the number `n` of half-edges grows. -/
theorem equation48 (a b : ℕ) :
    (fun n : ℕ => log (hypergeomProb n a b 0 + hypergeomProb n a b 1) +
        2 * (a.choose 2 * b.choose 2 : ℝ) / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
  sorry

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

/-- **Eq. (52)**: `ln P_nl = -k⁺ k⁻ / e_rr + O(1/e_rr²)` for fixed `k⁺`, `k⁻`. -/
theorem equation52 (kout kin : ℕ) :
    (fun e : ℕ => log (hypergeomProb e kout kin 0) + (kout * kin : ℝ) / e) =O[atTop]
      (fun e : ℕ => 1 / (e : ℝ) ^ 2) := by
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
