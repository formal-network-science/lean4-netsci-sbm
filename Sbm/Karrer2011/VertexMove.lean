module

public import Sbm.Karrer2011.DegreeCorrected

/-! # Section III: the change of the objective when one vertex moves

When vertex `i` moves from group `r` to group `s`, only `κ_r`, `κ_s`, `m_rt` and `m_st` change,
and the change of the objective of Eq. (23) is given by Eq. (25). The paper prints the first terms
of Eq. (25) as `a(m_rt + k_it) - a(m_rt)`; the moved vertex takes its `k_it` edges to group `t`
out of `m_rt`, and the formula holds with `a(m_rt - k_it) - a(m_rt)`, the reading stated here. -/

@[expose] public section

open Finset

namespace Karrer2011

variable {n K : ℕ}

/-- **Section III** (`karrer2011:move-local`): when vertex `i` moves from group `r` to group
`s ≠ r`, only `κ_r`, `κ_s`, `m_rt` and `m_st` (any `t`, `m` symmetric) can change, and the
numbers `k_it` of edges from `i` to the other vertices of each group `t` do not depend on the
group of `i`. -/
theorem sectionIII_moveLocal (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) (s : Fin K) :
    (∀ t t', t ≠ g i → t ≠ s → t' ≠ g i → t' ≠ s →
        blockEdges A (Function.update g i s) t t' = blockEdges A g t t') ∧
      (∀ t, t ≠ g i → t ≠ s → groupDegree A (Function.update g i s) t = groupDegree A g t) ∧
      ∀ t, edgesToGroup A (Function.update g i s) i t = edgesToGroup A g i t := by
  sorry

/-- **Equation (25)** (`karrer2011:eq:25`): the change of the objective of Eq. (23) when vertex `i`
moves from group `r = g i` to group `s ≠ r`, with `k_it` the number of edges from `i` to the
other vertices of group `t`, `u_i = A_ii / 2` the number of self-edges of `i`, `a(x) = 2x log x`
and `b(x) = x log x`. Misprint corrected: the paper prints `a(m_rt + k_it)` for the first term,
where the formula holds with `a(m_rt - k_it)`. -/
theorem equation25 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) (i : Fin n)
    {s : Fin K} (hs : s ≠ g i) :
    let r := g i
    let m := fun t t' => (blockEdges A g t t' : ℝ)
    let κ := fun t => (groupDegree A g t : ℝ)
    let k := fun t => (edgesToGroup A g i t : ℝ)
    let u := ((A i i / 2 : ℕ) : ℝ)
    objectiveDC A (Function.update g i s) - objectiveDC A g =
      (∑ t with t ≠ r ∧ t ≠ s,
          (aFn (m r t - k t) - aFn (m r t) + aFn (m s t + k t) - aFn (m s t))) +
        (aFn (m r s + k r - k s) - aFn (m r s)) +
        (bFn (m r r - 2 * (k r + u)) - bFn (m r r) + bFn (m s s + 2 * (k s + u)) - bFn (m s s)) -
        aFn (κ r - degree A i) + aFn (κ r) - aFn (κ s + degree A i) + aFn (κ s) := by
  sorry

end Karrer2011
