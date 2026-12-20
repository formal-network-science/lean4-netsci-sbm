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

/-- When vertex `i` moves to group `s`, a vertex `j` is in a group `t` other than the old group
`g i` and the new group `s` after the move exactly when it is before. -/
theorem move_update_eq_iff (g : Fin n → Fin K) (i : Fin n) (s : Fin K) {t : Fin K}
    (ht : t ≠ g i) (hts : t ≠ s) (j : Fin n) : Function.update g i s j = t ↔ g j = t := by
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact ⟨fun h => absurd h.symm hts, fun h => absurd h.symm ht⟩
  · rw [Function.update_of_ne hj]

/-- **Section III** (`karrer2011:move-local`): when vertex `i` moves from group `r` to group
`s ≠ r`, only `κ_r`, `κ_s`, `m_rt` and `m_st` (any `t`, `m` symmetric) can change, and the
numbers `k_it` of edges from `i` to the other vertices of each group `t` do not depend on the
group of `i`. -/
theorem sectionIII_moveLocal (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) (s : Fin K) :
    (∀ t t', t ≠ g i → t ≠ s → t' ≠ g i → t' ≠ s →
        blockEdges A (Function.update g i s) t t' = blockEdges A g t t') ∧
      (∀ t, t ≠ g i → t ≠ s → groupDegree A (Function.update g i s) t = groupDegree A g t) ∧
      ∀ t, edgesToGroup A (Function.update g i s) i t = edgesToGroup A g i t := by
  refine ⟨fun t t' ht hts ht' hts' => ?_, fun t ht hts => ?_, fun t => ?_⟩
  · unfold blockEdges
    simp only [move_update_eq_iff g i s ht hts, move_update_eq_iff g i s ht' hts']
  · unfold groupDegree
    simp only [move_update_eq_iff g i s ht hts]
  · unfold edgesToGroup
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
    intro hj
    rw [Function.update_of_ne hj]

/-- `k_it = ∑_{j ≠ i} [g_j = t] A_ij`. -/
theorem move_edgesToGroup_eq (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) (t : Fin K) :
    edgesToGroup A g i t = ∑ j ∈ univ.erase i, if g j = t then A i j else 0 := by
  rw [edgesToGroup, ← filter_ne', ← sum_filter, filter_filter]

/-- `m_rs = m_sr` for a symmetric adjacency matrix. -/
theorem move_blockEdges_symm {A : Fin n → Fin n → ℕ} (hA : ∀ j l, A j l = A l j)
    (g : Fin n → Fin K) (t t' : Fin K) : blockEdges A g t t' = blockEdges A g t' t := by
  unfold blockEdges
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [hA]
  exact if_congr and_comm rfl rfl

/-- `m_tt'` split by the vertex `i`: the self-edges of `i` (in `m_tt` for `t = g_i`), the edges from
`i` to group `t'` (if `g_i = t`), from group `t` to `i` (if `g_i = t'`), and the edges between
the other vertices. -/
theorem move_blockEdges_eq {A : Fin n → Fin n → ℕ} (hA : ∀ j l, A j l = A l j)
    (g : Fin n → Fin K) (i : Fin n) (t t' : Fin K) :
    blockEdges A g t t' =
      (if g i = t ∧ g i = t' then A i i else 0) +
        (if g i = t then edgesToGroup A g i t' else 0) +
          (if g i = t' then edgesToGroup A g i t else 0) +
            ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, if g j = t ∧ g l = t' then A j l else 0 := by
  set F : Fin n → Fin n → ℕ := fun j l => if g j = t ∧ g l = t' then A j l else 0 with hF
  have hrow : (∑ l ∈ univ.erase i, F i l) =
      if g i = t then ∑ l ∈ univ.erase i, (if g l = t' then A i l else 0) else 0 := by
    by_cases h : g i = t <;> simp [hF, h]
  have hcol : (∑ j ∈ univ.erase i, F j i) =
      if g i = t' then ∑ j ∈ univ.erase i, (if g j = t then A i j else 0) else 0 := by
    by_cases h : g i = t' <;> simp [hF, h, hA _ i]
  calc blockEdges A g t t' = ∑ j, ∑ l, F j l := rfl
    _ = ∑ j, (F j i + ∑ l ∈ univ.erase i, F j l) :=
        sum_congr rfl fun j _ => (add_sum_erase _ _ (mem_univ i)).symm
    _ = ∑ j, F j i + ∑ j, ∑ l ∈ univ.erase i, F j l := sum_add_distrib
    _ = (F i i + ∑ j ∈ univ.erase i, F j i) +
          (∑ l ∈ univ.erase i, F i l + ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, F j l) := by
        rw [add_sum_erase univ (fun j => F j i) (mem_univ i),
          add_sum_erase univ (fun j => ∑ l ∈ univ.erase i, F j l) (mem_univ i)]
    _ = _ := by
        rw [hrow, hcol, move_edgesToGroup_eq, move_edgesToGroup_eq]
        simp only [hF]
        ring

/-- `κ_t` split by the vertex `i`: the degree of `i` (if `g_i = t`) and the degrees of the other
vertices of group `t`. -/
theorem move_groupDegree_eq (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) (t : Fin K) :
    groupDegree A g t =
      (if g i = t then degree A i else 0) +
        ∑ j ∈ univ.erase i, if g j = t then degree A j else 0 := by
  rw [groupDegree, sum_filter, add_sum_erase _ (fun j => if g j = t then degree A j else 0)
    (mem_univ i)]

/-- The vertices other than `i` keep their groups when `i` moves: the edges between them, by
groups, do not change. -/
theorem move_rest_blockEdges (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) (s : Fin K)
    (t t' : Fin K) :
    (∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i,
        if Function.update g i s j = t ∧ Function.update g i s l = t' then A j l else 0) =
      ∑ j ∈ univ.erase i, ∑ l ∈ univ.erase i, if g j = t ∧ g l = t' then A j l else 0 :=
  sum_congr rfl fun j hj => sum_congr rfl fun l hl => by
    rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hl)]

/-- The vertices other than `i` keep their groups when `i` moves: their degrees, by groups, do not
change. -/
theorem move_rest_groupDegree (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) (s : Fin K)
    (t : Fin K) :
    (∑ j ∈ univ.erase i, if Function.update g i s j = t then degree A j else 0) =
      ∑ j ∈ univ.erase i, if g j = t then degree A j else 0 :=
  sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- Both decompositions, before and after the move of `i` from `g i` to `s`, share the edges
between the other vertices and the numbers `k_it`. -/
theorem move_blockEdges_pair {A : Fin n → Fin n → ℕ} (hA : ∀ j l, A j l = A l j)
    (g : Fin n → Fin K) (i : Fin n) (s : Fin K) (t t' : Fin K) :
    ∃ R, blockEdges A (Function.update g i s) t t' =
        (if s = t ∧ s = t' then A i i else 0) + (if s = t then edgesToGroup A g i t' else 0) +
          (if s = t' then edgesToGroup A g i t else 0) + R ∧
      blockEdges A g t t' =
        (if g i = t ∧ g i = t' then A i i else 0) + (if g i = t then edgesToGroup A g i t' else 0) +
          (if g i = t' then edgesToGroup A g i t else 0) + R := by
  refine ⟨_, ?_, move_blockEdges_eq hA g i t t'⟩
  rw [move_blockEdges_eq hA, move_rest_blockEdges, (sectionIII_moveLocal A g i s).2.2,
    (sectionIII_moveLocal A g i s).2.2, Function.update_self]

/-- After the move of `i` from `r = g i` to `s`, `m'_rt = m_rt - k_it` for `t ≠ r, s`. -/
theorem move_blockEdges_old_other {A : Fin n → Fin n → ℕ} (hA : ∀ j l, A j l = A l j)
    (g : Fin n → Fin K) (i : Fin n) {s t : Fin K} (hs : s ≠ g i) (ht : t ≠ g i) (hts : t ≠ s) :
    (blockEdges A (Function.update g i s) (g i) t : ℝ) =
      blockEdges A g (g i) t - edgesToGroup A g i t := by
  obtain ⟨R, h1, h2⟩ := move_blockEdges_pair hA g i s (g i) t
  simp only [hs, ht.symm, hts.symm, and_false, ↓reduceIte] at h1 h2
  rw [h1, h2]
  push_cast
  ring

/-- After the move of `i` from `r = g i` to `s`, `m'_st = m_st + k_it` for `t ≠ r, s`. -/
theorem move_blockEdges_new_other {A : Fin n → Fin n → ℕ} (hA : ∀ j l, A j l = A l j)
    (g : Fin n → Fin K) (i : Fin n) {s t : Fin K} (hs : s ≠ g i) (ht : t ≠ g i) (hts : t ≠ s) :
    (blockEdges A (Function.update g i s) s t : ℝ) =
      blockEdges A g s t + edgesToGroup A g i t := by
  obtain ⟨R, h1, h2⟩ := move_blockEdges_pair hA g i s s t
  simp only [hs.symm, ht.symm, hts.symm, and_false, ↓reduceIte] at h1 h2
  rw [h1, h2]
  push_cast
  ring

/-- After the move of `i` from `r = g i` to `s`, `m'_rs = m_rs + k_ir - k_is`. -/
theorem move_blockEdges_old_new {A : Fin n → Fin n → ℕ} (hA : ∀ j l, A j l = A l j)
    (g : Fin n → Fin K) (i : Fin n) {s : Fin K} (hs : s ≠ g i) :
    (blockEdges A (Function.update g i s) (g i) s : ℝ) =
      blockEdges A g (g i) s + edgesToGroup A g i (g i) - edgesToGroup A g i s := by
  obtain ⟨R, h1, h2⟩ := move_blockEdges_pair hA g i s (g i) s
  simp only [hs, hs.symm, false_and, and_false, ↓reduceIte] at h1 h2
  rw [h1, h2]
  push_cast
  ring

/-- After the move of `i` from `r = g i` to `s`, `m'_rr = m_rr - 2 (k_ir + u_i)`. -/
theorem move_blockEdges_old_old {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (g : Fin n → Fin K) (i : Fin n) {s : Fin K} (hs : s ≠ g i) :
    (blockEdges A (Function.update g i s) (g i) (g i) : ℝ) =
      blockEdges A g (g i) (g i) - 2 * (edgesToGroup A g i (g i) + ((A i i / 2 : ℕ) : ℝ)) := by
  obtain ⟨R, h1, h2⟩ := move_blockEdges_pair hA.1 g i s (g i) (g i)
  simp only [hs, and_self, ↓reduceIte] at h1 h2
  have hu : (A i i : ℝ) = 2 * ((A i i / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.two_mul_div_two_of_even (hA.2 i)).symm
  rw [h1, h2]
  push_cast
  rw [hu]
  ring

/-- After the move of `i` from `r = g i` to `s`, `m'_ss = m_ss + 2 (k_is + u_i)`. -/
theorem move_blockEdges_new_new {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (g : Fin n → Fin K) (i : Fin n) {s : Fin K} (hs : s ≠ g i) :
    (blockEdges A (Function.update g i s) s s : ℝ) =
      blockEdges A g s s + 2 * (edgesToGroup A g i s + ((A i i / 2 : ℕ) : ℝ)) := by
  obtain ⟨R, h1, h2⟩ := move_blockEdges_pair hA.1 g i s s s
  simp only [hs.symm, and_self, ↓reduceIte] at h1 h2
  have hu : (A i i : ℝ) = 2 * ((A i i / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.two_mul_div_two_of_even (hA.2 i)).symm
  rw [h1, h2]
  push_cast
  rw [hu]
  ring

/-- After the move of `i` from `r = g i` to `s`, `κ'_r = κ_r - k_i`. -/
theorem move_groupDegree_old (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n)
    {s : Fin K} (hs : s ≠ g i) :
    (groupDegree A (Function.update g i s) (g i) : ℝ) = groupDegree A g (g i) - degree A i := by
  rw [move_groupDegree_eq A (Function.update g i s) i, move_groupDegree_eq A g i,
    move_rest_groupDegree, Function.update_self]
  simp only [hs, ↓reduceIte]
  push_cast
  ring

/-- After the move of `i` from `r = g i` to `s`, `κ'_s = κ_s + k_i`. -/
theorem move_groupDegree_new (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n)
    {s : Fin K} (hs : s ≠ g i) :
    (groupDegree A (Function.update g i s) s : ℝ) = groupDegree A g s + degree A i := by
  rw [move_groupDegree_eq A (Function.update g i s) i, move_groupDegree_eq A g i,
    move_rest_groupDegree, Function.update_self]
  simp only [hs.symm, ↓reduceIte]
  push_cast
  ring

/-- A sum over the groups split into the groups other than `r` and `s`, then `r` and `s`. -/
theorem move_sum_split {r s : Fin K} (hrs : r ≠ s) (F : Fin K → ℝ) :
    ∑ t, F t = (∑ t with t ≠ r ∧ t ≠ s, F t) + F r + F s := by
  rw [← sum_filter_add_sum_filter_not univ (fun t => t ≠ r ∧ t ≠ s) F, add_assoc]
  congr 1
  have : ({t | ¬(t ≠ r ∧ t ≠ s)} : Finset (Fin K)) = {r, s} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    tauto
  rw [this, sum_pair hrs]

/-- The change of `∑_{t,t'} φ(M_tt')` for symmetric matrices `M`, `M'` that agree outside the rows
and columns `r ≠ s`: the diagonal entries `(r, r)` and `(s, s)` count once, and the entries
`(r, s)`, `(r, t)` and `(s, t)` for `t ≠ r, s` twice, with their transposes. -/
theorem move_sum_sub_sum (φ : ℝ → ℝ) {M M' : Fin K → Fin K → ℝ} (hM : ∀ t t', M t t' = M t' t)
    (hM' : ∀ t t', M' t t' = M' t' t) {r s : Fin K} (hrs : r ≠ s)
    (hloc : ∀ t t', t ≠ r → t ≠ s → t' ≠ r → t' ≠ s → M' t t' = M t t') :
    ∑ t, ∑ t', φ (M' t t') - ∑ t, ∑ t', φ (M t t') =
      (∑ t with t ≠ r ∧ t ≠ s,
          2 * (φ (M' r t) - φ (M r t) + φ (M' s t) - φ (M s t))) +
        2 * (φ (M' r s) - φ (M r s)) +
        (φ (M' r r) - φ (M r r) + φ (M' s s) - φ (M s s)) := by
  set D : Fin K → Fin K → ℝ := fun t t' => φ (M' t t') - φ (M t t') with hD
  have hDsymm : ∀ t t', D t t' = D t' t := fun t t' => by simp only [hD, hM t t', hM' t t']
  have hDloc : ∀ t t', t ≠ r ∧ t ≠ s → t' ≠ r ∧ t' ≠ s → D t t' = 0 :=
    fun t t' ht ht' => by simp only [hD, hloc t t' ht.1 ht.2 ht'.1 ht'.2, sub_self]
  have hsum : ∑ t, ∑ t', φ (M' t t') - ∑ t, ∑ t', φ (M t t') = ∑ t, ∑ t', D t t' := by
    simp only [hD, sum_sub_distrib]
  rw [hsum]
  have h0 : ∑ t' with t' ≠ r ∧ t' ≠ s, ∑ t with t ≠ r ∧ t ≠ s, D t t' = 0 :=
    sum_eq_zero fun t' ht' => sum_eq_zero fun t ht =>
      hDloc t t' (mem_filter.mp ht).2 (mem_filter.mp ht').2
  have hmid : ∑ t, ∑ t' with t' ≠ r ∧ t' ≠ s, D t t' =
      (∑ t with t ≠ r ∧ t ≠ s, D r t) + ∑ t with t ≠ r ∧ t ≠ s, D s t := by
    calc ∑ t, ∑ t' with t' ≠ r ∧ t' ≠ s, D t t'
        = ∑ t' with t' ≠ r ∧ t' ≠ s, ∑ t, D t t' := sum_comm
      _ = ∑ t' with t' ≠ r ∧ t' ≠ s, ((∑ t with t ≠ r ∧ t ≠ s, D t t') + D r t' + D s t') :=
          sum_congr rfl fun t' _ => move_sum_split hrs (fun t => D t t')
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, h0, zero_add]
  have hrt : ∑ t with t ≠ r ∧ t ≠ s, D t r = ∑ t with t ≠ r ∧ t ≠ s, D r t :=
    sum_congr rfl fun t _ => hDsymm t r
  have hst : ∑ t with t ≠ r ∧ t ≠ s, D t s = ∑ t with t ≠ r ∧ t ≠ s, D s t :=
    sum_congr rfl fun t _ => hDsymm t s
  have h2 : ∑ t with t ≠ r ∧ t ≠ s, 2 * (φ (M' r t) - φ (M r t) + φ (M' s t) - φ (M s t)) =
      2 * (∑ t with t ≠ r ∧ t ≠ s, D r t) + 2 * ∑ t with t ≠ r ∧ t ≠ s, D s t := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by simp only [hD]; ring
  calc ∑ t, ∑ t', D t t'
      = ∑ t, ((∑ t' with t' ≠ r ∧ t' ≠ s, D t t') + D t r + D t s) :=
        sum_congr rfl fun t _ => move_sum_split hrs (D t)
    _ = (∑ t, ∑ t' with t' ≠ r ∧ t' ≠ s, D t t') + (∑ t, D t r) + ∑ t, D t s := by
        rw [sum_add_distrib, sum_add_distrib]
    _ = _ := by
        rw [hmid, move_sum_split hrs (fun t => D t r), move_sum_split hrs (fun t => D t s), hrt,
          hst, h2, hDsymm s r]
        simp only [hD]
        ring

/-- The objective of Eq. (23) as `∑_{t,t'} b(m_tt') - ∑_t a(κ_t)`: where `m_tt' > 0`,
`m_tt' log (m_tt' / (κ_t κ_t')) = m_tt' log m_tt' - m_tt' log κ_t - m_tt' log κ_t'` with
`κ_t ≥ m_tt'` and `κ_t' ≥ m_tt'` positive, and `∑_t' m_tt' = κ_t` (Eq. (12)), `∑_t m_tt' = κ_t'`
(Eq. (12) and the symmetry of `m`). -/
theorem move_objectiveDC_eq {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    objectiveDC A g =
      ∑ t, ∑ t', bFn (blockEdges A g t t') - ∑ t, aFn (groupDegree A g t) := by
  have hle : ∀ t t', blockEdges A g t t' ≤ groupDegree A g t := fun t t' => by
    rw [equation12]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ t')
  have hterm : ∀ t t', (blockEdges A g t t' : ℝ) *
      Real.log (blockEdges A g t t' / ((groupDegree A g t : ℝ) * groupDegree A g t')) =
      bFn (blockEdges A g t t') - blockEdges A g t t' * Real.log (groupDegree A g t) -
        blockEdges A g t t' * Real.log (groupDegree A g t') := fun t t' => by
    rcases Nat.eq_zero_or_pos (blockEdges A g t t') with hm | hm
    · simp [hm, bFn]
    have h1 : (groupDegree A g t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hle t t'; omega)
    have h2 : (groupDegree A g t' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := hle t' t
      rw [move_blockEdges_symm hA.1] at this
      omega)
    rw [Real.log_div (by positivity) (mul_ne_zero h1 h2), Real.log_mul h1 h2, bFn]
    ring
  have hrow : ∀ t, (groupDegree A g t : ℝ) = ∑ t', (blockEdges A g t t' : ℝ) := fun t => by
    rw [equation12]
    push_cast
    rfl
  have hcol : ∀ t', (groupDegree A g t' : ℝ) = ∑ t, (blockEdges A g t t' : ℝ) := fun t' => by
    rw [hrow]
    exact sum_congr rfl fun t _ => by rw [move_blockEdges_symm hA.1]
  simp only [objectiveDC, hterm, sum_sub_distrib]
  have e1 : ∑ t, ∑ t', (blockEdges A g t t' : ℝ) * Real.log (groupDegree A g t) =
      ∑ t, (groupDegree A g t : ℝ) * Real.log (groupDegree A g t) :=
    sum_congr rfl fun t _ => by rw [← sum_mul, ← hrow]
  have e2 : ∑ t, ∑ t', (blockEdges A g t t' : ℝ) * Real.log (groupDegree A g t') =
      ∑ t', (groupDegree A g t' : ℝ) * Real.log (groupDegree A g t') := by
    rw [sum_comm]
    exact sum_congr rfl fun t' _ => by rw [← sum_mul, ← hcol]
  rw [e1, e2]
  simp only [aFn, mul_assoc, ← mul_sum]
  ring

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
  dsimp only
  have hrs : g i ≠ s := hs.symm
  have hloc := sectionIII_moveLocal A g i s
  have key : ∀ x, aFn x = 2 * bFn x := fun x => by unfold aFn bFn; ring
  have hb := move_sum_sub_sum bFn (M := fun t t' => (blockEdges A g t t' : ℝ))
    (M' := fun t t' => (blockEdges A (Function.update g i s) t t' : ℝ))
    (fun t t' => by simp only [move_blockEdges_symm hA.1 g t t'])
    (fun t t' => by simp only [move_blockEdges_symm hA.1 (Function.update g i s) t t'])
    hrs (fun t t' h1 h2 h3 h4 => by simp only [hloc.1 t t' h1 h2 h3 h4])
  have ha : ∑ t, aFn (groupDegree A (Function.update g i s) t) - ∑ t, aFn (groupDegree A g t) =
      (aFn (groupDegree A (Function.update g i s) (g i)) - aFn (groupDegree A g (g i))) +
        (aFn (groupDegree A (Function.update g i s) s) - aFn (groupDegree A g s)) := by
    rw [← sum_sub_distrib]
    exact Fintype.sum_eq_add (g i) s hrs fun t ht => by rw [hloc.2.1 t ht.1 ht.2, sub_self]
  have hsum : ∑ t with t ≠ g i ∧ t ≠ s,
      2 * (bFn (blockEdges A (Function.update g i s) (g i) t) - bFn (blockEdges A g (g i) t) +
        bFn (blockEdges A (Function.update g i s) s t) - bFn (blockEdges A g s t)) =
      ∑ t with t ≠ g i ∧ t ≠ s,
        (aFn (blockEdges A g (g i) t - edgesToGroup A g i t) - aFn (blockEdges A g (g i) t) +
          aFn (blockEdges A g s t + edgesToGroup A g i t) - aFn (blockEdges A g s t)) :=
    sum_congr rfl fun t ht => by
      obtain ⟨h1, h2⟩ := (mem_filter.mp ht).2
      rw [move_blockEdges_old_other hA.1 g i hs h1 h2, move_blockEdges_new_other hA.1 g i hs h1 h2]
      simp only [key]
      ring
  rw [move_objectiveDC_eq hA, move_objectiveDC_eq hA,
    show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) from fun _ _ _ _ => by ring, hb, ha,
    hsum, move_blockEdges_old_old hA g i hs, move_blockEdges_new_new hA g i hs,
    move_blockEdges_old_new hA.1 g i hs, move_groupDegree_old A g i hs,
    move_groupDegree_new A g i hs]
  simp only [key]
  ring

end Karrer2011
