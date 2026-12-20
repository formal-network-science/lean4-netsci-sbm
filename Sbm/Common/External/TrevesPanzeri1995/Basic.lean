module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Treves and Panzeri (1995): the upward bias of the plug-in mutual information

A. Treves and S. Panzeri, *The upward bias in measures of information derived from limited data
samples*, Neural Computation 7, 399-407 (1995).

The mutual information of the empirical distribution of `N` independent samples of a pair
`(x, y)` overestimates the mutual information of the distribution, by
`(X - 1)(Y - 1) / (2N) + O(1/N²)` nats, `X` and `Y` being the numbers of values of `x` and `y`.
The statement here is in nats, for a distribution that charges every pair of values, with the
samples drawn independently from it (the counts of the cells are then multinomial). -/

@[expose] public section

namespace External.TrevesPanzeri1995

open Finset Real Filter Asymptotics

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The mutual information `∑_xy p_xy ln (p_xy / (p_x p_y))` of a joint distribution, in nats. -/
noncomputable def mutualInformation (p : X × Y → ℝ) : ℝ :=
  ∑ z, p z * log (p z / ((∑ y, p (z.1, y)) * ∑ x, p (x, z.2)))

/-- The empirical distribution of a sample `ω` of `N` pairs. -/
noncomputable def empirical {N : ℕ} (ω : Fin N → X × Y) (z : X × Y) : ℝ :=
  (#{t | ω t = z} : ℝ) / N

/-- The mean of the plug-in mutual information over `N` independent samples from `p`. -/
noncomputable def expectedPluginMI (p : X × Y → ℝ) (N : ℕ) : ℝ :=
  ∑ ω : Fin N → X × Y, (∏ t, p (ω t)) * mutualInformation (empirical ω)

/-- The bias of the plug-in mutual information (`claim:mi_bias`, as Peixoto 2012 cites it): for a
distribution `p` with every pair of values
of positive probability, `E[Î_N] - I(p) = (X - 1)(Y - 1) / (2N) + O(1/N²)`. -/
theorem bias (p : X × Y → ℝ) (hp : ∀ z, 0 < p z) (hsum : ∑ z, p z = 1) :
    (fun N : ℕ => expectedPluginMI p N - mutualInformation p -
        ((Fintype.card X : ℝ) - 1) * ((Fintype.card Y : ℝ) - 1) / (2 * N)) =O[atTop]
      (fun N : ℕ => 1 / (N : ℝ) ^ 2) := by
  sorry

end External.TrevesPanzeri1995
