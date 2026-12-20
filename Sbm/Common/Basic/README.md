# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Sbm/Common/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib. Every paper of this
repository may use them.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).

## Contents

| Module | Contents | Home in Mathlib |
| --- | --- | --- |
| `Probability/Poisson.lean` | the mean of the Poisson law, the probability of a positive value, sums of independent Poisson coordinates | `Mathlib/Probability/Distributions/Poisson/` |
| `Probability/PoissonSplitting.lean` | the multinomial law of independent draws, the number of words with given letter counts, Poisson splitting | `Mathlib/Probability/Distributions/` |
| `Probability/PoissonPi.lean` | products of measures reindexed by pairs or by the fibers of a map, products convolved coordinatewise, independent Poisson coordinates summed over fibers | `Mathlib/MeasureTheory/Constructions/Pi.lean`, `Mathlib/Probability/Distributions/Poisson/` |
| `Probability/Gamma.lean` | the support of the gamma law, and a moment against an exponential | `Mathlib/Probability/Distributions/Gamma.lean` |
| `MeasureTheory/Integral/Dirichlet.lean` | the Dirichlet integral over the simplex, the Dirichlet law and its moments | `Mathlib/Probability/Distributions/` |
| `Algebra/BigOperators/FinPairs.lean` | sums and products over the pairs of indices of `Fin n`: `i < j`, `j < i` and the diagonal, `i ≤ j`, and grouped by the values of a map | `Mathlib/Algebra/BigOperators/Fin.lean` |
| `Analysis/SpecialFunctions/LogTangent.lean` | the logarithm below its tangent lines | `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` |
