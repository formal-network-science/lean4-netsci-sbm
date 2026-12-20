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
| `Probability/PoissonPi.lean` | products of measures reindexed by pairs or by the fibers of a map, products convolved coordinatewise, independent Poisson coordinates summed over fibers | `Mathlib/MeasureTheory/Constructions/Pi.lean`, `Mathlib/Probability/Distributions/Poisson/` |
| `Probability/Gamma.lean` | the support of the gamma law, and a moment against an exponential | `Mathlib/Probability/Distributions/Gamma.lean` |
| `Analysis/SpecialFunctions/LogTangent.lean` | the logarithm below its tangent lines | `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` |
