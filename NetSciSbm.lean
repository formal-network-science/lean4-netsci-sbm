module

public import NetSciSbm.Blocks.Move
public import NetSciSbm.Count.Basic
public import NetSciSbm.Count.Configurations
public import NetSciSbm.Count.Directed
public import NetSciSbm.Count.Multigraphs
public import NetSciSbm.Count.SimpleGraphs
public import NetSciSbm.ForMathlib.Algebra.OrderedPairs
public import NetSciSbm.ForMathlib.Analysis.LogFactorial
public import NetSciSbm.ForMathlib.Combinatorics.BinaryEntropy
public import NetSciSbm.ForMathlib.Combinatorics.Compositions
public import NetSciSbm.ForMathlib.Combinatorics.MethodOfTypes
public import NetSciSbm.ForMathlib.Combinatorics.Multichoose
public import NetSciSbm.ForMathlib.MeasureTheory.DirichletFintype
public import NetSciSbm.ForMathlib.MeasureTheory.ExpDensity
public import NetSciSbm.ForMathlib.Probability.MetropolisHastings
public import NetSciSbm.ForMathlib.Topology.HasSumPi
public import NetSciSbm.Likelihood.Microcanonical
public import NetSciSbm.Likelihood.Poisson
public import NetSciSbm.Prior.Partition
public import NetSciSbm.Prior.Simplex

/-! # What the papers on the stochastic block model share

The definitions and results that two or more papers on the stochastic block model use, and that
neither the root library `NetworkScience` nor the hub library `NetSciCommunityDetection` holds: a
result that only one paper uses stays in that paper's repository, and one that papers of other
families or hubs use goes to the lowest node above them.

* `NetSciSbm.Blocks`: the block counts, the sizes and the degrees of the blocks when one vertex
  moves to another block.
* `NetSciSbm.Count`: how many graphs and pairings of half-edges have given block counts: simple
  graphs, multigraphs, directed graphs, and the configurations with given degrees.
* `NetSciSbm.Likelihood`: the likelihoods of the degree-corrected model, on the multigraphs of
  `NetworkScience`: the Poisson one of Karrer and Newman (2011), in terms of the degrees and the
  block counts, and the microcanonical one of Peixoto (2017), a probability distribution.
* `NetSciSbm.Prior`: the priors of the nonparametric inference: the partition of the vertices, and
  the propensities `θ`, uniform on a simplex for each block, with their moments.
* `NetSciSbm.ForMathlib`: the general mathematics that only the papers of this family use: bounds of
  `log n!`, of multisets and of multinomial and binomial coefficients (the method of types), sums
  over product types, compositions, integrals over simplices and against the exponential density,
  and the Metropolis–Hastings kernel.

Every module of this library is under `NetSciSbm/`, and this module imports each of them. They
import only Mathlib, `NetworkScience`, `NetSciCommunityDetection` and this library. Its declarations
are in Mathlib's namespaces for general mathematics (`NetSciSbm/ForMathlib/`), in `External.<Src>`
for the results of a cited source (`NetSciSbm/External/<Src>/`), and otherwise in the namespace
`NetSciSbm` or in the root's namespace `NetworkScience`. -/
