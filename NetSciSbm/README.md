# NetSciSbm

The modules of the library of the stochastic block model. A graph is a `NetworkScience.Multigraph`,
with adjacency counts `A` in which a self-loop counts twice, and a partition is a map `b` from the
vertices to the blocks.

| Module | Holds | Sources |
| --- | --- | --- |
| [`Blocks/Move.lean`](Blocks/Move.lean) | The block counts when one vertex moves to another block (`Multigraph.Directed.blockEdges_update_add`), the number of edges inside the blocks (`Multigraph.Directed.sum_blockEdges_self_update_add`), and the sizes and degrees of the blocks | Karrer and Newman (2011), Section III; Peixoto (2012), Sec. VI |
| [`Count/Basic.lean`](Count/Basic.lean) | The unordered pairs of vertices sorted by the blocks of their ends, and the block counts of a multigraph in terms of them (`Multigraph.blockEdges_eq_iff`) | |
| [`Count/SimpleGraphs.lean`](Count/SimpleGraphs.lean) | The number of simple graphs with given block counts (`Multigraph.card_simpleGraph_blockEdges_eq`) | Peixoto (2012), Eqs. (1)-(2) |
| [`Count/Multigraphs.lean`](Count/Multigraphs.lean) | The number of multigraphs with given block counts (`Multigraph.card_blockEdges_eq`) | Peixoto (2012), Eqs. (22)-(23) |
| [`Count/Directed.lean`](Count/Directed.lean) | The numbers of directed graphs with given block counts: digraphs with and without self-loops, and directed multigraphs | Peixoto (2012), Eqs. (8) and (27) |
| [`Count/Configurations.lean`](Count/Configurations.lean) | The number of pairings of the half-edges with given block counts (`Multigraph.card_isPairing_blockEdges_eq`) | Peixoto (2012), Eqs. (37)-(39) |
| [`Likelihood/Poisson.lean`](Likelihood/Poisson.lean) | The Poisson degree-corrected model: `poissonLikelihood`, and its factorization into the degrees, the block counts and a factor of the multigraph alone (`poissonLikelihood_eq`), or over the pairs of vertices (`poissonLikelihood_eq_exp_mul`) | Karrer and Newman (2011), Eqs. (14)-(16); Peixoto (2017), Eq. (46); Zhang and Peixoto (2020), Eq. (1) |
| [`Likelihood/Microcanonical.lean`](Likelihood/Microcanonical.lean) | The microcanonical model with given degrees and block counts: `microLikelihood`, the fraction of the pairings of half-edges that make the multigraph (`microLikelihood_eq_card_div_card`), a probability distribution (`hasSum_microLikelihood`) | Peixoto (2017), Eqs. (1)-(3); Zhang and Peixoto (2020), Eq. (29) |
| [`Prior/Partition.lean`](Prior/Partition.lean) | The prior of the partition through the number of blocks and their sizes: `partitionPrior`, a probability distribution (`sum_sum_partitionPrior`) | Peixoto (2017), Eq. (23); Zhang and Peixoto (2020), Eq. (22) |
| [`Prior/Simplex.lean`](Prior/Simplex.lean) | The propensities `θ`, uniform on the simplex `∑_{i ∈ r} θ_i = c_r` of each block: `simplexPrior`, a probability law (`IsFree.isProbabilityMeasure_simplexPrior`), and its moments (`IsFree.integral_prod_pow_simplexPrior`) | Peixoto (2017), Eqs. (50) and (54); Zhang and Peixoto (2020), Eq. (24) |
| [`ForMathlib/Combinatorics/MethodOfTypes.lean`](ForMathlib/Combinatorics/MethodOfTypes.lean) | A multinomial coefficient between `exp (n H) / ((k, n))` and `exp (n H)`, with `H` the entropy of its type (`Real.log_multinomial_bounds`) | |
| [`ForMathlib/Combinatorics/BinaryEntropy.lean`](ForMathlib/Combinatorics/BinaryEntropy.lean) | The method of types for two classes: `M H(m/M) - ln (M + 1) ≤ ln C(M, m) ≤ M H(m/M)` (`Real.log_choose_le_mul_binEntropy`, `Real.mul_binEntropy_sub_log_le_log_choose`) | |
| [`ForMathlib/Combinatorics/Multichoose.lean`](ForMathlib/Combinatorics/Multichoose.lean) | Bounds of the number of multisets `((k, m))` and of its logarithm (`Real.log_multichoose_bounds`) | |
| [`ForMathlib/Analysis/LogFactorial.lean`](ForMathlib/Analysis/LogFactorial.lean) | Stirling's bounds of `log n!` for every `n`, zero included (`Stirling.log_factorial_sub_nonneg_le`) | |
| [`ForMathlib/Probability/MetropolisHastings.lean`](ForMathlib/Probability/MetropolisHastings.lean) | The Metropolis–Hastings kernel of a proposal whose rows add up to at most `1` (`ProbabilityTheory.MetropolisHastings.kernel`): row-stochastic, in detailed balance with its target, which is stationary (`ProbabilityTheory.MetropolisHastings.vecMul_kernel`) | Metropolis et al. (1953); Hastings (1970), Section 2.2 |
| [`ForMathlib/Topology/HasSumPi.lean`](ForMathlib/Topology/HasSumPi.lean) | The sum over a finite product of types of a product of nonnegative functions (`hasSum_pi_prod_of_nonneg`) | |
| [`ForMathlib/MeasureTheory/ExpDensity.lean`](ForMathlib/MeasureTheory/ExpDensity.lean) | Integrals of `x ^ n e^{-a x}` against the exponential density | |
| [`ForMathlib/MeasureTheory/DirichletFintype.lean`](ForMathlib/MeasureTheory/DirichletFintype.lean) | The Dirichlet integral over any finite index type | |
| [`ForMathlib/Combinatorics/Compositions.lean`](ForMathlib/Combinatorics/Compositions.lean), [`ForMathlib/Algebra/OrderedPairs.lean`](ForMathlib/Algebra/OrderedPairs.lean) | Compositions, and products over the unordered pairs and sums over the pairs in a fibre of a map | |
