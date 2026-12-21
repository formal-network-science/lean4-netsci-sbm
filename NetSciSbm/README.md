# NetSciSbm

The modules of the library of the stochastic block model. A graph is a `NetworkScience.Multigraph`,
with adjacency counts `A` in which a self-loop counts twice, and a partition is a map `b` from the
vertices to the blocks.

| Module | Holds | Sources |
| --- | --- | --- |
| [`Likelihood/Poisson.lean`](Likelihood/Poisson.lean) | The Poisson degree-corrected model: `poissonLikelihood`, and its factorization into the degrees, the block counts and a factor of the multigraph alone (`poissonLikelihood_eq`), or over the pairs of vertices (`poissonLikelihood_eq_exp_mul`) | Karrer and Newman (2011), Eqs. (14)-(16); Peixoto (2017), Eq. (46); Zhang and Peixoto (2020), Eq. (1) |
| [`Likelihood/Microcanonical.lean`](Likelihood/Microcanonical.lean) | The microcanonical model with given degrees and block counts: `microLikelihood`, the fraction of the pairings of half-edges that make the multigraph (`microLikelihood_eq_card_div_card`), a probability distribution (`hasSum_microLikelihood`) | Peixoto (2017), Eqs. (1)-(3); Zhang and Peixoto (2020), Eq. (29) |
| [`Prior/Partition.lean`](Prior/Partition.lean) | The prior of the partition through the number of blocks and their sizes: `partitionPrior`, a probability distribution (`sum_sum_partitionPrior`) | Peixoto (2017), Eq. (23); Zhang and Peixoto (2020), Eq. (22) |
| [`Prior/Simplex.lean`](Prior/Simplex.lean) | The propensities `θ`, uniform on the simplex `∑_{i ∈ r} θ_i = c_r` of each block: `simplexPrior`, a probability law (`IsFree.isProbabilityMeasure_simplexPrior`), and its moments (`IsFree.integral_prod_pow_simplexPrior`) | Peixoto (2017), Eqs. (50) and (54); Zhang and Peixoto (2020), Eq. (24) |
| [`ForMathlib`](ForMathlib) | General mathematics that only these modules use: products over the pairs `i < j`, compositions, and the Dirichlet integral over any finite index type | |
