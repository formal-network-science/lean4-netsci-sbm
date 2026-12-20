# Audit of the paper and the formalization

Paper: B. Karrer, M. E. J. Newman, *Stochastic blockmodels and community structure in networks*,
Phys. Rev. E 83, 016107 (2011), arXiv:1008.3926v1 (the only arXiv version). The audit was made
against the arXiv LaTeX source of that version. Equation numbers are those of its numbered
displays; the paper has no numbered theorems, and its claims in running text are named by the
labels of [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: its displayed equations (1)–(30), the
  claims of its running text and of its footnote 1, the generation procedure of its benchmarks and
  the explicit marginal likelihood with conjugate priors of its conclusion. Section 9 lists what is
  not formalized: the empirical results, the running times, and statements without precise
  content.
- The paper uses no cited result in a proof (Section 2). Its probabilistic and analytic facts are
  proved in Mathlib or in [`Sbm/Common/Basic/`](../../Sbm/Common/Basic) of this repository.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Karrer2011/Challenge.lean`](../../palomar/Karrer2011/Challenge.lean), restates the main results in Mathlib's
  vocabulary; Comparator accepts the Solution.
- Eqs. (4) and (17) are stated as identities for twice the log-likelihood (E1), and Eq. (25) with a
  misprint corrected (E4). Every other statement is formalized as printed.
- Every proof follows the paper's argument (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E4: Eq. (25), the change of the objective when a vertex moves, has a wrong sign in its first terms |
| Gaps | E3: the maximization "allowing for the constraint" of Eq. (18) is not shown, and θ̂ is defined only when every group has a positive total degree |
| Imprecise claims | E1: Eqs. (4) and (17), "log P", hold for 2 log P up to a constant, without consequence. E2: "Poisson degree distributions" in the multigraph Erdős–Rényi model |
| Missing hypotheses | none |
| Redundant hypotheses | none in the paper (Section 5 lists the hypotheses of Lean statements that the proofs do not use) |
| Use of cited results | none used in a proof |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

None: the paper's derivations use no result of another work.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The Poisson probabilities and their sum | Eqs. (1), (14) | Mathlib's `ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.poissonMeasure_real_singleton` |
| The mean of the Poisson distribution | Section II, the means of `A_ij`; Eqs. (19), (20) | [`ProbabilityTheory.integral_natCast_poissonMeasure`](../../Sbm/Common/Basic/Probability/Poisson.lean#L40) ([`Sbm/Common/Basic/Probability/Poisson.lean`](../../Sbm/Common/Basic/Probability/Poisson.lean)) |
| Sums of independent Poisson variables are Poisson | the degree in the multigraph Erdős–Rényi model; the superposition of the mixture | [`ProbabilityTheory.map_sum_pi_poissonMeasure`](../../Sbm/Common/Basic/Probability/Poisson.lean#L64), [`ProbabilityTheory.pi_poissonMeasure_conv_pi_poissonMeasure`](../../Sbm/Common/Basic/Probability/PoissonPi.lean#L102), from Mathlib's `ProbabilityTheory.poissonMeasure_conv_poissonMeasure` |
| Poisson splitting: a Poisson number of independent draws has independent Poisson counts | the generation procedure (Section IV) | [`ProbabilityTheory.poissonMeasure_bind_multinomialMeasure`](../../Sbm/Common/Basic/Probability/PoissonSplitting.lean#L106) ([`Sbm/Common/Basic/Probability/PoissonSplitting.lean`](../../Sbm/Common/Basic/Probability/PoissonSplitting.lean)), from the count of words with given letter counts, a coefficient of the multinomial theorem |
| The logarithm below its tangent lines | Eqs. (5), (18) | [`Real.log_le_log_add_sub_div`](../../Sbm/Common/Basic/Analysis/SpecialFunctions/LogTangent.lean#L15) ([`Sbm/Common/Basic/Analysis/SpecialFunctions/LogTangent.lean`](../../Sbm/Common/Basic/Analysis/SpecialFunctions/LogTangent.lean)), from Mathlib's `Real.log_le_sub_one_of_pos` |
| The moments of the Dirichlet law | the marginal likelihood (Section V) | [`MeasureTheory.integral_prod_pow_dirichletMeasure`](../../Sbm/Common/Basic/MeasureTheory/Integral/Dirichlet.lean#L425) ([`Sbm/Common/Basic/MeasureTheory/Integral/Dirichlet.lean`](../../Sbm/Common/Basic/MeasureTheory/Integral/Dirichlet.lean)) |
| The gamma integral | the marginal likelihood (Section V) | Mathlib's `Real.integral_rpow_mul_exp_neg_mul_Ioi`, as [`ProbabilityTheory.integral_rpow_mul_exp_neg_mul_gammaMeasure`](../../Sbm/Common/Basic/Probability/Gamma.lean#L18) ([`Sbm/Common/Basic/Probability/Gamma.lean`](../../Sbm/Common/Basic/Probability/Gamma.lean)) |
| Fubini's theorem for products of functions of independent coordinates | the marginal likelihood | Mathlib's `MeasureTheory.integral_fintype_prod_eq_prod` |

### Does the paper use each cited result correctly?

No cited result enters a derivation. The citations give context: the history of blockmodels
(Holland et al., Faust–Wasserman, Anderson et al., Snijders–Nowicki, Goldenberg et al.), the planted
partition (Condon–Karp), community detection (Danon et al., Fortunato), fits of blockmodels and
their consistency (Hastings, Hofman–Wiggins, Bickel–Chen, Clauset et al.), overlapping and mixed
membership (Latouche et al., Airoldi et al., Park et al.), degree heterogeneity (Wang–Wong, Dasgupta
et al., Reichardt–White, Mørup–Hansen, Coja-Oghlan–Lanka, Patterson–Bader), information theory
(Cover–Thomas, Dhillon et al.), assortative mixing (Newman), the heuristic (Kernighan–Lin), the
normalized mutual information (Danon et al., Meilă), the data (Zachary, Adamic–Glance), the
expected-degree model (Chung–Lu) and benchmarks (Lancichinetti et al., Danon et al.,
Rosvall–Bergstrom). The planted partition and the expected-degree model are defined in the text and
formalized from it.

## 3. Errors and gaps in the paper

### E1. Eqs. (4) and (17): `log P` holds for `2 log P`

TeX lines 241–248: "Neglecting constants and terms independent of the parameters and group
assignments …, the logarithm is given by `log P(G|ω,g) = ∑_rs (m_rs log ω_rs - n_r n_s ω_rs)`".
The logarithm of Eq. (2) is `∑_rs (½ m_rs log ω_rs - ½ n_r n_s ω_rs) - log ∏_{i<j} A_ij! ∏_i
2^{A_ii/2} (A_ii/2)!`: the right-hand side of Eq. (4) is twice the log-likelihood plus a term of the
multigraph alone. The factor `½` is a factor, not one of the neglected constants. Eq. (17) (TeX
425–430) and the values stated after Eq. (5) (TeX 258–260) and in Eq. (21) (TeX 471–476) are of the
same form. The paper uses this doubled quantity throughout and never mixes it with `log P`, so
nothing changes: the maximizers and the objectives of Eqs. (6) and (23) are the same. [`equation4`](../../Sbm/Karrer2011/StandardSBM.lean#L240)
and [`equation17`](../../Sbm/Karrer2011/DegreeCorrected.lean#L341) state the identities for `2 * Real.log P`.

### E2. The degree distribution of the multigraph Erdős–Rényi model

TeX lines 329–334: the null model with constant `P_ij` is "a multigraph version of the
Erdős–Rényi random graph" which "produces networks with Poisson degree distributions". With the
paper's conventions a self-edge counts twice in the degree, and the degree of a vertex is a Poisson
variable of mean `(n - 1)c` plus twice an independent Poisson variable of mean `c / 2`: its mean is
`nc`, its variance `(n + 1)c`. The number of edges from a vertex to the other vertices is Poisson,
which [`sectionII_erPoisson`](../../Sbm/Karrer2011/StandardSBM.lean#L632) states. The claim holds for large `n`, which is how the paper uses it.

### E3. Eq. (18): the constrained maximum

TeX lines 431–438: "Allowing for the constraint (15), the maximum-likelihood values of the
parameters `θ_i` and `ω_rs` are then given by `θ̂_i = k_i/κ_{g_i}`, `ω̂_rs = m_rs`". The paper
does not show the constrained maximization. It holds by the Lagrange condition with the concavity of
the logarithm. For every vertex `i` of group `r`,
`k_i log θ_i ≤ k_i log θ̂_i + κ_r (θ_i - θ̂_i)`: for `k_i > 0` this is the tangent line of the
logarithm at `θ̂_i`, where `k_i / θ̂_i = κ_r`; for `k_i = 0` it reads `0 ≤ κ_r θ_i`. Summed over the
vertices of the group, the last terms cancel, since `θ` and `θ̂` both satisfy (15). Likewise
`m log ω - ω ≤ m log m - m`. `θ̂` is defined only when every group has a positive total degree
`κ_r`, and the constraint (15) holds for no `θ` when a group is empty. [`equation18`](../../Sbm/Karrer2011/DegreeCorrected.lean#L362) proves the
maximum for every assignment, and that `θ̂` satisfies (15) when every `κ_r > 0`.

### E4. Eq. (25): the sign of `k_it` in the first terms

TeX lines 566–573: `\Delta\mathcal{L} = \sum_{t \neq r,s} \bigl[a(m_{rt} + k_{it}) - a(m_{rt}) +
a(m_{st} + k_{it}) - a(m_{st})\bigr] + …`. When vertex `i` leaves group `r`, its `k_it` edges to
group `t` leave `m_rt`: the new value is `m_rt - k_it`, and the first term is
`a(m_rt - k_it) - a(m_rt)`. The other terms of Eq. (25) are right.

Counterexample to the printed formula: two vertices joined by one edge, three groups, `g = (0, 2)`,
and vertex 0 moved from group 0 to group 1. Before and after the move the two vertices are alone in
their groups, so `L` is `0` both times and the change is `0`. The printed formula gives
`a(2) - a(1) + a(1) - a(0) = 4 log 2` for `t = 2`, and `0` for its other terms. With
`a(m_rt - k_it)` the first term is `a(0) - a(1) + a(1) - a(0) = 0`. Since `a` is strictly convex,
the printed formula exceeds the change of `L` whenever the moved vertex has edges to a group other
than `r` and `s`.

The error is a misprint: one reading is intended. [`equation25`](../../Sbm/Karrer2011/VertexMove.lean#L313) states the corrected formula and
proves it from the objective of Eq. (23). An algorithm that implements the printed formula
computes wrong changes of the objective.

## 4. Missing hypotheses

None. The paper's formulas presuppose the domains where they are defined (logarithms of positive
numbers, divisions by nonzero numbers); Section 6 lists how the formalization reads them.

## 5. Redundant hypotheses

The paper's statements have no hypothesis that its derivations leave unused. The Lean statements
below are more general than their natural reading: the identities of Eqs. (10), (11) and (13) are
algebraic and need no symmetry of `A`, and with Lean's division by zero, which is zero, both sides of
Eqs. (11) and (13) are `0` when `m = 0`.

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Eq. (10) ([`equation10`](../../Sbm/Karrer2011/StandardSBM.lean#L580)) | the symmetry of `A` | dropped |
| Eq. (11) ([`equation11`](../../Sbm/Karrer2011/StandardSBM.lean#L674)) | the symmetry of `A`, `m > 0` | dropped |
| Eq. (13) ([`equation13`](../../Sbm/Karrer2011/StandardSBM.lean#L704)) | the symmetry of `A`, `m > 0` | dropped |
| The most likely assignment ([`sectionIII_mostLikely`](../../Sbm/Karrer2011/DegreeCorrected.lean#L656)) | every group of the maximizing assignment has a positive total degree | dropped in the library; in the Challenge it gives the conclusion that `θ̂` satisfies (15) |

## 6. How the formalization reads the paper

- **Networks.** The vertices are `Fin n`, the groups `Fin K`, numbered from `0`: the paper's
  `κ_1, κ_2, κ_3` in Eqs. (29), (30) are `κ 0, κ 1, κ 2`, and Eq. (28) is stated for any number of
  groups ([`omegaDiag`](../../Sbm/Karrer2011/Results.lean#L360)). A multigraph is its adjacency matrix `A : Fin n → Fin n → ℕ`, symmetric with
  even diagonal ([`IsAdj`](../../palomar/Karrer2011/Challenge.lean#L68)), `A i i` twice the number of self-edges. The numbers of edges of the pairs
  `i ≤ j` and these matrices correspond one to one ([`conclusions_integerMatrices`](../../Sbm/Karrer2011/Model.lean#L149)), which is the
  paper's "ensemble of matrices with integer entries".
- **The models.** [`sbmNDC`](../../palomar/Karrer2011/Challenge.lean#L170) and [`sbmDC`](../../palomar/Karrer2011/Challenge.lean#L177) are laws of adjacency matrices: the product of Mathlib's
  Poisson laws over the pairs `i ≤ j`, pushed to the matrix. Their probabilities are Eqs. (1) and
  (14) ([`equation1`](../../Sbm/Karrer2011/Model.lean#L174), [`equation14`](../../Sbm/Karrer2011/Model.lean#L192)); the likelihoods [`likelihoodNDC`](../../palomar/Karrer2011/Challenge.lean#L102) and [`likelihoodDC`](../../palomar/Karrer2011/Challenge.lean#L112) are the
  products of Eqs. (1) and (14) themselves. They read `ω` at `(g_i, g_j)` for `i < j`, the paper's
  model for a symmetric `ω`, which every theorem that needs it assumes. Expectations are integrals
  against these laws.
- **Conventions of arithmetic.** `Real.log 0 = 0`, so `x log x = 0` at `0`, as the paper states for
  `a` and `b` in Eq. (25); division by zero is zero, so `ω̂_rs = m_rs/(n_r n_s)` and
  `θ̂_i = k_i/κ_{g_i}` are `0` on an empty group or a group of total degree `0`; `ω_rs^{m_rs/2}` is a
  real power, with `0^0 = 1`.
- **Domains.** Eqs. (4) and (17) are stated for nonnegative parameters positive wherever `m_rs > 0`
  (and `k_i > 0`), a domain that contains the paper's positive parameters, where the logarithms are
  defined, and the maximum-likelihood parameters. Eqs. (7), (8), (10) and (24) assume `m > 0`, where
  `2m` divides.
- **The maxima.** Eq. (5) is the inequality `likelihoodNDC A ω g ≤ likelihoodNDC A ω̂ g` for every
  symmetric nonnegative `ω`, with `ω̂` symmetric and nonnegative; Eq. (18) the inequality for every
  nonnegative `θ` satisfying (15) and every symmetric nonnegative `ω`. "The maximum of this quantity
  with respect to the group assignments now tells us the most likely set of assignments" (TeX
  267–268, and after Eq. (23)) is read as: an assignment of largest objective, with its
  maximum-likelihood parameters, maximizes the likelihood over all assignments and parameters
  ([`sectionII_mostLikely`](../../Sbm/Karrer2011/StandardSBM.lean#L345), [`sectionIII_mostLikely`](../../Sbm/Karrer2011/DegreeCorrected.lean#L656)). Eqs. (6) and (23) state the maximized
  log-likelihood as `L(G | g) / 2` plus a term of the multigraph alone. Eqs. (21) and (23) hold for
  every assignment; where a group has total degree `0`, outside the paper's domain, they follow from
  the same regrouping of the likelihood.
- **The distributions of Section II.** `p_K(r, s) = m_rs / 2m` is the law of the groups at the two
  ends of an edge chosen at random, with a random end ([`sectionII_edgeEndDist`](../../Sbm/Karrer2011/StandardSBM.lean#L447)). "The expected value
  of the same probability in a network … with the edges placed completely at random" is read as the
  ratio of the expected `m_rs` to the expected `2m` in the model with a constant `ω`
  ([`sectionII_p1Random`](../../Sbm/Karrer2011/StandardSBM.lean#L490)). The constant null model of the modularity is `P_ij = 2m / n²`, the constant
  with the network's number of edges.
- **Information theory.** The Kullback–Leibler divergence and the mutual information are the
  paper's finite sums ([`klDivergence`](../../Sbm/Karrer2011/StandardSBM.lean#L356), [`mutualInfo`](../../palomar/Karrer2011/Challenge.lean#L191)); "not symmetric" is a pair of distributions on
  four points ([`sectionII_klNotSymm`](../../Sbm/Karrer2011/StandardSBM.lean#L504)), "extra bits" the identity cross-entropy minus entropy in base 2
  ([`sectionII_klBits`](../../Sbm/Karrer2011/StandardSBM.lean#L535)), the `f`-divergences the forms `∑ q f(p/q)` ([`sectionIII_fDivergence`](../../Sbm/Karrer2011/DegreeCorrected.lean#L729)).
- **The heuristic.** A sweep chooses, among the vertices not yet moved and the groups other than
  their own, a move of largest objective, and returns the best state it passed through; ties are
  broken by [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice), and every statement holds for every choice. "The algorithm ends" is
  the termination of the repeated sweeps, after at most as many sweeps as there are assignments
  ([`sectionIII_heuristic`](../../Sbm/Karrer2011/Heuristic.lean#L70)).
- **The normalized mutual information.** It is `1` for identical assignments up to the names of the
  groups when two vertices are in different groups (otherwise it is `0/0`), and `0` for
  uncorrelated assignments.
- **The benchmarks.** The expected degrees `d_i` are free; `θ_i = d_i / κ_{g_i}` and the block
  parameters are admissible when nonnegative, symmetric, with `∑_s ω_rs = κ_r`. The share of edges
  inside the groups in Eq. (29) is that of the expected edge ends `⟨A_ij⟩`, `g_i = g_j`. "Each edge
  in effect has a probability `λ` of being chosen from the planted structure" is read for the edges
  of each vertex and for all edges: the mixture is the superposition of independent planted and
  random edges, and the expected share of the planted ones is `λ` ([`sectionIV_mixtureFraction`](../../Sbm/Karrer2011/Results.lean#L540)).
- **The generation procedure.** "We first draw a Poisson-distributed number of edges for each pair
  of groups …, then we assign each end of an edge to a vertex in the appropriate group with
  probability `θ_i`" is the law [`generationDC`](../../Sbm/Karrer2011/Generation.lean#L51): for each pair of groups `r ≤ s`, a Poisson number of
  edges, each with independent ends drawn from the vertices of `r` and of `s` with probabilities
  `θ_i`; [`sectionIV_generation`](../../Sbm/Karrer2011/Generation.lean#L215) proves it is [`sbmDC`](../../palomar/Karrer2011/Challenge.lean#L177).
- **The conjugate priors.** The Dirichlet law of parameters `α_i` on the simplex of each group
  ([`MeasureTheory.dirichletMeasure`](../../Sbm/Common/Basic/MeasureTheory/Integral/Dirichlet.lean#L369), built on a base vertex of the group), the gamma law of shape
  `a_q` and rate `b_q` on each `ω_rs`, `r ≤ s` (Mathlib's `ProbabilityTheory.gammaMeasure`), all
  independent. "Can be computed explicitly" is the closed form of [`conclusions_conjugateMarginal`](../../Sbm/Karrer2011/ConjugatePrior.lean#L65).

Corrected statements:

- Eqs. (4), (17): stated for `2 log P` (E1).
- Eq. (25): `a(m_rt - k_it)` for the printed `a(m_rt + k_it)` (E4).

## 7. Departures from the paper's proofs

None: every formal proof follows the paper's derivation. Where the paper gives no derivation (the
constrained maximum of Eq. (18), E3), the proof makes the argument that its words "allowing for the
constraint" name: the Lagrange condition at `θ̂` with the concavity of the logarithm.

## 8. What each result depends on

No result of the library uses a result from prior work: the dependency table of
[`scripts/Audit.lean`](../../scripts/Audit.lean) has none in any row. The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) finds that every
proof uses the results that the paper's derivation cites, except the differences recorded in
[`route_differences.tsv`](route_differences.tsv): Eqs. (2) and (16) regroup the definitions that Eqs. (1) and (14) give,
without the theorems that the Poisson models have these probabilities; and the logarithms of
Eq. (24) use that `κ_r > 0` where `m_rs > 0`, which the paper leaves implicit.

## 9. Not formalized

- The empirical results of Section IV: the karate club and political blog networks (Figs. 1, 2,
  the normalized mutual information `0.72` against `0.0001`), and the performance of the two
  objectives and of the heuristic on the synthetic benchmarks (Fig. 3). They are outcomes of
  computations on data and of heuristic runs, not mathematical claims. A numerical check
  ([`numerics/`](numerics)), by enumeration of all divisions of the karate club network into two
  groups, finds that the divisions of Fig. 1 are the maxima of `L_NDC` and `L_DC` on the network
  with 78 edges that the figure draws, and that the dashed line differs from the degree-corrected
  division at one vertex, 10, as the paper says.
- The running time `O(K + ⟨k⟩)` of Eq. (25) and `O(K(K + ⟨k⟩))` of the best move: claims about an
  implementation, with no model of computation.
- The asymptotic consistency of *a posteriori* blockmodeling (TeX 100–104), a cited result that
  gives context.
- Statements without precise content:
  - corrections "of order `1/n`" from multi-edges and self-edges, and "essentially no difference"
    between the multigraph and the standard blockmodel for large sparse graphs (TeX 176–187); the
    per-pair statement, that the probability of an edge and the expected number of edges become
    equal, is formalized ([`sectionII_sparseLimit`](../../Sbm/Karrer2011/Introduction.lean#L129));
  - that the most likely assignments "require the most information to describe starting from a
    model that does not have group structure" (TeX 309–312);
  - that Reichardt et al.'s objective, "if translated into our terminology", is the total variation
    distance, and that the variation distance does not, "to our knowledge", correspond to maximizing
    the likelihood of any generative model (TeX 527–536);
  - that for `K = 3` the standard blockmodel, "for sufficiently heterogeneous degrees", is biased
    towards splitting by degree (TeX 688–692);
  - that the benchmarks are "roughly speaking" the canonical version of the microcanonical model of
    Lancichinetti et al. (TeX 785–789);
  - an "unrealistic number of zero-degree vertices", motifs and degree correlations that the model
    may fail to represent, and the number of parameters that "scales with the size of the network"
    (TeX 971–980).

## 10. The paper in the literature

Searched on 2026-12-19: web search, the abstract pages on arXiv and of the publishers, Crossref
records, and full texts where an abstract did not settle a point. The works below are the closest to
the paper's results; the description of each is taken from the source.

### Before the paper

- Holland, Laskey, Leinhardt, "Stochastic blockmodels: First steps", *Social Networks* 5 (1983),
  <https://doi.org/10.1016/0378-8733(83)90021-7>: the stochastic blockmodel, with blocks given a
  priori. Snijders, Nowicki, *J. Classification* 14 (1997), <https://doi.org/10.1007/s003579900004>:
  *a posteriori* blockmodeling, by EM and Gibbs sampling, the term the paper takes from it.
- Degree heterogeneity before the paper: Wang, Wong, *J. Amer. Statist. Assoc.* 82 (1987),
  <https://doi.org/10.1080/01621459.1987.10478385>, blockmodels for directed graphs on the p1 model,
  without closed-form estimates; Dasgupta, Hopcroft, McSherry, FOCS 2004,
  <https://doi.org/10.1109/FOCS.2004.61>, spectral recovery under skewed degrees; Coja-Oghlan,
  Lanka, *SIAM J. Discrete Math.* 23 (2009), <https://doi.org/10.1137/070699354>, planted
  partitions with general expected degrees, whose parametrization `θ_i θ_j ω_{g_i g_j}` the paper
  follows; Reichardt, White, *Eur. Phys. J. B* 60 (2007), <https://doi.org/10.1140/epjb/e2007-00340-y>,
  the fit of a network to an image graph of roles; Mørup, Hansen, NIPS 2009 workshop, a link
  density model with node-specific degrees; Patterson, Bader, unpublished (no public version was
  found). Krivitsky, Handcock, Raftery, Hoff, *Social Networks* 31 (2009),
  <https://doi.org/10.1016/j.socnet.2009.04.001>, which the paper does not cite, model degree
  heterogeneity with sender and receiver random effects in a latent cluster model.
- Modularity and its consistency: Newman, Girvan, *Phys. Rev. E* 69, 026113 (2004),
  <https://doi.org/10.1103/PhysRevE.69.026113>; Bickel, Chen, *Proc. Natl. Acad. Sci. USA* 106
  (2009), <https://doi.org/10.1073/pnas.0907096106>, the consistency of the profile likelihood of
  the blockmodel and of modularities, and its fit of the karate club, which separates five central
  individuals rather than the two factions.
- The benchmarks: the expected-degree model of Chung, Lu, *Proc. Natl. Acad. Sci. USA* 99 (2002),
  <https://doi.org/10.1073/pnas.252631999>, and the benchmark graphs with heterogeneous degrees of
  Lancichinetti, Fortunato, Radicchi, *Phys. Rev. E* 78, 046110 (2008),
  <https://doi.org/10.1103/PhysRevE.78.046110>, of which the paper's benchmarks are a canonical
  version.

### Concurrent work

No work that introduces a degree-corrected blockmodel independently of the paper was found with a
first public version within a year of the paper's (23 August 2010). Reichardt, Alamino, Saad,
arXiv:1012.4524 (December 2010), *PLoS ONE* 6 (2011), <https://doi.org/10.1371/journal.pone.0021282>,
introduce a blockmodel with node-specific activity and popularity and a class preference, and cite
the paper among earlier models of node effects; Ball, Karrer, Newman, arXiv:1104.3590, *Phys. Rev.
E* 84, 036103 (2011), <https://doi.org/10.1103/PhysRevE.84.036103>, by the same group, extend the
Poisson model to overlapping communities.

### Since the paper

- Consistency: Zhao, Levina, Zhu, *Ann. Statist.* 40 (2012), <https://doi.org/10.1214/12-AOS1036>,
  prove that the paper's degree-corrected objective is strongly consistent when the expected degree
  grows faster than `log n` (Theorem 3.3), and show by a counterexample that the uncorrected
  likelihood is not consistent under the degree-corrected model; a correction note, Bickel, Chen,
  Zhao, Levina, Zhu, *Ann. Statist.* 43 (2015), <https://doi.org/10.1214/14-AOS1271>, repairs a step
  shared by their proof and Bickel and Chen's.
- Spectral methods under the degree-corrected model: Qin, Rohe, NIPS 2013 (arXiv:1309.4111); Jin,
  *Ann. Statist.* 43 (2015), <https://doi.org/10.1214/14-AOS1265> (SCORE); Lei, Rinaldo, *Ann.
  Statist.* 43 (2015), <https://doi.org/10.1214/14-AOS1274>; Gulikers, Lelarge, Massoulié, *Adv.
  Appl. Probab.* 49 (2017), <https://doi.org/10.1017/apr.2017.18>. Minimax rates: Gao, Ma, Zhang,
  Zhou, *Ann. Statist.* 46 (2018), <https://doi.org/10.1214/17-AOS1615>. Detectability: Gulikers,
  Lelarge, Massoulié, *Ann. Appl. Probab.* 28 (2018), <https://doi.org/10.1214/18-AAP1381>, and ITCS
  2017, <https://doi.org/10.4230/LIPIcs.ITCS.2017.44>.
- The models and their likelihoods: Peixoto, *Phys. Rev. E* 85, 056122 (2012),
  <https://doi.org/10.1103/PhysRevE.85.056122>, derives the entropies of the blockmodel ensembles,
  standard and degree-corrected, for simple graphs and multigraphs, of which the paper's
  log-likelihood is the leading term for sparse networks; Yan et al., *J. Stat. Mech.* (2014)
  P05007, <https://doi.org/10.1088/1742-5468/2014/05/P05007>, test whether degree correction is
  needed through the likelihood ratio of the two models; Newman, *Phys. Rev. E* 94, 052315 (2016),
  <https://doi.org/10.1103/PhysRevE.94.052315>, shows modularity maximization equivalent to maximum
  likelihood in the degree-corrected planted partition model.
- The number of groups, which the paper leaves open: Peixoto, *Phys. Rev. Lett.* 110, 148701 (2013),
  *Phys. Rev. X* 4, 011047 (2014), and *Phys. Rev. E* 95, 012317 (2017),
  <https://doi.org/10.1103/PhysRevE.95.012317>, description lengths, nested models and the
  nonparametric Bayesian microcanonical model, whose marginal likelihood integrates the paper's
  model against priors; Newman, Reinert, *Phys. Rev. Lett.* 117, 078301 (2016), and Riolo,
  Cantwell, Reinert, Newman, *Phys. Rev. E* 96, 032310 (2017), Bayesian estimates of the number of
  groups under the paper's model; Chen, Lei, *J. Amer. Statist. Assoc.* 113 (2018),
  cross-validation; Ma, Su, Zhang, *J. Mach. Learn. Res.* 22 (2021), a pseudo-likelihood ratio.
- Goodness of fit: Karwa et al., *J. R. Stat. Soc. Ser. B* 86 (2024),
  <https://doi.org/10.1093/jrsssb/qkad084>, exact tests for a Bernoulli form of the degree-corrected
  model, whose sufficient statistics are the degrees and the block edge counts, the direction of
  the paper's remark on contingency tables.
- Corrections and disputes: no erratum or comment of the paper was found (arXiv has one version;
  the publisher and Crossref list no update), and no source was found that points out E1 or E4.
  Yan et al. (2014) write the log-likelihoods with the factor `½` of E1, without comment on the
  paper. Crane, Dempsey, arXiv:1509.09254 (2015, preprint), fit Zachary's counts of interactions,
  rather than the unweighted network, with one rate within and one between the groups, and recover
  the factions; they write that this does not contradict the paper's findings, and dispute only
  calling the fit of the uncorrected model a failure.

### Formalizations

- Davison, Ward, arXiv:2612.10942 (December 2026, preprint), on recovering the partition of a
  degree-corrected block model from aggregated relational data, come with Lean statements about a
  likelihood integrated over random degree weights and about recovery thresholds. They do not
  formalize this paper's likelihood, estimates or objective; their code was not consulted.
- Hupel, "Properties of random graphs: subgraph containment", Archive of Formal Proofs (2014),
  formalizes in Isabelle/HOL a threshold of the Erdős–Rényi model, without blocks.
- No other formalization of a stochastic blockmodel or of modularity was found, in Lean or in
  other systems; Mathlib has neither.

## 11. What's next

### Open directions

- **Simple graphs.** The paper allows multi-edges and self-edges for tractability and says the
  difference vanishes for large sparse networks. Peixoto (2012) gives the entropy of the
  degree-corrected ensemble of simple graphs, with corrections in the moments of the degrees, of
  which the paper's objective is the leading term. Formalizing these ensembles, and a quantitative
  bound on the gap between the simple-graph and multigraph profile likelihoods for sparse networks,
  would make the paper's approximation precise.
- **The number of groups.** The paper leaves open how to choose `K`, and how to choose the
  hyperparameters of the conjugate priors so that the number of groups is recovered consistently.
  The marginal likelihood of [`conclusions_conjugateMarginal`](../../Sbm/Karrer2011/ConjugatePrior.lean#L65) is the starting point of the Bayesian
  answers of Section 10; their consistency results would need the asymptotic theory of the
  blockmodel, which the formalization does not have.
- **Consistency.** The consistency of the degree-corrected objective (Zhao, Levina, Zhu, Section
  10) is not formalized.
- **Contingency tables.** The paper notes that the model generates integer matrices. Given the
  degrees and the block edge counts, the law of `A` is explicit: Peixoto (2017) writes it for the
  Poisson model as a microcanonical model, and Karwa et al. (2024) treat the Bernoulli model. A
  formalization of this conditional law, from the Poisson model of [`sbmDC`](../../palomar/Karrer2011/Challenge.lean#L177), is the basis of exact
  tests of fit.

### Simpler proofs

- Eqs. (21) and (23), and the value at `θ̂` in Eq. (18), follow for every assignment from the
  regrouping of the likelihood under `∑_ij θ_i θ_j ω_{g_i g_j} = ∑_rs ω_rs`, which `θ̂`, `ω̂` satisfy
  whatever the total degrees: no case of a group of total degree `0` is needed. Checked in Lean (the
  proofs of [`equation21`](../../Sbm/Karrer2011/DegreeCorrected.lean#L549) and [`equation18`](../../Sbm/Karrer2011/DegreeCorrected.lean#L362) use this identity in that case).
- The new block counts after a move, used for Eq. (25), are all one formula:
  `m'_tt' = m_tt' + e_t c_t' + e_t' c_t + e_t e_t' A_ii`, with `e_t = [t = s] - [t = r]` and
  `c_t = ∑_j A_ij [g_j = t]` before the move, the self-edges counted in `c_r`. Checked numerically,
  not in Lean.
- `p_1(r, s)` is also the conditional expectation `E[m_rs / 2m | m ≥ 1]` in the constant model:
  given the number of edges, the ordered ends of each edge are uniform over the `n²` ordered pairs of
  vertices. Checked numerically, not in Lean.

### The formalization

- [`Sbm/Common/Basic/`](../../Sbm/Common/Basic) holds general mathematics that Mathlib lacks, each part stated for Mathlib,
  which is its natural home: in `Probability/`, the mean of the Poisson law, sums of independent
  Poisson variables (`map_sum_pi_poissonMeasure`, `map_sum_fiberwise_pi_poissonMeasure`), the
  multinomial law of independent draws and Poisson splitting, products of measures
  (`Measure.pi_map_curry`, `Measure.pi_map_restrict_fiber`, `Measure.pi_conv_pi`), and the support
  and a moment of the gamma law; in `Algebra/BigOperators/`, sums and products over the pairs of
  indices of `Fin n`; in `Analysis/SpecialFunctions/`, the logarithm below its tangent lines.
- The multigraphs, degrees and block counts of the paper are its own definitions; the collection's
  root library is the place of a shared multigraph structure, to which they can be bridged.
