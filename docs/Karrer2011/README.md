# Karrer, Newman 2011, in Lean

A Lean 4 formalization of Brian Karrer and Mark E. J. Newman (2011), "Stochastic blockmodels and
community structure in networks", Physical Review E 83, 016107,
<https://doi.org/10.1103/PhysRevE.83.016107> (arXiv:1008.3926). It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci), and is formalized in lean4-sbm
with other papers on the stochastic block model ([the repository's README](../../README.md)).

The paper introduces the degree-corrected stochastic blockmodel: a random multigraph whose numbers
of edges are independent Poisson variables of mean `θ_i θ_j ω_{g_i g_j}`. Its maximum-likelihood
parameters are explicit, and the maximized likelihood ranks the group assignments by
`L(G | g) = ∑_rs m_rs log (m_rs / (κ_r κ_s))`, the mutual information of the groups at the two ends
of a random edge; the standard blockmodel gives the same form with the group sizes `n_r` in place of
the total degrees `κ_r`. The paper also gives the change of `L` when one vertex moves, a heuristic
that maximizes `L`, and benchmark networks generated from the model.

Every mathematical claim of the paper is formalized and proved: its equations (1)–(30), the claims of
its text and footnote, the generation of its benchmarks, and the explicit marginal likelihood with
conjugate priors of its conclusion. The results on data, the running times and the statements
without precise content are not formalized ([`REPORT.md`](REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section I and footnote 1: the blockmodel of simple graphs, the planted partition | proved |
| Section II: the standard blockmodel, Eqs. (1)–(13) | proved; Eq. (4) read for `2 log P` (E1) |
| Section III: the degree-corrected blockmodel, Eqs. (14)–(24) | proved; Eq. (17) read for `2 log P` (E1) |
| Section III: the change of the objective, Eq. (25), and the heuristic | proved; Eq. (25) with a misprint corrected (E4) |
| Section IV: the normalized mutual information, the benchmarks, Eqs. (26)–(30), the generation procedure | proved |
| Section IV: the results on data and on the synthetic benchmarks | not formalized (empirical) |
| Section V: degrees the model cannot forbid, matrices with integer entries, the marginal likelihood with conjugate priors | proved |

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Karrer2011/Challenge.lean`](../../palomar/Karrer2011/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Eqs. (1), (14) ★ | [`equation1`](../../Sbm/Karrer2011/Model.lean#L174), [`equation14`](../../Sbm/Karrer2011/Model.lean#L192) | the Poisson models [`sbmNDC`](../../palomar/Karrer2011/Challenge.lean#L170), [`sbmDC`](../../palomar/Karrer2011/Challenge.lean#L177) give the multigraph `A` the probabilities of Eqs. (1), (14) |
| Eqs. (2), (16) ★ | [`equation2`](../../Sbm/Karrer2011/StandardSBM.lean#L109), [`equation16`](../../Sbm/Karrer2011/DegreeCorrected.lean#L328) | the likelihoods regrouped by blocks (Eq. (16) under `∑_{g_i = r} θ_i = 1`) |
| Eq. (5) ★ | [`equation5`](../../Sbm/Karrer2011/StandardSBM.lean#L273) | `ω̂_rs = m_rs / (n_r n_s)` maximizes the standard likelihood |
| Eq. (6) ★ | [`equation6`](../../Sbm/Karrer2011/StandardSBM.lean#L333), [`sectionII_mostLikely`](../../Sbm/Karrer2011/StandardSBM.lean#L345) | the maximized log-likelihood is `L(G \| g) / 2` plus a term of `A` alone, so an assignment of largest `L` is the most likely |
| Eq. (18) ★ | [`equation18`](../../Sbm/Karrer2011/DegreeCorrected.lean#L362) | `θ̂_i = k_i / κ_{g_i}`, `ω̂_rs = m_rs` maximize the degree-corrected likelihood under the constraint (15) |
| Eqs. (19), (20) ★ | [`equation19`](../../Sbm/Karrer2011/DegreeCorrected.lean#L434), [`equation20`](../../Sbm/Karrer2011/DegreeCorrected.lean#L459) | at `θ̂`, `ω̂` the expected `m_rs` and degrees are those of `A` |
| Eq. (23) ★ | [`equation23`](../../Sbm/Karrer2011/DegreeCorrected.lean#L630), [`sectionIII_mostLikely`](../../Sbm/Karrer2011/DegreeCorrected.lean#L656) | the same for the degree-corrected objective |
| Eq. (24) ★ | [`sectionIII_mutualInfo`](../../Sbm/Karrer2011/DegreeCorrected.lean#L749) | `L(G \| g) / 2m + log 2m` is the mutual information of the groups at the two ends of a random edge |
| Eq. (25) ★ | [`equation25`](../../Sbm/Karrer2011/VertexMove.lean#L313) | the change of `L` when one vertex moves (corrected) |
| Section IV | [`sectionIV_generation`](../../Sbm/Karrer2011/Generation.lean#L215) | the paper's procedure (Poisson numbers of edges per pair of groups, ends assigned with probability `θ_i`) generates the degree-corrected blockmodel |
| Section V | [`conclusions_conjugateMarginal`](../../Sbm/Karrer2011/ConjugatePrior.lean#L65) | the marginal likelihood with Dirichlet priors on `θ` and gamma priors on `ω`, in closed form |

The claims in running text are listed with their labels in [`paper_routes.tsv`](paper_routes.tsv).

## What the audit found

| | Finding |
| --- | --- |
| E4 | Eq. (25) has a wrong sign: its first term is `a(m_rt - k_it)`, not `a(m_rt + k_it)`. With one edge and three groups, the printed formula gives `4 log 2` for a move that does not change `L` |
| E3 | The constrained maximization of Eq. (18) is not shown; it holds by the Lagrange condition with the concavity of the logarithm. `θ̂` is defined when every group has a positive total degree |
| E1 | Eqs. (4) and (17), "`log P = …`", hold for `2 log P` plus a constant: the dropped `½` is a factor, not a constant. Nothing depends on it |
| E2 | The multigraph Erdős–Rényi model has Poisson degrees for large `n` only: a self-edge counts twice |

The full list is in [`REPORT.md`](REPORT.md), Section 3. Every proof follows the paper's argument
([`REPORT.md`](REPORT.md), Section 7).

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](../../scripts/route_check.py) checks that each proof uses the results that the paper's derivation
  cites; the differences, with their reasons, are in [`route_differences.tsv`](route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements and the proofs were checked against the TeX source by AI agents independent of
  their writers. No person has reviewed the proofs.

## Palomar

The submission is in [`palomar/Karrer2011/`](../../palomar/Karrer2011): [`Challenge.lean`](../../palomar/Karrer2011/Challenge.lean),
[`Solution.lean`](../../palomar/Karrer2011/Solution.lean), [`comparator.json`](../../palomar/Karrer2011/comparator.json) and [`formalization.yaml`](../../palomar/Karrer2011/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Karrer2011/comparator.json
```

## Layout

| Path | Contents |
| --- | --- |
| [`Sbm/Karrer2011/`](../../Sbm/Karrer2011) | the paper's library: `Defs` (the definitions of the Challenge), `Model`, `Regroup`, `StandardSBM`, `DegreeCorrected`, `VertexMove`, `Heuristic`, `Results`, `Generation`, `Introduction`, `Conclusions`, `ConjugatePrior` |
| [`Sbm/Common/Basic/`](../../Sbm/Common/Basic) | general probability and integration, shared with the other papers |
| [`palomar/Karrer2011/`](../../palomar/Karrer2011) | the Palomar submission |
| [`docs/Karrer2011/`](.) | this README, the report, the credits, the routes |

## Related work and credits

- The paper in the literature: [`REPORT.md`](REPORT.md), Section 10.
- Written by Claude Code (Claude Opus 5.5) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](../../LICENSE)).
