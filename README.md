# The stochastic block model, in Lean

Lean 4 formalizations, in progress, of papers on the stochastic block model as a method of
community detection: the models that graph-tool fits and samples (the non-degree-corrected and
degree-corrected models, the planted partition and the nested models), their likelihoods, priors
and description lengths, and the algorithms that infer them.

The repository belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

## The papers

| Paper | Formalization |
| --- | --- |
| Karrer, Newman (2011), "Stochastic blockmodels and community structure in networks", <https://doi.org/10.1103/PhysRevE.83.016107> | every claim proved; a misprint in Eq. (25) corrected: [README](docs/Karrer2011/README.md), [report](docs/Karrer2011/REPORT.md), [Challenge](palomar/Karrer2011/Challenge.lean) |
| Peixoto (2012), "Entropy of stochastic blockmodel ensembles", <https://doi.org/10.1103/PhysRevE.85.056122> | in progress: [README](docs/Peixoto2012/README.md) |
| Peixoto (2014), "Hierarchical Block Structures and High-Resolution Model Selection in Large Networks", <https://doi.org/10.1103/PhysRevX.4.011047> | in progress: [README](docs/Peixoto2014Hierarchical/README.md) |
| Peixoto (2017), "Nonparametric Bayesian inference of the microcanonical stochastic block model", <https://doi.org/10.1103/PhysRevE.95.012317> | in progress: [README](docs/Peixoto2017/README.md) |
| Zhang, Peixoto (2020), "Statistical inference of assortative community structures", <https://doi.org/10.1103/PhysRevResearch.2.043271> | in progress: [README](docs/Zhang2020/README.md) |

This page is rewritten as the formalizations are done.

## Layout

| Path | Contents |
| --- | --- |
| [`Sbm/Common/Basic/`](Sbm/Common/Basic) | general mathematics that the papers share, in Mathlib's namespaces |
| [`Sbm/Common/External/`](Sbm/Common/External) | the results that the papers cite, one directory per source |
| `Sbm/<Paper>/` | each paper's library, in the namespace `<Paper>` |
| `palomar/<Paper>/` | each paper's Palomar submission: its Challenge, its Solution, `comparator.json` |
| `docs/<Paper>/` | each paper's documents |

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
