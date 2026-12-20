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

Each paper on the stochastic block model is formalized in a repository of its own, listed in the
catalog of the hub.

## Layout

| Path | Contents |
| --- | --- |
| [`Sbm/Common/Basic/`](Sbm/Common/Basic) | general mathematics that the papers share, in Mathlib's namespaces |
| [`Sbm/Common/External/`](Sbm/Common/External) | the results that the papers cite, one directory per source |

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
