# NetSciSbm: the stochastic block model, in Lean

The library of the family of the stochastic block model, in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci): what two or more of the
family's papers share, and that neither the root library `NetworkScience` nor the library of their
hub holds. It holds nothing yet.

## Its family

It is under the hub [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), and serves the papers of three families of its catalog:

- block models, degree correction and graph ensembles;
- the resolution limits of the stochastic block model and nested model selection;
- the algorithms of block model inference.

Each paper has a repository of its own (for example
[lean4-karrer2011](https://github.com/formal-network-science/lean4-karrer2011),
[lean4-peixoto2012](https://github.com/formal-network-science/lean4-peixoto2012),
[lean4-peixoto2014-hierarchical](https://github.com/formal-network-science/lean4-peixoto2014-hierarchical),
[lean4-peixoto2017](https://github.com/formal-network-science/lean4-peixoto2017) and
[lean4-zhang2020](https://github.com/formal-network-science/lean4-zhang2020)). A paper that requires
this library names it in `uses` in its hub's catalog. No paper requires it yet.

## What goes here

A definition or result goes to the lowest node above every repository that uses it
([conventions](https://github.com/formal-network-science/lean4-netsci/blob/main/docs/CONVENTIONS.md),
Section 4): here, what papers of this family share and the other papers of their hubs do not use.
What papers of other families or hubs also need goes to `NetworkScience`; the multigraphs, the block
counts, the configuration model and the counts of graphs with given block counts are there.

## Using it

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. It requires `NetworkScience` and
`NetSciCommunityDetection` at the collection's pins. Build with `lake build`; audit the axioms with
`lake env lean scripts/Audit.lean` after `lake build NetworkScience` and
`lake build NetSciCommunityDetection`.

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
