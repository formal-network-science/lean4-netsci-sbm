# NetSciSbm: the stochastic block model, in Lean

The library of the family of the stochastic block model, in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci): what two or more of the
family's papers share, and that neither the root library `NetworkScience` nor the library of their
hub holds: the numbers of graphs with given block counts, the block counts when a vertex moves, the
likelihoods of the degree-corrected model, Poisson and microcanonical, the priors of the partition
and of the propensities of the vertices, and the general mathematics behind the entropies and the
samplers of the model, such as the method of types and the Metropolis–Hastings kernel.
[`NetSciSbm/README.md`](NetSciSbm/README.md) lists its modules, with the equations of the papers that
each one formalizes.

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
this library names it in `uses` in its hub's catalog.

## What goes here

A definition or result goes to the lowest node above every repository that uses it
([conventions](https://github.com/formal-network-science/lean4-netsci/blob/main/docs/CONVENTIONS.md),
Section 4): here, what papers of this family share and the other papers of their hubs do not use.
What papers of other families or hubs also need goes to `NetworkScience`; the multigraphs, the block
counts and the configuration model are there.

- **Here**: the models, their likelihoods, priors, posteriors and description lengths, once two
  papers use the same one. Two quantities of the same name that differ (the description length of a
  partition with or without empty blocks, for example) stay in their papers. The numbers of graphs
  with given block counts, and general mathematics that only papers of the family use.
- **In `NetworkScience`**: the graphs and partitions themselves, and general mathematics that papers
  outside the family use.
- **In the hub's library**: what the other methods of community detection use too, such as the
  modularity.
- **In the paper's repository**: what one paper uses, and the definitions of its Challenge, with the
  proof that they agree with these.

## Using it

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. It requires `NetworkScience` and
`NetSciCommunityDetection` at the collection's pins. Build with `lake build`; audit the axioms with
`lake env lean scripts/Audit.lean` after `lake build NetworkScience` and
`lake build NetSciCommunityDetection`.

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
