module

/-! # What the papers on the stochastic block model share

The definitions and results that two or more papers on the stochastic block model use, and that
neither the root library `NetworkScience` nor the hub library `NetSciCommunityDetection` holds: a
result that only one paper uses stays in that paper's repository, and one that papers of other
families or hubs use goes to the lowest node above them. Nothing yet.

Every module of this library is under `NetSciSbm/`, and imports only Mathlib, `NetworkScience`,
`NetSciCommunityDetection` and this library. Its declarations are in Mathlib's namespaces for
general mathematics (`NetSciSbm/ForMathlib/`), in `External.<Src>` for the results of a cited source
(`NetSciSbm/External/<Src>/`), and otherwise in the namespace `NetSciSbm` or in the root's namespace
`NetworkScience`. -/
