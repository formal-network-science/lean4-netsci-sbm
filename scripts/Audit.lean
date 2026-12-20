module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Sbm/`
-- (`Common/` and every paper's library), every paper's Solution in `palomar/`, and the libraries
-- this repository requires, but no Challenge, which holds a copy of its paper's definitions under
-- the library's names. Generate the lines of `Sbm/` and `palomar/` with
--   { find Sbm -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciCommunityDetection
import all Karrer2011.Solution
import all Peixoto2012.Solution
import all Peixoto2014Hierarchical.Solution
import all Peixoto2017.Solution
import all Sbm.Common.Basic.Algebra.BigOperators.FinPairs
import all Sbm.Common.Basic.Analysis.SpecialFunctions.BinaryEntropy
import all Sbm.Common.Basic.Analysis.SpecialFunctions.LogTangent
import all Sbm.Common.Basic.Combinatorics.ClassCount
import all Sbm.Common.Basic.MeasureTheory.Integral.Dirichlet
import all Sbm.Common.Basic.Probability.Gamma
import all Sbm.Common.Basic.Probability.Poisson
import all Sbm.Common.Basic.Probability.PoissonPi
import all Sbm.Common.Basic.Probability.PoissonSplitting
import all Sbm.Common.External.BickelChen2009.Basic
import all Sbm.Common.External.King2004.Basic
import all Sbm.Common.External.Taylor1981.Basic
import all Sbm.Common.External.TrevesPanzeri1995.Basic
import all Sbm.Karrer2011.Conclusions
import all Sbm.Karrer2011.ConjugatePrior
import all Sbm.Karrer2011.Defs
import all Sbm.Karrer2011.DegreeCorrected
import all Sbm.Karrer2011.Generation
import all Sbm.Karrer2011.Heuristic
import all Sbm.Karrer2011.Introduction
import all Sbm.Karrer2011.Model
import all Sbm.Karrer2011.Regroup
import all Sbm.Karrer2011.Results
import all Sbm.Karrer2011.StandardSBM
import all Sbm.Karrer2011.VertexMove
import all Sbm.Peixoto2012.Canonical
import all Sbm.Peixoto2012.Defs
import all Sbm.Peixoto2012.Detection.Bias
import all Sbm.Peixoto2012.Detection.Greedy
import all Sbm.Peixoto2012.Detection.LogLikelihood
import all Sbm.Peixoto2012.Detection.Sampler
import all Sbm.Peixoto2012.HardConstraints.Configurations
import all Sbm.Peixoto2012.HardConstraints.Expansions
import all Sbm.Peixoto2012.HardConstraints.Heuristic
import all Sbm.Peixoto2012.HardConstraints.Probabilities
import all Sbm.Peixoto2012.Multigraphs.Count
import all Sbm.Peixoto2012.Multigraphs.SoftDegree
import all Sbm.Peixoto2012.Multigraphs.SoftMaximum
import all Sbm.Peixoto2012.Multigraphs.Standard
import all Sbm.Peixoto2012.SimpleGraphs.Count
import all Sbm.Peixoto2012.SimpleGraphs.SoftDegree
import all Sbm.Peixoto2012.SimpleGraphs.SoftMaximum
import all Sbm.Peixoto2012.SimpleGraphs.Standard
import all Sbm.Peixoto2014Hierarchical.Defs
import all Sbm.Peixoto2017.Defs
import all Sbm.Zhang2020.Defs
import all Zhang2020.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

The lists hold each paper's results; after merging a paper's branch, regenerate the `import all`
lines and add the paper's lists.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Bickel-Chen 2009, likelihood modularity", ``External.BickelChen2009.profile),
   ("King 2004, configurations of a multigraph", ``External.King2004.card_pairings_makes),
   ("Taylor 1981, switching connectivity", ``External.Taylor1981.switching_connected),
   ("Treves-Panzeri 1995, plug-in MI bias", ``External.TrevesPanzeri1995.bias)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("cite:taylor1981", ``External.Taylor1981.switching_connected),
   ("claim:mi_bias", ``External.TrevesPanzeri1995.bias),
   ("claim:canonical_equiv", ``Peixoto2012.canonical_equiv),
   ("claim:bickel_chen", ``Peixoto2012.bickel_chen),
   ("claim:ergm", ``Peixoto2012.ergm),
   ("eq:bias", ``Peixoto2012.equation64),
   ("claim:greedy_cost", ``Peixoto2012.greedyMove_cost),
   ("eq:L", ``Peixoto2012.ll_regroup),
   ("eq:L", ``Peixoto2012.equation60),
   ("claim:L0_karrer", ``Peixoto2012.L0_karrer),
   ("claim:L_monotone_B", ``Peixoto2012.L_monotone_B),
   ("claim:L_monotone_B", ``Peixoto2012.L_extreme),
   ("claim:label_swap", ``Peixoto2012.label_swap),
   ("claim:degree_blocks_exact", ``Peixoto2012.degree_blocks_exact),
   ("claim:param_count", ``Peixoto2012.param_count),
   ("claim:first_term_mi", ``Peixoto2012.first_term_mi),
   ("claim:mh_detailed_balance", ``Peixoto2012.mh_detailed_balance),
   ("claim:swap_ergodic", ``Peixoto2012.mh_ergodic),
   ("claim:swap_ergodic", ``Peixoto2012.mh_converges),
   ("eq:omega_r", ``Peixoto2012.equation37),
   ("eq:pairings", ``Peixoto2012.equation38),
   ("eq:pairings", ``Peixoto2012.equation38_diag),
   ("eq:confs", ``Peixoto2012.equation39),
   ("claim:config_simple_fiber", ``Peixoto2012.config_simple_fiber),
   ("claim:rejection_uniform", ``Peixoto2012.rejection_uniform),
   ("eq:omega_xi", ``Peixoto2012.equation35_simple),
   ("claim:config_multi_not_equi", ``Peixoto2012.config_multi_not_equi),
   ("claim:king_mfact", ``Peixoto2012.king_mfact),
   ("eq:omega_xi", ``Peixoto2012.equation35_multigraph),
   ("eq:smdh", ``Peixoto2012.equation40),
   ("eq:soft_hard_diff", ``Peixoto2012.equation41),
   ("claim:diff_vanishes", ``Peixoto2012.diff_vanishes),
   ("eq:confs_dir", ``Peixoto2012.equation42),
   ("eq:scd", ``Peixoto2012.equation43),
   ("eq:lnp01", ``Peixoto2012.equation48),
   ("eq:lnp01_diag", ``Peixoto2012.equation48_diag),
   ("eq:lnpnl", ``Peixoto2012.equation49),
   ("claim:phat", ``Peixoto2012.phat),
   ("eq:lnmfact", ``Peixoto2012.equation56),
   ("eq:lnmfact_diag", ``Peixoto2012.equation56_diag),
   ("eq:ln2mfact", ``Peixoto2012.equation57),
   ("eq:shdu", ``Peixoto2012.equation50),
   ("claim:bc1978", ``Peixoto2012.bc1978),
   ("claim:bianconi", ``Peixoto2012.bianconi_constant),
   ("claim:sanity", ``Peixoto2012.sanity),
   ("eq:mhdu", ``Peixoto2012.equation58),
   ("claim:wormald1981", ``Peixoto2012.wormald1981),
   ("eq:shdu_dir", ``Peixoto2012.equation53),
   ("eq:mhdu_dir", ``Peixoto2012.equation59),
   ("claim:bc1978_dir", ``Peixoto2012.bc1978_directed),
   ("claim:bc1974", ``Peixoto2012.bc1974),
   ("eq:hypergeom", ``Peixoto2012.equation36),
   ("claim:not_independent", ``Peixoto2012.not_independent),
   ("eq:pnl", ``Peixoto2012.equation47),
   ("eq:pnl_product", ``Peixoto2012.equation46),
   ("claim:binomial_k", ``Peixoto2012.binomial_k),
   ("eq:pnl_dir", ``Peixoto2012.equation51),
   ("claim:multichoose", ``Peixoto2012.multichoose_card),
   ("eq:multi_edges", ``Peixoto2012.equation22),
   ("eq:multi_edges", ``Peixoto2012.equation22_diag),
   ("eq:omega_multi", ``Peixoto2012.equation23),
   ("eq:omega_multi_dir", ``Peixoto2012.equation27),
   ("claim:multi_simple_same", ``Peixoto2012.multi_simple_same),
   ("claim:multi_simple_same", ``Peixoto2012.multi_simple_same_entropy),
   ("eq:smd", ``Peixoto2012.equation29),
   ("claim:dir_soft_multi", ``Peixoto2012.equation29_directed),
   ("eq:smsu", ``Peixoto2012.equation33),
   ("claim:smsu_sparse", ``Peixoto2012.smsu_sparse),
   ("fn:fermionic", ``Peixoto2012.fermionic_bosonic),
   ("eq:dmdu", ``Peixoto2012.equation34),
   ("eq:bose", ``Peixoto2012.equation30),
   ("eq:sm_exact", ``Peixoto2012.equation24),
   ("eq:dms", ``Peixoto2012.equation28),
   ("eq:sm_expanded", ``Peixoto2012.equation25),
   ("eq:sm", ``Peixoto2012.equation26),
   ("claim:dir_multi_variants", ``Peixoto2012.equation25_directed),
   ("claim:dir_multi_variants", ``Peixoto2012.equation26_directed),
   ("eq:simle_edges", ``Peixoto2012.equation1),
   ("eq:simle_edges", ``Peixoto2012.equation1_diag),
   ("eq:omega_prod", ``Peixoto2012.equation2),
   ("eq:omega_dir", ``Peixoto2012.equation8),
   ("eq:omega_dir", ``Peixoto2012.equation8_loopless),
   ("eq:ssd", ``Peixoto2012.equation10),
   ("claim:refined_mean_degree", ``Peixoto2012.refined_mean_degree),
   ("claim:soft_expected_degree", ``Peixoto2012.soft_expected_degree),
   ("claim:powerlaw_inconsistent", ``Peixoto2012.kappa_le_size),
   ("eq:classical_limit", ``Peixoto2012.equation15),
   ("eq:ssdu", ``Peixoto2012.equation16),
   ("eq:ssdu_sparse", ``Peixoto2012.equation18),
   ("claim:independent_terms", ``Peixoto2012.independent_terms),
   ("claim:kl_dc", ``Peixoto2012.kl_dc),
   ("claim:poisson", ``Peixoto2012.poisson_moment_le),
   ("claim:poisson_lhs", ``Peixoto2012.poisson_lhs),
   ("claim:powerlaw", ``Peixoto2012.powerlaw_moment_diverges),
   ("eq:kk_const", ``Peixoto2012.equation19),
   ("claim:dir_soft", ``Peixoto2012.equation10_directed),
   ("eq:dcorr", ``Peixoto2012.equation20),
   ("eq:dsmdu", ``Peixoto2012.equation21),
   ("eq:fermi", ``Peixoto2012.equation12),
   ("eq:h", ``Peixoto2012.equation3),
   ("eq:hexp", ``Peixoto2012.equation4),
   ("eq:stirling_binom", ``Peixoto2012.stirling_binom),
   ("eq:ss", ``Peixoto2012.equation5),
   ("eq:ss_expanded", ``Peixoto2012.equation6),
   ("claim:order_last", ``Peixoto2012.order_last),
   ("eq:sss", ``Peixoto2012.equation7),
   ("claim:locally_dense", ``Peixoto2012.locally_dense),
   ("claim:kl_ndc", ``Peixoto2012.kl_ndc),
   ("claim:dir_variants", ``Peixoto2012.equation6_directed),
   ("claim:dir_variants", ``Peixoto2012.equation7_directed),
   ("eq:dss", ``Peixoto2012.equation9),
   ("eq:dss", ``Peixoto2012.equation9_loopless),
   ("Karrer2011 diag-disconnected", ``Karrer2011.introduction_diagDisconnected),
   ("Karrer2011 planted-partition", ``Karrer2011.introduction_plantedPartition),
   ("Karrer2011 note1", ``Karrer2011.introduction_note1),
   ("Karrer2011 eq:likely1", ``Karrer2011.equation1),
   ("Karrer2011 selfedge-mean", ``Karrer2011.sectionII_selfEdgeMean),
   ("Karrer2011 sparse-limit", ``Karrer2011.sectionII_sparseLimit),
   ("Karrer2011 eq:defsmrs", ``Karrer2011.equation3),
   ("Karrer2011 total-edges", ``Karrer2011.sectionII_totalEdges),
   ("Karrer2011 eq:likely2", ``Karrer2011.equation2),
   ("Karrer2011 eq:loglikely0", ``Karrer2011.equation4),
   ("Karrer2011 eq:5", ``Karrer2011.equation5),
   ("Karrer2011 value-ndc", ``Karrer2011.sectionII_maxValue),
   ("Karrer2011 eq:loglikely1", ``Karrer2011.equation6),
   ("Karrer2011 profile-ndc", ``Karrer2011.sectionII_mostLikely),
   ("Karrer2011 eq:kl", ``Karrer2011.equation7),
   ("Karrer2011 eq:8", ``Karrer2011.equation8),
   ("Karrer2011 pk-edge", ``Karrer2011.sectionII_edgeEndDist),
   ("Karrer2011 p1-random", ``Karrer2011.sectionII_p1Random),
   ("Karrer2011 kl-asym", ``Karrer2011.sectionII_klNotSymm),
   ("Karrer2011 kl-bits", ``Karrer2011.sectionII_klBits),
   ("Karrer2011 eq:10", ``Karrer2011.equation10),
   ("Karrer2011 er-poisson", ``Karrer2011.sectionII_erPoisson),
   ("Karrer2011 degree-null", ``Karrer2011.sectionII_degreeNullModel),
   ("Karrer2011 eq:11", ``Karrer2011.equation11),
   ("Karrer2011 eq:defskappa", ``Karrer2011.equation12),
   ("Karrer2011 eq:13", ``Karrer2011.equation13),
   ("Karrer2011 eq:14", ``Karrer2011.equation14),
   ("Karrer2011 dc-mean", ``Karrer2011.sectionIII_meanAdj),
   ("Karrer2011 theta-scale", ``Karrer2011.sectionIII_thetaScale),
   ("Karrer2011 eq:sumrule", ``Karrer2011.equation15),
   ("Karrer2011 eq:dclikely1", ``Karrer2011.equation16),
   ("Karrer2011 eq:dcloglikely1", ``Karrer2011.equation17),
   ("Karrer2011 eq:mlsoln", ``Karrer2011.equation18),
   ("Karrer2011 eq:19", ``Karrer2011.equation19),
   ("Karrer2011 eq:20", ``Karrer2011.equation20),
   ("Karrer2011 ndc-degree", ``Karrer2011.sectionIII_ndcDegree),
   ("Karrer2011 ndc-degree-ne", ``Karrer2011.sectionIII_ndcDegree_ne),
   ("Karrer2011 eq:logpg", ``Karrer2011.equation21),
   ("Karrer2011 eq:22", ``Karrer2011.equation22),
   ("Karrer2011 eq:loglikely2", ``Karrer2011.equation23),
   ("Karrer2011 profile-dc", ``Karrer2011.sectionIII_mostLikely),
   ("Karrer2011 n-to-kappa", ``Karrer2011.sectionIII_nToKappa),
   ("Karrer2011 eq:24", ``Karrer2011.equation24),
   ("Karrer2011 f-div", ``Karrer2011.sectionIII_fDivergence),
   ("Karrer2011 mutual-info", ``Karrer2011.sectionIII_mutualInfo),
   ("Karrer2011 move-local", ``Karrer2011.sectionIII_moveLocal),
   ("Karrer2011 eq:25", ``Karrer2011.equation25),
   ("Karrer2011 kl-heuristic", ``Karrer2011.sectionIII_heuristic),
   ("Karrer2011 nmi-identical", ``Karrer2011.equation26_identical),
   ("Karrer2011 nmi-indep", ``Karrer2011.equation26_independent),
   ("Karrer2011 uniform-degree", ``Karrer2011.sectionIV_uniformDegree),
   ("Karrer2011 admissible-omega", ``Karrer2011.sectionIV_admissible),
   ("Karrer2011 theta-fixed", ``Karrer2011.sectionIV_thetaFixed),
   ("Karrer2011 omega-random", ``Karrer2011.sectionIV_omegaRandom),
   ("Karrer2011 eq:27", ``Karrer2011.equation27),
   ("Karrer2011 eq:diag", ``Karrer2011.equation28),
   ("Karrer2011 eq:cp", ``Karrer2011.equation29),
   ("Karrer2011 eq:hierarch", ``Karrer2011.equation30),
   ("Karrer2011 mixture-fraction", ``Karrer2011.sectionIV_mixtureFraction),
   ("Karrer2011 generation", ``Karrer2011.sectionIV_generation),
   ("Karrer2011 forbidden-degrees", ``Karrer2011.conclusions_forbiddenDegrees),
   ("Karrer2011 integer-matrices", ``Karrer2011.conclusions_integerMatrices),
   ("Karrer2011 conjugate-marginal", ``Karrer2011.conclusions_conjugateMarginal)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of each
`palomar/<Paper>/comparator.json`), as the Solutions restate them. -/
meta def solutionResults : List Name :=
  [``Peixoto2012Challenge.equation2, ``Peixoto2012Challenge.equation8, ``Peixoto2012Challenge.equation8_loopless, ``Peixoto2012Challenge.equation23, ``Peixoto2012Challenge.equation27, ``Peixoto2012Challenge.equation5, ``Peixoto2012Challenge.equation24, ``Peixoto2012Challenge.equation39, ``Peixoto2012Challenge.equation12, ``Peixoto2012Challenge.equation15, ``Peixoto2012Challenge.equation16, ``Peixoto2012Challenge.sum_blockEdges_simpleAdj, ``Peixoto2012Challenge.card_isPairing,
   ``Karrer2011Challenge.equation1,
   ``Karrer2011Challenge.equation14,
   ``Karrer2011Challenge.isProbabilityMeasure_sbmDC,
   ``Karrer2011Challenge.sectionIII_meanAdj,
   ``Karrer2011Challenge.equation2,
   ``Karrer2011Challenge.equation5,
   ``Karrer2011Challenge.omegaHatNDC_symm_nonneg,
   ``Karrer2011Challenge.equation6,
   ``Karrer2011Challenge.sectionII_mostLikely,
   ``Karrer2011Challenge.equation16,
   ``Karrer2011Challenge.equation18,
   ``Karrer2011Challenge.omegaHatDC_symm_nonneg,
   ``Karrer2011Challenge.equation19,
   ``Karrer2011Challenge.equation20,
   ``Karrer2011Challenge.equation23,
   ``Karrer2011Challenge.sectionIII_mostLikely,
   ``Karrer2011Challenge.sectionIII_mutualInfo,
   ``Karrer2011Challenge.equation25]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Sbm` (`Common/` and every paper's
library), a paper's Solution, or a library this repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`Sbm).isPrefixOf m || (`NetworkScience).isPrefixOf m || (`NetSciCommunityDetection).isPrefixOf m ||
    [`Peixoto2012.Solution, `Karrer2011.Solution, `Peixoto2017.Solution, `Zhang2020.Solution,
      `Peixoto2014Hierarchical.Solution].contains m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
