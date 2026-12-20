# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper, placed it in
  lean4-sbm with the other papers on the stochastic block model, and decided that the shared
  multigraph core of the collection is built in its root library.
- Formalization: Claude Code 2.1.353, in the VS Code extension, with the model Claude Opus 5.5
  (`claude-opus-5-5`) for the main session and for every sub-agent, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus
  5.5) checked the statements against the TeX source, compared the proofs with the paper's
  derivations, and checked the report's findings and its account of the literature against the
  TeX source and the sources.
- The Dirichlet law used for the marginal likelihood with conjugate priors is in
  [`Sbm/Common/Basic/`](../../Sbm/Common/Basic), shared with the other papers of the repository.

## First formalization (2026-12-19)

How it was made:

- The main session read the paper's TeX source (arXiv 1008.3926v1), wrote the inventory of its
  claims, moved the repository to the layout of several papers, and wrote the statements, the
  Challenge and the Solution, with the model's laws, Eq. (2) and the general Poisson lemmas proved.
  It checked numerically the misprint of Eq. (25) and the factor 2 of Eqs. (4) and (17).
- An independent sub-agent checked every statement against the TeX source; its findings (claims
  without a statement, hypotheses narrower than needed, conventions to document) were applied
  before the baseline commit of the statements.
- Five sub-agents proved the library in parallel, one per part: Section II, Section III, the
  vertex move and the heuristic, Section IV with the introduction and the conclusions, and the
  generation procedure with the superposition of the mixture. The main session proved the marginal
  likelihood with conjugate priors and integrated the results.
- The main session ran the audit of the axioms, the route check and Comparator, and cleaned up the
  unused hypotheses and the warnings.
- Independent sub-agents compared the proofs with the paper's derivations, drafted the account of
  the literature, and checked the report's findings and the literature against the TeX source and
  the sources; the main session wrote the documents and applied the corrections.

Figures, from the start, 2026-12-19 16:18 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
2026-12-19 17:47 (UTC−08:00), from the session transcript:

- elapsed time: 1.48 h;
- sub-agents: 9, at most 5 running at once, 1.7 h of work in all;
- sub-agents: 540 tool calls; tokens: 0.67M output, 1.84M input, 68M cache reads;
- main session: 289 tool calls; tokens: 0.47M output, 0.81M input, 139M cache reads;
- model calls: `claude-opus-5-5`, 282 by the main session and 454 by the sub-agents.

The figures leave out the work of the other sessions of the repository, among them the Dirichlet
integral, and the time spent before the start on the collection's templates.
