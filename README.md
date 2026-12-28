# EmpiricalProcess

A Lean 4 library for empirical process theory and its statistical applications, for independent and dependent observations, built on [Mathlib](https://github.com/leanprover-community/mathlib4).

Its main reference is Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes*, second edition (Springer, 2023), cited below as VW (2023).
The core library covers selected results from §1.2 through §3.13 of the book and parts of its Appendix, and selected results from other books and papers.
The results for dependent data draw on Rio (2017) and several papers.

The library covers outer integrals and weak convergence of nonmeasurable maps, maximal inequalities and chaining, Vapnik–Chervonenkis and bracketing entropy, Glivenko–Cantelli and Donsker theorems, the bootstrap, the delta method, and M- and Z-estimators.
Version 0.2.0 adds conditional mapping, heterogeneous samples, unbounded Bernstein arrays,
and comparisons between Hellinger distance, KL divergence, and likelihood-ratio tails.

Version 0.3.0 has three changes.

- Declarations, namespaces, and files have new names that follow Mathlib's naming conventions.
- A second library, `DependentEmpiricalProcess`, covers dependent observations: uniform laws of large numbers and Donsker theorems under absolute regularity and strong mixing, sequential empirical processes, triangular arrays, and the block bootstrap, with confidence bands and tests for structural breaks. [Its page](docs/DependentEmpiricalProcess.md) lists the results. It uses [lean-stochastic-limit](https://github.com/kajitetsuya/lean-stochastic-limit), which `EmpiricalProcess` itself does not need.
- `EmpiricalProcess` has three new files: Varadarajan's theorem on the almost sure weak convergence of empirical measures, Glivenko–Cantelli classes in outer mean, and bracketing numbers of classes that are continuous in a compact parameter.

**Upgrading from 0.2.0?** Names changed, and statements did not. The [upgrade notes](docs/Renaming.md) explain the
new names and link the full table. For an upgrade from 0.1.0, see also the [notes for 0.2.0](docs/Changes.md).

## Find a result

The [result map](docs/Results.md) links 86 selected theorems to their Lean sources,
with their hypotheses and the scope of each formalization.
The same selection is available in [declarations.json](declarations.json).
The [source notes](docs/Deviations.md) record qualifications, corrections, and open hypotheses.

## Worked examples

| Result | Declaration | Example |
| --- | --- | --- |
| A pointwise separable VC-subgraph class of measurable functions with a square-integrable envelope is Donsker (VW 2023, Theorems 2.5.2 and 2.6.8) | `EmpiricalProcess.isDonsker_of_vc` | [`HalfLineDonsker.lean`](EmpiricalProcessExamples/HalfLineDonsker.lean): the Donsker theorem for the empirical distribution function |
| The delta method for Hadamard directionally differentiable maps (Fang and Santos 2019, Theorem 2.1) | `EmpiricalProcess.HadamardDirDiff.deltaMethod_dugundji_of_isClosed` | [`DeltaMethod.lean`](EmpiricalProcessExamples/DeltaMethod.lean): the limit law of `√n · max(X̄ₙ, 0)` |
| The empirical quantile process (VW 2023, Example 3.10.25) | `EmpiricalProcess.weakConv_empiricalQuantileProcess_marginals` | [`Quartiles.lean`](EmpiricalProcessExamples/Quartiles.lean): joint limit law of the sample quartiles of a uniform sample |
| Conditional weak convergence under a map continuous almost everywhere under the limit | `EmpiricalProcess.CondWeakConvOuterProb.map_of_ae_continuousAt` | [Studentization](EmpiricalProcessExamples/Studentization.lean) with a positive limiting scale |
| Gaussian limit for separately centered empirical vectors | `EmpiricalProcess.tendstoInDistribution_heterogeneous_empiricalVec` | [Simulation noise](EmpiricalProcessExamples/Simulation.lean) with different sample sizes |
| Uniform law, Donsker theorems, and the block bootstrap for a stationary Markov chain | `DependentEmpiricalProcess.exists_weakConv_empProcLInfOf_Iic_of_isAbsolutelyRegular` | [Renewal chain](DependentEmpiricalProcessExamples/RenewalChain.lean) |
| Level of the bootstrap test for a structural break, with no hypothesis left | `DependentEmpiricalProcess.tendsto_measure_upperQuantile_lt_cusum_of_blocks` | [Two-state chain](DependentEmpiricalProcessExamples/TwoStateChain.lean) |
| A Donsker theorem whose block bootstrap fails | `DependentEmpiricalProcess.IsBlockBootstrapConsistent` | [Telescoping sums](DependentEmpiricalProcessExamples/BlockBootstrapFailure.lean) |
| Unhalved Hellinger distance | `EmpiricalProcess.MaximumLikelihood.hellingerFunSq_eq_hellingerSq_law` | [Two point masses](EmpiricalProcessExamples/Hellinger.lean) before and after applying a constant statistic |

Import the examples for independent observations with `import EmpiricalProcessExamples`, those for dependent observations with `import DependentEmpiricalProcessExamples`, or a single example with, for instance, `import EmpiricalProcessExamples.Quartiles`.

## Build and verify

Install [Lean through elan](https://github.com/leanprover/elan), then build a fresh clone as follows.

```sh
git clone https://github.com/kajitetsuya/lean-empirical-process.git
cd lean-empirical-process
lake exe cache get
lake build
lake build EmpiricalProcessExamples DependentEmpiricalProcessExamples
lake env lean scripts/AxiomAudit.lean
```

`lake exe cache get` downloads compiled Mathlib files in a fresh clone.
`lake build` builds both libraries, and the parts of lean-stochastic-limit that they use, from source. This can take several hours. `lake build EmpiricalProcess` builds the first library only.
The last command visits every declaration of the libraries and of their examples, private and generated ones included, and fails unless the axioms they depend on are among `propext`, `Classical.choice`, and `Quot.sound`.

The [GitHub Actions workflow](.github/workflows/build.yml) runs these checks on pull requests to `main` and can also be started manually. It downloads the Mathlib cache and builds the libraries from source with a six-hour job limit.

The toolchain is Lean `4.37.1`, and Mathlib is pinned to commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` in `lake-manifest.json`.
A project that depends on this package must use the same Mathlib commit.
To use the tagged release, add the following to your project’s `lakefile.toml` once the tag is available.

```toml
[[require]]
name = "EmpiricalProcess"
git = "https://github.com/kajitetsuya/lean-empirical-process.git"
rev = "v0.3.0"
```

Import the root module of a library to use all of it.

```lean
import EmpiricalProcess
import DependentEmpiricalProcess

open EmpiricalProcess

#check @isDonsker_of_vc
#check @HadamardDirDiff.deltaMethod_dugundji_of_isClosed
#check @weakConv_empiricalQuantileProcess_marginals
#check @CondWeakConvOuterProb.map_of_ae_continuousAt
#check @MaximumLikelihood.outerBigO_hdist_of_klDiv
#check @DependentEmpiricalProcess.exists_weakConv_empProcLInfOf_of_isAbsolutelyRegular
```

## Coverage of van der Vaart and Wellner (2023)

`EmpiricalProcess` has results from every section of the book from §1.2 through §3.13, and from parts of the Appendix, but does not formalize every statement in them.
The [result map](docs/Results.md) lists the principal ones under the three parts of the book, with their theorem numbers.
The original coverage plan tracked 214 targets, most of them from the book and the others from papers. Of these, 210 were closed under the project’s coverage criteria. The four that were deferred all come from papers.

## Scope and status

The library is not limited to the book. The result map lists the results from other sources under [Results from the literature](docs/Results.md#results-from-the-literature) and the headings after it.
`DependentEmpiricalProcess` follows no single source, and [its page](docs/DependentEmpiricalProcess.md#not-covered) says what it does not cover.
[Deviations, corrections, and open hypotheses](docs/Deviations.md) records counterexamples, qualifications, and corrections to printed statements, notes on each principal result, the inputs that remain explicit hypotheses, the deferred items, and the conventions used throughout.

A result that the library uses but does not prove is never an axiom.
It appears as a named hypothesis of each theorem that needs it, so the type of a theorem shows everything it assumes.

## How the library was produced

I directed the formalization, selected the results, and set the proof standard.
AI coding agents from Anthropic and OpenAI wrote the Lean code.
The development process included separate agent reviews comparing formal statements with their sources.
The release audit checks the axioms used by the libraries and their examples, including private and generated declarations.

Lean checks proofs against their formal statements.
The accuracy of the translation from each mathematical source is a separate judgment.
The result map and accompanying notes document the scope of the formalizations and their departures from the published statements.

## Citation and license

Citation metadata is in [CITATION.cff](CITATION.cff).
The license for version `0.3.0` is [Apache-2.0](LICENSE); see also [CREDITS.md](CREDITS.md).
