# EmpiricalProcess

A Lean 4 library for empirical process theory and its statistical applications, built on [Mathlib](https://github.com/leanprover-community/mathlib4).
It formalizes selected results of Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes*, second edition (Springer, 2023), from §1.2 through §3.13 and parts of the Appendix, together with selected results from the later literature.

The library covers outer integrals and weak convergence of nonmeasurable maps, maximal inequalities and chaining, Vapnik–Chervonenkis and bracketing entropy, Glivenko–Cantelli and Donsker theorems, the bootstrap, the delta method, and M- and Z-estimators.
It has 1,338 modules and about 24,000 public theorems.
Every proof is checked by the Lean kernel, and every declaration depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Three places to start

Each entry point has a worked example under [`Examples/`](Examples) that shows which hypotheses the caller supplies.

| Result | Declaration | Example |
| --- | --- | --- |
| A pointwise separable VC-subgraph class of measurable functions with a square-integrable envelope is Donsker (Theorems 2.5.2 and 2.6.8) | `EmpiricalProcess.isDonsker_of_vc` | [`HalfLineDonsker.lean`](Examples/HalfLineDonsker.lean): the Donsker theorem for the empirical distribution function |
| The delta method for Hadamard directionally differentiable maps (Fang and Santos 2019, Theorem 2.1) | `EmpiricalProcess.HadamardDirDiff.deltaMethod_dugundji_of_isClosed` | [`DeltaMethod.lean`](Examples/DeltaMethod.lean): the limit law of `√n · max(X̄ₙ, 0)` |
| The empirical quantile process (Example 3.10.25) | `EmpiricalProcess.weakConv_empiricalQuantileProcess_marginals` | [`Quartiles.lean`](Examples/Quartiles.lean): joint limit law of the sample quartiles of a uniform sample |

The [result map](docs/Results.md) lists the principal results with their Lean names, their relationship to the source statements and their hypotheses.

## Build and verify

Install [Lean through elan](https://github.com/leanprover/elan), then clone the repository and run these commands:

```sh
git clone https://github.com/kajitetsuya/lean-empirical-process.git
cd lean-empirical-process
lake exe cache get
lake build
lake build Examples
lake env lean scripts/AxiomAudit.lean
```

The first command downloads compiled Mathlib files.
Building the library itself takes several hours.
The last command visits every declaration of the library and of the examples, private and generated ones included, and fails unless the axioms they depend on are among the three above.

The toolchain is Lean `4.35.0`, and Mathlib is pinned to commit `56a005855ea17e0b0958f73ec801ae140b0a1679` in `lake-manifest.json`.
A project that depends on this package must use the same Mathlib commit.
To depend on it, add this to the project's `lakefile.toml`:

```toml
[[require]]
name = "EmpiricalProcess"
git = "https://github.com/kajitetsuya/lean-empirical-process.git"
rev = "v0.1.0"
```

To use the library, import the root module:

```lean
import EmpiricalProcess

open EmpiricalProcess

#check @isDonsker_of_vc
#check @HadamardDirDiff.deltaMethod_dugundji_of_isClosed
#check @weakConv_empiricalQuantileProcess_marginals
```

## Scope and status

The library follows the book section by section but does not formalize every statement in it.
The development ledger tracked 214 targets.
Of these, 210 were closed under the project's coverage criteria and four were deferred.
[Deviations, corrections and open hypotheses](docs/Deviations.md) records counterexamples, qualifications and corrections to printed statements, notes on each principal result, the inputs that remain explicit hypotheses, the deferred items and the conventions used throughout.

A result that the library uses but does not prove is never an axiom.
It appears as a named hypothesis of each theorem that needs it, so the type of a theorem shows everything it assumes.

## How the library was produced

I directed the formalization, selected the results and set the proof standard.
AI coding agents from Anthropic and OpenAI wrote the Lean code.
The development process included separate agent reviews comparing formal statements with their sources.
The release audit checks the axioms used by the library and its examples, including private and generated declarations.

Lean checks proofs against their formal statements.
The accuracy of the translation from each mathematical source is a separate judgment.
The result map and accompanying notes document the scope of the formalizations and their departures from the published statements.

## Citation and license

Citation metadata is in [CITATION.cff](CITATION.cff).
Version `0.1.0` is released under [Apache-2.0](LICENSE); see also [CREDITS.md](CREDITS.md).
