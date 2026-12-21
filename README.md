# EmpiricalProcess

A Lean 4 library for empirical process theory and its statistical applications, built on [Mathlib](https://github.com/leanprover-community/mathlib4).
It formalizes selected results of Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes*, second edition (Springer, 2023), from §1.2 through §3.13 and parts of the Appendix, together with selected results from the later literature.

The library covers outer integrals and weak convergence of nonmeasurable maps, maximal inequalities and chaining, Vapnik–Chervonenkis and bracketing entropy, Glivenko–Cantelli and Donsker theorems, the bootstrap, the delta method, and M- and Z-estimators.
Version 0.2.0 adds conditional mapping, heterogeneous samples, unbounded Bernstein arrays,
and comparisons between Hellinger distance, KL divergence, and likelihood-ratio tails.

**Upgrading from 0.1.0?** See the [migration guide](docs/Changes.md) for renamed theorems,
changed arguments, and stronger conclusions under existing names.

## Find a result

The [result map](docs/Results.md) links 70 selected theorems to their Lean sources,
with their hypotheses and the scope of each formalization.
The same selection is available in [declarations.json](declarations.json).
The [source notes](docs/Deviations.md) record qualifications, corrections, and open hypotheses.

## Worked examples

| Result | Declaration | Example |
| --- | --- | --- |
| A pointwise separable VC-subgraph class of measurable functions with a square-integrable envelope is Donsker (Theorems 2.5.2 and 2.6.8) | `EmpiricalProcess.isDonsker_of_vc` | [`HalfLineDonsker.lean`](Examples/HalfLineDonsker.lean): the Donsker theorem for the empirical distribution function |
| The delta method for Hadamard directionally differentiable maps (Fang and Santos 2019, Theorem 2.1) | `EmpiricalProcess.HadamardDirDiff.deltaMethod_dugundji_of_isClosed` | [`DeltaMethod.lean`](Examples/DeltaMethod.lean): the limit law of `√n · max(X̄ₙ, 0)` |
| The empirical quantile process (Example 3.10.25) | `EmpiricalProcess.weakConv_empiricalQuantileProcess_marginals` | [`Quartiles.lean`](Examples/Quartiles.lean): joint limit law of the sample quartiles of a uniform sample |
| Conditional weak convergence under a map continuous almost everywhere under the limit | `EmpiricalProcess.CondWeakConvOuterProb.map_of_ae_continuousAt` | [Studentization](Examples/Studentization.lean) with a positive limiting scale |
| Gaussian limit for separately centered empirical vectors | `EmpiricalProcess.tendstoInDistribution_heterogeneous_empiricalVec` | [Simulation noise](Examples/Simulation.lean) with different sample sizes |
| Unhalved Hellinger distance | `EmpiricalProcess.MaximumLikelihood.hellingerFunSq_eq_hellingerSq_law` | [Two point masses](Examples/Hellinger.lean) before and after applying a constant statistic |

## Build and verify

Install [Lean through elan](https://github.com/leanprover/elan), then build a fresh clone as follows.

```sh
git clone https://github.com/kajitetsuya/lean-empirical-process.git
cd lean-empirical-process
lake exe cache get
lake build
lake build Examples
lake env lean scripts/AxiomAudit.lean
```

`lake exe cache get` downloads compiled Mathlib files in a fresh clone.
Building the library from source can take several hours.
The last command visits every declaration of the library and of the examples, private and generated ones included, and fails unless the axioms they depend on are among `propext`, `Classical.choice`, and `Quot.sound`.

The [GitHub Actions workflow](.github/workflows/build.yml) runs these checks on pull requests to `main` and can also be started manually. It downloads the Mathlib cache and builds this library from source with a six-hour job limit.

The toolchain is Lean `4.37.1`, and Mathlib is pinned to commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` in `lake-manifest.json`.
A project that depends on this package must use the same Mathlib commit.
To use the tagged release, add the following to your project’s `lakefile.toml` once the tag is available.

```toml
[[require]]
name = "EmpiricalProcess"
git = "https://github.com/kajitetsuya/lean-empirical-process.git"
rev = "v0.2.0"
```

Import the root module to use the full library.

```lean
import EmpiricalProcess

open EmpiricalProcess

#check @isDonsker_of_vc
#check @HadamardDirDiff.deltaMethod_dugundji_of_isClosed
#check @weakConv_empiricalQuantileProcess_marginals
#check @CondWeakConvOuterProb.map_of_ae_continuousAt
#check @MaximumLikelihood.outerBigO_hdist_of_klDiv
```

## Scope and status

The library follows the book section by section but does not formalize every statement in it.
The original coverage plan tracked 214 targets. Of these, 210 were closed under the project’s coverage criteria and four were deferred. The 0.2.0 extensions strengthen results within this scope.
[Deviations, corrections, and open hypotheses](docs/Deviations.md) records counterexamples, qualifications, and corrections to printed statements, notes on each principal result, the inputs that remain explicit hypotheses, the deferred items, and the conventions used throughout.

A result that the library uses but does not prove is never an axiom.
It appears as a named hypothesis of each theorem that needs it, so the type of a theorem shows everything it assumes.

## How the library was produced

I directed the formalization, selected the results, and set the proof standard.
AI coding agents from Anthropic and OpenAI wrote the Lean code.
The development process included separate agent reviews comparing formal statements with their sources.
The release audit checks the axioms used by the library and its examples, including private and generated declarations.

Lean checks proofs against their formal statements.
The accuracy of the translation from each mathematical source is a separate judgment.
The result map and accompanying notes document the scope of the formalizations and their departures from the published statements.

## Citation and license

Citation metadata is in [CITATION.cff](CITATION.cff).
The license for version `0.2.0` is [Apache-2.0](LICENSE); see also [CREDITS.md](CREDITS.md).
