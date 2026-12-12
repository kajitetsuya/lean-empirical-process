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

The [result map](docs/Results.md) lists the principal results with their Lean names and hypotheses.

## Build and verify

Install [Lean through elan](https://github.com/leanprover/elan), then run these commands from the package directory:

```sh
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
Of 214 results or groups of results tracked during development, 71 are proved with no hypotheses beyond the source statement (*verified*), 139 are proved in a form that differs from the source by a recorded narrowing, generalization or extra hypothesis (*proved*), and 4 are deferred.
[Deviations, corrections and open hypotheses](docs/Deviations.md) lists the corrections to printed statements, the results proved in a narrower or different form, and the inputs that remain explicit hypotheses.

A result that the library uses but does not prove is never an axiom.
It appears as a named hypothesis of each theorem that needs it, so the type of a theorem shows everything it assumes.

## How the library was produced

The Lean code was written by AI coding agents (Anthropic Claude and OpenAI models) under the direction of the author, who chose the targets, set the standard of proof and decided every change of scope.
Each result went through a drafting pass, a review pass by a separate agent that compared the Lean statement with the source, and a full build with an axiom check.

The Lean kernel guarantees that each theorem follows from its stated hypotheses.
It does not guarantee that a statement says what the book says.
The [result map](docs/Results.md) marks which principal results are proved with no hypotheses beyond the source statement; everywhere, read the Lean statement before relying on a docstring.

## Citation and license

Citation metadata is in [CITATION.cff](CITATION.cff).
Version `0.1.0` is released under [Apache-2.0](LICENSE); see also [CREDITS.md](CREDITS.md).
