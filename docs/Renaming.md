# Renaming in 0.3.0

Version 0.3.0 gives descriptive names to declarations that were named after a theorem number, an author, or a version of a source, following Mathlib's naming conventions. No statement, definition, or proof changed. 4,321 public declarations and 452 modules have new names, and the old names are gone.

* [renamed-declarations.tsv](renamed-declarations.tsv) lists every renamed public declaration, with its full old and new name.
* [renamed-modules.tsv](renamed-modules.tsv) lists every moved file. `import EmpiricalProcess` still loads the whole library.

## What changed

* **Numbers and labels.** Names such as `prop21`, `E1`, and `cckDelta2` became names for what they stand for: `rectCLT`, `of_expMoment`, and `multiplierCouplingRate`. The docstrings still cite the numbered result in the source.
* **Namespaces.** Namespaces named after authors are now named after their subject.

| Before | Now |
| --- | --- |
| `CCKCoupling`, `CCKModuli`, and the other `CCK…` namespaces | `SupremumCoupling` |
| `BednorzLatala` | `BernoulliProcess` |
| `DelBarrioLoubes` | `EmpiricalTransport` |
| `ParkPham` | `SelectorProcess` |
| `CsikosMustafaKupavskii` | `VCUnion` |
| `EisenstatAngluin` | `CoveringDesign` |
| `HighDimCorollaries` | `HighDimFacetBootstrap` |
| `HighDimCLTProp21`, `HighDimBootstrapProp43` | `HighDimCLT`, `HighDimBootstrap` |

* **Folders.** The folder `Literature` is split by subject: `BernoulliProcess`, `SupremumCoupling`, `GaussianApproximation`, `Coupling`, `ConvexRegression`, `CubeRoot`, `EmpiricalTransport`, `Distortion`, `DoubleML`, `DirectionalDelta`, `SelectorProcess`, and `SubWeibull`. A few files went to `VC`.
* **Spelling and wording.** `centred` is now `centered`, as in Mathlib. Words that described the history of a proof, such as `source`, `paper`, `book`, and `literal`, are gone, or replaced by the mathematical difference.
* **Examples.** The library `Examples` is now `EmpiricalProcessExamples`, so that it can be loaded together with the examples of another package.

Named theorems, and the predicates `WeakConv`, `IsDonsker`, and `TendstoOuterProb`, keep their names.
