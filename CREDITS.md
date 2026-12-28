# Credits

Copyright 2026 Tetsuya Kaji. The source headers identify this copyright and the Apache-2.0 license.

The library builds on [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4). The package manifest pins the Mathlib revision and the other packages that Lake fetches.

The main mathematical reference is Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes: With Applications to Statistics*, second edition, Springer (2023). The module docstrings give result-level attributions for this book and for the results taken from other books and papers.

The Hellinger geometry and likelihood-ratio modules adapt proofs by Tetsuya Kaji
from the Hellinger and NonparametricBayes libraries, distributed under Apache 2.0.
The product and data-processing results also draw on Subhashis Ghosal and Aad van der Vaart,
*Fundamentals of Nonparametric Bayesian Inference* (Cambridge University Press, 2017),
Appendix B. For the uniform comparisons see Kaji (2026),
[The Hellinger bounds on the Kullback–Leibler divergence and the Bernstein norm](https://doi.org/10.1007/s42973-026-00243-x).

The Adversarial formalization supplied the starting arguments for bracket transport,
power-law entropy bounds, local empirical remainders, and the two-population CLT.
These libraries are sources of proofs. `EmpiricalProcess` depends on Mathlib only.

`DependentEmpiricalProcess` also depends on [lean-stochastic-limit](https://github.com/kajitetsuya/lean-stochastic-limit), by the same author and under the same license.
Its principal references are P. Doukhan, P. Massart, and E. Rio, “Invariance principles for absolutely regular empirical processes”, *Annales de l’Institut Henri Poincaré, Probabilités et Statistiques* 31 (1995), 393–427, and E. Rio, *Asymptotic Theory of Weakly Dependent Random Processes*, Springer (2017).
[The page of the library](docs/DependentEmpiricalProcess.md#what-differs-from-the-sources) compares its theorems with these and other sources, and says which of them were seen only in part.
