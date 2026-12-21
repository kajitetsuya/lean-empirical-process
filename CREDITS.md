# Credits

Copyright 2026 Tetsuya Kaji. The source headers identify this copyright and the Apache-2.0 license.

The library builds on [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4). The package manifest pins the Mathlib revision and the other packages that Lake fetches.

The principal mathematical reference is Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes: With Applications to Statistics*, second edition, Springer (2023). The module docstrings give result-level attributions for the book and for the results taken from other publications.

The Hellinger geometry and likelihood-ratio modules adapt proofs by Tetsuya Kaji
from the Hellinger and NonparametricBayes libraries, distributed under Apache 2.0.
The product and data-processing results also draw on Subhashis Ghosal and Aad van der Vaart,
*Fundamentals of Nonparametric Bayesian Inference* (Cambridge University Press, 2017),
Appendix B. For the uniform comparisons see Kaji (2026),
[The Hellinger bounds on the Kullback–Leibler divergence and the Bernstein norm](https://doi.org/10.1007/s42973-026-00243-x).

The Adversarial formalization supplied the starting arguments for bracket transport,
power-law entropy bounds, local empirical remainders, and the two-population CLT.
These libraries are sources of proofs. Mathlib is the only direct package dependency.
