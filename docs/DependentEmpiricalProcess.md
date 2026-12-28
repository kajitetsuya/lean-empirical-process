# Empirical processes for dependent data (`DependentEmpiricalProcess`)

Uniform laws of large numbers, Donsker theorems, sequential empirical processes, and the block bootstrap for sequences and
triangular arrays that are absolutely regular (`β`-mixing) or strongly mixing (`α`-mixing). The starting points are Doukhan,
Massart, and Rio (1995), Andrews and Pollard (1994), Arcones and Yu (1994), Nobel and Dembo (1993), and Rio (2017),
*Asymptotic Theory of Weakly Dependent Random Processes*, Chapters 5, 7, and 8. The aim is general results for later use, not
a formalization of these texts.

The library joins `EmpiricalProcess`, from which it takes outer expectations, weak convergence in `ℓ^∞(F)`, bracketing
numbers, and Glivenko–Cantelli classes, and `StrongMixing`, from which it takes the inequalities and the central limit
theorem for finitely many functions.

## Conventions

- `IsAbsolutelyRegular μ 𝒢 ℱ X b` and `IsStronglyMixing μ 𝒢 ℱ X a` describe a sequence `X 0, X 1, …`. The past up to time `t`
  is `𝒢 t`, the future from time `t` on is `ℱ t`, and the coefficients at lag `k` are at most `b k` or `a k`. The σ-algebras
  can be larger than those of `X`, so one condition on a driving process serves for functions of it.
- `b` is the total variation distance `sup |P E - Q E|` between a joint distribution and the product of its marginals, so
  it lies in `[0, 1]`. `a` is Rosenblatt's coefficient, and absolute regularity with `b` implies strong mixing with `b / 2`.
- Classes of functions can be uncountable, and no measurability of suprema is assumed. Almost sure statements give
  measurable majorants that tend to zero.
- The Donsker theorems give a tight limit in `ℓ^∞(F)` whose finite-dimensional distributions are normal, with the long-run
  covariances `∑ₖ Cov(f (X 0), g (X k))` over all integers `k`. Most need only that the pairs `(X s, X (s + k))` have the same
  distribution for all `s` (`IsPairwiseStationary`). The theorems that use the mixing measure need strict stationarity
  (`IsStationary`), and are marked in the table.

## Results

The uniform laws for all Glivenko–Cantelli classes, and the Donsker theorems that are marked with a star, need observations
in a standard Borel space, for the coupling. The other results hold in every measurable space.

Uniform laws of large numbers:

| Class of functions | Observations | Conclusion | Main theorem | File |
|---|---|---|---|---|
| Finite `L₁(P)` bracketing numbers | any sequence with a pointwise law of large numbers and limit `P` | almost sure, or in probability | `exists_majorant_ae_tendsto_of_l1Bracketing`, `exists_majorant_tendsto_measure_of_l1Bracketing` | `UniformLaw` |
| Finite `L₁(P)` bracketing numbers | stationary, and ergodic or strongly mixing at any rate | almost sure | `exists_majorant_ae_tendsto_of_ergodic`, `exists_majorant_ae_tendsto_of_isStronglyMixing` | `UniformLaw`, `StationaryUniformLaw` |
| Every Glivenko–Cantelli class for independent observations | absolutely regular at any rate, with equal marginal distributions | in outer mean | `tendsto_outerLIntegral_empiricalSup_of_isAbsolutelyRegular` | `MixingUniformLaw` |
| Every Glivenko–Cantelli class for independent observations | stationary and absolutely regular at any rate | almost sure | `exists_majorant_ae_tendsto_of_isAbsolutelyRegular` | `StationaryUniformLaw` |

Donsker theorems:

| Class of functions | Observations | Main theorem | File |
|---|---|---|---|
| Finite bracketing integral for the norm of Doukhan, Massart, and Rio | absolutely regular | `exists_weakConv_empProcLInfOf_of_isAbsolutelyRegular` | `BracketingDonsker` |
| Finite `L_p` bracketing integral, `p > 2` | absolutely regular, `∑ₖ k ^ (2 / (p - 2)) b k < ∞` | `exists_weakConv_empProcLInfOf_of_eLpNorm_brackets` | `MomentBrackets` |
| Uniformly bounded, polynomial `L₁` bracketing numbers | absolutely regular, `∑ₖ k ^ r b k < ∞` for some `r > 0` | `exists_weakConv_empProcLInfOf_of_polynomial_brackets` | `MomentBrackets` |
| Uniformly bounded, a sum condition on the `L_ℓ` bracketing numbers | strongly mixing, polynomial rates that depend on the class | `exists_weakConv_empProcLInfOf_of_isStronglyMixing`, and `…_polynomial` | `MomentDonsker` |
| Any, with bracketing numbers that match a moment inequality | any dependence, given that inequality and the finite-dimensional limits | `exists_weakConv_empProcLInfOf_of_moment` | `MomentDonsker` |
| Multivariate distribution functions, and orthants of finitely many measurable functions | strongly mixing, `a k ≤ c k ^ (-α)` with `α > 1` | `exists_weakConv_empProcLInfOf_Iic`, `…_Iic_pi`, `…_orthant` | `DistributionFunction` |
| Multivariate distribution functions, and orthants of finitely many measurable functions | ★ absolutely regular, `∑ₖ b k < ∞` | `exists_weakConv_empProcLInfOf_Iic_of_isAbsolutelyRegular`, `…_Iic_pi_…`, `…_orthant_…` | `MixingDistributionFunction` |
| VC classes of sets, and uniformly bounded VC subgraph classes | ★ absolutely regular, `∑ₖ b k < ∞` | `exists_weakConv_empProcLInfOf_of_isVCClass`, `…_of_isVCSubgraph_of_bounded` | `EntropyDonsker` |
| VC subgraph classes with an envelope in `L_p`, `p > 2` | ★ absolutely regular, `∑ₖ k ^ s b k < ∞` for some `s > 2 / (p - 2)` | `exists_weakConv_empProcLInfOf_of_isVCSubgraph` | `EntropyDonsker` |
| Uniform entropy in `L₁`, with the same two kinds of envelope | ★ absolutely regular, as in the two rows above | `exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy_of_bounded`, `…_of_memLp` | `EntropyDonsker` |
| Uniform entropy in `L₁`, an envelope `F` with `∑ᵢ 2 ^ i √Q(F > 2 ^ i) < ∞`, and a finite norm of Doukhan, Massart, and Rio for each function | ★ absolutely regular, `∑ₖ b k < ∞` | `exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy` | `EntropyDonsker` |
| Uniformly bounded, `∫₀¹ √((1 + log N(ε)) / ε) dε < ∞` for the bracketing numbers in `L₁(Q)`, where `Q` is the mixing measure | ★ absolutely regular, `∑ₖ b k < ∞` | `exists_weakConv_empProcLInfOf_of_lintegral_bracketing_mixingMeasure`, and `…_of_bracketing_mixingMeasure` with a sum | `MixingBracketing` |
| The same, where `Q` comes from a copy of the sequence that is independent of the past | ★ absolutely regular, `∑ₖ b k < ∞` | `exists_weakConv_empProcLInfOf_of_lintegral_bracketing_independentCopyMeasure` | `IndependentCopy` |

The star marks theorems for strictly stationary sequences in a standard Borel space. Their proofs share one maximal
inequality. The mixing measure `Q` is one finite measure, the distribution of the observations plus one measure for each lag,
and it bounds the variances of the sums of all bounded functions at the same time. The chaining halves the block length at
every step: independent blocks of length `2 ^ j` are compared with blocks of half that length, and the coupling of two
neighboring blocks costs an integral under `Q`, not a term for each function. So the approximations are in `L₁(Q)`, and
summable coefficients are enough. The uniform entropy condition is `∑ⱼ √(log N j / 2 ^ j) < ∞`, where `N j` is the number of
cells of diameter `2 ^ (-j) ∫ F dR` in `L₁(R)`, for every finite measure `R` (`HasUniformL1Entropy`). The classes with uniform
entropy are pointwise measurable (`IsPointwiseMeasurable`). The bracketing theorem needs no such condition. The chaining uses
only that later blocks can be coupled with independent copies at a cost that measures for the lags bound
(`HasBlockCoupling`), so other measures than `Q` are possible.

For independent observations `Q` is their distribution, and the condition on the tail of the envelope is slightly stronger
than square integrability.

Every Donsker theorem here for mixing sequences also gives asymptotic equicontinuity over the pairs with `‖f - g‖ < δ`, the
form that Z- and M-estimators need (file `Equicontinuity`). The norm is that of Doukhan, Massart, and Rio
(`exists_eventually_measure_empProc_sub_le_of_betaNorm`), or the `L₂` norm if the class is uniformly bounded and the
coefficients are summable (`exists_eventually_measure_empProc_sub_le_of_bounded`). The second conclusion is the hypothesis of
`EmpiricalProcess.tendsto_measure_empProc_sub_of_dev`.

Triangular arrays and the sequential empirical process `(s, f) ↦ n ^ (-1/2) ∑_{i < ⌊n s⌋} (f (X i) - E f (X i))` on
`[0, 1] × F`:

| Process | Assumptions | Main theorem | File |
|---|---|---|---|
| Sequential, one sequence | strictly stationary and strongly mixing with summable coefficients, pointwise measurable class, envelope condition of Doukhan, Massart, and Rio, any Donsker theorem for the class | `exists_weakConv_seqEmpProcLInfOf` | `SequentialDonsker` |
| Centered partial sums, for tests of a structural break | the same | `exists_weakConv_cusumLInf_seqEmpProcLInfOf` | `ChangePoint` |
| Sequential, triangular array | rows strictly stationary and absolutely regular, finite bracketing integral for the norm of Doukhan, Massart, and Rio | `exists_weakConv_seqProcLInf_of_betaBracketing` | `ArrayDonsker` |
| At the end of the row, triangular array | the same with pairwise stationary rows, and without pointwise measurability | `exists_weakConv_arrayProcLInf_of_betaBracketing` | `ArrayDonsker` |
| Sequential, triangular array | rows strictly stationary and strongly mixing, small oscillation, uniformly over the sample sizes up to that of the row | `exists_weakConv_seqProcLInf` | `SequentialProcess` |

The rows of an array share one mixing rate, can have different distributions, and live on different probability spaces. Each
row is an infinite sequence, and stationarity and mixing are assumed for all of it, although only the first `N n` variables
matter. The covariances converge at each lag, and the envelope satisfies the condition of Doukhan, Massart, and Rio uniformly
over the rows, with a common summable bound (`IsUniformEnvelope`). The limits are tight and normal. The covariance is
`min s t` times the long-run covariance for the sequential process, and `min s t - s t` times it for the centered partial sums. The
first two rows of the table need no entropy condition, only a Donsker theorem for the class. So they extend the theorems
above to the sequential process, if the sequence is strictly stationary, the class is pointwise measurable, and the envelope
satisfies the condition. For independent observations, the sequential theorem is in `EmpiricalProcess`
(`Donsker.SequentialDonsker`).

Block bootstrap. Blocks of `ℓ n` consecutive observations are drawn independently from the blocks that start at given times:

| Result | Assumptions | Main theorem | File |
|---|---|---|---|
| Consistency in general, with the Donsker theorem | strictly stationary, strongly mixing with summable coefficients, the same envelope condition, small oscillation of the class over finite sets of times | `exists_weakConv_and_isBlockBootstrapConsistent` | `BlockBootstrap` |
| Finite bracketing integral for the norm of Doukhan, Massart, and Rio | strictly stationary, absolutely regular, `∑ₖ b k < ∞` | `…_of_betaBracketing` | `BlockBootstrapCases` |
| Multivariate distribution functions, and orthants of finitely many measurable functions | strictly stationary, strongly mixing, `a k ≤ c k ^ (-α)` with `α > 1` | `…_Iic_pi`, `…_orthant` | `BlockBootstrapCases` |
| ★ Uniformly bounded: VC classes of sets, VC subgraph classes, uniform entropy in `L₁`, and brackets in `L₁(Q)` | strictly stationary, absolutely regular, `∑ₖ b k < ∞` | `…_of_isVCClass`, `…_of_isVCSubgraph_of_bounded`, `…_of_hasUniformL1Entropy_of_bounded`, `…_of_bracketing_mixingMeasure` | `MixingBlockBootstrap` |
| ★ VC subgraph classes, and uniform entropy in `L₁`, with an envelope in `L_p`, `p > 2` | strictly stationary, absolutely regular, `∑ₖ k ^ s b k < ∞` for some `s > 2 / (p - 2)` | `…_of_isVCSubgraph`, `…_of_hasUniformL1Entropy_of_memLp` | `MixingBlockBootstrap` |
| Moving blocks, and nonoverlapping blocks | any of the above, `ℓ n → ∞`, `ℓ n / n → 0` | `IsBlockBootstrapConsistent.moving`, `….nonoverlapping` | `BlockBootstrapCases` |
| Critical values, and the level of tests | any bootstrap and any process with the same tight normal limit, not degenerate at zero for the level | `tendstoOuterProb_upperQuantile_norm`, `tendsto_measure_upperQuantile_norm_lt` | `BootstrapBands` |
| Uniform confidence bands | the same, and moving blocks for orthants and distribution functions | `tendsto_measure_not_forall_abs_average_sub_le`, `tendsto_measure_not_forall_moving_Iic_pi` | `BootstrapBands` |
| Consistency for the sequential empirical process | as in the first row, with a pointwise measurable class | `exists_weakConv_and_isSequentialBlockBootstrapConsistent` | `SequentialBlockBootstrap` |
| Level of the bootstrap test for a structural break | the same, and one function with a positive long-run variance. Any blocks in the first theorem, nonoverlapping blocks in `…_nonoverlapping`, and moving blocks in the others | `tendsto_measure_upperQuantile_lt_cusum_of_blocks`, `…_of_hasSmallOscillation`, `…_nonoverlapping`, `…_of_isVCSubgraph`, `…_of_isVCClass`, `…_orthant`, `…_Iic` | `BreakTestBootstrap` |

Consistency means that the law of the bootstrap process given the data converges to the limit of the empirical process in the
bounded Lipschitz distance, in outer probability (`CondWeakConvOuterProb`). The length `ℓ` and the number `k` of the blocks
tend to infinity, and neither is tied to the mixing rate. The starting points are arbitrary, as long as no window of length `ℓ`
holds more than a bounded multiple of `M / k` of the `M` starting points. For moving blocks in a sample of size `n`, this means
that `k` is at most of the order of `n / ℓ`.

The proof couples nothing. The drawn blocks are divided into layers of disjoint blocks, and the mean number of blocks in the
later layers decreases geometrically. Each layer is a finite set of times, so the oscillation of the bootstrap process is
controlled by the oscillation of sums over arbitrary finite sets of times (`HasSmallOscillation`). A Donsker theorem alone
does not give that: the example `BlockBootstrapFailure` has a class whose empirical process converges while the block
bootstrap fails. A bracketing condition does, because a subsequence is mixing at least as fast. Uniform entropy and VC
conditions do as well, although a subsequence of a stationary sequence need not be stationary. The chaining uses stationarity
only to compare each block with independent copies at a cost that one measure for each lag bounds. For observations at the
times `t 0 < t 1 < …`, the measures of the whole sequence serve, because two members of the subsequence are at least as far
apart as their positions (`MixingSmallOscillation`).

The sequential bootstrap process adds the drawn blocks one after the other. At the time `t` it is the sum over the first
`⌊k t⌋` of `k` blocks, so it jumps at the ends of the blocks. Its consistency needs no condition beyond those for the empirical
process and for the limit theorem. Given the data the draws are independent and centered, so Doob's maximal inequality bounds
the oscillation at all times by the oscillation at the end (`ResampledMaximal`). The statistic for a structural break is
`max_{m ≤ n} sup_f n ^ (-1/2) |∑_{i < m} f (X i) - (m / n) ∑_{i < n} f (X i)|`. Its limit depends on the long-run covariances,
so there are no tables of critical values. The test compares it with the upper quantile of the same statistic of the drawn
blocks (`blockBootCusumLaw`), and rejects a true hypothesis of no break with probability tending to `α`.
This is an asymptotic statement. In a small simulation with an autoregression with coefficient 0.5, the test of nominal level 0.10
rejected in 19 percent of the samples of size 1000, and in 15 percent of those of size 4000.

For `m`-dependent stationary sequences of real variables, `EmpiricalProcess.exists_weakConv_empProcLInfOf_of_mDep` covers all
classes of bounded functions with the `L₂` Donsker property, without bracketing. The theorems here do not contain it. The
moving block bootstrap for `m`-dependent data, for weighted indicators, is in
`EmpiricalProcess.Distortion.DependentMovingBlock`.

Tools:

| Result | Main theorems | File |
|---|---|---|
| Absolute regularity, and conditions for it: finite partitions, uniform (`φ`-) mixing, and couplings | `AbsolutelyRegularLE`, `UniformMixingLE.absolutelyRegularLE`, `absolutelyRegularLE_of_coupling` | `AbsoluteRegularity`, `SufficientConditions` |
| Berbee's coupling, for one variable and for a sequence | `exists_maximalCoupling`, `exists_coupling_sequence` | `MaximalCoupling`, `CouplingSequence` |
| Maximal inequality for finitely many sums | `lintegral_iSup_sum_le_of_absolutelyRegular` | `FiniteMaximal` |
| Maximal inequality with bracketing, without stationarity | `exists_cells_majorant` | `Chain`, `BracketingMaximal` |
| Weak convergence of empirical processes under arbitrary dependence | `exists_weakConv_empProcLInfOf` | `EmpiricalConvergence` |
| Uniform ergodic theorem: convergence in outer mean implies almost sure convergence | `exists_majorant_ae_tendsto_of_ergodic_of_mean` | `BlockSup`, `MixingUniformLaw` |
| Strongly mixing stationary sequences are ergodic | `IsStronglyMixing.ergodic_pathShift` | `StationaryUniformLaw` |
| Tail inequality for bounded functions, and Rio's maximal inequality over disjoint sets | `exists_measure_le_abs_centeredSum_le`, `measure_exists_le_abs_centeredSum_le_of_signs` | `BoundedTail`, `DisjointMaximal` |
| Dyadic partitions of the line for distributions with atoms | `cell`, `below` | `DyadicCells` |
| The mixing measure of a stationary sequence, its mass, and its tails | `mixingMeasure`, `mixingMeasure_univ_le`, `summable_two_pow_mul_sqrt_mixingMeasure` | `MixingMeasure`, `MixingTail` |
| Variances of partial sums of a bounded function, by the mixing measure, or by the measures of any coupling | `integral_sum_sub_sq_le_mixingMeasure`, `integral_sum_sub_sq_le_lagSum` | `MixingMeasure`, `CouplingMeasure` |
| Maximal inequality by chaining along the block length | `exists_lintegral_iSup_sum_range_le` | `NestedCoupling`, `OneScale`, `BlockChaining`, `ChainingLevels`, `MixingMaximal` |
| Small oscillation with constants that do not depend on the class | `exists_forall_lintegral_iSup_centeredSum_sub_center_le` | `MixingEquicontinuity` |
| Ottaviani's inequality under strong mixing | `measure_exists_lt_abs_sum_range_le` | `OttavianiMixing` |
| Limits of partial sums at several times, for triangular arrays | `tendstoInDistribution_partialSums` | `SequentialFidi` |
| Central limit theorem for resampling from a finite population, with a bound for a random population | `tendsto_resampledMeanLaw`, `exists_forall_dBL_resampledMeanLaw_le` | `ResampledMean` |
| Weak law of large numbers for functions of blocks with quadratic growth | `tendsto_integral_abs_average_sub` | `BlockAverages` |
| Weak law of large numbers for functions of blocks of a mixing sequence, in mean and in probability | `tendsto_integral_abs_average_blockVec_sub`, `tendsto_measure_lt_average_blockVec_sub` | `BlockFidi` |
| Functional central limit theorem for resampling from a finite population, with a bound for a random population | `tendsto_dBL_seqResampledMeanLaw`, `exists_forall_dBL_seqResampledMeanLaw_le` | `SequentialResampling` |
| Doob's maximal inequality for resampling, and the error of finite partitions at all times | `sum_ite_exists_le_sum`, `integral_min_norm_sub_pullback_seqResampledMeanLaw_le` | `ResampledMaximal` |
| Small oscillation over arbitrary finite sets of times under entropy conditions | `hasSmallOscillation_of_forall_majorant` | `MixingSmallOscillation` |
| Oscillation of resampled blocks | `exists_majorant_average_blocks` | `BlockResampling` |

## What differs from the sources

- Doukhan, Massart, and Rio (1995) assume strict stationarity. The maximal inequality here needs none, and the Donsker
  theorem needs pairwise stationarity.
- Andrews and Pollard (1994) use `L₂` brackets, uniformly bounded functions, and moments of even integer order. Here the
  brackets are in any `L_ℓ` with `1 ≤ ℓ < 2 s`, where `s` comes from the mixing condition, and the order `p ≥ 2` is real. By a
  calculation on paper, the case `ℓ = 2` contains their Theorem 2.2 for pairwise stationary sequences. They also allow
  triangular arrays and observations with different distributions, which the theorem here does not. For arrays, the bracketing
  theorems under absolute regularity are in `ArrayDonsker`.
- The blockwise bootstrap is due to Künsch (1989). For empirical distribution functions, the closest earlier results are
  those of Bühlmann (1994), almost surely and in any dimension, with a condition on the rate of the block length, and of
  Naik-Nimbalkar and Rajarshi (1994). For general classes, Bühlmann (1995) proves its consistency almost surely for
  `β`-mixing sequences and classes with bracketing, under exponentially decreasing coefficients and a moment condition on the
  envelope, and Radulović (1996) proves it in probability for `β`-mixing sequences and VC subgraph classes. Here consistency
  is in probability, the bracketing theorem needs only `∑ₖ b k < ∞` and the envelope condition of the Donsker theorem, and VC
  subgraph classes are covered under the conditions of their Donsker theorems, without a condition that ties the block length
  to the mixing rate or to the envelope. This comparison rests on abstracts and summaries, and on the title alone for
  Naik-Nimbalkar and Rajarshi. The proofs here do not follow these papers.
- Bootstrap tests for structural breaks. Bücher and Kojadinovic (arXiv 1306.3930) prove a central limit theorem for multipliers
  for the sequential empirical process of `d`-variate distribution functions, for strongly mixing coefficients of order
  `k ^ (-a)`, `a > 3 + 3 d / 2`, and continuous distributions. Here the blocks are drawn instead, `a > 1` is enough in every
  dimension, atoms are allowed, and the class can be general. Sharipov, Tewes, and Wendler (arXiv 1412.0446) prove consistency
  of a sequential block bootstrap in Hilbert spaces, almost surely, with nonoverlapping blocks, for sequences that are near epoch
  dependent on an absolutely regular one, and apply it to a Cramér–von Mises statistic for a change in the distribution
  function. Such sequences need not be mixing, but their conditions on the rates are stronger, and strongly mixing sequences
  are not covered in general. The supremum over a class is not covered by a Hilbert norm, and their process also moves inside
  the blocks. Both papers were read only in part. Inoue (2001), "Testing for Distributional Change in Time Series", Econometric
  Theory 17, 156–187, is closer to the theorems for distribution functions here. Only its abstract was seen, so its conditions
  are not compared.
- Rio (2017), Theorems 7.2 and 7.3, assume strict stationarity and continuous marginal distribution functions. Here the
  marginal distributions can have atoms, the observations can take values in any measurable space, and pairwise
  stationarity is enough. As in the book, `α > 1` suffices in every dimension.
- Rio (2017), Theorem 8.3, takes functions with values in `[0, 1]` in a Polish space. Here the functions are uniformly
  bounded, and the space is standard Borel. Rio defines `Q` by a copy of the sequence that is independent of the past, and
  measures the event that the variables at lag `k` differ. File `IndependentCopy` has the theorem for this `Q`, with the copy
  as a hypothesis, because `Q` depends on its choice. The mixing measure does not depend on such a choice. Lag `k` contributes
  the total variation of the difference between the joint distribution of the past and the whole future from lag `k` on, and
  the product of their distributions, as a measure of the variable at lag `k`. It can be larger than Rio's measure.
- In Rio (2017), Corollary 8.2, the distributions have no atoms. Here they can have atoms. The condition `∑ₖ b k < ∞` is the
  same.
- Arcones and Yu (1994) assume `k ^ (p / (p - 2)) (log k) ^ (2 (p - 1) / (p - 2)) b k → 0` for VC subgraph classes with an
  envelope in `L_p`. Here the condition is `∑ₖ k ^ s b k < ∞` for some `s > 2 / (p - 2)`, which is slightly stronger near the
  boundary, where only logarithmic factors differ. For polynomial rates `b k = O(k ^ (-r))` both conditions hold if
  `r > p / (p - 2)`. For uniformly bounded classes they assume `b k = O(k ^ (-r))` with `r > 1`, and here `∑ₖ b k < ∞` is enough.
- Arcones and Yu assume that the class is permissible, or image admissible Suslin. Pointwise measurability is stronger, and
  excludes some simple VC classes, such as the singletons on the line. Orthants are covered.
- The entropy condition for general classes, with cells or with brackets, is in `L₁`, not in `L₂`. This makes no difference
  for VC classes, but it does for classes of smooth functions. If the logarithms of the numbers grow like `ε ^ (-w)` in both
  norms, then the condition here needs `w < 1`, and the condition in `L₂` needs `w < 2`. Rio (2017) also says that Theorem 8.3
  is not meant for such classes. For them, use the theorem of Doukhan, Massart, and Rio (`BracketingDonsker`,
  `MomentBrackets`).
  Rio (1998) has a theorem under summable coefficients with uniform entropy in `L₂` and an additional logarithmic factor,
  which is not formalized.
- The uniform law for Glivenko–Cantelli classes has no measurability condition on the class. Nobel and Dembo consider
  permissible classes. An integrable envelope is not assumed, because it follows from the Glivenko–Cantelli property.
- Asymptotic equicontinuity is stated with finite partitions of the class instead of a semimetric.
- Constants are not optimized, and are often larger than in the sources.

## Not covered

- Rio (2017), Theorem 8.1 (balls of smooth functions under summable strong mixing coefficients).
- The uniform law for Vapnik–Chervonenkis classes under ergodicity alone (Adams and Nobel 2010).
- Unbounded classes with brackets in `L₁(Q)`, and uniform entropy in `L₂` (Rio 1998).
- Triangular arrays under strong mixing alone, or with uniform entropy, with a ready condition on the class. The general
  theorem `exists_weakConv_seqProcLInf` takes small oscillation as a hypothesis.
- Almost sure consistency of the block bootstrap, blocks of random length (the stationary bootstrap), blocks that wrap around
  the end of the sample, the bootstrap of triangular arrays, and multiplier methods.
- The behavior of tests for a structural break under alternatives, and a sequential bootstrap process that moves inside the
  blocks.
- Rates in the uniform laws, and approximation by Gaussian processes on the same probability space.
- Bounds on the coefficients for Markov chains in general. `SufficientConditions` has the general tools, and the example
  below is one chain.

## Examples (`DependentEmpiricalProcessExamples`)

- `IndependentSequence`: independent variables, with coefficients that are zero from lag `1` on, and the uniform confidence
  band and the test for a break from the moving block bootstrap, whose hypotheses hold as soon as the distribution function takes a value strictly
  between `0` and `1`.
- `BlockBootstrapFailure`: a stationary sequence with coefficients that are zero from lag `2` on, and a uniformly bounded class
  whose empirical process tends to zero, while the block bootstrap is not consistent. So small oscillation over finite sets of
  times cannot be dropped from the general theorem.
- `RenewalChain`: the stationary Markov chain of `StrongMixingExamples` that keeps its value with probability `ρ < 1`. It is
  absolutely regular with coefficients at most `2 ρ ^ k`. The empirical distribution function converges uniformly, almost
  surely, and the Donsker theorem holds, with equicontinuity in `L₂`. The Donsker theorem also holds over every VC class. The
  process for tests of a structural break converges, and the moving block bootstrap gives uniform confidence bands for the
  distribution function and critical values for these tests, also with a VC class of sets.
- `TwoStateChain`: a chain with two states, for which the long-run variance is computed (`3 / 4` for the indicator of one state,
  instead of `1 / 4` for independent draws). So the level of the test for a break is proved with no hypothesis left.
