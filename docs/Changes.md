# Upgrading to 0.2.0

The public entry point is still `import EmpiricalProcess`. The Lean and Mathlib pins
are unchanged. This release makes breaking changes to theorem names, arguments and
conclusions. The generic names describe the strongest supported statements in the
families below. Proofs that use an old constant in a rewrite can require changes
even if the theorem name is the same.

## Conditional convergence

All names in this section are in `EmpiricalProcess`. Look for
`condWeakConvOuterProb_of_` followed by the determining test. The common criterion
lives in [ConditionalCriteria](../EmpiricalProcess/Weak/ConditionalCriteria.lean).
The [Euclidean applications](../EmpiricalProcess/Weak/ConditionalCriteriaEuclidean.lean)
use the same proof for countable families.

| 0.1.0 suffix after `condWeakConvOuterProb_of_` | 0.2.0 suffix | Change at the call site |
| --- | --- | --- |
| `tendstoOuterProb_functionals`, `tendstoOuterProb_functionals_of_ae` | `tests` | Supply the predicate on laws, the tests, their convergence, the vanishing exceptional measure and the deterministic implication. Include probability normalization in the predicate when needed. |
| `tendstoOuterProb_distribFun` | `distribFun` | Omit the kernel measurability proof. |
| `tendstoOuterProb_condExp_distribFun` | `condExp_distribFun` | Start with the almost everywhere identification of the CDF and conditional expectation. |
| `tendstoOuterProb_mgf` | `mgf` | Start with the neighborhood of zero. Retain integrability under the limit. |
| `tendstoOuterProb_charFun` | `charFun` | Retain kernel measurability for joint integration. This criterion uses sequences on a finite measure space. |
| `tendstoOuterProb_laplace`, `tendstoOuterProb_laplace_of_integrable` | `laplace`, `laplace_of_integrable` | Omit the kernel measurability proof. Use the second when limit support must be derived. |

The CDF, MGF and Laplace results allow arbitrary filters. The support argument uses
`le_of_tendstoOuterProb_const_of_ae_le` and
`measure_compl_nonnegOrthant_eq_zero_of_tendstoOuterProb_laplace`. Both allow
arbitrary nontrivial filters and require a nonzero measure.
`condWeakConvOuterProb_of_expNegPos` takes bounded transforms at integer frequencies.
It requires exact orthant support outside events of vanishing outer measure and
orthant support of the limiting law.

The module overview in `Weak.ConditionalWeakConvergence` uses the 0.1.0
names for the reductions. Use `condWeakConvOuterProb_of_tests` and
`condWeakConvOuterProb_of_laplace_of_integrable` for the corresponding results.

For instance, with `h` giving CDF convergence at continuity points, a call becomes

```lean
exact condWeakConvOuterProb_of_distribFun h
```

For a measurable Lipschitz statistic, `h.map` takes the Lipschitz and measurability proofs.
For a measurable statistic continuous almost everywhere under the limit, use
`h.map_of_ae_continuousAt` with an image limit concentrated on a separable set.
See [Studentization](../Examples/Studentization.lean).

## Likelihood bounds

The following names are in `EmpiricalProcess.MaximumLikelihood`.
[LogBracketing](../EmpiricalProcess/Statistics/MaximumLikelihood/LogBracketing.lean)
contains the mixture comparisons and entropy transfer.
[Peeling](../EmpiricalProcess/Statistics/MaximumLikelihood/Peeling.lean)
uses them in the finite-sample bound. Hellinger squares are unhalved. The
center of the mixture is the true density and the Hellinger widths use
the original endpoints.

| Declaration | 0.1.0 | 0.2.0 |
| --- | --- | --- |
| `mul_bernsteinKernel_log_ratio_le`, `bernsteinFunSq_mixLog_sub_le` | Coefficient 6 | Coefficient 2 |
| `bernsteinFun_mixLog_sub_le` | Width factor √6 | Width factor √2 |
| `bernsteinFunSq_mixLog_le`, `bernsteinFun_mixLog_le` | Coefficients 9 and 3, with a proof of candidate measurability | Coefficients 2 and √2. Pass the candidate itself after the baseline measurability proof. |
| `bracketingNumber_mixLogClass_le` | Radius 3ε, with a proof of ε > 0 | Radius √2 ε. Pass ε explicitly. |
| `bBracketingIntegral_mixLogClass_le` | Factor 3 on the radius and integral | Factor √2 on both |
| `measure_annulus_empProcSup_le`, `measure_hdist_gt_le` | 7680(u + u²) | 2560√2 u + 1280u² |

Direct imports for these comparisons and `hBracketingIntegral_mul_le` now use
`EmpiricalProcess.Statistics.MaximumLikelihood.LogBracketing`.

The two radius changes affect the left-hand side as well as the bound. Update
the scale supplied to any subsequent maximal inequality. The ordered helper
`mul_bernsteinKernel_log_ratio_le_of_le` is subsumed by
`mul_bernsteinKernel_log_ratio_le`. Use `hu : 0 ≤ u` as the last argument and
`sq_sub_comm` for reversed endpoints.

### Choosing a rate theorem

| Approximation information | Entry point |
| --- | --- |
| Forward KL of order aₙ² | `outerBigO_hdist_of_klDiv` |
| First log tail and absolute continuity | `outerBigO_hdist_of_firstLogTail` |
| Truncated weak-law condition, including some infinite-KL cases | `outerBigO_hdist_of_weakLawTruncation` |
| Sample criterion lower bound on a good event | `outerBigO_hdist_of_comparator` |

The first-log-tail and truncation forms also require h(p₀,pₙ) ≤ D aₙ eventually.
The KL form derives that bound. These statements retain the complexity and
rate balance assumptions. In 0.1.0 the first-log-tail and truncation forms
ended in `_firstMoment` and `_weakLaw`. Replace these with `_of_firstLogTail`
and `_of_weakLawTruncation`, including in the `outerBigO_hdist_sieveMLE`
family before any further suffix. Use `weakLawTruncation_of_firstLogTail`
for the old `weakLawTruncation_of_firstMoment`.

`logTailAt c` and `WeakLawTruncationAt c` define the general cutoff.
`extTail` and `WeakLawTruncation` specialize those definitions to 4.
Use `weakLawTruncationAt_iff` with the Hellinger approximation to change between
fixed cutoffs above one. The truncation threshold can change in this argument.

### Hellinger comparisons

The new [geometry](../EmpiricalProcess/Statistics/MaximumLikelihood/HellingerGeometry.lean)
and [likelihood-ratio comparisons](../EmpiricalProcess/Statistics/MaximumLikelihood/HellingerComparisons.lean)
use the forward direction P ≪ Q. `hellingerSq` works on pairs of measures,
including mutually singular laws. The extended `bernsteinSq`, `tailPower` and
`tailLogMoment` take value ∞ when this absolute continuity fails.
`bernsteinSq_eq_bernsteinFunSq` identifies the ordinary functional on the
absolutely continuous branch. Search `uniformHellingerBound_` for family
equivalences. The power tail supplies a class radius in
`outerLIntegral_logLikelihoodRatio_le`. The class still needs a bracketing
integral for the actual functions.

## Brackets, sampling and estimation

- The generic bracketing lemmas `bracketingIntegral_mul_le` and
  `bracketingIntegral_le_of_bracketingNumber_le` moved from
  `EmpiricalProcess.MaximumLikelihood` to `EmpiricalProcess`.
  [Transport](../EmpiricalProcess/Bracketing/Transport.lean) handles different
  domains, preordered ranges, endpoint conditions and width functions.
- Under `EmpiricalProcess.CubeRoot`, replace
  `eventually_outerLIntegral_prodIncr_le_of_uniformEntropy` with
  `eventually_outerLIntegral_prodIncr_le_of_productEntropy` for the same input.
  The `_of_incrementEntropy` version derives this bound from a single class.
- For several independent samples, [Simulation](../Examples/Simulation.lean)
  uses separately centered scores and permits a zero limit for a weight.
  For overlapping data use `outerLIntegral_weighted_empProc_le` to bound
  the supremum. Such dependence changes the covariance calculation.
- `outerLIntegral_arrayProcSup_le_bernstein` bounds **unnormalized** centered
  sums. Include deterministic weights in the functions. In contrast, each
  group in `outerLIntegral_weighted_empProc_le` is already normalized by
  the square root of its own sample size.
- `tendsto_outerLIntegral_empProcSup_localLinearError` allows different scales
  and sample sizes. `DoubleML.tendsto_measure_pooled_folds` controls centered
  errors under observation weighting. Bias terms need separate control.
- `MEstimators.boundedOuterProb_power_margin` uses global drift of order p
  and a power modulus. `MEstimators.tendsto_infDist_argmax` controls a
  selection’s distance to a nonempty set. It gives no inner approximation
  of the full set.
