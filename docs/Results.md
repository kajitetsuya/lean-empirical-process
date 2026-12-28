# Result map

The 86 entries below give starting points for using the library. Each row links a theorem to its Lean file and summarizes the assumptions a caller must supply. Import `EmpiricalProcess` to use the listed theorems, and `DependentEmpiricalProcess` for those under [Dependent data](#dependent-data). The [machine-readable index](../declarations.json) includes its fully qualified name, file, source, and scope.

VW (2023) refers to Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes*, second edition (Springer, 2023), the main reference of the library. Parts 1 to 3 below follow the parts of this book. The later headings collect further results, most of them from other sources. [Upgrading to 0.2.0](Changes.md) explains the new statements and migration steps.

The column *Source relationship* says how the Lean statement relates to the cited statement. It records a judgment about the translation from the source, which Lean does not check. It takes one of five values.

| Source relationship | Meaning |
| --- | --- |
| Source form | The Lean statement is the cited statement, or the clause of it named in the notes, written in the library's conventions. |
| Generalization | The Lean statement implies the cited statement, apart from any degenerate case named in the notes, and is stronger or covers more cases. |
| Variant | The Lean statement is related to the cited one but is neither of the above: for instance a special case, a different constant, or hypotheses of a different form. |
| Conditional | The Lean statement takes as a hypothesis an input that the source derives or cites and that the library does not prove. |
| Correction | The cited statement needs a qualification or a repair, and the Lean statement is the repaired one. |

The notes for each row are in section (b) of [Deviations, corrections, and open hypotheses](Deviations.md). That file also records counterexamples, qualifications, and corrections to printed statements, the inputs that remain hypotheses, the deferred items, and the conventions.

## Part 1: Stochastic convergence

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| VW (2023) Lemma 1.2.1, p. 6 (nonnegative extended-real version) | [`EmpiricalProcess.outerLIntegral_eq_lintegral_measurableCover`](../EmpiricalProcess/Outer/Basic.lean) | Variant | A finite measure and a map into [0, ∞]. |
| VW (2023) Theorem 1.3.4, p. 17 | [`EmpiricalProcess.weakConv_tfae`](../EmpiricalProcess/Weak/WeakConvergence.lean) | Variant | Probability measures on the sample spaces; a pseudometric space with an opens-measurable σ-field; a probability limit. |
| VW (2023) Theorem 1.3.6, p. 19 | [`EmpiricalProcess.WeakConv.map_of_ae_continuousAt''`](../EmpiricalProcess/Weak/WeakConvergence.lean) | Source form | Probability measures μᵢ; weak convergence to a probability law L; g continuous at L-almost every point; a nonempty pseudometric target with its Borel σ-field. |
| VW (2023) Theorem 1.5.4, p. 34 | [`EmpiricalProcess.weakConv_tight_iff`](../EmpiricalProcess/Weak/Marginals.lean) | Source form | Probability measures μᵢ; a nontrivial index filter; a nonempty index set T. |
| VW (2023) Theorem 1.5.7, p. 36 | [`EmpiricalProcess.asymptoticallyTight_iff_equicontinuous`](../EmpiricalProcess/Weak/BoundedFunctions.lean) | Source form | Maps into ℓ∞(T). |
| VW (2023) Theorem 1.10.3, p. 58 | [`EmpiricalProcess.exists_almostSureRepresentation_atTop`](../EmpiricalProcess/Weak/TrivialFilter.lean) | Source form | Probability measures μα indexed by a nonempty directed set; weak convergence to a Borel probability law concentrated on a separable set; σ-fields 𝒟α contained in the Borel σ-field for which the maps are measurable. |
| VW (2023) Theorem 1.11.1 (i), p. 66 | [`EmpiricalProcess.weakConv_extended`](../EmpiricalProcess/Weak/ExtendedContinuousMapping.lean) | Source form | Probability measures μₙ; the extended continuity condition for gₙ and g; Xₙ with values in Dₙ; a Borel measurable, separable limit with values in D₀ on a probability space. |
| VW (2023) Theorem 1.12.4, p. 72 | [`EmpiricalProcess.tendsto_iff_tendsto_dBL_of_isSeparable`](../EmpiricalProcess/Weak/Metrization.lean) | Source form | Probability measures (elements of Mathlib's `ProbabilityMeasure`) on a pseudometric space with an opens-measurable σ-field; a limit concentrated on a separable set; any filter. |

## Part 2: Empirical processes

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| VW (2023) Theorem 2.2.4, p. 147 | [`EmpiricalProcess.IsYoung.exists_maximalInequality_le`](../EmpiricalProcess/Maximal/Chaining.lean) | Source form | A Young function with the growth condition; an a.e. measurable process whose Orlicz-norm increments are at most C·d; separability through a countable set at every radius; η ≥ 0 and δ > 0. |
| VW (2023) Theorem 2.2.14, p. 155 | [`EmpiricalProcess.IsYoung.exists_genericChaining`](../EmpiricalProcess/Maximal/GenericChaining.lean) | Source form | Young functions φ, ψ satisfying a compatibility condition; Orlicz-norm increments at most C·d; separability through a countable set; an admissible sequence of nonempty sets. |
| VW (2023) Lemma 2.3.1, p. 172 | [`EmpiricalProcess.outerLIntegral_map_empiricalSup_le_symmetrizedSup`](../EmpiricalProcess/Symmetrization/Desymmetrization.lean) | Source form | A probability measure P; a class of measurable, P-integrable functions; Φ : [0, ∞] → [0, ∞] nondecreasing, convex, continuous, and finite on [0, ∞). |
| VW (2023) Theorem 2.4.1, p. 185 | [`EmpiricalProcess.isGlivenkoCantelli_of_l1Bracketing`](../EmpiricalProcess/Donsker/Predicates.lean) | Source form | Measurable members; finite L1(P) bracketing numbers for every ε > 0. |
| VW (2023) Theorem 2.4.3, p. 186 | [`EmpiricalProcess.isGlivenkoCantelli_iff_hasRandomL1Entropy`](../EmpiricalProcess/Donsker/GlivenkoCantelliNecessity.lean) | Variant | A countable subclass of measurable functions approximating every member pointwise; a measurable envelope F with P F < ∞. |
| VW (2023) Theorems 2.5.2 and 2.6.8, pp. 192, 207 | [`EmpiricalProcess.isDonsker_of_vc`](../EmpiricalProcess/Donsker/Predicates.lean) | Variant | A nonempty VC-subgraph class of measurable functions; a measurable envelope in L2(P); pointwise separability. |
| VW (2023) Theorem 2.5.2, p. 192 | [`EmpiricalProcess.isDonsker_of_uniformEntropy`](../EmpiricalProcess/Donsker/UniformEntropyDonsker.lean) | Variant | Measurable members; a measurable envelope in L2(P); the uniform entropy integral J(τ) → 0 as τ ↓ 0; pointwise separability. |
| VW (2023) Theorem 2.5.6, p. 194 | [`EmpiricalProcess.isDonsker_of_l2Bracketing`](../EmpiricalProcess/Donsker/Predicates.lean) | Source form | A nonempty class of measurable functions with finite L2(P) bracketing integral. |
| VW (2023) Corollary 2.6.3, p. 201 | [`EmpiricalProcess.card_trace_le_sum_choose`](../EmpiricalProcess/VC/Basic.lean) | Source form | A bound d on the size of every shattered finite set. |
| VW (2023) Theorem 2.6.4, p. 201 | [`EmpiricalProcess.setPackingNumber_le_haussler`](../EmpiricalProcess/Entropy/Haussler.lean) | Generalization | A probability measure Q; measurable sets whose shattered sets have at most V points; r ≥ 1; 0 < ε < 1. |
| VW (2023) Theorem 2.6.7, p. 206 | [`EmpiricalProcess.lpPackingNumber_le_of_vcSubgraph_haussler`](../EmpiricalProcess/Entropy/Haussler.lean) | Variant | A probability measure Q; measurable members with a nonnegative measurable envelope F; subgraph shattered sets of size at most V; r ≥ 1 with Q F^r finite and positive; 0 < ε < 1. |
| VW (2023) Theorem 2.7.17, p. 246 | [`EmpiricalProcess.l2BracketingNumber_le_of_lipschitz`](../EmpiricalProcess/Bracketing/Parametric.lean) | Variant | Measurable `f_t` with one `f_t₀` in L2(P); a measurable envelope F in L2(P) with the Lipschitz bound; a finite ε-net of T; `η > 2ε‖F‖_{P,2}`. |
| VW (2023) Theorem 2.8.3, p. 262 | [`EmpiricalProcess.exists_uniformDonsker_of_pMeasurable_insideCovering`](../EmpiricalProcess/Statistics/UniformPMeasurableDonsker.lean) | Source form | A family 𝒫 of probability measures; a nonempty class of measurable functions with a nonnegative measurable envelope F that is square integrable uniformly over 𝒫; P-measurability of 𝓕_{δ,P} (δ > 0) and of 𝓕²_∞ for every P in 𝒫; finiteness of the uniform entropy integral (2.5.1). |
| VW (2023) Theorem 2.9.2, p. 269 | [`EmpiricalProcess.isDonsker_iff_exists_weakConv_multProcCenteredLInf_of_integrable`](../EmpiricalProcess/Bootstrap/DonskerFiniteEnvelopeIff.lean) | Variant | A nonempty pointwise measurable class; an integrable envelope; a multiplier law with mean 0, variance 1, and finite `L_{2,1}` norm. |
| VW (2023) Theorem 2.10.8, p. 284 | [`EmpiricalProcess.isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable`](../EmpiricalProcess/Donsker/LipschitzPointwise.lean) | Variant | Pointwise measurable Donsker classes 𝓖ₗ with L2(P) envelopes holding at every point; φ measurable with (2.10.7); φ(f₀) ∈ L2(P) for one f₀. |
| VW (2023) Theorem 2.14.1, p. 330 | [`EmpiricalProcess.lintegral_empiricalSup_le_uniformEntropy`](../EmpiricalProcess/Maximal/UniformEntropy.lean) | Variant | A probability measure; a countable class of measurable functions; a measurable envelope; n ≥ 1. |
| VW (2023) Proposition A.1.4, p. 597 | [`EmpiricalProcess.hoffmannJorgensen_outer`](../EmpiricalProcess/Maximal/OuterOttaviani.lean) | Source form | A product probability space; processes Xᵢ with values in an additive group, each depending only on its own block of coordinates; a norm-like functional N with values in [0, ∞]; n and thresholds λ, η in [0, ∞]. |
| VW (2023) Proposition A.2.1, second inequality, p. 603 | [`EmpiricalProcess.BorellTISSharp.measure_le_abs_iSup_abs_sub_le_sharp`](../EmpiricalProcess/Probability/BorellTISSharp.lean) | Variant | A Gaussian process on a countable index set; Var `X_t` ≤ σ² for all t; almost surely bounded sample paths; u ≥ 0. |

## Part 3: Statistical applications

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| VW (2023) Theorem 3.2.2, p. 394 | [`EmpiricalProcess.weakConv_argmax`](../EmpiricalProcess/Weak/Argmax.lean) | Source form | Restrictions to ℓ∞(K) converging weakly for every compact K; upper semicontinuous limit paths with a unique, Borel measurable, tight maximizer; tightness of the estimators; near-maximization. |
| VW (2023) Theorem 3.2.5, p. 397 | [`EmpiricalProcess.MEstimators.boundedOuterProb_rate_mul_dist`](../EmpiricalProcess/Statistics/MEstimators.lean) | Source form | Quadratic separation of M near θ₀; a modulus bound for the outer expectation of the localized supremum; φₙ(δ)/δ^α decreasing for some α < 2; the rate relation; near-maximization; consistency. |
| VW (2023) Theorem 3.2.10 and Example 3.2.13, pp. 400–403 | [`EmpiricalProcess.ArgmaxMaximizer.exists_weakConv_cubeRoot_argmax_of_gaussian`](../EmpiricalProcess/Statistics/ArgmaxMaximizer.lean) | Variant | A second-order expansion of M at θ₀; weak convergence of the localized criterion on every compact to a Gaussian process with continuous paths and nondegenerate increments; the n^{1/3} rate; near-maximization. |
| VW (2023) Theorem 3.2.22 with Examples 3.2.12 and 3.2.25, pp. 402, 413 | [`EmpiricalProcess.MEstimators.tendstoZero_sqrt_mul_sub_add_localScore_of_lipschitz`](../EmpiricalProcess/Statistics/MEstimatorsNormalityLipschitz.lean) | Variant | i.i.d. data; `m_θ` Lipschitz in θ near θ₀ with a slope in L2(P); a covariance limit; a two-term expansion with V symmetric, negative definite, and right-invertible; consistency; near-maximization. |
| VW (2023) Theorem 3.3.1, p. 418 | [`EmpiricalProcess.ZEstimator.weakConv_of_hasFDerivWithinAt`](../EmpiricalProcess/Statistics/ZEstimators.lean) | Variant | rₙ eventually positive; the stochastic equicontinuity condition; weak convergence of rₙ(Ψₙ − Ψ)(θ₀); a Fréchet derivative within Θ with a continuous left inverse; Ψ(θ₀) = 0; near-zeros; consistency. |
| VW (2023) Theorem 3.4.1, p. 430 | [`EmpiricalProcess.SievedMEstimators.boundedOuterProb_sieve_rate`](../EmpiricalProcess/Statistics/SievedMEstimators.lean) | Generalization | A drift condition; a bound M̄ₙ(θₙ,₀) − M̄ₙ(θₙ) ≤ δₙ² at a sieve point θₙ; a modulus bound for the outer expectation of the localized supremum; φₙ(tδₙ) ≤ t^α φₙ(δₙ) for t > 1, with α < 2; the rate relation; near-maximization. |
| VW (2023) Theorem 3.7.1, p. 494 | [`EmpiricalProcess.tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope`](../EmpiricalProcess/Bootstrap/DonskerFiniteEnvelopeIff.lean) | Variant | A nonempty pointwise measurable class with a finite envelope. |
| VW (2023) Theorem 3.7.2, p. 494 | [`EmpiricalProcess.tfae_isDonsker_poissonMultProc_bootProcLInf_outerAS_of_envelope`](../EmpiricalProcess/Bootstrap/AlmostSureConverse.lean) | Variant | A nonempty pointwise measurable class with a finite envelope. |
| VW (2023) Example 3.10.25, p. 533 | [`EmpiricalProcess.weakConv_empiricalQuantileProcess_marginals`](../EmpiricalProcess/Statistics/QuantileProcessCovariance.lean) | Variant | A probability law on ℝ; a set T of levels; a first-order expansion F(x) = p + a(p)(x − `ξ_p`) + o(abs(x − `ξ_p`)) uniform in p ∈ T, with a(p) ≥ a₀ > 0. |
| VW (2023) Theorem 3.10.4, p. 520 | [`EmpiricalProcess.HadamardDiff.deltaMethod'`](../EmpiricalProcess/Statistics/DeltaMethod.lean) | Source form | Hadamard differentiability tangentially to D₀; rₙ → ∞; Xₙ ∈ `D_φ` eventually; a Borel measurable, separable limit with values in D₀. |
| VW (2023) Theorem 3.10.11, p. 524 | [`EmpiricalProcess.HadamardDiff.conditionalDeltaMethod`](../EmpiricalProcess/Statistics/DeltaMethod.lean) | Variant | Hadamard differentiability tangentially to a subspace D₀ with continuous linear derivative; rₙ → ∞; weak convergence with limit concentrated on compacts in D₀; bootstrap consistency in `d_BL` in outer probability; bootstrap weights uniform on a finite set. |
| VW (2023) Theorem 3.11.7, p. 552 | [`EmpiricalProcess.Contiguous.leCam_third`](../EmpiricalProcess/Statistics/Contiguity.lean) | Source form | Contiguity of Qα with respect to Pα; joint weak convergence of (Xα, dQα/dPα) under Pα to a probability law on D × ℝ; a nontrivial filter. |
| VW (2023) Theorem 3.12.2, p. 561 | [`EmpiricalProcess.convolutionTheoremStatement`](../EmpiricalProcess/Statistics/ConvolutionGeneral.lean) | Source form | Types only: a real inner product space H, a real normed space B with its Borel σ-field, and sample spaces; the statement quantifies over experiments, parameters, and estimators. |
| VW (2023) Theorem 3.12.5, p. 563 | [`EmpiricalProcess.minimax_of_asymptoticallyMeasurableFor`](../EmpiricalProcess/Statistics/LocalMinimaxAsymptotic.lean) | Source form | An asymptotically normal experiment; a regular parameter; a tight, Borel measurable Gaussian limit G as in the convolution theorem; asymptotic B′-measurability of rₙ(Tₙ − κₙ(0)) under Pₙ,₀; a nonnegative τ(B′)-subconvex loss. |

## Results from the literature

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| Csikós, Mustafa, and Kupavskii (2019) Theorem A, p. 2 (after Blumer et al. 1989), upper bound for k-fold unions | [`EmpiricalProcess.vcDim_kUnion_le`](../EmpiricalProcess/VC/KFold.lean) | Source form | vcDim C ≤ d. |
| Park and Pham (2024) Theorem 1.2, p. 1294 | [`EmpiricalProcess.SelectorProcess.selectorConjectureBound_2048`](../EmpiricalProcess/SelectorProcess/Selector.lean) | Correction | Nothing: the theorem asserts `EmpiricalProcess.SelectorProcess.SelectorConjectureBound` with L = 2048 (finite Λ, positive expected supremum). |
| Kuchibhotla and Chakrabortty (2022) Theorem 3.1, p. 1397 | [`EmpiricalProcess.orliczNorm_psiGBO_sum_le_subWeibullMomentConst`](../EmpiricalProcess/SubWeibull/Moments.lean) | Variant | 0 < α ≤ 1; independent, measurable, mean-zero variables with finite `ψ_α` norms; weights aᵢ, not all `aᵢ‖Xᵢ‖_{ψ_α}` zero. |
| Chernozhukov, Chetverikov, and Kato (2017) Proposition 2.1, case (E.1), p. 2314 | [`EmpiricalProcess.HighDimCLT.abs_rect_sub_le_of_expMoment`](../EmpiricalProcess/GaussianApproximation/CLTRectangles.lean) | Variant | Independent X, Y, W in ℝ^p; Y Gaussian with the covariance of X; W with the law of Y; (M.1), the k = 1 part of (M.2), (E.1) with integrability; log p ≥ 1. |
| Bednorz and Latała (2014) Theorem 1.1, p. 1169 | [`EmpiricalProcess.BernoulliProcess.bernoulliConjecture`](../EmpiricalProcess/BernoulliProcess/Conjecture.lean) | Variant | Nothing. |
| Fang and Santos (2019) Theorem 2.1, p. 384 | [`EmpiricalProcess.HadamardDirDiff.deltaMethod_dugundji_of_isClosed`](../EmpiricalProcess/DirectionalDelta/Dugundji.lean) | Variant | Hadamard directional differentiability tangentially to a closed D₀; rₙ → ∞; θ̂ₙ ∈ `D_φ`; weak convergence to a tight law L with L(D₀ᶜ) = 0. |
| Chernozhukov et al. (2018) Theorem 3.1 (DML2), p. C26 | [`EmpiricalProcess.DoubleML.tendstoInDistribution_dml2`](../EmpiricalProcess/DoubleML/Linear.lean) | Variant | A cross-fitting sample; the linear-score assumptions (moment, rate, bias, and variance bounds); nuisance estimates in Tₙ with probability tending to 1; a measurable approximate DML2 solution. |
| Cattaneo, Jansson, and Nagasawa (2020) Theorem 1, display (10), p. 2210 | [`EmpiricalProcess.CubeRoot.condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_uniformEntropy`](../EmpiricalProcess/CubeRoot/PollardGeneral.lean) | Variant | i.i.d. data; Condition CRA in the library's form; uniform entropy bounds in place of manageability; separability and measurability; consistency and rate of θ̂ₙ; a Gaussian limit with an a.s. unique, tight maximizer; a consistent estimator of the positive definite Hessian; a bootstrap near-maximizer. |
| Kur, Gao, Guntuboyina, and Sen (2024) Theorem 3.6, displays (24)–(25), p. 2802 | [`EmpiricalProcess.ConvexRegression.ofReal_le_fixedDesignRisk_gridTangentMax_rate`](../EmpiricalProcess/ConvexRegression/AdaptiveLowerRate.lean) | Conditional | d ≥ 5; a convex Ω with rB ⊆ Ω ⊆ B; a grid design; σ > 0; n above an explicit threshold; m with (2m + 1)^d ≤ min(√n σ^{−d/4}, n); any least squares selection; the local entropy bound (48) at f̃ₘ. |
| del Barrio and Loubes (2019) Theorem 4.1, one-sample weak convergence, p. 944 | [`EmpiricalProcess.EmpiricalTransport.exists_tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub`](../EmpiricalProcess/EmpiricalTransport/BrenierCLT.lean) | Source form | i.i.d. data in a finite-dimensional inner product space; moments of order 2p with p > 2 for P and Q; P with a positive density on a convex set (condition (3)) with respect to an additive Haar measure. |

## Empirical measures and Glivenko–Cantelli classes

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| VW (2023) §2.4 | [`EmpiricalProcess.IsGlivenkoCantelli.tendsto_outerLIntegral_empiricalSup`](../EmpiricalProcess/Donsker/GlivenkoCantelliMean.lean) | Variant | A Glivenko–Cantelli class for a probability law P. |
| Varadarajan (1958) Theorem 3, p. 25 | [`EmpiricalProcess.ae_tendsto_empiricalMeasure_iff_aestronglyMeasurable`](../EmpiricalProcess/Weak/Varadarajan.lean) | Source form | Pairwise independent observations with a common law on a pseudo-metrizable space. |

## Conditional convergence

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| VW (2023) Theorem 1.13.1(iii) ⇒ (i), pp. 76–78 | [`EmpiricalProcess.condWeakConvOuterProb_of_distribFun`](../EmpiricalProcess/Weak/ConditionalCriteriaEuclidean.lean) | Variant | Random probability laws on a finite-dimensional Euclidean space. Joint CDF convergence in outer probability at each continuity point of the limit. |
| VW (2023) Theorem 1.3.6, p. 19 and §1.13, p. 76 | [`EmpiricalProcess.CondWeakConvOuterProb.map_of_ae_continuousAt`](../EmpiricalProcess/Weak/ConditionalMapping.lean) | Variant | Conditional convergence in outer probability, a measurable map continuous almost everywhere under the limiting law, and a separably supported image limit. |

## Brackets, entropy, and maximal bounds

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| VW (2023) Theorem 2.4.1, p. 185 | [`EmpiricalProcess.uniformLaw_of_endpointLaws`](../EmpiricalProcess/Bracketing/EndpointLaws.lean) | Variant | For each tolerance, eventually valid brackets with a fixed finite count. Order and width control, and endpoint errors vanishing in outer probability at that tolerance. |
| VW (2023) Example 2.10.25, p. 291 and §2.14.1, p. 330 | [`EmpiricalProcess.uniformEntropyIntegral_image2_mul_le`](../EmpiricalProcess/Donsker/UniformEntropyProducts.lean) | Variant | Two classes of measurable real functions with measurable pointwise envelopes F and G. |
| VW (2023) Theorem 2.7.17, p. 246 | [`EmpiricalProcess.bracketingIntegral_le_powerMajorant`](../EmpiricalProcess/Bracketing/PowerMajorant.lean) | Variant | A positive exponent p, a ≥ 0, and bracket counts bounded by (⌈a/uᵖ⌉ + 1)ˢ for 0 < u ≤ δ. |
| VW (2023) §2.11.2, p. 301 and Theorem 2.14.18′, p. 339 | [`EmpiricalProcess.outerLIntegral_arrayProcSup_le_bernstein`](../EmpiricalProcess/Bracketing/BernsteinArrays.lean) | Variant | Independent coordinates with specified laws, measurable class members, positive Bernstein radius δ, and finite Bernstein bracketing integral J. |
| VW (2023) Lemma 1.2.2(i), p. 7 and Theorem 2.14.18′, p. 339 | [`EmpiricalProcess.outerLIntegral_weighted_empProc_le`](../EmpiricalProcess/Bracketing/WeightedGroups.lean) | Variant | Finitely many groups of positive size, product law within each group, a common parameter set, measurable scores, and a positive Bernstein radius per group. |

## Estimation and sampling

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| VW (2023) Theorem 3.2.22 and Example 3.2.25, pp. 411–413 | [`EmpiricalProcess.tendsto_outerLIntegral_empProcSup_localLinearError`](../EmpiricalProcess/Statistics/LocalLinearError.lean) | Variant | A bounded set of directions in a finite-dimensional normed space, a.e. Fréchet differentiability, measurable sections and derivative evaluations, and a common local Lipschitz envelope in L². |
| VW (2023) Theorem 3.2.5, pp. 397–398 | [`EmpiricalProcess.MEstimators.boundedOuterProb_power_margin`](../EmpiricalProcess/Statistics/PowerMargin.lean) | Variant | Global drift of order p > 0, modulus exponent α < p, balance rₙ^(p−α) ≤ sₙ, and a near-maximization error of order rₙ^(−p). |
| VW (2023) Corollary 3.2.3(i), p. 395 | [`EmpiricalProcess.MEstimators.tendsto_infDist_argmax`](../EmpiricalProcess/Statistics/PowerMargin.lean) | Variant | A nonempty target inside the feasible set, uniform separation away from it, uniform objective convergence, near maximization, and vanishing outer probability of infeasibility. |
| VW (2023) §3.8, pp. 506–507 | [`EmpiricalProcess.tendstoInDistribution_heterogeneous_empiricalVec`](../EmpiricalProcess/Statistics/HeterogeneousCLT.lean) | Variant | A fixed finite number of independent groups of i.i.d. observations, measurable coordinates of finite second moment, sample sizes diverging separately, and deterministic weights with finite limits. |
| VW (2023) Theorem 3.4.12, p. 443 | [`EmpiricalProcess.MaximumLikelihood.measure_hdist_gt_le`](../EmpiricalProcess/Statistics/MaximumLikelihood/Peeling.lean) | Variant | An i.i.d. density model, a positive scale, estimator membership, and a sample criterion lower bound off an exceptional event. |
| VW (2023) Theorem 3.4.12, p. 443 | [`EmpiricalProcess.MaximumLikelihood.outerBigO_hdist_of_klDiv`](../EmpiricalProcess/Statistics/MaximumLikelihood/KLComparator.lean) | Variant | Forward KL of order aₙ², a positive rate satisfying n⁻¹ᐟ² ≤ c aₙ eventually, a likelihood deficit of order aₙ², estimator membership, and annular entropy control. |

## Cross-fitting and bootstrap

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| Chernozhukov et al. (2018) Theorem 3.1, proof on pp. C55–C56 | [`EmpiricalProcess.DoubleML.tendsto_measure_pooled_folds`](../EmpiricalProcess/DoubleML/UnequalFolds.lean) | Variant | Foldwise L² bounds on good events. The sum of the failure probabilities and the weighted sum of the L² bounds tend to zero. |
| Cattaneo, Jansson, and Nagasawa (2020) Supplement, Lemma A.9, pp. 8–9 | [`EmpiricalProcess.CubeRoot.eventually_outerLIntegral_prodIncr_le_of_incrementEntropy`](../EmpiricalProcess/CubeRoot/ProductEntropy.lean) | Variant | Product sampling laws, measurable criterion and envelope sections, eventual fourth moments, increment entropy at radius 1/2, and countable pointwise approximation. |

## Hellinger distance and likelihood ratios

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| Ghosal and van der Vaart (2017) Lemma B.8(ii), p. 523 | [`EmpiricalProcess.MaximumLikelihood.hellingerSq_pi`](../EmpiricalProcess/Statistics/MaximumLikelihood/HellingerGeometry.lean) | Variant | A finite family of pairs of probability laws, with coordinate-specific measurable spaces. |
| Ghosal and van der Vaart (2017) Lemma B.11, p. 524 | [`EmpiricalProcess.MaximumLikelihood.hellingerSq_map_le`](../EmpiricalProcess/Statistics/MaximumLikelihood/HellingerGeometry.lean) | Variant | Two probability laws and a measurable statistic. |
| Kaji (2026) Theorem 1, PDF pp. 5 and 7 | [`EmpiricalProcess.MaximumLikelihood.uniformHellingerBound_bernsteinSq_iff_tailPower`](../EmpiricalProcess/Statistics/MaximumLikelihood/HellingerComparisons.lean) | Variant | A fixed probability P, a family of probability laws Q, a fixed cutoff c > 1, and a scale 0 < δ ≤ 1. |
| Kaji (2026) Theorem 2(i), PDF pp. 7–8 | [`EmpiricalProcess.MaximumLikelihood.uniformHellingerBound_klDiv_iff_tailLogMoment`](../EmpiricalProcess/Statistics/MaximumLikelihood/HellingerComparisons.lean) | Variant | A fixed probability P, a family of probability laws Q, and a fixed cutoff c > 1. |
| Kaji (2026) Theorem 1, PDF p. 5 and VW (2023) Theorem 2.14.18′, p. 339 | [`EmpiricalProcess.MaximumLikelihood.outerLIntegral_logLikelihoodRatio_le`](../EmpiricalProcess/Statistics/MaximumLikelihood/HellingerComparisons.lean) | Variant | An i.i.d. sample from P, a family of probability laws Q, and a finite joint bound using H² and the power tail at c > 1 and 0 < δ ≤ 1. |

## Dependent data

These theorems are in the library `DependentEmpiricalProcess`. [Its page](DependentEmpiricalProcess.md) lists all results, the conventions, and what is not covered. In every Donsker theorem the limit is tight, and its finite-dimensional distributions are normal with the long-run covariances.

| Source | Lean declaration | Source relationship | What the caller supplies |
| --- | --- | --- | --- |
| Nobel and Dembo (1993) | [`DependentEmpiricalProcess.exists_majorant_ae_tendsto_of_isAbsolutelyRegular`](../DependentEmpiricalProcess/StationaryUniformLaw.lean) | Variant | A strictly stationary sequence in a standard Borel space, absolutely regular at any rate, and a class that is Glivenko–Cantelli for independent observations with the same marginal law. |
| Doukhan, Massart, and Rio (1995) | [`DependentEmpiricalProcess.exists_weakConv_empProcLInfOf_of_isAbsolutelyRegular`](../DependentEmpiricalProcess/BracketingDonsker.lean) | Variant | Absolutely regular coefficients that tend to zero, equal distributions of the pairs at each lag, functions with a finite norm of Doukhan, Massart, and Rio, and a finite bracketing integral for this norm. |
| Andrews and Pollard (1994) Theorem 2.2 | [`DependentEmpiricalProcess.exists_weakConv_empProcLInfOf_of_isStronglyMixing`](../DependentEmpiricalProcess/MomentDonsker.lean) | Variant | A uniformly bounded class, polynomial mixing rates, and a matching sum condition on the bracketing numbers in L_ℓ, 1 ≤ ℓ < 2s. |
| Rio (2017) Theorems 7.2 and 7.3 | [`DependentEmpiricalProcess.exists_weakConv_empProcLInfOf_Iic_pi`](../DependentEmpiricalProcess/DistributionFunction.lean) | Generalization | Strong mixing coefficients of order k^(−α), α > 1, and equal distributions of the pairs at each lag. |
| Arcones and Yu (1994) | [`DependentEmpiricalProcess.exists_weakConv_empProcLInfOf_of_isVCSubgraph`](../DependentEmpiricalProcess/EntropyDonsker.lean) | Variant | A strictly stationary sequence in a standard Borel space, a pointwise measurable VC subgraph class with an envelope in L_p, p > 2, and ∑ k^s b_k < ∞ for some s > 2/(p − 2). |
| Rio (2017) Theorem 8.3 | [`DependentEmpiricalProcess.exists_weakConv_empProcLInfOf_of_lintegral_bracketing_independentCopyMeasure`](../DependentEmpiricalProcess/IndependentCopy.lean) | Variant | A uniformly bounded class, absolutely regular coefficients with ∑ b_k < ∞, a copy of the sequence that is independent of the past, and a finite entropy integral for brackets in L₁ of the measure of that copy. |
| Doukhan, Massart, and Rio (1995) | [`DependentEmpiricalProcess.exists_eventually_measure_empProc_sub_le_of_betaNorm`](../DependentEmpiricalProcess/Equicontinuity.lean) | Variant | A strongly mixing sequence with equal marginal laws, and any Donsker theorem for the class along it. |
| VW (2023) Theorem 2.12.1, for independent observations | [`DependentEmpiricalProcess.exists_weakConv_seqEmpProcLInfOf`](../DependentEmpiricalProcess/SequentialDonsker.lean) | Variant | A strictly stationary, strongly mixing sequence with summable coefficients, a pointwise measurable class with an envelope of finite norm of Doukhan, Massart, and Rio, and any Donsker theorem for the class. |
| Doukhan, Massart, and Rio (1995), for one sequence | [`DependentEmpiricalProcess.exists_weakConv_seqProcLInf_of_betaBracketing`](../DependentEmpiricalProcess/ArrayDonsker.lean) | Variant | Strictly stationary rows with a common summable rate of absolute regularity, an envelope with a uniform condition, a finite bracketing integral for the largest norm of the rows, and convergent covariances at each lag. |
| Bühlmann (1995); Radulović (1996) | [`DependentEmpiricalProcess.exists_weakConv_and_isBlockBootstrapConsistent`](../DependentEmpiricalProcess/BlockBootstrap.lean) | Variant | A strictly stationary, strongly mixing sequence with summable coefficients, an envelope as above, and small oscillation of the class over finite sets of times. |
| Radulović (1996) | [`DependentEmpiricalProcess.exists_weakConv_and_isBlockBootstrapConsistent_of_isVCSubgraph`](../DependentEmpiricalProcess/MixingBlockBootstrap.lean) | Variant | The assumptions of the Donsker theorem for VC subgraph classes. |
| Bühlmann (1994), for the bootstrap of the distribution function | [`DependentEmpiricalProcess.tendsto_measure_not_forall_moving_Iic_pi`](../DependentEmpiricalProcess/BootstrapBands.lean) | Variant | A strictly stationary sequence of random vectors with strong mixing coefficients of order k^(−α), α > 1, blocks of length ℓ → ∞ with ℓ/n → 0, and one orthant whose indicator has a positive long-run variance. |
| Bücher and Kojadinovic (arXiv 1306.3930); Inoue (2001) | [`DependentEmpiricalProcess.tendsto_measure_upperQuantile_lt_cusum_of_blocks`](../DependentEmpiricalProcess/BreakTestBootstrap.lean) | Variant | The assumptions for the consistency of the block bootstrap, a pointwise measurable class, and one function with a positive long-run variance. |
| Doukhan, Massart, and Rio (1994) | [`StrongMixing.weakConv_stepPath_of_strongMixing`](../DependentEmpiricalProcess/FunctionalLimit.lean) | Variant | A strongly mixing sequence with equal distributions and stationary covariances, under the condition of Doukhan, Massart, and Rio on the quantile function. |
