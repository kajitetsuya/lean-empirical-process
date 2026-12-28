/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess
import EmpiricalProcess.Probability.BrownianContinuous

/-!
# The Nelson–Aalen and Kaplan–Meier limits as laws of time-changed Brownian motion

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10:
Example 3.10.20 (Nelson–Aalen, pp. 529–530: the limit "is distributed as `Z(C)` for a standard
Brownian motion `Z`") and Example 3.10.33 (Kaplan–Meier, p. 540). The limit laws are identified
here as laws on `ℓ^∞(ℝ)`, not only through their finite-dimensional marginals.

## Main declarations

* `timeChangePath a C b`: the path `t ↦ a(t) b(C(t)⁺)` as an element of `ℓ^∞(T)`.
* **`eq_map_timeChangePath`** (process-level identification): let `L` be a tight Borel law on
  `ℓ^∞(T)`, `T` linearly ordered, under which the coordinate process is centered Gaussian with
  covariance `a(s) a(t) C(s ∧ t)`, with `C` nondecreasing, `0 ≤ C ≤ c` and `|a| ≤ A`. Then for
  every Brownian motion `B` with measurable coordinates and continuous paths, `ω ↦ a · (B ∘ C)(ω)`
  is a Borel measurable map into `ℓ^∞(T)` and `L` is its law.
* `covariance_self_le_sq`: a variance is at most the square of a uniform bound.
* **Nelson–Aalen** (Example 3.10.20): `naVar_le` (the variance function `C` is bounded) and
  **`nelsonAalen_limit_eq_map_brownian`**: the limit law `L'` of `√n(Λ̂_n − Λ)` in `ℓ^∞(ℝ)` is
  the law of `B ∘ C` for every Brownian motion `B` with continuous paths (the book's `Z(C)`);
  `weakConv_nelsonAalen_eq_map_brownian` assembles this with the weak convergence of
  `√n(Λ̂_n − Λ)` and the existence of such a `B`.
* **Kaplan–Meier** (Example 3.10.33): `greenwoodInt_le` and
  **`kaplanMeier_limit_eq_map_brownian`**: the limit law of `√n(Ŝ_n − S)` is the law of
  `S · (B ∘ C̃)`, `C̃ = greenwoodInt`; `weakConv_kaplanMeier_eq_map_brownian` assembles it with
  the weak convergence and a Brownian motion, instantiated for `twoAtomLaw`.
* Non-vacuity: a Brownian motion with measurable coordinates and continuous paths exists
  (`exists_isBrownianReal`), and the assembled statement is instantiated for the law
  `twoAtomLaw` of `Statistics/DeltaMethodExamplesCovKM.lean`.

## Deviations

* The book states the Nelson–Aalen limit in `D[0, τ]`; here, as in
  `weakConv_nelsonAalen_censored_gaussianProcess`, the limit is in `ℓ^∞(ℝ)` for the pair stopped
  at `τ`. The identification holds for every Brownian motion with measurable coordinates and
  continuous paths (Mathlib's `IsPreBrownianReal` plus path continuity everywhere).
* The pathwise stochastic-integral form `S(t) ∫_{(0, t]} (1 − ΔΛ)⁻¹ dZ` of the Kaplan–Meier limit
  (p. 540) and the martingale description of the Nelson–Aalen limit (p. 530) are not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

section TimeChange

variable {T : Type*}

/-- The path `t ↦ a(t) b(C(t)⁺)` as an element of `ℓ^∞(T)` (bounded when `a` and `b ∘ C` are). -/
noncomputable def timeChangePath (a C : T → ℝ) (b : ℝ≥0 → ℝ) : LInf T :=
  linfOfFun fun t => a t * b (C t).toNNReal

/-- The time change on paths restricted to `[0, c]`: `z ↦ (t ↦ a(t) z(C(t)⁺))`. -/
noncomputable def timeChangeMap (a C : T → ℝ) {c : ℝ≥0} (hC : ∀ t, (C t).toNNReal ∈ Icc 0 c)
    (z : LInf (Icc (0 : ℝ≥0) c)) : LInf T :=
  linfOfFun fun t => a t * z ⟨(C t).toNNReal, hC t⟩

theorem timeChangeMap_apply {a C : T → ℝ} {A : ℝ} (ha : ∀ t, |a t| ≤ A) {c : ℝ≥0}
    (hC : ∀ t, (C t).toNNReal ∈ Icc 0 c) (z : LInf (Icc (0 : ℝ≥0) c)) (t : T) :
    timeChangeMap a C hC z t = a t * z ⟨(C t).toNNReal, hC t⟩ := by
  refine linfOfFun_apply (M := A * ‖z‖) (fun s => ?_) t
  rw [abs_mul]
  exact mul_le_mul (ha s) (abs_apply_le_norm z _) (abs_nonneg _)
    ((abs_nonneg _).trans (ha s))

theorem continuous_timeChangeMap {a C : T → ℝ} {A : ℝ} (ha : ∀ t, |a t| ≤ A) {c : ℝ≥0}
    (hC : ∀ t, (C t).toNNReal ∈ Icc 0 c) : Continuous (timeChangeMap a C hC) := by
  refine LipschitzWith.continuous (K := (max A 0).toNNReal)
    (LipschitzWith.of_dist_le_mul fun z w => ?_)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right A 0)]
  refine lp.norm_le_of_forall_le (by positivity) fun t => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, timeChangeMap_apply ha, timeChangeMap_apply ha,
    Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul ((ha t).trans (le_max_left _ _)) (abs_apply_sub_le z w _) (abs_nonneg _)
    (le_max_right _ _)

/-- **Process-level identification of a time-changed Brownian motion.** Let `L` be a tight Borel
probability measure on `ℓ^∞(T)` under which the coordinate process is centered Gaussian with
covariance `a(s) a(t) C(s ∧ t)`, where `C` is nondecreasing with `0 ≤ C ≤ c` and `|a| ≤ A`. Let
`B` be a Brownian motion (`IsPreBrownianReal`) with measurable coordinates and continuous paths.
Then `ω ↦ a · (B ∘ C)(ω) ∈ ℓ^∞(T)` is Borel measurable and its law is `L`. -/
theorem eq_map_timeChangePath [LinearOrder T] {L : Measure (LInf T)} {a C : T → ℝ}
    (hL : IsCenteredGaussianProcess (fun t (z : LInf T) => z t)
      (fun s t => a s * a t * C (min s t)) L)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hC : Monotone C) (hC0 : ∀ t, 0 ≤ C t) {A c : ℝ} (ha : ∀ t, |a t| ≤ A)
    (hCc : ∀ t, C t ≤ c) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t => B t ω) :
    Measurable (fun ω => timeChangePath a C (fun t => B t ω)) ∧
      L = Q.map fun ω => timeChangePath a C (fun t => B t ω) := by
  set c' : ℝ≥0 := c.toNNReal
  have hCI : ∀ t, (C t).toNNReal ∈ Icc 0 c' := fun t =>
    ⟨bot_le, Real.toNNReal_le_toNNReal (hCc t)⟩
  have hK : IsCompact (Icc (0 : ℝ≥0) c') := isCompact_Icc
  -- the path factors through the restriction to `[0, c]`
  have hfac : (fun ω => timeChangePath a C (fun t => B t ω)) =
      fun ω => timeChangeMap a C hCI (restrictLInf (hBc ω) (Icc 0 c')) := by
    funext ω
    ext t
    rw [timeChangeMap_apply ha, restrictLInf_apply (hBc ω) hK]
    refine linfOfFun_apply (M := A * ‖restrictLInf (hBc ω) (Icc 0 c')‖) (fun s => ?_) t
    have hb := abs_apply_le_norm (restrictLInf (hBc ω) (Icc 0 c')) ⟨(C s).toNNReal, hCI s⟩
    rw [restrictLInf_apply (hBc ω) hK] at hb
    rw [abs_mul]
    exact mul_le_mul (ha s) hb (abs_nonneg _) ((abs_nonneg _).trans (ha s))
  have hval : ∀ ω s, timeChangePath a C (fun t => B t ω) s = a s * B (C s).toNNReal ω := by
    intro ω s
    have h := congrArg (fun z : LInf T => z s) (congrFun hfac ω)
    refine h.trans ((timeChangeMap_apply ha hCI _ s).trans ?_)
    rw [restrictLInf_apply (hBc ω) hK]
  have hrm := measurable_restrictLInf_path hBm hBc hK
  have hcont := continuous_timeChangeMap ha hCI
  have hmeas : Measurable fun ω => timeChangePath a C (fun t => B t ω) := by
    rw [hfac]; exact hcont.measurable.comp hrm
  refine ⟨hmeas, ?_⟩
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = Q.map fun ω => timeChangePath a C (fun t => B t ω) := ⟨_, rfl⟩
  rw [← hνdef]
  have hν : ν = (Q.map fun ω => restrictLInf (hBc ω) (Icc 0 c')).map (timeChangeMap a C hCI) := by
    rw [hνdef, hfac, Measure.map_map hcont.measurable hrm]
    rfl
  -- tightness of `ν`
  have hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K := by
    rw [hν]
    exact isTight_map_of_continuousOn (exists_isCompact_le_map_restrictLInf_path hBm hBc hK)
      isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hcont.continuousOn
  -- the coordinate process under `ν`
  have hX := isCenteredGaussianProcess_timeChange hB hC hC0 a
  have hPSD : ∀ k (t : Fin k → T),
      (Matrix.of fun j l => a (t j) * a (t l) * C (min (t j) (t l))).PosSemidef :=
    fun k t => hL.posSemidef (k := k) t
  have hmarg : ∀ k (t : Fin k → T), ν.map (coordVec t) =
      multivariateGaussian 0 (Matrix.of fun j l => a (t j) * a (t l) * C (min (t j) (t l))) := by
    intro k t
    rw [hνdef, Measure.map_map (continuous_coordVec t).measurable hmeas, ← hX.map_toLp_eq t]
    congr 1
    funext ω
    simp only [Function.comp_apply, coordVec]
    congr 1
    funext j
    exact hval ω (t j)
  have hν' : IsCenteredGaussianProcess (fun t (z : LInf T) => z t)
      (fun s t => a s * a t * C (min s t)) ν :=
    isCenteredGaussianProcess_coord_of_map_coordVec_eq (K := fun s t => a s * a t * C (min s t))
      hPSD hmarg
  exact eq_of_isCenteredGaussianProcess_coord hL hν' htight hνt

end TimeChange

/-- A variance is at most the square of a uniform bound. -/
theorem covariance_self_le_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    cov[f, f; P] ≤ M ^ 2 := by
  rw [covariance_self hf.aemeasurable]
  refine (variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_
  have hM0 : ∀ x, f x ^ 2 ≤ M ^ 2 := fun x => by
    have := hM x
    nlinarith [abs_nonneg (f x), sq_abs (f x)]
  calc P[f ^ 2] ≤ ∫ _, M ^ 2 ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x => ?_)
        simp only [Pi.pow_apply]
        exact hM0 x
    _ = M ^ 2 := by simp

/-! ### Example 3.10.20: the Nelson–Aalen limit is the law of `B ∘ C` -/

section NelsonAalen

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

/-- The Nelson–Aalen variance function is bounded. -/
theorem naVar_le (hτ : 0 < P.real (censRiskSet τ)) (t : ℝ) :
    naVar P τ t ≤ ((P.real (censRiskSet τ))⁻¹ +
      (P.real (censRiskSet τ))⁻¹ ^ 2 * (censUncMeasure P τ).real univ) ^ 2 := by
  have h := covariance_naInfl hτ t t
  rw [min_self] at h
  rw [← h]
  refine covariance_self_le_sq (measurable_naInfl t) fun x => (abs_naInfl_le hτ t x).trans ?_
  gcongr
  rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

/-- **Example 3.10.20 (Nelson–Aalen), process level** (p. 530: "distributed as `Z(C)` for a
standard Brownian motion `Z`"): the limit law `L'` of `√n(Λ̂_n − Λ)` in `ℓ^∞(ℝ)` (the image law of
`weakConv_nelsonAalen_censored_gaussianProcess`) is the law of `B ∘ C`, `C = naVar`, for every
Brownian motion `B` with measurable coordinates and continuous paths. -/
theorem nelsonAalen_limit_eq_map_brownian (hτ : 0 < P.real (censRiskSet τ))
    {L' : Measure (LInf ℝ)}
    (hL' : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
      (fun s t => naVar P τ (min s t)) L')
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L' K)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B Q) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t => B t ω) :
    L' = Q.map fun ω => timeChangePath (fun _ => 1) (naVar P τ) (fun t => B t ω) := by
  obtain ⟨hmono, hnn⟩ := monotone_naVar hτ
  have hL'' : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
      (fun s t => (fun _ : ℝ => (1 : ℝ)) s * (fun _ : ℝ => (1 : ℝ)) t * naVar P τ (min s t)) L' :=
    ⟨hL'.isGaussianProcess, hL'.integral_eq_zero, fun s t => by
      simp only [one_mul]; exact hL'.covariance_eq s t⟩
  exact (eq_map_timeChangePath hL'' htight hmono hnn (A := 1) (fun _ => by simp)
    (naVar_le hτ) hB hBm hBc).2

/-- **Example 3.10.20, assembled**: for i.i.d. censored observations with `H̄(τ) > 0`, the weak
limit `L'` of `√n(Λ̂_n − Λ)` in `ℓ^∞(ℝ)` is the law of `B ∘ C`, `C = naVar`, for a Brownian motion
`B` with continuous paths on some probability space. -/
theorem weakConv_nelsonAalen_eq_map_brownian [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L' : Measure (LInf ℝ),
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) atTop L' ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure Q ∧ IsBrownianReal B Q ∧ (∀ ω, Continuous fun t => B t ω) ∧
        L' = Q.map fun ω => timeChangePath (fun _ => 1) (naVar P τ) (fun t => B t ω) := by
  obtain ⟨L, -, -, -, hNA, htight, hGP⟩ := weakConv_nelsonAalen_censored_gaussianProcess hτ
  obtain ⟨Ω, _, Q, B, hQ, hBm, hBc, -, hB⟩ := exists_isBrownianReal
  exact ⟨_, hNA, Ω, inferInstance, Q, B, hQ, hB, hBc,
    nelsonAalen_limit_eq_map_brownian hτ hGP htight hB.toIsPreBrownianReal hBm hBc⟩

/-- Non-vacuity: the hypotheses of `weakConv_nelsonAalen_eq_map_brownian` hold for the law
`twoAtomLaw` (`Z` uniform on `{0, 1}`, uncensored) with `τ = 1`, where `C(0) = 1/4`
(`naVar_twoAtomLaw`). -/
example [MeasurableSpace (LInf ℝ × LInf ℝ)] [BorelSpace (LInf ℝ × LInf ℝ)] :
    ∃ L' : Measure (LInf ℝ),
      WeakConv (fun _ : ℕ => canonLaw twoAtomLaw)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair 1 n ω) - nelsonAalenMap (censPair twoAtomLaw 1))) atTop
        L' ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure Q ∧ IsBrownianReal B Q ∧ (∀ ω, Continuous fun t => B t ω) ∧
        L' = Q.map fun ω => timeChangePath (fun _ => 1) (naVar twoAtomLaw 1) (fun t => B t ω) :=
  weakConv_nelsonAalen_eq_map_brownian censRiskSet_twoAtomLaw_pos

end NelsonAalen

/-! ### Example 3.10.33: the Kaplan–Meier limit is the law of `S · (B ∘ C̃)` -/

section KaplanMeier

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

/-- The Greenwood integral is bounded. -/
theorem greenwoodInt_le (hτ : 0 < P.real (censRiskSet τ)) (t : ℝ) :
    greenwoodInt P τ t ≤
      (((P.real (censRiskSet τ))⁻¹ + |kmWeight P τ τ|) * (P.real (censRiskSet τ))⁻¹ +
        1 * (((P.real (censRiskSet τ))⁻¹ + |kmWeight P τ τ|) *
          (P.real (censRiskSet τ))⁻¹ ^ 2) * (censUncMeasure P τ).real univ) ^ 2 := by
  have h := covariance_naInflW hτ (measurable_kmWeight P τ) (abs_kmWeight_le hτ) t t
  rw [min_self, naVarW_kmWeight] at h
  rw [← h]
  refine covariance_self_le_sq (measurable_naInflW P τ (measurable_kmWeight P τ) t)
    fun x => (abs_naInflW_le hτ (abs_kmWeight_le hτ) t x).trans ?_
  have hC0 : 0 ≤ (P.real (censRiskSet τ))⁻¹ + |kmWeight P τ τ| := by positivity
  gcongr
  rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

/-- **Example 3.10.33 (Kaplan–Meier), process level** (p. 540): the limit law `L'` of
`√n(Ŝ_n − S)` in `ℓ^∞(ℝ)` (the image law of `weakConv_kaplanMeier_censored_gaussianProcess`) is
the law of `t ↦ S(t) B(C̃(t))`, `C̃ = greenwoodInt`, for every Brownian motion `B` with measurable
coordinates and continuous paths. -/
theorem kaplanMeier_limit_eq_map_brownian (hτ : 0 < P.real (censRiskSet τ))
    {L' : Measure (LInf ℝ)}
    (hL' : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
      (fun s t => kaplanMeierMap (censPair P τ) s * kaplanMeierMap (censPair P τ) t *
        greenwoodInt P τ (min s t)) L')
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L' K)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B Q) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t => B t ω) :
    L' = Q.map fun ω => timeChangePath (fun t => kaplanMeierMap (censPair P τ) t)
      (greenwoodInt P τ) (fun t => B t ω) :=
  (eq_map_timeChangePath hL' htight (monotone_greenwoodInt hτ).1 (monotone_greenwoodInt hτ).2
    (fun t => abs_apply_le_norm _ t) (greenwoodInt_le hτ) hB hBm hBc).2

/-- **Example 3.10.33, assembled**: for i.i.d. censored observations with `H̄(τ) > 0`, the weak
limit of `√n(Ŝ_n − S)` in `ℓ^∞(ℝ)` is the law of `S · (B ∘ C̃)`, `C̃ = greenwoodInt`, for a
Brownian motion `B` with continuous paths on some probability space. -/
theorem weakConv_kaplanMeier_eq_map_brownian [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L' : Measure (LInf ℝ),
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - kaplanMeierMap (censPair P τ))) atTop L' ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure Q ∧ IsBrownianReal B Q ∧ (∀ ω, Continuous fun t => B t ω) ∧
        L' = Q.map fun ω => timeChangePath (fun t => kaplanMeierMap (censPair P τ) t)
          (greenwoodInt P τ) (fun t => B t ω) := by
  obtain ⟨L, -, -, -, hKM, htight, hGP⟩ := weakConv_kaplanMeier_censored_gaussianProcess hτ
  obtain ⟨Ω, _, Q, B, hQ, hBm, hBc, -, hB⟩ := exists_isBrownianReal
  exact ⟨_, hKM, Ω, inferInstance, Q, B, hQ, hB, hBc,
    kaplanMeier_limit_eq_map_brownian hτ hGP htight hB.toIsPreBrownianReal hBm hBc⟩

/-- Non-vacuity: the hypotheses of `weakConv_kaplanMeier_eq_map_brownian` hold for `twoAtomLaw`
with `τ = 1`, where `C̃(0) = 1` (`greenwoodInt_twoAtomLaw`). -/
example [MeasurableSpace (LInf ℝ × LInf ℝ)] [BorelSpace (LInf ℝ × LInf ℝ)] :
    ∃ L' : Measure (LInf ℝ),
      WeakConv (fun _ : ℕ => canonLaw twoAtomLaw)
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair 1 n ω) - kaplanMeierMap (censPair twoAtomLaw 1))) atTop
        L' ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure Q ∧ IsBrownianReal B Q ∧ (∀ ω, Continuous fun t => B t ω) ∧
        L' = Q.map fun ω => timeChangePath (fun t => kaplanMeierMap (censPair twoAtomLaw 1) t)
          (greenwoodInt twoAtomLaw 1) (fun t => B t ω) :=
  weakConv_kaplanMeier_eq_map_brownian censRiskSet_twoAtomLaw_pos

end KaplanMeier

end EmpiricalProcess
