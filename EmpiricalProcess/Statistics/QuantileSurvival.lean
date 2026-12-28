/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuantileMap
import EmpiricalProcess.Statistics.DeltaMethodTimeChange
import EmpiricalProcess.Statistics.KaplanMeierSurvival
import EmpiricalProcess.Statistics.ProductIntegralJumps

/-!
# Quantiles of the Nelson–Aalen and Kaplan–Meier estimators

This file formalizes van der Vaart and Wellner, *Weak Convergence and Empirical Processes*,
2nd ed. (2023), §3.10.5.2, Example 3.10.23 (p. 532). That example notes that the delta method for
quantiles (Lemma 3.10.21, p. 531, and Lemma 3.10.24, pp. 532–533) needs only that `√n(F̃_n − F)`
converge weakly, with `F⁻¹(p)` inside the interval, and applies it to the inverse of the
Nelson–Aalen estimator (Example 3.10.20, pp. 529–530) and to the quantiles of the Kaplan–Meier
estimator (Example 3.10.33, p. 540). The limit is the image of the Nelson–Aalen limit `Z`, or of
`−Z` for the Kaplan–Meier limit `Z` (as `F̂ − F = −(Ŝ − S)`), under `α ↦ −α(ξ_p)/a_p`.

The estimator-level step is generic: `weakConv_genInvAt_of_monotone` (one level) and
`weakConv_genInvLInf_of_deriv` (a set `T` of levels) combine the Hadamard derivatives of
`QuantileMap.lean` with `HadamardDiff.deltaMethod`. The work specific to survival analysis is
showing that the limit `Z` has paths continuous at `ξ_p`, which the tangent set requires. The
limit is the law of a time-changed Brownian motion (`eq_map_timeChangePath`). Its time change
`C = naVar` (resp. `C̃ = greenwoodInt`) is continuous wherever the uncensored-time law has no
atom. That holds where `Λ` (resp. `S`, with `S > 0`) is continuous, in particular where it is
differentiable.

## Main declarations

* `weakConv_genInvAt_of_monotone`, `weakConv_genInvLInf_of_deriv`: Example 3.10.23 for a general
  estimator `X_n` of a nondecreasing `A ∈ ℓ^∞(ℝ)` with `r_n(X_n − A) ⇝ L` and `L` tight.
* `exists_nelsonAalen_limit_ae_mem`, `exists_kaplanMeier_limit_ae_mem`: the Nelson–Aalen and
  Kaplan–Meier limits, with their Gaussian kernels and path continuity.
* `weakConv_nelsonAalenQuantile`: `√n(Λ̂_n⁻(p) − Λ⁻(p)) ⇝ −Z(ξ)/Λ'(ξ) = N(0, C(ξ)/Λ'(ξ)²)`.
* `weakConv_nelsonAalenQuantileProcess`: the inverse Nelson–Aalen process over a set `T`.
* `weakConv_kaplanMeierQuantile`: `√n(F̂_n⁻(p) − F⁻(p)) ⇝ Z(ξ)/f = N(0, (1 − p)² C̃(ξ)/f²)`.
* `weakConv_kaplanMeierQuantileProcess`: the Kaplan–Meier quantile process over a set `T`.
* `weakConv_kaplanMeierQuantile_censLaw`: the Kaplan–Meier quantile under independent censoring
  `X ∼ F`, `C ∼ G`, with the variance written in terms of `F` and `G`.
* Non-vacuity: both single-level theorems apply to the median of the uniform law on `[0, 1]`
  censored at `1`, with `τ = 3/4`.

## Deviations

* The processes live in `ℓ^∞(ℝ)`, not `D[a, b]`. The weak convergence is the repository's
  Hoffmann-Jørgensen `WeakConv`. The remainder statements are "outer probability `→ 0`" in the
  form of `HadamardDiff.deltaMethod`. For the general-estimator theorems this strengthens the
  hypothesis: convergence in `ℓ^∞(ℝ)` and `A` monotone on all of `ℝ`, where the book needs only
  `D[a, b]` around `F⁻¹(p)`. The stopped Nelson–Aalen and Kaplan–Meier applications lose nothing.
* As in `DeltaMethodExamplesCLT.lean`, the estimators are those of the pair stopped at `τ` with
  `H̄(τ) > 0` (`censEmpPair`, `censPair`). So `Λ` and `S` are the stopped functions, and the
  hypotheses at `ξ` implicitly force `ξ < τ` (`Λ` and `S` are constant on `[τ, ∞)`, so a
  positive derivative at `ξ` excludes `ξ ≥ τ`); the `censLaw` version assumes `ξ < τ`.
* Instead of "`F` continuously differentiable near `ξ_p` with positive derivative" at a single
  level, only differentiability at `ξ_p` with positive derivative is assumed, as in
  Lemma 3.10.21. The set version uses the book's Lemma 3.10.24 hypotheses on `[l − ε, u + ε]`.
* The general-`P` Kaplan–Meier theorems assume `S` nonincreasing (`hanti`). This is automatic
  for the product integral of a nonincreasing cumulative hazard with jumps `≤ 1`, but that is
  not in the library. They also assume `p < 1` (resp. `S(u) > 0`), which is used to rule out an
  atom at `ξ`. For the single-level theorem both are discharged in
  `weakConv_kaplanMeierQuantile_censLaw`; there is no `censLaw` corollary of the process version
  (`weakConv_kaplanMeierQuantileProcess`), whose `hanti` and `hSu` remain hypotheses.
* The limit law is identified through the Gaussian process characterisation and the
  time-changed Brownian motion representation. The normal law is stated only at a single level.
* The Kaplan–Meier process limit is stated as `(L'.map (−·)).map φ'`, the law of `φ'(−Z)`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal NNReal

/-! ### Paths continuous at the quantiles -/

section Paths

/-- `linfOfFun f` is continuous at every point where `f` is (it is `f` or `0`). -/
theorem continuousAt_linfOfFun {f : ℝ → ℝ} {y : ℝ} (hf : ContinuousAt f y) :
    ContinuousAt (⇑(linfOfFun f)) y := by
  classical
  by_cases h : Memℓp f ⊤
  · have e : ⇑(linfOfFun f) = f := funext fun t => by simp [linfOfFun, h]
    rw [e]; exact hf
  · have e : ⇑(linfOfFun f) = fun _ => 0 := funext fun t => by simp [linfOfFun, h]
    rw [e]; exact continuousAt_const

/-- A time-changed continuous path `t ↦ a(t) b(C(t)⁺)` is continuous wherever `a` and `C` are. -/
theorem continuousAt_timeChangePath {a C : ℝ → ℝ} {b : ℝ≥0 → ℝ} (hb : Continuous b) {y : ℝ}
    (ha : ContinuousAt a y) (hC : ContinuousAt C y) :
    ContinuousAt (⇑(timeChangePath a C b)) y := by
  unfold timeChangePath
  exact continuousAt_linfOfFun (ha.mul (hb.continuousAt.comp
    (continuous_real_toNNReal.continuousAt.comp hC)))

/-- The tangent sets are antitone in the set of points. -/
theorem unifContAtSubmodule_mono {S S' : Set ℝ} (h : S ⊆ S') :
    unifContAtSubmodule S' ≤ unifContAtSubmodule S := by
  intro α hα
  have hα' : ∀ η > 0, ∃ δ > 0, ∀ y ∈ S', ∀ x, |x - y| < δ → |α x - α y| ≤ η := hα
  show ∀ η > 0, ∃ δ > 0, ∀ y ∈ S, ∀ x, |x - y| < δ → |α x - α y| ≤ η
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := hα' η hη
  exact ⟨δ, hδ, fun y hy x hx => hd y (h hy) x hx⟩

/-- The law of a random element of `ℓ^∞(ℝ)` all of whose paths are continuous at every point of a
compact `K ⊇ S` is concentrated on the tangent set `unifContAtSubmodule S`. -/
theorem ae_mem_unifContAtSubmodule_map {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : Ω → LInf ℝ} (hY : Measurable Y) {K S : Set ℝ} (hK : IsCompact K) (hSK : S ⊆ K)
    (hc : ∀ ω, ∀ y ∈ K, ContinuousAt (⇑(Y ω)) y) :
    ∀ᵐ z ∂(Q.map Y), z ∈ unifContAtSubmodule S := by
  refine (ae_map_iff hY.aemeasurable (p := fun z => z ∈ unifContAtSubmodule S)
    (isClosed_unifContAtSubmodule S).measurableSet).2 ?_
  exact Eventually.of_forall fun ω =>
    unifContAtSubmodule_mono hSK (mem_unifContAtSubmodule_of_isCompact hK (hc ω))

/-- The tangent set is symmetric: the image of a law concentrated on it under `z ↦ −z` is
concentrated on it. -/
theorem ae_map_neg_mem_unifContAtSubmodule {L : Measure (LInf ℝ)} {S : Set ℝ}
    (h : ∀ᵐ z ∂L, z ∈ unifContAtSubmodule S) :
    ∀ᵐ z ∂(L.map Neg.neg), z ∈ unifContAtSubmodule S :=
  (ae_map_iff continuous_neg.measurable.aemeasurable (p := fun z => z ∈ unifContAtSubmodule S)
    (isClosed_unifContAtSubmodule S).measurableSet).2
    (h.mono fun _ hz => (unifContAtSubmodule S).neg_mem hz)

/-- The law of `z ↦ c z(ξ)` under a law whose coordinate process is centered Gaussian with
kernel `K` is `N(0, c² K(ξ, ξ))`. -/
theorem map_const_mul_apply_eq_gaussianReal {L : Measure (LInf ℝ)} [IsProbabilityMeasure L]
    {K : ℝ → ℝ → ℝ} (hL : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t) K L)
    (ξ c : ℝ) : L.map (fun z => c * z ξ) = gaussianReal 0 (c ^ 2 * K ξ ξ).toNNReal := by
  have hm : Measurable fun z : LInf ℝ => z ξ := (continuous_apply_linf ξ).measurable
  have hG := (hL.isGaussianProcess.hasGaussianLaw_eval ξ).map_eq_gaussianReal
  have hK : Var[fun z : LInf ℝ => z ξ; L] = K ξ ξ := by
    rw [← covariance_self hm.aemeasurable]; exact hL.covariance_eq ξ ξ
  have hK0 : 0 ≤ K ξ ξ := hK ▸ variance_nonneg _ _
  have e : (fun z : LInf ℝ => c * z ξ) = (fun x => c * x) ∘ fun z => z ξ := rfl
  rw [e, ← Measure.map_map (measurable_const_mul c) hm, hG, hL.integral_eq_zero ξ, hK,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hK0,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) hK0)]

end Paths

/-! ### The delta method for the quantile at one level, for a general estimator -/

section GeneralEstimator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- From an estimator of a function to an estimator of `c` minus it (`1 − Ŝ_n` for `1 − S`):
`r_n(X_n − A) ⇝ L` gives `r_n((c − X_n) − (c − A)) ⇝ L ∘ (−)⁻¹`. -/
theorem weakConv_const_sub_smul {c A : LInf ℝ} {r : ℕ → ℝ} {X : ∀ n, Ω n → LInf ℝ}
    {L : Measure (LInf ℝ)} (h : WeakConv μ (fun n ω => r n • (X n ω - A)) atTop L) :
    WeakConv μ (fun n ω => r n • ((c - X n ω) - (c - A))) atTop (L.map Neg.neg) := by
  have e : (fun n ω => r n • ((c - X n ω) - (c - A))) = fun n ω => -(r n • (X n ω - A)) := by
    funext n ω
    rw [sub_sub_sub_cancel_left, smul_sub, smul_sub, neg_sub]
  rw [e]
  exact h.map continuous_neg

/-- **Example 3.10.23** (vdV&W (2023), p. 532) at one level, for a general estimator: if `A` is
nondecreasing, differentiable at `ξ` with `A'(ξ) = a > 0` and `A(ξ) = p`, and
`r_n(X_n − A) ⇝ L` in `ℓ^∞(ℝ)` for some `r_n → ∞`, with `L` tight and almost all its paths
continuous at `ξ`, then `A⁻(p) = ξ`, `r_n(X_n⁻(p) − ξ) + r_n(X_n − A)(ξ)/a → 0` in outer
probability and `r_n(X_n⁻(p) − ξ) ⇝ −Z(ξ)/a`, `Z ∼ L` (Lemma 3.10.21 through
`hadamardDiff_genInvAt_of_monotone` and the delta method). -/
theorem weakConv_genInvAt_of_monotone {A : LInf ℝ} {p ξ a : ℝ} (ha : 0 < a)
    (hmono : Monotone fun x => A x) (hA : HasDerivAt (fun x => A x) a ξ) (hAξ : A ξ = p)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {X : ∀ n, Ω n → LInf ℝ}
    {L : Measure (LInf ℝ)} [IsProbabilityMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - A)) atTop L)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hpath : ∀ᵐ z ∂L, ContinuousAt (fun x => z x) ξ) :
    genInvAt p A = ξ ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (genInvAt p (X n ω) - ξ) -
      -(r n • (X n ω - A)) ξ / a‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (genInvAt p (X n ω) - ξ)) atTop (L.map fun z => -z ξ / a) := by
  have hexp := expansion_of_hasDerivAt hA hAξ
  have hexpT : ∀ η > 0, ∃ δ > 0, ∀ q ∈ ({p} : Set ℝ), ∀ x, |x - (fun _ => ξ) q| < δ →
      |A x - q - (fun _ => a) q * (x - (fun _ => ξ) q)| ≤ η * |x - (fun _ => ξ) q| :=
    fun η hη => by
      obtain ⟨δ, hδ, hd⟩ := hexp η hη
      exact ⟨δ, hδ, fun q hq x hx => by rw [mem_singleton_iff.1 hq]; exact hd x hx⟩
  have hsep := genInvSep_of_monotone (T := {p}) (ξ := fun _ => ξ) (a := fun _ => a)
    (A := fun x => A x) ha (fun _ _ => le_rfl) hexpT hmono
  have hAp : genInvAt p A = ξ :=
    genInv_eq_of_uniform (T := {p}) (ξ := fun _ => ξ) (a := fun _ => a) ha (fun _ _ => le_rfl)
      hexpT hsep rfl
  have hset : {α : LInf ℝ | ContinuousAt (fun x => α x) ξ} =
      (unifContAtSubmodule {ξ} : Set (LInf ℝ)) := by
    ext α; exact mem_unifContAtSubmodule_singleton.symm
  have hH := hadamardDiff_genInvAt_of_monotone ha hmono hA hAξ
  rw [hset] at hH
  have hpath' : ∀ᵐ z ∂L, z ∈ unifContAtSubmodule {ξ} :=
    hpath.mono fun z hz => mem_unifContAtSubmodule_singleton.2 hz
  obtain ⟨h1, h2⟩ := hH.deltaMethod (continuous_neg_apply_div ξ a ha) hr
    (fun _ _ => mem_univ _) hconv
    (exists_isCompact_subset_measure_compl_le (isClosed_unifContAtSubmodule _) htight hpath')
  rw [hAp] at h1 h2
  exact ⟨hAp, h1, h2⟩

/-- **Example 3.10.23 with Lemma 3.10.24 (i)** (vdV&W (2023), pp. 532–533), for a general
estimator and a set of levels `T`, in the book's setting: `A` nondecreasing with a continuous
positive derivative `f` on `[l − ε, u + ε]`, `ξ(T) ⊆ [l, u]`, `A(ξ_p) = p`. If
`r_n(X_n − A) ⇝ L` in `ℓ^∞(ℝ)`, `r_n → ∞`, with `L` tight and almost all its paths continuous
at every point of `[l, u]`, then `r_n(X_n⁻ − A⁻) ⇝ L ∘ φ'⁻¹` in `ℓ^∞(T)`,
`φ'(α)(p) = −α(ξ_p)/f(ξ_p)`, with the remainder `→ 0` in outer probability. -/
theorem weakConv_genInvLInf_of_deriv {T : Set ℝ} {ξ : ℝ → ℝ} {A : LInf ℝ} {f : ℝ → ℝ}
    {l u ε : ℝ} (hε : 0 < ε) (hmono : Monotone fun x => A x)
    (hA : ∀ x ∈ Icc (l - ε) (u + ε), HasDerivAt (fun x => A x) (f x) x)
    (hf : ContinuousOn f (Icc (l - ε) (u + ε))) (hfpos : ∀ x ∈ Icc (l - ε) (u + ε), 0 < f x)
    (hξ : ∀ p ∈ T, ξ p ∈ Icc l u) (hAξ : ∀ p ∈ T, A (ξ p) = p)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {X : ∀ n, Ω n → LInf ℝ}
    {L : Measure (LInf ℝ)} [IsProbabilityMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - A)) atTop L)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hpath : ∀ᵐ z ∂L, z ∈ unifContAtSubmodule (Icc l u)) :
    (∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | η < ‖r n • (genInvLInf T (X n ω) -
      genInvLInf T A) - genInvDeriv T ξ (fun p => f (ξ p)) (r n • (X n ω - A))‖}) atTop
        (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (genInvLInf T (X n ω) - genInvLInf T A)) atTop
      (L.map (genInvDeriv T ξ fun p => f (ξ p))) := by
  obtain ⟨a₀, ha₀, hfa₀⟩ : ∃ a₀ > 0, ∀ x ∈ Icc (l - ε) (u + ε), a₀ ≤ f x := by
    rcases (Icc (l - ε) (u + ε)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
      exact ⟨f x₀, hfpos x₀ hx₀, fun x hx => hmin hx⟩
  have ha : ∀ p ∈ T, a₀ ≤ f (ξ p) := fun p hp => hfa₀ _ ⟨by linarith [(hξ p hp).1],
    by linarith [(hξ p hp).2]⟩
  have hsub : ξ '' T ⊆ Icc l u := by rintro _ ⟨p, hp, rfl⟩; exact hξ p hp
  exact (hadamardDiff_genInvLInf_of_deriv hε hmono hA hf hfpos hξ hAξ).deltaMethod
    (continuous_genInvDeriv ha₀ ha) hr (fun _ _ => mem_univ _) hconv
    (exists_isCompact_subset_measure_compl_le (isClosed_unifContAtSubmodule _) htight
      (hpath.mono fun z hz => unifContAtSubmodule_mono hsub hz))

end GeneralEstimator

/-! ### Continuity of the variance functions at points without hazard jumps -/

section Hazard

/-- `|∫_{(−∞, t]} g dν − ∫_{(−∞, s]} g dν| ≤ M ν(s, t]` for `|g| ≤ M`. -/
theorem abs_setIntegral_Iic_sub_le {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ}
    (hg : Integrable g ν) {M : ℝ} (hM : ∀ u, |g u| ≤ M) {s t : ℝ} (hst : s ≤ t) :
    |∫ u in Iic t, g u ∂ν - ∫ u in Iic s, g u ∂ν| ≤ M * ν.real (Ioc s t) := by
  rw [← Iic_union_Ioc_eq_Iic hst, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hg.integrableOn hg.integrableOn, add_sub_cancel_left]
  have h : ‖∫ u in Ioc s t, g u ∂ν‖ ≤ M * ν.real (Ioc s t) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top ν _) fun x _ => by
      rw [Real.norm_eq_abs]; exact hM x
  rwa [Real.norm_eq_abs] at h

/-- `t ↦ ∫_{(−∞, t]} g dν` is continuous at every point that is not an atom of the finite
measure `ν`, for bounded integrable `g`. -/
theorem continuousAt_setIntegral_Iic {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ → ℝ}
    (hg : Integrable g ν) {M : ℝ} (hM : ∀ u, |g u| ≤ M) {ξ : ℝ} (hξ : ν {ξ} = 0) :
    ContinuousAt (fun t => ∫ u in Iic t, g u ∂ν) ξ := by
  have hI : (⋂ r > (0 : ℝ), Ioo (ξ - r) (ξ + r)) = {ξ} := by
    ext x
    simp only [mem_iInter, mem_Ioo, mem_singleton_iff]
    refine ⟨fun hx => ?_, fun hx r hr => by subst hx; constructor <;> linarith⟩
    by_contra hne
    have h := hx |x - ξ| (abs_pos.2 (sub_ne_zero.2 hne))
    rcases le_or_gt 0 (x - ξ) with h0 | h0
    · rw [abs_of_nonneg h0] at h; linarith [h.2]
    · rw [abs_of_neg h0] at h; linarith [h.1]
  have hlim : Tendsto (fun r => ν (Ioo (ξ - r) (ξ + r))) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_measure_biInter_gt (μ := ν) (s := fun r : ℝ => Ioo (ξ - r) (ξ + r))
      (a := 0) (fun r _ => measurableSet_Ioo.nullMeasurableSet)
      (fun i j _ hij => Ioo_subset_Ioo (by linarith) (by linarith))
      ⟨1, one_pos, measure_ne_top _ _⟩
    rw [hI, hξ] at h
    exact h
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hM0 : 0 < |M| + 1 := by positivity
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (div_pos hε hM0)))).and self_mem_nhdsWithin).exists
  have hr0' : 0 < r := hr0
  refine ⟨r, hr0', fun {t} ht => ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have hνr : ν.real (Ioo (ξ - r) (ξ + r)) < ε / (|M| + 1) := by
    rw [measureReal_def]; exact ENNReal.toReal_lt_of_lt_ofReal hr
  have key : ∀ s t, s ≤ t → Ioc s t ⊆ Ioo (ξ - r) (ξ + r) →
      |∫ u in Iic t, g u ∂ν - ∫ u in Iic s, g u ∂ν| < ε := by
    intro s t hst hsub
    have h1 := abs_setIntegral_Iic_sub_le hg hM hst
    have h2 : ν.real (Ioc s t) ≤ ν.real (Ioo (ξ - r) (ξ + r)) := measureReal_mono hsub
    have h3 : 0 ≤ ν.real (Ioc s t) := measureReal_nonneg
    have h4 : M ≤ |M| + 1 := by linarith [le_abs_self M]
    calc _ ≤ M * ν.real (Ioc s t) := h1
      _ ≤ (|M| + 1) * ν.real (Ioc s t) := mul_le_mul_of_nonneg_right h4 h3
      _ ≤ (|M| + 1) * ν.real (Ioo (ξ - r) (ξ + r)) := mul_le_mul_of_nonneg_left h2 hM0.le
      _ < (|M| + 1) * (ε / (|M| + 1)) := mul_lt_mul_of_pos_left hνr hM0
      _ = ε := by field_simp
  rw [abs_lt] at ht
  rcases le_total t ξ with htξ | htξ
  · rw [abs_sub_comm]
    exact key t ξ htξ fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact key ξ t htξ fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

/-- A point without a hazard jump is not an atom of the law `ν_τ` of the uncensored times. -/
theorem censUncMeasure_singleton_eq_zero_of_naJump (hτ : 0 < P.real (censRiskSet τ)) {ξ : ℝ}
    (hJ : naJump P τ ξ = 0) : censUncMeasure P τ {ξ} = 0 := by
  rw [naJump, div_eq_zero_iff] at hJ
  rcases hJ with h | h
  · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  · exact absurd h (censPair_snd_pos hτ ξ).ne'

/-- The Nelson–Aalen variance function `C = naVar` is continuous at every point without a
hazard jump. -/
theorem continuousAt_naVar_of_naJump (hτ : 0 < P.real (censRiskSet τ)) {ξ : ℝ}
    (hJ : naJump P τ ξ = 0) : ContinuousAt (naVar P τ) ξ := by
  set δ := P.real (censRiskSet τ) with hδ
  have hb : ∀ u, |(1 - naJump P τ u) * (((censPair P τ).2 u) ^ 2)⁻¹| ≤
      (1 + (censUncMeasure P τ).real univ * δ⁻¹) * δ⁻¹ ^ 2 := fun u => by
    have hJu : |naJump P τ u| ≤ (censUncMeasure P τ).real univ * δ⁻¹ := by
      rw [naJump, div_eq_mul_inv, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul (measureReal_mono (subset_univ _)) (abs_inv_censPair_snd_le hτ u)
        (abs_nonneg _) measureReal_nonneg
    rw [abs_mul]
    refine mul_le_mul ?_ (abs_inv_sq_censPair_snd_le hτ u) (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg measureReal_nonneg (inv_nonneg.2 hτ.le)))
    calc |1 - naJump P τ u| ≤ |1| + |naJump P τ u| := abs_sub _ _
      _ ≤ _ := by rw [abs_one]; linarith
  have hm : Measurable fun u => (1 - naJump P τ u) * (((censPair P τ).2 u) ^ 2)⁻¹ :=
    (measurable_const.sub (measurable_naJump P τ)).mul
      ((measurable_censPair_snd P τ).pow_const 2).inv
  show ContinuousAt (fun t => ∫ u in Iic t, (1 - naJump P τ u) * (((censPair P τ).2 u) ^ 2)⁻¹
    ∂censUncMeasure P τ) ξ
  exact continuousAt_setIntegral_Iic (Integrable.of_bound hm.aestronglyMeasurable _
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb u)) hb
    (censUncMeasure_singleton_eq_zero_of_naJump hτ hJ)

/-- The Greenwood integral `C̃ = greenwoodInt` is continuous at every point without a hazard
jump. -/
theorem continuousAt_greenwoodInt_of_naJump (hτ : 0 < P.real (censRiskSet τ)) {ξ : ℝ}
    (hJ : naJump P τ ξ = 0) : ContinuousAt (greenwoodInt P τ) ξ := by
  set δ := P.real (censRiskSet τ) with hδ
  have hb : ∀ u, |(1 - naJump P τ u)⁻¹ * (((censPair P τ).2 u) ^ 2)⁻¹| ≤
      (δ⁻¹ + |kmWeight P τ τ|) * δ⁻¹ ^ 2 := fun u => by
    have hk := abs_kmWeight_le hτ u
    unfold kmWeight at hk
    rw [abs_mul]
    exact mul_le_mul hk (abs_inv_sq_censPair_snd_le hτ u) (abs_nonneg _)
      (add_nonneg (inv_nonneg.2 hτ.le) (abs_nonneg _))
  have hm : Measurable fun u => (1 - naJump P τ u)⁻¹ * (((censPair P τ).2 u) ^ 2)⁻¹ :=
    (measurable_const.sub (measurable_naJump P τ)).inv.mul
      ((measurable_censPair_snd P τ).pow_const 2).inv
  show ContinuousAt (fun t => ∫ u in Iic t, (1 - naJump P τ u)⁻¹ * (((censPair P τ).2 u) ^ 2)⁻¹
    ∂censUncMeasure P τ) ξ
  exact continuousAt_setIntegral_Iic (Integrable.of_bound hm.aestronglyMeasurable _
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb u)) hb
    (censUncMeasure_singleton_eq_zero_of_naJump hτ hJ)

/-- The cumulative hazard of the stopped pair: `Λ(t) = ∫_{(−∞, t]} dν_τ / H̄`. -/
theorem nelsonAalenMap_censPair_apply (hτ : 0 < P.real (censRiskSet τ)) (t : ℝ) :
    nelsonAalenMap (censPair P τ) t =
      ∫ u in Iic t, ((censPair P τ).2 u)⁻¹ ∂censUncMeasure P τ := by
  have e1 : ⇑(censPair P τ).1 = fun u => 1 * (censUncMeasure P τ).real (Iic u) :=
    funext fun u => by rw [one_mul]; exact censPair_fst_apply P τ u
  rw [coe_nelsonAalenMap_of_inv (p := censPair P τ) hτ censPair_hB]
  dsimp only
  rw [e1, stieltjesInt_measureReal_Iic _ 1 measurableSet_Iic, one_mul]

/-- The cumulative hazard `Λ` of the stopped pair is nondecreasing. -/
theorem monotone_nelsonAalenMap_censPair (hτ : 0 < P.real (censRiskSet τ)) :
    Monotone ⇑(nelsonAalenMap (censPair P τ)) := by
  intro s t hst
  rw [nelsonAalenMap_censPair_apply hτ, nelsonAalenMap_censPair_apply hτ]
  have hint : Integrable (fun u => ((censPair P τ).2 u)⁻¹) (censUncMeasure P τ) :=
    Integrable.of_bound (measurable_censPair_snd P τ).inv.aestronglyMeasurable _
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact abs_inv_censPair_snd_le hτ u)
  exact setIntegral_mono_set hint.integrableOn
    (Eventually.of_forall fun u => inv_nonneg.2 (censPair_snd_pos hτ u).le)
    (Eventually.of_forall fun _ hu => (Iic_subset_Iic.2 hst) hu)

/-- Continuity of `Λ` at `ξ` rules out a hazard jump at `ξ`. -/
theorem naJump_eq_zero_of_continuousAt_nelsonAalenMap (hτ : 0 < P.real (censRiskSet τ))
    {ξ : ℝ} (hΛ : ContinuousAt (⇑(nelsonAalenMap (censPair P τ))) ξ) : naJump P τ ξ = 0 := by
  have hA := boundedVariationOn_neg_nelsonAalenMap_censPair hτ
  have h1 := vectorMeasure_neg_nelsonAalenMap_singleton hτ hA ξ
  have hc : ContinuousAt (⇑(-nelsonAalenMap (censPair P τ))) ξ := by
    rw [FunLike.coe_neg]; exact hΛ.neg
  rw [vectorMeasure_singleton_eq_jumpSize hA ξ, jumpSize, hc.continuousWithinAt.leftLim_eq,
    hc.continuousWithinAt.rightLim_eq, sub_self] at h1
  linarith

/-- Continuity of `S = φ(−Λ)` at `ξ` with `S(ξ) ≠ 0` rules out a hazard jump at `ξ`
(`S(ξ) = S(ξ−)(1 − ΔΛ(ξ))`). -/
theorem naJump_eq_zero_of_continuousAt_kaplanMeierMap (hτ : 0 < P.real (censRiskSet τ))
    {ξ : ℝ} (hS : ContinuousAt (⇑(kaplanMeierMap (censPair P τ))) ξ)
    (hS0 : kaplanMeierMap (censPair P τ) ξ ≠ 0) : naJump P τ ξ = 0 := by
  have hA := boundedVariationOn_neg_nelsonAalenMap_censPair hτ
  have h := prodInt_eq_leftLim_mul hA ξ
  rw [vectorMeasure_neg_nelsonAalenMap_singleton hτ hA ξ] at h
  unfold kaplanMeierMap at hS hS0
  rw [hS.continuousWithinAt.leftLim_eq] at h
  have h2 : prodInt (-nelsonAalenMap (censPair P τ)) ξ * naJump P τ ξ = 0 := by
    linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left hS0

end Hazard

/-! ### The inverse of the Nelson–Aalen estimator -/

section NelsonAalenQuantile

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

/-- **The Nelson–Aalen limit and its paths**: for `H̄(τ) > 0`, the weak limit `L'` of
`√n(Λ̂_n − Λ)` in `ℓ^∞(ℝ)` is tight, its coordinate process is centered Gaussian with kernel
`C(s ∧ t)`, `C = naVar`, and, being the law of `B ∘ C` for a Brownian motion `B` with
continuous paths (`eq_map_timeChangePath`), it is concentrated on `unifContAtSubmodule S`
whenever `C` is continuous at every point of a compact `K ⊇ S`. -/
theorem exists_nelsonAalen_limit_ae_mem [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L' : Measure (LInf ℝ), IsProbabilityMeasure L' ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) atTop L' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L' K) ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t) (fun s t => naVar P τ (min s t))
        L' ∧
      ∀ K S : Set ℝ, IsCompact K → S ⊆ K → (∀ y ∈ K, ContinuousAt (naVar P τ) y) →
        ∀ᵐ z ∂L', z ∈ unifContAtSubmodule S := by
  obtain ⟨L, -, -, -, hNA, htight, hGP⟩ := weakConv_nelsonAalen_censored_gaussianProcess hτ
  have hprob := hNA.isProbabilityMeasure
  obtain ⟨Ω, _, Q, B, hQ, hBm, hBc, -, hB⟩ := exists_isBrownianReal
  obtain ⟨hmono, hnn⟩ := monotone_naVar hτ
  have hGP1 : IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
      (fun s t => (fun _ : ℝ => (1 : ℝ)) s * (fun _ : ℝ => (1 : ℝ)) t * naVar P τ (min s t))
      (L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2)) :=
    ⟨hGP.isGaussianProcess, hGP.integral_eq_zero, fun s t => by
      simp only [one_mul]; exact hGP.covariance_eq s t⟩
  obtain ⟨hmeas, heq⟩ := eq_map_timeChangePath hGP1 htight hmono hnn (A := 1)
    (fun _ => by simp) (naVar_le hτ) hB.toIsPreBrownianReal hBm hBc
  refine ⟨_, hprob, hNA, htight, hGP, fun K S hK hSK hC => ?_⟩
  rw [heq]
  exact ae_mem_unifContAtSubmodule_map hmeas hK hSK fun ω y hy =>
    continuousAt_timeChangePath (hBc ω) continuousAt_const (hC y hy)

/-- **Example 3.10.23: the inverse of the Nelson–Aalen estimator at one level** (vdV&W (2023),
p. 532, with Example 3.10.20, pp. 529–530, and Lemma 3.10.21, p. 531). For i.i.d. censored
observations with law `P` and `H̄(τ) > 0`, let `Λ` be the cumulative hazard of the pair stopped
at `τ` and `Λ̂_n` the Nelson–Aalen estimator. If `Λ` is differentiable at `ξ` with
`Λ'(ξ) = a > 0` and `Λ(ξ) = p`, then `Λ⁻(p) = ξ`, and with `L'` the limit law of
`√n(Λ̂_n − Λ)` (centered Gaussian with kernel `C(s ∧ t)`, `C = naVar`; almost all paths
continuous at `ξ`): `√n(Λ̂_n⁻(p) − ξ) + √n(Λ̂_n − Λ)(ξ)/a → 0` in outer probability and
`√n(Λ̂_n⁻(p) − ξ) ⇝ −Z(ξ)/a`, `Z ∼ L'`, which is `N(0, C(ξ)/a²)`. -/
theorem weakConv_nelsonAalenQuantile [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ)) {p ξ a : ℝ} (ha : 0 < a)
    (hΛ : HasDerivAt (⇑(nelsonAalenMap (censPair P τ))) a ξ)
    (hΛξ : nelsonAalenMap (censPair P τ) ξ = p) :
    genInvAt p (nelsonAalenMap (censPair P τ)) = ξ ∧
    ∃ L' : Measure (LInf ℝ), IsProbabilityMeasure L' ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) atTop L' ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t) (fun s t => naVar P τ (min s t))
        L' ∧
      (∀ᵐ z ∂L', ContinuousAt (fun x => z x) ξ) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε < ‖Real.sqrt n •
        (genInvAt p (nelsonAalenMap (censEmpPair τ n ω)) - ξ) - -(Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) ξ / a‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (genInvAt p (nelsonAalenMap (censEmpPair τ n ω)) - ξ))
        atTop (L'.map fun z => -z ξ / a) ∧
      L'.map (fun z => -z ξ / a) = gaussianReal 0 (naVar P τ ξ / a ^ 2).toNNReal := by
  obtain ⟨L', hprob, hNA, htight, hGP, hae⟩ := exists_nelsonAalen_limit_ae_mem hτ
  have hC := continuousAt_naVar_of_naJump hτ
    (naJump_eq_zero_of_continuousAt_nelsonAalenMap hτ hΛ.continuousAt)
  have hpath : ∀ᵐ z ∂L', ContinuousAt (fun x => z x) ξ :=
    (hae {ξ} {ξ} isCompact_singleton subset_rfl fun y hy => by
      rw [mem_singleton_iff.1 hy]; exact hC).mono fun z hz =>
        mem_unifContAtSubmodule_singleton.1 hz
  obtain ⟨hAp, h1, h2⟩ := weakConv_genInvAt_of_monotone ha
    (monotone_nelsonAalenMap_censPair hτ) hΛ hΛξ tendsto_sqrt_natCast_atTop_atTop hNA htight
    hpath
  refine ⟨hAp, L', hprob, hNA, hGP, hpath, h1, h2, ?_⟩
  have e : (fun z : LInf ℝ => -z ξ / a) = fun z => (-a⁻¹) * z ξ := funext fun z => by ring
  rw [e, map_const_mul_apply_eq_gaussianReal hGP ξ (-a⁻¹)]
  congr 2
  simp only [min_self]
  ring

/-- **Example 3.10.23 with Lemma 3.10.24 (i): the inverse Nelson–Aalen process** (vdV&W (2023),
pp. 532–533). Under `H̄(τ) > 0`, if `Λ` has a continuous positive derivative `λ` on
`[l − ε, u + ε]`, `ξ(T) ⊆ [l, u]` and `Λ(ξ_p) = p` for `p ∈ T`, then
`√n(Λ̂_n⁻ − Λ⁻) ⇝ φ'(Z)` in `ℓ^∞(T)`, `φ'(α)(p) = −α(ξ_p)/λ(ξ_p)`, `Z ∼ L'` the
Nelson–Aalen limit (almost all of whose paths are continuous on `[l, u]`), with the remainder
`→ 0` in outer probability. -/
theorem weakConv_nelsonAalenQuantileProcess [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ)) {T : Set ℝ}
    {ξ lam : ℝ → ℝ} {l u ε : ℝ} (hε : 0 < ε)
    (hΛ : ∀ x ∈ Icc (l - ε) (u + ε), HasDerivAt (⇑(nelsonAalenMap (censPair P τ))) (lam x) x)
    (hlam : ContinuousOn lam (Icc (l - ε) (u + ε)))
    (hlampos : ∀ x ∈ Icc (l - ε) (u + ε), 0 < lam x) (hξ : ∀ p ∈ T, ξ p ∈ Icc l u)
    (hΛξ : ∀ p ∈ T, nelsonAalenMap (censPair P τ) (ξ p) = p) :
    ∃ L' : Measure (LInf ℝ), IsProbabilityMeasure L' ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) atTop L' ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t) (fun s t => naVar P τ (min s t))
        L' ∧
      (∀ᵐ z ∂L', z ∈ unifContAtSubmodule (Icc l u)) ∧
      (∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => canonLaw P {ω | η < ‖Real.sqrt n •
        (genInvLInf T (nelsonAalenMap (censEmpPair τ n ω)) -
          genInvLInf T (nelsonAalenMap (censPair P τ))) -
          genInvDeriv T ξ (fun p => lam (ξ p)) (Real.sqrt n •
            (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ)))‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (genInvLInf T (nelsonAalenMap (censEmpPair τ n ω)) -
          genInvLInf T (nelsonAalenMap (censPair P τ)))) atTop
        (L'.map (genInvDeriv T ξ fun p => lam (ξ p))) := by
  obtain ⟨L', hprob, hNA, htight, hGP, hae⟩ := exists_nelsonAalen_limit_ae_mem hτ
  have hpath := hae (Icc l u) (Icc l u) isCompact_Icc subset_rfl fun y hy =>
    continuousAt_naVar_of_naJump hτ (naJump_eq_zero_of_continuousAt_nelsonAalenMap hτ
      (hΛ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt)
  obtain ⟨h1, h2⟩ := weakConv_genInvLInf_of_deriv hε (monotone_nelsonAalenMap_censPair hτ) hΛ
    hlam hlampos hξ hΛξ tendsto_sqrt_natCast_atTop_atTop hNA htight hpath
  exact ⟨L', hprob, hNA, hGP, hpath, h1, h2⟩

end NelsonAalenQuantile

/-! ### Quantiles of the Kaplan–Meier estimator -/

section KaplanMeierQuantile

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {τ : ℝ}

/-- **The Kaplan–Meier limit and its paths**: for `H̄(τ) > 0`, the weak limit `L'` of
`√n(Ŝ_n − S)` in `ℓ^∞(ℝ)` is tight, its coordinate process is centered Gaussian with the
Greenwood kernel, and, being the law of `S · (B ∘ C̃)` for a Brownian motion `B` with continuous
paths, it is concentrated on `unifContAtSubmodule S₀` whenever `S` and `C̃ = greenwoodInt` are
continuous at every point of a compact `K ⊇ S₀`. -/
theorem exists_kaplanMeier_limit_ae_mem [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L' : Measure (LInf ℝ), IsProbabilityMeasure L' ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - kaplanMeierMap (censPair P τ))) atTop L' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L' K) ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
        (fun s t => kaplanMeierMap (censPair P τ) s * kaplanMeierMap (censPair P τ) t *
          greenwoodInt P τ (min s t)) L' ∧
      ∀ K S₀ : Set ℝ, IsCompact K → S₀ ⊆ K →
        (∀ y ∈ K, ContinuousAt (⇑(kaplanMeierMap (censPair P τ))) y ∧
          ContinuousAt (greenwoodInt P τ) y) →
        ∀ᵐ z ∂L', z ∈ unifContAtSubmodule S₀ := by
  obtain ⟨L, -, -, -, hKM, htight, hGP⟩ := weakConv_kaplanMeier_censored_gaussianProcess hτ
  have hprob := hKM.isProbabilityMeasure
  obtain ⟨Ω, _, Q, B, hQ, hBm, hBc, -, hB⟩ := exists_isBrownianReal
  obtain ⟨hmeas, heq⟩ := eq_map_timeChangePath hGP htight (monotone_greenwoodInt hτ).1
    (monotone_greenwoodInt hτ).2 (fun t => abs_apply_le_norm _ t) (greenwoodInt_le hτ)
    hB.toIsPreBrownianReal hBm hBc
  refine ⟨_, hprob, hKM, htight, hGP, fun K S₀ hK hSK hC => ?_⟩
  rw [heq]
  exact ae_mem_unifContAtSubmodule_map hmeas hK hSK fun ω y hy =>
    continuousAt_timeChangePath (hBc ω) (hC y hy).1 (hC y hy).2

/-- **Example 3.10.23: the quantile of the Kaplan–Meier estimator at one level** (vdV&W (2023),
p. 532, with Example 3.10.33, p. 540, and Lemma 3.10.21, p. 531). For i.i.d. censored
observations with law `P` and `H̄(τ) > 0`, let `S = φ(−Λ)` be the Kaplan–Meier functional of
the pair stopped at `τ`, `Ŝ_n` the Kaplan–Meier estimator and `F̂_n = 1 − Ŝ_n`. If `S` is
nonincreasing, `F = 1 − S` is differentiable at `ξ` with `F'(ξ) = f > 0` and `F(ξ) = p < 1`,
then `F⁻(p) = ξ`, and with `L'` the limit law of `√n(Ŝ_n − S)` (Greenwood kernel; almost all
paths continuous at `ξ`): `√n(F̂_n⁻(p) − ξ) − √n(Ŝ_n − S)(ξ)/f → 0` in outer probability and
`√n(F̂_n⁻(p) − ξ) ⇝ Z(ξ)/f`, `Z ∼ L'`, which is `N(0, (1 − p)² C̃(ξ)/f²)`,
`C̃ = greenwoodInt`. -/
theorem weakConv_kaplanMeierQuantile [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ))
    (hanti : Antitone ⇑(kaplanMeierMap (censPair P τ))) {p ξ f : ℝ} (hp : p < 1) (hf : 0 < f)
    (hF : HasDerivAt (fun t => 1 - kaplanMeierMap (censPair P τ) t) f ξ)
    (hFξ : 1 - kaplanMeierMap (censPair P τ) ξ = p) :
    genInvAt p (oneLInf - kaplanMeierMap (censPair P τ)) = ξ ∧
    ∃ L' : Measure (LInf ℝ), IsProbabilityMeasure L' ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - kaplanMeierMap (censPair P τ))) atTop L' ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
        (fun s t => kaplanMeierMap (censPair P τ) s * kaplanMeierMap (censPair P τ) t *
          greenwoodInt P τ (min s t)) L' ∧
      (∀ᵐ z ∂L', ContinuousAt (fun x => z x) ξ) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε < ‖Real.sqrt n •
        (genInvAt p (oneLInf - kaplanMeierMap (censEmpPair τ n ω)) - ξ) - (Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - kaplanMeierMap (censPair P τ))) ξ / f‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n •
        (genInvAt p (oneLInf - kaplanMeierMap (censEmpPair τ n ω)) - ξ)) atTop
        (L'.map fun z => z ξ / f) ∧
      L'.map (fun z => z ξ / f) =
        gaussianReal 0 ((1 - p) ^ 2 * greenwoodInt P τ ξ / f ^ 2).toNNReal := by
  set S := kaplanMeierMap (censPair P τ) with hSdef
  obtain ⟨L', hprob, hKM, htight, hGP, hae⟩ := exists_kaplanMeier_limit_ae_mem hτ
  have hFS : (fun t => 1 - S t) = ⇑(oneLInf - S) :=
    funext fun t => by rw [FunLike.coe_sub, Pi.sub_apply, coe_oneLInf]
  have hSξ : S ξ = 1 - p := by linarith
  have hScont : ContinuousAt (⇑S) ξ := by
    have h : ContinuousAt (fun t => 1 - (1 - S t)) ξ := continuousAt_const.sub hF.continuousAt
    simpa only [sub_sub_cancel] using h
  have hC := continuousAt_greenwoodInt_of_naJump hτ
    (naJump_eq_zero_of_continuousAt_kaplanMeierMap hτ hScont (by rw [hSξ]; linarith))
  have hpathS : ∀ᵐ z ∂L', z ∈ unifContAtSubmodule {ξ} :=
    hae {ξ} {ξ} isCompact_singleton subset_rfl fun y hy => by
      rw [mem_singleton_iff.1 hy]; exact ⟨hScont, hC⟩
  have hpath : ∀ᵐ z ∂L', ContinuousAt (fun x => z x) ξ :=
    hpathS.mono fun z hz => mem_unifContAtSubmodule_singleton.1 hz
  have hneg : Measurable (Neg.neg : LInf ℝ → LInf ℝ) := continuous_neg.measurable
  have hpathN : ∀ᵐ z ∂(L'.map Neg.neg), ContinuousAt (fun x => z x) ξ :=
    (ae_map_neg_mem_unifContAtSubmodule hpathS).mono fun z hz =>
      mem_unifContAtSubmodule_singleton.1 hz
  have htightN := isTight_map_of_continuousOn htight isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) continuous_neg.continuousOn
  have hmonoF : Monotone (⇑(oneLInf - S)) := by
    rw [← hFS]; exact fun s t hst => sub_le_sub_left (hanti hst) 1
  have hFd : HasDerivAt (⇑(oneLInf - S)) f ξ := by rw [← hFS]; exact hF
  have hFξ' : (oneLInf - S) ξ = p := by
    show (⇑(oneLInf - S)) ξ = p
    rw [← hFS]; exact hFξ
  obtain ⟨hAp, h1, h2⟩ := weakConv_genInvAt_of_monotone
    (X := fun n ω => oneLInf - kaplanMeierMap (censEmpPair τ n ω)) hf hmonoF hFd hFξ'
    tendsto_sqrt_natCast_atTop_atTop (weakConv_const_sub_smul hKM) htightN hpathN
  have hlaw : (L'.map Neg.neg).map (fun z => -z ξ / f) = L'.map fun z => z ξ / f := by
    have hm : Measurable fun z : LInf ℝ => -z ξ / f :=
      ((continuous_apply_linf ξ).neg.div_const f).measurable
    rw [Measure.map_map hm hneg]
    congr 1
    funext z
    simp only [Function.comp_apply, FunLike.coe_neg, Pi.neg_apply, neg_neg]
  have e : ∀ (n : ℕ) (ω : ℕ → ℝ × Bool),
      Real.sqrt n • ((oneLInf - kaplanMeierMap (censEmpPair τ n ω)) - (oneLInf - S)) =
        -(Real.sqrt n • (kaplanMeierMap (censEmpPair τ n ω) - S)) :=
    fun n ω => by rw [sub_sub_sub_cancel_left, smul_sub, smul_sub, neg_sub]
  simp only [e, FunLike.coe_neg, Pi.neg_apply, neg_neg] at h1
  refine ⟨hAp, L', hprob, hKM, hGP, hpath, h1, hlaw ▸ h2, ?_⟩
  have e2 : (fun z : LInf ℝ => z ξ / f) = fun z => f⁻¹ * z ξ := funext fun z => by ring
  rw [e2, map_const_mul_apply_eq_gaussianReal hGP ξ f⁻¹]
  congr 2
  simp only [min_self]
  rw [hSξ]
  ring

/-- **Example 3.10.23 with Lemma 3.10.24 (i): the Kaplan–Meier quantile process** (vdV&W (2023),
pp. 532–533, with Example 3.10.33, p. 540). Under `H̄(τ) > 0`, if `S` is nonincreasing,
`F = 1 − S` has a continuous positive derivative `f` on `[l − ε, u + ε]`, `ξ(T) ⊆ [l, u]`,
`F(ξ_p) = p` for `p ∈ T` and `S(u) > 0`, then `√n(F̂_n⁻ − F⁻) ⇝ φ'(−Z)` in `ℓ^∞(T)`,
`φ'(α)(p) = −α(ξ_p)/f(ξ_p)`, `Z ∼ L'` the Kaplan–Meier limit (almost all of whose paths are
continuous on `[l, u]`), with the remainder `→ 0` in outer probability. -/
theorem weakConv_kaplanMeierQuantileProcess [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hτ : 0 < P.real (censRiskSet τ))
    (hanti : Antitone ⇑(kaplanMeierMap (censPair P τ))) {T : Set ℝ} {ξ f : ℝ → ℝ}
    {l u ε : ℝ} (hε : 0 < ε)
    (hF : ∀ x ∈ Icc (l - ε) (u + ε),
      HasDerivAt (fun t => 1 - kaplanMeierMap (censPair P τ) t) (f x) x)
    (hf : ContinuousOn f (Icc (l - ε) (u + ε))) (hfpos : ∀ x ∈ Icc (l - ε) (u + ε), 0 < f x)
    (hξ : ∀ p ∈ T, ξ p ∈ Icc l u)
    (hFξ : ∀ p ∈ T, 1 - kaplanMeierMap (censPair P τ) (ξ p) = p)
    (hSu : 0 < kaplanMeierMap (censPair P τ) u) :
    ∃ L' : Measure (LInf ℝ), IsProbabilityMeasure L' ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - kaplanMeierMap (censPair P τ))) atTop L' ∧
      IsCenteredGaussianProcess (fun t (z : LInf ℝ) => z t)
        (fun s t => kaplanMeierMap (censPair P τ) s * kaplanMeierMap (censPair P τ) t *
          greenwoodInt P τ (min s t)) L' ∧
      (∀ᵐ z ∂L', z ∈ unifContAtSubmodule (Icc l u)) ∧
      (∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => canonLaw P {ω | η < ‖Real.sqrt n •
        (genInvLInf T (oneLInf - kaplanMeierMap (censEmpPair τ n ω)) -
          genInvLInf T (oneLInf - kaplanMeierMap (censPair P τ))) -
          genInvDeriv T ξ (fun p => f (ξ p)) (Real.sqrt n •
            ((oneLInf - kaplanMeierMap (censEmpPair τ n ω)) -
              (oneLInf - kaplanMeierMap (censPair P τ))))‖}) atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n •
        (genInvLInf T (oneLInf - kaplanMeierMap (censEmpPair τ n ω)) -
          genInvLInf T (oneLInf - kaplanMeierMap (censPair P τ)))) atTop
        ((L'.map Neg.neg).map (genInvDeriv T ξ fun p => f (ξ p))) := by
  set S := kaplanMeierMap (censPair P τ) with hSdef
  obtain ⟨L', hprob, hKM, htight, hGP, hae⟩ := exists_kaplanMeier_limit_ae_mem hτ
  have hFS : (fun t => 1 - S t) = ⇑(oneLInf - S) :=
    funext fun t => by rw [FunLike.coe_sub, Pi.sub_apply, coe_oneLInf]
  have hcont : ∀ x ∈ Icc (l - ε) (u + ε), ContinuousAt (⇑S) x := fun x hx => by
    have h : ContinuousAt (fun t => 1 - (1 - S t)) x :=
      continuousAt_const.sub (hF x hx).continuousAt
    simpa only [sub_sub_cancel] using h
  have hpath : ∀ᵐ z ∂L', z ∈ unifContAtSubmodule (Icc l u) :=
    hae (Icc l u) (Icc l u) isCompact_Icc subset_rfl fun y hy => by
      have hy' : y ∈ Icc (l - ε) (u + ε) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨hcont y hy', continuousAt_greenwoodInt_of_naJump hτ
        (naJump_eq_zero_of_continuousAt_kaplanMeierMap hτ (hcont y hy')
          (hSu.trans_le (hanti hy.2)).ne')⟩
  have hneg : Measurable (Neg.neg : LInf ℝ → LInf ℝ) := continuous_neg.measurable
  have htightN := isTight_map_of_continuousOn htight isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) continuous_neg.continuousOn
  have hmonoF : Monotone (⇑(oneLInf - S)) := by
    rw [← hFS]; exact fun s t hst => sub_le_sub_left (hanti hst) 1
  have hFd : ∀ x ∈ Icc (l - ε) (u + ε), HasDerivAt (⇑(oneLInf - S)) (f x) x := fun x hx => by
    rw [← hFS]; exact hF x hx
  have hFξ' : ∀ p ∈ T, (oneLInf - S) (ξ p) = p := fun p hp => by
    show (⇑(oneLInf - S)) (ξ p) = p
    rw [← hFS]; exact hFξ p hp
  obtain ⟨h1, h2⟩ := weakConv_genInvLInf_of_deriv
    (X := fun n ω => oneLInf - kaplanMeierMap (censEmpPair τ n ω)) hε hmonoF hFd hf hfpos hξ
    hFξ' tendsto_sqrt_natCast_atTop_atTop (weakConv_const_sub_smul hKM) htightN
    (ae_map_neg_mem_unifContAtSubmodule hpath)
  exact ⟨L', hprob, hKM, hGP, hpath, h1, h2⟩

end KaplanMeierQuantile

/-! ### Kaplan–Meier quantiles under independent censoring -/

section KaplanMeierQuantileFG

/-- **Example 3.10.23: the quantiles of the Kaplan–Meier estimator under independent
censoring** (vdV&W (2023), p. 532, with Example 3.10.33, p. 540: `X ∼ F` and `C ∼ G`
independent). For i.i.d. observations from `censLaw F G` with `H̄(τ) > 0`, the Kaplan–Meier
estimator `F̂_n = 1 − Ŝ_n` (of the pair stopped at `τ`) estimates `F(· ∧ τ)`. If `F` is
differentiable at `ξ < τ` with `F'(ξ) = f > 0` and `F(ξ) = p`, then `√n(F̂_n⁻(p) − ξ) ⇝ Z(ξ)/f`
with `Z ∼ L'` the Kaplan–Meier limit, and `Z(ξ)/f` is
`N(0, (1 − p)² ∫_{(−∞, ξ]} dF/((1 − F)(1 − F_−)(1 − G_−)) / f²)`. -/
theorem weakConv_kaplanMeierQuantile_censLaw [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (F G : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] {τ : ℝ} (hτ : 0 < (censLaw F G).real (censRiskSet τ))
    {p ξ f : ℝ} (hf : 0 < f) (hFd : HasDerivAt (cdf F) f ξ) (hFξ : cdf F ξ = p)
    (hξτ : ξ < τ) :
    ⇑(oneLInf - kaplanMeierMap (censPair (censLaw F G) τ)) = (fun t => cdf F (min t τ)) ∧
    genInvAt p (oneLInf - kaplanMeierMap (censPair (censLaw F G) τ)) = ξ ∧
    ∃ L' : Measure (LInf ℝ), IsProbabilityMeasure L' ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw F G))
        (fun n ω => Real.sqrt n • (kaplanMeierMap (censEmpPair τ n ω) -
          kaplanMeierMap (censPair (censLaw F G) τ))) atTop L' ∧
      (∀ᵐ z ∂L', ContinuousAt (fun x => z x) ξ) ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw F G)) (fun n ω => Real.sqrt n •
        (genInvAt p (oneLInf - kaplanMeierMap (censEmpPair τ n ω)) - ξ)) atTop
        (L'.map fun z => z ξ / f) ∧
      L'.map (fun z => z ξ / f) = gaussianReal 0 ((1 - p) ^ 2 *
        (∫ u in Iic ξ, (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F) /
          f ^ 2).toNNReal := by
  have hS := kaplanMeierMap_censPair_censLaw_apply hτ
  have hcoe : ⇑(oneLInf - kaplanMeierMap (censPair (censLaw F G) τ)) =
      fun t => cdf F (min t τ) :=
    funext fun t => by rw [FunLike.coe_sub, Pi.sub_apply, coe_oneLInf, hS]; ring
  have hanti : Antitone ⇑(kaplanMeierMap (censPair (censLaw F G) τ)) := fun s t hst => by
    rw [hS, hS]; linarith [monotone_cdf F (min_le_min_right τ hst)]
  have hfun : (fun t => 1 - kaplanMeierMap (censPair (censLaw F G) τ) t) =
      fun t => cdf F (min t τ) := funext fun t => by rw [hS]; ring
  have hF : HasDerivAt (fun t => 1 - kaplanMeierMap (censPair (censLaw F G) τ) t) f ξ := by
    rw [hfun]
    exact hFd.congr_of_eventuallyEq ((eventually_lt_nhds hξτ).mono fun t ht => by
      simp only [min_eq_left ht.le])
  have hFξ' : 1 - kaplanMeierMap (censPair (censLaw F G) τ) ξ = p := by
    rw [hS, min_eq_left hξτ.le, sub_sub_cancel, hFξ]
  have hp : p < 1 := by
    obtain ⟨hFτ, -⟩ := pos_of_censLaw_pos hτ
    rw [← hFξ, cdf_eq_real]
    have hdisj : Disjoint (Iic ξ) (Ici τ) := Set.disjoint_left.2 fun x hx hx' => by
      simp only [mem_Iic, mem_Ici] at hx hx'; linarith
    have h1 := measureReal_union (μ := F) hdisj measurableSet_Ici (measure_ne_top _ _)
      (measure_ne_top _ _)
    have h2 : F.real (Iic ξ ∪ Ici τ) ≤ 1 := measureReal_le_one
    linarith
  obtain ⟨hAp, L', hprob, hKM, -, hpath, -, h2, hG⟩ :=
    weakConv_kaplanMeierQuantile hτ hanti hp hf hF hFξ'
  refine ⟨hcoe, hAp, L', hprob, hKM, hpath, h2, ?_⟩
  rw [hG, greenwoodInt_censLaw hτ, min_eq_left hξτ.le]

end KaplanMeierQuantileFG

/-! ### Non-vacuity -/

section NonVacuity

/-- The uniform distribution function on `[0, 1]` has derivative `1` inside the interval. -/
theorem hasDerivAt_cdf_unifUnitIcc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (cdf unifUnitIcc) 1 t := by
  refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [cdf_unifUnitIcc ⟨hs.1.le, hs.2.le⟩, id]

private theorem quantSurv_unif_pos : 0 < unifUnitIcc.real (Ici (3 / 4)) := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [Measure.restrict_apply measurableSet_Ici]
  refine (lt_of_lt_of_le ?_ (measure_mono (show Icc (3 / 4 : ℝ) 1 ⊆
    Ici (3 / 4) ∩ Icc 0 1 from fun x hx => ⟨hx.1, by linarith [hx.1], hx.2⟩))).ne'
  rw [Real.volume_Icc]
  norm_num

private theorem quantSurv_dirac_pos : 0 < (Measure.dirac (1 : ℝ)).real (Ici (3 / 4)) := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
    indicator_of_mem (show (1 : ℝ) ∈ Ici (3 / 4) by norm_num)]
  norm_num

/-- `weakConv_kaplanMeierQuantile_censLaw` (hence `weakConv_kaplanMeierQuantile`) applies to the
median `ξ = 1/2` of the uniform law on `[0, 1]`, censored at the fixed time `1`
(`G = δ_1`), with `τ = 3/4`. -/
example [MeasurableSpace (LInf ℝ × LInf ℝ)] [BorelSpace (LInf ℝ × LInf ℝ)] : True := by
  have _ := weakConv_kaplanMeierQuantile_censLaw unifUnitIcc (Measure.dirac 1)
    (censLaw_pos quantSurv_unif_pos quantSurv_dirac_pos) one_pos
    (hasDerivAt_cdf_unifUnitIcc ⟨by norm_num, by norm_num⟩)
    (cdf_unifUnitIcc ⟨by norm_num, by norm_num⟩) (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  trivial

/-- `weakConv_nelsonAalenQuantile` applies to the same law at `ξ = 1/2`, `p = Λ(1/2)`: the law of
the uncensored times has no atoms, so `Λ` is continuous, `S = exp(−Λ + Λ(−∞))`
(`prodInt_eq_exp_limUnder_of_continuous`), and `S(t) = 1 − t` on `(0, 3/4)` gives
`Λ(t) = Λ(−∞) − log(1 − t)` there, so `Λ'(1/2) = 2`. -/
example [MeasurableSpace (LInf ℝ × LInf ℝ)] [BorelSpace (LInf ℝ × LInf ℝ)] : True := by
  have hτ : 0 < (censLaw unifUnitIcc (Measure.dirac 1)).real (censRiskSet (3 / 4)) :=
    censLaw_pos quantSurv_unif_pos quantSurv_dirac_pos
  have hν : ∀ x, censUncMeasure (censLaw unifUnitIcc (Measure.dirac 1)) (3 / 4) {x} = 0 := by
    intro x
    rcases le_or_gt x (3 / 4) with hx | hx
    · refine (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ?_
      rw [censUncMeasure_censLaw_real_singleton _ _ hx]
      have h0 : unifUnitIcc.real {x} = 0 := by
        rw [measureReal_def, Measure.restrict_apply (measurableSet_singleton x),
          measure_mono_null inter_subset_left (Real.volume_singleton), ENNReal.toReal_zero]
      rw [h0, zero_mul]
    · exact measure_mono_null (singleton_subset_iff.2 hx) (censUncMeasure_Ioi _ _)
  have hint : Integrable (fun u => ((censPair (censLaw unifUnitIcc (Measure.dirac 1))
      (3 / 4)).2 u)⁻¹) (censUncMeasure (censLaw unifUnitIcc (Measure.dirac 1)) (3 / 4)) :=
    Integrable.of_bound (measurable_censPair_snd _ _).inv.aestronglyMeasurable _
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact abs_inv_censPair_snd_le hτ u)
  have hcont : Continuous
      ⇑(-nelsonAalenMap (censPair (censLaw unifUnitIcc (Measure.dirac 1)) (3 / 4))) := by
    rw [FunLike.coe_neg]
    refine (continuous_iff_continuousAt.2 fun x => ?_).neg
    rw [funext (nelsonAalenMap_censPair_apply hτ)]
    exact continuousAt_setIntegral_Iic hint (fun u => abs_inv_censPair_snd_le hτ u) (hν x)
  have hBV := boundedVariationOn_neg_nelsonAalenMap_censPair hτ
  have hev : ⇑(nelsonAalenMap (censPair (censLaw unifUnitIcc (Measure.dirac 1)) (3 / 4)))
      =ᶠ[𝓝 (1 / 2)] fun t => -limUnder atBot
        ⇑(-nelsonAalenMap (censPair (censLaw unifUnitIcc (Measure.dirac 1)) (3 / 4))) -
          Real.log (1 - t) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with t ht
    have h1 := prodInt_eq_exp_limUnder_of_continuous hBV hcont t
    have h2 := kaplanMeierMap_censPair_censLaw_apply hτ t
    rw [min_eq_left ht.2.le, cdf_unifUnitIcc ⟨ht.1.le, by linarith [ht.2]⟩] at h2
    unfold kaplanMeierMap at h2
    rw [h2, FunLike.coe_neg, Pi.neg_apply] at h1
    have h3 := congrArg Real.log h1
    rw [Real.log_exp] at h3
    rw [FunLike.coe_neg]
    linarith
  have hd := (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).log (by norm_num)).const_sub
    (-limUnder atBot
      ⇑(-nelsonAalenMap (censPair (censLaw unifUnitIcc (Measure.dirac 1)) (3 / 4))))
  have hd2 : HasDerivAt (⇑(nelsonAalenMap (censPair (censLaw unifUnitIcc (Measure.dirac 1))
      (3 / 4)))) 2 (1 / 2) := by
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    norm_num
  have _ := weakConv_nelsonAalenQuantile hτ two_pos hd2 rfl
  trivial

end NonVacuity

end EmpiricalProcess
