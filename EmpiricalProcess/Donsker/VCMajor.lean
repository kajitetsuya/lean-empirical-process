/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDonsker
import EmpiricalProcess.VC.MajorEntropy

/-!
# Bounded VC-major classes are Donsker (Theorem 2.6.15, bounded case)

van der Vaart and Wellner (2023), Theorem 2.6.15 (p. 212): a pointwise separable VC-major class
of measurable functions with envelope `F` such that `∫₀^∞ √(P*(F > x)) dx < ∞` is `P`-Donsker.
The book gives no proof; it cites Dudley and Koltchinskii (1994).

## Main results

* `lpPackingNumber_le_of_isVCMajor_bounded`: Lemma 2.6.14 for signed classes `|f| ≤ M`, through
  the affine map `f ↦ (f + M)/(2M)` onto `[0, 1]`, which keeps the upper level sets.
* `uniformEntropyIntegral_le_of_isVCMajor_bounded`: `J(θ, 𝓕 | M) ≤ √(log 2) θ + 32 √A θ^{1/4}`
  for `0 ≤ θ < 1`, uniformly over the empirical measures.
* `isDonskerL2_of_isVCMajor_bounded`, `isDonsker_of_isVCMajor_bounded`: **Theorem 2.6.15 for
  bounded classes**: a pointwise separable VC-major class of measurable functions with
  `|f| ≤ M` is `P`-Donsker for every probability measure `P` for which `𝓕` is pointwise
  separable, in both of the library's forms. A constant envelope satisfies the book's condition
  `∫ √(P*(F > x)) dx = M < ∞`.

## Unbounded envelopes

Theorem 2.6.15 for unbounded envelopes with `∫ √(P*(F > x)) dx < ∞` (the `L_{2,1}` condition) is
`isDonsker_of_isVCMajor` (`Donsker/VCMajorUnbounded.lean`), by peeling the class over the dyadic
cells of the envelope and applying the bounds of this file on each cell.

## Proof of the bounded case

Theorem 2.6.15 for bounded envelopes is the VC-major step of the book's remark on p. 211 (which
concludes that suitably measurable bounded VC-hull classes are universally Donsker; that remark
about sequential closures of `sconv` of VC classes is `isDonsker_of_tendsto_sconv_bounded`, with
the case for sets `isDonsker_of_tendsto_sconv_indicator`, `Donsker/VCHullDonsker.lean`).
Lemma 2.6.14
(`lpPackingNumber_le_of_isVCMajor`)
gives `log D(u M, 𝓕, L₂(Q)) ≲ u⁻¹ (log 1/u)² ≲ u^{−3/2}` at every empirical measure `Q`, so the
uniform entropy integral tends to `0`, and Theorem 2.5.2 (`isDonskerL2_of_uniformEntropy`)
applies.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
/-- The upper level sets of the affine images `a f + b`, `a > 0`, `f ∈ 𝓕`, are upper level sets
of `𝓕`. -/
theorem upperLevelSets_image_affine_subset {𝓕 : Set (𝒳 → ℝ)} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    upperLevelSets ((fun f : 𝒳 → ℝ => fun x => a * f x + b) '' 𝓕) ⊆ upperLevelSets 𝓕 := by
  rintro _ ⟨g, ⟨f, hf, rfl⟩, t, rfl⟩
  exact upperLevelSets_affine_subset hf ha ⟨_, rfl, t, rfl⟩

/-- **Lemma 2.6.14 for signed bounded classes (`r = 2`).** Let `Q` be a probability measure and
`𝓕` a class of measurable functions with `|f| ≤ M`, `M > 0`, whose upper level sets shatter no
set of more than `V` points. For `0 < u < 1`,
`log D(u M, 𝓕, L₂(Q)) ≤ (2A/u) (log (2/u))²` with `A = vcMajorEntropyConst 2 V`. The book's
Lemma 2.6.14 assumes the envelope `F ≤ 1`; it is applied here to `(f + M)/(2M) ∈ [0, 1]` with
`F ≡ 1`, so `‖F‖_{Q,2} = 1`. -/
theorem lpPackingNumber_le_of_isVCMajor_bounded {Q : Measure 𝒳} [IsProbabilityMeasure Q]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {V : ℕ}
    (hV : ∀ s : Finset 𝒳, Shatters (upperLevelSets 𝓕) s → s.card ≤ V) {M : ℝ} (hM : 0 < M)
    (hb : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ N : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (u * M)) 𝓕 ≤ N ∧
      log N ≤ 2 * vcMajorEntropyConst 2 V / u * log (2 / u) ^ 2 := by
  set c : ℝ := (2 * M)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  let φ : (𝒳 → ℝ) → 𝒳 → ℝ := fun f x => c * f x + 1 / 2
  set 𝓖 := φ '' 𝓕 with h𝓖
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact ((h𝓕m f hf).const_mul c).add_const _
  have h𝓖01 : ∀ g ∈ 𝓖, ∀ x, 0 ≤ g x ∧ g x ≤ (fun _ : 𝒳 => (1 : ℝ)) x := by
    rintro _ ⟨f, hf, rfl⟩ x
    have h := abs_le.1 (hb f hf x)
    have hcM : c * M = 1 / 2 := by rw [hc]; field_simp
    constructor
    · show 0 ≤ c * f x + 1 / 2
      nlinarith
    · show c * f x + 1 / 2 ≤ 1
      nlinarith
  have hV' : ∀ s : Finset 𝒳, Shatters (upperLevelSets 𝓖) s → s.card ≤ V := fun s hs =>
    hV s (hs.mono_left (upperLevelSets_image_affine_subset hc0 _))
  have h1 : (eLpNorm (fun _ : 𝒳 => (1 : ℝ)) (ENNReal.ofReal 2) Q).toReal = 1 := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero Q)]
    simp
  obtain ⟨N, hN, hlog⟩ := lpPackingNumber_le_of_isVCMajor (Q := Q) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl) h𝓖m h𝓖01 hV' one_le_two (ε := u / 2)
    (by positivity) (by linarith)
  rw [h1, mul_one] at hN hlog
  rw [ENNReal.ofReal_ofNat] at hN
  refine ⟨N, le_trans ?_ hN, hlog.trans (le_of_eq ?_)⟩
  · refine lpPackingNumber_le_of_mapsTo φ (mapsTo_image φ 𝓕) fun f _ g _ hfg => ?_
    have hφ : φ f - φ g = c • (f - g) := by
      funext x; simp only [φ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hφ, eLpNorm_const_smul, Real.enorm_eq_ofReal hc0.le]
    have hlt := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top hfg
    refine lt_of_eq_of_lt ?_ hlt
    rw [← ENNReal.ofReal_mul hc0.le]
    congr 1
    rw [hc]; field_simp
  · rw [show 1 / (u / 2) = 2 / u by field_simp]
    ring

/-- `log(2/u) ≤ 4 (2/u)^{1/4}` and hence `(2A/u) (log(2/u))² ≤ 64 A u^{−3/2}` for `0 < u ≤ 2`. -/
theorem vcMajor_entropy_le_rpow {A u : ℝ} (hA : 0 ≤ A) (hu : 0 < u) (hu2 : u ≤ 2) :
    2 * A / u * log (2 / u) ^ 2 ≤ 64 * A * u ^ (-(3 / 2 : ℝ)) := by
  set v : ℝ := 2 / u with hv
  have hv0 : 0 < v := by positivity
  have hv1 : 1 ≤ v := by rw [hv, le_div_iff₀ hu]; linarith
  have hlog0 : 0 ≤ log v := Real.log_nonneg hv1
  have hl : log v ≤ 4 * v ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hv0.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith [show v ^ (1 / 4 : ℝ) / (1 / 4) = 4 * v ^ (1 / 4 : ℝ) by ring]
  have hsq : log v ^ 2 ≤ 16 * v ^ (1 / 2 : ℝ) := by
    calc log v ^ 2 ≤ (4 * v ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
      _ = 16 * v ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (v ^ (1 / 4 : ℝ)), ← Real.rpow_mul hv0.le]
          norm_num
  have hAv : 2 * A / u = A * v := by rw [hv]; ring
  have h32 : v * v ^ (1 / 2 : ℝ) = 2 ^ (3 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hv0.le (by norm_num), hv, Real.div_rpow (by norm_num) hu.le,
      Real.rpow_neg hu.le]
    norm_num
    ring
  have h4 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hu32 : 0 ≤ u ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hu.le _
  rw [hAv]
  calc A * v * log v ^ 2 ≤ A * v * (16 * v ^ (1 / 2 : ℝ)) := by gcongr
    _ = 16 * A * (v * v ^ (1 / 2 : ℝ)) := by ring
    _ = 16 * A * (2 ^ (3 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ))) := by rw [h32]
    _ ≤ 16 * A * (4 * u ^ (-(3 / 2 : ℝ))) := by gcongr
    _ = 64 * A * u ^ (-(3 / 2 : ℝ)) := by ring

/-- **The uniform entropy integral of a bounded VC-major class.** Let `𝓕` be a class of measurable
functions with `|f| ≤ M`, `M > 0`, whose upper level sets shatter no set of more than `V`
points, and `A = vcMajorEntropyConst 2 V`. With the constant envelope `M`, for `0 ≤ θ < 1`,
`J(θ, 𝓕 | M) ≤ √(log 2) θ + 32 √A θ^{1/4}` (from `lpPackingNumber_le_of_isVCMajor_bounded` at
each empirical measure). -/
theorem uniformEntropyIntegral_le_of_isVCMajor_bounded {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {V : ℕ}
    (hV : ∀ s : Finset 𝒳, Shatters (upperLevelSets 𝓕) s → s.card ≤ V) {M : ℝ} (hM : 0 < M)
    (hb : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    uniformEntropyIntegral 𝓕 (fun _ => M) θ ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2) * θ +
        32 * Real.sqrt (vcMajorEntropyConst 2 V) * θ ^ (1 / 4 : ℝ)) := by
  set A := vcMajorEntropyConst 2 V with hAdef
  have hA : 0 ≤ A := by rw [hAdef, vcMajorEntropyConst]; positivity
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hctr : (eLpNorm (fun _ : 𝒳 => M) 2 Q).toReal = M := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero Q)]
    simp [Real.enorm_eq_ofReal hM.le, hM.le]
  have hpt : ∀ u ∈ Ioc (0 : ℝ) θ, youngInv (psiExp 2) (lpPackingNumber 2 Q
      ((u * (eLpNorm (fun _ : 𝒳 => M) 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕) ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2)) +
        ENNReal.ofReal (8 * Real.sqrt A) * ENNReal.ofReal (u ^ (-(3 / 4 : ℝ))) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hθ1
    obtain ⟨N, hN, hlog⟩ := lpPackingNumber_le_of_isVCMajor_bounded (Q := Q) h𝓕m hV hM hb hu0
      hu1
    rw [hctr]
    have hN' : (lpPackingNumber 2 Q ((u * M).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
      have h := ENat.toENNReal_le.2 hN
      rw [ENat.toENNReal_coe] at h
      exact h
    refine (youngInv_mono _ hN').trans ?_
    rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top N), ENNReal.toReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlogN : Real.log N ≤ 64 * A * u ^ (-(3 / 2 : ℝ)) :=
      hlog.trans (vcMajor_entropy_le_rpow hA hu0 (by linarith))
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hLu : 0 ≤ 64 * A * u ^ (-(3 / 2 : ℝ)) := by positivity
    have hkey : Real.log (1 + (N : ℝ)) ≤ Real.log 2 + 64 * A * u ^ (-(3 / 2 : ℝ)) := by
      rcases Nat.eq_zero_or_pos N with hN0 | hN0
      · rw [hN0]
        simp only [Nat.cast_zero, add_zero, Real.log_one]
        linarith
      · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
        have h1 : Real.log (1 + (N : ℝ)) ≤ Real.log (2 * N) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        linarith
    have hsq : Real.sqrt (64 * A * u ^ (-(3 / 2 : ℝ))) = 8 * Real.sqrt A * u ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 64 = 8 by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow (u ^ _), ← Real.rpow_mul hu0.le]
      norm_num
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (Real.log (1 + (N : ℝ)))
        ≤ Real.sqrt (Real.log 2 + 64 * A * u ^ (-(3 / 2 : ℝ))) := Real.sqrt_le_sqrt hkey
      _ ≤ Real.sqrt (Real.log 2) + Real.sqrt (64 * A * u ^ (-(3 / 2 : ℝ))) :=
          sqrt_add_le_add_sqrt hlog2 hLu
      _ = _ := by rw [hsq]
  have hmeas : Measurable fun u : ℝ => ENNReal.ofReal (u ^ (-(3 / 4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc sampleEntropyIntegral 𝓕 (fun _ => M) y θ
      ≤ ∫⁻ u in Ioc (0 : ℝ) θ, (ENNReal.ofReal (Real.sqrt (Real.log 2)) +
          ENNReal.ofReal (8 * Real.sqrt A) * ENNReal.ofReal (u ^ (-(3 / 4 : ℝ)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (Real.sqrt (Real.log 2)) * ENNReal.ofReal θ +
          ENNReal.ofReal (8 * Real.sqrt A) *
            ENNReal.ofReal (θ ^ (1 - 3 / 4 : ℝ) / (1 - 3 / 4)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ hmeas, lintegral_Ioc_rpow_neg (by norm_num) hθ0]
    _ = ENNReal.ofReal (Real.sqrt (Real.log 2) * θ + 32 * Real.sqrt A * θ ^ (1 / 4 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        norm_num
        ring

/-- **A bounded VC-major class satisfies the uniform entropy condition**: with the constant
envelope `M`, `J(τ, 𝓕 | M) → 0` as `τ ↓ 0`. -/
theorem tendsto_uniformEntropyIntegral_of_isVCMajor_bounded {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hVC : IsVCMajor 𝓕) {M : ℝ} (hM : 0 < M)
    (hb : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) :
    Tendsto (uniformEntropyIntegral 𝓕 (fun _ => M)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨V, hV⟩ := hVC
  set a := Real.sqrt (Real.log 2)
  set b := 32 * Real.sqrt (vcMajorEntropyConst 2 V)
  have hc : Tendsto (fun θ : ℝ => ENNReal.ofReal (a * θ + b * θ ^ (1 / 4 : ℝ))) (𝓝[>] 0)
      (𝓝 0) := by
    have h1 : Tendsto (fun θ : ℝ => a * θ + b * θ ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun θ : ℝ => a * θ + b * θ ^ (1 / 4 : ℝ) :=
        (continuous_const.mul continuous_id).add
          (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
      simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using hcont.tendsto (0 : ℝ)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.tendsto_ofReal h1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
  exact uniformEntropyIntegral_le_of_isVCMajor_bounded h𝓕m hV hM hb hθ.1.le hθ.2

/-- **Theorem 2.6.15 for bounded classes, `L₂(P)` form** (van der Vaart and Wellner 2023, p. 212;
the book cites Dudley and Koltchinskii (1994) and gives no proof). Let `P` be a probability
measure and `𝓕` a VC-major class of measurable functions with `|f| ≤ M`, `M > 0`, pointwise
separable through a countable `𝓖 ⊆ 𝓕`. Then `𝓕` satisfies `IsDonskerL2 P`. The constant
envelope `M` satisfies the book's condition `∫ √(P*(F > x)) dx = M < ∞`; unbounded envelopes are
covered by `isDonskerL2_of_isVCMajor`. The proof is the library's: Lemma 2.6.14 and
Theorem 2.5.2 (the VC-major step of the book's remark on p. 211). -/
theorem isDonskerL2_of_isVCMajor_bounded {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hVC : IsVCMajor 𝓕) {M : ℝ}
    (hM : 0 < M) (hb : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonskerL2 P 𝓕 :=
  isDonskerL2_of_uniformEntropy h𝓕m measurable_const hb (memLp_const M)
    (tendsto_uniformEntropyIntegral_of_isVCMajor_bounded h𝓕m hVC hM hb) hsep

/-- **Theorem 2.6.15 for bounded classes** (van der Vaart and Wellner 2023, p. 212): a nonempty,
pointwise separable VC-major class of measurable functions with `|f| ≤ M`, `M > 0`, is
`P`-Donsker for every probability measure `P`. See `isDonskerL2_of_isVCMajor_bounded` for the
deviations from the book. -/
theorem isDonsker_of_isVCMajor_bounded {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hVC : IsVCMajor 𝓕)
    {M : ℝ} (hM : 0 < M) (hb : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonsker P 𝓕 :=
  isDonsker_of_uniformEntropy h𝓕m measurable_const hb (memLp_const M)
    (tendsto_uniformEntropyIntegral_of_isVCMajor_bounded h𝓕m hVC hM hb) hsep

/-! ### Non-vacuity: monotone classes -/

omit [MeasurableSpace 𝒳] in
/-- The upper level sets of nondecreasing functions on a linear order are up-sets, hence linearly
ordered by inclusion. -/
theorem isChain_upperLevelSets_of_monotone {β : Type*} [LinearOrder β] {𝓕 : Set (β → ℝ)}
    (h : ∀ f ∈ 𝓕, Monotone f) : IsChain (· ⊆ ·) (upperLevelSets 𝓕) := by
  rintro _ ⟨f, hf, t, rfl⟩ _ ⟨g, hg, s, rfl⟩ _
  by_contra hc
  rw [not_or, Set.not_subset, Set.not_subset] at hc
  obtain ⟨⟨x, hxA, hxB⟩, ⟨y, hyB, hyA⟩⟩ := hc
  simp only [Set.mem_ofPred_eq] at hxA hxB hyA hyB
  rcases le_total x y with hxy | hyx
  · exact hyA (lt_of_lt_of_le hxA (h f hf hxy))
  · exact hxB (lt_of_lt_of_le hyB (h g hg hyx))

/-- A class of nondecreasing functions on a linear order is VC-major (its upper level sets form a
chain, of VC-dimension at most `1`). -/
theorem isVCMajor_of_monotone {β : Type*} [LinearOrder β] {𝓕 : Set (β → ℝ)}
    (h : ∀ f ∈ 𝓕, Monotone f) : IsVCMajor 𝓕 :=
  isVCClass_of_isChain (isChain_upperLevelSets_of_monotone h)

/-- **Non-vacuity of Theorem 2.6.15 (bounded case).** For every probability measure `P` on `ℝ`,
the class of normalized counting functions `x ↦ #{q ∈ s : q < x}/(#s + 1)`, `s` a finite set of
rationals, is `P`-Donsker: it is VC-major (nondecreasing functions), bounded by `1`, countable,
hence pointwise separable. Unlike a class of translates, it is not VC-subgraph: its step
functions take arbitrary nondecreasing patterns of values at any finitely many points, so its
subgraphs shatter arbitrarily large finite sets (this is not formalized). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P (Set.range fun s : Finset ℚ => fun x : ℝ =>
      ((s.filter fun q : ℚ => (q : ℝ) < x).card : ℝ) / (s.card + 1)) := by
  classical
  set 𝓕 := Set.range fun s : Finset ℚ => fun x : ℝ =>
    ((s.filter fun q : ℚ => (q : ℝ) < x).card : ℝ) / (s.card + 1) with h𝓕
  have : Nonempty 𝓕 := ⟨⟨_, ∅, rfl⟩⟩
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨s, rfl⟩
    have hc : (fun x : ℝ => ((s.filter fun q : ℚ => (q : ℝ) < x).card : ℝ)) =
        fun x => ∑ q ∈ s, (Set.Ioi (q : ℝ)).indicator (fun _ => (1 : ℝ)) x := by
      funext x
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : (q : ℝ) < x <;> simp [Set.indicator, h]
    refine Measurable.div_const ?_ _
    rw [hc]
    exact Finset.measurable_sum _ fun q _ => measurable_const.indicator measurableSet_Ioi
  have hmono : ∀ f ∈ 𝓕, Monotone f := by
    rintro _ ⟨s, rfl⟩ x y hxy
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun q hq => by
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, lt_of_lt_of_le hq.2 hxy⟩
  have hb : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1 := by
    rintro _ ⟨s, rfl⟩ x
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    have : ((s.filter fun q : ℚ => (q : ℝ) < x).card : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_filter_le _ _
    linarith
  have hsep : IsPointwiseSeparable P 𝓕 𝓕 :=
    isPointwiseSeparable_of_forall subset_rfl (Set.countable_range _) fun f _ =>
      ⟨fun _ => f, fun _ => ‹f ∈ 𝓕›, by simp, fun _ => tendsto_const_nhds⟩
  exact isDonsker_of_isVCMajor_bounded hm (isVCMajor_of_monotone hmono) one_pos hb hsep

end EmpiricalProcess
