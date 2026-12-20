/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.VCMajor
import EmpiricalProcess.Donsker.PartitionExamples

/-!
# VC-major classes with unbounded envelopes are Donsker (Theorem 2.6.15)

van der Vaart and Wellner (2023), §2.6.4, Theorem 2.6.15 (p. 212): a pointwise separable VC-major
class of measurable functions with envelope `F` such that `∫₀^∞ √(P*(F > x)) dx < ∞` is
`P`-Donsker. The book gives no proof; it cites Dudley and Koltchinskii (1994). The bounded case is
`isDonsker_of_isVCMajor_bounded`; this file proves the theorem for measurable envelopes.

## Main results

* `isDonskerL2_of_isVCMajor`, `isDonsker_of_isVCMajor`: **Theorem 2.6.15**, in both of the
  library's forms of the Donsker property.
* `memLp_two_of_lintegral_sqrt_measure_ne_top`: the condition `∫₀^∞ P(F > x)^{1/2} dx < ∞` implies
  `F ∈ L₂(P)` for measurable `F ≥ 0`.
* `lintegral_sqrt_measure_ne_top_of_lintegral_rpow`: the condition holds when `P|F|^p < ∞` for
  some `p > 2`.
* `uniformEntropyIntegral_indicator_le_of_isVCMajor`: Lemma 2.6.14 turned into a bound on the
  uniform entropy integral of a bounded VC-major class supported on a set `S`, with envelope
  `M 1_S`, that depends on neither `S` nor `M`.
* `card_le_succ_of_shatters_upperLevelSets_indicator`, `IsVCMajor.indicator_image`: restricting a
  VC-major class to a set (`f ↦ f 1_X`) keeps it VC-major, with dimension at most one more.
* A non-vacuity example: the clipped identities `x ↦ (x ∧ q)⁺`, `q ∈ ℚ`, form a Donsker class
  under the standard normal law; their envelope `x⁺` is unbounded
  (`not_exists_bound_clippedIdClass`).

## Proof (the library's own)

The book gives no proof. The proof here is a peeling argument through the library's
Theorem 2.10.27 (`isDonskerL2_of_partition`). Partition `𝒳` into the dyadic cells of the envelope,
`X₀ = {F ≤ 1}`, `X_{j+1} = {2^j < F ≤ 2^{j+1}}` (`dyadicEnvelopeCell`). On `Xⱼ` the restricted
class `𝓕ⱼ = {f 1_{Xⱼ}}` is VC-major (`IsVCMajor.indicator_image`) and bounded by `2^j`, so it is
Donsker by the bounded case. With the envelope `Fⱼ = 2^j 1_{Xⱼ}`, its uniform entropy integral
`J(2, 𝓕ⱼ | Fⱼ)` is bounded by a constant depending only on the VC-dimension: at an empirical
measure `Q` the standardized packing numbers are those of `𝓕ⱼ` under `Q(· | Xⱼ)` at radius
`u 2^j`, which Lemma 2.6.14 controls (`uniformEntropyIntegral_indicator_le_of_isVCMajor`). The
uniform-entropy maximal inequality (Theorem 2.14.1, `p = 1`) on the countable separant then gives
`E* ‖𝔾ₙ‖_{𝓕ⱼ} ≤ C ‖Fⱼ‖_{P,2} = C 2^j P(Xⱼ)^{1/2}` for all `n`, and
`∑ⱼ 2^j P(Xⱼ)^{1/2} ≤ 1 + 4 ∫₀^∞ P(F > x)^{1/2} dx < ∞`
(`tsum_two_pow_mul_sqrt_measure_dyadicEnvelopeCell_le`), which is the summability hypothesis of
Theorem 2.10.27.

## Deviations from the book

* The envelope `F` is measurable and real-valued, and the condition is
  `∫₀^∞ P(F > x)^{1/2} dx < ∞` with `P` in place of the outer probability `P*`; for measurable
  `F` these agree. A non-measurable envelope can be replaced by a measurable majorant only if one
  is available that is finite everywhere and keeps the condition.
* The `IsDonsker` form (`isDonsker_of_isVCMajor`) assumes `𝓕` nonempty.
* Pointwise separability is the library's `IsPointwiseSeparable` (a countable subclass
  approximating in `L₂(P)` and at the sample points outside a null set), as in the bounded case.
* VC-major classes are purely combinatorial (`IsVCMajor`), with measurability of the members a
  separate hypothesis.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Restriction to a set -/

omit [MeasurableSpace 𝒳] in
/-- Restricting a class to a set `X` (`f ↦ f 1_X`) adds at most one point to the sets shattered
by the upper level sets: if the upper level sets of `𝓕` shatter no set of more than `V` points,
those of `{f 1_X : f ∈ 𝓕}` shatter no set of more than `V + 1` points. -/
theorem card_le_succ_of_shatters_upperLevelSets_indicator {𝓕 : Set (𝒳 → ℝ)} {V : ℕ}
    (hV : ∀ s : Finset 𝒳, Shatters (upperLevelSets 𝓕) s → s.card ≤ V) (X : Set 𝒳)
    (s : Finset 𝒳) (hs : Shatters (upperLevelSets ((fun f => X.indicator f) '' 𝓕)) s) :
    s.card ≤ V + 1 := by
  classical
  set s1 := s.filter (· ∈ X) with hs1
  set s2 := s.filter (· ∉ X) with hs2
  have h1 : Shatters (upperLevelSets 𝓕) s1 := by
    intro t ht
    obtain ⟨c, ⟨_, ⟨f, hf, rfl⟩, τ, rfl⟩, hc⟩ := hs t (ht.trans (Finset.filter_subset _ _))
    refine ⟨{x | τ < f x}, ⟨f, hf, τ, rfl⟩, ?_⟩
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      have hxs : x ∈ s ∧ x ∈ X := by simpa [s1] using hx1
      have hx : x ∈ (s : Set 𝒳) ∩ {x | τ < X.indicator f x} :=
        ⟨hxs.1, by simpa [indicator_of_mem hxs.2] using hx2⟩
      rw [hc] at hx
      exact hx
    · intro hxt
      have hx1 : x ∈ (s1 : Set 𝒳) := (Finset.coe_subset.2 ht) hxt
      have hxs : x ∈ s ∧ x ∈ X := by simpa [s1] using hx1
      have hx : x ∈ (s : Set 𝒳) ∩ {x | τ < X.indicator f x} := by rw [hc]; exact hxt
      refine ⟨hx1, ?_⟩
      have h2 := hx.2
      simp only [mem_ofPred_eq, indicator_of_mem hxs.2] at h2
      exact h2
  have h2 : s2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    have hx' : x ∈ s ∧ x ∉ X := by simpa [s2] using hx
    have hy' : y ∈ s ∧ y ∉ X := by simpa [s2] using hy
    obtain ⟨c, ⟨_, ⟨f, hf, rfl⟩, τ, rfl⟩, hc⟩ := hs {x} (by simpa using hx'.1)
    have hxc : x ∈ (s : Set 𝒳) ∩ {z | τ < X.indicator f z} := by rw [hc]; simp
    have hyc : y ∉ (s : Set 𝒳) ∩ {z | τ < X.indicator f z} := by
      rw [hc]; simpa using Ne.symm hxy
    have hτ : τ < 0 := by
      have := hxc.2
      simpa [indicator_of_notMem hx'.2] using this
    exact hyc ⟨hy'.1, by simpa [indicator_of_notMem hy'.2] using hτ⟩
  have hcard : s1.card + s2.card = s.card := Finset.card_filter_add_card_filter_not _
  have := hV s1 h1
  omega

omit [MeasurableSpace 𝒳] in
/-- Restrictions `f 1_X` of a VC-major class form a VC-major class. -/
theorem IsVCMajor.indicator_image {𝓕 : Set (𝒳 → ℝ)} (h : IsVCMajor 𝓕) (X : Set 𝒳) :
    IsVCMajor ((fun f => X.indicator f) '' 𝓕) := by
  obtain ⟨V, hV⟩ := h
  exact ⟨V + 1, card_le_succ_of_shatters_upperLevelSets_indicator hV X⟩

/-- Pointwise separability passes to the restrictions `f 1_X`, with the same null sets. -/
theorem IsPointwiseSeparable.indicator_image {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h : IsPointwiseSeparable P 𝓕 𝓖) {X : Set 𝒳} (hX : MeasurableSet X) :
    IsPointwiseSeparable P ((fun f => X.indicator f) '' 𝓕) ((fun f => X.indicator f) '' 𝓖) := by
  obtain ⟨h𝓖, h𝓖c, hN⟩ := h
  refine ⟨image_mono h𝓖, h𝓖c.image _, fun n => ?_⟩
  obtain ⟨N, hN0, hy⟩ := hN n
  refine ⟨N, hN0, ?_⟩
  rintro y hyN _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg, hL, hp⟩ := hy y hyN f hf
  refine ⟨fun m => X.indicator (g m), fun m => ⟨g m, hg m, rfl⟩, ?_, fun i => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ => zero_le)
      fun m => ?_
    show eLpNorm (X.indicator (g m) - X.indicator f) 2 P ≤ _
    rw [← indicator_sub']
    exact eLpNorm_indicator_le _ hX.nullMeasurableSet
  · by_cases hi : y i ∈ X
    · simp only [indicator_of_mem hi]
      exact hp i
    · simp only [indicator_of_notMem hi]
      exact tendsto_const_nhds

/-- **Packing numbers of functions vanishing off a set.** Let `Q` be a finite measure, `S` a
measurable set with `Q(S) > 0`, `M ≥ 0`, and `𝓗` a class of functions vanishing off `S`. With the
envelope `M 1_S`, the standardized packing numbers in `L₂(Q)` are at most those at radius `u M`
in `L₂(Q(· | S))`: `D(u ‖M 1_S‖_{Q,2}, 𝓗, L₂(Q)) ≤ D(u M, 𝓗, L₂(Q(· | S)))`. -/
theorem lpPackingNumber_le_cond_of_vanish {Q : Measure 𝒳} [IsFiniteMeasure Q] {S : Set 𝒳}
    (hS : MeasurableSet S) (hQS : Q S ≠ 0) {𝓗 : Set (𝒳 → ℝ)}
    (h𝓗 : ∀ h ∈ 𝓗, ∀ x ∉ S, h x = 0) {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    lpPackingNumber 2 Q (ENNReal.ofReal (u * (eLpNorm (S.indicator fun _ => M) 2 Q).toReal))
        𝓗 ≤ lpPackingNumber 2 Q[|S] (ENNReal.ofReal (u * M)) 𝓗 := by
  set a : ℝ≥0∞ := Q S ^ (1 / 2 : ℝ) with ha
  have ha0 : a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hQS) (measure_ne_top Q S)).ne'
  have hat : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top Q S)
  have hind : eLpNorm (S.indicator fun _ => M) 2 Q = ENNReal.ofReal M * a := by
    rw [eLpNorm_indicator_const hS.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top,
      Real.eNorm_eq_ofReal hM]
    simp [ha]
  have hrad : ENNReal.ofReal (u * (eLpNorm (S.indicator fun _ => M) 2 Q).toReal) =
      ENNReal.ofReal (u * M) * a := by
    rw [hind, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ← mul_assoc,
      ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hat]
  have hnorm : ∀ f ∈ 𝓗, ∀ g ∈ 𝓗, eLpNorm (f - g) 2 Q[|S] = a⁻¹ * eLpNorm (f - g) 2 Q := by
    intro f hf g hg
    have hfg : S.indicator (f - g) = f - g := by
      funext x
      by_cases hx : x ∈ S
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, h𝓗 f hf x hx, h𝓗 g hg x hx]
    rw [ProbabilityTheory.cond, eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.2
      (measure_ne_top Q S)), ← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, hfg,
      smul_eq_mul, ha, ENNReal.inv_rpow]
    simp
  refine lpPackingNumber_le_of_mapsTo id (mapsTo_id _) fun f hf g hg hfg => ?_
  rw [hrad] at hfg
  simp only [id]
  rw [hnorm f hf g hg, mul_comm a⁻¹, ← div_eq_mul_inv]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl ha0) (Or.inl hat)).2 hfg

/-- `(u/4)^{−3/2} = 8 u^{−3/2}` for `u > 0`. -/
private theorem div_four_rpow_neg_three_halves {u : ℝ} (hu : 0 < u) :
    (u / 4) ^ (-(3 / 2 : ℝ)) = 8 * u ^ (-(3 / 2 : ℝ)) := by
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [Real.div_rpow hu.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg,
    h4, mul_comm]

/-- **The uniform entropy integral of a bounded VC-major class supported on a set.** Let `S` be
measurable, `M > 0`, and `𝓗` a class of measurable functions with `|h| ≤ M` that vanish off `S`
and whose upper level sets shatter no set of more than `V` points; let
`A = vcMajorEntropyConst 2 V`. With the envelope `M 1_S`, for `0 ≤ θ ≤ 2`,
`J(θ, 𝓗 | M 1_S) ≤ √(log 2) θ + 128 √A θ^{1/4}`. The bound does not depend on `S` or `M`: at each
empirical measure `Q` with `Q(S) > 0` the standardized packing numbers are those of `𝓗` under
`Q(· | S)` at radius `u M` (`lpPackingNumber_le_cond_of_vanish`), bounded by Lemma 2.6.14
(`lpPackingNumber_le_of_isVCMajor_bounded`, at `u/4 < 1`). -/
theorem uniformEntropyIntegral_indicator_le_of_isVCMajor {𝓗 : Set (𝒳 → ℝ)}
    (h𝓗m : ∀ h ∈ 𝓗, Measurable h) {V : ℕ}
    (hV : ∀ s : Finset 𝒳, Shatters (upperLevelSets 𝓗) s → s.card ≤ V) {S : Set 𝒳}
    (hS : MeasurableSet S) {M : ℝ} (hM : 0 < M) (hb : ∀ h ∈ 𝓗, ∀ x, |h x| ≤ M)
    (hvan : ∀ h ∈ 𝓗, ∀ x ∉ S, h x = 0) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) :
    uniformEntropyIntegral 𝓗 (S.indicator fun _ => M) θ ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2) * θ +
        128 * Real.sqrt (vcMajorEntropyConst 2 V) * θ ^ (1 / 4 : ℝ)) := by
  set A := vcMajorEntropyConst 2 V with hAdef
  have hA : 0 ≤ A := by rw [hAdef, vcMajorEntropyConst]; positivity
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y with hQ
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hQS : Q S ≠ 0 := by
    intro h0
    apply hy
    rw [eLpNorm_indicator_const hS.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top, h0]
    simp
  have hcond : IsProbabilityMeasure Q[|S] := cond_isProbabilityMeasure hQS
  set L := (eLpNorm (S.indicator fun _ => M) 2 Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hpt : ∀ u ∈ Ioc (0 : ℝ) θ, youngInv (psiExp 2) (lpPackingNumber 2 Q
      ((u * L).toNNReal : ℝ≥0∞) 𝓗) ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2)) +
        ENNReal.ofReal (32 * Real.sqrt A) * ENNReal.ofReal (u ^ (-(3 / 4 : ℝ))) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hv0 : 0 < u / 4 := by positivity
    have hv1 : u / 4 < 1 := by linarith [hu.2]
    obtain ⟨N, hN, hlog⟩ := lpPackingNumber_le_of_isVCMajor_bounded (Q := Q[|S]) h𝓗m hV hM hb
      hv0 hv1
    have hle : lpPackingNumber 2 Q (ENNReal.ofReal (u * L)) 𝓗 ≤ N := by
      refine le_trans (lpPackingNumber_anti ?_)
        ((lpPackingNumber_le_cond_of_vanish hS hQS hvan hM.le (u / 4)).trans hN)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hL0)
    have hN' : (lpPackingNumber 2 Q ((u * L).toNNReal : ℝ≥0∞) 𝓗 : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
      have h := ENat.toENNReal_le.2 hle
      rw [ENat.toENNReal_coe] at h
      exact h
    refine (youngInv_mono _ hN').trans ?_
    rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top N), ENNReal.toReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlogN : Real.log N ≤ 1024 * A * u ^ (-(3 / 2 : ℝ)) := by
      have h1 := hlog.trans (vcMajor_entropy_le_rpow hA hv0 (by linarith [hu.2]))
      rw [div_four_rpow_neg_three_halves hu0] at h1
      have : 0 ≤ A * u ^ (-(3 / 2 : ℝ)) := by positivity
      nlinarith
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hLu : 0 ≤ 1024 * A * u ^ (-(3 / 2 : ℝ)) := by positivity
    have hkey : Real.log (1 + (N : ℝ)) ≤ Real.log 2 + 1024 * A * u ^ (-(3 / 2 : ℝ)) := by
      rcases Nat.eq_zero_or_pos N with hN0 | hN0
      · rw [hN0]
        simp only [Nat.cast_zero, add_zero, Real.log_one]
        linarith
      · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
        have h1 : Real.log (1 + (N : ℝ)) ≤ Real.log (2 * N) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        linarith
    have hsq : Real.sqrt (1024 * A * u ^ (-(3 / 2 : ℝ))) =
        32 * Real.sqrt A * u ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 1024 = 32 by
          rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow (u ^ _), ← Real.rpow_mul hu0.le]
      norm_num
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (Real.log (1 + (N : ℝ)))
        ≤ Real.sqrt (Real.log 2 + 1024 * A * u ^ (-(3 / 2 : ℝ))) := Real.sqrt_le_sqrt hkey
      _ ≤ Real.sqrt (Real.log 2) + Real.sqrt (1024 * A * u ^ (-(3 / 2 : ℝ))) :=
          sqrt_add_le_add_sqrt hlog2 hLu
      _ = _ := by rw [hsq]
  have hmeas : Measurable fun u : ℝ => ENNReal.ofReal (u ^ (-(3 / 4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc sampleEntropyIntegral 𝓗 (S.indicator fun _ => M) y θ
      ≤ ∫⁻ u in Ioc (0 : ℝ) θ, (ENNReal.ofReal (Real.sqrt (Real.log 2)) +
          ENNReal.ofReal (32 * Real.sqrt A) * ENNReal.ofReal (u ^ (-(3 / 4 : ℝ)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (Real.sqrt (Real.log 2)) * ENNReal.ofReal θ +
          ENNReal.ofReal (32 * Real.sqrt A) *
            ENNReal.ofReal (θ ^ (1 - 3 / 4 : ℝ) / (1 - 3 / 4)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ hmeas, lintegral_Ioc_rpow_neg (by norm_num) hθ0]
    _ = ENNReal.ofReal (Real.sqrt (Real.log 2) * θ + 128 * Real.sqrt A * θ ^ (1 / 4 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        norm_num
        ring

/-- `|𝔾ₙ f| ≤ ‖𝔾ₙ‖_𝓖` at the sample `y` when `f` is the limit in `L₂(P)` and at the sample points
of a sequence in `𝓖` (all in `L₂(P)`). -/
theorem ofReal_abs_empProc_le_empProcSup_of_tendsto {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} {f : 𝒳 → ℝ} {g : ℕ → 𝒳 → ℝ} (hg : ∀ m, g m ∈ 𝓖)
    (hgm : ∀ m, MemLp (g m) 2 P) (hf : MemLp f 2 P)
    (hL : Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0)) {n : ℕ} (y : Fin n → 𝒳)
    (hp : ∀ i, Tendsto (fun m => g m (y i)) atTop (𝓝 (f (y i)))) :
    ENNReal.ofReal |empProc P f y| ≤ empProcSup P 𝓖 y := by
  have hint := tendsto_integral_of_eLpNorm_two hgm hf hL
  have hlim : Tendsto (fun m => ENNReal.ofReal |empProc P (g m) y|) atTop
      (𝓝 (ENNReal.ofReal |empProc P f y|)) := by
    refine (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp ?_
    simp only [empProc]
    exact (tendsto_finsetSum _ fun i _ => (hp i).sub hint).const_mul _
  exact le_of_tendsto' hlim fun m => le_iSup₂_of_le (g m) (hg m) le_rfl

/-! ### The dyadic cells of the envelope -/

/-- The dyadic cells of a function `F`: `X₀ = {F ≤ 1}` and `X_{j+1} = {2^j < F ≤ 2^{j+1}}`. -/
def dyadicEnvelopeCell (F : 𝒳 → ℝ) (j : ℕ) : Set 𝒳 :=
  F ⁻¹' rightClosedCell (fun k => (2 : ℝ) ^ k) j

/-- **The tail sum of the dyadic cells.** For any `F`,
`∑ⱼ 2^j P(Xⱼ)^{1/2} ≤ 1 + 4 ∫₀^∞ P(F > x)^{1/2} dx` over the dyadic cells `Xⱼ` of `F`
(`dyadicEnvelopeCell`): `P(X_{j+1})^{1/2} ≤ P(F > x)^{1/2}` for `x ∈ (2^{j−1}, 2^j]`. -/
theorem tsum_two_pow_mul_sqrt_measure_dyadicEnvelopeCell_le (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F : 𝒳 → ℝ) :
    ∑' j, ENNReal.ofReal (2 ^ j) * P (dyadicEnvelopeCell F j) ^ (1 / 2 : ℝ) ≤
      1 + 4 * ∫⁻ x in Ioi (0 : ℝ), P {z | x < F z} ^ (1 / 2 : ℝ) := by
  set g : ℝ → ℝ≥0∞ := fun x => P {z | x < F z} ^ (1 / 2 : ℝ) with hg
  set I : ℕ → Set ℝ := fun j => Ioc ((2 : ℝ) ^ j / 2) (2 ^ j) with hI
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add ?_ ?_
  · simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    exact ENNReal.rpow_le_one prob_le_one (by norm_num)
  have hterm : ∀ j : ℕ, ENNReal.ofReal (2 ^ (j + 1)) *
      P (dyadicEnvelopeCell F (j + 1)) ^ (1 / 2 : ℝ) ≤ 4 * ∫⁻ x in I j, g x := by
    intro j
    have hc : ∀ x ∈ I j, P (dyadicEnvelopeCell F (j + 1)) ^ (1 / 2 : ℝ) ≤ g x := by
      intro x hx
      refine ENNReal.rpow_le_rpow (measure_mono fun z hz => ?_) (by norm_num)
      have h1 : (2 : ℝ) ^ j < F z := hz.1
      exact lt_of_le_of_lt hx.2 h1
    calc ENNReal.ofReal (2 ^ (j + 1)) * P (dyadicEnvelopeCell F (j + 1)) ^ (1 / 2 : ℝ)
        = 4 * (P (dyadicEnvelopeCell F (j + 1)) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (2 ^ j - 2 ^ j / 2)) := by
          rw [show (2 : ℝ) ^ (j + 1) = 4 * (2 ^ j - 2 ^ j / 2) by ring,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
      _ = 4 * ∫⁻ x in I j, P (dyadicEnvelopeCell F (j + 1)) ^ (1 / 2 : ℝ) := by
          rw [setLIntegral_const, hI, Real.volume_Ioc]
      _ ≤ 4 * ∫⁻ x in I j, g x := mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc hc)
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    have key : ∀ i j, i < j → Disjoint (I i) (I j) := by
      intro i j hij
      refine Set.disjoint_left.2 fun x hxi hxj => ?_
      have h1 : x ≤ (2 : ℝ) ^ i := hxi.2
      have h2 : (2 : ℝ) ^ j / 2 < x := hxj.1
      have h3 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hij
      rw [pow_succ] at h3
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  calc ∑' j, ENNReal.ofReal (2 ^ (j + 1)) * P (dyadicEnvelopeCell F (j + 1)) ^ (1 / 2 : ℝ)
      ≤ ∑' j, 4 * ∫⁻ x in I j, g x := ENNReal.tsum_le_tsum hterm
    _ = 4 * ∫⁻ x in ⋃ j, I j, g x := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun j => measurableSet_Ioc) hdisj]
    _ ≤ 4 * ∫⁻ x in Ioi (0 : ℝ), g x := by
        refine mul_le_mul' le_rfl (lintegral_mono_set (iUnion_subset fun j x hx => ?_))
        have : (0 : ℝ) < 2 ^ j / 2 := by positivity
        exact lt_trans this hx.1

omit [MeasurableSpace 𝒳] in
/-- The upper level sets are monotone in the class. -/
private theorem upperLevelSets_mono {𝓕 𝓖 : Set (𝒳 → ℝ)} (h : 𝓕 ⊆ 𝓖) :
    upperLevelSets 𝓕 ⊆ upperLevelSets 𝓖 := by
  rintro _ ⟨f, hf, t, rfl⟩
  exact ⟨f, h hf, t, rfl⟩

/-- The dyadic cells of a measurable function are measurable. -/
theorem measurableSet_dyadicEnvelopeCell {F : 𝒳 → ℝ} (hFm : Measurable F) (j : ℕ) :
    MeasurableSet (dyadicEnvelopeCell F j) :=
  hFm (measurableSet_rightClosedCell _ j)

omit [MeasurableSpace 𝒳] in
/-- The dyadic cells are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicEnvelopeCell (F : 𝒳 → ℝ) :
    Pairwise (Function.onFun Disjoint (dyadicEnvelopeCell F)) := fun _ _ hij =>
  (pairwise_disjoint_rightClosedCell (pow_right_mono₀ one_le_two) hij).preimage F

omit [MeasurableSpace 𝒳] in
/-- The dyadic cells cover the space. -/
theorem iUnion_dyadicEnvelopeCell (F : 𝒳 → ℝ) : ⋃ j, dyadicEnvelopeCell F j = univ := by
  simp only [dyadicEnvelopeCell, ← preimage_iUnion,
    iUnion_rightClosedCell (tendsto_pow_atTop_atTop_of_one_lt one_lt_two), preimage_univ]

omit [MeasurableSpace 𝒳] in
/-- On the cell `Xⱼ`, `F ≤ 2^j`. -/
theorem le_of_mem_dyadicEnvelopeCell {F : 𝒳 → ℝ} {j : ℕ} {x : 𝒳}
    (hx : x ∈ dyadicEnvelopeCell F j) : F x ≤ 2 ^ j :=
  rightClosedCell_subset_Iic (fun k => (2 : ℝ) ^ k) j hx

/-- Under `∫₀^∞ P(F > x)^{1/2} dx < ∞`, the step envelopes `2^j 1_{Xⱼ}` on the dyadic cells of
`F` have summable `L₂(P)` norms. -/
theorem tsum_eLpNorm_indicator_dyadicEnvelopeCell_ne_top {P : Measure 𝒳}
    [IsProbabilityMeasure P] {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hI : ∫⁻ x in Ioi (0 : ℝ), P {z | x < F z} ^ (1 / 2 : ℝ) ≠ ⊤) :
    ∑' j, eLpNorm ((dyadicEnvelopeCell F j).indicator fun _ => (2 : ℝ) ^ j) 2 P ≠ ⊤ := by
  have h : ∀ j, eLpNorm ((dyadicEnvelopeCell F j).indicator fun _ => (2 : ℝ) ^ j) 2 P =
      ENNReal.ofReal (2 ^ j) * P (dyadicEnvelopeCell F j) ^ (1 / 2 : ℝ) := fun j => by
    rw [eLpNorm_indicator_const (measurableSet_dyadicEnvelopeCell hFm j).nullMeasurableSet
      two_ne_zero ENNReal.ofNat_ne_top, Real.eNorm_eq_ofReal (by positivity)]
    simp
  simp_rw [h]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (by norm_num) hI⟩)
    (tsum_two_pow_mul_sqrt_measure_dyadicEnvelopeCell_le P F)

/-- **The condition `∫₀^∞ P(F > x)^{1/2} dx < ∞` implies `F ∈ L₂(P)`** for measurable `F ≥ 0`
(through the dyadic cells of `F`). -/
theorem memLp_two_of_lintegral_sqrt_measure_ne_top {P : Measure 𝒳} [IsProbabilityMeasure P]
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hI : ∫⁻ x in Ioi (0 : ℝ), P {z | x < F z} ^ (1 / 2 : ℝ) ≠ ⊤) : MemLp F 2 P := by
  refine memLp_two_of_tsum_eLpNorm_indicator_ne_top (measurableSet_dyadicEnvelopeCell hFm)
    (pairwise_disjoint_dyadicEnvelopeCell F) (iUnion_dyadicEnvelopeCell F) hFm
    (ne_top_of_le_ne_top (tsum_eLpNorm_indicator_dyadicEnvelopeCell_ne_top hFm hI)
      (ENNReal.tsum_le_tsum fun j => eLpNorm_mono
        (hFm.indicator (measurableSet_dyadicEnvelopeCell hFm j)).aestronglyMeasurable
        fun x => ?_))
  by_cases hx : x ∈ dyadicEnvelopeCell F j
  · simp only [indicator_of_mem hx, Real.norm_eq_abs]
    rw [abs_of_nonneg (hF0 x), abs_of_nonneg (by positivity)]
    exact le_of_mem_dyadicEnvelopeCell hx
  · simp [indicator_of_notMem hx]

/-- **A moment condition for `∫₀^∞ P(F > x)^{1/2} dx < ∞`**: it holds when `P|F|^p < ∞` for some
`p > 2` (Markov's inequality, `P(F > x) ≤ P|F|^p x^{−p}`). -/
theorem lintegral_sqrt_measure_ne_top_of_lintegral_rpow {P : Measure 𝒳} [IsProbabilityMeasure P]
    {F : 𝒳 → ℝ} (hFm : Measurable F) {p : ℝ} (hp : 2 < p)
    (hFp : ∫⁻ z, ‖F z‖ₑ ^ p ∂P ≠ ⊤) :
    ∫⁻ x in Ioi (0 : ℝ), P {z | x < F z} ^ (1 / 2 : ℝ) ≠ ⊤ := by
  set m := ∫⁻ z, ‖F z‖ₑ ^ p ∂P with hm
  have hp0 : 0 ≤ p := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ne_top_of_le_ne_top ?_ (lintegral_union_le _ _ _)
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc
      (g := fun _ => (1 : ℝ≥0∞)) fun x _ => ENNReal.rpow_le_one prob_le_one (by norm_num))
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · have hpt : ∀ x ∈ Ioi (1 : ℝ), P {z | x < F z} ^ (1 / 2 : ℝ) ≤
        m ^ (1 / 2 : ℝ) * ENNReal.ofReal (x ^ (-(p / 2))) := by
      intro x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
      have hsub : {z | x < F z} ⊆ {z | ENNReal.ofReal (x ^ p) ≤ ‖F z‖ₑ ^ p} := by
        intro z hz
        have hz' : x < F z := hz
        show ENNReal.ofReal (x ^ p) ≤ ‖F z‖ₑ ^ p
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hx0.le
          (hz'.le.trans (le_abs_self _)) hp0)
      have hmk : P {z | x < F z} ≤ m * ENNReal.ofReal (x ^ (-p)) := by
        refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
          (hFm.eNorm.pow_const p).aemeasurable (ENNReal.ofReal_pos.2 hxp).ne'
          ENNReal.ofReal_ne_top).trans (le_of_eq ?_))
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hxp, Real.rpow_neg hx0.le]
      calc P {z | x < F z} ^ (1 / 2 : ℝ) ≤ (m * ENNReal.ofReal (x ^ (-p))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hmk (by norm_num)
        _ = m ^ (1 / 2 : ℝ) * ENNReal.ofReal (x ^ (-(p / 2))) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx0.le _) (by norm_num),
              ← Real.rpow_mul hx0.le]
            congr 3
            ring
    have hint : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-(p / 2))) ≠ ⊤ :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).lintegral_lt_top).ne
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioi hpt)
    have hmt : m ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hFp
    rw [lintegral_const_mul' _ _ hmt]
    exact ENNReal.mul_ne_top hmt hint

/-! ### Theorem 2.6.15 -/

/-- **Theorem 2.6.15** (van der Vaart and Wellner 2023, p. 212), `L₂(P)` form. Let `P` be a
probability measure and `𝓕` a VC-major class of measurable functions with a measurable envelope
`F`, `|f| ≤ F`, such that `∫₀^∞ P(F > x)^{1/2} dx < ∞`, and pointwise separable through a
countable `𝓖 ⊆ 𝓕`. Then `𝓕` satisfies `IsDonskerL2 P`.

Deviations: the book writes `P*(F > x)` for a possibly non-measurable envelope; here the
envelope `F` is measurable and real-valued; a non-measurable envelope can be replaced by a
measurable majorant only if one is available that is finite everywhere and keeps the condition.
Pointwise separability is the library's `IsPointwiseSeparable`. The book gives no proof (it cites
Dudley and Koltchinskii 1994); the proof is the library's peeling argument over
the dyadic cells of `F` through Theorem 2.10.27 (see the module docstring). -/
theorem isDonskerL2_of_isVCMajor {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hVC : IsVCMajor 𝓕) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hI : ∫⁻ x in Ioi (0 : ℝ), P {z | x < F z} ^ (1 / 2 : ℝ) ≠ ⊤) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonskerL2 P 𝓕 := by
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact isDonskerL2_empty
  obtain ⟨V, hV⟩ := hVC
  set X : ℕ → Set 𝒳 := dyadicEnvelopeCell F with hXdef
  have hXm : ∀ j, MeasurableSet (X j) := measurableSet_dyadicEnvelopeCell hFm
  have hdisj : Pairwise (Function.onFun Disjoint X) := pairwise_disjoint_dyadicEnvelopeCell F
  have hcov : ⋃ j, X j = univ := iUnion_dyadicEnvelopeCell F
  have hFX : ∀ j x, x ∈ X j → F x ≤ 2 ^ j := fun _ _ hx => le_of_mem_dyadicEnvelopeCell hx
  set Fj : ℕ → 𝒳 → ℝ := fun j => (X j).indicator fun _ => (2 : ℝ) ^ j with hFjdef
  have hFjm : ∀ j, Measurable (Fj j) := fun j => measurable_const.indicator (hXm j)
  have hsumE : ∑' j, eLpNorm (Fj j) 2 P ≠ ⊤ :=
    tsum_eLpNorm_indicator_dyadicEnvelopeCell_ne_top hFm hI
  have hF2 : MemLp F 2 P := memLp_two_of_lintegral_sqrt_measure_ne_top hFm
    (fun x => (abs_nonneg _).trans (hF f₀ hf₀ x)) hI
  have hmemLp : ∀ h : 𝒳 → ℝ, Measurable h → (∀ x, |h x| ≤ F x) → MemLp h 2 P :=
    fun h hm hb => hF2.of_le hm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hb z).trans (le_abs_self _))
  -- the restricted classes
  have hindF : ∀ j, ∀ f ∈ 𝓕, ∀ x, |(X j).indicator f x| ≤ Fj j x := by
    intro j f hf x
    by_cases hx : x ∈ X j
    · simp only [Fj, indicator_of_mem hx]
      exact (hF f hf x).trans (hFX j x hx)
    · simp [Fj, indicator_of_notMem hx]
  have hindF' : ∀ j, ∀ f ∈ 𝓕, ∀ x, |(X j).indicator f x| ≤ F x := by
    intro j f hf x
    by_cases hx : x ∈ X j
    · simp only [indicator_of_mem hx]
      exact hF f hf x
    · simp only [indicator_of_notMem hx, abs_zero]
      exact (abs_nonneg _).trans (hF f₀ hf₀ x)
  have hbound : ∀ j, ∀ h ∈ (fun f => (X j).indicator f) '' 𝓕, ∀ x, |h x| ≤ 2 ^ j := by
    rintro j _ ⟨f, hf, rfl⟩ x
    refine (hindF j f hf x).trans ?_
    by_cases hx : x ∈ X j
    · simp [Fj, indicator_of_mem hx]
    · simp [Fj, indicator_of_notMem hx]
  have hmj : ∀ j, ∀ h ∈ (fun f => (X j).indicator f) '' 𝓕, Measurable h := by
    rintro j _ ⟨f, hf, rfl⟩
    exact (h𝓕m f hf).indicator (hXm j)
  have hVj : ∀ j, ∀ s : Finset 𝒳,
      Shatters (upperLevelSets ((fun f => (X j).indicator f) '' 𝓕)) s → s.card ≤ V + 1 :=
    fun j => card_le_succ_of_shatters_upperLevelSets_indicator hV (X j)
  have hsepj : ∀ j, IsPointwiseSeparable P ((fun f => (X j).indicator f) '' 𝓕)
      ((fun f => (X j).indicator f) '' 𝓖) := fun j => hsep.indicator_image (hXm j)
  have hD : ∀ j, IsDonskerL2 P ((fun f => (X j).indicator f) '' 𝓕) := fun j =>
    isDonskerL2_of_isVCMajor_bounded (hmj j) ⟨V + 1, hVj j⟩ (by positivity) (hbound j) (hsepj j)
  -- the majorants
  set 𝓗 : ℕ → Set (𝒳 → ℝ) := fun j => (fun f => (X j).indicator f) '' 𝓖 with h𝓗def
  have h𝓗sub : ∀ j, 𝓗 j ⊆ (fun f => (X j).indicator f) '' 𝓕 := fun j => (hsepj j).1
  have h𝓗c : ∀ j, (𝓗 j).Countable := fun j => (hsepj j).2.1
  choose N hN0 hNapprox using fun j => (hsepj j).2.2
  set D : ℕ → ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun j n ω =>
    (toMeasurable (Measure.pi fun _ : Fin n => P) (N j n)).indicator (fun _ => ⊤)
        (fun i : Fin n => canonSample i ω) +
      empProcSup P (𝓗 j) (fun i : Fin n => canonSample i ω) with hDdef
  have hsamp : ∀ n, Measurable fun ω (i : Fin n) => canonSample (𝒳 := 𝒳) i ω := fun n =>
    measurable_pi_iff.2 fun i => measurable_canonSample (i : ℕ)
  have hDm : ∀ j n, Measurable (D j n) := fun j n =>
    ((measurable_const.indicator (measurableSet_toMeasurable _ _)).comp (hsamp n)).add
      ((measurable_empProcSup (P := P) (h𝓗c j) (fun h hh => hmj j h (h𝓗sub j hh)) n).comp
        (hsamp n))
  have hDle : ∀ j n ω, ∀ f ∈ 𝓕, ENNReal.ofReal
      |empProc P ((X j).indicator f) (fun i : Fin n => canonSample i ω)| ≤ D j n ω := by
    intro j n ω f hf
    by_cases hω : (fun i : Fin n => canonSample i ω) ∈
        toMeasurable (Measure.pi fun _ : Fin n => P) (N j n)
    · simp only [D, indicator_of_mem hω, top_add, le_top]
    · have hy : (fun i : Fin n => canonSample i ω) ∉ N j n := fun h =>
        hω (subset_toMeasurable _ _ h)
      obtain ⟨g, hg, hL, hp⟩ := hNapprox j n _ hy _ ⟨f, hf, rfl⟩
      refine le_trans ?_ le_add_self
      refine ofReal_abs_empProc_le_empProcSup_of_tendsto hg (fun m => ?_)
        (hmemLp _ ((h𝓕m f hf).indicator (hXm j)) (hindF' j f hf)) hL _ hp
      obtain ⟨f', hf', hfeq⟩ := h𝓗sub j (hg m)
      rw [← hfeq]
      exact hmemLp _ ((h𝓕m f' hf').indicator (hXm j)) (hindF' j f' hf')
  -- the uniform entropy bound
  set A := vcMajorEntropyConst 2 (V + 1)
  set B : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (Real.log 2) * 2 +
    128 * Real.sqrt A * (2 : ℝ) ^ (1 / 4 : ℝ)) with hBdef
  have hJ : ∀ j, uniformEntropyIntegral (𝓗 j) (Fj j) 2 ≤ B := by
    intro j
    refine uniformEntropyIntegral_indicator_le_of_isVCMajor
      (fun h hh => hmj j h (h𝓗sub j hh))
      (fun s hs => hVj j s (hs.mono_left (upperLevelSets_mono (h𝓗sub j)))) (hXm j)
      (by positivity) (fun h hh => hbound j h (h𝓗sub j hh)) ?_ zero_le_two le_rfl
    rintro h hh x hx
    obtain ⟨f, -, rfl⟩ := hh
    exact indicator_of_notMem hx _
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set C0 : ℝ≥0∞ := 2 ^ (2 : ℝ)⁻¹ * 6 * (3 ^ (2 : ℝ) * 16 * (2 * (1 + K * B)) + 2) with hC0
  have hDc : ∀ j n, ∫⁻ ω, D j n ω ∂canonLaw P ≤ C0 * eLpNorm (Fj j) 2 P := by
    intro j n
    have hzero : ∫⁻ ω, (toMeasurable (Measure.pi fun _ : Fin n => P) (N j n)).indicator
        (fun _ => (⊤ : ℝ≥0∞)) (fun i : Fin n => canonSample i ω) ∂canonLaw P = 0 := by
      have hmap : (canonLaw P).map (fun ω (i : Fin n) => canonSample i ω) =
          Measure.pi fun _ : Fin n => P :=
        map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) n
      rw [← lintegral_map (measurable_const.indicator (measurableSet_toMeasurable _ _))
        (hsamp n), hmap, lintegral_indicator_const (measurableSet_toMeasurable _ _),
        measure_toMeasurable, hN0 j n, mul_zero]
    have hm1 : Measurable fun ω => (toMeasurable (Measure.pi fun _ : Fin n => P) (N j n)).indicator
        (fun _ => (⊤ : ℝ≥0∞)) (fun i : Fin n => canonSample i ω) :=
      (measurable_const.indicator (measurableSet_toMeasurable _ _)).comp (hsamp n)
    simp only [D]
    rw [lintegral_add_left hm1, hzero, zero_add]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [empProcSup_fin_zero, lintegral_zero, zero_le]
    have h := rpow_lintegral_empProcSup_le_uniformEntropy_of_le_two (canonLaw P)
      measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) (h𝓗c j)
      (fun h hh => hmj j h (h𝓗sub j hh)) (hFjm j)
      (fun h hh x => by
        obtain ⟨f', hf', hfeq⟩ := h𝓗sub j hh
        rw [← hfeq]; exact hindF j f' hf' x) hn le_rfl one_le_two
    simp only [ENNReal.rpow_one, inv_one] at h
    refine h.trans ?_
    calc 2 ^ (2 : ℝ)⁻¹ * 6 * (3 ^ (2 : ℝ) * 16 * (2 * (1 + ↑rademacherConst *
          uniformEntropyIntegral (𝓗 j) (Fj j) 2) * eLpNorm (Fj j) 2 P) + 2 * eLpNorm (Fj j) 2 P)
        ≤ 2 ^ (2 : ℝ)⁻¹ * 6 * (3 ^ (2 : ℝ) * 16 * (2 * (1 + K * B) * eLpNorm (Fj j) 2 P) +
          2 * eLpNorm (Fj j) 2 P) := by gcongr; exact hJ j
      _ = C0 * eLpNorm (Fj j) 2 P := by rw [hC0]; ring
  have hC0t : C0 ≠ ⊤ := by
    rw [hC0]
    have h2 : (2 : ℝ≥0∞) ^ (2 : ℝ)⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
    have h3 : (3 : ℝ≥0∞) ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
    have hK : K ≠ ⊤ := ENNReal.coe_ne_top
    have hB : B ≠ ⊤ := ENNReal.ofReal_ne_top
    finiteness
  refine isDonskerL2_of_partition hXm hdisj hcov h𝓕m hFm hF2 hF hD D hDm hDle hDc ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hC0t hsumE

/-- **Theorem 2.6.15** (van der Vaart and Wellner 2023, p. 212). A nonempty, pointwise separable
VC-major class of measurable functions with a measurable envelope `F` such that
`∫₀^∞ P(F > x)^{1/2} dx < ∞` is `P`-Donsker. Deviations: `𝓕` is nonempty (needed for the
`IsDonsker` form); the envelope `F` is measurable and real-valued; a non-measurable envelope
can be replaced by a measurable majorant only if one is available that is finite everywhere and
keeps the condition; see also `isDonskerL2_of_isVCMajor`. -/
theorem isDonsker_of_isVCMajor {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hVC : IsVCMajor 𝓕)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hI : ∫⁻ x in Ioi (0 : ℝ), P {z | x < F z} ^ (1 / 2 : ℝ) ≠ ⊤) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonsker P 𝓕 := by
  obtain ⟨⟨f₀, hf₀⟩⟩ := ‹Nonempty 𝓕›
  have hF2 := memLp_two_of_lintegral_sqrt_measure_ne_top hFm
    (fun x => (abs_nonneg _).trans (hF f₀ hf₀ x)) hI
  exact (isDonskerL2_of_isVCMajor h𝓕m hVC hFm hF hI hsep).isDonsker h𝓕m
    (hF2.integrable one_le_two) hF

/-! ### Non-vacuity: an unbounded monotone class under the normal law -/

/-- The clipped identities `x ↦ max (min x q) 0 = (x ∧ q)⁺`, `q ∈ ℚ`, on `ℝ`. -/
def clippedIdClass : Set (ℝ → ℝ) :=
  Set.range fun q : ℚ => fun x : ℝ => max (min x q) 0

/-- The class `clippedIdClass` has no constant envelope, so the bounded case of Theorem 2.6.15
(`isDonsker_of_isVCMajor_bounded`) does not apply to it. -/
theorem not_exists_bound_clippedIdClass : ¬ ∃ M : ℝ, ∀ f ∈ clippedIdClass, ∀ x, |f x| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨q, hq⟩ := exists_rat_gt (max M 0)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq
  have h := hM _ ⟨q, rfl⟩ q
  simp only [min_self, max_eq_left hq0.le, abs_of_pos hq0] at h
  linarith [le_max_left M 0]

/-- **Non-vacuity of Theorem 2.6.15 with an unbounded envelope.** Under the standard normal law,
the class `clippedIdClass` of clipped identities `x ↦ (x ∧ q)⁺`, `q ∈ ℚ`, is Donsker: it is
VC-major (nondecreasing functions), countable, and its envelope `F(x) = x⁺` is unbounded
(`not_exists_bound_clippedIdClass`) but has a finite third moment, so
`∫₀^∞ P(F > x)^{1/2} dx < ∞` (`lintegral_sqrt_measure_ne_top_of_lintegral_rpow`). The example
only shows that the hypotheses can hold with an unbounded envelope: the class is also
VC-subgraph (a chain of subgraphs), with a square-integrable envelope, so its Donsker property
already follows from Theorem 2.5.2. -/
example : IsDonsker (gaussianReal 0 1) clippedIdClass := by
  have hne : Nonempty clippedIdClass := ⟨⟨_, 0, rfl⟩⟩
  have hm : ∀ f ∈ clippedIdClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact (measurable_id.min measurable_const).max measurable_const
  have hmono : ∀ f ∈ clippedIdClass, Monotone f := by
    rintro _ ⟨q, rfl⟩ x y hxy
    exact max_le_max (min_le_min_right _ hxy) le_rfl
  have hF : ∀ f ∈ clippedIdClass, ∀ x, |f x| ≤ max x 0 := by
    rintro _ ⟨q, rfl⟩ x
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (min_le_left _ _) le_rfl
  have hsep : IsPointwiseSeparable (gaussianReal 0 1) clippedIdClass clippedIdClass :=
    isPointwiseSeparable_of_forall subset_rfl (Set.countable_range _) fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩
  have hFm : Measurable fun x : ℝ => max x 0 := measurable_id.max measurable_const
  have h3 : ∫⁻ x, ‖max x 0‖ₑ ^ (3 : ℝ) ∂gaussianReal 0 1 ≠ ⊤ := by
    have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) 3
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp)
      hmem.aestronglyMeasurable).1 hmem.eLpNorm_lt_top
    refine ne_top_of_le_ne_top hlt.ne (lintegral_mono fun x => ?_)
    have hle : ‖max x 0‖ₑ ≤ ‖x‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left h]
    simpa using ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 3)
  exact isDonsker_of_isVCMajor hm (isVCMajor_of_monotone hmono) hFm hF
    (lintegral_sqrt_measure_ne_top_of_lintegral_rpow hFm (by norm_num : (2 : ℝ) < 3) h3) hsep

end EmpiricalProcess
