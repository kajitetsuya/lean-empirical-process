/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.EmpiricalConvergence
import DependentEmpiricalProcess.FiniteDimensional
import DependentEmpiricalProcess.MixingUniformLaw
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Weak.EmpiricalLInf
import StrongMixing.Moments
import StrongMixing.Series

/-!
# Asymptotic equicontinuity in a norm

A Donsker theorem makes the increments of the empirical process small over all pairs of functions that are close to each
other in a norm that controls the increments of single pairs. Z- and M-estimators need the theorem in this form. It
follows from the conclusion of any Donsker theorem, so it applies to every Donsker theorem of this library.

* `exists_eventually_measure_empProc_sub_le_of_weakConv`: the general statement, for an arbitrary dependence.
* `lintegral_centeredSum_sq_le`: the second moment of a sum along a strongly mixing sequence is at most a multiple of the
  squared norm of Doukhan, Massart, and Rio.
* `exists_eventually_measure_empProc_sub_le_of_betaNorm`: equicontinuity in the norm of Doukhan, Massart, and Rio.
* `exists_eventually_measure_empProc_sub_le_of_bounded`: equicontinuity in `L₂` for uniformly bounded classes, if the
  mixing coefficients are summable.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒳 : Type*}
  [MeasurableSpace 𝒳] {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {a b : ℕ → ℝ} {F : Set (𝒳 → ℝ)}

/-- **Equicontinuity from weak convergence.** If the empirical process converges weakly to a tight limit, and if its
increments for single pairs `f, g` are small in mean when `d (f - g)` is small, then the increments are small uniformly
over all such pairs. -/
theorem exists_eventually_measure_empProc_sub_le_of_weakConv (hXm : ∀ i, Measurable (X i)) {P : Measure 𝒳}
    (hFm : ∀ f ∈ F, Measurable f) (hFi : ∀ f ∈ F, Integrable f P) (hB : IsPointwiseCenteredBounded P F)
    {ν : Measure (LInf F)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P hB fun i : Fin n => X i ω) atTop ν)
    {d : (𝒳 → ℝ) → ℝ≥0∞} (hd : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ F, ∀ g ∈ F, d (f - g) < ENNReal.ofReal δ →
      ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ‖empProc P (f - g) fun i : Fin n => X i ω‖ₑ ∂μ ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f ∈ F, ∃ g ∈ F, d (f - g) < ENNReal.ofReal δ ∧ x < |empProc P (f - g) fun i : Fin n => X i ω|} ≤ η := by
  obtain ⟨η', hη', hηη⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η := by
    refine ⟨(min η 1).toReal, ENNReal.toReal_pos (lt_min hη one_pos).ne' (by simp), ?_⟩
    rw [ENNReal.ofReal_toReal (by simp)]; exact min_le_left _ _
  obtain ⟨δ₀, hδ₀, hlim⟩ := (asymptoticallyEquicontinuous_truncDist_of_weakConv hν hw).2 x η' hx hη'
  obtain ⟨δ, hδ, hδd⟩ := hd (δ₀ / 2) (by positivity)
  have hdist : ∀ f g : F, d (f.1 - g.1) < ENNReal.ofReal δ → truncDist ν f g < δ₀ := fun f g hfg => by
    let φ : BoundedContinuousFunction (LInf F) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => min |z f - z g| 1) (continuous_min_abs_sub_one f g) 1 fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _
    have h1 : truncDist ν f g ≤ δ₀ / 2 := by
      refine le_of_tendsto (hw φ) ?_
      filter_upwards [hδd f.1 f.2 g.1 g.2 hfg] with n hn
      have hmeas : Measurable fun ω => empProc P (f.1 - g.1) fun i : Fin n => X i ω := by
        have h (i : Fin n) : Measurable fun ω => (f.1 - g.1) (X i ω) := ((hFm _ f.2).sub (hFm _ g.2)).comp (hXm i)
        unfold empProc
        exact (Finset.measurable_fun_sum _ fun i _ => (h i).sub_const _).const_mul _
      have hint : Integrable (fun ω => empProc P (f.1 - g.1) fun i : Fin n => X i ω) μ :=
        ⟨hmeas.aestronglyMeasurable, hn.trans_lt ENNReal.ofReal_lt_top⟩
      refine (outerExp_le_integral ⟨1, fun ω => ?_⟩ (continuous_abs.measurable.comp hmeas) hint.abs fun ω => ?_).trans ?_
      · exact φ.norm_coe_le_norm _ |>.trans (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _)
      · change min |empProc P f.1 _ - empProc P g.1 _| 1 ≤ |empProc P (f.1 - g.1) _|
        rw [empProc_sub (hFi _ f.2) (hFi _ g.2)]; exact min_le_left _ _
      · change ∫ ω, ‖empProc P (f.1 - g.1) fun i : Fin n => X i ω‖ ∂μ ≤ δ₀ / 2
        rw [integral_norm_eq_lintegral_eNorm hmeas.aestronglyMeasurable]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hn
    linarith
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlim] with n hn
  refine (measure_mono ?_).trans (hn.le.trans hηη)
  rintro ω ⟨f, hf, g, hg, h1, h2⟩
  refine ⟨⟨f, hf⟩, ⟨g, hg⟩, hdist ⟨f, hf⟩ ⟨g, hg⟩ h1, ?_⟩
  rw [empProc_sub (hFi _ hf) (hFi _ hg)] at h2
  exact h2

/-- **Second moments of sums** along a strongly mixing sequence. -/
theorem lintegral_centeredSum_sq_le (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) {P : Measure 𝒳}
    (hP : ∀ i, μ.map (X i) = P) {h : 𝒳 → ℝ} (hh : Measurable h) (n : ℕ) :
    ∫⁻ ω, ‖centeredSum μ X n h ω‖ₑ ^ 2 ∂μ ≤ n * (512 * betaNormSq P b h) := by
  have : IsProbabilityMeasure P := hP 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [centeredSum]
  by_cases hb : betaNormSq P b h = ∞
  · rw [hb, ENNReal.mul_top (by simp), ENNReal.mul_top (by simpa using hn.ne')]; exact le_top
  let g : 𝒳 → ℝ := fun x => h x - ∫ y, h y ∂P
  have hgm : Measurable g := hh.sub_const _
  have hgb : betaNormSq P b g ≤ 4 * betaNormSq P b h := betaNormSq_sub_integral_le hh
  have hh2 : MemLp h 2 P := memLp_two_of_betaNorm_ne_top hh (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb)
  have hg2 : MemLp g 2 P := hh2.sub (memLp_const _)
  let 𝒢' : Filtration ℕ mΩ := ⟨𝒢, hX.past_mono, hX.past_le⟩
  have hsum : ∀ ω, centeredSum μ X n h ω = ∑ i ∈ Finset.range n, g (X i ω) := fun ω => by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = h (X i ω) - ∫ y, h y ∂P
    rw [← hP i, integral_map (hX.measurable i).aemeasurable hh.aestronglyMeasurable]
  have key := lintegral_iSup_sum_sq_le_of_mixing (𝒢 := 𝒢') (X := fun i ω => g (X i ω)) (a := fun k => b k / 2)
    (fun i => by
      have := hg2; rw [← hP i] at this
      exact this.comp_measurePreserving ⟨hX.measurable i, rfl⟩)
    (fun i => (hgm.comp (hX.measurable_past i)).stronglyMeasurable)
    (fun j i => (hX.mixing j i).levelMixingLE (hgm.comp (hX.measurable_future (j + i))))
    (fun i => by
      have : ∫ ω, g (X i ω) ∂μ = ∫ x, g x ∂P := by
        rw [← hP i, integral_map (hX.measurable i).aemeasurable hgm.aestronglyMeasurable]
      rw [this, integral_sub (hh2.integrable one_le_two) (integrable_const _)]; simp) n
  have hq : ∀ i, mixingIntegral μ (fun k => b k / 2) (fun ω => g (X i ω)) = mixingIntegral P (fun k => b k / 2) g :=
    fun i => by
    have : normQuantile μ (fun ω => g (X i ω)) = normQuantile P g := tailQuantile_eq_of_tail_eq fun t => by
      rw [← hP i, Measure.map_apply (hX.measurable i) (measurableSet_lt measurable_const hgm.eNorm)]; rfl
    simp only [mixingIntegral, this]
  calc ∫⁻ ω, ‖centeredSum μ X n h ω‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, g (X i ω)‖ₑ ^ 2 ∂μ := lintegral_mono fun ω => by
        rw [hsum]; exact le_iSup₂ (f := fun k (_ : k ≤ n) => ‖∑ i ∈ Finset.range k, g (X i ω)‖ₑ ^ 2) n le_rfl
    _ ≤ 64 * ∑ k ∈ Finset.range n, mixingIntegral P (fun k => b k / 2) g := by
        refine key.trans (le_of_eq ?_); simp only [hq]
    _ ≤ 64 * (n * (2 * (4 * betaNormSq P b h))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact (mixingIntegral_le_two_mul_betaNormSq hgm).trans (by gcongr)
    _ = _ := by ring

/-- For functions bounded by a constant and summable rates, the norm of Doukhan, Massart, and Rio is small if the `L₂`
norm is small. -/
theorem exists_forall_betaNorm_lt_of_eLpNorm_two_lt (hb : Summable b) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Measure 𝒳) [IsProbabilityMeasure P] (h : 𝒳 → ℝ), Measurable h → (∀ x, |h x| ≤ B) →
      eLpNorm h 2 P < ENNReal.ofReal δ → betaNorm P b h < ENNReal.ofReal ε := by
  have hlen : ∫⁻ u in Ioo 0 1, betaLength b u ≠ ∞ := by
    have h := lintegral_mixingLength_rpow_ne_top (a := fun k => b (k + 1) / 2) (s := 1) le_rfl (by
      have : Summable fun k : ℕ => b (k + 1) := (summable_nat_add_iff 1).2 hb
      simpa [mul_div_cancel₀] using this.tsum_ofReal_ne_top)
    simp only [ENNReal.rpow_one] at h
    exact h
  -- cut the length of the blocks at a high level
  set D : ℝ≥0∞ := ENNReal.ofReal B ^ 2 with hD
  have hDt : D ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2 / 2) := ENNReal.ofReal_pos.2 (by positivity)
  have hlim := ENNReal.Tendsto.mul_const (b := D)
    (tendsto_setLIntegral_lt_zero (P := volume.restrict (Ioo (0 : ℝ) 1)) (measurable_betaLength b) hlen) (Or.inr hDt)
  rw [zero_mul] at hlim
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hε2)).exists
  refine ⟨√(ε ^ 2 / (2 * (M + 1))), by positivity, fun P _ h hh hhB hδ => ?_⟩
  have hq : ∀ u, normQuantile P h u ≤ ENNReal.ofReal B := fun u => tailQuantile_le_of_ae_le (.of_forall fun x => by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hhB x)) u
  have hQm : Measurable fun u => normQuantile P h u ^ 2 := (measurable_tailQuantile _ _).pow_const 2
  have hS : MeasurableSet {u | (M : ℝ≥0∞) < betaLength b u} := measurableSet_lt measurable_const (measurable_betaLength b)
  have h1 : betaNormSq P b h ≤ M * ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P +
      (∫⁻ u in {u | (M : ℝ≥0∞) < betaLength b u}, betaLength b u ∂(volume.restrict (Ioo (0 : ℝ) 1))) * D := by
    calc betaNormSq P b h ≤ ∫⁻ u in Ioo 0 1, (M * normQuantile P h u ^ 2 +
          {u | (M : ℝ≥0∞) < betaLength b u}.indicator (betaLength b) u * D) := by
          refine lintegral_mono fun u => ?_
          by_cases hu : (M : ℝ≥0∞) < betaLength b u
          · rw [indicator_of_mem (show u ∈ {u | (M : ℝ≥0∞) < betaLength b u} from hu)]
            exact (mul_le_mul' le_rfl (pow_le_pow_left (hq u) 2)).trans le_add_self
          · exact (mul_le_mul' (not_lt.1 hu) le_rfl).trans le_self_add
      _ ≤ _ := by
          rw [lintegral_add_left (hQm.const_mul _), lintegral_const_mul _ hQm,
            lintegral_mul_const _ ((measurable_betaLength b).indicator hS), lintegral_indicator hS]
          gcongr
          rw [← lintegral_normQuantile_sq (P := P) hh]
  have h2 : ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (ε ^ 2 / (2 * (M + 1))) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh.aestronglyMeasurable] at hδ
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hδ
    have := pow_le_pow_left hδ.le 2
    rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity)] at this
  have h3 : (M : ℝ≥0∞) * ∫⁻ x, ‖h x‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (ε ^ 2 / 2) := by
    refine (mul_le_mul' le_rfl h2).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_nonneg ε]
  have h4 : betaNormSq P b h < ENNReal.ofReal (ε ^ 2) := by
    refine h1.trans_lt ((ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3) h3 hM).trans_le ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith)
  calc betaNorm P b h < ENNReal.ofReal (ε ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_lt_rpow h4 (by norm_num)
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hε.le]

/-- The empirical process at one function is bounded in mean by the norm of Doukhan, Massart, and Rio. -/
theorem lintegral_eNorm_empProc_le (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) {P : Measure 𝒳}
    (hP : ∀ i, μ.map (X i) = P) {h : 𝒳 → ℝ} (hh : Measurable h) (n : ℕ) :
    ∫⁻ ω, ‖empProc P h fun i : Fin n => X i ω‖ₑ ∂μ ≤ 23 * betaNorm P b h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empProc]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [← inv_sqrt_mul_centeredSum hX.measurable hP hh n, eNorm_mul]
  rw [lintegral_const_mul _ (measurable_centeredSum hX.measurable n hh).eNorm]
  have h1 : ∫⁻ ω, ‖centeredSum μ X n h ω‖ₑ ∂μ ≤ (n * (512 * betaNormSq P b h)) ^ (1 / 2 : ℝ) := by
    refine (lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_centeredSum hX.measurable n hh).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow (lintegral_centeredSum_sq_le hX hP hh n) (by norm_num)
  have h2 : ‖(√(n : ℝ))⁻¹‖ₑ * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) = 1 := by
    rw [Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hn0.le (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, inv_mul_cancel₀ (Real.sqrt_pos.2 hn0).ne',
      ENNReal.ofReal_one]
  have h3 : (512 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 23 := by
    calc (512 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ (23 ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num); rw [ENNReal.rpow_two]; norm_num
      _ = 23 := by rw [← ENNReal.rpow_mul]; norm_num
  calc _ ≤ ‖(√(n : ℝ))⁻¹‖ₑ * (n * (512 * betaNormSq P b h)) ^ (1 / 2 : ℝ) := by gcongr
    _ = ‖(√(n : ℝ))⁻¹‖ₑ * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * (512 ^ (1 / 2 : ℝ) * betaNorm P b h) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), betaNorm]; ring
    _ ≤ 23 * betaNorm P b h := by rw [h2, one_mul]; gcongr

section Norms

variable (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) {P : Measure 𝒳} (hP : ∀ i, μ.map (X i) = P)
  (hFm : ∀ f ∈ F, Measurable f) (hB : IsPointwiseCenteredBounded P F) {ν : Measure (LInf F)} [IsProbabilityMeasure ν]
  (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
  (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P hB fun i : Fin n => X i ω) atTop ν)

include hX hP hFm hν hw

/-- **Equicontinuity in the norm of Doukhan, Massart, and Rio**, for a class with a Donsker theorem along a strongly
mixing sequence with coefficients `b k / 2`. This covers absolutely regular sequences with coefficients `b k`. -/
theorem exists_eventually_measure_empProc_sub_le_of_betaNorm (hFi : ∀ f ∈ F, Integrable f P) {x : ℝ} (hx : 0 < x)
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f ∈ F, ∃ g ∈ F, betaNorm P b (f - g) < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) fun i : Fin n => X i ω|} ≤ η := by
  refine exists_eventually_measure_empProc_sub_le_of_weakConv hX.measurable hFm hFi hB hν hw
    (fun ε hε => ⟨ε / 23, by positivity, fun f hf g hg hfg => .of_forall fun n => ?_⟩) hx hη
  refine (lintegral_eNorm_empProc_le hX hP ((hFm f hf).sub (hFm g hg)) n).trans ?_
  calc 23 * betaNorm P b (f - g) ≤ 23 * ENNReal.ofReal (ε / 23) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp

/-- **Equicontinuity in `L₂`** for a uniformly bounded class with a Donsker theorem along a strongly mixing sequence with
summable coefficients. -/
theorem exists_eventually_measure_empProc_sub_le_of_bounded (hb : Summable b) {B : ℝ} (hFB : ∀ f ∈ F, ∀ x, |f x| ≤ B)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f ∈ F, ∃ g ∈ F, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) fun i : Fin n => X i ω|} ≤ η := by
  have : IsProbabilityMeasure P := hP 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hFi : ∀ f ∈ F, Integrable f P := fun f hf =>
    Integrable.of_bound (hFm f hf).aestronglyMeasurable B (.of_forall (hFB f hf))
  obtain ⟨δ, hδ, h⟩ := exists_eventually_measure_empProc_sub_le_of_betaNorm hX hP hFm hB hν hw hFi hx hη
  obtain ⟨δ', hδ', h'⟩ := exists_forall_betaNorm_lt_of_eLpNorm_two_lt (𝒳 := 𝒳) hb (2 * B) hδ
  refine ⟨δ', hδ', h.mono fun n hn => (measure_mono ?_).trans hn⟩
  rintro ω ⟨f, hf, g, hg, h1, h2⟩
  exact ⟨f, hf, g, hg, h' P (f - g) ((hFm f hf).sub (hFm g hg))
    (fun y => (abs_sub _ _).trans (by linarith [hFB f hf y, hFB g hg y])) h1, h2⟩

end Norms

end DependentEmpiricalProcess
