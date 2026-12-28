/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BracketingDonsker
import DependentEmpiricalProcess.Clip
import EmpiricalProcess.Bracketing.PowerMajorant
import EmpiricalProcess.Bracketing.Transport
import StrongMixing.Moments

/-!
# Brackets in `L_p` for absolutely regular sequences

The norm of Doukhan, Massart, and Rio is bounded by a multiple of the `L_p` norm if the mixing rates are fast enough, so
the Donsker theorem holds with `L_p` brackets.

* `exists_betaNorm_le_mul_eLpNorm`: the bound for `p > 2` and `∑ₖ k ^ (2 / (p - 2)) b k < ∞`.
* `betaNorm_le_mul_eLpNorm_top`: the bound for `p = ∞` and `∑ₖ b k < ∞`.
* `exists_weakConv_empProcLInfOf_of_eLpNorm_brackets`: the Donsker theorem with `L_p` brackets.
* `exists_weakConv_empProcLInfOf_of_polynomial_brackets`: uniformly bounded classes whose `L₁` bracketing numbers grow
  at most polynomially, for mixing rates with `∑ₖ k ^ r b k < ∞` for some `r > 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {b : ℕ → ℝ} {F : Set (𝒳 → ℝ)}

/-- The norm of Doukhan, Massart, and Rio is at most a multiple of the `L_p` norm if `∑ₖ k ^ (2 / (p - 2)) b k < ∞`. -/
theorem exists_betaNorm_le_mul_eLpNorm {p : ℝ} (hp : 2 < p) (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (2 / (p - 2)) * b k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure 𝒳) [IsProbabilityMeasure P] (h : 𝒳 → ℝ), Measurable h →
      betaNorm P b h ≤ ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set s := p / (p - 2) with hs
  have hs1 : s - 1 = 2 / (p - 2) := by rw [hs]; field_simp; ring
  have hs2 : 1 ≤ s := by rw [hs, le_div_iff₀ hp2]; linarith
  have hr0 : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have h1 : ∫⁻ u in Ioo 0 1, betaLength b u ^ s ≠ ∞ := by
    refine lintegral_mixingLength_rpow_ne_top hs2 ?_
    have h2 : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (s - 1) * (2 * (b (k + 1) / 2)) := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (by have := hb0 (k + 1); positivity))
        (fun k => ?_) ((summable_nat_add_iff 1).2 hb)
      rw [hs1, show 2 * (b (k + 1) / 2) = b (k + 1) by ring]
      push_cast
      gcongr
      · exact hb0 _
      · linarith
    simp_rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (_ : ℕ) + 1) _)]
    exact h2.tsum_ofReal_ne_top
  set K : ℝ≥0∞ := (∫⁻ u in Ioo 0 1, betaLength b u ^ s) ^ (1 - 2 / p) with hK
  have hKt : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr0.le h1
  have hKt' : K ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKt
  refine ⟨(K ^ (1 / 2 : ℝ)).toReal + 1, by positivity, fun P _ h hh => ?_⟩
  have h3 := lintegral_mul_normQuantile_sq_le (μ := P) hh.aestronglyMeasurable hp 1 (measurable_betaLength b)
  have h4 : betaNormSq P b h ≤ K * eLpNorm h (ENNReal.ofReal p) P ^ (2 : ℝ) := by
    refine h3.trans (le_of_eq ?_)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul]
    congr 2; ring
  calc betaNorm P b h ≤ (K * eLpNorm h (ENNReal.ofReal p) P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h4 (by norm_num)
    _ = K ^ (1 / 2 : ℝ) * eLpNorm h (ENNReal.ofReal p) P := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul (eLpNorm h (ENNReal.ofReal p) P)]; norm_num
    _ ≤ _ := by
        gcongr
        exact (ENNReal.ofReal_toReal hKt').symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The norm of Doukhan, Massart, and Rio is at most a multiple of the essential supremum if `∑ₖ b k < ∞`. -/
theorem betaNorm_le_mul_eLpNorm_top (hb0 : ∀ k, 0 ≤ b k) (hb : Summable b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure 𝒳) [IsProbabilityMeasure P] (h : 𝒳 → ℝ), Measurable h →
      betaNorm P b h ≤ ENNReal.ofReal C * eLpNorm h ∞ P := by
  have hb1 : Summable fun k => b (k + 1) := (summable_nat_add_iff 1).2 hb
  have hT : 0 ≤ ∑' k, b (k + 1) := tsum_nonneg fun k => hb0 _
  refine ⟨√(1 + ∑' k, b (k + 1)), by positivity, fun P _ h hh => ?_⟩
  set M := eLpNorm h ∞ P with hM
  have hQ : ∀ u, normQuantile P h u ^ 2 ≤ M ^ 2 := fun u => pow_le_pow_left (tailQuantile_le_of_ae_le (by
    rw [hM, eLpNorm_exponent_top hh.aestronglyMeasurable]; exact ae_le_eLpNormEssSup) u) 2
  have h1 : betaNormSq P b h ≤ ENNReal.ofReal (1 + ∑' k, b (k + 1)) * M ^ 2 := by
    rw [betaNormSq_eq hh, ENNReal.ofReal_add zero_le_one hT, add_mul, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_tsum_of_nonneg (fun k => hb0 _) hb1, ← ENNReal.tsum_mul_right]
    refine add_le_add ?_ (tsum_le_tsum fun k => ?_)
    · rw [← lintegral_normQuantile_sq hh]
      refine (lintegral_mono fun u => hQ u).trans (le_of_eq ?_)
      simp
    · refine (lintegral_mono fun u => hQ u).trans (le_of_eq ?_)
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, mul_comm]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The bracketing integral for `L_q` brackets with measurable endpoints. -/
noncomputable def eLpNormBracketingIntegral (P : Measure 𝒳) (q : ℝ≥0∞) (δ : ℝ) (F : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  bracketingIntegral MeasurableBracket (fun l u => eLpNorm (u - l) q P) δ F

theorem betaBracketingIntegral_ne_top_of_le {P : Measure 𝒳} {q : ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hle : ∀ h : 𝒳 → ℝ, Measurable h → betaNorm P b h ≤ ENNReal.ofReal C * eLpNorm h q P) {δ : ℝ}
    (hJ : eLpNormBracketingIntegral P q δ F ≠ ∞) : betaBracketingIntegral (fun _ : ℕ => P) b (C * δ) F ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ)
    (bracketingIntegral_le_of_bracketingNumber_le hC (fun ε hε => ?_) δ)
  refine bracketingNumber_le_of_map (fun l u => (l, u)) (fun l u h hlu hw => ⟨h, hlu, ?_⟩)
    fun f hf => ⟨f, hf, fun _ _ _ h₁ h₂ => ⟨h₁, h₂⟩⟩
  refine lt_of_le_of_lt (iSup_le fun _ => hle _ (h.2.sub h.1)) ?_
  rw [ENNReal.ofReal_mul hC.le]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top hw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳}

/-- **The Donsker theorem with `L_p` brackets for absolutely regular sequences**, for `p > 2` and mixing rates with
`∑ₖ k ^ (2 / (p - 2)) b k < ∞`. -/
theorem exists_weakConv_empProcLInfOf_of_eLpNorm_brackets (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsPairwiseStationary μ X) {p : ℝ} (hp : 2 < p)
    (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (2 / (p - 2)) * b k) (hne : F.Nonempty)
    (hFm : ∀ f ∈ F, Measurable f) (hFp : ∀ f ∈ F, MemLp f (ENNReal.ofReal p) (μ.map (X 0))) {δ : ℝ} (hδ : 0 < δ)
    (hJ : eLpNormBracketingIntegral (μ.map (X 0)) (ENNReal.ofReal p) δ F ≠ ∞) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → F), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hp2 : 0 < p - 2 := by linarith
  obtain ⟨C, hC, hle⟩ := exists_betaNorm_le_mul_eLpNorm (𝒳 := 𝒳) hp hX.rate_nonneg hb
  have hb1 : Summable b := Summable.of_nonneg_of_le hX.rate_nonneg (fun k =>
    le_mul_of_one_le_left (hX.rate_nonneg k) (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by positivity))) hb
  refine exists_weakConv_empProcLInfOf_of_isAbsolutelyRegular hX hst hb1.tendsto_atTop_zero hne hFm (fun f hf => ?_)
    (mul_pos hC hδ) (betaBracketingIntegral_ne_top_of_le hC (hle _) hJ)
  have h1 : betaNorm (μ.map (X 0)) b f ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFp f hf).eLpNorm_ne_top) (hle _ f (hFm f hf))
  exact fun h => h1 (by rw [betaNorm, h, ENNReal.top_rpow_of_pos (by norm_num)])

/-- **The Donsker theorem for uniformly bounded classes with polynomial `L₁` bracketing numbers**, under absolute
regularity with `∑ₖ k ^ r b k < ∞` for some `r > 0`. -/
theorem exists_weakConv_empProcLInfOf_of_polynomial_brackets (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsPairwiseStationary μ X) {r : ℝ} (hr : 0 < r) (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * b k)
    (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) {M : ℝ} (hM : 0 < M) (hFM : ∀ f ∈ F, ∀ x, |f x| ≤ M)
    {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w) {s : ℕ}
    (hN : ∀ ε : ℝ, 0 < ε → bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 (μ.map (X 0)))
      (ENNReal.ofReal ε) F ≤ ((⌈A / ε ^ w⌉₊ + 1) ^ s : ℕ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → F), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  set P := μ.map (X 0) with hP
  set p := 2 + 2 / r with hp
  have hp2 : 2 < p := by rw [hp]; have : 0 < 2 / r := by positivity
                         linarith
  have hp0 : 0 < p := by linarith
  have hpr : 2 / (p - 2) = r := by rw [hp]; field_simp; ring
  set D : ℝ := (2 * M) ^ (p - 1) with hD
  have hD0 : 0 < D := by positivity
  have hNp : ∀ ε : ℝ, 0 < ε → bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) (ENNReal.ofReal p) P)
      (ENNReal.ofReal ε) F ≤ bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 P)
        (ENNReal.ofReal (ε ^ p / D)) F := fun ε hε => by
    refine bracketingNumber_le_of_map (fun l u => (fun x => clip M (l x), fun x => clip M (u x))) (fun l u h hlu hs => ?_)
      fun f hf => ⟨f, hf, fun l u _ h₁ h₂ => ⟨fun x => ?_, fun x => ?_⟩⟩
    · refine ⟨⟨(measurable_clip M).comp h.1, (measurable_clip M).comp h.2⟩, fun x => monotone_clip M (hlu x), ?_⟩
      have hm : Measurable fun x => clip M (u x) - clip M (l x) := ((measurable_clip M).comp h.2).sub ((measurable_clip M).comp h.1)
      have h1 : ∀ x, ‖clip M (u x) - clip M (l x)‖ₑ ^ p ≤ ENNReal.ofReal D * ‖(u - l) x‖ₑ := fun x => by
        have a1 : 0 ≤ clip M (u x) - clip M (l x) := sub_nonneg.2 (monotone_clip M (hlu x))
        have a2 : clip M (u x) - clip M (l x) ≤ 2 * M := by
          have := abs_le.1 (abs_clip_le hM.le (u x)); have := abs_le.1 (abs_clip_le hM.le (l x)); linarith
        have a3 := clip_sub_clip_le M (hlu x)
        have a4 : 0 ≤ u x - l x := sub_nonneg.2 (hlu x)
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg a1, Pi.sub_apply, abs_of_nonneg a4,
          ENNReal.ofReal_rpow_of_nonneg a1 hp0.le, ← ENNReal.ofReal_mul hD0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (clip M (u x) - clip M (l x)) ^ p = (clip M (u x) - clip M (l x)) ^ (p - 1) * (clip M (u x) - clip M (l x)) := by
              rw [← Real.rpow_add_one' a1 (by linarith)]; congr 1; ring
          _ ≤ D * (u x - l x) := by
              refine mul_le_mul (Real.rpow_le_rpow a1 a2 (by linarith)) a3 a1 hD0.le
      change eLpNorm (fun x => clip M (u x) - clip M (l x)) (ENNReal.ofReal p) P < _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      have h2 : ∫⁻ x, ‖clip M (u x) - clip M (l x)‖ₑ ^ p ∂P < ENNReal.ofReal ε ^ p := by
        calc ∫⁻ x, ‖clip M (u x) - clip M (l x)‖ₑ ^ p ∂P ≤ ENNReal.ofReal D * ∫⁻ x, ‖(u - l) x‖ₑ ∂P := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_mono h1
          _ < ENNReal.ofReal D * ENNReal.ofReal (ε ^ p / D) := by
              refine ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hD0).ne' ENNReal.ofReal_ne_top ?_
              exact lintegral_eNorm_le_eLpNorm_one.trans_lt hs
          _ = ENNReal.ofReal ε ^ p := by
              rw [← ENNReal.ofReal_mul hD0.le, mul_div_cancel₀ _ hD0.ne', ENNReal.ofReal_rpow_of_pos hε]
      calc _ < (ENNReal.ofReal ε ^ p) ^ (1 / p) := ENNReal.rpow_lt_rpow h2 (by positivity)
        _ = ENNReal.ofReal ε := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    · rw [← clip_eq (hFM f hf x)]; exact monotone_clip M (h₁ x)
    · rw [← clip_eq (hFM f hf x)]; exact monotone_clip M (h₂ x)
  have hJ : eLpNormBracketingIntegral P (ENNReal.ofReal p) 1 F ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bracketingIntegral_le_powerMajorant (s := s) (p := p * w)
      (a := A * D ^ w) _ _ (by positivity) (by positivity) one_pos fun ε hε => ?_)
    refine (hNp ε hε.1).trans ((hN _ (div_pos (Real.rpow_pos_of_pos hε.1 _) hD0)).trans (le_of_eq ?_))
    rw [Real.div_rpow (Real.rpow_nonneg hε.1.le _) hD0.le, ← Real.rpow_mul hε.1.le, div_div_eq_mul_div]
  refine exists_weakConv_empProcLInfOf_of_eLpNorm_brackets hX hst hp2 (by rwa [hpr]) hne hFm (fun f hf => ?_)
    one_pos hJ
  exact MemLp.of_bound (hFm f hf).aestronglyMeasurable M (.of_forall fun x => hFM f hf x)

end DependentEmpiricalProcess
