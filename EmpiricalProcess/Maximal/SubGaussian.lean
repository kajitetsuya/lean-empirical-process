/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Chaining
import EmpiricalProcess.Maximal.Exponential

/-!
# Sub-Gaussian processes

van der Vaart and Wellner (2023), §2.2.3, pp. 151–152.

A process is *sub-Gaussian* for a semimetric `d` if `P(|X_s − X_t| > x) ≤ 2 exp(−x²/(2 d²(s,t)))`
for all `s, t` and `x > 0` (p. 151). In Lean `x² / 0 = 0`, so the bound is written with
`subGaussianTail`, which is `0` when `d(s, t) = 0` (the book's `exp(−x²/0) = 0`, forcing
`X_s = X_t` almost surely) and `2` when `d(s, t) = ∞`.

## Main results

* `IsSubGaussianProcess.orliczNorm_sub_le`: `‖X_s − X_t‖_{ψ₂} ≤ √6 d(s, t)` (p. 151).
* `exists_orliczNormENN_iSup_le_of_isSubGaussianProcess`: **Corollary 2.2.9**, the `ψ₂`-norm bound
  reached in its proof (p. 152), `‖sup_{d(s,t) ≤ δ} |X_s − X_t|‖_{ψ₂} ≤ K ∫₀^δ ψ₂⁻¹(D(ε, d)) dε`
  with `ψ₂⁻¹(m) = √(log(1 + m))` (`youngInv_psiExp`).
* `exists_lintegral_iSup_le_of_isSubGaussianProcess`: its expectation consequence, the first
  display of Corollary 2.2.9 with `log(1 + D)` in place of `log D`.

The removal of the `1 +` (the book uses `D(ε, d) ≥ 2` below the diameter) and the second
display, `E sup_t |X_t| ≤ E|X_{t₀}| + K ∫₀^∞ √(log D(ε, d)) dε`, are in
`EmpiricalProcess.Maximal.SubGaussianBernsteinExtra`. Expectations and
Orlicz norms use lower integrals; the suprema over `d(s, t) ≤ δ` are dominated by the
almost-surely measurable suprema over `d(s, t) < 2δ` used in the proofs.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Type*} [PseudoEMetricSpace T]

/-- The sub-Gaussian tail `2 exp(−x²/(2 d²))`, equal to `0` when `d = 0` and to `2` when
`d = ∞`. -/
noncomputable def subGaussianTail (d : ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  if d = 0 then 0 else ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * d.toReal ^ 2)))

/-- A process is sub-Gaussian for the semimetric of `T` (p. 151). -/
def IsSubGaussianProcess (X : T → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ s t, ∀ x : ℝ, 0 < x → μ {ω | x < |X s ω - X t ω|} ≤ subGaussianTail (edist s t) x

/-- Sub-Gaussian processes satisfy the increment bound `‖X_s − X_t‖_{ψ₂} ≤ √6 d(s, t)`
(p. 151, from Lemma 2.2.1). -/
theorem IsSubGaussianProcess.orliczNorm_sub_le [IsProbabilityMeasure μ] {X : T → Ω → ℝ}
    (hX : ∀ t, AEMeasurable (X t) μ) (h : IsSubGaussianProcess X μ) (s t : T) :
    orliczNorm (psiExp 2) (fun ω => X s ω - X t ω) μ ≤ (NNReal.sqrt 6 : ℝ≥0∞) * edist s t := by
  have hm : AEMeasurable (fun ω => X s ω - X t ω) μ := (hX s).sub (hX t)
  by_cases h0 : edist s t = 0
  · -- the increment vanishes almost surely
    rw [h0, mul_zero]
    refine ENNReal_le_of_forall_coe_gt fun r hr => ?_
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (ENNReal.coe_pos.1 hr)
    have hb := orliczNorm_psiExp_le_of_tail (μ := μ) (p := 2) (K := 0) (C := 1 / (r : ℝ) ^ 2)
      one_le_two le_rfl (by positivity) hm fun x hx => (h s t x hx).trans (by
        simp [subGaussianTail, h0])
    refine hb.trans (le_of_eq ?_)
    rw [add_zero, one_div_one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr0.le,
      ENNReal.ofReal_coe_nnreal]
  by_cases htop : edist s t = ⊤
  · rw [htop, ENNReal.mul_top (by simp)]
    exact le_top
  set d : ℝ := (edist s t).toReal with hd
  have hd0 : 0 < d := ENNReal.toReal_pos h0 htop
  have hb := orliczNorm_psiExp_le_of_tail (μ := μ) (p := 2) (K := 2) (C := 1 / (2 * d ^ 2))
    one_le_two zero_le_two (by positivity) hm fun x hx => by
      refine (h s t x hx).trans (le_of_eq ?_)
      simp only [subGaussianTail, h0, ↓reduceIte]
      rw [Real.rpow_two, ← hd]
      congr 2
      field_simp
  refine hb.trans (le_of_eq ?_)
  have h6 : (1 + 2) / (1 / (2 * d ^ 2)) = 6 * d ^ 2 := by field_simp; ring
  rw [h6, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hd0.le,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), hd, ENNReal.ofReal_toReal htop]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp

/-- `ψ₂⁻¹(m²) ≤ 2 ψ₂⁻¹(m)`, from `log(1 + m²) ≤ 2 log(1 + m)`. -/
theorem youngInv_psiExp_two_sq_le (m : ℝ≥0∞) :
    youngInv (psiExp 2) (m ^ 2) ≤ 2 * youngInv (psiExp 2) m := by
  by_cases hm : m = ⊤
  · rw [hm, youngInv_top, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hm2 : m ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hm
  rw [youngInv_psiExp one_le_two hm2, youngInv_psiExp one_le_two hm, ENNReal.toReal_pow,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := m.toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hlog0 : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have hL : Real.log (1 + a ^ 2) ≤ 4 * Real.log (1 + a) := by
    have h1 : Real.log (1 + a ^ 2) ≤ Real.log ((1 + a) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  calc Real.log (1 + a ^ 2) ^ (1 / (2 : ℝ)) ≤ (4 * Real.log (1 + a)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (Real.log_nonneg (by nlinarith)) hL (by norm_num)
    _ = 2 * Real.log (1 + a) ^ (1 / (2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hlog0]
        congr 1
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- The covering integral dominates `η ψ⁻¹(D(η, A))`. -/
theorem le_coveringIntegral (ψ : ℝ → ℝ) (A : Set T) (η : ℝ≥0) :
    (η : ℝ≥0∞) * youngInv ψ (packingNumber η A) ≤ coveringIntegral ψ A η := by
  calc (η : ℝ≥0∞) * youngInv ψ (packingNumber η A)
      = ∫⁻ ε in Ioc (0 : ℝ) η, youngInv ψ (packingNumber η A) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]
    _ ≤ coveringIntegral ψ A η := by
        refine setLIntegral_mono (antitone_youngInv_packingNumber ψ A).measurable fun ε hε => ?_
        refine youngInv_mono ψ ?_
        have hle : ε.toNNReal ≤ η := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hε.1.le]
          exact hε.2
        exact_mod_cast packingNumber_anti hle

/-- **Corollary 2.2.9**, the `ψ₂`-norm bound reached in its proof (p. 152): there is a universal
constant `K` such that for every separable sub-Gaussian process and every `δ > 0`,
`‖sup_{d(s,t) ≤ δ} |X_s − X_t|‖_{ψ₂} ≤ K ∫₀^δ ψ₂⁻¹(D(ε, d)) dε`, `ψ₂⁻¹(m) = √(log(1 + m))`. -/
theorem exists_orliczNormENN_iSup_le_of_isSubGaussianProcess :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      IsSubGaussianProcess X μ → ∀ D : Set T, D.Countable →
      (∀ δ : ℝ≥0∞, (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ δ : ℝ≥0, 0 < δ →
      orliczNormENN (psiExp 2) (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ) μ ≤
        K * coveringIntegral (psiExp 2) (univ : Set T) δ := by
  have hψ := isYoung_psiExp (le_refl (1 : ℝ) |>.trans one_le_two)
  obtain ⟨K₀, hK₀⟩ := hψ.exists_maximalInequality_le (growthCondition_psiExp one_le_two)
  refine ⟨K₀ * NNReal.sqrt 6 * 3, fun {Ω} _ μ _ {T} _ X hX hsg D hD hsep δ hδ => ?_⟩
  have hinc := fun s t => hsg.orliczNorm_sub_le hX s t
  set I := coveringIntegral (psiExp 2) (univ : Set T) δ with hI
  set y₁ := youngInv (psiExp 2) (packingNumber δ (univ : Set T)) with hy₁
  have hy₂ : youngInv (psiExp 2) ((packingNumber δ (univ : Set T) : ℝ≥0∞) ^ 2) ≤ 2 * y₁ :=
    youngInv_psiExp_two_sq_le _
  have hδy : (δ : ℝ≥0∞) * y₁ ≤ I := le_coveringIntegral _ _ _
  calc orliczNormENN (psiExp 2)
        (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ) μ
      ≤ K₀ * NNReal.sqrt 6 * (I + δ *
          youngInv (psiExp 2) ((packingNumber δ (univ : Set T) : ℝ≥0∞) ^ 2)) :=
        hK₀ μ X hX (NNReal.sqrt 6) hinc D hD hsep δ δ hδ
    _ ≤ K₀ * NNReal.sqrt 6 * (I + δ * (2 * y₁)) := by gcongr
    _ = K₀ * NNReal.sqrt 6 * (I + 2 * (δ * y₁)) := by ring
    _ ≤ K₀ * NNReal.sqrt 6 * (I + 2 * I) := by gcongr
    _ = ((K₀ * NNReal.sqrt 6 * 3 : ℝ≥0) : ℝ≥0∞) * I := by push_cast; ring

/-- **Corollary 2.2.9** (p. 152), expectation form, obtained from the `ψ₂`-norm bound reached
in its proof through `IsYoung.exists_lintegral_le`: there is a universal constant `K` such that for
every separable sub-Gaussian process and every `δ > 0`,
`E sup_{d(s,t) ≤ δ} |X_s − X_t| ≤ K ∫₀^δ ψ₂⁻¹(D(ε, d)) dε`, where `ψ₂⁻¹(m) = √(log(1 + m))`. The
book then replaces `log(1 + D)` by `log D`, using `D(ε, d) ≥ 2` for `ε` below the diameter; that
last step, and the corollary's second display (the bound on `E sup_t |X_t|`), are in
`SubGaussianBernsteinExtra` (`exists_lintegral_iSup_le_sqrtLog`,
`exists_subGaussian_modulus_and_sup_le`). The left side is a lower integral. Separability is assumed
in the form used by Theorem 2.2.4, for every `δ`. -/
theorem exists_lintegral_iSup_le_of_isSubGaussianProcess :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      IsSubGaussianProcess X μ → ∀ D : Set T, D.Countable →
      (∀ δ : ℝ≥0∞, (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ δ : ℝ≥0, 0 < δ →
      ∫⁻ ω, ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ ∂μ ≤
        K * coveringIntegral (psiExp 2) (univ : Set T) δ := by
  have hψ := isYoung_psiExp (le_refl (1 : ℝ) |>.trans one_le_two)
  obtain ⟨K₀, hK₀⟩ := hψ.exists_maximalInequality (growthCondition_psiExp one_le_two)
  obtain ⟨κ, hκ⟩ := hψ.exists_lintegral_le
  refine ⟨κ * (K₀ * NNReal.sqrt 6 * 5), fun {Ω} _ μ _ {T} _ X hX hsg D hD hsep δ hδ => ?_⟩
  set δ₂ : ℝ≥0∞ := ((2 * δ : ℝ≥0) : ℝ≥0∞) with hδ₂
  set Y : Ω → ℝ≥0∞ := fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ₂), ‖X s ω - X t ω‖ₑ with hY
  set Yc : Ω → ℝ≥0∞ := fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ₂), ‖X s ω - X t ω‖ₑ
  have hYc : AEMeasurable Yc μ :=
    aemeasurable_biSup_countable hD fun s _ => aemeasurable_biSup_countable hD fun t _ =>
      aemeasurable_iSup_prop ((hX s).sub (hX t)).eNorm
  have hYYc : Y =ᵐ[μ] Yc := by
    filter_upwards [hsep δ₂] with ω hω
    refine le_antisymm hω ?_
    exact iSup₂_le fun s _ => iSup₂_le fun t _ => le_iSup_of_le s (le_iSup_of_le t le_rfl)
  have hYm : AEMeasurable Y μ := hYc.congr hYYc.symm
  -- pairs within `δ` are within `2 δ`
  have hpt : ∀ ω, (⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ) ≤ Y ω := by
    intro ω
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    have : edist s t < δ₂ := lt_of_le_of_lt hst (by
      rw [hδ₂]; exact_mod_cast (show δ < 2 * δ by
        have : (0 : ℝ≥0) < δ := hδ
        calc δ = 1 * δ := (one_mul δ).symm
          _ < 2 * δ := by gcongr; norm_num))
    exact le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le this le_rfl))
  have hinc := fun s t => hsg.orliczNorm_sub_le hX s t
  have hmax := hK₀ μ X hX (NNReal.sqrt 6) hinc D hD δ₂ (hsep δ₂) δ
  set I := coveringIntegral (psiExp 2) (univ : Set T) δ with hI
  set y₁ := youngInv (psiExp 2) (packingNumber δ (univ : Set T)) with hy₁
  have hy₂ : youngInv (psiExp 2) ((packingNumber δ (univ : Set T) : ℝ≥0∞) ^ 2) ≤ 2 * y₁ :=
    youngInv_psiExp_two_sq_le _
  have hδy : (δ : ℝ≥0∞) * y₁ ≤ I := le_coveringIntegral _ _ _
  calc ∫⁻ ω, ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ δ), ‖X s ω - X t ω‖ₑ ∂μ ≤ ∫⁻ ω, Y ω ∂μ :=
        lintegral_mono hpt
    _ ≤ κ * orliczNormENN (psiExp 2) Y μ := hκ μ Y hYm
    _ ≤ κ * (K₀ * NNReal.sqrt 6 * (I + δ₂ *
          youngInv (psiExp 2) ((packingNumber δ (univ : Set T) : ℝ≥0∞) ^ 2))) := by
        gcongr
    _ ≤ κ * (K₀ * NNReal.sqrt 6 * (I + δ₂ * (2 * y₁))) := by gcongr
    _ = κ * (K₀ * NNReal.sqrt 6 * (I + 4 * (δ * y₁))) := by rw [hδ₂]; push_cast; ring
    _ ≤ κ * (K₀ * NNReal.sqrt 6 * (I + 4 * I)) := by gcongr
    _ = ((κ * (K₀ * NNReal.sqrt 6 * 5) : ℝ≥0) : ℝ≥0∞) * I := by push_cast; ring

end EmpiricalProcess
