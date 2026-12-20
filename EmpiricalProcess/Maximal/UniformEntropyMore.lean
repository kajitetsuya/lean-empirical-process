/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDonsker

/-!
# Theorem 2.14.2: the uniform-entropy maximal inequality with variances

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.1,
Theorem 2.14.2 (p. 331, proof pp. 331–332).

## Main results

* `lintegral_empiricalSup_le_of_uniformEntropy_variance`: **Theorem 2.14.2** for a countable
  class with envelope `0 ≤ F ≤ 1` and `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` on the class, with explicit
  constants: `E ‖𝔾ₙ‖_𝓕 ≤ 4 Φ(δ) (1 + 8 Φ(δ) / (δ² √n ‖F‖_{P,2})) ‖F‖_{P,2}`, where
  `Φ(t) = t + K J(2t, 𝓕 | F)`, `K = rademacherConst` and `J` is the library's
  `uniformEntropyIntegral`.
* `lintegral_empiricalSup_le_mul_add_div`: the library's replacement of (2.14.3): for every
  `τ > 0`, `E ‖𝔾ₙ‖_𝓕 ≤ 2 Φ(τ) (‖F‖_{P,2} + (E σₙ²)^{1/2} / τ)`, `σₙ = sup_f ‖f‖ₙ`.
* `lintegral_sq_supNorm_empirical_le`: display (2.14.4),
  `E σₙ² ≤ sup_f ‖f‖²_{P,2} + n^{-1/2} E ‖𝔾ₙ‖_{𝓕²}`.
* `lintegral_empiricalSup_sqImage_le_mul_add_div`: the bound on `E ‖𝔾ₙ‖_{𝓕²}` of the proof,
  `E ‖𝔾ₙ‖_{𝓕²} ≤ 4 Φ(τ) (‖F‖_{P,2} + (E σₙ²)^{1/2} / τ)`.
* `uniformEntropy_variance_nonvacuous`: the hypotheses of the theorem hold, with
  `J(2δ, 𝓕 | F) < ∞`, for a constant function with envelope `1`.

## Proof and deviations from the book (the library's own)

* **No Jensen inequality.** The book's (2.14.3) applies Jensen's inequality to the concave
  perspective function `(x, y) ↦ J(√(x/y)) √y`, which needs `δ ↦ J(δ, 𝓕 | F, L₂)` concave.
  The uniform entropy integral is a supremum over `Q` of concave functions and need not be
  concave itself; the book's justification ("the integral of a nonincreasing function") applies
  to each `Q` only. The gap is in the justification only: `J` is nondecreasing with `J(t)/t`
  nonincreasing, so its least concave majorant is at most `2 J` and the book's conclusion holds
  up to a constant. The library avoids this: it uses only that `Φ` is nondecreasing with
  `Φ(C t) ≤ C Φ(t)` for `C ≥ 1` (true for the supremum), through the pointwise inequality
  `c Φ(σ/c) ≤ Φ(τ) (c + σ/τ)` (`sampleBound_le_mul_add_div`), integrated with
  `E ‖F‖ₙ ≤ ‖F‖_{P,2}` and `E σₙ ≤ (E σₙ²)^{1/2}`, and evaluated at
  `τ = z = (E σₙ²)^{1/2} / ‖F‖_{P,2}`.
* **No contraction principle, no desymmetrization.** The book bounds `E ‖𝔾ₙ‖_{𝓕²}` by
  `8 E ‖𝔾ₙ‖_𝓕` through the contraction principle (Proposition A.1.11) and Lemma 2.3.6. The
  library instead applies its Theorem 2.14.1 (left inequality, `p = 1`) to the class
  `𝓕² = {f² : f ∈ 𝓕}` with envelope `F`, and bounds its entropy by that of `𝓕`, as
  `f ↦ f²` is `2`-Lipschitz in `L₂(ℙₙ)` on functions bounded by `1`
  (`lpPackingNumber_sqImage_le`; the case `φ(f) = f²` of the preservation argument used in the
  book's proof of Theorem 2.14.8). This gives the same fixed-point inequality (2.14.5).
* **Fixed point.** (2.14.5) becomes `z² ≤ δ² + 8 Φ(z) / (√n ‖F‖_{P,2})` and is solved as in
  Lemma 2.14.6 (p. 332) with `r = 1`, via the library's general form `le_of_sq_le_add_mul`
  (constant `1`), which needs only monotonicity and `Φ(C t) ≤ C Φ(t)`, not concavity
  (Lemma 2.14.6 also assumes `J` concave).
* **Entropy integral.** The library's `uniformEntropyIntegral` (packing numbers, `ψ₂⁻¹`,
  empirical measures `Q`; see `EmpiricalProcess.Maximal.UniformEntropy`) enters at `2δ`, and the
  base-point term `δ` is kept separately in `Φ(δ) = δ + K J(2δ)`; the book's `J(δ)` absorbs it
  because its integrand `√(1 + log N)` is at least `1`.
* **Classes.** The class is countable (the book: `P`-measurable, with `F²` `P`-measurable), so
  `E*` is an ordinary expectation on `(𝒳ⁿ, Pⁿ)`. The book's strict `P f² < δ² P F²` and
  `δ < 1` are relaxed to `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` and `δ > 0`; `‖F‖_{P,2} > 0` is assumed (the
  bound divides by it).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The class of squares -/

/-- For a class of measurable functions bounded by `1`, the packing numbers of
`𝓕² = {f² : f ∈ 𝓕}` in `L₂(Q)` at `ε` are at most those of `𝓕` at `ε/2`, since
`|f² − g²| = |f − g| |f + g| ≤ 2 |f − g|` (the case `φ(f) = f²`, `L = 2`, of the preservation
argument in the proof of Theorem 2.14.8, van der Vaart and Wellner 2023, p. 334). -/
theorem lpPackingNumber_sqImage_le {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ 𝓕, Measurable f) (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1) (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q ε ((fun f z => f z ^ 2) '' 𝓕) ≤ lpPackingNumber 2 Q (ε / 2) 𝓕 := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  set v : (𝒳 → ℝ) → (𝒳 → ℝ) := fun f z => f z ^ 2 with hv
  set φ := Function.invFunOn v 𝓕
  have hφ : ∀ c ∈ S, φ c ∈ 𝓕 ∧ v (φ c) = c := fun c hc => by
    have : ∃ a ∈ 𝓕, v a = c := hS hc
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hinj : InjOn φ S := fun c hc d hd hcd => by rw [← (hφ c hc).2, ← (hφ d hd).2, hcd]
  rw [← hinj.encard_image]
  refine le_iSup_of_le (φ '' S) (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro _ ⟨c, hc, rfl⟩
    exact (hφ c hc).1
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    have hcd : c ≠ d := fun h => hne (h ▸ rfl)
    have h1 := hsep hc hd hcd
    rw [← (hφ c hc).2, ← (hφ d hd).2] at h1
    have hcm := hm _ (hφ c hc).1
    have hdm := hm _ (hφ d hd).1
    have h2 : eLpNorm (v (φ c) - v (φ d)) 2 Q ≤ eLpNorm ((2 : ℝ) • (φ c - φ d)) 2 Q := by
      refine eLpNorm_mono ((hcm.pow_const 2).sub (hdm.pow_const 2)).aestronglyMeasurable
        fun z => ?_
      simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have ha := hb _ (hφ c hc).1 z
      have hb' := hb _ (hφ d hd).1 z
      rw [show φ c z ^ 2 - φ d z ^ 2 = (φ c z - φ d z) * (φ c z + φ d z) by ring, abs_mul,
        abs_mul, abs_two]
      have : |φ c z + φ d z| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    rw [eLpNorm_const_smul] at h2
    have h3 : ε < 2 * eLpNorm (φ c - φ d) 2 Q := by
      refine h1.trans_le (h2.trans (le_of_eq ?_))
      rw [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact ENNReal.div_lt_of_lt_mul' h3

/-- The sample entropy integral of `𝓕²` (envelope `F`) is at most twice that of `𝓕` at half the
radius, for a class of measurable functions bounded by `1`. -/
theorem sampleEntropyIntegral_sqImage_le {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f)
    (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1) (F : 𝒳 → ℝ) {n : ℕ} (y : Fin n → 𝒳) (t : ℝ) :
    sampleEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) F y t ≤
      2 * sampleEntropyIntegral 𝓕 F y (t / 2) := by
  unfold sampleEntropyIntegral
  set c := (eLpNorm F 2 (empiricalMeasure y)).toReal
  set g : ℝ → ℝ≥0∞ := fun u => youngInv (psiExp 2)
    (lpPackingNumber 2 (empiricalMeasure y) ((u * c).toNNReal : ℝ≥0∞) 𝓕) with hg
  calc ∫⁻ u in Ioc (0 : ℝ) t, youngInv (psiExp 2) (lpPackingNumber 2 (empiricalMeasure y)
        ((u * c).toNNReal : ℝ≥0∞) ((fun f z => f z ^ 2) '' 𝓕))
      ≤ ∫⁻ u in Ioc (0 : ℝ) t, g (u / 2) := by
        refine lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2
          ((lpPackingNumber_sqImage_le hm hb _).trans (le_of_eq ?_)))
        congr 1
        change ENNReal.ofReal (u * c) / 2 = ENNReal.ofReal (u / 2 * c)
        rw [show u / 2 * c = u * c / 2 by ring, ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_ofNat]
    _ = ∫⁻ u in Ioc (0 : ℝ) (2 * (t / 2)), g (u / 2) := by rw [mul_div_cancel₀ t two_ne_zero]
    _ = ENNReal.ofReal 2 * ∫⁻ v in Ioc (0 : ℝ) (t / 2), g (2 * v / 2) :=
        setLIntegral_Ioc_mul_left two_pos _ _
    _ = 2 * ∫⁻ v in Ioc (0 : ℝ) (t / 2), g v := by
        simp only [ENNReal.ofReal_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

/-! ### The pointwise inequality replacing Jensen's inequality -/

/-- The library's replacement of the Jensen step in the proof of Theorem 2.14.2 (p. 331), at a
fixed sample `y`: with `σ = sup_f ‖f‖ₙ`, `c = ‖F‖ₙ`, `θ = σ/c`, and every `τ > 0`,
`σ + K c J_y(2θ) ≤ Φ(τ) (c + σ/τ)`, where `Φ(τ) = τ + K J(2τ, 𝓕 | F)`, `K = rademacherConst`.
It uses only that `J` is nondecreasing with `J(a t) ≤ a J(t)` for `a ≥ 1`, not concavity: for
`θ ≤ τ` the left side is at most `c Φ(τ)`, and for `θ > τ` at most `(σ/τ) Φ(τ)`. -/
theorem sampleBound_le_mul_add_div {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hFm : Measurable F)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ}
    (y : Fin n → 𝒳) {τ : ℝ} (hτ : 0 < τ) :
    (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
        rademacherConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
          (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
            eLpNorm F 2 (empiricalMeasure y)).toReal)) ≤
      (ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
        (eLpNorm F 2 (empiricalMeasure y) +
          (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ) := by
  set σ := ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)
  set c := eLpNorm F 2 (empiricalMeasure y)
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set Jy := sampleEntropyIntegral 𝓕 F y
  set J := uniformEntropyIntegral 𝓕 F
  have hσc : σ ≤ c := iSup₂_le fun f hf =>
    eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact h𝓕F f hf z
  have hct : c ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  by_cases hc0 : c = 0
  · have hσ0 : σ = 0 := le_antisymm (hc0 ▸ hσc) bot_le
    rw [hσ0, hc0]
    simp
  have hσt : σ ≠ ⊤ := ne_top_of_le_ne_top hct hσc
  set θ := (σ / c).toReal with hθdef
  have hσeq : σ = c * ENNReal.ofReal θ := by
    rw [hθdef, ENNReal.ofReal_toReal (ENNReal.div_ne_top hσt hc0),
      ENNReal.mul_div_cancel hc0 hct]
  have hJy : ∀ t, Jy t ≤ J t := fun t => sampleEntropyIntegral_le_uniform 𝓕 F y hc0 t
  have hτ' : ENNReal.ofReal τ ≠ 0 := (ENNReal.ofReal_pos.2 hτ).ne'
  rcases le_or_gt θ τ with hθτ | hθτ
  · calc σ + K * (c * Jy (2 * θ)) ≤ c * ENNReal.ofReal τ + K * (c * J (2 * τ)) := by
          gcongr
          · rw [hσeq]
            gcongr
          · exact (hJy _).trans (uniformEntropyIntegral_mono 𝓕 F (by linarith))
      _ = (ENNReal.ofReal τ + K * J (2 * τ)) * c := by ring
      _ ≤ _ := by gcongr; exact le_self_add
  · set a := θ / τ with hadef
    have ha : 1 ≤ a := by rw [hadef, le_div_iff₀ hτ]; linarith
    have hca : c * ENNReal.ofReal a = σ / ENNReal.ofReal τ := by
      rw [hσeq, hadef, ENNReal.ofReal_div_of_pos hτ, mul_div_assoc]
    have hστ : σ = σ / ENNReal.ofReal τ * ENNReal.ofReal τ :=
      (ENNReal.div_mul_cancel hτ' ENNReal.ofReal_ne_top).symm
    have h2 : 2 * θ = a * (2 * τ) := by rw [hadef]; field_simp
    calc σ + K * (c * Jy (2 * θ))
        ≤ σ / ENNReal.ofReal τ * ENNReal.ofReal τ +
            K * (c * (ENNReal.ofReal a * J (2 * τ))) := by
          gcongr
          · exact hστ.le
          · rw [h2]
            exact (sampleEntropyIntegral_mul_le 𝓕 F y ha _).trans (by gcongr; exact hJy _)
      _ = (ENNReal.ofReal τ + K * J (2 * τ)) * (σ / ENNReal.ofReal τ) := by
          rw [← hca]; ring
      _ ≤ _ := by gcongr; exact le_add_self

/-- The pointwise bound for the class of squares `𝓕²` with envelope `F` (proof of
Theorem 2.14.2, p. 332): for a class bounded by `1`, the sample bound of the library's
Theorem 2.14.1 for `𝓕²` is at most twice the right side of `sampleBound_le_mul_add_div`. -/
theorem sampleBound_sqImage_le_mul_add_div {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hFm : Measurable F)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1) {n : ℕ} (y : Fin n → 𝒳) {τ : ℝ} (hτ : 0 < τ) :
    (⨆ g ∈ (fun f z => f z ^ 2) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)) +
        rademacherConst * (eLpNorm F 2 (empiricalMeasure y) *
          sampleEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) F y
          (2 * ((⨆ g ∈ (fun f z => f z ^ 2) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)) /
            eLpNorm F 2 (empiricalMeasure y)).toReal)) ≤
      2 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
        (eLpNorm F 2 (empiricalMeasure y) +
          (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ)) := by
  set σ := ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)
  set σ₂ := ⨆ g ∈ (fun f z => f z ^ 2) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)
  set c := eLpNorm F 2 (empiricalMeasure y)
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  have hσ₂ : σ₂ ≤ σ := by
    simp only [σ₂, iSup_image]
    refine iSup₂_mono fun f hf => eLpNorm_mono ((h𝓕m f hf).pow_const 2).aestronglyMeasurable
      fun z => ?_
    simp only [Real.norm_eq_abs, abs_pow]
    have h1 := hb f hf z
    nlinarith [abs_nonneg (f z)]
  have hσc : σ ≤ c := iSup₂_le fun f hf =>
    eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact h𝓕F f hf z
  have hct : c ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hmain := sampleBound_le_mul_add_div hFm h𝓕m h𝓕F y hτ
  by_cases hc0 : c = 0
  · have hσ0 : σ₂ = 0 := le_antisymm (hc0 ▸ hσ₂.trans hσc) bot_le
    rw [hσ0, hc0]
    simp
  have hσt : σ ≠ ⊤ := ne_top_of_le_ne_top hct hσc
  have hθ : (σ₂ / c).toReal ≤ (σ / c).toReal :=
    ENNReal.toReal_mono (ENNReal.div_ne_top hσt hc0) (ENNReal.div_le_div_right hσ₂ c)
  have hθ0 : 0 ≤ (σ₂ / c).toReal := ENNReal.toReal_nonneg
  have hJ2 : sampleEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) F y (2 * (σ₂ / c).toReal) ≤
      2 * sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal) := by
    refine (sampleEntropyIntegral_sqImage_le h𝓕m hb F y _).trans ?_
    gcongr
    exact sampleEntropyIntegral_mono 𝓕 F y (by linarith)
  calc σ₂ + K * (c * sampleEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) F y
        (2 * (σ₂ / c).toReal))
      ≤ 2 * (σ + K * (c * sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal))) := by
        calc _ ≤ σ + K * (c * (2 * sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal))) := by
              gcongr
          _ ≤ 2 * σ + 2 * (K * (c * sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal))) := by
              rw [show K * (c * (2 * sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal))) =
                2 * (K * (c * sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal))) by ring]
              gcongr
              exact le_mul_of_one_le_left bot_le one_le_two
          _ = _ := by ring
    _ ≤ _ := by gcongr

/-! ### Integrated bounds -/

/-- Integration of the right side of `sampleBound_le_mul_add_div`: with
`s = (E σₙ²)^{1/2}`, `E Φ (‖F‖ₙ + σₙ/τ) ≤ Φ (‖F‖_{P,2} + s/τ)`, by `E ‖F‖ₙ ≤ ‖F‖_{P,2}` (Jensen)
and `E σₙ ≤ (E σₙ²)^{1/2}` (Lyapunov). -/
theorem lintegral_mul_add_div_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) {n : ℕ} (hn : 0 < n) (Φ : ℝ≥0∞) (τ : ℝ) :
    ∫⁻ y, Φ * (eLpNorm F 2 (empiricalMeasure y) +
        (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ)
        ∂(Measure.pi fun _ : Fin n => P) ≤
      Φ * (eLpNorm F 2 P + (∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin n => P)) ^ (2 : ℝ)⁻¹ / ENNReal.ofReal τ) := by
  set Pn := Measure.pi fun _ : Fin n => P
  have hσm : Measurable fun y : Fin n → 𝒳 => ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y) :=
    Measurable.biSup _ hc fun f hf => measurable_eLpNorm_empiricalMeasure (hm f hf) n
  have hcm := measurable_eLpNorm_empiricalMeasure hFm n
  simp_rw [div_eq_mul_inv]
  rw [lintegral_const_mul _ (show Measurable fun y : Fin n → 𝒳 =>
      eLpNorm F 2 (empiricalMeasure y) +
        (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) * (ENNReal.ofReal τ)⁻¹ from
      hcm.add (hσm.mul_const _)), lintegral_add_left hcm,
    lintegral_mul_const _ hσm]
  have h1 := rpow_lintegral_rpow_le_two (μ := Pn) hσm one_pos one_le_two
  simp only [inv_one, ENNReal.rpow_one] at h1
  gcongr
  exact lintegral_eLpNorm_empiricalMeasure_le P hFm hn

/-- The library's form of display (2.14.3) in the proof of **Theorem 2.14.2** (van der Vaart and
Wellner 2023, p. 331), without Jensen's inequality: for a countable class of measurable
`P`-integrable functions with measurable envelope `F`, `n ≥ 1` and every `τ > 0`,
`E ‖𝔾ₙ‖_𝓕 ≤ 2 Φ(τ) (‖F‖_{P,2} + (E σₙ²)^{1/2} / τ)`, with `Φ(τ) = τ + K J(2τ, 𝓕 | F)`,
`K = rademacherConst`, `σₙ = sup_f ‖f‖ₙ`. At `τ = (E σₙ²)^{1/2} / ‖F‖_{P,2}` this is
`E ‖𝔾ₙ‖_𝓕 ≤ 4 Φ(τ) ‖F‖_{P,2}`, the book's `E ‖𝔾ₙ‖_𝓕 ≲ J(τ) ‖F‖_{P,2}`. -/
theorem lintegral_empiricalSup_le_mul_add_div (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hi : ∀ f ∈ 𝓕, Integrable f P) (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
        (eLpNorm F 2 P + (∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
          ∂(Measure.pi fun _ : Fin n => P)) ^ (2 : ℝ)⁻¹ / ENNReal.ofReal τ)) := by
  refine (lintegral_empiricalSup_le_sampleEntropy P hc hm hi hFm h𝓕F hn).trans ?_
  gcongr 2 * ?_
  exact (lintegral_mono fun y => sampleBound_le_mul_add_div hFm hm h𝓕F y hτ).trans
    (lintegral_mul_add_div_le P hc hm hFm hn _ τ)

/-- The bound on `E ‖𝔾ₙ‖_{𝓕²}` in the proof of **Theorem 2.14.2** (p. 332), in the library's
form: for a countable class of measurable functions with measurable envelope `F` and
`|f| ≤ 1`, `n ≥ 1` and every `τ > 0`,
`E ‖𝔾ₙ‖_{𝓕²} ≤ 4 Φ(τ) (‖F‖_{P,2} + (E σₙ²)^{1/2} / τ)`, `𝓕² = {f² : f ∈ 𝓕}`. The book obtains
`E ‖𝔾ₙ‖_{𝓕²} ≤ 8 E ‖𝔾ₙ‖_𝓕` from the contraction principle and desymmetrization; here the
library's Theorem 2.14.1 is applied to `𝓕²` directly (`sampleBound_sqImage_le_mul_add_div`). -/
theorem lintegral_empiricalSup_sqImage_le_mul_add_div (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
        (eLpNorm F 2 P + (∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
          ∂(Measure.pi fun _ : Fin n => P)) ^ (2 : ℝ)⁻¹ / ENNReal.ofReal τ)) := by
  set 𝓖 := (fun f z => f z ^ 2) '' 𝓕
  have hc2 : 𝓖.Countable := hc.image _
  have hm2 : ∀ g ∈ 𝓖, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hm f hf).pow_const 2
  have hb2 : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ 1 := by
    rintro _ ⟨f, hf, rfl⟩ z
    simp only [abs_pow]
    have := hb f hf z
    nlinarith [abs_nonneg (f z)]
  have hi2 : ∀ g ∈ 𝓖, Integrable g P := fun g hg =>
    (integrable_const (1 : ℝ)).mono' (hm2 g hg).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb2 g hg z)
  have hF2 : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ F z := by
    rintro _ ⟨f, hf, rfl⟩ z
    simp only [abs_pow]
    have h1 := hb f hf z
    have h2 := h𝓕F f hf z
    nlinarith [abs_nonneg (f z)]
  refine (lintegral_empiricalSup_le_sampleEntropy P hc2 hm2 hi2 hFm hF2 hn).trans ?_
  calc 2 * ∫⁻ y, _ ∂(Measure.pi fun _ : Fin n => P)
      ≤ 2 * ∫⁻ y, 2 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
          (eLpNorm F 2 (empiricalMeasure y) +
            (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ))
          ∂(Measure.pi fun _ : Fin n => P) := by
        gcongr with y
        exact sampleBound_sqImage_le_mul_add_div hFm hm h𝓕F hb y hτ
    _ = 4 * ∫⁻ y, (ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
          (eLpNorm F 2 (empiricalMeasure y) +
            (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ)
          ∂(Measure.pi fun _ : Fin n => P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← mul_assoc]
        norm_num
    _ ≤ _ := by
        gcongr
        exact lintegral_mul_add_div_le P hc hm hFm hn _ τ

/-! ### Display (2.14.4) -/

/-- `‖f‖²_{μ,2} = ∫ f² dμ` for a measurable `f` with `f²` integrable. -/
theorem eLpNorm_rpow_two_eq_ofReal_integral {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : Measurable f)
    (hi : Integrable (fun z => f z ^ 2) μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ z, f z ^ 2 ∂μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => sq_nonneg _)]
  refine lintegral_congr fun z => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]

/-- The absolute centered sample mean for one member is bounded by the empirical supremum. -/
theorem eNorm_centeredMean_le_empiricalSup (P : Measure 𝒳) {F : Set (𝒳 → ℝ)} {g : 𝒳 → ℝ}
    (hg : g ∈ F) {n : ℕ} (y : Fin n → 𝒳) :
    ‖(n : ℝ)⁻¹ * ∑ i, (g (y i) - ∫ x, g x ∂P)‖ₑ ≤ empiricalSup P F n y := by
  unfold empiricalSup
  exact le_iSup₂ (f := fun h (_ : h ∈ F) =>
    ‖(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ x, h x ∂P)‖ₑ) g hg

/-- Display **(2.14.4)** in the proof of Theorem 2.14.2 (van der Vaart and Wellner 2023, p. 332),
for a class of measurable functions bounded by `1` with `‖f‖_{P,2} ≤ B` on the class:
`E σₙ² ≤ B² + n^{-1/2} E ‖𝔾ₙ‖_{𝓕²}`, where `σₙ = sup_f ‖f‖ₙ` and `𝓕² = {f² : f ∈ 𝓕}`.
Pointwise, `ℙₙ f² = P f² + (ℙₙ − P) f²`. -/
theorem lintegral_sq_supNorm_empirical_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f) (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1)
    {B : ℝ≥0∞} (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin n => P) ≤
      B ^ (2 : ℝ) + (ENNReal.ofReal (Real.sqrt n))⁻¹ *
        ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y
          ∂(Measure.pi fun _ : Fin n => P) := by
  set Pn := Measure.pi fun _ : Fin n => P
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpt : ∀ y : Fin n → 𝒳, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) ≤
      B ^ (2 : ℝ) + empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y := by
    intro y
    set X := B ^ (2 : ℝ) + empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y
    suffices h : (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ≤ X ^ (2 : ℝ)⁻¹ by
      calc _ ≤ (X ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
        _ = X := ENNReal.rpow_inv_rpow two_ne_zero X
    refine iSup₂_le fun f hf => (ENNReal.le_rpow_inv_iff two_pos).2 ?_
    have hfm := hm f hf
    have hiN : Integrable (fun z => f z ^ 2) (empiricalMeasure y) :=
      integrable_empiricalMeasure y (hfm.pow_const 2)
    have hiP : Integrable (fun z => f z ^ 2) P :=
      (integrable_const (1 : ℝ)).mono' (hfm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_pow]
          have := hb f hf z
          nlinarith [abs_nonneg (f z)])
    rw [eLpNorm_rpow_two_eq_ofReal_integral hfm hiN,
      integral_empiricalMeasure y (hfm.pow_const 2)]
    set m := ∫ z, f z ^ 2 ∂P
    have hmB : ENNReal.ofReal m ≤ B ^ (2 : ℝ) := by
      rw [← eLpNorm_rpow_two_eq_ofReal_integral hfm hiP]
      exact ENNReal.rpow_le_rpow (hvar f hf) (by norm_num)
    have hsup : ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m)‖ₑ ≤
        empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y :=
      eNorm_centeredMean_le_empiricalSup P (F := (fun f z => f z ^ 2) '' 𝓕)
        (g := fun z => f z ^ 2) ⟨f, hf, rfl⟩ y
    have heq : (n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 = (n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m) + m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn', one_mul, sub_add_cancel]
    rw [heq]
    calc ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m) + m)
        ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m)) + ENNReal.ofReal m :=
          ENNReal.ofReal_add_le
      _ ≤ ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m)‖ₑ + B ^ (2 : ℝ) := by
          gcongr
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ X := by rw [add_comm]; exact add_le_add le_rfl hsup
  have hs0 : ENNReal.ofReal (Real.sqrt n) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))).ne'
  calc ∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) ∂Pn
      ≤ ∫⁻ y, (B ^ (2 : ℝ) + empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y) ∂Pn :=
        lintegral_mono hpt
    _ = B ^ (2 : ℝ) + ∫⁻ y, empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y ∂Pn := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]

/-! ### Theorem 2.14.2 -/

/-- The empirical `L₂` norm of a function bounded by `1` is at most `1`. -/
theorem eLpNorm_empiricalMeasure_le_one {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF1 : ∀ z, |F z| ≤ 1) {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) :
    eLpNorm F 2 (empiricalMeasure y) ≤ 1 := by
  have := isProbabilityMeasure_empiricalMeasure y hn
  refine (eLpNorm_le_of_ae_bound hFm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hF1 z)).trans ?_
  simp

/-- **Theorem 2.14.2** (van der Vaart and Wellner 2023, p. 331), for a countable class, with
explicit constants (the library's): let `P` be a probability measure, `𝓕` a countable class of
measurable functions with measurable envelope `F` (`|f| ≤ F`), `|F| ≤ 1`, `‖F‖_{P,2} > 0`, and
`‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` for every `f ∈ 𝓕`, `δ > 0`. Then for `n ≥ 1`
`E ‖𝔾ₙ‖_𝓕 ≤ 4 Φ(δ) (1 + 8 Φ(δ) / (δ² √n ‖F‖_{P,2})) ‖F‖_{P,2}`,
`Φ(δ) = δ + K J(2δ, 𝓕 | F)`,
with `K = rademacherConst` and `J` the library's uniform entropy integral
(`uniformEntropyIntegral`). The book's bound is
`E* ‖𝔾ₙ‖_𝓕 ≲ J(δ) (1 + J(δ) / (δ² √n ‖F‖_{P,2})) ‖F‖_{P,2}`; the book's `J(δ)` dominates `δ` (its
integrand is at least `1`), and `J_lib(2δ) ≤ 2 J_book(δ)` (see
`EmpiricalProcess.Maximal.UniformEntropy`, comparison not formalized), so `Φ(δ) ≲ J_book(δ)`.

Hypotheses compared with the book: the class is countable instead of `P`-measurable (with `𝓕²`
`P`-measurable); `P f² < δ² P F²` and `δ ∈ (0, 1)` are relaxed to `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` and
`δ > 0`. `‖𝔾ₙ‖_𝓕 = √n ‖ℙₙ − P‖_𝓕` on `(𝒳ⁿ, Pⁿ)`.

Proof (see the module docstring for the deviations from the book's proof): with
`z = (E σₙ²)^{1/2} / ‖F‖_{P,2}`, `E ‖𝔾ₙ‖_𝓕 ≤ 4 Φ(z) ‖F‖_{P,2}`
(`lintegral_empiricalSup_le_mul_add_div`), and (2.14.4) with
`lintegral_empiricalSup_sqImage_le_mul_add_div` gives `z² ≤ δ² + 8 Φ(z) / (√n ‖F‖_{P,2})`;
solving as in Lemma 2.14.6 (p. 332) with `r = 1`, via the library's general form
`le_of_sq_le_add_mul`, which needs only monotonicity and `Φ(C t) ≤ C Φ(t)`, not concavity,
bounds `Φ(z)`. -/
theorem lintegral_empiricalSup_le_of_uniformEntropy_variance (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable)
    (hm : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF1 : ∀ z, |F z| ≤ 1) (hF0 : eLpNorm F 2 P ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * (ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)) *
        (1 + 8 * (ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)) /
          (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * eLpNorm F 2 P)) * eLpNorm F 2 P := by
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set J := uniformEntropyIntegral 𝓕 F with hJdef
  set Φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t + K * J (2 * t) with hΦdef
  set Pn := Measure.pi fun _ : Fin n => P
  set A := eLpNorm F 2 P with hAdef
  change ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂Pn ≤
    4 * Φ δ * (1 + 8 * Φ δ / (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * A)) * A
  have hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1 := fun f hf z =>
    (h𝓕F f hf z).trans ((le_abs_self _).trans (hF1 z))
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    (integrable_const (1 : ℝ)).mono' (hm f hf).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb f hf z)
  have hAt : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((eLpNorm_le_of_ae_bound
      hFm.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hF1 z)).trans ?_)
    simp
  -- the trivial case `Φ(δ) = ∞`
  by_cases hΦδ : Φ δ = ⊤
  · rw [hΦδ, ENNReal.mul_top (by norm_num),
      ENNReal.top_mul (lt_of_lt_of_le zero_lt_one le_self_add).ne', ENNReal.top_mul hF0]
    exact le_top
  -- properties of `Φ`
  have hΦm : Monotone Φ := fun s t hst => by
    simp only [hΦdef]
    gcongr
    exact uniformEntropyIntegral_mono 𝓕 F (by linarith)
  have hΦs : ∀ C, 1 ≤ C → ∀ t, 0 ≤ t → Φ (C * t) ≤ ENNReal.ofReal C * Φ t := by
    intro C hC t ht
    simp only [hΦdef]
    rw [ENNReal.ofReal_mul (by linarith), show 2 * (C * t) = C * (2 * t) by ring, mul_add]
    refine add_le_add le_rfl ?_
    calc K * J (C * (2 * t)) ≤ K * (ENNReal.ofReal C * J (2 * t)) := by
          gcongr; exact uniformEntropyIntegral_mul_le 𝓕 F hC _
      _ = _ := by ring
  have hΦt : ∀ t, 0 ≤ t → Φ t ≠ ⊤ := by
    intro t ht
    rcases le_or_gt t δ with h | h
    · exact ne_top_of_le_ne_top hΦδ (hΦm h)
    · have := hΦs (t / δ) (by rw [le_div_iff₀ hδ]; linarith) δ hδ.le
      rw [div_mul_cancel₀ t hδ.ne'] at this
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΦδ) this
  -- the second moment of `σₙ`
  set I := ∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) ∂Pn with hIdef
  set s := I ^ (2 : ℝ)⁻¹ with hsdef
  have hI1 : I ≤ 1 := by
    calc I ≤ ∫⁻ _, 1 ∂Pn := lintegral_mono fun y => by
          refine ENNReal.rpow_le_one ?_ (by norm_num)
          exact iSup₂_le fun f hf => (eLpNorm_mono_real (hm f hf).aestronglyMeasurable
            fun z => by rw [Real.norm_eq_abs]; exact h𝓕F f hf z).trans
              (eLpNorm_empiricalMeasure_le_one hFm hF1 hn y)
      _ = 1 := by simp
  have hs1 : s ≤ 1 := ENNReal.rpow_le_one hI1 (by norm_num)
  have hst : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs1
  have hIs : I = s ^ (2 : ℝ) := (ENNReal.rpow_inv_rpow two_ne_zero I).symm
  have hEτ : ∀ τ, 0 < τ → ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂Pn ≤
      2 * (Φ τ * (A + s / ENNReal.ofReal τ)) := fun τ hτ =>
    lintegral_empiricalSup_le_mul_add_div P hc hm hint hFm h𝓕F hn hτ
  -- the degenerate case `E σₙ² = 0`
  by_cases hs0 : s = 0
  · have h := hEτ δ hδ
    rw [hs0, ENNReal.zero_div, add_zero] at h
    refine h.trans ?_
    calc 2 * (Φ δ * A) ≤ 4 * Φ δ * 1 * A := by
          rw [mul_one, ← mul_assoc]
          gcongr
          norm_num
      _ ≤ _ := by gcongr; exact le_self_add
  -- the main case
  set a := A.toReal with hadef
  set S := s.toReal with hSdef
  have ha : 0 < a := ENNReal.toReal_pos hF0 hAt
  have hS : 0 < S := ENNReal.toReal_pos hs0 hst
  have hAa : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAt).symm
  have hsS : s = ENNReal.ofReal S := (ENNReal.ofReal_toReal hst).symm
  set z := S / a with hzdef
  have hz : 0 < z := div_pos hS ha
  have hsz : s / ENNReal.ofReal z = A := by
    rw [hsS, hAa, ← ENNReal.ofReal_div_of_pos hz, hzdef]
    congr 1
    field_simp
  have hE := hEτ z hz
  rw [hsz] at hE
  have hE2 := lintegral_empiricalSup_sqImage_le_mul_add_div P hc hm hFm h𝓕F hb hn hz
  rw [← hIdef, ← hsdef, hsz] at hE2
  have hvar' := lintegral_sq_supNorm_empirical_le P hm hb hvar hn
  rw [← hIdef] at hvar'
  -- real-valued `Φ`
  set φ : ℝ → ℝ := fun t => (Φ t).toReal with hφdef
  have hΦφ : ∀ t, 0 ≤ t → Φ t = ENNReal.ofReal (φ t) := fun t ht =>
    (ENNReal.ofReal_toReal (hΦt t ht)).symm
  have hφm : MonotoneOn φ (Ioi 0) := fun x _ y hy hxy =>
    ENNReal.toReal_mono (hΦt y (le_of_lt hy)) (hΦm hxy)
  have hφs : ∀ C, 1 ≤ C → ∀ t, 0 < t → φ (C * t) ≤ C * φ t := by
    intro C hC t ht
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΦt t ht.le))
      (hΦs C hC t ht.le)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have hφ0 : ∀ t, 0 < t → 0 ≤ φ t := fun _ _ => ENNReal.toReal_nonneg
  have hφz0 := hφ0 z hz
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  -- the fixed-point inequality (2.14.5)
  have hfix : S ^ 2 ≤ δ ^ 2 * a ^ 2 + 8 * φ z * a / Real.sqrt n := by
    have h1 : s ^ (2 : ℝ) ≤ (ENNReal.ofReal δ * A) ^ (2 : ℝ) +
        (ENNReal.ofReal (Real.sqrt n))⁻¹ * (4 * (Φ z * (A + A))) := by
      rw [← hIs]
      exact hvar'.trans (by gcongr)
    rw [hsS, hAa, hΦφ z hz.le, ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_add ha.le ha.le,
      ← ENNReal.ofReal_mul hφz0, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_inv_of_pos hsn,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hS.le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.rpow_two, Real.rpow_two] at h1
    calc S ^ 2 ≤ _ := h1
      _ = δ ^ 2 * a ^ 2 + 8 * φ z * a / Real.sqrt n := by field_simp; ring
  set B := Real.sqrt (8 / (Real.sqrt n * a)) with hBdef
  have hB2 : B ^ 2 = 8 / (Real.sqrt n * a) := Real.sq_sqrt (by positivity)
  have hz2 : z ^ 2 ≤ δ ^ 2 + B ^ 2 * φ z := by
    rw [hB2, hzdef, div_pow, div_le_iff₀ (by positivity)]
    calc S ^ 2 ≤ δ ^ 2 * a ^ 2 + 8 * φ z * a / Real.sqrt n := hfix
      _ = (δ ^ 2 + 8 / (Real.sqrt n * a) * φ z) * a ^ 2 := by field_simp
  have hfp := (le_of_sq_le_add_mul hφm hφs hφ0 hφm hφs hφ0 hz hδ hz2).2
  rw [div_pow, hB2] at hfp
  have hφδ0 := hφ0 δ hδ
  -- conclusion
  have hL : 2 * (Φ z * (A + A)) = ENNReal.ofReal (4 * φ z * a) := by
    rw [hΦφ z hz.le, hAa, ← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_mul hφz0,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hR : ENNReal.ofReal (4 * φ δ * (1 + 8 * φ δ / (δ ^ 2 * Real.sqrt n * a)) * a) =
      4 * Φ δ * (1 + 8 * Φ δ / (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * A)) * A := by
    rw [hΦφ δ hδ.le, hAa, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hL] at hE
  refine hE.trans (hR ▸ ENNReal.ofReal_le_ofReal ?_)
  calc 4 * φ z * a ≤ 4 * (φ δ * (1 + φ δ * (8 / (Real.sqrt n * a) / δ ^ 2))) * a := by
        gcongr
    _ = 4 * φ δ * (1 + 8 * φ δ / (δ ^ 2 * Real.sqrt n * a)) * a := by
        field_simp

/-! ### Non-vacuity -/

omit [MeasurableSpace 𝒳] in
/-- A single function picks out at most one subgraph, so its subgraph class shatters only the
empty set. -/
theorem card_le_zero_of_shatters_subgraph_singleton (g : 𝒳 → ℝ) (s : Finset (𝒳 × ℝ))
    (hs : Shatters (subgraph '' {g}) s) : s.card ≤ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := Finset.card_pos.1 h
  obtain ⟨c, hc, h1⟩ := hs ∅ (Finset.empty_subset _)
  obtain ⟨c', hc', h2⟩ := hs s subset_rfl
  rw [Set.image_singleton, mem_singleton_iff] at hc hc'
  subst hc hc'
  have ha' : a ∈ (s : Set (𝒳 × ℝ)) ∩ subgraph g := by rw [h2]; exact ha
  rw [h1] at ha'
  simp at ha'

/-- **Non-vacuity** of `lintegral_empiricalSup_le_of_uniformEntropy_variance` with a finite
right side: for every probability `P` and `0 < δ ≤ 1`, the class `𝓕 = {δ}` (a constant) with
envelope `F = 1` satisfies all the hypotheses, and `J(2δ, 𝓕 | F) < ∞`. -/
theorem uniformEntropy_variance_nonvacuous (P : Measure 𝒳) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ), 𝓕.Nonempty ∧ 𝓕.Countable ∧ (∀ f ∈ 𝓕, Measurable f) ∧
      Measurable F ∧ (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) ∧ (∀ z, |F z| ≤ 1) ∧ eLpNorm F 2 P ≠ 0 ∧
      (∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) ∧
      uniformEntropyIntegral 𝓕 F (2 * δ) < ⊤ := by
  have hP : P ≠ 0 := IsProbabilityMeasure.ne_zero P
  have hm : ∀ f ∈ ({fun _ => δ} : Set (𝒳 → ℝ)), Measurable f := by
    rintro _ rfl
    exact measurable_const
  have henv : ∀ f ∈ ({fun _ => δ} : Set (𝒳 → ℝ)), ∀ z, |f z| ≤ (fun _ : 𝒳 => (1 : ℝ)) z := by
    rintro _ rfl z
    simp [abs_of_pos hδ0, hδ1]
  refine ⟨{fun _ => δ}, fun _ => 1, singleton_nonempty _, countable_singleton _, hm,
    measurable_const, henv, fun z => by simp, ?_, ?_, ?_⟩
  · rw [eLpNorm_const _ two_ne_zero hP]
    simp
  · rintro _ rfl
    rw [eLpNorm_const _ two_ne_zero hP, eLpNorm_const _ two_ne_zero hP]
    simp [Real.eNorm_eq_ofReal hδ0.le]
  · exact uniformEntropyIntegral_lt_top_of_vcSubgraph 0 measurable_const (fun _ => zero_le_one)
      hm henv (fun s hs => card_le_zero_of_shatters_subgraph_singleton _ s hs) _

end EmpiricalProcess
