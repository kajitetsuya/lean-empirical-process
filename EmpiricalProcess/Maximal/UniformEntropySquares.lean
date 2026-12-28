/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.UniformEntropyVariance

/-!
# Theorems 2.14.8–2.14.9: maximal inequalities with variances for unbounded classes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.1,
Theorems 2.14.8 and 2.14.9 (p. 333, proofs pp. 334–336), and the uniform-entropy bound for the
class of squares used in their proofs.

## Main results

* `discreteUniformEntropyIntegral`: the uniform entropy integral `J(δ, 𝓕 | F, L₂)` with the
  supremum over measures with finitely many atoms (in the library's packing / `ψ₂⁻¹` form), a
  subfamily of the book's discrete probability measures `Q` (p. 330, up to normalization). So
  `uniformEntropyIntegral ≤ discreteUniformEntropyIntegral ≤` the book's `J`
  (`uniformEntropyIntegral_le_discrete`). For a measurable envelope all three coincide in the
  library's packing / `ψ₂⁻¹` form (`discreteUniformEntropyIntegral_eq_uniformEntropyIntegral` in
  `EmpiricalProcess.Donsker.UniformEntropyDiscrete`, `countablyDiscreteUniformEntropyIntegral_eq`
  in `EmpiricalProcess.Donsker.UniformEntropyCountablyDiscrete`), so the results here are the
  book's up to the packing / covering constants.
* `lpPackingNumber_sqImage_le_sqDensity`, `measureEntropyIntegral_sqImage_le`,
  `sampleEntropyIntegral_sqImage_le_discrete`: **the uniform-entropy bound for the class of
  squares** `𝓕² = {f² : f ∈ 𝓕}` (the step the book attributes to Theorem 2.10.21 with
  `φ(f) = f²`, p. 334), in packing form: `D(ε, 𝓕², L₂(Q)) ≤ D(ε/2, 𝓕, L₂(F² · Q))` for any
  measure `Q`, and, standardized, `J_Q(t, 𝓕² | F²) ≤ 2 J_{F²·Q}(t/2, 𝓕 | F)`.
* `lintegral_empiricalSup_sqImage_le_discrete`: display (2.14.10) in integrated form,
  `E ‖𝔾ₙ‖_{𝓕²} ≤ 4 Ψ(τ) (‖F²‖_{P,2} + E σ₂ / τ)` for every `τ > 0`.
* `lintegral_empiricalSup_le_of_uniformEntropy_moment`: **Theorem 2.14.8**, with explicit
  constants, for `p > 1` and `P |F|^{(4p−2)/(p−1)} < ∞`.
* `lintegral_empiricalSup_le_of_uniformEntropy_truncation`: **Theorem 2.14.9** in a truncation
  form valid for every level `M > 0` under `P F⁴ < ∞`;
  `lintegral_empiricalSup_le_of_uniformEntropy_exp`: **Theorem 2.14.9** under
  `P e^{|F|^β} < ∞`, with `J(δ (log(1/δ))^{1/β})` and an explicit constant.
* `uniformEntropy_squares_nonvacuous`, `rescaledEnvelope_hypotheses`: non-vacuity.

Here `Ψ(t) = t + K J(2t, 𝓕 | F)` (`discreteEntropyMajorant`), `K = rademacherConst`, with
`J = discreteUniformEntropyIntegral`; `σₙ = sup_f ‖f‖ₙ` and `σ₂ = sup_f ‖f²‖ₙ` (the book's
`σ_{n,2}` and `σ²_{n,4}`), `‖·‖ₙ` the `L₂(ℙₙ)` seminorm; `‖𝔾ₙ‖_𝓕 = √n ‖ℙₙ − P‖_𝓕` on
`(𝒳ⁿ, Pⁿ)`. The square of a class always means `{f² : f ∈ 𝓕}` with envelope `F²`.

## Proof and deviations from the book (the library's own)

* **No Jensen inequality, no concavity.** The book's proofs apply Jensen's inequality to
  functions built from `J(·, 𝓕 | F, L₂)` that it calls concave (e.g. `(x, y, z) ↦
  J(√(x^{1/p} y^{1/q} / z)) √z`, p. 334). The uniform entropy integral is a supremum over `Q`
  of concave functions of `δ` and need not be concave, so this justification has a gap (the
  same gap as in Theorem 2.14.2). The library uses instead the pointwise inequality
  `c Ψ(x/c) ≤ Ψ(τ) (c + x/τ)` for every `τ > 0` (`mul_apply_div_le_mul_add_div`), which needs
  only that `Ψ` is nondecreasing with `Ψ(a t) ≤ a Ψ(t)` for `a ≥ 1`, and chooses `τ` after
  taking expectations. The fixed-point step (Lemma 2.14.6) is the library's general form
  `le_of_sq_le_add_mul_rpow`, which does not use concavity either
  (`le_mul_rpow_of_sq_le_add_mul`).
* **Discrete measures in the entropy integral.** The entropy of `𝓕²` in `L₂(ℙₙ)` is controlled
  by that of `𝓕` in `L₂(F² · ℙₙ)`, and `F² · ℙₙ` is finitely discrete but not an empirical
  measure. The results are therefore stated with `discreteUniformEntropyIntegral` (supremum over
  measures with finitely many atoms), which lies between the library's `uniformEntropyIntegral`
  and the book's `J` (supremum over all discrete probability measures, p. 330). For a
  measurable envelope all three coincide (the book's `J` in the library's form:
  `countablyDiscreteUniformEntropyIntegral_eq` in
  `EmpiricalProcess.Donsker.UniformEntropyCountablyDiscrete`); in particular it coincides
  with `uniformEntropyIntegral` for a measurable envelope (an approximation of the weights by
  rationals; `discreteUniformEntropyIntegral_eq_uniformEntropyIntegral` in
  `EmpiricalProcess.Donsker.UniformEntropyDiscrete`).
* **Theorem 2.14.8.** As in the book: Theorem 2.14.1 for `𝓕` and for `𝓕²`, (2.14.12), and
  Hölder's inequality `ℙₙ f⁴ ≤ (ℙₙ f²)^{1/p} (ℙₙ |F|^{(4p−2)/(p−1)})^{1/q}`
  (`eLpNorm_sq_le_rpow_mul_rpow`), integrated by Hölder's inequality for the expectation
  (`lintegral_supNorm_sq_le_rpow_mul_rpow`) in place of Jensen's.
* **Theorem 2.14.9.** The book's proof (Young's inequality for `Ψ(f) = ∫₀^f log^r(1 + s) ds`, a
  concave `k(t) ≍ t log^r(1/t)`, Lemma 2.14.14) is replaced by the truncation
  `f² ≤ M |f| + F² 1{|F| > M}` (`eLpNorm_sq_le_mul_add_envelopeSqTail`), which is linear in
  `σₙ`; the exponential moment enters only through the tail `‖F² 1{|F| > M}‖_{P,2} ≤
  δ (κ_β P e^{|F|^β})^{1/2}` at `M = (4 log(1/δ))^{1/β}` (`eLpNorm_envelopeSqTail_rpow_two_le`).
  This gives the exponent `1/β` for any `β > 0` (the book: `1/p` under `P e^{F^{p+ρ}} < ∞`).
* **Classes.** The classes are countable (the book: `P`-measurable, with `𝓕²` and `𝓕⁴`
  `P`-measurable), so outer expectations are expectations on `(𝒳ⁿ, Pⁿ)`. The book's strict
  `P f² < δ² P F²` is relaxed to `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}`, and its upper bounds on `δ` are
  dropped (Theorem 2.14.8) or relaxed to `δ ≤ 1/2` (Theorem 2.14.9, exponential form);
  `‖F‖_{P,2} > 0` is assumed (the bounds divide by it; the book's strict `P f² < δ² P F²`
  already forces `P F² > 0` for a nonempty class).
* **Constants.** The book's `≲` is replaced by explicit constants; `J(δ)` appears as `4 Ψ(δ)`,
  whose base-point term `δ` the book absorbs since its integrand `√(1 + log N)` is at least `1`.

## Not formalized

* The left inequality of Theorem 2.14.1 for `p > 1`, `‖‖𝔾ₙ‖_𝓕‖_{P,p} ≲ ‖J(θₙ) ‖F‖ₙ‖_{P,p}`:
  it needs the conditional `ψ₂`-Orlicz (or `L_p`) form of the chaining bound for the Rademacher
  process at a fixed sample, together with `L_p` symmetrization; the library's Rademacher
  chaining bound (`exists_lintegral_rademacher_sup_le`) is in `L₁` only.
* Not in this file: the equality of `discreteUniformEntropyIntegral` and
  `uniformEntropyIntegral` (in `EmpiricalProcess.Donsker.UniformEntropyDiscrete`). The comparison
  of the exponent `1/β` with the book's `1/p` in Theorem 2.14.9 (immediate from monotonicity of
  `J` and `J(C t) ≤ C J(t)`, but not stated); `P`-measurable classes.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Entropy integrals for a general measure -/

/-- The entropy integral of `𝓕` for a measure `Q`, standardized by the envelope `F`:
`∫₀^δ ψ₂⁻¹(D(u ‖F‖_{Q,2}, 𝓕, L₂(Q))) du`, with `ψ₂(x) = e^{x²} − 1` and `D` the packing number.
For `Q = ℙₙ` this is `sampleEntropyIntegral`. -/
noncomputable def measureEntropyIntegral (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (Q : Measure 𝒳)
    (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2)
    (lpPackingNumber 2 Q ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕)

theorem sampleEntropyIntegral_eq_measureEntropyIntegral (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    {n : ℕ} (y : Fin n → 𝒳) (δ : ℝ) :
    sampleEntropyIntegral 𝓕 F y δ = measureEntropyIntegral 𝓕 F (empiricalMeasure y) δ := rfl

/-- The uniform entropy integral over measures with finitely many atoms,
`J(δ, 𝓕 | F, L₂) = sup_Q ∫₀^δ ψ₂⁻¹(D(u ‖F‖_{Q,2}, 𝓕, L₂(Q))) du` (cf. van der Vaart and
Wellner 2023, p. 330), in the library's packing / `ψ₂⁻¹` form: the supremum runs over the
measures `Q = ℙₙ · w` for a sample `y` and weights given by a measurable `w ≥ 0`, with
`‖F‖_{Q,2} > 0`. Up to a positive factor (which does not change the standardized packing
numbers) these form a subfamily of the book's family of all discrete probability measures `Q`
with `‖F‖_{Q,2} > 0`, so this integral is at most the book's `J` (up to the packing / covering
constants; not formalized). The library's `uniformEntropyIntegral` is the supremum over the
further subfamily of empirical measures (`w = 1`), so it is at most this one
(`uniformEntropyIntegral_le_discrete`). -/
noncomputable def discreteUniformEntropyIntegral (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (δ : ℝ) :
    ℝ≥0∞ :=
  ⨆ (n : ℕ) (y : Fin n → 𝒳) (w : 𝒳 → ℝ≥0) (_ : Measurable w)
    (_ : eLpNorm F 2 ((empiricalMeasure y).withDensity fun x => (w x : ℝ≥0∞)) ≠ 0),
    measureEntropyIntegral 𝓕 F ((empiricalMeasure y).withDensity fun x => (w x : ℝ≥0∞)) δ

theorem measureEntropyIntegral_le_discrete (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {n : ℕ}
    (y : Fin n → 𝒳) {w : 𝒳 → ℝ≥0} (hw : Measurable w)
    (h0 : eLpNorm F 2 ((empiricalMeasure y).withDensity fun x => (w x : ℝ≥0∞)) ≠ 0) (δ : ℝ) :
    measureEntropyIntegral 𝓕 F ((empiricalMeasure y).withDensity fun x => (w x : ℝ≥0∞)) δ ≤
      discreteUniformEntropyIntegral 𝓕 F δ :=
  le_iSup_of_le n (le_iSup_of_le y (le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le h0
    le_rfl))))

/-- The library's uniform entropy integral (over empirical measures) is at most the one over
measures with finitely many atoms. -/
theorem uniformEntropyIntegral_le_discrete (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (δ : ℝ) :
    uniformEntropyIntegral 𝓕 F δ ≤ discreteUniformEntropyIntegral 𝓕 F δ := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have h1 : (empiricalMeasure y).withDensity (fun _ => ((1 : ℝ≥0) : ℝ≥0∞)) =
      empiricalMeasure y := by
    simp
  have := measureEntropyIntegral_le_discrete 𝓕 F y (w := fun _ => 1) measurable_const
    (by rw [h1]; exact hy) δ
  rwa [h1] at this

theorem measureEntropyIntegral_mono (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (Q : Measure 𝒳)
    {δ δ' : ℝ} (h : δ ≤ δ') :
    measureEntropyIntegral 𝓕 F Q δ ≤ measureEntropyIntegral 𝓕 F Q δ' :=
  lintegral_mono_set (Ioc_subset_Ioc_right h)

/-- `∫₀^{aδ} h ≤ a ∫₀^δ h` for `a ≥ 1`, since the integrand is nonincreasing. -/
theorem measureEntropyIntegral_mul_le (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (Q : Measure 𝒳)
    {a : ℝ} (ha : 1 ≤ a) (δ : ℝ) :
    measureEntropyIntegral 𝓕 F Q (a * δ) ≤ ENNReal.ofReal a * measureEntropyIntegral 𝓕 F Q δ := by
  unfold measureEntropyIntegral
  rw [setLIntegral_Ioc_mul_left (by linarith : (0 : ℝ) < a)]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_) _
  refine youngInv_mono _ (ENat.toENNReal_le.2 (lpPackingNumber_anti ?_))
  exact_mod_cast Real.toNNReal_le_toNNReal
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.1.le ha) ENNReal.toReal_nonneg)

theorem discreteUniformEntropyIntegral_mono (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {δ δ' : ℝ}
    (h : δ ≤ δ') :
    discreteUniformEntropyIntegral 𝓕 F δ ≤ discreteUniformEntropyIntegral 𝓕 F δ' :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    measureEntropyIntegral_mono 𝓕 F _ h

/-- `J(a δ) ≤ a J(δ)` for `a ≥ 1`. -/
theorem discreteUniformEntropyIntegral_mul_le (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {a : ℝ}
    (ha : 1 ≤ a) (δ : ℝ) :
    discreteUniformEntropyIntegral 𝓕 F (a * δ) ≤
      ENNReal.ofReal a * discreteUniformEntropyIntegral 𝓕 F δ :=
  iSup_le fun _ => iSup_le fun y => iSup_le fun _ => iSup_le fun hw => iSup_le fun h0 =>
    (measureEntropyIntegral_mul_le 𝓕 F _ ha δ).trans
      (mul_le_mul_right (measureEntropyIntegral_le_discrete 𝓕 F y hw h0 δ) _)

/-! ### The class of squares (the step attributed to Theorem 2.10.21) -/

/-- The measure `F² · Q` with density `|F|²` with respect to `Q`. -/
noncomputable def sqDensityMeasure (F : 𝒳 → ℝ) (Q : Measure 𝒳) : Measure 𝒳 :=
  Q.withDensity fun x => ((‖F x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)

/-- `‖h‖_{F²·Q, 2} = ‖F h‖_{Q, 2}` for measurable `h`. -/
theorem eLpNorm_sqDensityMeasure {F : 𝒳 → ℝ} (hF : Measurable F) (Q : Measure 𝒳)
    {h : 𝒳 → ℝ} (hh : Measurable h) :
    eLpNorm h 2 (sqDensityMeasure F Q) = eLpNorm (fun x => F x * h x) 2 Q := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (show Measurable fun x => F x * h x from hF.mul hh).aestronglyMeasurable,
    sqDensityMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, ENNReal.toReal_ofNat, eNorm_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [ENNReal.coe_pow, ENNReal.rpow_two]
  rfl

/-- `‖F‖_{F²·Q, 2} = ‖F²‖_{Q, 2}`. -/
theorem eLpNorm_self_sqDensityMeasure {F : 𝒳 → ℝ} (hF : Measurable F) (Q : Measure 𝒳) :
    eLpNorm F 2 (sqDensityMeasure F Q) = eLpNorm (fun x => F x ^ 2) 2 Q := by
  rw [eLpNorm_sqDensityMeasure hF Q hF]
  simp_rw [sq]

/-- **The uniform-entropy bound for the class of squares**, in packing form (the step of the
proof of Theorem 2.14.8 that van der Vaart and Wellner 2023, p. 334, attribute to
Theorem 2.10.21 with `φ(f) = f²`): for a class of measurable functions with envelope `F`
(`|f| ≤ |F|`), any measure `Q` and any `ε`,
`D(ε, 𝓕², L₂(Q)) ≤ D(ε/2, 𝓕, L₂(F² · Q))`, `𝓕² = {f² : f ∈ 𝓕}`.
Since `|f² − g²| ≤ 2 |F| |f − g|`, `‖f² − g²‖_{Q,2} ≤ 2 ‖f − g‖_{F²·Q, 2}`. With
`‖F‖_{F²·Q,2} = ‖F²‖_{Q,2}` (`eLpNorm_self_sqDensityMeasure`) this standardizes to the
book's `J(δ, 𝓕² | F², L₂) ≲ J(δ, 𝓕 | F, L₂)`; the measure `F² · Q` is again finitely discrete
when `Q` is. -/
theorem lpPackingNumber_sqImage_le_sqDensity {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hm : ∀ f ∈ 𝓕, Measurable f) (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ |F z|)
    (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q ε ((fun f z => f z ^ 2) '' 𝓕) ≤
      lpPackingNumber 2 (sqDensityMeasure F Q) (ε / 2) 𝓕 := by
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
    have h2 : eLpNorm (v (φ c) - v (φ d)) 2 Q ≤
        eLpNorm ((2 : ℝ) • fun z => F z * (φ c - φ d) z) 2 Q := by
      refine eLpNorm_mono ((hcm.pow_const 2).sub (hdm.pow_const 2)).aestronglyMeasurable
        fun z => ?_
      simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have ha := hb _ (hφ c hc).1 z
      have hb' := hb _ (hφ d hd).1 z
      rw [show φ c z ^ 2 - φ d z ^ 2 = (φ c z - φ d z) * (φ c z + φ d z) by ring, abs_mul,
        abs_mul, abs_mul, abs_two]
      have : |φ c z + φ d z| ≤ 2 * |F z| := (abs_add_le _ _).trans (by linarith)
      calc |φ c z - φ d z| * |φ c z + φ d z| ≤ |φ c z - φ d z| * (2 * |F z|) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = 2 * (|F z| * |φ c z - φ d z|) := by ring
    rw [eLpNorm_const_smul, ← eLpNorm_sqDensityMeasure hFm Q (hcm.sub hdm)] at h2
    have h3 : ε < 2 * eLpNorm (φ c - φ d) 2 (sqDensityMeasure F Q) := by
      refine h1.trans_le (h2.trans (le_of_eq ?_))
      rw [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact ENNReal.div_lt_of_lt_mul' h3

/-- The entropy integral of `𝓕²` (envelope `F²`) for `Q` is at most twice that of `𝓕`
(envelope `F`) for `F² · Q` at half the radius. -/
theorem measureEntropyIntegral_sqImage_le {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hm : ∀ f ∈ 𝓕, Measurable f) (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ |F z|)
    (t : ℝ) :
    measureEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) (fun z => F z ^ 2) Q t ≤
      2 * measureEntropyIntegral 𝓕 F (sqDensityMeasure F Q) (t / 2) := by
  unfold measureEntropyIntegral
  rw [eLpNorm_self_sqDensityMeasure hFm Q]
  set c := (eLpNorm (fun z => F z ^ 2) 2 Q).toReal
  set g : ℝ → ℝ≥0∞ := fun u => youngInv (psiExp 2)
    (lpPackingNumber 2 (sqDensityMeasure F Q) ((u * c).toNNReal : ℝ≥0∞) 𝓕) with hg
  calc ∫⁻ u in Ioc (0 : ℝ) t, youngInv (psiExp 2) (lpPackingNumber 2 Q
        ((u * c).toNNReal : ℝ≥0∞) ((fun f z => f z ^ 2) '' 𝓕))
      ≤ ∫⁻ u in Ioc (0 : ℝ) t, g (u / 2) := by
        refine lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2
          ((lpPackingNumber_sqImage_le_sqDensity hFm hm hb _).trans (le_of_eq ?_)))
        congr 1
        change ENNReal.ofReal (u * c) / 2 = ENNReal.ofReal (u / 2 * c)
        rw [show u / 2 * c = u * c / 2 by ring, ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_ofNat]
    _ = ∫⁻ u in Ioc (0 : ℝ) (2 * (t / 2)), g (u / 2) := by rw [mul_div_cancel₀ t two_ne_zero]
    _ = ENNReal.ofReal 2 * ∫⁻ v in Ioc (0 : ℝ) (t / 2), g (2 * v / 2) :=
        setLIntegral_Ioc_mul_left two_pos _ _
    _ = 2 * ∫⁻ v in Ioc (0 : ℝ) (t / 2), g v := by
        simp only [ENNReal.ofReal_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

/-- At a sample `y` with `‖F²‖ₙ > 0`, the sample entropy integral of `𝓕²` (envelope `F²`) is
at most twice the uniform entropy integral of `𝓕` (envelope `F`) over measures
with finitely many atoms, at half the radius: `J_y(t, 𝓕² | F²) ≤ 2 J(t/2, 𝓕 | F)`. The
measure `F² · ℙₙ` has finitely many atoms but is in general not an empirical measure. -/
theorem sampleEntropyIntegral_sqImage_le_discrete {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hm : ∀ f ∈ 𝓕, Measurable f) (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ |F z|)
    {n : ℕ} (y : Fin n → 𝒳) (hy : eLpNorm (fun z => F z ^ 2) 2 (empiricalMeasure y) ≠ 0)
    (t : ℝ) :
    sampleEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) (fun z => F z ^ 2) y t ≤
      2 * discreteUniformEntropyIntegral 𝓕 F (t / 2) := by
  rw [sampleEntropyIntegral_eq_measureEntropyIntegral]
  refine (measureEntropyIntegral_sqImage_le hFm hm hb t).trans ?_
  gcongr
  refine measureEntropyIntegral_le_discrete 𝓕 F y (hFm.nnNorm.pow_const 2) ?_ _
  change eLpNorm F 2 (sqDensityMeasure F (empiricalMeasure y)) ≠ 0
  rwa [eLpNorm_self_sqDensityMeasure hFm]

/-! ### The entropy majorant and the pointwise inequality replacing Jensen's inequality -/

/-- The function `Ψ(t) = t + K J(2t, 𝓕 | F)` of the maximal inequalities below, with
`K = rademacherConst` and `J` the uniform entropy integral over measures with finitely many
atoms (`discreteUniformEntropyIntegral`). It is nondecreasing with `Ψ(a t) ≤ a Ψ(t)` for `a ≥ 1`
(`discreteEntropyMajorant_mono`, `discreteEntropyMajorant_mul_le`). -/
noncomputable def discreteEntropyMajorant (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal t + rademacherConst * discreteUniformEntropyIntegral 𝓕 F (2 * t)

theorem discreteEntropyMajorant_mono (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) :
    Monotone (discreteEntropyMajorant 𝓕 F) := fun s t hst => by
  unfold discreteEntropyMajorant
  gcongr
  exact discreteUniformEntropyIntegral_mono 𝓕 F (by linarith)

theorem discreteEntropyMajorant_mul_le (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {a : ℝ} (ha : 1 ≤ a)
    (t : ℝ) :
    discreteEntropyMajorant 𝓕 F (a * t) ≤ ENNReal.ofReal a * discreteEntropyMajorant 𝓕 F t := by
  unfold discreteEntropyMajorant
  rw [ENNReal.ofReal_mul (by linarith), show 2 * (a * t) = a * (2 * t) by ring, mul_add]
  refine add_le_add le_rfl ?_
  calc (rademacherConst : ℝ≥0∞) * discreteUniformEntropyIntegral 𝓕 F (a * (2 * t))
      ≤ rademacherConst * (ENNReal.ofReal a * discreteUniformEntropyIntegral 𝓕 F (2 * t)) := by
        gcongr; exact discreteUniformEntropyIntegral_mul_le 𝓕 F ha _
    _ = _ := by ring

/-- The library's `Φ(t) = t + K J_lib(2t)` is at most `Ψ(t)`. -/
theorem ofReal_add_uniformEntropyIntegral_le (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (t : ℝ) :
    ENNReal.ofReal t + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * t) ≤
      discreteEntropyMajorant 𝓕 F t := by
  unfold discreteEntropyMajorant
  gcongr
  exact uniformEntropyIntegral_le_discrete 𝓕 F _

/-- If `Ψ(t₀) < ∞` for some `t₀ > 0`, then `Ψ(t) < ∞` for every `t`. -/
theorem discreteEntropyMajorant_ne_top {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : discreteEntropyMajorant 𝓕 F t₀ ≠ ⊤) (t : ℝ) :
    discreteEntropyMajorant 𝓕 F t ≠ ⊤ := by
  rcases le_or_gt t t₀ with h' | h'
  · exact ne_top_of_le_ne_top h (discreteEntropyMajorant_mono 𝓕 F h')
  · have := discreteEntropyMajorant_mul_le 𝓕 F (a := t / t₀)
      (by rw [le_div_iff₀ ht₀]; linarith) t₀
    rw [div_mul_cancel₀ t ht₀.ne'] at this
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) this

/-- The pointwise inequality that replaces Jensen's inequality for a concave function: if
`Ψ : ℝ → [0, ∞]` is nondecreasing with `Ψ(a t) ≤ a Ψ(t)` for `a ≥ 1` and `t ≥ 0`, then for
`x ≤ c < ∞` and `τ > 0`, `c Ψ(x/c) ≤ Ψ(τ) (c + x/τ)`. -/
theorem mul_apply_div_le_mul_add_div {Ψ : ℝ → ℝ≥0∞} (hΨm : Monotone Ψ)
    (hΨs : ∀ a : ℝ, 1 ≤ a → ∀ t : ℝ, 0 ≤ t → Ψ (a * t) ≤ ENNReal.ofReal a * Ψ t)
    {x c : ℝ≥0∞} (hxc : x ≤ c) (hc : c ≠ ⊤) {τ : ℝ} (hτ : 0 < τ) :
    c * Ψ (x / c).toReal ≤ Ψ τ * (c + x / ENNReal.ofReal τ) := by
  by_cases hc0 : c = 0
  · simp [hc0]
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top hc hxc
  set θ := (x / c).toReal with hθdef
  have hxeq : x = c * ENNReal.ofReal θ := by
    rw [hθdef, ENNReal.ofReal_toReal (ENNReal.div_ne_top hxt hc0),
      ENNReal.mul_div_cancel hc0 hc]
  rcases le_or_gt θ τ with hθτ | hθτ
  · calc c * Ψ θ ≤ c * Ψ τ := by gcongr; exact hΨm hθτ
      _ = Ψ τ * c := mul_comm _ _
      _ ≤ _ := by gcongr; exact le_self_add
  · set a := θ / τ with hadef
    have ha : 1 ≤ a := by rw [hadef, le_div_iff₀ hτ]; linarith
    have hca : c * ENNReal.ofReal a = x / ENNReal.ofReal τ := by
      rw [hxeq, hadef, ENNReal.ofReal_div_of_pos hτ, mul_div_assoc]
    calc c * Ψ θ = c * Ψ (a * τ) := by rw [hadef, div_mul_cancel₀ θ hτ.ne']
      _ ≤ c * (ENNReal.ofReal a * Ψ τ) := by gcongr; exact hΨs a ha τ hτ.le
      _ = Ψ τ * (x / ENNReal.ofReal τ) := by rw [← hca]; ring
      _ ≤ _ := by gcongr; exact le_add_self

/-! ### The maximal inequality for the class of squares -/

/-- The pointwise bound for the class of squares `𝓕²` with envelope `F²` at a sample `y`: the
sample bound of the library's Theorem 2.14.1 (`lintegral_empiricalSup_le_sampleEntropy`) for
`𝓕²` is at most `2 Ψ(τ) (‖F²‖ₙ + σ₂/τ)`, where `σ₂ = sup_f ‖f²‖ₙ` and
`Ψ = discreteEntropyMajorant 𝓕 F`. -/
theorem sampleBound_sqImage_le_discrete {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hm : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ}
    (y : Fin n → 𝒳) {τ : ℝ} (hτ : 0 < τ) :
    (⨆ g ∈ (fun f z => f z ^ 2) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)) +
        rademacherConst * (eLpNorm (fun z => F z ^ 2) 2 (empiricalMeasure y) *
          sampleEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) (fun z => F z ^ 2) y
          (2 * ((⨆ g ∈ (fun f z => f z ^ 2) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)) /
            eLpNorm (fun z => F z ^ 2) 2 (empiricalMeasure y)).toReal)) ≤
      2 * (discreteEntropyMajorant 𝓕 F τ *
        (eLpNorm (fun z => F z ^ 2) 2 (empiricalMeasure y) +
          (⨆ g ∈ (fun f z => f z ^ 2) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)) /
            ENNReal.ofReal τ)) := by
  set σ := ⨆ g ∈ (fun f z => f z ^ 2) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)
  set c := eLpNorm (fun z => F z ^ 2) 2 (empiricalMeasure y)
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set Ψ := discreteEntropyMajorant 𝓕 F
  have hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ |F z| := fun f hf z => (h𝓕F f hf z).trans (le_abs_self _)
  have hσc : σ ≤ c := by
    simp only [σ, iSup_image]
    refine iSup₂_le fun f hf => eLpNorm_mono_real ((hm f hf).pow_const 2).aestronglyMeasurable
      fun z => ?_
    rw [Real.norm_eq_abs, abs_pow]
    have h1 := h𝓕F f hf z
    nlinarith [abs_nonneg (f z)]
  have hct : c ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y (hFm.pow_const 2)
  by_cases hc0 : c = 0
  · have hσ0 : σ = 0 := le_antisymm (hc0 ▸ hσc) bot_le
    rw [hσ0, hc0]
    simp
  have hσt : σ ≠ ⊤ := ne_top_of_le_ne_top hct hσc
  set θ := (σ / c).toReal with hθdef
  have hσeq : σ = c * ENNReal.ofReal θ := by
    rw [hθdef, ENNReal.ofReal_toReal (ENNReal.div_ne_top hσt hc0),
      ENNReal.mul_div_cancel hc0 hct]
  have hJ : sampleEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) (fun z => F z ^ 2) y (2 * θ) ≤
      2 * discreteUniformEntropyIntegral 𝓕 F (2 * θ) := by
    refine (sampleEntropyIntegral_sqImage_le_discrete hFm hm hb y hc0 _).trans ?_
    gcongr
    exact discreteUniformEntropyIntegral_mono 𝓕 F (by
      have : 0 ≤ θ := ENNReal.toReal_nonneg
      linarith)
  have htrick := mul_apply_div_le_mul_add_div (discreteEntropyMajorant_mono 𝓕 F)
    (fun a ha t _ => discreteEntropyMajorant_mul_le 𝓕 F ha t) hσc hct hτ
  calc σ + K * (c * sampleEntropyIntegral ((fun f z => f z ^ 2) '' 𝓕) (fun z => F z ^ 2) y
        (2 * θ))
      ≤ 2 * σ + 2 * (K * (c * discreteUniformEntropyIntegral 𝓕 F (2 * θ))) := by
        calc _ ≤ σ + K * (c * (2 * discreteUniformEntropyIntegral 𝓕 F (2 * θ))) := by
              gcongr
          _ ≤ _ := by
              rw [show K * (c * (2 * discreteUniformEntropyIntegral 𝓕 F (2 * θ))) =
                2 * (K * (c * discreteUniformEntropyIntegral 𝓕 F (2 * θ))) by ring]
              gcongr
              exact le_mul_of_one_le_left bot_le one_le_two
    _ = 2 * (c * Ψ θ) := by
        rw [hσeq]
        simp only [Ψ, discreteEntropyMajorant]
        ring
    _ ≤ _ := by gcongr

/-- **The maximal inequality for the class of squares** (proof of Theorem 2.14.8, display
(2.14.10), van der Vaart and Wellner 2023, p. 334), in the library's form without Jensen's
inequality: for a countable class `𝓕` of measurable functions with measurable envelope `F`
(`|f| ≤ F`) with `P F² < ∞`, `n ≥ 1` and every `τ > 0`,
`E ‖𝔾ₙ‖_{𝓕²} ≤ 4 Ψ(τ) (‖F²‖_{P,2} + E σ₂ / τ)`,
where `𝓕² = {f² : f ∈ 𝓕}`, `σ₂ = sup_f ‖f²‖ₙ` (the book's `σ²_{n,4}`) and
`Ψ = discreteEntropyMajorant 𝓕 F`. The book's form
`E ‖𝔾ₙ‖_{𝓕²} ≲ E J(σ²_{n,4} / (ℙₙ F⁴)^{1/2}, 𝓕 | F) (ℙₙ F⁴)^{1/2}` follows at fixed `y` from
`sampleBound_sqImage_le_discrete`; the integrated form here replaces the later Jensen step. -/
theorem lintegral_empiricalSup_sqImage_le_discrete (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (hF2 : MemLp F 2 P) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * (discreteEntropyMajorant 𝓕 F τ * (eLpNorm (fun z => F z ^ 2) 2 P +
        (∫⁻ y, ⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y)
          ∂(Measure.pi fun _ : Fin n => P)) / ENNReal.ofReal τ)) := by
  set 𝓖 := (fun f z => f z ^ 2) '' 𝓕
  set Pn := Measure.pi fun _ : Fin n => P
  set Ψ := discreteEntropyMajorant 𝓕 F
  have hc2 : 𝓖.Countable := hc.image _
  have hm2 : ∀ g ∈ 𝓖, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hm f hf).pow_const 2
  have hF2' : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ F z ^ 2 := by
    rintro _ ⟨f, hf, rfl⟩ z
    simp only [abs_pow]
    have h2 := h𝓕F f hf z
    nlinarith [abs_nonneg (f z)]
  have hi2 : ∀ g ∈ 𝓖, Integrable g P := fun g hg =>
    hF2.integrable_sq.mono' (hm2 g hg).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hF2' g hg z)
  have hFm2 : Measurable fun z => F z ^ 2 := hFm.pow_const 2
  have hσm : Measurable fun y : Fin n → 𝒳 => ⨆ g ∈ 𝓖, eLpNorm g 2 (empiricalMeasure y) :=
    Measurable.biSup _ hc2 fun g hg => measurable_eLpNorm_empiricalMeasure (hm2 g hg) n
  have hcm := measurable_eLpNorm_empiricalMeasure hFm2 n
  have hσeq : ∀ y : Fin n → 𝒳, (⨆ g ∈ 𝓖, eLpNorm g 2 (empiricalMeasure y)) =
      ⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y) := fun y => by
    simp only [𝓖, iSup_image]
  refine (lintegral_empiricalSup_le_sampleEntropy P hc2 hm2 hi2 hFm2 hF2' hn).trans ?_
  calc 2 * ∫⁻ y, _ ∂Pn
      ≤ 2 * ∫⁻ y, 2 * (Ψ τ * (eLpNorm (fun z => F z ^ 2) 2 (empiricalMeasure y) +
          (⨆ g ∈ 𝓖, eLpNorm g 2 (empiricalMeasure y)) / ENNReal.ofReal τ)) ∂Pn := by
        gcongr with y
        exact sampleBound_sqImage_le_discrete hFm hm h𝓕F y hτ
    _ = 4 * (Ψ τ * (∫⁻ y, eLpNorm (fun z => F z ^ 2) 2 (empiricalMeasure y) ∂Pn +
          (∫⁻ y, ⨆ g ∈ 𝓖, eLpNorm g 2 (empiricalMeasure y) ∂Pn) / ENNReal.ofReal τ)) := by
        simp_rw [div_eq_mul_inv]
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul _
          (show Measurable fun y : Fin n → 𝒳 =>
            eLpNorm (fun z => F z ^ 2) 2 (empiricalMeasure y) +
              (⨆ g ∈ 𝓖, eLpNorm g 2 (empiricalMeasure y)) * (ENNReal.ofReal τ)⁻¹ from
            hcm.add (hσm.mul_const _)), lintegral_add_left hcm, lintegral_mul_const _ hσm,
          ← mul_assoc]
        norm_num
    _ ≤ _ := by
        simp_rw [hσeq]
        gcongr
        exact lintegral_eLpNorm_empiricalMeasure_le P hFm2 hn

/-! ### Display (2.14.4) for an unbounded class -/

/-- Display **(2.14.4)** (van der Vaart and Wellner 2023, p. 332; also (2.14.12), p. 334), for a
class of measurable functions with `P f² < ∞` and `‖f‖_{P,2} ≤ B` on the class:
`E σₙ² ≤ B² + n^{-1/2} E ‖𝔾ₙ‖_{𝓕²}`, `σₙ = sup_f ‖f‖ₙ`, `𝓕² = {f² : f ∈ 𝓕}`. -/
theorem lintegral_sq_supNorm_empirical_le_of_integrable (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f)
    (hiP : ∀ f ∈ 𝓕, Integrable (fun z => f z ^ 2) P)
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
    rw [eLpNorm_rpow_two_eq_ofReal_integral hfm hiN,
      integral_empiricalMeasure y (hfm.pow_const 2)]
    set m := ∫ z, f z ^ 2 ∂P
    have hmB : ENNReal.ofReal m ≤ B ^ (2 : ℝ) := by
      rw [← eLpNorm_rpow_two_eq_ofReal_integral hfm (hiP f hf)]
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

/-- `E σₙ² ≤ ‖F‖²_{P,2}` for a class with measurable envelope `F` (`|f| ≤ F`), since
`σₙ ≤ ‖F‖ₙ` and `E ‖F‖ₙ² = ‖F‖²_{P,2}`. -/
theorem lintegral_sq_supNorm_empirical_le_sq (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hm : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin n => P) ≤ eLpNorm F 2 P ^ (2 : ℝ) := by
  have hq : Measurable fun z => ‖F z‖ₑ ^ (2 : ℝ) := hFm.eNorm.pow_const _
  calc _ ≤ ∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ^ (2 : ℝ) ∂(Measure.pi fun _ : Fin n => P) :=
        lintegral_mono fun y => ENNReal.rpow_le_rpow (iSup₂_le fun f hf =>
          eLpNorm_mono_real (hm f hf).aestronglyMeasurable fun z => by
            rw [Real.norm_eq_abs]; exact h𝓕F f hf z) (by norm_num)
    _ = ∫⁻ y, (n : ℝ≥0∞)⁻¹ * ∑ i, ‖F (y i)‖ₑ ^ (2 : ℝ) ∂(Measure.pi fun _ : Fin n => P) := by
        refine lintegral_congr fun y => ?_
        rw [eLpNorm_empiricalMeasure_eq y hFm, ← ENNReal.rpow_mul]
        norm_num
    _ = ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂P := lintegral_pi_mean P hq hn
    _ = _ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hFm.aestronglyMeasurable, ← ENNReal.rpow_mul]
        norm_num

/-! ### Hölder's inequality for the fourth moment -/

/-- **Hölder's inequality** in the proof of Theorem 2.14.8 (van der Vaart and Wellner 2023,
p. 334): for conjugate exponents `p, q` and `|f| ≤ |F|`,
`‖f²‖_{μ,2} ≤ ‖f‖_{μ,2}^{1/p} ‖ |F|^e ‖_{μ,2}^{1/q}` with `e = (2 − 1/p) q`, i.e.
`μ f⁴ ≤ (μ f²)^{1/p} (μ |F|^{2e})^{1/q}`; the book's `ℙₙ f⁴ ≤ (ℙₙ f²)^{1/p} (ℙₙ F^{sq})^{1/q}`
with `(4 − s) p = 2`, `s q = 2e = (4p − 2)/(p − 1)`. Any measure `μ`. -/
theorem eLpNorm_sq_le_rpow_mul_rpow {μ : Measure 𝒳} {p q : ℝ} (hpq : p.HolderConjugate q)
    {f F : 𝒳 → ℝ} (hf : Measurable f) (hF : Measurable F) (hfF : ∀ x, |f x| ≤ |F x|) :
    eLpNorm (fun x => f x ^ 2) 2 μ ≤
      eLpNorm f 2 μ ^ (1 / p) * eLpNorm (fun x => ‖F x‖ ^ ((2 - 1 / p) * q)) 2 μ ^ (1 / q) := by
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpinv : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp1
  set e := (2 - 1 / p) * q with hedef
  have he0 : 0 ≤ e := mul_nonneg (by linarith) hq0.le
  set a : 𝒳 → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ (2 / p) with hadef
  set b : 𝒳 → ℝ≥0∞ := fun x => ‖F x‖ₑ ^ (4 - 2 / p) with hbdef
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := a) (g := b)
    (hf.eNorm.pow_const _).aemeasurable (hF.eNorm.pow_const _).aemeasurable
  have hpt : ∀ x, ‖f x ^ 2‖ₑ ^ (2 : ℝ) ≤ (a * b) x := by
    intro x
    have h4 : ‖f x ^ 2‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ (2 / p + (4 - 2 / p)) := by
      rw [show 2 / p + (4 - 2 / p) = (2 : ℝ) * 2 by ring, ENNReal.rpow_mul, eNorm_pow,
        ENNReal.rpow_two]
      norm_cast
    have h42 : 0 ≤ 4 - 2 / p := by
      have : 2 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
      linarith
    rw [h4, ENNReal.rpow_add_of_nonneg _ _ (by positivity) h42]
    simp only [Pi.mul_apply, hadef, hbdef]
    refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ h42) _
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hfF x)
  have hap : ∀ x, a x ^ p = ‖f x‖ₑ ^ (2 : ℝ) := fun x => by
    rw [hadef, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne']
  have hbq : ∀ x, b x ^ q = ‖‖F x‖ ^ e‖ₑ ^ (2 : ℝ) := fun x => by
    rw [hbdef, ← ENNReal.rpow_mul, Real.eNorm_rpow_of_nonneg (norm_nonneg _) he0, eNorm_norm,
      ← ENNReal.rpow_mul, hedef]
    congr 1
    ring
  simp only [hap, hbq] at hH
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hf.pow_const 2).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hF.norm.pow_const e).aestronglyMeasurable)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / 2 * (1 / p) = 1 / p * (1 / 2) by ring,
    show 1 / 2 * (1 / q) = 1 / q * (1 / 2) by ring, ENNReal.rpow_mul, ENNReal.rpow_mul,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ENNReal.rpow_le_rpow ((lintegral_mono hpt).trans hH) (by norm_num)

/-- The expectation step of the proof of Theorem 2.14.8 (van der Vaart and Wellner 2023, p. 334),
in the library's form: for a countable class with measurable envelope `F` (`|f| ≤ F`),
conjugate `p, q` and `e = (2 − 1/p) q`,
`E σ₂ ≤ (E σₙ²)^{1/(2p)} ‖ |F|^e ‖_{P,2}^{1/q}`, where `σ₂ = sup_f ‖f²‖ₙ` and
`σₙ = sup_f ‖f‖ₙ`. Pointwise Hölder (`eLpNorm_sq_le_rpow_mul_rpow`), Hölder for the expectation,
`E σₙ ≤ (E σₙ²)^{1/2}` and `E ‖H‖ₙ ≤ ‖H‖_{P,2}`. -/
theorem lintegral_supNorm_sq_le_rpow_mul_rpow (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {p q : ℝ}
    (hpq : p.HolderConjugate q) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y)
        ∂(Measure.pi fun _ : Fin n => P) ≤
      (∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin n => P)) ^ (1 / (2 * p)) *
        eLpNorm (fun x => ‖F x‖ ^ ((2 - 1 / p) * q)) 2 P ^ (1 / q) := by
  set Pn := Measure.pi fun _ : Fin n => P
  set H : 𝒳 → ℝ := fun x => ‖F x‖ ^ ((2 - 1 / p) * q)
  have hHm : Measurable H := hFm.norm.pow_const _
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  set σ : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)
  set h : (Fin n → 𝒳) → ℝ≥0∞ := fun y => eLpNorm H 2 (empiricalMeasure y)
  have hσm : Measurable σ :=
    Measurable.biSup _ hc fun f hf => measurable_eLpNorm_empiricalMeasure (hm f hf) n
  have hhm : Measurable h := measurable_eLpNorm_empiricalMeasure hHm n
  have hpt : ∀ y, (⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y)) ≤
      σ y ^ (1 / p) * h y ^ (1 / q) := fun y => iSup₂_le fun f hf =>
    (eLpNorm_sq_le_rpow_mul_rpow hpq (hm f hf) hFm fun x =>
      (h𝓕F f hf x).trans (le_abs_self _)).trans (by
        gcongr
        exact le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) => eLpNorm g 2 (empiricalMeasure y)) f hf
          le_rfl)
  have hHol := ENNReal.lintegral_mul_le_Lp_mul_Lq Pn hpq (f := fun y => σ y ^ (1 / p))
    (g := fun y => h y ^ (1 / q)) (hσm.pow_const _).aemeasurable (hhm.pow_const _).aemeasurable
  have hp' : ∀ y, (σ y ^ (1 / p)) ^ p = σ y := fun y => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hq' : ∀ y, (h y ^ (1 / q)) ^ q = h y := fun y => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  simp only [hp', hq'] at hHol
  have hL := rpow_lintegral_rpow_le_two (μ := Pn) hσm one_pos one_le_two
  simp only [inv_one, ENNReal.rpow_one] at hL
  calc ∫⁻ y, ⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y) ∂Pn
      ≤ ∫⁻ y, (fun y => σ y ^ (1 / p)) y * (fun y => h y ^ (1 / q)) y ∂Pn := lintegral_mono hpt
    _ ≤ (∫⁻ y, σ y ∂Pn) ^ (1 / p) * (∫⁻ y, h y ∂Pn) ^ (1 / q) := hHol
    _ ≤ ((∫⁻ y, σ y ^ (2 : ℝ) ∂Pn) ^ (2 : ℝ)⁻¹) ^ (1 / p) * eLpNorm H 2 P ^ (1 / q) := by
        gcongr
        exact lintegral_eLpNorm_empiricalMeasure_le P hHm hn
    _ = _ := by
        rw [← ENNReal.rpow_mul]
        congr 2
        field_simp

/-! ### The fixed-point step -/

/-- The fixed-point step (Lemma 2.14.6, van der Vaart and Wellner 2023, p. 332, in the library's
general form `le_of_sq_le_add_mul_rpow`), in `[0, ∞]`: let `Ψ, G : ℝ → [0, ∞)` be
nondecreasing (`G` on `(0, ∞)`), with `Ψ(a t) ≤ a Ψ(t)` and `G(a t) ≤ a^r G(t)` for `a ≥ 1`,
`0 ≤ r < 2`. If `z² ≤ δ² + b G(z)` with `z, δ > 0` and `b < ∞`, then
`Ψ(z) ≤ Ψ(δ) (1 + G(δ) b / δ²)^{1/(2−r)}`. No concavity is needed. -/
theorem le_mul_rpow_of_sq_le_add_mul {Ψ G : ℝ → ℝ≥0∞} {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2)
    (hΨm : Monotone Ψ) (hΨs : ∀ a : ℝ, 1 ≤ a → ∀ t : ℝ, Ψ (a * t) ≤ ENNReal.ofReal a * Ψ t)
    (hΨt : ∀ t, Ψ t ≠ ⊤) (hGm : MonotoneOn G (Ioi 0))
    (hGs : ∀ a : ℝ, 1 ≤ a → ∀ t : ℝ, 0 < t → G (a * t) ≤ ENNReal.ofReal (a ^ r) * G t)
    (hGt : ∀ t, 0 < t → G t ≠ ⊤) {z δ : ℝ} (hz : 0 < z) (hδ : 0 < δ) {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ENNReal.ofReal z ^ 2 ≤ ENNReal.ofReal δ ^ 2 + b * G z) :
    Ψ z ≤ Ψ δ * (1 + G δ * b / ENNReal.ofReal δ ^ 2) ^ (1 / (2 - r)) := by
  set φ : ℝ → ℝ := fun t => (Ψ t).toReal with hφdef
  set g : ℝ → ℝ := fun t => (G t).toReal with hgdef
  have hJm : MonotoneOn φ (Ioi 0) := fun x _ y _ hxy => ENNReal.toReal_mono (hΨt y) (hΨm hxy)
  have hJs : ∀ C, 1 ≤ C → ∀ t, 0 < t → φ (C * t) ≤ C * φ t := by
    intro C hC t _
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΨt t))
      (hΨs C hC t)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have hJ0 : ∀ t, 0 < t → 0 ≤ φ t := fun _ _ => ENNReal.toReal_nonneg
  have hgm : MonotoneOn g (Ioi 0) := fun x hx y hy hxy =>
    ENNReal.toReal_mono (hGt y hy) (hGm hx hy hxy)
  have hgs : ∀ C, 1 ≤ C → ∀ t, 0 < t → g (C * t) ≤ C ^ r * g t := by
    intro C hC t ht
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hGt t ht))
      (hGs C hC t ht)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)] at this
  have hg0 : ∀ t, 0 < t → 0 ≤ g t := fun _ _ => ENNReal.toReal_nonneg
  set B := Real.sqrt b.toReal with hBdef
  have hB2 : B ^ 2 = b.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have h' : z ^ 2 ≤ δ ^ 2 + B ^ 2 * g z := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top hb (hGt z hz)⟩) h
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hz.le, ENNReal.toReal_add
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top hb (hGt z hz)),
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_mul, ← hB2] at this
  have key := (le_of_sq_le_add_mul_rpow hr0 hr2 hJm hJs hJ0 hgm hgs hg0 hz hδ h').2
  have hbase : 0 ≤ 1 + g δ * (B / δ) ^ 2 := by
    have := hg0 δ hδ
    positivity
  have he : 0 ≤ 1 / (2 - r) := by
    have : 0 < 2 - r := by linarith
    positivity
  calc Ψ z = ENNReal.ofReal (φ z) := (ENNReal.ofReal_toReal (hΨt z)).symm
    _ ≤ ENNReal.ofReal (φ δ * (1 + g δ * (B / δ) ^ 2) ^ (1 / (2 - r))) :=
        ENNReal.ofReal_le_ofReal key
    _ = _ := by
        rw [ENNReal.ofReal_mul (hJ0 δ hδ), ENNReal.ofReal_toReal (hΨt δ),
          ← ENNReal.ofReal_rpow_of_nonneg hbase he, ENNReal.ofReal_add zero_le_one
            (mul_nonneg (hg0 δ hδ) (sq_nonneg _)), ENNReal.ofReal_one,
          ENNReal.ofReal_mul (hg0 δ hδ), ENNReal.ofReal_toReal (hGt δ hδ), div_pow, hB2,
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal hb,
          ENNReal.ofReal_pow hδ.le, mul_div_assoc]

/-! ### Theorem 2.14.8 -/

/-- **Theorem 2.14.8** (van der Vaart and Wellner 2023, p. 333, proof p. 334), for a countable
class, with explicit constants (the library's). Let `P` be a probability measure, `p > 1`,
`r₀ = (4p − 2)/(p − 1)`, and `𝓕` a countable class of measurable functions with measurable
envelope `F` (`|f| ≤ F`) such that `P |F|^{r₀} < ∞` and `‖F‖_{P,2} > 0`, and
`‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` for every `f ∈ 𝓕`, `δ > 0`. Then for `n ≥ 1`
`E ‖𝔾ₙ‖_𝓕 ≤ 4 Ψ(δ) (1 + 8 Ψ(δ^{1/p}) ‖F‖_{P,r₀}^{2−1/p} / (δ² √n ‖F‖_{P,2}^{2−1/p}))^{p/(2p−1)}
  ‖F‖_{P,2}`,
where `Ψ(t) = t + K J(2t, 𝓕 | F)` (`discreteEntropyMajorant`), `K = rademacherConst` and `J` the
uniform entropy integral over measures with finitely many atoms
(`discreteUniformEntropyIntegral`, in packing / `ψ₂⁻¹` form; at most the book's supremum over
all discrete `Q`, up to the packing / covering constants). The book's bound is the same with
`≲` and `J(δ, 𝓕 | F, L₂)` in place of `4 Ψ(δ)`.

Hypotheses compared with the book: the class is countable instead of `P`-measurable (with `𝓕²`
and `𝓕⁴` `P`-measurable); `P f² < δ² P F²` and `δ ∈ (0, 1)` are relaxed to
`‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` and `δ > 0`; `P F² > 0` is assumed (the bound divides by it; the
book's strict `P f² < δ² P F²` already forces it for a nonempty class).
`‖𝔾ₙ‖_𝓕 = √n ‖ℙₙ − P‖_𝓕` on `(𝒳ⁿ, Pⁿ)`.

Proof (deviations from the book's proof in the module docstring): with `s = (E σₙ²)^{1/2}` and
`z = s / ‖F‖_{P,2}`, `E ‖𝔾ₙ‖_𝓕 ≤ 4 Ψ(z) ‖F‖_{P,2}` (`lintegral_empiricalSup_le_mul_add_div` at
`τ = z`); (2.14.12) with `lintegral_empiricalSup_sqImage_le_discrete` at `τ = z^{1/p}` and the
Hölder step (`lintegral_supNorm_sq_le_rpow_mul_rpow`) gives
`z² ≤ δ² + 8 (‖F‖_{P,r₀} / ‖F‖_{P,2})^{2−1/p} Ψ(z^{1/p}) / √n`, and the fixed-point step
(`le_mul_rpow_of_sq_le_add_mul`, `r = 1/p`) bounds `Ψ(z)`. -/
theorem lintegral_empiricalSup_le_of_uniformEntropy_moment (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable)
    (hm : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {p : ℝ} (hp : 1 < p) (hFr : MemLp F (ENNReal.ofReal ((4 * p - 2) / (p - 1))) P)
    (hF0 : eLpNorm F 2 P ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * discreteEntropyMajorant 𝓕 F δ *
        (1 + 8 * discreteEntropyMajorant 𝓕 F (δ ^ (1 / p)) *
          eLpNorm F (ENNReal.ofReal ((4 * p - 2) / (p - 1))) P ^ (2 - 1 / p) /
          (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * eLpNorm F 2 P ^ (2 - 1 / p))) ^
          (p / (2 * p - 1)) * eLpNorm F 2 P := by
  set Ψ := discreteEntropyMajorant 𝓕 F with hΨdef
  set Pn := Measure.pi fun _ : Fin n => P
  set A := eLpNorm F 2 P with hAdef
  set r₀ := (4 * p - 2) / (p - 1) with hr₀def
  set m := eLpNorm F (ENNReal.ofReal r₀) P with hmdef
  set q := p / (p - 1) with hqdef
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hp1 : 0 < p - 1 := by linarith
  have hr₀2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r₀ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hr₀def, le_div_iff₀ hp1]
    linarith
  have hF2 : MemLp F 2 P := hFr.mono_exponent hr₀2
  have hAt : A ≠ ⊤ := hF2.eLpNorm_ne_top
  have hmt : m ≠ ⊤ := hFr.eLpNorm_ne_top
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    (hF2.integrable one_le_two).mono' (hm f hf).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h𝓕F f hf z)
  have hiP : ∀ f ∈ 𝓕, Integrable (fun z => f z ^ 2) P := fun f hf =>
    hF2.integrable_sq.mono' ((hm f hf).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        have := h𝓕F f hf z
        nlinarith [abs_nonneg (f z)])
  -- the exponent of the bracket is positive and the bracket is at least `1`
  have he : 0 < p / (2 * p - 1) := div_pos hp0 (by linarith)
  set X := 1 + 8 * Ψ (δ ^ (1 / p)) * m ^ (2 - 1 / p) /
    (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * A ^ (2 - 1 / p)) with hXdef
  have hX1 : 1 ≤ X ^ (p / (2 * p - 1)) := ENNReal.one_le_rpow le_self_add he
  -- the trivial case `Ψ(δ) = ∞`
  by_cases hΨδ : Ψ δ = ⊤
  · rw [hΨδ, ENNReal.mul_top (by norm_num),
      ENNReal.top_mul (lt_of_lt_of_le zero_lt_one hX1).ne', ENNReal.top_mul hF0]
    exact le_top
  have hΨt : ∀ t, Ψ t ≠ ⊤ := discreteEntropyMajorant_ne_top hδ hΨδ
  have hΨm : Monotone Ψ := discreteEntropyMajorant_mono 𝓕 F
  have hΨs : ∀ a : ℝ, 1 ≤ a → ∀ t : ℝ, Ψ (a * t) ≤ ENNReal.ofReal a * Ψ t :=
    fun a ha t => discreteEntropyMajorant_mul_le 𝓕 F ha t
  -- the first moment bound
  set I := ∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) ∂Pn with hIdef
  set s := I ^ (2 : ℝ)⁻¹ with hsdef
  have hE1 : ∀ τ, 0 < τ → ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂Pn ≤
      2 * (Ψ τ * (A + s / ENNReal.ofReal τ)) := fun τ hτ =>
    (lintegral_empiricalSup_le_mul_add_div P hc hm hint hFm h𝓕F hn hτ).trans
      (by gcongr; exact ofReal_add_uniformEntropyIntegral_le 𝓕 F τ)
  have hIA : I ≤ A ^ (2 : ℝ) := lintegral_sq_supNorm_empirical_le_sq P hm hFm h𝓕F hn
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAt) hIA
  have hst : s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIt
  -- the degenerate case `s = 0`
  by_cases hs0 : s = 0
  · have h := hE1 δ hδ
    rw [hs0, ENNReal.zero_div, add_zero] at h
    refine h.trans ?_
    calc 2 * (Ψ δ * A) ≤ 4 * Ψ δ * 1 * A := by
          rw [mul_one, ← mul_assoc]
          gcongr
          norm_num
      _ ≤ _ := by gcongr
  -- the main case
  set z := (s / A).toReal with hzdef
  have hsA : s / A ≠ ⊤ := ENNReal.div_ne_top hst hF0
  have hz : 0 < z := ENNReal.toReal_pos (ENNReal.div_pos hs0 hAt).ne' hsA
  have hzs : ENNReal.ofReal z = s / A := ENNReal.ofReal_toReal hsA
  have hE0 := hE1 z hz
  rw [hzs, ENNReal.div_div_cancel hs0 hst] at hE0
  have hE : ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂Pn ≤ 4 * Ψ z * A :=
    hE0.trans (le_of_eq (by ring))
  -- the Hölder bounds
  set H : 𝒳 → ℝ := fun x => ‖F x‖ ^ ((2 - 1 / p) * q) with hHdef
  set h := eLpNorm H 2 P with hhdef
  have hHm : Measurable H := hFm.norm.pow_const _
  have hh : h ^ (1 / q) = m ^ (2 - 1 / p) := by
    have hpos : 0 < (2 - 1 / p) * q := by
      have : 1 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
      exact mul_pos (by linarith) hq0
    rw [hhdef, hHdef, eLpNorm_norm_rpow F hFm.aestronglyMeasurable hpos, ← ENNReal.rpow_mul]
    congr 2
    · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), hr₀def, hqdef]
      congr 1
      field_simp
      ring
    · rw [hqdef]
      field_simp
  have hEσ := lintegral_supNorm_sq_le_rpow_mul_rpow P hc hm hFm h𝓕F hpq hn
  rw [← hIdef, ← hhdef] at hEσ
  have hIs : I ^ (1 / (2 * p)) = s ^ (1 / p) := by
    rw [hsdef, ← ENNReal.rpow_mul]
    congr 1
    field_simp
  rw [hIs] at hEσ
  have hc₀ : eLpNorm (fun z => F z ^ 2) 2 P ≤ A ^ (1 / p) * h ^ (1 / q) :=
    eLpNorm_sq_le_rpow_mul_rpow hpq hFm hFm fun x => le_rfl
  set D := A ^ (1 / p) * h ^ (1 / q) with hDdef
  -- the bound for the class of squares at `τ = z^{1/p}`
  have hτ : 0 < z ^ (1 / p) := Real.rpow_pos_of_pos hz _
  have hτs : ENNReal.ofReal (z ^ (1 / p)) = s ^ (1 / p) / A ^ (1 / p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hz.le (by positivity), hzs,
      ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
  have hApt : A ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hAt
  have hAp0 : A ^ (1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hF0) hAt).ne'
  have hσD : (∫⁻ y, ⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y) ∂Pn) /
      ENNReal.ofReal (z ^ (1 / p)) ≤ D := by
    refine ENNReal.div_le_of_le_mul (hEσ.trans (le_of_eq ?_))
    rw [hτs, hDdef, mul_comm (A ^ (1 / p)), mul_assoc, ENNReal.mul_div_cancel hAp0 hApt,
      mul_comm]
  have hE2 := lintegral_empiricalSup_sqImage_le_discrete P hc hm hFm hF2 h𝓕F hn hτ
  have hE2' : ∫⁻ y, ENNReal.ofReal (Real.sqrt n) *
      empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y ∂Pn ≤ 8 * (Ψ (z ^ (1 / p)) * D) := by
    refine hE2.trans ?_
    calc 4 * (Ψ (z ^ (1 / p)) * (eLpNorm (fun z => F z ^ 2) 2 P + _))
        ≤ 4 * (Ψ (z ^ (1 / p)) * (D + D)) := by gcongr
      _ = _ := by rw [← two_mul]; ring
  -- the variance bound and the fixed-point inequality
  have hvar' := lintegral_sq_supNorm_empirical_le_of_integrable P hm hiP hvar hn
  rw [← hIdef] at hvar'
  set b := 8 * D * (ENNReal.ofReal (Real.sqrt n))⁻¹ * (A ^ 2)⁻¹ with hbdef
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hF0
  have hA2t : A ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hAt
  have hht : h ≠ ⊤ := by
    intro hh'
    have : h ^ (1 / q) = ⊤ := by rw [hh']; exact ENNReal.top_rpow_of_pos (by positivity)
    rw [hh] at this
    exact ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
      linarith) hmt this
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top hApt
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hht)
  have hsn : ENNReal.ofReal (Real.sqrt n) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))).ne'
  have hbt : b ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hDt)
      (ENNReal.inv_ne_top.2 hsn)) (ENNReal.inv_ne_top.2 hA2)
  have hfix : ENNReal.ofReal z ^ 2 ≤ ENNReal.ofReal δ ^ 2 + b * Ψ (z ^ (1 / p)) := by
    have hsI : s ^ 2 = I := by
      rw [hsdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hzs, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, hsI, ← div_eq_mul_inv]
    calc I / A ^ 2 ≤ ((ENNReal.ofReal δ * A) ^ (2 : ℝ) + (ENNReal.ofReal (Real.sqrt n))⁻¹ *
          (8 * (Ψ (z ^ (1 / p)) * D))) / A ^ 2 := by
          gcongr
          exact hvar'.trans (by gcongr)
      _ = ENNReal.ofReal δ ^ 2 + b * Ψ (z ^ (1 / p)) := by
          rw [ENNReal.rpow_two, ENNReal.add_div, mul_pow, ENNReal.mul_div_cancel_right hA2 hA2t,
            hbdef, div_eq_mul_inv]
          ring
  -- the fixed point
  have hGm : MonotoneOn (fun t => Ψ (t ^ (1 / p))) (Ioi 0) := fun x hx y _ hxy =>
    hΨm (Real.rpow_le_rpow (le_of_lt hx) hxy (by positivity))
  have hGs : ∀ a : ℝ, 1 ≤ a → ∀ t : ℝ, 0 < t →
      Ψ ((a * t) ^ (1 / p)) ≤ ENNReal.ofReal (a ^ (1 / p)) * Ψ (t ^ (1 / p)) := by
    intro a ha t ht
    rw [Real.mul_rpow (by linarith) ht.le]
    exact hΨs _ (Real.one_le_rpow ha (by positivity)) _
  have hkey := le_mul_rpow_of_sq_le_add_mul (r := 1 / p) (by positivity)
    (by have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
        linarith) hΨm hΨs hΨt hGm hGs (fun t _ => hΨt _) hz hδ hbt hfix
  -- conclusion
  have hexp : 1 / (2 - 1 / p) = p / (2 * p - 1) := by field_simp
  rw [hexp] at hkey
  have hbracket : Ψ (δ ^ (1 / p)) * b / ENNReal.ofReal δ ^ 2 =
      8 * Ψ (δ ^ (1 / p)) * m ^ (2 - 1 / p) /
        (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * A ^ (2 - 1 / p)) := by
    have hA2' : A ^ 2 = A ^ (1 / p) * A ^ (2 - 1 / p) := by
      rw [← ENNReal.rpow_add _ _ hF0 hAt, ← ENNReal.rpow_natCast]
      norm_num
    have hApt' : A ^ (2 - 1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
      linarith) hAt
    have hAp0' : A ^ (2 - 1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hF0) hAt).ne'
    have hδ0 : ENNReal.ofReal δ ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.2 hδ).ne'
    rw [hbdef, hDdef, hh, hA2', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hδ.le]
    set Ψ1 := Ψ (δ ^ (1 / p))
    set Ap := A ^ (1 / p)
    set Aq := A ^ (2 - 1 / p)
    set M := m ^ (2 - 1 / p)
    set N := ENNReal.ofReal (Real.sqrt n)
    set d := ENNReal.ofReal δ ^ 2
    have hdt : d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hAp0) (Or.inl hApt),
      ENNReal.mul_inv (Or.inl (mul_ne_zero hδ0 hsn)) (Or.inl (ENNReal.mul_ne_top hdt
        ENNReal.ofReal_ne_top)), ENNReal.mul_inv (Or.inl hδ0) (Or.inl hdt)]
    calc Ψ1 * (8 * (Ap * M) * N⁻¹ * (Ap⁻¹ * Aq⁻¹)) * d⁻¹
        = Ψ1 * (8 * M * N⁻¹ * Aq⁻¹) * d⁻¹ * (Ap * Ap⁻¹) := by ring
      _ = _ := by
          rw [ENNReal.mul_inv_cancel hAp0 hApt, mul_one]
          ring
  rw [hbracket] at hkey
  calc ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂Pn ≤ 4 * Ψ z * A := hE
    _ ≤ 4 * (Ψ δ * X ^ (p / (2 * p - 1))) * A := by gcongr
    _ = _ := by ring

/-! ### Theorem 2.14.9: the truncation form -/

/-- The truncation `F² 1{|F| > M}` of the squared envelope at level `M`. -/
noncomputable def envelopeSqTail (F : 𝒳 → ℝ) (M : ℝ) (x : 𝒳) : ℝ :=
  if M < |F x| then F x ^ 2 else 0

theorem measurable_envelopeSqTail {F : 𝒳 → ℝ} (hF : Measurable F) (M : ℝ) :
    Measurable (envelopeSqTail F M) :=
  Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hF))
    (hF.pow_const 2) measurable_const

omit [MeasurableSpace 𝒳] in
theorem envelopeSqTail_nonneg (F : 𝒳 → ℝ) (M : ℝ) (x : 𝒳) : 0 ≤ envelopeSqTail F M x := by
  unfold envelopeSqTail; split_ifs <;> positivity

omit [MeasurableSpace 𝒳] in
theorem envelopeSqTail_le (F : 𝒳 → ℝ) (M : ℝ) (x : 𝒳) : envelopeSqTail F M x ≤ F x ^ 2 := by
  unfold envelopeSqTail; split_ifs
  · exact le_rfl
  · positivity

/-- The truncation step replacing the Young-inequality step in the proof of Theorem 2.14.9: for
`|f| ≤ |F|` and `M ≥ 0`, `f² ≤ M |f| + F² 1{|F| > M}` pointwise, so
`‖f²‖_{μ,2} ≤ M ‖f‖_{μ,2} + ‖F² 1{|F| > M}‖_{μ,2}` for any measure `μ`. -/
theorem eLpNorm_sq_le_mul_add_envelopeSqTail {μ : Measure 𝒳} {f F : 𝒳 → ℝ} (hf : Measurable f)
    (hfF : ∀ x, |f x| ≤ |F x|) {M : ℝ} (hM : 0 ≤ M) :
    eLpNorm (fun x => f x ^ 2) 2 μ ≤
      ENNReal.ofReal M * eLpNorm f 2 μ + eLpNorm (envelopeSqTail F M) 2 μ := by
  have hpt : ∀ x, ‖f x ^ 2‖ ≤ ‖M * ‖f x‖ + envelopeSqTail F M x‖ := by
    intro x
    have hfx := hfF x
    have h0 := envelopeSqTail_nonneg F M x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by positivity)]
    unfold envelopeSqTail
    split_ifs with h
    · have : f x ^ 2 ≤ F x ^ 2 := by
        rw [← sq_abs (f x), ← sq_abs (F x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hfx 2
      nlinarith [abs_nonneg (f x)]
    · push Not at h
      rw [← sq_abs, sq, add_zero]
      exact mul_le_mul_of_nonneg_right (hfx.trans h) (abs_nonneg _)
  calc eLpNorm (fun x => f x ^ 2) 2 μ
      ≤ eLpNorm (fun x => M * ‖f x‖ + envelopeSqTail F M x) 2 μ :=
        eLpNorm_mono (hf.pow_const 2).aestronglyMeasurable fun x => hpt x
    _ ≤ eLpNorm (fun x => M * ‖f x‖) 2 μ + eLpNorm (envelopeSqTail F M) 2 μ :=
        eLpNorm_add_le (f := fun x => M * ‖f x‖) one_le_two
    _ = _ := by
        congr 1
        rw [show (fun x => M * ‖f x‖) = M • fun x => ‖f x‖ from rfl, eLpNorm_const_smul,
          eLpNorm_norm, Real.eNorm_eq_ofReal hM]
        exact hf.aestronglyMeasurable

/-- The expectation step of the truncation form: for a countable class with measurable envelope
`F` (`|f| ≤ F`) and `M ≥ 0`, `E σ₂ ≤ M (E σₙ²)^{1/2} + ‖F² 1{|F| > M}‖_{P,2}`, where
`σ₂ = sup_f ‖f²‖ₙ` and `σₙ = sup_f ‖f‖ₙ`. -/
theorem lintegral_supNorm_sq_le_mul_add_envelopeSqTail (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {M : ℝ} (hM : 0 ≤ M) {n : ℕ}
    (hn : 0 < n) :
    ∫⁻ y, ⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y)
        ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal M * (∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin n => P)) ^ (2 : ℝ)⁻¹ + eLpNorm (envelopeSqTail F M) 2 P := by
  set Pn := Measure.pi fun _ : Fin n => P
  set σ : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)
  have hσm : Measurable σ :=
    Measurable.biSup _ hc fun f hf => measurable_eLpNorm_empiricalMeasure (hm f hf) n
  have hTm := measurable_envelopeSqTail hFm M
  have htm := measurable_eLpNorm_empiricalMeasure hTm n
  have hpt : ∀ y, (⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y)) ≤
      ENNReal.ofReal M * σ y + eLpNorm (envelopeSqTail F M) 2 (empiricalMeasure y) := fun y =>
    iSup₂_le fun f hf => (eLpNorm_sq_le_mul_add_envelopeSqTail (hm f hf)
      (fun x => (h𝓕F f hf x).trans (le_abs_self _)) hM).trans (by
        gcongr
        exact le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) => eLpNorm g 2 (empiricalMeasure y)) f hf
          le_rfl)
  have hL := rpow_lintegral_rpow_le_two (μ := Pn) hσm one_pos one_le_two
  simp only [inv_one, ENNReal.rpow_one] at hL
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal M * σ y +
          eLpNorm (envelopeSqTail F M) 2 (empiricalMeasure y)) ∂Pn :=
        lintegral_mono hpt
    _ = ENNReal.ofReal M * ∫⁻ y, σ y ∂Pn +
          ∫⁻ y, eLpNorm (envelopeSqTail F M) 2 (empiricalMeasure y) ∂Pn := by
        rw [lintegral_add_left (hσm.const_mul _), lintegral_const_mul _ hσm]
    _ ≤ _ := by
        gcongr
        exact lintegral_eLpNorm_empiricalMeasure_le P hTm hn

/-- `‖F²‖_{μ,2} = 0` forces `‖F‖_{μ,2} = 0`. -/
theorem eLpNorm_eq_zero_of_eLpNorm_sq_eq_zero {μ : Measure 𝒳} {F : 𝒳 → ℝ}
    (h : eLpNorm (fun x => F x ^ 2) 2 μ = 0) : eLpNorm F 2 μ = 0 := by
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h
  rw [eLpNorm_eq_zero_iff two_ne_zero]
  filter_upwards [h] with x hx
  simpa using hx

/-- **Theorem 2.14.9** in the library's truncation form (van der Vaart and Wellner 2023, p. 333,
proof pp. 334–336), for a countable class, with explicit constants. Let `P` be a probability
measure and `𝓕` a countable class of measurable functions with measurable envelope `F`
(`|f| ≤ F`) such that `P F⁴ < ∞` and `‖F‖_{P,2} > 0`, and `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` for every
`f ∈ 𝓕`, `δ > 0`. Then for every truncation level `M > 0` and `n ≥ 1`
`E ‖𝔾ₙ‖_𝓕 ≤ 4 Ψ(δ) (1 + 8 Ψ(ρ_M(δ)) ‖F²‖_{P,2} / (δ² √n ‖F‖²_{P,2})) ‖F‖_{P,2}`,
`ρ_M(δ) = (M δ ‖F‖_{P,2} + ‖F² 1{|F| > M}‖_{P,2}) / ‖F²‖_{P,2}`,
where `Ψ(t) = t + K J(2t, 𝓕 | F)` (`discreteEntropyMajorant`). With exponential moments and
`M ≍ (log(1/δ))^{1/β}` the tail term is of order `δ`, and `ρ_M(δ) ≲ δ (log(1/δ))^{1/β}`: this
is the analogue, with `1/β`, of the book's `J(δ (log(1/δ))^{1/p})`
(`lintegral_empiricalSup_le_of_uniformEntropy_exp`).

The book's proof bounds `ℙₙ f⁴` through Young's inequality for `Ψ(f) = ∫₀^f log^r(1 + s) ds`
and a concave function `k(t) ≍ t log^r(1/t)`, followed by Jensen's inequality and Lemma 2.14.14.
The library uses instead the truncation `f² ≤ M |f| + F² 1{|F| > M}`
(`eLpNorm_sq_le_mul_add_envelopeSqTail`), which is linear in `σₙ`, so the fixed point is solved by
the case `r = 1` of Lemma 2.14.6 (`le_mul_rpow_of_sq_le_add_mul`), without concavity.
Hypotheses compared with the book: the class is countable instead of `P`-measurable; only
`P F⁴ < ∞` is needed here (the book: `P exp(F^{p+ρ}) < ∞`, which enters through the choice of
`M`); `P f² < δ² P F²`, `δ ∈ (0, 1/2)` are relaxed to `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}`, `δ > 0`. -/
theorem lintegral_empiricalSup_le_of_uniformEntropy_truncation (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable)
    (hm : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF4 : MemLp F 4 P) (hF0 : eLpNorm F 2 P ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) {M : ℝ} (hM : 0 < M)
    {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * discreteEntropyMajorant 𝓕 F δ *
        (1 + 8 * discreteEntropyMajorant 𝓕 F
            (((ENNReal.ofReal (M * δ) * eLpNorm F 2 P + eLpNorm (envelopeSqTail F M) 2 P) /
              eLpNorm (fun z => F z ^ 2) 2 P).toReal) *
          eLpNorm (fun z => F z ^ 2) 2 P /
          (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * eLpNorm F 2 P ^ 2)) * eLpNorm F 2 P := by
  set Ψ := discreteEntropyMajorant 𝓕 F with hΨdef
  set Pn := Measure.pi fun _ : Fin n => P
  set A := eLpNorm F 2 P with hAdef
  set c₀ := eLpNorm (fun z => F z ^ 2) 2 P with hc₀def
  set T := eLpNorm (envelopeSqTail F M) 2 P with hTdef
  have hc₀4 : c₀ = eLpNorm F 4 P ^ (2 : ℝ) := by
    have h3 : eLpNorm (fun z => ‖F z‖ ^ (2 : ℝ)) 2 P = c₀ := by
      congr 1
      ext z
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← h3, eLpNorm_norm_rpow F hFm.aestronglyMeasurable two_pos]
    norm_num
  have hc₀t : c₀ ≠ ⊤ := by
    rw [hc₀4]; exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF4.eLpNorm_ne_top
  have hc₀0 : c₀ ≠ 0 := fun h => hF0 (eLpNorm_eq_zero_of_eLpNorm_sq_eq_zero h)
  have hTt : T ≠ ⊤ := ne_top_of_le_ne_top hc₀t (eLpNorm_mono_real
      (measurable_envelopeSqTail hFm M).aestronglyMeasurable fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (envelopeSqTail_nonneg F M x)]
    exact envelopeSqTail_le F M x)
  have hF2 : MemLp F 2 P := hF4.mono_exponent (by norm_num)
  have hAt : A ≠ ⊤ := hF2.eLpNorm_ne_top
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    (hF2.integrable one_le_two).mono' (hm f hf).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h𝓕F f hf z)
  have hiP : ∀ f ∈ 𝓕, Integrable (fun z => f z ^ 2) P := fun f hf =>
    hF2.integrable_sq.mono' ((hm f hf).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        have := h𝓕F f hf z
        nlinarith [abs_nonneg (f z)])
  set X := 1 + 8 * Ψ (((ENNReal.ofReal (M * δ) * A + T) / c₀).toReal) * c₀ /
    (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * A ^ 2) with hXdef
  have hX1 : 1 ≤ X := le_self_add
  -- the trivial case `Ψ(δ) = ∞`
  by_cases hΨδ : Ψ δ = ⊤
  · rw [hΨδ, ENNReal.mul_top (by norm_num),
      ENNReal.top_mul (lt_of_lt_of_le zero_lt_one hX1).ne', ENNReal.top_mul hF0]
    exact le_top
  have hΨt : ∀ t, Ψ t ≠ ⊤ := discreteEntropyMajorant_ne_top hδ hΨδ
  have hΨm : Monotone Ψ := discreteEntropyMajorant_mono 𝓕 F
  have hΨs : ∀ a : ℝ, 1 ≤ a → ∀ t : ℝ, Ψ (a * t) ≤ ENNReal.ofReal a * Ψ t :=
    fun a ha t => discreteEntropyMajorant_mul_le 𝓕 F ha t
  -- the first moment bound
  set I := ∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) ∂Pn with hIdef
  set s := I ^ (2 : ℝ)⁻¹ with hsdef
  have hE1 : ∀ τ, 0 < τ → ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂Pn ≤
      2 * (Ψ τ * (A + s / ENNReal.ofReal τ)) := fun τ hτ =>
    (lintegral_empiricalSup_le_mul_add_div P hc hm hint hFm h𝓕F hn hτ).trans
      (by gcongr; exact ofReal_add_uniformEntropyIntegral_le 𝓕 F τ)
  have hIA : I ≤ A ^ (2 : ℝ) := lintegral_sq_supNorm_empirical_le_sq P hm hFm h𝓕F hn
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAt) hIA
  have hst : s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIt
  -- the degenerate case `s = 0`
  by_cases hs0 : s = 0
  · have h := hE1 δ hδ
    rw [hs0, ENNReal.zero_div, add_zero] at h
    refine h.trans ?_
    calc 2 * (Ψ δ * A) ≤ 4 * Ψ δ * 1 * A := by
          rw [mul_one, ← mul_assoc]
          gcongr
          norm_num
      _ ≤ _ := by gcongr
  -- the main case
  set z := (s / A).toReal with hzdef
  have hsA : s / A ≠ ⊤ := ENNReal.div_ne_top hst hF0
  have hz : 0 < z := ENNReal.toReal_pos (ENNReal.div_pos hs0 hAt).ne' hsA
  have hzs : ENNReal.ofReal z = s / A := ENNReal.ofReal_toReal hsA
  have hE0 := hE1 z hz
  rw [hzs, ENNReal.div_div_cancel hs0 hst] at hE0
  have hE : ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂Pn ≤ 4 * Ψ z * A :=
    hE0.trans (le_of_eq (by ring))
  -- the truncation bound and the class of squares at `τ = L max(z, δ)`
  have hEσ := lintegral_supNorm_sq_le_mul_add_envelopeSqTail P hc hm hFm h𝓕F hM.le hn
  rw [← hIdef, ← hsdef] at hEσ
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  set Y := ENNReal.ofReal M * A + T / ENNReal.ofReal δ with hYdef
  have hYt : Y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt,
    ENNReal.div_ne_top hTt hδ'⟩
  have hY0 : Y ≠ 0 := by
    have : 0 < ENNReal.ofReal M * A :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.2 hM).ne' hF0
    exact (lt_of_lt_of_le this le_self_add).ne'
  set L := (Y / c₀).toReal with hLdef
  have hL : 0 < L := ENNReal.toReal_pos (ENNReal.div_pos hY0 hc₀t).ne'
    (ENNReal.div_ne_top hYt hc₀0)
  have hLc : c₀ * ENNReal.ofReal L = Y := by
    rw [hLdef, ENNReal.ofReal_toReal (ENNReal.div_ne_top hYt hc₀0),
      ENNReal.mul_div_cancel hc₀0 hc₀t]
  set w := max z δ with hwdef
  have hw : 0 < w := lt_max_of_lt_right hδ
  have hτ : 0 < L * w := mul_pos hL hw
  have hσc : (∫⁻ y, ⨆ f ∈ 𝓕, eLpNorm (fun z => f z ^ 2) 2 (empiricalMeasure y) ∂Pn) /
      ENNReal.ofReal (L * w) ≤ c₀ := by
    refine ENNReal.div_le_of_le_mul (hEσ.trans ?_)
    rw [ENNReal.ofReal_mul hL.le, ← mul_assoc, hLc, hYdef, add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      gcongr
      calc s = A * ENNReal.ofReal z := by rw [hzs, ENNReal.mul_div_cancel hF0 hAt]
        _ ≤ A * ENNReal.ofReal w := by gcongr; exact le_max_left _ _
    · calc T = T / ENNReal.ofReal δ * ENNReal.ofReal δ :=
            (ENNReal.div_mul_cancel hδ' ENNReal.ofReal_ne_top).symm
        _ ≤ _ := by gcongr; exact le_max_right _ _
  have hE2 := lintegral_empiricalSup_sqImage_le_discrete P hc hm hFm hF2 h𝓕F hn hτ
  have hE2' : ∫⁻ y, ENNReal.ofReal (Real.sqrt n) *
      empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y ∂Pn ≤ 8 * (Ψ (L * w) * c₀) := by
    refine hE2.trans ?_
    calc 4 * (Ψ (L * w) * (c₀ + _)) ≤ 4 * (Ψ (L * w) * (c₀ + c₀)) := by gcongr
      _ = _ := by rw [← two_mul]; ring
  -- the variance bound and the fixed-point inequality
  have hvar' := lintegral_sq_supNorm_empirical_le_of_integrable P hm hiP hvar hn
  rw [← hIdef] at hvar'
  set b := 8 * c₀ * (ENNReal.ofReal (Real.sqrt n))⁻¹ * (A ^ 2)⁻¹ with hbdef
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hF0
  have hA2t : A ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hAt
  have hsn : ENNReal.ofReal (Real.sqrt n) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))).ne'
  have hbt : b ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hc₀t)
      (ENNReal.inv_ne_top.2 hsn)) (ENNReal.inv_ne_top.2 hA2)
  set G : ℝ → ℝ≥0∞ := fun t => Ψ (L * max t δ) with hGdef
  have hfix : ENNReal.ofReal z ^ 2 ≤ ENNReal.ofReal δ ^ 2 + b * G z := by
    have hsI : s ^ 2 = I := by
      rw [hsdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hzs, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, hsI, ← div_eq_mul_inv]
    calc I / A ^ 2 ≤ ((ENNReal.ofReal δ * A) ^ (2 : ℝ) + (ENNReal.ofReal (Real.sqrt n))⁻¹ *
          (8 * (Ψ (L * w) * c₀))) / A ^ 2 := by
          gcongr
          exact hvar'.trans (by gcongr)
      _ = ENNReal.ofReal δ ^ 2 + b * G z := by
          rw [ENNReal.rpow_two, ENNReal.add_div, mul_pow, ENNReal.mul_div_cancel_right hA2 hA2t,
            hbdef, hGdef, div_eq_mul_inv]
          ring
  -- the fixed point
  have hGm : MonotoneOn G (Ioi 0) := fun x _ y _ hxy =>
    hΨm (mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) hL.le)
  have hGs : ∀ a : ℝ, 1 ≤ a → ∀ t : ℝ, 0 < t →
      G (a * t) ≤ ENNReal.ofReal (a ^ (1 : ℝ)) * G t := by
    intro a ha t ht
    rw [Real.rpow_one]
    calc Ψ (L * max (a * t) δ) ≤ Ψ (a * (L * max t δ)) := by
          refine hΨm ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ hL.le
          rw [mul_max_of_nonneg _ _ (by linarith)]
          exact max_le_max le_rfl (le_mul_of_one_le_left hδ.le ha)
      _ ≤ _ := hΨs a ha _
  have hkey := le_mul_rpow_of_sq_le_add_mul (r := 1) zero_le_one (by norm_num) hΨm hΨs hΨt
    hGm hGs (fun t _ => hΨt _) hz hδ hbt hfix
  rw [show (1 : ℝ) / (2 - 1) = 1 by norm_num, ENNReal.rpow_one] at hkey
  -- conclusion
  have hLδ : L * max δ δ = ((ENNReal.ofReal (M * δ) * A + T) / c₀).toReal := by
    have h1 : (Y / c₀).toReal * δ = (Y / c₀ * ENNReal.ofReal δ).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
    rw [max_self, hLdef, h1]
    congr 1
    calc Y / c₀ * ENNReal.ofReal δ = (Y * ENNReal.ofReal δ) / c₀ := by
          simp only [div_eq_mul_inv]; ring
      _ = _ := by
          congr 1
          rw [hYdef, add_mul, ENNReal.div_mul_cancel hδ' ENNReal.ofReal_ne_top,
            ENNReal.ofReal_mul hM.le]
          ring
  have hbracket : G δ * b / ENNReal.ofReal δ ^ 2 =
      8 * Ψ (((ENNReal.ofReal (M * δ) * A + T) / c₀).toReal) * c₀ /
        (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * A ^ 2) := by
    have hδ0 : ENNReal.ofReal δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ'
    have hdt : ENNReal.ofReal δ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    simp only [hGdef]
    rw [hLδ]
    set Ψ1 := Ψ (((ENNReal.ofReal (M * δ) * A + T) / c₀).toReal)
    rw [hbdef, ENNReal.ofReal_mul (p := δ ^ 2) (by positivity), ENNReal.ofReal_pow hδ.le]
    set N := ENNReal.ofReal (Real.sqrt n)
    set d := ENNReal.ofReal δ ^ 2
    rw [div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (mul_ne_zero hδ0 hsn)) (Or.inl (ENNReal.mul_ne_top hdt
        ENNReal.ofReal_ne_top)), ENNReal.mul_inv (Or.inl hδ0) (Or.inl hdt)]
    ring
  rw [hbracket] at hkey
  calc ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂Pn ≤ 4 * Ψ z * A := hE
    _ ≤ 4 * (Ψ δ * X) * A := by gcongr
    _ = _ := by ring

/-! ### Theorem 2.14.9 under exponential moments -/

/-- The constant `κ_β = 1 + 2^k k!`, `k = ⌈4/β⌉`, with `x⁴ ≤ κ_β e^{x^β/2}` for `x ≥ 0`
(`pow_four_le_expMomentKappa_mul_exp`). -/
noncomputable def expMomentKappa (β : ℝ) : ℝ :=
  1 + 2 ^ ⌈4 / β⌉₊ * (⌈4 / β⌉₊).factorial

theorem one_le_expMomentKappa (β : ℝ) : 1 ≤ expMomentKappa β := by
  unfold expMomentKappa
  have : (0 : ℝ) ≤ 2 ^ ⌈4 / β⌉₊ * (⌈4 / β⌉₊).factorial := by positivity
  linarith

/-- `x⁴ ≤ κ_β e^{x^β/2}` for `x ≥ 0` and `β > 0`. -/
theorem pow_four_le_expMomentKappa_mul_exp {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 ≤ expMomentKappa β * Real.exp (x ^ β / 2) := by
  set y := x ^ β with hydef
  set k := ⌈4 / β⌉₊ with hkdef
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have hx4 : x ^ 4 = y ^ (4 / β) := by
    rw [hydef, ← Real.rpow_mul hx, mul_div_cancel₀ _ hβ.ne', ← Real.rpow_natCast]
    norm_num
  have hκ1 := one_le_expMomentKappa β
  have he1 : 1 ≤ Real.exp (y / 2) := Real.one_le_exp (by positivity)
  rw [hx4]
  rcases le_or_gt y 1 with hy1 | hy1
  · calc y ^ (4 / β) ≤ 1 := Real.rpow_le_one hy hy1 (by positivity)
      _ ≤ expMomentKappa β * 1 := by linarith
      _ ≤ _ := by gcongr
  · have hk : 4 / β ≤ (k : ℝ) := Nat.le_ceil _
    have hfac := Real.pow_div_factorial_le_exp (x := y / 2) (by positivity) k
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    rw [div_le_iff₀ hkf] at hfac
    calc y ^ (4 / β) ≤ y ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hk
      _ = 2 ^ k * (y / 2) ^ k := by
          rw [Real.rpow_natCast, div_pow, mul_div_cancel₀ _ (by positivity)]
      _ ≤ 2 ^ k * (Real.exp (y / 2) * k.factorial) := by gcongr
      _ = (2 ^ k * k.factorial) * Real.exp (y / 2) := by ring
      _ ≤ expMomentKappa β * Real.exp (y / 2) := by
          gcongr
          unfold expMomentKappa
          linarith

/-- The tail of the squared envelope under an exponential moment: for `β > 0` and `M ≥ 0`,
`‖F² 1{|F| > M}‖²_{P,2} ≤ κ_β e^{−M^β/2} P e^{|F|^β}`. -/
theorem eLpNorm_envelopeSqTail_rpow_two_le {μ : Measure 𝒳} {F : 𝒳 → ℝ} (hFm : Measurable F)
    {β : ℝ} (hβ : 0 < β) {M : ℝ} (hM : 0 ≤ M) :
    eLpNorm (envelopeSqTail F M) 2 μ ^ (2 : ℝ) ≤
      ENNReal.ofReal (expMomentKappa β * Real.exp (-(M ^ β / 2))) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (|F x| ^ β)) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_envelopeSqTail hFm M).aestronglyMeasurable, ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat]
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul (by
      have := one_le_expMomentKappa β
      positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hκ := one_le_expMomentKappa β
  unfold envelopeSqTail
  split_ifs with h
  · have h1 := pow_four_le_expMomentKappa_mul_exp hβ (abs_nonneg (F x))
    have hMF : M ^ β ≤ |F x| ^ β := Real.rpow_le_rpow hM h.le hβ.le
    have h4 : |F x| ^ 4 = F x ^ 4 := Even.pow_abs (by decide) _
    rw [Real.rpow_two, abs_pow, sq_abs, ← pow_mul]
    calc F x ^ (2 * 2) = |F x| ^ 4 := by rw [h4]
      _ ≤ expMomentKappa β * Real.exp (|F x| ^ β / 2) := h1
      _ = expMomentKappa β * Real.exp (-(|F x| ^ β / 2)) * Real.exp (|F x| ^ β) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (by linarith)) (by linarith)) (Real.exp_pos _).le
  · simp only [abs_zero, Real.zero_rpow two_ne_zero]
    positivity

/-- The constant of Theorem 2.14.9 under exponential moments:
`C = max(1, (4^{1/β} a + (κ_β e)^{1/2} / (log 2)^{1/β}) / c)`, where `a = ‖F‖_{P,2}`,
`c = ‖F²‖_{P,2}` and `e = P e^{|F|^β}`. -/
noncomputable def expMomentConst (β a c e : ℝ) : ℝ :=
  max 1 ((4 ^ (1 / β) * a + Real.sqrt (expMomentKappa β * e) / Real.log 2 ^ (1 / β)) / c)

/-- **Theorem 2.14.9** (van der Vaart and Wellner 2023, p. 333, proof pp. 334–336), for a
countable class, with an explicit constant. Let `P` be a probability measure, `β > 0`, and `𝓕`
a countable class of measurable functions with measurable envelope `F` (`|f| ≤ F`) such that
`P e^{|F|^β} < ∞` and `‖F‖_{P,2} > 0`, and `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` for every `f ∈ 𝓕`, with
`0 < δ ≤ 1/2`. Then for `n ≥ 1`
`E ‖𝔾ₙ‖_𝓕 ≤ 4 Ψ(δ) (1 + 8 C Ψ(δ (log(1/δ))^{1/β}) ‖F²‖_{P,2} / (δ² √n ‖F‖²_{P,2})) ‖F‖_{P,2}`,
where `Ψ(t) = t + K J(2t, 𝓕 | F)` (`discreteEntropyMajorant`) and
`C = expMomentConst β ‖F‖_{P,2} ‖F²‖_{P,2} (P e^{|F|^β})` depends only on `β`, `P F²`, `P F⁴`
and `P e^{|F|^β}`.

Compared with the book (`P exp(F^{p+ρ}) < ∞` for some `p, ρ > 0`, conclusion with
`J(δ (log(1/δ))^{1/p})`, `δ ∈ (0, 1/2)`): here `β` plays the role of `p + ρ` and the exponent
is `1/β`, which is smaller than the book's `1/p`; since `log(1/δ) ≥ log 2` and `J` is
nondecreasing with `J(C t) ≤ C J(t)` for `C ≥ 1`, the bound with `1/β` implies the book's with a
constant depending also on `p` (this comparison is not formalized). Any `β > 0` is allowed; the
book's `ρ > 0` is not needed. The class is countable instead of `P`-measurable; `P f² < δ² P F²`
is relaxed to `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` and `δ = 1/2` is allowed. The constants are the
library's.

Proof: `lintegral_empiricalSup_le_of_uniformEntropy_truncation` at `M = (4 log(1/δ))^{1/β}`,
where `‖F² 1{|F| > M}‖_{P,2} ≤ δ (κ_β P e^{|F|^β})^{1/2}`
(`eLpNorm_envelopeSqTail_rpow_two_le`), so that the argument `ρ_M(δ)` of `Ψ` is at most
`C δ (log(1/δ))^{1/β}`. -/
theorem lintegral_empiricalSup_le_of_uniformEntropy_exp (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable)
    (hm : ∀ f ∈ 𝓕, Measurable f) (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {β : ℝ} (hβ : 0 < β) (hexp : ∫⁻ x, ENNReal.ofReal (Real.exp (|F x| ^ β)) ∂P ≠ ⊤)
    (hF0 : eLpNorm F 2 P ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * discreteEntropyMajorant 𝓕 F δ *
        (1 + 8 * ENNReal.ofReal (expMomentConst β (eLpNorm F 2 P).toReal
            (eLpNorm (fun z => F z ^ 2) 2 P).toReal
            (∫⁻ x, ENNReal.ofReal (Real.exp (|F x| ^ β)) ∂P).toReal) *
          discreteEntropyMajorant 𝓕 F (δ * Real.log (1 / δ) ^ (1 / β)) *
          eLpNorm (fun z => F z ^ 2) 2 P /
          (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * eLpNorm F 2 P ^ 2)) * eLpNorm F 2 P := by
  set Ψ := discreteEntropyMajorant 𝓕 F with hΨdef
  set A := eLpNorm F 2 P with hAdef
  set c₀ := eLpNorm (fun z => F z ^ 2) 2 P with hc₀def
  set E := ∫⁻ x, ENNReal.ofReal (Real.exp (|F x| ^ β)) ∂P with hEdef
  set κ := expMomentKappa β with hκdef
  have hκ1 : 1 ≤ κ := one_le_expMomentKappa β
  -- `P F⁴ < ∞`
  have hF4lt : eLpNorm F 4 P < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hFm.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := κ)) hexp) ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := pow_four_le_expMomentKappa_mul_exp hβ (abs_nonneg (F x))
    have h2 : Real.exp (|F x| ^ β / 2) ≤ Real.exp (|F x| ^ β) := by
      gcongr
      have := Real.rpow_nonneg (abs_nonneg (F x)) β
      linarith
    calc |F x| ^ (ENNReal.toReal 4) = |F x| ^ 4 := by norm_num
      _ ≤ κ * Real.exp (|F x| ^ β / 2) := h1
      _ ≤ _ := by gcongr
  have hF4 : MemLp F 4 P := (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hF4lt
  have hF2 : MemLp F 2 P := hF4.mono_exponent (by norm_num)
  have hAt : A ≠ ⊤ := hF2.eLpNorm_ne_top
  have hc₀4 : c₀ = eLpNorm F 4 P ^ (2 : ℝ) := by
    have h3 : eLpNorm (fun z => ‖F z‖ ^ (2 : ℝ)) 2 P = c₀ := by
      congr 1
      ext z
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← h3, eLpNorm_norm_rpow F hFm.aestronglyMeasurable two_pos]
    norm_num
  have hc₀t : c₀ ≠ ⊤ := by
    rw [hc₀4]; exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF4.eLpNorm_ne_top
  have hc₀0 : c₀ ≠ 0 := fun h => hF0 (eLpNorm_eq_zero_of_eLpNorm_sq_eq_zero h)
  -- the truncation level
  set L := Real.log (1 / δ) with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by
    rw [le_div_iff₀ hδ]; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 0 < L := lt_of_lt_of_le hlog2 hL2
  set M := (4 * L) ^ (1 / β) with hMdef
  have hM : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  have hMβ : M ^ β = 4 * L := by
    rw [hMdef, ← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hexpM : Real.exp (-(M ^ β / 2)) = δ ^ 2 := by
    rw [hMβ, show -(4 * L / 2) = 2 * Real.log δ by
      rw [hLdef, one_div, Real.log_inv]; ring, ← Real.log_rpow hδ,
      Real.exp_log (Real.rpow_pos_of_pos hδ _), Real.rpow_two]
  have hmain := lintegral_empiricalSup_le_of_uniformEntropy_truncation P hc hm hFm h𝓕F hF4 hF0
    hδ hvar hM hn
  refine hmain.trans ?_
  -- the tail term
  set T := eLpNorm (envelopeSqTail F M) 2 P with hTdef
  have hT2 := eLpNorm_envelopeSqTail_rpow_two_le (μ := P) hFm hβ hM.le
  rw [← hTdef, hexpM] at hT2
  have hT : T ≤ ENNReal.ofReal (δ * Real.sqrt (κ * E.toReal)) := by
    have : T ^ (2 : ℝ) ≤ ENNReal.ofReal (δ * Real.sqrt (κ * E.toReal)) ^ (2 : ℝ) := by
      refine hT2.trans (le_of_eq ?_)
      have hE' : ENNReal.ofReal (κ * δ ^ 2) * E =
          ENNReal.ofReal (κ * δ ^ 2) * ENNReal.ofReal E.toReal := by
        rw [ENNReal.ofReal_toReal hexp]
      rw [hE', ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      congr 1
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    exact (ENNReal.rpow_le_rpow_iff two_pos).1 this
  have hTt : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
  -- the argument of `Ψ`
  set a := A.toReal with hadef
  set c := c₀.toReal with hcdef
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hc : 0 < c := ENNReal.toReal_pos hc₀0 hc₀t
  set u := δ * L ^ (1 / β) with hudef
  have hu : 0 < u := mul_pos hδ (Real.rpow_pos_of_pos hL _)
  set C := expMomentConst β a c E.toReal with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have harg : ((ENNReal.ofReal (M * δ) * A + T) / c₀).toReal ≤ C * u := by
    rw [ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt) hTt,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hadef, ← hcdef,
      div_le_iff₀ hc]
    have hTr : T.toReal ≤ δ * Real.sqrt (κ * E.toReal) :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hT)
    have hML : M = 4 ^ (1 / β) * L ^ (1 / β) := by
      rw [hMdef, Real.mul_rpow (by norm_num) hL.le]
    have hsq : Real.sqrt (κ * E.toReal) ≤
        Real.sqrt (κ * E.toReal) / Real.log 2 ^ (1 / β) * L ^ (1 / β) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hlog2 _)]
      gcongr
    have hCC : (4 ^ (1 / β) * a + Real.sqrt (κ * E.toReal) / Real.log 2 ^ (1 / β)) / c ≤ C :=
      le_max_right _ _
    rw [div_le_iff₀ hc] at hCC
    calc M * δ * a + T.toReal ≤ M * δ * a + δ * Real.sqrt (κ * E.toReal) := by gcongr
      _ ≤ δ * L ^ (1 / β) * (4 ^ (1 / β) * a + Real.sqrt (κ * E.toReal) /
            Real.log 2 ^ (1 / β)) := by
          rw [hML]
          have := mul_le_mul_of_nonneg_left hsq hδ.le
          nlinarith [Real.rpow_nonneg hL.le (1 / β), Real.rpow_nonneg (show (0 : ℝ) ≤ 4 by
            norm_num) (1 / β)]
      _ ≤ u * (C * c) := by rw [hudef]; gcongr
      _ = C * u * c := by ring
  have hΨarg : Ψ (((ENNReal.ofReal (M * δ) * A + T) / c₀).toReal) ≤ ENNReal.ofReal C * Ψ u :=
    (discreteEntropyMajorant_mono 𝓕 F harg).trans (discreteEntropyMajorant_mul_le 𝓕 F hC1 u)
  have hmulc : (8 : ℝ≥0∞) * Ψ (((ENNReal.ofReal (M * δ) * A + T) / c₀).toReal) ≤
      8 * ENNReal.ofReal C * Ψ u := by
    rw [mul_assoc]; gcongr
  gcongr

/-! ### Non-vacuity -/

/-- For a class with at most `N` elements, `J(t, 𝓕 | F) ≤ t ψ₂⁻¹(N)` over measures with
finitely many atoms, since every packing number is at most `N`. -/
theorem discreteUniformEntropyIntegral_le_encard (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (t : ℝ) :
    discreteUniformEntropyIntegral 𝓕 F t ≤
      ENNReal.ofReal t * youngInv (psiExp 2) (𝓕.encard : ℝ≥0∞) := by
  refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
  calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) t, youngInv (psiExp 2) (𝓕.encard : ℝ≥0∞) :=
        lintegral_mono fun _ => youngInv_mono _ (ENat.toENNReal_le.2
          (iSup_le fun _ => iSup_le fun hS => iSup_le fun _ => encard_le_encard hS))
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- `Ψ(t) < ∞` for every `t` when the class is finite. -/
theorem discreteEntropyMajorant_ne_top_of_finite {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : 𝓕.Finite)
    (F : 𝒳 → ℝ) (t : ℝ) : discreteEntropyMajorant 𝓕 F t ≠ ⊤ := by
  unfold discreteEntropyMajorant
  refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ne_top_of_le_ne_top ?_ (discreteUniformEntropyIntegral_le_encard 𝓕 F _))⟩
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [youngInv_psiExp one_le_two (by simpa using h𝓕.encard_lt_top.ne)]
  exact ENNReal.ofReal_ne_top

/-- The hypotheses shared by Theorems 2.14.8 and 2.14.9 (`hc`–`hvar` of
`lintegral_empiricalSup_le_of_uniformEntropy_moment`, `…_truncation` and `…_exp`) hold for the
class `{δ F}` of one rescaled envelope, for any measurable `F ≥ 0` with `‖F‖_{P,2} > 0` and
`0 < δ ≤ 1`, and `Ψ(t) < ∞` for every `t` (`discreteEntropyMajorant_ne_top_of_finite`). The
envelope may be unbounded; the moment hypotheses of the three theorems are then exactly
conditions on `F` (instantiated for `F = 1` in `uniformEntropy_squares_nonvacuous`). -/
theorem rescaledEnvelope_hypotheses (P : Measure 𝒳) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ x, 0 ≤ F x) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ({fun x => δ * F x} : Set (𝒳 → ℝ)).Countable ∧
      (∀ f ∈ ({fun x => δ * F x} : Set (𝒳 → ℝ)), Measurable f) ∧
      (∀ f ∈ ({fun x => δ * F x} : Set (𝒳 → ℝ)), ∀ z, |f z| ≤ F z) ∧
      (∀ f ∈ ({fun x => δ * F x} : Set (𝒳 → ℝ)),
        eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) ∧
      ∀ t, discreteEntropyMajorant ({fun x => δ * F x} : Set (𝒳 → ℝ)) F t ≠ ⊤ := by
  refine ⟨countable_singleton _, ?_, ?_, ?_, discreteEntropyMajorant_ne_top_of_finite
    (finite_singleton _) F⟩
  · rintro _ rfl; exact hFm.const_mul δ
  · rintro _ rfl z
    rw [abs_mul, abs_of_pos hδ0, abs_of_nonneg (hF z)]
    exact mul_le_of_le_one_left (hF z) hδ1
  · rintro _ rfl
    rw [show (fun x => δ * F x) = δ • F from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal hδ0.le]

/-- **Non-vacuity** of Theorems 2.14.8 and 2.14.9
(`lintegral_empiricalSup_le_of_uniformEntropy_moment`,
`lintegral_empiricalSup_le_of_uniformEntropy_truncation` and
`lintegral_empiricalSup_le_of_uniformEntropy_exp`) with finite right sides: for every
probability `P`, `p > 1`, `β > 0` and `0 < δ ≤ 1`, the class `{δ}` with envelope `F = 1`
satisfies all hypotheses of the three theorems (`P |F|^{r₀} < ∞`, `P F⁴ < ∞`,
`P e^{|F|^β} < ∞`, `‖F‖_{P,2} > 0`; the exponential form also needs `δ ≤ 1/2`), and
`Ψ(t) < ∞` for every `t`. More general instances, with unbounded envelopes, are given by
`rescaledEnvelope_hypotheses`; an infinite class is in
`EmpiricalProcess.Maximal.UniformEntropySquaresExamples`. -/
theorem uniformEntropy_squares_nonvacuous (P : Measure 𝒳) [IsProbabilityMeasure P] {p β δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ({fun _ => δ * 1} : Set (𝒳 → ℝ)).Countable ∧
      (∀ f ∈ ({fun _ => δ * 1} : Set (𝒳 → ℝ)), Measurable f) ∧
      (∀ f ∈ ({fun _ => δ * 1} : Set (𝒳 → ℝ)), ∀ z, |f z| ≤ (fun _ : 𝒳 => (1 : ℝ)) z) ∧
      (∀ f ∈ ({fun _ => δ * 1} : Set (𝒳 → ℝ)),
        eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P) ∧
      MemLp (fun _ : 𝒳 => (1 : ℝ)) (ENNReal.ofReal ((4 * p - 2) / (p - 1))) P ∧
      MemLp (fun _ : 𝒳 => (1 : ℝ)) 4 P ∧
      ∫⁻ x, ENNReal.ofReal (Real.exp (|(fun _ : 𝒳 => (1 : ℝ)) x| ^ β)) ∂P ≠ ⊤ ∧
      eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P ≠ 0 ∧
      ∀ t, discreteEntropyMajorant ({fun _ => δ * 1} : Set (𝒳 → ℝ)) (fun _ => 1) t ≠ ⊤ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := rescaledEnvelope_hypotheses P (F := fun _ : 𝒳 => (1 : ℝ))
    measurable_const (fun _ => zero_le_one) hδ0 hδ1
  have hP : P ≠ 0 := IsProbabilityMeasure.ne_zero P
  refine ⟨h1, h2, h3, h4, memLp_const _, memLp_const _, ?_, ?_, h5⟩
  · simp
  · rw [eLpNorm_const _ two_ne_zero hP]
    simp

end EmpiricalProcess
