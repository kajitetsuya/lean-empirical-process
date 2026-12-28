/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.ULLN
import EmpiricalProcess.Maximal.Moments

/-!
# The uniform-entropy maximal inequality

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.1,
Theorem 2.14.1 (pp. 330–331): the moment bound for `‖𝔾ₙ‖_𝓕` by the uniform entropy integral
`J(δ, 𝓕 | F, L₂) = sup_Q ∫₀^δ √(1 + log N(ε ‖F‖_{Q,2}, 𝓕, L₂(Q))) dε`.

## Main results

* `lintegral_symmetrizedSup_le_sampleEntropy`: the conditional step at a fixed sample:
  `√n E_ε ‖ℙₙ°‖_𝓕 ≤ σₙ + K ‖F‖ₙ J_X(2θₙ)`, `σₙ = sup_f ‖f‖ₙ`, `θₙ = σₙ/‖F‖ₙ`.
* `lintegral_empiricalSup_le_sampleEntropy`: Theorem 2.14.1, left inequality, `p = 1`:
  `E ‖𝔾ₙ‖_𝓕 ≤ 2 E(σₙ + K ‖F‖ₙ J_X(2θₙ))`.
* `lintegral_empiricalSup_le_uniformEntropy`: Theorem 2.14.1 with `θ = 1`, `p = 1`:
  `E ‖𝔾ₙ‖_𝓕 ≤ 2 (1 + K J(2, 𝓕 | F)) ‖F‖_{P,2}`.
* `rpow_lintegral_empProcSup_le_uniformEntropy`: an `L_p` form for `p ≥ 1`,
  `‖‖𝔾ₙ‖_𝓕‖_{P,p} ≤ 2^{1/p}·6·(32·3^p (1 + K J(2)) ‖F‖_{P,2} + 2 n^{1/p−1/2} ‖F‖_{P,p})`,
  through Theorem 2.14.23 (`lintegral_empProcSup_rpow_le`);
  `rpow_lintegral_empProcSup_le_uniformEntropy_of_le_two`: for `1 ≤ p ≤ 2`, a bound by
  `‖F‖_{P,2}` alone, uniform in `n` (the book's `‖F‖_{P,2∨p}`).
* `uniformEntropyIntegral_lt_top_of_vcSubgraph`: non-vacuity, `J(θ, 𝓕 | F) < ∞` for
  VC-subgraph classes with a measurable envelope `F ≥ 0`.

`K = rademacherConst` is a single universal constant (chosen from the library's Corollary 2.2.9
for the Rademacher process, `exists_lintegral_rademacher_sup_le`); it does not depend on the
sample space, the class, `P` or `n`, and its value is not computed.

## Proof

As in the book: symmetrization (Lemma 2.3.1, `outerLIntegral_empiricalSup_le`), and at a fixed
sample `X` the Rademacher process `∑ εᵢ aᵢ` over the sample vectors `a = (f(Xᵢ)/√n)ᵢ` is
sub-Gaussian for the Euclidean distance, which is the `L₂(ℙₙ)` distance (Hoeffding); the
maximal inequality bounds it by the covering integral up to the diameter `2σₙ`, the change of
variables `ε = u ‖F‖ₙ` (`setLIntegral_Ioc_mul_left`) standardizes it, and
`E ‖F‖ₙ ≤ ‖F‖_{P,2}` (Jensen, `lintegral_eLpNorm_empiricalMeasure_le`) integrates it.

## Conventions and deviations (the library's own)

* **Entropy integral.** `sampleEntropyIntegral 𝓕 F X δ = ∫₀^δ ψ₂⁻¹(D(u ‖F‖ₙ, 𝓕, L₂(ℙₙ))) du`
  uses packing numbers `D` and `ψ₂⁻¹(m) = √(log(1 + m))` in place of covering numbers `N` and
  `√(1 + log N)`; `uniformEntropyIntegral` takes the supremum over empirical measures `ℙₙ` of
  samples of every size with `‖F‖ₙ > 0` (empirical measures are discrete probability measures
  with rational weights, a subfamily of the book's discrete `Q`; over finitely discrete `Q` the
  supremum is the same, `finitelyDiscreteUniformEntropyIntegral_eq` in
  `EmpiricalProcess.Donsker.UniformEntropyDiscrete`, and so is it over all discrete `Q`,
  `countablyDiscreteUniformEntropyIntegral_eq` in
  `EmpiricalProcess.Donsker.UniformEntropyCountablyDiscrete`). Since
  `N(ε) ≤ D(ε) ≤ N(ε/2)` and `√(log(1 + m)) ≤ √(1 + log m)` for `m ≥ 1`, the library's
  `J(δ)` is at most `2 J_book(δ/2)`; the bounds here therefore imply the book's form (this
  comparison is not formalized).
* **Upper limits.** The chaining runs to the diameter `2σₙ` of the sample vectors (the book: the
  radius `σₙ` of `𝓕 ∪ {0}`), so `J(2θₙ)` and `J(2)` appear in place of `J(θₙ)` and `J(1)`; by
  the previous comparison `J_lib(2θ) ≤ 2 J_book(θ)` (not formalized either). The base-point term
  `σₙ` is kept separate (the book absorbs it, since its integrand is `≥ 1`).
* **Measurability.** The class is countable, so all suprema are measurable and outer
  expectations are expectations; the book's `P`-measurable classes are not covered.
* `‖𝔾ₙ‖_𝓕` is written `√n ‖ℙₙ − P‖_𝓕` (`ENNReal.ofReal √n * empiricalSup P 𝓕 n`) on
  `(𝒳ⁿ, Pⁿ)`, and `empProcSup` along an i.i.d. sequence in the `L_p` form.

## Not formalized

* Not in this file: the left inequality of Theorem 2.14.1 for every `p ≥ 1`,
  `‖‖𝔾ₙ‖_𝓕‖_{P,p} ≲ ‖J(θₙ) ‖F‖ₙ‖_{P,p}`, is `lintegral_rpow_empiricalSup_le_sampleEntropy`
  (`EmpiricalProcess.Maximal.UniformEntropyLp`), through the conditional `ψ₂` chaining bound
  and `L_p` symmetrization; the `L_p` form above takes a different route.
* `P`-measurable (non-countable) classes; the comparison of the library's entropy integral with
  the book's covering-number form; the remark of §2.14.1 (p. 330) that
  `J(δ, 𝓕, L₂) = O(δ √log(1/δ))` for VC classes (only finiteness is proved here).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

/-! ### A change of variables -/

/-- `∫_{(0, c b]} h(ε) dε = c ∫_{(0, b]} h(c u) du` for `c > 0`, for any `h : ℝ → [0, ∞]`. -/
theorem setLIntegral_Ioc_mul_left {c : ℝ} (hc : 0 < c) (b : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ ε in Ioc (0 : ℝ) (c * b), h ε = ENNReal.ofReal c * ∫⁻ u in Ioc (0 : ℝ) b, h (c * u) := by
  have hmap := Real.smul_map_volume_mul_left hc.ne'
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  conv_lhs => rw [← hmap]
  rw [lintegral_smul_measure, abs_of_pos hc, smul_eq_mul]
  congr 1
  have he : Measure.map (c * ·) (volume : Measure ℝ) =
      Measure.map (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv volume := rfl
  rw [he, lintegral_map_equiv]
  refine lintegral_congr fun u => ?_
  have hmem : c * u ∈ Ioc (0 : ℝ) (c * b) ↔ u ∈ Ioc (0 : ℝ) b := by
    simp only [mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 hc.le, le_of_mul_le_mul_left h2 hc⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos hc h1, mul_le_mul_of_nonneg_left h2 hc.le⟩
  change (Ioc (0 : ℝ) (c * b)).indicator h (c * u) = (Ioc (0 : ℝ) b).indicator _ u
  by_cases hu : u ∈ Ioc (0 : ℝ) b
  · rw [indicator_of_mem (hmem.2 hu), indicator_of_mem hu]
  · rw [indicator_of_notMem (fun h' => hu (hmem.1 h')), indicator_of_notMem hu]

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Entropy integrals -/

/-- The entropy integral of `𝓕` at the sample `y`, standardized by the envelope `F`:
`J_y(δ) = ∫₀^δ ψ₂⁻¹(D(u ‖F‖_{ℙₙ,2}, 𝓕, L₂(ℙₙ))) du`, with `ψ₂(x) = e^{x²} − 1` and `D` the
packing number. This is the integral in the definition of `J(δ, 𝓕 | F, L₂)` (p. 330) for the
discrete measure `Q = ℙₙ`, in the library's packing / `ψ₂⁻¹` form (see the module docstring). -/
noncomputable def sampleEntropyIntegral (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {n : ℕ}
    (y : Fin n → 𝒳) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2)
    (lpPackingNumber 2 (empiricalMeasure y)
      ((u * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) 𝓕)

/-- The uniform entropy integral `J(δ, 𝓕 | F, L₂)` (van der Vaart and Wellner 2023, p. 330), in
the library's form: the supremum of `sampleEntropyIntegral` over all samples `y` (of every size)
with `‖F‖_{ℙₙ,2} > 0`, i.e. over the empirical measures, a subfamily of the book's discrete
probability measures `Q` with `‖F‖_{Q,2} > 0`. Over finitely discrete `Q`, and over all
discrete `Q` as in the book, the supremum is the same for a measurable envelope
(`finitelyDiscreteUniformEntropyIntegral_eq`, `countablyDiscreteUniformEntropyIntegral_eq`), so
this is the book's `J` up to the packing / covering constants. -/
noncomputable def uniformEntropyIntegral (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (y : Fin n → 𝒳) (_ : eLpNorm F 2 (empiricalMeasure y) ≠ 0),
    sampleEntropyIntegral 𝓕 F y δ

theorem sampleEntropyIntegral_mono (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {n : ℕ} (y : Fin n → 𝒳)
    {δ δ' : ℝ} (h : δ ≤ δ') :
    sampleEntropyIntegral 𝓕 F y δ ≤ sampleEntropyIntegral 𝓕 F y δ' :=
  lintegral_mono_set (Ioc_subset_Ioc_right h)

theorem sampleEntropyIntegral_le_uniform (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {n : ℕ}
    (y : Fin n → 𝒳) (hy : eLpNorm F 2 (empiricalMeasure y) ≠ 0) (δ : ℝ) :
    sampleEntropyIntegral 𝓕 F y δ ≤ uniformEntropyIntegral 𝓕 F δ :=
  le_iSup_of_le n (le_iSup_of_le y (le_iSup_of_le hy le_rfl))

/-! ### The conditional bound at a fixed sample -/

/-- The universal constant `K` of the library's Corollary 2.2.9 for the Rademacher process with
a base point (`exists_lintegral_rademacher_sup_le`): for every `n`, `A ⊆ ℝⁿ`, `θ > 0` with
`diam A ≤ θ` and `a₀ ∈ A`, `E sup_{a ∈ A} |∑ εᵢ aᵢ| ≤ ‖a₀‖ + K ∫₀^θ ψ₂⁻¹(D(ε, A)) dε`. It does
not depend on anything (not on the sample space, the class or `n`); its value is not computed. -/
noncomputable def rademacherConst : ℝ≥0 := Classical.choose exists_lintegral_rademacher_sup_le

theorem rademacherConst_spec :
    ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ≥0), 0 < θ →
      Metric.ediam A ≤ θ → ∀ a₀ ∈ A,
      ∫⁻ e, ⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ ∂(rademacherMeasure n) ≤
        ‖a₀‖ₑ + rademacherConst * coveringIntegral (psiExp 2) A θ :=
  Classical.choose_spec exists_lintegral_rademacher_sup_le

omit [MeasurableSpace 𝒳] in
/-- Rescaling the symmetrized empirical process to sample vectors:
`√n ‖ℙₙ°‖_𝓕 ≤ sup_{a ∈ A} |∑ εᵢ aᵢ|` with `A = {(f(yᵢ)/√n)ᵢ : f ∈ 𝓕}`. -/
theorem ofReal_sqrt_mul_symmetrizedSup_le_image {n : ℕ} (hn : 0 < n) (𝓕 : Set (𝒳 → ℝ))
    (y : Fin n → 𝒳) (e : Fin n → Bool) :
    ENNReal.ofReal (Real.sqrt n) * symmetrizedSup 𝓕 n (y, e) ≤
      ⨆ a ∈ evalVec y '' 𝓕, ‖∑ i, boolSign (e i) * a i‖ₑ := by
  rw [symmetrizedSup, ENNReal.mul_iSup]
  refine iSup_le fun f => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hf => ?_
  refine le_iSup₂_of_le (evalVec y f) (mem_image_of_mem _ hf) (le_of_eq ?_)
  rw [← Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← eNorm_mul]
  congr 1
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  simp only [evalVec_apply, Finset.mul_sum]
  have hinv : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by rw [← mul_inv, hsq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hinv]
  field_simp

/-- The empirical `L₂` norm of a real function is finite. -/
theorem eLpNorm_empiricalMeasure_ne_top {n : ℕ} (y : Fin n → 𝒳) {F : 𝒳 → ℝ}
    (hF : Measurable F) : eLpNorm F 2 (empiricalMeasure y) ≠ ⊤ :=
  ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
    (integrable_empiricalMeasure y (hF.pow_const 2))).eLpNorm_ne_top

/-- The empirical `L₂` norm through the sample: `‖F‖_{ℙₙ,2} = (n⁻¹ ∑ |F(yᵢ)|²)^{1/2}`. -/
theorem eLpNorm_empiricalMeasure_eq {n : ℕ} (y : Fin n → 𝒳) {F : 𝒳 → ℝ} (hF : Measurable F) :
    eLpNorm F 2 (empiricalMeasure y) =
      ((n : ℝ≥0∞)⁻¹ * ∑ i, ‖F (y i)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hF.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_empiricalMeasure y (hF.eNorm.pow_const _)]

/-- Jensen's inequality for the empirical envelope norm: `E ‖F‖_{ℙₙ,2} ≤ ‖F‖_{P,2}`. -/
theorem lintegral_eLpNorm_empiricalMeasure_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : 𝒳 → ℝ} (hF : Measurable F) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ∂(Measure.pi fun _ : Fin n => P) ≤
      eLpNorm F 2 P := by
  set q : 𝒳 → ℝ≥0∞ := fun z => ‖F z‖ₑ ^ (2 : ℝ)
  have hq : Measurable q := hF.eNorm.pow_const _
  set g : (Fin n → 𝒳) → ℝ≥0∞ := fun y => (n : ℝ≥0∞)⁻¹ * ∑ i, q (y i)
  have hg : Measurable g :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => hq.comp (measurable_pi_apply i))
  have hgs : Measurable fun y => g y ^ (1 / 2 : ℝ) := hg.pow_const _
  simp_rw [eLpNorm_empiricalMeasure_eq _ hF]
  have hJ := (isNondecConvex_rpow (p := 2) one_le_two).map_lintegral_le
    (ν := Measure.pi fun _ : Fin n => P) hgs
  have hsq : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = t := fun t => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [hsq] at hJ
  rw [lintegral_pi_mean P hq hn] at hJ
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hF.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  calc ∫⁻ y, g y ^ (1 / 2 : ℝ) ∂(Measure.pi fun _ : Fin n => P)
      = ((∫⁻ y, g y ^ (1 / 2 : ℝ) ∂(Measure.pi fun _ : Fin n => P)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ (∫⁻ z, q z ∂P) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hJ (by norm_num)

/-- **The conditional step of Theorem 2.14.1** (van der Vaart and Wellner 2023, p. 330–331),
with the universal constant `K = rademacherConst`: at every sample `y` of size `n ≥ 1`, for
every class `𝓕` of measurable functions with measurable envelope `F` (`|f| ≤ F`),
`√n E_ε ‖ℙₙ°‖_𝓕 ≤ σₙ + K ‖F‖ₙ J_y(2 θₙ)`,
where `‖·‖ₙ` is the `L₂(ℙₙ)` seminorm, `σₙ = sup_{f ∈ 𝓕} ‖f‖ₙ`, `θₙ = σₙ / ‖F‖ₙ` and `J_y` is
`sampleEntropyIntegral` (the book's `J(θₙ, 𝓕 | F, L₂)` for `Q = ℙₙ` before the supremum over
`Q`). The proof is the book's: Hoeffding's inequality makes the Rademacher process
sub-Gaussian for `‖·‖ₙ`, the maximal inequality (Corollary 2.2.9, here
`exists_lintegral_rademacher_sup_le`) bounds it by its covering integral up to the diameter
`2σₙ`, and the change of variables `ε = u ‖F‖ₙ` standardizes the integral. The book's upper limit
`θₙ` (radius of `𝓕 ∪ {0}`) is replaced by the diameter bound `2θₙ`, and the base-point term
`σₙ` is kept separate (the book absorbs it, as `J(θ) ≥ θ` for its integrand `√(1 + log N)`). -/
theorem lintegral_symmetrizedSup_le_sampleEntropy :
    ∀ {n : ℕ}, 0 < n → ∀ (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ} (y : Fin n → 𝒳),
      Measurable F → (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) →
      ENNReal.ofReal (Real.sqrt n) *
          ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ∂(rademacherMeasure n) ≤
        (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
          rademacherConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
            (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
              eLpNorm F 2 (empiricalMeasure y)).toReal)) := by
  intro n hn 𝓕 F y hFm h𝓕m h𝓕F
  have hK := rademacherConst_spec
  set K : ℝ≥0 := rademacherConst
  set Q := empiricalMeasure y
  set σ := ⨆ f ∈ 𝓕, eLpNorm f 2 Q
  set c := eLpNorm F 2 Q
  set A := evalVec y '' 𝓕
  have hfc : ∀ f ∈ 𝓕, eLpNorm f 2 Q ≤ c := fun f hf =>
    eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact h𝓕F f hf z
  have hσc : σ ≤ c := iSup₂_le hfc
  have hct : c ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hσt : σ ≠ ⊤ := ne_top_of_le_ne_top hct hσc
  have hnorm : ∀ a ∈ A, ‖a‖ₑ ≤ σ := by
    rintro _ ⟨f, hf, rfl⟩
    rw [enorm_evalVec y (h𝓕m f hf)]
    exact le_iSup₂ (f := fun f (_ : f ∈ 𝓕) => eLpNorm f 2 Q) f hf
  have hstep : ENNReal.ofReal (Real.sqrt n) *
      ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ∂(rademacherMeasure n) ≤
      ∫⁻ e, ⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ ∂(rademacherMeasure n) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun e => ofReal_sqrt_mul_symmetrizedSup_le_image hn 𝓕 y e
  refine hstep.trans ?_
  by_cases hσ0 : σ = 0
  · have h0 : ∀ e : Fin n → Bool, (⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ) = 0 := fun e => by
      refine le_antisymm (iSup₂_le fun a ha => ?_) bot_le
      have : a = 0 := eNorm_eq_zero.1 (le_antisymm ((hnorm a ha).trans hσ0.le) bot_le)
      simp [this]
    simp [h0]
  -- the main case
  have hσpos : 0 < σ.toReal := ENNReal.toReal_pos hσ0 hσt
  have hc0 : c ≠ 0 := fun h => hσ0 (le_antisymm (h ▸ hσc) bot_le)
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  obtain ⟨f₀, hf₀⟩ : 𝓕.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hσ0 (by simp [σ, h])
  set θ : ℝ≥0 := (2 * σ.toReal).toNNReal
  have hθ : 0 < θ := Real.toNNReal_pos.2 (by positivity)
  have hθσ : (θ : ℝ≥0∞) = 2 * σ := by
    change ENNReal.ofReal (2 * σ.toReal) = 2 * σ
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hσt]
    simp
  have hdiam : ediam A ≤ θ := by
    refine ediam_le fun a ha b hb => ?_
    calc edist a b ≤ edist a 0 + edist 0 b := edist_triangle _ _ _
      _ = ‖a‖ₑ + ‖b‖ₑ := by rw [edist_zero_right, edist_zero_left]; rfl
      _ ≤ σ + σ := add_le_add (hnorm a ha) (hnorm b hb)
      _ = θ := by rw [hθσ, two_mul]
  have h := hK n A θ hθ hdiam (evalVec y f₀) (mem_image_of_mem _ hf₀)
  refine h.trans (add_le_add (hnorm _ (mem_image_of_mem _ hf₀)) ?_)
  gcongr
  -- the change of variables
  have hθreal : ((θ : ℝ≥0) : ℝ) = c.toReal * (2 * (σ / c).toReal) := by
    rw [Real.coe_toNNReal _ (by positivity), ENNReal.toReal_div]
    field_simp
  unfold coveringIntegral
  rw [hθreal, setLIntegral_Ioc_mul_left hcpos, ENNReal.ofReal_toReal hct]
  unfold sampleEntropyIntegral
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun u => youngInv_mono _
    (ENat.toENNReal_le.2 ?_)) bot_le
  rw [mul_comm u]
  exact packingNumber_image_evalVec_le y h𝓕m _

theorem measurable_eLpNorm_empiricalMeasure {F : 𝒳 → ℝ} (hF : Measurable F) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => eLpNorm F 2 (empiricalMeasure y) := by
  simp_rw [eLpNorm_empiricalMeasure_eq _ hF]
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (hF.eNorm.pow_const _).comp (measurable_pi_apply i))).pow_const _

/-! ### Theorem 2.14.1 -/

/-- Symmetrization and Fubini for a countable class (Lemma 2.3.1, p. 172, as used in the proof of
Theorem 2.14.1, p. 330): `E ‖𝔾ₙ‖_𝓕 ≤ 2 E_X (√n E_ε ‖ℙₙ°‖_𝓕)`. -/
theorem lintegral_sqrt_mul_empiricalSup_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕c : 𝓕.Countable) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt n) *
        ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ∂(rademacherMeasure n)
          ∂(Measure.pi fun _ : Fin n => P) := by
  set Pn := Measure.pi fun _ : Fin n => P
  have hSm := measurable_symmetrizedSup h𝓕c h𝓕m n
  have hSm' : Measurable fun y => ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ∂(rademacherMeasure n) :=
    hSm.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _ hSm']
  calc ENNReal.ofReal (Real.sqrt n) * ∫⁻ y, empiricalSup P 𝓕 n y ∂Pn
      ≤ ENNReal.ofReal (Real.sqrt n) * outerLIntegral Pn (empiricalSup P 𝓕 n) := by
        gcongr; exact lintegral_le_outerLIntegral _ _
    _ ≤ ENNReal.ofReal (Real.sqrt n) *
          (2 * outerLIntegral (Pn.prod (rademacherMeasure n)) (symmetrizedSup 𝓕 n)) := by
        gcongr; exact outerLIntegral_empiricalSup_le P h𝓕m h𝓕i n
    _ = _ := by
        rw [outerLIntegral_of_measurable hSm, lintegral_prod _ hSm.aemeasurable]
        ring

/-- **Theorem 2.14.1**, left inequality for `p = 1` (van der Vaart and Wellner 2023, p. 330), in
the library's sample form, for a countable class, with the universal constant
`K = rademacherConst`: for every probability `P`, every countable class `𝓕` of measurable
`P`-integrable functions with measurable envelope `F` and every `n ≥ 1`,
`E ‖𝔾ₙ‖_𝓕 ≤ 2 E (σₙ + K ‖F‖ₙ J_X(2 θₙ))`,
with `σₙ = sup_f ‖f‖ₙ`, `θₙ = σₙ / ‖F‖ₙ`, and `J_X` the entropy integral at the sample
(`sampleEntropyIntegral`). Since `J_X ≤ J(·, 𝓕 | F, L₂)` (`uniformEntropyIntegral`), this
contains the book's `E*‖𝔾ₙ‖_𝓕 ≲ E* J(θₙ, 𝓕 | F, L₂) ‖F‖ₙ` up to the replacement of `θₙ` by
`2θₙ` and the separate term `σₙ = θₙ ‖F‖ₙ` (see `lintegral_symmetrizedSup_le_sampleEntropy`).
`√n ‖ℙₙ − P‖_𝓕` is `‖𝔾ₙ‖_𝓕`. The right-hand integrand need not be measurable, so its `∫⁻` is the
lower integral (at most the outer expectation `E*`). -/
theorem lintegral_empiricalSup_le_sampleEntropy :
    ∀ (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ},
      𝓕.Countable → (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, Integrable f P) → Measurable F →
      (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) → ∀ {n : ℕ}, 0 < n →
      ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
          ∂(Measure.pi fun _ : Fin n => P) ≤
        2 * ∫⁻ y, ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
          rademacherConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
            (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
              eLpNorm F 2 (empiricalMeasure y)).toReal))) ∂(Measure.pi fun _ : Fin n => P) := by
  intro P _ 𝓕 F h𝓕c h𝓕m h𝓕i hFm h𝓕F n hn
  have hK := @lintegral_symmetrizedSup_le_sampleEntropy 𝒳 _
  refine (lintegral_sqrt_mul_empiricalSup_le P h𝓕c h𝓕m h𝓕i n).trans ?_
  gcongr with y
  exact hK hn 𝓕 y hFm h𝓕m h𝓕F

/-- **Theorem 2.14.1** with `θ = 1` (van der Vaart and Wellner 2023, p. 330, the far right
inequality for `p = 1`, in the form `E*‖𝔾ₙ‖_𝓕 ≲ J(1, 𝓕 | F, L₂) ‖F‖_{P,2}`), for a countable
class, with the library's uniform entropy integral and the universal constant
`K = rademacherConst`: for every probability `P`, every countable class `𝓕` of measurable
functions with a measurable envelope `F` (`|f| ≤ F`) and every `n ≥ 1`,
`E ‖𝔾ₙ‖_𝓕 ≤ 2 (1 + K J(2, 𝓕 | F)) ‖F‖_{P,2}`.
No integrability is assumed: if `‖F‖_{P,2} = ∞` the bound is trivial, and otherwise every
`f ∈ 𝓕` is integrable. The upper limit `2` (the diameter of `𝓕` in units of `‖F‖ₙ`) replaces
the book's `1`; for the library's integrand, which is nonincreasing in `u`,
`J(2) ≤ 2 J(1)`. -/
theorem lintegral_empiricalSup_le_uniformEntropy :
    ∀ (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ},
      𝓕.Countable → (∀ f ∈ 𝓕, Measurable f) → Measurable F →
      (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) → ∀ {n : ℕ}, 0 < n →
      ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
          ∂(Measure.pi fun _ : Fin n => P) ≤
        2 * (1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) * eLpNorm F 2 P := by
  intro P _ 𝓕 F h𝓕c h𝓕m hFm h𝓕F n hn
  have hK := lintegral_empiricalSup_le_sampleEntropy (𝒳 := 𝒳)
  set K : ℝ≥0 := rademacherConst
  set J := uniformEntropyIntegral 𝓕 F 2
  by_cases hFt : eLpNorm F 2 P = ⊤
  · rw [hFt, ENNReal.mul_top (by positivity)]
    exact le_top
  have hF1 : Integrable F P :=
    (show MemLp F 2 P from (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_top_iff_ne_top.2 hFt)).integrable
      one_le_two
  have h𝓕i : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hF1.mono' (h𝓕m f hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h𝓕F f hf z)
  refine (hK P h𝓕c h𝓕m h𝓕i hFm h𝓕F hn).trans ?_
  have hpt : ∀ y : Fin n → 𝒳, ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
      K * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
        (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
          eLpNorm F 2 (empiricalMeasure y)).toReal))) ≤
      (1 + K * J) * eLpNorm F 2 (empiricalMeasure y) := by
    intro y
    set σ := ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)
    set c := eLpNorm F 2 (empiricalMeasure y)
    have hσc : σ ≤ c := iSup₂_le fun f hf =>
      eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun z => by
        rw [Real.norm_eq_abs]; exact h𝓕F f hf z
    by_cases hc0 : c = 0
    · have hσ0 : σ = 0 := le_antisymm (hc0 ▸ hσc) bot_le
      simp [hσ0, hc0]
    have hθ : (σ / c).toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      rw [ENNReal.ofReal_one]
      exact ENNReal.div_le_of_le_mul (by rwa [one_mul])
    have hJy : sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal) ≤ J :=
      (sampleEntropyIntegral_mono 𝓕 F y (by linarith)).trans
        (sampleEntropyIntegral_le_uniform 𝓕 F y hc0 2)
    calc σ + K * (c * sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal))
        ≤ c + K * (c * J) := by gcongr
      _ = (1 + K * J) * c := by ring
  calc 2 * ∫⁻ y, ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
        K * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
          (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
            eLpNorm F 2 (empiricalMeasure y)).toReal))) ∂(Measure.pi fun _ : Fin n => P)
      ≤ 2 * ∫⁻ y, (1 + K * J) * eLpNorm F 2 (empiricalMeasure y)
          ∂(Measure.pi fun _ : Fin n => P) := by gcongr with y; exact hpt y
    _ = 2 * ((1 + K * J) * ∫⁻ y, eLpNorm F 2 (empiricalMeasure y)
          ∂(Measure.pi fun _ : Fin n => P)) := by
        rw [lintegral_const_mul _ (measurable_eLpNorm_empiricalMeasure hFm n)]
    _ ≤ 2 * ((1 + K * J) * eLpNorm F 2 P) := by
        gcongr; exact lintegral_eLpNorm_empiricalMeasure_le P hFm hn
    _ = _ := by ring

/-! ### The `L_p` version -/

/-- `‖𝔾ₙ‖_𝓕 = √n ‖ℙₙ − P‖_𝓕` (for `n ≥ 1`). -/
theorem empProcSup_eq_ofReal_sqrt_mul_empiricalSup_of_pos (P : Measure 𝒳)
    (𝓕 : Set (𝒳 → ℝ)) {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) :
    empProcSup P 𝓕 y = ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y := by
  simp only [empProcSup, empiricalSup, ENNReal.mul_iSup]
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsn : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    have h := Real.mul_self_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    set r := Real.sqrt n
    rw [← h, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hs.le, ← abs_of_pos hs, ← abs_mul,
    ← mul_assoc, hsn, empProc]

/-- **Theorem 2.14.1**, `L_p` form (van der Vaart and Wellner 2023, p. 330, right inequality,
`‖‖𝔾ₙ‖*_𝓕‖_{P,p} ≲ J(1, 𝓕 | F, L₂) ‖F‖_{P,2∨p}`), for a countable class and every `p ≥ 1`, with
the library's constants (`K = rademacherConst`): for an i.i.d. sequence `X` with law
`P`, a countable class `𝓕` of measurable functions with measurable envelope `F`, `n ≥ 1` and
`p ≥ 1`,
`‖‖𝔾ₙ‖_𝓕‖_{P,p} ≤ 2^{1/p} · 6 · (32 · 3^p (1 + K J(2, 𝓕 | F)) ‖F‖_{P,2} + 2 n^{1/p−1/2} ‖F‖_{P,p})`.
For `p ≥ 2` the right side is at most a constant (depending on `p`) times
`(1 + J(2, 𝓕 | F)) ‖F‖_{P,p}`, the book's bound. The route differs from the book's (which bounds
the conditional `ψ₂` norm of the symmetrized process and integrates its `p`-th power): here the
`L₁` bound `lintegral_empiricalSup_le_uniformEntropy` is combined with the library's
Theorem 2.14.23 (`lintegral_empProcSup_rpow_le`, via Hoffmann-Jørgensen's inequality). The book's
left inequality `‖‖𝔾ₙ‖_𝓕‖_{P,p} ≲ ‖J(θₙ) ‖F‖ₙ‖_{P,p}` for `p ≥ 1` is
`lintegral_rpow_empiricalSup_le_sampleEntropy` (`EmpiricalProcess.Maximal.UniformEntropyLp`). -/
theorem rpow_lintegral_empProcSup_le_uniformEntropy :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}, (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, μ.map (X i) = P) → ∀ {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ},
      𝓕.Countable → (∀ f ∈ 𝓕, Measurable f) → Measurable F →
      (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) → ∀ {n : ℕ}, 0 < n → ∀ {p : ℝ}, 1 ≤ p →
      (∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => X i ω) ^ p ∂μ) ^ p⁻¹ ≤
        2 ^ p⁻¹ * 6 * (3 ^ p * 16 * (2 * (1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) *
          eLpNorm F 2 P) + 2 * ENNReal.ofReal ((n : ℝ) ^ (p⁻¹ - 1 / 2)) *
            (∫⁻ x, ‖F x‖ₑ ^ p ∂P) ^ p⁻¹) := by
  intro Ω _ μ _ X P hX hind hlaw 𝓕 F hc hm hFm hFenv n hn p hp
  have hK := lintegral_empiricalSup_le_uniformEntropy (𝒳 := 𝒳)
  have : IsProbabilityMeasure P := by rw [← hlaw 0]; infer_instance
  refine (lintegral_empProcSup_rpow_le hX hind hlaw hc hm hFm hFenv hn hp).trans ?_
  gcongr
  have hmeas := measurable_empProcSup (P := P) hc hm n
  calc ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => X i ω) ∂μ
      = ∫⁻ y, empProcSup P 𝓕 y ∂(Measure.pi fun _ : Fin n => P) := by
        rw [← map_sample_eq_pi hX hind hlaw n, lintegral_map hmeas
          (measurable_pi_iff.2 fun i => hX i)]
    _ = ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓕 n y
          ∂(Measure.pi fun _ : Fin n => P) := by
        simp_rw [empProcSup_eq_ofReal_sqrt_mul_empiricalSup_of_pos P 𝓕 hn]
    _ ≤ _ := hK P hc hm hFm hFenv hn

/-- Lyapunov's inequality in `[0, ∞]` for a probability measure: `‖Y‖_p ≤ ‖Y‖_2` for
`0 < p ≤ 2`. -/
theorem rpow_lintegral_rpow_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ≥0∞} (hY : Measurable Y) {p : ℝ} (hp0 : 0 < p)
    (hp2 : p ≤ 2) :
    (∫⁻ ω, Y ω ^ p ∂μ) ^ p⁻¹ ≤ (∫⁻ ω, Y ω ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ := by
  have hq : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
  have hJ := (isNondecConvex_rpow hq).map_lintegral_le (ν := μ) (hY.pow_const p)
  have h2 : ∀ ω, (Y ω ^ p) ^ (2 / p) = Y ω ^ (2 : ℝ) := fun ω => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  simp only [h2] at hJ
  calc (∫⁻ ω, Y ω ^ p ∂μ) ^ p⁻¹ = ((∫⁻ ω, Y ω ^ p ∂μ) ^ (2 / p)) ^ (2 : ℝ)⁻¹ := by
        rw [← ENNReal.rpow_mul]; congr 1; field_simp
    _ ≤ _ := ENNReal.rpow_le_rpow hJ (by norm_num)

/-- **Theorem 2.14.1**, `L_p` form for `1 ≤ p ≤ 2` (van der Vaart and Wellner 2023, p. 330,
right inequality `‖‖𝔾ₙ‖_𝓕‖_{P,p} ≲ J(1, 𝓕 | F, L₂) ‖F‖_{P,2∨p}` with `2 ∨ p = 2`), for a countable
class, with the library's constants: from the case `p = 2` of
`rpow_lintegral_empProcSup_le_uniformEntropy` and `‖·‖_p ≤ ‖·‖_2`,
`‖‖𝔾ₙ‖_𝓕‖_{P,p} ≤ 2^{1/2} · 6 · (288 (1 + K J(2, 𝓕 | F)) ‖F‖_{P,2} + 2 ‖F‖_{P,2})`,
with `K = rademacherConst`; the bound does not depend on `n`. -/
theorem rpow_lintegral_empProcSup_le_uniformEntropy_of_le_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (hFenv : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    (∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => X i ω) ^ p ∂μ) ^ p⁻¹ ≤
      2 ^ (2 : ℝ)⁻¹ * 6 * (3 ^ (2 : ℝ) * 16 * (2 * (1 + rademacherConst *
        uniformEntropyIntegral 𝓕 F 2) * eLpNorm F 2 P) + 2 * eLpNorm F 2 P) := by
  have hmeas : Measurable fun ω => empProcSup P 𝓕 (fun i : Fin n => X i ω) :=
    (measurable_empProcSup (P := P) hc hm n).comp (measurable_pi_iff.2 fun i => hX i)
  refine (rpow_lintegral_rpow_le_two hmeas (by linarith) hp2).trans ?_
  have h2 := rpow_lintegral_empProcSup_le_uniformEntropy μ hX hind hlaw hc hm hFm hFenv hn
    (p := 2) one_le_two
  have hF : (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂P) ^ (2 : ℝ)⁻¹ = eLpNorm F 2 P := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hFm.aestronglyMeasurable]
    simp
  rw [hF, show (2 : ℝ)⁻¹ - 1 / 2 = 0 by norm_num, Real.rpow_zero, ENNReal.ofReal_one,
    mul_one] at h2
  exact h2

/-! ### Non-vacuity: VC-subgraph classes have finite uniform entropy integral -/

/-- The bound behind `coveringIntegral_psiExp_two_le` for a general nonincreasing `D` (the
standardized scale `u`, `N = 1`): if `D(u) ≤ K u^{-c}` for `0 < u < 1` and `D` is nonincreasing on
`(0, ∞)`, then `∫₀^θ ψ₂⁻¹(D(u)) du ≤ √(log(1 + K) + 2c) θ + 2 √c √θ`. -/
theorem setLIntegral_youngInv_psiExp_two_le {D : ℝ → ℝ≥0∞}
    (hanti : ∀ u v : ℝ, 0 < u → u ≤ v → D v ≤ D u) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hD : ∀ u : ℝ, 0 < u → u < 1 → D u ≤ ENNReal.ofReal (K * (1 / u) ^ c)) (θ : ℝ≥0) :
    ∫⁻ u in Ioc (0 : ℝ) θ, youngInv (psiExp 2) (D u) ≤
      ENNReal.ofReal (Real.sqrt (Real.log (1 + K) + 2 * c) * θ +
        2 * Real.sqrt (c * 1) * Real.sqrt θ) := by
  set a := Real.sqrt (Real.log (1 + K) + 2 * c)
  set b := Real.sqrt (c * 1)
  have hDε : ∀ ε : ℝ, 0 < ε → D ε ≤ ENNReal.ofReal (K * (2 + 1 / ε) ^ c) := by
    intro ε hε
    rcases lt_or_ge ε (1 / 2) with h | h
    · refine (hD ε hε (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hc) hK
      linarith
    · refine (hanti (1 / 2) ε (by norm_num) h).trans ((hD (1 / 2) (by norm_num)
        (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) ?_ hc) hK
      have : 0 ≤ 1 / ε := by positivity
      norm_num
      linarith
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) θ, youngInv (psiExp 2) (D ε) ≤
      ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
    intro ε hε
    refine (youngInv_mono _ (hDε ε hε.1)).trans ?_
    refine (youngInv_psiExp_two_le one_pos hK hc hε.1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _)),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  calc ∫⁻ u in Ioc (0 : ℝ) θ, youngInv (psiExp 2) (D u)
      ≤ ∫⁻ ε in Ioc (0 : ℝ) θ,
          ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal a * ENNReal.ofReal θ +
          ENNReal.ofReal b * ENNReal.ofReal (2 * Real.sqrt θ) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow_neg_half θ.coe_nonneg]
    _ = ENNReal.ofReal (a * θ + 2 * b * Real.sqrt θ) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Non-vacuity of the uniform entropy integral** (van der Vaart and Wellner 2023, p. 330:
"`J(1, 𝓕, L₂) < ∞` if `𝓕` satisfies the uniform entropy condition (2.5.1)", here for
VC-subgraph classes through Theorem 2.6.7): for a class `𝓕` of measurable functions whose
subgraphs shatter no set of more than `V` points, with a measurable envelope `F ≥ 0`, the
library's `J(θ, 𝓕 | F)` is finite for every `θ`. The bound is uniform over samples:
`J(θ) ≤ √(log(1 + K) + 4(V + 1)) θ⁺ + 2 √(2(V + 1)) √θ⁺` with `K` from
`exists_lpPackingNumber_le_of_vcSubgraph` (Theorem 2.6.7 with exponent `2(V + 1)`). -/
theorem uniformEntropyIntegral_lt_top_of_vcSubgraph (V : ℕ) {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) (θ : ℝ) :
    uniformEntropyIntegral 𝓕 F θ < ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos (r := 2) one_le_two
  set c : ℝ := 2 * (V + 1)
  have hc : 0 ≤ c := by positivity
  set θ' : ℝ≥0 := θ.toNNReal
  refine lt_of_le_of_lt (iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_)
    (ENNReal.ofReal_lt_top (r := Real.sqrt (Real.log (1 + K) + 2 * c) * θ' +
      2 * Real.sqrt (c * 1) * Real.sqrt θ'))
  set Q := empiricalMeasure y
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hint : Integrable (fun x => F x ^ (2 : ℝ)) Q :=
    integrable_empiricalMeasure y (hF.pow_const _)
  have hmem : MemLp F 2 Q := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
    (by simpa [Real.rpow_two] using hint)
  have hceq : eLpNorm F 2 Q = ENNReal.ofReal ((∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) := by
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hF0 _), one_div]
  have hI0 : 0 ≤ ∫ x, F x ^ (2 : ℝ) ∂Q :=
    integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have hIpos : 0 < ∫ x, F x ^ (2 : ℝ) ∂Q := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hy
      rw [hceq, ← h, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
  have hctr : (eLpNorm F 2 Q).toReal = (∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
    rw [hceq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  set D : ℝ → ℝ≥0∞ := fun u => (lpPackingNumber 2 Q
    ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞)
  have hanti : ∀ u v : ℝ, 0 < u → u ≤ v → D v ≤ D u := by
    intro u v _ huv
    refine ENat.toENNReal_le.2 (iSup₂_mono fun S _ => iSup_mono' fun hS => ⟨?_, le_rfl⟩)
    refine Set.Pairwise.mono' (fun f g hfg => lt_of_le_of_lt ?_ hfg) hS
    exact_mod_cast Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right huv ENNReal.toReal_nonneg)
  have hD : ∀ u : ℝ, 0 < u → u < 1 → D u ≤ ENNReal.ofReal (K * (1 / u) ^ c) := by
    intro u hu0 hu1
    have h := hK Q 𝓕 F hF hF0 h𝓕m h𝓕F hV hint hIpos u hu0 hu1
    simp only [ENNReal.ofReal_ofNat] at h
    simp only [D, hctr]
    convert h using 4
    norm_cast
  have hJ := setLIntegral_youngInv_psiExp_two_le hanti hK0.le hc hD θ'
  refine le_trans ?_ hJ
  exact lintegral_mono_set (Ioc_subset_Ioc_right (Real.le_coe_toNNReal θ))

end EmpiricalProcess
