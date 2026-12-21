/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ContiguityBridge
import EmpiricalProcess.Weak.ProductSpaces
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Proof of the convolution theorem (finite-dimensional directions)

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.2 and its proof, part (a), pp. 561–562.
The set-up and the `Prop` statements are those of `EmpiricalProcess.Statistics.Convolution`.

## Main results

* `charFunDual_eq_mul_of_tiltIdentity`, `eq_conv_of_tiltIdentity`: the deconvolution step. If
  random elements `Z` of `B` and `Δ` of `ℝᵏ` satisfy the tilted identity (3.12.3)
  (`TiltIdentity`), then `L = law(Z − ∑ⱼ Δⱼ Kⱼ) ∗ γ` with `b(γ) = N(0, ∑ⱼ b(Kⱼ)²)`.
  `charFunDual_map_sum_smul` identifies `γ` as the law of `∑ⱼ Δⱼ Kⱼ` for standard normal `Δ`.
* `tiltIdentity_of_weakConv`: the tilted identity holds for every joint limit along a subnet
  `(Z, Δₕ₁, …, Δₕₖ)` of `(rₙ(Tₙ − κₙ(0)), Δₙ,ₕ₁, …, Δₙ,ₕₖ)` under `Pₙ,₀`, for orthonormal `hⱼ`
  (Le Cam's third lemma, contiguity, regularity). No separability of `B` is needed here.
* `eq_conv_of_weakConv`: the two combined, for any `H` and finitely many orthonormal directions
  (part (a), and the finite stage `Gₖ + Wₖ` of part (b)).
* `convolutionConclusion_of_weakConv`: `ConvolutionConclusion κ̇ L` for finite-dimensional `H`,
  given a joint limit along a subnet.
* `exists_weakConv_prodMk_ultrafilter`: Prohorov's theorem for a pair of weakly convergent
  sequences of measurable maps into Polish spaces (the extraction on p. 561), along an
  ultrafilter `U ≤ atTop`, i.e. a convergent subnet rather than a subsequence.
* `exists_measurable_of_asymptoticallyNormal`: the processes `Δₙ,ₕ` of an asymptotically normal
  experiment can be chosen measurable (as the book's log-likelihood ratios are).
* `convolutionConclusion_of_asymptoticallyNormal` (and `convolutionConclusion_of_measurable`,
  in components): the convolution theorem, Theorem 3.12.2, for finite-dimensional `H` and
  separable Banach `B`, assuming beyond the book's hypotheses only measurability of
  `rₙ(Tₙ − κₙ(0))`.
* `liminf_risk_ge_of_measurable`: the display on p. 563 in the same setting, with only
  Anderson's lemma (`AndersonLemmaStatement`) as a hypothesis (proved in
  `EmpiricalProcess.Statistics.AndersonRisk`; the unconditional form for arbitrary `H` is
  `liminf_risk_ge_of_measurable_general'` there).

## Deviations from the book

* The book's part (a) averages (3.12.3) over `a ~ Nₖ(0, λ⁻¹I)`, writes `L` as the law of
  `Gλ + Wλ` and lets `λ ↓ 0`, which needs uniform tightness of `Wλ` (Problem 3.12.4) and a
  further application of Prohorov's theorem. Here (3.12.3) is tested against `exp(i b(·))` and
  continued analytically along the line `a = s(b(K₁), …, b(Kₖ))` to `s = −i`
  (`analyticOnNhd_integral_cexp_mul_I_mul_cexp`, from Mathlib's analyticity of the complex
  moment generating function); this gives `W = Z − ∑ⱼ Δ_{hⱼ} κ̇(hⱼ)` directly. This argument is
  the library's own.
* Asymptotic normality enters through the components of `AsymptoticallyNormal` (the processes
  `Δₙ,ₕ` and their three properties), since the joint limit refers to the processes; the
  final theorems take `AsymptoticallyNormal P` itself, through
  `exists_measurable_of_asymptoticallyNormal`.
* The Prohorov extraction is proved only for measurable maps into Polish spaces; the book allows
  non-measurable `Tₙ` and nonseparable `B` (its limit `L` is tight, so separable). In
  `convolutionConclusion_of_weakConv` the joint limit (along a subnet, a filter
  `l ≤ atTop`) is a hypothesis instead.

## Related results

* Part (b) of the proof of Theorem 3.12.2 (general `H`), for separable Banach `B` and
  measurable maps: `convolutionConclusion_of_asymptoticallyNormal_general` and
  `convolutionConclusion_of_measurable_general` in
  `EmpiricalProcess.Statistics.ConvolutionInfinite`. The book's "every limit point" form of
  part (b): `conv_gaussian_of_mapClusterPt` and `tendsto_convolutionStages` in
  `EmpiricalProcess.Statistics.ConvolutionLimitPoints`.
* `ConvolutionTheoremStatement` (all normed `B`, non-measurable `Tₙ`):
  `convolutionTheoremStatement` in `EmpiricalProcess.Statistics.ConvolutionGeneral`, by reduction
  to the separable measurable case.
* Theorem 3.12.5 (`MinimaxTheoremStatement`): `minimaxTheoremStatement` in
  `EmpiricalProcess.Statistics.LocalMinimaxAsymptotic`. Lemma 3.12.4 (`AndersonLemmaStatement`):
  `andersonLemmaStatement` in `EmpiricalProcess.Statistics.AndersonRisk`, from
  `EmpiricalProcess.Probability.Anderson`.

* The "every limit point" form of part (b) for nonseparable Banach `B` and arbitrary `Tₙ`:
  `convolution_everyLimitPoint` in `EmpiricalProcess.Statistics.ConvolutionLimitPointsGeneral`.
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped ENNReal NNReal

section Analytic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If `exp(tV)` is `μ`-integrable for every real `t`, then for every real `X` the map
`z ↦ ∫ exp(iX) exp(zV) dμ` is entire. The proof writes `exp(iX)` as a combination of the
nonnegative weights `1 + cos X`, `1 + sin X` and `1`, and applies Mathlib's analyticity of the
complex moment generating function (`analyticOnNhd_complexMGF`) to the three weighted
measures. -/
theorem analyticOnNhd_integral_cexp_mul_I_mul_cexp [IsFiniteMeasure μ] {X V : Ω → ℝ}
    (hX : Measurable X) (hV : Measurable V)
    (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * V ω)) μ) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ ω, cexp (X ω * I) * cexp (z * V ω) ∂μ) univ := by
  let f₁ : Ω → ℝ≥0 := fun ω => ⟨1 + Real.cos (X ω), by linarith [Real.neg_one_le_cos (X ω)]⟩
  let f₂ : Ω → ℝ≥0 := fun ω => ⟨1 + Real.sin (X ω), by linarith [Real.neg_one_le_sin (X ω)]⟩
  have hf₁ : Measurable f₁ :=
    measurable_coe_nnreal_real_iff.mp ((measurable_const (a := (1 : ℝ))).add
      (Real.measurable_cos.comp hX))
  have hf₂ : Measurable f₂ :=
    measurable_coe_nnreal_real_iff.mp ((measurable_const (a := (1 : ℝ))).add
      (Real.measurable_sin.comp hX))
  have hle : ∀ f : Ω → ℝ≥0, (∀ ω, f ω ≤ 2) → ∀ t : ℝ,
      Integrable (fun ω => Real.exp (t * V ω)) (μ.withDensity fun ω => (f ω : ℝ≥0∞)) := by
    intro f hf2 t
    have hmono : μ.withDensity (fun ω => (f ω : ℝ≥0∞)) ≤ (2 : ℝ≥0∞) • μ := by
      rw [← withDensity_const]
      exact withDensity_mono (Eventually.of_forall fun ω =>
        show (f ω : ℝ≥0∞) ≤ 2 by exact_mod_cast hf2 ω)
    exact ((hint t).smul_measure (by simp)).mono_measure hmono
  have hf₁2 : ∀ ω, f₁ ω ≤ 2 := fun ω => by
    rw [← NNReal.coe_le_coe]
    show 1 + Real.cos (X ω) ≤ ((2 : ℝ≥0) : ℝ)
    norm_num; linarith [Real.cos_le_one (X ω)]
  have hf₂2 : ∀ ω, f₂ ω ≤ 2 := fun ω => by
    rw [← NNReal.coe_le_coe]
    show 1 + Real.sin (X ω) ≤ ((2 : ℝ≥0) : ℝ)
    norm_num; linarith [Real.sin_le_one (X ω)]
  set μ₁ := μ.withDensity fun ω => (f₁ ω : ℝ≥0∞)
  set μ₂ := μ.withDensity fun ω => (f₂ ω : ℝ≥0∞)
  have huniv : ∀ ν : Measure Ω, (∀ t : ℝ, Integrable (fun ω => Real.exp (t * V ω)) ν) →
      {z : ℂ | z.re ∈ interior (integrableExpSet V ν)} = univ := by
    intro ν hν
    have : integrableExpSet V ν = univ := eq_univ_of_forall hν
    simp [this]
  have hA : AnalyticOnNhd ℂ (fun z => complexMGF V μ₁ z + I * complexMGF V μ₂ z -
      (1 + I) * complexMGF V μ z) univ := by
    have h1 := analyticOnNhd_complexMGF (X := V) (μ := μ₁)
    have h2 := analyticOnNhd_complexMGF (X := V) (μ := μ₂)
    have h0 := analyticOnNhd_complexMGF (X := V) (μ := μ)
    rw [huniv _ (hle f₁ hf₁2)] at h1
    rw [huniv _ (hle f₂ hf₂2)] at h2
    rw [huniv _ hint] at h0
    exact (h1.add (analyticOnNhd_const.mul h2)).sub (analyticOnNhd_const.mul h0)
  refine hA.congr isOpen_univ fun z _ => ?_
  have he : Integrable (fun ω => cexp (z * V ω)) μ :=
    integrable_cexp_mul_of_re_mem_integrableExpSet hV.aemeasurable (hint z.re)
  have he₁ : Integrable (fun ω => f₁ ω • cexp (z * V ω)) μ :=
    (integrable_withDensity_iff_integrable_smul hf₁).1
      (integrable_cexp_mul_of_re_mem_integrableExpSet hV.aemeasurable (hle f₁ hf₁2 z.re))
  have he₂ : Integrable (fun ω => f₂ ω • cexp (z * V ω)) μ :=
    (integrable_withDensity_iff_integrable_smul hf₂).1
      (integrable_cexp_mul_of_re_mem_integrableExpSet hV.aemeasurable (hle f₂ hf₂2 z.re))
  simp only [complexMGF, μ₁, μ₂, integral_withDensity_eq_integral_smul hf₁,
    integral_withDensity_eq_integral_smul hf₂]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add he₁ (he₂.const_mul I),
    ← integral_sub]
  rotate_left
  · exact he₁.add (he₂.const_mul I)
  · exact he.const_mul _
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have key : ∀ (r : ℝ≥0) (c : ℂ), r • c = ((r : ℝ) : ℂ) * c := fun r c => by
    rw [NNReal.smul_def, Complex.real_smul]
  simp only [f₁, f₂]
  erw [key, key]
  erw [NNReal.coe_mk, NNReal.coe_mk]
  rw [Complex.exp_mul_I]
  push_cast
  ring

end Analytic

section Deconvolution

/-- `y ↦ ∑ⱼ yⱼ Kⱼ` is continuous on `ℝᵏ`. -/
theorem continuous_sum_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ}
    (K : Fin k → B) : Continuous fun y : Fin k → ℝ => ∑ j, y j • K j :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

/-- **The tilted identity (3.12.3)** (p. 561), in characteristic-function form. For random
elements `Z` of `B` and `Δ = (Δ₁, …, Δₖ)` of `ℝᵏ`, vectors `K₁, …, Kₖ ∈ B` and a law `L` on
`B`: for every `a ∈ ℝᵏ` and every `b ∈ B*`,
`E exp(i b(Z)) exp(∑ aⱼΔⱼ − ½‖a‖²) = φ_L(b) exp(i b(∑ aⱼKⱼ))`.
With `Kⱼ = κ̇(hⱼ)` for an orthonormal family `hⱼ`, this is the book's display (3.12.3) with
`Za ~ L` (regularity), tested against `exp(i b(·))` and with `Z − ∑ aⱼκ̇(hⱼ)` shifted back by
`∑ aⱼκ̇(hⱼ)`. The name and the characteristic-function form are the library's own. -/
def TiltIdentity (μ : Measure Ω) (Z : Ω → B) (Δ : Ω → Fin k → ℝ) (K : Fin k → B)
    (L : Measure B) : Prop :=
  ∀ (a : Fin k → ℝ) (b : StrongDual ℝ B),
    ∫ ω, cexp (b (Z ω) * I) * cexp ((∑ j, a j * Δ ω j - (∑ j, a j ^ 2) / 2 : ℝ)) ∂μ =
      charFunDual L b * cexp (b (∑ j, a j • K j) * I)

/-- **Deconvolution step of the convolution theorem** (proof of Theorem 3.12.2, part (a),
p. 561), in characteristic-function form: under the tilted identity (3.12.3),
`φ_L(b) = φ_W(b) exp(−½ ∑ⱼ b(Kⱼ)²)` for `W = Z − ∑ⱼ Δⱼ Kⱼ`.

The book averages (3.12.3) over `a ~ Nₖ(0, λ⁻¹I)` and lets `λ ↓ 0`, which needs Prohorov's
theorem and uniform tightness of the auxiliary `Wλ` (Problem 3.12.4). The proof here is the
library's own: along the line `a = s(b(K₁), …, b(Kₖ))` both sides of (3.12.3) are entire in `s`
(`analyticOnNhd_integral_cexp_mul_I_mul_cexp`), so the identity continues analytically to
`s = −i`, which gives `W` directly, with no limit in `λ`. No Gaussianity of `Δ` is assumed:
integrability of `exp(tΔ·c)` follows from (3.12.3) at `b = 0`. -/
theorem charFunDual_eq_mul_of_tiltIdentity [IsProbabilityMeasure μ] {Z : Ω → B}
    {Δ : Ω → Fin k → ℝ} {K : Fin k → B} {L : Measure B} [IsProbabilityMeasure L]
    (hZ : Measurable Z) (hΔ : Measurable Δ)
    (hW : Measurable fun ω => Z ω - ∑ j, Δ ω j • K j) (h : TiltIdentity μ Z Δ K L)
    (b : StrongDual ℝ B) :
    charFunDual L b = charFunDual (μ.map fun ω => Z ω - ∑ j, Δ ω j • K j) b *
      cexp (-((∑ j, b (K j) ^ 2 : ℝ) : ℂ) / 2) := by
  set c : Fin k → ℝ := fun j => b (K j) with hc
  set σ2 : ℝ := ∑ j, c j ^ 2 with hσ2
  set X : Ω → ℝ := fun ω => b (Z ω) with hX
  set V : Ω → ℝ := fun ω => ∑ j, c j * Δ ω j with hV
  have hXm : Measurable X := b.continuous.measurable.comp hZ
  have hVm : Measurable V :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp hΔ)
  have hlin : ∀ s : ℝ, ∀ ω, (∑ j, s * c j * Δ ω j - (∑ j, (s * c j) ^ 2) / 2) =
      s * V ω - s ^ 2 * σ2 / 2 := by
    intro s ω
    simp only [hV, hσ2, Finset.mul_sum, mul_pow, mul_assoc]
  have hbK : ∀ s : ℝ, b (∑ j, (s * c j) • K j) = s * σ2 := by
    intro s
    simp only [map_sum, map_smul, smul_eq_mul, hσ2, Finset.mul_sum, hc]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- integrability of `exp(tV)`, from (3.12.3) at `b = 0`
  have hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * V ω)) μ := by
    intro t
    have h0 := h (fun j => t * c j) 0
    have h1 : charFunDual L 0 = 1 := by simp [charFunDual_apply]
    simp only [zero_apply, ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul, mul_one, h1] at h0
    have hi : Integrable (fun ω => cexp ((∑ j, t * c j * Δ ω j -
        (∑ j, (t * c j) ^ 2) / 2 : ℝ))) μ := by
      by_contra hni
      rw [integral_undef hni] at h0
      exact zero_ne_one h0
    have hn := hi.norm
    simp_rw [Complex.norm_exp_ofReal, hlin t] at hn
    refine (hn.mul_const (Real.exp (t ^ 2 * σ2 / 2))).congr
      (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← Real.exp_add]
    ring_nf
  -- the two entire functions
  set φ := charFunDual L b with hφ
  let F : ℂ → ℂ := fun z => ∫ ω, cexp (X ω * I) * cexp (z * V ω) ∂μ
  let G : ℂ → ℂ := fun z => φ * cexp (z * σ2 * I + z ^ 2 * σ2 / 2)
  have hF : AnalyticOnNhd ℂ F univ := analyticOnNhd_integral_cexp_mul_I_mul_cexp hXm hVm hint
  have hG : AnalyticOnNhd ℂ G univ :=
    (Differentiable.differentiableOn (by fun_prop)).analyticOnNhd isOpen_univ
  have hreal : ∀ s : ℝ, F s = G s := by
    intro s
    have h1 := h (fun j => s * c j) b
    simp_rw [hlin s, hbK s] at h1
    have hq : ∫ ω, cexp (X ω * I) * cexp ((s * V ω - s ^ 2 * σ2 / 2 : ℝ)) ∂μ =
        F s * cexp (-((s ^ 2 * σ2 / 2 : ℝ) : ℂ)) := by
      simp only [F]
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hq] at h1
    calc F s = F s * cexp (-((s ^ 2 * σ2 / 2 : ℝ) : ℂ)) * cexp ((s ^ 2 * σ2 / 2 : ℝ) : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = φ * cexp ((s * σ2 : ℝ) * I) * cexp ((s ^ 2 * σ2 / 2 : ℝ) : ℂ) := by rw [h1]
      _ = G s := by
          simp only [G]
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = G z := by
    have hu : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have := (Complex.continuous_ofReal.tendsto 0).comp h0
        rw [ofReal_zero] at this
        exact this
      · simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]
        positivity
    exact hu.frequently (Frequently.of_forall fun n => hreal _)
  have hFG : F = G := hF.eq_of_frequently_eq hG hfreq
  have hFI : F (-I) = charFunDual (μ.map fun ω => Z ω - ∑ j, Δ ω j • K j) b := by
    simp only [F]
    rw [charFunDual_apply, integral_map hW.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← Complex.exp_add]
    congr 1
    simp only [hX, hV, hc, map_sub, map_sum, map_smul, smul_eq_mul]
    push_cast
    rw [Finset.sum_congr rfl fun j _ => mul_comm ((b (K j) : ℝ) : ℂ) ((Δ ω j : ℝ) : ℂ)]
    ring
  have hGI : G (-I) = φ * cexp ((σ2 : ℂ) / 2) := by
    simp only [G]
    congr 2
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hFI, hFG, hGI, mul_assoc, ← Complex.exp_add]
  have : (σ2 : ℂ) / 2 + -(σ2 : ℂ) / 2 = 0 := by ring
  rw [this, Complex.exp_zero, mul_one]

/-- **The convolution conclusion from the tilted identity** (proof of Theorem 3.12.2, part (a),
pp. 561–562): in a separable Banach space, if (3.12.3) holds and `γ` is a probability measure
with `φ_γ(b) = exp(−½ ∑ⱼ b(Kⱼ)²)` (the law of `G = ∑ⱼ Aⱼ Kⱼ`, `A ~ Nₖ(0, I)`), then
`L = law(W) ∗ γ` with `W = Z − ∑ⱼ Δⱼ Kⱼ`. -/
theorem eq_conv_of_tiltIdentity [SecondCountableTopology B] [CompleteSpace B]
    [IsProbabilityMeasure μ] {Z : Ω → B} {Δ : Ω → Fin k → ℝ} {K : Fin k → B} {L : Measure B}
    [IsProbabilityMeasure L] (hZ : Measurable Z) (hΔ : Measurable Δ) (h : TiltIdentity μ Z Δ K L)
    (γ : Measure B) [IsProbabilityMeasure γ]
    (hγ : ∀ b : StrongDual ℝ B, charFunDual γ b = cexp (-((∑ j, b (K j) ^ 2 : ℝ) : ℂ) / 2)) :
    L = (μ.map fun ω => Z ω - ∑ j, Δ ω j • K j) ∗ γ := by
  have hW : Measurable fun ω => Z ω - ∑ j, Δ ω j • K j :=
    hZ.sub ((continuous_sum_smul K).measurable.comp hΔ)
  refine Measure.ext_of_charFunDual (funext fun b => ?_)
  rw [charFunDual_conv, hγ, charFunDual_eq_mul_of_tiltIdentity hZ hΔ hW h b]

/-- The Gaussian factor (p. 562): if every `∑ cⱼΔⱼ` is `N(0, ∑ cⱼ²)` (`Δ` is standard normal in
`ℝᵏ`), then `G = ∑ⱼ Δⱼ Kⱼ` has `φ_G(b) = exp(−½ ∑ⱼ b(Kⱼ)²)`, that is, `b(G) ~ N(0, ∑ⱼ b(Kⱼ)²)`. -/
theorem charFunDual_map_sum_smul [IsProbabilityMeasure μ] {Δ : Ω → Fin k → ℝ}
    (hΔ : Measurable Δ)
    (hlaw : ∀ c : Fin k → ℝ, μ.map (fun ω => ∑ j, c j * Δ ω j) =
      gaussianReal 0 ⟨∑ j, c j ^ 2, by positivity⟩)
    (K : Fin k → B) (b : StrongDual ℝ B) :
    charFunDual (μ.map fun ω => ∑ j, Δ ω j • K j) b =
      cexp (-((∑ j, b (K j) ^ 2 : ℝ) : ℂ) / 2) := by
  set c : Fin k → ℝ := fun j => b (K j)
  have hV : Measurable fun ω => ∑ j, c j * Δ ω j :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp hΔ)
  have hG : Measurable fun ω => ∑ j, Δ ω j • K j := (continuous_sum_smul K).measurable.comp hΔ
  have h1 := charFun_gaussianReal (μ := 0) (v := ⟨∑ j, c j ^ 2, by positivity⟩) 1
  rw [← hlaw c, charFun_apply_real, integral_map hV.aemeasurable (by fun_prop)] at h1
  rw [charFunDual_apply, integral_map hG.aemeasurable (by fun_prop)]
  convert h1 using 1
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [map_sum, map_smul, smul_eq_mul, c]
    push_cast
    rw [Finset.sum_congr rfl fun j _ => mul_comm ((Δ ω j : ℝ) : ℂ) ((b (K j) : ℝ) : ℂ)]
    congr 1
    ring
  · simp only [c]
    erw [NNReal.coe_mk]
    congr 1
    push_cast
    ring

end Deconvolution

section Experiment

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] in
/-- `‖∑ⱼ aⱼhⱼ‖² = ∑ⱼ aⱼ²` for an orthonormal family `hⱼ`. -/
theorem norm_sum_smul_sq_of_orthonormal {k : ℕ} {hs : Fin k → H} (hhs : Orthonormal ℝ hs)
    (a : Fin k → ℝ) : ‖∑ j, a j • hs j‖ ^ 2 = ∑ j, a j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hhs.inner_sum]
  simp [sq]

omit [SecondCountableTopology B] in
/-- **The tilted identity (3.12.3) from the experiments** (proof of Theorem 3.12.2, part (a),
p. 561). Let the experiments be asymptotically normal, written through the components of
`AsymptoticallyNormal` (the processes `Δₙ,ₕ`, the likelihood-ratio identity `hLR`, the
vanishing of `Pₙ,₀(dPₙ,ₕ/dPₙ,₀ = 0)` and the Gaussian marginal limits `hΔ`), let the
parameters and the estimators be regular, and let `h₁, …, hₖ` be orthonormal. If along a
subnet of `{n}` (a nontrivial filter `l ≤ atTop`, for instance a subsequence or an
ultrafilter) `(rₙ(Tₙ − κₙ(0)), Δₙ,h₁, …, Δₙ,hₖ) ⇝ M` under `Pₙ,₀` in `B × ℝᵏ`, then
`(Z, Δ) ~ M` satisfies the tilted identity with `Kⱼ = κ̇(hⱼ)`.

The proof follows the book: `Δₙ,∑aⱼhⱼ − ∑ aⱼΔₙ,hⱼ → 0` in probability, Slutsky's lemma, the
likelihood-ratio identity off a set of vanishing probability, contiguity from log-normality
(Example 3.11.6), Le Cam's third lemma (Theorem 3.11.7), regularity and uniqueness of weak
limits; the resulting identity of laws is then tested against `exp(i b(·))`. No separability or
completeness of `B` and no measurability of `Tₙ` is needed for this step (`B × ℝᵏ` carries the
product σ-field, whose open sets are measurable since `ℝᵏ` is second countable). -/
theorem tiltIdentity_of_weakConv {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
      (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) {k : ℕ} {hs : Fin k → H} (hhs : Orthonormal ℝ hs)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {M : Measure (B × (Fin k → ℝ))}
    [IsProbabilityMeasure M]
    (hM : WeakConv (fun n => P n 0) (fun n x => (r n (T n x - κ n 0), fun j => Δ n (hs j) x))
      l M) :
    TiltIdentity M Prod.fst Prod.snd (fun j => κdot (hs j)) L := by
  have : IsProbabilityMeasure L := hRE.1
  intro a b
  set h : H := ∑ j, a j • hs j with hh
  -- Step 1: `Δₙ,ₕ − ∑ aⱼΔₙ,hⱼ → 0` in outer probability under `Pₙ,₀`
  have hD : DistTendstoOuterProb (fun n => P n 0)
      (fun n x => Δ n h x - ∑ j, a j * Δ n (hs j) x) (fun _ _ => (0 : ℝ)) atTop := by
    obtain ⟨ν', -, hconv', hlaw'⟩ := hΔ (k + 1) (Fin.cons h hs)
    set a' : Fin (k + 1) → ℝ := Fin.cons 1 (-a) with ha'
    have hg : Continuous fun y : Fin (k + 1) → ℝ => ∑ j, a' j * y j := by fun_prop
    have h1 := hconv'.map hg
    have h0 : ‖∑ j, a' j • (Fin.cons h hs : Fin (k + 1) → H) j‖₊ ^ 2 = 0 := by
      simp [Fin.sum_univ_succ, ha', hh]
    rw [hlaw', h0, gaussianReal_zero_var] at h1
    refine (weakConv_dirac_iff (0 : ℝ)).1 ?_
    convert h1 using 1
    funext n x
    simp [Fin.sum_univ_succ, ha', sub_eq_add_neg]
  -- Step 2: `(Zₙ, exp(Δₙ,ₕ − ½‖h‖²)) ⇝ M ∘ g₁⁻¹` under `Pₙ,₀`, by Slutsky's lemma
  set g₁ : B × (Fin k → ℝ) → B × ℝ := fun p => (p.1, Real.exp (∑ j, a j * p.2 j - ‖h‖ ^ 2 / 2))
    with hg₁def
  have hg₁ : Continuous g₁ := by fun_prop
  have h2 : WeakConv (fun n => P n 0)
      (fun n x => (r n (T n x - κ n 0), Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))) l (M.map g₁) := by
    have := weakConv_map_prod_const hM (fun ε hε => (hD ε hε).mono_left hl)
      (h := fun p : (B × (Fin k → ℝ)) × ℝ =>
        (p.1.1, Real.exp (∑ j, a j * p.1.2 j + p.2 - ‖h‖ ^ 2 / 2))) (by fun_prop)
    convert this using 1
    · funext n x
      simp
    · simp [hg₁def]
  -- Step 3: the same with the likelihood ratio, which differs on a set of vanishing probability
  have h3 : WeakConv (fun n => P n 0)
      (fun n x => (r n (T n x - κ n 0), likelihoodRatio (P n h) (P n 0) x)) l (M.map g₁) := by
    refine h2.of_distTendstoOuterProb fun ε hε => ?_
    have hbound : ∀ n, P n 0 {x | ε < dist (r n (T n x - κ n 0), Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
        (r n (T n x - κ n 0), likelihoodRatio (P n h) (P n 0) x)} ≤
        P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0} := by
      intro n
      have hae := hLR n h
      rw [ae_iff] at hae
      calc _ ≤ P n 0 ({x | likelihoodRatio (P n h) (P n 0) x = 0} ∪
            {x | ¬(0 < likelihoodRatio (P n h) (P n 0) x →
              likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))}) := by
            refine measure_mono fun x hx => ?_
            by_contra hc
            simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
            obtain ⟨hne, himp⟩ := hc
            have hpos : 0 < likelihoodRatio (P n h) (P n 0) x :=
              lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _) (Ne.symm hne)
            simp only [mem_ofPred_eq, himp hpos, dist_self] at hx
            exact lt_irrefl _ (hε.trans hx)
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hae, add_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hLR0 h).mono_left hl)
      (fun _ => bot_le) hbound
  -- Step 4: contiguity from log-normality (Example 3.11.6)
  obtain ⟨ν, hν, hνconv, hνlaw⟩ := hΔ k hs
  have hsnd : M.map Prod.snd = ν :=
    WeakConv.unique (hM.map continuous_snd) fun f => (hνconv f).mono_left hl
  have hVlaw : (M.map g₁).map Prod.snd =
      (gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp := by
    rw [Measure.map_map measurable_snd hg₁.measurable]
    have : (Prod.snd ∘ g₁) = Real.exp ∘ (fun t => t - ‖h‖ ^ 2 / 2) ∘
        (fun y : Fin k → ℝ => ∑ j, a j * y j) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map Real.measurable_exp (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
      measurable_snd, hsnd, hνlaw, gaussianReal_map_sub_const]
    congr 2
    simp only [NNReal.coe_pow, coe_nnNorm, zero_sub]
    ring
  have hcontig : Contiguous (fun n => P n h) (fun n => P n 0) l := by
    have h3' : WeakConv (fun n => P n 0) (fun n => likelihoodRatio (P n h) (P n 0)) l
        ((M.map g₁).map Prod.snd) := by
      have := h3.map continuous_snd
      simpa only using this
    rw [hVlaw] at h3'
    have := contiguous_of_logNormal h3'
    exact (this.2.2 rfl).2
  -- Step 5: Le Cam's third lemma
  have hLC := hcontig.leCam_third h3
  have := hLC.1
  -- Step 6: regularity of the estimators and the parameters
  have h6 : WeakConv (fun n => P n h) (fun n x => r n (T n x - κ n 0)) l
      (L.map (· + κdot h)) := by
    have hreg : WeakConv (fun n => P n h) (fun n x => r n (T n x - κ n h)) l L :=
      fun f => (hRE.2.2 h f).mono_left hl
    have := weakConv_add_const (Y := fun n _ => r n (κ n h - κ n 0)) (c := κdot h) hreg
      (fun ε hε => by
        have hev : ∀ᶠ n in l, dist (r n (κ n h - κ n 0)) (κdot h) < ε :=
          ((hRP h).mono_left hl).eventually (Metric.ball_mem_nhds _ hε)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        have : {ω : 𝒳 n | ε < dist (r n (κ n h - κ n 0)) (κdot h)} = ∅ := by
          ext ω
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact hn.le
        rw [this, measure_empty])
    convert this using 1
    funext n x
    rw [← map_add, sub_add_sub_cancel]
  -- Step 7: uniqueness of the limit
  have h7 : leCamLaw (M.map g₁) = L.map (· + κdot h) := WeakConv.unique hLC.2 h6
  -- Step 8: test against `exp(i b(·))`
  have h8 := congrArg (fun m => charFunDual m b) h7
  rw [charFunDual_map_add_const, charFunDual_apply, leCamLaw,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_map hg₁.measurable.aemeasurable (by fun_prop)] at h8
  convert h8 using 1
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hg₁def, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
      Complex.ofReal_exp]
    rw [norm_sum_smul_sq_of_orthonormal hhs a, mul_comm]
  · simp [hh, map_sum, map_smul]

end Experiment

section Conclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Convolution along finitely many orthonormal directions** (proof of Theorem 3.12.2,
part (a), and the finite stage of part (b), pp. 561–562). Under the hypotheses of
`tiltIdentity_of_weakConv` in a separable Banach space `B`, the limit law `L` of
`rₙ(Tₙ − κₙ(0))` is `L = law(W) ∗ γ`, where `W = Z − ∑ⱼ Δⱼ κ̇(hⱼ)` for `(Z, Δ) ~ M` and
`γ = law(∑ⱼ Δⱼ κ̇(hⱼ))` satisfies `b(γ) = N(0, ∑ⱼ b(κ̇(hⱼ))²)` for every `b ∈ B*` (the second
conclusion). With `h₁, …, hₖ` an orthonormal basis of a finite-dimensional `H` this is the
convolution theorem for finite-dimensional `H` (`convolutionConclusion_of_weakConv`); for a
general `H` it is the statement `L = law(Wₖ) ∗ law(Gₖ)` with
`E(b*Gₖ)² = ∑ᵢ ⟨κ̇*b*, hᵢ⟩²` from which part (b) starts. -/
theorem eq_conv_of_weakConv {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
      (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) {k : ℕ} {hs : Fin k → H} (hhs : Orthonormal ℝ hs)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {M : Measure (B × (Fin k → ℝ))}
    [IsProbabilityMeasure M]
    (hM : WeakConv (fun n => P n 0) (fun n x => (r n (T n x - κ n 0), fun j => Δ n (hs j) x))
      l M) :
    L = (M.map fun p => p.1 - ∑ j, p.2 j • κdot (hs j)) ∗
        (M.map fun p => ∑ j, p.2 j • κdot (hs j)) ∧
      ∀ b : StrongDual ℝ B, (M.map fun p => ∑ j, p.2 j • κdot (hs j)).map b =
        gaussianReal 0 ⟨∑ j, b (κdot (hs j)) ^ 2, by positivity⟩ := by
  have : IsProbabilityMeasure L := hRE.1
  have hT := tiltIdentity_of_weakConv hLR hLR0 hΔ hRP hRE hhs hl hM
  obtain ⟨ν, hν, hνconv, hνlaw⟩ := hΔ k hs
  have hsnd : M.map Prod.snd = ν :=
    WeakConv.unique (hM.map continuous_snd) fun f => (hνconv f).mono_left hl
  have hlaw : ∀ c : Fin k → ℝ, M.map (fun p => ∑ j, c j * p.2 j) =
      gaussianReal 0 ⟨∑ j, c j ^ 2, by positivity⟩ := by
    intro c
    have : (fun p : B × (Fin k → ℝ) => ∑ j, c j * p.2 j) =
        (fun y : Fin k → ℝ => ∑ j, c j * y j) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (by fun_prop) measurable_snd, hsnd, hνlaw]
    congr 1
    ext
    rw [NNReal.coe_pow, coe_nnNorm, norm_sum_smul_sq_of_orthonormal hhs]
    rfl
  refine ⟨eq_conv_of_tiltIdentity measurable_fst measurable_snd hT _
    (charFunDual_map_sum_smul measurable_snd hlaw _), fun b => ?_⟩
  have hm : Measurable fun p : B × (Fin k → ℝ) => ∑ j, p.2 j • κdot (hs j) :=
    ((continuous_sum_smul _).comp continuous_snd).measurable
  rw [Measure.map_map b.continuous.measurable hm, ← hlaw]
  congr 1
  funext p
  simp [map_sum, map_smul, mul_comm]

/-- **Theorem 3.12.2 (convolution theorem) for finite-dimensional `H`** (p. 561; proof,
part (a)), given a joint limit along a subnet. Let `H` be finite-dimensional with orthonormal
basis `e₁, …, eₖ`, `B` a separable Banach space, the experiments asymptotically normal (in the
components of `AsymptoticallyNormal`) and the parameters and estimators regular. If along a
subnet (a filter `l ≤ atTop`) `(rₙ(Tₙ − κₙ(0)), Δₙ,e₁, …, Δₙ,eₖ) ⇝ M` under `Pₙ,₀`, then
the conclusion of the convolution theorem holds: `L` is the law of `G + W` for independent tight
Borel `G`, `W` with `b*G ~ N(0, ‖κ̇*b*‖²)`, and the law of `G` concentrates on `κ̇(H)`.

The book obtains a subsequence from Prohorov's theorem; here the existence of a convergent subnet
is the hypothesis `hM` (it is discharged for measurable maps, along an ultrafilter, in
`convolutionConclusion_of_measurable`). The book's average over `a ~ Nₖ(0, λ⁻¹I)` and the
limit `λ ↓ 0` are replaced by analytic continuation (`charFunDual_eq_mul_of_tiltIdentity`),
which yields `W = Z − ∑ⱼ Δ_{eⱼ} κ̇(eⱼ)` directly. -/
theorem convolutionConclusion_of_weakConv [FiniteDimensional ℝ H] {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
      (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) {k : ℕ} (e : OrthonormalBasis (Fin k) ℝ H)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {M : Measure (B × (Fin k → ℝ))}
    [IsProbabilityMeasure M]
    (hM : WeakConv (fun n => P n 0) (fun n x => (r n (T n x - κ n 0), fun j => Δ n (e j) x))
      l M) :
    ConvolutionConclusion κdot L := by
  obtain ⟨hL, hγ⟩ := eq_conv_of_weakConv hLR hLR0 hΔ hRP hRE e.orthonormal hl hM
  set γ := M.map fun p => ∑ j, p.2 j • κdot (e j) with hγdef
  set lawW := M.map fun p => p.1 - ∑ j, p.2 j • κdot (e j) with hlawW
  refine ⟨B × B, inferInstance, γ.prod lawW, Prod.fst, Prod.snd, inferInstance, ⟨measurable_fst,
    ?_, fun b => ?_⟩, measurable_snd, ?_, ?_, (measurable_fst.add measurable_snd).aemeasurable,
    ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact isTightMeasureSet_singleton
  · rw [show (fun ω : B × B => b ω.1) = b ∘ Prod.fst from rfl,
      ← Measure.map_map b.continuous.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, hγ b]
    congr 1
    ext
    simp only [NNReal.coe_pow, coe_nnNorm]
    rw [e.norm_dual (b.comp κdot)]
    rfl
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact isTightMeasureSet_singleton
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
      measure_univ, one_smul, one_smul]
    exact Measure.map_id
  · rw [hL, Measure.conv_comm]
    rfl
  · have hS : MeasurableSet (closure (range κdot)) := isClosed_closure.measurableSet
    have hm : Measurable fun p : B × (Fin k → ℝ) => ∑ j, p.2 j • κdot (e j) :=
      ((continuous_sum_smul _).comp continuous_snd).measurable
    have h1 : ∀ᵐ x ∂γ, x ∈ closure (range κdot) := by
      rw [hγdef]
      refine (ae_map_iff hm.aemeasurable hS).2 (Eventually.of_forall fun p => ?_)
      exact subset_closure ⟨∑ j, p.2 j • e j, by simp [map_sum, map_smul]⟩
    have h2 : (γ.prod lawW).map Prod.fst = γ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h2] at h1
    exact (ae_map_iff measurable_fst.aemeasurable hS).1 h1

end Conclusion

section MeasurableVersion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **The processes of an asymptotically normal experiment can be taken measurable.** If the
experiments are asymptotically normal (`AsymptoticallyNormal`), the processes
`Δₙ,ₕ = log dPₙ,ₕ/dPₙ,₀ + ½‖h‖²` on `{dPₙ,ₕ/dPₙ,₀ > 0}` (and `0` elsewhere) are measurable and
satisfy the three conditions of the definition. In the book `Δₙ,ₕ` is this log-likelihood ratio
(with value `−∞` where the ratio vanishes), so measurability is no loss. The proof: the new
processes agree with any given ones off `{dPₙ,ₕ/dPₙ,₀ = 0}` and a null set, whose probability
tends to zero, so the marginal limits are unchanged (Lemma 1.10.2 (i)). -/
theorem exists_measurable_of_asymptoticallyNormal {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P) :
    ∃ Δ : ∀ n, H → 𝒳 n → ℝ, (∀ n h, Measurable (Δ n h)) ∧
      (∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
        likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2)) ∧
      (∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
        (𝓝 0)) ∧
      ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
        WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
        ∀ a : Fin k → ℝ,
          ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2) := by
  obtain ⟨Δ, hLR, hLR0, hΔ⟩ := hAN
  let Δ' : ∀ n, H → 𝒳 n → ℝ := fun n h x =>
    if 0 < likelihoodRatio (P n h) (P n 0) x then
      Real.log (likelihoodRatio (P n h) (P n 0) x) + ‖h‖ ^ 2 / 2 else 0
  have hagree : ∀ n h x, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2) →
      Δ' n h x = Δ n h x := by
    intro n h x hpos heq
    simp only [Δ', hpos, ↓reduceIte]
    rw [heq, Real.log_exp]
    ring
  refine ⟨Δ', fun n h => ?_, fun n h => Eventually.of_forall fun x hpos => ?_, hLR0,
    fun k hs => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const (measurable_likelihoodRatio _ _))
      ((measurable_likelihoodRatio _ _).log.add_const _) measurable_const
  · simp only [Δ', hpos, ↓reduceIte, add_sub_cancel_right, Real.exp_log hpos]
  obtain ⟨ν, hν, hconv, hlaw⟩ := hΔ k hs
  refine ⟨ν, hν, hconv.of_distTendstoOuterProb fun ε hε => ?_, hlaw⟩
  set A : ∀ n, Fin k → Set (𝒳 n) := fun n j =>
    {x | likelihoodRatio (P n (hs j)) (P n 0) x = 0} with hA
  set N : ∀ n, Fin k → Set (𝒳 n) := fun n j =>
    {x | ¬(0 < likelihoodRatio (P n (hs j)) (P n 0) x →
      likelihoodRatio (P n (hs j)) (P n 0) x = Real.exp (Δ n (hs j) x - ‖hs j‖ ^ 2 / 2))}
    with hN
  have hbound : ∀ n, P n 0 {x | ε < dist (fun j => Δ n (hs j) x) (fun j => Δ' n (hs j) x)} ≤
      ∑ j, P n 0 (A n j) := by
    intro n
    calc _ ≤ P n 0 (⋃ j, (A n j ∪ N n j)) := by
          refine measure_mono fun x hx => ?_
          by_contra hc
          simp only [mem_iUnion, mem_union, not_exists, not_or, hA, hN, mem_ofPred_eq,
            not_not] at hc
          have heq : (fun j => Δ n (hs j) x) = fun j => Δ' n (hs j) x := funext fun j =>
            (hagree n (hs j) x (lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _)
              (Ne.symm (hc j).1)) ((hc j).2 (lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _)
              (Ne.symm (hc j).1)))).symm
          simp only [mem_ofPred_eq, heq, dist_self] at hx
          exact lt_irrefl _ (hε.trans hx)
      _ ≤ ∑ j, P n 0 (A n j ∪ N n j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j, (P n 0 (A n j) + P n 0 (N n j)) :=
          Finset.sum_le_sum fun j _ => measure_union_le _ _
      _ = ∑ j, P n 0 (A n j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show P n 0 (N n j) = 0 from ae_iff.1 (hLR n (hs j)), add_zero]
  have hsum : Tendsto (fun n => ∑ j, P n 0 (A n j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hLR0 (hs j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    hbound

end MeasurableVersion

section Extraction

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- For measurable maps, `Xₙ ⇝ L` (Definition 1.3.3) is convergence of the laws in Mathlib's
topology of weak convergence of probability measures. -/
theorem tendsto_law_of_weakConv {X : ∀ n, Ω n → E} (hX : ∀ n, Measurable (X n))
    {law : ℕ → ProbabilityMeasure E} (hlaw : ∀ n, (law n : Measure E) = (μ n).map (X n))
    {L : ProbabilityMeasure E} (h : WeakConv μ X atTop L) : Tendsto law atTop (𝓝 L) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  refine (h f).congr fun n => ?_
  rw [hlaw n, outerExp_eq_integral (isBoundedMap_comp f (X n))
    (f.continuous.measurable.comp (hX n)),
    integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable]

/-- **Uniform tightness of a weakly convergent sequence** (the converse part of Prohorov's
theorem, used on p. 561), for measurable maps into a Polish space. -/
theorem isTightMeasureSet_range_of_weakConv [SecondCountableTopology E] [CompleteSpace E]
    {X : ∀ n, Ω n → E} (hX : ∀ n, Measurable (X n)) {L : Measure E} [IsProbabilityMeasure L]
    (h : WeakConv μ X atTop L) : IsTightMeasureSet (range fun n => (μ n).map (X n)) := by
  let law : ℕ → ProbabilityMeasure E := fun n => ⟨(μ n).map (X n), inferInstance⟩
  let L' : ProbabilityMeasure E := ⟨L, inferInstance⟩
  have hc :=
    (tendsto_law_of_weakConv hX (law := law) (fun n => rfl) (L := L') h).isCompact_insert_range
  have hcl : IsCompact (closure (range law)) :=
    hc.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hc.isClosed)
  refine (isTightMeasureSet_of_isCompact_closure hcl).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨n, rfl⟩, rfl⟩

/-- **Prohorov's theorem for a pair of weakly convergent sequences of measurable maps** (the
extraction on p. 561): if `Xₙ ⇝ L` in `E` and `Yₙ ⇝ ν` in `F`, both Polish, then
`(Xₙ, Yₙ)` converges weakly along some ultrafilter `U ≤ atTop` (a subnet of `{n}`). -/
theorem exists_weakConv_prodMk_ultrafilter [SecondCountableTopology E] [CompleteSpace E]
    {F : Type*} [MetricSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]
    {X : ∀ n, Ω n → E} {Y : ∀ n, Ω n → F} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) {L : Measure E} [IsProbabilityMeasure L] {ν : Measure F}
    [IsProbabilityMeasure ν] (hXL : WeakConv μ X atTop L) (hYν : WeakConv μ Y atTop ν) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ ∃ M : Measure (E × F),
      IsProbabilityMeasure M ∧ WeakConv μ (fun n x => (X n x, Y n x)) U M := by
  have hXY : ∀ n, Measurable fun x => (X n x, Y n x) := fun n => (hX n).prodMk (hY n)
  let law : ℕ → ProbabilityMeasure (E × F) := fun n =>
    ⟨(μ n).map fun x => (X n x, Y n x), inferInstance⟩
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure (E × F)) : Measure (E × F)) | m ∈ range law} := by
    refine IsTightMeasureSet.prodMk ((isTightMeasureSet_range_of_weakConv hX hXL).subset ?_)
      ((isTightMeasureSet_range_of_weakConv hY hYν).subset ?_)
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (Measure.fst_map_prodMk (hX n) (hY n)).symm⟩
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (Measure.snd_map_prodMk (hX n) (hY n)).symm⟩
  have hc := isCompact_closure_of_isTightMeasureSet htight
  let U := hyperfilter ℕ
  obtain ⟨M, -, hM⟩ := (isCompact_iff_ultrafilter_le_nhds.1 hc) (U.map law) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨U, hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le, M, inferInstance,
    fun f => ?_⟩
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hM f
  refine this.congr fun n => ?_
  show ∫ x, f x ∂((μ n).map fun x => (X n x, Y n x)) = _
  rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp (hXY n)),
    integral_map (hXY n).aemeasurable f.continuous.aestronglyMeasurable]

end Extraction

section Theorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.2 (convolution theorem) for finite-dimensional `H` and measurable maps**
(p. 561; proof, part (a)). Let `H` be finite-dimensional, `B` a separable Banach space, the
experiments asymptotically normal (in the components of `AsymptoticallyNormal`, with measurable
processes `Δₙ,ₕ`, which is no loss by `exists_measurable_of_asymptoticallyNormal`) and the
parameters and estimators regular. If the maps `rₙ(Tₙ − κₙ(0))` are measurable, then the limit
law `L` of `rₙ(Tₙ − κₙ(0))` satisfies the conclusion of the convolution theorem
(`ConvolutionConclusion`): `L = law(G + W)` with `G`, `W` independent, tight and Borel,
`b*G ~ N(0, ‖κ̇*b*‖²)`, and the law of `G` concentrates on `κ̇(H)`. The form with
`AsymptoticallyNormal P` itself is `convolutionConclusion_of_asymptoticallyNormal`.

Compared with the book: `H` is finite-dimensional (part (b) of the book's proof, the passage to
general `H` through the net of finite-dimensional subspaces, is
`convolutionConclusion_of_measurable_general` in
`EmpiricalProcess.Statistics.ConvolutionInfinite`); `B` is separable and the maps are
measurable, so that Prohorov's theorem is Mathlib's (`exists_weakConv_prodMk_ultrafilter`,
which extracts a convergent subnet along an ultrafilter rather than a subsequence); the book
allows non-measurable `Tₙ` and relies on the tightness of `L`. The measurability hypothesis
`hZ` refers to the possibly
discontinuous linear maps `rₙ`; it holds for instance if the `rₙ` are continuous and the `Tₙ`
measurable. -/
theorem convolutionConclusion_of_measurable {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
      (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    (hΔm : ∀ n h, Measurable (Δ n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) :
    ConvolutionConclusion κdot L := by
  have : IsProbabilityMeasure L := hRE.1
  set e := stdOrthonormalBasis ℝ H
  obtain ⟨ν, hν, hνconv, -⟩ := hΔ _ e
  obtain ⟨U, hU, M, hM, hMconv⟩ := exists_weakConv_prodMk_ultrafilter hZ
    (fun n => measurable_pi_iff.2 fun j => hΔm n (e j)) (hRE.2.2 0) hνconv
  exact convolutionConclusion_of_weakConv hLR hLR0 hΔ hRP hRE e hU hMconv

/-- **Theorem 3.12.2 for finite-dimensional `H` and measurable estimators**, with
`AsymptoticallyNormal P` as hypothesis: `convolutionConclusion_of_measurable` applied to the
measurable processes of `exists_measurable_of_asymptoticallyNormal`. Beyond the book's
hypotheses (and finite-dimensional `H`, separable Banach `B`), only measurability of
`rₙ(Tₙ − κₙ(0))` is assumed. -/
theorem convolutionConclusion_of_asymptoticallyNormal {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) :
    ConvolutionConclusion κdot L := by
  obtain ⟨Δ, hΔm, hLR, hLR0, hΔ⟩ := exists_measurable_of_asymptoticallyNormal hAN
  exact convolutionConclusion_of_measurable hLR hLR0 hΔ hΔm hRP hRE hZ

/-- **The display on p. 563 for finite-dimensional `H` and measurable maps**: for a regular
estimator sequence and a subconvex `ℓ`, `liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)`, with the
convolution theorem proved (`convolutionConclusion_of_asymptoticallyNormal`) and the
portmanteau theorem proved (`WeakConv.lintegral_le_liminf_of_lsc`); Anderson's lemma
(Lemma 3.12.4) is a hypothesis here (it is `andersonLemmaStatement`,
`EmpiricalProcess.Statistics.AndersonRisk`). Beyond the book's hypotheses (finite-dimensional
`H`, separable Banach `B`), only measurability of `rₙ(Tₙ − κₙ(0))` is assumed. It is superseded by
`liminf_risk_ge_of_measurable_general` (`EmpiricalProcess.Statistics.ConvolutionInfinite`), which
allows arbitrary `H`. -/
theorem liminf_risk_ge_of_measurable (hand : AndersonLemmaStatement B)
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n 0))) ∂P n 0) atTop := by
  obtain ⟨Ω', mΩ, μ, G, W, hμ, hG, hW, hWt, hind, hGW, hlaw, -⟩ :=
    convolutionConclusion_of_asymptoticallyNormal hAN hRP hRE hZ
  refine ⟨Ω', mΩ, μ, G, hμ, hG, ?_⟩
  have hf : LowerSemicontinuous fun y => ENNReal.ofReal (ℓ y) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hℓ.lowerSemicontinuous
      fun _ _ h => ENNReal.ofReal_le_ofReal h
  have : IsProbabilityMeasure L := hRE.1
  calc ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (ℓ (G ω + W ω)) ∂μ :=
        hand Ω' μ G W ℓ hℓ hG.1 hG.2.1 (fun b => ⟨_, hG.2.2 b⟩) hW hWt hind
    _ = ∫⁻ y, ENNReal.ofReal (ℓ y) ∂L := by
        rw [← hlaw, lintegral_map' hf.measurable.aemeasurable hGW]
    _ ≤ _ := (hRE.2.2 0).lintegral_le_liminf_of_lsc hf

end Theorem

end EmpiricalProcess
