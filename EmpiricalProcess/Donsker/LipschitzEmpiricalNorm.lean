/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzHypotheses
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Donsker.UniformInP
import EmpiricalProcess.Donsker.GlivenkoCantelliReverse
import EmpiricalProcess.Symmetrization.MultiplierCLTConverseL1
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelope
import EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable

/-!
# Lemmas 2.10.16 and 2.10.17 without a square-integrable envelope

van der Vaart and Wellner (2023), §2.10.3, Lemma 2.10.16 (p. 286; all three assertions: in
probability without an envelope moment, and in mean and almost surely under `P* F² < ∞`) and
Lemma 2.10.17 (p. 286, second assertion), as used in the proof of Theorem 2.10.8 (p. 288).

## The empirical `L₂` norms

For a class `𝓖` write `‖h‖ₙ = (ℙₙ h²)^{1/2}` (the norm of the sample vector `evalVec y h`) and
`‖h‖_{P,2}` for the `L₂(P)` norm. The main result of this file is

  `E sup_{h ∈ 𝓗} |‖h‖ₙ − ‖h‖_{P,2}| → 0`  (`tendsto_lintegral_empNormDev`)

for `𝓗 = 𝓖` and for `𝓗 = 𝓖 − 𝓖`, whenever `𝓖` is a countable class of measurable `L₂(P)`
functions that is totally bounded in `L₂(P)` (finite nets inside `𝓖`) and whose Gaussian
multiplier process is asymptotically equicontinuous in mean (`IsGaussMultEquicontinuous`). No
envelope is assumed. The proof rests on the identity, at a fixed sample `y₁, …, yₙ`,

  `E_ξ |∑ᵢ ξᵢ h(yᵢ)| = E|ξ| · √n ‖h‖ₙ`  (`lintegral_enorm_sum_mul_gaussPi`)

for i.i.d. standard normal `ξᵢ`: the empirical norm of a small difference `f − a`
(`‖f − a‖_{P,2} < η`) is bounded by the conditional mean of the multiplier process over the
class `𝓖_η` of such differences. Splitting each `h ∈ 𝓗` at a point of a finite `η`-net
(`empNormDev_le_of_approx`), the deviation is at most the deviations at the finitely many net
points (the law of large numbers in `L₁`, `tendsto_lintegral_normGap`), plus `4 (E|ξ|)⁻¹ n^{-1/2}
E E_ξ ‖∑ ξᵢ δ_{Xᵢ}‖_{𝓖_η}`, plus `4η`.

## Main results

* `tendsto_lintegral_empNormDev_self`, `tendsto_lintegral_empNormDev_diff`: the empirical norms
  converge uniformly in mean over `𝓖` and over `𝓖 − 𝓖`.
* `tendsto_measure_exists_abs_mean_sq_sub_of_gaussMult`: **Lemma 2.10.16, first assertion**
  (`‖ℙₙ − P‖_{𝓖²} → 0` in probability) under the hypotheses above;
  `tendsto_measure_sqDev_of_gaussMult`: the same for `(𝓖 − 𝓖)²`, the form used in the proof of
  Theorem 2.10.8 (p. 288).
* `IsDonskerL2.isGaussMultEquicontinuous_of_integrable`: the multiplier hypothesis for a
  countable `IsDonskerL2` class with an integrable envelope (Lemma 2.3.11 and Lemma 2.9.1).
* `IsDonskerL2.tendsto_measure_exists_abs_mean_sq_sub_of_integrable`,
  `IsDonsker.tendsto_measure_exists_abs_mean_sq_sub`: **Lemma 2.10.16, first assertion, in the
  book's generality** for countable classes: Donsker with `‖P‖_𝓖 < ∞` (no envelope moment).
* `IsDonskerL2.tendsto_lintegral_iSup_abs_mean_sq_sub_of_memLp` and
  `IsDonskerL2.isGlivenkoCantelli_sq_of_memLp`: **Lemma 2.10.16, "in mean" and "almost
  surely"**, under a square-integrable envelope (the book's `P* F² < ∞`);
  `IsDonsker.tendsto_lintegral_iSup_abs_mean_sq_sub_of_memLp` and
  `IsDonsker.isGlivenkoCantelli_sq_of_memLp`: the same in the book's hypotheses.
* `IsDonskerL2.hasSmallL2Entropy_of_integrable`, `IsDonsker.hasSmallL2Entropy`: **Lemma 2.10.17,
  second assertion**, `δ √(log N(δ, 𝓖, L₂(P))) → 0`, for countable Donsker classes with
  `‖P‖_𝓖 < ∞` (no envelope moment).
* Non-vacuity without a square-integrable envelope is in
  `EmpiricalProcess.Donsker.LipschitzDonskerGeneral` (`spikeClass_tendsto_measure_sq`,
  `hasSmallL2Entropy_spikeClass`, for the class of spikes of
  `EmpiricalProcess.Symmetrization.MultiplierEnvelopeExample`, a countably infinite Donsker
  class none of whose envelopes is in `L₂(P)`).

## Deviations from the book (the library's own)

* **Route for Lemma 2.10.16.** The book bounds `|ℙₙ f² − P f²|` through the bounded Lipschitz
  distance between the conditional law of `n^{-1/2} ∑ ξᵢ f(Xᵢ)` and its limit (Problem 2.10.2 and
  the conditional multiplier central limit theorem, Theorem 2.9.6). Here the norms themselves
  are compared, through the Gaussian identity above, a finite net and the law of large numbers,
  and the convergence of the norms is in mean (hence in probability). The hypotheses on `𝓖` are
  the asymptotic equicontinuity in mean of the Gaussian multiplier process and finite `L₂(P)`
  nets inside `𝓖`; for a countable Donsker class with `‖P‖_𝓖 < ∞` both hold
  (`IsDonsker.isDonskerL2`, `IsDonsker.exists_integrable_envelope`, Lemma 2.3.11).
* **Measurability.** Classes are countable with measurable members, so all suprema are
  measurable and outer probabilities are ordinary ones; the book allows arbitrary classes.
* **Lemma 2.10.16 "in mean" and "almost surely"** are proved under a square-integrable envelope,
  as in the book, both for `IsDonskerL2` with an envelope in `L₂(P)` and in the book's
  hypotheses (`IsDonsker`, `P* F² < ∞`; the `IsDonsker.*` forms). For a class with an
  integrable envelope the two Donsker predicates are equivalent (`isDonsker_iff_isDonskerL2'`),
  and an envelope in `L₂(P)` gives `‖P‖_𝓖 < ∞`. "In mean" comes from the convergence in
  probability and uniform integrability (domination by `ℙₙ sup_f f² + P G²`); "almost surely"
  from it by the reverse submartingale of Lemma 2.4.6
  (`isGlivenkoCantelli_of_tendsto_outerLIntegral`), as in the book's reference to Theorem 2.4.3.
* **Lemma 2.10.17.** The second assertion is derived for countable classes as in
  `EmpiricalProcess.Donsker.LipschitzHypotheses` (Sudakov's minoration for the multiplier process
  at a fixed sample, `hasSmallL2Entropy_of_gaussMult`), with the squared deviations from
  Lemma 2.10.16 in the form proved here, so that no square-integrable envelope is needed. The
  book proves it for pre-Gaussian classes with `‖P‖_𝓖 < ∞` through the process `𝔾 + ξ P`; that
  generality is `IsPreGaussian.hasSmallL2Entropy` in `EmpiricalProcess.Donsker.PreGaussianEntropy`
  (by a different route).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open LipschitzTheorem LipschitzGaussianization GaussianComparison
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Sample vectors and the Gaussian identity -/

section SampleNorm

omit [MeasurableSpace 𝒳] in
theorem evalVec_add {n : ℕ} (y : Fin n → 𝒳) (f g : 𝒳 → ℝ) :
    evalVec y (f + g) = evalVec y f + evalVec y g := by
  ext i
  simp [mul_add]

omit [MeasurableSpace 𝒳] in
theorem evalVec_sub {n : ℕ} (y : Fin n → 𝒳) (f g : 𝒳 → ℝ) :
    evalVec y (f - g) = evalVec y f - evalVec y g := by
  ext i
  simp [mul_sub]

omit [MeasurableSpace 𝒳] in
/-- `‖h‖ₙ = (n⁻¹ ∑ᵢ h(yᵢ)²)^{1/2}`. -/
theorem norm_evalVec {n : ℕ} (y : Fin n → 𝒳) (f : 𝒳 → ℝ) :
    ‖evalVec y f‖ = √((n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalVec_apply, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

omit [MeasurableSpace 𝒳] in
theorem enorm_evalVec_eq_ofReal_sqrt {n : ℕ} (y : Fin n → 𝒳) (f : 𝒳 → ℝ) :
    ‖evalVec y f‖ₑ = ENNReal.ofReal √((n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2) := by
  rw [← ofReal_norm, norm_evalVec]

theorem measurable_enorm_evalVec {f : 𝒳 → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => ‖evalVec y f‖ₑ := by
  simp_rw [enorm_evalVec_eq_ofReal_sqrt]
  exact ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      (hf.comp (measurable_pi_apply i)).pow_const 2)))

omit [MeasurableSpace 𝒳] in
/-- **The Gaussian identity at a fixed sample** (the observation of vdV&W (2023), p. 285, that
`n^{-1/2} ∑ ξᵢ h(yᵢ)` is `N(0, ℙₙ h²)`): `E_ξ |∑ᵢ ξᵢ h(yᵢ)| = (∑ᵢ h(yᵢ)²)^{1/2} E|ξ|`. -/
theorem lintegral_enorm_sum_mul_gaussPi {n : ℕ} (y : Fin n → 𝒳) (h : 𝒳 → ℝ) :
    ∫⁻ ξ, ‖∑ i, ξ i * h (y i)‖ₑ ∂gaussPi (Fin n) =
      ENNReal.ofReal √(∑ i, h (y i) ^ 2) * gaussAbsMean := by
  have hS : 0 ≤ ∑ i, h (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm : Measurable fun ξ : Fin n → ℝ => ∑ i, ξ i * h (y i) := by fun_prop
  calc ∫⁻ ξ, ‖∑ i, ξ i * h (y i)‖ₑ ∂gaussPi (Fin n)
      = ∫⁻ x, ‖x‖ₑ ∂(gaussPi (Fin n)).map fun ξ => ∑ i, ξ i * h (y i) :=
        (lintegral_map (by fun_prop) hm).symm
    _ = ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 1).map fun z => √((∑ i, h (y i) ^ 2).toNNReal : ℝ) * z := by
        rw [map_sum_mul_gaussPi, gaussianReal_eq_map_sqrt_mul]
    _ = ∫⁻ z, ‖√((∑ i, h (y i) ^ 2).toNNReal : ℝ) * z‖ₑ ∂gaussianReal 0 1 :=
        lintegral_map (by fun_prop) (by fun_prop)
    _ = _ := by
        simp_rw [eNorm_mul]
        rw [lintegral_const_mul _ (by fun_prop), Real.coe_toNNReal _ hS,
          Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
        rfl

omit [MeasurableSpace 𝒳] in
/-- **Empirical norms through the multiplier process**: at a fixed sample,
`E|ξ| sup_{h ∈ 𝓗} ‖h‖ₙ ≤ n^{-1/2} E_ξ ‖∑ᵢ ξᵢ δ_{yᵢ}‖_𝓗`. -/
theorem gaussAbsMean_mul_iSup_enorm_evalVec_le (𝓗 : Set (𝒳 → ℝ)) {n : ℕ} (y : Fin n → 𝒳) :
    gaussAbsMean * (⨆ h ∈ 𝓗, ‖evalVec y h‖ₑ) ≤
      (ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, wSup 𝓗 ξ y ∂gaussPi (Fin n) := by
  simp_rw [ENNReal.mul_iSup]
  refine iSup₂_le fun h hh => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [enorm_evalVec_eq_ofReal_sqrt]
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : 0 ≤ ∑ i, h (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : ‖evalVec y h‖ₑ = (ENNReal.ofReal √(n : ℝ))⁻¹ * ENNReal.ofReal √(∑ i, h (y i) ^ 2) := by
    rw [enorm_evalVec_eq_ofReal_sqrt, Real.sqrt_mul (inv_nonneg.2 hn'.le), Real.sqrt_inv,
      ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hn')]
  calc gaussAbsMean * ‖evalVec y h‖ₑ
      = (ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, ‖∑ i, ξ i * h (y i)‖ₑ ∂gaussPi (Fin n) := by
        rw [he, lintegral_enorm_sum_mul_gaussPi]; ring
    _ ≤ _ := by
        gcongr with ξ
        exact le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓗) => ‖∑ i, ξ i * h (y i)‖ₑ) h hh le_rfl

end SampleNorm

/-! ### The deviation of the empirical norms -/

section NormGap

/-- `|‖h‖ₙ − ‖h‖_{P,2}|` at the sample `y`, in `[0, ∞]`. -/
noncomputable def normGap (P : Measure 𝒳) (h : 𝒳 → ℝ) {n : ℕ} (y : Fin n → 𝒳) : ℝ≥0∞ :=
  (‖evalVec y h‖ₑ - eLpNorm h 2 P) + (eLpNorm h 2 P - ‖evalVec y h‖ₑ)

/-- `sup_{h ∈ 𝓗} |‖h‖ₙ − ‖h‖_{P,2}|` at the sample `y`. -/
noncomputable def empNormDev (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) {n : ℕ} (y : Fin n → 𝒳) :
    ℝ≥0∞ :=
  ⨆ h ∈ 𝓗, normGap P h y

theorem measurable_normGap (P : Measure 𝒳) {h : 𝒳 → ℝ} (hh : Measurable h) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => normGap P h y :=
  ((measurable_enorm_evalVec hh n).sub measurable_const).add
    (measurable_const.sub (measurable_enorm_evalVec hh n))

theorem measurable_empNormDev (P : Measure 𝒳) {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => empNormDev P 𝓗 y :=
  Measurable.biSup _ hc fun h hh => measurable_normGap P (hm h hh) n

/-- The elementary inequality behind `normGap_le_of_eq_add_sub`: if `a, a'` and `b, b'` are
within `r` and `s` of each other, `|a − b| ≤ |a' − b'| + 2r + 2s` in `[0, ∞]`. -/
theorem tsub_add_tsub_le_of_le {a b a' b' r s : ℝ≥0∞} (ha : a ≤ a' + r) (ha' : a' ≤ a + r)
    (hb : b ≤ b' + s) (hb' : b' ≤ b + s) :
    (a - b) + (b - a) ≤ (a' - b') + (b' - a') + 2 * r + 2 * s := by
  have h1 : a - b ≤ (a' - b') + r + s := by
    rw [tsub_le_iff_right]
    calc a ≤ a' + r := ha
      _ ≤ (a' - b') + b' + r := by gcongr; exact le_tsub_add
      _ ≤ (a' - b') + (b + s) + r := by gcongr
      _ = (a' - b') + r + s + b := by ring
  have h2 : b - a ≤ (b' - a') + s + r := by
    rw [tsub_le_iff_right]
    calc b ≤ b' + s := hb
      _ ≤ (b' - a') + a' + s := by gcongr; exact le_tsub_add
      _ ≤ (b' - a') + (a + r) + s := by gcongr
      _ = (b' - a') + s + r + a := by ring
  calc (a - b) + (b - a) ≤ ((a' - b') + r + s) + ((b' - a') + s + r) := add_le_add h1 h2
    _ = _ := by ring

/-- **The deviation at `h = t + (d₁ − d₂)`**: `|‖h‖ₙ − ‖h‖_{P,2}| ≤ |‖t‖ₙ − ‖t‖_{P,2}| +
2 (‖d₁‖ₙ + ‖d₂‖ₙ) + 2 (‖d₁‖_{P,2} + ‖d₂‖_{P,2})`. -/
theorem normGap_le_of_eq_add_sub {P : Measure 𝒳} {h t d₁ d₂ : 𝒳 → ℝ}
    (hh : h = t + (d₁ - d₂)) {n : ℕ} (y : Fin n → 𝒳) :
    normGap P h y ≤ normGap P t y + 2 * (‖evalVec y d₁‖ₑ + ‖evalVec y d₂‖ₑ) +
      2 * (eLpNorm d₁ 2 P + eLpNorm d₂ 2 P) := by
  subst hh
  set r := d₁ - d₂ with hrdef
  have her : ‖evalVec y r‖ₑ ≤ ‖evalVec y d₁‖ₑ + ‖evalVec y d₂‖ₑ := by
    rw [hrdef, evalVec_sub]; exact eNorm_sub_le
  have hpr : eLpNorm r 2 P ≤ eLpNorm d₁ 2 P + eLpNorm d₂ 2 P :=
    eLpNorm_sub_le one_le_two
  have key := tsub_add_tsub_le_of_le (a := ‖evalVec y (t + r)‖ₑ) (b := eLpNorm (t + r) 2 P)
    (a' := ‖evalVec y t‖ₑ) (b' := eLpNorm t 2 P) (r := ‖evalVec y r‖ₑ) (s := eLpNorm r 2 P)
    (by rw [evalVec_add]; exact eNorm_add_le _ _)
    (by
      have : evalVec y t = evalVec y (t + r) - evalVec y r := by
        rw [evalVec_add, add_sub_cancel_right]
      rw [this]; exact eNorm_sub_le)
    (eLpNorm_add_le one_le_two)
    (by
      calc eLpNorm t 2 P = eLpNorm ((t + r) - r) 2 P := by rw [add_sub_cancel_right]
        _ ≤ _ := eLpNorm_sub_le one_le_two)
  refine key.trans ?_
  unfold normGap
  gcongr

/-- **Splitting at a finite net** (deterministic, at a fixed sample): if every `h ∈ 𝓗` is
`t + (d₁ − d₂)` with `t` in a finite set `T` and `d₁, d₂ ∈ D`, `‖d‖_{P,2} ≤ η` on `D`, then
`sup_{𝓗} |‖h‖ₙ − ‖h‖_{P,2}| ≤ ∑_{t ∈ T} |‖t‖ₙ − ‖t‖_{P,2}| + 4 sup_{d ∈ D} ‖d‖ₙ + 4η`. -/
theorem empNormDev_le_of_approx {P : Measure 𝒳} {𝓗 D : Set (𝒳 → ℝ)} {T : Finset (𝒳 → ℝ)}
    {η : ℝ≥0∞} (hDη : ∀ d ∈ D, eLpNorm d 2 P ≤ η)
    (happrox : ∀ h ∈ 𝓗, ∃ t ∈ T, ∃ d₁ ∈ D, ∃ d₂ ∈ D, h = t + (d₁ - d₂)) {n : ℕ}
    (y : Fin n → 𝒳) :
    empNormDev P 𝓗 y ≤ ∑ t ∈ T, normGap P t y + 4 * (⨆ d ∈ D, ‖evalVec y d‖ₑ) + 4 * η := by
  refine iSup₂_le fun h hh => ?_
  obtain ⟨t, ht, d₁, hd₁, d₂, hd₂, rfl⟩ := happrox h hh
  set S := ⨆ d ∈ D, ‖evalVec y d‖ₑ
  have hS₁ : ‖evalVec y d₁‖ₑ ≤ S := le_iSup₂_of_le (f := fun d (_ : d ∈ D) => ‖evalVec y d‖ₑ)
    d₁ hd₁ le_rfl
  have hS₂ : ‖evalVec y d₂‖ₑ ≤ S := le_iSup₂_of_le (f := fun d (_ : d ∈ D) => ‖evalVec y d‖ₑ)
    d₂ hd₂ le_rfl
  have hsum : normGap P t y ≤ ∑ t ∈ T, normGap P t y :=
    Finset.single_le_sum (f := fun t => normGap P t y) (fun _ _ => zero_le) ht
  refine (normGap_le_of_eq_add_sub rfl y).trans ?_
  calc normGap P t y + 2 * (‖evalVec y d₁‖ₑ + ‖evalVec y d₂‖ₑ) +
        2 * (eLpNorm d₁ 2 P + eLpNorm d₂ 2 P)
      ≤ ∑ t ∈ T, normGap P t y + 2 * (S + S) + 2 * (η + η) := by
        gcongr
        · exact hDη _ hd₁
        · exact hDη _ hd₂
    _ = _ := by ring

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The splitting bound in mean**: under the hypotheses of `empNormDev_le_of_approx` with a
countable class `D` of measurable functions,
`E sup_{𝓗} |‖h‖ₙ − ‖h‖_{P,2}| ≤ ∑_{t ∈ T} E |‖t‖ₙ − ‖t‖_{P,2}| +
4 (E|ξ|)⁻¹ n^{-1/2} E_ξ E_X ‖∑ᵢ ξᵢ δ_{Xᵢ}‖_D + 4η`. -/
theorem lintegral_empNormDev_le {𝓗 D : Set (𝒳 → ℝ)} {T : Finset (𝒳 → ℝ)}
    (hT : ∀ t ∈ T, Measurable t) (hDc : D.Countable) (hD : ∀ d ∈ D, Measurable d)
    {η : ℝ≥0∞} (hDη : ∀ d ∈ D, eLpNorm d 2 P ≤ η)
    (happrox : ∀ h ∈ 𝓗, ∃ t ∈ T, ∃ d₁ ∈ D, ∃ d₂ ∈ D, h = t + (d₁ - d₂)) (n : ℕ) :
    ∫⁻ y, empNormDev P 𝓗 y ∂(Measure.pi fun _ : Fin n => P) ≤
      ∑ t ∈ T, ∫⁻ y, normGap P t y ∂(Measure.pi fun _ : Fin n => P) +
        4 * (gaussAbsMean⁻¹ * ((ENNReal.ofReal √(n : ℝ))⁻¹ *
          ∫⁻ ξ, weightedMean P D ξ ∂gaussPi (Fin n))) + 4 * η := by
  set Pn := Measure.pi fun _ : Fin n => P
  set W : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ∫⁻ ξ, wSup D ξ y ∂gaussPi (Fin n)
  have hWm : Measurable W :=
    (measurable_wSup (Ω := (Fin n → 𝒳) × (Fin n → ℝ)) hDc hD
      (fun i => (measurable_pi_apply i).comp measurable_snd)
      (fun i => (measurable_pi_apply i).comp measurable_fst)).lintegral_prod_right'
  have hswap : ∫⁻ y, W y ∂Pn = ∫⁻ ξ, weightedMean P D ξ ∂gaussPi (Fin n) := by
    have hW : Measurable fun q : (Fin n → ℝ) × (Fin n → 𝒳) => wSup D q.1 q.2 :=
      measurable_wSup hDc hD (fun i => (measurable_pi_apply i).comp measurable_fst)
        (fun i => (measurable_pi_apply i).comp measurable_snd)
    simp only [W, weightedMean]
    exact (lintegral_lintegral_swap hW.aemeasurable).symm
  set c : ℝ≥0∞ := (ENNReal.ofReal √(n : ℝ))⁻¹
  have hpt : ∀ y : Fin n → 𝒳, empNormDev P 𝓗 y ≤
      ∑ t ∈ T, normGap P t y + (4 * (gaussAbsMean⁻¹ * (c * W y)) + 4 * η) := by
    intro y
    have hS : (⨆ d ∈ D, ‖evalVec y d‖ₑ) ≤ gaussAbsMean⁻¹ * (c * W y) := by
      calc (⨆ d ∈ D, ‖evalVec y d‖ₑ)
          = gaussAbsMean⁻¹ * (gaussAbsMean * ⨆ d ∈ D, ‖evalVec y d‖ₑ) :=
            (ENNReal.inv_mul_cancel_left gaussAbsMean_ne_zero gaussAbsMean_ne_top).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (gaussAbsMean_mul_iSup_enorm_evalVec_le D y) zero_le
    refine (empNormDev_le_of_approx hDη happrox y).trans ?_
    rw [add_assoc]
    gcongr
  have hsm : Measurable fun y : Fin n → 𝒳 => ∑ t ∈ T, normGap P t y :=
    Finset.measurable_sum _ fun t ht => measurable_normGap P (hT t ht) n
  calc ∫⁻ y, empNormDev P 𝓗 y ∂Pn
      ≤ ∫⁻ y, ∑ t ∈ T, normGap P t y + (4 * (gaussAbsMean⁻¹ * (c * W y)) + 4 * η) ∂Pn :=
        lintegral_mono hpt
    _ = ∑ t ∈ T, ∫⁻ y, normGap P t y ∂Pn + (4 * (gaussAbsMean⁻¹ * (c * ∫⁻ y, W y ∂Pn)) +
          4 * η) := by
        rw [lintegral_add_left hsm,
          lintegral_finsetSum _ fun t ht => measurable_normGap P (hT t ht) n,
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ ((hWm.const_mul _).const_mul _),
          lintegral_const_mul _ (hWm.const_mul _), lintegral_const_mul _ hWm]
    _ = _ := by rw [hswap, add_assoc]

end NormGap

/-! ### The law of large numbers in `L₁` and the deviation at one function -/

section LLN

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The law of large numbers in `L₁(Pⁿ)`**: `E|ℙₙ g − P g| → 0` for an integrable `g`
(Mathlib's `strong_law_Lp` on `(𝒳^∞, P^∞)`, transferred to `Pⁿ`). -/
theorem tendsto_lintegral_enorm_mean_sub {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hgi : Integrable g P) :
    Tendsto (fun n : ℕ => ∫⁻ y, ‖(n : ℝ)⁻¹ * ∑ i, g (y i) - ∫ x, g x ∂P‖ₑ
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  set X : ℕ → (ℕ → 𝒳) → ℝ := fun i ω => g (ω i) with hXdef
  have hind : Pairwise fun i j => IndepFun (X i) (X j) (canonLaw P) := fun i j hij =>
    ((iIndepFun_canonSample P).comp (fun _ => g) (fun _ => hgm)).indepFun hij
  have hid : ∀ i, IdentDistrib (X i) (X 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P i).comp hgm
  have hX0 : MemLp (X 0) 1 (canonLaw P) :=
    memLp_one_iff_integrable.2 (integrable_comp_eval_canonLaw P hgi 0)
  have hslln := strong_law_Lp le_rfl ENNReal.one_ne_top X hX0 hind hid
  have hmean : ∫ ω, X 0 ω ∂canonLaw P = ∫ x, g x ∂P :=
    integral_comp_eval_canonLaw P hgm.aestronglyMeasurable 0
  rw [hmean] at hslln
  refine hslln.congr fun n => ?_
  have hpi := map_sample_eq_pi (P := P) measurable_canonSample (iIndepFun_canonSample P)
    (map_canonSample P) n
  have hFm : Measurable fun y : Fin n → 𝒳 => ‖(n : ℝ)⁻¹ * ∑ i, g (y i) - ∫ x, g x ∂P‖ₑ :=
    ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hgm.comp (measurable_pi_apply i))).sub_const _).eNorm
  rw [eLpNorm_one_eq_lintegral_eNorm, ← hpi,
    lintegral_map hFm (measurable_pi_iff.2 fun i => measurable_canonSample (i : ℕ))]
  congr 1
  funext ω
  simp only [hXdef, smul_eq_mul, canonSample]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (ω i)) n]
  refine Measurable.aestronglyMeasurable ?_
  simp only [hXdef, smul_eq_mul]
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    hgm.comp (measurable_pi_apply i))).sub_const _

/-- `|√u − √v| ≤ √|u − v|` for `u, v ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |√u - √v| ≤ √|u - v| := by
  refine Real.abs_le_sqrt ?_
  have hu' := Real.sq_sqrt hu
  have hv' := Real.sq_sqrt hv
  have hp := Real.sqrt_nonneg u
  have hq := Real.sqrt_nonneg v
  rcases le_total (√u) (√v) with h | h
  · rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  · rw [abs_of_nonneg (by nlinarith)]
    nlinarith

/-- `|√u − √v| ≤ ε + |u − v|/ε` in `[0, ∞]`. -/
theorem ofReal_abs_sqrt_sub_le {u v ε : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hε : 0 < ε) :
    ENNReal.ofReal |√u - √v| ≤ ENNReal.ofReal ε + (ENNReal.ofReal ε)⁻¹ * ‖u - v‖ₑ := by
  have h1 := abs_sqrt_sub_sqrt_le hu hv
  have h2 : √|u - v| ≤ ε + |u - v| / ε := by
    rcases le_total (√|u - v|) ε with h | h
    · have : 0 ≤ |u - v| / ε := div_nonneg (abs_nonneg _) hε.le
      linarith
    · have hs := Real.sq_sqrt (abs_nonneg (u - v))
      have : √|u - v| ≤ |u - v| / ε := by
        rw [le_div_iff₀ hε]
        nlinarith [Real.sqrt_nonneg |u - v|]
      linarith
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_inv_of_pos hε,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hε.le), ← ENNReal.ofReal_add hε.le
      (mul_nonneg (inv_nonneg.2 hε.le) (abs_nonneg _))]
  refine ENNReal.ofReal_le_ofReal (h1.trans (h2.trans (le_of_eq ?_)))
  rw [div_eq_inv_mul]

omit [IsProbabilityMeasure P] in
/-- `|‖h‖ₙ − ‖h‖_{P,2}| = |(ℙₙ h²)^{1/2} − (P h²)^{1/2}|` for `h ∈ L₂(P)`. -/
theorem normGap_eq_ofReal {h : 𝒳 → ℝ} (hh : MemLp h 2 P) {n : ℕ} (y : Fin n → 𝒳) :
    normGap P h y = ENNReal.ofReal |√((n : ℝ)⁻¹ * ∑ i, h (y i) ^ 2) - √(∫ x, h x ^ 2 ∂P)| := by
  rw [normGap, enorm_evalVec_eq_ofReal_sqrt, eLpNorm_two_eq_ofReal_sqrt hh]
  set a := √((n : ℝ)⁻¹ * ∑ i, h (y i) ^ 2)
  set b := √(∫ x, h x ^ 2 ∂P)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_sub _ ha]
  rcases le_total a b with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add, abs_of_nonpos (by linarith), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (show b - a ≤ 0 by linarith), add_zero,
      abs_of_nonneg (by linarith)]

/-- **The empirical norm of one square-integrable function converges in mean**:
`E |‖t‖ₙ − ‖t‖_{P,2}| → 0` for measurable `t ∈ L₂(P)` (the law of large numbers in `L₁` for
`t²` and `|√u − √v| ≤ ε + |u − v|/ε`). -/
theorem tendsto_lintegral_normGap {t : 𝒳 → ℝ} (htm : Measurable t) (ht2 : MemLp t 2 P) :
    Tendsto (fun n : ℕ => ∫⁻ y, normGap P t y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := by
  have hLLN := tendsto_lintegral_enorm_mean_sub (P := P) (g := fun x => t x ^ 2)
    (htm.pow_const 2) ht2.integrable_sq
  refine tendsto_zero_of_forall_eventually_le_ofReal fun ε hε => ?_
  set e : ℝ := ε / 2 with hedef
  have he : 0 < e := by positivity
  have hee : ENNReal.ofReal e * ENNReal.ofReal e ≠ 0 := by
    rw [← ENNReal.ofReal_mul he.le]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hLLN) _ (pos_iff_ne_zero.2 hee)] with n hn
  have hI0 : 0 ≤ ∫ x, t x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have hpt : ∀ y : Fin n → 𝒳, normGap P t y ≤ ENNReal.ofReal e + (ENNReal.ofReal e)⁻¹ *
      ‖(n : ℝ)⁻¹ * ∑ i, t (y i) ^ 2 - ∫ x, t x ^ 2 ∂P‖ₑ := fun y => by
    rw [normGap_eq_ofReal ht2]
    exact ofReal_abs_sqrt_sub_le (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)) hI0 he
  have hYm : Measurable fun y : Fin n → 𝒳 => ‖(n : ℝ)⁻¹ * ∑ i, t (y i) ^ 2 - ∫ x, t x ^ 2 ∂P‖ₑ :=
    ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (htm.comp (measurable_pi_apply i)).pow_const 2)).sub_const _).eNorm
  have heinv : (ENNReal.ofReal e)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 he).ne'
  calc ∫⁻ y, normGap P t y ∂(Measure.pi fun _ : Fin n => P)
      ≤ ∫⁻ y, ENNReal.ofReal e + (ENNReal.ofReal e)⁻¹ *
          ‖(n : ℝ)⁻¹ * ∑ i, t (y i) ^ 2 - ∫ x, t x ^ 2 ∂P‖ₑ ∂(Measure.pi fun _ : Fin n => P) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal e + (ENNReal.ofReal e)⁻¹ * ∫⁻ y,
          ‖(n : ℝ)⁻¹ * ∑ i, t (y i) ^ 2 - ∫ x, t x ^ 2 ∂P‖ₑ
            ∂(Measure.pi fun _ : Fin n => P) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ heinv]
    _ ≤ ENNReal.ofReal e + (ENNReal.ofReal e)⁻¹ * (ENNReal.ofReal e * ENNReal.ofReal e) := by
        gcongr
    _ = ENNReal.ofReal e + ENNReal.ofReal e := by
        rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.2 he).ne' ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add he.le he.le, hedef, add_halves]

end LLN

/-! ### Uniform convergence of the empirical norms -/

section Uniform

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem measurable_of_mem_closeDiffs {𝓖 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓖, Measurable f) {δ : ℝ}
    {d : 𝒳 → ℝ} (hd : d ∈ closeDiffs P 𝓖 δ) : Measurable d := by
  obtain ⟨p, ⟨hp1, hp2, -⟩, rfl⟩ := hd
  exact (hm _ hp1).sub (hm _ hp2)

omit [IsProbabilityMeasure P] in
theorem eLpNorm_le_of_mem_closeDiffs {𝓖 : Set (𝒳 → ℝ)} {δ : ℝ} {d : 𝒳 → ℝ}
    (hd : d ∈ closeDiffs P 𝓖 δ) : eLpNorm d 2 P ≤ ENNReal.ofReal δ := by
  obtain ⟨p, ⟨-, -, hp⟩, rfl⟩ := hd
  exact hp.le

/-- **Uniform convergence in mean of the empirical norms** (general form). Let `𝓖` be a countable
class of measurable functions whose Gaussian multiplier process is asymptotically
equicontinuous in mean (`IsGaussMultEquicontinuous`), and let `𝓗` be a class such that for
every `η > 0` each `h ∈ 𝓗` is `t + (d₁ − d₂)` with `t` in a finite set of measurable `L₂(P)`
functions and `d₁, d₂ ∈ 𝓖_η = {f − g : f, g ∈ 𝓖, ‖f − g‖_{P,2} < η}`. Then
`E sup_{h ∈ 𝓗} |‖h‖ₙ − ‖h‖_{P,2}| → 0`. No envelope is assumed. -/
theorem tendsto_lintegral_empNormDev {𝓖 𝓗 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) (hA : IsGaussMultEquicontinuous P 𝓖)
    (happrox : ∀ η : ℝ, 0 < η → ∃ T : Finset (𝒳 → ℝ), (∀ t ∈ T, Measurable t ∧ MemLp t 2 P) ∧
      ∀ h ∈ 𝓗, ∃ t ∈ T, ∃ d₁ ∈ closeDiffs P 𝓖 η, ∃ d₂ ∈ closeDiffs P 𝓖 η,
        h = t + (d₁ - d₂)) :
    Tendsto (fun n : ℕ => ∫⁻ y, empNormDev P 𝓗 y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le_ofReal fun ε hε => ?_
  set c : ℝ≥0∞ := gaussAbsMean⁻¹
  have hc' : c ≠ ⊤ := ENNReal.inv_ne_top.2 gaussAbsMean_ne_zero
  have hε3 : 0 < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by positivity)
  have hofReal0 : Tendsto (fun e : ℝ => ENNReal.ofReal e) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun e : ℝ => 4 * (c * ENNReal.ofReal e)) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 4)
      (ENNReal.Tendsto.const_mul (a := c) hofReal0 (Or.inr hc')) (Or.inr ENNReal.ofNat_ne_top)
    simpa using this
  obtain ⟨ε₁, hε₁b, hε₁⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h1) _ hε3).and self_mem_nhdsWithin).exists
  have hε₁0 : 0 < ε₁ := hε₁
  obtain ⟨δ, hδ, hev⟩ := hA ε₁ hε₁0
  set η : ℝ := min δ (ε / 12) with hηdef
  have hη : 0 < η := lt_min hδ (by positivity)
  obtain ⟨T, hT, hTapprox⟩ := happrox η hη
  have hsum : Tendsto (fun n : ℕ => ∑ t ∈ T,
      ∫⁻ y, normGap P t y ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
    have := tendsto_finsetSum T fun t ht => tendsto_lintegral_normGap (P := P) (hT t ht).1
      (hT t ht).2
    simpa using this
  filter_upwards [hev, (ENNReal.tendsto_nhds_zero.1 hsum) _ hε3] with n hn hnT
  refine (lintegral_empNormDev_le (fun t ht => (hT t ht).1) (closeDiffs_countable P hc η)
    (fun d hd => measurable_of_mem_closeDiffs hm hd) (fun d hd => eLpNorm_le_of_mem_closeDiffs hd)
    hTapprox n).trans ?_
  have hW : (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, weightedMean P (closeDiffs P 𝓖 η) ξ ∂gaussPi (Fin n) ≤ ENNReal.ofReal ε₁ := by
    refine le_trans ?_ hn
    gcongr with ξ
    exact weightedMean_mono_class P (closeDiffs_mono P 𝓖 (min_le_left _ _)) ξ
  have hmid : 4 * (c * ((ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, weightedMean P (closeDiffs P 𝓖 η) ξ ∂gaussPi (Fin n))) ≤ ENNReal.ofReal (ε / 3) :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW zero_le) zero_le) hε₁b
  have hη4 : 4 * ENNReal.ofReal η ≤ ENNReal.ofReal (ε / 3) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right δ (ε / 12)])
  calc _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
        add_le_add (add_le_add hnT hmid) hη4
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Uniform convergence in mean of the empirical norms over `𝓖`**: for a countable class of
measurable `L₂(P)` functions with finite `L₂(P)`-nets inside the class and an asymptotically
equicontinuous Gaussian multiplier process in mean, `E sup_{f ∈ 𝓖} |‖f‖ₙ − ‖f‖_{P,2}| → 0`. -/
theorem tendsto_lintegral_empNormDev_self {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) (h2 : ∀ f ∈ 𝓖, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hA : IsGaussMultEquicontinuous P 𝓖) :
    Tendsto (fun n : ℕ => ∫⁻ y, empNormDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := by
  refine tendsto_lintegral_empNormDev hc hm hA fun η hη => ?_
  obtain ⟨S, hS, hSnet⟩ := hnet η hη
  refine ⟨S, fun t ht => ⟨hm t (hS ht), h2 t (hS ht)⟩, fun f hf => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hSnet f hf
  have h0 : eLpNorm (a - a) 2 P < ENNReal.ofReal η := by
    rw [sub_self, eLpNorm_zero]; exact ENNReal.ofReal_pos.2 hη
  exact ⟨a, ha, f - a, ⟨(f, a), ⟨hf, hS ha, hfa⟩, rfl⟩, a - a, ⟨(a, a), ⟨hS ha, hS ha, h0⟩, rfl⟩,
    by rw [sub_self, sub_zero, add_sub_cancel]⟩

/-- **Uniform convergence in mean of the empirical norms over `𝓖 − 𝓖`**: under the hypotheses
of `tendsto_lintegral_empNormDev_self`,
`E sup_{f, g ∈ 𝓖} |‖f − g‖ₙ − ‖f − g‖_{P,2}| → 0`. -/
theorem tendsto_lintegral_empNormDev_diff {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) (h2 : ∀ f ∈ 𝓖, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hA : IsGaussMultEquicontinuous P 𝓖) :
    Tendsto (fun n : ℕ => ∫⁻ y, empNormDev P (image2 (fun f g => f - g) 𝓖 𝓖) y
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  classical
  refine tendsto_lintegral_empNormDev hc hm hA fun η hη => ?_
  obtain ⟨S, hS, hSnet⟩ := hnet η hη
  refine ⟨Finset.image₂ (fun a b => a - b) S S, fun t ht => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 ht
    exact ⟨(hm a (hS ha)).sub (hm b (hS hb)), (h2 a (hS ha)).sub (h2 b (hS hb))⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨a, ha, hfa⟩ := hSnet f hf
    obtain ⟨b, hb, hgb⟩ := hSnet g hg
    exact ⟨a - b, Finset.mem_image₂_of_mem ha hb, f - a, ⟨(f, a), ⟨hf, hS ha, hfa⟩, rfl⟩,
      g - b, ⟨(g, b), ⟨hg, hS hb, hgb⟩, rfl⟩, by beta_reduce; abel⟩

end Uniform

/-! ### Lemma 2.10.16: the squares in probability -/

section Squares

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- `|ℙₙ h² − P h²| ≤ d (d + 2B)` with `d = |‖h‖ₙ − ‖h‖_{P,2}|` when `‖h‖_{P,2} ≤ B`. -/
theorem enorm_mean_sq_sub_le_normGap {h : 𝒳 → ℝ} (hh : MemLp h 2 P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : eLpNorm h 2 P ≤ ENNReal.ofReal B) {n : ℕ} (y : Fin n → 𝒳) :
    ‖(n : ℝ)⁻¹ * ∑ i, h (y i) ^ 2 - ∫ x, h x ^ 2 ∂P‖ₑ ≤
      normGap P h y * (normGap P h y + 2 * ENNReal.ofReal B) := by
  rw [normGap_eq_ofReal hh]
  set u := (n : ℝ)⁻¹ * ∑ i, h (y i) ^ 2
  set v := ∫ x, h x ^ 2 ∂P
  have hu : 0 ≤ u := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hv : 0 ≤ v := integral_nonneg fun x => sq_nonneg _
  have hqB : √v ≤ B := by
    rw [eLpNorm_two_eq_ofReal_sqrt hh] at hB
    exact (ENNReal.ofReal_le_ofReal_iff hB0).1 hB
  set p := √u
  set q := √v
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hreal : |u - v| ≤ |p - q| * (|p - q| + 2 * B) := by
    have hu' : u = p ^ 2 := (Real.sq_sqrt hu).symm
    have hv' : v = q ^ 2 := (Real.sq_sqrt hv).symm
    have hfac : |u - v| = |p - q| * (p + q) := by
      rw [hu', hv', sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hp hq), mul_comm]
    rw [hfac]
    have : p + q ≤ |p - q| + 2 * B := by
      have := le_abs_self (p - q)
      linarith
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  rw [Real.eNorm_eq_ofReal_abs]
  calc ENNReal.ofReal |u - v| ≤ ENNReal.ofReal (|p - q| * (|p - q| + 2 * B)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_add (abs_nonneg _) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

omit [IsProbabilityMeasure P] in
/-- **From the norms to the squares, in probability**: for a countable class `𝓗` of measurable
`L₂(P)` functions with `‖h‖_{P,2} ≤ B`, if `E sup_{𝓗} |‖h‖ₙ − ‖h‖_{P,2}| → 0`, then
`sup_{h ∈ 𝓗} |ℙₙ h² − P h²| → 0` in probability (Markov's inequality). -/
theorem tendsto_measure_lt_iSup_enorm_mean_sq_sub {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (h2 : ∀ h ∈ 𝓗, MemLp h 2 P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ h ∈ 𝓗, eLpNorm h 2 P ≤ ENNReal.ofReal B)
    (hdev : Tendsto (fun n : ℕ => ∫⁻ y, empNormDev P 𝓗 y ∂(Measure.pi fun _ : Fin n => P))
      atTop (𝓝 0))
    {η : ℝ≥0∞} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
      {y | η < ⨆ h ∈ 𝓗, ‖(n : ℝ)⁻¹ * ∑ i, h (y i) ^ 2 - ∫ x, h x ^ 2 ∂P‖ₑ}) atTop (𝓝 0) := by
  by_cases hηt : η = ⊤
  · subst hηt
    simp
  set e := η.toReal
  have he : 0 < e := ENNReal.toReal_pos hη.ne' hηt
  set θ : ℝ := min 1 (e / (2 * (1 + 2 * B))) with hθdef
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hθe : θ * (θ + 2 * B) < e := by
    have h1 : θ ≤ 1 := min_le_left _ _
    have h2' : θ ≤ e / (2 * (1 + 2 * B)) := min_le_right _ _
    have h3 : θ * (θ + 2 * B) ≤ θ * (1 + 2 * B) := by gcongr
    have h4 : θ * (2 * (1 + 2 * B)) ≤ e := by rwa [le_div_iff₀ (by positivity)] at h2'
    nlinarith
  have hsub : ∀ n : ℕ, {y : Fin n → 𝒳 | η < ⨆ h ∈ 𝓗,
      ‖(n : ℝ)⁻¹ * ∑ i, h (y i) ^ 2 - ∫ x, h x ^ 2 ∂P‖ₑ} ⊆
      {y | ENNReal.ofReal θ ≤ empNormDev P 𝓗 y} := by
    intro n y hy
    by_contra hlt0
    have hlt : empNormDev P 𝓗 y < ENNReal.ofReal θ := not_le.1 hlt0
    refine (not_lt.2 ?_) (show η < _ from hy)
    refine iSup₂_le fun h hh => ?_
    have hg : normGap P h y ≤ ENNReal.ofReal θ :=
      (le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓗) => normGap P h y) h hh le_rfl).trans hlt.le
    calc _ ≤ normGap P h y * (normGap P h y + 2 * ENNReal.ofReal B) :=
          enorm_mean_sq_sub_le_normGap (h2 h hh) hB0 (hB h hh) y
      _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal θ + 2 * ENNReal.ofReal B) := by gcongr
      _ = ENNReal.ofReal (θ * (θ + 2 * B)) := by
          rw [ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_add hθ.le (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ η := by
          rw [← ENNReal.ofReal_toReal hηt]
          exact ENNReal.ofReal_le_ofReal hθe.le
  have hθ0 : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.2 hθ).ne'
  have hlim : Tendsto (fun n : ℕ => (∫⁻ y, empNormDev P 𝓗 y ∂(Measure.pi fun _ : Fin n => P)) /
      ENNReal.ofReal θ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const hdev (Or.inr hθ0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => (measure_mono (hsub n)).trans ?_
  exact meas_ge_le_lintegral_div (measurable_empNormDev P hc hm n).aemeasurable hθ0
    ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure P] in
/-- A class with a finite `L₂(P)`-net of square-integrable members is bounded in `L₂(P)`. -/
theorem exists_eLpNorm_le_of_net {𝓖 : Set (𝒳 → ℝ)} (h2 : ∀ f ∈ 𝓖, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ 𝓖, eLpNorm f 2 P ≤ ENNReal.ofReal B := by
  obtain ⟨S, hS, hSnet⟩ := hnet 1 one_pos
  have hs0 : 0 ≤ ∑ b ∈ S, (eLpNorm b 2 P).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ⟨1 + ∑ b ∈ S, (eLpNorm b 2 P).toReal, add_nonneg zero_le_one hs0, fun f hf => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hSnet f hf
  calc eLpNorm f 2 P = eLpNorm ((f - a) + a) 2 P := by rw [sub_add_cancel]
    _ ≤ eLpNorm (f - a) 2 P + eLpNorm a 2 P := eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (∑ b ∈ S, (eLpNorm b 2 P).toReal) := by
        refine add_le_add hfa.le ?_
        rw [← ENNReal.ofReal_toReal (h2 a (hS ha)).eLpNorm_ne_top]
        exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
          (f := fun b => (eLpNorm b 2 P).toReal) (fun _ _ => ENNReal.toReal_nonneg) ha)
    _ = _ := (ENNReal.ofReal_add zero_le_one hs0).symm

/-- **Lemma 2.10.16 (vdV&W (2023), p. 286), first assertion**, for a countable class of
measurable `L₂(P)` functions with finite `L₂(P)`-nets inside the class and an asymptotically
equicontinuous Gaussian multiplier process in mean: `‖ℙₙ − P‖_{𝓖²} → 0` in probability. No
envelope is assumed (see the module docstring for the route). -/
theorem tendsto_measure_exists_abs_mean_sq_sub_of_gaussMult {𝓖 : Set (𝒳 → ℝ)}
    (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) (h2 : ∀ f ∈ 𝓖, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hA : IsGaussMultEquicontinuous P 𝓖) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ 𝓖, ε < |(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P|}) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_eLpNorm_le_of_net h2 hnet
  have h := tendsto_measure_lt_iSup_enorm_mean_sq_sub hc hm h2 hB0 hB
    (tendsto_lintegral_empNormDev_self hc hm h2 hnet hA) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_mono ?_
  rintro y ⟨f, hf, hlt⟩
  show ENNReal.ofReal ε < _
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓖) =>
    ‖(n : ℝ)⁻¹ * ∑ i, h (y i) ^ 2 - ∫ x, h x ^ 2 ∂P‖ₑ) f hf le_rfl)
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff (hε.trans hlt)).2 hlt

/-- **Lemma 2.10.16 for `𝓖 − 𝓖`** (the form used in the proof of Theorem 2.10.8, vdV&W (2023),
p. 288): under the hypotheses of `tendsto_measure_exists_abs_mean_sq_sub_of_gaussMult`,
`sup_{f, g ∈ 𝓖} |ℙₙ(f − g)² − P(f − g)²| → 0` in probability. No envelope is assumed. -/
theorem tendsto_measure_sqDev_of_gaussMult {𝓖 : Set (𝒳 → ℝ)} (hc : 𝓖.Countable)
    (hm : ∀ f ∈ 𝓖, Measurable f) (h2 : ∀ f ∈ 𝓖, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hA : IsGaussMultEquicontinuous P 𝓖) :
    ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | η < sqDev P 𝓖 y}) atTop (𝓝 0) := by
  intro η hη
  obtain ⟨B, hB0, hB⟩ := exists_eLpNorm_le_of_net h2 hnet
  set 𝓓 := image2 (fun f g : 𝒳 → ℝ => f - g) 𝓖 𝓖 with h𝓓
  have hD2 : ∀ h ∈ 𝓓, MemLp h 2 P := by
    rintro _ ⟨f, hf, g, hg, rfl⟩; exact (h2 f hf).sub (h2 g hg)
  have hDm : ∀ h ∈ 𝓓, Measurable h := by
    rintro _ ⟨f, hf, g, hg, rfl⟩; exact (hm f hf).sub (hm g hg)
  have hDB : ∀ h ∈ 𝓓, eLpNorm h 2 P ≤ ENNReal.ofReal (2 * B) := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    calc eLpNorm (f - g) 2 P ≤ eLpNorm f 2 P + eLpNorm g 2 P := eLpNorm_sub_le one_le_two
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add (hB f hf) (hB g hg)
      _ = ENNReal.ofReal (2 * B) := by rw [← ENNReal.ofReal_add hB0 hB0, two_mul]
  have h := tendsto_measure_lt_iSup_enorm_mean_sq_sub (hc.image2 hc _) hDm hD2 (by positivity)
    hDB (tendsto_lintegral_empNormDev_diff hc hm h2 hnet hA) hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_mono ?_
  intro y hy
  refine lt_of_lt_of_le (show η < sqDev P 𝓖 y from hy) ?_
  refine iSup₂_le fun f hf => iSup₂_le fun g hg => ?_
  exact le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓓) =>
    ‖(n : ℝ)⁻¹ * ∑ i, h (y i) ^ 2 - ∫ x, h x ^ 2 ∂P‖ₑ) (f - g) (mem_image2_of_mem hf hg) le_rfl

end Squares

/-! ### Donsker classes without a square-integrable envelope -/

section Donsker

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The multiplier hypothesis for `L₂`-Donsker classes with an integrable envelope**: a
countable class of measurable functions with `IsDonskerL2 P 𝓖` and an envelope `G ∈ L₁(P)`
satisfies `IsGaussMultEquicontinuous P 𝓖` (Lemma 2.3.11, p. 178, under an integrable envelope,
`IsDonskerL2.exists_lintegral_radSupMean_le_of_integrable`, and the multiplier inequality of
Lemma 2.9.1, `isGaussMultEquicontinuous_of_radSupMean`). -/
theorem IsDonskerL2.isGaussMultEquicontinuous_of_integrable {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) : IsGaussMultEquicontinuous P 𝓖 :=
  isGaussMultEquicontinuous_of_radSupMean hc hm hGi hG
    (hD.exists_lintegral_radSupMean_le_of_integrable (isPointwiseMeasurable_of_countable hc hm)
      hGi hG)

/-- **Lemma 2.10.16 (vdV&W (2023), p. 286), first assertion, for `L₂`-Donsker classes with an
integrable envelope**: for a countable class of measurable functions with `IsDonskerL2 P 𝓖` and
an envelope in `L₁(P)`, `‖ℙₙ − P‖_{𝓖²} → 0` in probability. -/
theorem IsDonskerL2.tendsto_measure_exists_abs_mean_sq_sub_of_integrable {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ 𝓖, ε < |(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P|}) atTop (𝓝 0) :=
  tendsto_measure_exists_abs_mean_sq_sub_of_gaussMult hc hm hD.1 hD.2.1
    (hD.isGaussMultEquicontinuous_of_integrable hc hm hGi hG) hε

/-- **Lemma 2.10.16 for `𝓖 − 𝓖`** for countable `L₂`-Donsker classes with an integrable
envelope. -/
theorem IsDonskerL2.tendsto_measure_sqDev_of_integrable {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) :
    ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | η < sqDev P 𝓖 y}) atTop (𝓝 0) :=
  tendsto_measure_sqDev_of_gaussMult hc hm hD.1 hD.2.1
    (hD.isGaussMultEquicontinuous_of_integrable hc hm hGi hG)

/-- **Lemma 2.10.17 (vdV&W (2023), p. 286), second assertion, for `L₂`-Donsker classes with an
integrable envelope**: `δ √(log N(δ, 𝓖, L₂(P))) → 0` (nets inside `𝓖`) for a countable class of
measurable functions with `IsDonskerL2 P 𝓖` and an envelope in `L₁(P)`. Through
`hasSmallL2Entropy_of_gaussMult`, with the squared deviations of
`IsDonskerL2.tendsto_measure_sqDev_of_integrable`. -/
theorem IsDonskerL2.hasSmallL2Entropy_of_integrable {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) : HasSmallL2Entropy P 𝓖 :=
  hasSmallL2Entropy_of_gaussMult hc hm hD.1 hD.2.1
    (hD.isGaussMultEquicontinuous_of_integrable hc hm hGi hG)
    (hD.tendsto_measure_sqDev_of_integrable hc hm hGi hG)

/-- A countable `P`-Donsker class (`IsDonsker`, p. 130) of measurable functions with bounded
means `‖P‖_𝓖 < ∞` is `IsDonskerL2` and has an integrable envelope (`IsDonsker.isDonskerL2'` and
`IsDonsker.exists_integrable_envelope`, through Lemma 2.3.9 and Corollary 2.3.13). -/
theorem IsDonsker.isDonskerL2_and_exists_integrable_envelope {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {M : ℝ}
    (hM : ∀ f ∈ 𝓖, |∫ x, f x ∂P| ≤ M) :
    IsDonskerL2 P 𝓖 ∧ ∃ G : 𝒳 → ℝ, Integrable G P ∧ ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z :=
  ⟨hD.isDonskerL2' hm hM,
    hD.exists_integrable_envelope (isPointwiseMeasurable_of_countable hc hm) hM⟩

/-- **Lemma 2.10.16 (vdV&W (2023), p. 286), first assertion, in the book's generality** for
countable classes: if `𝓖` is a countable `P`-Donsker class of measurable functions with
`‖P‖_𝓖 < ∞`, then `‖ℙₙ − P‖_{𝓖²} → 0` in probability. No envelope moment is assumed. -/
theorem IsDonsker.tendsto_measure_exists_abs_mean_sq_sub {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {M : ℝ}
    (hM : ∀ f ∈ 𝓖, |∫ x, f x ∂P| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ 𝓖, ε < |(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P|}) atTop (𝓝 0) := by
  obtain ⟨hL2, G, hGi, hG⟩ := hD.isDonskerL2_and_exists_integrable_envelope hc hm hM
  exact hL2.tendsto_measure_exists_abs_mean_sq_sub_of_integrable hc hm hGi hG hε

/-- **Lemma 2.10.17 (vdV&W (2023), p. 286), second assertion**, for countable `P`-Donsker
classes of measurable functions with `‖P‖_𝓖 < ∞` (no envelope moment). -/
theorem IsDonsker.hasSmallL2Entropy {𝓖 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓖)
    (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {M : ℝ}
    (hM : ∀ f ∈ 𝓖, |∫ x, f x ∂P| ≤ M) : HasSmallL2Entropy P 𝓖 := by
  obtain ⟨hL2, G, hGi, hG⟩ := hD.isDonskerL2_and_exists_integrable_envelope hc hm hM
  exact hL2.hasSmallL2Entropy_of_integrable hc hm hGi hG

end Donsker

/-! ### Lemma 2.10.16 in mean and almost surely under a square-integrable envelope -/

section MeanAS

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Lemma 2.10.16 (vdV&W (2023), p. 286), "in mean"**, under a square-integrable envelope
(the book's `P* F² < ∞`): for a countable class of measurable functions with
`IsDonskerL2 P 𝓖` and an envelope `G ∈ L₂(P)`, `E ‖ℙₙ − P‖_{𝓖²} → 0`. From the convergence in
probability and the domination `‖ℙₙ − P‖_{𝓖²} ≤ ℙₙ H + P G²`, `H = sup_{f ∈ 𝓖} f²`
(`tendsto_lintegral_of_tendsto_measure_of_le_mean`); the book refers to the submartingale
argument of Theorem 2.4.3 instead. `IsDonskerL2` with an envelope in `L₂(P)` is equivalent to the
book's hypotheses `IsDonsker` and `P* F² < ∞` (`isDonsker_iff_isDonskerL2'`); the book's form is
`IsDonsker.tendsto_lintegral_iSup_abs_mean_sq_sub_of_memLp`. -/
theorem IsDonskerL2.tendsto_lintegral_iSup_abs_mean_sq_sub_of_memLp {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) :
    Tendsto (fun n : ℕ => ∫⁻ y, ⨆ f ∈ 𝓖, ‖(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P‖ₑ
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_eLpNorm_le_of_net hD.1 hD.2.1
  have hA := hD.isGaussMultEquicontinuous_of_integrable hc hm (hG2.integrable one_le_two) hG
  have hprob : ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
      {y | η < ⨆ f ∈ 𝓖, ‖(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P‖ₑ}) atTop (𝓝 0) :=
    fun η hη => tendsto_measure_lt_iSup_enorm_mean_sq_sub hc hm hD.1 hB0 hB
      (tendsto_lintegral_empNormDev_self hc hm hD.1 hD.2.1 hA) hη
  have hsq : ∀ f ∈ 𝓖, ∀ z, f z ^ 2 ≤ G z ^ 2 := fun f hf z => by
    have hGz : 0 ≤ G z := (abs_nonneg _).trans (hG f hf z)
    exact sq_le_sq.2 (by rw [abs_of_nonneg hGz]; exact hG f hf z)
  set H : 𝒳 → ℝ≥0∞ := fun z => ⨆ f ∈ 𝓖, ENNReal.ofReal (f z ^ 2) with hHdef
  have hHm : Measurable H :=
    Measurable.biSup _ hc fun f hf => ENNReal.measurable_ofReal.comp ((hm f hf).pow_const 2)
  have hGsq := hG2.integrable_sq
  have hHle : ∀ z, H z ≤ ‖G z ^ 2‖ₑ := fun z => iSup₂_le fun f hf => by
    rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hsq f hf z)
  have hH : ∫⁻ z, H z ∂P ≠ ⊤ := ((lintegral_mono hHle).trans_lt hGsq.2).ne
  have hle : ∀ (n : ℕ) (y : Fin n → 𝒳),
      (⨆ f ∈ 𝓖, ‖(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P‖ₑ) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i, H (y i) + ENNReal.ofReal (∫ z, G z ^ 2 ∂P) := by
    intro n y
    refine iSup₂_le fun f hf => ?_
    set u := (n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2
    set v := ∫ x, f x ^ 2 ∂P
    have hu : 0 ≤ u := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hv : 0 ≤ v := integral_nonneg fun x => sq_nonneg _
    have hu' : ENNReal.ofReal u ≤ (n : ℝ≥0∞)⁻¹ * ∑ i, H (y i) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [u]
      rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)),
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      gcongr with i
      exact le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓖) => ENNReal.ofReal (f (y i) ^ 2)) f hf le_rfl
    have hv' : ENNReal.ofReal v ≤ ENNReal.ofReal (∫ z, G z ^ 2 ∂P) :=
      ENNReal.ofReal_le_ofReal (integral_mono (hD.1 f hf).integrable_sq hGsq (hsq f hf))
    calc ‖u - v‖ₑ ≤ ENNReal.ofReal u + ENNReal.ofReal v := by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add hu hv]
          exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
      _ ≤ _ := add_le_add hu' hv'
  have hYm : ∀ n : ℕ, Measurable fun y : Fin n → 𝒳 =>
      ⨆ f ∈ 𝓖, ‖(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P‖ₑ := fun n =>
    Measurable.biSup _ hc fun f hf => ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ((hm f hf).comp (measurable_pi_apply i)).pow_const 2)).sub_const _).eNorm
  exact tendsto_lintegral_of_tendsto_measure_of_le_mean
    (Y := fun n y => ⨆ f ∈ 𝓖, ‖(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P‖ₑ)
    hYm hHm hH ENNReal.ofReal_ne_top hle hprob

/-- **Lemma 2.10.16 (vdV&W (2023), p. 286), "almost surely"**, under a square-integrable
envelope: for a countable class of measurable functions with `IsDonskerL2 P 𝓖` and an envelope
`G ∈ L₂(P)`, the class `𝓖² = {f² : f ∈ 𝓖}` is `P`-Glivenko–Cantelli (`IsGlivenkoCantelli`, the
outer almost sure version). As in the book, from the convergence in mean by the reverse
submartingale of Lemma 2.4.6 (`isGlivenkoCantelli_of_tendsto_outerLIntegral`). `IsDonskerL2`
with an envelope in `L₂(P)` is equivalent to the book's hypotheses `IsDonsker` and `P* F² < ∞`
(`isDonsker_iff_isDonskerL2'`); the book's form is `IsDonsker.isGlivenkoCantelli_sq_of_memLp`. -/
theorem IsDonskerL2.isGlivenkoCantelli_sq_of_memLp {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) :
    IsGlivenkoCantelli P ((fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' 𝓖) := by
  set 𝓢 := (fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' 𝓖 with h𝓢
  have hint : ∀ h ∈ 𝓢, Integrable h P := by
    rintro _ ⟨f, hf, rfl⟩; exact (hD.1 f hf).integrable_sq
  have hSm : ∀ h ∈ 𝓢, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩; exact (hm f hf).pow_const 2
  have hS : ∀ h ∈ 𝓢, ∀ z, |h z| ≤ G z ^ 2 := by
    rintro _ ⟨f, hf, rfl⟩ z
    have hGz : 0 ≤ G z := (abs_nonneg _).trans (hG f hf z)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.2 (by rw [abs_of_nonneg hGz]; exact hG f hf z)
  refine isGlivenkoCantelli_of_tendsto_outerLIntegral hint hG2.integrable_sq hS ?_
  refine (tendsto_congr' ?_).2 (hD.tendsto_lintegral_iSup_abs_mean_sq_sub_of_memLp hc hm hG2 hG)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hEm : Measurable (empiricalSup P 𝓢 n) := by
    refine Measurable.biSup _ (hc.image _) fun h hh => ?_
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ((hSm h hh).comp (measurable_pi_apply i)).sub measurable_const)).eNorm
  rw [outerLIntegral_canonEmpiricalSup_eq hn, outerLIntegral_of_measurable hEm]
  congr 1
  funext y
  rw [empiricalSup, h𝓢, iSup_image]
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- **Lemma 2.10.16 (vdV&W (2023), p. 286), "in mean", in the book's hypotheses** for countable
classes: `𝓖` a countable `P`-Donsker class (`IsDonsker`) of measurable functions with an
envelope `G ∈ L₂(P)` (`P* F² < ∞`); then `E ‖ℙₙ − P‖_{𝓖²} → 0`. -/
theorem IsDonsker.tendsto_lintegral_iSup_abs_mean_sq_sub_of_memLp {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) :
    Tendsto (fun n : ℕ => ∫⁻ y, ⨆ f ∈ 𝓖, ‖(n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 - ∫ x, f x ^ 2 ∂P‖ₑ
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) :=
  (hD.isDonskerL2' hm fun _ hf =>
    abs_integral_le_integral_of_envelope (hG2.integrable one_le_two) hG hf
    ).tendsto_lintegral_iSup_abs_mean_sq_sub_of_memLp hc hm hG2 hG

/-- **Lemma 2.10.16 (vdV&W (2023), p. 286), "almost surely", in the book's hypotheses** for
countable classes: `𝓖` a countable `P`-Donsker class (`IsDonsker`) of measurable functions with
an envelope `G ∈ L₂(P)`; then `𝓖² = {f² : f ∈ 𝓖}` is `P`-Glivenko–Cantelli. -/
theorem IsDonsker.isGlivenkoCantelli_sq_of_memLp {𝓖 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓖) (hc : 𝓖.Countable) (hm : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) :
    IsGlivenkoCantelli P ((fun f : 𝒳 → ℝ => fun x => f x ^ 2) '' 𝓖) :=
  (hD.isDonskerL2' hm fun _ hf =>
    abs_integral_le_integral_of_envelope (hG2.integrable one_le_two) hG hf
    ).isGlivenkoCantelli_sq_of_memLp hc hm hG2 hG

end MeanAS

end EmpiricalProcess
