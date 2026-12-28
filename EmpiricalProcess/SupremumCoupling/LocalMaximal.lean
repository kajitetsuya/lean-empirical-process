/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.MaxEnvelope
import EmpiricalProcess.GaussianApproximation.CLTRectangles
import EmpiricalProcess.Maximal.UniformEntropySquares
import EmpiricalProcess.Maximal.UniformEntropyLp

/-!
# The local maximal inequality with an envelope in `L²` and the VC-type corollary

Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597: uniform entropy integral `J`
  (p. 1570), Theorem 5.2 (p. 1591), Corollary 5.1 (p. 1592); supplement, Sections A.4 (proof of
  Theorem 5.2, Lemmas A.2–A.5, Theorem A.1, pp. 3–6) and A.5 (proof of Corollary 5.1, p. 6).
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Lemma 6.2 (p. 3649, "See Corollary 5.1 in [9]",
  [9] = [CCK14]) and Lemma 6.6 (p. 3650).
* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352: Lemma C.1 (p. 2332).

## Setting

`P` is a probability measure on `𝒳`, `𝓕` a countable class of measurable functions with a
measurable envelope `|f| ≤ F`, `F ∈ L²(P)`, and `X₁, …, Xₙ` are i.i.d. `P`. As in [CCK14], §5,
the class is not assumed `P`-centered. `‖𝔾ₙ‖_𝓕 = √n ‖ℙₙ − P‖_𝓕` on `(𝒳ⁿ, Pⁿ)`,
`M = max_{i ≤ n} F(Xᵢ)` (`SupremumCoupling.envelopeMax`), `‖M‖₂ = (E M²)^{1/2}`,
`Φ(δ) = δ + K J(2δ, 𝓕 | F)` with `K = rademacherConst` and `J` the library's uniform entropy
integral (`uniformEntropyIntegral`).

## Main results

1. **[CCK14], Theorem 5.2** (`lintegral_empiricalSup_le_of_envelopeMax`): if
   `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` on `𝓕`, `δ > 0`, `‖F‖_{P,2} > 0`, then
   `E ‖𝔾ₙ‖_𝓕 ≤ 4 Φ(δ) (1 + 8 ‖M‖₂ Φ(δ) / (δ² √n ‖F‖_{P,2})) ‖F‖_{P,2}`, i.e.
   `4 Φ(δ) ‖F‖_{P,2} + 32 ‖M‖₂ Φ(δ)² / (δ² √n)`; [CCK14]:
   `E ‖𝔾ₙ‖_𝓕 ≲ J(δ) ‖F‖_{P,2} + ‖M‖₂ J²(δ) / (δ² √n)`.
2. **[CCK14], Corollary 5.1 = [CCK16], Lemma 6.2** (`lintegral_empiricalSup_le_of_isVCType`):
   for a VC-type class (`SupremumCoupling.IsVCType`, constants `A ≥ e`, `v ≥ 1`) and
   `‖f‖_{P,2} ≤ σ ≤ ‖F‖_{P,2}`, `σ > 0`,
   `E ‖𝔾ₙ‖_𝓕 ≤ 4 C₀ √(v σ² log (A ‖F‖_{P,2}/σ)) + 32 C₀² (v ‖M‖₂/√n) log (A ‖F‖_{P,2}/σ)`,
   `C₀ = 1 + 10 K` (`vcMaximalConst`).
3. **[CCK16], Lemma 6.6 = [CCK17], Lemma C.1** (`setIntegral_pow_three_le_of_tail`): if
   `P(ξ > x) ≤ A e^{-x/B}` for all `x > 0`, then `E[ξ³ 1{ξ > t}] ≤ 6A (t + B)³ e^{-t/B}`,
   `t ≥ 0`, for any real `ξ`; a wrapper around the library's form of [CCK17], Lemma C.1
   (`HighDimCLT.setIntegral_pow_three_le_of_exp_tail`).
4. **Non-vacuity** (`lintegral_empiricalSup_le_of_envelopeMax_example`,
   `lintegral_empiricalSup_le_of_isVCType_example`): standard Gaussian data, the class
   `{x, −x, x/2}` with the unbounded envelope `|x|`; for item 2 the bound
   `4 C₀ √(log 3) + 32 C₀² log 3 ‖max_i |Xᵢ|‖₂ / √n` is finite.

No literature result enters as a hypothesis.

## Proof and relation to [CCK14]

As in [CCK14], supplement A.4, the proof bounds `E ‖𝔾ₙ‖_𝓕` and `E σₙ²`, `σₙ² = sup_f ℙₙ f²`,
in terms of each other and solves the resulting fixed-point inequality. The steps differ:

* **No contraction principle and no Hoffmann-Jørgensen inequality.** [CCK14] bound
  `E ‖∑ εᵢ f²(Xᵢ)‖` by `4 E[M ‖∑ εᵢ f(Xᵢ)‖]` (Lemma A.5, from Ledoux and Talagrand's comparison
  theorem) and the second moment of `‖∑ εᵢ f(Xᵢ)‖` through Theorem A.1. Here, at a fixed
  sample, `f² = M ψ_M(f)` on the sample points for the clipped square
  `ψ_M(x) = x²/M` (`|x| ≤ M`), `|x|` (`|x| > M`), which is `2`-Lipschitz with `|ψ_M(x)| ≤ |x|`;
  the library's Theorem 2.14.1 (conditional form) applied to `{ψ_M ∘ f}` with envelope `F`
  gives `√n E_ε ‖ℙₙ°‖_{𝓕²} ≤ 2 M Φ(τ) (‖F‖ₙ + σₙ/τ)`, and the Cauchy–Schwarz inequality
  `E[M ‖F‖ₙ] ≤ ‖M‖₂ ‖F‖_{P,2}`, `E[M σₙ] ≤ ‖M‖₂ (E σₙ²)^{1/2}` integrates it.
* **No concavity of `J`.** [CCK14] use Jensen's inequality for the concave perspective
  `(x, y) ↦ J(√(x/y)) √y` (Lemma A.2 (iv)); for their `J`, with the supremum over `Q` inside
  the integral (p. 1570), this is justified. The library's `J` takes the supremum outside the
  integral, which need not be concave; as in the library's Theorem 2.14.2, only monotonicity
  and `Φ(C t) ≤ C Φ(t)` for `C ≥ 1` are used, through `c Φ(σ/c) ≤ Φ(τ) (c + σ/τ)` and the
  fixed-point lemma `le_of_sq_le_add_mul`.
* **Corollary 5.1.** As in [CCK14], A.5: `Φ(δ) ≤ C₀ δ √(v log (A/δ))` for `0 < δ ≤ 1`
  (from `SupremumCoupling.uniformEntropyIntegral_le_of_isVCType`, using `A ≥ e`, `v ≥ 1`), inserted
  in item 1 with `δ = σ/‖F‖_{P,2}`.

## Deviations from [CCK14] and [CCK16]

* The class is countable (in [CCK14], pointwise measurable).
* **Entropy integral.** The library's `J` uses packing numbers `D`, `ψ₂⁻¹(m) = √(log (1 + m))`,
  the supremum over empirical measures outside the integral, and enters at `2δ` with a separate
  base term `δ` in `Φ(δ)`; [CCK14] use covering numbers, `√(1 + log N)` and the supremum over
  finitely discrete `Q` inside the integral. Since `N(ε) ≤ D(ε) ≤ N(ε/2)`, `Φ(δ) ≲ J_{CCK}(δ)`
  (comparison not formalized). `IsVCType` bounds packing numbers over empirical measures; a
  VC-type class of [CCK14] with `(A, v)` satisfies it with `(2A, v)`.
* **Variance.** Item 1 assumes `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` for any `δ > 0` (no upper bound on
  `δ`); item 2 assumes `0 < σ ≤ ‖F‖_{P,2}` (as in [CCK14], `sup_f P f² ≤ σ² ≤ ‖F‖²_{P,2}`).
* **Constants.** Explicit, up to the value of the universal constant `K = rademacherConst`
  (not computed).

## Not formalized

* [CCK17], Lemma E.4 (i) (the exponential-moment deviation inequality for maxima of sums of
  nonnegative vectors).
* Rates for envelopes in `L^q` built on items 1–2 (the variance-sensitive `δₙ⁽²⁾`, `δₙ⁽³⁾` of
  [CCK16], Theorems 2.2–2.3); `P`-measurable classes; the formal comparison of the library's
  entropy integral with that of [CCK14].
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Set Metric
open EmpiricalProcess.SupremumCoupling
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The clipped square -/

/-- The clipped square at level `M`: `x²/M` for `|x| ≤ M` and `|x|` otherwise. -/
private noncomputable def clipSq (M x : ℝ) : ℝ := if |x| ≤ M then x ^ 2 / M else |x|

private lemma abs_clipSq_le {M : ℝ} (hM : 0 < M) (x : ℝ) : |clipSq M x| ≤ |x| := by
  unfold clipSq
  split_ifs with h
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ hM, ← sq_abs]
    nlinarith [abs_nonneg x]
  · exact (abs_abs x).le

private lemma mul_clipSq {M x : ℝ} (hM : 0 < M) (hx : |x| ≤ M) : M * clipSq M x = x ^ 2 := by
  unfold clipSq
  simp only [hx, ↓reduceIte]
  field_simp

private lemma clipSq_aux {M a b : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) (hb : M < b) :
    |a ^ 2 / M - b| ≤ 2 * (b - a) := by
  have h1 : a ^ 2 / M ≤ a := by rw [div_le_iff₀ hM]; nlinarith
  have h2 : 2 * a - M ≤ a ^ 2 / M := by rw [le_div_iff₀ hM]; nlinarith [sq_nonneg (a - M)]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- The clipped square is `2`-Lipschitz. -/
private lemma abs_clipSq_sub_le {M : ℝ} (hM : 0 < M) (x x' : ℝ) :
    |clipSq M x - clipSq M x'| ≤ 2 * |x - x'| := by
  unfold clipSq
  split_ifs with h1 h2 h2
  · rw [div_sub_div_same, abs_div, abs_of_pos hM, div_le_iff₀ hM,
      show x ^ 2 - x' ^ 2 = (x - x') * (x + x') by ring, abs_mul]
    have : |x + x'| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
    calc |x - x'| * |x + x'| ≤ |x - x'| * (2 * M) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  · have h := clipSq_aux hM (abs_nonneg x) h1 (lt_of_not_ge h2)
    rw [sq_abs] at h
    have h' : |x'| - |x| ≤ |x - x'| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub x' x
    linarith
  · have h := clipSq_aux hM (abs_nonneg x') h2 (lt_of_not_ge h1)
    rw [sq_abs, abs_sub_comm] at h
    have h' : |x| - |x'| ≤ |x - x'| := abs_sub_abs_le_abs_sub x x'
    linarith
  · have := abs_abs_sub_abs_le_abs_sub x x'
    linarith [abs_nonneg (x - x')]

private lemma continuous_clipSq {M : ℝ} (hM : 0 < M) : Continuous (clipSq M) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun x x' => by
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    exact abs_clipSq_sub_le hM x x').continuous

/-! ### Entropy of a `2`-Lipschitz image of the class -/

/-- Packing numbers of `{φ ∘ f : f ∈ 𝓕}` for a `2`-Lipschitz `φ : ℝ → ℝ`: at `ε` they are at
most those of `𝓕` at `ε/2`, in `L₂(Q)` for any measure `Q`. -/
private lemma lpPackingNumber_compImage_le {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ 𝓕, Measurable f) {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφL : ∀ x x', |φ x - φ x'| ≤ 2 * |x - x'|) (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q ε ((fun f z => φ (f z)) '' 𝓕) ≤ lpPackingNumber 2 Q (ε / 2) 𝓕 := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  set v : (𝒳 → ℝ) → (𝒳 → ℝ) := fun f z => φ (f z) with hv
  set g := Function.invFunOn v 𝓕
  have hg : ∀ c ∈ S, g c ∈ 𝓕 ∧ v (g c) = c := fun c hc => by
    have : ∃ a ∈ 𝓕, v a = c := hS hc
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hinj : InjOn g S := fun c hc d hd hcd => by rw [← (hg c hc).2, ← (hg d hd).2, hcd]
  rw [← hinj.encard_image]
  refine le_iSup_of_le (g '' S) (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro _ ⟨c, hc, rfl⟩
    exact (hg c hc).1
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    have hcd : c ≠ d := fun h => hne (h ▸ rfl)
    have h1 := hsep hc hd hcd
    rw [← (hg c hc).2, ← (hg d hd).2] at h1
    have hcm := hm _ (hg c hc).1
    have hdm := hm _ (hg d hd).1
    have h2 : eLpNorm (v (g c) - v (g d)) 2 Q ≤ eLpNorm ((2 : ℝ) • (g c - g d)) 2 Q := by
      refine eLpNorm_mono ((hφc.measurable.comp hcm).sub
        (hφc.measurable.comp hdm)).aestronglyMeasurable fun z => ?_
      simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [abs_mul, abs_two]
      exact hφL _ _
    rw [eLpNorm_const_smul] at h2
    have h3 : ε < 2 * eLpNorm (g c - g d) 2 Q := by
      refine h1.trans_le (h2.trans (le_of_eq ?_))
      rw [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact ENNReal.div_lt_of_lt_mul' h3

/-- The sample entropy integral of `{φ ∘ f}` (envelope `F`) is at most twice that of `𝓕` at half
the radius, for a `2`-Lipschitz `φ`. -/
private lemma sampleEntropyIntegral_compImage_le {𝓕 : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ 𝓕, Measurable f) {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφL : ∀ x x', |φ x - φ x'| ≤ 2 * |x - x'|) (F : 𝒳 → ℝ) {n : ℕ} (y : Fin n → 𝒳) (t : ℝ) :
    sampleEntropyIntegral ((fun f z => φ (f z)) '' 𝓕) F y t ≤
      2 * sampleEntropyIntegral 𝓕 F y (t / 2) := by
  unfold sampleEntropyIntegral
  set c := (eLpNorm F 2 (empiricalMeasure y)).toReal
  set g : ℝ → ℝ≥0∞ := fun u => youngInv (psiExp 2)
    (lpPackingNumber 2 (empiricalMeasure y) ((u * c).toNNReal : ℝ≥0∞) 𝓕) with hg
  calc ∫⁻ u in Ioc (0 : ℝ) t, youngInv (psiExp 2) (lpPackingNumber 2 (empiricalMeasure y)
        ((u * c).toNNReal : ℝ≥0∞) ((fun f z => φ (f z)) '' 𝓕))
      ≤ ∫⁻ u in Ioc (0 : ℝ) t, g (u / 2) := by
        refine lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2
          ((lpPackingNumber_compImage_le hm hφc hφL _).trans (le_of_eq ?_)))
        congr 1
        change ENNReal.ofReal (u * c) / 2 = ENNReal.ofReal (u / 2 * c)
        rw [show u / 2 * c = u * c / 2 by ring, ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_ofNat]
    _ = ∫⁻ u in Ioc (0 : ℝ) (2 * (t / 2)), g (u / 2) := by rw [mul_div_cancel₀ t two_ne_zero]
    _ = ENNReal.ofReal 2 * ∫⁻ v in Ioc (0 : ℝ) (t / 2), g (2 * v / 2) :=
        setLIntegral_Ioc_mul_left two_pos _ _
    _ = 2 * ∫⁻ v in Ioc (0 : ℝ) (t / 2), g v := by
        simp only [ENNReal.ofReal_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

/-- The sample bound of the library's Theorem 2.14.1 for `{φ ∘ f}` (envelope `F`), for a
`2`-Lipschitz `φ` with `|φ x| ≤ |x|`, is at most twice the right side of
`sampleBound_le_mul_add_div` for `𝓕`. -/
private lemma sampleBound_compImage_le_mul_add_div {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hFm : Measurable F) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφL : ∀ x x', |φ x - φ x'| ≤ 2 * |x - x'|)
    (hφ0 : ∀ x, |φ x| ≤ |x|) {n : ℕ} (y : Fin n → 𝒳) {τ : ℝ} (hτ : 0 < τ) :
    (⨆ g ∈ (fun f z => φ (f z)) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)) +
        rademacherConst * (eLpNorm F 2 (empiricalMeasure y) *
          sampleEntropyIntegral ((fun f z => φ (f z)) '' 𝓕) F y
          (2 * ((⨆ g ∈ (fun f z => φ (f z)) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)) /
            eLpNorm F 2 (empiricalMeasure y)).toReal)) ≤
      2 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
        (eLpNorm F 2 (empiricalMeasure y) +
          (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ)) := by
  set σ := ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)
  set σ₂ := ⨆ g ∈ (fun f z => φ (f z)) '' 𝓕, eLpNorm g 2 (empiricalMeasure y)
  set c := eLpNorm F 2 (empiricalMeasure y)
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  have hσ₂ : σ₂ ≤ σ := by
    simp only [σ₂, iSup_image]
    refine iSup₂_mono fun f hf => eLpNorm_mono
      (hφc.measurable.comp (h𝓕m f hf)).aestronglyMeasurable fun z => ?_
    simp only [Real.norm_eq_abs]
    exact hφ0 _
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
  have hJ2 : sampleEntropyIntegral ((fun f z => φ (f z)) '' 𝓕) F y (2 * (σ₂ / c).toReal) ≤
      2 * sampleEntropyIntegral 𝓕 F y (2 * (σ / c).toReal) := by
    refine (sampleEntropyIntegral_compImage_le h𝓕m hφc hφL F y _).trans ?_
    gcongr
    exact sampleEntropyIntegral_mono 𝓕 F y (by linarith)
  calc σ₂ + K * (c * sampleEntropyIntegral ((fun f z => φ (f z)) '' 𝓕) F y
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

/-! ### The class of squares: the conditional step -/

/-- The conditional step for the class of squares `𝓕² = {f² : f ∈ 𝓕}` at a fixed sample `y`:
with `M = max_i F(yᵢ)`, `√n E_ε ‖ℙₙ°‖_{𝓕²} ≤ M · 2 Φ(τ) (‖F‖ₙ + σₙ/τ)` for every `τ > 0`,
`Φ(τ) = τ + K J(2τ, 𝓕 | F)`. On the sample, `f² = M ψ_M(f)` with the `2`-Lipschitz clipped
square `ψ_M`, so the library's Theorem 2.14.1 applies to `{ψ_M ∘ f}` with envelope `F`. This
replaces the contraction principle ([CCK14], supplement, Lemma A.5). -/
private lemma sqrt_mul_lintegral_symmetrizedSup_sq_le {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hm : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal (√(n : ℝ)) * ∫⁻ e, symmetrizedSup ((fun f z => f z ^ 2) '' 𝓕) n (y, e)
        ∂(rademacherMeasure n) ≤
      ENNReal.ofReal (envelopeMax F y) * (2 * ((ENNReal.ofReal τ + rademacherConst *
        uniformEntropyIntegral 𝓕 F (2 * τ)) * (eLpNorm F 2 (empiricalMeasure y) +
          (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ))) := by
  set M := envelopeMax F y with hMdef
  have hfM : ∀ f ∈ 𝓕, ∀ i, |f (y i)| ≤ M := fun f hf i =>
    (h𝓕F f hf (y i)).trans (le_envelopeMax F y i)
  rcases le_or_gt M 0 with hM | hM
  · have h0 : ∀ e : Fin n → Bool,
        symmetrizedSup ((fun f z => f z ^ 2) '' 𝓕) n (y, e) = 0 := by
      intro e
      refine le_antisymm (iSup₂_le ?_) bot_le
      rintro _ ⟨f, hf, rfl⟩
      have : ∀ i, f (y i) = 0 := fun i =>
        abs_eq_zero.1 (le_antisymm ((hfM f hf i).trans hM) (abs_nonneg _))
      simp [this]
    simp [h0]
  set 𝓖 := (fun f z => clipSq M (f z)) '' 𝓕 with h𝓖def
  have hpt : ∀ e : Fin n → Bool, symmetrizedSup ((fun f z => f z ^ 2) '' 𝓕) n (y, e) ≤
      ENNReal.ofReal M * symmetrizedSup 𝓖 n (y, e) := by
    intro e
    refine iSup₂_le ?_
    rintro _ ⟨f, hf, rfl⟩
    show ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * f (y i) ^ 2‖ₑ ≤
      ENNReal.ofReal M * ⨆ g ∈ 𝓖, ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * g (y i)‖ₑ
    have heq : (n : ℝ)⁻¹ * ∑ i, boolSign (e i) * f (y i) ^ 2 =
        M * ((n : ℝ)⁻¹ * ∑ i, boolSign (e i) * clipSq M (f (y i))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_clipSq hM (hfM f hf i)]
      ring
    rw [heq, eNorm_mul, Real.eNorm_of_nonneg hM.le]
    gcongr
    exact le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓖) =>
      ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * g (y i)‖ₑ) (fun z => clipSq M (f z)) ⟨f, hf, rfl⟩ le_rfl
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact (continuous_clipSq hM).measurable.comp (hm f hf)
  have h𝓖F : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ F z := by
    rintro _ ⟨f, hf, rfl⟩ z
    exact (abs_clipSq_le hM _).trans (h𝓕F f hf z)
  calc ENNReal.ofReal (√(n : ℝ)) * ∫⁻ e, symmetrizedSup ((fun f z => f z ^ 2) '' 𝓕) n (y, e)
        ∂(rademacherMeasure n)
      ≤ ENNReal.ofReal (√(n : ℝ)) * ∫⁻ e, ENNReal.ofReal M * symmetrizedSup 𝓖 n (y, e)
          ∂(rademacherMeasure n) := by
        gcongr with e
        exact hpt e
    _ = ENNReal.ofReal M * (ENNReal.ofReal (√(n : ℝ)) *
          ∫⁻ e, symmetrizedSup 𝓖 n (y, e) ∂(rademacherMeasure n)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ ENNReal.ofReal M * ((⨆ g ∈ 𝓖, eLpNorm g 2 (empiricalMeasure y)) +
          rademacherConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓖 F y
            (2 * ((⨆ g ∈ 𝓖, eLpNorm g 2 (empiricalMeasure y)) /
              eLpNorm F 2 (empiricalMeasure y)).toReal))) := by
        gcongr
        exact lintegral_symmetrizedSup_le_sampleEntropy hn 𝓖 y hFm h𝓖m h𝓖F
    _ ≤ _ := by
        gcongr
        exact sampleBound_compImage_le_mul_add_div hFm hm h𝓕F (continuous_clipSq hM)
          (abs_clipSq_sub_le hM) (abs_clipSq_le hM) y hτ

/-! ### The class of squares: integrated bound -/

/-- **The bound on `E ‖𝔾ₙ‖_{𝓕²}`** for an envelope in `L²` ([CCK14], supplement, proof of
Theorem 5.2, the display bounding `E[σₙ²]`, in the library's form): for every `τ > 0`,
`E ‖𝔾ₙ‖_{𝓕²} ≤ 4 Φ(τ) ‖M‖₂ (‖F‖_{P,2} + (E σₙ²)^{1/2} / τ)`, `M = max_i F(Xᵢ)`,
`Φ(τ) = τ + K J(2τ, 𝓕 | F)`. Symmetrization, the conditional step
(`sqrt_mul_lintegral_symmetrizedSup_sq_le`) and the Cauchy–Schwarz inequality
`E[M ‖F‖ₙ] ≤ ‖M‖₂ (E ‖F‖ₙ²)^{1/2}`, `E[M σₙ] ≤ ‖M‖₂ (E σₙ²)^{1/2}`. -/
private lemma lintegral_empiricalSup_sq_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P ((fun f z => f z ^ 2) '' 𝓕) n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * ((ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)) *
        (eLpNorm (fun y : Fin n → 𝒳 => envelopeMax F y) 2 (Measure.pi fun _ : Fin n => P) *
          (eLpNorm F 2 P + (∫⁻ y, (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ)
            ∂(Measure.pi fun _ : Fin n => P)) ^ (2 : ℝ)⁻¹ / ENNReal.ofReal τ))) := by
  set Pn := Measure.pi fun _ : Fin n => P
  set Φ := ENNReal.ofReal τ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * τ)
  set m := eLpNorm (fun y : Fin n → 𝒳 => envelopeMax F y) 2 Pn
  set 𝓖 := (fun f z => f z ^ 2) '' 𝓕
  have hc2 : 𝓖.Countable := hc.image _
  have hm2 : ∀ g ∈ 𝓖, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hm f hf).pow_const 2
  have hi2 : ∀ g ∈ 𝓖, Integrable g P := by
    rintro _ ⟨f, hf, rfl⟩
    refine hF2.integrable_sq.mono' ((hm f hf).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_pow, ← sq_abs (F z)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((h𝓕F f hf z).trans (le_abs_self _)) 2
  have hMm : Measurable fun y : Fin n → 𝒳 => envelopeMax F y := measurable_envelopeMax hFm
  have hcm := measurable_eLpNorm_empiricalMeasure hFm n
  have hσm : Measurable fun y : Fin n → 𝒳 => ⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y) :=
    Measurable.biSup _ hc fun f hf => measurable_eLpNorm_empiricalMeasure (hm f hf) n
  -- Cauchy–Schwarz against `M`
  have hCS : ∀ g : (Fin n → 𝒳) → ℝ≥0∞, Measurable g →
      ∫⁻ y, ENNReal.ofReal (envelopeMax F y) * g y ∂Pn ≤
        m * (∫⁻ y, g y ^ (2 : ℝ) ∂Pn) ^ (2 : ℝ)⁻¹ := by
    intro g hg
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Pn Real.HolderConjugate.two_two
      (ENNReal.measurable_ofReal.comp hMm).aemeasurable hg.aemeasurable
    simp only [Pi.mul_apply, one_div] at h
    refine h.trans (mul_le_mul_left ?_ _)
    change _ ≤ eLpNorm (fun y : Fin n → 𝒳 => envelopeMax F y) 2 Pn
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hMm.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
    gcongr with y
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hEc : (∫⁻ y, eLpNorm F 2 (empiricalMeasure y) ^ (2 : ℝ) ∂Pn) ^ (2 : ℝ)⁻¹ ≤
      eLpNorm F 2 P := by
    have h := lintegral_rpow_eLpNorm_empiricalMeasure_le P hFm hn (p := 2) two_pos
    rw [max_self, ENNReal.ofReal_ofNat] at h
    calc _ ≤ (eLpNorm F 2 P ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow h (by norm_num)
      _ = _ := ENNReal.rpow_rpow_inv two_ne_zero _
  calc ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓖 n y ∂Pn
      ≤ 2 * ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) *
          ∫⁻ e, symmetrizedSup 𝓖 n (y, e) ∂(rademacherMeasure n) ∂Pn :=
        lintegral_sqrt_mul_empiricalSup_le P hc2 hm2 hi2 n
    _ ≤ 2 * ∫⁻ y, ENNReal.ofReal (envelopeMax F y) * (2 * (Φ *
          (eLpNorm F 2 (empiricalMeasure y) +
            (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ))) ∂Pn := by
        refine mul_le_mul_right (lintegral_mono fun y => ?_) 2
        exact sqrt_mul_lintegral_symmetrizedSup_sq_le hFm hm h𝓕F hn y hτ
    _ = 4 * (Φ * (∫⁻ y, ENNReal.ofReal (envelopeMax F y) * eLpNorm F 2 (empiricalMeasure y)
          ∂Pn + (∫⁻ y, ENNReal.ofReal (envelopeMax F y) *
            (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) ∂Pn) / ENNReal.ofReal τ)) := by
        have hpt : ∀ y : Fin n → 𝒳, ENNReal.ofReal (envelopeMax F y) * (2 * (Φ *
            (eLpNorm F 2 (empiricalMeasure y) +
              (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) / ENNReal.ofReal τ))) =
            (2 * Φ) * (ENNReal.ofReal (envelopeMax F y) * eLpNorm F 2 (empiricalMeasure y) +
              ENNReal.ofReal (envelopeMax F y) *
                (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) * (ENNReal.ofReal τ)⁻¹) := by
          intro y
          rw [div_eq_mul_inv]
          ring
        simp_rw [hpt]
        have hm1 : Measurable fun y : Fin n → 𝒳 =>
            ENNReal.ofReal (envelopeMax F y) * eLpNorm F 2 (empiricalMeasure y) :=
          (ENNReal.measurable_ofReal.comp hMm).mul hcm
        have hm2' : Measurable fun y : Fin n → 𝒳 => ENNReal.ofReal (envelopeMax F y) *
            (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) :=
          (ENNReal.measurable_ofReal.comp hMm).mul hσm
        have hsum : Measurable fun y : Fin n → 𝒳 =>
            ENNReal.ofReal (envelopeMax F y) * eLpNorm F 2 (empiricalMeasure y) +
              ENNReal.ofReal (envelopeMax F y) *
                (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) * (ENNReal.ofReal τ)⁻¹ :=
          hm1.add (hm2'.mul_const _)
        rw [lintegral_const_mul _ hsum, lintegral_add_left hm1,
          lintegral_mul_const _ hm2', div_eq_mul_inv]
        ring
    _ ≤ 4 * (Φ * (m * eLpNorm F 2 P + m * (∫⁻ y, (⨆ f ∈ 𝓕,
          eLpNorm f 2 (empiricalMeasure y)) ^ (2 : ℝ) ∂Pn) ^ (2 : ℝ)⁻¹ / ENNReal.ofReal τ)) := by
        gcongr
        · exact (hCS _ hcm).trans (by gcongr)
        · exact hCS _ hσm
    _ = _ := by
        simp only [div_eq_mul_inv]
        ring

/-! ### [CCK14], Theorem 5.2 -/

/-- **[CCK14], Theorem 5.2 (p. 1591)** in the library's form, with explicit constants: let `P`
be a probability measure, `𝓕` a countable class of measurable functions with measurable
envelope `F` (`|f| ≤ F`), `F ∈ L²(P)`, `‖F‖_{P,2} > 0`, and `‖f‖_{P,2} ≤ δ ‖F‖_{P,2}` on `𝓕`,
`δ > 0`. Then for `n ≥ 1`, with `M = max_{i ≤ n} F(Xᵢ)` (`envelopeMax`) and
`Φ(δ) = δ + K J(2δ, 𝓕 | F)`,
`E ‖𝔾ₙ‖_𝓕 ≤ 4 Φ(δ) (1 + 8 ‖M‖₂ Φ(δ) / (δ² √n ‖F‖_{P,2})) ‖F‖_{P,2}`,
that is, `4 Φ(δ) ‖F‖_{P,2} + 32 ‖M‖₂ Φ(δ)² / (δ² √n)`. [CCK14] state
`E ‖𝔾ₙ‖_𝓕 ≲ J(δ, 𝓕, F) ‖F‖_{P,2} + ‖M‖₂ J²(δ, 𝓕, F) / (δ² √n)` with `δ = σ/‖F‖_{P,2}`.
Here `K = rademacherConst`, `J` is the library's `uniformEntropyIntegral`, and
`‖𝔾ₙ‖_𝓕 = √n ‖ℙₙ − P‖_𝓕` on `(𝒳ⁿ, Pⁿ)`. For `|F| ≤ 1` (so that `‖M‖₂ ≤ 1`) the bound is the
library's Theorem 2.14.2 (`lintegral_empiricalSup_le_of_uniformEntropy_variance`). -/
theorem lintegral_empiricalSup_le_of_envelopeMax (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    (hF0 : eLpNorm F 2 P ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P) ≤
      4 * (ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)) *
        (1 + 8 * eLpNorm (fun y : Fin n → 𝒳 => envelopeMax F y) 2
            (Measure.pi fun _ : Fin n => P) *
          (ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)) /
          (ENNReal.ofReal (δ ^ 2 * √(n : ℝ)) * eLpNorm F 2 P)) * eLpNorm F 2 P := by
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set J := uniformEntropyIntegral 𝓕 F with hJdef
  set Φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t + K * J (2 * t) with hΦdef
  set Pn := Measure.pi fun _ : Fin n => P
  set A := eLpNorm F 2 P with hAdef
  set m := eLpNorm (fun y : Fin n → 𝒳 => envelopeMax F y) 2 Pn with hmdef
  change ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y ∂Pn ≤
    4 * Φ δ * (1 + 8 * m * Φ δ / (ENNReal.ofReal (δ ^ 2 * √(n : ℝ)) * A)) * A
  have hAt : A ≠ ⊤ := hF2.eLpNorm_ne_top
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    (hF2.integrable one_le_two).mono' (hm f hf).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h𝓕F f hf z)
  have hiP : ∀ f ∈ 𝓕, Integrable (fun z => f z ^ 2) P := fun f hf =>
    hF2.integrable_sq.mono' ((hm f hf).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_pow, ← sq_abs (F z)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((h𝓕F f hf z).trans (le_abs_self _)) 2)
  have hΦ0 : Φ δ ≠ 0 := by
    simp only [hΦdef]
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ) le_self_add).ne'
  -- the trivial cases `Φ(δ) = ∞` and `‖M‖₂ = ∞`
  by_cases hΦδ : Φ δ = ⊤
  · rw [hΦδ, ENNReal.mul_top (by norm_num),
      ENNReal.top_mul (lt_of_lt_of_le zero_lt_one le_self_add).ne', ENNReal.top_mul hF0]
    exact le_top
  by_cases hmt : m = ⊤
  · have h8 : 8 * m * Φ δ / (ENNReal.ofReal (δ ^ 2 * √(n : ℝ)) * A) = ⊤ := by
      rw [hmt, ENNReal.mul_top (by norm_num), ENNReal.top_mul hΦ0,
        ENNReal.top_div_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt)]
    rw [h8, add_top, ENNReal.mul_top (mul_ne_zero (by norm_num) hΦ0), ENNReal.top_mul hF0]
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
  have hIA : I ≤ A ^ (2 : ℝ) := lintegral_sq_supNorm_empirical_le_sq P hm hFm h𝓕F hn
  have hsA : s ≤ A := by
    calc s ≤ (A ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow hIA (by norm_num)
      _ = A := ENNReal.rpow_rpow_inv two_ne_zero A
  have hst : s ≠ ⊤ := ne_top_of_le_ne_top hAt hsA
  have hIs : I = s ^ (2 : ℝ) := (ENNReal.rpow_inv_rpow two_ne_zero I).symm
  have hEτ : ∀ τ, 0 < τ → ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y ∂Pn ≤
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
  set mr := m.toReal with hmrdef
  have ha : 0 < a := ENNReal.toReal_pos hF0 hAt
  have hS : 0 < S := ENNReal.toReal_pos hs0 hst
  have hmr0 : 0 ≤ mr := ENNReal.toReal_nonneg
  have hAa : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAt).symm
  have hsS : s = ENNReal.ofReal S := (ENNReal.ofReal_toReal hst).symm
  have hmm : m = ENNReal.ofReal mr := (ENNReal.ofReal_toReal hmt).symm
  set z := S / a with hzdef
  have hz : 0 < z := div_pos hS ha
  have hsz : s / ENNReal.ofReal z = A := by
    rw [hsS, hAa, ← ENNReal.ofReal_div_of_pos hz, hzdef]
    congr 1
    field_simp
  have hE := hEτ z hz
  rw [hsz] at hE
  have hE2 := lintegral_empiricalSup_sq_le P hc hm hFm h𝓕F hF2 hn hz
  rw [← hIdef, ← hsdef, hsz] at hE2
  have hvar' := lintegral_sq_supNorm_empirical_le_of_integrable P hm hiP hvar hn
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
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  -- the fixed-point inequality
  have hfix : S ^ 2 ≤ δ ^ 2 * a ^ 2 + 8 * mr * φ z * a / √(n : ℝ) := by
    have h1 : s ^ (2 : ℝ) ≤ (ENNReal.ofReal δ * A) ^ (2 : ℝ) +
        (ENNReal.ofReal (√(n : ℝ)))⁻¹ * (4 * (Φ z * (m * (A + A)))) := by
      rw [← hIs]
      exact hvar'.trans (by gcongr)
    rw [hsS, hAa, hmm, hΦφ z hz.le, ← ENNReal.ofReal_mul hδ.le,
      ← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_mul hmr0,
      ← ENNReal.ofReal_mul hφz0, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_inv_of_pos hsn,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hS.le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.rpow_two, Real.rpow_two] at h1
    calc S ^ 2 ≤ _ := h1
      _ = δ ^ 2 * a ^ 2 + 8 * mr * φ z * a / √(n : ℝ) := by field_simp; ring
  set B := √(8 * mr / (√(n : ℝ) * a)) with hBdef
  have hB2 : B ^ 2 = 8 * mr / (√(n : ℝ) * a) := Real.sq_sqrt (by positivity)
  have hz2 : z ^ 2 ≤ δ ^ 2 + B ^ 2 * φ z := by
    rw [hB2, hzdef, div_pow, div_le_iff₀ (by positivity)]
    calc S ^ 2 ≤ δ ^ 2 * a ^ 2 + 8 * mr * φ z * a / √(n : ℝ) := hfix
      _ = (δ ^ 2 + 8 * mr / (√(n : ℝ) * a) * φ z) * a ^ 2 := by field_simp
  have hfp := (le_of_sq_le_add_mul hφm hφs hφ0 hφm hφs hφ0 hz hδ hz2).2
  rw [div_pow, hB2] at hfp
  have hφδ0 := hφ0 δ hδ
  -- conclusion
  have hL : 2 * (Φ z * (A + A)) = ENNReal.ofReal (4 * φ z * a) := by
    rw [hΦφ z hz.le, hAa, ← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_mul hφz0,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hR : ENNReal.ofReal (4 * φ δ * (1 + 8 * mr * φ δ / (δ ^ 2 * √(n : ℝ) * a)) * a) =
      4 * Φ δ * (1 + 8 * m * Φ δ / (ENNReal.ofReal (δ ^ 2 * √(n : ℝ)) * A)) * A := by
    rw [hΦφ δ hδ.le, hAa, hmm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hL] at hE
  refine hE.trans (hR ▸ ENNReal.ofReal_le_ofReal ?_)
  calc 4 * φ z * a ≤ 4 * (φ δ * (1 + φ δ * (8 * mr / (√(n : ℝ) * a) / δ ^ 2))) * a := by
        gcongr
    _ = 4 * φ δ * (1 + 8 * mr * φ δ / (δ ^ 2 * √(n : ℝ) * a)) * a := by
        field_simp

/-! ### [CCK14], Corollary 5.1 (= [CCK16], Lemma 6.2) -/

/-- The universal constant `C₀ = 1 + 10 K` of the VC-type form, `K = rademacherConst`. -/
noncomputable def vcMaximalConst : ℝ := 1 + 10 * (rademacherConst : ℝ)

lemma one_le_vcMaximalConst : 1 ≤ vcMaximalConst := by
  unfold vcMaximalConst
  have : (0 : ℝ) ≤ rademacherConst := NNReal.coe_nonneg _
  linarith

/-- For a VC-type class with `A ≥ e`, `v ≥ 1` and `0 < δ ≤ 1`,
`J(2δ, 𝓕 | F) ≤ 10 δ √(v log (A/δ))`. -/
private lemma uniformEntropyIntegral_two_mul_le_of_isVCType {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    {A v : ℝ} (hVC : SupremumCoupling.IsVCType 𝓕 F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    uniformEntropyIntegral 𝓕 F (2 * δ) ≤
      ENNReal.ofReal (10 * δ * √(v * Real.log (A / δ))) := by
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hlogA : 1 ≤ Real.log A := by rw [Real.le_log_iff_exp_le hA0]; exact hA
  have hAδ : A ≤ A / δ := le_div_self hA0.le hδ0 hδ1
  have hℓA : Real.log A ≤ Real.log (A / δ) := Real.log_le_log hA0 hAδ
  set ℓ := Real.log (A / δ) with hℓdef
  have hℓ1 : 1 ≤ ℓ := hlogA.trans hℓA
  set L := √(v * ℓ) with hLdef
  have hvℓ : v ≤ v * ℓ := le_mul_of_one_le_right (by linarith) hℓ1
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = v * ℓ := Real.sq_sqrt (by nlinarith)
  -- `√(log (1 + A^v)) ≤ 2 L`
  have hlog1 : Real.log (1 + A ^ v) ≤ 2 * (v * ℓ) := by
    have hAv : 1 ≤ A ^ v := Real.one_le_rpow hA1 (by linarith)
    have h3 : 1 ≤ v * Real.log A := one_le_mul_of_one_le_of_one_le hv hlogA
    have h4 : v * Real.log A ≤ v * ℓ := mul_le_mul_of_nonneg_left hℓA (by linarith)
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
    calc Real.log (1 + A ^ v) ≤ Real.log (2 * A ^ v) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + v * Real.log A := by
          rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow hA0]
      _ ≤ 2 * (v * ℓ) := by linarith
  have hs1 : √(Real.log (1 + A ^ v)) ≤ 2 * L := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hs3 : 2 * √v ≤ 2 * L := by gcongr; exact Real.sqrt_le_sqrt hvℓ
  rcases le_or_gt (2 * δ) 1 with h2δ | h2δ
  · refine (SupremumCoupling.uniformEntropyIntegral_le_of_isVCType hVC hA0.le (by linarith)
      (by positivity) h2δ).trans (ENNReal.ofReal_le_ofReal ?_)
    have h12 : 1 / (2 * δ) ≤ A / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ0]
      nlinarith
    have hs2 : √(v * Real.log (1 / (2 * δ))) ≤ L :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) h12) (by linarith))
    calc 2 * δ * (√(Real.log (1 + A ^ v)) + √(v * Real.log (1 / (2 * δ))) + 2 * √v)
        ≤ 2 * δ * (2 * L + L + 2 * L) := by gcongr
      _ ≤ 10 * δ * L := by nlinarith
  · have h := uniformEntropyIntegral_mul_le 𝓕 F (a := 2 * δ) h2δ.le 1
    rw [mul_one] at h
    have h1 := SupremumCoupling.uniformEntropyIntegral_le_of_isVCType hVC hA0.le (by linarith)
      one_pos le_rfl
    refine h.trans ((mul_le_mul_right h1 _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [div_one, Real.log_one, mul_zero, Real.sqrt_zero, add_zero, one_mul]
    calc 2 * δ * (√(Real.log (1 + A ^ v)) + 2 * √v) ≤ 2 * δ * (2 * L + 2 * L) := by gcongr
      _ ≤ 10 * δ * L := by nlinarith

/-- `Φ(δ) = δ + K J(2δ) ≤ C₀ δ √(v log (A/δ))` for a VC-type class (`A ≥ e`, `v ≥ 1`,
`0 < δ ≤ 1`), `C₀ = vcMaximalConst`. -/
private lemma phi_le_of_isVCType {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {A v : ℝ}
    (hVC : SupremumCoupling.IsVCType 𝓕 F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ) ≤
      ENNReal.ofReal (vcMaximalConst * δ * √(v * Real.log (A / δ))) := by
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
  have hlogA : 1 ≤ Real.log A := by rw [Real.le_log_iff_exp_le hA0]; exact hA
  have hℓ1 : 1 ≤ Real.log (A / δ) :=
    hlogA.trans (Real.log_le_log hA0 (le_div_self hA0.le hδ0 hδ1))
  set L := √(v * Real.log (A / δ))
  have hL1 : 1 ≤ L := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le hv hℓ1)
  have hJ := uniformEntropyIntegral_two_mul_le_of_isVCType hVC hA hv hδ0 hδ1
  have hK : ((rademacherConst : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (rademacherConst : ℝ) :=
    (ENNReal.ofReal_coe_nnreal).symm
  have hK0 : (0 : ℝ) ≤ rademacherConst := NNReal.coe_nonneg _
  calc ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)
      ≤ ENNReal.ofReal (δ * L) + ENNReal.ofReal (rademacherConst : ℝ) *
          ENNReal.ofReal (10 * δ * L) := by
        rw [← hK]
        gcongr
        nlinarith
    _ = _ := by
        rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold vcMaximalConst
        ring

/-- **[CCK14], Corollary 5.1 (p. 1592) = [CCK16], Lemma 6.2 (p. 3649)**, with explicit
constants: let `P` be a probability measure, `𝓕` a countable class of measurable functions with
measurable envelope `F` (`|f| ≤ F`), `F ∈ L²(P)`, VC type with constants `A ≥ e`, `v ≥ 1`
(`SupremumCoupling.IsVCType`), and `‖f‖_{P,2} ≤ σ` on `𝓕` with `0 < σ ≤ ‖F‖_{P,2}`. Then for
`n ≥ 1`, with `M = max_{i ≤ n} F(Xᵢ)` (`envelopeMax`) and `C₀ = vcMaximalConst`,
`E ‖𝔾ₙ‖_𝓕 ≤ 4 C₀ √(v σ² log (A ‖F‖_{P,2}/σ)) + 32 C₀² (v ‖M‖₂/√n) log (A ‖F‖_{P,2}/σ)`.
[CCK14] state `E ‖𝔾ₙ‖_𝓕 ≲ √(v σ² log (A ‖F‖_{P,2}/σ)) + (v ‖M‖₂/√n) log (A ‖F‖_{P,2}/σ)`.
`IsVCType` bounds packing numbers over empirical measures, so a class that is VC type in the
sense of [CCK14] with `(A, v)` satisfies the hypothesis with `(2A, v)`. -/
theorem lintegral_empiricalSup_le_of_isVCType (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    {A v : ℝ} (hVC : SupremumCoupling.IsVCType 𝓕 F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    {σ : ℝ} (hσ : 0 < σ) (hσF : σ ≤ (eLpNorm F 2 P).toReal)
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal σ) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (4 * vcMaximalConst *
          √(v * σ ^ 2 * Real.log (A * (eLpNorm F 2 P).toReal / σ))) +
        ENNReal.ofReal (32 * vcMaximalConst ^ 2 * v *
          Real.log (A * (eLpNorm F 2 P).toReal / σ) / √(n : ℝ)) *
        eLpNorm (fun y : Fin n → 𝒳 => envelopeMax F y) 2 (Measure.pi fun _ : Fin n => P) := by
  set a := (eLpNorm F 2 P).toReal with hadef
  have hAt := hF2.eLpNorm_ne_top
  have ha : 0 < a := hσ.trans_le hσF
  have hF0 : eLpNorm F 2 P ≠ 0 := fun h => by
    rw [hadef, h, ENNReal.toReal_zero] at ha; exact lt_irrefl _ ha
  have hAa : eLpNorm F 2 P = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAt).symm
  set δ := σ / a with hδdef
  have hδ0 : 0 < δ := div_pos hσ ha
  have hδ1 : δ ≤ 1 := (div_le_one ha).2 hσF
  have hσδ : σ = δ * a := by rw [hδdef]; field_simp
  have hvar' : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P := fun f hf => by
    rw [hAa, ← ENNReal.ofReal_mul hδ0.le, ← hσδ]; exact hvar f hf
  have hmain := lintegral_empiricalSup_le_of_envelopeMax P hc hm hFm h𝓕F hF2 hF0 hδ0 hvar' hn
  have hΦ := phi_le_of_isVCType hVC hA hv hδ0 hδ1
  set m := eLpNorm (fun y : Fin n → 𝒳 => envelopeMax F y) 2 (Measure.pi fun _ : Fin n => P)
  set C₀ := vcMaximalConst with hC₀def
  have hC₀ : 1 ≤ C₀ := one_le_vcMaximalConst
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
  have hℓeq : Real.log (A * a / σ) = Real.log (A / δ) := by
    congr 1; rw [hδdef]; field_simp
  rw [hℓeq]
  set ℓ := Real.log (A / δ) with hℓdef
  have hlogA : 1 ≤ Real.log A := by rw [Real.le_log_iff_exp_le hA0]; exact hA
  have hℓ1 : 1 ≤ ℓ := hlogA.trans (Real.log_le_log hA0 (le_div_self hA0.le hδ0 hδ1))
  set L := √(v * ℓ) with hLdef
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = v * ℓ := Real.sq_sqrt (by nlinarith)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set x := C₀ * δ * L with hxdef
  have hx0 : 0 ≤ x := by positivity
  refine hmain.trans ((?_ : _ ≤ 4 * ENNReal.ofReal x * (1 + 8 * m * ENNReal.ofReal x /
      (ENNReal.ofReal (δ ^ 2 * √(n : ℝ)) * eLpNorm F 2 P)) * eLpNorm F 2 P).trans ?_)
  · gcongr
  by_cases hmt : m = ⊤
  · have hc : ENNReal.ofReal (32 * C₀ ^ 2 * v * ℓ / √(n : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by
        have : 0 < v := by linarith
        have : 0 < ℓ := by linarith
        positivity)).ne'
    rw [hmt, ENNReal.mul_top hc, add_top]
    exact le_top
  set mr := m.toReal with hmrdef
  have hmr0 : 0 ≤ mr := ENNReal.toReal_nonneg
  have hmm : m = ENNReal.ofReal mr := (ENNReal.ofReal_toReal hmt).symm
  have hR : ENNReal.ofReal (4 * x * (1 + 8 * mr * x / (δ ^ 2 * √(n : ℝ) * a)) * a) =
      4 * ENNReal.ofReal x * (1 + 8 * m * ENNReal.ofReal x /
        (ENNReal.ofReal (δ ^ 2 * √(n : ℝ)) * eLpNorm F 2 P)) * eLpNorm F 2 P := by
    rw [hAa, hmm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have hsq : √(v * σ ^ 2 * ℓ) = σ * L := by
    rw [show v * σ ^ 2 * ℓ = σ ^ 2 * (v * ℓ) by ring, Real.sqrt_mul (sq_nonneg σ),
      Real.sqrt_sq hσ.le]
  rw [← hR, hmm, hsq, ← ENNReal.ofReal_mul (by
      have : 0 < v := by linarith
      have : 0 < ℓ := by linarith
      positivity), ← ENNReal.ofReal_add (by positivity) (by
      have : 0 < v := by linarith
      have : 0 < ℓ := by linarith
      positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  rw [hxdef, hσδ, show 32 * C₀ ^ 2 * v * ℓ = 32 * C₀ ^ 2 * L ^ 2 by rw [hL2]; ring]
  field_simp
  ring

/-! ### [CCK16], Lemma 6.6 (= [CCK17], Lemma C.1) -/

section Lemma66

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- **[CCK16], Lemma 6.6 (p. 3650)** (= [CCK17], Lemma C.1, p. 2332; [CCK16] cite it as
Lemma A.8 of [CCK17]): if `P(ξ > x) ≤ A e^{-x/B}` for all `x > 0` (`A ≥ 0`, `B > 0`), then for
every `t ≥ 0`, `ξ³` is
integrable on `{ξ > t}` and `E[ξ³ 1{ξ > t}] ≤ 6A (t + B)³ e^{-t/B}`.
[CCK16] assume `ξ ≥ 0`, `A, B > 0` and `t > 0`; here `ξ` is any real random variable (on
`{ξ > t}`, `t ≥ 0`, only its positive part matters) and `t = 0` is allowed. The tail at `x = 0`
follows from those at `x > 0` by continuity from below, and the rest is the library's
`HighDimCLT.setIntegral_pow_three_le_of_exp_tail` (stated there for `ξ ≥ 0` with the
tail for `x ≥ 0`, as in [CCK17]) applied to `max ξ 0`. -/
theorem setIntegral_pow_three_le_of_tail {ξ : Ω → ℝ} (hξ : Measurable ξ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B)
    (htail : ∀ x, 0 < x → Q.real {ω | x < ξ ω} ≤ A * Real.exp (-(x / B))) {t : ℝ}
    (ht : 0 ≤ t) :
    IntegrableOn (fun ω => ξ ω ^ 3) {ω | t < ξ ω} Q ∧
      ∫ ω in {ω | t < ξ ω}, ξ ω ^ 3 ∂Q ≤ 6 * A * (t + B) ^ 3 * Real.exp (-(t / B)) := by
  set ξ' : Ω → ℝ := fun ω => max (ξ ω) 0 with hξ'def
  have hξ'm : Measurable ξ' := hξ.max measurable_const
  have hξ'0 : ∀ ω, 0 ≤ ξ' ω := fun ω => le_max_right _ _
  have hset' : ∀ x, 0 ≤ x → {ω | x < ξ' ω} = {ω | x < ξ ω} := by
    intro x hx
    ext ω
    simp only [hξ'def, mem_ofPred_eq, lt_max_iff]
    exact ⟨fun h => h.resolve_right (not_lt.2 hx), Or.inl⟩
  -- the tail at `0`
  have h0 : Q.real {ω | 0 < ξ ω} ≤ A := by
    set s : ℕ → Set Ω := fun k => {ω | 1 / ((k : ℝ) + 1) < ξ ω} with hsdef
    have hmono : Monotone s := by
      intro k l hkl ω hω
      simp only [hsdef, mem_ofPred_eq] at hω ⊢
      refine lt_of_le_of_lt ?_ hω
      gcongr
    have hU : {ω | 0 < ξ ω} = ⋃ k, s k := by
      ext ω
      simp only [hsdef, mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt h
        exact ⟨k, hk⟩
      · rintro ⟨k, hk⟩
        exact lt_trans (by positivity) hk
    have hle : Q {ω | 0 < ξ ω} ≤ ENNReal.ofReal A := by
      rw [hU, hmono.measure_iUnion]
      refine iSup_le fun k => ?_
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ((htail _ hk).trans ?_)
      calc A * Real.exp (-(1 / ((k : ℝ) + 1) / B)) ≤ A * 1 := by
            gcongr
            exact Real.exp_le_one_iff.2 (by
              have : 0 < 1 / ((k : ℝ) + 1) / B := by positivity
              linarith)
        _ = A := mul_one A
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hA hle
  have htail' : ∀ x, 0 ≤ x → Q.real {ω | x < ξ' ω} ≤ A * Real.exp (-(x / B)) := by
    intro x hx
    rw [hset' x hx]
    rcases hx.lt_or_eq with hx | hx
    · exact htail x hx
    · subst hx
      simpa using h0
  have h := HighDimCLT.setIntegral_pow_three_le_of_exp_tail hξ'm hξ'0 hA hB htail' ht
  rw [hset' t ht] at h
  have heq : EqOn (fun ω => ξ' ω ^ 3) (fun ω => ξ ω ^ 3) {ω | t < ξ ω} := by
    intro ω hω
    simp only [hξ'def, mem_ofPred_eq] at hω ⊢
    rw [max_eq_left (ht.trans hω.le)]
  have hS : MeasurableSet {ω | t < ξ ω} := measurableSet_lt measurable_const hξ
  refine ⟨h.1.congr_fun heq hS, ?_⟩
  rw [← setIntegral_congr_fun hS heq]
  exact h.2

end Lemma66

/-! ### Non-vacuity -/

section Example

/-- The three-element class `{x, −x, x/2}` of functions on `ℝ`, used with the unbounded
envelope `|x|` and standard Gaussian data in the non-vacuity examples of this file. -/
noncomputable def exampleClass : Set (ℝ → ℝ) := {fun x => x, fun x => -x, fun x => x / 2}

private lemma exampleClass_countable : exampleClass.Countable := by
  unfold exampleClass
  exact (Set.toFinite _).countable

private lemma exampleClass_measurable : ∀ f ∈ exampleClass, Measurable f := by
  rintro f (rfl | rfl | rfl) <;> fun_prop

private lemma exampleClass_abs_le : ∀ f ∈ exampleClass, ∀ z, |f z| ≤ |z| := by
  rintro f (rfl | rfl | rfl) z
  · exact le_rfl
  · rw [abs_neg]
  · rw [abs_div, abs_two]; linarith [abs_nonneg z]

private lemma memLp_abs_gaussian : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs

private lemma eLpNorm_abs_gaussian : eLpNorm (fun x : ℝ => |x|) 2 (gaussianReal 0 1) = 1 := by
  have h := eLpNorm_rpow_two_eq_ofReal_integral (μ := gaussianReal 0 1)
    continuous_abs.measurable memLp_abs_gaussian.integrable_sq
  simp only [sq_abs, SupremumCoupling.integral_sq_gaussianReal_zero_one,
    ENNReal.ofReal_one] at h
  calc eLpNorm (fun x : ℝ => |x|) 2 (gaussianReal 0 1)
      = (eLpNorm (fun x : ℝ => |x|) 2 (gaussianReal 0 1) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
        (ENNReal.rpow_rpow_inv two_ne_zero _).symm
    _ = 1 := by rw [h, ENNReal.one_rpow]

private lemma exampleClass_var : ∀ f ∈ exampleClass,
    eLpNorm f 2 (gaussianReal 0 1) ≤ ENNReal.ofReal 1 * eLpNorm (fun x : ℝ => |x|) 2
      (gaussianReal 0 1) := fun f hf => by
  rw [ENNReal.ofReal_one, one_mul]
  exact eLpNorm_mono_real (exampleClass_measurable f hf).aestronglyMeasurable
    fun z => by rw [Real.norm_eq_abs]; exact exampleClass_abs_le f hf z

private lemma eLpNorm_envelopeMax_abs_ne_top (n : ℕ) :
    eLpNorm (fun y : Fin n → ℝ => envelopeMax (fun x : ℝ => |x|) y) 2
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≠ ⊤ := by
  have hm : Measurable fun y : Fin n → ℝ => envelopeMax (fun x : ℝ => |x|) y :=
    measurable_envelopeMax continuous_abs.measurable
  have hi := integrable_envelopeMax_abs_sq n
  simp only [Real.rpow_two] at hi
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi).eLpNorm_ne_top

/-- **Non-vacuity of `lintegral_empiricalSup_le_of_envelopeMax`** ([CCK14], Theorem 5.2):
standard Gaussian data, the class `{x, −x, x/2}` with the unbounded envelope `|x|`, `δ = 1`;
every hypothesis is discharged for all `n ≥ 1`. -/
theorem lintegral_empiricalSup_le_of_envelopeMax_example {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup (gaussianReal 0 1) exampleClass n y
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      4 * (ENNReal.ofReal 1 + rademacherConst *
          uniformEntropyIntegral exampleClass (fun x : ℝ => |x|) (2 * 1)) *
        (1 + 8 * eLpNorm (fun y : Fin n → ℝ => envelopeMax (fun x : ℝ => |x|) y) 2
            (Measure.pi fun _ : Fin n => gaussianReal 0 1) *
          (ENNReal.ofReal 1 + rademacherConst *
            uniformEntropyIntegral exampleClass (fun x : ℝ => |x|) (2 * 1)) /
          (ENNReal.ofReal (1 ^ 2 * √(n : ℝ)) *
            eLpNorm (fun x : ℝ => |x|) 2 (gaussianReal 0 1))) *
        eLpNorm (fun x : ℝ => |x|) 2 (gaussianReal 0 1) :=
  lintegral_empiricalSup_le_of_envelopeMax (gaussianReal 0 1) exampleClass_countable
    exampleClass_measurable continuous_abs.measurable exampleClass_abs_le memLp_abs_gaussian
    (by rw [eLpNorm_abs_gaussian]; exact one_ne_zero) one_pos exampleClass_var hn

/-- **Non-vacuity of `lintegral_empiricalSup_le_of_isVCType`** ([CCK14], Corollary 5.1):
standard Gaussian data, the class `{x, −x, x/2}` (VC type with `A = 3 ≥ e`, `v = 1`, as a class
of three functions) with the unbounded envelope `|x|`, `σ = ‖|x|‖_{P,2} = 1`. Every hypothesis
is discharged for all `n ≥ 1`, and `‖max_i |Xᵢ|‖₂ < ∞`, so the bound
`E ‖𝔾ₙ‖ ≤ 4 C₀ √(log 3) + 32 C₀² log 3 ‖max_i |Xᵢ|‖₂ / √n` is finite. -/
theorem lintegral_empiricalSup_le_of_isVCType_example {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup (gaussianReal 0 1) exampleClass n y
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      ENNReal.ofReal (4 * vcMaximalConst * √(Real.log 3)) +
        ENNReal.ofReal (32 * vcMaximalConst ^ 2 * Real.log 3 / √(n : ℝ)) *
          eLpNorm (fun y : Fin n → ℝ => envelopeMax (fun x : ℝ => |x|) y) 2
            (Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
    eLpNorm (fun y : Fin n → ℝ => envelopeMax (fun x : ℝ => |x|) y) 2
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≠ ⊤ := by
  refine ⟨?_, eLpNorm_envelopeMax_abs_ne_top n⟩
  have hcard : exampleClass.encard ≤ ((3 : ℕ) : ℕ∞) := by
    refine (Set.encard_insert_le _ _).trans ?_
    have h2 := (Set.encard_insert_le ({fun x : ℝ => x / 2} : Set (ℝ → ℝ)) (fun x : ℝ => -x))
    rw [Set.encard_singleton] at h2
    calc _ ≤ (1 + 1 : ℕ∞) + 1 := by gcongr
      _ = ((3 : ℕ) : ℕ∞) := by norm_num
  have hVC := SupremumCoupling.isVCType_of_encard_le hcard (fun x : ℝ => |x|)
  have hA : Real.exp 1 ≤ ((3 : ℕ) : ℝ) := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have h := lintegral_empiricalSup_le_of_isVCType (gaussianReal 0 1) exampleClass_countable
    exampleClass_measurable continuous_abs.measurable exampleClass_abs_le memLp_abs_gaussian
    hVC hA le_rfl (σ := 1) one_pos (by rw [eLpNorm_abs_gaussian]; simp)
    (fun f hf => by
      have := exampleClass_var f hf
      rwa [eLpNorm_abs_gaussian, mul_one] at this) hn
  simpa [eLpNorm_abs_gaussian] using h

end Example

end SupremumCoupling
end EmpiricalProcess
