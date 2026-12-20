/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.StieltjesMap

/-!
# Wilcoxon and Nelson–Aalen (van der Vaart and Wellner (2023), Examples 3.10.19–3.10.20)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.1: Example 3.10.19 (Wilcoxon statistic, pp. 528–529) and Example 3.10.20
(Nelson–Aalen, pp. 529–530), as consequences of Lemma 3.10.18 (`Statistics/StieltjesMap.lean`,
whose encoding is used here: functions on `ℝ` in `ℓ^∞(ℝ)`, Stieltjes integrals against
Mathlib's Stieltjes vector measures).

## Main declarations

* **Example 3.10.19**: `stieltjesMap_cdfLInf` (`φ(F, G) = ∫ F dG = P(X ≤ Y)`, written
  `(P ⊗ Q){x ≤ y}`, through `vectorMeasure_cdf` and `stieltjesInt_univ_cdf`);
  `empCdfLInf_mem_stieltjesDom` (pairs of empirical distribution functions lie in the domain of
  Lemma 3.10.18 with `M = 1`, so `∫ 𝔽_m d𝔾_n` is covered); `weakConv_wilcoxon` (the delta
  method, any variation bound `M`, with derivative `(α, β) ↦ ∫ F dβ + ∫ α dG`).
* **Example 3.10.20**: `nelsonAalenMap` (`(A, B) ↦ ∫_{(−∞, ·]} (1/B) dA`, the composition of
  `(A, B) ↦ (1/B, A)` and the process map of Lemma 3.10.18); `hadamardDiff_nelsonAalenMap`
  (Hadamard differentiability with derivative `(α, β) ↦ ∫ (1/B) dα − ∫ (β/B²) dA`, through the
  chain rule, Example 3.10.27 and Lemma 3.10.18); `weakConv_nelsonAalen` (the delta method).
* Tools: `coe_compMapLInf_inv`, `monotone_empCdfLInf`, `measurable_cdfLInf`.
* Non-vacuity examples for all main theorems: the delta-method statements are instantiated with
  the Borel σ-field and a degenerate estimator with limit `0`; the Nelson–Aalen map with a
  left-continuous, discontinuous `1/B` (`naExampleB`).

## Deviations and generality

* Example 3.10.19: the delta method is stated for any estimators `X_n` of `(F, G)` with values
  in the domain and `r_n (X_n − (F, G)) ⇝ X₀`, `X₀` separable with values in the tangent set.
  The book's input, the joint convergence of `√(mn/(m + n))` times the two independent
  empirical processes to `(√(1 − λ) 𝔾_F, √λ 𝔾_G)` with independent Brownian bridges
  (`λ = lim m/(m + n)`), enters through this hypothesis; it is proved in
  `Statistics/DeltaMethodExamplesCLT.lean` (`weakConv_wilcoxon_empirical`). Mathlib's default
  product σ-field is not Borel on the non-separable `ℓ^∞(ℝ) × ℓ^∞(ℝ)`; any Borel instance is
  assumed.
* Example 3.10.20: the domain `nelsonAalenDom M` asks for `∫ |dA| ≤ M` and a measurable `B`;
  `B` may vanish (the book: `B ≥ ε`), since nonvanishing functions form a neighbourhood of a `B`
  with `|B| ≥ δ > 0`. At the point, `|B| ≥ δ > 0` and `1/B` is of bounded variation, right- or
  left-continuous (the book's `1/H̄`, with `H̄(t) = P(Z ≥ t)` the left-continuous survival
  function of the observations, is left-continuous: `lc = true`); no hypothesis on `A` is
  needed. The tangent set is `regLInf × stepClosure`, which is regulated × regulated
  (`stepClosure_eq_regLInf`) and contains pairs of cadlag functions with limits at `±∞`. The
  maps are defined for `t ∈ ℝ`; the book's restriction to `t ∈ [0, τ]` with `H(τ) < 1` (`H` the
  distribution function of `Z`, so that `H̄(τ) > 0`) corresponds to stopping the pair at `τ`
  (`(A(· ∧ τ), B(· ∧ τ))`, so that `B ≥ H̄(τ) > 0`), which is not stated as a separate theorem.

## Not formalized

* Example 3.10.19: the representation through Theorem 3.10.4. (The joint weak convergence of
  the two-sample empirical processes in `ℓ^∞(ℝ)²` and the path property of the limit are proved
  in `Statistics/DeltaMethodExamplesCLT.lean`, `weakConv_wilcoxon_empirical`; the normality of
  the limit and its variance in `Statistics/DeltaMethodExamplesCov.lean`,
  `weakConv_wilcoxon_gaussian`; the finite-dimensional laws of the joint limit, the
  Mann–Whitney count, the `√N` normalization and the null distribution in
  `Statistics/WilcoxonLimit.lean`.)
* Example 3.10.20: the covariance structure of the limit of `(H_n^{uc}, H̄_n)` and the
  martingale identification of the limit as `Z(C)` (the book refers to Revuz and Yor (1994)
  for the martingale calculus). (The empirical central limit theorem for the pair stopped at
  `τ`, with regulated limit paths, and the end-to-end theorem are in
  `Statistics/DeltaMethodExamplesCLT.lean`: `weakConv_censEmpPair`,
  `weakConv_nelsonAalen_censored`.)
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open TopologicalSpace (IsSeparable)
open scoped ENNReal

section Wilcoxon

/-- The Stieltjes vector measure of the distribution function of a probability measure `Q` is
`Q` (as a signed measure). -/
theorem vectorMeasure_cdf (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : BoundedVariationOn (cdf Q) univ) : hQ.vectorMeasure = Q.toSignedMeasure := by
  refine VectorMeasure.ext_of_Icc _ _ fun a b hab => ?_
  rw [hQ.vectorMeasure_Icc hab, (cdf Q).rightLim_eq,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc]
  have h := congrArg (fun m : Measure ℝ => m.real (Icc a b)) (measure_cdf Q)
  rw [← h, measureReal_def, StieltjesFunction.measure_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 ((cdf Q).mono.leftLim_le hab))]

/-- `∫ f dQ` for the distribution function of a probability measure `Q` is the Lebesgue integral
`∫ f dQ`. -/
theorem stieltjesInt_univ_cdf (Q : Measure ℝ) [IsProbabilityMeasure Q] (f : ℝ → ℝ) :
    stieltjesInt univ f (cdf Q) = ∫ x, f x ∂Q := by
  have hQ : BoundedVariationOn (cdf Q) univ := coe_cdfLInf Q ▸ boundedVariationOn_cdfLInf Q
  rw [stieltjesInt_of_bv hQ, VectorMeasure.setIntegral_univ, vectorMeasure_cdf Q hQ,
    ← lsmul_flip_real, VectorMeasure.integral_toSignedMeasure]

/-- **Example 3.10.19**, the parameter (van der Vaart and Wellner (2023), p. 528): for
distribution functions `F`, `G` of probability measures `P`, `Q`, `φ(F, G) = ∫ F dG = P(X ≤ Y)`
for independent `X ∼ P`, `Y ∼ Q`, written `(P ⊗ Q){(x, y) : x ≤ y}`. -/
theorem stieltjesMap_cdfLInf (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    stieltjesMap (cdfLInf P, cdfLInf Q) = (P.prod Q).real {p | p.1 ≤ p.2} := by
  rw [stieltjesMap]
  simp only [coe_cdfLInf]
  rw [stieltjesInt_univ_cdf]
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  rw [measureReal_def, Measure.prod_apply_symm hS]
  have hpre : ∀ y : ℝ, (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2} = Iic y := fun y => by
    ext x; simp
  simp_rw [hpre, cdf_eq_real, measureReal_def]
  rw [integral_toReal]
  · exact (Monotone.measurable fun a b hab => measure_mono (Iic_subset_Iic.2 hab)).aemeasurable
  · exact Eventually.of_forall fun y => measure_lt_top _ _

/-- The empirical distribution function is nondecreasing. -/
theorem monotone_empCdfLInf {n : ℕ} (y : Fin n → ℝ) : Monotone (⇑(empCdfLInf y) : ℝ → ℝ) := by
  intro a b hab
  rw [empCdfLInf_apply, empCdfLInf_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  by_cases ha : y i ∈ Iic a
  · have hb : y i ∈ Iic b := (mem_Iic.1 ha).trans hab
    simp [ha, hb]
  · by_cases hb : y i ∈ Iic b <;> simp [ha, hb]

theorem empCdfLInf_nonneg {n : ℕ} (y : Fin n → ℝ) (t : ℝ) : 0 ≤ empCdfLInf y t := by
  rw [empCdfLInf_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  by_cases h : y i ∈ Iic t <;> simp [h]

theorem empCdfLInf_le_one {n : ℕ} (y : Fin n → ℝ) (t : ℝ) : empCdfLInf y t ≤ 1 := by
  rw [empCdfLInf_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hle : ∑ i, (Iic t).indicator (fun _ => (1 : ℝ)) (y i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => by by_cases h : y i ∈ Iic t <;> simp [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  calc (n : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ => (1 : ℝ)) (y i) ≤ (n : ℝ)⁻¹ * n :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hn.ne')

/-- **Example 3.10.19**, the statistic: pairs of empirical distribution functions lie in the
domain of Lemma 3.10.18 with `M = 1`, so `∫ 𝔽_m d𝔾_n = stieltjesMap (𝔽_m, 𝔾_n)` (the
Mann–Whitney form of the Wilcoxon statistic) is covered. -/
theorem empCdfLInf_mem_stieltjesDom {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (empCdfLInf x, empCdfLInf y) ∈ stieltjesDom 1 := by
  refine ⟨(monotone_empCdfLInf x).measurable, ?_⟩
  simpa using eVariationOn_univ_le_of_monotone (monotone_empCdfLInf y) (empCdfLInf_nonneg y)
    (empCdfLInf_le_one y)

/-- **Example 3.10.19** (Wilcoxon statistic, van der Vaart and Wellner (2023), pp. 528–529), the
delta method: if `r_n → ∞`, the estimators `X_n = (F_n, G_n)` of `(F, G)` (distribution functions
of `P`, `Q`) lie in `stieltjesDom M` for large `n` (e.g. pairs of empirical distribution
functions with `M = 1`, `empCdfLInf_mem_stieltjesDom`), and `r_n (X_n − (F, G)) ⇝ X₀` with `X₀`
Borel measurable, separable, with values in `stieltjesTangent`, then
`r_n (∫ F_n dG_n − P(X ≤ Y)) ⇝ ∫ F dX₀,₂ + ∫ X₀,₁ dG` (the first integral by parts). Mathlib's
default product σ-field is not Borel on the non-separable `ℓ^∞(ℝ) × ℓ^∞(ℝ)`; any Borel
instance is assumed. -/
theorem weakConv_wilcoxon [MeasurableSpace (LInf ℝ × LInf ℝ)] [BorelSpace (LInf ℝ × LInf ℝ)]
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {M : ℝ} {X : ∀ n, Ω n → LInf ℝ × LInf ℝ}
    (hX : ∀ᶠ n in atTop, ∀ ω, X n ω ∈ stieltjesDom M)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → LInf ℝ × LInf ℝ} (hX₀ : Measurable X₀) (hX₀D : ∀ ω, X₀ ω ∈ stieltjesTangent)
    (hsep : ∃ S : Set (LInf ℝ × LInf ℝ), IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - (cdfLInf P, cdfLInf Q))) atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (stieltjesMap (X n ω) - (P.prod Q).real {p | p.1 ≤ p.2}))
      atTop (μ₀.map fun ω => stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤ (X₀ ω)) := by
  have h := ((hadamardDiff_stieltjesMap (B := cdfLInf Q) (boundedVariationOn_cdfLInf P)
    (sideLim_cdfLInf P) M).deltaMethod' hr hX hX₀ hX₀D hsep hconv).1
  rwa [stieltjesMap_cdfLInf] at h

end Wilcoxon

section NelsonAalen

/-- **The Nelson–Aalen map** of Example 3.10.20: `(A, B) ↦ (t ↦ ∫_{(−∞, t]} (1/B) dA)`, the
composition of `(A, B) ↦ (1/B, A)` (`compMapLInf`) and the process map of Lemma 3.10.18. -/
noncomputable def nelsonAalenMap (p : LInf ℝ × LInf ℝ) : LInf ℝ :=
  stieltjesProcMap (compMapLInf (fun y => y⁻¹) p.2, p.1)

/-- The domain of the Nelson–Aalen map: integrators of total variation at most `M` and measurable
`B` (the book: `B ≥ ε`; here `B` may vanish, as a stopped empirical survival function does with
positive probability, and `1/B` is then `compMapLInf`'s junk value). -/
def nelsonAalenDom (M : ℝ) : Set (LInf ℝ × LInf ℝ) :=
  {p | eVariationOn (⇑p.1) univ ≤ ENNReal.ofReal M ∧ Measurable (⇑p.2 : ℝ → ℝ)}

/-- The derivative of `(A, B) ↦ (1/B, A)` at `(A, B)`: `(α, β) ↦ (−β/B², α)`. -/
noncomputable def nelsonAalenInnerDeriv (B : LInf ℝ) :
    LInf ℝ × LInf ℝ →L[ℝ] LInf ℝ × LInf ℝ :=
  ((ContinuousLinearMap.mul ℝ (LInf ℝ) (linfOfFun fun x => -(B x ^ 2)⁻¹)).comp
    (ContinuousLinearMap.snd ℝ (LInf ℝ) (LInf ℝ))).prod
    (ContinuousLinearMap.fst ℝ (LInf ℝ) (LInf ℝ))

theorem coe_compMapLInf_inv {B : LInf ℝ} {δ : ℝ} (hδ : 0 < δ) (hB : ∀ x, δ ≤ |B x|) :
    ⇑(compMapLInf (fun y => y⁻¹) B) = fun x => (B x)⁻¹ := by
  funext x
  refine linfOfFun_apply (M := δ⁻¹) (fun y => ?_) x
  rw [abs_inv]
  exact inv_anti₀ hδ (hB y)

/-- **Example 3.10.20** (Nelson–Aalen, van der Vaart and Wellner (2023), pp. 529–530), the
differentiability claim: for `B` with `|B| ≥ δ > 0` such that `1/B` is of bounded variation and
right-continuous (`lc = false`) or left-continuous (`lc = true`; the book's `1/H̄`, with `H̄` the
survival function `H̄(t) = P(Z ≥ t)`, is left-continuous), the map
`(A, B) ↦ ∫_{(−∞, ·]} (1/B) dA` on `nelsonAalenDom M` is Hadamard differentiable at `(A, B)`
tangentially to `regLInf × stepClosure`, with derivative
`(α, β) ↦ ∫_{(−∞, ·]} (1/B) dα − ∫_{(−∞, ·]} (β/B²) dA` (the first integral by parts). No
hypothesis on `A` is needed: `∫ |dA| ≤ M` follows from the domain. -/
theorem hadamardDiff_nelsonAalenMap {lc : Bool} {A B : LInf ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ x, δ ≤ |B x|) (hBi : BoundedVariationOn (fun x => (B x)⁻¹) univ)
    (hBc : ∀ x, sideLim (!lc) (fun x => (B x)⁻¹) x = (B x)⁻¹) (M : ℝ) :
    HadamardDiff nelsonAalenMap (nelsonAalenDom M) (A, B)
      ((regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)))
      (fun h => linfOfFun fun t : ℝ =>
        stieltjesDerivAt lc (fun x => (B x)⁻¹) A t (nelsonAalenInnerDeriv B h)) := by
  have hcoe := coe_compMapLInf_inv hδ hB
  set g : LInf ℝ × LInf ℝ → LInf ℝ × LInf ℝ :=
    fun p => (compMapLInf (fun y => y⁻¹) p.2, p.1) with hg
  -- the inner map is Fréchet differentiable: nonvanishing functions form a neighbourhood of `B`
  have hgF : HasFDerivAt g (nelsonAalenInnerDeriv B) (A, B) := by
    have hnhds : {C : LInf ℝ | ∀ x, C x ≠ 0} ∈ 𝓝 B := by
      refine Metric.mem_nhds_iff.2 ⟨δ, hδ, fun C hC x hx => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hC
      have h1 := abs_apply_sub_le C B x
      rw [hx, zero_sub, abs_neg] at h1
      linarith [hB x]
    have hinv := (hasFDerivWithinAt_invMapLInf hδ hB).hasFDerivAt hnhds
    have h2 := HasFDerivAt.comp (f := fun p : LInf ℝ × LInf ℝ => p.2) (A, B) hinv
      hasFDerivAt_snd
    exact h2.prodMk hasFDerivAt_fst
  have hgH : HadamardDiff g (nelsonAalenDom M) (A, B)
      ((regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ))) (nelsonAalenInnerDeriv B) :=
    HasFDerivWithinAt.hadamardDiff hgF.hasFDerivWithinAt _
  -- the outer map (Lemma 3.10.18 for `ψ`)
  have hAi : BoundedVariationOn (⇑(compMapLInf (fun y => y⁻¹) B)) univ := by rw [hcoe]; exact hBi
  have hAc : ∀ x, sideLim (!lc) (⇑(compMapLInf (fun y => y⁻¹) B)) x =
      compMapLInf (fun y => y⁻¹) B x := by
    rw [hcoe]; exact hBc
  have hψ := hadamardDiff_stieltjesProcMap (B := A) hAi hAc M
  -- the inner derivative maps the tangent set into `stieltjesTangent`
  have hsq : linfOfFun (fun x => -(B x ^ 2)⁻¹) ∈ stepClosure := by
    refine linfOfFun_mem_stepClosure_of_bv (K := δ⁻¹ ^ 2) ?_ (fun x => ?_)
    · have := (boundedVariationOn_const (-1)).mul (hBi.mul hBi)
      convert this using 1
      funext x
      simp only [Pi.mul_apply]
      rw [sq, mul_inv]
      ring
    · rw [abs_neg, abs_inv, abs_pow, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le (hB x) 2)
  have himg : nelsonAalenInnerDeriv B ''
      ((regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ))) ⊆ stieltjesTangent := by
    rintro _ ⟨h, ⟨h1, h2⟩, rfl⟩
    exact ⟨mul_mem_stepClosure hsq h2, h1⟩
  have hmaps : MapsTo g (nelsonAalenDom M) (stieltjesDom M) := fun p hp =>
    ⟨measurable_linfOfFun hp.2.inv, hp.1⟩
  have := (hψ.mono himg).comp hgH hmaps
  rw [hcoe] at this
  exact this

/-- **Example 3.10.20** (Nelson–Aalen), the delta method: under the hypotheses of
`hadamardDiff_nelsonAalenMap`, if `r_n → ∞`, the estimators `X_n` of `(A, B)` lie in
`nelsonAalenDom M` for large `n`, and `r_n (X_n − (A, B)) ⇝ X₀` with `X₀` Borel measurable,
separable, with values in `regLInf × stepClosure`, then `r_n (Λ_n − Λ) ⇝ Λ'(X₀)` in `ℓ^∞(ℝ)`, for
`Λ_n = nelsonAalenMap X_n` and `Λ = nelsonAalenMap (A, B)`. Mathlib's default product σ-field is
not Borel on the non-separable `ℓ^∞(ℝ) × ℓ^∞(ℝ)`; any Borel instance is assumed. -/
theorem weakConv_nelsonAalen [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] {lc : Bool} {A B : LInf ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ x, δ ≤ |B x|) (hBi : BoundedVariationOn (fun x => (B x)⁻¹) univ)
    (hBc : ∀ x, sideLim (!lc) (fun x => (B x)⁻¹) x = (B x)⁻¹) {M : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {X : ∀ n, Ω n → LInf ℝ × LInf ℝ} (hX : ∀ᶠ n in atTop, ∀ ω, X n ω ∈ nelsonAalenDom M)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → LInf ℝ × LInf ℝ} (hX₀ : Measurable X₀)
    (hX₀D : ∀ ω, X₀ ω ∈ (regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)))
    (hsep : ∃ S : Set (LInf ℝ × LInf ℝ), IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - (A, B))) atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (nelsonAalenMap (X n ω) - nelsonAalenMap (A, B))) atTop
      (μ₀.map fun ω => linfOfFun fun t : ℝ =>
        stieltjesDerivAt lc (fun x => (B x)⁻¹) A t (nelsonAalenInnerDeriv B (X₀ ω))) :=
  ((hadamardDiff_nelsonAalenMap (A := A) hδ hB hBi hBc M).deltaMethod' hr hX hX₀ hX₀D hsep
    hconv).1

end NelsonAalen

/-! ### Non-vacuity -/

section NonVacuity

theorem measurable_cdfLInf (P : Measure ℝ) : Measurable (⇑(cdfLInf P) : ℝ → ℝ) := by
  rw [coe_cdfLInf]; exact (cdf P).mono.measurable

/-- Non-vacuity of `weakConv_wilcoxon`, with the Borel σ-field on `ℓ^∞(ℝ) × ℓ^∞(ℝ)` (a degenerate
estimator equal to `(F, G)`, limit `0`). -/
example (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : True := by
  let _ : MeasurableSpace (LInf ℝ × LInf ℝ) := borel _
  have _ : BorelSpace (LInf ℝ × LInf ℝ) := ⟨rfl⟩
  have : WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun n (_ : Unit) => (n : ℝ) •
        (stieltjesMap (cdfLInf P, cdfLInf Q) - (P.prod Q).real {p | p.1 ≤ p.2})) atTop
      ((Measure.dirac ()).map fun _ =>
        stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤ 0) := by
    refine weakConv_wilcoxon (M := 1) (X := fun _ _ => (cdfLInf P, cdfLInf Q))
      (X₀ := fun _ : Unit => 0) tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun _ _ => ⟨measurable_cdfLInf P, ?_⟩)
      measurable_const (fun _ => ⟨stepClosure.zero_mem, regLInf.zero_mem⟩)
      ⟨{0}, (countable_singleton 0).isSeparable, by simp⟩ ?_
    · rw [ENNReal.ofReal_one]; exact eVariationOn_cdfLInf_le Q
    · simp only [sub_self, smul_zero]
      rw [Measure.map_const, measure_univ, one_smul]
      exact weakConv_const_dirac 0
  trivial

/-- The function `B = 1 + 1_{(−∞, 0]}` used in the Nelson–Aalen non-vacuity examples: `1/B` is
nondecreasing, left- but not right-continuous at `0`. -/
noncomputable def naExampleB : LInf ℝ :=
  indLInf univ + indLInf (Iic 0)

theorem naExampleB_inv : (fun x => (naExampleB x)⁻¹) =
    fun y : ℝ => if y ≤ 0 then (2 : ℝ)⁻¹ else 1 := by
  funext y
  rw [naExampleB, FunLike.coe_add, Pi.add_apply, coe_indLInf_Iic, coe_indLInf, indicator_univ]
  by_cases hy : y ≤ 0 <;> norm_num [hy]

theorem naExampleB_abs (x : ℝ) : 1 ≤ |naExampleB x| := by
  rw [naExampleB, FunLike.coe_add, Pi.add_apply, coe_indLInf_Iic, coe_indLInf, indicator_univ]
  by_cases hx : x ≤ 0 <;> norm_num [hx]

theorem naExampleB_bv : BoundedVariationOn (fun x => (naExampleB x)⁻¹) univ := by
  rw [naExampleB_inv]
  refine MonotoneOn.boundedVariationOn (C := 1) (fun a _ b _ hab => ?_) (fun x _ => ?_)
  · by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> simp [ha, hb] <;> linarith
  · by_cases hx : x ≤ 0 <;> norm_num [hx, abs_of_pos]

theorem naExampleB_lc (x : ℝ) : sideLim (!true) (fun x => (naExampleB x)⁻¹) x =
    (naExampleB x)⁻¹ := by
  rw [Bool.not_true, sideLim_false, naExampleB_inv]
  exact (leftLim_ite_le x).trans (congrFun naExampleB_inv x).symm

/-- Non-vacuity of `hadamardDiff_nelsonAalenMap` with a left-continuous, discontinuous `1/B`
(`lc = true`): `A` a distribution function and `B = 1 + 1_{(−∞, 0]}`. -/
example (P : Measure ℝ) :
    HadamardDiff nelsonAalenMap (nelsonAalenDom 1) (cdfLInf P, naExampleB)
      ((regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)))
      (fun h => linfOfFun fun t : ℝ => stieltjesDerivAt true
        (fun x => (naExampleB x)⁻¹) (cdfLInf P) t (nelsonAalenInnerDeriv naExampleB h)) :=
  hadamardDiff_nelsonAalenMap one_pos naExampleB_abs naExampleB_bv naExampleB_lc 1

/-- Non-vacuity of `weakConv_nelsonAalen`, with the Borel σ-field (a degenerate estimator, limit
`0`). -/
example (P : Measure ℝ) : True := by
  let _ : MeasurableSpace (LInf ℝ × LInf ℝ) := borel _
  have _ : BorelSpace (LInf ℝ × LInf ℝ) := ⟨rfl⟩
  have : WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun n (_ : Unit) => (n : ℝ) • (nelsonAalenMap (cdfLInf P, naExampleB) -
        nelsonAalenMap (cdfLInf P, naExampleB))) atTop
      ((Measure.dirac ()).map fun _ => linfOfFun fun t : ℝ => stieltjesDerivAt true
        (fun x => (naExampleB x)⁻¹) (cdfLInf P) t (nelsonAalenInnerDeriv naExampleB 0)) := by
    refine weakConv_nelsonAalen (lc := true) one_pos naExampleB_abs naExampleB_bv naExampleB_lc
      (M := 1) (X := fun _ _ => (cdfLInf P, naExampleB)) (X₀ := fun _ : Unit => 0)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun _ _ => ⟨?_, ?_⟩)
      measurable_const (fun _ => ⟨regLInf.zero_mem, stepClosure.zero_mem⟩)
      ⟨{0}, (countable_singleton 0).isSeparable, by simp⟩ ?_
    · rw [ENNReal.ofReal_one]; exact eVariationOn_cdfLInf_le P
    · exact stepSpan_le_measurable (stepSpan.add_mem (indLInf_mem_stepSpan (Or.inl rfl))
        (indLInf_mem_stepSpan (Or.inr (Or.inl ⟨0, rfl⟩))))
    · simp only [sub_self, smul_zero]
      rw [Measure.map_const, measure_univ, one_smul]
      exact weakConv_const_dirac 0
  trivial

end NonVacuity

end EmpiricalProcess
