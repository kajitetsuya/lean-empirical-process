/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.WeightedIocDonsker

/-!
# Example 2.11.15 (iii): the integral test for the weighted empirical distribution function

van der Vaart and Wellner (2023), §2.11.2, **Example 2.11.15** (p. 305). For
`q : (0, 1/2] → ℝ₊` with `1/q` decreasing and `P` the uniform law on `[0, 1]`, the book quotes
the Chibisov–O'Reilly theorem (Shorack and Wellner (1986), p. 462) for the equivalence of
(i) `𝓕 = {1_{(0,t]} / q(t) : 0 < t ≤ 1/2}` is `P`-Donsker;
(ii) `𝓕` is pre-Gaussian and `1/q(t) = o(t^{-1/2})`;
(iii) `∫₀^{1/2} t⁻¹ exp(−ε q²(t)/t) dt < ∞` for every `ε > 0`;
and says that (ii) ⇔ (iii) "can be argued from properties of Brownian motion". The library proves
(i) ⇔ (ii) (`isDonsker_scaledIocClass_iff`, `EmpiricalProcess.Donsker.WeightedIocDonsker`). This
file adds (iii).

## Main declarations

* `WeightedIntegralTest q`: condition (iii).
* `tendsto_sqrt_mul_inv_of_weightedIntegralTest`: **(iii) ⇒ `1/q(t) = o(t^{-1/2})`**, the second
  half of (ii), proved directly (no Brownian motion needed).
* `ChibisovOReillyCriterion`: the equivalence (i) ⇔ (iii) for the uniform law, as quoted by the
  book, as an explicit hypothesis.
* `isDonsker_scaledIocClass_iff_weightedIntegralTest`: **(i) ⇔ (iii)** under that hypothesis.
* `isPreGaussian_scaledIocClass_of_weightedIntegralTest`: **(iii) ⇒ (ii)** under that hypothesis
  (with (i) ⇒ (ii) from the library, which needs no further hypothesis).
* `weightedIntegralTest_of_isPreGaussian`, `isPreGaussian_and_tendsto_iff_weightedIntegralTest`:
  **(ii) ⇒ (iii)** and **(ii) ⇔ (iii)**, which also use Proposition 2.2.21
  (`GaussianContinuityMajorizingCriterion`) through (ii) ⇒ (i).
* `weightedIntegralTest_one`, `not_weightedIntegralTest_sqrt`, `not_isDonsker_scaledIocClass_sqrt`:
  examples. For `q ≡ 1`, (iii) holds; for `q(t) = √t`, (iii) fails (by the direct implication
  above) and `𝓕` is not Donsker (by (i) ⇒ (ii)), without any cited hypothesis.

## Relation to the book and the cited hypothesis

* The book does not prove (iii) ⇔ (i) or (iii) ⇔ (ii); it cites the Chibisov–O'Reilly theorem.
  The library has no Brownian motion path theory (law of the iterated logarithm, upper and lower
  classes at `0`), which any proof of (ii) ⇒ (iii) or (iii) ⇒ pre-Gaussianity needs. The
  equivalence (i) ⇔ (iii) therefore enters as the explicit hypothesis `ChibisovOReillyCriterion`,
  stated for the book's setting (uniform law on `[0, 1]`, `q > 0` on `(0, 1/2]`, `1/q`
  nonincreasing). Chibisov (1964) proved the weighted theorem under regularity conditions on
  `q` and O'Reilly (1974) for continuous `q` (Shorack and Wellner (1986), Theorem 11.5.1,
  p. 462, continuous `q`, in special-construction form); the form for weights positive and
  monotone near `0` without continuity is due to Csörgő, Csörgő, Horváth and Mason (1986),
  *Ann. Probab.* 14, 31–85, Theorem 4.2.1 (p. 67) and Theorem 3.4 (p. 57). The Donsker
  formulation used here follows from these by the standard argument (a tight version of the
  Brownian bridge divided by `q`, together with `√t / q(t) → 0`), not verbatim.
* The implication (iii) ⇒ `√t / q(t) → 0` is proved here: if `√tₖ / q(tₖ) ≥ c` along `tₖ ↓ 0`,
  then monotonicity gives `q²(t)/t ≤ 2/c²` on `[tₖ/2, tₖ]`, so the integrand is at least
  `e^{−2ε/c²}/tₖ` there and each such interval contributes at least `e^{−2ε/c²}/2`, against the
  absolute continuity of a finite integral.
* As in `EmpiricalProcess.Donsker.WeightedIocDonsker`, `1/q` is read as `(q t)⁻¹`; here `q > 0`
  on `(0, 1/2]` (the book's `ℝ₊`). The integral in (iii) is a lower Lebesgue integral of a
  nonnegative function over `(0, 1/2]`, so no measurability or integrability of `q` is assumed.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped ENNReal NNReal Topology

section WeightedIntegralTest

/-- **Condition (iii) of Example 2.11.15** (van der Vaart and Wellner (2023), p. 305):
`∫₀^{1/2} t⁻¹ exp(−ε q²(t)/t) dt < ∞` for every `ε > 0`, as a lower Lebesgue integral over
`(0, 1/2]`. -/
def WeightedIntegralTest (q : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t⁻¹ * exp (-(ε * q t ^ 2 / t))) ≠ ⊤

/-- **Example 2.11.15, (iii) ⇒ `1/q(t) = o(t^{-1/2})`** (van der Vaart and Wellner (2023),
p. 305): if `q > 0` on `(0, 1/2]`, `1/q` is nonincreasing there and the integral test (iii)
holds (already for one `ε > 0`; here `ε = 1`), then `√t / q(t) → 0` as `t ↓ 0`. The book obtains
this through the Chibisov–O'Reilly theorem; the proof here is direct (see the module
documentation). -/
theorem tendsto_sqrt_mul_inv_of_weightedIntegralTest {q : ℝ → ℝ}
    (hq : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2))) (h : WeightedIntegralTest q) :
    Tendsto (fun t => √t * (q t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc0, hc⟩ := hcon
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t⁻¹ * exp (-(1 * q t ^ 2 / t))) with hf
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2)) with hμ
  set κ : ℝ := exp (-(2 / c ^ 2)) with hκ
  have hκ0 : 0 < κ := exp_pos _
  have hfin : ∫⁻ t, f t ∂μ ≠ ⊤ := h 1 one_pos
  obtain ⟨δ₀, hδ₀, habs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ε := ENNReal.ofReal (κ / 2)) (ENNReal.ofReal_pos.2 (half_pos hκ0)).ne'
  obtain ⟨δr, -, hδrpos, hδr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ₀
  have hδr0 : 0 < δr := ENNReal.ofReal_pos.1 hδrpos
  obtain ⟨t, ht0, htδ, hct⟩ := hc (min δr (1 / 2)) (lt_min_iff.2 ⟨hδr0, by norm_num⟩)
  have ht0' : 0 < t := ht0
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0'] at htδ
  have htI : t ∈ Ioc (0 : ℝ) (1 / 2) := ⟨ht0', (htδ.trans_le (min_le_right _ _)).le⟩
  have hqt := hq t htI
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hct
  -- `q(t)²/t ≤ 1/c²`
  have h1 : c * q t ≤ √t := by
    have := mul_le_mul_of_nonneg_right hct hqt.le
    rwa [mul_assoc, inv_mul_cancel₀ hqt.ne', mul_one] at this
  have h2 : c ^ 2 * q t ^ 2 ≤ t := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, Real.sq_sqrt ht0'.le] at this
  -- the lower bound on `[t/2, t]`
  have hlow : ∀ y ∈ Icc (t / 2) t, ENNReal.ofReal (t⁻¹ * κ) ≤ f y := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hyI : y ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hy0, hy.2.trans htI.2⟩
    have hqy := hq y hyI
    have hqyt : q y ≤ q t := by
      have := hanti hyI htI hy.2
      exact (inv_le_inv₀ hqt hqy).1 this
    have hsq : q y ^ 2 / y ≤ 2 / c ^ 2 := by
      calc q y ^ 2 / y ≤ q t ^ 2 / (t / 2) :=
            div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hqy.le hqyt 2) (by positivity) hy.1
        _ ≤ 2 / c ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul ((inv_le_inv₀ ht0' hy0).2 hy.2) ?_ hκ0.le (inv_nonneg.2 hy0.le)
    rw [hκ, one_mul]
    exact exp_le_exp.2 (neg_le_neg hsq)
  have hsub : Icc (t / 2) t ⊆ Ioc (0 : ℝ) (1 / 2) := fun y hy =>
    ⟨by linarith [hy.1], hy.2.trans htI.2⟩
  have hμs : μ (Icc (t / 2) t) < δ₀ := by
    rw [hμ, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hsub, Real.volume_Icc]
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hδr
    linarith [htδ.trans_le (min_le_left _ _)]
  have hup := habs _ hμs
  have hge : ENNReal.ofReal (κ / 2) ≤ ∫⁻ y in Icc (t / 2) t, f y ∂μ := by
    rw [hμ, Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hsub]
    calc ENNReal.ofReal (κ / 2) = ∫⁻ _y in Icc (t / 2) t, ENNReal.ofReal (t⁻¹ * κ) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
      _ ≤ ∫⁻ y in Icc (t / 2) t, f y := setLIntegral_mono' measurableSet_Icc hlow
  exact absurd (hge.trans_lt hup) (lt_irrefl _)

/-- **The Chibisov–O'Reilly theorem in the form quoted in Example 2.11.15** (van der Vaart and
Wellner (2023), p. 305, citing Shorack and Wellner (1986), p. 462): for `P` the uniform law on
`[0, 1]` and `q : (0, 1/2] → (0, ∞)` with `1/q` nonincreasing, the class
`{1_{(0,t]} / q(t) : 0 < t ≤ 1/2}` is `P`-Donsker if and only if
`∫₀^{1/2} t⁻¹ exp(−ε q²(t)/t) dt < ∞` for every `ε > 0`. The book does not prove this; it is
taken here as an explicit hypothesis. Sources: Shorack and Wellner (1986), Theorem 11.5.1,
p. 462 (continuous `q`, special-construction form; Chibisov (1964) under regularity conditions,
O'Reilly (1974) for continuous `q`), and, for weights positive and monotone near `0` without
continuity, Csörgő, Csörgő, Horváth and Mason (1986), *Ann. Probab.* 14, 31–85, Theorem 4.2.1
(p. 67) and Theorem 3.4 (p. 57). The Donsker formulation follows from these by the standard
argument (a tight version of the Brownian bridge divided by `q`, together with
`√t / q(t) → 0`), not verbatim. -/
def ChibisovOReillyCriterion : Prop :=
  ∀ q : ℝ → ℝ, (∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < q t) →
    AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2)) →
    ∀ _ : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)),
      (IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (scaledIocClass q) ↔ WeightedIntegralTest q)

/-- The uniform law on `[0, 1]` is Lebesgue measure on `(0, 1/2]`. -/
theorem volume_restrict_Icc_zero_one_restrict_Ioc :
    (volume.restrict (Icc (0 : ℝ) 1)).restrict (Ioc 0 (1 / 2)) =
      volume.restrict (Ioc 0 (1 / 2)) := by
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))]

/-- **Example 2.11.15, (i) ⇔ (iii)** (van der Vaart and Wellner (2023), p. 305), under the
Chibisov–O'Reilly theorem (`ChibisovOReillyCriterion`, a cited hypothesis). -/
theorem isDonsker_scaledIocClass_iff_weightedIntegralTest (hCO : ChibisovOReillyCriterion)
    [hP : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))] {q : ℝ → ℝ}
    (hq : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2))) :
    IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (scaledIocClass q) ↔ WeightedIntegralTest q :=
  hCO q hq hanti hP

/-- **Example 2.11.15, (iii) ⇒ (ii)** (van der Vaart and Wellner (2023), p. 305), under the
Chibisov–O'Reilly theorem: (iii) gives (i) by `ChibisovOReillyCriterion`, and (i) gives
pre-Gaussianity (`IsDonsker.isPreGaussian_scaledIocClass`). The other half of (ii),
`1/q(t) = o(t^{-1/2})`, follows from (iii) without any hypothesis
(`tendsto_sqrt_mul_inv_of_weightedIntegralTest`). -/
theorem isPreGaussian_scaledIocClass_of_weightedIntegralTest (hCO : ChibisovOReillyCriterion)
    [hP : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))] {q : ℝ → ℝ}
    (hq : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2))) (h : WeightedIntegralTest q) :
    IsPreGaussian (volume.restrict (Icc (0 : ℝ) 1)) (scaledIocClass q) ∧
      Tendsto (fun t => √t * (q t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  ⟨((hCO q hq hanti hP).2 h).isPreGaussian_scaledIocClass,
    tendsto_sqrt_mul_inv_of_weightedIntegralTest hq hanti h⟩

/-- **Example 2.11.15, (ii) ⇒ (iii)** (van der Vaart and Wellner (2023), p. 305): (ii) gives
(i) by the book's argument (`isDonsker_scaledIocClass`, which uses Proposition 2.2.21 as the
hypothesis `GaussianContinuityMajorizingCriterion`), and (i) gives (iii) by the Chibisov–O'Reilly
theorem (`ChibisovOReillyCriterion`). -/
theorem weightedIntegralTest_of_isPreGaussian (hcrit : GaussianContinuityMajorizingCriterion)
    (hCO : ChibisovOReillyCriterion)
    [hP : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))] {q : ℝ → ℝ}
    (hq : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2)))
    (hpre : IsPreGaussian (volume.restrict (Icc (0 : ℝ) 1)) (scaledIocClass q))
    (ho : Tendsto (fun t => √t * (q t)⁻¹) (𝓝[>] 0) (𝓝 0)) : WeightedIntegralTest q :=
  (hCO q hq hanti hP).1 (isDonsker_scaledIocClass hcrit volume_restrict_Icc_zero_one_restrict_Ioc
    (fun t ht => (hq t ht).le) hanti ho hpre)

/-- **Example 2.11.15, (ii) ⇔ (iii)** (van der Vaart and Wellner (2023), p. 305), under
Proposition 2.2.21 (`GaussianContinuityMajorizingCriterion`, used for (ii) ⇒ (i)) and the
Chibisov–O'Reilly theorem (`ChibisovOReillyCriterion`, used for (i) ⇔ (iii)). -/
theorem isPreGaussian_and_tendsto_iff_weightedIntegralTest
    (hcrit : GaussianContinuityMajorizingCriterion) (hCO : ChibisovOReillyCriterion)
    [IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))] {q : ℝ → ℝ}
    (hq : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2))) :
    (IsPreGaussian (volume.restrict (Icc (0 : ℝ) 1)) (scaledIocClass q) ∧
      Tendsto (fun t => √t * (q t)⁻¹) (𝓝[>] 0) (𝓝 0)) ↔ WeightedIntegralTest q :=
  ⟨fun h => weightedIntegralTest_of_isPreGaussian hcrit hCO hq hanti h.1 h.2,
    isPreGaussian_scaledIocClass_of_weightedIntegralTest hCO hq hanti⟩

/-- **(iii) holds for `q ≡ 1`**: `t⁻¹ exp(−ε/t) ≤ 1/ε` (since `exp(ε/t) ≥ ε/t`), so the
integral over `(0, 1/2]` is at most `1/(2ε)`. Together with `isDonsker_scaledIocClass_one` this
is consistent with the Chibisov–O'Reilly theorem, and it shows that the hypothesis of
`tendsto_sqrt_mul_inv_of_weightedIntegralTest` can hold. -/
theorem weightedIntegralTest_one : WeightedIntegralTest fun _ => 1 := by
  intro ε hε
  have hfin : ∫⁻ _t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal ε⁻¹ ≠ ⊤ := by
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hfin ?_
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
  have ht0 : 0 < t := ht.1
  have hx : ε / t ≤ exp (ε / t) := by linarith [add_one_le_exp (ε / t)]
  have hexp : exp (-(ε * 1 ^ 2 / t)) = (exp (ε / t))⁻¹ := by
    rw [one_pow, mul_one, exp_neg]
  rw [hexp, ← mul_inv, inv_le_inv₀ (by positivity) hε]
  calc ε = t * (ε / t) := by field_simp
    _ ≤ t * exp (ε / t) := by gcongr

/-- **(iii) fails for `q(t) = √t`**, by `tendsto_sqrt_mul_inv_of_weightedIntegralTest`, since
`√t / √t = 1` does not tend to `0`. -/
theorem not_weightedIntegralTest_sqrt : ¬ WeightedIntegralTest fun t => √t := by
  intro h
  have hlim := tendsto_sqrt_mul_inv_of_weightedIntegralTest (q := fun t => √t)
    (fun t ht => Real.sqrt_pos.2 ht.1)
    (fun s hs t ht hst => inv_anti₀ (Real.sqrt_pos.2 hs.1) (Real.sqrt_le_sqrt hst)) h
  have hone : Tendsto (fun t : ℝ => √t * (√t)⁻¹) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
      (mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne').symm)
  exact one_ne_zero (tendsto_nhds_unique hone hlim)

/-- **The class `{1_{(0,t]} / √t : 0 < t ≤ 1/2}` is not Donsker** under the uniform law on
`[0, 1]`, by (i) ⇒ (ii) (`IsDonsker.tendsto_sqrt_mul_inv_scaledIocClass`), with no cited
hypothesis. This is the case `q(t) = √t` of Example 2.11.15 (van der Vaart and Wellner (2023),
p. 305), in which (iii) also fails (`not_weightedIntegralTest_sqrt`). -/
theorem not_isDonsker_scaledIocClass_sqrt
    [IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))] :
    ¬ IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (scaledIocClass fun t => √t) := by
  intro h
  have hlim := h.tendsto_sqrt_mul_inv_scaledIocClass volume_restrict_Icc_zero_one_restrict_Ioc
    (fun t ht => Real.sqrt_nonneg t)
    (fun s hs t ht hst => inv_anti₀ (Real.sqrt_pos.2 hs.1) (Real.sqrt_le_sqrt hst))
  have hone : Tendsto (fun t : ℝ => √t * (√t)⁻¹) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
      (mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne').symm)
  exact one_ne_zero (tendsto_nhds_unique hone hlim)

end WeightedIntegralTest

end EmpiricalProcess
