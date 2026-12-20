/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.StieltjesExamples
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The product integral (van der Vaart and Wellner (2023), §3.10.5.5)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5 "The Product Integral", p. 538, and Problem 3.10.5 (p. 545): the product integral as
the unique solution of a Volterra equation. Lemma 3.10.32 is in
`Statistics/ProductIntegralMap.lean`, Example 3.10.33 in `Statistics/KaplanMeier.lean`.

## Encoding

* Functions live on all of `ℝ`, in `ℓ^∞(ℝ)` (`LInf ℝ`, uniform norm), and Stieltjes integrals are
  integrals against Mathlib's Stieltjes vector measure of a function of bounded variation, as in
  `Statistics/StieltjesMap.lean` (`stieltjesInt`; the measure gives mass `D(b+) − D(a+)` to
  `(a, b]`, so it is the Lebesgue–Stieltjes measure of the right-continuous version of `D`). A
  function `A ∈ D[0, b]` is encoded by its constant extension (`A(0)` on `(−∞, 0]`, `A(b)` on
  `[b, ∞)`), for which `∫_{(−∞, t]} · dA` is the book's `∫_{(0, t]} · dA`.
* **Definition.** The product integral `φ(A) = prodInt A` of `A` of bounded variation is the
  unique bounded regulated solution `Y` of the Volterra equation
  `Y(t) = 1 + ∫_{(−∞, t]} Y(s−) dA(s)` (Problem 3.10.5: `prodInt_apply`, `eq_prodInt`). More
  generally `volterraSol A R` solves `Y(t) = R(t) + ∫_{(−∞, t]} Y(s−) dA(s)` for a bounded
  regulated forcing term `R`. "Regulated" is the library's `regLInf` (one-sided limits
  everywhere and limits at `±∞`), which contains the cadlag functions with limits at `±∞`; it
  makes `s ↦ Y(s−)` Borel measurable and bounded.
* **Existence and uniqueness** (`exists_volterraStep_eq`, `volterraStep_unique`): the Picard map
  `Y ↦ R + ∫_{(−∞, ·]} Y(s−) dA(s)` maps `regLInf` (complete) into itself, and its `k`-th
  iterate is Lipschitz with constant `V^k / k!`, `V = ∫ |dA|` (`norm_iterate_volterraStep_sub_le`),
  so some iterate is a contraction. The factorial comes from the simplex bound
  `(k + 1) ∫_S ν((−∞, s))^k dν(s) ≤ ν(S)^{k+1}` for a finite measure `ν` and a lower set `S`
  (`lintegral_measure_Iio_pow_le`, through the symmetry of the product measure `ν^{k+1}`), which
  is valid with atoms because of the strict inequality `(−∞, s)`, matching the left limits
  `Y(s−)` in the equation.

## Main declarations

* `volterraInt`, `volterraStep`, `volterraSol` (the Volterra integral, the Picard map, the
  solution operator) with `volterraSol_apply`, `eq_volterraSol`, linearity
  (`volterraSol_add`, `volterraSol_smul`, `volterraSol_sub`) and boundedness
  (`exists_norm_volterraSol_le`).
* **The resolvent bound** `exists_norm_le_of_volterraStep_eq`: a Gronwall inequality uniform over
  integrators with `∫ |dA| ≤ M`: bounded regulated solutions satisfy `‖Y‖ ≤ C(M) ‖R‖`. This is
  the estimate that replaces the Duhamel equation in the proof of Lemma 3.10.32.
* **The product integral** `prodInt` (§3.10.5.5, p. 538) and **Problem 3.10.5** (existence and
  uniqueness for the Volterra equation): `prodInt_apply`, `eq_prodInt`; `prodInt_mem_regLInf`,
  `boundedVariationOn_prodInt`, `leftLim_leftLim_prodInt`, `exists_norm_prodInt_le` (bounded
  uniformly on `BV_M`), `prodInt_zero`.
* Tools: `lintegral_measure_Iio_pow_le`, `integral_measureReal_Iio_pow_le` (simplex bound),
  `abs_volterraInt_le_pow` (one Picard step of the Peano-series bound),
  `boundedVariationOn_stieltjesInt_Iic` (`t ↦ ∫_{(−∞, t]} f dD` is of bounded variation),
  `abs_stieltjesInt_le_setIntegral`, `abs_stieltjesInt_le_measureReal`, `stieltjesInt_union`,
  `isRegulated_leftLim` (left-limit functions of regulated functions are regulated),
  `eVariationOn_add_le`, `eVariationOn_neg`, `boundedVariationOn_add`, `boundedVariationOn_sub`,
  `eVariationOn_stieltjesInt_Iic_le`, `eVariationOn_prodInt_le` (the variation of `φ(A)` is at
  most `4 ‖φ(A)‖ ∫ |dA|`).

## Deviations and generality

* The product integral is defined through the Volterra equation (one of the book's alternative
  definitions, p. 538) for every `A` of bounded variation on `ℝ`, not through the book's formula
  `∏_{0<s≤t} (1 + ΔA(s)) exp(A^c(t))`; the equality with that formula for every `A` of bounded
  variation (countably many jumps) is `prodInt_eq_exp_mul_tprod` in
  `Statistics/ProductIntegralJumps.lean` (finitely many jumps:
  `Statistics/ProductIntegralFormula.lean`). Since
  the Stieltjes measure of `A` is that of its right-continuous version, `φ(A)` depends only on
  `A(·+)`; no cadlag assumption on `A` is made. The book's formula with
  `A^c(t) = A(t) − Σ_{0<s≤t} ΔA(s)` presumes `A(0) = 0`; the Volterra solution is invariant
  under adding a constant to `A` (only the Stieltjes measure of `A` enters), so no normalization
  is needed here.
* Solutions are sought among bounded regulated functions (the book: cadlag functions), so the
  uniqueness statement covers a larger class.
* `A` is real-valued, as in the book; matrix-valued product integrals are not covered.
* The two-parameter product integral `φ(A)(s, t]` is not defined as the quotient
  `φ(A)(t)/φ(A)(s)` of p. 538 (it needs `φ(A)(s) ≠ 0`, which fails when `A` has a jump of size
  `−1`); it is `prodIntFrom` in `Statistics/ProductIntegralTwoParam.lean`, which agrees with the
  quotient when `φ(A)(s) ≠ 0` (`prodIntFrom_eq_div`).

## Not formalized

* The Peano series of Problem 3.10.5 as integrals over simplices against product measures.
  (Formalized elsewhere: the Peano series with the iterated integrals written recursively,
  `hasSum_peanoTerm`, the forward and backward equations (Problem 3.10.6), the two-parameter
  Duhamel equation (Problem 3.10.7) and its integration-by-parts form (Problem 3.10.8), all in
  `Statistics/ProductIntegralTwoParam.lean`. The one-parameter (Volterra) form of the Duhamel
  equation is `prodInt_sub_eq_volterraSol` in `Statistics/ProductIntegralMap.lean`.)

## See also

* The product-limit representation `lim ∏ (1 + A(tᵢ) − A(tᵢ₋₁))` over partitions (p. 538):
  `exists_abs_prodInt_sub_partitionProd_le` and its variants in
  `Statistics/DeltaMethodAnalytic.lean`.
* The jump/continuous-part formula of p. 538: finitely many pure jumps in
  `Statistics/ProductLimit.lean` (`prodInt_eq_prod_of_pureJump`), the continuous case and a
  continuous part plus finitely many jumps in `Statistics/ProductIntegralFormula.lean`, and every
  `A` of bounded variation (countably many jumps) in `Statistics/ProductIntegralJumps.lean`
  (`prodInt_eq_exp_mul_tprod`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal Nat

section Variation

/-- The total variation is subadditive. -/
theorem eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p => ?_
  calc ∑ i ∈ Finset.range p.1, edist ((f + g) (p.2.1 (i + 1))) ((f + g) (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1, (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
          edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2)
        (eVariationOn.sum_le p.2.2.1 p.2.2.2)

theorem boundedVariationOn_add {f g : ℝ → ℝ} {s : Set ℝ} (hf : BoundedVariationOn f s)
    (hg : BoundedVariationOn g s) : BoundedVariationOn (f + g) s :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (eVariationOn_add_le f g s)

theorem boundedVariationOn_const_mul {f : ℝ → ℝ} {s : Set ℝ} (c : ℝ)
    (hf : BoundedVariationOn f s) : BoundedVariationOn (fun x => c * f x) s := by
  have h : BoundedVariationOn (fun _ : ℝ => c) s :=
    ne_top_of_le_ne_top (boundedVariationOn_const c)
      (eVariationOn.mono _ (subset_univ s))
  exact h.mul hf

theorem boundedVariationOn_sub {f g : ℝ → ℝ} {s : Set ℝ} (hf : BoundedVariationOn f s)
    (hg : BoundedVariationOn g s) : BoundedVariationOn (f - g) s := by
  have := boundedVariationOn_add hf (boundedVariationOn_const_mul (-1) hg)
  convert this using 1
  funext x
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem eVariationOn_neg (f : ℝ → ℝ) (s : Set ℝ) : eVariationOn (-f) s = eVariationOn f s := by
  simp only [eVariationOn, Pi.neg_apply, edist_neg_neg]

end Variation

section SimplexBound

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- **The simplex bound** behind the Peano-series estimates: for a finite measure `ν` on `ℝ` and a
measurable lower set `S`, `(k + 1) ∫_S ν((−∞, s))^k dν(s) ≤ ν(S)^{k+1}`. The `k + 1` sets of
points of `S^{k+1}` with a strictly largest coordinate in a given position are disjoint, and each
has `ν^{k+1}`-mass `∫_S ν((−∞, s))^k dν(s)` (Fubini). The strict inequality `(−∞, s)` makes the
bound valid for measures with atoms. -/
theorem lintegral_measure_Iio_pow_le {S : Set ℝ} (hS : MeasurableSet S) (hSl : IsLowerSet S)
    (k : ℕ) : ((k : ℝ≥0∞) + 1) * ∫⁻ s in S, ν (Iio s) ^ k ∂ν ≤ ν S ^ (k + 1) := by
  classical
  set μ := Measure.pi fun _ : Fin (k + 1) => ν with hμ
  set E : Fin (k + 1) → Set (Fin (k + 1) → ℝ) :=
    fun j => {x | x j ∈ S ∧ ∀ i, i ≠ j → x i < x j} with hE
  have hEm : ∀ j, MeasurableSet (E j) := by
    intro j
    have hEe : E j = (fun x => x j) ⁻¹' S ∩ ⋂ i, {x | i ≠ j → x i < x j} := by
      ext x; simp [hE]
    rw [hEe]
    refine MeasurableSet.inter (measurable_pi_apply j hS) ?_
    refine MeasurableSet.iInter fun i => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hEj : ∀ j, μ (E j) = ∫⁻ s in S, ν (Iio s) ^ k ∂ν := by
    intro j
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) j
    set T : Set (ℝ × (Fin k → ℝ)) := {p | p.1 ∈ S ∧ ∀ i, p.2 i < p.1} with hT
    have hTm : MeasurableSet T := by
      have hTe : T = Prod.fst ⁻¹' S ∩ ⋂ i, {p : ℝ × (Fin k → ℝ) | p.2 i < p.1} := by
        ext p; simp [hT]
      rw [hTe]
      refine MeasurableSet.inter (measurable_fst hS) ?_
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    have hpre : E j = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j ⁻¹' T := by
      ext x
      simp only [hE, hT, mem_ofPred_eq, mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i => h2 _ (Fin.succAbove_ne j i)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun i hi => ?_⟩
        obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hi
        exact h2 z
    rw [hpre, hmp.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply hTm,
      ← lintegral_indicator hS]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ S
    · have : Prod.mk a ⁻¹' T = univ.pi fun _ => Iio a := by
        ext y; simp [hT, ha]
      rw [this, Measure.pi_pi, indicator_of_mem ha]
      simp [Finset.prod_const]
    · have : Prod.mk a ⁻¹' T = ∅ := by
        ext y; simp [hT, ha]
      rw [this, measure_empty, indicator_of_notMem ha]
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    exact lt_asymm (hxi.2 j (Ne.symm hij)) (hxj.2 i hij)
  have hsub : (⋃ j, E j) ⊆ univ.pi fun _ => S := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    refine fun i _ => ?_
    by_cases hij : i = j
    · subst hij; exact hj.1
    · exact hSl (hj.2 i hij).le hj.1
  calc ((k : ℝ≥0∞) + 1) * ∫⁻ s in S, ν (Iio s) ^ k ∂ν = ∑ j, μ (E j) := by
        rw [Finset.sum_congr rfl fun j _ => hEj j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ = μ (⋃ j, E j) := by rw [measure_iUnion hdisj hEm, tsum_fintype]
    _ ≤ μ (univ.pi fun _ => S) := measure_mono hsub
    _ = ν S ^ (k + 1) := by rw [Measure.pi_pi]; simp [Finset.prod_const]

/-- **The simplex bound**, real form: `∫_S ν((−∞, s))^k dν(s) ≤ ν(S)^{k+1}/(k + 1)` for a
measurable lower set `S`. -/
theorem integral_measureReal_Iio_pow_le {S : Set ℝ} (hS : MeasurableSet S) (hSl : IsLowerSet S)
    (k : ℕ) : ∫ s in S, ν.real (Iio s) ^ k ∂ν ≤ ν.real S ^ (k + 1) / (k + 1) := by
  have hmono : Monotone fun s : ℝ => ν.real (Iio s) := fun a b hab =>
    measureReal_mono (Iio_subset_Iio hab)
  have hm : Measurable fun s => ν.real (Iio s) ^ k := hmono.measurable.pow_const k
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => by positivity)
    hm.aestronglyMeasurable]
  have hofr : ∀ s, ENNReal.ofReal (ν.real (Iio s) ^ k) = ν (Iio s) ^ k := fun s => by
    rw [ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]
  simp_rw [hofr]
  have key := lintegral_measure_Iio_pow_le (ν := ν) hS hSl k
  have hfin : ν S ^ (k + 1) ≠ ⊤ := ENNReal.pow_ne_top (measure_ne_top ν S)
  have h2 := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h2
  have h3 : ((k : ℝ≥0∞) + 1).toReal = (k : ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]; simp
  rw [h3] at h2
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h2

end SimplexBound

section StieltjesBounds

/-- The variation measure `|dD|` of a function of bounded variation is finite. -/
theorem isFiniteMeasure_variation {D : ℝ → ℝ} (hD : BoundedVariationOn D univ) :
    IsFiniteMeasure hD.vectorMeasure.variation :=
  ⟨hD.variation_vectorMeasure_univ_le.trans_lt (lt_top_iff_ne_top.2 hD)⟩

theorem measureReal_variation_le {D : ℝ → ℝ} (hD : BoundedVariationOn D univ) (s : Set ℝ) :
    hD.vectorMeasure.variation.real s ≤ (eVariationOn D univ).toReal := by
  have := isFiniteMeasure_variation hD
  refine (measureReal_mono (subset_univ s)).trans ?_
  rw [measureReal_def]
  exact ENNReal.toReal_mono hD hD.variation_vectorMeasure_univ_le

/-- `|∫_s f dD| ≤ ∫_s |f| d|D|`. -/
theorem abs_stieltjesInt_le_setIntegral {s : Set ℝ} (hs : MeasurableSet s) {f D : ℝ → ℝ}
    (hD : BoundedVariationOn D univ) :
    |stieltjesInt s f D| ≤ ∫ x in s, |f x| ∂hD.vectorMeasure.variation := by
  rw [stieltjesInt_of_bv hD, ← Real.norm_eq_abs]
  refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
  rw [VectorMeasure.variation_restrict hs]
  have h1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  simp only [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ => abs_nonneg _)).trans
    (one_mul _).le

/-- `|∫_s f dD| ≤ sup |f| · |dD|(s)`. -/
theorem abs_stieltjesInt_le_measureReal (s : Set ℝ) {f D : ℝ → ℝ}
    (hD : BoundedVariationOn D univ) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    |stieltjesInt s f D| ≤ c * hD.vectorMeasure.variation.real s := by
  have := isFiniteMeasure_variation hD
  rw [stieltjesInt_of_bv hD, ← Real.norm_eq_abs]
  refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const (C := c)
    fun x _ => by rw [Real.norm_eq_abs]; exact hc x).trans ?_
  have h1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  calc c * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        hD.vectorMeasure.variation.real s
      ≤ c * 1 * hD.vectorMeasure.variation.real s := by gcongr
    _ = _ := by ring

/-- Additivity of the Stieltjes integral over disjoint ranges. -/
theorem stieltjesInt_union {s t : Set ℝ} (hst : Disjoint s t) (hs : MeasurableSet s)
    (ht : MeasurableSet t) {f D : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    stieltjesInt (s ∪ t) f D = stieltjesInt s f D + stieltjesInt t f D := by
  by_cases hD : BoundedVariationOn D univ
  · simp only [stieltjesInt_of_bv hD]
    exact VectorMeasure.setIntegral_union hst hs ht
      (integrable_restrict_vectorMeasure hs hD hf hc)
      (integrable_restrict_vectorMeasure ht hD hf hc)
  · simp [stieltjesInt, hD]

/-- Increments of `t ↦ ∫_{(−∞, t]} f dD` are controlled by the variation measure:
`|∫_{(−∞, b]} f dD − ∫_{(−∞, a]} f dD| ≤ c (|dD|(−∞, b] − |dD|(−∞, a])`. -/
theorem abs_stieltjesInt_Iic_sub_le {f D : ℝ → ℝ} (hD : BoundedVariationOn D univ)
    (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) {a b : ℝ} (hab : a ≤ b) :
    |stieltjesInt (Iic b) f D - stieltjesInt (Iic a) f D| ≤
      c * (hD.vectorMeasure.variation.real (Iic b) -
        hD.vectorMeasure.variation.real (Iic a)) := by
  have := isFiniteMeasure_variation hD
  have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
  rw [← Iic_union_Ioc_eq_Iic hab, stieltjesInt_union hdisj measurableSet_Iic measurableSet_Ioc
    hf hc, measureReal_union hdisj measurableSet_Ioc, add_sub_cancel_left, add_sub_cancel_left]
  exact abs_stieltjesInt_le_measureReal _ hD hc

/-- **The variation of `t ↦ ∫_{(−∞, t]} f dD`** is at most `4 c ∫ |dD|` for `D` of bounded
variation and `|f| ≤ c` measurable: it is the difference of the nondecreasing functions
`t ↦ ∫_{(−∞, t]} f dD + c |dD|(−∞, t]` and `t ↦ c |dD|(−∞, t]`. -/
theorem eVariationOn_stieltjesInt_Iic_le {f D : ℝ → ℝ} (hD : BoundedVariationOn D univ)
    (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    eVariationOn (fun t => stieltjesInt (Iic t) f D) univ ≤
      ENNReal.ofReal (4 * (c * (eVariationOn D univ).toReal)) := by
  have := isFiniteMeasure_variation hD
  set ν := hD.vectorMeasure.variation
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  set V := ν.real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hVD : V ≤ (eVariationOn D univ).toReal := measureReal_variation_le hD univ
  set H : ℝ → ℝ := fun t => c * ν.real (Iic t) with hH
  set F : ℝ → ℝ := fun t => stieltjesInt (Iic t) f D with hF
  have hHm : Monotone H := fun a b hab =>
    mul_le_mul_of_nonneg_left (measureReal_mono (Iic_subset_Iic.2 hab)) hc0
  have hFHm : Monotone (F + H) := fun a b hab => by
    have := (abs_le.1 (abs_stieltjesInt_Iic_sub_le hD hf hc hab)).1
    simp only [Pi.add_apply, hF, hH]
    nlinarith
  have hH0 : ∀ t, 0 ≤ H t := fun t => by positivity
  have hHb : ∀ t, H t ≤ c * V := fun t =>
    mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hc0
  have hFb : ∀ t, |F t| ≤ c * V := fun t =>
    (abs_stieltjesInt_le_measureReal _ hD hc).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hc0)
  have h1 : eVariationOn (F + H) univ ≤ ENNReal.ofReal (2 * (c * V) - -(c * V)) :=
    eVariationOn_univ_le_of_monotone hFHm (fun t => by
      simp only [Pi.add_apply]; linarith [(abs_le.1 (hFb t)).1, hH0 t])
      (fun t => by simp only [Pi.add_apply]; linarith [(abs_le.1 (hFb t)).2, hHb t])
  have h2 : eVariationOn H univ ≤ ENNReal.ofReal (c * V - 0) :=
    eVariationOn_univ_le_of_monotone hHm hH0 hHb
  have e : F = (F + H) + -H := by funext t; simp
  change eVariationOn F univ ≤ _
  calc eVariationOn F univ ≤ eVariationOn (F + H) univ + eVariationOn (-H) univ := by
        conv_lhs => rw [e]
        exact eVariationOn_add_le _ _ _
    _ ≤ ENNReal.ofReal (2 * (c * V) - -(c * V)) + ENNReal.ofReal (c * V - 0) := by
        rw [eVariationOn_neg]; exact add_le_add h1 h2
    _ = ENNReal.ofReal (4 * (c * V)) := by
        rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]; ring_nf
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **`t ↦ ∫_{(−∞, t]} f dD` is of bounded variation** for `D` of bounded variation and `f`
bounded measurable. -/
theorem boundedVariationOn_stieltjesInt_Iic {f D : ℝ → ℝ} (hD : BoundedVariationOn D univ)
    (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    BoundedVariationOn (fun t => stieltjesInt (Iic t) f D) univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_stieltjesInt_Iic_le hD hf hc)

end StieltjesBounds

section LeftLimits

/-- A bound passes to left limits. -/
theorem abs_leftLim_le {f : ℝ → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c) (x : ℝ) :
    |leftLim f x| ≤ c := by
  by_cases h : ∃ y, Tendsto f (𝓝[<] x) (𝓝 y)
  · exact le_of_tendsto (tendsto_leftLim_of_tendsto h).abs (Eventually.of_forall hc)
  · rw [leftLim_eq_of_not_tendsto f h]; exact hc x

/-- **The left-limit function of a regulated function is regulated** (with the same one-sided
limits and limits at `±∞`). -/
theorem isRegulated_leftLim {f : ℝ → ℝ} (hf : IsRegulated f) : IsRegulated (leftLim f) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · exact ⟨_, (continuousWithinAt_leftLim_Iic
      (tendsto_leftLim_of_tendsto (hf.left x))).tendsto.mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)⟩
  · obtain ⟨b, hb⟩ := hf.right x
    refine ⟨b, (closed_nhds_basis b).tendsto_right_iff.2 fun s ⟨s_mem, s_closed⟩ => ?_⟩
    obtain ⟨u, xu, hu⟩ : ∃ u, x < u ∧ Ioo x u ⊆ {y | f y ∈ s} :=
      (mem_nhdsGT_iff_exists_Ioo_subset).1 (hb s_mem)
    filter_upwards [Ioo_mem_nhdsGT xu] with c hc
    by_cases h : ∃ y, Tendsto f (𝓝[<] c) (𝓝 y)
    · refine s_closed.mem_of_tendsto (tendsto_leftLim_of_tendsto h) ?_
      filter_upwards [Ioo_mem_nhdsLT hc.1] with d hd using hu ⟨hd.1, hd.2.trans hc.2⟩
    · rw [leftLim_eq_of_not_tendsto f h]; exact hu hc
  · obtain ⟨a, ha⟩ := hf.atBot
    exact ⟨a, tendsto_leftLim_atBot_of_tendsto ha⟩
  · obtain ⟨a, ha⟩ := hf.atTop
    exact ⟨a, tendsto_leftLim_atTop_of_tendsto ha⟩

end LeftLimits

section Volterra

/-- **The Volterra integral** `t ↦ ∫_{(−∞, t]} Y(s−) dD(s)` (Problem 3.10.5). -/
noncomputable def volterraInt (D Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  stieltjesInt (Iic t) (leftLim Y) D

/-- The Volterra integral as an element of `ℓ^∞(ℝ)`. -/
noncomputable def volterraLInf (D : ℝ → ℝ) (Y : LInf ℝ) : LInf ℝ :=
  linfOfFun (volterraInt D Y)

/-- The **Picard map** of the Volterra equation with forcing term `R`:
`Y ↦ R + ∫_{(−∞, ·]} Y(s−) dD(s)`. -/
noncomputable def volterraStep (D : ℝ → ℝ) (R Y : LInf ℝ) : LInf ℝ :=
  R + volterraLInf D Y

variable {D : ℝ → ℝ}

theorem measurable_leftLim_of_mem_regLInf {Y : LInf ℝ} (hY : Y ∈ regLInf) :
    Measurable (leftLim (⇑Y : ℝ → ℝ)) :=
  measurable_sideLim_of_mem_regLInf hY false

theorem abs_volterraInt_le (Y : LInf ℝ) (t : ℝ) :
    |volterraInt D Y t| ≤ ‖Y‖ * (eVariationOn D univ).toReal :=
  abs_stieltjesInt_le _ (abs_leftLim_le (abs_apply_le_norm Y))

theorem coe_volterraLInf (Y : LInf ℝ) : ⇑(volterraLInf D Y) = volterraInt D Y :=
  funext (linfOfFun_apply (abs_volterraInt_le Y))

theorem norm_volterraLInf_le (Y : LInf ℝ) :
    ‖volterraLInf D Y‖ ≤ ‖Y‖ * (eVariationOn D univ).toReal :=
  lp.norm_le_of_forall_le (by positivity) fun t => by
    rw [coe_volterraLInf, Real.norm_eq_abs]; exact abs_volterraInt_le Y t

theorem volterraStep_apply (R Y : LInf ℝ) (t : ℝ) :
    volterraStep D R Y t = R t + volterraInt D Y t := by
  simp only [volterraStep, FunLike.coe_add, Pi.add_apply, coe_volterraLInf]

/-- The Volterra integral of a bounded regulated function is of bounded variation. -/
theorem boundedVariationOn_volterraInt (hD : BoundedVariationOn D univ) {Y : LInf ℝ}
    (hY : Y ∈ regLInf) : BoundedVariationOn (volterraInt D Y) univ :=
  boundedVariationOn_stieltjesInt_Iic hD (measurable_leftLim_of_mem_regLInf hY)
    (abs_leftLim_le (abs_apply_le_norm Y))

theorem volterraLInf_mem_regLInf (hD : BoundedVariationOn D univ) {Y : LInf ℝ}
    (hY : Y ∈ regLInf) : volterraLInf D Y ∈ regLInf := by
  change IsRegulated _
  rw [coe_volterraLInf]
  exact BoundedVariationOn.isRegulated (boundedVariationOn_volterraInt hD hY)

theorem volterraStep_mem_regLInf (hD : BoundedVariationOn D univ) {R Y : LInf ℝ}
    (hR : R ∈ regLInf) (hY : Y ∈ regLInf) : volterraStep D R Y ∈ regLInf :=
  regLInf.add_mem hR (volterraLInf_mem_regLInf hD hY)

theorem iterate_volterraStep_mem_regLInf (hD : BoundedVariationOn D univ) {R Y : LInf ℝ}
    (hR : R ∈ regLInf) (hY : Y ∈ regLInf) (k : ℕ) : (volterraStep D R)^[k] Y ∈ regLInf := by
  induction k with
  | zero => exact hY
  | succ k ih => rw [iterate_succ_apply']; exact volterraStep_mem_regLInf hD hR ih

theorem volterraInt_add {Y Y' : LInf ℝ} (hY : Y ∈ regLInf) (hY' : Y' ∈ regLInf) (t : ℝ) :
    volterraInt D ⇑(Y + Y') t = volterraInt D Y t + volterraInt D Y' t := by
  have hr : IsRegulated (⇑Y : ℝ → ℝ) := hY
  have hr' : IsRegulated (⇑Y' : ℝ → ℝ) := hY'
  have e : leftLim ⇑(Y + Y') = leftLim ⇑Y + leftLim ⇑Y' := by
    funext x; rw [FunLike.coe_add, Pi.add_apply, leftLim_add_of_exists (hr.left x) (hr'.left x)]
  simp only [volterraInt]
  rw [e, stieltjesInt_add measurableSet_Iic (measurable_leftLim_of_mem_regLInf hY)
    (measurable_leftLim_of_mem_regLInf hY') (abs_leftLim_le (abs_apply_le_norm Y))
    (abs_leftLim_le (abs_apply_le_norm Y'))]

theorem volterraInt_smul {Y : LInf ℝ} (hY : Y ∈ regLInf) (c : ℝ) (t : ℝ) :
    volterraInt D ⇑(c • Y) t = c * volterraInt D Y t := by
  have hr : IsRegulated (⇑Y : ℝ → ℝ) := hY
  have e : leftLim ⇑(c • Y) = c • leftLim ⇑Y := by
    funext x; rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      leftLim_smul_of_exists c (hr.left x)]
  simp only [volterraInt]
  rw [e, stieltjesInt_smul]

theorem volterraInt_sub {Y Y' : LInf ℝ} (hY : Y ∈ regLInf) (hY' : Y' ∈ regLInf) (t : ℝ) :
    volterraInt D ⇑(Y - Y') t = volterraInt D Y t - volterraInt D Y' t := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Y', volterraInt_add hY (regLInf.smul_mem _ hY'),
    volterraInt_smul hY']
  ring

/-- **One Picard step of the Peano-series bound**: if `|f(s)| ≤ c |dD|(−∞, s]^k / k!`, then
`|∫_{(−∞, t]} f(s−) dD(s)| ≤ c |dD|(−∞, t]^{k+1} / (k + 1)!` (through the simplex bound). -/
theorem abs_volterraInt_le_pow (hD : BoundedVariationOn D univ) {f : ℝ → ℝ}
    (hf : IsRegulated f) {c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    (hb : ∀ s, |f s| ≤ c * hD.vectorMeasure.variation.real (Iic s) ^ k / k !) (t : ℝ) :
    |volterraInt D f t| ≤ c * hD.vectorMeasure.variation.real (Iic t) ^ (k + 1) / (k + 1)! := by
  have := isFiniteMeasure_variation hD
  set ν := hD.vectorMeasure.variation with hν
  have hl : ∀ s, |leftLim f s| ≤ c * ν.real (Iio s) ^ k / k ! := fun s => by
    refine le_of_tendsto (tendsto_leftLim_of_tendsto (hf.left s)).abs ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < s)
    have hle : ν.real (Iic y) ≤ ν.real (Iio s) := measureReal_mono (Iic_subset_Iio.2 hy)
    refine (hb y).trans ?_
    gcongr
  have hGm : Measurable fun s => ν.real (Iio s) ^ k :=
    (Monotone.measurable fun a b hab => measureReal_mono (Iio_subset_Iio hab)).pow_const k
  have hint : Integrable (fun s => c * ν.real (Iio s) ^ k / k !) (ν.restrict (Iic t)) := by
    refine Integrable.of_bound ((hGm.const_mul c).div_const _).aestronglyMeasurable
      (c * ν.real univ ^ k / k !) (Eventually.of_forall fun s => ?_)
    have hle : ν.real (Iio s) ≤ ν.real univ := measureReal_mono (subset_univ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
  calc |volterraInt D f t| ≤ ∫ x in Iic t, |leftLim f x| ∂ν :=
        abs_stieltjesInt_le_setIntegral measurableSet_Iic hD
    _ ≤ ∫ x in Iic t, c * ν.real (Iio x) ^ k / k ! ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint
          (Eventually.of_forall hl)
    _ = c / k ! * ∫ x in Iic t, ν.real (Iio x) ^ k ∂ν := by
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ ≤ c / k ! * (ν.real (Iic t) ^ (k + 1) / (k + 1)) := by
        gcongr
        exact integral_measureReal_Iio_pow_le measurableSet_Iic (IsLowerSet.Iic t) k
    _ = c * ν.real (Iic t) ^ (k + 1) / (k + 1)! := by
        rw [Nat.factorial_succ]; push_cast; field_simp

/-- **The Peano-series bound for the Picard iterates**: the `k`-th iterates of the Picard map
from two bounded regulated starting points differ at `t` by at most
`‖Y − Y'‖ |dD|(−∞, t]^k / k!`. -/
theorem abs_iterate_volterraStep_sub_le (hD : BoundedVariationOn D univ) {R Y Y' : LInf ℝ}
    (hR : R ∈ regLInf) (hY : Y ∈ regLInf) (hY' : Y' ∈ regLInf) (k : ℕ) (t : ℝ) :
    |((volterraStep D R)^[k] Y - (volterraStep D R)^[k] Y') t| ≤
      ‖Y - Y'‖ * hD.vectorMeasure.variation.real (Iic t) ^ k / k ! := by
  induction k generalizing t with
  | zero => simpa using abs_apply_le_norm (Y - Y') t
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have hU := iterate_volterraStep_mem_regLInf hD hR hY k
    have hU' := iterate_volterraStep_mem_regLInf hD hR hY' k
    have e : (volterraStep D R ((volterraStep D R)^[k] Y) -
        volterraStep D R ((volterraStep D R)^[k] Y')) t =
        volterraInt D ⇑((volterraStep D R)^[k] Y - (volterraStep D R)^[k] Y') t := by
      rw [FunLike.coe_sub, Pi.sub_apply, volterraStep_apply, volterraStep_apply,
        volterraInt_sub hU hU']
      ring
    rw [e]
    exact abs_volterraInt_le_pow hD (regLInf.sub_mem hU hU') (norm_nonneg _) ih t

/-- The norm form of `abs_iterate_volterraStep_sub_le`, with `V = ∫ |dD|`:
`‖Yₖ − Y'ₖ‖ ≤ ‖Y − Y'‖ V^k / k!`. -/
theorem norm_iterate_volterraStep_sub_le (hD : BoundedVariationOn D univ) {R Y Y' : LInf ℝ}
    (hR : R ∈ regLInf) (hY : Y ∈ regLInf) (hY' : Y' ∈ regLInf) (k : ℕ) :
    ‖(volterraStep D R)^[k] Y - (volterraStep D R)^[k] Y'‖ ≤
      ‖Y - Y'‖ * (eVariationOn D univ).toReal ^ k / k ! := by
  refine lp.norm_le_of_forall_le (by positivity) fun t => ?_
  rw [Real.norm_eq_abs]
  refine (abs_iterate_volterraStep_sub_le hD hR hY hY' k t).trans ?_
  have := isFiniteMeasure_variation hD
  gcongr
  exact measureReal_variation_le hD _

theorem exists_pow_div_factorial_le (V : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ k : ℕ, V ^ k / k ! ≤ q := by
  obtain ⟨k, hk⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop V).eventually
    (ge_mem_nhds hq)).exists
  exact ⟨k, hk⟩

theorem volterraStep_eq_iff {R Y : LInf ℝ} :
    volterraStep D R Y = Y ↔ ∀ t, Y t = R t + volterraInt D Y t := by
  constructor
  · intro h t
    rw [← volterraStep_apply, h]
  · intro h
    exact lp.ext (funext fun t => by rw [volterraStep_apply]; exact (h t).symm)

/-- **Existence of a solution of the Volterra equation** (Problem 3.10.5): for `D` of bounded
variation and a bounded regulated forcing term `R` there is a bounded regulated `Y` with
`Y(t) = R(t) + ∫_{(−∞, t]} Y(s−) dD(s)` for all `t`. Some iterate of the Picard map is a
contraction (`norm_iterate_volterraStep_sub_le`); its fixed point is a fixed point of the map. -/
theorem exists_volterraStep_eq (hD : BoundedVariationOn D univ) {R : LInf ℝ}
    (hR : R ∈ regLInf) : ∃ Y ∈ regLInf, volterraStep D R Y = Y := by
  have : CompleteSpace regLInf := isClosed_regLInf.completeSpace_coe
  set V := (eVariationOn D univ).toReal
  obtain ⟨k, hk⟩ := exists_pow_div_factorial_le V (by norm_num : (0 : ℝ) < 1 / 2)
  let g : regLInf → regLInf := fun Y => ⟨volterraStep D R Y, volterraStep_mem_regLInf hD hR Y.2⟩
  have hg : ∀ (n : ℕ) (Y : regLInf), ((g^[n] Y : regLInf) : LInf ℝ) = (volterraStep D R)^[n] Y := by
    intro n
    induction n with
    | zero => intro Y; rfl
    | succ n ih => intro Y; rw [iterate_succ_apply', iterate_succ_apply', ← ih]
  set K : ℝ≥0 := ⟨V ^ k / k !, by positivity⟩
  have hK : K < 1 := by
    change V ^ k / k ! < 1
    linarith
  have hc : ContractingWith K (g^[k]) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, hg, hg, dist_eq_norm, dist_eq_norm]
    have := norm_iterate_volterraStep_sub_le hD hR x.2 y.2 k
    change _ ≤ V ^ k / k ! * _
    linarith [mul_div_assoc' ‖(x : LInf ℝ) - y‖ (V ^ k) (k ! : ℝ),
      mul_comm (V ^ k / k !) ‖(x : LInf ℝ) - y‖]
  set Y := ContractingWith.fixedPoint (g^[k]) hc
  have hY : IsFixedPt (g^[k]) Y := ContractingWith.fixedPoint_isFixedPt hc
  have hgY : IsFixedPt (g^[k]) (g Y) := by
    change g^[k] (g Y) = g Y
    rw [← iterate_succ_apply, iterate_succ_apply', hY.eq]
  have := hc.fixedPoint_unique' hgY hY
  exact ⟨Y, Y.2, congrArg Subtype.val this⟩

/-- **Uniqueness of the solution of the Volterra equation** (Problem 3.10.5) among bounded
regulated functions. -/
theorem volterraStep_unique (hD : BoundedVariationOn D univ) {R Y Y' : LInf ℝ}
    (hR : R ∈ regLInf) (hY : Y ∈ regLInf) (hY' : Y' ∈ regLInf) (h : volterraStep D R Y = Y)
    (h' : volterraStep D R Y' = Y') : Y = Y' := by
  obtain ⟨k, hk⟩ := exists_pow_div_factorial_le (eVariationOn D univ).toReal
    (by norm_num : (0 : ℝ) < 1 / 2)
  have := norm_iterate_volterraStep_sub_le hD hR hY hY' k
  rw [iterate_fixed h, iterate_fixed h'] at this
  have hn : ‖Y - Y'‖ = 0 := by
    have h0 := norm_nonneg (Y - Y')
    have h1 : ‖Y - Y'‖ * (eVariationOn D univ).toReal ^ k / k ! ≤ ‖Y - Y'‖ * (1 / 2) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hk h0
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 hn)

/-- **The resolvent bound**, uniform over integrators of total variation at most `M`: there is
`C` such that every bounded regulated solution of `Y = R + ∫_{(−∞, ·]} Y(s−) dD(s)` with
`∫ |dD| ≤ M` and `R` regulated satisfies `‖Y‖ ≤ C ‖R‖` (a Gronwall inequality). -/
theorem exists_norm_le_of_volterraStep_eq (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ D : ℝ → ℝ, BoundedVariationOn D univ → (eVariationOn D univ).toReal ≤ M →
      ∀ R Y : LInf ℝ, R ∈ regLInf → Y ∈ regLInf → volterraStep D R Y = Y → ‖Y‖ ≤ C * ‖R‖ := by
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  obtain ⟨k, hk⟩ := exists_pow_div_factorial_le M' (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨2 * (1 + M') ^ k, by positivity, fun D hD hVM R Y hR hY hfix => ?_⟩
  set V := (eVariationOn D univ).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVM' : V ≤ M' := hVM.trans (le_max_left _ _)
  have h0 : (0 : LInf ℝ) ∈ regLInf := regLInf.zero_mem
  have h1 : ‖Y - (volterraStep D R)^[k] 0‖ ≤ ‖Y‖ / 2 := by
    have := norm_iterate_volterraStep_sub_le hD hR hY h0 k
    rw [iterate_fixed hfix, sub_zero] at this
    refine this.trans ?_
    have : V ^ k / k ! ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hV0 hVM' k) (by positivity)).trans hk
    rw [mul_div_assoc]
    nlinarith [norm_nonneg Y]
  have h2 : ∀ j : ℕ, ‖(volterraStep D R)^[j] 0‖ ≤ (1 + M') ^ j * ‖R‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply']
      have hp : 1 ≤ (1 + M') ^ j := one_le_pow₀ (by linarith)
      calc ‖volterraStep D R ((volterraStep D R)^[j] 0)‖
          ≤ ‖R‖ + ‖(volterraStep D R)^[j] 0‖ * V := by
            rw [volterraStep]
            exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_volterraLInf_le _))
        _ ≤ ‖R‖ + (1 + M') ^ j * ‖R‖ * M' :=
            add_le_add le_rfl (mul_le_mul ih hVM' hV0 (by positivity))
        _ ≤ (1 + M') ^ (j + 1) * ‖R‖ := by
            rw [pow_succ]
            nlinarith [norm_nonneg R]
  have h3 := norm_sub_norm_le Y ((volterraStep D R)^[k] 0)
  have := h2 k
  linarith

end Volterra

section ProductIntegral

/-- **The solution operator of the Volterra equation**: for `A` of bounded variation and a
bounded regulated forcing term `R`, the unique bounded regulated `Y` with
`Y(t) = R(t) + ∫_{(−∞, t]} Y(s−) dA(s)` for all `t` (`exists_volterraStep_eq`,
`volterraStep_unique`); `0` otherwise. -/
noncomputable def volterraSol (A R : LInf ℝ) : LInf ℝ := by
  classical
  exact if h : BoundedVariationOn (⇑A) univ ∧ R ∈ regLInf then
    (exists_volterraStep_eq h.1 h.2).choose else 0

variable {A R : LInf ℝ}

theorem volterraSol_spec (hA : BoundedVariationOn (⇑A) univ) (hR : R ∈ regLInf) :
    volterraSol A R ∈ regLInf ∧ volterraStep A R (volterraSol A R) = volterraSol A R := by
  have h : BoundedVariationOn (⇑A) univ ∧ R ∈ regLInf := ⟨hA, hR⟩
  simp only [volterraSol, hA, hR, and_self, ↓reduceDIte]
  exact (exists_volterraStep_eq h.1 h.2).choose_spec

theorem volterraSol_mem_regLInf (hA : BoundedVariationOn (⇑A) univ) (hR : R ∈ regLInf) :
    volterraSol A R ∈ regLInf :=
  (volterraSol_spec hA hR).1

/-- The Volterra equation `Y(t) = R(t) + ∫_{(−∞, t]} Y(s−) dA(s)` for `Y = volterraSol A R`. -/
theorem volterraSol_apply (hA : BoundedVariationOn (⇑A) univ) (hR : R ∈ regLInf) (t : ℝ) :
    volterraSol A R t = R t + volterraInt A (volterraSol A R) t :=
  volterraStep_eq_iff.1 (volterraSol_spec hA hR).2 t

/-- **Uniqueness**: every bounded regulated solution of the Volterra equation is
`volterraSol A R`. -/
theorem eq_volterraSol (hA : BoundedVariationOn (⇑A) univ) (hR : R ∈ regLInf) {Y : LInf ℝ}
    (hY : Y ∈ regLInf) (h : ∀ t, Y t = R t + volterraInt A Y t) : Y = volterraSol A R :=
  volterraStep_unique hA hR hY (volterraSol_spec hA hR).1 (volterraStep_eq_iff.2 h)
    (volterraSol_spec hA hR).2

theorem volterraSol_add (hA : BoundedVariationOn (⇑A) univ) {R R' : LInf ℝ} (hR : R ∈ regLInf)
    (hR' : R' ∈ regLInf) : volterraSol A (R + R') = volterraSol A R + volterraSol A R' := by
  have h1 := volterraSol_mem_regLInf hA hR
  have h2 := volterraSol_mem_regLInf hA hR'
  refine (eq_volterraSol hA (regLInf.add_mem hR hR') (regLInf.add_mem h1 h2) fun t => ?_).symm
  rw [volterraInt_add h1 h2]
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [volterraSol_apply hA hR t, volterraSol_apply hA hR' t]
  ring

theorem volterraSol_smul (hA : BoundedVariationOn (⇑A) univ) (hR : R ∈ regLInf) (c : ℝ) :
    volterraSol A (c • R) = c • volterraSol A R := by
  have h1 := volterraSol_mem_regLInf hA hR
  refine (eq_volterraSol hA (regLInf.smul_mem c hR) (regLInf.smul_mem c h1) fun t => ?_).symm
  rw [volterraInt_smul h1]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [volterraSol_apply hA hR t]
  ring

theorem volterraSol_sub (hA : BoundedVariationOn (⇑A) univ) {R R' : LInf ℝ} (hR : R ∈ regLInf)
    (hR' : R' ∈ regLInf) : volterraSol A (R - R') = volterraSol A R - volterraSol A R' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ R', volterraSol_add hA hR (regLInf.smul_mem _ hR'),
    volterraSol_smul hA hR', neg_one_smul, ← sub_eq_add_neg]

/-- The solution operator is bounded: `‖volterraSol A R‖ ≤ C ‖R‖`. -/
theorem exists_norm_volterraSol_le (hA : BoundedVariationOn (⇑A) univ) :
    ∃ C, 0 ≤ C ∧ ∀ R ∈ regLInf, ‖volterraSol A R‖ ≤ C * ‖R‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_volterraStep_eq (eVariationOn (⇑A) univ).toReal
  exact ⟨C, hC0, fun R hR => hC _ hA le_rfl R _ hR (volterraSol_spec hA hR).1
    (volterraSol_spec hA hR).2⟩

/-- The constant function `1` in `ℓ^∞(ℝ)`. -/
noncomputable def oneLInf : LInf ℝ :=
  linfOfFun fun _ => 1

theorem coe_oneLInf : ⇑oneLInf = fun _ : ℝ => (1 : ℝ) :=
  coe_linfOfFun_const 1

theorem oneLInf_mem_regLInf : oneLInf ∈ regLInf := by
  change IsRegulated _
  rw [coe_oneLInf]
  exact BoundedVariationOn.isRegulated (boundedVariationOn_const 1)

/-- **The product integral** `φ(A)(t) = ∏_{(−∞, t]} (1 + dA)` of a function `A` of bounded
variation on `ℝ` (van der Vaart and Wellner (2023), §3.10.5.5, p. 538, through Problem 3.10.5,
p. 545): the unique bounded regulated solution of the Volterra equation
`Y(t) = 1 + ∫_{(−∞, t]} Y(s−) dA(s)` (`prodInt_apply`, `eq_prodInt`); `0` if `A` is not of
bounded variation. -/
noncomputable def prodInt (A : LInf ℝ) : LInf ℝ :=
  volterraSol A oneLInf

theorem prodInt_mem_regLInf (hA : BoundedVariationOn (⇑A) univ) : prodInt A ∈ regLInf :=
  volterraSol_mem_regLInf hA oneLInf_mem_regLInf

/-- **Problem 3.10.5** (p. 545), the Volterra equation: the product integral satisfies
`φ(A)(t) = 1 + ∫_{(−∞, t]} φ(A)(s−) dA(s)`. -/
theorem prodInt_apply (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    prodInt A t = 1 + stieltjesInt (Iic t) (leftLim ⇑(prodInt A)) A := by
  rw [prodInt, volterraSol_apply hA oneLInf_mem_regLInf, coe_oneLInf]
  rfl

/-- **Problem 3.10.5** (p. 545), uniqueness: every bounded regulated solution of the Volterra
equation `Y(t) = 1 + ∫_{(−∞, t]} Y(s−) dA(s)` is the product integral. -/
theorem eq_prodInt (hA : BoundedVariationOn (⇑A) univ) {Y : LInf ℝ} (hY : Y ∈ regLInf)
    (h : ∀ t, Y t = 1 + stieltjesInt (Iic t) (leftLim ⇑Y) A) : Y = prodInt A :=
  eq_volterraSol hA oneLInf_mem_regLInf hY fun t => by rw [coe_oneLInf]; exact h t

/-- The product integral is of bounded variation. -/
theorem boundedVariationOn_prodInt (hA : BoundedVariationOn (⇑A) univ) :
    BoundedVariationOn (⇑(prodInt A)) univ := by
  have e : ⇑(prodInt A) = (fun _ => (1 : ℝ)) + volterraInt A (prodInt A) :=
    funext fun t => by rw [Pi.add_apply, prodInt_apply hA t]; rfl
  rw [e]
  exact boundedVariationOn_add (boundedVariationOn_const 1)
    (boundedVariationOn_volterraInt hA (prodInt_mem_regLInf hA))

/-- **The variation of the product integral**: `∫ |dφ(A)| ≤ 4 ‖φ(A)‖ ∫ |dA|`. -/
theorem eVariationOn_prodInt_le (hA : BoundedVariationOn (⇑A) univ) :
    eVariationOn (⇑(prodInt A)) univ ≤
      ENNReal.ofReal (4 * (‖prodInt A‖ * (eVariationOn (⇑A) univ).toReal)) := by
  have e : ⇑(prodInt A) = (fun _ => (1 : ℝ)) + volterraInt A (prodInt A) :=
    funext fun t => by rw [Pi.add_apply, prodInt_apply hA t]; rfl
  rw [e]
  refine (eVariationOn_add_le _ _ _).trans ?_
  rw [eVariationOn.constant_on (by simp [Set.Subsingleton]), zero_add]
  exact eVariationOn_stieltjesInt_Iic_le hA
    (measurable_leftLim_of_mem_regLInf (prodInt_mem_regLInf hA))
    (abs_leftLim_le (abs_apply_le_norm _))

/-- The left-continuous version `t ↦ φ(A)(t−)` is of bounded variation. -/
theorem boundedVariationOn_leftLim_prodInt (hA : BoundedVariationOn (⇑A) univ) :
    BoundedVariationOn (leftLim ⇑(prodInt A)) univ :=
  (boundedVariationOn_prodInt hA).leftLim

/-- The left-continuous version `t ↦ φ(A)(t−)` is left-continuous. -/
theorem leftLim_leftLim_prodInt (hA : BoundedVariationOn (⇑A) univ) (x : ℝ) :
    leftLim (leftLim ⇑(prodInt A)) x = leftLim ⇑(prodInt A) x :=
  leftLim_leftLim ((boundedVariationOn_prodInt hA).tendsto_leftLim x)

/-- The product integral is bounded uniformly over integrators of total variation at most `M`. -/
theorem exists_norm_prodInt_le (M : ℝ) : ∃ C, 0 ≤ C ∧ ∀ A : LInf ℝ,
    BoundedVariationOn (⇑A) univ → (eVariationOn (⇑A) univ).toReal ≤ M → ‖prodInt A‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_volterraStep_eq M
  refine ⟨C, hC0, fun A hA hAM => ?_⟩
  have h1 : ‖oneLInf‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun t => by
    rw [coe_oneLInf, norm_one]
  have := hC _ hA hAM _ _ oneLInf_mem_regLInf (volterraSol_spec hA oneLInf_mem_regLInf).1
    (volterraSol_spec hA oneLInf_mem_regLInf).2
  exact this.trans (by simpa using mul_le_mul_of_nonneg_left h1 hC0)

theorem stieltjesInt_zero_integrator (s : Set ℝ) (f : ℝ → ℝ) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    stieltjesInt s f (⇑(0 : LInf ℝ)) = 0 := by
  have h0 : eVariationOn (⇑(0 : LInf ℝ) : ℝ → ℝ) univ = 0 := by
    rw [FunLike.coe_zero]
    exact eVariationOn.constant_on (by simp [Set.Subsingleton])
  have := abs_stieltjesInt_le s (D := ⇑(0 : LInf ℝ)) hc
  rw [h0, ENNReal.toReal_zero, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- The product integral of `A = 0` is the constant `1`. -/
theorem prodInt_zero : prodInt 0 = oneLInf := by
  have hA : BoundedVariationOn (⇑(0 : LInf ℝ) : ℝ → ℝ) univ := by
    rw [FunLike.coe_zero]; exact boundedVariationOn_const 0
  refine (eq_prodInt hA oneLInf_mem_regLInf fun t => ?_).symm
  rw [stieltjesInt_zero_integrator _ _ (abs_leftLim_le (abs_apply_le_norm oneLInf)), coe_oneLInf,
    add_zero]

end ProductIntegral

end EmpiricalProcess
