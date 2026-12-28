/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LocalPowerExamples
import EmpiricalProcess.Statistics.IndependenceCriticalValuesGaussian
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeConverse

/-!
# Local power of the tests of independence under contiguous alternatives

van der Vaart and Wellner (2023), Problem 3.11.4 (p. 558) asks to use Theorem 3.11.12 (p. 555)
to investigate the local asymptotic power of the bootstrap and permutation tests of
independence of §3.9 (pp. 513-517). This file does so for the objects of §3.9.

The null hypothesis is `H = P × Q` on `𝒳 × 𝒴`. The alternatives are laws `Hₙ` on `𝒳 × 𝒴`
that are differentiable in quadratic mean at `P × Q` with score `h` (condition (3.11.10),
p. 554). The test statistic is `Kₙ = √n ‖ℍₙ − ℙₙ × ℚₙ‖_{𝓕×𝓖}` (p. 513). The independence process
`ℤₙ = indepProc` is centered at the null law, and for every sample and integrable `f`, `g`,
`ℤₙ(f, g) = √n (ℍₙ(f × g) − ℙₙ f ℚₙ g)` (`indepProc_prod_apply`), so that `‖ℤₙ‖_{𝓕×𝓖} = Kₙ`
is a function of the sample alone; its law under `Hₙⁿ` gives the power.

## Main results

* `weakConv_indepProc_of_differentiableInQuadraticMean`: under `Hₙⁿ`,
  `ℤₙ ⇝ ℤ_{P×Q} + Δ` with the shift `Δ(f, g) = (P × Q)[(f − Pf)(g − Qg) h]`, while under
  `(P × Q)ⁿ`, `ℤₙ ⇝ ℤ_{P×Q}`; the sequences `Hₙⁿ` and `(P × Q)ⁿ` are mutually contiguous.
* `tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean`: if some `f ∈ 𝓕` and
  `g ∈ 𝓖` have positive variance, then for every real `c` the law of `‖ℤ_{P×Q} + Δ‖` has no
  atom at `c`, the local power `Hₙⁿ(Kₙ > c)` converges to `P(‖ℤ_{P×Q} + Δ‖ > c)`, the size
  `(P × Q)ⁿ(Kₙ > c)` converges to `P(‖ℤ_{P×Q}‖ > c)`, and the same limits hold for random
  critical values `Ĉₙ` with `Ĉₙ → c` in `(P × Q)ⁿ`-probability.
* `tendsto_measure_indepBootCritVal_lt_of_differentiableInQuadraticMean`: the local power of
  the bootstrap test of §3.9 (p. 516), which rejects for `Kₙ > ĉₙ` with `ĉₙ` the upper
  `α`-quantile of the conditional law of the bootstrap statistic: it converges to
  `P(‖ℤ_{P×Q} + Δ‖ > c)` with `c` the upper `α`-quantile of the bootstrap limit.
* `tendsto_measure_norm_indepProc_gt_linPath_singleton`: a non-degenerate example with every
  hypothesis discharged and a nonzero shift.
* `tendsto_measure_indepBootCritVal_lt_linPath_singleton`: the same model with a degenerate
  bootstrap part, showing that the hypotheses of the bootstrap theorem can be met.

## Relation to the book

The book writes `Kₙ = ‖ℤₙ + √n(H − P × Q)‖_{𝓕×𝓖}` with `ℤₙ` centered at the true law `H`
(pp. 513-514). Here the true law `Hₙ` changes with `n`, so `ℤₙ` is centered at the null law and
the drift `√n(Hₙ − P × Q)` enters through the limit `Δ`, by Le Cam's third lemma
(Theorem 3.11.12 with the class of centered products). The class hypotheses are those of the
library's form of Theorem 3.9.1 (`weakConv_indepProc`): the class of centered products and the
classes `{f ∘ π₁}` and `{g ∘ π₂}` are `P × Q`-Donsker, with measurable square-integrable
members. The book (Theorem 3.9.1, p. 514) assumes instead that `𝓕 × 𝓖`, `𝓕` and `𝓖` are
`H`-Donsker with `‖P‖_𝓕 < ∞` and `‖Q‖_𝓖 < ∞`.

For the bootstrap test, the bootstrap process `Zb` may be any process indexed by any set `T`
(in particular `Ẑₙ` on `𝓕 × 𝓖`, as in `ae_weakConv_indepBootZ`). The hypotheses are the
conclusion `hZ` of Theorem 3.9.3 (`ae_weakConv_indepBootZ`) with a tight limit `νb` whose
marginals are centered normal, and the requirement that the bootstrap critical value be an almost
everywhere measurable function `C n` of the first `n` observations. The bootstrap limit `νb` is
not identified with the null limit `ℤ_{P×Q}` in the statement. When `T = 𝓕 × 𝓖` and `νb` is the
law of `ℤ_{P×Q}` (Theorem 3.9.3), the limiting size is `α`.

## Not formalized

* The local power of the permutation test (pp. 516-517). For finitely many index pairs the
  permutation critical values converge in `(P × Q)ⁿ`-probability
  (`tendsto_measure_abs_permIndepCritVal_sub_gt` in
  `EmpiricalProcess.Statistics.PermutationIndependenceTest`), which is the hypothesis of the
  critical-value clause of `tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean`;
  the identification of their limit with the upper `α`-quantile of `‖ℤ_{P×Q}‖`, needed for the
  limiting size `α`, is not formalized, nor the case of infinite classes.
* The example of the bootstrap theorem is degenerate in its bootstrap part (`Ẑₙ = 0`). A
  non-degenerate one would need, for one concrete class, the hypotheses of
  `ae_weakConv_indepBootZ` together with the tightness of its limit, and the measurability of
  the bootstrap critical value as a function of the first `n` observations.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section Helpers

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure 𝒳} {Q : Measure 𝒴}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Under `H = P × Q` the centered product `(f − Pf) × (g − Qg)` has mean zero. No integrability
is needed (the Bochner integral of a non-integrable function is `0`). -/
theorem integral_centeredProd_prod (f : 𝒳 → ℝ) (g : 𝒴 → ℝ) :
    ∫ z, centeredProd (P.prod Q) f g z ∂P.prod Q = 0 := by
  have hP : ∫ x, (f x - ∫ w, f w.1 ∂P.prod Q) ∂P = 0 := by
    rw [integral_fst_prod P Q f]
    by_cases hf : Integrable f P
    · rw [integral_sub hf (integrable_const _)]; simp
    · refine integral_undef fun h => hf ?_
      exact (h.add (integrable_const (∫ x, f x ∂P))).congr
        (ae_of_all _ fun x => sub_add_cancel _ _)
  have := integral_prod_mul (μ := P) (ν := Q) (fun x => f x - ∫ w, f w.1 ∂P.prod Q)
    (fun y => g y - ∫ w, g w.2 ∂P.prod Q)
  simp only [centeredProd]
  rw [this, hP, zero_mul]

/-- The centered product of measurable functions is measurable. -/
theorem measurable_centeredProd {H : Measure (𝒳 × 𝒴)} {f : 𝒳 → ℝ} {g : 𝒴 → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (centeredProd H f g) :=
  ((hf.sub_const _).comp measurable_fst).mul ((hg.sub_const _).comp measurable_snd)

/-- The centered product of square-integrable `f` and `g` is square integrable under `P × Q`. -/
theorem memLp_centeredProd_prod {f : 𝒳 → ℝ} {g : 𝒴 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 Q) : MemLp (centeredProd (P.prod Q) f g) 2 (P.prod Q) := by
  have hP : MemLp (fun x => f x - ∫ w, f w.1 ∂P.prod Q) 2 P := hf2.sub (memLp_const _)
  have hQ' : MemLp (fun y => g y - ∫ w, g w.2 ∂P.prod Q) 2 Q := hg2.sub (memLp_const _)
  refine (memLp_two_iff_integrable_sq
    (measurable_centeredProd hf hg).aestronglyMeasurable).2 ?_
  refine (hP.integrable_sq.mul_prod hQ'.integrable_sq).congr (Eventually.of_forall fun z => ?_)
  simp only [centeredProd]
  ring

/-- **The independence process under the null law is the statistic of §3.9** (p. 513): with
`ℤₙ` centered at `H = P × Q`, for every sample `y` and integrable `f`, `g`,
`ℤₙ(f, g) = √n (ℍₙ(f × g) − ℙₙ f ℚₙ g)`, so that `‖ℤₙ‖_{𝓕×𝓖} = Kₙ`. The sample need not come
from `P × Q`. -/
theorem indepProc_prod_apply {𝓕 : Set (𝒳 → ℝ)} {𝓖 : Set (𝒴 → ℝ)}
    (hBC : IsPointwiseCenteredBounded (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖)) {n : ℕ}
    (y : Fin n → 𝒳 × 𝒴) (p : 𝓕 × 𝓖) (hf : Integrable (p.1 : 𝒳 → ℝ) P)
    (hg : Integrable (p.2 : 𝒴 → ℝ) Q) :
    indepProc hBC hBA hBB y p = Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ i, (p.1 : 𝒳 → ℝ) (y i).1 * (p.2 : 𝒴 → ℝ) (y i).2 -
        ((n : ℝ)⁻¹ * ∑ i, (p.1 : 𝒳 → ℝ) (y i).1) * ((n : ℝ)⁻¹ * ∑ i, (p.2 : 𝒴 → ℝ) (y i).2)) := by
  have hf' : Integrable (fun z : 𝒳 × 𝒴 => (p.1 : 𝒳 → ℝ) z.1) (P.prod Q) :=
    (hf.mul_prod (integrable_const (1 : ℝ))).congr (ae_of_all _ fun z => mul_one _)
  have hg' : Integrable (fun z : 𝒳 × 𝒴 => (p.2 : 𝒴 → ℝ) z.2) (P.prod Q) :=
    ((integrable_const (1 : ℝ)).mul_prod hg).congr (ae_of_all _ fun z => one_mul _)
  rw [indepProc_apply hBC hBA hBB y p hf' hg' (hf.mul_prod hg), integral_prod_mul,
    integral_fst_prod, integral_snd_prod, sub_self, sub_zero]

/-- Under `P × Q` the variance of the centered product `(f − Pf) × (g − Qg)` is
`Var_P f · Var_Q g`. -/
theorem variance_centeredProd_prod {f : 𝒳 → ℝ} {g : 𝒴 → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    Var[centeredProd (P.prod Q) f g; P.prod Q] = Var[f; P] * Var[g; Q] := by
  rw [variance_of_integral_eq_zero (measurable_centeredProd hf hg).aemeasurable
    (integral_centeredProd_prod f g), variance_eq_integral hf.aemeasurable,
    variance_eq_integral hg.aemeasurable]
  have := integral_centeredProd_mul_centeredProd_prod P Q f f g g
  simp only [← sq] at this
  exact this

end Helpers

section Slutsky

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {H : Measure (𝒳 × 𝒴)}
  {𝓕 : Set (𝒳 → ℝ)} {𝓖 : Set (𝒴 → ℝ)}

/-- The independence process converges weakly along any sequence of laws of the samples under
which the empirical process of the centered products converges and the correction term
`n^{-1/2} 𝔾ₙ(f ∘ π₁) 𝔾ₙ(g ∘ π₂)` tends to zero in outer probability. -/
private theorem weakConv_indepProc_of_main
    {hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖)}
    {hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕)}
    {hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)}
    {μ : ∀ n : ℕ, Measure (Fin n → 𝒳 × 𝒴)} [∀ n, IsProbabilityMeasure (μ n)]
    {L : Measure (LInf (centeredProdClass H 𝓕 𝓖))} [IsProbabilityMeasure L]
    (hM : WeakConv μ (fun _ y => empProcLInfOf H hBC y) atTop L)
    (hR : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {y : Fin n → 𝒳 × 𝒴 | ε < (Real.sqrt n)⁻¹ *
      (‖empProcLInfOf H hBA y‖ * ‖empProcLInfOf H hBB y‖)}) atTop (𝓝 0)) :
    WeakConv μ (fun _ y => indepProc hBC hBA hBB y) atTop
      (L.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))) := by
  have hW := hM.map (continuous_lInfPrecomp (centeredProdIndex H 𝓕 𝓖))
  have : IsProbabilityMeasure (L.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_lInfPrecomp _).measurable.aemeasurable).2 inferInstance
  have hW' := weakConv_add_const (c := (0 : LInf (𝓕 × 𝓖))) hW
    (Y := fun (n : ℕ) y => -((Real.sqrt n)⁻¹ • lInfMulMap (liftFstIndex 𝓕 𝓖) (liftSndIndex 𝓕 𝓖)
      (empProcLInfOf H hBA y) (empProcLInfOf H hBB y))) fun ε hε => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hR ε hε)
      (fun _ => bot_le) fun n => measure_mono fun y hy => ?_
    simp only [mem_ofPred_eq, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at hy ⊢
    exact hy.trans_le (mul_le_mul_of_nonneg_left (norm_lInfMulMap_le _ _ _ _)
      (inv_nonneg.2 (Real.sqrt_nonneg _)))
  simp only [add_zero, ← sub_eq_add_neg] at hW'
  rw [Measure.map_id'] at hW'
  exact hW'

end Slutsky

section LocalPower

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure 𝒳} {Q : Measure 𝒴}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Set (𝒳 → ℝ)} {𝓖 : Set (𝒴 → ℝ)}
  {Hn : ℕ → Measure (𝒳 × 𝒴)} [∀ n, IsProbabilityMeasure (Hn n)] {h : 𝒳 × 𝒴 → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private theorem measurable_of_mem_centeredProdClass (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hGm : ∀ g ∈ 𝓖, Measurable g) : ∀ ψ ∈ centeredProdClass (P.prod Q) 𝓕 𝓖, Measurable ψ := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact measurable_centeredProd (hFm f hf) (hGm g hg)

private theorem memLp_of_mem_centeredProdClass (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hGm : ∀ g ∈ 𝓖, Measurable g) (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hG2 : ∀ g ∈ 𝓖, MemLp g 2 Q) :
    ∀ ψ ∈ centeredProdClass (P.prod Q) 𝓕 𝓖, MemLp ψ 2 (P.prod Q) := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact memLp_centeredProd_prod (hFm f hf) (hGm g hg) (hF2 f hf) (hG2 g hg)

/-- The common core of the local-power results: the null limit `ν` of the empirical process of
the centered products, the shift `cv`, and the null and alternative limits of `ℤₙ`. -/
private theorem indepProc_core (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean (P.prod Q) Hn h)
    (hC : IsDonsker (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hA : IsDonsker (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonsker (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hBC : IsPointwiseCenteredBounded (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hG2 : ∀ g ∈ 𝓖, MemLp g 2 Q) :
    ∃ ν : Measure (LInf (centeredProdClass (P.prod Q) 𝓕 𝓖)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (centeredProdClass (P.prod Q) 𝓕 𝓖)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (P.prod Q))
        (fun n ω => empProcLInfOf (P.prod Q) hBC (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf (centeredProdClass (P.prod Q) 𝓕 𝓖),
        (∀ φ : centeredProdClass (P.prod Q) 𝓕 𝓖, cv φ = ∫ z, (φ : 𝒳 × 𝒴 → ℝ) z * h z ∂P.prod Q) ∧
      MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Hn n)
        (fun n => Measure.pi fun _ : Fin n => P.prod Q) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P.prod Q)
        (fun _ y => indepProc hBC hBA hBB y) atTop
        (ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Hn n)
        (fun _ y => indepProc hBC hBA hBB y) atTop
        ((ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))).map
          (· + lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖) cv)) := by
  set φ := centeredProdIndex (P.prod Q) 𝓕 𝓖 with hφ
  have hCm := measurable_of_mem_centeredProdClass (P := P) (Q := Q) hFm hGm
  have hC2 := memLp_of_mem_centeredProdClass hFm hGm hF2 hG2
  have hCM : ∀ ψ ∈ centeredProdClass (P.prod Q) 𝓕 𝓖, |∫ z, ψ z ∂P.prod Q| ≤ 0 := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [integral_centeredProd_prod, abs_zero]
  obtain ⟨hB0, ν, hν, htν, hnull, cv, hcv, hmc, halt⟩ :=
    weakConv_empProc_of_differentiableInQuadraticMean hhm hdqm hC hCm hC2 hCM
  have := hν
  obtain ⟨hBA0, νA, hνA, htA, hwA⟩ := hA
  obtain ⟨hBB0, νB, hνB, htB, hwB⟩ := hB
  have := hνA
  have := hνB
  have hwA' : WeakConv (fun n => Measure.pi fun _ : Fin n => P.prod Q)
      (fun _ y => empProcLInfOf (P.prod Q) hBA y) atTop νA :=
    (weakConv_canonLaw_seqTake_iff (P.prod Q)
      (X := fun _ y => empProcLInfOf (P.prod Q) hBA y)).1 hwA
  have hwB' : WeakConv (fun n => Measure.pi fun _ : Fin n => P.prod Q)
      (fun _ y => empProcLInfOf (P.prod Q) hBB y) atTop νB :=
    (weakConv_canonLaw_seqTake_iff (P.prod Q)
      (X := fun _ y => empProcLInfOf (P.prod Q) hBB y)).1 hwB
  have hc : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hR0 := tendsto_measure_lt_mul_norm_mul_norm
    (asymptoticallyTight_and_marginals_of_weakConv htA hwA').1
    (asymptoticallyTight_and_marginals_of_weakConv htB hwB').1 hc
  have hR1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => Hn n)
      {y : Fin n → 𝒳 × 𝒴 | ε < (Real.sqrt n)⁻¹ *
        (‖empProcLInfOf (P.prod Q) hBA y‖ * ‖empProcLInfOf (P.prod Q) hBB y‖)}) atTop (𝓝 0) :=
    fun ε hε => hmc.2.tendsto_measure le_rfl _ (hR0 ε hε)
  have hnullpi : WeakConv (fun n => Measure.pi fun _ : Fin n => P.prod Q)
      (fun _ y => empProcLInfOf (P.prod Q) hBC y) atTop ν :=
    (weakConv_canonLaw_seqTake_iff (P.prod Q)
      (X := fun _ y => empProcLInfOf (P.prod Q) hBC y)).1 hnull
  have hadd : ∀ c : LInf (centeredProdClass (P.prod Q) 𝓕 𝓖), Continuous (· + c) :=
    fun c => continuous_id.add continuous_const
  have hadd' : ∀ c : LInf (𝓕 × 𝓖), Continuous (· + c) :=
    fun c => continuous_id.add continuous_const
  have : IsProbabilityMeasure (ν.map (· + cv)) :=
    (Measure.isProbabilityMeasure_map_iff (hadd cv).measurable.aemeasurable).2 inferInstance
  have hlaw : (ν.map (· + cv)).map (lInfPrecomp φ) =
      (ν.map (lInfPrecomp φ)).map (· + lInfPrecomp φ cv) := by
    rw [Measure.map_map (continuous_lInfPrecomp φ).measurable
        (hadd cv).measurable,
      Measure.map_map (hadd' _).measurable (continuous_lInfPrecomp φ).measurable]
    congr 1
  refine ⟨ν, hν, htν, hnull, cv, hcv, hmc, weakConv_indepProc_of_main hnullpi hR0, ?_⟩
  rw [← hlaw]
  exact weakConv_indepProc_of_main halt hR1

/-- **Problem 3.11.4: the independence process under contiguous alternatives** (Theorem 3.11.12,
p. 555, applied to §3.9). Let `𝓕`, `𝓖` be classes of measurable square-integrable functions such
that the centered products `(f − Pf) × (g − Qg)` and the classes `{f ∘ π₁}`, `{g ∘ π₂}` are
`P × Q`-Donsker (the hypotheses of Theorem 3.9.1), and let the alternatives `Hₙ` be
differentiable in quadratic mean at `P × Q` with a measurable score `h` ((3.11.10), p. 554).
Let `ν` be the null limit of the empirical process indexed by the centered products, so that
`ν ∘ φ⁻¹`, with `φ` the reindexing by `𝓕 × 𝓖`, is the law of `ℤ_{P×Q}`. Then `ℤₙ ⇝ ℤ_{P×Q}`
under `(P × Q)ⁿ`, the laws `Hₙⁿ` and `(P × Q)ⁿ` are mutually contiguous, and under `Hₙⁿ`,
`ℤₙ ⇝ ℤ_{P×Q} + Δ` with `Δ(f, g) = (P × Q)[(f − Pf)(g − Qg) h]`. -/
theorem weakConv_indepProc_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean (P.prod Q) Hn h)
    (hC : IsDonsker (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hA : IsDonsker (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonsker (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hBC : IsPointwiseCenteredBounded (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hG2 : ∀ g ∈ 𝓖, MemLp g 2 Q) :
    ∃ ν : Measure (LInf (centeredProdClass (P.prod Q) 𝓕 𝓖)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (centeredProdClass (P.prod Q) 𝓕 𝓖)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (P.prod Q))
        (fun n ω => empProcLInfOf (P.prod Q) hBC (seqTake n ω)) atTop ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P.prod Q)
        (fun _ y => indepProc hBC hBA hBB y) atTop
        (ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))) ∧
      MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Hn n)
        (fun n => Measure.pi fun _ : Fin n => P.prod Q) atTop ∧
      ∃ Δ : LInf (𝓕 × 𝓖),
        (∀ p : 𝓕 × 𝓖, Δ p = ∫ z, centeredProd (P.prod Q) p.1 p.2 z * h z ∂P.prod Q) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Hn n)
        (fun _ y => indepProc hBC hBA hBB y) atTop
        ((ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))).map (· + Δ)) := by
  obtain ⟨ν, hν, htν, hnull, cv, hcv, hmc, hZ0, hZ1⟩ :=
    indepProc_core hhm hdqm hC hA hB hBC hBA hBB hFm hGm hF2 hG2
  exact ⟨ν, hν, htν, hnull, hZ0, hmc, _, fun p => hcv _, hZ1⟩

/-- **Problem 3.11.4: local power of tests based on `Kₙ`.** Under the hypotheses of
`weakConv_indepProc_of_differentiableInQuadraticMean`, suppose that some `f ∈ 𝓕` and `g ∈ 𝓖`
have positive variances, so that `ℤ_{P×Q} ≢ 0` (its coordinate at `(f, g)` is normal with
variance `Var_P f · Var_Q g`). Then for every real `c`:
* the law of `‖ℤ_{P×Q} + Δ‖_{𝓕×𝓖}` has no atom at `c`;
* the local power `Hₙⁿ(Kₙ > c)` converges to `P(‖ℤ_{P×Q} + Δ‖ > c)`;
* the size `(P × Q)ⁿ(Kₙ > c)` converges to `P(‖ℤ_{P×Q}‖ > c)`;
* for any critical values `Ĉₙ` (functions of the sample) with `Ĉₙ → c` in
  `(P × Q)ⁿ`-probability, `Hₙⁿ(Kₙ > Ĉₙ) → P(‖ℤ_{P×Q} + Δ‖ > c)` and
  `(P × Q)ⁿ(Kₙ > Ĉₙ) → P(‖ℤ_{P×Q}‖ > c)`.
Here `Kₙ = ‖ℤₙ‖` (`indepProc_prod_apply`), and the probabilities are outer probabilities. -/
theorem tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean (P.prod Q) Hn h)
    (hC : IsDonsker (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hA : IsDonsker (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonsker (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hBC : IsPointwiseCenteredBounded (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hG2 : ∀ g ∈ 𝓖, MemLp g 2 Q)
    (hvar : ∃ f ∈ 𝓕, ∃ g ∈ 𝓖, 0 < Var[f; P] ∧ 0 < Var[g; Q]) :
    ∃ ν : Measure (LInf (centeredProdClass (P.prod Q) 𝓕 𝓖)), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw (P.prod Q))
        (fun n ω => empProcLInfOf (P.prod Q) hBC (seqTake n ω)) atTop ν ∧
      ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖)) ≠ Measure.dirac 0 ∧
      ∃ Δ : LInf (𝓕 × 𝓖),
        (∀ p : 𝓕 × 𝓖, Δ p = ∫ z, centeredProd (P.prod Q) p.1 p.2 z * h z ∂P.prod Q) ∧
      ∀ c : ℝ,
        (ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))).map (· + Δ)
          {z | ‖z‖ = c} = 0 ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => Hn n)
          {y | c < ‖indepProc hBC hBA hBB y‖}) atTop
          (𝓝 ((ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))).map (· + Δ)
            {z | c < ‖z‖})) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => P.prod Q)
          {y | c < ‖indepProc hBC hBA hBB y‖}) atTop
          (𝓝 (ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖)) {z | c < ‖z‖})) ∧
        ∀ C : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → ℝ,
          (∀ ε > 0, Tendsto (fun n => (Measure.pi fun _ : Fin n => P.prod Q)
            {y | ε < |C n y - c|}) atTop (𝓝 0)) →
          Tendsto (fun n => (Measure.pi fun _ : Fin n => Hn n)
            {y | C n y < ‖indepProc hBC hBA hBB y‖}) atTop
            (𝓝 ((ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))).map (· + Δ)
              {z | c < ‖z‖})) ∧
          Tendsto (fun n => (Measure.pi fun _ : Fin n => P.prod Q)
            {y | C n y < ‖indepProc hBC hBA hBB y‖}) atTop
            (𝓝 (ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖)) {z | c < ‖z‖})) := by
  obtain ⟨ν, hν, htν, hnull, cv, hcv, hmc, hZ0, hZ1⟩ :=
    indepProc_core hhm hdqm hC hA hB hBC hBA hBB hFm hGm hF2 hG2
  have := hν
  set φ := centeredProdIndex (P.prod Q) 𝓕 𝓖 with hφ
  have hCm := measurable_of_mem_centeredProdClass (P := P) (Q := Q) hFm hGm
  have hC2 := memLp_of_mem_centeredProdClass hFm hGm hF2 hG2
  have hh2 : MemLp h 2 (P.prod Q) := memLp_two_of_differentiableInQuadraticMean hhm hdqm
  have hh0 : ∫ z, h z ∂P.prod Q = 0 := integral_eq_zero_of_differentiableInQuadraticMean hhm hdqm
  obtain ⟨hac, hmarg, hcoord⟩ :=
    map_add_absolutelyContinuous_of_weakConv_empProc hhm hh2 hh0 hBC hCm hC2 htν hnull hcv
  have hadd : ∀ c : LInf (centeredProdClass (P.prod Q) 𝓕 𝓖), Continuous (· + c) :=
    fun c => continuous_id.add continuous_const
  have hadd' : ∀ c : LInf (𝓕 × 𝓖), Continuous (· + c) :=
    fun c => continuous_id.add continuous_const
  set L0 := ν.map (lInfPrecomp φ) with hL0
  set Δ := lInfPrecomp φ cv with hΔ
  have hL0p : IsProbabilityMeasure L0 :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_lInfPrecomp φ).measurable.aemeasurable).2 inferInstance
  have hL1p : IsProbabilityMeasure (L0.map (· + Δ)) :=
    (Measure.isProbabilityMeasure_map_iff (hadd' Δ).measurable.aemeasurable).2 inferInstance
  have htL0 := isTight_map_of_continuous htν (continuous_lInfPrecomp φ)
  have hmL0 : ∀ k (c : Fin k → 𝓕 × 𝓖), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      L0.map (coordVec c) = multivariateGaussian 0 S := by
    intro k c
    obtain ⟨S, hS⟩ := hmarg k (φ ∘ c)
    refine ⟨S, ?_⟩
    rw [hL0, Measure.map_map (continuous_coordVec c).measurable
      (continuous_lInfPrecomp φ).measurable]
    exact hS
  obtain ⟨f, hf, g, hg, hvf, hvg⟩ := hvar
  have hne : L0 ≠ Measure.dirac 0 := by
    refine ne_dirac_zero_of_map_eq_gaussianReal (t := ((⟨f, hf⟩, ⟨g, hg⟩) : 𝓕 × 𝓖))
      (v := (Var[centeredProd (P.prod Q) f g; P.prod Q]).toNNReal) ?_ ?_
    · rw [Ne, Real.toNNReal_eq_zero, not_le, variance_centeredProd_prod (hFm f hf) (hGm g hg)]
      exact mul_pos hvf hvg
    · rw [hL0, Measure.map_map (continuous_apply_linf _).measurable
        (continuous_lInfPrecomp φ).measurable]
      exact hcoord (φ (⟨f, hf⟩, ⟨g, hg⟩))
  have hlaw : (ν.map (· + cv)).map (lInfPrecomp φ) = L0.map (· + Δ) := by
    rw [Measure.map_map (continuous_lInfPrecomp φ).measurable (hadd cv).measurable, hL0,
      Measure.map_map (hadd' _).measurable (continuous_lInfPrecomp φ).measurable]
    congr 1
  have hacL : L0.map (· + Δ) ≪ L0 := by
    have := hac.map (continuous_lInfPrecomp φ).measurable
    rwa [hlaw] at this
  refine ⟨ν, hν, hnull, hne, Δ, fun p => hcv (φ p), fun c => ?_⟩
  have h0 : L0 {z | ‖z‖ = c} = 0 := measure_norm_eq_eq_zero_of_isTight htL0 hmL0 hne c
  have h1 : L0.map (· + Δ) {z | ‖z‖ = c} = 0 := hacL h0
  have key : ∀ L : Measure (LInf (𝓕 × 𝓖)), L {z | ‖z‖ = c} = 0 →
      L.map (‖·‖) {c} = 0 ∧ L.map (‖·‖) (Ioi c) = L {z | c < ‖z‖} := fun L hL =>
    ⟨by rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton c)]; exact hL,
      by rw [Measure.map_apply continuous_norm.measurable measurableSet_Ioi]; rfl⟩
  have hN0 : IsProbabilityMeasure (L0.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  have hN1 : IsProbabilityMeasure ((L0.map (· + Δ)).map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  refine ⟨h1, hZ1.tendsto_measure_norm_gt h1, hZ0.tendsto_measure_norm_gt h0,
    fun C hC => ⟨?_, ?_⟩⟩
  · have := tendsto_measure_lt_of_contiguous hmc.2 (hZ1.map continuous_norm) hC (key _ h1).1
    rwa [(key _ h1).2] at this
  · have := tendsto_measure_lt_of_weakConv_of_tendsto_crit (hZ0.map continuous_norm) hC
      (key _ h0).1
    rwa [(key _ h0).2] at this

/-- **Problem 3.11.4: local power of the bootstrap test of independence** (§3.9, p. 516).
Under the hypotheses of `tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean`,
suppose that the bootstrap independence process converges conditionally to a tight law `νb`
with centered normal marginals for almost every data sequence (`hZ`, the conclusion of
Theorem 3.9.3, `ae_weakConv_indepBootZ`), that `0 < α < 1`, and that the bootstrap critical
value `ĉₙ` (`indepBootCritVal`) is an almost everywhere measurable function `C n` of the first
`n` observations. The bootstrap process `Zb` may be any process indexed by any set `T`, in
particular `Ẑₙ` on `𝓕 × 𝓖` as in `ae_weakConv_indepBootZ`. Then, with `c` the upper
`α`-quantile of the law of `‖Z‖`, `Z ∼ νb`, the null limit `ℤ_{P×Q}` is not degenerate, the
local power `Hₙⁿ(Kₙ > ĉₙ)` converges to `P(‖ℤ_{P×Q} + Δ‖ > c)`, and the size
`(P × Q)ⁿ(Kₙ > ĉₙ)` converges to `P(‖ℤ_{P×Q}‖ > c)`. The size limit is `α` when `T = 𝓕 × 𝓖`
and `νb` is the law of `ℤ_{P×Q}`, as in Theorem 3.9.3. -/
theorem tendsto_measure_indepBootCritVal_lt_of_differentiableInQuadraticMean
    (hhm : Measurable h) (hdqm : DifferentiableInQuadraticMean (P.prod Q) Hn h)
    (hC : IsDonsker (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hA : IsDonsker (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonsker (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hBC : IsPointwiseCenteredBounded (P.prod Q) (centeredProdClass (P.prod Q) 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded (P.prod Q) (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded (P.prod Q) (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hG2 : ∀ g ∈ 𝓖, MemLp g 2 Q)
    (hvar : ∃ f ∈ 𝓕, ∃ g ∈ 𝓖, 0 < Var[f; P] ∧ 0 < Var[g; Q])
    {T : Type*} {Zb : (ℕ → 𝒳 × 𝒴) → ∀ n, (Fin n → 𝒳 × 𝒴) → LInf T}
    {νb : Measure (LInf T)} [IsProbabilityMeasure νb]
    (htνb : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νb K)
    (hνbm : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      νb.map (coordVec c) = multivariateGaussian 0 S)
    (hZ : ∀ᵐ z ∂canonLaw (P.prod Q),
      WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n) (Zb z) atTop νb)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {C : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → ℝ}
    (hCm : ∀ n, AEMeasurable (C n) (Measure.pi fun _ : Fin n => P.prod Q))
    (hCf : ∀ n z, indepBootCritVal Zb α n z = C n (seqTake n z)) :
    ∃ ν : Measure (LInf (centeredProdClass (P.prod Q) 𝓕 𝓖)), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw (P.prod Q))
        (fun n ω => empProcLInfOf (P.prod Q) hBC (seqTake n ω)) atTop ν ∧
      ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖)) ≠ Measure.dirac 0 ∧
      ∃ Δ : LInf (𝓕 × 𝓖),
        (∀ p : 𝓕 × 𝓖, Δ p = ∫ z, centeredProd (P.prod Q) p.1 p.2 z * h z ∂P.prod Q) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => Hn n)
          {y | C n y < ‖indepProc hBC hBA hBB y‖}) atTop
          (𝓝 ((ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))).map (· + Δ)
            {z | upperQuantile (νb.map (‖·‖)) α < ‖z‖})) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => P.prod Q)
          {y | C n y < ‖indepProc hBC hBA hBB y‖}) atTop
          (𝓝 (ν.map (lInfPrecomp (centeredProdIndex (P.prod Q) 𝓕 𝓖))
            {z | upperQuantile (νb.map (‖·‖)) α < ‖z‖})) := by
  set c := upperQuantile (νb.map (‖·‖)) α with hc
  have hae := ae_tendsto_indepBootCritVal_of_isTight htνb hνbm hZ hα0 hα1
  have hst : ∀ n, Measurable (seqTake (𝒳 := 𝒳 × 𝒴) n) := fun n =>
    Measurable.of_eval fun i => measurable_pi_apply _
  have hCm' : ∀ n, AEMeasurable (C n) ((canonLaw (P.prod Q)).map (seqTake n)) := fun n => by
    rw [map_canonLaw_seqTake]; exact hCm n
  have hĉm : ∀ n, AEStronglyMeasurable (indepBootCritVal Zb α n) (canonLaw (P.prod Q)) :=
    fun n => by
      have : indepBootCritVal Zb α n = fun ω => C n (seqTake n ω) := funext (hCf n)
      rw [this]
      exact ((hCm' n).comp_measurable (hst n)).aestronglyMeasurable
  have hmeas := tendstoInMeasure_iff_dist.1
    (tendstoInMeasure_of_tendsto_ae (g := fun _ => c) hĉm hae)
  have hCc : ∀ ε > 0, Tendsto (fun n => (Measure.pi fun _ : Fin n => P.prod Q)
      {y | ε < |C n y - c|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmeas ε hε)
      (fun _ => bot_le) fun n => ?_
    have hns : NullMeasurableSet {y | ε < |C n y - c|}
        ((canonLaw (P.prod Q)).map (seqTake n)) :=
      nullMeasurableSet_lt aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable ((hCm' n).sub_const c))
    calc (Measure.pi fun _ : Fin n => P.prod Q) {y | ε < |C n y - c|}
        = (canonLaw (P.prod Q)).map (seqTake n) {y | ε < |C n y - c|} := by
          rw [map_canonLaw_seqTake]
      _ = canonLaw (P.prod Q) (seqTake n ⁻¹' {y | ε < |C n y - c|}) :=
          Measure.map_apply₀ (hst n).aemeasurable hns
      _ ≤ canonLaw (P.prod Q) {ω | ε ≤ dist (indepBootCritVal Zb α n ω) c} :=
          measure_mono fun ω hω => by
            simp only [mem_preimage, mem_ofPred_eq] at hω ⊢
            rw [hCf, Real.dist_eq]
            exact hω.le
  obtain ⟨ν, hν, hnull, hne, Δ, hΔ, hlim⟩ :=
    tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean hhm hdqm hC hA hB hBC hBA
      hBB hFm hGm hF2 hG2 hvar
  exact ⟨ν, hν, hnull, hne, Δ, hΔ, ((hlim c).2.2.2 C hCc).1, ((hlim c).2.2.2 C hCc).2⟩

end LocalPower

section Example

/-- The two-point law `½(δ₀ + δ₁)` on `ℝ`. -/
private noncomputable def exLaw : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

/-- The centered sign `u = −1` on `(−∞, 1/2]` and `1` elsewhere. -/
private noncomputable def exSign : ℝ → ℝ := fun x => if x ≤ 1 / 2 then -1 else 1

private theorem isProbabilityMeasure_exLaw : IsProbabilityMeasure exLaw := ⟨by
  simp only [exLaw, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

attribute [local instance] isProbabilityMeasure_exLaw

private theorem measurable_exSign : Measurable exSign :=
  measurable_const.ite measurableSet_Iic measurable_const

private theorem abs_exSign_le (x : ℝ) : |exSign x| ≤ 1 := by
  simp only [exSign]; split_ifs <;> simp

private theorem exSign_sq (x : ℝ) : exSign x ^ 2 = 1 := by
  simp only [exSign]; split_ifs <;> norm_num

private theorem integral_exSign : ∫ x, exSign x ∂exLaw = 0 := by
  have hi : Integrable exSign (Measure.dirac (0 : ℝ)) :=
    (memLp_of_abs_le_one measurable_exSign abs_exSign_le 1).integrable le_rfl
  have hi' : Integrable exSign (Measure.dirac (1 : ℝ)) :=
    (memLp_of_abs_le_one measurable_exSign abs_exSign_le 1).integrable le_rfl
  rw [exLaw, integral_smul_measure, integral_add_measure hi hi', integral_dirac, integral_dirac]
  simp only [exSign]
  norm_num

private theorem memLp_exSign : MemLp exSign 2 exLaw :=
  memLp_of_abs_le_one measurable_exSign abs_exSign_le 2

private theorem variance_exSign : Var[exSign; exLaw] = 1 := by
  rw [variance_eq_sub memLp_exSign, integral_exSign]
  simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [show (fun x => exSign x ^ 2) = fun _ => (1 : ℝ) from funext exSign_sq, integral_const]
  simp

/-- The score `h(x, y) = u(x) u(y)`. -/
private noncomputable def exIndepScore : ℝ × ℝ → ℝ := fun z => exSign z.1 * exSign z.2

private theorem measurable_exScore : Measurable exIndepScore :=
  (measurable_exSign.comp measurable_fst).mul (measurable_exSign.comp measurable_snd)

private theorem abs_exScore_le (z : ℝ × ℝ) : |exIndepScore z| ≤ 1 := by
  simp only [exIndepScore, abs_mul]
  nlinarith [abs_exSign_le z.1, abs_exSign_le z.2, abs_nonneg (exSign z.1),
    abs_nonneg (exSign z.2)]

private theorem integral_exScore : ∫ z, exIndepScore z ∂exLaw.prod exLaw = 0 := by
  simp only [exIndepScore]
  rw [integral_prod_mul (μ := exLaw) (ν := exLaw) exSign exSign, integral_exSign, zero_mul]

private theorem isProbabilityMeasure_exAlt (n : ℕ) :
    IsProbabilityMeasure (linPath (exLaw.prod exLaw) exIndepScore n) :=
  isProbabilityMeasure_linPath measurable_exScore abs_exScore_le integral_exScore n

attribute [local instance] isProbabilityMeasure_exAlt

/-- The hypotheses of `tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean` for
the example, and the value `1` of the shift at `(u, u)`. -/
private theorem exHyps :
    DifferentiableInQuadraticMean (exLaw.prod exLaw) (linPath (exLaw.prod exLaw) exIndepScore)
      exIndepScore ∧
    IsDonsker (exLaw.prod exLaw) (centeredProdClass (exLaw.prod exLaw) {exSign} {exSign}) ∧
    IsDonsker (exLaw.prod exLaw) (liftFstClass (𝒴 := ℝ) {exSign}) ∧
    IsDonsker (exLaw.prod exLaw) (liftSndClass (𝒳 := ℝ) {exSign}) ∧
    (∀ f ∈ ({exSign} : Set (ℝ → ℝ)), Measurable f) ∧
    (∀ f ∈ ({exSign} : Set (ℝ → ℝ)), MemLp f 2 exLaw) ∧
    (∃ f ∈ ({exSign} : Set (ℝ → ℝ)), ∃ g ∈ ({exSign} : Set (ℝ → ℝ)),
      0 < Var[f; exLaw] ∧ 0 < Var[g; exLaw]) ∧
    ∫ z, centeredProd (exLaw.prod exLaw) exSign exSign z * exIndepScore z ∂exLaw.prod exLaw =
      1 := by
  have hum := measurable_exSign
  have hu2 := memLp_exSign
  have hF : ∀ f ∈ ({exSign} : Set (ℝ → ℝ)), f = exSign := fun f hf => hf
  refine ⟨differentiableInQuadraticMean_linPath (P := exLaw.prod exLaw) measurable_exScore
    abs_exScore_le, ?_, ?_, ?_, fun f hf => by rw [hF f hf]; exact hum,
    fun f hf => by rw [hF f hf]; exact hu2,
    ⟨exSign, rfl, exSign, rfl, by rw [variance_exSign]; exact one_pos,
      by rw [variance_exSign]; exact one_pos⟩, ?_⟩
  · rw [centeredProdClass, image2_singleton]
    exact isDonsker_singleton (measurable_centeredProd hum hum)
      (memLp_centeredProd_prod hum hum hu2 hu2)
  · rw [liftFstClass, image_singleton]
    exact isDonsker_singleton (hum.comp measurable_fst)
      (memLp_of_abs_le_one (hum.comp measurable_fst) (fun z => abs_exSign_le z.1) 2)
  · rw [liftSndClass, image_singleton]
    exact isDonsker_singleton (hum.comp measurable_snd)
      (memLp_of_abs_le_one (hum.comp measurable_snd) (fun z => abs_exSign_le z.2) 2)
  · have hc1 : ∫ w, exSign w.1 ∂exLaw.prod exLaw = 0 := by
      rw [integral_fst_prod exLaw exLaw exSign, integral_exSign]
    have hc2 : ∫ w, exSign w.2 ∂exLaw.prod exLaw = 0 := by
      rw [integral_snd_prod exLaw exLaw exSign, integral_exSign]
    have h2 : ∀ z : ℝ × ℝ, centeredProd (exLaw.prod exLaw) exSign exSign z * exIndepScore z = 1 :=
      fun z => by
        simp only [centeredProd, exIndepScore, hc1, hc2, sub_zero]
        have := exSign_sq z.1
        have := exSign_sq z.2
        nlinarith
    rw [show (fun z : ℝ × ℝ => centeredProd (exLaw.prod exLaw) exSign exSign z * exIndepScore z) =
      fun _ => (1 : ℝ) from funext h2]
    simp

/-- A shift with the value of the example at `(u, u)` is not `0`. -/
private theorem exShift_ne_zero {Δ : LInf (({exSign} : Set (ℝ → ℝ)) × ({exSign} : Set (ℝ → ℝ)))}
    (hΔ : ∀ p : ({exSign} : Set (ℝ → ℝ)) × ({exSign} : Set (ℝ → ℝ)),
      Δ p = ∫ z, centeredProd (exLaw.prod exLaw) p.1 p.2 z * exIndepScore z ∂exLaw.prod exLaw) :
    Δ ≠ 0 := fun h0 => by
  have h1 := hΔ (⟨exSign, rfl⟩, ⟨exSign, rfl⟩)
  rw [h0] at h1
  simp only [FunLike.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one (h1.trans exHyps.2.2.2.2.2.2.2)

/-- **Non-vacuity of `tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean`**,
with every hypothesis discharged. Take `P = Q = ½(δ₀ + δ₁)` on `ℝ`, `u = −1` on `(−∞, 1/2]` and
`u = 1` elsewhere (`Pu = 0`, `u² = 1`), the classes `𝓕 = 𝓖 = {u}`, the score
`h(x, y) = u(x) u(y)` and the dependent alternatives `dHₙ = (1 + h/√n) d(P × Q)`. Then
`Var_P u = 1`, the limit of `ℤₙ` under the null hypothesis is not degenerate, the shift is
`Δ(u, u) = (P × Q)[(u × u) h] = 1 ≠ 0`, and the local power of the test that rejects for
`Kₙ = ‖ℤₙ‖ > c` converges to `P(‖ℤ + Δ‖ > c)` for every real `c`. -/
theorem tendsto_measure_norm_indepProc_gt_linPath_singleton :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (u : ℝ → ℝ),
      P = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) ∧
      u = (fun x => if x ≤ 1 / 2 then -1 else 1) ∧
      ∃ (hBC : IsPointwiseCenteredBounded (P.prod P) (centeredProdClass (P.prod P) {u} {u}))
        (hBA : IsPointwiseCenteredBounded (P.prod P) (liftFstClass (𝒴 := ℝ) {u}))
        (hBB : IsPointwiseCenteredBounded (P.prod P) (liftSndClass (𝒳 := ℝ) {u}))
        (ν : Measure (LInf (centeredProdClass (P.prod P) {u} {u}))),
      IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw (P.prod P))
        (fun n ω => empProcLInfOf (P.prod P) hBC (seqTake n ω)) atTop ν ∧
      ν.map (lInfPrecomp (centeredProdIndex (P.prod P) {u} {u})) ≠ Measure.dirac 0 ∧
      ∃ Δ : LInf (({u} : Set (ℝ → ℝ)) × ({u} : Set (ℝ → ℝ))), Δ ≠ 0 ∧
        (∀ p : ({u} : Set (ℝ → ℝ)) × ({u} : Set (ℝ → ℝ)),
          Δ p = ∫ z, centeredProd (P.prod P) p.1 p.2 z * (u z.1 * u z.2) ∂P.prod P) ∧
      ∀ c : ℝ,
        Tendsto (fun n => (Measure.pi fun _ : Fin n => linPath (P.prod P)
            (fun z => u z.1 * u z.2) n) {y | c < ‖indepProc hBC hBA hBB y‖}) atTop
          (𝓝 ((ν.map (lInfPrecomp (centeredProdIndex (P.prod P) {u} {u}))).map (· + Δ)
            {z | c < ‖z‖})) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => P.prod P)
          {y | c < ‖indepProc hBC hBA hBB y‖}) atTop
          (𝓝 (ν.map (lInfPrecomp (centeredProdIndex (P.prod P) {u} {u})) {z | c < ‖z‖})) := by
  obtain ⟨hdqm, hC, hA, hB, hFm, hF2, hvar, -⟩ := exHyps
  obtain ⟨ν, hν, hnull, hne, Δ, hΔ, hlim⟩ :=
    tendsto_measure_norm_indepProc_gt_of_differentiableInQuadraticMean measurable_exScore hdqm
      hC hA hB hC.fst hA.fst hB.fst hFm hFm hF2 hF2 hvar
  exact ⟨exLaw, inferInstance, exSign, rfl, rfl, hC.fst, hA.fst, hB.fst, ν, hν, hnull, hne, Δ,
    exShift_ne_zero hΔ, hΔ, fun c => ⟨(hlim c).2.1, (hlim c).2.2.1⟩⟩

/-- **Non-vacuity of `tendsto_measure_indepBootCritVal_lt_of_differentiableInQuadraticMean`**,
with every hypothesis discharged, in the model of
`tendsto_measure_norm_indepProc_gt_linPath_singleton`: the null limit is not degenerate and the
shift is not zero, but **the bootstrap part is degenerate**. The bootstrap process is taken to
be `Ẑₙ = 0` on the one-point index set `T = Unit`, with limit `νb = δ₀` (a tight law whose
marginals are the degenerate normal laws `N(0, 0)`), so that the bootstrap critical values are
`ĉₙ = 0` and `c = 0`. The example shows that the hypotheses on the bootstrap can be met
together with a non-degenerate alternative; it is not an example of the bootstrap test of
§3.9 for the class `{u} × {u}`. -/
theorem tendsto_measure_indepBootCritVal_lt_linPath_singleton {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (u : ℝ → ℝ),
      P = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) ∧
      u = (fun x => if x ≤ 1 / 2 then -1 else 1) ∧
      (∀ n z, indepBootCritVal (𝒳 := ℝ) (𝒴 := ℝ) (T := Unit) (fun _ _ _ => 0) α n z = 0) ∧
      ∃ (hBC : IsPointwiseCenteredBounded (P.prod P) (centeredProdClass (P.prod P) {u} {u}))
        (hBA : IsPointwiseCenteredBounded (P.prod P) (liftFstClass (𝒴 := ℝ) {u}))
        (hBB : IsPointwiseCenteredBounded (P.prod P) (liftSndClass (𝒳 := ℝ) {u}))
        (ν : Measure (LInf (centeredProdClass (P.prod P) {u} {u}))),
      IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw (P.prod P))
        (fun n ω => empProcLInfOf (P.prod P) hBC (seqTake n ω)) atTop ν ∧
      ν.map (lInfPrecomp (centeredProdIndex (P.prod P) {u} {u})) ≠ Measure.dirac 0 ∧
      ∃ Δ : LInf (({u} : Set (ℝ → ℝ)) × ({u} : Set (ℝ → ℝ))), Δ ≠ 0 ∧
        (∀ p : ({u} : Set (ℝ → ℝ)) × ({u} : Set (ℝ → ℝ)),
          Δ p = ∫ z, centeredProd (P.prod P) p.1 p.2 z * (u z.1 * u z.2) ∂P.prod P) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => linPath (P.prod P)
            (fun z => u z.1 * u z.2) n) {y | 0 < ‖indepProc hBC hBA hBB y‖}) atTop
          (𝓝 ((ν.map (lInfPrecomp (centeredProdIndex (P.prod P) {u} {u}))).map (· + Δ)
            {z | 0 < ‖z‖})) ∧
        Tendsto (fun n => (Measure.pi fun _ : Fin n => P.prod P)
          {y | 0 < ‖indepProc hBC hBA hBB y‖}) atTop
          (𝓝 (ν.map (lInfPrecomp (centeredProdIndex (P.prod P) {u} {u})) {z | 0 < ‖z‖})) := by
  obtain ⟨hdqm, hC, hA, hB, hFm, hF2, hvar, -⟩ := exHyps
  have htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf Unit), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ (Measure.dirac (0 : LInf Unit)) K := fun ε _ =>
    ⟨{0}, isCompact_singleton, by
      rw [Measure.dirac_apply_of_mem (mem_singleton 0)]
      exact ENNReal.ofReal_le_one.2 (by linarith)⟩
  have hνm : ∀ k (c : Fin k → Unit), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      (Measure.dirac (0 : LInf Unit)).map (coordVec c) = multivariateGaussian 0 S := by
    intro k c
    refine ⟨0, ?_⟩
    have h0 : coordVec c (0 : LInf Unit) = 0 := by ext j; simp [coordVec]
    rw [Measure.map_dirac' (continuous_coordVec c).measurable, h0]
    simp [multivariateGaussian, Measure.map_const]
  have hZ : ∀ᵐ z ∂canonLaw (exLaw.prod exLaw),
      WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        ((fun _ _ _ => 0 : (ℕ → ℝ × ℝ) → ∀ n, (Fin n → ℝ × ℝ) → LInf Unit) z) atTop
        (Measure.dirac 0) :=
    Eventually.of_forall fun _ => weakConv_const_dirac 0
  have hq : upperQuantile ((Measure.dirac (0 : LInf Unit)).map (‖·‖)) α = 0 := by
    rw [Measure.map_dirac' continuous_norm.measurable, norm_zero]
    exact (isStrictUpperQuantile_dirac_zero hα0 hα1).upperQuantile_eq
  obtain ⟨ν, hν, hnull, hne, Δ, hΔ, h1, h2⟩ :=
    tendsto_measure_indepBootCritVal_lt_of_differentiableInQuadraticMean measurable_exScore hdqm
      hC hA hB hC.fst hA.fst hB.fst hFm hFm hF2 hF2 hvar htν hνm hZ hα0 hα1
      (C := fun _ _ => 0) (fun _ => aemeasurable_const) (indepBootCritVal_zero hα1)
  rw [hq] at h1 h2
  exact ⟨exLaw, inferInstance, exSign, rfl, rfl, indepBootCritVal_zero hα1, hC.fst, hA.fst,
    hB.fst, ν, hν, hnull, hne, Δ, exShift_ne_zero hΔ, hΔ, h1, h2⟩

end Example

end EmpiricalProcess
