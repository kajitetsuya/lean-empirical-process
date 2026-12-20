/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegralJumps
import EmpiricalProcess.Statistics.DeltaMethodAnalytic

/-!
# The two-parameter product integral (van der Vaart and Wellner (2023), §3.10.5.5)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5 "The Product Integral", pp. 538–539, and Problems 3.10.5–3.10.8 and 3.10.10
(pp. 545–547): the two-parameter product integral `φ(A)(s, t] = ∏_{(s, t]} (1 + dA)`, its
multiplicativity, the forward and backward equations, the Duhamel equation and its
integration-by-parts form, the Peano series, an explicit constant in the uniform Lipschitz
continuity of `φ` on `BV_M` claimed on p. 538, the kernel form of the derivative in
Lemma 3.10.32, and the uniform convergence of quantiles of Problem 3.10.10. The one-parameter
product integral `φ(A) = prodInt A` is the unique bounded regulated solution of
`Y(t) = 1 + ∫_{(−∞, t]} Y(u−) dA(u)` (`Statistics/ProductIntegral.lean`).

## Encoding

* As in `Statistics/ProductIntegral.lean`, integrators are functions `A ∈ ℓ^∞(ℝ)` of bounded
  variation on `ℝ`, and `∫_E f dA = stieltjesInt E f A` integrates against the Stieltjes vector
  measure of `A`, which gives mass `A(b+) − A(a+)` to `(a, b]`.
* **Definition.** `cutLeft A s` is the integrator `u ↦ ∫_{(s, u]} dA`; its Stieltjes measure is
  the restriction of that of `A` to `(s, ∞)` (`vectorMeasure_cutLeft`, `stieltjesInt_cutLeft`).
  The two-parameter product integral is `prodIntFrom A s = prodInt (cutLeft A s)`, so
  `φ(A)(s, t] = prodIntFrom A s t` is the unique bounded regulated solution of the Volterra
  equation on `(s, ∞)`, `Y(t) = 1 + ∫_{(s, t]} Y(u−) dA(u)` (`prodIntFrom_apply`,
  `eq_prodIntFrom`), and `φ(A)(s, t] = 1` for `t ≤ s` (`prodIntFrom_of_le`). The definition
  needs no invertibility; `φ(A)(t) = φ(A)(s) φ(A)(s, t]` for `s ≤ t`
  (`prodInt_eq_mul_prodIntFrom`), so `φ(A)(s, t] = φ(A)(t) / φ(A)(s)` whenever `φ(A)(s) ≠ 0`
  (`prodIntFrom_eq_div`), which is the book's definition.
* The book's `φ(A)(s, u)` (product over the open interval) is the left limit
  `leftLim ⇑(prodIntFrom A s) u`.

## Main declarations

* **Multiplicativity**: `prodInt_max_eq_mul` (`φ(A)(s ∨ t) = φ(A)(s) φ(A)(s, t]`),
  `prodInt_eq_mul_prodIntFrom`, `prodIntFrom_eq_div`, `prodIntFrom_max_eq_mul`,
  `prodIntFrom_mul` (`φ(A)(s, u] = φ(A)(s, t] φ(A)(t, u]` for `s ≤ t ≤ u`),
  `prodIntFrom_eq_prodInt` (`φ(A)(s, ·] = φ(A)` when `|dA|` vanishes on `(−∞, s]`),
  `tendsto_prodIntFrom_atBot` (`φ(A)(s, t] → φ(A)(t)` as `s → −∞`).
* **Problem 3.10.6** (forward and backward equations): `prodIntFrom_apply`
  (`φ(A)(s, t] = 1 + ∫_{(s, t]} φ(A)(s, u) dA(u)`) and `prodIntFrom_backward`
  (`φ(A)(s, t] = 1 + ∫_{(s, t]} φ(A)(u, t] dA(u)`); the one-parameter backward equation
  `prodInt_backward`. The function `u ↦ φ(A)(u, t]` is measurable and of bounded variation
  (`measurable_prodIntFrom_left`, `boundedVariationOn_prodIntFrom_left`).
* **Problem 3.10.7** (Duhamel equation): `prodIntFrom_sub_prodIntFrom`
  (`φ(A₂)(s, t] − φ(A₁)(s, t] = ∫_{(s, t]} φ(A₁)(s, u) φ(A₂)(u, t] d(A₂ − A₁)(u)`) and the
  one-parameter form of p. 538, `prodInt_sub_prodInt`.
* **Problem 3.10.8** (integration by parts for the Duhamel equation):
  `stieltjesInt_prodIntFrom_mul_prodIntFrom_eq`.
* **Problem 3.10.5** (Peano series): `peanoTerm` (the iterated integrals, defined recursively),
  `hasSum_peanoTerm` (`φ(A)(t) = Σ_n T_n(t)`), `hasSum_peanoTerm_cutLeft` (the two-parameter
  series over `s < t₁ < ⋯ < tₙ ≤ t`), the bounds `abs_peanoTerm_le`
  (`|T_n(t)| ≤ |dA|(−∞, t]^n / n!`) and `abs_peanoTerm_cutLeft_le`, and the consequences
  `abs_prodInt_le_exp`, `abs_prodIntFrom_le_exp` (`|φ(A)(s, t]| ≤ exp |dA|(s, t]`).
* **Uniform continuity** (p. 538, after the Duhamel equation):
  `abs_prodIntFrom_sub_prodIntFrom_le` and `abs_prodInt_sub_prodInt_le`:
  `|φ(A₂)(t) − φ(A₁)(t)| ≤ 2 (1 + e^M M)² ‖A₂ − A₁‖_∞` on `BV_M`, an explicit constant for
  the Lipschitz bound `exists_norm_prodInt_sub_le` of `Statistics/ProductIntegralMap.lean`.
* **The derivative in Lemma 3.10.32** (p. 539): `prodIntDeriv_eq_stieltjesInt`,
  `φ'_A(α)(t) = ∫_{(−∞, t]} φ(A)(u−) φ(A)(u, t] dα(u)` for `α` of bounded variation.
* **Problem 3.10.10**: `eventually_abs_genInv_sub_genInv_le` (uniform convergence of the
  quantiles), `genInv_eq_of_sep`, and the density condition `sep_of_increment_ge`.
* Tools: the distribution function of a finite real vector measure
  (`boundedVariationOn_vectorMeasure_Iic`, `vectorMeasure_eq_of_eq_add_vectorMeasure_Iic`),
  integrals against a vector measure with density (`integral_withDensity_lsmul`,
  `setIntegral_withDensity_lsmul`), the chain rule for indefinite Stieltjes integrals
  (`stieltjesInt_eq_of_eq_const_add_stieltjesInt_Iic`,
  `rightLim_eq_of_eq_const_add_stieltjesInt_Iic`,
  `leftLim_eq_of_eq_const_add_stieltjesInt_Iic`), the product rule
  (`mul_sub_mul_eq_stieltjesInt_Ioc`, `mul_sub_eq_stieltjesInt_Iic`, both from Mathlib's
  integration-by-parts formula for Stieltjes vector measures), and the existence of a solution
  of the backward Volterra equation by reflection (`exists_backward_solution`).

## Proof strategy

The forward equation is the definition. Multiplicativity follows from uniqueness for the
homogeneous Volterra equation. For the backward equation, a bounded solution `W` of
`W(u) = 1 + ∫_{(u, t]} W dA` is built from the forward product integral of the reflected
integrator `v ↦ ρ(−∞, v]`, `ρ` the image of `dA` restricted to `(−∞, t]` under `x ↦ −x`; the
product rule then shows `d(φ(A)(s, ·] W) = 0` on `(s, t]`, so `φ(A)(s, t] = W(s)`. The Duhamel
equation is the same product rule applied to `φ(A₁)(s, ·]` and `u ↦ φ(A₂)(u, t]`, and
Problem 3.10.8 follows from three integrations by parts. No product vector measure is used.

## Deviations and generality

* Integrators are arbitrary functions of bounded variation on `ℝ` (the book: `A ∈ D(0, b]`);
  only their right limits matter. The lower end `s` is arbitrary (the book: `s = 0` in
  Problem 3.10.8 and Lemma 3.10.32); for the constant extension of `A ∈ D[0, b]`,
  `φ(A)(0, ·] = φ(A)` (`prodIntFrom_eq_prodInt`).
* `φ(A)(s, t]` is defined for all `s`, `t` (the book: `s < t`), with value `1` for `t ≤ s`.
* Problem 3.10.5 (p. 545): the iterated integrals `∫⋯∫_{t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ)` are
  defined recursively in their last variable, `T_{n+1}(t) = ∫_{(−∞, t]} T_n(u−) dA(u)`; their
  identification with masses of simplices under the `n`-fold product of `dA` is in
  `Statistics/ProductIntegralPeano.lean`.
* Problem 3.10.7 (p. 546): proved by the product rule instead of the book's hint (a
  Peano-series expansion with Fubini's theorem for the product measures `A₁^m ⊗ A₂^n`).
* Problem 3.10.8 (p. 546): for `A = B = 0` the book's identity reads `h(t) − h(0) = h(t)`, so the
  book implicitly takes `h(0) = 0`; here `h` is replaced by `h − h(s)` throughout, so the first
  term is `h(t) − h(s)` and the third integrand is `(h(r−) − h(s)) φ(A)(r, t]`. The function `h`
  enters
  through its right-continuous version `h(·+)` (and `h(r−)`), the double integral over
  `s < v < r ≤ t` is the iterated integral with inner variable `r`, and `h` is of bounded
  variation (the book's convention for `h` of unbounded variation is a definition, not a claim).
* Lemma 3.10.32 (p. 539): the kernel formula is proved here for directions `α` of bounded
  variation; for other `α` the library's derivative is defined by the linearized Volterra
  equation with the forcing term defined by parts (`Statistics/ProductIntegralMap.lean`), and its
  agreement with the book's by-parts kernel is `prodIntDeriv_eq_mul_add`
  (`Statistics/ProductIntegralKernel.lean`).
* Problem 3.10.10 (pp. 546–547): `x ↦ F_n(x; u)` need only be nondecreasing, and the separation
  condition `sup_u F(ξ_u − δ; u) < p < inf_u F(ξ_u + δ; u)` is written with an explicit margin
  `c > 0`. The density condition is stated as the increment bound
  `F(y; u) − F(x; u) ≥ c₀ (y − x)` on `[ξ_u − η, ξ_u + η]` with a half-width `η` uniform in
  `u` (a reading of "uniformly bounded away from zero in a neighborhood"), together with
  `F(ξ_u; u) = p`, which follows from the book's assumption since `F(·; u)` is continuous near
  `ξ_u`.

## Formalized elsewhere

(Formalized elsewhere: the Peano series as masses of simplices under the `n`-fold product of
`dA` is `hasSum_stieltjesPi_simplexSet_Ioc` in `Statistics/ProductIntegralPeano.lean`; the
formula `φ(A)(s, t] = ∏_{s<u≤t} (1 + ΔA(u)) exp(A^c(t) − A^c(s))` of p. 538 is
`prodIntFrom_eq_exp_mul_tprod` in `Statistics/ProductIntegralTwoParamJumps.lean`; the kernel
formula of Lemma 3.10.32 for all regulated directions, with Problem 3.10.8 as the definition for
directions of unbounded variation, is `prodIntDeriv_eq_mul_add` in
`Statistics/ProductIntegralKernel.lean`; the Kaplan–Meier limit of Example 3.10.33 is in
`Statistics/KaplanMeierLimit.lean`.)
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal Nat

section MeasureContinuity

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- `ν(b, x] → 0` as `x ↓ b`, for a finite measure `ν`. -/
theorem tendsto_measureReal_Ioc_nhdsGT (b : ℝ) :
    Tendsto (fun x => ν.real (Ioc b x)) (𝓝[>] b) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := ν) (s := fun r => Ioc b r) (a := b)
    (fun _ _ => measurableSet_Ioc.nullMeasurableSet)
    (fun _ _ _ hij => Ioc_subset_Ioc_right hij) ⟨b + 1, by linarith, measure_ne_top _ _⟩
  have he : (⋂ r > b, Ioc b r) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    simp only [mem_iInter, mem_Ioc] at hx
    have h1 := (hx (b + 1) (by linarith)).1
    have h2 := (hx ((b + x) / 2) (by linarith)).2
    linarith
  rw [he, measure_empty] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [measureReal_def, Function.comp_def] using h'

/-- `ν(x, a) → 0` as `x ↑ a`, for a finite measure `ν`. -/
theorem tendsto_measureReal_Ioo_nhdsLT (a : ℝ) :
    Tendsto (fun x => ν.real (Ioo x a)) (𝓝[<] a) (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => ν.real (Ioo (a - 1 / ((k : ℝ) + 1)) a)) atTop (𝓝 0) := by
    have hanti : Antitone fun k : ℕ => Ioo (a - 1 / ((k : ℝ) + 1)) a := by
      intro k l hkl
      refine Ioo_subset_Ioo_left (sub_le_sub_left ?_ a)
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hI : (⋂ k : ℕ, Ioo (a - 1 / ((k : ℝ) + 1)) a) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      rw [mem_iInter] at hx
      have h0 : x < a := (hx 0).2
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h0)
      have := (hx k).1
      linarith
    have h := tendsto_measure_iInter_atTop (μ := ν)
      (fun _ => measurableSet_Ioo.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hI, measure_empty] at h
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [measureReal_def, Function.comp_def] using h'
  refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun x => he.trans_le measureReal_nonneg,
    fun e he => ?_⟩
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 e he).exists
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsLT (show a - 1 / ((k : ℝ) + 1) < a by linarith)] with x hx
  exact (measureReal_mono (Ioo_subset_Ioo_left hx.1.le)).trans_lt hk

end MeasureContinuity

section DistributionFunction

/-- A bounded function whose increments are dominated by those of a bounded nondecreasing
function is of bounded variation. -/
theorem boundedVariationOn_of_abs_sub_le {F H : ℝ → ℝ} (hH : Monotone H) {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) (hHb : ∀ x, |H x| ≤ C)
    (h : ∀ a b, a ≤ b → |F b - F a| ≤ H b - H a) : BoundedVariationOn F univ := by
  have hm : Monotone (F + H) := fun a b hab => by
    have := (abs_le.1 (h a b hab)).1
    simp only [Pi.add_apply]
    linarith
  have h1 : BoundedVariationOn (F + H) univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_univ_le_of_monotone hm
      (c := -(2 * C)) (d := 2 * C)
      (fun x => by simp only [Pi.add_apply]; linarith [(abs_le.1 (hF x)).1, (abs_le.1 (hHb x)).1])
      (fun x => by simp only [Pi.add_apply]; linarith [(abs_le.1 (hF x)).2, (abs_le.1 (hHb x)).2]))
  have h2 : BoundedVariationOn H univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_univ_le_of_monotone hH
      (c := -C) (d := C) (fun x => (abs_le.1 (hHb x)).1) (fun x => (abs_le.1 (hHb x)).2))
  have e : F = (F + H) - H := by funext x; simp
  rw [e]
  exact boundedVariationOn_sub h1 h2

variable (ρ : VectorMeasure ℝ ℝ) [IsFiniteMeasure ρ.variation]

theorem abs_vectorMeasure_le_variation (E : Set ℝ) : |ρ E| ≤ ρ.variation.real E := by
  rw [← Real.norm_eq_abs]; exact VectorMeasure.norm_measure_le_variation

omit [IsFiniteMeasure ρ.variation] in
theorem vectorMeasure_Iic_sub_Iic {a b : ℝ} (hab : a ≤ b) :
    ρ (Iic b) - ρ (Iic a) = ρ (Ioc a b) := by
  rw [← Iic_union_Ioc_eq_Iic hab, VectorMeasure.of_union (Iic_disjoint_Ioc le_rfl)
    measurableSet_Iic measurableSet_Ioc]
  ring

omit [IsFiniteMeasure ρ.variation] in
theorem vectorMeasure_Iio_sub_Iic {a x : ℝ} (hxa : x < a) :
    ρ (Iio a) - ρ (Iic x) = ρ (Ioo x a) := by
  have e : Iio a = Iic x ∪ Ioo x a := by
    ext y; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
    constructor
    · intro hy; by_cases hyx : y ≤ x
      · exact Or.inl hyx
      · exact Or.inr ⟨not_le.1 hyx, hy⟩
    · rintro (hy | hy)
      · exact hy.trans_lt hxa
      · exact hy.2
  have hd : Disjoint (Iic x) (Ioo x a) :=
    disjoint_left.2 fun y hy hy' => absurd hy (not_le.2 hy'.1)
  rw [e, VectorMeasure.of_union hd measurableSet_Iic measurableSet_Ioo]
  ring

/-- The distribution function `x ↦ ρ(−∞, x]` of a finite real vector measure is
right-continuous. -/
theorem tendsto_vectorMeasure_Iic_nhdsGT (b : ℝ) :
    Tendsto (fun x => ρ (Iic x)) (𝓝[>] b) (𝓝 (ρ (Iic b))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_measureReal_Ioc_nhdsGT (ν := ρ.variation) b))
  filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
  rw [Real.norm_eq_abs, vectorMeasure_Iic_sub_Iic ρ hx.le]
  exact abs_vectorMeasure_le_variation ρ _

/-- The left limit of `x ↦ ρ(−∞, x]` at `a` is `ρ(−∞, a)`. -/
theorem tendsto_vectorMeasure_Iic_nhdsLT (a : ℝ) :
    Tendsto (fun x => ρ (Iic x)) (𝓝[<] a) (𝓝 (ρ (Iio a))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_measureReal_Ioo_nhdsLT (ν := ρ.variation) a))
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
  rw [Real.norm_eq_abs, abs_sub_comm, vectorMeasure_Iio_sub_Iic ρ hx]
  exact abs_vectorMeasure_le_variation ρ _

/-- The distribution function of a finite real vector measure is of bounded variation. -/
theorem boundedVariationOn_vectorMeasure_Iic :
    BoundedVariationOn (fun x => ρ (Iic x)) univ := by
  refine boundedVariationOn_of_abs_sub_le (H := fun x => ρ.variation.real (Iic x))
    (fun a b hab => measureReal_mono (Iic_subset_Iic.2 hab)) (C := ρ.variation.real univ)
    (fun x => (abs_vectorMeasure_le_variation ρ _).trans (measureReal_mono (subset_univ _)))
    (fun x => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _))
    fun a b hab => ?_
  rw [vectorMeasure_Iic_sub_Iic ρ hab, ← Iic_union_Ioc_eq_Iic hab,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_sub_cancel_left]
  exact abs_vectorMeasure_le_variation ρ _

/-- **A finite real vector measure is the Stieltjes measure of its distribution function**: if
`G(x) = c + ρ(−∞, x]` for all `x`, then the Stieltjes measure of `G` is `ρ`. -/
theorem vectorMeasure_eq_of_eq_add_vectorMeasure_Iic {G : ℝ → ℝ}
    (hG : BoundedVariationOn G univ) (c : ℝ) (h : ∀ x, G x = c + ρ (Iic x)) :
    hG.vectorMeasure = ρ := by
  have hGe : G = fun x => c + ρ (Iic x) := funext h
  refine VectorMeasure.ext_of_Icc _ _ fun a b hab => ?_
  rw [hG.vectorMeasure_Icc hab]
  have h1 : rightLim G b = c + ρ (Iic b) := by
    rw [hGe]
    exact rightLim_eq_of_tendsto
      ((tendsto_vectorMeasure_Iic_nhdsGT ρ b).const_add c)
  have h2 : leftLim G a = c + ρ (Iio a) := by
    rw [hGe]
    exact leftLim_eq_of_tendsto
      ((tendsto_vectorMeasure_Iic_nhdsLT ρ a).const_add c)
  have hd : Disjoint (Iio a) (Icc a b) :=
    disjoint_left.2 fun y hy hy' => absurd hy'.1 (not_le.2 hy)
  rw [h1, h2, ← Iio_union_Icc_eq_Iic hab, VectorMeasure.of_union hd measurableSet_Iio
    measurableSet_Icc]
  ring

end DistributionFunction

section WithDensity

variable {f : ℝ → ℝ} {cf : ℝ}

/-- A vector measure with a bounded density with respect to a vector measure of finite variation
has finite variation. -/
theorem isFiniteMeasure_variation_withDensity {μ : VectorMeasure ℝ ℝ}
    [IsFiniteMeasure μ.variation] (hfc : ∀ x, |f x| ≤ cf) :
    IsFiniteMeasure (μ.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ)).variation := by
  refine ⟨(Measure.le_iff'.1 VectorMeasure.variation_WithDensity_le univ).trans_lt ?_⟩
  rw [VectorMeasure.variation_transpose_lsmul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  calc ∫⁻ x, ‖f x‖ₑ ∂μ.variation ≤ ∫⁻ _, ENNReal.ofReal cf ∂μ.variation :=
        lintegral_mono fun x => by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hfc x)
    _ < ∞ := by
        rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- **Integrals against a vector measure with density**: for a real vector measure `μ` of finite
variation and bounded measurable `f`, `g`, `∫ g d(f μ) = ∫ g f dμ`. -/
theorem integral_withDensity_lsmul {μ : VectorMeasure ℝ ℝ} [IsFiniteMeasure μ.variation]
    (hf : Measurable f) (hfc : ∀ x, |f x| ≤ cf) {g : ℝ → ℝ} (hg : Measurable g) {cg : ℝ}
    (hgc : ∀ x, |g x| ≤ cg) :
    ∫ᵛ x, g x ∂• (μ.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ)) = ∫ᵛ x, g x * f x ∂• μ := by
  set ρ := μ.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ) with hρ
  have := isFiniteMeasure_variation_withDensity (μ := μ) hfc
  have hcf : 0 ≤ cf := (abs_nonneg _).trans (hfc 0)
  have hcg : 0 ≤ cg := (abs_nonneg _).trans (hgc 0)
  have hfi : μ.Integrable f := Integrable.of_bound hf.aestronglyMeasurable cf
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfc x)
  have hmulI : ∀ p : SimpleFunc ℝ ℝ, μ.Integrable fun x => p x * f x := fun p => by
    obtain ⟨C, hC⟩ := p.exists_forall_norm_le
    refine Integrable.of_bound (p.measurable.mul hf).aestronglyMeasurable (C * cf)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul (hC x) (by rw [Real.norm_eq_abs]; exact hfc x) (norm_nonneg _)
      ((norm_nonneg _).trans (hC x))
  have hsimple : ∀ p : SimpleFunc ℝ ℝ, ∫ᵛ x, p x ∂•ρ = ∫ᵛ x, p x * f x ∂•μ := by
    intro p
    induction p using SimpleFunc.induction with
    | @const c S hS =>
      have e0 : ⇑(SimpleFunc.piecewise S hS (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
          S.indicator (fun _ => c) := by
        funext x; by_cases hx : x ∈ S <;> simp [hx]
      have e1 : (fun x =>
          (SimpleFunc.piecewise S hS (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) x * f x) =
          fun x => S.indicator (fun x => c • f x) x := by
        funext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [e1, e0, hρ, VectorMeasure.integral_indicator hS, VectorMeasure.integral_indicator hS,
        VectorMeasure.integral_fun_smul, VectorMeasure.setIntegral_const,
        VectorMeasure.withDensity_apply hfi]
      simp
    | @add p q _ hp hq =>
      have e : (fun x => (p + q) x * f x) = fun x => p x * f x + q x * f x := by
        funext x; simp [add_mul]
      rw [e, FunLike.coe_add, VectorMeasure.integral_add (p.integrable_of_isFiniteMeasure)
        (q.integrable_of_isFiniteMeasure), VectorMeasure.integral_fun_add (hmulI p) (hmulI q),
        hp, hq]
  have hgs := hg.stronglyMeasurable
  set p := hgs.approxBounded cg with hp
  have hpb : ∀ n x, ‖p n x‖ ≤ cg := fun n x => hgs.norm_approxBounded_le hcg n x
  have hpl : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (g x)) := fun x =>
    hgs.tendsto_approxBounded_of_norm_le (by rw [Real.norm_eq_abs]; exact hgc x)
  have h1 : Tendsto (fun n => ∫ᵛ x, p n x ∂•ρ) atTop (𝓝 (∫ᵛ x, g x ∂•ρ)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => cg)
      (fun n => (p n).aestronglyMeasurable) (integrable_const cg)
      (fun n => Eventually.of_forall (hpb n)) (Eventually.of_forall hpl)
  have h2 : Tendsto (fun n => ∫ᵛ x, p n x * f x ∂•μ) atTop (𝓝 (∫ᵛ x, g x * f x ∂•μ)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => cg * cf)
      (fun n => ((p n).measurable.mul hf).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (hpb n x) (by rw [Real.norm_eq_abs]; exact hfc x) (norm_nonneg _) hcg)
      (Eventually.of_forall fun x => (hpl x).mul_const _)
  simp_rw [hsimple] at h1
  exact tendsto_nhds_unique h1 h2

/-- The set-integral form of `integral_withDensity_lsmul`. -/
theorem setIntegral_withDensity_lsmul {μ : VectorMeasure ℝ ℝ} [IsFiniteMeasure μ.variation]
    (hf : Measurable f) (hfc : ∀ x, |f x| ≤ cf) {g : ℝ → ℝ} (hg : Measurable g) {cg : ℝ}
    (hgc : ∀ x, |g x| ≤ cg) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ᵛ x in s, g x ∂• (μ.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ)) =
      ∫ᵛ x in s, g x * f x ∂• μ := by
  have hcg : 0 ≤ cg := (abs_nonneg _).trans (hgc 0)
  rw [← VectorMeasure.integral_indicator hs, ← VectorMeasure.integral_indicator hs,
    integral_withDensity_lsmul hf hfc (hg.indicator hs) (cg := cg) fun x => by
      by_cases hx : x ∈ s <;> simp [hx, hgc x, hcg]]
  congr 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

end WithDensity

section IndefiniteIntegral

variable {D f : ℝ → ℝ} {cf : ℝ}

theorem integrable_vectorMeasure_of_abs_le (hD : BoundedVariationOn D univ) (hf : Measurable f)
    (hfc : ∀ x, |f x| ≤ cf) : hD.vectorMeasure.Integrable f := by
  have := isFiniteMeasure_variation hD
  exact Integrable.of_bound hf.aestronglyMeasurable cf
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfc x)

/-- The Stieltjes integral over a set is the mass of the Stieltjes measure with density. -/
theorem stieltjesInt_eq_withDensity (hD : BoundedVariationOn D univ) (hf : Measurable f)
    (hfc : ∀ x, |f x| ≤ cf) (s : Set ℝ) :
    stieltjesInt s f D = hD.vectorMeasure.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ) s := by
  rw [stieltjesInt_of_bv hD,
    VectorMeasure.withDensity_apply (integrable_vectorMeasure_of_abs_le hD hf hfc)]

/-- An indefinite Stieltjes integral `t ↦ c + ∫_{(−∞, t]} f dD` is of bounded variation. -/
theorem boundedVariationOn_const_add_stieltjesInt_Iic (hD : BoundedVariationOn D univ)
    (hf : Measurable f) (hfc : ∀ x, |f x| ≤ cf) (c : ℝ) :
    BoundedVariationOn (fun t => c + stieltjesInt (Iic t) f D) univ :=
  boundedVariationOn_add (boundedVariationOn_const c)
    (boundedVariationOn_stieltjesInt_Iic hD hf hfc)

/-- The Stieltjes measure of an indefinite integral `t ↦ c + ∫_{(−∞, t]} f dD` is the Stieltjes
measure of `D` with density `f`. -/
theorem vectorMeasure_const_add_stieltjesInt_Iic (hD : BoundedVariationOn D univ)
    (hf : Measurable f) (hfc : ∀ x, |f x| ≤ cf) (c : ℝ)
    (hG : BoundedVariationOn (fun t => c + stieltjesInt (Iic t) f D) univ) :
    hG.vectorMeasure = hD.vectorMeasure.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ) := by
  have := isFiniteMeasure_variation hD
  have := isFiniteMeasure_variation_withDensity (μ := hD.vectorMeasure) hfc
  exact vectorMeasure_eq_of_eq_add_vectorMeasure_Iic _ hG c fun x => by
    rw [stieltjesInt_eq_withDensity hD hf hfc]

/-- An indefinite Stieltjes integral is right-continuous. -/
theorem rightLim_eq_of_eq_const_add_stieltjesInt_Iic (hD : BoundedVariationOn D univ)
    (hf : Measurable f) (hfc : ∀ x, |f x| ≤ cf) {c : ℝ} {F : ℝ → ℝ}
    (hF : ∀ t, F t = c + stieltjesInt (Iic t) f D) (x : ℝ) : rightLim F x = F x := by
  have := isFiniteMeasure_variation hD
  have := isFiniteMeasure_variation_withDensity (μ := hD.vectorMeasure) hfc
  have e : F = fun t => c + hD.vectorMeasure.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ)
      (Iic t) := funext fun t => by rw [hF t, stieltjesInt_eq_withDensity hD hf hfc]
  rw [e]
  exact rightLim_eq_of_tendsto
    ((tendsto_vectorMeasure_Iic_nhdsGT _ x).const_add c)

/-- The left limit of an indefinite Stieltjes integral: `F(x−) = c + ∫_{(−∞, x)} f dD`. -/
theorem leftLim_eq_of_eq_const_add_stieltjesInt_Iic (hD : BoundedVariationOn D univ)
    (hf : Measurable f) (hfc : ∀ x, |f x| ≤ cf) {c : ℝ} {F : ℝ → ℝ}
    (hF : ∀ t, F t = c + stieltjesInt (Iic t) f D) (x : ℝ) :
    leftLim F x = c + stieltjesInt (Iio x) f D := by
  have := isFiniteMeasure_variation hD
  have := isFiniteMeasure_variation_withDensity (μ := hD.vectorMeasure) hfc
  have e : F = fun t => c + hD.vectorMeasure.withDensity f (ContinuousLinearMap.lsmul ℝ ℝ)
      (Iic t) := funext fun t => by rw [hF t, stieltjesInt_eq_withDensity hD hf hfc]
  rw [e, stieltjesInt_eq_withDensity hD hf hfc]
  exact leftLim_eq_of_tendsto
    ((tendsto_vectorMeasure_Iic_nhdsLT _ x).const_add c)

/-- **Integrals against an indefinite Stieltjes integral** (the chain rule `d(∫ f dD) = f dD`):
if `F(t) = c + ∫_{(−∞, t]} f dD`, then `∫_s g dF = ∫_s g f dD` for bounded measurable `f`, `g`. -/
theorem stieltjesInt_eq_of_eq_const_add_stieltjesInt_Iic (hD : BoundedVariationOn D univ)
    (hf : Measurable f) (hfc : ∀ x, |f x| ≤ cf) {c : ℝ} {F : ℝ → ℝ}
    (hF : ∀ t, F t = c + stieltjesInt (Iic t) f D) {g : ℝ → ℝ} (hg : Measurable g) {cg : ℝ}
    (hgc : ∀ x, |g x| ≤ cg) {s : Set ℝ} (hs : MeasurableSet s) :
    stieltjesInt s g F = stieltjesInt s (fun x => g x * f x) D := by
  have hFe : F = fun t => c + stieltjesInt (Iic t) f D := funext hF
  subst hFe
  have hG := boundedVariationOn_const_add_stieltjesInt_Iic hD hf hfc c
  have := isFiniteMeasure_variation hD
  rw [stieltjesInt_of_bv hG, stieltjesInt_of_bv hD,
    vectorMeasure_const_add_stieltjesInt_Iic hD hf hfc c hG]
  exact setIntegral_withDensity_lsmul hf hfc hg hgc hs

end IndefiniteIntegral

section ProductRule

variable {D₁ D₂ f₁ f₂ F G : ℝ → ℝ} {c₁ c₂ C₁ C₂ : ℝ}

theorem abs_le_of_eq_const_add_stieltjesInt_Iic (hf₁c : ∀ x, |f₁ x| ≤ C₁)
    (hF : ∀ t, F t = c₁ + stieltjesInt (Iic t) f₁ D₁) (x : ℝ) :
    |F x| ≤ |c₁| + C₁ * (eVariationOn D₁ univ).toReal := by
  rw [hF x]; exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_stieltjesInt_le _ hf₁c))

theorem boundedVariationOn_of_eq_const_add_stieltjesInt_Iic (hD₁ : BoundedVariationOn D₁ univ)
    (hf₁ : Measurable f₁) (hf₁c : ∀ x, |f₁ x| ≤ C₁)
    (hF : ∀ t, F t = c₁ + stieltjesInt (Iic t) f₁ D₁) : BoundedVariationOn F univ := by
  have hFe : F = fun t => c₁ + stieltjesInt (Iic t) f₁ D₁ := funext hF
  rw [hFe]
  exact boundedVariationOn_const_add_stieltjesInt_Iic hD₁ hf₁ hf₁c c₁

theorem tendsto_atBot_of_eq_const_add_stieltjesInt_Iic (hD₁ : BoundedVariationOn D₁ univ)
    (hf₁c : ∀ x, |f₁ x| ≤ C₁) (hF : ∀ t, F t = c₁ + stieltjesInt (Iic t) f₁ D₁) :
    Tendsto F atBot (𝓝 c₁) := by
  have h := (tendsto_measureReal_variation_Iic_atBot hD₁).const_mul C₁
  rw [mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
    (fun _ => norm_nonneg _) (fun x => ?_) h)
  rw [Real.norm_eq_abs, hF x, add_sub_cancel_left]
  exact abs_stieltjesInt_le_measureReal _ hD₁ hf₁c

/-- **The product rule for indefinite Stieltjes integrals** over `(a, b]`: if
`F = c₁ + ∫_{(−∞, ·]} f₁ dD₁` and `G = c₂ + ∫_{(−∞, ·]} f₂ dD₂` with `f₁`, `f₂` bounded
measurable, then `F(b) G(b) − F(a) G(a) = ∫_{(a, b]} F(x−) f₂(x) dD₂(x) +
∫_{(a, b]} G(x) f₁(x) dD₁(x)` (from the integration-by-parts formula for Stieltjes vector
measures). -/
theorem mul_sub_mul_eq_stieltjesInt_Ioc (hD₁ : BoundedVariationOn D₁ univ)
    (hD₂ : BoundedVariationOn D₂ univ) (hf₁ : Measurable f₁) (hf₁c : ∀ x, |f₁ x| ≤ C₁)
    (hf₂ : Measurable f₂) (hf₂c : ∀ x, |f₂ x| ≤ C₂)
    (hF : ∀ t, F t = c₁ + stieltjesInt (Iic t) f₁ D₁)
    (hG : ∀ t, G t = c₂ + stieltjesInt (Iic t) f₂ D₂) {a b : ℝ} (hab : a ≤ b) :
    F b * G b - F a * G a = stieltjesInt (Ioc a b) (fun x => leftLim F x * f₂ x) D₂ +
      stieltjesInt (Ioc a b) (fun x => G x * f₁ x) D₁ := by
  have hFbv := boundedVariationOn_of_eq_const_add_stieltjesInt_Iic hD₁ hf₁ hf₁c hF
  have hGbv := boundedVariationOn_of_eq_const_add_stieltjesInt_Iic hD₂ hf₂ hf₂c hG
  have hFr : rightLim F = F :=
    funext (rightLim_eq_of_eq_const_add_stieltjesInt_Iic hD₁ hf₁ hf₁c hF)
  have hGr : rightLim G = G :=
    funext (rightLim_eq_of_eq_const_add_stieltjesInt_Iic hD₂ hf₂ hf₂c hG)
  have key : stieltjesInt (Ioc a b) (leftLim F) G =
      F b * G b - F a * G a - stieltjesInt (Ioc a b) G F := by
    rw [stieltjesInt_of_bv hGbv, stieltjesInt_of_bv hFbv,
      hFbv.setIntegral_Ioc_leftLim_smul_vectorMeasure_eq_sub hGbv hab, lsmul_flip_real, hFr, hGr]
    simp only [smul_eq_mul]
  have hFb := abs_le_of_eq_const_add_stieltjesInt_Iic hf₁c hF
  have hGb := abs_le_of_eq_const_add_stieltjesInt_Iic hf₂c hG
  rw [stieltjesInt_eq_of_eq_const_add_stieltjesInt_Iic hD₂ hf₂ hf₂c hG hFbv.leftLim.measurable
      (abs_leftLim_le hFb) measurableSet_Ioc,
    stieltjesInt_eq_of_eq_const_add_stieltjesInt_Iic hD₁ hf₁ hf₁c hF hGbv.measurable hGb
      measurableSet_Ioc] at key
  linarith

/-- **The product rule for indefinite Stieltjes integrals** over `(−∞, b]`: with `F`, `G` as in
`mul_sub_mul_eq_stieltjesInt_Ioc`, `F(b) G(b) − c₁ c₂ = ∫_{(−∞, b]} F(x−) f₂(x) dD₂(x) +
∫_{(−∞, b]} G(x) f₁(x) dD₁(x)` (`c₁`, `c₂` are the limits of `F`, `G` at `−∞`). -/
theorem mul_sub_eq_stieltjesInt_Iic (hD₁ : BoundedVariationOn D₁ univ)
    (hD₂ : BoundedVariationOn D₂ univ) (hf₁ : Measurable f₁) (hf₁c : ∀ x, |f₁ x| ≤ C₁)
    (hf₂ : Measurable f₂) (hf₂c : ∀ x, |f₂ x| ≤ C₂)
    (hF : ∀ t, F t = c₁ + stieltjesInt (Iic t) f₁ D₁)
    (hG : ∀ t, G t = c₂ + stieltjesInt (Iic t) f₂ D₂) (b : ℝ) :
    F b * G b - c₁ * c₂ = stieltjesInt (Iic b) (fun x => leftLim F x * f₂ x) D₂ +
      stieltjesInt (Iic b) (fun x => G x * f₁ x) D₁ := by
  have hFbv := boundedVariationOn_of_eq_const_add_stieltjesInt_Iic hD₁ hf₁ hf₁c hF
  have hGbv := boundedVariationOn_of_eq_const_add_stieltjesInt_Iic hD₂ hf₂ hf₂c hG
  have hFr : rightLim F = F :=
    funext (rightLim_eq_of_eq_const_add_stieltjesInt_Iic hD₁ hf₁ hf₁c hF)
  have hGr : rightLim G = G :=
    funext (rightLim_eq_of_eq_const_add_stieltjesInt_Iic hD₂ hf₂ hf₂c hG)
  have hlim : limUnder atBot (fun x => F x * G x) = c₁ * c₂ :=
    ((tendsto_atBot_of_eq_const_add_stieltjesInt_Iic hD₁ hf₁c hF).mul
      (tendsto_atBot_of_eq_const_add_stieltjesInt_Iic hD₂ hf₂c hG)).limUnder_eq
  have key : stieltjesInt (Iic b) (leftLim F) G =
      F b * G b - c₁ * c₂ - stieltjesInt (Iic b) G F := by
    rw [stieltjesInt_of_bv hGbv, stieltjesInt_of_bv hFbv,
      hFbv.setIntegral_leftLim_vectorMeasure_eq_sub hGbv, lsmul_flip_real,
      BoundedVariationOn.vectorMeasure_Iic,
      BoundedVariationOn.rightLim_bilinear_comp hFbv hGbv, hFr, hGr]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hlim]
  have hFb := abs_le_of_eq_const_add_stieltjesInt_Iic hf₁c hF
  have hGb := abs_le_of_eq_const_add_stieltjesInt_Iic hf₂c hG
  rw [stieltjesInt_eq_of_eq_const_add_stieltjesInt_Iic hD₂ hf₂ hf₂c hG hFbv.leftLim.measurable
      (abs_leftLim_le hFb) measurableSet_Iic,
    stieltjesInt_eq_of_eq_const_add_stieltjesInt_Iic hD₁ hf₁ hf₁c hF hGbv.measurable hGb
      measurableSet_Iic] at key
  linarith

end ProductRule

section Cut

theorem stieltjesInt_empty (g D : ℝ → ℝ) : stieltjesInt ∅ g D = 0 := by
  by_cases hD : BoundedVariationOn D univ
  · rw [stieltjesInt_of_bv hD, VectorMeasure.restrict_empty,
      VectorMeasure.integral_zero_vectorMeasure]
  · simp [stieltjesInt, hD]

theorem stieltjesInt_indicator_eq_inter {E S : Set ℝ} (hE : MeasurableSet E)
    (hS : MeasurableSet S) (g D : ℝ → ℝ) :
    stieltjesInt E (S.indicator g) D = stieltjesInt (E ∩ S) g D := by
  by_cases hD : BoundedVariationOn D univ
  · rw [stieltjesInt_of_bv hD, stieltjesInt_of_bv hD]
    exact VectorMeasure.setIntegral_indicator hE hS
  · simp [stieltjesInt, hD]

variable {A : LInf ℝ}

theorem isFiniteMeasure_variation_restrict (hA : BoundedVariationOn (⇑A) univ) {S : Set ℝ}
    (hS : MeasurableSet S) : IsFiniteMeasure (hA.vectorMeasure.restrict S).variation := by
  have := isFiniteMeasure_variation hA
  rw [VectorMeasure.variation_restrict hS]
  infer_instance

/-- **The integrator cut at `s`**: `u ↦ ∫_{(s, u]} dA`, the increment of `A` over `(s, u]` (for a
right-continuous `A`, `A(u) − A(s)` for `u ≥ s`; `0` for `u ≤ s`). Its Stieltjes measure is that
of `A` restricted to `(s, ∞)` (`vectorMeasure_cutLeft`). -/
noncomputable def cutLeft (A : LInf ℝ) (s : ℝ) : LInf ℝ :=
  linfOfFun fun u => stieltjesInt (Ioc s u) (fun _ => 1) A

theorem coe_cutLeft (A : LInf ℝ) (s : ℝ) :
    ⇑(cutLeft A s) = fun u => stieltjesInt (Ioc s u) (fun _ => 1) A :=
  funext (linfOfFun_apply (M := 1 * (eVariationOn (⇑A) univ).toReal) fun u =>
    abs_stieltjesInt_le (Ioc s u) (D := ⇑A) (c := 1) fun _ => by simp)

theorem cutLeft_apply (hA : BoundedVariationOn (⇑A) univ) (s u : ℝ) :
    cutLeft A s u = (hA.vectorMeasure.restrict (Ioi s)) (Iic u) := by
  have := isFiniteMeasure_variation hA
  simp only [coe_cutLeft]
  rw [stieltjesInt_of_bv hA, VectorMeasure.setIntegral_const,
    VectorMeasure.restrict_apply _ measurableSet_Ioi measurableSet_Iic, Iic_inter_Ioi]
  simp

theorem boundedVariationOn_cutLeft (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) :
    BoundedVariationOn (⇑(cutLeft A s)) univ := by
  have := isFiniteMeasure_variation_restrict hA (measurableSet_Ioi (a := s))
  have e : ⇑(cutLeft A s) = fun u => (hA.vectorMeasure.restrict (Ioi s)) (Iic u) :=
    funext (cutLeft_apply hA s)
  rw [e]
  exact boundedVariationOn_vectorMeasure_Iic _

/-- The Stieltjes measure of the cut integrator is the restriction to `(s, ∞)`. -/
theorem vectorMeasure_cutLeft (hA : BoundedVariationOn (⇑A) univ) {s : ℝ}
    (h : BoundedVariationOn (⇑(cutLeft A s)) univ) :
    h.vectorMeasure = hA.vectorMeasure.restrict (Ioi s) := by
  have := isFiniteMeasure_variation_restrict hA (measurableSet_Ioi (a := s))
  exact vectorMeasure_eq_of_eq_add_vectorMeasure_Iic _ h 0 fun x => by
    rw [zero_add, cutLeft_apply hA]

/-- Integrals against the cut integrator: `∫_E g d(cutLeft A s) = ∫_{E ∩ (s, ∞)} g dA`. -/
theorem stieltjesInt_cutLeft (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) (g : ℝ → ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    stieltjesInt E g (cutLeft A s) = stieltjesInt (E ∩ Ioi s) g A := by
  have h := boundedVariationOn_cutLeft hA s
  rw [stieltjesInt_of_bv h, stieltjesInt_of_bv hA, vectorMeasure_cutLeft hA h,
    VectorMeasure.restrict_restrict _ hE measurableSet_Ioi]

/-- The variation measure of the cut integrator. -/
theorem measureReal_variation_cutLeft (hA : BoundedVariationOn (⇑A) univ) {s : ℝ}
    (h : BoundedVariationOn (⇑(cutLeft A s)) univ) {E : Set ℝ} (hE : MeasurableSet E) :
    h.vectorMeasure.variation.real E = hA.vectorMeasure.variation.real (E ∩ Ioi s) := by
  rw [vectorMeasure_cutLeft hA h, VectorMeasure.variation_restrict measurableSet_Ioi,
    measureReal_restrict_apply hE]

end Cut

section TwoParameter

/-- **The two-parameter product integral** `φ(A)(s, t] = ∏_{(s, t]} (1 + dA)` (van der Vaart and
Wellner (2023), §3.10.5.5, p. 538): the product integral of the integrator cut at `s`, that is,
the unique bounded regulated solution `Y` of the Volterra equation on `(s, ∞)`,
`Y(t) = 1 + ∫_{(s, t]} Y(u−) dA(u)` (`prodIntFrom_apply`, `eq_prodIntFrom`); `Y(t) = 1` for
`t ≤ s`. No invertibility of `φ(A)(s)` is needed; `φ(A)(t) = φ(A)(s) φ(A)(s, t]` for `s ≤ t`
(`prodInt_eq_mul_prodIntFrom`), so `φ(A)(s, t] = φ(A)(t) / φ(A)(s)` when `φ(A)(s) ≠ 0`
(`prodIntFrom_eq_div`). -/
noncomputable def prodIntFrom (A : LInf ℝ) (s : ℝ) : LInf ℝ :=
  prodInt (cutLeft A s)

variable {A : LInf ℝ}

theorem prodIntFrom_mem_regLInf (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) :
    prodIntFrom A s ∈ regLInf :=
  prodInt_mem_regLInf (boundedVariationOn_cutLeft hA s)

theorem boundedVariationOn_prodIntFrom (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) :
    BoundedVariationOn (⇑(prodIntFrom A s)) univ :=
  boundedVariationOn_prodInt (boundedVariationOn_cutLeft hA s)

/-- **The forward equation** (Problem 3.10.6, p. 545):
`φ(A)(s, t] = 1 + ∫_{(s, t]} φ(A)(s, u) dA(u)`, with `φ(A)(s, u) = φ(A)(s, u−]` the left limit
in `u`. -/
theorem prodIntFrom_apply (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    prodIntFrom A s t = 1 + stieltjesInt (Ioc s t) (leftLim ⇑(prodIntFrom A s)) A := by
  unfold prodIntFrom
  rw [prodInt_apply (boundedVariationOn_cutLeft hA s), stieltjesInt_cutLeft hA s _
    measurableSet_Iic, Iic_inter_Ioi]

theorem prodIntFrom_of_le (hA : BoundedVariationOn (⇑A) univ) {s t : ℝ} (hts : t ≤ s) :
    prodIntFrom A s t = 1 := by
  rw [prodIntFrom_apply hA, Ioc_eq_empty (not_lt.2 hts), stieltjesInt_empty, add_zero]

theorem prodIntFrom_self (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) : prodIntFrom A s s = 1 :=
  prodIntFrom_of_le hA le_rfl

/-- **Uniqueness**: every bounded regulated solution of `Y(t) = 1 + ∫_{(s, t]} Y(u−) dA(u)` is
`φ(A)(s, ·]`. -/
theorem eq_prodIntFrom (hA : BoundedVariationOn (⇑A) univ) {s : ℝ} {Y : LInf ℝ}
    (hY : Y ∈ regLInf) (h : ∀ t, Y t = 1 + stieltjesInt (Ioc s t) (leftLim ⇑Y) A) :
    Y = prodIntFrom A s :=
  eq_prodInt (boundedVariationOn_cutLeft hA s) hY fun t => by
    rw [stieltjesInt_cutLeft hA s _ measurableSet_Iic, Iic_inter_Ioi]; exact h t

/-- Cutting twice: for `s ≤ t`, `φ(cutLeft A s)(t, ·] = φ(A)(t, ·]`. -/
theorem prodIntFrom_cutLeft (hA : BoundedVariationOn (⇑A) univ) {s t : ℝ} (hst : s ≤ t) :
    prodIntFrom (cutLeft A s) t = prodIntFrom A t := by
  have hcut := boundedVariationOn_cutLeft hA s
  refine eq_prodIntFrom hA (prodIntFrom_mem_regLInf hcut t) fun u => ?_
  have e : Ioc t u ∩ Ioi s = Ioc t u := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun h => h.1, fun h => ⟨h, hst.trans_lt h.1⟩⟩
  rw [prodIntFrom_apply hcut, stieltjesInt_cutLeft hA s _ measurableSet_Ioc, e]

/-- **Multiplicativity, one-parameter form**: `φ(A)(s ∨ t) = φ(A)(s) φ(A)(s, t]` for all `s`, `t`.
The difference `X(t) = φ(A)(s ∨ t) − φ(A)(s) φ(A)(s, t]` solves the homogeneous Volterra equation
driven by the cut integrator, so it vanishes. -/
theorem prodInt_max_eq_mul (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    prodInt A (max s t) = prodInt A s * prodIntFrom A s t := by
  set P := prodInt A with hPdef
  set Q := prodIntFrom A s with hQdef
  have hP := prodInt_mem_regLInf hA
  have hcut := boundedVariationOn_cutLeft hA s
  have hQ : Q ∈ regLInf := prodIntFrom_mem_regLInf hA s
  have hPbv : BoundedVariationOn (⇑P) univ := boundedVariationOn_prodInt hA
  have hQbv : BoundedVariationOn (⇑Q) univ := boundedVariationOn_prodIntFrom hA s
  set Xf : ℝ → ℝ := fun x => P (max s x) - P s * Q x with hXf
  have hXb : ∀ x, |Xf x| ≤ ‖P‖ + |P s| * ‖Q‖ := fun x => by
    refine (abs_sub _ _).trans (add_le_add (abs_apply_le_norm P _) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm Q x) (abs_nonneg _)
  set X := linfOfFun Xf with hXdef
  have hXc : ⇑X = Xf := funext (linfOfFun_apply hXb)
  have hXbv : BoundedVariationOn Xf univ := by
    have h1 : BoundedVariationOn (fun x => P (max s x)) univ :=
      ne_top_of_le_ne_top hPbv (eVariationOn.comp_le_of_monotoneOn _ _
        (fun a _ b _ hab => max_le_max le_rfl hab) (mapsTo_univ _ _))
    exact boundedVariationOn_sub h1 (boundedVariationOn_const_mul (P s) hQbv)
  have hX : X ∈ regLInf := by
    change IsRegulated _
    rw [hXc]
    exact BoundedVariationOn.isRegulated hXbv
  have hXl : ∀ u, s < u → leftLim ⇑X u = leftLim ⇑P u - P s * leftLim ⇑Q u := by
    intro u hu
    have ht : Tendsto Xf (𝓝[<] u) (𝓝 (leftLim ⇑P u - P s * leftLim ⇑Q u)) := by
      refine ((hPbv.tendsto_leftLim u).sub ((hQbv.tendsto_leftLim u).const_mul (P s))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hu] with x hx
      simp only [hXf, max_eq_right hx.1.le]
    rw [hXc]
    exact leftLim_eq_of_tendsto ht
  have hPm := measurable_leftLim_of_mem_regLInf hP
  have hQm := measurable_leftLim_of_mem_regLInf hQ
  have hvol : ∀ x, X x = (0 : LInf ℝ) x + volterraInt (⇑(cutLeft A s)) (⇑X) x := by
    intro x
    rw [FunLike.coe_zero, Pi.zero_apply, zero_add, volterraInt,
      stieltjesInt_cutLeft hA s _ measurableSet_Iic, Iic_inter_Ioi]
    rcases le_or_gt x s with hxs | hsx
    · rw [Ioc_eq_empty (not_lt.2 hxs), stieltjesInt_empty, hXc]
      simp only [hXf, max_eq_left hxs, hQdef, prodIntFrom_of_le hA hxs]
      ring
    · rw [stieltjesInt_congr_fun (g' := leftLim ⇑P - (P s) • leftLim ⇑Q)
        fun u hu => by
          rw [hXl u hu.1]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]]
      rw [stieltjesInt_sub measurableSet_Ioc hPm (hQm.const_smul (P s))
        (abs_leftLim_le (abs_apply_le_norm P)) (d := |P s| * ‖Q‖) (fun u => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_leftLim_le (abs_apply_le_norm Q) u)
            (abs_nonneg _)),
        stieltjesInt_smul, ← prodInt_sub_eq_stieltjesInt_Ioc hA hsx.le]
      have hQx := prodIntFrom_apply hA s x
      rw [← hQdef] at hQx
      rw [hXc]
      simp only [hXf, max_eq_right hsx.le]
      rw [hQx]
      ring
  have hsol := eq_volterraSol hcut regLInf.zero_mem hX hvol
  have h0 : volterraSol (cutLeft A s) 0 = 0 := by
    have := volterraSol_smul hcut regLInf.zero_mem 0
    simpa using this
  rw [h0] at hsol
  have hx := congrArg (fun Z : LInf ℝ => Z t) hsol
  simp only [hXc, hXf, FunLike.coe_zero, Pi.zero_apply] at hx
  linarith

/-- **Multiplicativity**: `φ(A)(t) = φ(A)(s) φ(A)(s, t]` for `s ≤ t`. -/
theorem prodInt_eq_mul_prodIntFrom (hA : BoundedVariationOn (⇑A) univ) {s t : ℝ}
    (hst : s ≤ t) : prodInt A t = prodInt A s * prodIntFrom A s t := by
  rw [← prodInt_max_eq_mul hA, max_eq_right hst]

/-- **Agreement with the ratio**: `φ(A)(s, t] = φ(A)(t) / φ(A)(s)` for `s ≤ t` when
`φ(A)(s) ≠ 0` (the book's definition, p. 538). -/
theorem prodIntFrom_eq_div (hA : BoundedVariationOn (⇑A) univ) {s t : ℝ} (hst : s ≤ t)
    (h0 : prodInt A s ≠ 0) : prodIntFrom A s t = prodInt A t / prodInt A s := by
  rw [prodInt_eq_mul_prodIntFrom hA hst, mul_div_cancel_left₀ _ h0]

/-- **Multiplicativity of the two-parameter product integral**, general form:
`φ(A)(s, t ∨ u] = φ(A)(s, t] φ(A)(t, u]` for `s ≤ t` and every `u`. -/
theorem prodIntFrom_max_eq_mul (hA : BoundedVariationOn (⇑A) univ) {s t : ℝ} (hst : s ≤ t)
    (u : ℝ) : prodIntFrom A s (max t u) = prodIntFrom A s t * prodIntFrom A t u := by
  have h := prodInt_max_eq_mul (boundedVariationOn_cutLeft hA s) t u
  rw [prodIntFrom_cutLeft hA hst] at h
  exact h

/-- **Multiplicativity of the two-parameter product integral**:
`φ(A)(s, u] = φ(A)(s, t] φ(A)(t, u]` for `s ≤ t ≤ u`. -/
theorem prodIntFrom_mul (hA : BoundedVariationOn (⇑A) univ) {s t u : ℝ} (hst : s ≤ t)
    (htu : t ≤ u) : prodIntFrom A s u = prodIntFrom A s t * prodIntFrom A t u := by
  rw [← prodIntFrom_max_eq_mul hA hst, max_eq_right htu]

/-- If `|dA|` puts no mass on `(−∞, s]` (as for the constant extension of `A ∈ D[s, b]`), then
`φ(A)(s, ·] = φ(A)`. -/
theorem prodIntFrom_eq_prodInt (hA : BoundedVariationOn (⇑A) univ) {s : ℝ}
    (h : hA.vectorMeasure.variation (Iic s) = 0) : prodIntFrom A s = prodInt A := by
  have := isFiniteMeasure_variation hA
  have hz : ∀ t, t ≤ s → prodInt A t = 1 := fun t hts => by
    have h' : hA.vectorMeasure.variation.real (Iic s) = 0 := by
      rw [measureReal_def, h, ENNReal.toReal_zero]
    have hle : hA.vectorMeasure.variation.real (Iic t) = 0 :=
      le_antisymm ((measureReal_mono (Iic_subset_Iic.2 hts)).trans h'.le) measureReal_nonneg
    have hb := abs_stieltjesInt_le_measureReal (Iic t) hA
      (abs_leftLim_le (abs_apply_le_norm (prodInt A)))
    rw [hle, mul_zero] at hb
    rw [prodInt_apply hA, abs_nonpos_iff.1 hb, add_zero]
  refine lp.ext (funext fun t => ?_)
  rcases le_or_gt s t with hst | hts
  · rw [prodInt_eq_mul_prodIntFrom hA hst, hz s le_rfl, one_mul]
  · rw [prodIntFrom_of_le hA hts.le, hz t hts.le]

end TwoParameter

section LowerLimit

variable {D g : ℝ → ℝ} {c : ℝ}

/-- `∫_{(v, t]} g dD = ∫_{(−∞, t]} g dD − ∫_{(−∞, v]} 1_{(−∞, t]} g dD` for all `v`, `t`. -/
theorem stieltjesInt_Ioc_eq_add (hg : Measurable g) (hgc : ∀ x, |g x| ≤ c) (v t : ℝ) :
    stieltjesInt (Ioc v t) g D =
      stieltjesInt (Iic t) g D + stieltjesInt (Iic v) (fun r => -((Iic t).indicator g r)) D := by
  have hneg : stieltjesInt (Iic v) (fun r => -((Iic t).indicator g r)) D =
      -stieltjesInt (Iic v ∩ Iic t) g D := by
    have e : (fun r => -((Iic t).indicator g r)) = (-1 : ℝ) • (Iic t).indicator g := by
      funext r; simp
    rw [e, stieltjesInt_smul, stieltjesInt_indicator_eq_inter measurableSet_Iic measurableSet_Iic]
    ring
  have hd : Disjoint (Iic v ∩ Iic t) (Ioc v t) :=
    disjoint_left.2 fun r hr hr' => absurd hr.1 (not_le.2 hr'.1)
  have hu : Iic v ∩ Iic t ∪ Ioc v t = Iic t := by
    ext r
    simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hrv : r ≤ v
      · exact Or.inl ⟨hrv, h⟩
      · exact Or.inr ⟨not_le.1 hrv, h⟩
  have hsplit : stieltjesInt (Iic t) g D =
      stieltjesInt (Iic v ∩ Iic t) g D + stieltjesInt (Ioc v t) g D := by
    rw [← stieltjesInt_union hd (measurableSet_Iic.inter measurableSet_Iic) measurableSet_Ioc
      hg hgc, hu]
  rw [hneg, hsplit]
  ring

/-- `v ↦ ∫_{(v, t]} g dD` is measurable. -/
theorem measurable_stieltjesInt_Ioc_left (hD : BoundedVariationOn D univ) (hg : Measurable g)
    (hgc : ∀ x, |g x| ≤ c) (t : ℝ) : Measurable fun v => stieltjesInt (Ioc v t) g D := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hgc 0)
  have e : (fun v => stieltjesInt (Ioc v t) g D) = fun v => stieltjesInt (Iic t) g D +
      stieltjesInt (Iic v) (fun r => -((Iic t).indicator g r)) D :=
    funext fun v => stieltjesInt_Ioc_eq_add hg hgc v t
  rw [e]
  have hm : Measurable fun r => -((Iic t).indicator g r) := (hg.indicator measurableSet_Iic).neg
  refine BoundedVariationOn.measurable (boundedVariationOn_const_add_stieltjesInt_Iic hD
    hm (cf := c) (fun r => ?_) _)
  rw [abs_neg]
  by_cases hr : r ∈ Iic t
  · rw [indicator_of_mem hr]; exact hgc r
  · rw [indicator_of_notMem hr, abs_zero]; exact hc

end LowerLimit

section Backward

variable {A : LInf ℝ}

/-- **A solution of the backward Volterra equation** on `(−∞, t]`: there is a bounded measurable
`W` with `W(u) = 1 + ∫_{(u, t]} W dA` for all `u`. It is `W(u) = φ(B)((−u)−)` for the product
integral of the reflected integrator `B(v) = ρ(−∞, v]`, `ρ` the image of `dA` restricted to
`(−∞, t]` under `x ↦ −x`. -/
theorem exists_backward_solution (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    ∃ W : ℝ → ℝ, Measurable W ∧ (∃ c, ∀ u, |W u| ≤ c) ∧
      ∀ u, W u = 1 + stieltjesInt (Ioc u t) W A := by
  have := isFiniteMeasure_variation hA
  set e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ with he
  set μ := hA.vectorMeasure.restrict (Iic t) with hμ
  set ρ : VectorMeasure ℝ ℝ := μ.map e with hρ
  have hρfin : IsFiniteMeasure ρ.variation :=
    isFiniteMeasure_of_le (μ.variation.map e) VectorMeasure.variation_map_le
  have hρb : ∀ x, |ρ (Iic x)| ≤ ρ.variation.real univ := fun x =>
    (abs_vectorMeasure_le_variation ρ _).trans (measureReal_mono (subset_univ _))
  set B : LInf ℝ := linfOfFun fun x => ρ (Iic x) with hBdef
  have hBc : ⇑B = fun x => ρ (Iic x) := funext (linfOfFun_apply hρb)
  have hB : BoundedVariationOn (⇑B) univ := by
    rw [hBc]; exact boundedVariationOn_vectorMeasure_Iic ρ
  have hBm : hB.vectorMeasure = ρ :=
    vectorMeasure_eq_of_eq_add_vectorMeasure_Iic ρ hB 0 fun x => by rw [hBc, zero_add]
  have hcv : ∀ (g : ℝ → ℝ) {E : Set ℝ}, MeasurableSet E →
      stieltjesInt E g B = stieltjesInt ((fun r => -r) ⁻¹' E ∩ Iic t) (fun r => g (-r)) A := by
    intro g E hE
    rw [stieltjesInt_of_bv hB, stieltjesInt_of_bv hA, hBm, hρ,
      VectorMeasure.setIntegral_map_equiv hE, hμ,
      VectorMeasure.restrict_restrict _ (e.measurable hE) measurableSet_Iic]
    rfl
  set Y := prodInt B with hYdef
  have hY := prodInt_mem_regLInf hB
  have hYm := measurable_leftLim_of_mem_regLInf hY
  have hYb : ∀ x, |leftLim ⇑Y x| ≤ ‖Y‖ := abs_leftLim_le (abs_apply_le_norm Y)
  refine ⟨fun u => leftLim ⇑Y (-u), hYm.comp measurable_neg, ⟨‖Y‖, fun u => hYb _⟩,
    fun u => ?_⟩
  have hl : leftLim ⇑Y (-u) = 1 + stieltjesInt (Iio (-u)) (leftLim ⇑Y) B :=
    leftLim_eq_of_eq_const_add_stieltjesInt_Iic hB hYm hYb (prodInt_apply hB) (-u)
  have hs : (fun r : ℝ => -r) ⁻¹' Iio (-u) ∩ Iic t = Ioc u t := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Iic, mem_Ioc, neg_lt_neg_iff]
  simp only
  rw [hl, hcv _ measurableSet_Iio, hs]

/-- A solution of the backward equation is an indefinite Stieltjes integral:
`W(x) = (1 + ∫_{(−∞, t]} W dA) − ∫_{(−∞, x]} 1_{(−∞, t]} W dA`. -/
theorem eq_const_add_of_backward {t : ℝ} {W : ℝ → ℝ} {cW : ℝ} (hWm : Measurable W)
    (hWb : ∀ u, |W u| ≤ cW) (hW : ∀ u, W u = 1 + stieltjesInt (Ioc u t) W A) (x : ℝ) :
    W x = (1 + stieltjesInt (Iic t) W A) +
      stieltjesInt (Iic x) (fun r => -((Iic t).indicator W r)) A := by
  rw [hW x, stieltjesInt_Ioc_eq_add hWm hWb x t]
  ring

/-- **The backward equation characterizes `u ↦ φ(A)(u, t]`**: every bounded measurable solution
`W` of `W(u) = 1 + ∫_{(u, t]} W dA` is `u ↦ φ(A)(u, t]`. For `s ≤ t`, the product rule applied
to `φ(A)(s, ·]` and `W` gives `d(φ(A)(s, ·] W) = 0` on `(s, t]`. -/
theorem prodIntFrom_eq_of_backward (hA : BoundedVariationOn (⇑A) univ) {t : ℝ} {W : ℝ → ℝ}
    {cW : ℝ} (hWm : Measurable W) (hWb : ∀ u, |W u| ≤ cW)
    (hW : ∀ u, W u = 1 + stieltjesInt (Ioc u t) W A) (s : ℝ) : prodIntFrom A s t = W s := by
  rcases le_or_gt t s with hts | hst
  · rw [prodIntFrom_of_le hA hts, hW s, Ioc_eq_empty (not_lt.2 hts), stieltjesInt_empty,
      add_zero]
  have hcW : 0 ≤ cW := (abs_nonneg _).trans (hWb 0)
  set F := ⇑(prodIntFrom A s) with hFdef
  have hQ := prodIntFrom_mem_regLInf hA s
  have hFm : Measurable (leftLim F) := measurable_leftLim_of_mem_regLInf hQ
  have hFb : ∀ x, |leftLim F x| ≤ ‖prodIntFrom A s‖ := abs_leftLim_le (abs_apply_le_norm _)
  have hf₁m : Measurable ((Ioi s).indicator (leftLim F)) := hFm.indicator measurableSet_Ioi
  have hf₁b : ∀ x, |(Ioi s).indicator (leftLim F) x| ≤ ‖prodIntFrom A s‖ := fun x => by
    by_cases hx : x ∈ Ioi s
    · rw [indicator_of_mem hx]; exact hFb x
    · rw [indicator_of_notMem hx, abs_zero]; exact norm_nonneg _
  have hF : ∀ x, F x = 1 + stieltjesInt (Iic x) ((Ioi s).indicator (leftLim F)) A := fun x => by
    rw [stieltjesInt_indicator_eq_inter measurableSet_Iic measurableSet_Ioi, Iic_inter_Ioi]
    exact prodIntFrom_apply hA s x
  have hf₂m : Measurable fun r => -((Iic t).indicator W r) :=
    (hWm.indicator measurableSet_Iic).neg
  have hf₂b : ∀ r, |-((Iic t).indicator W r)| ≤ cW := fun r => by
    rw [abs_neg]
    by_cases hr : r ∈ Iic t
    · rw [indicator_of_mem hr]; exact hWb r
    · rw [indicator_of_notMem hr, abs_zero]; exact hcW
  have hG := eq_const_add_of_backward hWm hWb hW
  have hpr := mul_sub_mul_eq_stieltjesInt_Ioc hA hA hf₁m hf₁b hf₂m hf₂b hF hG hst.le
  have h1 : stieltjesInt (Ioc s t) (fun x => leftLim F x * -((Iic t).indicator W x)) A =
      -stieltjesInt (Ioc s t) (fun x => W x * leftLim F x) A := by
    rw [stieltjesInt_congr_fun (g' := (-1 : ℝ) • fun x => W x * leftLim F x) fun x hx => by
      simp only [indicator_of_mem (show x ∈ Iic t from hx.2), Pi.smul_apply, smul_eq_mul]
      ring, stieltjesInt_smul]
    ring
  have h2 : stieltjesInt (Ioc s t) (fun x => W x * (Ioi s).indicator (leftLim F) x) A =
      stieltjesInt (Ioc s t) (fun x => W x * leftLim F x) A :=
    stieltjesInt_congr_fun fun x hx => by
      simp only [indicator_of_mem (show x ∈ Ioi s from hx.1)]
  rw [h1, h2, neg_add_cancel] at hpr
  have hWt : W t = 1 := by rw [hW t, Ioc_self, stieltjesInt_empty, add_zero]
  have hFs : F s = 1 := prodIntFrom_self hA s
  rw [hWt, hFs] at hpr
  linarith

/-- The function `u ↦ φ(A)(u, t]` is bounded, measurable, and solves the backward equation. -/
theorem prodIntFrom_left_spec (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    Measurable (fun u => prodIntFrom A u t) ∧ (∃ c, ∀ u, |prodIntFrom A u t| ≤ c) ∧
      ∀ u, prodIntFrom A u t = 1 + stieltjesInt (Ioc u t) (fun u => prodIntFrom A u t) A := by
  obtain ⟨W, hWm, ⟨c, hc⟩, hW⟩ := exists_backward_solution hA t
  have hu : ∀ u, prodIntFrom A u t = W u := prodIntFrom_eq_of_backward hA hWm hc hW
  have h : (fun u => prodIntFrom A u t) = W := funext hu
  refine ⟨by rw [h]; exact hWm, ⟨c, fun u => by rw [hu u]; exact hc u⟩, fun u => ?_⟩
  rw [h, hu u]
  exact hW u

/-- **The backward equation** (Problem 3.10.6, p. 545):
`φ(A)(s, t] = 1 + ∫_{(s, t]} φ(A)(u, t] dA(u)`. -/
theorem prodIntFrom_backward (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    prodIntFrom A s t = 1 + stieltjesInt (Ioc s t) (fun u => prodIntFrom A u t) A :=
  (prodIntFrom_left_spec hA t).2.2 s

theorem measurable_prodIntFrom_left (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    Measurable fun u => prodIntFrom A u t :=
  (prodIntFrom_left_spec hA t).1

/-- `u ↦ φ(A)(u, t]` is of bounded variation. -/
theorem boundedVariationOn_prodIntFrom_left (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    BoundedVariationOn (fun u => prodIntFrom A u t) univ := by
  obtain ⟨hm, ⟨c, hc⟩, hW⟩ := prodIntFrom_left_spec hA t
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hf₂m : Measurable fun r => -((Iic t).indicator (fun u => prodIntFrom A u t) r) :=
    (hm.indicator measurableSet_Iic).neg
  exact boundedVariationOn_of_eq_const_add_stieltjesInt_Iic hA hf₂m
    (C₁ := c) (fun r => by
      rw [abs_neg]
      by_cases hr : r ∈ Iic t
      · rw [indicator_of_mem hr]; exact hc r
      · rw [indicator_of_notMem hr, abs_zero]; exact hc0)
    (eq_const_add_of_backward hm hc hW)

/-- **The backward equation, one-parameter form**:
`φ(A)(t) = 1 + ∫_{(−∞, t]} φ(A)(u, t] dA(u)`. -/
theorem prodInt_backward (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    prodInt A t = 1 + stieltjesInt (Iic t) (fun u => prodIntFrom A u t) A := by
  obtain ⟨hm, ⟨c, hc⟩, hW⟩ := prodIntFrom_left_spec hA t
  set K : ℝ → ℝ := fun u => prodIntFrom A u t with hK
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hP := prodInt_mem_regLInf hA
  have hFm := measurable_leftLim_of_mem_regLInf hP
  have hFb : ∀ x, |leftLim ⇑(prodInt A) x| ≤ ‖prodInt A‖ := abs_leftLim_le (abs_apply_le_norm _)
  have hf₂b : ∀ r, |-((Iic t).indicator K r)| ≤ c := fun r => by
    rw [abs_neg]
    by_cases hr : r ∈ Iic t
    · rw [indicator_of_mem hr]; exact hc r
    · rw [indicator_of_notMem hr, abs_zero]; exact hc0
  have hf₂m : Measurable fun r => -((Iic t).indicator K r) := (hm.indicator measurableSet_Iic).neg
  have hpr := mul_sub_eq_stieltjesInt_Iic hA hA hFm hFb hf₂m hf₂b
    (prodInt_apply hA) (eq_const_add_of_backward hm hc hW) t
  have h1 : stieltjesInt (Iic t) (fun x => leftLim ⇑(prodInt A) x * -((Iic t).indicator K x)) A =
      -stieltjesInt (Iic t) (fun x => K x * leftLim ⇑(prodInt A) x) A := by
    rw [stieltjesInt_congr_fun (g' := (-1 : ℝ) • fun x => K x * leftLim ⇑(prodInt A) x)
      fun x hx => by
        simp only [indicator_of_mem (show x ∈ Iic t from hx), Pi.smul_apply, smul_eq_mul]
        ring, stieltjesInt_smul]
    ring
  have hKt : K t = 1 := prodIntFrom_self hA t
  rw [h1, neg_add_cancel, hKt] at hpr
  linarith

/-- **The Duhamel equation** (Problem 3.10.7, p. 546): for `A₁`, `A₂` of bounded variation,
`φ(A₂)(s, t] − φ(A₁)(s, t] = ∫_{(s, t]} φ(A₁)(s, u) φ(A₂)(u, t] d(A₂ − A₁)(u)`, with
`φ(A₁)(s, u) = φ(A₁)(s, u−]`. -/
theorem prodIntFrom_sub_prodIntFrom {A₁ A₂ : LInf ℝ} (hA₁ : BoundedVariationOn (⇑A₁) univ)
    (hA₂ : BoundedVariationOn (⇑A₂) univ) (s t : ℝ) :
    prodIntFrom A₂ s t - prodIntFrom A₁ s t = stieltjesInt (Ioc s t)
      (fun u => leftLim ⇑(prodIntFrom A₁ s) u * prodIntFrom A₂ u t) (⇑A₂ - ⇑A₁) := by
  rcases le_or_gt t s with hts | hst
  · rw [prodIntFrom_of_le hA₁ hts, prodIntFrom_of_le hA₂ hts, Ioc_eq_empty (not_lt.2 hts),
      stieltjesInt_empty, sub_self]
  obtain ⟨hm, ⟨c, hc⟩, hW⟩ := prodIntFrom_left_spec hA₂ t
  set K : ℝ → ℝ := fun u => prodIntFrom A₂ u t with hK
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  set F := ⇑(prodIntFrom A₁ s) with hFdef
  have hQ := prodIntFrom_mem_regLInf hA₁ s
  have hFm : Measurable (leftLim F) := measurable_leftLim_of_mem_regLInf hQ
  have hFb : ∀ x, |leftLim F x| ≤ ‖prodIntFrom A₁ s‖ := abs_leftLim_le (abs_apply_le_norm _)
  have hf₁m : Measurable ((Ioi s).indicator (leftLim F)) := hFm.indicator measurableSet_Ioi
  have hf₁b : ∀ x, |(Ioi s).indicator (leftLim F) x| ≤ ‖prodIntFrom A₁ s‖ := fun x => by
    by_cases hx : x ∈ Ioi s
    · rw [indicator_of_mem hx]; exact hFb x
    · rw [indicator_of_notMem hx, abs_zero]; exact norm_nonneg _
  have hF : ∀ x, F x = 1 + stieltjesInt (Iic x) ((Ioi s).indicator (leftLim F)) A₁ := fun x => by
    rw [stieltjesInt_indicator_eq_inter measurableSet_Iic measurableSet_Ioi, Iic_inter_Ioi]
    exact prodIntFrom_apply hA₁ s x
  have hf₂b : ∀ r, |-((Iic t).indicator K r)| ≤ c := fun r => by
    rw [abs_neg]
    by_cases hr : r ∈ Iic t
    · rw [indicator_of_mem hr]; exact hc r
    · rw [indicator_of_notMem hr, abs_zero]; exact hc0
  have hf₂m : Measurable fun r => -((Iic t).indicator K r) := (hm.indicator measurableSet_Iic).neg
  have hpr := mul_sub_mul_eq_stieltjesInt_Ioc hA₁ hA₂ hf₁m hf₁b hf₂m hf₂b hF
    (eq_const_add_of_backward hm hc hW) hst.le
  set g : ℝ → ℝ := fun u => leftLim F u * K u with hg
  have h1 : stieltjesInt (Ioc s t) (fun x => leftLim F x * -((Iic t).indicator K x)) A₂ =
      -stieltjesInt (Ioc s t) g A₂ := by
    rw [stieltjesInt_congr_fun (g' := (-1 : ℝ) • g) fun x hx => by
      simp only [hg, indicator_of_mem (show x ∈ Iic t from hx.2), Pi.smul_apply, smul_eq_mul]
      ring, stieltjesInt_smul]
    ring
  have h2 : stieltjesInt (Ioc s t) (fun x => K x * (Ioi s).indicator (leftLim F) x) A₁ =
      stieltjesInt (Ioc s t) g A₁ :=
    stieltjesInt_congr_fun fun x hx => by
      simp only [hg, indicator_of_mem (show x ∈ Ioi s from hx.1)]
      ring
  rw [h1, h2] at hpr
  have hKt : K t = 1 := by simp only [hK]; exact prodIntFrom_self hA₂ t
  have hFs : F s = 1 := prodIntFrom_self hA₁ s
  rw [hKt, hFs] at hpr
  have hgm : Measurable g := hFm.mul hm
  have hgb : ∀ x, |g x| ≤ ‖prodIntFrom A₁ s‖ * c := fun x => by
    simp only [hg, abs_mul]
    exact mul_le_mul (hFb x) (hc x) (abs_nonneg _) (norm_nonneg _)
  have hsub : stieltjesInt (Ioc s t) g ⇑A₂ =
      stieltjesInt (Ioc s t) g (⇑A₂ - ⇑A₁) + stieltjesInt (Ioc s t) g ⇑A₁ := by
    rw [← stieltjesInt_add_integrator measurableSet_Ioc (boundedVariationOn_sub hA₂ hA₁) hA₁ hgm
      hgb, sub_add_cancel]
  have hKs : K s = prodIntFrom A₂ s t := rfl
  rw [hKs] at hpr
  linarith

/-- **The Duhamel equation, one-parameter form** (§3.10.5.5, p. 538): for `A₁`, `A₂` of bounded
variation, `φ(A₂)(t) − φ(A₁)(t) = ∫_{(−∞, t]} φ(A₁)(u−) φ(A₂)(u, t] d(A₂ − A₁)(u)`. -/
theorem prodInt_sub_prodInt {A₁ A₂ : LInf ℝ} (hA₁ : BoundedVariationOn (⇑A₁) univ)
    (hA₂ : BoundedVariationOn (⇑A₂) univ) (t : ℝ) :
    prodInt A₂ t - prodInt A₁ t = stieltjesInt (Iic t)
      (fun u => leftLim ⇑(prodInt A₁) u * prodIntFrom A₂ u t) (⇑A₂ - ⇑A₁) := by
  obtain ⟨hm, ⟨c, hc⟩, hW⟩ := prodIntFrom_left_spec hA₂ t
  set K : ℝ → ℝ := fun u => prodIntFrom A₂ u t with hK
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hP := prodInt_mem_regLInf hA₁
  have hFm := measurable_leftLim_of_mem_regLInf hP
  have hFb : ∀ x, |leftLim ⇑(prodInt A₁) x| ≤ ‖prodInt A₁‖ :=
    abs_leftLim_le (abs_apply_le_norm _)
  have hf₂b : ∀ r, |-((Iic t).indicator K r)| ≤ c := fun r => by
    rw [abs_neg]
    by_cases hr : r ∈ Iic t
    · rw [indicator_of_mem hr]; exact hc r
    · rw [indicator_of_notMem hr, abs_zero]; exact hc0
  have hf₂m : Measurable fun r => -((Iic t).indicator K r) := (hm.indicator measurableSet_Iic).neg
  have hpr := mul_sub_eq_stieltjesInt_Iic hA₁ hA₂ hFm hFb hf₂m hf₂b (prodInt_apply hA₁)
    (eq_const_add_of_backward hm hc hW) t
  set g : ℝ → ℝ := fun u => leftLim ⇑(prodInt A₁) u * K u with hg
  have h1 : stieltjesInt (Iic t) (fun x => leftLim ⇑(prodInt A₁) x * -((Iic t).indicator K x))
      A₂ = -stieltjesInt (Iic t) g A₂ := by
    rw [stieltjesInt_congr_fun (g' := (-1 : ℝ) • g) fun x hx => by
      simp only [hg, indicator_of_mem (show x ∈ Iic t from hx), Pi.smul_apply, smul_eq_mul]
      ring, stieltjesInt_smul]
    ring
  have h2 : stieltjesInt (Iic t) (fun x => K x * leftLim ⇑(prodInt A₁) x) A₁ =
      stieltjesInt (Iic t) g A₁ :=
    stieltjesInt_congr_fun fun x _ => by simp only [hg]; ring
  rw [h1, h2] at hpr
  have hKt : K t = 1 := by simp only [hK]; exact prodIntFrom_self hA₂ t
  have hc₂ : 1 + stieltjesInt (Iic t) K A₂ = prodInt A₂ t := (prodInt_backward hA₂ t).symm
  rw [hKt, hc₂] at hpr
  have hgm : Measurable g := hFm.mul hm
  have hgb : ∀ x, |g x| ≤ ‖prodInt A₁‖ * c := fun x => by
    simp only [hg, abs_mul]
    exact mul_le_mul (hFb x) (hc x) (abs_nonneg _) (norm_nonneg _)
  have hsub : stieltjesInt (Iic t) g ⇑A₂ =
      stieltjesInt (Iic t) g (⇑A₂ - ⇑A₁) + stieltjesInt (Iic t) g ⇑A₁ := by
    rw [← stieltjesInt_add_integrator measurableSet_Iic (boundedVariationOn_sub hA₂ hA₁) hA₁ hgm
      hgb, sub_add_cancel]
  linarith

end Backward

section Peano

/-- **The terms of the Peano series** of the product integral (Problem 3.10.5, p. 545):
`T₀ = 1` and `T_{n+1}(t) = ∫_{(−∞, t]} T_n(u−) dA(u)`, the iterated integral
`∫⋯∫_{t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ)` written recursively in its last variable. For the cut
integrator `cutLeft A s` these are the iterated integrals over `s < t₁ < ⋯ < tₙ ≤ t`
(`peanoTerm_cutLeft_succ_apply`). -/
noncomputable def peanoTerm (A : LInf ℝ) : ℕ → LInf ℝ
  | 0 => oneLInf
  | n + 1 => volterraLInf (⇑A) (peanoTerm A n)

variable {A : LInf ℝ}

theorem peanoTerm_zero_apply (t : ℝ) : peanoTerm A 0 t = 1 := by
  simp [peanoTerm, coe_oneLInf]

theorem peanoTerm_succ_apply (n : ℕ) (t : ℝ) :
    peanoTerm A (n + 1) t = stieltjesInt (Iic t) (leftLim ⇑(peanoTerm A n)) A := by
  simp only [peanoTerm, coe_volterraLInf]
  rfl

theorem peanoTerm_mem_regLInf (hA : BoundedVariationOn (⇑A) univ) :
    ∀ n, peanoTerm A n ∈ regLInf
  | 0 => oneLInf_mem_regLInf
  | n + 1 => volterraLInf_mem_regLInf hA (peanoTerm_mem_regLInf hA n)

/-- **The simplex bound for the Peano terms**: `|T_n(t)| ≤ |dA|(−∞, t]^n / n!`. -/
theorem abs_peanoTerm_le (hA : BoundedVariationOn (⇑A) univ) (n : ℕ) (t : ℝ) :
    |peanoTerm A n t| ≤ hA.vectorMeasure.variation.real (Iic t) ^ n / n ! := by
  induction n generalizing t with
  | zero => simp [peanoTerm, coe_oneLInf]
  | succ n ih =>
    have h := abs_volterraInt_le_pow hA (peanoTerm_mem_regLInf hA n) zero_le_one (k := n)
      (fun s => by rw [one_mul]; exact ih s) t
    rw [one_mul] at h
    simp only [peanoTerm, coe_volterraLInf]
    exact h

theorem volterraLInf_add {D : ℝ → ℝ} {Y Y' : LInf ℝ} (hY : Y ∈ regLInf) (hY' : Y' ∈ regLInf) :
    volterraLInf D (Y + Y') = volterraLInf D Y + volterraLInf D Y' :=
  lp.ext (funext fun t => by
    simp only [FunLike.coe_add, Pi.add_apply, coe_volterraLInf]
    exact volterraInt_add hY hY' t)

theorem volterraLInf_zero (D : ℝ → ℝ) : volterraLInf D 0 = 0 := by
  have h := volterraInt_smul (D := D) oneLInf_mem_regLInf 0
  refine lp.ext (funext fun t => ?_)
  rw [coe_volterraLInf, FunLike.coe_zero, Pi.zero_apply]
  have := h t
  rw [zero_smul, zero_mul] at this
  exact this

/-- The Picard iterates from `0` are the partial sums of the Peano series. -/
theorem iterate_volterraStep_eq_sum (hA : BoundedVariationOn (⇑A) univ) (k : ℕ) :
    (volterraStep (⇑A) oneLInf)^[k] 0 = ∑ n ∈ Finset.range k, peanoTerm A n := by
  have hsum : ∀ m : ℕ, volterraLInf (⇑A) (∑ n ∈ Finset.range m, peanoTerm A n) =
      ∑ n ∈ Finset.range m, peanoTerm A (n + 1) := by
    intro m
    induction m with
    | zero => simp [volterraLInf_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, volterraLInf_add (regLInf.sum_mem fun n _ =>
        peanoTerm_mem_regLInf hA n) (peanoTerm_mem_regLInf hA m), ih, Finset.sum_range_succ]
      rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, volterraStep, hsum, Finset.sum_range_succ', add_comm]
    rfl

/-- **The Peano series** (Problem 3.10.5, p. 545): `φ(A)(t) = Σ_{n ≥ 0} T_n(t)`, with
`T_n(t) = ∫⋯∫_{t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ)` (`peanoTerm`). -/
theorem hasSum_peanoTerm (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    HasSum (fun n => peanoTerm A n t) (prodInt A t) := by
  have := isFiniteMeasure_variation hA
  set V := (eVariationOn (⇑A) univ).toReal with hV
  have hx : hA.vectorMeasure.variation.real (Iic t) ≤ V := measureReal_variation_le hA _
  have hx0 : 0 ≤ hA.vectorMeasure.variation.real (Iic t) := measureReal_nonneg
  have hsum : Summable fun n => peanoTerm A n t := by
    refine (Real.summable_pow_div_factorial V).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs]
    exact (abs_peanoTerm_le hA n t).trans (by gcongr)
  refine (hsum.hasSum_iff_tendsto_nat).2 ?_
  have hfix := (volterraSol_spec hA oneLInf_mem_regLInf).2
  have hcoe : ∀ k : ℕ, (⇑(∑ n ∈ Finset.range k, peanoTerm A n) : ℝ → ℝ) t =
      ∑ n ∈ Finset.range k, peanoTerm A n t := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, FunLike.coe_add, Pi.add_apply, ih,
        Finset.sum_range_succ]
  have hbd : ∀ k : ℕ, |prodInt A t - ∑ n ∈ Finset.range k, peanoTerm A n t| ≤
      ‖prodInt A‖ * V ^ k / k ! := fun k => by
    have h := norm_iterate_volterraStep_sub_le hA oneLInf_mem_regLInf
      (prodInt_mem_regLInf hA) regLInf.zero_mem k
    rw [show prodInt A = volterraSol A oneLInf from rfl, iterate_fixed hfix, sub_zero,
      iterate_volterraStep_eq_sum hA k] at h
    refine le_trans ?_ h
    have := abs_apply_le_norm (volterraSol A oneLInf - ∑ n ∈ Finset.range k, peanoTerm A n) t
    rw [FunLike.coe_sub, Pi.sub_apply, hcoe k] at this
    exact this
  have hlim : Tendsto (fun k : ℕ => ‖prodInt A‖ * V ^ k / k !) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop V).const_mul ‖prodInt A‖
    simpa [mul_div_assoc] using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => ?_) hlim)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hbd k

/-- `|φ(A)(t)| ≤ exp |dA|(−∞, t]`. -/
theorem abs_prodInt_le_exp (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    |prodInt A t| ≤ Real.exp (hA.vectorMeasure.variation.real (Iic t)) := by
  have he := NormedSpace.expSeries_div_hasSum_exp (hA.vectorMeasure.variation.real (Iic t))
  rw [← Real.exp_eq_exp_ℝ] at he
  rw [← Real.norm_eq_abs]
  exact (hasSum_peanoTerm hA t).norm_le_of_bounded he fun n => by
    rw [Real.norm_eq_abs]; exact abs_peanoTerm_le hA n t

/-- The Peano terms of the cut integrator are the iterated integrals over `(s, t]`:
`T_{n+1}(t) = ∫_{(s, t]} T_n(u−) dA(u)`. -/
theorem peanoTerm_cutLeft_succ_apply (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) (n : ℕ)
    (t : ℝ) : peanoTerm (cutLeft A s) (n + 1) t =
      stieltjesInt (Ioc s t) (leftLim ⇑(peanoTerm (cutLeft A s) n)) A := by
  rw [peanoTerm_succ_apply, stieltjesInt_cutLeft hA s _ measurableSet_Iic, Iic_inter_Ioi]

theorem abs_peanoTerm_cutLeft_le (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) (n : ℕ) (t : ℝ) :
    |peanoTerm (cutLeft A s) n t| ≤ hA.vectorMeasure.variation.real (Ioc s t) ^ n / n ! := by
  have h := abs_peanoTerm_le (boundedVariationOn_cutLeft hA s) n t
  rwa [measureReal_variation_cutLeft hA _ measurableSet_Iic, Iic_inter_Ioi] at h

/-- **The Peano series for the two-parameter product integral**:
`φ(A)(s, t] = Σ_{n ≥ 0} ∫⋯∫_{s < t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ)`. -/
theorem hasSum_peanoTerm_cutLeft (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    HasSum (fun n => peanoTerm (cutLeft A s) n t) (prodIntFrom A s t) :=
  hasSum_peanoTerm (boundedVariationOn_cutLeft hA s) t

/-- `|φ(A)(s, t]| ≤ exp |dA|(s, t]`. -/
theorem abs_prodIntFrom_le_exp (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    |prodIntFrom A s t| ≤ Real.exp (hA.vectorMeasure.variation.real (Ioc s t)) := by
  have h := abs_prodInt_le_exp (boundedVariationOn_cutLeft hA s) t
  rwa [measureReal_variation_cutLeft hA _ measurableSet_Iic, Iic_inter_Ioi] at h

end Peano

section DuhamelByParts

/-- Integration by parts over `(a, b]` for two functions of bounded variation:
`∫_{(a, b]} f(x+) dg(x) = f(b+) g(b+) − f(a+) g(a+) − ∫_{(a, b]} g(x−) df(x)`. -/
theorem stieltjesInt_Ioc_rightLim_eq_sub {f g : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) {a b : ℝ} (hab : a ≤ b) :
    stieltjesInt (Ioc a b) (rightLim f) g = rightLim f b * rightLim g b -
      rightLim f a * rightLim g a - stieltjesInt (Ioc a b) (leftLim g) f := by
  rw [stieltjesInt_of_bv hg, stieltjesInt_of_bv hf,
    hf.setIntegral_Ioc_rightLim_smul_vectorMeasure_eq_sub hg hab, lsmul_flip_real]
  simp only [smul_eq_mul]

/-- **Integration by parts for the Duhamel equation** (Problem 3.10.8, p. 546): for `A`, `B`, `h`
of bounded variation and `s ≤ t`,
`∫_{(s, t]} φ(B)(s, u) φ(A)(u, t] dh(u) = (h(t) − h(s)) + ∫_{(s, t]} φ(B)(s, v) (h(t) − h(v)) dB(v)
+ ∫_{(s, t]} (h(r−) − h(s)) φ(A)(r, t] dA(r)
+ ∫_{(s, t]} φ(B)(s, v) [∫_{(v, t]} (h(r−) − h(v)) φ(A)(r, t] dA(r)] dB(v)`,
with `φ(B)(s, v) = φ(B)(s, v−]` and `h` replaced by its right-continuous version `h(·+)` where
the book writes `h(·)` (the Stieltjes measure of `h` is that of `h(·+)`). -/
theorem stieltjesInt_prodIntFrom_mul_prodIntFrom_eq {A B : LInf ℝ}
    (hA : BoundedVariationOn (⇑A) univ) (hB : BoundedVariationOn (⇑B) univ) {h : ℝ → ℝ}
    (hh : BoundedVariationOn h univ) {s t : ℝ} (hst : s ≤ t) :
    stieltjesInt (Ioc s t) (fun u => leftLim ⇑(prodIntFrom B s) u * prodIntFrom A u t) h =
      (rightLim h t - rightLim h s) +
      stieltjesInt (Ioc s t)
        (fun v => leftLim ⇑(prodIntFrom B s) v * (rightLim h t - rightLim h v)) B +
      stieltjesInt (Ioc s t) (fun r => (leftLim h r - rightLim h s) * prodIntFrom A r t) A +
      stieltjesInt (Ioc s t) (fun v => leftLim ⇑(prodIntFrom B s) v *
        stieltjesInt (Ioc v t) (fun r => (leftLim h r - rightLim h v) * prodIntFrom A r t) A)
        B := by
  obtain ⟨hKm, ⟨cK, hKc⟩, hKW⟩ := prodIntFrom_left_spec hA t
  set K : ℝ → ℝ := fun u => prodIntFrom A u t with hK
  have hcK : 0 ≤ cK := (abs_nonneg _).trans (hKc 0)
  have hKbv : BoundedVariationOn K univ := boundedVariationOn_prodIntFrom_left hA t
  have hk₂b : ∀ r, |-((Iic t).indicator K r)| ≤ cK := fun r => by
    rw [abs_neg]
    by_cases hr : r ∈ Iic t
    · rw [indicator_of_mem hr]; exact hKc r
    · rw [indicator_of_notMem hr, abs_zero]; exact hcK
  have hKrep := eq_const_add_of_backward hKm hKc hKW
  have hk₂m : Measurable fun r => -((Iic t).indicator K r) := (hKm.indicator measurableSet_Iic).neg
  have hKr : rightLim K = K := funext (rightLim_eq_of_eq_const_add_stieltjesInt_Iic hA
    hk₂m hk₂b hKrep)
  -- data on `h`
  have hlm : Measurable (leftLim h) := hh.leftLim.measurable
  have hrm : Measurable (rightLim h) := hh.rightLim.measurable
  set Ch := |h 0| + (eVariationOn h univ).toReal with hCh
  have hhb : ∀ x, |h x| ≤ Ch := abs_le_of_boundedVariationOn hh
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hhb 0)
  have hlb : ∀ x, |leftLim h x| ≤ Ch := abs_leftLim_le hhb
  have hrb : ∀ x, |rightLim h x| ≤ Ch := fun x =>
    (BoundedVariationOn.isRegulated hh).abs_sideLim_le hhb true x
  -- the inner integrals as functions of the lower limit
  set I₁ : ℝ → ℝ := fun v => stieltjesInt (Ioc v t) (fun r => leftLim h r * K r) A with hI₁
  set I₂ : ℝ → ℝ := fun v => stieltjesInt (Ioc v t) K A with hI₂
  have hlKm : Measurable fun r => leftLim h r * K r := hlm.mul hKm
  have hlKb : ∀ r, |leftLim h r * K r| ≤ Ch * cK := fun r => by
    rw [abs_mul]; exact mul_le_mul (hlb r) (hKc r) (abs_nonneg _) hCh0
  have hN : ∀ v, stieltjesInt (Ioc v t) (fun r => (leftLim h r - rightLim h v) * K r) A =
      I₁ v - rightLim h v * I₂ v := fun v => by
    have e : (fun r => (leftLim h r - rightLim h v) * K r) =
        (fun r => leftLim h r * K r) - (rightLim h v) • K := by
      funext r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, stieltjesInt_sub measurableSet_Ioc hlKm (hKm.const_smul _) hlKb
      (d := |rightLim h v| * cK) (fun r => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hKc r) (abs_nonneg _)), stieltjesInt_smul]
  -- Step 1: `∫_{(v, t]} φ(A)(u, t] dh(u)` by parts
  have hM : ∀ v, v ≤ t → stieltjesInt (Ioc v t) K h =
      (rightLim h t - rightLim h v) + (I₁ v - rightLim h v * I₂ v) := by
    intro v hvt
    have ibp := stieltjesInt_Ioc_rightLim_eq_sub hKbv hh hvt
    rw [hKr] at ibp
    have hdK : stieltjesInt (Ioc v t) (leftLim h) K =
        stieltjesInt (Ioc v t) (fun r => leftLim h r * -((Iic t).indicator K r)) A :=
      stieltjesInt_eq_of_eq_const_add_stieltjesInt_Iic hA hk₂m hk₂b hKrep hlm hlb
        measurableSet_Ioc
    have h1 : stieltjesInt (Ioc v t) (fun r => leftLim h r * -((Iic t).indicator K r)) A =
        -I₁ v := by
      rw [stieltjesInt_congr_fun (g' := (-1 : ℝ) • fun r => leftLim h r * K r) fun r hr => by
        simp only [indicator_of_mem (show r ∈ Iic t from hr.2), Pi.smul_apply, smul_eq_mul]
        ring, stieltjesInt_smul]
      simp only [hI₁]
      ring
    have hKt : K t = 1 := prodIntFrom_self hA t
    have hKv : K v = 1 + I₂ v := hKW v
    rw [ibp, hdK, h1, hKt, hKv]
    ring
  -- Step 2: the outer integration by parts
  set F := ⇑(prodIntFrom B s) with hFdef
  have hQ := prodIntFrom_mem_regLInf hB s
  have hFm : Measurable (leftLim F) := measurable_leftLim_of_mem_regLInf hQ
  have hFb : ∀ x, |leftLim F x| ≤ ‖prodIntFrom B s‖ := abs_leftLim_le (abs_apply_le_norm _)
  have hf₁m : Measurable ((Ioi s).indicator (leftLim F)) := hFm.indicator measurableSet_Ioi
  have hf₁b : ∀ x, |(Ioi s).indicator (leftLim F) x| ≤ ‖prodIntFrom B s‖ := fun x => by
    by_cases hx : x ∈ Ioi s
    · rw [indicator_of_mem hx]; exact hFb x
    · rw [indicator_of_notMem hx, abs_zero]; exact norm_nonneg _
  have hF : ∀ x, F x = 1 + stieltjesInt (Iic x) ((Ioi s).indicator (leftLim F)) B := fun x => by
    rw [stieltjesInt_indicator_eq_inter measurableSet_Iic measurableSet_Ioi, Iic_inter_Ioi]
    exact prodIntFrom_apply hB s x
  have hf₂m : Measurable ((Ioi s).indicator K) := hKm.indicator measurableSet_Ioi
  have hf₂b : ∀ x, |(Ioi s).indicator K x| ≤ cK := fun x => by
    by_cases hx : x ∈ Ioi s
    · rw [indicator_of_mem hx]; exact hKc x
    · rw [indicator_of_notMem hx, abs_zero]; exact hcK
  set L : ℝ → ℝ := fun x => 0 + stieltjesInt (Iic x) ((Ioi s).indicator K) h with hLdef
  have hL : ∀ x, L x = 0 + stieltjesInt (Iic x) ((Ioi s).indicator K) h := fun x => rfl
  have hpr := mul_sub_mul_eq_stieltjesInt_Ioc hB hh hf₁m hf₁b hf₂m hf₂b hF hL hst
  have hLx : ∀ x, L x = stieltjesInt (Ioc s x) K h := fun x => by
    rw [hL, zero_add, stieltjesInt_indicator_eq_inter measurableSet_Iic measurableSet_Ioi,
      Iic_inter_Ioi]
  have hLs : L s = 0 := by rw [hLx, Ioc_self, stieltjesInt_empty]
  have hFs : F s = 1 := prodIntFrom_self hB s
  have hLHS : stieltjesInt (Ioc s t) (fun x => leftLim F x * (Ioi s).indicator K x) h =
      stieltjesInt (Ioc s t) (fun u => leftLim F u * K u) h :=
    stieltjesInt_congr_fun fun x hx => by
      simp only [indicator_of_mem (show x ∈ Ioi s from hx.1)]
  have hLf₁ : stieltjesInt (Ioc s t) (fun x => L x * (Ioi s).indicator (leftLim F) x) B =
      stieltjesInt (Ioc s t) (fun v => L v * leftLim F v) B :=
    stieltjesInt_congr_fun fun x hx => by
      simp only [indicator_of_mem (show x ∈ Ioi s from hx.1)]
  have hLdiff : ∀ v, s ≤ v → v ≤ t → L t - L v = stieltjesInt (Ioc v t) K h := by
    intro v hsv hvt
    have hd : Disjoint (Ioc s v) (Ioc v t) :=
      disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)
    rw [hLx, hLx, ← Ioc_union_Ioc_eq_Ioc hsv hvt,
      stieltjesInt_union hd measurableSet_Ioc measurableSet_Ioc hKm hKc]
    ring
  have hFt : F t = 1 + stieltjesInt (Ioc s t) (leftLim F) B := prodIntFrom_apply hB s t
  have hLbv := boundedVariationOn_of_eq_const_add_stieltjesInt_Iic hh hf₂m hf₂b hL
  have hLb := abs_le_of_eq_const_add_stieltjesInt_Iic hf₂b hL
  have hcomb : stieltjesInt (Ioc s t) (fun v => (L t - L v) * leftLim F v) B =
      L t * stieltjesInt (Ioc s t) (leftLim F) B -
        stieltjesInt (Ioc s t) (fun v => L v * leftLim F v) B := by
    have e : (fun v => (L t - L v) * leftLim F v) =
        (L t) • leftLim F - fun v => L v * leftLim F v := by
      funext v; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hLFm : Measurable fun v => L v * leftLim F v := hLbv.measurable.mul hFm
    rw [e, stieltjesInt_sub measurableSet_Ioc (hFm.const_smul _) hLFm
      (c := |L t| * ‖prodIntFrom B s‖) (fun v => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hFb v) (abs_nonneg _))
      (d := (|0| + cK * (eVariationOn h univ).toReal) * ‖prodIntFrom B s‖) (fun v => by
        rw [abs_mul]
        exact mul_le_mul (hLb v) (hFb v) (abs_nonneg _) ((abs_nonneg _).trans (hLb v))),
      stieltjesInt_smul]
  have e1 : stieltjesInt (Ioc s t) (fun v => (L t - L v) * leftLim F v) B =
      stieltjesInt (Ioc s t) (fun v => leftLim F v * stieltjesInt (Ioc v t) K h) B :=
    stieltjesInt_congr_fun fun v hv => by
      rw [hLdiff v hv.1.le hv.2]
      ring
  have hLt : L t = stieltjesInt (Ioc s t) K h := by rw [hLx]
  rw [hLs, hFs, hLHS, hLf₁, hFt] at hpr
  have hstep : stieltjesInt (Ioc s t) (fun u => leftLim F u * K u) h =
      stieltjesInt (Ioc s t) K h +
        stieltjesInt (Ioc s t) (fun v => leftLim F v * stieltjesInt (Ioc v t) K h) B := by
    linear_combination (-1 : ℝ) * hpr - hcomb + e1 + hLt
  -- Step 3: substitute and split
  have hI₁m : Measurable I₁ := measurable_stieltjesInt_Ioc_left hA hlKm hlKb t
  have hI₂m : Measurable I₂ := measurable_stieltjesInt_Ioc_left hA hKm hKc t
  have hI₁b : ∀ v, |I₁ v| ≤ Ch * cK * (eVariationOn (⇑A) univ).toReal := fun v =>
    abs_stieltjesInt_le _ hlKb
  have hI₂b : ∀ v, |I₂ v| ≤ cK * (eVariationOn (⇑A) univ).toReal := fun v =>
    abs_stieltjesInt_le _ hKc
  have hsplit : stieltjesInt (Ioc s t) (fun v => leftLim F v * stieltjesInt (Ioc v t) K h) B =
      stieltjesInt (Ioc s t) (fun v => leftLim F v * (rightLim h t - rightLim h v)) B +
        stieltjesInt (Ioc s t) (fun v => leftLim F v * (I₁ v - rightLim h v * I₂ v)) B := by
    rw [stieltjesInt_congr_fun (g' := (fun v => leftLim F v * (rightLim h t - rightLim h v)) +
      fun v => leftLim F v * (I₁ v - rightLim h v * I₂ v)) fun v hv => by
        simp only [Pi.add_apply]
        rw [hM v hv.2]
        ring]
    refine stieltjesInt_add measurableSet_Ioc (hFm.mul (measurable_const.sub hrm))
      (hFm.mul (hI₁m.sub (hrm.mul hI₂m))) (c := ‖prodIntFrom B s‖ * (Ch + Ch))
      (d := ‖prodIntFrom B s‖ * (Ch * cK * (eVariationOn (⇑A) univ).toReal +
        Ch * (cK * (eVariationOn (⇑A) univ).toReal))) (fun v => ?_) (fun v => ?_)
    · rw [abs_mul]
      exact mul_le_mul (hFb v) ((abs_sub _ _).trans (add_le_add (hrb t) (hrb v)))
        (abs_nonneg _) (norm_nonneg _)
    · rw [abs_mul]
      refine mul_le_mul (hFb v) ((abs_sub _ _).trans (add_le_add (hI₁b v) ?_)) (abs_nonneg _)
        (norm_nonneg _)
      rw [abs_mul]
      exact mul_le_mul (hrb v) (hI₂b v) (abs_nonneg _) hCh0
  have hlast : stieltjesInt (Ioc s t) (fun v => leftLim F v * (I₁ v - rightLim h v * I₂ v)) B =
      stieltjesInt (Ioc s t) (fun v => leftLim F v *
        stieltjesInt (Ioc v t) (fun r => (leftLim h r - rightLim h v) * K r) A) B :=
    stieltjesInt_congr_fun fun v _ => by rw [hN v]
  have hthird : stieltjesInt (Ioc s t) (fun r => (leftLim h r - rightLim h s) * K r) A =
      I₁ s - rightLim h s * I₂ s := hN s
  rw [hstep, hM s hst, hsplit, hlast, ← hthird]
  ring

end DuhamelByParts

section Lipschitz

variable {A : LInf ℝ}

/-- `φ(A)(s, t] → φ(A)(t)` as `s → −∞`. -/
theorem tendsto_prodIntFrom_atBot (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    Tendsto (fun s => prodIntFrom A s t) atBot (𝓝 (prodInt A t)) := by
  set V := (eVariationOn (⇑A) univ).toReal with hV
  have h1 : Tendsto (fun s => prodInt A s) atBot (𝓝 1) :=
    tendsto_atBot_of_eq_const_add_stieltjesInt_Iic hA (abs_leftLim_le (abs_apply_le_norm _))
      (prodInt_apply hA)
  have h2 : Tendsto (fun s => Real.exp V * |1 - prodInt A s|) atBot (𝓝 0) := by
    have := ((h1.const_sub 1).abs).const_mul (Real.exp V)
    simpa using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2)
  filter_upwards [eventually_le_atBot t] with s hst
  rw [Real.norm_eq_abs, prodInt_eq_mul_prodIntFrom hA hst]
  have hE : |prodIntFrom A s t| ≤ Real.exp V :=
    (abs_prodIntFrom_le_exp hA s t).trans (Real.exp_le_exp.2 (measureReal_variation_le hA _))
  calc |prodIntFrom A s t - prodInt A s * prodIntFrom A s t|
      = |prodIntFrom A s t| * |1 - prodInt A s| := by rw [← abs_mul]; congr 1; ring
    _ ≤ Real.exp V * |1 - prodInt A s| := mul_le_mul_of_nonneg_right hE (abs_nonneg _)

/-- **Uniform Lipschitz continuity of the two-parameter product integral** on `BV_M` (the claim
following the Duhamel equation, p. 538): for `A₁`, `A₂` of total variation at most `M`,
`|φ(A₂)(s, t] − φ(A₁)(s, t]| ≤ 2 (1 + e^M M)² ‖A₂ − A₁‖_∞` (Duhamel equation and Problem
3.10.8). -/
theorem abs_prodIntFrom_sub_prodIntFrom_le {A₁ A₂ : LInf ℝ}
    (hA₁ : BoundedVariationOn (⇑A₁) univ) (hA₂ : BoundedVariationOn (⇑A₂) univ) {M : ℝ}
    (hM₁ : (eVariationOn (⇑A₁) univ).toReal ≤ M) (hM₂ : (eVariationOn (⇑A₂) univ).toReal ≤ M)
    (s t : ℝ) :
    |prodIntFrom A₂ s t - prodIntFrom A₁ s t| ≤ 2 * (1 + Real.exp M * M) ^ 2 * ‖A₂ - A₁‖ := by
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg.trans hM₁
  have hH0 : 0 ≤ ‖A₂ - A₁‖ := norm_nonneg _
  rcases le_or_gt t s with hts | hst
  · rw [prodIntFrom_of_le hA₁ hts, prodIntFrom_of_le hA₂ hts, sub_self, abs_zero]
    positivity
  set H := ‖A₂ - A₁‖ with hHdef
  set E := Real.exp M with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos M).le
  set h : ℝ → ℝ := ⇑A₂ - ⇑A₁ with hhdef
  have hh : BoundedVariationOn h univ := boundedVariationOn_sub hA₂ hA₁
  have hhb : ∀ x, |h x| ≤ H := fun x => by
    have := abs_apply_le_norm (A₂ - A₁) x
    rwa [FunLike.coe_sub] at this
  have hlb : ∀ x, |leftLim h x| ≤ H := abs_leftLim_le hhb
  have hrb : ∀ x, |rightLim h x| ≤ H := fun x =>
    (BoundedVariationOn.isRegulated hh).abs_sideLim_le hhb true x
  have hE1 : ∀ u x, |prodIntFrom A₁ u x| ≤ E := fun u x =>
    (abs_prodIntFrom_le_exp hA₁ u x).trans
      (Real.exp_le_exp.2 ((measureReal_variation_le hA₁ _).trans hM₁))
  have hE2 : ∀ u x, |prodIntFrom A₂ u x| ≤ E := fun u x =>
    (abs_prodIntFrom_le_exp hA₂ u x).trans
      (Real.exp_le_exp.2 ((measureReal_variation_le hA₂ _).trans hM₂))
  have hP : ∀ v, |leftLim ⇑(prodIntFrom A₁ s) v| ≤ E := abs_leftLim_le (hE1 s)
  rw [prodIntFrom_sub_prodIntFrom hA₁ hA₂ s t,
    stieltjesInt_prodIntFrom_mul_prodIntFrom_eq hA₂ hA₁ hh hst.le]
  have hd : ∀ x y, |rightLim h x - rightLim h y| ≤ 2 * H := fun x y =>
    (abs_sub _ _).trans (by linarith [hrb x, hrb y])
  have hd' : ∀ x y, |leftLim h x - rightLim h y| ≤ 2 * H := fun x y =>
    (abs_sub _ _).trans (by linarith [hlb x, hrb y])
  have t2 : |stieltjesInt (Ioc s t)
      (fun v => leftLim ⇑(prodIntFrom A₁ s) v * (rightLim h t - rightLim h v)) A₁| ≤
      E * (2 * H) * M := by
    refine (abs_stieltjesInt_le _ (c := E * (2 * H)) fun v => ?_).trans
      (mul_le_mul_of_nonneg_left hM₁ (by positivity))
    rw [abs_mul]
    exact mul_le_mul (hP v) (hd t v) (abs_nonneg _) hE0
  have hin : ∀ v, |stieltjesInt (Ioc v t)
      (fun r => (leftLim h r - rightLim h v) * prodIntFrom A₂ r t) A₂| ≤ 2 * H * E * M := by
    intro v
    refine (abs_stieltjesInt_le _ (c := 2 * H * E) fun r => ?_).trans
      (mul_le_mul_of_nonneg_left hM₂ (by positivity))
    rw [abs_mul]
    exact mul_le_mul (hd' r v) (hE2 r t) (abs_nonneg _) (by positivity)
  have t3 : |stieltjesInt (Ioc s t)
      (fun r => (leftLim h r - rightLim h s) * prodIntFrom A₂ r t) A₂| ≤ 2 * H * E * M :=
    hin s
  have t4 : |stieltjesInt (Ioc s t) (fun v => leftLim ⇑(prodIntFrom A₁ s) v *
      stieltjesInt (Ioc v t) (fun r => (leftLim h r - rightLim h v) * prodIntFrom A₂ r t) A₂)
      A₁| ≤ E * (2 * H * E * M) * M := by
    refine (abs_stieltjesInt_le _ (c := E * (2 * H * E * M)) fun v => ?_).trans
      (mul_le_mul_of_nonneg_left hM₁ (by positivity))
    rw [abs_mul]
    exact mul_le_mul (hP v) (hin v) (abs_nonneg _) hE0
  have e : 2 * (1 + E * M) ^ 2 * H =
      2 * H + E * (2 * H) * M + 2 * H * E * M + E * (2 * H * E * M) * M := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hd t s) t2)) t3)) t4)

/-- **Uniform Lipschitz continuity of the product integral** on `BV_M` (p. 538):
`|φ(A₂)(t) − φ(A₁)(t)| ≤ 2 (1 + e^M M)² ‖A₂ − A₁‖_∞` for every `t`, for `A₁`, `A₂` of total
variation at most `M` (an explicit constant for `exists_norm_prodInt_sub_le`). -/
theorem abs_prodInt_sub_prodInt_le {A₁ A₂ : LInf ℝ} (hA₁ : BoundedVariationOn (⇑A₁) univ)
    (hA₂ : BoundedVariationOn (⇑A₂) univ) {M : ℝ}
    (hM₁ : (eVariationOn (⇑A₁) univ).toReal ≤ M) (hM₂ : (eVariationOn (⇑A₂) univ).toReal ≤ M)
    (t : ℝ) : |prodInt A₂ t - prodInt A₁ t| ≤ 2 * (1 + Real.exp M * M) ^ 2 * ‖A₂ - A₁‖ :=
  le_of_tendsto ((tendsto_prodIntFrom_atBot hA₂ t).sub (tendsto_prodIntFrom_atBot hA₁ t)).abs
    (Eventually.of_forall fun s => abs_prodIntFrom_sub_prodIntFrom_le hA₁ hA₂ hM₁ hM₂ s t)

end Lipschitz

section DerivativeRepresentation

variable {A : LInf ℝ}

/-- **The derivative of the product integral as a kernel integral** (Lemma 3.10.32, p. 539): for
a direction `α` of bounded variation,
`φ'_A(α)(t) = ∫_{(−∞, t]} φ(A)(u−) φ(A)(u, t] dα(u)` (the book's `∫_{(0, t]} φ(A)(0, u) φ(A)(u, t]
dα(u)`), where `φ'_A(α)` is the solution of the linearized Volterra equation
(`prodIntDeriv`, `Statistics/ProductIntegralMap.lean`). -/
theorem prodIntDeriv_eq_stieltjesInt (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : BoundedVariationOn (⇑α) univ) (t : ℝ) :
    prodIntDeriv A α t =
      stieltjesInt (Iic t) (fun u => leftLim ⇑(prodInt A) u * prodIntFrom A u t) α := by
  have hαr : α ∈ regLInf := BoundedVariationOn.isRegulated hα
  set Y := prodIntDeriv A α with hYdef
  have hY := prodIntDeriv_mem_regLInf hA hαr
  have hYm := measurable_leftLim_of_mem_regLInf hY
  have hYb : ∀ x, |leftLim ⇑Y x| ≤ ‖Y‖ := abs_leftLim_le (abs_apply_le_norm _)
  have hP := prodInt_mem_regLInf hA
  have hPm := measurable_leftLim_of_mem_regLInf hP
  have hPb : ∀ x, |leftLim ⇑(prodInt A) x| ≤ ‖prodInt A‖ := abs_leftLim_le (abs_apply_le_norm _)
  set F₁ : ℝ → ℝ := fun x => 0 + stieltjesInt (Iic x) (leftLim ⇑(prodInt A)) α with hF₁
  set F₂ : ℝ → ℝ := fun x => 0 + stieltjesInt (Iic x) (leftLim ⇑Y) A with hF₂
  have hYe : ∀ x, Y x = F₁ x + F₂ x := fun x => by
    have h := prodIntDeriv_apply hA hαr x
    rw [← hYdef, ibpDeriv_prodIntLeft_of_bv hA hα] at h
    simp only [hF₁, hF₂, zero_add]
    exact h
  obtain ⟨hm, ⟨c, hc⟩, hW⟩ := prodIntFrom_left_spec hA t
  set K : ℝ → ℝ := fun u => prodIntFrom A u t with hK
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hkm : Measurable fun r => -((Iic t).indicator K r) := (hm.indicator measurableSet_Iic).neg
  have hkb : ∀ r, |-((Iic t).indicator K r)| ≤ c := fun r => by
    rw [abs_neg]
    by_cases hr : r ∈ Iic t
    · rw [indicator_of_mem hr]; exact hc r
    · rw [indicator_of_notMem hr, abs_zero]; exact hc0
  have hKrep := eq_const_add_of_backward hm hc hW
  have hF₁e : ∀ x, F₁ x = 0 + stieltjesInt (Iic x) (leftLim ⇑(prodInt A)) α := fun x => rfl
  have hF₂e : ∀ x, F₂ x = 0 + stieltjesInt (Iic x) (leftLim ⇑Y) A := fun x => rfl
  have hp₁ := mul_sub_eq_stieltjesInt_Iic hα hA hPm hPb hkm hkb hF₁e hKrep t
  have hp₂ := mul_sub_eq_stieltjesInt_Iic hA hA hYm hYb hkm hkb hF₂e hKrep t
  have hF₁bv : BoundedVariationOn F₁ univ :=
    boundedVariationOn_of_eq_const_add_stieltjesInt_Iic hα hPm hPb hF₁e
  have hF₂bv : BoundedVariationOn F₂ univ :=
    boundedVariationOn_of_eq_const_add_stieltjesInt_Iic hA hYm hYb hF₂e
  have hl : ∀ x, leftLim ⇑Y x = leftLim F₁ x + leftLim F₂ x := fun x => by
    have e : ⇑Y = F₁ + F₂ := funext hYe
    rw [e]
    exact leftLim_add_of_exists ⟨_, hF₁bv.tendsto_leftLim x⟩ ⟨_, hF₂bv.tendsto_leftLim x⟩
  have hF₁b := abs_le_of_eq_const_add_stieltjesInt_Iic hPb hF₁e
  have hF₂b := abs_le_of_eq_const_add_stieltjesInt_Iic hYb hF₂e
  have hsum : stieltjesInt (Iic t) (fun x => leftLim F₁ x * -((Iic t).indicator K x)) A +
      stieltjesInt (Iic t) (fun x => leftLim F₂ x * -((Iic t).indicator K x)) A =
      -stieltjesInt (Iic t) (fun x => K x * leftLim ⇑Y x) A := by
    have hm₁ : Measurable fun x => leftLim F₁ x * -((Iic t).indicator K x) :=
      hF₁bv.leftLim.measurable.mul hkm
    have hm₂ : Measurable fun x => leftLim F₂ x * -((Iic t).indicator K x) :=
      hF₂bv.leftLim.measurable.mul hkm
    rw [← stieltjesInt_add measurableSet_Iic hm₁ hm₂
      (c := (|0| + ‖prodInt A‖ * (eVariationOn (⇑α) univ).toReal) * c)
      (d := (|0| + ‖Y‖ * (eVariationOn (⇑A) univ).toReal) * c)
      (fun x => by
        rw [abs_mul]
        exact mul_le_mul (abs_leftLim_le hF₁b x) (hkb x) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_leftLim_le hF₁b x)))
      (fun x => by
        rw [abs_mul]
        exact mul_le_mul (abs_leftLim_le hF₂b x) (hkb x) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_leftLim_le hF₂b x))),
      stieltjesInt_congr_fun (g' := (-1 : ℝ) • fun x => K x * leftLim ⇑Y x) fun x hx => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          indicator_of_mem (show x ∈ Iic t from hx), hl x]
        ring, stieltjesInt_smul]
    ring
  have hKt : K t = 1 := prodIntFrom_self hA t
  have hc' : stieltjesInt (Iic t) (fun x => K x * leftLim ⇑(prodInt A) x) α =
      stieltjesInt (Iic t) (fun u => leftLim ⇑(prodInt A) u * prodIntFrom A u t) α :=
    stieltjesInt_congr_fun fun x _ => by simp only [hK]; ring
  rw [hKt] at hp₁ hp₂
  rw [← hYdef] at hp₂
  rw [hYe t, ← hc']
  linarith

end DerivativeRepresentation

section QuantileConvergence

/-- **Quantiles trapped by strict separation**: for a nondecreasing `G` with `G(ξ − δ) < p ≤
G(ξ + δ)`, the generalized inverse `G⁻(p) = inf {x : p ≤ G(x)}` lies in `[ξ − δ, ξ + δ]`. -/
theorem abs_genInv_sub_le_of_lt {G : ℝ → ℝ} (hG : Monotone G) {p ξ δ : ℝ}
    (hlo : G (ξ - δ) < p) (hhi : p ≤ G (ξ + δ)) : |genInv G p - ξ| ≤ δ := by
  have hlow : ∀ x, p ≤ G x → ξ - δ ≤ x := fun x hx => by
    by_contra h
    exact absurd (lt_of_le_of_lt (hG (not_le.1 h).le) hlo) (not_lt.2 hx)
  have hb : BddBelow {x | p ≤ G x} := ⟨ξ - δ, fun x hx => hlow x hx⟩
  have hne : {x | p ≤ G x}.Nonempty := ⟨ξ + δ, hhi⟩
  have h1 : genInv G p ≤ ξ + δ := genInv_le hb hhi
  have h2 : ξ - δ ≤ genInv G p := le_csInf hne fun x hx => hlow x hx
  rw [abs_le]
  constructor <;> linarith

variable {U : Type*} {F : ℕ → ℝ → U → ℝ} {F₀ : ℝ → U → ℝ} {p : ℝ} {ξ : U → ℝ}

/-- Under the uniform separation of Problem 3.10.10, `ξ_u` is the `p`-quantile of `F₀(·; u)`. -/
theorem genInv_eq_of_sep (hmono : ∀ u, Monotone fun x => F₀ x u)
    (hsep : ∀ δ > 0, ∃ c > 0, ∀ u, F₀ (ξ u - δ) u + c ≤ p ∧ p + c ≤ F₀ (ξ u + δ) u) (u : U) :
    genInv (fun x => F₀ x u) p = ξ u := by
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨c, hc, h⟩ := hsep δ hδ
  rw [Real.dist_eq]
  exact abs_genInv_sub_le_of_lt (hmono u) (by linarith [(h u).1]) (by linarith [(h u).2])

/-- **Problem 3.10.10** (pp. 546–547): let `x ↦ F_n(x; u)` be nondecreasing and converge to
`F(x; u)` uniformly in `x` and `u`, and let `ξ_u` satisfy the uniform separation
`sup_u F(ξ_u − δ; u) < p < inf_u F(ξ_u + δ; u)` for every `δ > 0` (here: some `c > 0` with
`F(ξ_u − δ; u) + c ≤ p ≤ F(ξ_u + δ; u) − c` for all `u`, which is the same condition). Then
`F_n⁻¹(p; u) → F⁻¹(p; u) = ξ_u` uniformly in `u`. Only monotonicity of `F_n(·; u)` is used (no
other property of distribution functions). -/
theorem eventually_abs_genInv_sub_genInv_le (hmono : ∀ n u, Monotone fun x => F n x u)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x u, |F n x u - F₀ x u| ≤ ε)
    (hsep : ∀ δ > 0, ∃ c > 0, ∀ u, F₀ (ξ u - δ) u + c ≤ p ∧ p + c ≤ F₀ (ξ u + δ) u) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ u,
      |genInv (fun x => F n x u) p - genInv (fun x => F₀ x u) p| ≤ δ := by
  have hmono₀ : ∀ u, Monotone fun x => F₀ x u := fun u x y hxy => by
    show F₀ x u ≤ F₀ y u
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hconv (ε / 2) (half_pos hε)).exists
    have h1 := (abs_le.1 (hn x u)).1
    have h2 := (abs_le.1 (hn y u)).2
    have h3 : F n x u ≤ F n y u := hmono n u hxy
    linarith
  intro δ hδ
  obtain ⟨c, hc, h⟩ := hsep δ hδ
  filter_upwards [hconv (c / 2) (half_pos hc)] with n hn u
  rw [genInv_eq_of_sep hmono₀ hsep u]
  refine abs_genInv_sub_le_of_lt (hmono n u) ?_ ?_
  · have := (abs_le.1 (hn (ξ u - δ) u)).2
    linarith [(h u).1]
  · have := (abs_le.1 (hn (ξ u + δ) u)).1
    linarith [(h u).2]

/-- **The density condition of Problem 3.10.10**: if `F(ξ_u; u) = p` and `F(·; u)` has increments
at least `c₀ (y − x)` on `[ξ_u − η, ξ_u + η]` (for instance a density bounded below by `c₀` there),
uniformly in `u`, then the uniform separation holds. -/
theorem sep_of_increment_ge (hmono : ∀ u, Monotone fun x => F₀ x u) (hξ : ∀ u, F₀ (ξ u) u = p)
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η)
    (hinc : ∀ u x y, ξ u - η ≤ x → x ≤ y → y ≤ ξ u + η → c₀ * (y - x) ≤ F₀ y u - F₀ x u) :
    ∀ δ > 0, ∃ c > 0, ∀ u, F₀ (ξ u - δ) u + c ≤ p ∧ p + c ≤ F₀ (ξ u + δ) u := by
  intro δ hδ
  set m := min δ η with hm
  have hm0 : 0 < m := lt_min hδ hη
  have hmδ : m ≤ δ := min_le_left _ _
  have hmη : m ≤ η := min_le_right _ _
  refine ⟨c₀ * m, mul_pos hc₀ hm0, fun u => ⟨?_, ?_⟩⟩
  · have h1 := hmono u (show ξ u - δ ≤ ξ u - m by linarith)
    have h2 := hinc u (ξ u - m) (ξ u) (by linarith) (by linarith) (by linarith)
    rw [hξ u] at h2
    simp only at h1 h2
    nlinarith
  · have h1 := hmono u (show ξ u + m ≤ ξ u + δ by linarith)
    have h2 := hinc u (ξ u) (ξ u + m) (by linarith) (by linarith) (by linarith)
    rw [hξ u] at h2
    simp only at h1 h2
    nlinarith

end QuantileConvergence

end EmpiricalProcess
