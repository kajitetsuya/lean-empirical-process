/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.Talagrand
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The entropy method and Proposition 2.15.12

van der Vaart and Wellner (2023), §2.15.2 "Talagrand's Inequality" (printed pp. 366–374) and
Problems 2.15.3, 2.15.5 and 2.15.6 (pp. 375–376).

## Main results

* `entropy`: the entropy `Ent(Z) = E Z log Z − EZ log EZ` (Problem 2.15.3).
* `entropy_le_integral`: the variational bound `Ent(Z) ≤ E(Z log Z − Z log r − Z + r)`, `r > 0`
  (**Problem 2.15.3(ii)**); `integral_mul_le_entropy`: `E ZW ≤ Ent(Z)` when `E eᵂ = 1` (the easy
  half of **Problem 2.15.3(i)**).
* `entropy_prod_le`, `entropy_pi_le`: **tensorization of entropy** (**Problem 2.15.5**), for two
  factors and for a finite product `∏ᵢ Eᵢ` of probability spaces (heterogeneous coordinate spaces),
  with the coordinate entropies `coordEntropy` (entropy in one coordinate, the others fixed).
* `bousquetRatio_cross_le`: **Problem 2.15.6** (the monotonicity lemma of Bousquet (2003,
  Lemma A.3)) in cross-multiplied form. It is proved here for all real `x ≤ y` (the book: `t ≤ 1`)
  and every `α ≥ 0` (the book: `α ∈ [1/2, 1]`).
* `SelfBoundingHyp`: the hypotheses of **Proposition 2.15.12** (p. 369) on the product space.
* `SelfBoundingHyp.entropy_le`: the entropy inequality of the proof (pp. 369–370);
  `SelfBoundingHyp.log_mgf_le`, `SelfBoundingHyp.mgf_le`: the Laplace transform bound
  `E e^{θ(T − ET)} ≤ exp(vψ(θ))`, `v = (1 + u)ET + σ²`, `ψ(θ) = e^θ − 1 − θ` (p. 371).
* `measureReal_ge_le_of_mgf_le`: the Chernoff step with Bennett's function `h` of (2.15.4).
* `SelfBoundingHyp.measureReal_ge_le`: **Proposition 2.15.12**,
  `P(T − ET ≥ t) ≤ exp(−v h(1 + t/v))`.

## Conventions and deviations (the library's own)

* The independent variables are the coordinates of a finite product of probability spaces
  indexed by `Fin n`. Conditional expectations given `(Xⱼ : j ≠ i)` are the integrals
  `coordInt` over the `i`-th coordinate, and the conditions of Proposition 2.15.12 are required
  at every point. `T`, `Tᵢ` and `Sᵢ` are assumed bounded (the book assumes no integrability);
  entropies are taken of functions with values in `[c, C]`, `c > 0`.
* The book reduces to `u ≤ 1` at the start of the proof; this is not needed, since the parabola
  step (`parabola_le`) uses only `α(1 + u) = 1`. Replacing `u` by `min u 1` is still allowed
  (`SelfBoundingHyp.min_one`) and can only improve the bound.
* The differential inequality. The book solves it through Problem 2.15.7 (formalized as
  `EmpiricalProcess.DifferentialInequality.le_of_ae_mul_deriv_sub_mul_le`, not used here), whose
  hypothesis (`g/f` integrable at `0`) fails here: the coefficient behaves like `1/θ` near `0`.
  The proof uses instead the exact integrating factor `1/D(θ)`, with
  `D(θ) = e^θ − 1 − θ + αθ` (whose derivative is the numerator of the coefficient), together with
  `log E e^{θ(T − ET)} = O(θ²)` at `0` (Hoeffding's lemma), so that `(log F − vψ)/D` is
  nonincreasing on `(0, ∞)` with limit `≤ 0` at `0`.
* For `v = 0` the bound of Proposition 2.15.12 reads `1` (Lean's `t/0 = 0`); the book's
  statement is meaningful for `v > 0`.

## Related files

The infimum form of Problem 2.15.3(ii), its attainment, and (i), (i') for unbounded variables are in
`EmpiricalProcess.Probability.EntropyVariational`. Problem 2.15.7 is in
`EmpiricalProcess.Probability.DifferentialInequality` (not used here, see above).
Problem 2.15.3(i'), the attainment in (i), parts (iii)–(vi), Problems 2.15.4 and 2.15.10 and the
special case for sums of nonnegative variables (p. 371) are in
`EmpiricalProcess.Probability.EntropyProblems`; Theorem 2.15.11 is in
`EmpiricalProcess.Probability.KleinRio` (Problems 2.15.8–2.15.9, not used there, are in
`EmpiricalProcess.Probability.DifferentialInequality` and
`EmpiricalProcess.Probability.KleinRioIntegrals`). The
Boucheron–Lugosi–Massart lower bound (p. 371) is in
`EmpiricalProcess.Probability.SelfBoundingLowerTail`.
-/

namespace EmpiricalProcess.EntropyMethod

open MeasureTheory ProbabilityTheory Real Set

universe u

/-! ### Entropy -/

section Entropy

variable {α : Type*} [MeasurableSpace α]

/-- The entropy `Ent(Z) = E Z log Z − EZ log EZ` of a (positive) random variable `Z`
(Problem 2.15.3, p. 375). -/
noncomputable def entropy (μ : Measure α) (Z : α → ℝ) : ℝ :=
  ∫ x, Z x * log (Z x) ∂μ - (∫ x, Z x ∂μ) * log (∫ x, Z x ∂μ)

/-- A measurable function bounded in absolute value is integrable for a finite measure. -/
theorem integrable_of_measurable_abs_le {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- The integral of a function with values in `[c, C]` against a probability measure lies in
`[c, C]`. -/
theorem integral_mem_Icc {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {c C : ℝ} (hfc : ∀ x, f x ∈ Icc c C) : ∫ x, f x ∂μ ∈ Icc c C := by
  have hC : ∀ x, |f x| ≤ |c| + |C| := fun x => by
    rcases hfc x with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hi := integrable_of_measurable_abs_le (μ := μ) hf hC
  constructor
  · calc c = ∫ _x, c ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const c) hi fun x => (hfc x).1
  · calc ∫ x, f x ∂μ ≤ ∫ _x, C ∂μ := integral_mono hi (integrable_const C) fun x => (hfc x).2
      _ = C := by simp

/-- A bound on `|log z|` on `[c, C]`. -/
theorem abs_log_le {c C z : ℝ} (hc : 0 < c) (hz : z ∈ Icc c C) :
    |log z| ≤ |log c| + |log C| := by
  have h1 : log c ≤ log z := log_le_log hc hz.1
  have h2 : log z ≤ log C := log_le_log (hc.trans_le hz.1) hz.2
  rw [abs_le]; constructor <;> cases abs_cases (log c) <;> cases abs_cases (log C) <;> linarith

/-- A bound on `|z log z|` on `[c, C]`. -/
theorem abs_mul_log_le {c C z : ℝ} (hc : 0 < c) (hz : z ∈ Icc c C) :
    |z * log z| ≤ C * (|log c| + |log C|) := by
  rw [abs_mul, abs_of_pos (hc.trans_le hz.1)]
  exact mul_le_mul hz.2 (abs_log_le hc hz) (abs_nonneg _) ((hc.trans_le hz.1).le.trans hz.2)

/-- `x ↦ f x log f x` is measurable. -/
theorem measurable_mul_log {f : α → ℝ} (hf : Measurable f) :
    Measurable fun x => f x * log (f x) := hf.mul hf.log

/-- The entropy of a function with values in `[c, C]` is bounded by `2C(|log c| + |log C|)`. -/
theorem abs_entropy_le {μ : Measure α} [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ : Measurable Z)
    {c C : ℝ} (hc : 0 < c) (hZc : ∀ x, Z x ∈ Icc c C) :
    |entropy μ Z| ≤ 2 * (C * (|log c| + |log C|)) := by
  have h1 : |∫ x, Z x * log (Z x) ∂μ| ≤ C * (|log c| + |log C|) := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := C * (|log c| + |log C|))
      (f := fun x => Z x * log (Z x)) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_mul_log_le hc (hZc x))
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have h2 := abs_mul_log_le hc (integral_mem_Icc (μ := μ) hZ hZc)
  unfold entropy
  calc _ ≤ |∫ x, Z x * log (Z x) ∂μ| + |(∫ x, Z x ∂μ) * log (∫ x, Z x ∂μ)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- Young's inequality for `u log u`: `uw ≤ u log u − u + eʷ` for `u > 0`. -/
theorem mul_le_mul_log_sub_add_exp {u w : ℝ} (hu : 0 < u) : u * w ≤ u * log u - u + exp w := by
  have h := Real.add_one_le_exp (w - log u)
  rw [exp_sub, exp_log hu, le_div_iff₀ hu] at h
  nlinarith

/-- The variational upper bound for entropy, **Problem 2.15.3(ii)** (p. 375): for every
`r > 0`, `Ent(Z) ≤ E(Z log Z − Z log r − Z + r)`. -/
theorem entropy_le_integral {μ : Measure α} [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ : Measurable Z)
    {c C : ℝ} (hc : 0 < c) (hZc : ∀ x, Z x ∈ Icc c C) {r : ℝ} (hr : 0 < r) :
    entropy μ Z ≤ ∫ x, (Z x * log (Z x) - Z x * log r - Z x + r) ∂μ := by
  have hZi : Integrable Z μ := integrable_of_measurable_abs_le hZ (C := |c| + |C|) fun x => by
    rcases hZc x with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hLi : Integrable (fun x => Z x * log (Z x)) μ :=
    integrable_of_measurable_abs_le (measurable_mul_log hZ) fun x => abs_mul_log_le hc (hZc x)
  have hI : ∫ x, (Z x * log (Z x) - Z x * log r - Z x + r) ∂μ =
      ∫ x, Z x * log (Z x) ∂μ - (∫ x, Z x ∂μ) * log r - ∫ x, Z x ∂μ + r := by
    have h1 : Integrable (fun x => Z x * log (Z x) - Z x * log r) μ := hLi.sub (hZi.mul_const _)
    have h2 : Integrable (fun x => Z x * log (Z x) - Z x * log r - Z x) μ := h1.sub hZi
    have h3 : Integrable (fun x => Z x * log r) μ := hZi.mul_const _
    rw [integral_add h2 (integrable_const r), integral_sub h1 hZi, integral_sub hLi h3,
      integral_mul_const]
    simp
  rw [hI]
  unfold entropy
  have hm := integral_mem_Icc (μ := μ) hZ hZc
  have := mul_le_mul_log_sub_add_exp (w := log r) (hc.trans_le hm.1)
  rw [exp_log hr] at this
  linarith

/-- The duality bound for entropy (**Problem 2.15.3(i)**, p. 375, the easy half): if
`E eᵂ = 1`, then `E ZW ≤ Ent(Z)`. -/
theorem integral_mul_le_entropy {μ : Measure α} [IsProbabilityMeasure μ] {Z W : α → ℝ}
    (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c) (hZc : ∀ x, Z x ∈ Icc c C) (hW : Measurable W)
    {K : ℝ} (hWK : ∀ x, |W x| ≤ K) (hW1 : ∫ x, exp (W x) ∂μ = 1) :
    ∫ x, Z x * W x ∂μ ≤ entropy μ Z := by
  have hZi : Integrable Z μ := integrable_of_measurable_abs_le hZ (C := |c| + |C|) fun x => by
    rcases hZc x with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hLi : Integrable (fun x => Z x * log (Z x)) μ :=
    integrable_of_measurable_abs_le (measurable_mul_log hZ) fun x => abs_mul_log_le hc (hZc x)
  have hEi : Integrable (fun x => exp (W x)) μ :=
    integrable_of_measurable_abs_le hW.exp (C := exp K) fun x => by
      rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.2 ((le_abs_self _).trans (hWK x))
  have hZWi : Integrable (fun x => Z x * W x) μ :=
    integrable_of_measurable_abs_le (hZ.mul hW) (C := (|c| + |C|) * K) fun x => by
      rw [abs_mul]
      refine mul_le_mul ?_ (hWK x) (abs_nonneg _) (by positivity)
      rcases hZc x with ⟨h1, h2⟩
      rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  set A := ∫ x, Z x ∂μ with hA
  have hAm := integral_mem_Icc (μ := μ) hZ hZc
  have hA0 : 0 < A := hc.trans_le hAm.1
  have hpt : ∀ x, Z x * W x ≤ Z x * log (Z x) - Z x * log A - Z x + A * exp (W x) := by
    intro x
    have hZ0 : 0 < Z x := hc.trans_le (hZc x).1
    have h := mul_le_mul_log_sub_add_exp (w := W x) (div_pos hZ0 hA0)
    rw [log_div hZ0.ne' hA0.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hA0.le
    have e1 : A * (Z x / A * W x) = Z x * W x := by field_simp
    have e2 : A * (Z x / A * (log (Z x) - log A) - Z x / A + exp (W x)) =
        Z x * log (Z x) - Z x * log A - Z x + A * exp (W x) := by field_simp
    linarith
  have h1 : Integrable (fun x => Z x * log (Z x) - Z x * log A) μ := hLi.sub (hZi.mul_const _)
  have h2 : Integrable (fun x => Z x * log (Z x) - Z x * log A - Z x) μ := h1.sub hZi
  have h3 : Integrable (fun x => Z x * log A) μ := hZi.mul_const _
  have h4 : Integrable (fun x => A * exp (W x)) μ := hEi.const_mul A
  have hint : ∫ x, Z x * W x ∂μ ≤
      ∫ x, (Z x * log (Z x) - Z x * log A - Z x + A * exp (W x)) ∂μ :=
    integral_mono hZWi (h2.add h4) hpt
  rw [integral_add h2 h4, integral_sub h1 hZi, integral_sub hLi h3,
    integral_mul_const, integral_const_mul, hW1] at hint
  unfold entropy
  rw [← hA]
  linarith

end Entropy

/-! ### Tensorization of entropy -/

section Tensor

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The entropy of the sections of a jointly measurable function is measurable. -/
theorem measurable_entropy_prod_right (ν : Measure β) [SFinite ν] {F : α × β → ℝ}
    (hF : Measurable F) : Measurable fun x => entropy ν (fun y => F (x, y)) := by
  unfold entropy
  have h1 := ((measurable_mul_log hF).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have h2 := (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  exact h1.sub (h2.mul h2.log)

/-- The entropy of the sections of a jointly measurable function is measurable. -/
theorem measurable_entropy_prod_left (μ : Measure α) [SFinite μ] {F : α × β → ℝ}
    (hF : Measurable F) : Measurable fun y => entropy μ (fun x => F (x, y)) := by
  unfold entropy
  have h1 := ((measurable_mul_log hF).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have h2 := (hF.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  exact h1.sub (h2.mul h2.log)

/-- **Tensorization of entropy** for two factors (Problem 2.15.5, p. 376, `n = 2`):
`Ent_{μ⊗ν}(Z) ≤ ∫ Ent_μ(Z(·, y)) dν(y) + ∫ Ent_ν(Z(x, ·)) dμ(x)`. -/
theorem entropy_prod_le {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {Z : α × β → ℝ} (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c)
    (hZc : ∀ p, Z p ∈ Icc c C) :
    entropy (μ.prod ν) Z ≤
      ∫ y, entropy μ (fun x => Z (x, y)) ∂ν + ∫ x, entropy ν (fun y => Z (x, y)) ∂μ := by
  set K := C * (|log c| + |log C|) with hK
  set L := |log c| + |log C| with hL
  have hZabs : ∀ p, |Z p| ≤ |c| + |C| := fun p => by
    rcases hZc p with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hZi : Integrable Z (μ.prod ν) := integrable_of_measurable_abs_le hZ hZabs
  have hLi : Integrable (fun p => Z p * log (Z p)) (μ.prod ν) :=
    integrable_of_measurable_abs_le (measurable_mul_log hZ) fun p => abs_mul_log_le hc (hZc p)
  set Y : β → ℝ := fun y => ∫ x, Z (x, y) ∂μ with hY
  have hYm : Measurable Y := (hZ.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hYc : ∀ y, Y y ∈ Icc c C := fun y =>
    integral_mem_Icc (hZ.comp measurable_prodMk_right) fun x => hZc (x, y)
  have hYi : Integrable Y ν := integrable_of_measurable_abs_le hYm (C := |c| + |C|) fun y => by
    rcases hYc y with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hYLi : Integrable (fun y => Y y * log (Y y)) ν :=
    integrable_of_measurable_abs_le (measurable_mul_log hYm) fun y => abs_mul_log_le hc (hYc y)
  set m := ∫ y, Y y ∂ν with hm
  have hmZ : ∫ p, Z p ∂(μ.prod ν) = m := integral_prod_symm Z hZi
  have hmc : m ∈ Icc c C := integral_mem_Icc hYm hYc
  have hm0 : 0 < m := hc.trans_le hmc.1
  -- the first term
  have hInner : Integrable (fun y => ∫ x, Z (x, y) * log (Z (x, y)) ∂μ) ν :=
    integrable_of_measurable_abs_le
      (((measurable_mul_log hZ).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable)
      (C := K) fun y => by
        have := norm_integral_le_of_norm_le_const (μ := μ) (C := K)
          (f := fun x => Z (x, y) * log (Z (x, y))) (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]; exact abs_mul_log_le hc (hZc (x, y)))
        rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have hstep1 : ∫ y, entropy μ (fun x => Z (x, y)) ∂ν =
      ∫ p, Z p * log (Z p) ∂(μ.prod ν) - ∫ y, Y y * log (Y y) ∂ν := by
    unfold entropy
    rw [integral_sub hInner hYLi, integral_prod_symm _ hLi]
  -- the second term: `Ent_ν(Y) ≤ ∫ Ent_ν(Z(x, ·)) dμ`
  set W : β → ℝ := fun y => log (Y y) - log m with hW
  have hWm : Measurable W := hYm.log.sub measurable_const
  have hWK : ∀ y, |W y| ≤ 2 * L := fun y => by
    have h1 := abs_log_le hc (hYc y)
    have h2 := abs_log_le hc hmc
    calc |W y| ≤ |log (Y y)| + |log m| := abs_sub _ _
      _ ≤ _ := by rw [hL] at *; linarith
  have hW1 : ∫ y, exp (W y) ∂ν = 1 := by
    have : ∀ y, exp (W y) = Y y / m := fun y => by
      rw [hW, exp_sub, exp_log (hc.trans_le (hYc y).1), exp_log hm0]
    simp_rw [this]
    rw [integral_div, ← hm, div_self hm0.ne']
  have hentY : entropy ν Y = ∫ y, Y y * W y ∂ν := by
    unfold entropy
    simp_rw [hW, mul_sub]
    rw [integral_sub hYLi (hYi.mul_const _), integral_mul_const, ← hm]
  have hZW : Integrable (fun p : α × β => Z p * W p.2) (μ.prod ν) :=
    integrable_of_measurable_abs_le (hZ.mul (hWm.comp measurable_snd)) (C := (|c| + |C|) * (2 * L))
      fun p => by
        rw [abs_mul]; exact mul_le_mul (hZabs p) (hWK _) (abs_nonneg _) (by positivity)
  have hswap : ∫ y, Y y * W y ∂ν = ∫ x, ∫ y, Z (x, y) * W y ∂ν ∂μ := by
    have e1 : ∀ y, Y y * W y = ∫ x, Z (x, y) * W y ∂μ := fun y => by
      rw [hY, integral_mul_const]
    simp_rw [e1]
    rw [← integral_prod_symm (fun p : α × β => Z p * W p.2) hZW,
      integral_prod (fun p : α × β => Z p * W p.2) hZW]
  have hentx : Integrable (fun x => entropy ν (fun y => Z (x, y))) μ :=
    integrable_of_measurable_abs_le (measurable_entropy_prod_right ν hZ) fun x =>
      abs_entropy_le (hZ.comp measurable_prodMk_left) hc fun y => hZc (x, y)
  have hinner2 : Integrable (fun x => ∫ y, Z (x, y) * W y ∂ν) μ := hZW.integral_prod_left
  have hstep2 : entropy ν Y ≤ ∫ x, entropy ν (fun y => Z (x, y)) ∂μ := by
    rw [hentY, hswap]
    exact integral_mono hinner2 hentx fun x =>
      integral_mul_le_entropy (hZ.comp measurable_prodMk_left) hc (fun y => hZc (x, y)) hWm hWK hW1
  -- assemble
  have hent : entropy (μ.prod ν) Z = ∫ y, entropy μ (fun x => Z (x, y)) ∂ν + entropy ν Y := by
    rw [hstep1]
    unfold entropy
    rw [hmZ, ← hm]
    ring
  rw [hent]
  linarith

end Tensor

section TensorPi

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]

/-- The entropy of `Z` in the coordinate `i` with the other coordinates of `x` fixed:
`Entᵢ(Z)(x) = Ent_{Pᵢ}(a ↦ Z(x with xᵢ := a))` (Problem 2.15.5, p. 376). -/
noncomputable def coordEntropy (P : ∀ i, Measure (E i)) (i : Fin n) (Z : (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : ℝ :=
  entropy (P i) (fun a => Z (Function.update x i a))

/-- The coordinate entropy is measurable in the fixed coordinates. -/
theorem measurable_coordEntropy (P : ∀ i, Measure (E i)) [∀ i, SFinite (P i)] (i : Fin n)
    {Z : (∀ i, E i) → ℝ} (hZ : Measurable Z) : Measurable (coordEntropy P i Z) :=
  measurable_entropy_prod_right (P i)
    (F := fun p : (∀ i, E i) × E i => Z (Function.update p.1 i p.2))
    (hZ.comp measurable_update')

/-- A bound on the coordinate entropy of a function with values in `[c, C]`. -/
theorem abs_coordEntropy_le (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)] (i : Fin n)
    {Z : (∀ i, E i) → ℝ} (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c) (hZc : ∀ x, Z x ∈ Icc c C)
    (x : ∀ i, E i) : |coordEntropy P i Z x| ≤ 2 * (C * (|log c| + |log C|)) :=
  abs_entropy_le (hZ.comp (measurable_update x)) hc fun _ => hZc _

/-- The coordinate entropy of a function with values in `[c, C]` is integrable. -/
theorem integrable_coordEntropy (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]
    (i : Fin n) {Z : (∀ i, E i) → ℝ} (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c)
    (hZc : ∀ x, Z x ∈ Icc c C) {μ : Measure (∀ i, E i)} [IsFiniteMeasure μ] :
    Integrable (coordEntropy P i Z) μ :=
  integrable_of_measurable_abs_le (measurable_coordEntropy P i hZ)
    (abs_coordEntropy_le P i hZ hc hZc)

end TensorPi

private lemma integrable_section_entropy {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : A × B → ℝ} (hF : Measurable F) {c C : ℝ} (hc : 0 < c) (hFc : ∀ x, F x ∈ Icc c C) :
    Integrable (fun a => entropy ν fun b => F (a, b)) μ :=
  integrable_of_measurable_abs_le (measurable_entropy_prod_right ν hF) fun a =>
    abs_entropy_le (μ := ν) (Z := fun b => F (a, b)) (hF.comp measurable_prodMk_left)
      hc fun b => hFc (a, b)

/-- **Tensorization of entropy**, **Problem 2.15.5** (p. 376): for a measurable `Z` with values
in `[c, C]` (`c > 0`) on a finite product of probability spaces,
`Ent(Z) ≤ ∑ᵢ E Entᵢ(Z)`. -/
theorem entropy_pi_le :
    ∀ {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)] (P : ∀ i, Measure (E i))
      [∀ i, IsProbabilityMeasure (P i)] {Z : (∀ i, E i) → ℝ}, Measurable Z →
      ∀ {c C : ℝ}, 0 < c → (∀ x, Z x ∈ Icc c C) →
      entropy (Measure.pi P) Z ≤ ∑ i, ∫ x, coordEntropy P i Z x ∂Measure.pi P
  | 0, E, _, P, _, Z, _, c, C, _, _ => by
    simp [entropy, integral_unique]
  | n + 1, E, _, P, _, Z, hZ, c, C, hc, hZc => by
    classical
    set ν := Measure.pi fun j => P (Fin.succAbove 0 j)
    have hν : IsProbabilityMeasure ν := by simp only [ν]; infer_instance
    have hmp := (measurePreserving_piFinSuccAbove P 0).symm
    set e := MeasurableEquiv.piFinSuccAbove E 0
    have he : ∀ p : E 0 × ∀ j, E (Fin.succAbove 0 j), e.symm p = Fin.insertNth 0 p.1 p.2 :=
      fun p => rfl
    have hW : Measurable fun p => Z (e.symm p) := hZ.comp e.symm.measurable
    have hW' : ∀ a, Measurable fun y => Z (Fin.insertNth 0 a y) := fun a =>
      hW.comp measurable_prodMk_left
    have hright := integrable_section_entropy (P 0) ν (F := fun p => Z (e.symm p))
      hW hc (fun p => hZc (e.symm p))
    have h1 : entropy (Measure.pi P) Z = entropy ((P 0).prod ν) (fun p => Z (e.symm p)) := by
      simp only [entropy]
      rw [← hmp.integral_comp' (g := fun x => Z x * log (Z x)), ← hmp.integral_comp' (g := Z)]
    have h2 := entropy_prod_le hW hc (fun p => hZc (e.symm p)) (μ := P 0) (ν := ν)
    -- the coordinates `succAbove 0 j`
    have hkey : ∀ (j : Fin n) a y,
        coordEntropy (fun j => P (Fin.succAbove 0 j)) j (fun y => Z (Fin.insertNth 0 a y)) y =
          coordEntropy P (Fin.succAbove 0 j) Z (e.symm (a, y)) := fun j a y => by
      simp only [coordEntropy, he, Fin.insertNth_update]
    have hGi : ∀ i : Fin (n + 1), Integrable (fun p => coordEntropy P i Z (e.symm p))
        ((P 0).prod ν) := fun i =>
      integrable_of_measurable_abs_le ((measurable_coordEntropy P i hZ).comp e.symm.measurable)
        fun p => abs_coordEntropy_le P i hZ hc hZc _
    have hGint : ∀ i : Fin (n + 1), ∫ x, coordEntropy P i Z x ∂Measure.pi P =
        ∫ a, ∫ y, coordEntropy P i Z (e.symm (a, y)) ∂ν ∂(P 0) := fun i => by
      rw [← hmp.integral_comp' (g := coordEntropy P i Z), integral_prod _ (hGi i)]
    have h3 : ∫ a, entropy ν (fun y => Z (e.symm (a, y))) ∂(P 0) ≤
        ∑ j : Fin n, ∫ x, coordEntropy P (Fin.succAbove 0 j) Z x ∂Measure.pi P := by
      have hIi : ∀ j : Fin n,
          Integrable (fun a => ∫ y, coordEntropy P (Fin.succAbove 0 j) Z (e.symm (a, y)) ∂ν)
            (P 0) := fun j => (hGi _).integral_prod_left
      simp_rw [hGint]
      rw [← integral_finsetSum _ fun j _ => hIi j]
      refine integral_mono hright (integrable_finsetSum Finset.univ fun j _ => hIi j) fun a => ?_
      have := entropy_pi_le (fun j => P (Fin.succAbove 0 j)) (hW' a) hc (fun y => hZc _)
      simp only [hkey] at this
      exact this
    have h4 : ∫ y, entropy (P 0) (fun a => Z (e.symm (a, y))) ∂ν =
        ∫ x, coordEntropy P 0 Z x ∂Measure.pi P := by
      rw [← hmp.integral_comp' (g := coordEntropy P 0 Z), integral_prod_symm _ (hGi 0)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [coordEntropy, he, Fin.update_insertNth, integral_const, probReal_univ, one_smul]
    rw [h1, Fin.sum_univ_succAbove _ 0]
    linarith

/-! ### The monotonicity lemma (Problem 2.15.6) -/

section Monotonicity

/-- `1 − eˣ + xeˣ ≥ 0`. -/
theorem one_sub_exp_add_mul_exp_nonneg (x : ℝ) : 0 ≤ 1 - exp x + x * exp x := by
  have h := Real.add_one_le_exp (-x)
  rw [exp_neg] at h
  have hx := exp_pos x
  have := mul_le_mul_of_nonneg_right h hx.le
  rw [inv_mul_cancel₀ hx.ne'] at this
  nlinarith

private theorem monotone_r : Monotone fun x : ℝ => 2 - 2 * exp x + x * exp x + x := by
  refine monotone_of_deriv_nonneg (by fun_prop) fun x => ?_
  have h : HasDerivAt (fun x : ℝ => 2 - 2 * exp x + x * exp x + x)
      (1 - exp x + x * exp x) x := by
    have h := (((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_exp x).const_mul 2)).add
      ((hasDerivAt_id x).mul (hasDerivAt_exp x))).add (hasDerivAt_id x)
    convert h using 1
    · ext y; simp
    · simp; ring
  rw [h.deriv]; exact one_sub_exp_add_mul_exp_nonneg x

private theorem monotone_s : Monotone fun x : ℝ => 2 - 2 * exp x + 2 * x * exp x - x ^ 2 := by
  refine monotone_of_deriv_nonneg (by fun_prop) fun x => ?_
  have h : HasDerivAt (fun x : ℝ => 2 - 2 * exp x + 2 * x * exp x - x ^ 2)
      (2 * x * (exp x - 1)) x := by
    have h := (((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_exp x).const_mul 2)).add
      (((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_exp x))).sub (hasDerivAt_pow 2 x)
    convert h using 1
    · ext y; simp
    · simp; ring
  rw [h.deriv]
  rcases le_total 0 x with hx | hx
  · have := Real.one_le_exp hx; nlinarith
  · have := Real.exp_le_one_iff.2 hx; nlinarith

private theorem monotone_q : Monotone fun x : ℝ => x ^ 2 - 2 * x + 2 - 2 * exp (-x) := by
  refine monotone_of_deriv_nonneg (by fun_prop) fun x => ?_
  have h : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * x + 2 - 2 * exp (-x))
      (2 * x - 2 + 2 * exp (-x)) x := by
    have h := (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 2)).add
      (hasDerivAt_const x (2 : ℝ))).sub (((hasDerivAt_neg x).exp).const_mul 2)
    convert h using 1
    · ext y; simp
    · simp
  rw [h.deriv]
  have := Real.add_one_le_exp (-x)
  linarith

private theorem sq_exp_sub_one_ge {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * exp x ≤ (exp x - 1) ^ 2 := by
  set t := x / 2 with ht_def
  have ht : 0 ≤ t := by positivity
  have hs : t ≤ sinh t := Real.self_le_sinh_iff.2 ht
  rw [Real.sinh_eq] at hs
  have hE := exp_pos t
  have hx2 : exp x = exp t * exp t := by rw [← exp_add]; congr 1; rw [ht_def]; ring
  have hinv : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have hxt : x = 2 * t := by rw [ht_def]; ring
  have h1 : x * exp t ≤ exp x - 1 := by
    have : 2 * t * exp t ≤ (exp t - exp (-t)) * exp t :=
      mul_le_mul_of_nonneg_right (by linarith) hE.le
    rw [sub_mul, hinv] at this
    rw [hx2, hxt]; linarith
  have h0 : 0 ≤ x * exp t := by positivity
  calc x ^ 2 * exp x = (x * exp t) ^ 2 := by rw [hx2]; ring
    _ ≤ (exp x - 1) ^ 2 := pow_le_pow_left₀ h0 h1 2

private theorem sq_exp_sub_one_ge' (x : ℝ) : x ^ 2 * exp x ≤ (exp x - 1) ^ 2 := by
  rcases le_total 0 x with hx | hx
  · exact sq_exp_sub_one_ge hx
  have h := sq_exp_sub_one_ge (neg_nonneg.2 hx)
  have e1 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have e2 : (exp x - 1) ^ 2 = exp x ^ 2 * (exp (-x) - 1) ^ 2 := by
    have : exp x * (exp (-x) - 1) = 1 - exp x := by rw [mul_sub, mul_comm, e1, mul_one]
    calc (exp x - 1) ^ 2 = (exp x * (exp (-x) - 1)) ^ 2 := by rw [this]; ring
      _ = _ := by ring
  have e3 : x ^ 2 * exp x = exp x ^ 2 * ((-x) ^ 2 * exp (-x)) := by
    have : exp x ^ 2 * exp (-x) = exp x := by rw [pow_two, mul_assoc, mul_comm (exp x) (exp (-x)),
      e1, mul_one]
    calc x ^ 2 * exp x = x ^ 2 * (exp x ^ 2 * exp (-x)) := by rw [this]
      _ = _ := by ring
  rw [e2, e3]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `n(x) = 1 − eˣ + xeˣ` over `d(x) = eˣ − 1 − x + βx²` is nondecreasing on every open convex
set not containing `0` (it is applied to `(0, ∞)` and `(−∞, 0)`). -/
private theorem monotoneOn_ratio {β : ℝ} (hβ : 0 ≤ β) {D : Set ℝ} (hDc : Convex ℝ D)
    (hDo : IsOpen D) (hD0 : ∀ x ∈ D, x ≠ 0) :
    MonotoneOn (fun x : ℝ => (1 - exp x + x * exp x) / (exp x - 1 - x + β * x ^ 2)) D := by
  have hd : ∀ x : ℝ, x ≠ 0 → 0 < exp x - 1 - x + β * x ^ 2 := fun x hx => by
    have := Real.add_one_lt_exp hx
    have : 0 ≤ β * x ^ 2 := by positivity
    linarith
  have hD : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => (1 - exp x + x * exp x) /
      (exp x - 1 - x + β * x ^ 2)) (((x * exp x) * (exp x - 1 - x + β * x ^ 2) -
        (1 - exp x + x * exp x) * (exp x - 1 + 2 * β * x)) /
          (exp x - 1 - x + β * x ^ 2) ^ 2) x := fun x hx => by
    have hn : HasDerivAt (fun x : ℝ => 1 - exp x + x * exp x) (x * exp x) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_exp x)).add
        ((hasDerivAt_id x).mul (hasDerivAt_exp x))
      convert h using 1
      · ext y; simp
      · simp
    have hdd : HasDerivAt (fun x : ℝ => exp x - 1 - x + β * x ^ 2)
        (exp x - 1 + 2 * β * x) x := by
      have h := (((hasDerivAt_exp x).sub (hasDerivAt_const x (1 : ℝ))).sub
        (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).const_mul β)
      convert h using 1
      · ext y; simp
      · simp; ring
    exact hn.div hdd (hd x hx).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => ((x * exp x) * (exp x - 1 - x + β * x ^ 2) -
      (1 - exp x + x * exp x) * (exp x - 1 + 2 * β * x)) / (exp x - 1 - x + β * x ^ 2) ^ 2)
    hDc ?_ ?_ ?_
  · intro x hx
    exact (hD x (hD0 x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [hDo.interior_eq] at hx
    exact (hD x (hD0 x hx)).hasDerivWithinAt
  · intro x hx
    rw [hDo.interior_eq] at hx
    refine div_nonneg ?_ (sq_nonneg _)
    have hK0 := sq_exp_sub_one_ge' x
    have hE := exp_pos x
    have hinv : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    -- `x · eˣ q(x) ≥ 0`, `q(x) = x² − 2x + 2 − 2e^{−x}` having the sign of `x`
    have hxB : 0 ≤ x * (x ^ 2 * exp x - 2 + 2 * exp x - 2 * x * exp x) := by
      have hB : x ^ 2 * exp x - 2 + 2 * exp x - 2 * x * exp x =
          exp x * (x ^ 2 - 2 * x + 2 - 2 * exp (-x)) := by
        rw [show exp x * (x ^ 2 - 2 * x + 2 - 2 * exp (-x)) =
          x ^ 2 * exp x - 2 * x * exp x + 2 * exp x - 2 * (exp (-x) * exp x) by ring, hinv]
        ring
      rw [hB]
      rcases le_total 0 x with h0 | h0
      · have hq := monotone_q h0
        simp only [neg_zero, exp_zero] at hq
        have : 0 ≤ exp x * (x ^ 2 - 2 * x + 2 - 2 * exp (-x)) :=
          mul_nonneg hE.le (by linarith)
        exact mul_nonneg h0 this
      · have hq := monotone_q h0
        simp only [neg_zero, exp_zero] at hq
        have : exp x * (x ^ 2 - 2 * x + 2 - 2 * exp (-x)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hE.le (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos h0 this
    have hid : (x * exp x) * (exp x - 1 - x + β * x ^ 2) -
        (1 - exp x + x * exp x) * (exp x - 1 + 2 * β * x) =
        ((exp x - 1) ^ 2 - x ^ 2 * exp x) + β * x * (x ^ 2 * exp x - 2 + 2 * exp x -
          2 * x * exp x) := by ring
    rw [hid]
    have : 0 ≤ β * x * (x ^ 2 * exp x - 2 + 2 * exp x - 2 * x * exp x) := by
      rw [mul_assoc]; exact mul_nonneg hβ hxB
    linarith

/-- The cross-multiplied form of **Problem 2.15.6** (p. 376; Bousquet 2003, Lemma A.3): for
`β ≥ 0` and `x ≤ y`, with `n(z) = 1 − e^z + ze^z` and `d(z) = e^z − 1 − z + βz²`,
`n(x) d(y) ≤ n(y) d(x)`, i.e. `n/d` is nondecreasing (`d > 0` off `0`, and `n(0) = d(0) = 0`).
With `z = λt` and `β = α/λ`, `n/d` is the book's `t ↦ e^{λt}(e^{−λt} − 1 + λt)/(e^{λt} − 1 −
λt + λαt²)`. The book states the monotonicity for `t ≤ 1`, `λ ≥ 0` and `α ∈ [1/2, 1]`; this
holds for all real `x ≤ y` and every `α ≥ 0`. -/
theorem bousquetRatio_cross_le {β x y : ℝ} (hβ : 0 ≤ β) (hxy : x ≤ y) :
    (1 - exp x + x * exp x) * (exp y - 1 - y + β * y ^ 2) ≤
      (1 - exp y + y * exp y) * (exp x - 1 - x + β * x ^ 2) := by
  have hnx := one_sub_exp_add_mul_exp_nonneg x
  have hny := one_sub_exp_add_mul_exp_nonneg y
  have hpos : ∀ z : ℝ, z ≠ 0 → 0 < exp z - 1 - z + β * z ^ 2 := fun z hz => by
    have := Real.add_one_lt_exp hz
    have : 0 ≤ β * z ^ 2 := by positivity
    linarith
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · -- both negative
    have hx : x < 0 := lt_of_le_of_lt hxy hy
    have := monotoneOn_ratio hβ (convex_Iio 0) isOpen_Iio (fun z hz => (mem_Iio.1 hz).ne)
      (mem_Iio.2 hx) (mem_Iio.2 hy) hxy
    simp only at this
    rwa [div_le_div_iff₀ (hpos x hx.ne) (hpos y hy.ne)] at this
  · simp
  have hdy := hpos y hy.ne'
  rcases le_or_gt x 0 with hx | hx
  · -- `n(x) ≤ d(x)/(1 + 2β)` and `d(y)/(1 + 2β) ≤ n(y)`
    have hrx := monotone_r hx
    have hry := monotone_r hy.le
    have hsx := monotone_s hx
    have hsy := monotone_s hy.le
    simp only [exp_zero, mul_zero, mul_one, add_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hrx hry hsx hsy
    have h1 : (1 + 2 * β) * (1 - exp x + x * exp x) ≤ exp x - 1 - x + β * x ^ 2 := by
      nlinarith
    have h2 : exp y - 1 - y + β * y ^ 2 ≤ (1 + 2 * β) * (1 - exp y + y * exp y) := by
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hnx
    have h4 := mul_le_mul_of_nonneg_right h1 hny
    nlinarith
  · have := monotoneOn_ratio hβ (convex_Ioi 0) isOpen_Ioi (fun z hz => (mem_Ioi.1 hz).ne')
      (mem_Ioi.2 hx) (mem_Ioi.2 hy) hxy
    simp only at this
    rwa [div_le_div_iff₀ (hpos x hx.ne') hdy] at this

end Monotonicity

/-! ### Integrating out one coordinate -/

section CoordInt

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]

/-- The integral of `f` over the coordinate `i` with the other coordinates of `x` fixed (the
conditional expectation given `(Xⱼ : j ≠ i)` on the product space). -/
noncomputable def coordInt (P : ∀ i, Measure (E i)) (i : Fin n) (f : (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : ℝ :=
  ∫ a, f (Function.update x i a) ∂P i

/-- `coordInt` of a measurable function is measurable. -/
theorem measurable_coordInt (P : ∀ i, Measure (E i)) [∀ i, SFinite (P i)] (i : Fin n)
    {f : (∀ i, E i) → ℝ} (hf : Measurable f) : Measurable (coordInt P i f) :=
  ((hf.comp (measurable_update' (a := i))).stronglyMeasurable.integral_prod_right'
    (ν := P i)).measurable

/-- `coordInt` preserves uniform bounds. -/
theorem abs_coordInt_le (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)] (i : Fin n)
    {f : (∀ i, E i) → ℝ} {K : ℝ} (hK : ∀ x, |f x| ≤ K) (x : ∀ i, E i) :
    |coordInt P i f x| ≤ K := by
  have := norm_integral_le_of_norm_le_const (μ := P i) (C := K)
    (f := fun a => f (Function.update x i a)) (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]; exact hK _)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

/-- `coordInt P i f` does not depend on the `i`-th coordinate. -/
theorem coordInt_update (P : ∀ i, Measure (E i)) (i : Fin n) (f : (∀ i, E i) → ℝ)
    (x : ∀ i, E i) (a : E i) : coordInt P i f (Function.update x i a) = coordInt P i f x := by
  simp only [coordInt, Function.update_idem]

/-- A factor that does not depend on the coordinate `i` comes out of `coordInt`. -/
theorem coordInt_mul_left (P : ∀ i, Measure (E i)) (i : Fin n) {g : (∀ i, E i) → ℝ}
    (hg : ∀ x a, g (Function.update x i a) = g x) (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    coordInt P i (fun y => g y * f y) x = g x * coordInt P i f x := by
  simp only [coordInt, hg, integral_const_mul]

/-- Integrating out one coordinate does not change the integral:
`∫ (∫ f(x with xᵢ := a) dPᵢ(a)) dPⁿ(x) = ∫ f dPⁿ`. -/
theorem integral_coordInt (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]
    (i : Fin n) {f : (∀ i, E i) → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    ∫ x, coordInt P i f x ∂Measure.pi P = ∫ x, f x ∂Measure.pi P := by
  classical
  cases n with
  | zero => exact i.elim0
  | succ m =>
    set ν := Measure.pi fun j => P (Fin.succAbove i j)
    have hν : IsProbabilityMeasure ν := by simp only [ν]; infer_instance
    have hmp := (measurePreserving_piFinSuccAbove P i).symm
    set e := MeasurableEquiv.piFinSuccAbove E i
    have he : ∀ p : E i × ∀ j, E (Fin.succAbove i j), e.symm p = Fin.insertNth i p.1 p.2 :=
      fun p => rfl
    have hfe : Integrable (fun p => f (e.symm p)) ((P i).prod ν) :=
      integrable_of_measurable_abs_le (hf.comp e.symm.measurable) fun p => hK _
    have hge : Integrable (fun p => coordInt P i f (e.symm p)) ((P i).prod ν) :=
      integrable_of_measurable_abs_le ((measurable_coordInt P i hf).comp e.symm.measurable)
        fun p => abs_coordInt_le P i hK _
    rw [← hmp.integral_comp' (g := coordInt P i f), ← hmp.integral_comp' (g := f),
      integral_prod_symm _ hge, integral_prod_symm _ hfe]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [coordInt, he, Fin.update_insertNth, integral_const, probReal_univ, one_smul]

end CoordInt

/-! ### Bounded measurable functions -/

section BM

variable {α : Type*} [MeasurableSpace α]

/-- `f` is measurable and bounded (the library's working class for the entropy method). -/
def IsBoundedMeasurable (f : α → ℝ) : Prop := Measurable f ∧ ∃ K, ∀ x, |f x| ≤ K

namespace IsBoundedMeasurable

/-- Bounded measurable functions are integrable for finite measures. -/
theorem integrable {f : α → ℝ} (hf : IsBoundedMeasurable f) {μ : Measure α} [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨hm, K, hK⟩ := hf
  exact integrable_of_measurable_abs_le hm hK

/-- Constants are bounded measurable. -/
theorem const (c : ℝ) : IsBoundedMeasurable fun _ : α => c :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

/-- Sums of bounded measurable functions. -/
theorem add {f g : α → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable fun x => f x + g x := by
  obtain ⟨hfm, K, hK⟩ := hf
  obtain ⟨hgm, L, hL⟩ := hg
  exact ⟨hfm.add hgm, K + L, fun x => (abs_add_le _ _).trans (add_le_add (hK x) (hL x))⟩

/-- Negatives of bounded measurable functions. -/
theorem neg {f : α → ℝ} (hf : IsBoundedMeasurable f) : IsBoundedMeasurable fun x => -f x := by
  obtain ⟨hfm, K, hK⟩ := hf
  exact ⟨hfm.neg, K, fun x => by rw [abs_neg]; exact hK x⟩

/-- Differences of bounded measurable functions. -/
theorem sub {f g : α → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Products of bounded measurable functions. -/
theorem mul {f g : α → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable fun x => f x * g x := by
  obtain ⟨hfm, K, hK⟩ := hf
  obtain ⟨hgm, L, hL⟩ := hg
  refine ⟨hfm.mul hgm, K * L, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hK x) (hL x) (abs_nonneg _) ((abs_nonneg _).trans (hK x))

/-- The exponential of a bounded measurable function. -/
theorem exp {f : α → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable fun x => Real.exp (f x) := by
  obtain ⟨hfm, K, hK⟩ := hf
  refine ⟨hfm.exp, Real.exp K, fun x => ?_⟩
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.2 ((le_abs_self _).trans (hK x))

/-- Finite sums of bounded measurable functions. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (α := α) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end IsBoundedMeasurable

end BM

/-- `coordInt` of a bounded measurable function is bounded measurable. -/
theorem isBoundedMeasurable_coordInt {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]
    (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)] (i : Fin n)
    {f : (∀ i, E i) → ℝ} (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (coordInt P i f) := by
  obtain ⟨hm, K, hK⟩ := hf
  exact ⟨measurable_coordInt P i hm, K, abs_coordInt_le P i hK⟩

/-! ### Proposition 2.15.12 -/

section SelfBounding

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]

/-- The hypotheses of **Proposition 2.15.12** (p. 369) on a finite product of probability
spaces `(∏ᵢ Eᵢ, ⊗ᵢ Pᵢ)`, `Xᵢ` the `i`-th coordinate: `T`, `Tᵢ` and `Sᵢ` are measurable and
bounded, `Tᵢ` does not depend on the `i`-th coordinate, `Sᵢ ≤ T − Tᵢ ≤ 1`,
`E(Sᵢ | Xⱼ : j ≠ i) ≥ 0`, `Sᵢ ≤ u` with `u ≥ 0`, `∑ᵢ (T − Tᵢ) ≤ T` and
`∑ᵢ E(Sᵢ² | Xⱼ : j ≠ i) ≤ σ²`. The conditional expectations are the integrals `coordInt` over the
`i`-th coordinate, and the inequalities are required at every point (the library's own
convention; the book requires them almost surely and does not assume boundedness). -/
structure SelfBoundingHyp (P : ∀ i, Measure (E i)) (T : (∀ i, E i) → ℝ)
    (Ti S : Fin n → (∀ i, E i) → ℝ) (u σ2 : ℝ) : Prop where
  bm_T : IsBoundedMeasurable T
  bm_Ti : ∀ i, IsBoundedMeasurable (Ti i)
  bm_S : ∀ i, IsBoundedMeasurable (S i)
  Ti_update : ∀ i x a, Ti i (Function.update x i a) = Ti i x
  S_le : ∀ i x, S i x ≤ T x - Ti i x
  sub_le_one : ∀ i x, T x - Ti i x ≤ 1
  coordInt_S_nonneg : ∀ i x, 0 ≤ coordInt P i (S i) x
  S_le_u : ∀ i x, S i x ≤ u
  u_nonneg : 0 ≤ u
  sum_le : ∀ x, ∑ i, (T x - Ti i x) ≤ T x
  sum_coordInt_sq_le : ∀ x, ∑ i, coordInt P i (fun y => S i y ^ 2) x ≤ σ2

/-- The parabola step of the proof of Proposition 2.15.12 (p. 370): if `s ≤ d ≤ 1`, `s ≤ u`
and `α(1 + u) = 1`, then `−d + αd² ≤ −s + αs²`. -/
theorem parabola_le {s d u α : ℝ} (hsd : s ≤ d) (hd : d ≤ 1) (hsu : s ≤ u) (hα : 0 ≤ α)
    (hαu : α * (1 + u) = 1) : -d + α * d ^ 2 ≤ -s + α * s ^ 2 := by
  have h1 : α * (d + s) ≤ 1 := by
    rw [← hαu]; exact mul_le_mul_of_nonneg_left (by linarith) hα
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hsd)]

/-- The pointwise step of the proof of Proposition 2.15.12 (p. 370), from Problem 2.15.6:
with `β = α/θ`, `D = e^θ − 1 − θ + βθ²` and `N = 1 − e^θ + θe^θ`,
`D·(e^{θTᵢ} − e^{θT} + θ(T − Tᵢ)e^{θT}) ≤
  N·(e^{θT} − e^{θTᵢ} − θSe^{θTᵢ} + θαS²e^{θTᵢ})`. -/
theorem pointwise_le {θ t ti s u α : ℝ} (hθ : 0 < θ) (hst : s ≤ t - ti) (h1 : t - ti ≤ 1)
    (hsu : s ≤ u) (hα : 0 ≤ α) (hαu : α * (1 + u) = 1) :
    (exp θ - 1 - θ + α / θ * θ ^ 2) * (exp (θ * ti) - exp (θ * t) +
        θ * (t - ti) * exp (θ * t)) ≤
      (1 - exp θ + θ * exp θ) * (exp (θ * t) - exp (θ * ti) - θ * s * exp (θ * ti) +
        θ * α * s ^ 2 * exp (θ * ti)) := by
  set d := t - ti with hd
  have hEi := exp_pos (θ * ti)
  have hEt : exp (θ * t) = exp (θ * ti) * exp (θ * d) := by
    rw [← exp_add]; congr 1; rw [hd]; ring
  have hβ : 0 ≤ α / θ := div_nonneg hα hθ.le
  have hmono := bousquetRatio_cross_le hβ (x := θ * d) (y := θ) (by nlinarith)
  have hpar := parabola_le hst h1 hsu hα hαu
  have hN := one_sub_exp_add_mul_exp_nonneg θ
  have hθd : α / θ * (θ * d) ^ 2 = θ * α * d ^ 2 := by field_simp
  rw [hθd] at hmono
  -- LHS = Eᵢ · D · n(θd), RHS ≥ Eᵢ · N · d̃(θd)
  have hL : (exp θ - 1 - θ + α / θ * θ ^ 2) * (exp (θ * ti) - exp (θ * t) +
      θ * (t - ti) * exp (θ * t)) = exp (θ * ti) * ((1 - exp (θ * d) + θ * d * exp (θ * d)) *
        (exp θ - 1 - θ + α / θ * θ ^ 2)) := by
    rw [hEt, ← hd]; ring
  have hR : exp (θ * ti) * ((1 - exp θ + θ * exp θ) * (exp (θ * d) - 1 - θ * d +
      θ * α * d ^ 2)) ≤ (1 - exp θ + θ * exp θ) * (exp (θ * t) - exp (θ * ti) -
        θ * s * exp (θ * ti) + θ * α * s ^ 2 * exp (θ * ti)) := by
    rw [hEt]
    have : θ * (-d + α * d ^ 2) ≤ θ * (-s + α * s ^ 2) :=
      mul_le_mul_of_nonneg_left hpar hθ.le
    have h2 : (1 - exp θ + θ * exp θ) * (exp (θ * d) - 1 - θ * d + θ * α * d ^ 2) ≤
        (1 - exp θ + θ * exp θ) * (exp (θ * d) - 1 - θ * s + θ * α * s ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hN
    have h3 := mul_le_mul_of_nonneg_left h2 hEi.le
    calc _ ≤ exp (θ * ti) * ((1 - exp θ + θ * exp θ) *
          (exp (θ * d) - 1 - θ * s + θ * α * s ^ 2)) := h3
      _ = _ := by ring
  rw [hL]
  refine le_trans ?_ hR
  exact mul_le_mul_of_nonneg_left (by simpa [mul_comm, mul_assoc, mul_left_comm] using hmono)
    hEi.le

end SelfBounding

section SelfBoundingEnt

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]
  {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]
  {T : (∀ i, E i) → ℝ} {Ti S : Fin n → (∀ i, E i) → ℝ} {u σ2 : ℝ}

/-- `integral_coordInt` for bounded measurable functions. -/
theorem integral_coordInt_of_isBoundedMeasurable (P : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (P i)] (i : Fin n) {f : (∀ i, E i) → ℝ}
    (hf : IsBoundedMeasurable f) :
    ∫ x, coordInt P i f x ∂Measure.pi P = ∫ x, f x ∂Measure.pi P := by
  obtain ⟨hm, K, hK⟩ := hf
  exact EntropyMethod.integral_coordInt P i hm hK

/-- The entropy inequality in the proof of **Proposition 2.15.12** (pp. 369–370), for `θ > 0`:
with `α = 1/(1 + u)`, `D = e^θ − 1 − θ + (α/θ)θ²` and `N = 1 − e^θ + θe^θ`,
`(D + N) Ent(e^{θT}) ≤ Nθ(ασ² E e^{θT} + E T e^{θT})`. This is the book's inequality
`Ent(e^{θT})(1/g_{θ,α}(1) + 1) ≤ θασ² E e^{θT} + θ E T e^{θT}` multiplied by `N = D g_{θ,α}(1)`. -/
theorem SelfBoundingHyp.entropy_le (h : SelfBoundingHyp P T Ti S u σ2) {θ : ℝ} (hθ : 0 < θ) :
    ((exp θ - 1 - θ + 1 / (1 + u) / θ * θ ^ 2) + (1 - exp θ + θ * exp θ)) *
        entropy (Measure.pi P) (fun x => exp (θ * T x)) ≤
      (1 - exp θ + θ * exp θ) * (θ * (1 / (1 + u) * σ2 * ∫ x, exp (θ * T x) ∂Measure.pi P +
        ∫ x, T x * exp (θ * T x) ∂Measure.pi P)) := by
  classical
  have hu0 := h.u_nonneg
  set μ := Measure.pi P with hμ
  set α := 1 / (1 + u) with hα
  have hα0 : 0 ≤ α := by positivity
  have hαu : α * (1 + u) = 1 := by rw [hα]; field_simp
  set D := exp θ - 1 - θ + α / θ * θ ^ 2 with hDdef
  set N := 1 - exp θ + θ * exp θ with hNdef
  have hN : 0 ≤ N := one_sub_exp_add_mul_exp_nonneg θ
  have hD : 0 ≤ D := by
    have := Real.add_one_le_exp θ
    have : 0 ≤ α / θ * θ ^ 2 := by positivity
    rw [hDdef]; linarith
  obtain ⟨hTm, B, hB⟩ := h.bm_T
  -- the functions
  obtain ⟨Z, hZ⟩ : ∃ Z : (∀ i, E i) → ℝ, Z = fun x => exp (θ * T x) := ⟨_, rfl⟩
  obtain ⟨ei, hei⟩ : ∃ ei : Fin n → (∀ i, E i) → ℝ, ∀ i, ei i = fun x => exp (θ * Ti i x) :=
    ⟨_, fun _ => rfl⟩
  have hZbm : IsBoundedMeasurable Z := hZ ▸ ((IsBoundedMeasurable.const θ).mul h.bm_T).exp
  have heibm : ∀ i, IsBoundedMeasurable (ei i) := fun i =>
    (hei i) ▸ ((IsBoundedMeasurable.const θ).mul (h.bm_Ti i)).exp
  have hei_upd : ∀ i x a, ei i (Function.update x i a) = ei i x := fun i x a => by
    rw [hei i]; simp only [h.Ti_update]
  have hZc : ∀ x, Z x ∈ Icc (exp (-(θ * B))) (exp (θ * B)) := fun x => by
    rw [hZ]
    obtain ⟨h1, h2⟩ := abs_le.1 (hB x)
    constructor <;> refine exp_le_exp.2 ?_ <;> nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin n → (∀ i, E i) → ℝ,
      ∀ i, Q i = fun x => ei i x - Z x + θ * ((T x - Ti i x) * Z x) := ⟨_, fun _ => rfl⟩
  have hQbm : ∀ i, IsBoundedMeasurable (Q i) := fun i => (hQ i) ▸
    (((heibm i).sub hZbm).add ((IsBoundedMeasurable.const θ).mul (h.bm_T.sub
      (h.bm_Ti i) |>.mul hZbm)))
  obtain ⟨R, hR⟩ : ∃ R : Fin n → (∀ i, E i) → ℝ, ∀ i, R i = fun x =>
      Z x - ei i x - θ * (S i x * ei i x) + θ * α * (S i x ^ 2 * ei i x) := ⟨_, fun _ => rfl⟩
  have hS2bm : ∀ i, IsBoundedMeasurable fun x => S i x ^ 2 * ei i x := fun i => by
    simpa only [pow_two] using ((h.bm_S i).mul (h.bm_S i)).mul (heibm i)
  have hSebm : ∀ i, IsBoundedMeasurable fun x => S i x * ei i x := fun i => (h.bm_S i).mul (heibm i)
  have hRbm : ∀ i, IsBoundedMeasurable (R i) := fun i => (hR i) ▸
    (((hZbm.sub (heibm i)).sub ((IsBoundedMeasurable.const θ).mul (hSebm i))).add
      ((IsBoundedMeasurable.const (θ * α)).mul (hS2bm i)))
  have hTZbm : ∀ i, IsBoundedMeasurable fun x => (T x - Ti i x) * Z x := fun i =>
    (h.bm_T.sub (h.bm_Ti i)).mul hZbm
  -- (2.15.13): `Ent(e^{θT}) ≤ ∑ᵢ E Qᵢ`
  have hent_coord : ∀ i x, coordEntropy P i Z x ≤ coordInt P i (Q i) x := by
    intro i x
    unfold coordEntropy coordInt
    refine (entropy_le_integral (hZbm.1.comp (measurable_update x)) (exp_pos _) (fun a => hZc _)
      (exp_pos (θ * Ti i x))).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [hQ, hZ, hei, Function.comp_apply, log_exp, h.Ti_update]
    ring
  have hIV : entropy μ Z ≤ ∑ i, ∫ x, Q i x ∂μ := by
    refine (entropy_pi_le P hZbm.1 (exp_pos _) hZc).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← integral_coordInt_of_isBoundedMeasurable P i (hQbm i)]
    exact integral_mono (integrable_coordEntropy P i hZbm.1 (exp_pos _) hZc)
      (isBoundedMeasurable_coordInt P i (hQbm i)).integrable (hent_coord i)
  -- the pointwise bound
  have hpt : ∀ i x, D * Q i x ≤ N * R i x := fun i x => by
    have := pointwise_le hθ (h.S_le i x) (h.sub_le_one i x) (h.S_le_u i x) hα0 hαu
    rw [hQ i, hR i, hZ, hei i]
    convert this using 1 <;> ring
  -- `E Sᵢ e^{θTᵢ} ≥ 0`
  have hII : ∀ i, 0 ≤ ∫ x, S i x * ei i x ∂μ := fun i => by
    rw [← integral_coordInt_of_isBoundedMeasurable P i (hSebm i)]
    refine integral_nonneg fun x => ?_
    have e : (fun y => S i y * ei i y) = fun y => ei i y * S i y := funext fun y => mul_comm _ _
    rw [e, coordInt_mul_left P i (hei_upd i)]
    exact mul_nonneg (by rw [hei i]; exact (exp_pos _).le) (h.coordInt_S_nonneg i x)
  -- `e^{θTᵢ} ≤ Eᵢ e^{θT}` (Jensen)
  have hJensen : ∀ i x, ei i x ≤ coordInt P i Z x := fun i x => by
    have hTx : Integrable (fun a => T (Function.update x i a) - Ti i x) (P i) :=
      ((h.bm_T.sub (IsBoundedMeasurable.const (Ti i x))).1.comp (measurable_update x) |>
        fun hm => integrable_of_measurable_abs_le hm (C := B + |Ti i x|) fun a =>
          (abs_sub _ _).trans (add_le_add (hB _) le_rfl))
    have hpt' : ∀ a, ei i x + θ * ei i x * (T (Function.update x i a) - Ti i x) ≤
        Z (Function.update x i a) := fun a => by
      have := Real.add_one_le_exp (θ * (T (Function.update x i a) - Ti i x))
      have e : Z (Function.update x i a) =
          ei i x * exp (θ * (T (Function.update x i a) - Ti i x)) := by
        rw [hZ, hei i, ← exp_add]; ring_nf
      have hE : 0 < ei i x := by rw [hei i]; exact exp_pos _
      rw [e]; nlinarith
    have hS : ∫ a, S i (Function.update x i a) ∂P i ≤
        ∫ a, (T (Function.update x i a) - Ti i x) ∂P i := by
      refine integral_mono ((h.bm_S i).1.comp (measurable_update x) |> fun hm =>
        (h.bm_S i).2.elim fun K hK => integrable_of_measurable_abs_le hm fun a => hK _) hTx
        fun a => ?_
      have := h.S_le i (Function.update x i a)
      rw [h.Ti_update] at this
      exact this
    have h0 := h.coordInt_S_nonneg i x
    unfold coordInt at h0 ⊢
    have hle : ∫ a, (ei i x + θ * ei i x * (T (Function.update x i a) - Ti i x)) ∂P i ≤
        ∫ a, Z (Function.update x i a) ∂P i :=
      integral_mono ((integrable_const _).add (hTx.const_mul _))
        (hZbm.1.comp (measurable_update x) |> fun hm =>
          hZbm.2.elim fun K hK => integrable_of_measurable_abs_le hm fun a => hK _) hpt'
    rw [integral_add (integrable_const _) (hTx.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hle
    have hE : 0 < ei i x := by rw [hei i]; exact exp_pos _
    have : 0 ≤ θ * ei i x * ∫ a, (T (Function.update x i a) - Ti i x) ∂P i :=
      mul_nonneg (by positivity) (h0.trans hS)
    linarith
  -- `E Sᵢ² e^{θTᵢ} ≤ E (Eᵢ Sᵢ²) e^{θT}`
  have hg_upd : ∀ i x a, coordInt P i (fun y => S i y ^ 2) (Function.update x i a) =
      coordInt P i (fun y => S i y ^ 2) x := fun i x a => coordInt_update P i _ x a
  have hgbm : ∀ i, IsBoundedMeasurable (coordInt P i (fun y => S i y ^ 2)) := fun i =>
    (by simpa only [pow_two] using (h.bm_S i).mul (h.bm_S i) :
      IsBoundedMeasurable fun y => S i y ^ 2)
      |> isBoundedMeasurable_coordInt P i
  have hgZbm : ∀ i, IsBoundedMeasurable fun x => coordInt P i (fun y => S i y ^ 2) x * Z x :=
    fun i => (hgbm i).mul hZbm
  have hIII : ∀ i, ∫ x, S i x ^ 2 * ei i x ∂μ ≤
      ∫ x, coordInt P i (fun y => S i y ^ 2) x * Z x ∂μ := fun i => by
    rw [← integral_coordInt_of_isBoundedMeasurable P i (hS2bm i),
      ← integral_coordInt_of_isBoundedMeasurable P i (hgZbm i)]
    refine integral_mono (isBoundedMeasurable_coordInt P i (hS2bm i)).integrable
      (isBoundedMeasurable_coordInt P i (hgZbm i)).integrable fun x => ?_
    have e : (fun y => S i y ^ 2 * ei i y) = fun y => ei i y * S i y ^ 2 :=
      funext fun y => mul_comm _ _
    simp only
    rw [e, coordInt_mul_left P i (hei_upd i), coordInt_mul_left P i (hg_upd i)]
    have hg0 : 0 ≤ coordInt P i (fun y => S i y ^ 2) x :=
      integral_nonneg fun a => sq_nonneg _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hJensen i x) hg0
  -- linearity
  have hQlin : ∀ i, ∫ x, Q i x ∂μ = ∫ x, ei i x ∂μ - ∫ x, Z x ∂μ +
      θ * ∫ x, (T x - Ti i x) * Z x ∂μ := fun i => by
    rw [hQ i]
    rw [integral_add ((heibm i).sub hZbm).integrable ((hTZbm i).integrable.const_mul θ),
      integral_sub (heibm i).integrable hZbm.integrable, integral_const_mul]
  have hRlin : ∀ i, ∫ x, R i x ∂μ = ∫ x, Z x ∂μ - ∫ x, ei i x ∂μ -
      θ * ∫ x, S i x * ei i x ∂μ + θ * α * ∫ x, S i x ^ 2 * ei i x ∂μ := fun i => by
    rw [hR i]
    rw [integral_add
        (((hZbm.sub (heibm i)).sub ((IsBoundedMeasurable.const θ).mul (hSebm i))).integrable)
        ((hS2bm i).integrable.const_mul (θ * α)),
      integral_sub ((hZbm.sub (heibm i)).integrable) ((hSebm i).integrable.const_mul θ),
      integral_sub hZbm.integrable (heibm i).integrable, integral_const_mul, integral_const_mul]
  -- `∑ᵢ E (Eᵢ Sᵢ²) e^{θT} ≤ σ² E e^{θT}` and `∑ᵢ E (T − Tᵢ) e^{θT} ≤ E T e^{θT}`
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => by rw [hZ]; exact (exp_pos _).le
  have hsig : ∑ i, ∫ x, coordInt P i (fun y => S i y ^ 2) x * Z x ∂μ ≤ σ2 * ∫ x, Z x ∂μ := by
    rw [← integral_finsetSum _ fun i _ => (hgZbm i).integrable, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i _ => (hgZbm i).integrable)
      (hZbm.integrable.const_mul _) fun x => ?_
    simp only
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.sum_coordInt_sq_le x) (hZ0 x)
  have hTZ : ∑ i, ∫ x, (T x - Ti i x) * Z x ∂μ ≤ ∫ x, T x * Z x ∂μ := by
    rw [← integral_finsetSum _ fun i _ => (hTZbm i).integrable]
    refine integral_mono (integrable_finsetSum _ fun i _ => (hTZbm i).integrable)
      (h.bm_T.mul hZbm).integrable fun x => ?_
    simp only
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.sum_le x) (hZ0 x)
  -- assemble
  have hDQ : D * ∑ i, ∫ x, Q i x ∂μ ≤ N * ∑ i, ∫ x, R i x ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono ((hQbm i).integrable.const_mul _) ((hRbm i).integrable.const_mul _)
      (hpt i)
  have hsum : ∑ i, ∫ x, R i x ∂μ + ∑ i, ∫ x, Q i x ∂μ ≤
      θ * (α * (σ2 * ∫ x, Z x ∂μ) + ∫ x, T x * Z x ∂μ) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i, (∫ x, R i x ∂μ + ∫ x, Q i x ∂μ)
        ≤ ∑ i, (θ * α * ∫ x, coordInt P i (fun y => S i y ^ 2) x * Z x ∂μ +
            θ * ∫ x, (T x - Ti i x) * Z x ∂μ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hRlin i, hQlin i]
          have h2 := hII i
          have h3 := mul_le_mul_of_nonneg_left (hIII i) (by positivity : 0 ≤ θ * α)
          nlinarith
      _ = θ * (α * ∑ i, ∫ x, coordInt P i (fun y => S i y ^ 2) x * Z x ∂μ +
            ∑ i, ∫ x, (T x - Ti i x) * Z x ∂μ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          gcongr
  have hfin : (D + N) * entropy μ Z ≤ N * (θ * (α * (σ2 * ∫ x, Z x ∂μ) + ∫ x, T x * Z x ∂μ)) := by
    have h1 := mul_le_mul_of_nonneg_left hIV hD
    have h2 := mul_le_mul_of_nonneg_left hIV hN
    have h3 := mul_le_mul_of_nonneg_left hsum hN
    nlinarith
  subst hZ
  convert hfin using 2
  · simp only [mul_comm (T _)]
    ring_nf

end SelfBoundingEnt

section SelfBoundingMGF

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]
  {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]
  {T : (∀ i, E i) → ℝ} {Ti S : Fin n → (∀ i, E i) → ℝ} {u σ2 : ℝ}

/-- Under the hypotheses of Proposition 2.15.12, `ET ≥ 0`. -/
theorem SelfBoundingHyp.integral_nonneg (h : SelfBoundingHyp P T Ti S u σ2) :
    0 ≤ ∫ x, T x ∂Measure.pi P := by
  have hD : ∀ i, IsBoundedMeasurable fun x => T x - Ti i x := fun i => h.bm_T.sub (h.bm_Ti i)
  calc (0 : ℝ) ≤ ∑ i, ∫ x, (T x - Ti i x) ∂Measure.pi P := by
        refine Finset.sum_nonneg fun i _ => ?_
        rw [← integral_coordInt_of_isBoundedMeasurable P i (hD i)]
        refine MeasureTheory.integral_nonneg fun x => (h.coordInt_S_nonneg i x).trans ?_
        refine integral_mono ((h.bm_S i).1.comp (measurable_update x) |> fun hm =>
          (h.bm_S i).2.elim fun K hK => integrable_of_measurable_abs_le hm fun a => hK _)
          ((hD i).1.comp (measurable_update x) |> fun hm =>
          (hD i).2.elim fun K hK => integrable_of_measurable_abs_le hm fun a => hK _) fun a => ?_
        exact h.S_le i _
    _ = ∫ x, ∑ i, (T x - Ti i x) ∂Measure.pi P :=
        (integral_finsetSum _ fun i _ => (hD i).integrable).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun i _ => (hD i).integrable)
        h.bm_T.integrable h.sum_le

/-- Under the hypotheses of Proposition 2.15.12, `σ² ≥ 0`. -/
theorem SelfBoundingHyp.sigma2_nonneg (h : SelfBoundingHyp P T Ti S u σ2) : 0 ≤ σ2 := by
  have : Nonempty (∀ i, E i) := ⟨fun i => (nonempty_of_isProbabilityMeasure (P i)).some⟩
  obtain ⟨x⟩ := this
  exact (Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg fun a => sq_nonneg _).trans
    (h.sum_coordInt_sq_le x)

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- The hypotheses of Proposition 2.15.12 with `u` replaced by `min u 1` (since `Sᵢ ≤ T − Tᵢ ≤ 1`),
which can only improve the bound. The book makes this reduction at the start of the proof
(p. 369); the proof here does not need it: the parabola step (`parabola_le`) uses only
`α(1 + u) = 1`. -/
theorem SelfBoundingHyp.min_one (h : SelfBoundingHyp P T Ti S u σ2) :
    SelfBoundingHyp P T Ti S (min u 1) σ2 where
  bm_T := h.bm_T
  bm_Ti := h.bm_Ti
  bm_S := h.bm_S
  Ti_update := h.Ti_update
  S_le := h.S_le
  sub_le_one := h.sub_le_one
  coordInt_S_nonneg := h.coordInt_S_nonneg
  S_le_u i x := le_min (h.S_le_u i x) ((h.S_le i x).trans (h.sub_le_one i x))
  u_nonneg := le_min h.u_nonneg zero_le_one
  sum_le := h.sum_le
  sum_coordInt_sq_le := h.sum_coordInt_sq_le

/-- The Laplace transform bound in the proof of **Proposition 2.15.12** (pp. 370–371):
`log E e^{θ(T − ET)} ≤ vψ(θ)` for `θ > 0`, with `v = (1 + u)ET + σ²` and
`ψ(θ) = e^θ − 1 − θ`. The book solves the differential inequality through Problem 2.15.7, whose
integrability condition fails here (`g/f ∼ 1/θ` at `0`); the proof below uses instead the exact
integrating factor `1/D(θ)`, `D(θ) = e^θ − 1 − θ + αθ`, and the bound `log E e^{θ(T − ET)} =
O(θ²)` at `0` (Hoeffding's lemma). -/
theorem SelfBoundingHyp.log_mgf_le (h : SelfBoundingHyp P T Ti S u σ2) {θ : ℝ} (hθ : 0 < θ) :
    log (mgf (fun x => T x - ∫ y, T y ∂Measure.pi P) (Measure.pi P) θ) ≤
      ((1 + u) * ∫ y, T y ∂Measure.pi P + σ2) * (exp θ - 1 - θ) := by
  classical
  have hu0 := h.u_nonneg
  set μ := Measure.pi P with hμ
  set m := ∫ y, T y ∂μ with hm
  set X : (∀ i, E i) → ℝ := fun x => T x - m with hX
  set α := 1 / (1 + u) with hα
  have hα0 : 0 < α := by positivity
  have hαu : α * (1 + u) = 1 := by rw [hα]; field_simp
  set v := (1 + u) * m + σ2 with hv
  have hv0 : 0 ≤ v := by
    have := h.integral_nonneg; have := h.sigma2_nonneg
    rw [hv]; positivity
  have hαv : α * v = m + α * σ2 := by
    rw [hv, mul_add, ← mul_assoc, hαu, one_mul]
  obtain ⟨hTm, B, hB⟩ := h.bm_T
  have hXbm : IsBoundedMeasurable X := h.bm_T.sub (IsBoundedMeasurable.const m)
  have hexpX : ∀ t : ℝ, IsBoundedMeasurable fun x => exp (t * X x) := fun t =>
    ((IsBoundedMeasurable.const t).mul hXbm).exp
  have hint : ∀ t : ℝ, Integrable (fun x => exp (t * X x)) μ := fun t => (hexpX t).integrable
  have hset : integrableExpSet X μ = univ := by
    ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]; exact hint t
  have hF : ∀ t, HasDerivAt (mgf X μ) (∫ x, X x * exp (t * X x) ∂μ) t := fun t =>
    hasDerivAt_mgf (by rw [hset, interior_univ]; exact mem_univ t)
  have hFpos : ∀ t, 0 < mgf X μ t := fun t => mgf_pos (hint t)
  set G : ℝ → ℝ := fun t => ∫ x, X x * exp (t * X x) ∂μ with hG
  -- the differential inequality (★): `D(t) L'(t) ≤ (e^t − 1 + α) L(t) + αvN(t)`
  have hstar : ∀ t, 0 < t → (exp t - 1 - t + α * t) * (G t / mgf X μ t) ≤
      (exp t - 1 + α) * log (mgf X μ t) + α * v * (1 - exp t + t * exp t) := by
    intro t ht
    have hE := h.entropy_le ht
    rw [← hα] at hE
    set F := mgf X μ t with hFdef
    have hF0 := hFpos t
    set c := exp (t * m) with hc
    have hc0 : 0 < c := exp_pos _
    have hXGi : Integrable (fun x => X x * exp (t * X x)) μ := (hXbm.mul (hexpX t)).integrable
    have e1 : ∀ x, exp (t * T x) = c * exp (t * X x) := fun x => by
      rw [hc, ← exp_add]; congr 1; simp only [hX]; ring
    have hI : ∫ x, exp (t * T x) ∂μ = c * F := by
      simp_rw [e1]; rw [integral_const_mul]; rfl
    have hJ : ∫ x, T x * exp (t * T x) ∂μ = c * (G t + m * F) := by
      have : ∀ x, T x * exp (t * T x) = c * (X x * exp (t * X x) + m * exp (t * X x)) :=
        fun x => by rw [e1]; simp only [hX]; ring
      simp_rw [this]
      rw [integral_const_mul, integral_add hXGi ((hint t).const_mul m), integral_const_mul]
      rfl
    have hEnt : entropy μ (fun x => exp (t * T x)) = c * (t * G t - F * log F) := by
      unfold entropy
      simp only [log_exp]
      have : ∀ x, exp (t * T x) * (t * T x) = t * (T x * exp (t * T x)) := fun x => by ring
      simp_rw [this]
      rw [integral_const_mul, hJ, hI, log_mul hc0.ne' hF0.ne', hc, log_exp]
      ring
    rw [hEnt, hI, hJ] at hE
    -- divide by `c` and `t`
    have hDN : exp t - 1 - t + α / t * t ^ 2 + (1 - exp t + t * exp t) =
        t * (exp t - 1 + α) := by field_simp; ring
    rw [hDN] at hE
    have hE2 : (exp t - 1 + α) * (t * G t - F * log F) ≤
        (1 - exp t + t * exp t) * (α * σ2 * F + (G t + m * F)) := by
      have h1 : t * c * ((exp t - 1 + α) * (t * G t - F * log F)) ≤
          t * c * ((1 - exp t + t * exp t) * (α * σ2 * F + (G t + m * F))) := by
        nlinarith [hE]
      exact le_of_mul_le_mul_left h1 (by positivity)
    rw [div_eq_mul_inv]
    have hFi : F * F⁻¹ = 1 := mul_inv_cancel₀ hF0.ne'
    have key : (exp t - 1 - t + α * t) * G t ≤
        (exp t - 1 + α) * (F * log F) + α * v * (1 - exp t + t * exp t) * F := by
      rw [hαv]; nlinarith [hE2]
    have := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hF0.le)
    calc (exp t - 1 - t + α * t) * (G t * F⁻¹) = (exp t - 1 - t + α * t) * G t * F⁻¹ := by
          ring
      _ ≤ ((exp t - 1 + α) * (F * log F) + α * v * (1 - exp t + t * exp t) * F) * F⁻¹ := this
      _ = _ := by
          rw [show ((exp t - 1 + α) * (F * log F) + α * v * (1 - exp t + t * exp t) * F) * F⁻¹ =
            ((exp t - 1 + α) * log F + α * v * (1 - exp t + t * exp t)) * (F * F⁻¹) by ring,
            hFi, mul_one]
  -- the function `Φ = (L − vψ)/D` is nonincreasing on `(0, ∞)`
  have hDpos : ∀ t, 0 < t → 0 < exp t - 1 - t + α * t := fun t ht => by
    have := Real.add_one_le_exp t; have := mul_pos hα0 ht; linarith
  set Φ : ℝ → ℝ := fun t =>
    (log (mgf X μ t) - v * (exp t - 1 - t)) / (exp t - 1 - t + α * t) with hΦ
  set Φ' : ℝ → ℝ := fun t =>
    ((G t / mgf X μ t - v * (exp t - 1)) * (exp t - 1 - t + α * t) -
      (log (mgf X μ t) - v * (exp t - 1 - t)) * (exp t - 1 + α)) /
        (exp t - 1 - t + α * t) ^ 2 with hΦ'
  have hΦd : ∀ t, 0 < t → HasDerivAt Φ (Φ' t) t := fun t ht => by
    have hL : HasDerivAt (fun t => log (mgf X μ t)) (G t / mgf X μ t) t :=
      (hF t).log (hFpos t).ne'
    have hψ : HasDerivAt (fun t : ℝ => v * (exp t - 1 - t)) (v * (exp t - 1)) t := by
      have := (((hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub
        (hasDerivAt_id t)).const_mul v
      convert this using 1 <;> simp
    have hDd : HasDerivAt (fun t : ℝ => exp t - 1 - t + α * t) (exp t - 1 + α) t := by
      have := (((hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub
        (hasDerivAt_id t)).add ((hasDerivAt_id t).const_mul α)
      convert this using 1
      · funext y; simp
      · simp
    exact (hL.sub hψ).div hDd (hDpos t ht).ne'
  have hanti : AntitoneOn Φ (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := Φ') (convex_Ioi 0) ?_ ?_ ?_
    · intro t ht; exact (hΦd t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht; exact (hΦd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hs := hstar t ht
      have hid : v * (exp t - 1) * (exp t - 1 - t + α * t) -
          v * (exp t - 1 - t) * (exp t - 1 + α) = α * v * (1 - exp t + t * exp t) := by ring
      nlinarith [hs, hid]
  -- `Φ(ε) ≤ Kε/(2α)` near `0` by Hoeffding's lemma
  have hXc : ∀ x, T x ∈ Icc (-B) B := fun x => abs_le.1 (hB x)
  have hH := hasSubgaussianMGF_of_mem_Icc (μ := μ) hTm.aemeasurable
    (Filter.Eventually.of_forall hXc)
  set K : ℝ := (((‖B - -B‖₊ / 2) ^ 2 : NNReal) : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hsmall : ∀ ε, 0 < ε → Φ ε ≤ K * ε / (2 * α) := fun ε hε => by
    have hmgf : mgf X μ ε ≤ exp (K * ε ^ 2 / 2) := hH.mgf_le ε
    have hL : log (mgf X μ ε) ≤ K * ε ^ 2 / 2 := by
      rw [← log_exp (K * ε ^ 2 / 2)]; exact log_le_log (hFpos ε) hmgf
    have hψ : 0 ≤ v * (exp ε - 1 - ε) :=
      mul_nonneg hv0 (by have := Real.add_one_le_exp ε; linarith)
    have hD := hDpos ε hε
    have hDge : α * ε ≤ exp ε - 1 - ε + α * ε := by have := Real.add_one_le_exp ε; linarith
    simp only [hΦ]
    rw [div_le_div_iff₀ hD (by positivity)]
    have h1 : (log (mgf X μ ε) - v * (exp ε - 1 - ε)) * (2 * α) ≤ K * ε ^ 2 * α := by
      nlinarith
    have h2 : K * ε ^ 2 * α ≤ K * ε * (exp ε - 1 - ε + α * ε) := by
      have := mul_le_mul_of_nonneg_left hDge (mul_nonneg hK0 hε.le)
      nlinarith
    linarith
  -- conclude `Φ(θ) ≤ 0`
  have hΦθ : Φ θ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set ε := min (θ / 2) (Φ θ * α / (K + 1)) with hε
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hεθ : ε ≤ θ := (min_le_left _ _).trans (by linarith)
    have h1 := hanti (mem_Ioi.2 hε0) (mem_Ioi.2 hθ) hεθ
    have h2 := hsmall ε hε0
    have h3 : K * ε / (2 * α) < Φ θ := by
      rw [div_lt_iff₀ (by positivity)]
      have : ε ≤ Φ θ * α / (K + 1) := min_le_right _ _
      have h4 : K * ε ≤ K * (Φ θ * α / (K + 1)) := mul_le_mul_of_nonneg_left this hK0
      have h5 : K * (Φ θ * α / (K + 1)) < Φ θ * (2 * α) := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hpos hα0]
      linarith
    linarith
  have hD := hDpos θ hθ
  simp only [hΦ] at hΦθ
  have := (div_nonpos_iff.1 hΦθ)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

/-- The Laplace transform bound of **Proposition 2.15.12** (pp. 370–371): under
`SelfBoundingHyp`, for every `θ ≥ 0`, `E e^{θ(T − ET)} ≤ exp(vψ(θ))` with
`v = (1 + u)ET + σ²` and `ψ(θ) = e^θ − 1 − θ`. -/
theorem SelfBoundingHyp.mgf_le (h : SelfBoundingHyp P T Ti S u σ2) {θ : ℝ} (hθ : 0 ≤ θ) :
    mgf (fun x => T x - ∫ y, T y ∂Measure.pi P) (Measure.pi P) θ ≤
      exp (((1 + u) * ∫ y, T y ∂Measure.pi P + σ2) * (exp θ - 1 - θ)) := by
  rcases hθ.eq_or_lt with rfl | hθ
  · simp
  have hint : Integrable (fun x => exp (θ * (T x - ∫ y, T y ∂Measure.pi P))) (Measure.pi P) :=
    (((IsBoundedMeasurable.const θ).mul (h.bm_T.sub (IsBoundedMeasurable.const _))).exp).integrable
  have h1 := h.log_mgf_le hθ
  rw [← exp_log (mgf_pos hint)]
  exact exp_le_exp.2 h1

end SelfBoundingMGF

section SelfBoundingTail

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]
  {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]
  {T : (∀ i, E i) → ℝ} {Ti S : Fin n → (∀ i, E i) → ℝ} {u σ2 : ℝ}

/-- The Chernoff step with Bennett's function: if `E e^{θX} ≤ exp(vψ(θ))` for all `θ ≥ 0`
(`ψ(θ) = e^θ − 1 − θ`, `v ≥ 0`, `e^{θX}` integrable), then `P(X ≥ t) ≤ exp(−v h(1 + t/v))` for
`t ≥ 0`, with `h` as in (2.15.4) (for `v = 0` the right side is `1`). -/
theorem measureReal_ge_le_of_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hint : ∀ θ, Integrable (fun ω => exp (θ * X ω)) μ)
    {v : ℝ} (hv : 0 ≤ v) (hmgf : ∀ θ, 0 ≤ θ → mgf X μ θ ≤ exp (v * (exp θ - 1 - θ)))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ X ω} ≤ exp (-v * Talagrand.bennettH (1 + t / v)) := by
  have hle1 : μ.real {ω | t ≤ X ω} ≤ 1 := by
    calc μ.real {ω | t ≤ X ω} ≤ μ.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  rcases hv.eq_or_lt with rfl | hv
  · simp
  rcases ht.eq_or_lt with rfl | ht
  · simp [Talagrand.bennettH]
  set θ := log (1 + t / v) with hθ
  have h1 : 1 < 1 + t / v := by have : 0 < t / v := div_pos ht hv; linarith
  have hθ0 : 0 < θ := log_pos h1
  have hexp : exp θ = 1 + t / v := exp_log (by linarith)
  refine (measure_ge_le_exp_mul_mgf t hθ0.le (hint θ)).trans ?_
  calc exp (-θ * t) * mgf X μ θ ≤ exp (-θ * t) * exp (v * (exp θ - 1 - θ)) :=
        mul_le_mul_of_nonneg_left (hmgf θ hθ0.le) (exp_pos _).le
    _ = exp (-v * Talagrand.bennettH (1 + t / v)) := by
        rw [← exp_add]
        congr 1
        rw [hexp, Talagrand.bennettH, ← hθ]
        field_simp
        ring

/-- **Proposition 2.15.12** (p. 369): under `SelfBoundingHyp` (with `T`, `Tᵢ`, `Sᵢ` bounded and
the conditions required pointwise; see `SelfBoundingHyp`), for `v = (1 + u)ET + σ²` and every
`t ≥ 0`, `P(T − ET ≥ t) ≤ exp(−v h(1 + t/v))`. (For `v = 0` the right side is `1`; the
book's `v > 0` case is the substance.) -/
theorem SelfBoundingHyp.measureReal_ge_le (h : SelfBoundingHyp P T Ti S u σ2) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (∫ y, T y ∂Measure.pi P) + t ≤ T x} ≤
      exp (-((1 + u) * ∫ y, T y ∂Measure.pi P + σ2) *
        Talagrand.bennettH (1 + t / ((1 + u) * ∫ y, T y ∂Measure.pi P + σ2))) := by
  have hv : 0 ≤ (1 + u) * ∫ y, T y ∂Measure.pi P + σ2 := by
    have := h.integral_nonneg; have := h.sigma2_nonneg; have := h.u_nonneg; positivity
  have hset : {x | (∫ y, T y ∂Measure.pi P) + t ≤ T x} =
      {x | t ≤ T x - ∫ y, T y ∂Measure.pi P} := by
    ext x; simp only [mem_ofPred_eq]; constructor <;> intro hx <;> linarith
  rw [hset]
  exact measureReal_ge_le_of_mgf_le
    (fun θ => (((IsBoundedMeasurable.const θ).mul
      (h.bm_T.sub (IsBoundedMeasurable.const _))).exp).integrable) hv
    (fun θ hθ => h.mgf_le hθ) ht

end SelfBoundingTail

end EmpiricalProcess.EntropyMethod
