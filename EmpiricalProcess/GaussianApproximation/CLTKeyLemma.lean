/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLT
import Mathlib.Probability.Independence.Integration

/-!
# Components of the key lemma of [CCK17]

Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.
* [CCK13] the same authors (2013), Gaussian approximations and multiplier bootstrap for maxima of
  sums of high-dimensional random vectors, *Ann. Statist.* 41(6), 2786–2819 (cited by [CCK17]
  for (22)–(24); not checked against a local copy).

Locators checked against a local copy of [CCK17]: `Lₙ`, `Mₙ(φ)` and (5), p. 2312; Theorem 2.1,
p. 2313; Lemma 5.1 and `ϱₙ`, p. 2322; Corollary 5.1, p. 2323; Lemma B.1, (18)–(20), p. 2324,
with proof p. 2325; proof of Lemma 5.1 from p. 2325: the smooth maximum `F_β`, `m = g ∘ F_β`,
p. 2325; (22)–(24), (25), p. 2326; the Slepian interpolant `Z(t)`, (27), the decomposition
`E[Iₙ] = ½(I + II + III)` and `I = II = 0`, pp. 2326–2327; the truncation `χᵢ` and the bounds on
`III₂`, `III₁`, (28)–(31), pp. 2327–2330; Step 2, pp. 2330–2331; proof of Theorem 2.1,
pp. 2331–2332.

[CCK17] proves Lemma 5.1 (the `n^{-1/6}` key lemma) by a Slepian–Stein interpolation with
leave-one-out and truncation, and then Theorem 2.1 by solving the resulting self-referential
inequality. This file proves separate components of that argument, each at the generality its
proof needs; the full argument (Lemma 5.1, Corollary 5.1 and Theorem 2.1) is assembled in
`EmpiricalProcess.GaussianApproximation.CLTRate`.

## Main results

1. **Chebyshev's association inequality** ([CCK17], Lemma B.1):
   `integral_mul_integral_le_of_similarlyOrdered` (`E f E g ≤ E[f g]` for similarly ordered
   `f, g`, which contains (18)), `integral_mul_integral_le_of_monotone` ((18)),
   `integral_mul_le_add_of_monotone` ((20), no independence), and
   `integral_mul_integral_le_add_of_indepFun` ((19)).
2. **A stable majorant of the third partials of `g ∘ F_β`** ([CCK17], (22)–(24)): `thirdMaj`
   with `abs_comp_thirdPartial_le_thirdMaj` ((22)), `sum_thirdMaj` ((23), as the identity
   `∑ Uⱼₖₗ = M₃ + 6 M₂ β + 6 M₁ β²`), and `thirdMaj_add_le`, `thirdMaj_le_add` ((24) with the
   constant `e⁶`: `e^{-6} U(w) ≤ U(w + w') ≤ e⁶ U(w)` for `maxⱼ |w'ⱼ| ≤ β⁻¹`).
3. **Leave-one-out Taylor step** ([CCK17], Step 1 of the proof of Lemma 5.1): `abs_D1_taylor_le`
   (the second-order expansion of `∑ᵢ ∂ᵢm(w + u) vᵢ`, remainder controlled on the segment) and
   `abs_integral_D1_mul_le`: for `W` independent of `(U, V)`, `E V = 0`, `E[V Uᵀ] = 0`, and a
   majorant `G` stable on `‖u‖ ≤ r`,
   `|E ∑ᵢ ∂ᵢm(W + U) Vᵢ| ≤ ½ ∑ᵢⱼₖ E Gᵢⱼₖ(W) E[|VᵢUⱼUₖ|; ‖U‖ ≤ r] + (C3/2) E[‖V‖‖U‖²; ‖U‖ > r]`
   (`I = II = 0`, and the two parts of `III`). `abs_integral_stepD1_mul_le` specializes it to the
   smoothed indicator `smoothStep e c ∘ F_β(· − y)` with `r = β⁻¹` and `G = e⁶ U(π(· − y))`.
4. **Solving the self-referential bound** ([CCK17], proof of Theorem 2.1): `le_rate_of_selfBound`
   turns an inequality of the form of Lemma 5.1 / Corollary 5.1,
   `ϱ ≤ K(φ² ℓ²/√n (φ L ϱ + L √ℓ + φ M(φ)) + √ℓ/φ)` for all `φ ≥ 1`, into
   `ϱ ≤ 5K² ((L² ℓ⁷/n)^{1/6} + M(φₙ/2)/L)` with `φₙ = K⁻¹ (L² ℓ⁴/n)^{-1/6}`.

## Deviations and conventions (the library's own)

* `thirdMaj` is an explicit choice of `Uⱼₖₗ` (the termwise majorant of the formula
  `GaussianApprox.comp_thirdPartial`); [CCK17] takes `Uⱼₖₗ` from [CCK13], Lemmas A.5–A.6. The
  stability constant `e⁶` and the constant `5K²` are the library's own.
* In `abs_integral_D1_mul_le` the truncation is on `U` (the summand being replaced); [CCK17]
  truncates `Xᵢ, Yᵢ, Wᵢ` by `χᵢ`. The hypotheses `E V = 0`, `E[V Uᵀ] = 0` are what make `I` and
  `II` vanish; in [CCK17] they follow from the matching of first and second moments.
* Lemma B.1, (18) is proved for similarly ordered functions (no monotonicity or nonnegativity
  needed); (19)–(20) for nondecreasing nonnegative functions on any linear order.

## Formalized elsewhere

* The Slepian interpolant (in angular form), (26)–(27), the localization `h(·, t)` of (25),
  (29)–(31), the truncation to `Lₙ`, `Mₙ(φ)`, Step 2, Lemma 5.1, Corollary 5.1 and Theorem 2.1:
  `EmpiricalProcess.GaussianApproximation.CLTRate`.

## Not formalized

* Proposition 2.1 and Lemma C.1 of [CCK17].
-/

namespace EmpiricalProcess
namespace HighDimCLTKeyLemma

open MeasureTheory ProbabilityTheory Real Set GaussianApprox
open scoped ENNReal NNReal

/-! ### Chebyshev's association inequality ([CCK17], Lemma B.1) -/

section Association

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Chebyshev's inequality for similarly ordered functions.** If `f, g : Ω → ℝ` are similarly
ordered, `(f ω − f ω')(g ω − g ω') ≥ 0` for all `ω, ω'`, and `f`, `g`, `f g` are integrable,
then `E f · E g ≤ E[f g]`. This contains [CCK17], Lemma B.1, (18), p. 2324 (take
`f = φ₁ ∘ ξ`, `g = φ₂ ∘ ξ` with `φ₁, φ₂` nondecreasing; see
`integral_mul_integral_le_of_monotone`). The proof integrates the hypothesis over `P ⊗ P`. -/
theorem integral_mul_integral_le_of_similarlyOrdered {f g : Ω → ℝ}
    (hso : ∀ ω ω', 0 ≤ (f ω - f ω') * (g ω - g ω')) (hf : Integrable f P)
    (hg : Integrable g P) (hfg : Integrable (fun ω => f ω * g ω) P) :
    (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P ≤ ∫ ω, f ω * g ω ∂P := by
  have one : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  set A : Ω × Ω → ℝ := fun z => (f z.1 * g z.1) * 1
  set B : Ω × Ω → ℝ := fun z => f z.1 * g z.2
  set C : Ω × Ω → ℝ := fun z => g z.1 * f z.2
  set D : Ω × Ω → ℝ := fun z => 1 * (f z.2 * g z.2)
  have i1 : Integrable A (P.prod P) := hfg.mul_prod one
  have i2 : Integrable B (P.prod P) := hf.mul_prod hg
  have i3 : Integrable C (P.prod P) := hg.mul_prod hf
  have i4 : Integrable D (P.prod P) := one.mul_prod hfg
  have hpos : 0 ≤ ∫ z, (f z.1 - f z.2) * (g z.1 - g z.2) ∂(P.prod P) :=
    integral_nonneg fun z => hso z.1 z.2
  have e : (fun z : Ω × Ω => (f z.1 - f z.2) * (g z.1 - g z.2))
      = fun z => A z - B z - C z + D z := by
    funext z; simp only [A, B, C, D]; ring
  have i12 : Integrable (fun z => A z - B z) (P.prod P) := i1.sub i2
  have i123 : Integrable (fun z => A z - B z - C z) (P.prod P) := i12.sub i3
  rw [e, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2] at hpos
  have eA : ∫ z, A z ∂(P.prod P) = ∫ ω, f ω * g ω ∂P := by
    have := integral_prod_mul (μ := P) (ν := P) (fun ω => f ω * g ω) (fun _ => (1 : ℝ))
    simpa [A] using this
  have eB : ∫ z, B z ∂(P.prod P) = (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P := integral_prod_mul f g
  have eC : ∫ z, C z ∂(P.prod P) = (∫ ω, g ω ∂P) * ∫ ω, f ω ∂P := integral_prod_mul g f
  have eD : ∫ z, D z ∂(P.prod P) = ∫ ω, f ω * g ω ∂P := by
    have := integral_prod_mul (μ := P) (ν := P) (fun _ => (1 : ℝ)) (fun ω => f ω * g ω)
    simpa [D] using this
  rw [eA, eB, eC, eD] at hpos
  nlinarith

/-- [CCK17], Lemma B.1, (18), p. 2324 (Chebyshev's association inequality): for nondecreasing
`φ₁, φ₂` on a linearly ordered space and a random variable `ξ`, `E φ₁(ξ) E φ₂(ξ) ≤
E φ₁(ξ)φ₂(ξ)`, provided the three expectations exist. Nonnegativity of `φᵢ` is not needed. -/
theorem integral_mul_integral_le_of_monotone {α : Type*} [LinearOrder α] {φ₁ φ₂ : α → ℝ}
    (h₁ : Monotone φ₁) (h₂ : Monotone φ₂) {ξ : Ω → α}
    (hf : Integrable (fun ω => φ₁ (ξ ω)) P) (hg : Integrable (fun ω => φ₂ (ξ ω)) P)
    (hfg : Integrable (fun ω => φ₁ (ξ ω) * φ₂ (ξ ω)) P) :
    (∫ ω, φ₁ (ξ ω) ∂P) * ∫ ω, φ₂ (ξ ω) ∂P ≤ ∫ ω, φ₁ (ξ ω) * φ₂ (ξ ω) ∂P := by
  refine integral_mul_integral_le_of_similarlyOrdered (fun ω ω' => ?_) hf hg hfg
  rcases le_total (ξ ω) (ξ ω') with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (h₁ h)) (sub_nonpos.2 (h₂ h))
  · exact mul_nonneg (sub_nonneg.2 (h₁ h)) (sub_nonneg.2 (h₂ h))

/-- Pointwise form of [CCK17], Lemma B.1, (20): for nondecreasing nonnegative `φ₁, φ₂`,
`φ₁(a) φ₂(b) ≤ φ₁(a) φ₂(a) + φ₁(b) φ₂(b)`. -/
lemma mul_le_add_of_monotone {α : Type*} [LinearOrder α] {φ₁ φ₂ : α → ℝ} (h₁ : Monotone φ₁)
    (h₂ : Monotone φ₂) (h₁0 : ∀ t, 0 ≤ φ₁ t) (h₂0 : ∀ t, 0 ≤ φ₂ t) (a b : α) :
    φ₁ a * φ₂ b ≤ φ₁ a * φ₂ a + φ₁ b * φ₂ b := by
  rcases le_total a b with h | h
  · have := mul_le_mul_of_nonneg_right (h₁ h) (h₂0 b)
    nlinarith [mul_nonneg (h₁0 a) (h₂0 a)]
  · have := mul_le_mul_of_nonneg_left (h₂ h) (h₁0 a)
    nlinarith [mul_nonneg (h₁0 b) (h₂0 b)]

omit [IsProbabilityMeasure P] in
/-- [CCK17], Lemma B.1, (20), p. 2324: for nondecreasing nonnegative `φ₁, φ₂` and random
variables `ξ₁, ξ₂` (no independence),
`E φ₁(ξ₁)φ₂(ξ₂) ≤ E φ₁(ξ₁)φ₂(ξ₁) + E φ₁(ξ₂)φ₂(ξ₂)`, provided the expectations exist. -/
theorem integral_mul_le_add_of_monotone {α : Type*} [LinearOrder α] {φ₁ φ₂ : α → ℝ}
    (h₁ : Monotone φ₁) (h₂ : Monotone φ₂) (h₁0 : ∀ t, 0 ≤ φ₁ t) (h₂0 : ∀ t, 0 ≤ φ₂ t)
    {ξ₁ ξ₂ : Ω → α} (h12 : Integrable (fun ω => φ₁ (ξ₁ ω) * φ₂ (ξ₂ ω)) P)
    (h11 : Integrable (fun ω => φ₁ (ξ₁ ω) * φ₂ (ξ₁ ω)) P)
    (h22 : Integrable (fun ω => φ₁ (ξ₂ ω) * φ₂ (ξ₂ ω)) P) :
    ∫ ω, φ₁ (ξ₁ ω) * φ₂ (ξ₂ ω) ∂P
      ≤ ∫ ω, φ₁ (ξ₁ ω) * φ₂ (ξ₁ ω) ∂P + ∫ ω, φ₁ (ξ₂ ω) * φ₂ (ξ₂ ω) ∂P := by
  rw [← integral_add h11 h22]
  exact integral_mono h12 (h11.add h22) fun ω =>
    mul_le_add_of_monotone h₁ h₂ h₁0 h₂0 (ξ₁ ω) (ξ₂ ω)

omit [IsProbabilityMeasure P] in
/-- [CCK17], Lemma B.1, (19), p. 2324: for nondecreasing nonnegative measurable `φ₁, φ₂` and
independent `ξ₁, ξ₂`, `E φ₁(ξ₁) E φ₂(ξ₂) ≤ E φ₁(ξ₁)φ₂(ξ₁) + E φ₁(ξ₂)φ₂(ξ₂)`. -/
theorem integral_mul_integral_le_add_of_indepFun {α : Type*} [LinearOrder α]
    [MeasurableSpace α] {φ₁ φ₂ : α → ℝ} (h₁ : Monotone φ₁) (h₂ : Monotone φ₂)
    (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂) (h₁0 : ∀ t, 0 ≤ φ₁ t) (h₂0 : ∀ t, 0 ≤ φ₂ t)
    {ξ₁ ξ₂ : Ω → α} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hind : IndepFun ξ₁ ξ₂ P)
    (hf : Integrable (fun ω => φ₁ (ξ₁ ω)) P) (hg : Integrable (fun ω => φ₂ (ξ₂ ω)) P)
    (h11 : Integrable (fun ω => φ₁ (ξ₁ ω) * φ₂ (ξ₁ ω)) P)
    (h22 : Integrable (fun ω => φ₁ (ξ₂ ω) * φ₂ (ξ₂ ω)) P) :
    (∫ ω, φ₁ (ξ₁ ω) ∂P) * ∫ ω, φ₂ (ξ₂ ω) ∂P
      ≤ ∫ ω, φ₁ (ξ₁ ω) * φ₂ (ξ₁ ω) ∂P + ∫ ω, φ₁ (ξ₂ ω) * φ₂ (ξ₂ ω) ∂P := by
  have hi : IndepFun (fun ω => φ₁ (ξ₁ ω)) (fun ω => φ₂ (ξ₂ ω)) P := hind.comp hm₁ hm₂
  have he := hi.integral_fun_mul_eq_mul_integral (hm₁.comp hξ₁).aestronglyMeasurable
    (hm₂.comp hξ₂).aestronglyMeasurable
  have h12 : Integrable (fun ω => φ₁ (ξ₁ ω) * φ₂ (ξ₂ ω)) P := hi.integrable_mul hf hg
  rw [← he]
  exact integral_mul_le_add_of_monotone h₁ h₂ h₁0 h₂0 h12 h11 h22

end Association

/-! ### A stable majorant of the third partials of `g ∘ F_β` ([CCK17], (22)–(24)) -/

section Majorant

variable {p : ℕ}

/-- Majorant of `|wⱼₖ| = |πⱼ δⱼₖ − πⱼ πₖ|`: `πⱼ δⱼₖ + πⱼ πₖ` (the library's own). -/
def wMaj (r : Fin p → ℝ) (j k : Fin p) : ℝ :=
  (if j = k then r j else 0) + r j * r k

/-- Majorant of `|qⱼₖₗ|` (`softMaxQ`), term by term (the library's own). -/
def qMaj (r : Fin p → ℝ) (j k l : Fin p) : ℝ :=
  (if j = l ∧ j = k then r j else 0) + (if j = k then r j * r l else 0)
    + (if j = l then r j * r k else 0) + (if k = l then r j * r k else 0)
    + 2 * (r j * r k * r l)

/-- The majorant `Uⱼₖₗ` of [CCK17], (22)–(24), p. 2326, of the third partials of `g ∘ F_β` with
`|g'| ≤ M₁`, `|g''| ≤ M₂`, `|g'''| ≤ M₃`, as a function of the weight vector `r = π(w)`:
`M₃ πⱼπₖπₗ + M₂ β (w̄ⱼₖπₗ + w̄ⱼₗπₖ + w̄ₖₗπⱼ) + M₁ β² q̄ⱼₖₗ` with `w̄ = wMaj`, `q̄ = qMaj`.
[CCK17] takes `Uⱼₖₗ` from [CCK13], Lemmas A.5 and A.6 (not checked); this explicit choice is the
library's own. -/
def thirdMaj (M₁ M₂ M₃ β : ℝ) (r : Fin p → ℝ) (j k l : Fin p) : ℝ :=
  M₃ * (r j * r k * r l) + M₂ * β * (wMaj r j k * r l + wMaj r j l * r k + wMaj r k l * r j)
    + M₁ * β ^ 2 * qMaj r j k l

variable {r : Fin p → ℝ}

lemma abs_softMaxW_le (h0 : ∀ j, 0 ≤ r j) (j k : Fin p) : |softMaxW r j k| ≤ wMaj r j k := by
  unfold softMaxW wMaj
  refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · split_ifs <;> simp [abs_of_nonneg (h0 j)]
  · exact abs_of_nonneg (mul_nonneg (h0 j) (h0 k))

lemma abs_softMaxQ_le (h0 : ∀ j, 0 ≤ r j) (j k l : Fin p) :
    |softMaxQ r j k l| ≤ qMaj r j k l := by
  have e1 : |(if j = l ∧ j = k then r j else 0)| = (if j = l ∧ j = k then r j else 0) := by
    split_ifs <;> simp [abs_of_nonneg (h0 j)]
  have e2 : |(if j = k then r j * r l else 0)| = (if j = k then r j * r l else 0) := by
    split_ifs <;> simp [abs_of_nonneg (mul_nonneg (h0 j) (h0 l))]
  have e3 : |(if j = l then r j * r k else 0)| = (if j = l then r j * r k else 0) := by
    split_ifs <;> simp [abs_of_nonneg (mul_nonneg (h0 j) (h0 k))]
  have e4 : |(if k = l then r j * r k else 0)| = (if k = l then r j * r k else 0) := by
    split_ifs <;> simp [abs_of_nonneg (mul_nonneg (h0 j) (h0 k))]
  have e5 : |2 * (r j * r k * r l)| = 2 * (r j * r k * r l) :=
    abs_of_nonneg (by have := h0 j; have := h0 k; have := h0 l; positivity)
  unfold softMaxQ qMaj
  calc _ ≤ |(if j = l ∧ j = k then r j else 0) - (if j = k then r j * r l else 0)
            - (if j = l then r j * r k else 0) - (if k = l then r j * r k else 0)|
          + |2 * (r j * r k * r l)| := abs_add_le _ _
    _ ≤ |(if j = l ∧ j = k then r j else 0) - (if j = k then r j * r l else 0)
            - (if j = l then r j * r k else 0)| + |(if k = l then r j * r k else 0)|
          + |2 * (r j * r k * r l)| := by gcongr; exact abs_sub _ _
    _ ≤ |(if j = l ∧ j = k then r j else 0) - (if j = k then r j * r l else 0)|
          + |(if j = l then r j * r k else 0)| + |(if k = l then r j * r k else 0)|
          + |2 * (r j * r k * r l)| := by gcongr; exact abs_sub _ _
    _ ≤ |(if j = l ∧ j = k then r j else 0)| + |(if j = k then r j * r l else 0)|
          + |(if j = l then r j * r k else 0)| + |(if k = l then r j * r k else 0)|
          + |2 * (r j * r k * r l)| := by gcongr; exact abs_sub _ _
    _ = _ := by rw [e1, e2, e3, e4, e5]

lemma sum_wMaj (h1 : ∑ j, r j = 1) : ∑ j, ∑ k, wMaj r j k = 2 := by
  simp only [wMaj, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, h1, mul_one]
  norm_num

lemma sum_qMaj (h1 : ∑ j, r j = 1) : ∑ j, ∑ k, ∑ l, qMaj r j k l = 6 := by
  simp only [qMaj, Finset.sum_add_distrib]
  have a1 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, (if j = l ∧ j = k then r j else 0) = 1 := by
    simp [ite_and, Finset.sum_ite_eq, h1]
  have a2 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, (if j = k then r j * r l else 0) = 1 := by
    simp [Finset.sum_ite_irrel, ← Finset.mul_sum, h1]
  have a3 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, (if j = l then r j * r k else 0) = 1 := by
    simp [← Finset.mul_sum, h1]
  have a4 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, (if k = l then r j * r k else 0) = 1 := by
    simp [← Finset.mul_sum, h1]
  have a5 : ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, 2 * (r j * r k * r l) = 2 := by
    simp [← Finset.mul_sum, h1]
  rw [a1, a2, a3, a4, a5]; norm_num

/-- [CCK17], (23), p. 2326, as an identity: for a probability vector `r`,
`∑ⱼₖₗ Uⱼₖₗ = M₃ + 6 M₂ β + 6 M₁ β²` (`thirdMaj`). -/
theorem sum_thirdMaj (h1 : ∑ j, r j = 1) (M₁ M₂ M₃ β : ℝ) :
    ∑ j, ∑ k, ∑ l, thirdMaj M₁ M₂ M₃ β r j k l = M₃ + 6 * M₂ * β + 6 * M₁ * β ^ 2 := by
  have s1 : ∑ j, ∑ k, ∑ l, r j * r k * r l = 1 := by simp [← Finset.mul_sum, h1]
  have hW := sum_wMaj h1
  have b1 : ∑ j, ∑ k, ∑ l, wMaj r j k * r l = 2 := by
    rw [← hW]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [← Finset.mul_sum, h1, mul_one]
  have b2 : ∑ j, ∑ k, ∑ l, wMaj r j l * r k = 2 := by
    rw [← hW]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum, h1, mul_one]
  have b3 : ∑ j, ∑ k, ∑ l, wMaj r k l * r j = 2 := by
    calc _ = ∑ j, r j * ∑ k, ∑ l, wMaj r k l := Finset.sum_congr rfl fun j _ => by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = 2 := by rw [← Finset.sum_mul, h1, hW, one_mul]
  calc ∑ j, ∑ k, ∑ l, thirdMaj M₁ M₂ M₃ β r j k l
      = M₃ * (∑ j, ∑ k, ∑ l, r j * r k * r l)
        + M₂ * β * (∑ j, ∑ k, ∑ l, wMaj r j k * r l) + M₂ * β * (∑ j, ∑ k, ∑ l, wMaj r j l * r k)
        + M₂ * β * (∑ j, ∑ k, ∑ l, wMaj r k l * r j)
        + M₁ * β ^ 2 * (∑ j, ∑ k, ∑ l, qMaj r j k l) := by
        simp only [thirdMaj, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; ring
    _ = _ := by rw [s1, b1, b2, b3, sum_qMaj h1]; ring

/-- Scaling of the majorants: if `0 ≤ r' ≤ c r` coordinatewise with `c ≥ 1`, then
`w̄(r') ≤ c² w̄(r)`. -/
lemma wMaj_le_of_le {r' : Fin p → ℝ} {c : ℝ} (hc : 1 ≤ c) (h0 : ∀ j, 0 ≤ r j)
    (h0' : ∀ j, 0 ≤ r' j) (hle : ∀ j, r' j ≤ c * r j) (j k : Fin p) :
    wMaj r' j k ≤ c ^ 2 * wMaj r j k := by
  have hj := hle j; have hk := hle k; have := h0 j; have := h0 k
  have := h0' j; have := h0' k
  have hc0 : 0 ≤ c := by linarith
  have hprod : r' j * r' k ≤ c ^ 2 * (r j * r k) := by
    calc r' j * r' k ≤ (c * r j) * (c * r k) := mul_le_mul hj hk (h0' k) (by positivity)
      _ = _ := by ring
  have hlin : r' j ≤ c ^ 2 * r j := hj.trans (by nlinarith)
  unfold wMaj
  split_ifs <;> nlinarith

lemma qMaj_le_of_le {r' : Fin p → ℝ} {c : ℝ} (hc : 1 ≤ c) (h0 : ∀ j, 0 ≤ r j)
    (h0' : ∀ j, 0 ≤ r' j) (hle : ∀ j, r' j ≤ c * r j) (j k l : Fin p) :
    qMaj r' j k l ≤ c ^ 3 * qMaj r j k l := by
  have hc0 : 0 ≤ c := by linarith
  have h2 : ∀ a b, r' a * r' b ≤ c ^ 3 * (r a * r b) := fun a b => by
    have := h0 a; have := h0 b
    calc r' a * r' b ≤ (c * r a) * (c * r b) :=
          mul_le_mul (hle a) (hle b) (h0' b) (by have := h0 a; positivity)
      _ = c ^ 2 * (r a * r b) := by ring
      _ ≤ c ^ 3 * (r a * r b) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hc (by norm_num)) (by positivity)
  have h1 : ∀ a, r' a ≤ c ^ 3 * r a := fun a => by
    have := h0 a
    exact (hle a).trans (mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ hc (show 1 ≤ 3 by norm_num)) (h0 a))
  have h3 : r' j * r' k * r' l ≤ c ^ 3 * (r j * r k * r l) := by
    have := h0 j; have := h0 k; have := h0 l
    calc r' j * r' k * r' l ≤ (c * r j) * (c * r k) * (c * r l) :=
          mul_le_mul (mul_le_mul (hle j) (hle k) (h0' k) (by positivity)) (hle l) (h0' l)
            (by positivity)
      _ = _ := by ring
  unfold qMaj
  have g1 : (if j = l ∧ j = k then r' j else 0) ≤ c ^ 3 * (if j = l ∧ j = k then r j else 0) := by
    split_ifs <;> simp [h1 j]
  have g2 : (if j = k then r' j * r' l else 0) ≤ c ^ 3 * (if j = k then r j * r l else 0) := by
    split_ifs <;> simp [h2 j l]
  have g3 : (if j = l then r' j * r' k else 0) ≤ c ^ 3 * (if j = l then r j * r k else 0) := by
    split_ifs <;> simp [h2 j k]
  have g4 : (if k = l then r' j * r' k else 0) ≤ c ^ 3 * (if k = l then r j * r k else 0) := by
    split_ifs <;> simp [h2 j k]
  nlinarith

/-- Scaling of `thirdMaj`: if `0 ≤ r' ≤ c r` with `c ≥ 1`, and `M₁, M₂, M₃, β ≥ 0`, then
`U(r') ≤ c³ U(r)`. -/
theorem thirdMaj_le_of_le {r' : Fin p → ℝ} {c : ℝ} (hc : 1 ≤ c) (h0 : ∀ j, 0 ≤ r j)
    (h0' : ∀ j, 0 ≤ r' j) (hle : ∀ j, r' j ≤ c * r j) {M₁ M₂ M₃ β : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hβ : 0 ≤ β) (j k l : Fin p) :
    thirdMaj M₁ M₂ M₃ β r' j k l ≤ c ^ 3 * thirdMaj M₁ M₂ M₃ β r j k l := by
  have hc0 : 0 ≤ c := by linarith
  have h3 : r' j * r' k * r' l ≤ c ^ 3 * (r j * r k * r l) := by
    have := h0 j; have := h0 k; have := h0 l
    calc r' j * r' k * r' l ≤ (c * r j) * (c * r k) * (c * r l) :=
          mul_le_mul (mul_le_mul (hle j) (hle k) (h0' k) (by positivity)) (hle l) (h0' l)
            (by positivity)
      _ = _ := by ring
  have hw : ∀ a b d, wMaj r' a b * r' d ≤ c ^ 3 * (wMaj r a b * r d) := fun a b d => by
    have hW := wMaj_le_of_le hc h0 h0' hle a b
    have hW0 : 0 ≤ wMaj r' a b := by
      unfold wMaj; have := h0' a; have := h0' b; split_ifs <;> positivity
    calc wMaj r' a b * r' d ≤ (c ^ 2 * wMaj r a b) * (c * r d) :=
          mul_le_mul hW (hle d) (h0' d) (by have := hW0.trans hW; positivity)
      _ = _ := by ring
  have hq := qMaj_le_of_le hc h0 h0' hle j k l
  unfold thirdMaj
  have e1 := mul_le_mul_of_nonneg_left h3 hM₃
  have e2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hw j k l) (hw j l k)) (hw k l j))
    (mul_nonneg hM₂ hβ)
  have e3 := mul_le_mul_of_nonneg_left hq (mul_nonneg hM₁ (pow_nonneg hβ 2))
  nlinarith

variable [NeZero p] {β : ℝ} {g g₁ g₂ g₃ : ℝ → ℝ}

/-- [CCK17], (22), p. 2326: `|∂ⱼ∂ₖ∂ₗ (g ∘ F_β)(x)| ≤ Uⱼₖₗ(π(x))` with `U = thirdMaj`. -/
theorem abs_comp_thirdPartial_le_thirdMaj (hβ : 0 < β) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₃ t) t) {M₁ M₂ M₃ : ℝ}
    (hM₁ : ∀ t, |g₁ t| ≤ M₁) (hM₂ : ∀ t, |g₂ t| ≤ M₂) (hM₃ : ∀ t, |g₃ t| ≤ M₃)
    (x : Fin p → ℝ) (j k l : Fin p) :
    |fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => g (softMax β w)) z
        (Pi.single j 1)) y (Pi.single k 1)) x (Pi.single l 1)|
      ≤ thirdMaj M₁ M₂ M₃ β (softMaxWeight β x) j k l := by
  set r := softMaxWeight β x
  have h0 : ∀ j, 0 ≤ r j := softMaxWeight_nonneg β x
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  rw [comp_thirdPartial hβ.ne' hg hg₁ hg₂]
  have hjkl : 0 ≤ r j * r k * r l := mul_nonneg (mul_nonneg (h0 j) (h0 k)) (h0 l)
  unfold thirdMaj
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [show g₃ (softMax β x) * r j * r k * r l = g₃ (softMax β x) * (r j * r k * r l) by ring,
      abs_mul, abs_of_nonneg hjkl]
    exact mul_le_mul_of_nonneg_right (hM₃ _) hjkl
  · rw [abs_mul, abs_mul, abs_of_pos hβ]
    have hin : |softMaxW r j k * r l + softMaxW r j l * r k + softMaxW r k l * r j|
        ≤ wMaj r j k * r l + wMaj r j l * r k + wMaj r k l * r j := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_of_nonneg (h0 l)]
        exact mul_le_mul_of_nonneg_right (abs_softMaxW_le h0 j k) (h0 l)
      · rw [abs_mul, abs_of_nonneg (h0 k)]
        exact mul_le_mul_of_nonneg_right (abs_softMaxW_le h0 j l) (h0 k)
      · rw [abs_mul, abs_of_nonneg (h0 j)]
        exact mul_le_mul_of_nonneg_right (abs_softMaxW_le h0 k l) (h0 j)
    calc |g₂ (softMax β x)| * β
          * |softMaxW r j k * r l + softMaxW r j l * r k + softMaxW r k l * r j|
        ≤ M₂ * β * |softMaxW r j k * r l + softMaxW r j l * r k + softMaxW r k l * r j| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₂ _) hβ.le)
            (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hin (mul_nonneg hM₂0 hβ.le)
  · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hβ 2), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hM₁ _) (pow_pos hβ 2).le)
      (abs_softMaxQ_le h0 j k l) (abs_nonneg _) (mul_nonneg hM₁0 (pow_pos hβ 2).le)

/-- [CCK17], (24), p. 2326, upper half: if `maxₖ |yₖ| ≤ β⁻¹` then
`Uⱼₖₗ(π(x + y)) ≤ e⁶ Uⱼₖₗ(π(x))` (from `πⱼ(x + y) ≤ e² πⱼ(x)`,
`GaussianApprox.softMaxWeight_add_le`). The constant `e⁶` is the library's own. -/
theorem thirdMaj_add_le (hβ : 0 < β) {M₁ M₂ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hM₃ : 0 ≤ M₃) (x y : Fin p → ℝ) (hy : ∀ k, |y k| ≤ β⁻¹) (j k l : Fin p) :
    thirdMaj M₁ M₂ M₃ β (softMaxWeight β (x + y)) j k l
      ≤ rexp 6 * thirdMaj M₁ M₂ M₃ β (softMaxWeight β x) j k l := by
  have h := thirdMaj_le_of_le (r := softMaxWeight β x) (r' := softMaxWeight β (x + y))
    (c := rexp 2) (Real.one_le_exp (by norm_num))
    (softMaxWeight_nonneg β x) (softMaxWeight_nonneg β _)
    (fun j => softMaxWeight_add_le hβ x y hy j) hM₁ hM₂ hM₃ hβ.le j k l
  rwa [← Real.exp_natCast_mul, show ((3 : ℕ) : ℝ) * 2 = 6 by norm_num] at h

/-- [CCK17], (24), p. 2326, lower half: if `maxₖ |yₖ| ≤ β⁻¹` then
`Uⱼₖₗ(π(x)) ≤ e⁶ Uⱼₖₗ(π(x + y))`. -/
theorem thirdMaj_le_add (hβ : 0 < β) {M₁ M₂ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hM₃ : 0 ≤ M₃) (x y : Fin p → ℝ) (hy : ∀ k, |y k| ≤ β⁻¹) (j k l : Fin p) :
    thirdMaj M₁ M₂ M₃ β (softMaxWeight β x) j k l
      ≤ rexp 6 * thirdMaj M₁ M₂ M₃ β (softMaxWeight β (x + y)) j k l := by
  have := thirdMaj_add_le hβ hM₁ hM₂ hM₃ (x + y) (-y) (fun k => by simpa using hy k) j k l
  simpa using this

end Majorant

/-! ### Solving the self-referential bound ([CCK17], proof of Theorem 2.1) -/

section SelfReferential

/-- **From the key-lemma inequality to the `n^{-1/6}` rate** ([CCK17], proof of Theorem 2.1,
pp. 2331–2332). Let `0 ≤ ϱ ≤ 1`, `K ≥ 1`, `L > 0`, `ℓ ≥ 1`, `n > 0`, and `M : ℝ → ℝ`.
Suppose that for every `φ ≥ 1`,
`ϱ ≤ K (φ² ℓ²/√n · (φ L ϱ + L √ℓ + φ M(φ)) + √ℓ/φ)`.
This is exactly the form of [CCK17], Lemma 5.1, p. 2322 (with `ℓ = log p`, `L = Lₙ`,
`M(φ) = Mₙ(φ)`) and of Corollary 5.1, p. 2323 (with `M(φ) = Mₙ(2φ)`); since the right side is
nondecreasing in `L`, any `L ≥ Lₙ` may be used, as in Theorem 2.1. Then, with
`u = (L² ℓ⁴/n)^{1/6}` and `φₙ = (K u)⁻¹`, if `M(φₙ/2) ≥ 0`,
`ϱ ≤ 5 K² ((L² ℓ⁷/n)^{1/6} + M(φₙ/2)/L)`.
With Corollary 5.1's `M(φ) = Mₙ(2φ)`, `M(φₙ/2) = Mₙ(φₙ)`, which is the term `Mₙ(φₙ)/Lₙ` of
[CCK17], (6); there `φₙ = K₂ (Lₙ² log⁴ p / n)^{-1/6}` with `K₂ = 1/(K ∨ 1)`, as here.
This is a purely deterministic statement; [CCK17] applies it with `ϱ = ϱₙ'`. The constant
`5 K²` is the library's own ([CCK17] does not compute it). -/
theorem le_rate_of_selfBound {ϱ K L ℓ n : ℝ} {M : ℝ → ℝ} (hK : 1 ≤ K) (hL : 0 < L)
    (hℓ : 1 ≤ ℓ) (hn : 0 < n) (hM : 0 ≤ M (2 * K * (L ^ 2 * ℓ ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1)
    (hkey : ∀ φ : ℝ, 1 ≤ φ →
      ϱ ≤ K * (φ ^ 2 * ℓ ^ 2 / √n * (φ * L * ϱ + L * √ℓ + φ * M φ) + √ℓ / φ)) :
    ϱ ≤ 5 * K ^ 2 * ((L ^ 2 * ℓ ^ 7 / n) ^ (1 / 6 : ℝ)
      + M (2 * K * (L ^ 2 * ℓ ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ / L) := by
  have h6 : (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ := by norm_num
  have hK0 : 0 < K := by linarith
  set c0 := L ^ 2 * ℓ ^ 4 / n with hc0
  have hc0p : 0 < c0 := by positivity
  set u := c0 ^ (1 / 6 : ℝ) with hu_def
  have hu : 0 < u := Real.rpow_pos_of_pos hc0p _
  have hu6 : u ^ 6 = c0 := by
    rw [hu_def, h6]; exact Real.rpow_inv_natCast_pow hc0p.le (by norm_num)
  have hsl : 1 ≤ √ℓ := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hℓ
  have hsl2 : √ℓ ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  set v := u * √ℓ with hv_def
  have hv0 : 0 ≤ v := by positivity
  have huv : u ≤ v := le_mul_of_one_le_right hu.le hsl
  have hv : (L ^ 2 * ℓ ^ 7 / n) ^ (1 / 6 : ℝ) = v := by
    have e : L ^ 2 * ℓ ^ 7 / n = v ^ 6 := by
      rw [hv_def, mul_pow, hu6, hc0, show √ℓ ^ 6 = (√ℓ ^ 2) ^ 3 by ring, hsl2]; ring
    rw [e, h6]; exact Real.pow_rpow_inv_natCast hv0 (by norm_num)
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  have hu3 : L * ℓ ^ 2 / √n = u ^ 3 := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [div_pow, Real.sq_sqrt hn.le, ← pow_mul, hu6, hc0]; ring
  have hℓ2 : ℓ ^ 2 = u ^ 3 * √n / L := by
    rw [← hu3]; field_simp
  rw [hv]
  set w := M (2 * K * u)⁻¹ / L with hw_def
  have hw : 0 ≤ w := div_nonneg hM hL.le
  by_cases hsmall : 1 / 2 < K * u
  · -- the trivial case `φₙ < 2`
    have : 1 ≤ 2 * K * v := by nlinarith [mul_le_mul_of_nonneg_left huv hK0.le]
    nlinarith [mul_nonneg (mul_nonneg hK0.le hK0.le) hw, mul_le_mul_of_nonneg_right hK hv0]
  · push Not at hsmall
    have hu2 : u ≤ 1 / 2 := by nlinarith
    set φ := (2 * K * u)⁻¹ with hφ
    have hφ1 : 1 ≤ φ := by
      rw [hφ, le_inv_comm₀ one_pos (by positivity)]; linarith
    have h := hkey φ hφ1
    have expr : K * (φ ^ 2 * ℓ ^ 2 / √n * (φ * L * ϱ + L * √ℓ + φ * M φ) + √ℓ / φ)
        = 1 / (8 * K ^ 2) * ϱ + 1 / (4 * K) * v + 1 / (8 * K ^ 2) * w + 2 * K ^ 2 * v := by
      rw [hℓ2, hw_def, hv_def, hφ]
      field_simp
      ring
    rw [expr] at h
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have hq : 1 / (8 * K ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hq' : 1 / (4 * K) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have t1 := mul_le_mul_of_nonneg_right hq hϱ0
    have t2 := mul_le_mul_of_nonneg_right hq' hv0
    have t3 := mul_le_mul_of_nonneg_right hq hw
    have k1 := mul_le_mul_of_nonneg_right hK2 hv0
    have k2 := mul_le_mul_of_nonneg_right hK2 hw
    linarith

end SelfReferential

/-! ### The leave-one-out Taylor step ([CCK17], proof of Lemma 5.1, Step 1) -/

section LeaveOneOut

/-- `HighDimCLT.abs_le_of_hasDerivAt_abs_le_pow` on `[0, 1]`: if `u(0) = 0` and
`|u'(t)| ≤ K tᵐ` for `t ∈ [0, 1]`, then `|u(t)| ≤ K/(m+1) · t^{m+1}` for `t ∈ [0, 1]`. -/
theorem abs_le_of_hasDerivAt_abs_le_pow_Icc {u u' : ℝ → ℝ} {K : ℝ} {m : ℕ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (h0 : u 0 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |u' t| ≤ K * t ^ m) :
    ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ K / (m + 1) * t ^ (m + 1) := by
  intro t ht
  set v : ℝ → ℝ := fun s => K / (m + 1) * s ^ (m + 1)
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hv : ∀ s, HasDerivAt v (K * s ^ m) s := by
    intro s
    have := (hasDerivAt_pow (m + 1) s).const_mul (K / (m + 1))
    refine this.congr_deriv ?_
    field_simp
    push_cast; ring
  have mono : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → MonotoneOn (fun s => v s - σ * u s) (Icc 0 1) := by
    intro σ hσ
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => K * s ^ m - σ * u' s)
      (convex_Icc 0 1) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun s =>
        ((hv s).sub ((hu s).const_mul σ)).continuousAt).continuousOn
    · intro s _; exact ((hv s).sub ((hu s).const_mul σ)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h1 := hb s (Ioo_subset_Icc_self hs)
      rcases hσ with rfl | rfl
      · have := (abs_le.1 h1).2; linarith
      · have := (abs_le.1 h1).1; linarith
  have hv0 : v 0 = 0 := by simp [v]
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have a1 := mono 1 (Or.inl rfl) h0m ht ht.1
  have a2 := mono (-1) (Or.inr rfl) h0m ht ht.1
  simp only [hv0, h0] at a1 a2
  rw [abs_le]; constructor <;> simp only [v] at a1 a2 <;> linarith

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}

open HighDimCLT in
/-- **Second-order Taylor bound for the directional first derivative.** For `F` with three
derivatives (`HighDimCLT.ThirdDerivBdd`) and `w, u, v ∈ ℝ^ι`, if
`∑ᵢⱼₖ |∂ₖ∂ⱼ∂ᵢF(w + τu)| |vᵢ| |uⱼ| |uₖ| ≤ K` for all `τ ∈ [0, 1]`, then
`|∑ᵢ ∂ᵢF(w + u) vᵢ − ∑ᵢ ∂ᵢF(w) vᵢ − ∑ᵢⱼ ∂ⱼ∂ᵢF(w) uⱼ vᵢ| ≤ K/2`. This is the expansion of
[CCK17], proof of Lemma 5.1, Step 1, p. 2327 (the decomposition into `I + II + III`), with
the remainder `III` bounded through the values of the third partials on the segment only. -/
theorem abs_D1_taylor_le (h : ThirdDerivBdd F) (w u v : ι → ℝ) {K : ℝ}
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∑ i, ∑ j, ∑ k, |h.D3 i j k (w + τ • u)| * (|v i| * |u j| * |u k|) ≤ K) :
    |∑ i, h.D1 i (w + u) * v i - ∑ i, h.D1 i w * v i - ∑ i, ∑ j, h.D2 i j w * u j * v i|
      ≤ K / 2 := by
  set φ1 : ℝ → ℝ := fun t => ∑ i, h.D1 i (w + t • u) * v i
  set φ2 : ℝ → ℝ := fun t => ∑ i, (∑ j, h.D2 i j (w + t • u) * u j) * v i
  set φ3 : ℝ → ℝ := fun t => ∑ i, (∑ j, (∑ k, h.D3 i j k (w + t • u) * u k) * u j) * v i
  have d1 : ∀ t, HasDerivAt φ1 (φ2 t) t := fun t =>
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_line (h.hasFDerivAt_D1 i) w u t).mul_const (v i)
  have d2 : ∀ t, HasDerivAt φ2 (φ3 t) t := fun t =>
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivAt_line (h.hasFDerivAt_D2 i j) w u t).mul_const (u j)).mul_const (v i)
  have b3 : ∀ t ∈ Icc (0 : ℝ) 1, |φ3 t| ≤ K * t ^ 0 := by
    intro t ht
    rw [pow_zero, mul_one]
    refine le_trans ?_ (hK t ht)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)) (abs_nonneg _)).trans (le_of_eq ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_mul]; ring
  set ψ2 : ℝ → ℝ := fun t => φ2 t - φ2 0
  have e2 := abs_le_of_hasDerivAt_abs_le_pow_Icc (u := ψ2) (fun t => (d2 t).sub_const (φ2 0))
    (by simp [ψ2]) b3
  set ψ1 : ℝ → ℝ := fun t => φ1 t - φ1 0 - t * φ2 0
  have e1 := abs_le_of_hasDerivAt_abs_le_pow_Icc (u := ψ1) (u' := ψ2)
    (fun t => by
      have := ((d1 t).sub_const (φ1 0)).sub ((hasDerivAt_id t).mul_const (φ2 0))
      refine this.congr_deriv ?_
      simp [ψ2])
    (by simp [ψ1]) (fun t ht => e2 t ht) 1 ⟨zero_le_one, le_rfl⟩
  simp only [ψ1, φ1, φ2, one_smul, zero_smul, add_zero, one_pow, one_mul, mul_one] at e1
  calc _ = |∑ i, h.D1 i (w + u) * v i - ∑ i, h.D1 i w * v i
        - ∑ i, (∑ j, h.D2 i j w * u j) * v i| := by
        congr 2; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    _ ≤ _ := e1
    _ = K / 2 := by push_cast; ring

/-- `a b² ≤ a³ + b³` for `a, b ≥ 0`. -/
lemma mul_sq_le_pow_three_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  rcases le_total a b with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg b), pow_nonneg ha 3]
  · nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg ha ha), pow_nonneg hb 3,
      mul_le_mul_of_nonneg_left h (mul_nonneg hb ha)]

lemma abs_coord_le_norm (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  have := norm_le_pi_norm x i; rwa [Real.norm_eq_abs] at this

lemma abs_mul_abs_mul_abs_le (x y : ι → ℝ) (i j k : ι) :
    |y i| * |x j| * |x k| ≤ ‖y‖ * ‖x‖ ^ 2 := by
  calc |y i| * |x j| * |x k| ≤ ‖y‖ * ‖x‖ * ‖x‖ :=
        mul_le_mul (mul_le_mul (abs_coord_le_norm y i) (abs_coord_le_norm x j) (abs_nonneg _)
          (norm_nonneg _)) (abs_coord_le_norm x k) (abs_nonneg _) (by positivity)
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_coord_mul_coord {U V : Ω → ι → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (hV3 : Integrable (fun ω => ‖V ω‖ ^ 3) P)
    (i j : ι) : Integrable (fun ω => U ω j * V ω i) P := by
  refine Integrable.mono' ((((integrable_const (2 : ℝ)).add hU3).add hV3))
    (((measurable_pi_apply j).comp hU).mul
      ((measurable_pi_apply i).comp hV)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [norm_mul]
  have h1 := norm_le_pi_norm (U ω) j
  have h2 := norm_le_pi_norm (V ω) i
  have a := HighDimCLT.sq_le_one_add_pow_three (norm_nonneg (U ω))
  have b := HighDimCLT.sq_le_one_add_pow_three (norm_nonneg (V ω))
  have : ‖U ω j‖ * ‖V ω i‖ ≤ ‖U ω‖ * ‖V ω‖ :=
    mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖U ω‖ - ‖V ω‖)]

omit [IsProbabilityMeasure P] in
lemma integrable_norm_mul_sq {U V : Ω → ι → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (hV3 : Integrable (fun ω => ‖V ω‖ ^ 3) P) :
    Integrable (fun ω => ‖V ω‖ * ‖U ω‖ ^ 2) P :=
  Integrable.mono' (hV3.add hU3) ((hV.norm.mul (hU.norm.pow_const 2)).aestronglyMeasurable)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_sq_le_pow_three_add (norm_nonneg _) (norm_nonneg _))

open HighDimCLT in
/-- **Leave-one-out Taylor step with a stable majorant** ([CCK17], proof of Lemma 5.1, Step 1,
pp. 2327–2330, the terms `I`, `II`, `III = III₁ + III₂`). Let `W` be independent of the pair
`(U, V)` of random vectors in `ℝ^ι` with finite third absolute moments (sup norm), and suppose
`E Vᵢ = 0` and `E[Uⱼ Vᵢ] = 0` for all `i, j`. Let `G` be a measurable, bounded, nonnegative
majorant such that `|∂ₖ∂ⱼ∂ᵢF(w + τu)| ≤ Gᵢⱼₖ(w)` whenever `‖u‖ ≤ r` and `τ ∈ [0, 1]` (the
stability property (24); see `thirdMaj_add_le`). Then
`|E ∑ᵢ ∂ᵢF(W + U) Vᵢ| ≤ ½ ∑ᵢⱼₖ E Gᵢⱼₖ(W) · E[|Vᵢ| |Uⱼ| |Uₖ|; ‖U‖ ≤ r]
  + (C3/2) E[‖V‖ ‖U‖²; ‖U‖ > r]`.
In [CCK17], `W = Z⁽ⁱ⁾(t)`, `U = Zᵢ(t)`, `V = Żᵢ(t)`: `I = 0` and `II = 0` are the vanishing of
the first two Taylor terms, the first summand bounds `III₁` and the second `III₂`. Here the
truncation is on `U` only, where [CCK17] truncates `Xᵢ, Yᵢ, Wᵢ`. -/
theorem abs_integral_D1_mul_le (h : ThirdDerivBdd F) {W U V : Ω → ι → ℝ} (hW : Measurable W)
    (hU : Measurable U) (hV : Measurable V) (hind : IndepFun W (fun ω => (U ω, V ω)) P)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (hV3 : Integrable (fun ω => ‖V ω‖ ^ 3) P)
    (hV1 : ∀ i, ∫ ω, V ω i ∂P = 0) (hUV : ∀ i j, ∫ ω, U ω j * V ω i ∂P = 0)
    {r : ℝ} {G : (ι → ℝ) → ι → ι → ι → ℝ} (hGm : ∀ i j k, Measurable fun w => G w i j k)
    {CG : ℝ} (hG0 : ∀ w i j k, 0 ≤ G w i j k) (hGb : ∀ w i j k, G w i j k ≤ CG)
    (hstab : ∀ w u : ι → ℝ, ‖u‖ ≤ r → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j k,
      |h.D3 i j k (w + τ • u)| ≤ G w i j k) :
    |∫ ω, ∑ i, h.D1 i (W ω + U ω) * V ω i ∂P|
      ≤ (∑ i, ∑ j, ∑ k, (∫ ω, G (W ω) i j k ∂P)
          * ∫ ω in {ω | ‖U ω‖ ≤ r}, |V ω i| * |U ω j| * |U ω k| ∂P) / 2
        + h.C3 / 2 * ∫ ω in {ω | r < ‖U ω‖}, ‖V ω‖ * ‖U ω‖ ^ 2 ∂P := by
  classical
  -- truncated moment functions of `(U, V)`
  set ψ : ι → ι → ι → (ι → ℝ) × (ι → ℝ) → ℝ := fun i j k q =>
    if ‖q.1‖ ≤ r then |q.2 i| * |q.1 j| * |q.1 k| else 0 with hψ_def
  set χ : (ι → ℝ) × (ι → ℝ) → ℝ := fun q => if r < ‖q.1‖ then ‖q.2‖ * ‖q.1‖ ^ 2 else 0
    with hχ_def
  have hψm : ∀ i j k, Measurable (ψ i j k) := fun i j k =>
    Measurable.ite (measurableSet_le measurable_fst.norm measurable_const) (by fun_prop)
      measurable_const
  have hχm : Measurable χ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst.norm) (by fun_prop)
      measurable_const
  have hUVm : Measurable fun ω => (U ω, V ω) := hU.prodMk hV
  have hNi : Integrable (fun ω => ‖V ω‖ * ‖U ω‖ ^ 2) P := integrable_norm_mul_sq hU hV hU3 hV3
  have hψle : ∀ i j k ω, |ψ i j k (U ω, V ω)| ≤ ‖V ω‖ * ‖U ω‖ ^ 2 := by
    intro i j k ω
    simp only [ψ]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact abs_mul_abs_mul_abs_le _ _ i j k
    · simp only [abs_zero]; positivity
  have hψi : ∀ i j k, Integrable (fun ω => ψ i j k (U ω, V ω)) P := fun i j k =>
    hNi.mono' ((hψm i j k).comp hUVm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hψle i j k ω)
  have hχi : Integrable (fun ω => χ (U ω, V ω)) P :=
    hNi.mono' (hχm.comp hUVm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; simp only [χ]; split_ifs
      · rw [abs_of_nonneg (by positivity)]
      · simp only [abs_zero]; positivity)
  have hGWm : ∀ i j k, Measurable fun ω => G (W ω) i j k := fun i j k => (hGm i j k).comp hW
  have hGi : ∀ i j k, Integrable (fun ω => G (W ω) i j k * ψ i j k (U ω, V ω)) P :=
    fun i j k => (hψi i j k).bdd_mul (hGWm i j k).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _ _ _ _)]; exact hGb _ _ _ _)
  have hSi : Integrable (fun ω => ∑ i, ∑ j, ∑ k, G (W ω) i j k * ψ i j k (U ω, V ω)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hGi i j k
  -- the bound function
  set Q : Ω → ℝ := fun ω => (∑ i, ∑ j, ∑ k, G (W ω) i j k * ψ i j k (U ω, V ω)) / 2
    + h.C3 / 2 * χ (U ω, V ω) with hQ_def
  have hQi : Integrable Q P := (hSi.div_const _).add (hχi.const_mul _)
  -- the Taylor polynomial
  set T : Ω → ℝ := fun ω => ∑ i, h.D1 i (W ω) * V ω i
    + ∑ i, ∑ j, h.D2 i j (W ω) * (U ω j * V ω i) with hT_def
  have hLi : Integrable (fun ω => ∑ i, h.D1 i (W ω + U ω) * V ω i) P :=
    integrable_finsetSum _ fun i _ => h.integrable_D1_mul (hW.add hU) hV hV3 i
  have hT1i : ∀ i, Integrable (fun ω => h.D1 i (W ω) * V ω i) P := fun i =>
    h.integrable_D1_mul hW hV hV3 i
  have hT2i : ∀ i j, Integrable (fun ω => h.D2 i j (W ω) * (U ω j * V ω i)) P := fun i j =>
    (integrable_coord_mul_coord hU hV hU3 hV3 i j).bdd_mul
      ((h.continuous_D2 i j).measurable.comp hW).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.abs_D2_le _ _ _)
  have hT1s : Integrable (fun ω => ∑ i, h.D1 i (W ω) * V ω i) P :=
    integrable_finsetSum _ fun i _ => hT1i i
  have hT2s : Integrable (fun ω => ∑ i, ∑ j, h.D2 i j (W ω) * (U ω j * V ω i)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hT2i i j
  have hTi : Integrable T P := hT1s.add hT2s
  have hT0 : ∫ ω, T ω ∂P = 0 := by
    simp only [T]
    rw [integral_add hT1s hT2s, integral_finsetSum _ fun i _ => hT1i i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hT2i i j]
    have z1 : ∀ i, ∫ ω, h.D1 i (W ω) * V ω i ∂P = 0 := by
      intro i
      have hi : IndepFun (fun ω => h.D1 i (W ω)) (fun ω => V ω i) P :=
        hind.comp (h.continuous_D1 i).measurable
          ((measurable_pi_apply i).comp measurable_snd)
      rw [hi.integral_fun_mul_eq_mul_integral
        ((h.continuous_D1 i).measurable.comp hW).aestronglyMeasurable
        ((measurable_pi_apply i).comp hV).aestronglyMeasurable]
      change _ * ∫ ω, V ω i ∂P = 0
      rw [hV1 i, mul_zero]
    have z2 : ∀ i j, ∫ ω, h.D2 i j (W ω) * (U ω j * V ω i) ∂P = 0 := by
      intro i j
      have hm : Measurable fun q : (ι → ℝ) × (ι → ℝ) => q.1 j * q.2 i := by fun_prop
      have hi : IndepFun (fun ω => h.D2 i j (W ω)) (fun ω => U ω j * V ω i) P :=
        hind.comp (h.continuous_D2 i j).measurable hm
      rw [hi.integral_fun_mul_eq_mul_integral
        ((h.continuous_D2 i j).measurable.comp hW).aestronglyMeasurable
        (hm.comp hUVm).aestronglyMeasurable]
      change _ * ∫ ω, U ω j * V ω i ∂P = 0
      rw [hUV i j, mul_zero]
    have z2' : ∀ i, ∫ ω, ∑ j, h.D2 i j (W ω) * (U ω j * V ω i) ∂P = 0 := fun i => by
      rw [integral_finsetSum _ fun j _ => hT2i i j]
      exact Finset.sum_eq_zero fun j _ => z2 i j
    simp only [z1, z2', Finset.sum_const_zero, add_zero]
  -- the pointwise remainder bound
  have hpt : ∀ ω, |∑ i, h.D1 i (W ω + U ω) * V ω i - T ω| ≤ Q ω := by
    intro ω
    have e : ∑ i, h.D1 i (W ω + U ω) * V ω i - T ω
        = ∑ i, h.D1 i (W ω + U ω) * V ω i - ∑ i, h.D1 i (W ω) * V ω i
          - ∑ i, ∑ j, h.D2 i j (W ω) * U ω j * V ω i := by
      simp only [T, mul_assoc]; ring
    rw [e]
    rcases le_or_gt (‖U ω‖) r with hr | hr
    · have hψω : ∀ i j k, ψ i j k (U ω, V ω) = |V ω i| * |U ω j| * |U ω k| := fun i j k => by
        simp [ψ, hr]
      have hχω : χ (U ω, V ω) = 0 := by simp [χ, not_lt.2 hr]
      have := abs_D1_taylor_le h (W ω) (U ω) (V ω)
        (K := ∑ i, ∑ j, ∑ k, G (W ω) i j k * (|V ω i| * |U ω j| * |U ω k|))
        (fun τ hτ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            (hstab (W ω) (U ω) hr τ hτ i j k) (by positivity))
      simp only [Q, hψω, hχω, mul_zero, add_zero]
      exact this
    · have hψω : ∀ i j k, ψ i j k (U ω, V ω) = 0 := fun i j k => by
        simp [ψ, not_le.2 hr]
      have hχω : χ (U ω, V ω) = ‖V ω‖ * ‖U ω‖ ^ 2 := by simp [χ, hr]
      have := abs_D1_taylor_le h (W ω) (U ω) (V ω) (K := h.C3 * (‖V ω‖ * ‖U ω‖ ^ 2))
        (fun τ _ => by
          calc ∑ i, ∑ j, ∑ k, |h.D3 i j k (W ω + τ • U ω)| * (|V ω i| * |U ω j| * |U ω k|)
              ≤ ∑ i, ∑ j, ∑ k, |h.D3 i j k (W ω + τ • U ω)| * (‖V ω‖ * ‖U ω‖ ^ 2) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                    (abs_mul_abs_mul_abs_le _ _ i j k) (abs_nonneg _)
            _ = (∑ i, ∑ j, ∑ k, |h.D3 i j k (W ω + τ • U ω)|) * (‖V ω‖ * ‖U ω‖ ^ 2) := by
                simp only [Finset.sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (h.sum_abs_D3_le _) (by positivity))
      simp only [Q, hψω, hχω, mul_zero, Finset.sum_const_zero, zero_div, zero_add]
      calc _ ≤ h.C3 * (‖V ω‖ * ‖U ω‖ ^ 2) / 2 := this
        _ = _ := by ring
  -- assemble
  have hsplit : ∫ ω, ∑ i, h.D1 i (W ω + U ω) * V ω i ∂P
      = ∫ ω, (∑ i, h.D1 i (W ω + U ω) * V ω i - T ω) ∂P := by
    rw [integral_sub hLi hTi, hT0, sub_zero]
  rw [hsplit]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hQi
    (ae_of_all _ hpt)).trans (le_of_eq ?_)
  simp only [Q]
  rw [integral_add (hSi.div_const _) (hχi.const_mul _), integral_div, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hGi i j k]
  have hSm : MeasurableSet {ω | ‖U ω‖ ≤ r} := measurableSet_le hU.norm measurable_const
  have hSm' : MeasurableSet {ω | r < ‖U ω‖} := measurableSet_lt measurable_const hU.norm
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hGi i j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hGi i j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi : IndepFun (fun ω => G (W ω) i j k) (fun ω => ψ i j k (U ω, V ω)) P :=
      hind.comp (hGm i j k) (hψm i j k)
    rw [hi.integral_fun_mul_eq_mul_integral (hGWm i j k).aestronglyMeasurable
      ((hψm i j k).comp hUVm).aestronglyMeasurable]
    congr 1
    rw [← integral_indicator hSm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [ψ, Set.indicator, Set.mem_ofPred_eq]
  · rw [← integral_indicator hSm']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [χ, Set.indicator, Set.mem_ofPred_eq]

end LeaveOneOut

/-! ### The leave-one-out step for the smoothed indicator of [CCK17] -/

section SmoothIndicator

open HighDimCLT GaussianComparisonMax

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
lemma thirdMaj_nonneg {r : Fin p → ℝ} (h0 : ∀ j, 0 ≤ r j) {M₁ M₂ M₃ β : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hβ : 0 ≤ β) (j k l : Fin p) :
    0 ≤ thirdMaj M₁ M₂ M₃ β r j k l := by
  have hw : ∀ a b, 0 ≤ wMaj r a b := fun a b => by
    unfold wMaj; have := h0 a; have := h0 b; split_ifs <;> positivity
  have hq : 0 ≤ qMaj r j k l := by
    unfold qMaj; have := h0 j; have := h0 k; have := h0 l; split_ifs <;> positivity
  have := h0 j; have := h0 k; have := h0 l
  have := hw j k; have := hw j l; have := hw k l
  unfold thirdMaj; positivity

omit [NeZero p] in
lemma thirdMaj_le_sum {r : Fin p → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1) {M₁ M₂ M₃ β : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hβ : 0 ≤ β) (j k l : Fin p) :
    thirdMaj M₁ M₂ M₃ β r j k l ≤ M₃ + 6 * M₂ * β + 6 * M₁ * β ^ 2 := by
  rw [← sum_thirdMaj h1]
  have hn := fun j k l => thirdMaj_nonneg h0 hM₁ hM₂ hM₃ hβ (M₁ := M₁) j k l
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => hn j k l) (Finset.mem_univ j))
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hn j k l)
    (Finset.mem_univ k))
  exact Finset.single_le_sum (f := fun l => thirdMaj M₁ M₂ M₃ β r j k l)
    (fun l _ => hn j k l) (Finset.mem_univ l)

omit [NeZero p] in
lemma continuous_thirdMaj (M₁ M₂ M₃ β : ℝ) (j k l : Fin p) :
    Continuous fun r : Fin p → ℝ => thirdMaj M₁ M₂ M₃ β r j k l := by
  unfold thirdMaj wMaj qMaj
  split_ifs <;> fun_prop

lemma continuous_softMaxWeight {β : ℝ} (hβ : β ≠ 0) :
    Continuous fun x : Fin p → ℝ => softMaxWeight β x :=
  continuous_pi fun j => continuous_iff_continuousAt.2 fun x =>
    (differentiableAt_softMaxWeight hβ x j).continuousAt

/-- The majorant `e⁶ Uⱼₖₗ(π(w − y))` of the third partials of the smoothed indicator
`z ↦ smoothStep e c (F_β(z − y))` (`HighDimCLT.stepSoftMaxThird`), with
`M₁ = c₁/e`, `M₂ = c₂/e²`, `M₃ = c₃/e³`. -/
noncomputable def stepMaj (β e : ℝ) (y w : Fin p → ℝ) (i j k : Fin p) : ℝ :=
  rexp 6 * thirdMaj (stepC₁ / e) (stepC₂ / e ^ 2) (stepC₃ / e ^ 3) β
    (softMaxWeight β (w - y)) i j k

/-- **Stability for the smoothed indicator** ([CCK17], (22) and (24), p. 2326): for
`‖u‖ ≤ β⁻¹` and `τ ∈ [0, 1]`, the third partials of `z ↦ smoothStep e c (F_β(z − y))` at
`w + τu` are bounded by `stepMaj β e y w`. -/
theorem abs_stepSoftMaxThird_D3_le {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (c : ℝ)
    (y w u : Fin p → ℝ) (hu : ‖u‖ ≤ β⁻¹) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i j k : Fin p) :
    |(stepSoftMaxThird hβ he c y).D3 i j k (w + τ • u)| ≤ stepMaj β e y w i j k := by
  have h1 := abs_comp_thirdPartial_le_thirdMaj hβ (hasDerivAt_smoothStep e c)
    (hasDerivAt_smoothStepD1 e c) (hasDerivAt_smoothStepD2 e c) (abs_stepD1_le he c)
    (abs_stepD2_le he c) (abs_stepD3_le he c) (w + τ • u - y) i j k
  have hc1 := stepC₁_nonneg; have hc2 := stepC₂_nonneg; have hc3 := stepC₃_nonneg
  have h2 := thirdMaj_add_le hβ (M₁ := stepC₁ / e) (M₂ := stepC₂ / e ^ 2)
    (M₃ := stepC₃ / e ^ 3) (by positivity) (by positivity) (by positivity) (w - y) (τ • u)
    (fun l => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hτ.1]
      calc τ * |u l| ≤ 1 * ‖u‖ :=
            mul_le_mul hτ.2 (abs_coord_le_norm u l) (abs_nonneg _) zero_le_one
        _ ≤ β⁻¹ := by rw [one_mul]; exact hu) i j k
  have e1 : w + τ • u - y = w - y + τ • u := by abel
  calc |(stepSoftMaxThird hβ he c y).D3 i j k (w + τ • u)|
      ≤ thirdMaj (stepC₁ / e) (stepC₂ / e ^ 2) (stepC₃ / e ^ 3) β
          (softMaxWeight β (w + τ • u - y)) i j k := h1
    _ = thirdMaj (stepC₁ / e) (stepC₂ / e ^ 2) (stepC₃ / e ^ 3) β
          (softMaxWeight β (w - y + τ • u)) i j k := by rw [e1]
    _ ≤ _ := h2

/-- **Leave-one-out step for the smoothed indicator** ([CCK17], proof of Lemma 5.1, Step 1,
bound on `III`, pp. 2327–2330, with `m(w) = g(F_β(w))`, `g = smoothStep e c`, `β = φ log p`
in [CCK17]): `abs_integral_D1_mul_le` for `stepSoftMaxThird`, truncation radius `r = β⁻¹`
and majorant `stepMaj`. The factor `e⁶` and the explicit form of `Uⱼₖₗ` are the library's own.
The localization factor `h(Z⁽ⁱ⁾, 1)` of [CCK17], (25), (29)–(31), is not included. -/
theorem abs_integral_stepD1_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (c : ℝ) (y : Fin p → ℝ)
    {W U V : Ω → Fin p → ℝ} (hW : Measurable W) (hU : Measurable U) (hV : Measurable V)
    (hind : IndepFun W (fun ω => (U ω, V ω)) P)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (hV3 : Integrable (fun ω => ‖V ω‖ ^ 3) P)
    (hV1 : ∀ i, ∫ ω, V ω i ∂P = 0) (hUV : ∀ i j, ∫ ω, U ω j * V ω i ∂P = 0) :
    |∫ ω, ∑ i, (stepSoftMaxThird hβ he c y).D1 i (W ω + U ω) * V ω i ∂P|
      ≤ (∑ i, ∑ j, ∑ k, (∫ ω, stepMaj β e y (W ω) i j k ∂P)
          * ∫ ω in {ω | ‖U ω‖ ≤ β⁻¹}, |V ω i| * |U ω j| * |U ω k| ∂P) / 2
        + (stepC₃ / e ^ 3 + 6 * (stepC₂ / e ^ 2) * β + 6 * (stepC₁ / e) * β ^ 2) / 2
          * ∫ ω in {ω | β⁻¹ < ‖U ω‖}, ‖V ω‖ * ‖U ω‖ ^ 2 ∂P := by
  have hc1 := stepC₁_nonneg; have hc2 := stepC₂_nonneg; have hc3 := stepC₃_nonneg
  have hπ0 := fun w : Fin p → ℝ => softMaxWeight_nonneg β (w - y)
  have hπ1 := fun w : Fin p → ℝ => sum_softMaxWeight β (w - y)
  have h := abs_integral_D1_mul_le (stepSoftMaxThird hβ he c y) hW hU hV hind hU3 hV3 hV1 hUV
    (r := β⁻¹) (G := stepMaj β e y)
    (fun i j k => (((continuous_thirdMaj _ _ _ _ i j k).comp
      ((continuous_softMaxWeight hβ.ne').comp
        (continuous_id.sub continuous_const))).measurable).const_mul _)
    (CG := rexp 6 * (stepC₃ / e ^ 3 + 6 * (stepC₂ / e ^ 2) * β + 6 * (stepC₁ / e) * β ^ 2))
    (fun w i j k => mul_nonneg (Real.exp_pos _).le
      (thirdMaj_nonneg (hπ0 w) (by positivity) (by positivity) (by positivity) hβ.le i j k))
    (fun w i j k => mul_le_mul_of_nonneg_left
      (thirdMaj_le_sum (hπ0 w) (hπ1 w) (by positivity) (by positivity) (by positivity) hβ.le
        i j k) (Real.exp_pos _).le)
    (fun w u hu τ hτ i j k => abs_stepSoftMaxThird_D3_le hβ he c y w u hu hτ i j k)
  rwa [stepSoftMaxThird_C3] at h

end SmoothIndicator

end HighDimCLTKeyLemma
end EmpiricalProcess
