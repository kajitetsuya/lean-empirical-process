/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Linear differential inequalities (Problems 2.15.7 and 2.15.8)

van der Vaart and Wellner (2023), §2.15, Problems and Complements 7 and 8 (printed p. 376), the
comparison lemmas for linear differential inequalities behind the proofs of Proposition 2.15.12
and Theorem 2.15.11.

## Main results

* `nonpos_of_ae_deriv_le_mul`: if `D` is absolutely continuous on `[a, b]`, `D(a) ≤ 0` and
  `D' ≤ hD` almost everywhere with `h` integrable, then `D ≤ 0` on `[a, b]` (integrating factor
  `exp(−∫ₐˣ h)`; no sign condition on `h`).
* `le_of_ae_mul_deriv_sub_mul_le`: **Problem 2.15.7** for absolutely continuous `L`, `L₀`;
  `le_of_mul_deriv_sub_mul_le`: the book's setting (`C¹` on `[0, 1]`);
  `le_exp_sub_one_of_differentialInequality`: non-vacuity; `not_le_of_inv_example`: the
  integrability of `g/f` cannot be dropped.
* `integralDivSelf`: `I(λ) = ∫₀^λ γ(s)/s ds`; `le_of_deriv_sub_one_sub_div_mul_le`:
  **Problem 2.15.8** for a general `γ` with `γ(s)/s` integrable (the book's `γ = ν log ν` is
  `EmpiricalProcess.KleinRio.le_of_deriv_sub_alpha_mul_le` in
  `EmpiricalProcess.Probability.KleinRioIntegrals`).

## Conventions

Derivatives are `deriv`, required almost everywhere, and the functions are absolutely continuous
(`AbsolutelyContinuousOnInterval`); the fundamental theorem of calculus for absolutely continuous
functions and the Lebesgue differentiation theorem for `x ↦ ∫ₐˣ h` replace the book's continuous
differentiability. With Lean's convention `x/0 = 0`, the positivity of `f` almost everywhere in
Problem 2.15.7, implicit in the book's hypothesis that `g/f` is integrable, is stated explicitly.
-/

namespace EmpiricalProcess.DifferentialInequality

open Real MeasureTheory Set Filter Topology intervalIntegral

/-- The composition `exp ∘ g` of the exponential with an absolutely continuous function is
absolutely continuous (the exponential is Lipschitz on the bounded range of `g`). -/
theorem absolutelyContinuousOnInterval_exp_comp {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => exp (g x)) a b := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  have hL : LipschitzOnWith (Real.toNNReal (exp C)) exp (Icc (-C) C) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ => Real.differentiableAt_exp)
      (fun x hx => ?_) (convex_Icc _ _)
    rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (exp_pos C).le,
      Real.norm_eq_abs, abs_of_pos (exp_pos x)]
    exact exp_le_exp.2 hx.2
  have hmaps : MapsTo g (uIcc a b) (Icc (-C) C) := fun x hx => by
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    exact ⟨(abs_le.1 this).1, (abs_le.1 this).2⟩
  exact hL.comp_absolutelyContinuousOnInterval hmaps hg

/-- **Integrating factor for an absolutely continuous function.** If `D` is absolutely continuous
on `[a, b]`, `h` is integrable on `[a, b]`, `D a ≤ 0` and `D' ≤ h D` almost everywhere on
`[a, b]`, then `D ≤ 0` on `[a, b]`. No sign condition on `h` is needed. The proof shows that
`exp(−∫ₐˣ h) D(x)` is nonincreasing, by the fundamental theorem of calculus for absolutely
continuous functions. -/
theorem nonpos_of_ae_deriv_le_mul {D h : ℝ → ℝ} {a b : ℝ}
    (hD : AbsolutelyContinuousOnInterval D a b) (hh : IntervalIntegrable h volume a b)
    (hDa : D a ≤ 0) (hder : ∀ᵐ x, x ∈ Icc a b → deriv D x ≤ h x * D x) :
    ∀ t ∈ Icc a b, D t ≤ 0 := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2
  set H : ℝ → ℝ := fun x => ∫ s in a..x, h s with hH
  have hHac : AbsolutelyContinuousOnInterval H a b :=
    hh.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  set A : ℝ → ℝ := fun x => exp (-H x) with hA
  have hAac : AbsolutelyContinuousOnInterval A a b :=
    absolutelyContinuousOnInterval_exp_comp hHac.neg
  have hPac : AbsolutelyContinuousOnInterval (fun x => A x * D x) a t :=
    (hAac.fun_mul hD).mono hsub
  have hFTC := hPac.integral_deriv_eq_sub
  have hderP : ∀ᵐ x, x ∈ uIoc a t → deriv (fun x => A x * D x) x ≤ 0 := by
    filter_upwards [hh.ae_hasDerivAt_integral, hD.ae_differentiableAt, hder] with x hx1 hx2 hx3 hx
    have hxI : x ∈ Icc a b := by
      rw [uIoc_of_le ht.1] at hx; exact ⟨hx.1.le, hx.2.trans ht.2⟩
    have hxu : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact hxI
    have hHd : HasDerivAt H (h x) x := hx1 hxu a left_mem_uIcc
    have hAd : HasDerivAt A (exp (-H x) * -h x) x := hHd.neg.exp
    have hDd : HasDerivAt D (deriv D x) x := (hx2 hxu).hasDerivAt
    rw [show (fun x => A x * D x) = A * D from rfl, (hAd.mul hDd).deriv]
    have hle := hx3 hxI
    have hpos : 0 < exp (-H x) := exp_pos _
    have : exp (-H x) * -h x * D x + A x * deriv D x = exp (-H x) * (deriv D x - h x * D x) := by
      simp only [hA]; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
  have hint : ∫ x in a..t, deriv (fun x => A x * D x) x ≤ 0 := by
    have : ∫ x in a..t, deriv (fun x => A x * D x) x =
        -∫ x in a..t, -deriv (fun x => A x * D x) x := by
      rw [intervalIntegral.integral_neg, neg_neg]
    rw [this, neg_nonpos]
    refine integral_nonneg_of_ae_restrict ht.1 ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [hderP, h0] with x hx hxa hxI
    have : x ∈ uIoc a t := by
      rw [uIoc_of_le ht.1]; exact ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), hxI.2⟩
    simpa using hx this
  have hA0 : A a = 1 := by simp [hA, hH]
  rw [hFTC, hA0, one_mul] at hint
  have hAt : 0 < A t := exp_pos _
  nlinarith

/-! ### Problem 2.15.7 -/

/-- **Problem 2.15.7** (p. 376), for absolutely continuous functions. Let `L`, `L₀` be absolutely
continuous on `[a, b]` with `L a ≤ L₀ a`, and let `f, g` satisfy `f > 0` almost everywhere on
`[a, b]`, `g/f` integrable on `[a, b]` and `f L' − g L ≤ f L₀' − g L₀` almost everywhere on
`[a, b]`. Then `L ≤ L₀` on `[a, b]`.

Deviations from the book (all weaker hypotheses, except the positivity of `f`): the book takes
`[a, b] = [0, 1]`, `L(0) = L₀(0)`, `L` and `L₀` continuously differentiable, the inequality
everywhere, and `f, g` continuous and nonnegative; here continuity and signs of `f, g` are not
used. The book's hypothesis that `g/f` is integrable presupposes that `g/f` is defined almost
everywhere, i.e. `f ≠ 0` almost everywhere; with Lean's convention `x/0 = 0` this has to be stated
separately (otherwise `f = g = 0` is a counterexample). Integrability of `g/f` cannot be dropped:
see `not_le_of_inv_example`. -/
theorem le_of_ae_mul_deriv_sub_mul_le {L L₀ f g : ℝ → ℝ} {a b : ℝ}
    (hL : AbsolutelyContinuousOnInterval L a b) (hL₀ : AbsolutelyContinuousOnInterval L₀ a b)
    (hf : ∀ᵐ x, x ∈ Icc a b → 0 < f x)
    (hgf : IntervalIntegrable (fun x => g x / f x) volume a b)
    (hineq : ∀ᵐ x, x ∈ Icc a b →
      f x * deriv L x - g x * L x ≤ f x * deriv L₀ x - g x * L₀ x)
    (h0 : L a ≤ L₀ a) :
    ∀ t ∈ Icc a b, L t ≤ L₀ t := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have key := nonpos_of_ae_deriv_le_mul (hL.sub hL₀) hgf (by simpa using sub_nonpos.2 h0) ?_ t ht
  · simpa using key
  filter_upwards [hL.ae_differentiableAt, hL₀.ae_differentiableAt, hf, hineq] with
    x h1 h2 h3 h4 hx
  have hxu : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact hx
  have hd : deriv (L - L₀) x = deriv L x - deriv L₀ x :=
    ((h1 hxu).hasDerivAt.sub (h2 hxu).hasDerivAt).deriv
  rw [hd, Pi.sub_apply]
  have hfx := h3 hx
  have h := h4 hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hfx]
  nlinarith

/-- **Problem 2.15.7** (p. 376) in the book's setting: `L`, `L₀` continuously differentiable on
`[0, 1]` with `L(0) = L₀(0)`, `f L' − g L ≤ f L₀' − g L₀` on `(0, 1)`, `f > 0` almost everywhere
and `g/f` integrable on `[0, 1]`; then `L ≤ L₀` on `[0, 1]`. The book's continuity and
nonnegativity of `f` and `g` are not needed; `f > 0` almost everywhere is implicit in the book
(see `le_of_ae_mul_deriv_sub_mul_le`). -/
theorem le_of_mul_deriv_sub_mul_le {L L₀ f g : ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 L (Icc 0 1)) (hL₀ : ContDiffOn ℝ 1 L₀ (Icc 0 1))
    (hf : ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 → 0 < f x)
    (hgf : IntervalIntegrable (fun x => g x / f x) volume 0 1)
    (hineq : ∀ x ∈ Ioo (0 : ℝ) 1,
      f x * deriv L x - g x * L x ≤ f x * deriv L₀ x - g x * L₀ x)
    (h0 : L 0 = L₀ 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, L t ≤ L₀ t := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  refine le_of_ae_mul_deriv_sub_mul_le (hu ▸ hL).absolutelyContinuousOnInterval
    (hu ▸ hL₀).absolutelyContinuousOnInterval hf hgf ?_ h0.le
  have h0' : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have h1' : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0', h1'] with x hx0 hx1 hx
  exact hineq x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩

/-- Non-vacuity of Problem 2.15.7: with `f = g = 1`, `L(x) = x` and `L₀(x) = eˣ − 1` the
hypotheses hold (`L' − L = 1 − x ≤ 1 = L₀' − L₀`), and the conclusion is `x ≤ eˣ − 1` on
`[0, 1]`. -/
theorem le_exp_sub_one_of_differentialInequality :
    ∀ t ∈ Icc (0 : ℝ) 1, t ≤ exp t - 1 := by
  refine le_of_mul_deriv_sub_mul_le (f := fun _ => 1) (g := fun _ => 1)
    (L := fun x => x) (L₀ := fun x => exp x - 1) (by fun_prop) (by fun_prop)
    (Eventually.of_forall fun _ _ => one_pos) (by simp) (fun x hx => ?_) (by simp)
  have h1 : deriv (fun x : ℝ => x) x = 1 := deriv_id x
  have h2 : deriv (fun x : ℝ => exp x - 1) x = exp x := by
    rw [deriv_sub_const, Real.deriv_exp]
  rw [h1, h2]
  linarith [hx.1]

/-- The integrability of `g/f` cannot be dropped in Problem 2.15.7: for `f(x) = x`, `g = 1`,
`L(x) = x` and `L₀ = 0`, the inequality `f L' − g L ≤ f L₀' − g L₀` holds on `(0, 1)` with
`L(0) = L₀(0)`, but `L(1) > L₀(1)`; here `g/f = 1/x` is not integrable on `[0, 1]`. -/
theorem not_le_of_inv_example :
    (∀ x ∈ Ioo (0 : ℝ) 1, x * deriv (fun x : ℝ => x) x - 1 * x ≤
      x * deriv (fun _ : ℝ => (0 : ℝ)) x - 1 * 0) ∧
    ¬ IntervalIntegrable (fun x : ℝ => 1 / x) volume 0 1 ∧
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, (fun x : ℝ => x) t ≤ (fun _ : ℝ => (0 : ℝ)) t := by
  refine ⟨fun x _ => by simp, ?_, fun h => by norm_num at h; linarith [h 1 zero_le_one le_rfl]⟩
  simp only [one_div]
  rw [intervalIntegrable_inv_iff]
  simp

/-! ### Problem 2.15.8 -/

/-- The integral `I(λ) = ∫₀^λ γ(s)/s ds` of Problem 2.15.8 (p. 376). -/
noncomputable def integralDivSelf (γ : ℝ → ℝ) (l : ℝ) : ℝ := ∫ s in (0 : ℝ)..l, γ s / s

/-- The integrated form of Problem 2.15.8 on `[ε, λ]`, `0 < ε ≤ λ ≤ b`:
`Q(λ) − Q(ε) ≤ ∫_ε^λ s⁻¹ e^{I(s)} β(s) ds` for `Q(s) = s⁻¹ e^{I(s)} Λ(s)`. -/
theorem inv_mul_exp_mul_sub_le_integral {Λ β γ : ℝ → ℝ} {b : ℝ}
    (hγ : IntervalIntegrable (fun s => γ s / s) volume 0 b)
    (hineq : ∀ᵐ s, s ∈ Ioo 0 b → deriv Λ s - (1 - γ s) / s * Λ s ≤ β s)
    {ε l : ℝ} (hε : 0 < ε) (hεl : ε ≤ l) (hlb : l ≤ b)
    (hΛ : AbsolutelyContinuousOnInterval Λ ε l)
    (hβ : IntervalIntegrable (fun s => s⁻¹ * exp (integralDivSelf γ s) * β s) volume ε l) :
    l⁻¹ * exp (integralDivSelf γ l) * Λ l - ε⁻¹ * exp (integralDivSelf γ ε) * Λ ε ≤
      ∫ s in ε..l, s⁻¹ * exp (integralDivSelf γ s) * β s := by
  set I := integralDivSelf γ with hIdef
  set Q : ℝ → ℝ := fun s => s⁻¹ * exp (I s) * Λ s with hQ
  have hb : 0 ≤ b := hε.le.trans (hεl.trans hlb)
  have hIac : AbsolutelyContinuousOnInterval I 0 b :=
    hγ.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hsub : uIcc ε l ⊆ uIcc 0 b := by
    rw [uIcc_of_le hεl, uIcc_of_le hb]; exact Icc_subset_Icc hε.le hlb
  have hinvac : AbsolutelyContinuousOnInterval (fun s : ℝ => s⁻¹) ε l := by
    refine ContDiffOn.absolutelyContinuousOnInterval ((contDiffOn_inv ℝ).mono ?_)
    intro s hs
    rw [uIcc_of_le hεl] at hs
    exact ne_of_gt (hε.trans_le hs.1)
  have hQac : AbsolutelyContinuousOnInterval Q ε l :=
    (hinvac.fun_mul (absolutelyContinuousOnInterval_exp_comp (hIac.mono hsub))).fun_mul hΛ
  have hFTC := hQac.integral_deriv_eq_sub
  rw [← hFTC]
  refine integral_mono_ae_restrict hεl hQac.intervalIntegrable_deriv hβ ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have hla : ∀ᵐ x : ℝ, x ≠ l := by simp [ae_iff, measure_singleton]
  filter_upwards [hγ.ae_hasDerivAt_integral, hΛ.ae_differentiableAt, hineq, hla] with
    x h1 h2 h3 h4 hx
  have hx0 : 0 < x := hε.trans_le hx.1
  have hxu : x ∈ uIcc 0 b := by rw [uIcc_of_le hb]; exact ⟨hx0.le, hx.2.trans hlb⟩
  have hxu' : x ∈ uIcc ε l := by rw [uIcc_of_le hεl]; exact hx
  have hId : HasDerivAt I (γ x / x) x := h1 hxu 0 left_mem_uIcc
  have hΛd : HasDerivAt Λ (deriv Λ x) x := (h2 hxu').hasDerivAt
  have hinvd := hasDerivAt_inv hx0.ne'
  have hQd := (hinvd.mul hId.exp).mul hΛd
  have hQe : Q = ((fun y : ℝ => y⁻¹) * (fun y => exp (I y))) * Λ := rfl
  rw [hQe, hQd.deriv]
  have hle := h3 ⟨hx0, (lt_of_le_of_ne hx.2 h4).trans_le hlb⟩
  have hpos : 0 < x⁻¹ * exp (I x) := mul_pos (inv_pos.2 hx0) (exp_pos _)
  have heq : -(x ^ 2)⁻¹ * exp (I x) * Λ x + x⁻¹ * (exp (I x) * (γ x / x)) * Λ x +
      x⁻¹ * exp (I x) * deriv Λ x =
      x⁻¹ * exp (I x) * (deriv Λ x - (1 - γ x) / x * Λ x) := by
    field_simp; ring
  have e2 : (-(x ^ 2)⁻¹ * exp (I x) + x⁻¹ * (exp (I x) * (γ x / x))) * Λ x +
      x⁻¹ * exp (I x) * deriv Λ x =
      x⁻¹ * exp (I x) * (deriv Λ x - (1 - γ x) / x * Λ x) := by rw [← heq]; ring
  simp only [Pi.mul_apply]
  rw [e2]
  exact mul_le_mul_of_nonneg_left hle hpos.le

/-- **Problem 2.15.8** (p. 376) for a general `γ`. Let `γ(s)/s` be integrable on `[0, b]`,
`I(λ) = ∫₀^λ γ(s)/s ds` and `α(s) = (1 − γ(s))/s`. Let `Λ` be absolutely continuous on `[ε, b]`
for every `ε ∈ (0, b]`, with `Λ' − αΛ ≤ β` almost everywhere on `(0, b)`, and let `μ` be real with
`limsup_{ε ↓ 0} Λ(ε)/ε ≤ μ`. Then for `0 < λ ≤ b` with `s⁻¹ e^{I(s)} β(s)` integrable on `[0, λ]`,
`Λ(λ) ≤ μλe^{−I(λ)} + λe^{−I(λ)} ∫₀^λ s⁻¹ e^{I(s)} β(s) ds`.

Deviations from the book: the book takes `b = 1`, the specific `γ = ν log ν` (see
`le_of_deriv_sub_alpha_mul_le`), `Λ` absolutely continuous on `[0, 1]` and `μ` equal to the
limit superior; here any real upper bound `μ` of the limit superior is allowed (the limit superior
is taken in the extended reals), `Λ` need not be continuous at `0`, and the integrability of
`s⁻¹ e^{I(s)} β(s)` near `0`, implicit in the book, is a hypothesis. The proof is the book's hint:
`(s⁻¹ e^{I(s)} Λ(s))' = s⁻¹ e^{I(s)}(Λ' − αΛ)(s)` almost everywhere, integrated over `[ε, λ]`,
with `ε ↓ 0`. -/
theorem le_of_deriv_sub_one_sub_div_mul_le {Λ β γ : ℝ → ℝ} {b μ : ℝ}
    (hγ : IntervalIntegrable (fun s => γ s / s) volume 0 b)
    (hΛ : ∀ ε ∈ Ioc 0 b, AbsolutelyContinuousOnInterval Λ ε b)
    (hineq : ∀ᵐ s, s ∈ Ioo 0 b → deriv Λ s - (1 - γ s) / s * Λ s ≤ β s)
    (hμ : limsup (fun ε => ((Λ ε / ε : ℝ) : EReal)) (𝓝[>] 0) ≤ (μ : EReal))
    {l : ℝ} (hl : l ∈ Ioc 0 b)
    (hβ : IntervalIntegrable (fun s => s⁻¹ * exp (integralDivSelf γ s) * β s) volume 0 l) :
    Λ l ≤ μ * l * exp (-integralDivSelf γ l) +
      l * exp (-integralDivSelf γ l) *
        ∫ s in (0 : ℝ)..l, s⁻¹ * exp (integralDivSelf γ s) * β s := by
  set I := integralDivSelf γ with hIdef
  set w : ℝ → ℝ := fun s => s⁻¹ * exp (I s) * β s with hw
  have hl0 : 0 < l := hl.1
  have hb : 0 ≤ b := hl0.le.trans hl.2
  -- continuity of `I` and of the primitive of `w` at `0` from the right
  have hIc : ContinuousOn I (uIcc 0 b) := continuousOn_primitive_interval' hγ left_mem_uIcc
  have hWc : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, w s) (uIcc 0 l) :=
    continuousOn_primitive_interval' hβ left_mem_uIcc
  have hI0 : I 0 = 0 := by simp [hIdef, integralDivSelf]
  have hfilt : 𝓝[>] (0 : ℝ) ≤ 𝓝[uIcc 0 l] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hl0]
    exact nhdsWithin_mono _ (by rw [uIcc_of_le hl0.le]; exact Ioo_subset_Icc_self)
  have hfiltb : 𝓝[uIcc 0 l] (0 : ℝ) ≤ 𝓝[uIcc 0 b] 0 :=
    nhdsWithin_mono _ (by rw [uIcc_of_le hl0.le, uIcc_of_le hb]; exact Icc_subset_Icc le_rfl hl.2)
  have hIt : Tendsto I (𝓝[>] 0) (𝓝 0) := by
    have := (hIc 0 left_mem_uIcc).tendsto
    rw [hI0] at this
    exact this.mono_left (hfilt.trans hfiltb)
  have hWt : Tendsto (fun x => ∫ s in (0 : ℝ)..x, w s) (𝓝[>] 0) (𝓝 0) := by
    have := (hWc 0 left_mem_uIcc).tendsto
    simp only [integral_same] at this
    exact this.mono_left hfilt
  -- the bound for every `μ' > μ`
  have key : ∀ μ' : ℝ, μ < μ' →
      l⁻¹ * exp (I l) * Λ l ≤ μ' + ∫ s in (0 : ℝ)..l, w s := by
    intro μ' hμ'
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((Λ ε / ε : ℝ) : EReal) < μ' :=
      eventually_lt_of_limsup_lt (hμ.trans_lt (EReal.coe_lt_coe_iff.2 hμ'))
    have hlim : Tendsto (fun ε => μ' * exp (I ε) + ((∫ s in (0 : ℝ)..l, w s) -
        ∫ s in (0 : ℝ)..ε, w s)) (𝓝[>] 0) (𝓝 (μ' + ∫ s in (0 : ℝ)..l, w s)) := by
      have h1 : Tendsto (fun ε => μ' * exp (I ε)) (𝓝[>] 0) (𝓝 μ') := by
        have := ((continuous_exp.tendsto 0).comp hIt).const_mul μ'
        simpa using this
      have h3 : Tendsto (fun ε => (∫ s in (0 : ℝ)..l, w s) - ∫ s in (0 : ℝ)..ε, w s)
          (𝓝[>] 0) (𝓝 ((∫ s in (0 : ℝ)..l, w s) - 0)) := tendsto_const_nhds.sub hWt
      have := h1.add h3
      simpa using this
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev, Ioo_mem_nhdsGT hl0] with ε hε hεI
    have hε0 : 0 < ε := hεI.1
    have hsplit : ∫ s in ε..l, w s =
        (∫ s in (0 : ℝ)..l, w s) - ∫ s in (0 : ℝ)..ε, w s := by
      have hA : IntervalIntegrable w volume 0 ε :=
        hβ.mono_set (by
          rw [uIcc_of_le hε0.le, uIcc_of_le hl0.le]; exact Icc_subset_Icc le_rfl hεI.2.le)
      have hB : IntervalIntegrable w volume ε l :=
        hβ.mono_set (by
          rw [uIcc_of_le hεI.2.le, uIcc_of_le hl0.le]; exact Icc_subset_Icc hε0.le le_rfl)
      rw [← integral_add_adjacent_intervals hA hB]; ring
    have h1 := inv_mul_exp_mul_sub_le_integral hγ hineq hε0 hεI.2.le hl.2
      ((hΛ ε ⟨hε0, hεI.2.le.trans hl.2⟩).mono (by
        rw [uIcc_of_le hεI.2.le, uIcc_of_le (hεI.2.le.trans hl.2)]
        exact Icc_subset_Icc le_rfl hl.2))
      (hβ.mono_set (by
        rw [uIcc_of_le hεI.2.le, uIcc_of_le hl0.le]; exact Icc_subset_Icc hε0.le le_rfl))
    rw [hsplit] at h1
    have hlt : Λ ε / ε < μ' := EReal.coe_lt_coe_iff.1 hε
    have hQε : ε⁻¹ * exp (I ε) * Λ ε = Λ ε / ε * exp (I ε) := by
      field_simp
    have h2 : Λ ε / ε * exp (I ε) ≤ μ' * exp (I ε) :=
      mul_le_mul_of_nonneg_right hlt.le (exp_pos _).le
    simp only [hw] at h1 ⊢
    linarith
  have hQ : l⁻¹ * exp (I l) * Λ l ≤ μ + ∫ s in (0 : ℝ)..l, w s := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have := key (μ + δ / 2) (by linarith)
    linarith
  have hpos : 0 < l * exp (-I l) := mul_pos hl0 (exp_pos _)
  have hΛeq : Λ l = l * exp (-I l) * (l⁻¹ * exp (I l) * Λ l) := by
    rw [show l * exp (-I l) * (l⁻¹ * exp (I l) * Λ l) =
        (l * l⁻¹) * (exp (-I l) * exp (I l)) * Λ l by ring, mul_inv_cancel₀ hl0.ne', ← exp_add]
    simp
  rw [hΛeq]
  calc l * exp (-I l) * (l⁻¹ * exp (I l) * Λ l)
      ≤ l * exp (-I l) * (μ + ∫ s in (0 : ℝ)..l, w s) :=
        mul_le_mul_of_nonneg_left hQ hpos.le
    _ = μ * l * exp (-I l) + l * exp (-I l) * ∫ s in (0 : ℝ)..l, w s := by ring

end EmpiricalProcess.DifferentialInequality
