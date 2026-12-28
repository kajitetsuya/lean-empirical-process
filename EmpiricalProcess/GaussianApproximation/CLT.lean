/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.ComparisonMax
import Mathlib.Probability.Independence.Integration

/-!
# A high-dimensional CLT for maxima of sums by Lindeberg replacement

Literature target L4 (continued from `EmpiricalProcess.GaussianApproximation.ComparisonMax`).
Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597.
* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked in [CCK17]: notation and `p ≥ 3`, §1.1, p. 2312; `Lₙ`, `Mₙ(φ)` and (5),
p. 2312; Theorem 2.1 and Remark 2.1, p. 2313; Remark 2.2 (the earlier `n^{-1/8}` rate),
conditions (M.1), (M.2), (E.1), (E.2) and Proposition 2.1, p. 2314; Lemma 5.1 and the
definition of `ϱₙ`, p. 2322; Corollary 5.1 and Lemma A.1 (Nazarov), p. 2323; proof of
Lemma 5.1, p. 2325 onwards. [CCK14], Lemma 4.3, (19), p. 1586.

## Main results

1. **Third-order Taylor bound** (`ThirdDerivBdd.abs_taylor_le`): for a test function
   `F : ℝ^ι → ℝ` whose third partials satisfy `∑ᵢⱼₖ |∂ᵢ∂ⱼ∂ₖF| ≤ C3`,
   `|F(w + v) − F(w) − ∇F(w)·v − ½ vᵀ∇²F(w) v| ≤ C3 ‖v‖³_∞ / 6`.
2. **Lindeberg replacement** (`ThirdDerivBdd.abs_integral_add_sub_le` for one step,
   `ThirdDerivBdd.abs_integral_sum_sub_le` for sums): for independent pairs `(Xᵢ, Yᵢ)` with
   `E Xᵢ = E Yᵢ`, `E XᵢXᵢᵀ = E YᵢYᵢᵀ` and finite `E‖Xᵢ‖³_∞`, `E‖Yᵢ‖³_∞`,
   `|E F(∑Xᵢ) − E F(∑Yᵢ)| ≤ C3/6 · ∑ᵢ (E‖Xᵢ‖³_∞ + E‖Yᵢ‖³_∞)`.
3. **Smooth maximum** (`compSoftMaxThird`, `stepSoftMaxThird`): `z ↦ g(F_β(z − y))` fits the
   framework with `C3 = M₃ + 6 M₂ β + 6 M₁ β²` ([CCK14], Lemma 4.3 (19), already formalized as
   `GaussianApprox.sum_abs_comp_thirdPartial_le`); for the smooth step of
   `GaussianApproximation.ComparisonMax` (third derivative bound `stepC₃`, new here) this is
   `c₃/e³ + 6 c₂ β/e² + 6 c₁ β²/e`.
4. **CLT on rectangles**: `abs_rect_sum_sub_le` (explicit in `β, e`; combines 2–3 with the
   smoothing reduction `GaussianComparisonMax.abs_measureReal_rect_sub_le`),
   `abs_rect_sum_sub_le_rate` (optimized: `(c₃/6 + c₂ + c₁ + 2)(M (log p)² L³)^{1/4}` under the
   linear anti-concentration modulus `L` of `∑Yᵢ`), and `abs_rect_normalizedSum_sub_le_rate`
   (for `n^{-1/2} ∑`, with `E‖ξᵢ‖³_∞, E‖ηᵢ‖³_∞ ≤ B`:
   `(c₃/6 + c₂ + c₁ + 2)(2 B (log p)² L³ / √n)^{1/4}`).
5. **Non-vacuity** (`radGauss_hypotheses`, `map_radGaussX_apply`,
   `rademacherReal_ne_gaussianReal`, `radGaussY_antiConc`, `radGauss_rect_rate`): i.i.d.
   Rademacher-coordinate vectors against standard Gaussian vectors satisfy all Lindeberg
   hypotheses, their coordinates have the (non-Gaussian) Rademacher law, and for `n = 1` the
   union bound supplies anti-concentration, so every hypothesis of the rate theorem is met.

## Deviations and conventions (the library's own)

* **Method and rate.** [CCK17] proves Lemma 5.1 by a Slepian–Stein interpolation with
  leave-one-out and truncation, which yields the rate `(B² log⁷(pn)/n)^{1/6}` of Theorem 2.1 /
  Proposition 2.1. Here the smooth comparison is the classical third-order Lindeberg
  replacement without truncation. With Nazarov's `L = C √(log p)` the resulting rate is
  `C (B² (log p)⁷ / n)^{1/8}` (with `B` a bound on `E maxⱼ |ξᵢⱼ|³`). Its dependence on `n`
  matches the `n^{-1/8}` of [CCK17]'s reference [17] (Remark 2.2, p. 2314) — in `n` only — and
  is **weaker** in `n` than [CCK17], Theorem 2.1 (formalized, with the `n^{-1/6}` rate, in
  `EmpiricalProcess.GaussianApproximation.CLTRate`). The moment quantity is `E maxⱼ |ξᵢⱼ|³`
  rather than [CCK17]'s `Lₙ` plus the truncated tail `Mₙ(φ)`. Under (E.1) it is at most a
  constant times `B_n³ log³ p`, giving roughly `(B_n⁶ log¹³ p / n)^{1/8}`; under (E.2) with
  `q ≥ 3` it is at most `2^{3/q} B_n³` (Lyapunov). Neither bound is derived here.
* **Generality.** `Yᵢ` need not be Gaussian: only the first two moments of `Xᵢ` and `Yᵢ` must
  match, and each `Xᵢ` may depend on its own `Yᵢ` (only the pairs need be independent). No
  lower bound on variances ((M.1) of [CCK17]) is assumed; it enters only through the
  anti-concentration modulus `L`, which is a hypothesis here. For Gaussian `ηᵢ` it is supplied
  by Nazarov's inequality (`Nazarov.hasGaussianLaw_rect_sub_le`,
  `L = (√(2 log p) + 2) / √b`) in `EmpiricalProcess.GaussianApproximation.CLTGaussian`, which
  identifies the law of `n^{-1/2} ∑ ηᵢ` as Gaussian. `log p ≥ 1` is assumed in the optimized
  forms only.
* Norms on `ℝᵖ` are Mathlib's sup norms, so `E‖Xᵢ‖³ = E maxⱼ |Xᵢⱼ|³`. The smoothing constants
  `stepC₁, stepC₂, stepC₃` (bounds on the derivatives of `Real.smoothTransition`) are universal
  but not computed.
* The statements use a single probability space carrying all `Xᵢ, Yᵢ`, as in [CCK17], proof of
  Lemma 5.1 ("we may assume that ... are independent").

## Not formalized here

* [CCK17]'s Lemma 5.1, Corollary 5.1 and Theorem 2.1 (the `n^{-1/6}` rate) are formalized in
  `EmpiricalProcess.GaussianApproximation.CLTRate` (components in
  `EmpiricalProcess.GaussianApproximation.CLTKeyLemma`). Proposition 2.1 is not formalized.

## Formalized elsewhere

* Anti-concentration of the Gaussian sum, and an unconditional rectangle CLT: in
  `EmpiricalProcess.GaussianApproximation.CLTGaussian` (`hasGaussianLaw_normalizedSum`,
  `variance_normalizedSum_coord`: for independent, not necessarily identically distributed
  Gaussian `ηᵢ`, `n^{-1/2} ∑ ηᵢ` is Gaussian with coordinate variances `n⁻¹ ∑ᵢ Var ηᵢⱼ`;
  `abs_rect_normalizedSum_sub_le_gaussian` and `..._centred`: the rate theorem of this file
  with Nazarov's modulus, under `n⁻¹ ∑ᵢ Var ξᵢⱼ ≥ b > 0`).
* Bounds on `E maxⱼ |Yᵢⱼ|³` for Gaussian `Yᵢ` in terms of `log p`: in the same file
  (`integral_norm_pow_three_le_of_hasGaussianLaw_log`: `≤ 16 σ³ (log p)^{3/2}` for centered `Yᵢ`
  with `Var Yᵢⱼ ≤ σ²` and `log p ≥ 1`).
-/

namespace EmpiricalProcess
namespace HighDimCLT

open MeasureTheory ProbabilityTheory Real Set Filter GaussianComparison GaussianApprox
  GaussianComparisonMax
open scoped ENNReal NNReal Topology

/-! ### Third-order Taylor expansion -/

section Taylor

/-- Integration of a power bound: if `u(0) = 0` and `|u'(t)| ≤ K tᵐ` for `t ≥ 0`, then
`|u(t)| ≤ K/(m+1) · t^{m+1}` for `t ≥ 0`. -/
theorem abs_le_of_hasDerivAt_abs_le_pow {u u' : ℝ → ℝ} {K : ℝ} {m : ℕ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (h0 : u 0 = 0)
    (hb : ∀ t, 0 ≤ t → |u' t| ≤ K * t ^ m) :
    ∀ t, 0 ≤ t → |u t| ≤ K / (m + 1) * t ^ (m + 1) := by
  intro t ht
  set v : ℝ → ℝ := fun s => K / (m + 1) * s ^ (m + 1)
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hv : ∀ s, HasDerivAt v (K * s ^ m) s := by
    intro s
    have := (hasDerivAt_pow (m + 1) s).const_mul (K / (m + 1))
    refine this.congr_deriv ?_
    field_simp
    push_cast; ring
  have mono : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → MonotoneOn (fun s => v s - σ * u s) (Ici 0) := by
    intro σ hσ
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => K * s ^ m - σ * u' s)
      (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun s =>
        ((hv s).sub ((hu s).const_mul σ)).continuousAt).continuousOn
    · intro s _; exact ((hv s).sub ((hu s).const_mul σ)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have h1 := hb s (le_of_lt hs)
      rcases hσ with rfl | rfl
      · have := (abs_le.1 h1).2; linarith
      · have := (abs_le.1 h1).1; linarith
  have hv0 : v 0 = 0 := by simp [v]
  have a1 := mono 1 (Or.inl rfl) (Set.mem_Ici.2 le_rfl) ht ht
  have a2 := mono (-1) (Or.inr rfl) (Set.mem_Ici.2 le_rfl) ht ht
  simp only [hv0, h0] at a1 a2
  rw [abs_le]; constructor <;> simp only [v] at a1 a2 <;> linarith

variable {ι : Type*} [Fintype ι]

lemma hasDerivAt_line {G : (ι → ℝ) → ℝ} {c : ι → (ι → ℝ) → ℝ}
    (hG : ∀ z, HasFDerivAt G (∑ i, c i z • prj i) z) (w v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => G (w + s • v)) (∑ i, c i (w + t • v) * v i) t := by
  have hγ : HasDerivAt (fun s : ℝ => w + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add w
  have := (hG (w + t • v)).comp_hasDerivAt t hγ
  rw [sum_smul_prj_apply] at this
  exact this

end Taylor

/-- A test function `F : ℝ^ι → ℝ` with partial derivatives up to order three:
`D1 i = ∂ᵢF`, `D2 i j = ∂ⱼ∂ᵢF`, `D3 i j k = ∂ₖ∂ⱼ∂ᵢF`, with `|F| ≤ C0`, `|∂ᵢF| ≤ C1`,
`|∂ⱼ∂ᵢF| ≤ C2` and `∑ᵢⱼₖ |∂ₖ∂ⱼ∂ᵢF| ≤ C3`. Only `C3` enters the Lindeberg bound; `C0`, `C1`,
`C2` are used for integrability. (The library's own packaging: it extends
`GaussianComparison.BddSecondDeriv` by the third partials, `C0` and `C3`.) -/
structure ThirdDerivBdd {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ)
    extends BddSecondDeriv F where
  D3 : ι → ι → ι → (ι → ℝ) → ℝ
  C0 : ℝ
  C3 : ℝ
  hasFDerivAt_D2 : ∀ i j z, HasFDerivAt (D2 i j) (∑ k, D3 i j k z • prj k) z
  abs_le : ∀ z, |F z| ≤ C0
  sum_abs_D3_le : ∀ z, ∑ i, ∑ j, ∑ k, |D3 i j k z| ≤ C3

namespace ThirdDerivBdd

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} (h : ThirdDerivBdd F)
include h

lemma continuous : Continuous F :=
  continuous_iff_continuousAt.2 fun z => (h.hasFDerivAt z).continuousAt

lemma continuous_D1 (i : ι) : Continuous (h.D1 i) :=
  continuous_iff_continuousAt.2 fun z => (h.hasFDerivAt_D1 i z).continuousAt

lemma continuous_D2 (i j : ι) : Continuous (h.D2 i j) :=
  continuous_iff_continuousAt.2 fun z => (h.hasFDerivAt_D2 i j z).continuousAt

/-- **Third-order Taylor bound** in the sup norm: with `‖v‖ = maxᵢ |vᵢ|`,
`|F(w + v) − F(w) − ∑ᵢ ∂ᵢF(w) vᵢ − ½ ∑ᵢⱼ ∂ⱼ∂ᵢF(w) vⱼ vᵢ| ≤ C3 ‖v‖³ / 6`. -/
theorem abs_taylor_le (w v : ι → ℝ) :
    |F (w + v) - F w - ∑ i, h.D1 i w * v i - (∑ i, ∑ j, h.D2 i j w * v j * v i) / 2|
      ≤ h.C3 * ‖v‖ ^ 3 / 6 := by
  set φ1 : ℝ → ℝ := fun t => ∑ i, h.D1 i (w + t • v) * v i
  set φ2 : ℝ → ℝ := fun t => ∑ i, ∑ j, h.D2 i j (w + t • v) * v j * v i
  set φ3 : ℝ → ℝ := fun t => ∑ i, ∑ j, ∑ k, h.D3 i j k (w + t • v) * v k * v j * v i
  have d0 : ∀ t, HasDerivAt (fun s => F (w + s • v)) (φ1 t) t := fun t =>
    hasDerivAt_line h.hasFDerivAt w v t
  have d1 : ∀ t, HasDerivAt φ1 (φ2 t) t := by
    intro t
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (hasDerivAt_line (h.hasFDerivAt_D1 i) w v t).mul_const (v i))
    convert this using 1
    simp only [φ2, Finset.sum_mul]
  have d2 : ∀ t, HasDerivAt φ2 (φ3 t) t := by
    intro t
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        ((hasDerivAt_line (h.hasFDerivAt_D2 i j) w v t).mul_const (v j)).mul_const (v i)))
    convert this using 1
    simp only [φ3, Finset.sum_mul]
  set K := h.C3 * ‖v‖ ^ 3
  have b3 : ∀ t, 0 ≤ t → |φ3 t| ≤ K * t ^ 0 := by
    intro t _
    rw [pow_zero, mul_one]
    have hv : ∀ k, |v k| ≤ ‖v‖ := fun k => by
      have := norm_le_pi_norm v k; rwa [Real.norm_eq_abs] at this
    have hn : 0 ≤ ‖v‖ := norm_nonneg v
    have hterm : ∀ i j k, |h.D3 i j k (w + t • v) * v k * v j * v i|
        ≤ |h.D3 i j k (w + t • v)| * ‖v‖ ^ 3 := by
      intro i j k
      rw [abs_mul, abs_mul, abs_mul, pow_three]
      have := abs_nonneg (h.D3 i j k (w + t • v))
      have h1 := mul_le_mul (hv k) (hv j) (abs_nonneg _) hn
      have h2 := mul_le_mul h1 (hv i) (abs_nonneg _) (mul_nonneg hn hn)
      calc _ = |h.D3 i j k (w + t • v)| * (|v k| * |v j| * |v i|) := by ring
        _ ≤ |h.D3 i j k (w + t • v)| * (‖v‖ * ‖v‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left h2 this
        _ = _ := by ring
    calc |φ3 t| ≤ ∑ i, ∑ j, ∑ k, |h.D3 i j k (w + t • v) * v k * v j * v i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, ∑ k, |h.D3 i j k (w + t • v)| * ‖v‖ ^ 3 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hterm i j k
      _ = (∑ i, ∑ j, ∑ k, |h.D3 i j k (w + t • v)|) * ‖v‖ ^ 3 := by
          simp only [Finset.sum_mul]
      _ ≤ K := mul_le_mul_of_nonneg_right (h.sum_abs_D3_le _) (by positivity)
  -- integrate three times
  set ψ2 : ℝ → ℝ := fun t => φ2 t - φ2 0
  have e2 := abs_le_of_hasDerivAt_abs_le_pow (u := ψ2) (fun t => (d2 t).sub_const (φ2 0))
    (by simp [ψ2]) b3
  set ψ1 : ℝ → ℝ := fun t => φ1 t - φ1 0 - t * φ2 0
  have e1 := abs_le_of_hasDerivAt_abs_le_pow (u := ψ1) (u' := ψ2)
    (fun t => by
      have := ((d1 t).sub_const (φ1 0)).sub ((hasDerivAt_id t).mul_const (φ2 0))
      refine this.congr_deriv ?_
      simp [ψ2])
    (by simp [ψ1]) (fun t ht => e2 t ht)
  set ψ0 : ℝ → ℝ := fun t => F (w + t • v) - F (w + (0 : ℝ) • v) - t * φ1 0 - t ^ 2 / 2 * φ2 0
  have e0 := abs_le_of_hasDerivAt_abs_le_pow (u := ψ0) (u' := ψ1)
    (fun t => by
      have := (((d0 t).sub_const (F (w + (0 : ℝ) • v))).sub
        ((hasDerivAt_id t).mul_const (φ1 0))).sub
        (((hasDerivAt_pow 2 t).div_const 2).mul_const (φ2 0))
      refine this.congr_deriv ?_
      simp only [ψ1]; ring)
    (by simp [ψ0]) (fun t ht => e1 t ht) 1 zero_le_one
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (b3 0 le_rfl); simpa using this
  simp only [ψ0, φ1, φ2, one_smul, zero_smul, add_zero, one_pow, one_mul, mul_one] at e0
  calc _ = |F (w + v) - F w - ∑ i, h.D1 i w * v i
        - 1 / 2 * ∑ i, ∑ j, h.D2 i j w * v j * v i| := by congr 1; ring
    _ ≤ _ := e0
    _ = K / 6 := by push_cast; ring

end ThirdDerivBdd

/-! ### Lindeberg replacement -/

section Lindeberg

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

lemma le_one_add_pow_three {x : ℝ} (hx : 0 ≤ x) : x ≤ 1 + x ^ 3 := by
  rcases le_total x 1 with h | h
  · nlinarith [pow_nonneg hx 3]
  · nlinarith [mul_le_mul h h zero_le_one hx, mul_le_mul_of_nonneg_left h (sq_nonneg x)]

lemma sq_le_one_add_pow_three {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 1 + x ^ 3 := by
  rcases le_total x 1 with h | h
  · nlinarith [pow_nonneg hx 3, mul_le_mul h h hx zero_le_one]
  · nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

/-- A third absolute moment `E‖U‖³ < ∞` (sup norm) gives integrable coordinates. -/
lemma integrable_coord_of_pow_three {U : Ω → ι → ℝ} (hU : Measurable U)
    (h3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (j : ι) : Integrable (fun ω => U ω j) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3)
    ((measurable_pi_apply j).comp hU).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  exact (norm_le_pi_norm (U ω) j).trans (le_one_add_pow_three (norm_nonneg _))

/-- A third absolute moment gives integrable products of coordinates. -/
lemma integrable_coord_mul_of_pow_three {U : Ω → ι → ℝ} (hU : Measurable U)
    (h3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (j k : ι) :
    Integrable (fun ω => U ω j * U ω k) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3)
    (((measurable_pi_apply j).comp hU).mul
      ((measurable_pi_apply k).comp hU)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [norm_mul]
  refine le_trans ?_ (sq_le_one_add_pow_three (norm_nonneg (U ω)))
  rw [sq]
  exact mul_le_mul (norm_le_pi_norm (U ω) j) (norm_le_pi_norm (U ω) k) (norm_nonneg _)
    (norm_nonneg _)

namespace ThirdDerivBdd

variable {F : (ι → ℝ) → ℝ} (h : ThirdDerivBdd F)
include h

lemma integrable_comp {W : Ω → ι → ℝ} (hW : Measurable W) :
    Integrable (fun ω => F (W ω)) P :=
  Integrable.of_bound (h.continuous.measurable.comp hW).aestronglyMeasurable h.C0
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.abs_le _)

lemma integrable_D1_mul {W U : Ω → ι → ℝ} (hW : Measurable W) (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (i : ι) :
    Integrable (fun ω => h.D1 i (W ω) * U ω i) P :=
  (integrable_coord_of_pow_three hU hU3 i).bdd_mul
    ((h.continuous_D1 i).measurable.comp hW).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.abs_D1_le _ _)

lemma integrable_D2_mul {W U : Ω → ι → ℝ} (hW : Measurable W) (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (i j : ι) :
    Integrable (fun ω => h.D2 i j (W ω) * (U ω j * U ω i)) P :=
  (integrable_coord_mul_of_pow_three hU hU3 j i).bdd_mul
    ((h.continuous_D2 i j).measurable.comp hW).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.abs_D2_le _ _ _)

lemma integrable_taylorPoly {W U : Ω → ι → ℝ} (hW : Measurable W) (hU : Measurable U)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) :
    Integrable (fun ω => F (W ω) + ∑ i, h.D1 i (W ω) * U ω i
      + (∑ i, ∑ j, h.D2 i j (W ω) * (U ω j * U ω i)) / 2) P :=
  ((h.integrable_comp hW).add (integrable_finsetSum _ fun i _ =>
    h.integrable_D1_mul hW hU hU3 i)).add ((integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => h.integrable_D2_mul hW hU hU3 i j).div_const 2)

/-- The expectation of the second-order Taylor polynomial at an independent point `W`
factorizes into the moments of `U` of order one and two. -/
lemma integral_taylorPoly {W U : Ω → ι → ℝ} (hW : Measurable W) (hU : Measurable U)
    (hind : IndepFun W U P) (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) :
    ∫ ω, (F (W ω) + ∑ i, h.D1 i (W ω) * U ω i
      + (∑ i, ∑ j, h.D2 i j (W ω) * (U ω j * U ω i)) / 2) ∂P
      = ∫ ω, F (W ω) ∂P + ∑ i, (∫ ω, h.D1 i (W ω) ∂P) * ∫ ω, U ω i ∂P
        + (∑ i, ∑ j, (∫ ω, h.D2 i j (W ω) ∂P) * ∫ ω, U ω j * U ω i ∂P) / 2 := by
  have i0 : Integrable (fun ω => F (W ω)) P := h.integrable_comp hW
  have i1 : Integrable (fun ω => ∑ i, h.D1 i (W ω) * U ω i) P :=
    integrable_finsetSum _ fun i _ => h.integrable_D1_mul hW hU hU3 i
  have i2 : Integrable (fun ω => (∑ i, ∑ j, h.D2 i j (W ω) * (U ω j * U ω i)) / 2) P :=
    (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => h.integrable_D2_mul hW hU hU3 i j).div_const 2
  have i01 : Integrable (fun ω => F (W ω) + ∑ i, h.D1 i (W ω) * U ω i) P := i0.add i1
  rw [integral_add i01 i2, integral_add i0 i1, integral_div,
    integral_finsetSum _ fun i _ => h.integrable_D1_mul hW hU hU3 i,
    integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => h.integrable_D2_mul hW hU hU3 i j]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : IndepFun (fun ω => h.D1 i (W ω)) (fun ω => U ω i) P :=
      hind.comp (h.continuous_D1 i).measurable (measurable_pi_apply i)
    exact hi.integral_fun_mul_eq_mul_integral
      ((h.continuous_D1 i).measurable.comp hW).aestronglyMeasurable
      ((measurable_pi_apply i).comp hU).aestronglyMeasurable
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h.integrable_D2_mul hW hU hU3 i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : Measurable fun u : ι → ℝ => u j * u i :=
      (measurable_pi_apply j).mul (measurable_pi_apply i)
    have hij : IndepFun (fun ω => h.D2 i j (W ω)) (fun ω => U ω j * U ω i) P :=
      hind.comp (h.continuous_D2 i j).measurable hm
    exact hij.integral_fun_mul_eq_mul_integral
      ((h.continuous_D2 i j).measurable.comp hW).aestronglyMeasurable
      (hm.comp hU).aestronglyMeasurable

/-- **One Lindeberg replacement step.** If `W` is independent of `U` and of `V` (separately),
and `U`, `V` have finite third absolute moments (sup norm) and the same first and second
moments, then `|E F(W + U) − E F(W + V)| ≤ C3/6 · (E‖U‖³ + E‖V‖³)`. No Gaussianity is assumed,
and no joint law of `(U, V)` is involved. -/
theorem abs_integral_add_sub_le {W U V : Ω → ι → ℝ} (hW : Measurable W) (hU : Measurable U)
    (hV : Measurable V) (hWU : IndepFun W U P) (hWV : IndepFun W V P)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (hV3 : Integrable (fun ω => ‖V ω‖ ^ 3) P)
    (h1 : ∀ j, ∫ ω, U ω j ∂P = ∫ ω, V ω j ∂P)
    (h2 : ∀ j k, ∫ ω, U ω j * U ω k ∂P = ∫ ω, V ω j * V ω k ∂P) :
    |∫ ω, F (W ω + U ω) ∂P - ∫ ω, F (W ω + V ω) ∂P|
      ≤ h.C3 / 6 * (∫ ω, ‖U ω‖ ^ 3 ∂P + ∫ ω, ‖V ω‖ ^ 3 ∂P) := by
  set TU := fun ω => F (W ω) + ∑ i, h.D1 i (W ω) * U ω i
      + (∑ i, ∑ j, h.D2 i j (W ω) * (U ω j * U ω i)) / 2
  set TV := fun ω => F (W ω) + ∑ i, h.D1 i (W ω) * V ω i
      + (∑ i, ∑ j, h.D2 i j (W ω) * (V ω j * V ω i)) / 2
  have hT : ∫ ω, TU ω ∂P = ∫ ω, TV ω ∂P := by
    simp only [TU, TV]
    rw [h.integral_taylorPoly hW hU hWU hU3, h.integral_taylorPoly hW hV hWV hV3]
    simp only [h1, h2]
  have hR : ∀ (Z : Ω → ι → ℝ), Measurable Z → Integrable (fun ω => ‖Z ω‖ ^ 3) P →
      |∫ ω, (F (W ω + Z ω) - (F (W ω) + ∑ i, h.D1 i (W ω) * Z ω i
        + (∑ i, ∑ j, h.D2 i j (W ω) * (Z ω j * Z ω i)) / 2)) ∂P|
        ≤ h.C3 / 6 * ∫ ω, ‖Z ω‖ ^ 3 ∂P := by
    intro Z hZ hZ3
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hZ3.const_mul _) (ae_of_all _ fun ω => ?_)
    have := h.abs_taylor_le (W ω) (Z ω)
    calc _ = |F (W ω + Z ω) - F (W ω) - ∑ i, h.D1 i (W ω) * Z ω i
          - (∑ i, ∑ j, h.D2 i j (W ω) * Z ω j * Z ω i) / 2| := by
          simp only [mul_assoc, sub_sub]
      _ ≤ _ := this
      _ = _ := by ring
  have iU : Integrable (fun ω => F (W ω + U ω)) P := h.integrable_comp (hW.add hU)
  have iV : Integrable (fun ω => F (W ω + V ω)) P := h.integrable_comp (hW.add hV)
  have tU := h.integrable_taylorPoly hW hU hU3
  have tV := h.integrable_taylorPoly hW hV hV3
  have eU := integral_sub iU tU
  have eV := integral_sub iV tV
  have rU := hR U hU hU3
  have rV := hR V hV hV3
  rw [eU] at rU
  rw [eV] at rV
  change |∫ ω, F (W ω + U ω) ∂P - ∫ ω, TU ω ∂P| ≤ _ at rU
  change |∫ ω, F (W ω + V ω) ∂P - ∫ ω, TV ω ∂P| ≤ _ at rV
  rw [hT] at rU
  rw [abs_sub_comm] at rV
  calc _ ≤ |∫ ω, F (W ω + U ω) ∂P - ∫ ω, TV ω ∂P|
        + |∫ ω, TV ω ∂P - ∫ ω, F (W ω + V ω) ∂P| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **Lindeberg replacement for sums of independent vectors.** Let `(X₁, Y₁), …, (Xₙ, Yₙ)` be
independent pairs of random vectors in `ℝ^ι` (each `Xᵢ` may depend on its own `Yᵢ`), with
finite third absolute moments in the sup norm, and with `E Xᵢ = E Yᵢ` and
`E XᵢXᵢᵀ = E YᵢYᵢᵀ` for every `i`. Then for every `F` with `∑ |∂³F| ≤ C3`,
`|E F(∑ᵢ Xᵢ) − E F(∑ᵢ Yᵢ)| ≤ C3/6 · ∑ᵢ (E‖Xᵢ‖³ + E‖Yᵢ‖³)`.
This is the classical third-order Lindeberg (one-at-a-time) replacement. It is not the
method of [CCK17], §5, whose proof of Lemma 5.1 (p. 2325 onwards) uses a Slepian–Stein
interpolation with leave-one-out and truncation; here `Yᵢ` need not be Gaussian. -/
theorem abs_integral_sum_sub_le {n : ℕ} {X Y : Fin n → Ω → ι → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P) :
    |∫ ω, F (∑ i, X i ω) ∂P - ∫ ω, F (∑ i, Y i ω) ∂P|
      ≤ h.C3 / 6 * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) := by
  classical
  set H : ℕ → Ω → ι → ℝ := fun m ω => ∑ i : Fin n, if (i : ℕ) < m then Y i ω else X i ω
  set I : ℕ → ℝ := fun m => ∫ ω, F (H m ω) ∂P
  have hI0 : I 0 = ∫ ω, F (∑ i, X i ω) ∂P := by simp [I, H]
  have hIn : I n = ∫ ω, F (∑ i, Y i ω) ∂P := by simp [I, H, Fin.is_lt]
  have step : ∀ k : Fin n, |I k - I (k + 1)|
      ≤ h.C3 / 6 * (∫ ω, ‖X k ω‖ ^ 3 ∂P + ∫ ω, ‖Y k ω‖ ^ 3 ∂P) := by
    intro k
    set W : Ω → ι → ℝ := fun ω =>
      ∑ i ∈ Finset.univ.erase k, if (i : ℕ) < k then Y i ω else X i ω
    have hHk : ∀ ω, H k ω = W ω + X k ω := by
      intro ω
      simp only [H, W]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), ite_eq_right (lt_irrefl _),
        add_comm]
    have hHk1 : ∀ ω, H (k + 1) ω = W ω + Y k ω := by
      intro ω
      simp only [H, W]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ite_eq_left (Nat.lt_succ_self _), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : (i : ℕ) ≠ k := fun e => (Finset.ne_of_mem_erase hi) (Fin.ext e)
      have : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
      simp only [this]
    set Z : Fin n → Ω → (ι → ℝ) × (ι → ℝ) := fun i ω => (X i ω, Y i ω)
    have hZ : ∀ i, Measurable (Z i) := fun i => (hX i).prodMk (hY i)
    have hdisj : Disjoint (Finset.univ.erase k) {k} :=
      Finset.disjoint_singleton_right.2 (Finset.notMem_erase k _)
    have hI := hind.indepFun_finset (Finset.univ.erase k) {k} hdisj hZ
    set φ : (↥(Finset.univ.erase k) → (ι → ℝ) × (ι → ℝ)) → ι → ℝ := fun z =>
      ∑ i : ↥(Finset.univ.erase k), if ((i : Fin n) : ℕ) < k then (z i).2 else (z i).1
    have hφ : Measurable φ := by
      refine Finset.measurable_fun_sum _ fun i _ => ?_
      by_cases hi : ((i : Fin n) : ℕ) < k
      · simp only [hi, ite_true]; fun_prop
      · simp only [hi, ite_false]; fun_prop
    set ψ : (↥({k} : Finset (Fin n)) → (ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) :=
      fun z => z ⟨k, Finset.mem_singleton_self k⟩
    have hψ : Measurable ψ := measurable_pi_apply _
    have hWind : IndepFun W (fun ω => (X k ω, Y k ω)) P := by
      have := hI.comp hφ hψ
      convert this using 1
      · funext ω
        simp only [W, φ, Function.comp, Z]
        exact (Finset.sum_coe_sort _
          (fun i : Fin n => if (i : ℕ) < k then Y i ω else X i ω)).symm
      · rfl
    have hWm : Measurable W := by
      refine Finset.measurable_fun_sum _ fun i _ => ?_
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ite_true]; exact hY i
      · simp only [hi, ite_false]; exact hX i
    have := h.abs_integral_add_sub_le hWm (hX k) (hY k)
      (hWind.comp measurable_id measurable_fst) (hWind.comp measurable_id measurable_snd)
      (hX3 k) (hY3 k) (h1 k) (h2 k)
    simp only [I, hHk, hHk1]
    exact this
  rw [← hI0, ← hIn, ← Finset.sum_range_sub' I n, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun m => |I m - I (m + 1)|) n]
  exact Finset.sum_le_sum fun k _ => step k

end ThirdDerivBdd

end Lindeberg

/-! ### The smooth maximum as a test function with three bounded derivatives -/

section SoftMaxThird

-- Overlap note: `compSoftMaxThird` below and `GaussianComparisonMax.compSoftMaxBdd` compute the
-- same first and second partials of `g ∘ F_β` (the latter with the shift built in); they are
-- kept separate so as not to edit that file.
/-- Translation `z ↦ F(z − y)` preserves the derivative bounds. -/
noncomputable def ThirdDerivBdd.compSub {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
    (h : ThirdDerivBdd F) (y : ι → ℝ) : ThirdDerivBdd (fun z => F (z - y)) where
  D1 i z := h.D1 i (z - y)
  D2 i j z := h.D2 i j (z - y)
  D3 i j k z := h.D3 i j k (z - y)
  C0 := h.C0
  C1 := h.C1
  C2 := h.C2
  C3 := h.C3
  hasFDerivAt z := ((h.hasFDerivAt (z - y)).comp z ((hasFDerivAt_id z).sub_const y)).congr_fderiv
    (ContinuousLinearMap.comp_id _)
  hasFDerivAt_D1 i z := ((h.hasFDerivAt_D1 i (z - y)).comp z
    ((hasFDerivAt_id z).sub_const y)).congr_fderiv (ContinuousLinearMap.comp_id _)
  hasFDerivAt_D2 i j z := ((h.hasFDerivAt_D2 i j (z - y)).comp z
    ((hasFDerivAt_id z).sub_const y)).congr_fderiv (ContinuousLinearMap.comp_id _)
  abs_le z := h.abs_le (z - y)
  abs_D1_le i z := h.abs_D1_le i (z - y)
  abs_D2_le i j z := h.abs_D2_le i j (z - y)
  sum_abs_D3_le z := h.sum_abs_D3_le (z - y)

variable {p : ℕ} [NeZero p] {β : ℝ} {g g₁ g₂ g₃ : ℝ → ℝ}

omit [NeZero p] in
/-- A differentiable `u : ℝᵖ → ℝ` has derivative `∑ᵢ ∂ᵢu(z) πᵢ` with
`∂ᵢu(z) = Du(z)(eᵢ)`. -/
lemma hasFDerivAt_sum_single {u : (Fin p → ℝ) → ℝ} {z : Fin p → ℝ}
    (hu : DifferentiableAt ℝ u z) :
    HasFDerivAt u (∑ i, fderiv ℝ u z (Pi.single i 1) • prj i) z := by
  refine hu.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [sum_smul_prj_apply]
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma differentiableAt_comp_softMax_D1 (hβ : β ≠ 0) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (z : Fin p → ℝ) (i : Fin p) :
    DifferentiableAt ℝ (fun y => fderiv ℝ (fun w => g (softMax β w)) y (Pi.single i 1)) z := by
  have e : (fun y => fderiv ℝ (fun w => g (softMax β w)) y (Pi.single i 1))
      = fun y => g₁ (softMax β y) * softMaxWeight β y i :=
    funext fun y => fderiv_comp_softMax_single hβ hg y i
  rw [e]
  exact (differentiableAt_comp_softMax hβ hg₁ z).mul (differentiableAt_softMaxWeight hβ z i)

lemma differentiableAt_comp_softMax_D2 (hβ : β ≠ 0) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₃ t) t)
    (z : Fin p → ℝ) (i j : Fin p) :
    DifferentiableAt ℝ (fun y => fderiv ℝ (fun x => fderiv ℝ (fun w => g (softMax β w)) x
      (Pi.single i 1)) y (Pi.single j 1)) z := by
  have e : (fun y => fderiv ℝ (fun x => fderiv ℝ (fun w => g (softMax β w)) x
      (Pi.single i 1)) y (Pi.single j 1))
      = fun y => g₂ (softMax β y) * softMaxWeight β y i * softMaxWeight β y j
        + g₁ (softMax β y) * (β * softMaxW (softMaxWeight β y) i j) :=
    funext fun y => comp_secondPartial hβ hg hg₁ y i j
  rw [e]
  exact (((differentiableAt_comp_softMax hβ hg₂ z).mul
    (differentiableAt_softMaxWeight hβ z i)).mul (differentiableAt_softMaxWeight hβ z j)).add
    ((differentiableAt_comp_softMax hβ hg₁ z).mul
      ((differentiableAt_softMaxW hβ z i j).const_mul β))

/-- `z ↦ g(F_β(z))` with `|g| ≤ M₀`, `|g'| ≤ M₁`, `|g''| ≤ M₂`, `|g'''| ≤ M₃` has three bounded
derivatives in the sense of `ThirdDerivBdd`, with `C3 = M₃ + 6 M₂ β + 6 M₁ β²`
([CCK14], Lemma 4.3, (19), p. 1586, via `GaussianApprox.sum_abs_comp_thirdPartial_le`). -/
noncomputable def compSoftMaxThird (hβ : 0 < β) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₃ t) t)
    {M₀ M₁ M₂ M₃ : ℝ} (hM₀ : ∀ t, |g t| ≤ M₀) (hM₁ : ∀ t, |g₁ t| ≤ M₁)
    (hM₂ : ∀ t, |g₂ t| ≤ M₂) (hM₃ : ∀ t, |g₃ t| ≤ M₃) :
    ThirdDerivBdd (fun z : Fin p → ℝ => g (softMax β z)) where
  D1 i z := fderiv ℝ (fun w => g (softMax β w)) z (Pi.single i 1)
  D2 i j z := fderiv ℝ (fun x => fderiv ℝ (fun w => g (softMax β w)) x (Pi.single i 1)) z
    (Pi.single j 1)
  D3 i j k z := fderiv ℝ (fun y => fderiv ℝ (fun x => fderiv ℝ (fun w => g (softMax β w)) x
    (Pi.single i 1)) y (Pi.single j 1)) z (Pi.single k 1)
  C0 := M₀
  C1 := M₁
  C2 := M₂ + 2 * M₁ * β
  C3 := M₃ + 6 * M₂ * β + 6 * M₁ * β ^ 2
  hasFDerivAt z := hasFDerivAt_sum_single (differentiableAt_comp_softMax hβ.ne' hg z)
  hasFDerivAt_D1 i z := hasFDerivAt_sum_single (differentiableAt_comp_softMax_D1 hβ.ne' hg hg₁ z i)
  hasFDerivAt_D2 i j z :=
    hasFDerivAt_sum_single (differentiableAt_comp_softMax_D2 hβ.ne' hg hg₁ hg₂ z i j)
  abs_le z := hM₀ _
  abs_D1_le i z := by
    rw [fderiv_comp_softMax_single hβ.ne' hg, abs_mul,
      abs_of_nonneg (softMaxWeight_nonneg β _ i)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (softMaxWeight_le_one β _ i)).trans (hM₁ _)
  abs_D2_le i j z := by
    refine le_trans ?_ (sum_abs_comp_secondPartial_le hβ hg hg₁ hM₁ hM₂ z)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ =>
      abs_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun k => |fderiv ℝ (fun x => fderiv ℝ
      (fun w => g (softMax β w)) x (Pi.single i 1)) z (Pi.single k 1)|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  sum_abs_D3_le z := sum_abs_comp_thirdPartial_le hβ hg hg₁ hg₂ hM₁ hM₂ hM₃ z

end SoftMaxThird

/-! ### Third derivative of the smooth step -/

section Step3

lemma deriv3_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv (deriv (deriv smoothTransition)) t = 0 := by
  have : deriv (deriv smoothTransition) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
    exact deriv_deriv_smoothTransition_eq_zero hu
  rw [this.deriv_eq, deriv_const]

open scoped ContDiff in
lemma contDiff_deriv_deriv_smoothTransition : ContDiff ℝ ∞ (deriv (deriv smoothTransition)) :=
  (contDiff_infty_iff_deriv.1 contDiff_deriv_smoothTransition).2

lemma exists_bound_deriv3_smoothTransition :
    ∃ C, 0 ≤ C ∧ ∀ t, |deriv (deriv (deriv smoothTransition)) t| ≤ C :=
  exists_abs_le_of_eq_zero_off
    (contDiff_deriv_deriv_smoothTransition.continuous_deriv (by simp))
    fun _ ht => deriv3_smoothTransition_eq_zero ht

/-- `sup |s'''|` for `s = Real.smoothTransition` (a universal constant, not computed here; the
library's own constant). -/
noncomputable def stepC₃ : ℝ := exists_bound_deriv3_smoothTransition.choose

lemma stepC₃_nonneg : 0 ≤ stepC₃ := exists_bound_deriv3_smoothTransition.choose_spec.1

/-- The third derivative of `smoothStep e c`. -/
noncomputable def stepD3 (e c u : ℝ) : ℝ :=
  -(deriv (deriv (deriv smoothTransition)) ((u + c) / e) / e / e / e)

-- Overlap note: this mirrors `GaussianComparisonMax.hasDerivAt_smoothStepD1` one order up.
lemma hasDerivAt_smoothStepD2 (e c u : ℝ) : HasDerivAt (stepD2 e c) (stepD3 e c u) u := by
  have hs : HasDerivAt (deriv (deriv smoothTransition))
      (deriv (deriv (deriv smoothTransition)) ((u + c) / e)) ((u + c) / e) :=
    ((contDiff_infty_iff_deriv.1 contDiff_deriv_deriv_smoothTransition).1 _).hasDerivAt
  have := (((hs.comp u (((hasDerivAt_id u).add_const c).div_const e)).div_const e).div_const
    e).neg
  convert this using 1
  · funext u; simp [stepD2]
  · simp only [stepD3]; ring

lemma abs_stepD3_le {e : ℝ} (he : 0 < e) (c u : ℝ) : |stepD3 e c u| ≤ stepC₃ / e ^ 3 := by
  rw [stepD3, abs_neg, abs_div, abs_div, abs_div, abs_of_pos he, div_div, div_div,
    show e * (e * e) = e ^ 3 by ring]
  exact div_le_div_of_nonneg_right (exists_bound_deriv3_smoothTransition.choose_spec.2 _)
    (by positivity)

lemma abs_smoothStep_le (e c u : ℝ) : |smoothStep e c u| ≤ 1 := by
  rw [abs_of_nonneg (smoothStep_nonneg e c u)]; exact smoothStep_le_one e c u

variable {p : ℕ} [NeZero p]

/-- The smoothed indicator `z ↦ smoothStep e c (F_β(z − y))` of [CCK17], proof of Lemma 5.1,
Step 2, as a `ThirdDerivBdd` with
`C3 = c₃/e³ + 6 (c₂/e²) β + 6 (c₁/e) β²` (`cₖ = stepCₖ`). -/
noncomputable def stepSoftMaxThird {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (c : ℝ)
    (y : Fin p → ℝ) :
    ThirdDerivBdd (fun z : Fin p → ℝ => smoothStep e c (softMax β (z - y))) :=
  (compSoftMaxThird hβ (hasDerivAt_smoothStep e c) (hasDerivAt_smoothStepD1 e c)
    (hasDerivAt_smoothStepD2 e c) (abs_smoothStep_le e c) (abs_stepD1_le he c)
    (abs_stepD2_le he c) (abs_stepD3_le he c)).compSub y

lemma stepSoftMaxThird_C3 {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (c : ℝ) (y : Fin p → ℝ) :
    (stepSoftMaxThird hβ he c y).C3
      = stepC₃ / e ^ 3 + 6 * (stepC₂ / e ^ 2) * β + 6 * (stepC₁ / e) * β ^ 2 := rfl

end Step3

/-! ### Rectangles -/

section Rectangles

/-- Optimization of `K A / e³ + 2 L e` over `e > 0`: the infimum is at most
`(K + 2) (A L³)^{1/4}`. -/
lemma le_rate_of_forall_pos {D K A L : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hD : ∀ e : ℝ, 0 < e → D ≤ K * A / e ^ 3 + 2 * L * e) :
    D ≤ (K + 2) * (A * L ^ 3) ^ (1 / 4 : ℝ) := by
  set u := A ^ (((4 : ℕ) : ℝ)⁻¹)
  set w := L ^ (((4 : ℕ) : ℝ)⁻¹)
  have hu : 0 ≤ u := Real.rpow_nonneg hA _
  have hw : 0 ≤ w := Real.rpow_nonneg hL _
  have hu4 : u ^ 4 = A := Real.rpow_inv_natCast_pow (n := 4) hA (by norm_num)
  have hw4 : w ^ 4 = L := Real.rpow_inv_natCast_pow (n := 4) hL (by norm_num)
  have htarget : (A * L ^ 3) ^ (1 / 4 : ℝ) = u * w ^ 3 := by
    have e1 : A * L ^ 3 = (u * w ^ 3) ^ 4 := by rw [← hu4, ← hw4]; ring
    have e2 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  rw [htarget]
  have hb : ∀ δ : ℝ, 0 < δ → D ≤ K * u * (w + δ) ^ 3 + 2 * w ^ 3 * (u + δ) := by
    intro δ hδ
    have := hD ((u + δ) / (w + δ)) (by positivity)
    refine this.trans (add_le_add ?_ ?_)
    · rw [← hu4, div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      have h3 : u ^ 3 ≤ (u + δ) ^ 3 := pow_le_pow_left₀ hu (by linarith) 3
      have h0 : 0 ≤ K * u * (w + δ) ^ 3 := by positivity
      calc K * u ^ 4 * (w + δ) ^ 3 = (K * u * (w + δ) ^ 3) * u ^ 3 := by ring
        _ ≤ (K * u * (w + δ) ^ 3) * (u + δ) ^ 3 := mul_le_mul_of_nonneg_left h3 h0
    · rw [← hw4, show 2 * w ^ 4 * ((u + δ) / (w + δ)) = 2 * w ^ 4 * (u + δ) / (w + δ) by ring,
        div_le_iff₀ (by positivity)]
      have : 0 ≤ w ^ 3 * δ * (u + δ) := by positivity
      nlinarith
  have hcont : Continuous fun δ : ℝ => K * u * (w + δ) ^ 3 + 2 * w ^ 3 * (u + δ) := by
    fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hb δ hδ)
  calc D ≤ _ := this
    _ = (K + 2) * (u * w ^ 3) := by ring

variable {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **High-dimensional CLT for rectangles, explicit form (Lindeberg).** Let `(Xᵢ, Yᵢ)`,
`i = 1, …, n`, be independent pairs of random vectors in `ℝᵖ` with finite third absolute
moments `E maxⱼ |Xᵢⱼ|³`, `E maxⱼ |Yᵢⱼ|³`, and with `E Xᵢ = E Yᵢ`, `E XᵢXᵢᵀ = E YᵢYᵢᵀ`. Write
`M = ∑ᵢ (E‖Xᵢ‖³ + E‖Yᵢ‖³)` (sup norm). For `β, e > 0` and `y ∈ ℝᵖ`, if the rectangle
increments of width `β⁻¹ log p + e` of `∑ Yᵢ` have probability at most `ρ`, then
`|P(∑Xᵢ ≤ y) − P(∑Yᵢ ≤ y)| ≤ (c₃/e³ + 6 c₂ β/e² + 6 c₁ β²/e) M / 6 + ρ`
(`cₖ = stepCₖ`, the library's universal constants). Smoothing as in [CCK17], proof of
Lemma 5.1, Step 2, pp. 2330–2331; the smooth comparison is the third-order Lindeberg bound
`ThirdDerivBdd.abs_integral_sum_sub_le`, not [CCK17]'s Stein leave-one-out argument. -/
theorem abs_rect_sum_sub_le {n : ℕ} {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P)
    {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (y : Fin p → ℝ) {ρ : ℝ}
    (hρ : ∀ y' : Fin p → ℝ,
      P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ y' j + (Real.log p / β + e)}
        - P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ y' j} ≤ ρ) :
    |P.real {ω | ∀ j, (∑ i, X i ω) j ≤ y j} - P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ y j}|
      ≤ (stepC₃ / e ^ 3 + 6 * (stepC₂ / e ^ 2) * β + 6 * (stepC₁ / e) * β ^ 2) / 6
          * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) + ρ := by
  have hSX : Measurable fun ω => ∑ i, X i ω := Finset.measurable_fun_sum _ fun i _ => hX i
  have hSY : Measurable fun ω => ∑ i, Y i ω := Finset.measurable_fun_sum _ fun i _ => hY i
  set μ := P.map fun ω => ∑ i, X i ω
  set ν := P.map fun ω => ∑ i, Y i ω
  have hreal : ∀ (S : Ω → Fin p → ℝ), Measurable S → ∀ y' : Fin p → ℝ,
      (P.map S).real {w | ∀ j, w j ≤ y' j} = P.real {ω | ∀ j, S ω j ≤ y' j} :=
    fun S hS y' => map_measureReal_apply hS (measurableSet_le_all y')
  have hsm : ∀ c, |∫ w, smoothStep e c (softMax β (w - y)) ∂μ
      - ∫ w, smoothStep e c (softMax β (w - y)) ∂ν|
      ≤ (stepC₃ / e ^ 3 + 6 * (stepC₂ / e ^ 2) * β + 6 * (stepC₁ / e) * β ^ 2) / 6
          * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) := by
    intro c
    have hc : Continuous fun w : Fin p → ℝ => smoothStep e c (softMax β (w - y)) :=
      (stepSoftMaxThird hβ he c y).continuous
    rw [integral_map hSX.aemeasurable hc.aestronglyMeasurable,
      integral_map hSY.aemeasurable hc.aestronglyMeasurable]
    have := (stepSoftMaxThird hβ he c y).abs_integral_sum_sub_le hX hY hind hX3 hY3 h1 h2
    rw [stepSoftMaxThird_C3] at this
    exact this
  have hinc : ∀ y' : Fin p → ℝ, ν.real {w | ∀ j, w j ≤ y' j + (Real.log p / β + e)}
      - ν.real {w | ∀ j, w j ≤ y' j} ≤ ρ := by
    intro y'
    have e₁ := hreal _ hSY (fun j => y' j + (Real.log p / β + e))
    have e₂ := hreal _ hSY y'
    rw [e₁, e₂]
    exact hρ y'
  have key := abs_measureReal_rect_sub_le μ ν hβ he y (hsm _) (hsm _) (hinc y)
    (by simpa only [sub_add_cancel] using hinc fun j => y j - (Real.log p / β + e))
  have e₁ := hreal _ hSX y
  have e₂ := hreal _ hSY y
  rwa [e₁, e₂] at key

/-- **High-dimensional CLT for rectangles, optimized rate.** Under the hypotheses of
`abs_rect_sum_sub_le`, if `log p ≥ 1` and `∑ Yᵢ` satisfies the linear anti-concentration bound
`P(∑Yᵢ ≤ y' + a) − P(∑Yᵢ ≤ y') ≤ L a` for all `y'` and `a > 0`, then
`|P(∑Xᵢ ≤ y) − P(∑Yᵢ ≤ y)| ≤ (c₃/6 + c₂ + c₁ + 2) (M (log p)² L³)^{1/4}`,
`M = ∑ᵢ (E‖Xᵢ‖³ + E‖Yᵢ‖³)`. For Gaussian `Yᵢ`, Nazarov's inequality ([CCK17], Lemma A.1,
p. 2323; proved as `Nazarov.measureReal_rect_sub_le`) gives `L = C √(log p)`; see
`abs_rect_normalizedSum_sub_le_rate` for the normalized sum. -/
theorem abs_rect_sum_sub_le_rate {n : ℕ} {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P)
    (hlog : 1 ≤ Real.log p) {L : ℝ}
    (hL : ∀ (y' : Fin p → ℝ) (a : ℝ), 0 < a →
      P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ y' j + a}
        - P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ y' j} ≤ L * a)
    (y : Fin p → ℝ) :
    |P.real {ω | ∀ j, (∑ i, X i ω) j ≤ y j} - P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ y j}|
      ≤ (stepC₃ / 6 + stepC₂ + stepC₁ + 2)
        * ((∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) * Real.log p ^ 2 * L ^ 3)
          ^ (1 / 4 : ℝ) := by
  set M := ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)
  set lp := Real.log p
  have hL0 : 0 ≤ L := by
    have h := hL 0 1 one_pos
    have hm : P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ (0 : Fin p → ℝ) j}
        ≤ P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ (0 : Fin p → ℝ) j + 1} :=
      measureReal_mono fun x hx j => (hx j).trans (by simp)
    linarith
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
  have hlp : 0 < lp := by linarith
  have hK : 0 ≤ stepC₃ / 6 + stepC₂ + stepC₁ := by
    have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg; positivity
  have key := le_rate_of_forall_pos (D := |P.real {ω | ∀ j, (∑ i, X i ω) j ≤ y j}
      - P.real {ω | ∀ j, (∑ i, Y i ω) j ≤ y j}|) hK (by positivity : 0 ≤ M * lp ^ 2) hL0
    (fun e he => by
      have hβ : 0 < lp / e := by positivity
      have hb := abs_rect_sum_sub_le hX hY hind hX3 hY3 h1 h2 hβ he y
        (ρ := L * (lp / (lp / e) + e)) (fun y' => hL y' _ (by positivity))
      refine hb.trans (add_le_add ?_ (le_of_eq ?_))
      · have e1 : (stepC₃ / e ^ 3 + 6 * (stepC₂ / e ^ 2) * (lp / e)
            + 6 * (stepC₁ / e) * (lp / e) ^ 2) / 6 * M
            = (stepC₃ / 6 + stepC₂ * lp + stepC₁ * lp ^ 2) * M / e ^ 3 := by
          field_simp
        rw [e1]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1' : lp ≤ lp ^ 2 := by nlinarith
        have h2' : 1 ≤ lp ^ 2 := by nlinarith
        have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg
        have : stepC₃ / 6 + stepC₂ * lp + stepC₁ * lp ^ 2
            ≤ (stepC₃ / 6 + stepC₂ + stepC₁) * lp ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hM]
      · field_simp; ring)
  exact key

/-- **High-dimensional CLT for the normalized sum.** Let `(ξᵢ, ηᵢ)`, `i = 1, …, n`, be
independent pairs of random vectors in `ℝᵖ` with matching first and second moments and
`E maxⱼ |ξᵢⱼ|³ ≤ B`, `E maxⱼ |ηᵢⱼ|³ ≤ B`. Put `S^ξ = n^{-1/2} ∑ ξᵢ`, `S^η = n^{-1/2} ∑ ηᵢ`. If
`log p ≥ 1` and `S^η` anti-concentrates linearly with modulus `L`, then for every `y ∈ ℝᵖ`,
`|P(S^ξ ≤ y) − P(S^η ≤ y)| ≤ (c₃/6 + c₂ + c₁ + 2) (2 B (log p)² L³ / √n)^{1/4}`.
With Gaussian `ηᵢ` and Nazarov's `L = C √(log p)` ([CCK17], Lemma A.1) the rate is
`C' (B² (log p)⁷ / n)^{1/8}`. In `n` only, this is the `n^{-1/8}` of [CCK17]'s reference [17]
(see [CCK17], Remark 2.2, p. 2314); it is weaker than the `(B_n² log⁷(pn) / n)^{1/6}` of
[CCK17], Theorem 2.1 and Proposition 2.1, pp. 2313–2314 (with `B` a third moment of the
maximum, under (E.1) `B ≲ B_n³ log³ p`). The moment condition is a third moment of the maximum,
without truncation; [CCK17] instead uses `Lₙ` and the truncated `Mₙ(φ)`. For `n = 0` both
sides vanish. -/
theorem abs_rect_normalizedSum_sub_le_rate {n : ℕ}
    {ξ η : Fin n → Ω → Fin p → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω => (ξ i ω, η i ω)) P)
    (hξ3 : ∀ i, Integrable (fun ω => ‖ξ i ω‖ ^ 3) P)
    (hη3 : ∀ i, Integrable (fun ω => ‖η i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, ξ i ω j ∂P = ∫ ω, η i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, ξ i ω j * ξ i ω k ∂P = ∫ ω, η i ω j * η i ω k ∂P)
    {B : ℝ} (hBξ : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 3 ∂P ≤ B) (hBη : ∀ i, ∫ ω, ‖η i ω‖ ^ 3 ∂P ≤ B)
    (hlog : 1 ≤ Real.log p) {L : ℝ}
    (hL : ∀ (y' : Fin p → ℝ) (a : ℝ), 0 < a →
      P.real {ω | ∀ j, ((√n)⁻¹ • ∑ i, η i ω) j ≤ y' j + a}
        - P.real {ω | ∀ j, ((√n)⁻¹ • ∑ i, η i ω) j ≤ y' j} ≤ L * a)
    (y : Fin p → ℝ) :
    |P.real {ω | ∀ j, ((√n)⁻¹ • ∑ i, ξ i ω) j ≤ y j}
        - P.real {ω | ∀ j, ((√n)⁻¹ • ∑ i, η i ω) j ≤ y j}|
      ≤ (stepC₃ / 6 + stepC₂ + stepC₁ + 2)
        * (2 * B * Real.log p ^ 2 * L ^ 3 / √n) ^ (1 / 4 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set c : ℝ := (√n)⁻¹ with hc_def
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  set X : Fin n → Ω → Fin p → ℝ := fun i ω => c • ξ i ω
  set Y : Fin n → Ω → Fin p → ℝ := fun i ω => c • η i ω
  have hSX : ∀ ω, ∑ i, X i ω = c • ∑ i, ξ i ω := fun ω => (Finset.smul_sum ..).symm
  have hSY : ∀ ω, ∑ i, Y i ω = c • ∑ i, η i ω := fun ω => (Finset.smul_sum ..).symm
  have hnorm : ∀ v : Fin p → ℝ, ‖c • v‖ ^ 3 = c ^ 3 * ‖v‖ ^ 3 := by
    intro v; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  have hX : ∀ i, Measurable (X i) := fun i => (hξ i).const_smul c
  have hY : ∀ i, Measurable (Y i) := fun i => (hη i).const_smul c
  have hind' : iIndepFun (fun i ω => (X i ω, Y i ω)) P :=
    hind.comp (fun _ q => (c • q.1, c • q.2)) (fun _ => by fun_prop)
  have hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P := fun i => by
    simp only [X, hnorm]; exact (hξ3 i).const_mul _
  have hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P := fun i => by
    simp only [Y, hnorm]; exact (hη3 i).const_mul _
  have h1' : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P := fun i j => by
    simp only [X, Y, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, h1]
  have hsq : ∀ a b : ℝ, c * a * (c * b) = c ^ 2 * (a * b) := fun a b => by ring
  have h2' : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P :=
    fun i j k => by
      simp only [X, Y, Pi.smul_apply, smul_eq_mul, hsq]
      rw [integral_const_mul, integral_const_mul, h2]
  have main := abs_rect_sum_sub_le_rate hX hY hind' hX3 hY3 h1' h2' hlog
    (fun y' a ha => by simp only [hSY]; exact hL y' a ha) y
  simp only [hSX, hSY] at main
  refine main.trans (mul_le_mul_of_nonneg_left ?_ (by
    have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg; positivity))
  have hL0 : 0 ≤ L := by
    have h := hL 0 1 one_pos
    have hm : P.real {ω | ∀ j, (c • ∑ i, η i ω) j ≤ (0 : Fin p → ℝ) j}
        ≤ P.real {ω | ∀ j, (c • ∑ i, η i ω) j ≤ (0 : Fin p → ℝ) j + 1} :=
      measureReal_mono fun x hx j => (hx j).trans (by simp)
    linarith
  have hM0 : 0 ≤ ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) :=
    Finset.sum_nonneg fun i _ =>
      add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
  have hnc : (n : ℝ) * c ^ 2 = 1 := by
    rw [hc_def, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')
  have hMle : ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) ≤ 2 * B * c := by
    calc ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)
        = ∑ i, c ^ 3 * (∫ ω, ‖ξ i ω‖ ^ 3 ∂P + ∫ ω, ‖η i ω‖ ^ 3 ∂P) := by
          simp only [X, Y, hnorm, integral_const_mul, mul_add]
      _ ≤ ∑ _i : Fin n, c ^ 3 * (2 * B) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by linarith [hBξ i, hBη i]) (by positivity)
      _ = 2 * B * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linear_combination (2 * B * c) * hnc
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  calc (∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) * Real.log p ^ 2 * L ^ 3
      ≤ 2 * B * c * Real.log p ^ 2 * L ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMle (by positivity))
          (by positivity)
    _ = _ := by rw [hc_def, div_eq_mul_inv]; ring

end Rectangles

/-! ### Non-vacuity: Rademacher coordinates against Gaussian coordinates -/

section Example

/-- The Rademacher law `(δ₁ + δ₋₁)/2` on `ℝ`. -/
noncomputable def rademacherReal : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

instance : IsProbabilityMeasure rademacherReal :=
  ⟨by simp [rademacherReal, ENNReal.inv_two_add_inv_two]⟩

lemma integrable_rademacherReal (f : ℝ → ℝ) : Integrable f rademacherReal :=
  ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
    (by simp)

lemma integral_rademacherReal (f : ℝ → ℝ) :
    ∫ t, f t ∂rademacherReal = (f 1 + f (-1)) / 2 := by
  rw [rademacherReal, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]; ring

/-! Moments of a vector with i.i.d. coordinates of law `ν` (with `E t = 0`, `E t² = 1`,
`E |t|³ < ∞`): mean zero, identity covariance, finite third moment of the maximum. -/

/-- Coordinates of a vector with i.i.d. mean-zero coordinates have mean zero. -/
lemma integral_coord_pi {p : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : ∫ t, t ∂ν = 0) (j : Fin p) :
    ∫ x, x j ∂(Measure.pi fun _ : Fin p => ν) = 0 := by
  rw [integral_comp_eval (μ := fun _ : Fin p => ν) (f := fun t : ℝ => t) (i := j)
    aestronglyMeasurable_id]
  exact hmean

lemma integral_coord_mul_pi {p : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : ∫ t, t ∂ν = 0) (hvar : ∫ t, t ^ 2 ∂ν = 1) (j k : Fin p) :
    ∫ x, x j * x k ∂(Measure.pi fun _ : Fin p => ν) = if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk
    rw [integral_comp_eval (μ := fun _ : Fin p => ν) (f := fun t : ℝ => t * t) (i := j)
      (by fun_prop)]
    simpa [sq] using hvar
  · have hind : IndepFun (fun x : Fin p → ℝ => x j) (fun x => x k)
        (Measure.pi fun _ : Fin p => ν) :=
      (iIndepFun_pi (μ := fun _ : Fin p => ν) (X := fun _ : Fin p => (id : ℝ → ℝ))
        (fun _ => aemeasurable_id)).indepFun hjk
    rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable]
    have := integral_coord_pi ν hmean j
    rw [this, zero_mul]

lemma norm_pow_three_le_sum {p : ℕ} (x : Fin p → ℝ) : ‖x‖ ^ 3 ≤ ∑ j, |x j| ^ 3 := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 < ‖x‖ := by
    have : 0 ≤ ∑ j, |x j| ^ 3 := Finset.sum_nonneg fun j _ => by positivity
    have : 0 < ‖x‖ ^ 3 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at this; simp at this
  have : ‖x‖ < ‖x‖ := by
    refine (pi_norm_lt_iff h0).2 fun j => ?_
    rw [Real.norm_eq_abs]
    refine lt_of_pow_lt_pow_left₀ 3 (norm_nonneg _) ?_
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => |x j| ^ 3)
      (fun j _ => by positivity) (Finset.mem_univ j)) hlt
  exact lt_irrefl _ this

lemma integrable_norm_pow_three_pi {p : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h3 : Integrable (fun t => |t| ^ 3) ν) :
    Integrable (fun x : Fin p → ℝ => ‖x‖ ^ 3) (Measure.pi fun _ : Fin p => ν) := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ
    (f := fun j (x : Fin p → ℝ) => |x j| ^ 3) fun j _ =>
    integrable_comp_eval (μ := fun _ : Fin p => ν) (i := j) h3)
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_pow_three_le_sum x

lemma integral_sq_gaussianReal_std : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at h
  simpa [integral_id_gaussianReal] using h

lemma integrable_abs_pow_three_gaussianReal :
    Integrable (fun t : ℝ => |t| ^ 3) (gaussianReal 0 1) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow (by norm_num)

/-- The Rademacher law is not a nondegenerate Gaussian law: it has an atom at `1`. -/
theorem rademacherReal_ne_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    rademacherReal ≠ gaussianReal m v := by
  intro heq
  have h1 : rademacherReal {1} ≠ 0 := by simp [rademacherReal]
  rw [heq] at h1
  have := nullSingletonClass_gaussianReal (μ := m) hv
  exact h1 (measure_singleton 1)

/-- The product law of `n` independent pairs (vector with i.i.d. Rademacher coordinates,
standard Gaussian vector in `ℝᵖ`); within a pair the two components are independent. -/
noncomputable def radGaussMeasure (n p : ℕ) : Measure (Fin n → (Fin p → ℝ) × (Fin p → ℝ)) :=
  Measure.pi fun _ => (Measure.pi fun _ : Fin p => rademacherReal).prod (gaussPi (Fin p))

instance (n p : ℕ) : IsProbabilityMeasure (radGaussMeasure n p) := by
  unfold radGaussMeasure; infer_instance

/-- The `i`-th Rademacher-coordinate vector. -/
def radGaussX (n p : ℕ) (i : Fin n) (ω : Fin n → (Fin p → ℝ) × (Fin p → ℝ)) : Fin p → ℝ :=
  (ω i).1

/-- The `i`-th standard Gaussian vector. -/
def radGaussY (n p : ℕ) (i : Fin n) (ω : Fin n → (Fin p → ℝ) × (Fin p → ℝ)) : Fin p → ℝ :=
  (ω i).2

lemma measurePreserving_radGaussX (n p : ℕ) (i : Fin n) :
    MeasurePreserving (radGaussX n p i) (radGaussMeasure n p)
      (Measure.pi fun _ : Fin p => rademacherReal) :=
  (measurePreserving_fst).comp (measurePreserving_eval _ i)

lemma measurePreserving_radGaussY (n p : ℕ) (i : Fin n) :
    MeasurePreserving (radGaussY n p i) (radGaussMeasure n p) (gaussPi (Fin p)) :=
  (measurePreserving_snd).comp (measurePreserving_eval _ i)

/-- Each coordinate `Xᵢⱼ` has the Rademacher law (so it is not Gaussian, by
`rademacherReal_ne_gaussianReal`). -/
theorem map_radGaussX_apply (n p : ℕ) (i : Fin n) (j : Fin p) :
    (radGaussMeasure n p).map (fun ω => radGaussX n p i ω j) = rademacherReal :=
  ((measurePreserving_eval _ j).comp (measurePreserving_radGaussX n p i)).map_eq

private lemma radGaussX_integrable_three (n p : ℕ) (i : Fin n) :
    Integrable (fun ω => ‖radGaussX n p i ω‖ ^ 3) (radGaussMeasure n p) := by
  exact (measurePreserving_radGaussX n p i).integrable_comp_of_integrable
      (g := fun x => ‖x‖ ^ 3)
      (integrable_norm_pow_three_pi (p := p) rademacherReal (integrable_rademacherReal _))

private lemma radGaussY_integrable_three (n p : ℕ) (i : Fin n) :
    Integrable (fun ω => ‖radGaussY n p i ω‖ ^ 3) (radGaussMeasure n p) := by
  exact (measurePreserving_radGaussY n p i).integrable_comp_of_integrable
      (g := fun x => ‖x‖ ^ 3)
      (integrable_norm_pow_three_pi (p := p) (gaussianReal 0 1) integrable_abs_pow_three_gaussianReal)

/-- **Non-vacuity of the Lindeberg hypotheses with non-Gaussian summands.** The vectors `Xᵢ`
with i.i.d. Rademacher coordinates and the standard Gaussian vectors `Yᵢ` under
`radGaussMeasure n p` satisfy every hypothesis of `abs_rect_sum_sub_le` (and of
`ThirdDerivBdd.abs_integral_sum_sub_le`) other than anti-concentration; anti-concentration is
supplied for `n = 1` by `radGaussY_antiConc`. -/
theorem radGauss_hypotheses (n p : ℕ) :
    (∀ i, Measurable (radGaussX n p i)) ∧ (∀ i, Measurable (radGaussY n p i)) ∧
    iIndepFun (fun i ω => (radGaussX n p i ω, radGaussY n p i ω)) (radGaussMeasure n p) ∧
    (∀ i, Integrable (fun ω => ‖radGaussX n p i ω‖ ^ 3) (radGaussMeasure n p)) ∧
    (∀ i, Integrable (fun ω => ‖radGaussY n p i ω‖ ^ 3) (radGaussMeasure n p)) ∧
    (∀ i j, ∫ ω, radGaussX n p i ω j ∂radGaussMeasure n p
      = ∫ ω, radGaussY n p i ω j ∂radGaussMeasure n p) ∧
    (∀ i j k, ∫ ω, radGaussX n p i ω j * radGaussX n p i ω k ∂radGaussMeasure n p
      = ∫ ω, radGaussY n p i ω j * radGaussY n p i ω k ∂radGaussMeasure n p) := by
  have mpX := measurePreserving_radGaussX n p
  have mpY := measurePreserving_radGaussY n p
  have hint : ∀ {Z : (Fin n → (Fin p → ℝ) × (Fin p → ℝ)) → Fin p → ℝ}
      {ρ : Measure (Fin p → ℝ)}, MeasurePreserving Z (radGaussMeasure n p) ρ →
      ∀ {g : (Fin p → ℝ) → ℝ}, Continuous g →
      ∫ ω, g (Z ω) ∂radGaussMeasure n p = ∫ x, g x ∂ρ := by
    intro Z ρ hZ g hg
    rw [← hZ.map_eq, integral_map hZ.measurable.aemeasurable hg.aestronglyMeasurable]
  have rmean : ∫ t, t ∂rademacherReal = 0 := by rw [integral_rademacherReal]; ring
  have rvar : ∫ t, t ^ 2 ∂rademacherReal = 1 := by rw [integral_rademacherReal]; ring
  refine ⟨fun i => (mpX i).measurable, fun i => (mpY i).measurable, ?_, radGaussX_integrable_three n p,
    radGaussY_integrable_three n p, fun i j => ?_, fun i j k => ?_⟩
  · exact iIndepFun_pi
      (μ := fun _ : Fin n => (Measure.pi fun _ : Fin p => rademacherReal).prod (gaussPi (Fin p)))
      (X := fun _ => id) (fun _ => aemeasurable_id)
  · rw [hint (mpX i) (g := fun x => x j) (by fun_prop),
      hint (mpY i) (g := fun x => x j) (by fun_prop),
      integral_coord_pi _ rmean, integral_coord_pi _ integral_id_gaussianReal]
  · rw [hint (mpX i) (g := fun x => x j * x k) (by fun_prop),
      hint (mpY i) (g := fun x => x j * x k) (by fun_prop),
      integral_coord_mul_pi _ rmean rvar, integral_coord_mul_pi _ integral_id_gaussianReal
        integral_sq_gaussianReal_std]

open scoped Matrix in
/-- For `n = 1` the Gaussian sum is a standard Gaussian vector, and the union bound
`GaussianComparisonMax.rect_increment_mulVec_le_union` (with `B = I`, `b = 1`) gives the
linear anti-concentration hypothesis with `L = p / √(2π)`. -/
theorem radGaussY_antiConc (p : ℕ) (y' : Fin p → ℝ) (a : ℝ) (ha : 0 < a) :
    (radGaussMeasure 1 p).real {ω | ∀ j, (∑ i, radGaussY 1 p i ω) j ≤ y' j + a}
      - (radGaussMeasure 1 p).real {ω | ∀ j, (∑ i, radGaussY 1 p i ω) j ≤ y' j}
      ≤ p / √(2 * π * 1) * a := by
  have hmp := measurePreserving_radGaussY 1 p 0
  have e : ∀ z : Fin p → ℝ,
      (radGaussMeasure 1 p).real {ω | ∀ j, (∑ i, radGaussY 1 p i ω) j ≤ z j}
        = (gaussPi (Fin p)).real {x | ∀ j, ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ x) j ≤ z j} := by
    intro z
    simp only [Fin.sum_univ_one, Matrix.one_mulVec]
    rw [← hmp.map_eq, map_measureReal_apply hmp.measurable (measurableSet_le_all z)]
    rfl
  have e₁ := e (fun j => y' j + a)
  have e₂ := e y'
  rw [e₁, e₂]
  exact rect_increment_mulVec_le_union 1 one_pos
    (fun j => by simp [Matrix.one_apply]) y' a ha

/-- **Non-vacuity of the rate theorem.** For `n = 1`, Rademacher against Gaussian, every
hypothesis of `abs_rect_sum_sub_le_rate` is discharged (anti-concentration by the union bound,
`L = p / √(2π)`). The instance is small (`n = 1`), so the bound itself is not informative; it
shows that the hypotheses are jointly satisfiable by non-Gaussian summands. -/
theorem radGauss_rect_rate (p : ℕ) [NeZero p] (hlog : 1 ≤ Real.log p) (y : Fin p → ℝ) :
    |(radGaussMeasure 1 p).real {ω | ∀ j, (∑ i, radGaussX 1 p i ω) j ≤ y j}
        - (radGaussMeasure 1 p).real {ω | ∀ j, (∑ i, radGaussY 1 p i ω) j ≤ y j}|
      ≤ (stepC₃ / 6 + stepC₂ + stepC₁ + 2)
        * ((∑ i, (∫ ω, ‖radGaussX 1 p i ω‖ ^ 3 ∂radGaussMeasure 1 p
            + ∫ ω, ‖radGaussY 1 p i ω‖ ^ 3 ∂radGaussMeasure 1 p)) * Real.log p ^ 2
          * (p / √(2 * π * 1)) ^ 3) ^ (1 / 4 : ℝ) := by
  obtain ⟨hX, hY, hind, hX3, hY3, h1, h2⟩ := radGauss_hypotheses 1 p
  exact abs_rect_sum_sub_le_rate hX hY hind hX3 hY3 h1 h2 hlog (radGaussY_antiConc p) y

end Example

end HighDimCLT
end EmpiricalProcess
