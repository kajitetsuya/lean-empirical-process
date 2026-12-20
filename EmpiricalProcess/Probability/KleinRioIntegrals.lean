/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.DifferentialInequality
import EmpiricalProcess.Probability.KleinRioNumerics

/-!
# The integrals `I` and `J` of Problems 2.15.8 and 2.15.9

van der Vaart and Wellner (2023), §2.15, Problems and Complements 8 and 9 (printed p. 376), used
in the proof of Theorem 2.15.11 (pp. 371–374) for the bound (2.15.20) and the cumulant bound on
p. 373. With `ν(λ) = (e^{2λ} + 1)/2`, `γ = ν log ν` and `α(λ) = (1 − γ(λ))/λ`:

* `kleinRioI`: `I(λ) = ∫₀^λ γ(s)/s ds`; `intervalIntegrable_gamNu_div`: `γ(s)/s` is integrable on
  every bounded interval (`|γ(s)/s| ≤ ν(s)(1 + |s|/2)`), so `I` is well defined (the book:
  `γ(s) = O(s)` as `s → 0`); `hasDerivAt_kleinRioI`: `I' = γ(s)/s` for `s > 0`.
* `kleinRioJ`: `J(λ) = ½ ∫₀^λ s⁻² e^{I(s)}(e^{2s} − 1)eˢ(e^{−s} − 1 + s) ds`.

## Main results

* `le_of_deriv_sub_alpha_mul_le`: **Problem 2.15.8** as stated in the book, for `Λ` absolutely
  continuous on `[0, 1]` (the general form is
  `EmpiricalProcess.DifferentialInequality.le_of_deriv_sub_one_sub_div_mul_le`).
* `kleinRio_mul_one_sub_exp_neg_le`: **Problem 2.15.9(ii)**,
  `λ(1 − e^{−I(λ)}) ≤ 2(e^{3λ} − 1 − 3λ)/9` for every `λ ≥ 0`.
* `kleinRio_mul_exp_neg_mul_J_add_le`: **Problem 2.15.9(i)**,
  `λe^{−I(λ)}J(λ) + e^λ − 1 − λ ≤ (e^{3λ} − 1 − 3λ)/9` for every `λ ≥ 0`.
* `supersol_mean_of_nonneg`, `supersol_var_of_nonneg`: the two supersolution inequalities of
  `EmpiricalProcess.Probability.KleinRioNumerics` for every `λ ≥ 0` (there: `0 ≤ λ ≤ 9/20`).

## Proof of Problem 2.15.9

The book gives no proof. Both inequalities are comparisons for the linear equations solved by the
left sides. `W = 1 − e^{−I}` solves `λW' = γ(1 − W)` and `Y = e^{−I}J` solves
`λY' = −γY + ½λ⁻¹(e^{2λ} − 1)e^λ(e^{−λ} − 1 + λ)`; the right sides of (ii) and (i), divided by
`λ`, are supersolutions by the inequalities `supersol_mean_of_nonneg` and
`supersol_var_of_nonneg`. In integrated form, with `φ(λ) = (e^{3λ} − 1 − 3λ)/9` and
`ψ(λ) = e^λ − 1 − λ`, the functions `e^{I(s)}(2φ(s)/s − 1) + 1` and
`e^{I(s)}(φ − ψ)(s)/s − J(s)` are nondecreasing on `[0, ∞)` and vanish at `0`. The
supersolution inequalities are proved by the polynomial certificates of `KleinRioNumerics` for
`λ ≤ 1` (for the first one, when `2φ(λ) ≤ λ`, which forces `λ ≤ 1`) and by elementary bounds
otherwise.
-/

namespace EmpiricalProcess.KleinRio

open Real MeasureTheory Set Filter Topology intervalIntegral
open EmpiricalProcess.DifferentialInequality

/-! ### The functions `α`, `I`, `J` -/

/-- `α(λ) = (1 − γ(λ))/λ` (Problem 2.15.8, p. 376). -/
noncomputable def kleinRioAlpha (l : ℝ) : ℝ := (1 - gamNu l) / l

/-- `I(λ) = ∫₀^λ γ(s)/s ds`, `γ = ν log ν` (Problems 2.15.8–2.15.9, p. 376). -/
noncomputable def kleinRioI (l : ℝ) : ℝ := integralDivSelf gamNu l

/-- The integrand of `J`: `s⁻² e^{I(s)}(e^{2s} − 1)eˢ(e^{−s} − 1 + s)`. -/
noncomputable def kleinRioJIntegrand (s : ℝ) : ℝ :=
  (s ^ 2)⁻¹ * exp (kleinRioI s) * (exp (2 * s) - 1) * exp s * (exp (-s) - 1 + s)

/-- `J(λ) = ½ ∫₀^λ s⁻² e^{I(s)}(e^{2s} − 1)eˢ(e^{−s} − 1 + s) ds` (Problem 2.15.9, p. 376). -/
noncomputable def kleinRioJ (l : ℝ) : ℝ := (1 / 2) * ∫ s in (0 : ℝ)..l, kleinRioJIntegrand s

theorem continuous_nuCosh : Continuous nuCosh := by unfold nuCosh; fun_prop

theorem continuous_gamNu : Continuous gamNu := by
  unfold gamNu
  exact continuous_nuCosh.mul (continuous_nuCosh.log fun l => (nu_pos l).ne')

/-- `|γ(s)/s| ≤ ν(s)(1 + |s|/2)`, from `s ≤ log ν(s) ≤ s + s²/2`. -/
theorem abs_gamNu_div_le (s : ℝ) : |gamNu s / s| ≤ nuCosh s * (1 + |s| / 2) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [div_zero, abs_zero]
    have := nu_pos 0
    positivity
  have h1 := le_log_nu s
  have h2 := log_nu_le s
  have hlog : |log (nuCosh s)| ≤ |s| * (1 + |s| / 2) := by
    have hsq : s ^ 2 = |s| * |s| := by rw [← sq_abs, sq]
    rw [abs_le]
    constructor
    · rcases le_or_gt 0 s with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
    · rcases le_or_gt 0 s with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
  rw [gamNu, mul_div_assoc, abs_mul, abs_of_pos (nu_pos s), abs_div]
  refine mul_le_mul_of_nonneg_left ?_ (nu_pos s).le
  rw [div_le_iff₀ (abs_pos.2 hs)]
  linarith

/-- `γ(s)/s` is integrable on every bounded interval. -/
theorem intervalIntegrable_gamNu_div (a b : ℝ) :
    IntervalIntegrable (fun s => gamNu s / s) volume a b := by
  refine IntervalIntegrable.mono_fun'
    (g := fun s => nuCosh s * (1 + |s| / 2))
    ((by unfold nuCosh; fun_prop : Continuous fun s => nuCosh s * (1 + |s| / 2)).intervalIntegrable
      a b) ?_ ?_
  · exact (continuous_gamNu.measurable.div measurable_id).aestronglyMeasurable
  · exact Eventually.of_forall fun s => by
      show ‖gamNu s / s‖ ≤ _; rw [Real.norm_eq_abs]; exact abs_gamNu_div_le s

theorem continuous_kleinRioI : Continuous kleinRioI :=
  continuous_primitive (fun a b => intervalIntegrable_gamNu_div a b) 0

theorem kleinRioI_zero : kleinRioI 0 = 0 := by simp [kleinRioI, integralDivSelf]

/-- `I'(s) = γ(s)/s` for `s ≠ 0`. -/
theorem hasDerivAt_kleinRioI {s : ℝ} (hs : s ≠ 0) : HasDerivAt kleinRioI (gamNu s / s) s :=
  integral_hasDerivAt_right (intervalIntegrable_gamNu_div 0 s)
    (continuous_gamNu.measurable.div measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_gamNu.continuousAt.div continuousAt_id hs)

/-- `0 ≤ e^{2s} − 1 ≤ 2s e^{2s}` for `s ≥ 0`. -/
theorem exp_two_mul_sub_one_le {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ exp (2 * s) - 1 ∧ exp (2 * s) - 1 ≤ 2 * s * exp (2 * s) := by
  have h1 := Real.add_one_le_exp (-(2 * s))
  have h2 : exp (-(2 * s)) * exp (2 * s) = 1 := by rw [← exp_add]; simp
  have h3 := Real.one_le_exp (by linarith : 0 ≤ 2 * s)
  have h4 := exp_pos (2 * s)
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right h1 h4.le]

/-- `0 ≤ e^{−s} − 1 + s ≤ s²` for `s ≥ 0`. -/
theorem exp_neg_sub_one_add_le {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ exp (-s) - 1 + s ∧ exp (-s) - 1 + s ≤ s ^ 2 := by
  have h1 := Real.add_one_le_exp (-s)
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt s 1 with h | h
  · have := Real.abs_exp_sub_one_sub_id_le (x := -s) (by rw [abs_neg, abs_of_nonneg hs]; exact h)
    have := (abs_le.1 this).2
    nlinarith
  · have : exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

theorem measurable_kleinRioJIntegrand : Measurable kleinRioJIntegrand := by
  have := continuous_kleinRioI.measurable
  unfold kleinRioJIntegrand
  fun_prop

/-- `0 ≤ s⁻² e^{I(s)}(e^{2s} − 1)eˢ(e^{−s} − 1 + s) ≤ 2s e^{I(s)} e^{2s} eˢ` for `s > 0`. -/
theorem kleinRioJIntegrand_nonneg_le {s : ℝ} (hs : 0 < s) :
    0 ≤ kleinRioJIntegrand s ∧
      kleinRioJIntegrand s ≤ 2 * s * exp (kleinRioI s) * (exp (2 * s) * exp s) := by
  obtain ⟨hB0, hB⟩ := exp_two_mul_sub_one_le hs.le
  obtain ⟨hD0, hD⟩ := exp_neg_sub_one_add_le hs.le
  have hA : 0 ≤ (s ^ 2)⁻¹ * exp (kleinRioI s) := by positivity
  have hC := exp_pos s
  unfold kleinRioJIntegrand
  refine ⟨by positivity, ?_⟩
  calc (s ^ 2)⁻¹ * exp (kleinRioI s) * (exp (2 * s) - 1) * exp s * (exp (-s) - 1 + s)
      ≤ (s ^ 2)⁻¹ * exp (kleinRioI s) * (2 * s * exp (2 * s)) * exp s * s ^ 2 := by
        gcongr
    _ = 2 * s * exp (kleinRioI s) * (exp (2 * s) * exp s) := by
        field_simp

theorem intervalIntegrable_kleinRioJIntegrand {l : ℝ} (hl : 0 ≤ l) :
    IntervalIntegrable kleinRioJIntegrand volume 0 l := by
  refine IntervalIntegrable.mono_fun'
    (g := fun s => 2 * s * exp (kleinRioI s) * (exp (2 * s) * exp s))
    ((by have := continuous_kleinRioI; fun_prop :
      Continuous fun s => 2 * s * exp (kleinRioI s) * (exp (2 * s) * exp s)).intervalIntegrable
        0 l)
    measurable_kleinRioJIntegrand.aestronglyMeasurable ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun s hs => ?_
  rw [uIoc_of_le hl] at hs
  obtain ⟨h0, h1⟩ := kleinRioJIntegrand_nonneg_le hs.1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

theorem continuousAt_kleinRioJIntegrand {s : ℝ} (hs : s ≠ 0) :
    ContinuousAt kleinRioJIntegrand s := by
  have h1 : ContinuousAt (fun s : ℝ => (s ^ 2)⁻¹) s :=
    (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hs)
  have h2 : Continuous fun s => exp (kleinRioI s) := continuous_exp.comp continuous_kleinRioI
  have h3 : Continuous fun s : ℝ => exp (2 * s) - 1 := by fun_prop
  have h4 : Continuous fun s : ℝ => exp (-s) - 1 + s := by fun_prop
  exact (((h1.mul h2.continuousAt).mul h3.continuousAt).mul continuous_exp.continuousAt).mul
    h4.continuousAt

/-- `J'(s) = ½ s⁻² e^{I(s)}(e^{2s} − 1)eˢ(e^{−s} − 1 + s)` for `s > 0`. -/
theorem hasDerivAt_kleinRioJ {s : ℝ} (hs : 0 < s) :
    HasDerivAt kleinRioJ ((1 / 2) * kleinRioJIntegrand s) s :=
  (integral_hasDerivAt_right (intervalIntegrable_kleinRioJIntegrand hs.le)
    measurable_kleinRioJIntegrand.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_kleinRioJIntegrand hs.ne')).const_mul (1 / 2)

theorem kleinRioJ_zero : kleinRioJ 0 = 0 := by simp [kleinRioJ]

theorem continuousOn_kleinRioJ {l : ℝ} (hl : 0 ≤ l) : ContinuousOn kleinRioJ (Icc 0 l) := by
  have := continuousOn_primitive_interval' (intervalIntegrable_kleinRioJIntegrand hl)
    left_mem_uIcc
  rw [uIcc_of_le hl] at this
  exact continuousOn_const.mul this

/-! ### Problem 2.15.8 for `γ = ν log ν` -/

/-- **Problem 2.15.8** (p. 376) as stated in the book: `γ = ν log ν`, `ν(λ) = (e^{2λ} + 1)/2`,
`α(λ) = (1 − γ(λ))/λ`, `I(λ) = ∫₀^λ γ(s)/s ds`. If `Λ` is absolutely continuous on `[0, 1]` with
`Λ' − αΛ ≤ β` almost everywhere on `(0, 1)` and `limsup_{ε ↓ 0} Λ(ε)/ε ≤ μ`, then for
`0 ≤ λ ≤ 1`, `Λ(λ) ≤ μλe^{−I(λ)} + λe^{−I(λ)} ∫₀^λ s⁻¹ e^{I(s)} β(s) ds`.

Deviations: `μ` is any real upper bound of the limit superior (the book: equal to it, which then
has to be finite); the integrability of `s⁻¹ e^{I(s)} β(s)` on `[0, λ]`, implicit in the book, is a
hypothesis. The general form (any `γ` with `γ(s)/s` integrable) is
`EmpiricalProcess.DifferentialInequality.le_of_deriv_sub_one_sub_div_mul_le`. -/
theorem le_of_deriv_sub_alpha_mul_le {Λ β : ℝ → ℝ} {μ : ℝ}
    (hΛ : AbsolutelyContinuousOnInterval Λ 0 1)
    (hineq : ∀ᵐ s, s ∈ Ioo (0 : ℝ) 1 → deriv Λ s - kleinRioAlpha s * Λ s ≤ β s)
    (hμ : limsup (fun ε => ((Λ ε / ε : ℝ) : EReal)) (𝓝[>] 0) ≤ (μ : EReal))
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hβ : IntervalIntegrable (fun s => s⁻¹ * exp (kleinRioI s) * β s) volume 0 l) :
    Λ l ≤ μ * l * exp (-kleinRioI l) +
      l * exp (-kleinRioI l) * ∫ s in (0 : ℝ)..l, s⁻¹ * exp (kleinRioI s) * β s := by
  rcases hl.1.eq_or_lt with rfl | hl0
  · -- `λ = 0`: `Λ(0) = lim Λ(ε) ≤ lim (μ + 1)ε = 0`
    simp only [mul_zero, zero_mul, add_zero]
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((Λ ε / ε : ℝ) : EReal) < (μ + 1 : ℝ) :=
      eventually_lt_of_limsup_lt (hμ.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
    have hc : Tendsto Λ (𝓝[>] 0) (𝓝 (Λ 0)) := by
      have := (hΛ.continuousOn 0 left_mem_uIcc).tendsto
      refine this.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
      exact nhdsWithin_mono _ (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self)
    have hlin : Tendsto (fun ε : ℝ => (μ + 1) * ε) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_const_mul (μ + 1)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine le_of_tendsto_of_tendsto hc hlin ?_
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
    have := EReal.coe_lt_coe_iff.1 hε
    rw [div_lt_iff₀ (mem_Ioi.1 hε0)] at this
    exact this.le
  · exact le_of_deriv_sub_one_sub_div_mul_le (γ := gamNu) (b := 1)
      (intervalIntegrable_gamNu_div 0 1)
      (fun ε hε => hΛ.mono (by
        rw [uIcc_of_le hε.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε.1.le le_rfl))
      hineq hμ ⟨hl0, hl.2⟩ hβ

/-- Non-vacuity of Problem 2.15.8: `Λ(λ) = λ` satisfies `Λ' − αΛ = γ`, with `μ = 1` and
`β = γ`, and the conclusion `λ ≤ λe^{−I(λ)} + λe^{−I(λ)} ∫₀^λ s⁻¹ e^{I(s)} γ(s) ds` (an equality,
since `∫₀^λ e^{I} I' = e^{I(λ)} − 1`). -/
theorem le_of_deriv_sub_alpha_mul_le_id {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    l ≤ 1 * l * exp (-kleinRioI l) +
      l * exp (-kleinRioI l) * ∫ s in (0 : ℝ)..l, s⁻¹ * exp (kleinRioI s) * gamNu s := by
  refine le_of_deriv_sub_alpha_mul_le (Λ := fun s => s) (β := gamNu) ?_ ?_ ?_ hl ?_
  · exact (by fun_prop : ContDiffOn ℝ 1 (fun s : ℝ => s) (uIcc 0 1)).absolutelyContinuousOnInterval
  · refine Eventually.of_forall fun s hs => ?_
    rw [deriv_id'', kleinRioAlpha, div_mul_cancel₀ _ hs.1.ne']
    linarith
  · have : (fun ε : ℝ => ((ε / ε : ℝ) : EReal)) =ᶠ[𝓝[>] 0] fun _ => ((1 : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [div_self (ne_of_gt (mem_Ioi.1 hε))]
    rw [limsup_congr this, limsup_const]
  · have h1 : ContinuousOn (fun s => exp (kleinRioI s)) (uIcc 0 l) :=
      (continuous_exp.comp continuous_kleinRioI).continuousOn
    refine ((intervalIntegrable_gamNu_div 0 l).continuousOn_mul h1).congr ?_
    refine fun s _ => ?_
    simp only
    rw [div_eq_inv_mul]
    ring

/-! ### The supersolution inequalities on `[0, ∞)` -/

theorem phi_deriv_mul_sub_nonneg (l : ℝ) :
    0 ≤ 2 * l * ((exp (3 * l) - 1) / 3) - 2 * kleinRioPhi l := by
  have h1 := Real.add_one_le_exp (-(3 * l))
  have h2 : exp (-(3 * l)) * exp (3 * l) = 1 := by rw [← exp_add]; simp
  have h3 := exp_pos (3 * l)
  have h4 := mul_le_mul_of_nonneg_right h1 h3.le
  unfold kleinRioPhi
  nlinarith

theorem sq_le_two_phi {l : ℝ} (hl : 0 ≤ l) : l ^ 2 ≤ 2 * kleinRioPhi l := by
  have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 3 * l)
  unfold kleinRioPhi
  nlinarith

/-- The first supersolution inequality for every `λ ≥ 0`:
`λ(2φ'(λ) − 1) − (1 − γ(λ))(2φ(λ) − λ) ≥ 0` (`supersol_mean` is the case `λ ≤ 9/20`). -/
theorem supersol_mean_of_nonneg {l : ℝ} (hl0 : 0 ≤ l) :
    0 ≤ l * (2 * ((exp (3 * l) - 1) / 3) - 1) - (1 - gamNu l) * (2 * kleinRioPhi l - l) := by
  by_cases hlin : 2 * kleinRioPhi l ≤ l
  · have hl1 : l ≤ 1 := by
      by_contra hcon
      replace hcon := not_le.1 hcon
      have := sq_le_two_phi hl0
      nlinarith
    have h := kleinRio_mean_poly_nonneg hl0 hl1
    have hg := gam_le_upper l
    have e : nuCosh l = (exp l ^ 2 + 1) / 2 := by rw [nuCosh, exp_two_mul_eq_sq]
    rw [e] at hg
    have h2 : (1 - (exp l ^ 2 + 1) / 2 * (l + l ^ 2 / 2)) * (l - 2 * kleinRioPhi l) ≤
        (1 - gamNu l) * (l - 2 * kleinRioPhi l) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    unfold kleinRioPhi at h2 ⊢
    rw [exp_three_mul] at h2 ⊢
    nlinarith [h, h2]
  · replace hlin := not_le.1 hlin
    have e1 := phi_deriv_mul_sub_nonneg l
    have hg := gam_nonneg hl0
    nlinarith [mul_nonneg hg (sub_nonneg.2 hlin.le)]

/-- The second supersolution inequality for every `λ ≥ 0`:
`λ(φ'(λ) − ψ'(λ)) − (1 − γ(λ))(φ(λ) − ψ(λ)) ≥ (ν(λ) − 1)N(λ)` (`supersol_var` is the case
`λ ≤ 9/20`). -/
theorem supersol_var_of_nonneg {l : ℝ} (hl0 : 0 ≤ l) :
    (nuCosh l - 1) * entropyKernel l ≤
      l * ((exp (3 * l) - 1) / 3 - (exp l - 1)) - (1 - gamNu l) * (kleinRioPhi l - kleinRioPsi l)
          := by
  have hpp := psi_le_phi hl0
  have hg := lower_le_gam l
  have e : nuCosh l = (exp l ^ 2 + 1) / 2 := by rw [nuCosh, exp_two_mul_eq_sq]
  rw [e] at hg ⊢
  have h2 : (1 - gamNu l) * (kleinRioPhi l - kleinRioPsi l) ≤
      (1 - (exp l ^ 2 + 1) / 2 * l) * (kleinRioPhi l - kleinRioPsi l) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  unfold kleinRioPhi kleinRioPsi at h2
  unfold kleinRioPhi kleinRioPsi entropyKernel
  rw [exp_three_mul] at h2 ⊢
  rcases le_or_gt l 1 with hl1 | hl1
  · have h := kleinRio_var_poly_nonneg hl0 hl1
    nlinarith [h, h2]
  · -- `λ > 1`: with `a = e^λ ≥ T = 1 + λ + λ²/2 + λ³/6`
    set a := exp l with ha
    set T := 1 + l + l ^ 2 / 2 + l ^ 3 / 6 with hT
    have haT : T ≤ a := exp_ge_taylor4 hl0
    have hT0 : 0 ≤ T := by positivity
    have hu : 0 ≤ l - 1 := by linarith
    have c1 : 0 ≤ 2 * l * T ^ 2 + 14 - 22 * l := by
      rw [hT]
      nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
        pow_nonneg hu 6, pow_nonneg hu 7]
    have c2 : 0 ≤ (12 * l ^ 2 + 16 * l - 18) * T + 18 - 36 * l := by
      rw [hT]
      nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5]
    have hcoef : 0 ≤ 12 * l ^ 2 + 16 * l - 18 := by nlinarith
    have ha0 : 0 ≤ a := (exp_pos l).le
    have p1 : 0 ≤ a ^ 3 * (2 * l * a ^ 2 + 14 - 22 * l) := by
      have : T ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hT0 haT 2
      have : 0 ≤ 2 * l * a ^ 2 + 14 - 22 * l := by nlinarith
      positivity
    have p2 : 0 ≤ a * ((12 * l ^ 2 + 16 * l - 18) * a + 18 - 36 * l) := by
      have : 0 ≤ (12 * l ^ 2 + 16 * l - 18) * a + 18 - 36 * l := by nlinarith
      positivity
    nlinarith [p1, p2, h2]

/-! ### Problem 2.15.9 -/

/-- `f(s)/s → 0` as `s ↓ 0` for a function with `f(0) = 0` and `f'(0) = 0`. -/
theorem tendsto_div_self_of_hasDerivAt_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf : HasDerivAt f 0 0) :
    Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 0) := by
  have := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
  refine this.congr fun s => ?_
  simp [slope, hf0, div_eq_inv_mul]

/-- `s ↦ f(s)/s` (with value `0` at `0`) is continuous on `[0, l]` if `f` is differentiable with
`f(0) = 0` and `f'(0) = 0`. -/
theorem continuousOn_div_self {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf0 : f 0 = 0)
    (hf' : HasDerivAt f 0 0) (l : ℝ) : ContinuousOn (fun s => f s / s) (Icc 0 l) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs0
  · have h : ContinuousWithinAt (fun s => f s / s) (Ioi 0) 0 := by
      unfold ContinuousWithinAt
      simpa using tendsto_div_self_of_hasDerivAt_zero hf0 hf'
    exact (continuousWithinAt_Ioi_iff_Ici.1 h).mono Icc_subset_Ici_self
  · exact ((hf s).continuousAt.div continuousAt_id hs0.ne').continuousWithinAt

theorem hasDerivAt_kleinRioPhi (x : ℝ) : HasDerivAt kleinRioPhi ((exp (3 * x) - 1) / 3) x := by
  show HasDerivAt (fun l => (exp (3 * l) - 1 - 3 * l) / 9) _ x
  have h1 : HasDerivAt (fun l : ℝ => exp (3 * l)) (exp (3 * x) * 3) x := by
    have := ((hasDerivAt_id' x).const_mul 3).exp
    convert this using 1; simp
  have := ((h1.sub_const 1).sub ((hasDerivAt_id' x).const_mul 3)).div_const 9
  convert this using 1
  ring

theorem hasDerivAt_kleinRioPsi (x : ℝ) : HasDerivAt kleinRioPsi (exp x - 1) x :=
  ((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)

private theorem zero_le_of_deriv_nonneg {G : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hc : ContinuousOn G (Icc 0 l)) (hd : ∀ s ∈ Ioo 0 l, ∃ d, HasDerivAt G d s ∧ 0 ≤ d)
    (h0 : G 0 = 0) : 0 ≤ G l := by
  have hmono : MonotoneOn G (Icc 0 l) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 l) hc ?_ ?_
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d, hd, -⟩ := hd s hs
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d, hd, hd0⟩ := hd s hs
      rw [hd.deriv]; exact hd0
  have := hmono (left_mem_Icc.2 hl) (right_mem_Icc.2 hl) hl
  rwa [h0] at this

/-- **Problem 2.15.9(ii)** (p. 376): `λ(1 − e^{−I(λ)}) ≤ 2(e^{3λ} − 1 − 3λ)/9` for every `λ ≥ 0`.
The book does not prove it; see the module docstring for the comparison argument. -/
theorem kleinRio_mul_one_sub_exp_neg_le {l : ℝ} (hl : 0 ≤ l) :
    l * (1 - exp (-kleinRioI l)) ≤ 2 * kleinRioPhi l := by
  rcases hl.eq_or_lt with rfl | hl0
  · simp [kleinRioI_zero, kleinRioPhi]
  set G : ℝ → ℝ := fun s => exp (kleinRioI s) * (2 * kleinRioPhi s / s - 1) + 1 with hG
  have hphi0 : kleinRioPhi 0 = 0 := by simp [kleinRioPhi]
  have hV : ContinuousOn (fun s => 2 * kleinRioPhi s / s) (Icc 0 l) := by
    refine continuousOn_div_self (f := fun s => 2 * kleinRioPhi s)
      (fun x => ((hasDerivAt_kleinRioPhi x).const_mul 2).differentiableAt) (by simp [hphi0]) ?_ l
    convert (hasDerivAt_kleinRioPhi 0).const_mul 2 using 1
    simp
  have hc : ContinuousOn G (Icc 0 l) :=
    (((continuous_exp.comp continuous_kleinRioI).continuousOn.mul
      (hV.sub continuousOn_const)).add continuousOn_const)
  have hG0 : G 0 = 0 := by simp [hG, kleinRioI_zero]
  have hGl := zero_le_of_deriv_nonneg hl0.le hc (fun s hs => ?_) hG0
  · simp only [hG] at hGl
    have hE : exp (kleinRioI l) * exp (-kleinRioI l) = 1 := by rw [← exp_add]; simp
    have hEp := exp_pos (-kleinRioI l)
    have h1 : 0 ≤ l * exp (-kleinRioI l) *
        (exp (kleinRioI l) * (2 * kleinRioPhi l / l - 1) + 1) :=
      mul_nonneg (mul_nonneg hl0.le hEp.le) hGl
    have h2 : l * exp (-kleinRioI l) *
        (exp (kleinRioI l) * (2 * kleinRioPhi l / l - 1) + 1) =
        2 * kleinRioPhi l - l + l * exp (-kleinRioI l) := by
      field_simp
      linear_combination (2 * kleinRioPhi l - l) * hE
    nlinarith
  · have hs0 : 0 < s := hs.1
    have h := ((hasDerivAt_kleinRioI hs0.ne').exp.mul
      ((((hasDerivAt_kleinRioPhi s).const_mul 2).div (hasDerivAt_id' s) hs0.ne').sub_const
        1)).add_const 1
    refine ⟨_, h, ?_⟩
    have hM := supersol_mean_of_nonneg hs0.le
    have hpos : 0 ≤ exp (kleinRioI s) / s ^ 2 *
        (s * (2 * ((exp (3 * s) - 1) / 3) - 1) - (1 - gamNu s) * (2 * kleinRioPhi s - s)) :=
      mul_nonneg (by positivity) hM
    convert hpos using 1
    simp only [Pi.div_apply]
    field_simp
    ring

/-- **Problem 2.15.9(i)** (p. 376):
`λe^{−I(λ)}J(λ) + e^λ − 1 − λ ≤ (e^{3λ} − 1 − 3λ)/9` for every `λ ≥ 0`. The book does not prove
it; see the module docstring for the comparison argument. -/
theorem kleinRio_mul_exp_neg_mul_J_add_le {l : ℝ} (hl : 0 ≤ l) :
    l * exp (-kleinRioI l) * kleinRioJ l + kleinRioPsi l ≤ kleinRioPhi l := by
  rcases hl.eq_or_lt with rfl | hl0
  · simp [kleinRioI_zero, kleinRioPhi, kleinRioPsi, kleinRioJ_zero]
  set R : ℝ → ℝ := fun s => kleinRioPhi s - kleinRioPsi s with hR
  set G : ℝ → ℝ := fun s => exp (kleinRioI s) * (R s / s) - kleinRioJ s with hG
  have hR0 : R 0 = 0 := by simp [hR, kleinRioPhi, kleinRioPsi]
  have hRd : ∀ x, HasDerivAt R ((exp (3 * x) - 1) / 3 - (exp x - 1)) x := fun x =>
    (hasDerivAt_kleinRioPhi x).sub (hasDerivAt_kleinRioPsi x)
  have hV : ContinuousOn (fun s => R s / s) (Icc 0 l) := by
    refine continuousOn_div_self (fun x => (hRd x).differentiableAt) hR0 ?_ l
    convert hRd 0 using 1
    simp
  have hc : ContinuousOn G (Icc 0 l) :=
    ((continuous_exp.comp continuous_kleinRioI).continuousOn.mul hV).sub
      (continuousOn_kleinRioJ hl0.le)
  have hG0 : G 0 = 0 := by simp [hG, kleinRioI_zero, kleinRioJ_zero]
  have hGl := zero_le_of_deriv_nonneg hl0.le hc (fun s hs => ?_) hG0
  · simp only [hG, hR] at hGl
    have hE : exp (kleinRioI l) * exp (-kleinRioI l) = 1 := by rw [← exp_add]; simp
    have hEp := exp_pos (-kleinRioI l)
    have h1 : 0 ≤ l * exp (-kleinRioI l) *
        (exp (kleinRioI l) * ((kleinRioPhi l - kleinRioPsi l) / l) - kleinRioJ l) :=
      mul_nonneg (mul_nonneg hl0.le hEp.le) hGl
    have h2 : l * exp (-kleinRioI l) *
        (exp (kleinRioI l) * ((kleinRioPhi l - kleinRioPsi l) / l) - kleinRioJ l) =
        kleinRioPhi l - kleinRioPsi l - l * exp (-kleinRioI l) * kleinRioJ l := by
      field_simp
      linear_combination (kleinRioPhi l - kleinRioPsi l) * hE
    nlinarith
  · have hs0 : 0 < s := hs.1
    have h := ((hasDerivAt_kleinRioI hs0.ne').exp.mul
      ((hRd s).div (hasDerivAt_id' s) hs0.ne')).sub (hasDerivAt_kleinRioJ hs0)
    refine ⟨_, h, ?_⟩
    have hM := supersol_var_of_nonneg hs0.le
    have hpos : 0 ≤ exp (kleinRioI s) / s ^ 2 *
        (s * ((exp (3 * s) - 1) / 3 - (exp s - 1)) -
          (1 - gamNu s) * (kleinRioPhi s - kleinRioPsi s) - (nuCosh s - 1) * entropyKernel s) :=
      mul_nonneg (by positivity) (by linarith)
    convert hpos using 1
    have hes : exp (-s) = (exp s)⁻¹ := Real.exp_neg s
    have h2s : exp (2 * s) = exp s ^ 2 := exp_two_mul_eq_sq s
    have hes0 := exp_pos s
    simp only [Pi.div_apply, hR, kleinRioJIntegrand, nuCosh, entropyKernel, hes, h2s]
    field_simp
    ring

end EmpiricalProcess.KleinRio
