/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BorellTISSharp

/-!
# Square-exponential moments of Gaussian suprema: Proposition A.2.3

van der Vaart and Wellner (2023), Proposition A.2.3 (p. 605): for a mean-zero, separable
Gaussian process `X` with `‖X‖` finite almost surely, `σ²(X) = supₜ Var Xₜ < ∞`, and
`E exp(β ‖X‖²) < ∞` holds if and only if `2 β σ²(X) < 1`.

The book's proof: sufficiency "follows by integrating Borell's inequality"; necessity "by
considering the individual `Xₜ`, whose normal distributions can be handled explicitly". Here
sufficiency integrates the moment generating function form of the sharp Borell inequality
(`lintegral_exp_mul_iSup_abs_sub_le_sharp`) against a standard normal variable
(`E exp(γ D²) = E_G E exp(√(2γ) G D)`), and necessity uses
`E exp(b Xₜ²) = (1 − 2 b Var Xₜ)^{-1/2}` for `Xₜ ~ N(0, Var Xₜ)`.

## Main declarations

* `lintegral_exp_mul_sq_gaussianReal`: `∫ exp(b x²) dN(0, v) = (1 − 2 b v)^{-1/2}` for
  `2 b v < 1`.
* `lintegral_exp_mul_sq_iSup_abs_lt_top_iff`: **Proposition A.2.3**.

## Deviations

* The index set is countable, with `‖X‖ = supₜ |Xₜ|` a.s. finite, in place of a separable
  process (a separable process has the supremum of a countable subprocess).
* The index set is assumed nonempty (on an empty one both sides hold trivially).
* `σ²(X) < ∞` is assumed (`BddAbove` of the variances), not derived; the book derives it
  from a finite median of `‖X‖` (proof of Proposition A.2.1). The library's Borell inequalities
  take a variance bound in place of the median throughout.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

/-- `E exp(b X²) = (1 − 2 b v)^{-1/2}` for `X ~ N(0, v)`, `v ≠ 0`, `2 b v < 1`. -/
theorem lintegral_exp_mul_sq_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ}
    (hb : 2 * b * v < 1) :
    ∫⁻ x, ENNReal.ofReal (exp (b * x ^ 2)) ∂(gaussianReal 0 v) =
      ENNReal.ofReal (1 / √(1 - 2 * b * v)) := by
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  set a : ℝ := 1 / (2 * v) - b with ha
  have ha0 : 0 < a := by
    rw [ha, sub_pos, lt_div_iff₀ (by positivity)]; linarith
  rw [gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (exp (b * x ^ 2)))]
  have hpt : ∀ x : ℝ, (gaussianPDF 0 v * fun x => ENNReal.ofReal (exp (b * x ^ 2))) x =
      ENNReal.ofReal ((√(2 * π * v))⁻¹ * exp (-a * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_def, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
    congr 3
    rw [ha]; field_simp; ring
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq ha0).const_mul _)
    (Filter.Eventually.of_forall fun x => by positivity), integral_const_mul, integral_gaussian]
  congr 1
  have h1 : 0 < 1 - 2 * b * v := by linarith
  have hπa : π / a = 2 * π * v / (1 - 2 * b * v) := by
    rw [ha]; field_simp
  have h2 : 0 < √(2 * π * v) := sqrt_pos.2 (by positivity)
  rw [hπa, sqrt_div' _ h1.le]
  field_simp

/-- `E exp(r G) = exp(r²/2)` for `G ~ N(0, 1)`. -/
private theorem lintegral_exp_mul_gaussianReal_zero_one (r : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (r * x)) ∂(gaussianReal 0 1) = ENNReal.ofReal (exp (r ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal r)
    (Filter.Eventually.of_forall fun x => (exp_pos _).le)]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) r
  simp only [mgf, id] at h
  rw [h]
  congr 2
  push_cast
  ring

/-- `E exp(b X²) = (1 − 2 b Var X)^{-1/2}` for a centered Gaussian `X` with `Var X > 0`. -/
private theorem lintegral_exp_mul_sq_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hc : P[X] = 0)
    (hv : 0 < Var[X; P]) {b : ℝ} (hb : 2 * b * Var[X; P] < 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (b * X ω ^ 2)) ∂P =
      ENNReal.ofReal (1 / √(1 - 2 * b * Var[X; P])) := by
  have hmap := hX.map_eq_gaussianReal
  rw [hc] at hmap
  have hv' : ((Var[X; P].toNNReal : ℝ≥0) : ℝ) = Var[X; P] := Real.coe_toNNReal _ hv.le
  have hv0 : Var[X; P].toNNReal ≠ 0 := by
    intro h; rw [h] at hv'; simp at hv'; linarith
  rw [← lintegral_map' (f := fun x : ℝ => ENNReal.ofReal (exp (b * x ^ 2)))
    (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (exp (b * x ^ 2))).aemeasurable
    hX.aemeasurable, hmap, lintegral_exp_mul_sq_gaussianReal hv0 (by rw [hv']; exact hb), hv']

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Type*} [Countable T] [Nonempty T]

/-- **Proposition A.2.3** (vdV&W (2023), p. 605), for a centered Gaussian process on a countable
index set with a.s. bounded paths and bounded variances: with `σ² = supₜ Var Xₜ` and
`‖X‖ = supₜ |Xₜ|`, `E exp(β ‖X‖²) < ∞` if and only if `2 β σ² < 1`. -/
theorem lintegral_exp_mul_sq_iSup_abs_lt_top_iff {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (hcent : ∀ t, P[Z t] = 0) (hvar : BddAbove (range fun t => Var[Z t; P]))
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |Z t ω|)) (β : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (exp (β * (⨆ t, |Z t ω|) ^ 2)) ∂P < ∞ ↔
      2 * β * (⨆ t, Var[Z t; P]) < 1 := by
  have := hZ.isProbabilityMeasure
  set S : Ω → ℝ := fun ω => ⨆ t, |Z t ω| with hSdef
  set σ2 : ℝ := ⨆ t, Var[Z t; P] with hσ2
  have hσ0 : 0 ≤ σ2 := Real.iSup_nonneg fun t => variance_nonneg _ _
  constructor
  · intro hfin
    by_contra hge
    push Not at hge
    have hβ : 0 < β := by
      by_contra h
      push Not at h
      nlinarith
    set A := ∫⁻ ω, ENNReal.ofReal (exp (β * S ω ^ 2)) ∂P with hA
    set a : ℝ := A.toReal with ha
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    set η : ℝ := ((a + 1)⁻¹) ^ 2 with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 := by
      rw [hη]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have hlt : (1 - η) / (2 * β) < σ2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hlt
    have hvt : 0 < Var[Z t; P] :=
      lt_of_le_of_lt (div_nonneg (by linarith) (by positivity)) ht
    set b : ℝ := (1 - η) / (2 * Var[Z t; P]) with hbdef
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hbβ : b ≤ β := by
      rw [hbdef, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at ht
      nlinarith
    have hb2 : 2 * b * Var[Z t; P] = 1 - η := by
      rw [hbdef]; field_simp
    have key := lintegral_exp_mul_sq_of_hasGaussianLaw (hZ.hasGaussianLaw_eval t) (hcent t) hvt
      (b := b) (by rw [hb2]; linarith)
    rw [hb2, sub_sub_cancel, hη, sqrt_sq (by positivity), one_div, inv_inv] at key
    have hle : ENNReal.ofReal (a + 1) ≤ A := by
      rw [← key]
      refine lintegral_mono_ae (hbdd.mono fun ω hω => ENNReal.ofReal_le_ofReal
        (exp_le_exp.2 ?_))
      have h1 : |Z t ω| ≤ S ω := le_ciSup hω t
      have h2 : Z t ω ^ 2 ≤ S ω ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc b * Z t ω ^ 2 ≤ b * S ω ^ 2 := mul_le_mul_of_nonneg_left h2 hb0
        _ ≤ β * S ω ^ 2 := mul_le_mul_of_nonneg_right hbβ (sq_nonneg _)
    have := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 hle
    linarith
  · intro hlt
    rcases le_or_gt β 0 with hβ | hβ
    · calc ∫⁻ ω, ENNReal.ofReal (exp (β * S ω ^ 2)) ∂P ≤ ∫⁻ _, 1 ∂P :=
            lintegral_mono fun ω => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal
                (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hβ (sq_nonneg _)))
        _ < ∞ := by simp
    set c : ℝ := (σ2 + 1 / (2 * β)) / 2 with hcdef
    have h2β : σ2 < 1 / (2 * β) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hc1 : σ2 < c := by rw [hcdef]; linarith
    have hc2 : c < 1 / (2 * β) := by rw [hcdef]; linarith
    have hc0 : 0 < c := lt_of_le_of_lt hσ0 hc1
    have hcβ : β < 1 / (2 * c) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hc2
      linarith
    set γ : ℝ := (β + 1 / (2 * c)) / 2 with hγdef
    have hγ1 : β < γ := by rw [hγdef]; linarith
    have hγ2 : γ < 1 / (2 * c) := by rw [hγdef]; linarith
    have hγ0 : 0 < γ := hβ.trans hγ1
    have hγc : 2 * (γ * c) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hγ2; linarith
    have hσ : ∀ t, Var[Z t; P] ≤ √c ^ 2 := fun t => by
      rw [sq_sqrt hc0.le]; exact (le_ciSup hvar t).trans hc1.le
    have hS : AEMeasurable S P :=
      (BorellTIS.integrable_iSup_abs_of_ae_bddAbove hZ hσ hbdd).aemeasurable
    set m : ℝ := ∫ ω, S ω ∂P with hm
    set K : ℝ := β * γ / (γ - β) * m ^ 2 with hK
    have hgb : 0 < γ - β := by linarith
    have hpt : ∀ ω, β * S ω ^ 2 ≤ K + γ * (S ω - m) ^ 2 := by
      intro ω
      have key : (γ - β) * (K + γ * (S ω - m) ^ 2 - β * S ω ^ 2) =
          ((γ - β) * (S ω - m) - β * m) ^ 2 := by
        rw [hK]; field_simp; ring
      have : 0 ≤ K + γ * (S ω - m) ^ 2 - β * S ω ^ 2 :=
        (mul_nonneg_iff_of_pos_left hgb).1 (key ▸ sq_nonneg _)
      linarith
    set r : ℝ := √(2 * γ) with hr
    have hmeas : AEMeasurable (Function.uncurry fun ω (x : ℝ) =>
        ENNReal.ofReal (exp (r * (S ω - m) * x))) (P.prod (gaussianReal 0 1)) := by
      change AEMeasurable (fun p : Ω × ℝ => ENNReal.ofReal (exp (r * (S p.1 - m) * p.2))) _
      refine ENNReal.measurable_ofReal.comp_aemeasurable (measurable_exp.comp_aemeasurable ?_)
      exact ((hS.aestronglyMeasurable.comp_fst.aemeasurable.sub_const m).const_mul r).mul
        measurable_snd.aemeasurable
    have hD : ∫⁻ ω, ENNReal.ofReal (exp (γ * (S ω - m) ^ 2)) ∂P < ∞ := by
      calc ∫⁻ ω, ENNReal.ofReal (exp (γ * (S ω - m) ^ 2)) ∂P
          = ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (exp (r * (S ω - m) * x)) ∂(gaussianReal 0 1) ∂P :=
            lintegral_congr fun ω => by
              rw [lintegral_exp_mul_gaussianReal_zero_one, mul_pow, hr,
                sq_sqrt (by positivity)]
              congr 2; ring
        _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (exp (r * x * (S ω - m))) ∂P ∂(gaussianReal 0 1) := by
            rw [lintegral_lintegral_swap hmeas]
            refine lintegral_congr fun x => lintegral_congr fun ω => ?_
            congr 2; ring
        _ ≤ ∫⁻ x, ENNReal.ofReal (exp ((r * x) ^ 2 * √c ^ 2 / 2)) ∂(gaussianReal 0 1) :=
            lintegral_mono fun x =>
              BorellTISSharp.lintegral_exp_mul_iSup_abs_sub_le_sharp hZ hσ hbdd (r * x)
        _ = ∫⁻ x, ENNReal.ofReal (exp (γ * c * x ^ 2)) ∂(gaussianReal 0 1) :=
            lintegral_congr fun x => by
              rw [mul_pow, hr, sq_sqrt (by positivity), sq_sqrt hc0.le]
              congr 2; ring
        _ < ∞ := by
            rw [lintegral_exp_mul_sq_gaussianReal one_ne_zero (by push_cast; linarith)]
            exact ENNReal.ofReal_lt_top
    calc ∫⁻ ω, ENNReal.ofReal (exp (β * S ω ^ 2)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (exp K) * ENNReal.ofReal (exp (γ * (S ω - m) ^ 2)) ∂P :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
            exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (hpt ω))
      _ = ENNReal.ofReal (exp K) * ∫⁻ ω, ENNReal.ofReal (exp (γ * (S ω - m) ^ 2)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD

end EmpiricalProcess
