/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKBootstrapRates
import EmpiricalProcess.Donsker.ParametricVCType

/-!
# A contentful example for the bootstrap coupling rates

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Theorems 2.2 and 2.3 (p. 3637).

## The example

Data `X ∼ μ = (δ₁ + δ₋₁)/2` on `ℝ`, the infinite class `f_k(x) = θ_k clip(x)`, `k ∈ ℕ`, with
`θ_k = 1/(k + 1)` and `clip(x) = max(−1, min(x, 1))`; the envelope is `1`, and the class is VC
type with constants `(6, 1)` (it is contained in `{θ · clip : |θ| ≤ 1}`,
`isVCType_of_lipschitz_param`). The covariance of `μ` is `Cov(f_j, f_k) = θ_j θ_k`, so the
Gaussian process is `G_k = θ_k ξ` with `ξ ∼ N(0, 1)`, and
`sup_k G_k = max(ξ, 0)` (`iSup_rateCoef_mul`): the target law `Law(max(ξ, 0))` (an atom of
mass `1/2` at `0` and a half-normal part) is nondegenerate. The net is `{0, …, m − 1}` with
`m = ⌈√n⌉`, projection `k ↦ min(k, m − 1)`, of `L₂(μ)` radius at most `n^{-1/2}`; the
Gaussian modulus along the net is `D' = n^{-1/2} |ξ|`, and Chebyshev's inequality gives
`P(D' > n^{-1/4}) ≤ n^{-1/2}`.

## Main results

* `exists_multiplierSup_coupled_rate_example`: for every `γ > 0` there is `N` such that for
  every `n ≥ N` there is `W ∼ max(ξ, 0)`, independent of the data, with
  `P(|Zᵉ − W| > n^{-1/4} + multRateConst · multRate 1 Lₙ γ n) ≤ γ + 4/n + n^{-1/2}`,
  `Lₙ = rateComplexity ⌈√n⌉ n 6 1`.
* `exists_efronSup_coupled_rate_example`: the same for the empirical bootstrap, with
  `n^{-1/4} + efronRateConst · efronRate 1 Lₙ γ n` and `3γ + 7/n + n^{-1/2}`.
* `rateComplexity_example_le`: `Lₙ ≤ 737 + 6 log n`, so for fixed `0 < γ ≤ 1` both errors
  are `O((log n)^{5/4} n^{-1/4} γ^{-1/2} + (log n)^{2/3} n^{-1/6} γ^{-1/3})` and tend to `0` as
  `n → ∞` (`γ ≤ 1` is used to combine `γ^{-1/4}` into `γ^{-1/2}`). This convergence is a
  consequence of the displayed bound; it is not formalized as a limit statement.

The class is infinite as a class of functions on `ℝ`; under `μ` it spans a one-dimensional
space, which keeps the Gaussian process explicit.
-/

namespace EmpiricalProcess
namespace CCKBootstrapRateExample

open MeasureTheory ProbabilityTheory Real Set GaussianComparison GaussianApprox
  SupremumGaussianApprox CCKModuli CCKBootstrap CCKMultiplierCoupling CCKEmpiricalBootstrap
  CCKEmpiricalBootstrapCoupling CCKBootstrapRates
open scoped ENNReal NNReal Matrix unitInterval

/-! ### The data law, the class and the Gaussian process -/

/-- The two-point law `(δ₁ + δ₋₁)/2` on `ℝ`. -/
noncomputable def ratePointLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

instance : IsProbabilityMeasure ratePointLaw := by
  constructor
  simp only [ratePointLaw, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

lemma integral_ratePointLaw (h : ℝ → ℝ) : ∫ x, h x ∂ratePointLaw = (h 1 + h (-1)) / 2 := by
  rw [ratePointLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- `clip(x) = max(−1, min(x, 1))`. -/
noncomputable def rateClip (x : ℝ) : ℝ := max (-1) (min x 1)

lemma abs_rateClip_le (x : ℝ) : |rateClip x| ≤ 1 := by
  unfold rateClip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma measurable_rateClip : Measurable rateClip :=
  (continuous_const.max (continuous_id.min continuous_const)).measurable

/-- `θ_k = 1/(k + 1)`. -/
noncomputable def rateCoef (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

lemma rateCoef_pos (k : ℕ) : 0 < rateCoef k := by unfold rateCoef; positivity

lemma rateCoef_le_one (k : ℕ) : rateCoef k ≤ 1 := by
  unfold rateCoef
  exact inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

/-- The class `f_k(x) = θ_k clip(x)`. -/
noncomputable def rateClass (k : ℕ) (x : ℝ) : ℝ := rateCoef k * rateClip x

lemma abs_rateClass_le (k : ℕ) (x : ℝ) : |rateClass k x| ≤ 1 := by
  unfold rateClass
  rw [abs_mul, abs_of_pos (rateCoef_pos k)]
  calc rateCoef k * |rateClip x| ≤ 1 * 1 :=
        mul_le_mul (rateCoef_le_one k) (abs_rateClip_le x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma measurable_rateClass (k : ℕ) : Measurable (rateClass k) :=
  measurable_const.mul measurable_rateClip

lemma isVCType_rateClass : IsVCType (range rateClass) (fun _ => (1 : ℝ)) 6 1 := by
  have h := isVCType_of_lipschitz_param (𝒳 := ℝ) (Θ := Metric.closedBall (0 : Fin 1 → ℝ) 1)
    (θ₀ := 0) (R := 1) (fun θ hθ => mem_closedBall_iff_norm.1 hθ)
    (f := fun θ x => θ 0 * rateClip x) (fun _ _ => measurable_const.mul measurable_rateClip)
    (F := fun _ => 1) measurable_const
    (fun θ _ θ' _ x => by
      have hi := norm_le_pi_norm (θ - θ') 0
      rw [Real.norm_eq_abs, Pi.sub_apply] at hi
      rw [← sub_mul, abs_mul, mul_one]
      exact (mul_le_mul hi (abs_rateClip_le x) (abs_nonneg _) (norm_nonneg _)).trans
        (by rw [mul_one]))
    (G := fun _ => 1) measurable_const (fun _ => by simp)
  simp only [Nat.cast_one] at h
  refine h.mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨fun _ => rateCoef k, ?_, rfl⟩
  rw [mem_closedBall_iff_norm, sub_zero]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => ?_
  rw [Real.norm_eq_abs, abs_of_pos (rateCoef_pos k)]
  exact rateCoef_le_one k

lemma integral_rateClass (k : ℕ) : ∫ x, rateClass k x ∂ratePointLaw = 0 := by
  rw [integral_ratePointLaw]
  simp [rateClass, rateClip]

lemma integral_rateClass_mul (j k : ℕ) :
    ∫ x, rateClass j x * rateClass k x ∂ratePointLaw = rateCoef j * rateCoef k := by
  rw [integral_ratePointLaw]
  simp only [rateClass, rateClip]
  norm_num

/-- The Gaussian process `G_k = θ_k ξ`, `ξ = ω' 0` under `gaussPi (Fin 1)`. -/
noncomputable def rateGaussProc (ω' : Fin 1 → ℝ) (k : ℕ) : ℝ := rateCoef k * ω' 0

/-- `sup_k (0 + θ_k a) = max(a, 0)`. -/
lemma iSup_rateCoef_mul (a : ℝ) : (⨆ k : ℕ, (0 : ℝ) + rateCoef k * a) = max a 0 := by
  simp only [zero_add]
  have hbdd : BddAbove (range fun k : ℕ => rateCoef k * a) := by
    refine ⟨|a|, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc rateCoef k * a ≤ |rateCoef k * a| := le_abs_self _
      _ = rateCoef k * |a| := by rw [abs_mul, abs_of_pos (rateCoef_pos k)]
      _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right (rateCoef_le_one k) (abs_nonneg a)
      _ = |a| := one_mul _
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha]
    refine le_antisymm (ciSup_le fun k => ?_) ?_
    · calc rateCoef k * a ≤ 1 * a := mul_le_mul_of_nonneg_right (rateCoef_le_one k) ha
        _ = a := one_mul a
    · have := le_ciSup hbdd 0
      simpa [rateCoef] using this
  · rw [max_eq_right ha.le]
    refine le_antisymm (ciSup_le fun k => ?_) ?_
    · exact mul_nonpos_of_nonneg_of_nonpos (rateCoef_pos k).le ha.le
    · refine le_of_forall_pos_lt_add fun e he => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (-a / e)
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have h1 : -a / ((k : ℝ) + 1) < e := by
        rw [div_lt_iff₀ hk1]
        rw [div_lt_iff₀ he] at hk
        nlinarith
      have h2 : rateCoef k * a = -(-a / ((k : ℝ) + 1)) := by
        unfold rateCoef; field_simp
      have := le_ciSup hbdd k
      linarith

/-! ### The net -/

/-- The net `{0, …, m − 1}`. -/
def rateNet (m : ℕ) : Fin m → ℕ := fun j => j

/-- The projection `k ↦ min(k, m − 1)` onto the net. -/
def rateProj (m : ℕ) [NeZero m] (k : ℕ) : Fin m :=
  ⟨min k (m - 1), lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne m)) one_pos)⟩

/-- The column `B = (θ_j)_j`, with `B Bᵀ` the covariance of the net. -/
noncomputable def rateMatrix (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ := fun j _ => rateCoef j

/-- `|θ_k − θ_{min(k, m−1)}| ≤ 1/m`. -/
lemma abs_rateCoef_sub_proj_le (m : ℕ) [NeZero m] (k : ℕ) :
    |rateCoef k - rateCoef (rateNet m (rateProj m k))| ≤ (m : ℝ)⁻¹ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [rateNet, rateProj]
  rcases le_or_gt k (m - 1) with hk | hk
  · rw [min_eq_left hk, sub_self, abs_zero]; positivity
  · rw [min_eq_right hk.le]
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hkm : (m : ℝ) ≤ (k : ℝ) + 1 := by
      have : m ≤ k + 1 := by omega
      exact_mod_cast this
    unfold rateCoef
    rw [hm1]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : ((k : ℝ) + 1)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hmpos hkm
    have h2 : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

lemma inv_ceil_sqrt_le {n : ℕ} (hn : 0 < n) : ((⌈√(n : ℝ)⌉₊ : ℕ) : ℝ)⁻¹ ≤ (√(n : ℝ))⁻¹ := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  exact inv_anti₀ hs (Nat.le_ceil _)

lemma ceil_sqrt_pos {n : ℕ} (hn : 0 < n) : 0 < ⌈√(n : ℝ)⌉₊ :=
  Nat.ceil_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))

/-! ### The hypotheses of the rate theorems -/

section Hyp

variable {n : ℕ}

lemma rateMatrix_mul_transpose (m : ℕ) (j k : Fin m) :
    (rateMatrix m * (rateMatrix m).transpose) j k
      = ∫ x, rateClass (rateNet m j) x * rateClass (rateNet m k) x ∂ratePointLaw
        - (∫ x, rateClass (rateNet m j) x ∂ratePointLaw)
          * ∫ x, rateClass (rateNet m k) x ∂ratePointLaw := by
  rw [integral_rateClass_mul, integral_rateClass, integral_rateClass]
  simp [Matrix.mul_apply, rateMatrix, rateNet]

lemma map_rateGaussProc (m : ℕ) :
    (gaussPi (Fin 1)).map (fun ω' j => rateGaussProc ω' (rateNet m j))
      = (gaussPi (Fin 1)).map (rateMatrix m *ᵥ ·) := by
  congr 1
  funext ω' j
  simp [rateGaussProc, rateMatrix, rateNet, Matrix.mulVec, dotProduct, mul_comm]

lemma measurable_rateGaussProc_net (m : ℕ) :
    Measurable (fun ω' : Fin 1 → ℝ => fun j : Fin m => rateGaussProc ω' (rateNet m j)) :=
  measurable_pi_iff.2 fun _ => measurable_const.mul (measurable_pi_apply 0)

lemma measurable_rateGaussSup :
    Measurable (fun ω' : Fin 1 → ℝ => shiftedSup (fun _ : ℕ => (0 : ℝ)) (rateGaussProc ω')) := by
  unfold shiftedSup rateGaussProc
  exact Measurable.iSup fun _ => measurable_const.add (measurable_const.mul (measurable_pi_apply 0))

lemma rateGaussProc_modulus (hn : 0 < n) [NeZero ⌈√(n : ℝ)⌉₊] (ω' : Fin 1 → ℝ) (k : ℕ) :
    |rateGaussProc ω' k - rateGaussProc ω' (rateNet _ (rateProj ⌈√(n : ℝ)⌉₊ k))|
      ≤ (√(n : ℝ))⁻¹ * |ω' 0| := by
  unfold rateGaussProc
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_rateCoef_sub_proj_le _ k).trans
    (inv_ceil_sqrt_le hn)) (abs_nonneg _)

lemma rateClass_net (hn : 0 < n) [NeZero ⌈√(n : ℝ)⌉₊] (k : ℕ) :
    eLpNorm (rateClass k - rateClass (rateNet _ (rateProj ⌈√(n : ℝ)⌉₊ k))) 2 ratePointLaw
      ≤ ENNReal.ofReal (1 * (√(n : ℝ))⁻¹) := by
  have hb : ∀ x, ‖(rateClass k - rateClass (rateNet _ (rateProj ⌈√(n : ℝ)⌉₊ k))) x‖
      ≤ (√(n : ℝ))⁻¹ := fun x => by
    simp only [Pi.sub_apply, rateClass, Real.norm_eq_abs]
    rw [← sub_mul, abs_mul]
    calc |rateCoef k - rateCoef (rateNet _ (rateProj ⌈√(n : ℝ)⌉₊ k))| * |rateClip x|
        ≤ (√(n : ℝ))⁻¹ * 1 :=
          mul_le_mul ((abs_rateCoef_sub_proj_le _ k).trans (inv_ceil_sqrt_le hn))
            (abs_rateClip_le x) (abs_nonneg _) (by positivity)
      _ = (√(n : ℝ))⁻¹ := mul_one _
  refine (eLpNorm_le_of_ae_bound ((measurable_rateClass k).sub
    (measurable_rateClass _)).aestronglyMeasurable (ae_of_all _ hb)).trans ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul, one_mul]

/-- Chebyshev's inequality for the Gaussian modulus: `P(n^{-1/2} |ξ| > n^{-1/4}) ≤ n^{-1/2}`. -/
lemma rateGauss_tail (hn : 0 < n) :
    (gaussPi (Fin 1)).real {ω' | (√(√(n : ℝ)))⁻¹ < (√(n : ℝ))⁻¹ * |ω' 0|}
      ≤ (√(n : ℝ))⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hss : 0 < √(√(n : ℝ)) := Real.sqrt_pos.2 hs
  have hmp := measurePreserving_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) 0
  have hint : Integrable (fun ω' : Fin 1 → ℝ => ω' 0 ^ 2) (gaussPi (Fin 1)) := by
    have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact hmp.integrable_comp_of_integrable h2
  have hval : ∫ ω', ω' 0 ^ 2 ∂(gaussPi (Fin 1)) = 1 := by
    have : ∫ ω', ω' 0 ^ 2 ∂(gaussPi (Fin 1)) = ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
        (by fun_prop)]
    rw [this]
    exact CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := gaussPi (Fin 1))
    (ae_of_all _ fun ω' => sq_nonneg (ω' 0)) hint (√(n : ℝ))
  rw [hval] at hmk
  have hsub : {ω' : Fin 1 → ℝ | (√(√(n : ℝ)))⁻¹ < (√(n : ℝ))⁻¹ * |ω' 0|}
      ⊆ {ω' | √(n : ℝ) ≤ ω' 0 ^ 2} := by
    intro ω' hω
    simp only [mem_ofPred_eq] at hω ⊢
    have h1 : √(√(n : ℝ)) < |ω' 0| := by
      have := mul_lt_mul_of_pos_left hω hs
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
      have e : √(n : ℝ) * (√(√(n : ℝ)))⁻¹ = √(√(n : ℝ)) := by
        have : √(√(n : ℝ)) * √(√(n : ℝ)) = √(n : ℝ) := Real.mul_self_sqrt hs.le
        field_simp
        linarith
      linarith
    have h2 : √(n : ℝ) = (√(√(n : ℝ))) ^ 2 := (Real.sq_sqrt hs.le).symm
    rw [h2, ← sq_abs (ω' 0)]
    exact pow_le_pow_left₀ hss.le h1.le 2
  calc (gaussPi (Fin 1)).real {ω' | (√(√(n : ℝ)))⁻¹ < (√(n : ℝ))⁻¹ * |ω' 0|}
      ≤ (gaussPi (Fin 1)).real {ω' | √(n : ℝ) ≤ ω' 0 ^ 2} := measureReal_mono hsub
    _ = (√(n : ℝ) * (gaussPi (Fin 1)).real {ω' | √(n : ℝ) ≤ ω' 0 ^ 2}) / √(n : ℝ) := by
        field_simp
    _ ≤ 1 / √(n : ℝ) := div_le_div_of_nonneg_right hmk hs.le
    _ = (√(n : ℝ))⁻¹ := one_div _

end Hyp

/-! ### The complexity and the sample-size condition -/

/-- `Lₙ = rateComplexity ⌈√n⌉ n 6 1 ≤ 737 + 6 log n`. -/
lemma rateComplexity_example_le {n : ℕ} (hn : 0 < n) :
    rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 ≤ 737 + 6 * Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (⌈√(n : ℝ)⌉₊ : ℝ) ≤ n := by
    have : ⌈√(n : ℝ)⌉₊ ≤ n := Nat.ceil_le.2 (by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith)
    exact_mod_cast this
  have hm0 : (0 : ℝ) < ⌈√(n : ℝ)⌉₊ := by exact_mod_cast ceil_sqrt_pos hn
  have hlm : Real.log ⌈√(n : ℝ)⌉₊ ≤ Real.log n := Real.log_le_log hm0 hm
  have hlm0 : 0 ≤ Real.log ⌈√(n : ℝ)⌉₊ := Real.log_natCast_nonneg _
  have hmax : max 1 (Real.log ⌈√(n : ℝ)⌉₊) ≤ 1 + Real.log n := max_le (by
    have := Real.log_natCast_nonneg n; linarith) (by linarith)
  have hl : ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1 := fun x hx => Real.log_le_sub_one_of_pos hx
  unfold rateComplexity
  rw [Real.rpow_one, show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two, Real.rpow_two]
  have h2 := hl 2 (by norm_num)
  have h7 := hl (1 + 6) (by norm_num)
  have h145 := hl (1 + (2 * 6) ^ 2) (by norm_num)
  have h577 := hl (1 + (4 * 6) ^ 2) (by norm_num)
  norm_num at h2 h7 h145 h577 ⊢
  linarith

/-- For every large `n`, `etaConst · Lₙ ≤ n`. -/
lemma exists_nat_rateCondition_example :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n ∧ etaConst * rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 ≤ n := by
  set e := etaConst with he
  have he1 : 1 ≤ e := one_le_etaConst
  refine ⟨⌈(749 * e) ^ 2⌉₊ + 1, fun n hN => ?_⟩
  have hn : 0 < n := by omega
  refine ⟨hn, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hNn : (749 * e) ^ 2 ≤ n := by
    have : ⌈(749 * e) ^ 2⌉₊ ≤ n := by omega
    exact (Nat.ceil_le.1 this)
  set s := √(n : ℝ) with hs
  have hss : s * s = n := Real.mul_self_sqrt hn'.le
  have hs1 : 749 * e ≤ s := by
    rw [hs, Real.le_sqrt (by positivity) hn'.le]; exact hNn
  have hlog : Real.log n ≤ 2 * s := by
    have := Real.log_le_rpow_div hn'.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hL := rateComplexity_example_le hn
  have hs0 : 1 ≤ s := by nlinarith
  calc e * rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 ≤ e * (737 + 6 * Real.log n) :=
        mul_le_mul_of_nonneg_left hL (by linarith)
    _ ≤ e * (737 * s + 12 * s) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
    _ = 749 * e * s := by ring
    _ ≤ s * s := mul_le_mul_of_nonneg_right hs1 (by linarith)
    _ = n := hss

/-! ### The examples -/

lemma map_rateGaussSup :
    (gaussPi (Fin 1)).map (fun ω' => shiftedSup (fun _ : ℕ => (0 : ℝ)) (rateGaussProc ω'))
      = (gaussPi (Fin 1)).map (fun ω' => max (ω' 0) 0) := by
  congr 1
  funext ω'
  exact iSup_rateCoef_mul (ω' 0)

/-- **Non-vacuity of `CCKBootstrapRates.exists_multiplierSup_coupled_rate`, with a
nondegenerate conclusion**: for the infinite VC-type class `f_k = θ_k clip` under the two-point
law, every `γ > 0` and every large `n`, there is `W ∼ max(ξ, 0)` (`ξ ∼ N(0, 1)`), independent
of the data, with `P(|Zᵉ − W| > n^{-1/4} + multRateConst · multRate 1 Lₙ γ n)`
`≤ γ + 4/n + n^{-1/2}`, `Lₙ = rateComplexity ⌈√n⌉ n 6 1 ≤ 737 + 6 log n`. -/
theorem exists_multiplierSup_coupled_rate_example {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ W : ((Fin n → ℝ) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace ratePointLaw n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => ratePointLaw).prod
            ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0) ∧
      (multiplierSpace ratePointLaw n).real {ω | (√(√(n : ℝ)))⁻¹
          + multRateConst.{0} * multRate 1 (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ n
          < |shiftedSup (fun _ : ℕ => (0 : ℝ)) (fun k => multiplierProc ω.1.1 rateClass k ω.1.2)
            - W ω|}
        ≤ γ + 4 / n + (√(n : ℝ))⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_rateCondition_example
  refine ⟨N, fun n hNn => ?_⟩
  obtain ⟨hn, hnL⟩ := hN n hNn
  have : NeZero ⌈√(n : ℝ)⌉₊ := ⟨(ceil_sqrt_pos hn).ne'⟩
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled_rate (μ := ratePointLaw)
    (Q := gaussPi (Fin 1)) (κ := Fin 1) (p := ⌈√(n : ℝ)⌉₊) (f := rateClass)
    measurable_rateClass one_pos abs_rateClass_le (by norm_num : (0 : ℝ) ≤ 6) zero_le_one
    isVCType_rateClass (c := fun _ => 0) (τ := rateNet _) (pr := rateProj _) (ε := 0)
    (fun _ => by simp) (rateMatrix _) (rateMatrix_mul_transpose _) (G := rateGaussProc)
    (measurable_rateGaussProc_net _).aemeasurable (map_rateGaussProc _)
    measurable_rateGaussSup.aemeasurable (D' := fun ω' => (√(n : ℝ))⁻¹ * |ω' 0|)
    (rateGaussProc_modulus hn) (r₂ := (√(√(n : ℝ)))⁻¹) (by positivity) (rateGauss_tail hn) hn
    (rateClass_net hn) hnL hγ
  refine ⟨W, hW, by rw [hlaw, map_rateGaussSup], ?_⟩
  simpa only [mul_zero, zero_add] using hbad

/-- **Non-vacuity of `CCKBootstrapRates.exists_efronSup_coupled_rate`, with a nondegenerate
conclusion**: in the setting of `exists_multiplierSup_coupled_rate_example`, for every `γ > 0`
and every large `n` there is `W ∼ max(ξ, 0)`, independent of the data, with
`P(|Z* − W| > n^{-1/4} + efronRateConst · efronRate 1 Lₙ γ n) ≤ 3γ + 7/n + n^{-1/2}`. -/
theorem exists_efronSup_coupled_rate_example {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace ratePointLaw n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => ratePointLaw).prod
            ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0) ∧
      (efronSpace ratePointLaw n).real {ω | (√(√(n : ℝ)))⁻¹
          + efronRateConst.{0} * efronRate 1 (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) γ n
          < |efronSupMap (fun _ : ℕ => (0 : ℝ)) rateClass ω.1 - W ω|}
        ≤ 3 * γ + 7 / n + (√(n : ℝ))⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_rateCondition_example
  refine ⟨N, fun n hNn => ?_⟩
  obtain ⟨hn, hnL⟩ := hN n hNn
  have : NeZero ⌈√(n : ℝ)⌉₊ := ⟨(ceil_sqrt_pos hn).ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_rate (μ := ratePointLaw)
    (Q := gaussPi (Fin 1)) (κ := Fin 1) (p := ⌈√(n : ℝ)⌉₊) (f := rateClass)
    measurable_rateClass one_pos abs_rateClass_le (by norm_num : (0 : ℝ) ≤ 6) zero_le_one
    isVCType_rateClass (c := fun _ => 0) (τ := rateNet _) (pr := rateProj _) (ε := 0)
    (fun _ => by simp) (rateMatrix _) (rateMatrix_mul_transpose _) (G := rateGaussProc)
    (measurable_rateGaussProc_net _).aemeasurable (map_rateGaussProc _)
    measurable_rateGaussSup.aemeasurable (D' := fun ω' => (√(n : ℝ))⁻¹ * |ω' 0|)
    (rateGaussProc_modulus hn) (r₂ := (√(√(n : ℝ)))⁻¹) (by positivity) (rateGauss_tail hn)
    (rateClass_net hn) hnL hγ
  refine ⟨W, hW, by rw [hlaw, map_rateGaussSup], ?_⟩
  simpa only [mul_zero, zero_add] using hbad

end CCKBootstrapRateExample
end EmpiricalProcess
