/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLT
import EmpiricalProcess.Probability.Nazarov
import Mathlib.Probability.Moments.SubGaussian

/-!
# An unconditional high-dimensional CLT on rectangles for Gaussian comparison sums

Continuation of `EmpiricalProcess.GaussianApproximation.CLT` (literature target L4). Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: Theorem 2.1 and its condition
`n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b`, p. 2313; Remark 2.2 (the `n^{-1/8}` rate of the earlier work),
pp. 2313–2314; conditions (M.1), (M.2), (E.1), (E.2) and Proposition 2.1, p. 2314; Lemma A.1
(Nazarov's inequality, for a centered Gaussian vector with `E Yⱼ² ≥ b`), p. 2323;
proof of Lemma 5.1, Step 1, p. 2330 (where `E|Yᵢⱼ|³ ≲ (E|Yᵢⱼ|²)^{3/2}` is used coordinatewise).

`HighDimCLT.abs_rect_normalizedSum_sub_le_rate` assumes a linear anti-concentration modulus `L`
for the Gaussian comparison sum `n^{-1/2} ∑ ηᵢ` and a bound `B` on both `E‖ξᵢ‖³` and `E‖ηᵢ‖³`
(sup norm). This file removes both assumptions when the `ηᵢ` are Gaussian.

## Main results

1. **Law of the Gaussian sum** (`hasGaussianLaw_normalizedSum`,
   `variance_normalizedSum_coord`): for independent `ηᵢ` with Gaussian laws (not necessarily
   centered or identically distributed), `n^{-1/2} ∑ ηᵢ` has a Gaussian law, with coordinate
   variances `n⁻¹ ∑ᵢ Var ηᵢⱼ`. Mathlib supplies joint Gaussianity of independent Gaussian
   vectors (`iIndepFun.hasGaussianLaw_fun_sum`); the variance identity uses
   `IndepFun.variance_sum`.
2. **Unconditional CLT** (`abs_rect_normalizedSum_sub_le_gaussian`): for independent pairs
   `(ξᵢ, ηᵢ)` with Gaussian `ηᵢ` and matching first two moments, if `n⁻¹ ∑ᵢ Var ξᵢⱼ ≥ b > 0`
   for all `j`, `E‖ξᵢ‖³, E‖ηᵢ‖³ ≤ B` and `log p ≥ 1`, then
   `sup_y |P(n^{-1/2}∑ξᵢ ≤ y) − P(n^{-1/2}∑ηᵢ ≤ y)|
     ≤ (c₃/6 + c₂ + c₁ + 2) (2 B (log p)² ((√(2 log p) + 2)/√b)³ / √n)^{1/4}`,
   with Nazarov's modulus `L = (√(2 log p) + 2)/√b` (`Nazarov.hasGaussianLaw_rect_sub_le`).
3. **Gaussian third moments** (`integral_norm_pow_three_le_of_subgaussian`,
   `integral_norm_pow_three_le_of_hasGaussianLaw`, `..._log`): if the coordinates of `Z` have
   sub-Gaussian moment generating functions with parameters `≤ σ²` (no independence among the
   coordinates), then `E maxⱼ |Zⱼ|³ ≤ 2 (σ √(2L))³` for every `L ≥ max(log(2p), 3/2)`; for a
   centered Gaussian vector with `Var Yⱼ ≤ σ²` and `log p ≥ 1`,
   `E maxⱼ |Yⱼ|³ ≤ 16 σ³ (log p)^{3/2}`.
4. **Moments of `ξ` only** (`abs_rect_normalizedSum_sub_le_gaussian_centered`): for centered `ξᵢ`
   with `E‖ξᵢ‖³ ≤ B`, `Var ξᵢⱼ ≤ E ξᵢⱼ² ≤ B^{2/3}` (`integral_sq_coord_le`), hence
   `E‖ηᵢ‖³ ≤ 16 B (log p)^{3/2}`, and
   `sup_y |P(n^{-1/2}∑ξᵢ ≤ y) − P(n^{-1/2}∑ηᵢ ≤ y)|
     ≤ (c₃/6 + c₂ + c₁ + 2) (32 (√2 + 2)³ B (log p)⁵ / (b^{3/2} √n))^{1/4}`.

## Deviations and conventions (the library's own)

* **Rate.** The comparison step is the third-order Lindeberg replacement of
  `GaussianApproximation.CLT`, so the rate in `n` is `n^{-1/8}`, weaker than the `n^{-1/6}` of
  [CCK17], Theorem 2.1 (formalized in `EmpiricalProcess.GaussianApproximation.CLTRate`) and
  Proposition 2.1; the moment quantity is the third moment of the maximum, without [CCK17]'s
  truncation `Mₙ(φ)`. In the notation of item 4 the bound is `C (B² (log p)^{10} / (b³ n))^{1/8}`.
* **Variance condition.** [CCK17] assumes centered `Xᵢ` and `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b`; item 2 states it
  for variances and does not assume centring (Nazarov's inequality is proved without centring).
  Item 4 assumes centring, as in [CCK17], to bound the Gaussian moments by those of `ξ`; it also
  assumes `B > 0` (otherwise the variance condition fails).
* **Constants.** `2 (σ √(2L))³`, `16`, `32 (√2 + 2)³` and the smoothing constants
  `stepC₁, stepC₂, stepC₃` (from `GaussianApproximation.CLT`) are the library's own; [CCK17] states
  its bounds up to unspecified constants. The Gaussian third-moment bound is not in [CCK17] in this
  form ([CCK17] uses `E|Yᵢⱼ|³ ≲ (E Yᵢⱼ²)^{3/2}` coordinatewise only); its proof is the pointwise
  bound `x³ ≤ T³ + T³ exp(λ(x − T))` for `λ T ≥ 3` with a union bound on the moment generating
  function.
-/

namespace EmpiricalProcess
namespace HighDimCLTGaussian

open MeasureTheory ProbabilityTheory Real Set GaussianComparisonMax HighDimCLT
open scoped ENNReal NNReal

/-! ### Third moment of the maximum of sub-Gaussian coordinates -/

section Moments

/-- Pointwise: for `x ≥ 0`, `T > 0` and `λ T ≥ 3`, `x³ ≤ T³ + T³ exp(λ (x − T))`. -/
lemma pow_three_le_add_mul_exp {x T lam : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hl : 3 ≤ lam * T) :
    x ^ 3 ≤ T ^ 3 + T ^ 3 * rexp (lam * (x - T)) := by
  have hT3 : 0 ≤ T ^ 3 := by positivity
  rcases le_total x T with h | h
  · have : x ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hx h 3
    have : 0 ≤ T ^ 3 * rexp (lam * (x - T)) := by positivity
    linarith
  · have h1 : x / T ≤ rexp (x / T - 1) := by
      have := Real.add_one_le_exp (x / T - 1); linarith
    have h2 : (x / T) ^ 3 ≤ rexp (x / T - 1) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    rw [← Real.exp_natCast_mul] at h2
    have h3 : ((3 : ℕ) : ℝ) * (x / T - 1) ≤ lam * (x - T) := by
      have hxT : 0 ≤ x - T := by linarith
      have e : ((3 : ℕ) : ℝ) * (x / T - 1) = 3 / T * (x - T) := by
        push_cast; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).2 hl) hxT
    have h4 := h2.trans (Real.exp_le_exp.2 h3)
    have e : x ^ 3 = T ^ 3 * (x / T) ^ 3 := by field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h4 hT3]

lemma exp_mul_abs_le (lam t : ℝ) : rexp (lam * |t|) ≤ rexp (lam * t) + rexp (-lam * t) := by
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; have := Real.exp_pos (-lam * t); linarith
  · rw [h, show lam * -t = -lam * t by ring]; have := Real.exp_pos (lam * t); linarith

variable {p : ℕ}

/-- In the sup norm, some coordinate attains the norm (`p ≥ 1`). -/
lemma exists_norm_le_abs [NeZero p] (x : Fin p → ℝ) : ∃ j, ‖x‖ ≤ |x j| := by
  by_contra hne
  push Not at hne
  have h0 : 0 < ‖x‖ := (abs_nonneg (x 0)).trans_lt (hne 0)
  have : ‖x‖ < ‖x‖ := (pi_norm_lt_iff h0).2 fun j => by rw [Real.norm_eq_abs]; exact hne j
  exact lt_irrefl _ this

lemma exp_mul_norm_le_sum [NeZero p] {lam : ℝ} (hl : 0 ≤ lam) (x : Fin p → ℝ) :
    rexp (lam * ‖x‖) ≤ ∑ j, (rexp (lam * x j) + rexp (-lam * x j)) := by
  obtain ⟨j, hj⟩ := exists_norm_le_abs x
  calc rexp (lam * ‖x‖) ≤ rexp (lam * |x j|) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hj hl)
    _ ≤ rexp (lam * x j) + rexp (-lam * x j) := exp_mul_abs_le lam (x j)
    _ ≤ _ := Finset.single_le_sum (f := fun j => rexp (lam * x j) + rexp (-lam * x j))
        (fun j _ => by positivity) (Finset.mem_univ j)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Third moment of the maximum of sub-Gaussian coordinates.** Let `Z` be a random vector in
`ℝᵖ` (`p ≥ 1`) whose coordinates have sub-Gaussian moment generating functions
`E exp(t Zⱼ) ≤ exp(cⱼ t²/2)` (Mathlib's `HasSubgaussianMGF`) with `cⱼ ≤ σ²`, `σ > 0`. Then for
every `L ≥ max(log(2p), 3/2)`, `E maxⱼ |Zⱼ|³ ≤ 2 (σ √(2L))³`, and `maxⱼ |Zⱼ|³` is integrable.
No independence among the coordinates is assumed. (The library's own explicit constant; the
proof is the pointwise bound `pow_three_le_add_mul_exp` with `T = σ √(2L)`, `λ = 2L/T`.) -/
theorem integral_norm_pow_three_le_of_subgaussian [NeZero p] {Z : Ω → Fin p → ℝ}
    (hZ : Measurable Z) {c : Fin p → ℝ≥0} (hsub : ∀ j, HasSubgaussianMGF (fun ω => Z ω j) (c j) P)
    {σ : ℝ} (hσ : 0 < σ) (hc : ∀ j, (c j : ℝ) ≤ σ ^ 2) {L : ℝ}
    (hL1 : Real.log (2 * p) ≤ L) (hL2 : 3 / 2 ≤ L) :
    Integrable (fun ω => ‖Z ω‖ ^ 3) P ∧ ∫ ω, ‖Z ω‖ ^ 3 ∂P ≤ 2 * (σ * √(2 * L)) ^ 3 := by
  have hL0 : 0 < L := by linarith
  set T := σ * √(2 * L) with hT_def
  have hT : 0 < T := mul_pos hσ (Real.sqrt_pos.2 (by linarith))
  have hT2 : T ^ 2 = σ ^ 2 * (2 * L) := by
    rw [hT_def, mul_pow, Real.sq_sqrt (by linarith)]
  set lam := 2 * L / T with hlam_def
  have hlam : 0 ≤ lam := by positivity
  have hlT : lam * T = 2 * L := by rw [hlam_def]; field_simp
  have hlam2 : σ ^ 2 * lam ^ 2 / 2 = L := by
    rw [hlam_def, div_pow, hT2]; field_simp
  -- the dominating function
  set G : Ω → ℝ := fun ω => T ^ 3 + T ^ 3 * rexp (-(lam * T))
    * ∑ j, (rexp (lam * Z ω j) + rexp (-lam * Z ω j)) with hG
  have hpt : ∀ ω, ‖Z ω‖ ^ 3 ≤ G ω := by
    intro ω
    refine (pow_three_le_add_mul_exp (norm_nonneg _) hT (by rw [hlT]; linarith)).trans ?_
    simp only [G]
    have he : rexp (lam * (‖Z ω‖ - T)) = rexp (-(lam * T)) * rexp (lam * ‖Z ω‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [he, ← mul_assoc]
    have := exp_mul_norm_le_sum hlam (Z ω)
    have : 0 ≤ T ^ 3 * rexp (-(lam * T)) := by positivity
    nlinarith
  have hint : ∀ j, Integrable (fun ω => rexp (lam * Z ω j) + rexp (-lam * Z ω j)) P :=
    fun j => ((hsub j).integrable_exp_mul lam).add ((hsub j).integrable_exp_mul (-lam))
  have hGi : Integrable G P :=
    (integrable_const (T ^ 3)).add ((integrable_finsetSum Finset.univ fun j _ => hint j).const_mul
      (T ^ 3 * rexp (-(lam * T))))
  have hm : AEStronglyMeasurable (fun ω => ‖Z ω‖ ^ 3) P :=
    (hZ.norm.pow_const 3).aestronglyMeasurable
  have hZi : Integrable (fun ω => ‖Z ω‖ ^ 3) P :=
    hGi.mono' hm (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hZi, ?_⟩
  have hmgf : ∀ j, ∫ ω, (rexp (lam * Z ω j) + rexp (-lam * Z ω j)) ∂P ≤ 2 * rexp L := by
    intro j
    rw [integral_add ((hsub j).integrable_exp_mul lam) ((hsub j).integrable_exp_mul (-lam))]
    have h1 := (hsub j).mgf_le lam
    have h2 := (hsub j).mgf_le (-lam)
    simp only [mgf] at h1 h2
    have hcl : ∀ t : ℝ, t ^ 2 = lam ^ 2 → rexp ((c j : ℝ) * t ^ 2 / 2) ≤ rexp L := by
      intro t ht
      rw [ht, ← hlam2]
      exact Real.exp_le_exp.2 (by
        have := hc j; have : 0 ≤ lam ^ 2 := sq_nonneg _; nlinarith)
    have := hcl lam rfl
    have := hcl (-lam) (by ring)
    linarith
  have hGint : ∫ ω, G ω ∂P ≤ 2 * T ^ 3 := by
    simp only [G]
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ => hint j).const_mul _),
      integral_const_mul, integral_finsetSum _ fun j _ => hint j, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hsum : ∑ j, ∫ ω, (rexp (lam * Z ω j) + rexp (-lam * Z ω j)) ∂P ≤ p * (2 * rexp L) := by
      calc _ ≤ ∑ _j : Fin p, 2 * rexp L := Finset.sum_le_sum fun j _ => hmgf j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp2 : (2 * p : ℝ) ≤ rexp L := by
      have hp : (0 : ℝ) < 2 * p := by
        have : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
        linarith
      calc (2 * p : ℝ) = rexp (Real.log (2 * p)) := (Real.exp_log hp).symm
        _ ≤ rexp L := Real.exp_le_exp.2 hL1
    have hkey : rexp (-(lam * T)) * (p * (2 * rexp L)) ≤ 1 := by
      rw [hlT]
      have e : rexp (-(2 * L)) * (p * (2 * rexp L)) = (2 * p) * rexp (-L) := by
        rw [show -(2 * L) = -L + -L by ring, Real.exp_add]
        have : rexp (-L) * rexp L = 1 := by rw [← Real.exp_add]; simp
        linear_combination (2 * p * rexp (-L)) * this
      rw [e]
      have : (2 * p : ℝ) * rexp (-L) ≤ rexp L * rexp (-L) :=
        mul_le_mul_of_nonneg_right hp2 (by positivity)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hT3 : 0 ≤ T ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ T ^ 3 * rexp (-(lam * T)))
    nlinarith [mul_le_mul_of_nonneg_left hkey hT3]
  exact (integral_mono hZi hGi hpt).trans hGint

omit [IsProbabilityMeasure P] in
/-- A centered real Gaussian random variable has a sub-Gaussian moment generating function with
parameter its variance. -/
lemma hasSubgaussianMGF_of_hasGaussianLaw {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (h0 : ∫ ω, X ω ∂P = 0) : HasSubgaussianMGF X (Var[X; P]).toNNReal P := by
  have hmap : P.map X = gaussianReal 0 (Var[X; P]).toNNReal := by
    rw [hX.map_eq_gaussianReal]; congr 1
  rw [← HasSubgaussianMGF.id_map_iff hX.aemeasurable, hmap]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := (Var[X; P]).toNNReal) t
  · rw [mgf_id_gaussianReal]; simp

/-- **Third moment of the maximum of a centered Gaussian vector.** If `Y` is Gaussian in `ℝᵖ`
(`p ≥ 1`) with `E Yⱼ = 0` and `Var Yⱼ ≤ σ²`, `σ > 0`, then for `L ≥ max(log(2p), 3/2)`,
`E maxⱼ |Yⱼ|³ ≤ 2 (σ √(2L))³`. -/
theorem integral_norm_pow_three_le_of_hasGaussianLaw [NeZero p] {Y : Ω → Fin p → ℝ}
    (hY : HasGaussianLaw Y P) (hYm : Measurable Y) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) {σ : ℝ}
    (hσ : 0 < σ) (hvar : ∀ j, Var[fun ω => Y ω j; P] ≤ σ ^ 2) {L : ℝ}
    (hL1 : Real.log (2 * p) ≤ L) (hL2 : 3 / 2 ≤ L) :
    ∫ ω, ‖Y ω‖ ^ 3 ∂P ≤ 2 * (σ * √(2 * L)) ^ 3 := by
  have hYj : ∀ j, HasGaussianLaw (fun ω => Y ω j) P := fun j =>
    hY.map_fun (ContinuousLinearMap.proj j)
  refine (integral_norm_pow_three_le_of_subgaussian hYm
    (fun j => hasSubgaussianMGF_of_hasGaussianLaw (hYj j) (h0 j)) hσ (fun j => ?_) hL1 hL2).2
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  exact hvar j

/-- `log(2p) ≤ 2 log p` and `3/2 ≤ 2 log p` when `log p ≥ 1`. -/
lemma log_two_mul_le_two_mul_log (hlog : 1 ≤ Real.log p) :
    Real.log (2 * p) ≤ 2 * Real.log p := by
  have hp : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hlog; linarith
    · exact_mod_cast h
  rw [Real.log_mul (by norm_num) hp.ne']
  have := Real.log_two_lt_d9
  linarith

/-- The Gaussian third-moment bound with `L = 2 log p`, for `log p ≥ 1`:
`E maxⱼ |Yⱼ|³ ≤ 16 σ³ (log p)^{3/2}`. -/
theorem integral_norm_pow_three_le_of_hasGaussianLaw_log [NeZero p] {Y : Ω → Fin p → ℝ}
    (hY : HasGaussianLaw Y P) (hYm : Measurable Y) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) {σ : ℝ}
    (hσ : 0 < σ) (hvar : ∀ j, Var[fun ω => Y ω j; P] ≤ σ ^ 2) (hlog : 1 ≤ Real.log p) :
    ∫ ω, ‖Y ω‖ ^ 3 ∂P ≤ 16 * σ ^ 3 * √(Real.log p) ^ 3 := by
  refine (integral_norm_pow_three_le_of_hasGaussianLaw hY hYm h0 hσ hvar
    (log_two_mul_le_two_mul_log hlog) (by linarith)).trans (le_of_eq ?_)
  rw [show 2 * (2 * Real.log p) = 2 ^ 2 * Real.log p by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- Pointwise: `x² ≤ (2/3) x³/t + t²/3` for `x ≥ 0`, `t > 0` (weighted AM–GM). -/
lemma sq_le_pow_three_div_add {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x ^ 2 ≤ 2 / 3 * (x ^ 3 / t) + t ^ 2 / 3 := by
  have h : 0 ≤ (x - t) ^ 2 * (2 * x + t) := by positivity
  have e : 2 / 3 * (x ^ 3 / t) + t ^ 2 / 3 = (2 * x ^ 3 + t ^ 3) / (3 * t) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

/-- A second moment of a coordinate from a third moment of the maximum: if
`E maxⱼ |Uⱼ|³ ≤ σ³` with `σ > 0`, then `E Uⱼ² ≤ σ²` (Lyapunov, via `sq_le_pow_three_div_add`
with `t = σ`). -/
lemma integral_sq_coord_le {U : Ω → Fin p → ℝ} (h3 : Integrable (fun ω => ‖U ω‖ ^ 3) P)
    {σ : ℝ} (hσ : 0 < σ) (hB : ∫ ω, ‖U ω‖ ^ 3 ∂P ≤ σ ^ 3) (j : Fin p) :
    ∫ ω, U ω j ^ 2 ∂P ≤ σ ^ 2 := by
  have hpt : ∀ ω, U ω j ^ 2 ≤ 2 / 3 * (‖U ω‖ ^ 3 / σ) + σ ^ 2 / 3 := by
    intro ω
    have h1 : |U ω j| ≤ ‖U ω‖ := by
      have := norm_le_pi_norm (U ω) j; rwa [Real.norm_eq_abs] at this
    have h2 : U ω j ^ 2 ≤ ‖U ω‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact h2.trans (sq_le_pow_three_div_add (norm_nonneg _) hσ)
  have hR : Integrable (fun ω => 2 / 3 * (‖U ω‖ ^ 3 / σ) + σ ^ 2 / 3) P :=
    ((h3.div_const σ).const_mul _).add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hR
    (ae_of_all _ hpt)).trans ?_
  rw [integral_add ((h3.div_const σ).const_mul _) (integrable_const _), integral_const_mul,
    integral_div, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have : 2 / 3 * ((∫ ω, ‖U ω‖ ^ 3 ∂P) / σ) ≤ 2 / 3 * (σ ^ 3 / σ) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB hσ.le) (by norm_num)
  have e : 2 / 3 * (σ ^ 3 / σ) + σ ^ 2 / 3 = σ ^ 2 := by field_simp; ring
  linarith

end Moments

/-! ### The law of the normalized Gaussian sum -/

section GaussianSum

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Independent Gaussian vectors have a Gaussian normalized sum.** If `η₁, …, ηₙ` are
independent random vectors in `ℝᵖ`, each with a Gaussian law (not necessarily centered, not
necessarily identically distributed), then `n^{-1/2} ∑ ηᵢ` has a Gaussian law (via Mathlib's
`iIndepFun.hasGaussianLaw_fun_sum`). -/
theorem hasGaussianLaw_normalizedSum {n : ℕ} {η : Fin n → Ω → Fin p → ℝ}
    (hind : iIndepFun η P) (hG : ∀ i, HasGaussianLaw (η i) P) :
    HasGaussianLaw (fun ω => (√n)⁻¹ • ∑ i, η i ω) P :=
  (hind.hasGaussianLaw_fun_sum hG).fun_smul _

/-- **Coordinate variances of the normalized sum.** For independent `η₁, …, ηₙ` with
square-integrable coordinates, `Var (n^{-1/2} ∑ᵢ ηᵢ)ⱼ = n⁻¹ ∑ᵢ Var ηᵢⱼ`. -/
theorem variance_normalizedSum_coord {n : ℕ} {η : Fin n → Ω → Fin p → ℝ}
    (hind : iIndepFun η P) (hm : ∀ i j, MemLp (fun ω => η i ω j) 2 P) (j : Fin p) :
    Var[fun ω => ((√n)⁻¹ • ∑ i, η i ω) j; P] = (n : ℝ)⁻¹ * ∑ i, Var[fun ω => η i ω j; P] := by
  have e : (fun ω => ((√n)⁻¹ • ∑ i, η i ω) j)
      = fun ω => (√n)⁻¹ * (∑ i, fun ω => η i ω j) ω := by
    funext ω; simp [Finset.sum_apply]
  rw [e, variance_const_mul, IndepFun.variance_sum (fun i _ => hm i j)
    (fun i _ k _ hik => (hind.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)).indepFun
      hik), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Equal first and second moments give equal variances. -/
lemma variance_eq_of_moments [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P)
    (hV : MemLp V 2 P) (h1 : ∫ ω, U ω ∂P = ∫ ω, V ω ∂P)
    (h2 : ∫ ω, U ω * U ω ∂P = ∫ ω, V ω * V ω ∂P) : Var[U; P] = Var[V; P] := by
  rw [variance_eq_sub hU, variance_eq_sub hV]
  simp only [Pi.pow_apply, sq]
  rw [h1, h2]

end GaussianSum

/-! ### Unconditional CLT on rectangles -/

section CLT

variable {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [NeZero p] in
/-- `√(2 log p) + 2 ≤ (√2 + 2) √(log p)` when `log p ≥ 1`. -/
lemma sqrt_two_log_add_two_le_of_one_le_log (hlog : 1 ≤ Real.log p) :
    √(2 * Real.log p) + 2 ≤ (√2 + 2) * √(Real.log p) := by
  have h1 : 1 ≤ √(Real.log p) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_mul (by norm_num)]
  nlinarith [Real.sqrt_nonneg 2]

/-- **High-dimensional CLT on rectangles against a Gaussian sum, unconditional.** Let
`(ξᵢ, ηᵢ)`, `i = 1, …, n`, be independent pairs of random vectors in `ℝᵖ` (`ξᵢ` may depend on
its own `ηᵢ`), each `ηᵢ` with a Gaussian law, with matching first and second moments
`E ξᵢ = E ηᵢ`, `E ξᵢξᵢᵀ = E ηᵢηᵢᵀ`, finite `E maxⱼ |ξᵢⱼ|³`, and
`n⁻¹ ∑ᵢ Var ξᵢⱼ ≥ b > 0` for all `j`. If `E maxⱼ |ξᵢⱼ|³ ≤ B` and `E maxⱼ |ηᵢⱼ|³ ≤ B` for all
`i` and `log p ≥ 1`, then for every `y ∈ ℝᵖ`,
`|P(n^{-1/2}∑ξᵢ ≤ y) − P(n^{-1/2}∑ηᵢ ≤ y)|
  ≤ (c₃/6 + c₂ + c₁ + 2) (2 B (log p)² ((√(2 log p) + 2)/√b)³ / √n)^{1/4}`.
This is `HighDimCLT.abs_rect_normalizedSum_sub_le_rate` with the anti-concentration modulus
supplied by Nazarov's inequality (`Nazarov.hasGaussianLaw_rect_sub_le`; [CCK17], Lemma A.1,
p. 2323), once the law of `n^{-1/2}∑ηᵢ` is identified as Gaussian with coordinate variances
`n⁻¹ ∑ᵢ Var ηᵢⱼ = n⁻¹ ∑ᵢ Var ξᵢⱼ`. The variance condition is [CCK17]'s (M.1)-type condition
`n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b` of Theorem 2.1 (p. 2313), stated for variances; centring is not assumed.
The rate in `n` is `n^{-1/8}`, not the `n^{-1/6}` of [CCK17], Theorem 2.1 (for which see
`HighDimCLTRate.abs_rect_sub_le_rate`). -/
theorem abs_rect_normalizedSum_sub_le_gaussian {n : ℕ} {ξ η : Fin n → Ω → Fin p → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω => (ξ i ω, η i ω)) P) (hG : ∀ i, HasGaussianLaw (η i) P)
    (hξ3 : ∀ i, Integrable (fun ω => ‖ξ i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, ξ i ω j ∂P = ∫ ω, η i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, ξ i ω j * ξ i ω k ∂P = ∫ ω, η i ω j * η i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, Var[fun ω => ξ i ω j; P])
    {B : ℝ} (hBξ : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 3 ∂P ≤ B) (hBη : ∀ i, ∫ ω, ‖η i ω‖ ^ 3 ∂P ≤ B)
    (hlog : 1 ≤ Real.log p) (y : Fin p → ℝ) :
    |P.real {ω | ∀ j, ((√n)⁻¹ • ∑ i, ξ i ω) j ≤ y j}
        - P.real {ω | ∀ j, ((√n)⁻¹ • ∑ i, η i ω) j ≤ y j}|
      ≤ (stepC₃ / 6 + stepC₂ + stepC₁ + 2)
        * (2 * B * Real.log p ^ 2 * ((√(2 * Real.log p) + 2) / √b) ^ 3 / √n) ^ (1 / 4 : ℝ) := by
  have hindη : iIndepFun η P := hind.comp (fun _ q => q.2) (fun _ => measurable_snd)
  have hη3 : ∀ i, Integrable (fun ω => ‖η i ω‖ ^ 3) P := fun i =>
    ((hG i).memLp (p := ((3 : ℕ) : ℝ≥0∞)) (by simp)).integrable_norm_pow (by norm_num)
  have hGj : ∀ i j, HasGaussianLaw (fun ω => η i ω j) P := fun i j =>
    (hG i).map_fun (ContinuousLinearMap.proj j)
  have hmη : ∀ i j, MemLp (fun ω => η i ω j) 2 P := fun i j => (hGj i j).memLp_two
  have hmξ : ∀ i j, MemLp (fun ω => ξ i ω j) 2 P := fun i j => by
    have hm : AEStronglyMeasurable (fun ω => ξ i ω j) P :=
      ((measurable_pi_apply j).comp (hξ i)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    simpa only [sq] using integrable_coord_mul_of_pow_three (hξ i) (hξ3 i) j j
  have hveq : ∀ i j, Var[fun ω => η i ω j; P] = Var[fun ω => ξ i ω j; P] := fun i j =>
    (variance_eq_of_moments (hmξ i j) (hmη i j) (h1 i j) (h2 i j j)).symm
  have hS := hasGaussianLaw_normalizedSum hindη hG
  have hvarS : ∀ j, b ≤ Var[fun ω => ((√n)⁻¹ • ∑ i, η i ω) j; P] := fun j => by
    rw [variance_normalizedSum_coord hindη hmη j]
    simp only [hveq]
    exact hvar j
  refine abs_rect_normalizedSum_sub_le_rate hξ hη hind hξ3 hη3 h1 h2 hBξ hBη hlog
    (fun y' a ha => ?_) y
  have := Nazarov.hasGaussianLaw_rect_sub_le hS hb hvarS y' ha.le
  calc _ ≤ a / √b * (√(2 * Real.log p) + 2) := this
    _ = _ := by ring

/-- **High-dimensional CLT on rectangles against a Gaussian sum, moments of `ξ` only.** As
`abs_rect_normalizedSum_sub_le_gaussian`, for centered `ξᵢ` (`E ξᵢ = 0`, as in [CCK17]) with
`E maxⱼ |ξᵢⱼ|³ ≤ B` (`B > 0`): the Gaussian third moments are bounded by
`E maxⱼ |ηᵢⱼ|³ ≤ 16 B (log p)^{3/2}` (`integral_norm_pow_three_le_of_hasGaussianLaw_log`, with
`Var ηᵢⱼ = Var ξᵢⱼ ≤ B^{2/3}` from `integral_sq_coord_le`), and
`√(2 log p) + 2 ≤ (√2 + 2) √(log p)`, so that
`|P(n^{-1/2}∑ξᵢ ≤ y) − P(n^{-1/2}∑ηᵢ ≤ y)|
  ≤ (c₃/6 + c₂ + c₁ + 2) (32 (√2 + 2)³ B (log p)⁵ / (b^{3/2} √n))^{1/4}`.
In [CCK17]'s notation (with `B` a bound on `E maxⱼ |Xᵢⱼ|³`), this is a rate
`C (B² (log p)^{10} / n)^{1/8}`, weaker in `n` than [CCK17], Theorem 2.1. The constants are the
library's own. -/
theorem abs_rect_normalizedSum_sub_le_gaussian_centered {n : ℕ} {ξ η : Fin n → Ω → Fin p → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω => (ξ i ω, η i ω)) P) (hG : ∀ i, HasGaussianLaw (η i) P)
    (hξ3 : ∀ i, Integrable (fun ω => ‖ξ i ω‖ ^ 3) P) (h0 : ∀ i j, ∫ ω, ξ i ω j ∂P = 0)
    (h1 : ∀ i j, ∫ ω, ξ i ω j ∂P = ∫ ω, η i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, ξ i ω j * ξ i ω k ∂P = ∫ ω, η i ω j * η i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, Var[fun ω => ξ i ω j; P])
    {B : ℝ} (hB0 : 0 < B) (hB : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 3 ∂P ≤ B)
    (hlog : 1 ≤ Real.log p) (y : Fin p → ℝ) :
    |P.real {ω | ∀ j, ((√n)⁻¹ • ∑ i, ξ i ω) j ≤ y j}
        - P.real {ω | ∀ j, ((√n)⁻¹ • ∑ i, η i ω) j ≤ y j}|
      ≤ (stepC₃ / 6 + stepC₂ + stepC₁ + 2)
        * (32 * (√2 + 2) ^ 3 * B * Real.log p ^ 5 / (√b ^ 3 * √n)) ^ (1 / 4 : ℝ) := by
  set lp := Real.log p
  set s := √lp with hs_def
  have hs1 : 1 ≤ s := by
    rw [hs_def, show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hlog
  have hs2 : s ^ 2 = lp := Real.sq_sqrt (by linarith)
  set σ := B ^ ((3 : ℕ) : ℝ)⁻¹ with hσ_def
  have hσ : 0 < σ := Real.rpow_pos_of_pos hB0 _
  have hσ3 : σ ^ 3 = B := Real.rpow_inv_natCast_pow hB0.le (by norm_num)
  have hGj : ∀ i j, HasGaussianLaw (fun ω => η i ω j) P := fun i j =>
    (hG i).map_fun (ContinuousLinearMap.proj j)
  have hmη : ∀ i j, MemLp (fun ω => η i ω j) 2 P := fun i j => (hGj i j).memLp_two
  have hmξ : ∀ i j, MemLp (fun ω => ξ i ω j) 2 P := fun i j => by
    have hm : AEStronglyMeasurable (fun ω => ξ i ω j) P :=
      ((measurable_pi_apply j).comp (hξ i)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    simpa only [sq] using integrable_coord_mul_of_pow_three (hξ i) (hξ3 i) j j
  have hvη : ∀ i j, Var[fun ω => η i ω j; P] ≤ σ ^ 2 := fun i j => by
    rw [← variance_eq_of_moments (hmξ i j) (hmη i j) (h1 i j) (h2 i j j)]
    refine (variance_le_expectation_sq
      ((measurable_pi_apply j).comp (hξ i)).aestronglyMeasurable).trans ?_
    exact integral_sq_coord_le (hξ3 i) hσ (by rw [hσ3]; exact hB i) j
  set B' := 16 * B * s ^ 3
  have hBη : ∀ i, ∫ ω, ‖η i ω‖ ^ 3 ∂P ≤ B' := fun i => by
    have := integral_norm_pow_three_le_of_hasGaussianLaw_log (hG i) (hη i)
      (fun j => (h1 i j).symm.trans (h0 i j)) hσ (hvη i) hlog
    rwa [hσ3] at this
  have hBB' : B ≤ B' := by
    have : 1 ≤ s ^ 3 := one_le_pow₀ hs1
    simp only [B']; nlinarith
  have main := abs_rect_normalizedSum_sub_le_gaussian hξ hη hind hG hξ3 h1 h2 hb hvar
    (fun i => (hB i).trans hBB') hBη hlog y
  refine main.trans (mul_le_mul_of_nonneg_left ?_ (by
    have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg; positivity))
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  have hq : (√(2 * lp) + 2) ^ 3 ≤ ((√2 + 2) * s) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (sqrt_two_log_add_two_le_of_one_le_log hlog) 3
  have hb' : 0 < √b := Real.sqrt_pos.2 hb
  have hcoef : 0 ≤ 2 * B' * lp ^ 2 := by positivity
  calc 2 * B' * lp ^ 2 * ((√(2 * lp) + 2) / √b) ^ 3 / √n
      = 2 * B' * lp ^ 2 * (√(2 * lp) + 2) ^ 3 / (√b ^ 3 * √n) := by rw [div_pow]; ring
    _ ≤ 2 * B' * lp ^ 2 * ((√2 + 2) * s) ^ 3 / (√b ^ 3 * √n) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hcoef) (by positivity)
    _ = _ := by rw [← hs2]; simp only [B']; ring

end CLT

end HighDimCLTGaussian
end EmpiricalProcess
