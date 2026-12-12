/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# A maximal inequality under exponential tails

van der Vaart and Wellner (2023), §3.5, Problem 3.5.1 (printed p. 486): if `X₁, …, X_m` are
arbitrary random variables with `P(Xᵢ > x) ≤ K e^{−C xᵖ}` for every `x > 0`, for constants
`K, C > 0` and `p ≥ 1`, then `E max_{i ≤ m} Xᵢ ≤ ((2/C) log(1 + mK))^{1/p}`. The book prints
`(2/C) log(1 + mK)^{1/p}`; the hint (`ψ⁻¹(m) = (log(1 + m))^{1/p}`, `d = C/2`) fixes this
reading.

## Main results

* `lintegral_exp_mul_rpow_sub_one_le_of_tail`: for `Z ≥ 0` with `P(Z > t) ≤ K e^{−2d tᵖ}` for
  every `t > 0` (`d > 0`, `p ≥ 1`, `K ≥ 0`), `E(e^{d Zᵖ} − 1) ≤ K` (the computation in the hint,
  with `d = C/2`).
* `lintegral_ofReal_iSup_le_of_exp_tail`: **Problem 3.5.1**,
  `E (max_{i ∈ ι} Xᵢ)⁺ ≤ ((2/C) log(1 + |ι| K))^{1/p}` for a finite index set `ι`.
* Non-vacuity: `m` copies of a uniform variable on `[0, 1]` (`K = e`, `C = p = 1`).

## Relation to the book

* The variables are only required to be almost everywhere measurable; no independence. The
  conclusion is stated for the positive part `(max Xᵢ)⁺` (as a lower Lebesgue integral), which is
  the book's reduction "without loss of generality nonnegative"; it bounds `E max Xᵢ` whenever
  that expectation exists. `K ≥ 0` is allowed (the book: `K > 0`); the empty index set is
  allowed (the maximum is then `0`, the real supremum of the empty family).
* The book's hint applies Jensen's inequality to the convex function `ψ(x) = e^{xᵖ} − 1`. The
  proof here uses instead the tangent line of `y ↦ e^{d yᵖ}` at the point
  `L = ((2/C) log(1 + mK))^{1/p}` (Bernoulli's inequality for `yᵖ` and `e^u ≥ 1 + u`), which
  avoids integrability conditions; the case `mK = 0` is treated separately.
-/

namespace EmpiricalProcess

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The derivative of `t ↦ e^{d tᵖ}` for `p ≥ 1`. -/
theorem hasDerivAt_exp_mul_rpow {d p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    HasDerivAt (fun s => exp (d * s ^ p)) (exp (d * t ^ p) * (d * (p * t ^ (p - 1)))) t :=
  ((hasDerivAt_rpow_const (Or.inr hp)).const_mul d).exp

/-- `∫₀^∞ d p t^{p−1} e^{−d tᵖ} dt = 1` (as a lower integral), for `d > 0`, `p ≥ 1`. -/
theorem lintegral_Ioi_rpow_mul_exp_neg_eq_one {d p : ℝ} (hd : 0 < d) (hp : 1 ≤ p) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-d * t ^ p) * (d * (p * t ^ (p - 1)))) = 1 := by
  have hp0 : 0 < p := by linarith
  set F : ℝ → ℝ := fun t => -exp (-d * t ^ p) with hF
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt F (exp (-d * x ^ p) * (d * (p * x ^ (p - 1)))) x := fun x _ => by
    have := (hasDerivAt_exp_mul_rpow (d := -d) hp x).neg
    convert this using 1; ring
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ exp (-d * x ^ p) * (d * (p * x ^ (p - 1))) :=
    fun x hx => by have := rpow_nonneg (le_of_lt hx) (p - 1); positivity
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -d * t ^ p) atTop atBot :=
      (tendsto_rpow_atTop hp0).const_mul_atTop_of_neg (by linarith)
    have h2 := (tendsto_exp_atBot.comp h1).neg
    simpa [hF] using h2
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpos)),
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp [hF, zero_rpow hp0.ne']

/-- The exponential moment in the hint to **Problem 3.5.1** (p. 486): if `Z ≥ 0` is almost
everywhere measurable and `P(Z > t) ≤ K e^{−2d tᵖ}` for every `t > 0`, with `d > 0`, `p ≥ 1` and
`K ≥ 0`, then `E(e^{d Zᵖ} − 1) ≤ K`. -/
theorem lintegral_exp_mul_rpow_sub_one_le_of_tail {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZm : AEMeasurable Z μ) {d p K : ℝ} (hd : 0 < d) (hp : 1 ≤ p) (hK : 0 ≤ K)
    (htail : ∀ t > 0, μ {ω | t < Z ω} ≤ ENNReal.ofReal (K * exp (-(2 * d) * t ^ p))) :
    ∫⁻ ω, ENNReal.ofReal (exp (d * Z ω ^ p) - 1) ∂μ ≤ ENNReal.ofReal K := by
  have hp0 : 0 < p := by linarith
  set g : ℝ → ℝ := fun t => exp (d * t ^ p) * (d * (p * t ^ (p - 1))) with hg
  have hgc : Continuous g := by
    have : Continuous fun t : ℝ => t ^ p := continuous_rpow_const hp0.le
    have h' : Continuous fun t : ℝ => t ^ (p - 1) := continuous_rpow_const (by linarith)
    exact ((continuous_const.mul this).rexp).mul (continuous_const.mul (continuous_const.mul h'))
  have hFTC : ∀ y : ℝ, ∫ t in (0 : ℝ)..y, g t = exp (d * y ^ p) - 1 := fun y => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_exp_mul_rpow hp t)
      (hgc.intervalIntegrable _ _)]
    simp [zero_rpow hp0.ne']
  have hgnn : ∀ t, 0 < t → 0 ≤ g t := fun t ht => by
    have := rpow_nonneg ht.le (p - 1); simp only [hg]; positivity
  calc ∫⁻ ω, ENNReal.ofReal (exp (d * Z ω ^ p) - 1) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..Z ω, g t) ∂μ := by simp_rw [hFTC]
    _ = ∫⁻ t in Ioi 0, μ {ω | t < Z ω} * ENNReal.ofReal (g t) :=
        lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hZ0) hZm
          (fun t _ => hgc.intervalIntegrable _ _)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hgnn))
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal K *
          ENNReal.ofReal (exp (-d * t ^ p) * (d * (p * t ^ (p - 1)))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        calc μ {ω | t < Z ω} * ENNReal.ofReal (g t)
            ≤ ENNReal.ofReal (K * exp (-(2 * d) * t ^ p)) * ENNReal.ofReal (g t) := by
              gcongr; exact htail t ht
          _ = ENNReal.ofReal K *
                ENNReal.ofReal (exp (-d * t ^ p) * (d * (p * t ^ (p - 1)))) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK]
              congr 1
              simp only [hg]
              have : exp (-(2 * d) * t ^ p) * exp (d * t ^ p) = exp (-d * t ^ p) := by
                rw [← exp_add]; ring_nf
              calc K * exp (-(2 * d) * t ^ p) * (exp (d * t ^ p) * (d * (p * t ^ (p - 1))))
                  = K * (exp (-(2 * d) * t ^ p) * exp (d * t ^ p)) *
                      (d * (p * t ^ (p - 1))) := by ring
                _ = _ := by rw [this]; ring
    _ = ENNReal.ofReal K := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioi_rpow_mul_exp_neg_eq_one hd hp, mul_one]

/-- **Problem 3.5.1** (p. 486): if `Xᵢ`, `i ∈ ι` (a finite index set of size `m`), are almost
everywhere measurable random variables (not necessarily independent) with
`P(Xᵢ > x) ≤ K e^{−C xᵖ}` for every `x > 0`, where `K ≥ 0`, `C > 0` and `p ≥ 1`, then
`E (max_i Xᵢ)⁺ ≤ ((2/C) log(1 + mK))^{1/p}`. The maximum is the real supremum `⨆ i, Xᵢ` (`0`
for empty `ι`). -/
theorem lintegral_ofReal_iSup_le_of_exp_tail [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) {K C p : ℝ} (hK : 0 ≤ K) (hC : 0 < C)
    (hp : 1 ≤ p)
    (htail : ∀ i, ∀ x > 0, μ {ω | x < X i ω} ≤ ENNReal.ofReal (K * exp (-C * x ^ p))) :
    ∫⁻ ω, ENNReal.ofReal (⨆ i, X i ω) ∂μ ≤
      ENNReal.ofReal ((2 / C * log (1 + Fintype.card ι * K)) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  set d : ℝ := C / 2 with hd
  have hd0 : 0 < d := by positivity
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  set A : ℝ := 1 + m * K with hA
  have hmK : 0 ≤ m * K := by positivity
  set Y : Ω → ℝ := fun ω => ⨆ i, X i ω with hY
  set y : Ω → ℝ := fun ω => max (Y ω) 0 with hy
  set Z : ι → Ω → ℝ := fun i ω => max (X i ω) 0 with hZ
  have hy0 : ∀ ω, 0 ≤ y ω := fun ω => le_max_right _ _
  have hYy : ∀ ω, ENNReal.ofReal (Y ω) = ENNReal.ofReal (y ω) := fun ω => by
    rcases le_total (Y ω) 0 with h | h
    · simp [hy, h, ENNReal.ofReal_of_nonpos h]
    · simp [hy, h]
  set φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (exp (d * t ^ p) - 1) with hφ
  have hφc : Continuous φ := ENNReal.continuous_ofReal.comp
    ((continuous_const.mul (continuous_rpow_const hp0.le)).rexp.sub continuous_const)
  have hZm : ∀ i, AEMeasurable (Z i) μ := fun i => (hX i).max aemeasurable_const
  -- the exponential moments of the individual variables
  have hmom : ∀ i, ∫⁻ ω, φ (Z i ω) ∂μ ≤ ENNReal.ofReal K := fun i =>
    lintegral_exp_mul_rpow_sub_one_le_of_tail (fun ω => le_max_right _ _) (hZm i) hd0 hp hK
      fun t ht => by
        refine le_trans (measure_mono fun ω hω => ?_) ((htail i t ht).trans (le_of_eq ?_))
        · simp only [mem_ofPred_eq, lt_max_iff] at hω ⊢
          exact hω.resolve_right (not_lt.2 ht.le)
        · congr 2; rw [hd]; ring_nf
  -- the maximum is dominated by the sum
  have hsum : ∀ ω, φ (y ω) ≤ ∑ i, φ (Z i ω) := fun ω => by
    rcases le_or_gt (Y ω) 0 with h | h
    · have : y ω = 0 := max_eq_right h
      simp [hφ, this, zero_rpow hp0.ne']
    · have hne : Nonempty ι := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        simp [hY] at h
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => X i ω)
      have : y ω = Z j ω := by simp only [hy, hZ, hY]; rw [hj]
      rw [this]
      exact Finset.single_le_sum (f := fun i => φ (Z i ω)) (fun _ _ => zero_le)
        (Finset.mem_univ j)
  have hmomy : ∫⁻ ω, φ (y ω) ∂μ ≤ ENNReal.ofReal (m * K) := by
    calc ∫⁻ ω, φ (y ω) ∂μ ≤ ∫⁻ ω, ∑ i, φ (Z i ω) ∂μ := lintegral_mono hsum
      _ = ∑ i, ∫⁻ ω, φ (Z i ω) ∂μ :=
          lintegral_finsetSum' _ fun i _ => hφc.measurable.comp_aemeasurable (hZm i)
      _ ≤ ∑ _i : ι, ENNReal.ofReal K := Finset.sum_le_sum fun i _ => hmom i
      _ = ENNReal.ofReal (m * K) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [show (∫⁻ ω, ENNReal.ofReal (⨆ i, X i ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (y ω) ∂μ from
    lintegral_congr hYy]
  rcases hmK.eq_or_lt with h0 | hpos
  · -- `mK = 0`: then `y = 0` almost surely
    have hφ0 : ∫⁻ ω, φ (y ω) ∂μ = 0 := by
      rw [← h0, ENNReal.ofReal_zero] at hmomy; exact le_antisymm hmomy zero_le
    have hle : ∀ ω, ENNReal.ofReal (y ω) ≤ ⊤ * φ (y ω) := fun ω => by
      rcases (hy0 ω).eq_or_lt with h | h
      · rw [← h]; simp
      · have : 0 < exp (d * y ω ^ p) - 1 := by
          have : 0 < d * y ω ^ p := mul_pos hd0 (rpow_pos_of_pos h p)
          linarith [add_one_lt_exp this.ne']
        rw [hφ, ENNReal.top_mul (ENNReal.ofReal_pos.2 this).ne']
        exact le_top
    have hym : AEMeasurable y μ := (AEMeasurable.iSup fun i => hX i).max aemeasurable_const
    calc ∫⁻ ω, ENNReal.ofReal (y ω) ∂μ ≤ ∫⁻ ω, ⊤ * φ (y ω) ∂μ := lintegral_mono hle
      _ = ⊤ * ∫⁻ ω, φ (y ω) ∂μ := lintegral_const_mul'' _ (hφc.measurable.comp_aemeasurable hym)
      _ = 0 := by rw [hφ0, mul_zero]
      _ ≤ _ := zero_le
  -- `mK > 0`: the tangent line at `L`
  have hA1 : 1 < A := by linarith
  have hlogA : 0 < log A := log_pos hA1
  set L : ℝ := (2 / C * log A) ^ (1 / p) with hL
  have hL0 : 0 < L := rpow_pos_of_pos (by positivity) _
  have hLp : L ^ p = 2 / C * log A := by
    rw [hL, one_div, rpow_inv_rpow (by positivity) hp0.ne']
  have hexpL : exp (d * L ^ p) = A := by
    rw [hLp, show d * (2 / C * log A) = log A by rw [hd]; field_simp, exp_log (by linarith)]
  set κ : ℝ := A * d * p * L ^ (p - 1) with hκ
  have hκ0 : 0 < κ := by have := rpow_pos_of_pos hL0 (p - 1); positivity
  have htan : ∀ t, 0 ≤ t → t + (A - 1) / κ ≤ L + κ⁻¹ * (exp (d * t ^ p) - 1) := fun t ht => by
    -- Bernoulli: `tᵖ ≥ Lᵖ + p L^{p−1} (t − L)`
    have hb := one_add_mul_self_le_rpow_one_add (s := t / L - 1) (by
      have : 0 ≤ t / L := div_nonneg ht hL0.le
      linarith) hp
    rw [show 1 + (t / L - 1) = t / L by ring, div_rpow ht hL0.le] at hb
    have hLp0 : 0 < L ^ p := rpow_pos_of_pos hL0 p
    have hber : L ^ p + p * L ^ (p - 1) * (t - L) ≤ t ^ p := by
      have e : L ^ p + p * L ^ (p - 1) * (t - L) = L ^ p * (1 + p * (t / L - 1)) := by
        rw [rpow_sub_one hL0.ne']; field_simp
      rw [e]
      calc L ^ p * (1 + p * (t / L - 1)) ≤ L ^ p * (t ^ p / L ^ p) :=
            mul_le_mul_of_nonneg_left hb hLp0.le
        _ = t ^ p := by field_simp
    -- `e^{d tᵖ} ≥ A (1 + d (tᵖ − Lᵖ))`
    have hexp : A * (1 + d * (t ^ p - L ^ p)) ≤ exp (d * t ^ p) := by
      have h1 := add_one_le_exp (d * (t ^ p - L ^ p))
      have h2 : exp (d * t ^ p) = A * exp (d * (t ^ p - L ^ p)) := by
        rw [← hexpL, ← exp_add]; ring_nf
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hlin : A + κ * (t - L) ≤ exp (d * t ^ p) := by
      refine le_trans ?_ hexp
      have : d * (p * L ^ (p - 1) * (t - L)) ≤ d * (t ^ p - L ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0.le
      have hA0 : 0 < A := by linarith
      calc A + κ * (t - L) = A * (1 + d * (p * L ^ (p - 1) * (t - L))) := by rw [hκ]; ring
        _ ≤ A * (1 + d * (t ^ p - L ^ p)) :=
            mul_le_mul_of_nonneg_left (by linarith) hA0.le
    have h3 : t - L ≤ κ⁻¹ * (exp (d * t ^ p) - A) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hκ0]; linarith
    rw [div_eq_inv_mul]
    have h4 : κ⁻¹ * (exp (d * t ^ p) - A) = κ⁻¹ * (exp (d * t ^ p) - 1) - κ⁻¹ * (A - 1) := by
      ring
    linarith
  have hc : ENNReal.ofReal ((A - 1) / κ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ ω, ENNReal.ofReal (y ω) + ENNReal.ofReal ((A - 1) / κ) ≤
      ENNReal.ofReal L + ENNReal.ofReal κ⁻¹ * φ (y ω) := fun ω => by
    have hAk : 0 ≤ (A - 1) / κ := div_nonneg (by linarith) hκ0.le
    have he : 0 ≤ exp (d * y ω ^ p) - 1 := by
      have : 0 ≤ d * y ω ^ p := mul_nonneg hd0.le (rpow_nonneg (hy0 ω) p)
      linarith [add_one_le_exp (d * y ω ^ p)]
    rw [← ENNReal.ofReal_add (hy0 ω) hAk, hφ, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ0.le),
      ← ENNReal.ofReal_add hL0.le (mul_nonneg (inv_nonneg.2 hκ0.le) he)]
    exact ENNReal.ofReal_le_ofReal (htan (y ω) (hy0 ω))
  refine ENNReal.le_of_add_le_add_right hc ?_
  calc ∫⁻ ω, ENNReal.ofReal (y ω) ∂μ + ENNReal.ofReal ((A - 1) / κ)
      = ∫⁻ ω, (ENNReal.ofReal (y ω) + ENNReal.ofReal ((A - 1) / κ)) ∂μ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, (ENNReal.ofReal L + ENNReal.ofReal κ⁻¹ * φ (y ω)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal L + ENNReal.ofReal κ⁻¹ * ∫⁻ ω, φ (y ω) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal L + ENNReal.ofReal κ⁻¹ * ENNReal.ofReal (m * K) := by gcongr
    _ = ENNReal.ofReal L + ENNReal.ofReal ((A - 1) / κ) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκ0.le), div_eq_inv_mul, hA]
        ring_nf

/-- Non-vacuity of `lintegral_ofReal_iSup_le_of_exp_tail`: `m` copies of a uniform variable on
`[0, 1]` satisfy `P(X > x) ≤ e · e^{−x}` (`K = e`, `C = p = 1`), so
`E max_{i < m} X ≤ 2 log(1 + m e)`. -/
example (m : ℕ) : ∫⁻ ω : unitInterval, ENNReal.ofReal (⨆ _i : Fin m, (ω : ℝ)) ≤
    ENNReal.ofReal ((2 / 1 * log (1 + Fintype.card (Fin m) * exp 1)) ^ (1 / (1 : ℝ))) := by
  refine lintegral_ofReal_iSup_le_of_exp_tail (fun _ => measurable_subtype_coe.aemeasurable)
    (exp_pos 1).le one_pos le_rfl fun _ x _ => ?_
  rcases lt_or_ge x 1 with hx | hx
  · refine prob_le_one.trans ?_
    rw [rpow_one, ← exp_add, ENNReal.one_le_ofReal]
    exact one_le_exp (by linarith)
  · have : {ω : unitInterval | x < (ω : ℝ)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact ω.2.2.trans hx
    rw [this, measure_empty]; exact zero_le

end EmpiricalProcess
