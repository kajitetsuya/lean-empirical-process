/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullGBO
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Moments, the quasi-triangle inequality and maximal inequalities for the GBO norm

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

The generalized Bernstein–Orlicz (GBO) norm `‖X‖_{Ψ_{α,L}}` of Definition 2.3 (p. 1395) is
`orliczNorm (psiGBO α L) X μ`, with `Ψ_{α,L}⁻¹(t) = h_{α,L}(log (1 + t))` and
`h_{α,L}(u) = √u + L u ^ (1 / α)` (`gboScale α L`). Moments are those of `|X|`,
`‖X‖_p = (∫⁻ |X| ^ p) ^ (1 / p)`. This file completes Appendix A (pp. 1427–1428).

## Main results

* `moment_le_of_orliczNorm_psiGBO_le`, `moment_le_max_mul_of_orliczNorm_psiGBO_le`: the first
  inequality of Proposition A.4,
  `‖X‖_p ≤ ‖X‖_{Ψ_{α,L}} (√p + L max {1, α ^ (-1 / α)} p ^ (1 / α))` for `p ≥ 1`. This is twice
  as strong as the paper's `C_*(α) = min {1, α ^ (1 / α)} / 2`.
* `convexOn_psiGBO`, `isYoung_psiGBO`, `orliczNorm_psiGBO_finsetSum_le`: for `α ≥ 1`,
  `Ψ_{α,L}` is a Young function and the GBO norm satisfies the triangle inequality
  (Proposition A.5 with `Q_α = 1`).
* `orliczNorm_psiGBO_finsetSum_le_mul`: Proposition A.5 for every `α > 0` with the constant
  `e max {2, 4 ^ (1 / α) max {1, α ^ (-1 / α)}}`, which equals `Q_α / 2` for `α < 1`.
* `orliczNorm_psiGBO_iSup_abs_le`: a corrected norm bound for Proposition A.6.
* `orliczNorm_psiGBO_iSup_div_le`: a corrected form of Proposition A.7.

## Implementation notes

* The proof of the first inequality of Proposition A.4 here differs from the paper's: with
  `η > ‖X‖_{Ψ_{α,L}}` and `m = G(|X| / η) = log (1 + Ψ_{α,L}(|X| / η))`, one has
  `|X| = η h_{α,L}(m)` exactly (`gboScale_gboLog`) and `E (e ^ m - 1) ≤ 1`, so
  `‖m‖_q ≤ max {q, 1}` for `q > 0` (`lintegral_rpow_le_of_lintegral_exp_sub_one_le`).
  The paper passes through `φ_{α,L}(x / 2) ≤ Ψ_{α,L}(x)`, which costs the factor `2`.
* Proposition A.5 is proved in the paper (p. 1436) from Proposition A.4 for `α < 1` and from
  the concavity of `Ψ_{α,L}⁻¹` for `α > 1`; the case `α = 1` is in the `Q_α = 1` branch of the
  statement and is covered here by the concavity argument.
* Proposition A.6, norm part (p. 1428): the paper claims
  `‖X_N^*‖_{Ψ_{α,K(α)L}} ≤ Δ Q_α (√3 + √(log N) + M(α) L (log N) ^ (1 / α))`. Its proof
  (p. 1436) uses `‖c₀‖_{Ψ_{α,KL}} ≤ c₀` for the constant `c₀ = Δ h_{α,M(α)L}(log N)`, but
  `‖c₀‖_{Ψ_{α,KL}} = c₀ / h_{α,KL}(log 2)`, which exceeds `c₀` when `h_{α,KL}(log 2) < 1`, so
  the printed bound is not established. The formal statement avoids the quasi-triangle
  inequality: `‖X_N^*‖_{Ψ_{α,M(α)L}} ≤ max {√3, 3 ^ (1 / α)} Δ (1 + h(log N) / h(log 2))` with
  `h = h_{α,M(α)L}`.
* Proposition A.7 (p. 1428) has two gaps in its proof (p. 1437): the same use of
  `‖1‖_{Ψ_{α,L}} ≤ 1` in the final application of Proposition A.5, and a mismatch between the
  normalization in the statement and the one the proof controls. The proof bounds the variable
  `sup_k |X_k| / (‖X_k‖ (√(2 log (1 + k)) + M(α) L (2 log (1 + k)) ^ (1 / α)))`, whereas the
  statement's denominator `√2 ‖X_k‖ Ψ⁻¹_{α,S(α)L}(k)` with `S(α) = 2 ^ (1 / α) M(α) / 2` equals
  `‖X_k‖ (√(2 log (1 + k)) + M(α) L (2 log (1 + k)) ^ (1 / α) / √2)`, smaller by up to `√2`.
  The formal statement uses the denominator the proof controls (that is, `S(α)` replaced by
  `2 ^ (1 / α) M(α) / √2`), the index `M(α) L` and the constant
  `max {√3, 3 ^ (1 / α)} (1 + 1 / h_{α,M(α)L}(log 2))`. (In the same proof, the constant `1.5`
  is justified by `√(2 log (1 + k)) ≥ √(2 log 2)`, not by `√(2 log (1 + k)) ≥ 1` as written.)
* `M(α) = max {1, 2 ^ ((1 - α) / α)}` is `gboSplitConst α`; it satisfies
  `(a + b) ^ (1 / α) ≤ M(α) (a ^ (1 / α) + b ^ (1 / α))`, so
  `h_{α,L}(a + b) ≤ h_{α,M(α)L}(a) + h_{α,M(α)L}(b)` (`gboScale_add_le`).
* Not formalized: §A.1 (several regimes) and Remark A.1.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

/-! ### Scalar facts -/

section Scalar

variable {α L : ℝ}

/-- `h_{α,L}` maps `[0, ∞)` onto `[0, ∞)`: `h_{α,L}(G(x)) = x` for `x ≥ 0`. -/
theorem gboScale_gboLog (hα : 0 < α) (hL : 0 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    gboScale α L (gboLog α L x) = x := by
  refine le_antisymm (gboScale_gboLog_le hα hL hx) ?_
  obtain ⟨u, hu, hux⟩ : x ∈ gboScale α L '' Icc 0 (x ^ 2) := by
    refine intermediate_value_Icc (sq_nonneg x) (continuous_gboScale hα L).continuousOn
      ⟨?_, ?_⟩
    · rw [gboScale_zero hα]
      exact hx
    · calc x = √(x ^ 2) := (Real.sqrt_sq hx).symm
        _ ≤ _ := sqrt_le_gboScale hL (sq_nonneg x)
  calc x = gboScale α L u := hux.symm
    _ ≤ gboScale α L (gboLog α L x) :=
        gboScale_mono hα hL hu.1 ((le_gboLog_iff hα hL hu.1 hx).2 hux.le)

/-- `G(x) ≤ u ↔ x ≤ h_{α,L}(u)` for `x, u ≥ 0`. -/
theorem gboLog_le_iff (hα : 0 < α) (hL : 0 ≤ L) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    gboLog α L x ≤ u ↔ x ≤ gboScale α L u := by
  constructor
  · intro h
    calc x = gboScale α L (gboLog α L x) := (gboScale_gboLog hα hL hx).symm
      _ ≤ gboScale α L u := gboScale_mono hα hL (gboLog_nonneg α L x) h
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have := gboScale_strictMono hα hL hu hlt
    rw [gboScale_gboLog hα hL hx] at this
    linarith

/-- `h_{α,L}` is concave on `[0, ∞)` for `α ≥ 1`. -/
theorem concaveOn_gboScale (hα : 1 ≤ α) (hL : 0 ≤ L) : ConcaveOn ℝ (Ici 0) (gboScale α L) := by
  have h1 : ConcaveOn ℝ (Ici 0) fun u : ℝ => √u := Real.strictConcaveOn_sqrt.concaveOn
  have h2 : ConcaveOn ℝ (Ici 0) fun u : ℝ => u ^ (1 / α) :=
    Real.concaveOn_rpow (by positivity) ((div_le_one (by linarith)).2 hα)
  have heq : gboScale α L = (fun u : ℝ => √u) + fun u => L • u ^ (1 / α) := by
    funext u
    simp [gboScale, smul_eq_mul]
  rw [heq]
  exact h1.add (h2.smul hL)

/-- For `α ≥ 1`, `G = h_{α,L}⁻¹` is convex on `[0, ∞)`. -/
theorem convexOn_gboLog (hα : 1 ≤ α) (hL : 0 ≤ L) : ConvexOn ℝ (Ici 0) (gboLog α L) := by
  have hα0 : 0 < α := by linarith
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  simp only [smul_eq_mul]
  have hu : 0 ≤ a * gboLog α L x + b * gboLog α L y :=
    add_nonneg (mul_nonneg ha (gboLog_nonneg _ _ _)) (mul_nonneg hb (gboLog_nonneg _ _ _))
  refine (gboLog_le_iff hα0 hL hu (by positivity)).2 ?_
  have hc := (concaveOn_gboScale hα hL).2 (mem_Ici.2 (gboLog_nonneg α L x))
    (mem_Ici.2 (gboLog_nonneg α L y)) ha hb hab
  simp only [smul_eq_mul, gboScale_gboLog hα0 hL hx', gboScale_gboLog hα0 hL hy'] at hc
  exact hc

/-- For `α ≥ 1`, `Ψ_{α,L}` is convex on `[0, ∞)` (the paper's "`Ψ_{α,L}⁻¹` is concave",
p. 1436). -/
theorem convexOn_psiGBO (hα : 1 ≤ α) (hL : 0 ≤ L) : ConvexOn ℝ (Ici 0) (psiGBO α L) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := (convexOn_gboLog hα hL).2 hx hy ha hb hab
  have h2 := convexOn_exp.2 (mem_univ (gboLog α L x)) (mem_univ (gboLog α L y)) ha hb hab
  simp only [psiGBO, smul_eq_mul] at h1 h2 ⊢
  have h3 := Real.exp_le_exp.2 h1
  have h4 : a * (Real.exp (gboLog α L x) - 1) + b * (Real.exp (gboLog α L y) - 1) =
      a * Real.exp (gboLog α L x) + b * Real.exp (gboLog α L y) - 1 := by
    linear_combination (-1 : ℝ) * hab
  linarith

/-- For `α ≥ 1`, `Ψ_{α,L}` is a Young function (convex, zero at zero, nonnegative, nonzero). -/
theorem isYoung_psiGBO (hα : 1 ≤ α) (hL : 0 ≤ L) : IsYoung (psiGBO α L) where
  convexOn := convexOn_psiGBO hα hL
  map_zero := psiGBO_zero (by linarith) hL
  nonneg _ _ := psiGBO_nonneg _ _ _
  exists_ne_zero := by
    have hα0 : 0 < α := by linarith
    refine ⟨1, zero_le_one, fun h => ?_⟩
    have hG : gboLog α L 1 = 0 := by
      have := Real.exp_eq_one_iff (gboLog α L 1)
      simp only [psiGBO] at h
      exact this.1 (by linarith)
    have := gboScale_gboLog hα0 hL zero_le_one
    rw [hG, gboScale_zero hα0] at this
    exact zero_ne_one this

/-- `M(α) = max {1, 2 ^ ((1 - α) / α)}` (Proposition A.6, p. 1428). -/
noncomputable def gboSplitConst (α : ℝ) : ℝ := max 1 (2 ^ ((1 - α) / α))

theorem one_le_gboSplitConst (α : ℝ) : 1 ≤ gboSplitConst α := le_max_left _ _

theorem gboSplitConst_pos (α : ℝ) : 0 < gboSplitConst α :=
  zero_lt_one.trans_le (one_le_gboSplitConst α)

/-- `(a + b) ^ (1 / α) ≤ M(α) (a ^ (1 / α) + b ^ (1 / α))` (p. 1436). -/
theorem add_rpow_inv_le_gboSplitConst (hα : 0 < α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / α) ≤ gboSplitConst α * (a ^ (1 / α) + b ^ (1 / α)) := by
  rcases le_or_gt 1 α with h1 | h1
  · refine (Real.rpow_add_le_add_rpow ha hb (by positivity)
      ((div_le_one hα).2 h1)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_gboSplitConst α)
  · have hr : 1 ≤ 1 / α := (one_le_div hα).2 h1.le
    have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hr
    have h' : (a + b) ^ (1 / α) ≤ 2 ^ (1 / α - 1) * (a ^ (1 / α) + b ^ (1 / α)) := by
      exact_mod_cast this
    have he : 1 / α - 1 = (1 - α) / α := by field_simp
    rw [he] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem sqrt_add_le_sqrt_add_sqrt_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a)
    (Real.sqrt_nonneg b)]

/-- `h_{α,L}(a + b) ≤ h_{α,M(α)L}(a) + h_{α,M(α)L}(b)` for `a, b ≥ 0`. -/
theorem gboScale_add_le (hα : 0 < α) (hL : 0 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gboScale α L (a + b) ≤
      gboScale α (gboSplitConst α * L) a + gboScale α (gboSplitConst α * L) b := by
  unfold gboScale
  have h1 := sqrt_add_le_sqrt_add_sqrt_aux ha hb
  have h2 := mul_le_mul_of_nonneg_left (add_rpow_inv_le_gboSplitConst hα ha hb) hL
  nlinarith

/-- `y ^ q ≤ (q / e) ^ q e ^ y` for `y ≥ 0` and `q > 0`. -/
theorem rpow_le_div_exp_one_rpow_mul_exp {q y : ℝ} (hq : 0 < q) (hy : 0 ≤ y) :
    y ^ q ≤ (q / Real.exp 1) ^ q * Real.exp y := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Real.zero_rpow hq.ne']
    positivity
  rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
    Real.exp_le_exp, Real.log_div hq.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (div_pos hy hq)
  rw [Real.log_div hy.ne' hq.ne'] at h
  have h2 : q * (y / q - 1) = y - q := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hq.le]

end Scalar

/-! ### Moments from the GBO norm: Proposition A.4 -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α L : ℝ} {X : Ω → ℝ}

/-- `(∫⁻ (c F) ^ p) ^ (1 / p) = c (∫⁻ F ^ p) ^ (1 / p)` for `c < ∞`, `p > 0`. -/
theorem lintegral_const_mul_rpow_rpow_inv {c : ℝ≥0∞} (hc : c ≠ ⊤) (F : Ω → ℝ≥0∞) {p : ℝ}
    (hp : 0 < p) :
    (∫⁻ ω, (c * F ω) ^ p ∂μ) ^ (1 / p) = c * (∫⁻ ω, F ω ^ p ∂μ) ^ (1 / p) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- If `m ≥ 0` and `E (e ^ m - 1) ≤ 1`, then `E m ^ q ≤ max {q, 1} ^ q` for every `q > 0`. -/
theorem lintegral_rpow_le_of_lintegral_exp_sub_one_le [IsProbabilityMeasure μ] {m : Ω → ℝ}
    (hm0 : ∀ ω, 0 ≤ m ω) (hm : AEMeasurable m μ)
    (h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (m ω) - 1) ∂μ ≤ 1) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (m ω ^ q) ∂μ ≤ ENNReal.ofReal (max q 1 ^ q) := by
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (m ω) - 1)) μ := by fun_prop
  rcases le_or_gt 1 q with hq1 | hq1
  · rw [max_eq_left hq1]
    set c := (q / Real.exp 1) ^ q
    have hc : 0 ≤ c := by positivity
    have hpt : ∀ ω, ENNReal.ofReal (m ω ^ q) ≤
        ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (m ω) - 1) + 1) := by
      intro ω
      have he : 0 ≤ Real.exp (m ω) - 1 := by linarith [Real.add_one_le_exp (m ω), hm0 ω]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add he zero_le_one, ← ENNReal.ofReal_mul hc]
      refine ENNReal.ofReal_le_ofReal ?_
      have := rpow_le_div_exp_one_rpow_mul_exp hq (hm0 ω)
      linarith
    calc ∫⁻ ω, ENNReal.ofReal (m ω ^ q) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (m ω) - 1) + 1) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal c * (∫⁻ ω, ENNReal.ofReal (Real.exp (m ω) - 1) ∂μ + 1) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal c * (1 + 1) := by gcongr
      _ = ENNReal.ofReal (2 * c) := by
          rw [one_add_one_eq_two, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (q ^ q) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have he : 2 ≤ Real.exp q := by
            linarith [Real.add_one_le_exp q]
          have hq0 : 0 < q ^ q := Real.rpow_pos_of_pos hq q
          have hc' : c = q ^ q / Real.exp q := by
            simp only [c]
            rw [Real.div_rpow hq.le (Real.exp_pos 1).le, Real.exp_one_rpow]
          rw [hc', mul_div_assoc', div_le_iff₀ (Real.exp_pos q)]
          nlinarith
  · rw [max_eq_right hq1.le, Real.one_rpow, ENNReal.ofReal_one]
    have hpt : ∀ ω, ENNReal.ofReal (m ω ^ q) ≤
        ENNReal.ofReal q * ENNReal.ofReal (Real.exp (m ω) - 1) + ENNReal.ofReal (1 - q) := by
      intro ω
      have he : 0 ≤ q * (Real.exp (m ω) - 1) :=
        mul_nonneg hq.le (by linarith [Real.add_one_le_exp (m ω), hm0 ω])
      have hq' : 0 ≤ 1 - q := by linarith
      rw [← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_add he hq']
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.geom_mean_le_arith_mean2_weighted hq.le (by linarith : 0 ≤ 1 - q) (hm0 ω)
        zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at this
      nlinarith [Real.add_one_le_exp (m ω)]
    calc ∫⁻ ω, ENNReal.ofReal (m ω ^ q) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal q * ENNReal.ofReal (Real.exp (m ω) - 1) +
            ENNReal.ofReal (1 - q) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal q * ∫⁻ ω, ENNReal.ofReal (Real.exp (m ω) - 1) ∂μ +
            ENNReal.ofReal (1 - q) := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal q * 1 + ENNReal.ofReal (1 - q) := by gcongr
      _ = 1 := by
          rw [mul_one, ← ENNReal.ofReal_add hq.le (by linarith), add_sub_cancel,
            ENNReal.ofReal_one]

/-- `(E (m ^ r) ^ p) ^ (1 / p) ≤ max {r p, 1} ^ r` under `E (e ^ m - 1) ≤ 1`. -/
theorem lintegral_rpow_rpow_inv_le_of_lintegral_exp_sub_one_le [IsProbabilityMeasure μ]
    {m : Ω → ℝ} (hm0 : ∀ ω, 0 ≤ m ω) (hm : AEMeasurable m μ)
    (h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (m ω) - 1) ∂μ ≤ 1) {r p : ℝ} (hr : 0 < r)
    (hp : 0 < p) :
    (∫⁻ ω, ENNReal.ofReal (m ω ^ r) ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (max (r * p) 1 ^ r) := by
  have heq : ∀ ω, ENNReal.ofReal (m ω ^ r) ^ p = ENNReal.ofReal (m ω ^ (r * p)) := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hm0 ω) _) hp.le,
      ← Real.rpow_mul (hm0 ω)]
  simp_rw [heq]
  have hmax : 0 ≤ max (r * p) 1 := le_max_of_le_right zero_le_one
  calc (∫⁻ ω, ENNReal.ofReal (m ω ^ (r * p)) ∂μ) ^ (1 / p)
      ≤ ENNReal.ofReal (max (r * p) 1 ^ (r * p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_rpow_le_of_lintegral_exp_sub_one_le hm0 hm h1
          (mul_pos hr hp)) (by positivity)
    _ = ENNReal.ofReal (max (r * p) 1 ^ r) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul hmax]
        congr 2
        field_simp

/-- The real inequality behind the constant of Proposition A.4:
`max {p / α, 1} ^ (1 / α) ≤ max {1, (1 / α) ^ (1 / α)} p ^ (1 / α)` for `p ≥ 1`. -/
theorem max_div_one_rpow_le (hα : 0 < α) {p : ℝ} (hp : 1 ≤ p) :
    max (1 / α * p) 1 ^ (1 / α) ≤ max 1 ((1 / α) ^ (1 / α)) * p ^ (1 / α) := by
  have hp0 : 0 < p := by linarith
  rcases le_total (1 / α * p) 1 with h | h
  · rw [max_eq_right h, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow hp (by positivity))
  · rw [max_eq_left h, Real.mul_rpow (by positivity) hp0.le]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Proposition A.4** (p. 1427), the first inequality, for an admissible constant
`η > ‖X‖_{Ψ_{α,L}}`. -/
theorem moment_le_of_orliczNorm_psiGBO_lt [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    (hX : AEMeasurable X μ) {η : ℝ} (hη : orliczNorm (psiGBO α L) X μ < ENNReal.ofReal η)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (η * (√p + L * max 1 ((1 / α) ^ (1 / α)) * p ^ (1 / α))) := by
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hη)
  have hp0 : 0 < p := by linarith
  have hadm := lintegral_psiGBO_le_one hα hL (C := η.toNNReal) hη
  simp only [Real.coe_toNNReal _ hη0.le] at hadm
  set m : Ω → ℝ := fun ω => gboLog α L (|X ω| / η)
  have hm0 : ∀ ω, 0 ≤ m ω := fun ω => gboLog_nonneg _ _ _
  have hm : AEMeasurable m μ := (measurable_gboLog hα hL).comp_aemeasurable (by fun_prop)
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (m ω) - 1) ∂μ ≤ 1 := hadm
  have hXm : ∀ ω, |X ω| = η * m ω ^ (1 / 2 : ℝ) + η * L * m ω ^ (1 / α) := by
    intro ω
    have := gboScale_gboLog hα hL (div_nonneg (abs_nonneg (X ω)) hη0.le)
    rw [gboScale, Real.sqrt_eq_rpow] at this
    field_simp at this
    linarith
  set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal η * ENNReal.ofReal (m ω ^ (1 / 2 : ℝ))
  set G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (η * L) * ENNReal.ofReal (m ω ^ (1 / α))
  have hF : AEMeasurable F μ := by fun_prop
  have hG : AEMeasurable G μ := by fun_prop
  have hsum : ∀ ω, ENNReal.ofReal (|X ω| ^ p) = (F + G) ω ^ p := by
    intro ω
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, hXm ω, Pi.add_apply,
      ENNReal.ofReal_add (mul_nonneg hη0.le (Real.rpow_nonneg (hm0 ω) _))
        (mul_nonneg (mul_nonneg hη0.le hL) (Real.rpow_nonneg (hm0 ω) _)),
      ENNReal.ofReal_mul hη0.le, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hsum]
  have hmink := ENNReal.lintegral_Lp_add_le hF hG hp
  have hFb : (∫⁻ ω, F ω ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal η * ENNReal.ofReal (√p) := by
    rw [lintegral_const_mul_rpow_rpow_inv ENNReal.ofReal_ne_top _ hp0]
    refine mul_le_mul_of_nonneg_left ((lintegral_rpow_rpow_inv_le_of_lintegral_exp_sub_one_le hm0
      hm h1 (by norm_num) hp0).trans (ENNReal.ofReal_le_ofReal ?_)) zero_le
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) (max_le (by linarith) hp) (by norm_num)
  have hGb : (∫⁻ ω, G ω ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (η * L) * ENNReal.ofReal (max 1 ((1 / α) ^ (1 / α)) * p ^ (1 / α)) := by
    rw [lintegral_const_mul_rpow_rpow_inv ENNReal.ofReal_ne_top _ hp0]
    exact mul_le_mul_of_nonneg_left ((lintegral_rpow_rpow_inv_le_of_lintegral_exp_sub_one_le hm0
      hm h1 (by positivity) hp0).trans (ENNReal.ofReal_le_ofReal (max_div_one_rpow_le hα hp)))
      zero_le
  refine hmink.trans ((add_le_add hFb hGb).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hη0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Proposition A.4** (p. 1427), the first inequality: if `‖X‖_{Ψ_{α,L}} ≤ δ`, then for every
`p ≥ 1`, `‖X‖_p ≤ δ (√p + L max {1, α ^ (-1 / α)} p ^ (1 / α))`. The paper proves
`‖X‖_p ≤ 2 ‖X‖_{Ψ_{α,L}} (√p + L max {1, α ^ (-1 / α)} p ^ (1 / α))` (p. 1434), which implies
the stated form with `C_*(α) = min {1, α ^ (1 / α)} / 2`; the bound here is half the bound of
the paper's proof (its factor `2` is not needed), and so implies the stated form with twice
the paper's `C_*(α)`. The paper assumes
`L > 0`; `L ≥ 0` suffices. -/
theorem moment_le_of_orliczNorm_psiGBO_le [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    (hX : AEMeasurable X μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hnorm : orliczNorm (psiGBO α L) X μ ≤ ENNReal.ofReal δ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (δ * (√p + L * max 1 ((1 / α) ^ (1 / α)) * p ^ (1 / α))) := by
  have h := le_ofReal_of_forall_pos
    (g := fun ε => (δ + ε) * (√p + L * max 1 ((1 / α) ^ (1 / α)) * p ^ (1 / α)))
    (by fun_prop) fun ε hε =>
      moment_le_of_orliczNorm_psiGBO_lt hα hL hX (hnorm.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))) hp
  simpa using h

/-- **Proposition A.4** (p. 1427), the first inequality in the paper's form, with
`C_*(α) = min {1, α ^ (1 / α)}` (twice the paper's constant):
`‖X‖_p ≤ max {1, α ^ (-1 / α)} δ (√p + L p ^ (1 / α))` for `p ≥ 1` when `‖X‖_{Ψ_{α,L}} ≤ δ`. -/
theorem moment_le_max_mul_of_orliczNorm_psiGBO_le [IsProbabilityMeasure μ] (hα : 0 < α)
    (hL : 0 ≤ L) (hX : AEMeasurable X μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hnorm : orliczNorm (psiGBO α L) X μ ≤ ENNReal.ofReal δ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (max 1 ((1 / α) ^ (1 / α)) * δ * (√p + L * p ^ (1 / α))) := by
  refine (moment_le_of_orliczNorm_psiGBO_le hα hL hX hδ hnorm hp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hM : 1 ≤ max 1 ((1 / α) ^ (1 / α)) := le_max_left _ _
  have h1 : √p ≤ max 1 ((1 / α) ^ (1 / α)) * √p :=
    le_mul_of_one_le_left (Real.sqrt_nonneg p) hM
  have h2 : 0 ≤ L * p ^ (1 / α) := mul_nonneg hL (Real.rpow_nonneg (by linarith) _)
  nlinarith

end Moments

/-! ### The quasi-triangle inequality: Proposition A.5 -/

section Sums

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α L : ℝ}

/-- Minkowski's inequality for finite sums of `[0, ∞]`-valued functions,
`‖∑ Fᵢ‖_p ≤ ∑ ‖Fᵢ‖_p` for `p ≥ 1`. -/
theorem lintegral_finsetSum_rpow_rpow_inv_le {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ≥0∞}
    (hF : ∀ i ∈ s, AEMeasurable (F i) μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, (∑ i ∈ s, F i ω) ^ p ∂μ) ^ (1 / p) ≤ ∑ i ∈ s, (∫⁻ ω, F i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp [ENNReal.zero_rpow_of_pos hp0, hp0]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : AEMeasurable (fun ω => ∑ i ∈ s, F i ω) μ :=
      Finset.aemeasurable_fun_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    calc (∫⁻ ω, (F a ω + ∑ i ∈ s, F i ω) ^ p ∂μ) ^ (1 / p)
        ≤ (∫⁻ ω, F a ω ^ p ∂μ) ^ (1 / p) + (∫⁻ ω, (∑ i ∈ s, F i ω) ^ p ∂μ) ^ (1 / p) :=
          ENNReal.lintegral_Lp_add_le (hF a (Finset.mem_insert_self a s)) hs hp
      _ ≤ _ := add_le_add le_rfl (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- **Proposition A.5** (p. 1427) for `α ≥ 1`: the GBO norm satisfies the triangle inequality,
`‖∑ Xᵢ‖_{Ψ_{α,L}} ≤ ∑ ‖Xᵢ‖_{Ψ_{α,L}}` for possibly dependent `Xᵢ` (`Q_α = 1`). The paper's
proof covers `α > 1`; the statement includes `α = 1`, which the same argument covers. No
probability measure is needed. -/
theorem orliczNorm_psiGBO_finsetSum_le (hα : 1 ≤ α) (hL : 0 ≤ L) {ι : Type*} (s : Finset ι)
    {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ) :
    orliczNorm (psiGBO α L) (fun ω => ∑ i ∈ s, X i ω) μ ≤
      ∑ i ∈ s, orliczNorm (psiGBO α L) (X i) μ := by
  have hY := isYoung_psiGBO hα hL
  calc orliczNorm (psiGBO α L) (fun ω => ∑ i ∈ s, X i ω) μ
      ≤ orliczNormENN (psiGBO α L) (fun ω => ∑ i ∈ s, ‖X i ω‖ₑ) μ :=
        hY.orliczNormENN_mono fun ω => eNorm_sum_le s fun i => X i ω
    _ ≤ ∑ i ∈ s, orliczNormENN (psiGBO α L) (fun ω => ‖X i ω‖ₑ) μ :=
        hY.orliczNormENN_sum_le s fun i hi => (hX i hi).enorm
    _ = ∑ i ∈ s, orliczNorm (psiGBO α L) (X i) μ := rfl

/-- The GBO norm of the zero variable is zero. -/
theorem orliczNorm_psiGBO_zero_fun (hα : 0 < α) (hL : 0 ≤ L) :
    orliczNorm (psiGBO α L) (fun _ => (0 : ℝ)) μ = 0 := by
  refine le_antisymm (ENNReal_le_of_forall_coe_gt fun r hr => ?_) bot_le
  have hr0 : 0 < r := by exact_mod_cast hr
  exact orliczNorm_le_of_lintegral hr0 (by simp [psiGBO_zero hα hL])

/-- **Proposition A.5** (p. 1427) for every `α > 0`: for possibly dependent `X₁, …, X_k`,
`‖∑ Xᵢ‖_{Ψ_{α,L}} ≤ Q ∑ ‖Xᵢ‖_{Ψ_{α,L}}` with
`Q = e max {2, 4 ^ (1 / α) max {1, α ^ (-1 / α)}}`, independent of `k`. For `α < 1`,
`Q = e (4 / α) ^ (1 / α)`, half the paper's `Q_α = 2e (4 / α) ^ (1 / α)`; the proof is the
paper's (Proposition A.4 in both directions and Minkowski's inequality), with the sharper first
inequality of Proposition A.4 proved here. For `α ≥ 1`, `orliczNorm_psiGBO_finsetSum_le` gives
`Q = 1`. -/
theorem orliczNorm_psiGBO_finsetSum_le_mul [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ) :
    orliczNorm (psiGBO α L) (fun ω => ∑ i ∈ s, X i ω) μ ≤
      ENNReal.ofReal (Real.exp 1 * max 2 (4 ^ (1 / α) * max 1 ((1 / α) ^ (1 / α)))) *
        ∑ i ∈ s, orliczNorm (psiGBO α L) (X i) μ := by
  classical
  set M := max 1 ((1 / α) ^ (1 / α))
  set κ := max 2 (4 ^ (1 / α) * M)
  have hM : 1 ≤ M := le_max_left _ _
  have hκ : 0 < κ := lt_of_lt_of_le two_pos (le_max_left _ _)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty, mul_zero, nonpos_iff_eq_zero]
    exact orliczNorm_psiGBO_zero_fun hα hL
  by_cases hfin : ∀ i ∈ s, orliczNorm (psiGBO α L) (X i) μ < ⊤
  swap
  · obtain ⟨i, hi, htop⟩ : ∃ i ∈ s, ¬ orliczNorm (psiGBO α L) (X i) μ < ⊤ := by
      by_contra hc
      exact hfin fun i hi => by
        by_contra h
        exact hc ⟨i, hi, h⟩
    have : ∑ i ∈ s, orliczNorm (psiGBO α L) (X i) μ = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨i, hi, not_lt_top_iff.1 htop⟩
    rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set a : ι → ℝ := fun i => (orliczNorm (psiGBO α L) (X i) μ).toReal
  have hrhs : ENNReal.ofReal (Real.exp 1 * κ) * ∑ i ∈ s, orliczNorm (psiGBO α L) (X i) μ =
      ENNReal.ofReal (Real.exp 1 * κ * (∑ i ∈ s, a i + s.card * 0)) := by
    have hne : ∑ i ∈ s, orliczNorm (psiGBO α L) (X i) μ ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun i hi => (hfin i hi).ne
    rw [mul_zero, add_zero, ← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_sum fun i hi => (hfin i hi).ne]
  rw [hrhs]
  refine le_ofReal_of_forall_pos (g := fun ε => Real.exp 1 * κ * (∑ i ∈ s, a i + s.card * ε))
    (by fun_prop) fun ε hε => ?_
  set D := ∑ i ∈ s, a i + s.card * ε
  have hD : D = ∑ i ∈ s, (a i + ε) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hD0 : 0 < D := by
    rw [hD]
    exact Finset.sum_pos (fun i _ => by positivity) hs
  have hS : AEMeasurable (fun ω => ∑ i ∈ s, X i ω) μ :=
    Finset.aemeasurable_fun_sum s hX
  have hmom : ∀ p : ℝ, 1 ≤ p →
      (∫⁻ ω, ENNReal.ofReal (|∑ i ∈ s, X i ω| ^ p) ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (D * √p + L * M * D * p ^ (1 / α)) := by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hpt : ∀ ω, ENNReal.ofReal (|∑ i ∈ s, X i ω| ^ p) ≤
        (∑ i ∈ s, ENNReal.ofReal |X i ω|) ^ p := by
      intro ω
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _))
        hp0.le
    calc (∫⁻ ω, ENNReal.ofReal (|∑ i ∈ s, X i ω| ^ p) ∂μ) ^ (1 / p)
        ≤ (∫⁻ ω, (∑ i ∈ s, ENNReal.ofReal |X i ω|) ^ p ∂μ) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
      _ ≤ ∑ i ∈ s, (∫⁻ ω, ENNReal.ofReal |X i ω| ^ p ∂μ) ^ (1 / p) :=
          lintegral_finsetSum_rpow_rpow_inv_le s (fun i hi =>
            ENNReal.measurable_ofReal.comp_aemeasurable
              (continuous_abs.measurable.comp_aemeasurable (hX i hi))) hp
      _ ≤ ∑ i ∈ s, ENNReal.ofReal ((a i + ε) * (√p + L * M * p ^ (1 / α))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
          exact moment_le_of_orliczNorm_psiGBO_le hα hL (hX i hi) (by positivity)
            (lt_ofReal_toReal_add (hfin i hi) hε).le hp
      _ = ENNReal.ofReal (D * √p + L * M * D * p ^ (1 / α)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          congr 1
          rw [hD, ← Finset.sum_mul]
          ring
  have heq : ∀ t : ℝ, Real.exp 1 * D * (√t + L * M * t ^ (1 / α)) =
      Real.exp 1 * (D * √t + L * M * D * t ^ (1 / α)) := fun t => by ring
  have := orliczNorm_psiGBO_le_of_tail (L := L * M) (L' := L) (δ := Real.exp 1 * D)
    (A := Real.exp 1) (r := 4) (κ := κ) hα hL (mul_pos (Real.exp_pos 1) hD0)
    (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9])
    ((show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]).le.trans
      (le_max_left _ _))
    (by
      have : 4 ^ (1 / α) * (L * M) = (4 ^ (1 / α) * M) * L := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hL) hS (fun t ht => by
      simp_rw [heq]
      exact meas_ge_le_of_moment_growth hD0 (by positivity) hS hmom ht.le)
  refine this.trans_eq (congrArg ENNReal.ofReal (by ring))

end Sums

/-! ### Maximal inequalities: Propositions A.6 and A.7 -/

section Maximal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α L : ℝ}

/-- **Proposition A.6** (p. 1428), norm bound, corrected. Let `X_j`, `j ∈ ι`, be `N ≥ 1`
possibly dependent variables with `‖X_j‖_{Ψ_{α,L}} ≤ Δ` and `X_N^* = max_j |X_j|`. Then
`‖X_N^*‖_{Ψ_{α,M(α)L}} ≤ max {√3, 3 ^ (1 / α)} Δ (1 + h(log N) / h(log 2))` with
`h = h_{α,M(α)L}`, `h(u) = √u + M(α) L u ^ (1 / α)`. The paper's bound
`Δ Q_α (√3 + √(log N) + M(α) L (log N) ^ (1 / α))` in `Ψ_{α,K(α)L}` rests on the unproved
`‖c₀‖_{Ψ_{α,K(α)L}} ≤ c₀` for a constant `c₀` (see the module notes). The proof here applies
the converse of Proposition A.3 directly to the tail bound of Proposition A.6. The paper assumes
`L > 0`; `L ≥ 0` suffices. -/
theorem orliczNorm_psiGBO_iSup_abs_le [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) μ)
    {Δ : ℝ} (hΔ : 0 < Δ) (hnorm : ∀ j, orliczNorm (psiGBO α L) (X j) μ ≤ ENNReal.ofReal Δ) :
    orliczNorm (psiGBO α (gboSplitConst α * L)) (fun ω => ⨆ j, |X j ω|) μ ≤
      ENNReal.ofReal (max √3 (3 ^ (1 / α)) * Δ *
        (1 + gboScale α (gboSplitConst α * L) (Real.log (Fintype.card ι)) /
          gboScale α (gboSplitConst α * L) (Real.log 2))) := by
  set L' := gboSplitConst α * L
  have hL' : 0 ≤ L' := mul_nonneg (gboSplitConst_pos α).le hL
  set h := gboScale α L'
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh2 : 0 < h (Real.log 2) := by
    have := gboScale_strictMono hα hL' le_rfl hlog2
    rwa [gboScale_zero hα] at this
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlogN : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg (by exact_mod_cast
    Fintype.card_pos)
  have hc0 : 0 ≤ h (Real.log (Fintype.card ι)) := gboScale_nonneg hL' hlogN
  set δ := Δ * (1 + h (Real.log (Fintype.card ι)) / h (Real.log 2))
  have hδ : 0 < δ := mul_pos hΔ (by positivity)
  have hmax : AEMeasurable (fun ω => ⨆ j, |X j ω|) μ := AEMeasurable.iSup fun j =>
    continuous_abs.measurable.comp_aemeasurable (hX j)
  have htail : ∀ t : ℝ, 0 < t →
      μ {ω | δ * (√t + L' * t ^ (1 / α)) ≤ |(⨆ j, |X j ω|)|} ≤
        ENNReal.ofReal (2 * Real.exp (-t)) := by
    intro t ht
    rcases le_or_gt t (Real.log 2) with htl | htl
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      have : Real.exp (-Real.log 2) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_neg, Real.exp_log two_pos] at this
      linarith
    have hht : h (Real.log 2) ≤ h t := gboScale_mono hα hL' hlog2.le htl.le
    have hsub : {ω | δ * (√t + L' * t ^ (1 / α)) ≤ |(⨆ j, |X j ω|)|} ⊆
        {ω | ∃ j ∈ (Finset.univ : Finset ι), Δ * (√(t + Real.log (Finset.univ : Finset ι).card)
          + L * (t + Real.log (Finset.univ : Finset ι).card) ^ (1 / α)) ≤ |X j ω|} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => |X j ω|)
      refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [Finset.card_univ]
      have hsplit := gboScale_add_le hα hL ht.le hlogN
      have hle : h (Real.log (Fintype.card ι)) ≤
          h (Real.log (Fintype.card ι)) / h (Real.log 2) * h t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hh2]
        exact mul_le_mul_of_nonneg_left hht hc0
      have h1 : |(⨆ j, |X j ω|)| = |X j ω| := by
        rw [← hj, abs_abs]
      rw [h1] at hω
      change δ * h t ≤ |X j ω| at hω
      change Δ * gboScale α L (t + Real.log (Fintype.card ι)) ≤ |X j ω|
      calc Δ * gboScale α L (t + Real.log (Fintype.card ι))
          ≤ Δ * (h t + h (Real.log (Fintype.card ι))) :=
            mul_le_mul_of_nonneg_left hsplit hΔ.le
        _ ≤ Δ * (h t + h (Real.log (Fintype.card ι)) / h (Real.log 2) * h t) :=
            mul_le_mul_of_nonneg_left (by linarith) hΔ.le
        _ = δ * h t := by ring
        _ ≤ |X j ω| := hω
    exact (measure_mono hsub).trans (meas_exists_ge_le_of_orliczNorm_psiGBO_le hα hL
      Finset.univ_nonempty (fun j _ => hX j) hΔ (fun j _ => hnorm j) ht.le)
  have := orliczNorm_psiGBO_le_of_tail (L := L') (L' := L') (δ := δ) (A := 2) (r := 3)
    (κ := max √3 (3 ^ (1 / α))) hα hL' hδ zero_le_two (by norm_num) (le_max_left _ _)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hL') hmax htail
  refine this.trans_eq (congrArg ENNReal.ofReal (by ring))

/-- `∑_{k < n} 1 / (k + 2) ^ 2 ≤ 1 - 1 / (n + 1)`. -/
theorem sum_range_one_div_add_two_sq_le (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast
    linarith

/-- `∑_{k ≥ 0} 1 / (k + 2) ^ 2 ≤ 1` (in fact `= π² / 6 - 1`). -/
theorem tsum_ofReal_one_div_add_two_sq_le :
    ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) ≤ 1 := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ((sum_range_one_div_add_two_sq_le n).trans ?_)
  have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- **Proposition A.7** (p. 1428), corrected. Let `X₀, X₁, …` be possibly dependent variables
with `‖X_k‖_{Ψ_{α,L}} ≤ δ_k` and `δ_k > 0`. With `h = h_{α,M(α)L}` and `b_k = 2 log (k + 2)`
(the paper's index is `k + 1`), the variable `W = sup_k |X_k| / (δ_k h(b_k))` satisfies
`‖W‖_{Ψ_{α,M(α)L}} ≤ max {√3, 3 ^ (1 / α)} (1 + 1 / h(log 2))`. Since `h(log 2) ≥ √(log 2)`,
the constant is at most `2.21 max {√3, 3 ^ (1 / α)}`.

The paper states the bound `2.5 Q_α` in `Ψ_{α,c(α)M(α)L}` for
`sup_k |X_k| / (√2 ‖X_k‖ Ψ⁻¹_{α,S(α)L}(k))` with `S(α) = 2 ^ (1 / α) M(α) / 2`, whose
denominators are smaller than `δ_k h(b_k)` by a factor up to `√2`; its proof (p. 1437) controls
the denominators used here and also uses `‖1‖_{Ψ_{α,L}} ≤ 1`, which fails when
`h_{α,L}(log 2) < 1` (see the module notes). The denominator here equals
`√2 δ_k Ψ⁻¹_{α,S'L}(k + 1)` with `S' = 2 ^ (1 / α) M(α) / √2`. `W` is the supremum in `ℝ`
(by convention `0` where the family is unbounded); the set where the family is unbounded is
`μ`-null by the same union bound, so the convention does not weaken the result. The paper
assumes `L > 0`; `L ≥ 0` suffices. -/
theorem orliczNorm_psiGBO_iSup_div_le [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) μ) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k)
    (hnorm : ∀ k, orliczNorm (psiGBO α L) (X k) μ ≤ ENNReal.ofReal (δ k)) :
    orliczNorm (psiGBO α (gboSplitConst α * L)) (fun ω => ⨆ k : ℕ, |X k ω| /
        (δ k * gboScale α (gboSplitConst α * L) (2 * Real.log ((k : ℝ) + 2)))) μ ≤
      ENNReal.ofReal (max √3 (3 ^ (1 / α)) *
        (1 + 1 / gboScale α (gboSplitConst α * L) (Real.log 2))) := by
  set L' := gboSplitConst α * L
  have hL' : 0 ≤ L' := mul_nonneg (gboSplitConst_pos α).le hL
  set h := gboScale α L'
  set b : ℕ → ℝ := fun k => 2 * Real.log ((k : ℝ) + 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh2 : 0 < h (Real.log 2) := by
    have := gboScale_strictMono hα hL' le_rfl hlog2
    rwa [gboScale_zero hα] at this
  have hb : ∀ k, 2 * Real.log 2 ≤ b k := fun k => by
    have : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log two_pos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    simp only [b]
    linarith
  have hb0 : ∀ k, 0 ≤ b k := fun k => by linarith [hb k]
  have hhb : ∀ k, 1 ≤ h (b k) := by
    intro k
    have h1 : 1 ≤ √(b k) := by
      refine Real.one_le_sqrt.2 ?_
      linarith [hb k, Real.log_two_gt_d9]
    exact h1.trans (sqrt_le_gboScale hL' (hb0 k))
  set W : Ω → ℝ := fun ω => ⨆ k : ℕ, |X k ω| / (δ k * h (b k))
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω =>
    Real.iSup_nonneg fun k => div_nonneg (abs_nonneg _) (mul_nonneg (hδ k).le (by
      linarith [hhb k]))
  have hWm : AEMeasurable W μ := AEMeasurable.iSup fun k =>
    (continuous_abs.measurable.comp_aemeasurable (hX k)).div_const _
  set δ' := 1 + 1 / h (Real.log 2)
  have hδ' : 0 < δ' := by positivity
  have htail : ∀ t : ℝ, 0 < t →
      μ {ω | δ' * (√t + L' * t ^ (1 / α)) ≤ |W ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    intro t ht
    rcases le_or_gt t (Real.log 2) with htl | htl
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      have : Real.exp (-Real.log 2) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_neg, Real.exp_log two_pos] at this
      linarith
    have hht : h (Real.log 2) < h t := gboScale_strictMono hα hL' hlog2.le htl
    have hhpos : 0 < h t := hh2.trans hht
    have hsub : {ω | δ' * (√t + L' * t ^ (1 / α)) ≤ |W ω|} ⊆
        ⋃ k : ℕ, {ω | δ k * (√(t + b k) + L * (t + b k) ^ (1 / α)) ≤ |X k ω|} := by
      intro ω hω
      simp only [mem_ofPred_eq, abs_of_nonneg (hW0 ω)] at hω
      change δ' * h t ≤ W ω at hω
      have hlt : 1 + h t < W ω := by
        have : 1 < h t / h (Real.log 2) := (one_lt_div hh2).2 hht
        calc 1 + h t < h t / h (Real.log 2) + h t := by linarith
          _ = δ' * h t := by simp only [δ']; field_simp; ring
          _ ≤ W ω := hω
      have hbdd : BddAbove (Set.range fun k : ℕ => |X k ω| / (δ k * h (b k))) := by
        by_contra hnb
        have : W ω = 0 := Real.iSup_of_not_bddAbove hnb
        linarith [hhpos]
      obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
      refine mem_iUnion.2 ⟨k, ?_⟩
      simp only [mem_ofPred_eq]
      have hd : 0 < δ k * h (b k) := mul_pos (hδ k) (by linarith [hhb k])
      rw [lt_div_iff₀ hd] at hk
      have hsplit := gboScale_add_le hα hL ht.le (hb0 k)
      change δ k * gboScale α L (t + b k) ≤ |X k ω|
      have h3 : h t + h (b k) ≤ (1 + h t) * h (b k) := by
        nlinarith [hhb k, hhpos]
      calc δ k * gboScale α L (t + b k) ≤ δ k * (h t + h (b k)) :=
            mul_le_mul_of_nonneg_left hsplit (hδ k).le
        _ ≤ δ k * ((1 + h t) * h (b k)) := mul_le_mul_of_nonneg_left h3 (hδ k).le
        _ = (1 + h t) * (δ k * h (b k)) := by ring
        _ ≤ |X k ω| := hk.le
    have hterm : ∀ k : ℕ, μ {ω | δ k * (√(t + b k) + L * (t + b k) ^ (1 / α)) ≤ |X k ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-t)) * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) := by
      intro k
      refine (meas_ge_le_of_orliczNorm_psiGBO_le hα hL (hX k) (hδ k) (hnorm k)
        (by linarith [hb0 k])).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      simp only [b]
      rw [show -(t + 2 * Real.log ((k : ℝ) + 2)) = -t + -Real.log (((k : ℝ) + 2) ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_add, Real.exp_neg (Real.log _),
        Real.exp_log (by positivity)]
      ring
    calc μ {ω | δ' * (√t + L' * t ^ (1 / α)) ≤ |W ω|}
        ≤ μ (⋃ k : ℕ, {ω | δ k * (√(t + b k) + L * (t + b k) ^ (1 / α)) ≤ |X k ω|}) :=
          measure_mono hsub
      _ ≤ ∑' k : ℕ, μ {ω | δ k * (√(t + b k) + L * (t + b k) ^ (1 / α)) ≤ |X k ω|} :=
          measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-t)) *
            ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 * Real.exp (-t)) *
            ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (2 * Real.exp (-t)) * 1 :=
          mul_le_mul_of_nonneg_left tsum_ofReal_one_div_add_two_sq_le zero_le
      _ = ENNReal.ofReal (2 * Real.exp (-t)) := mul_one _
  have := orliczNorm_psiGBO_le_of_tail (L := L') (L' := L') (δ := δ') (A := 2) (r := 3)
    (κ := max √3 (3 ^ (1 / α))) hα hL' hδ' zero_le_two (by norm_num) (le_max_left _ _)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hL') hWm htail
  exact this

end Maximal

/-! ### Non-vacuity -/

section Examples

/-- The constant `1` on a one-point space has GBO norm at most `2e` for `α = 1 / 2`,
`L = 8` (Proposition C.1). -/
private theorem orliczNorm_psiGBO_one_le :
    orliczNorm (psiGBO (1 / 2) (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1)))
      (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) ≤ ENNReal.ofReal (2 * Real.exp 1 * 1) :=
  orliczNorm_psiGBO_le_of_moment (by norm_num) one_pos zero_le_one aemeasurable_const
    fun p hp => by
      rw [lintegral_dirac]
      simp only [abs_one, Real.one_rpow, ENNReal.ofReal_one, ENNReal.one_rpow]
      refine ENNReal.one_le_ofReal.2 ?_
      have h1 : 1 ≤ √p := Real.one_le_sqrt.2 hp
      have h2 : 0 ≤ p ^ (1 / (1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      linarith

/-- Proposition A.4 (first inequality) applies to the constant `1`. -/
example (p : ℝ) (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (|(fun _ : Unit => (1 : ℝ)) ω| ^ p) ∂(Measure.dirac ())) ^ (1 / p) ≤
      ENNReal.ofReal (2 * Real.exp 1 * 1 * (√p + 4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1) *
        max 1 ((1 / (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))) * p ^ (1 / (1 / 2 : ℝ)))) :=
  moment_le_of_orliczNorm_psiGBO_le (by norm_num) (by positivity) aemeasurable_const
    (by positivity) orliczNorm_psiGBO_one_le hp

/-- Proposition A.6 applies to two copies of the constant `1`. -/
example :
    orliczNorm (psiGBO (1 / 2) (gboSplitConst (1 / 2) * (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1))))
      (fun ω => ⨆ j : Fin 2, |(fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) j ω|)
      (Measure.dirac ()) ≤ ENNReal.ofReal (max √3 (3 ^ (1 / (1 / 2 : ℝ))) *
        (2 * Real.exp 1 * 1) * (1 + gboScale (1 / 2) (gboSplitConst (1 / 2) *
          (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1))) (Real.log (Fintype.card (Fin 2))) /
          gboScale (1 / 2) (gboSplitConst (1 / 2) * (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1)))
            (Real.log 2))) :=
  orliczNorm_psiGBO_iSup_abs_le (by norm_num) (by positivity) (fun _ => aemeasurable_const)
    (by positivity) fun _ => orliczNorm_psiGBO_one_le

/-- Proposition A.7 applies to the constant sequence `1`. -/
example :
    orliczNorm (psiGBO (1 / 2) (gboSplitConst (1 / 2) * (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1))))
      (fun ω => ⨆ k : ℕ, |(fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) k ω| /
        ((2 * Real.exp 1 * 1) * gboScale (1 / 2) (gboSplitConst (1 / 2) *
          (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1))) (2 * Real.log ((k : ℝ) + 2))))
      (Measure.dirac ()) ≤ ENNReal.ofReal (max √3 (3 ^ (1 / (1 / 2 : ℝ))) *
        (1 + 1 / gboScale (1 / 2) (gboSplitConst (1 / 2) *
          (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1))) (Real.log 2))) :=
  orliczNorm_psiGBO_iSup_div_le (by norm_num) (by positivity) (fun _ => aemeasurable_const)
    (fun _ => by positivity) fun _ => orliczNorm_psiGBO_one_le

/-- Proposition A.5 for `α = 1 / 2` applies to two copies of the constant `1`, with a finite
right side. -/
example :
    orliczNorm (psiGBO (1 / 2) (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1)))
      (fun ω => ∑ i : Fin 2, (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) i ω) (Measure.dirac ()) ≤
      ENNReal.ofReal (Real.exp 1 * max 2 (4 ^ (1 / (1 / 2 : ℝ)) *
        max 1 ((1 / (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))))) *
        ∑ _i : Fin 2, ENNReal.ofReal (2 * Real.exp 1 * 1) :=
  (orliczNorm_psiGBO_finsetSum_le_mul (by norm_num) (by positivity) Finset.univ
    fun _ _ => aemeasurable_const).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => orliczNorm_psiGBO_one_le) zero_le)

/-- The triangle inequality (Proposition A.5, `α ≥ 1`) applies to any finite family. -/
example (s : Finset ℕ) :
    orliczNorm (psiGBO 1 1) (fun ω => ∑ i ∈ s, (fun (i : ℕ) (_ : Unit) => (i : ℝ)) i ω)
      (Measure.dirac ()) ≤
      ∑ i ∈ s, orliczNorm (psiGBO 1 1) ((fun (i : ℕ) (_ : Unit) => (i : ℝ)) i)
        (Measure.dirac ()) :=
  orliczNorm_psiGBO_finsetSum_le le_rfl zero_le_one s fun _ _ => aemeasurable_const

end Examples

end EmpiricalProcess
