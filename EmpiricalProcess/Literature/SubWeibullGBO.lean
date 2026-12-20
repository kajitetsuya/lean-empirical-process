/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.SubWeibull
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The generalized Bernstein–Orlicz norm

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Definition 2.3 (p. 1395) fixes `α > 0`, `L ≥ 0` and defines `Ψ_{α,L}` through its inverse
`Ψ_{α,L}⁻¹(t) = √(log (1 + t)) + L (log (1 + t)) ^ (1 / α)` for `t ≥ 0` (display (2.5)). The
generalized Bernstein–Orlicz (GBO) norm is `‖X‖_{Ψ_{α,L}}`, the `g`-Orlicz "norm" of
Definition 2.1 with `g = Ψ_{α,L}`; here it is `orliczNorm (psiGBO α L) X μ`.

`Ψ_{α,L}` has no closed form. It is written here as `Ψ_{α,L}(x) = exp (G(x)) - 1`, where
`G = gboLog α L` is the inverse of the increasing bijection `h(u) = √u + L u ^ (1 / α)` of
`[0, ∞)` (`gboScale α L`), defined as `G(x) = sup {u ≥ 0 : h(u) ≤ x}`; then
`Ψ_{α,L}⁻¹(t) = h(log (1 + t))`, and the only property used is the Galois connection
`t ≤ Ψ_{α,L}(x) ↔ Ψ_{α,L}⁻¹(t) ≤ x` for `t, x ≥ 0` (`le_psiGBO_iff`).

## Main results

* `psiGBO`, `psiGBOInv`: Definition 2.3; `le_psiGBO_iff`; `orliczNorm_psiGBO_zero_eq`:
  `Ψ_{α,0} = ψ_2`, so the GBO norm with `L = 0` is the sub-Gaussian norm.
* `orliczNorm_psiGBO_le_phiGBO`, `orliczNorm_phiGBO_le_two_mul`: Proposition A.1 (pp. 1426–1427),
  `‖X‖_{Ψ_{α,L}} ≤ ‖X‖_{φ_{α,L}} ≤ 2 ‖X‖_{Ψ_{α,L}}` with
  `φ_{α,L}(x) = exp (min {x², (x / L) ^ α}) - 1`.
* `orliczNorm_psiGBO_mono_ae`, `orliczNorm_psiGBO_anti_L`: Proposition A.2 (p. 1427). Part (b)
  is printed as `‖X‖_{Ψ_{α,L}} ≤ ‖X‖_{Ψ_{α,K}}` for `L ≤ K`; its proof (p. 1433) shows, and the
  formal statement is, the reverse `‖X‖_{Ψ_{α,K}} ≤ ‖X‖_{Ψ_{α,L}}`. The printed direction is
  false: for `L = 0` it would bound the sub-Gaussian norm by a GBO norm.
* `meas_ge_le_of_orliczNorm_psiGBO_lt`, `meas_ge_le_of_orliczNorm_psiGBO_le`: the tail bound
  (A.1) of Proposition A.3 (p. 1427),
  `P(|X| ≥ δ (√t + L t ^ (1 / α))) ≤ 2 e^{-t}`.
* `orliczNorm_psiGBO_le_of_tail`: a general converse; its instances are the converse half of
  Proposition A.3 (`orliczNorm_psiGBO_le_of_tail_two`), the second inequality of
  Proposition A.4 (`orliczNorm_psiGBO_le_of_moment_sup`) and Proposition C.1 (p. 1435,
  `orliczNorm_psiGBO_le_of_moment`).
* `orliczNorm_psiGBO_add_le`: a quasi-triangle inequality (a two-term form of Proposition A.5,
  p. 1427, with the constant `max {√5, 5 ^ (1 / α)}` of the proof here).
* `meas_exists_ge_le_of_orliczNorm_psiGBO_le`: the tail bound of Proposition A.6 (p. 1427) for
  finite maxima.

## Implementation notes

* The paper's tail bound (A.1) is stated for `δ = ‖X‖_{Ψ_{α,L}}`; for `δ = 0` it fails at
  `t > log 2` (`P(|X| ≥ 0) = 1`). The formal statement takes any `δ > 0` with
  `‖X‖_{Ψ_{α,L}} ≤ δ`, which covers `δ = ‖X‖_{Ψ_{α,L}} ∈ (0, ∞)`.
* The first inequality of Proposition A.4 (moments from the norm), Proposition A.5 for `k`
  summands (with the triangle inequality for `α ≥ 1`), a corrected norm bound for Proposition
  A.6 and a corrected Proposition A.7 are in `EmpiricalProcess.Literature.SubWeibullMaximal`.
  Not formalized: §A.1.
* The norm bound of Proposition A.6 has a gap in its proof (p. 1436): it uses
  `‖c₀‖_{Ψ_{α,KL}} ≤ c₀` for the constant `c₀ = Δ (√(log N) + M(α) L (log N) ^ (1 / α))`, but
  `‖c₀‖_{Ψ_{α,KL}} = c₀ / (√(log 2) + K L (log 2) ^ (1 / α))`, which exceeds `c₀` when
  `√(log 2) + K L (log 2) ^ (1 / α) < 1`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

/-! ### The functions `h_{α,L}`, `Ψ_{α,L}⁻¹`, `Ψ_{α,L}` and `φ_{α,L}` -/

/-- `h_{α,L}(u) = √u + L u ^ (1 / α)`, so that `Ψ_{α,L}⁻¹(t) = h_{α,L}(log (1 + t))` in
(2.5) (p. 1395). -/
noncomputable def gboScale (α L u : ℝ) : ℝ := √u + L * u ^ (1 / α)

/-- `Ψ_{α,L}⁻¹(t) = √(log (1 + t)) + L (log (1 + t)) ^ (1 / α)`, display (2.5) (p. 1395). -/
noncomputable def psiGBOInv (α L t : ℝ) : ℝ := gboScale α L (Real.log (1 + t))

/-- The inverse of `h_{α,L}` on `[0, ∞)`: `G(x) = sup {u ≥ 0 : √u + L u ^ (1 / α) ≤ x}`
(`0` for `x < 0`). -/
noncomputable def gboLog (α L x : ℝ) : ℝ := sSup {u : ℝ | 0 ≤ u ∧ gboScale α L u ≤ x}

/-- **Definition 2.3** (p. 1395): `Ψ_{α,L}(x) = exp (G(x)) - 1`, the inverse of the function
`Ψ_{α,L}⁻¹` of (2.5) on `[0, ∞)` (`le_psiGBO_iff`). -/
noncomputable def psiGBO (α L x : ℝ) : ℝ := Real.exp (gboLog α L x) - 1

/-- `φ_{α,L}(x) = exp (min {x², (x / L) ^ α}) - 1`, Proposition A.1 (p. 1426). -/
noncomputable def phiGBO (α L x : ℝ) : ℝ := Real.exp (min (x ^ 2) ((x / L) ^ α)) - 1

section Scalar

variable {α L : ℝ}

theorem gboScale_zero (hα : 0 < α) (L : ℝ) : gboScale α L 0 = 0 := by
  rw [gboScale, Real.sqrt_zero, Real.zero_rpow (one_div_pos.2 hα).ne', mul_zero, add_zero]

theorem sqrt_le_gboScale (hL : 0 ≤ L) {u : ℝ} (hu : 0 ≤ u) : √u ≤ gboScale α L u :=
  le_add_of_nonneg_right (mul_nonneg hL (Real.rpow_nonneg hu _))

theorem mul_rpow_le_gboScale {u : ℝ} : L * u ^ (1 / α) ≤ gboScale α L u :=
  le_add_of_nonneg_left (Real.sqrt_nonneg u)

theorem gboScale_nonneg (hL : 0 ≤ L) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gboScale α L u :=
  (Real.sqrt_nonneg _).trans (sqrt_le_gboScale hL hu)

theorem gboScale_mono (hα : 0 < α) (hL : 0 ≤ L) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    gboScale α L u ≤ gboScale α L v :=
  add_le_add (Real.sqrt_le_sqrt huv)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv (one_div_pos.2 hα).le) hL)

theorem gboScale_strictMono (hα : 0 < α) (hL : 0 ≤ L) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    gboScale α L u < gboScale α L v :=
  add_lt_add_of_lt_of_le (Real.sqrt_lt_sqrt hu huv)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv.le (one_div_pos.2 hα).le) hL)

theorem gboScale_le_of_le {L K : ℝ} (hLK : L ≤ K) {u : ℝ} (hu : 0 ≤ u) :
    gboScale α L u ≤ gboScale α K u :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right hLK (Real.rpow_nonneg hu _))

theorem continuous_gboScale (hα : 0 < α) (L : ℝ) : Continuous (gboScale α L) :=
  Real.continuous_sqrt.add
    (continuous_const.mul (Real.continuous_rpow_const (one_div_pos.2 hα).le))

/-- `h_{α,L}(r u) ≤ κ h_{α,L'}(u)` when `√r ≤ κ` and `r ^ (1 / α) L ≤ κ L'`. -/
theorem gboScale_mul_le {L' r κ : ℝ} (hr : 0 ≤ r) (hκ : √r ≤ κ)
    (hLκ : r ^ (1 / α) * L ≤ κ * L') {u : ℝ} (hu : 0 ≤ u) :
    gboScale α L (r * u) ≤ κ * gboScale α L' u := by
  unfold gboScale
  rw [Real.sqrt_mul hr, Real.mul_rpow hr hu, mul_add]
  have h1 : √r * √u ≤ κ * √u := mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg u)
  have h2 : L * (r ^ (1 / α) * u ^ (1 / α)) ≤ κ * (L' * u ^ (1 / α)) := by
    have := mul_le_mul_of_nonneg_right hLκ (Real.rpow_nonneg hu (1 / α))
    linarith [this]
  linarith

/-- The set whose supremum is `G(x)` is bounded above by `x²`. -/
theorem bddAbove_gboLogSet (hL : 0 ≤ L) (x : ℝ) :
    BddAbove {u : ℝ | 0 ≤ u ∧ gboScale α L u ≤ x} :=
  ⟨x ^ 2, fun _ ⟨hu, hux⟩ => (Real.sqrt_le_iff.1 ((sqrt_le_gboScale hL hu).trans hux)).2⟩

/-- The Galois connection: for `u, x ≥ 0`, `u ≤ G(x) ↔ h(u) ≤ x`. -/
theorem le_gboLog_iff (hα : 0 < α) (hL : 0 ≤ L) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    u ≤ gboLog α L x ↔ gboScale α L u ≤ x := by
  have hne : {u : ℝ | 0 ≤ u ∧ gboScale α L u ≤ x}.Nonempty :=
    ⟨0, le_rfl, by rw [gboScale_zero hα]; exact hx⟩
  have hcl : IsClosed {u : ℝ | 0 ≤ u ∧ gboScale α L u ≤ x} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le (continuous_gboScale hα L) continuous_const)
  have hmem := hcl.csSup_mem hne (bddAbove_gboLogSet hL x)
  constructor
  · intro h
    exact (gboScale_mono hα hL hu h).trans hmem.2
  · intro h
    exact le_csSup (bddAbove_gboLogSet hL x) ⟨hu, h⟩

theorem gboLog_nonneg (α L x : ℝ) : 0 ≤ gboLog α L x :=
  Real.sSup_nonneg fun _ hu => hu.1

theorem gboScale_gboLog_le (hα : 0 < α) (hL : 0 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    gboScale α L (gboLog α L x) ≤ x :=
  (le_gboLog_iff hα hL (gboLog_nonneg α L x) hx).1 le_rfl

theorem gboLog_of_neg (hL : 0 ≤ L) {x : ℝ} (hx : x < 0) : gboLog α L x = 0 := by
  have : {u : ℝ | 0 ≤ u ∧ gboScale α L u ≤ x} = ∅ := by
    ext u
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hu
    exact hx.trans_le (gboScale_nonneg hL hu)
  rw [gboLog, this, Real.sSup_empty]

theorem monotone_gboLog (hα : 0 < α) (hL : 0 ≤ L) : Monotone (gboLog α L) := by
  intro x y hxy
  rcases lt_or_ge x 0 with hx | hx
  · rw [gboLog_of_neg hL hx]
    exact gboLog_nonneg α L y
  · exact (le_gboLog_iff hα hL (gboLog_nonneg α L x) (hx.trans hxy)).2
      ((gboScale_gboLog_le hα hL hx).trans hxy)

/-- `G` is antitone in `L`. -/
theorem gboLog_anti (hα : 0 < α) {L K : ℝ} (hL : 0 ≤ L) (hLK : L ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    gboLog α K x ≤ gboLog α L x :=
  (le_gboLog_iff hα hL (gboLog_nonneg α K x) hx).2
    ((gboScale_le_of_le hLK (gboLog_nonneg α K x)).trans
      (gboScale_gboLog_le hα (hL.trans hLK) hx))

theorem gboLog_zero (hα : 0 < α) (hL : 0 ≤ L) : gboLog α L 0 = 0 := by
  have h := (sqrt_le_gboScale hL (gboLog_nonneg α L 0)).trans
    (gboScale_gboLog_le hα hL le_rfl)
  have := (Real.sqrt_le_iff.1 h).2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  exact le_antisymm this (gboLog_nonneg α L 0)

/-- With `L = 0`, `G(x) = x²`. -/
theorem gboLog_zero_left (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) : gboLog α 0 x = x ^ 2 := by
  refine le_antisymm ?_ ((le_gboLog_iff hα le_rfl (sq_nonneg x) hx).2 ?_)
  · have h := gboScale_gboLog_le hα le_rfl hx
    simp only [gboScale, zero_mul, add_zero] at h
    exact (Real.sqrt_le_iff.1 h).2
  · simp [gboScale, Real.sqrt_sq hx]

theorem psiGBO_nonneg (α L x : ℝ) : 0 ≤ psiGBO α L x := by
  unfold psiGBO
  linarith [Real.one_le_exp (gboLog_nonneg α L x)]

theorem psiGBO_zero (hα : 0 < α) (hL : 0 ≤ L) : psiGBO α L 0 = 0 := by
  simp [psiGBO, gboLog_zero hα hL]

theorem monotone_psiGBO (hα : 0 < α) (hL : 0 ≤ L) : Monotone (psiGBO α L) := fun _ _ hxy => by
  unfold psiGBO
  linarith [Real.exp_le_exp.2 (monotone_gboLog hα hL hxy)]

theorem measurable_psiGBO (hα : 0 < α) (hL : 0 ≤ L) : Measurable (psiGBO α L) :=
  (monotone_psiGBO hα hL).measurable

theorem measurable_gboLog (hα : 0 < α) (hL : 0 ≤ L) : Measurable (gboLog α L) :=
  (monotone_gboLog hα hL).measurable

/-- `Ψ_{α,L}` inverts `Ψ_{α,L}⁻¹` of (2.5): `t ≤ Ψ_{α,L}(x) ↔ Ψ_{α,L}⁻¹(t) ≤ x` for
`t, x ≥ 0`. -/
theorem le_psiGBO_iff (hα : 0 < α) (hL : 0 ≤ L) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    t ≤ psiGBO α L x ↔ psiGBOInv α L t ≤ x := by
  unfold psiGBO psiGBOInv
  rw [← le_gboLog_iff hα hL (Real.log_nonneg (by linarith)) hx,
    Real.log_le_iff_le_exp (by linarith)]
  constructor <;> intro h <;> linarith

/-- `Ψ_{α,L}⁻¹` is the inverse of `Ψ_{α,L}` on `[0, ∞)`. -/
theorem psiGBO_psiGBOInv (hα : 0 < α) (hL : 0 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    psiGBO α L (psiGBOInv α L t) = t := by
  have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hx : 0 ≤ psiGBOInv α L t := gboScale_nonneg hL hlog
  refine le_antisymm ?_ ((le_psiGBO_iff hα hL ht hx).2 le_rfl)
  by_contra hlt
  rw [not_le] at hlt
  -- `G(Ψ⁻¹(t)) > log (1 + t)`, so `h(G(Ψ⁻¹(t))) > Ψ⁻¹(t)`
  have hG : Real.log (1 + t) < gboLog α L (psiGBOInv α L t) := by
    unfold psiGBO at hlt
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    linarith
  exact absurd (gboScale_gboLog_le hα hL hx)
    (not_le.2 (gboScale_strictMono hα hL hlog hG))

/-- With `L = 0`, `Ψ_{α,0}(x) = exp (x²) - 1 = ψ_2(x)` for `x ≥ 0`. -/
theorem psiGBO_zero_left (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) : psiGBO α 0 x = psiExp 2 x := by
  rw [psiGBO, gboLog_zero_left hα hx, psiExp, Real.rpow_two]

/-- **Proposition A.1**, the pointwise half (display (C.2), p. 1432): `Ψ_{α,L} ≤ φ_{α,L}`. -/
theorem psiGBO_le_phiGBO (hα : 0 < α) (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) :
    psiGBO α L x ≤ phiGBO α L x := by
  unfold psiGBO phiGBO
  have hg := gboLog_nonneg α L x
  have h := gboScale_gboLog_le hα hL.le hx
  have h1 : √(gboLog α L x) ≤ x := (sqrt_le_gboScale hL.le hg).trans h
  have h2 : L * gboLog α L x ^ (1 / α) ≤ x := mul_rpow_le_gboScale.trans h
  have h1' : gboLog α L x ≤ x ^ 2 := (Real.sqrt_le_iff.1 h1).2
  have h2' : gboLog α L x ≤ (x / L) ^ α := by
    have h3 : gboLog α L x ^ (1 / α) ≤ x / L := by
      rw [le_div_iff₀ hL]
      linarith
    have := Real.rpow_le_rpow (Real.rpow_nonneg hg _) h3 hα.le
    rwa [one_div, Real.rpow_inv_rpow hg hα.ne'] at this
  linarith [Real.exp_le_exp.2 (le_min h1' h2')]

/-- **Proposition A.1**, the other pointwise half (display (C.2), p. 1432):
`φ_{α,L}(x / 2) ≤ Ψ_{α,L}(x)`. -/
theorem phiGBO_half_le_psiGBO (hα : 0 < α) (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) :
    phiGBO α L (x / 2) ≤ psiGBO α L x := by
  unfold psiGBO phiGBO
  set m := min ((x / 2) ^ 2) ((x / 2 / L) ^ α)
  have hm0 : 0 ≤ m := le_min (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hle : m ≤ gboLog α L x := by
    refine (le_gboLog_iff hα hL.le hm0 hx).2 ?_
    have h1 : √m ≤ x / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, min_le_left _ _⟩
    have h2 : L * m ^ (1 / α) ≤ x / 2 := by
      have h3 : m ^ (1 / α) ≤ x / 2 / L := by
        have := Real.rpow_le_rpow hm0 (min_le_right ((x / 2) ^ 2) ((x / 2 / L) ^ α))
          (one_div_pos.2 hα).le
        simpa only [one_div, Real.rpow_rpow_inv (by positivity : 0 ≤ x / 2 / L) hα.ne'] using this
      rw [le_div_iff₀ hL] at h3
      linarith
    unfold gboScale
    linarith
  linarith [Real.exp_le_exp.2 hle]

/-- **Proposition A.2 (b)**, pointwise: `Ψ_{α,K} ≤ Ψ_{α,L}` for `0 ≤ L ≤ K`. -/
theorem psiGBO_anti (hα : 0 < α) {L K : ℝ} (hL : 0 ≤ L) (hLK : L ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    psiGBO α K x ≤ psiGBO α L x := by
  unfold psiGBO
  linarith [Real.exp_le_exp.2 (gboLog_anti hα hL hLK hx)]

end Scalar

/-! ### Comparison of Orlicz functionals -/

section Orlicz

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem youngExt_le_youngExt_of_forall_le {ψ₁ ψ₂ : ℝ → ℝ} (h : ∀ x, 0 ≤ x → ψ₁ x ≤ ψ₂ x)
    (y : ℝ≥0∞) :
    youngExt ψ₁ y ≤ youngExt ψ₂ y := by
  by_cases hy : y = ⊤
  · simp [hy]
  rw [youngExt_of_ne_top _ hy, youngExt_of_ne_top _ hy]
  exact ENNReal.ofReal_le_ofReal (h _ ENNReal.toReal_nonneg)

/-- A smaller function on `[0, ∞)` gives a smaller Orlicz functional (Definition 2.1). No
convexity or monotonicity is needed. -/
theorem orliczNormENN_le_of_forall_le {ψ₁ ψ₂ : ℝ → ℝ} (h : ∀ x, 0 ≤ x → ψ₁ x ≤ ψ₂ x)
    (Y : Ω → ℝ≥0∞) : orliczNormENN ψ₁ Y μ ≤ orliczNormENN ψ₂ Y μ :=
  le_iInf fun _ => le_iInf fun hC => le_iInf fun hY => orliczNormENN_le hC
    ((lintegral_mono fun _ => youngExt_le_youngExt_of_forall_le h _).trans hY)

theorem youngExt_div_le_of_forall {ψ₁ ψ₂ : ℝ → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ x, 0 ≤ x → ψ₁ (x / c) ≤ ψ₂ x) (y : ℝ≥0∞) :
    youngExt ψ₁ (y / c) ≤ youngExt ψ₂ y := by
  by_cases hy : y = ⊤
  · simp [hy]
  have hyc : y / c ≠ ⊤ := ENNReal.div_ne_top hy (by exact_mod_cast hc.ne')
  rw [youngExt_of_ne_top _ hy, youngExt_of_ne_top _ hyc, ENNReal.toReal_div, ENNReal.coe_toReal]
  exact ENNReal.ofReal_le_ofReal (h _ ENNReal.toReal_nonneg)

/-- If `ψ₁(x / c) ≤ ψ₂(x)` on `[0, ∞)`, then `‖Y‖_{ψ₁} ≤ c ‖Y‖_{ψ₂}` (Definition 2.1). -/
theorem orliczNormENN_le_mul {ψ₁ ψ₂ : ℝ → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ x, 0 ≤ x → ψ₁ (x / c) ≤ ψ₂ x) (Y : Ω → ℝ≥0∞) :
    orliczNormENN ψ₁ Y μ ≤ c * orliczNormENN ψ₂ Y μ := by
  refine ENNReal_le_of_forall_coe_gt fun r hr => ?_
  have hcr : c * (r / c) = r := mul_div_cancel₀ r hc.ne'
  have hlt : orliczNormENN ψ₂ Y μ < ((r / c : ℝ≥0) : ℝ≥0∞) := by
    by_contra hge
    rw [not_lt] at hge
    have : (c : ℝ≥0∞) * ((r / c : ℝ≥0) : ℝ≥0∞) ≤ c * orliczNormENN ψ₂ Y μ := by gcongr
    rw [← ENNReal.coe_mul, hcr] at this
    exact absurd hr (not_lt.2 this)
  simp only [orliczNormENN, iInf_lt_iff] at hlt
  obtain ⟨C, hC0, hC1, hCr⟩ := hlt
  calc orliczNormENN ψ₁ Y μ ≤ ((c * C : ℝ≥0) : ℝ≥0∞) := by
        refine orliczNormENN_le (mul_pos hc hC0) ((lintegral_mono fun ω => ?_).trans hC1)
        have : Y ω / ((c * C : ℝ≥0) : ℝ≥0∞) = Y ω / C / c := by
          rw [ENNReal.coe_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inl ENNReal.coe_ne_top),
            mul_comm (c : ℝ≥0∞)⁻¹, mul_assoc]
        rw [this]
        exact youngExt_div_le_of_forall hc h _
    _ ≤ c * ((r / c : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_mul]
        gcongr
    _ = r := by rw [← ENNReal.coe_mul, hcr]

variable {α L : ℝ} {X : Ω → ℝ}

theorem monotone_youngExt_psiGBO (hα : 0 < α) (hL : 0 ≤ L) :
    Monotone (youngExt (psiGBO α L)) := by
  intro y z hyz
  by_cases hz : z = ⊤
  · simp [hz]
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top hz hyz
  rw [youngExt_of_ne_top _ hy, youngExt_of_ne_top _ hz]
  exact ENNReal.ofReal_le_ofReal (monotone_psiGBO hα hL (ENNReal.toReal_mono hz hyz))

/-- Every constant above `‖X‖_{Ψ_{α,L}}` is admissible. -/
theorem lintegral_psiGBO_le_one (hα : 0 < α) (hL : 0 ≤ L) {C : ℝ≥0}
    (hC : orliczNorm (psiGBO α L) X μ < C) :
    ∫⁻ ω, ENNReal.ofReal (psiGBO α L (|X ω| / C)) ∂μ ≤ 1 := by
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
  simp only [orliczNorm, orliczNormENN, iInf_lt_iff] at hC
  obtain ⟨C', hC'0, hC'1, hlt⟩ := hC
  refine le_trans (lintegral_mono fun ω => ?_) hC'1
  rw [← youngExt_enorm_div _ _ hC0]
  exact monotone_youngExt_psiGBO hα hL (ENNReal.div_le_div_left (by exact_mod_cast hlt.le) _)

/-- With `L = 0` the GBO norm is the `ψ_2` (sub-Gaussian) norm. -/
theorem orliczNorm_psiGBO_zero_eq (hα : 0 < α) (X : Ω → ℝ) :
    orliczNorm (psiGBO α 0) X μ = orliczNorm (psiExp 2) X μ :=
  le_antisymm
    (orliczNormENN_le_of_forall_le (fun _ hx => (psiGBO_zero_left hα hx).le) _)
    (orliczNormENN_le_of_forall_le (fun _ hx => (psiGBO_zero_left hα hx).ge) _)

/-- **Proposition A.1** (pp. 1426–1427), first inequality: `‖X‖_{Ψ_{α,L}} ≤ ‖X‖_{φ_{α,L}}`. -/
theorem orliczNorm_psiGBO_le_phiGBO (hα : 0 < α) (hL : 0 < L) (X : Ω → ℝ) :
    orliczNorm (psiGBO α L) X μ ≤ orliczNorm (phiGBO α L) X μ :=
  orliczNormENN_le_of_forall_le (fun _ hx => psiGBO_le_phiGBO hα hL hx) _

/-- **Proposition A.1** (pp. 1426–1427), second inequality: `‖X‖_{φ_{α,L}} ≤ 2 ‖X‖_{Ψ_{α,L}}`. -/
theorem orliczNorm_phiGBO_le_two_mul (hα : 0 < α) (hL : 0 < L) (X : Ω → ℝ) :
    orliczNorm (phiGBO α L) X μ ≤ 2 * orliczNorm (psiGBO α L) X μ := by
  have := orliczNormENN_le_mul (μ := μ) (c := 2) two_pos
    (fun x hx => by exact_mod_cast phiGBO_half_le_psiGBO hα hL hx) (fun ω => ‖X ω‖ₑ)
  exact_mod_cast this

/-- **Proposition A.2 (a)** (p. 1427): `|X| ≤ |Y|` a.s. implies
`‖X‖_{Ψ_{α,L}} ≤ ‖Y‖_{Ψ_{α,L}}`. The paper assumes `L > 0`; `L ≥ 0` suffices. -/
theorem orliczNorm_psiGBO_mono_ae (hα : 0 < α) (hL : 0 ≤ L) {Y : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) :
    orliczNorm (psiGBO α L) X μ ≤ orliczNorm (psiGBO α L) Y μ := by
  refine le_iInf fun C => le_iInf fun hC => le_iInf fun hY => orliczNormENN_le hC ?_
  refine le_trans (lintegral_mono_ae (h.mono fun ω hω => ?_)) hY
  refine monotone_youngExt_psiGBO hα hL (ENNReal.div_le_div_right ?_ _)
  simp only [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hω

/-- **Proposition A.2 (b)** (p. 1427), corrected: for `0 ≤ L ≤ K`,
`‖X‖_{Ψ_{α,K}} ≤ ‖X‖_{Ψ_{α,L}}`. The paper prints the reverse inequality, which is false (for
`L = 0` it would bound the `ψ_2` norm by a GBO norm); its proof (p. 1433) establishes the
inequality stated here. -/
theorem orliczNorm_psiGBO_anti_L (hα : 0 < α) {L K : ℝ} (hL : 0 ≤ L) (hLK : L ≤ K)
    (X : Ω → ℝ) : orliczNorm (psiGBO α K) X μ ≤ orliczNorm (psiGBO α L) X μ :=
  orliczNormENN_le_of_forall_le (fun _ hx => psiGBO_anti hα hL hLK hx) _

/-! ### Tail bounds: Proposition A.3 -/

theorem psiGBOInv_exp_sub_one (α L t : ℝ) :
    psiGBOInv α L (Real.exp t - 1) = √t + L * t ^ (1 / α) := by
  simp [psiGBOInv, gboScale]

/-- **Proposition A.3** (p. 1427), the tail bound (A.1) with an admissible constant
`η > ‖X‖_{Ψ_{α,L}}`: `P(|X| ≥ η (√t + L t ^ (1 / α))) ≤ 2 e^{-t}`. -/
theorem meas_ge_le_of_orliczNorm_psiGBO_lt [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    (hX : AEMeasurable X μ) {η : ℝ} (hη : orliczNorm (psiGBO α L) X μ < ENNReal.ofReal η)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | η * (√t + L * t ^ (1 / α)) ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hη)
  have hadm := lintegral_psiGBO_le_one hα hL (C := η.toNNReal) hη
  simp only [Real.coe_toNNReal _ hη0.le] at hadm
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (psiGBO α L (|X ω| / η))
  have hf : AEMeasurable f μ :=
    (ENNReal.measurable_ofReal.comp (measurable_psiGBO hα hL)).comp_aemeasurable (by fun_prop)
  have hsub : {ω | η * (√t + L * t ^ (1 / α)) ≤ |X ω|} ⊆
      {ω | ENNReal.ofReal (Real.exp t) ≤ f ω + 1} := by
    intro ω hω
    have hω' : psiGBOInv α L (Real.exp t - 1) ≤ |X ω| / η := by
      rw [psiGBOInv_exp_sub_one, le_div_iff₀ hη0, mul_comm]
      exact hω
    have h1 := (le_psiGBO_iff hα hL (by linarith [Real.add_one_le_exp t])
      (div_nonneg (abs_nonneg _) hη0.le)).2 hω'
    change ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (psiGBO α L (|X ω| / η)) + 1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiGBO_nonneg _ _ _) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hexp : ENNReal.ofReal (Real.exp t) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos t)).ne'
  have hmarkov : μ {ω | ENNReal.ofReal (Real.exp t) ≤ f ω + 1} * ENNReal.ofReal (Real.exp t) ≤
      2 := by
    rw [mul_comm]
    calc ENNReal.ofReal (Real.exp t) * μ {ω | ENNReal.ofReal (Real.exp t) ≤ f ω + 1}
        ≤ ∫⁻ ω, (f ω + 1) ∂μ := mul_meas_ge_le_lintegral₀ (hf.add aemeasurable_const) _
      _ = ∫⁻ ω, f ω ∂μ + 1 := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  calc μ {ω | η * (√t + L * t ^ (1 / α)) ≤ |X ω|}
      ≤ μ {ω | ENNReal.ofReal (Real.exp t) ≤ f ω + 1} := measure_mono hsub
    _ ≤ 2 / ENNReal.ofReal (Real.exp t) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hexp) (Or.inl ENNReal.ofReal_ne_top)).2 hmarkov
    _ = ENNReal.ofReal (2 * Real.exp (-t)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos t),
          ENNReal.ofReal_ofNat]

/-- **Proposition A.3** (p. 1427), the tail bound (A.1): if `‖X‖_{Ψ_{α,L}} ≤ δ` with `δ > 0`,
then `P(|X| ≥ δ (√t + L t ^ (1 / α))) ≤ 2 e^{-t}` for all `t ≥ 0`. The paper takes
`δ = ‖X‖_{Ψ_{α,L}}`; for `δ = 0` the bound fails (`P(|X| ≥ 0) = 1`), so `δ > 0` is assumed. -/
theorem meas_ge_le_of_orliczNorm_psiGBO_le [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    (hX : AEMeasurable X μ) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : orliczNorm (psiGBO α L) X μ ≤ ENNReal.ofReal δ) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | δ * (√t + L * t ^ (1 / α)) ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  rcases ht.eq_or_lt with rfl | ht0
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    simp
  have hg : Tendsto (fun s => ENNReal.ofReal (2 * Real.exp (-s))) (𝓝[<] t)
      (𝓝 (ENNReal.ofReal (2 * Real.exp (-t)))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun s => 2 * Real.exp (-s))
      ).tendsto t).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hg (eventually_of_mem (Ioo_mem_nhdsLT ht0) fun s ⟨hs0, hst⟩ => ?_)
  have hhs : 0 < gboScale α L s := by
    have := gboScale_strictMono hα hL le_rfl hs0
    rwa [gboScale_zero hα] at this
  have hst' : gboScale α L s < gboScale α L t := gboScale_strictMono hα hL hs0.le hst
  set η := δ * gboScale α L t / gboScale α L s
  have hηδ : δ < η := by
    rw [lt_div_iff₀ hhs]
    exact mul_lt_mul_of_pos_left hst' hδ
  have hη : orliczNorm (psiGBO α L) X μ < ENNReal.ofReal η :=
    hnorm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hδ.trans hηδ)).2 hηδ)
  have heq : η * (√s + L * s ^ (1 / α)) = δ * (√t + L * t ^ (1 / α)) := by
    change η * gboScale α L s = δ * gboScale α L t
    simp only [η]
    field_simp
  have := meas_ge_le_of_orliczNorm_psiGBO_lt hα hL hX hη hs0.le
  rwa [heq] at this

/-- **Converse tail bound**, general form. If
`P(|X| ≥ δ (√t + L t ^ (1 / α))) ≤ A e^{-t}` for all `t > 0`, and `r ≥ A + 1`, `√r ≤ κ` and
`r ^ (1 / α) L ≤ κ L'`, then `‖X‖_{Ψ_{α,L'}} ≤ κ δ`. This is the computation in the proofs of
Propositions A.3, A.4 and C.1 (pp. 1433–1435), there with `(A, r) = (2, 3)` and `(e, 4)`:
`E Ψ_{α,L'}(|X| / (κ δ)) = ∫₀^∞ P(G(|X| / (κ δ)) > s) e^s ds ≤ ∫₀^∞ A e^{-r s} e^s ds ≤ 1`. -/
theorem orliczNorm_psiGBO_le_of_tail [IsProbabilityMeasure μ] {L' δ A r κ : ℝ} (hα : 0 < α)
    (hL' : 0 ≤ L') (hδ : 0 < δ) (hA : 0 ≤ A) (hr : A + 1 ≤ r) (hκ : √r ≤ κ)
    (hLκ : r ^ (1 / α) * L ≤ κ * L') (hX : AEMeasurable X μ)
    (htail : ∀ t : ℝ, 0 < t →
      μ {ω | δ * (√t + L * t ^ (1 / α)) ≤ |X ω|} ≤ ENNReal.ofReal (A * Real.exp (-t))) :
    orliczNorm (psiGBO α L') X μ ≤ ENNReal.ofReal (κ * δ) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith)) hκ
  have hC : 0 < κ * δ := mul_pos hκ0 hδ
  set C := κ * δ
  set G : Ω → ℝ := fun ω => gboLog α L' (|X ω| / C)
  have hG : AEMeasurable G μ := (measurable_gboLog hα hL').comp_aemeasurable (by fun_prop)
  refine orliczNorm_le_of_lintegral (C := C.toNNReal) (Real.toNNReal_pos.2 hC) ?_
  simp only [Real.coe_toNNReal _ hC.le]
  have hpt : ∀ ω, ENNReal.ofReal (psiGBO α L' (|X ω| / C)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..G ω, Real.exp s) := by
    intro ω
    rw [integral_exp, Real.exp_zero]
    rfl
  simp_rw [hpt]
  rw [lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall fun ω => gboLog_nonneg α L' _) hG
    (fun t _ => Real.continuous_exp.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t => (Real.exp_pos t).le)]
  have hmeas : ∀ s ∈ Ioi (0 : ℝ),
      μ {a | s < G a} ≤ ENNReal.ofReal (A * Real.exp (-(r * s))) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    refine (measure_mono fun ω hω => ?_).trans (htail (r * s) (by nlinarith))
    have hω' : s ≤ G ω := le_of_lt hω
    have h1 : gboScale α L' s ≤ |X ω| / C :=
      (le_gboLog_iff hα hL' hs0.le (div_nonneg (abs_nonneg _) hC.le)).1 hω'
    rw [le_div_iff₀ hC] at h1
    have h2 := gboScale_mul_le (α := α) (L := L) (L' := L') (by linarith) hκ hLκ hs0.le
    change δ * gboScale α L (r * s) ≤ |X ω|
    calc δ * gboScale α L (r * s) ≤ δ * (κ * gboScale α L' s) :=
          mul_le_mul_of_nonneg_left h2 hδ.le
      _ = gboScale α L' s * C := by ring
      _ ≤ |X ω| := h1
  calc ∫⁻ s in Ioi 0, μ {a | s < G a} * ENNReal.ofReal (Real.exp s)
      ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (A * Real.exp (-(r * s))) *
          ENNReal.ofReal (Real.exp s) :=
        setLIntegral_mono' measurableSet_Ioi fun s hs => mul_le_mul_left (hmeas s hs) _
    _ = ∫⁻ s in Ioi 0, ENNReal.ofReal (A * Real.exp ((1 - r) * s)) := by
        refine lintegral_congr fun s => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (1 - r) * s = -(r * s) + s by ring, Real.exp_add]
        ring
    _ ≤ 1 := by
        rcases hA.eq_or_lt with hA0 | hApos
        · simp [← hA0]
        have h1r : 1 - r < 0 := by linarith
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_mul_Ioi h1r 0).const_mul A)
          (Filter.Eventually.of_forall fun t => by positivity),
          integral_const_mul, integral_exp_mul_Ioi h1r 0]
        refine ENNReal.ofReal_le_one.2 ?_
        have key : -1 / (1 - r) = 1 / (r - 1) := by
          rw [← neg_div_neg_eq, neg_neg, neg_sub]
        rw [mul_zero, Real.exp_zero, key, mul_one_div, div_le_one (by linarith)]
        linarith

/-- **Proposition A.3** (p. 1427), the converse: if `P(|X| ≥ δ (√t + L t ^ (1 / α))) ≤ 2 e^{-t}`
for all `t > 0`, then `‖X‖_{Ψ_{α, c(α) L}} ≤ √3 δ` with `c(α) = 3 ^ (1 / α) / √3`. The paper
assumes `L > 0`; `L ≥ 0` suffices. -/
theorem orliczNorm_psiGBO_le_of_tail_two [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (hX : AEMeasurable X μ)
    (htail : ∀ t : ℝ, 0 < t →
      μ {ω | δ * (√t + L * t ^ (1 / α)) ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t))) :
    orliczNorm (psiGBO α (3 ^ (1 / α) / √3 * L)) X μ ≤ ENNReal.ofReal (√3 * δ) := by
  have h3 : 0 < √(3 : ℝ) := by positivity
  refine orliczNorm_psiGBO_le_of_tail (r := 3) hα (mul_nonneg (by positivity) hL) hδ zero_le_two
    (by norm_num) le_rfl (le_of_eq ?_) hX htail
  field_simp

/-! ### Moments: Propositions A.4 and C.1 -/

/-- Display (C.7) (p. 1435), with general constants: if `‖X‖_p ≤ C₁ √p + C₂ p ^ (1 / α)` for all
`p ≥ 1`, then `P(|X| ≥ e (C₁ √t + C₂ t ^ (1 / α))) ≤ e · e^{-t}` for all `t ≥ 0` (Markov's
inequality with `p = t` for `t ≥ 1`). Moments are those of `|X|`, `(∫⁻ |X| ^ p) ^ (1 / p)`. -/
theorem meas_ge_le_of_moment_growth [IsProbabilityMeasure μ] {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 ≤ C₂) (hX : AEMeasurable X μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (C₁ * √p + C₂ * p ^ (1 / α)))
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | Real.exp 1 * (C₁ * √t + C₂ * t ^ (1 / α)) ≤ |X ω|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  by_cases h1 : t < 1
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  rw [not_lt] at h1
  have ht0 : 0 < t := by linarith
  set m := C₁ * √t + C₂ * t ^ (1 / α)
  have hm : 0 < m := add_pos_of_pos_of_nonneg (mul_pos hC₁ (Real.sqrt_pos.2 ht0))
    (mul_nonneg hC₂ (Real.rpow_nonneg ht _))
  have hint : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ t) ∂μ ≤ ENNReal.ofReal (m ^ t) := by
    have := ENNReal.rpow_le_rpow (hmom t h1) ht0.le
    rwa [one_div, ENNReal.rpow_inv_rpow ht0.ne',
      ENNReal.ofReal_rpow_of_nonneg hm.le ht0.le] at this
  set a := Real.exp 1 * m
  have ha : 0 < a := mul_pos (Real.exp_pos 1) hm
  have hat : 0 < a ^ t := Real.rpow_pos_of_pos ha t
  have hma : m ^ t = a ^ t * Real.exp (-t) := by
    rw [Real.mul_rpow (Real.exp_pos 1).le hm.le, Real.exp_one_rpow, mul_comm (Real.exp t),
      mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (|X ω| ^ t)) μ := by fun_prop
  have hsub : {ω | a ≤ |X ω|} ⊆ {ω | ENNReal.ofReal (a ^ t) ≤ ENNReal.ofReal (|X ω| ^ t)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le hω ht0.le)
  have key : ENNReal.ofReal (a ^ t) * μ {ω | a ≤ |X ω|} ≤
      ENNReal.ofReal (a ^ t) * ENNReal.ofReal (Real.exp (-t)) := by
    calc ENNReal.ofReal (a ^ t) * μ {ω | a ≤ |X ω|}
        ≤ ENNReal.ofReal (a ^ t) *
          μ {ω | ENNReal.ofReal (a ^ t) ≤ ENNReal.ofReal (|X ω| ^ t)} := by
          gcongr
      _ ≤ _ := (mul_meas_ge_le_lintegral₀ hf _).trans hint
      _ = _ := by rw [hma, ENNReal.ofReal_mul hat.le]
  have := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hat).ne'
    ENNReal.ofReal_ne_top).1 key
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

private theorem exp_one_add_one_le_four : Real.exp 1 + 1 ≤ 4 := by
  linarith [Real.exp_one_lt_three]

private theorem sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Proposition C.1** (p. 1435): if `‖X‖_p ≤ C₁ √p + C₂ p ^ (1 / α)` for all `p ≥ 1`, then
`‖X‖_{Ψ_{α,K}} ≤ 2 e C₁` with `K = 4 ^ (1 / α) C₂ / (2 C₁)`. The paper does not state the signs
of `C₁, C₂`; `C₁ > 0` and `C₂ ≥ 0` are assumed here. -/
theorem orliczNorm_psiGBO_le_of_moment [IsProbabilityMeasure μ] (hα : 0 < α) {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hX : AEMeasurable X μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (C₁ * √p + C₂ * p ^ (1 / α))) :
    orliczNorm (psiGBO α (4 ^ (1 / α) * C₂ / (2 * C₁))) X μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * C₁) := by
  have heq : ∀ t : ℝ, Real.exp 1 * C₁ * (√t + C₂ / C₁ * t ^ (1 / α)) =
      Real.exp 1 * (C₁ * √t + C₂ * t ^ (1 / α)) := by
    intro t
    field_simp
  have := orliczNorm_psiGBO_le_of_tail (L := C₂ / C₁) (L' := 4 ^ (1 / α) * C₂ / (2 * C₁))
    (δ := Real.exp 1 * C₁) (A := Real.exp 1)
    (r := 4) (κ := 2) hα (div_nonneg (mul_nonneg (by positivity) hC₂) (by positivity))
    (mul_pos (Real.exp_pos 1) hC₁) (Real.exp_pos 1).le exp_one_add_one_le_four sqrt_four_eq_two.le
    (le_of_eq (by field_simp)) hX (fun t ht => by
      simp_rw [heq]
      exact meas_ge_le_of_moment_growth hC₁ hC₂ hX hmom ht.le)
  rwa [← mul_assoc] at this

/-- **Proposition A.4** (p. 1427), the second inequality:
`‖X‖_{Ψ_{α,L}} ≤ C^*(α) sup_{p ≥ 1} ‖X‖_p / (√p + L p ^ (1 / α))` with
`C^*(α) = e max {2, 4 ^ (1 / α)}`, in the form: if `‖X‖_p ≤ Δ (√p + L p ^ (1 / α))` for all
`p ≥ 1`, then `‖X‖_{Ψ_{α,L}} ≤ C^*(α) Δ`. The paper assumes `L > 0`; `L ≥ 0` suffices. -/
theorem orliczNorm_psiGBO_le_of_moment_sup [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    {Δ : ℝ} (hΔ : 0 < Δ) (hX : AEMeasurable X μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (Δ * (√p + L * p ^ (1 / α)))) :
    orliczNorm (psiGBO α L) X μ ≤
      ENNReal.ofReal (Real.exp 1 * max 2 (4 ^ (1 / α)) * Δ) := by
  have hmom' : ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (Δ * √p + L * Δ * p ^ (1 / α)) := fun p hp => by
    convert hmom p hp using 2
    ring
  have heq : ∀ t : ℝ, Real.exp 1 * Δ * (√t + L * t ^ (1 / α)) =
      Real.exp 1 * (Δ * √t + L * Δ * t ^ (1 / α)) := fun t => by ring
  have := orliczNorm_psiGBO_le_of_tail (L := L) (L' := L) (δ := Real.exp 1 * Δ)
    (A := Real.exp 1) (r := 4) (κ := max 2 (4 ^ (1 / α))) hα hL (mul_pos (Real.exp_pos 1) hΔ)
    (Real.exp_pos 1).le exp_one_add_one_le_four (sqrt_four_eq_two.le.trans (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) hX (fun t ht => by
      simp_rw [heq]
      exact meas_ge_le_of_moment_growth hΔ (mul_nonneg hL hΔ.le) hX hmom' ht.le)
  refine this.trans_eq (congrArg ENNReal.ofReal (by ring))

/-! ### Quasi-norm property and maximal inequality -/

/-- **Quasi-triangle inequality** for the GBO norm, a two-term form of Proposition A.5
(p. 1427): `‖X + Y‖_{Ψ_{α,L}} ≤ max {√5, 5 ^ (1 / α)} (‖X‖_{Ψ_{α,L}} + ‖Y‖_{Ψ_{α,L}})`, for
possibly dependent `X, Y`. The paper's constant is `Q_α = 2e (4 / α) ^ (1 / α)` for `α < 1` and
`1` for `α ≥ 1`, for any number of summands; the constant here is from the proof given here
(the tail bounds (A.1) of both summands and the converse of Proposition A.3), and is smaller
than `Q_α` for `α < 1`. -/
theorem orliczNorm_psiGBO_add_le [IsProbabilityMeasure μ] (hα : 0 < α) (hL : 0 ≤ L)
    {Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hXf : orliczNorm (psiGBO α L) X μ < ⊤) (hYf : orliczNorm (psiGBO α L) Y μ < ⊤) :
    orliczNorm (psiGBO α L) (fun ω => X ω + Y ω) μ ≤
      ENNReal.ofReal (max √5 (5 ^ (1 / α))) *
        (orliczNorm (psiGBO α L) X μ + orliczNorm (psiGBO α L) Y μ) := by
  set κ := max √5 ((5 : ℝ) ^ (1 / α))
  have hκ : 0 ≤ κ := (Real.sqrt_nonneg 5).trans (le_max_left _ _)
  set a := (orliczNorm (psiGBO α L) X μ).toReal
  set b := (orliczNorm (psiGBO α L) Y μ).toReal
  have hab : ENNReal.ofReal κ * (orliczNorm (psiGBO α L) X μ + orliczNorm (psiGBO α L) Y μ) =
      ENNReal.ofReal (κ * ((a + 0) + (b + 0))) := by
    rw [add_zero, add_zero, ENNReal.ofReal_mul hκ,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hXf.ne, ENNReal.ofReal_toReal hYf.ne]
  rw [hab]
  refine le_ofReal_of_forall_pos (g := fun ε => κ * ((a + ε) + (b + ε))) (by fun_prop)
    fun ε hε => ?_
  have hδ₁ : 0 < a + ε := by positivity
  have hδ₂ : 0 < b + ε := by positivity
  have hn₁ := (lt_ofReal_toReal_add hXf hε).le
  have hn₂ := (lt_ofReal_toReal_add hYf hε).le
  refine orliczNorm_psiGBO_le_of_tail (L := L) (δ := (a + ε) + (b + ε)) (A := 4) (r := 5) hα hL
    (by positivity) (by norm_num) (by norm_num) (le_max_left _ _)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) (hX.add hY) fun t ht => ?_
  set h := √t + L * t ^ (1 / α)
  calc μ {ω | ((a + ε) + (b + ε)) * h ≤ |X ω + Y ω|}
      ≤ μ ({ω | (a + ε) * h ≤ |X ω|} ∪ {ω | (b + ε) * h ≤ |Y ω|}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon hω
        linarith [abs_add_le (X ω) (Y ω)]
    _ ≤ μ {ω | (a + ε) * h ≤ |X ω|} + μ {ω | (b + ε) * h ≤ |Y ω|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t)) + ENNReal.ofReal (2 * Real.exp (-t)) :=
        add_le_add (meas_ge_le_of_orliczNorm_psiGBO_le hα hL hX hδ₁ hn₁ ht.le)
          (meas_ge_le_of_orliczNorm_psiGBO_le hα hL hY hδ₂ hn₂ ht.le)
    _ = ENNReal.ofReal (4 * Real.exp (-t)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **Proposition A.6** (p. 1427), the tail bound: if `‖X_j‖_{Ψ_{α,L}} ≤ Δ` for the `N` indices
`j ∈ s` (possibly dependent variables), then
`P(max_{j ∈ s} |X_j| ≥ Δ (√(t + log N) + L (t + log N) ^ (1 / α))) ≤ 2 e^{-t}` for `t ≥ 0`. The
event `max_j |X_j| ≥ c` is written `∃ j ∈ s, c ≤ |X_j|`. The paper assumes `L > 0`; `L ≥ 0`
suffices. -/
theorem meas_exists_ge_le_of_orliczNorm_psiGBO_le [IsProbabilityMeasure μ] (hα : 0 < α)
    (hL : 0 ≤ L) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ s, AEMeasurable (X j) μ)
    {Δ : ℝ} (hΔ : 0 < Δ) (hnorm : ∀ j ∈ s, orliczNorm (psiGBO α L) (X j) μ ≤ ENNReal.ofReal Δ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j ∈ s, Δ * (√(t + Real.log s.card) + L * (t + Real.log s.card) ^ (1 / α)) ≤
      |X j ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hlog : 0 ≤ Real.log s.card := Real.log_nonneg (by exact_mod_cast hs.card_pos)
  set u := t + Real.log s.card
  have hu : 0 ≤ u := by linarith
  have hset : {ω | ∃ j ∈ s, Δ * (√u + L * u ^ (1 / α)) ≤ |X j ω|} =
      ⋃ j ∈ s, {ω | Δ * (√u + L * u ^ (1 / α)) ≤ |X j ω|} := by
    ext ω
    simp
  rw [hset]
  calc μ (⋃ j ∈ s, {ω | Δ * (√u + L * u ^ (1 / α)) ≤ |X j ω|})
      ≤ ∑ j ∈ s, μ {ω | Δ * (√u + L * u ^ (1 / α)) ≤ |X j ω|} := measure_biUnion_finset_le s _
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal (2 * Real.exp (-u)) :=
        Finset.sum_le_sum fun j hj =>
          meas_ge_le_of_orliczNorm_psiGBO_le hα hL (hX j hj) hΔ (hnorm j hj) hu
    _ = ENNReal.ofReal (2 * Real.exp (-t)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [show -u = -t + -Real.log s.card by ring, Real.exp_add, Real.exp_neg (Real.log _),
          Real.exp_log hN]
        field_simp

end Orlicz

/-! ### Non-vacuity -/

/-- The moment hypothesis of Proposition C.1 holds for the constant `1` with `α = 1 / 2` and
`C₁ = C₂ = 1`, so the GBO norm of a nonzero variable is bounded with `L = 4 ^ 2 / 2`. -/
example : orliczNorm (psiGBO (1 / 2) (4 ^ (1 / (1 / 2 : ℝ)) * 1 / (2 * 1)))
    (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) ≤ ENNReal.ofReal (2 * Real.exp 1 * 1) :=
  orliczNorm_psiGBO_le_of_moment (by norm_num) one_pos zero_le_one aemeasurable_const
    fun p hp => by
      rw [lintegral_dirac]
      simp only [abs_one, Real.one_rpow, ENNReal.ofReal_one, ENNReal.one_rpow]
      refine ENNReal.one_le_ofReal.2 ?_
      have h1 : 1 ≤ √p := Real.one_le_sqrt.2 hp
      have h2 : 0 ≤ p ^ (1 / (1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      linarith

/-- The tail bound (A.1) applies to the constant `1` with `δ = 2e`. -/
example (t : ℝ) (ht : 0 ≤ t) :
    (Measure.dirac ()) {ω : Unit | 2 * Real.exp 1 * 1 * (√t + 4 ^ (1 / (1 / 2 : ℝ)) * 1 /
      (2 * 1) * t ^ (1 / (1 / 2 : ℝ))) ≤ |(fun _ : Unit => (1 : ℝ)) ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  refine meas_ge_le_of_orliczNorm_psiGBO_le (by norm_num) (by positivity) aemeasurable_const
    (by positivity) ?_ ht
  exact orliczNorm_psiGBO_le_of_moment (by norm_num) one_pos zero_le_one aemeasurable_const
    fun p hp => by
      rw [lintegral_dirac]
      simp only [abs_one, Real.one_rpow, ENNReal.ofReal_one, ENNReal.one_rpow]
      refine ENNReal.one_le_ofReal.2 ?_
      have h1 : 1 ≤ √p := Real.one_le_sqrt.2 hp
      have h2 : 0 ≤ p ^ (1 / (1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      linarith

end EmpiricalProcess
