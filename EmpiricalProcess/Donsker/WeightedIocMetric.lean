/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.WeightedIocDonsker

/-!
# Example 2.11.15: the semimetric, the mean and the weak `L₂` norm

van der Vaart and Wellner (2023), §2.11.2, **Example 2.11.15** (p. 305). For `q : (0, 1/2] → ℝ₊`
with `1/q` decreasing and `P` the uniform law on `[0, 1]`, the class is
`𝓕 = {f_t = 1_{(0,t]} / q(t) : 0 < t ≤ 1/2}` (`scaledIocIndicator`, `scaledIocClass`). The
equivalences (i) ⇔ (ii) ⇔ (iii) are in `EmpiricalProcess.Donsker.WeightedIocDonsker` and
`EmpiricalProcess.Donsker.WeightedIocIntegralTest`. This file proves the three computations the
book states along the way.

## Main declarations

* `scaledIocIndicator_sub_eq`: for `s ≤ t`,
  `f_s − f_t = −1_{(s,t]}/q(t) + (1/q(s) − 1/q(t)) 1_{(0,s]}`.
* `integral_sq_scaledIocIndicator_sub`: **the formula for `ρ²(s, t)`**,
  `P(f_s − f_t)² = (t − s)/q²(t) + (1/q(t) − 1/q(s))² s` for `0 < s ≤ t ≤ 1/2`.
* `integral_scaledIocIndicator`, `exists_abs_integral_scaledIocIndicator_le`: `P f_t = t/q(t)`,
  and **`‖P‖_𝓕 = sup{t/q(t) : 0 < t ≤ 1/2}` is finite** when `1/q(t) = o(t^{-1/2})`.
* `iSup_sq_mul_measure_inv_sqrt_sub`: **the `L₂,∞(P)`-norm of `x ↦ 1_{(s,1]}(x)/√(x − s)`
  equals `1`**, as `sup_{x>0} x² P(g > x) = 1` for every `0 ≤ s < 1`.

## Relation to the book

* The book's display
  `1_{(0,s]}/q(s) − 1_{(0,t]}/q(t) = 1_{(s,t]}/q(t) + (1/q(t) − 1/q(s)) 1_{(0,s]}` (p. 305)
  has the sign of its right side reversed (the right side is `f_t − f_s`); the squares, and so
  the formula for `ρ²`, are unaffected. `scaledIocIndicator_sub_eq` is the corrected form.
* `ρ` is the standard deviation semimetric of a Brownian motion indexed by `L₂(P)` (variance
  `P f²`), so `ρ²(s, t) = P(f_s − f_t)²`, the `L₂(P)`-distance; the formula is stated for that
  integral. As in `EmpiricalProcess.Donsker.WeightedIocDonsker`, `P` is any probability measure
  whose restriction to `(0, 1/2]` is Lebesgue measure, and `1/q` is read as `(q t)⁻¹`.
* The `L₂,∞(P)`-"norm" is `(sup_{x>0} x² P(|g| > x))^{1/2}` (§2.5.2, pp. 194–195); the
  statement here is for its square, which also equals `1`. It holds for every `0 ≤ s < 1`, the
  book's "every `s`" in `(0, 1/2]` included.
* The finiteness of `‖P‖_𝓕` needs only `q ≥ 0`, `1/q` nonincreasing and `√t/q(t) → 0`.

## Non-vacuity

The formulas hold without further hypotheses. `exists_abs_integral_scaledIocIndicator_le` applies
to `q ≡ 1` (`exists_abs_integral_scaledIocIndicator_le_one`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology

/-- **The decomposition of `f_s − f_t`** (Example 2.11.15, p. 305, with the sign of the book's
right side corrected): for `0 ≤ s ≤ t`,
`1_{(0,s]}/q(s) − 1_{(0,t]}/q(t) = −1_{(s,t]}/q(t) + (1/q(s) − 1/q(t)) 1_{(0,s]}`. -/
theorem scaledIocIndicator_sub_eq (q : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (y : ℝ) :
    scaledIocIndicator q s y - scaledIocIndicator q t y =
      -(Ioc s t).indicator (fun _ => (q t)⁻¹) y +
        (Ioc 0 s).indicator (fun _ => (q s)⁻¹ - (q t)⁻¹) y := by
  simp only [scaledIocIndicator]
  by_cases h1 : y ∈ Ioc 0 s
  · have h2 : y ∈ Ioc 0 t := ⟨h1.1, h1.2.trans hst⟩
    have h3 : y ∉ Ioc s t := fun h => absurd h1.2 (not_le.2 h.1)
    rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_notMem h3, indicator_of_mem h1]
    ring
  · rw [indicator_of_notMem h1, indicator_of_notMem h1]
    by_cases h2 : y ∈ Ioc s t
    · have h4 : y ∈ Ioc 0 t := ⟨hs.trans_lt h2.1, h2.2⟩
      rw [indicator_of_mem h4, indicator_of_mem h2]
      ring
    · have h4 : y ∉ Ioc 0 t := fun h =>
        if hys : y ≤ s then h1 ⟨h.1, hys⟩ else h2 ⟨lt_of_not_ge hys, h.2⟩
      rw [indicator_of_notMem h4, indicator_of_notMem h2]
      ring

/-- **The formula for `ρ²(s, t)`** (Example 2.11.15, p. 305): for `0 < s ≤ t ≤ 1/2` and `P` equal
to Lebesgue measure on `(0, 1/2]`,
`P(f_s − f_t)² = (t − s)/q²(t) + |1/q(t) − 1/q(s)|² s`. -/
theorem integral_sq_scaledIocIndicator_sub {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) (q : ℝ → ℝ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    ∫ y, (scaledIocIndicator q s y - scaledIocIndicator q t y) ^ 2 ∂P =
      (t - s) * ((q t)⁻¹) ^ 2 + ((q t)⁻¹ - (q s)⁻¹) ^ 2 * s := by
  have hpt : ∀ y, (scaledIocIndicator q s y - scaledIocIndicator q t y) ^ 2 =
      (Ioc s t).indicator (fun _ => ((q t)⁻¹) ^ 2) y +
        (Ioc 0 s).indicator (fun _ => ((q t)⁻¹ - (q s)⁻¹) ^ 2) y := by
    intro y
    rw [scaledIocIndicator_sub_eq q hs.le hst y]
    by_cases h1 : y ∈ Ioc 0 s
    · have h3 : y ∉ Ioc s t := fun h => absurd h1.2 (not_le.2 h.1)
      rw [indicator_of_notMem h3, indicator_of_notMem h3, indicator_of_mem h1,
        indicator_of_mem h1]
      ring
    · rw [indicator_of_notMem h1, indicator_of_notMem h1]
      by_cases h2 : y ∈ Ioc s t
      · rw [indicator_of_mem h2, indicator_of_mem h2]
        ring
      · rw [indicator_of_notMem h2, indicator_of_notMem h2]
        ring
  have hst' : Ioc s t ⊆ Ioc (0 : ℝ) (1 / 2) := Ioc_subset_Ioc hs.le ht
  have hs' : Ioc 0 s ⊆ Ioc (0 : ℝ) (1 / 2) := Ioc_subset_Ioc le_rfl (hst.trans ht)
  simp_rw [hpt]
  rw [integral_add ((integrable_const _).indicator measurableSet_Ioc)
      ((integrable_const _).indicator measurableSet_Ioc),
    integral_indicator_const _ measurableSet_Ioc, integral_indicator_const _ measurableSet_Ioc,
    measureReal_def, measureReal_def, measure_eq_volume_of_subset hP hst',
    measure_eq_volume_of_subset hP hs', Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hst), ENNReal.toReal_ofReal (by linarith), sub_zero,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `P f_t = t/q(t)` for `0 < t ≤ 1/2` (Example 2.11.15, p. 305). -/
theorem integral_scaledIocIndicator {P : Measure ℝ}
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) (q : ℝ → ℝ) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    ∫ y, scaledIocIndicator q t y ∂P = t * (q t)⁻¹ := by
  rw [scaledIocIndicator, integral_indicator_const _ measurableSet_Ioc, measureReal_def,
    measure_eq_volume_of_subset hP (Ioc_subset_Ioc le_rfl ht), Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ht0.le, smul_eq_mul]

/-- **`‖P‖_𝓕 = sup{t/q(t) : 0 < t ≤ 1/2}` is finite** (Example 2.11.15, p. 305): if `q ≥ 0` and
`1/q` is nonincreasing on `(0, 1/2]` with `1/q(t) = o(t^{-1/2})`, then `|P f_t| ≤ C` for all
`0 < t ≤ 1/2`. (The library's proof of (ii) ⇒ (i) does not need this.) -/
theorem exists_abs_integral_scaledIocIndicator_le {P : Measure ℝ}
    (hP : P.restrict (Ioc 0 (1 / 2)) = volume.restrict (Ioc 0 (1 / 2))) {q : ℝ → ℝ}
    (hq0 : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 ≤ q t)
    (hanti : AntitoneOn (fun t => (q t)⁻¹) (Ioc 0 (1 / 2)))
    (ho : Tendsto (fun t => √t * (q t)⁻¹) (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), |∫ y, scaledIocIndicator q t y ∂P| ≤ C := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), √t * (q t)⁻¹ < 1 :=
    ho.eventually (gt_mem_nhds one_pos)
  obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set t₁ : ℝ := min (t₀ / 2) (1 / 2)
  have ht₁0 : 0 < t₁ := lt_min (by linarith [ht₀.out]) (by norm_num)
  have ht₁ : t₁ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨ht₁0, min_le_right _ _⟩
  refine ⟨max 1 (q t₁)⁻¹, fun t ht => ?_⟩
  rw [integral_scaledIocIndicator hP q ht.1 ht.2,
    abs_of_nonneg (mul_nonneg ht.1.le (inv_nonneg.2 (hq0 t ht)))]
  have hq : 0 ≤ (q t)⁻¹ := inv_nonneg.2 (hq0 t ht)
  by_cases h : t ≤ t₁
  · have hlt : t ∈ Ioo 0 t₀ :=
      ⟨ht.1, h.trans_lt ((min_le_left _ _).trans_lt (by linarith [ht₀.out]))⟩
    have h1 : √t * (q t)⁻¹ < 1 := hsub hlt
    have hst : √t ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht.2])
    have heq : t * (q t)⁻¹ = √t * (√t * (q t)⁻¹) := by
      rw [← mul_assoc, Real.mul_self_sqrt ht.1.le]
    rw [heq]
    refine le_trans ?_ (le_max_left _ _)
    calc √t * (√t * (q t)⁻¹) ≤ 1 * 1 :=
          mul_le_mul hst h1.le (mul_nonneg (Real.sqrt_nonneg _) hq) zero_le_one
      _ = 1 := one_mul 1
  · have hle : (q t)⁻¹ ≤ (q t₁)⁻¹ := hanti ht₁ ht (le_of_not_ge h)
    refine le_trans ?_ (le_max_right _ _)
    calc t * (q t)⁻¹ ≤ 1 * (q t₁)⁻¹ :=
          mul_le_mul (by linarith [ht.2]) hle hq zero_le_one
      _ = (q t₁)⁻¹ := one_mul _

/-- Non-vacuity of `exists_abs_integral_scaledIocIndicator_le`: `q ≡ 1` under the uniform law on
`[0, 1]` (there `P f_t = t`). -/
theorem exists_abs_integral_scaledIocIndicator_le_one :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      |∫ y, scaledIocIndicator (fun _ => 1) t y ∂(volume.restrict (Icc (0 : ℝ) 1))| ≤ C := by
  refine exists_abs_integral_scaledIocIndicator_le ?_ (fun _ _ => zero_le_one)
    (fun _ _ _ _ _ => le_rfl) ?_
  · rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))]
  · simp only [inv_one, mul_one]
    have h := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h

/-- The function `x ↦ 1_{(s,1]}(x)/√(x − s)` of Example 2.11.15 (p. 305). -/
noncomputable def invSqrtSubIndicator (s : ℝ) (y : ℝ) : ℝ :=
  (Ioc s 1).indicator (fun y => (√(y - s))⁻¹) y

/-- **The `L₂,∞(P)`-norm of `x ↦ 1_{(s,1]}(x)/√(x − s)` equals `1`** (Example 2.11.15, p. 305):
under the uniform law on `[0, 1]`, `sup_{x>0} x² P(1_{(s,1]}/√(· − s) > x) = 1` for every
`0 ≤ s < 1` (the square of the norm; the norm is its square root, also `1`). -/
theorem iSup_sq_mul_measure_inv_sqrt_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ⨆ (x : ℝ) (_ : 0 < x), ENNReal.ofReal (x ^ 2) *
      volume.restrict (Icc (0 : ℝ) 1) {y | x < invSqrtSubIndicator s y} = 1 := by
  -- the level sets
  have hset : ∀ x : ℝ, 0 < x → {y | x < invSqrtSubIndicator s y} ⊆ Ioo s (s + (x ^ 2)⁻¹) := by
    intro x hx y hy
    simp only [mem_ofPred_eq, invSqrtSubIndicator] at hy
    by_cases hmem : y ∈ Ioc s 1
    · rw [indicator_of_mem hmem] at hy
      have hpos : 0 < √(y - s) := Real.sqrt_pos.2 (sub_pos.2 hmem.1)
      have h1 : √(y - s) < x⁻¹ := (lt_inv_comm₀ hx hpos).1 hy
      have h2 : y - s < x⁻¹ ^ 2 := (Real.sqrt_lt' (inv_pos.2 hx)).1 h1
      rw [inv_pow] at h2
      exact ⟨hmem.1, by linarith⟩
    · rw [indicator_of_notMem hmem] at hy
      exact absurd hy (not_lt.2 hx.le)
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · calc ENNReal.ofReal (x ^ 2) * volume.restrict (Icc (0 : ℝ) 1)
          {y | x < invSqrtSubIndicator s y}
        ≤ ENNReal.ofReal (x ^ 2) * volume (Ioo s (s + (x ^ 2)⁻¹)) := by
          exact mul_le_mul_of_nonneg_left ((Measure.restrict_apply_le _ _).trans
            (measure_mono (hset x hx))) zero_le
      _ = 1 := by
          rw [Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity),
            mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  · -- the value `1` at `x = (1 − s)^{-1/2}`
    set x₀ : ℝ := (√(1 - s))⁻¹
    have hs1' : 0 < 1 - s := sub_pos.2 hs1
    have hx₀ : 0 < x₀ := inv_pos.2 (Real.sqrt_pos.2 hs1')
    have heq : {y | x₀ < invSqrtSubIndicator s y} = Ioo s 1 := by
      ext y
      simp only [mem_ofPred_eq, invSqrtSubIndicator, mem_Ioo]
      constructor
      · intro hy
        by_cases hmem : y ∈ Ioc s 1
        · rw [indicator_of_mem hmem] at hy
          have hpos : 0 < √(y - s) := Real.sqrt_pos.2 (sub_pos.2 hmem.1)
          have hy' : (√(1 - s))⁻¹ < (√(y - s))⁻¹ := hy
          have h1 : √(y - s) < √(1 - s) := (inv_lt_inv₀ (Real.sqrt_pos.2 hs1') hpos).1 hy'
          have h2 : y - s < 1 - s := (Real.sqrt_lt_sqrt_iff (sub_pos.2 hmem.1).le).1 h1
          exact ⟨hmem.1, by linarith⟩
        · rw [indicator_of_notMem hmem] at hy
          exact absurd hy (not_lt.2 hx₀.le)
      · rintro ⟨h1, h2⟩
        rw [indicator_of_mem (show y ∈ Ioc s 1 from ⟨h1, h2.le⟩)]
        exact (inv_lt_inv₀ (Real.sqrt_pos.2 hs1') (Real.sqrt_pos.2 (sub_pos.2 h1))).2
          (Real.sqrt_lt_sqrt (sub_pos.2 h1).le (by linarith))
    refine le_iSup₂_of_le x₀ hx₀ (le_of_eq ?_)
    rw [heq, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs0 le_rfl)), Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by positivity), inv_pow, Real.sq_sqrt hs1'.le,
      inv_mul_cancel₀ hs1'.ne', ENNReal.ofReal_one]

end EmpiricalProcess
