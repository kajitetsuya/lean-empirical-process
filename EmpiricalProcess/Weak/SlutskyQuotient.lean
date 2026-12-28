/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ExtendedContinuousMapping

/-!
# Slutsky's lemma for quotients

van der Vaart and Wellner (2023), p. 32, after Example 1.4.7: if `Xα ⇝ X` and `Yα ⇝ c` with
`c` a constant, then `Xα / Yα ⇝ X / c` provided `c ≠ 0`. The sum and product forms are
`weakConv_add_const` and `weakConv_smul_const` in `EmpiricalProcess.Weak.ExtendedContinuousMapping`.

The book obtains all three from the joint convergence `(Xα, Yα) ⇝ (X, c)` (Example 1.4.7)
and the continuous mapping theorem. Division is not continuous at `y = 0`, so here the map
`(x, y) ↦ y⁻¹ x` is replaced by the continuous map `(x, y) ↦ (clamp y)⁻¹ x`, where `clamp`
keeps `y` within distance `|c|/2` of `c`; the two agree whenever `|y - c| ≤ |c|/2`, which
happens with outer probability tending to one, and Lemma 1.10.2 (i)
(`WeakConv.of_distTendstoOuterProb`) closes the gap. As in `Refinements`, the hypothesis
`Yα ⇝ c` is used in the equivalent form `Yα →P* c` (Lemma 1.10.2 (iii)) and `X` need not
be separable.

## Main declarations

* `weakConv_inv_smul_const`: `Yα⁻¹ Xα ⇝ c⁻¹ X` for `Xα` in a real normed space.
* `weakConv_div_const`: `Xα / Yα ⇝ X / c` for real `Xα`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set

section Clamp

/-- `y` moved into the closed ball of radius `|c|/2` around `c`. -/
private noncomputable def clampNear (c y : ℝ) : ℝ :=
  c + max (-(|c| / 2)) (min (|c| / 2) (y - c))

private theorem continuous_clampNear (c : ℝ) : Continuous (clampNear c) := by
  unfold clampNear
  fun_prop

private theorem abs_clampNear_sub_le (c y : ℝ) : |clampNear c y - c| ≤ |c| / 2 := by
  have hc : 0 ≤ |c| / 2 := by positivity
  unfold clampNear
  rw [add_sub_cancel_left, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clampNear_eq {c y : ℝ} (h : |y - c| ≤ |c| / 2) : clampNear c y = y := by
  unfold clampNear
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]
  ring

private theorem clampNear_ne_zero {c : ℝ} (hc : c ≠ 0) (y : ℝ) : clampNear c y ≠ 0 := by
  intro h0
  have h := abs_clampNear_sub_le c y
  rw [h0, zero_sub, abs_neg] at h
  have : 0 < |c| := abs_pos.2 hc
  linarith

private theorem clampNear_self (c : ℝ) : clampNear c c = c :=
  clampNear_eq (by simp; positivity)

end Clamp

section SlutskyQuotient

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- **Slutsky's lemma, quotients** (p. 32, after Example 1.4.7): if `Xα ⇝ L` in a real normed
space and the scalars `Yα →P* c` with `c ≠ 0`, then `Yα⁻¹ Xα ⇝ c⁻¹ X`. -/
theorem weakConv_inv_smul_const {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → ℝ} {L : Measure D}
    [IsProbabilityMeasure L] {c : ℝ} (hc : c ≠ 0) (hX : WeakConv μ X l L)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (Y i ω) c}) l (𝓝 0)) :
    WeakConv μ (fun i ω => (Y i ω)⁻¹ • X i ω) l (L.map fun x => c⁻¹ • x) := by
  have hh : Continuous fun p : D × ℝ => (clampNear c p.2)⁻¹ • p.1 :=
    (((continuous_clampNear c).comp continuous_snd).inv₀
      fun p => clampNear_ne_zero hc p.2).smul continuous_fst
  have h1 := weakConv_map_prod_const hX hY hh
  simp only [clampNear_self] at h1
  refine h1.of_distTendstoOuterProb fun ε hε => ?_
  have hc2 : 0 < |c| / 2 := half_pos (abs_pos.2 hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY _ hc2)
    (fun _ => zero_le) fun i => measure_mono fun ω hω => ?_
  change ε < dist ((clampNear c (Y i ω))⁻¹ • X i ω) ((Y i ω)⁻¹ • X i ω) at hω
  change |c| / 2 < dist (Y i ω) c
  by_contra hle
  rw [not_lt, Real.dist_eq] at hle
  rw [clampNear_eq hle, dist_self] at hω
  exact lt_irrefl _ (hε.trans hω)

/-- **Slutsky's lemma, real quotients** (p. 32, after Example 1.4.7): if real `Xα ⇝ L` and
`Yα →P* c` with `c ≠ 0`, then `Xα / Yα ⇝ X / c`. -/
theorem weakConv_div_const {X Y : ∀ i, Ω i → ℝ} {L : Measure ℝ} [IsProbabilityMeasure L]
    {c : ℝ} (hc : c ≠ 0) (hX : WeakConv μ X l L)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < dist (Y i ω) c}) l (𝓝 0)) :
    WeakConv μ (fun i ω => X i ω / Y i ω) l (L.map fun x => x / c) := by
  have h := weakConv_inv_smul_const hc hX hY
  simp only [smul_eq_mul] at h
  simpa only [div_eq_inv_mul] using h

end SlutskyQuotient

end EmpiricalProcess
