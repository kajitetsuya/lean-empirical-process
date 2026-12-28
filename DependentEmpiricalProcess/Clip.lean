/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BetaNorm

/-!
# Clipping functions to a bounded interval

Brackets of a uniformly bounded class can be clipped to the same bounds.
-/

namespace DependentEmpiricalProcess

/-- The point of `[-M, M]` that is closest to `y`. -/
noncomputable def clip (M y : ℝ) : ℝ := max (-M) (min y M)

theorem measurable_clip (M : ℝ) : Measurable (clip M) := by unfold clip; fun_prop

theorem monotone_clip (M : ℝ) : Monotone (clip M) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem abs_clip_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clip M y| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_eq {M y : ℝ} (h : |y| ≤ M) : clip M y = y := by
  rw [clip, min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem clip_sub_clip_le (M : ℝ) {y z : ℝ} (h : y ≤ z) : clip M z - clip M y ≤ z - y := by
  simp only [clip]
  rcases max_cases (-M) (min y M) with h1 | h1 <;> rcases max_cases (-M) (min z M) with h2 | h2 <;>
    rcases min_cases y M with h3 | h3 <;> rcases min_cases z M with h4 | h4 <;> linarith

theorem abs_clip_sub_clip_le {M : ℝ} (hM : 0 ≤ M) (y z : ℝ) : |clip M z - clip M y| ≤ 2 * M := by
  have h1 := abs_le.1 (abs_clip_le hM y)
  have h2 := abs_le.1 (abs_clip_le hM z)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end DependentEmpiricalProcess
