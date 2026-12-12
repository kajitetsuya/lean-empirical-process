/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MFreeShiftedPair
import Mathlib.Order.Interval.Set.Infinite

/-!
# Parameter and rate identification in the divergent-envelope model

The common original class is infinite, and the nested square root defining
its growing shift is exactly the fourth root. These identify the concrete
model for corrected Theorem 2.8.10 of van der Vaart and Wellner (2023), p. 265.
-/

namespace EmpiricalProcess

open Set

/-- The original discontinuous-mean class in the Theorem 2.8.10 example
(van der Vaart and Wellner (2023), p. 265) is genuinely infinite. Evaluation
at data (1,0) recovers the negative of the parameter. -/
theorem shiftedPairFunction_infinite : (range shiftedPairFunction).Infinite := by
  have hinj : Function.Injective shiftedPairFunction := by
    intro s t h
    apply Subtype.ext
    have he := congrFun h (1, 0)
    norm_num [shiftedPairFunction, clampZeroFour] at he
    linarith
  have hI : Infinite shiftedPairIndex :=
    (Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
  exact infinite_range_of_injective hinj

/-- The nested square root defining the divergent shift is EXACTLY
(n+1)^(1/4), identifying the rate in the Theorem 2.8.10 nonvacuity model
(van der Vaart and Wellner (2023), p. 265). -/
theorem growingPairShift_eq_rpow (n : ℕ) :
    growingPairShift n = ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  rw [growingPairShift, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 1)]
  norm_num

end EmpiricalProcess
