/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.CoveringDesign

/-!
# An explicit threshold for the designs of Eisenstat and Angluin

Eisenstat and Angluin (2006, §5, pp. 4–5) show by a random construction that for all
sufficiently large `n` some class on `n 2ⁿ` points has their Properties 1–3
(`IsUnionCoveringDesign`); no threshold is given. The counting proof of that construction
(`CoveringDesign.firstMoment_lt_one`) needs `n ≥ 3`, `4 n² ≤ 2ⁿ` and `122880 n¹¹ < 2ⁿ`. Here
these conditions are shown to hold for every `n ≥ 88`, and `88` is the least such threshold
(`122880 · 87¹¹ ≥ 2⁸⁷`).

## Main results

* `CoveringDesign.numerical_conditions_of_le`: `4 n² ≤ 2ⁿ` and `122880 n¹¹ < 2ⁿ` for `n ≥ 88`.
* `CoveringDesign.not_mul_pow_eleven_lt_two_pow_eightySeven`: the second condition fails at
  `n = 87`.
* `CoveringDesign.exists_isUnionCoveringDesign_of_le`: for every `n ≥ 88` some class on `n 2ⁿ`
  points has Properties 1–3.

## Scope

The threshold `88` is the least one for which the sufficient numerical conditions of this
counting proof hold for every larger `n`. It is not claimed to be the least `n` for which designs
with Properties 1–3 exist; that question is not addressed.

## References

D. Eisenstat and D. Angluin (2006), *The VC dimension of k-fold union*, Technical Report
YALEU/DCS/TR-1360, Yale University; Inform. Process. Lett. 101(5) (2007), 181–184. §4
(Properties 1–3), §5 (the construction).
-/

namespace EmpiricalProcess

namespace CoveringDesign

/-- `4 n² ≤ 2ⁿ` and `122880 n¹¹ < 2ⁿ` for every `n ≥ 88`. -/
theorem numerical_conditions_of_le {n : ℕ} (hn : 88 ≤ n) :
    4 * n ^ 2 ≤ 2 ^ n ∧ 122880 * n ^ 11 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => constructor <;> norm_num
  | succ n hn ih =>
    obtain ⟨ih2, ih11⟩ := ih
    refine ⟨?_, ?_⟩
    · have : 4 * (n + 1) ^ 2 ≤ 2 * (4 * n ^ 2) := by nlinarith
      rw [pow_succ 2 n]
      omega
    · have h1 : (16 * (n + 1)) ^ 11 ≤ (17 * n) ^ 11 := Nat.pow_le_pow_left (by omega) 11
      rw [mul_pow, mul_pow] at h1
      have h2 : 17 ^ 11 * n ^ 11 ≤ 16 ^ 11 * (2 * n ^ 11) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by norm_num)
      have h3 : (n + 1) ^ 11 ≤ 2 * n ^ 11 :=
        Nat.le_of_mul_le_mul_left (h1.trans h2) (by norm_num)
      rw [pow_succ 2 n]
      omega

/-- The threshold `88` cannot be lowered: `122880 · 87¹¹ ≥ 2⁸⁷`. -/
theorem not_mul_pow_eleven_lt_two_pow_eightySeven : ¬ (122880 * 87 ^ 11 < 2 ^ 87) := by norm_num

/-- **Eisenstat and Angluin (2006), §§4–5, with an explicit threshold**: for every `n ≥ 88` some
class on `n 2ⁿ` points has Properties 1–3. -/
theorem exists_isUnionCoveringDesign_of_le {n : ℕ} (hn : 88 ≤ n) :
    ∃ C, IsUnionCoveringDesign n C := by
  obtain ⟨h2, h11⟩ := numerical_conditions_of_le hn
  exact exists_isUnionCoveringDesign_of_lt_one (firstMoment_lt_one (by omega) h2 h11)

/-- `UnionCoveringDesignsExist` with the explicit threshold `n₀ = 88`. -/
theorem unionCoveringDesignsExist_of_le :
    ∀ n ≥ 88, ∃ C : Set (Set (Fin (n * 2 ^ n))), IsUnionCoveringDesign n C :=
  fun _ hn => exists_isUnionCoveringDesign_of_le hn

end CoveringDesign

end EmpiricalProcess
