/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.StationaryIncrementArgmax
import EmpiricalProcess.Probability.WeightedGaussianGrowth
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Proper compact moments and quadratic-drift shells

These are local quantitative derivations for continuous Gaussian criteria in the setting
of Cattaneo, Jansson and Nagasawa (2020), main pp. 2211–2212 and supplement pp. 14–18.
The printed curvature-estimator MSE expansions are distinct from moments of a selected
limit argmax. Compact second moments are genuine intermediate inputs to the inequalities
below, not consequences of continuity or stationary increments alone.

The compact norm is an actual closed-ball restriction norm. No global uniform norm on
the noncompact parameter space, independent shells, concentration oracle or sampling-risk
conclusion is used. Radius and Markov threshold are separate quantities.
-/

namespace EmpiricalProcess.ArgmaxMoments

open MeasureTheory Set Filter Topology
open EmpiricalProcess.WeightedGrowth EmpiricalProcess.StationaryArgmax
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open scoped ENNReal NNReal RealInnerProductSpace

section CompactShells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Proper non-strict Markov inequality for an actual compact norm square, with radius
and positive threshold independent. No probability or Gaussian premise is required. -/
theorem measure_growthBallNorm_ge_le {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} (hFm : Measurable F)
    {r t : ℝ} (ht : 0 < t)
    (hI : Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) P) :
    P {x | t ≤ growthBallNorm r (F x)} ≤
      ENNReal.ofReal ((∫ x, growthBallNorm r (F x) ^ 2 ∂P) / t ^ 2) := by
  have hm := (measurable_growthBallNorm_comp hFm r).pow_const 2
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hsub : {x | t ≤ growthBallNorm r (F x)} ⊆
      {x | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (growthBallNorm r (F x) ^ 2)} := by
    intro x hx
    change t ≤ growthBallNorm r (F x) at hx
    change ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (growthBallNorm r (F x) ^ 2)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hx 2)
  calc
    P {x | t ≤ growthBallNorm r (F x)} ≤
        P {x | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (growthBallNorm r (F x) ^ 2)} :=
      measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal (growthBallNorm r (F x) ^ 2) ∂P) /
        ENNReal.ofReal (t ^ 2) :=
      meas_ge_le_lintegral_div hm.ennreal_ofReal.aemeasurable
        (ENNReal.ofReal_pos.2 ht2).ne' ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((∫ x, growthBallNorm r (F x) ^ 2 ∂P) / t ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_div_of_pos ht2]

/-- Origin comparison and the actual coercive diagonal force a selected point in a
closed-lower, strict-upper dyadic shell to cross the appropriate upper-ball norm level. -/
theorem dyadic_shell_bound (f : C(E, ℝ)) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (s : E) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (h0 : f 0 = 0) (hCompare : f 0 ≤ f s - argmaxQuadratic H s)
    (hCoerce : ∀ t : E, κ * ‖t‖ ^ 2 ≤ argmaxQuadratic H t)
    (j : ℕ) (hLower : (2 : ℝ) ^ j * R ≤ ‖s‖)
    (hUpper : ‖s‖ < (2 : ℝ) ^ (j + 1) * R) :
    κ * ((2 : ℝ) ^ j * R) ^ 2 ≤
      growthBallNorm ((2 : ℝ) ^ (j + 1) * R) f := by
  have hM := abs_apply_le_growthBallNorm f ((2 : ℝ) ^ (j + 1) * R) s hUpper.le
  have hq : κ * ‖s‖ ^ 2 ≤ f s := by
    rw [h0] at hCompare
    linarith [hCoerce s]
  have hLower0 : 0 ≤ (2 : ℝ) ^ j * R :=
    (mul_pos (pow_pos (by norm_num) j) hR).le
  calc
    κ * ((2 : ℝ) ^ j * R) ^ 2 ≤ κ * ‖s‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLower0 hLower 2) hκ.le
    _ ≤ f s := hq
    _ ≤ |f s| := le_abs_self _
    _ ≤ growthBallNorm ((2 : ℝ) ^ (j + 1) * R) f := hM

end CompactShells

/-- Actual adjacent dyadic shells cover every real point above a positive starting
radius, including points exactly equal to a dyadic lower endpoint. -/
theorem exists_dyadic_shell_of_le {x R : ℝ} (hR : 0 < R) (hRx : R ≤ x) :
    ∃ j : ℕ, (2 : ℝ) ^ j * R ≤ x ∧ x < (2 : ℝ) ^ (j + 1) * R := by
  have hx : 1 ≤ x / R := (le_div_iff₀ hR).2 (by simpa only [one_mul] using hRx)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  exact ⟨j, (le_div_iff₀ hR).1 hj, (div_lt_iff₀ hR).1 hj'⟩

/-- The actual upper-radius second-moment bound divided by the square of the lower-shell
coercivity threshold. Nonnegative c gives a nonnegative probability majorant. -/
noncomputable def dyadicShellMajorant (κ R c : ℝ) (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ (j + 1) * R * c) / (κ ^ 2 * ((2 : ℝ) ^ j * R) ^ 4)

/-- The actual shell coefficient has ratio one eighth; positivity of κ and R justifies
every denominator cancellation without excluding c=0. -/
theorem dyadicShellMajorant_eq_geometric {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : ℝ) (j : ℕ) :
    dyadicShellMajorant κ R c j =
      (2 * c / (κ ^ 2 * R ^ 3)) * (1 / 8 : ℝ) ^ j := by
  have hpow : ((2 : ℝ) ^ 3) ^ j = ((2 : ℝ) ^ j) ^ 3 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 j]
  have hgeom : (1 / 8 : ℝ) ^ j = (((2 : ℝ) ^ j) ^ 3)⁻¹ := by
    rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, inv_pow, hpow]
  rw [dyadicShellMajorant, pow_succ, hgeom]
  field_simp [hκ.ne', hR.ne']

/-- Genuine real summability of the actual shell majorants, established before any
extended-real sum conversion or probability finiteness conclusion. -/
theorem summable_dyadicShellMajorant {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (c : ℝ) :
    Summable (dyadicShellMajorant κ R c) := by
  have he : dyadicShellMajorant κ R c =
      (fun j : ℕ ↦ (2 * c / (κ ^ 2 * R ^ 3)) * (1 / 8 : ℝ) ^ j) :=
    funext fun j ↦ dyadicShellMajorant_eq_geometric hκ hR c j
  rw [he]
  exact (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 8 : ℝ)| < 1)).mul_left _

/-- The proper geometric series gives the explicit dyadic coefficient sixteen sevenths.
This is a local shell calculation, not an asserted sharp Gaussian-tail constant. -/
theorem tsum_dyadicShellMajorant {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (c : ℝ) :
    (∑' j : ℕ, dyadicShellMajorant κ R c j) =
      (16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3) := by
  let C : ℝ := 2 * c / (κ ^ 2 * R ^ 3)
  have hs : HasSum (fun j : ℕ ↦ C * (1 / 8 : ℝ) ^ j) (C * (1 - (1 / 8 : ℝ))⁻¹) :=
    (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 8 : ℝ)| < 1)).mul_left C
  calc
    (∑' j : ℕ, dyadicShellMajorant κ R c j) =
        ∑' j : ℕ, C * (1 / 8 : ℝ) ^ j :=
      tsum_congr fun j ↦ dyadicShellMajorant_eq_geometric hκ hR c j
    _ = C * (1 - (1 / 8 : ℝ))⁻¹ := hs.tsum_eq
    _ = (16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3) := by
      dsimp only [C]
      norm_num; ring

/-- Nonnegative actual shell majorants have the stated FINITE ENNReal sum, including
the zero-moment case. Summability is proved before converting the real series. -/
theorem tsum_ofReal_dyadicShellMajorant {κ R c : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hc : 0 ≤ c) :
    (∑' j : ℕ, ENNReal.ofReal (dyadicShellMajorant κ R c j)) =
      ENNReal.ofReal ((16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ by unfold dyadicShellMajorant; positivity)
    (summable_dyadicShellMajorant hκ hR c)]
  rw [tsum_dyadicShellMajorant hκ hR c]

section ArgmaxTails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A common proper compact second-moment bound and actual origin comparison give a
cubic outer tail bound for the SAME selected point. No measurability of the selector
is needed for this outer-measure inequality; moment conclusions require it separately. -/
theorem measure_norm_argmax_ge_le {A : Type*} [MeasurableSpace A]
    (P : Measure A) {F : A → C(E, ℝ)} {S : A → E} (hFm : Measurable F)
    (H : E →L[ℝ] E →L[ℝ] ℝ) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c)
    (h0 : ∀ᵐ x ∂P, F x 0 = 0)
    (hCompare : ∀ᵐ x ∂P, F x 0 ≤ F x (S x) - argmaxQuadratic H (S x))
    (hCoerce : ∀ s : E, κ * ‖s‖ ^ 2 ≤ argmaxQuadratic H s)
    (hI : ∀ r : ℝ, 0 < r → Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) P)
    (hM : ∀ r : ℝ, 0 < r → (∫ x, growthBallNorm r (F x) ^ 2 ∂P) ≤ r * c)
    {R : ℝ} (hR : 0 < R) :
    P {x | R ≤ ‖S x‖} ≤ ENNReal.ofReal ((16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3)) := by
  let B : ℕ → Set A := fun j ↦
    {x | κ * ((2 : ℝ) ^ j * R) ^ 2 ≤ growthBallNorm ((2 : ℝ) ^ (j + 1) * R) (F x)}
  have hCover : {x | R ≤ ‖S x‖} ≤ᵐ[P] ⋃ j : ℕ, B j := by
    filter_upwards [h0, hCompare] with x hx0 hxCompare
    intro hx
    change R ≤ ‖S x‖ at hx
    obtain ⟨j, hj, hj'⟩ := exists_dyadic_shell_of_le hR hx
    exact Set.mem_iUnion.2
      ⟨j, dyadic_shell_bound (F x) H (S x) hκ hR hx0 hxCompare hCoerce j hj hj'⟩
  have hEach (j : ℕ) : P (B j) ≤ ENNReal.ofReal (dyadicShellMajorant κ R c j) := by
    have hrj : 0 < (2 : ℝ) ^ (j + 1) * R := mul_pos (pow_pos (by norm_num) _) hR
    have htj : 0 < κ * ((2 : ℝ) ^ j * R) ^ 2 :=
      mul_pos hκ (sq_pos_of_pos (mul_pos (pow_pos (by norm_num) _) hR))
    have hMarkov := measure_growthBallNorm_ge_le P hFm
      (r := (2 : ℝ) ^ (j + 1) * R) htj (hI _ hrj)
    calc
      P (B j) ≤ ENNReal.ofReal
          ((∫ x, growthBallNorm ((2 : ℝ) ^ (j + 1) * R) (F x) ^ 2 ∂P) /
            (κ * ((2 : ℝ) ^ j * R) ^ 2) ^ 2) := hMarkov
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * R * c) /
          (κ * ((2 : ℝ) ^ j * R) ^ 2) ^ 2) :=
        ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (hM _ hrj) (sq_nonneg _))
      _ = ENNReal.ofReal (dyadicShellMajorant κ R c j) := by
        unfold dyadicShellMajorant
        have hd : (κ * ((2 : ℝ) ^ j * R) ^ 2) ^ 2 =
            κ ^ 2 * ((2 : ℝ) ^ j * R) ^ 4 := by ring
        rw [hd]
  calc
    P {x | R ≤ ‖S x‖} ≤ P (⋃ j : ℕ, B j) := measure_mono_ae hCover
    _ ≤ ∑' j : ℕ, P (B j) := measure_iUnion_le B
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (dyadicShellMajorant κ R c j) :=
      ENNReal.tsum_le_tsum hEach
    _ = ENNReal.ofReal ((16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3)) :=
      tsum_ofReal_dyadicShellMajorant hκ hR hc

end ArgmaxTails

/-- An actual single dyadic summand bounds a finite square without assuming pointwise
summability. The extended sum may initially be infinite. -/
theorem ofReal_sq_le_dyadic_indicator_sum (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (x ^ 2) ≤ 1 + ∑' n : ℕ,
      if (2 : ℝ) ^ n ≤ x then ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) else 0 := by
  classical
  by_cases hx1 : x < 1
  · have hs : x ^ 2 ≤ 1 := by nlinarith
    have hb : ENNReal.ofReal (x ^ 2) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs
    exact hb.trans (le_add_of_nonneg_right zero_le)
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (le_of_not_gt hx1)
      (by norm_num : (1 : ℝ) < 2)
    have hs : x ^ 2 ≤ (4 : ℝ) ^ (n + 1) := by
      calc
        x ^ 2 ≤ ((2 : ℝ) ^ (n + 1)) ^ 2 := pow_le_pow_left₀ hx hn'.le 2
        _ = (4 : ℝ) ^ (n + 1) := by
          rw [← pow_mul, Nat.mul_comm (n + 1) 2, pow_mul]
          norm_num
    have ht : ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) ≤
        ∑' j : ℕ, if (2 : ℝ) ^ j ≤ x then ENNReal.ofReal ((4 : ℝ) ^ (j + 1)) else 0 := by
      simpa only [ite_eq_left hn] using (ENNReal.le_tsum
        (f := fun j : ℕ ↦
          if (2 : ℝ) ^ j ≤ x then ENNReal.ofReal ((4 : ℝ) ^ (j + 1)) else 0) n)
    exact (ENNReal.ofReal_le_ofReal hs).trans
      (ht.trans (le_add_of_nonneg_left zero_le))

/-- The cubic tail combined with the square's dyadic coefficient has geometric ratio
one half. This identity contains no probabilistic or integrability assumption. -/
theorem dyadic_square_tail_coefficient (K : ℝ) (n : ℕ) :
    (4 : ℝ) ^ (n + 1) * (K / ((2 : ℝ) ^ n) ^ 3) =
      4 * K * (1 / 2 : ℝ) ^ n := by
  have hpow : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    calc
      (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n := by norm_num
      _ = ((2 : ℝ) ^ n) ^ 2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  rw [pow_succ, hpow, one_div, inv_pow]
  field_simp

/-- A proper real geometric series gives an actual finite ENNReal upper bound for the
dyadic square-integral coefficients. The zero-tail case is included. -/
theorem tsum_ofReal_dyadic_square_majorant {K : ℝ} (hK : 0 ≤ K) :
    (∑' n : ℕ, ENNReal.ofReal (4 * K * (1 / 2 : ℝ) ^ n)) = ENNReal.ofReal (8 * K) := by
  have hs : Summable (fun n : ℕ ↦ 4 * K * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left _
  have hsum : (∑' n : ℕ, 4 * K * (1 / 2 : ℝ) ^ n) = 8 * K := by
    have ht := (hasSum_geometric_of_abs_lt_one
      (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left (4 * K)
    calc
      (∑' n : ℕ, 4 * K * (1 / 2 : ℝ) ^ n) = (4 * K) * (1 - (1 / 2 : ℝ))⁻¹ := ht.tsum_eq
      _ = 8 * K := by norm_num; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs, hsum]

section SelectorMoments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The cubic norm tail yields a finite ENNReal square integral before any real-moment
identity is used. Tonelli applies to measurable nonnegative dyadic indicators. -/
theorem lintegral_sq_norm_le_of_cubic_tail {A : Type*} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] {S : A → E} (hSm : Measurable S)
    {K : ℝ} (hK : 0 ≤ K)
    (hTail : ∀ R : ℝ, 0 < R → P {x | R ≤ ‖S x‖} ≤ ENNReal.ofReal (K / R ^ 3)) :
    (∫⁻ x, ENNReal.ofReal (‖S x‖ ^ 2) ∂P) ≤ ENNReal.ofReal (1 + 8 * K) := by
  classical
  let B : ℕ → Set A := fun n ↦ {x | (2 : ℝ) ^ n ≤ ‖S x‖}
  let a : ℕ → A → ℝ≥0∞ := fun n ↦
    (B n).indicator (fun _ ↦ ENNReal.ofReal ((4 : ℝ) ^ (n + 1)))
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_le measurable_const hSm.norm
  have ham (n : ℕ) : Measurable (a n) := measurable_const.indicator (hBm n)
  have hdom (x : A) : ENNReal.ofReal (‖S x‖ ^ 2) ≤ 1 + ∑' n : ℕ, a n x := by
    change ENNReal.ofReal (‖S x‖ ^ 2) ≤ 1 + ∑' n : ℕ,
      if (2 : ℝ) ^ n ≤ ‖S x‖ then ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) else 0
    exact ofReal_sq_le_dyadic_indicator_sum ‖S x‖ (norm_nonneg _)
  have hi (n : ℕ) : (∫⁻ x, a n x ∂P) =
      ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) * P (B n) :=
    lintegral_indicator_const (hBm n) _
  have hFirst : (∫⁻ x, ENNReal.ofReal (‖S x‖ ^ 2) ∂P) ≤
      1 + ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) * P (B n) := by
    calc
      (∫⁻ x, ENNReal.ofReal (‖S x‖ ^ 2) ∂P) ≤
          ∫⁻ x, 1 + ∑' n : ℕ, a n x ∂P := lintegral_mono hdom
      _ = (∫⁻ _x : A, (1 : ℝ≥0∞) ∂P) + ∫⁻ x, ∑' n : ℕ, a n x ∂P :=
        lintegral_add_left measurable_const _
      _ = 1 + ∑' n : ℕ, ∫⁻ x, a n x ∂P := by
        rw [lintegral_const, measure_univ, mul_one,
          lintegral_tsum (fun n ↦ (ham n).aemeasurable)]
      _ = 1 + ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) * P (B n) :=
        congrArg (fun t : ℝ≥0∞ ↦ 1 + t) (tsum_congr hi)
  have hEach (n : ℕ) : ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) * P (B n) ≤
      ENNReal.ofReal (4 * K * (1 / 2 : ℝ) ^ n) := by
    have hp : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    calc
      ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) * P (B n) ≤
          ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) *
            ENNReal.ofReal (K / ((2 : ℝ) ^ n) ^ 3) :=
        mul_le_mul_of_nonneg_left (hTail _ hp) zero_le
      _ = ENNReal.ofReal (4 * K * (1 / 2 : ℝ) ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity), dyadic_square_tail_coefficient]
  calc
    (∫⁻ x, ENNReal.ofReal (‖S x‖ ^ 2) ∂P) ≤
        1 + ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) * P (B n) := hFirst
    _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (4 * K * (1 / 2 : ℝ) ^ n) :=
      add_le_add le_rfl (ENNReal.tsum_le_tsum hEach)
    _ = 1 + ENNReal.ofReal (8 * K) := by rw [tsum_ofReal_dyadic_square_majorant hK]
    _ = ENNReal.ofReal (1 + 8 * K) := by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 8 * K)).symm

/-- Proper square integrability and MemLp2 of the SAME measurable selector follow from
the cubic tail. The real moment is bounded only after its integrability is established. -/
theorem memLp_two_of_cubic_norm_tail [SecondCountableTopology E]
    {A : Type*} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] {S : A → E} (hSm : Measurable S)
    {K : ℝ} (hK : 0 ≤ K)
    (hTail : ∀ R : ℝ, 0 < R → P {x | R ≤ ‖S x‖} ≤ ENNReal.ofReal (K / R ^ 3)) :
    Integrable (fun x ↦ ‖S x‖ ^ 2) P ∧ MemLp S 2 P ∧
      (∫ x, ‖S x‖ ^ 2 ∂P) ≤ 1 + 8 * K := by
  have hBound := lintegral_sq_norm_le_of_cubic_tail P hSm hK hTail
  have hnn : 0 ≤ᵐ[P] (fun x ↦ ‖S x‖ ^ 2) := ae_of_all _ fun x ↦ sq_nonneg _
  have hFinite : HasFiniteIntegral (fun x ↦ ‖S x‖ ^ 2) P :=
    (hasFiniteIntegral_iff_ofReal hnn).2 (hBound.trans_lt ENNReal.ofReal_lt_top)
  have hInt : Integrable (fun x ↦ ‖S x‖ ^ 2) P :=
    ⟨(hSm.norm.pow_const 2).aestronglyMeasurable, hFinite⟩
  have hLp : MemLp S 2 P :=
    (memLp_two_iff_integrable_sq_norm hSm.aestronglyMeasurable).2 hInt
  refine ⟨hInt, hLp, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1 + 8 * K)).1
  rw [ofReal_integral_eq_lintegral_ofReal hInt hnn]
  exact hBound

end SelectorMoments

section CompactMomentTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A positive spatial dilation rescales the ACTUAL closed-ball norm by its domain,
without any pathwise self-similarity assumption. -/
theorem growthBallNorm_spatialProfileDilate (f : C(E, ℝ)) {r : ℝ} (hr : 0 < r) :
    growthBallNorm 1 (spatialProfileDilate r f) = growthBallNorm r f := by
  apply le_antisymm
  · change ‖globalProfileRestriction 1 (spatialProfileDilate r f)‖ ≤ growthBallNorm r f
    apply (ContinuousMap.norm_le (globalProfileRestriction 1 (spatialProfileDilate r f))
      (growthBallNorm_nonneg r f)).2
    intro b
    have hb : ‖b.1‖ ≤ (1 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using b.2
    have hmem : ‖r • b.1‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left hb hr.le).trans_eq (mul_one r)
    change ‖spatialProfileDilate r f b.1‖ ≤ growthBallNorm r f
    rw [Real.norm_eq_abs, spatialProfileDilate_apply]
    exact abs_apply_le_growthBallNorm f r (r • b.1) hmem
  · change ‖globalProfileRestriction r f‖ ≤ growthBallNorm 1 (spatialProfileDilate r f)
    apply (ContinuousMap.norm_le (globalProfileRestriction r f)
      (growthBallNorm_nonneg 1 (spatialProfileDilate r f))).2
    intro s
    have hs : ‖s.1‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using s.2
    have hb : r⁻¹ • s.1 ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr)]
      calc
        r⁻¹ * ‖s.1‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    let b : Metric.closedBall (0 : E) 1 := ⟨r⁻¹ • s.1, hb⟩
    have hpoint : spatialProfileDilate r f b.1 = f s.1 := by
      rw [spatialProfileDilate_apply]
      dsimp only [b]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hbNorm : ‖b.1‖ ≤ (1 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using b.2
    change ‖f s.1‖ ≤ growthBallNorm 1 (spatialProfileDilate r f)
    rw [Real.norm_eq_abs, ← hpoint]
    exact abs_apply_le_growthBallNorm (spatialProfileDilate r f) 1 b.1 hbNorm

/-- The compact norm of a fixed amplitude dilation is sqrt(r) times the original norm.
The square root is nonnegative even for totalized negative arguments. -/
theorem growthBallNorm_amplitudeProfileDilate (f : C(E, ℝ)) (r : ℝ) :
    growthBallNorm 1 (amplitudeProfileDilate r f) = Real.sqrt r * growthBallNorm 1 f := by
  have he : globalProfileRestriction 1 (amplitudeProfileDilate r f) =
      Real.sqrt r • globalProfileRestriction 1 f := by
    ext b
    change amplitudeProfileDilate r f b.1 = Real.sqrt r * f b.1
    exact amplitudeProfileDilate_apply r f b.1
  change ‖globalProfileRestriction 1 (amplitudeProfileDilate r f)‖ =
    Real.sqrt r * ‖globalProfileRestriction 1 f‖
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r)]

/-- ONE proper unit compact observable and actual positive-scale WHOLE law identities
derive proper second moments at EVERY radius for the SAME selected process. Properness
is transported before real integral algebra; no Gaussian or selector premise is needed. -/
theorem proper_compact_second_moments_of_whole_scaling
    {A : Type*} [MeasurableSpace A] (P : Measure A) {F : A → C(E, ℝ)}
    (hFm : Measurable F)
    (hI1 : Integrable (fun x ↦ growthBallNorm 1 (F x) ^ 2) P)
    (hScale : ∀ r : ℝ, 0 < r →
      (P.map F).map (spatialProfileDilate r) = (P.map F).map (amplitudeProfileDilate r)) :
    let c : ℝ := ∫ x, growthBallNorm 1 (F x) ^ 2 ∂P
    0 ≤ c ∧ ∀ r : ℝ, 0 < r →
      Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) P ∧
      (∫ x, growthBallNorm r (F x) ^ 2 ∂P) = r * c := by
  let c : ℝ := ∫ x, growthBallNorm 1 (F x) ^ 2 ∂P
  refine ⟨integral_nonneg (fun x ↦ sq_nonneg _), ?_⟩
  intro r hr
  let G : C(E, ℝ) → ℝ := fun f ↦ growthBallNorm 1 f ^ 2
  have hGm : Measurable G := (continuous_growthBallNorm 1).measurable.pow_const 2
  have hAm : Measurable (spatialProfileDilate (E := E) r) :=
    (spatialProfileDilate r).continuous.measurable
  have hBm : Measurable (amplitudeProfileDilate (E := E) r) :=
    (amplitudeProfileDilate r).continuous.measurable
  have hAfun : (fun x ↦ G (spatialProfileDilate r (F x))) =
      (fun x ↦ growthBallNorm r (F x) ^ 2) := by
    funext x
    exact congrArg (fun a : ℝ ↦ a ^ 2) (growthBallNorm_spatialProfileDilate (F x) hr)
  have hBfun : (fun x ↦ G (amplitudeProfileDilate r (F x))) =
      (fun x ↦ r * growthBallNorm 1 (F x) ^ 2) := by
    funext x
    dsimp only [G]
    rw [growthBallNorm_amplitudeProfileDilate, mul_pow, Real.sq_sqrt hr.le]
  have hIB : Integrable (fun x ↦ G (amplitudeProfileDilate r (F x))) P := by
    rw [hBfun]
    exact hI1.const_mul r
  have hLaw : P.map (fun x ↦ spatialProfileDilate r (F x)) =
      P.map (fun x ↦ amplitudeProfileDilate r (F x)) :=
    (Measure.map_map hAm hFm).symm.trans ((hScale r hr).trans (Measure.map_map hBm hFm))
  have hIBmap : Integrable G (P.map (fun x ↦ amplitudeProfileDilate r (F x))) :=
    (integrable_map_measure (μ := P) (g := G)
      (f := fun x : A ↦ amplitudeProfileDilate r (F x))
      hGm.aestronglyMeasurable (hBm.comp hFm).aemeasurable).2 hIB
  have hIAmap : Integrable G (P.map (fun x ↦ spatialProfileDilate r (F x))) := by
    rw [hLaw]
    exact hIBmap
  have hIA : Integrable (fun x ↦ G (spatialProfileDilate r (F x))) P :=
    (integrable_map_measure (μ := P) (g := G)
      (f := fun x : A ↦ spatialProfileDilate r (F x))
      hGm.aestronglyMeasurable (hAm.comp hFm).aemeasurable).1 hIAmap
  have hIr : Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) P := by
    rw [← hAfun]
    exact hIA
  refine ⟨hIr, ?_⟩
  calc
    (∫ x, growthBallNorm r (F x) ^ 2 ∂P) =
        ∫ x, G (spatialProfileDilate r (F x)) ∂P := by rw [hAfun]
    _ = ∫ f, G f ∂P.map (fun x ↦ spatialProfileDilate r (F x)) :=
      (integral_map (μ := P) (f := G)
        (φ := fun x : A ↦ spatialProfileDilate r (F x))
        (hAm.comp hFm).aemeasurable hGm.aestronglyMeasurable).symm
    _ = ∫ f, G f ∂P.map (fun x ↦ amplitudeProfileDilate r (F x)) := by rw [hLaw]
    _ = ∫ x, G (amplitudeProfileDilate r (F x)) ∂P :=
      integral_map (μ := P) (f := G)
        (φ := fun x : A ↦ amplitudeProfileDilate r (F x))
        (hBm.comp hFm).aemeasurable hGm.aestronglyMeasurable
    _ = ∫ x, r * growthBallNorm 1 (F x) ^ 2 ∂P := by rw [hBfun]
    _ = r * c := by
      simpa only [c] using integral_const_mul (μ := P) r (fun x ↦ growthBallNorm 1 (F x) ^ 2)

end CompactMomentTransport

/-- Invariance under the actual zero-anchored WHOLE increment map forces the origin
to vanish almost everywhere. The AE transfer needs no Gaussian or probability premise. -/
theorem ae_origin_zero_of_whole_shift_zero {V : Type*} [NormedAddCommGroup V]
    {A : Type*} [MeasurableSpace A] (P : Measure A) {F : A → C(V, ℝ)}
    (hFm : Measurable F)
    (hI0 : (P.map F).map (anchoredProfileShift (0 : V)) = P.map F) :
    ∀ᵐ x ∂P, F x 0 = 0 := by
  let Z : Set C(V, ℝ) := {f | f 0 = 0}
  have hEval : Measurable (fun f : C(V, ℝ) ↦ f 0) :=
    ContinuousMap.measurable_eval (0 : V)
  have hZm : MeasurableSet Z := measurableSet_eq_fun hEval measurable_const
  have hTm : Measurable (anchoredProfileShift (E := V) 0) :=
    (anchoredProfileShift 0).continuous.measurable
  have hLaw : P.map (fun x ↦ anchoredProfileShift 0 (F x)) = P.map F :=
    (Measure.map_map hTm hFm).symm.trans hI0
  have hShift : ∀ᵐ x ∂P, anchoredProfileShift 0 (F x) ∈ Z :=
    ae_of_all _ fun x ↦ anchoredProfileShift_zero 0 (F x)
  have hPush : ∀ᵐ f ∂P.map (fun x ↦ anchoredProfileShift 0 (F x)), f ∈ Z :=
    (ae_map_iff (hTm.comp hFm).aemeasurable hZm).2 hShift
  rw [hLaw] at hPush
  exact (ae_map_iff hFm.aemeasurable hZm).1 hPush

section PositiveDiagonalApplication

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Positive diagonal derives ONE quantitative coercivity constant internally. Together
with actual compact moments and origin comparison it gives the SAME selector's cubic
tail, proper second moment and MemLp2. The zero-anchored law supplies AE origin zero;
neither a user-supplied coercivity constant nor an origin-zero premise is added here. -/
theorem argmax_tail_and_memLp_of_posDef {A : Type*} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] {F : A → C(E, ℝ)} {S : A → E}
    (hFm : Measurable F) (hSm : Measurable S)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hpd : ∀ s : E, s ≠ 0 → 0 < H s s)
    (hI0 : (P.map F).map (anchoredProfileShift (0 : E)) = P.map F)
    (hCompare : ∀ᵐ x ∂P, F x 0 ≤ F x (S x) - argmaxQuadratic H (S x))
    {c : ℝ} (hc : 0 ≤ c)
    (hI : ∀ r : ℝ, 0 < r → Integrable (fun x ↦ growthBallNorm r (F x) ^ 2) P)
    (hM : ∀ r : ℝ, 0 < r → (∫ x, growthBallNorm r (F x) ^ 2 ∂P) ≤ r * c) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ s : E, κ * ‖s‖ ^ 2 ≤ argmaxQuadratic H s) ∧
      (∀ R : ℝ, 0 < R → P {x | R ≤ ‖S x‖} ≤
        ENNReal.ofReal ((16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3))) ∧
      Integrable (fun x ↦ ‖S x‖ ^ 2) P ∧ MemLp S 2 P ∧
      (∫ x, ‖S x‖ ^ 2 ∂P) ≤ 1 + (128 / 7 : ℝ) * c / κ ^ 2 := by
  obtain ⟨κ, hκ, hκH⟩ := EmpiricalProcess.CubeRoot.exists_coercive_of_posDef H hpd
  have hCoerce (s : E) : κ * ‖s‖ ^ 2 ≤ argmaxQuadratic H s := by
    change κ * ‖s‖ ^ 2 ≤ H s s / 2
    nlinarith [hκH s]
  have h0 := ae_origin_zero_of_whole_shift_zero P hFm hI0
  have hTail (R : ℝ) (hR : 0 < R) : P {x | R ≤ ‖S x‖} ≤
      ENNReal.ofReal ((16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3)) :=
    measure_norm_argmax_ge_le P hFm H hκ hc h0 hCompare hCoerce hI hM hR
  let K : ℝ := (16 / 7 : ℝ) * c / κ ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hTailK (R : ℝ) (hR : 0 < R) :
      P {x | R ≤ ‖S x‖} ≤ ENNReal.ofReal (K / R ^ 3) := by
    have he : (16 / 7 : ℝ) * c / (κ ^ 2 * R ^ 3) = K / R ^ 3 := by
      dsimp only [K]
      ring
    exact (hTail R hR).trans_eq (congrArg ENNReal.ofReal he)
  obtain ⟨hInt, hLp, hBound⟩ := memLp_two_of_cubic_norm_tail P hSm hK hTailK
  refine ⟨κ, hκ, hCoerce, hTail, hInt, hLp, ?_⟩
  calc
    (∫ x, ‖S x‖ ^ 2 ∂P) ≤ 1 + 8 * K := hBound
    _ = 1 + (128 / 7 : ℝ) * c / κ ^ 2 := by
      dsimp only [K]
      ring

end PositiveDiagonalApplication

end EmpiricalProcess.ArgmaxMoments
