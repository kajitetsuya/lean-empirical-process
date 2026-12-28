/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.SupConcentrationMedianSixteen
import EmpiricalProcess.BernoulliProcess.SudakovMinoration

/-!
# The Bernoulli concentration inequality with Laplace-transform constant `4`

Theorem 2.5 (p. 1176) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the sub-Gaussian Laplace-transform form `BernoulliConcentration L₁`, with `L₁ = 4`. Here
`L₁` names the Laplace-transform constant; [BL14] uses `L₁` for the mean-centered tail constant,
which this gives as `4 · 4 = 16`. For
`S = max_{t ∈ F} (aₜ + ∑ᵢ yₜᵢ εᵢ)` over a finite nonempty `F` with `‖y_t‖₂ ≤ σ` on `F`,
`E exp(λ (S − E S)) ≤ exp(4 λ² σ²)` for every real `λ`.

## Route

The convex property `(τ)` on `{−1, 1}ⁿ` with Maurey's cost `|x − y|²/16`
(`fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one_sixteen`; B. Maurey (1991), Some deviation
inequalities, *Geom. Funct. Anal.* 1, 188–197, cost `|x − y|²/4` for coordinates in intervals of
length `1`) is applied to the convex function `f = μ S` (`μ ≥ 0`, `S(x) = max_t (aₜ + ⟨y_t, x⟩)`
on `ℝⁿ`) and the minorant `h = μ S − 4 μ² σ²`: since `S` is `σ`-Lipschitz,
`μ S(x) ≤ μ S(z) + 4 μ² σ² + |x − z|²/16` (`mul_shiftedSupLin_le_four`, by
`μ p ≤ μ σ |x − z| ≤ 4 μ² σ² + |x − z|²/16`). This gives
`E exp(μ S) · E exp(−μ S) ≤ exp(4 μ² σ²)` and, by Jensen's inequality,
`E exp(μ (S − E S)) ≤ exp(4 μ² σ²)`. The same argument with the cost `|x − y|²/32` gives the
constant `8` (`bernoulliConcentration`).

## Main declarations

* `bernoulliConcentration_four`: **Theorem 2.5** of [BL14], as `BernoulliConcentration 4`.
* `fintypeAvg_ite_shiftedSup_sub_ge_le_sixteen`, `fintypeAvg_ite_shiftedSup_sub_le_le_sixteen`:
  the centered tails `P(S − E S ≥ u) ≤ exp(−u²/(16 σ²))` and `P(S − E S ≤ −u) ≤ exp(−u²/(16 σ²))`,
  hence `P(|S − E S| ≥ u) ≤ 2 exp(−u²/(16 σ²))` (the paper's own `L₁`, the mean-centered tail
  constant, is `16` here).
* `abs_median_sub_fintypeAvg_shiftedSup_le_sixteen`: `|Med S − E S| ≤ √(16 σ² log 2)`.
* `fintypeAvg_sup'_shiftedSup_le_four`: **Proposition 2.6** (p. 1176) with `L₂ = 4`.
* `finSupMean_biUnion_add_le_four`: **Proposition 2.8** (p. 1176) with `L₄ = 20000`, `L₅ = 4`.
* `fintypeAvg_exp_shiftedSup_single_sign`: non-vacuity, a non-constant `S`.

## Deviations from [BL14]

* As in the constant-`8` version, the index set of the process is `Fin n` and `F` is finite and
  nonempty; the constant does not depend on `n` or `F`. The paper states the median form (proved
  with its constant `16` in `EmpiricalProcess.BernoulliProcess.SupConcentrationMedianSixteen`) and
  a mean-centered tail with an unspecified `L`. For an arbitrary (possibly infinite) family
  see `EmpiricalProcess.BernoulliProcess.SupConcentrationInfinite`.
* The constant `4` is not claimed to be optimal; the single sign `S = ε₀`, with
  `E exp(λ S) = cosh λ`, shows that no constant below `1/2` is possible.
-/

namespace EmpiricalProcess.BernoulliProcess

open Finset Real

section Concentration

variable {n : ℕ} {τ : Type*}

/-- The Lipschitz bound for the cost `|x − z|²/16`: if `‖y_t‖₂ ≤ σ` on `F` and `μ ≥ 0`, then
`μ S(x) ≤ μ S(z) + 4 μ² σ² + |x − z|²/16`. -/
theorem mul_shiftedSupLin_le_four (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) {σ μ : ℝ} (hμ : 0 ≤ μ) (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (x z : Fin n → ℝ) :
    μ * shiftedSupLin F hF a y x ≤
      μ * shiftedSupLin F hF a y z + 4 * μ ^ 2 * σ ^ 2 + (∑ i, (x i - z i) ^ 2) / 16 := by
  obtain ⟨t, ht, hx⟩ := exists_mem_eq_sup' hF (fun t ↦ a t + ∑ i, y t i * x i)
  have hz := Finset.le_sup' (fun t ↦ a t + ∑ i, y t i * z i) ht
  set D := ∑ i, (x i - z i) ^ 2 with hD
  set p := ∑ i, y t i * (x i - z i) with hp
  have hpx : p = ∑ i, y t i * x i - ∑ i, y t i * z i := by
    rw [hp, ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  have hS : shiftedSupLin F hF a y x - shiftedSupLin F hF a y z ≤ p := by
    simp only [shiftedSupLin]
    rw [hx]
    linarith
  have hD0 : 0 ≤ D := sum_nonneg fun i _ ↦ sq_nonneg _
  have hcs : p ^ 2 ≤ σ ^ 2 * D :=
    (sum_mul_sq_le_sq_mul_sq univ (y t) (fun i ↦ x i - z i)).trans
      (mul_le_mul_of_nonneg_right (hy t ht) hD0)
  have hsq : (μ * p) ^ 2 ≤ (4 * μ ^ 2 * σ ^ 2 + D / 16) ^ 2 := by
    nlinarith [sq_nonneg (4 * μ ^ 2 * σ ^ 2 - D / 16), mul_le_mul_of_nonneg_left hcs (sq_nonneg μ)]
  have hK : μ * p ≤ 4 * μ ^ 2 * σ ^ 2 + D / 16 := by
    have h0 : 0 ≤ 4 * μ ^ 2 * σ ^ 2 + D / 16 := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hS hμ]

/-- The symmetric form with the constant `4`: if `‖y_t‖₂ ≤ σ` on `F`, then
`E exp(μ S) · E exp(−μ S) ≤ exp(4 μ² σ²)` for every real `μ`, where
`S = max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ)`. -/
theorem fintypeAvg_exp_mul_fintypeAvg_exp_neg_shiftedSup_le_four (F : Finset τ)
    (hF : F.Nonempty) (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ : ℝ}
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) (μ : ℝ) :
    fintypeAvg (fun e ↦ exp (μ * bernoulliShiftedSup F hF a y e)) *
      fintypeAvg (fun e ↦ exp (-(μ * bernoulliShiftedSup F hF a y e))) ≤
        exp (4 * μ ^ 2 * σ ^ 2) := by
  have hpos : ∀ μ : ℝ, 0 ≤ μ →
      fintypeAvg (fun e ↦ exp (μ * bernoulliShiftedSup F hF a y e)) *
        fintypeAvg (fun e ↦ exp (-(μ * bernoulliShiftedSup F hF a y e))) ≤
          exp (4 * μ ^ 2 * σ ^ 2) := by
    intro μ hμ
    set K := 4 * μ ^ 2 * σ ^ 2 with hK
    have hconv : ConvexOn ℝ Set.univ (fun x ↦ μ * shiftedSupLin F hF a y x) := by
      simpa only [smul_eq_mul] using (convexOn_shiftedSupLin F hF a y).smul hμ
    have h := fintypeAvg_exp_mul_fintypeAvg_exp_neg_le_one_sixteen n
      (fun x ↦ μ * shiftedSupLin F hF a y x) hconv
      (fun e ↦ μ * bernoulliShiftedSup F hF a y e - K) fun e z ↦ by
        have := mul_shiftedSupLin_le_four F hF a y hμ hy (signVec e) z
        rw [bernoulliShiftedSup_eq_shiftedSupLin]
        linarith
    rw [fintypeAvg_exp_sub_const] at h
    simp only [← bernoulliShiftedSup_eq_shiftedSupLin] at h
    have hK0 : exp (-K) * exp K = 1 := by rw [← exp_add]; simp
    calc _ = exp K * (exp (-K) * fintypeAvg (fun e ↦ exp (μ * bernoulliShiftedSup F hF a y e)) *
          fintypeAvg (fun e ↦ exp (-(μ * bernoulliShiftedSup F hF a y e)))) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (exp K), hK0, one_mul]
      _ ≤ exp K * 1 := mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = exp K := mul_one _
  rcases le_total 0 μ with hμ | hμ
  · exact hpos μ hμ
  · have := hpos (-μ) (neg_nonneg.2 hμ)
    simp only [neg_mul, neg_neg, neg_sq] at this
    rw [mul_comm]
    exact this

/-- Jensen's step: `E exp(l (X − E X)) ≤ E exp(l X) · E exp(−l X)` for a function `X` on a
finite nonempty type. -/
theorem fintypeAvg_exp_mul_sub_fintypeAvg_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ)
    (l : ℝ) :
    fintypeAvg (fun ω ↦ exp (l * (X ω - fintypeAvg X))) ≤
      fintypeAvg (fun ω ↦ exp (l * X ω)) * fintypeAvg (fun ω ↦ exp (-(l * X ω))) := by
  have hJ : exp (-(l * fintypeAvg X)) ≤ fintypeAvg (fun ω ↦ exp (-(l * X ω))) := by
    have := exp_fintypeAvg_le (fun ω ↦ -l * X ω)
    rw [fintypeAvg_mul_left] at this
    simpa only [neg_mul] using this
  have he : fintypeAvg (fun ω ↦ exp (l * (X ω - fintypeAvg X))) =
      fintypeAvg (fun ω ↦ exp (l * X ω)) * exp (-(l * fintypeAvg X)) := by
    rw [mul_comm, ← fintypeAvg_mul_left]
    congr 1
    funext ω
    rw [← exp_add]
    ring_nf
  rw [he]
  exact mul_le_mul_of_nonneg_left hJ (fintypeAvg_pos fun _ ↦ exp_pos _).le

/-- **Theorem 2.5** of [BL14] (p. 1176), sub-Gaussian Laplace-transform form with constant `4`
(the library's `L₁`; the paper's mean-centered tail constant `L₁` is then `16`), for
a family indexed by an arbitrary type: `E exp(λ (S − E S)) ≤ exp(4 λ² σ²)`. -/
theorem fintypeAvg_exp_mul_shiftedSup_sub_le_four (F : Finset τ) (hF : F.Nonempty) (a : τ → ℝ)
    (y : τ → Fin n → ℝ) {σ : ℝ} (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) (l : ℝ) :
    fintypeAvg (fun e ↦ exp (l * (bernoulliShiftedSup F hF a y e -
      fintypeAvg (bernoulliShiftedSup F hF a y)))) ≤ exp (4 * l ^ 2 * σ ^ 2) :=
  (fintypeAvg_exp_mul_sub_fintypeAvg_le _ l).trans
    (fintypeAvg_exp_mul_fintypeAvg_exp_neg_shiftedSup_le_four F hF a y hy l)

/-- **Theorem 2.5** of [BL14] (p. 1176), in sub-Gaussian Laplace-transform form with
`L₁ = 4` (the library's Laplace-transform constant; in the paper's notation, where `L₁` is the
mean-centered tail constant, this gives `L₁ = 16`): for a finite nonempty family `F`, shifts
`aₜ` and vectors `y_t` with `‖y_t‖₂ ≤ σ` on `F`, the variable
`S = max_{t ∈ F} (aₜ + ∑ᵢ y_{t,i} εᵢ)` satisfies
`E exp(λ (S − E S)) ≤ exp(4 λ² σ²)` for every real `λ`. This sharpens
`bernoulliConcentration` (Laplace-transform constant `8`). -/
theorem bernoulliConcentration_four : BernoulliConcentration 4 :=
  fun _ _ F hF a y _ hy l ↦ fintypeAvg_exp_mul_shiftedSup_sub_le_four F hF a y hy l

/-- The upper tail in [BL14] Theorem 2.5 (p. 1176), centered at the mean:
`P(S − E S ≥ u) ≤ exp(−u²/(16 σ²))` for `σ > 0` and `u ≥ 0`, if `‖y_t‖₂ ≤ σ` on `F`. -/
theorem fintypeAvg_ite_shiftedSup_sub_ge_le_sixteen (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) :
    fintypeAvg (fun e ↦ if u ≤ bernoulliShiftedSup F hF a y e -
        fintypeAvg (bernoulliShiftedSup F hF a y) then (1 : ℝ) else 0) ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) :=
  (fintypeAvg_ite_le_exp_of_mgf _ (by norm_num : (0 : ℝ) < 4) hσ hu fun l _ ↦
    fintypeAvg_exp_mul_shiftedSup_sub_le_four F hF a y hy l).trans_eq (by norm_num)

/-- The lower tail in [BL14] Theorem 2.5 (p. 1176), centered at the mean:
`P(S − E S ≤ −u) ≤ exp(−u²/(16 σ²))` for `σ > 0` and `u ≥ 0`, if `‖y_t‖₂ ≤ σ` on `F`. -/
theorem fintypeAvg_ite_shiftedSup_sub_le_le_sixteen (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2) :
    fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e -
        fintypeAvg (bernoulliShiftedSup F hF a y) ≤ -u then (1 : ℝ) else 0) ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have h := fintypeAvg_ite_le_exp_of_mgf (fun e ↦ -(bernoulliShiftedSup F hF a y e -
    fintypeAvg (bernoulliShiftedSup F hF a y))) (by norm_num : (0 : ℝ) < 4) hσ hu fun l _ ↦ by
      have := fintypeAvg_exp_mul_shiftedSup_sub_le_four F hF a y hy (-l)
      simpa only [neg_mul, mul_neg, neg_sq] using this
  rw [show (4 : ℝ) * 4 = 16 by norm_num] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext e
  congr 1
  exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- [BL14] Theorem 2.5 (p. 1176), `|E S − Med(S)| ≤ L σ`, with `L = 4 √(log 2)`: every median
`m` of `S = max_{t ∈ F} (aₜ + ∑ᵢ yₜᵢ εᵢ)` satisfies `|m − E S| ≤ √(16 σ² log 2)` when
`‖y_t‖₂ ≤ σ` on `F` (`σ > 0`). -/
theorem abs_median_sub_fintypeAvg_shiftedSup_le_sixteen (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ m : ℝ} (hσ : 0 < σ)
    (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (hmed₁ : 1 / 2 ≤ fintypeAvg (fun e ↦ if m ≤ bernoulliShiftedSup F hF a y e
      then (1 : ℝ) else 0))
    (hmed₂ : 1 / 2 ≤ fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e ≤ m
      then (1 : ℝ) else 0)) :
    |m - fintypeAvg (bernoulliShiftedSup F hF a y)| ≤ √(16 * σ ^ 2 * Real.log 2) := by
  set S := bernoulliShiftedSup F hF a y
  have hc : (0 : ℝ) < 16 * σ ^ 2 := by positivity
  have h1 := neg_sqrt_mul_log_two_le_median_sub (X := S) (μ := fintypeAvg S) hc
    (fun v hv ↦ fintypeAvg_ite_shiftedSup_sub_le_le_sixteen F hF a y hσ hv hy) hmed₂
  have h2 := neg_sqrt_mul_log_two_le_median_sub (X := fun e ↦ -S e) (μ := -fintypeAvg S)
    (m := -m) hc
    (fun v hv ↦ (fintypeAvg_mono fun e ↦ ite_one_zero_le_ite_one_zero fun h ↦ by
      linarith).trans (fintypeAvg_ite_shiftedSup_sub_ge_le_sixteen F hF a y hσ hv hy))
    (hmed₁.trans (fintypeAvg_mono fun e ↦ ite_one_zero_le_ite_one_zero fun h ↦ by linarith))
  rw [abs_le]
  constructor <;> linarith

end Concentration

/-! ### Propositions 2.6 and 2.8 with the constant `4` -/

section Corollaries

variable {n : ℕ}

/-- **Proposition 2.6** of [BL14] (p. 1176) with `L₂ = 4`: if `‖y_t‖₂ ≤ σ` on the finite set
`F` and `Y¹, …, Y^m` are independent copies of the Bernoulli process, then
`E max_{k ≤ m} max_{t ∈ F} (aₜ + Y^k_t) ≤ E max_{t ∈ F} (aₜ + Y¹_t) + 4 σ √log m`.
Deviation: the paper's `Z_t` is a random process independent of the copies; here the shifts
`aₜ` are deterministic (a random independent `Z` is `fintypeAvg_sup'_shiftedSup_le_of_indep`). -/
theorem fintypeAvg_sup'_shiftedSup_le_four {τ : Type} (F : Finset τ) (hF : F.Nonempty)
    (a : τ → ℝ) (y : τ → Fin n → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (hy : ∀ t ∈ F, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (m : ℕ) [NeZero m] :
    fintypeAvg (fun ē : Fin m → Fin n → Bool ↦
        univ.sup' univ_nonempty (fun k ↦ bernoulliShiftedSup F hF a y (ē k))) ≤
      fintypeAvg (bernoulliShiftedSup F hF a y) + 4 * σ * √(Real.log m) := by
  have h := fintypeAvg_sup'_shiftedSup_le bernoulliConcentration_four F hF a y hσ hy m
  rwa [show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- **Proposition 2.8** of [BL14] (p. 1176) for finite sets, in real form, with `L₄ = 20000`
and `L₅ = 4`: for `m ≥ 1` points `tₗ` with `‖tₗ − tₗ'‖₂ ≥ a` (`l ≠ l'`), `‖tₗ‖_∞ ≤ b`, and
finite nonempty `Fₗ ⊆ B(tₗ, σ)`,
`min(a √log m, a²/b)/20000 + minₗ b(Fₗ) ≤ b(⋃ₗ Fₗ) + 4 σ √log m`. -/
theorem finSupMean_biUnion_add_le_four {m : ℕ} [NeZero m] (t : Fin m → Fin n → ℝ)
    {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 ≤ σ)
    (hsep : ∀ l l', l ≠ l' → a ≤ lTwoDist (t l) (t l')) (hinf : ∀ l i, |t l i| ≤ b)
    (F : Fin m → Finset (Fin n → ℝ)) (hFne : ∀ l, (F l).Nonempty)
    (hFball : ∀ l, (F l : Set (Fin n → ℝ)) ⊆ lTwoBall (t l) σ) :
    min (a * √(Real.log m)) (a ^ 2 / b) / 20000 +
        univ.inf' univ_nonempty (fun l ↦ finSupMean (rademacherMeasure n) bernoulliProc (F l))
      ≤ finSupMean (rademacherMeasure n) bernoulliProc (univ.biUnion F) +
        4 * σ * √(Real.log m) := by
  have h := finSupMean_biUnion_add_le bernoulliConcentration_four bernoulliSudakovMinoration t
    ha hb hσ hsep hinf F hFne hFball
  rwa [show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- Non-vacuity of `bernoulliConcentration_four` for a non-constant supremum: with `n = 1`,
`F = {0}`, `a = 0` and `y₀ = (1)`, `S = ε₀` is a single random sign (it takes both values
`±1`), `σ = 1` bounds `‖y₀‖₂`, and the theorem gives `E exp(λ (S − E S)) ≤ exp(4 λ²)`, shown
at `λ = 1`. -/
theorem fintypeAvg_exp_shiftedSup_single_sign :
    bernoulliShiftedSup ({0} : Finset ℕ) (singleton_nonempty 0) (fun _ ↦ 0)
        (fun _ _ ↦ (1 : ℝ) : ℕ → Fin 1 → ℝ) (fun _ ↦ true) = 1 ∧
    bernoulliShiftedSup ({0} : Finset ℕ) (singleton_nonempty 0) (fun _ ↦ 0)
        (fun _ _ ↦ (1 : ℝ) : ℕ → Fin 1 → ℝ) (fun _ ↦ false) = -1 ∧
    fintypeAvg (fun e : Fin 1 → Bool ↦ exp (1 * (bernoulliShiftedSup ({0} : Finset ℕ)
        (singleton_nonempty 0) (fun _ ↦ 0) (fun _ _ ↦ (1 : ℝ) : ℕ → Fin 1 → ℝ) e -
          fintypeAvg (bernoulliShiftedSup ({0} : Finset ℕ) (singleton_nonempty 0) (fun _ ↦ 0)
            (fun _ _ ↦ (1 : ℝ) : ℕ → Fin 1 → ℝ))))) ≤ exp (4 * 1 ^ 2 * 1 ^ 2) := by
  refine ⟨?_, ?_, bernoulliConcentration_four 1 _ _ _ _ 1 (fun _ _ ↦ by simp) 1⟩ <;>
    simp [bernoulliShiftedSup, bernoulliProc, boolSign]

end Corollaries

end EmpiricalProcess.BernoulliProcess
