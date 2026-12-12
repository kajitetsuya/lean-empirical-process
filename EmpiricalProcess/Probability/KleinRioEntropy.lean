/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EntropyProblems
import EmpiricalProcess.Probability.KleinRioNumerics
import EmpiricalProcess.Probability.TalagrandProof

/-!
# The entropy step in the proof of Theorem 2.15.11 (Klein–Rio)

van der Vaart and Wellner (2023), §2.15.2, proof of Theorem 2.15.11 (printed pp. 371–374),
displays (2.15.14)–(2.15.19).

Setting: a finite class `g₀, …, g_K` of measurable functions on `𝒳` with `|gₖ| ≤ 1`, `P gₖ = 0`
and `P gₖ² ≤ s²` (`ClassHyp`); the observations are the coordinates of `(𝒳ⁿ, Pⁿ)`. For `λ > 0`
let `Mₖ(λ) = P e^{−λgₖ}` (`laplaceNeg`), `eₖ(y) = λ∑ᵢ gₖ(yᵢ) + n log Mₖ(λ)` (`minExponent`),
`k̂(y)` the first maximizer of `eₖ(y)` (`minIdx`, measurable) and
`S_λ = minₖ e^{−λ∑ᵢ gₖ(Xᵢ)}/Mₖ(λ)ⁿ = e^{−e_{k̂}}` (`minS`).

## Main results

* `entropy_minS_le`: the inequality (2.15.19) combined with tensorization (2.15.14): for
  `0 < λ` with `γ(λ) ≤ 1`,
  `(1 − γ(λ)) Ent(S_λ) ≤ n ν(λ) E[S_λ c_{k̂}] − γ(λ) E[S_λ log S_λ]`, where
  `cₖ = Ent(e^{−λgₖ})/Mₖ(λ)` (`entRatio`; the book's `λL'ₖ(λ) − Lₖ(λ)`), `ν = e^λ cosh λ` and
  `γ = ν log ν`.

The proof follows the book: tensorization (Problem 2.15.5), Problem 2.15.3(vi) with the convex
combinations `S_{i,λ} = ∑ₖ Pᵢ(k̂ = k) e^{−eₖ}` (`mixtureS`), the bounds (2.15.16)–(2.15.18) and
Problem 2.15.10 (`integral_exp_mul_le_cosh`). Conditional expectations given `(Xⱼ : j ≠ i)` are
the coordinate integrals `coordInt`, the conditional probabilities `Pᵢ(k̂ = k)` are `minIdxProb`.
-/

namespace EmpiricalProcess.KleinRio

open MeasureTheory ProbabilityTheory Real Set Filter Topology EntropyMethod TalagrandProof

/-! ### Functions of a measurable index -/

section Idx

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}

/-- `y ↦ F (idx y) y` is measurable when `idx` and every `F k` are. -/
theorem measurable_comp_idx {idx : Ω → Fin (K + 1)} (hidx : Measurable idx)
    {F : Fin (K + 1) → Ω → ℝ} (hF : ∀ k, Measurable (F k)) :
    Measurable fun y => F (idx y) y := by
  have h : Measurable fun p : Ω × Fin (K + 1) => F p.2 p.1 :=
    measurable_from_prod_countable_left fun k => hF k
  exact h.comp (measurable_id.prodMk hidx)

/-- `y ↦ F (idx y) y` is bounded measurable when `idx` is measurable and every `F k` is bounded
measurable. -/
theorem isBoundedMeasurable_comp_idx {idx : Ω → Fin (K + 1)} (hidx : Measurable idx)
    {F : Fin (K + 1) → Ω → ℝ} (hF : ∀ k, IsBoundedMeasurable (F k)) :
    IsBoundedMeasurable fun y => F (idx y) y := by
  choose hm C hC using hF
  refine ⟨measurable_comp_idx hidx hm, ∑ k, |C k|, fun y => ?_⟩
  exact (hC (idx y) y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ _)))

omit [MeasurableSpace Ω] in
/-- `F (idx y) y = ∑ₖ 1{idx y = k} F k y`. -/
theorem comp_idx_eq_sum (idx : Ω → Fin (K + 1)) (F : Fin (K + 1) → Ω → ℝ) (y : Ω) :
    F (idx y) y = ∑ k, (if idx y = k then (1 : ℝ) else 0) * F k y := by
  simp [ite_mul, Finset.sum_ite_eq]

end Idx

/-! ### The finite class and the functions `Mₖ`, `eₖ`, `k̂`, `S_λ` -/

section Setup

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {K : ℕ}

/-- The hypotheses on the finite class in the proof of Theorem 2.15.11 (p. 371), after the
reduction to `Pf = 0`: `g₀, …, g_K` measurable with `|gₖ| ≤ 1`, `P gₖ = 0` and `P gₖ² ≤ s²`. -/
structure ClassHyp (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (s2 : ℝ) : Prop where
  meas : ∀ k, Measurable (g k)
  abs_le_one : ∀ k x, |g k x| ≤ 1
  integral_eq_zero : ∀ k, ∫ x, g k x ∂P = 0
  integral_sq_le : ∀ k, ∫ x, g k x ^ 2 ∂P ≤ s2

/-- `Mₖ(λ) = P e^{−λgₖ}`, the Laplace transform of `gₖ(X₁)` at `−λ` (p. 371). -/
noncomputable def laplaceNeg (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ) (k : Fin (K + 1)) :
    ℝ :=
  ∫ x, exp (-(l * g k x)) ∂P

/-- `eₖ(y) = λ ∑ᵢ gₖ(yᵢ) + n log Mₖ(λ)`, so that `e^{−eₖ} = e^{−λ∑ᵢ gₖ(yᵢ)}/Mₖ(λ)ⁿ`. -/
noncomputable def minExponent {n : ℕ} (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ)
    (k : Fin (K + 1)) (y : Fin n → 𝒳) : ℝ :=
  l * ∑ i, g k (y i) + n * log (laplaceNeg P g l k)

/-- `k̂_λ(y)`: the first index attaining `maxₖ eₖ(y)`, i.e. a minimizer in the definition of
`S_λ` (p. 371). -/
noncomputable def minIdx {n : ℕ} (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ)
    (y : Fin n → 𝒳) : Fin (K + 1) :=
  argmaxIdx fun k => minExponent P g l k y

/-- `S_λ = minₖ e^{−λ∑ᵢ gₖ(Xᵢ)}/Mₖ(λ)ⁿ = e^{−e_{k̂}}` (p. 371). -/
noncomputable def minS {n : ℕ} (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ)
    (y : Fin n → 𝒳) : ℝ :=
  exp (-minExponent P g l (minIdx P g l y) y)

/-- `cₖ = Ent(e^{−λgₖ})/Mₖ(λ)`, the book's `λL'ₖ(λ) − Lₖ(λ)` (p. 372). -/
noncomputable def entRatio (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ) (k : Fin (K + 1)) :
    ℝ :=
  entropy P (fun x => exp (-(l * g k x))) / laplaceNeg P g l k

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Fin (K + 1) → 𝒳 → ℝ} {s2 : ℝ}

namespace ClassHyp

variable (hg : ClassHyp P g s2)
include hg

omit [IsProbabilityMeasure P] in
theorem mem_Icc (k : Fin (K + 1)) (x : 𝒳) : g k x ∈ Icc (-1) 1 := abs_le.1 (hg.abs_le_one k x)

theorem integrable (k : Fin (K + 1)) : Integrable (g k) P :=
  integrable_of_measurable_abs_le (hg.meas k) (hg.abs_le_one k)

omit [IsProbabilityMeasure P] in
theorem exp_mem (l : ℝ) (k : Fin (K + 1)) (x : 𝒳) :
    exp (-(l * g k x)) ∈ Icc (exp (-|l|)) (exp |l|) := by
  have h : |l * g k x| ≤ |l| := by
    rw [abs_mul]
    calc |l| * |g k x| ≤ |l| * 1 := mul_le_mul_of_nonneg_left (hg.abs_le_one k x) (abs_nonneg _)
      _ = |l| := mul_one _
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> refine exp_le_exp.2 ?_ <;> linarith

omit [IsProbabilityMeasure P] in
theorem measurable_exp (l : ℝ) (k : Fin (K + 1)) : Measurable fun x => exp (-(l * g k x)) :=
  ((hg.meas k).const_mul l).neg.exp

theorem integrable_exp (l : ℝ) (k : Fin (K + 1)) :
    Integrable (fun x => exp (-(l * g k x))) P :=
  integrable_of_mem_Icc (hg.measurable_exp l k) (hg.exp_mem l k)

/-- `Mₖ(λ) ≥ 1` (Jensen's inequality and `P gₖ = 0`, p. 372). -/
theorem one_le_lap (l : ℝ) (k : Fin (K + 1)) : 1 ≤ laplaceNeg P g l k := by
  unfold laplaceNeg
  have h : ∫ x, (1 - l * g k x) ∂P ≤ ∫ x, exp (-(l * g k x)) ∂P :=
    integral_mono ((integrable_const 1).sub ((hg.integrable k).const_mul l))
      (hg.integrable_exp l k) fun x => by
        have := Real.add_one_le_exp (-(l * g k x)); simp only; linarith
  rwa [integral_sub (integrable_const 1) ((hg.integrable k).const_mul l), integral_const_mul,
    hg.integral_eq_zero, integral_const, probReal_univ, one_smul, mul_zero, sub_zero] at h

theorem lap_pos (l : ℝ) (k : Fin (K + 1)) : 0 < laplaceNeg P g l k := one_pos.trans_le
    (hg.one_le_lap l k)

theorem log_lap_nonneg (l : ℝ) (k : Fin (K + 1)) : 0 ≤ log (laplaceNeg P g l k) :=
  Real.log_nonneg (hg.one_le_lap l k)

/-- `Mₖ(λ) ≤ cosh λ` (**Problem 2.15.10**). -/
theorem lap_le_cosh (l : ℝ) (k : Fin (K + 1)) : laplaceNeg P g l k ≤ cosh l := by
  have h := integral_exp_mul_le_cosh (μ := P) (hg.meas k) (hg.abs_le_one k)
    (hg.integral_eq_zero k) (-l)
  rw [cosh_neg] at h
  unfold laplaceNeg
  simpa only [neg_mul] using h

theorem lap_le_exp_abs (l : ℝ) (k : Fin (K + 1)) : laplaceNeg P g l k ≤ exp |l| :=
  (integral_mem_Icc (μ := P) (hg.measurable_exp l k) (hg.exp_mem l k)).2

theorem log_lap_le_abs (l : ℝ) (k : Fin (K + 1)) : log (laplaceNeg P g l k) ≤ |l| := by
  have := Real.log_le_log (hg.lap_pos l k) (hg.lap_le_exp_abs l k)
  rwa [log_exp] at this

/-- Bennett's bound `log Mₖ(λ) ≤ P gₖ² (e^λ − 1 − λ) ≤ s² ψ(λ)` for `λ ≥ 0` (p. 373). -/
theorem log_lap_le_psi {l : ℝ} (hl : 0 ≤ l) (k : Fin (K + 1)) :
    log (laplaceNeg P g l k) ≤ s2 * kleinRioPsi l := by
  have hpsi : 0 ≤ kleinRioPsi l := by unfold kleinRioPsi; have := Real.add_one_le_exp l; linarith
  have hgi := hg.integrable k
  have hg2 : Integrable (fun x => g k x ^ 2) P :=
    integrable_of_measurable_abs_le ((hg.meas k).pow_const 2) (C := 1) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hg.abs_le_one k x
      calc g k x ^ 2 = |g k x| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = 1 := one_pow 2
  have h1 : laplaceNeg P g l k ≤ 1 + s2 * kleinRioPsi l := by
    unfold laplaceNeg
    have hpt : ∀ x, exp (-(l * g k x)) ≤ 1 + l * -g k x + (-g k x) ^ 2 * kleinRioPsi l := fun x =>
        by
      have := exp_mul_le_bennett (x := -g k x) (l := l) (by linarith [(hg.mem_Icc k x).1]) hl
      unfold kleinRioPsi; rw [mul_neg] at this ⊢; exact this
    have e : ∀ x, 1 + l * -g k x + (-g k x) ^ 2 * kleinRioPsi l =
        1 + (-l) * g k x + kleinRioPsi l * g k x ^ 2 := fun x => by ring
    have hR : Integrable (fun x => 1 + (-l) * g k x + kleinRioPsi l * g k x ^ 2) P :=
      ((integrable_const 1).add (hgi.const_mul _)).add (hg2.const_mul _)
    refine (integral_mono (hg.integrable_exp l k) hR fun x => (hpt x).trans_eq (e x)).trans ?_
    have hA : Integrable (fun x => 1 + (-l) * g k x) P := (integrable_const 1).add (hgi.const_mul _)
    have hB : Integrable (fun x => kleinRioPsi l * g k x ^ 2) P := hg2.const_mul _
    have hC : Integrable (fun x => (-l) * g k x) P := hgi.const_mul _
    rw [integral_add hA hB, integral_add (integrable_const 1) hC, integral_const_mul,
      integral_const_mul, hg.integral_eq_zero]
    simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
    have := mul_le_mul_of_nonneg_left (hg.integral_sq_le k) hpsi
    linarith
  have h2 := Real.log_le_sub_one_of_pos (hg.lap_pos l k)
  linarith

theorem abs_expo_le {n : ℕ} (l : ℝ) (k : Fin (K + 1)) (y : Fin n → 𝒳) :
    |minExponent P g l k y| ≤ 2 * n * |l| := by
  unfold minExponent
  have h1 : |∑ i, g k (y i)| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |g k (y i)| ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hg.abs_le_one k _
      _ = n := by simp
  have h2 := hg.log_lap_nonneg l k
  have h3 := hg.log_lap_le_abs l k
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg h2]
  have : |l| * |∑ i, g k (y i)| ≤ |l| * n := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have : (n : ℝ) * log (laplaceNeg P g l k) ≤ n * |l| :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
  nlinarith

omit [IsProbabilityMeasure P] in
theorem measurable_expo {n : ℕ} (l : ℝ) (k : Fin (K + 1)) :
    Measurable fun y : Fin n → 𝒳 => minExponent P g l k y :=
  ((Finset.measurable_sum _ fun i _ => (hg.meas k).comp (measurable_pi_apply i)).const_mul
    l).add_const _

omit [IsProbabilityMeasure P] in
theorem measurable_khat {n : ℕ} (l : ℝ) : Measurable fun y : Fin n → 𝒳 => minIdx P g l y :=
  measurable_argmaxIdx fun k => hg.measurable_expo l k

omit hg [IsProbabilityMeasure P] in
theorem expo_le_khat {n : ℕ} (l : ℝ) (k : Fin (K + 1)) (y : Fin n → 𝒳) :
    minExponent P g l k y ≤ minExponent P g l (minIdx P g l y) y :=
  le_argmaxIdx (fun k => minExponent P g l k y) k

omit hg [IsProbabilityMeasure P] in
/-- `S_λ ≤ e^{−eₖ}` for every `k`. -/
theorem minS_le {n : ℕ} (l : ℝ) (k : Fin (K + 1)) (y : Fin n → 𝒳) :
    minS P g l y ≤ exp (-minExponent P g l k y) :=
  exp_le_exp.2 (neg_le_neg (expo_le_khat (P := P) (g := g) l k y))

theorem minS_mem {n : ℕ} (l : ℝ) (y : Fin n → 𝒳) :
    minS P g l y ∈ Icc (exp (-(2 * n * |l|))) (exp (2 * n * |l|)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (hg.abs_expo_le l (minIdx P g l y) y)
  constructor <;> refine exp_le_exp.2 ?_ <;> linarith

omit hg [IsProbabilityMeasure P] in
theorem minS_pos {n : ℕ} (l : ℝ) (y : Fin n → 𝒳) : 0 < minS P g l y := exp_pos _

omit [IsProbabilityMeasure P] in
theorem measurable_minS {n : ℕ} (l : ℝ) : Measurable fun y : Fin n → 𝒳 => minS P g l y :=
  (measurable_comp_idx (hg.measurable_khat l) fun k => hg.measurable_expo l k).neg.exp

theorem isBoundedMeasurable_minS {n : ℕ} (l : ℝ) :
    IsBoundedMeasurable fun y : Fin n → 𝒳 => minS P g l y :=
  ⟨hg.measurable_minS l, exp (2 * n * |l|), fun y => by
    rw [abs_of_pos (minS_pos (P := P) (g := g) l y)]; exact (hg.minS_mem l y).2⟩

/-- `cₖ ≥ 0`. -/
theorem cfun_nonneg (l : ℝ) (k : Fin (K + 1)) : 0 ≤ entRatio P g l k := by
  refine div_nonneg ?_ (hg.lap_pos l k).le
  have := integral_mul_le_entropy (μ := P) (hg.measurable_exp l k) (exp_pos _) (hg.exp_mem l k)
    (W := fun _ => 0) measurable_const (K := 0) (fun _ => by simp) (by simp)
  simpa using this

/-- `cₖ ≤ s²(1 − e^λ + λe^λ)` for `λ ≥ 0` (**Problem 2.15.3(v)** and `Mₖ ≥ 1`, p. 372). -/
theorem cfun_le {l : ℝ} (hl : 0 ≤ l) (k : Fin (K + 1)) :
    entRatio P g l k ≤ s2 * entropyKernel l := by
  have hE : entropy P (fun x => exp (-(l * g k x))) ≤ s2 * entropyKernel l := by
    have h := entropy_exp_le (μ := P) (X := fun x => -g k x) (hg.meas k).neg (K := 1)
      (fun x => ⟨by linarith [(hg.mem_Icc k x).2], by linarith [(hg.mem_Icc k x).1]⟩) hl
    simp only [neg_sq, mul_neg] at h
    have hN : 0 ≤ entropyKernel l := by unfold entropyKernel; exact one_sub_exp_add_mul_exp_nonneg l
    exact h.trans (mul_le_mul_of_nonneg_right (hg.integral_sq_le k) hN)
  have hE0 : 0 ≤ entropy P (fun x => exp (-(l * g k x))) := by
    have := hg.cfun_nonneg l k
    unfold entRatio at this
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h =>
      absurd h.2 (not_le.2 (hg.lap_pos l k))
  unfold entRatio
  rw [div_le_iff₀ (hg.lap_pos l k)]
  calc entropy P (fun x => exp (-(l * g k x))) ≤ s2 * entropyKernel l := hE
    _ ≤ s2 * entropyKernel l * laplaceNeg P g l k := by
        have h0 : 0 ≤ s2 * entropyKernel l := hE0.trans hE
        nlinarith [hg.one_le_lap l k]

end ClassHyp

end Setup

/-! ### Coordinatewise objects -/

section Coord

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {K n : ℕ}

/-- `b_{i,k}(y) = e^{−λ∑_{j≠i} gₖ(yⱼ)}/Mₖ(λ)^{n−1}`, which does not depend on `yᵢ`. -/
noncomputable def leaveOneOut (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ) (i : Fin n)
    (k : Fin (K + 1)) (y : Fin n → 𝒳) : ℝ :=
  exp (-(l * (∑ j, g k (y j) - g k (y i)) + ((n : ℝ) - 1) * log (laplaceNeg P g l k)))

/-- `rᵢ(y) = e^{λ g_{k̂}(yᵢ)} M_{k̂}(λ)`, the right side of the first inequality in (2.15.16). -/
noncomputable def ratioFactor (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ) (i : Fin n)
    (y : Fin n → 𝒳) : ℝ :=
  exp (l * g (minIdx P g l y) (y i)) * laplaceNeg P g l (minIdx P g l y)

/-- The indicator of `{k̂ = k}`. -/
noncomputable def minIdxInd (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ) (k : Fin (K + 1))
    (y : Fin n → 𝒳) : ℝ :=
  if minIdx P g l y = k then 1 else 0

/-- `Pᵢ(k̂ = k)`, the conditional probability given `(Xⱼ : j ≠ i)` (p. 371). -/
noncomputable def minIdxProb (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ) (i : Fin n)
    (k : Fin (K + 1)) (y : Fin n → 𝒳) : ℝ :=
  coordInt (fun _ : Fin n => P) i (minIdxInd P g l k) y

/-- `S_{i,λ} = ∑ₖ Pᵢ(k̂ = k) e^{−eₖ}` (p. 371). -/
noncomputable def mixtureS (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l : ℝ) (i : Fin n)
    (y : Fin n → 𝒳) : ℝ :=
  ∑ k, minIdxProb P g l i k y * exp (-minExponent P g l k y)

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Fin (K + 1) → 𝒳 → ℝ} {s2 : ℝ}

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- `∑ⱼ gₖ(yⱼ) − gₖ(yᵢ)` does not depend on `yᵢ`. -/
theorem sum_sub_update (k : Fin (K + 1)) (i : Fin n) (y : Fin n → 𝒳) (a : 𝒳) :
    ∑ j, g k (Function.update y i a j) - g k (Function.update y i a i) =
      ∑ j, g k (y j) - g k (y i) := by
  have : (fun j => g k (Function.update y i a j)) =
      Function.update (fun j => g k (y j)) i (g k a) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [this, sum_update_eq_sum_sub_add, Function.update_self]
  ring

omit [IsProbabilityMeasure P] in
theorem bco_update (l : ℝ) (i : Fin n) (k : Fin (K + 1)) (y : Fin n → 𝒳) (a : 𝒳) :
    leaveOneOut P g l i k (Function.update y i a) = leaveOneOut P g l i k y := by
  unfold leaveOneOut; rw [sum_sub_update]

namespace ClassHyp

variable (hg : ClassHyp P g s2)
include hg

/-- `e^{−eₖ(y)} = b_{i,k}(y) e^{−λgₖ(yᵢ)}/Mₖ(λ)`. -/
theorem exp_neg_expo_eq (l : ℝ) (i : Fin n) (k : Fin (K + 1)) (y : Fin n → 𝒳) :
    exp (-minExponent P g l k y) = leaveOneOut P g l i k y * (exp (-(l * g k (y i))) / laplaceNeg
        P g l k) := by
  unfold leaveOneOut
  rw [div_eq_mul_inv, ← exp_log (hg.lap_pos l k), ← exp_neg, exp_log (hg.lap_pos l k),
    ← exp_add, ← exp_add]
  congr 1
  unfold minExponent
  ring

/-- `Eᵢ e^{−eₖ} = b_{i,k}`. -/
theorem coordInt_exp_neg_expo (l : ℝ) (i : Fin n) (k : Fin (K + 1)) (y : Fin n → 𝒳) :
    coordInt (fun _ : Fin n => P) i (fun z => exp (-minExponent P g l k z)) y = leaveOneOut P g l
        i k y := by
  unfold coordInt
  simp_rw [hg.exp_neg_expo_eq l i k, bco_update, Function.update_self]
  rw [integral_const_mul, integral_div]
  change leaveOneOut P g l i k y * (laplaceNeg P g l k / laplaceNeg P g l k) = _
  rw [div_self (hg.lap_pos l k).ne', mul_one]

/-- `S_λ rᵢ = b_{i,k̂}`. -/
theorem minS_mul_rfac (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) :
    minS P g l y * ratioFactor P g l i y = leaveOneOut P g l i (minIdx P g l y) y := by
  unfold minS ratioFactor
  rw [hg.exp_neg_expo_eq l i]
  have h1 : exp (-(l * g (minIdx P g l y) (y i))) * exp (l * g (minIdx P g l y) (y i)) = 1 := by
    rw [← exp_add]; simp
  have h2 := (hg.lap_pos l (minIdx P g l y)).ne'
  field_simp
  rw [mul_assoc, h1, mul_one]

theorem rfac_pos (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) : 0 < ratioFactor P g l i y :=
  mul_pos (exp_pos _) (hg.lap_pos l _)

/-- `rᵢ ≤ e^λ cosh λ = ν(λ)` (2.15.16), using `gₖ ≤ 1` and Problem 2.15.10. -/
theorem rfac_le_nu {l : ℝ} (hl : 0 ≤ l) (i : Fin n) (y : Fin n → 𝒳) :
    ratioFactor P g l i y ≤ nuCosh l := by
  unfold ratioFactor
  rw [nu_eq]
  have h1 : exp (l * g (minIdx P g l y) (y i)) ≤ exp l := by
    refine exp_le_exp.2 ?_
    have := (hg.mem_Icc (minIdx P g l y) (y i)).2
    nlinarith
  exact mul_le_mul h1 (hg.lap_le_cosh l _) (hg.lap_pos l _).le (exp_pos _).le

theorem rfac_mem (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) :
    ratioFactor P g l i y ∈ Icc (exp (-|l|)) (exp (2 * |l|)) := by
  unfold ratioFactor
  have h := hg.exp_mem (-l) (minIdx P g l y) (y i)
  simp only [neg_mul, neg_neg, abs_neg] at h
  constructor
  · calc exp (-|l|) = exp (-|l|) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul h.1 (hg.one_le_lap l _) zero_le_one (exp_pos _).le
  · calc _ ≤ exp |l| * exp |l| :=
          mul_le_mul h.2 (hg.lap_le_exp_abs l _) (hg.lap_pos l _).le (exp_pos _).le
      _ = exp (2 * |l|) := by rw [← exp_add]; ring_nf

omit [IsProbabilityMeasure P] in
theorem measurable_rfac (l : ℝ) (i : Fin n) : Measurable (ratioFactor P g l i) := by
  unfold ratioFactor
  exact measurable_comp_idx (F := fun k y => exp (l * g k (y i)) * laplaceNeg P g l k)
    (hg.measurable_khat l) fun k =>
      (((hg.meas k).comp (measurable_pi_apply i)).const_mul l).exp.mul_const _

theorem isBoundedMeasurable_rfac (l : ℝ) (i : Fin n) : IsBoundedMeasurable (ratioFactor P g l i) :=
  ⟨hg.measurable_rfac l i, exp (2 * |l|), fun y => by
    rw [abs_of_pos (hg.rfac_pos l i y)]; exact (hg.rfac_mem l i y).2⟩

/-- `∑ᵢ log rᵢ = −log S_λ`. -/
theorem sum_log_rfac (l : ℝ) (y : Fin n → 𝒳) :
    ∑ i, log (ratioFactor P g l i y) = -log (minS P g l y) := by
  unfold minS ratioFactor
  rw [log_exp, neg_neg]
  simp_rw [log_mul (exp_pos _).ne' (hg.lap_pos l _).ne', log_exp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem minS_comp_update_mem (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) (a : 𝒳) :
    minS P g l (Function.update y i a) ∈ Icc (exp (-(2 * n * |l|))) (exp (2 * n * |l|)) :=
  hg.minS_mem l _

/-- `Eᵢ S_λ ≤ S_λ rᵢ` (first inequality of (2.15.16)). -/
theorem coordInt_minS_le (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) :
    coordInt (fun _ : Fin n => P) i (minS P g l) y ≤ minS P g l y * ratioFactor P g l i y := by
  rw [hg.minS_mul_rfac, ← hg.coordInt_exp_neg_expo l i]
  unfold coordInt
  refine integral_mono (integrable_of_mem_Icc ((hg.measurable_minS l).comp (measurable_update y))
    (hg.minS_comp_update_mem l i y)) ?_ fun a => minS_le (P := P) (g := g) l _ _
  have hm : Measurable fun z : Fin n → 𝒳 => exp (-minExponent P g l (minIdx P g l y) z) :=
    (hg.measurable_expo l _).neg.exp
  refine integrable_of_mem_Icc (hm.comp (measurable_update y)) (c := exp (-(2 * n * |l|)))
    (C := exp (2 * n * |l|)) fun a => ?_
  obtain ⟨h1, h2⟩ := abs_le.1 (hg.abs_expo_le l (minIdx P g l y) (Function.update y i a))
  constructor <;> refine exp_le_exp.2 ?_ <;> linarith

omit [IsProbabilityMeasure P] in
theorem measurable_indK (l : ℝ) (k : Fin (K + 1)) :
    Measurable (minIdxInd (n := n) P g l k) :=
  Measurable.ite (hg.measurable_khat l (measurableSet_singleton k)) measurable_const
    measurable_const

omit [IsProbabilityMeasure P] in
theorem isBoundedMeasurable_indK (l : ℝ) (k : Fin (K + 1)) :
    IsBoundedMeasurable (minIdxInd (n := n) P g l k) :=
  ⟨hg.measurable_indK l k, 1, fun y => by unfold minIdxInd; split_ifs <;> simp⟩

omit hg [IsProbabilityMeasure P] in
theorem sum_indK (l : ℝ) (y : Fin n → 𝒳) : ∑ k, minIdxInd P g l k y = 1 := by
  unfold minIdxInd; simp [Finset.sum_ite_eq]

omit hg [IsProbabilityMeasure P] in
theorem piw_nonneg (l : ℝ) (i : Fin n) (k : Fin (K + 1)) (y : Fin n → 𝒳) :
    0 ≤ minIdxProb P g l i k y :=
  integral_nonneg fun a => by unfold minIdxInd; split_ifs <;> simp

theorem sum_piw (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) : ∑ k, minIdxProb P g l i k y = 1 := by
  have hi : ∀ k, Integrable (fun a => minIdxInd P g l k (Function.update y i a)) P := fun k =>
    (hg.isBoundedMeasurable_indK l k).integrable.comp_measurable (measurable_update y)
  unfold minIdxProb coordInt
  show ∑ k, ∫ a, minIdxInd P g l k (Function.update y i a) ∂P = 1
  rw [← integral_finsetSum _ fun k _ => hi k]
  simp [sum_indK (P := P) (g := g) l]

omit hg [IsProbabilityMeasure P] in
theorem piw_update (l : ℝ) (i : Fin n) (k : Fin (K + 1)) (y : Fin n → 𝒳) (a : 𝒳) :
    minIdxProb P g l i k (Function.update y i a) = minIdxProb P g l i k y :=
  coordInt_update _ i _ y a

theorem measurable_piw (l : ℝ) (i : Fin n) (k : Fin (K + 1)) : Measurable (minIdxProb P g l i k) :=
  measurable_coordInt _ i (hg.measurable_indK l k)

/-- `F(k̂(z), z)` integrated over the `i`-th coordinate, for `F k` that do not depend on the
`i`-th coordinate: `Eᵢ F(k̂, ·) = ∑ₖ Pᵢ(k̂ = k) F(k, ·)`. -/
theorem coordInt_comp_khat (l : ℝ) (i : Fin n) {F : Fin (K + 1) → (Fin n → 𝒳) → ℝ}
    (hF : ∀ k y a, F k (Function.update y i a) = F k y) (y : Fin n → 𝒳) :
    coordInt (fun _ : Fin n => P) i (fun z => F (minIdx P g l z) z) y =
      ∑ k, minIdxProb P g l i k y * F k y := by
  have e : (fun z => F (minIdx P g l z) z) = fun z => ∑ k, minIdxInd P g l k z * F k z := by
    funext z; unfold minIdxInd; exact comp_idx_eq_sum _ F z
  rw [e]
  unfold coordInt minIdxProb coordInt
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [hF]
    rw [integral_mul_const]
  · simp_rw [hF]
    exact ((hg.isBoundedMeasurable_indK l k).integrable.comp_measurable
      (measurable_update y)).mul_const _

/-- `Eᵢ S_{i,λ} = Eᵢ(S_λ rᵢ)` (proof of (2.15.17), p. 373). -/
theorem coordInt_mixtureS (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) :
    coordInt (fun _ : Fin n => P) i (mixtureS P g l i) y =
      coordInt (fun _ : Fin n => P) i (fun z => minS P g l z * ratioFactor P g l i z) y := by
  have h2 : coordInt (fun _ : Fin n => P) i (fun z => minS P g l z * ratioFactor P g l i z) y =
      ∑ k, minIdxProb P g l i k y * leaveOneOut P g l i k y := by
    simp_rw [hg.minS_mul_rfac]
    exact hg.coordInt_comp_khat l i (F := fun k z => leaveOneOut P g l i k z)
      (fun k y a => bco_update l i k y a) y
  rw [h2]
  unfold mixtureS coordInt
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [piw_update (P := P) (g := g)]
    rw [integral_const_mul]
    congr 1
    exact hg.coordInt_exp_neg_expo l i k y
  · simp_rw [piw_update (P := P) (g := g)]
    refine Integrable.const_mul ?_ _
    have hm : Measurable fun z : Fin n → 𝒳 => exp (-minExponent P g l k z) :=
      (hg.measurable_expo l k).neg.exp
    refine integrable_of_mem_Icc (hm.comp (measurable_update y)) (c := exp (-(2 * n * |l|)))
      (C := exp (2 * n * |l|)) fun a => ?_
    obtain ⟨h1, h2⟩ := abs_le.1 (hg.abs_expo_le l k (Function.update y i a))
    constructor <;> refine exp_le_exp.2 ?_ <;> linarith

theorem exp_neg_expo_mem (l : ℝ) (k : Fin (K + 1)) (y : Fin n → 𝒳) :
    exp (-minExponent P g l k y) ∈ Icc (exp (-(2 * n * |l|))) (exp (2 * n * |l|)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (hg.abs_expo_le l k y)
  constructor <;> refine exp_le_exp.2 ?_ <;> linarith

/-- `S_λ ≤ S_{i,λ}` (a convex combination of the entries whose minimum is `S_λ`). -/
theorem minS_le_mixtureS (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) : minS P g l y ≤ mixtureS P g l i y
    := by
  unfold mixtureS
  calc minS P g l y = ∑ k, minIdxProb P g l i k y * minS P g l y := by
        rw [← Finset.sum_mul, hg.sum_piw, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (minS_le (P := P) (g := g) l k y)
          (piw_nonneg (P := P) (g := g) l i k y)

theorem mixtureS_mem (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) :
    mixtureS P g l i y ∈ Icc (exp (-(2 * n * |l|))) (exp (2 * n * |l|)) := by
  unfold mixtureS
  constructor
  · calc exp (-(2 * n * |l|)) = ∑ k, minIdxProb P g l i k y * exp (-(2 * n * |l|)) := by
          rw [← Finset.sum_mul, hg.sum_piw, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hg.exp_neg_expo_mem l k y).1
            (piw_nonneg (P := P) (g := g) l i k y)
  · calc _ ≤ ∑ k, minIdxProb P g l i k y * exp (2 * n * |l|) := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hg.exp_neg_expo_mem l k y).2
            (piw_nonneg (P := P) (g := g) l i k y)
      _ = _ := by rw [← Finset.sum_mul, hg.sum_piw, one_mul]

theorem measurable_mixtureS (l : ℝ) (i : Fin n) : Measurable (mixtureS P g l i) :=
  Finset.measurable_sum _ fun k _ =>
    (hg.measurable_piw l i k).mul (hg.measurable_expo l k).neg.exp

theorem isBoundedMeasurable_mixtureS (l : ℝ) (i : Fin n) : IsBoundedMeasurable (mixtureS P g l i) :=
  ⟨hg.measurable_mixtureS l i, exp (2 * n * |l|), fun y => by
    rw [abs_of_pos ((exp_pos _).trans_le (hg.mixtureS_mem l i y).1)]; exact (hg.mixtureS_mem l i
        y).2⟩

/-- `S_{i,λ}` as a function of the `i`-th coordinate: `∑ₖ wₖ e^{−λgₖ(a)}` with
`wₖ = Pᵢ(k̂ = k) b_{i,k}/Mₖ(λ)`. -/
theorem mixtureS_update (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) (a : 𝒳) :
    mixtureS P g l i (Function.update y i a) =
      ∑ k, minIdxProb P g l i k y * leaveOneOut P g l i k y / laplaceNeg P g l k * exp (-(l * g k
          a)) := by
  unfold mixtureS
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [piw_update (P := P) (g := g), hg.exp_neg_expo_eq l i k, bco_update, Function.update_self]
  ring

/-- (2.15.18) at one coordinate: `Entᵢ(S_{i,λ}) ≤ ν(λ) Eᵢ(S_λ c_{k̂})` (convexity and
homogeneity of entropy, Problem 2.15.3(iii)–(iv), and (2.15.16)). -/
theorem coordEntropy_mixtureS_le {l : ℝ} (hl : 0 ≤ l) (i : Fin n) (y : Fin n → 𝒳) :
    coordEntropy (fun _ : Fin n => P) i (mixtureS P g l i) y ≤
      nuCosh l * coordInt (fun _ : Fin n => P) i
        (fun z => minS P g l z * entRatio P g l (minIdx P g l z)) y := by
  unfold coordEntropy
  simp_rw [hg.mixtureS_update l i y]
  refine (entropy_sum_le (μ := P) Finset.univ (w := fun k =>
      minIdxProb P g l i k y * leaveOneOut P g l i k y / laplaceNeg P g l k) (fun k _ => ?_)
    (Y := fun k a => exp (-(l * g k a))) (fun k _ => hg.measurable_exp l k) (exp_pos (-|l|))
    (C := exp |l|) fun k _ a => hg.exp_mem l k a).trans ?_
  · exact div_nonneg (mul_nonneg (piw_nonneg (P := P) (g := g) l i k y) (exp_pos _).le)
      (hg.lap_pos l k).le
  have e : ∑ k, minIdxProb P g l i k y * leaveOneOut P g l i k y / laplaceNeg P g l k *
      entropy P (fun a => exp (-(l * g k a))) =
      coordInt (fun _ : Fin n => P) i
        (fun z => minS P g l z * ratioFactor P g l i z * entRatio P g l (minIdx P g l z)) y := by
    simp_rw [hg.minS_mul_rfac]
    rw [hg.coordInt_comp_khat l i (F := fun k z => leaveOneOut P g l i k z * entRatio P g l k)
      (fun k y a => by rw [bco_update]) y]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold entRatio; ring
  rw [e]
  unfold coordInt
  rw [← integral_const_mul]
  have hb : ∀ z : Fin n → 𝒳, |minS P g l z * entRatio P g l (minIdx P g l z)| ≤
      exp (2 * n * |l|) * ∑ k, |entRatio P g l k| := fun z => by
    rw [abs_mul, abs_of_pos (minS_pos (P := P) (g := g) l z)]
    exact mul_le_mul (hg.minS_mem l z).2 (Finset.single_le_sum (f := fun k => |entRatio P g l k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ _)) (abs_nonneg _) (exp_pos _).le
  have hmc : Measurable fun z : Fin n → 𝒳 => minS P g l z * entRatio P g l (minIdx P g l z) :=
    (hg.measurable_minS l).mul (measurable_comp_idx (F := fun k _ => entRatio P g l k)
      (hg.measurable_khat l) fun k => measurable_const)
  have hmr : Measurable fun z : Fin n → 𝒳 =>
      minS P g l z * ratioFactor P g l i z * entRatio P g l (minIdx P g l z) := by
    have := (hg.measurable_minS l).mul (hg.measurable_rfac l i)
    exact this.mul (measurable_comp_idx (F := fun k _ => entRatio P g l k)
      (hg.measurable_khat l) fun k => measurable_const)
  refine integral_mono (integrable_of_measurable_abs_le (hmr.comp (measurable_update y))
    (C := exp (2 * n * |l|) * exp (2 * |l|) * ∑ k, |entRatio P g l k|) fun a => ?_)
    ((integrable_of_measurable_abs_le (hmc.comp (measurable_update y)) fun a => hb _).const_mul
      _) fun a => ?_
  · rw [abs_mul, abs_mul, abs_of_pos (minS_pos (P := P) (g := g) l _),
      abs_of_pos (hg.rfac_pos l i _)]
    refine mul_le_mul (mul_le_mul (hg.minS_mem l _).2 (hg.rfac_mem l i _).2
      (hg.rfac_pos l i _).le (exp_pos _).le) (Finset.single_le_sum
        (f := fun k => |entRatio P g l k|) (fun k _ => abs_nonneg _) (Finset.mem_univ _))
      (abs_nonneg _) (by positivity)
  · simp only
    have h1 := hg.rfac_le_nu hl i (Function.update y i a)
    have h2 := hg.cfun_nonneg l (minIdx P g l (Function.update y i a))
    have h3 := minS_pos (P := P) (g := g) l (Function.update y i a)
    have : minS P g l (Function.update y i a) * ratioFactor P g l i (Function.update y i a) *
        entRatio P g l (minIdx P g l (Function.update y i a)) ≤
        minS P g l (Function.update y i a) * nuCosh l *
          entRatio P g l (minIdx P g l (Function.update y i a)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h3.le) h2
    linarith

end ClassHyp

end Coord

/-! ### The entropy inequality (2.15.19) -/

/-- `x ↦ x − 1 − ν log x` is nonincreasing on `(0, ν]` (used for (2.15.17), p. 374). -/
theorem sub_one_sub_mul_log_le {q r ν : ℝ} (hq : 0 < q) (hqr : q ≤ r) (hrν : r ≤ ν) :
    r - 1 - ν * log r ≤ q - 1 - ν * log q := by
  have hr : 0 < r := hq.trans_le hqr
  have hν : 0 < ν := hr.trans_le hrν
  have h1 : 1 - q / r ≤ log r - log q := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hr hq)
    rwa [inv_div, log_div hr.ne' hq.ne'] at this
  have h2 : ν * (1 - q / r) = (r - q) * (ν / r) := by field_simp
  have h3 : 1 ≤ ν / r := (one_le_div hr).2 hrν
  have h4 : r - q ≤ (r - q) * (ν / r) := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h1 hν.le
  nlinarith

section Ent

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {K n : ℕ}
  {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Fin (K + 1) → 𝒳 → ℝ} {s2 : ℝ}

namespace ClassHyp

variable (hg : ClassHyp P g s2)
include hg

theorem coordInt_minS_mem (l : ℝ) (i : Fin n) (y : Fin n → 𝒳) :
    coordInt (fun _ : Fin n => P) i (minS P g l) y ∈
      Icc (exp (-(2 * n * |l|))) (exp (2 * n * |l|)) :=
  integral_mem_Icc ((hg.measurable_minS l).comp (measurable_update y))
    fun _ => hg.minS_mem l _

theorem isBoundedMeasurable_coordInt_minS (l : ℝ) (i : Fin n) :
    IsBoundedMeasurable (coordInt (fun _ : Fin n => P) i (minS P g l)) :=
  isBoundedMeasurable_coordInt _ i (hg.isBoundedMeasurable_minS l)

theorem isBoundedMeasurable_log_coordInt_minS (l : ℝ) (i : Fin n) :
    IsBoundedMeasurable fun y => log (coordInt (fun _ : Fin n => P) i (minS P g l) y) :=
  ⟨(hg.isBoundedMeasurable_coordInt_minS l i).1.log, _, fun y =>
    abs_log_le (exp_pos _) (hg.coordInt_minS_mem l i y)⟩

theorem isBoundedMeasurable_log_minS (l : ℝ) :
    IsBoundedMeasurable fun y : Fin n → 𝒳 => log (minS P g l y) :=
  ⟨(hg.measurable_minS l).log, _, fun y => abs_log_le (exp_pos _) (hg.minS_mem l y)⟩

theorem isBoundedMeasurable_log_rfac (l : ℝ) (i : Fin n) :
    IsBoundedMeasurable fun y => log (ratioFactor P g l i y) :=
  ⟨(hg.measurable_rfac l i).log, _, fun y => abs_log_le (exp_pos _) (hg.rfac_mem l i y)⟩

omit [IsProbabilityMeasure P] in
theorem isBoundedMeasurable_cfun_khat (l : ℝ) :
    IsBoundedMeasurable fun y : Fin n → 𝒳 => entRatio P g l (minIdx P g l y) :=
  isBoundedMeasurable_comp_idx (F := fun k _ => entRatio P g l k) (hg.measurable_khat l)
    fun _ => IsBoundedMeasurable.const _

/-- `Entᵢ(S_λ) ≤ Entᵢ(S_{i,λ}) + log ν(λ)·Eᵢ(S_{i,λ} − S_λ)`: (2.15.15) with Problem 2.15.3(vi),
`S_{i,λ} ≥ S_λ` and `Eᵢ S_λ/S_λ ≤ ν(λ)` (2.15.16). -/
theorem coordEntropy_minS_le {l : ℝ} (hl : 0 ≤ l) (i : Fin n) (y : Fin n → 𝒳) :
    coordEntropy (fun _ : Fin n => P) i (minS P g l) y ≤
      coordEntropy (fun _ : Fin n => P) i (mixtureS P g l i) y + log (nuCosh l) *
        (coordInt (fun _ : Fin n => P) i (mixtureS P g l i) y -
          coordInt (fun _ : Fin n => P) i (minS P g l) y) := by
  have hY := (hg.measurable_minS l).comp (measurable_update (a := i) y)
  have hZ := (hg.measurable_mixtureS l i).comp (measurable_update (a := i) y)
  have h := entropy_le_entropy_add (μ := P) (Y := fun a => minS P g l (Function.update y i a))
    (Z := fun a => mixtureS P g l i (Function.update y i a)) hY hZ (exp_pos _)
    (fun _ => hg.minS_mem l _) (fun a => hg.mixtureS_mem l i _)
  unfold coordEntropy
  refine h.trans (add_le_add le_rfl ?_)
  set E := ∫ b, minS P g l (Function.update y i b) ∂P with hE
  have hEc : E = coordInt (fun _ : Fin n => P) i (minS P g l) y := rfl
  have hEpos : 0 < E := (exp_pos _).trans_le (hg.coordInt_minS_mem l i y).1
  have key : ∀ a, (minS P g l (Function.update y i a) - mixtureS P g l i (Function.update y i a)) *
      log (minS P g l (Function.update y i a) / E) ≤
      log (nuCosh l) * (mixtureS P g l i (Function.update y i a) - minS P g l (Function.update y i
          a)) :=
    fun a => by
      have hS := minS_pos (P := P) (g := g) l (Function.update y i a)
      have hle := hg.minS_le_mixtureS l i (Function.update y i a)
      have hci : E ≤ minS P g l (Function.update y i a) * nuCosh l := by
        have h1 := hg.coordInt_minS_le l i (Function.update y i a)
        rw [coordInt_update] at h1
        rw [hEc]
        exact h1.trans (mul_le_mul_of_nonneg_left (hg.rfac_le_nu hl i _) hS.le)
      have hlog : -log (nuCosh l) ≤ log (minS P g l (Function.update y i a) / E) := by
        rw [← log_inv]
        refine log_le_log (inv_pos.2 (nu_pos l)) ?_
        rw [le_div_iff₀ hEpos, inv_mul_le_iff₀ (nu_pos l)]
        linarith
      nlinarith
  have hSi : Integrable (fun a => mixtureS P g l i (Function.update y i a)) P :=
    integrable_of_mem_Icc hZ fun a => hg.mixtureS_mem l i _
  have hMi : Integrable (fun a => minS P g l (Function.update y i a)) P :=
    integrable_of_mem_Icc hY fun _ => hg.minS_mem l _
  calc ∫ a, (minS P g l (Function.update y i a) - mixtureS P g l i (Function.update y i a)) *
        log (minS P g l (Function.update y i a) / E) ∂P
      ≤ ∫ a, log (nuCosh l) * (mixtureS P g l i (Function.update y i a) -
          minS P g l (Function.update y i a)) ∂P := by
        refine integral_mono ?_ ((hSi.sub hMi).const_mul _) key
        refine integrable_of_measurable_abs_le ((hY.sub hZ).mul (hY.div_const _).log)
          (C := (exp (2 * n * |l|) + exp (2 * n * |l|)) *
            (|log (exp (-(2 * n * |l|)))| + |log (exp (2 * n * |l|))| + |log E|)) fun a => ?_
        rw [abs_mul]
        refine mul_le_mul ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_ (abs_nonneg _)
          (by positivity)
        · rw [abs_of_pos (minS_pos (P := P) (g := g) l _)]; exact (hg.minS_mem l _).2
        · rw [abs_of_pos ((exp_pos _).trans_le (hg.mixtureS_mem l i _).1)]
          exact (hg.mixtureS_mem l i _).2
        · rw [log_div (minS_pos (P := P) (g := g) l _).ne' hEpos.ne']
          exact (abs_sub _ _).trans (add_le_add (abs_log_le (exp_pos _) (hg.minS_mem l _)) le_rfl)
    _ = log (nuCosh l) * (coordInt (fun _ : Fin n => P) i (mixtureS P g l i) y -
          coordInt (fun _ : Fin n => P) i (minS P g l) y) := by
        rw [integral_const_mul, integral_sub hSi hMi]
        rfl

/-- The pointwise form of (2.15.17): with `Eᵢ = Eᵢ S_λ`,
`S_λ(rᵢ − 1) ≤ Eᵢ − S_λ − ν S_λ log Eᵢ + ν S_λ log S_λ + ν S_λ log rᵢ`. -/
theorem minS_mul_rfac_sub_one_le {l : ℝ} (hl : 0 ≤ l) (i : Fin n) (z : Fin n → 𝒳) :
    minS P g l z * (ratioFactor P g l i z - 1) ≤
      coordInt (fun _ : Fin n => P) i (minS P g l) z - minS P g l z -
        nuCosh l * (minS P g l z * log (coordInt (fun _ : Fin n => P) i (minS P g l) z)) +
        nuCosh l * (minS P g l z * log (minS P g l z)) +
        nuCosh l * (minS P g l z * log (ratioFactor P g l i z)) := by
  set S := minS P g l z
  set E := coordInt (fun _ : Fin n => P) i (minS P g l) z
  set r := ratioFactor P g l i z
  have hS : 0 < S := minS_pos (P := P) (g := g) l z
  have hE : 0 < E := (exp_pos _).trans_le (hg.coordInt_minS_mem l i z).1
  have hq : E / S ≤ r := by rw [div_le_iff₀ hS, mul_comm]; exact hg.coordInt_minS_le l i z
  have h := sub_one_sub_mul_log_le (div_pos hE hS) hq (hg.rfac_le_nu hl i z)
  rw [log_div hE.ne' hS.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hS.le
  have e : S * (E / S) = E := by field_simp
  nlinarith

/-- (2.15.17) at one coordinate, integrated:
`E S_λ(rᵢ − 1) ≤ ν E Entᵢ(S_λ) + ν E S_λ log rᵢ`. -/
theorem integral_minS_mul_rfac_sub_one_le {l : ℝ} (hl : 0 ≤ l) (i : Fin n) :
    ∫ z, minS P g l z * (ratioFactor P g l i z - 1) ∂Measure.pi (fun _ : Fin n => P) ≤
      nuCosh l * ∫ z, coordEntropy (fun _ : Fin n => P) i (minS P g l) z
        ∂Measure.pi (fun _ : Fin n => P) +
      nuCosh l * ∫ z, minS P g l z * log (ratioFactor P g l i z) ∂Measure.pi (fun _ : Fin n => P)
          := by
  set μ := Measure.pi (fun _ : Fin n => P)
  have bS := hg.isBoundedMeasurable_minS (n := n) l
  have bE := hg.isBoundedMeasurable_coordInt_minS l i
  have bLE := hg.isBoundedMeasurable_log_coordInt_minS l i
  have bLS := hg.isBoundedMeasurable_log_minS (n := n) l
  have bR := hg.isBoundedMeasurable_rfac l i
  have bLR := hg.isBoundedMeasurable_log_rfac l i
  have hcE : Integrable (coordEntropy (fun _ : Fin n => P) i (minS P g l)) μ :=
    integrable_coordEntropy _ i (hg.measurable_minS l) (exp_pos _) (hg.minS_mem l)
  -- integrate the pointwise bound
  have h1 := integral_mono (μ := μ) (bS.mul (bR.sub (IsBoundedMeasurable.const 1))).integrable
    (((((bE.sub bS).sub ((IsBoundedMeasurable.const (nuCosh l)).mul (bS.mul bLE))).add
      ((IsBoundedMeasurable.const (nuCosh l)).mul (bS.mul bLS))).add
      ((IsBoundedMeasurable.const (nuCosh l)).mul (bS.mul bLR))).integrable)
    (hg.minS_mul_rfac_sub_one_le hl i)
  refine h1.trans (le_of_eq ?_)
  rw [integral_add (((bE.sub bS).sub ((IsBoundedMeasurable.const (nuCosh l)).mul
      (bS.mul bLE))).add ((IsBoundedMeasurable.const (nuCosh l)).mul (bS.mul bLS))).integrable
      ((IsBoundedMeasurable.const (nuCosh l)).mul (bS.mul bLR)).integrable,
    integral_add ((bE.sub bS).sub ((IsBoundedMeasurable.const (nuCosh l)).mul
      (bS.mul bLE))).integrable ((IsBoundedMeasurable.const (nuCosh l)).mul (bS.mul
          bLS)).integrable,
    integral_sub (bE.sub bS).integrable
      ((IsBoundedMeasurable.const (nuCosh l)).mul (bS.mul bLE)).integrable,
    integral_sub bE.integrable bS.integrable, integral_const_mul, integral_const_mul,
    integral_const_mul]
  -- `E Eᵢ = E S` and `E S log Eᵢ = E Eᵢ log Eᵢ`
  have hEE : ∫ z, coordInt (fun _ : Fin n => P) i (minS P g l) z ∂μ = ∫ z, minS P g l z ∂μ :=
    integral_coordInt_of_isBoundedMeasurable _ i bS
  have hSLE : ∫ z, minS P g l z * log (coordInt (fun _ : Fin n => P) i (minS P g l) z) ∂μ =
      ∫ z, coordInt (fun _ : Fin n => P) i (minS P g l) z *
        log (coordInt (fun _ : Fin n => P) i (minS P g l) z) ∂μ := by
    rw [← integral_coordInt_of_isBoundedMeasurable _ i (bS.mul bLE)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have e : (fun y => minS P g l y * log (coordInt (fun _ : Fin n => P) i (minS P g l) y)) =
        fun y => log (coordInt (fun _ : Fin n => P) i (minS P g l) y) * minS P g l y :=
      funext fun y => mul_comm _ _
    simp only
    rw [e, coordInt_mul_left _ i (fun x a => by rw [coordInt_update]), mul_comm]
  have hcEeq : ∫ z, coordEntropy (fun _ : Fin n => P) i (minS P g l) z ∂μ =
      ∫ z, minS P g l z * log (minS P g l z) ∂μ -
        ∫ z, coordInt (fun _ : Fin n => P) i (minS P g l) z *
          log (coordInt (fun _ : Fin n => P) i (minS P g l) z) ∂μ := by
    have e : ∀ z, coordEntropy (fun _ : Fin n => P) i (minS P g l) z =
        coordInt (fun _ : Fin n => P) i (fun y => minS P g l y * log (minS P g l y)) z -
          coordInt (fun _ : Fin n => P) i (minS P g l) z *
            log (coordInt (fun _ : Fin n => P) i (minS P g l) z) := fun z => rfl
    simp_rw [e]
    rw [integral_sub (isBoundedMeasurable_coordInt _ i (bS.mul bLS)).integrable
      (bE.mul bLE).integrable, integral_coordInt_of_isBoundedMeasurable _ i (bS.mul bLS)]
  rw [hEE, hSLE, hcEeq]
  ring

/-- The entropy inequality of the proof of **Theorem 2.15.11**, (2.15.19) combined with the
tensorization (2.15.14) (pp. 371–372): for `λ > 0` with `γ(λ) ≤ 1`,
`(1 − γ(λ)) Ent(S_λ) ≤ n ν(λ) E[S_λ c_{k̂}] − γ(λ) E[S_λ log S_λ]`. -/
theorem entropy_minS_le {l : ℝ} (hl : 0 < l) (hγ : gamNu l ≤ 1) :
    (1 - gamNu l) * entropy (Measure.pi fun _ : Fin n => P) (minS P g l) ≤
      n * nuCosh l * ∫ y, minS P g l y * entRatio P g l (minIdx P g l y) ∂Measure.pi (fun _ : Fin
          n => P) -
        gamNu l * ∫ y, minS P g l y * log (minS P g l y) ∂Measure.pi (fun _ : Fin n => P) := by
  set μ := Measure.pi (fun _ : Fin n => P) with hμ
  set Ent : Fin n → ℝ := fun i => ∫ z, coordEntropy (fun _ : Fin n => P) i (minS P g l) z ∂μ
    with hEnt
  set A := ∫ y, minS P g l y * log (minS P g l y) ∂μ with hA
  set C := ∫ y, minS P g l y * entRatio P g l (minIdx P g l y) ∂μ with hC
  have bS := hg.isBoundedMeasurable_minS (n := n) l
  have bc := hg.isBoundedMeasurable_cfun_khat (n := n) l
  have hν1 := one_le_nu hl.le
  have hlogν : 0 ≤ log (nuCosh l) := Real.log_nonneg hν1
  -- the coordinatewise bound `Entᵢ ≤ νC + log ν · E S(rᵢ − 1)`
  have step : ∀ i, Ent i ≤ nuCosh l * C +
      log (nuCosh l) * ∫ z, minS P g l z * (ratioFactor P g l i z - 1) ∂μ := fun i => by
    have bSs := hg.isBoundedMeasurable_mixtureS l i
    have bR := hg.isBoundedMeasurable_rfac l i
    have hcS : Integrable (coordEntropy (fun _ : Fin n => P) i (mixtureS P g l i)) μ :=
      integrable_coordEntropy _ i (hg.measurable_mixtureS l i) (exp_pos _) (hg.mixtureS_mem l i)
    have h1 : Ent i ≤ ∫ z, coordEntropy (fun _ : Fin n => P) i (mixtureS P g l i) z ∂μ +
        log (nuCosh l) * (∫ z, mixtureS P g l i z ∂μ - ∫ z, minS P g l z ∂μ) := by
      have hi := integral_mono (μ := μ)
        (integrable_coordEntropy _ i (hg.measurable_minS l) (exp_pos _) (hg.minS_mem l))
        (hcS.add (((isBoundedMeasurable_coordInt _ i bSs).sub
          (isBoundedMeasurable_coordInt _ i bS)).integrable.const_mul (log (nuCosh l))))
        (hg.coordEntropy_minS_le hl.le i)
      refine hi.trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      rw [integral_add hcS (((isBoundedMeasurable_coordInt _ i bSs).sub
          (isBoundedMeasurable_coordInt _ i bS)).integrable.const_mul (log (nuCosh l))),
        integral_const_mul, integral_sub (isBoundedMeasurable_coordInt _ i bSs).integrable
          (isBoundedMeasurable_coordInt _ i bS).integrable,
        integral_coordInt_of_isBoundedMeasurable _ i bSs,
        integral_coordInt_of_isBoundedMeasurable _ i bS]
    have h2 : ∫ z, coordEntropy (fun _ : Fin n => P) i (mixtureS P g l i) z ∂μ ≤ nuCosh l * C := by
      have hi := integral_mono (μ := μ) hcS
        ((isBoundedMeasurable_coordInt _ i (bS.mul bc)).integrable.const_mul (nuCosh l))
        (hg.coordEntropy_mixtureS_le hl.le i)
      rwa [integral_const_mul, integral_coordInt_of_isBoundedMeasurable _ i (bS.mul bc)] at hi
    have h3 : ∫ z, mixtureS P g l i z ∂μ = ∫ z, minS P g l z * ratioFactor P g l i z ∂μ := by
      rw [← integral_coordInt_of_isBoundedMeasurable _ i bSs,
        ← integral_coordInt_of_isBoundedMeasurable _ i (bS.mul bR)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => hg.coordInt_mixtureS l i z)
    have h4 : ∫ z, minS P g l z * (ratioFactor P g l i z - 1) ∂μ =
        ∫ z, minS P g l z * ratioFactor P g l i z ∂μ - ∫ z, minS P g l z ∂μ := by
      simp_rw [mul_sub, mul_one]
      exact integral_sub (bS.mul bR).integrable bS.integrable
    rw [h4, ← h3]
    linarith
  -- the bound of `integral_minS_mul_rfac_sub_one_le` summed over `i`
  have hsumlog : ∑ i, ∫ z, minS P g l z * log (ratioFactor P g l i z) ∂μ = -A := by
    rw [← integral_finsetSum _ fun i _ => (bS.mul (hg.isBoundedMeasurable_log_rfac l i)).integrable,
      hA, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← Finset.mul_sum, hg.sum_log_rfac, mul_neg]
  have hD : ∀ i, ∫ z, minS P g l z * (ratioFactor P g l i z - 1) ∂μ ≤
      nuCosh l * Ent i + nuCosh l * ∫ z, minS P g l z * log (ratioFactor P g l i z) ∂μ := fun i =>
    hg.integral_minS_mul_rfac_sub_one_le hl.le i
  have hsum : ∑ i, Ent i ≤ n * nuCosh l * C + gamNu l * (∑ i, Ent i) - gamNu l * A := by
    have h1 : ∑ i, Ent i ≤ ∑ i, (nuCosh l * C +
        log (nuCosh l) * (nuCosh l * Ent i + nuCosh l * ∫ z, minS P g l z * log (ratioFactor P g l
            i z) ∂μ)) :=
      Finset.sum_le_sum fun i _ =>
        (step i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hD i) hlogν))
    have e : ∑ i, (nuCosh l * C +
        log (nuCosh l) * (nuCosh l * Ent i + nuCosh l * ∫ z, minS P g l z * log (ratioFactor P g l
            i z) ∂μ)) =
        n * nuCosh l * C + gamNu l * (∑ i, Ent i) +
          gamNu l * ∑ i, ∫ z, minS P g l z * log (ratioFactor P g l i z) ∂μ := by
      unfold gamNu
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      ring
    rw [e, hsumlog] at h1
    linarith
  -- tensorization
  have hten := entropy_pi_le (fun _ : Fin n => P) (hg.measurable_minS l) (exp_pos _)
    (hg.minS_mem l)
  have h1γ : 0 ≤ 1 - gamNu l := by linarith
  calc (1 - gamNu l) * entropy μ (minS P g l) ≤ (1 - gamNu l) * ∑ i, Ent i :=
        mul_le_mul_of_nonneg_left hten h1γ
    _ ≤ _ := by linarith

end ClassHyp

end Ent

/-! ### The derivative of `λ ↦ E S_λ` from the right (p. 372) -/

/-- Differentiation under the integral sign: for bounded measurable `w`, `X` and a finite
measure, `t ↦ ∫ w e^{tX}` has derivative `∫ w X e^{tX}`. -/
theorem hasDerivAt_integral_mul_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {w X : Ω → ℝ} (hw : IsBoundedMeasurable w)
    (hX : IsBoundedMeasurable X) (t : ℝ) :
    HasDerivAt (fun t => ∫ ω, w ω * exp (t * X ω) ∂μ) (∫ ω, w ω * X ω * exp (t * X ω) ∂μ) t := by
  obtain ⟨hwm, W, hW⟩ := hw
  obtain ⟨hXm, B, hB⟩ := hX
  have hbound : ∀ ω, ∀ s ∈ Metric.ball t 1,
      ‖w ω * X ω * exp (s * X ω)‖ ≤ |W| * |B| * exp ((|t| + 1) * |B|) := by
    intro ω s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have hs' : |s| ≤ |t| + 1 := by
      have := abs_sub_abs_le_abs_sub s t
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith
    have hX' : |X ω| ≤ |B| := (hB ω).trans (le_abs_self _)
    have he : exp (s * X ω) ≤ exp ((|t| + 1) * |B|) := by
      refine exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul hs' hX' (abs_nonneg _) (by positivity)
    exact mul_le_mul (mul_le_mul ((hW ω).trans (le_abs_self _)) hX' (abs_nonneg _)
      (abs_nonneg _)) he (exp_pos _).le (by positivity)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t ω => w ω * exp (t * X ω)) (F' := fun t ω => w ω * X ω * exp (t * X ω))
    (bound := fun _ => |W| * |B| * exp ((|t| + 1) * |B|)) (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hwm.mul (hXm.const_mul s).exp).aestronglyMeasurable)
    ?_ ((hwm.mul hXm).mul (hXm.const_mul t).exp).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound) (integrable_const _)
    (Filter.Eventually.of_forall fun ω s _ => ?_)).2
  · refine integrable_of_measurable_abs_le (hwm.mul (hXm.const_mul t).exp)
      (C := |W| * exp (|t| * |B|)) fun ω => ?_
    rw [abs_mul, abs_of_pos (exp_pos _)]
    refine mul_le_mul ((hW ω).trans (le_abs_self _)) (exp_le_exp.2 ((le_abs_self _).trans ?_))
      (exp_pos _).le (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hB ω).trans (le_abs_self _)) (abs_nonneg _)
  · have := ((hasDerivAt_id' s).mul_const (X ω)).exp.const_mul (w ω)
    convert this using 1; ring

section Deriv

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {K n : ℕ}
  {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Fin (K + 1) → 𝒳 → ℝ} {s2 : ℝ}

/-- The function `G_λ(z) = E e^{−e_{k̂_λ}(z)}` (the minimizer `k̂_λ` frozen at `λ`):
`E S_z ≤ G_λ(z)`, with equality at `z = λ`. -/
noncomputable def frozenLaplace (n : ℕ) (P : Measure 𝒳) (g : Fin (K + 1) → 𝒳 → ℝ) (l z : ℝ) : ℝ :=
  ∫ y, exp (-minExponent P g z (minIdx P g l y) y) ∂Measure.pi (fun _ : Fin n => P)

namespace ClassHyp

variable (hg : ClassHyp P g s2)
include hg

/-- `λ ↦ Mₖ(λ)` has derivative `M'ₖ(λ) = P(−gₖ e^{−λgₖ})`. -/
theorem hasDerivAt_lap (k : Fin (K + 1)) (l : ℝ) :
    HasDerivAt (fun z => laplaceNeg P g z k) (∫ x, -g k x * exp (-(l * g k x)) ∂P) l := by
  have hb : IsBoundedMeasurable fun x => -g k x :=
    ⟨(hg.meas k).neg, 1, fun x => by rw [abs_neg]; exact hg.abs_le_one k x⟩
  have h := hasDerivAt_integral_mul_exp (μ := P) (w := fun _ => 1) (X := fun x => -g k x)
    (IsBoundedMeasurable.const 1) hb l
  have e1 : (fun t => ∫ ω, (1 : ℝ) * exp (t * -g k ω) ∂P) = fun z => laplaceNeg P g z k := by
    funext z; unfold laplaceNeg; simp only [one_mul, mul_neg]
  have e2 : ∫ ω, (1 : ℝ) * -g k ω * exp (l * -g k ω) ∂P =
      ∫ x, -g k x * exp (-(l * g k x)) ∂P := by simp only [one_mul, mul_neg]
  rw [e1, e2] at h
  exact h

/-- `cₖ = λM'ₖ(λ)/Mₖ(λ) − log Mₖ(λ)` (the book's `λL'ₖ − Lₖ`, p. 372). -/
theorem cfun_eq (l : ℝ) (k : Fin (K + 1)) :
    entRatio P g l k = l * (∫ x, -g k x * exp (-(l * g k x)) ∂P) / laplaceNeg P g l k -
      log (laplaceNeg P g l k) := by
  have hM := (hg.lap_pos l k).ne'
  unfold entRatio entropy
  simp only [log_exp]
  have e : ∫ x, exp (-(l * g k x)) * -(l * g k x) ∂P =
      l * ∫ x, -g k x * exp (-(l * g k x)) ∂P := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e]
  change (l * ∫ x, -g k x * exp (-(l * g k x)) ∂P - laplaceNeg P g l k * log (laplaceNeg P g l k)) /
    laplaceNeg P g l k = _
  field_simp

omit [IsProbabilityMeasure P] in
theorem isBoundedMeasurable_neg_sum (k : Fin (K + 1)) :
    IsBoundedMeasurable fun y : Fin n → 𝒳 => -∑ i, g k (y i) :=
  (IsBoundedMeasurable.sum Finset.univ fun i _ =>
    (⟨(hg.meas k).comp (measurable_pi_apply i), 1, fun _ => hg.abs_le_one k _⟩ :
      IsBoundedMeasurable fun y : Fin n → 𝒳 => g k (y i))).neg

omit hg [IsProbabilityMeasure P] in
/-- `e^{−eₖ(z)} = e^{−n log Mₖ(z)} e^{z(−∑ᵢ gₖ(yᵢ))}`. -/
theorem exp_neg_expo_split (z : ℝ) (k : Fin (K + 1)) (y : Fin n → 𝒳) :
    exp (-minExponent P g z k y) = exp (-(n * log (laplaceNeg P g z k))) * exp (z * -∑ i, g k (y
        i)) := by
  rw [← exp_add]; unfold minExponent; ring_nf

/-- `G_λ(z) = ∑ₖ e^{−n log Mₖ(z)} E[1{k̂_λ = k} e^{−z∑ᵢ gₖ(Xᵢ)}]`. -/
theorem frozen_eq_sum (l z : ℝ) :
    frozenLaplace n P g l z = ∑ k, exp (-(n * log (laplaceNeg P g z k))) *
      ∫ y, minIdxInd P g l k y * exp (z * -∑ i, g k (y i)) ∂Measure.pi (fun _ : Fin n => P) := by
  unfold frozenLaplace
  have e : ∀ y : Fin n → 𝒳, exp (-minExponent P g z (minIdx P g l y) y) =
      ∑ k, exp (-(n * log (laplaceNeg P g z k))) * (minIdxInd P g l k y * exp (z * -∑ i, g k (y
          i))) :=
    fun y => by
      rw [comp_idx_eq_sum (minIdx P g l) (fun k y => exp (-minExponent P g z k y)) y]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [exp_neg_expo_split (P := P) (g := g)]; unfold minIdxInd; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => ?_]
  · simp_rw [integral_const_mul]
  · have hb := (hg.isBoundedMeasurable_indK (n := n) l k).mul
      ((IsBoundedMeasurable.const z).mul (hg.isBoundedMeasurable_neg_sum k)).exp
    exact hb.integrable.const_mul _

/-- `E S_z ≤ G_λ(z)` for every `z`. -/
theorem integral_minS_le_frozen (l z : ℝ) :
    ∫ y, minS P g z y ∂Measure.pi (fun _ : Fin n => P) ≤ frozenLaplace n P g l z := by
  unfold frozenLaplace
  refine integral_mono (hg.isBoundedMeasurable_minS z).integrable ?_ fun y =>
    minS_le (P := P) (g := g) z (minIdx P g l y) y
  exact (isBoundedMeasurable_comp_idx (F := fun k y => exp (-minExponent P g z k y))
    (hg.measurable_khat l) fun k => ⟨(hg.measurable_expo z k).neg.exp, _, fun y => by
      rw [abs_of_pos (exp_pos _)]; exact (hg.exp_neg_expo_mem z k y).2⟩).integrable

omit hg [IsProbabilityMeasure P] in
/-- `G_λ(λ) = E S_λ`. -/
theorem frozen_self (l : ℝ) :
    frozenLaplace n P g l l = ∫ y, minS P g l y ∂Measure.pi (fun _ : Fin n => P) := rfl

/-- The derivative of the frozen function at `λ` (p. 372): `G_λ` is differentiable at `λ` with a
derivative `D` satisfying `λD = E S_λ log S_λ − n E[S_λ c_{k̂}]` (the book's
`λF'(λ) = E S_λ log S_λ − n E S_λ(λL'_{k̂} − L_{k̂})`; with the minimizer frozen, the book's
partition of `[0, ∞)` into intervals of analyticity is not needed). -/
theorem exists_hasDerivAt_frozen (l : ℝ) :
    ∃ D, HasDerivAt (frozenLaplace n P g l) D l ∧
      l * D = ∫ y, minS P g l y * log (minS P g l y) ∂Measure.pi (fun _ : Fin n => P) -
        n * ∫ y, minS P g l y * entRatio P g l (minIdx P g l y) ∂Measure.pi (fun _ : Fin n => P)
            := by
  set μ := Measure.pi (fun _ : Fin n => P) with hμ
  set Mp : Fin (K + 1) → ℝ := fun k => ∫ x, -g k x * exp (-(l * g k x)) ∂P with hMp
  set Ek : Fin (K + 1) → ℝ → ℝ := fun k z => exp (-(n * log (laplaceNeg P g z k))) with hEk
  set Ak : Fin (K + 1) → ℝ → ℝ := fun k z =>
    ∫ y, minIdxInd P g l k y * exp (z * -∑ i, g k (y i)) ∂μ with hAk
  set Ak' : Fin (K + 1) → ℝ := fun k =>
    ∫ y, minIdxInd P g l k y * (-∑ i, g k (y i)) * exp (l * -∑ i, g k (y i)) ∂μ with hAk'
  set Ek' : Fin (K + 1) → ℝ := fun k => Ek k l * -(n * (Mp k / laplaceNeg P g l k)) with hEk'
  have hA : ∀ k, HasDerivAt (Ak k) (Ak' k) l := fun k =>
    hasDerivAt_integral_mul_exp (hg.isBoundedMeasurable_indK l k)
      (hg.isBoundedMeasurable_neg_sum k) l
  have hE : ∀ k, HasDerivAt (Ek k) (Ek' k) l := fun k =>
    (((hg.hasDerivAt_lap k l).log (hg.lap_pos l k).ne').const_mul (n : ℝ)).neg.exp
  refine ⟨∑ k, (Ek' k * Ak k l + Ek k l * Ak' k), ?_, ?_⟩
  · have hfun : frozenLaplace n P g l = fun z => ∑ k, Ek k z * Ak k z :=
      funext fun z => hg.frozen_eq_sum l z
    rw [hfun]
    exact HasDerivAt.fun_sum fun k _ => (hE k).mul (hA k)
  -- the identity
  have bS := hg.isBoundedMeasurable_minS (n := n) l
  have bLS := hg.isBoundedMeasurable_log_minS (n := n) l
  have bc := hg.isBoundedMeasurable_cfun_khat (n := n) l
  have bI : ∀ k, IsBoundedMeasurable fun y : Fin n → 𝒳 =>
      minIdxInd P g l k y * exp (l * -∑ i, g k (y i)) := fun k =>
    (hg.isBoundedMeasurable_indK l k).mul
      ((IsBoundedMeasurable.const l).mul (hg.isBoundedMeasurable_neg_sum k)).exp
  have bJ : ∀ k, IsBoundedMeasurable fun y : Fin n → 𝒳 =>
      minIdxInd P g l k y * (-∑ i, g k (y i)) * exp (l * -∑ i, g k (y i)) := fun k =>
    ((hg.isBoundedMeasurable_indK l k).mul (hg.isBoundedMeasurable_neg_sum k)).mul
      ((IsBoundedMeasurable.const l).mul (hg.isBoundedMeasurable_neg_sum k)).exp
  have hpt : ∀ y : Fin n → 𝒳, minS P g l y * log (minS P g l y) - n * (minS P g l y *
      entRatio P g l (minIdx P g l y)) = ∑ k, (l * Ek' k * (minIdxInd P g l k y *
        exp (l * -∑ i, g k (y i))) + l * Ek k l * (minIdxInd P g l k y * (-∑ i, g k (y i)) *
          exp (l * -∑ i, g k (y i)))) := fun y => by
    have e1 : minS P g l y * log (minS P g l y) - n * (minS P g l y * entRatio P g l (minIdx P g l
        y)) =
        exp (-minExponent P g l (minIdx P g l y) y) * (-minExponent P g l (minIdx P g l y) y) -
          n * (exp (-minExponent P g l (minIdx P g l y) y) * entRatio P g l (minIdx P g l y)) := by
      unfold minS; rw [log_exp]
    rw [e1, comp_idx_eq_sum (minIdx P g l) (fun k y => exp (-minExponent P g l k y) *
        (-minExponent P g l k y) -
          n * (exp (-minExponent P g l k y) * entRatio P g l k)) y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [exp_neg_expo_split (P := P) (g := g) l k y, hg.cfun_eq l k]
    have hM := (hg.lap_pos l k).ne'
    simp only [hEk', hEk, hMp]
    unfold minExponent minIdxInd
    field_simp
    ring
  have hint : ∫ y, minS P g l y * log (minS P g l y) ∂μ -
      n * ∫ y, minS P g l y * entRatio P g l (minIdx P g l y) ∂μ =
      ∫ y, (minS P g l y * log (minS P g l y) - n * (minS P g l y *
        entRatio P g l (minIdx P g l y))) ∂μ := by
    rw [integral_sub (bS.mul bLS).integrable ((bS.mul bc).integrable.const_mul _),
      integral_const_mul]
  rw [hint]
  simp_rw [hpt]
  have hI1 : ∀ k, Integrable (fun y : Fin n → 𝒳 => l * Ek' k * (minIdxInd P g l k y *
      exp (l * -∑ i, g k (y i)))) μ := fun k => (bI k).integrable.const_mul _
  have hJ1 : ∀ k, Integrable (fun y : Fin n → 𝒳 => l * Ek k l * (minIdxInd P g l k y *
      (-∑ i, g k (y i)) * exp (l * -∑ i, g k (y i)))) μ := fun k => (bJ k).integrable.const_mul _
  have hIJ : ∀ k, Integrable (fun y : Fin n → 𝒳 => l * Ek' k * (minIdxInd P g l k y *
      exp (l * -∑ i, g k (y i))) + l * Ek k l * (minIdxInd P g l k y * (-∑ i, g k (y i)) *
        exp (l * -∑ i, g k (y i)))) μ := fun k => (hI1 k).add (hJ1 k)
  rw [integral_finsetSum _ fun k _ => hIJ k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (hI1 k) (hJ1 k), integral_const_mul, integral_const_mul]
  simp only [hAk, hAk']
  ring

end ClassHyp

end Deriv

end EmpiricalProcess.KleinRio
