/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Reduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance

/-!
# Talagrand's inequality: consequences of the Bousquet bound

van der Vaart and Wellner (2023), §2.15.2 "Talagrand's Inequality" (printed pp. 366–374).

## Main results

* `bennettH`, `bennettH0`, `bennettH1`: the functions `h(t) = t(log t − 1) + 1` (2.15.4) and
  `h₀(t) = t²/(2(1 + t))`, `h₁(t) = 1 + t − √(1 + 2t)` (p. 367).
* `nine_mul_bennettH1_le`, `bennettH0_le_bennettH1`: the inequalities **(2.15.6)** (p. 367),
  `h(1 + t) ≥ 9h₁(t/3) ≥ 9h₀(t/3)`, written as `h(1 + 3y) ≥ 9h₁(y) ≥ 9h₀(y)` for `y ≥ 0`;
  `bennettH1_sqrt_add`: `h₁⁻¹(s) = √(2s) + s` (p. 368).
* `BousquetBound P n`: the statement of **Theorem 2.15.5** (Bousquet–Talagrand, p. 366), for
  countable classes with `f − Pf ≤ b` (any `b > 0`; book: `b = 1`) and any `w ≥ w_n`, `w > 0`.
  The results below take it as the hypothesis `hB`; it is proved for every `P` and `n` as
  `EmpiricalProcess.TalagrandProof.bousquetBound`.
* `measure_iSup_ge_le_exp_bernstein`: the supremum analogue of **Corollary 2.15.7** (p. 368)
  (the `h₀` bound (2.15.8); the book's corollary is for `‖𝔾ₙ‖_F` with `|f − Pf| ≤ 1`):
  `P(sup_F 𝔾ₙ f − E sup ≥ x) ≤ exp(−½x²/(w + bx/(3√n)))`.
* `measure_iSup_ge_le_exp_neg`: **(2.15.9)** (p. 368):
  `P(sup − E sup ≥ √(2tw) + bt/(3√n)) ≤ e^{−t}`.
* `talagrand_simplified`: **Lemma 2.15.10** (p. 368), with the book's constants, from
  `BousquetBound`, in the exact form of the hypothesis `TalagrandSimplifiedBound P n` of
  `EmpiricalProcess.Statistics.ModelSelection` (so that hypothesis follows from `BousquetBound`
  by a one-line bridge).
* `bousquetBound_dirac`: `BousquetBound` for a point mass (now subsumed by
  `TalagrandProof.bousquetBound`).

## The hypothesis

The book proves Theorem 2.15.5 from Proposition 2.15.12 by the entropy method (tensorization of
entropy, Problems 2.15.3 and 2.15.5; the monotonicity in Problem 2.15.6, which the book cites
from Bousquet (2003, Lemma A.3); the differential inequality of Problem 2.15.7). The results of
this file take Theorem 2.15.5 as the hypothesis `hB : BousquetBound P n`; the entropy method and
Proposition 2.15.12 are formalized in `EmpiricalProcess.Probability.EntropyMethod`, and
`EmpiricalProcess.TalagrandProof.bousquetBound` proves `BousquetBound P n` for every `P` and `n`,
so each result here becomes unconditional when composed with it. `BousquetBound` is
stated for every countable class of measurable square-integrable functions with `f − Pf ≤ b`,
every `σ² ≥ sup_F Var f`, every `w > 0` with `w ≥ σ² + 2b n^{−1/2} E sup_F 𝔾ₙ f`, and every
`t ≥ 0`: `Pⁿ(sup_F 𝔾ₙ f − E sup_F 𝔾ₙ f ≥ t) ≤ exp(−(nw/b²) h(1 + bt/(√n w)))`. For `b = 1` and
`w = w_n` this is the book's display; general `b` follows by applying the book's theorem to
`f/b`, and `w ≥ w_n` by the monotonicity of `w ↦ w h(1 + a/w)` (derivative
`log(1 + a/w) − a/w ≤ 0`); in the proof of `TalagrandProof.bousquetBound` both enter directly
(`b` by scaling, `w ≥ w_n` through the Laplace transform bound). Requiring `w > 0` avoids the
degenerate case `w_n = 0`, where the book's bound is undefined.

## Correction to the book (Lemma 2.15.10)

The book proves Lemma 2.15.10 by applying (2.15.9) to `f/M`; but `‖f‖_∞ ≤ M` only gives
`f/M − P f/M ≤ 2`, not `≤ 1`, and with range bound `2M` the route gives the constant `8/3`
on `Mt/√n` instead of `2`. The statement is nevertheless true, and is proved here by a repaired
argument: take `b = M + min(δ, M) ≥ sup (f − Pf)` (as `|Pf| ≤ min(δ, M)`); (2.15.9) gives
`𝔾ₙ f ≤ 2E sup + √2 δ√t + (4/3) b t/√n` with probability `≥ 1 − e^{−t}`, which is below the
claimed `2E sup + 2Mt/√n + 2δ√t` when `t ≤ n/2`; when `t > n/2`, the deterministic bound
`𝔾ₙ f ≤ √n b` is already below it.

## Not formalized

* In this file only the supremum versions are proved. The norm version of Corollary 2.15.7 and
  of (2.15.9) and the `ψ` form of Theorem 2.15.5 are in `TalagrandForms`; Theorem 2.15.11 (lower
  tail, Klein–Rio) is in `KleinRio`; Problem 2.15.3 (in part, with `EntropyMethod`), Problems
  2.15.4, 2.15.10 and the special case for sums of nonnegative variables are in
  `Probability.EntropyHerbst`; Problem 2.15.1 (one-sided form) is in `BoundedDifferenceCover`;
  Proposition 2.15.12, Problems 2.15.5 and 2.15.6, and Theorem 2.15.5 with its norm version are
  in `EntropyMethod` and `TalagrandProof`. Not formalized: Problem 2.15.3(ii) as an infimum
  with its attainment and the suprema in (i), (i′) over unbounded `U`, `V`; Problem 2.15.7
  (bypassed in `EntropyMethod`); Problems 2.15.8–2.15.9 (bypassed in `KleinRio`); the
  Boucheron–Lugosi–Massart lower bound (p. 371).
-/

namespace EmpiricalProcess.Talagrand

open MeasureTheory ProbabilityTheory Real Set

/-! ### The functions `h`, `h₀`, `h₁` and (2.15.6) -/

/-- `h(t) = t(log t − 1) + 1`, (2.15.4) (p. 366). -/
noncomputable def bennettH (t : ℝ) : ℝ := t * (log t - 1) + 1

/-- `h₀(t) = t²/(2(1 + t))` (p. 367). -/
noncomputable def bennettH0 (t : ℝ) : ℝ := t ^ 2 / (2 * (1 + t))

/-- `h₁(t) = 1 + t − √(1 + 2t)` (p. 367). -/
noncomputable def bennettH1 (t : ℝ) : ℝ := 1 + t - √(1 + 2 * t)

/-- The logarithmic inequality behind (2.15.6): for `r ≥ 1`,
`6(r − 1)(2r − 1)/(3r² − 1) ≤ log((3r² − 1)/2)`. (The derivative of the difference is
`18(r − 1)³/(3r² − 1)²`.) -/
theorem le_log_aux {r : ℝ} (hr : 1 ≤ r) :
    (12 * r ^ 2 - 18 * r + 6) / (3 * r ^ 2 - 1) ≤ log ((3 * r ^ 2 - 1) / 2) := by
  let φ : ℝ → ℝ := fun r => log ((3 * r ^ 2 - 1) / 2) - (12 * r ^ 2 - 18 * r + 6) / (3 * r ^ 2 - 1)
  let φ' : ℝ → ℝ := fun r => 3 * r / ((3 * r ^ 2 - 1) / 2) -
    ((24 * r - 18) * (3 * r ^ 2 - 1) - (12 * r ^ 2 - 18 * r + 6) * (6 * r)) /
      (3 * r ^ 2 - 1) ^ 2
  have hpos : ∀ x : ℝ, 1 ≤ x → 0 < 3 * x ^ 2 - 1 := fun x hx => by nlinarith
  have hderiv : ∀ x : ℝ, 1 ≤ x → HasDerivAt φ (φ' x) x := fun x hx => by
    have h1 : HasDerivAt (fun r : ℝ => (3 * r ^ 2 - 1) / 2) (3 * x) x := by
      have := (((hasDerivAt_pow 2 x).const_mul 3).sub_const 1).div_const 2
      convert this using 1; ring
    have h2 : HasDerivAt (fun r : ℝ => 12 * r ^ 2 - 18 * r + 6) (24 * x - 18) x := by
      have := (((hasDerivAt_pow 2 x).const_mul 12).sub ((hasDerivAt_id x).const_mul 18)).add_const
        (6 : ℝ)
      convert this using 1; simp; ring
    have h3 : HasDerivAt (fun r : ℝ => 3 * r ^ 2 - 1) (6 * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul 3).sub_const (1 : ℝ)
      convert this using 1; ring
    have hx0 := hpos x hx
    exact (h1.log (by positivity)).sub (h2.div h3 hx0.ne')
  have hmono : MonotoneOn φ (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) (f' := φ') ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (le_of_lt hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (1 : ℝ) < x := hx
      have h0 := hpos x hx'.le
      have : φ' x = 18 * (x - 1) ^ 3 / (3 * x ^ 2 - 1) ^ 2 := by
        simp only [φ']; field_simp; ring
      rw [this]
      have : 0 ≤ (x - 1) ^ 3 := pow_nonneg (by linarith) 3
      positivity
  have := hmono (mem_Ici.2 le_rfl) hr hr
  simp only [φ] at this
  norm_num at this
  linarith

/-- **(2.15.6)** (p. 367), first inequality: `9 h₁(y) ≤ h(1 + 3y)` for `y ≥ 0` (the book:
`h(1 + t) ≥ 9h₁(t/3)`). -/
theorem nine_mul_bennettH1_le {y : ℝ} (hy : 0 ≤ y) : 9 * bennettH1 y ≤ bennettH (1 + 3 * y) := by
  set r := √(1 + 2 * y) with hr
  have hr2 : r ^ 2 = 1 + 2 * y := Real.sq_sqrt (by linarith)
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Real.one_le_sqrt.2 (by linarith)
  have hl := le_log_aux hr1
  have he : (3 * r ^ 2 - 1) / 2 = 1 + 3 * y := by rw [hr2]; ring
  rw [he] at hl
  have hpos : 0 < 3 * r ^ 2 - 1 := by nlinarith
  have hkey : 12 * r ^ 2 - 18 * r + 6 ≤ (3 * r ^ 2 - 1) * log (1 + 3 * y) := by
    rw [div_le_iff₀ hpos] at hl; linarith
  unfold bennettH bennettH1
  rw [← hr]
  have : (3 * r ^ 2 - 1) = 2 * (1 + 3 * y) := by rw [hr2]; ring
  rw [this] at hkey
  nlinarith

/-- **(2.15.6)** (p. 367), second inequality: `h₀(y) ≤ h₁(y)` for `y ≥ 0`. -/
theorem bennettH0_le_bennettH1 {y : ℝ} (hy : 0 ≤ y) : bennettH0 y ≤ bennettH1 y := by
  unfold bennettH0 bennettH1
  set r := √(1 + 2 * y)
  have hr2 : r ^ 2 = 1 + 2 * y := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (r - (1 + y))]

/-- The inverse of `h₁` (p. 368): `h₁(√(2s) + s) = s` for `s ≥ 0`. -/
theorem bennettH1_sqrt_add {s : ℝ} (hs : 0 ≤ s) : bennettH1 (√(2 * s) + s) = s := by
  unfold bennettH1
  have hq : √(2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
  have : √(1 + 2 * (√(2 * s) + s)) = 1 + √(2 * s) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    nlinarith
  rw [this]; ring

/-! ### The hypothesis: Theorem 2.15.5 -/

section Hypothesis

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The statement of **Theorem 2.15.5** (Bousquet–Talagrand inequality, p. 366) for `P` and `n`
(see the module docstring), used as the hypothesis `hB` below and proved for every `P` and `n` as
`EmpiricalProcess.TalagrandProof.bousquetBound`: for every countable class `F` of measurable
functions in `L₂(P)` with `f − Pf ≤ b` (`b > 0`), every `σ² ≥ sup_F Var f`, every `w > 0` with
`w ≥ σ² + 2b n^{−1/2} E sup_F 𝔾ₙ f` (the supremum integrable), and every `t ≥ 0`,
`Pⁿ(sup_F 𝔾ₙ f ≥ E sup_F 𝔾ₙ f + t) ≤ exp(−(nw/b²) h(1 + bt/(√n w)))` (Bousquet (2002,
Theorem 2.3), the source the book follows, rescaled to range bound `b` and weakened to
`w ≥ w_n`). -/
def BousquetBound (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) : Prop :=
  ∀ (F : Set (𝒳 → ℝ)) (b σ2 w t : ℝ), F.Countable → (∀ f ∈ F, Measurable f) →
    (∀ f ∈ F, MemLp f 2 P) → 0 < b → (∀ f ∈ F, ∀ x, f x - ∫ z, f z ∂P ≤ b) →
    (∀ f ∈ F, variance f P ≤ σ2) →
    Integrable (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y) (Measure.pi fun _ : Fin n => P) →
    0 < w →
    σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ∂(Measure.pi fun _ : Fin n => P) ≤ w →
    0 ≤ t →
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤
      ENNReal.ofReal (exp (-(n * w / b ^ 2) * bennettH (1 + b * t / (√n * w))))

/-- `BousquetBound` holds for a point mass (where `𝔾ₙ f = 0`); subsumed by
`EmpiricalProcess.TalagrandProof.bousquetBound`. -/
theorem bousquetBound_dirac (n : ℕ) : BousquetBound (Measure.dirac ()) n := by
  intro F b σ2 w t _ _ _ _ _ _ _ _ _ ht
  have h0 : ∀ y : Fin n → Unit, (⨆ g : F, empProc (Measure.dirac ()) (g : Unit → ℝ) y) = 0 :=
    fun y => by
      have : ∀ g : F, empProc (Measure.dirac ()) (g : Unit → ℝ) y = 0 := fun g => by
        simp [empProc]
      simp only [this, Real.iSup_const_zero]
  simp only [h0, integral_zero, zero_add]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [bennettH]
  · have : {y : Fin n → Unit | t ≤ 0} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]; exact ht'
    rw [this, measure_empty]; exact bot_le

end Hypothesis

/-! ### Consequences: Corollary 2.15.7, (2.15.9), Lemma 2.15.10 -/

section Consequences

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- The supremum analogue of **Corollary 2.15.7** (p. 368), i.e. the `h₀` bound (2.15.8) for
`sup_F 𝔾ₙ f` (the book's corollary is for `‖𝔾ₙ‖_F` with `|f − Pf| ≤ 1`): under the hypotheses of
`BousquetBound` (with `n ≥ 1`), for every `x ≥ 0`,
`Pⁿ(sup_F 𝔾ₙ f ≥ E sup_F 𝔾ₙ f + x) ≤ exp(−½ x²/(w + bx/(3√n)))` (book: `b = 1`, `w = w_n`). -/
theorem measure_iSup_ge_le_exp_bernstein (hB : BousquetBound P n) (hn : 0 < n)
    {F : Set (𝒳 → ℝ)} {b σ2 w : ℝ} (hF : F.Countable) (hFm : ∀ f ∈ F, Measurable f)
    (hL2 : ∀ f ∈ F, MemLp f 2 P) (hb : 0 < b) (hFb : ∀ f ∈ F, ∀ x, f x - ∫ z, f z ∂P ≤ b)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hint : Integrable (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y)
      (Measure.pi fun _ : Fin n => P)) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) + x ≤
        ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤
      ENNReal.ofReal (exp (-(1 / 2) * x ^ 2 / (w + b * x / (3 * √n)))) := by
  refine (hB F b σ2 w x hF hFm hL2 hb hFb hvar hint hw hwn hx).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  set y := b * x / (3 * √n * w) with hy
  have hy0 : 0 ≤ y := by positivity
  have he : 1 + b * x / (√n * w) = 1 + 3 * y := by rw [hy]; field_simp
  rw [he]
  have h1 := (nine_mul_bennettH1_le hy0).trans' (by
    have := bennettH0_le_bennettH1 hy0; linarith : 9 * bennettH0 y ≤ 9 * bennettH1 y)
  have hc : 0 ≤ n * w / b ^ 2 := by positivity
  have h2 : -(n * w / b ^ 2) * bennettH (1 + 3 * y) ≤ -(n * w / b ^ 2) * (9 * bennettH0 y) := by
    nlinarith
  refine le_trans h2 (le_of_eq ?_)
  unfold bennettH0
  rw [hy]
  field_simp
  rw [hsn2]
  ring

/-- **(2.15.9)** (p. 368): under the hypotheses of `BousquetBound` (with `n ≥ 1`), for every
`t ≥ 0`, `Pⁿ(sup_F 𝔾ₙ f ≥ E sup_F 𝔾ₙ f + √(2tw) + bt/(3√n)) ≤ e^{−t}` (book: `b = 1`,
`w = w_n`). -/
theorem measure_iSup_ge_le_exp_neg (hB : BousquetBound P n) (hn : 0 < n)
    {F : Set (𝒳 → ℝ)} {b σ2 w : ℝ} (hF : F.Countable) (hFm : ∀ f ∈ F, Measurable f)
    (hL2 : ∀ f ∈ F, MemLp f 2 P) (hb : 0 < b) (hFb : ∀ f ∈ F, ∀ x, f x - ∫ z, f z ∂P ≤ b)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hint : Integrable (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y)
      (Measure.pi fun _ : Fin n => P)) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) +
          (√(2 * t * w) + b * t / (3 * √n)) ≤ ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤
      ENNReal.ofReal (exp (-t)) := by
  have hx : 0 ≤ √(2 * t * w) + b * t / (3 * √n) := by positivity
  refine (hB F b σ2 w _ hF hFm hL2 hb hFb hvar hint hw hwn hx).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  set s := b ^ 2 * t / (9 * n * w) with hs
  have hs0 : 0 ≤ s := by positivity
  -- `b x/(√n w) = 3 (√(2s) + s)`
  have hA : b * √(2 * t * w) / (√n * w) = 3 * √(2 * s) := by
    have h1 : 0 ≤ b * √(2 * t * w) / (√n * w) := by positivity
    have h2 : 0 ≤ 3 * √(2 * s) := by positivity
    refine (sq_eq_sq₀ h1 h2).1 ?_
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * t * w),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * s), hsn2, hs]
    field_simp
    ring
  have he : 1 + b * (√(2 * t * w) + b * t / (3 * √n)) / (√n * w) =
      1 + 3 * (√(2 * s) + s) := by
    rw [mul_add, add_div, hA, hs]
    field_simp
    rw [hsn2]
    ring
  rw [he]
  have h1 := nine_mul_bennettH1_le (by positivity : 0 ≤ √(2 * s) + s)
  rw [bennettH1_sqrt_add hs0] at h1
  have hc : 0 ≤ n * w / b ^ 2 := by positivity
  have h2 : -(n * w / b ^ 2) * bennettH (1 + 3 * (√(2 * s) + s)) ≤
      -(n * w / b ^ 2) * (9 * s) := by nlinarith
  refine h2.trans (le_of_eq ?_)
  rw [hs]
  field_simp

omit [IsProbabilityMeasure P] in
/-- `𝔾ₙ f ≤ √n b` when `f − Pf ≤ b`. -/
private theorem empProc_le_of_sub_le {f : 𝒳 → ℝ} {b : ℝ}
    (hf : ∀ x, f x - ∫ z, f z ∂P ≤ b) (y : Fin n → 𝒳) : empProc P f y ≤ √n * b := by
  unfold empProc
  have hs : ∑ i, (f (y i) - ∫ z, f z ∂P) ≤ n * b := by
    calc ∑ i, (f (y i) - ∫ z, f z ∂P) ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => hf _
      _ = n * b := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc (√n)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P) ≤ (√n)⁻¹ * (n * b) := by gcongr
    _ = √n * b := by rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

/-- `|𝔾ₙ f| ≤ √n · 2M` when `|f| ≤ M`. -/
private theorem abs_empProc_le_two_mul {f : 𝒳 → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M)
    (y : Fin n → 𝒳) : |empProc P f y| ≤ √n * (2 * M) := by
  have hI : |∫ z, f z ∂P| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := M)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  unfold empProc
  have hs : |∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ n * (2 * M) := by
    calc |∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ ∑ i, |f (y i) - ∫ z, f z ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 2 * M := Finset.sum_le_sum fun i _ =>
          (abs_sub _ _).trans (by linarith [hf (y i)])
      _ = n * (2 * M) := by simp
  rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc (√n)⁻¹ * |∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ (√n)⁻¹ * (n * (2 * M)) := by gcongr
    _ = √n * (2 * M) := by rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

omit [IsProbabilityMeasure P] in
private theorem measurable_empProc'' {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable fun y : Fin n → 𝒳 => empProc P f y := by
  unfold empProc
  have hsum : Measurable fun y : Fin n → 𝒳 => ∑ i, (f (y i) - ∫ z, f z ∂P) :=
    Finset.measurable_fun_sum _ fun i _ => (hf.comp (measurable_pi_apply i)).sub_const _
  exact hsum.const_mul (√(n : ℝ))⁻¹

private theorem integral_empProc' {f : 𝒳 → ℝ} (hf : Integrable f P) :
    ∫ y, empProc P f y ∂(Measure.pi fun _ : Fin n => P) = 0 := by
  have hmp := fun i : Fin n => measurePreserving_eval (fun _ : Fin n => P) i
  have hii : ∀ i : Fin n, Integrable (fun y : Fin n → 𝒳 => f (y i))
      (Measure.pi fun _ : Fin n => P) := fun i => (hmp i).integrable_comp_of_integrable hf
  have hgi : ∀ i : Fin n, ∫ y, f (y i) ∂(Measure.pi fun _ : Fin n => P) = ∫ x, f x ∂P :=
    fun i => by
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        (by rw [(hmp i).map_eq]; exact hf.aestronglyMeasurable), (hmp i).map_eq]
  unfold empProc
  rw [integral_const_mul, integral_finsetSum]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [integral_sub (hii i) (integrable_const _), hgi i, integral_const]
    simp
  · intro i _
    exact (hii i).sub (integrable_const _)

/-- **Lemma 2.15.10** (p. 368), from the Bousquet bound, in the form of the hypothesis
`TalagrandSimplifiedBound P n` of `EmpiricalProcess.Statistics.ModelSelection`: for every
countable class `F` of measurable functions with `‖f‖_∞ ≤ M` and `P f² ≤ δ²`, and every `t > 0`,
`Pⁿ(∃ f ∈ F: ½ 𝔾ₙ f > E sup_F 𝔾ₙ f + Mt/√n + δ√t) ≤ e^{−t}`. The book's one-line proof has a
gap (see the module docstring); the repaired argument is used. -/
theorem talagrand_simplified (hB : BousquetBound P n) (F : Set (𝒳 → ℝ)) (M σ t : ℝ)
    (hF : F.Countable) (hFm : ∀ f ∈ F, Measurable f) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (ht : 0 < t)
    (hFM : ∀ f ∈ F, ∀ x, |f x| ≤ M) (hF2 : ∀ f ∈ F, ∫ x, f x ^ 2 ∂P ≤ σ ^ 2) :
    (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ F, (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P))
          + M * t / √n + σ * √t < empProc P f y / 2} ≤ ENNReal.ofReal (exp (-t)) := by
  set μn := Measure.pi fun _ : Fin n => P
  set S : (Fin n → 𝒳) → ℝ := fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y with hSdef
  set m := ∫ y', S y' ∂μn with hmdef
  rcases F.eq_empty_or_nonempty with hFe | ⟨f₀, hf₀⟩
  · subst hFe
    have : {y : Fin n → 𝒳 | ∃ f ∈ (∅ : Set (𝒳 → ℝ)), m + M * t / √n + σ * √t <
        empProc P f y / 2} = ∅ := by
      ext y; simp
    rw [this, measure_empty]; exact bot_le
  have : Countable F := hF.to_subtype
  -- basic facts about the class
  have hint_f : ∀ f ∈ F, Integrable f P := fun f hf =>
    (integrable_const M).mono' (hFm f hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hFM f hf x)
  have hL2 : ∀ f ∈ F, MemLp f 2 P := fun f hf =>
    MemLp.of_bound (hFm f hf).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hFM f hf x)
  have hvar : ∀ f ∈ F, variance f P ≤ σ ^ 2 := fun f hf =>
    (variance_le_expectation_sq (hFm f hf).aestronglyMeasurable).trans (hF2 f hf)
  have hmean : ∀ f ∈ F, |∫ z, f z ∂P| ≤ min σ M := fun f hf => by
    refine le_min ?_ ?_
    · have h1 := variance_nonneg f P
      rw [variance_eq_sub (hL2 f hf)] at h1
      have h2 : (∫ z, f z ∂P) ^ 2 ≤ σ ^ 2 := by
        have := hF2 f hf
        have e : P[f ^ 2] = ∫ x, f x ^ 2 ∂P := rfl
        rw [e] at h1; linarith
      exact abs_le_of_sq_le_sq' h2 hσ |> fun h => abs_le.2 h
    · have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := M)
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hFM f hf x)
      rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  set b := M + min σ M with hbdef
  have hmin0 : 0 ≤ min σ M := le_min hσ hM
  have hb0 : 0 ≤ b := by positivity
  have hFb : ∀ f ∈ F, ∀ x, f x - ∫ z, f z ∂P ≤ b := fun f hf x => by
    have h1 := (abs_le.1 (hFM f hf x)).2
    have h2 := (abs_le.1 (hmean f hf)).1
    linarith
  have hGb : ∀ f ∈ F, ∀ y, empProc P f y ≤ √n * b := fun f hf y =>
    empProc_le_of_sub_le (hFb f hf) y
  -- the supremum is bounded, measurable and integrable, with nonnegative mean
  have habsG : ∀ f ∈ F, ∀ y : Fin n → 𝒳, |empProc P f y| ≤ √n * (2 * M) := fun f hf y =>
    abs_empProc_le_two_mul (hFM f hf) y
  have hbdd : ∀ y, BddAbove (range fun g : F => empProc P (g : 𝒳 → ℝ) y) := fun y =>
    ⟨√n * (2 * M), by rintro _ ⟨g, rfl⟩; exact (abs_le.1 (habsG g g.2 y)).2⟩
  have hle : ∀ y, empProc P f₀ y ≤ S y := fun y =>
    le_ciSup (f := fun g : F => empProc P (g : 𝒳 → ℝ) y) (hbdd y) ⟨f₀, hf₀⟩
  have hSm : Measurable S := Measurable.iSup fun g => measurable_empProc'' (hFm g g.2)
  have : Nonempty F := ⟨⟨f₀, hf₀⟩⟩
  have hSabs : ∀ y, |S y| ≤ √n * (2 * M) := fun y => abs_le.2
    ⟨(abs_le.1 (habsG f₀ hf₀ y)).1.trans (hle y),
      ciSup_le fun g => (abs_le.1 (habsG g g.2 y)).2⟩
  have hSint : Integrable S μn := (integrable_const (√n * (2 * M))).mono'
    hSm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hSabs y)
  have hm0 : 0 ≤ m := by
    have h := integral_mono ((measurable_empProc'' (hFm f₀ hf₀)).aestronglyMeasurable |>
      fun h => (integrable_const (√n * (2 * M))).mono' h
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; exact habsG f₀ hf₀ y)) hSint hle
    rwa [integral_empProc' (hint_f f₀ hf₀)] at h
  -- the event is contained in `{2m + 2Mt/√n + 2σ√t < S}`
  have hsub : {y | ∃ f ∈ F, m + M * t / √n + σ * √t < empProc P f y / 2} ⊆
      {y | 2 * m + 2 * (M * t / √n) + 2 * (σ * √t) < S y} := fun y ⟨f, hf, h⟩ => by
    have h1 : empProc P f y ≤ S y :=
      le_ciSup (f := fun g : F => empProc P (g : 𝒳 → ℝ) y) (hbdd y) ⟨f, hf⟩
    simp only [mem_ofPred_eq]; linarith
  have hsqt : 0 ≤ √t := Real.sqrt_nonneg t
  have hS_le : ∀ y, S y ≤ √n * b := fun y => ciSup_le fun g => hGb g g.2 y
  -- if `S ≤ 2m + 2Mt/√n + 2σ√t` everywhere, the event is empty
  have hempty_of : (∀ y, S y ≤ 2 * m + 2 * (M * t / √n) + 2 * (σ * √t)) →
      μn {y | ∃ f ∈ F, m + M * t / √n + σ * √t < empProc P f y / 2} ≤
        ENNReal.ofReal (exp (-t)) := fun h => by
    have he : {y | 2 * m + 2 * (M * t / √n) + 2 * (σ * √t) < S y} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact h y
    calc _ ≤ μn {y | 2 * m + 2 * (M * t / √n) + 2 * (σ * √t) < S y} := measure_mono hsub
      _ = 0 := by rw [he, measure_empty]
      _ ≤ _ := bot_le
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · -- `n = 0`
    refine hempty_of fun y => ?_
    have h := hS_le y
    subst hn0
    simp only [Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul, mul_zero] at h ⊢
    nlinarith [mul_nonneg hσ hsqt]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnr.le
  by_cases hlt : (n : ℝ) < 2 * t
  · -- `t > n/2`: the deterministic bound `𝔾ₙ f ≤ √n b` suffices
    refine hempty_of fun y => ?_
    have hS := hS_le y
    have h1 : √n * M ≤ 2 * (M * t / √n) := by
      rw [show 2 * (M * t / √n) = 2 * M * t / √n by ring, le_div_iff₀ hsn,
        mul_comm, ← mul_assoc, show √(n : ℝ) * √n = n by rw [← sq, hsn2]]
      nlinarith
    have h3 : √(n : ℝ) ≤ 2 * √t := by
      rw [show (2 : ℝ) * √t = √(4 * t) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : √n * min σ M ≤ 2 * (σ * √t) := by
      calc √n * min σ M ≤ √n * σ := by gcongr; exact min_le_left _ _
        _ ≤ 2 * √t * σ := by gcongr
        _ = 2 * (σ * √t) := by ring
    rw [hbdef] at hS
    nlinarith
  push Not at hlt
  -- case `M = 0`: then `𝔾ₙ f ≤ 0`
  rcases hM.eq_or_lt with hM0 | hMpos
  · refine hempty_of fun y => ?_
    have hS := hS_le y
    rw [hbdef, ← hM0, min_eq_right hσ, add_zero, mul_zero] at hS
    rw [← hM0]
    have : 0 ≤ σ * √t := mul_nonneg hσ hsqt
    simp only [zero_mul, zero_div, mul_zero, add_zero]
    linarith
  have hb : 0 < b := by positivity
  set wn := σ ^ 2 + 2 * b * (√n)⁻¹ * m with hwn
  have hwn0 : 0 ≤ wn := by positivity
  -- the common reduction: if `x ≤ m + 2Mt/√n + 2σ√t`, apply (2.15.9)
  have hred : ∀ w, 0 < w → wn ≤ w →
      √(2 * t * w) + b * t / (3 * √n) ≤ m + 2 * (M * t / √n) + 2 * (σ * √t) →
      μn {y | ∃ f ∈ F, m + M * t / √n + σ * √t < empProc P f y / 2} ≤
        ENNReal.ofReal (exp (-t)) := fun w hw hww hx => by
    refine (measure_mono hsub).trans (le_trans (measure_mono fun y hy => ?_)
      (measure_iSup_ge_le_exp_neg hB hn hF hFm hL2 hb hFb hvar hSint hw hww ht.le))
    simp only [mem_ofPred_eq] at hy ⊢
    change m + _ ≤ S y
    linarith
  rcases hwn0.eq_or_lt with hw0 | hwpos
  · -- degenerate case `w_n = 0`: `σ = 0`, `m = 0`, `b = M`
    have hw0' : σ ^ 2 + 2 * b * (√n)⁻¹ * m = 0 := by rw [← hwn]; exact hw0.symm
    have h2pos : 0 ≤ 2 * b * (√n)⁻¹ * m := by positivity
    have hσ0 : σ = 0 := by
      have : σ ^ 2 = 0 := by linarith [sq_nonneg σ]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hm00 : m = 0 := by
      have h2 : 2 * b * (√n)⁻¹ * m = 0 := by rw [hσ0] at hw0'; linarith
      have : 2 * b * (√n)⁻¹ ≠ 0 := by positivity
      exact (mul_eq_zero.1 h2).resolve_left this
    have hbM : b = M := by rw [hbdef, hσ0, min_eq_left hM]; ring
    refine hred (M ^ 2 * t / (2 * n)) (by positivity) (by rw [← hw0]; positivity) ?_
    have hsq : √(2 * t * (M ^ 2 * t / (2 * n))) = M * t / √n := by
      rw [show 2 * t * (M ^ 2 * t / (2 * n)) = (M * t / √n) ^ 2 by
        rw [div_pow, hsn2]; field_simp]
      exact Real.sqrt_sq (by positivity)
    rw [hsq, hbM, hm00, hσ0]
    have : 0 ≤ M * t / √n := by positivity
    have e : M * t / (3 * √n) = (M * t / √n) / 3 := by field_simp
    rw [e]; linarith
  · refine hred wn hwpos le_rfl ?_
    -- `√(2t w_n) ≤ √2 σ √t + bt/√n + m`
    set s := t / √n with hs
    have hs0 : 0 ≤ s := by positivity
    have hq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hq0 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
    have ht2 : √t ^ 2 = t := Real.sq_sqrt ht.le
    have hsqrt : √(2 * t * wn) ≤ √2 * σ * √t + (b * s + m) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have e : 2 * t * wn = 2 * t * σ ^ 2 + 4 * (b * s) * m := by
        rw [hwn, hs]; field_simp; ring
      rw [e]
      have hA2 : (√2 * σ * √t) ^ 2 = 2 * t * σ ^ 2 := by
        rw [mul_pow, mul_pow, hq2, ht2]; ring
      have hAB : 0 ≤ (√2 * σ * √t) * (b * s + m) :=
        mul_nonneg (mul_nonneg (mul_nonneg hq0 hσ) hsqt) (add_nonneg (mul_nonneg hb0 hs0) hm0)
      nlinarith [sq_nonneg (b * s - m)]
    -- `s √2 ≤ √t` since `t ≤ n/2`
    have hs2 : s * √2 ≤ √t := by
      have h1 : (s * √2) ^ 2 ≤ √t ^ 2 := by
        rw [mul_pow, hq2, ht2, hs, div_pow, hsn2]
        rw [div_mul_eq_mul_div, div_le_iff₀ hnr]
        nlinarith
      exact pow_le_pow_left₀ (by positivity) h1 |> fun _ =>
        (pow_le_pow_iff_left₀ (by positivity) hsqt (by norm_num)).1 h1
    have hq43 : 4 / 3 ≤ √(2 : ℝ) := by nlinarith
    have hq32 : √(2 : ℝ) ≤ 3 / 2 := by nlinarith
    have e1 : b * t / (3 * √n) = b * s / 3 := by rw [hs]; field_simp
    have e2 : M * t / √n = M * s := by rw [hs]; field_simp
    rw [e1, e2]
    have hmM : min σ M ≤ M := min_le_right _ _
    have hmσ : min σ M ≤ σ := min_le_left _ _
    -- `(2/3) min(σ,M) s ≤ (2 − √2) σ √t`
    have hkey : 2 / 3 * (min σ M * s) ≤ (2 - √2) * (σ * √t) := by
      have h1 : min σ M * s ≤ σ * s := by gcongr
      have h2 : 2 / 3 * s ≤ (2 - √2) * √t := by
        have h3 := mul_le_mul_of_nonneg_left hs2 (by linarith : (0 : ℝ) ≤ 2 - √2)
        have h4 : (2 - √2) * (s * √2) = (2 * √2 - 2) * s := by
          have : (2 - √2) * (s * √2) = 2 * √2 * s - √2 ^ 2 * s := by ring
          rw [this, hq2]; ring
        have h5 : 2 / 3 * s ≤ (2 * √2 - 2) * s := by nlinarith
        linarith
      have h6 := mul_le_mul_of_nonneg_left h2 hσ
      have h7 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have e3 : σ * ((2 - √2) * √t) = (2 - √2) * (σ * √t) := by ring
      have e4 : σ * (2 / 3 * s) = 2 / 3 * (σ * s) := by ring
      linarith
    have hmMs : min σ M * s ≤ M * s := by gcongr
    rw [hbdef] at hsqrt ⊢
    have e5 : (2 - √2) * (σ * √t) = 2 * (σ * √t) - √2 * σ * √t := by ring
    have e6 : (M + min σ M) * s / 3 = M * s / 3 + min σ M * s / 3 := by ring
    have e7 : (M + min σ M) * s = M * s + min σ M * s := by ring
    rw [e7] at hsqrt
    rw [e6]
    linarith

end Consequences

end EmpiricalProcess.Talagrand
