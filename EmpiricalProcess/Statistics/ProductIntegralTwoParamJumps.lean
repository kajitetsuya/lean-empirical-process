/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegralTwoParam

/-!
# The two-parameter product integral through jumps and continuous part

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5 "The Product Integral", p. 538: for `A` of bounded variation with continuous part
`A^c` and jumps `ΔA`,
`φ(A)(s, t] = ∏_{s < u ≤ t} (1 + ΔA(u)) · exp(A^c(t) − A^c(s))`.

## Main declarations

* `cutLeft_eq_add_jumpSum`: the integrator cut at `s` is `A^c(s ∨ ·) − A^c(s)` plus the jump sum
  of the jumps in `(s, ∞)`.
* `prodIntFrom_eq_exp_mul_tprod`: the formula for every `A` of bounded variation and `s ≤ t`,
  as an unconditional product over the countable jump set; `prodIntFrom_eq_exp_mul_tprod_max`
  for all `s`, `t`.
* `hasProd_prodIntFrom`: convergence of the infinite product (`HasProd`).
* `prodIntFrom_eq_exp_mul_tprod_of_rightCts`: the book's form for right-continuous `A`,
  with `ΔA(u) = A(u) − A(u−)` and `A^c = A − A^d`.
* `prodIntFrom_eq_exp_mul_tprod_of_add_jumpSum`: the formula for a given decomposition
  `A = C + Σ_{u ≤ ·} d(u)`; its special cases `prodIntFrom_eq_exp_of_continuous`
  (`φ(A)(s, t] = exp(A(t) − A(s))` for continuous `A`) and `prodIntFrom_eq_tprod_of_jumpSum`
  (pure-jump `A`).

## Deviations and generality

* `A` is any function of bounded variation on `ℝ` (the book: `A ∈ D(0, b]`), not necessarily
  right-continuous; the jumps are `ΔA(u) = A(u+) − A(u−)` and `A^c(t) = A(t+) − Σ_{u ≤ t} ΔA(u)`
  (`jumpSize`, `contPart`). Only the right limits of `A` enter.
* `φ(A)(s, t]` is the solution of the Volterra equation on `(s, ∞)` (`prodIntFrom`), which needs
  no invertibility of `φ(A)(s)`; the formula holds even when some factor `1 + ΔA(u)` with
  `u ≤ s` vanishes, so that the ratio `φ(A)(t)/φ(A)(s)` is undefined (see the examples).
* The product over the jumps in `(s, t]` is an unconditional infinite product (`tprod`, with
  factors `1` off the countable jump set), which converges (`hasProd_prodIntFrom`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function

section TwoParameterFormula

variable {A : LInf ℝ}

private theorem abs_indicator_le_abs' (E : Set ℝ) (d : ℝ → ℝ) (s : ℝ) :
    |E.indicator d s| ≤ |d s| := by
  by_cases h : s ∈ E <;> simp [h]

private theorem summable_indicator_of_abs (E : Set ℝ) {d : ℝ → ℝ}
    (hd : Summable fun s => |d s|) : Summable fun s => |E.indicator d s| :=
  hd.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_indicator_le_abs' E d)

private theorem summable_of_abs' {g : ℝ → ℝ} (hg : Summable fun s => |g s|) : Summable g :=
  hg.of_norm_bounded fun s => by rw [Real.norm_eq_abs]

/-- The jump sum of the jumps in `(s, ∞)`:
`Σ_{u ≤ t} 1{u > s} d(u) = Σ_{u ≤ t} d(u) − Σ_{u ≤ s} d(u)` for `s ≤ t`. -/
theorem jumpSum_indicator_Ioi {d : ℝ → ℝ} (hd : Summable fun s => |d s|) {s t : ℝ}
    (hst : s ≤ t) : jumpSum ((Ioi s).indicator d) t = jumpSum d t - jumpSum d s := by
  have h1 : Summable ((Iic t).indicator d) :=
    summable_of_abs' (summable_indicator_of_abs _ hd)
  have h2 : Summable ((Iic s).indicator d) :=
    summable_of_abs' (summable_indicator_of_abs _ hd)
  rw [jumpSum, jumpSum, jumpSum, ← h1.tsum_sub h2]
  refine tsum_congr fun u => ?_
  by_cases hu : u ≤ s
  · have hut : u ≤ t := hu.trans hst
    simp [indicator, hu, hut, not_lt.2 hu]
  · rw [not_le] at hu
    by_cases hut : u ≤ t
    · simp [indicator, hut, hu, not_le.2 hu]
    · simp [indicator, hut, not_le.2 hu]

/-- The jump sum of the jumps in `(s, ∞)` vanishes on `(−∞, s]`. -/
theorem jumpSum_indicator_Ioi_of_le (d : ℝ → ℝ) {s t : ℝ} (hts : t ≤ s) :
    jumpSum ((Ioi s).indicator d) t = 0 := by
  rw [jumpSum]
  refine (tsum_congr fun u => ?_).trans tsum_zero
  by_cases hu : u ≤ t
  · have : u ∉ Ioi s := not_lt.2 (hu.trans hts)
    simp [indicator_of_mem (show u ∈ Iic t from hu), indicator_of_notMem this]
  · simp [indicator_of_notMem (show u ∉ Iic t from hu)]

/-- **The cut integrator through the decomposition of `A`**: for `A` of bounded variation,
`∫_{(s, u]} dA = (A^c(s ∨ u) − A^c(s)) + Σ_{v ≤ u} 1{v > s} ΔA(v)`. -/
theorem cutLeft_eq_add_jumpSum (hA : BoundedVariationOn (⇑A) univ) (s u : ℝ) :
    cutLeft A s u = (contPart (⇑A) (max s u) - contPart (⇑A) s) +
      jumpSum ((Ioi s).indicator (jumpSize ⇑A)) u := by
  have := isFiniteMeasure_variation hA
  rw [cutLeft_apply hA, VectorMeasure.restrict_apply _ measurableSet_Ioi measurableSet_Iic]
  rcases le_or_gt u s with hus | hsu
  · have e : Iic u ∩ Ioi s = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2]
    rw [e, VectorMeasure.empty, max_eq_left hus, sub_self, zero_add,
      jumpSum_indicator_Ioi_of_le _ hus]
  · have e : Iic u ∩ Ioi s = Ioc s u := by rw [inter_comm, Ioi_inter_Iic]
    rw [e, hA.vectorMeasure_Ioc hsu.le, max_eq_right hsu.le,
      jumpSum_indicator_Ioi (summable_abs_jumpSize hA) hsu.le,
      rightLim_eq_contPart_add_jumpPart u, rightLim_eq_contPart_add_jumpPart s, jumpPart]
    ring

private theorem ite_indicator_eq (Δ : ℝ → ℝ) (s t u : ℝ) :
    (if u ≤ t then 1 + (Ioi s).indicator Δ u else 1) =
      if s < u ∧ u ≤ t then 1 + Δ u else 1 := by
  by_cases hut : u ≤ t
  · by_cases hsu : s < u
    · simp [hut, hsu]
    · simp [hut, hsu]
  · simp [hut]

/-- **The two-parameter product-integral formula, all `s`, `t`** (p. 538): for `A` of bounded
variation, `φ(A)(s, t] = exp(A^c(s ∨ t) − A^c(s)) ∏_{s < u ≤ t} (1 + ΔA(u))`. -/
theorem prodIntFrom_eq_exp_mul_tprod_max (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    prodIntFrom A s t = Real.exp (contPart (⇑A) (max s t) - contPart (⇑A) s) *
      ∏' u, (if s < u ∧ u ≤ t then 1 + jumpSize (⇑A) u else 1) := by
  have hAcc : Continuous (contPart ⇑A) := continuous_contPart hA
  have hAcbv : BoundedVariationOn (contPart ⇑A) univ := boundedVariationOn_contPart hA
  have hCc : Continuous fun u => contPart (⇑A) (max s u) - contPart (⇑A) s :=
    (hAcc.comp (continuous_const.max continuous_id)).sub continuous_const
  have hCbv : BoundedVariationOn (fun u => contPart (⇑A) (max s u) - contPart (⇑A) s) univ := by
    have hle : eVariationOn (contPart (⇑A) ∘ fun u => max s u) univ ≤
        eVariationOn (contPart ⇑A) univ :=
      eVariationOn.comp_le_of_monotoneOn (contPart ⇑A) (fun u => max s u)
        (fun a _ b _ hab => max_le_max le_rfl hab) (mapsTo_univ _ _)
    have h1 : BoundedVariationOn (contPart (⇑A) ∘ fun u => max s u) univ :=
      ne_top_of_le_ne_top hAcbv hle
    exact boundedVariationOn_sub h1 (boundedVariationOn_const _)
  have hd := summable_indicator_of_abs (Ioi s) (summable_abs_jumpSize hA)
  have hL : limUnder atBot (fun u => contPart (⇑A) (max s u) - contPart (⇑A) s) = 0 := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_le_atBot s] with u hu
    rw [max_eq_left hu, sub_self]
  have h := prodInt_eq_exp_mul_tprod_of_add_jumpSum hCbv hCc hd (cutLeft_eq_add_jumpSum hA s) t
  rw [hL, sub_zero] at h
  rw [prodIntFrom, h]
  congr 1
  exact tprod_congr fun u => ite_indicator_eq _ s t u

/-- **The two-parameter product-integral formula** (van der Vaart and Wellner (2023),
§3.10.5.5, p. 538): for every `A` of bounded variation on `ℝ` and `s ≤ t`,
`φ(A)(s, t] = exp(A^c(t) − A^c(s)) ∏_{s < u ≤ t} (1 + ΔA(u))`, with `ΔA(u) = A(u+) − A(u−)`,
`A^c(t) = A(t+) − Σ_{u ≤ t} ΔA(u)` and the infinite product over the countable jump set
(factors `1` elsewhere). The book takes `A ∈ D(0, b]` and defines `φ(A)(s, t]` as
`φ(A)(t)/φ(A)(s)`; here `φ(A)(s, t]` is the solution of the Volterra equation on `(s, ∞)`,
which agrees with the book's ratio whenever `φ(A)(s) ≠ 0` (`prodInt_eq_mul_prodIntFrom`,
`prodIntFrom_eq_div`). -/
theorem prodIntFrom_eq_exp_mul_tprod (hA : BoundedVariationOn (⇑A) univ) {s t : ℝ}
    (hst : s ≤ t) :
    prodIntFrom A s t = Real.exp (contPart (⇑A) t - contPart (⇑A) s) *
      ∏' u, (if s < u ∧ u ≤ t then 1 + jumpSize (⇑A) u else 1) := by
  rw [prodIntFrom_eq_exp_mul_tprod_max hA, max_eq_right hst]

/-- **Convergence of the product over the jumps in `(s, t]`**: for `A` of bounded variation,
`∏_{s < u ≤ t} (1 + ΔA(u)) = φ(A)(s, t] / exp(A^c(s ∨ t) − A^c(s))` as an unconditionally
convergent product. -/
theorem hasProd_prodIntFrom (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    HasProd (fun u => if s < u ∧ u ≤ t then 1 + jumpSize (⇑A) u else 1)
      (prodIntFrom A s t / Real.exp (contPart (⇑A) (max s t) - contPart (⇑A) s)) := by
  have h := hasProd_prodInt (boundedVariationOn_cutLeft hA s) t
  have hm : Multipliable fun u => if s < u ∧ u ≤ t then 1 + jumpSize (⇑A) u else 1 := by
    have h' := h.multipliable
    -- the factors of the cut integrator are those of `A` in `(s, t]`
    have hcut := boundedVariationOn_cutLeft hA s
    have hd := summable_indicator_of_abs (Ioi s) (summable_abs_jumpSize hA)
    set Ac := contPart ⇑A
    have hAcc : Continuous Ac := continuous_contPart hA
    have hCc : Continuous fun u => Ac (max s u) - Ac s :=
      (hAcc.comp (continuous_const.max continuous_id)).sub continuous_const
    have hf : ⇑(cutLeft A s) = (fun u => Ac (max s u) - Ac s) +
        jumpSum ((Ioi s).indicator (jumpSize ⇑A)) :=
      funext fun u => by rw [Pi.add_apply]; exact cutLeft_eq_add_jumpSum hA s u
    rw [hf, jumpSize_add_jumpSum hCc hd] at h'
    simpa only [ite_indicator_eq] using h'
  have hE : Real.exp (contPart (⇑A) (max s t) - contPart (⇑A) s) ≠ 0 := (Real.exp_pos _).ne'
  convert hm.hasProd using 1
  rw [prodIntFrom_eq_exp_mul_tprod_max hA, mul_div_cancel_left₀ _ hE]

/-- **The book's form for right-continuous integrators** (p. 538): for `A` right-continuous and of
bounded variation and `s ≤ t`,
`φ(A)(s, t] = exp(A^c(t) − A^c(s)) ∏_{s < u ≤ t} (1 + A(u) − A(u−))`, with
`A^c = A − A^d`, `A^d(t) = Σ_{u ≤ t} (A(u) − A(u−))`. -/
theorem prodIntFrom_eq_exp_mul_tprod_of_rightCts (hA : BoundedVariationOn (⇑A) univ)
    (hAr : ∀ t, ContinuousWithinAt (⇑A) (Ici t) t) {s t : ℝ} (hst : s ≤ t) :
    prodIntFrom A s t = Real.exp ((A t - jumpPart (⇑A) t) - (A s - jumpPart (⇑A) s)) *
      ∏' u, (if s < u ∧ u ≤ t then 1 + (A u - leftLim (⇑A) u) else 1) := by
  rw [prodIntFrom_eq_exp_mul_tprod hA hst, contPart_eq_sub_jumpPart hAr,
    contPart_eq_sub_jumpPart hAr]
  simp only [jumpSize_eq_sub_leftLim hAr]

/-- **The formula for a given decomposition**: if `A = C + Σ_{u ≤ ·} d(u)` with `C` continuous
and of bounded variation and `Σ_u |d(u)| < ∞`, then for `s ≤ t`
`φ(A)(s, t] = exp(C(t) − C(s)) ∏_{s < u ≤ t} (1 + d(u))`. -/
theorem prodIntFrom_eq_exp_mul_tprod_of_add_jumpSum {C d : ℝ → ℝ}
    (hCbv : BoundedVariationOn C univ) (hC : Continuous C) (hd : Summable fun s => |d s|)
    (hA : ∀ u, A u = C u + jumpSum d u) {s t : ℝ} (hst : s ≤ t) :
    prodIntFrom A s t = Real.exp (C t - C s) *
      ∏' u, (if s < u ∧ u ≤ t then 1 + d u else 1) := by
  have hAf : ⇑A = C + jumpSum d := funext fun u => by rw [hA, Pi.add_apply]
  have hAbv : BoundedVariationOn (⇑A) univ := by
    rw [hAf]; exact boundedVariationOn_add hCbv (boundedVariationOn_jumpSum hd)
  rw [prodIntFrom_eq_exp_mul_tprod hAbv hst, hAf, contPart_add_jumpSum hC hd,
    jumpSize_add_jumpSum hC hd]

/-- **Continuous integrators**: for `A` continuous and of bounded variation and `s ≤ t`,
`φ(A)(s, t] = exp(A(t) − A(s))`. -/
theorem prodIntFrom_eq_exp_of_continuous (hA : BoundedVariationOn (⇑A) univ)
    (hAc : Continuous ⇑A) {s t : ℝ} (hst : s ≤ t) :
    prodIntFrom A s t = Real.exp (A t - A s) := by
  have h0 : Summable fun _ : ℝ => |(0 : ℝ)| := by simp
  rw [prodIntFrom_eq_exp_mul_tprod_of_add_jumpSum (C := ⇑A) (d := 0) hA hAc h0 (fun u => by
    simp [jumpSum]) hst]
  simp

/-- **Pure-jump integrators**: if `A(u) = c + Σ_{v ≤ u} d(v)` with `Σ_v |d(v)| < ∞`, then for
`s ≤ t`, `φ(A)(s, t] = ∏_{s < u ≤ t} (1 + d(u))`. -/
theorem prodIntFrom_eq_tprod_of_jumpSum {d : ℝ → ℝ} (hd : Summable fun s => |d s|) {c : ℝ}
    (hA : ∀ u, A u = c + jumpSum d u) {s t : ℝ} (hst : s ≤ t) :
    prodIntFrom A s t = ∏' u, (if s < u ∧ u ≤ t then 1 + d u else 1) := by
  rw [prodIntFrom_eq_exp_mul_tprod_of_add_jumpSum (C := fun _ => c) (boundedVariationOn_const c)
    continuous_const hd hA hst, sub_self, Real.exp_zero, one_mul]

end TwoParameterFormula

/-! ### Non-vacuity -/

section NonVacuity

/-- The jump `−1` at `1/2`. -/
private noncomputable def exd (u : ℝ) : ℝ := if u = 1 / 2 then -1 else 0

private theorem exd_summable : Summable fun s => |exd s| :=
  summable_of_ne_finset_zero (s := {1 / 2}) fun b hb => by
    have : b ≠ 2⁻¹ := by simpa using hb
    simp [exd, this]

/-- The integrator `A(u) = (0 ∨ u ∧ 1) − 1{u ≥ 1/2}`: continuous part `0 ∨ u ∧ 1` and a jump of
size `−1` at `1/2`, so that `φ(A)(s, t] = 0` whenever `s < 1/2 ≤ t`. -/
private noncomputable def exA : LInf ℝ :=
  linfOfFun fun u => max 0 (min u 1) + jumpSum exd u

private theorem exA_apply (u : ℝ) : exA u = max 0 (min u 1) + jumpSum exd u := by
  refine linfOfFun_apply (M := 1 + ∑' s, |exd s|) (fun v => ?_) u
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_jumpSum_le exd_summable v))
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_right _ _)

private theorem exC_cont : Continuous fun u : ℝ => max 0 (min u 1) :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem exC_bv : BoundedVariationOn (fun u : ℝ => max 0 (min u 1)) univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_univ_le_of_monotone (c := 0) (d := 1)
    (fun _ _ hxy => max_le_max le_rfl (min_le_min_right 1 hxy)) (fun _ => le_max_left _ _)
    (fun _ => max_le zero_le_one (min_le_right _ _)))

/-- Across the jump of size `−1`: `φ(A)(0, 1] = 0`. -/
example : prodIntFrom exA 0 1 = 0 := by
  rw [prodIntFrom_eq_exp_mul_tprod_of_add_jumpSum exC_bv exC_cont exd_summable exA_apply
    zero_le_one]
  have e : (fun u : ℝ => if 0 < u ∧ u ≤ 1 then 1 + exd u else 1) =
      fun u => if u = 1 / 2 then 0 else 1 := by
    funext u
    by_cases hu : u = 1 / 2
    · subst hu; norm_num [exd]
    · have hu' : u ≠ 2⁻¹ := by rw [← one_div]; exact hu
      simp [exd, hu']
  rw [e, tprod_ite_eq, mul_zero]

/-- After the jump the two-parameter product integral is nonzero, although every product
integral over an interval containing `1/2` vanishes (so the ratio form `φ(A)(1)/φ(A)(3/4)` of
`φ(A)(3/4, 1]` is `0/0` when `A` has no mass below `0`, not proved here):
`φ(A)(3/4, 1] = exp(1/4)`. -/
example : prodIntFrom exA (3 / 4) 1 = Real.exp (1 / 4) := by
  rw [prodIntFrom_eq_exp_mul_tprod_of_add_jumpSum exC_bv exC_cont exd_summable exA_apply
    (by norm_num)]
  have e : (fun u : ℝ => if 3 / 4 < u ∧ u ≤ 1 then 1 + exd u else 1) = fun _ => 1 := by
    funext u
    by_cases hu : u = 1 / 2
    · subst hu; norm_num
    · have hu' : u ≠ 2⁻¹ := by rw [← one_div]; exact hu
      simp [exd, hu']
  rw [e, tprod_one, mul_one]
  norm_num

end NonVacuity

end EmpiricalProcess
