/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Signed
import EmpiricalProcess.Weak.OuterConvergence

/-!
# Outer almost sure convergence through covers (Problem 1.10.1 (i))

van der Vaart and Wellner (2023), Problem 1.10.1 (i) (p. 63): for real-valued maps `Xₙ` and a
Borel measurable `X` on one probability space, `Xₙ →as* X` if and only if `Xₙ* →as X` and
`Xₙ_* →as X`, with `Xₙ*` and `Xₙ_*` the minimal measurable majorant and the maximal measurable
minorant (extended-real valued). The proof is the book's hint:
`|Xₙ − X|* = (Xₙ* − X) ∨ (X − Xₙ_*)` almost surely (Lemma 1.2.2).

## Main declarations

* `max_neg_add_lt_coe_iff`: `(a − x) ∨ (x − b) < r` iff `a < x + r` and `x − r < b`, for
  `a, b ∈ [−∞, ∞]` and real `x`, `r`.
* `tendsto_zero_iff_of_coe_eq_max_neg_add`: a sequence `cₙ ∈ [0, ∞]` with
  `cₙ = (aₙ − x) ∨ (x − bₙ)` and
  `bₙ ≤ aₙ` tends to `0` iff `aₙ → x` and `bₙ → x`.
* `measurableCover_edist_ae_eq_max`: `|Xₙ − X|* = (Xₙ* − X) ∨ (X − Xₙ_*)` almost surely.
* `tendstoOuterAS_iff_tendsto_erealCover_and_erealMinorant`: **Problem 1.10.1 (i)**.

## See also

Problem 1.10.1 (ii) (`Xₙ ⇝ X` iff `Xₙ* ⇝ X` and `Xₙ_* ⇝ X`, for `Xₙ` on possibly different
spaces) is `weakConv_iff_weakConv_erealCover_and_erealMinorant` in `Weak.WeakConvCovers`, for
nets along arbitrary filters.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- `(a − x) ∨ (x − b) < r` iff `a < x + r` and `x − r < b`, for extended reals `a, b` and reals
`x, r` (written `(−x) + a` and `x + (−b)`). -/
theorem max_neg_add_lt_coe_iff {x r : ℝ} {a b : EReal} :
    max (((-x : ℝ) : EReal) + a) ((x : EReal) + -b) < (r : EReal) ↔
      a < ((x + r : ℝ) : EReal) ∧ ((x - r : ℝ) : EReal) < b := by
  induction a using EReal.rec <;> induction b using EReal.rec
  all_goals simp only [EReal.add_bot, EReal.add_top_of_ne_bot, EReal.neg_bot, EReal.neg_top,
    EReal.bot_lt_coe, EReal.coe_lt_top, EReal.coe_ne_bot, ne_eq, not_false_eq_true,
    max_eq_left, max_eq_right, bot_le, le_top, not_lt_bot, not_top_lt, true_and, and_true,
    and_false, false_and, max_lt_iff, ← EReal.coe_neg, ← EReal.coe_add]
  all_goals norm_cast
  all_goals constructor <;> intro h <;> (try constructor) <;> (try obtain ⟨h1, h2⟩ := h) <;>
    linarith

/-- A sequence `cₙ ∈ [0, ∞]` with `cₙ = (aₙ − x) ∨ (x − bₙ)` and `bₙ ≤ aₙ` (`aₙ, bₙ ∈ [−∞, ∞]`,
`x` real) tends to `0` iff `aₙ → x` and `bₙ → x`. -/
theorem tendsto_zero_iff_of_coe_eq_max_neg_add {x : ℝ} {a b : ℕ → EReal} {c : ℕ → ℝ≥0∞}
    (hc : ∀ n, (c n : EReal) = max (((-x : ℝ) : EReal) + a n) ((x : EReal) + -b n))
    (hba : ∀ n, b n ≤ a n) :
    Tendsto c atTop (𝓝 0) ↔
      Tendsto a atTop (𝓝 (x : EReal)) ∧ Tendsto b atTop (𝓝 (x : EReal)) := by
  have hlt : ∀ n (r : ℝ), 0 < r → (c n < ENNReal.ofReal r ↔
      a n < ((x + r : ℝ) : EReal) ∧ ((x - r : ℝ) : EReal) < b n) := by
    intro n r hr
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr.le,
      hc n]
    exact max_neg_add_lt_coe_iff
  constructor
  · intro h
    have hev : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
        a n < ((x + r : ℝ) : EReal) ∧ ((x - r : ℝ) : EReal) < b n := fun r hr =>
      ((tendsto_order.1 h).2 _ (ENNReal.ofReal_pos.2 hr)).mono fun n hn => (hlt n r hr).1 hn
    have hup : ∀ e : EReal, (x : EReal) < e → ∀ᶠ n in atTop, a n < e ∧ b n < e := by
      intro e he
      obtain ⟨y, hxy, hye⟩ := EReal.lt_iff_exists_real_btwn.1 he
      have hr : 0 < y - x := sub_pos.2 (EReal.coe_lt_coe_iff.1 hxy)
      filter_upwards [hev _ hr] with n hn
      have h1 := hn.1
      rw [show x + (y - x) = y by ring] at h1
      exact ⟨h1.trans hye, ((hba n).trans_lt h1).trans hye⟩
    have hlow : ∀ e : EReal, e < (x : EReal) → ∀ᶠ n in atTop, e < a n ∧ e < b n := by
      intro e he
      obtain ⟨y, hey, hyx⟩ := EReal.lt_iff_exists_real_btwn.1 he
      have hr : 0 < x - y := sub_pos.2 (EReal.coe_lt_coe_iff.1 hyx)
      filter_upwards [hev _ hr] with n hn
      have h1 := hn.2
      rw [show x - (x - y) = y by ring] at h1
      exact ⟨hey.trans (h1.trans_le (hba n)), hey.trans h1⟩
    exact ⟨tendsto_order.2 ⟨fun e he => (hlow e he).mono fun n hn => hn.1,
        fun e he => (hup e he).mono fun n hn => hn.1⟩,
      tendsto_order.2 ⟨fun e he => (hlow e he).mono fun n hn => hn.2,
        fun e he => (hup e he).mono fun n hn => hn.2⟩⟩
  · rintro ⟨ha, hb⟩
    refine tendsto_order.2 ⟨fun e he => absurd he (not_lt_zero), fun ε hε => ?_⟩
    obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
    have hx1 : (x : EReal) < ((x + r : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    have hx2 : ((x - r : ℝ) : EReal) < x := EReal.coe_lt_coe_iff.2 (by linarith)
    filter_upwards [(tendsto_order.1 ha).2 _ hx1, (tendsto_order.1 hb).1 _ hx2] with n h1 h2
    exact ((hlt n r hr).2 ⟨h1, h2⟩).trans hrε

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- `|Xₙ − X|* = (Xₙ* − X) ∨ (X − Xₙ_*)` almost surely, for real-valued `Xₙ` and a measurable
real-valued `X` (Lemma 1.2.2 (i), (vii), p. 7; the hint to Problem 1.10.1 (i)). Here
`|Xₙ − X|*` is the `[0, ∞]`-valued cover of `edist (Xₙ ·) (X ·)`. -/
theorem measurableCover_edist_ae_eq_max {Y : Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) :
    ∀ᵐ ω ∂μ, (measurableCover μ (fun ω => edist (Y ω) (X₀ ω)) ω : EReal) =
      max (((-X₀ ω : ℝ) : EReal) + erealCover μ (fun ω => (Y ω : EReal)) ω)
        ((X₀ ω : EReal) + -erealMinorant μ (fun ω => (Y ω : EReal)) ω) := by
  set T : Ω → EReal := fun ω => ((Y ω - X₀ ω : ℝ) : EReal) with hTdef
  have hedist : (fun ω => ((edist (Y ω) (X₀ ω) : ℝ≥0∞) : EReal)) =
      fun ω => max (T ω) (-T ω) := by
    funext ω
    rw [edist_dist, Real.dist_eq, EReal.coe_ennreal_ofReal, max_eq_left (abs_nonneg _),
      abs_eq_max_neg, EReal.coe_strictMono.monotone.map_max, EReal.coe_neg]
  have hT : T = fun ω => ((-X₀ ω : ℝ) : EReal) + (Y ω : EReal) := by
    funext ω
    show ((Y ω - X₀ ω : ℝ) : EReal) = _
    rw [← EReal.coe_add]
    congr 1
    ring
  have hnT : (fun ω => -T ω) = fun ω => (X₀ ω : EReal) + -(Y ω : EReal) := by
    funext ω
    show -((Y ω - X₀ ω : ℝ) : EReal) = _
    rw [← EReal.coe_neg, ← EReal.coe_neg (Y ω), ← EReal.coe_add]
    congr 1
    ring
  have h1 := erealCover_coe_ae_eq (μ := μ) (fun ω => edist (Y ω) (X₀ ω))
  have h2 := erealCover_abs_ae_eq_sup_neg (μ := μ) T
  have h3 := erealCover_add_ae_eq_of_measurable (μ := μ) (S := fun ω => -X₀ ω) hX₀.neg
    (fun ω => (Y ω : EReal))
  have h4 := erealCover_add_ae_eq_of_measurable (μ := μ) (S := X₀) hX₀
    (fun ω => -(Y ω : EReal))
  filter_upwards [h1, h2, h3, h4] with ω e1 e2 e3 e4
  rw [← e1, hedist, e2, hnT, e4, hT, e3]
  simp only [erealMinorant, neg_neg]

/-- **Problem 1.10.1 (i)** (p. 63): for real-valued maps `Xₙ` and a Borel measurable `X` on one
probability space, `Xₙ →as* X` if and only if `Xₙ* → X` and `Xₙ_* → X` almost surely, where
`Xₙ* = erealCover` and `Xₙ_* = erealMinorant` are the (`[−∞, ∞]`-valued) minimal measurable
majorant and maximal measurable minorant. -/
theorem tendstoOuterAS_iff_tendsto_erealCover_and_erealMinorant {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX₀ : Measurable X₀) :
    TendstoOuterAS μ X atTop X₀ ↔
      (∀ᵐ ω ∂μ, Tendsto (fun n => erealCover μ (fun ω => (X n ω : EReal)) ω) atTop
        (𝓝 (X₀ ω : EReal))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => erealMinorant μ (fun ω => (X n ω : EReal)) ω) atTop
        (𝓝 (X₀ ω : EReal))) := by
  rw [tendstoOuterAS_iff_ae_tendsto]
  have hall := ae_all_iff.2 fun n => measurableCover_edist_ae_eq_max (μ := μ) (Y := X n) hX₀
  have hba : ∀ n ω, erealMinorant μ (fun ω => (X n ω : EReal)) ω ≤
      erealCover μ (fun ω => (X n ω : EReal)) ω := fun n ω => erealMinorant_le_erealCover μ _ ω
  constructor
  · intro h
    have hboth : ∀ᵐ ω ∂μ, Tendsto (fun n => erealCover μ (fun ω => (X n ω : EReal)) ω) atTop
          (𝓝 (X₀ ω : EReal)) ∧
        Tendsto (fun n => erealMinorant μ (fun ω => (X n ω : EReal)) ω) atTop
          (𝓝 (X₀ ω : EReal)) := by
      filter_upwards [h, hall] with ω h1 h2
      exact (tendsto_zero_iff_of_coe_eq_max_neg_add h2 fun n => hba n ω).1 h1
    exact ⟨hboth.mono fun ω h => h.1, hboth.mono fun ω h => h.2⟩
  · rintro ⟨ha, hb⟩
    filter_upwards [ha, hb, hall] with ω h1 h2 h3
    exact (tendsto_zero_iff_of_coe_eq_max_neg_add h3 fun n => hba n ω).2 ⟨h1, h2⟩

/-- Non-vacuity of `tendstoOuterAS_iff_tendsto_erealCover_and_erealMinorant`: a constant
measurable sequence `Xₙ = Y` converges outer almost surely, so its covers and minorants converge
to `Y` almost surely. -/
example {Y : Ω → ℝ} (hY : Measurable Y) :
    (∀ᵐ ω ∂μ, Tendsto (fun _ : ℕ => erealCover μ (fun ω => (Y ω : EReal)) ω) atTop
      (𝓝 (Y ω : EReal))) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun _ : ℕ => erealMinorant μ (fun ω => (Y ω : EReal)) ω) atTop
      (𝓝 (Y ω : EReal))) :=
  (tendstoOuterAS_iff_tendsto_erealCover_and_erealMinorant (X := fun _ => Y) hY).1
    (TendstoAS.tendstoOuterAS_of_measurable (Eventually.of_forall fun _ => tendsto_const_nhds)
      fun _ => hY.edist hY)

end EmpiricalProcess
