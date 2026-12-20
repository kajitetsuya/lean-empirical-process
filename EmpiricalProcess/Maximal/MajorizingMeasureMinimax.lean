/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.MajorizingMeasure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Majorizing measures: `M ≤ 2 M̄` (Problem 2.2.21)

van der Vaart and Wellner (2023), §2.2.6, Problem 2.2.21 (p. 169), with the notation of p. 166:
for a Young function `ψ` and a semimetric space `(T, d)`,

* `M(T, d, ψ) = inf_μ sup_t ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε`,
* `M̄(T, d, ψ) = sup_μ ∫ ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε dμ(t)`,

the infimum and supremum over Borel probability measures `μ` on `T`. Problem 2.2.21 asserts
`M(T, d, ψ) ≤ 2 M̄(T, d, ψ)`: the min-max form of the majorizing measure functional is bounded
by twice its max-min form.

## Main declarations

* `youngInvMinorant ψ`: a convex function `ξ` on `[0, ∞)` with `ξ(a) ≤ ψ⁻¹(1/a) ≤ 2 ξ(a)`, the
  function the hint of the problem asks for; it is the supremum of the "tents"
  `ψ⁻¹(1/y) (1 − a/(2y))⁺`, `y > 0`.
* `exists_forall_le_iSup_lintegral_add`: an abstract min-max inequality on a finite space, proved
  with the separating hyperplane theorem as in the hint.
* `IsYoung.iInf_iSup_majorizingIntegral_le_two_mul`: **Problem 2.2.21** for a finite semimetric
  space `T`.
* `IsYoung.iInf_iSup_majorizingIntegral_le_two_mul_of_compactSpace`: **Problem 2.2.21** for a
  compact metric space `T`, as in the book.
* `IsYoung.iSup_lintegral_majorizingIntegral_lt_top`: non-vacuity, `M̄ < ∞` on every finite
  semimetric space (hence also `M < ∞` by the problem).

## Implementation notes

* The hint convexifies `x ↦ ψ⁻¹(1/x)` with a convex `ξ` satisfying `ξ ≤ ψ⁻¹(1/·) ≤ 2ξ`, without
  saying how. Here `ξ(a) = sup_{y > 0} ψ⁻¹(1/y) (1 − a/(2y))⁺`. Every tent is convex in `a`; it is
  at most `ψ⁻¹(1/a)` because `a ↦ ψ⁻¹(1/a)` is nonincreasing and `a ↦ a ψ⁻¹(1/a)` is
  nondecreasing (`ψ⁻¹(c m) ≤ c ψ⁻¹(m)` for `c ≥ 1`, by convexity of `ψ`), and `(1 − r/2) r ≤ 1`;
  the tent at `y = a` equals `ψ⁻¹(1/a)/2`.
* The hint shows that the constant `M̄` lies in a closed convex set `F` of functions dominating
  some `f_μ`, which needs closedness of `F`. The proof here separates the constant `M̄ + δ` from
  the closure of `F` instead; this needs only convexity, and the contradiction comes from the
  measure `(1 − η) ν + η · uniform`, whose integrals are finite.
* The finite case holds for any finite pseudo-emetric space with finite distances and measurable
  singletons. For compact `T` the hint passes to a weak limit point of the net `(μ_S)` indexed by
  the finite subsets `S ⊆ T` and invokes the portmanteau theorem; turning the pointwise bounds
  into a bound for the integrals needs Fatou's lemma, which fails for nets. Here the limit is
  taken along a sequence of finite sets exhausting a dense sequence (the space of probability
  measures on a compact metric space is compact and metrizable), and the points outside the dense
  sequence are reached through the lower semicontinuity of `t ↦ ∫₀^{D(t,T)} ξ(μ(B(t, ε))) dε`
  (closed balls `B(t, ε)` vary upper semicontinuously in `t`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {ψ : ℝ → ℝ}

/-! ### Scaling of the generalized inverse -/

/-- `ψ⁻¹(c m) ≤ c ψ⁻¹(m)` for `c ≥ 1`, by convexity of `ψ` and `ψ(0) = 0`. -/
theorem IsYoung.youngInv_ofReal_mul_le (hψ : IsYoung ψ) {r : ℝ} (hr : 1 ≤ r) (m : ℝ≥0∞) :
    youngInv ψ (ENNReal.ofReal r * m) ≤ ENNReal.ofReal r * youngInv ψ m := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  refine youngInv_le_iff.2 fun x hx => ?_
  rw [youngExt_coe] at hx
  set x' : ℝ≥0 := ⟨(x : ℝ) / r, div_nonneg x.2 hr0.le⟩
  have hψx : ψ x' ≤ ψ x / r := by
    have := hψ.le_mul_self (t := 1 / r) (x := x) (by positivity)
      ((div_le_one hr0).2 hr) x.2
    change ψ ((x : ℝ) / r) ≤ ψ x / r
    calc ψ ((x : ℝ) / r) = ψ (1 / r * x) := by ring_nf
      _ ≤ 1 / r * ψ x := this
      _ = ψ x / r := by ring
  have hx' : youngExt ψ x' ≤ m := by
    rw [youngExt_coe]
    calc ENNReal.ofReal (ψ x') ≤ ENNReal.ofReal (ψ x / r) := ENNReal.ofReal_le_ofReal hψx
      _ = ENNReal.ofReal (ψ x) / ENNReal.ofReal r := ENNReal.ofReal_div_of_pos hr0
      _ ≤ m := by
        rw [ENNReal.div_le_iff (by simpa using hr0) ENNReal.ofReal_ne_top, mul_comm]
        exact hx
  have h := le_youngInv hx'
  calc (x : ℝ≥0∞) = ENNReal.ofReal r * (x' : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hr0.le]
        congr 1
        change (x : ℝ) = r * ((x : ℝ) / r)
        field_simp
    _ ≤ ENNReal.ofReal r * youngInv ψ m := by gcongr

/-- `a ψ⁻¹(1/a) ≤ ψ⁻¹(1)` for `a ≤ 1`. -/
theorem IsYoung.mul_youngInv_inv_le (hψ : IsYoung ψ) {a : ℝ≥0∞} (ha : a ≤ 1) :
    a * youngInv ψ a⁻¹ ≤ youngInv ψ 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have h1 : 1 ≤ (a⁻¹).toReal := by
    rw [ENNReal.toReal_inv]
    exact one_le_inv_iff₀.2 ⟨ENNReal.toReal_pos ha0 hat, ENNReal.toReal_le_of_le_ofReal
      zero_le_one (by simpa using ha)⟩
  have := hψ.youngInv_ofReal_mul_le h1 1
  rw [mul_one, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 ha0)] at this
  calc a * youngInv ψ a⁻¹ ≤ a * (a⁻¹ * youngInv ψ 1) := by gcongr
    _ = youngInv ψ 1 := by rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]

/-! ### A convex minorant of `a ↦ ψ⁻¹(1/a)` -/

/-- The tent `ψ⁻¹(1/y) (1 − a/(2y))⁺`. -/
noncomputable def youngInvTent (ψ : ℝ → ℝ) (y : ℝ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  youngInv ψ (ENNReal.ofReal y)⁻¹ * ENNReal.ofReal (1 - a.toReal / (2 * y))

/-- The convex minorant `ξ(a) = sup_{y > 0} ψ⁻¹(1/y) (1 − a/(2y))⁺` of `a ↦ ψ⁻¹(1/a)` in the
hint to Problem 2.2.21 (p. 169): `ξ(a) ≤ ψ⁻¹(1/a) ≤ 2 ξ(a)` for finite `a`
(`youngInvMinorant_le`, `youngInv_inv_le_two_mul_youngInvMinorant`), and `ξ` is convex
(`youngInvMinorant_convex`). -/
noncomputable def youngInvMinorant (ψ : ℝ → ℝ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : 0 < y), youngInvTent ψ y a

theorem youngInvTent_le (hψ : IsYoung ψ) {y : ℝ} (hy : 0 < y) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    youngInvTent ψ y a ≤ youngInv ψ a⁻¹ := by
  unfold youngInvTent
  rcases le_or_gt a.toReal y with hay | hay
  · calc youngInv ψ (ENNReal.ofReal y)⁻¹ * ENNReal.ofReal (1 - a.toReal / (2 * y))
        ≤ youngInv ψ a⁻¹ * 1 := by
          gcongr
          · exact youngInv_mono ψ (ENNReal.inv_le_inv.2 (by
              rw [← ENNReal.ofReal_toReal ha]; exact ENNReal.ofReal_le_ofReal hay))
          · rw [ENNReal.ofReal_le_one]
            have : 0 ≤ a.toReal / (2 * y) := by positivity
            linarith
      _ = youngInv ψ a⁻¹ := mul_one _
  · set r := a.toReal / y with hr
    have hr1 : 1 ≤ r := (one_le_div hy).2 hay.le
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hay
      linarith
    -- `(1/y) = r · (1/a)`
    have hinv : (ENNReal.ofReal y)⁻¹ = ENNReal.ofReal r * a⁻¹ := by
      rw [hr, ENNReal.ofReal_div_of_pos hy, ENNReal.ofReal_toReal ha, div_eq_mul_inv,
        mul_comm a, mul_assoc, ENNReal.mul_inv_cancel ha0 ha, mul_one]
    have hscale := hψ.youngInv_ofReal_mul_le hr1 a⁻¹
    rw [← hinv] at hscale
    have hprod : ENNReal.ofReal r * ENNReal.ofReal (1 - a.toReal / (2 * y)) ≤ 1 := by
      rw [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_one]
      have : a.toReal / (2 * y) = r / 2 := by rw [hr]; field_simp
      rw [this]
      nlinarith [sq_nonneg (r - 1)]
    calc youngInv ψ (ENNReal.ofReal y)⁻¹ * ENNReal.ofReal (1 - a.toReal / (2 * y))
        ≤ ENNReal.ofReal r * youngInv ψ a⁻¹ * ENNReal.ofReal (1 - a.toReal / (2 * y)) := by
          gcongr
      _ = youngInv ψ a⁻¹ * (ENNReal.ofReal r * ENNReal.ofReal (1 - a.toReal / (2 * y))) := by
          ring
      _ ≤ youngInv ψ a⁻¹ * 1 := by gcongr
      _ = youngInv ψ a⁻¹ := mul_one _

/-- `ξ(a) ≤ ψ⁻¹(1/a)` for finite `a`. -/
theorem youngInvMinorant_le (hψ : IsYoung ψ) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    youngInvMinorant ψ a ≤ youngInv ψ a⁻¹ :=
  iSup₂_le fun _ hy => youngInvTent_le hψ hy ha

/-- `ξ(0) = ∞`. -/
theorem youngInvMinorant_zero : youngInvMinorant ψ 0 = ⊤ := by
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = ⨆ x : ℝ≥0, (x : ℝ≥0∞) := by
        refine (eq_top_iff.2 ?_).symm
        calc (⊤ : ℝ≥0∞) = ⨆ n : ℕ, (n : ℝ≥0∞) := ENNReal.iSup_natCast.symm
          _ ≤ ⨆ x : ℝ≥0, (x : ℝ≥0∞) := iSup_le fun n =>
              le_iSup_of_le (n : ℝ≥0) (by simp)
    _ ≤ youngInvMinorant ψ 0 := iSup_le fun x => by
        set y : ℝ := 1 / (max (ψ x) 0 + 1)
        have hy : 0 < y := by positivity
        refine le_iSup₂_of_le y hy ?_
        simp only [youngInvTent, ENNReal.toReal_zero, zero_div, sub_zero, ENNReal.ofReal_one,
          mul_one]
        refine le_youngInv ?_
        rw [youngExt_coe, ← ENNReal.ofReal_inv_of_pos hy]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [y, one_div, inv_inv]
        linarith [le_max_left (ψ x) 0]

/-- `ψ⁻¹(1/a) ≤ 2 ξ(a)` for finite `a`. -/
theorem youngInv_inv_le_two_mul_youngInvMinorant {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    youngInv ψ a⁻¹ ≤ 2 * youngInvMinorant ψ a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [youngInvMinorant_zero]
  have hpos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have htent : youngInvTent ψ a.toReal a = youngInv ψ a⁻¹ * ENNReal.ofReal (1 / 2) := by
    rw [youngInvTent, ENNReal.ofReal_toReal ha]
    congr 2
    field_simp
    norm_num
  calc youngInv ψ a⁻¹ = 2 * (youngInv ψ a⁻¹ * ENNReal.ofReal (1 / 2)) := by
        rw [mul_comm, mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ 2 * youngInvMinorant ψ a := by
        gcongr
        rw [← htent]
        exact le_iSup₂_of_le (f := fun y (_ : 0 < y) => youngInvTent ψ y a) _ hpos le_rfl

/-- `ξ` is nonincreasing on `[0, ∞)`. -/
theorem youngInvMinorant_anti {a b : ℝ≥0∞} (hab : a ≤ b) (hb : b ≠ ⊤) :
    youngInvMinorant ψ b ≤ youngInvMinorant ψ a := by
  refine iSup₂_mono fun y hy => ?_
  unfold youngInvTent
  gcongr

/-- `ξ` is convex: `ξ(p a + q b) ≤ p ξ(a) + q ξ(b)` for `p + q = 1` and finite `a, b`. -/
theorem youngInvMinorant_convex {p q a b : ℝ≥0∞} (hpq : p + q = 1) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    youngInvMinorant ψ (p * a + q * b) ≤ p * youngInvMinorant ψ a + q * youngInvMinorant ψ b := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_self_add)
  have hq : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_add_self)
  have hpq' : p.toReal + q.toReal = 1 := by
    rw [← ENNReal.toReal_add hp hq, hpq, ENNReal.toReal_one]
  refine iSup₂_le fun y hy => ?_
  have hsum : (p * a + q * b).toReal = p.toReal * a.toReal + q.toReal * b.toReal := by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hp ha) (ENNReal.mul_ne_top hq hb),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hlin : 1 - (p * a + q * b).toReal / (2 * y) =
      p.toReal * (1 - a.toReal / (2 * y)) + q.toReal * (1 - b.toReal / (2 * y)) := by
    rw [hsum]
    field_simp
    linear_combination (2 * y) * hpq'.symm
  have hofReal : ENNReal.ofReal (1 - (p * a + q * b).toReal / (2 * y)) ≤
      p * ENNReal.ofReal (1 - a.toReal / (2 * y)) +
        q * ENNReal.ofReal (1 - b.toReal / (2 * y)) := by
    rw [hlin]
    refine (ENNReal.ofReal_add_le).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hp, ENNReal.ofReal_toReal hq]
  calc youngInvTent ψ y (p * a + q * b)
      ≤ youngInv ψ (ENNReal.ofReal y)⁻¹ *
          (p * ENNReal.ofReal (1 - a.toReal / (2 * y)) +
            q * ENNReal.ofReal (1 - b.toReal / (2 * y))) := by
        unfold youngInvTent; gcongr
    _ = p * youngInvTent ψ y a + q * youngInvTent ψ y b := by unfold youngInvTent; ring
    _ ≤ p * youngInvMinorant ψ a + q * youngInvMinorant ψ b := by
        gcongr
        · exact le_iSup₂_of_le (f := fun y (_ : 0 < y) => youngInvTent ψ y a) y hy le_rfl
        · exact le_iSup₂_of_le (f := fun y (_ : 0 < y) => youngInvTent ψ y b) y hy le_rfl

/-! ### The majorizing integral with a general integrand -/

section WithIntegrand

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]

/-- The integral `∫₀^{D(t,T)} h(μ(B(t, ε))) dε`; `majorizingIntegral ψ μ t` is the case
`h(a) = ψ⁻¹(1/a)`. -/
noncomputable def majorizingIntegralWith (h : ℝ≥0∞ → ℝ≥0∞) (μ : Measure T) (t : T) : ℝ≥0∞ :=
  ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t}, h (μ (closedEBall t (ENNReal.ofReal ε)))

theorem majorizingIntegral_eq_with (μ : Measure T) (t : T) :
    majorizingIntegral ψ μ t = majorizingIntegralWith (fun a => youngInv ψ a⁻¹) μ t := rfl

theorem measurable_youngInvMinorant_ball (μ : Measure T) [IsFiniteMeasure μ] (t : T) :
    Measurable fun ε : ℝ => youngInvMinorant ψ (μ (closedEBall t (ENNReal.ofReal ε))) := by
  refine Antitone.measurable fun ε ε' h => youngInvMinorant_anti
    (measure_mono (closedEBall_subset_closedEBall (ENNReal.ofReal_le_ofReal h)))
    (measure_ne_top _ _)

theorem majorizingIntegralWith_minorant_le (hψ : IsYoung ψ) (μ : Measure T) [IsFiniteMeasure μ]
    (t : T) : majorizingIntegralWith (youngInvMinorant ψ) μ t ≤ majorizingIntegral ψ μ t :=
  lintegral_mono fun _ => youngInvMinorant_le hψ (measure_ne_top _ _)

theorem majorizingIntegral_le_two_mul_with_minorant (μ : Measure T) [IsFiniteMeasure μ] (t : T) :
    majorizingIntegral ψ μ t ≤ 2 * majorizingIntegralWith (youngInvMinorant ψ) μ t := by
  rw [majorizingIntegralWith, ← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono fun _ => youngInv_inv_le_two_mul_youngInvMinorant (measure_ne_top _ _)

/-- Convexity of `μ ↦ ∫₀^{D(t,T)} ξ(μ(B(t, ε))) dε`. -/
theorem majorizingIntegralWith_minorant_convex {μ₁ μ₂ : Measure T} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {p q : ℝ≥0∞} (hpq : p + q = 1) (t : T) :
    majorizingIntegralWith (youngInvMinorant ψ) (p • μ₁ + q • μ₂) t ≤
      p * majorizingIntegralWith (youngInvMinorant ψ) μ₁ t +
        q * majorizingIntegralWith (youngInvMinorant ψ) μ₂ t := by
  unfold majorizingIntegralWith
  rw [← lintegral_const_mul _ (measurable_youngInvMinorant_ball μ₁ t),
    ← lintegral_const_mul _ (measurable_youngInvMinorant_ball μ₂ t),
    ← lintegral_add_left ((measurable_youngInvMinorant_ball μ₁ t).const_mul _)]
  refine lintegral_mono fun ε => ?_
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact youngInvMinorant_convex hpq (measure_ne_top _ _) (measure_ne_top _ _)

end WithIntegrand

/-! ### An abstract min-max inequality on a finite space -/

section Minimax

variable {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]

/-- The measure `∑ₜ w(t) δₜ` with weights `w`. -/
noncomputable def weightMeasure (w : T → ℝ) : Measure T :=
  ∑ t, ENNReal.ofReal (w t) • Measure.dirac t

theorem weightMeasure_singleton (w : T → ℝ) (s : T) :
    weightMeasure w {s} = ENNReal.ofReal (w s) := by
  classical
  simp only [weightMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton s)]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [Set.indicator, hb]
  · simp

omit [MeasurableSingletonClass T] in
theorem weightMeasure_univ (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) :
    weightMeasure w univ = ENNReal.ofReal (∑ t, w t) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => hw t]
  simp [weightMeasure, Measure.coe_finsetSum, Finset.sum_apply]

omit [MeasurableSingletonClass T] in
theorem isProbabilityMeasure_weightMeasure (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (h1 : ∑ t, w t = 1) : IsProbabilityMeasure (weightMeasure w) :=
  ⟨by rw [weightMeasure_univ w hw, h1, ENNReal.ofReal_one]⟩

omit [Fintype T] [MeasurableSingletonClass T] in
theorem isProbabilityMeasure_mix {μ₁ μ₂ : Measure T} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) :=
  ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩

private theorem separating_weights (Φ : Measure T → T → ℝ≥0∞) (U : Measure T)
    (p : T → ℝ) :
    let F : Set (T → ℝ) := {f | 0 ≤ f ∧ ∃ μ : Measure T, IsProbabilityMeasure μ ∧
      ∀ t, Φ μ t ≤ ENNReal.ofReal (f t)}
    Convex ℝ F → (fun t => (Φ U t).toReal) ∈ F → p ∉ closure F →
      ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ 0 < ∑ t, w t ∧
        ∀ f ∈ F, ∑ t, p t * w t < ∑ t, f t * w t := by
  classical
  intro F hFconv hf₀ hpF
  obtain ⟨ν, u, hνp, hνF⟩ :=
    geometric_hahn_banach_point_closed hFconv.closure isClosed_closure hpF
  have hνF' : ∀ f ∈ F, u < ν f := fun f hf => hνF f (subset_closure hf)
  set w : T → ℝ := fun t => ν (Pi.single t 1) with hw
  have hνsum : ∀ f : T → ℝ, ν f = ∑ t, f t * w t := by
    intro f
    conv_lhs => rw [← Finset.univ_sum_single f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (Pi.single t (f t) : T → ℝ) = f t • (Pi.single t (1 : ℝ) : T → ℝ) := by
      ext s; by_cases h : s = t <;> simp [h]
    rw [this, map_smul, smul_eq_mul]
  -- the weights are nonnegative
  have hw0 : ∀ t, 0 ≤ w t := by
    intro t₀
    by_contra hneg
    push Not at hneg
    set f₀ : T → ℝ := fun t => (Φ U t).toReal
    set c : ℝ := (ν f₀ - u) / (-w t₀) + 1
    have hc : 0 ≤ c := by
      have : 0 < ν f₀ - u := by linarith [hνF' f₀ hf₀]
      have : 0 < -w t₀ := by linarith
      positivity
    have hmem : f₀ + c • (Pi.single t₀ (1 : ℝ) : T → ℝ) ∈ F := by
      obtain ⟨h0, μ, hμ, hμf⟩ := hf₀
      refine ⟨fun t => ?_, μ, hμ, fun t => (hμf t).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · have : 0 ≤ f₀ t := h0 t
        have : 0 ≤ c * (Pi.single t₀ (1 : ℝ) : T → ℝ) t := by
          by_cases h : t = t₀ <;> simp [h, hc]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith
      · have : 0 ≤ c * (Pi.single t₀ (1 : ℝ) : T → ℝ) t := by
          by_cases h : t = t₀ <;> simp [h, hc]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    have h1 := hνF' _ hmem
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : c * ν (Pi.single t₀ 1) = -(ν f₀ - u) + w t₀ := by
      change c * w t₀ = _
      have hw' : w t₀ ≠ 0 := hneg.ne
      simp only [c]
      field_simp
    linarith
  set W := ∑ t, w t with hW
  have hW0 : 0 < W := by
    rcases (Finset.sum_nonneg fun t _ => hw0 t).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ t, w t = 0 := fun t =>
        (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hw0 t).1 h.symm t (Finset.mem_univ t)
      have h1 := hνF' _ hf₀
      rw [hνsum] at h1 hνp
      simp only [hz, mul_zero, Finset.sum_const_zero] at h1 hνp
      linarith
  refine ⟨w, hw0, hW0, fun f hf => ?_⟩
  rw [← hνsum, ← hνsum]
  exact hνp.trans (hνF' f hf)

private lemma no_separating_weights (Φ : Measure T → T → ℝ≥0∞)
    (hfin : ∀ μ : Measure T, IsProbabilityMeasure μ → (∀ s, μ {s} ≠ 0) → ∀ t, Φ μ t ≠ ⊤)
    (U : Measure T) [IsProbabilityMeasure U] (hUpos : ∀ s, U {s} ≠ 0)
    {Mbar : ℝ≥0∞} (htop : Mbar ≠ ⊤)
    (hle : ∀ μ : Measure T, IsProbabilityMeasure μ → ∫⁻ s, Φ μ s ∂μ ≤ Mbar)
    {d : ℝ} (hd : 0 < d) (w : T → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hW0 : 0 < ∑ t, w t)
    (hsep : ∀ μ : Measure T, IsProbabilityMeasure μ → (∀ s, μ {s} ≠ 0) →
      ∑ t, (Mbar.toReal + d / 2) * w t < ∑ t, (Φ μ t).toReal * w t) : False := by
  classical
  set m := Mbar.toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  set p : T → ℝ := fun _ => m + d / 2 with hp
  set W := ∑ t, w t with hW
  -- the normalized weights and the mixed measure
  set π : T → ℝ := fun t => w t / W with hπ
  have hπ0 : ∀ t, 0 ≤ π t := fun t => div_nonneg (hw0 t) hW0.le
  have hπ1 : ∑ t, π t = 1 := by
    simp only [hπ, ← Finset.sum_div, ← hW]; exact div_self hW0.ne'
  set η : ℝ := (d / 2) / (m + d) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by rw [hη, div_lt_one (by linarith)]; linarith
  set P := weightMeasure π with hP
  have hPprob : IsProbabilityMeasure P := isProbabilityMeasure_weightMeasure π hπ0 hπ1
  set μ' := ENNReal.ofReal (1 - η) • P + ENNReal.ofReal η • U with hμ'
  have hμ'prob : IsProbabilityMeasure μ' :=
    isProbabilityMeasure_mix (by linarith) hη0.le (by ring)
  have hμ'pos : ∀ s, μ' {s} ≠ 0 := fun s => by
    rw [hμ']
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    refine ne_of_gt (lt_of_lt_of_le ?_ le_add_self)
    exact ENNReal.mul_pos (by simpa using hη0) (hUpos s)
  have hμ'ge : ∀ s, (1 - η) * π s ≤ (μ' {s}).toReal := fun s => by
    have hle' : ENNReal.ofReal ((1 - η) * π s) ≤ μ' {s} := by
      rw [hμ']
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      refine le_trans ?_ le_self_add
      rw [hP, weightMeasure_singleton, ← ENNReal.ofReal_mul (by linarith)]
    have := ENNReal.toReal_mono (measure_ne_top μ' {s}) hle'
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (hπ0 s))] at this
  set f' : T → ℝ := fun t => (Φ μ' t).toReal
  have h1 : ∑ t, p t * w t < ∑ t, f' t * w t := hsep μ' hμ'prob hμ'pos
  -- the upper bound `∑ f' π (1 − η) ≤ m`
  have hsum_le : ∑ t, f' t * (μ' {t}).toReal ≤ m := by
    have hfin' : ∀ t ∈ Finset.univ, Φ μ' t * μ' {t} ≠ ⊤ := fun t _ =>
      ENNReal.mul_ne_top (hfin μ' hμ'prob hμ'pos t) (measure_ne_top _ _)
    have : ∑ t, f' t * (μ' {t}).toReal = (∑ t, Φ μ' t * μ' {t}).toReal := by
      rw [ENNReal.toReal_sum hfin']
      simp [f', ENNReal.toReal_mul]
    rw [this, ← lintegral_fintype]
    exact ENNReal.toReal_mono htop (hle μ' hμ'prob)
  have hbound : (1 - η) * ∑ t, f' t * w t ≤ W * m := by
    calc (1 - η) * ∑ t, f' t * w t = W * ∑ t, f' t * ((1 - η) * π t) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [hπ]; field_simp
      _ ≤ W * ∑ t, f' t * (μ' {t}).toReal := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) hW0.le
          exact mul_le_mul_of_nonneg_left (hμ'ge t) ENNReal.toReal_nonneg
      _ ≤ W * m := by gcongr
  have hpW : ∑ t, p t * w t = (m + d / 2) * W := by
    simp [hp, hW, Finset.mul_sum]
  rw [hpW] at h1
  -- `(1 − η)(m + d/2) W < W m`, impossible for `η = (d/2)/(m + d)`
  have h3 : (1 - η) * ((m + d / 2) * W) < W * m := by
    have : (1 - η) * ((m + d / 2) * W) < (1 - η) * ∑ t, f' t * w t :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    linarith
  have h4 : (1 - η) * (m + d / 2) = (m + d / 2) ^ 2 / (m + d) := by
    rw [hη]; field_simp; ring
  have h5 : m ≤ (1 - η) * (m + d / 2) := by
    rw [h4, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (d / 2)]
  nlinarith

private lemma le_prob_sup {E : Type*} [MeasurableSpace E]
    (F : Measure E → ℝ≥0∞) (μ : Measure E) (hμ : IsProbabilityMeasure μ) :
    F μ ≤ ⨆ ν : ProbabilityMeasure E, F ν :=
  le_iSup (fun ν : ProbabilityMeasure E => F ν) (⟨μ, hμ⟩ : ProbabilityMeasure E)

/-- **Min-max on a finite space.** Let `Φ μ t ∈ [0, ∞]` be defined for probability measures `μ`
on a finite space `T`, convex in `μ` and finite when `μ` charges every point. Then for every
`δ > 0` some probability measure `μ` satisfies `Φ μ t ≤ M̄ + δ` for every `t`, where
`M̄ = sup_ν ∫ Φ ν dν`. This is the separating hyperplane argument of the hint to
Problem 2.2.21 (p. 169). -/
theorem exists_forall_le_iSup_lintegral_add [Nonempty T] (Φ : Measure T → T → ℝ≥0∞)
    (hconv : ∀ (μ₁ μ₂ : Measure T), IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ t,
        Φ (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) t ≤
          ENNReal.ofReal a * Φ μ₁ t + ENNReal.ofReal b * Φ μ₂ t)
    (hfin : ∀ μ : Measure T, IsProbabilityMeasure μ → (∀ s, μ {s} ≠ 0) → ∀ t, Φ μ t ≠ ⊤)
    {d : ℝ} (hd : 0 < d) :
    ∃ μ : ProbabilityMeasure T, ∀ t,
      Φ μ t ≤ (⨆ ν : ProbabilityMeasure T, ∫⁻ s, Φ ν s ∂ν) + ENNReal.ofReal d := by
  classical
  set Mbar := ⨆ ν : ProbabilityMeasure T, ∫⁻ s, Φ ν s ∂ν with hMbar
  have hle : ∀ (μ : Measure T) (hμ : IsProbabilityMeasure μ), ∫⁻ s, Φ μ s ∂μ ≤ Mbar :=
    le_prob_sup (fun μ => ∫⁻ s, Φ μ s ∂μ)
  rcases eq_or_ne Mbar ⊤ with htop | htop
  · obtain ⟨t₀⟩ := ‹Nonempty T›
    exact ⟨⟨Measure.dirac t₀, inferInstance⟩, fun t => by rw [htop, top_add]; exact le_top⟩
  set m := Mbar.toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  -- the uniform measure
  set n : ℝ := (Fintype.card T : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set U := weightMeasure fun _ : T => 1 / n with hU
  have hUprob : IsProbabilityMeasure U := isProbabilityMeasure_weightMeasure _
    (fun _ => by positivity) (by simp [hn])
  -- the set `F` of functions dominating some `Φ μ`
  set F : Set (T → ℝ) := {f | 0 ≤ f ∧ ∃ μ : Measure T, IsProbabilityMeasure μ ∧
    ∀ t, Φ μ t ≤ ENNReal.ofReal (f t)} with hF
  have hFconv : Convex ℝ F := by
    rintro f ⟨hf0, μf, hμf, hf⟩ g ⟨hg0, μg, hμg, hg⟩ a b ha hb hab
    refine ⟨fun t => show (0 : ℝ) ≤ a * f t + b * g t by
      have h1 : 0 ≤ f t := hf0 t
      have h2 : 0 ≤ g t := hg0 t
      positivity,
      ENNReal.ofReal a • μf + ENNReal.ofReal b • μg, isProbabilityMeasure_mix ha hb hab,
      fun t => ?_⟩
    refine (hconv μf μg hμf hμg a b ha hb hab t).trans ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg ha (hf0 t)) (mul_nonneg hb (hg0 t)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    gcongr
    exacts [hf t, hg t]
  -- the element `f₀` from the uniform measure
  have hUpos : ∀ s, U {s} ≠ 0 := fun s => by
    rw [hU, weightMeasure_singleton]; simp [hn0]
  have mem_of : ∀ μ : Measure T, IsProbabilityMeasure μ → (∀ s, μ {s} ≠ 0) →
      (fun t => (Φ μ t).toReal) ∈ F := fun μ hμ hpos =>
    ⟨fun t => ENNReal.toReal_nonneg, μ, hμ, fun t => by
      rw [ENNReal.ofReal_toReal (hfin μ hμ hpos t)]⟩
  have hf₀ := mem_of U hUprob hUpos
  -- the constant `m + d/2` lies in the closure of `F`
  set p : T → ℝ := fun _ => m + d / 2 with hp
  have hpcl : p ∈ closure F := by
    by_contra hpF
    obtain ⟨w, hw0, hW0, hsep⟩ := separating_weights Φ U p hFconv hf₀ hpF
    exact no_separating_weights Φ hfin U hUpos htop hle hd w hw0 hW0
      (fun μ hμ hpos => hsep _ (mem_of μ hμ hpos))
  -- conclude
  obtain ⟨f, hfF, hdist⟩ := Metric.mem_closure_iff.1 hpcl (d / 2) (by positivity)
  obtain ⟨_, μ, hμ, hμf⟩ := hfF
  refine ⟨⟨μ, hμ⟩, fun t => (hμf t).trans ?_⟩
  have ht : |p t - f t| < d / 2 := by
    have := (dist_le_pi_dist p f t).trans_lt hdist
    rwa [Real.dist_eq] at this
  have hft : f t ≤ m + d := by
    have := (abs_lt.1 ht).1
    simp only [hp] at this
    linarith
  calc ENNReal.ofReal (f t) ≤ ENNReal.ofReal (m + d) := ENNReal.ofReal_le_ofReal hft
    _ = Mbar + ENNReal.ofReal d := by
        rw [ENNReal.ofReal_add hm0 hd.le, hm, ENNReal.ofReal_toReal htop]

end Minimax

/-! ### Problem 2.2.21 on a finite space -/

section Finite

variable {T : Type*} [Fintype T] [PseudoEMetricSpace T] [MeasurableSpace T]
  [MeasurableSingletonClass T]

omit [MeasurableSpace T] [MeasurableSingletonClass T] in
theorem eccDist_ne_top_of_fintype (hT : ∀ s t : T, edist s t ≠ ⊤) (t : T) : eccDist t ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top (b := ∑ s, edist t s) ?_ (iSup_le fun s => ?_)
  · exact ENNReal.sum_ne_top.2 fun s _ => hT t s
  · exact Finset.single_le_sum (f := fun s => edist t s) (fun _ _ => bot_le)
      (Finset.mem_univ s)

/-- **Problem 2.2.21** (p. 169) for a finite space: for a Young function `ψ` and a finite
semimetric space `(T, d)`, `M(T, d, ψ) ≤ 2 M̄(T, d, ψ)`, i.e.

`inf_μ sup_t ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε ≤ 2 sup_μ ∫ ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε dμ(t)`,

over probability measures `μ` on `T`. Generalizations: `T` is a pseudo-emetric space with finite
distances and an arbitrary σ-algebra containing the singletons. The book states the problem
for compact metric spaces; that form is
`IsYoung.iInf_iSup_majorizingIntegral_le_two_mul_of_compactSpace`. -/
theorem IsYoung.iInf_iSup_majorizingIntegral_le_two_mul (hψ : IsYoung ψ) [Nonempty T]
    (hT : ∀ s t : T, edist s t ≠ ⊤) :
    ⨅ μ : ProbabilityMeasure T, ⨆ t, majorizingIntegral ψ (μ : Measure T) t ≤
      2 * ⨆ μ : ProbabilityMeasure T, ∫⁻ t, majorizingIntegral ψ (μ : Measure T) t ∂μ := by
  set Φ : Measure T → T → ℝ≥0∞ := fun μ t => majorizingIntegralWith (youngInvMinorant ψ) μ t
  have hconv : ∀ (μ₁ μ₂ : Measure T), IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ t,
        Φ (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) t ≤
          ENNReal.ofReal a * Φ μ₁ t + ENNReal.ofReal b * Φ μ₂ t := by
    intro μ₁ μ₂ _ _ a b ha hb hab t
    exact majorizingIntegralWith_minorant_convex (by rw [← ENNReal.ofReal_add ha hb, hab,
      ENNReal.ofReal_one]) t
  have hfin : ∀ μ : Measure T, IsProbabilityMeasure μ → (∀ s, μ {s} ≠ 0) → ∀ t, Φ μ t ≠ ⊤ := by
    intro μ _ hpos t
    refine ne_top_of_le_ne_top ?_ ((majorizingIntegralWith_minorant_le hψ μ t).trans
      (majorizingIntegral_le (le_refl (μ {t}))))
    exact ENNReal.mul_ne_top (hψ.youngInv_lt_top (ENNReal.inv_ne_top.2 (hpos t))).ne
      (eccDist_ne_top_of_fintype hT t)
  set Mbar := ⨆ μ : ProbabilityMeasure T, ∫⁻ t, majorizingIntegral ψ (μ : Measure T) t ∂μ
  have hΦM : (⨆ ν : ProbabilityMeasure T, ∫⁻ s, Φ ν s ∂ν) ≤ Mbar :=
    iSup_mono fun ν => lintegral_mono fun s => majorizingIntegralWith_minorant_le hψ _ s
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨μ, hμ⟩ := exists_forall_le_iSup_lintegral_add Φ hconv hfin
    (d := (δ : ℝ) / 2) (by positivity)
  refine (iInf_le _ μ).trans (iSup_le fun t => ?_)
  calc majorizingIntegral ψ μ t ≤ 2 * Φ μ t := majorizingIntegral_le_two_mul_with_minorant _ t
    _ ≤ 2 * (Mbar + ENNReal.ofReal ((δ : ℝ) / 2)) := by gcongr; exact (hμ t).trans (by gcongr)
    _ = 2 * Mbar + δ := by
        rw [mul_add, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [show (2 : ℝ) * ((δ : ℝ) / 2) = δ by ring, ENNReal.ofReal_coe_nnreal]

/-- Non-vacuity of Problem 2.2.21: on a finite semimetric space `M̄(T, d, ψ) < ∞`, since
`μ({t}) f_μ(t) ≤ ψ⁻¹(1) D(t, T)`; hence the problem gives `M(T, d, ψ) < ∞` as well. -/
theorem IsYoung.iSup_lintegral_majorizingIntegral_lt_top (hψ : IsYoung ψ)
    (hT : ∀ s t : T, edist s t ≠ ⊤) :
    ⨆ μ : ProbabilityMeasure T, ∫⁻ t, majorizingIntegral ψ (μ : Measure T) t ∂μ < ⊤ := by
  classical
  have h1 : youngInv ψ 1 ≠ ⊤ := (hψ.youngInv_lt_top ENNReal.one_ne_top).ne
  refine lt_of_le_of_lt (b := ∑ t, youngInv ψ 1 * eccDist t) (iSup_le fun μ => ?_)
    (ENNReal.sum_lt_top.2 fun t _ => ENNReal.mul_lt_top h1.lt_top
      (eccDist_ne_top_of_fintype hT t).lt_top)
  rw [lintegral_fintype]
  refine Finset.sum_le_sum fun t _ => ?_
  calc majorizingIntegral ψ μ t * (μ : Measure T) {t}
      ≤ youngInv ψ ((μ : Measure T) {t})⁻¹ * eccDist t * (μ : Measure T) {t} := by
        gcongr; exact majorizingIntegral_le le_rfl
    _ = ((μ : Measure T) {t} * youngInv ψ ((μ : Measure T) {t})⁻¹) * eccDist t := by ring
    _ ≤ youngInv ψ 1 * eccDist t := by gcongr; exact hψ.mul_youngInv_inv_le prob_le_one

end Finite

/-! ### Problem 2.2.21 on a compact space -/

section Compact

theorem youngInvTent_eq_of_ne_top {y : ℝ} (hy : 0 < y) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    youngInvTent ψ y a = youngInv ψ (ENNReal.ofReal y)⁻¹ * (1 - a / ENNReal.ofReal (2 * y)) := by
  rw [youngInvTent, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal ha]

/-- Lower semicontinuity of `ξ` in the form needed for the portmanteau theorem: if
`limsup uᵢ ≤ a`, then `ξ(a) ≤ liminf ξ(uᵢ)`. -/
theorem IsYoung.youngInvMinorant_le_liminf (hψ : IsYoung ψ) {ι : Type*} {L : Filter ι}
    [L.NeBot] {u : ι → ℝ≥0∞} {a : ℝ≥0∞} (hu : ∀ i, u i ≠ ⊤) (ha : a ≠ ⊤) (hlim : limsup u L ≤ a) :
    youngInvMinorant ψ a ≤ liminf (fun i => youngInvMinorant ψ (u i)) L := by
  refine iSup₂_le fun y hy => ?_
  set G := youngInv ψ (ENNReal.ofReal y)⁻¹
  have hG : G ≠ ⊤ := (hψ.youngInv_lt_top (ENNReal.inv_ne_top.2 (by simpa using hy))).ne
  have h2y : ENNReal.ofReal (2 * y) ≠ 0 := by simpa using hy
  set f : ℝ≥0∞ → ℝ≥0∞ := fun b => G * (1 - b / ENNReal.ofReal (2 * y)) with hf
  have hanti : Antitone f := fun b c hbc => by
    simp only [hf]
    gcongr
  have hcont : Continuous f :=
    (ENNReal.continuous_const_mul hG).comp ((ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
      (ENNReal.continuous_div_const _ h2y))
  calc youngInvTent ψ y a = f a := youngInvTent_eq_of_ne_top hy ha
    _ ≤ f (limsup u L) := hanti hlim
    _ = liminf (f ∘ u) L := hanti.map_limsup_of_continuousAt u hcont.continuousAt
    _ ≤ liminf (fun i => youngInvMinorant ψ (u i)) L :=
        liminf_le_liminf (Eventually.of_forall fun i => by
          exact (youngInvTent_eq_of_ne_top hy (hu i)).symm.trans_le
            (le_iSup₂_of_le (f := fun y (_ : 0 < y) => youngInvTent ψ y (u i)) y hy le_rfl))

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

/-- Lower semicontinuity of `μ ↦ ∫₀^{D(t,T)} ξ(μ(B(t, ε))) dε` under weak convergence
(portmanteau theorem for closed balls and Fatou's lemma). -/
theorem IsYoung.majorizingIntegralWith_le_liminf_of_tendsto (hψ : IsYoung ψ)
    {μs : ℕ → ProbabilityMeasure T} {μ : ProbabilityMeasure T} (h : Tendsto μs atTop (𝓝 μ))
    (t : T) :
    majorizingIntegralWith (youngInvMinorant ψ) μ t ≤
      liminf (fun n => majorizingIntegralWith (youngInvMinorant ψ) (μs n) t) atTop := by
  unfold majorizingIntegralWith
  refine le_trans (lintegral_mono fun ε => ?_)
    (lintegral_liminf_le' fun n => (measurable_youngInvMinorant_ball _ t).aemeasurable)
  exact hψ.youngInvMinorant_le_liminf (fun n => measure_ne_top _ _) (measure_ne_top _ _)
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h Metric.isClosed_closedEBall)

/-- Lower semicontinuity of `t ↦ ∫₀^{D(t,T)} ξ(μ(B(t, ε))) dε`. -/
theorem IsYoung.majorizingIntegralWith_le_liminf_of_tendsto_point (hψ : IsYoung ψ)
    (μ : Measure T) [IsFiniteMeasure μ] {s : ℕ → T} {t : T} (h : Tendsto s atTop (𝓝 t)) :
    majorizingIntegralWith (youngInvMinorant ψ) μ t ≤
      liminf (fun n => majorizingIntegralWith (youngInvMinorant ψ) μ (s n)) atTop := by
  set I : T → Set ℝ := fun x => {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist x} with hI
  set hh : T → ℝ → ℝ≥0∞ := fun x ε =>
    youngInvMinorant ψ (μ (closedEBall x (ENNReal.ofReal ε)))
  have hrw : ∀ x, majorizingIntegralWith (youngInvMinorant ψ) μ x =
      ∫⁻ ε, (I x).indicator (hh x) ε :=
    fun x => (lintegral_indicator (measurableSet_setOf_pos_ofReal_lt _) _).symm
  simp only [hrw]
  have hedist : Tendsto (fun n => edist (s n) t) atTop (𝓝 0) := tendsto_iff_edist_tendsto_0.1 h
  refine le_trans (lintegral_mono fun ε => ?_) (lintegral_liminf_le' fun n =>
    ((measurable_youngInvMinorant_ball μ (s n)).indicator
      (measurableSet_setOf_pos_ofReal_lt _)).aemeasurable)
  by_cases hε : ε ∈ I t
  swap
  · rw [indicator_of_notMem hε]; exact bot_le
  rw [indicator_of_mem hε]
  -- eventually `ε ∈ I (s n)`
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hε.2
  have hev : ∀ᶠ n in atTop, ε ∈ I (s n) := by
    filter_upwards [(tendsto_order.1 hedist).2 r (by exact_mod_cast hr0)] with n hn
    refine ⟨hε.1, lt_of_not_ge fun hle => ?_⟩
    have : eccDist t < eccDist t := calc
      eccDist t ≤ eccDist (s n) + edist (s n) t := eccDist_le_add (s n) t
      _ ≤ ENNReal.ofReal ε + r := add_le_add hle hn.le
      _ < eccDist t := hr
    exact lt_irrefl _ this
  have hcongr : liminf (fun n => (I (s n)).indicator (hh (s n)) ε) atTop =
      liminf (fun n => hh (s n) ε) atTop :=
    liminf_congr (hev.mono fun n hn => indicator_of_mem hn _)
  rw [hcongr]
  -- `limsup μ(B(sₙ, ε)) ≤ μ(B(t, ε))`
  set ρ := ENNReal.ofReal ε
  have hlim : limsup (fun n => μ (closedEBall (s n) ρ)) atTop ≤ μ (closedEBall t ρ) := by
    have hanti : Antitone fun k : ℕ => closedEBall t (ρ + (k : ℝ≥0∞)⁻¹) := fun k l hkl =>
      closedEBall_subset_closedEBall (by gcongr)
    have hinter : (⋂ k : ℕ, closedEBall t (ρ + (k : ℝ≥0∞)⁻¹)) = closedEBall t ρ := by
      ext x
      simp only [mem_iInter, mem_closedEBall]
      refine ⟨fun hx => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_, fun hx k =>
        hx.trans le_self_add⟩
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := (δ : ℝ≥0∞)) (by exact_mod_cast hδ.ne')
      exact (hx k).trans (by gcongr)
    rw [← hinter, hanti.measure_iInter
      (fun k => Metric.isClosed_closedEBall.measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [CharP.cast_eq_zero, ENNReal.inv_zero, add_top]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
      exact measure_mono fun x _ => mem_closedEBall.2 le_top
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [(tendsto_order.1 hedist).2 (k : ℝ≥0∞)⁻¹ (by simp)] with n hn
      exact measure_mono ((closedEBall_subset_add (s n) t ρ).trans
        (closedEBall_subset_closedEBall (by gcongr)))
  exact hψ.youngInvMinorant_le_liminf (fun n => measure_ne_top _ _) (measure_ne_top _ _) hlim

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem eccDist_ne_top_of_compactSpace [CompactSpace T] (hT : ∀ s t : T, edist s t ≠ ⊤)
    (t : T) : eccDist t ≠ ⊤ := by
  have : Nonempty T := ⟨t⟩
  obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_const.edist continuous_id (f := fun _ => t)).continuousOn
  refine ne_top_of_le_ne_top (hT t s) (iSup_le fun x => ?_)
  exact hs (mem_univ x)

end Compact

section CompactMain

variable {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]


private lemma IsYoung.minorant_integral_subtype_le (hψ : IsYoung ψ) (S : Finset T)
    (ν : ProbabilityMeasure S) :
    let ι : S → T := Subtype.val
    (∫⁻ s, majorizingIntegralWith (youngInvMinorant ψ) ((ν : Measure S).map ι) (ι s) ∂ν) ≤
      ⨆ ρ : ProbabilityMeasure T, ∫⁻ s, majorizingIntegral ψ (ρ : Measure T) s ∂ρ := by
  intro ι
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtypeVal S.finite_toSet.measurableSet
  have : IsProbabilityMeasure ((ν : Measure S).map ι) := by
    exact (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).2 inferInstance
  calc
    _ = ∫⁻ x, majorizingIntegralWith (youngInvMinorant ψ) ((ν : Measure S).map ι) x
          ∂((ν : Measure S).map ι) := (hι.lintegral_map (μ := (ν : Measure S))
            (fun x => majorizingIntegralWith (youngInvMinorant ψ) ((ν : Measure S).map ι) x)).symm
    _ ≤ ∫⁻ x, majorizingIntegral ψ ((ν : Measure S).map ι) x ∂((ν : Measure S).map ι) :=
        lintegral_mono fun x => majorizingIntegralWith_minorant_le hψ _ x
    _ ≤ _ := le_prob_sup (fun μ : Measure T => ∫⁻ s, majorizingIntegral ψ μ s ∂μ)
      ((ν : Measure S).map ι) this

/-- The finite step of the hint: for a finite nonempty `S ⊆ T` some probability measure `μ` on
`T` satisfies `∫₀^{D(t,T)} ξ(μ(B(t, ε))) dε ≤ M̄(T, d, ψ) + δ` for every `t ∈ S`. -/
theorem IsYoung.exists_forall_mem_majorizingIntegralWith_le (hψ : IsYoung ψ) (S : Finset T)
    (hS : S.Nonempty) {d : ℝ} (hd : 0 < d) :
    ∃ μ : ProbabilityMeasure T, ∀ t ∈ S, majorizingIntegralWith (youngInvMinorant ψ) μ t ≤
      (⨆ ν : ProbabilityMeasure T, ∫⁻ s, majorizingIntegral ψ (ν : Measure T) s ∂ν) +
        ENNReal.ofReal d := by
  classical
  have : Nonempty S := hS.coe_sort
  set ι : S → T := Subtype.val
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtypeVal S.finite_toSet.measurableSet
  set Φ : Measure S → S → ℝ≥0∞ := fun ν s =>
    majorizingIntegralWith (youngInvMinorant ψ) (ν.map ι) (s : T) with hΦ
  have hconv : ∀ (μ₁ μ₂ : Measure S), IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ t,
        Φ (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) t ≤
          ENNReal.ofReal a * Φ μ₁ t + ENNReal.ofReal b * Φ μ₂ t := by
    intro μ₁ μ₂ h₁ h₂ a b ha hb hab t
    have : IsProbabilityMeasure (μ₁.map ι) := inferInstance
    have : IsProbabilityMeasure (μ₂.map ι) := inferInstance
    simp only [hΦ]
    rw [Measure.map_add _ _ hι.measurable, Measure.map_smul _ hι.measurable.aemeasurable,
      Measure.map_smul _ hι.measurable.aemeasurable]
    exact majorizingIntegralWith_minorant_convex (by rw [← ENNReal.ofReal_add ha hb, hab,
      ENNReal.ofReal_one]) _
  have hdist : ∀ s t : T, edist s t ≠ ⊤ := fun s t => edist_ne_top s t
  have hfin : ∀ μ : Measure S, IsProbabilityMeasure μ → (∀ s, μ {s} ≠ 0) → ∀ t, Φ μ t ≠ ⊤ := by
    intro μ hμ hpos t
    have : IsProbabilityMeasure (μ.map ι) := inferInstance
    have hm : μ {t} ≤ (μ.map ι) {(t : T)} := by
      rw [hι.map_apply]
      exact measure_mono fun x hx => by
        simp only [mem_singleton_iff] at hx
        simp [ι, hx]
    refine ne_top_of_le_ne_top ?_ ((majorizingIntegralWith_minorant_le hψ _ _).trans
      (majorizingIntegral_le hm))
    exact ENNReal.mul_ne_top (hψ.youngInv_lt_top (ENNReal.inv_ne_top.2 (hpos t))).ne
      (eccDist_ne_top_of_compactSpace hdist _)
  set Mbar := ⨆ ν : ProbabilityMeasure T, ∫⁻ s, majorizingIntegral ψ (ν : Measure T) s ∂ν
  have hΦM : (⨆ ν : ProbabilityMeasure S, ∫⁻ s, Φ ν s ∂ν) ≤ Mbar := by
    exact iSup_le fun ν => hψ.minorant_integral_subtype_le S ν
  obtain ⟨ν, hν⟩ := exists_forall_le_iSup_lintegral_add Φ hconv hfin hd
  have : IsProbabilityMeasure ((ν : Measure S).map ι) := inferInstance
  exact ⟨⟨(ν : Measure S).map ι, inferInstance⟩, fun t ht => (hν ⟨t, ht⟩).trans (by gcongr)⟩

/-- **Problem 2.2.21** (p. 169): for a Young function `ψ` and a compact metric space `(T, d)`,
`M(T, d, ψ) ≤ 2 M̄(T, d, ψ)`, i.e.

`inf_μ sup_t ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε ≤ 2 sup_μ ∫ ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε dμ(t)`,

over Borel probability measures `μ` on `T`. The proof follows the hint: the finite case by
separating hyperplanes (`exists_forall_le_iSup_lintegral_add`) for the convexified integrand `ξ`,
then a weak limit point (Prohorov's theorem) of the measures for an increasing sequence of finite
sets exhausting a dense sequence, lower semicontinuity of the integral in the measure (portmanteau
theorem and Fatou's lemma) and, for the points outside the dense sequence, lower semicontinuity
in `t`. (The hint takes the limit along the net of all finite subsets; Fatou's lemma is not
available for nets, which is why sequences and the extra semicontinuity step are used.) The finite
form for pseudo-emetric spaces is `IsYoung.iInf_iSup_majorizingIntegral_le_two_mul`. -/
theorem IsYoung.iInf_iSup_majorizingIntegral_le_two_mul_of_compactSpace (hψ : IsYoung ψ)
    [Nonempty T] :
    ⨅ μ : ProbabilityMeasure T, ⨆ t, majorizingIntegral ψ (μ : Measure T) t ≤
      2 * ⨆ μ : ProbabilityMeasure T, ∫⁻ t, majorizingIntegral ψ (μ : Measure T) t ∂μ := by
  classical
  set Mbar := ⨆ μ : ProbabilityMeasure T, ∫⁻ t, majorizingIntegral ψ (μ : Measure T) t ∂μ
  set Φ : Measure T → T → ℝ≥0∞ := fun μ t => majorizingIntegralWith (youngInvMinorant ψ) μ t
  suffices key : ∀ d : ℝ, 0 < d →
      ∃ μ : ProbabilityMeasure T, ∀ t, Φ μ t ≤ Mbar + ENNReal.ofReal d by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    obtain ⟨μ, hμ⟩ := key ((δ : ℝ) / 2) (by positivity)
    refine (iInf_le _ μ).trans (iSup_le fun t => ?_)
    calc majorizingIntegral ψ μ t ≤ 2 * Φ μ t := majorizingIntegral_le_two_mul_with_minorant _ t
      _ ≤ 2 * (Mbar + ENNReal.ofReal ((δ : ℝ) / 2)) := by gcongr; exact hμ t
      _ = 2 * Mbar + δ := by
          rw [mul_add, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [show (2 : ℝ) * ((δ : ℝ) / 2) = δ by ring, ENNReal.ofReal_coe_nnreal]
  intro d hd
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq T
  set S : ℕ → Finset T := fun n => (Finset.range (n + 1)).image u with hS
  have hSne : ∀ n, (S n).Nonempty := fun n => ⟨u 0, Finset.mem_image.2 ⟨0, by simp, rfl⟩⟩
  have hSmem : ∀ k n, k ≤ n → u k ∈ S n := fun k n hkn =>
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩
  choose μs hμs using fun n => hψ.exists_forall_mem_majorizingIntegralWith_le (S n) (hSne n) hd
  obtain ⟨μ, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := μs) (fun n => mem_univ _)
  refine ⟨μ, ?_⟩
  have hdense : ∀ k, Φ μ (u k) ≤ Mbar + ENNReal.ofReal d := fun k => by
    refine (hψ.majorizingIntegralWith_le_liminf_of_tendsto hlim (u k)).trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hμs (φ j) (u k) (hSmem k (φ j) (hj.trans (hφ.id_le j)))
  intro t
  have ht : t ∈ closure (range u) := by rw [hu.closure_eq]; exact mem_univ t
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 ht
  refine (hψ.majorizingIntegralWith_le_liminf_of_tendsto_point _ hxt).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
  obtain ⟨k, hk⟩ := hx n
  rw [← hk]
  exact hdense k

end CompactMain

end EmpiricalProcess
