/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegralKernelIterated

/-!
# Hadamard differentiability of the two-parameter product integral

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5 "The Product Integral", pp. 538–539: the two-parameter product integral
`φ(A)(s, t] = ∏_{(s, t]} (1 + dA)` and Lemma 3.10.32. The book states the differentiability of
`A ↦ φ(A)` on `BV_M[0, b]`, where the lower end is the left end point `0` of the interval. This
file proves it for `A ↦ φ(A)(s, ·]` with an arbitrary lower end `s`, for integrators on `ℝ` that
need not be constant before `s`.

## Encoding

As in `Statistics/ProductIntegralTwoParam.lean`: `φ(A)(s, ·] = prodIntFrom A s` is the product
integral of the cut integrator `cutLeft A s = (u ↦ ∫_{(s, u]} dA)`, and `bvDom M` is the set of
`A ∈ ℓ^∞(ℝ)` with total variation at most `M`.

## Main declarations

* `cutReg α s`: the cut of a regulated direction, `u ↦ 1{u > s} (α(u+) − α(s+))`; it is linear and
  `2`-Lipschitz on the bounded regulated functions (`norm_cutReg_sub_le`), maps them into
  themselves (`cutReg_mem_regLInf`, using `isRegulated_rightLim`), and agrees with `cutLeft` on
  functions of bounded variation (`cutLeft_eq_cutReg`).
* `eVariationOn_cutLeft_le`: cutting does not increase the total variation, so the cut maps
  `BV_M` into itself (`mapsTo_cutLeft_bvDom`).
* `hadamardDiff_cutLeft`: `A ↦ cutLeft A s` is Hadamard differentiable on `BV_M` at every `A`,
  tangentially to the bounded regulated functions, with derivative `α ↦ cutReg α s`.
* **`hadamardDiff_prodIntFrom`**: `A ↦ φ(A)(s, ·]` on `BV_M` is Hadamard differentiable at every
  `A`, tangentially to the bounded regulated functions, with derivative
  `α ↦ φ'_{A_s}(α_s)` (`prodIntDeriv (cutLeft A s) (cutReg α s)`), by the chain rule with
  Lemma 3.10.32 (`hadamardDiff_prodInt`).
* **`prodIntFromDeriv_apply`**: for `A`, `α` of bounded variation the derivative is
  `∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)`, the formula of Lemma 3.10.32 with lower end `s`.
* Non-vacuity: the derivative at `A = 0`, `s = 0`, in the direction `1_{(−∞, 1)}`, at `t = 2`,
  is `−1` (this exercises only the cut); and, through the product-integral kernel, the derivative
  at `A = 2 · 1_{[1, ∞)}` (a jump inside `(0, 2]`), `s = 0`, in the direction `1_{[1/2, ∞)}`, at
  `t = 2`, is `φ(A)(0, 1/2) φ(A)(1/2, 2] = 3`.

## Deviations and generality

* The lower end `s` is arbitrary and `A` is any element of `BV_M` (the book: `s = 0` and
  `A ∈ D[0, b]`, so that `A` is constant before `0`). No invertibility of `φ(A)(s)` is used, so
  `φ(A)(s, ·]` need not equal `φ(A)/φ(A)(s)`.
* The tangent set is the bounded regulated functions (as in `hadamardDiff_prodInt`), which
  contains the cadlag functions with limits at `±∞`. The derivative depends on a direction only
  through its right limits at the points of `[s, ∞)`.
* Differentiability is proved for each fixed `s`, with values in `ℓ^∞(ℝ)` in `t`; uniformity in
  `(s, t)` jointly (the map into `ℓ^∞(ℝ²)`) is not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

section RightLimits

/-- **The right-limit function of a regulated function is regulated**. -/
theorem isRegulated_rightLim {f : ℝ → ℝ} (hf : IsRegulated f) : IsRegulated (rightLim f) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hf.left x
    refine ⟨b, (closed_nhds_basis b).tendsto_right_iff.2 fun s ⟨s_mem, s_closed⟩ => ?_⟩
    obtain ⟨u, ux, hu⟩ : ∃ u, u < x ∧ Ioo u x ⊆ {y | f y ∈ s} :=
      (mem_nhdsLT_iff_exists_Ioo_subset).1 (hb s_mem)
    filter_upwards [Ioo_mem_nhdsLT ux] with c hc
    by_cases h : ∃ y, Tendsto f (𝓝[>] c) (𝓝 y)
    · obtain ⟨y, hy⟩ := h
      rw [rightLim_eq_of_tendsto hy]
      refine s_closed.mem_of_tendsto hy ?_
      filter_upwards [Ioo_mem_nhdsGT hc.2] with d hd using hu ⟨hc.1.trans hd.1, hd.2⟩
    · rw [rightLim_eq_of_not_tendsto f h]; exact hu hc
  · exact ⟨_, (continuousWithinAt_rightLim_Ici
      (tendsto_rightLim_of_tendsto (hf.right x))).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)⟩
  · obtain ⟨a, ha⟩ := hf.atBot
    exact ⟨a, tendsto_rightLim_atBot_of_tendsto ha⟩
  · obtain ⟨a, ha⟩ := hf.atTop
    exact ⟨a, tendsto_rightLim_atTop_of_tendsto ha⟩

end RightLimits

section RegulatedCut

variable {α β : LInf ℝ}

theorem rightLim_add_of_mem_regLInf (hα : α ∈ regLInf) (hβ : β ∈ regLInf) (x : ℝ) :
    rightLim (⇑(α + β)) x = rightLim (⇑α) x + rightLim (⇑β) x := by
  obtain ⟨a, ha⟩ := (mem_regLInf.1 hα).right x
  obtain ⟨b, hb⟩ := (mem_regLInf.1 hβ).right x
  rw [rightLim_eq_of_tendsto ha, rightLim_eq_of_tendsto hb, FunLike.coe_add]
  exact rightLim_eq_of_tendsto (ha.add hb)

theorem rightLim_smul_of_mem_regLInf (hα : α ∈ regLInf) (c x : ℝ) :
    rightLim (⇑(c • α)) x = c * rightLim (⇑α) x := by
  obtain ⟨a, ha⟩ := (mem_regLInf.1 hα).right x
  rw [rightLim_eq_of_tendsto ha, FunLike.coe_smul]
  exact rightLim_eq_of_tendsto (ha.const_smul c)

/-- **The cut of a regulated direction**: `u ↦ 1{u > s} (α(u+) − α(s+))`. For `α` of bounded
variation this is `∫_{(s, u]} dα` (`cutLeft_eq_cutReg`); it is the derivative of the cut
`A ↦ cutLeft A s` (`hadamardDiff_cutLeft`). -/
noncomputable def cutReg (α : LInf ℝ) (s : ℝ) : LInf ℝ :=
  linfOfFun fun u => if s < u then rightLim (⇑α) u - rightLim (⇑α) s else 0

theorem abs_cutReg_le (hα : α ∈ regLInf) (s u : ℝ) :
    |(if s < u then rightLim (⇑α) u - rightLim (⇑α) s else 0)| ≤ 2 * ‖α‖ := by
  have h0 : 0 ≤ ‖α‖ := norm_nonneg _
  split_ifs
  · have h1 := abs_rightLim_le_norm hα u
    have h2 := abs_rightLim_le_norm hα s
    calc _ ≤ |rightLim (⇑α) u| + |rightLim (⇑α) s| := abs_sub _ _
      _ ≤ 2 * ‖α‖ := by linarith
  · simp only [abs_zero]; positivity

theorem cutReg_apply (hα : α ∈ regLInf) (s u : ℝ) :
    cutReg α s u = if s < u then rightLim (⇑α) u - rightLim (⇑α) s else 0 :=
  linfOfFun_apply (abs_cutReg_le hα s) u

theorem cutReg_add (hα : α ∈ regLInf) (hβ : β ∈ regLInf) (s : ℝ) :
    cutReg (α + β) s = cutReg α s + cutReg β s := by
  ext u
  rw [FunLike.coe_add, Pi.add_apply, cutReg_apply (regLInf.add_mem hα hβ), cutReg_apply hα,
    cutReg_apply hβ, rightLim_add_of_mem_regLInf hα hβ, rightLim_add_of_mem_regLInf hα hβ]
  split_ifs <;> ring

theorem cutReg_smul (hα : α ∈ regLInf) (c s : ℝ) : cutReg (c • α) s = c • cutReg α s := by
  ext u
  rw [FunLike.coe_smul, Pi.smul_apply, cutReg_apply (regLInf.smul_mem c hα), cutReg_apply hα,
    rightLim_smul_of_mem_regLInf hα, rightLim_smul_of_mem_regLInf hα, smul_eq_mul]
  split_ifs <;> ring

theorem cutReg_sub (hα : α ∈ regLInf) (hβ : β ∈ regLInf) (s : ℝ) :
    cutReg (α - β) s = cutReg α s - cutReg β s := by
  have h := cutReg_add hα (regLInf.smul_mem (-1) hβ) s
  rw [cutReg_smul hβ, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact h

theorem norm_cutReg_le (hα : α ∈ regLInf) (s : ℝ) : ‖cutReg α s‖ ≤ 2 * ‖α‖ :=
  lp.norm_le_of_forall_le (by positivity) fun u => by
    rw [cutReg_apply hα, Real.norm_eq_abs]; exact abs_cutReg_le hα s u

theorem norm_cutReg_sub_le (hα : α ∈ regLInf) (hβ : β ∈ regLInf) (s : ℝ) :
    ‖cutReg α s - cutReg β s‖ ≤ 2 * ‖α - β‖ := by
  rw [← cutReg_sub hα hβ]; exact norm_cutReg_le (regLInf.sub_mem hα hβ) s

/-- The cut of a regulated function is regulated. -/
theorem cutReg_mem_regLInf (hα : α ∈ regLInf) (s : ℝ) : cutReg α s ∈ regLInf := by
  have hI : IsRegulated fun u : ℝ => if s < u then (1 : ℝ) else 0 := by
    refine BoundedVariationOn.isRegulated (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (eVariationOn_univ_le_of_monotone (c := 0) (d := 1) (fun a b hab => ?_)
        (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)))
    by_cases ha : s < a
    · simp only [ha, lt_of_lt_of_le ha hab, ite_true, le_refl]
    · split_ifs <;> norm_num
  have hR : IsRegulated (rightLim (⇑α) + fun _ => -rightLim (⇑α) s) :=
    (isRegulated_rightLim (mem_regLInf.1 hα)).add
      (BoundedVariationOn.isRegulated (boundedVariationOn_const _))
  have h := hI.mul hR
  rw [mem_regLInf]
  convert h using 1
  funext u
  rw [cutReg_apply hα]
  simp only [Pi.mul_apply, Pi.add_apply]
  split_ifs <;> ring

/-- For `A` of bounded variation, `cutLeft A s = cutReg A s`: `∫_{(s, u]} dA = A(u+) − A(s+)`. -/
theorem cutLeft_eq_cutReg {A : LInf ℝ} (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) :
    cutLeft A s = cutReg A s := by
  ext u
  rw [cutLeft_apply hA, cutReg_apply (BoundedVariationOn.isRegulated hA),
    VectorMeasure.restrict_apply _ measurableSet_Ioi measurableSet_Iic, Iic_inter_Ioi]
  split_ifs with h
  · exact hA.vectorMeasure_Ioc h.le
  · rw [Ioc_eq_empty h, VectorMeasure.empty]

end RegulatedCut

section CutDerivative

/-- The variation of `F` is at most that of `H` if every increment of `F` is dominated by the
corresponding increment of `H`. -/
theorem eVariationOn_univ_le_of_edist_le {F H : ℝ → ℝ}
    (h : ∀ a b, a ≤ b → edist (F b) (F a) ≤ edist (H b) (H a)) :
    eVariationOn F univ ≤ eVariationOn H univ :=
  iSup_mono fun p => Finset.sum_le_sum fun i _ => h _ _ (p.2.2.1 (Nat.le_succ i))

variable {A : LInf ℝ}

/-- Cutting does not increase the total variation. -/
theorem eVariationOn_cutLeft_le (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) :
    eVariationOn (⇑(cutLeft A s)) univ ≤ eVariationOn (⇑A) univ := by
  have := isFiniteMeasure_variation_restrict hA (measurableSet_Ioi (a := s))
  have := isFiniteMeasure_variation hA
  set ρ := hA.vectorMeasure.restrict (Ioi s) with hρ
  set H : ℝ → ℝ := fun x => ρ.variation.real (Iic x) with hH
  have hHm : Monotone H := fun a b hab => measureReal_mono (Iic_subset_Iic.2 hab)
  have h1 : eVariationOn (⇑(cutLeft A s)) univ ≤ eVariationOn H univ := by
    refine eVariationOn_univ_le_of_edist_le fun a b hab => ?_
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, cutLeft_apply hA, cutLeft_apply hA,
      vectorMeasure_Iic_sub_Iic ρ hab]
    refine ENNReal.ofReal_le_ofReal ((abs_vectorMeasure_le_variation ρ _).trans ?_)
    have hu : ρ.variation.real (Iic b) = ρ.variation.real (Iic a) + ρ.variation.real (Ioc a b) := by
      rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic hab]
    rw [abs_of_nonneg (sub_nonneg.2 (hHm hab))]
    simp only [H]
    linarith
  have h2 : eVariationOn H univ ≤ ENNReal.ofReal (ρ.variation.real univ) := by
    have := eVariationOn_univ_le_of_monotone hHm (c := 0) (d := ρ.variation.real univ)
      (fun x => measureReal_nonneg) (fun x => measureReal_mono (subset_univ _))
    simpa using this
  have h3 : ENNReal.ofReal (ρ.variation.real univ) ≤ eVariationOn (⇑A) univ := by
    rw [ofReal_measureReal, hρ, VectorMeasure.variation_restrict measurableSet_Ioi,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans hA.variation_vectorMeasure_univ_le
  exact h1.trans (h2.trans h3)

theorem mapsTo_cutLeft_bvDom (M s : ℝ) :
    MapsTo (fun A => cutLeft A s) (bvDom M) (bvDom M) := fun _ hA =>
  (eVariationOn_cutLeft_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA) s).trans hA

/-- **The cut is Hadamard differentiable**: `A ↦ cutLeft A s = (u ↦ ∫_{(s, u]} dA)` on `BV_M`, at
every `A`, tangentially to the bounded regulated functions, with the linear derivative
`α ↦ cutReg α s = 1{· > s} (α(·+) − α(s+))`. -/
theorem hadamardDiff_cutLeft (M s : ℝ) :
    HadamardDiff (fun A => cutLeft A s) (bvDom M) A regLInf (fun α => cutReg α s) := by
  refine ⟨?_, ⟨fun α hα β hβ => cutReg_add hα hβ s, fun c α hα => cutReg_smul hα c s⟩, ?_⟩
  · refine Metric.continuousOn_iff.2 fun α hα ε hε => ⟨ε / 2, by positivity, fun β hβ hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    calc ‖cutReg β s - cutReg α s‖ ≤ 2 * ‖β - α‖ := norm_cutReg_sub_le hβ hα s
      _ < ε := by linarith
  · intro t h h₀ h₀D ht ht0 hh hdom
    have hAv := eVariationOn_le_of_tendsto_bvDom ht0 hh hdom
    have hA : BoundedVariationOn (⇑A) univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAv
    have hBV : ∀ n, BoundedVariationOn (⇑(A + t n • h n)) univ := fun n =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdom n)
    have hhBV : ∀ n, BoundedVariationOn (⇑(h n)) univ := by
      intro n
      have e : ⇑(h n) = fun x => (t n)⁻¹ * ((⇑(A + t n • h n) - ⇑A) x) := by
        funext x
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, add_sub_cancel_left]
        field_simp [ht n]
      rw [e]
      exact boundedVariationOn_const_mul _ (boundedVariationOn_sub (hBV n) hA)
    have hr : ∀ n, h n ∈ regLInf := fun n => BoundedVariationOn.isRegulated (hhBV n)
    have hq : ∀ n, (t n)⁻¹ • (cutLeft (A + t n • h n) s - cutLeft A s) = cutReg (h n) s := by
      intro n
      have hAr : A ∈ regLInf := BoundedVariationOn.isRegulated hA
      rw [cutLeft_eq_cutReg (hBV n), cutLeft_eq_cutReg hA,
        cutReg_add hAr (regLInf.smul_mem _ (hr n)), cutReg_smul (hr n), add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ (ht n), one_smul]
    refine Tendsto.congr (fun n => (hq n).symm) ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_cutReg_sub_le (hr n) h₀D s) ?_)
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hh).const_mul 2

end CutDerivative

section TwoParameterDerivative

variable {A : LInf ℝ}

/-- **The two-parameter product integral is Hadamard differentiable**: for fixed `s`, the map
`A ↦ φ(A)(s, ·] = prodIntFrom A s` on `BV_M` is Hadamard differentiable at every `A`,
tangentially to the bounded regulated functions, with derivative
`α ↦ φ'_{A_s}(α_s)`, where `A_s = cutLeft A s` and `α_s = cutReg α s` are `A` and `α` cut at `s`
and `φ'` is the derivative of Lemma 3.10.32 (`prodIntDeriv`). For `α` of bounded variation the
derivative is `∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)` (`prodIntFromDeriv_apply`). -/
theorem hadamardDiff_prodIntFrom (M s : ℝ) :
    HadamardDiff (fun A => prodIntFrom A s) (bvDom M) A regLInf
      (fun α => prodIntDeriv (cutLeft A s) (cutReg α s)) := by
  have himg : (fun α => cutReg α s) '' regLInf ⊆ regLInf := by
    rintro _ ⟨α, hα, rfl⟩; exact cutReg_mem_regLInf hα s
  have hψ : HadamardDiff prodInt (bvDom M) (cutLeft A s) ((fun α => cutReg α s) '' regLInf)
      (prodIntDeriv (cutLeft A s)) := (hadamardDiff_prodInt M).mono himg
  have hφ : HadamardDiff (fun A => cutLeft A s) (bvDom M) A regLInf (fun α => cutReg α s) :=
    hadamardDiff_cutLeft M s
  have h := hψ.comp hφ (mapsTo_cutLeft_bvDom M s)
  exact h

/-- **The kernel form of the derivative of `φ(·)(s, ·]`** (Lemma 3.10.32 with lower end `s`):
for `A` and `α` of bounded variation,
`φ'_{A_s}(α_s)(t) = ∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)`, where `φ(A)(s, u)` is the left limit
of `φ(A)(s, ·]` at `u`. -/
theorem prodIntFromDeriv_apply (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : BoundedVariationOn (⇑α) univ) (s t : ℝ) :
    prodIntDeriv (cutLeft A s) (cutReg α s) t =
      stieltjesInt (Ioc s t) (fun u => leftLim ⇑(prodIntFrom A s) u * prodIntFrom A u t) α := by
  rw [← cutLeft_eq_cutReg hα, prodIntDeriv_eq_stieltjesInt (boundedVariationOn_cutLeft hA s)
    (boundedVariationOn_cutLeft hα s), stieltjesInt_cutLeft hα s _ measurableSet_Iic,
    Iic_inter_Ioi]
  refine stieltjesInt_congr_fun fun u hu => ?_
  rw [prodIntFrom_cutLeft hA hu.1.le]
  rfl

end TwoParameterDerivative

/-! ### Non-vacuity -/

section NonVacuity

theorem cutLeft_zero (s : ℝ) : cutLeft 0 s = 0 := by
  have h0 : BoundedVariationOn (⇑(0 : LInf ℝ)) univ := by
    rw [FunLike.coe_zero]; exact boundedVariationOn_const 0
  rw [cutLeft_eq_cutReg h0]
  ext u
  have hr : ∀ x, rightLim (⇑(0 : LInf ℝ)) x = 0 := fun x => by
    rw [FunLike.coe_zero]; exact rightLim_eq_of_tendsto tendsto_const_nhds
  rw [cutReg_apply (zero_mem _), hr, hr, FunLike.coe_zero]
  simp

/-- **A non-degenerate derivative of the two-parameter product integral**: at `A = 0` (where
`φ(0)(s, t] = 1`), with `s = 0` and the direction `α = 1_{(−∞, 1)}`, which jumps inside `(0, 2]`,
the derivative of `A ↦ φ(A)(0, ·]` at `t = 2` is `∫_{(0, 2]} dα = α(2+) − α(0+) = −1`. This
example exercises only the cut; the next one exercises the product-integral kernel. -/
example : prodIntDeriv (cutLeft 0 0) (cutReg (indLInf (Iio 1)) 0) 2 = -1 := by
  have h0 : BoundedVariationOn (⇑(0 : LInf ℝ)) univ := by
    rw [FunLike.coe_zero]; exact boundedVariationOn_const 0
  have hα : BoundedVariationOn (⇑(indLInf (Iio 1))) univ :=
    boundedVariationOn_indLInf (Or.inr (Or.inr ⟨1, rfl⟩))
  have hP : ∀ s, prodIntFrom 0 s = oneLInf := fun s => by
    rw [prodIntFrom, cutLeft_zero, prodInt_zero]
  rw [prodIntFromDeriv_apply h0 hα]
  have hl : ∀ u, leftLim (⇑oneLInf) u = 1 := fun u => by
    rw [coe_oneLInf]; exact leftLim_eq_of_tendsto tendsto_const_nhds
  rw [stieltjesInt_congr_fun (g' := fun _ => 1) fun u _ => by
    simp only [hP]; rw [hl, coe_oneLInf, mul_one]]
  have := isFiniteMeasure_variation hα
  have h2 : rightLim (⇑(indLInf (Iio 1))) 2 = 0 := by
    rw [coe_indLInf]
    refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with x hx
    simp [indicator, show ¬ x < 1 by linarith [hx.1]]
  have h1 : rightLim (⇑(indLInf (Iio 1))) 0 = 1 := by
    rw [coe_indLInf]
    refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp [indicator, hx.2]
  rw [stieltjesInt_of_bv hα, VectorMeasure.setIntegral_const, hα.vectorMeasure_Ioc (by norm_num),
    h2, h1]
  norm_num

end NonVacuity

/-! ### Non-vacuity with a jump of the integrator -/

section NonVacuityJump

/-- The integrator `A = 2 · 1_{[1, ∞)}`, a single jump of size `2` at `1`. -/
private noncomputable def jumpIntegrator : LInf ℝ := linfOfFun fun t => if (1 : ℝ) ≤ t then 2 else 0

/-- The direction `α = 1_{[1/2, ∞)}`, a single jump of size `1` at `1/2`. -/
private noncomputable def jumpDirection : LInf ℝ :=
  linfOfFun fun t => if (1 / 2 : ℝ) ≤ t then 1 else 0

private theorem jumpIntegrator_eq (t : ℝ) :
    jumpIntegrator t = 0 + ∑ s ∈ ({1} : Finset ℝ) with s ≤ t, (fun _ => (2 : ℝ)) s := by
  rw [jumpIntegrator, linfOfFun_apply (M := 2) (fun u => by split_ifs <;> norm_num)]
  by_cases h : (1 : ℝ) ≤ t <;> simp [h, Finset.filter_singleton]

private theorem jumpDirection_eq (t : ℝ) :
    jumpDirection t = 0 + ∑ s ∈ ({1 / 2} : Finset ℝ) with s ≤ t, (fun _ => (1 : ℝ)) s := by
  rw [jumpDirection, linfOfFun_apply (M := 1) (fun u => by split_ifs <;> norm_num)]
  by_cases h : (2⁻¹ : ℝ) ≤ t <;> simp [h, Finset.filter_singleton]

private theorem bv_jumpIntegrator : BoundedVariationOn (⇑jumpIntegrator) univ := by
  have : ⇑jumpIntegrator = fun t => 0 + ∑ s ∈ ({1} : Finset ℝ) with s ≤ t, (fun _ => (2 : ℝ)) s :=
    funext jumpIntegrator_eq
  rw [this]; exact boundedVariationOn_pureJump _ _ _

private theorem bv_jumpDirection : BoundedVariationOn (⇑jumpDirection) univ := by
  have : ⇑jumpDirection =
      fun t => 0 + ∑ s ∈ ({1 / 2} : Finset ℝ) with s ≤ t, (fun _ => (1 : ℝ)) s :=
    funext jumpDirection_eq
  rw [this]; exact boundedVariationOn_pureJump _ _ _

/-- The forward equation for the jump integrator: `φ(A)(s, u] = 1 + [1 ∈ (s, u]] · 2 φ(A)(s, 1)`. -/
private theorem prodIntFrom_jumpIntegrator (s u : ℝ) :
    prodIntFrom jumpIntegrator s u =
      1 + if (1 : ℝ) ∈ Ioc s u then leftLim ⇑(prodIntFrom jumpIntegrator s) 1 * 2 else 0 := by
  classical
  rw [prodIntFrom_apply bv_jumpIntegrator, stieltjesInt_pureJump jumpIntegrator_eq
    measurableSet_Ioc]
  by_cases h : s < 1 ∧ (1 : ℝ) ≤ u <;> simp [h, Finset.filter_singleton, mem_Ioc]

private theorem prodIntFrom_jumpIntegrator_of_lt {s u : ℝ} (hu : u < 1) :
    prodIntFrom jumpIntegrator s u = 1 := by
  have h : (1 : ℝ) ∉ Ioc s u := fun h => absurd h.2 (not_le.2 hu)
  simp [prodIntFrom_jumpIntegrator, h]

private theorem leftLim_prodIntFrom_jumpIntegrator {s x : ℝ} (hx : x ≤ 1) :
    leftLim ⇑(prodIntFrom jumpIntegrator s) x = 1 := by
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < x)
  exact (prodIntFrom_jumpIntegrator_of_lt (hu.trans_le hx)).symm

/-- **A derivative through the product-integral kernel**: for the integrator `A = 2 · 1_{[1, ∞)}`
(a jump inside `(0, 2]`), `s = 0` and the direction `α = 1_{[1/2, ∞)}`, the derivative of
`A ↦ φ(A)(0, ·]` at `t = 2` is `φ(A)(0, 1/2) φ(A)(1/2, 2] = 1 · (1 + 2) = 3`. -/
example : prodIntDeriv (cutLeft jumpIntegrator 0) (cutReg jumpDirection 0) 2 = 3 := by
  classical
  rw [prodIntFromDeriv_apply bv_jumpIntegrator bv_jumpDirection,
    stieltjesInt_pureJump jumpDirection_eq measurableSet_Ioc]
  have hmem : (1 / 2 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num, by norm_num⟩
  simp only [Finset.filter_singleton, hmem, ite_true, Finset.sum_singleton, mul_one]
  have h1 : (1 : ℝ) ∈ Ioc (1 / 2) 2 := ⟨by norm_num, by norm_num⟩
  rw [leftLim_prodIntFrom_jumpIntegrator (by norm_num), prodIntFrom_jumpIntegrator,
    leftLim_prodIntFrom_jumpIntegrator le_rfl]
  simp only [h1, ite_true]
  norm_num

end NonVacuityJump

end EmpiricalProcess
