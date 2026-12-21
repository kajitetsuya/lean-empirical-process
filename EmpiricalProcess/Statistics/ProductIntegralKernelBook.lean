/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegralKernel

/-!
# Lemma 3.10.32 under the book's hypotheses, and the book's display of Problem 3.10.8

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Lemma 3.10.32 (p. 539) and Problem 3.10.8 (p. 546). The book works on `D[0, b]`: the integrator
`A` and the direction `α` are cadlag on `[0, b]`, the product integral is over `(0, t]`, and the
derivative is `φ'_A(α)(t) = ∫_{(0, t]} φ(A)(0, u) φ(A)(u, t] dα(u)`, the integral defined by the
display of Problem 3.10.8 when `α` is of unbounded variation. In the library, functions live on
`ℝ`; the book's setting is that of functions that are constant on `(−∞, s]` and right-continuous
at `s` (with `s = 0`).

## Main declarations

* `variation_Iic_eq_zero_of_const`: a function of bounded variation that is constant on
  `(−∞, s]` and right-continuous at `s` has `|dD|(−∞, s] = 0`.
* `prodInt_eq_one_of_const`, `prodIntDeriv_eq_zero_of_const`: under these hypotheses on `A` and
  `α`, `φ(A)(s) = 1` and `φ'_A(α)(s) = 0`.
* **`prodIntDeriv_eq_prodIntKernelIbp_of_const`**: Lemma 3.10.32 in the book's normalization,
  `φ'_A(α)(t) = ∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)` for every regulated `α` (the integral by
  parts, `prodIntKernelIbp`), with no hypothesis `φ(A)(s) = 1`, `φ'_A(α)(s) = 0` left.
* `prodIntKernelBook A s t h`: the right side of the display of Problem 3.10.8 with `B = A`
  (lower end `s` for the book's `0`), the double integral over `s < v < r ≤ t` written as an
  iterated integral with inner variable `r`.
* **`prodIntKernelBook_eq`**: for `h` right-continuous on `[s, t]`, the book's display is
  `prodIntKernelIbp A s t h + h(s) φ(A)(s, t]`. So the display agrees with the integral
  `∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dh(u)` exactly when `h(s) φ(A)(s, t] = 0`, in particular when
  `h(s) = 0`.
* `stieltjesInt_eq_prodIntKernelBook_sub`: for `h` of bounded variation, the Stieltjes integral is
  the book's display minus `h(s) φ(A)(s, t]`.
* **`prodIntDeriv_eq_prodIntKernelBook_sub`** and **`prodIntDeriv_eq_prodIntKernelBook`**:
  Lemma 3.10.32 with the book's own display, corrected by `− α(s) φ(A)(s, t]`, and without
  correction when `α(s) = 0`.

## Deviations and generality

* `A` is any function of bounded variation on `ℝ` and `α` any bounded regulated function on `ℝ`,
  both constant on `(−∞, s]` and right-continuous at `s`; right-continuity of `α` elsewhere is
  needed only to compare with the book's display (which uses `h(t)`, `h(v)` where the library
  uses `h(t+)`, `h(v+)`).
* **Correction to the book**: the display of Problem 3.10.8 equals the integral
  `∫_{(0, t]} … dh` only when `h(0) φ(A)(0, t] = 0`, for instance when `h(0) = 0` (for
  `A = B = 0` it reads `h(t)`, while the integral is `h(t) − h(0)`). Lemma 3.10.32 with the
  display read literally holds for directions with `α(0) = 0`; in general the derivative is the
  display minus `α(0) φ(A)(0, t]`. Under the hypotheses on `A`, `φ(A)(0, t] = φ(A)(t)`
  (`prodIntFrom_eq_prodInt` with `variation_Iic_eq_zero_of_const`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function

section Normalization

variable {D : ℝ → ℝ}

/-- A function of bounded variation that is constant on `(−∞, s]` and right-continuous at `s`
puts no variation on `(−∞, s]`. -/
theorem variation_Iic_eq_zero_of_const (hD : BoundedVariationOn D univ) {s c : ℝ}
    (hc : ∀ x ≤ s, D x = c) (hr : Tendsto D (𝓝[>] s) (𝓝 c)) :
    hD.vectorMeasure.variation (Iic s) = 0 := by
  refine le_antisymm ((hD.variation_vectorMeasure_Iic_le).trans ?_) bot_le
  have h0 : eVariationOn D (Iio s) = 0 := eVariationOn.constant_on (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hc x (le_of_lt hx), hc y (le_of_lt hy)])
  have hR : rightLim D s = c := rightLim_eq_of_tendsto hr
  have hL : leftLim D s = c := by
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < s)
    exact (hc x hx.le).symm
  rw [h0, hR, hL, sub_self, eNorm_zero, add_zero]

variable {A : LInf ℝ}

/-- If `|dA|(−∞, s] = 0`, then `φ(A) = 1` on `(−∞, s]`. -/
theorem prodInt_eq_one_of_variation_Iic (hA : BoundedVariationOn (⇑A) univ) {s : ℝ}
    (h : hA.vectorMeasure.variation (Iic s) = 0) {t : ℝ} (hts : t ≤ s) : prodInt A t = 1 := by
  have := isFiniteMeasure_variation hA
  have h' : hA.vectorMeasure.variation.real (Iic t) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine (measureReal_mono (Iic_subset_Iic.2 hts)).trans ?_
    rw [measureReal_def, h, ENNReal.toReal_zero]
  have hb := abs_stieltjesInt_le_measureReal (Iic t) hA
    (f := leftLim ⇑(prodInt A)) (abs_leftLim_le (abs_apply_le_norm (prodInt A)))
  rw [h', mul_zero, abs_nonpos_iff] at hb
  rw [prodInt_apply hA t, hb, add_zero]

/-- A Stieltjes integral over a set of zero variation vanishes. -/
theorem stieltjesInt_eq_zero_of_variation (hD : BoundedVariationOn D univ) {E : Set ℝ}
    (h : hD.vectorMeasure.variation E = 0) {f : ℝ → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    stieltjesInt E f D = 0 := by
  have hb := abs_stieltjesInt_le_measureReal E hD hc
  rw [measureReal_def, h, ENNReal.toReal_zero, mul_zero, abs_nonpos_iff] at hb
  exact hb

/-- **The book's normalization of the product integral**: if `A` is constant on `(−∞, s]` and
right-continuous at `s`, then `φ(A)(s) = 1`. -/
theorem prodInt_eq_one_of_const (hA : BoundedVariationOn (⇑A) univ) {s : ℝ}
    (hc : ∀ x ≤ s, A x = A s) (hr : Tendsto (⇑A) (𝓝[>] s) (𝓝 (A s))) : prodInt A s = 1 :=
  prodInt_eq_one_of_variation_Iic hA (variation_Iic_eq_zero_of_const hA hc hr) le_rfl

/-- **The book's normalization of the derivative**: if `A` (of bounded variation) and the
regulated direction `α` are constant on `(−∞, s]` and right-continuous at `s`, then
`φ'_A(α)(s) = 0`. -/
theorem prodIntDeriv_eq_zero_of_const (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : α ∈ regLInf) {s : ℝ} (hAc : ∀ x ≤ s, A x = A s)
    (hAr : Tendsto (⇑A) (𝓝[>] s) (𝓝 (A s))) (hαc : ∀ x ≤ s, α x = α s)
    (hαr : Tendsto (⇑α) (𝓝[>] s) (𝓝 (α s))) : prodIntDeriv A α s = 0 := by
  have := isFiniteMeasure_variation hA
  have hv := variation_Iic_eq_zero_of_const hA hAc hAr
  set P := prodInt A with hPdef
  have hP1 : ∀ x ≤ s, P x = 1 := fun x hx => prodInt_eq_one_of_variation_Iic hA hv hx
  set W := prodIntLeft A with hWdef
  have hWbv : BoundedVariationOn (⇑W) univ := boundedVariationOn_prodIntLeft hA
  have hWc : ⇑W = leftLim ⇑P := coe_prodIntLeft A
  -- `W = 1` on `(−∞, s]`
  have hW1 : ∀ x ≤ s, W x = 1 := fun x hx => by
    rw [hWc]
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    exact (hP1 y (hy.le.trans hx)).symm
  -- `W(x) → 1` as `x ↓ s`
  have hPm : Measurable (leftLim ⇑P) := measurable_leftLim_of_mem_regLInf (prodInt_mem_regLInf hA)
  have hPb : ∀ x, |leftLim (⇑P) x| ≤ ‖P‖ := abs_leftLim_le (abs_apply_le_norm _)
  have hWr : Tendsto (⇑W) (𝓝[>] s) (𝓝 1) := by
    have hWx : ∀ x, W x = 1 + stieltjesInt (Iio x) (leftLim ⇑P) A := fun x => by
      rw [hWc]
      exact leftLim_eq_of_eq_const_add_stieltjesInt_Iic hA hPm hPb (prodInt_apply hA) x
    have hbd : ∀ x, s < x → |W x - 1| ≤
        ‖P‖ * hA.vectorMeasure.variation.real (Ioc s x) := fun x hx => by
      rw [hWx, add_sub_cancel_left]
      refine (abs_stieltjesInt_le_measureReal (Iio x) hA hPb).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (measureReal_mono (show Iio x ⊆ Iic s ∪ Ioc s x from fun y hy => by
        rcases le_or_gt y s with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (mem_Iio.1 hy).le⟩)).trans ?_
      refine (measureReal_union_le _ _).trans ?_
      rw [measureReal_def, hv, ENNReal.toReal_zero, zero_add]
    have hlim : Tendsto (fun x => ‖P‖ * hA.vectorMeasure.variation.real (Ioc s x)) (𝓝[>] s)
        (𝓝 0) := by
      simpa using (tendsto_measureReal_Ioc_nhdsGT (ν := hA.vectorMeasure.variation) s).const_mul
        ‖P‖
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ hlim)
    filter_upwards [self_mem_nhdsWithin] with x (hx : s < x)
    rw [Real.norm_eq_abs]
    exact hbd x hx
  have hWv := variation_Iic_eq_zero_of_const hWbv hW1 hWr
  -- the forcing term
  have hev : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ x ≤ s, f x = c) → Tendsto f atBot (𝓝 c) := fun f c hf =>
    tendsto_const_nhds.congr' (by
      filter_upwards [Iic_mem_atBot s] with x hx
      exact (hf x hx).symm)
  have hF : ibpDeriv true (⇑W) (s : WithTop ℝ) (⇑α) = 0 := by
    simp only [ibpDeriv, endVal, endFilter_coe, cutSet_coe, sideLim_true]
    rw [hWr.limUnder_eq, hαr.limUnder_eq, (hev _ 1 hW1).limUnder_eq,
      (hev _ (α s) hαc).limUnder_eq,
      stieltjesInt_eq_zero_of_variation hWbv hWv (abs_rightLim_le_norm hα)]
    ring
  have hV : volterraInt (⇑A) (⇑(prodIntDeriv A α)) s = 0 :=
    stieltjesInt_eq_zero_of_variation hA hv (abs_leftLim_le (abs_apply_le_norm _))
  rw [prodIntDeriv_apply hA hα s, hV, add_zero]
  exact hF

/-- **Lemma 3.10.32 in the book's normalization** (van der Vaart and Wellner (2023), p. 539): if
`A` is of bounded variation, `α` is bounded and regulated, both are constant on `(−∞, s]` and
right-continuous at `s` (the book's `D[0, b]` with `s = 0`), then for `s ≤ t`
`φ'_A(α)(t) = ∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)`, the integral defined by parts as in
Problem 3.10.8 (`prodIntKernelIbp`). No variation hypothesis on `α` is needed. Here
`prodIntDeriv A` is the Hadamard derivative of the product integral on `bvDom M` tangentially to
the regulated functions (`hadamardDiff_prodInt`). -/
theorem prodIntDeriv_eq_prodIntKernelIbp_of_const (hA : BoundedVariationOn (⇑A) univ)
    {α : LInf ℝ} (hα : α ∈ regLInf) {s t : ℝ} (hst : s ≤ t) (hAc : ∀ x ≤ s, A x = A s)
    (hAr : Tendsto (⇑A) (𝓝[>] s) (𝓝 (A s))) (hαc : ∀ x ≤ s, α x = α s)
    (hαr : Tendsto (⇑α) (𝓝[>] s) (𝓝 (α s))) :
    prodIntDeriv A α t = prodIntKernelIbp A s t α :=
  prodIntDeriv_eq_prodIntKernelIbp hA hα hst (prodInt_eq_one_of_const hA hAc hAr)
    (prodIntDeriv_eq_zero_of_const hA hα hAc hAr hαc hαr)

end Normalization

section BookDisplay

variable {A : LInf ℝ}

/-- **The display of Problem 3.10.8 with `B = A`** (van der Vaart and Wellner (2023), p. 546,
lower end `s` for the book's `0`): the right side of the display, the double integral over
`s < v < r ≤ t` written as an iterated integral with inner variable `r`,
`h(t) + ∫_{(s,t]} φ(A)(s, v) (h(t) − h(v)) dA(v) + ∫_{(s,t]} h(r−) φ(A)(r, t] dA(r)
+ ∫_{(s,t]} φ(A)(s, v) [∫_{(v,t]} (h(r−) − h(v)) φ(A)(r, t] dA(r)] dA(v)`,
with `φ(A)(s, v) = φ(A)(s, v−]`. It differs from the library's `prodIntKernelIbp` by
`h(s) φ(A)(s, t]` (`prodIntKernelBook_eq`). -/
noncomputable def prodIntKernelBook (A : LInf ℝ) (s t : ℝ) (h : ℝ → ℝ) : ℝ :=
  h t +
    stieltjesInt (Ioc s t) (fun v => leftLim ⇑(prodIntFrom A s) v * (h t - h v)) A +
    stieltjesInt (Ioc s t) (fun r => leftLim h r * prodIntFrom A r t) A +
    stieltjesInt (Ioc s t) (fun v => leftLim ⇑(prodIntFrom A s) v *
      stieltjesInt (Ioc v t) (fun r => (leftLim h r - h v) * prodIntFrom A r t) A) A

/-- **The book's display versus the integral** (Problem 3.10.8, p. 546): for `h` bounded,
regulated and right-continuous on `[s, t]`,
`(display) = ∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dh(u) + h(s) φ(A)(s, t]`, the integral defined by
parts (`prodIntKernelIbp`). The book's display thus implicitly takes `h(s) = 0`. -/
theorem prodIntKernelBook_eq (hA : BoundedVariationOn (⇑A) univ) {h : LInf ℝ} (hh : h ∈ regLInf)
    {s t : ℝ} (hst : s ≤ t) (hrc : ∀ x ∈ Icc s t, rightLim (⇑h) x = h x) :
    prodIntKernelBook A s t h = prodIntKernelIbp A s t h + h s * prodIntFrom A s t := by
  obtain ⟨hKm, ⟨cK, hKc⟩, -⟩ := prodIntFrom_left_spec hA t
  have hLm : Measurable (leftLim ⇑h) := measurable_leftLim_of_mem_regLInf hh
  have hLb : ∀ x, |leftLim (⇑h) x| ≤ ‖h‖ := abs_leftLim_le (abs_apply_le_norm h)
  have hIoc : ∀ v ∈ Ioc s t, rightLim (⇑h) v = h v := fun v hv => hrc v ⟨hv.1.le, hv.2⟩
  have ht : rightLim (⇑h) t = h t := hrc t ⟨hst, le_rfl⟩
  have hs : rightLim (⇑h) s = h s := hrc s ⟨le_rfl, hst⟩
  -- the third term
  have h3 : stieltjesInt (Ioc s t) (fun r => (leftLim (⇑h) r - h s) * prodIntFrom A r t) A =
      stieltjesInt (Ioc s t) (fun r => leftLim (⇑h) r * prodIntFrom A r t) A -
        h s * (prodIntFrom A s t - 1) := by
    have e : (fun r => (leftLim (⇑h) r - h s) * prodIntFrom A r t) =
        (fun r => leftLim (⇑h) r * prodIntFrom A r t) - (h s) • fun r => prodIntFrom A r t := by
      funext r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hLK : Measurable fun r => leftLim (⇑h) r * prodIntFrom A r t := hLm.mul hKm
    rw [e, stieltjesInt_sub measurableSet_Ioc hLK (hKm.const_smul _)
      (c := ‖h‖ * cK) (d := |h s| * cK)
      (fun r => by
        rw [abs_mul]; exact mul_le_mul (hLb r) (hKc r) (abs_nonneg _) (norm_nonneg _))
      (fun r => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hKc r) (abs_nonneg _)),
      stieltjesInt_smul, prodIntFrom_backward hA s t]
    ring
  -- rewrite the library's form with `h(·+) = h` on `[s, t]`
  have h2 : stieltjesInt (Ioc s t)
      (fun v => leftLim ⇑(prodIntFrom A s) v * (rightLim (⇑h) t - rightLim (⇑h) v)) A =
      stieltjesInt (Ioc s t) (fun v => leftLim ⇑(prodIntFrom A s) v * (h t - h v)) A :=
    stieltjesInt_congr_fun fun v hv => by simp only [ht, hIoc v hv]
  have h4 : stieltjesInt (Ioc s t) (fun v => leftLim ⇑(prodIntFrom A s) v *
      stieltjesInt (Ioc v t) (fun r => (leftLim (⇑h) r - rightLim (⇑h) v) *
        prodIntFrom A r t) A) A =
      stieltjesInt (Ioc s t) (fun v => leftLim ⇑(prodIntFrom A s) v *
        stieltjesInt (Ioc v t) (fun r => (leftLim (⇑h) r - h v) * prodIntFrom A r t) A) A :=
    stieltjesInt_congr_fun fun v hv => by simp only [hIoc v hv]
  have h3' : stieltjesInt (Ioc s t)
      (fun r => (leftLim (⇑h) r - rightLim (⇑h) s) * prodIntFrom A r t) A =
      stieltjesInt (Ioc s t) (fun r => (leftLim (⇑h) r - h s) * prodIntFrom A r t) A := by
    rw [hs]
  rw [prodIntKernelIbp, prodIntKernelBook, h2, h4, h3', h3, ht, hs]
  ring

/-- **The book's display for directions of bounded variation**: for `h` of bounded variation and
right-continuous on `[s, t]`, `∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dh(u) = (display) −
h(s) φ(A)(s, t]`; the two agree if and only if `h(s) φ(A)(s, t] = 0`. -/
theorem stieltjesInt_eq_prodIntKernelBook_sub (hA : BoundedVariationOn (⇑A) univ) {h : LInf ℝ}
    (hh : BoundedVariationOn (⇑h) univ) {s t : ℝ} (hst : s ≤ t)
    (hrc : ∀ x ∈ Icc s t, rightLim (⇑h) x = h x) :
    stieltjesInt (Ioc s t) (fun u => leftLim ⇑(prodIntFrom A s) u * prodIntFrom A u t) h =
      prodIntKernelBook A s t h - h s * prodIntFrom A s t := by
  rw [prodIntKernelBook_eq hA (BoundedVariationOn.isRegulated hh) hst hrc,
    stieltjesInt_eq_prodIntKernelIbp hA hh hst]
  ring

/-- **Lemma 3.10.32 with the book's display, corrected** (pp. 539, 546): under the hypotheses of
`prodIntDeriv_eq_prodIntKernelIbp_of_const`, and `α` right-continuous on `[s, t]`,
`φ'_A(α)(t) = (display of Problem 3.10.8 with h = α) − α(s) φ(A)(s, t]`. -/
theorem prodIntDeriv_eq_prodIntKernelBook_sub (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : α ∈ regLInf) {s t : ℝ} (hst : s ≤ t) (hAc : ∀ x ≤ s, A x = A s)
    (hAr : Tendsto (⇑A) (𝓝[>] s) (𝓝 (A s))) (hαc : ∀ x ≤ s, α x = α s)
    (hαr : Tendsto (⇑α) (𝓝[>] s) (𝓝 (α s))) (hrc : ∀ x ∈ Icc s t, rightLim (⇑α) x = α x) :
    prodIntDeriv A α t = prodIntKernelBook A s t α - α s * prodIntFrom A s t := by
  rw [prodIntDeriv_eq_prodIntKernelIbp_of_const hA hα hst hAc hAr hαc hαr,
    prodIntKernelBook_eq hA hα hst hrc]
  ring

/-- **Lemma 3.10.32 with the book's display** (pp. 539, 546), for directions with
`α(s) = 0`: under the hypotheses of `prodIntDeriv_eq_prodIntKernelIbp_of_const`, `α`
right-continuous on `[s, t]` and `α(s) = 0`,
`φ'_A(α)(t) = (display of Problem 3.10.8 with h = α)`. -/
theorem prodIntDeriv_eq_prodIntKernelBook (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : α ∈ regLInf) {s t : ℝ} (hst : s ≤ t) (hAc : ∀ x ≤ s, A x = A s)
    (hAr : Tendsto (⇑A) (𝓝[>] s) (𝓝 (A s))) (hαc : ∀ x ≤ s, α x = α s)
    (hαr : Tendsto (⇑α) (𝓝[>] s) (𝓝 (α s))) (hrc : ∀ x ∈ Icc s t, rightLim (⇑α) x = α x)
    (hα0 : α s = 0) : prodIntDeriv A α t = prodIntKernelBook A s t α := by
  rw [prodIntDeriv_eq_prodIntKernelBook_sub hA hα hst hAc hAr hαc hαr hrc, hα0, zero_mul,
    sub_zero]

end BookDisplay

/-! ### Non-vacuity, with a direction of unbounded variation

The direction is `α = Σ_k (k + 1)⁻¹ 1_{[1/(2k+3), 1/(2k+2))}`: bumps of height `1/(k + 1)`
accumulating at `0`. It is a uniform limit of step functions, hence regulated, it vanishes on
`(−∞, 0]` and is continuous at `0` (`|α(x)| ≤ 3x`), and its variation is at least the harmonic
series, so it is not of bounded variation. -/

section NonVacuity

private theorem bv_zero' : BoundedVariationOn (⇑(0 : LInf ℝ) : ℝ → ℝ) univ := by
  rw [FunLike.coe_zero]; exact boundedVariationOn_const 0

private theorem stieltjesInt_zeroLInf_integrator (E : Set ℝ) (f : ℝ → ℝ) :
    stieltjesInt E f (⇑(0 : LInf ℝ)) = 0 := by
  have h0 : bv_zero'.vectorMeasure = 0 := by
    refine VectorMeasure.ext_of_Icc _ _ fun a b hab => ?_
    have hr : rightLim (⇑(0 : LInf ℝ) : ℝ → ℝ) b = 0 := by
      rw [FunLike.coe_zero]
      exact rightLim_eq_of_tendsto tendsto_const_nhds
    have hl : leftLim (⇑(0 : LInf ℝ) : ℝ → ℝ) a = 0 := by
      rw [FunLike.coe_zero]
      exact leftLim_eq_of_tendsto tendsto_const_nhds
    rw [bv_zero'.vectorMeasure_Icc hab, hr, hl, sub_zero]; rfl
  rw [stieltjesInt_of_bv bv_zero', h0, VectorMeasure.restrict_zero,
    VectorMeasure.integral_zero_vectorMeasure]

/-- The bumps `[1/(2k+3), 1/(2k+2))`. -/
private noncomputable def harmBump (k : ℕ) : Set ℝ := Ico (1 / (2 * k + 3)) (1 / (2 * k + 2))

/-- The direction `Σ_k (k + 1)⁻¹ 1_{harmBump k}`. -/
private noncomputable def harmBumpFun (x : ℝ) : ℝ :=
  ∑' k : ℕ, (harmBump k).indicator (fun _ => 1 / ((k : ℝ) + 1)) x

private theorem pos_of_mem_bump {k : ℕ} {x : ℝ} (hx : x ∈ harmBump k) : 0 < x :=
  lt_of_lt_of_le (by positivity) hx.1

private theorem eq_of_mem_bump {j k : ℕ} {x : ℝ} (hj : x ∈ harmBump j) (hk : x ∈ harmBump k) :
    j = k := by
  have key : ∀ {j k : ℕ}, x ∈ harmBump j → x ∈ harmBump k → ¬ j < k := fun {j k} hj hk hjk => by
    have h1 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hjk
    have h2 : (1 : ℝ) / (2 * k + 2) ≤ 1 / (2 * j + 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact absurd (hj.1.trans' h2) (not_le.2 hk.2)
  rcases lt_trichotomy j k with h | h | h
  · exact absurd h (key hj hk)
  · exact h
  · exact absurd h (key hk hj)

private theorem harmBumpFun_of_mem {k : ℕ} {x : ℝ} (hx : x ∈ harmBump k) :
    harmBumpFun x = 1 / ((k : ℝ) + 1) := by
  rw [harmBumpFun, tsum_eq_single k fun j hj => indicator_of_notMem
    (fun h => hj (eq_of_mem_bump h hx)) _, indicator_of_mem hx]

private theorem harmBumpFun_of_notMem {x : ℝ} (hx : ∀ k, x ∉ harmBump k) : harmBumpFun x = 0 := by
  simp only [harmBumpFun, indicator_of_notMem (hx _), tsum_zero]

private theorem harmBumpFun_bounds (x : ℝ) :
    0 ≤ harmBumpFun x ∧ harmBumpFun x ≤ 1 ∧ harmBumpFun x ≤ 3 * max x 0 := by
  by_cases h : ∃ k, x ∈ harmBump k
  · obtain ⟨k, hk⟩ := h
    rw [harmBumpFun_of_mem hk]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨by positivity, (div_le_one (by positivity)).2 (by linarith), ?_⟩
    have h3 : 1 / ((k : ℝ) + 1) ≤ 3 * (1 / (2 * k + 3)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left (hk.1.trans (le_max_left _ _)) (by norm_num))
  · push Not at h
    rw [harmBumpFun_of_notMem h]
    exact ⟨le_rfl, zero_le_one, by positivity⟩

private theorem abs_bumpFun_le (x : ℝ) : |harmBumpFun x| ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := harmBumpFun_bounds x
  rw [abs_of_nonneg h0]; exact h1

/-- The direction as an element of `ℓ^∞(ℝ)`. -/
private noncomputable def harmBumpDir : LInf ℝ := linfOfFun harmBumpFun

private theorem coe_bumpDir : ⇑harmBumpDir = harmBumpFun :=
  funext (linfOfFun_apply abs_bumpFun_le)

/-- The partial sums, step functions. -/
private noncomputable def harmBumpPartial (N : ℕ) : LInf ℝ :=
  ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) •
    (indLInf (Iio (1 / (2 * (k : ℝ) + 2))) - indLInf (Iio (1 / (2 * (k : ℝ) + 3))))

private theorem harmBumpPartial_mem (N : ℕ) : harmBumpPartial N ∈ stepSpan :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.sub_mem _
    (indLInf_mem_stepSpan (Or.inr (Or.inr ⟨_, rfl⟩)))
    (indLInf_mem_stepSpan (Or.inr (Or.inr ⟨_, rfl⟩))))

private theorem harmBumpPartial_apply (N : ℕ) (x : ℝ) :
    harmBumpPartial N x =
      ∑ k ∈ Finset.range N, (harmBump k).indicator (fun _ => 1 / ((k : ℝ) + 1)) x := by
  rw [harmBumpPartial, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FunLike.coe_smul, FunLike.coe_sub, coe_indLInf, coe_indLInf, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  have hab : (1 : ℝ) / (2 * k + 3) < 1 / (2 * k + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  by_cases h1 : x < 1 / (2 * k + 3)
  · rw [indicator_of_mem (show x ∈ Iio (1 / (2 * (k : ℝ) + 2)) from h1.trans hab),
      indicator_of_mem (show x ∈ Iio (1 / (2 * (k : ℝ) + 3)) from h1),
      indicator_of_notMem (show x ∉ harmBump k from fun h => absurd h.1 (not_le.2 h1))]
    simp
  · push Not at h1
    rw [indicator_of_notMem (show x ∉ Iio (1 / (2 * (k : ℝ) + 3)) from not_lt.2 h1)]
    by_cases h2 : x < 1 / (2 * k + 2)
    · rw [indicator_of_mem (show x ∈ Iio (1 / (2 * (k : ℝ) + 2)) from h2),
        indicator_of_mem (show x ∈ harmBump k from ⟨h1, h2⟩)]
      simp
    · rw [indicator_of_notMem (show x ∉ Iio (1 / (2 * (k : ℝ) + 2)) from h2),
        indicator_of_notMem (show x ∉ harmBump k from fun h => h2 h.2)]
      simp

private theorem abs_bumpFun_sub_bumpPartial_le (N : ℕ) (x : ℝ) :
    |harmBumpFun x - harmBumpPartial N x| ≤ 1 / ((N : ℝ) + 1) := by
  rw [harmBumpPartial_apply]
  have hN : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  by_cases h : ∃ k, x ∈ harmBump k
  · obtain ⟨k, hk⟩ := h
    have hoff : ∀ j, j ≠ k → (harmBump j).indicator (fun _ => 1 / ((j : ℝ) + 1)) x = 0 :=
      fun j hj => indicator_of_notMem (fun h => hj (eq_of_mem_bump h hk)) _
    rw [harmBumpFun_of_mem hk]
    by_cases hkN : k < N
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkN) fun j _ hj => hoff j hj,
        indicator_of_mem hk, sub_self, abs_zero]
      exact hN.le
    · rw [Finset.sum_eq_zero fun j hj => hoff j (fun h => hkN (h ▸ Finset.mem_range.1 hj)),
        sub_zero, abs_of_pos (by positivity)]
      have : (N : ℝ) ≤ k := by exact_mod_cast not_lt.1 hkN
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · push Not at h
    rw [harmBumpFun_of_notMem h, Finset.sum_eq_zero fun j _ => indicator_of_notMem (h j) _,
      sub_zero, abs_zero]
    exact hN.le

private theorem harmBumpDir_mem_regLInf : harmBumpDir ∈ regLInf := by
  have hcl : harmBumpDir ∈ closure (stepSpan : Set (LInf ℝ)) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨harmBumpPartial N, harmBumpPartial_mem N, lt_of_le_of_lt ?_ hN⟩
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (by positivity) fun x => ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, coe_bumpDir]
    exact abs_bumpFun_sub_bumpPartial_le N x
  have h : harmBumpDir ∈ stepClosure := hcl
  rwa [stepClosure_eq_regLInf] at h

private theorem not_mem_bump_right (k j : ℕ) : (1 : ℝ) / (2 * k + 2) ∉ harmBump j := by
  intro h
  rcases lt_or_ge j k with hjk | hjk
  · have h1 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hjk
    have h2 : (1 : ℝ) / (2 * k + 2) < 1 / (2 * j + 3) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact absurd h.1 (not_le.2 h2)
  · have h1 : (k : ℝ) ≤ j := by exact_mod_cast hjk
    have h2 : (1 : ℝ) / (2 * j + 2) ≤ 1 / (2 * k + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact absurd h.2 (not_lt.2 h2)

/-- The direction is not of bounded variation: its variation dominates the harmonic series. -/
private theorem not_bv_bumpFun : ¬ BoundedVariationOn harmBumpFun univ := by
  intro hbv
  set p : ℕ → ℝ := fun k => 1 / (2 * (k : ℝ) + 3) with hp
  set q : ℕ → ℝ := fun k => 1 / (2 * (k : ℝ) + 2) with hq
  have hpq : ∀ k, p k ≤ q k := fun k =>
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hfp : ∀ k, harmBumpFun (p k) = 1 / ((k : ℝ) + 1) := fun k =>
    harmBumpFun_of_mem ⟨le_rfl, one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hfq : ∀ k, harmBumpFun (q k) = 0 := fun k => harmBumpFun_of_notMem (not_mem_bump_right k)
  set U : ℕ → Set ℝ := fun N => ⋃ k ∈ Finset.range N, Icc (p k) (q k) with hU
  have hstep : ∀ N, ∑ k ∈ Finset.range N, ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
      eVariationOn harmBumpFun (U N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hUs : U (N + 1) = Icc (p N) (q N) ∪ U N := by
        simp only [hU, Finset.range_add_one, Finset.set_biUnion_insert]
      have hord : ∀ x ∈ Icc (p N) (q N), ∀ y ∈ U N, x ≤ y := by
        intro x hx y hy
        simp only [hU, mem_iUnion, Finset.mem_range] at hy
        obtain ⟨k, hk, hy⟩ := hy
        have h1 : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
        exact hx.2.trans ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hy.1)
      have he : ENNReal.ofReal (1 / ((N : ℝ) + 1)) ≤
          eVariationOn harmBumpFun (Icc (p N) (q N)) := by
        have := eVariationOn.edist_le harmBumpFun (s := Icc (p N) (q N))
          (left_mem_Icc.2 (hpq N)) (right_mem_Icc.2 (hpq N))
        rwa [hfp, hfq, edist_dist, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      rw [Finset.sum_range_succ, hUs, add_comm]
      exact (add_le_add he ih).trans (eVariationOn.add_le_union harmBumpFun hord)
  have hle : ∀ N, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤
      (eVariationOn harmBumpFun univ).toReal := fun N => by
    rw [← ENNReal.ofReal_le_iff_le_toReal hbv, ENNReal.ofReal_sum_of_nonneg
      fun k _ => by positivity]
    exact (hstep N).trans (eVariationOn.mono harmBumpFun (subset_univ _))
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (eVariationOn harmBumpFun univ).toReal).exists
  exact absurd (hle N) (not_le.2 hN)

private theorem harmBumpFun_of_nonpos {x : ℝ} (hx : x ≤ 0) : harmBumpFun x = 0 :=
  harmBumpFun_of_notMem fun _ h => absurd (pos_of_mem_bump h) (not_lt.2 hx)

private theorem tendsto_bumpFun_zero : Tendsto harmBumpFun (𝓝[>] 0) (𝓝 0) := by
  have h3 : Tendsto (fun x : ℝ => 3 * max x 0) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => 3 * max x 0) (𝓝 0) (𝓝 (3 * max 0 0)) :=
      ((continuous_id.max continuous_const).const_mul 3).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact squeeze_zero (fun x => (harmBumpFun_bounds x).1) (fun x => (harmBumpFun_bounds x).2.2) h3

/-- **A direction of unbounded variation**: for `A = 0`, `s = 0` and the regulated direction
`α = Σ_k (k + 1)⁻¹ 1_{[1/(2k+3), 1/(2k+2))}`, which is not of bounded variation, all hypotheses
of `prodIntDeriv_eq_prodIntKernelIbp_of_const` hold, and it gives
`φ'_0(α)(1/3) = α(1/3+) − α(0+) = 1`. -/
example : ¬ BoundedVariationOn (⇑harmBumpDir) univ ∧ prodIntDeriv 0 harmBumpDir (1 / 3) = 1 := by
  refine ⟨by rw [coe_bumpDir]; exact not_bv_bumpFun, ?_⟩
  have hAc : ∀ x ≤ (0 : ℝ), (0 : LInf ℝ) x = (0 : LInf ℝ) 0 := fun x _ => by simp
  have hAr : Tendsto (⇑(0 : LInf ℝ)) (𝓝[>] 0) (𝓝 ((0 : LInf ℝ) 0)) := by
    rw [FunLike.coe_zero]; exact tendsto_const_nhds
  have hαc : ∀ x ≤ (0 : ℝ), harmBumpDir x = harmBumpDir 0 := fun x hx => by
    rw [coe_bumpDir, harmBumpFun_of_nonpos hx, harmBumpFun_of_nonpos le_rfl]
  have hαr : Tendsto (⇑harmBumpDir) (𝓝[>] 0) (𝓝 (harmBumpDir 0)) := by
    rw [coe_bumpDir, harmBumpFun_of_nonpos le_rfl]; exact tendsto_bumpFun_zero
  rw [prodIntDeriv_eq_prodIntKernelIbp_of_const bv_zero' harmBumpDir_mem_regLInf (by norm_num) hAc
    hAr hαc hαr]
  simp only [prodIntKernelIbp, stieltjesInt_zeroLInf_integrator, add_zero]
  have h1 : rightLim (⇑harmBumpDir) (1 / 3) = 1 := by
    rw [coe_bumpDir]
    refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) / 3 < 1 / 2 by norm_num)] with x hx
    have hb : x ∈ harmBump 0 := by
      refine ⟨?_, ?_⟩
      · norm_num; linarith [hx.1]
      · norm_num; linarith [hx.2]
    rw [harmBumpFun_of_mem hb]
    norm_num
  have h0 : rightLim (⇑harmBumpDir) 0 = 0 := by
    rw [coe_bumpDir]; exact rightLim_eq_of_tendsto tendsto_bumpFun_zero
  rw [h1, h0, sub_zero]

/-- **Lemma 3.10.32 with the book's display, all hypotheses verified**: for `A = 0`,
`s = 0` and the continuous direction `α(x) = min (max x 0) 1` (constant on `(−∞, 0]`,
`α(0) = 0`), `φ'_0(α)(1) = (display of Problem 3.10.8) = α(1) = 1`. -/
example : prodIntDeriv 0 (linfOfFun fun x => min (max x 0) 1) 1 = 1 := by
  set f : ℝ → ℝ := fun x => min (max x 0) 1 with hf
  have hfb : ∀ x, |f x| ≤ 1 := fun x => abs_le.2 ⟨by
    simp only [hf]; exact le_min (by linarith [le_max_right x 0]) (by norm_num),
    min_le_right _ _⟩
  have hfc : Continuous f := (continuous_id.max continuous_const).min continuous_const
  have hcoe : ⇑(linfOfFun f) = f := funext (linfOfFun_apply hfb)
  have hzero : ∀ x ≤ (0 : ℝ), f x = 0 := fun x hx => by
    simp only [hf, max_eq_right hx, min_eq_left zero_le_one]
  have hreg : linfOfFun f ∈ regLInf := by
    rw [mem_regLInf, hcoe]
    refine isRegulated_of_continuous hfc ⟨0, tendsto_const_nhds.congr' ?_⟩
      ⟨1, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [Iic_mem_atBot 0] with x hx
      exact (hzero x hx).symm
    · filter_upwards [Ici_mem_atTop 1] with x (hx : 1 ≤ x)
      simp only [hf, max_eq_left (zero_le_one.trans hx), min_eq_right hx]
  have hAc : ∀ x ≤ (0 : ℝ), (0 : LInf ℝ) x = (0 : LInf ℝ) 0 := fun x _ => by simp
  have hAr : Tendsto (⇑(0 : LInf ℝ)) (𝓝[>] 0) (𝓝 ((0 : LInf ℝ) 0)) := by
    rw [FunLike.coe_zero]; exact tendsto_const_nhds
  have hαc : ∀ x ≤ (0 : ℝ), linfOfFun f x = linfOfFun f 0 := fun x hx => by
    rw [hcoe, hzero x hx, hzero 0 le_rfl]
  have hαr : Tendsto (⇑(linfOfFun f)) (𝓝[>] 0) (𝓝 (linfOfFun f 0)) := by
    rw [hcoe]; exact hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrc : ∀ x ∈ Icc (0 : ℝ) 1, rightLim (⇑(linfOfFun f)) x = linfOfFun f x := fun x _ => by
    rw [hcoe]; exact hfc.continuousAt.continuousWithinAt.rightLim_eq
  rw [prodIntDeriv_eq_prodIntKernelBook bv_zero' hreg zero_le_one hAc hAr hαc hαr hrc
    (by rw [hcoe]; exact hzero 0 le_rfl)]
  simp only [prodIntKernelBook, stieltjesInt_zeroLInf_integrator, add_zero]
  rw [hcoe]
  norm_num [hf]

/-- **The book's display without `h(0) = 0` is not the derivative**: for `A = 0`, `s = 0` and
the constant direction `h ≡ 1` (which satisfies all hypotheses of
`prodIntDeriv_eq_prodIntKernelIbp_of_const`), the display of Problem 3.10.8 gives `1`, while the
derivative `φ'_0(1)(1)` and the integral `∫_{(0, 1]} dh` are `0`. -/
example : prodIntKernelBook 0 0 1 oneLInf = 1 ∧ prodIntKernelIbp 0 0 1 oneLInf = 0 ∧
    prodIntDeriv 0 oneLInf 1 = 0 := by
  have hK : prodIntKernelIbp 0 0 1 oneLInf = 0 := by
    simp only [prodIntKernelIbp, stieltjesInt_zeroLInf_integrator, add_zero, coe_oneLInf]
    rw [rightLim_eq_of_tendsto tendsto_const_nhds, rightLim_eq_of_tendsto tendsto_const_nhds,
      sub_self]
  have hAc : ∀ x ≤ (0 : ℝ), (0 : LInf ℝ) x = (0 : LInf ℝ) 0 := fun x _ => by simp
  have hAr : Tendsto (⇑(0 : LInf ℝ)) (𝓝[>] 0) (𝓝 ((0 : LInf ℝ) 0)) := by
    rw [FunLike.coe_zero]; exact tendsto_const_nhds
  have hαc : ∀ x ≤ (0 : ℝ), oneLInf x = oneLInf 0 := fun x _ => by simp [coe_oneLInf]
  have hαr : Tendsto (⇑oneLInf) (𝓝[>] 0) (𝓝 (oneLInf 0)) := by
    rw [coe_oneLInf]; exact tendsto_const_nhds
  refine ⟨?_, hK, ?_⟩
  · simp only [prodIntKernelBook, stieltjesInt_zeroLInf_integrator, add_zero, coe_oneLInf]
  · rw [prodIntDeriv_eq_prodIntKernelIbp_of_const bv_zero' oneLInf_mem_regLInf zero_le_one hAc
      hAr hαc hαr, hK]

end NonVacuity

end EmpiricalProcess
