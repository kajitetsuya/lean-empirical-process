/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegralTwoParam

/-!
# The kernel form of the product-integral derivative for all regulated directions

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Lemma 3.10.32 (p. 539) and Problem 3.10.8 (p. 546). The derivative of the product integral
`φ(A)` at `A` in the direction `α` is
`φ'_A(α)(t) = ∫_{(0, t]} φ(A)(0, u) φ(A)(u, t] dα(u)`, where for `α` of unbounded variation the
integral is *defined* by the integration-by-parts formula of Problem 3.10.8, which involves only
integrals against `dA`. This file proves that formula for every bounded regulated direction `α`,
in a form valid for any lower end `s`.

## Main declarations

* `prodIntKernelIbp A s t h`: the right side of Problem 3.10.8 with `B = A`, i.e. the book's
  `∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dh(u)` defined by parts:
  `(h(t+) − h(s+)) + ∫_{(s,t]} φ(A)(s, v) (h(t+) − h(v+)) dA(v)
  + ∫_{(s,t]} (h(r−) − h(s+)) φ(A)(r, t] dA(r)
  + ∫_{(s,t]} φ(A)(s, v) [∫_{(v,t]} (h(r−) − h(v+)) φ(A)(r, t] dA(r)] dA(v)`.
* `stieltjesInt_eq_prodIntKernelIbp`: for `h` of bounded variation it is the Stieltjes integral
  `∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dh(u)` (Problem 3.10.8).
* `abs_prodIntKernelIbp_sub_le`: it is Lipschitz in `h` for the uniform norm on regulated `h`.
* `leftLim_prodInt_eq_mul`: `φ(A)(u−) = φ(A)(s) φ(A)(s, u)` for `s < u`.
* `prodIntDeriv_eq_mul_add_of_bv` and, for every regulated direction, **`prodIntDeriv_eq_mul_add`**:
  `φ'_A(α)(t) = φ(A)(s, t] φ'_A(α)(s) + φ(A)(s) ∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)` for
  `s ≤ t`, the integral by parts.
* `prodIntDeriv_eq_prodIntKernelIbp`: the book's form `φ'_A(α)(t) = ∫_{(s, t]} φ(A)(s, u)
  φ(A)(u, t] dα(u)` when `φ(A)(s) = 1` and `φ'_A(α)(s) = 0`.

## Proof strategy

For `α` of bounded variation, split the kernel integral
`φ'_A(α)(t) = ∫_{(−∞, t]} φ(A)(u−) φ(A)(u, t] dα(u)` (`prodIntDeriv_eq_stieltjesInt`) at `s`,
use multiplicativity on both pieces and Problem 3.10.8 on `(s, t]`. Both sides are Lipschitz in
`α` for the uniform norm on regulated directions, and step functions are dense in the regulated
functions (`stepClosure_eq_regLInf`), so the identity extends.

## Deviations and generality

* The book states Lemma 3.10.32 on `D[0, b]` with lower end `0`; here the directions are all
  bounded regulated functions on `ℝ` (the library's tangent set `regLInf`, which contains the
  constant extensions of `D[0, b]`), the integrator `A` is any function of bounded variation, and
  the lower end `s` is arbitrary, at the cost of the boundary term `φ(A)(s, t] φ'_A(α)(s)`.
* `h` enters through its one-sided limits `h(·+)` and `h(·−)` (the Stieltjes measure of `h` is
  that of `h(·+)`); for cadlag `h` these are `h` and `h(·−)`.
* The book's display implicitly takes `h(0) = 0` (for `A = 0` it reads `h(t) − h(0) = h(t)`);
  here `h(0)` is replaced by `h(s+)`, which makes the right side invariant under adding constants
  to `h`.
* The library's derivative `φ'_A(α)` is defined by the linearized Volterra equation with the
  forcing term integrated by parts (`prodIntDeriv`); that it agrees with the book's by-parts
  kernel definition for all regulated `α` is the content of `prodIntDeriv_eq_mul_add`.

## Formalized elsewhere

* The hypotheses `φ(A)(s) = 1`, `φ'_A(α)(s) = 0` of `prodIntDeriv_eq_prodIntKernelIbp` from
  `A`, `α` constant on `(−∞, s]` and right-continuous at `s`, the comparison with the book's
  display of Problem 3.10.8, and non-vacuity examples with all hypotheses verified, one with a
  direction of unbounded variation: `Statistics/ProductIntegralKernelIterated.lean`
  (`prodIntDeriv_eq_prodIntKernelIbp_of_const`, `prodIntKernelIter_eq`). The example below uses
  `α = arctan`, which is of bounded variation.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function Real

section Helpers

/-- A Lipschitz bound for Stieltjes integrals in the integrand. -/
theorem abs_stieltjesInt_sub_stieltjesInt_le {E : Set ℝ} (hE : MeasurableSet E) {f g D : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {c d ε : ℝ} (hfc : ∀ x, |f x| ≤ c)
    (hgd : ∀ x, |g x| ≤ d) (h : ∀ x, |f x - g x| ≤ ε) :
    |stieltjesInt E f D - stieltjesInt E g D| ≤ ε * (eVariationOn D univ).toReal := by
  rw [← stieltjesInt_sub hE hf hg hfc hgd]
  exact abs_stieltjesInt_le E h

/-- One-sided limits of a regulated element of `ℓ^∞(ℝ)` are bounded by its norm. -/
theorem abs_rightLim_le_norm {α : LInf ℝ} (hα : α ∈ regLInf) (x : ℝ) :
    |rightLim (⇑α) x| ≤ ‖α‖ := by
  obtain ⟨a, ha⟩ := (mem_regLInf.1 hα).right x
  rw [rightLim_eq_of_tendsto ha]
  exact le_of_tendsto ha.abs (Eventually.of_forall fun y => abs_apply_le_norm α y)

private theorem abs_sub_le_norm_sub (α β : LInf ℝ) (y : ℝ) : |α y - β y| ≤ ‖α - β‖ := by
  have := abs_apply_le_norm (α - β) y
  rwa [FunLike.coe_sub, Pi.sub_apply] at this

/-- `|α(x+) − β(x+)| ≤ ‖α − β‖` for regulated `α`, `β`. -/
theorem abs_rightLim_sub_le_norm {α β : LInf ℝ} (hα : α ∈ regLInf) (hβ : β ∈ regLInf) (x : ℝ) :
    |rightLim (⇑α) x - rightLim (⇑β) x| ≤ ‖α - β‖ := by
  obtain ⟨a, ha⟩ := (mem_regLInf.1 hα).right x
  obtain ⟨b, hb⟩ := (mem_regLInf.1 hβ).right x
  rw [rightLim_eq_of_tendsto ha, rightLim_eq_of_tendsto hb]
  exact le_of_tendsto (ha.sub hb).abs (Eventually.of_forall fun y => abs_sub_le_norm_sub α β y)

/-- `|α(x−) − β(x−)| ≤ ‖α − β‖` for regulated `α`, `β`. -/
theorem abs_leftLim_sub_le_norm {α β : LInf ℝ} (hα : α ∈ regLInf) (hβ : β ∈ regLInf) (x : ℝ) :
    |leftLim (⇑α) x - leftLim (⇑β) x| ≤ ‖α - β‖ := by
  obtain ⟨a, ha⟩ := (mem_regLInf.1 hα).left x
  obtain ⟨b, hb⟩ := (mem_regLInf.1 hβ).left x
  rw [leftLim_eq_of_tendsto ha, leftLim_eq_of_tendsto hb]
  exact le_of_tendsto (ha.sub hb).abs (Eventually.of_forall fun y => abs_sub_le_norm_sub α β y)

end Helpers

section Kernel

variable {A : LInf ℝ}

/-- **The kernel integral of Lemma 3.10.32 defined by parts** (van der Vaart and Wellner (2023),
Problem 3.10.8, p. 546, with `B = A`): the book's
`∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dh(u)`, written through integrals against `dA` only,
`(h(t+) − h(s+)) + ∫_{(s,t]} φ(A)(s, v) (h(t+) − h(v+)) dA(v)
+ ∫_{(s,t]} (h(r−) − h(s+)) φ(A)(r, t] dA(r)
+ ∫_{(s,t]} φ(A)(s, v) [∫_{(v,t]} (h(r−) − h(v+)) φ(A)(r, t] dA(r)] dA(v)`,
with `φ(A)(s, v) = φ(A)(s, v−]`. The book uses this as the definition when `h` is of unbounded
variation; for `h` of bounded variation it is the Stieltjes integral
(`stieltjesInt_eq_prodIntKernelIbp`).
The book's display implicitly takes `h(0) = 0` (for `A = 0` it reads `h(t) − h(0) = h(t)`);
here `h(0)` is replaced by `h(s+)`, which makes the right side invariant under adding constants
to `h`. -/
noncomputable def prodIntKernelIbp (A : LInf ℝ) (s t : ℝ) (h : ℝ → ℝ) : ℝ :=
  (rightLim h t - rightLim h s) +
    stieltjesInt (Ioc s t)
      (fun v => leftLim ⇑(prodIntFrom A s) v * (rightLim h t - rightLim h v)) A +
    stieltjesInt (Ioc s t) (fun r => (leftLim h r - rightLim h s) * prodIntFrom A r t) A +
    stieltjesInt (Ioc s t) (fun v => leftLim ⇑(prodIntFrom A s) v *
      stieltjesInt (Ioc v t) (fun r => (leftLim h r - rightLim h v) * prodIntFrom A r t) A) A

/-- **Problem 3.10.8 with `B = A`** (p. 546): for `h` of bounded variation and `s ≤ t`, the
by-parts expression is the Stieltjes integral `∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dh(u)`. -/
theorem stieltjesInt_eq_prodIntKernelIbp (hA : BoundedVariationOn (⇑A) univ) {h : ℝ → ℝ}
    (hh : BoundedVariationOn h univ) {s t : ℝ} (hst : s ≤ t) :
    stieltjesInt (Ioc s t) (fun u => leftLim ⇑(prodIntFrom A s) u * prodIntFrom A u t) h =
      prodIntKernelIbp A s t h :=
  stieltjesInt_prodIntFrom_mul_prodIntFrom_eq hA hA hh hst

/-- The left limit of the product integral through the two-parameter one:
`φ(A)(u−) = φ(A)(s) φ(A)(s, u)` for `s < u`. -/
theorem leftLim_prodInt_eq_mul (hA : BoundedVariationOn (⇑A) univ) {s u : ℝ} (hsu : s < u) :
    leftLim ⇑(prodInt A) u = prodInt A s * leftLim ⇑(prodIntFrom A s) u := by
  have hQbv := boundedVariationOn_prodIntFrom hA s
  refine leftLim_eq_of_tendsto (((hQbv.tendsto_leftLim u).const_mul (prodInt A s)).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hsu] with x hx
  exact (prodInt_eq_mul_prodIntFrom hA hx.1.le).symm

/-- **The derivative split at `s`, directions of bounded variation**: for `s ≤ t`,
`φ'_A(α)(t) = φ(A)(s, t] φ'_A(α)(s) + φ(A)(s) ∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)`. -/
theorem prodIntDeriv_eq_mul_add_of_bv (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : BoundedVariationOn (⇑α) univ) {s t : ℝ} (hst : s ≤ t) :
    prodIntDeriv A α t = prodIntFrom A s t * prodIntDeriv A α s +
      prodInt A s * prodIntKernelIbp A s t α := by
  obtain ⟨hKm, ⟨cK, hKc⟩, -⟩ := prodIntFrom_left_spec hA t
  have hPm := measurable_leftLim_of_mem_regLInf (prodInt_mem_regLInf hA)
  have hPb : ∀ x, |leftLim ⇑(prodInt A) x| ≤ ‖prodInt A‖ := abs_leftLim_le (abs_apply_le_norm _)
  have hgm : Measurable fun u => leftLim ⇑(prodInt A) u * prodIntFrom A u t := hPm.mul hKm
  have hgb : ∀ u, |leftLim ⇑(prodInt A) u * prodIntFrom A u t| ≤ ‖prodInt A‖ * cK := fun u => by
    rw [abs_mul]; exact mul_le_mul (hPb u) (hKc u) (abs_nonneg _) (norm_nonneg _)
  rw [prodIntDeriv_eq_stieltjesInt hA hα t, prodIntDeriv_eq_stieltjesInt hA hα s,
    ← Iic_union_Ioc_eq_Iic hst, stieltjesInt_union (Iic_disjoint_Ioc le_rfl) measurableSet_Iic
      measurableSet_Ioc hgm hgb]
  congr 1
  · rw [stieltjesInt_congr_fun (g' := (prodIntFrom A s t) •
        fun u => leftLim ⇑(prodInt A) u * prodIntFrom A u s) (fun u hu => by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [prodIntFrom_mul hA (mem_Iic.1 hu) hst]; ring),
      stieltjesInt_smul]
  · rw [stieltjesInt_congr_fun (g' := (prodInt A s) •
        fun u => leftLim ⇑(prodIntFrom A s) u * prodIntFrom A u t) (fun u hu => by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [leftLim_prodInt_eq_mul hA hu.1]; ring),
      stieltjesInt_smul, stieltjesInt_eq_prodIntKernelIbp hA hα hst]

/-- **The by-parts kernel integral is Lipschitz** in the direction, for the uniform norm on
regulated directions. -/
theorem abs_prodIntKernelIbp_sub_le (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ α β : LInf ℝ, α ∈ regLInf → β ∈ regLInf →
      |prodIntKernelIbp A s t α - prodIntKernelIbp A s t β| ≤ C * ‖α - β‖ := by
  obtain ⟨hKm, ⟨cK, hKc⟩, -⟩ := prodIntFrom_left_spec hA t
  have hcK : 0 ≤ cK := (abs_nonneg _).trans (hKc 0)
  set W := leftLim ⇑(prodIntFrom A s) with hWdef
  have hWm : Measurable W := measurable_leftLim_of_mem_regLInf (prodIntFrom_mem_regLInf hA s)
  set cW := ‖prodIntFrom A s‖ with hcW
  have hWb : ∀ x, |W x| ≤ cW := abs_leftLim_le (abs_apply_le_norm _)
  have hcW0 : 0 ≤ cW := norm_nonneg _
  set V := (eVariationOn (⇑A) univ).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨2 + 2 * cW * V + 2 * cK * V + 2 * cW * cK * V * V, by positivity,
    fun α β hα hβ => ?_⟩
  set δ := ‖α - β‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  -- one-sided limits: measurability, bounds, differences
  have hRm : ∀ γ : LInf ℝ, γ ∈ regLInf → Measurable (rightLim ⇑γ) := fun γ hγ => by
    simpa using measurable_sideLim_of_mem_regLInf hγ true
  have hLm : ∀ γ : LInf ℝ, γ ∈ regLInf → Measurable (leftLim ⇑γ) := fun γ hγ =>
    measurable_leftLim_of_mem_regLInf hγ
  have hRb : ∀ γ : LInf ℝ, γ ∈ regLInf → ∀ x, |rightLim (⇑γ) x| ≤ ‖γ‖ := fun γ hγ =>
    abs_rightLim_le_norm hγ
  have hLb : ∀ γ : LInf ℝ, ∀ x, |leftLim (⇑γ) x| ≤ ‖γ‖ := fun γ =>
    abs_leftLim_le (abs_apply_le_norm γ)
  have hRd := abs_rightLim_sub_le_norm hα hβ
  have hLd := abs_leftLim_sub_le_norm hα hβ
  -- the inner integral
  set I : LInf ℝ → ℝ → ℝ := fun γ v =>
    stieltjesInt (Ioc v t) (fun r => (leftLim (⇑γ) r - rightLim (⇑γ) v) * prodIntFrom A r t) A
    with hIdef
  have hin_m : ∀ γ : LInf ℝ, γ ∈ regLInf → ∀ v,
      Measurable fun r => (leftLim (⇑γ) r - rightLim (⇑γ) v) * prodIntFrom A r t :=
    fun γ hγ v => ((hLm γ hγ).sub measurable_const).mul hKm
  have hin_b : ∀ γ : LInf ℝ, γ ∈ regLInf → ∀ v r,
      |(leftLim (⇑γ) r - rightLim (⇑γ) v) * prodIntFrom A r t| ≤ 2 * ‖γ‖ * cK :=
    fun γ hγ v r => by
      rw [abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans (by linarith [hLb γ r, hRb γ hγ v])) (hKc r)
        (abs_nonneg _) (by positivity)
  have hI_b : ∀ γ : LInf ℝ, γ ∈ regLInf → ∀ v, |I γ v| ≤ 2 * ‖γ‖ * cK * V := fun γ hγ v =>
    abs_stieltjesInt_le _ (hin_b γ hγ v)
  have hI_m : ∀ γ : LInf ℝ, γ ∈ regLInf → Measurable (I γ) := by
    intro γ hγ
    have hLK : Measurable fun r => leftLim (⇑γ) r * prodIntFrom A r t := (hLm γ hγ).mul hKm
    have e : I γ = fun v => stieltjesInt (Ioc v t) (fun r => leftLim (⇑γ) r * prodIntFrom A r t) A
        - rightLim (⇑γ) v * stieltjesInt (Ioc v t) (fun r => prodIntFrom A r t) A := by
      funext v
      have hf : (fun r => (leftLim (⇑γ) r - rightLim (⇑γ) v) * prodIntFrom A r t) =
          (fun r => leftLim (⇑γ) r * prodIntFrom A r t) -
            (rightLim (⇑γ) v) • fun r => prodIntFrom A r t := by
        funext r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [hIdef]
      rw [hf, stieltjesInt_sub measurableSet_Ioc hLK (hKm.const_smul _)
        (c := ‖γ‖ * cK) (d := |rightLim (⇑γ) v| * cK)
        (fun r => by
          rw [abs_mul]; exact mul_le_mul (hLb γ r) (hKc r) (abs_nonneg _) (norm_nonneg _))
        (fun r => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hKc r) (abs_nonneg _)),
        stieltjesInt_smul]
    rw [e]
    exact (measurable_stieltjesInt_Ioc_left hA hLK (c := ‖γ‖ * cK)
      (fun r => by
        rw [abs_mul]; exact mul_le_mul (hLb γ r) (hKc r) (abs_nonneg _) (norm_nonneg _)) t).sub
      ((hRm γ hγ).mul (measurable_stieltjesInt_Ioc_left hA hKm hKc t))
  have hI_d : ∀ v, |I α v - I β v| ≤ 2 * δ * cK * V := fun v =>
    abs_stieltjesInt_sub_stieltjesInt_le measurableSet_Ioc (hin_m α hα v) (hin_m β hβ v)
      (hin_b α hα v) (hin_b β hβ v) fun r => by
        rw [← sub_mul, abs_mul]
        refine mul_le_mul ?_ (hKc r) (abs_nonneg _) (by positivity)
        have e : leftLim (⇑α) r - rightLim (⇑α) v - (leftLim (⇑β) r - rightLim (⇑β) v) =
            (leftLim (⇑α) r - leftLim (⇑β) r) - (rightLim (⇑α) v - rightLim (⇑β) v) := by ring
        rw [e]
        exact (abs_sub _ _).trans (by linarith [hLd r, hRd v])
  -- the four terms
  have h1 : |(rightLim (⇑α) t - rightLim (⇑α) s) - (rightLim (⇑β) t - rightLim (⇑β) s)| ≤
      2 * δ := by
    have e : (rightLim (⇑α) t - rightLim (⇑α) s) - (rightLim (⇑β) t - rightLim (⇑β) s) =
        (rightLim (⇑α) t - rightLim (⇑β) t) - (rightLim (⇑α) s - rightLim (⇑β) s) := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith [hRd t, hRd s])
  have h2 : |stieltjesInt (Ioc s t) (fun v => W v * (rightLim (⇑α) t - rightLim (⇑α) v)) A -
      stieltjesInt (Ioc s t) (fun v => W v * (rightLim (⇑β) t - rightLim (⇑β) v)) A| ≤
      cW * (2 * δ) * V := by
    have m1 : Measurable fun v => W v * (rightLim (⇑α) t - rightLim (⇑α) v) :=
      hWm.mul (measurable_const.sub (hRm α hα))
    have m2 : Measurable fun v => W v * (rightLim (⇑β) t - rightLim (⇑β) v) :=
      hWm.mul (measurable_const.sub (hRm β hβ))
    refine abs_stieltjesInt_sub_stieltjesInt_le measurableSet_Ioc m1 m2
      (c := cW * (2 * ‖α‖)) (d := cW * (2 * ‖β‖)) (fun v => ?_) (fun v => ?_) (fun v => ?_)
    · rw [abs_mul]
      exact mul_le_mul (hWb v) ((abs_sub _ _).trans (by linarith [hRb α hα t, hRb α hα v]))
        (abs_nonneg _) hcW0
    · rw [abs_mul]
      exact mul_le_mul (hWb v) ((abs_sub _ _).trans (by linarith [hRb β hβ t, hRb β hβ v]))
        (abs_nonneg _) hcW0
    · rw [← mul_sub, abs_mul]
      have e : rightLim (⇑α) t - rightLim (⇑α) v - (rightLim (⇑β) t - rightLim (⇑β) v) =
          (rightLim (⇑α) t - rightLim (⇑β) t) - (rightLim (⇑α) v - rightLim (⇑β) v) := by ring
      rw [e]
      exact mul_le_mul (hWb v) ((abs_sub _ _).trans (by linarith [hRd t, hRd v]))
        (abs_nonneg _) hcW0
  have h3 : |stieltjesInt (Ioc s t)
        (fun r => (leftLim (⇑α) r - rightLim (⇑α) s) * prodIntFrom A r t) A -
      stieltjesInt (Ioc s t)
        (fun r => (leftLim (⇑β) r - rightLim (⇑β) s) * prodIntFrom A r t) A| ≤
      2 * δ * cK * V :=
    abs_stieltjesInt_sub_stieltjesInt_le measurableSet_Ioc (hin_m α hα s) (hin_m β hβ s)
      (hin_b α hα s) (hin_b β hβ s) fun r => by
        rw [← sub_mul, abs_mul]
        refine mul_le_mul ?_ (hKc r) (abs_nonneg _) (by positivity)
        have e : leftLim (⇑α) r - rightLim (⇑α) s - (leftLim (⇑β) r - rightLim (⇑β) s) =
            (leftLim (⇑α) r - leftLim (⇑β) r) - (rightLim (⇑α) s - rightLim (⇑β) s) := by ring
        rw [e]
        exact (abs_sub _ _).trans (by linarith [hLd r, hRd s])
  have h4 : |stieltjesInt (Ioc s t) (fun v => W v * I α v) A -
      stieltjesInt (Ioc s t) (fun v => W v * I β v) A| ≤ cW * (2 * δ * cK * V) * V := by
    have m1 : Measurable fun v => W v * I α v := hWm.mul (hI_m α hα)
    have m2 : Measurable fun v => W v * I β v := hWm.mul (hI_m β hβ)
    refine abs_stieltjesInt_sub_stieltjesInt_le measurableSet_Ioc m1 m2
      (c := cW * (2 * ‖α‖ * cK * V)) (d := cW * (2 * ‖β‖ * cK * V))
      (fun v => ?_) (fun v => ?_) (fun v => ?_)
    · rw [abs_mul]; exact mul_le_mul (hWb v) (hI_b α hα v) (abs_nonneg _) hcW0
    · rw [abs_mul]; exact mul_le_mul (hWb v) (hI_b β hβ v) (abs_nonneg _) hcW0
    · rw [← mul_sub, abs_mul]; exact mul_le_mul (hWb v) (hI_d v) (abs_nonneg _) hcW0
  have e : prodIntKernelIbp A s t α - prodIntKernelIbp A s t β =
      ((rightLim (⇑α) t - rightLim (⇑α) s) - (rightLim (⇑β) t - rightLim (⇑β) s)) +
      (stieltjesInt (Ioc s t) (fun v => W v * (rightLim (⇑α) t - rightLim (⇑α) v)) A -
        stieltjesInt (Ioc s t) (fun v => W v * (rightLim (⇑β) t - rightLim (⇑β) v)) A) +
      (stieltjesInt (Ioc s t)
          (fun r => (leftLim (⇑α) r - rightLim (⇑α) s) * prodIntFrom A r t) A -
        stieltjesInt (Ioc s t)
          (fun r => (leftLim (⇑β) r - rightLim (⇑β) s) * prodIntFrom A r t) A) +
      (stieltjesInt (Ioc s t) (fun v => W v * I α v) A -
        stieltjesInt (Ioc s t) (fun v => W v * I β v) A) := by
    simp only [prodIntKernelIbp, hWdef, hIdef]; ring
  rw [e]
  calc _ ≤ 2 * δ + cW * (2 * δ) * V + 2 * δ * cK * V + cW * (2 * δ * cK * V) * V := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
    _ = (2 + 2 * cW * V + 2 * cK * V + 2 * cW * cK * V * V) * δ := by ring

/-- The derivative `α ↦ φ'_A(α)` is Lipschitz on the regulated directions. -/
theorem exists_norm_prodIntDeriv_sub_le (hA : BoundedVariationOn (⇑A) univ) :
    ∃ C, 0 ≤ C ∧ ∀ α β : LInf ℝ, α ∈ regLInf → β ∈ regLInf →
      ‖prodIntDeriv A α - prodIntDeriv A β‖ ≤ C * ‖α - β‖ := by
  have hW := boundedVariationOn_prodIntLeft hA
  have hWc := sideLim_prodIntLeft hA
  set CW := 2 * ‖prodIntLeft A‖ + (eVariationOn (⇑(prodIntLeft A)) univ).toReal with hCW
  obtain ⟨CA, hCA0, hCA⟩ := exists_norm_volterraSol_le hA
  have hF : ∀ α, α ∈ regLInf → ibpProc true (prodIntLeft A) α ∈ regLInf :=
    fun α hα => ibpProc_mem_regLInf hW hWc hα
  refine ⟨CA * CW, by positivity, fun α β hα hβ => ?_⟩
  rw [prodIntDeriv, prodIntDeriv, ← volterraSol_sub hA (hF α hα) (hF β hβ),
    ← ibpProc_sub hW hα hβ]
  refine (hCA _ (hF _ (regLInf.sub_mem hα hβ))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_ibpProc_le hW (regLInf.sub_mem hα hβ)) hCA0

/-- **The kernel form of the product-integral derivative for every regulated direction**
(van der Vaart and Wellner (2023), Lemma 3.10.32, p. 539, with the convention of
Problem 3.10.8, p. 546, for directions of unbounded variation): for `A` of bounded variation, `α`
bounded and regulated, and `s ≤ t`,
`φ'_A(α)(t) = φ(A)(s, t] φ'_A(α)(s) + φ(A)(s) ∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)`, the
integral defined by parts (`prodIntKernelIbp`). -/
theorem prodIntDeriv_eq_mul_add (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : α ∈ regLInf) {s t : ℝ} (hst : s ≤ t) :
    prodIntDeriv A α t = prodIntFrom A s t * prodIntDeriv A α s +
      prodInt A s * prodIntKernelIbp A s t α := by
  obtain ⟨CK, hCK0, hCK⟩ := abs_prodIntKernelIbp_sub_le hA s t
  obtain ⟨CD, hCD0, hCD⟩ := exists_norm_prodIntDeriv_sub_le hA
  set E : LInf ℝ → ℝ := fun β => prodIntDeriv A β t -
    (prodIntFrom A s t * prodIntDeriv A β s + prodInt A s * prodIntKernelIbp A s t β) with hEdef
  set C := CD + |prodIntFrom A s t| * CD + |prodInt A s| * CK with hC
  have hE0 : ∀ β ∈ stepSpan, E β = 0 := fun β hβ =>
    sub_eq_zero.2 (prodIntDeriv_eq_mul_add_of_bv hA (boundedVariationOn_of_mem_stepSpan hβ) hst)
  have hlip : ∀ β ∈ regLInf, |E α - E β| ≤ C * ‖α - β‖ := by
    intro β hβ
    have hpt : ∀ x, |prodIntDeriv A α x - prodIntDeriv A β x| ≤ CD * ‖α - β‖ := fun x =>
      (abs_sub_le_norm_sub _ _ x).trans (hCD α β hα hβ)
    have e : E α - E β = (prodIntDeriv A α t - prodIntDeriv A β t) -
        prodIntFrom A s t * (prodIntDeriv A α s - prodIntDeriv A β s) -
        prodInt A s * (prodIntKernelIbp A s t α - prodIntKernelIbp A s t β) := by
      simp only [hEdef]; ring
    rw [e]
    have hk := hCK α β hα hβ
    calc _ ≤ |prodIntDeriv A α t - prodIntDeriv A β t| +
          |prodIntFrom A s t| * |prodIntDeriv A α s - prodIntDeriv A β s| +
          |prodInt A s| * |prodIntKernelIbp A s t α - prodIntKernelIbp A s t β| := by
          rw [← abs_mul, ← abs_mul]
          exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ CD * ‖α - β‖ + |prodIntFrom A s t| * (CD * ‖α - β‖) +
          |prodInt A s| * (CK * ‖α - β‖) := by
          gcongr
          · exact hpt t
          · exact hpt s
      _ = C * ‖α - β‖ := by rw [hC]; ring
  have hα' : α ∈ stepClosure := by rw [stepClosure_eq_regLInf]; exact hα
  have hcl : α ∈ closure (stepSpan : Set (LInf ℝ)) := hα'
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have ht : Tendsto (fun n => C * ‖α - u n‖) atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul C
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [norm_sub_rev]
  have hle : ∀ n, |E α| ≤ C * ‖α - u n‖ := fun n => by
    have h := hlip (u n) (stepSpan_le_regLInf (hu n))
    rwa [hE0 _ (hu n), sub_zero] at h
  have h0 : |E α| ≤ 0 := ge_of_tendsto' ht hle
  have : E α = 0 := abs_nonpos_iff.1 h0
  exact sub_eq_zero.1 this

/-- **The book's form of Lemma 3.10.32** (p. 539): if `φ(A)(s) = 1` and `φ'_A(α)(s) = 0`, then
for every regulated `α` and `s ≤ t`, `φ'_A(α)(t) = ∫_{(s, t]} φ(A)(s, u) φ(A)(u, t] dα(u)`, the
integral by parts (`prodIntKernelIbp`). The two hypotheses express the book's normalization at
the lower end `0` of `D[0, b]`; they follow from `A` and `α` being constant on `(−∞, s]` and
right-continuous at `s` (`prodIntDeriv_eq_prodIntKernelIbp_of_const` in
`Statistics/ProductIntegralKernelIterated.lean`). -/
theorem prodIntDeriv_eq_prodIntKernelIbp (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : α ∈ regLInf) {s t : ℝ} (hst : s ≤ t) (hP : prodInt A s = 1)
    (hD : prodIntDeriv A α s = 0) :
    prodIntDeriv A α t = prodIntKernelIbp A s t α := by
  rw [prodIntDeriv_eq_mul_add hA hα hst, hP, hD, mul_zero, zero_add, one_mul]

end Kernel

/-! ### Non-vacuity -/

section NonVacuity

private theorem bv_zero : BoundedVariationOn (⇑(0 : LInf ℝ) : ℝ → ℝ) univ := by
  rw [FunLike.coe_zero]; exact boundedVariationOn_const 0

private theorem stieltjesInt_zero' (s : Set ℝ) (f : ℝ → ℝ) :
    stieltjesInt s f (⇑(0 : LInf ℝ)) = 0 := by
  have h0 : bv_zero.vectorMeasure = 0 := by
    refine VectorMeasure.ext_of_Icc _ _ fun a b hab => ?_
    have hr : rightLim (⇑(0 : LInf ℝ) : ℝ → ℝ) b = 0 := by
      rw [FunLike.coe_zero]
      exact rightLim_eq_of_tendsto tendsto_const_nhds
    have hl : leftLim (⇑(0 : LInf ℝ) : ℝ → ℝ) a = 0 := by
      rw [FunLike.coe_zero]
      exact leftLim_eq_of_tendsto tendsto_const_nhds
    rw [bv_zero.vectorMeasure_Icc hab, hr, hl, sub_zero]; rfl
  rw [stieltjesInt_of_bv bv_zero, h0, VectorMeasure.restrict_zero,
    VectorMeasure.integral_zero_vectorMeasure]

private theorem prodIntFrom_zero (s : ℝ) : prodIntFrom 0 s = oneLInf :=
  (eq_prodIntFrom bv_zero oneLInf_mem_regLInf fun t => by
    rw [stieltjesInt_zero', coe_oneLInf, add_zero]).symm

/-- The direction `α = arctan`, continuous with limits at `±∞`, hence regulated. -/
private noncomputable def exDir : LInf ℝ := linfOfFun Real.arctan

private theorem coe_exDir : ⇑exDir = Real.arctan :=
  funext (linfOfFun_apply (M := π / 2) fun t => (abs_lt.2 ⟨by
    linarith [Real.neg_pi_div_two_lt_arctan t], Real.arctan_lt_pi_div_two t⟩).le)

private theorem exDir_mem : exDir ∈ regLInf := by
  rw [mem_regLInf, coe_exDir]
  exact isRegulated_of_continuous Real.continuous_arctan
    ⟨_, tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot⟩
    ⟨_, tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop⟩

/-- At `A = 0` the kernel identity reads `φ'_0(α)(1) = φ'_0(α)(0) + α(1+) − α(0+)`; for
`α = arctan`, `φ'_0(α)(1) = φ'_0(α)(0) + π/4`. -/
example : prodIntDeriv 0 exDir 1 = prodIntDeriv 0 exDir 0 + π / 4 := by
  rw [prodIntDeriv_eq_mul_add bv_zero exDir_mem zero_le_one, prodIntFrom_zero, prodInt_zero,
    coe_oneLInf]
  simp only [prodIntKernelIbp, stieltjesInt_zero', add_zero, one_mul, coe_exDir]
  rw [(Real.continuous_arctan.continuousAt.continuousWithinAt).rightLim_eq,
    (Real.continuous_arctan.continuousAt.continuousWithinAt).rightLim_eq, Real.arctan_one,
    Real.arctan_zero, sub_zero]

end NonVacuity

end EmpiricalProcess
