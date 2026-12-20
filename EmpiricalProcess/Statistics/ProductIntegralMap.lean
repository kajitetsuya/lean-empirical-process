/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegral

/-!
# Differentiability of the product integral (van der Vaart and Wellner (2023), Lemma 3.10.32)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5, Lemma 3.10.32 (p. 539), with the encoding of `Statistics/ProductIntegral.lean`
(functions on `ℝ` in `ℓ^∞(ℝ)`, the product integral `prodInt` as the solution of the Volterra
equation `Y(t) = 1 + ∫_{(−∞, t]} Y(s−) dA(s)`).

## Main declarations

* `prodIntDeriv A α`, **the derivative**: the solution `Y'` of the linearized Volterra equation
  `Y'(t) = ∫_{(−∞, t]} φ(A)(s−) dα(s) + ∫_{(−∞, t]} Y'(s−) dA(s)` (`prodIntDeriv_apply`,
  `eq_prodIntDeriv`); the first integral is defined by parts (`ibpProc`, through the library's
  `ibpDeriv` with a left-continuous integrand), the unique uniformly continuous extension from the
  `α` of bounded variation, for which it is the Stieltjes integral
  (`ibpDeriv_prodIntLeft_of_bv`). It plays the role of the book's convention of Problem 3.10.8,
  which integrates the whole kernel by parts.
* **Lemma 3.10.32**: `hadamardDiff_prodInt`: for every `A`, `prodInt` on
  `bvDom M` (total variation at most `M`) is Hadamard differentiable at `A` tangentially to the
  bounded regulated functions `regLInf`, with continuous linear derivative `prodIntDeriv A`.
* The Duhamel equation in Volterra form, `prodInt_sub_eq_volterraSol`: `φ(B) − φ(A)` solves the
  Volterra equation driven by `B` with forcing term `t ↦ ∫_{(−∞, t]} φ(A)(s−) d(B − A)(s)`; and
  **uniform Lipschitz continuity** of `φ` on `BV_M`, `exists_norm_prodInt_sub_le` (p. 538:
  `‖φ(B) − φ(A)‖ ≤ C(M) ‖B − A‖` for all `A`, `B` of total variation at most `M`).
* Tools: `ibpProc` (`t ↦ ∫_{(−∞, t]} W dα` by parts) with `ibpProc_mem_regLInf` (it is
  regulated for regulated `α`), `mem_regLInf_of_lipschitzOn` (extension from the step functions
  by density), `boundedVariationOn_of_mem_stepSpan`, `prodIntLeft` (the left-continuous version
  `t ↦ φ(A)(t−)`).
* Non-vacuity: Lemma 3.10.32 at the discontinuous `A = 1_{(−∞, 0]}`.

## Proof

The book proves Lemma 3.10.32 through the Duhamel equation (Problem 3.10.7) and its
integration-by-parts form (Problem 3.10.8). Here the two-parameter product integral is avoided.
With `A_n = A + t_n α_n ∈ BV_M`, the error `E_n = (φ(A_n) − φ(A))/t_n − φ'_A(α)` solves the
Volterra equation driven by `A_n` with forcing term
`(∫_{(−∞, t]} φ(A)(s−) dα_n − ∫_{(−∞, t]} φ(A)(s−) dα) +
(∫_{(−∞, t]} φ'_A(α)(s−) dA_n − ∫_{(−∞, t]} φ'_A(α)(s−) dA)`
(from the three Volterra equations and integration by parts). The first difference is at most a
constant times `‖α_n − α‖` (`abs_ibpDeriv_le`); the second tends to zero uniformly in `t` by the
partition argument of Lemma 3.10.18 (`exists_stieltjesInt_sub_le_of_mem_stepClosure`, the
integrand `s ↦ φ'_A(α)(s−)` being regulated, `isRegulated_leftLim`). The resolvent bound
(`exists_norm_le_of_volterraStep_eq`), uniform over `BV_M`, gives `‖E_n‖ → 0`. This is the
book's argument with the Duhamel kernel replaced by the solution operator of the Volterra
equation.

## Deviations and generality

* No hypothesis on the point `A` (the book: `A ∈ BV_M[0, b]`): if `A` is not of bounded variation
  the derivative is `0` and the convergence clause is vacuous, since `A + t_n α_n ∈ BV_M` with
  `t_n α_n → 0` uniformly forces `∫ |dA| ≤ M` (lower semicontinuity of the variation,
  `eVariationOn_le_of_tendsto_bvDom`). No cadlag assumption is made on `A` or on the
  perturbations, which need only have total variation at most `M`.
* The tangent set is the space of bounded regulated functions `regLInf`, which contains the
  book's `D[0, b]` (cadlag functions, extended constantly); it is the uniform closure of the step
  functions (`stepClosure_eq_regLInf`).
* The derivative is characterized by the linearized Volterra equation. The book's formula
  `φ'_A(α)(t) = ∫_{(0, t]} φ(A)(0, u) φ(A)(u, t] dα(u)` is the variation-of-constants solution of
  that equation; for directions `α` of bounded variation this representation is
  `prodIntDeriv_eq_stieltjesInt` in `Statistics/ProductIntegralTwoParam.lean`.

## Formalized elsewhere

* The representation of the derivative as `∫_{(0, t]} φ(A)(0, u) φ(A)(u, t] dα(u)` for every
  regulated direction, the integral by parts as in Problem 3.10.8 for directions of unbounded
  variation: `prodIntDeriv_eq_mul_add` in `Statistics/ProductIntegralKernel.lean`. Also, in
  `Statistics/ProductIntegralTwoParam.lean`: the Duhamel equation with two-parameter product
  integrals (Problem 3.10.7), its integration-by-parts form (Problem 3.10.8), the forward and
  backward equations (Problem 3.10.6), the representation for `α` of bounded variation, and the
  explicit constant `2 (1 + e^M M)²` in the uniform Lipschitz bound on `BV_M`,
  `abs_prodInt_sub_prodInt_le`; the Lipschitz bound itself, without an explicit constant, is
  `exists_norm_prodInt_sub_le` here.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

section IntegrationByPartsProcess

/-- The step functions are of bounded variation. -/
theorem boundedVariationOn_of_mem_stepSpan {f : LInf ℝ} (hf : f ∈ stepSpan) :
    BoundedVariationOn (⇑f) univ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨E, hE, rfl⟩ := hf
    exact boundedVariationOn_indLInf hE
  | zero => rw [FunLike.coe_zero]; exact boundedVariationOn_const 0
  | add f g _ _ hf hg => rw [FunLike.coe_add]; exact boundedVariationOn_add hf hg
  | smul c f _ hf =>
    rw [FunLike.coe_smul]
    exact boundedVariationOn_const_mul c hf

/-- **Extension from the step functions**: a map `L` on `ℓ^∞(ℝ)` that is Lipschitz on `regLInf`
and sends step functions into `regLInf` sends `regLInf` into `regLInf` (the step functions are
dense in `regLInf`, `stepClosure_eq_regLInf`, and `regLInf` is closed). -/
theorem mem_regLInf_of_lipschitzOn {L : LInf ℝ → LInf ℝ} {C : ℝ}
    (hL : ∀ α β, α ∈ regLInf → β ∈ regLInf → ‖L α - L β‖ ≤ C * ‖α - β‖)
    (hS : ∀ α ∈ stepSpan, L α ∈ regLInf) {α : LInf ℝ} (hα : α ∈ regLInf) : L α ∈ regLInf := by
  have hα' : α ∈ stepClosure := by rw [stepClosure_eq_regLInf]; exact hα
  have hcl : α ∈ closure (stepSpan : Set (LInf ℝ)) := hα'
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  refine isClosed_regLInf.mem_of_tendsto (f := fun n => L (u n)) (b := atTop) ?_
    (Eventually.of_forall fun n => hS _ (hu n))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => C * ‖u n - α‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul C
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => hL _ _ (stepSpan_le_regLInf (hu n)) hα) h1

/-- The process `t ↦ ∫_{(−∞, t]} W dα`, the integral defined by parts (`ibpDeriv`), as an
element of `ℓ^∞(ℝ)`. -/
noncomputable def ibpProc (lc : Bool) (W α : LInf ℝ) : LInf ℝ :=
  linfOfFun fun t : ℝ => ibpDeriv lc W t α

variable {lc : Bool} {W : LInf ℝ}

theorem coe_ibpProc (hW : BoundedVariationOn (⇑W) univ) {α : LInf ℝ} (hα : α ∈ regLInf) :
    ⇑(ibpProc lc W α) = fun t : ℝ => ibpDeriv lc W t α :=
  funext (linfOfFun_apply fun t => abs_ibpDeriv_le hW hα (t : WithTop ℝ))

theorem ibpProc_add (hW : BoundedVariationOn (⇑W) univ) {α β : LInf ℝ} (hα : α ∈ regLInf)
    (hβ : β ∈ regLInf) : ibpProc lc W (α + β) = ibpProc lc W α + ibpProc lc W β := by
  refine lp.ext (funext fun t => ?_)
  rw [FunLike.coe_add, Pi.add_apply, coe_ibpProc hW (regLInf.add_mem hα hβ), coe_ibpProc hW hα,
    coe_ibpProc hW hβ]
  exact ibpDeriv_add hα hβ t

theorem ibpProc_smul (hW : BoundedVariationOn (⇑W) univ) {α : LInf ℝ} (hα : α ∈ regLInf)
    (c : ℝ) : ibpProc lc W (c • α) = c • ibpProc lc W α := by
  refine lp.ext (funext fun t => ?_)
  rw [FunLike.coe_smul, Pi.smul_apply, coe_ibpProc hW (regLInf.smul_mem c hα), coe_ibpProc hW hα,
    smul_eq_mul]
  exact ibpDeriv_smul hα c t

theorem ibpProc_sub (hW : BoundedVariationOn (⇑W) univ) {α β : LInf ℝ} (hα : α ∈ regLInf)
    (hβ : β ∈ regLInf) : ibpProc lc W (α - β) = ibpProc lc W α - ibpProc lc W β := by
  refine lp.ext (funext fun t => ?_)
  rw [FunLike.coe_sub, Pi.sub_apply, coe_ibpProc hW (regLInf.sub_mem hα hβ), coe_ibpProc hW hα,
    coe_ibpProc hW hβ]
  exact ibpDeriv_sub hα hβ t

theorem norm_ibpProc_le (hW : BoundedVariationOn (⇑W) univ) {α : LInf ℝ} (hα : α ∈ regLInf) :
    ‖ibpProc lc W α‖ ≤ (2 * ‖W‖ + (eVariationOn (⇑W) univ).toReal) * ‖α‖ :=
  lp.norm_le_of_forall_le (by positivity) fun t => by
    rw [coe_ibpProc hW hα, Real.norm_eq_abs]
    exact abs_ibpDeriv_le hW hα (t : WithTop ℝ)

/-- **The integral process `t ↦ ∫_{(−∞, t]} W dα` (by parts) of a regulated `α` is regulated**,
for `W` of bounded variation and right-continuous (`lc = false`) or left-continuous
(`lc = true`). For a step function `α` it is `t ↦ ∫_{(−∞, t]} W dα`, of bounded variation; the
general case follows by density (`mem_regLInf_of_lipschitzOn`). -/
theorem ibpProc_mem_regLInf (hW : BoundedVariationOn (⇑W) univ)
    (hWc : ∀ x, sideLim (!lc) (⇑W) x = W x) {α : LInf ℝ} (hα : α ∈ regLInf) :
    ibpProc lc W α ∈ regLInf := by
  refine mem_regLInf_of_lipschitzOn (L := ibpProc lc W)
    (C := 2 * ‖W‖ + (eVariationOn (⇑W) univ).toReal) (fun α β hα hβ => ?_) (fun α hα => ?_) hα
  · rw [← ibpProc_sub hW hα hβ]
    exact norm_ibpProc_le hW (regLInf.sub_mem hα hβ)
  · have hbv := boundedVariationOn_of_mem_stepSpan hα
    change IsRegulated _
    rw [coe_ibpProc hW (stepSpan_le_regLInf hα)]
    have e : (fun t : ℝ => ibpDeriv lc W t α) = fun t => stieltjesInt (Iic t) W α := by
      funext t
      rw [← cutSet_coe, stieltjesInt_eq_ibpDeriv hW hWc hbv]
    rw [e]
    exact BoundedVariationOn.isRegulated (boundedVariationOn_stieltjesInt_Iic hbv
      hW.measurable (abs_apply_le_norm W))

end IntegrationByPartsProcess

section Derivative

/-- The left-continuous version `t ↦ φ(A)(t−)` of the product integral, in `ℓ^∞(ℝ)`. -/
noncomputable def prodIntLeft (A : LInf ℝ) : LInf ℝ :=
  linfOfFun (leftLim ⇑(prodInt A))

variable {A : LInf ℝ}

theorem coe_prodIntLeft (A : LInf ℝ) : ⇑(prodIntLeft A) = leftLim ⇑(prodInt A) :=
  funext (linfOfFun_apply (abs_leftLim_le (abs_apply_le_norm _)))

theorem boundedVariationOn_prodIntLeft (hA : BoundedVariationOn (⇑A) univ) :
    BoundedVariationOn (⇑(prodIntLeft A)) univ := by
  rw [coe_prodIntLeft]; exact boundedVariationOn_leftLim_prodInt hA

theorem sideLim_prodIntLeft (hA : BoundedVariationOn (⇑A) univ) (x : ℝ) :
    sideLim (!true) (⇑(prodIntLeft A)) x = prodIntLeft A x := by
  rw [Bool.not_true, sideLim_false, coe_prodIntLeft]
  exact leftLim_leftLim_prodInt hA x

/-- **The derivative of the product integral** at `A` in the direction `α`: the solution `Y'` of
the linearized Volterra equation `Y'(t) = ∫_{(−∞, t]} φ(A)(s−) dα(s) + ∫_{(−∞, t]} Y'(s−) dA(s)`
(`prodIntDeriv_apply`), where the first integral is defined by parts (`ibpProc`: the unique
uniformly continuous extension from the `α` of bounded variation; it plays the role of the book's
convention of Problem 3.10.8, which integrates the whole kernel by parts). -/
noncomputable def prodIntDeriv (A α : LInf ℝ) : LInf ℝ :=
  volterraSol A (ibpProc true (prodIntLeft A) α)
theorem prodIntDeriv_mem_regLInf (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ}
    (hα : α ∈ regLInf) : prodIntDeriv A α ∈ regLInf :=
  volterraSol_mem_regLInf hA
    (ibpProc_mem_regLInf (boundedVariationOn_prodIntLeft hA) (sideLim_prodIntLeft hA) hα)

/-- **The linearized Volterra equation** solved by the derivative:
`φ'_A(α)(t) = ∫_{(−∞, t]} φ(A)(s−) dα(s) + ∫_{(−∞, t]} φ'_A(α)(s−) dA(s)`, the first integral by
parts. -/
theorem prodIntDeriv_apply (hA : BoundedVariationOn (⇑A) univ) {α : LInf ℝ} (hα : α ∈ regLInf)
    (t : ℝ) : prodIntDeriv A α t =
      ibpDeriv true (prodIntLeft A) t α + volterraInt A (prodIntDeriv A α) t := by
  have hF := ibpProc_mem_regLInf (boundedVariationOn_prodIntLeft hA) (sideLim_prodIntLeft hA) hα
  rw [prodIntDeriv, volterraSol_apply hA hF, coe_ibpProc (boundedVariationOn_prodIntLeft hA) hα]

/-- For `α` of bounded variation the forcing term of the linearized equation is the Stieltjes
integral `∫_{(−∞, t]} φ(A)(s−) dα(s)`. -/
theorem ibpDeriv_prodIntLeft_of_bv (hA : BoundedVariationOn (⇑A) univ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α univ) (t : ℝ) :
    ibpDeriv true (prodIntLeft A) t α = stieltjesInt (Iic t) (leftLim ⇑(prodInt A)) α := by
  rw [← coe_prodIntLeft, ← cutSet_coe, stieltjesInt_eq_ibpDeriv
    (boundedVariationOn_prodIntLeft hA) (sideLim_prodIntLeft hA) hα]

/-- **Uniqueness for the linearized equation**: every bounded regulated solution `Y'` of
`Y'(t) = ∫_{(−∞, t]} φ(A)(s−) dα(s) + ∫_{(−∞, t]} Y'(s−) dA(s)` is `φ'_A(α)`. -/
theorem eq_prodIntDeriv (hA : BoundedVariationOn (⇑A) univ) {α Y : LInf ℝ} (hα : α ∈ regLInf)
    (hY : Y ∈ regLInf)
    (h : ∀ t, Y t = ibpDeriv true (prodIntLeft A) t α + volterraInt A Y t) :
    Y = prodIntDeriv A α :=
  eq_volterraSol hA (ibpProc_mem_regLInf (boundedVariationOn_prodIntLeft hA)
    (sideLim_prodIntLeft hA) hα) hY fun t => by
      rw [coe_ibpProc (boundedVariationOn_prodIntLeft hA) hα]; exact h t

end Derivative

section Lemma31032

/-- The domain `BV_M` of Lemma 3.10.32: functions of total variation at most `M`. -/
def bvDom (M : ℝ) : Set (LInf ℝ) :=
  {A | eVariationOn (⇑A) univ ≤ ENNReal.ofReal M}

variable {A : LInf ℝ}

/-- **The point inherits the variation bound**: if `A + t_n h_n ∈ BV_M` with `t_n → 0` and `h_n`
convergent, then `∫ |dA| ≤ M` (lower semicontinuity of the total variation). -/
theorem eVariationOn_le_of_tendsto_bvDom {M : ℝ} {t : ℕ → ℝ} {h : ℕ → LInf ℝ} {h₀ : LInf ℝ}
    (ht0 : Tendsto t atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hdom : ∀ n, A + t n • h n ∈ bvDom M) : eVariationOn (⇑A) univ ≤ ENNReal.ofReal M := by
  have hconv : Tendsto (fun n => A + t n • h n) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).add (ht0.smul hh)
  by_contra hlt
  obtain ⟨n, hn⟩ := (eVariationOn.lowerSemicontinuous_aux (s := univ)
    (F := fun n => (⇑(A + t n • h n) : ℝ → ℝ)) (p := atTop)
    (fun x _ => tendsto_apply_of_tendsto_linf hconv x) (not_le.1 hlt)).exists
  exact absurd (hdom n) (not_le.2 hn)

/-- **Lemma 3.10.32** (van der Vaart and Wellner (2023), p. 539): for every `A`, the
product integral `φ = prodInt` on the domain `BV_M` (total variation at most `M`) is Hadamard
differentiable at `A` tangentially to the bounded regulated functions `regLInf`, with the
continuous linear derivative `α ↦ φ'_A(α)`, the solution of the linearized Volterra equation
(`prodIntDeriv_apply`). The proof uses the Volterra equations of `φ(A + t_n α_n)` and `φ(A)`
instead of the Duhamel equation: the difference quotient minus `φ'_A(α)` solves a Volterra
equation driven by `A + t_n α_n` whose forcing term tends to zero uniformly (integration by parts
and the partition argument of Lemma 3.10.18), and the resolvent bound
`exists_norm_le_of_volterraStep_eq`, uniform over `BV_M`, transfers this to the solution. If `A`
is not of bounded variation, the derivative is `0` and no admissible sequence exists
(`eVariationOn_le_of_tendsto_bvDom`). -/
theorem hadamardDiff_prodInt (M : ℝ) :
    HadamardDiff prodInt (bvDom M) A regLInf (prodIntDeriv A) := by
  by_cases hA : BoundedVariationOn (⇑A) univ
  swap
  · have h0 : prodIntDeriv A = fun _ => 0 :=
      funext fun α => by simp [prodIntDeriv, volterraSol, hA]
    rw [h0]
    refine ⟨continuousOn_const, ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩, ?_⟩
    intro t h α _ _ ht0 hh hdom
    exact absurd (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (eVariationOn_le_of_tendsto_bvDom ht0 hh hdom)) hA
  have hW := boundedVariationOn_prodIntLeft hA
  have hWc := sideLim_prodIntLeft hA
  set CW := 2 * ‖prodIntLeft A‖ + (eVariationOn (⇑(prodIntLeft A)) univ).toReal with hCW
  have hCW0 : 0 ≤ CW := by positivity
  obtain ⟨CA, hCA0, hCA⟩ := exists_norm_volterraSol_le hA
  have hF : ∀ α, α ∈ regLInf → ibpProc true (prodIntLeft A) α ∈ regLInf :=
    fun α hα => ibpProc_mem_regLInf hW hWc hα
  have hlip : ∀ α β, α ∈ regLInf → β ∈ regLInf →
      ‖prodIntDeriv A α - prodIntDeriv A β‖ ≤ CA * CW * ‖α - β‖ := by
    intro α β hα hβ
    rw [prodIntDeriv, prodIntDeriv, ← volterraSol_sub hA (hF α hα) (hF β hβ),
      ← ibpProc_sub hW hα hβ]
    refine (hCA _ (hF _ (regLInf.sub_mem hα hβ))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_ibpProc_le hW (regLInf.sub_mem hα hβ)) hCA0
  refine ⟨?_, ⟨fun α hα β hβ => ?_, fun c α hα => ?_⟩, ?_⟩
  · refine Metric.continuousOn_iff.2 fun α hα ε hε =>
      ⟨ε / (CA * CW + 1), by positivity, fun β hβ hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    calc ‖prodIntDeriv A β - prodIntDeriv A α‖ ≤ CA * CW * ‖β - α‖ := hlip β α hβ hα
      _ ≤ CA * CW * (ε / (CA * CW + 1)) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  · rw [prodIntDeriv, prodIntDeriv, prodIntDeriv, ibpProc_add hW hα hβ,
      volterraSol_add hA (hF α hα) (hF β hβ)]
  · rw [prodIntDeriv, prodIntDeriv, ibpProc_smul hW hα, volterraSol_smul hA (hF α hα)]
  · intro t h α hα ht ht0 hh hdom
    set M' := max M 0 with hM'
    have hM'0 : 0 ≤ M' := le_max_right _ _
    set VA := (eVariationOn (⇑A) univ).toReal with hVA
    have hVA0 : 0 ≤ VA := ENNReal.toReal_nonneg
    obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_volterraStep_eq M'
    have hY := prodInt_mem_regLInf hA
    have hY' := prodIntDeriv_mem_regLInf hA hα
    have hAr : A ∈ regLInf := BoundedVariationOn.isRegulated hA
    -- the left-continuous version of the derivative is regulated
    set Yl' := linfOfFun (leftLim ⇑(prodIntDeriv A α)) with hYl'
    have hYl'c : ⇑Yl' = leftLim ⇑(prodIntDeriv A α) :=
      funext (linfOfFun_apply (abs_leftLim_le (abs_apply_le_norm _)))
    have hYl's : Yl' ∈ stepClosure := by
      rw [stepClosure_eq_regLInf]
      change IsRegulated _
      rw [hYl'c]
      exact isRegulated_leftLim hY'
    have hBVn : ∀ n, BoundedVariationOn (⇑(A + t n • h n)) univ := fun n =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdom n)
    have hVn : ∀ n, (eVariationOn (⇑(A + t n • h n)) univ).toReal ≤ M' := fun n =>
      ENNReal.toReal_le_of_le_ofReal hM'0
        ((hdom n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have hhn : ∀ n, h n ∈ regLInf := fun n => by
      have e : h n = (t n)⁻¹ • ((A + t n • h n) - A) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht n), one_smul]
      rw [e]
      exact regLInf.smul_mem _ (regLInf.sub_mem (BoundedVariationOn.isRegulated (hBVn n)) hAr)
    have key : ∀ ε > 0, ∃ C' ≥ 0, ∀ n,
        ‖(t n)⁻¹ • (prodInt (A + t n • h n) - prodInt A) - prodIntDeriv A α‖ ≤
          C * (ε * (M' + VA) + C' * (|t n| * ‖h n‖) + CW * ‖h n - α‖) := by
      intro ε hε
      obtain ⟨C₀, hC₀⟩ := exists_stieltjesInt_sub_le_of_mem_stepClosure hYl's hε
      refine ⟨|C₀|, abs_nonneg _, fun n => ?_⟩
      set An := A + t n • h n with hAn
      have hYn := prodInt_mem_regLInf (hBVn n)
      have hAnr : An ∈ regLInf := BoundedVariationOn.isRegulated (hBVn n)
      set E := (t n)⁻¹ • (prodInt An - prodInt A) - prodIntDeriv A α with hEdef
      have hD1 : prodInt An - prodInt A ∈ regLInf := regLInf.sub_mem hYn hY
      have hE : E ∈ regLInf := regLInf.sub_mem (regLInf.smul_mem _ hD1) hY'
      set R := E - volterraLInf An E with hRdef
      have hR : R ∈ regLInf := regLInf.sub_mem hE (volterraLInf_mem_regLInf (hBVn n) hE)
      have hfix : volterraStep An R E = E := by
        rw [volterraStep, hRdef, sub_add_cancel]
      have h1 := hC An (hBVn n) (hVn n) R E hR hE hfix
      -- the integrator difference
      have hnA : ‖An - A‖ = |t n| * ‖h n‖ := by
        rw [hAn, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hibp : ∀ s : ℝ, volterraInt An (prodInt A) s - volterraInt A (prodInt A) s =
          t n * ibpDeriv true (prodIntLeft A) s (h n) := fun s => by
        have e1 : ∀ D : LInf ℝ, BoundedVariationOn (⇑D) univ →
            volterraInt D (prodInt A) s = ibpDeriv true (prodIntLeft A) s D := fun D hD => by
          rw [volterraInt, ← coe_prodIntLeft, ← cutSet_coe,
            stieltjesInt_eq_ibpDeriv hW hWc hD]
        rw [e1 An (hBVn n), e1 A hA, ← ibpDeriv_sub hAnr hAr, hAn, add_sub_cancel_left,
          ibpDeriv_smul (hhn n)]
      have hRs : ∀ s : ℝ, R s = (ibpDeriv true (prodIntLeft A) s (h n) -
          ibpDeriv true (prodIntLeft A) s α) +
          (volterraInt An (prodIntDeriv A α) s - volterraInt A (prodIntDeriv A α) s) := by
        intro s
        have eR : R s = E s - volterraInt An E s := by
          rw [hRdef, FunLike.coe_sub, Pi.sub_apply, coe_volterraLInf]
        have eE : E s = (t n)⁻¹ * (prodInt An s - prodInt A s) - prodIntDeriv A α s := by
          rw [hEdef]
          simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have eV : volterraInt An E s = (t n)⁻¹ * (volterraInt An (prodInt An) s -
            volterraInt An (prodInt A) s) - volterraInt An (prodIntDeriv A α) s := by
          rw [hEdef, volterraInt_sub (regLInf.smul_mem _ hD1) hY', volterraInt_smul hD1,
            volterraInt_sub hYn hY]
        have e1 : prodInt An s = 1 + volterraInt An (prodInt An) s := prodInt_apply (hBVn n) s
        have e2 : prodInt A s = 1 + volterraInt A (prodInt A) s := prodInt_apply hA s
        have e3 := prodIntDeriv_apply hA hα s
        have e4 := hibp s
        have hinv : (t n)⁻¹ * t n = 1 := inv_mul_cancel₀ (ht n)
        rw [eR, eE, eV]
        linear_combination (t n)⁻¹ * e1 - (t n)⁻¹ * e2 - e3 + (t n)⁻¹ * e4 +
          ibpDeriv true (prodIntLeft A) s (h n) * hinv
      have h2 : ‖R‖ ≤ ε * (M' + VA) + |C₀| * (|t n| * ‖h n‖) + CW * ‖h n - α‖ := by
        refine lp.norm_le_of_forall_le (by positivity) fun s => ?_
        rw [Real.norm_eq_abs, hRs s]
        have b1 : |ibpDeriv true (prodIntLeft A) s (h n) - ibpDeriv true (prodIntLeft A) s α| ≤
            CW * ‖h n - α‖ := by
          rw [← ibpDeriv_sub (hhn n) hα]
          exact abs_ibpDeriv_le hW (regLInf.sub_mem (hhn n) hα) (s : WithTop ℝ)
        have b2 : |volterraInt An (prodIntDeriv A α) s - volterraInt A (prodIntDeriv A α) s| ≤
            ε * (M' + VA) + |C₀| * (|t n| * ‖h n‖) := by
          have := hC₀ (s : WithTop ℝ) An A (hBVn n) hA
          rw [cutSet_coe, hYl'c, hnA] at this
          refine this.trans ?_
          have q1 : ε * ((eVariationOn (⇑An) univ).toReal + VA) ≤ ε * (M' + VA) := by
            gcongr; exact hVn n
          have q2 : C₀ * (|t n| * ‖h n‖) ≤ |C₀| * (|t n| * ‖h n‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          linarith
        calc _ ≤ |ibpDeriv true (prodIntLeft A) s (h n) - ibpDeriv true (prodIntLeft A) s α| +
              |volterraInt An (prodIntDeriv A α) s - volterraInt A (prodIntDeriv A α) s| :=
              abs_add_le _ _
          _ ≤ _ := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine Metric.tendsto_atTop.2 fun η hη => ?_
    set ε := η / (4 * (C + 1) * (M' + VA + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hεb : C * (ε * (M' + VA)) ≤ η / 4 := by
      have : ε * (M' + VA) ≤ η / (4 * (C + 1)) := by
        rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hη (by positivity : (0 : ℝ) < 4 * (C + 1))]
      calc C * (ε * (M' + VA)) ≤ C * (η / (4 * (C + 1))) :=
            mul_le_mul_of_nonneg_left this hC0
        _ ≤ η / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    obtain ⟨C', hC'0, hC'⟩ := key ε hε0
    have hg : Tendsto (fun n => C * (C' * (|t n| * ‖h n‖) + CW * ‖h n - α‖)) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n => |t n| * ‖h n‖) atTop (𝓝 0) := by
        simpa using ht0.abs.mul hh.norm
      have t2 : Tendsto (fun n => ‖h n - α‖) atTop (𝓝 0) := by
        simpa using (hh.sub_const α).norm
      simpa using ((t1.const_mul C').add (t2.const_mul CW)).const_mul C
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (η / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hb := hC' n
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero] at hNn ⊢
    rw [abs_of_nonneg (norm_nonneg _)]
    have hpos : 0 ≤ C * (C' * (|t n| * ‖h n‖) + CW * ‖h n - α‖) := by positivity
    rw [abs_of_nonneg hpos] at hNn
    have : C * (ε * (M' + VA) + C' * (|t n| * ‖h n‖) + CW * ‖h n - α‖) =
        C * (ε * (M' + VA)) + C * (C' * (|t n| * ‖h n‖) + CW * ‖h n - α‖) := by ring
    linarith

end Lemma31032

section Continuity

variable {A : LInf ℝ}

/-- `∫_{(−∞, t]} φ(A)(s−) dD(s)` is the integration-by-parts expression for every integrator `D`
of bounded variation. -/
theorem volterraInt_prodInt_eq_ibpDeriv (hA : BoundedVariationOn (⇑A) univ) {D : LInf ℝ}
    (hD : BoundedVariationOn (⇑D) univ) (t : ℝ) :
    volterraInt D (prodInt A) t = ibpDeriv true (prodIntLeft A) t D := by
  rw [volterraInt, ← coe_prodIntLeft, ← cutSet_coe,
    stieltjesInt_eq_ibpDeriv (boundedVariationOn_prodIntLeft hA) (sideLim_prodIntLeft hA) hD]

/-- **The Duhamel equation, Volterra form** (the identity behind Problem 3.10.7, p. 546): for `A`,
`B` of bounded variation, `φ(B) − φ(A)` is the solution of the Volterra equation driven by `B`
with forcing term `t ↦ ∫_{(−∞, t]} φ(A)(s−) d(B − A)(s)`:
`(φ(B) − φ(A))(t) = ∫_{(−∞, t]} φ(A)(s−) d(B − A)(s) + ∫_{(−∞, t]} (φ(B) − φ(A))(s−) dB(s)`. -/
theorem prodInt_sub_eq_volterraSol (hA : BoundedVariationOn (⇑A) univ) {B : LInf ℝ}
    (hB : BoundedVariationOn (⇑B) univ) :
    prodInt B - prodInt A = volterraSol B (ibpProc true (prodIntLeft A) (B - A)) := by
  have hW := boundedVariationOn_prodIntLeft hA
  have hAr : A ∈ regLInf := BoundedVariationOn.isRegulated hA
  have hBr : B ∈ regLInf := BoundedVariationOn.isRegulated hB
  have hYA := prodInt_mem_regLInf hA
  have hYB := prodInt_mem_regLInf hB
  refine eq_volterraSol hB (ibpProc_mem_regLInf hW (sideLim_prodIntLeft hA)
    (regLInf.sub_mem hBr hAr)) (regLInf.sub_mem hYB hYA) fun t => ?_
  rw [coe_ibpProc hW (regLInf.sub_mem hBr hAr)]
  dsimp only
  rw [volterraInt_sub hYB hYA, ibpDeriv_sub hBr hAr, ← volterraInt_prodInt_eq_ibpDeriv hA hB,
    ← volterraInt_prodInt_eq_ibpDeriv hA hA, FunLike.coe_sub, Pi.sub_apply, prodInt_apply hB t,
    prodInt_apply hA t]
  simp only [volterraInt]
  ring

theorem norm_prodIntLeft_le (A : LInf ℝ) : ‖prodIntLeft A‖ ≤ ‖prodInt A‖ :=
  lp.norm_le_of_forall_le (norm_nonneg _) fun t => by
    rw [coe_prodIntLeft, Real.norm_eq_abs]; exact abs_leftLim_le (abs_apply_le_norm _) t

/-- **Uniform Lipschitz continuity of the product integral on `BV_M`** (the book, p. 538:
"product integration is uniformly continuous", through the Duhamel equation and integration by
parts): there is `C(M)` with `‖φ(B) − φ(A)‖ ≤ C(M) ‖B − A‖` for all `A`, `B` of total variation
at most `M`. Proof: `prodInt_sub_eq_volterraSol`, the resolvent bound, integration by parts, and
the bounds `‖φ(A)‖ ≤ C(M)` (`exists_norm_prodInt_le`) and
`∫ |d φ(A)(·−)| ≤ ∫ |dφ(A)| ≤ 4 ‖φ(A)‖ M` (`eVariationOn_prodInt_le`). -/
theorem exists_norm_prodInt_sub_le (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ A ∈ bvDom M, ∀ B ∈ bvDom M, ‖prodInt B - prodInt A‖ ≤ C * ‖B - A‖ := by
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_volterraStep_eq M'
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_prodInt_le M'
  have hbv : ∀ A ∈ bvDom M, BoundedVariationOn (⇑A) univ := fun A hAM =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAM
  have hV : ∀ A ∈ bvDom M, (eVariationOn (⇑A) univ).toReal ≤ M' := fun A hAM =>
    ENNReal.toReal_le_of_le_ofReal hM'0 (hAM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  refine ⟨C * (2 * Cφ + 4 * (Cφ * M')), by positivity, fun A hAM B hBM => ?_⟩
  have hA := hbv A hAM
  have hB := hbv B hBM
  have hW := boundedVariationOn_prodIntLeft hA
  have hφA : ‖prodInt A‖ ≤ Cφ := hCφ A hA (hV A hAM)
  have hWn : ‖prodIntLeft A‖ ≤ Cφ := (norm_prodIntLeft_le A).trans hφA
  have hWv : (eVariationOn (⇑(prodIntLeft A)) univ).toReal ≤ 4 * (Cφ * M') := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [coe_prodIntLeft]
    refine (eVariationOn.eVariationOn_leftLim_le isOpen_univ).trans
      ((eVariationOn_prodInt_le hA).trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 := hV A hAM
    have h2 := norm_nonneg (prodInt A)
    have h3 : 0 ≤ (eVariationOn (⇑A) univ).toReal := ENNReal.toReal_nonneg
    have h4 : ‖prodInt A‖ * (eVariationOn (⇑A) univ).toReal ≤ Cφ * M' :=
      mul_le_mul hφA h1 h3 hCφ0
    linarith
  have hAr : A ∈ regLInf := BoundedVariationOn.isRegulated hA
  have hBr : B ∈ regLInf := BoundedVariationOn.isRegulated hB
  have hF := ibpProc_mem_regLInf hW (sideLim_prodIntLeft hA) (regLInf.sub_mem hBr hAr)
  rw [prodInt_sub_eq_volterraSol hA hB]
  refine (hC _ hB (hV B hBM) _ _ hF (volterraSol_spec hB hF).1
    (volterraSol_spec hB hF).2).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_ibpProc_le hW (regLInf.sub_mem hBr hAr)).trans ?_) hC0
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end Continuity

section NonVacuity

/-- Lemma 3.10.32 at the discontinuous integrator `A = 1_{(−∞, 0]}`. -/
example : HadamardDiff prodInt (bvDom 1) (indLInf (Iic 0)) regLInf
    (prodIntDeriv (indLInf (Iic 0))) :=
  hadamardDiff_prodInt 1

/-- Lemma 3.10.32 at an arbitrary point (the derivative is `0` off bounded variation). -/
example (A : LInf ℝ) (M : ℝ) : HadamardDiff prodInt (bvDom M) A regLInf (prodIntDeriv A) :=
  hadamardDiff_prodInt M

/-- Uniform Lipschitz continuity on `BV_1`. -/
example : ∃ C, 0 ≤ C ∧ ∀ A ∈ bvDom 1, ∀ B ∈ bvDom 1,
    ‖prodInt B - prodInt A‖ ≤ C * ‖B - A‖ :=
  exists_norm_prodInt_sub_le 1

end NonVacuity

end EmpiricalProcess
