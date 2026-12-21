/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegralMap

/-!
# Kaplan–Meier (van der Vaart and Wellner (2023), Example 3.10.33)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5, the discussion after Lemma 3.10.32 (pp. 539–540) and Example 3.10.33 (p. 540): the
Kaplan–Meier estimator `1 − F_n = φ(−Λ̂_n)` as the product integral of minus the Nelson–Aalen
estimator, and its asymptotic normality by the delta method. The Nelson–Aalen map and its
derivative are those of Example 3.10.20 (`Statistics/StieltjesExamples.lean`); the product
integral is that of `Statistics/ProductIntegral.lean` and Lemma 3.10.32 is
`hadamardDiff_prodInt` (`Statistics/ProductIntegralMap.lean`).

## Main declarations

* `kaplanMeierMap` (`(A, B) ↦ φ(−Λ(A, B))`, `Λ = nelsonAalenMap`) on `kaplanMeierDom M M'`.
* **Example 3.10.33**, differentiability: `hadamardDiff_kaplanMeierMap` (chain rule,
  Lemma 3.10.3, applied to Example 3.10.20, negation and Lemma 3.10.32), with derivative
  `h ↦ φ'_{−Λ}(−Λ'(h))`.
* **Example 3.10.33**, delta method: `weakConv_kaplanMeier`, through the general
  `HadamardDiff.deltaMethod_of_outer` (the delta method when the estimators lie in the domain
  only on events whose complements have outer probability tending to zero).
* Tools: `nelsonAalenDeriv` (the derivative of Example 3.10.20 as a named map),
  `nelsonAalenDeriv_mem_regLInf` (it takes values in the tangent set `regLInf` of
  Lemma 3.10.32), `boundedVariationOn_nelsonAalenMap`, `coe_nelsonAalenMap_of_inv`.
* Non-vacuity: the differentiability theorem at `A = 1_{(−∞, 0]}`, `B = 1`; the delta method
  with a degenerate estimator and limit `0`.

## Deviations and generality

* The hypotheses on `B` are those of Example 3.10.20 in the library (`|B| ≥ δ > 0`, `1/B` of
  bounded variation and right- or left-continuous); no hypothesis is put on `A` (the book:
  `A = H^{uc}`, a subdistribution function; if `A` is not of bounded variation, all integrals
  against it vanish). The domain `kaplanMeierDom M M'` asks, besides the Nelson–Aalen domain,
  that `−Λ(A, B)` have total variation at most `M'`: this is the book's hypothesis that the
  estimators `Λ̂_n` be of uniformly bounded variation with probability tending to one (p. 540).
  In `weakConv_kaplanMeier` the estimators must lie in the domain only outside events of outer
  probability tending to zero, and the point `(A, B)` must lie in the domain.
* For the Kaplan–Meier estimator stopped at `τ` with `H(τ) < 1`, `∫ |dΛ̂_n| ≤ Λ(τ) + 1` on events
  of probability tending to one (uniform consistency of `Λ̂_n` on `[0, τ]`), while on events of
  positive probability it is unbounded in `n`; so the outer-probability form of the domain
  hypothesis is the one that applies. The consistency argument giving `hX` for a concrete `M'`
  (`8/H̄(τ)`) and the end-to-end theorem for i.i.d. censored data are in
  `Statistics/DeltaMethodExamplesCLT.lean` (`weakConv_kaplanMeier_censored`).
* As in Example 3.10.20, the maps are defined on `ℝ`; the restriction to `[0, τ]` corresponds to
  stopping the input pair at `τ`.

## Not formalized

* The identification `1 − F = φ(−Λ)` (p. 539) and the classical product-limit form
  `∏_{s ≤ t} (1 − ΔN(s)/Y(s))` of `φ(−Λ̂_n)` are in `Statistics/ProductLimit.lean`
  (`prodInt_neg_stoppedHazard`, with `Λ` stopped at a `τ` with `F(τ−) < 1`;
  `kaplanMeierMap_eq_prod`, `kaplanMeierMap_emp`).
* The explicit form of the limit `S(t) ∫_{(0, t]} (1 − ΔΛ(u))⁻¹ dZ(u)` (p. 540), which uses the
  two-parameter representation of the derivative of Lemma 3.10.32, the limit `Z = 𝔹 ∘ C` of the
  Nelson–Aalen estimator, and the covariance function of Example 3.10.33.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open TopologicalSpace (IsSeparable)
open scoped ENNReal

section DeltaMethodOuter

/-- Replacing `X_n` by a map `Y_n` that agrees with it on `{X_n ∈ Dφ}` changes `g_n ∘ X_n` only
on `{X_n ∉ Dφ}`, so the two are close in outer probability if `μ_n*(X_n ∉ Dφ) → 0`. -/
theorem distTendstoOuterProb_of_eq_on {D : Type*} {Dφ : Set D} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {F : Type*} [PseudoMetricSpace F]
    (g : ℕ → D → F)
    {X Y : ∀ n, Ω n → D} (hXY : ∀ n ω, X n ω ∈ Dφ → Y n ω = X n ω)
    (hX : Tendsto (fun n => μ n {ω | X n ω ∉ Dφ}) atTop (𝓝 0)) :
    DistTendstoOuterProb μ (fun n ω => g n (X n ω)) (fun n ω => g n (Y n ω)) atTop := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX (fun _ => zero_le)
    (fun n => measure_mono fun ω hω hmem => ?_)
  have h : ε < dist (g n (X n ω)) (g n (Y n ω)) := hω
  rw [hXY n ω hmem, dist_self] at h
  exact absurd h (not_lt.2 hε.le)

theorem distTendstoOuterProb_of_eq_on' {D : Type*} {Dφ : Set D} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {F : Type*} [PseudoMetricSpace F]
    (g : ℕ → D → F)
    {X Y : ∀ n, Ω n → D} (hXY : ∀ n ω, X n ω ∈ Dφ → Y n ω = X n ω)
    (hX : Tendsto (fun n => μ n {ω | X n ω ∉ Dφ}) atTop (𝓝 0)) :
    DistTendstoOuterProb μ (fun n ω => g n (Y n ω)) (fun n ω => g n (X n ω)) atTop := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX (fun _ => zero_le)
    (fun n => measure_mono fun ω hω hmem => ?_)
  have h : ε < dist (g n (Y n ω)) (g n (X n ω)) := hω
  rw [hXY n ω hmem, dist_self] at h
  exact absurd h (not_lt.2 hε.le)

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : D → E} {Dφ : Set D} {θ : D} {D₀ : Set D} {φ' : D → E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **The delta method with domain membership in outer probability** (a variant of
Theorem 3.10.4, p. 520, for the situation of Example 3.10.33, p. 540, where the estimators lie in
the domain only with probability tending to one): under the hypotheses of
`HadamardDiff.deltaMethod'`, with "`X_n ∈ D_φ` for all `ω` and large `n`" replaced by `θ ∈ D_φ`
and `μ_n*(X_n ∉ D_φ) → 0` (outer probability; `{X_n ∈ D_φ}` need not be measurable),
`r_n (φ(X_n) − φ(θ)) ⇝ φ'_θ(X₀)`. Proof: replace `X_n` by `θ` off `{X_n ∈ D_φ}` and apply
Lemma 1.10.2 (i) (`WeakConv.of_distTendstoOuterProb`) before and after the delta method. -/
theorem HadamardDiff.deltaMethod_of_outer (hφ : HadamardDiff φ Dφ θ D₀ φ') (hθ : θ ∈ Dφ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {X : ∀ n, Ω n → D}
    (hX : Tendsto (fun n => μ n {ω | X n ω ∉ Dφ}) atTop (𝓝 0))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → D} (hX₀ : Measurable X₀) (hX₀D : ∀ ω, X₀ ω ∈ D₀)
    (hsep : ∃ S : Set D, IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - θ)) atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (φ (X n ω) - φ θ)) atTop (μ₀.map fun ω => φ' (X₀ ω)) := by
  classical
  set Y : ∀ n, Ω n → D := fun n ω => if X n ω ∈ Dφ then X n ω else θ with hYdef
  have hXY : ∀ n ω, X n ω ∈ Dφ → Y n ω = X n ω := fun n ω h => by simp [hYdef, h]
  have hY : ∀ n ω, Y n ω ∈ Dφ := fun n ω => by
    by_cases h : X n ω ∈ Dφ
    · rw [hXY n ω h]; exact h
    · simp only [hYdef, h, ite_false]; exact hθ
  have hconvY : WeakConv μ (fun n ω => r n • (Y n ω - θ)) atTop (μ₀.map X₀) :=
    hconv.of_distTendstoOuterProb
      (distTendstoOuterProb_of_eq_on (fun n x => r n • (x - θ)) hXY hX)
  have hφY := (hφ.deltaMethod' hr (Eventually.of_forall fun n ω => hY n ω) hX₀ hX₀D hsep
    hconvY).1
  have := hφY.isProbabilityMeasure
  exact hφY.of_distTendstoOuterProb
    (distTendstoOuterProb_of_eq_on' (fun n x => r n • (φ x - φ θ)) hXY hX)

end DeltaMethodOuter

section KaplanMeier

/-- **The Kaplan–Meier map** `(A, B) ↦ φ(−Λ(A, B))`, the product integral of minus the
Nelson–Aalen map `Λ(A, B) = ∫_{(−∞, ·]} (1/B) dA` (p. 540: `1 − F_n = φ(−Λ̂_n)`). -/
noncomputable def kaplanMeierMap (p : LInf ℝ × LInf ℝ) : LInf ℝ :=
  prodInt (-nelsonAalenMap p)

/-- The domain of the Kaplan–Meier map: the Nelson–Aalen domain `nelsonAalenDom M`, intersected
with the pairs whose Nelson–Aalen transform has total variation at most `M'` (the book's
"`Λ̂_n` of uniformly bounded total variation", p. 540). -/
def kaplanMeierDom (M M' : ℝ) : Set (LInf ℝ × LInf ℝ) :=
  {p | p ∈ nelsonAalenDom M ∧ -nelsonAalenMap p ∈ bvDom M'}

/-- The derivative of the Nelson–Aalen map of Example 3.10.20 (`hadamardDiff_nelsonAalenMap`):
`(α, β) ↦ ∫_{(−∞, ·]} (1/B) dα − ∫_{(−∞, ·]} (β/B²) dA`. -/
noncomputable def nelsonAalenDeriv (lc : Bool) (A B : LInf ℝ) (h : LInf ℝ × LInf ℝ) : LInf ℝ :=
  linfOfFun fun t : ℝ => stieltjesDerivAt lc (fun x => (B x)⁻¹) A t (nelsonAalenInnerDeriv B h)

variable {lc : Bool} {A B : LInf ℝ} {δ : ℝ}

theorem coe_nelsonAalenMap_of_inv {p : LInf ℝ × LInf ℝ} (hδ : 0 < δ) (hB : ∀ x, δ ≤ |p.2 x|) :
    ⇑(nelsonAalenMap p) = fun t => stieltjesInt (Iic t) (fun x => (p.2 x)⁻¹) p.1 := by
  have hcoe := coe_compMapLInf_inv hδ hB
  funext t
  rw [nelsonAalenMap, stieltjesProcMap]
  refine (linfOfFun_apply (M := ‖compMapLInf (fun y => y⁻¹) p.2‖ *
    (eVariationOn (⇑p.1) univ).toReal) (fun y => abs_stieltjesInt_le _ (abs_apply_le_norm _))
    t).trans ?_
  rw [hcoe]

/-- The Nelson–Aalen transform of `(A, B)` with `|B| ≥ δ > 0` and `1/B` of bounded variation is
of bounded variation (it is `0` if `A` is not of bounded variation). -/
theorem boundedVariationOn_nelsonAalenMap (hδ : 0 < δ) (hB : ∀ x, δ ≤ |B x|)
    (hBi : BoundedVariationOn (fun x => (B x)⁻¹) univ) :
    BoundedVariationOn (⇑(nelsonAalenMap (A, B))) univ := by
  rw [coe_nelsonAalenMap_of_inv (p := (A, B)) hδ hB]
  by_cases hA : BoundedVariationOn (⇑A) univ
  · refine boundedVariationOn_stieltjesInt_Iic hA hBi.measurable
      (c := δ⁻¹) fun x => ?_
    rw [abs_inv]
    exact inv_anti₀ hδ (hB x)
  · have e : (fun t => stieltjesInt (Iic t) (fun x => ((A, B).2 x)⁻¹) (A, B).1) =
        fun _ => 0 := funext fun t => by simp [stieltjesInt, hA]
    rw [e]
    exact boundedVariationOn_const 0

theorem inv_sq_mem_stepClosure (hδ : 0 < δ) (hB : ∀ x, δ ≤ |B x|)
    (hBi : BoundedVariationOn (fun x => (B x)⁻¹) univ) :
    linfOfFun (fun x => -(B x ^ 2)⁻¹) ∈ stepClosure := by
  refine linfOfFun_mem_stepClosure_of_bv (K := δ⁻¹ ^ 2) ?_ (fun x => ?_)
  · have := (boundedVariationOn_const (-1)).mul (hBi.mul hBi)
    convert this using 1
    funext x
    simp only [Pi.mul_apply]
    rw [sq, mul_inv]
    ring
  · rw [abs_neg, abs_inv, abs_pow, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le (hB x) 2)

/-- **The Nelson–Aalen derivative maps the tangent set into the regulated functions** (the tangent
set of Lemma 3.10.32). -/
theorem nelsonAalenDeriv_mem_regLInf (hδ : 0 < δ) (hB : ∀ x, δ ≤ |B x|)
    (hBi : BoundedVariationOn (fun x => (B x)⁻¹) univ)
    (hBc : ∀ x, sideLim (!lc) (fun x => (B x)⁻¹) x = (B x)⁻¹) {h : LInf ℝ × LInf ℝ}
    (hh : h ∈ (regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ))) :
    nelsonAalenDeriv lc A B h ∈ regLInf := by
  set W := compMapLInf (fun y => y⁻¹) B with hWdef
  have hcoe : ⇑W = fun x => (B x)⁻¹ := coe_compMapLInf_inv hδ hB
  have hW : BoundedVariationOn (⇑W) univ := by rw [hcoe]; exact hBi
  have hWc : ∀ x, sideLim (!lc) (⇑W) x = W x := by rw [hcoe]; exact hBc
  have hsq := inv_sq_mem_stepClosure hδ hB hBi
  set h' := nelsonAalenInnerDeriv B h with hh'
  have h'1 : h'.1 = linfOfFun (fun x => -(B x ^ 2)⁻¹) * h.2 := rfl
  have h'2 : h'.2 = h.1 := rfl
  have hm1 : h'.1 ∈ stepClosure := by rw [h'1]; exact mul_mem_stepClosure hsq hh.2
  have hmeas : Measurable (⇑h'.1 : ℝ → ℝ) := measurable_of_mem_stepClosure hm1
  have htan : h' ∈ stieltjesTangent := ⟨hm1, by rw [h'2]; exact hh.1⟩
  have hb : ∀ s : ℝ, |stieltjesDerivAt lc (fun x => (B x)⁻¹) A s h'| ≤
      (2 * ‖W‖ + (eVariationOn (fun x => (B x)⁻¹) univ).toReal +
        (eVariationOn (⇑A) univ).toReal) * ‖h'‖ :=
    fun s => by
      have := abs_stieltjesDerivAt_le (A := W) (B := A) (lc := lc) hW htan (s : WithTop ℝ)
      rwa [hcoe] at this
  have h4 : ⇑(linfOfFun fun t : ℝ => stieltjesInt (Iic t) h'.1 A) =
      fun t => stieltjesInt (Iic t) h'.1 A :=
    funext (linfOfFun_apply fun s => abs_stieltjesInt_le _ (abs_apply_le_norm h'.1))
  have e : nelsonAalenDeriv lc A B h =
      ibpProc lc W h.1 + linfOfFun (fun t : ℝ => stieltjesInt (Iic t) h'.1 A) := by
    refine lp.ext (funext fun t => ?_)
    have h1 : nelsonAalenDeriv lc A B h t = stieltjesDerivAt lc (fun x => (B x)⁻¹) A t h' :=
      linfOfFun_apply hb t
    have h3 : ibpProc lc W h.1 t = ibpDeriv lc W t h.1 := by rw [coe_ibpProc hW hh.1]
    rw [FunLike.coe_add, Pi.add_apply, h1, h3, h4, stieltjesDerivAt, cutSet_coe, h'2, hcoe]
  rw [e]
  refine regLInf.add_mem (ibpProc_mem_regLInf hW hWc hh.1) ?_
  change IsRegulated _
  rw [h4]
  by_cases hA : BoundedVariationOn (⇑A) univ
  · exact BoundedVariationOn.isRegulated
      (boundedVariationOn_stieltjesInt_Iic hA hmeas (abs_apply_le_norm h'.1))
  · have e0 : (fun t : ℝ => stieltjesInt (Iic t) h'.1 A) = fun _ => 0 :=
      funext fun t => by simp [stieltjesInt, hA]
    rw [e0]
    exact BoundedVariationOn.isRegulated (boundedVariationOn_const 0)

/-- **Example 3.10.33** (Kaplan–Meier, van der Vaart and Wellner (2023), pp. 539–540), the
differentiability claim: under the hypotheses of the Nelson–Aalen example
(`hadamardDiff_nelsonAalenMap`: `|B| ≥ δ > 0`, `1/B` of bounded variation and right- or
left-continuous), the Kaplan–Meier map
`(A, B) ↦ φ(−Λ(A, B))` on `kaplanMeierDom M M'` is Hadamard differentiable at `(A, B)`
tangentially to `regLInf × stepClosure`, with derivative `h ↦ φ'_{−Λ}(−Λ'(h))` (chain rule,
Lemma 3.10.3, with Example 3.10.20 and Lemma 3.10.32). -/
theorem hadamardDiff_kaplanMeierMap (hδ : 0 < δ) (hB : ∀ x, δ ≤ |B x|)
    (hBi : BoundedVariationOn (fun x => (B x)⁻¹) univ)
    (hBc : ∀ x, sideLim (!lc) (fun x => (B x)⁻¹) x = (B x)⁻¹) (M M' : ℝ) :
    HadamardDiff kaplanMeierMap (kaplanMeierDom M M') (A, B)
      ((regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)))
      (fun h => prodIntDeriv (-nelsonAalenMap (A, B)) (-nelsonAalenDeriv lc A B h)) := by
  have hNA := hadamardDiff_nelsonAalenMap (A := A) hδ hB hBi hBc M
  have hneg : HadamardDiff (fun p => -nelsonAalenMap p) (kaplanMeierDom M M') (A, B)
      ((regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)))
      (fun h => -nelsonAalenDeriv lc A B h) := by
    refine ⟨hNA.continuousOn.neg, ⟨fun x hx y hy => ?_, fun c x hx => ?_⟩,
      fun t h h₀ h₀D ht ht0 hh hdom => ?_⟩
    · have e : nelsonAalenDeriv lc A B (x + y) =
          nelsonAalenDeriv lc A B x + nelsonAalenDeriv lc A B y := hNA.isLinearOn.1 x hx y hy
      show -nelsonAalenDeriv lc A B (x + y) =
        -nelsonAalenDeriv lc A B x + -nelsonAalenDeriv lc A B y
      rw [e, neg_add]
    · have e : nelsonAalenDeriv lc A B (c • x) = c • nelsonAalenDeriv lc A B x :=
        hNA.isLinearOn.2 c x hx
      show -nelsonAalenDeriv lc A B (c • x) = c • -nelsonAalenDeriv lc A B x
      rw [e, smul_neg]
    · have := (hNA.tendsto t h h₀ h₀D ht ht0 hh fun n => (hdom n).1).neg
      refine this.congr fun n => ?_
      show _ = (t n)⁻¹ • (-nelsonAalenMap ((A, B) + t n • h n) - -nelsonAalenMap (A, B))
      rw [← smul_neg, neg_sub, neg_sub_neg]
  have hφ := (hadamardDiff_prodInt (A := -nelsonAalenMap (A, B)) M').mono
    (D₁ := (fun h => -nelsonAalenDeriv lc A B h) ''
    ((regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)))) (by
      rintro _ ⟨h, hh, rfl⟩
      exact regLInf.neg_mem (nelsonAalenDeriv_mem_regLInf hδ hB hBi hBc hh))
  exact HadamardDiff.comp (φ' := fun h => -nelsonAalenDeriv lc A B h)
    (ψ' := prodIntDeriv (-nelsonAalenMap (A, B))) hφ hneg fun p hp => hp.2

/-- **Example 3.10.33** (Kaplan–Meier), the delta method (p. 540): under the hypotheses of
`hadamardDiff_kaplanMeierMap`, if `(A, B) ∈ kaplanMeierDom M M'`, `r_n → ∞`, the estimators
`X_n` of `(A, B)` lie in `kaplanMeierDom M M'` outside events of outer probability tending to
zero (the book: `Λ̂_n` of uniformly bounded total variation with probability tending to one), and
`r_n (X_n − (A, B)) ⇝ X₀` with `X₀` Borel measurable, separable, with values in
`regLInf × stepClosure`, then `r_n (S_n − S) ⇝ φ'_{−Λ}(−Λ'(X₀))` in `ℓ^∞(ℝ)`, for the
Kaplan–Meier estimators `S_n = kaplanMeierMap X_n` of `S = kaplanMeierMap (A, B)`
(`HadamardDiff.deltaMethod_of_outer`). Mathlib's default product σ-field is not Borel on the
non-separable `ℓ^∞(ℝ) × ℓ^∞(ℝ)`; any Borel instance is assumed. -/
theorem weakConv_kaplanMeier [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (hδ : 0 < δ) (hB : ∀ x, δ ≤ |B x|)
    (hBi : BoundedVariationOn (fun x => (B x)⁻¹) univ)
    (hBc : ∀ x, sideLim (!lc) (fun x => (B x)⁻¹) x = (B x)⁻¹) {M M' : ℝ}
    (hθ : (A, B) ∈ kaplanMeierDom M M')
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {X : ∀ n, Ω n → LInf ℝ × LInf ℝ}
    (hX : Tendsto (fun n => μ n {ω | X n ω ∉ kaplanMeierDom M M'}) atTop (𝓝 0))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → LInf ℝ × LInf ℝ} (hX₀ : Measurable X₀)
    (hX₀D : ∀ ω, X₀ ω ∈ (regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)))
    (hsep : ∃ S : Set (LInf ℝ × LInf ℝ), IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - (A, B))) atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (kaplanMeierMap (X n ω) - kaplanMeierMap (A, B))) atTop
      (μ₀.map fun ω =>
        prodIntDeriv (-nelsonAalenMap (A, B)) (-nelsonAalenDeriv lc A B (X₀ ω))) :=
  (hadamardDiff_kaplanMeierMap hδ hB hBi hBc M M').deltaMethod_of_outer hθ hr hX hX₀ hX₀D hsep
    hconv

end KaplanMeier

section NonVacuity

theorem oneLInf_inv_bv : BoundedVariationOn (fun x => (oneLInf x)⁻¹) univ := by
  rw [coe_oneLInf]; simpa using boundedVariationOn_const 1

theorem one_le_abs_oneLInf (x : ℝ) : 1 ≤ |oneLInf x| := by
  rw [coe_oneLInf]; simp

theorem sideLim_oneLInf_inv (x : ℝ) :
    sideLim (!true) (fun x => (oneLInf x)⁻¹) x = (oneLInf x)⁻¹ := by
  rw [coe_oneLInf, Bool.not_true, sideLim_false]
  exact leftLim_eq_of_tendsto tendsto_const_nhds

/-- The pair `(0, 1)` lies in `kaplanMeierDom 1 1` (its Nelson–Aalen transform is `0`). -/
theorem zero_oneLInf_mem_kaplanMeierDom : ((0 : LInf ℝ), oneLInf) ∈ kaplanMeierDom 1 1 := by
  have hinv : ∀ x, |(oneLInf x)⁻¹| ≤ 1 := fun x => by rw [coe_oneLInf]; simp
  have h0 : ∀ t, nelsonAalenMap ((0 : LInf ℝ), oneLInf) t = 0 := fun t => by
    rw [coe_nelsonAalenMap_of_inv (p := ((0 : LInf ℝ), oneLInf)) one_pos one_le_abs_oneLInf]
    exact stieltjesInt_zero_integrator _ _ hinv
  have hc : ∀ f : ℝ → ℝ, (∀ t, f t = 0) → eVariationOn f univ ≤ ENNReal.ofReal 1 :=
    fun f hf => by
      rw [show f = fun _ => 0 from funext hf, eVariationOn.constant_on (by simp [Set.Subsingleton])]
      exact zero_le
  refine ⟨⟨hc _ fun t => by rw [FunLike.coe_zero]; rfl, ?_⟩, hc _ fun t => ?_⟩
  · rw [coe_oneLInf]; exact measurable_const
  · rw [FunLike.coe_neg, Pi.neg_apply, h0, neg_zero]

/-- Example 3.10.33 at `A = 1_{(−∞, 0]}` and `B = 1` (with `lc = true`). -/
example : HadamardDiff kaplanMeierMap (kaplanMeierDom 1 1) (indLInf (Iic 0), oneLInf)
    ((regLInf : Set (LInf ℝ)) ×ˢ (stepClosure : Set (LInf ℝ)))
    (fun h => prodIntDeriv (-nelsonAalenMap (indLInf (Iic 0), oneLInf))
      (-nelsonAalenDeriv true (indLInf (Iic 0)) oneLInf h)) :=
  hadamardDiff_kaplanMeierMap (δ := 1) one_pos one_le_abs_oneLInf oneLInf_inv_bv
    sideLim_oneLInf_inv 1 1

/-- Non-vacuity of `weakConv_kaplanMeier`, with the Borel σ-field (the degenerate estimator
`X_n = (0, 1)`, limit `0`). -/
example : True := by
  let _ : MeasurableSpace (LInf ℝ × LInf ℝ) := borel _
  have _ : BorelSpace (LInf ℝ × LInf ℝ) := ⟨rfl⟩
  have hmem := zero_oneLInf_mem_kaplanMeierDom
  have : WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun n (_ : Unit) => (n : ℝ) • (kaplanMeierMap ((0 : LInf ℝ), oneLInf) -
        kaplanMeierMap ((0 : LInf ℝ), oneLInf))) atTop
      ((Measure.dirac ()).map fun _ => prodIntDeriv (-nelsonAalenMap ((0 : LInf ℝ), oneLInf))
        (-nelsonAalenDeriv true (0 : LInf ℝ) oneLInf 0)) := by
    refine weakConv_kaplanMeier (lc := true) one_pos one_le_abs_oneLInf oneLInf_inv_bv
      sideLim_oneLInf_inv hmem (X := fun _ _ => ((0 : LInf ℝ), oneLInf))
      (X₀ := fun _ : Unit => 0) tendsto_natCast_atTop_atTop (by simp [hmem]) measurable_const
      (fun _ => ⟨regLInf.zero_mem, stepClosure.zero_mem⟩)
      ⟨{0}, (countable_singleton 0).isSeparable, by simp⟩ ?_
    simp only [sub_self, smul_zero]
    rw [Measure.map_const, measure_univ, one_smul]
    exact weakConv_const_dirac 0
  trivial

end NonVacuity

end EmpiricalProcess
