/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodSemimartingale
import Mathlib.Probability.Distributions.Exponential

/-!
# A jump at an exponential time: a martingale with a random, continuous compensator

van der Vaart and Wellner (2023), §1.14.2.4, pp. 103–107: an example for Theorems 1.14.27 and
1.14.29 with a jump at a random time and a nondegenerate (random) predictable compensator.

Let `τ` have the exponential distribution with rate `r > 0`, realized as the identity on `ℝ`
under `expMeasure r` (the points `x ≤ 0`, a null set, are treated as "no jump"). With the
natural filtration `ℱ_t = σ(τ 1{τ ≤ t})` of the one-point process, the counting process
`N(t) = 1{τ ≤ t}` has the compensator `Λ(t) = r (τ ∧ t)`: the compensated process
`M = N − Λ` is a martingale, and so is `M² − Λ`, that is, `⟨M⟩ = Λ` (the jumps of `M` have size
`1` and `Λ` is continuous).

## Main declarations

* `expJumpInfo`, `expJumpFiltration`: the information `τ 1{τ ≤ t}` (coded as `t + 1` before the
  jump) and its filtration.
* `expJumpCount`, `expJumpComp`, `expJumpMart`: `N`, `Λ` and `M = N − Λ`.
* `setIntegral_Ioi_expMeasure_eq`: integrals over `(s, ∞)` under the exponential law of
  functions that are smooth on `(s, t]` and constant after `t`.
* `martingale_expJumpMart`, `martingale_expJumpMart_sq_sub`, `isSqIntegrableCompensated_expJump`:
  `M` and `M² − Λ` are martingales, so `(M, Λ)` is a square-integrable martingale with a
  continuous (level-announceable) compensator.
* Non-vacuity, with rates `rₙ = 1/(n + 1)`, of
  `asymptoticallyTight_skorokhodHalfLine_of_counting_compensator`,
  `asymptoticallyTight_skorokhodHalfLine_of_semimartingale_decomposition` (on `Nₙ = 1{τₙ ≤ ·}`) and
  of Theorem 1.14.27 for locally square-integrable martingales
  (`asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator`, on
  `Xₙ = √(n + 1) (Nₙ − Λₙ)`, whose predictable quadratic variation `τₙ ∧ ·` is random).
* `exists_not_gaussian_of_tendsto_compensator_of_continuousOn`: **the second assertion of
  Example 1.14.28 (p. 104) is false as printed**: `Xₙ = √(n + 1) (Nₙ − Λₙ)` satisfies its
  hypotheses with `C(t) = t` but converges to `0`.

The proofs of the martingale properties are direct: an `ℱ_s`-measurable set meets `(s, ∞)` in
`∅` or `(s, ∞)`, the processes agree with their values at `s` on `(0, s]`, and on `(s, ∞)` the
integrals are computed with the exponential density by the fundamental theorem of calculus.
-/

namespace EmpiricalProcess

open Filter Topology Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Integrals under the exponential law -/

section ExpIntegral

theorem expMeasure_Iic_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Iic 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
  have := lintegral_exponentialPDF_eq_antiDeriv hr 0
  simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self,
    ENNReal.ofReal_zero] at this
  exact this

theorem ae_pos_expMeasure {r : ℝ} (hr : 0 < r) : ∀ᵐ x ∂(expMeasure r), 0 < x := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (expMeasure_Iic_zero hr)
  simp only [mem_ofPred_eq, not_lt] at hx
  exact hx

theorem expMeasure_real_Ioi {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi t) = Real.exp (-(r * t)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq hr, ite_eq_left ht]
  ring

/-- **Integrals over `(s, ∞)` under the exponential law**: if `φ = p` on `(s, t]` for a
continuous `p`, `φ = k` on `(t, ∞)`, and `F' = p(x) r e^{−rx}`, then
`∫_{(s, ∞)} φ d Exp(r) = F(t) − F(s) + k e^{−rt}` (`0 ≤ s ≤ t`). -/
theorem setIntegral_Ioi_expMeasure_eq {r s t k : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t)
    {φ p F : ℝ → ℝ} (hp : Continuous p)
    (hF : ∀ x, HasDerivAt F (p x * (r * Real.exp (-(r * x)))) x)
    (hφ1 : ∀ x ∈ Ioc s t, φ x = p x) (hφ2 : ∀ x ∈ Ioi t, φ x = k) :
    ∫ x in Ioi s, φ x ∂(expMeasure r) = F t - F s + k * Real.exp (-(r * t)) := by
  have := isProbabilityMeasure_expMeasure hr
  have hint1 : IntegrableOn φ (Ioc s t) (expMeasure r) := by
    refine IntegrableOn.congr_fun ?_ (fun x hx => (hφ1 x hx).symm) measurableSet_Ioc
    exact (hp.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn φ (Ioi t) (expMeasure r) :=
    IntegrableOn.congr_fun (integrableOn_const (C := k) (measure_ne_top _ _))
      (fun x hx => (hφ2 x hx).symm) measurableSet_Ioi
  have hU := setIntegral_union (f := φ) (μ := expMeasure r)
    (Set.disjoint_left.2 fun x (hx : x ∈ Ioc s t) (hx' : x ∈ Ioi t) => not_lt.2 hx.2 hx')
    (measurableSet_Ioi : MeasurableSet (Ioi t)) hint1 hint2
  rw [Ioc_union_Ioi_eq_Ioi hst] at hU
  rw [hU]
  have h2 : ∫ x in Ioi t, φ x ∂(expMeasure r) = k * Real.exp (-(r * t)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hφ2, setIntegral_const,
      expMeasure_real_Ioi hr (hs.trans hst), smul_eq_mul, mul_comm]
  have h1 : ∫ x in Ioc s t, φ x ∂(expMeasure r) = F t - F s := by
    rw [setIntegral_congr_fun measurableSet_Ioc hφ1, expMeasure, gammaMeasure,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (f := gammaPDF 1 r)
        ((measurable_gammaPDFReal 1 r).ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
    have hcongr : ∀ x ∈ Ioc s t, (gammaPDF 1 r x).toReal • p x =
        p x * (r * Real.exp (-(r * x))) := fun x hx => by
      have hx0 : 0 ≤ x := hs.trans hx.1.le
      change (exponentialPDF r x).toReal • p x = _
      rw [exponentialPDF_of_nonneg hx0, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hst]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) ?_
    exact (hp.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).intervalIntegrable _ _
  rw [h1, h2]

end ExpIntegral

/-! ### The one-jump process and its filtration -/

section Process

/-- **The information at time `t`** about the jump time `x`: `x` if the jump has happened
(`0 < x ≤ t`), and the code `t + 1` otherwise. -/
noncomputable def expJumpInfo (t x : ℝ) : ℝ := if 0 < x ∧ x ≤ t then x else t + 1

theorem measurable_expJumpInfo (t : ℝ) : Measurable (expJumpInfo t) :=
  Measurable.ite (show MeasurableSet {y : ℝ | 0 < y ∧ y ≤ (t : ℝ)} from measurableSet_Ioc) measurable_id measurable_const

theorem expJumpInfo_comp {s t : ℝ} (hst : s ≤ t) :
    expJumpInfo s ∘ expJumpInfo t = expJumpInfo s := by
  funext x
  by_cases h1 : 0 < x ∧ x ≤ t
  · have e1 : expJumpInfo t x = x := ite_eq_left h1
    simp only [comp_apply, e1]
  · have e1 : expJumpInfo t x = t + 1 := ite_eq_right h1
    have e2 : expJumpInfo s (t + 1) = s + 1 := ite_eq_right fun h => by linarith [h.2]
    have e3 : expJumpInfo s x = s + 1 := ite_eq_right fun h => h1 ⟨h.1, h.2.trans hst⟩
    simp only [comp_apply, e1, e2, e3]

/-- **The natural filtration of the one-jump process**: `ℱ_t = σ(expJumpInfo t)`. -/
noncomputable def expJumpFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) where
  seq t := MeasurableSpace.comap (expJumpInfo t) inferInstance
  mono' s t hst := by
    beta_reduce
    rw [← expJumpInfo_comp (show (s : ℝ) ≤ t from hst), ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_expJumpInfo s).comap_le
  le' t := (measurable_expJumpInfo t).comap_le

theorem expJumpFiltration_apply (t : ℝ≥0) :
    expJumpFiltration t = MeasurableSpace.comap (expJumpInfo t) inferInstance := rfl

/-- **The counting process** `N(t) = 1{0 < τ ≤ t}`. -/
noncomputable def expJumpCount (t x : ℝ) : ℝ := if 0 < x ∧ x ≤ t then 1 else 0

/-- **The compensator** `Λ(t) = r (τ ∧ t)` (`r t` on the null set `τ ≤ 0`). -/
noncomputable def expJumpComp (r t x : ℝ) : ℝ := r * if 0 < x then min x t else t

/-- **The compensated counting process** `M = N − Λ`. -/
noncomputable def expJumpMart (r t x : ℝ) : ℝ := expJumpCount t x - expJumpComp r t x

theorem expJumpCount_eq_comp (t : ℝ) :
    expJumpCount t = (fun y => if 0 < y ∧ y ≤ t then (1 : ℝ) else 0) ∘ expJumpInfo t := by
  funext x
  by_cases h : 0 < x ∧ x ≤ t
  · have e1 : expJumpInfo t x = x := ite_eq_left h
    simp only [comp_apply, e1, expJumpCount]
  · have e1 : expJumpInfo t x = t + 1 := ite_eq_right h
    have h' : ¬(0 < t + 1 ∧ t + 1 ≤ t) := fun h' => by linarith [h'.2]
    simp only [comp_apply, e1, expJumpCount, h, h', ite_false]

theorem expJumpComp_eq_comp (r t : ℝ) :
    expJumpComp r t = (fun y => r * min y t) ∘ expJumpInfo t := by
  funext x
  by_cases h : 0 < x ∧ x ≤ t
  · have e1 : expJumpInfo t x = x := ite_eq_left h
    simp only [comp_apply, e1, expJumpComp, h.1, ite_true]
  · have e1 : expJumpInfo t x = t + 1 := ite_eq_right h
    simp only [comp_apply, e1, expJumpComp, min_eq_right (by linarith : t ≤ t + 1)]
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, min_eq_right (le_of_lt (not_le.1 fun h' => h ⟨hx, h'⟩))]
    · rw [ite_eq_right hx]

theorem stronglyMeasurable_expJumpCount (t : ℝ≥0) :
    StronglyMeasurable[expJumpFiltration t] (expJumpCount t) := by
  rw [expJumpCount_eq_comp, expJumpFiltration_apply]
  exact (Measurable.comp (Measurable.ite (show MeasurableSet {y : ℝ | 0 < y ∧ y ≤ (t : ℝ)} from measurableSet_Ioc)
    measurable_const measurable_const) (comap_measurable _)).stronglyMeasurable

theorem stronglyMeasurable_expJumpComp (r : ℝ) (t : ℝ≥0) :
    StronglyMeasurable[expJumpFiltration t] (expJumpComp r t) := by
  rw [expJumpComp_eq_comp r t, expJumpFiltration_apply]
  exact (Measurable.comp (measurable_const.mul (measurable_id.min measurable_const))
    (comap_measurable _)).stronglyMeasurable

theorem stronglyMeasurable_expJumpMart (r : ℝ) (t : ℝ≥0) :
    StronglyMeasurable[expJumpFiltration t] (expJumpMart r t) :=
  (stronglyMeasurable_expJumpCount t).sub (stronglyMeasurable_expJumpComp r t)

theorem abs_expJumpComp_le {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |expJumpComp r t x| ≤ r * t := by
  unfold expJumpComp
  split_ifs with hx
  · rw [abs_of_nonneg (mul_nonneg hr (le_min hx.le ht))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hr
  · rw [abs_of_nonneg (mul_nonneg hr ht)]

theorem abs_expJumpMart_le {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |expJumpMart r t x| ≤ 1 + r * t := by
  unfold expJumpMart
  have h1 : |expJumpCount t x| ≤ 1 := by unfold expJumpCount; split_ifs <;> simp
  exact (abs_sub _ _).trans (add_le_add h1 (abs_expJumpComp_le hr ht x))

/-- An `ℱ_s`-measurable set meets `(s, ∞)` in `∅` or in `(s, ∞)`; so two integrable functions
that agree on `(0, s]` and have the same integral over `(s, ∞)` have the same integral over
every `ℱ_s`-measurable set. -/
theorem setIntegral_eq_of_measurableSet_expJumpFiltration {r : ℝ} (hr : 0 < r) (s : ℝ≥0)
    {f g : ℝ → ℝ} (hf : Integrable f (expMeasure r)) (hg : Integrable g (expMeasure r))
    (heq : ∀ x ∈ Ioc (0 : ℝ) s, f x = g x)
    (htail : ∫ x in Ioi (s : ℝ), f x ∂(expMeasure r) = ∫ x in Ioi (s : ℝ), g x ∂(expMeasure r))
    {G : Set ℝ} (hG : MeasurableSet[expJumpFiltration s] G) :
    ∫ x in G, f x ∂(expMeasure r) = ∫ x in G, g x ∂(expMeasure r) := by
  classical
  rw [expJumpFiltration_apply] at hG
  obtain ⟨B, hB, rfl⟩ := hG
  have hGm : MeasurableSet (expJumpInfo s ⁻¹' B) := measurable_expJumpInfo s hB
  rw [← sub_eq_zero, ← integral_sub hf.integrableOn hg.integrableOn,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hGm.nullMeasurableSet
      (inter_subset_left (t := Ioi (s : ℝ)))]
  · have hcases : expJumpInfo s ⁻¹' B ∩ Ioi (s : ℝ) =
        if (s : ℝ) + 1 ∈ B then Ioi (s : ℝ) else ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, expJumpInfo]
      constructor
      · rintro ⟨hx, hsx⟩
        rw [ite_eq_right (fun h => absurd h.2 (not_le.2 hsx))] at hx
        rw [ite_eq_left hx]
        exact hsx
      · intro hx
        split_ifs at hx with h
        · refine ⟨?_, hx⟩
          rw [ite_eq_right (fun h' => absurd h'.2 (not_le.2 hx))]
          exact h
        · exact absurd hx (notMem_empty x)
    rw [hcases]
    split_ifs
    · rw [integral_sub hf.integrableOn hg.integrableOn, htail, sub_self]
    · rw [Measure.restrict_empty, integral_zero_measure]
  · filter_upwards [ae_pos_expMeasure hr] with x hx hmem
    rw [heq x ⟨hx, not_lt.1 fun h => hmem.2 ⟨hmem.1, h⟩⟩, sub_self]

/-- A process `f` on `[0, ∞)` adapted to the one-jump filtration, integrable, equal at `i ≤ j`
on `(0, i]`, and with equal integrals over `(i, ∞)` at `i` and `j`, is a martingale. -/
theorem martingale_of_expJump {r : ℝ} (hr : 0 < r) {f : ℝ≥0 → ℝ → ℝ}
    (hfm : ∀ t, StronglyMeasurable[expJumpFiltration t] (f t))
    (hfi : ∀ t, Integrable (f t) (expMeasure r))
    (heq : ∀ i j : ℝ≥0, i ≤ j → ∀ x ∈ Ioc (0 : ℝ) i, f i x = f j x)
    (htail : ∀ i j : ℝ≥0, i ≤ j →
      ∫ x in Ioi (i : ℝ), f i x ∂(expMeasure r) = ∫ x in Ioi (i : ℝ), f j x ∂(expMeasure r)) :
    Martingale f expJumpFiltration (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  refine ⟨hfm, fun {i j} hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (expJumpFiltration.le i) (hfi j)
    (fun _ _ _ => (hfi i).integrableOn) (fun G hG _ => ?_)
    (hfm i).aestronglyMeasurable).symm
  exact setIntegral_eq_of_measurableSet_expJumpFiltration hr i (hfi i) (hfi j) (heq i j hij)
    (htail i j hij) hG

theorem integrable_expMeasure_of_abs_le {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  exact (MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)).integrable le_rfl

theorem expJumpMart_of_mem_Ioc {r : ℝ} {i j : ℝ} (hij : i ≤ j) {x : ℝ} (hx : x ∈ Ioc 0 i) :
    expJumpMart r i x = expJumpMart r j x := by
  simp only [expJumpMart, expJumpCount, expJumpComp, ite_eq_left hx.1,
    ite_eq_left (⟨hx.1, hx.2⟩ : 0 < x ∧ x ≤ i),
    ite_eq_left (⟨hx.1, hx.2.trans hij⟩ : 0 < x ∧ x ≤ j), min_eq_left hx.2,
    min_eq_left (hx.2.trans hij)]

theorem expJumpMart_of_lt {r : ℝ} {t x : ℝ} (ht : 0 ≤ t) (hx : t < x) :
    expJumpMart r t x = -(r * t) := by
  simp only [expJumpMart, expJumpCount, expJumpComp,
    ite_eq_right (fun h : 0 < x ∧ x ≤ t => absurd h.2 (not_le.2 hx)), ite_eq_left (ht.trans_lt hx),
    min_eq_right hx.le]
  ring

theorem expJumpMart_of_mem_Ioc' {r : ℝ} {t x : ℝ} (hx : x ∈ Ioc 0 t) :
    expJumpMart r t x = 1 - r * x := by
  simp only [expJumpMart, expJumpCount, expJumpComp, ite_eq_left (⟨hx.1, hx.2⟩ : 0 < x ∧ x ≤ t),
    ite_eq_left hx.1, min_eq_left hx.2]

theorem expJumpComp_of_mem_Ioc {r : ℝ} {t x : ℝ} (hx : x ∈ Ioc 0 t) :
    expJumpComp r t x = r * x := by
  simp only [expJumpComp, ite_eq_left hx.1, min_eq_left hx.2]

theorem expJumpComp_of_lt {r : ℝ} {t x : ℝ} (ht : 0 ≤ t) (hx : t < x) :
    expJumpComp r t x = r * t := by
  simp only [expJumpComp, ite_eq_left (ht.trans_lt hx), min_eq_right hx.le]

theorem measurable_expJumpMart (r t : ℝ) : Measurable (expJumpMart r t) :=
  (Measurable.ite (show MeasurableSet {y : ℝ | 0 < y ∧ y ≤ (t : ℝ)} from measurableSet_Ioc) measurable_const
    measurable_const).sub (measurable_const.mul (Measurable.ite measurableSet_Ioi
      (measurable_id.min measurable_const) measurable_const))

theorem measurable_expJumpComp (r t : ℝ) : Measurable (expJumpComp r t) :=
  measurable_const.mul (Measurable.ite measurableSet_Ioi
    (measurable_id.min measurable_const) measurable_const)

theorem hasDerivAt_expJump_one (r x : ℝ) :
    HasDerivAt (fun y => r * y * Real.exp (-(r * y)))
      ((1 - r * x) * (r * Real.exp (-(r * x)))) x := by
  have h0 : HasDerivAt (fun y => r * y) r x :=
    ((hasDerivAt_id' x).const_mul r).congr_deriv (mul_one r)
  have h1 : HasDerivAt (fun y => -(r * y)) (-r) x := h0.neg
  have h := h0.mul h1.exp
  convert h using 1
  ring

theorem hasDerivAt_expJump_two (r x : ℝ) :
    HasDerivAt (fun y => -((r * y) ^ 2 - r * y) * Real.exp (-(r * y)))
      (((1 - r * x) ^ 2 - r * x) * (r * Real.exp (-(r * x)))) x := by
  have h0 : HasDerivAt (fun y => r * y) r x :=
    ((hasDerivAt_id' x).const_mul r).congr_deriv (mul_one r)
  have h1 : HasDerivAt (fun y => -(r * y)) (-r) x := h0.neg
  have h2 : HasDerivAt (fun y => (r * y) ^ 2) (2 * (r * x) * r) x := by
    have := h0.mul h0
    convert this using 1
    · funext y; simp only [Pi.mul_apply]; ring
    · ring
  have h := (h2.sub h0).neg.mul h1.exp
  convert h using 1
  simp only [Pi.neg_apply, Pi.sub_apply]; ring

/-- **The compensated counting process is a martingale**: `N − Λ` with `N(t) = 1{τ ≤ t}`,
`Λ(t) = r (τ ∧ t)` and `τ` exponential with rate `r`. -/
theorem martingale_expJumpMart {r : ℝ} (hr : 0 < r) :
    Martingale (fun (t : ℝ≥0) => expJumpMart r t) expJumpFiltration (expMeasure r) := by
  refine martingale_of_expJump hr (fun t => stronglyMeasurable_expJumpMart r t)
    (fun t => integrable_expMeasure_of_abs_le hr (measurable_expJumpMart r t)
      (abs_expJumpMart_le hr.le t.2))
    (fun i j hij x hx => expJumpMart_of_mem_Ioc (show (i : ℝ) ≤ j from hij) hx)
    fun i j hij => ?_
  have hij' : (i : ℝ) ≤ j := hij
  rw [setIntegral_Ioi_expMeasure_eq (φ := expJumpMart r i) (p := fun _ => 0) (F := fun _ => 0)
      (k := -(r * i)) hr
      i.coe_nonneg le_rfl continuous_const (fun x => by simpa using hasDerivAt_const x (0 : ℝ))
      (fun x hx => absurd hx.2 (not_le.2 hx.1)) (fun x hx => expJumpMart_of_lt i.coe_nonneg hx),
    setIntegral_Ioi_expMeasure_eq (φ := expJumpMart r j) (p := fun x => 1 - r * x)
      (k := -(r * j)) hr i.coe_nonneg hij'
      (continuous_const.sub (continuous_const.mul continuous_id)) (hasDerivAt_expJump_one r)
      (fun x hx => expJumpMart_of_mem_Ioc' ⟨i.coe_nonneg.trans_lt hx.1, hx.2⟩)
      (fun x hx => expJumpMart_of_lt j.coe_nonneg hx)]
  ring

/-- **`⟨N − Λ⟩ = Λ`**: `(N − Λ)² − Λ` is a martingale. -/
theorem martingale_expJumpMart_sq_sub {r : ℝ} (hr : 0 < r) :
    Martingale (fun (t : ℝ≥0) x => expJumpMart r t x ^ 2 - expJumpComp r t x)
      expJumpFiltration (expMeasure r) := by
  refine martingale_of_expJump hr
    (fun t => ((stronglyMeasurable_expJumpMart r t).pow 2).sub
      (stronglyMeasurable_expJumpComp r t))
    (fun t => integrable_expMeasure_of_abs_le (C := (1 + r * t) ^ 2 + r * t) hr
      (((measurable_expJumpMart r t).pow_const 2).sub (measurable_expJumpComp r t))
      fun x => by
        refine (abs_sub _ _).trans (add_le_add ?_ (abs_expJumpComp_le hr.le t.2 x))
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_expJumpMart_le hr.le t.2 x) 2)
    (fun i j hij x hx => by
      rw [expJumpMart_of_mem_Ioc (show (i : ℝ) ≤ j from hij) hx, expJumpComp_of_mem_Ioc hx,
        expJumpComp_of_mem_Ioc ⟨hx.1, hx.2.trans (show (i : ℝ) ≤ j from hij)⟩])
    fun i j hij => ?_
  have hij' : (i : ℝ) ≤ j := hij
  rw [setIntegral_Ioi_expMeasure_eq (φ := fun x => expJumpMart r i x ^ 2 - expJumpComp r i x)
      (p := fun _ => 0) (F := fun _ => 0) (k := (r * i) ^ 2 - r * i) hr i.coe_nonneg le_rfl
      continuous_const
      (fun x => by simpa using hasDerivAt_const x (0 : ℝ))
      (fun x hx => absurd hx.2 (not_le.2 hx.1))
      (fun x hx => by
        rw [expJumpMart_of_lt i.coe_nonneg hx, expJumpComp_of_lt i.coe_nonneg hx]; ring),
    setIntegral_Ioi_expMeasure_eq (φ := fun x => expJumpMart r j x ^ 2 - expJumpComp r j x)
      (p := fun x => (1 - r * x) ^ 2 - r * x)
      (k := (r * j) ^ 2 - r * j) hr i.coe_nonneg hij'
      (((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).sub
        (continuous_const.mul continuous_id)) (hasDerivAt_expJump_two r)
      (fun x hx => by
        rw [expJumpMart_of_mem_Ioc' ⟨i.coe_nonneg.trans_lt hx.1, hx.2⟩,
          expJumpComp_of_mem_Ioc ⟨i.coe_nonneg.trans_lt hx.1, hx.2⟩])
      (fun x hx => by
        rw [expJumpMart_of_lt j.coe_nonneg hx, expJumpComp_of_lt j.coe_nonneg hx]; ring)]
  ring

end Process

/-! ### Paths -/

section Paths

theorem isCadlag_expJumpCount (x : ℝ) : IsCadlag fun t : ℝ≥0 => expJumpCount t x := by
  by_cases hx : 0 < x
  · convert isCadlag_indicator_Ici (Real.toNNReal x) (1 : ℝ) using 1
    funext t
    simp only [expJumpCount, indicator, mem_Ici, Real.toNNReal_le_iff_le_coe, hx, true_and]
  · convert (IsCadlag.const (c := (0 : ℝ)) : IsCadlag fun _ : ℝ≥0 => (0 : ℝ)) using 1
    funext t
    simp only [expJumpCount, hx, false_and, ite_false]

theorem continuous_expJumpComp (r x : ℝ) : Continuous fun t : ℝ≥0 => expJumpComp r t x := by
  by_cases hx : 0 < x
  · simp only [expJumpComp, hx, ite_true]
    exact continuous_const.mul (continuous_const.min NNReal.continuous_coe)
  · simp only [expJumpComp, hx, ite_false]
    exact continuous_const.mul NNReal.continuous_coe

theorem monotone_expJumpComp {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    Monotone fun t : ℝ≥0 => expJumpComp r t x := fun s t hst => by
  have hst' : (s : ℝ) ≤ t := hst
  by_cases hx : 0 < x
  · simp only [expJumpComp, hx, ite_true]
    exact mul_le_mul_of_nonneg_left (min_le_min_left x hst') hr
  · simp only [expJumpComp, hx, ite_false]
    exact mul_le_mul_of_nonneg_left hst' hr

theorem expJumpComp_zero (r x : ℝ) : expJumpComp r 0 x = 0 := by
  by_cases hx : 0 < x
  · simp only [expJumpComp, hx, ite_true, min_eq_right hx.le, mul_zero]
  · simp only [expJumpComp, hx, ite_false, mul_zero]

theorem expJumpCount_zero (x : ℝ) : expJumpCount 0 x = 0 := by
  simp only [expJumpCount]
  exact ite_eq_right fun h => absurd h.2 (not_le.2 h.1)

theorem abs_expJumpComp_sub_le {r : ℝ} (hr : 0 ≤ r) (s t x : ℝ) :
    |expJumpComp r s x - expJumpComp r t x| ≤ r * |s - t| := by
  by_cases hx : 0 < x
  · simp only [expJumpComp, hx, ite_true]
    rw [← mul_sub, abs_mul, abs_of_nonneg hr]
    refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max x s x t).trans ?_) hr
    simp
  · simp only [expJumpComp, hx, ite_false]
    rw [← mul_sub, abs_mul, abs_of_nonneg hr]

/-- The path `t ↦ 1{τ ≤ t}` of the counting process, in `D[0, ∞)`. -/
noncomputable def expJumpCountPath (x : ℝ) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun t => expJumpCount t x) (isCadlag_expJumpCount x)

theorem expJumpCountPath_apply (x : ℝ) (t : ℝ≥0) : expJumpCountPath x t = expJumpCount t x :=
  rfl

/-- The path `t ↦ a (1{τ ≤ t} − r (τ ∧ t))` of the scaled compensated process, in `D[0, ∞)`. -/
noncomputable def expJumpMartPath (r a x : ℝ) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun t => a * expJumpMart r t x) (by
    convert ((isCadlag_expJumpCount x).const_smul a).add
      (((continuous_expJumpComp r x).const_smul (-a)).isCadlag) using 1
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, expJumpMart]
    ring)

theorem expJumpMartPath_apply (r a x : ℝ) (t : ℝ≥0) :
    expJumpMartPath r a x t = a * expJumpMart r t x :=
  rfl

end Paths

/-! ### Examples -/

section Examples

/-- The rates `rₙ = 1/(n + 1)`. -/
private noncomputable def expJumpRate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem expJumpRate_pos (n : ℕ) : 0 < expJumpRate n := by unfold expJumpRate; positivity

private theorem expJumpRate_le_one (n : ℕ) : expJumpRate n ≤ 1 := by
  unfold expJumpRate
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private instance (n : ℕ) : IsProbabilityMeasure (expMeasure (expJumpRate n)) :=
  isProbabilityMeasure_expMeasure (expJumpRate_pos n)

/-- Under `Exp(rₙ)`, `P(τ ≤ t) → 0`. -/
private theorem tendsto_expMeasure_Iic (t : ℝ) :
    Tendsto (fun n => expMeasure (expJumpRate n) (Iic t)) atTop (𝓝 0) := by
  have hr : Tendsto expJumpRate atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hcdf : ∀ n, expMeasure (expJumpRate n) (Iic t) =
      ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-(expJumpRate n * t)) else 0) := fun n => by
    rw [← ofReal_cdf, cdf_expMeasure_eq (expJumpRate_pos n)]
  simp_rw [hcdf]
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  split_ifs
  · have : Tendsto (fun n => 1 - Real.exp (-(expJumpRate n * t))) atTop
        (𝓝 (1 - Real.exp (-(0 * t)))) :=
      tendsto_const_nhds.sub ((hr.mul_const t).neg.rexp)
    simpa using this
  · exact tendsto_const_nhds

/-- The modulus of continuity of `Λ = r (τ ∧ ·)`, `r ≤ 1`, tends to zero along every `δₙ → 0`. -/
theorem tendsto_modulus_expJumpComp {μ : ℕ → Measure ℝ} {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n)
    (hr1 : ∀ n, r n ≤ 1) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {x | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
      ε < |expJumpComp (r n) s x - expJumpComp (r n) t x|}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with n hn
  refine (measure_mono_null (fun x hx => ?_) measure_empty).symm
  obtain ⟨s, t, -, -, hst, hlt⟩ := hx
  have h1 := abs_expJumpComp_sub_le (hr0 n) s t x
  have h2 : r n * |(s : ℝ) - t| ≤ |(s : ℝ) - t| :=
    mul_le_of_le_one_left (abs_nonneg _) (hr1 n)
  linarith

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_counting_compensator`**, with a
jump at a random time: `Xₙ = 1{τₙ ≤ ·}` for `τₙ` exponential with rate `rₙ = 1/(n + 1)`, with
the random, continuous compensator `Λₙ = rₙ (τₙ ∧ ·)`. -/
example : AsymptoticallyTight (fun n => expMeasure (expJumpRate n))
    (fun _ => expJumpCountPath) atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_counting_compensator
    (ℱ := fun _ => expJumpFiltration) (Λ := fun n x t => expJumpComp (expJumpRate n) t x)
    (fun _ t => stronglyMeasurable_expJumpCount t)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := (0 : ℝ))) fun _ x => by
      rw [expJumpCountPath_apply, NNReal.coe_zero, expJumpCount_zero]; rfl)
    (fun n => ?_) (fun n t => ?_) (fun n => ?_)
    (fun n t => stronglyMeasurable_expJumpComp _ t)
    (fun n => Eventually.of_forall fun x =>
      ⟨monotone_expJumpComp (expJumpRate_pos n).le x, continuous_expJumpComp _ x⟩)
    (fun n => Eventually.of_forall fun x => by simp only [NNReal.coe_zero, expJumpComp_zero])
    (fun t => asymptoticallyTight_of_forall_mem (K := Icc (0 : ℝ) t) isCompact_Icc
      fun n x => ⟨?_, ?_⟩)
    fun T ε hε δ hδ => tendsto_modulus_expJumpComp (fun n => (expJumpRate_pos n).le)
      expJumpRate_le_one T hε hδ
  · have : (fun (t : ℝ≥0) x => expJumpCountPath x t - expJumpCountPath x 0 -
        expJumpComp (expJumpRate n) t x) = fun (t : ℝ≥0) => expJumpMart (expJumpRate n) t := by
      funext t x
      simp only [expJumpCountPath_apply, NNReal.coe_zero, expJumpCount_zero, sub_zero,
        expJumpMart]
    rw [this]
    exact martingale_expJumpMart (expJumpRate_pos n)
  · refine MemLp.of_bound (C := 1 + expJumpRate n * t)
      ((measurable_expJumpMart (expJumpRate n) t).aestronglyMeasurable.congr (Eventually.of_forall
        fun x => ?_)) (Eventually.of_forall fun x => ?_)
    · simp only [expJumpCountPath_apply, NNReal.coe_zero, expJumpCount_zero, sub_zero,
        expJumpMart]
    · simp only [expJumpCountPath_apply, NNReal.coe_zero, expJumpCount_zero, sub_zero,
        Real.norm_eq_abs]
      exact abs_expJumpMart_le (expJumpRate_pos n).le t.coe_nonneg x
  · have : (fun (t : ℝ≥0) x => (expJumpCountPath x t - expJumpCountPath x 0 -
        expJumpComp (expJumpRate n) t x) ^ 2 - expJumpComp (expJumpRate n) t x) =
        fun (t : ℝ≥0) x => expJumpMart (expJumpRate n) t x ^ 2 -
          expJumpComp (expJumpRate n) t x := by
      funext t x
      simp only [expJumpCountPath_apply, NNReal.coe_zero, expJumpCount_zero, sub_zero,
        expJumpMart]
    rw [this]
    exact martingale_expJumpMart_sq_sub (expJumpRate_pos n)
  · have := abs_expJumpComp_le (expJumpRate_pos n).le t.coe_nonneg x
    have h0 : 0 ≤ expJumpComp (expJumpRate n) t x := by
      rw [← expJumpComp_zero (expJumpRate n) x]
      exact monotone_expJumpComp (expJumpRate_pos n).le x (zero_le : (0 : ℝ≥0) ≤ t)
    exact h0
  · have := abs_expJumpComp_le (expJumpRate_pos n).le t.coe_nonneg x
    have h1 : expJumpRate n * t ≤ t := mul_le_of_le_one_left t.coe_nonneg (expJumpRate_le_one n)
    exact (le_abs_self _).trans (this.trans h1)

/-- The pair `(N − Λ, Λ)` is a square-integrable martingale with a continuous compensator. -/
theorem isSqIntegrableCompensated_expJump {r : ℝ} (hr : 0 < r) :
    IsSqIntegrableCompensated expJumpFiltration (expMeasure r)
      fun (t : ℝ≥0) x => (expJumpMart r t x, expJumpComp r t x) where
  martingale := martingale_expJumpMart hr
  memLp := fun t => by
    have := isProbabilityMeasure_expMeasure hr
    exact MemLp.of_bound (C := 1 + r * t) (measurable_expJumpMart r t).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_expJumpMart_le hr.le t.coe_nonneg x)
  martingale_sq_sub := martingale_expJumpMart_sq_sub hr
  monotone := Eventually.of_forall fun x => monotone_expJumpComp hr.le x
  isLevelAnnounceable := by
    have := isProbabilityMeasure_expMeasure hr
    exact isLevelAnnounceable_of_continuous (fun t => stronglyMeasurable_expJumpComp r t)
      (Eventually.of_forall fun x => ⟨monotone_expJumpComp hr.le x, continuous_expJumpComp r x⟩)

/-- **Non-vacuity of `measure_one_le_le_of_compensator`**: the counting process `1{τ ≤ ·}` of an
exponential time and its compensator `r (τ ∧ ·)`. -/
example {r : ℝ} (hr : 0 < r) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    expMeasure r {x | 1 ≤ expJumpCount T x} ≤
      ENNReal.ofReal η + expMeasure r {x | η ≤ expJumpComp r T x} := by
  have := isProbabilityMeasure_expMeasure hr
  have hcount : ∀ (t : ℝ≥0) x, 0 ≤ expJumpCount t x ∧ expJumpCount t x ≤ 1 := fun t x => by
    unfold expJumpCount; split_ifs <;> norm_num
  exact measure_one_le_le_of_compensator (ℱ := expJumpFiltration)
    (G := fun t x => expJumpCount t x) (G' := fun t x => expJumpComp r t x)
    (martingale_expJumpMart hr) (fun t => stronglyMeasurable_expJumpCount t)
    (fun t => integrable_expMeasure_of_abs_le hr (C := 1)
      (Measurable.ite (show MeasurableSet {y : ℝ | 0 < y ∧ y ≤ (t : ℝ)} from measurableSet_Ioc) measurable_const
        measurable_const) fun x => abs_le.2 ⟨by linarith [(hcount t x).1], (hcount t x).2⟩)
    (fun t => integrable_expMeasure_of_abs_le hr (measurable_expJumpComp r t)
      (abs_expJumpComp_le hr.le t.coe_nonneg))
    (fun t x => (hcount t x).1) (fun x => by simpa using expJumpCount_zero x)
    (fun x => by simpa using expJumpComp_zero r x)
    (isSqIntegrableCompensated_expJump hr).monotone
    (isSqIntegrableCompensated_expJump hr).isLevelAnnounceable T hη

/-- **Non-vacuity of Theorem 1.14.29 in decomposition form**
(`asymptoticallyTight_skorokhodHalfLine_of_semimartingale_decomposition`), on the counting
processes `Xₙ = 1{τₙ ≤ ·}`, `τₙ ~ Exp(1/(n + 1))`, with the decomposition
`Xₙ = (Xₙ − Λₙ) + Λₙ` for a single truncation level and no big jumps. -/
example : AsymptoticallyTight (fun n => expMeasure (expJumpRate n))
    (fun _ => expJumpCountPath) atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_semimartingale_decomposition (κ := Unit)
    (ℱ := fun _ => expJumpFiltration) (Y := fun _ _ => expJumpCountPath)
    (M := fun _ n x t => expJumpMart (expJumpRate n) t x)
    (V := fun _ n x t => expJumpComp (expJumpRate n) t x)
    (B := fun _ n x t => expJumpComp (expJumpRate n) t x)
    (A := fun n x t => expJumpComp (expJumpRate n) t x) (c := fun _ => 1)
    (fun _ _ t => stronglyMeasurable_expJumpCount t)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := (0 : ℝ))) fun _ x => by
      rw [expJumpCountPath_apply, NNReal.coe_zero, expJumpCount_zero]; rfl)
    (fun _ n => Eventually.of_forall fun x t => by
      simp only [expJumpCountPath_apply, NNReal.coe_zero, expJumpCount_zero, expJumpMart,
        expJumpComp_zero]
      ring)
    (fun _ n => Locally.of_prop (isSqIntegrableCompensated_expJump (expJumpRate_pos n)))
    (fun _ n => Eventually.of_forall fun x s t _ => by simp)
    (fun _ n => Eventually.of_forall fun x s t hst => by
      rw [NNReal.coe_one, one_mul,
        abs_of_nonneg (sub_nonneg.2 (monotone_expJumpComp (expJumpRate_pos n).le x hst))])
    (fun n => Eventually.of_forall fun x => by simp only [NNReal.coe_zero, expJumpComp_zero])
    (fun t => asymptoticallyTight_of_forall_mem (K := Icc (0 : ℝ) t) isCompact_Icc
      fun n x => by
        refine ⟨?_, ?_⟩
        · rw [← expJumpComp_zero (expJumpRate n) x]
          exact monotone_expJumpComp (expJumpRate_pos n).le x (zero_le : (0 : ℝ≥0) ≤ t)
        · have := abs_expJumpComp_le (expJumpRate_pos n).le t.coe_nonneg x
          exact (le_abs_self _).trans (this.trans
            (mul_le_of_le_one_left t.coe_nonneg (expJumpRate_le_one n))))
    (fun T ε hε δ hδ => tendsto_modulus_expJumpComp (fun n => (expJumpRate_pos n).le)
      expJumpRate_le_one T hε hδ)
    fun T ε η hε hη => ⟨(), by
      have h0 : ∀ n, expMeasure (expJumpRate n) {x | ∃ t : ℝ≥0, (t : ℝ) ≤ T ∧
          ε < |expJumpCountPath x t - expJumpCountPath x t|} = 0 := fun n => by
        simp [not_lt.2 hε.le]
      simp only [h0, limsup_const]
      exact ENNReal.ofReal_pos.2 hη⟩

/-- The zero path. -/
private noncomputable def zeroPathE : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun _ => 0) IsCadlag.const

private theorem continuous_zeroPathE : Continuous ⇑zeroPathE := continuous_const

/-- **Non-vacuity of the `_limitPoints` forms** of
`asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift` and
`asymptoticallyTight_skorokhodHalfLine_of_counting_compensator`, on the degenerate example of
the zero path with zero compensator; the limit points of the compensators are continuous by
`ae_continuous_of_weakConv_of_ae_continuous`. The nondegenerate examples above exercise the
modulus forms, to which the `_limitPoints` forms reduce. -/
example [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)] :
    AsymptoticallyTight (fun n => expMeasure (expJumpRate n)) (fun _ (_ : ℝ) => zeroPathE)
      atTop := by
  have hz : ∀ t : ℝ≥0, zeroPathE t = 0 := fun _ => rfl
  refine asymptoticallyTight_skorokhodHalfLine_of_counting_compensator_limitPoints
    (ℱ := fun _ => expJumpFiltration) (Λ := fun _ _ => zeroPathE)
    (fun _ _ => stronglyMeasurable_const)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := (0 : ℝ))) fun _ _ => rfl)
    (fun n => ?_) (fun _ _ => ?_) (fun n => ?_) (fun _ _ => stronglyMeasurable_const)
    (fun _ => Eventually.of_forall fun _ => ⟨monotone_const, continuous_zeroPathE⟩)
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ _ => measurable_const)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := zeroPathE)) fun _ _ => rfl)
    fun φ _ L _ hconv => ae_continuous_of_weakConv_of_ae_continuous
      (μ := fun n => expMeasure (expJumpRate n)) (A := fun _ (_ : ℝ) => zeroPathE)
      (fun _ => Eventually.of_forall fun _ => continuous_zeroPathE) φ L hconv
  · simp only [hz, sub_zero]
    exact martingale_zero ℝ _ _
  · simp only [hz, sub_zero]
    exact memLp_const (0 : ℝ)
  · simp only [hz, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact martingale_zero ℝ _ _

example [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)] :
    AsymptoticallyTight (fun n => expMeasure (expJumpRate n)) (fun _ (_ : ℝ) => zeroPathE)
      atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_martingale_add_drift_limitPoints
    (ℱ := fun _ => expJumpFiltration) (M := fun _ _ _ => 0) (V := fun _ _ _ => 0)
    (B := fun _ _ _ => 0) (A := fun _ _ => zeroPathE) (fun _ _ => stronglyMeasurable_const)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := (0 : ℝ))) fun _ _ => rfl)
    (fun _ => Eventually.of_forall fun _ _ => by simp [zeroPathE])
    (fun _ => Locally.of_prop
      { martingale := martingale_zero ℝ _ _
        memLp := fun _ => memLp_const (0 : ℝ)
        martingale_sq_sub := by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
          exact martingale_zero ℝ _ _
        monotone := Eventually.of_forall fun _ => monotone_const
        isLevelAnnounceable := isLevelAnnounceable_of_deterministic (a := fun _ => 0)
          monotone_const })
    (fun _ => Eventually.of_forall fun _ _ _ _ => by simp [zeroPathE])
    (fun _ => Eventually.of_forall fun _ _ _ _ => by simp [zeroPathE])
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ _ => measurable_const)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := zeroPathE)) fun _ _ => rfl)
    fun φ _ L _ hconv => ae_continuous_of_weakConv_of_ae_continuous
      (μ := fun n => expMeasure (expJumpRate n)) (A := fun _ (_ : ℝ) => zeroPathE)
      (fun _ => Eventually.of_forall fun _ => continuous_zeroPathE) φ L hconv

/-! ### A rare big jump: Theorem 1.14.27 and the second assertion of Example 1.14.28 -/

/-- The amplitudes `aₙ = √(n + 1)`, with `aₙ² rₙ = 1`. -/
private noncomputable def expJumpAmp (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 1)

private theorem expJumpAmp_pos (n : ℕ) : 0 < expJumpAmp n := by unfold expJumpAmp; positivity

private theorem expJumpAmp_sq_mul_rate (n : ℕ) : expJumpAmp n ^ 2 * expJumpRate n = 1 := by
  unfold expJumpAmp expJumpRate
  rw [Real.sq_sqrt (by positivity)]
  field_simp

private theorem expJumpAmp_mul_rate (n : ℕ) : expJumpAmp n * expJumpRate n = 1 / expJumpAmp n := by
  have h := expJumpAmp_sq_mul_rate n
  have h0 := (expJumpAmp_pos n).ne'
  field_simp
  linarith

private theorem tendsto_one_div_expJumpAmp : Tendsto (fun n => 1 / expJumpAmp n) atTop (𝓝 0) := by
  have : Tendsto expJumpAmp atTop atTop := by
    unfold expJumpAmp
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact this.inv_tendsto_atTop.congr fun n => by simp only [Pi.inv_apply, one_div]

private theorem expJumpAmp_sq_mul_comp (n : ℕ) (t x : ℝ) :
    expJumpAmp n ^ 2 * expJumpComp (expJumpRate n) t x = expJumpComp 1 t x := by
  unfold expJumpComp
  rw [← mul_assoc, expJumpAmp_sq_mul_rate]

/-- The scaled compensated process `Xₙ = aₙ (1{τₙ ≤ ·} − rₙ (τₙ ∧ ·))`, `τₙ ~ Exp(rₙ)`, and its
compensator `Aₙ = τₙ ∧ ·` form a square-integrable martingale with a continuous compensator. -/
private theorem isSqIntegrableCompensated_expJumpMartPath (n : ℕ) :
    IsSqIntegrableCompensated expJumpFiltration (expMeasure (expJumpRate n))
      fun (t : ℝ≥0) x => (expJumpMartPath (expJumpRate n) (expJumpAmp n) x t,
        expJumpComp 1 t x) where
  martingale := by
    have h := (martingale_expJumpMart (expJumpRate_pos n)).smul (expJumpAmp n)
    convert h using 1
    funext t x
    simp only [expJumpMartPath_apply, Pi.smul_apply, smul_eq_mul]
  memLp := fun t => MemLp.of_bound (C := expJumpAmp n * (1 + expJumpRate n * t))
    ((measurable_const.mul (measurable_expJumpMart (expJumpRate n) t)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      simp only [expJumpMartPath_apply, Real.norm_eq_abs, abs_mul,
        abs_of_pos (expJumpAmp_pos n)]
      exact mul_le_mul_of_nonneg_left
        (abs_expJumpMart_le (expJumpRate_pos n).le t.coe_nonneg x) (expJumpAmp_pos n).le)
  martingale_sq_sub := by
    have h := (martingale_expJumpMart_sq_sub (expJumpRate_pos n)).smul (expJumpAmp n ^ 2)
    convert h using 1
    funext t x
    simp only [expJumpMartPath_apply, Pi.smul_apply, smul_eq_mul]
    rw [← expJumpAmp_sq_mul_comp n]
    ring
  monotone := Eventually.of_forall fun x => monotone_expJumpComp zero_le_one x
  isLevelAnnounceable := isLevelAnnounceable_of_continuous
    (fun t => stronglyMeasurable_expJumpComp 1 t)
    (Eventually.of_forall fun x => ⟨monotone_expJumpComp zero_le_one x,
      continuous_expJumpComp 1 x⟩)

theorem expJumpComp_one_mem_Icc (t : ℝ≥0) (x : ℝ) : expJumpComp 1 t x ∈ Icc (0 : ℝ) t := by
  have h0 : 0 ≤ expJumpComp 1 t x := by
    rw [← expJumpComp_zero 1 x]
    exact monotone_expJumpComp zero_le_one x (zero_le : (0 : ℝ≥0) ≤ t)
  refine ⟨h0, ?_⟩
  have := abs_expJumpComp_le zero_le_one t.coe_nonneg x
  rw [one_mul] at this
  exact (le_abs_self _).trans this

/-- **Non-vacuity of Theorem 1.14.27 with a random jump time and a nondegenerate predictable
compensator** (`asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator`):
`Xₙ = aₙ (1{τₙ ≤ ·} − rₙ (τₙ ∧ ·))` with `τₙ` exponential with rate `rₙ = 1/(n + 1)` and
`aₙ = √(n + 1)`, whose predictable quadratic variation `τₙ ∧ ·` is random and continuous. -/
example : AsymptoticallyTight (fun n => expMeasure (expJumpRate n))
    (fun n => expJumpMartPath (expJumpRate n) (expJumpAmp n)) atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_locally_predictable_compensator
    (ℱ := fun _ => expJumpFiltration) (A := fun _ x t => expJumpComp 1 t x)
    (fun n => (isSqIntegrableCompensated_expJumpMartPath n).martingale.stronglyAdapted)
    (asymptoticallyTight_of_forall_mem (isCompact_singleton (x := (0 : ℝ))) fun n x => by
      show expJumpMartPath (expJumpRate n) (expJumpAmp n) x 0 ∈ ({0} : Set ℝ)
      rw [expJumpMartPath_apply, NNReal.coe_zero]
      simp [expJumpMart, expJumpCount_zero, expJumpComp_zero])
    (fun n => Locally.of_prop (isSqIntegrableCompensated_expJumpMartPath n))
    (fun n => Eventually.of_forall fun x => by simp only [NNReal.coe_zero, expJumpComp_zero])
    (fun t => asymptoticallyTight_of_forall_mem isCompact_Icc
      fun n x => expJumpComp_one_mem_Icc t x)
    fun T ε hε δ hδ => tendsto_modulus_expJumpComp (r := fun _ => 1) (fun _ => zero_le_one)
      (fun _ => le_rfl) T hε hδ

theorem gaussianReal_ne_dirac {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal c v ≠ Measure.dirac c := by
  intro h
  have hac := gaussianReal_absolutelyContinuous c hv
  rw [h] at hac
  have h0 := hac (Real.volume_singleton (a := c))
  simp at h0

/-- **The second assertion of Example 1.14.28 (p. 104) is false as printed.** The book claims:
if `Xₙ` are locally square-integrable martingales with `Xₙ(0) = 0`, `⟨Xₙ⟩(t) → C(t)` in
probability for every `t` with `C` continuous and deterministic, and
`sup_{s ≤ t} |ΔXₙ(s)| → 0` in probability, then `Xₙ ⇝ X`, a continuous Gaussian martingale with
`var X(t) = C(t)`. Here `Xₙ = aₙ (1{τₙ ≤ ·} − rₙ (τₙ ∧ ·))` with `τₙ` exponential with rate
`rₙ = 1/(n + 1)` and `aₙ = √(n + 1)`: `(Xₙ, ⟨Xₙ⟩)` with `⟨Xₙ⟩(t) = τₙ ∧ t` is a square-integrable
martingale with a continuous compensator, `Xₙ(0) = 0`, `⟨Xₙ⟩(t) → t` in probability (so
`C(t) = t`), and with probability tending to one `Xₙ` is continuous on `[0, T]` (it jumps only at
`τₙ`, and `P(τₙ ≤ T) → 0`), so its jumps tend to zero in probability. But `Xₙ(t) → 0` in
probability, so every weak limit `L` concentrated on continuous paths has `L ∘ π_t⁻¹ = δ₀`, not
`N(0, t)`.

The rare big jump of size `aₙ` carries the whole predictable quadratic variation: the
conditional Lindeberg condition fails (`|x|² 1{|x| > ε} ∗ νₙ(t) = ⟨Xₙ⟩(t) → t`). Jacod and
Shiryaev (1987), Theorem VIII.3.22 and Corollary VIII.3.24 (p. 435), need it (their
Theorem VIII.3.12 (pp. 432–433), cited by the book, is stated for the quadratic variation
`[Xₙ]` or the truncated second characteristic, under their condition 3.13). The corrected
statement adds the conditional Lindeberg condition; see
`EmpiricalProcess.Weak.SkorokhodMartingaleGaussian`.

The book's further claim on p. 105, that the two conditions are equivalent to `[Xₙ](t) → C(t)`,
also fails, in both directions; this is not formalized (the quadratic variation `[X]` is not
defined in this library). The same sequence has `[Xₙ](t) = (n + 1) 1{τₙ ≤ t} → 0` in probability,
so the two conditions hold while `[Xₙ](t) → t` fails. Conversely, adding to a Brownian motion an
independent copy of this sequence gives `[Xₙ](t) → t` while `⟨Xₙ⟩(t) → 2t`. -/
theorem exists_not_gaussian_of_tendsto_compensator_of_continuousOn
    [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)] :
    ∃ (μ : ℕ → Measure ℝ) (_ : ∀ n, IsProbabilityMeasure (μ n))
      (X : ℕ → ℝ → SkorokhodHalfLine ℝ) (A : ℕ → ℝ≥0 → ℝ → ℝ),
      (∀ n, IsSqIntegrableCompensated expJumpFiltration (μ n)
        fun t x => (X n x t, A n t x)) ∧
      (∀ n x, X n x 0 = 0) ∧ (∀ n x, A n 0 x = 0) ∧
      (∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
        Tendsto (fun n => μ n {x | ε < |A n t x - t|}) atTop (𝓝 0)) ∧
      (∀ T : ℝ≥0, Tendsto (fun n => μ n {x | ¬ ContinuousOn (X n x) (Iic T)}) atTop (𝓝 0)) ∧
      ∀ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L → WeakConv μ X atTop L →
        (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) → ∀ t : ℝ≥0, 0 < t →
          L.map (fun z => z t) ≠ gaussianReal 0 t := by
  set μ : ℕ → Measure ℝ := fun n => expMeasure (expJumpRate n) with hμ
  set X : ℕ → ℝ → SkorokhodHalfLine ℝ :=
    fun n => expJumpMartPath (expJumpRate n) (expJumpAmp n) with hX
  -- `Xₙ(t) → 0` in probability
  have hX0 : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ n {x | ε < |X n x t|}) atTop (𝓝 0) := by
    intro t ε hε
    have hlim : Tendsto (fun n => 1 / expJumpAmp n * t) atTop (𝓝 0) := by
      simpa using tendsto_one_div_expJumpAmp.mul_const (t : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_expMeasure_Iic t) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    refine measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq, mem_Iic] at hx ⊢
    by_contra hxt
    push Not at hxt
    have hcount : expJumpCount t x = 0 := ite_eq_right fun h => absurd h.2 (not_le.2 hxt)
    have hb := abs_expJumpComp_le (expJumpRate_pos n).le t.coe_nonneg x
    rw [hX, expJumpMartPath_apply, expJumpMart, hcount, zero_sub, mul_neg, abs_neg, abs_mul,
      abs_of_pos (expJumpAmp_pos n)] at hx
    have : expJumpAmp n * |expJumpComp (expJumpRate n) t x| ≤ 1 / expJumpAmp n * t := by
      rw [← expJumpAmp_mul_rate, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (expJumpAmp_pos n).le
    linarith
  refine ⟨μ, fun n => inferInstance, X, fun _ t x => expJumpComp 1 t x,
    isSqIntegrableCompensated_expJumpMartPath, fun n x => ?_, fun n x => expJumpComp_zero 1 x,
    fun t ε hε => ?_, fun T => ?_, fun L hL hconv hcont t ht => ?_⟩
  · rw [hX, expJumpMartPath_apply, NNReal.coe_zero]
    simp [expJumpMart, expJumpCount_zero, expJumpComp_zero]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_expMeasure_Iic t) (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq, mem_Iic] at hx ⊢
    by_contra hxt
    push Not at hxt
    rw [expJumpComp_of_lt t.coe_nonneg hxt, one_mul, sub_self, abs_zero] at hx
    exact absurd hx (not_lt.2 hε.le)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_expMeasure_Iic T) (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq, mem_Iic] at hx ⊢
    by_contra hxT
    push Not at hxT
    refine hx (ContinuousOn.congr (f := fun t : ℝ≥0 => -(expJumpAmp n *
      expJumpComp (expJumpRate n) t x))
      ((continuous_const.mul (continuous_expJumpComp _ x)).neg.continuousOn) fun t ht => ?_)
    have ht' : (t : ℝ) ≤ T := ht
    have hcount : expJumpCount t x = 0 :=
      ite_eq_right fun h => absurd h.2 (not_le.2 (lt_of_le_of_lt ht' hxT))
    rw [hX, expJumpMartPath_apply, expJumpMart, hcount]
    ring
  · intro heq
    have hm := hconv.apply_skorokhodHalfLine (k := 1) (fun _ => t)
      (fun _ => hcont.mono fun z hz => hz.continuousAt)
    have h1 := hm.map (continuous_apply (0 : Fin 1))
    rw [Measure.map_map (measurable_pi_apply 0)
      (measurable_skorokhodHalfLine_apply_fin (E := ℝ) fun _ => t)] at h1
    have h2 : WeakConv μ (fun n x => X n x t) atTop (Measure.dirac 0) :=
      (weakConv_dirac_iff 0).2 fun ε hε => by
        simpa only [Real.dist_eq, sub_zero] using hX0 t ε hε
    have h3 : L.map (fun z => z t) = Measure.dirac 0 := WeakConv.unique h1 h2
    rw [h3] at heq
    exact gaussianReal_ne_dirac (ne_of_gt ht) 0 heq.symm

end Examples

end EmpiricalProcess
