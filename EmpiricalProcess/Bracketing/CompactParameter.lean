/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Parametric
import EmpiricalProcess.Bracketing.GlivenkoCantelli

/-!
# Bracketing numbers of continuous families on a compact parameter space

A family of functions that is continuous in a parameter from a compact space, with an integrable envelope, has finite
`L₁(P)` bracketing numbers. No rate comes from continuity alone.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace EmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- A family of functions that is continuous in a parameter from a compact space, with an integrable envelope, has
finite `L₁(P)` bracketing numbers. -/
theorem l1BracketingNumber_ne_top_of_continuous_of_compactSpace {Θ : Type*} [PseudoMetricSpace Θ] [CompactSpace Θ]
    {f : Θ → 𝒳 → ℝ} (hfm : ∀ θ, Measurable (f θ)) (hfc : ∀ x, Continuous fun θ => f θ x) {G : 𝒳 → ℝ}
    (hG : Integrable G P) (hfG : ∀ θ x, |f θ x| ≤ G x) {ε : ℝ} (hε : 0 < ε) :
    l1BracketingNumber P (ENNReal.ofReal ε) (Set.range f) ≠ ⊤ := by
  classical
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · refine ne_top_of_le_ne_top (ENat.natCast_ne_top 0) (iInf₂_le_of_le 0 ⟨Fin.elim0, fun i => i.elim0, ?_⟩ le_rfl)
    rintro _ ⟨θ, -⟩
    exact (hΘ.false θ).elim
  -- the modulus of continuity at `θ`, over a dense sequence
  set d := TopologicalSpace.denseSeq Θ with hd
  set r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  set w : Θ → ℕ → 𝒳 → ℝ := fun θ k x => ⨆ n, if dist (d n) θ < r k then |f (d n) x - f θ x| else 0 with hw
  have hbd : ∀ θ k x n, (if dist (d n) θ < r k then |f (d n) x - f θ x| else 0) ≤ 2 * G x := fun θ k x n => by
    have h1 := abs_le.1 (hfG (d n) x)
    have h2 := abs_le.1 (hfG θ x)
    split_ifs
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · linarith
  have hba : ∀ θ k x, BddAbove (Set.range fun n => if dist (d n) θ < r k then |f (d n) x - f θ x| else 0) :=
    fun θ k x => ⟨2 * G x, by rintro _ ⟨n, rfl⟩; exact hbd θ k x n⟩
  have hwG : ∀ θ k x, w θ k x ≤ 2 * G x := fun θ k x => ciSup_le (hbd θ k x)
  have hw0 : ∀ θ k x, 0 ≤ w θ k x := fun θ k x => Real.iSup_nonneg fun n => by split_ifs <;> positivity
  have hwm : ∀ θ k, Measurable (w θ k) := fun θ k => Measurable.iSup fun n => by
    by_cases h : dist (d n) θ < r k
    · simp only [h, ite_true]
      exact continuous_abs.measurable.comp ((hfm _).sub (hfm _))
    · simp only [h, ite_false]
      exact measurable_const
  have hwi : ∀ θ k, Integrable (w θ k) P := fun θ k =>
    (hG.const_mul 2).mono' (hwm θ k).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 θ k x)]; exact hwG θ k x)
  have hdom : ∀ θ k θ' x, dist θ' θ < r k → |f θ' x - f θ x| ≤ w θ k x := fun θ k θ' x h => by
    have hcl : θ' ∈ closure (Metric.ball θ (r k) ∩ Set.range d) :=
      (TopologicalSpace.denseRange_denseSeq Θ).open_subset_closure_inter Metric.isOpen_ball h
    have hc : IsClosed {t | |f t x - f θ x| ≤ w θ k x} :=
      isClosed_le (continuous_abs.comp ((hfc x).sub continuous_const)) continuous_const
    refine closure_minimal ?_ hc hcl
    rintro _ ⟨h1, n, rfl⟩
    have h2 := le_ciSup (hba θ k x) n
    simp only [Metric.mem_ball.1 h1, ite_true] at h2
    exact h2
  have hlim : ∀ θ, Tendsto (fun k => ∫ x, w θ k x ∂P) atTop (𝓝 0) := fun θ => by
    have : Tendsto (fun k => ∫ x, w θ k x ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * G x) (fun k => (hwm θ k).aestronglyMeasurable)
        (hG.const_mul 2) (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hw0 θ k x)]; exact hwG θ k x
      · refine Metric.tendsto_atTop.2 fun η hη => ?_
        obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (hfc x).continuousAt (η / 2) (by positivity)
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
        refine ⟨K, fun k hk => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw0 θ k x)]
        refine lt_of_le_of_lt (ciSup_le fun n => ?_) (half_lt_self hη)
        split_ifs with h
        · have hrk : r k ≤ r K := one_div_le_one_div_of_le (by positivity) (by
            have : (K : ℝ) ≤ k := by exact_mod_cast hk
            linarith)
          exact (hδ' ((h.trans_le hrk).trans hK)).le
        · positivity
    simpa using this
  choose k hk using fun θ => ((tendsto_order.1 (hlim θ)).2 (ε / 2) (by positivity)).exists
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun θ => Metric.ball θ (r (k θ)))
    (fun θ => Metric.isOpen_ball) fun θ _ => Set.mem_iUnion.2 ⟨θ, Metric.mem_ball_self (hr0 _)⟩
  have hfi : ∀ θ, Integrable (f θ) P := fun θ =>
    hG.mono' (hfm θ).aestronglyMeasurable (Eventually.of_forall fun x => hfG θ x)
  let e := t.equivFin
  let b : Fin t.card → (𝒳 → ℝ) × (𝒳 → ℝ) := fun i =>
    (fun x => f (e.symm i) x - w (e.symm i) (k (e.symm i)) x, fun x => f (e.symm i) x + w (e.symm i) (k (e.symm i)) x)
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top t.card)
    (iInf₂_le_of_le t.card ⟨b, fun i => ⟨⟨?_, ?_, ?_, ?_⟩, fun x => ?_, ?_⟩, ?_⟩ le_rfl)
  · exact (hfm _).sub (hwm _ _)
  · exact (hfm _).add (hwm _ _)
  · exact (hfi _).sub (hwi _ _)
  · exact (hfi _).add (hwi _ _)
  · have := hw0 (e.symm i) (k (e.symm i)) x
    simp only [b]
    linarith
  · have h1 : (b i).2 - (b i).1 = fun x => 2 * w (e.symm i) (k (e.symm i)) x := by
      funext x; simp only [b, Pi.sub_apply]; ring
    have h2 : ∫⁻ x, ‖2 * w (e.symm i) (k (e.symm i)) x‖ₑ ∂P =
        ENNReal.ofReal (∫ x, 2 * w (e.symm i) (k (e.symm i)) x ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal ((hwi _ _).const_mul 2) (Eventually.of_forall fun x =>
        mul_nonneg zero_le_two (hw0 _ _ x))]
      exact lintegral_congr fun x => Real.eNorm_eq_ofReal (mul_nonneg zero_le_two (hw0 _ _ x))
    rw [l1BracketSize, h1, eLpNorm_one_eq_lintegral_eNorm ((hwm _ _).const_mul 2).aestronglyMeasurable, h2,
      integral_const_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith [hk (e.symm i)])
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨θ', hθ', hmem⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ θ))
    refine ⟨e ⟨θ', hθ'⟩, ?_⟩
    have h1 : ∀ x, |f θ x - f θ' x| ≤ w θ' (k θ') x := fun x => hdom θ' (k θ') θ x hmem
    simp only [b, Equiv.symm_apply_apply]
    exact ⟨fun x => by linarith [(abs_le.1 (h1 x)).1], fun x => by linarith [(abs_le.1 (h1 x)).2]⟩

end EmpiricalProcess
