/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BracketingMaximal
import DependentEmpiricalProcess.EmpiricalConvergence
import DependentEmpiricalProcess.FiniteDimensional

/-!
# The Donsker theorem with bracketing for absolutely regular sequences

* `isPointwiseCenteredBounded_of_betaBracketing`: a class with finite bracketing numbers is pointwise bounded.
* `exists_weakConv_empProcLInfOf_of_isAbsolutelyRegular`: **the theorem of Doukhan, Massart, and Rio (1995)**.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒳 : Type*}
  [MeasurableSpace 𝒳] {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {F : Set (𝒳 → ℝ)}

/-- A class of integrable functions covered by finitely many brackets of finite `L₁` size is bounded at every point,
after centering. -/
theorem isPointwiseCenteredBounded_of_cover {P : Measure 𝒳} (hF : ∀ f ∈ F, Integrable f P) {N : ℕ}
    {l u : Fin N → 𝒳 → ℝ} (hlu : ∀ i, Integrable (u i - l i) P) (hcov : ∀ f ∈ F, ∃ i, l i ≤ f ∧ f ≤ u i) :
    IsPointwiseCenteredBounded P F := by
  classical
  intro x
  let g : Fin N → ℝ := fun i => if h : ∃ f ∈ F, l i ≤ f ∧ f ≤ u i then |∫ y, h.choose y ∂P| else 0
  have hg : ∀ i, 0 ≤ g i := fun i => by simp only [g]; split_ifs <;> positivity
  have hw : ∀ i, 0 ≤ ∫ y, |(u i - l i) y| ∂P := fun i => integral_nonneg fun _ => abs_nonneg _
  refine ⟨∑ i, (|l i x| + |u i x| + g i + ∫ y, |(u i - l i) y| ∂P), ?_⟩
  rintro _ ⟨f, rfl⟩
  obtain ⟨i, hi1, hi2⟩ := hcov f f.2
  have hex : ∃ f ∈ F, l i ≤ f ∧ f ≤ u i := ⟨f, f.2, hi1, hi2⟩
  have h1 : |f.1 x| ≤ |l i x| + |u i x| := by
    have := abs_le_max_abs_abs (hi1 x) (hi2 x)
    exact this.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : |∫ y, f.1 y ∂P| ≤ g i + ∫ y, |(u i - l i) y| ∂P := by
    obtain ⟨hc, hc1, hc2⟩ := hex.choose_spec
    have e : g i = |∫ y, hex.choose y ∂P| := dite_eq_left hex
    have h3 : |∫ y, f.1 y ∂P - ∫ y, hex.choose y ∂P| ≤ ∫ y, |(u i - l i) y| ∂P := by
      rw [← integral_sub (hF _ f.2) (hF _ hc)]
      refine (abs_integral_le_integral_abs).trans
        (integral_mono ((hF _ f.2).sub (hF _ hc)).abs (hlu i).abs fun y => ?_)
      have a1 := hi1 y; have a2 := hi2 y; have a3 := hc1 y; have a4 := hc2 y
      simp only [Pi.sub_apply]
      exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
    have h4 := abs_sub_abs_le_abs_sub (∫ y, f.1 y ∂P) (∫ y, hex.choose y ∂P)
    rw [e]; linarith
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => |l i x| + |u i x| + g i + ∫ y, |(u i - l i) y| ∂P)
    (fun j _ => ?_) (Finset.mem_univ i))
  · have := abs_sub (f.1 x) (∫ y, f.1 y ∂P)
    change |f.1 x - ∫ y, f.1 y ∂P| ≤ _
    linarith
  · have := hg j; have := hw j; positivity

theorem isPointwiseCenteredBounded_of_betaBracketing {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hFm : ∀ f ∈ F, Measurable f) (hFb : ∀ f ∈ F, betaNormSq P b f ≠ ∞) {δ : ℝ} (hδ : 0 < δ)
    (hJ : betaBracketingIntegral (fun _ : ℕ => P) b δ F ≠ ∞) : IsPointwiseCenteredBounded P F := by
  obtain ⟨B, hB⟩ := exists_cover_of_bracketingNumber_ne_top
    (bracketingNumber_ne_top_of_bracketingIntegral_ne_top hδ hJ hδ)
  have hL : ∀ {h : 𝒳 → ℝ}, Measurable h → betaNorm P b h ≠ ∞ → Integrable h P := fun hm h =>
    (memLp_two_of_betaNorm_ne_top hm h).integrable one_le_two
  refine isPointwiseCenteredBounded_of_cover (l := fun i => (B i).1) (u := fun i => (B i).2)
    (fun f hf => hL (hFm f hf) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hFb f hf))) (fun i => ?_)
    fun f hf => hB.2 f hf
  refine hL ((hB.1 i).1.2.sub (hB.1 i).1.1) (ne_top_of_lt (lt_of_le_of_lt ?_ (hB.1 i).2.2))
  exact le_iSup (fun _ : ℕ => betaNorm P b ((B i).2 - (B i).1)) 0

/-- **The Donsker theorem with bracketing for absolutely regular sequences** (Doukhan, Massart, and Rio, 1995). The
sequence is absolutely regular with coefficients `b k → 0`, and the pairs `(X s, X (s + k))` have the same distribution
as `(X 0, X k)`. The functions have a finite norm `‖f‖ ^ 2 = ∫₀¹ (∑ₖ 1{u < b k}) Q_f(u) ^ 2 du`, and the bracketing
integral for this norm is finite. Then the empirical process converges weakly in `ℓ^∞(F)` to a tight Gaussian process
with the long-run covariances of the functions. The sequence may start at time zero, no envelope is assumed, and the
suprema need not be measurable. -/
theorem exists_weakConv_empProcLInfOf_of_isAbsolutelyRegular (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsPairwiseStationary μ X) (hb : Tendsto b atTop (𝓝 0)) (hne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f)
    (hFb : ∀ f ∈ F, betaNormSq (μ.map (X 0)) b f ≠ ∞) {δ : ℝ} (hδ : 0 < δ)
    (hJ : betaBracketingIntegral (fun _ : ℕ => μ.map (X 0)) b δ F ≠ ∞) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → F), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have : Nonempty F := hne.to_subtype
  have hFi : ∀ f ∈ F, Integrable f (μ.map (X 0)) := fun f hf =>
    (memLp_two_of_betaNorm_ne_top (hFm f hf) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hFb f hf))).integrable
      one_le_two
  refine ⟨isPointwiseCenteredBounded_of_betaBracketing hFm hFb hδ hJ, ?_⟩
  exact exists_weakConv_empProcLInfOf_of_centeredSum hX.measurable hst.map_eq hFm hFi _
    (fun k φ => multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)))
    (fun k φ => tendstoInDistribution_empProc_of_isStronglyMixing hX.isStronglyMixing hst (fun j => hFm _ (φ j).2)
      fun j => hFb _ (φ j).2) fun x hx η hη => exists_cells_eventually_measure_le hX hst.map_eq hb hne hFm hδ hJ hx hη

end DependentEmpiricalProcess
