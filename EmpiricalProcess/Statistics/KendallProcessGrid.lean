/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessCdfGraph
import EmpiricalProcess.Weak.GaussianLimit

/-!
# Deterministic grid continuity of empirical Kendall paths

Empirical joint distribution values are integer multiples of `1/n`, also in the presence of
ties. At `3/8`, every empirical Kendall path with sample size `8m+1` is continuous whenever
its population centering is continuous there. This is a supporting obstruction; no
counterexample to Corollary 3.13.20 is asserted by this module alone.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

private theorem isClosed_setOf_continuousAt_comp {T Y : Type*} [TopologicalSpace Y]
    (φ : Y → T) (y₀ : Y) :
    IsClosed {z : LInf T | ContinuousAt (fun y => z (φ y)) y₀} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  change ContinuousAt (fun y => z (φ y)) y₀
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz ε hε
  refine ⟨univ, univ_mem, fun y => w (φ y), hw, fun y _ => hεu ?_⟩
  rw [Real.dist_eq]
  exact (abs_apply_sub_le z w (φ y)).trans_lt (by rw [← dist_eq_norm]; exact hzw)

/-- A lower empirical CDF value is its integer rank divided by the sample size. -/
theorem exists_empDistrib_eq_inv_mul_nat {𝒳 : Type*} [Preorder 𝒳] {n : ℕ}
    (y : Fin n → 𝒳) (z : 𝒳) : ∃ r : ℕ, empDistrib y z = (n : ℝ)⁻¹ * r := by
  classical
  refine ⟨(Finset.univ.filter fun i => y i ≤ z).card, ?_⟩
  simp [empDistrib, indicator, Finset.sum_boole]

private theorem rank_ne_three_eighths (m r : ℕ) :
    (((8 * m + 1 : ℕ) : ℝ))⁻¹ * r ≠ 3 / 8 := by
  intro h
  have hn : (((8 * m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have he : 8 * (r : ℝ) = 24 * (m : ℝ) + 3 := by
    have h' := congrArg (fun q : ℝ => 8 * (((8 * m + 1 : ℕ) : ℝ)) * q) h
    field_simp at h'
    norm_num [Nat.cast_add, Nat.cast_mul] at h'
    nlinarith
  have he' : 8 * r = 24 * m + 3 := by exact_mod_cast he
  omega

private theorem continuousAt_indicator_threshold {r t : ℝ} (h : r ≠ t) :
    ContinuousAt (fun θ => (Iic θ).indicator (1 : ℝ → ℝ) r) t := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [lt_mem_nhds hlt] with θ hθ
    exact (indicator_of_mem (show r ∈ Iic θ from hθ.le) (1 : ℝ → ℝ)).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds hgt] with θ hθ
    exact (indicator_of_notMem (show r ∉ Iic θ from not_le.2 hθ) (1 : ℝ → ℝ)).symm

/-- Kendall's path is continuous at a parameter which is not an estimated CDF value, if the
population centering is continuous there. This assertion does not require distinct samples. -/
theorem continuousAt_kendallProcess_of_ne {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (η₀ ηₙ : 𝒳 → ℝ) (T : Set ℝ)
    {n : ℕ} (y : Fin n → 𝒳) (t : T)
    (hK : ContinuousAt (fun θ : ℝ =>
      ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) (η₀ z) ∂P) (t : ℝ))
    (hne : ∀ i, ηₙ (y i) ≠ (t : ℝ)) :
    ContinuousAt (fun θ : T => kendallProcess P η₀ ηₙ T y θ) t := by
  have hc : ContinuousAt (fun θ : ℝ => Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i, (Iic θ).indicator (1 : ℝ → ℝ) (ηₙ (y i)) -
        ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) (η₀ z) ∂P)) (t : ℝ) := by
    exact (((tendsto_finsetSum _ fun i _ =>
      continuousAt_indicator_threshold (hne i)).const_mul _).sub hK).const_mul _
  exact hc.comp continuous_subtype_val.continuousAt

/-- At sample sizes `8m+1`, every actual empirical Kendall path is continuous at `3/8`,
provided its population centering is continuous there. Coordinate ties are allowed. -/
theorem continuousAt_kendallProcess_edf_three_eighths {𝒳 : Type*} [MeasurableSpace 𝒳]
    [Preorder 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P] (T : Set ℝ) (ht : 3 / 8 ∈ T)
    (hK : ContinuousAt (fun θ : ℝ => ∫ z, (Iic θ).indicator (1 : ℝ → ℝ)
      (P.real (Iic z)) ∂P) (3 / 8)) (m : ℕ) (y : Fin (8 * m + 1) → 𝒳) :
    ContinuousAt (fun θ : T => kendallProcess P (fun z => P.real (Iic z))
      (empDistrib y) T y θ) ⟨3 / 8, ht⟩ := by
  apply continuousAt_kendallProcess_of_ne P _ _ T y ⟨3 / 8, ht⟩ hK
  intro i
  obtain ⟨r, hr⟩ := exists_empDistrib_eq_inv_mul_nat y (y i)
  rw [hr]
  exact rank_ne_three_eighths _ _

/-- Any weak limit along sample sizes `8m+1` is concentrated on Kendall paths continuous at
`3/8`, when the population centering is continuous there. The process maps need not be
measurable: this follows from closed-set Portmanteau for outer weak convergence. -/
theorem ae_continuousAt_of_weakConv_kendall_grid {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [Preorder 𝒳] [MeasurableSpace Ω] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Set ℝ) (ht : 3 / 8 ∈ T)
    (hK : ContinuousAt (fun θ : ℝ => ∫ z, (Iic θ).indicator (1 : ℝ → ℝ)
      (P.real (Iic z)) ∂P) (3 / 8)) (X : ℕ → Ω → 𝒳)
    (ν : Measure (LInf T)) [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun m ω => kendallProcess P
      (fun z => P.real (Iic z)) (empDistrib (fun i : Fin (8 * m + 1) => X i ω)) T
      (fun i : Fin (8 * m + 1) => X i ω)) atTop ν) :
    ∀ᵐ z ∂ν, ContinuousAt (fun θ : T => z θ) ⟨3 / 8, ht⟩ := by
  let C : Set (LInf T) := {z | ContinuousAt (fun θ : T => z θ) ⟨3 / 8, ht⟩}
  have hC : IsClosed C := isClosed_setOf_continuousAt_comp (fun θ : T => θ) (⟨3 / 8, ht⟩ : T)
  have h := hw.limsup_measure_le_of_isClosed hC
  have he : ∀ m : ℕ, μ {ω | kendallProcess P (fun z => P.real (Iic z))
      (empDistrib (fun i : Fin (8 * m + 1) => X i ω)) T
        (fun i : Fin (8 * m + 1) => X i ω) ∈ C} = 1 := by
    intro m
    have hset : {ω | kendallProcess P (fun z => P.real (Iic z))
        (empDistrib (fun i : Fin (8 * m + 1) => X i ω)) T
          (fun i : Fin (8 * m + 1) => X i ω) ∈ C} = univ := by
      apply eq_univ_of_forall
      intro ω
      exact continuousAt_kendallProcess_edf_three_eighths P T ht hK m _
    rw [hset, measure_univ]
  have hν : ν C = 1 := le_antisymm prob_le_one (by simpa only [he, limsup_const] using h)
  exact (mem_ae_iff_prob_eq_one hC.measurableSet).2 hν

/-- Gaussian increment limits with a positive limiting variance obstruct uniform weak
convergence of Kendall's process when their parameter pairs approach `3/8`. The grid
subsequence forces continuity at that point, contradicting those Gaussian marginals. -/
theorem not_weakConv_kendall_grid_of_gaussian_increment_limit
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Preorder 𝒳] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Set ℝ) (ht : 3 / 8 ∈ T)
    (hK : ContinuousAt (fun θ : ℝ => ∫ z, (Iic θ).indicator (1 : ℝ → ℝ)
      (P.real (Iic z)) ∂P) (3 / 8)) (X : ℕ → Ω → 𝒳)
    (tPlus tMinus : ℕ → T)
    (hPlus : Tendsto tPlus atTop (𝓝 (⟨3 / 8, ht⟩ : T)))
    (hMinus : Tendsto tMinus atTop (𝓝 (⟨3 / 8, ht⟩ : T)))
    (v : ℕ → ℝ≥0) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv : Tendsto (fun j => (v j : ℝ)) atTop (𝓝 v₀))
    (hCLT : ∀ j : ℕ, WeakConv (fun _ : ℕ => μ) (fun n ω =>
      kendallProcess P (fun z => P.real (Iic z))
        (empDistrib (fun i : Fin n => X i ω)) T (fun i : Fin n => X i ω) (tPlus j) -
      kendallProcess P (fun z => P.real (Iic z))
        (empDistrib (fun i : Fin n => X i ω)) T (fun i : Fin n => X i ω) (tMinus j))
          atTop (gaussianReal 0 (v j)))
    (ν : Measure (LInf T)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) (fun n ω => kendallProcess P
      (fun z => P.real (Iic z)) (empDistrib (fun i : Fin n => X i ω)) T
      (fun i : Fin n => X i ω)) atTop ν := by
  let Z : ℕ → Ω → LInf T := fun n ω => kendallProcess P (fun z => P.real (Iic z))
    (empDistrib (fun i : Fin n => X i ω)) T (fun i : Fin n => X i ω)
  change ¬ WeakConv (fun _ : ℕ => μ) Z atTop ν
  change ∀ j, WeakConv (fun _ : ℕ => μ)
    (fun n ω => Z n ω (tPlus j) - Z n ω (tMinus j)) atTop (gaussianReal 0 (v j)) at hCLT
  intro hw
  have hτ : Tendsto (fun m : ℕ => 8 * m + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b, fun m hm => ?_⟩
    omega
  have hwτ : WeakConv (fun _ : ℕ => μ) (fun m ω => Z (8 * m + 1) ω) atTop ν :=
    fun φ => (hw φ).comp hτ
  have hC := ae_continuousAt_of_weakConv_kendall_grid P μ T ht hK X ν hwτ
  let d : ℕ → LInf T → ℝ := fun j z => z (tPlus j) - z (tMinus j)
  have hd : ∀ j, Continuous (d j) := fun j =>
    (continuous_apply_linf (tPlus j)).sub (continuous_apply_linf (tMinus j))
  have hLaw : ∀ j, ν.map (d j) = gaussianReal 0 (v j) := fun j =>
    (hw.map (hd j)).unique (hCLT j)
  have hae : ∀ᵐ z ∂ν, Tendsto (fun j => d j z) atTop (𝓝 0) := by
    filter_upwards [hC] with z hz
    simpa only [d, Function.comp_apply, sub_self] using
      (hz.tendsto.comp hPlus).sub (hz.tendsto.comp hMinus)
  have hp : TendstoInMeasure ν d atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun j => (hd j).aestronglyMeasurable) hae
  have htails : ∀ η : ℝ, 0 < η → Tendsto
      (fun j => gaussianReal 0 (v j) {x | η ≤ |x|}) atTop (𝓝 0) := by
    intro η hη
    have h := (tendstoInMeasure_iff_norm.1 hp) η hη
    have he : ∀ j, gaussianReal 0 (v j) {x | η ≤ |x|} = ν {z | η ≤ |d j z|} := by
      intro j
      rw [← hLaw j, Measure.map_apply (hd j).measurable
        (measurableSet_le measurable_const continuous_abs.measurable)]
      rfl
    simpa only [he, sub_zero, Real.norm_eq_abs] using h
  have hzero := tendsto_sqrt_var_of_gaussianReal (m := fun _ : ℕ => 0) (v := v) htails
  have hpos : Tendsto (fun j => Real.sqrt (v j : ℝ)) atTop (𝓝 (Real.sqrt v₀)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hv
  have he : (0 : ℝ) = Real.sqrt v₀ := tendsto_nhds_unique hzero hpos
  have hp₀ := Real.sqrt_pos.2 hv₀
  linarith

end EmpiricalProcess
