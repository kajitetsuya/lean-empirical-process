/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.EntropyDonsker
import DependentEmpiricalProcess.OrthantChaining
import EmpiricalProcess.Statistics.SurvivalDonsker

/-!
# Empirical distribution functions of absolutely regular sequences

The Donsker theorem for multivariate empirical distribution functions of strictly stationary absolutely regular sequences
with summable coefficients. No rate is needed beyond summability, the condition does not depend on the dimension, and the
distributions may have atoms. `DependentEmpiricalProcess.DistributionFunction` has the corresponding theorems under strong
mixing at a polynomial rate.

* `isVCClass_range_orthant`, `isPointwiseMeasurable_indicator_orthant`: the sets `{y | ∀ j, φ j y ≤ u j}` form a VC class,
  and their indicators a pointwise measurable class.
* `exists_weakConv_empProcLInfOf_orthant_of_isAbsolutelyRegular`: the theorem for these sets.
* `exists_weakConv_empProcLInfOf_Iic_pi_of_isAbsolutelyRegular`: **multivariate distribution functions**.
* `exists_weakConv_empProcLInfOf_Iic_of_isAbsolutelyRegular`: **distribution functions** on the line.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess LongRunVariance StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ}

theorem isVCClass_range_orthant (φ : ι → 𝒳 → ℝ) : IsVCClass (range (orthant φ)) := by
  refine (isVCClass_range_Iic_pi.preimage fun y j => φ j y).mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨Iic u, mem_range_self u, by ext y; rfl⟩

variable [MeasurableSpace 𝒳]

theorem isPointwiseMeasurable_indicator_orthant {φ : ι → 𝒳 → ℝ} (hφ : ∀ j, Measurable (φ j)) :
    IsPointwiseMeasurable (range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) := by
  refine ⟨?_, range fun q : ι → ℚ => (orthant φ fun j => (q j : ℝ)).indicator 1, ?_, countable_range _, ?_⟩
  · rintro _ ⟨u, rfl⟩
    refine measurable_one.indicator ?_
    simp only [orthant, ofPred_forall]
    exact .iInter fun j => measurableSet_le (hφ j) measurable_const
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨u, rfl⟩
    choose q _ hq hlim using fun j => Real.exists_seq_rat_strictAnti_tendsto (u j)
    refine ⟨_, fun m => ⟨fun j => q j m, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ orthant φ u
    · refine tendsto_const_nhds.congr fun m => ?_
      have hm : x ∈ orthant φ fun j => (q j m : ℝ) := fun j => (hx j).trans (hq j m).le
      simp only [indicator_of_mem hx, indicator_of_mem hm]
    · obtain ⟨j, hj⟩ := not_forall.1 hx
      refine tendsto_const_nhds.congr' (((hlim j).eventually (gt_mem_nhds (not_le.1 hj))).mono fun m hm => ?_)
      have hm' : x ∉ orthant φ fun j => (q j m : ℝ) := fun h => (not_le.2 hm) (h j)
      simp only [indicator_of_notMem hx, indicator_of_notMem hm']

/-- **The Donsker theorem for orthants under absolute regularity.** The functions `φ j` are arbitrary measurable functions,
finitely many, and the class consists of the indicators of the sets `{y | ∀ j, φ j y ≤ u j}`. -/
theorem exists_weakConv_empProcLInfOf_orthant_of_isAbsolutelyRegular [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳]
    {X : ℕ → Ω → 𝒳} {φ : ι → 𝒳 → ℝ} (hφ : ∀ j, Measurable (φ j)) (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) {F : Set (𝒳 → ℝ)} (hF : F = range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (ψ : Fin k → F), ν.map (coordVec ψ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (ψ j).1)) := by
  obtain rfl : F = indicatorClass (range (orthant φ)) := by rw [hF, indicatorClass, ← range_comp]; rfl
  exact exists_weakConv_empProcLInfOf_of_isVCClass hX hst hb (range_nonempty _) (isVCClass_range_orthant φ)
    (hF ▸ isPointwiseMeasurable_indicator_orthant hφ)

/-- **The Donsker theorem for multivariate empirical distribution functions under absolute regularity.** For a strictly
stationary sequence of random vectors with summable absolute regularity coefficients, the empirical process over the lower
orthants converges weakly in `ℓ^∞` to a tight Gaussian process. No condition is imposed on the distribution of the
vectors. -/
theorem exists_weakConv_empProcLInfOf_Iic_pi_of_isAbsolutelyRegular [IsProbabilityMeasure μ] {X : ℕ → Ω → ι → ℝ}
    (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) (hb : Summable b) {F : Set ((ι → ℝ) → ℝ)}
    (hF : F = range fun u : ι → ℝ => (Iic u).indicator (1 : (ι → ℝ) → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (ψ : Fin k → F), ν.map (coordVec ψ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (ψ j).1)) :=
  exists_weakConv_empProcLInfOf_orthant_of_isAbsolutelyRegular (φ := fun j y => y j) (fun j => measurable_pi_apply j) hX hst hb hF

/-- **The Donsker theorem for empirical distribution functions under absolute regularity.** -/
theorem exists_weakConv_empProcLInfOf_Iic_of_isAbsolutelyRegular [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) (hb : Summable b) {F : Set (ℝ → ℝ)}
    (hF : F = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (ψ : Fin k → F), ν.map (coordVec ψ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (ψ j).1)) := by
  refine exists_weakConv_empProcLInfOf_orthant_of_isAbsolutelyRegular (ι := Unit) (φ := fun _ y => y) (fun _ => measurable_id)
    hX hst hb ?_
  have h : ∀ u : Unit → ℝ, orthant (fun (_ : Unit) (y : ℝ) => y) u = Iic (u ()) := fun u => by
    ext y; exact ⟨fun h => h (), fun h _ => h⟩
  simp only [h, hF]
  ext f
  exact ⟨fun ⟨u, hu⟩ => ⟨fun _ => u, hu⟩, fun ⟨v, hv⟩ => ⟨v (), hv⟩⟩

end DependentEmpiricalProcess
