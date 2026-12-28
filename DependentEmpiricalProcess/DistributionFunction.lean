/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.OrthantChaining

/-!
# Empirical distribution functions of strongly mixing sequences

The Donsker theorem for multivariate empirical distribution functions of stationary sequences whose strong mixing
coefficients are of order `k ^ (-α)` for some `α > 1`. The order does not depend on the dimension, and the marginal
distributions may have atoms.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess LongRunVariance StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace 𝒳] [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {a : ℕ → ℝ} {c α : ℝ}

/-- The Donsker theorem for orthants, with an index type in the lowest universe. -/
theorem exists_weakConv_empProcLInfOf_orthant_aux {ι : Type} [Fintype ι] {φ : ι → 𝒳 → ℝ} (hφ : ∀ j, Measurable (φ j))
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsPairwiseStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {F : Set (𝒳 → ℝ)}
    (hF : F = range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (ψ : Fin k → F), ν.map (coordVec ψ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (ψ j).1)) := by
  classical
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  set P := μ.map (X 0) with hP
  have hFm : ∀ f ∈ F, Measurable f := fun f hf => by
    obtain ⟨u, rfl⟩ := hF ▸ hf
    refine measurable_one.indicator ?_
    simp only [orthant, ofPred_forall]
    exact .iInter fun j => measurableSet_le (hφ j) measurable_const
  have hF1 : ∀ f ∈ F, ∀ x, |f x| ≤ 1 := fun f hf x => by
    obtain ⟨u, rfl⟩ := hF ▸ hf
    simp only [indicator]; split_ifs <;> simp
  have hFi : ∀ f ∈ F, Integrable f P := fun f hf =>
    Integrable.of_bound (hFm f hf).aestronglyMeasurable 1 (.of_forall (hF1 f hf))
  have hB : IsPointwiseCenteredBounded P F := fun x => ⟨2, by
    rintro _ ⟨f, rfl⟩
    have h1 : |∫ z, f.1 z ∂P| ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ := P) (f := f.1) (C := 1) (.of_forall (hF1 _ f.2))
    exact (abs_sub _ _).trans (by linarith [hF1 _ f.2 x])⟩
  have : Nonempty F := ⟨⟨_, hF ▸ mem_range_self fun _ => 0⟩⟩
  have ha0 : ∀ k, 0 ≤ a k := fun k => (hX.mixing 0 k).nonneg
  have has : Summable a := by
    refine Summable.of_nonneg_of_le ha0 ha (Summable.mul_left c ?_)
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (neg_lt_neg hα))
    simpa using this
  have hbound : ∀ f ∈ F, betaNormSq P (fun k => 2 * a k) f ≠ ∞ := fun f hf => by
    obtain ⟨C', -, hC'⟩ := betaNorm_le_mul_eLpNorm_top (𝒳 := 𝒳) (b := fun k => 2 * a k)
      (fun k => mul_nonneg zero_le_two (ha0 k)) (has.mul_left 2)
    have h1 : betaNorm P (fun k => 2 * a k) f ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (MemLp.of_bound (hFm f hf).aestronglyMeasurable 1 (.of_forall (hF1 f hf))).eLpNorm_ne_top) (hC' P f (hFm f hf))
    exact fun h => h1 (by rw [betaNorm, h, ENNReal.top_rpow_of_pos (by norm_num)])
  have hX' : IsStronglyMixing μ 𝒢 ℱ X fun k => 2 * a k / 2 := by
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hX
  refine ⟨hB, exists_weakConv_empProcLInfOf_of_centeredSum hX.measurable hst.map_eq hFm hFi hB
    (fun k ψ => multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (ψ j).1)))
    (fun k ψ => tendstoInDistribution_empProc_of_isStronglyMixing hX' hst (fun j => hFm _ (ψ j).2)
      fun j => hbound _ (ψ j).2) fun x hx η hη => ?_⟩
  -- the cells are given by the indices of the approximations at one level
  obtain ⟨K, hK⟩ := exists_eventually_measure_orthant_sub_below_le hX hst.map_eq hα ha hφ
    (show 0 < x / 2 by positivity) hη
  have hQ : ∀ j, IsProbabilityMeasure (P.map (φ j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hφ j).aemeasurable).2 inferInstance
  choose u hu using fun f : F => (hF ▸ f.2 : f.1 ∈ range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ))
  let e := Fintype.equivFin (ι → Fin (2 ^ K + 1))
  let idx : F → ι → Fin (2 ^ K + 1) := fun f j => ⟨dyadicIndex (P.map (φ j)) K (u f j), Nat.lt_succ_of_le (dyadicIndex_le K _)⟩
  refine ⟨_, fun f => e (idx f), ?_⟩
  filter_upwards [hK] with n hn
  refine (measure_mono ?_).trans hn
  rintro ω ⟨f, g, hfg, hω⟩
  have hidx : ∀ j, dyadicIndex (P.map (φ j)) K (u f j) = dyadicIndex (P.map (φ j)) K (u g j) := fun j =>
    congrArg Fin.val (congrFun (e.injective hfg) j)
  have hint : ∀ f ∈ F, ∀ i, Integrable (fun ω => f (X i ω)) μ := fun f hf i =>
    Integrable.of_bound ((hFm f hf).comp (hX.measurable i)).aestronglyMeasurable 1 (.of_forall fun ω => hF1 f hf _)
  rw [centeredSum_sub (hint _ f.2) (hint _ g.2), ← hu f, ← hu g] at hω
  set B := centeredSum μ X n
    ({y | ∀ j, φ j y ∈ below (P.map (φ j)) K (dyadicIndex (P.map (φ j)) K (u f j))}.indicator 1) ω with hBdef
  by_contra hcon
  have h1 := not_lt.1 fun h => hcon ⟨u f, h⟩
  have hset : {y | ∀ j, φ j y ∈ below (P.map (φ j)) K (dyadicIndex (P.map (φ j)) K (u f j))} =
      {y | ∀ j, φ j y ∈ below (P.map (φ j)) K (dyadicIndex (P.map (φ j)) K (u g j))} := by simp only [hidx]
  have h2 : |centeredSum μ X n ((orthant φ (u g)).indicator 1) ω - B| ≤ x / 2 * √n := by
    rw [hBdef, hset]; exact not_lt.1 fun h => hcon ⟨u g, h⟩
  have h3 := abs_sub_le (centeredSum μ X n ((orthant φ (u f)).indicator 1) ω) B
    (centeredSum μ X n ((orthant φ (u g)).indicator 1) ω)
  rw [abs_sub_comm B] at h3
  linarith

/-- **The Donsker theorem for orthants under strong mixing.** Let `φ j` be finitely many measurable functions. For a
pairwise stationary sequence with strong mixing coefficients of order `k ^ (-α)`, `α > 1`, the empirical process over the
indicators of the sets `{y | φ j y ≤ u j for all j}` converges weakly in `ℓ^∞` to a tight Gaussian process, whose
covariance function is the long-run covariance. -/
theorem exists_weakConv_empProcLInfOf_orthant {ι : Type*} [Fintype ι] {φ : ι → 𝒳 → ℝ} (hφ : ∀ j, Measurable (φ j))
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsPairwiseStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {F : Set (𝒳 → ℝ)}
    (hF : F = range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (ψ : Fin k → F), ν.map (coordVec ψ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (ψ j).1))  := by
  let e := Fintype.equivFin ι
  refine exists_weakConv_empProcLInfOf_orthant_aux (φ := fun i => φ (e.symm i)) (fun i => hφ _) hX hst hα ha ?_
  have h : ∀ u : ι → ℝ, orthant φ u = orthant (fun i => φ (e.symm i)) (fun i => u (e.symm i)) := fun u => by
    ext y; exact ⟨fun h i => h _, fun h j => by simpa using h (e j)⟩
  rw [hF]
  ext f
  refine ⟨fun ⟨u, hu⟩ => ⟨fun i => u (e.symm i), by rw [← hu]; simp only [← h]⟩, fun ⟨v, hv⟩ => ⟨fun j => v (e j), ?_⟩⟩
  rw [← hv]; simp only [h, Equiv.apply_symm_apply]

/-- **The Donsker theorem for multivariate empirical distribution functions under strong mixing.** For a pairwise
stationary sequence of random vectors with strong mixing coefficients of order `k ^ (-α)`, `α > 1`, the empirical process
over the lower orthants converges weakly in `ℓ^∞` to a tight Gaussian process. The order of mixing does not depend on the
dimension, and no condition is imposed on the distribution of the vectors. -/
theorem exists_weakConv_empProcLInfOf_Iic_pi {ι : Type*} [Fintype ι] {X : ℕ → Ω → ι → ℝ}
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsPairwiseStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {F : Set ((ι → ℝ) → ℝ)}
    (hF : F = range fun u : ι → ℝ => (Iic u).indicator (1 : (ι → ℝ) → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (ψ : Fin k → F), ν.map (coordVec ψ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (ψ j).1)) :=
  exists_weakConv_empProcLInfOf_orthant (φ := fun j y => y j) (fun j => measurable_pi_apply j) hX hst hα ha hF

/-- **The Donsker theorem for empirical distribution functions under strong mixing.** -/
theorem exists_weakConv_empProcLInfOf_Iic {X : ℕ → Ω → ℝ}
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsPairwiseStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {F : Set (ℝ → ℝ)}
    (hF : F = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (ψ : Fin k → F), ν.map (coordVec ψ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (ψ j).1)) := by
  refine exists_weakConv_empProcLInfOf_orthant (ι := Unit) (φ := fun _ y => y) (fun _ => measurable_id) hX hst hα ha ?_
  have h : ∀ u : Unit → ℝ, orthant (fun (_ : Unit) (y : ℝ) => y) u = Iic (u ()) := fun u => by
    ext y; exact ⟨fun h => h (), fun h _ => h⟩
  simp only [h, hF]
  ext f
  exact ⟨fun ⟨u, hu⟩ => ⟨fun _ => u, hu⟩, fun ⟨u, hu⟩ => ⟨u (), hu⟩⟩

end DependentEmpiricalProcess
