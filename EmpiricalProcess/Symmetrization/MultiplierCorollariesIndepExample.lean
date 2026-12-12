/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.MultiplierCorollariesIndep
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Donsker.LipschitzHypotheses
import EmpiricalProcess.Donsker.LipschitzGaussianization

/-!
# A non-degenerate instance of Corollary 2.9.3 with independent Brownian bridges

Data `Xᵢ` standard normal on `ℝ`, the class `𝓕 = {x ↦ x}` with envelope `|x|`, and standard
normal multipliers `ξᵢ`. Every hypothesis of `IsDonskerL2.exists_weakConv_jointMultProcLInf_prod`
is discharged (`E ξ = 0`, `E ξ² = 1`, `‖ξ‖_{2,1} < ∞`, a finite hence Donsker and pointwise
measurable class, a square-integrable envelope), and the limiting Brownian bridge is
non-degenerate: its variance at `x ↦ x` is `P x² − (P x)² = 1` (`bridgeCov_gaussianReal_id`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- `∫ t² dN(0, 1) = 1`. -/
theorem integral_pow_two_gaussianReal_zero_one : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_eq_integral (X := id) (μ := gaussianReal 0 1) measurable_id.aemeasurable
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  exact_mod_cast h.symm

/-- The Brownian bridge variance of `x ↦ x` under `N(0, 1)` is `1`. -/
theorem bridgeCov_gaussianReal_id :
    bridgeCov (gaussianReal 0 1) (fun x : ℝ => x) (fun x : ℝ => x) = 1 := by
  simp only [bridgeCov, integral_id_gaussianReal, sub_zero]
  rw [← integral_pow_two_gaussianReal_zero_one]
  congr 1
  funext t
  ring

/-- The members of `{x ↦ x}` are bounded in absolute value by `|x|`. -/
theorem abs_le_abs_of_mem_singleton_id :
    ∀ f ∈ ({fun x : ℝ => x} : Set (ℝ → ℝ)), ∀ z, |f z| ≤ |z| := fun f hf z => by
  rw [mem_singleton_iff.1 hf]

/-- The envelope `|x|` is square integrable under `N(0, 1)`. -/
theorem memLp_abs_gaussianReal_zero_one :
    MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).abs

/-- **Non-vacuity of Corollary 2.9.3 in the book's form.** For standard normal data, the class
`{x ↦ x}` with envelope `|x|` and standard normal multipliers, the pair `(𝔾ₙ, 𝔾'ₙ)` converges
weakly to a tight Borel law `ν` on `ℓ^∞(𝓕 ⊕ 𝓕)` whose two components both have the law of a
tight Brownian bridge `𝔾` and are independent (`ν` is the product law on measurable
rectangles), and `𝔾` is non-degenerate: its one-dimensional marginal at `x ↦ x` is
`N(0, 1)`. -/
theorem exists_weakConv_jointMultProcLInf_prod_gaussianReal :
    ∃ (𝔾 : Measure (LInf ({fun x : ℝ => x} : Set (ℝ → ℝ))))
      (ν : Measure (LInf (({fun x : ℝ => x} : Set (ℝ → ℝ)) ⊕
        ({fun x : ℝ => x} : Set (ℝ → ℝ))))),
      IsProbabilityMeasure 𝔾 ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ 𝔾 K) ∧
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw ((gaussianReal 0 1).prod (gaussianReal 0 1)))
        (fun n ω => jointMultProcLInf (gaussianReal 0 1)
          (memLp_abs_gaussianReal_zero_one.integrable one_le_two)
          abs_le_abs_of_mem_singleton_id (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ν.map (lInfPrecomp Sum.inl) = 𝔾 ∧ ν.map (lInfPrecomp Sum.inr) = 𝔾 ∧
      (∀ A B, MeasurableSet A → MeasurableSet B →
        ν (lInfPrecomp Sum.inl ⁻¹' A ∩ lInfPrecomp Sum.inr ⁻¹' B) = 𝔾 A * 𝔾 B) ∧
      𝔾.map (coordVec ![⟨fun x : ℝ => x, rfl⟩]) = multivariateGaussian 0 1 := by
  have : Nonempty ({fun x : ℝ => x} : Set (ℝ → ℝ)) := ⟨⟨_, rfl⟩⟩
  have hD : IsDonskerL2 (gaussianReal 0 1) ({fun x : ℝ => x} : Set (ℝ → ℝ)) :=
    isDonskerL2_of_finite (finite_singleton _) fun f hf => by
      rw [mem_singleton_iff.1 hf]; exact memLp_id_gaussianReal 2
  have hpm : IsPointwiseMeasurable ({fun x : ℝ => x} : Set (ℝ → ℝ)) :=
    isPointwiseMeasurable_of_countable (countable_singleton _) fun f hf => by
      rw [mem_singleton_iff.1 hf]; exact measurable_id
  obtain ⟨𝔾, ν, h𝔾, ht𝔾, hm, hν, htν, hw, h₁, h₂, hprod⟩ :=
    hD.exists_weakConv_jointMultProcLInf_prod hpm memLp_abs_gaussianReal_zero_one
      abs_le_abs_of_mem_singleton_id (gaussianReal 0 1) integral_id_gaussianReal
      LipschitzGaussianization.lorentzNorm_gaussianReal_ne_top
      integral_pow_two_gaussianReal_zero_one
  refine ⟨𝔾, ν, h𝔾, ht𝔾, hν, htν, hw, h₁, h₂, hprod, ?_⟩
  rw [hm]
  congr 1
  ext j l
  fin_cases j; fin_cases l
  exact bridgeCov_gaussianReal_id

end EmpiricalProcess
