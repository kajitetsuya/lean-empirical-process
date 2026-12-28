/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.AllLawPairedModulus

/-!
# Derived raw-L2 empirical equicontinuity from all-law bridges

For the all-law remark of van der Vaart and Wellner (2023), p. 262,
choose a small given Gaussian modulus and fix its radius first. Then the
derived global variance-error bound vanishes uniformly in the underlying
law as sample size grows. No entropy integral or empirical equicontinuity
assumption replaces this argument.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private theorem ofReal_inv_sqrt_tendsto :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr

private theorem ofReal_reciprocal_tendsto :
    Tendsto (fun m : ℕ => ENNReal.ofReal ((m + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
  have hr : Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr

/-- Uniform raw-L2 expected empirical moduli derived in the all-law
uniform pre-Gaussian remark of van der Vaart and Wellner (2023), p. 262.
The actual raw-local Pm and separate global squared-PAIR Pm are retained.
Finite common Gaussian norm and uniformly vanishing GIVEN intrinsic
expected moduli yield the empirical conclusion; no entropy finiteness,
countable class, supplied ULLN or measurable random-law selector is added.
The Gaussian radius is fixed before the sample-size limit. -/
theorem exists_uniform_empModulus_outerMean_of_allLaw
    {G : Set (X → ℝ)} (hG : G.Nonempty) (hm : ∀ f ∈ G, Measurable f)
    {M : ℝ} (hM : 0 < M) (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M)
    (hLocal : ∀ P : ProbabilityMeasure X, ∀ δ : ℝ, 0 < δ →
      IsPMeasurableClass (P : Measure X) (closeDiffs (P : Measure X) G δ))
    (hSq : ∀ P : ProbabilityMeasure X, IsPMeasurableClass (P : Measure X)
      (image2 (fun f g x => (f x - g x) ^ 2) G G))
    (ν : ProbabilityMeasure X → Measure (LInf G))
    (hprob : ∀ Q, IsProbabilityMeasure (ν Q))
    (ht : ∀ Q (ε : ℝ), 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧
      ν Q Kᶜ ≤ ENNReal.ofReal ε)
    (hν : ∀ Q k (c : Fin k → G), (ν Q).map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); (Q : Measure X)]))
    {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hC : ∀ Q, ∫⁻ z, ‖z‖ₑ ∂ν Q ≤ C)
    (hE : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ Q,
      ∫⁻ z, lInfModulus (fun f g : G => centeredL2Dist (Q : Measure X)
        (f : X → ℝ) g) (ENNReal.ofReal r) z ∂ν Q ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ P : ProbabilityMeasure X,
        outerLIntegral (Measure.pi fun _ : Fin n => (P : Measure X))
          (empModulus (P : Measure X) G δ) ≤ ε := by
  obtain ⟨B, hBt, hB⟩ := exists_global_pair_ulln_bound_of_allLaw
    hG hm hM hGM hLocal hSq ν hprob ht hν hCt hC
  let D := 2 * B + (2 * ENNReal.ofReal (4 * M)) * B
  have hDt : D ≠ ⊤ := by dsimp [D]; finiteness
  have hV : ∀ (P : ProbabilityMeasure X) (n : ℕ), 0 < n →
      outerLIntegral ((Measure.pi fun _ : Fin n => (P : Measure X)).prod
        (Measure.pi fun _ : Fin n => (P : Measure X)))
          (pooledVarianceDeviation (P : Measure X) G n) ≤
            ENNReal.ofReal ((Real.sqrt n)⁻¹) * D := by
    intro P n hn
    refine (outerLIntegral_pooledVarianceDeviation_le (P : Measure X) hm hM.le hGM hn).trans ?_
    calc
      _ ≤ 2 * (ENNReal.ofReal ((Real.sqrt n)⁻¹) * B) +
          (2 * ENNReal.ofReal (4 * M)) * (ENNReal.ofReal ((Real.sqrt n)⁻¹) * B) :=
        add_le_add (mul_le_mul' le_rfl (hB P n hn).2)
          (mul_le_mul' le_rfl (hB P n hn).1)
      _ = _ := by dsimp [D]; ring
  let κ := ENNReal.ofReal (Real.sqrt (Real.pi / 2))
  have hκt : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmall : Tendsto (fun m : ℕ => (2 * κ) * ENNReal.ofReal ((m + 1 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ofReal_reciprocal_tendsto
      (a := 2 * κ) (Or.inr (by finiteness))
  intro ε hε
  obtain ⟨q, hq0, hqε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hqhalf : 0 < (q : ℝ≥0∞) / 2 := ENNReal.half_pos hq0.ne'
  obtain ⟨m, hm'⟩ := (hsmall.eventually (ge_mem_nhds hqhalf)).exists
  have ha : 0 < ENNReal.ofReal ((m + 1 : ℝ)⁻¹) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨r, hr, hmod⟩ := hE _ ha
  let η := r / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have he : 2 * η = r := by dsimp [η]; ring
  let L := (4 * κ * C) / ENNReal.ofReal (η ^ 2)
  have hθ : ENNReal.ofReal (η ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (sq_pos_of_pos hη)).ne'
  have hLt : L ≠ ⊤ := by dsimp [L]; finiteness
  have htail : Tendsto (fun n : ℕ => L * (ENNReal.ofReal ((Real.sqrt n)⁻¹) * D))
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const ofReal_inv_sqrt_tendsto (b := D) (Or.inr hDt)
    simpa only [zero_mul, mul_zero] using
      ENNReal.Tendsto.const_mul h (a := L) (Or.inr hLt)
  refine ⟨η / 2, by positivity, ?_⟩
  filter_upwards [htail.eventually (ge_mem_nhds hqhalf), eventually_ge_atTop 1] with n hn hn1
  intro P
  have hn0 : 0 < n := by omega
  have hmod' : ∀ Q, ∫⁻ z, lInfModulus (fun f g : G =>
      centeredL2Dist (Q : Measure X) (f : X → ℝ) g) (ENNReal.ofReal (2 * η)) z ∂ν Q ≤
        ENNReal.ofReal ((m + 1 : ℝ)⁻¹) := by simpa only [he] using hmod
  calc _ ≤ (2 * κ) * ENNReal.ofReal ((m + 1 : ℝ)⁻¹) + L *
      outerLIntegral ((Measure.pi fun _ : Fin n => (P : Measure X)).prod
        (Measure.pi fun _ : Fin n => (P : Measure X)))
          (pooledVarianceDeviation (P : Measure X) G n) :=
      outerLIntegral_empModulus_le_allLaw_variance P hG hm hGM hη
        (hLocal P _ (by positivity)) ν hprob ht hν hC hmod' hn0
    _ ≤ (2 * κ) * ENNReal.ofReal ((m + 1 : ℝ)⁻¹) +
        L * (ENNReal.ofReal ((Real.sqrt n)⁻¹) * D) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (hV P n hn0))
    _ ≤ (q : ℝ≥0∞) / 2 + (q : ℝ≥0∞) / 2 := add_le_add hm' hn
    _ = q := ENNReal.add_halves _
    _ ≤ ε := hqε.le

end EmpiricalProcess
