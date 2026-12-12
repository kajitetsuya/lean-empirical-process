/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKSourceInputs
import EmpiricalProcess.Literature.CCKJointApproximation

/-!
# CCK bootstrap consumers with native source inputs

Internal open covers over all finitely discrete probability laws and the
source Lq envelope norm replace the packing and explicit integrability inputs.
The supplied finite shift list and strengthened numerical sample conditions
remain explicit; these wrappers do not identify the shift list with a minimal
cover or recover the paper's exact numerical admissibility.
-/

namespace EmpiricalProcess.CCKSourceBootstrap

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CCKModuli
  CCKPopulationNet CCKPopulationModulus CCKBootstrapRates CCKSigmaCoupling
  CCKAllPairsModulus CCKBootstrap CCKEmpiricalBootstrap CCKEmpiricalBootstrapCoupling
  SupremumGaussianApprox CCKEnvelopeEfronRates CCKEnvelopeEfronExact CCKEnvelopeRates
  CCKEfronPaper CCKMultiplierCoupling CCKJointApproximation CCKSourceInputs
open scoped ENNReal NNReal unitInterval

universe u w

variable {S : Type*} [MeasurableSpace S] {T : Type w} [StandardBorelSpace S]
  {n : ℕ} {μ : Measure S} [IsProbabilityMeasure μ]
  {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- CCK (2016), Theorem 2.3, p. 3637, with the native
covering and q≥4 norm inputs of Definition 2.1 and condition (C), p. 3635.
The full source-(A) class and original Gaussian target are retained. Internal
open covers imply packing constant `2A`; the supplied shift list, `34K` scale
and displayed stronger sample condition remain. This does not assert the
source's minimal shift-cover complexity or its exact sample admissibility. -/
theorem exists_efronSup_coupled_of_sourceInputs [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFqb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : HasSourceVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (hKn : (34 * cckKn m n (2 * A) b sig v) ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (ha : HasJointApproximation f c)
    (huc : HasUniformL2ContinuousPaths μ f G Q) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
          (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (efronSpace μ n).real {ω | 4 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
                * √(cckKn m n (2 * A) b sig v)
              + 2 * efronTailRateConst.{w} * cckDelta3 b sig (34 * cckKn m n (2 * A) b sig v) γ q n
              < |efronSupMap c f ω.1 - W ω|}
            ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + efronSmallSampleConst / n
              + (n : ℝ)⁻¹ := by
  have hF2 := (lowerMoments_of_sourceEnvelopeNorm μ hq hFqb).1
  have hmom := integral_abs_rpow_le_of_sourceEnvelopeNorm μ hq hb.le hFqb
  have h4i : ∀ t, Integrable (fun x => f t x ^ 4) μ := fun t =>
    integrable_pow_four_of_sourceEnvelopeNorm μ (hfm t) (hfF t) hq hFqb
  have hA2 : Real.exp 1 ≤ 2 * A := by
    have ha : 0 ≤ A := (Real.exp_pos 1).le.trans hA
    linarith
  exact CCKJointApproximation.exists_efronSup_coupled_sigma_of_jointApproximation
    hfm hFm hF0 hfF hF2 (by linarith) hb hmom.1 hmom.2 hsig hsigb hf2 hf3 h4i hf4
    hA2 hv hVC.isVCType centers hcenters hKn hγ hγ1 hG hG0 hGcov ha huc

/-- CCK (2016), Theorem 2.2, p. 3637, with the native
covering and q≥4 norm inputs of Definition 2.1 and condition (C), p. 3635.
The full source-(A) class and original Gaussian target are retained. Internal
open covers imply packing constant `2A`; the supplied shift list, `34K` scale
and displayed stronger sample condition remain. This does not assert the
source's minimal shift-cover complexity or its exact sample admissibility. -/
theorem exists_multiplierSup_coupled_of_sourceInputs [Nonempty T] [NeZero n]
    {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFqb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : HasSourceVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (hSample : etaConst * (34 * cckKn m n (2 * A) b sig v) ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (ha : HasJointApproximation f c)
    (huc : HasUniformL2ContinuousPaths μ f G Q) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
          (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (multiplierSpace μ n).real {ω | 2 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
                * √(cckKn m n (2 * A) b sig v)
              + envMultRateConst.{w} * cckDelta2 b sig (34 * cckKn m n (2 * A) b sig v) γ q n
              < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
            ≤ 2 * γ + 4 / n
              + (n : ℝ)⁻¹ := by
  have hF2 := (lowerMoments_of_sourceEnvelopeNorm μ hq hFqb).1
  have hmom := integral_abs_rpow_le_of_sourceEnvelopeNorm μ hq hb.le hFqb
  have h4i : ∀ t, Integrable (fun x => f t x ^ 4) μ := fun t =>
    integrable_pow_four_of_sourceEnvelopeNorm μ (hfm t) (hfF t) hq hFqb
  have hA2 : Real.exp 1 ≤ 2 * A := by
    have ha : 0 ≤ A := (Real.exp_pos 1).le.trans hA
    linarith
  exact CCKJointApproximation.exists_multiplierSup_coupled_sigma_of_jointApproximation
    hfm hFm hF0 hfF hF2 (by linarith) hb hmom.1 hmom.2 hsig hsigb hf2 h4i hf4
    hA2 hv hVC.isVCType centers hcenters hSample hγ hγ1 hG hG0 hGcov ha huc

end

end EmpiricalProcess.CCKSourceBootstrap
