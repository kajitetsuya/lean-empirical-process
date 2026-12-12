/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKMinimalShiftCover
import EmpiricalProcess.Literature.CCKOrdinaryApproximation
import EmpiricalProcess.Literature.CCKBootstrapAdmissibility

/-!
# CCK approximation with the attained minimal strict shift cover

The source complexity in CCK (2016), Theorems 2.1 and 2.3,
pp. 3636--3637, uses the finite native N_B(eta), rather than a supplied
grid size. Strict attainment supplies the grid to the actual consumers.
Ordinary randomization has a target marginal; Efron retains the data
product target joint law. A compatible shift is a functional on functions.
-/

namespace EmpiricalProcess.CCKMinimalShiftCoupling

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric CCKModuli CCKPopulationNet
  CCKJointApproximation CCKMinimalShiftCover CCKOrdinaryApproximation
  CCKBootstrapAdmissibility CCKEmpiricalBootstrapCoupling SupremumGaussianApprox
  CCKEnvelopeEfronRates CCKSourceInputs
open scoped ENNReal unitInterval

universe u w

/-- CCK (2016), Theorem 2.1, p. 3636, original-data probability
comparison at the native minimal STRICT N_B of p. 3635. Finiteness and
shift compatibility are explicit; the attained internal list replaces m.
All source norm/cap, full covariance and common regular-version inputs
are retained. The original source K^3<=n and final Cq*(gamma+1/n) apply;
this does not assert literal (12)'s gamma-only intermediate failure. -/
theorem measureReal_ordinarySup_mem_le_of_minimalShift
    {S : Type*} {T : Type w} {Omega : Type u}
    [MeasurableSpace S] [MeasurableSpace Omega] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {Q : Measure Omega} [IsProbabilityMeasure Q]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hMom : ∀ t, (∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) ∧
      (∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b) ∧ (∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2))
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hVCs : CCKSourceInputs.HasSourceVCType (range f) F A v)
    {c : T → ℝ} (ha : HasJointApproximation f c)
    (hcompat : ∀ s t, f s = f t → c s = c t) {η : ℝ}
    (hfinite : shiftCoveringNumber c η ≠ ⊤)
    {G : Omega → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) {n : ℕ}
    (hSample : cckKn (shiftCoveringNumber c η).toNat n A b sig v ^ 3 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin n => μ).real {y |
      shiftedSup c (fun t => empProc μ (f t) y) ∈ B} ≤
      Q.real {ω | shiftedSup c (G ω) ∈ cthickening
        (ordinaryCouplingConst.{u, w} q * (η + sourceDelta1 b sig
          (cckKn (shiftCoveringNumber c η).toNat n A b sig v) γ q n)) B}
        + ordinaryCouplingConst.{u, w} q * (γ + (n : ℝ)⁻¹) := by
  obtain ⟨centers, hc⟩ := exists_strictShiftCover_toNat c η hfinite
  have hfunctional := exists_shiftOnRange (f := f) hcompat η
  have hclosed : ∀ t, ∃ j, |c t - c (centers j)| ≤ η := by
    intro t
    obtain ⟨j, hj⟩ := hc t
    exact ⟨j, hj.le⟩
  exact CCKOrdinaryApproximation.measureReal_ordinarySup_mem_le_of_sourceInputs μ
    hfm hFm hfF hq hb hFb
    hsig hsigb hMom hA hv hVCs ha centers hclosed hG hG0 hGcov huc hSample hγ hγ1 B hB

/-- CCK (2016), Theorem 2.1, p. 3636, coupling at the finite native
minimal STRICT N_B of p. 3635, under source K^3<=n. One fresh independent
uniform coordinate is adjoined to ORIGINAL data^n. W has the original
full Gaussian-supremum MARGINAL law and may depend on data; no bootstrap
product joint law is claimed. Source norms/caps, shift compatibility,
joint approximation, full covariance and common regular version remain. -/
theorem exists_ordinarySup_coupled_of_minimalShift
    {S : Type*} {T : Type w} {Omega : Type u}
    [MeasurableSpace S] [MeasurableSpace Omega] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {Q : Measure Omega} [IsProbabilityMeasure Q]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hMom : ∀ t, (∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) ∧
      (∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b) ∧ (∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2))
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hVCs : CCKSourceInputs.HasSourceVCType (range f) F A v)
    {c : T → ℝ} (ha : HasJointApproximation f c)
    (hcompat : ∀ s t, f s = f t → c s = c t) {η : ℝ}
    (hfinite : shiftCoveringNumber c η ≠ ⊤)
    {G : Omega → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) {n : ℕ}
    (hSample : cckKn (shiftCoveringNumber c η).toNat n A b sig v ^ 3 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : (Fin n → S) × I → ℝ, Measurable W ∧
      ((Measure.pi fun _ : Fin n => μ).prod (volume : Measure I)).map W =
        Q.map (fun ω => shiftedSup c (G ω)) ∧
      ((Measure.pi fun _ : Fin n => μ).prod (volume : Measure I)).real {ω |
        ordinaryCouplingConst.{u, w} q *
          (η + sourceDelta1 b sig
            (cckKn (shiftCoveringNumber c η).toNat n A b sig v) γ q n) <
            |shiftedSup c (fun t => empProc μ (f t) ω.1) - W ω|} ≤
        ordinaryCouplingConst.{u, w} q * (γ + (n : ℝ)⁻¹) := by
  obtain ⟨centers, hc⟩ := exists_strictShiftCover_toNat c η hfinite
  have hfunctional := exists_shiftOnRange (f := f) hcompat η
  have hclosed : ∀ t, ∃ j, |c t - c (centers j)| ≤ η := by
    intro t
    obtain ⟨j, hj⟩ := hc t
    exact ⟨j, hj.le⟩
  exact CCKOrdinaryApproximation.exists_ordinarySup_coupled_of_sourceInputs μ hfm hFm hfF hq hb hFb
    hsig hsigb hMom hA hv hVCs ha centers hclosed hG hG0 hGcov huc hSample hγ hγ1

/-- CCK (2016), Theorem 2.3, p. 3637, actual full Efron coupling at
finite native minimal STRICT N_B, p. 3635. The original source K^3<=n,
full statistic and data-times-target JOINT law are retained; no strengthened
net-complexity sample condition is imposed. Compatible shifts, native
covers/q>=4 norm, sharp caps, full Gaussian covariance, joint approximation,
common regular version and standard Borel data are explicit. Constants are
sufficient, not optimized; multiplier numerical admissibility is separate. -/
theorem exists_efronSup_coupled_of_minimalShift
    {S : Type*} {T : Type w} {Ω' : Type u} {n : ℕ}
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace Ω']
    {μ : Measure S} [IsProbabilityMeasure μ] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] [Nonempty T] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFqb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : HasSourceVCType (range f) F A v)
    {c : T → ℝ} (hcompat : ∀ s t, f s = f t → c s = c t) {η : ℝ}
    (hfinite : shiftCoveringNumber c η ≠ ⊤)
    (hKn : cckKn (shiftCoveringNumber c η).toNat n A b sig v ^ 3 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (ha : HasJointApproximation f c)
    (huc : HasUniformL2ContinuousPaths μ f G Q) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω)) =
        (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | efronSourceConst.{u, w} q *
          (η + cckDelta3 b sig (cckKn (shiftCoveringNumber c η).toNat n A b sig v) γ q n)
          < |efronSupMap c f ω.1 - W ω|} ≤
        efronSourceConst.{u, w} q * (γ + (n : ℝ)⁻¹) := by
  obtain ⟨centers, hc⟩ := exists_strictShiftCover_toNat c η hfinite
  have hfunctional := exists_shiftOnRange (f := f) hcompat η
  have hclosed : ∀ t, ∃ j, |c t - c (centers j)| ≤ η := by
    intro t
    obtain ⟨j, hj⟩ := hc t
    exact ⟨j, hj.le⟩
  have hK : 1 ≤ cckKn (shiftCoveringNumber c η).toNat n A b sig v :=
    one_le_cckKn hA hv hsig hsigb
  have hn : 0 < n := by
    have hpos := (pow_pos (zero_lt_one.trans_le hK) 3).trans_le hKn
    exact_mod_cast hpos
  have : NeZero n := ⟨hn.ne'⟩
  exact CCKBootstrapAdmissibility.exists_efronSup_coupled_source_cube
    hfm hFm hF0 hfF hq hb hFqb hsig hsigb hf2 hf3 hf4 hA hv hVC
    centers hclosed hKn hγ hγ1 hG hG0 hGcov ha huc

end

end EmpiricalProcess.CCKMinimalShiftCoupling
