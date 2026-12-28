/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PairedBridgeModulus
import EmpiricalProcess.Statistics.PairedLocalSymmetrization
import EmpiricalProcess.Statistics.PooledVarianceDeviation

/-!
# The local paired bound from all-law Gaussian moduli

In the all-law uniform pre-Gaussian remark of van der Vaart and Wellner
(2023), p. 262, a small pooled variance error makes every raw-local pair
intrinsically close for the pooled law. On the complement, the common
Gaussian norm bound controls the entire conditional supremum. A pointwise
affine majorant by the variance error integrates with outer expectations;
no measurable variance-error event or random-law selector is required.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology GaussianComparison
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private theorem raw_close_pooled_intrinsic (P : Measure X) [IsProbabilityMeasure P]
    {G : Set (X → ℝ)} (hm : ∀ f ∈ G, Measurable f) {M : ℝ}
    (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M) {n : ℕ} (hn : 0 < n)
    (x y : Fin n → X) {η : ℝ} (hη : 0 < η)
    (hV : pooledVarianceDeviation P G n (x, y) ≤ ENNReal.ofReal (η ^ 2))
    {f g : X → ℝ} (hf : f ∈ G) (hg : g ∈ G)
    (hfg : eLpNorm (f - g) 2 P < ENNReal.ofReal (η / 2)) :
    centeredL2Dist (pooledEmpiricalMeasure x y) f g < ENNReal.ofReal (2 * η) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hmem (Q : Measure X) [IsProbabilityMeasure Q] (u : X → ℝ) (hu : u ∈ G) :
      MemLp u 2 Q :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
        (eLpNorm_mono_real (hm u hu).aestronglyMeasurable (hGM u hu)).trans_lt
          (memLp_const M).eLpNorm_lt_top
  have hσP : centeredL2Dist P f g < ENNReal.ofReal η := by
    calc centeredL2Dist P f g ≤ 2 * eLpNorm (f - g) 2 P :=
        centeredL2Dist_le (hmem P f hf) (hmem P g hg)
      _ < 2 * ENNReal.ofReal (η / 2) := by
        gcongr
        norm_num
      _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hp : Var[f - g; P] < η ^ 2 := by
    have he := centeredL2Dist_toReal_sq_eq_variance (hmem P f hf) (hmem P g hg)
    change (centeredL2Dist P f g).toReal ^ 2 = Var[f - g; P] at he
    rw [← he]
    have hs := ENNReal.toReal_lt_of_lt_ofReal hσP
    nlinarith [ENNReal.toReal_nonneg (a := centeredL2Dist P f g)]
  have hentry : ‖Var[f - g; pooledEmpiricalMeasure x y] - Var[f - g; P]‖ₑ ≤
      pooledVarianceDeviation P G n (x, y) := by
    unfold pooledVarianceDeviation
    exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le g (le_iSup_of_le hg le_rfl)))
  have hv := hentry.trans hV
  have hv' : Var[f - g; pooledEmpiricalMeasure x y] - Var[f - g; P] ≤ η ^ 2 := by
    apply (le_abs_self _).trans
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg η)).1
      (by simpa only [Real.eNorm_eq_ofReal_abs] using hv)
  have he := centeredL2Dist_toReal_sq_eq_variance
    (hmem (pooledEmpiricalMeasure x y) f hf) (hmem (pooledEmpiricalMeasure x y) g hg)
  change (centeredL2Dist (pooledEmpiricalMeasure x y) f g).toReal ^ 2 =
    Var[f - g; pooledEmpiricalMeasure x y] at he
  have hs : (centeredL2Dist (pooledEmpiricalMeasure x y) f g).toReal < 2 * η := by
    nlinarith [ENNReal.toReal_nonneg (a := centeredL2Dist (pooledEmpiricalMeasure x y) f g)]
  rw [← ENNReal.ofReal_toReal (centeredL2Dist_ne_top
    (hmem (pooledEmpiricalMeasure x y) f hf) (hmem (pooledEmpiricalMeasure x y) g hg))]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hs

private theorem zero_mem_closeDiffs (P : Measure X) {G : Set (X → ℝ)} (hG : G.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) : (0 : X → ℝ) ∈ closeDiffs P G δ := by
  obtain ⟨f, hf⟩ := hG
  refine ⟨(f, f), ⟨hf, hf, ?_⟩, sub_self f⟩
  simpa only [sub_self, eLpNorm_zero] using ENNReal.ofReal_pos.2 hδ

private theorem neg_mem_closeDiffs (P : Measure X) (G : Set (X → ℝ)) (δ : ℝ) :
    ∀ h ∈ closeDiffs P G δ, -h ∈ closeDiffs P G δ := by
  rintro h ⟨p, hp, rfl⟩
  refine ⟨(p.2, p.1), ⟨hp.2.1, hp.1, ?_⟩, ?_⟩
  · rw [show p.2 - p.1 = -(p.1 - p.2) by abel, eLpNorm_neg]
    exact hp.2.2
  · change p.2 - p.1 = -(p.1 - p.2)
    abel

private theorem integral_modulus_le_two_norm {T : Type*} (ν : Measure (LInf T))
    (ρ : T → T → ℝ≥0∞) (r : ℝ≥0∞) {C : ℝ≥0∞}
    (hC : ∫⁻ z, ‖z‖ₑ ∂ν ≤ C) : ∫⁻ z, lInfModulus ρ r z ∂ν ≤ 2 * C := by
  calc _ ≤ ∫⁻ z, 2 * ‖z‖ₑ ∂ν := lintegral_mono fun z =>
      iSup_le fun f => iSup_le fun g => iSup_le fun _ => by
        simpa only [Real.eNorm_eq_ofReal_abs] using
          LipschitzDonsker.enorm_apply_sub_le z f g
    _ = 2 * ∫⁻ z, ‖z‖ₑ ∂ν := lintegral_const_mul' _ _ (by norm_num)
    _ ≤ _ := mul_le_mul' le_rfl hC

/-- Quantitative local outer bound in the all-law uniform pre-Gaussian
remark (van der Vaart and Wellner (2023), p. 262). The GIVEN bridge laws
control the conditional supremum for every pooled sample. Raw-local Pm
supplies completed Fubini, and a global variance-error outer mean controls
the exceptional samples with a fixed Gaussian norm constant. No entropy,
intrinsic-local Pm, measurable law selector or variance event is assumed. -/
theorem outerLIntegral_empModulus_le_allLaw_variance
    (P : ProbabilityMeasure X) {G : Set (X → ℝ)} (hG : G.Nonempty)
    (hm : ∀ f ∈ G, Measurable f) {M : ℝ} (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M)
    {η : ℝ} (hη : 0 < η)
    (hPm : IsPMeasurableClass (P : Measure X) (closeDiffs (P : Measure X) G (η / 2)))
    (ν : ProbabilityMeasure X → Measure (LInf G))
    (hprob : ∀ Q, IsProbabilityMeasure (ν Q))
    (ht : ∀ Q (ε : ℝ), 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧
      ν Q Kᶜ ≤ ENNReal.ofReal ε)
    (hν : ∀ Q k (c : Fin k → G), (ν Q).map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); (Q : Measure X)]))
    {C a : ℝ≥0∞} (hC : ∀ Q, ∫⁻ z, ‖z‖ₑ ∂ν Q ≤ C)
    (ha : ∀ Q, ∫⁻ z, lInfModulus (fun f g : G =>
      centeredL2Dist (Q : Measure X) (f : X → ℝ) g) (ENNReal.ofReal (2 * η)) z ∂ν Q ≤ a)
    {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => (P : Measure X))
        (empModulus (P : Measure X) G (η / 2)) ≤
      (2 * ENNReal.ofReal (Real.sqrt (Real.pi / 2))) * a +
      ((4 * ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * C) / ENNReal.ofReal (η ^ 2)) *
        outerLIntegral ((Measure.pi fun _ : Fin n => (P : Measure X)).prod
          (Measure.pi fun _ : Fin n => (P : Measure X)))
            (pooledVarianceDeviation (P : Measure X) G n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let H := closeDiffs (P : Measure X) G (η / 2)
  let μ := (Measure.pi fun _ : Fin n => (P : Measure X)).prod
    (Measure.pi fun _ : Fin n => (P : Measure X))
  let V := pooledVarianceDeviation (P : Measure X) G n
  let κ := ENNReal.ofReal (Real.sqrt (Real.pi / 2))
  let A := 2 * κ * a
  let B := 4 * κ * C
  let θ := ENNReal.ofReal (η ^ 2)
  let R (q : (Fin n → X) × (Fin n → X)) : ℝ≥0∞ :=
    ∫⁻ e, ⨆ h : H, ‖∑ i, ((Real.sqrt n)⁻¹ *
      ((h : X → ℝ) (q.1 i) - (h : X → ℝ) (q.2 i))) * boolSign (e i)‖ₑ
        ∂rademacherMeasure n
  have h0 : (0 : X → ℝ) ∈ H := zero_mem_closeDiffs _ hG (by positivity)
  have hnH : ∀ h ∈ H, -h ∈ H := neg_mem_closeDiffs _ _ _
  have hθ : θ ≠ 0 := (ENNReal.ofReal_pos.2 (sq_pos_of_pos hη)).ne'
  have htθ : θ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : ∀ q, R q ≤ A + (B / θ) * V q := by
    intro q
    let Q : ProbabilityMeasure X := ⟨pooledEmpiricalMeasure q.1 q.2, inferInstance⟩
    let : IsProbabilityMeasure (ν Q) := hprob Q
    have hmem (u : X → ℝ) (hu : u ∈ G) : MemLp u 2 (Q : Measure X) :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
        (eLpNorm_mono_real (hm u hu).aestronglyMeasurable (hGM u hu)).trans_lt
          (memLp_const M).eLpNorm_lt_top
    have hglobal : R q ≤ B := by
      have hH : ∀ h ∈ H, ∃ f ∈ G, ∃ g ∈ G, h = f - g ∧
          centeredL2Dist (pooledEmpiricalMeasure q.1 q.2) f g < ⊤ := by
        rintro h ⟨p, hp, rfl⟩
        refine ⟨p.1, hp.1, p.2, hp.2.1, rfl, lt_top_iff_ne_top.2 ?_⟩
        exact centeredL2Dist_ne_top (hmem p.1 hp.1) (hmem p.2 hp.2.1)
      have h := lintegral_paired_rademacher_le_bridge_modulus hm measurable_const hGM
        h0 hnH hn q.1 q.2 hH (ν Q) (ht Q) (hν Q)
      refine h.trans ?_
      calc _ ≤ (2 * κ) * (2 * C) :=
          mul_le_mul' le_rfl (integral_modulus_le_two_norm _ _ _ (hC Q))
        _ = B := by dsimp [B]; ring
    by_cases hv : V q ≤ θ
    · have hH : ∀ h ∈ H, ∃ f ∈ G, ∃ g ∈ G, h = f - g ∧
          centeredL2Dist (pooledEmpiricalMeasure q.1 q.2) f g < ENNReal.ofReal (2 * η) := by
        rintro h ⟨p, hp, rfl⟩
        exact ⟨p.1, hp.1, p.2, hp.2.1, rfl,
          raw_close_pooled_intrinsic (P : Measure X) hm hGM hn q.1 q.2 hη hv
            hp.1 hp.2.1 hp.2.2⟩
      have h := lintegral_paired_rademacher_le_bridge_modulus hm measurable_const hGM
        h0 hnH hn q.1 q.2 hH (ν Q) (ht Q) (hν Q)
      exact (h.trans (mul_le_mul' le_rfl (ha Q))).trans le_self_add
    · have hv' : θ ≤ V q := (lt_of_not_ge hv).le
      refine hglobal.trans (le_add_of_le_right ?_)
      calc B = (B / θ) * θ := (ENNReal.div_mul_cancel hθ htθ).symm
        _ ≤ _ := mul_le_mul' le_rfl hv'
  have hsym := outerLIntegral_empModulus_le_paired_normalized (P : Measure X) hGM hPm hn
  calc _ ≤ ∫⁻ q, R q ∂μ := hsym
    _ ≤ ∫⁻ q, A + (B / θ) * V q ∂μ := lintegral_mono hb
    _ ≤ outerLIntegral μ (fun q => A + (B / θ) * V q) := lintegral_le_outerLIntegral _ _
    _ ≤ outerLIntegral μ (fun _ => A) + (B / θ) * outerLIntegral μ V :=
      (outerLIntegral_add_le _ _).trans
        (add_le_add le_rfl (outerLIntegral_const_mul_le _ _))
    _ ≤ _ := by
      apply add_le_add ?_ le_rfl
      refine (outerLIntegral_le_lintegral measurable_const (fun _ => le_rfl)).trans ?_
      simp only [lintegral_const, measure_univ, mul_one, A, κ]
      exact le_rfl

end EmpiricalProcess
