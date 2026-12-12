/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.WeightedGaussianSkeleton
import EmpiricalProcess.Literature.CubeRootMaxScoreIndexCDF
import EmpiricalProcess.Literature.CubeRootCauchySampling

/-!
# A countable Gaussian skeleton for the actual maximum-score noise kernel

Cattaneo, Jansson and Nagasawa (2020), main pp.2211–2212 and supplement p.15.
The index kernel is the ACTUAL conditional index kernel of the threshold-image
observed law. The measurable canonical boundary weight is returned by the
actual/rational index-CDF frontend and retained in the covariance transport.
Only proper weighted first feature norm is needed by the Gaussian constructor;
source feature M2 and the returned density bound discharge it here.

Construction is on countable unit-ball skeletons, with an actual dense choice. Every path
is bounded and uniformly continuous for the inherited feature metric, and the
whole bounded-profile random variable is Borel measurable with a proper actual
supremum second moment. No stochastic extension to the full uncountable unit ball,
global growth, attainment, argmax, full generic MS implication, CMS,
Honoré–Kyriazidou identification or optimization theorem is claimed.
-/

namespace EmpiricalProcess.CubeRoot.GaussianSkeleton

open MeasureTheory ProbabilityTheory Set Filter Topology MSPrimitive WeightedGaussian
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The SAME canonical boundary density, not a separately supplied noise weight. -/
noncomputable def sourceBoundaryWeight (f : E → ℝ → ℝ) (θ0 : E) (v : E) : ℝ :=
  f v (-⟪v, θ0⟫)

omit [FiniteDimensional ℝ E] in
theorem measurable_sourceBoundaryWeight {f : E → ℝ → ℝ}
    (hfm : Measurable (Function.uncurry f)) (θ0 : E) :
    Measurable (sourceBoundaryWeight f θ0) :=
  hfm.comp (measurable_id.prodMk (continuous_id.inner continuous_const).measurable.neg)

omit [FiniteDimensional ℝ E] in
/-- Source feature M2 and the density bound derive the weaker weighted norm condition.
No index or error moment is required. -/
theorem integrable_sourceBoundaryWeight (Q : Measure E) [IsProbabilityMeasure Q]
    {f : E → ℝ → ℝ} (hfm : Measurable (Function.uncurry f)) {B : ℝ}
    (hfB : ∀ v t, 0 ≤ f v t ∧ f v t ≤ B) (hV2 : MemLp (id : E → E) 2 Q) (θ0 : E) :
    Integrable (fun v ↦ sourceBoundaryWeight f θ0 v * ‖v‖) Q := by
  have hV : Integrable (fun v : E ↦ ‖v‖) Q := (hV2.integrable one_le_two).norm
  apply (hV.const_mul B).mono'
    ((measurable_sourceBoundaryWeight hfm θ0).mul measurable_norm).aestronglyMeasurable
  apply ae_of_all
  intro v
  simp only [Pi.mul_apply, Real.norm_eq_abs]
  dsimp only [sourceBoundaryWeight]
  rw [abs_of_nonneg (mul_nonneg (hfB v _).1 (norm_nonneg v))]
  exact mul_le_mul_of_nonneg_right (hfB v _).2 (norm_nonneg v)

omit [FiniteDimensional ℝ E] in
/-- Proper transport to the ACTUAL observed law pins the index kernel through the full
threshold-image construction. A feature marginal with an unrelated kernel is not used. -/
theorem source_covariance_transport (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) {f : E → ℝ → ℝ} (hfm : Measurable (Function.uncurry f))
    (hf0 : ∀ v t, 0 ≤ f v t)
    (hW : Integrable (fun v ↦ sourceBoundaryWeight f θ0 v * ‖v‖) Q)
    {s t : E} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    Integrable (fun z : Bool × ℝ × E ↦ f z.2.2 (-⟪z.2.2, θ0⟫) *
      twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫) (observedLaw Q eta k θ0) ∧
    msCov (observedLaw Q eta k θ0) f θ0 s t =
      gaussianWeightedCov Q (sourceBoundaryWeight f θ0) s t := by
  let g : E → ℝ := fun v ↦ sourceBoundaryWeight f θ0 v *
    twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫
  have hi : Integrable g Q := integrable_gaussianWeightedCov Q
    (measurable_sourceBoundaryWeight hfm θ0) (fun v ↦ hf0 v _) hW hs ht
  have hx : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2)
      (observedLaw Q eta k θ0) Q := ⟨hx, observedLaw_feature_map Q eta k θ0⟩
  refine ⟨hmp.integrable_comp_of_integrable hi, ?_⟩
  have hm := integral_map (μ := observedLaw Q eta k θ0) hx.aemeasurable
    (by rw [observedLaw_feature_map]; exact hi.aestronglyMeasurable)
  change (∫ z, g z.2.2 ∂observedLaw Q eta k θ0) = ∫ v, g v ∂Q
  rw [observedLaw_feature_map] at hm
  exact hm.symm

/-- A source-given conditional index CDF is aligned featurewise to the ACTUAL kernel.
The actual/rational conditional-CDF frontend derives its SAME measurable canonical f; the weighted
constructor supplies the full correlated Gaussian skeleton and proper supremum moment.
All density-law, Gaussian and continuity conclusions are derived, not source premises.
The source CDF hypotheses here are a selected SUFFICIENT version: featurewise C1 and a
strictly positive canonical CDF derivative at EVERY index value. This does not derive
that version from minimum SF1 or from a merely positive RN density representative. -/
theorem exists_sourceGaussianSkeleton (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (H : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (H v) ∧ ∀ t, 0 < deriv (H v) t ∧ deriv (H v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, H v q = cdf (eta v) q)
    (hV2 : MemLp (id : E → E) 2 Q) {S : Set E} (hSc : S.Countable)
    (hS0 : (0 : E) ∈ S) (hS : S ⊆ Metric.closedBall 0 1) :
    ∃ f : E → ℝ → ℝ, Measurable (Function.uncurry f) ∧
      (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      ∃ ν : Measure (LInf (skeletonFunctionClass S)), IsProbabilityMeasure ν ∧
        ∃ X : (LInf (skeletonFunctionClass S) × ℝ) → LInf S,
          Measurable X ∧ (∀ p, UniformContinuous (fun s ↦ X p s)) ∧
          (∀ p, X p ⟨0, hS0⟩ = 0) ∧
          IsCenteredGaussianProcess (fun s p ↦ X p s)
            (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s.1 t.1)
            (ν.prod (gaussianReal 0 1)) ∧
          Integrable (fun p ↦ (⨆ s : S, |X p s|) ^ 2) (ν.prod (gaussianReal 0 1)) := by
  obtain ⟨A, f, hA, hAQ, hfm, hcanon, hzero, hfB, hden, hfpos, hfcont, hproper, hF⟩ :=
    IndexCDF.exists_measurable_indexDensity_of_givenCDF Q eta H hB hreg hagree
  have hc : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t := by
    have hAAE : ∀ᵐ v ∂Q, v ∈ A := by rw [ae_iff]; exact hAQ
    exact hAAE.mono (fun v hv t ↦ hcanon v hv t)
  have hW := integrable_sourceBoundaryWeight Q hfm hfB hV2 θ0
  obtain ⟨ν, hν, hBridge, G, hGm, hGuc, hGb, hG0, hGgp, hG2, ⟨X, hXm, hXeq⟩, hraw⟩ :=
    exists_weightedGaussianSkeleton Q (measurable_sourceBoundaryWeight hfm θ0)
      (fun v ↦ (hfB v _).1) hW hSc hS0 hS
  have hnorm (s : S) : ‖s.1‖ ≤ 1 := by simpa using hS s.2
  have hK : (fun s t : S ↦ gaussianWeightedCov Q (sourceBoundaryWeight f θ0) s.1 t.1) =
      (fun s t : S ↦ msCov (observedLaw Q eta k θ0) f θ0 s.1 t.1) := by
    funext s t
    exact (source_covariance_transport Q eta k θ0 hfm
      (fun v t ↦ (hfB v t).1) hW (hnorm s) (hnorm t)).2.symm
  rw [hK] at hGgp
  have hfunc : (fun s p ↦ X p s) = G := by funext s p; exact hXeq p s
  refine ⟨f, hfm, hfB, hc, hden, ν, hν, X, hXm, ?_, ?_, ?_, ?_⟩
  · intro p
    simpa only [hXeq] using hGuc p
  · intro p
    rw [hXeq]
    exact hG0 p
  · rw [hfunc]
    exact hGgp
  · simpa only [hXeq] using hG2


section CauchyCalibration

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem ae_cauchyFeature_basis :
    ∀ᵐ v ∂cauchyFeatureLaw, ∃ j : Fin 2, v = msVecBasis j := by
  rw [cauchyFeatureLaw, unifLaw, Measure.ae_ennreal_smul_measure_iff (by simp)]
  rw [ae_finsetSum_measure_iff]
  intro j hj
  simpa only [ae_dirac_eq, Filter.Eventually, Filter.mem_pure, Set.mem_ofPred_eq] using
    (show ∃ k : Fin 2, msVecBasis j = msVecBasis k from ⟨j, rfl⟩)

private theorem weightedDirection_basis (j : Fin 2) :
    weightedDirection (msVecBasis j) = msVecBasis j := by
  simp only [weightedDirection, msVecBasis.norm_eq_one, inv_one, one_smul]

private theorem cauchyGaussianCov_basis (j k : Fin 2) :
    CauchySampling.cauchyGaussianCov (msVecBasis j) (msVecBasis k) =
      if j = k then 1 / (2 * Real.pi) else 0 := by
  simp only [CauchySampling.cauchyGaussianCov, Fin.sum_univ_two, msVec_inner_basis_basis]
  fin_cases j <;> fin_cases k <;> norm_num [twoSidedBrownianCov]

/-- Actual finite-feature auxiliary calibration. The canonical derivative version fixes
BOTH positive atoms, so R=Q and all means/bridge entries are DERIVED for the SAME weight. -/
theorem cauchy_weighted_calibration {f : E2 → ℝ → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ v t, 0 ≤ f v t)
    (hcanon : ∀ᵐ v ∂cauchyFeatureLaw,
      ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) :
    let w := sourceBoundaryWeight f (0 : E2)
    Integrable (fun v ↦ w v * ‖v‖) cauchyFeatureLaw ∧
      weightedMass cauchyFeatureLaw w = Real.pi⁻¹ ∧
      weightedFeatureLaw cauchyFeatureLaw w = cauchyFeatureLaw ∧
      (∀ j : Fin 2, skeletonMean cauchyFeatureLaw w (msVecBasis j) = 1 / 4) ∧
      (∀ j : Fin 2, cov[weightedHalfspaceIncr (msVecBasis j),
        weightedHalfspaceIncr (msVecBasis j); skeletonAuxiliaryLaw cauchyFeatureLaw w] = 3 / 16) ∧
      cov[weightedHalfspaceIncr (msVecBasis 0), weightedHalfspaceIncr (msVecBasis 1);
        skeletonAuxiliaryLaw cauchyFeatureLaw w] = -(1 / 16) := by
  let w := sourceBoundaryWeight f (0 : E2)
  have hwm : Measurable w := measurable_sourceBoundaryWeight hfm 0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ hf0 v _
  have hwj (j : Fin 2) : w (msVecBasis j) = Real.pi⁻¹ := by
    simpa only [w, sourceBoundaryWeight, inner_zero_right, neg_zero] using
      CauchySampling.canonical_cauchy_density_at_basis hcanon j
  have hWA : (fun v ↦ w v * ‖v‖) =ᵐ[cauchyFeatureLaw] (fun _ ↦ Real.pi⁻¹) := by
    filter_upwards [ae_cauchyFeature_basis] with v hv
    obtain ⟨j, rfl⟩ := hv
    rw [hwj, msVecBasis.norm_eq_one, mul_one]
  have hW : Integrable (fun v ↦ w v * ‖v‖) cauchyFeatureLaw :=
    (integrable_const Real.pi⁻¹).congr hWA.symm
  have hc : weightedMass cauchyFeatureLaw w = Real.pi⁻¹ := by
    rw [weightedMass, integral_congr_ae hWA]
    simp
  have hpi : Real.pi⁻¹ ≠ 0 := inv_ne_zero Real.pi_ne_zero
  have hR : weightedFeatureLaw cauchyFeatureLaw w = cauchyFeatureLaw := by
    rw [weightedFeatureLaw, hc, ite_eq_right_iff.mpr (fun h ↦ (hpi h).elim)]
    have hd : (fun v ↦ ENNReal.ofReal (w v * ‖v‖ / Real.pi⁻¹)) =ᵐ[cauchyFeatureLaw] 1 := by
      filter_upwards [hWA] with v hv
      rw [hv, div_self hpi, ENNReal.ofReal_one]
      rfl
    rw [withDensity_congr_ae hd, withDensity_one]
  have hm (j : Fin 2) : skeletonMean cauchyFeatureLaw w (msVecBasis j) = 1 / 4 := by
    rw [skeletonMean, integral_weightedHalfspaceIncr cauchyFeatureLaw hw hW
      (by simp only [msVecBasis.norm_eq_one, le_refl])]
    rw [hR, cauchyFeatureLaw, integral_unifLaw]
    simp only [Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul, weightedDirection_basis,
      msVec_inner_basis_basis]
    fin_cases j <;> norm_num
  have hK (s t : E2) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
      gaussianWeightedCov cauchyFeatureLaw w s t = CauchySampling.cauchyGaussianCov s t := by
    have hh := (source_covariance_transport cauchyFeatureLaw cauchyIndexKernel
      cauchyErrorKernel (0 : E2) hfm hf0 hW hs ht).2
    rw [← hh]
    exact CauchySampling.msCov_cauchy hfm hcanon s t
  have hI (j k : Fin 2) : (∫ p, weightedHalfspaceIncr (msVecBasis j) p *
      weightedHalfspaceIncr (msVecBasis k) p ∂skeletonAuxiliaryLaw cauchyFeatureLaw w) =
        if j = k then 1 / 4 else 0 := by
    have hg := weighted_gram_identity cauchyFeatureLaw hwm hw hW
      (by simp only [msVecBasis.norm_eq_one, le_refl] : ‖msVecBasis j‖ ≤ 1)
      (by simp only [msVecBasis.norm_eq_one, le_refl] : ‖msVecBasis k‖ ≤ 1)
    rw [hc, hK _ _ (by simp)
      (by simp), cauchyGaussianCov_basis] at hg
    split_ifs at hg ⊢ <;> field_simp [Real.pi_ne_zero] at hg <;> linarith
  let _ := isProbabilityMeasure_skeletonAuxiliaryLaw cauchyFeatureLaw hw hW
  have hcov (j k : Fin 2) : cov[weightedHalfspaceIncr (msVecBasis j),
      weightedHalfspaceIncr (msVecBasis k); skeletonAuxiliaryLaw cauchyFeatureLaw w] =
        (if j = k then 1 / 4 else 0) - 1 / 16 := by
    rw [covariance_eq_sub (memLp_weightedHalfspaceIncr cauchyFeatureLaw hw hW _)
      (memLp_weightedHalfspaceIncr cauchyFeatureLaw hw hW _)]
    simp only [Pi.mul_apply]
    rw [hI]
    change (if j = k then 1 / 4 else 0) - skeletonMean cauchyFeatureLaw w (msVecBasis j) *
      skeletonMean cauchyFeatureLaw w (msVecBasis k) = _
    rw [hm, hm]
    ring
  refine ⟨hW, hc, hR, hm, fun j ↦ ?_, ?_⟩
  · rw [hcov]
    norm_num
  · rw [hcov]
    norm_num

end CauchyCalibration

section CauchyClient

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- A nondegenerate ACTUAL Cauchy-feature client calls the NEW weighted constructor on a
countable DENSE full-unit-ball skeleton containing both basis directions. The same shared
Normal restores the full covariance, not merely the marginal variances. No GP is supplied.
The selected f is from the actual Cauchy primitive-law constructor; its SAME all-index
canonical identity is preserved. It is not asserted to be the particular existential
witness selected by the conditional-CDF frontend. -/
theorem exists_cauchyGaussianSkeleton :
    ∃ (f : E2 → ℝ → ℝ) (S : Set E2), Measurable (Function.uncurry f) ∧
      (∀ᵐ v ∂cauchyFeatureLaw, ∀ t, f v t = deriv (cdf (cauchyIndexKernel v)) t) ∧
      S.Countable ∧ (0 : E2) ∈ S ∧ S ⊆ Metric.closedBall 0 1 ∧
      Metric.closedBall (0 : E2) 1 ⊆ closure S ∧
      ∃ b : Fin 2 → S, (∀ j, (b j).1 = msVecBasis j) ∧
        weightedMass cauchyFeatureLaw (sourceBoundaryWeight f 0) = Real.pi⁻¹ ∧
        weightedFeatureLaw cauchyFeatureLaw (sourceBoundaryWeight f 0) = cauchyFeatureLaw ∧
        (∀ j, skeletonMean cauchyFeatureLaw (sourceBoundaryWeight f 0) (msVecBasis j) = 1 / 4) ∧
        ∃ ν : Measure (LInf (skeletonFunctionClass S)), IsProbabilityMeasure ν ∧
          (∀ j, cov[(fun z : LInf (skeletonFunctionClass S) ↦ z (skeletonIndex S (b j))),
            (fun z ↦ z (skeletonIndex S (b j))); ν] = 3 / 16) ∧
          cov[(fun z : LInf (skeletonFunctionClass S) ↦ z (skeletonIndex S (b 0))),
            (fun z ↦ z (skeletonIndex S (b 1))); ν] = -(1 / 16) ∧
          ∃ X : (LInf (skeletonFunctionClass S) × ℝ) → LInf S,
            Measurable X ∧ (∀ p, UniformContinuous (fun s ↦ X p s)) ∧
            (∃ s0 : S, s0.1 = 0 ∧ ∀ p, X p s0 = 0) ∧
            IsCenteredGaussianProcess (fun s p ↦ X p s)
              (fun s t ↦ CauchySampling.cauchyGaussianCov s.1 t.1)
              (ν.prod (gaussianReal 0 1)) ∧
            Integrable (fun p ↦ (⨆ s : S, |X p s|) ^ 2) (ν.prod (gaussianReal 0 1)) ∧
            (∀ j, Var[(fun p ↦ X p (b j)); ν.prod (gaussianReal 0 1)] =
              1 / (2 * Real.pi)) ∧
            cov[(fun p ↦ X p (b 0)), (fun p ↦ X p (b 1)); ν.prod (gaussianReal 0 1)] = 0 := by
  obtain ⟨f, d, hrm, hfm, hdm, hL, hden, hcanon, hdcanon, hMs, hSigned, hfB,
    hfpos, hmB, hm0, hDeriv, hCont, hLip, hM6⟩ := exists_cauchy_source_primitives
  let w := sourceBoundaryWeight f (0 : E2)
  have hwm : Measurable w := measurable_sourceBoundaryWeight hfm 0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ (hfB v _).1
  obtain ⟨hW, hc, hR, hm, hdiag, hcross⟩ :=
    cauchy_weighted_calibration hfm (fun v t ↦ (hfB v t).1) hcanon
  obtain ⟨D, hDc, hD0, hDs, hDd⟩ := exists_countable_unitBall_skeleton (E := E2)
  let S : Set E2 := D ∪ Set.range msVecBasis
  have hSc : S.Countable := hDc.union (Set.countable_range _)
  have hS0 : (0 : E2) ∈ S := Or.inl hD0
  have hS : S ⊆ Metric.closedBall 0 1 := by
    rintro v (hv | ⟨j, rfl⟩)
    · exact hDs hv
    · simp [Metric.mem_closedBall]
  have hSd : Metric.closedBall (0 : E2) 1 ⊆ closure S :=
    hDd.trans (closure_mono subset_union_left)
  let b : Fin 2 → S := fun j ↦ ⟨msVecBasis j, Or.inr ⟨j, rfl⟩⟩
  obtain ⟨ν, hν, hBridge, G, hGm, hGuc, hGb, hG0, hGgp, hG2, ⟨X, hXm, hXeq⟩, hraw⟩ :=
    exists_weightedGaussianSkeleton cauchyFeatureLaw hwm hw hW hSc hS0 hS
  let := hν
  have hnorm (s : S) : ‖s.1‖ ≤ 1 := by simpa using hS s.2
  have hK (s t : S) : gaussianWeightedCov cauchyFeatureLaw w s.1 t.1 =
      CauchySampling.cauchyGaussianCov s.1 t.1 := by
    have hh := (source_covariance_transport cauchyFeatureLaw cauchyIndexKernel
      cauchyErrorKernel (0 : E2) hfm (fun v t ↦ (hfB v t).1) hW
        (hnorm s) (hnorm t)).2
    rw [← hh]
    exact CauchySampling.msCov_cauchy hfm hcanon _ _
  have hGP : IsCenteredGaussianProcess (fun s p ↦ X p s)
      (fun s t ↦ CauchySampling.cauchyGaussianCov s.1 t.1)
      (ν.prod (gaussianReal 0 1)) := by
    have hfunc : (fun s p ↦ X p s) = G := by funext s p; exact hXeq p s
    rw [hfunc]
    convert hGgp using 1
    funext s t
    exact (hK s t).symm
  have hBd (j : Fin 2) : cov[(fun z : LInf (skeletonFunctionClass S) ↦
      z (skeletonIndex S (b j))), (fun z ↦ z (skeletonIndex S (b j))); ν] = 3 / 16 := by
    rw [hBridge.covariance_eq]
    exact hdiag j
  have hBc : cov[(fun z : LInf (skeletonFunctionClass S) ↦
      z (skeletonIndex S (b 0))), (fun z ↦ z (skeletonIndex S (b 1))); ν] = -(1 / 16) := by
    rw [hBridge.covariance_eq]
    exact hcross
  refine ⟨f, S, hfm, hcanon, hSc, hS0, hS, hSd, b, fun j ↦ rfl, hc, hR, hm,
    ν, hν, hBd, hBc, X, hXm, ?_, ?_, hGP, ?_, ?_, ?_⟩
  · intro p
    simpa only [hXeq] using hGuc p
  · refine ⟨⟨0, hS0⟩, rfl, fun p ↦ ?_⟩
    rw [hXeq]
    exact hG0 p
  · simpa only [hXeq] using hG2
  · intro j
    have h2 := (hGP.isGaussianProcess.hasGaussianLaw_eval (b j)).memLp_two
    rw [← covariance_self h2.aemeasurable, hGP.covariance_eq]
    change CauchySampling.cauchyGaussianCov (msVecBasis j) (msVecBasis j) = _
    simpa using cauchyGaussianCov_basis j j
  · rw [hGP.covariance_eq]
    exact cauchyGaussianCov_basis 0 1

end CauchyClient

end EmpiricalProcess.CubeRoot.GaussianSkeleton
