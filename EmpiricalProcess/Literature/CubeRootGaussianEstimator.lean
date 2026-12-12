/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMulti
import EmpiricalProcess.Literature.CubeRootGaussianArgmax
import EmpiricalProcess.Donsker.Reduction

/-!
# An actual maximum-score estimator and its retained Gaussian argmax

This composes the actual estimator theorem with a constructed weighted Gaussian law,
using Cattaneo, Jansson and Nagasawa (2020), main Theorem 1, display (9), p.2210,
Section 4.1, pp.2211–2212, and supplement Corollary MS, pp.14–17.
Bounded conditional density, nearby population smoothness, identification, a convex
compact parameter set and canonical finite-row near-max conditions remain explicit.
The Gaussian process and measurable strict selector are constructed. This does not
derive minimum-source population geometry, nonconvex localization, bootstrap inference
or convergence of estimator risks.
-/

namespace EmpiricalProcess.CubeRoot.GaussianEstimator

universe uIid

open MeasureTheory ProbabilityTheory Set Filter Topology Metric MSPrimitive
open EmpiricalProcess.WeightedGlobal EmpiricalProcess.WeightedGaussianLaw
open EmpiricalProcess.StationaryArgmax
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- The actual density bound and a proper first feature norm derive proper boundary
weighted norm. No index or error moment is required. -/
theorem integrable_boundaryWeight_featureMap (P : Measure (Bool × ℝ × E))
    {f : E → ℝ → ℝ} (hfm : Measurable (Function.uncurry f)) {B : ℝ}
    (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hV : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖) P) (θ0 : E) :
    Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f θ0 v * ‖v‖)
      (P.map (fun z : Bool × ℝ × E ↦ z.2.2)) := by
  have hx : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hN : Integrable (fun v : E ↦ ‖v‖) (P.map (fun z ↦ z.2.2)) :=
    (integrable_map_measure measurable_norm.aestronglyMeasurable hx.aemeasurable).2 hV
  apply (hN.const_mul B).mono'
    ((GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0).mul
      measurable_norm).aestronglyMeasurable
  apply ae_of_all
  intro v
  simp only [Pi.mul_apply, Real.norm_eq_abs]
  dsimp only [GaussianSkeleton.sourceBoundaryWeight]
  rw [abs_of_nonneg (mul_nonneg (hf0 v _) (norm_nonneg v))]
  exact mul_le_mul_of_nonneg_right (hfB v _) (norm_nonneg v)

omit [FiniteDimensional ℝ E] in
/-- Proper all-parameter covariance transport through the ACTUAL feature marginal.
No representation by a conditional kernel or unrelated feature law is substituted. -/
theorem covariance_featureMap (P : Measure (Bool × ℝ × E))
    {f : E → ℝ → ℝ} (hfm : Measurable (Function.uncurry f)) (θ0 : E)
    (hW : Integrable (fun v ↦ GaussianSkeleton.sourceBoundaryWeight f θ0 v * ‖v‖)
      (P.map (fun z : Bool × ℝ × E ↦ z.2.2))) (s t : E) :
    Integrable (fun z : Bool × ℝ × E ↦ f z.2.2 (-⟪z.2.2, θ0⟫) *
      twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫) P ∧
    msCov P f θ0 s t = WeightedGaussian.gaussianWeightedCov
      (P.map (fun z : Bool × ℝ × E ↦ z.2.2))
      (GaussianSkeleton.sourceBoundaryWeight f θ0) s t := by
  let w := GaussianSkeleton.sourceBoundaryWeight f θ0
  let g : E → ℝ := fun v ↦ w v * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫
  have hi : Integrable g (P.map (fun z : Bool × ℝ × E ↦ z.2.2)) :=
    integrable_weightedCov_signed _
      (GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0) hW s t
  have hx : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  refine ⟨hi.comp_measurable hx, ?_⟩
  have hm := integral_map (μ := P) hx.aemeasurable hi.aestronglyMeasurable
  change (∫ z, g z.2.2 ∂P) = ∫ v, g v ∂P.map (fun z : Bool × ℝ × E ↦ z.2.2)
  exact hm.symm

section Pullback

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Only an inequality is asserted for a possibly nonmeasurable bounded statistic.
Local pullback ingredient for CJN (2020), display (9), p.2210. -/
theorem outerExp_comp_measurePreserving_le {T : A → B} (hT : MeasurePreserving T μ ν)
    {g : B → ℝ} (hg : IsBoundedMap g) :
    outerExp μ (fun x ↦ g (T x)) ≤ outerExp ν g := by
  have hgb : IsBoundedMap (fun x ↦ g (T x)) := by
    obtain ⟨C, hC⟩ := hg
    exact ⟨C, fun x ↦ hC (T x)⟩
  apply le_outerExp hg
  intro U hUm hUi hgU
  have hUmMap : AEStronglyMeasurable U (μ.map T) := by
    rw [hT.map_eq]
    exact hUi.aestronglyMeasurable
  have hInt := integral_map hT.measurable.aemeasurable hUmMap
  rw [hT.map_eq] at hInt
  exact (outerExp_le_integral hgb (hUm.comp hT.measurable)
    (hT.integrable_comp_of_integrable hUi) (fun x ↦ hgU (T x))).trans_eq hInt.symm

/-- The inner inequality is the negative dual of the outer inequality.
Local pullback ingredient for CJN (2020), display (9), p.2210. -/
theorem innerExp_le_comp_measurePreserving {T : A → B} (hT : MeasurePreserving T μ ν)
    {g : B → ℝ} (hg : IsBoundedMap g) :
    innerExp ν g ≤ innerExp μ (fun x ↦ g (T x)) := by
  exact neg_le_neg (outerExp_comp_measurePreserving_le hT hg.neg)

end Pullback

/-- Canonical weak convergence transfers through measure-preserving row maps by
upper/lower expectation squeezing; finite-n outer expectations need not be equal.
Local sampling transfer for CJN (2020), display (9), p.2210. -/
theorem weakConv_comp_measurePreserving
    {ι : Type*} {A B : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] {μ : ∀ i, Measure (A i)} {ν : ∀ i, Measure (B i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {X : ∀ i, B i → D} {T : ∀ i, A i → B i} {l : Filter ι} {L : Measure D}
    (hT : ∀ i, MeasurePreserving (T i) (μ i) (ν i)) (h : WeakConv ν X l L) :
    WeakConv μ (fun i x ↦ X i (T i x)) l L := by
  intro f
  have hInner : Tendsto (fun i ↦ innerExp (ν i) (fun x ↦ f (X i x))) l
      (𝓝 (∫ y, f y ∂L)) := by
    have hn := (h (-f)).neg
    simpa only [innerExp, BoundedContinuousFunction.coe_neg, Pi.neg_apply,
      integral_neg, neg_neg] using hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hInner (h f) ?_ ?_
  · intro i
    exact (innerExp_le_comp_measurePreserving (hT i) (isBoundedMap_comp f (X i))).trans
      (innerExp_le_outerExp (isBoundedMap_comp f (fun x ↦ X i (T i x))))
  · intro i
    exact outerExp_comp_measurePreserving_le (hT i) (isBoundedMap_comp f (X i))

/-- The finite row of actual measurable iid observations has its canonical product law.
Local sampling ingredient for CJN (2020), display (9), p.2210. -/
theorem iid_prefix_measurePreserving
    {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Z) [IsProbabilityMeasure P]
    (X : ℕ → A → Z) (hXm : ∀ i, Measurable (X i))
    (hInd : iIndepFun X μ) (hLaw : ∀ i, μ.map (X i) = P) (n : ℕ) :
    MeasurePreserving (fun x ↦ fun i : Fin n ↦ X i x) μ (Measure.pi fun _ : Fin n ↦ P) := by
  exact ⟨measurable_pi_iff.2 (fun i : Fin n ↦ hXm i),
    map_sample_eq_pi hXm hInd hLaw n⟩

/-- ANY iid source space inherits a canonical finite-row statistic's weak limit,
even if the statistic is not measurable. Its canonical near-max contract is retained.
Local sampling transfer for CJN (2020), display (9), p.2210. -/
theorem weakConv_iid_prefix
    {A Z D : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    [TopologicalSpace D] [MeasurableSpace D]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Z) [IsProbabilityMeasure P]
    (X : ℕ → A → Z) (hXm : ∀ i, Measurable (X i))
    (hInd : iIndepFun X μ) (hLaw : ∀ i, μ.map (X i) = P)
    (stat : ∀ n, (Fin n → Z) → D) {L : Measure D}
    (h : WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ P) stat atTop L) :
    WeakConv (fun _ : ℕ ↦ μ) (fun n x ↦ stat n (fun i ↦ X i x)) atTop L :=
  weakConv_comp_measurePreserving
    (fun n ↦ iid_prefix_measurePreserving μ P X hXm hInd hLaw n) h


/-- ONE Gaussian constructor supplies the process and strict selector used by the
actual original-score estimator theorem. Happ is the actual negative population
Hessian. All inherited process/unit/trajectory/radius fields are retained.
CJN (2020), Theorem 1, display (9), p.2210, and supplement Corollary MS, pp.14–17,
with explicit bounded-density, population-geometry and convex-parameter conditions. -/
theorem exists_gaussianEstimator_argmax (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    let Q := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
    let w := GaussianSkeleton.sourceBoundaryWeight f θ0
    let Happ := -D2M θ0
    ∃ μ : Measure (Π n, WeightedGlobal.weightedGlobalState (E := E) n),
      IsProbabilityMeasure μ ∧
      ∃ F : (Π n, WeightedGlobal.weightedGlobalState (E := E) n) → C(E, ℝ),
        Measurable F ∧ (∀ x, F x 0 = 0) ∧
        F =ᵐ[μ] WeightedGlobal.weightedGlobalGlue ∧
        μ.map F = μ.map WeightedGlobal.weightedGlobalGlue ∧
        IsCenteredGaussianProcess (fun s x ↦ F x s)
          (WeightedGaussian.gaussianWeightedCov Q w) μ ∧
        IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ ∧
        (∀ (K : Set E), IsCompact K →
          Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
        IsTightMeasureSet {μ.map F} ∧
        (∀ (m : ℕ) (c : Fin m → E),
          μ.map (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) :
            EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0
              (Matrix.of fun i j ↦ WeightedGaussian.gaussianWeightedCov Q w (c i) (c j))) ∧
        (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
        (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
        (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
          (μ.map F).map (amplitudeProfileDilate a)) ∧
        (∀ a : ℝ, 0 < a → (μ.map F).map (normalizedProfileDilate a) = μ.map F) ∧
        (∀ h : E, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
        (∀ T : C(E, ℝ) → C(E, ℝ),
          μ.map (T ∘ F) = μ.map (T ∘ WeightedGlobal.weightedGlobalGlue)) ∧
        ∃ S : (Π n, weightedGlobalState (E := E) n) → E, Measurable S ∧
        (∀ᵐ x ∂μ, ∃! s : E, ∀ t : E,
          F x t - argmaxQuadratic Happ t ≤ F x s - argmaxQuadratic Happ s) ∧
        (∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
          F x t - argmaxQuadratic Happ t < F x (S x) - argmaxQuadratic Happ (S x)) ∧
        IsTightMeasureSet {μ.map S} ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => P)
          (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
        (∀ (A : Type uIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
          (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
          (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = P),
          WeakConv (fun _ : ℕ ↦ ν)
            (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
            atTop (μ.map S)) ∧
        ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
          (hν : IsProbabilityMeasure ν),
          let _ := hν
          ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
              C(Metric.closedBall (0 : E) 1, ℝ),
            Measurable U ∧ (∀ p, U p ⟨0, by simp⟩ = 0) ∧
            Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
            IsCenteredGaussianProcess (fun s p ↦ U p s)
              (fun s t ↦ WeightedGaussian.gaussianWeightedCov Q w s.1 t.1)
              (ν.prod (gaussianReal 0 1)) ∧
            μ = WeightedGlobal.weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
            ∀ (r : ℝ) (hr : 0 < r),
              (μ.map F).map (WeightedGlobal.globalProfileRestriction r) =
                WeightedGlobal.scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
              (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  let Q : Measure E := P.map (fun z : Bool × ℝ × E ↦ z.2.2)
  let w : E → ℝ := GaussianSkeleton.sourceBoundaryWeight f θ0
  let Happ : E →L[ℝ] E →L[ℝ] ℝ := -D2M θ0
  have hwm : Measurable w := GaussianSkeleton.measurable_sourceBoundaryWeight hfm θ0
  have hw : ∀ v, 0 ≤ w v := fun v ↦ hf0 v _
  have hW : Integrable (fun v ↦ w v * ‖v‖) Q :=
    integrable_boundaryWeight_featureMap P hfm hf0 hfB hx2 θ0
  have hH : ∀ s : E, s ≠ 0 → 0 < Happ s s := by
    intro s hs
    simpa only [Happ, neg_apply] using neg_pos.mpr (hpd s hs)
  obtain ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, S, hSm, hUnique, hStrict, hST, hunit⟩ :=
    GaussianArgmax.exists_weightedGaussianArgmax Q hwm hw hW Happ hH
  let _ := hμ
  have hCov (s t : E) : msCov P f θ0 s t =
      WeightedGaussian.gaussianWeightedCov Q w s t :=
    (covariance_featureMap P hfm θ0 hW s t).2
  have hGD : IsCenteredGaussianProcess (fun s x ↦ F x s) (msCov P f θ0) μ :=
    ⟨hG.isGaussianProcess, hG.integral_eq_zero, fun s t ↦
      (hG.covariance_eq s t).trans (hCov s t).symm⟩
  have hStrictD : ∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
      F x t + D2M θ0 t t / 2 < F x (S x) + D2M θ0 (S x) (S x) / 2 := by
    simpa only [argmaxQuadratic, Happ, neg_apply, neg_div,
      sub_neg_eq_add] using hStrict
  have hWeak := weakConv_msVecEstimator_argmax P hd hfm hf0 hfB hx2 hΘ hΘc hη hint
    hfc hDM hD2M hD2c hpd huniq
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hGD hSm hStrictD hθhatΘ hnear
  have hAny (A : Type uIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
      (X : ℕ → A → Bool × ℝ × E) (hXm : ∀ i, Measurable (X i))
      (hInd : iIndepFun X ν) (hXLaw : ∀ i, ν.map (X i) = P) :
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0)) atTop (μ.map S) :=
    weakConv_iid_prefix ν P X hXm hInd hXLaw
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) hWeak
  exact ⟨μ, hμ, F, hFm, hF0, he, hLaw, hG, hGD, hM, hT, hFD, hAff, hSub,
    hA, hN, hI, hTransfer, S, hSm, hUnique, hStrict, hST, hWeak, hAny, hunit⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Canonical ALL-t equality transfers continuity to the SAME selected density.
An auxiliary density version is not a new process, law, unit witness or selector.
CJN (2020), Condition MS(ii), supplement p.14, in its selected canonical version. -/
theorem ae_continuous_selectedCanonicalDensity
    (Q : Measure E) [IsProbabilityMeasure Q] (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (J : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (J v) ∧
      ∀ t, 0 < deriv (J v) t ∧ deriv (J v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, J v q = cdf (eta v) q)
    {f : E → ℝ → ℝ}
    (hcanon : ∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) :
    ∀ᵐ v ∂Q, Continuous (f v) := by
  obtain ⟨A, g, hA, hAQ, hgm, hgcanon, hgz, hgB, hgden,
    hgpos, hgcont, hgproper, hJF⟩ :=
    IndexCDF.exists_measurable_indexDensity_of_givenCDF Q eta J hB hreg hagree
  have hAAE : ∀ᵐ v ∂Q, v ∈ A := by
    rw [ae_iff]
    exact hAQ
  filter_upwards [hAAE, hcanon, hgcont] with v hv hf hc
  have hfg : f v = g v := funext fun t ↦ (hf t).trans (hgcanon v hv t).symm
  rw [hfg]
  exact hc

/-- Qualified canonical-CDF actual-law frontend with the SAME returned process and
selector. Global canonical positive/C1/common-bound is a sufficient source version;
nearby population C2, negative curvature, identification and convex Theta stay inputs.
CJN (2020), Theorem 1, display (9), p.2210; supplement Corollary MS, pp.14–17. -/
theorem exists_sourceGaussianEstimator (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (J : E → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hreg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (J v) ∧ ∀ t, 0 < deriv (J v) t ∧ deriv (J v) t ≤ B)
    (hagree : ∀ q : ℚ, ∀ᵐ v ∂Q, J v q = cdf (eta v) q)
    (hV2 : MemLp (id : E → E) 2 Q)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂(observedLaw Q eta k θ0)) (DM
      θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    (hpd : ∀ h : E, h ≠ 0 → D2M θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂(observedLaw Q eta k θ0) < ∫ z, msCritVec θ0 z
      ∂(observedLaw Q eta k θ0))
    {θhat : ∀ n, (Fin n → Bool × ℝ × E) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => (observedLaw Q eta k
      θ0)) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCritVec (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0)) :
    let Happ := -D2M θ0
    ∃ f : E → ℝ → ℝ, Measurable (Function.uncurry f) ∧
      (∀ v t, 0 ≤ f v t ∧ f v t ≤ B) ∧
      (∀ᵐ v ∂Q, ∀ t, f v t = deriv (cdf (eta v)) t) ∧
      (∀ᵐ v ∂Q, eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t))) ∧
      ∃ μ : Measure (Π n, weightedGlobalState (E := E) n), IsProbabilityMeasure μ ∧
        ∃ F : (Π n, weightedGlobalState (E := E) n) → C(E, ℝ),
          Measurable F ∧ (∀ x, F x 0 = 0) ∧
          F =ᵐ[μ] weightedGlobalGlue ∧ μ.map F = μ.map weightedGlobalGlue ∧
          IsCenteredGaussianProcess (fun s x ↦ F x s)
            (fun s t ↦ msCov (observedLaw Q eta k θ0) f θ0 s t) μ ∧
          (∀ (K : Set E), IsCompact K →
            Integrable (fun x ↦ (⨆ b : K, |F x b.1|) ^ 2) μ) ∧
          IsTightMeasureSet {μ.map F} ∧
          (∀ (m : ℕ) (c : Fin m → E), μ.map
            (fun x ↦ (WithLp.toLp 2 fun j ↦ F x (c j) : EuclideanSpace ℝ (Fin m))) =
              multivariateGaussian 0 (Matrix.of fun i j ↦
                msCov (observedLaw Q eta k θ0) f θ0 (c i) (c j))) ∧
          (∀ x, ∃ C : ℝ, 0 < C ∧ ∀ s : E, |F x s| ≤ C * (1 + ‖s‖)) ∧
          (∀ x, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
            ∀ s : E, R ≤ ‖s‖ → |F x s| ≤ ε * ‖s‖ ^ 2) ∧
          (∀ a : ℝ, 0 < a → (μ.map F).map (spatialProfileDilate a) =
            (μ.map F).map (amplitudeProfileDilate a)) ∧
          (∀ a : ℝ, 0 < a → (μ.map F).map (normalizedProfileDilate a) = μ.map F) ∧
          (∀ h : E, (μ.map F).map (anchoredProfileShift h) = μ.map F) ∧
          ∃ S : (Π n, weightedGlobalState (E := E) n) → E, Measurable S ∧
          (∀ᵐ x ∂μ, ∃! s : E, ∀ t : E,
            F x t - argmaxQuadratic Happ t ≤ F x s - argmaxQuadratic Happ s) ∧
          (∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
            F x t - argmaxQuadratic Happ t < F x (S x) - argmaxQuadratic Happ (S x)) ∧
          IsTightMeasureSet {μ.map S} ∧
          WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦
            observedLaw Q eta k θ0)
            (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (μ.map S) ∧
          (∀ (A : Type uIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
            (X : ℕ → A → Bool × ℝ × E) (_hXm : ∀ i, Measurable (X i))
            (_hInd : iIndepFun X ν) (_hXLaw : ∀ i, ν.map (X i) = (observedLaw Q eta k θ0)),
            WeakConv (fun _ : ℕ ↦ ν)
              (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0))
              atTop (μ.map S)) ∧
          ∃ (T : Set E) (ν : Measure (LInf (WeightedGaussian.skeletonFunctionClass T)))
            (hν : IsProbabilityMeasure ν),
            let _ := hν
            ∃ U : (LInf (WeightedGaussian.skeletonFunctionClass T) × ℝ) →
                C(Metric.closedBall (0 : E) 1, ℝ),
              Measurable U ∧ (∀ p, U p ⟨0, by simp⟩ = 0) ∧
              Integrable (fun p ↦ ‖U p‖ ^ 2) (ν.prod (gaussianReal 0 1)) ∧
              μ = weightedGlobalTrajectoryLaw (ν.prod (gaussianReal 0 1)) U ∧
              ∀ (r : ℝ) (hr : 0 < r),
                (μ.map F).map (globalProfileRestriction r) =
                  scaledGlobalBallLaw (ν.prod (gaussianReal 0 1)) U r hr ∧
                (∫ x, (⨆ b : Metric.closedBall (0 : E) r, |F x b.1|) ^ 2 ∂μ) =
                  r * ∫ p, ‖U p‖ ^ 2 ∂ν.prod (gaussianReal 0 1) := by
  let Happ : E →L[ℝ] E →L[ℝ] ℝ := -D2M θ0
  have hPD : ∀ s : E, s ≠ 0 → 0 < Happ s s := by
    intro s hs
    simpa only [Happ, neg_apply] using neg_pos.mpr (hpd s hs)
  obtain ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hI, S, hSm, hUnique, hStrict, hST, hunit⟩ :=
    GaussianArgmax.exists_sourceGaussianArgmax Q eta k θ0 J hB hreg hagree hV2 Happ hPD
  let _ := hμ
  have hd := hasMsCondDensity_observedLaw Q eta k θ0 hfm hden
  have hproj : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hmp : MeasurePreserving (fun z : Bool × ℝ × E ↦ z.2.2)
      (observedLaw Q eta k θ0) Q :=
    ⟨hproj, observedLaw_feature_map Q eta k θ0⟩
  have hx : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖)
      (observedLaw Q eta k θ0) :=
    hmp.integrable_comp_of_integrable (hV2.integrable one_le_two).norm
  have hfcQ := ae_continuous_selectedCanonicalDensity Q eta J hB hreg hagree hcanon
  have hfcMap : ∀ᵐ v ∂(observedLaw Q eta k θ0).map
      (fun z : Bool × ℝ × E ↦ z.2.2), ContinuousAt (f v) (-⟪v, θ0⟫) := by
    rw [observedLaw_feature_map]
    exact hfcQ.mono (fun v hv ↦ hv.continuousAt)
  have hfc := ae_of_ae_map hproj.aemeasurable hfcMap
  have hStrictD : ∀ᵐ x ∂μ, ∀ t : E, t ≠ S x →
      F x t + D2M θ0 t t / 2 < F x (S x) + D2M θ0 (S x) (S x) / 2 := by
    simpa only [argmaxQuadratic, Happ, neg_apply, neg_div, sub_neg_eq_add] using hStrict
  have hWeak := weakConv_msVecEstimator_argmax (observedLaw Q eta k θ0) hd hfm
    (fun v t ↦ (hfB v t).1) (fun v t ↦ (hfB v t).2) hx hΘ hΘc hη hint
    hfc hDM hD2M hD2c hpd huniq
    (fun s ↦ (continuous_eval_const s).measurable.comp hFm)
    (fun x ↦ (F x).continuous) hG hSm hStrictD hθhatΘ hnear
  have hAny (A : Type uIid) [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
      (X : ℕ → A → Bool × ℝ × E) (hXm : ∀ i, Measurable (X i))
      (hInd : iIndepFun X ν) (hXLaw : ∀ i, ν.map (X i) = (observedLaw Q eta k θ0)) :
      WeakConv (fun _ : ℕ ↦ ν)
        (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n (fun i ↦ X i x) - θ0)) atTop (μ.map S) :=
    weakConv_iid_prefix ν (observedLaw Q eta k θ0) X hXm hInd hXLaw
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) hWeak
  exact ⟨f, hfm, hfB, hcanon, hden, μ, hμ, F, hFm, hF0, he, hLaw,
    hG, hM, hT, hFD, hAff, hSub, hA, hN, hI, S, hSm, hUnique, hStrict, hST,
    hWeak, hAny, hunit⟩


end EmpiricalProcess.CubeRoot.GaussianEstimator
