/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootPopulationC2BootstrapNonnegativeCDF

/-!
# Boundary values of printed density representatives

Cattaneo, Jansson and Nagasawa (2020), Theorem 1, main p. 2210, and
supplement Condition MS and Corollary MS, pp. 14-18. The printed covariance
kernel and boundary operator evaluate an index density and an error density
on the boundary graph. A density is a Radon-Nikodym class, so its boundary
value is not determined by the law alone. If the chosen representative is
continuous at the evaluated boundary point, it equals the canonical
derivative of the actual C1 CDF there. Continuity at that single point
suffices (with nonnegativity there for real-valued representatives); no global
continuity, finiteness or normalization is assumed.
The printed boundary operator then equals the canonical source operator and
the printed covariance equals the canonical covariance on the same law. A
representative changed only at the boundary point shows that the pointwise
identification needs this continuity qualification. No process or selector is constructed.
-/

namespace EmpiricalProcess.CubeRoot.BoundaryAlignment

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open MSPrimitive MSPopulation
open scoped ENNReal RealInnerProductSpace

/-- An AE-measurable Radon-Nikodym representative of a probability law with
a C1 CDF agrees with the canonical derivative at every point where the
representative is continuous. Its finiteness there is a consequence.
CJN (2020), supplement Condition MS(ii), p. 14. -/
theorem rnDensity_eq_ofReal_deriv_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hJ : ContDiff ℝ 1 (cdf μ)) {r : ℝ → ℝ≥0∞} (hr : AEMeasurable r volume)
    (hμ : μ = volume.withDensity r) {b : ℝ} (hc : ContinuousAt r b) :
    r b = ENNReal.ofReal (deriv (cdf μ) b) := by
  set g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (deriv (cdf μ) t) with hg
  have hgc : Continuous g :=
    ENNReal.continuous_ofReal.comp (hJ.continuous_deriv le_rfl)
  have hae : r =ᵐ[volume] g := by
    rw [← withDensity_eq_iff_of_sigmaFinite hr hgc.measurable.aemeasurable, ← hμ]
    exact measure_eq_withDensity_deriv_cdf hJ
  by_contra hne
  have hev : ∀ᶠ t in 𝓝 b, r t ≠ g t :=
    (hc.ne_iff_eventually_ne hgc.continuousAt).mp hne
  have hpos : 0 < volume {t | r t ≠ g t} := Measure.measure_pos_of_mem_nhds volume hev
  exact hpos.ne' (ae_iff.mp hae)

/-- Real form: only nonnegativity at the evaluated point is needed to pass
from the extended-real identity to the real one. -/
theorem density_eq_deriv_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hJ : ContDiff ℝ 1 (cdf μ)) {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) {b : ℝ}
    (hc : ContinuousAt f b) (h0 : 0 ≤ f b) :
    f b = deriv (cdf μ) b := by
  have h := rnDensity_eq_ofReal_deriv_cdf hJ
    (ENNReal.measurable_ofReal.comp_aemeasurable hf) hμ
    (ENNReal.continuous_ofReal.continuousAt.comp hc)
  exact (ENNReal.ofReal_eq_ofReal_iff h0 (monotone_cdf μ).deriv_nonneg).mp h

/-- A density of the error law whose CDF is the selected smooth surface at
index `c`, continuous at zero, equals the partial derivative of that surface
at `(0, c)`. CJN (2020), supplement Condition MS(i), p. 14. -/
theorem errorDensity_eq_fderiv {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) {c : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ u, cdf ν u = G (u, c))
    {e : ℝ → ℝ} (he : AEMeasurable e volume)
    (hνe : ν = volume.withDensity (fun u ↦ ENNReal.ofReal (e u)))
    (hc : ContinuousAt e 0) (h0 : 0 ≤ e 0) :
    e 0 = fderiv ℝ G (0, c) (1, 0) := by
  have hcdf : cdf ν = fun u ↦ G (u, c) := funext hν
  have hline : ContDiff ℝ 1 (fun u : ℝ ↦ ((u, c) : ℝ × ℝ)) :=
    contDiff_id.prodMk contDiff_const
  have hJ : ContDiff ℝ 1 (cdf ν) := by rw [hcdf]; exact hG.comp hline
  rw [density_eq_deriv_cdf hJ he hνe hc h0, hcdf]
  have hl : HasDerivAt (fun u : ℝ ↦ ((u, c) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 c)
  have hd := ((hG.differentiable one_ne_zero) (0, c)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  exact hd.deriv

/-- Continuity at the boundary cannot be dropped: whenever the canonical
density is positive at `b`, changing it at `b` alone gives a measurable
representative of the same law with a different boundary value. -/
theorem exists_rnDensity_ne_at_boundary {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hJ : ContDiff ℝ 1 (cdf μ)) {b : ℝ} (hb : 0 < deriv (cdf μ) b) :
    ∃ r : ℝ → ℝ≥0∞, Measurable r ∧ μ = volume.withDensity r ∧
      r b ≠ ENNReal.ofReal (deriv (cdf μ) b) := by
  set g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (deriv (cdf μ) t) with hg
  have hgm : Measurable g :=
    (ENNReal.continuous_ofReal.comp (hJ.continuous_deriv le_rfl)).measurable
  refine ⟨fun t ↦ if t = b then 2 * g b else g t,
    Measurable.ite (measurableSet_singleton b) measurable_const hgm, ?_, ?_⟩
  · have hae : (fun t ↦ if t = b then 2 * g b else g t) =ᵐ[volume] g := by
      have hs : volume ({b} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with t ht
      exact ite_eq_right (by simpa using ht)
    rw [withDensity_congr_ae hae]
    exact measure_eq_withDensity_deriv_cdf hJ
  · simp only [ite_true]
    have h0 : g b ≠ 0 := by simpa [hg] using hb
    have htop : g b ≠ ∞ := ENNReal.ofReal_ne_top
    intro h
    have : (2 : ℝ≥0∞) * g b = 1 * g b := by rw [one_mul]; exact h
    have h2 := (ENNReal.mul_left_inj h0 htop).mp this
    norm_num at h2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Corollary MS covariance kernel evaluates the index density only on the
boundary graph, so feature-almost-sure boundary agreement determines it on
the SAME observed law. CJN (2020), supplement p. 15. -/
theorem msCov_eq_of_boundary (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (θ0 : E) (f g : E → ℝ → ℝ)
    (hb : ∀ᵐ v ∂Q, f v (-⟪v, θ0⟫) = g v (-⟪v, θ0⟫)) (s t : E) :
    msCov (observedLaw Q eta k θ0) f θ0 s t =
      msCov (observedLaw Q eta k θ0) g θ0 s t := by
  have hproj : Measurable (fun z : Bool × ℝ × E ↦ z.2.2) :=
    measurable_snd.comp measurable_snd
  have hmap : ∀ᵐ v ∂(observedLaw Q eta k θ0).map (fun z : Bool × ℝ × E ↦ z.2.2),
      f v (-⟪v, θ0⟫) = g v (-⟪v, θ0⟫) := by
    rw [observedLaw_feature_map]
    exact hb
  have hdata := ae_of_ae_map hproj.aemeasurable hmap
  apply integral_congr_ae
  filter_upwards [hdata] with z hz
  rw [hz]

omit [BorelSpace E] in
/-- Printed index-density representatives continuous at the boundary agree
there with the canonical derivative, on one full feature event. -/
theorem indexDensity_boundary_eq (Q : Measure E) (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (θ0 : E) (f : E → ℝ → ℝ)
    (hIdx : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧ AEMeasurable (f v) volume ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t)) ∧
      ContinuousAt (f v) (-⟪v, θ0⟫) ∧ 0 ≤ f v (-⟪v, θ0⟫)) :
    ∀ᵐ v ∂Q, f v (-⟪v, θ0⟫) = deriv (cdf (eta v)) (-⟪v, θ0⟫) := by
  filter_upwards [hIdx] with v ⟨hJ, hm, hrep, hc, h0⟩
  exact density_eq_deriv_cdf hJ hm hrep hc h0

omit [BorelSpace E] in
/-- The printed boundary operator built from index and error density
representatives continuous at the boundary equals the canonical source
operator. The error representative must be a density of the slice whose CDF
is the selected surface at the boundary index. CJN (2020), supplement
Condition MS(iv) and Corollary MS, pp. 14-15. -/
theorem populationCurvature_eq_source_of_boundary (Q : Measure E)
    (eta : Kernel E ℝ) [IsMarkovKernel eta] (F : E → ℝ × ℝ → ℝ) (θ0 : E)
    (f e : E → ℝ → ℝ)
    (hIdx : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧ AEMeasurable (f v) volume ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (f v t)) ∧
      ContinuousAt (f v) (-⟪v, θ0⟫) ∧ 0 ≤ f v (-⟪v, θ0⟫))
    (hErr : ∀ᵐ v ∂Q, ContDiff ℝ 1 (F v) ∧ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ u, cdf ν u = F v (u, -⟪v, θ0⟫)) ∧ AEMeasurable (e v) volume ∧
      ν = volume.withDensity (fun u ↦ ENNReal.ofReal (e v u)) ∧
      ContinuousAt (e v) 0 ∧ 0 ≤ e v 0) :
    populationCurvature Q f (fun v ↦ 2 * e v 0) θ0 = sourceCurvature Q eta F θ0 := by
  unfold populationCurvature sourceCurvature indexHess
  congr 1
  apply integral_congr_ae
  filter_upwards [indexDensity_boundary_eq Q eta θ0 f hIdx, hErr] with v hf hv
  obtain ⟨hG, ν, hνp, hν, hm, hrep, hc, h0⟩ := hv
  have he := errorDensity_eq_fderiv hG hν hm hrep hc h0
  simp only [hf, he]

open PopulationC2BootstrapNonnegativeCDF in
variable [FiniteDimensional ℝ E] in
/-- The nonnegative-canonical-density sampling and bootstrap limits, stated
with the PRINTED representatives: the covariance uses the printed index
density and positive definiteness, the strict argmax and the Hn consistency
use the printed boundary operator. Boundary continuity of the chosen
representatives replaces the canonical-version hypothesis; the error
representative additionally requires the boundary slice of the source surface
to be the CDF of a probability law with that density. The GIVEN process
and selector are used; none is constructed. CJN (2020), main p. 2210 and
supplement pp. 14-18. -/
theorem printedBoundary_provided_bootstrap
    (Q : Measure E) [IsProbabilityMeasure Q]
    (eta : Kernel E ℝ) [IsMarkovKernel eta]
    (k : Kernel (E × ℝ) ℝ) [IsMarkovKernel k]
    (Fsource : E → ℝ × ℝ → ℝ) (θ0 : E) {B Cu Ct η : ℝ}
    (hB : 0 ≤ B) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct) (hη : 0 < η)
    (hIndex : ∀ᵐ v ∂Q, ContDiff ℝ 1 (cdf (eta v)) ∧
      ∀ t, deriv (cdf (eta v)) t ≤ B)
    (hRN : ∀ᵐ v ∂Q, ∃ r : ℝ → ℝ≥0∞, AEMeasurable r volume ∧
      eta v = volume.withDensity r ∧ ∀ᵐ t ∂volume, r t ≠ 0)
    (hReg : ∀ᵐ v ∂Q, ContDiff ℝ 1 (Fsource v) ∧ ∀ p : ℝ × ℝ,
      |fderiv ℝ (Fsource v) p (1, 0)| ≤ Cu ∧
        |fderiv ℝ (Fsource v) p (0, 1)| ≤ Ct)
    (hAgree : ∀ q : ℚ, ∀ᵐ p ∂(Q ⊗ₘ eta), Fsource p.1 (q, p.2) = cdf (k p) q)
    (hmed : ∀ᵐ p ∂(Q ⊗ₘ eta), (1 / 2 : ℝ≥0∞) ≤ k p (Iic 0) ∧
      (1 / 2 : ℝ≥0∞) ≤ k p (Ici 0))
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q)
    (fms ems : E → ℝ → ℝ)
    (hIdx : ∀ᵐ v ∂Q, AEMeasurable (fms v) volume ∧
      eta v = volume.withDensity (fun t ↦ ENNReal.ofReal (fms v t)) ∧
      ContinuousAt (fms v) (-⟪v, θ0⟫) ∧ 0 ≤ fms v (-⟪v, θ0⟫))
    (hErr : ∀ᵐ v ∂Q, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ u, cdf ν u = Fsource v (u, -⟪v, θ0⟫)) ∧ AEMeasurable (ems v) volume ∧
      ν = volume.withDensity (fun u ↦ ENNReal.ofReal (ems v u)) ∧
      ContinuousAt (ems v) 0 ∧ 0 ≤ ems v 0)
    (hPD : ∀ s : E, s ≠ 0 → 0 < populationCurvature Q fms (fun v ↦ 2 * ems v 0) θ0 s s)
    {Θ : Set E} (hΘ : IsCompact Θ) (hint : ball θ0 η ⊆ Θ)
    (hC2 : ContDiffOn ℝ 2
      (fun θ : E ↦ ∫ z, msCritVec θ z ∂observedLaw Q eta k θ0) (ball θ0 η))
    {ΩG : Type*} [MeasurableSpace ΩG] (μG : Measure ΩG) [IsProbabilityMeasure μG]
    (F : ΩG → C(E, ℝ)) (hFm : Measurable F)
    (hGP : IsCenteredGaussianProcess (fun s ω ↦ F ω s)
      (msCov (observedLaw Q eta k θ0) fms θ0) μG)
    (S : ΩG → E) (hSm : Measurable S)
    (hStrict : ∀ᵐ ω ∂μG, ∀ s : E, s ≠ S ω →
      F ω s - populationCurvature Q fms (fun v ↦ 2 * ems v 0) θ0 s s / 2 <
        F ω (S ω) - populationCurvature Q fms (fun v ↦ 2 * ems v 0) θ0 (S ω) (S ω) / 2)
    (hat : ∀ n, (Fin n → Bool × ℝ × E) → E)
    (hhatm : ∀ n, Measurable (hat n)) (hhatΘ : ∀ n x, hat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0) {x | ∃ θ ∈ Θ,
        (n : ℝ)⁻¹ * ∑ i, msCritVec (hat n x) (x i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
            (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)}) atTop (𝓝 0))
    (Hn : ∀ n, (Fin n → Bool × ℝ × E) → E →L[ℝ] E →L[ℝ] ℝ)
    (hHnm : ∀ n, Measurable (Hn n))
    (hHn : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0)
        {x | ε < ‖Hn n x - populationCurvature Q fms (fun v ↦ 2 * ems v 0) θ0‖}) atTop (𝓝 0))
    (boot : ∀ n, (Fin n → Bool × ℝ × E) → (Fin n → Fin n) → E)
    (hbootm : ∀ n, Measurable (Function.uncurry (boot n)))
    (hbootΘ : ∀ n x w, boot n x w ∈ Θ)
    (hnearB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0).prod (efronMeasure n))
      {p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1)
          (boot n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ ↦ msCritVec θ z) (fun j ↦ p.1 (p.2 j)))
          (sampleMean (fun z θ ↦ msCritVec θ z) p.1) (hat n p.1) (Hn n p.1) θ})
      atTop (𝓝 0))
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (X : ℕ → A → Bool × ℝ × E) (hXm : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) =
      Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0) :
    WeakConv (fun n ↦ Measure.pi fun _ : Fin n ↦ observedLaw Q eta k θ0)
      (fun n x ↦ (n : ℝ) ^ (1 / 3 : ℝ) • (hat n x - θ0)) atTop (μG.map S) ∧
      CondWeakConvOuterProb μ
        (fun n ω ↦ (efronMeasure n).map (fun w ↦ (n : ℝ) ^ (1 / 3 : ℝ) •
          (boot n (fun i ↦ X i ω) w - hat n (fun i ↦ X i ω)))) atTop (μG.map S) := by
  have hHms : populationCurvature Q fms (fun v ↦ 2 * ems v 0) θ0 =
      sourceCurvature Q eta Fsource θ0 := by
    apply populationCurvature_eq_source_of_boundary Q eta Fsource θ0 fms ems
    · filter_upwards [hIndex, hIdx] with v hv hw
      exact ⟨hv.1, hw⟩
    · filter_upwards [hReg, hErr] with v hv hw
      exact ⟨hv.1, hw⟩
  have hbd := indexDensity_boundary_eq Q eta θ0 fms (by
    filter_upwards [hIndex, hIdx] with v hv hw
    exact ⟨hv.1, hw⟩)
  rw [hHms] at hPD hStrict hHn
  refine sourceNonnegativePopulationC2_provided_bootstrap Q eta k Fsource θ0 hB hCu hCt hη
    hIndex hRN hReg hAgree hmed hQ2 hPD hΘ hint hC2 μG
    (fun v t ↦ deriv (cdf (eta v)) t) (ae_of_all _ fun _ _ ↦ rfl) F hFm ?_ S hSm hStrict
    hat hhatm hhatΘ hnear Hn hHnm hHn boot hbootm hbootΘ hnearB μ X hXm hlawn
  exact ⟨hGP.isGaussianProcess, hGP.integral_eq_zero, fun s t ↦
    (hGP.covariance_eq s t).trans
      (msCov_eq_of_boundary Q eta k θ0 fms _ hbd s t)⟩

end EmpiricalProcess.CubeRoot.BoundaryAlignment
