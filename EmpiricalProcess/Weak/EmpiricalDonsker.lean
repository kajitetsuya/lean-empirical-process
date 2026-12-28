/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.EmpiricalLInf
import EmpiricalProcess.Weak.TightMarginal

/-!
# Donsker theorems: weak convergence of the empirical process in `ℓ^∞(𝓕)`

Combining the hypotheses of Theorem 1.5.4 verified in `Weak.EmpiricalLInf` with Theorem 1.5.4
(`exists_weakConv_of_asymptoticallyTight`): for an i.i.d. sequence with law `P`, the empirical
process `𝔾ₙ = √n(ℙₙ − P)`, as a map into `ℓ^∞(𝓕)`, converges weakly (in the sense of Definition
1.3.3, with outer expectations) to a tight Borel probability measure on `ℓ^∞(𝓕)` whose
finite-dimensional marginals are the centered normal laws with covariances
`cov(f(X₀), g(X₀)) = P(fg) − Pf Pg`, that is, to the law of a tight `P`-Brownian bridge (the
coordinate process under the limit measure). The class is assumed nonempty. In the bracketing
version a square-integrable envelope is supplied explicitly; one always exists under the
bracketing condition (`exists_envelope_of_l2BracketingIntegral_ne_top`).

* `exists_weakConv_empProcLInf`: under an integrable envelope, members in `L₂(P)`, finite
  `L₂(P)`-nets and `L₂`-form asymptotic equicontinuity;
* `exists_weakConv_empProcLInf_of_vc`: VC-subgraph classes with a square-integrable envelope
  under pointwise separability (Theorems 2.5.2 and 2.6.8 of van der Vaart and Wellner 2023,
  pp. 192 and 207, with a measurable square-integrable envelope);
* `exists_weakConv_empProcLInf_of_l2Bracketing`: classes with a finite `L₂(P)` bracketing
  integral (Theorem 2.5.6, p. 194).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The values of `𝔾ₙ` at finitely many members are a measurable random vector. -/
theorem measurable_coordVec_empProcLInf (hX : ∀ i, Measurable (X i)) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (φ : Fin k → 𝓕) (n : ℕ) :
    Measurable fun ω => coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => ?_)
  simp only [empProcLInf_apply, empProc]
  exact (Finset.measurable_sum _ fun (i : Fin n) _ =>
    ((hFm _ (φ j).2).comp (hX (i : ℕ))).sub_const _).const_mul _

/-- **Weak convergence of the empirical process in `ℓ^∞(𝓕)`** (Theorem 1.5.4 with the hypotheses
of `asymptoticallyTight_empProcLInf`): the limit is a tight Borel probability measure on
`ℓ^∞(𝓕)` with centered normal marginals of covariance `cov(f(X₀), g(X₀))`. -/
theorem exists_weakConv_empProcLInf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν =
          ∫ v, g v ∂(multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) := by
  refine exists_weakConv_of_asymptoticallyTight (Ω := fun _ : ℕ => Ω) (μ := fun _ => μ)
    (T := 𝓕) (X := fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω))
    (fun k φ => multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (asymptoticallyTight_empProcLInf hX hind hid hFm hGi hG hf2 hnet haec) fun k φ => ?_
  have h := tendstoInDistribution_empProcLInf_marginal hX hind hid hFm hGi hG hf2 φ
  have hw := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => μ)
    (fun n => measurable_coordVec_empProcLInf hX hFm hGi hG φ n) measurable_id).2 h
  rwa [Measure.map_id] at hw

/-- **Donsker theorem for VC-subgraph classes** (Theorems 2.5.2 and 2.6.8, square-integrable
envelope, pointwise separability): `𝔾ₙ` converges weakly in `ℓ^∞(𝓕)` to a tight Borel
probability measure with centered normal marginals of covariance `cov(f(X₀), g(X₀))`. -/
theorem exists_weakConv_empProcLInf_of_vc (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 (μ.map (X 0)))
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable (μ.map (X 0)) 𝓕 𝓖) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => empProcLInf (μ.map (X 0)) (hF2.integrable one_le_two) hF
          (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν =
          ∫ v, g v ∂(multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) :=
  exists_weakConv_empProcLInf hX hind hid h𝓕m (hF2.integrable one_le_two) hF
    (fun f hf => (memLp_comp_of_envelope (hX 0) hF2 (h𝓕m f hf) (hF f hf)).1)
    (fun _ hε => exists_finite_net_of_vc hVC h𝓕m hFm hF hF2 hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_vc μ X hX hind hid hVC h𝓕m hFm hF hF2
      hsep hx hη)

/-- **Donsker theorem for classes with a finite `L₂(P)` bracketing integral** (Theorem 2.5.6):
`𝔾ₙ` converges weakly in `ℓ^∞(𝓕)` to a tight Borel probability measure with centered normal
marginals of covariance `cov(f(X₀), g(X₀))`, for any square-integrable envelope `G` (one exists,
`exists_envelope_of_l2BracketingIntegral_ne_top`). -/
theorem exists_weakConv_empProcLInf_of_l2Bracketing (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => empProcLInf (μ.map (X 0)) (hG2.integrable one_le_two) hG
          (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν =
          ∫ v, g v ∂(multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) :=
  exists_weakConv_empProcLInf hX hind hid h𝓕m (hG2.integrable one_le_two) hG
    (fun f hf => (memLp_comp_of_envelope (hX 0) hG2 (h𝓕m f hf) (hG f hf)).1)
    (fun _ hε => exists_finite_net_of_l2BracketingIntegral_ne_top h𝓕m hJ hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hind hid h𝓕m
      hJ hx hη)

end EmpiricalProcess
