/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-!
# Gaussianity of the limit in Theorem 3.9.1

van der Vaart and Wellner (2023), Theorem 3.9.1 (p. 514): the independence empirical process
`ℤₙ = √n(ℍₙ − ℙₙ × ℚₙ)` converges in `ℓ^∞(𝓕 × 𝓖)` to a tight Gaussian process
`ℤ = 𝔾_H((f − Pf) × (g − Qg))`. `weakConv_indepProc_of_isDonskerL2`
(`EmpiricalProcess.Donsker.Unions`) identifies the limit as the image of the limit of `𝔾ₙ` on
the centered product class; this file proves that this image is Gaussian: its finite-dimensional
marginals are centered normal with covariances
`cov_H((f − Pf)(g − Qg), (f' − Pf')(g' − Qg'))`.

## Main declarations

* `map_coordVec_eq_multivariateGaussian_cov_of_weakConv`: every weak limit of `𝔾ₙ` in `ℓ^∞(𝓕)`, for
  measurable members in `L₂(P)`, has the Brownian-bridge marginals `N(0, (cov_P(fⱼ, fₗ)))`
  (multivariate central limit theorem and uniqueness of weak limits), with the covariance
  `cov_P` (`map_coordVec_eq_multivariateGaussian_of_weakConv_empProcLInfOf` in
  `EmpiricalProcess.Bootstrap.DonskerFiniteEnvelope` has the `empiricalCovMatrix` form).
* `map_coordVec_map_lInfPrecomp_centeredProdIndex`: the marginals of the limit of Theorem 3.9.1.
* `weakConv_indepProc_of_isDonskerL2_gaussian`: **Theorem 3.9.1** with the Gaussian limit, under
  the hypotheses of `weakConv_indepProc_of_isDonskerL2`.

## Conventions

A law on `ℓ^∞(T)` is Gaussian in the sense of its finite-dimensional marginals
(`coordVec`), as in `IsPreGaussian`; the limit is tight, hence determined by them.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

section General

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The weak limit of the empirical process has the Brownian-bridge marginals** (vdV&W (2023),
§2.1.2, p. 138): if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` for a class of measurable functions in `L₂(P)`, then
`(z(f₁), …, z(f_k))` under `ν` is `N(0, (cov_P(fⱼ, fₗ))ⱼₗ)`. -/
theorem map_coordVec_eq_multivariateGaussian_cov_of_weakConv {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {k : ℕ} (φ : Fin k → 𝓕) :
    ν.map (coordVec φ) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[(φ j : 𝒳 → ℝ), (φ l : 𝒳 → ℝ); P]) := by
  rw [(hw.map (continuous_coordVec φ)).unique (weakConv_coordVec_empProcLInfOf hB hFm hf2 φ)]
  congr 1
  ext j l
  simp only [empiricalCovMatrix, Matrix.of_apply]
  have := covariance_map (μ := canonLaw P) (Z := canonSample 0)
    (hFm _ (φ j).2).aestronglyMeasurable (hFm _ (φ l).2).aestronglyMeasurable
    (measurable_canonSample 0).aemeasurable
  rw [map_canonSample] at this
  exact this.symm

end General

section Independence

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {H : Measure (𝒳 × 𝒴)}
  [IsProbabilityMeasure H] {𝓕 : Set (𝒳 → ℝ)} {𝓖 : Set (𝒴 → ℝ)}

/-- `(f − Pf)(g − Qg) ∈ L₂(H)` when `f × g`, `f ∘ π₁`, `g ∘ π₂ ∈ L₂(H)`. -/
theorem memLp_centeredProd {f : 𝒳 → ℝ} {g : 𝒴 → ℝ}
    (hfg : MemLp (fun z : 𝒳 × 𝒴 => f z.1 * g z.2) 2 H) (hf : MemLp (fun z : 𝒳 × 𝒴 => f z.1) 2 H)
    (hg : MemLp (fun z : 𝒳 × 𝒴 => g z.2) 2 H) : MemLp (centeredProd H f g) 2 H := by
  set a := ∫ w, f w.1 ∂H
  set b := ∫ w, g w.2 ∂H
  have heq : centeredProd H f g = fun z : 𝒳 × 𝒴 =>
      f z.1 * g z.2 - b * f z.1 - a * g z.2 + a * b := by
    funext z
    simp only [centeredProd, a, b]
    ring
  rw [heq]
  exact ((hfg.sub (hf.const_mul b)).sub (hg.const_mul a)).add (memLp_const (a * b))

/-- **The marginals of the limit in Theorem 3.9.1** (vdV&W (2023), p. 514): if `𝔾ₙ ⇝ ν` on the
centered product class (measurable members in `L₂(H)`), the image `ℤ` of `ν` in `ℓ^∞(𝓕 × 𝓖)` has
`(ℤ(f₁, g₁), …, ℤ(f_k, g_k)) ~ N(0, (cov_H((fⱼ − Pfⱼ)(gⱼ − Qgⱼ), (fₗ − Pfₗ)(gₗ − Qgₗ)))ⱼₗ)`. -/
theorem map_coordVec_map_lInfPrecomp_centeredProdIndex
    (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    {ν : Measure (LInf (centeredProdClass H 𝓕 𝓖))} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw H)
      (fun n ω => empProcLInfOf H hBC (fun i : Fin n => canonSample i ω)) atTop ν)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hGm : ∀ g ∈ 𝓖, Measurable g)
    (hC2 : ∀ u ∈ centeredProdClass H 𝓕 𝓖, MemLp u 2 H) {k : ℕ} (ψ : Fin k → 𝓕 × 𝓖) :
    (ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))).map (coordVec ψ) =
      multivariateGaussian 0 (Matrix.of fun j l =>
        cov[centeredProd H (ψ j).1 (ψ j).2, centeredProd H (ψ l).1 (ψ l).2; H]) := by
  have hCm : ∀ u ∈ centeredProdClass H 𝓕 𝓖, Measurable u := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact (((hFm f hf).comp measurable_fst).sub_const _).mul
      (((hGm g hg).comp measurable_snd).sub_const _)
  rw [Measure.map_map (continuous_coordVec ψ).measurable
    (lipschitzWith_lInfPrecomp _).continuous.measurable]
  exact map_coordVec_eq_multivariateGaussian_cov_of_weakConv hBC hw hCm hC2
    (centeredProdIndex H 𝓕 𝓖 ∘ ψ)

/-- **Theorem 3.9.1** (vdV&W (2023), p. 514), with the Gaussian limit: under the hypotheses of
`weakConv_indepProc_of_isDonskerL2`, `ℤₙ ⇝ ℤ` in `ℓ^∞(𝓕 × 𝓖)` for a tight law whose
finite-dimensional marginals are centered normal with covariances
`cov_H((f − Pf)(g − Qg), (f' − Pf')(g' − Qg'))`, i.e. `ℤ = 𝔾_H((f − Pf) × (g − Qg))` is a tight
Gaussian process. -/
theorem weakConv_indepProc_of_isDonskerL2_gaussian [Nonempty (indepUnionClass 𝓕 𝓖)]
    (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hGm : ∀ g ∈ 𝓖, Measurable g) (hT : IsDonskerL2 H (tensorClass 𝓕 𝓖))
    (hA : IsDonskerL2 H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonskerL2 H (liftSndClass (𝒳 := 𝒳) 𝓖)) {E : 𝒳 × 𝒴 → ℝ} (hEi : Integrable E H)
    (hE : ∀ u ∈ indepUnionClass 𝓕 𝓖, ∀ z, |u z| ≤ E z)
    (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) :
    ∃ μ : Measure (LInf (𝓕 × 𝓖)), IsProbabilityMeasure μ ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 × 𝓖)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ μ K) ∧
      WeakConv (fun _ : ℕ => canonLaw H)
        (fun n ω => indepProc hBC hBA hBB (fun i : Fin n => canonSample i ω)) atTop μ ∧
      ∀ k (ψ : Fin k → 𝓕 × 𝓖), μ.map (coordVec ψ) =
        multivariateGaussian 0 (Matrix.of fun j l =>
          cov[centeredProd H (ψ j).1 (ψ j).2, centeredProd H (ψ l).1 (ψ l).2; H]) := by
  obtain ⟨ν, hν, -, hw, htight, hwZ⟩ :=
    weakConv_indepProc_of_isDonskerL2 hFm hGm hT hA hB hEi hE hBC hBA hBB
  have hC2 : ∀ u ∈ centeredProdClass H 𝓕 𝓖, MemLp u 2 H := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact memLp_centeredProd (hT.1 _ (mem_image2_of_mem hf hg))
      (hA.1 _ (mem_image_of_mem _ hf)) (hB.1 _ (mem_image_of_mem _ hg))
  have hμ : IsProbabilityMeasure (ν.map (lInfPrecomp (centeredProdIndex H 𝓕 𝓖))) :=
    (Measure.isProbabilityMeasure_map_iff
      (lipschitzWith_lInfPrecomp _).continuous.measurable.aemeasurable).2 inferInstance
  exact ⟨_, hμ, htight, hwZ, fun k ψ =>
    map_coordVec_map_lInfPrecomp_centeredProdIndex hBC hw hFm hGm hC2 ψ⟩

end Independence

end EmpiricalProcess
