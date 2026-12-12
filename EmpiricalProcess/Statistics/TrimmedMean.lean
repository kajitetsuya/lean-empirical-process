/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TrimmingMap
import EmpiricalProcess.Statistics.CompositionMap
import EmpiricalProcess.Statistics.DeltaMethod
import EmpiricalProcess.Literature.WeightedEmpiricalDF
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# The multivariate trimmed mean (van der Vaart and Wellner (2023), §3.10.5.6)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.6, p. 543 (after Example 3.10.35): the multivariate trimmed mean
`T(P) = λ(K_P)⁻¹ ∫_{K_P} x dλ(x)`, its polar form
`T(P) = ∫ ∫_0^{R_P(u)} r u J(u, r) dr du / ∫ ∫_0^{R_P(u)} J(u, r) dr du`, the claim that
`R_P ↦ T(P)` is Hadamard differentiable, and, by the chain rule (Lemma 3.10.3) with
Lemma 3.10.34, Hadamard differentiability of `P ↦ T(P)`.

## Setting and ambient space

Notation as in `Statistics/TrimmingMap.lean`: `E` a finite-dimensional real inner product space
of dimension `d ≥ 1`, `ℋ` the closed half-spaces indexed by `S^{d−1} × ℝ`, `K_P` the trimmed
region, `R_P` its radius function, `φ = trimMap α : 𝓜 ⊂ ℓ^∞(ℋ) → ℓ^∞(S^{d−1})`. `λ` is any
additive Haar measure on `E` (the book: Lebesgue measure; `T` does not depend on the
normalization) and `σ = λ.toSphere` the induced surface measure on `S^{d−1}`, for which
`λ` corresponds to `σ ⊗ r^{d−1} dr` in polar coordinates.

`T(P)` depends on `P` only through `K_P`, hence only through `R_P`; no enlargement of the index
set `ℋ` is needed. Near `P` (where `0 ∈ K_Q`) the trimmed mean is the composition
`z ↦ Ψ(φ(z))` (`trimMeanFun`) of the trimming map with `Ψ : ℓ^∞(S^{d−1}) → E` (`trimMeanMap`),
`Ψ(R) = (∫ R^d/d dσ)⁻¹ ∫ R^{d+1}/(d+1) u dσ(u)`, whose derivative at `R` is
`Ψ'_R(h) = (∫ R^d/d dσ)⁻¹ ∫ h(u) R(u)^{d−1} (R(u)u − Ψ(R)) dσ(u)`.

## Main declarations

* Polar coordinates for star-shaped sets: `setIntegral_eq_integral_sphere_Ioc`.
* Definitions: `trimmedMean` (the book's `T(P)`), `trimmedMeanCdf` (`T` on `ℓ^∞(ℋ)`,
  `trimmedMeanCdf_halfSpaceCdf`), `trimMeanNum`, `trimMeanDen`, `trimMeanMap`
  (`Ψ`), `trimMeanFun` (`Ψ ∘ φ`), `trimMeanWeight`, `trimMeanDeriv` (`Ψ'_R`).
* The polar form (the display after "we write the trimmed mean in the form", the fourth
  display of p. 543): `trimMeanDen_trimMap` (`λ(K_P) = ∫ R_P^d/d dσ`),
  `trimMeanNum_trimMap`, `trimMeanFun_halfSpaceCdf` (`Ψ(R_P) = T(P)` when `0 ∈ K_P`).
* Differentiability of `R ↦ T`: `hasFDerivWithinAt_trimMeanMap` (Fréchet, within the measurable
  elements of `ℓ^∞(S^{d−1})`), with `trimMeanDeriv_apply`.
* `P ↦ T(P)`: `hadamardDiff_trimmedMeanCdf` (tangentially to `trimTangent`, derivative
  `T'_P = Ψ'_{R_P} ∘ φ'_P`), the derivative formula on the tangent set
  `TrimmingHyp.trimMeanDeriv_trimDeriv_apply`, and the delta method for `T(ℙ_n)`,
  `weakConv_trimmedMean`. They follow from the same statements for `Ψ ∘ φ`
  (`hadamardDiff_trimMeanFun`, through Lemma 3.10.3, and `weakConv_trimMeanFun`), since
  `T = Ψ ∘ φ` near `P` (`HadamardDiff.congr_nhds`); `TrimmingHyp.trimMeanDen_pos`.
* Tools: `linfIntegral`, `linfIntegralCLM` (with `linfIntegralCLM_apply`,
  `hasFDerivWithinAt_linfIntegral`; measurability through the library's
  `boundedMeasurableSubmodule`), `HasFDerivWithinAt.congr_boundedMeasurable`,
  `hasFDerivAt_compMapLInf`, `measurable_trimRadius` (radius functions are upper
  semicontinuous), `trimMap_mem_boundedMeasurable`, `isCompact_trimRegion`.
* Non-vacuity: the uniform law on `[−1/2, 1/2]` with `α = 1/4` (`trimExample_hyp`), where
  `T(P) = 0` (`trimMeanExample_value`), for the polar identity and the main theorems for `Ψ ∘ φ`;
  there `σ` is the counting measure on `S⁰` (`trimExample_toSphere`) and
  `T'_P(h) = (h(−1, 1/4) − h(1, 1/4))/2` (`trimExample_trimMeanDeriv`).

## Deviations

* The book's polar form uses a Jacobian `J(u, r)` with `S^{d−1}` identified with an interval;
  here the surface measure `σ` with density `r^{d−1}` (Mathlib's
  `measurePreserving_homeomorphUnitSphereProd`), which is that change of variables. In the
  book's display for `d = 2`, the numerator `∫ R_P(u)³/3 du` lacks the factor `u` (the
  numerator is a vector); the general formula, with `ru`, is the one formalized.
* Added hypothesis for the polar identity: `0 ∈ K_P` (the polar form describes the set
  star-shaped about `0` with radial function `R_P`; if `0 ∉ K_P` then `R_P ≡ 0`). It holds under
  `TrimmingHyp`, and for every `Q` in a neighbourhood of `P` in `ℓ^∞(ℋ)`
  (`TrimmingHyp.exists_gap`), so the results for `T` itself need no extra hypothesis.
* "`R_P ↦ T(P)` is Hadamard differentiable": `Ψ` is defined by Bochner integrals, which vanish
  on non-measurable integrands, so differentiability on all of `ℓ^∞(S^{d−1})` is not claimed.
  It is Fréchet (hence Hadamard) differentiable within the submodule of measurable bounded
  functions at every measurable `R` with `∫ R^d dσ ≠ 0`; for `α > 0` this submodule contains
  `R_Q` for every probability measure `Q`, which is what the chain rule needs. The derivative is
  given by the integral formula on measurable directions and extended to a continuous linear map
  on `ℓ^∞(S^{d−1})` by the Hahn–Banach theorem (`linfIntegralCLM`), so that the delta method
  with a continuous derivative applies. The extension is not unique, but only its values on
  measurable directions enter: the image `φ'_P(trimTangent)` consists of continuous functions,
  on which `TrimmingHyp.trimMeanDeriv_trimDeriv_apply` gives the explicit formula, and the limit
  law is carried by the tangent set.
* `λ` is any additive Haar measure, and `E` any finite-dimensional real inner product space of
  positive dimension.

## Not formalized

* As in `Statistics/TrimmingMap.lean`: the weak convergence of the input, tightness of its limit
  and the path property are hypotheses here; they are discharged in
  `Statistics/DeltaMethodExamplesCLT.lean` (`weakConv_trimmedMean_empirical`). The limit is
  identified as `N(0, Cov(IF(X)))`, `IF(x) = T'_P(δ_x − P)`, in
  `Statistics/DeltaMethodExamplesFinal.lean` (`weakConv_trimmedMean_empirical_gaussian`,
  `covariance_trimInfl`). Its covariance reduction to a double integral over
  `S^{d−1} × S^{d−1}` is proved in `Statistics/TrimmedMeanCovariance.lean`,
  with the empirical limit and explicit nonzero uniform example in
  `Statistics/TrimmedMeanCovarianceLimit.lean` and
  `Statistics/TrimmedMeanCovarianceExample.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace

section Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

/-- Along a ray, the trimmed region is the segment up to the boundary point: for `r ≥ 0`,
`ru ∈ K ↔ r ≤ R(u)` (when `0 ∈ K` and the ray leaves `K`). -/
theorem smul_mem_trimRegion_iff {α : ℝ} {F : 𝕊 × ℝ → ℝ} (h0 : (0 : E) ∈ trimRegion α F)
    {u : 𝕊} (hne : {r : ℝ | 0 ≤ r ∧ r • (u : E) ∉ trimRegion α F}.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) : r • (u : E) ∈ trimRegion α F ↔ r ≤ trimRadius α F u := by
  constructor
  · intro h
    by_contra h'
    exact smul_notMem_trimRegion_of_lt h0 hne (not_le.1 h') h
  · intro h
    rcases h.lt_or_eq with h | h
    · exact smul_mem_trimRegion_of_lt hr h
    · rw [h]; exact trimRadius_smul_mem h0 hne

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (lam : Measure E) [lam.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Polar coordinates for a star-shaped set**: if the ray in the direction `u` meets `K \ {0}`
exactly in `(0, R(u)]u`, then `∫_K f dλ = ∫_{S^{d−1}} ∫_0^{R(u)} r^{d−1} f(ru) dr dσ(u)`, with
`σ = λ.toSphere` the surface measure induced by the Haar measure `λ`. -/
theorem setIntegral_eq_integral_sphere_Ioc {K : Set E} (hK : MeasurableSet K) {R : 𝕊 → ℝ}
    (hR : ∀ (u : 𝕊) (r : ℝ), 0 < r → (r • (u : E) ∈ K ↔ r ≤ R u)) {f : E → G}
    (hf : IntegrableOn f K lam) :
    ∫ x in K, f x ∂lam = ∫ u, (∫ r in Ioc 0 (R u),
      r ^ (Module.finrank ℝ E - 1) • f (r • (u : E))) ∂lam.toSphere := by
  set n := Module.finrank ℝ E - 1
  set g : E → G := K.indicator f
  have e := lam.measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  set G2 : 𝕊 × Ioi (0 : ℝ) → G := fun p => g (p.2.1 • (p.1 : E))
  have hcomp : ∀ x : ({0}ᶜ : Set E), G2 (homeomorphUnitSphereProd E x) = g x := by
    intro x
    simp only [G2, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    have hx : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have h1 : ∫ x in K, f x ∂lam = ∫ x : ({0}ᶜ : Set E), g x ∂(lam.comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton,
      integral_indicator hK]
  have h2 : ∫ x : ({0}ᶜ : Set E), g x ∂(lam.comap (↑)) =
      ∫ p, G2 p ∂(lam.toSphere.prod (Measure.volumeIoiPow n)) := by
    rw [← e.integral_comp hemb]
    simp only [hcomp]
  have hint : Integrable G2 (lam.toSphere.prod (Measure.volumeIoiPow n)) := by
    rw [← e.integrable_comp_emb hemb]
    have : (G2 ∘ homeomorphUnitSphereProd E) = g ∘ (↑) := funext hcomp
    rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact ((integrable_indicator_iff hK).2 hf).integrableOn
  rw [h1, h2, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  unfold Measure.volumeIoiPow
  dsimp only [G2]
  rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_subtype_coe.pow_const n).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_subtype_comap measurableSet_Ioi
      (fun r => (ENNReal.ofReal (r ^ n)).toReal • g (r • (u : E))),
    setIntegral_congr_fun measurableSet_Ioi (g := (Ioc 0 (R u)).indicator
      fun r => r ^ n • f (r • (u : E))) fun r hr => ?_,
    setIntegral_indicator measurableSet_Ioc]
  · rw [inter_eq_right.2 Ioc_subset_Ioi_self]
  · have hr : 0 < r := hr
    rw [ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    simp only [g]
    by_cases hrR : r ≤ R u
    · rw [indicator_of_mem (show r ∈ Ioc 0 (R u) from ⟨hr, hrR⟩),
        indicator_of_mem ((hR u r hr).2 hrR)]
    · rw [indicator_of_notMem (show r ∉ Ioc 0 (R u) from fun h => hrR h.2),
        indicator_of_notMem (fun h => hrR ((hR u r hr).1 h)), smul_zero]

end Polar

section LInfIntegral

/-! ### Integrals of bounded functions against a bounded weight -/

variable {T : Type*} [MeasurableSpace T] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mem_boundedMeasurableSubmodule {h : LInf T} :
    h ∈ boundedMeasurableSubmodule T ↔ Measurable ⇑h := Iff.rfl

theorem linfOfFun_mem_boundedMeasurable {f : T → ℝ} (hf : Measurable f) :
    linfOfFun f ∈ boundedMeasurableSubmodule T := by
  rw [mem_boundedMeasurableSubmodule]
  unfold linfOfFun
  split_ifs
  · exact hf
  · rw [lp.coeFn_zero]; exact measurable_const

/-- The integral `∫ h(t) w(t) dν(t)` of `h ∈ ℓ^∞(T)` against a weight `w : T → F`. -/
noncomputable def linfIntegral (ν : Measure T) (w : T → F) (h : LInf T) : F :=
  ∫ t, h t • w t ∂ν

variable {ν : Measure T} {w : T → F}

theorem integrable_smul_weight [IsFiniteMeasure ν] (hw : StronglyMeasurable w) {C : ℝ}
    (hC : ∀ t, ‖w t‖ ≤ C) {h : LInf T} (hh : Measurable ⇑h) :
    Integrable (fun t => h t • w t) ν := by
  refine Integrable.of_bound (hh.stronglyMeasurable.smul hw).aestronglyMeasurable (‖h‖ * C)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_apply_le_norm h t) (hC t) (norm_nonneg _) (norm_nonneg _)

theorem norm_linfIntegral_le [IsFiniteMeasure ν] {C : ℝ} (hC : ∀ t, ‖w t‖ ≤ C) (h : LInf T) :
    ‖linfIntegral ν w h‖ ≤ C * ν.real univ * ‖h‖ := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun t => h t • w t) (C := ‖h‖ * C)
    (Eventually.of_forall fun t => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_apply_le_norm h t) (hC t) (norm_nonneg _) (norm_nonneg _))
  unfold linfIntegral
  calc _ ≤ ‖h‖ * C * ν.real univ := this
    _ = C * ν.real univ * ‖h‖ := by ring

theorem linfIntegral_sub [IsFiniteMeasure ν] (hw : StronglyMeasurable w) {C : ℝ}
    (hC : ∀ t, ‖w t‖ ≤ C) {a b : LInf T} (ha : Measurable ⇑a) (hb : Measurable ⇑b) :
    linfIntegral ν w (a - b) = linfIntegral ν w a - linfIntegral ν w b := by
  unfold linfIntegral
  rw [← integral_sub (integrable_smul_weight hw hC ha) (integrable_smul_weight hw hC hb)]
  congr 1
  ext t
  rw [lp.coeFn_sub, Pi.sub_apply, sub_smul]

/-- The integral against a bounded strongly measurable weight, as a continuous linear map on the
measurable elements of `ℓ^∞(T)`. -/
noncomputable def linfIntegralOn [IsFiniteMeasure ν] (hw : StronglyMeasurable w) {C : ℝ}
    (hC : ∀ t, ‖w t‖ ≤ C) : boundedMeasurableSubmodule T →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun h => linfIntegral ν w h
      map_add' := fun a b => by
        unfold linfIntegral
        rw [← integral_add (integrable_smul_weight hw hC a.2) (integrable_smul_weight hw hC b.2)]
        congr 1
        ext t
        rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := fun c a => by
        unfold linfIntegral
        rw [RingHom.id_apply, ← integral_smul]
        congr 1
        ext t
        rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul] }
    (C * ν.real univ) fun h => norm_linfIntegral_le hC (h : LInf T)

variable [FiniteDimensional ℝ F]

/-- The integral `h ↦ ∫ h w dν` against a bounded strongly measurable weight `w`, extended (by
the Hahn–Banach theorem, `F` being finite-dimensional) from the measurable elements of `ℓ^∞(T)`
to a continuous linear map on `ℓ^∞(T)`; `0` if `w` is not bounded and strongly measurable. Only
its values on measurable `h` are used (`linfIntegralCLM_apply`). -/
noncomputable def linfIntegralCLM (ν : Measure T) [IsFiniteMeasure ν] (w : T → F) :
    LInf T →L[ℝ] F := by
  classical
  exact if hw : StronglyMeasurable w ∧ ∃ C, ∀ t, ‖w t‖ ≤ C then
    (linfIntegralOn (ν := ν) hw.1
      hw.2.choose_spec).exist_extension_of_finiteDimensional_range.choose
  else 0

theorem linfIntegralCLM_apply [IsFiniteMeasure ν] (hw : StronglyMeasurable w) {C : ℝ}
    (hC : ∀ t, ‖w t‖ ≤ C) {h : LInf T} (hh : Measurable ⇑h) :
    linfIntegralCLM ν w h = linfIntegral ν w h := by
  have hw' : StronglyMeasurable w ∧ ∃ C, ∀ t, ‖w t‖ ≤ C := ⟨hw, C, hC⟩
  unfold linfIntegralCLM
  rw [dite_eq_left_of_eq_true (eq_true hw')]
  have := (linfIntegralOn (ν := ν) hw'.1
    hw'.2.choose_spec).exist_extension_of_finiteDimensional_range.choose_spec
  have h2 := congrArg (fun g : boundedMeasurableSubmodule T →L[ℝ] F => g ⟨h, hh⟩) this
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply] at h2
  rw [← h2]
  rfl

/-- On the measurable elements of `ℓ^∞(T)`, the integral against a bounded weight is
differentiable, with derivative itself. -/
theorem hasFDerivWithinAt_linfIntegral [IsFiniteMeasure ν] (hw : StronglyMeasurable w) {C : ℝ}
    (hC : ∀ t, ‖w t‖ ≤ C) {h₀ : LInf T} (hh₀ : Measurable ⇑h₀) :
    HasFDerivWithinAt (linfIntegral ν w) (linfIntegralCLM ν w) (boundedMeasurableSubmodule T)
      h₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh : Measurable ⇑h := hh
  rw [linfIntegralCLM_apply hw hC ((boundedMeasurableSubmodule T).sub_mem hh hh₀),
    linfIntegral_sub hw hC hh hh₀, sub_self, norm_zero]
  positivity

/-- Differentiability within a set is unaffected by changing the derivative off the subspace
spanned by the increments. -/
theorem HasFDerivWithinAt.congr_boundedMeasurable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : LInf T → X} {L L' : LInf T →L[ℝ] X} {h₀ : LInf T}
    (hf : HasFDerivWithinAt f L (boundedMeasurableSubmodule T) h₀)
    (hh₀ : h₀ ∈ boundedMeasurableSubmodule T)
    (hL : ∀ h ∈ boundedMeasurableSubmodule T, L h = L' h) :
    HasFDerivWithinAt f L' (boundedMeasurableSubmodule T) h₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO] at hf ⊢
  refine hf.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [hL _ ((boundedMeasurableSubmodule T).sub_mem hh hh₀)]

end LInfIntegral

section PowerMap

variable {X : Type*}

/-- `B ↦ g ∘ B` is Fréchet differentiable on `ℓ^∞(X)` for `g` with a continuous derivative. -/
theorem hasFDerivAt_compMapLInf {g g' : ℝ → ℝ} (hd : ∀ y, HasDerivAt g (g' y) y)
    (hg' : Continuous g') (A : LInf X) :
    HasFDerivAt (compMapLInf g)
      (ContinuousLinearMap.mul ℝ (LInf X) (linfOfFun fun x => g' (A x))) A := by
  have hsub : {y | y ∈ (univ : Set ℝ) ∧ ∃ x, |y - A x| ≤ 1} ⊆ Icc (-(‖A‖ + 1)) (‖A‖ + 1) := by
    rintro y ⟨-, x, hx⟩
    have h1 := abs_apply_le_norm A x
    have h2 := abs_sub_abs_le_abs_sub y (A x)
    exact abs_le.1 (by linarith)
  have hUC : UniformContinuousOn g' {y | y ∈ (univ : Set ℝ) ∧ ∃ x, |y - A x| ≤ 1} :=
    (isCompact_Icc.uniformContinuousOn_of_continuous hg'.continuousOn).mono hsub
  have := hasFDerivWithinAt_compMapLInf (A := A) (S := univ) (fun _ => mem_univ _) one_pos
    (fun _ _ _ _ => subset_univ _) (fun y _ => (hd y).hasDerivWithinAt) hUC
  simp only [mem_univ, implies_true, ofPred_true, hasFDerivWithinAt_univ] at this
  exact this

theorem compMapLInf_apply_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (A : LInf X) (x : X) :
    compMapLInf g A x = g (A x) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -‖A‖) (b := ‖A‖)).exists_bound_of_continuousOn
    hg.continuousOn
  refine linfOfFun_apply (M := C) (fun y => ?_) x
  rw [← Real.norm_eq_abs]
  exact hC _ (abs_le.1 (abs_apply_le_norm A y))

theorem compMapLInf_mem_boundedMeasurable [MeasurableSpace X] {g : ℝ → ℝ} (hg : Continuous g)
    {A : LInf X} (hA : A ∈ boundedMeasurableSubmodule X) :
    compMapLInf g A ∈ boundedMeasurableSubmodule X :=
  linfOfFun_mem_boundedMeasurable (hg.measurable.comp hA)

end PowerMap

section Pow

theorem integral_Ioc_pow {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∫ r in Ioc 0 a, r ^ n = a ^ (n + 1) / (n + 1) := by
  rw [← intervalIntegral.integral_of_le ha, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero]

theorem integral_Ioc_pow_pred {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    ∫ r in Ioc 0 a, r ^ (k - 1) = a ^ k / k := by
  rw [integral_Ioc_pow ha, Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]

end Pow

section TrimmedMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

local notation "dim" => Module.finrank ℝ

/-- **The multivariate trimmed mean** (p. 543): the barycenter
`T(P) = λ(K_P)⁻¹ ∫_{K_P} x dλ(x)` of the trimmed region `K_P` under a Haar measure `λ` (the book:
Lebesgue measure; `T(P)` does not depend on the normalization of `λ`). -/
noncomputable def trimmedMean (lam : Measure E) (α : ℝ) (μ : Measure E) : E :=
  (lam.real (trimRegion α (halfSpaceProb μ)))⁻¹ • ∫ x in trimRegion α (halfSpaceProb μ), x ∂lam

/-- The numerator `∫_{S^{d−1}} R(u)^{d+1}/(d+1) u dσ(u)` of the polar form of the trimmed mean,
`σ = λ.toSphere`. -/
noncomputable def trimMeanNum (lam : Measure E) (R : LInf 𝕊) : E :=
  ∫ u, (R u ^ (dim E + 1) / ((dim E : ℝ) + 1)) • (u : E) ∂lam.toSphere

/-- The denominator `∫_{S^{d−1}} R(u)^d/d dσ(u)` of the polar form of the trimmed mean. -/
noncomputable def trimMeanDen (lam : Measure E) (R : LInf 𝕊) : ℝ :=
  ∫ u, R u ^ dim E / (dim E : ℝ) ∂lam.toSphere

/-- **The map `R ↦ T` of p. 543**: `Ψ(R) = (∫ R^d/d dσ)⁻¹ ∫ R^{d+1}/(d+1) u dσ(u)`, the barycenter
of the star-shaped set with radial function `R`. -/
noncomputable def trimMeanMap (lam : Measure E) (R : LInf 𝕊) : E :=
  (trimMeanDen lam R)⁻¹ • trimMeanNum lam R

/-- The polar-form map `z ↦ Ψ(φ(z))` on `ℓ^∞(ℋ)`, with `φ = trimMap α` the trimming map of
Lemma 3.10.34. At a probability measure `P` with `0 ∈ K_P` it is `T(P)`
(`trimMeanFun_halfSpaceCdf`). -/
noncomputable def trimMeanFun (lam : Measure E) (α : ℝ) (z : LInf (𝕊 × ℝ)) : E :=
  trimMeanMap lam (trimMap α z)

/-- The weight `R(u)^{d−1}(R(u)u − Ψ(R))` of the derivative of `Ψ`. -/
noncomputable def trimMeanWeight (lam : Measure E) (R : LInf 𝕊) (u : 𝕊) : E :=
  R u ^ (dim E - 1) • (R u • (u : E) - trimMeanMap lam R)

/-- **The derivative of `Ψ`** at `R`:
`Ψ'_R(h) = (∫ R^d/d dσ)⁻¹ ∫ h(u) R(u)^{d−1} (R(u)u − Ψ(R)) dσ(u)` on measurable `h`
(`trimMeanDeriv_apply`), extended continuously and linearly to `ℓ^∞(S^{d−1})`. -/
noncomputable def trimMeanDeriv (lam : Measure E) [lam.IsAddHaarMeasure] (R : LInf 𝕊) :
    LInf 𝕊 →L[ℝ] E :=
  (trimMeanDen lam R)⁻¹ • linfIntegralCLM lam.toSphere (trimMeanWeight lam R)

section Measurability

variable {α : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] in
/-- The radius function of the trimmed region of a probability measure is measurable (it is
upper semicontinuous: `{R ≥ c} = {u : cu ∈ K}` for `c > 0`). -/
theorem measurable_trimRadius (hα : 0 < α) : Measurable (trimRadius α (halfSpaceProb μ)) := by
  set K := trimRegion α (halfSpaceProb μ)
  have hne := exists_trimRadius_ne (μ := μ) hα
  by_cases h0 : (0 : E) ∈ K
  · refine measurable_of_Ici fun c => ?_
    by_cases hc : 0 < c
    · have : trimRadius α (halfSpaceProb μ) ⁻¹' Ici c = {u : 𝕊 | c • (u : E) ∈ K} := by
        ext u
        exact (smul_mem_trimRegion_iff h0 (hne u) hc.le).symm
      rw [this]
      exact (isClosed_trimRegion.preimage
        (continuous_const.smul continuous_subtype_val)).measurableSet
    · have : trimRadius α (halfSpaceProb μ) ⁻¹' Ici c = univ := by
        ext u
        simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
        exact (not_lt.1 hc).trans (trimRadius_nonneg (hne u))
      rw [this]
      exact MeasurableSet.univ
  · have : trimRadius α (halfSpaceProb μ) = fun _ => 0 := by
      funext u
      refine le_antisymm (trimRadius_le le_rfl ?_) (trimRadius_nonneg (hne u))
      rwa [zero_smul]
    rw [this]
    exact measurable_const

omit [FiniteDimensional ℝ E] in
theorem trimMap_mem_boundedMeasurable (hα : 0 < α) {z : LInf (𝕊 × ℝ)} (hz : z ∈ trimDomain E) :
    trimMap α z ∈ boundedMeasurableSubmodule 𝕊 := by
  obtain ⟨ν, hν, rfl⟩ := hz
  have e : ⇑(trimMap α (halfSpaceCdf ν)) = trimRadius α (halfSpaceProb ν) :=
    funext (trimMap_halfSpaceCdf_apply hα)
  rw [mem_boundedMeasurableSubmodule, e]
  exact measurable_trimRadius hα

end Measurability

section Polar

variable [Nontrivial E] (lam : Measure E) [lam.IsAddHaarMeasure] {α : ℝ} {μ : Measure E}
  [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
/-- The trimmed region of a probability measure is bounded (`α > 0`). -/
theorem exists_trimRegion_subset_closedBall (hα : 0 < α) :
    ∃ M : ℝ, trimRegion α (halfSpaceProb μ) ⊆ closedBall (0 : E) M := by
  obtain ⟨M, hM⟩ := exists_halfSpaceProb_ge (μ := μ) hα
  refine ⟨M, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact Nat.cast_nonneg M
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    let v : 𝕊 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    have := inner_le_of_mem_trimRegion hx (hM v)
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul] at this

omit [BorelSpace E] [Nontrivial E] in
theorem isCompact_trimRegion (hα : 0 < α) : IsCompact (trimRegion α (halfSpaceProb μ)) := by
  obtain ⟨M, hM⟩ := exists_trimRegion_subset_closedBall (μ := μ) hα
  exact (isCompact_closedBall 0 M).of_isClosed_subset isClosed_trimRegion hM

/-- **Polar form of the volume** of the trimmed region (p. 543):
`λ(K_P) = ∫_{S^{d−1}} R_P(u)^d/d dσ(u)`. -/
theorem trimMeanDen_trimMap (hα : 0 < α) (h0 : (0 : E) ∈ trimRegion α (halfSpaceProb μ)) :
    trimMeanDen lam (trimMap α (halfSpaceCdf μ)) = lam.real (trimRegion α (halfSpaceProb μ)) := by
  have hne := exists_trimRadius_ne (μ := μ) hα
  have := setIntegral_eq_integral_sphere_Ioc lam isClosed_trimRegion.measurableSet
    (fun u r hr => smul_mem_trimRegion_iff h0 (hne u) hr.le) (f := fun _ => (1 : ℝ))
    (continuousOn_const.integrableOn_compact (isCompact_trimRegion hα))
  rw [setIntegral_const, smul_eq_mul, mul_one] at this
  rw [this, trimMeanDen]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, mul_one]
  rw [trimMap_halfSpaceCdf_apply hα,
    integral_Ioc_pow_pred (trimRadius_nonneg (hne u)) Module.finrank_pos]

/-- **Polar form of the first moment** of the trimmed region (p. 543):
`∫_{K_P} x dλ(x) = ∫_{S^{d−1}} R_P(u)^{d+1}/(d+1) u dσ(u)`. -/
theorem trimMeanNum_trimMap (hα : 0 < α) (h0 : (0 : E) ∈ trimRegion α (halfSpaceProb μ)) :
    trimMeanNum lam (trimMap α (halfSpaceCdf μ)) =
      ∫ x in trimRegion α (halfSpaceProb μ), x ∂lam := by
  have hne := exists_trimRadius_ne (μ := μ) hα
  have hd : 1 ≤ dim E := Module.finrank_pos
  rw [setIntegral_eq_integral_sphere_Ioc lam isClosed_trimRegion.measurableSet
    (fun u r hr => smul_mem_trimRegion_iff h0 (hne u) hr.le) (f := fun x => x)
    (continuousOn_id.integrableOn_compact (isCompact_trimRegion hα)), trimMeanNum]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have e : ∀ r : ℝ, r ^ (dim E - 1) • (r • (u : E)) = r ^ dim E • (u : E) := fun r => by
    rw [smul_smul, ← pow_succ, Nat.sub_add_cancel hd]
  simp only [e]
  rw [integral_smul_const, trimMap_halfSpaceCdf_apply hα,
    integral_Ioc_pow (trimRadius_nonneg (hne u))]

/-- **The trimmed mean in polar form** (p. 543): if `0 ∈ K_P`, then `T(P) = Ψ(R_P)`, i.e.
`T(P) = ∫ R_P(u)^{d+1}/(d+1) u dσ(u) / ∫ R_P(u)^d/d dσ(u)`. -/
theorem trimMeanFun_halfSpaceCdf (hα : 0 < α)
    (h0 : (0 : E) ∈ trimRegion α (halfSpaceProb μ)) :
    trimMeanFun lam α (halfSpaceCdf μ) = trimmedMean lam α μ := by
  rw [trimMeanFun, trimMeanMap, trimMeanDen_trimMap lam hα h0, trimMeanNum_trimMap lam hα h0,
    trimmedMean]

end Polar

end TrimmedMean

theorem integrable_linf {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]
    {h : LInf T} (hh : Measurable ⇑h) : Integrable (⇑h) ν :=
  Integrable.of_bound hh.aestronglyMeasurable ‖h‖ (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_norm h t)

section Frechet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (lam : Measure E) [lam.IsAddHaarMeasure]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

local notation "dim" => Module.finrank ℝ

omit [MeasurableSpace E] [BorelSpace E] in
theorem abs_linf_pow_le {T : Type*} (R : LInf T) (n : ℕ) (u : T) : |R u ^ n| ≤ ‖R‖ ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm R u) n

omit [lam.IsAddHaarMeasure] in
theorem stronglyMeasurable_coe_sphere : StronglyMeasurable (fun u : 𝕊 => (u : E)) :=
  continuous_subtype_val.stronglyMeasurable

omit [lam.IsAddHaarMeasure] in
theorem stronglyMeasurable_trimMeanWeight {R : LInf 𝕊} (hR : Measurable ⇑R) :
    StronglyMeasurable (trimMeanWeight lam R) :=
  (hR.pow_const _).stronglyMeasurable.smul
    ((hR.stronglyMeasurable.smul stronglyMeasurable_coe_sphere).sub stronglyMeasurable_const)

omit [FiniteDimensional ℝ E] [BorelSpace E] [lam.IsAddHaarMeasure] in
theorem norm_trimMeanWeight_le (R : LInf 𝕊) (u : 𝕊) :
    ‖trimMeanWeight lam R u‖ ≤ ‖R‖ ^ (dim E - 1) * (‖R‖ + ‖trimMeanMap lam R‖) := by
  rw [trimMeanWeight, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul (abs_linf_pow_le R _ u) ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    (by positivity)
  rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_eq_abs]
  exact add_le_add_left (abs_apply_le_norm R u) _

/-- The derivative of `Ψ` on measurable directions:
`Ψ'_R(h) = (∫ R^d/d dσ)⁻¹ ∫ h(u) R(u)^{d−1}(R(u)u − Ψ(R)) dσ(u)`. -/
theorem trimMeanDeriv_apply {R : LInf 𝕊} (hR : Measurable ⇑R) {h : LInf 𝕊}
    (hh : Measurable ⇑h) :
    trimMeanDeriv lam R h =
      (trimMeanDen lam R)⁻¹ • ∫ u, h u • trimMeanWeight lam R u ∂lam.toSphere := by
  rw [trimMeanDeriv, smul_apply,
    linfIntegralCLM_apply (stronglyMeasurable_trimMeanWeight lam hR)
      (norm_trimMeanWeight_le lam R) hh]
  rfl

/-- **`R ↦ T` is differentiable** (p. 543, "it is easy to see"): `Ψ` is Fréchet differentiable at
every measurable `R` with `∫ R^d dσ ≠ 0`, within the measurable elements of `ℓ^∞(S^{d−1})`, with
derivative `trimMeanDeriv`. -/
theorem hasFDerivWithinAt_trimMeanMap [Nontrivial E] {R : LInf 𝕊}
    (hR : R ∈ boundedMeasurableSubmodule 𝕊)
    (hD : trimMeanDen lam R ≠ 0) :
    HasFDerivWithinAt (trimMeanMap lam) (trimMeanDeriv lam R) (boundedMeasurableSubmodule 𝕊) R := by
  have hd : 1 ≤ dim E := Module.finrank_pos
  have hdpos : (0 : ℝ) < dim E := Nat.cast_pos.2 hd
  set gN : ℝ → ℝ := fun y => y ^ (dim E + 1) / ((dim E : ℝ) + 1) with hgN_def
  set gD : ℝ → ℝ := fun y => y ^ dim E / (dim E : ℝ) with hgD_def
  have hgN : ∀ y, HasDerivAt gN (y ^ dim E) y := fun y => by
    have := (hasDerivAt_pow (dim E + 1) y).div_const ((dim E : ℝ) + 1)
    convert this using 1
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  have hgD : ∀ y, HasDerivAt gD (y ^ (dim E - 1)) y := fun y => by
    have := (hasDerivAt_pow (dim E) y).div_const (dim E : ℝ)
    convert this using 1
    field_simp
  have hcN : Continuous gN := (continuous_pow _).div_const _
  have hcD : Continuous gD := (continuous_pow _).div_const _
  have hNeq : trimMeanNum lam =
      linfIntegral lam.toSphere (fun u : 𝕊 => (u : E)) ∘ compMapLInf gN := by
    funext B
    simp only [Function.comp_apply, linfIntegral, trimMeanNum,
      compMapLInf_apply_of_continuous hcN, gN]
  have hDeq : trimMeanDen lam =
      linfIntegral lam.toSphere (fun _ : 𝕊 => (1 : ℝ)) ∘ compMapLInf gD := by
    funext B
    simp only [Function.comp_apply, linfIntegral, trimMeanDen,
      compMapLInf_apply_of_continuous hcD, smul_eq_mul, mul_one, gD]
  have hN := (hasFDerivWithinAt_linfIntegral (ν := lam.toSphere) stronglyMeasurable_coe_sphere
    (C := 1) (fun u => (norm_coe_sphere u).le) (compMapLInf_mem_boundedMeasurable hcN hR)).comp R
    (hasFDerivAt_compMapLInf hgN (continuous_pow _) R).hasFDerivWithinAt
    (fun B hB => compMapLInf_mem_boundedMeasurable hcN hB)
  have hDf := (hasFDerivWithinAt_linfIntegral (ν := lam.toSphere)
    (stronglyMeasurable_const (b := (1 : ℝ))) (C := 1) (fun _ => by simp)
    (compMapLInf_mem_boundedMeasurable hcD hR)).comp R
    (hasFDerivAt_compMapLInf hgD (continuous_pow _) R).hasFDerivWithinAt
    (fun B hB => compMapLInf_mem_boundedMeasurable hcD hB)
  rw [← hNeq] at hN
  rw [← hDeq] at hDf
  have hΨ := ((hasFDerivAt_inv hD).comp_hasFDerivWithinAt R hDf).smul hN
  have e : trimMeanMap lam = ((fun x : ℝ => x⁻¹) ∘ trimMeanDen lam) • trimMeanNum lam := by
    funext B; rfl
  rw [e]
  refine HasFDerivWithinAt.congr_boundedMeasurable hΨ hR fun h hh => ?_
  have hh : Measurable ⇑h := hh
  have hR' : Measurable ⇑R := hR
  set a : LInf 𝕊 := linfOfFun fun u => R u ^ dim E with ha_def
  set b : LInf 𝕊 := linfOfFun fun u => R u ^ (dim E - 1) with hb_def
  have ha : ∀ u, a u = R u ^ dim E := linfOfFun_apply (abs_linf_pow_le R _)
  have hb : ∀ u, b u = R u ^ (dim E - 1) := linfOfFun_apply (abs_linf_pow_le R _)
  have hah : Measurable ⇑(a * h) := by
    rw [lp.infty_coeFn_mul]
    exact (linfOfFun_mem_boundedMeasurable (hR'.pow_const _)).mul hh
  have hbh : Measurable ⇑(b * h) := by
    rw [lp.infty_coeFn_mul]
    exact (linfOfFun_mem_boundedMeasurable (hR'.pow_const _)).mul hh
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.mul_apply', Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [linfIntegralCLM_apply stronglyMeasurable_coe_sphere (C := 1)
      (fun u => (norm_coe_sphere u).le) hah,
    linfIntegralCLM_apply (stronglyMeasurable_const (b := (1 : ℝ))) (C := 1) (fun _ => by simp)
      hbh, trimMeanDeriv_apply lam hR' hh]
  have hpt : ∀ u, h u • trimMeanWeight lam R u =
      (a * h) u • (u : E) - (b * h) u • trimMeanMap lam R := fun u => by
    have hp : R u ^ (dim E - 1) * R u = R u ^ dim E := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [lp.infty_coeFn_mul, lp.infty_coeFn_mul, Pi.mul_apply, Pi.mul_apply, ha, hb,
      trimMeanWeight, smul_sub, smul_smul, hp, smul_sub, smul_smul, smul_smul, mul_comm (h u),
      mul_comm (h u)]
  simp only [linfIntegral, hpt, smul_eq_mul, mul_one]
  rw [integral_sub (integrable_smul_weight stronglyMeasurable_coe_sphere (C := 1)
      (fun u => (norm_coe_sphere u).le) hah) ((integrable_linf hbh).smul_const _),
    integral_smul_const, trimMeanMap]
  module

end Frechet

section Composite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (lam : Measure E) [lam.IsAddHaarMeasure]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

variable {μ : Measure E} [IsProbabilityMeasure μ] {α ε : ℝ} {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

/-- Under the hypotheses of Lemma 3.10.34, `λ(K_P) > 0`, so `Ψ` is defined near `R_P`. -/
theorem TrimmingHyp.trimMeanDen_pos (H : TrimmingHyp μ α ε V p) :
    0 < trimMeanDen lam (trimMap α (halfSpaceCdf μ)) := by
  rw [trimMeanDen_trimMap lam H.alpha_pos H.zero_mem, measureReal_def]
  exact ENNReal.toReal_pos ((measure_closedBall_pos lam 0 H.eps_pos).trans_le
    (measure_mono H.ball_subset)).ne' (isCompact_trimRegion H.alpha_pos).measure_lt_top.ne

/-- **The polar-form map `Ψ ∘ φ` is Hadamard differentiable** (p. 543): under the hypotheses of
Lemma 3.10.34 (`TrimmingHyp`), `z ↦ Ψ(φ(z))`, `𝓜 ⊂ ℓ^∞(ℋ) → E`, which at a probability measure `P`
with `0 ∈ K_P` is `T(P)` (`trimMeanFun_halfSpaceCdf`; for `T` itself see
`hadamardDiff_trimmedMeanCdf`), is Hadamard
differentiable at `P` tangentially to `trimTangent`, with derivative `Ψ'_{R_P} ∘ φ'_P`, by the
chain rule (Lemma 3.10.3) applied to Lemma 3.10.34 and `hasFDerivWithinAt_trimMeanMap`. -/
theorem hadamardDiff_trimMeanFun (H : TrimmingHyp μ α ε V p) :
    HadamardDiff (trimMeanFun lam α) (trimDomain E) (halfSpaceCdf μ)
      (trimTangent (trimRadius α (halfSpaceProb μ)) V)
      (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
        trimDeriv (trimRadius α (halfSpaceProb μ)) V p) :=
  (HasFDerivWithinAt.hadamardDiff (hasFDerivWithinAt_trimMeanMap lam
    (trimMap_mem_boundedMeasurable H.alpha_pos ⟨μ, inferInstance, rfl⟩)
    (H.trimMeanDen_pos lam).ne') _).comp (hadamardDiff_trimMap H)
    (fun _ hz => trimMap_mem_boundedMeasurable H.alpha_pos hz)

omit [Nontrivial E] in
/-- **The derivative of the trimmed mean** on the tangent set: for `h ∈ trimTangent`,
`T'_P(h) = λ(K_P)⁻¹ ∫ φ'_P(h)(u) R_P(u)^{d−1} (R_P(u)u − T(P)) dσ(u)` with
`φ'_P(h)(u) = −h(H_P(u)) / (u'V_P(u) p(u'V_P(u)R_P(u); V_P(u)))`; here
`λ(K_P) = trimMeanDen` (`trimMeanDen_trimMap`) and `T(P) = trimMeanMap` (`trimMeanFun_halfSpaceCdf`)
at `R_P`. -/
theorem TrimmingHyp.trimMeanDeriv_trimDeriv_apply (H : TrimmingHyp μ α ε V p)
    {h : LInf (𝕊 × ℝ)} (hh : h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V) :
    trimMeanDeriv lam (trimMap α (halfSpaceCdf μ))
        (trimDeriv (trimRadius α (halfSpaceProb μ)) V p h) =
      (trimMeanDen lam (trimMap α (halfSpaceCdf μ)))⁻¹ •
        ∫ u, (-h (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u) /
          (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u))) •
          trimMeanWeight lam (trimMap α (halfSpaceCdf μ)) u ∂lam.toSphere := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  have e : ⇑(trimDeriv (trimRadius α (halfSpaceProb μ)) V p h) = fun u =>
      -h (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u) /
        (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) :=
    funext (trimDeriv_apply hm hden h)
  have hc : Continuous fun u : 𝕊 =>
      -h (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u) /
        (⟪(V u : E), (u : E)⟫ * p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u)) := by
    refine continuous_iff_continuousAt.2 fun u₀ => ?_
    have hg : ContinuousAt
        (fun u : 𝕊 => (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) u₀ :=
      (H.continuous_radius_normal.2.prodMk H.continuous_level).continuousAt
    have hden_c : Continuous fun u : 𝕊 => ⟪(V u : E), (u : E)⟫ *
        p (V u) (trimLevel (trimRadius α (halfSpaceProb μ)) V u) :=
      ((continuous_subtype_val.comp H.continuous_radius_normal.2).inner
        continuous_subtype_val).mul H.continuous_density
    exact (ContinuousAt.comp (g := ⇑h)
      (f := fun u : 𝕊 => (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) (hh u₀)
      hg).neg.div hden_c.continuousAt (lt_of_lt_of_le hm (hden u₀)).ne'
  have hmeasR : Measurable ⇑(trimMap α (halfSpaceCdf μ)) :=
    trimMap_mem_boundedMeasurable H.alpha_pos ⟨μ, inferInstance, rfl⟩
  rw [trimMeanDeriv_apply lam hmeasR (by rw [e]; exact hc.measurable), e]

/-- **The delta method for the polar-form map `Ψ ∘ φ`** (for `T(ℙ_n)` itself see
`weakConv_trimmedMean`): under the
hypotheses of Lemma 3.10.34 (`TrimmingHyp`), if `r_n(ℙ_n − P) ⇝ L` in `ℓ^∞(ℋ)` for some
`r_n → ∞` and random probability measures `ℙ_n`, with `L` tight and almost all its paths in the
tangent set (for the empirical measure, `r_n = √n` and `L` is the law of the `P`-Brownian
bridge), then `r_n(Ψ(R_{ℙ_n}) − T(P)) − T'_P(r_n(ℙ_n − P)) → 0` in outer probability and
`r_n(Ψ(R_{ℙ_n}) − T(P)) ⇝ L ∘ T'_P⁻¹` in `E`, with `T'_P = Ψ'_{R_P} ∘ φ'_P`
(`TrimmingHyp.trimMeanDeriv_trimDeriv_apply`). Here `Ψ(R_{ℙ_n}) = T(ℙ_n)` whenever
`0 ∈ K_{ℙ_n}` (`trimMeanFun_halfSpaceCdf`), and `T(P) = Ψ(R_P)`. -/
theorem weakConv_trimMeanFun (H : TrimmingHyp μ α ε V p) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {μn : ∀ n, Ω n → Measure E}
    (hμn : ∀ n ω, IsProbabilityMeasure (μn n ω)) {L : Measure (LInf (𝕊 × ℝ))}
    [IsProbabilityMeasure L]
    (hconv : WeakConv P (fun n ω => r n • (halfSpaceCdf (μn n ω) - halfSpaceCdf μ)) atTop L)
    (htight : ∀ η : ℝ, 0 < η → ∃ K : Set (LInf (𝕊 × ℝ)), IsCompact K ∧
      ENNReal.ofReal (1 - η) ≤ L K)
    (hpath : ∀ᵐ h ∂L, h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V) :
    (∀ η : ℝ, 0 < η → Tendsto (fun n => P n {ω | η <
      ‖r n • (trimMeanFun lam α (halfSpaceCdf (μn n ω)) - trimMeanFun lam α (halfSpaceCdf μ)) -
        trimMeanDeriv lam (trimMap α (halfSpaceCdf μ))
          (trimDeriv (trimRadius α (halfSpaceProb μ)) V p
            (r n • (halfSpaceCdf (μn n ω) - halfSpaceCdf μ)))‖}) atTop (𝓝 0)) ∧
    WeakConv P (fun n ω => r n • (trimMeanFun lam α (halfSpaceCdf (μn n ω)) -
      trimMeanFun lam α (halfSpaceCdf μ))) atTop
      (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
        trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  exact (hadamardDiff_trimMeanFun lam H).deltaMethod
    ((trimMeanDeriv lam _).continuous.comp (continuous_trimDeriv hm hden)) hr
    (fun n ω => ⟨μn n ω, hμn n ω, rfl⟩) hconv
    (exists_isCompact_subset_measure_compl_le (isClosed_trimTangent _ _) htight hpath)

end Composite

section TrimMeanExample

/-! ### Non-vacuity: the uniform law on `[−1/2, 1/2]` with `α = 1/4`

`K_P = [−1/4, 1/4]`, so `T(P) = 0`; the hypotheses of Lemma 3.10.34 hold (`trimExample_hyp`). -/

theorem trimMeanExample_value : trimmedMean volume (1 / 4) trimExampleMeasure = 0 := by
  rw [trimmedMean, trimExample_region, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

/-- Non-vacuity of the polar identity: `Ψ(R_P) = T(P) = 0` for the uniform law. -/
example : trimMeanFun volume (1 / 4) (halfSpaceCdf trimExampleMeasure) = 0 := by
  rw [trimMeanFun_halfSpaceCdf volume (by norm_num) trimExample_hyp.zero_mem,
    trimMeanExample_value]

/-- Non-vacuity of `hadamardDiff_trimMeanFun`: the uniform law on `[−1/2, 1/2]`. -/
example : HadamardDiff (trimMeanFun volume (1 / 4)) (trimDomain ℝ)
    (halfSpaceCdf trimExampleMeasure)
    (trimTangent (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id)
    (trimMeanDeriv volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) ∘
      trimDeriv (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id fun _ _ => 1) :=
  hadamardDiff_trimMeanFun volume trimExample_hyp

/-- Non-vacuity of `weakConv_trimMeanFun`: the degenerate estimator `ℙ_n = P`, limit `0`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => (n : ℝ) • (trimMeanFun volume (1 / 4) (halfSpaceCdf trimExampleMeasure) -
      trimMeanFun volume (1 / 4) (halfSpaceCdf trimExampleMeasure))) atTop
    ((Measure.dirac (0 : LInf (sphere (0 : ℝ) 1 × ℝ))).map
      (trimMeanDeriv volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) ∘
        trimDeriv (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id fun _ _ => 1)) := by
  refine (weakConv_trimMeanFun volume trimExample_hyp (P := fun _ : ℕ => Measure.dirac ())
    tendsto_natCast_atTop_atTop (μn := fun _ _ => trimExampleMeasure) (fun _ _ => inferInstance)
    ?_ ?_ ?_).2
  · simp only [sub_self, smul_zero]
    exact weakConv_const_dirac 0
  · intro η _
    refine ⟨{0}, isCompact_singleton, ?_⟩
    rw [Measure.dirac_apply_of_mem (mem_singleton 0)]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · exact (ae_dirac_iff (isClosed_trimTangent _ _).measurableSet).2
      (by exact (trimTangent _ _).zero_mem)

end TrimMeanExample

section CongrNhds

/-- Hadamard differentiability depends only on the values of the map on `D_φ` near `θ`: if `ψ`
agrees with `φ` at `θ` and on `D_φ ∩ ball(θ, c)`, it has the same Hadamard derivative. -/
theorem HadamardDiff.congr_nhds {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ ψ : D → F} {Dφ : Set D} {θ : D} {D₀ : Set D}
    {φ' : D → F} (hφ : HadamardDiff φ Dφ θ D₀ φ') {c : ℝ} (hc : 0 < c)
    (heq : ∀ z ∈ Dφ, ‖z - θ‖ < c → ψ z = φ z) (hθ : ψ θ = φ θ) :
    HadamardDiff ψ Dφ θ D₀ φ' := by
  refine ⟨hφ.continuousOn, hφ.isLinearOn, fun t h h₀ h₀D ht ht0 hh hdom => ?_⟩
  refine (hφ.tendsto t h h₀ h₀D ht ht0 hh hdom).congr' ?_
  have hd : Tendsto (fun n => t n • h n) atTop (𝓝 0) := by simpa using ht0.smul hh
  filter_upwards [(hd.norm).eventually (gt_mem_nhds (by simpa using hc))] with n hn
  rw [hθ, heq _ (hdom n) (by simpa using hn)]

end CongrNhds

section TrimmedMeanCdf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (lam : Measure E)

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

/-- **The trimmed mean as a map on `ℓ^∞(ℋ)`** (p. 543): `T(z) = λ(K_z)⁻¹ ∫_{K_z} x dλ(x)`, with
`K_z = trimRegion α z`; at a probability measure it is the book's `T(P)`
(`trimmedMeanCdf_halfSpaceCdf`). -/
noncomputable def trimmedMeanCdf (α : ℝ) (z : LInf (𝕊 × ℝ)) : E :=
  (lam.real (trimRegion α ⇑z))⁻¹ • ∫ x in trimRegion α ⇑z, x ∂lam

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem trimmedMeanCdf_halfSpaceCdf (α : ℝ) (ν : Measure E) [IsProbabilityMeasure ν] :
    trimmedMeanCdf lam α (halfSpaceCdf ν) = trimmedMean lam α ν := by
  rw [trimmedMeanCdf, coe_halfSpaceCdf, trimmedMean]

variable [Nontrivial E] [lam.IsAddHaarMeasure] {μ : Measure E} [IsProbabilityMeasure μ]
  {α ε : ℝ} {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

/-- **The trimmed mean is Hadamard differentiable** (p. 543): under the hypotheses of
Lemma 3.10.34 (`TrimmingHyp`), `P ↦ T(P)`, `𝓜 ⊂ ℓ^∞(ℋ) → E`, is Hadamard differentiable at `P`
tangentially to `trimTangent`, with derivative `T'_P = Ψ'_{R_P} ∘ φ'_P` (explicitly:
`TrimmingHyp.trimMeanDeriv_trimDeriv_apply`). Near `P`, `0 ∈ K_Q` (`TrimmingHyp.exists_gap`),
so `T = Ψ ∘ φ` there (`trimMeanFun_halfSpaceCdf`) and `hadamardDiff_trimMeanFun` applies. -/
theorem hadamardDiff_trimmedMeanCdf (H : TrimmingHyp μ α ε V p) :
    HadamardDiff (trimmedMeanCdf lam α) (trimDomain E) (halfSpaceCdf μ)
      (trimTangent (trimRadius α (halfSpaceProb μ)) V)
      (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
        trimDeriv (trimRadius α (halfSpaceProb μ)) V p) := by
  obtain ⟨c, hc, hgap⟩ := H.exists_gap
  have key : ∀ z ∈ trimDomain E, ‖z - halfSpaceCdf μ‖ < c →
      trimmedMeanCdf lam α z = trimMeanFun lam α z := by
    rintro z ⟨ν, hν, rfl⟩ hz
    have h0 : (0 : E) ∈ trimRegion α (halfSpaceProb ν) := by
      rintro ⟨v, r⟩ hq
      rw [inner_zero_right]
      by_contra hneg
      push Not at hneg
      have h1 := abs_apply_le_norm (halfSpaceCdf ν - halfSpaceCdf μ) (v, r)
      rw [lp.coeFn_sub, Pi.sub_apply, coe_halfSpaceCdf, coe_halfSpaceCdf] at h1
      have h2 := halfSpaceProb_mono (μ := μ) v hneg.le
      have h3 := hgap v
      have := (abs_le.1 h1).2
      linarith
    rw [trimMeanFun_halfSpaceCdf lam H.alpha_pos h0, trimmedMeanCdf_halfSpaceCdf]
  exact (hadamardDiff_trimMeanFun lam H).congr_nhds hc key
    (key _ ⟨μ, inferInstance, rfl⟩ (by simpa using hc))

/-- **The delta method for the trimmed mean** (p. 543, with Example 3.10.35): under the
hypotheses of Lemma 3.10.34 (`TrimmingHyp`), if `r_n(ℙ_n − P) ⇝ L` in `ℓ^∞(ℋ)` for some
`r_n → ∞` and random probability measures `ℙ_n`, with `L` tight and almost all its paths in the
tangent set (for the empirical measure, `r_n = √n` and `L` is the law of the `P`-Brownian
bridge), then `r_n(T(ℙ_n) − T(P)) − T'_P(r_n(ℙ_n − P)) → 0` in outer probability and
`r_n(T(ℙ_n) − T(P)) ⇝ L ∘ T'_P⁻¹` in `E`, with `T'_P = Ψ'_{R_P} ∘ φ'_P`
(`TrimmingHyp.trimMeanDeriv_trimDeriv_apply`). -/
theorem weakConv_trimmedMean (H : TrimmingHyp μ α ε V p) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {μn : ∀ n, Ω n → Measure E}
    (hμn : ∀ n ω, IsProbabilityMeasure (μn n ω)) {L : Measure (LInf (𝕊 × ℝ))}
    [IsProbabilityMeasure L]
    (hconv : WeakConv P (fun n ω => r n • (halfSpaceCdf (μn n ω) - halfSpaceCdf μ)) atTop L)
    (htight : ∀ η : ℝ, 0 < η → ∃ K : Set (LInf (𝕊 × ℝ)), IsCompact K ∧
      ENNReal.ofReal (1 - η) ≤ L K)
    (hpath : ∀ᵐ h ∂L, h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V) :
    (∀ η : ℝ, 0 < η → Tendsto (fun n => P n {ω | η <
      ‖r n • (trimmedMean lam α (μn n ω) - trimmedMean lam α μ) -
        trimMeanDeriv lam (trimMap α (halfSpaceCdf μ))
          (trimDeriv (trimRadius α (halfSpaceProb μ)) V p
            (r n • (halfSpaceCdf (μn n ω) - halfSpaceCdf μ)))‖}) atTop (𝓝 0)) ∧
    WeakConv P (fun n ω => r n • (trimmedMean lam α (μn n ω) - trimmedMean lam α μ)) atTop
      (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
        trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) := by
  obtain ⟨m, hm, hden⟩ := H.exists_denom_lower
  have e : ∀ n ω, trimmedMeanCdf lam α (halfSpaceCdf (μn n ω)) = trimmedMean lam α (μn n ω) :=
    fun n ω => by have := hμn n ω; exact trimmedMeanCdf_halfSpaceCdf lam α (μn n ω)
  have this := (hadamardDiff_trimmedMeanCdf lam H).deltaMethod
    ((trimMeanDeriv lam _).continuous.comp (continuous_trimDeriv hm hden)) hr
    (fun n ω => ⟨μn n ω, hμn n ω, rfl⟩) hconv
    (exists_isCompact_subset_measure_compl_le (isClosed_trimTangent _ _) htight hpath)
  simp only [e, trimmedMeanCdf_halfSpaceCdf lam α μ] at this
  exact this

end TrimmedMeanCdf

section TrimMeanDerivExample

/-! ### Non-vacuity of the derivative: the uniform law on `[−1/2, 1/2]`

On `S⁰ = {1, −1}` the measure `σ = λ.toSphere` is the counting measure, `λ(K_P) = 1/2`,
`R_P ≡ 1/4`, `T(P) = 0`, and `T'_P(h) = (h(−1, 1/4) − h(1, 1/4))/2`. -/

/-- The point `1` of `S⁰`. -/
def trimExampleP : sphere (0 : ℝ) 1 := ⟨1, by simp⟩

/-- The point `−1` of `S⁰`. -/
def trimExampleM : sphere (0 : ℝ) 1 := ⟨-1, by simp⟩

theorem trimExample_eq_or (u : sphere (0 : ℝ) 1) : u = trimExampleP ∨ u = trimExampleM := by
  rcases trimExample_sphere u with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

open scoped Pointwise in
theorem trimExample_toSphere :
    (volume : Measure ℝ).toSphere = Measure.dirac trimExampleP + Measure.dirac trimExampleM := by
  ext s hs
  rw [Measure.toSphere_apply' _ hs, Measure.add_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, Module.finrank_self, Nat.cast_one, one_mul]
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' s : Set ℝ) =
      {x | 0 < x ∧ x < 1 ∧ trimExampleP ∈ s} ∪ {x | -1 < x ∧ x < 0 ∧ trimExampleM ∈ s} := by
    ext x
    constructor
    · rintro ⟨a, ⟨ha0, ha1⟩, _, ⟨u, hu, rfl⟩, rfl⟩
      rcases trimExample_eq_or u with rfl | rfl
      · left
        simp only [trimExampleP, mul_one, mem_ofPred_eq]
        exact ⟨ha0, ha1, hu⟩
      · right
        simp only [trimExampleM, mul_neg, mul_one, mem_ofPred_eq]
        exact ⟨by linarith, by linarith, hu⟩
    · rintro (⟨h0, h1, hu⟩ | ⟨h0, h1, hu⟩)
      · exact ⟨x, ⟨h0, h1⟩, _, ⟨_, hu, rfl⟩, by simp [trimExampleP]⟩
      · exact ⟨-x, ⟨by linarith, by linarith⟩, _, ⟨_, hu, rfl⟩, by simp [trimExampleM]⟩
  rw [hset]
  have e1 : {x : ℝ | 0 < x ∧ x < 1} = Ioo 0 1 := rfl
  have e2 : {x : ℝ | -1 < x ∧ x < 0} = Ioo (-1) 0 := rfl
  by_cases hp : trimExampleP ∈ s <;> by_cases hm : trimExampleM ∈ s <;>
    simp only [hp, hm, and_true, and_false, ofPred_false, union_empty, empty_union, e1, e2,
      indicator_of_mem, indicator_of_notMem, not_false_eq_true, Pi.one_apply, measure_empty,
      Real.volume_Ioo, add_zero, zero_add]
  · rw [measure_union (Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.1, h2.2])
      measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  all_goals norm_num

theorem trimExample_integral_toSphere {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (f : sphere (0 : ℝ) 1 → G) :
    ∫ u, f u ∂(volume : Measure ℝ).toSphere = f trimExampleP + f trimExampleM := by
  rw [trimExample_toSphere, integral_add_measure, integral_dirac, integral_dirac]
  · exact (integrable_const (f trimExampleP)).congr (ae_eq_dirac f).symm
  · exact (integrable_const (f trimExampleM)).congr (ae_eq_dirac f).symm

theorem trimMeanExample_fun :
    trimMeanFun volume (1 / 4) (halfSpaceCdf trimExampleMeasure) = 0 := by
  rw [trimMeanFun_halfSpaceCdf volume (by norm_num) trimExample_hyp.zero_mem,
    trimMeanExample_value]

/-- **Non-vacuity of the derivative of the trimmed mean**: for the uniform law on `[−1/2, 1/2]`
and `h` in the tangent set, `T'_P(h) = (h(−1, 1/4) − h(1, 1/4))/2`: moving the endpoint `±1/4` of
`K_P = [−1/4, 1/4]` by `∓h(±1, 1/4)` moves the midpoint by half of that. -/
theorem trimExample_trimMeanDeriv {h : LInf (sphere (0 : ℝ) 1 × ℝ)}
    (hh : h ∈ trimTangent (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id) :
    trimMeanDeriv volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure))
        (trimDeriv (trimRadius (1 / 4) (halfSpaceProb trimExampleMeasure)) id (fun _ _ => 1) h) =
      (h (trimExampleM, 1 / 4) - h (trimExampleP, 1 / 4)) / 2 := by
  rw [TrimmingHyp.trimMeanDeriv_trimDeriv_apply volume trimExample_hyp hh,
    trimExample_integral_toSphere]
  have hD : trimMeanDen volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) = 1 / 2 := by
    rw [trimMeanDen_trimMap volume (by norm_num) trimExample_hyp.zero_mem, trimExample_region,
      Real.volume_real_Icc]
    norm_num
  have hT : trimMeanMap volume (trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure)) = 0 :=
    trimMeanExample_fun
  have hR : ∀ u, trimMap (1 / 4) (halfSpaceCdf trimExampleMeasure) u = 1 / 4 := fun u => by
    rw [trimMap_halfSpaceCdf_apply (by norm_num), trimExample_radius]
  simp only [trimMeanWeight, hD, hT, hR, trimExample_level, id, trimExample_inner,
    Module.finrank_self, smul_eq_mul, sub_zero, trimExampleP, trimExampleM]
  ring

end TrimMeanDerivExample

end EmpiricalProcess
