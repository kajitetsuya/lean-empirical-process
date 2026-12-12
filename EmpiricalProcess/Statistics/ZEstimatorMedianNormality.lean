/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMedian
import EmpiricalProcess.Donsker.LipschitzTransform
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Weak.FiniteDimCLT

/-!
# Z-estimators: the Donsker property and asymptotic normality in Example 3.3.9

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.3.1,
Example 3.3.9 (pp. 421–422): the median and the median deviation, the Z-estimators of `(μ, σ)`
for `ψ_{μ,σ}(x) = (sign((x − μ)/σ), sign(|(x − μ)/σ| − β))` (`medianPsi`, Mathlib's `sign`,
`sign 0 = 0`). This file completes the example: the book's class is Donsker, and the weak limit
of `√n(θ̂ₙ − θ₀)` is derived without assuming the limit of the empirical process at `θ₀`.

## Main results

* `isDonsker_medianClass₁`, `isDonsker_medianClass₂`, `isDonsker_medianClass`: **the Donsker
  claim of Example 3.3.9** (p. 421): `{ψ_{μ,σ,1}, ψ_{μ,σ,2} : μ ∈ ℝ, σ > 0}` is `P`-Donsker for
  every law `P` on `ℝ` (universally Donsker), for `β > 0`.
* `euclideanLInfCLM`, `sqrt_smul_sub_eq_euclideanLInfCLM`: for a finite index set `𝓗 = Fin k`,
  `√n(Ψₙ − Ψ)(θ₀) = 𝔾ₙψ_{θ₀}` is the vector of empirical-process coordinates.
* `weakConv_median_gaussian`: **asymptotic normality**, `√n(θ̂ₙ − θ₀)` converges weakly to the
  image of `N(0, S)`, `S = Cov(ψ_{θ₀}(X₀))`, under `v ↦ −Ψ̇⁻¹v`, under the hypotheses of
  `tendsto_measure_linearization_median` only (the empirical-process limit at `θ₀` is derived
  from the multivariate central limit theorem); `isGaussian_map_median_limit`: for a continuous
  linear left inverse the limit law is Gaussian.
* `empiricalCovMatrix_medianPsi_zero_zero`: the `(1, 1)` entry of `S` is `1` when `P` has no atom
  at `μ₀` and `μ₀` is a median, so the limit is not degenerate (non-vacuity `example` below).

## Deviations from the book

* The book derives the Donsker property from "uniformly bounded and pointwise separable, hence
  universally Donsker" (Theorem 2.5.2 and the VC property). With `sign 0 = 0` the class
  `{x ↦ sign((x − μ)/σ)}` is not pointwise separable (`not_isPointwiseSeparable_medianClass₁`),
  so that route fails; the conclusion is nevertheless true. Here, for `σ > 0`, each member is an
  affine combination `−1 + 2u_μ`, resp. `1 + 2u_{μ+βσ} − 2u_{μ−βσ}`, of the nondecreasing
  `[0, 1]`-valued functions `u_t(x) = (1 + sign(x − t))/2`, and the class of all affine
  combinations of monotone `[0, 1]`-valued functions is universally Donsker by bracketing
  (Theorem 2.5.6, p. 194, with the bracketing bound for monotone functions, Theorem 2.7.9,
  p. 239, and the sum part of Example 2.10.9, p. 284: `isDonsker_compClass_affine_monotone`).
  No pointwise separability is used.
* The second class is treated for `β > 0` only (the book's `β = Φ⁻¹(3/4)` is positive); the
  case `β ≤ 0`, where the second coordinate is degenerate, is not treated.
* The asymptotic normality keeps the hypotheses of Theorem 3.3.1 that the book leaves to the
  reader (see `tendsto_measure_linearization_median`): differentiability of the distribution
  function at `μ₀, μ₀ ± βσ₀`, a continuous left inverse of `Ψ̇`, `Pψ_{θ₀} = 0`, consistency of
  `θ̂ₙ` and `√nℙₙψ_{θ̂ₙ} → 0` in outer probability. The limit is stated as the image of
  `N(0, S)` under `v ↦ G(−v)` (`G = Ψ̇⁻¹`), not as an explicit covariance matrix.

## Related files

That every sample median and sample median absolute deviation is a consistent near-zero of
`θ ↦ ℙₙψ_θ` when the law has no atoms, so that the estimator hypotheses of
`weakConv_median_gaussian` are discharged, is in
`EmpiricalProcess.Statistics.ZEstimatorMedianConsistency` (`weakConv_sampleMedianMAD`, with a
non-vacuity example covering every hypothesis).
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### The Donsker property of the book's class -/

section Donsker

/-- `x ↦ (1 + sign(x − t))/2` is nondecreasing with values in `[0, 1]`. -/
theorem half_one_add_sign_sub_mem_monotoneUnitClass (t : ℝ) :
    (fun x : ℝ => (1 + Real.sign (x - t)) / 2) ∈ monotoneUnitClass := by
  refine ⟨Or.inl fun a b hab => ?_, fun x => ?_⟩
  · have := monotone_real_sign (sub_le_sub_right hab t)
    dsimp only
    linarith
  · rcases Real.sign_apply_eq (x - t) with h | h | h <;> simp only [h, mem_Icc] <;> norm_num

/-- For `σ > 0`, `ψ_{μ,σ,1} = −1 + 2u_μ` with `u_t(x) = (1 + sign(x − t))/2`. -/
theorem medianClass₁_subset_compClass :
    medianClass₁ ⊆ compClass (fun a : Fin 1 → ℝ => -1 + ∑ i, (fun _ => (2 : ℝ)) i * a i)
      fun _ => monotoneUnitClass := by
  rintro _ ⟨m, σ, hσ, rfl⟩
  refine ⟨fun _ x => (1 + Real.sign (x - m)) / 2,
    fun _ _ => half_one_add_sign_sub_mem_monotoneUnitClass m, ?_⟩
  rw [medianScore₁_eq_of_pos m hσ]
  funext x
  simp only [Fin.sum_univ_one]
  ring

/-- For `β, σ > 0`, `ψ_{μ,σ,2} = 1 + 2u_{μ+βσ} − 2u_{μ−βσ}` with `u_t(x) = (1 + sign(x − t))/2`. -/
theorem medianClass₂_subset_compClass {β : ℝ} (hβ : 0 < β) :
    medianClass₂ β ⊆ compClass (fun a : Fin 2 → ℝ => 1 + ∑ i, ![(2 : ℝ), -2] i * a i)
      fun _ => monotoneUnitClass := by
  rintro _ ⟨m, σ, hσ, rfl⟩
  refine ⟨![fun x => (1 + Real.sign (x - (m + β * σ))) / 2,
    fun x => (1 + Real.sign (x - (m - β * σ))) / 2], fun i _ => ?_, ?_⟩
  · fin_cases i
    · exact half_one_add_sign_sub_mem_monotoneUnitClass _
    · exact half_one_add_sign_sub_mem_monotoneUnitClass _
  · rw [medianScore₂_eq_of_pos hβ m hσ]
    funext x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Example 3.3.9, first coordinate class** (p. 421): `{x ↦ sign((x − μ)/σ) : μ ∈ ℝ, σ > 0}`
is `P`-Donsker for every law `P` on `ℝ`, with Mathlib's `sign 0 = 0`. The class is not pointwise
separable (`not_isPointwiseSeparable_medianClass₁`); the proof goes through bracketing
(`medianClass₁_subset_compClass`, `isDonsker_compClass_affine_monotone`). -/
theorem isDonsker_medianClass₁ (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P medianClass₁ :=
  (isDonsker_compClass_affine_monotone P (-1) fun _ : Fin 1 => (2 : ℝ)).mono
    medianClass₁_subset_compClass

/-- **Example 3.3.9, second coordinate class** (p. 421): for `β > 0`,
`{x ↦ sign(|(x − μ)/σ| − β) : μ ∈ ℝ, σ > 0}` is `P`-Donsker for every law `P` on `ℝ`. -/
theorem isDonsker_medianClass₂ (P : Measure ℝ) [IsProbabilityMeasure P] {β : ℝ} (hβ : 0 < β) :
    IsDonsker P (medianClass₂ β) :=
  (isDonsker_compClass_affine_monotone P 1 ![(2 : ℝ), -2]).mono (medianClass₂_subset_compClass hβ)

/-- **The Donsker claim of Example 3.3.9** (p. 421, "the class of functions
`{ψ_{μ,σ,1}, ψ_{μ,σ,2} : μ ∈ ℝ, σ > 0}` can easily be shown to be a Donsker class"): for `β > 0`
the class is `P`-Donsker for every law `P` on `ℝ`, i.e. universally Donsker, as the book states.
The book's reason (uniformly bounded, VC and pointwise separable) fails for `sign 0 = 0`
(`not_isPointwiseSeparable_medianClass₁`); see the module docstring for the route used. -/
theorem isDonsker_medianClass (P : Measure ℝ) [IsProbabilityMeasure P] {β : ℝ} (hβ : 0 < β) :
    IsDonsker P (medianClass₁ ∪ medianClass₂ β) := by
  have hm : ∀ f ∈ medianClass₁ ∪ medianClass₂ β, Measurable f ∧ ∀ z, |f z| ≤ 1 := by
    rintro f (⟨m, σ, -, rfl⟩ | ⟨m, σ, -, rfl⟩)
    · exact ⟨measurable_medianPsi β (m, σ) 0, abs_medianPsi_le β (m, σ) 0⟩
    · exact ⟨measurable_medianPsi β (m, σ) 1, abs_medianPsi_le β (m, σ) 1⟩
  have : Nonempty ↥(medianClass₁ ∪ medianClass₂ β) :=
    ⟨⟨medianScore₁ 0 1, Or.inl ⟨0, 1, one_pos, rfl⟩⟩⟩
  exact (isDonsker_medianClass₁ P).union (isDonsker_medianClass₂ P hβ) (fun f hf => (hm f hf).1)
    (fun f hf => MemLp.of_bound (hm f hf).1.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (hm f hf).2 z))
    (integrable_const (1 : ℝ)) fun f hf z => (hm f hf).2 z

end Donsker

/-! ### The empirical process at `θ₀` for a finite index set -/

section Coordinates

/-- The identification `ℝ^k → ℓ^∞(Fin k)`, `v ↦ (v_j)_j`. -/
noncomputable def euclideanLInfCLM (k : ℕ) : EuclideanSpace ℝ (Fin k) →L[ℝ] LInf (Fin k) :=
  toLInfCLM fun j => EuclideanSpace.proj j

@[simp]
theorem euclideanLInfCLM_apply (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    euclideanLInfCLM k v j = v j := by
  simp [euclideanLInfCLM, toLInfCLM_apply]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳}

/-- **`√n(Ψₙ − Ψ)(θ₀)` as a vector of empirical-process coordinates** (§3.3.1, p. 419, for a
finite index set `𝓗 = Fin k`): with `Ψₙ(θ)h = ℙₙψ_{θ,h}` and `Ψ(θ)h = Pψ_{θ,h}`,
`P = μ ∘ X₀⁻¹`, `√n(Ψₙ − Ψ)(θ₀)` is the image in `ℓ^∞(Fin k)` of `(𝔾ₙψ_{θ₀,j})_j ∈ ℝ^k`
(`empiricalVec`). -/
theorem sqrt_smul_sub_eq_euclideanLInfCLM {E : Type*} {k : ℕ} {ψ : E → Fin k → 𝒳 → ℝ}
    {Ψn : ℕ → Ω → E → LInf (Fin k)} {Ψ : E → LInf (Fin k)} (hX0 : Measurable (X 0)) (θ0 : E)
    (hψ : ∀ j, Measurable (ψ θ0 j))
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, ψ θ h x ∂(μ.map (X 0))) (n : ℕ) (ω : Ω) :
    Real.sqrt n • (Ψn n ω θ0 - Ψ θ0) = euclideanLInfCLM k (empiricalVec μ X (ψ θ0) n ω) := by
  ext j
  rw [sqrt_smul_sub_apply hΨn hΨ n ω θ0 j, euclideanLInfCLM_apply]
  simp only [empiricalVec, empProc, PiLp.toLp_apply]
  rw [integral_map hX0.aemeasurable (hψ j).aestronglyMeasurable, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i => ψ θ0 j (X i ω))]
  rfl

end Coordinates

/-! ### Example 3.3.9: asymptotic normality -/

section MedianGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Example 3.3.9: asymptotic normality of the median and the median deviation**
(pp. 421–422 with Theorem 3.3.1, p. 418). Let `X₀, X₁, …` be i.i.d. real with law `P`, `β > 0`,
`Θ ⊆ ℝ × (0, ∞)` and `θ₀ = (μ₀, σ₀) ∈ Θ` a zero of `Ψ(θ) = Pψ_θ`. Suppose the distribution
function of `P` has derivatives `f(μ₀)`, `f(a₀)`, `f(b₀)` at `μ₀`, `a₀ = μ₀ − βσ₀`,
`b₀ = μ₀ + βσ₀`, that `G` is a continuous left inverse of `Ψ̇ = medianDeriv β f(μ₀) f(a₀) f(b₀)`
(one exists when `f(μ₀) ≠ 0` and `f(a₀) + f(b₀) ≠ 0`: `medianDeriv_injective`,
`exists_continuousLinearMap_leftInverse`), and that `θ̂ₙ ∈ Θ` is consistent with
`√nℙₙψ_{θ̂ₙ} → 0` in outer probability. Then `√n(θ̂ₙ − θ₀)` converges weakly to the image of
`N(0, S)`, `S = (cov(ψ_{θ₀,j}(X₀), ψ_{θ₀,l}(X₀)))_{j,l}`, under `v ↦ G(−v)`.

Compared with `weakConv_median`, the weak limit of `𝔾ₙψ_{θ₀}` is no longer a hypothesis: it is the
multivariate central limit theorem (`weakConv_empiricalVec`) transported to `ℓ^∞(Fin 2)` by
`sqrt_smul_sub_eq_euclideanLInfCLM`. For linear `G` the limit is Gaussian
(`isGaussian_map_median_limit`). -/
theorem weakConv_median_gaussian [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {β : ℝ} (hβ : 0 < β) {Θ : Set (ℝ × ℝ)}
    (hΘ : ∀ θ ∈ Θ, 0 < θ.2) {θ0 : ℝ × ℝ} (hθ0 : θ0 ∈ Θ) {f0 fa fb : ℝ}
    (hd0 : HasDerivAt (cdf (μ.map (X 0))) f0 θ0.1)
    (hda : HasDerivAt (cdf (μ.map (X 0))) fa (θ0.1 - β * θ0.2))
    (hdb : HasDerivAt (cdf (μ.map (X 0))) fb (θ0.1 + β * θ0.2))
    {Ψn : ℕ → Ω → ℝ × ℝ → LInf (Fin 2)} {Ψ : ℝ × ℝ → LInf (Fin 2)}
    (hΨn : ∀ n ω θ h, Ψn n ω θ h = (n : ℝ)⁻¹ * ∑ i : Fin n, medianPsi β θ h (X i ω))
    (hΨ : ∀ θ h, Ψ θ h = ∫ x, medianPsi β θ h x ∂(μ.map (X 0))) (hzero : Ψ θ0 = 0)
    {G : LInf (Fin 2) → ℝ × ℝ} (hG : Continuous G)
    (hGinv : ∀ v, G (medianDeriv β f0 fa fb v) = v)
    {θh : ℕ → Ω → ℝ × ℝ} (hθ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖θh n ω - θ0‖}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => μ {ω | ε < ‖Real.sqrt n • Ψn n ω (θh n ω)‖}) atTop (𝓝 0)) :
    WeakConv (fun _ : ℕ => μ) (fun (n : ℕ) ω => Real.sqrt n • (θh n ω - θ0)) atTop
      ((multivariateGaussian 0 (empiricalCovMatrix μ X (medianPsi β θ0))).map
        fun v => G (-euclideanLInfCLM 2 v)) := by
  have h2 : ∀ j, MemLp (medianPsi β θ0 j ∘ X 0) 2 μ := fun j =>
    MemLp.of_bound ((measurable_medianPsi β θ0 j).comp (hX 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_medianPsi_le β θ0 j (X 0 ω))
  have hZ := (weakConv_empiricalVec hX (measurable_medianPsi β θ0) h2 hind hid).map
    (euclideanLInfCLM 2).continuous
  have heq : (fun (n : ℕ) ω => euclideanLInfCLM 2 (empiricalVec μ X (medianPsi β θ0) n ω)) =
      fun (n : ℕ) ω => Real.sqrt n • (Ψn n ω θ0 - Ψ θ0) := by
    funext n ω
    exact (sqrt_smul_sub_eq_euclideanLInfCLM (hX 0) θ0 (measurable_medianPsi β θ0) hΨn hΨ n
      ω).symm
  rw [heq] at hZ
  have key := weakConv_median hX hind hid hβ hΘ hθ0 hd0 hda hdb hΨn hΨ hzero hG hGinv hθ hcons
    hnear hZ
  rw [Measure.map_map (show Measurable fun z : LInf (Fin 2) => G (-z) from
    (hG.comp continuous_neg).measurable) (euclideanLInfCLM 2).continuous.measurable] at key
  exact key

/-- **The limit law of Example 3.3.9 is Gaussian** for a continuous linear left inverse
`G = Ψ̇⁻¹`: the image of `N(0, S)` under `v ↦ G(−v)` is a Gaussian measure on `ℝ²`. -/
theorem isGaussian_map_median_limit (S : Matrix (Fin 2) (Fin 2) ℝ)
    (G : LInf (Fin 2) →L[ℝ] ℝ × ℝ) :
    IsGaussian ((multivariateGaussian 0 S).map fun v => G (-euclideanLInfCLM 2 v)) := by
  have : (fun v => G (-euclideanLInfCLM 2 v)) = ⇑(-(G.comp (euclideanLInfCLM 2))) := by
    funext v
    simp
  rw [this]
  infer_instance

/-- **The limit is not degenerate**: the `(1, 1)` entry of `S = Cov(ψ_{θ₀}(X₀))` is
`Var(sign(X₀ − μ₀)) = 1` when `σ₀ > 0`, `P` has no atom at `μ₀` and `Pψ_{θ₀,1} = 0` (`μ₀` is a
median). -/
theorem empiricalCovMatrix_medianPsi_zero_zero [IsProbabilityMeasure μ]
    (hX0 : Measurable (X 0)) (β : ℝ) {θ0 : ℝ × ℝ} (hσ : 0 < θ0.2)
    (hatom : μ.map (X 0) {θ0.1} = 0)
    (hmean : ∫ x, medianPsi β θ0 0 x ∂(μ.map (X 0)) = 0) :
    empiricalCovMatrix μ X (medianPsi β θ0) 0 0 = 1 := by
  have hm : μ[medianPsi β θ0 0 ∘ X 0] = 0 := by
    rw [← hmean, integral_map hX0.aemeasurable (measurable_medianPsi β θ0 0).aestronglyMeasurable]
    rfl
  have hae : ∀ᵐ ω ∂μ, X 0 ω ≠ θ0.1 := by
    rw [Measure.map_apply hX0 (measurableSet_singleton _)] at hatom
    refine ae_iff.2 ?_
    simp only [ne_eq, not_not]
    exact hatom
  simp only [empiricalCovMatrix, Matrix.of_apply, covariance, hm, sub_zero]
  rw [integral_congr_ae (g := fun _ => (1 : ℝ)) ?_]
  · simp
  filter_upwards [hae] with ω hω
  simp only [Function.comp_apply, medianPsi, Matrix.cons_val_zero, medianScore₁_eq_of_pos _ hσ]
  rcases lt_or_gt_of_ne hω with h | h
  · rw [Real.sign_of_neg (sub_neg.2 h)]
    norm_num
  · rw [Real.sign_of_pos (sub_pos.2 h)]
    norm_num

end MedianGaussian

/-! ### Non-vacuity -/

section MedianGaussianExamples

attribute [local instance] isProbabilityMeasure_restrict_unitIcc

/-- **Non-vacuity of `isDonsker_medianClass`**: under the uniform law on `[0, 1]` with `β = 1` the
book's class is Donsker, and it contains the two coordinates of `ψ_{(1/2, 1/4)}`. -/
example : IsDonsker (volume.restrict (Icc (0 : ℝ) 1)) (medianClass₁ ∪ medianClass₂ 1) ∧
    medianPsi 1 (1 / 2, 1 / 4) 0 ∈ medianClass₁ ∪ medianClass₂ 1 ∧
    medianPsi 1 (1 / 2, 1 / 4) 1 ∈ medianClass₁ ∪ medianClass₂ 1 :=
  ⟨isDonsker_medianClass _ one_pos, Or.inl ⟨1 / 2, 1 / 4, by norm_num, rfl⟩,
    Or.inr ⟨1 / 2, 1 / 4, by norm_num, rfl⟩⟩

/-- **Non-vacuity of `weakConv_median_gaussian` (non-degenerate limit)**: for the uniform law on
`[0, 1]`, `β = 1` and `θ₀ = (1/2, 1/4)` (where the analytic hypotheses hold, see the `example`
in `EmpiricalProcess.Statistics.ZEstimatorMedian`), the covariance `S` of the limit has
`S₁₁ = 1`, so `N(0, S)` is not a point mass. The estimator hypotheses `hcons` and `hnear` are
instantiated for the sample median and MAD in
`EmpiricalProcess.Statistics.ZEstimatorMedianConsistency`. Here `X_i = id` on
`([0, 1], uniform)`; the entry depends only on the law of `X₀`. -/
example : empiricalCovMatrix (volume.restrict (Icc (0 : ℝ) 1)) (fun _ => id)
    (medianPsi 1 (1 / 2, 1 / 4)) 0 0 = 1 := by
  refine empiricalCovMatrix_medianPsi_zero_zero measurable_id 1 (by norm_num) ?_ ?_
  · rw [Measure.map_id, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (Real.volume_singleton)
  · rw [Measure.map_id, integral_medianPsi_zero _ _ (by norm_num),
      integral_sign_sub_uniform ⟨by norm_num, by norm_num⟩]
    norm_num

end MedianGaussianExamples

end ZEstimator

end EmpiricalProcess
