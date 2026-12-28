/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.MultiplierCorollaries
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Corollary 2.9.3 with independent Brownian bridges

van der Vaart and Wellner (2023), Corollary 2.9.3 (p. 270): under the conditions of the
unconditional multiplier central limit theorem (and for a Donsker class),
`(n^{-1/2} ∑ (δ_{Xᵢ} − P), n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P))` converges in `ℓ^∞(𝓕) × ℓ^∞(𝓕)` to a
vector `(𝔾, 𝔾')` of independent tight Brownian bridges.

`IsDonskerL2.exists_weakConv_jointMultProcLInf` gives the joint limit `ν` as a tight Borel law on
`ℓ^∞(𝓕 ⊕ 𝓕)` with block-diagonal centered Gaussian marginals. This file upgrades the vanishing
cross-covariance to independence of the two components as Borel random elements of `ℓ^∞(𝓕)`:
for all Borel sets `A, B ⊆ ℓ^∞(𝓕)`, `ν(𝔾 ∈ A, 𝔾' ∈ B) = ν(𝔾 ∈ A) ν(𝔾' ∈ B)`.

## Main results

* `indepFun_lInfPrecomp_inl_inr_of_isTight`: for a tight Borel probability law on `ℓ^∞(S ⊕ T)`,
  the restrictions to `S` and to `T` are independent as soon as all pairs of finite coordinate
  vectors, one from each side, are independent.
* `indepFun_coordVec_inl_inr_of_map_coordVec_eq`: if all finite-dimensional marginals of a law
  on `ℓ^∞(S ⊕ T)` are centered Gaussian with a covariance vanishing between `S` and `T`, then
  every pair of finite coordinate vectors, one from each side, is independent.
* `IsDonskerL2.exists_weakConv_jointMultProcLInf_indepFun`: **Corollary 2.9.3** with a
  multiplier law of general variance `E ξ² > 0`: the two components of the limit are
  independent, the first is a tight `P`-Brownian bridge and the second is a tight centered
  Gaussian process with covariance `E ξ² · (P(fg) − Pf Pg)`.
* `IsDonskerL2.exists_weakConv_jointMultProcLInf_prod`: **Corollary 2.9.3** in the book's form
  (`E ξ² = 1`): there is one tight Borel law `𝔾` on `ℓ^∞(𝓕)` (the `P`-Brownian bridge) such that
  both components of the joint limit have law `𝔾` and the joint law is the product law on
  measurable rectangles: `ν(𝔾 ∈ A, 𝔾' ∈ B) = 𝔾(A) 𝔾(B)`.

## Deviations from the book

* **Product space.** As in `IsDonskerL2.exists_weakConv_jointMultProcLInf`, the pair is one
  element of `ℓ^∞(𝓕 ⊕ 𝓕)`, which is `ℓ^∞(𝓕) × ℓ^∞(𝓕)` with the maximum norm; the Borel σ-field
  of the product of two non-separable spaces can be larger than the product of the Borel
  σ-fields, and weak convergence here is for Borel laws. The independence of `𝔾` and `𝔾'` is
  stated through the two continuous restriction maps `ℓ^∞(𝓕 ⊕ 𝓕) → ℓ^∞(𝓕)`, as independence
  of Borel random elements, and the product structure of the joint law is stated on measurable
  rectangles `π₁⁻¹(A) ∩ π₂⁻¹(B)`. The joint law as the image of the product measure `𝔾 ⊗ 𝔾`
  under the pairing map `(a, b) ↦ (a, b) ∈ ℓ^∞(𝓕 ⊕ 𝓕)` (almost everywhere measurable, though
  not measurable in general for the product of the Borel σ-fields) is
  `IsDonskerL2.exists_weakConv_jointMultProcLInf_eq_map_prod` in
  `EmpiricalProcess.Statistics.MultiplierCorollaryProductLaw`.
* **Hypotheses.** As in `IsDonskerL2.exists_weakConv_jointMultProcLInf`: the Donsker property
  of `𝓕`, implicit in the book's "under the conditions of the preceding theorem" (both
  coordinates converge only for a Donsker class), is stated explicitly; the class is nonempty
  and pointwise measurable with an envelope in `L₂(P)`, and the multipliers have `E ξ = 0`,
  `‖ξ‖_{2,1} < ∞` and `E ξ² > 0` (`= 1` in the book's form). The envelope in `L₂(P)` is
  stronger than what the Donsker property alone provides (a Donsker class needs only an
  envelope with a weak second moment, `P*(F > x) = o(x⁻²)`); it is inherited from the joint
  theorem used.
* **Proof.** The book obtains the limit from joint asymptotic tightness and the convergence of
  the joint marginals to uncorrelated normal laws. Here the limit is the one of
  `IsDonskerL2.exists_weakConv_jointMultProcLInf`, and independence is derived from its
  marginals: zero cross-covariance gives independence of jointly Gaussian finite coordinate
  vectors, and uniqueness of tight laws with given marginals (Lemma 1.5.3, finite-measure form
  `measure_eq_of_map_coordVec_eq`) extends it, one side at a time, from cylinder sets to all
  Borel sets.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Independence of the two halves of a tight law on `ℓ^∞(S ⊕ T)` -/

section Halves

variable {S T : Type*}

/-- Scaling a measure by a constant `c ≤ 1` does not increase it. -/
theorem smul_measure_le_self {α : Type*} [MeasurableSpace α] {c : ℝ≥0∞} (hc : c ≤ 1)
    (ρ : Measure α) : c • ρ ≤ ρ :=
  Measure.le_iff'.2 fun s => by
    rw [_root_.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' hc

/-- A measure below a measure that concentrates up to `ε` on compacts does too. -/
theorem exists_isCompact_measure_compl_le_of_le {U : Type*} {ρ ρ' : Measure (LInf U)}
    (hle : ρ ≤ ρ')
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf U), IsCompact K ∧ ρ' Kᶜ ≤ ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf U), IsCompact K ∧ ρ Kᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨K, hK, hρ'⟩ := h ε hε
  exact ⟨K, hK, (Measure.le_iff'.1 hle Kᶜ).trans hρ'⟩

/-- The image of a tight Borel probability law under a continuous map between spaces of
bounded functions concentrates up to `ε` on compacts. -/
theorem exists_isCompact_map_compl_le {U V : Type*} {ν : Measure (LInf U)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf U), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {π : LInf U → LInf V} (hπ : Continuous π) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf V), IsCompact K ∧ ν.map π Kᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨K, hK, hνK⟩ := hν ε hε
  refine ⟨π '' K, hK.image hπ, ?_⟩
  rw [Measure.map_apply hπ.measurable (hK.image hπ).isClosed.measurableSet.compl]
  refine (measure_mono (s := π ⁻¹' (π '' K)ᶜ) (t := Kᶜ)
      fun z hz hzK => hz ⟨z, hzK, rfl⟩).trans
    (measure_compl_le_of_ofReal_one_sub_le hK.isClosed.measurableSet hνK)

/-- **Independence of the two halves.** Let `ν` be a tight Borel probability law on
`ℓ^∞(S ⊕ T)`. If for all finite families `c₁` in `S` and `c₂` in `T` the coordinate vectors
`(z(c₁ i))ᵢ` and `(z(c₂ j))ⱼ` are independent under `ν`, then the restrictions
`z ↦ z|_S ∈ ℓ^∞(S)` and `z ↦ z|_T ∈ ℓ^∞(T)` are independent Borel random elements under `ν`.

Proof: first fix a cylinder set `C` of `ℓ^∞(T)`; the finite measures `A ↦ ν(z|_S ∈ A, z|_T ∈ C)`
and `A ↦ ν(z|_T ∈ C) ν(z|_S ∈ A)` on `ℓ^∞(S)` concentrate on compacts and have the same
finite-dimensional marginals, so they agree (Lemma 1.5.3, `measure_eq_of_map_coordVec_eq`). Then
fix a Borel `A` and argue in the same way on `ℓ^∞(T)`. -/
theorem indepFun_lInfPrecomp_inl_inr_of_isTight {ν : Measure (LInf (S ⊕ T))}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (S ⊕ T)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hind : ∀ (k m : ℕ) (c₁ : Fin k → S) (c₂ : Fin m → T),
      IndepFun (coordVec (Sum.inl ∘ c₁)) (coordVec (Sum.inr ∘ c₂)) ν) :
    IndepFun (lInfPrecomp (Sum.inl : S → S ⊕ T)) (lInfPrecomp (Sum.inr : T → S ⊕ T)) ν := by
  set π₁ := lInfPrecomp (Sum.inl : S → S ⊕ T) with hπ₁def
  set π₂ := lInfPrecomp (Sum.inr : T → S ⊕ T) with hπ₂def
  have hπ₁c : Continuous π₁ := continuous_lInfPrecomp _
  have hπ₂c : Continuous π₂ := continuous_lInfPrecomp _
  have hπ₁ : Measurable π₁ := hπ₁c.measurable
  have hπ₂ : Measurable π₂ := hπ₂c.measurable
  have ht₁ := exists_isCompact_map_compl_le hν hπ₁c
  have ht₂ := exists_isCompact_map_compl_le hν hπ₂c
  -- preimages of cylinders
  have hpre₁ : ∀ {k} (c : Fin k → S) (D : Set (EuclideanSpace ℝ (Fin k))),
      π₁ ⁻¹' (coordVec c ⁻¹' D) = coordVec (Sum.inl ∘ c) ⁻¹' D := fun _ _ => rfl
  have hpre₂ : ∀ {m} (c : Fin m → T) (D : Set (EuclideanSpace ℝ (Fin m))),
      π₂ ⁻¹' (coordVec c ⁻¹' D) = coordVec (Sum.inr ∘ c) ⁻¹' D := fun _ _ => rfl
  -- Step 1: cylinder sets on the `T` side
  have step1 : ∀ {m} (c₂ : Fin m → T) (D₂ : Set (EuclideanSpace ℝ (Fin m))),
      MeasurableSet D₂ → ∀ A : Set (LInf S), MeasurableSet A →
      ν (π₁ ⁻¹' A ∩ π₂ ⁻¹' (coordVec c₂ ⁻¹' D₂)) =
        ν (π₁ ⁻¹' A) * ν (π₂ ⁻¹' (coordVec c₂ ⁻¹' D₂)) := by
    intro m c₂ D₂ hD₂ A hA
    set E := π₂ ⁻¹' (coordVec c₂ ⁻¹' D₂) with hEdef
    have hE : MeasurableSet E := hπ₂ ((continuous_coordVec c₂).measurable hD₂)
    have heq : (ν.restrict E).map π₁ = ν E • ν.map π₁ := by
      have := (ν.map π₁).smul_finite (measure_ne_top ν E)
      refine measure_eq_of_map_coordVec_eq
        (exists_isCompact_measure_compl_le_of_le
          (Measure.map_mono Measure.restrict_le_self hπ₁) ht₁)
        (exists_isCompact_measure_compl_le_of_le (smul_measure_le_self prob_le_one _) ht₁)
        fun k c₁ => ?_
      ext D₁ hD₁
      have hcm := (continuous_coordVec c₁).measurable
      rw [Measure.map_apply hcm hD₁, Measure.map_apply hπ₁ (hcm hD₁),
        Measure.restrict_apply (hπ₁ (hcm hD₁)), Measure.map_apply hcm hD₁,
        _root_.smul_apply, Measure.map_apply hπ₁ (hcm hD₁), smul_eq_mul, hEdef, hpre₁, hpre₂,
        (indepFun_iff_measure_inter_preimage_eq_mul.1 (hind k m c₁ c₂)) D₁ D₂ hD₁ hD₂, mul_comm]
    have h := congrArg (fun ρ : Measure (LInf S) => ρ A) heq
    simp only [Measure.map_apply hπ₁ hA, Measure.restrict_apply (hπ₁ hA), _root_.smul_apply,
      smul_eq_mul] at h
    rw [h, mul_comm]
  -- Step 2: all Borel sets on the `T` side
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun A B hA hB => ?_
  have heq : (ν.restrict (π₁ ⁻¹' A)).map π₂ = ν (π₁ ⁻¹' A) • ν.map π₂ := by
    have := (ν.map π₂).smul_finite (measure_ne_top ν (π₁ ⁻¹' A))
    refine measure_eq_of_map_coordVec_eq
      (exists_isCompact_measure_compl_le_of_le
        (Measure.map_mono Measure.restrict_le_self hπ₂) ht₂)
      (exists_isCompact_measure_compl_le_of_le (smul_measure_le_self prob_le_one _) ht₂)
      fun m c₂ => ?_
    ext D₂ hD₂
    have hcm := (continuous_coordVec c₂).measurable
    rw [Measure.map_apply hcm hD₂, Measure.map_apply hπ₂ (hcm hD₂),
      Measure.restrict_apply (hπ₂ (hcm hD₂)), Measure.map_apply hcm hD₂,
      _root_.smul_apply, Measure.map_apply hπ₂ (hcm hD₂), smul_eq_mul, inter_comm,
      step1 c₂ D₂ hD₂ A hA]
  have h := congrArg (fun ρ : Measure (LInf T) => ρ B) heq
  simp only [Measure.map_apply hπ₂ hB, Measure.restrict_apply (hπ₂ hB), _root_.smul_apply,
    smul_eq_mul] at h
  rw [inter_comm, h]

/-- **Independence of finite coordinate vectors from block-diagonal Gaussian marginals.** If
every finite-dimensional marginal of a probability law `ν` on `ℓ^∞(S ⊕ T)` is the centered
Gaussian law with covariance matrix `(C(φ j, φ l))_{j,l}`, and `C(s, t) = 0` for `s ∈ S` and
`t ∈ T`, then the coordinate vectors `(z(c₁ i))ᵢ` and `(z(c₂ j))ⱼ` are independent for all
finite families `c₁` in `S` and `c₂` in `T`. (No positive semidefiniteness of `C` is assumed:
for a matrix that is not positive semidefinite, `multivariateGaussian` is a Dirac mass.) -/
theorem indepFun_coordVec_inl_inr_of_map_coordVec_eq {ν : Measure (LInf (S ⊕ T))}
    [IsProbabilityMeasure ν] {C : S ⊕ T → S ⊕ T → ℝ}
    (hC : ∀ s t, C (Sum.inl s) (Sum.inr t) = 0)
    (hmarg : ∀ k (φ : Fin k → S ⊕ T),
      ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun j l => C (φ j) (φ l)))
    {k m : ℕ} (c₁ : Fin k → S) (c₂ : Fin m → T) :
    IndepFun (coordVec (Sum.inl ∘ c₁)) (coordVec (Sum.inr ∘ c₂)) ν := by
  set X : Fin k → LInf (S ⊕ T) → ℝ := fun i z => z (Sum.inl (c₁ i)) with hXdef
  set Y : Fin m → LInf (S ⊕ T) → ℝ := fun j z => z (Sum.inr (c₂ j)) with hYdef
  -- the pair of coordinate vectors is Gaussian
  set ψ : Fin (k + m) → S ⊕ T := Fin.append (Sum.inl ∘ c₁) (Sum.inr ∘ c₂) with hψdef
  have hψG : HasGaussianLaw (coordVec ψ) ν :=
    ⟨(continuous_coordVec ψ).measurable.aemeasurable, by rw [hmarg]; infer_instance⟩
  set L : EuclideanSpace ℝ (Fin (k + m)) →L[ℝ] (Fin k → ℝ) × (Fin m → ℝ) :=
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Fin.castAdd m i)).prod
      (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (Fin.natAdd k j)) with hLdef
  have hpair : (fun z => (fun i => X i z, fun j => Y j z)) = L ∘ coordVec ψ := by
    funext z
    simp [hLdef, hXdef, hYdef, hψdef, coordVec]
  have hXY : HasGaussianLaw (fun z => (fun i => X i z, fun j => Y j z)) ν := by
    rw [hpair]; exact hψG.map L
  -- the cross-covariances vanish
  have hcov : ∀ i j, cov[X i, Y j; ν] = 0 := by
    intro i j
    set φ : Fin 2 → S ⊕ T := ![Sum.inl (c₁ i), Sum.inr (c₂ j)] with hφdef
    have hc := (continuous_coordVec φ).measurable
    have h0 : X i = (fun v : EuclideanSpace ℝ (Fin 2) => v 0) ∘ coordVec φ := rfl
    have h1 : Y j = (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ∘ coordVec φ := rfl
    rw [h0, h1, ← covariance_map (by fun_prop) (by fun_prop) hc.aemeasurable, hmarg]
    by_cases hS : (Matrix.of fun j l => C (φ j) (φ l)).PosSemidef
    · rw [covariance_eval_multivariateGaussian hS]
      simp [hφdef, hC]
    · rw [multivariateGaussian_of_not_posSemidef _ hS]
      simp [covariance]
  have h := hXY.indepFun_of_covariance_eval hcov
  exact h.comp (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable

end Halves

/-! ### Corollary 2.9.3 with independent components -/

section Corollary

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Corollary 2.9.3** (p. 270), independence form, for multipliers of general variance
`E ξ² > 0`: for a nonempty pointwise measurable `IsDonskerL2` class `𝓕` with an envelope in
`L₂(P)` and multipliers `ξᵢ ∼ Q` independent of the data with `E ξ = 0`, `0 < E ξ²` and
`‖ξ‖_{2,1} < ∞`, the pair `(𝔾ₙ, 𝔾'ₙ)` of the empirical and the centered multiplier process, as an
element of `ℓ^∞(𝓕 ⊕ 𝓕)`, converges weakly to a tight Borel law `ν` under which
* the two components `z ↦ z ∘ Sum.inl` and `z ↦ z ∘ Sum.inr` (in `ℓ^∞(𝓕)`) are independent
  Borel random elements;
* the first component is a tight `P`-Brownian bridge: centered Gaussian marginals with covariance
  `P((f − Pf)(g − Pg))`;
* the second component is tight with centered Gaussian marginals of covariance
  `E ξ² · P((f − Pf)(g − Pg))` (a Brownian bridge for `E ξ² = 1`, the book's normalization).

The Donsker hypothesis, implicit in the book's "under the conditions of the preceding theorem",
is stated explicitly. -/
theorem IsDonskerL2.exists_weakConv_jointMultProcLInf_indepFun {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
    ∃ ν : Measure (LInf (𝓕 ⊕ 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 ⊕ 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => jointMultProcLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => canonSample i ω)) atTop ν ∧
      IndepFun (lInfPrecomp (Sum.inl : 𝓕 → 𝓕 ⊕ 𝓕)) (lInfPrecomp (Sum.inr : 𝓕 → 𝓕 ⊕ 𝓕)) ν ∧
      (∀ k (φ : Fin k → 𝓕), (ν.map (lInfPrecomp Sum.inl)).map (coordVec φ) =
        multivariateGaussian 0 (Matrix.of fun j l => bridgeCov P (φ j) (φ l))) ∧
      (∀ k (φ : Fin k → 𝓕), (ν.map (lInfPrecomp Sum.inr)).map (coordVec φ) =
        multivariateGaussian 0
          (Matrix.of fun j l => (∫ t, t ^ 2 ∂Q) * bridgeCov P (φ j) (φ l))) := by
  obtain ⟨ν, hp, ht, hw, hm⟩ :=
    hD.exists_weakConv_jointMultProcLInf hpm hG2 hG Q hQ0 hL hQ2
  have hind := indepFun_lInfPrecomp_inl_inr_of_isTight ht fun k m c₁ c₂ =>
    indepFun_coordVec_inl_inr_of_map_coordVec_eq (C := jointMultCov P Q)
      (fun _ _ => rfl) hm c₁ c₂
  refine ⟨ν, hp, ht, hw, hind, fun k φ => ?_, fun k φ => ?_⟩
  · rw [Measure.map_map (continuous_coordVec φ).measurable
      (continuous_lInfPrecomp _).measurable]
    exact hm k (Sum.inl ∘ φ)
  · rw [Measure.map_map (continuous_coordVec φ).measurable
      (continuous_lInfPrecomp _).measurable]
    exact hm k (Sum.inr ∘ φ)

/-- **Corollary 2.9.3** (p. 270) in the book's form, `E ξ² = 1`: for a nonempty pointwise
measurable `IsDonskerL2` class `𝓕` with an envelope in `L₂(P)` and multipliers `ξᵢ ∼ Q`
independent of the data with `E ξ = 0`, `E ξ² = 1` and `‖ξ‖_{2,1} < ∞`, there are a tight Borel
probability law `𝔾` on `ℓ^∞(𝓕)`, the `P`-Brownian bridge (centered Gaussian marginals with
covariance `P((f − Pf)(g − Pg))`), and a tight Borel probability law `ν` on `ℓ^∞(𝓕 ⊕ 𝓕)` such
that `(𝔾ₙ, 𝔾'ₙ) ⇝ ν`, both components of `ν` have law `𝔾`, and `ν` is the product law on
measurable rectangles: `ν(z ∘ Sum.inl ∈ A, z ∘ Sum.inr ∈ B) = 𝔾(A) 𝔾(B)` for all Borel
`A, B ⊆ ℓ^∞(𝓕)`. That is, the limit is a vector `(𝔾, 𝔾')` of independent tight Brownian
bridges. The rectangle identity fixes every finite-dimensional marginal of `ν`, so by
Lemma 1.5.3 `ν` is unique among tight Borel laws with these properties; uniqueness among all
Borel measures with the rectangle identity, and `ν = (𝔾 ⊗ 𝔾) ∘ pair⁻¹`, are
`IsDonskerL2.exists_weakConv_jointMultProcLInf_eq_map_prod`. -/
theorem IsDonskerL2.exists_weakConv_jointMultProcLInf_prod {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞) (hQ1 : ∫ t, t ^ 2 ∂Q = 1) :
    ∃ (𝔾 : Measure (LInf 𝓕)) (ν : Measure (LInf (𝓕 ⊕ 𝓕))),
      IsProbabilityMeasure 𝔾 ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ 𝔾 K) ∧
      (∀ k (φ : Fin k → 𝓕), 𝔾.map (coordVec φ) =
        multivariateGaussian 0 (Matrix.of fun j l => bridgeCov P (φ j) (φ l))) ∧
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 ⊕ 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.prod P))
        (fun n ω => jointMultProcLInf P (hG2.integrable one_le_two) hG
          (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ν.map (lInfPrecomp Sum.inl) = 𝔾 ∧ ν.map (lInfPrecomp Sum.inr) = 𝔾 ∧
      ∀ A B : Set (LInf 𝓕), MeasurableSet A → MeasurableSet B →
        ν (lInfPrecomp Sum.inl ⁻¹' A ∩ lInfPrecomp Sum.inr ⁻¹' B) = 𝔾 A * 𝔾 B := by
  obtain ⟨ν, hp, ht, hw, hind, hm₁, hm₂⟩ :=
    hD.exists_weakConv_jointMultProcLInf_indepFun hpm hG2 hG Q hQ0 hL (by rw [hQ1]; exact one_pos)
  set π₁ := lInfPrecomp (Sum.inl : 𝓕 → 𝓕 ⊕ 𝓕) with hπ₁def
  set π₂ := lInfPrecomp (Sum.inr : 𝓕 → 𝓕 ⊕ 𝓕) with hπ₂def
  have hπ₁c : Continuous π₁ := continuous_lInfPrecomp _
  have hπ₂c : Continuous π₂ := continuous_lInfPrecomp _
  have hp₁ : IsProbabilityMeasure (ν.map π₁) :=
    (Measure.isProbabilityMeasure_map_iff hπ₁c.aemeasurable).2 hp
  have hp₂ : IsProbabilityMeasure (ν.map π₂) :=
    (Measure.isProbabilityMeasure_map_iff hπ₂c.aemeasurable).2 hp
  have ht₁ := isTight_map_of_continuous ht hπ₁c
  have ht₂ := isTight_map_of_continuous ht hπ₂c
  have h₂₁ : ν.map π₂ = ν.map π₁ := by
    refine measure_eq_of_map_coordVec_eq_of_isTight ht₂ ht₁ fun k φ => ?_
    rw [hm₁, hm₂, hQ1]
    simp only [one_mul]
  refine ⟨ν.map π₁, ν, hp₁, ht₁, hm₁, hp, ht, hw, rfl, h₂₁, fun A B hA hB => ?_⟩
  rw [(indepFun_iff_measure_inter_preimage_eq_mul.1 hind) A B hA hB,
    Measure.map_apply hπ₁c.measurable hA, ← Measure.map_apply hπ₂c.measurable hB, h₂₁,
    Measure.map_apply hπ₁c.measurable hB]

end Corollary

end EmpiricalProcess
