/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomSampleSizeGeneralSpace
import EmpiricalProcess.Donsker.SequentialHalfLinePointwise

/-!
# The sequential empirical process on a general probability space

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12.1
(pp. 316–318) and Problems and Complements 2.12.5–2.12.6 (p. 322). The book states Theorem 2.12.1
for the observations `Xᵢ` given as coordinate projections of a product space (p. 131). This file
states it, and Problems 2.12.5 and 2.12.6, for i.i.d. observations on an arbitrary probability
space `(Ω, μ)`: each `Xᵢ : Ω → 𝒳` is measurable, the `Xᵢ` are independent (`iIndepFun X μ`) and
each has law `P`. The map `ω ↦ (Xᵢ(ω))ᵢ` need not be perfect (Lemma 1.2.5, p. 10).

## Main results

* `IsDonsker.exists_isKieferMullerLaw_weakConv_seqEmpProcLInfOf_of_iIndep`: **Theorem 2.12.1,
  "Donsker ⇒ functionally Donsker", on a general probability space**, for every nonempty
  `P`-Donsker class of measurable functions (no pointwise separability, envelope or moment
  condition): `ℤₙ ∘ X` converges weakly in `ℓ^∞([0, 1] × 𝓕)` to the Kiefer–Müller law.
* `weakConv_empProcLInfOf_of_weakConv_seqEmpProcLInfOf`: the other direction of the proof of
  Theorem 2.12.1 (p. 317) on any space, for any maps `Xᵢ` and any class: weak convergence of
  `ℤₙ ∘ X` gives weak convergence of `𝔾ₙ ∘ X = ℤₙ(1, ·) ∘ X`.
* `IsDonsker.exists_weakConv_seqEmpProcDivLInf_of_pointwise_of_iIndep`: **Problem 2.12.5** and
  `IsDonsker.weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_pointwise_of_iIndep`:
  **Problem 2.12.6** on a general probability space, for pointwise measurable Donsker classes.
* Non-vacuity on `(ℝ^∞ × ℝ, Q^∞ ⊗ N(0, 1))` with the observations `Xᵢ(x, z) = x_{i+1}`:
  `exists_isKieferMullerLaw_weakConv_seqEmpProcLInfOf_of_iIndep_halfStepClass` (the half-value
  steps, any `Q`; not pointwise separable when `Q` has no atoms) and
  `weakConv_iSup_sqrt_mul_canonEmpiricalSup_of_iIndep_ratHalfLineAddConst` (the rational
  half-line indicators plus all constants, no finite envelope).

## Proof

Weak convergence on `(𝒳^∞, P^∞)` transfers to `(Ω, μ)` along the measurable map
`T(ω) = (Xᵢ(ω))ᵢ` with `μ ∘ T⁻¹ = P^∞` (`map_seq_eq_canonLaw`), since for every set `A`,
`μ*(T⁻¹ A) ≤ P^∞*(A)` (`Measure.le_map_apply`) and weak convergence is characterized by such
upper bounds on closed sets (Theorem 1.3.4 (iii), `WeakConv.comp_of_map_eq`). Perfectness of `T`
is not needed. The converse transfer (from `(Ω, μ)` back to `(𝒳^∞, P^∞)`) is not claimed: it
would need perfectness.

## Deviations from the book

* The Donsker property (`IsDonsker`, p. 130) is defined on `(𝒳^∞, P^∞)`; it is a property of `P`
  and `𝓕`, and the conclusions hold on every space carrying i.i.d. observations with law `P`.
* The examples use a relabelled product model, in which `ω ↦ (Xᵢ(ω))ᵢ` is a coordinate
  projection (hence perfect); they discharge the hypotheses outside the canonical form, but do
  not exercise the absence of perfectness.
* In Problems 2.12.5 and 2.12.6 the class is pointwise measurable, as in the canonical forms;
  for arbitrary Donsker classes these problems are not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Functionally Donsker ⇒ Donsker, on any space** (the first paragraph of the proof of
Theorem 2.12.1, p. 317): for arbitrary maps `Xᵢ : Ω → 𝒳` and any class with
`sup_f |f(x) − Pf| < ∞` for every `x`, if `ℤₙ ∘ X ⇝ ν` in `ℓ^∞([0, 1] × 𝓕)`, then
`𝔾ₙ ∘ X = ℤₙ(1, ·) ∘ X ⇝ ν ∘ r⁻¹` in `ℓ^∞(𝓕)`, `r(z) = z(1, ·)`. -/
theorem weakConv_empProcLInfOf_of_weakConv_seqEmpProcLInfOf {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))}
    (hw : WeakConv (fun _ : ℕ => μ)
      (fun n ω => seqEmpProcLInfOf P hB n (fun i => X i ω)) atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => X i ω)) atTop
      (ν.map restrictOneLInf) := by
  have h := hw.map continuous_restrictOneLInf
  simp_rw [restrictOneLInf_seqEmpProcLInfOf] at h
  exact h

variable [IsProbabilityMeasure P]

/-- **Theorem 2.12.1 on a general probability space** (p. 317): for a nonempty `P`-Donsker class
`𝓕` of measurable functions (no further hypothesis) and i.i.d. observations `X₀, X₁, …` with law
`P` on `(Ω, μ)`, the sequential empirical process
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` converges weakly in `ℓ^∞([0, 1] × 𝓕)` to the
Kiefer–Müller law (tight, centered Gaussian marginals with covariance `(s ∧ t)(Pfg − PfPg)`). -/
theorem IsDonsker.exists_isKieferMullerLaw_weakConv_seqEmpProcLInfOf_of_iIndep
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsKieferMullerLaw P 1 K ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => seqEmpProcLInfOf P hD.1 n (fun i => X i ω)) atTop K := by
  obtain ⟨K, hK, hKt, hw, hm⟩ := hD.exists_weakConv_seqEmpProcLInfOf hFm hD.1
  refine ⟨K, isKieferMullerLaw_of_integral_eq hK hKt hm, ?_⟩
  exact hw.comp_of_map_eq (measurable_seq_of_forall hX).aemeasurable
    (map_seq_eq_canonLaw hX hind hlaw)

/-- **Problem 2.12.5 on a general probability space** (p. 322), for a nonempty pointwise
measurable `P`-Donsker class and i.i.d. observations with law `P` on `(Ω, μ)`: the processes
`ℤₙ(t, f)/(t ∨ 1)` converge weakly in `ℓ^∞([0, ∞) × 𝓕)` to a tight Borel law with centered
Gaussian marginals of covariance `(s ∧ t)(Pfg − PfPg)/((s ∨ 1)(t ∨ 1))`. As in the canonical
form, the process is `0` on samples with an unbounded path. -/
theorem IsDonsker.exists_weakConv_seqEmpProcDivLInf_of_pointwise_of_iIndep {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcDivLInf P 𝓕 n (fun i => X i ω)) atTop ν ∧
      ∀ k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))) := by
  obtain ⟨ν, hν, hνt, hw, hm⟩ := hD.exists_weakConv_seqEmpProcDivLInf_of_pointwise hpm
  refine ⟨ν, hν, hνt, ?_, hm⟩
  exact hw.comp_of_map_eq (measurable_seq_of_forall hX).aemeasurable
    (map_seq_eq_canonLaw hX hind hlaw)

/-- **Problem 2.12.6 on a general probability space** (p. 322), for a nonempty pointwise
measurable `P`-Donsker class and i.i.d. observations with law `P` on `(Ω, μ)`: `ℤₙ` converges
weakly to the Kiefer–Müller law `K` on `[0, 1] × 𝓕`, and `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges
weakly to the law of `sup_{0 ≤ t ≤ 1} ‖z(t, ·)‖_𝓕 = ‖z‖` under `K`, which is also the law of
`sup_{0 < t ≤ 1} ‖z(t, ·)‖_𝓕`. -/
theorem IsDonsker.weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_pointwise_of_iIndep
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsKieferMullerLaw P 1 K ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => seqEmpProcLInfOf P hD.1 n (fun i => X i ω)) atTop K ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) *
          canonEmpiricalSup P 𝓕 m (fun i => X i ω)).toReal) atTop (K.map fun z => ‖z‖) ∧
      K.map (fun z => ‖restrictPosLInf z‖) = K.map (fun z => ‖z‖) := by
  obtain ⟨K, hK, hw, hws, hpos⟩ :=
    hD.weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_pointwise hpm
  have := hK.1
  have : IsProbabilityMeasure (K.map fun z => ‖z‖) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2 inferInstance
  have hT := (measurable_seq_of_forall hX).aemeasurable (μ := μ)
  have hTμ := map_seq_eq_canonLaw hX hind hlaw
  exact ⟨K, hK, hw.comp_of_map_eq hT hTμ, hws.comp_of_map_eq hT hTμ, hpos⟩

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of Theorem 2.12.1 on a general space**: on `(ℝ^∞ × ℝ, Q^∞ ⊗ N(0, 1))` with the
observations `Xᵢ(x, z) = x_{i+1}`, for the half-value steps under any law `Q` (a Donsker class,
not pointwise separable when `Q` has no atoms), `ℤₙ ∘ X` converges weakly to the Kiefer–Müller
law. The limit is not degenerate when `Q` charges both sides of some point
(`kieferMullerCov_halfStep_pos`). -/
theorem exists_isKieferMullerLaw_weakConv_seqEmpProcLInfOf_of_iIndep_halfStepClass
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) 1 × halfStepClass)), IsKieferMullerLaw Q 1 K ∧
      WeakConv (fun _ : ℕ => (canonLaw Q).prod (gaussianReal 0 1))
        (fun n p => seqEmpProcLInfOf Q (isDonsker_halfStepClass Q).1 n
          (fun i => p.1 (i + 1))) atTop K := by
  obtain ⟨hX, hind, hlaw⟩ := measurable_iIndepFun_map_succ_fst_canonLaw_prod Q
  have : Nonempty halfStepClass := ⟨⟨halfStep 0, 0, rfl⟩⟩
  have hm : ∀ f ∈ halfStepClass, Measurable f := by
    rintro _ ⟨c, rfl⟩
    exact measurable_halfStep c
  exact (isDonsker_halfStepClass Q).exists_isKieferMullerLaw_weakConv_seqEmpProcLInfOf_of_iIndep
    hm hX hind hlaw

/-- **Non-vacuity of Problems 2.12.5 and 2.12.6 on a general space**: on
`(ℝ^∞ × ℝ, Q^∞ ⊗ N(0, 1))` with `Xᵢ(x, z) = x_{i+1}`, the rational half-line indicators plus all
constants (pointwise measurable and Donsker under every `Q`, with no finite envelope) satisfy the
conclusions of both general-space theorems: for Problem 2.12.5 the limit is tight with the
centered Gaussian marginals of covariance `(s ∧ t)(Pfg − PfPg)/((s ∨ 1)(t ∨ 1))`. -/
theorem weakConv_iSup_sqrt_mul_canonEmpiricalSup_of_iIndep_ratHalfLineAddConst (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    (¬ ∃ G : ℝ → ℝ, ∀ h ∈ addConstClass ratHalfLineClass, ∀ z, |h z| ≤ G z) ∧
    (∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × addConstClass ratHalfLineClass)),
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Set.Ici (0 : ℝ) × addConstClass ratHalfLineClass)),
        IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      WeakConv (fun _ : ℕ => (canonLaw Q).prod (gaussianReal 0 1))
        (fun n p => seqEmpProcDivLInf Q (addConstClass ratHalfLineClass) n
          (fun i => p.1 (i + 1))) atTop ν ∧
      ∀ k (c : Fin k → Set.Ici (0 : ℝ) × addConstClass ratHalfLineClass)
        (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov Q (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1)))) ∧
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) 1 × addConstClass ratHalfLineClass)),
      IsKieferMullerLaw Q 1 K ∧
      WeakConv (fun _ : ℕ => (canonLaw Q).prod (gaussianReal 0 1)) (fun n p =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) *
          canonEmpiricalSup Q (addConstClass ratHalfLineClass) m (fun i => p.1 (i + 1))).toReal)
        atTop (K.map fun z => ‖z‖) := by
  obtain ⟨hX, hind, hlaw⟩ := measurable_iIndepFun_map_succ_fst_canonLaw_prod Q
  obtain ⟨hpm, hD, hnoG, -⟩ := ratHalfLineAddConst_variance_mean Q
  have : Nonempty (addConstClass ratHalfLineClass) := ⟨⟨_, halfLineIndicator_mem_addConstClass⟩⟩
  have h25 := hD.exists_weakConv_seqEmpProcDivLInf_of_pointwise_of_iIndep hpm hX hind hlaw
  obtain ⟨K, hK, -, hws, -⟩ :=
    hD.weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_pointwise_of_iIndep hpm hX hind
      hlaw
  exact ⟨hnoG, h25, K, hK, hws⟩

end Examples

end EmpiricalProcess
