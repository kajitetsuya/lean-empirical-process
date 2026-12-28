/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomSampleSizeKieferMuller
import EmpiricalProcess.Donsker.SequentialConverse
import EmpiricalProcess.Donsker.PreGaussianDonsker

/-!
# Random sample size: Theorem 3.6.2 with the Kiefer–Müller limit on `[0, M] × 𝓕`, real `M`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.1,
Theorem 3.6.2 (mixing Donsker theorem, p. 488) and the proof of Theorem 3.6.1 (p. 488). Let
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` be the sequential empirical process on
`[0, M] × 𝓕` (§2.12.1, p. 316). The book states (p. 488) that "by a minor extension of
Theorem 2.12.1" `ℤₙ` converges in `ℓ^∞([0, M] × 𝓕)` to a Kiefer–Müller process `ℤ`, and
Theorem 3.6.2 asserts `(ℤₙ, νₙ) ⇝ (ℤ, ν)` with `ℤ` and `ν` independent. In the proof of
Theorem 3.6.1 it uses that `ν^{-1/2} ℤ(ν, ·)` is a Brownian bridge for every deterministic `ν`,
hence also for `ν` independent of `ℤ`.

## Main results

* `IsKieferMullerLaw P M K`: `K` is a tight Borel probability measure on `ℓ^∞([0, M] × 𝓕)`
  whose finite-dimensional marginals are centered Gaussian with the Kiefer–Müller covariance
  `(s ∧ t)(Pfg − PfPg)` (p. 317). Such a law is unique (`IsKieferMullerLaw.unique`, Lemma 1.5.3)
  and its coordinate process is a centered Gaussian process with that covariance
  (`IsKieferMullerLaw.isCenteredGaussianProcess`).
* `isKieferMullerLaw_of_weakConv_seqEmpProcLInf`, `IsKieferMullerLaw.map_rescaleTimeLInf`,
  `isKieferMullerLaw_map_rescaleTimeLInf`: the limit `L ∘ R_M⁻¹` of `ℤₙ` on `[0, M] × 𝓕` in
  `stableConv_seqEmpProcLInfM` and `weakConv_seqEmpProcLInfM_prodMk` (natural `M > 0`) is the
  Kiefer–Müller law: tight, with the Kiefer–Müller marginals.
* `seqEmpProcLInfReal`: `ℤₙ` on `[0, M] × 𝓕` for every real `M`, and
  `exists_isKieferMullerLaw`: a Kiefer–Müller law on `[0, M] × 𝓕` exists for every real `M`.
* `stableConv_seqEmpProcLInfReal`: **Theorem 3.6.2 (stable form)** for real `M`: `ℤₙ` converges
  stably and mixing to `K ⊗ P` for the Kiefer–Müller law `K` on `[0, M] × 𝓕`.
* `weakConv_seqEmpProcLInfReal_prodMk`: **Theorem 3.6.2** for real `M`:
  `(ℤₙ, νₙ) ⇝ K ⊗ (P ∘ ν⁻¹)`, the Kiefer–Müller process and `ν` independent.
* `timeSliceLInf`, `IsKieferMullerLaw.map_timeSliceLInf`, `IsKieferMullerLaw.isPreGaussian`,
  `map_timeSliceLInf_eq_of_weakConv_empProcLInfOf`: for `0 < v ≤ M` the law of `v^{-1/2} ℤ(v, ·)`
  is tight with the Brownian-bridge marginals, and it is the limit law of `𝔾ₙ`.
* `integral_integral_timeSliceLInf`: for `ν` independent of `ℤ` with law `ρ` on `(0, M]`,
  `∫∫ f(v^{-1/2} z(v, ·)) dK(z) dρ(v) = ∫ f d𝔾` for every bounded continuous `f`: the
  identity "`ν^{-1/2} ℤ(ν, ·)` is distributed as a Brownian bridge" of the proof of
  Theorem 3.6.1, in iterated-integral form.
* `StableConv.comp_continuous_prod`: a special case of the continuous mapping theorem for
  stable convergence (Problem 1.15.5, p. 120): for mixing limits `L ⊗ P`, the ambient σ-field,
  and `g` continuous everywhere (the book: `𝒜₀`-stable convergence for any sub-σ-field and `g`
  continuous on a measurable set of full limit measure).
* Non-vacuity for the rational half-lines on `ℝ` (`ratHalfLineClass_seqDonsker_hypotheses`):
  Theorem 3.6.2 with a data-dependent `ν`, the mixture identity, and the identification of
  `v^{-1/2} ℤ(v, ·)` with the limit of `𝔾ₙ`.

## Hypotheses (relative to the book)

* "Donsker" is the library's `L₂` form of the hypotheses of `exists_weakConv_empProcLInf`
  (members in `L₂(P)`, an integrable envelope, total boundedness in `L₂(P)`, asymptotic
  `L₂(P)`-equicontinuity of `𝔾ₙ`) together with pointwise separability (`IsPointwiseSeparable`),
  as required by the library's Theorem 2.12.1 (`exists_weakConv_seqEmpProcLInf`). This is
  stronger than the book's "Donsker class".
* `νₙ → ν` in outer probability, `ν` measurable into a separable pseudometric space (the book:
  random variables in a Polish space, convergence in probability).
* `M` is any real number; for `M < 0` the index set is empty and the statements are trivial.
  The book's `M` is a positive number.
* The sample is `0`-indexed: `ℤₙ(s, f)` sums over `i < ⌊ns⌋`.

## Related files

* Theorem 3.6.2 for the book's general Donsker classes (no pointwise separability, no
  integrable envelope): on `[0, 1] × 𝓕` and on `[0, M] × 𝓕` for natural `M` in
  `EmpiricalProcess.Statistics.RandomSampleSizeDonsker`, for real `M` in
  `EmpiricalProcess.Statistics.RandomSampleSizeRealTime`.
* Here the identity for `ν^{-1/2} ℤ(ν, ·)` is stated in iterated-integral form. The continuity
  of the sample paths in `s` and the joint law of `ν^{-1/2} ℤ(ν, ·)` as the image of
  `K ⊗ (P ∘ ν⁻¹)` under the (not continuous on `ℓ^∞`) map `(z, v) ↦ v^{-1/2} z(v, ·)` are in
  `EmpiricalProcess.Statistics.RandomSampleSizePathContinuity`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Continuous mapping for mixing stable limits -/

section StableMap

variable {ι Ω D E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Continuous mapping for mixing stable limits** (a special case of Problem 1.15.5, p. 120):
if `Xα` converges stably to `L ⊗ P` and `g` is continuous, then `g(Xα)` converges stably to
`(L ∘ g⁻¹) ⊗ P`. Special case: mixing limits `L ⊗ P`, the ambient σ-field, and `g` continuous
everywhere (the book: `𝒜₀`-stable convergence for any sub-σ-field `𝒜₀` and `g` continuous on a
measurable set `D₀` of full limit measure). Proof: test functions `f ∘ g`. -/
theorem StableConv.comp_continuous_prod {X : ι → Ω → D} {l : Filter ι} {L : Measure D}
    [IsFiniteMeasure L] (h : StableConv μ mΩ X l (L.prod μ)) {g : D → E} (hg : Continuous g) :
    StableConv μ mΩ (fun i ω => g (X i ω)) l ((L.map g).prod μ) := by
  intro f Z hZ hZb
  have h1 := h (f.compContinuous ⟨g, hg⟩) Z hZ hZb
  convert h1 using 1
  · funext i
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
  have e : (fun p : D × Ω => (f.compContinuous ⟨g, hg⟩) p.1 * Z p.2) =
      fun p => f (g p.1) * Z p.2 := rfl
  rw [e, integral_prod_mul (fun z => f z) Z, integral_prod_mul (fun z => f (g z)) Z,
    integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]

end StableMap

/-! ### Kiefer–Müller laws on `ℓ^∞([0, M] × 𝓕)` -/

section KieferMullerLaw

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-- **The law of the Kiefer–Müller process on `[0, M] × 𝓕`** (p. 317 and p. 488): `K` is a tight
Borel probability measure on `ℓ^∞([0, M] × 𝓕)` whose finite-dimensional marginals are the
centered Gaussian laws with covariance `kieferMullerCov P s t f g = (s ∧ t) P((f − Pf)(g − Pg))`.
This is the book's `(s ∧ t)(Pfg − PfPg)` when `P` is a probability measure and the members of
`𝓕` are in `L₂(P)`; the predicate itself assumes neither, and the theorems that use it assume
both (`[IsProbabilityMeasure P]` and `hf2 : ∀ f ∈ 𝓕, MemLp f 2 P`). By Lemma 1.5.3 there is at
most one such law (`IsKieferMullerLaw.unique`); it exists for Donsker classes
(`exists_isKieferMullerLaw`). Continuity of the sample paths (p. 317) is not part of the
predicate. -/
def IsKieferMullerLaw (P : Measure 𝒳) (M : ℝ) (K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))) :
    Prop :=
  IsProbabilityMeasure K ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Set.Icc (0 : ℝ) M × 𝓕)), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ K C) ∧
    ∀ k (c : Fin k → Set.Icc (0 : ℝ) M × 𝓕), K.map (coordVec c) =
      multivariateGaussian 0
        (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)

/-- **Uniqueness of the Kiefer–Müller law** (Lemma 1.5.3, p. 34): two tight Borel laws with the
Kiefer–Müller marginals coincide. -/
theorem IsKieferMullerLaw.unique {M : ℝ} {K₁ K₂ : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}
    (h₁ : IsKieferMullerLaw P M K₁) (h₂ : IsKieferMullerLaw P M K₂) : K₁ = K₂ := by
  have := h₁.1
  have := h₂.1
  exact measure_eq_of_map_coordVec_eq_of_isTight h₁.2.1 h₂.2.1 fun k c =>
    (h₁.2.2 k c).trans (h₂.2.2 k c).symm

/-- **The coordinate process of a Kiefer–Müller law is a Kiefer–Müller process** (p. 317): under
`K`, `z ↦ z(s, f)` is a centered Gaussian process with covariance `(s ∧ t)(Pfg − PfPg)`. This is
the predicate `IsKieferMullerProcess` of `EmpiricalProcess.Donsker.KieferMuller` with the
process indexed by `[0, M] × 𝓕` directly. -/
theorem IsKieferMullerLaw.isCenteredGaussianProcess [IsProbabilityMeasure P]
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}
    (h : IsKieferMullerLaw P M K) :
    IsCenteredGaussianProcess (fun p (z : LInf (Set.Icc (0 : ℝ) M × 𝓕)) => z p)
      (fun p q => kieferMullerCov P p.1 q.1 p.2 q.2) K :=
  isCenteredGaussianProcess_coord_of_map_coordVec_eq
    (fun _ c => posSemidef_kieferMullerCov (fun j => ((c j).1 : ℝ)) (fun j => (c j).1.2.1)
      (fun j => ((c j).2 : 𝒳 → ℝ)) fun j => hf2 _ (c j).2.2) h.2.2

/-- **Rescaling time maps the Kiefer–Müller law on `[0, 1] × 𝓕` to that on `[0, M] × 𝓕`**
(Brownian scaling): `R_M z(s, f) = √M z(s/M, f)` (`rescaleTimeLInf`), natural `M > 0`. -/
theorem IsKieferMullerLaw.map_rescaleTimeLInf [IsProbabilityMeasure P]
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))}
    (h : IsKieferMullerLaw P 1 L) {M : ℕ} (hM : 0 < M) :
    IsKieferMullerLaw P M (L.map (rescaleTimeLInf M)) := by
  have := h.1
  have hRc := continuous_rescaleTimeLInf (𝓕 := 𝓕) M
  refine ⟨(Measure.isProbabilityMeasure_map_iff hRc.aemeasurable).2 inferInstance,
    isTight_map_of_continuous h.2.1 hRc, fun k c => ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set c' : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕 := fun j =>
    (⟨(c j).1 / M, div_nonneg (c j).1.2.1 (Nat.cast_nonneg M),
      div_le_one_of_le₀ (c j).1.2.2 (Nat.cast_nonneg M)⟩, (c j).2) with hc'def
  have hcomp : coordVec c ∘ rescaleTimeLInf (𝓕 := 𝓕) M =
      (fun v => √(M : ℝ) • v) ∘ coordVec c' := by
    funext z
    ext j
    rfl
  have hpsd := posSemidef_kieferMullerCov (P := P) (fun j => ((c' j).1 : ℝ))
    (fun j => (c' j).1.2.1) (fun j => ((c' j).2 : 𝒳 → ℝ)) (fun j => hf2 _ (c' j).2.2)
  rw [Measure.map_map (continuous_coordVec c).measurable hRc.measurable, hcomp,
    ← Measure.map_map (continuous_const_smul _).measurable (continuous_coordVec c').measurable,
    h.2.2 k c', multivariateGaussian_map_const_smul hpsd]
  congr 1
  ext j l
  simp only [Matrix.smul_apply, Matrix.of_apply, kieferMullerCov, smul_eq_mul, hc'def,
    Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [min_div_div_right hM'.le, ← mul_assoc, mul_div_cancel₀ _ hM'.ne']

/-- The restriction `z ↦ z|_{[0, M] × 𝓕}` from `ℓ^∞([0, M'] × 𝓕)` to `ℓ^∞([0, M] × 𝓕)` for
`M ≤ M'`. -/
noncomputable def restrictTimeLInf {M M' : ℝ} (hMM : M ≤ M')
    (z : LInf (Set.Icc (0 : ℝ) M' × 𝓕)) : LInf (Set.Icc (0 : ℝ) M × 𝓕) :=
  ⟨fun p => z (⟨p.1, p.1.2.1, p.1.2.2.trans hMM⟩, p.2), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨p, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

omit [MeasurableSpace 𝒳] in
@[simp]
theorem restrictTimeLInf_apply {M M' : ℝ} (hMM : M ≤ M') (z : LInf (Set.Icc (0 : ℝ) M' × 𝓕))
    (p : Set.Icc (0 : ℝ) M × 𝓕) :
    restrictTimeLInf hMM z p = z (⟨p.1, p.1.2.1, p.1.2.2.trans hMM⟩, p.2) := rfl

omit [MeasurableSpace 𝒳] in
theorem lipschitzWith_restrictTimeLInf {M M' : ℝ} (hMM : M ≤ M') :
    LipschitzWith 1 (restrictTimeLInf (𝓕 := 𝓕) hMM) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun p => ?_
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) _

omit [MeasurableSpace 𝒳] in
theorem continuous_restrictTimeLInf {M M' : ℝ} (hMM : M ≤ M') :
    Continuous (restrictTimeLInf (𝓕 := 𝓕) hMM) :=
  (lipschitzWith_restrictTimeLInf hMM).continuous

/-- **Restricting time preserves the Kiefer–Müller law**: the image of the Kiefer–Müller law on
`[0, M'] × 𝓕` under the restriction to `[0, M] × 𝓕` is the Kiefer–Müller law there. -/
theorem IsKieferMullerLaw.map_restrictTimeLInf {M M' : ℝ} (hMM : M ≤ M')
    {K : Measure (LInf (Set.Icc (0 : ℝ) M' × 𝓕))} (h : IsKieferMullerLaw P M' K) :
    IsKieferMullerLaw P M (K.map (restrictTimeLInf hMM)) := by
  have := h.1
  have hc := continuous_restrictTimeLInf (𝓕 := 𝓕) hMM
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance,
    isTight_map_of_continuous h.2.1 hc, fun k c => ?_⟩
  set c' : Fin k → Set.Icc (0 : ℝ) M' × 𝓕 := fun j =>
    (⟨(c j).1, (c j).1.2.1, (c j).1.2.2.trans hMM⟩, (c j).2) with hc'def
  have hcomp : coordVec c ∘ restrictTimeLInf (𝓕 := 𝓕) hMM = coordVec c' := by
    funext z
    rfl
  rw [Measure.map_map (continuous_coordVec c).measurable hc.measurable, hcomp, h.2.2 k c']

end KieferMullerLaw

/-! ### The limit of the sequential empirical process is the Kiefer–Müller law -/

section Identification

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The weak limit of `ℤₙ` on `[0, 1] × 𝓕` is the Kiefer–Müller law** (Theorem 2.12.1,
p. 317): under the hypotheses of the library's Theorem 2.12.1 (`exists_weakConv_seqEmpProcLInf`),
any Borel probability measure `L` with `ℤₙ ⇝ L` in `ℓ^∞([0, 1] × 𝓕)` is tight with the
Kiefer–Müller marginals. -/
theorem isKieferMullerLaw_of_weakConv_seqEmpProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω))
      atTop L) :
    IsKieferMullerLaw P 1 L := by
  obtain ⟨L', hL'p, hL't, hL', -⟩ :=
    exists_weakConv_seqEmpProcLInf hX hind hlaw hFm hGi hG hf2 hnet haec hsep
  have hLeq : L' = L := hL'.unique hL
  subst hLeq
  exact ⟨hL'p, hL't, fun k c =>
    map_coordVec_eq_of_weakConv_seqEmpProcLInf hX hind hlaw hFm hf2 hGi hG hL c⟩

/-- **Theorem 3.6.2 and the proof of Theorem 3.6.1: the limit on `[0, M] × 𝓕` is the
Kiefer–Müller law** (p. 488). Under the hypotheses of the library's Theorem 2.12.1, if
`ℤₙ ⇝ L` in `ℓ^∞([0, 1] × 𝓕)` and `M > 0` is a natural number, the limit `L ∘ R_M⁻¹` of `ℤₙ`
on `[0, M] × 𝓕` in `stableConv_seqEmpProcLInfM` and `weakConv_seqEmpProcLInfM_prodMk` is tight
with the Kiefer–Müller marginals, hence the (unique) Kiefer–Müller law on `[0, M] × 𝓕`. -/
theorem isKieferMullerLaw_map_rescaleTimeLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω))
      atTop L) {M : ℕ} (hM : 0 < M) :
    IsKieferMullerLaw P M (L.map (rescaleTimeLInf M)) :=
  (isKieferMullerLaw_of_weakConv_seqEmpProcLInf hX hind hlaw hFm hGi hG hf2 hnet haec hsep
    hL).map_rescaleTimeLInf hf2 hM

end Identification

/-! ### Theorem 3.6.2 for real `M` -/

section RealTime

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)}

/-- A natural number `N(M) = max ⌈M⌉ 1 ≥ 1` with `M ≤ N(M)`, used to embed `[0, M]` in a
natural time interval. -/
noncomputable def timeCeil (M : ℝ) : ℕ := max ⌈M⌉₊ 1

theorem le_timeCeil (M : ℝ) : M ≤ (timeCeil M : ℝ) :=
  (Nat.le_ceil M).trans (by exact_mod_cast le_max_left _ _)

theorem timeCeil_pos (M : ℝ) : 0 < timeCeil M :=
  lt_of_lt_of_le one_pos (le_max_right _ _)

/-- **The sequential empirical process on `[0, M] × 𝓕` for real `M`** (p. 488):
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` for `0 ≤ s ≤ M` (`seqEmpProcLInfReal_apply`),
defined as the restriction of the process on `[0, N] × 𝓕`, `N = max ⌈M⌉ 1` (`seqEmpProcLInfM`). -/
noncomputable def seqEmpProcLInfReal (P : Measure 𝒳) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (M : ℝ) (n : ℕ) (x : ℕ → 𝒳) :
    LInf (Set.Icc (0 : ℝ) M × 𝓕) :=
  restrictTimeLInf (le_timeCeil M) (seqEmpProcLInfM P hGi hG (timeCeil M) n x)

@[simp]
theorem seqEmpProcLInfReal_apply (P : Measure 𝒳) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (M : ℝ) (n : ℕ) (x : ℕ → 𝒳)
    (p : Set.Icc (0 : ℝ) M × 𝓕) :
    seqEmpProcLInfReal P hGi hG M n x p = seqEmpProc P n x p.1 p.2 := rfl

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Existence of the Kiefer–Müller law on `[0, M] × 𝓕`** (p. 488) for every real `M`, under the
hypotheses of the library's Theorem 2.12.1: the image of the limit on `[0, 1] × 𝓕` under time
rescaling to `[0, N]` and restriction to `[0, M]`. -/
theorem exists_isKieferMullerLaw (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) (M : ℝ) :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕)), IsKieferMullerLaw P M K := by
  obtain ⟨L, hLp, -, hL, -⟩ :=
    exists_weakConv_seqEmpProcLInf hX hind hlaw hFm hGi hG hf2 hnet haec hsep
  exact ⟨_, ((isKieferMullerLaw_map_rescaleTimeLInf hX hind hlaw hFm hGi hG hf2 hnet haec hsep
    hL (timeCeil_pos M)).map_restrictTimeLInf (le_timeCeil M))⟩

/-- **Theorem 3.6.2, stable form, for real `M`** (p. 488 and the remark on p. 489): under the
hypotheses of the library's Theorem 2.12.1 (`exists_weakConv_seqEmpProcLInf`), the sequential
empirical process `ℤₙ` on `[0, M] × 𝓕` converges stably and mixing to `K ⊗ P`, where `K` is the
Kiefer–Müller law on `[0, M] × 𝓕`: `E* f(ℤₙ) Z → ∫ f dK · E Z` for every `f ∈ C_b` and every
bounded measurable `Z` on the underlying probability space (`StableConv`, §1.15, p. 114).
`M` is any real number (the book leaves `M` unquantified in the statement, p. 488; read as
every `M > 0`). Proof: `stableConv_seqEmpProcLInfM` on
`[0, N] × 𝓕`, `N = max ⌈M⌉ 1`, the continuous restriction to `[0, M] × 𝓕`
(`StableConv.comp_continuous_prod`), and uniqueness of the Kiefer–Müller law. -/
theorem stableConv_seqEmpProcLInfReal (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) (M : ℝ)
    {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hK : IsKieferMullerLaw P M K) :
    StableConv μ mΩ (fun n ω => seqEmpProcLInfReal P hGi hG M n (fun i => X i ω)) atTop
      (K.prod μ) := by
  obtain ⟨L, hLp, -, hL, -⟩ :=
    exists_weakConv_seqEmpProcLInf hX hind hlaw hFm hGi hG hf2 hnet haec hsep
  have hKM := (isKieferMullerLaw_map_rescaleTimeLInf hX hind hlaw hFm hGi hG hf2 hnet haec hsep
    hL (timeCeil_pos M)).map_restrictTimeLInf (le_timeCeil M)
  have hS := stableConv_seqEmpProcLInfM hX hind hlaw hFm hGi hG hf2 hnet haec hsep hL
    (timeCeil M)
  have := hKM.1
  have : IsProbabilityMeasure (L.map (rescaleTimeLInf (𝓕 := 𝓕) (timeCeil M))) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_rescaleTimeLInf _).aemeasurable).2
      inferInstance
  rw [hK.unique hKM]
  exact hS.comp_continuous_prod (continuous_restrictTimeLInf (le_timeCeil M))

/-- **Theorem 3.6.2** (mixing Donsker theorem, p. 488) for real `M`: under the hypotheses of the
library's Theorem 2.12.1, if `νₙ → ν` in outer probability for a measurable `ν` with values in a
separable pseudometric space `E`, then `(ℤₙ, νₙ) ⇝ K ⊗ (P ∘ ν⁻¹)` in
`ℓ^∞([0, M] × 𝓕) × E`, where `ℤₙ` is the sequential empirical process on `[0, M] × 𝓕` and `K`
is the Kiefer–Müller law on `[0, M] × 𝓕`: the limit is a pair `(ℤ, ν)` of independent random
elements with `ℤ` a Kiefer–Müller process. Hypotheses weakened relative to the book: `E` need not
be complete, the `νₙ` need not be measurable, convergence is in outer probability, and `M` is
any real number. The Donsker hypothesis is stronger than the book's (see the module
docstring). -/
theorem weakConv_seqEmpProcLInfReal_prodMk (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) (M : ℝ)
    {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hK : IsKieferMullerLaw P M K)
    {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Ω → E} (hν : Measurable ν) {νn : ℕ → Ω → E}
    (hνn : TendstoOuterProb μ νn atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => (seqEmpProcLInfReal P hGi hG M n (fun i => X i ω), νn n ω)) atTop
      (K.prod (μ.map ν)) := by
  have := hK.1
  refine StableConv.weakConv_prodMk_of_mixing le_rfl ?_ hν hνn
  rw [trim_eq_self]
  exact stableConv_seqEmpProcLInfReal hX hind hlaw hFm hGi hG hf2 hnet haec hsep M hK

end RealTime

/-! ### `v^{-1/2} ℤ(v, ·)` is a Brownian bridge -/

section TimeSlice

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-- **The normalized time slice** `z ↦ v^{-1/2} z(v, ·)` from `ℓ^∞([0, M] × 𝓕)` to `ℓ^∞(𝓕)`
(proof of Theorem 3.6.1, p. 488). -/
noncomputable def timeSliceLInf {M : ℝ} (v : Set.Icc (0 : ℝ) M)
    (z : LInf (Set.Icc (0 : ℝ) M × 𝓕)) : LInf 𝓕 :=
  ⟨fun f => (√(v : ℝ))⁻¹ * z (v, f), memℓp_infty_iff.2 ⟨(√(v : ℝ))⁻¹ * ‖z‖, by
    rintro _ ⟨f, rfl⟩
    show ‖(√(v : ℝ))⁻¹ * z (v, f)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
      (inv_nonneg.2 (Real.sqrt_nonneg _))⟩⟩

omit [MeasurableSpace 𝒳] in
@[simp]
theorem timeSliceLInf_apply {M : ℝ} (v : Set.Icc (0 : ℝ) M) (z : LInf (Set.Icc (0 : ℝ) M × 𝓕))
    (f : 𝓕) : timeSliceLInf v z f = (√(v : ℝ))⁻¹ * z (v, f) := rfl

omit [MeasurableSpace 𝒳] in
theorem continuous_timeSliceLInf {M : ℝ} (v : Set.Icc (0 : ℝ) M) :
    Continuous (timeSliceLInf (𝓕 := 𝓕) v) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (√(v : ℝ))⁻¹) fun z w => ?_).continuous
  rw [Real.coe_toNNReal _ (inv_nonneg.2 (Real.sqrt_nonneg _)), dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun f => ?_
  have e : (timeSliceLInf v z - timeSliceLInf v w) f = (√(v : ℝ))⁻¹ * (z - w) (v, f) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, mul_sub]
    rfl
  rw [e, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
    (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- **`v^{-1/2} ℤ(v, ·)` has the law of a tight Brownian bridge** (proof of Theorem 3.6.1,
p. 488, "`ν^{-1/2} ℤ(ν, ·)` is distributed as a Brownian bridge for every deterministic `ν`"):
if `K` is the Kiefer–Müller law on `[0, M] × 𝓕` and `0 < v ≤ M`, then the image of `K` under
`z ↦ v^{-1/2} z(v, ·)` is a tight Borel probability measure on `ℓ^∞(𝓕)` whose marginals are the
centered Gaussian laws with covariance `Pfg − PfPg` (Brownian scaling,
`v^{-1} (v ∧ v) = 1`). -/
theorem IsKieferMullerLaw.map_timeSliceLInf [IsProbabilityMeasure P]
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}
    (h : IsKieferMullerLaw P M K) (v : Set.Icc (0 : ℝ) M) (hv : 0 < (v : ℝ)) :
    IsProbabilityMeasure (K.map (timeSliceLInf v)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ K.map (timeSliceLInf v) C) ∧
      ∀ k (φ : Fin k → 𝓕), (K.map (timeSliceLInf v)).map (coordVec φ) =
        multivariateGaussian 0 (Matrix.of fun j l => cov[(φ j : 𝒳 → ℝ), (φ l : 𝒳 → ℝ); P]) := by
  have := h.1
  have hc := continuous_timeSliceLInf (𝓕 := 𝓕) v
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance,
    isTight_map_of_continuous h.2.1 hc, fun k φ => ?_⟩
  set c : Fin k → Set.Icc (0 : ℝ) M × 𝓕 := fun j => (v, φ j) with hcdef
  have hcomp : coordVec φ ∘ timeSliceLInf (𝓕 := 𝓕) v =
      (fun w => (√(v : ℝ))⁻¹ • w) ∘ coordVec c := by
    funext z
    ext j
    rfl
  have hpsd := posSemidef_kieferMullerCov (P := P) (fun j => ((c j).1 : ℝ))
    (fun j => (c j).1.2.1) (fun j => ((c j).2 : 𝒳 → ℝ)) (fun j => hf2 _ (c j).2.2)
  rw [Measure.map_map (continuous_coordVec φ).measurable hc.measurable, hcomp,
    ← Measure.map_map (continuous_const_smul _).measurable (continuous_coordVec c).measurable,
    h.2.2 k c, multivariateGaussian_map_const_smul hpsd]
  congr 1
  ext j l
  simp only [Matrix.smul_apply, Matrix.of_apply, kieferMullerCov, smul_eq_mul, hcdef, min_self,
    inv_pow, Real.sq_sqrt hv.le, covariance]
  rw [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]

/-- The law of `v^{-1/2} ℤ(v, ·)` under the Kiefer–Müller law witnesses that `𝓕` is
pre-Gaussian (`IsPreGaussian`, §2.1.2, p. 138), for any `0 < v ≤ M`. -/
theorem IsKieferMullerLaw.isPreGaussian [IsProbabilityMeasure P]
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}
    (h : IsKieferMullerLaw P M K) (v : Set.Icc (0 : ℝ) M) (hv : 0 < (v : ℝ)) :
    IsPreGaussian P 𝓕 :=
  ⟨_, h.map_timeSliceLInf hf2 v hv⟩

/-- **The law of `v^{-1/2} ℤ(v, ·)` does not depend on `v`**: it is the unique tight Borel law
with the Brownian-bridge marginals (Lemma 1.5.3). For a tight law `LG` on `ℓ^∞(𝓕)` with those
marginals and `0 < v ≤ M`, `K ∘ (v^{-1/2} z(v, ·))⁻¹ = LG`. -/
theorem IsKieferMullerLaw.map_timeSliceLInf_eq [IsProbabilityMeasure P]
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}
    (h : IsKieferMullerLaw P M K) (v : Set.Icc (0 : ℝ) M) (hv : 0 < (v : ℝ))
    {LG : Measure (LInf 𝓕)} [IsProbabilityMeasure LG]
    (hLGt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ LG C)
    (hLGm : ∀ k (φ : Fin k → 𝓕), LG.map (coordVec φ) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[(φ j : 𝒳 → ℝ), (φ l : 𝒳 → ℝ); P])) :
    K.map (timeSliceLInf v) = LG := by
  obtain ⟨hp, ht, hm⟩ := h.map_timeSliceLInf hf2 v hv
  exact measure_eq_of_map_coordVec_eq_of_isTight ht hLGt fun k φ => (hm k φ).trans (hLGm k φ).symm

/-- **`ν^{-1/2} ℤ(ν, ·)` is a Brownian bridge for `ν` independent of `ℤ`** (proof of
Theorem 3.6.1, p. 488), in iterated-integral form: if `K` is the Kiefer–Müller law on
`[0, M] × 𝓕`, `ρ` a probability law on `(0, M]` (the law of `ν`), and `LG` the tight law with the
Brownian-bridge marginals, then `∫ (∫ f(v^{-1/2} z(v, ·)) dK(z)) dρ(v) = ∫ f dLG` for every
bounded continuous `f` on `ℓ^∞(𝓕)`. The inner integral does not depend on `v`
(`IsKieferMullerLaw.map_timeSliceLInf_eq`), so no joint measurability in `(z, v)` is needed. -/
theorem IsKieferMullerLaw.integral_integral_timeSliceLInf [IsProbabilityMeasure P]
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}
    (h : IsKieferMullerLaw P M K) (ρ : Measure (Set.Ioc (0 : ℝ) M)) [IsProbabilityMeasure ρ]
    {LG : Measure (LInf 𝓕)} [IsProbabilityMeasure LG]
    (hLGt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ LG C)
    (hLGm : ∀ k (φ : Fin k → 𝓕), LG.map (coordVec φ) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[(φ j : 𝒳 → ℝ), (φ l : 𝒳 → ℝ); P]))
    (f : LInf 𝓕 →ᵇ ℝ) :
    ∫ v, (∫ z, f (timeSliceLInf ⟨(v : ℝ), Set.Ioc_subset_Icc_self v.2⟩ z) ∂K) ∂ρ =
      ∫ w, f w ∂LG := by
  have e : ∀ v : Set.Ioc (0 : ℝ) M,
      ∫ z, f (timeSliceLInf ⟨(v : ℝ), Set.Ioc_subset_Icc_self v.2⟩ z) ∂K = ∫ w, f w ∂LG := by
    intro v
    rw [← integral_map (continuous_timeSliceLInf _).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
      h.map_timeSliceLInf_eq hf2 _ v.2.1 hLGt hLGm]
  simp_rw [e]
  rw [integral_const, probReal_univ, one_smul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- **`v^{-1/2} ℤ(v, ·)` has the limit law of the empirical process** (proof of Theorem 3.6.1,
p. 488): under the hypotheses of the library's Theorem 2.12.1, if `𝔾ₙ ⇝ LG` in `ℓ^∞(𝓕)`
(`empProcLInfOf`), `K` is the Kiefer–Müller law on `[0, M] × 𝓕` and `0 < v ≤ M`, then the law
of `v^{-1/2} z(v, ·)` under `K` is `LG`. Proof: `LG` is the image of the Kiefer–Müller law on
`[0, 1] × 𝓕` under `z ↦ z(1, ·)` (Theorem 2.12.1,
`exists_weakConv_empProcLInfOf_of_seqEmpProcLInf`),
and both laws are tight with the Brownian-bridge marginals. -/
theorem map_timeSliceLInf_eq_of_weakConv_empProcLInfOf [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖)
    {LG : Measure (LInf 𝓕)} [IsProbabilityMeasure LG]
    (hLG : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P
      (isPointwiseCenteredBounded_of_envelope hGi hG) (fun i : Fin n => X i ω)) atTop LG)
    {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hK : IsKieferMullerLaw P M K)
    (v : Set.Icc (0 : ℝ) M) (hv : 0 < (v : ℝ)) :
    K.map (timeSliceLInf v) = LG := by
  obtain ⟨L, hLp, hLt, hL, -⟩ :=
    exists_weakConv_seqEmpProcLInf hX hind hlaw hFm hGi hG hf2 hnet haec hsep
  have hL1 := isKieferMullerLaw_of_weakConv_seqEmpProcLInf hX hind hlaw hFm hGi hG hf2 hnet
    haec hsep hL
  obtain ⟨-, -, hw⟩ := exists_weakConv_empProcLInfOf_of_seqEmpProcLInf hGi hG hLt hL
  have : IsProbabilityMeasure (L.map (restrictOneLInf (T := 𝓕))) :=
    (Measure.isProbabilityMeasure_map_iff continuous_restrictOneLInf.aemeasurable).2
      inferInstance
  have hLGeq : L.map restrictOneLInf = LG := hw.unique hLG
  have hone : (restrictOneLInf : LInf (Set.Icc (0 : ℝ) 1 × 𝓕) → LInf 𝓕) =
      timeSliceLInf (1 : Set.Icc (0 : ℝ) 1) := by
    funext z
    ext f
    simp [timeSliceLInf_apply]
  obtain ⟨-, hLGt, hLGm⟩ := hL1.map_timeSliceLInf hf2 (1 : Set.Icc (0 : ℝ) 1) one_pos
  rw [← hone, hLGeq] at hLGt hLGm
  exact hK.map_timeSliceLInf_eq hf2 v hv hLGt hLGm

end TimeSlice

/-! ### Non-vacuity: half-lines on `ℝ` -/

section Examples

/-- The rational half-line indicators `1{x ≥ q}` (`ratHalfLineClass`) satisfy, for every law
`Q` on `ℝ` and on the canonical space, every hypothesis of the library's Theorem 2.12.1
(`exists_weakConv_seqEmpProcLInf`) other than the envelope (`ratHalfLineClass_le_one` gives the
envelope `1`): measurability, membership in `L₂(Q)`, total boundedness in `L₂(Q)`, asymptotic
`L₂(Q)`-equicontinuity and pointwise separability. -/
theorem ratHalfLineClass_seqDonsker_hypotheses (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (∀ f ∈ ratHalfLineClass, Measurable f) ∧ (∀ f ∈ ratHalfLineClass, MemLp f 2 Q) ∧
    (∀ ε : ℝ, 0 < ε → ∃ S : Finset (ℝ → ℝ), (S : Set (ℝ → ℝ)) ⊆ ratHalfLineClass ∧
      ∀ f ∈ ratHalfLineClass, ∃ g ∈ S, eLpNorm (f - g) 2 Q < ENNReal.ofReal ε) ∧
    (∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw Q {ω | ∃ f ∈ ratHalfLineClass, ∃ g ∈ ratHalfLineClass,
        eLpNorm (f - g) 2 Q < ENNReal.ofReal δ ∧
        x < |empProc Q (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η) ∧
    IsPointwiseSeparable Q ratHalfLineClass ratHalfLineClass := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hJ : l2BracketingIntegral Q 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  obtain ⟨h2, hnet, haec⟩ := isDonskerL2_of_l2Bracketing hm hJ
  exact ⟨hm, h2, hnet, haec, isPointwiseSeparable_of_forall subset_rfl
    (Set.countable_range _) fun f hf => ⟨fun _ => f, fun _ => hf, by simp,
      fun _ => tendsto_const_nhds⟩⟩

/-- **Non-vacuity of Theorem 3.6.2 for real `M` with a data-dependent `ν`**: for every law `Q`
on `ℝ` and the class `ratHalfLineClass`, a Kiefer–Müller law `K` on `[0, 3/2] × 𝓕` exists and,
for `ν = min(max(X₀, 1), 3/2)` (a function of the first observation, with values in
`[1, 3/2] ⊆ (0, 3/2]`) and `νₙ = ν + 1/(n+1)`, `(ℤₙ, νₙ) ⇝ K ⊗ (Q^∞ ∘ ν⁻¹)`: the limit
process is independent of `ν` although `ν` is a function of the data (mixing). -/
example (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) (3 / 2) × ratHalfLineClass)),
      IsKieferMullerLaw Q (3 / 2) K ∧
      WeakConv (fun _ : ℕ => canonLaw Q)
        (fun n ω => (seqEmpProcLInfReal Q ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (3 / 2) n (fun i => canonSample i ω),
          min (max (ω 0) 1) (3 / 2) + 1 / ((n : ℝ) + 1))) atTop
        (K.prod ((canonLaw Q).map fun ω => min (max (ω 0) 1) (3 / 2))) := by
  obtain ⟨hm, h2, hnet, haec, hsep⟩ := ratHalfLineClass_seqDonsker_hypotheses Q
  have : Nonempty ratHalfLineClass := ⟨⟨_, Set.mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨K, hK⟩ := exists_isKieferMullerLaw measurable_canonSample (iIndepFun_canonSample Q)
    (map_canonSample Q) hm ((memLp_const (1 : ℝ)).integrable one_le_two)
    ratHalfLineClass_le_one h2 hnet haec hsep (3 / 2)
  have hν : Measurable fun ω : ℕ → ℝ => min (max (ω 0) 1) (3 / 2) :=
    ((measurable_pi_apply 0).max measurable_const).min measurable_const
  refine ⟨K, hK, weakConv_seqEmpProcLInfReal_prodMk measurable_canonSample
    (iIndepFun_canonSample Q) (map_canonSample Q) hm _ _ h2 hnet haec hsep (3 / 2) hK hν ?_⟩
  have hc : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.1 hc) ε hε] with n hn
  have : {ω : ℕ → ℝ | ε < dist (min (max (ω 0) 1) (3 / 2) + 1 / ((n : ℝ) + 1))
      (min (max (ω 0) 1) (3 / 2))} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => not_lt.2 hn.le ?_
    have e : dist (min (max (ω 0) 1) (3 / 2) + 1 / ((n : ℝ) + 1))
        (min (max (ω 0) 1) (3 / 2)) = dist (1 / ((n : ℝ) + 1)) 0 := by
      simp only [Real.dist_eq, add_sub_cancel_left, sub_zero]
    exact e ▸ hω
  rw [this, measure_empty]

/-- **Non-vacuity of the mixture identity** (`IsKieferMullerLaw.integral_integral_timeSliceLInf`)
for `ratHalfLineClass`: with `K` the Kiefer–Müller law on `[0, 3/2] × 𝓕`, `LG` the law of
`ℤ(1, ·)` under `K` (a tight law with the Brownian-bridge marginals), and `ρ` the law of an
independent `ν` uniform on the two points `{1/2, 3/2}`,
`∫∫ f(v^{-1/2} z(v, ·)) dK(z) dρ(v) = ∫ f dLG` for every bounded continuous `f`. -/
example (Q : Measure ℝ) [IsProbabilityMeasure Q] (f : LInf ratHalfLineClass →ᵇ ℝ) :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) (3 / 2) × ratHalfLineClass)),
      IsKieferMullerLaw Q (3 / 2) K ∧
      ∫ v, (∫ z, f (timeSliceLInf ⟨(v : ℝ), Set.Ioc_subset_Icc_self v.2⟩ z) ∂K)
          ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (⟨1 / 2, by norm_num, by norm_num⟩ :
            Set.Ioc (0 : ℝ) (3 / 2)) + (1 / 2 : ℝ≥0∞) • Measure.dirac
              (⟨3 / 2, by norm_num, le_rfl⟩ : Set.Ioc (0 : ℝ) (3 / 2))) =
        ∫ w, f w ∂(K.map (timeSliceLInf ⟨1, zero_le_one, by norm_num⟩)) := by
  obtain ⟨hm, h2, hnet, haec, hsep⟩ := ratHalfLineClass_seqDonsker_hypotheses Q
  have : Nonempty ratHalfLineClass := ⟨⟨_, Set.mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨K, hK⟩ := exists_isKieferMullerLaw measurable_canonSample (iIndepFun_canonSample Q)
    (map_canonSample Q) hm ((memLp_const (1 : ℝ)).integrable one_le_two)
    ratHalfLineClass_le_one h2 hnet haec hsep (3 / 2)
  obtain ⟨hp, ht, hmarg⟩ := hK.map_timeSliceLInf h2 ⟨1, zero_le_one, by norm_num⟩ one_pos
  have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (⟨1 / 2, by norm_num,
      by norm_num⟩ : Set.Ioc (0 : ℝ) (3 / 2)) + (1 / 2 : ℝ≥0∞) • Measure.dirac
        (⟨3 / 2, by norm_num, le_rfl⟩ : Set.Ioc (0 : ℝ) (3 / 2))) := by
    constructor
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  exact ⟨K, hK, hK.integral_integral_timeSliceLInf h2 _ ht hmarg f⟩

/-- **Non-vacuity of `map_timeSliceLInf_eq_of_weakConv_empProcLInfOf`** for `ratHalfLineClass`:
the empirical process `𝔾ₙ` converges weakly to some law `LG`, and for the Kiefer–Müller law `K`
on `[0, 3/2] × 𝓕` the law of `(1/2)^{-1/2} ℤ(1/2, ·)` is `LG`. -/
example (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∃ LG : Measure (LInf ratHalfLineClass), WeakConv (fun _ : ℕ => canonLaw Q)
      (fun n ω => empProcLInfOf Q (isPointwiseCenteredBounded_of_envelope
        ((memLp_const (1 : ℝ)).integrable one_le_two) ratHalfLineClass_le_one)
        (fun i : Fin n => canonSample i ω)) atTop LG ∧
      ∃ K : Measure (LInf (Set.Icc (0 : ℝ) (3 / 2) × ratHalfLineClass)),
        IsKieferMullerLaw Q (3 / 2) K ∧
        K.map (timeSliceLInf ⟨1 / 2, by norm_num, by norm_num⟩) = LG := by
  obtain ⟨hm, h2, hnet, haec, hsep⟩ := ratHalfLineClass_seqDonsker_hypotheses Q
  have : Nonempty ratHalfLineClass := ⟨⟨_, Set.mem_range_self (0 : ℚ)⟩⟩
  have hGi := (memLp_const (1 : ℝ)).integrable (μ := Q) one_le_two
  obtain ⟨L, hLp, hLt, hL, -⟩ := exists_weakConv_seqEmpProcLInf measurable_canonSample
    (iIndepFun_canonSample Q) (map_canonSample Q) hm hGi ratHalfLineClass_le_one h2 hnet haec
    hsep
  obtain ⟨hLGp, -, hw⟩ :=
    exists_weakConv_empProcLInfOf_of_seqEmpProcLInf hGi ratHalfLineClass_le_one hLt hL
  obtain ⟨K, hK⟩ := exists_isKieferMullerLaw measurable_canonSample (iIndepFun_canonSample Q)
    (map_canonSample Q) hm hGi ratHalfLineClass_le_one h2 hnet haec hsep (3 / 2)
  exact ⟨_, hw, K, hK, map_timeSliceLInf_eq_of_weakConv_empProcLInfOf measurable_canonSample
    (iIndepFun_canonSample Q) (map_canonSample Q) hm hGi ratHalfLineClass_le_one h2 hnet haec
    hsep hw hK _ (by norm_num)⟩

end Examples

end EmpiricalProcess
