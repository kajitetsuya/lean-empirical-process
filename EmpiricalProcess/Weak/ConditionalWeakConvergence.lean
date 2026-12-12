/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.InProbability
import EmpiricalProcess.Bootstrap.AlmostSure
import EmpiricalProcess.Bootstrap.Donsker
import EmpiricalProcess.Weak.WeakConvergence
import EmpiricalProcess.Outer.InnerCoverFubini
import EmpiricalProcess.Weak.OuterConvergence

/-!
# Conditional weak convergence (§1.13)

van der Vaart and Wellner (2023), §1.13, pp. 76–81.

## The library's model of a conditional law

The book defines conditional weak convergence of Borel maps `Xₙ` given sub σ-fields `𝓑ₙ` through
the bounded Lipschitz distance between "the conditional law `L(Xₙ | 𝓑ₙ)`" and a limit `L`
(p. 76). A supremum over the uncountable class `BL₁` of conditional expectations depends on the
chosen versions, so a conditional *law* (a family of measures, one for each `ω`) is needed for
the definition to be meaningful. The library therefore states everything for an arbitrary
**random law** `κ : ι → Ω → Measure D` (no measurability in `ω` is assumed; probabilities of
events in `ω` are outer probabilities, the library's convention), and links it to the book's
setting by the hypothesis that `κ i` is a version of the conditional law of `X i` given `m i`
(`condWeakConvOuterProb_iff_condExp`). Such versions exist when the sample space is standard
Borel (`condExpKernel_map_ae_eq`). The library's bootstrap fits the random-law form with
`κ n ω = bootLawLInf hG (X₀(ω), …, X_{n−1}(ω))`, the law of `Ĝₙ(ω, ·)` under uniform weights, i.e.
the book's `E_M` form (`condBLDist_bootProcLInf`); that it is a version of the conditional law
given the data on `Ω × (Fin n → Fin n)` (a Fubini argument) is not proved here.

The book's form of Chapters 2.9 and 3.7, `sup_{h ∈ BL₁} |E_M h(X̂ₙ) − E h(X)|` (Chapter 2.9
writes `E_ξ`) for maps `X̂ₙ(ω, w)` of the data `ω` and independent weights `w` on a product
space, is `condBLDist`; its two clauses (Theorems 2.9.6, 2.9.7, 3.7.1 (iii), 3.7.2 (iii),
pp. 271, 273, 494) are
`ProdCondWeakConvOuterProb` and `ProdCondWeakConvOuterAS`. `ProdCondWeakConvOuterAS` is
established for the Efron bootstrap (`prodCondWeakConvOuterAS_bootProcLInf`,
`Bootstrap/AlmostSureOuter.lean`) and for the exchangeable bootstrap
(`prodCondWeakConvOuterAS_exchProc`, `Statistics/ExchangeableBootstrapOuterAS.lean`).

## Numbered items of §1.13

* Definition (p. 76, unnumbered): `CondWeakConvOuterProb` (in outer probability) and
  `CondWeakConvOuterAS` (almost uniformly, as in the book; for sequences equivalent to `→as*`
  by Lemma 1.9.2 (iii), `condWeakConvOuterAS_iff_tendstoOuterAS`).
* **Theorem 1.13.1** (p. 76): (i) ⇔ (ii) in `condWeakConvOuterProb_iff_forall_lipschitz`, for
  random laws, any filter, and a tight limit `L`; the book's form with conditional expectations
  is `condWeakConvOuterProb_iff_condExp`; Polish `D`: `condWeakConvOuterProb_iff_condExp_polish`.
  Statements (iii)–(vi) for `D = ℝᵏ` (for Markov kernels) are in
  `Weak.ConditionalCriteriaEuclidean` ((vi) in the book's form:
  `condWeakConvOuterProb_of_tendstoOuterProb_laplace_of_integrable`,
  `Weak.ConditionalLaplaceOrthant`), through the reduction
  `condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae` there (generalizing
  `condWeakConvOuterProb_of_tendstoOuterProb_functionals`, `Weak.ConditionalCriteria`).
* **Lemma 1.13.2** (p. 78): `CondWeakConvOuterProb.tendsto_integral_mul` gives the convergence
  `∫∫ f dκₙ(ω) Z(ω) dμ → ∫ f dL ∫ Z dμ` for bounded **Lipschitz** `f`; the extension to all of
  `C_b(D)` for Markov kernels is `CondWeakConvOuterProb.tendsto_integral_mul_of_kernel`
  (`Weak.ConditionalKernelConvergence`).
* **Lemma 1.13.4 (ii)** (Hoeffding's trick, p. 79) is in `Weak.ConditionalMore`
  (`condWeakConvOuterProb_of_tendsto_integral_mul_self`, `condWeakConvOuterProb_of_weakConv_prod`).
  The first step of Lemma 1.13.4 (i) is `CondWeakConvOuterProb.tendsto_integral_mul_integral`
  (`E[∫ f dκₙ · ∫ g dκ₂ₙ] → ∫ f dL₁ · ∫ g dL₂`); Lemma 1.13.4 (i) itself, with display
  (1.13.3) as a moment identity, and the closing equivalence are in `Weak.ConditionalHoeffding`
  (`weakConv_prod_of_condWeakConvOuterProb`, `condWeakConvOuterProb_iff_weakConv_prod`).
* No conditional continuous mapping theorem appears in §1.13 (the conditional delta method is
  §3.10.3); none is formalized here.
* Helpers: `TendstoOuterProb.mul`, `tendstoOuterProb_const`, `TendstoOuterProb.tendsto_integral`
  (bounded convergence in outer probability), `tendstoOuterProb_congr_ae`.
* **Example 1.13.5** (random projection, p. 80): `p = 1` in `Weak.RandomProjectionLimit`, every
  `p` in `Weak.RandomProjectionGeneral`. **Problem 1.13.2 (i)–(ii)** (general random covariance
  matrices) is in `Weak.GaussianCovarianceMixture`, Problem 1.13.2 (iii) (partitioned random
  covariances) in `Weak.GaussianCovarianceBlocks`, Problem 1.13.1 in
  `Weak.ConditionalIndependenceTrick`.
* **Problem 1.13.3** (p. 81): bypassed. The proof of Theorem 1.13.1 uses instead
  `exists_finset_BL1_approx`, which gives the radius `δ` explicitly (from a finite net of `K`)
  and needs neither the Arzelà–Ascoli theorem nor the Lipschitz extension of Dudley (1989).

## Further results (the library's own)

* Relations between the modes: `CondWeakConvOuterAS.condWeakConvOuterProb`,
  `condWeakConvOuterProb_iff_subseq` (Lemma 1.9.2 (i), (ii)), `CondWeakConvOuterAS.ae_tendsto`,
  `condWeakConvOuterAS_of_ae_tendsto` (with measurability, p. 55).
* `condBLDist_eq_dBL`: the product-space form equals `d_BL` of the law of the section.
* `asymptoticallyMeasurable_of_measurable`, `asymptoticallyMeasurable_of_weakConv`: the two
  routes to the second clause of `ProdCondWeakConvOuterProb`.
* Bootstrap: `bootstrap_condWeakConvOuterProb` and `..._of_donsker` (the first clause of
  Theorem 3.7.1 (iii) in the book's form) and `bootstrap_tendstoAS_condBLDist` and
  `..._of_donsker` (the a.e. form of the first clause of Theorem 3.7.2 (iii)). Both clauses of
  Theorem 3.7.2 (iii) in the book's modes are `prodCondWeakConvOuterAS_bootProcLInf`
  (`Bootstrap/AlmostSureOuter.lean`); the in-probability form with both clauses, including
  unconditional asymptotic measurability on the product space, is
  `prodCondWeakConvOuterProb_bootProcLInf` (`Bootstrap/InProbabilityJoint.lean`), under the
  hypotheses of Theorem 3.7.2 (square-integrable envelope); Theorem 3.7.1 (iii) under the
  Donsker property with an integrable envelope (no `L₂` envelope) is
  `prodCondWeakConvOuterProb_bootProcLInf_of_integrable` (`Bootstrap/DonskerOnly.lean`).
* `condWeakConvOuterAS_iff_tendstoOuterAS` (sequences: almost uniform ⇔ `→as*`) and
  `isTightMeasureSet_singleton_of_le` (from the library's tightness form of Lemma 1.3.2).

## Deviations

* One sample space `Ω` for all `n` (the book allows `(Ωₙ, 𝓐ₙ, Pₙ)` in Theorem 1.13.1); this is
  the setting of the bootstrap and of `TendstoOuterProb`.
* Theorem 1.13.1 (ii) ⇒ (i) assumes `L` tight (`IsTightMeasureSet {L}`). The book assumes `L`
  separable and passes to the completion of `D`; that reduction, and with it the book's
  separable form on an arbitrary metric space, is in `Weak.ConditionalCompletion`
  (`condWeakConvOuterProb_iff_forall_lipschitz_of_isSeparable_limit`). For complete `D` see
  `Weak.SeparableLimits` (Ulam's theorem, `isTightMeasureSet_singleton_of_isSeparable`), and
  Polish `D` is covered by Mathlib's `isTightMeasureSet_singleton`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

theorem abs_dBL {B : Type*} [PseudoMetricSpace B] [MeasurableSpace B] (μ ν : Measure B) :
    |dBL μ ν| = dBL μ ν :=
  abs_of_nonneg (dBL_nonneg μ ν)

/-- Outer-probability convergence is unchanged by replacing each map by an a.e. equal one. -/
theorem tendstoOuterProb_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*}
    [PseudoMetricSpace E] {ι : Type*} {l : Filter ι} {X Y : ι → Ω → E} {X₀ : Ω → E}
    (h : ∀ i, X i =ᵐ[μ] Y i) : TendstoOuterProb μ X l X₀ ↔ TendstoOuterProb μ Y l X₀ := by
  have hs : ∀ ε : ℝ, ∀ i, μ {ω | ε < dist (X i ω) (X₀ ω)} = μ {ω | ε < dist (Y i ω) (X₀ ω)} :=
    fun ε i => measure_congr <| (h i).mono fun ω hω => by
      change (ε < dist (X i ω) (X₀ ω)) = (ε < dist (Y i ω) (X₀ ω))
      rw [hω]
  exact ⟨fun H ε hε => (H ε hε).congr fun i => hs ε i,
    fun H ε hε => (H ε hε).congr fun i => (hs ε i).symm⟩

/-! ### Definitions -/

section Defs

variable {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
  {ι : Type*}

/-- **Conditional weak convergence in outer probability** (§1.13, p. 76): the random laws
`κ i ω` (in the book, versions of the conditional laws `L(Xₙ | 𝓑ₙ)`) converge to `L` if
`d_BL(κ i, L) →P* 0`. The book's definition is the case `κ i ω = L(Xₙ | 𝓑ₙ)(ω)`, `l = atTop`;
see `condWeakConvOuterProb_iff_condExp`. -/
def CondWeakConvOuterProb (μ : Measure Ω) (κ : ι → Ω → Measure D) (l : Filter ι)
    (L : Measure D) : Prop :=
  TendstoOuterProb μ (fun i ω => dBL (κ i ω) L) l fun _ => 0

/-- **Conditional weak convergence almost uniformly** (§1.13, p. 76, "for almost uniform
convergence we replace the convergence in this display appropriately"): `d_BL(κ i, L) → 0`
almost uniformly (Definition 1.9.1 (ii)). This is meaningful for nets; for sequences it is
equivalent to `d_BL(κ n, L) →as* 0` (Lemma 1.9.2 (iii), `condWeakConvOuterAS_iff_tendstoOuterAS`),
the form used in Theorems 2.9.7 and 3.7.2. -/
def CondWeakConvOuterAS (μ : Measure Ω) (κ : ι → Ω → Measure D) (l : Filter ι)
    (L : Measure D) : Prop :=
  TendstoAlmostUniformly μ (fun i ω => dBL (κ i ω) L) l fun _ => 0

variable {μ : Measure Ω} {κ : ι → Ω → Measure D} {l : Filter ι} {L : Measure D}

theorem condWeakConvOuterProb_iff : CondWeakConvOuterProb μ κ l L ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ {ω | ε < dBL (κ i ω) L}) l (𝓝 0) := by
  simp only [CondWeakConvOuterProb, TendstoOuterProb, Real.dist_eq, sub_zero, abs_dBL]

/-- For sequences, almost uniform conditional weak convergence is `d_BL(κ n, L) →as* 0`
(Lemma 1.9.2 (iii)). -/
theorem condWeakConvOuterAS_iff_tendstoOuterAS [IsFiniteMeasure μ] {κ : ℕ → Ω → Measure D} :
    CondWeakConvOuterAS μ κ atTop L ↔
      TendstoOuterAS μ (fun n ω => dBL (κ n ω) L) atTop fun _ => 0 :=
  tendstoOuterAS_iff_tendstoAlmostUniformly.symm

/-- Lemmas 1.9.2 (i) and 1.9.3 (ii) for conditional weak convergence, for any filter: almost
uniform conditional weak convergence implies conditional weak convergence in outer
probability. -/
theorem CondWeakConvOuterAS.condWeakConvOuterProb (h : CondWeakConvOuterAS μ κ l L) :
    CondWeakConvOuterProb μ κ l L :=
  TendstoAlmostUniformly.tendstoOuterProb h

/-- Lemma 1.9.2 (ii) for conditional weak convergence (used in the proof of Theorem 1.13.1,
p. 77): conditional weak convergence in outer probability holds iff every subsequence has a
further subsequence along which it holds outer almost surely. -/
theorem condWeakConvOuterProb_iff_subseq [IsFiniteMeasure μ] {κ : ℕ → Ω → Measure D} :
    CondWeakConvOuterProb μ κ atTop L ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ CondWeakConvOuterAS μ (fun n => κ (φ (ψ n))) atTop L := by
  simp only [condWeakConvOuterAS_iff_tendstoOuterAS]
  exact tendstoOuterProb_iff_subseq

/-- For a countable index set, almost uniform conditional weak convergence gives
`d_BL(κ i(ω), L) → 0` for almost every `ω`. -/
theorem CondWeakConvOuterAS.ae_tendsto [IsFiniteMeasure μ] [Countable ι]
    (h : CondWeakConvOuterAS μ κ l L) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (κ i ω) L) l (𝓝 0) :=
  (TendstoAlmostUniformly.tendstoOuterAS h).tendstoAS

/-- For sequences, almost sure convergence of `d_BL(κ n, L)` to zero with measurable
`ω ↦ d_BL(κ n(ω), L)` gives almost uniform (equivalently outer almost sure) conditional weak
convergence (p. 55 and Lemma 1.9.2 (iii)). -/
theorem condWeakConvOuterAS_of_ae_tendsto [IsFiniteMeasure μ] {κ : ℕ → Ω → Measure D}
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (κ n ω) L) atTop (𝓝 0))
    (hm : ∀ n, Measurable fun ω => dBL (κ n ω) L) : CondWeakConvOuterAS μ κ atTop L :=
  condWeakConvOuterAS_iff_tendstoOuterAS.2 <|
    TendstoAS.tendstoOuterAS_of_measurable h fun i => (hm i).edist measurable_const

end Defs

/-! ### The product-space form of Chapters 2.9 and 3.7 -/

section Product

variable {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]

/-- `sup_{h ∈ BL₁} |E_M h(Y(ω, ·)) − ∫ h dL|`: the bounded Lipschitz distance between the law of
`w ↦ Y ω w` under the weight measure `ν` and `L`, written as in Theorems 2.9.6 (p. 271, where
the weight expectation is written `E_ξ`) and 3.7.1 (iii) (p. 494), with `E_M` the integral over
the weights for fixed data `ω`. `∫` is Mathlib's Bochner integral: if the section
`w ↦ h(Y ω w)` is not a.e.-strongly measurable, `E_M h` takes the junk value `0`; for
measurable sections see `condBLDist_eq_dBL`. -/
noncomputable def condBLDist {W : Type*} [MeasurableSpace W] (ν : Measure W) (Y : Ω → W → D)
    (L : Measure D) (ω : Ω) : ℝ :=
  ⨆ h : BL1 D, |∫ w, (h : D → ℝ) (Y ω w) ∂ν - ∫ x, (h : D → ℝ) x ∂L|

omit [MeasurableSpace Ω] in
/-- When the section `Y ω` is measurable, `condBLDist` is `d_BL` of the law of `Y ω`. -/
theorem condBLDist_eq_dBL [OpensMeasurableSpace D] {W : Type*} [MeasurableSpace W]
    {ν : Measure W} {Y : Ω → W → D} {ω : Ω} (hY : AEMeasurable (Y ω) ν) (L : Measure D) :
    condBLDist ν Y L ω = dBL (ν.map (Y ω)) L := by
  unfold condBLDist dBL
  refine iSup_congr fun h => ?_
  rw [integral_map hY h.2.2.continuous.aestronglyMeasurable]

variable {ι : Type*} {W : ι → Type*} [∀ i, MeasurableSpace (W i)]

/-- **Conditional weak convergence in outer probability, product-space form** (Theorems 2.9.6,
p. 271, and 3.7.1 (iii), p. 494): `sup_{h ∈ BL₁} |E_M h(Ŷᵢ) − E h(X)| →P* 0` and `Ŷᵢ` is
asymptotically measurable as a map of the data and the weights jointly, on the product of the
data space `(Ω, μ)` and the weight space `(W i, ν i)`. -/
def ProdCondWeakConvOuterProb (μ : Measure Ω) (ν : ∀ i, Measure (W i)) (Y : ∀ i, Ω → W i → D)
    (l : Filter ι) (L : Measure D) : Prop :=
  TendstoOuterProb μ (fun i ω => condBLDist (ν i) (Y i) L ω) l (fun _ => 0) ∧
    AsymptoticallyMeasurable (Ω := fun i => Ω × W i) (fun i => μ.prod (ν i))
      (fun i p => Y i p.1 p.2) l

/-- **Conditional weak convergence outer almost surely, product-space form** (Theorems 2.9.7,
p. 273, and 3.7.2 (iii), p. 494): `sup_{h ∈ BL₁} |E_M h(Ŷᵢ) − E h(X)| → 0` almost uniformly
(for sequences the book's `→as*`, Lemma 1.9.2 (iii)), and for every
`h ∈ BL₁`, `E_M h(Ŷᵢ)* − E_M h(Ŷᵢ)_* → 0` almost surely, where `*` and `_*` are the measurable
cover and minorant with respect to data and weights jointly. Encoding (the library's own): the
covers are those of the `[0, 2]`-valued map `h(Ŷᵢ) + 1` (`measurableCover`,
`measurableMinorant` are `[0, ∞]`-valued); the shift cancels in the difference, and the
truncated subtraction of `[0, ∞]` agrees with the real one almost surely when `μ` and the
`ν i` are probability (σ-finite) measures and `ι` is countable: the minorant is below the
cover `μ ⊗ νᵢ`-almost everywhere, hence, by Fubini, `νᵢ`-almost everywhere for `μ`-almost
every `ω`. The book uses this mode only for sequences. -/
def ProdCondWeakConvOuterAS (μ : Measure Ω) (ν : ∀ i, Measure (W i)) (Y : ∀ i, Ω → W i → D)
    (l : Filter ι) (L : Measure D) : Prop :=
  TendstoAlmostUniformly μ (fun i ω => condBLDist (ν i) (Y i) L ω) l (fun _ => 0) ∧
    ∀ h ∈ BL1 D, ∀ᵐ ω ∂μ, Tendsto (fun i =>
      (∫⁻ w, measurableCover (μ.prod (ν i))
        (fun p => ENNReal.ofReal (h (Y i p.1 p.2) + 1)) (ω, w) ∂ν i) -
      ∫⁻ w, measurableMinorant (μ.prod (ν i))
        (fun p => ENNReal.ofReal (h (Y i p.1 p.2) + 1)) (ω, w) ∂ν i) l (𝓝 0)

variable [OpensMeasurableSpace D] {μ : Measure Ω} {ν : ∀ i, Measure (W i)}
  {Y : ∀ i, Ω → W i → D} {l : Filter ι} {L : Measure D}

/-- With measurable sections, the first clause of `ProdCondWeakConvOuterProb` is conditional
weak convergence in outer probability of the laws `(ν i).map (Y i ω)`. -/
theorem prodCondWeakConvOuterProb_iff (hY : ∀ i ω, AEMeasurable (Y i ω) (ν i)) :
    ProdCondWeakConvOuterProb μ ν Y l L ↔
      CondWeakConvOuterProb μ (fun i ω => (ν i).map (Y i ω)) l L ∧
        AsymptoticallyMeasurable (Ω := fun i => Ω × W i) (fun i => μ.prod (ν i))
          (fun i p => Y i p.1 p.2) l := by
  have : (fun i ω => condBLDist (ν i) (Y i) L ω) = fun i ω => dBL ((ν i).map (Y i ω)) L :=
    funext fun i => funext fun ω => condBLDist_eq_dBL (hY i ω) L
  rw [ProdCondWeakConvOuterProb, this]
  rfl

/-- The second clause of `ProdCondWeakConvOuterProb` holds trivially for jointly measurable
maps (outer and inner expectations are then integrals). -/
theorem asymptoticallyMeasurable_of_measurable [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (ν i)]
    (hY : ∀ i, Measurable fun p : Ω × W i => Y i p.1 p.2) :
    AsymptoticallyMeasurable (Ω := fun i => Ω × W i) (fun i => μ.prod (ν i))
      (fun i p => Y i p.1 p.2) l := by
  intro f
  have h0 : ∀ i, outerExp (μ.prod (ν i)) (fun p => f (Y i p.1 p.2)) -
      innerExp (μ.prod (ν i)) (fun p => f (Y i p.1 p.2)) = 0 := fun i => by
    rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp (hY i)),
      innerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp (hY i)),
      sub_self]
  simp only [h0]
  exact tendsto_const_nhds

omit [OpensMeasurableSpace D] in
/-- The second clause of `ProdCondWeakConvOuterProb` follows from unconditional weak
convergence on the product space (Lemma 1.3.8 (i), p. 20). This is how the book obtains it in
the proofs of Theorems 2.9.6 and 3.7.1. -/
theorem asymptoticallyMeasurable_of_weakConv [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (ν i)] {L' : Measure D}
    (h : WeakConv (Ω := fun i => Ω × W i) (fun i => μ.prod (ν i)) (fun i p => Y i p.1 p.2) l L') :
    AsymptoticallyMeasurable (Ω := fun i => Ω × W i) (fun i => μ.prod (ν i))
      (fun i p => Y i p.1 p.2) l :=
  h.asymptoticallyMeasurable

end Product

/-! ### Theorem 1.13.1, (i) ⇔ (ii) -/

section Theorem1131

variable {D : Type*} [PseudoMetricSpace D]

/-- A finite family in `BL₁` that approximates every member of `BL₁` within `η` uniformly on the
`δ`-enlargement of a compact set. This replaces Problem 1.13.3 (p. 81) and the Arzelà–Ascoli
step of the proof of Theorem 1.13.1 (p. 77): the values of `f ∈ BL₁` at a finite `η/6`-net of
`K` determine `f` on `K^{η/6}` up to `η`, and these value vectors range over a bounded subset
of a finite-dimensional space. -/
theorem exists_finset_BL1_approx {K : Set D} (hK : IsCompact K) (hne : K.Nonempty) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∃ s : Finset (D → ℝ), (∀ g ∈ s, g ∈ BL1 D) ∧
      ∀ f ∈ BL1 D, ∃ g ∈ s, ∀ x, infDist x K < δ → |f x - g x| < η := by
  classical
  obtain ⟨t₀, ht₀K, ht₀, hKt₀⟩ :=
    finite_approx_of_totallyBounded hK.totallyBounded (η / 6) (by positivity)
  set S : Finset D := ht₀.toFinset
  set Φ : (D → ℝ) → (S → ℝ) := fun f j => f j.1
  set A : Set (S → ℝ) := Φ '' BL1 D
  have hA : TotallyBounded A := by
    refine (isCompact_univ_pi fun _ : S => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).totallyBounded
      |>.subset ?_
    rintro _ ⟨f, hf, rfl⟩ j -
    exact abs_le.1 (hf.1 j.1)
  obtain ⟨t, htA, ht, hAt⟩ := finite_approx_of_totallyBounded hA (η / 3) (by positivity)
  refine ⟨η / 6, by positivity, ht.toFinset.image (Function.invFunOn Φ (BL1 D)), ?_, ?_⟩
  · intro g hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg
    exact Function.invFunOn_mem (htA (ht.mem_toFinset.1 hy))
  · intro f hf
    obtain ⟨y, hy, hfy⟩ := mem_iUnion₂.1 (hAt (mem_image_of_mem Φ hf))
    set g := Function.invFunOn Φ (BL1 D) y with hgdef
    have hgB : g ∈ BL1 D := Function.invFunOn_mem (htA hy)
    have hΦg : Φ g = y := Function.invFunOn_eq (htA hy)
    refine ⟨g, Finset.mem_image.2 ⟨y, ht.mem_toFinset.2 hy, rfl⟩, fun x hx => ?_⟩
    obtain ⟨k, hk, hxk⟩ := (infDist_lt_iff hne).1 hx
    obtain ⟨j, hj, hkj⟩ := mem_iUnion₂.1 (hKt₀ hk)
    have jS : j ∈ S := ht₀.mem_toFinset.2 hj
    have hfg : |f j - g j| < η / 3 := by
      have h1 := dist_le_pi_dist (Φ f) (Φ g) ⟨j, jS⟩
      have h1' : dist (Φ f) (Φ g) < η / 3 := by rw [hΦg]; exact mem_ball.1 hfy
      rw [← Real.dist_eq]
      exact h1.trans_lt h1'
    have hxj : dist x j < η / 3 := by
      have := dist_triangle x k j
      have := mem_ball.1 hkj
      linarith
    have h2 := hf.2.dist_le_mul x j
    have h3 := hgB.2.dist_le_mul j x
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h2 h3
    rw [dist_comm] at h3
    calc |f x - g x| = |(f x - f j) + (f j - g j) + (g j - g x)| := by ring_nf
      _ ≤ |f x - f j| + |f j - g j| + |g j - g x| := abs_add_three _ _ _
      _ < η := by linarith

variable [MeasurableSpace D] [OpensMeasurableSpace D]

theorem integrable_of_mem_BL1 {f : D → ℝ} (hf : f ∈ BL1 D) (ρ : Measure D) [IsFiniteMeasure ρ] :
    Integrable f ρ :=
  Integrable.of_bound hf.2.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf.1 x)

/-- If `|f − g| ≤ η + 2φ` pointwise, then `|∫ f dρ − ∫ g dρ| ≤ η + 2 ∫ φ dρ`. -/
theorem abs_integral_sub_le_of_le {ρ : Measure D} [IsProbabilityMeasure ρ] {f g : D → ℝ}
    (hf : f ∈ BL1 D) (hg : g ∈ BL1 D) (φ : D →ᵇ ℝ) {η : ℝ}
    (h : ∀ x, |f x - g x| ≤ η + 2 * φ x) :
    |∫ x, f x ∂ρ - ∫ x, g x ∂ρ| ≤ η + 2 * ∫ x, φ x ∂ρ := by
  rw [← integral_sub (integrable_of_mem_BL1 hf ρ) (integrable_of_mem_BL1 hg ρ)]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ x, |f x - g x| ∂ρ ≤ ∫ x, (η + 2 * φ x) ∂ρ :=
        integral_mono ((integrable_of_mem_BL1 hf ρ).sub (integrable_of_mem_BL1 hg ρ)).abs
          ((integrable_const η).add ((φ.integrable ρ).const_mul 2)) h
    _ = η + 2 * ∫ x, φ x ∂ρ := by
        rw [integral_add (integrable_const η) ((φ.integrable ρ).const_mul 2), integral_const,
          integral_const_mul]
        simp

/-- Bridge from the library's form of tightness (`isTight_of_isSeparable`, `isTight_of_polishSpace`,
Lemma 1.3.2) to Mathlib's `IsTightMeasureSet {L}`, the hypothesis of Theorem 1.13.1 below. For
a separable `L` on a complete space, `isTightMeasureSet_singleton_of_isSeparable`
(`Weak.UlamTight`) gives `IsTightMeasureSet {L}` directly. -/
theorem isTightMeasureSet_singleton_of_le {L : Measure D} [IsProbabilityMeasure L]
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    IsTightMeasureSet {L} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases le_or_gt 1 ε with h1 | h1
  · exact ⟨∅, isCompact_empty, fun ρ hρ => by
      rw [mem_singleton_iff.1 hρ, compl_empty, measure_univ]; exact h1⟩
  have hεt : ε ≠ ⊤ := (h1.trans ENNReal.one_lt_top).ne
  have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  have hr1 : ε.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h1.le
    simpa using this
  obtain ⟨K, hK, hKL⟩ := h ε.toReal hr
  refine ⟨closure K, hK.closure, fun ρ hρ => ?_⟩
  rw [mem_singleton_iff.1 hρ, prob_compl_eq_one_sub isClosed_closure.measurableSet]
  calc 1 - L (closure K) ≤ 1 - ENNReal.ofReal (1 - ε.toReal) :=
        tsub_le_tsub_left (hKL.trans (measure_mono subset_closure)) 1
    _ ≤ ε := by
        have hsum : ENNReal.ofReal ε.toReal + ENNReal.ofReal (1 - ε.toReal) = 1 := by
          rw [← ENNReal.ofReal_add hr.le (by linarith)]
          simp
        rw [ENNReal.ofReal_toReal hεt] at hsum
        rw [tsub_le_iff_right, hsum]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {l : Filter ι}
  {κ : ι → Ω → Measure D} {L : Measure D}

/-- **Theorem 1.13.1, (ii) ⇒ (i)** (p. 76; proof p. 77), for random laws, an arbitrary filter
and a tight limit: if `∫ f dκᵢ → ∫ f dL` in outer probability for every bounded Lipschitz `f`,
then `d_BL(κᵢ, L) → 0` in outer probability. No measurability in `ω` is needed. The book
assumes `L` separable and reduces to the tight case through the completion of `D`
(`condWeakConvOuterProb_of_forall_lipschitz_of_isSeparable_limit`). The proof follows the
book's, with `exists_finset_BL1_approx` in place of the Arzelà–Ascoli step and of
Problem 1.13.3, and with the conditional mass outside `K^δ` bounded through the Lipschitz function
`min(1, d(x, K)/δ)` instead of through `P(Xₙ ∉ K^δ | 𝓑ₙ)`. -/
theorem condWeakConvOuterProb_of_forall_lipschitz [∀ i ω, IsProbabilityMeasure (κ i ω)]
    [IsProbabilityMeasure L] (hL : IsTightMeasureSet {L})
    (h : ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      TendstoOuterProb μ (fun i ω => ∫ x, f x ∂κ i ω) l fun _ => ∫ x, f x ∂L) :
    CondWeakConvOuterProb μ κ l L := by
  rw [condWeakConvOuterProb_iff]
  intro ε₀ hε₀
  set ε : ℝ := min (ε₀ / 16) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεε₀ : ε ≤ ε₀ / 16 := min_le_left _ _
  obtain ⟨K₀, hK₀, hKL⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hL
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  set K := closure K₀ with hKdef
  have hK : IsCompact K := hK₀.closure
  have hKL' : L Kᶜ ≤ ENNReal.ofReal ε :=
    (measure_mono (compl_subset_compl.2 subset_closure)).trans (hKL L (mem_singleton L))
  have hne : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with hK0 | hne
    · rw [hK0, compl_empty, measure_univ] at hKL'
      exact absurd (ENNReal.one_le_ofReal.1 hKL') (not_le.2 hε1)
    · exact hne
  set η : ℝ := ε₀ / 16 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, s, hsB, hs⟩ := exists_finset_BL1_approx hK hne hη
  obtain ⟨φ, ⟨Kφ, hφK⟩, hφ0, hφ1, hφK0, hφout⟩ := exists_lipschitz_zero_on_one_off hne hδ
  have hKm : MeasurableSet Kᶜ := isClosed_closure.measurableSet.compl
  have hφL : ∫ x, φ x ∂L ≤ ε := by
    have hle : ∀ x, φ x ≤ Kᶜ.indicator 1 x := fun x => by
      by_cases hx : x ∈ K
      · rw [hφK0 x hx, indicator_of_notMem (by simpa using hx)]
      · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
        exact hφ1 x
    calc ∫ x, φ x ∂L ≤ ∫ x, Kᶜ.indicator 1 x ∂L :=
          integral_mono (φ.integrable L) ((integrable_const (1 : ℝ)).indicator hKm) hle
      _ = L.real Kᶜ := integral_indicator_one hKm
      _ ≤ ε := by rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hε.le hKL'
  have hpt : ∀ f ∈ BL1 D, ∃ g ∈ s, ∀ x, |f x - g x| ≤ η + 2 * φ x := fun f hf => by
    obtain ⟨g, hg, hfg⟩ := hs f hf
    refine ⟨g, hg, fun x => ?_⟩
    by_cases hx : infDist x K < δ
    · have := hfg x hx
      have := hφ0 x
      linarith
    · have hx' : x ∉ thickening δ K := by rwa [mem_thickening_iff_infDist_lt hne]
      rw [hφout x hx']
      have := (hsB g hg).1 x
      have := hf.1 x
      have := abs_sub (f x) (g x)
      linarith
  have hbound : ∀ i ω, dBL (κ i ω) L ≤ 2 * η + 4 * ε +
      2 * |∫ x, φ x ∂κ i ω - ∫ x, φ x ∂L| +
      ∑ g ∈ s, |∫ x, g x ∂κ i ω - ∫ x, g x ∂L| := by
    intro i ω
    have hsum0 : 0 ≤ ∑ g ∈ s, |∫ x, g x ∂κ i ω - ∫ x, g x ∂L| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have ha0 := abs_nonneg (∫ x, φ x ∂κ i ω - ∫ x, φ x ∂L)
    unfold dBL
    refine Real.iSup_le (fun f => ?_) (by linarith)
    obtain ⟨g, hg, hfg⟩ := hpt f f.2
    have h1 := abs_integral_sub_le_of_le (ρ := κ i ω) f.2 (hsB g hg) φ hfg
    have h2 := abs_integral_sub_le_of_le (ρ := L) f.2 (hsB g hg) φ hfg
    have h3 : |∫ x, g x ∂κ i ω - ∫ x, g x ∂L| ≤
        ∑ g ∈ s, |∫ x, g x ∂κ i ω - ∫ x, g x ∂L| :=
      Finset.single_le_sum (f := fun g => |∫ x, g x ∂κ i ω - ∫ x, g x ∂L|)
        (fun _ _ => abs_nonneg _) hg
    have h4 := le_abs_self (∫ x, φ x ∂κ i ω - ∫ x, φ x ∂L)
    have tri : |∫ x, (f : D → ℝ) x ∂κ i ω - ∫ x, (f : D → ℝ) x ∂L| ≤
        |∫ x, (f : D → ℝ) x ∂κ i ω - ∫ x, g x ∂κ i ω| +
          |∫ x, g x ∂κ i ω - ∫ x, g x ∂L| + |∫ x, (f : D → ℝ) x ∂L - ∫ x, g x ∂L| := by
      calc _ = |(∫ x, (f : D → ℝ) x ∂κ i ω - ∫ x, g x ∂κ i ω) +
            (∫ x, g x ∂κ i ω - ∫ x, g x ∂L) - (∫ x, (f : D → ℝ) x ∂L - ∫ x, g x ∂L)| := by
            ring_nf
        _ ≤ _ := (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    linarith
  set c : ℝ := ε₀ / (4 * ((s.card : ℝ) + 1)) with hcdef
  have hc0 : 0 < c := by positivity
  have hc1 : ((s.card : ℝ) + 1) * c = ε₀ / 4 := by
    rw [hcdef]
    field_simp
  have hsub : ∀ i, {ω | ε₀ < dBL (κ i ω) L} ⊆
      {ω | ε₀ / 8 < dist (∫ x, φ x ∂κ i ω) (∫ x, φ x ∂L)} ∪
        ⋃ g ∈ s, {ω | c < dist (∫ x, g x ∂κ i ω) (∫ x, g x ∂L)} := by
    intro i ω hω
    have hω' : ε₀ < dBL (κ i ω) L := hω
    by_contra hno
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt,
      Real.dist_eq] at hno
    obtain ⟨ha, hb⟩ := hno
    have hsum : ∑ g ∈ s, |∫ x, g x ∂κ i ω - ∫ x, g x ∂L| ≤ (s.card : ℝ) * c := by
      calc _ ≤ ∑ _g ∈ s, c := Finset.sum_le_sum fun g hg => hb g hg
        _ = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    have hbd := hbound i ω
    have : (s.card : ℝ) * c ≤ ((s.card : ℝ) + 1) * c :=
      mul_le_mul_of_nonneg_right (by linarith) hc0.le
    linarith
  have hφT := h φ ⟨‖φ‖, fun x => by rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm x⟩
    ⟨Kφ, hφK⟩ (ε₀ / 8) (by positivity)
  have hgT : ∀ g ∈ s, Tendsto (fun i => μ {ω | c < dist (∫ x, g x ∂κ i ω) (∫ x, g x ∂L)}) l
      (𝓝 0) := fun g hg => h g ⟨1, (hsB g hg).1⟩ ⟨1, (hsB g hg).2⟩ c hc0
  have hT := hφT.add (tendsto_finsetSum s hgT)
  rw [Finset.sum_const_zero, add_zero] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le)
    fun i => (measure_mono (hsub i)).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le _ _)))

omit [OpensMeasurableSpace D] in
/-- **Theorem 1.13.1, (i) ⇒ (ii)** (p. 76, "immediate from the definition of `d_BL`"), for
random laws and an arbitrary filter: conditional weak convergence in outer probability gives
`∫ f dκᵢ → ∫ f dL` in outer probability for every bounded Lipschitz `f`. -/
theorem CondWeakConvOuterProb.tendstoOuterProb_integral [∀ i ω, IsProbabilityMeasure (κ i ω)]
    [IsProbabilityMeasure L] (h : CondWeakConvOuterProb μ κ l L) {f : D → ℝ}
    (hb : ∃ C, ∀ x, |f x| ≤ C) (hf : ∃ K, LipschitzWith K f) :
    TendstoOuterProb μ (fun i ω => ∫ x, f x ∂κ i ω) l fun _ => ∫ x, f x ∂L := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨K, hK⟩ := hf
  set c : ℝ := max 1 (max C K) with hcdef
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := by linarith
  have hCc : C ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hKc : (K : ℝ) ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hg : (fun x => f x / c) ∈ BL1 D := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [abs_div, abs_of_pos hc0, div_le_one hc0]
      exact (hC x).trans hCc
    · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc0, NNReal.coe_one, one_mul,
        div_le_iff₀ hc0]
      have := hK.dist_le_mul x y
      rw [Real.dist_eq] at this
      calc |f x - f y| ≤ K * dist x y := this
        _ ≤ c * dist x y := mul_le_mul_of_nonneg_right hKc dist_nonneg
        _ = dist x y * c := mul_comm _ _
  have hint : ∀ ρ : Measure D, ∫ x, f x ∂ρ = c * ∫ x, f x / c ∂ρ := fun ρ => by
    rw [← integral_const_mul]
    congr 1
    ext x
    field_simp
  rw [condWeakConvOuterProb_iff] at h
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / c) (div_pos hε hc0))
    (fun _ => zero_le) fun i => measure_mono fun ω hω => ?_
  have hω' : ε < dist (∫ x, f x ∂κ i ω) (∫ x, f x ∂L) := hω
  show ε / c < dBL (κ i ω) L
  rw [Real.dist_eq, hint, hint L, ← mul_sub, abs_mul, abs_of_pos hc0] at hω'
  rw [div_lt_iff₀ hc0]
  have := abs_integral_sub_le_dBL (μ := κ i ω) (ν := L) hg
  nlinarith

/-- **Theorem 1.13.1, (i) ⇔ (ii)** (p. 76), for random laws `κᵢ(ω)` (no measurability in `ω`),
an arbitrary filter and a tight limit `L`: `d_BL(κᵢ, L) →P* 0` iff `∫ f dκᵢ →P* ∫ f dL` for
every bounded Lipschitz `f`. The book's statement is `condWeakConvOuterProb_iff_condExp`. -/
theorem condWeakConvOuterProb_iff_forall_lipschitz [∀ i ω, IsProbabilityMeasure (κ i ω)]
    [IsProbabilityMeasure L] (hL : IsTightMeasureSet {L}) :
    CondWeakConvOuterProb μ κ l L ↔ ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      (∃ K, LipschitzWith K f) →
        TendstoOuterProb μ (fun i ω => ∫ x, f x ∂κ i ω) l fun _ => ∫ x, f x ∂L :=
  ⟨fun h _ hb hf => h.tendstoOuterProb_integral hb hf,
    condWeakConvOuterProb_of_forall_lipschitz hL⟩

/-- **Theorem 1.13.1, (i) ⇔ (ii)** (p. 76) in the book's form: if `κᵢ` is a version of the
conditional law of `Xᵢ` given the sub σ-field `mᵢ` (tested on bounded Lipschitz functions, the
hypothesis `hκX`), and `L` is tight, then `d_BL(L(Xᵢ | mᵢ), L) →P* 0` iff
`E(f(Xᵢ) | mᵢ) → ∫ f dL` in probability for every bounded Lipschitz `f`. Since the right side
does not involve `κ`, conditional weak convergence is the same for every `κ` satisfying `hκX`
when `L` is tight. The book assumes `Xᵢ` Borel measurable; the theorem itself uses only `hκX`,
but Mathlib's `μ[·|m]` is `0` when `f ∘ Xᵢ` is not integrable or `mᵢ ≰` the ambient σ-field,
so `hκX` with `f = 1` and probability laws `κ i ω` forces integrability of the constants and
`mᵢ ≤` the ambient σ-field (for nonzero `μ`); `condExpKernel_map_ae_eq` gives `hκX` for
measurable `Xᵢ` on a standard Borel space. -/
theorem condWeakConvOuterProb_iff_condExp [∀ i ω, IsProbabilityMeasure (κ i ω)]
    [IsProbabilityMeasure L] (hL : IsTightMeasureSet {L}) {m : ι → MeasurableSpace Ω}
    {X : ι → Ω → D}
    (hκX : ∀ i (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (fun ω => ∫ x, f x ∂κ i ω) =ᵐ[μ] μ[fun ω => f (X i ω) | m i]) :
    CondWeakConvOuterProb μ κ l L ↔ ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      (∃ K, LipschitzWith K f) →
        TendstoOuterProb μ (fun i => μ[fun ω => f (X i ω) | m i]) l fun _ => ∫ x, f x ∂L := by
  rw [condWeakConvOuterProb_iff_forall_lipschitz hL]
  exact forall_congr' fun f => imp_congr_right fun hb => imp_congr_right fun hf =>
    tendstoOuterProb_congr_ae fun i => hκX i f hb hf

/-- **Theorem 1.13.1, (i) ⇔ (ii)** (p. 76) for a Polish space `D`, where every Borel probability
measure is tight. -/
theorem condWeakConvOuterProb_iff_condExp_polish [PolishSpace D] [BorelSpace D]
    [∀ i ω, IsProbabilityMeasure (κ i ω)] [IsProbabilityMeasure L] {m : ι → MeasurableSpace Ω}
    {X : ι → Ω → D}
    (hκX : ∀ i (f : D → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      (fun ω => ∫ x, f x ∂κ i ω) =ᵐ[μ] μ[fun ω => f (X i ω) | m i]) :
    CondWeakConvOuterProb μ κ l L ↔ ∀ f : D → ℝ, (∃ C, ∀ x, |f x| ≤ C) →
      (∃ K, LipschitzWith K f) →
        TendstoOuterProb μ (fun i => μ[fun ω => f (X i ω) | m i]) l fun _ => ∫ x, f x ∂L :=
  condWeakConvOuterProb_iff_condExp isTightMeasureSet_singleton hκX

end Theorem1131

section CondLaw

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- Versions of conditional laws exist on a standard Borel sample space: the image of Mathlib's
conditional expectation kernel under `X` satisfies the hypothesis `hκX` of
`condWeakConvOuterProb_iff_condExp` (for every bounded continuous `f`). -/
theorem condExpKernel_map_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {X : Ω → D}
    (hX : Measurable X) {f : D → ℝ} (hb : ∃ C, ∀ x, |f x| ≤ C) (hf : Continuous f) :
    (fun ω => ∫ x, f x ∂(ProbabilityTheory.condExpKernel μ m ω).map X) =ᵐ[μ]
      μ[fun ω => f (X ω) | m] := by
  obtain ⟨C, hC⟩ := hb
  have hint : Integrable (fun ω => f (X ω)) μ :=
    Integrable.of_bound (hf.measurable.comp hX).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  filter_upwards [ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm hint] with ω hω
  rw [hω, integral_map hX.aemeasurable hf.aestronglyMeasurable]

end CondLaw

/-! ### Lemma 1.13.2 and the first step of Lemma 1.13.4 -/

section Expectations

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Products of nets converging in outer probability, with a bounded limit of the first factor
and bounded second factors. -/
theorem TendstoOuterProb.mul {ι : Type*} {l : Filter ι} {U V : ι → Ω → ℝ} {U₀ V₀ : Ω → ℝ}
    (hU : TendstoOuterProb μ U l U₀) (hV : TendstoOuterProb μ V l V₀) {CU CV : ℝ}
    (hU₀ : ∀ ω, |U₀ ω| ≤ CU) (hVb : ∀ i ω, |V i ω| ≤ CV) :
    TendstoOuterProb μ (fun i ω => U i ω * V i ω) l fun ω => U₀ ω * V₀ ω := by
  intro ε hε
  set a : ℝ := |CU| + 1 with hadef
  set b : ℝ := |CV| + 1 with hbdef
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have q1 : ε / (2 * b) * b = ε / 2 := by field_simp
  have q2 : a * (ε / (2 * a)) = ε / 2 := by field_simp
  have hsub : ∀ i, {ω | ε < dist (U i ω * V i ω) (U₀ ω * V₀ ω)} ⊆
      {ω | ε / (2 * b) < dist (U i ω) (U₀ ω)} ∪ {ω | ε / (2 * a) < dist (V i ω) (V₀ ω)} := by
    intro i ω hω
    have hω' : ε < |U i ω * V i ω - U₀ ω * V₀ ω| := hω
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, Real.dist_eq] at hno
    obtain ⟨h1, h2⟩ := hno
    have e : U i ω * V i ω - U₀ ω * V₀ ω =
        (U i ω - U₀ ω) * V i ω + U₀ ω * (V i ω - V₀ ω) := by ring
    have hV' : |V i ω| ≤ b := by have := hVb i ω; have := le_abs_self CV; linarith
    have hU' : |U₀ ω| ≤ a := by have := hU₀ ω; have := le_abs_self CU; linarith
    have k1 : |(U i ω - U₀ ω) * V i ω| ≤ ε / (2 * b) * b := by
      rw [abs_mul]; exact mul_le_mul h1 hV' (abs_nonneg _) (by positivity)
    have k2 : |U₀ ω * (V i ω - V₀ ω)| ≤ a * (ε / (2 * a)) := by
      rw [abs_mul]; exact mul_le_mul hU' h2 (abs_nonneg _) ha.le
    rw [e] at hω'
    have := abs_add_le ((U i ω - U₀ ω) * V i ω) (U₀ ω * (V i ω - V₀ ω))
    linarith
  have hT := (hU _ (by positivity : 0 < ε / (2 * b))).add (hV _ (by positivity : 0 < ε / (2 * a)))
  rw [add_zero] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le)
    fun i => (measure_mono (hsub i)).trans (measure_union_le _ _)

/-- A constant sequence converges in outer probability to itself. -/
theorem tendstoOuterProb_const {ι : Type*} {l : Filter ι} {E : Type*} [PseudoMetricSpace E]
    (Z : Ω → E) : TendstoOuterProb μ (fun _ : ι => Z) l Z := by
  intro ε hε
  simp only [dist_self, not_lt.2 hε.le, ofPred_false, measure_empty]
  exact tendsto_const_nhds

/-- Bounded convergence in outer probability: for sequences of uniformly bounded
a.e.-strongly measurable maps, convergence in outer probability implies convergence of the
expectations (the "dominated convergence theorem" step in the proofs of Theorem 1.13.1,
Lemma 1.13.2 and Lemma 1.13.4, pp. 77–79). -/
theorem TendstoOuterProb.tendsto_integral [IsFiniteMeasure μ] {U : ℕ → Ω → ℝ} {U₀ : Ω → ℝ}
    {C : ℝ} (h : TendstoOuterProb μ U atTop U₀) (hm : ∀ n, AEStronglyMeasurable (U n) μ)
    (hb : ∀ n ω, |U n ω| ≤ C) :
    Tendsto (fun n => ∫ ω, U n ω ∂μ) atTop (𝓝 (∫ ω, U₀ ω ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, hφ'⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, -, hψ⟩ := (tendstoOuterProb_iff_subseq.1 h) _ hφ'
  refine ⟨fun n => φ (ψ n), ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => hm _)
    (integrable_const C) (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hb _ ω) hψ.tendstoAS

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] {L : Measure D}

omit [PseudoMetricSpace D] in
theorem abs_integral_le_of_abs_le {ρ : Measure D} [IsProbabilityMeasure ρ] {f : D → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂ρ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := C)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

/-- **Lemma 1.13.2** (p. 78), for bounded Lipschitz test functions and random laws: if
`d_BL(κₙ, L) →P* 0`, then `∫∫ f dκₙ(ω) Z(ω) dμ(ω) → ∫ f dL · ∫ Z dμ` for every bounded
Lipschitz `f` and every bounded measurable `Z` (measurability of `ω ↦ ∫ f dκₙ(ω)` is assumed;
it holds for Markov kernels). The book states this for a Polish `D` and all `f ∈ C_b(D)`
("weak convergence in the sense of Markov kernels" to the constant kernel `L`); the extension
from bounded Lipschitz to bounded continuous `f` for Markov kernels is
`CondWeakConvOuterProb.tendsto_integral_mul_of_kernel`. -/
theorem CondWeakConvOuterProb.tendsto_integral_mul [IsProbabilityMeasure μ]
    {κ : ℕ → Ω → Measure D} [∀ n ω, IsProbabilityMeasure (κ n ω)] [IsProbabilityMeasure L]
    (h : CondWeakConvOuterProb μ κ atTop L) {f : D → ℝ} (hb : ∃ C, ∀ x, |f x| ≤ C)
    (hf : ∃ K, LipschitzWith K f) (hm : ∀ n, AEStronglyMeasurable (fun ω => ∫ x, f x ∂κ n ω) μ)
    {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z μ) (hZb : ∃ C, ∀ ω, |Z ω| ≤ C) :
    Tendsto (fun n => ∫ ω, (∫ x, f x ∂κ n ω) * Z ω ∂μ) atTop
      (𝓝 ((∫ x, f x ∂L) * ∫ ω, Z ω ∂μ)) := by
  obtain ⟨Cf, hCf⟩ := hb
  obtain ⟨CZ, hCZ⟩ := hZb
  have hP := (h.tendstoOuterProb_integral ⟨Cf, hCf⟩ hf).mul (tendstoOuterProb_const Z)
    (CU := Cf) (CV := CZ) (fun _ => abs_integral_le_of_abs_le hCf) (fun _ ω => hCZ ω)
  rw [← integral_const_mul]
  refine hP.tendsto_integral (C := Cf * CZ) (fun n => (hm n).mul hZ) fun n ω => ?_
  rw [abs_mul]
  exact mul_le_mul (abs_integral_le_of_abs_le hCf) (hCZ ω) (abs_nonneg _)
    ((abs_nonneg _).trans (abs_integral_le_of_abs_le (ρ := L) hCf))

/-- **Lemma 1.13.4 (i)** (Hoeffding's trick, p. 79), the step before Corollary 1.4.5, for random
laws: if `κₙ → L₁` and `κ₂ₙ → L₂` conditionally in outer probability, then
`E[∫ f dκₙ · ∫ g dκ₂ₙ] → ∫ f dL₁ · ∫ g dL₂` for bounded Lipschitz `f`, `g`. Remark (not
formalized): when `κₙ`, `κ₂ₙ` are the conditional laws of `Xₙ`, `Yₙ` given `𝓑ₙ` and
`Xₙ ⊥⊥ Yₙ | 𝓑ₙ` (display (1.13.3)), the left side is `E f(Xₙ) g(Yₙ)`. The book's conclusion
`(Xₙ, Yₙ) ⇝ L₁ × L₂` then follows by Corollary 1.4.5 with Lipschitz test functions
(`weakConv_prod_of_condWeakConvOuterProb` in `Weak.ConditionalHoeffding`). -/
theorem CondWeakConvOuterProb.tendsto_integral_mul_integral [IsProbabilityMeasure μ]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {L₂ : Measure E}
    {κ : ℕ → Ω → Measure D} {κ₂ : ℕ → Ω → Measure E} [∀ n ω, IsProbabilityMeasure (κ n ω)]
    [∀ n ω, IsProbabilityMeasure (κ₂ n ω)] [IsProbabilityMeasure L] [IsProbabilityMeasure L₂]
    (hκ : CondWeakConvOuterProb μ κ atTop L) (hκ₂ : CondWeakConvOuterProb μ κ₂ atTop L₂)
    {f : D → ℝ} (hfb : ∃ C, ∀ x, |f x| ≤ C) (hf : ∃ K, LipschitzWith K f)
    {g : E → ℝ} (hgb : ∃ C, ∀ x, |g x| ≤ C) (hg : ∃ K, LipschitzWith K g)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ₂ n ω) μ) :
    Tendsto (fun n => ∫ ω, (∫ x, f x ∂κ n ω) * ∫ y, g y ∂κ₂ n ω ∂μ) atTop
      (𝓝 ((∫ x, f x ∂L) * ∫ y, g y ∂L₂)) := by
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hP := (hκ.tendstoOuterProb_integral ⟨Cf, hCf⟩ hf).mul
    (hκ₂.tendstoOuterProb_integral ⟨Cg, hCg⟩ hg) (CU := Cf) (CV := Cg)
    (fun _ => abs_integral_le_of_abs_le hCf) (fun _ _ => abs_integral_le_of_abs_le hCg)
  have := hP.tendsto_integral (C := Cf * Cg) hm fun n ω => by
    rw [abs_mul]
    exact mul_le_mul (abs_integral_le_of_abs_le hCf) (abs_integral_le_of_abs_le hCg)
      (abs_nonneg _) ((abs_nonneg _).trans (abs_integral_le_of_abs_le (ρ := L) hCf))
  simpa using this

end Expectations

/-! ### The bootstrap in the framework of §1.13 -/

section Bootstrap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] in
/-- The library's bootstrap law `bootLawLInf` (the law of `Ĝₙ(ω, ·)` under uniform weights) in
the product-space form: with the weights `I : Fin n → Fin n` uniform,
`sup_{h∈BL₁} |E_M h(Ĝₙ) − ∫ h dL|` equals
`d_BL(bootLawLInf hG x, L)`. -/
theorem condBLDist_bootProcLInf {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Ω → Fin n → 𝒳) (L : Measure (LInf 𝓕))
    (ω : Ω) :
    condBLDist (unifLaw (id : (Fin n → Fin n) → (Fin n → Fin n)))
      (fun ω I => bootProcLInf hG (x ω) I) L ω = dBL (bootLawLInf hG (x ω)) L := by
  unfold condBLDist dBL bootLawLInf
  refine iSup_congr fun h => ?_
  rw [integral_unifLaw, integral_unifLaw]
  rfl

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The bootstrap in probability as conditional weak convergence** (Theorem 3.7.1, (i) ⇒ (iii),
p. 494, first clause; §1.13, p. 76): under the hypotheses of `tendsto_measure_dBL_bootLawLInf`
(stronger than the Donsker property; see there), the laws `bootLawLInf` of the Efron
bootstrap process `Ĝₙ(ω, ·)` under uniform weights (the book's `E_M` form,
`condBLDist_bootProcLInf`) converge to the Donsker limit `ν` in outer probability, in the
random-law form `CondWeakConvOuterProb` and in the book's form
`sup_{h ∈ BL₁} |E_M h(Ĝₙ) − E h(G)| →P* 0` (`condBLDist`, weights `I` uniform on
`Fin n → Fin n`).

**Second clause.** `ProdCondWeakConvOuterProb` also requires `Ĝₙ`, as a map of the data and the
weights jointly on `Ω × (Fin n → Fin n)`, to be asymptotically measurable. Under the hypotheses
of this theorem, both clauses are `prodCondWeakConvOuterProb_bootProcLInf`
(`Bootstrap/InProbabilityJoint.lean`), obtained from the almost sure mode
`prodCondWeakConvOuterAS_bootProcLInf` (`Bootstrap/AlmostSureOuter.lean`) rather than from the
book's unconditional weak convergence of `Ĝₙ` on the product space. -/
theorem bootstrap_condWeakConvOuterProb (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    CondWeakConvOuterProb μ (fun n ω => bootLawLInf hG (fun i : Fin n => X i ω)) atTop ν ∧
      TendstoOuterProb μ (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
        (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) atTop fun _ => 0 := by
  have h : CondWeakConvOuterProb μ (fun n ω => bootLawLInf hG (fun i : Fin n => X i ω))
      atTop ν := condWeakConvOuterProb_iff.2 fun ε hε =>
    tendsto_measure_dBL_bootLawLInf hX hind hid hpm hG2 hG hnet hrad hνm hνc ε hε
  refine ⟨h, ?_⟩
  have he : (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
      (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) =
      fun n ω => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν :=
    funext fun n => funext fun ω =>
      condBLDist_bootProcLInf hG (fun ω (i : Fin n) => X i ω) ν ω
  rw [he]
  exact h

/-- **The bootstrap almost surely, a.e. form** (Theorem 3.7.2, (i) ⇒ (iii), p. 494, first
clause, weakened): under the hypotheses of `ae_tendsto_dBL_bootLawLInf`,
`sup_{h ∈ BL₁} |E_M h(Ĝₙ) − E h(G)| → 0` for almost every data sequence (`TendstoAS`, i.e.
`Xₙ →as X` of Definition 1.9.1 (iv)).

**The book's (iii)** is proved in `Bootstrap/AlmostSureOuter.lean`: the first clause in the
book's `→as*` form is `tendstoOuterAS_dBL_bootLawLInf` (through a measurable majorant of
`ω ↦ d_BL(bootLawLInf hG (X₀(ω), …), ν)`), the second clause (`E_M h(Ĝₙ)* − E_M h(Ĝₙ)_* → 0`
almost surely, covers jointly in the data and the indices) is
`condAsymptoticallyMeasurableAS_bootProcLInf`, and both together are
`prodCondWeakConvOuterAS_bootProcLInf`. -/
theorem bootstrap_tendstoAS_condBLDist (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    TendstoAS μ (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
      (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) atTop fun _ => 0 := by
  filter_upwards [ae_tendsto_dBL_bootLawLInf hX hind hid hpm hG2 hG hnet hrad hνm hνc]
    with ω hω
  refine hω.congr fun n => ?_
  exact (condBLDist_bootProcLInf hG (fun ω (i : Fin n) => X i ω) ν ω).symm

/-- `bootstrap_condWeakConvOuterProb` for Donsker classes (Theorem 3.7.1, (i) ⇒ (iii), p. 494,
first clause): the hypothesis `hrad` is replaced by the asymptotic `L₂(P)`-equicontinuity `haec`
of the empirical process, through `tendsto_measure_dBL_bootLawLInf_of_donsker`. The second
clause of `ProdCondWeakConvOuterProb` (unconditional asymptotic measurability), with the limit
constructed, is in `exists_weakConv_and_prodCondWeakConvOuterProb_bootProcLInf`
(`Bootstrap/InProbabilityJoint.lean`). -/
theorem bootstrap_condWeakConvOuterProb_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    CondWeakConvOuterProb μ (fun n ω => bootLawLInf hG (fun i : Fin n => X i ω)) atTop ν ∧
      TendstoOuterProb μ (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
        (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) atTop fun _ => 0 := by
  have h : CondWeakConvOuterProb μ (fun n ω => bootLawLInf hG (fun i : Fin n => X i ω))
      atTop ν := condWeakConvOuterProb_iff.2 fun ε hε =>
    tendsto_measure_dBL_bootLawLInf_of_donsker hX hind hid hpm hG2 hG hnet haec hνm hνc ε hε
  refine ⟨h, ?_⟩
  have he : (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
      (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) =
      fun n ω => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν :=
    funext fun n => funext fun ω =>
      condBLDist_bootProcLInf hG (fun ω (i : Fin n) => X i ω) ν ω
  rw [he]
  exact h

/-- `bootstrap_tendstoAS_condBLDist` for Donsker classes (Theorem 3.7.2, (i) ⇒ (iii), p. 494,
first clause, a.e. form), through `ae_tendsto_dBL_bootLawLInf_of_donsker`. -/
theorem bootstrap_tendstoAS_condBLDist_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    TendstoAS μ (fun n ω => condBLDist (unifLaw (id : (Fin n → Fin n) → _))
      (fun ω I => bootProcLInf hG (fun i : Fin n => X i ω) I) ν ω) atTop fun _ => 0 := by
  filter_upwards [ae_tendsto_dBL_bootLawLInf_of_donsker hX hind hid hpm hG2 hG hnet haec hνm
    hνc] with ω hω
  refine hω.congr fun n => ?_
  exact (condBLDist_bootProcLInf hG (fun ω (i : Fin n) => X i ω) ν ω).symm

end Bootstrap


end EmpiricalProcess
