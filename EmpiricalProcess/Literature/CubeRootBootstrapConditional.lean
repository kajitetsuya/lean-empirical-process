/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrap
import EmpiricalProcess.Weak.ConditionalWeakConvergence

/-!
# Cattaneo, Jansson and Nagasawa (2020): display (10) in conditional probability

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, and its Supplemental Material.

Theorem 1 (p. 2210) asserts, in display (10), that the reshaped bootstrap estimator satisfies
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) + Q₀(s)}`: conditional weak convergence in probability,
`sup_{h ∈ BL₁} |E_n h(rₙ(θ̃*ₙ − θ̂ₙ)) − E h(ŝ)| → 0` in outer probability over the data, where
`E_n` integrates over the bootstrap draw for fixed data. The proof (Section 7, p. 2217) applies
"the argmax continuous mapping theorem" in its conditional form to `G̃*ₙ + Q̃ₙ`. This file
proves that conditional argmax theorem and display (10) in the `⇝_P` form, from the high-level
conditions of that proof.

## The model

The data live on one probability space `(Ω, μ)`; the bootstrap draw for sample size `n` lives on
`(Wₙ, νₙ)`, and quantities of the bootstrap world are maps `Ω → Wₙ → ·`. The conditional law of
a statistic `Sₙ(ω, w)` given the data is the random law `ω ↦ νₙ ∘ Sₙ(ω, ·)⁻¹`, and conditional
weak convergence in probability is `CondWeakConvOuterProb` (van der Vaart and Wellner (2023),
§1.13, p. 76; the paper cites the 1996 edition, Section 2.9). For the nonparametric bootstrap,
`Wₙ = Fin n → Fin n` with the uniform law and `Sₙ(ω, w) = S(z_{w 1}(ω), …, z_{w n}(ω))`.

## Main declarations

* `exists_subseq_ae_eventually_notMem`: if countably many sequences of events have outer
  probabilities tending to zero, every subsequence has a further subsequence along which, almost
  surely, each sequence of events eventually fails (Borel–Cantelli).
* `weakConv_of_tendsto_dBL_map`, `tendsto_integral_map_of_weakConv`: `d_BL → 0` and weak
  convergence for laws of measurable maps.
* `tendsto_measure_lt_measure_prodMk_preimage`: a joint `o_P(1)` statement under data and
  bootstrap draw gives the conditional statement in probability (Markov's inequality and
  Fubini's theorem); this turns the paper's near-maximization hypothesis
  `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(rₙ⁻²)`, read under the joint law, into the form used here.
* `condWeakConvOuterProb_argmax_add_drift`: **the conditional argmax continuous mapping
  theorem** with a data-dependent drift, the step of the proof of (10) on p. 2217.
* `condWeakConvOuterProb_reshapedBootstrap_argmax`: **Theorem 1, display (10)**, from the
  high-level conditions of the proof, in the paper's `⇝_P` form;
  `condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointNear` takes near maximization in the
  paper's joint form.
* `condWeakConvOuterProb_reshapedBootstrap_argmax_example`: the hypotheses can hold (a
  degenerate deterministic case).

## Deviations

* **Conditional tightness.** The paper uses `rₙ(θ̃*ₙ − θ̂ₙ) = O_P(1)` (Lemma A.8, online
  appendix p. 7), a statement about the joint law of data and bootstrap draw. Here the
  hypothesis is the conditional form: for every `ε > 0` a compact `K` with
  `μ*(νₙ(Sₙ ∉ K) > ε) → 0`. By Markov's inequality joint `O_P(1)` alone gives only
  `limsup μ*(νₙ(Sₙ ∉ K) > ε) ≤ η` with `K` depending on `η` as well, so it does not give the
  conditional form; together with the other hypotheses it does on a proper space, by the
  argmax inequality on compacts; that reduction is
  `exists_isCompact_tendsto_measure_lt_measure_notMem_of_jointTight`, and display (10) with
  the joint `O_P(1)` of Lemma A.8 is
  `condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate` (both in
  `EmpiricalProcess.Literature.CubeRootBootstrapA8`). The conditional
  form is also necessary for the conclusion when the limit is tight on a proper space: for
  `0 < δ ≤ 1`, `δ · min(1, d(·, K)/δ) ∈ BL₁`, so
  `νₙ(Sₙ ∉ K^δ) ≤ ∫ min(1, d(·, K)/δ) d(νₙ ∘ Sₙ⁻¹) ≤ L(Kᶜ) + d_BL(νₙ ∘ Sₙ⁻¹, L)/δ`.
* **Near maximization** is assumed in the conditional form `μ*(νₙ(fail by ε rₙ⁻²) > η) → 0`
  in the main theorem; `tendsto_measure_lt_measure_prodMk_preimage` derives it from the joint
  form, and `condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointNear` takes the joint form.
* **Process convergence.** `G̃*ₙ ⇝_P G₀` in `ℓ^∞(K)` for every compact `K` is a hypothesis
  (Lemmas A.9 and A.10, which rest on the Kim–Pollard maximal inequality of Pollard (1989),
  Theorem 4.2, under Condition CRA; not formalized). So are the consistency `θ̂ₙ →_P θ₀`
  (from (9)) and `H̃ₙ →_P H₀` (a hypothesis of Theorem 1).
* **Measurability.** The bootstrap process sections `w ↦ G̃*ₙ(ω, w)` are measurable into
  `ℓ^∞(K)`, and `θ̂ₙ`, `(ω, w) ↦ θ̃*ₙ(ω, w)` are measurable (automatic when `Wₙ` is finite with
  its discrete σ-algebra and the data maps are measurable). The paper leaves measurability
  implicit.
* As in `EmpiricalProcess.CubeRoot.weakConv_reshapedBootstrap_argmax_of_fixedSample`, `Θ` lies in
  a real normed space `E` (here proper, so that closed balls are compact; the paper: `ℝᵈ`),
  `H̃ₙ` and `H₀` are continuous bilinear forms, the rate is any `rₙ → ∞`, and the limit
  conditions (upper semicontinuous paths of `G₀ + Q₀` with a unique, measurable, tight
  maximizer) are hypotheses. That `G₀` is Gaussian with covariance kernel `C₀` is not used.

## Not formalized

Lemmas A.9–A.10 (which verify the hypothesis `hconv` from Condition CRA), Lemmas 1–2
(the numerical-derivative estimator of `H₀`) and the examples of Section 4 (maximum score and the
others). Lemmas A.1–A.3 and A.6 are in `EmpiricalProcess.Literature.CubeRootBootstrapCRA`;
Lemmas A.4–A.5, and display (9) from Condition CRA with Lemmas A.1–A.5 proved, are in
`EmpiricalProcess.Literature.CubeRootBootstrapFidi`; Lemma A.8 is in
`EmpiricalProcess.Literature.CubeRootBootstrapA8`.

## Proof

Every subsequence has a further subsequence along which, for almost every sample, all
conditional hypotheses hold along that sample sequence
(`exists_subseq_ae_eventually_notMem`, applied to a countable family of events: compact
classes are exhausted by countably many compacts `Kc m`, and the thresholds `ε`, `η` range over
`1/(j+1)`). Along such a sample sequence the fixed-sample argmax theorem
(`EmpiricalProcess.CubeRoot.weakConv_argmax_add_drift`, van der Vaart and Wellner (2023),
Theorem 3.2.2, p. 394) gives weak convergence of the conditional laws. Hence `∫ f d(νₙ ∘ Sₙ⁻¹)`
converges in outer probability for every bounded Lipschitz `f` (measurable in the data by
Fubini's theorem), and this is conditional weak convergence in probability for a tight limit
(Theorem 1.13.1, p. 76, `condWeakConvOuterProb_of_forall_lipschitz`).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

/-! ### Subsequences and countably many events -/

/-- **Almost sure subsequences for countably many sequences of events.** If
`μ*(A k n) → 0` as `n → ∞` for each `k` in a countable index set, then every subsequence `φ` has
a further subsequence `ψ` such that almost every `ω` lies, for every `k`, in only finitely many of
the `A k (φ (ψ n))`. The sets need not be measurable. (For one sequence of events this is the
event form of Lemma 1.9.2 (ii), van der Vaart and Wellner (2023), p. 52.) -/
theorem exists_subseq_ae_eventually_notMem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Countable κ] {A : κ → ℕ → Set Ω}
    (hA : ∀ k, Tendsto (fun n => μ (A k n)) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂μ, ∀ k, ∀ᶠ n in atTop, ω ∉ A k (φ (ψ n)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨id, strictMono_id, Eventually.of_forall fun ω k => isEmptyElim k⟩
  obtain ⟨e, he⟩ := exists_surjective_nat κ
  set B : ℕ → ℕ → Set Ω := fun j m => ⋃ i ∈ Finset.range (j + 1), A (e i) m with hBdef
  have hB : ∀ j, ∀ᶠ m in atTop, μ (B j (φ m)) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    have hsum : Tendsto (fun m => ∑ i ∈ Finset.range (j + 1), μ (A (e i) (φ m))) atTop
        (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (j + 1))
        fun i _ => (hA (e i)).comp hφ.tendsto_atTop
    have hpos : (0 : ℝ≥0∞) < 2⁻¹ ^ j := ENNReal.pow_pos (by simp) j
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum) _ hpos] with m hm
    exact (measure_biUnion_finset_le _ _).trans hm
  obtain ⟨ψ, hψ, hψB⟩ := extraction_forall_of_eventually hB
  refine ⟨ψ, hψ, ?_⟩
  have hfin : ∑' j, μ (B j (φ (ψ j))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hψB)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (by simp)
  have hnull := measure_limsup_atTop_eq_zero hfin
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω k
  obtain ⟨i, rfl⟩ := he k
  have hev : ∀ᶠ j in atTop, ω ∉ B j (φ (ψ j)) := by
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
    exact hω
  filter_upwards [hev, eventually_ge_atTop i] with j hj hij hmem
  exact hj (mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hij)) hmem)

/-- A nonnegative net that is eventually at most `1/(j+1)` for every `j` tends to `0`. -/
theorem tendsto_zero_of_forall_eventually_le_inv {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (h0 : ∀ᶠ i in l, 0 ≤ u i) (h : ∀ j : ℕ, ∀ᶠ i in l, u i ≤ 1 / ((j : ℝ) + 1)) :
    Tendsto u l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [h0, h j] with i hi0 hij
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hi0]
  exact hij.trans_lt hj

/-! ### Restriction in `ℓ^∞` -/

/-- Restriction `ℓ^∞(K') → ℓ^∞(K)` for `K ⊆ K'`. -/
noncomputable def lInfRestrict {T : Type*} {K K' : Set T} (h : K ⊆ K') (z : LInf K') : LInf K :=
  ⟨fun s => z (inclusion h s), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨s, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

@[simp] theorem lInfRestrict_apply {T : Type*} {K K' : Set T} (h : K ⊆ K') (z : LInf K')
    (s : K) : lInfRestrict h z s = z (inclusion h s) := rfl

theorem lipschitzWith_lInfRestrict {T : Type*} {K K' : Set T} (h : K ⊆ K') :
    LipschitzWith 1 (lInfRestrict h) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun s => ?_
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) _

theorem continuous_lInfRestrict {T : Type*} {K K' : Set T} (h : K ⊆ K') :
    Continuous (lInfRestrict h) :=
  (lipschitzWith_lInfRestrict h).continuous

/-! ### Weak convergence of laws of measurable maps -/

section LawsOfMaps

variable {ι : Type*} {l : Filter ι} {W : ι → Type*} [∀ i, MeasurableSpace (W i)]
  {ν : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (ν i)]

/-- For measurable maps, `d_BL(νᵢ ∘ Xᵢ⁻¹, L) → 0` implies `Xᵢ ⇝ L` (on any pseudometric space;
`tendsto_of_tendsto_dBL`). -/
theorem weakConv_of_tendsto_dBL_map [l.IsCountablyGenerated] {B : Type*} [PseudoMetricSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {X : ∀ i, W i → B} (hX : ∀ i, Measurable (X i))
    {L : Measure B} [IsProbabilityMeasure L]
    (h : Tendsto (fun i => dBL ((ν i).map (X i)) L) l (𝓝 0)) : WeakConv ν X l L := by
  intro f
  have hμ : ∀ i, IsProbabilityMeasure ((ν i).map (X i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 inferInstance
  set μs : ι → ProbabilityMeasure B := fun i => ⟨(ν i).map (X i), hμ i⟩
  have ht := tendsto_of_tendsto_dBL (μs := μs) (μ := ⟨L, inferInstance⟩) h
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht) f).congr fun i => ?_
  change ∫ x, f x ∂(ν i).map (X i) = _
  rw [outerExp_eq_integral (isBoundedMap_comp f (X i)) (f.continuous.measurable.comp (hX i)),
    integral_map (hX i).aemeasurable f.continuous.aestronglyMeasurable]

/-- For measurable maps, `Xᵢ ⇝ L` gives `∫ f d(νᵢ ∘ Xᵢ⁻¹) → ∫ f dL` for bounded continuous
`f`. -/
theorem tendsto_integral_map_of_weakConv {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] {X : ∀ i, W i → B} (hX : ∀ i, Measurable (X i)) {L : Measure B}
    (h : WeakConv ν X l L) (f : B →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f x ∂(ν i).map (X i)) l (𝓝 (∫ x, f x ∂L)) := by
  refine (h f).congr fun i => ?_
  rw [outerExp_eq_integral (isBoundedMap_comp f (X i)) (f.continuous.measurable.comp (hX i)),
    integral_map (hX i).aemeasurable f.continuous.aestronglyMeasurable]

end LawsOfMaps

/-! ### From joint to conditional statements -/

/-- **Joint `o_P(1)` gives conditional `o_P(1)` in probability** (Markov's inequality and
Fubini's theorem): if `(μ ⊗ νᵢ)*(Aᵢ) → 0` for sets `Aᵢ ⊆ Ω × Wᵢ` (not necessarily measurable),
then for every `η > 0`, `μ*(νᵢ(Aᵢ(ω)) > η) → 0`, where `Aᵢ(ω)` is the section at `ω`. With
`Aᵢ` the event that near maximization fails by `ε rᵢ⁻²`, this turns the near-maximization
hypothesis of Theorem 1 (p. 2210), read under the joint law of data and bootstrap draw, into
the conditional form used in `condWeakConvOuterProb_argmax_add_drift`. -/
theorem tendsto_measure_lt_measure_prodMk_preimage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {W : ι → Type*} [∀ i, MeasurableSpace (W i)]
    {ν : ∀ i, Measure (W i)} [∀ i, SFinite (ν i)] {A : ∀ i, Set (Ω × W i)}
    (hA : Tendsto (fun i => (μ.prod (ν i)) (A i)) l (𝓝 0)) {η : ℝ≥0∞} (hη : 0 < η) :
    Tendsto (fun i => μ {ω | η < ν i (Prod.mk ω ⁻¹' A i)}) l (𝓝 0) := by
  rcases eq_or_ne η ∞ with rfl | hηt
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (𝓝 0))
  have hdiv : Tendsto (fun i => (μ.prod (ν i)) (A i) / η) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const hA (Or.inr hη.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun _ => zero_le)
    fun i => ?_
  set T := toMeasurable (μ.prod (ν i)) (A i)
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hmeas : Measurable fun ω => ν i (Prod.mk ω ⁻¹' T) := measurable_measure_prodMk_left hT
  calc μ {ω | η < ν i (Prod.mk ω ⁻¹' A i)}
      ≤ μ {ω | η ≤ ν i (Prod.mk ω ⁻¹' T)} := measure_mono fun ω hω =>
        hω.le.trans (measure_mono (preimage_mono (subset_toMeasurable _ _)))
    _ ≤ (∫⁻ ω, ν i (Prod.mk ω ⁻¹' T) ∂μ) / η :=
        meas_ge_le_lintegral_div hmeas.aemeasurable hη.ne' hηt
    _ = (μ.prod (ν i)) (A i) / η := by
        rw [← Measure.prod_apply hT, measure_toMeasurable]

/-! ### The conditional argmax theorem -/

section CondArgmax

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ν : ∀ n, Measure (W n)}
  [∀ n, IsProbabilityMeasure (ν n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **The conditional argmax continuous mapping theorem with a data-dependent drift** (the step
of the proof of display (10), p. 2217, where it is invoked as "the argmax continuous mapping
theorem"; the unconditional version is van der Vaart and Wellner (2023), Theorem 3.2.2,
p. 394). Data `ω ∈ (Ω, μ)`, bootstrap draws `w ∈ (Wₙ, νₙ)`, an index space `T` exhausted by
countably many compacts `Kc m` (for `T` proper, closed balls). If

* `hconv`: the processes `Gₙ(ω, w, ·)` converge conditionally in probability to `G'` in
  `ℓ^∞(K)` for every compact `K`, with measurable sections `w ↦ Gₙ(ω, w)|_K`;
* `hq`: the data-dependent drifts `qₙ(ω, ·)` converge to `q'` uniformly on compacta in outer
  probability, and are bounded on compacta;
* `hntight`: `Sₙ(ω, w)` is conditionally tight in probability: for every `ε > 0` a compact `K`
  with `μ*(νₙ(Sₙ ∉ K) > ε) → 0`;
* `hnear`: `Sₙ` maximizes `Gₙ + qₙ` up to `o_P(1)` conditionally in probability:
  `μ*(νₙ(∃ t, (Gₙ + qₙ)(Sₙ) + ε < (Gₙ + qₙ)(t)) > η) → 0` for all `ε, η > 0`;
* `hpath`, `hltight`: almost all paths of `G' + q'` are upper semicontinuous with a unique
  maximum at `ŝ`, measurable and tight;
* `hsnm`: `(ω, w) ↦ Sₙ(ω, w)` is measurable,

then `Sₙ ⇝_P ŝ`: `d_BL(νₙ ∘ Sₙ(ω, ·)⁻¹, L(ŝ)) → 0` in outer probability. Conditional tightness
is stronger than tightness under the joint law (see the module docstring). -/
theorem condWeakConvOuterProb_argmax_add_drift {T : Type*} [MetricSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] (Kc : ℕ → Set T) (hKc : ∀ m, IsCompact (Kc m))
    (hcof : ∀ K, IsCompact K → ∃ m, K ⊆ Kc m)
    {G : ∀ n, Ω → W n → T → ℝ} {GK : ∀ K : Set T, ∀ n, Ω → W n → LInf K}
    (hGK : ∀ K : Set T, IsCompact K → ∀ n ω w (t : K), GK K n ω w t = G n ω w t)
    (hGKm : ∀ K : Set T, IsCompact K → ∀ n ω, Measurable (GK K n ω))
    {G' : Ω' → T → ℝ} {GK' : ∀ K : Set T, Ω' → LInf K}
    (hGK' : ∀ K : Set T, IsCompact K → ∀ ω' (t : K), GK' K ω' t = G' ω' t)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K →
      CondWeakConvOuterProb μ (fun n ω => (ν n).map (GK K n ω)) atTop (P.map (GK' K)))
    {q : ℕ → Ω → T → ℝ} {q' : T → ℝ}
    (hqb : ∀ K : Set T, IsCompact K → ∀ n ω, BddAbove (range fun t : K => ‖q n ω t‖))
    (hq'b : ∀ K : Set T, IsCompact K → BddAbove (range fun t : K => ‖q' t‖))
    (hq : ∀ K : Set T, IsCompact K → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ∃ t ∈ K, ε < |q n ω t - q' t|}) atTop (𝓝 0))
    {sn : ∀ n, Ω → W n → T} (hsnm : ∀ n, Measurable (Function.uncurry (sn n)))
    {sl : Ω' → T} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P, UpperSemicontinuous (fun t => G' ω' t + q' t) ∧
      ∀ t, t ≠ sl ω' → G' ω' t + q' t < G' ω' (sl ω') + q' (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε)
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      Tendsto (fun n => μ {ω | ENNReal.ofReal ε < ν n {w | sn n ω w ∉ K}}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n => μ {ω | η < ν n {w | ∃ t,
      G n ω w (sn n ω w) + q n ω (sn n ω w) + ε < G n ω w t + q n ω t}}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun n ω => (ν n).map (sn n ω)) atTop (P.map sl) := by
  have hsnω : ∀ n ω, Measurable (sn n ω) := fun n ω => (hsnm n).comp measurable_prodMk_left
  have : ∀ n ω, IsProbabilityMeasure ((ν n).map (sn n ω)) := fun n ω =>
    (Measure.isProbabilityMeasure_map_iff (hsnω n ω).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map sl) :=
    (Measure.isProbabilityMeasure_map_iff hslm.aemeasurable).2 inferInstance
  -- the limit is tight
  have hL : IsTightMeasureSet {P.map sl} := by
    refine isTightMeasureSet_singleton_of_le fun ε hε => ?_
    obtain ⟨K, hK, hPK⟩ := hltight ε hε
    refine ⟨K, hK, ?_⟩
    rw [Measure.map_apply hslm hK.isClosed.measurableSet]
    have h1 : P (sl ⁻¹' K) = 1 - P {ω' | sl ω' ∉ K} := by
      have := prob_compl_eq_one_sub (μ := P) (hslm hK.isClosed.measurableSet).compl
      rwa [compl_compl] at this
    rw [h1]
    calc ENNReal.ofReal (1 - ε) = 1 - ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
      _ ≤ 1 - P {ω' | sl ω' ∉ K} := tsub_le_tsub_left hPK 1
  refine condWeakConvOuterProb_of_forall_lipschitz hL fun f ⟨C, hC⟩ ⟨Lf, hLf⟩ => ?_
  set fb : T →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hLf.continuous C
    fun x => by rw [Real.norm_eq_abs]; exact hC x
  have hfb : ∀ x, fb x = f x := fun _ => rfl
  -- measurability in the data of the conditional expectations
  have hm : ∀ n, Measurable fun ω => ∫ x, f x ∂(ν n).map (sn n ω) := by
    intro n
    have : (fun ω => ∫ x, f x ∂(ν n).map (sn n ω)) = fun ω => ∫ w, f (sn n ω w) ∂ν n :=
      funext fun ω => integral_map (hsnω n ω).aemeasurable
        hLf.continuous.aestronglyMeasurable
    rw [this]
    exact ((hLf.continuous.measurable.comp (hsnm n)).stronglyMeasurable.integral_prod_right'
      (ν := ν n)).measurable
  rw [tendstoOuterProb_iff_subseq]
  intro φ hφ
  -- the countable family of events
  choose Kt hKt hKtlim using fun m : ℕ => hntight (1 / ((m : ℝ) + 1)) (by positivity)
  let A1 : ℕ × ℕ → ℕ → Set Ω := fun p n =>
    {ω | 1 / ((p.2 : ℝ) + 1) < dBL ((ν n).map (GK (Kc p.1) n ω)) (P.map (GK' (Kc p.1)))}
  let A2 : ℕ × ℕ → ℕ → Set Ω := fun p n =>
    {ω | ∃ t ∈ Kc p.1, 1 / ((p.2 : ℝ) + 1) < |q n ω t - q' t|}
  let A3 : ℕ → ℕ → Set Ω := fun m n =>
    {ω | ENNReal.ofReal (1 / ((m : ℝ) + 1)) < ν n {w | sn n ω w ∉ Kt m}}
  let A4 : ℕ × ℕ → ℕ → Set Ω := fun p n =>
    {ω | ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹ < ν n {w | ∃ t, G n ω w (sn n ω w) + q n ω (sn n ω w) +
      1 / ((p.1 : ℝ) + 1) < G n ω w t + q n ω t}}
  have hA : ∀ k, Tendsto (fun n => μ (Sum.elim A1 (Sum.elim A2 (Sum.elim A3 A4)) k n)) atTop
      (𝓝 0) := by
    rintro (p | p | m | p)
    · exact (condWeakConvOuterProb_iff.1 (hconv _ (hKc p.1))) _ (by positivity)
    · exact hq _ (hKc p.1) _ (by positivity)
    · exact hKtlim m
    · exact hnear _ (by positivity) _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))
  obtain ⟨ψ, hψ, hae⟩ := exists_subseq_ae_eventually_notMem hA hφ
  refine ⟨ψ, hψ, TendstoAS.tendstoOuterAS_of_measurable ?_
    fun i => (hm _).edist measurable_const⟩
  filter_upwards [hae] with ω hω
  set N : ℕ → ℕ := fun i => φ (ψ i)
  have h1 : ∀ p, ∀ᶠ i in atTop, ω ∉ A1 p (N i) := fun p => hω (Sum.inl p)
  have h2 : ∀ p, ∀ᶠ i in atTop, ω ∉ A2 p (N i) := fun p => hω (Sum.inr (Sum.inl p))
  have h3 : ∀ m, ∀ᶠ i in atTop, ω ∉ A3 m (N i) := fun m => hω (Sum.inr (Sum.inr (Sum.inl m)))
  have h4 : ∀ p, ∀ᶠ i in atTop, ω ∉ A4 p (N i) := fun p => hω (Sum.inr (Sum.inr (Sum.inr p)))
  -- conditional process convergence along the sample sequence
  have hconvω : ∀ K, IsCompact K → WeakConv (fun i => ν (N i)) (fun i => GK K (N i) ω) atTop
      (P.map (GK' K)) := by
    intro K hK
    obtain ⟨m, hKm⟩ := hcof K hK
    have hm' : WeakConv (fun i => ν (N i)) (fun i => GK (Kc m) (N i) ω) atTop
        (P.map (GK' (Kc m))) := by
      have : IsProbabilityMeasure (P.map (GK' (Kc m))) :=
        (Measure.isProbabilityMeasure_map_iff (hGK'm _ (hKc m))).2 inferInstance
      refine weakConv_of_tendsto_dBL_map (fun i => hGKm _ (hKc m) _ ω) ?_
      refine tendsto_zero_of_forall_eventually_le_inv
        (Eventually.of_forall fun _ => dBL_nonneg _ _) fun j => ?_
      filter_upwards [h1 (m, j)] with i hi
      exact not_lt.1 hi
    have hmap := hm'.map (continuous_lInfRestrict hKm)
    rw [AEMeasurable.map_map_of_aemeasurable
      (continuous_lInfRestrict hKm).measurable.aemeasurable (hGK'm _ (hKc m))] at hmap
    have hG'eq : lInfRestrict hKm ∘ GK' (Kc m) = GK' K := by
      funext ω'
      ext t
      simp only [Function.comp_apply, lInfRestrict_apply, hGK' _ (hKc m), hGK' _ hK]
    have hGeq : (fun i w => lInfRestrict hKm (GK (Kc m) (N i) ω w)) =
        fun i => GK K (N i) ω := by
      funext i w
      ext t
      simp only [lInfRestrict_apply, hGK _ (hKc m), hGK _ hK]
    rwa [hG'eq, hGeq] at hmap
  have hqω : ∀ K : Set T, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ t ∈ K, |q (N i) ω t - q' t| ≤ ε := by
    intro K hK ε hε
    obtain ⟨m, hKm⟩ := hcof K hK
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [h2 (m, j)] with i hi t ht
    simp only [A2, mem_ofPred_eq, not_exists, not_and, not_lt] at hi
    exact (hi t (hKm ht)).trans hj.le
  have htightω : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => ν (N i) {w | sn (N i) ω w ∉ K}) atTop ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨Kt m, hKt m, limsup_le_of_le (by isBoundedDefault) ?_⟩
    filter_upwards [h3 m] with i hi
    exact (not_lt.1 hi).trans (ENNReal.ofReal_le_ofReal hm.le)
  have hnearω : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => ν (N i) {w | ∃ t,
      G (N i) ω w (sn (N i) ω w) + q (N i) ω (sn (N i) ω w) + ε <
        G (N i) ω w t + q (N i) ω t}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    obtain ⟨j, hj⟩ := exists_inv_natSucc_lt hη
    filter_upwards [h4 (k, j)] with i hi
    refine (measure_mono fun w hw => ?_).trans ((not_lt.1 hi).trans hj.le)
    obtain ⟨t, ht⟩ := hw
    exact ⟨t, by linarith⟩
  have hwc := weakConv_argmax_add_drift (μ := fun i => ν (N i)) (l := atTop)
    (G := fun i w => G (N i) ω w) (GK := fun K i => GK K (N i) ω)
    (fun K hK i w t => hGK K hK (N i) ω w t) hGK' hGK'm hconvω
    (q := fun i => q (N i) ω) (fun K hK i => hqb K hK (N i) ω) hq'b hqω
    (sn := fun i => sn (N i) ω) hslm hpath hltight htightω hnearω
  simpa only [hfb] using tendsto_integral_map_of_weakConv (fun i => hsnω (N i) ω) hwc fb

end CondArgmax

/-! ### Theorem 1, display (10) -/

section Theorem1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ν : ∀ n, Measure (W n)}
  [∀ n, IsProbabilityMeasure (ν n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Theorem 1, display (10)** (p. 2210), in the paper's form of conditional weak convergence
in probability, from the high-level conditions of its proof (p. 2217):
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) + Q₀(s)}`, `Q₀(s) = −½ s′H₀s`, i.e.
`d_BL(L(rₙ(θ̃*ₙ − θ̂ₙ) | data), L(ŝ)) → 0` in outer probability.

The data `ω` live on `(Ω, μ)`, the bootstrap draw `w` on `(Wₙ, νₙ)`. The hypotheses:
* `hθhat`, `hint`: `θ̂ₙ →_P θ₀`, an interior point of `Θ` (Condition CRA (ii) and (9));
* `hH`: `H̃ₙ →_P H₀` in operator norm, a hypothesis of Theorem 1; with `hr : rₙ → ∞` it gives
  `Q̃ₙ →_P Q₀` uniformly on compacta (Lemma A.7, `tendsto_measure_localize_quadDrift`);
* `hconv`: the bootstrap process `Ĝ*ₙ(s) = rₙ²(M̂*ₙ(θ̂ₙ + s/rₙ) − M̂*ₙ(θ̂ₙ) − M̂ₙ(θ̂ₙ + s/rₙ) +
  M̂ₙ(θ̂ₙ)) 1{θ̂ₙ + s/rₙ ∈ Θ}` (equal to the reshaped `G̃*ₙ`, `localize_reshape_sub_reshape`)
  satisfies `Ĝ*ₙ ⇝_P G₀` in `ℓ^∞(K)` for every compact `K` (Lemmas A.9 and A.10), with
  measurable sections (`hGKm`);
* `hntight`: `rₙ(θ̃*ₙ − θ̂ₙ)` is conditionally tight in probability. Joint `O_P(1)` (Lemma A.8)
  alone does not give this; together with the other hypotheses it does on a proper space, by
  the argmax inequality on compacts: the reduction is
  `exists_isCompact_tendsto_measure_lt_measure_notMem_of_jointTight`, and the resulting form
  of display (10) is `condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate`;
* `hnear`: `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(rₙ⁻²)` conditionally in probability, with
  `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (p. 2210; `sampleMean_reshapedLoss`); the
  joint form of Theorem 1 implies it (`tendsto_measure_lt_measure_prodMk_preimage`);
* `hθhatm`, `hθtm`: measurability of `θ̂ₙ` and of `(ω, w) ↦ θ̃*ₙ`;
* `hpath`, `hltight`: almost all paths of `G₀ + Q₀` upper semicontinuous with a unique maximum
  at a measurable, tight `ŝ` (the conditions the paper calls "easily verified", p. 2216).

`Mstar n ω w` is any criterion; for the nonparametric bootstrap it is
`sampleMean m (fun i => z (w i))` built from the data `z = z(ω)` and the resampling indices
`w : Fin n → Fin n`. -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax {Θ : Set E} {θ0 : E} {δ : ℝ}
    (hδ : 0 < δ) (hint : ball θ0 δ ⊆ Θ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {Mhat : ℕ → Ω → E → ℝ} {Mstar : ∀ n, Ω → W n → E → ℝ}
    {GK : ∀ K : Set E, ∀ n, Ω → W n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω w (s : K),
      GK K n ω w s = localize Θ (r n) (θhat n ω) (Mstar n ω w - Mhat n ω) s)
    (hGKm : ∀ K : Set E, IsCompact K → ∀ n ω, Measurable (GK K n ω))
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P)
    (hconv : ∀ K, IsCompact K →
      CondWeakConvOuterProb μ (fun n ω => (ν n).map (GK K n ω)) atTop (P.map (G0K K)))
    {θt : ∀ n, Ω → W n → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n => μ {ω | η < ν n {w |
      ∃ θ ∈ Θ, reshape (Mstar n ω w) (Mhat n ω) (θhat n ω) (Ht n ω) (θt n ω w) + ε / r n ^ 2 <
        reshape (Mstar n ω w) (Mhat n ω) (θhat n ω) (Ht n ω) θ}}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ Tendsto (fun n => μ {ω |
      ENNReal.ofReal ε < ν n {w | r n • (θt n ω w - θhat n ω) ∉ K}}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P, UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (ν n).map fun w => r n • (θt n ω w - θhat n ω)) atTop (P.map sl) := by
  refine condWeakConvOuterProb_argmax_add_drift (fun m : ℕ => closedBall (0 : E) m)
    (fun m => isCompact_closedBall _ _) (fun K hK => ?_)
    (G := fun n ω w => localize Θ (r n) (θhat n ω) (Mstar n ω w - Mhat n ω)) hGK hGKm hG0K
    hG0Km hconv (q := fun n ω => localize Θ (r n) (θhat n ω) (quadDrift (θhat n ω) (Ht n ω)))
    (q' := fun s => -(1 / 2) * H s s)
    (fun K hK n ω => bddAbove_quad_of_isCompact hK (abs_localize_quadDrift_le (Ht n ω)))
    (fun K hK => bddAbove_quad_of_isCompact hK (abs_quad_le H)) (fun K hK ε hε => ?_)
    (fun n => measurable_const.smul ((hθtm n).sub ((hθhatm n).comp measurable_fst)))
    hslm hpath hltight hntight (fun ε hε η hη => ?_)
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨m, hm⟩ := exists_nat_ge R
    exact ⟨m, fun s hs => mem_closedBall_zero_iff.2 ((hR s hs).trans hm)⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_localize_quadDrift (μ := fun _ => μ) hr hδ hint
        (fun η hη => hθhat η hη) (fun η hη => by simpa [dist_eq_norm] using hH η hη) R hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    obtain ⟨s, hs, hlt⟩ := hω
    exact ⟨s, hR s hs, hlt⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnear ε hε η hη)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hr.eventually_gt_atTop 0] with n hrn
    refine measure_mono fun ω hω => ?_
    refine lt_of_lt_of_le hω (measure_mono fun w hw => ?_)
    obtain ⟨s, hs⟩ := hw
    simp only [← localize_reshape] at hs
    exact exists_lt_of_exists_localize_lt hrn.ne' (hθhatΘ n ω) (hθtΘ n ω w) ⟨s, hs⟩

/-- **Theorem 1, display (10)**, from the high-level conditions of the proof, with near
maximization in the paper's joint form (p. 2210): `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(rₙ⁻²)` under the
joint law `μ ⊗ νₙ` of data and bootstrap draw, i.e. `(μ ⊗ νₙ)*(near maximization fails by
ε rₙ⁻²) → 0` for every `ε > 0`. The conditional form required by
`condWeakConvOuterProb_reshapedBootstrap_argmax` follows from
`tendsto_measure_lt_measure_prodMk_preimage`; the other hypotheses are as there (in particular
`hntight` is the conditional tightness discussed in the module docstring). -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointNear {Θ : Set E} {θ0 : E}
    {δ : ℝ} (hδ : 0 < δ) (hint : ball θ0 δ ⊆ Θ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {Mhat : ℕ → Ω → E → ℝ} {Mstar : ∀ n, Ω → W n → E → ℝ}
    {GK : ∀ K : Set E, ∀ n, Ω → W n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω w (s : K),
      GK K n ω w s = localize Θ (r n) (θhat n ω) (Mstar n ω w - Mhat n ω) s)
    (hGKm : ∀ K : Set E, IsCompact K → ∀ n ω, Measurable (GK K n ω))
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P)
    (hconv : ∀ K, IsCompact K →
      CondWeakConvOuterProb μ (fun n ω => (ν n).map (GK K n ω)) atTop (P.map (G0K K)))
    {θt : ∀ n, Ω → W n → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ.prod (ν n)) {p | ∃ θ ∈ Θ,
      reshape (Mstar n p.1 p.2) (Mhat n p.1) (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) +
          ε / r n ^ 2 <
        reshape (Mstar n p.1 p.2) (Mhat n p.1) (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ Tendsto (fun n => μ {ω |
      ENNReal.ofReal ε < ν n {w | r n • (θt n ω w - θhat n ω) ∉ K}}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P, UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (ν n).map fun w => r n • (θt n ω w - θhat n ω)) atTop (P.map sl) :=
  condWeakConvOuterProb_reshapedBootstrap_argmax hδ hint hr hθhatm hθhat hθhatΘ hH hGK hGKm
    hG0K hG0Km hconv hθtm hθtΘ
    (fun ε hε _ hη => tendsto_measure_lt_measure_prodMk_preimage (hnear ε hε) hη)
    hntight hslm hpath hltight

end Theorem1

/-! ### Non-vacuity -/

section Example

/-- **Non-vacuity of `condWeakConvOuterProb_reshapedBootstrap_argmax`**: a degenerate,
deterministic instance with `E = ℝ`, `Θ = ℝ`, `θ₀ = θ̂ₙ = θ̃*ₙ = 0`, `rₙ = n + 1`,
`H̃ₙ = H₀ = 1` (the form `(s, t) ↦ st`), `M̂ₙ = M̂*ₙ = 0` and `G₀ = 0`, so that
`argmax_s {G₀(s) + Q₀(s)} = argmax_s (−s²/2) = 0`. All hypotheses hold and the conclusion is the
(trivial) conditional convergence of the point masses at `0`. An instance with a nondegenerate
Gaussian limit needs the bootstrap process convergence of Lemmas A.9 and A.10 for a concrete
model, which is not formalized. -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_example :
    CondWeakConvOuterProb (Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) => (Measure.dirac ()).map
        fun _ : Unit => ((n : ℝ) + 1) • ((0 : ℝ) - 0)) atTop
      ((Measure.dirac ()).map fun _ : Unit => (0 : ℝ)) := by
  have hH : ∀ s : ℝ, ContinuousLinearMap.mul ℝ ℝ s s = s * s := fun _ => rfl
  refine condWeakConvOuterProb_reshapedBootstrap_argmax (E := ℝ) (Θ := univ) (θ0 := 0)
    one_pos (subset_univ _) (r := fun n : ℕ => (n : ℝ) + 1)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (θhat := fun _ _ => 0) (fun _ => measurable_const) ?_ (fun _ _ => mem_univ _)
    (Ht := fun _ _ => ContinuousLinearMap.mul ℝ ℝ) (H := ContinuousLinearMap.mul ℝ ℝ) ?_
    (Mhat := fun _ _ => 0) (Mstar := fun _ _ _ => 0) (GK := fun _ _ _ _ => 0) ?_
    (fun _ _ _ _ => measurable_const) (G0 := fun _ => 0) (G0K := fun _ _ => 0) ?_
    (fun _ _ => aemeasurable_const) ?_ (θt := fun _ _ _ => 0) (fun _ => measurable_const)
    (fun _ _ _ => mem_univ _) ?_ ?_ (sl := fun _ => 0) measurable_const ?_ ?_
  · intro ε hε
    simp [not_lt.2 hε.le]
  · intro ε hε
    simp [not_lt.2 hε.le]
  · intro K _ n ω w s
    simp [localize]
  · intro K _ ω' s
    rfl
  · intro K _
    rw [condWeakConvOuterProb_iff]
    intro ε hε
    simp [dBL, not_lt.2 hε.le]
  · intro ε hε η hη
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
    symm
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    exfalso
    refine absurd hω (not_lt.2 ((measure_mono_null (fun w hw => ?_) measure_empty).le.trans
      zero_le))
    exfalso
    obtain ⟨θ, -, hθ⟩ := hw
    simp only [reshape, quadDrift, sub_zero, sub_self, hH, zero_add] at hθ
    have : 0 < ε / ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith [sq_nonneg θ]
  · intro ε hε
    exact ⟨{0}, isCompact_singleton, by simp⟩
  · refine Eventually.of_forall fun _ => ⟨?_, fun s hs => ?_⟩
    · exact (continuous_const.add (continuous_const.mul
        ((ContinuousLinearMap.mul ℝ ℝ).continuous₂.comp
          (continuous_id.prodMk continuous_id)))).upperSemicontinuous
    · simp only [hH, Pi.zero_apply, zero_add]
      have : 0 < s * s := mul_self_pos.2 hs
      linarith
  · intro ε hε
    exact ⟨{0}, isCompact_singleton, by simp⟩

end Example

end CubeRoot

end EmpiricalProcess
