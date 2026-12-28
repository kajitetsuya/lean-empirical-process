/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.SeparableBanachMoments
import EmpiricalProcess.Bootstrap.AlmostSureConverse
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeIff
import EmpiricalProcess.Statistics.Permutation
import EmpiricalProcess.Weak.Portmanteau

/-!
# The converse bootstrap theorems in a separable Banach space; Examples 2.1.9 and 2.1.10

Giné and Zinn (1990), *Bootstrapping general empirical measures*, Ann. Probab. 18, 851–869:
Theorem 3.1 (p. 862; proof of (b) ⇒ (a), pp. 863–864) and Remark 2.5 (p. 860) in the directions
"bootstrap ⇒ CLT", for random elements of a separable Banach space; and van der Vaart and
Wellner (2023), Examples 2.1.9 and 2.1.10 (p. 141, in §2.1.4, pp. 140–142). The directions
"CLT ⇒ bootstrap" are `tendsto_measure_dBL_banachBootLaw_of_clt` and
`ae_tendsto_dBL_banachBootLaw` (`EmpiricalProcess.Bootstrap.SeparableBanachMoments`,
`EmpiricalProcess.Bootstrap.SeparableBanach`).

Let `Y₀, Y₁, …` be i.i.d. Borel random elements of a separable Banach space `E`, let `ν` be a
Borel probability measure on `E`, and let `L*ₙ(ω)` be the conditional law, given
`Y₀(ω), …, Y_{n−1}(ω)`, of Efron's bootstrap sum `n^{-1/2} ∑_{j<n} (Y_{I j} − Ȳₙ)`
(`banachBootLaw`).

* **Theorem 3.1, (b) ⇒ (a)**: if `P*(d_BL(L*ₙ, ν) > ε) → 0` for every `ε > 0`, then
  `E‖Y₀‖ < ∞` and `n^{-1/2} ∑_{i<n} (Yᵢ − EY₀) ⇝ ν`: the bootstrap limit is the CLT limit (the
  paper's "`G = G_P`", (3.13), p. 864). With (a) ⇒ (b): the CLT with limit `ν` holds if and only
  if the bootstrap converges to `ν` in outer probability, with no moment hypothesis on either side.
* **Remark 2.5, (⇐)**: if `d_BL(L*ₙ, ν) → 0` almost surely, then in addition `E‖Y₀‖² < ∞`.
  With (⇒): `E‖Y₀‖² < ∞` and the CLT with limit `ν` hold if and only if the bootstrap converges
  to `ν` almost surely.
* **Example 2.1.9**: the CLT holds in `E` if and only if the unit ball of the dual,
  `{x ↦ f x : ‖f‖ ≤ 1}`, is Donsker for the law of `Y₀`; and likewise for the countable class
  `{b_k}` of a norming sequence in that ball.
* **Example 2.1.10**: for a process `Z(t, x)`, `t ∈ T`, the i.i.d. processes `Z(·, Xᵢ)` satisfy
  the CLT in `ℓ^∞(T)` if and only if the class `{Z(t, ·) : t ∈ T}` is `P`-Donsker.

## Route

1. Weak convergence pulls back along a closed embedding `J` (Tietze extension,
   `WeakConv.of_comp_isClosedEmbedding`), and a weak limit of `J(Xₙ)` is carried by the closed
   range of `J` (portmanteau), so it is the image of a Borel probability measure
   (`WeakConv.exists_map_eq_of_isClosedEmbedding`). For the isometry `ι : x ↦ (b_k x)_k` of `E`
   into `ℓ^∞({b_k})` this turns the Donsker property of `{b_k}` into the CLT in `E`; the envelope
   `‖·‖` is integrable by van der Vaart and Wellner (2023), Corollary 2.3.13 (p. 179)
   (`integrable_and_exists_weakConv_banachSum_of_isDonsker_dualClass`). For the isometry
   `rangeReindex : ℓ^∞({Z(t, ·)}) → ℓ^∞(T)` it gives Example 2.1.10. For the whole unit ball of
   the dual, Donsker ⇒ CLT passes to the subclass `{b_k}` (`IsDonsker.mono`), and CLT ⇒ Donsker
   maps the CLT along the continuous `x ↦ (f ↦ f x)`
   (`isDonsker_dualBallClass_of_weakConv_banachSum`).
2. Theorem 3.1, (b) ⇒ (a): `ω ↦ d_BL(L*ₙ(ω), ν)` is measurable (`measurable_dBL_banachBootLaw`),
   so the hypothesis holds on the canonical space `(E^∞, P^∞)`, and there for the bootstrap
   process of `{b_k}` in `ℓ^∞` with limit `ι_*ν` (`d_BL` is invariant under the isometry,
   `dBL_map_eq_of_isometry`). The bootstrap process of the countable class is jointly measurable
   in the data and the resampling indices, which gives the product-space mode
   `ProdCondWeakConvOuterProb`; van der Vaart and Wellner (2023), Theorem 3.7.1, (iii) ⇒ (i)
   (p. 494), under the finite envelope `‖·‖`
   (`isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`), makes `{b_k}` Donsker.
   Step 1 gives `E‖Y₀‖ < ∞` and a CLT limit `ν₀`; the forward theorem gives `L*ₙ → ν₀` in outer
   probability, so `ν₀ = ν` (`eq_of_tendsto_measure_dBL`). Giné and Zinn argue instead through
   subsequences, infinitesimality and the converse CLT on the line (pp. 863–864).
3. Remark 2.5, (⇐): almost sure convergence of the measurable `d_BL(L*ₙ, ν)` gives convergence
   in probability, hence step 2. The moment `E‖Y₀‖² < ∞` is the moment part of Theorem 3.7.2,
   (iii) ⇒ (i) (p. 494; `lintegral_envSup_sq_ne_top_of_ae_tendsto_dBL_bootLawLInf`) for the class
   `{b_k}`, whose envelope `sup_k |b_k|` is the norm (`envSup_dualClass`).

## Main results

* `WeakConv.of_comp_isClosedEmbedding`, `WeakConv.exists_map_eq_of_isClosedEmbedding`: weak
  convergence and weak limits pulled back along a closed embedding.
* `eq_of_tendsto_measure_dBL`: uniqueness of the limit of random laws in outer probability.
* `measurable_dBL_banachBootLaw`, `weakConv_banachSum_iff_canonLaw`, `envSup_dualClass`.
* `dualBallClass`, `dualBallEmbed`, `isDonsker_dualBallClass_of_weakConv_banachSum`,
  `isDonsker_dualBallClass_iff_exists_weakConv_banachSum`: **Example 2.1.9** for the unit ball of
  the dual.
* `integrable_and_exists_weakConv_banachSum_of_isDonsker_dualClass`,
  `isDonsker_dualClass_iff_exists_weakConv_banachSum`: Example 2.1.9 for a countable norming
  class.
* `integrable_and_weakConv_banachSum_of_tendsto_measure_dBL_banachBootLaw`: **Theorem 3.1,
  (b) ⇒ (a)**; `weakConv_banachSum_iff_tendsto_measure_dBL_banachBootLaw`: (a) ⇔ (b).
* `integrable_and_weakConv_banachSum_of_ae_tendsto_dBL_banachBootLaw`,
  `memLp_two_of_ae_tendsto_dBL_banachBootLaw`: **Remark 2.5, (⇐)**;
  `memLp_two_and_weakConv_banachSum_iff_ae_tendsto_dBL_banachBootLaw`: Remark 2.5, (⇔).
* `rangeReindex`, `IsPointwiseCenteredBoundedProc`, `procSumLInf`,
  `exists_weakConv_procSumLInf_iff_isDonsker`: **Example 2.1.10**.
* Non-vacuity: `exists_ae_tendsto_dBL_banachBootLaw_gaussianReal` (the standard normal sample on
  `ℝ` satisfies the hypothesis of the converse theorems).

## Deviations

* Giné and Zinn state Theorem 3.1 for classes `𝓕 ∈ M(P)` and give no Banach-space form of it;
  the form here is a statement about `E` itself (as for `tendsto_measure_dBL_banachBootLaw`),
  proved through the countable norming class `{b_k}` (`exists_normingSeq`).
* The limit is any Borel probability measure `ν` on `E` (the paper: a centered Gaussian process
  with Radon law in Theorem 3.1 (b), the Gaussian `G_X` in Remark 2.5). Tightness is automatic on
  the Polish space `E`. That `ν` is a probability measure is assumed: `d_BL` is a real supremum,
  which is `0` by convention for an unbounded family (for instance against Lebesgue measure on
  `ℝ`), so without it the hypothesis can hold vacuously.
* "In pr*" is `μ(d_BL(L*ₙ, ν) > ε) → 0` with `μ` evaluated on a set not assumed measurable (it
  is measurable); the paper's `d_BL*` with outer expectations is `d_BL` of the conditional law,
  since the resampling space is finite. "Weakly a.s." in Remark 2.5 is `d_BL(L*ₙ(ω), ν) → 0` for
  `μ`-almost every `ω`.
* The CLT is centered at the Bochner integral `∫ Y₀`. Integrability is a conclusion of the
  converse; the equivalences assume no moments (if `Y₀` is not integrable, `∫ Y₀ = 0` and both
  sides fail).
* Example 2.1.9: the `Yᵢ` are Borel measurable by assumption (the book's remark that the dual
  ball generates the Borel σ-field is not formalized), and the mean is the Bochner integral (the
  book: `EZ` with `f(EZ) = Ef(Z)` for `f ∈ 𝓕`).
* Example 2.1.10: the processes are `Zᵢ = Z(·, Xᵢ)` on the canonical space `(𝒳^∞, P^∞)`, with
  Bochner mean `∫ Z(t, ·) dP`, which is `0` for a non-integrable `Z(t, ·)` (the convention of
  `IsDonsker`; the equivalence is unaffected, both sides use the same mean). "The CLT in
  `ℓ^∞(T)`" is weak convergence (outer expectations, Definition 1.3.3, p. 16) of
  `n^{-1/2} ∑_{i<n} (Zᵢ − EZᵢ)` to a tight Borel law, under the pointwise finiteness
  `sup_t |Z(t, x) − EZ(t)| < ∞` of p. 130 in place of bounded sample paths, as in the library's
  `IsDonsker`. No measurability of `x ↦ Z(t, x)` is needed.
* Proposition 2.1.11 (`L_p`-spaces) is not covered.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Weak convergence pulled back along a closed embedding -/

section Embedding

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} {D F : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [MetricSpace F] [MeasurableSpace F] [BorelSpace F] {J : D → F} {X : ∀ i, Ω i → D}

/-- **Weak convergence pulls back along a closed embedding**: if `J` is a closed embedding and
`J(Xᵢ) ⇝ L ∘ J⁻¹`, then `Xᵢ ⇝ L`. Every bounded continuous `f` on `D` is `g ∘ J` for a bounded
continuous `g` on `F` (Tietze extension). No measurability of the `Xᵢ` is needed. -/
theorem WeakConv.of_comp_isClosedEmbedding (hJ : IsClosedEmbedding J) {L : Measure D}
    (h : WeakConv μ (fun i ω => J (X i ω)) l (L.map J)) : WeakConv μ X l L := by
  intro f
  obtain ⟨g, -, hg⟩ :=
    BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding f hJ
  have hgf : ∀ x, g (J x) = f x := fun x => congrFun hg x
  have h1 := h g
  rw [integral_map hJ.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    at h1
  simpa only [hgf] using h1

/-- **A weak limit of `J(Xᵢ)` is carried by the range of the closed embedding `J`**: it is the
image `L ∘ J⁻¹` of a Borel probability measure `L` on `D`, and `Xᵢ ⇝ L`. The range is closed
and contains every `J(Xᵢ)`, so the portmanteau theorem gives it full limit measure. -/
theorem WeakConv.exists_map_eq_of_isClosedEmbedding [∀ i, IsProbabilityMeasure (μ i)]
    [l.NeBot] (hJ : IsClosedEmbedding J) {ν : Measure F} [IsProbabilityMeasure ν]
    (h : WeakConv μ (fun i ω => J (X i ω)) l ν) :
    ∃ L : Measure D, IsProbabilityMeasure L ∧ L.map J = ν ∧ WeakConv μ X l L := by
  have hR : IsClosed (range J) := hJ.isClosed_range
  have h1 : (1 : ℝ≥0∞) ≤ ν (range J) := by
    have h2 := h.limsup_measure_le_of_isClosed hR
    have hc : (fun i => μ i {ω | J (X i ω) ∈ range J}) = fun _ => 1 := by
      funext i
      have : {ω | J (X i ω) ∈ range J} = univ := eq_univ_of_forall fun ω => mem_range_self _
      rw [this, measure_univ]
    rwa [hc, limsup_const] at h2
  have hν : ν (range J)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hR.measurableSet]
    exact le_antisymm prob_le_one h1
  have hME := hJ.measurableEmbedding
  have hmap : (ν.comap J).map J = ν := by
    rw [hME.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hν)
  have hL : IsProbabilityMeasure (ν.comap J) :=
    ⟨by rw [hME.comap_apply, image_univ]; exact le_antisymm prob_le_one h1⟩
  refine ⟨ν.comap J, hL, hmap, WeakConv.of_comp_isClosedEmbedding hJ ?_⟩
  rwa [hmap]

end Embedding

/-! ### Two limits in probability of random laws coincide -/

/-- **Uniqueness of limits of random laws in outer probability**: if `d_BL(κₙ, ν₁) → 0` and
`d_BL(κₙ, ν₂) → 0` in outer probability, for random Borel probability measures `κₙ(ω)`, then
`ν₁ = ν₂` (`d_BL` is a metric, `dBL_eq_zero_iff`). -/
theorem eq_of_tendsto_measure_dBL {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Type*} [PseudoMetricSpace B] [MeasurableSpace B]
    [BorelSpace B] {κ : ℕ → Ω → Measure B} (hκ : ∀ n ω, IsProbabilityMeasure (κ n ω))
    {ν₁ ν₂ : Measure B} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (κ n ω) ν₁}) atTop (𝓝 0))
    (h₂ : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (κ n ω) ν₂}) atTop (𝓝 0)) : ν₁ = ν₂ := by
  refine (dBL_eq_zero_iff ν₁ ν₂).1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (dBL_nonneg _ _))
  have ht := (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  rw [add_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ {ω | ε / 2 < dBL (κ n ω) ν₁} ∪ {ω | ε / 2 < dBL (κ n ω) ν₂} := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h3 : μ univ ≤ _ := (measure_mono fun ω _ => hcon ω).trans (measure_union_le _ _)
    rw [measure_univ] at h3
    exact lt_irrefl _ (h3.trans_lt hn)
  rw [mem_union, not_or] at hω
  have h4 : dBL (κ n ω) ν₁ ≤ ε / 2 := not_lt.1 hω.1
  have h5 : dBL (κ n ω) ν₂ ≤ ε / 2 := not_lt.1 hω.2
  have := hκ n ω
  calc dBL ν₁ ν₂ ≤ dBL ν₁ (κ n ω) + dBL (κ n ω) ν₂ := dBL_triangle _ _ _
    _ = dBL (κ n ω) ν₁ + dBL (κ n ω) ν₂ := by rw [dBL_comm ν₁]
    _ ≤ 0 + ε := by linarith

/-! ### Separable Banach spaces: transfers and the norming class -/

section Banach

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] {Y : ℕ → Ω → E}

omit [CompleteSpace E] in
/-- For fixed resampling indices `I`, the bootstrap sum `x ↦ n^{-1/2} ∑_j (x_{I j} − x̄)` is
measurable. -/
theorem measurable_banachBootProc {n : ℕ} (I : Fin n → Fin n) :
    Measurable fun x : Fin n → E => banachBootProc x I := by
  unfold banachBootProc
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_pi_apply _).sub
    ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).const_smul _)

omit [CompleteSpace E] in
/-- `y ↦ d_BL(L*ₙ(y₀, …, y_{n−1}), ν)` is measurable on `E^ℕ`. -/
private theorem measurable_dBL_banachBootLaw_seq (n : ℕ) (ν : Measure E) [IsProbabilityMeasure ν] :
    Measurable fun y : ℕ → E => dBL (banachBootLaw (fun i : Fin n => y i)) ν := by
  have hX : Measurable fun y : ℕ → E => fun i : Fin n => y i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact measurable_dBL_unifLaw ν (v := fun y : ℕ → E => banachBootProc (fun i : Fin n => y i))
    (Measurable.of_eval fun I => (measurable_banachBootProc I).comp hX)

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- For measurable data `X`, the bounded Lipschitz distance `ω ↦ d_BL(L*ₙ(ω), ν)` between the
conditional law of the bootstrap sum and a fixed law is measurable. -/
theorem measurable_dBL_banachBootLaw {n : ℕ} {X : Ω → Fin n → E} (hX : Measurable X)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    Measurable fun ω => dBL (banachBootLaw (X ω)) ν :=
  measurable_dBL_unifLaw ν (v := fun ω => banachBootProc (X ω))
    (Measurable.of_eval fun I => (measurable_banachBootProc I).comp hX)

omit [CompleteSpace E] in
/-- The central limit theorem on the given space is the one on the canonical product space. -/
theorem weakConv_banachSum_iff_canonLaw (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {P : Measure E} [IsProbabilityMeasure P]
    (hP : μ.map (Y 0) = P) (m : E) (ν : Measure E) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => banachSum m (fun i : Fin n => Y i ω)) atTop ν ↔
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => banachSum m (fun i : Fin n => canonSample i ω)) atTop ν := by
  have hΦ : Measurable (fun ω i => Y i ω) := measurable_pi_iff.2 hY
  have hlaw : μ.map (fun ω i => Y i ω) = canonLaw P := by
    rw [map_seq_eq_infinitePi hY hind hid, hP]
  have key : ∀ (f : E →ᵇ ℝ) (n : ℕ),
      outerExp μ (fun ω => f (banachSum m fun i : Fin n => Y i ω)) =
        outerExp (canonLaw P) (fun ω : ℕ → E => f (banachSum m fun i : Fin n => ω i)) := by
    intro f n
    have hS : Measurable fun y : ℕ → E => banachSum m (fun i : Fin n => y i) :=
      (measurable_banachSum m n).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    have hfS := f.continuous.measurable.comp hS
    rw [outerExp_eq_integral (isBoundedMap_comp f _) (hfS.comp hΦ),
      outerExp_eq_integral (isBoundedMap_comp f _) hfS, ← hlaw]
    exact (integral_map hΦ.aemeasurable hfS.aestronglyMeasurable).symm
  exact ⟨fun h f => (h f).congr fun n => key f n, fun h f => (h f).congr fun n => (key f n).symm⟩

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- For a norming sequence the pointwise envelope of `dualClass b` is the norm. -/
theorem envSup_dualClass {b : ℕ → StrongDual ℝ E} (hb : ∀ k, ‖b k‖ ≤ 1)
    (hn : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ k, ‖x‖ - ε < b k x) (z : E) :
    envSup (dualClass b) z = ‖z‖ₑ := by
  refine le_antisymm (iSup₂_le fun g hg => ?_)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  · rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (abs_le_norm_of_mem_dualClass hb g hg z)
  · obtain ⟨k, hk⟩ := hn z ε hε
    have h1 : ‖z‖ ≤ |b k z| + ε := by linarith [le_abs_self (b k z)]
    calc ‖z‖ₑ = ENNReal.ofReal ‖z‖ := (ofReal_norm z).symm
      _ ≤ ENNReal.ofReal (|b k z| + ε) := ENNReal.ofReal_le_ofReal h1
      _ = ‖b k z‖ₑ + ε := by
        rw [ENNReal.ofReal_add (abs_nonneg _) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          Real.eNorm_eq_ofReal_abs]
      _ ≤ envSup (dualClass b) z + ε := by
        gcongr
        exact le_iSup₂ (f := fun (g : E → ℝ) (_ : g ∈ dualClass b) => ‖g z‖ₑ) (⇑(b k)) ⟨k, rfl⟩

omit [NormedSpace ℝ E] in
/-- The image of a Borel probability measure on the Polish space `E` under a continuous map is
tight. -/
theorem tight_map_of_continuous_of_polish {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [BorelSpace T] (ν : Measure E) [IsProbabilityMeasure ν] {g : E → T} (hg : Continuous g) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set T, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ (ν.map g) K := by
  intro ε hε
  rcases lt_or_ge ε 1 with hε1 | hε1
  · have hr : ENNReal.ofReal (1 - ε) < ν univ := by
      rw [measure_univ]
      exact ENNReal.ofReal_lt_one.2 (by linarith)
    obtain ⟨K, -, ⟨hK, -⟩, hνK⟩ :=
      innerRegular_isCompact_isClosed_measurableSet_of_finite ν MeasurableSet.univ _ hr
    refine ⟨g '' K, hK.image hg, hνK.le.trans ?_⟩
    exact (measure_mono (subset_preimage_image _ K)).trans
      (Measure.le_map_apply hg.measurable.aemeasurable _)
  · refine ⟨∅, isCompact_empty, ?_⟩
    rw [ENNReal.ofReal_eq_zero.2 (by linarith)]
    exact zero_le

end Banach

/-! ### Example 2.1.9: the Donsker property of a norming class gives the CLT -/

section Example219

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] {Y : ℕ → Ω → E}

/-- **Example 2.1.9, Donsker ⇒ CLT, on the canonical space**: if `P` is a Borel probability
measure on a separable Banach space and the norming class `dualClass b` is `P`-Donsker, then
`∫ ‖z‖ dP < ∞` and the normalized sums `n^{-1/2} ∑_{i<n} (Xᵢ − ∫ z dP)` of the canonical
sample converge weakly to a Borel probability measure on `E`. The integrable envelope comes from
Corollary 2.3.13 (`IsDonsker.exists_integrable_envelope_of_envelope`); the Donsker limit in
`ℓ^∞` is carried by the closed range of the isometry `x ↦ (b_k x)_k` and pulls back to `E`. -/
theorem integrable_and_exists_weakConv_banachSum_of_isDonsker_dualClass {P : Measure E}
    [IsProbabilityMeasure P] {b : ℕ → StrongDual ℝ E} (hb : ∀ k, ‖b k‖ ≤ 1)
    (hn : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ k, ‖x‖ - ε < b k x) (hD : IsDonsker P (dualClass b)) :
    Integrable (fun z : E => z) P ∧ ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => banachSum (∫ z, z ∂P) (fun i : Fin n => canonSample i ω)) atTop ν := by
  have hG := abs_le_norm_of_mem_dualClass hb
  obtain ⟨H, hHi, hH⟩ :=
    hD.exists_integrable_envelope_of_envelope (isPointwiseMeasurable_dualClass b) hG
  have hnorm : ∀ z, ‖z‖ ≤ H z := fun z => le_of_forall_pos_lt_add fun ε hε => by
    obtain ⟨k, hk⟩ := hn z ε hε
    have h2 := hH _ ⟨k, rfl⟩ z
    have h3 := le_abs_self (b k z)
    linarith
  have hP : Integrable (fun z : E => z) P :=
    hHi.mono' aestronglyMeasurable_id (ae_of_all _ hnorm)
  obtain ⟨hB, ν₁, hν₁, -, hw⟩ := hD
  have heq : (fun n (ω : ℕ → E) => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) =
      fun n ω => dualEmbed hb (banachSum (∫ z, z ∂P) (fun i : Fin n => canonSample i ω)) :=
    funext fun n => funext fun ω => empProcLInfOf_dualClass hb hP hB _
  rw [heq] at hw
  obtain ⟨L, hL, -, hwL⟩ := WeakConv.exists_map_eq_of_isClosedEmbedding
    (X := fun n (ω : ℕ → E) => banachSum (∫ z, z ∂P) (fun i : Fin n => canonSample i ω))
    (isometry_dualEmbed hb hn).isClosedEmbedding hw
  exact ⟨hP, L, hL, hwL⟩

/-- **Example 2.1.9 for a countable norming class** (van der Vaart and Wellner (2023), p. 141):
for i.i.d. `Y₀, Y₁, …` with law `P` in a separable Banach space `E` and a norming sequence `b`
in the unit ball of the dual, the normalized sums `n^{-1/2} ∑_{i<n} (Yᵢ − EY₀)` converge weakly
if and only if `{b_k}` is `P`-Donsker. -/
theorem isDonsker_dualClass_iff_exists_weakConv_banachSum (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {P : Measure E}
    [IsProbabilityMeasure P] (hP : μ.map (Y 0) = P) {b : ℕ → StrongDual ℝ E}
    (hb : ∀ k, ‖b k‖ ≤ 1) (hn : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ k, ‖x‖ - ε < b k x) :
    IsDonsker P (dualClass b) ↔ ∃ ν : Measure E, WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν := by
  refine ⟨fun hD => ?_, fun ⟨ν, hclt⟩ =>
    isDonsker_dualClass_of_weakConv_banachSum hY hind hid hP hclt hb⟩
  obtain ⟨-, ν, -, hw⟩ := integrable_and_exists_weakConv_banachSum_of_isDonsker_dualClass hb hn hD
  have hm : ∫ z, z ∂P = ∫ ω, Y 0 ω ∂μ := by
    rw [← hP]
    exact integral_map (hY 0).aemeasurable aestronglyMeasurable_id
  rw [hm] at hw
  exact ⟨ν, (weakConv_banachSum_iff_canonLaw hY hind hid hP _ _).2 hw⟩

/-! #### The whole unit ball of the dual -/

variable (E) in
/-- **The unit ball of the dual** `{x ↦ f x : f ∈ E*, ‖f‖ ≤ 1}`, as a class of real functions on
`E` (the class `𝓕` of Example 2.1.9, p. 141). -/
def dualBallClass : Set (E → ℝ) :=
  {g | ∃ f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ ⇑f = g}

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm is an envelope of the unit ball of the dual. -/
theorem abs_le_norm_of_mem_dualBallClass : ∀ g ∈ dualBallClass E, ∀ z : E, |g z| ≤ ‖z‖ := by
  rintro _ ⟨f, hf, rfl⟩ z
  have := f.le_of_opNorm_le hf z
  rwa [one_mul, Real.norm_eq_abs] at this

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- A norming sequence in the unit ball of the dual lies in `dualBallClass E`. -/
theorem dualClass_subset_dualBallClass {b : ℕ → StrongDual ℝ E} (hb : ∀ k, ‖b k‖ ≤ 1) :
    dualClass b ⊆ dualBallClass E := by
  rintro _ ⟨k, rfl⟩
  exact ⟨b k, hb k, rfl⟩

variable (E) in
/-- **The embedding** `x ↦ (f ↦ f x)` of `E` into `ℓ^∞(dualBallClass E)`. -/
noncomputable def dualBallEmbed (x : E) : LInf (dualBallClass E) :=
  ⟨fun f => (f : E → ℝ) x, memℓp_infty_iff.2 ⟨‖x‖, by
    rintro _ ⟨f, rfl⟩
    show ‖(f : E → ℝ) x‖ ≤ _
    rw [Real.norm_eq_abs]
    exact abs_le_norm_of_mem_dualBallClass f f.2 x⟩⟩

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem dualBallEmbed_sub (x y : E) :
    dualBallEmbed E x - dualBallEmbed E y = dualBallEmbed E (x - y) := by
  refine lp.ext (funext fun f => ?_)
  obtain ⟨_, f, -, rfl⟩ := f
  rw [FunLike.coe_sub, Pi.sub_apply]
  exact (map_sub f x y).symm

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖(f ↦ f x)‖_∞ ≤ ‖x‖`. -/
theorem norm_dualBallEmbed_le (x : E) : ‖dualBallEmbed E x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_le (norm_nonneg x) fun f => by
    rw [Real.norm_eq_abs]
    exact abs_le_norm_of_mem_dualBallClass (f : E → ℝ) f.2 x

omit [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- `x ↦ (f ↦ f x)` is `1`-Lipschitz, hence continuous. -/
theorem continuous_dualBallEmbed : Continuous (dualBallEmbed E) :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, dualBallEmbed_sub, NNReal.coe_one, one_mul]
    exact norm_dualBallEmbed_le _ : LipschitzWith 1 (dualBallEmbed E)).continuous

omit [TopologicalSpace.SeparableSpace E] [BorelSpace E] in
/-- For an integrable law, the empirical process of the unit ball of the dual is the image of
the normalized sum under `x ↦ (f ↦ f x)`. -/
theorem empProcLInfOf_dualBallClass {P : Measure E} (hP : Integrable (fun z : E => z) P)
    (hB : IsPointwiseCenteredBounded P (dualBallClass E)) {n : ℕ} (y : Fin n → E) :
    empProcLInfOf P hB y = dualBallEmbed E (banachSum (∫ z, z ∂P) y) := by
  refine lp.ext (funext fun f => ?_)
  obtain ⟨_, f, -, rfl⟩ := f
  show empProc P f y = f (banachSum (∫ z, z ∂P) y)
  rw [empProc, banachSum, f.integral_comp_comm (φ := fun z : E => z) hP, map_smul,
    map_sum, smul_eq_mul]
  simp only [map_sub]

/-- **Example 2.1.9, CLT ⇒ Donsker, for the whole unit ball of the dual**: if the normalized sums
`n^{-1/2} ∑_{i<n} (Yᵢ − EY₀)` converge weakly, then the unit ball of the dual is `P`-Donsker. The
mean exists (`integrable_and_integral_eq_of_weakConv_banachSum`), `|f(x) − Pf| ≤ ‖x − EY₀‖` on the
ball, and the empirical process is the image of the normalized sum under the continuous map
`x ↦ (f ↦ f x)`. -/
theorem isDonsker_dualBallClass_of_weakConv_banachSum (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {P : Measure E}
    [IsProbabilityMeasure P] (hP : μ.map (Y 0) = P) {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν) :
    IsDonsker P (dualBallClass E) := by
  obtain ⟨hY1, -⟩ := integrable_and_integral_eq_of_weakConv_banachSum hY hind hid hclt
  have hPi : Integrable (fun z : E => z) P := by
    rw [← hP]
    exact (integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).2 hY1
  have hm : ∫ z, z ∂P = ∫ ω, Y 0 ω ∂μ := by
    rw [← hP]
    exact integral_map (hY 0).aemeasurable aestronglyMeasurable_id
  have hcan := (weakConv_banachSum_iff_canonLaw hY hind hid hP _ _).1 hclt
  rw [← hm] at hcan
  have hν : IsProbabilityMeasure ν := hcan.isProbabilityMeasure
  have hB : IsPointwiseCenteredBounded P (dualBallClass E) := fun x =>
    ⟨‖x - ∫ z, z ∂P‖, by
      rintro _ ⟨⟨_, f, hf, rfl⟩, rfl⟩
      show |f x - ∫ z, f z ∂P| ≤ _
      rw [f.integral_comp_comm (φ := fun z : E => z) hPi, ← map_sub]
      exact abs_le_norm_of_mem_dualBallClass _ ⟨f, hf, rfl⟩ _⟩
  have heq : (fun n (ω : ℕ → E) => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) =
      fun n ω => dualBallEmbed E (banachSum (∫ z, z ∂P) (fun i : Fin n => canonSample i ω)) :=
    funext fun n => funext fun ω => empProcLInfOf_dualBallClass hPi hB _
  refine ⟨hB, ν.map (dualBallEmbed E), inferInstance,
    tight_map_of_continuous_of_polish ν continuous_dualBallEmbed, ?_⟩
  rw [heq]
  exact hcan.map continuous_dualBallEmbed

/-- **Example 2.1.9** (van der Vaart and Wellner (2023), p. 141): for i.i.d. Borel random
elements `Y₀, Y₁, …` with law `P` of a separable Banach space `E`, the normalized sums
`n^{-1/2} ∑_{i<n} (Yᵢ − EY₀)` converge weakly if and only if the unit ball of the dual,
`{x ↦ f x : ‖f‖ ≤ 1}`, is `P`-Donsker. Donsker ⇒ CLT passes through the countable norming
subclass (`IsDonsker.mono`, `isDonsker_dualClass_iff_exists_weakConv_banachSum`). -/
theorem isDonsker_dualBallClass_iff_exists_weakConv_banachSum (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {P : Measure E}
    [IsProbabilityMeasure P] (hP : μ.map (Y 0) = P) :
    IsDonsker P (dualBallClass E) ↔ ∃ ν : Measure E, WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν := by
  refine ⟨fun hD => ?_, fun ⟨ν, hclt⟩ =>
    isDonsker_dualBallClass_of_weakConv_banachSum hY hind hid hP hclt⟩
  obtain ⟨b, hb, hn⟩ := exists_normingSeq (E := E)
  exact (isDonsker_dualClass_iff_exists_weakConv_banachSum hY hind hid hP hb hn).1
    (hD.mono (dualClass_subset_dualBallClass hb))

end Example219

/-! ### Theorem 3.1, (b) ⇒ (a), and Remark 2.5, (⇐) -/

section Converse

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] {Y : ℕ → Ω → E}

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **Theorem 3.1, (b) ⇒ (a), for a separable Banach space** (Giné and Zinn (1990), p. 862):
for i.i.d. Borel random elements `Y₀, Y₁, …` of a separable Banach space and a Borel probability
measure `ν`, if the conditional law of the bootstrap sum converges to `ν` in outer probability,
`μ(d_BL(L*ₙ, ν) > ε) → 0` for every `ε > 0`, then `E‖Y₀‖ < ∞` and
`n^{-1/2} ∑_{i<n} (Yᵢ − EY₀) ⇝ ν`. The bootstrap limit is the CLT limit (the paper's
"`G = G_P`", (3.13), p. 864; proof of (b) ⇒ (a), pp. 863–864). No moment hypothesis is made. -/
theorem integrable_and_weakConv_banachSum_of_tendsto_measure_dBL_banachBootLaw
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {ν : Measure E} [IsProbabilityMeasure ν]
    (hboot : ∀ ε > 0, Tendsto (fun n =>
      μ {ω | ε < dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν}) atTop (𝓝 0)) :
    Integrable (Y 0) μ ∧ WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν := by
  obtain ⟨b, hb, hn⟩ := exists_normingSeq (E := E)
  have hiso := isometry_dualEmbed hb hn
  have hι := continuous_dualEmbed hb
  have hG := abs_le_norm_of_mem_dualClass hb
  have hΦ : Measurable (fun ω i => Y i ω) := measurable_pi_iff.2 hY
  have hlaw : μ.map (fun ω i => Y i ω) = canonLaw (μ.map (Y 0)) :=
    map_seq_eq_infinitePi hY hind hid
  have hdBL : ∀ (n : ℕ) (x : Fin n → E),
      dBL (bootLawLInf hG x) (ν.map (dualEmbed hb)) = dBL (banachBootLaw x) ν := fun n x => by
    rw [bootLawLInf_dualClass hb hG, dBL_map_eq_of_isometry _ _ hiso hι.measurable]
  -- the hypothesis on the canonical space, for the bootstrap process of `dualClass b`
  have hcanon : ∀ ε > 0, Tendsto (fun n => canonLaw (μ.map (Y 0))
      {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => canonSample i ω)) (ν.map (dualEmbed hb))})
      atTop (𝓝 0) := by
    intro ε hε
    refine (hboot ε hε).congr fun n => ?_
    have hm := measurable_dBL_banachBootLaw_seq n ν
    have hset : {ω : ℕ → E | ε < dBL (bootLawLInf hG (fun i : Fin n => canonSample i ω))
        (ν.map (dualEmbed hb))} = {ω | ε < dBL (banachBootLaw (fun i : Fin n => ω i)) ν} := by
      ext ω
      exact iff_of_eq (congrArg (ε < ·) (hdBL n _))
    rw [hset, ← hlaw, Measure.map_apply hΦ (measurableSet_lt measurable_const hm)]
    rfl
  have hml : ∀ (n : ℕ) (x : Fin n → E),
      (unifLaw (id : (Fin n → Fin n) → _)).map (fun I => bootProcLInf hG x I) =
        bootLawLInf hG x := fun n x => by
    rw [map_unifLaw _ (measurable_of_countable _)]
    rfl
  have hsec : ∀ (n : ℕ) (ω : ℕ → E), AEMeasurable
      (fun I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I)
      (unifLaw (id : (Fin n → Fin n) → _)) :=
    fun n ω => aemeasurable_bootProcLInf (X := canonSample) hG n ω
  have hjoint : ∀ n : ℕ, Measurable fun p : (ℕ → E) × (Fin n → Fin n) =>
      bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2 := fun n => by
    have heq : (fun p : (ℕ → E) × (Fin n → Fin n) =>
        bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) =
        fun p => dualEmbed hb (banachBootProc (fun i : Fin n => p.1 i) p.2) :=
      funext fun p => bootProcLInf_dualClass hb hG _ _
    have hX : Measurable fun c : ℕ → E => fun i : Fin n => c i :=
      Measurable.of_eval fun i => measurable_pi_apply _
    rw [heq]
    exact hι.measurable.comp (measurable_from_prod_countable_left fun I =>
      (measurable_banachBootProc I).comp hX)
  have hprod : ProdCondWeakConvOuterProb (canonLaw (μ.map (Y 0)))
      (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop
      (ν.map (dualEmbed hb)) := by
    refine (prodCondWeakConvOuterProb_iff hsec).2 ⟨?_, ?_⟩
    · rw [condWeakConvOuterProb_iff]
      intro ε hε
      refine (hcanon ε hε).congr fun n => ?_
      simp only [hml]
    · exact asymptoticallyMeasurable_of_measurable
        (Y := fun n (ω : ℕ → E) I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I)
        (ν := fun n => unifLaw (id : (Fin n → Fin n) → _)) hjoint
  have hD : IsDonsker (μ.map (Y 0)) (dualClass b) :=
    isDonsker_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope
      (isPointwiseMeasurable_dualClass b) hG (tight_map_of_continuous_of_polish ν hι) hprod
  obtain ⟨hPi, ν₀, hν₀, hw₀⟩ :=
    integrable_and_exists_weakConv_banachSum_of_isDonsker_dualClass hb hn hD
  have hm : ∫ z, z ∂(μ.map (Y 0)) = ∫ ω, Y 0 ω ∂μ :=
    integral_map (hY 0).aemeasurable aestronglyMeasurable_id
  have hY1 : Integrable (Y 0) μ :=
    (integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).1 hPi
  rw [hm] at hw₀
  have hclt := (weakConv_banachSum_iff_canonLaw hY hind hid rfl _ _).2 hw₀
  have hboot₀ := tendsto_measure_dBL_banachBootLaw_of_clt hY hind hid hclt
  have hνeq : ν₀ = ν := eq_of_tendsto_measure_dBL
    (κ := fun n ω => banachBootLaw (fun i : Fin n => Y i ω)) (fun n ω => inferInstance)
    hboot₀ hboot
  exact ⟨hY1, hνeq ▸ hclt⟩

/-- **Theorem 3.1, (a) ⇔ (b), for a separable Banach space** (Giné and Zinn (1990), p. 862):
for i.i.d. Borel random elements of a separable Banach space and a Borel probability measure
`ν`, `n^{-1/2} ∑_{i<n} (Yᵢ − EY₀) ⇝ ν` if and only if `d_BL(L*ₙ, ν) → 0` in outer probability.
No moment hypothesis is made on either side. -/
theorem weakConv_banachSum_iff_tendsto_measure_dBL_banachBootLaw (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {ν : Measure E}
    [IsProbabilityMeasure ν] :
    WeakConv (fun _ : ℕ => μ)
        (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν ↔
      ∀ ε > 0, Tendsto (fun n =>
        μ {ω | ε < dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν}) atTop (𝓝 0) :=
  ⟨tendsto_measure_dBL_banachBootLaw_of_clt hY hind hid, fun h =>
    (integrable_and_weakConv_banachSum_of_tendsto_measure_dBL_banachBootLaw hY hind hid h).2⟩

/-- **Remark 2.5, (⇐), the central limit theorem** (Giné and Zinn (1990), p. 860): if
`d_BL(L*ₙ, ν) → 0` almost surely for a Borel probability measure `ν`, then `E‖Y₀‖ < ∞` and
`n^{-1/2} ∑_{i<n} (Yᵢ − EY₀) ⇝ ν`. -/
theorem integrable_and_weakConv_banachSum_of_ae_tendsto_dBL_banachBootLaw
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {ν : Measure E} [IsProbabilityMeasure ν]
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν) atTop
      (𝓝 0)) :
    Integrable (Y 0) μ ∧ WeakConv (fun _ : ℕ => μ)
      (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν :=
  integrable_and_weakConv_banachSum_of_tendsto_measure_dBL_banachBootLaw hY hind hid
    fun _ hε => tendsto_measure_lt_of_ae_tendsto
      (fun _ => measurable_dBL_banachBootLaw (Measurable.of_eval fun i => hY i) ν) hboot hε

/-- **Remark 2.5, (⇐), the moment** (Giné and Zinn (1990), p. 860): if `d_BL(L*ₙ, ν) → 0`
almost surely for a Borel probability measure `ν`, then `E‖Y₀‖² < ∞`. This is the moment part of
van der Vaart and Wellner (2023), Theorem 3.7.2, (iii) ⇒ (i) (p. 494), for the norming class,
whose envelope `sup_k |b_k|` is the norm. -/
theorem memLp_two_of_ae_tendsto_dBL_banachBootLaw (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {ν : Measure E}
    [IsProbabilityMeasure ν]
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν) atTop
      (𝓝 0)) :
    MemLp (Y 0) 2 μ := by
  obtain ⟨b, hb, hn⟩ := exists_normingSeq (E := E)
  have hiso := isometry_dualEmbed hb hn
  have hι := continuous_dualEmbed hb
  have hG := abs_le_norm_of_mem_dualClass hb
  have hΦ : Measurable (fun ω i => Y i ω) := measurable_pi_iff.2 hY
  have hlaw : μ.map (fun ω i => Y i ω) = canonLaw (μ.map (Y 0)) :=
    map_seq_eq_infinitePi hY hind hid
  have hm := fun n => measurable_dBL_banachBootLaw_seq (E := E) n ν
  have h1 : ∀ᵐ ω ∂canonLaw (μ.map (Y 0)),
      Tendsto (fun n => dBL (banachBootLaw (fun i : Fin n => ω i)) ν) atTop (𝓝 0) := by
    rw [← hlaw, ae_map_iff hΦ.aemeasurable (measurableSet_tendsto _ hm)]
    exact hboot
  have h2 : ∀ᵐ ω ∂canonLaw (μ.map (Y 0)), Tendsto (fun n =>
      dBL (bootLawLInf hG (fun i : Fin n => canonSample i ω)) (ν.map (dualEmbed hb))) atTop
      (𝓝 0) := by
    filter_upwards [h1] with ω hω
    refine hω.congr fun n => ?_
    rw [bootLawLInf_dualClass hb hG, dBL_map_eq_of_isometry _ _ hiso hι.measurable]
    rfl
  have hfin := lintegral_envSup_sq_ne_top_of_ae_tendsto_dBL_bootLawLInf (𝓖 := dualClass b)
    subset_rfl (countable_range _) (fun g hg => by
      obtain ⟨k, rfl⟩ := hg
      exact (b k).continuous.measurable) hG h2
  simp only [envSup_dualClass hb hn] at hfin
  have hP2 : MemLp (fun z : E => z) 2 (μ.map (Y 0)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (f := fun z : E => z)
      two_ne_zero ENNReal.ofNat_ne_top aestronglyMeasurable_id]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hfin.lt_top
  exact (memLp_map_measure_iff aestronglyMeasurable_id (hY 0).aemeasurable).1 hP2

/-- **Remark 2.5 for a separable Banach space** (Giné and Zinn (1990), p. 860): for i.i.d.
Borel random elements of a separable Banach space and a Borel probability measure `ν`,
`E‖Y₀‖² < ∞` and `n^{-1/2} ∑_{i<n} (Yᵢ − EY₀) ⇝ ν` if and only if `d_BL(L*ₙ, ν) → 0` almost
surely. -/
theorem memLp_two_and_weakConv_banachSum_iff_ae_tendsto_dBL_banachBootLaw
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {ν : Measure E} [IsProbabilityMeasure ν] :
    (MemLp (Y 0) 2 μ ∧ WeakConv (fun _ : ℕ => μ)
        (fun n ω => banachSum (∫ ω, Y 0 ω ∂μ) (fun i : Fin n => Y i ω)) atTop ν) ↔
      ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν) atTop
        (𝓝 0) :=
  ⟨fun h => ae_tendsto_dBL_banachBootLaw hY hind hid h.1 h.2, fun h =>
    ⟨memLp_two_of_ae_tendsto_dBL_banachBootLaw hY hind hid h,
      (integrable_and_weakConv_banachSum_of_ae_tendsto_dBL_banachBootLaw hY hind hid h).2⟩⟩

end Converse

/-! ### Example 2.1.10: the central limit theorem for the processes `Z(·, Xᵢ)` -/

section Example2110

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*}

/-- `z ↦ (t ↦ z(Z t))`: the map from `ℓ^∞` of the class `{Z t : t ∈ T}` to `ℓ^∞(T)`. -/
noncomputable def rangeReindex (Z : T → 𝒳 → ℝ) (z : LInf (range Z)) : LInf T :=
  ⟨fun t => z ⟨Z t, t, rfl⟩, memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨t, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

omit [MeasurableSpace 𝒳] in
theorem rangeReindex_apply (Z : T → 𝒳 → ℝ) (z : LInf (range Z)) (t : T) :
    rangeReindex Z z t = z ⟨Z t, t, rfl⟩ :=
  rfl

omit [MeasurableSpace 𝒳] in
theorem norm_rangeReindex (Z : T → 𝒳 → ℝ) (z : LInf (range Z)) :
    ‖rangeReindex Z z‖ = ‖z‖ := by
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg z) fun t =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero z _) (lp.norm_le_of_forall_le (norm_nonneg _) ?_)
  rintro ⟨f, t, rfl⟩
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (rangeReindex Z z) t

omit [MeasurableSpace 𝒳] in
theorem rangeReindex_sub (Z : T → 𝒳 → ℝ) (z w : LInf (range Z)) :
    rangeReindex Z (z - w) = rangeReindex Z z - rangeReindex Z w :=
  lp.ext (funext fun _ => rfl)

omit [MeasurableSpace 𝒳] in
/-- `z ↦ (t ↦ z(Z t))` is an isometry, since `t ↦ Z t` maps `T` onto the class. -/
theorem isometry_rangeReindex (Z : T → 𝒳 → ℝ) : Isometry (rangeReindex Z) :=
  Isometry.of_dist_eq fun z w => by
    rw [dist_eq_norm, dist_eq_norm, ← rangeReindex_sub, norm_rangeReindex]

/-- Pointwise finiteness of the centered process (the finiteness condition of p. 130, indexed by
`T`): `sup_t |Z(t, x) − ∫ Z(t, ·) dP| < ∞` for every `x`. -/
def IsPointwiseCenteredBoundedProc (P : Measure 𝒳) (Z : T → 𝒳 → ℝ) : Prop :=
  ∀ x, BddAbove (range fun t => |Z t x - ∫ z, Z t z ∂P|)

theorem isPointwiseCenteredBoundedProc_iff (P : Measure 𝒳) (Z : T → 𝒳 → ℝ) :
    IsPointwiseCenteredBoundedProc P Z ↔ IsPointwiseCenteredBounded P (range Z) := by
  have hr : ∀ x, (range fun t => |Z t x - ∫ z, Z t z ∂P|) =
      range fun f : range Z => |(f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P| := fun x => by
    ext a
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨Z t, t, rfl⟩, rfl⟩
    · rintro ⟨⟨f, t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  exact forall_congr' fun x => by rw [hr x]

/-- **The normalized sum of the processes `Zᵢ = Z(·, yᵢ)`** in `ℓ^∞(T)`:
`t ↦ n^{-1/2} ∑_{i<n} (Z(t, yᵢ) − ∫ Z(t, ·) dP)`. -/
noncomputable def procSumLInf (P : Measure 𝒳) {Z : T → 𝒳 → ℝ}
    (hB : IsPointwiseCenteredBoundedProc P Z) {n : ℕ} (y : Fin n → 𝒳) : LInf T :=
  ⟨fun t => empProc P (Z t) y, memℓp_infty_iff.2 ⟨(Real.sqrt n)⁻¹ * ∑ i, (hB (y i)).choose, by
    rintro _ ⟨t, rfl⟩
    show ‖empProc P (Z t) y‖ ≤ _
    rw [Real.norm_eq_abs, empProc, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (hB (y i)).choose_spec (mem_range_self t))⟩⟩

theorem procSumLInf_apply (P : Measure 𝒳) {Z : T → 𝒳 → ℝ}
    (hB : IsPointwiseCenteredBoundedProc P Z) {n : ℕ} (y : Fin n → 𝒳) (t : T) :
    procSumLInf P hB y t = empProc P (Z t) y :=
  rfl

/-- The normalized sum of the processes is the image of the empirical process of the class
`{Z t : t ∈ T}` under `rangeReindex`. -/
theorem procSumLInf_eq (P : Measure 𝒳) {Z : T → 𝒳 → ℝ} (hB : IsPointwiseCenteredBoundedProc P Z)
    (hB' : IsPointwiseCenteredBounded P (range Z)) {n : ℕ} (y : Fin n → 𝒳) :
    procSumLInf P hB y = rangeReindex Z (empProcLInfOf P hB' y) :=
  lp.ext (funext fun _ => rfl)

/-- **Example 2.1.10** (van der Vaart and Wellner (2023), p. 141): the i.i.d. processes
`Z(·, Xᵢ)` satisfy the central limit theorem in `ℓ^∞(T)`, that is, they are pointwise centered
bounded and `t ↦ n^{-1/2} ∑_{i<n} (Z(t, Xᵢ) − ∫ Z(t, ·) dP)` converges weakly to a tight Borel
probability measure, if and only if the class `{Z(t, ·) : t ∈ T}` is `P`-Donsker. The isometry
`rangeReindex` carries one empirical process to the other. The mean is the Bochner integral, so a
non-integrable `Z(t, ·)` is centered at `0` on both sides, as in `IsDonsker`; the equivalence is
unaffected. -/
theorem exists_weakConv_procSumLInf_iff_isDonsker (P : Measure 𝒳) [IsProbabilityMeasure P]
    (Z : T → 𝒳 → ℝ) :
    (∃ hB : IsPointwiseCenteredBoundedProc P Z, ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => procSumLInf P hB (fun i : Fin n => canonSample i ω)) atTop ν) ↔
      IsDonsker P (range Z) := by
  have hiso := isometry_rangeReindex Z
  have hJc := hiso.continuous
  have hJ : IsClosedEmbedding (rangeReindex Z) := hiso.isClosedEmbedding
  constructor
  · rintro ⟨hB, ν, hν, htight, hw⟩
    have := hν
    have hB' := (isPointwiseCenteredBoundedProc_iff P Z).1 hB
    have heq : (fun n (ω : ℕ → 𝒳) => procSumLInf P hB (fun i : Fin n => canonSample i ω)) =
        fun n ω => rangeReindex Z (empProcLInfOf P hB' (fun i : Fin n => canonSample i ω)) :=
      funext fun n => funext fun ω => procSumLInf_eq P hB hB' _
    rw [heq] at hw
    obtain ⟨L, hL, hLmap, hwL⟩ := WeakConv.exists_map_eq_of_isClosedEmbedding
      (X := fun n (ω : ℕ → 𝒳) => empProcLInfOf P hB' (fun i : Fin n => canonSample i ω)) hJ hw
    refine ⟨hB', L, hL, fun ε hε => ?_, hwL⟩
    obtain ⟨K, hK, hνK⟩ := htight ε hε
    refine ⟨rangeReindex Z ⁻¹' K, hJ.isCompact_preimage hK, ?_⟩
    rw [← Measure.map_apply hJc.measurable hK.isClosed.measurableSet, hLmap]
    exact hνK
  · rintro ⟨hB', ν, hν, htight, hw⟩
    have := hν
    have hB := (isPointwiseCenteredBoundedProc_iff P Z).2 hB'
    refine ⟨hB, ν.map (rangeReindex Z), inferInstance, fun ε hε => ?_, ?_⟩
    · obtain ⟨K, hK, hνK⟩ := htight ε hε
      refine ⟨rangeReindex Z '' K, hK.image hJc, hνK.trans ?_⟩
      exact (measure_mono (subset_preimage_image _ K)).trans
        (Measure.le_map_apply hJc.measurable.aemeasurable _)
    · have heq : (fun n (ω : ℕ → 𝒳) => procSumLInf P hB (fun i : Fin n => canonSample i ω)) =
          fun n ω => rangeReindex Z (empProcLInfOf P hB' (fun i : Fin n => canonSample i ω)) :=
        funext fun n => funext fun ω => procSumLInf_eq P hB hB' _
      rw [heq]
      exact hw.map hJc

end Example2110

/-! ### Non-vacuity -/

/-- **Non-vacuity of the converse theorems**: for the standard normal sample on `ℝ` there is a
Borel probability measure `ν` with `d_BL(L*ₙ, ν) → 0` almost surely, so the hypotheses of
`integrable_and_weakConv_banachSum_of_ae_tendsto_dBL_banachBootLaw`,
`memLp_two_of_ae_tendsto_dBL_banachBootLaw` and (through convergence in probability)
`integrable_and_weakConv_banachSum_of_tendsto_measure_dBL_banachBootLaw` can be met. The limit is
the weak limit of the normalized sums given by the finite-dimensional central limit theorem
(`weakConv_empiricalVec`). -/
theorem exists_ae_tendsto_dBL_banachBootLaw_gaussianReal :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ᵐ ω ∂canonLaw (gaussianReal 0 1),
      Tendsto (fun n => dBL (banachBootLaw (fun i : Fin n => canonSample i ω)) ν) atTop
        (𝓝 0) := by
  have h2 : MemLp (canonSample 0) 2 (canonLaw (gaussianReal 0 1)) :=
    memLp_comp_canonSample measurable_id (memLp_id_gaussianReal 2)
  have hw := weakConv_empiricalVec (μ := canonLaw (gaussianReal 0 1)) (X := canonSample)
    (f := fun _ : Fin 1 => id) measurable_canonSample (fun _ => measurable_id) (fun _ => h2)
    (iIndepFun_canonSample _) (identDistrib_canonSample _)
  have hw' := hw.map (EuclideanSpace.proj (0 : Fin 1)).continuous
  have heq : (fun n ω => EuclideanSpace.proj (0 : Fin 1)
      (empiricalVec (canonLaw (gaussianReal 0 1)) canonSample (fun _ : Fin 1 => id) n ω)) =
      fun n ω => banachSum (∫ ω, canonSample 0 ω ∂canonLaw (gaussianReal 0 1))
        (fun i : Fin n => canonSample i ω) := by
    funext n ω
    have h1 : EuclideanSpace.proj (0 : Fin 1)
        (empiricalVec (canonLaw (gaussianReal 0 1)) canonSample (fun _ : Fin 1 => id) n ω) =
        (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, canonSample i ω -
          n * ∫ ω, canonSample 0 ω ∂canonLaw (gaussianReal 0 1)) := rfl
    rw [h1, banachSum, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun i => canonSample i ω) n]
  rw [heq] at hw'
  exact ⟨_, hw'.isProbabilityMeasure, ae_tendsto_dBL_banachBootLaw measurable_canonSample
    (iIndepFun_canonSample _) (identDistrib_canonSample _) h2 hw'⟩

end EmpiricalProcess
