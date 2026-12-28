/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEmpirical
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Statistics.ContiguousAlternatives

/-!
# Theorem 2.8.2, (ii) ⇒ (i), with the Brownian bridge limits constructed

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8.2,
Theorem 2.8.2 (p. 260, proof pp. 260–261).

The library's form of Theorem 2.8.2, (ii) ⇒ (i), for the empirical process
(`eventually_outerBLDist_empProcLInf_le`) takes the limits `L_P` as given, with their
Brownian-bridge marginals (`hmarg`) and their uniform pre-Gaussianity in probability form
(`hlim`) as hypotheses. Here both are derived from condition (ii) itself.

## Main results

* `exists_uniformPreGaussian_uniformDonsker`: **Theorem 2.8.2, (ii) ⇒ (i)**, for the empirical
  process over a family `P : ι → Measure 𝒳`. Under a uniformly square integrable envelope,
  uniform total boundedness in `L₂(P)` and uniform asymptotic `L₂(P)`-equicontinuity, there are
  tight Borel probability laws `L_P` on `ℓ^∞(𝓕)` with the `P`-Brownian-bridge marginals
  `N(0, (P(f_j − P f_j)(f_k − P f_k))_{j,k})` such that
  * `𝔾_{n,P} ⇝ L_P` for every `P` (each `L_P` is the tight Brownian bridge `𝔾_P`, unique as a
    tight law with these marginals by Lemma 1.5.3);
  * `𝓕` is pre-Gaussian uniformly in `P`, in the probability form
    `sup_P L_P(sup_{‖f − g‖_{P,2} < δ} |z(f) − z(g)| > x) → 0` as `δ → 0`;
  * `𝓕` is Donsker uniformly in `P`:
    `sup_P sup_{h ∈ BL₁} |E* h(𝔾_{n,P}) − ∫ h dL_P| → 0`.
* `exists_uniformPreGaussian_uniformDonsker_of_vc`: **Theorem 2.8.3** (p. 262) for countable
  VC-subgraph classes, with the pre-Gaussianity conclusion and the limits constructed.
* `exists_uniformPreGaussian_uniformDonsker_unitLevelClass`: non-vacuity, for the infinite
  countable class `{x ↦ q 1{x ≥ q} : q ∈ ℚ ∩ [0, 1]}` (infinite: `x ↦ q 1{x ≥ q}` takes only the
  values `0` and `q`, and `q` at `x = q`, so distinct `q` give distinct functions) and an
  arbitrary family of laws on `ℝ`.

## Proof

For each fixed `P`, condition (ii) gives the library's `IsDonskerL2` and hence a tight limit
`L_P` with Gaussian marginals (Theorem 1.5.4 through `IsDonskerL2.exists_weakConv`), first on the
canonical sequence space and then, since the coordinate projection is perfect, on `(𝒳ⁿ, Pⁿ)`.
The uniform pre-Gaussianity is the book's portmanteau step (p. 260): the set
`{z : sup_{‖f − g‖_{P,2} < δ} |z(f) − z(g)| > x}` is open in `ℓ^∞(𝓕)`, so
`L_P(·) ≤ liminf_n P*(𝔾_{n,P} ∈ ·)`, which is at most `η` for all `P` simultaneously by the uniform
equicontinuity. The book applies the portmanteau theorem to the finite-dimensional marginals
and then passes to a countable dense subset through the continuity of the sample paths; here it
is applied in `ℓ^∞(𝓕)` directly, so neither step is needed. The uniform Donsker property then
follows from `eventually_outerBLDist_empProcLInf_le`.

## Deviations (the library's own)

* As in `Donsker/Uniform.lean`, the `L₂(P)` distance replaces the book's `ρ_P`: the nets of (ii)
  are `L₂(P)` nets (stronger than `ρ_P` nets), the equicontinuity and the modulus in the
  pre-Gaussianity conclusion use the `L₂(P)` modulus (weaker than the `ρ_P` modulus).
* This module concludes uniform pre-Gaussianity in probability form for the `L₂(P)` modulus.
  The source-intrinsic characterization, including integrable expected moduli and uniformly
  bounded expected path norms (p. 260), is in
  `EmpiricalProcess.Statistics.UniformDonskerIntrinsic` and
  `EmpiricalProcess.Statistics.UniformDonskerIntrinsicConverse`. The forward direction starts from
  original intrinsic nets and empirical equicontinuity. The converse assumes uniform Donsker
  convergence in bounded-Lipschitz distance and expectation-form pre-Gaussianity of the bridge laws,
  and returns
  those intrinsic conditions. Under the L2 assumptions of this module,
  `EmpiricalProcess.Statistics.UniformDonskerCanonical` and
  `EmpiricalProcess.Statistics.UniformDonskerCanonicalConsumers` add intrinsic expected moduli and
  uniformly bounded integrable expected norms to the constructed laws, preserving actual weak and
  uniform BL convergence. Actual canonical-small pair anchors transfer the old L2 expectations.
  The hypotheses and probability-form conclusions of the theorems here remain as stated.
  `EmpiricalProcess.Statistics.UniformIntrinsicBernoulli` gives an infinite slope-class instance
  with the Gaussian limit pinned as a nonzero continuous image of a standard normal variable.
* The class is nonempty, and the integrability `hFi` of the envelope, implied by `hSI`, only
  names the proof term used by `empProcLInf`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The first `n` coordinates of `(𝒳^∞, P^∞)` have law `Pⁿ`. -/
private theorem map_canonLaw_seqTake_eq_pi (Q : Measure 𝒳) [IsProbabilityMeasure Q] (n : ℕ) :
    (canonLaw Q).map (seqTake n) = Measure.pi fun _ : Fin n => Q := by
  rw [show seqTake n = Prod.fst ∘ seqSplitAt (𝒳 := 𝒳) n from rfl,
    ← Measure.map_map measurable_fst (seqSplitAt n).measurable,
    (measurePreserving_seqSplitAt Q n).map_eq, Measure.map_fst_prod]
  simp

private theorem measurable_seqTake' (n : ℕ) : Measurable (seqTake (𝒳 := 𝒳) n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- The covariance matrix of the canonical sample is the covariance under `Q`. -/
private theorem empiricalCovMatrix_canonLaw_eq_of (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    {k : ℕ} {f : Fin k → 𝒳 → ℝ} (hf : ∀ j, Measurable (f j)) :
    empiricalCovMatrix (canonLaw Q) canonSample f = Matrix.of fun j l =>
      ∫ ξ, (f j ξ - ∫ x, f j x ∂Q) * (f l ξ - ∫ x, f l x ∂Q) ∂Q := by
  ext j l
  have h := covariance_map (μ := canonLaw Q) (Z := canonSample 0)
    (hf j).aestronglyMeasurable (hf l).aestronglyMeasurable
    (measurable_canonSample 0).aemeasurable
  rw [map_canonSample] at h
  calc empiricalCovMatrix (canonLaw Q) canonSample f j l =
        cov[f j ∘ canonSample 0, f l ∘ canonSample 0; canonLaw Q] := rfl
    _ = cov[f j, f l; Q] := h.symm
    _ = _ := rfl

variable {ι : Type*} {P : ι → Measure 𝒳} [∀ i, IsProbabilityMeasure (P i)]

/-- **Theorem 2.8.2, (ii) ⇒ (i), for the empirical process, with the limits constructed**
(van der Vaart and Wellner, 2023, §2.8.2, p. 260, proof pp. 260–261). Let `𝓕` be a nonempty
class of measurable functions with a measurable envelope `F ≥ 0` that is square integrable
uniformly in `P` over a family `P : ι → Measure 𝒳`, and assume

* (`hnet`) uniform total boundedness in `L₂(P)`: for every `r > 0` there is `N` such that for
  every `P` the class has an `r`-net in `L₂(P)` of at most `N` of its members;
* (`haec`) uniform asymptotic `L₂(P)`-equicontinuity of `𝔾_{n,P}`.

Then there are Borel probability laws `L_P` on `ℓ^∞(𝓕)` that are tight, have the `P`-Brownian
bridge marginals `N(0, (P(f_j − P f_j)(f_k − P f_k))_{j,k})`, satisfy `𝔾_{n,P} ⇝ L_P` for every
`P`, are uniformly pre-Gaussian in probability form (for all `x, η > 0` there is `δ > 0` with
`L_P(sup_{‖f − g‖_{P,2} < δ} |z(f) − z(g)| > x) ≤ η` for every `P`), and `𝓕` is Donsker
uniformly in `P`: `sup_P sup_{h ∈ BL₁} |E* h(𝔾_{n,P}) − ∫ h dL_P| → 0`.

A tight Borel law on `ℓ^∞(𝓕)` is determined by its finite-dimensional marginals (Lemma 1.5.3),
so each `L_P`
is the tight `P`-Brownian bridge. Deviations: the `L₂(P)` distance replaces `ρ_P` (see the
module docstring); the expectation form of uniform pre-Gaussianity is not concluded. -/
theorem exists_uniformPreGaussian_uniformDonsker {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : 𝓕.Nonempty)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F)
    (hFi : ∀ i, Integrable F (P i))
    (hnet : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧
      (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧ ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (P i) < ENNReal.ofReal r)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i,
      (Measure.pi fun _ : Fin n => P i) {y | ENNReal.ofReal x < empModulus (P i) 𝓕 δ y} ≤ η) :
    ∃ L : ι → Measure (LInf 𝓕), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → 𝓕) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : 𝒳 → ℝ) ξ - ∫ x, (g j : 𝒳 → ℝ) x ∂P i) *
              ((g k : 𝒳 → ℝ) ξ - ∫ x, (g k : 𝒳 → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → 𝒳) => empProcLInf (P i) (hFi i) hF y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε := by
  have : Nonempty 𝓕 := h𝓕.to_subtype
  obtain ⟨B, -, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  -- for each fixed `P`, condition (ii) is the library's `IsDonskerL2`
  have hD : ∀ i, IsDonskerL2 (P i) 𝓕 := by
    intro i
    refine ⟨fun f hf => (hB i).1.of_le (h𝓕m f hf).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f hf z).trans (le_abs_self _)),
      fun ε hε => ?_, fun x hx η hη => ?_⟩
    · obtain ⟨N, hN⟩ := hnet ε hε
      obtain ⟨S, -, hS, hcov⟩ := hN i
      exact ⟨S, hS, hcov⟩
    · obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hev] with n hn
      refine le_trans ?_ (hn i)
      calc canonLaw (P i) {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (P i) < ENNReal.ofReal δ ∧
            x < |empProc (P i) (f - g) (fun k : Fin n => canonSample k ω)|}
          ≤ canonLaw (P i) (seqTake n ⁻¹'
              {y | ENNReal.ofReal x < empModulus (P i) 𝓕 δ y}) := by
            refine measure_mono fun ω hω => ?_
            obtain ⟨f, hf, g, hg, hfg, hlt⟩ := hω
            show ENNReal.ofReal x < empModulus (P i) 𝓕 δ (seqTake n ω)
            refine lt_of_lt_of_le ?_
              (le_iSup₂_of_le f hf (le_iSup₂_of_le g hg (le_iSup_of_le hfg le_rfl)))
            rw [Real.eNorm_eq_ofReal_abs]
            exact (ENNReal.ofReal_lt_ofReal_iff (hx.trans hlt)).2 hlt
        _ ≤ (canonLaw (P i)).map (seqTake n)
              {y | ENNReal.ofReal x < empModulus (P i) 𝓕 δ y} :=
            Measure.le_map_apply (measurable_seqTake' n).aemeasurable _
        _ = _ := by rw [map_canonLaw_seqTake_eq_pi]
  -- the limits
  have hex := fun i => (hD i).exists_weakConv h𝓕m (hFi i) hF
  choose L hLp hLt hLw hLm using hex
  have : ∀ i, IsProbabilityMeasure (L i) := hLp
  have hW : ∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
      (fun n (y : Fin n → 𝒳) => empProcLInf (P i) (hFi i) hF y) atTop (L i) := fun i =>
    (weakConv_canonLaw_seqTake_iff (P i)
      (X := fun n (y : Fin n → 𝒳) => empProcLInf (P i) (hFi i) hF y)).1 (hLw i)
  -- the Brownian-bridge marginals
  have hmarg : ∀ (N : ℕ) (g : Fin N → 𝓕) i,
      (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
        multivariateGaussian 0 (Matrix.of fun j k =>
          ∫ ξ, ((g j : 𝒳 → ℝ) ξ - ∫ x, (g j : 𝒳 → ℝ) x ∂P i) *
            ((g k : 𝒳 → ℝ) ξ - ∫ x, (g k : 𝒳 → ℝ) x ∂P i) ∂P i) := by
    intro N g i
    have hcm : Measurable fun z : LInf 𝓕 =>
        (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N)) :=
      (continuous_coordVec g).measurable
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_map hcm.aemeasurable φ.continuous.aestronglyMeasurable]
    have h := hLm i N g φ
    rw [empiricalCovMatrix_canonLaw_eq_of (P i) fun j => h𝓕m _ (g j).2] at h
    exact h
  -- uniform pre-Gaussianity: the portmanteau theorem for the open modulus sets
  have hlim : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
      L i {z | ENNReal.ofReal x <
        lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) δ z} ≤
          ENNReal.ofReal η := by
    intro x hx η hη
    obtain ⟨δ, hδ, hev⟩ := haec x hx (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, fun i => ?_⟩
    set U := {z : LInf 𝓕 | ENNReal.ofReal x < lInfModulus
      (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) (ENNReal.ofReal δ) z}
      with hU
    have hUo : IsOpen U := isOpen_lt_lInfModulus _ _ _
    refine ((hW i).le_liminf_one_sub_measure_of_isOpen hUo).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hev] with n hn
    have h1 : (1 : ℝ≥0∞) - (Measure.pi fun _ : Fin n => P i)
        {y | empProcLInf (P i) (hFi i) hF y ∉ U} ≤
        (Measure.pi fun _ : Fin n => P i) {y | empProcLInf (P i) (hFi i) hF y ∈ U} := by
      rw [tsub_le_iff_right]
      have h2 := measure_univ_le_add_compl (μ := Measure.pi fun _ : Fin n => P i)
        {y | empProcLInf (P i) (hFi i) hF y ∈ U}
      rw [measure_univ] at h2
      exact h2
    refine h1.trans ((measure_mono fun y hy => ?_).trans (hn i))
    exact lt_of_lt_of_le hy (lInfModulus_empProcLInf_le (hFi i) hF h𝓕m δ y)
  exact ⟨L, hLp, hLt, hmarg, hW, hlim,
    eventually_outerBLDist_empProcLInf_le h𝓕 h𝓕m hFm hF0 hF hSI hFi hnet haec hmarg hlim⟩


/-- **Theorem 2.8.3 for countable VC-subgraph classes, with the limits constructed** (van der
Vaart and Wellner, 2023, §2.8.2, p. 262): a nonempty countable class of measurable functions
whose subgraphs shatter no set of more than `V` points, with a measurable envelope `F ≥ 0` that
is square integrable uniformly in `P`, is Donsker and pre-Gaussian uniformly in `P`, with the
conclusion of `exists_uniformPreGaussian_uniformDonsker`. This removes the hypotheses `hmarg`
and `hlim` of `eventually_outerBLDist_empProcLInf_le_of_vc`. Deviations: countable VC-subgraph
classes instead of `P`-measurable classes under the general uniform entropy condition; the
`L₂(P)` distance for `ρ_P`; pre-Gaussianity in probability form; `hFi` is implied by `hSI`. -/
theorem exists_uniformPreGaussian_uniformDonsker_of_vc (V : ℕ) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕.Nonempty) (h𝓕c : 𝓕.Countable) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V)
    (hSI : IsUniformlySqIntegrable P F) (hFi : ∀ i, Integrable F (P i)) :
    ∃ L : ι → Measure (LInf 𝓕), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → 𝓕) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : 𝒳 → ℝ) ξ - ∫ x, (g j : 𝒳 → ℝ) x ∂P i) *
              ((g k : 𝒳 → ℝ) ξ - ∫ x, (g k : 𝒳 → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → 𝒳) => empProcLInf (P i) (hFi i) hF y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  exact exists_uniformPreGaussian_uniformDonsker h𝓕 h𝓕m hFm hF0 hF hSI hFi
    (fun r hr => exists_card_le_net_of_vc_uniform V h𝓕m hFm hF0 hF hV (fun i => (hB i).1) hB0
      (fun i => (hB i).2) hr)
    (fun x hx η hη => eventually_measure_empModulus_le_of_vc_uniform V h𝓕c h𝓕m hFm hF0 hF hV
      hSI hx hη)

/-- **Non-vacuity of Theorem 2.8.2, (ii) ⇒ (i), and of Theorem 2.8.3 with the limits
constructed**: the countable class `unitLevelClass = {x ↦ q 1{x ≥ q} : q ∈ ℚ ∩ [0, 1]}`
(envelope `1`, VC-subgraph) is Donsker and pre-Gaussian uniformly over an arbitrary family
`P : ι → Measure ℝ` of probability measures (for instance all of them); the limits are the tight
`P`-Brownian bridges, nondegenerate as soon as `P` does not put all its mass on one side of
some rational `q ∈ (0, 1]` (the marginal at `x ↦ q 1{x ≥ q}` has variance
`q² P[q, ∞)(1 − P[q, ∞))`). -/
theorem exists_uniformPreGaussian_uniformDonsker_unitLevelClass {ι : Type*}
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    ∃ L : ι → Measure (LInf unitLevelClass), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf unitLevelClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → unitLevelClass) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : ℝ → ℝ) ξ - ∫ x, (g j : ℝ → ℝ) x ∂P i) *
              ((g k : ℝ → ℝ) ξ - ∫ x, (g k : ℝ → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → ℝ) => empProcLInf (P i) (integrable_const (1 : ℝ))
          (fun _ hf z => abs_le_one_of_mem_unitLevelClass hf z) y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : unitLevelClass =>
            eLpNorm ((f : ℝ → ℝ) - (g : ℝ → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (integrable_const (1 : ℝ))
          (fun _ hf z => abs_le_one_of_mem_unitLevelClass hf z) y) (L i) ≤ ε :=
  exists_uniformPreGaussian_uniformDonsker_of_vc 2
    (Set.Nonempty.image _ (⟨0, le_rfl, zero_le_one⟩ : {q : ℚ | 0 ≤ q ∧ q ≤ 1}.Nonempty))
    unitLevelClass_countable
    (fun _ hf => measurable_of_mem_unitLevelClass hf) measurable_const (fun _ => zero_le_one)
    (fun _ hf z => abs_le_one_of_mem_unitLevelClass hf z)
    card_le_two_of_shatters_unitLevelClass (isUniformlySqIntegrable_one P)
    (fun _ => integrable_const (1 : ℝ))

end EmpiricalProcess
