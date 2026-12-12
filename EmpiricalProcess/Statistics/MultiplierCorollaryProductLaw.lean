/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.MultiplierCorollariesIndepExample

/-!
# Corollary 2.9.3: the joint limit as the image of a product measure

van der Vaart and Wellner (2023), Corollary 2.9.3 (p. 270): under the conditions of the
unconditional multiplier central limit theorem, and for a Donsker class `𝓕`,
`(n^{-1/2} ∑ (δ_{Xᵢ} − P), n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)) ⇝ (𝔾, 𝔾')` in `ℓ^∞(𝓕) × ℓ^∞(𝓕)`, where
`𝔾` and `𝔾'` are independent tight Brownian bridges.

`IsDonskerL2.exists_weakConv_jointMultProcLInf_prod` and
`IsDonskerL2.exists_weakConv_jointMultProcLInf_indepFun` give the limit `ν` as a tight Borel law
on `ℓ^∞(𝓕 ⊕ 𝓕) ≅ ℓ^∞(𝓕) × ℓ^∞(𝓕)` with independent components. This file identifies `ν` as the
image of the product measure `𝔾 ⊗ 𝔾` under the pairing map, shows that `ν` is the only Borel
measure with the product property on measurable rectangles, and treats multipliers of general
variance, where the second component is a scaled copy of the first.

## Main results

* `aemeasurable_sumLInf_prod`: the pairing map `ℓ^∞(S) × ℓ^∞(T) → ℓ^∞(S ⊕ T)` is almost
  everywhere measurable for `μ₁ ⊗ μ₂` (product of the Borel σ-fields) as soon as `μ₁` is a tight
  Borel probability law; `μ₂` is any s-finite measure.
* `map_sumLInf_prod_preimage_inter`: the image law `(μ₁ ⊗ μ₂) ∘ pair⁻¹` gives measure
  `μ₁(A) μ₂(B)` to the rectangle `{z : z|_S ∈ A, z|_T ∈ B}`.
* `eq_map_sumLInf_prod_of_measure_inter_eq_mul`: conversely, every measure `ν` on
  `ℓ^∞(S ⊕ T)` with `ν(z|_S ∈ A, z|_T ∈ B) = μ₁(A) μ₂(B)` for all Borel `A`, `B` equals this
  image law (`μ₁` a tight Borel probability law, `μ₂` σ-finite). No tightness of `ν` is needed.
* `IsDonskerL2.exists_weakConv_jointMultProcLInf_eq_map_prod`: **Corollary 2.9.3** in the book's
  normalization `E ξ² = 1`, with the limit `ν = (𝔾 ⊗ 𝔾) ∘ pair⁻¹` and `ν` unique among Borel
  measures with the product property on rectangles.
* `IsDonskerL2.exists_weakConv_jointMultProcLInf_eq_map_prod_smul`: **Corollary 2.9.3** for
  multipliers with `E ξ² > 0`: with `σ = (E ξ²)^{1/2}`, the second component has the law of
  `σ 𝔾`, and `ν` is the image of `𝔾 ⊗ 𝔾` under `(a, b) ↦ (a, σ b)`.
* `exists_weakConv_jointMultProcLInf_eq_map_prod_gaussianReal` and
  `exists_weakConv_jointMultProcLInf_eq_map_prod_smul_gaussianReal`: non-degenerate instances
  (standard normal data, `𝓕 = {x ↦ x}`, multipliers `N(0, 1)`, resp. `N(0, 4)` with `σ = 2`).

## Deviations from the book

* **Product σ-field.** On `ℓ^∞(𝓕) × ℓ^∞(𝓕)` Mathlib uses the product of the Borel σ-fields, for
  which the pairing map into `ℓ^∞(𝓕 ⊕ 𝓕)` (Borel σ-field) need not be measurable in general
  (for example when `𝓕` has cardinality at least the continuum). It is measurable on
  `K × ℓ^∞(𝓕)` for every separable Borel set `K`, which suffices for almost everywhere
  measurability under `𝔾 ⊗ 𝔾` because the tight law `𝔾` is concentrated on a σ-compact set.
  The image `(𝔾 ⊗ 𝔾) ∘ pair⁻¹` is therefore the Borel law of the pair of independent copies.
* **Hypotheses.** As in `IsDonskerL2.exists_weakConv_jointMultProcLInf_prod`: the Donsker
  property of `𝓕`, implicit in the book's "under the conditions of the preceding theorem", is
  stated explicitly; the class is nonempty and pointwise measurable with an envelope in `L₂(P)`,
  and the multipliers have `E ξ = 0` and `‖ξ‖_{2,1} < ∞`. Pointwise measurability and the
  envelope in `L₂(P)` are stronger than the book's hypotheses: Theorem 2.9.2 assumes only a
  measurable class, and a Donsker class has only an envelope with `P*(F > x) = o(x⁻²)`
  (Lemma 2.3.9).
* **General variance.** The book normalizes `E ξ² = 1`. For `E ξ² = σ² > 0` the second
  component is `σ 𝔾` rather than a Brownian bridge; this is the scaled form proved here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### The pairing map on product measures -/

section Pairing

variable {S T : Type*}

/-- A tight Borel probability law on `ℓ^∞(S)` is concentrated on a separable Borel set. -/
private theorem exists_measurableSet_isSeparable_of_tight {μ : Measure (LInf S)}
    [IsProbabilityMeasure μ]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf S), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ μ K) :
    ∃ K : Set (LInf S), MeasurableSet K ∧ TopologicalSpace.IsSeparable K ∧ μ Kᶜ = 0 := by
  choose K hK hμK using fun n : ℕ => ht (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨⋃ n, K n, MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet,
    TopologicalSpace.IsSeparable.iUnion fun n => (hK n).isSeparable, ?_⟩
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) zero_le
  exact (measure_mono (compl_subset_compl.2 (subset_iUnion K n))).trans
    (measure_compl_le_of_ofReal_one_sub_le (hK n).isClosed.measurableSet (hμK n))

/-- **The pairing map is almost everywhere measurable on products with a tight factor.** For a
tight Borel probability law `μ₁` on `ℓ^∞(S)` and any s-finite measure `μ₂` on `ℓ^∞(T)`, the map
`(a, b) ↦ (a, b) ∈ ℓ^∞(S ⊕ T)` is almost everywhere measurable for `μ₁ ⊗ μ₂`, the product
measure on the product of the Borel σ-fields. (It need not be measurable: the product of the
Borel σ-fields can be strictly smaller than the Borel σ-field of the product.) -/
theorem aemeasurable_sumLInf_prod {μ₁ : Measure (LInf S)} [IsProbabilityMeasure μ₁]
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf S), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ μ₁ K)
    (μ₂ : Measure (LInf T)) [SFinite μ₂] :
    AEMeasurable (sumLInf : LInf S × LInf T → LInf (S ⊕ T)) (μ₁.prod μ₂) := by
  classical
  obtain ⟨K, hKm, hKs, hμK⟩ := exists_measurableSet_isSeparable_of_tight ht₁
  have : TopologicalSpace.SeparableSpace K := hKs.separableSpace
  have : SecondCountableTopology K := inferInstance
  -- on `K × ℓ^∞(T)` the product σ-field is Borel, so the continuous pairing is measurable
  set h : K × LInf T → LInf (S ⊕ T) := fun q => sumLInf (q.1.1, q.2) with hhdef
  have hh : Measurable h :=
    (continuous_sumLInf.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).measurable
  set s : Set (LInf S × LInf T) := Prod.fst ⁻¹' K with hsdef
  have hs : MeasurableSet s := measurable_fst hKm
  set e : s → K × LInf T := fun q => (⟨q.1.1, q.2⟩, q.1.2) with hedef
  have he : Measurable e :=
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe)
  refine ⟨fun p => if hp : p ∈ s then h (e ⟨p, hp⟩) else 0,
    (hh.comp he).dite measurable_const hs, ?_⟩
  have hae : ∀ᵐ p ∂(μ₁.prod μ₂), p.1 ∈ K :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae (ae_iff.2 hμK)
  filter_upwards [hae] with p hp
  split_ifs with hps
  · rfl
  · exact absurd hp hps

/-- The pairing map composed with the two restrictions is the identity. -/
private theorem sumLInf_restrict (z : LInf (S ⊕ T)) :
    sumLInf (lInfPrecomp Sum.inl z, lInfPrecomp Sum.inr z) = z :=
  lp.ext (funext fun x => by cases x <;> rfl)

/-- The restrictions of a pair are its components. -/
private theorem preimage_sumLInf_inter (A : Set (LInf S)) (B : Set (LInf T)) :
    sumLInf ⁻¹' (lInfPrecomp Sum.inl ⁻¹' A ∩ lInfPrecomp Sum.inr ⁻¹' B) = A ×ˢ B := by
  ext p
  have h₁ : lInfPrecomp Sum.inl (sumLInf p) = p.1 := lp.ext (funext fun _ => rfl)
  have h₂ : lInfPrecomp Sum.inr (sumLInf p) = p.2 := lp.ext (funext fun _ => rfl)
  simp only [mem_preimage, mem_inter_iff, mem_prod, h₁, h₂]

/-- **The image of a product measure has the product property on rectangles.** For a tight
Borel probability law `μ₁` on `ℓ^∞(S)`, an s-finite `μ₂` on `ℓ^∞(T)` and Borel `A`, `B`, the
image of `μ₁ ⊗ μ₂` under the pairing map gives the set `{z : z|_S ∈ A, z|_T ∈ B}` measure
`μ₁(A) μ₂(B)`. -/
theorem map_sumLInf_prod_preimage_inter {μ₁ : Measure (LInf S)} [IsProbabilityMeasure μ₁]
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf S), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ μ₁ K)
    (μ₂ : Measure (LInf T)) [SFinite μ₂] {A : Set (LInf S)} {B : Set (LInf T)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ₁.prod μ₂).map sumLInf (lInfPrecomp Sum.inl ⁻¹' A ∩ lInfPrecomp Sum.inr ⁻¹' B) =
      μ₁ A * μ₂ B := by
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_sumLInf_prod ht₁ μ₂)
    (((continuous_lInfPrecomp _).measurable hA).inter ((continuous_lInfPrecomp _).measurable hB)),
    preimage_sumLInf_inter, Measure.prod_prod]

/-- **A law with the product property on rectangles is the image of the product measure.** Let
`μ₁` be a tight Borel probability law on `ℓ^∞(S)` and `μ₂` a σ-finite measure on `ℓ^∞(T)`. Every
measure `ν` on `ℓ^∞(S ⊕ T)` with `ν(z|_S ∈ A, z|_T ∈ B) = μ₁(A) μ₂(B)` for all Borel `A`, `B` is
the image of `μ₁ ⊗ μ₂` under the pairing map. In particular such a `ν` is unique; no tightness
of `ν` is assumed.

Proof: the restriction map `z ↦ (z|_S, z|_T)` is measurable into the product σ-field, its image
law is `μ₁ ⊗ μ₂` by the uniqueness of product measures, and the pairing map inverts it and is
almost everywhere measurable (`aemeasurable_sumLInf_prod`). -/
theorem eq_map_sumLInf_prod_of_measure_inter_eq_mul {ν : Measure (LInf (S ⊕ T))}
    {μ₁ : Measure (LInf S)} [IsProbabilityMeasure μ₁]
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf S), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ μ₁ K)
    {μ₂ : Measure (LInf T)} [SigmaFinite μ₂]
    (h : ∀ A B, MeasurableSet A → MeasurableSet B →
      ν (lInfPrecomp Sum.inl ⁻¹' A ∩ lInfPrecomp Sum.inr ⁻¹' B) = μ₁ A * μ₂ B) :
    ν = (μ₁.prod μ₂).map sumLInf := by
  set u : LInf (S ⊕ T) → LInf S × LInf T :=
    fun z => (lInfPrecomp Sum.inl z, lInfPrecomp Sum.inr z) with hudef
  have hu : Measurable u :=
    (continuous_lInfPrecomp _).measurable.prodMk (continuous_lInfPrecomp _).measurable
  have hprod : μ₁.prod μ₂ = ν.map u := by
    refine Measure.prod_eq fun A B hA hB => ?_
    rw [Measure.map_apply hu (hA.prod hB)]
    exact h A B hA hB
  have hsu : sumLInf ∘ u = id := funext sumLInf_restrict
  have hg : AEMeasurable sumLInf (ν.map u) := hprod ▸ aemeasurable_sumLInf_prod ht₁ μ₂
  rw [hprod, AEMeasurable.map_map_of_aemeasurable hg hu.aemeasurable, hsu, Measure.map_id]

end Pairing

/-! ### Scaling a centred Gaussian law -/

/-- Scaling a centred Gaussian vector by `c ≠ 0` multiplies its covariance matrix by `c²`. (No
positive semidefiniteness is assumed: for a matrix that is not positive semidefinite both sides
are the Dirac mass at `0`.) -/
private theorem map_smul_multivariateGaussian_zero {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    (multivariateGaussian 0 M).map (fun x => c • x) = multivariateGaussian 0 (c ^ 2 • M) := by
  by_cases hM : M.PosSemidef
  · have hM' : (c ^ 2 • M).PosSemidef := hM.smul (sq_nonneg c)
    refine Measure.ext_of_charFun (funext fun x => ?_)
    rw [charFun_map_smul, charFun_multivariateGaussian hM, charFun_multivariateGaussian hM']
    congr 1
    have hx : (c • x).ofLp = c • x.ofLp := rfl
    simp only [hx, inner_zero_right, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring
  · have hM' : ¬ (c ^ 2 • M).PosSemidef := fun h => hM (by
      have := h.smul (inv_nonneg.2 (sq_nonneg c))
      rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul] at this)
    rw [multivariateGaussian_of_not_posSemidef _ hM, multivariateGaussian_of_not_posSemidef _ hM',
      Measure.map_dirac' (measurable_const_smul c), smul_zero]

/-! ### Corollary 2.9.3 -/

section Corollary

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Corollary 2.9.3** (p. 270), image-of-product form, in the book's normalization
`E ξ² = 1`: for a nonempty pointwise measurable `IsDonskerL2` class `𝓕` with an envelope in
`L₂(P)` and multipliers `ξᵢ ∼ Q` independent of the data with `E ξ = 0`, `E ξ² = 1` and
`‖ξ‖_{2,1} < ∞`, there are a tight Borel probability law `𝔾` on `ℓ^∞(𝓕)`, the `P`-Brownian bridge
(centred Gaussian marginals with covariance `P((f − Pf)(g − Pg))`), and a tight Borel probability
law `ν` on `ℓ^∞(𝓕 ⊕ 𝓕)` such that
* `(𝔾ₙ, 𝔾'ₙ) ⇝ ν`;
* the pairing map is almost everywhere measurable for `𝔾 ⊗ 𝔾` and `ν = (𝔾 ⊗ 𝔾) ∘ pair⁻¹`: the
  limit is the law of a pair of independent copies of `𝔾`;
* `ν` is the only Borel measure on `ℓ^∞(𝓕 ⊕ 𝓕)` with
  `ν(z ∘ Sum.inl ∈ A, z ∘ Sum.inr ∈ B) = 𝔾(A) 𝔾(B)` for all Borel `A, B ⊆ ℓ^∞(𝓕)`.

The Donsker hypothesis, implicit in the book's "under the conditions of the preceding theorem",
is stated explicitly. -/
theorem IsDonskerL2.exists_weakConv_jointMultProcLInf_eq_map_prod {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    (hQ1 : ∫ t, t ^ 2 ∂Q = 1) :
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
      AEMeasurable (sumLInf : LInf 𝓕 × LInf 𝓕 → LInf (𝓕 ⊕ 𝓕)) (𝔾.prod 𝔾) ∧
      ν = (𝔾.prod 𝔾).map sumLInf ∧
      ∀ ν' : Measure (LInf (𝓕 ⊕ 𝓕)), (∀ A B : Set (LInf 𝓕), MeasurableSet A →
        MeasurableSet B →
          ν' (lInfPrecomp Sum.inl ⁻¹' A ∩ lInfPrecomp Sum.inr ⁻¹' B) = 𝔾 A * 𝔾 B) →
        ν' = ν := by
  obtain ⟨𝔾, ν, h𝔾, ht𝔾, hm, hν, htν, hw, -, -, hprod⟩ :=
    hD.exists_weakConv_jointMultProcLInf_prod hpm hG2 hG Q hQ0 hL hQ1
  have heq := eq_map_sumLInf_prod_of_measure_inter_eq_mul ht𝔾 hprod
  refine ⟨𝔾, ν, h𝔾, ht𝔾, hm, hν, htν, hw, aemeasurable_sumLInf_prod ht𝔾 𝔾, heq,
    fun ν' h' => ?_⟩
  rw [heq]
  exact eq_map_sumLInf_prod_of_measure_inter_eq_mul ht𝔾 h'

/-- **Corollary 2.9.3** (p. 270), image-of-product form, for multipliers of general variance
`E ξ² = σ² > 0`: for a nonempty pointwise measurable `IsDonskerL2` class `𝓕` with an envelope in
`L₂(P)` and multipliers `ξᵢ ∼ Q` independent of the data with `E ξ = 0`, `0 < E ξ²` and
`‖ξ‖_{2,1} < ∞`, there are a tight Borel probability law `𝔾` on `ℓ^∞(𝓕)`, the `P`-Brownian bridge,
and a tight Borel probability law `ν` on `ℓ^∞(𝓕 ⊕ 𝓕)` such that, with `σ = (E ξ²)^{1/2}`,
* `(𝔾ₙ, 𝔾'ₙ) ⇝ ν`;
* the first component of `ν` has law `𝔾` and the second has the law of `σ 𝔾` (scaled copy);
* `ν` is the image of `𝔾 ⊗ 𝔾` under `(a, b) ↦ (a, σ b)`, which is almost everywhere measurable;
* `ν` is the only Borel measure on `ℓ^∞(𝓕 ⊕ 𝓕)` with
  `ν(z ∘ Sum.inl ∈ A, z ∘ Sum.inr ∈ B) = 𝔾(A) · (σ 𝔾)(B)` for all Borel `A, B`.

The Donsker hypothesis is stated explicitly, as in the book-normalized form. -/
theorem IsDonskerL2.exists_weakConv_jointMultProcLInf_eq_map_prod_smul {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hL : lorentzNorm Q 2 ≠ ∞)
    (hQ2 : 0 < ∫ t, t ^ 2 ∂Q) :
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
      ν.map (lInfPrecomp Sum.inl) = 𝔾 ∧
      ν.map (lInfPrecomp Sum.inr) = 𝔾.map (fun a => Real.sqrt (∫ t, t ^ 2 ∂Q) • a) ∧
      AEMeasurable (fun p : LInf 𝓕 × LInf 𝓕 =>
        sumLInf (p.1, Real.sqrt (∫ t, t ^ 2 ∂Q) • p.2)) (𝔾.prod 𝔾) ∧
      ν = (𝔾.prod 𝔾).map (fun p => sumLInf (p.1, Real.sqrt (∫ t, t ^ 2 ∂Q) • p.2)) ∧
      ∀ ν' : Measure (LInf (𝓕 ⊕ 𝓕)), (∀ A B : Set (LInf 𝓕), MeasurableSet A →
        MeasurableSet B → ν' (lInfPrecomp Sum.inl ⁻¹' A ∩ lInfPrecomp Sum.inr ⁻¹' B) =
          𝔾 A * 𝔾.map (fun a => Real.sqrt (∫ t, t ^ 2 ∂Q) • a) B) →
        ν' = ν := by
  obtain ⟨ν, hν, htν, hw, hind, hm₁, hm₂⟩ :=
    hD.exists_weakConv_jointMultProcLInf_indepFun hpm hG2 hG Q hQ0 hL hQ2
  set σ := Real.sqrt (∫ t, t ^ 2 ∂Q) with hσdef
  have hσ : σ ≠ 0 := (Real.sqrt_pos.2 hQ2).ne'
  have hσ2 : σ ^ 2 = ∫ t, t ^ 2 ∂Q := Real.sq_sqrt hQ2.le
  set π₁ := lInfPrecomp (Sum.inl : 𝓕 → 𝓕 ⊕ 𝓕) with hπ₁def
  set π₂ := lInfPrecomp (Sum.inr : 𝓕 → 𝓕 ⊕ 𝓕) with hπ₂def
  have hπ₁c : Continuous π₁ := continuous_lInfPrecomp _
  have hπ₂c : Continuous π₂ := continuous_lInfPrecomp _
  have hsc : Continuous fun a : LInf 𝓕 => σ • a := continuous_const_smul σ
  set 𝔾 := ν.map π₁ with h𝔾def
  have h𝔾 : IsProbabilityMeasure 𝔾 :=
    (Measure.isProbabilityMeasure_map_iff hπ₁c.aemeasurable).2 hν
  have hp₂ : IsProbabilityMeasure (ν.map π₂) :=
    (Measure.isProbabilityMeasure_map_iff hπ₂c.aemeasurable).2 hν
  have hpσ : IsProbabilityMeasure (𝔾.map fun a => σ • a) :=
    (Measure.isProbabilityMeasure_map_iff hsc.aemeasurable).2 h𝔾
  have ht𝔾 := isTight_map_of_continuous htν hπ₁c
  have ht₂ := isTight_map_of_continuous htν hπ₂c
  have htσ := isTight_map_of_continuous ht𝔾 hsc
  -- the second component is the scaled copy `σ 𝔾`
  have h₂ : ν.map π₂ = 𝔾.map fun a => σ • a := by
    refine measure_eq_of_map_coordVec_eq_of_isTight ht₂ htσ fun k φ => ?_
    have hcv : coordVec φ ∘ (fun a : LInf 𝓕 => σ • a) = (fun x => σ • x) ∘ coordVec φ := by
      funext a
      ext j
      simp [coordVec]
    rw [hm₂, Measure.map_map (continuous_coordVec φ).measurable hsc.measurable, hcv,
      ← Measure.map_map (measurable_const_smul σ) (continuous_coordVec φ).measurable, hm₁,
      map_smul_multivariateGaussian_zero _ hσ, hσ2]
    congr 1
  -- the product property on rectangles
  have hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      ν (π₁ ⁻¹' A ∩ π₂ ⁻¹' B) = 𝔾 A * (𝔾.map fun a => σ • a) B := by
    intro A B hA hB
    rw [(indepFun_iff_measure_inter_preimage_eq_mul.1 hind) A B hA hB,
      ← Measure.map_apply hπ₁c.measurable hA, ← Measure.map_apply hπ₂c.measurable hB, h₂]
  have heq := eq_map_sumLInf_prod_of_measure_inter_eq_mul ht𝔾 hrect
  -- rewrite the image of `𝔾 ⊗ σ 𝔾` as an image of `𝔾 ⊗ 𝔾`
  have hpm' : Measurable (Prod.map (id : LInf 𝓕 → LInf 𝓕) fun a => σ • a) :=
    measurable_id.prodMap hsc.measurable
  have hmp : 𝔾.prod (𝔾.map fun a => σ • a) =
      (𝔾.prod 𝔾).map (Prod.map id fun a => σ • a) := by
    rw [← Measure.map_prod_map 𝔾 𝔾 measurable_id hsc.measurable, Measure.map_id]
  have hae : AEMeasurable (sumLInf : LInf 𝓕 × LInf 𝓕 → LInf (𝓕 ⊕ 𝓕))
      ((𝔾.prod 𝔾).map (Prod.map id fun a => σ • a)) :=
    hmp ▸ aemeasurable_sumLInf_prod ht𝔾 _
  have hcomp : ν = (𝔾.prod 𝔾).map (fun p => sumLInf (p.1, σ • p.2)) := by
    rw [heq, hmp, AEMeasurable.map_map_of_aemeasurable hae hpm'.aemeasurable]
    rfl
  have haem : AEMeasurable (fun p : LInf 𝓕 × LInf 𝓕 => sumLInf (p.1, σ • p.2)) (𝔾.prod 𝔾) :=
    hae.comp_aemeasurable hpm'.aemeasurable
  refine ⟨𝔾, ν, h𝔾, ht𝔾, fun k φ => ?_, hν, htν, hw, rfl, h₂, haem, hcomp,
    fun ν' h' => ?_⟩
  · exact hm₁ k φ
  · exact (eq_map_sumLInf_prod_of_measure_inter_eq_mul ht𝔾 h').trans heq.symm

end Corollary

/-! ### Non-degenerate instances -/

section Example

/-- **Non-vacuity of the image-of-product form of Corollary 2.9.3 (book's normalization).** For
standard normal data, the class `{x ↦ x}` with envelope `|x|` and standard normal multipliers,
the pair `(𝔾ₙ, 𝔾'ₙ)` converges weakly to the image `ν` of `𝔾 ⊗ 𝔾` under the pairing map, where
`𝔾` is a tight Brownian bridge with one-dimensional marginal `N(0, 1)` at `x ↦ x`. -/
theorem exists_weakConv_jointMultProcLInf_eq_map_prod_gaussianReal :
    ∃ (𝔾 : Measure (LInf ({fun x : ℝ => x} : Set (ℝ → ℝ))))
      (ν : Measure (LInf (({fun x : ℝ => x} : Set (ℝ → ℝ)) ⊕
        ({fun x : ℝ => x} : Set (ℝ → ℝ))))),
      IsProbabilityMeasure 𝔾 ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ 𝔾 K) ∧
      IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw ((gaussianReal 0 1).prod (gaussianReal 0 1)))
        (fun n ω => jointMultProcLInf (gaussianReal 0 1)
          (memLp_abs_gaussianReal_zero_one.integrable one_le_two)
          abs_le_abs_of_mem_singleton_id (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ν = (𝔾.prod 𝔾).map sumLInf ∧
      𝔾.map (coordVec ![⟨fun x : ℝ => x, rfl⟩]) = multivariateGaussian 0 1 := by
  have : Nonempty ({fun x : ℝ => x} : Set (ℝ → ℝ)) := ⟨⟨_, rfl⟩⟩
  have hD : IsDonskerL2 (gaussianReal 0 1) ({fun x : ℝ => x} : Set (ℝ → ℝ)) :=
    isDonskerL2_of_finite (finite_singleton _) fun f hf => by
      rw [mem_singleton_iff.1 hf]; exact memLp_id_gaussianReal 2
  have hpm : IsPointwiseMeasurable ({fun x : ℝ => x} : Set (ℝ → ℝ)) :=
    isPointwiseMeasurable_of_countable (countable_singleton _) fun f hf => by
      rw [mem_singleton_iff.1 hf]; exact measurable_id
  obtain ⟨𝔾, ν, h𝔾, ht𝔾, hm, hν, -, hw, -, heq, -⟩ :=
    hD.exists_weakConv_jointMultProcLInf_eq_map_prod hpm memLp_abs_gaussianReal_zero_one
      abs_le_abs_of_mem_singleton_id (gaussianReal 0 1) integral_id_gaussianReal
      LipschitzGaussianization.lorentzNorm_gaussianReal_ne_top
      integral_pow_two_gaussianReal_zero_one
  refine ⟨𝔾, ν, h𝔾, ht𝔾, hν, hw, heq, ?_⟩
  rw [hm]
  congr 1
  ext j l
  fin_cases j; fin_cases l
  exact bridgeCov_gaussianReal_id

/-- `∫ t² dN(0, 4) = 4`. -/
private theorem integral_pow_two_gaussianReal_zero_four :
    ∫ t, t ^ 2 ∂(gaussianReal 0 4) = 4 := by
  have h := variance_eq_integral (X := id) (μ := gaussianReal 0 4) measurable_id.aemeasurable
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  exact_mod_cast h.symm

/-- Multipliers `N(0, 4)` satisfy `‖ξ‖_{2,1} < ∞`. -/
private theorem lorentzNorm_gaussianReal_zero_four_ne_top :
    lorentzNorm (gaussianReal 0 4) 2 ≠ ∞ := by
  refine LipschitzGaussianization.lorentzNorm_two_ne_top_of_integrable_rpow (r := 4)
    (by norm_num) ?_
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 4) 4 (by norm_num)).integrable_norm_rpow
    (by norm_num) (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp

/-- **Non-vacuity of the scaled image-of-product form of Corollary 2.9.3.** For standard normal
data, the class `{x ↦ x}` with envelope `|x|` and multipliers `N(0, 4)` (so `σ = 2`), the pair
`(𝔾ₙ, 𝔾'ₙ)` converges weakly to the image `ν` of `𝔾 ⊗ 𝔾` under `(a, b) ↦ (a, 2 b)`, where `𝔾` is
a tight Brownian bridge with one-dimensional marginal `N(0, 1)` at `x ↦ x`; the second component
of `ν` has the law of `2 𝔾`. -/
theorem exists_weakConv_jointMultProcLInf_eq_map_prod_smul_gaussianReal :
    ∃ (𝔾 : Measure (LInf ({fun x : ℝ => x} : Set (ℝ → ℝ))))
      (ν : Measure (LInf (({fun x : ℝ => x} : Set (ℝ → ℝ)) ⊕
        ({fun x : ℝ => x} : Set (ℝ → ℝ))))),
      IsProbabilityMeasure 𝔾 ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ 𝔾 K) ∧
      IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw ((gaussianReal 0 4).prod (gaussianReal 0 1)))
        (fun n ω => jointMultProcLInf (gaussianReal 0 1)
          (memLp_abs_gaussianReal_zero_one.integrable one_le_two)
          abs_le_abs_of_mem_singleton_id (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ν.map (lInfPrecomp Sum.inl) = 𝔾 ∧
      ν.map (lInfPrecomp Sum.inr) = 𝔾.map (fun a => (2 : ℝ) • a) ∧
      ν = (𝔾.prod 𝔾).map (fun p => sumLInf (p.1, (2 : ℝ) • p.2)) ∧
      𝔾.map (coordVec ![⟨fun x : ℝ => x, rfl⟩]) = multivariateGaussian 0 1 := by
  have : Nonempty ({fun x : ℝ => x} : Set (ℝ → ℝ)) := ⟨⟨_, rfl⟩⟩
  have hD : IsDonskerL2 (gaussianReal 0 1) ({fun x : ℝ => x} : Set (ℝ → ℝ)) :=
    isDonskerL2_of_finite (finite_singleton _) fun f hf => by
      rw [mem_singleton_iff.1 hf]; exact memLp_id_gaussianReal 2
  have hpm : IsPointwiseMeasurable ({fun x : ℝ => x} : Set (ℝ → ℝ)) :=
    isPointwiseMeasurable_of_countable (countable_singleton _) fun f hf => by
      rw [mem_singleton_iff.1 hf]; exact measurable_id
  have hσ : Real.sqrt (∫ t, t ^ 2 ∂(gaussianReal 0 4)) = 2 := by
    rw [integral_pow_two_gaussianReal_zero_four, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨𝔾, ν, h𝔾, ht𝔾, hm, hν, -, hw, h₁, h₂, -, hcomp, -⟩ :=
    hD.exists_weakConv_jointMultProcLInf_eq_map_prod_smul hpm memLp_abs_gaussianReal_zero_one
      abs_le_abs_of_mem_singleton_id (gaussianReal 0 4) integral_id_gaussianReal
      lorentzNorm_gaussianReal_zero_four_ne_top
      (by rw [integral_pow_two_gaussianReal_zero_four]; norm_num)
  rw [hσ] at h₂ hcomp
  refine ⟨𝔾, ν, h𝔾, ht𝔾, hν, hw, h₁, h₂, hcomp, ?_⟩
  rw [hm]
  congr 1
  ext j l
  fin_cases j; fin_cases l
  exact bridgeCov_gaussianReal_id

end Example

end EmpiricalProcess
