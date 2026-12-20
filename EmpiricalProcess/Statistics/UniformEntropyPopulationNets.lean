/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Uniform
import EmpiricalProcess.Donsker.UniformEntropyDiscrete
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy

/-!
# Uniform population nets from original uniform entropy

The finite-separated-set approximation in the proof of Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262) uses strong laws only for
finitely many fixed functions. It needs no P-measurability or countable
approximating subclass of the original class, and selects no random net.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal
variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The strong law of large numbers along the canonical i.i.d. sequence, in the form of
integrals against the empirical measures of the first `k` coordinates. -/
private lemma ae_tendsto_integral_empiricalMeasure_canonLaw (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] {g : 𝒳 → ℝ} (hgm : Measurable g) (hg : Integrable g μ) :
    ∀ᵐ ω ∂canonLaw μ, Tendsto (fun k : ℕ => ∫ x, g x ∂empiricalMeasure (fun i : Fin k => ω i))
      atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hind : Pairwise fun i j => IndepFun (canonSample (𝒳 := 𝒳) i) (canonSample j)
      (canonLaw μ) := fun i j hij => (iIndepFun_canonSample μ).indepFun hij
  have hmap : (canonLaw μ).map (canonSample 0) = μ := map_canonSample μ 0
  have h := ae_tendsto_empDev (μ := canonLaw μ) (X := canonSample) measurable_canonSample
    hind (fun i => identDistrib_canonSample μ i) hgm (by rw [hmap]; exact hg)
  filter_upwards [h] with ω hω
  rw [hmap] at hω
  have := hω.add_const (∫ x, g x ∂μ)
  rw [zero_add] at this
  refine this.congr fun k => ?_
  rw [integral_empiricalMeasure _ hgm, Fin.sum_univ_eq_sum_range (fun i => g (ω i))]
  simp only [empDev, canonSample]
  ring

/-- `‖h‖_{ℙ_y,2} = √(∫ h² dℙ_y)` for a measurable `h`. -/
private lemma eLpNorm_two_empiricalMeasure_eq {k : ℕ} (y : Fin k → 𝒳) {h : 𝒳 → ℝ}
    (hh : Measurable h) :
    eLpNorm h 2 (empiricalMeasure y) = ENNReal.ofReal √(∫ x, h x ^ 2 ∂empiricalMeasure y) :=
  eLpNorm_two_eq_ofReal_sqrt ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).2
    (integrable_empiricalMeasure y (hh.pow_const 2)))

/-- **Finite separated sets transfer from a probability measure to empirical measures.** Let
`μ` be a probability measure, `F` measurable with `F ∈ L₂(μ)` and `‖F‖_{μ,2} ≠ 0`, and `S` a
finite set of measurable functions in `L₂(μ)` that is separated at radius `c ‖F‖_{μ,2}` in
`L₂(μ)`. Then some empirical measure `ℙ_y` has `‖F‖_{ℙ_y,2} ≠ 0` and `S` is separated at radius
`c ‖F‖_{ℙ_y,2}` in `L₂(ℙ_y)`. The sample is a typical path of the strong law of large numbers
for the finitely many functions `F²` and `(f − g)²`, `f, g ∈ S`. -/
private theorem finite_separated_transfer (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 μ) (hF : eLpNorm F 2 μ ≠ 0)
    {c : ℝ≥0∞} {S : Set (𝒳 → ℝ)} (hSfin : S.Finite) (hSm : ∀ f ∈ S, Measurable f)
    (hS2 : ∀ f ∈ S, MemLp f 2 μ)
    (hS : S.Pairwise fun f g => c * eLpNorm F 2 μ < eLpNorm (f - g) 2 μ) :
    ∃ (n : ℕ) (y : Fin n → 𝒳), eLpNorm F 2 (empiricalMeasure y) ≠ 0 ∧
      S.Pairwise fun f g => c * eLpNorm F 2 (empiricalMeasure y) <
        eLpNorm (f - g) 2 (empiricalMeasure y) := by
  set E : (ℕ → 𝒳) → ℕ → (𝒳 → ℝ) → ℝ :=
    fun ω k h => ∫ x, h x ^ 2 ∂empiricalMeasure (fun i : Fin k => ω i) with hEdef
  set c' := c.toReal
  have haF : 0 < ∫ x, F x ^ 2 ∂μ := by
    have h0 : 0 ≤ ∫ x, F x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hF
      rw [eLpNorm_two_eq_ofReal_sqrt hF2, ← h, Real.sqrt_zero, ENNReal.ofReal_zero]
  -- the real form of the separation
  have hreal : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      c ≠ ⊤ ∧ c' ^ 2 * ∫ x, F x ^ 2 ∂μ < ∫ x, (f - g) x ^ 2 ∂μ := by
    intro f hf g hg hfg
    have h := hS hf hg hfg
    have hc : c ≠ ⊤ := by
      rintro rfl
      rw [ENNReal.top_mul hF] at h
      exact not_top_lt h
    refine ⟨hc, ?_⟩
    rw [eLpNorm_two_eq_ofReal_sqrt hF2, eLpNorm_two_eq_ofReal_sqrt ((hS2 f hf).sub (hS2 g hg)),
      ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_lt_ofReal_iff'] at h
    have h1 := h.1
    have hc0 : 0 ≤ c' := ENNReal.toReal_nonneg
    have hs := Real.sqrt_nonneg (∫ x, F x ^ 2 ∂μ)
    have hsq : (c' * √(∫ x, F x ^ 2 ∂μ)) ^ 2 < (√(∫ x, (f - g) x ^ 2 ∂μ)) ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt haF.le,
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at hsq
  -- the strong law for `F²` and the `(f − g)²`
  have hlawF := ae_tendsto_integral_empiricalMeasure_canonLaw μ (hFm.pow_const 2) hF2.integrable_sq
  have hlawS : ∀ᵐ ω ∂canonLaw μ, ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ∀ᶠ k in atTop,
      c' ^ 2 * E ω k F < E ω k (f - g) := by
    refine (eventually_all_finite hSfin).2 fun f hf => (eventually_all_finite hSfin).2
      fun g hg => ?_
    by_cases hfg : f = g
    · exact Eventually.of_forall fun _ h => absurd hfg h
    have hfgm : Measurable (f - g) := (hSm f hf).sub (hSm g hg)
    have hlaw := ae_tendsto_integral_empiricalMeasure_canonLaw μ (hfgm.pow_const 2)
      ((hS2 f hf).sub (hS2 g hg)).integrable_sq
    filter_upwards [hlaw, hlawF] with ω h1 h2 _
    have ht : Tendsto (fun k => E ω k (f - g) - c' ^ 2 * E ω k F) atTop
        (𝓝 (∫ x, (f - g) x ^ 2 ∂μ - c' ^ 2 * ∫ x, F x ^ 2 ∂μ)) :=
      h1.sub (h2.const_mul _)
    have hpos : 0 < ∫ x, (f - g) x ^ 2 ∂μ - c' ^ 2 * ∫ x, F x ^ 2 ∂μ := by
      linarith [(hreal f hf g hg hfg).2]
    filter_upwards [ht.eventually (lt_mem_nhds hpos)] with k hk
    linarith
  obtain ⟨ω, hωS, hωF⟩ := (hlawS.and hlawF).exists
  have hk : ∀ᶠ k in atTop, (0 < E ω k F ∧ ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      c' ^ 2 * E ω k F < E ω k (f - g)) := by
    refine (hωF.eventually (lt_mem_nhds haF)).and ?_
    refine (eventually_all_finite hSfin).2 fun f hf => (eventually_all_finite hSfin).2
      fun g hg => ?_
    by_cases hfg : f = g
    · exact Eventually.of_forall fun _ h => absurd hfg h
    · exact (hωS f hf g hg hfg).mono fun _ h _ => h
  obtain ⟨k, hkF, hkS⟩ := hk.exists
  refine ⟨k, fun i => ω i, ?_, fun f hf g hg hfg => ?_⟩
  · rw [eLpNorm_two_empiricalMeasure_eq _ hFm]
    exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hkF)).ne'
  · have hc := (hreal f hf g hg hfg).1
    have hfgm : Measurable (f - g) := (hSm f hf).sub (hSm g hg)
    have hlt := hkS f hf g hg hfg
    beta_reduce
    rw [eLpNorm_two_empiricalMeasure_eq _ hFm, eLpNorm_two_empiricalMeasure_eq _ hfgm,
      ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have hE0 : 0 ≤ E ω k F := integral_nonneg fun x => sq_nonneg _
    have hc0 : 0 ≤ c' := ENNReal.toReal_nonneg
    refine (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (lt_of_le_of_lt (by positivity) hlt))).2
      ?_
    calc c' * √(E ω k F) = √(c' ^ 2 * E ω k F) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc0]
      _ < √(E ω k (f - g)) := Real.sqrt_lt_sqrt (by positivity) hlt

private theorem exists_empirical_packing_bound {G : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hJ : uniformEntropyIntegral G F 1 ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ (n : ℕ) (y : Fin n → 𝒳), eLpNorm F 2 (empiricalMeasure y) ≠ 0 →
      lpPackingNumber 2 (empiricalMeasure y)
        (ENNReal.ofReal ε * eLpNorm F 2 (empiricalMeasure y)) G ≤ N := by
  let B := uniformEntropyIntegral G F 1 / ENNReal.ofReal ε
  have hBt : B ≠ ⊤ := ENNReal.div_ne_top hJ (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, B < youngInv (psiExp 2) (N : ℝ≥0∞) := by
    by_contra! h
    have he : (⊤ : ℝ≥0∞) ≤ B := by
      rw [← iSup_youngInv_psiExp_two_natCast]
      exact iSup_le h
    exact hBt (top_le_iff.1 he)
  refine ⟨N, fun n y hy => ?_⟩
  let Q := empiricalMeasure y
  let D := lpPackingNumber 2 Q (ENNReal.ofReal ε * eLpNorm F 2 Q) G
  have hFt : eLpNorm F 2 Q ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hmul : ENNReal.ofReal ε * youngInv (psiExp 2) (D : ℝ≥0∞) ≤
      uniformEntropyIntegral G F 1 := by
    calc ENNReal.ofReal ε * youngInv (psiExp 2) (D : ℝ≥0∞) =
        ∫⁻ _ in Ioc (0 : ℝ) ε, youngInv (psiExp 2) (D : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
          ring
      _ ≤ sampleEntropyIntegral G F y ε := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
        apply youngInv_mono
        apply ENat.toENNReal_le.2
        rw [coe_toNNReal_mul_toReal_eq hFt]
        exact lpPackingNumber_anti (mul_le_mul' (ENNReal.ofReal_le_ofReal hu.2) le_rfl)
      _ ≤ uniformEntropyIntegral G F 1 :=
        (sampleEntropyIntegral_mono G F y hε1).trans (sampleEntropyIntegral_le_uniform G F y hy 1)
  have hψ : youngInv (psiExp 2) (D : ℝ≥0∞) ≤ B := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hε).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    simpa only [mul_comm] using hmul
  by_contra hD
  have hND : (N : ℕ∞) ≤ D := (lt_of_not_ge hD).le
  have hψN : youngInv (psiExp 2) (N : ℝ≥0∞) ≤ youngInv (psiExp 2) (D : ℝ≥0∞) := by
    exact youngInv_mono _ (by simpa only [ENat.toENNReal_coe] using ENat.toENNReal_le.2 hND)
  exact (not_lt_of_ge (hψN.trans hψ)) hN

variable {I : Type*} {P : I → Measure 𝒳} [∀ i, IsProbabilityMeasure (P i)]

/-- Uniform population L2 nets in Theorem 2.8.3
(van der Vaart and Wellner (2023), p. 262), from original finite uniform
entropy and uniform square integrability. Finite separated sets transfer
by fixed-function strong laws; neither P-measurability nor a countable
approximating subclass of the original class is required in this step.
The common cardinal bound precedes the law, and nets are deterministic.
The integral is the library outside-sup strict-packing convention. -/
theorem exists_card_le_net_of_uniformEntropy_uniform
    {G : Set (𝒳 → ℝ)} (hG : G.Nonempty) (hm : ∀ f ∈ G, Measurable f)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hGF : ∀ f ∈ G, ∀ x, |f x| ≤ F x) (hSI : IsUniformlySqIntegrable P F)
    (hJ : uniformEntropyIntegral G F 1 ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧ (S : Set (𝒳 → ℝ)) ⊆ G ∧
      ∀ f ∈ G, ∃ g ∈ S, eLpNorm (f - g) 2 (P i) < ENNReal.ofReal r := by
  classical
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  let C : ℝ := √B
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hnorm : ∀ i, (eLpNorm F 2 (P i)).toReal ≤ C := by
    intro i
    rw [eLpNorm_two_eq_ofReal_sqrt (hB i).1, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hB i).2
  let ε := min (1 / 2) (r / (2 * (C + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨N, hN⟩ := exists_empirical_packing_bound hFm hJ hε hε1
  refine ⟨max N 1, fun i => ?_⟩
  have hmem : ∀ f ∈ G, MemLp f 2 (P i) := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      (eLpNorm_mono_real (hm f hf).aestronglyMeasurable (hGF f hf)).trans_lt (hB i).1.eLpNorm_lt_top
  by_cases hF : eLpNorm F 2 (P i) = 0
  · obtain ⟨f₀, hf₀⟩ := hG
    refine ⟨{f₀}, (by simp), by simpa, fun f hf => ?_⟩
    have hz : ∀ g ∈ G, eLpNorm g 2 (P i) = 0 := fun g hg =>
      le_antisymm (hF ▸ eLpNorm_mono_real (hm g hg).aestronglyMeasurable (hGF g hg)) bot_le
    have hfg : eLpNorm (f - f₀) 2 (P i) = 0 := by
      refine le_antisymm ?_ bot_le
      simpa only [hz f hf, hz f₀ hf₀, add_zero] using
        (eLpNorm_sub_le (f := f) (g := f₀) (μ := P i) one_le_two)
    exact ⟨f₀, Finset.mem_singleton_self _, hfg ▸ ENNReal.ofReal_pos.2 hr⟩
  have hpack : lpPackingNumber 2 (P i) (ENNReal.ofReal ε * eLpNorm F 2 (P i)) G ≤ N := by
    refine lpPackingNumber_le_of_forall_finset fun T hTG hsep => ?_
    obtain ⟨n, y, hy, hTy⟩ := finite_separated_transfer (P i) hFm (hB i).1 hF
      T.finite_toSet (fun f hf => hm f (hTG hf)) (fun f hf => hmem f (hTG hf)) hsep
    have hcard : (T.card : ℕ∞) ≤ lpPackingNumber 2 (empiricalMeasure y)
        (ENNReal.ofReal ε * eLpNorm F 2 (empiricalMeasure y)) G := by
      have he : (T : Set (𝒳 → ℝ)).encard ≤ lpPackingNumber 2 (empiricalMeasure y)
          (ENNReal.ofReal ε * eLpNorm F 2 (empiricalMeasure y)) G :=
        le_iSup₂_of_le (T : Set (𝒳 → ℝ)) hTG (le_iSup_of_le hTy le_rfl)
      simpa only [Set.encard_coe_eq_coe_finsetCard] using he
    exact_mod_cast hcard.trans (hN n y hy)
  obtain ⟨S, hSG, hcard, hcov⟩ := exists_finset_net_of_lpPackingNumber_le hpack
  refine ⟨S, hcard.trans (le_max_left _ _), hSG, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hcov f hf
  refine ⟨g, hg, hfg.trans_lt ?_⟩
  rw [← ENNReal.ofReal_toReal (hB i).1.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hε.le]
  apply (ENNReal.ofReal_lt_ofReal_iff hr).2
  calc ε * (eLpNorm F 2 (P i)).toReal ≤ r / (2 * (C + 1)) * C :=
      mul_le_mul (min_le_right _ _) (hnorm i) ENNReal.toReal_nonneg (by positivity)
    _ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

end EmpiricalProcess

