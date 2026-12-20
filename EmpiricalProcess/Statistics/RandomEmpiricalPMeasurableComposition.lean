/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableLocal
import EmpiricalProcess.Donsker.UniformEntropyPermanence
import EmpiricalProcess.Statistics.RandomEmpiricalFiniteEntropy

/-!
# General P-measurable composition classes

Lemma 3.13.14 (van der Vaart and Wellner (2023), p. 575) is a general composition
statement. Auxiliary measurability is imposed on the actual composed differences
and their squares under the input law. No Lipschitz assumption on the indexing
class, or transfer of P-measurability through a correlated pair, is inferred.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem lpPackingNumber_le_image_evalVec {n : ℕ} (y : Fin n → 𝒳)
    {G : Set (𝒳 → ℝ)} (hm : ∀ f ∈ G, Measurable f) (ε : ℝ≥0) :
    lpPackingNumber 2 (empiricalMeasure y) ε G ≤
      Metric.packingNumber ε (evalVec y '' G) := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  have hinj : InjOn (evalVec y) S := by
    intro f hf g hg hfg
    by_contra hne
    have h := hsep hf hg hne
    change (ε : ℝ≥0∞) < eLpNorm (f - g) 2 (empiricalMeasure y) at h
    rw [← edist_evalVec y (hm f (hS hf)) (hm g (hS hg)), hfg, edist_self] at h
    exact (not_lt_of_ge bot_le) h
  rw [← hinj.encard_image]
  refine le_iSup_of_le (evalVec y '' S) (le_iSup_of_le (image_mono hS)
    (le_iSup_of_le ?_ le_rfl))
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
  rw [edist_evalVec y (hm f (hS hf)) (hm g (hS hg))]
  exact hsep hf hg (fun he => hne (congrArg (evalVec y) he))

omit [MeasurableSpace 𝒳] in
private theorem evalVec_sub {n : ℕ} (y : Fin n → 𝒳) (f g : 𝒳 → ℝ) :
    evalVec y (f - g) = evalVec y f - evalVec y g := by
  ext i
  change (Real.sqrt n)⁻¹ * (f (y i) - g (y i)) =
    (Real.sqrt n)⁻¹ * f (y i) - (Real.sqrt n)⁻¹ * g (y i)
  ring

private theorem lpPackingNumber_pairDiff_le {G : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ G, Measurable f) {n : ℕ} (y : Fin n → 𝒳) (ε : ℝ≥0) :
    lpPackingNumber 2 (empiricalMeasure y) ε (pairDiffSet G) ≤
      lpPackingNumber 2 (empiricalMeasure y) (ε / 4 : ℝ≥0) G ^ 2 := by
  have hDm : ∀ f ∈ pairDiffSet G, Measurable f := by
    rintro f ⟨g, hg, h, hh, rfl⟩
    exact (hm g hg).sub (hm h hh)
  have him : evalVec y '' pairDiffSet G =
      image2 (fun p q : EuclideanSpace ℝ (Fin n) => p - q) (evalVec y '' G)
        (evalVec y '' G) := by
    ext v
    constructor
    · rintro ⟨f, ⟨g, hg, h, hh, rfl⟩, rfl⟩
      exact ⟨evalVec y g, ⟨g, hg, rfl⟩, evalVec y h, ⟨h, hh, rfl⟩,
        (evalVec_sub y g h).symm⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨g - h, ⟨g, hg, h, hh, rfl⟩, evalVec_sub y g h⟩
  calc lpPackingNumber 2 (empiricalMeasure y) ε (pairDiffSet G)
      ≤ Metric.packingNumber ε (evalVec y '' pairDiffSet G) :=
        lpPackingNumber_le_image_evalVec y hDm ε
    _ = _ := congrArg (Metric.packingNumber ε) him
    _ ≤ Metric.packingNumber (ε / 4) (evalVec y '' G) ^ 2 := by
      have hLip : ∀ p ∈ evalVec y '' G, ∀ q ∈ evalVec y '' G,
          ∀ p' ∈ evalVec y '' G, ∀ q' ∈ evalVec y '' G,
          edist (p - q) (p' - q') ≤ (1 : ℝ≥0) * (edist p p' + edist q q') := by
        intro p _ q _ p' _ q' _
        simp only [ENNReal.coe_one, one_mul, eDist_eq_eNorm_sub]
        have he : (p - q) - (p' - q') = (p - p') + -(q - q') := by abel
        rw [he]
        simpa only [eNorm_neg] using eNorm_add_le (p - p') (-(q - q'))
      simpa using packingNumber_image2_le (by norm_num : (0 : ℝ≥0) < 1) hLip ε
    _ ≤ lpPackingNumber 2 (empiricalMeasure y) (ε / 4 : ℝ≥0) G ^ 2 := by
      gcongr
      exact packingNumber_image_evalVec_le y hm _

private theorem sampleEntropyIntegral_pairDiff_le {G : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ G, Measurable f) {F : 𝒳 → ℝ} {n : ℕ}
    (y : Fin n → 𝒳) (δ : ℝ) :
    sampleEntropyIntegral (pairDiffSet G) F y δ ≤
      8 * sampleEntropyIntegral G F y (δ / 4) := by
  let c := (eLpNorm F 2 (empiricalMeasure y)).toReal
  let g : ℝ → ℝ≥0∞ := fun u => youngInv (psiExp 2)
    (lpPackingNumber 2 (empiricalMeasure y) ((u * c).toNNReal : ℝ≥0∞) G)
  unfold sampleEntropyIntegral
  have hpt : ∀ u : ℝ, youngInv (psiExp 2)
      (lpPackingNumber 2 (empiricalMeasure y) ((u * c).toNNReal : ℝ≥0∞)
        (pairDiffSet G)) ≤ 2 * g (u / 4) := by
    intro u
    have h := lpPackingNumber_pairDiff_le hm y (u * c).toNNReal
    have he : (((u * c).toNNReal / 4 : ℝ≥0) : ℝ≥0∞) =
        ((u / 4 * c).toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_div, ENNReal.coe_ofNat] <;> norm_num
      change ENNReal.ofReal (u * c) / 4 = ENNReal.ofReal (u / 4 * c)
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_div_of_pos (by norm_num)]
      congr 1
      ring
    rw [he] at h
    refine (youngInv_mono _ (ENat.toENNReal_le.2 h)).trans ?_
    have hp := youngInv_psiExp_two_mul_le
      (lpPackingNumber 2 (empiricalMeasure y) ((u / 4 * c).toNNReal : ℝ≥0∞) G)
      (lpPackingNumber 2 (empiricalMeasure y) ((u / 4 * c).toNNReal : ℝ≥0∞) G)
    simpa only [g, pow_two, ENat.toENNReal_mul, two_mul] using hp
  calc (∫⁻ u in Ioc 0 δ, _) ≤ ∫⁻ u in Ioc 0 δ, 2 * g (u / 4) :=
        lintegral_mono hpt
    _ = 2 * ∫⁻ u in Ioc 0 δ, g (u / 4) :=
      lintegral_const_mul' _ _ (by norm_num)
    _ = 8 * ∫⁻ u in Ioc 0 (δ / 4), g u := by
      rw [show δ = 4 * (δ / 4) by ring, setLIntegral_Ioc_mul_left (by norm_num : (0 : ℝ) < 4)]
      simp only [ENNReal.ofReal_ofNat, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      ring

private theorem uniformEntropyIntegral_pairDiff_le {G : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ G, Measurable f) (F : 𝒳 → ℝ) (δ : ℝ) :
    uniformEntropyIntegral (pairDiffSet G) F δ ≤
      8 * uniformEntropyIntegral G F (δ / 4) := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  exact (sampleEntropyIntegral_pairDiff_le hm y δ).trans
    (mul_le_mul_right (sampleEntropyIntegral_le_uniform G F y hy (δ / 4)) 8)

/-- Lemma 3.13.14 (van der Vaart and Wellner (2023), p. 575), for general measurable
maps and arbitrary indexing classes. The actual composed differences and their
squared image are explicitly P-measurable under the input law. No Lipschitz
condition is imposed on the indexing functions. Uniform population L2 nullity,
the envelope Lindeberg condition, and finite fixed-class entropy at one suffice.
Entropy uses the library's strict packing convention with an outside supremum;
the comparison with the book's covering integral is not asserted here. -/
theorem tendsto_measure_sup_empProc_comp_of_pMeasurable_uniformEntropy
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (𝒴 → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : 𝒴 → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : uniformEntropyIntegral Φ env 1 ≠ ⊤) {g₀ : 𝒳 → 𝒴} {g : ℕ → 𝒳 → 𝒴}
    (hg₀ : Measurable g₀) (hg : ∀ n, Measurable (g n))
    (hD : ∀ n, IsPMeasurableClass P ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ))
    (hSq : ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ)))
    (h₀2 : eLpNorm (env ∘ g₀) 2 P ≠ ⊤) {C : ℝ}
    (hg2 : ∀ n, eLpNorm (env ∘ g n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (g n z)}.indicator
        (fun z => ENNReal.ofReal (env (g n z) ^ 2)) z ∂P) atTop (𝓝 0))
    (hL2 : Tendsto (fun n => ⨆ φ ∈ Φ, eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P)
      atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc P (φ ∘ g n - φ ∘ g₀) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  let A : ℕ → Set (𝒳 → ℝ) := fun n => (fun φ => φ ∘ g n) '' Φ
  let B : Set (𝒳 → ℝ) := (fun φ => φ ∘ g₀) '' Φ
  let G : ℕ → Set (𝒳 → ℝ) := fun n => A n ∪ B
  let D : ℕ → Set (𝒳 → ℝ) := fun n => (fun φ => φ ∘ g n - φ ∘ g₀) '' Φ
  let E : ℕ → 𝒳 → ℝ := fun n => env ∘ g n + env ∘ g₀
  have hAm : ∀ n, ∀ f ∈ A n, Measurable f := by
    rintro n _ ⟨φ, hφ, rfl⟩
    exact (hΦm φ hφ).comp (hg n)
  have hBm : ∀ f ∈ B, Measurable f := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact (hΦm φ hφ).comp hg₀
  have hAF : ∀ n, ∀ f ∈ A n, ∀ z, |f z| ≤ (env ∘ g n) z := by
    rintro n _ ⟨φ, hφ, rfl⟩ z
    exact hΦenv φ hφ _
  have hBF : ∀ f ∈ B, ∀ z, |f z| ≤ (env ∘ g₀) z := by
    rintro _ ⟨φ, hφ, rfl⟩ z
    exact hΦenv φ hφ _
  have hGm : ∀ n, ∀ f ∈ G n, Measurable f :=
    fun n f hf => hf.elim (hAm n f) (hBm f)
  have hDE : ∀ n, ∀ f ∈ D n, ∀ z, |f z| ≤ E n z := by
    rintro n _ ⟨φ, hφ, rfl⟩ z
    exact (abs_sub _ _).trans (add_le_add (hΦenv φ hφ _) (hΦenv φ hφ _))
  have hDP : ∀ n, D n ⊆ pairDiffSet (G n) := by
    rintro n _ ⟨φ, hφ, rfl⟩
    exact ⟨φ ∘ g n, Or.inl ⟨φ, hφ, rfl⟩, φ ∘ g₀, Or.inr ⟨φ, hφ, rfl⟩, rfl⟩
  let c₀ := (eLpNorm (env ∘ g₀) 2 P).toReal
  have hE2 : ∀ n, eLpNorm (E n) 2 P ≤ ENNReal.ofReal (max C 0 + c₀) := by
    intro n
    calc eLpNorm (E n) 2 P ≤ eLpNorm (env ∘ g n) 2 P + eLpNorm (env ∘ g₀) 2 P :=
        eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal (max C 0) + ENNReal.ofReal c₀ := by
        gcongr
        · exact (hg2 n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        · rw [ENNReal.ofReal_toReal h₀2]
      _ = _ := (ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg).symm
  have hELind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < E n z}.indicator
        (fun z => ENNReal.ofReal (E n z ^ 2)) z ∂P) atTop (𝓝 0) := by
    intro ε hε
    have h02 : ∫⁻ z, ENNReal.ofReal ((env ∘ g₀) z ^ 2) ∂P ≠ ⊤ := by
      rw [← eLpNorm_two_sq_eq_lintegral (henv.comp hg₀).aestronglyMeasurable]
      exact ENNReal.pow_ne_top h₀2
    exact tendsto_lindeberg_add (G := fun n => env ∘ g n) (H := fun _ => env ∘ g₀)
      (fun n => henv.comp (hg n)) (fun _ => henv.comp hg₀) (fun n z => henv0 _)
      (fun _ z => henv0 _) hLind
      (fun ε' hε' => tendsto_lintegral_indicator_sq (henv.comp hg₀) h02 hε') hε
  have hJ0 := tendsto_uniformEntropyIntegral_zero_of_ne_top henv hJ
  have hJD : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (D n) (E n) (δ n)) atTop (𝓝 0) := by
    intro δ hδ hlim
    have hlim4 : Tendsto (fun n => δ n / 4) atTop (𝓝 0) := by
      simpa using hlim.div_const 4
    have hΦJ := hJ0.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim4, Eventually.of_forall fun n => div_pos (hδ n) (show (0 : ℝ) < 4 by norm_num)⟩)
    have hδR : Tendsto (fun n => ENNReal.ofReal (δ n / 4)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hlim4
    have hψ := youngInv_psiExp_two_one_ne_top
    have hsum := (hΦJ.add hΦJ).add (ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.Tendsto.mul_const hδR (Or.inr hψ)) (Or.inr ENNReal.ofNat_ne_top))
    simp only [Function.comp_apply, zero_mul, mul_zero, add_zero] at hsum
    have htotal := ENNReal.Tendsto.const_mul (a := 8) hsum (Or.inr ENNReal.ofNat_ne_top)
    simp only [mul_zero] at htotal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal
      (fun _ => bot_le) fun n => ?_
    refine ((uniformEntropyIntegral_mono_set (hDP n) _ _).trans
      (uniformEntropyIntegral_pairDiff_le (hGm n) (E n) (δ n))).trans ?_
    apply mul_le_mul_right
    refine (uniformEntropyIntegral_union_le (henv.comp (hg n)) (henv.comp hg₀)
      (fun _ => henv0 _) (fun _ => henv0 _) (hAm n) hBm (hAF n) hBF (δ n / 4)).trans ?_
    gcongr
    · exact uniformEntropyIntegral_comp_le hΦm henv (hg n) _
    · exact uniformEntropyIntegral_comp_le hΦm henv hg₀ _
  have hB : Tendsto (fun n => ⨆ f ∈ D n, eLpNorm f 2 P) atTop (𝓝 0) := by
    simpa only [D, iSup_image] using hL2
  have h := tendsto_measure_sup_empProc_of_pMeasurable_uniformEntropy P μ hX hind hlaw
    (D := D) (G := D) (F := E) (fun _ => subset_rfl) hD (fun n => (hD n).1) hSq
    (fun n => (henv.comp (hg n)).add (henv.comp hg₀))
    (fun n z => add_nonneg (henv0 _) (henv0 _)) hDE hE2 hELind hJD hB hx
  simpa only [D, mem_image, exists_exists_and_eq_and] using h

end EmpiricalProcess
