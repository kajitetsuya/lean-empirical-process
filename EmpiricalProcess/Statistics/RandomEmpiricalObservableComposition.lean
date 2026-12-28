/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalUniform
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableComposition
import EmpiricalProcess.Statistics.CoveringUniformEntropy

/-!
# Observable composition and eventual original-envelope bounds

van der Vaart and Wellner (2023), standing scalar measurability and Lindeberg
convention pp.569--570, Theorem 3.13.9(i), p.572 and Lemma 3.13.14, p.575.
The original scalar criteria and envelope compositions are measurable; raw
value maps need not be. Finite empirical transport keeps native packing and
outside-supremum normalization. An all-n observable consumer is followed by
finite-prefix restoration with only an eventual ORIGINAL envelope-L2 bound.
Source covering and REAL squared-risk wrappers retain their conventions;
square integrability and bounded real suprema are derived on the actual tail.
-/

namespace EmpiricalProcess.ObservableComposition

open MeasureTheory Set
open RandomEmpirical
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The empirical L2 identity needs measurability only of the scalar function
and its actual composition. The formula holds for every finite row, including
the literal zero empirical measure at n0. No measurable raw map or population
pushforward law is asserted. Observable-input refinement of van der Vaart and
Wellner (2023), Lemma 3.13.14, proof on p.575. -/
theorem eLpNorm_comp_empiricalMeasure {h : Y → ℝ} (hh : Measurable h) {g : X → Y}
    (hhg : Measurable (h ∘ g)) {n : ℕ} (x : Fin n → X) :
    eLpNorm (h ∘ g) 2 (empiricalMeasure x) =
      eLpNorm h 2 (empiricalMeasure (g ∘ x)) := by
  rw [eLpNorm_empiricalMeasure_eq x hhg, eLpNorm_empiricalMeasure_eq (g ∘ x) hh]
  rfl

/-- Scalar observability of every admitted criterion transports the native
finite-row packing numbers. The original value-space class stays unchanged;
neither raw-map measurability nor an external-covering equality is inferred.
Empty classes and every extended separation radius are allowed. Observable
form of the composition step in van der Vaart and Wellner (2023), p.575. -/
theorem lpPackingNumber_comp_le {Phi : Set (Y → ℝ)}
    (hPhi : ∀ h ∈ Phi, Measurable h) {g : X → Y}
    (hObs : ∀ h ∈ Phi, Measurable (h ∘ g)) {n : ℕ} (x : Fin n → X) (eps : ℝ≥0∞) :
    lpPackingNumber 2 (empiricalMeasure x) eps ((fun h ↦ h ∘ g) '' Phi) ≤
      lpPackingNumber 2 (empiricalMeasure (g ∘ x)) eps Phi := by
  set c : (Y → ℝ) → X → ℝ := fun h ↦ h ∘ g
  set psi := Function.invFunOn c Phi
  have hpsi : ∀ f ∈ c '' Phi, psi f ∈ Phi ∧ c (psi f) = f := fun f hf ↦
    ⟨Function.invFunOn_mem hf, Function.invFunOn_eq hf⟩
  refine lpPackingNumber_le_of_mapsTo psi (fun f hf ↦ (hpsi f hf).1)
    fun f hf f' hf' hsep ↦ ?_
  have hd : f - f' = (psi f - psi f') ∘ g := by
    conv_lhs => rw [← (hpsi f hf).2, ← (hpsi f' hf').2]
    rfl
  have hcomp : Measurable ((psi f - psi f') ∘ g) := by
    change Measurable (fun z ↦ psi f (g z) - psi f' (g z))
    exact (hObs _ (hpsi f hf).1).sub (hObs _ (hpsi f' hf').1)
  rw [hd, eLpNorm_comp_empiricalMeasure
    ((hPhi _ (hpsi f hf).1).sub (hPhi _ (hpsi f' hf').1)) hcomp x] at hsep
  exact hsep

/-- The observable criterion and envelope compositions suffice for the native
outside-supremum entropy comparison on the ORIGINAL measurable value space.
Its exact empirical normalizer is transported, without requiring a measurable
raw map, changing sigma-fields, or exchanging a supremum and an integral.
The defining empty/zero-normalizer conventions remain unchanged. Observable
refinement of van der Vaart and Wellner (2023), Lemma 3.13.14, p.575. -/
theorem uniformEntropyIntegral_comp_le {Phi : Set (Y → ℝ)}
    (hPhi : ∀ h ∈ Phi, Measurable h) {g : X → Y}
    (hObs : ∀ h ∈ Phi, Measurable (h ∘ g)) {env : Y → ℝ} (henv : Measurable env)
    (henvObs : Measurable (env ∘ g)) (delta : ℝ) :
    uniformEntropyIntegral ((fun h ↦ h ∘ g) '' Phi) (env ∘ g) delta ≤
      uniformEntropyIntegral Phi env delta := by
  refine iSup_le fun n ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
  have he := eLpNorm_comp_empiricalMeasure henv henvObs x
  rw [he] at hx
  refine le_trans ?_ (sampleEntropyIntegral_le_uniform Phi env (g ∘ x) hx delta)
  unfold sampleEntropyIntegral
  rw [he]
  exact lintegral_mono fun u ↦ youngInv_mono _ (ENat.toENNReal_le.2
    (lpPackingNumber_comp_le hPhi hObs x _))

end EmpiricalProcess.ObservableComposition

namespace EmpiricalProcess.ObservableComposition

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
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

/-- Actual scalar and envelope observability suffice for general composition
with native finite entropy. The all-n envelope bound is a supporting form;
original data, class, population centering and absolute outer event are retained.
No raw-map measurability, desired modulus or replacement law is supplied.
The actual difference and squared-image P-measurability convention is explicit.
Observable refinement of van der Vaart and Wellner (2023), Lemma 3.13.14,
p.575, with standing scalar measurability and Lindeberg convention pp.569--570. -/
theorem tendsto_measure_sup_empProc_comp_alln
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (𝒴 → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : 𝒴 → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : uniformEntropyIntegral Φ env 1 ≠ ⊤) {g₀ : 𝒳 → 𝒴} {g : ℕ → 𝒳 → 𝒴}
    (hg₀ : ∀ φ ∈ Φ, Measurable (φ ∘ g₀))
    (hg : ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ g n))
    (he₀ : Measurable (env ∘ g₀)) (he : ∀ n, Measurable (env ∘ g n))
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
    exact hg n φ hφ
  have hBm : ∀ f ∈ B, Measurable f := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact hg₀ φ hφ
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
      rw [← eLpNorm_two_sq_eq_lintegral (he₀).aestronglyMeasurable]
      exact ENNReal.pow_ne_top h₀2
    exact tendsto_lindeberg_add (G := fun n => env ∘ g n) (H := fun _ => env ∘ g₀)
      (fun n => he n) (fun _ => he₀) (fun n z => henv0 _)
      (fun _ z => henv0 _) hLind
      (fun ε' hε' => tendsto_lintegral_indicator_sq (he₀) h02 hε') hε
  have hJ0 := tendsto_uniformEntropyIntegral_zero_of_ne_top henv hJ
  have hJD : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (D n) (E n) (δ n)) atTop (𝓝 0) := by
    intro δ hδ hlim
    have hlim4 : Tendsto (fun n => δ n / 4) atTop (𝓝 0) := by
      simpa using hlim.div_const 4
    have hΦJ := hJ0.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim4, Eventually.of_forall fun n => div_pos (hδ n) (show 0 < (4 : ℝ) by norm_num)⟩)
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
    refine (uniformEntropyIntegral_union_le (he n) (he₀)
      (fun _ => henv0 _) (fun _ => henv0 _) (hAm n) hBm (hAF n) hBF (δ n / 4)).trans ?_
    gcongr
    · exact uniformEntropyIntegral_comp_le hΦm (hg n) henv (he n) _
    · exact uniformEntropyIntegral_comp_le hΦm hg₀ henv he₀ _
  have hB : Tendsto (fun n => ⨆ f ∈ D n, eLpNorm f 2 P) atTop (𝓝 0) := by
    simpa only [D, iSup_image] using hL2
  have h := tendsto_measure_sup_empProc_of_pMeasurable_uniformEntropy P μ hX hind hlaw
    (D := D) (G := D) (F := E) (fun _ => subset_rfl) hD (fun n => (hD n).1) hSq
    (fun n => (he n).add (he₀))
    (fun n z => add_nonneg (henv0 _) (henv0 _)) hDE hE2 hELind hJD hB hx
  simpa only [D, mem_image, exists_exists_and_eq_and] using h


end EmpiricalProcess.ObservableComposition

namespace EmpiricalProcess.ObservableComposition

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem isPMeasurableClass_of_all_zero (P : Measure 𝒳) (S : Set (𝒳 → ℝ))
    (hS : ∀ f ∈ S, f = 0) : IsPMeasurableClass P S := by
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [hS f hf]
    exact measurable_zero
  · intro n e
    have heq : (fun x : Fin n → 𝒳 ↦ ⨆ f ∈ S, ‖∑ i, e i * f (x i)‖ₑ) =
        fun _ ↦ (0 : ℝ≥0∞) := by
      funext x
      apply le_antisymm
      · refine iSup₂_le fun f hf ↦ ?_
        rw [hS f hf]
        simp
      · exact zero_le
    rw [heq]
    exact measurable_const.aemeasurable

/-- Only an EVENTUAL bound is imposed on the ORIGINAL envelope norms. Finitely
many proof-only input maps are replaced by the baseline; their zero/squared-zero
classes are checked directly, also when the original class is empty. The
ORIGINAL absolute centered outer events agree pointwise on the tail.
Observable source form of van der Vaart and Wellner (2023), Lemma 3.13.14,
p.575, using the Lindeberg convention of p.570. No raw-map measurability or
finite early original moments are inferred. -/
theorem tendsto_measure_sup_empProc_comp_eventually
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (𝒴 → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : 𝒴 → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : uniformEntropyIntegral Φ env 1 ≠ ⊤) {g₀ : 𝒳 → 𝒴} {g : ℕ → 𝒳 → 𝒴}
    (hg₀ : ∀ φ ∈ Φ, Measurable (φ ∘ g₀))
    (hg : ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ g n))
    (he₀ : Measurable (env ∘ g₀)) (he : ∀ n, Measurable (env ∘ g n))
    (hD : ∀ n, IsPMeasurableClass P ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ))
    (hSq : ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ)))
    (h₀2 : eLpNorm (env ∘ g₀) 2 P ≠ ⊤)
    (hg2 : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      eLpNorm (env ∘ g n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (g n z)}.indicator
        (fun z => ENNReal.ofReal (env (g n z) ^ 2)) z ∂P) atTop (𝓝 0))
    (hL2 : Tendsto (fun n => ⨆ φ ∈ Φ, eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P)
      atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc P (φ ∘ g n - φ ∘ g₀) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let gm : ℕ → 𝒳 → 𝒴 := fun n ↦ if n < N then g₀ else g n
  have htail : ∀ᶠ n : ℕ in atTop, gm n = g n :=
    (eventually_ge_atTop N).mono fun n hn ↦ by simp only [gm, ite_eq_right (not_lt.mpr hn)]
  have hgm : ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ gm n) := by
    intro n φ hφ
    by_cases hn : n < N
    · simpa only [gm, ite_eq_left hn] using hg₀ φ hφ
    · simpa only [gm, ite_eq_right hn] using hg n φ hφ
  have hem : ∀ n, Measurable (env ∘ gm n) := by
    intro n
    by_cases hn : n < N
    · simpa only [gm, ite_eq_left hn] using he₀
    · simpa only [gm, ite_eq_right hn] using he n
  have hDm : ∀ n, IsPMeasurableClass P ((fun φ ↦ φ ∘ gm n - φ ∘ g₀) '' Φ) := by
    intro n
    by_cases hn : n < N
    · apply isPMeasurableClass_of_all_zero P
      rintro _ ⟨φ, _hφ, rfl⟩
      simp only [gm, ite_eq_left hn, sub_self]
    · simpa only [gm, ite_eq_right hn] using hD n
  have hSqm : ∀ n, IsPMeasurableClass P
      ((fun f z ↦ f z ^ 2) '' ((fun φ ↦ φ ∘ gm n - φ ∘ g₀) '' Φ)) := by
    intro n
    by_cases hn : n < N
    · apply isPMeasurableClass_of_all_zero P
      rintro _ ⟨f, ⟨φ, _hφ, rfl⟩, rfl⟩
      funext z
      simp [gm, hn]
    · simpa only [gm, ite_eq_right hn] using hSq n
  let c₀ : ℝ := (eLpNorm (env ∘ g₀) 2 P).toReal
  let C' : ℝ := max (max C 0) c₀
  have hbound : ∀ n, eLpNorm (env ∘ gm n) 2 P ≤ ENNReal.ofReal C' := by
    intro n
    by_cases hn : n < N
    · simp only [gm, ite_eq_left hn]
      calc eLpNorm (env ∘ g₀) 2 P = ENNReal.ofReal c₀ :=
            (ENNReal.ofReal_toReal h₀2).symm
        _ ≤ ENNReal.ofReal C' := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · have hb := hN n (not_lt.mp hn)
      have hCC : C ≤ C' := (le_max_left C 0).trans (le_max_left _ _)
      simpa only [gm, ite_eq_right hn] using
        hb.trans (ENNReal.ofReal_le_ofReal hCC)
  have hLm : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ ∫⁻ z,
      {z | ε * Real.sqrt n < env (gm n z)}.indicator
        (fun z ↦ ENNReal.ofReal (env (gm n z) ^ 2)) z ∂P) atTop (𝓝 0) := by
    intro ε hε
    apply (hLind ε hε).congr'
    filter_upwards [htail] with n hn
    rw [hn]
  have hL2m : Tendsto (fun n ↦ ⨆ φ ∈ Φ, eLpNorm (φ ∘ gm n - φ ∘ g₀) 2 P)
      atTop (𝓝 0) := by
    apply hL2.congr'
    filter_upwards [htail] with n hn
    rw [hn]
  have h := tendsto_measure_sup_empProc_comp_alln P μ hX hind hlaw hΦm henv henv0
    hΦenv hJ hg₀ hgm he₀ hem hDm hSqm h₀2 hbound hLm hL2m hx
  apply h.congr'
  filter_upwards [htail] with n hn
  rw [hn]

end EmpiricalProcess.ObservableComposition

namespace EmpiricalProcess.ObservableComposition

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private theorem square_integral_of_eLpNorm_bound
    (P : Measure 𝒳) {f : 𝒳 → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hb : eLpNorm f 2 P ≤ ENNReal.ofReal B) :
    Integrable (fun x ↦ f x ^ 2) P ∧
      eLpNorm f 2 P ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂P) ∧
      (∫ x, f x ^ 2 ∂P) ≤ B ^ 2 := by
  have hm : MemLp f 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)
  have hi : Integrable (fun x ↦ f x ^ 2) P :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hm
  have heq : eLpNorm f 2 P ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂P) := by
    rw [eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ sq_nonneg _)).symm
  refine ⟨hi, heq, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).1
  rw [← heq, ENNReal.ofReal_pow hB]
  exact pow_le_pow_left hb 2

omit [MeasurableSpace 𝒴] in
private theorem norm_iSup_tendsto_of_real_risk
    (P : Measure 𝒳) {Phi : Set (𝒴 → ℝ)}
    {g₀ : 𝒳 → 𝒴} {g : ℕ → 𝒳 → 𝒴}
    (h₀ : ∀ φ ∈ Phi, Measurable (φ ∘ g₀))
    (hg : ∀ n, ∀ φ ∈ Phi, Measurable (φ ∘ g n))
    {env : 𝒴 → ℝ} (hdom : ∀ φ ∈ Phi, ∀ u, |φ u| ≤ env u)
    (h₀2 : eLpNorm (env ∘ g₀) 2 P ≠ ⊤)
    (hg2 : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      eLpNorm (env ∘ g n) 2 P ≤ ENNReal.ofReal C)
    (hrisk : Tendsto (fun n ↦ ⨆ φ : Phi,
      ∫ x, (φ.1 (g n x) - φ.1 (g₀ x)) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ φ ∈ Phi, eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P)
      atTop (𝓝 0) := by
  by_cases hPhi : Phi.Nonempty
  · let : Nonempty Phi := hPhi.to_subtype
    obtain ⟨C, hC⟩ := hg2
    let c₀ : ℝ := (eLpNorm (env ∘ g₀) 2 P).toReal
    let B : ℝ := max C 0 + c₀
    have hB : 0 ≤ B := add_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
    have htail : ∀ᶠ n : ℕ in atTop, ∀ φ ∈ Phi,
        eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P ≤ ENNReal.ofReal B := by
      filter_upwards [hC] with n hn φ hφ
      have hleft : eLpNorm (φ ∘ g n) 2 P ≤ eLpNorm (env ∘ g n) 2 P :=
        eLpNorm_mono_real (hg n φ hφ).aestronglyMeasurable fun x ↦ by
          simpa only [Function.comp_def, Real.norm_eq_abs] using hdom φ hφ (g n x)
      have hright : eLpNorm (φ ∘ g₀) 2 P ≤ eLpNorm (env ∘ g₀) 2 P :=
        eLpNorm_mono_real (h₀ φ hφ).aestronglyMeasurable fun x ↦ by
          simpa only [Function.comp_def, Real.norm_eq_abs] using hdom φ hφ (g₀ x)
      calc eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P
          ≤ eLpNorm (φ ∘ g n) 2 P + eLpNorm (φ ∘ g₀) 2 P :=
            eLpNorm_sub_le one_le_two
        _ ≤ eLpNorm (env ∘ g n) 2 P + eLpNorm (env ∘ g₀) 2 P := add_le_add hleft hright
        _ ≤ ENNReal.ofReal (max C 0) + ENNReal.ofReal c₀ := by
          apply add_le_add
          · exact hn.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          · exact le_of_eq (ENNReal.ofReal_toReal h₀2).symm
        _ = ENNReal.ofReal B :=
          (ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg).symm
    have hfacts : ∀ᶠ n : ℕ in atTop,
        BddAbove (range fun φ : Phi ↦ ∫ x, (φ.1 (g n x) - φ.1 (g₀ x)) ^ 2 ∂P) ∧
        ∀ φ ∈ Phi, Integrable (fun x ↦ (φ (g n x) - φ (g₀ x)) ^ 2) P ∧
          eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P ^ 2 =
            ENNReal.ofReal (∫ x, (φ (g n x) - φ (g₀ x)) ^ 2 ∂P) := by
      filter_upwards [htail] with n hn
      have hlocal (φ : 𝒴 → ℝ) (hφ : φ ∈ Phi) :=
        square_integral_of_eLpNorm_bound P ((hg n φ hφ).sub (h₀ φ hφ)) hB (hn φ hφ)
      refine ⟨⟨B ^ 2, ?_⟩, fun φ hφ ↦ ⟨(hlocal φ hφ).1, (hlocal φ hφ).2.1⟩⟩
      rintro r ⟨φ, rfl⟩
      exact (hlocal φ.1 φ.2).2.2
    rw [ENNReal.tendsto_nhds_zero]
    intro eps heps
    by_cases hepsTop : eps = ⊤
    · subst eps
      exact Eventually.of_forall fun _ ↦ le_top
    let delta : ℝ := eps.toReal / 2
    have hdelta : 0 < delta := half_pos (ENNReal.toReal_pos heps.ne' hepsTop)
    have hsmall : ∀ᶠ n : ℕ in atTop,
        (⨆ φ : Phi, ∫ x, (φ.1 (g n x) - φ.1 (g₀ x)) ^ 2 ∂P) < delta ^ 2 :=
      hrisk.eventually (Iio_mem_nhds (sq_pos_of_pos hdelta))
    have hleps : ENNReal.ofReal delta ≤ eps := by
      calc ENNReal.ofReal delta ≤ ENNReal.ofReal eps.toReal :=
            ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = eps := ENNReal.ofReal_toReal hepsTop
    filter_upwards [hfacts, hsmall] with n hn hsn
    refine iSup₂_le fun φ hφ ↦ ?_
    have hmean : (∫ x, (φ (g n x) - φ (g₀ x)) ^ 2 ∂P) < delta ^ 2 :=
      (le_ciSup hn.1 (⟨φ, hφ⟩ : Phi)).trans_lt hsn
    have hsquare : eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P ^ 2 <
        (ENNReal.ofReal delta) ^ 2 := by
      rw [(hn.2 φ hφ).2, ← ENNReal.ofReal_pow hdelta.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hdelta)).2 hmean
    have hnorm : eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P < ENNReal.ofReal delta := by
      by_contra hnot
      have hpow := pow_le_pow_left (not_lt.mp hnot) 2
      exact (not_lt_of_ge hpow) hsquare
    exact hnorm.le.trans hleps
  · have hempty : Phi = ∅ := not_nonempty_iff_eq_empty.mp hPhi
    simp [hempty]

end EmpiricalProcess.ObservableComposition

namespace EmpiricalProcess.ObservableComposition

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Finite source outside-sup open-covering entropy supplies native entropy
with its actual normalization/constants; no equality of entropy conventions is
asserted. Raw maps may be nonmeasurable and the ORIGINAL envelope bound is only
eventual. Observable source refinement of van der Vaart and Wellner (2023),
Lemma 3.13.14, p.575, and entropy convention p.330. -/
theorem tendsto_measure_sup_empProc_comp_covering
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (𝒴 → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : 𝒴 → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : finitelyDiscreteCoveringEntropyIntegral Φ hΦm env henv 1 ≠ ⊤)
    {g₀ : 𝒳 → 𝒴} {g : ℕ → 𝒳 → 𝒴}
    (hg₀ : ∀ φ ∈ Φ, Measurable (φ ∘ g₀))
    (hg : ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ g n))
    (he₀ : Measurable (env ∘ g₀)) (he : ∀ n, Measurable (env ∘ g n))
    (hD : ∀ n, IsPMeasurableClass P ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ))
    (hSq : ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ)))
    (h₀2 : eLpNorm (env ∘ g₀) 2 P ≠ ⊤)
    (hg2 : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      eLpNorm (env ∘ g n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (g n z)}.indicator
        (fun z => ENNReal.ofReal (env (g n z) ^ 2)) z ∂P) atTop (𝓝 0))
    (hL2 : Tendsto (fun n => ⨆ φ ∈ Φ, eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P)
      atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc P (φ ∘ g n - φ ∘ g₀) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  exact tendsto_measure_sup_empProc_comp_eventually P μ hX hind hlaw hΦm henv henv0 hΦenv
    (uniformEntropyIntegral_ne_top_of_covering Φ hΦm henv hJ)
    hg₀ hg he₀ he hD hSq h₀2 hg2 hLind hL2 hx

/-- The printed REAL squared-risk input gives norm nullity only AFTER deriving
eventual square integrability and a bounded real-risk supremum from the envelope
bounds. Early Bochner defaults are not used as L2 estimates. The ORIGINAL event,
class and observations are retained. Source form of van der Vaart and Wellner
(2023), Lemma 3.13.14, p.575, with the Lindeberg convention of p.570. -/
theorem tendsto_measure_sup_empProc_comp_of_risk
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (𝒴 → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : 𝒴 → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : finitelyDiscreteCoveringEntropyIntegral Φ hΦm env henv 1 ≠ ⊤)
    {g₀ : 𝒳 → 𝒴} {g : ℕ → 𝒳 → 𝒴}
    (hg₀ : ∀ φ ∈ Φ, Measurable (φ ∘ g₀))
    (hg : ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ g n))
    (he₀ : Measurable (env ∘ g₀)) (he : ∀ n, Measurable (env ∘ g n))
    (hD : ∀ n, IsPMeasurableClass P ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ))
    (hSq : ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ)))
    (h₀2 : eLpNorm (env ∘ g₀) 2 P ≠ ⊤)
    (hg2 : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      eLpNorm (env ∘ g n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (g n z)}.indicator
        (fun z => ENNReal.ofReal (env (g n z) ^ 2)) z ∂P) atTop (𝓝 0))
    (hRisk : Tendsto (fun n ↦ ⨆ φ : Φ,
      ∫ z, (φ.1 (g n z) - φ.1 (g₀ z)) ^ 2 ∂P) atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc P (φ ∘ g n - φ ∘ g₀) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  have hNorm := norm_iSup_tendsto_of_real_risk P hg₀ hg hΦenv h₀2 hg2 hRisk
  exact tendsto_measure_sup_empProc_comp_covering P μ hX hind hlaw hΦm henv henv0 hΦenv
    hJ hg₀ hg he₀ he hD hSq h₀2 hg2 hLind hNorm hx


omit [MeasurableSpace 𝒳] in
/-- The literal fixed-input path in van der Vaart and Wellner (2023),
Lemma 3.13.14, p.575. No raw data-map measurability is built into this definition. -/
noncomputable def perturbedPath {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (eta0 h0 : 𝒳 → V) (n : ℕ) : 𝒳 → V :=
  fun z ↦ eta0 z + (Real.sqrt n)⁻¹ • h0 z

omit [MeasurableSpace 𝒳] in
/-- The fixed source path is exactly its baseline at n0 by the inverse-zero
convention, without asserting a probability empirical law at that index.
Endpoint convention for van der Vaart and Wellner (2023), Lemma 3.13.14, p.575. -/
theorem perturbedPath_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (eta0 h0 : 𝒳 → V) : perturbedPath eta0 h0 0 = eta0 := by
  funext z
  simp [perturbedPath]

/-- The actual fixed path of printed Lemma 3.13.14 gives condition(i) on the
SAME iid observations, from observable criteria/envelope, suitable difference
and square classes, source entropy/Lindeberg/REAL risk and only an eventual
original bound. No nuisance weak law or desired replacement limit is supplied.
van der Vaart and Wellner (2023), Theorem 3.13.9(i), p.572 and Lemma 3.13.14,
p.575. The value-space generalization to a real normed space is explicit. -/
theorem tendsto_measure_sup_empProc_comp_perturbedPath
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (V → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : V → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : finitelyDiscreteCoveringEntropyIntegral Φ hΦm env henv 1 ≠ ⊤) (eta0 h0 : 𝒳 → V)
    (heta0 : ∀ φ ∈ Φ, Measurable (φ ∘ eta0))
    (hg : ∀ n, ∀ φ ∈ Φ, Measurable (φ ∘ perturbedPath eta0 h0 n))
    (he₀ : Measurable (env ∘ eta0)) (he : ∀ n, Measurable (env ∘ perturbedPath eta0 h0 n))
    (hD : ∀ n, IsPMeasurableClass P ((fun φ => φ ∘ perturbedPath eta0 h0 n - φ ∘ eta0) '' Φ))
    (hSq : ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ perturbedPath eta0 h0 n - φ ∘ eta0) '' Φ)))
    (h₀2 : eLpNorm (env ∘ eta0) 2 P ≠ ⊤)
    (hg2 : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      eLpNorm (env ∘ perturbedPath eta0 h0 n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (perturbedPath eta0 h0 n z)}.indicator
        (fun z => ENNReal.ofReal (env (perturbedPath eta0 h0 n z) ^ 2)) z ∂P) atTop (𝓝 0))
    (hRisk : Tendsto (fun n ↦ ⨆ φ : Φ,
      ∫ z, (φ.1 (perturbedPath eta0 h0 n z) - φ.1 (eta0 z)) ^ 2 ∂P) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc P (φ ∘ perturbedPath eta0 h0 n - φ ∘ eta0) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0) := by
  exact tendsto_measure_sup_empProc_comp_of_risk P μ hX hind hlaw hΦm henv henv0 hΦenv
    hJ heta0 hg he₀ he hD hSq h₀2 hg2 hLind hRisk hx

end EmpiricalProcess.ObservableComposition
