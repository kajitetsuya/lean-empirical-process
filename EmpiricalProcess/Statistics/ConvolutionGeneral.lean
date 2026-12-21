/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionCoordinates
import EmpiricalProcess.Statistics.AndersonRisk

/-!
# The convolution theorem for nonseparable `B` and non-measurable estimators

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.2 (convolution theorem, p. 561), in the
book's generality: `H` any real inner product space, `B` any real normed space with its Borel
σ-field, and estimators `Tₙ` that need not be measurable. The set-up and the `Prop`
`ConvolutionTheoremStatement` are those of `EmpiricalProcess.Statistics.Convolution`.

## Main results

* `convolutionTheoremStatement`: **Theorem 3.12.2** exactly as stated
  (`ConvolutionTheoremStatement H B 𝒳`).
* `convolutionConclusion_of_regularEstimator`: the same, for given experiments, parameters and
  estimators.
* `liminf_risk_ge_of_regular_general`, `liminf_risk_ge_of_regular_outer_general`: the display on
  p. 563 (`liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)` for regular `Tₙ` and subconvex `ℓ`, inner
  and outer risks) with no remaining hypothesis.
* Auxiliary: `convolutionConclusion_map_of_approx` (the separable measurable theorem transported
  through a continuous linear `Ψ : B → E` along measurable approximations of `Ψ(rₙ(Tₙ − κₙ(0)))`),
  `ae_mem_of_add_mem_of_indepFun` (a symmetric factor of a law concentrated on `A` concentrates on
  `½(A − A)`), `exists_measurable_leftInvOn` (a Borel left inverse of a continuous map, injective
  on a σ-compact set), `exists_seq_dual_separating` (a separable set is separated by countably
  many functionals).

## Route

The proof differs from the book's: instead of arguing directly in `B`, it passes to weighted
`ℓ²` coordinates and returns to `B` through Borel left inverses.

The book proves the theorem directly in `B`, with weak convergence of non-measurable maps
throughout. Here it is reduced to the case of a separable Banach space and measurable estimators
(`convolutionConclusion_of_asymptoticallyNormal_general`,
`EmpiricalProcess.Statistics.ConvolutionInfinite`).

1. The limit `L` is tight, so it is concentrated on a union `K∞` of increasing compacts `K_N`.
   Let `E_N = K_N ∪ ½(K_N − K_N) ∪ (K_N − ½(K_N − K_N))` and `D = ⋃ E_N`; the linear span of
   `D` is separable, so countably many functionals `aₖ` separate its points, and
   `Ψ = weightedCoordMap a : B → ℓ²` is injective on it. On each compact `E_N` the map `Ψ` is a
   homeomorphism onto its image, which gives a Borel map `ι : ℓ² → B` with `ι(Ψ y) = y` on `D`.
2. For `b ∈ B*` put `Ψ_b = (b, Ψ) : B → ℝ × ℓ²`. The maps `Ψ_b(rₙ(Tₙ − κₙ(0)))` have
   measurable approximations in outer probability
   (`exists_measurable_approx_weightedCoordMap`), so the separable measurable theorem applies to
   the estimators `Yₙ + Ψ_b(rₙκₙ(0))` of `Ψ_b(rₙκₙ(h))` (contiguity transfers the approximation
   to every `Pₙ,ₕ`): `L ∘ Ψ_b⁻¹ = law(G_b + W_b)` with `G_b` Gaussian for `Ψ_b ∘ κ̇`.
3. Since `G_b` is symmetric and `G_b + W_b ∈ Ψ_b(K∞)` almost surely, `G_b`, and then `W_b`, lie in
   `Ψ_b(D)` almost surely. With `b = 0`, `G = ι(G₀)` and `W = ι(W₀)` (second coordinates) are
   tight Borel maps in `B` with `G + W = ι(G₀ + W₀)` almost surely, hence of law `L`.
4. For each `b`, the second coordinate of `G_b` has the law of the second coordinate of `G₀`
   (both are Gaussian with the covariance of `Ψ ∘ κ̇`), and the first coordinate of `G_b` is
   `b(ι(·))` of the second one; hence `b(G) ~ N(0, ‖b ∘ κ̇‖²)`.
5. If `b` vanishes on `κ̇(H)` then `b(G) = 0` almost surely; by Hahn–Banach and compactness of the
   sets `E_N ∩ {d(·, closure κ̇(H)) ≥ 1/(m + 1)}`, `G` lies in the closure of `κ̇(H)` almost
   surely.

## Deviations from the book

* None in substance: `convolutionTheoremStatement` discharges the library's `Prop` for every
  real normed space `B` (the book takes `B` Banach; completeness is not needed).
* The formalized conclusion (`ConvolutionConclusion`) also asks that `G + W` be
  `AEMeasurable`. This is automatic for tight Borel `G`, `W`, and is proved here.
* The probability space carrying `G` and `W` is a lift of one built from the measurable theorem.
* The proof differs from the book's direct argument in `B`: it goes through weighted `ℓ²`
  coordinates and Borel left inverses on σ-compact sets (see Route).
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

noncomputable local instance measurableSpace_lpTwo_convGeneral :
    MeasurableSpace (lp (fun _ : ℕ => ℝ) 2) := borel _

local instance borelSpace_lpTwo_convGeneral : BorelSpace (lp (fun _ : ℕ => ℝ) 2) := ⟨rfl⟩

section Auxiliary

/-- **Countably many functionals separate the points of a separable set**: if `S ⊆ B` is
separable, there are `aₖ ∈ B*` such that `y ∈ S` and `aₖ y = 0` for all `k` imply `y = 0`. -/
theorem exists_seq_dual_separating {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Set B} (hS : TopologicalSpace.IsSeparable S) :
    ∃ a : ℕ → StrongDual ℝ B, ∀ y ∈ S, (∀ k, a k y = 0) → y = 0 := by
  obtain ⟨c, hc, hSc⟩ := hS
  rcases c.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0, fun y hy _ => ?_⟩
    have := hSc hy
    simp at this
  obtain ⟨s, rfl⟩ := hc.exists_eq_range hne
  choose g hg1 hg2 using fun k => exists_dual_vector'' ℝ (s k)
  refine ⟨g, fun y hy h0 => ?_⟩
  have hb : ∀ k, ‖y‖ ≤ 2 * ‖y - s k‖ := by
    intro k
    have h1 : ‖s k‖ ≤ ‖y - s k‖ := by
      have e : (‖s k‖ : ℝ) = g k (s k - y) := by
        rw [map_sub, h0 k, sub_zero, hg2 k]
        rfl
      calc ‖s k‖ = g k (s k - y) := e
        _ ≤ ‖g k (s k - y)‖ := Real.le_norm_self _
        _ ≤ ‖g k‖ * ‖s k - y‖ := (g k).le_opNorm _
        _ ≤ 1 * ‖s k - y‖ := mul_le_mul_of_nonneg_right (hg1 k) (norm_nonneg _)
        _ = ‖y - s k‖ := by rw [one_mul, norm_sub_rev]
    calc ‖y‖ = ‖(y - s k) + s k‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - s k‖ + ‖s k‖ := norm_add_le _ _
      _ ≤ 2 * ‖y - s k‖ := by linarith
  by_contra hne0
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hne0
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.1 (hSc hy) (‖y‖ / 2) (by positivity)
  rw [dist_eq_norm] at hk
  linarith [hb k]

/-- **A Borel left inverse** of a continuous map `f : X → Y` that is injective on a countable
union of compact sets `D_N`: a Borel measurable `g` with `g (f y) = y` on `⋃ D_N`. -/
theorem exists_measurable_leftInvOn {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : X → Y} (hf : Continuous f) {D : ℕ → Set X}
    (hD : ∀ N, IsCompact (D N)) (hinj : InjOn f (⋃ N, D N)) :
    ∃ g : Y → X, Measurable g ∧ ∀ y ∈ ⋃ N, D N, g (f y) = y := by
  classical
  set U := ⋃ N, D N with hU
  set g := Function.invFunOn f U with hg
  have hleft : LeftInvOn g f U := hinj.leftInvOn_invFunOn
  refine ⟨g, measurable_of_isClosed fun F hF => ?_, fun y hy => hleft hy⟩
  have hc : ∀ z, z ∉ f '' U → g z = Classical.choice ‹Nonempty X› := fun z hz =>
    Function.invFunOn_neg fun ⟨a, ha, haz⟩ => hz ⟨a, ha, haz⟩
  have heq : g ⁻¹' F = (⋃ N, f '' (F ∩ D N)) ∪
      ((f '' U)ᶜ ∩ {_z | Classical.choice ‹Nonempty X› ∈ F}) := by
    ext z
    simp only [mem_preimage, mem_union, mem_iUnion, mem_image, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq]
    constructor
    · intro hz
      by_cases hzU : z ∈ f '' U
      · obtain ⟨y, hyU, rfl⟩ := hzU
        obtain ⟨N, hyN⟩ := mem_iUnion.1 hyU
        exact Or.inl ⟨N, y, ⟨by rwa [hleft hyU] at hz, hyN⟩, rfl⟩
      · exact Or.inr ⟨hzU, by rwa [hc z hzU] at hz⟩
    · rintro (⟨N, y, ⟨hyF, hyN⟩, rfl⟩ | ⟨hzU, hcF⟩)
      · rwa [hleft (mem_iUnion.2 ⟨N, hyN⟩)]
      · rwa [hc z hzU]
  rw [heq]
  have hfU : MeasurableSet (f '' U) := by
    rw [hU, image_iUnion]
    exact MeasurableSet.iUnion fun N => ((hD N).image hf).isClosed.measurableSet
  refine MeasurableSet.union (MeasurableSet.iUnion fun N => ?_)
    (hfU.compl.inter (MeasurableSet.const _))
  exact (((hD N).inter_left hF).image hf).isClosed.measurableSet

/-- **A symmetric independent summand concentrates on `½(A − A)`**: if `G` and `W` are
independent, the law of `G` is symmetric and `G + W ∈ A` almost surely, then `G ∈ M` almost
surely for every measurable `M ⊇ {½(a − a') : a, a' ∈ A}` (proof of Theorem 3.12.2,
part (b), p. 562, where the same argument gives tightness). -/
theorem ae_mem_of_add_mem_of_indepFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {G W : Ω → E}
    (hG : Measurable G) (hW : Measurable W) (hind : IndepFun G W μ)
    (hsymm : (μ.map G).map Neg.neg = μ.map G) {A M : Set E} (hA : MeasurableSet A)
    (hM : MeasurableSet M) (hAM : ∀ a ∈ A, ∀ a' ∈ A, (1 / 2 : ℝ) • (a - a') ∈ M)
    (hGW : ∀ᵐ ω ∂μ, G ω + W ω ∈ A) : ∀ᵐ ω ∂μ, G ω ∈ M := by
  set ν := μ.map G
  set ρ := μ.map W
  have : IsProbabilityMeasure ν := inferInstance
  have : IsProbabilityMeasure ρ := inferInstance
  have hprod : μ.map (fun ω => (G ω, W ω)) = ν.prod ρ :=
    (indepFun_iff_map_prod_eq_prod_map_map hG.aemeasurable hW.aemeasurable).1 hind
  set S : Set (E × E) := {p | p.1 + p.2 ∈ A}ᶜ with hS
  have hSm : MeasurableSet S := (measurable_add hA).compl
  have h0 : (ν.prod ρ) S = 0 := by
    rw [← hprod, Measure.map_apply (hG.prodMk hW) hSm]
    exact ae_iff.1 hGW
  rw [Measure.prod_apply_symm hSm] at h0
  obtain ⟨w₀, hw₀⟩ := exists_le_lintegral (μ := ρ)
    (measurable_measure_prodMk_right (μ := ν) hSm).aemeasurable
  rw [h0, nonpos_iff_eq_zero] at hw₀
  have h1 : ν {g | g + w₀ ∉ A} = 0 := hw₀
  have h2 : ν {g | -g + w₀ ∉ A} = 0 := by
    have hm : MeasurableSet {g : E | g + w₀ ∉ A} := (measurable_add_const w₀ hA).compl
    have e : ν {g | -g + w₀ ∉ A} = (ν.map Neg.neg) {g | g + w₀ ∉ A} := by
      rw [Measure.map_apply measurable_neg hm]
      rfl
    rw [e, hsymm, h1]
  have h3 : ν Mᶜ = 0 := by
    refine measure_mono_null (fun g hg => ?_) (measure_union_null h1 h2)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
    refine hg ?_
    have := hAM _ hc.1 _ hc.2
    have e : (1 / 2 : ℝ) • (g + w₀ - (-g + w₀)) = g := by
      rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℝ g, smul_smul]
      norm_num
    rwa [e] at this
  rw [Measure.map_apply hG hM.compl] at h3
  exact ae_iff.2 h3

/-- A probability measure concentrated on the union of an increasing sequence of compact sets
is tight. -/
theorem isTightMeasureSet_singleton_of_measure_compl_iUnion {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {ν : Measure X}
    [IsFiniteMeasure ν] {E : ℕ → Set X} (hE : ∀ N, IsCompact (E N)) (hmono : Monotone E)
    (hν : ν (⋃ N, E N)ᶜ = 0) : IsTightMeasureSet {ν} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (s := fun N => (E N)ᶜ)
    (fun N => (hE N).isClosed.measurableSet.compl.nullMeasurableSet)
    (fun _ _ h => compl_subset_compl.2 (hmono h)) ⟨0, measure_ne_top _ _⟩
  rw [← compl_iUnion, hν] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  exact ⟨E N, hE N, fun μ' hμ' => by rw [mem_singleton_iff.1 hμ']; exact hN⟩

/-- Pushing a law forward through the lift `ULift Ω ≃ Ω` and back. -/
theorem map_comp_ulift_map_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : Type*}
    [MeasurableSpace β] {f : Ω → β} (hf : AEMeasurable f μ) :
    (μ.map (MeasurableEquiv.ulift.{_, u} (α := Ω)).symm).map (f ∘ MeasurableEquiv.ulift) =
      μ.map f := by
  rw [AEMeasurable.map_map_of_aemeasurable _
    (MeasurableEquiv.ulift.{_, u} (α := Ω)).symm.measurable.aemeasurable]
  · congr 1
  · rw [aemeasurable_map_equiv_iff]
    simpa [Function.comp_def] using hf

/-- Transport of the conclusion of the convolution theorem from a probability space in `Type`
to one in the universe of `B`. -/
theorem convolutionConclusion_of_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {κdot : H →L[ℝ] B} {L : Measure B} {Ω : Type}
    [MeasurableSpace Ω]
    {μ : Measure Ω} {G W : Ω → B} (hμ : IsProbabilityMeasure μ) (hG : IsKappaGaussian κdot G μ)
    (hW : Measurable W) (hWt : IsTightMeasureSet {μ.map W}) (hind : IndepFun G W μ)
    (hsum : AEMeasurable (fun ω => G ω + W ω) μ) (hlaw : μ.map (fun ω => G ω + W ω) = L)
    (hsupp : ∀ᵐ ω ∂μ, G ω ∈ closure (range κdot)) : ConvolutionConclusion κdot L := by
  set e : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  set μ' : Measure (ULift.{u} Ω) := μ.map e.symm
  have hmap : ∀ {β : Type} [MeasurableSpace β] {f : Ω → β}, AEMeasurable f μ →
      μ'.map (f ∘ e) = μ.map f := fun hf => map_comp_ulift_map_symm hf
  have hmapB : ∀ {f : Ω → B}, AEMeasurable f μ → μ'.map (f ∘ e) = μ.map f := fun hf =>
    map_comp_ulift_map_symm hf
  have hmapP : ∀ {f : Ω → B × B}, AEMeasurable f μ → μ'.map (f ∘ e) = μ.map f := fun hf =>
    map_comp_ulift_map_symm hf
  have hGm : Measurable G := hG.1
  refine ⟨ULift.{u} Ω, inferInstance, μ', G ∘ e, W ∘ e, inferInstance,
    ⟨hGm.comp e.measurable, ?_, fun b => ?_⟩,
    hW.comp e.measurable, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmapB hGm.aemeasurable]
    exact hG.2.1
  · have := hmap (f := fun ω => b (G ω)) (b.continuous.measurable.comp hGm).aemeasurable
    simp only [Function.comp_def] at this ⊢
    rw [this]
    exact hG.2.2 b
  · rw [hmapB hW.aemeasurable]
    exact hWt
  · have : IsProbabilityMeasure μ' := inferInstance
    rw [indepFun_iff_map_prod_eq_prod_map_map (hGm.comp e.measurable).aemeasurable
      (hW.comp e.measurable).aemeasurable, hmapB hGm.aemeasurable, hmapB hW.aemeasurable]
    have := hmapP (f := fun ω => (G ω, W ω)) (hGm.prodMk hW).aemeasurable
    simp only [Function.comp_def] at this ⊢
    rw [this]
    exact (indepFun_iff_map_prod_eq_prod_map_map hGm.aemeasurable hW.aemeasurable).1 hind
  · rw [aemeasurable_map_equiv_iff]
    simpa [Function.comp_def] using hsum
  · have := hmapB hsum
    simp only [Function.comp_def] at this ⊢
    rw [this, hlaw]
  · rw [ae_map_iff e.symm.measurable.aemeasurable
      ((hGm.comp e.measurable) isClosed_closure.measurableSet)]
    simpa using hsupp

end Auxiliary

section Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Transfer to a separable Banach space** (route, step 2): if `Ψ : B → E` is continuous
linear into a separable Banach space and measurable `Yₙ` approximate `Ψ(rₙ(Tₙ − κₙ(0)))` in
`Pₙ,₀`-outer probability, then the conclusion of the convolution theorem holds for `Ψ ∘ κ̇` and
the image law `L ∘ Ψ⁻¹`. The estimators `Tₙ` need not be measurable. -/
theorem convolutionConclusion_map_of_approx {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P) {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B}
    {r : ℕ → B →ₗ[ℝ] B} (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (Ψ : B →L[ℝ] E) {Y : ∀ n, 𝒳 n → E}
    (hYm : ∀ n, Measurable (Y n))
    (hY : DistTendstoOuterProb (fun n => P n 0) Y (fun n x => Ψ (r n (T n x - κ n 0))) atTop) :
    ConvolutionConclusion (Ψ.comp κdot) (L.map Ψ) := by
  have hL : IsProbabilityMeasure L := hRE.1
  have hΨm : Measurable Ψ := Ψ.continuous.measurable
  have : IsProbabilityMeasure (L.map Ψ) := inferInstance
  refine convolutionConclusion_of_asymptoticallyNormal_general (B := E) hAN
    (κ := fun n h => Ψ (r n (κ n h))) (κdot := Ψ.comp κdot) (r := fun _ => LinearMap.id)
    (fun h => ?_) (T := fun n x => Y n x + Ψ (r n (κ n 0))) (L := L.map Ψ)
    ⟨inferInstance, ?_, fun h => ?_⟩ (fun n => ?_)
  · refine ((Ψ.continuous.tendsto _).comp (hRP h)).congr fun n => ?_
    simp [map_sub]
  · simpa using hRE.2.1.map Ψ.continuous
  · have hbase := (hRE.2.2 h).map Ψ.continuous
    refine hbase.of_distTendstoOuterProb fun ε hε => ?_
    have h1 := (hAN.contiguous h).tendsto_measure le_rfl _ (hY ε hε)
    refine h1.congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg (Y n x - _)]
    simp only [map_sub, LinearMap.id_apply]
    abel_nf
  · simpa using hYm n

/-- Measurable approximations of `(b(Zₙ), Ψ(Zₙ))` in `ℝ × ℓ²`, from those of the weighted
coordinate maps of the constant family `b` and of `a`. -/
theorem exists_measurable_approx_prod_weightedCoordMap {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : ∀ n, Ω n → B} {L : Measure B} [IsProbabilityMeasure L] (hZ : WeakConv μ Z atTop L)
    (a : ℕ → StrongDual ℝ B) (b : StrongDual ℝ B) :
    ∃ Y : ∀ n, Ω n → ℝ × lp (fun _ : ℕ => ℝ) 2, (∀ n, Measurable (Y n)) ∧
      DistTendstoOuterProb μ Y (fun n x => (b.prod (weightedCoordMap a)) (Z n x)) atTop := by
  obtain ⟨Y1, hY1m, hY1⟩ := exists_measurable_approx_weightedCoordMap hZ (fun _ => b)
  obtain ⟨Y2, hY2m, hY2⟩ := exists_measurable_approx_weightedCoordMap hZ a
  have hev : ∀ f : lp (fun _ : ℕ => ℝ) 2, |f 0| ≤ ‖f‖ := fun f => by
    rw [← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm (by norm_num) f 0
  have hevc : Continuous fun f : lp (fun _ : ℕ => ℝ) 2 => f 0 := by
    refine (LipschitzWith.of_dist_le_mul fun f g => ?_).continuous (K := 1)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    have := hev (f - g)
    rwa [FunLike.coe_sub, Pi.sub_apply] at this
  have hc : 0 < ‖b‖ + 1 := by positivity
  refine ⟨fun n x => ((‖b‖ + 1) * Y1 n x 0, Y2 n x),
    fun n => ((hevc.measurable.comp (hY1m n)).const_mul _).prodMk (hY2m n), fun ε hε => ?_⟩
  have h1 := hY1 (ε / (‖b‖ + 1)) (by positivity)
  have h2 := hY2 ε hε
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12 (fun _ => bot_le)
    fun n => (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, Prod.dist_eq, lt_max_iff, ContinuousLinearMap.prod_apply] at hx
  simp only [mem_union, mem_ofPred_eq]
  rcases hx with hx | hx
  · left
    have hb : b (Z n x) = (‖b‖ + 1) * weightedCoordMap (fun _ => b) (Z n x) 0 := by
      rw [weightedCoordMap_apply]
      show b (Z n x) = (‖b‖ + 1) * ((1 / 2 : ℝ) ^ 0 / (‖b‖ + 1) * b (Z n x))
      rw [pow_zero]
      field_simp
    rw [hb, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc] at hx
    rw [div_lt_iff₀ hc, dist_eq_norm]
    have := hev (Y1 n x - weightedCoordMap (fun _ => b) (Z n x))
    rw [FunLike.coe_sub, Pi.sub_apply] at this
    nlinarith
  · exact Or.inr hx

end Transfer

section Theorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.2 (convolution theorem)** (p. 561) for arbitrary `H`, any real normed space
`B` with its Borel σ-field and arbitrary (not necessarily measurable) estimators: for
asymptotically normal experiments, a regular parameter and a regular estimator sequence with
limit law `L`, `L` is the law of `G + W` for independent tight Borel `G`, `W`, with
`b(G) ~ N(0, ‖b ∘ κ̇‖²)` for every `b ∈ B*` and `G` concentrated on the closure of `κ̇(H)`.
See the module docstring for the route. -/
theorem convolutionConclusion_of_regularEstimator {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) : ConvolutionConclusion κdot L := by
  classical
  have hL : IsProbabilityMeasure L := hRE.1
  set Z : ∀ n, 𝒳 n → B := fun n x => r n (T n x - κ n 0) with hZdef
  have hZ : WeakConv (fun n => P n 0) Z atTop L := hRE.2.2 0
  -- step 1: compacts carrying `L`
  have htight := hRE.2.1
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  choose K' hK'c hK'L using fun j : ℕ =>
    htight (((j : ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_pos.2 (by simp))
  set K : ℕ → Set B := fun N => ⋃ j ∈ Finset.range (N + 1), K' j with hK
  have hKc : ∀ N, IsCompact (K N) := fun N =>
    (Finset.range (N + 1)).isCompact_biUnion fun j _ => hK'c j
  have hKmono : Monotone K := fun N N' h =>
    biUnion_subset_biUnion_left fun j hj =>
      Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le (by omega))
  have hKL : L (⋃ N, K N)ᶜ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    calc L (⋃ N, K N)ᶜ ≤ L (K' j)ᶜ := by
          refine measure_mono (compl_subset_compl.2 ?_)
          exact (subset_biUnion_of_mem (Finset.mem_range.2 (Nat.lt_succ_self j))).trans
            (subset_iUnion K j)
      _ ≤ ((j : ℝ≥0∞) + 1)⁻¹ := hK'L j L rfl
      _ ≤ ε := (ENNReal.inv_le_inv.2 le_self_add).trans hj.le
      _ ≤ 0 + ε := by rw [zero_add]
  have hKae : ∀ᵐ x ∂L, x ∈ ⋃ N, K N :=
    (measure_eq_zero_iff_ae_notMem.1 hKL).mono fun x hx => not_not.1 hx
  set half : Set B → Set B := fun S => (fun p : B × B => (1 / 2 : ℝ) • (p.1 - p.2)) '' (S ×ˢ S)
    with hhalf
  set Hc : ℕ → Set B := fun N => half (K N) with hHc
  set KH : ℕ → Set B := fun N => (fun p : B × B => p.1 - p.2) '' (K N ×ˢ Hc N) with hKH
  set En : ℕ → Set B := fun N => K N ∪ Hc N ∪ KH N with hEn
  have hHcc : ∀ N, IsCompact (Hc N) := fun N => ((hKc N).prod (hKc N)).image (by fun_prop)
  have hKHc : ∀ N, IsCompact (KH N) := fun N => ((hKc N).prod (hHcc N)).image (by fun_prop)
  have hEc : ∀ N, IsCompact (En N) := fun N => ((hKc N).union (hHcc N)).union (hKHc N)
  have hHmono : Monotone Hc := fun N N' h => image_mono (prod_mono (hKmono h) (hKmono h))
  have hEmono : Monotone En := fun N N' h =>
    union_subset_union (union_subset_union (hKmono h) (hHmono h))
      (image_mono (prod_mono (hKmono h) (hHmono h)))
  set D := ⋃ N, En N with hD
  have hKD : ∀ N, K N ⊆ D := fun N =>
    subset_union_left.trans (subset_union_left.trans (subset_iUnion En N))
  have hHD : ∀ N, Hc N ⊆ D := fun N =>
    subset_union_right.trans (subset_union_left.trans (subset_iUnion En N))
  have hKHD : ∀ N, KH N ⊆ D := fun N => subset_union_right.trans (subset_iUnion En N)
  -- the separating functionals and `Ψ`
  have hDsep : TopologicalSpace.IsSeparable D :=
    TopologicalSpace.IsSeparable.iUnion fun N => (hEc N).isSeparable
  obtain ⟨a, ha⟩ := exists_seq_dual_separating (hDsep.span (R := ℝ))
  set Ψ := weightedCoordMap a with hΨ
  have hinj : ∀ y ∈ Submodule.span ℝ D, ∀ y' ∈ Submodule.span ℝ D, Ψ y = Ψ y' → y = y' := by
    intro y hy y' hy' h
    exact sub_eq_zero.1 (ha _ (Submodule.sub_mem _ hy hy') ((weightedCoordMap_eq_iff a y y').1 h))
  obtain ⟨ι, hιm, hι⟩ := exists_measurable_leftInvOn Ψ.continuous hEc fun y hy y' hy' h =>
    hinj y (Submodule.subset_span hy) y' (Submodule.subset_span hy') h
  -- step 2: the decomposition in `ℝ × ℓ²` for every `b`
  have hstage : ∀ b : StrongDual ℝ B, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (G W : Ω → ℝ × lp (fun _ : ℕ => ℝ) 2), IsProbabilityMeasure μ ∧ Measurable G ∧
      Measurable W ∧ IndepFun G W μ ∧
      (∀ c : StrongDual ℝ (ℝ × lp (fun _ : ℕ => ℝ) 2), μ.map (fun ω => c (G ω)) =
        gaussianReal 0 (‖c.comp ((b.prod Ψ).comp κdot)‖₊ ^ 2)) ∧
      μ.map (fun ω => G ω + W ω) = L.map (b.prod Ψ) ∧
      (∀ᵐ ω ∂μ, G ω ∈ (b.prod Ψ) '' D) ∧ (∀ᵐ ω ∂μ, W ω ∈ (b.prod Ψ) '' D) := by
    intro b
    set Ψb : B →L[ℝ] ℝ × lp (fun _ : ℕ => ℝ) 2 := b.prod Ψ with hΨb
    obtain ⟨Y, hYm, hY⟩ := exists_measurable_approx_prod_weightedCoordMap hZ a b
    obtain ⟨Ω, _, μ, G, W, hμ, hG, hWm, -, hind, -, hlaw, -⟩ :=
      convolutionConclusion_map_of_approx hAN hRP hRE Ψb hYm hY
    have hGm := hG.1
    have hsumm : Measurable fun ω => G ω + W ω := hGm.add hWm
    have hΨbm : Measurable Ψb := Ψb.continuous.measurable
    -- `G + W ∈ Ψ_b(K∞)` almost surely
    set A : Set (ℝ × lp (fun _ : ℕ => ℝ) 2) := ⋃ N, Ψb '' K N with hA
    have hAm : MeasurableSet A :=
      MeasurableSet.iUnion fun N => ((hKc N).image Ψb.continuous).isClosed.measurableSet
    have hGW : ∀ᵐ ω ∂μ, G ω + W ω ∈ A := by
      refine ae_of_ae_map hsumm.aemeasurable ?_
      rw [hlaw, ae_map_iff hΨbm.aemeasurable (p := fun y => y ∈ A) hAm]
      filter_upwards [hKae] with x hx
      obtain ⟨N, hN⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨N, x, hN, rfl⟩
    -- symmetry of `G`
    have hsymm : (μ.map G).map Neg.neg = μ.map G := by
      have : IsProbabilityMeasure (μ.map G) := inferInstance
      refine map_neg_eq_self_of_map_eq_gaussianReal (v := fun c =>
        ‖c.comp (Ψb.comp κdot)‖₊ ^ 2) fun c => ?_
      rw [Measure.map_map c.continuous.measurable hGm]
      exact hG.2.2 c
    set M : Set (ℝ × lp (fun _ : ℕ => ℝ) 2) := ⋃ N, Ψb '' Hc N with hM
    have hMm : MeasurableSet M :=
      MeasurableSet.iUnion fun N => ((hHcc N).image Ψb.continuous).isClosed.measurableSet
    have hGM : ∀ᵐ ω ∂μ, G ω ∈ M := by
      refine ae_mem_of_add_mem_of_indepFun hGm hWm hind hsymm hAm hMm ?_ hGW
      intro a₁ ha₁ a₂ ha₂
      obtain ⟨N₁, k₁, hk₁, rfl⟩ := mem_iUnion.1 ha₁
      obtain ⟨N₂, k₂, hk₂, rfl⟩ := mem_iUnion.1 ha₂
      refine mem_iUnion.2 ⟨max N₁ N₂, (1 / 2 : ℝ) • (k₁ - k₂), ⟨(k₁, k₂),
        ⟨hKmono (le_max_left _ _) hk₁, hKmono (le_max_right _ _) hk₂⟩, rfl⟩, ?_⟩
      simp [map_sub]
    refine ⟨Ω, inferInstance, μ, G, W, hμ, hGm, hWm, hind, hG.2.2, hlaw, ?_, ?_⟩
    · filter_upwards [hGM] with ω hω
      obtain ⟨N, y, hy, hyω⟩ := mem_iUnion.1 hω
      exact ⟨y, hHD N hy, hyω⟩
    · filter_upwards [hGM, hGW] with ω hω hω'
      obtain ⟨N, y, hy, hyω⟩ := mem_iUnion.1 hω
      obtain ⟨N', k, hk, hkω⟩ := mem_iUnion.1 hω'
      refine ⟨k - y, hKHD (max N N') ⟨(k, y), ⟨hKmono (le_max_right _ _) hk,
        hHmono (le_max_left _ _) hy⟩, rfl⟩, ?_⟩
      rw [map_sub, hyω, hkω, add_sub_cancel_left]
  -- step 3: the base decomposition (`b = 0`)
  obtain ⟨Ω, _, μ, G₀, W₀, hμ, hG₀m, hW₀m, hind₀, hG₀law, hlaw₀, hG₀D, hW₀D⟩ := hstage 0
  set π2 : ℝ × lp (fun _ : ℕ => ℝ) 2 → lp (fun _ : ℕ => ℝ) 2 := Prod.snd
  have hπ2m : Measurable π2 := measurable_snd
  set G : Ω → B := fun ω => ι (G₀ ω).2 with hGdef
  set W : Ω → B := fun ω => ι (W₀ ω).2 with hWdef
  have hGm : Measurable G := hιm.comp (measurable_snd.comp hG₀m)
  have hWm : Measurable W := hιm.comp (measurable_snd.comp hW₀m)
  have hprod0 : ∀ y, ((0 : StrongDual ℝ B).prod Ψ) y = (0, Ψ y) := fun y => rfl
  have hGD : ∀ᵐ ω ∂μ, G ω ∈ D ∧ Ψ (G ω) = (G₀ ω).2 := by
    filter_upwards [hG₀D] with ω hω
    obtain ⟨y, hy, hyω⟩ := hω
    have e : (G₀ ω).2 = Ψ y := by rw [← hyω]; rfl
    show ι (G₀ ω).2 ∈ D ∧ Ψ (ι (G₀ ω).2) = (G₀ ω).2
    rw [e, hι y hy]
    exact ⟨hy, rfl⟩
  have hWD : ∀ᵐ ω ∂μ, W ω ∈ D ∧ Ψ (W ω) = (W₀ ω).2 := by
    filter_upwards [hW₀D] with ω hω
    obtain ⟨y, hy, hyω⟩ := hω
    have e : (W₀ ω).2 = Ψ y := by rw [← hyω]; rfl
    show ι (W₀ ω).2 ∈ D ∧ Ψ (ι (W₀ ω).2) = (W₀ ω).2
    rw [e, hι y hy]
    exact ⟨hy, rfl⟩
  -- the sum
  have hsum0 : Measurable fun ω => G₀ ω + W₀ ω := hG₀m.add hW₀m
  have hGW0 : ∀ᵐ ω ∂μ, ∃ N, ∃ k ∈ K N, G₀ ω + W₀ ω = (0, Ψ k) := by
    refine ae_of_ae_map hsum0.aemeasurable
      (p := fun z => ∃ N, ∃ k ∈ K N, z = (0, Ψ k)) ?_
    have hAm : MeasurableSet (⋃ N, ((0 : StrongDual ℝ B).prod Ψ) '' K N) :=
      MeasurableSet.iUnion fun N =>
        ((hKc N).image ((0 : StrongDual ℝ B).prod Ψ).continuous).isClosed.measurableSet
    have := (ae_map_iff ((0 : StrongDual ℝ B).prod Ψ).continuous.measurable.aemeasurable
      hAm).2 (hKae.mono fun x hx => by
        obtain ⟨N, hN⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨N, x, hN, rfl⟩)
    rw [hlaw₀]
    filter_upwards [this] with z hz
    obtain ⟨N, k, hk, rfl⟩ := mem_iUnion.1 hz
    exact ⟨N, k, hk, hprod0 k⟩
  have hsum : (fun ω => G ω + W ω) =ᵐ[μ] fun ω => ι (G₀ ω + W₀ ω).2 := by
    filter_upwards [hGD, hWD, hGW0] with ω hG hW ⟨N, k, hk, hkω⟩
    rw [hkω, hι k (hKD N hk)]
    refine hinj _ (Submodule.add_mem _ (Submodule.subset_span hG.1)
      (Submodule.subset_span hW.1)) _ (Submodule.subset_span (hKD N hk)) ?_
    rw [map_add, hG.2, hW.2, ← Prod.snd_add, hkω]
  have hsumm : AEMeasurable (fun ω => G ω + W ω) μ :=
    (hιm.comp (measurable_snd.comp hsum0)).aemeasurable.congr hsum.symm
  have hlaw : μ.map (fun ω => G ω + W ω) = L := by
    rw [Measure.map_congr hsum]
    have e1 : (fun ω => ι (G₀ ω + W₀ ω).2) = (ι ∘ Prod.snd) ∘ fun ω => G₀ ω + W₀ ω := rfl
    rw [e1, ← Measure.map_map (hιm.comp measurable_snd) hsum0, hlaw₀,
      Measure.map_map (hιm.comp measurable_snd)
        ((0 : StrongDual ℝ B).prod Ψ).continuous.measurable]
    conv_rhs => rw [← Measure.map_id (μ := L)]
    refine Measure.map_congr ?_
    filter_upwards [hKae] with x hx
    obtain ⟨N, hN⟩ := mem_iUnion.1 hx
    show ι (Ψ x) = x
    exact hι x (hKD N hN)
  -- tightness
  have hEunion : ∀ {F : Ω → B}, Measurable F → (∀ᵐ ω ∂μ, F ω ∈ D) →
      IsTightMeasureSet {μ.map F} := fun {F} hF hFD => by
    have : IsProbabilityMeasure (μ.map F) := inferInstance
    refine isTightMeasureSet_singleton_of_measure_compl_iUnion hEc hEmono ?_
    rw [Measure.map_apply hF (MeasurableSet.iUnion fun N =>
      (hEc N).isClosed.measurableSet).compl]
    exact ae_iff.1 hFD
  have hGt := hEunion hGm (hGD.mono fun ω h => h.1)
  have hWt := hEunion hWm (hWD.mono fun ω h => h.1)
  -- step 4: the Gaussian marginals
  have hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2) := by
    intro b
    obtain ⟨Ωb, _, μb, Gb, Wb, hμb, hGbm, -, -, hGblaw, -, hGbD, -⟩ := hstage b
    have hsnd : μb.map (fun ω => (Gb ω).2) = μ.map (fun ω => (G₀ ω).2) := by
      have : IsProbabilityMeasure (μb.map fun ω => (Gb ω).2) :=
        inferInstance
      have : IsProbabilityMeasure (μ.map fun ω => (G₀ ω).2) :=
        inferInstance
      refine Measure.ext_of_charFunDual (funext fun c => ?_)
      rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
        Measure.map_map c.continuous.measurable
          (by exact measurable_snd.comp hGbm : Measurable fun ω => (Gb ω).2),
        Measure.map_map c.continuous.measurable
          (by exact measurable_snd.comp hG₀m : Measurable fun ω => (G₀ ω).2)]
      have h1 := hGblaw (c.comp (ContinuousLinearMap.snd ℝ ℝ (lp (fun _ : ℕ => ℝ) 2)))
      have h2 := hG₀law (c.comp (ContinuousLinearMap.snd ℝ ℝ (lp (fun _ : ℕ => ℝ) 2)))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h1 h2
      have e : ∀ b' : StrongDual ℝ B,
          (c.comp (ContinuousLinearMap.snd ℝ ℝ (lp (fun _ : ℕ => ℝ) 2))).comp
            ((b'.prod Ψ).comp κdot) = c.comp (Ψ.comp κdot) := fun b' => by
        ext h
        rfl
      rw [e] at h1 h2
      simp only [Function.comp_def]
      rw [h1, h2]
    have hfst : (fun ω => (Gb ω).1) =ᵐ[μb] fun ω => b (ι (Gb ω).2) := by
      filter_upwards [hGbD] with ω ⟨y, hy, hyω⟩
      rw [← hyω]
      simp only [ContinuousLinearMap.prod_apply]
      rw [hι y hy]
    have h1 := hGblaw (ContinuousLinearMap.fst ℝ ℝ (lp (fun _ : ℕ => ℝ) 2))
    have e : (ContinuousLinearMap.fst ℝ ℝ (lp (fun _ : ℕ => ℝ) 2)).comp ((b.prod Ψ).comp κdot) =
        b.comp κdot := by
      ext h
      rfl
    rw [e] at h1
    simp only [ContinuousLinearMap.coe_fst'] at h1
    rw [← h1, Measure.map_congr hfst]
    have hbι : Measurable fun z : lp (fun _ : ℕ => ℝ) 2 => b (ι z) :=
      b.continuous.measurable.comp hιm
    have e2 : (fun ω => b (ι (Gb ω).2)) = (fun z => b (ι z)) ∘ fun ω => (Gb ω).2 := rfl
    have e3 : (fun ω => b (G ω)) = (fun z => b (ι z)) ∘ fun ω => (G₀ ω).2 := rfl
    rw [e2, e3, ← Measure.map_map hbι
        (by exact measurable_snd.comp hGbm : Measurable fun ω => (Gb ω).2),
      ← Measure.map_map hbι
        (by exact measurable_snd.comp hG₀m : Measurable fun ω => (G₀ ω).2), hsnd]
  -- step 5: the support
  set V := closure (range κdot) with hV
  have hVconv : Convex ℝ V := by
    rw [hV]
    have : range κdot = ((LinearMap.range (κdot : H →ₗ[ℝ] B) : Submodule ℝ B) : Set B) := by
      ext; simp
    rw [this]
    exact (Submodule.convex _).closure
  have hVne : V.Nonempty := ⟨0, subset_closure ⟨0, map_zero κdot⟩⟩
  have hsep : ∀ y ∉ V, ∃ b : StrongDual ℝ B, (∀ h, b (κdot h) = 0) ∧ b y ≠ 0 := by
    intro y hy
    obtain ⟨f, c, hfV, hfy⟩ := geometric_hahn_banach_closed_point hVconv isClosed_closure hy
    have hc : 0 < c := by simpa using hfV 0 (subset_closure ⟨0, map_zero κdot⟩)
    refine ⟨f, fun h => ?_, fun h0 => by linarith⟩
    by_contra hne
    have := hfV (κdot (((c + 1) / f (κdot h)) • h)) (subset_closure ⟨_, rfl⟩)
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hnull : ∀ b : StrongDual ℝ B, (∀ h, b (κdot h) = 0) → ∀ᵐ ω ∂μ, b (G ω) = 0 := by
    intro b hb
    have hb0 : b.comp κdot = 0 := ContinuousLinearMap.ext hb
    have := hGlaw b
    have e : ((0 : ℝ≥0) ^ 2) = 0 := by norm_num
    rw [hb0, nnNorm_zero, e, gaussianReal_zero_var] at this
    have hm : Measurable fun ω => b (G ω) := b.continuous.measurable.comp hGm
    refine ae_of_ae_map hm.aemeasurable (p := fun t : ℝ => t = 0) ?_
    rw [this, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have hC : ∀ N m : ℕ, ∀ᵐ ω ∂μ,
      G ω ∉ En N ∩ {y | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist y V} := by
    intro N m
    set C := En N ∩ {y | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist y V} with hCdef
    have hCc : IsCompact C :=
      (hEc N).inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt V))
    have hCV : ∀ y ∈ C, y ∉ V := fun y hy hyV => by
      have : ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist y V := hy.2
      rw [Metric.infDist_zero_of_mem hyV] at this
      exact absurd this (not_le.2 (by positivity))
    choose! bs hbs0 hbsy using fun y (hy : y ∈ C) => hsep y (hCV y hy)
    obtain ⟨t, ht⟩ := hCc.elim_finite_subcover (fun y : C => {z | bs y z ≠ 0})
      (fun y => isOpen_ne_fun (bs y).continuous continuous_const)
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hbsy y hy⟩)
    have hall : ∀ᵐ ω ∂μ, ∀ y ∈ t, bs y (G ω) = 0 :=
      (Finset.eventually_all t).2 fun y _ => hnull (bs y) (hbs0 y y.2)
    filter_upwards [hall] with ω hω hωC
    obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (ht hωC)
    exact hy (hω y hyt)
  have hsupp : ∀ᵐ ω ∂μ, G ω ∈ V := by
    have hall := ae_all_iff.2 fun N => ae_all_iff.2 fun m => hC N m
    filter_upwards [hall, hGD] with ω hω hωD
    by_contra hωV
    obtain ⟨N, hN⟩ := mem_iUnion.1 hωD.1
    have hpos := (isClosed_closure.notMem_iff_infDist_pos hVne).1 hωV
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    refine hω N m ⟨hN, ?_⟩
    simpa [one_div] using hm.le
  -- assembly
  exact convolutionConclusion_of_exists hμ ⟨hGm, hGt, hGlaw⟩ hWm hWt
    (hind₀.comp (hιm.comp measurable_snd) (hιm.comp measurable_snd)) hsumm hlaw hsupp

variable (H B 𝒳) in
/-- **Theorem 3.12.2 (convolution theorem)** (p. 561), as stated in the book: the library's
`ConvolutionTheoremStatement H B 𝒳` holds for every real inner product space `H` and every real
normed space `B` with its Borel σ-field. -/
theorem convolutionTheoremStatement : ConvolutionTheoremStatement H B 𝒳 :=
  fun P hP _ _ _ _ _ hAN hRP hRE =>
    have := hP
    convolutionConclusion_of_regularEstimator (P := P) hAN hRP hRE

end Theorem

section Corollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **The display on p. 563, unconditionally**: for asymptotically normal experiments, a
regular parameter, a regular (not necessarily measurable) estimator sequence in any real normed
space `B` and a subconvex `ℓ`, `liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)` for the Gaussian `G`
of the convolution theorem. Inner risks `E_{0*}` are lower integrals. -/
theorem liminf_risk_ge_of_regular_general {P : ∀ n, H → Measure (𝒳 n)}
    (hP : ∀ n h, IsProbabilityMeasure (P n h)) {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B}
    {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B} {L : Measure B} (hAN : AsymptoticallyNormal P)
    (hRP : RegularParameter κ κdot r) (hRE : RegularEstimator P κ r T L) {ℓ : B → ℝ}
    (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n 0))) ∂P n 0) atTop :=
  liminf_risk_ge_of_regular_of_convolution (convolutionTheoremStatement H B 𝒳) hP hAN hRP hRE hℓ

/-- `liminf_risk_ge_of_regular_general` with the outer risk `E*_0`. -/
theorem liminf_risk_ge_of_regular_outer_general {P : ∀ n, H → Measure (𝒳 n)}
    (hP : ∀ n h, IsProbabilityMeasure (P n h)) {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B}
    {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B} {L : Measure B} (hAN : AsymptoticallyNormal P)
    (hRP : RegularParameter κ κdot r) (hRE : RegularEstimator P κ r T L) {ℓ : B → ℝ}
    (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        outerLIntegral (P n 0) fun x => ENNReal.ofReal (ℓ (r n (T n x - κ n 0)))) atTop :=
  liminf_risk_ge_of_regular_outer_of_convolution (convolutionTheoremStatement H B 𝒳) hP hAN hRP
    hRE hℓ

end Corollaries

section Example

open Minimax

/-- The non-measurable estimators `Tₙ(x, b) = x + 1{b}/(n + 1)` of `κₙ(h) = h` are regular in the
coarse Gaussian shift `N(h, 1)` on `FirstCoordSample`, with limit law `N(0, 1)`: they are within
`1/(n + 1)` of the measurable `x − h`, whose law is `N(0, 1)` under `Pₙ,ₕ`. -/
theorem Minimax.regularEstimator_coarseEstimator :
    RegularEstimator (fun (_ : ℕ) (h : ℝ) => coarseGaussianShift h) (fun _ h => h)
      (fun _ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) coarseEstimator (gaussianReal 0 1) := by
  refine ⟨inferInstance, isTightMeasureSet_singleton, fun h => ?_⟩
  have hm : Measurable fun p : FirstCoordSample => FirstCoordSample.fst p - h :=
    FirstCoordSample.measurable_fst.sub_const h
  have hlaw : (coarseGaussianShift h).map (fun p => FirstCoordSample.fst p - h) =
      gaussianReal 0 1 := by
    rw [coarseGaussianShift, Measure.map_map hm FirstCoordSample.measurable_embed]
    have : ((fun p => FirstCoordSample.fst p - h) ∘ FirstCoordSample.embed) = fun x => x - h :=
      rfl
    rw [this, gaussianReal_map_sub_const, sub_self]
  have hX : WeakConv (fun (_ : ℕ) => coarseGaussianShift h)
      (fun _ p => FirstCoordSample.fst p - h) atTop (gaussianReal 0 1) := by
    intro f
    have hc : outerExp (coarseGaussianShift h) (fun p => f (FirstCoordSample.fst p - h)) =
        ∫ y, f y ∂gaussianReal 0 1 := by
      rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hm), ← hlaw,
        integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_const_nhds.congr fun _ => hc.symm
  refine hX.of_distTendstoOuterProb fun ε hε => ?_
  have hN : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < ε :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hN] with n hn
  refine (measure_mono_null ?_ measure_empty).symm
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  have hd : dist (FirstCoordSample.fst p - h)
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (coarseEstimator n p - h)) ≤ ((n : ℝ) + 1)⁻¹ := by
    rw [LinearMap.id_apply, coarseEstimator, Real.dist_eq]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    split_ifs
    · rw [show FirstCoordSample.fst p - h - (FirstCoordSample.fst p + ((n : ℝ) + 1)⁻¹ - h) =
        -((n : ℝ) + 1)⁻¹ by ring, abs_neg, abs_of_pos hpos]
    · rw [add_zero, sub_self, abs_zero]
      exact hpos.le
  exact absurd (hd.trans hn.le) (not_le.2 hp)

/-- **Non-vacuity of `convolutionConclusion_of_regularEstimator` beyond measurable estimators**:
for the non-measurable regular estimators `Tₙ(x, b) = x + 1{b}/(n + 1)` in the coarse Gaussian
shift, the theorem decomposes the limit law `N(0, 1)` as `law(G + W)` with `G ~ N(0, 1)` (the
derivative `κ̇` is the identity of `ℝ`). -/
example : (∀ n, ¬ Measurable (coarseEstimator n)) ∧
    ConvolutionConclusion (ContinuousLinearMap.id ℝ ℝ) (gaussianReal 0 1) :=
  ⟨not_measurable_coarseEstimator, convolutionConclusion_of_regularEstimator
    asymptoticallyNormal_coarseGaussianShift (κdot := ContinuousLinearMap.id ℝ ℝ)
    (fun h => by simp) regularEstimator_coarseEstimator⟩

end Example

end EmpiricalProcess
