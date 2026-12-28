/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzDonskerGeneral
import EmpiricalProcess.Symmetrization.SeparableVersions
import EmpiricalProcess.Donsker.SeparableVersion
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Probability.ConverseCLT
import EmpiricalProcess.Donsker.CharacterizationSufficiency
import EmpiricalProcess.Donsker.SequentialDonsker

/-!
# Theorem 2.10.8 for classes without measurability conditions

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.3,
Theorem 2.10.8 (p. 284) and the last step of its proof (p. 289): if `𝓕₁, …, 𝓕ₖ` are Donsker
classes with `‖P‖_{𝓕ₗ} < ∞` and `φ : ℝᵏ → ℝ` satisfies (2.10.7) on `𝓕₁ × ⋯ × 𝓕ₖ`, then
`φ∘(𝓕₁, …, 𝓕ₖ)` is Donsker provided `φ∘f₀ ∈ L₂(P)` for one `f₀`. The book proves this first for
suitably measurable classes and removes the measurability conditions with pointwise separable
versions (§2.3.3, pp. 179–182; the book introduces them for this purpose, p. 179): each `𝓕ₗ` has
a pointwise separable version `𝓕̃ₗ`
(Theorem 2.3.18, p. 182, from a consistent lifting, Proposition 2.3.17, p. 182), and the
discrepancy `√n ‖ℙₙ|fₗ − f̃ₗ|‖_{𝓕ₗ}` tends to zero in outer probability (Theorem 2.3.15, p. 180).

The earlier forms (`isDonsker_compClass_of_isDonsker_of_countable`,
`isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable_of_bdd`,
`EmpiricalProcess.Donsker.LipschitzDonskerGeneral`) assume countable or pointwise measurable
classes. Here no countability or pointwise measurability is assumed.

## Main results

* `IsConsistentLifting.isPointwiseSeparable_liftingVersion`: **Theorem 2.3.18 with real
  values** for `L₂(P)`-separable, pointwise bounded classes of measurable functions: the version
  `f̃ = tan ∘ ρ(arctan ∘ f)` is finite at the sample points almost surely and is pointwise
  separable (`IsPointwiseSeparable`, p. 180).
* `IsConsistentLifting.isPointwiseSeparable_liftingVersion_of_isDonsker`: the same for Donsker
  classes with bounded means.
* `IsLipschitzComp.isDonskerL2_compClass_of_versions`: `φ∘𝓖` is `L₂(P)`-Donsker
  (`IsDonskerL2`) when each Donsker class `𝓖ₗ` has a pointwise separable version.
* `isDonsker_compClass_of_isDonsker_of_versions`: **Theorem 2.10.8 through pointwise separable
  versions**, with the versions as hypotheses.
* `isDonsker_compClass_of_hasConsistentLifting`: **Theorem 2.10.8 for classes without
  measurability conditions**, for every `P` admitting a consistent lifting.
* `isDonsker_compClass_general`: the same with the existence of consistent liftings
  (Proposition 2.3.17) as the explicit hypothesis `ConsistentLiftingExistence`.
* Non-vacuity: `isDonsker_compClass_sub_halfStepClass`. For an atomless law on `ℝ` the
  differences of half-value steps form a Donsker class, through the theorem with an explicit
  version; the half-value steps are neither countable (`not_countable_halfStepClass`) nor
  pointwise measurable (`not_isPointwiseMeasurable_halfStepClass`) nor pointwise separable, so
  the earlier forms do not apply. An `example` instantiates it with the standard normal law.
  No example genuinely needs the theorem yet: this conclusion also follows from
  `IsDonsker.linearImage` applied to `isDonsker_halfStepClass`.

## The proof

Let `𝓒ₗ` be a countable separant of the version `𝓖̃ₗ` and `𝓓ₗ ⊆ 𝓖ₗ` the countable class of
preimages (`preimageChoice`). By the countable case, `φ∘𝓓` is Donsker, so asymptotically
equicontinuous. Off a null set of samples `y = (X₁, …, Xₙ)`, every `fₗ ∈ 𝓖ₗ` is the `L₂(P)` limit
of `dₘ ∈ 𝓓ₗ` with `dₘ(Xᵢ) → f̃ₗ(Xᵢ)` (`exists_null_forall_approx_of_isPointwiseSeparable`). For a
pair `f, g ∈ ∏ 𝓖ₗ` with `‖φ∘f − φ∘g‖_{P,2} < δ` and `|𝔾ₙ(φ∘f − φ∘g)| > x` this gives a pair from
`∏ 𝓓ₗ` with the same `L₂(P)` bound and `|𝔾ₙ(φ∘dₘ − φ∘eₘ)| > x/2`, unless
`√K ∑ₗ √n ℙₙ(|fₗ − f̃ₗ| + |gₗ − g̃ₗ|) ≥ x/2` (`IsLipschitzComp.exists_approx_pair`). The last
event has small outer probability by Theorem 2.3.15
(`tendsto_measure_lt_versionGap_of_isDonskerL2`).

## Deviations from the book

* **Route.** The book forms the class `φ∘𝓕̃`, extending `φ` by continuity on the closure of the
  values of `𝓕̃` (p. 289), shows that it is a pointwise separable version of `φ∘𝓕`, applies the
  measurable case to it and transfers back with `√n ‖ℙₙ(φ∘f − φ∘f̃)‖ ≤ ∑ₗ √n ‖ℙₙ|fₗ − f̃ₗ|‖`.
  Here `φ∘𝓕̃` is not formed and `φ` is not extended: the measurable case is applied to the
  countable classes `𝓓ₗ ⊆ 𝓕ₗ`, and asymptotic equicontinuity of `φ∘𝓕` is obtained sample by
  sample from that of `φ∘𝓓` with the same bound on the discrepancies. Theorem 2.3.15 enters only
  through its first half (the discrepancies tend to zero). The library's
  `isDonsker_iff_of_isPointwiseSeparable` (Theorem 2.3.15 for `IsDonsker`) is not used: it needs
  the version class to be pointwise centered bounded and its members measurable, which lifting
  versions need not be (they may be unbounded on a null set, and need not be measurable on a
  non-complete space).
* **Liftings.** The existence of consistent liftings (Proposition 2.3.17, Talagrand 1982) is not
  proved; `isDonsker_compClass_of_hasConsistentLifting` assumes that `P` has one and
  `isDonsker_compClass_general` assumes `ConsistentLiftingExistence`, as in
  `isGlivenkoCantelli_compClass_general`. Where the library constructs consistent liftings
  (measures charging every point) the space is countable and every class of measurable
  functions is pointwise measurable, so the new content of these two forms needs an atomless `P`.
  The form with explicit versions, `isDonsker_compClass_of_isDonsker_of_versions`, needs no
  lifting, and its non-vacuity example has an atomless `P`.
* **Real-valued versions.** For unbounded classes the book's version `ψ⁻¹ ∘ ρ(ψ ∘ f)` may take
  infinite values, and Theorem 2.3.18 as printed can fail (see
  `EmpiricalProcess.Donsker.SeparableVersion`). A Donsker class with bounded means is pointwise
  bounded, and the supremum `H` of `|g|` over the countable separant `𝓖` is a measurable finite
  function with `|ρ(arctan ∘ f)| ≤ ρ(arctan ∘ H) = arctan ∘ H < π/2` off a `P`-null set; so
  `tan ∘ ρ(arctan ∘ f)` is real and pointwise separable at the sample points almost surely.
* **Hypotheses.** As in the book, the members of the `𝓕ₗ` are measurable (the book's classes
  are classes of measurable functions, §2.1, p. 127); `‖P‖_{𝓕ₗ} < ∞` is the bound `|Pf| ≤ Mₗ`.
  The versions need not be measurable, and `f ↦ f̃` need not be a bijection (the book, p. 180,
  asks for both). `ConsistentLiftingExistence` is the library's form for all probability spaces
  (Proposition 2.3.17 is stated for complete ones). As in the library's other forms, (2.10.7)
  holds with a constant `K` (the book: `K = 1`) and `φ` is measurable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### Real pointwise separable versions of pointwise bounded classes -/

section Versions

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- A class with finite `L_r(P)`-nets inside it is separable in `L_r(P)`. -/
theorem isSeparableLp_of_net {r : ℝ≥0∞} {𝓕 : Set (𝒳 → ℝ)}
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) r P < ENNReal.ofReal ε) :
    IsSeparableLp P r 𝓕 := by
  choose S hS hSnet using fun m : ℕ => hnet (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨⋃ m, (S m : Set (𝒳 → ℝ)), iUnion_subset hS,
    countable_iUnion fun m => (S m).countable_toSet, fun f hf ε hε => ?_⟩
  obtain ⟨δ, -, h0δ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ : 0 < δ := ENNReal.ofReal_pos.1 h0δ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨g, hgS, hfg⟩ := hSnet m f hf
  refine ⟨g, mem_iUnion.2 ⟨m, hgS⟩, ?_⟩
  rw [eLpNorm_sub_comm]
  exact hfg.trans (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hm.le) hδε)

variable [IsProbabilityMeasure P] {ρ : (𝒳 → ℝ) → 𝒳 → ℝ}
  {ρn : ∀ n : ℕ, ((Fin n → 𝒳) → ℝ) → (Fin n → 𝒳) → ℝ}

/-- **Theorem 2.3.18 with a real-valued version, for pointwise bounded classes** (van der Vaart
and Wellner (2023), p. 182, relative to `L₂(P)`): let `ρ` be a consistent lifting of `P` and `𝓕`
a class of measurable functions, separable in `L₂(P)` and pointwise bounded. Then the version
`f̃ = tan ∘ ρ(arctan ∘ f)` (`liftingVersion`) agrees with `f` `P`-almost everywhere, and the class
of versions is pointwise separable (`IsPointwiseSeparable`, p. 180). -/
theorem IsConsistentLifting.isPointwiseSeparable_liftingVersion
    (hρ : IsConsistentLifting P ρ ρn) {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : IsSeparableLp P 2 𝓕)
    (hm : ∀ f ∈ 𝓕, Measurable f) (hb : ∀ z, ∃ b : ℝ, ∀ f ∈ 𝓕, |f z| ≤ b) :
    (∀ f ∈ 𝓕, liftingVersion ρ f =ᵐ[P] f) ∧
      ∃ 𝓒, IsPointwiseSeparable P (liftingVersion ρ '' 𝓕) 𝓒 := by
  obtain ⟨hae, -, 𝓖, h𝓖𝓕, h𝓖c, h𝓖⟩ :=
    hρ.exists_countable_tendsto_liftingVersion h𝓕 fun f hf => (hm f hf).aestronglyMeasurable
  choose b hb using hb
  -- a measurable finite envelope of the countable separant
  set H : 𝒳 → ℝ := fun z => (⨆ g ∈ 𝓖, ‖g z‖ₑ).toReal
  have hHm : Measurable H :=
    (Measurable.biSup _ h𝓖c fun g hg => (hm g (h𝓖𝓕 hg)).eNorm).ennreal_toReal
  have hgH : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ H z := by
    intro g hg z
    have hne : (⨆ g ∈ 𝓖, ‖g z‖ₑ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := b z)) (iSup₂_le fun g' hg' => ?_)
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hb z g' (h𝓖𝓕 hg'))
    rw [← Real.norm_eq_abs, ← toReal_eNorm]
    exact ENNReal.toReal_mono hne (le_iSup₂_of_le g hg le_rfl)
  set A : 𝒳 → ℝ := fun z => Real.arctan (H z)
  have hAL : MemLp A ∞ P := memLp_top_arctan_comp hHm.aestronglyMeasurable
  have hT : ∀ f ∈ 𝓕, MemLp (fun z => Real.arctan (f z)) ∞ P := fun f hf =>
    memLp_top_arctan_comp (hm f hf).aestronglyMeasurable
  -- `|ρ(arctan ∘ g)| ≤ ρ A` everywhere, for `g` in the separant
  have hle : ∀ g ∈ 𝓖, ∀ z, |ρ (fun y => Real.arctan (g y)) z| ≤ ρ A z := by
    intro g hg z
    have hTg := hT g (h𝓖𝓕 hg)
    have h1 : ρ (fun y => Real.arctan (g y)) ≤ ρ A :=
      hρ.isLifting.mono hTg hAL (Eventually.of_forall fun y =>
        Real.arctan_strictMono.monotone ((le_abs_self _).trans (hgH g hg y)))
    have h2 : ρ (-A) ≤ ρ (fun y => Real.arctan (g y)) :=
      hρ.isLifting.mono hAL.neg hTg (Eventually.of_forall fun y => by
        show -Real.arctan (H y) ≤ Real.arctan (g y)
        rw [← Real.arctan_neg]
        exact Real.arctan_strictMono.monotone (neg_le_of_abs_le (hgH g hg y)))
    rw [hρ.isLifting.map_neg hAL] at h2
    exact abs_le.2 ⟨by simpa using h2 z, h1 z⟩
  have hAae : ρ A =ᵐ[P] A := hρ.isLifting.ae_eq hAL
  refine ⟨hae, liftingVersion ρ '' 𝓖, image_mono h𝓖𝓕, h𝓖c.image _, fun n => ?_⟩
  have hgood : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ k, ρ A (x k) = A (x k) :=
    ae_all_iff.2 fun k =>
      (measurePreserving_eval (fun _ : Fin n => P) k).quasiMeasurePreserving.ae hAae
  refine ⟨_, ae_iff.1 ((h𝓖 n).and hgood), fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := not_not.1 hy
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg𝓖, hgL, hgv⟩ := hy1 f hf
  refine ⟨fun m => liftingVersion ρ (g m), fun m => mem_image_of_mem _ (hg𝓖 m), ?_,
    fun k => (hgv k).2 ?_⟩
  · refine hgL.congr fun m => (eLpNorm_congr_ae ?_).symm
    exact (hae _ (h𝓖𝓕 (hg𝓖 m))).sub (hae f hf)
  · have hlim : |ρ (fun z => Real.arctan (f z)) (y k)| ≤ ρ A (y k) :=
      le_of_tendsto' ((continuous_abs.tendsto _).comp (hgv k).1) fun m => hle _ (hg𝓖 m) (y k)
    rw [hy2 k] at hlim
    exact hlim.trans_lt (Real.arctan_lt_pi_div_two _)

/-- **Real pointwise separable versions of Donsker classes** from a consistent lifting: a Donsker
class of measurable functions with bounded means is separable in `L₂(P)` (its finite `L₂(P)`-nets)
and pointwise bounded (pointwise centered boundedness and bounded means). -/
theorem IsConsistentLifting.isPointwiseSeparable_liftingVersion_of_isDonsker
    (hρ : IsConsistentLifting P ρ ρn) {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    (∀ f ∈ 𝓕, liftingVersion ρ f =ᵐ[P] f) ∧
      ∃ 𝓒, IsPointwiseSeparable P (liftingVersion ρ '' 𝓕) 𝓒 := by
  refine hρ.isPointwiseSeparable_liftingVersion
    (isSeparableLp_of_net (hD.isDonskerL2' hm hM).2.1) hm fun z => ?_
  obtain ⟨c, hc⟩ := hD.1 z
  refine ⟨c + M, fun f hf => ?_⟩
  have h1 : |f z - ∫ x, f x ∂P| ≤ c := hc (mem_range_self (⟨f, hf⟩ : 𝓕))
  calc |f z| = |(f z - ∫ x, f x ∂P) + ∫ x, f x ∂P| := by rw [sub_add_cancel]
    _ ≤ |f z - ∫ x, f x ∂P| + |∫ x, f x ∂P| := abs_add_le _ _
    _ ≤ c + M := add_le_add h1 (hM f hf)

/-- **Approximation through a pointwise separable version.** Let `ψ f = f` `P`-almost everywhere
for `f ∈ 𝓕`, and let `ψ '' 𝓕` be pointwise separable with separant `𝓒`. Off a `Pⁿ`-null set of
samples `y`, every `f ∈ 𝓕` is the `L₂(P)` limit of members `dₘ` of the countable class
`preimageChoice 𝓕 ψ '' 𝓒 ⊆ 𝓕` with `dₘ(yᵢ) → (ψ f)(yᵢ)` for all `i`. -/
theorem exists_null_forall_approx_of_isPointwiseSeparable {𝓕 𝓒 : Set (𝒳 → ℝ)}
    {ψ : (𝒳 → ℝ) → 𝒳 → ℝ} (hψ : ∀ f ∈ 𝓕, ψ f =ᵐ[P] f)
    (hsep : IsPointwiseSeparable P (ψ '' 𝓕) 𝓒) (n : ℕ) :
    ∃ N : Set (Fin n → 𝒳), Measure.pi (fun _ : Fin n => P) N = 0 ∧ ∀ y ∉ N, ∀ f ∈ 𝓕,
      ∃ d : ℕ → 𝒳 → ℝ, (∀ m, d m ∈ preimageChoice 𝓕 ψ '' 𝓒) ∧
        Tendsto (fun m => eLpNorm (d m - f) 2 P) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun m => d m (y i)) atTop (𝓝 (ψ f (y i))) := by
  obtain ⟨h𝓒, h𝓒c, hN⟩ := hsep
  obtain ⟨N, hN0, hNp⟩ := hN n
  set pre := preimageChoice 𝓕 ψ
  have hpre : ∀ c ∈ 𝓒, pre c ∈ 𝓕 ∧ ψ (pre c) = c := fun c hc => preimageChoice_spec (h𝓒 hc)
  have hpre_ae : ∀ c ∈ 𝓒, pre c =ᵐ[P] c := fun c hc => by
    have := hψ _ (hpre c hc).1
    rw [(hpre c hc).2] at this
    exact this.symm
  set Z : Set (Fin n → 𝒳) := ⋃ i : Fin n, ⋃ c ∈ 𝓒, Function.eval i ⁻¹' {z | pre c z ≠ c z}
  have hZ : Measure.pi (fun _ : Fin n => P) Z = 0 := by
    refine measure_iUnion_null fun i => (measure_biUnion_null_iff h𝓒c).2 fun c hc => ?_
    exact Measure.pi_eval_preimage_null _ (ae_iff.1 (hpre_ae c hc))
  refine ⟨N ∪ Z, measure_union_null hN0 hZ, fun y hy f hf => ?_⟩
  simp only [mem_union, not_or] at hy
  obtain ⟨c, hc𝓒, hcL, hcp⟩ := hNp y hy.1 (ψ f) (mem_image_of_mem _ hf)
  have hval : ∀ m i, pre (c m) (y i) = c m (y i) := fun m i => by
    by_contra h
    exact hy.2 (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨c m, hc𝓒 m, h⟩⟩)
  refine ⟨fun m => pre (c m), fun m => mem_image_of_mem _ (hc𝓒 m), ?_, fun i => ?_⟩
  · exact hcL.congr fun m => eLpNorm_congr_ae ((hpre_ae _ (hc𝓒 m)).symm.sub (hψ f hf))
  · simp_rw [hval _ i]
    exact hcp i

end Versions

/-! ### Composition classes -/

section Composition

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]
  {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [Fintype ι] in
/-- `|Pc| ≤ ‖c‖_{P,2}` under a probability measure. -/
theorem abs_integral_le_toReal_eLpNorm_two {c : 𝒳 → ℝ} (hc : MemLp c 2 P) :
    |∫ x, c x ∂P| ≤ (eLpNorm c 2 P).toReal := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_eNorm hc.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable]
  exact ENNReal.toReal_mono hc.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

omit [IsProbabilityMeasure P] in
/-- Pointwise centered boundedness of `φ∘(𝓖₁, …, 𝓖ₖ)` from that of the `𝓖ₗ`, bounded means of the
`𝓖ₗ` and bounded means of `φ∘𝓖`, under (2.10.7). -/
theorem IsLipschitzComp.isPointwiseCenteredBounded_compClass {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖)
    (hB : ∀ l, IsPointwiseCenteredBounded P (𝓖 l)) {M : ι → ℝ}
    (hM : ∀ l, ∀ f ∈ 𝓖 l, |∫ x, f x ∂P| ≤ M l) {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖)
    {B : ℝ} (hBc : ∀ c ∈ compClass φ 𝓖, |∫ x, c x ∂P| ≤ B) :
    IsPointwiseCenteredBounded P (compClass φ 𝓖) := by
  intro z
  choose b hb using fun l => hB l z
  refine ⟨|φ (fun l => f₀ l z)| + √K * ∑ l, (b l + M l + |f₀ l z|) + B, ?_⟩
  rintro _ ⟨⟨c, hc⟩, rfl⟩
  obtain ⟨f, hf, rfl⟩ := hc
  have h1 := hφ.abs_le hf₀ hf z
  have h2 : ∀ l, |f l z - f₀ l z| ≤ b l + M l + |f₀ l z| := fun l => by
    have hfl := hf l (mem_univ l)
    have h3 : |f l z - ∫ x, f l x ∂P| ≤ b l := hb l (mem_range_self (⟨f l, hfl⟩ : 𝓖 l))
    have h4 := hM l (f l) hfl
    calc |f l z - f₀ l z| ≤ |f l z| + |f₀ l z| := abs_sub _ _
      _ = |(f l z - ∫ x, f l x ∂P) + ∫ x, f l x ∂P| + |f₀ l z| := by rw [sub_add_cancel]
      _ ≤ |f l z - ∫ x, f l x ∂P| + |∫ x, f l x ∂P| + |f₀ l z| := by
          gcongr; exact abs_add_le _ _
      _ ≤ b l + M l + |f₀ l z| := by gcongr
  have h5 : √K * ∑ l, |f l z - f₀ l z| ≤ √K * ∑ l, (b l + M l + |f₀ l z|) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => h2 l) (Real.sqrt_nonneg _)
  have h6 := hBc _ ⟨f, hf, rfl⟩
  calc |(fun x => φ fun i => f i x) z - ∫ x, (fun x => φ fun i => f i x) x ∂P|
      ≤ |φ (fun i => f i z)| + |∫ x, φ (fun i => f i x) ∂P| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **The comparison at a fixed sample** behind the last step of the proof of Theorem 2.10.8
(p. 289). Let `f, g ∈ 𝓖₁ × ⋯ × 𝓖ₖ` and let `dₘ, eₘ ∈ 𝓖₁ × ⋯ × 𝓖ₖ` converge to `f, g` in `L₂(P)`
coordinatewise, with `dₘₗ(yᵢ) → uₗᵢ` and `eₘₗ(yᵢ) → vₗᵢ` at the sample points. If
`‖φ∘f − φ∘g‖_{P,2} < δ`, `|𝔾ₙ(φ∘f − φ∘g)| > x` and
`√K ∑ₗ n^{-1/2} ∑ᵢ (|fₗ(yᵢ) − uₗᵢ| + |gₗ(yᵢ) − vₗᵢ|) < x/2`, then some `m` has
`‖φ∘dₘ − φ∘eₘ‖_{P,2} < δ` and `|𝔾ₙ(φ∘dₘ − φ∘eₘ)| > x/2`. -/
theorem IsLipschitzComp.exists_approx_pair {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ) (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f)
    (hC2 : ∀ c ∈ compClass φ 𝓖, MemLp c 2 P) {f g : ι → 𝒳 → ℝ} (hf : f ∈ Set.pi univ 𝓖)
    (hg : g ∈ Set.pi univ 𝓖) {d e : ℕ → ι → 𝒳 → ℝ} (hd : ∀ m, d m ∈ Set.pi univ 𝓖)
    (he : ∀ m, e m ∈ Set.pi univ 𝓖)
    (hdL : ∀ l, Tendsto (fun m => eLpNorm (d m l - f l) 2 P) atTop (𝓝 0))
    (heL : ∀ l, Tendsto (fun m => eLpNorm (e m l - g l) 2 P) atTop (𝓝 0))
    {n : ℕ} (y : Fin n → 𝒳) {u v : ι → Fin n → ℝ}
    (hdp : ∀ l i, Tendsto (fun m => d m l (y i)) atTop (𝓝 (u l i)))
    (hep : ∀ l i, Tendsto (fun m => e m l (y i)) atTop (𝓝 (v l i))) {δ x : ℝ}
    (hδ : eLpNorm ((fun z => φ fun l => f l z) - fun z => φ fun l => g l z) 2 P <
      ENNReal.ofReal δ)
    (hx : x < |empProc P ((fun z => φ fun l => f l z) - fun z => φ fun l => g l z) y|)
    (hgap : √K * ∑ l, (√(n : ℝ))⁻¹ * ∑ i, (|f l (y i) - u l i| + |g l (y i) - v l i|) <
      x / 2) :
    ∃ m, eLpNorm ((fun z => φ fun l => d m l z) - fun z => φ fun l => e m l z) 2 P <
        ENNReal.ofReal δ ∧
      x / 2 < |empProc P ((fun z => φ fun l => d m l z) - fun z => φ fun l => e m l z) y| := by
  set F : 𝒳 → ℝ := fun z => φ fun l => f l z
  set G : 𝒳 → ℝ := fun z => φ fun l => g l z
  set D : ℕ → 𝒳 → ℝ := fun m z => φ fun l => d m l z
  set E : ℕ → 𝒳 → ℝ := fun m z => φ fun l => e m l z
  have hFm : Measurable F := measurable_of_mem_compClass hφm hm _ ⟨f, hf, rfl⟩
  have hGm : Measurable G := measurable_of_mem_compClass hφm hm _ ⟨g, hg, rfl⟩
  have hDm : ∀ m, Measurable (D m) := fun m =>
    measurable_of_mem_compClass hφm hm _ ⟨d m, hd m, rfl⟩
  have hEm : ∀ m, Measurable (E m) := fun m =>
    measurable_of_mem_compClass hφm hm _ ⟨e m, he m, rfl⟩
  -- `L₂(P)` convergence of the compositions
  have hcomp : ∀ {a : ℕ → ι → 𝒳 → ℝ} {b : ι → 𝒳 → ℝ}, (∀ m, a m ∈ Set.pi univ 𝓖) →
      b ∈ Set.pi univ 𝓖 → (∀ l, Tendsto (fun m => eLpNorm (a m l - b l) 2 P) atTop (𝓝 0)) →
      Tendsto (fun m => eLpNorm ((fun z => φ fun l => a m l z) - fun z => φ fun l => b l z) 2 P)
        atTop (𝓝 0) := by
    intro a b ha hb haL
    have hsum : Tendsto (fun m => ENNReal.ofReal √K * ∑ l, eLpNorm (a m l - b l) 2 P) atTop
        (𝓝 (ENNReal.ofReal √K * ∑ _l : ι, (0 : ℝ≥0∞))) :=
      ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun l _ => haL l)
        (Or.inr ENNReal.ofReal_ne_top)
    rw [Finset.sum_const_zero, mul_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun m => hφ.eLpNorm_sub_le hφm hm one_le_two (ha m) hb
  have hDF := hcomp hd hf hdL
  have hEG := hcomp he hg heL
  -- eventually `‖φ∘dₘ − φ∘eₘ‖_{P,2} < δ`
  have hev1 : ∀ᶠ m in atTop, eLpNorm (D m - E m) 2 P < ENNReal.ofReal δ := by
    have hlim : Tendsto (fun m => eLpNorm (D m - F) 2 P + eLpNorm (F - G) 2 P +
        eLpNorm (E m - G) 2 P) atTop (𝓝 (0 + eLpNorm (F - G) 2 P + 0)) :=
      (hDF.add tendsto_const_nhds).add hEG
    rw [zero_add, add_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 _ hδ] with m hm
    refine lt_of_le_of_lt ?_ hm
    have heq : D m - E m = (D m - F) + (F - G) - (E m - G) := by abel
    rw [heq]
    refine (MeasureTheory.eLpNorm_sub_le one_le_two).trans ?_
    gcongr
    exact MeasureTheory.eLpNorm_add_le one_le_two
  -- the means converge
  have hint : Tendsto (fun m => ∫ z, (D m - E m) z ∂P) atTop (𝓝 (∫ z, (F - G) z ∂P)) := by
    refine tendsto_integral_of_eLpNorm_two (fun m => (hC2 _ ⟨d m, hd m, rfl⟩).sub
      (hC2 _ ⟨e m, he m, rfl⟩)) ((hC2 _ ⟨f, hf, rfl⟩).sub (hC2 _ ⟨g, hg, rfl⟩)) ?_
    have hlim : Tendsto (fun m => eLpNorm (D m - F) 2 P + eLpNorm (E m - G) 2 P) atTop
        (𝓝 (0 + 0)) := hDF.add hEG
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun m => ?_
    have heq : D m - E m - (F - G) = (D m - F) - (E m - G) := by abel
    rw [heq]
    exact MeasureTheory.eLpNorm_sub_le one_le_two
  -- the error at the sample
  have hsq : 0 ≤ (√(n : ℝ))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  set V : ℕ → ℝ := fun m => √K * ∑ l, (√(n : ℝ))⁻¹ * ∑ i,
      (|f l (y i) - d m l (y i)| + |g l (y i) - e m l (y i)|) +
    (√(n : ℝ))⁻¹ * (n * |∫ z, (F - G) z ∂P - ∫ z, (D m - E m) z ∂P|) with hV
  have hVlim : Tendsto V atTop (𝓝 (√K * ∑ l, (√(n : ℝ))⁻¹ * ∑ i,
      (|f l (y i) - u l i| + |g l (y i) - v l i|) +
      (√(n : ℝ))⁻¹ * (n * |∫ z, (F - G) z ∂P - ∫ z, (F - G) z ∂P|))) := by
    refine Tendsto.add (Tendsto.const_mul _ (tendsto_finsetSum _ fun l _ =>
      Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ =>
        ((tendsto_const_nhds.sub (hdp l i)).abs).add ((tendsto_const_nhds.sub (hep l i)).abs))))
      (Tendsto.const_mul _ (Tendsto.const_mul _ (tendsto_const_nhds.sub hint).abs))
  have hV2 : √K * ∑ l, (√(n : ℝ))⁻¹ * ∑ i, (|f l (y i) - u l i| + |g l (y i) - v l i|) +
      (√(n : ℝ))⁻¹ * (n * |∫ z, (F - G) z ∂P - ∫ z, (F - G) z ∂P|) < x / 2 := by
    simp only [sub_self, abs_zero, mul_zero, add_zero]
    exact hgap
  have hev2 : ∀ᶠ m in atTop, V m < x / 2 := (tendsto_order.1 hVlim).2 _ hV2
  -- `|𝔾ₙ h₁| ≤ |𝔾ₙ h₂| + n^{-1/2}(∑ᵢ |h₁(yᵢ) − h₂(yᵢ)| + n |P h₁ − P h₂|)`
  have halg : ∀ h₁ h₂ : 𝒳 → ℝ, |empProc P h₁ y| ≤ |empProc P h₂ y| +
      (√(n : ℝ))⁻¹ * (∑ i, |h₁ (y i) - h₂ (y i)| + n * |∫ z, h₁ z ∂P - ∫ z, h₂ z ∂P|) := by
    intro h₁ h₂
    have heq : empProc P h₁ y = empProc P h₂ y + (√(n : ℝ))⁻¹ *
        ∑ i, ((h₁ (y i) - h₂ (y i)) - (∫ z, h₁ z ∂P - ∫ z, h₂ z ∂P)) := by
      simp only [empProc]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hsq]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hsq
    calc ∑ i, |(h₁ (y i) - h₂ (y i)) - (∫ z, h₁ z ∂P - ∫ z, h₂ z ∂P)|
        ≤ ∑ i, (|h₁ (y i) - h₂ (y i)| + |∫ z, h₁ z ∂P - ∫ z, h₂ z ∂P|) :=
          Finset.sum_le_sum fun i _ => abs_sub _ _
      _ = ∑ i, |h₁ (y i) - h₂ (y i)| + n * |∫ z, h₁ z ∂P - ∫ z, h₂ z ∂P| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  -- the pointwise Lipschitz bound
  have hpt : ∀ m i, |(F - G) (y i) - (D m - E m) (y i)| ≤
      √K * ∑ l, (|f l (y i) - d m l (y i)| + |g l (y i) - e m l (y i)|) := by
    intro m i
    have h1 := hφ.abs_sub_le hf (hd m) (y i)
    have h2 := hφ.abs_sub_le hg (he m) (y i)
    rw [Finset.sum_add_distrib, mul_add]
    calc |(F - G) (y i) - (D m - E m) (y i)| =
          |(F (y i) - D m (y i)) - (G (y i) - E m (y i))| := by
          simp only [Pi.sub_apply]; ring_nf
      _ ≤ |F (y i) - D m (y i)| + |G (y i) - E m (y i)| := abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  have hW : ∀ m, (√(n : ℝ))⁻¹ * (∑ i, |(F - G) (y i) - (D m - E m) (y i)| +
      n * |∫ z, (F - G) z ∂P - ∫ z, (D m - E m) z ∂P|) ≤ V m := by
    intro m
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    calc (√(n : ℝ))⁻¹ * ∑ i, |(F - G) (y i) - (D m - E m) (y i)|
        ≤ (√(n : ℝ))⁻¹ * ∑ i, √K *
          ∑ l, (|f l (y i) - d m l (y i)| + |g l (y i) - e m l (y i)|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt m i) hsq
      _ = √K * ∑ l, (√(n : ℝ))⁻¹ * ∑ i,
          (|f l (y i) - d m l (y i)| + |g l (y i) - e m l (y i)|) := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm]
          ring
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  refine ⟨m, hm1, ?_⟩
  have h := halg (F - G) (D m - E m)
  have h' := hW m
  linarith

end Composition

/-! ### Theorem 2.10.8 without measurability of the class -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]
  {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- Members of `φ∘(𝓖₁, …, 𝓖ₖ)` are in `L₂(P)` and have bounded means, when the `𝓖ₗ` are
`L₂(P)`-Donsker and one member of `φ∘𝓖` is in `L₂(P)`. -/
theorem IsLipschitzComp.memLp_and_exists_abs_integral_le {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) (hD : ∀ l, IsDonskerL2 P (𝓖 l))
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖)
    (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    (∀ c ∈ compClass φ 𝓖, MemLp c 2 P) ∧ ∃ B : ℝ, ∀ c ∈ compClass φ 𝓖, |∫ x, c x ∂P| ≤ B := by
  have hC2 := hφ.memLp hφm hm (fun l => (hD l).1) hf₀ h0
  obtain ⟨B, hB0, hB⟩ := exists_eLpNorm_le_of_net hC2 fun ε hε =>
    hφ.exists_finset_net hφm hm one_le_two (fun l => (hD l).2.1) hε
  exact ⟨hC2, B, fun c hc => (abs_integral_le_toReal_eLpNorm_two (hC2 c hc)).trans
    (ENNReal.toReal_le_of_le_ofReal hB0 (hB c hc))⟩

/-- **Asymptotic equicontinuity of `φ∘(𝓕₁, …, 𝓕ₖ)` through versions** (the last paragraph of the
proof of Theorem 2.10.8, p. 289, with Theorem 2.3.15, p. 180): if each Donsker class `𝓖ₗ` has a
pointwise separable version, then `φ∘𝓖` is `L₂(P)`-Donsker. -/
theorem IsLipschitzComp.isDonskerL2_compClass_of_versions {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonsker P (𝓖 l)) (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {M : ι → ℝ}
    (hM : ∀ l, ∀ f ∈ 𝓖 l, |∫ x, f x ∂P| ≤ M l) {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖)
    (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) {ψ : ι → (𝒳 → ℝ) → 𝒳 → ℝ}
    (hψ : ∀ l, ∀ f ∈ 𝓖 l, ψ l f =ᵐ[P] f) {𝓒 : ι → Set (𝒳 → ℝ)}
    (hsep : ∀ l, IsPointwiseSeparable P (ψ l '' 𝓖 l) (𝓒 l)) :
    IsDonskerL2 P (compClass φ 𝓖) := by
  classical
  have hL2 : ∀ l, IsDonskerL2 P (𝓖 l) := fun l => (hD l).isDonskerL2' (hm l) (hM l)
  obtain ⟨hC2, B, hB⟩ := hφ.memLp_and_exists_abs_integral_le hφm hm hL2 hf₀ h0
  -- the countable subclasses `𝓓ₗ ⊆ 𝓖ₗ` whose versions are the separants
  set 𝓓 : ι → Set (𝒳 → ℝ) := fun l => preimageChoice (𝓖 l) (ψ l) '' 𝓒 l
  have h𝓓𝓖 : ∀ l, 𝓓 l ⊆ 𝓖 l := by
    rintro l _ ⟨c, hc, rfl⟩
    exact (preimageChoice_spec ((hsep l).1 hc)).1
  have h𝓓c : ∀ l, (𝓓 l).Countable := fun l => (hsep l).2.1.image _
  choose N hN0 hN using fun l n =>
    exists_null_forall_approx_of_isPointwiseSeparable (hψ l) (hsep l) n
  have h𝓓ne : ∀ l, (𝓓 l).Nonempty := by
    intro l
    obtain ⟨y, hy⟩ : ∃ y, y ∉ N l 0 := by
      by_contra! h
      have hu : N l 0 = univ := eq_univ_of_forall h
      have h1 := hN0 l 0
      rw [hu, measure_univ] at h1
      exact one_ne_zero h1
    obtain ⟨d, hd, -⟩ := hN l 0 y hy (f₀ l) (hf₀ l (mem_univ l))
    exact ⟨d 0, hd 0⟩
  choose g₀ hg₀ using h𝓓ne
  have hg₀pi : g₀ ∈ Set.pi univ 𝓓 := fun l _ => hg₀ l
  have hm𝓓 : ∀ l, ∀ f ∈ 𝓓 l, Measurable f := fun l f hf => hm l f (h𝓓𝓖 l hf)
  have hsub : compClass φ 𝓓 ⊆ compClass φ 𝓖 := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, fun l _ => h𝓓𝓖 l (hf l (mem_univ l)), rfl⟩
  -- the countable case of Theorem 2.10.8
  have hD𝓓 : IsDonsker P (compClass φ 𝓓) :=
    isDonsker_compClass_of_isDonsker_of_countable (hφ.mono_classes h𝓓𝓖) hφm
      (fun l => (hD l).mono (h𝓓𝓖 l)) h𝓓c hm𝓓 (fun l f hf => hM l f (h𝓓𝓖 l hf)) hg₀pi
      (hC2 _ (hsub ⟨g₀, hg₀pi, rfl⟩))
  have hL𝓓 : IsDonskerL2 P (compClass φ 𝓓) :=
    hD𝓓.isDonskerL2' (measurable_of_mem_compClass hφm hm𝓓) fun c hc => hB c (hsub hc)
  refine ⟨hC2, fun ε hε => hφ.exists_finset_net hφm hm one_le_two (fun l => (hL2 l).2.1) hε,
    fun x hx η hη => ?_⟩
  obtain ⟨δ, hδ, hev𝓓⟩ := hL𝓓.2.2 (x / 2) (half_pos hx) (η / 2) (ENNReal.half_pos hη.ne')
  refine ⟨δ, hδ, ?_⟩
  set t : ℝ := x / (4 * (√K * Fintype.card ι + 1)) with ht
  have hc0 : 0 < √K * Fintype.card ι + 1 := by positivity
  have ht0 : 0 < t := div_pos hx (by positivity)
  -- Theorem 2.3.15: the version gaps vanish in outer probability
  have hgap : Tendsto (fun n => ∑ l, canonLaw P {ω | ∃ f ∈ 𝓖 l, t < versionGap (ψ l) n ω f})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun l _ =>
      tendsto_measure_lt_versionGap_of_isDonskerL2 (hL2 l) (hψ l) (hsep l) t ht0
    simpa using this
  filter_upwards [hev𝓓, (tendsto_order.1 hgap).2 _ (ENNReal.half_pos hη.ne')] with n hn1 hn2
  set Bad : Set (ℕ → 𝒳) := ⋃ l, {ω | (fun i : Fin n => canonSample i ω) ∈ N l n}
  have hBad0 : canonLaw P Bad = 0 := by
    refine measure_iUnion_null fun l => le_antisymm ((measure_sample_preimage_le (canonLaw P)
      canonSample measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
      n (N l n)).trans ?_) zero_le
    rw [map_canonSample P 0, hN0 l n]
  set Gap : Set (ℕ → 𝒳) := ⋃ l, {ω | ∃ f ∈ 𝓖 l, t < versionGap (ψ l) n ω f}
  have hGap_le : canonLaw P Gap ≤ η / 2 := (measure_iUnion_fintype_le _ _).trans hn2.le
  set E𝓓 : Set (ℕ → 𝒳) := {ω | ∃ f ∈ compClass φ 𝓓, ∃ g ∈ compClass φ 𝓓,
    eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x / 2 < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|}
  refine le_trans (measure_mono (t := E𝓓 ∪ Gap ∪ Bad) fun ω hω => ?_) ?_
  · obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, hfgδ, hfgx⟩ := hω
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hnE, hnG⟩, hnB⟩ := hcon
    have hyN : ∀ l, (fun i : Fin n => canonSample i ω) ∉ N l n := fun l h =>
      hnB (mem_iUnion.2 ⟨l, h⟩)
    have hsmall : ∀ l, ∀ h ∈ 𝓖 l, versionGap (ψ l) n ω h ≤ t := fun l h hh =>
      not_lt.1 fun hlt => hnG (mem_iUnion.2 ⟨l, h, hh, hlt⟩)
    choose d hd hdL hdp using fun l => hN l n _ (hyN l) (f l) (hf l (mem_univ l))
    choose e he heL hep using fun l => hN l n _ (hyN l) (g l) (hg l (mem_univ l))
    have hdpi : ∀ m, (fun l => d l m) ∈ Set.pi univ 𝓓 := fun m l _ => hd l m
    have hepi : ∀ m, (fun l => e l m) ∈ Set.pi univ 𝓓 := fun m l _ => he l m
    have hgap' : √K * ∑ l, (√(n : ℝ))⁻¹ * ∑ i : Fin n,
        (|f l (canonSample i ω) - ψ l (f l) (canonSample i ω)| +
          |g l (canonSample i ω) - ψ l (g l) (canonSample i ω)|) < x / 2 := by
      have h1 : ∀ l, (√(n : ℝ))⁻¹ * ∑ i : Fin n,
          (|f l (canonSample i ω) - ψ l (f l) (canonSample i ω)| +
            |g l (canonSample i ω) - ψ l (g l) (canonSample i ω)|) ≤ 2 * t := by
        intro l
        have h := add_le_add (hsmall l (f l) (hf l (mem_univ l)))
          (hsmall l (g l) (hg l (mem_univ l)))
        rw [versionGap, versionGap, ← mul_add, ← Finset.sum_add_distrib] at h
        linarith
      have h2 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      have h3 : (√K * Fintype.card ι + 1) * (2 * t) = x / 2 := by
        rw [ht]
        field_simp
        ring
      have h4 : (√K * Fintype.card ι + 1) * (2 * t) =
          √K * (Fintype.card ι * (2 * t)) + 2 * t := by ring
      have h5 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg K)
      linarith
    obtain ⟨m, hm1, hm2⟩ := hφ.exists_approx_pair hφm hm hC2 hf hg
      (d := fun m l => d l m) (e := fun m l => e l m)
      (fun m l _ => h𝓓𝓖 l (hd l m)) (fun m l _ => h𝓓𝓖 l (he l m)) hdL heL
      (fun i : Fin n => canonSample i ω) (u := fun l i => ψ l (f l) (canonSample i ω))
      (v := fun l i => ψ l (g l) (canonSample i ω)) hdp hep hfgδ hfgx hgap'
    exact hnE ⟨_, ⟨fun l => d l m, hdpi m, rfl⟩, _, ⟨fun l => e l m, hepi m, rfl⟩, hm1, hm2⟩
  · calc canonLaw P (E𝓓 ∪ Gap ∪ Bad) ≤ canonLaw P (E𝓓 ∪ Gap) + canonLaw P Bad :=
          measure_union_le _ _
      _ ≤ canonLaw P E𝓓 + canonLaw P Gap + 0 := by
          rw [hBad0]
          gcongr
          exact measure_union_le _ _
      _ ≤ η / 2 + η / 2 + 0 := by gcongr
      _ = η := by rw [add_zero, ENNReal.add_halves]

/-- **Theorem 2.10.8** (van der Vaart and Wellner (2023), p. 284) **through pointwise separable
versions** (p. 289): Donsker classes `𝓖₁, …, 𝓖ₖ` of measurable functions with bounded means, each
with a pointwise separable version, and `φ` satisfying (2.10.7) on `𝓖₁ × ⋯ × 𝓖ₖ` with one
square-integrable `φ∘f₀`, give a Donsker class `φ∘𝓖`. No countability or pointwise measurability
of the `𝓖ₗ` is assumed, and the versions need not be measurable. -/
theorem isDonsker_compClass_of_isDonsker_of_versions {K : ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ)
    (hD : ∀ l, IsDonsker P (𝓖 l)) (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {M : ι → ℝ}
    (hM : ∀ l, ∀ f ∈ 𝓖 l, |∫ x, f x ∂P| ≤ M l) {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖)
    (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) {ψ : ι → (𝒳 → ℝ) → 𝒳 → ℝ}
    (hψ : ∀ l, ∀ f ∈ 𝓖 l, ψ l f =ᵐ[P] f) {𝓒 : ι → Set (𝒳 → ℝ)}
    (hsep : ∀ l, IsPointwiseSeparable P (ψ l '' 𝓖 l) (𝓒 l)) :
    IsDonsker P (compClass φ 𝓖) := by
  obtain ⟨-, B, hB⟩ := hφ.memLp_and_exists_abs_integral_le hφm hm
    (fun l => (hD l).isDonskerL2' (hm l) (hM l)) hf₀ h0
  have hL := hφ.isDonskerL2_compClass_of_versions hφm hD hm hM hf₀ h0 hψ hsep
  exact hL.isDonsker_of_pointwiseCenteredBounded
    (hφ.isPointwiseCenteredBounded_compClass (fun l => (hD l).1) hM hf₀ hB)
    (measurable_of_mem_compClass hφm hm)

/-- **Theorem 2.10.8 for classes without measurability conditions** (van der Vaart and Wellner
(2023), p. 284, with the proof's last step on p. 289), given a consistent lifting of `P`
(Proposition 2.3.17, p. 182): Donsker classes `𝓖₁, …, 𝓖ₖ` of measurable functions with bounded
means and `φ` satisfying (2.10.7) on `𝓖₁ × ⋯ × 𝓖ₖ`, with one square-integrable `φ∘f₀`, give a
Donsker class `φ∘𝓖`. -/
theorem isDonsker_compClass_of_hasConsistentLifting (hP : HasConsistentLifting P) {K : ℝ}
    {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)} (hφ : IsLipschitzComp K φ 𝓖)
    (hφm : Measurable φ) (hD : ∀ l, IsDonsker P (𝓖 l)) (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f)
    {M : ι → ℝ} (hM : ∀ l, ∀ f ∈ 𝓖 l, |∫ x, f x ∂P| ≤ M l) {f₀ : ι → 𝒳 → ℝ}
    (hf₀ : f₀ ∈ Set.pi univ 𝓖) (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) := by
  obtain ⟨ρ, ρn, hρ⟩ := hP
  choose hψ 𝓒 hsep using fun l =>
    hρ.isPointwiseSeparable_liftingVersion_of_isDonsker (hD l) (hm l) (hM l)
  exact isDonsker_compClass_of_isDonsker_of_versions hφ hφm hD hm hM hf₀ h0
    (ψ := fun _ => liftingVersion ρ) hψ hsep

end Main

section Existence

universe u

/-- **Theorem 2.10.8 for classes without measurability conditions**, under the cited existence
of consistent liftings (Proposition 2.3.17, p. 182) for all probability spaces in the universe
of `𝒳`. -/
theorem isDonsker_compClass_general {𝒳 : Type u} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]
    (hT : ConsistentLiftingExistence.{u}) (P : Measure 𝒳)
    [IsProbabilityMeasure P] {K : ℝ} {φ : (ι → ℝ) → ℝ} {𝓖 : ι → Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K φ 𝓖) (hφm : Measurable φ) (hD : ∀ l, IsDonsker P (𝓖 l))
    (hm : ∀ l, ∀ f ∈ 𝓖 l, Measurable f) {M : ι → ℝ}
    (hM : ∀ l, ∀ f ∈ 𝓖 l, |∫ x, f x ∂P| ≤ M l) {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓖)
    (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓖) :=
  isDonsker_compClass_of_hasConsistentLifting (hT 𝒳 P) hφ hφm hD hm hM hf₀ h0

end Existence

/-! ### Non-vacuity: differences of half-value steps -/

section Examples

/-- The difference `φ(a) = a₀ − a₁` satisfies (2.10.7) with `K = 2`. -/
theorem isLipschitzComp_sub {𝒳 : Type*} (𝓕 : Fin 2 → Set (𝒳 → ℝ)) :
    IsLipschitzComp 2 (fun a : Fin 2 → ℝ => a 0 - a 1) 𝓕 := by
  intro f _ g _ x
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (f 0 x - g 0 x + (f 1 x - g 1 x))]

/-- The half-value step at `μ` vanishes on `(−∞, μ)`. -/
theorem halfStep_eq_zero_of_lt {μ x : ℝ} (h : x < μ) : halfStep μ x = 0 := by
  simp [halfStep, Set.indicator_of_notMem (show x ∉ Set.Ioi μ from not_lt.2 h.le),
    Set.indicator_of_notMem (show x ∉ Set.Ici μ from not_le.2 h)]

/-- The half-value step at `μ` is `1` on `(μ, ∞)`. -/
theorem halfStep_eq_one_of_gt {μ x : ℝ} (h : μ < x) : halfStep μ x = 1 := by
  simp [halfStep, Set.indicator_of_mem (show x ∈ Set.Ioi μ from h),
    Set.indicator_of_mem (show x ∈ Set.Ici μ from h.le)]

/-- The half-value steps take values in `[0, 1]`. -/
theorem abs_halfStep_le_one (μ x : ℝ) : |halfStep μ x| ≤ 1 := by
  rcases lt_trichotomy x μ with h | rfl | h
  · rw [halfStep_eq_zero_of_lt h]; norm_num
  · rw [halfStep_self]; norm_num [abs_of_pos]
  · rw [halfStep_eq_one_of_gt h]; norm_num

/-- **The half-value steps are not pointwise measurable** (Example 2.3.4, p. 174): a countable
subclass has countably many jump points, and at a point `y` outside them the value `1/2` of the
step at `y` is not a limit of the values `0, 1` of the members of the subclass. -/
theorem not_isPointwiseMeasurable_halfStepClass : ¬ IsPointwiseMeasurable halfStepClass := by
  rintro ⟨-, 𝓖, h𝓖, h𝓖c, happrox⟩
  choose μg hμg using fun g : 𝓖 => h𝓖 g.2
  have : Countable 𝓖 := h𝓖c.to_subtype
  obtain ⟨y, hy⟩ : (Set.range μg)ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    have hc := Set.countable_range μg
    rw [h] at hc
    exact Set.not_countable_univ hc
  obtain ⟨g, hg, hlim⟩ := happrox (halfStep y) ⟨y, rfl⟩
  have hlim0 := hlim y
  rw [halfStep_self] at hlim0
  have hval : ∀ m, g m y = 0 ∨ g m y = 1 := by
    intro m
    have hgm : halfStep (μg ⟨g m, hg m⟩) = g m := hμg ⟨g m, hg m⟩
    have hne : y ≠ μg ⟨g m, hg m⟩ := fun h => hy ⟨_, h.symm⟩
    rw [← hgm]
    exact halfStep_of_ne hne
  obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.1 hlim0) (1 / 4) (by norm_num)).exists
  rw [Real.dist_eq] at hm
  rcases hval m with h | h <;> rw [h] at hm <;> norm_num [abs_of_pos, abs_of_neg] at hm

/-- The half-value steps are not countable. -/
theorem not_countable_halfStepClass : ¬ halfStepClass.Countable := fun h =>
  not_isPointwiseMeasurable_halfStepClass (isPointwiseMeasurable_of_countable h (by
    rintro _ ⟨μ, rfl⟩
    exact measurable_halfStep μ))

/-- **Non-vacuity of `isDonsker_compClass_of_isDonsker_of_versions`.** For every atomless law
`P` on `ℝ`, the differences `{halfStep μ − halfStep ν}` of half-value steps form a Donsker class,
by the theorem with the version `f ↦ 1{f = 1}` (the right-continuous step `1_{(μ, ∞)}` for
`f = halfStep μ`) and the steps at rational points as separant. The half-value steps are neither
countable nor pointwise measurable nor pointwise separable, so the countable and pointwise
measurable forms of Theorem 2.10.8 (`isDonsker_compClass_of_isDonsker_of_countable`,
`isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable_of_bdd`) do not apply. The conclusion
itself also follows from `IsDonsker.linearImage` and `isDonsker_halfStepClass`. -/
theorem isDonsker_compClass_sub_halfStepClass (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ x, P {x} = 0) :
    IsDonsker P (compClass (fun a : Fin 2 → ℝ => a 0 - a 1) fun _ => halfStepClass) ∧
      ¬ halfStepClass.Countable ∧ ¬ IsPointwiseMeasurable halfStepClass ∧
      ∀ 𝓖, ¬ IsPointwiseSeparable P halfStepClass 𝓖 := by
  refine ⟨?_, not_countable_halfStepClass, not_isPointwiseMeasurable_halfStepClass,
    not_isPointwiseSeparable_halfStepClass P hP⟩
  set ψ : (ℝ → ℝ) → ℝ → ℝ := fun f x => if f x = 1 then 1 else 0 with hψdef
  have hψstep : ∀ μ, ψ (halfStep μ) = fun x => if μ < x then 1 else 0 := by
    intro μ
    funext x
    simp only [hψdef]
    rcases lt_trichotomy x μ with h | rfl | h
    · rw [halfStep_eq_zero_of_lt h]
      simp [not_lt.2 h.le]
    · rw [halfStep_self]
      norm_num
    · rw [halfStep_eq_one_of_gt h]
      simp [h]
  have hstepm : ∀ μ : ℝ, Measurable fun x : ℝ => if μ < x then (1 : ℝ) else 0 := fun μ =>
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hm : ∀ f ∈ halfStepClass, Measurable f := by
    rintro _ ⟨μ, rfl⟩
    exact measurable_halfStep μ
  -- the version agrees with the step off the jump point
  have hψae : ∀ f ∈ halfStepClass, ψ f =ᵐ[P] f := by
    rintro _ ⟨μ, rfl⟩
    refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (hP μ))
    by_contra hne
    apply hx
    rw [hψstep]
    rcases (Ne.lt_or_gt hne) with h | h
    · simp [not_lt.2 h.le, halfStep_eq_zero_of_lt h]
    · simp [h, halfStep_eq_one_of_gt h]
  -- the steps at rational points form a separant of the version
  have hsep : IsPointwiseSeparable P (ψ '' halfStepClass)
      (Set.range fun q : ℚ => ψ (halfStep q)) := by
    refine isPointwiseSeparable_of_forall (by rintro _ ⟨q, rfl⟩; exact ⟨_, ⟨q, rfl⟩, rfl⟩)
      (Set.countable_range _) ?_
    rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
    choose q hq using fun m : ℕ =>
      exists_rat_btwn (lt_add_of_pos_right μ (Nat.one_div_pos_of_nat (n := m)))
    have hpt : ∀ z, Tendsto (fun m => ψ (halfStep (q m)) z) atTop (𝓝 (ψ (halfStep μ) z)) := by
      intro z
      simp only [hψstep]
      by_cases hz : μ < z
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n] with m hmn
        have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        simp [hz, show (q m : ℝ) < z by linarith [(hq m).2]]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
        simp [hz, not_lt.2 (le_trans (not_lt.1 hz) (hq m).1.le)]
    refine ⟨fun m => ψ (halfStep (q m)), fun m => ⟨q m, rfl⟩, ?_, hpt⟩
    refine tendsto_eLpNorm_sub_of_dominated (H := fun _ => 1) (memLp_const 1) (fun m => ?_) ?_
      (fun m x => ?_) hpt
    · rw [hψstep]; exact hstepm _
    · rw [hψstep]; exact hstepm _
    · simp only [hψstep]
      split_ifs <;> norm_num
  have hD : ∀ _ : Fin 2, IsDonsker P halfStepClass := fun _ => isDonsker_halfStepClass P
  have hf₀ : (fun _ : Fin 2 => halfStep 0) ∈ Set.pi univ fun _ : Fin 2 => halfStepClass :=
    fun _ _ => ⟨0, rfl⟩
  have hM : ∀ _ : Fin 2, ∀ f ∈ halfStepClass, |∫ x, f x ∂P| ≤ 1 := by
    rintro _ _ ⟨μ, rfl⟩
    have := norm_integral_le_of_norm_le_const (μ := P) (f := halfStep μ) (C := 1)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_halfStep_le_one μ x)
    simpa using this
  have h0 : MemLp (fun x => (fun a : Fin 2 → ℝ => a 0 - a 1) fun l => halfStep 0 x) 2 P := by
    simp only [sub_self]
    exact memLp_const 0
  exact isDonsker_compClass_of_isDonsker_of_versions (isLipschitzComp_sub _)
    ((measurable_pi_apply 0).sub (measurable_pi_apply 1)) hD (fun _ => hm) hM hf₀ h0
    (ψ := fun _ => ψ) (fun _ => hψae) (fun _ => hsep)

/-- The non-vacuity example under the standard normal law. -/
example : IsDonsker (gaussianReal 0 1)
    (compClass (fun a : Fin 2 → ℝ => a 0 - a 1) fun _ => halfStepClass) :=
  (isDonsker_compClass_sub_halfStepClass _ fun _ =>
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton).1

end Examples

end EmpiricalProcess
