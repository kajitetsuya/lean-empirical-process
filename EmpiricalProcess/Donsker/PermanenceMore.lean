/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.LipschitzPointwise

/-!
# Permanence of the Donsker and Glivenko–Cantelli properties: remaining results of §2.10

van der Vaart and Wellner (2023), §2.10 (printed pp. 280–295). The library's
Theorem 2.10.8 (`EmpiricalProcess.Donsker.LipschitzPointwise`) and Theorems 2.10.1–2.10.2
(`EmpiricalProcess.Donsker.Permanence`) are applied here to the remaining statements of the
chapter that are within reach.

## Main results

* **Corollary 2.10.15** (p. 285): `isDonsker_compClass_of_weighted_of_dense`,
  `isDonsker_compClass_of_weighted` (pointwise measurable weighted classes),
  `isDonsker_compClass_of_weighted_of_isDonsker` (book's Donsker predicate), under condition
  (2.10.14) (`IsWeightedLipschitzComp`, with a constant `K`). Non-vacuity:
  `isDonsker_arctan_weightedHalfLineClass` (an illustration of the hypotheses only: the class is
  also a case of Example 2.10.12).
* **Examples 2.10.9–2.10.12** (p. 284) as Donsker statements: `isDonsker_image2_max`,
  `isDonsker_image2_min`, `isDonsker_image2_mul`, `isDonsker_inv`, `isDonsker_mul_fixed`,
  through `isDonsker_image2_of_isLipschitzComp` (Theorem 2.10.8 with `k = 2`); restrictions
  `{f 1_A}` (§2.10.5, p. 291): `isDonsker_restrict`. Sums and finite unions of Donsker classes
  are in `EmpiricalProcess.Donsker.Unions` and `EmpiricalProcess.Donsker.Characterization`
  (`IsDonsker.add_of_union`, `IsDonsker.add`, `IsDonskerL2.union`, `IsDonsker.union`).
* **Example 2.10.13** (p. 284): `isDonsker_truncClass` (general level function `G` and bound
  `C`), `isDonsker_truncClass_envelope` (the book's `𝓕_{≤M}` and `𝓕^M`); the truncation
  indicators are Donsker under every law (`isDonsker_truncIndicatorClass`).
* **Theorem 2.10.3 (i)** (p. 281): `isGlivenkoCantelli_sconv` (finite hulls),
  `isGlivenkoCantelli_lpPointwiseClosure_sconv`, `isGlivenkoCantelli_seriesHullClass` (the book's
  `sconv₁ 𝓕`, `seriesHullClass`).
  Theorem 2.10.3 (ii) and Example 2.10.4 for `k = 1` are in
  `EmpiricalProcess.Donsker.ConvexHullDonsker`.
* **Theorem 2.10.26** (p. 292): `isGlivenkoCantelli_of_restrict` (any measurable sets eventually
  covering every point), `isGlivenkoCantelli_of_partition` (the book's form).
* **Theorem 2.10.27** (p. 292): `isDonskerL2_of_partition`, `isDonsker_of_partition`.

## Deviations from the book (the library's own)

* The Donsker results inherit the hypotheses of the library's Theorem 2.10.8: square-integrable
  envelopes (the book: `‖P‖_𝓕 < ∞`), measurable members, pointwise measurability or a dense
  countable subclass in place of the book's outer-probability conventions, and (2.10.7) or
  (2.10.14) with a constant `K` (the book: `K = 1`). The two-class examples are stated for
  nonempty classes, and Example 2.10.10 uses one common bound `M` for `𝓕` and `𝓖`.
* Corollary 2.10.15: the book's proof assumes `L_α > 0` "without loss of generality" and divides
  by it, which makes the transformation depend on `x`. The library's Theorem 2.10.8 has a fixed
  `φ`, so the dependence on `x` is carried by bounded singleton classes (`weightedReduce`); the
  weights may vanish, and one base point `f₀` with measurable coordinates is required.
* Theorem 2.10.26: the book's proof shows `E*‖ℙₙ − P‖_𝓕 → 0`; the library proves the outer
  almost sure statement (`IsGlivenkoCantelli`) directly, by the strong law for the tail of the
  envelope, and requires a measurable integrable envelope.
* Theorem 2.10.27 assumes a square-integrable envelope (the book: integrable) and the mean
  bounds through measurable majorants; its proof checks asymptotic equicontinuity directly
  instead of constructing the limiting Brownian bridge (no Itô–Nisio theorem or Sudakov
  inequality is used).

## Not formalized

* Theorem 2.10.5 (Glivenko–Cantelli preservation under continuous `φ`) is not in this file: see
  `EmpiricalProcess.Donsker.GlivenkoCantelliComposition` (pointwise measurable classes),
  `EmpiricalProcess.Donsker.GlivenkoCantelliCompositionMeasurable` (`P`-measurable classes) and
  `EmpiricalProcess.Donsker.GlivenkoCantelliCompositionGeneral` (general classes, given a
  consistent lifting).
* The Donsker conclusions and the integral form of Theorem 2.10.22 and Examples
  2.10.23–2.10.25 are not in this file: see `EmpiricalProcess.Donsker.UniformEntropyPermanence`.
* Problems 2.10.1 and 2.10.3–2.10.8. Example 2.10.30 is in
  `EmpiricalProcess.Donsker.PartitionExamples`, Example 2.10.29 in
  `EmpiricalProcess.Donsker.ConvexSetsExample` and, with the "in particular" clause, in
  `EmpiricalProcess.Donsker.ConvexSetsBronstein`, Example 2.10.28 in
  `EmpiricalProcess.Donsker.SmoothPartition` and, in the book's form, in
  `EmpiricalProcess.Donsker.SmoothPartitionInterior`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### Corollary 2.10.15: non-uniformly Lipschitz transformations -/

section WeightedLipschitz

variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace 𝒳] in
/-- The class `L·𝓕 = {x ↦ L(x) f(x) : f ∈ 𝓕}` of (2.10.14) and Corollary 2.10.15 (p. 285),
written `L_{α,i}𝓕ᵢ` in the book. -/
def weightedClass (L : 𝒳 → ℝ) (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) := (fun f => L * f) '' 𝓕

omit [MeasurableSpace 𝒳] in
/-- **Condition (2.10.14)** (p. 285), with a constant `K` (the library's generalisation; the
book has `K = 1`): `|φ∘f(x) − φ∘g(x)|² ≤ K ∑ₗ Lₗ(x)² (fₗ(x) − gₗ(x))²` for all
`f, g ∈ 𝓕₁ × ⋯ × 𝓕ₖ` and all `x`. With `Lₗ ≡ 1` it is (2.10.7) (`IsLipschitzComp`). -/
def IsWeightedLipschitzComp (K : ℝ) (L : ι → 𝒳 → ℝ) (φ : (ι → ℝ) → ℝ) (𝓕 : ι → Set (𝒳 → ℝ)) :
    Prop :=
  ∀ f ∈ Set.pi univ 𝓕, ∀ g ∈ Set.pi univ 𝓕, ∀ x,
    (φ (fun i => f i x) - φ (fun i => g i x)) ^ 2 ≤ K * ∑ i, L i x ^ 2 * (f i x - g i x) ^ 2

/-- The bounded injective encoding `t ↦ t / (1 + |t|)` of `ℝ` into `(-1, 1)` (the library's own
device for the proof of Corollary 2.10.15; the book's proof divides by `L_α`). -/
noncomputable def unitEncode (t : ℝ) : ℝ := t / (1 + |t|)

/-- The inverse `s ↦ s / (1 − |s|)` of `unitEncode` on `(-1, 1)`. -/
noncomputable def unitDecode (s : ℝ) : ℝ := s / (1 - |s|)

theorem unitDecode_unitEncode (t : ℝ) : unitDecode (unitEncode t) = t := by
  have h : 0 < 1 + |t| := by positivity
  have habs : |unitEncode t| = |t| / (1 + |t|) := by
    rw [unitEncode, abs_div, abs_of_pos h]
  have h1 : 1 - |unitEncode t| = 1 / (1 + |t|) := by
    rw [habs]; field_simp; ring
  rw [unitDecode, h1, unitEncode]
  field_simp

theorem abs_unitEncode_le (t : ℝ) : |unitEncode t| ≤ 1 := by
  have h : 0 < 1 + |t| := by positivity
  rw [unitEncode, abs_div, abs_of_pos h, div_le_one h]
  linarith

theorem unitEncode_eq_zero_iff (t : ℝ) : unitEncode t = 0 ↔ t = 0 := by
  have h : (1 + |t|) ≠ 0 := by positivity
  rw [unitEncode, div_eq_zero_iff]
  exact ⟨fun h' => h'.resolve_right h, fun h' => Or.inl h'⟩

theorem measurable_unitEncode : Measurable unitEncode := by
  unfold unitEncode; fun_prop

theorem measurable_unitDecode : Measurable unitDecode := by
  unfold unitDecode; fun_prop

/-- The reduction map of Corollary 2.10.15: on the augmented index set `ι ⊕ ι ⊕ ι` (coordinates
`Lₗfₗ`, the encoded weight `unitEncode ∘ Lₗ`, and the encoded base point `unitEncode ∘ f₀ₗ`) it
recovers `fₗ = Lₗfₗ / Lₗ` where `Lₗ ≠ 0` and uses the base point where `Lₗ = 0`. -/
noncomputable def weightedReduce (φ : (ι → ℝ) → ℝ) (a : ι ⊕ ι ⊕ ι → ℝ) : ℝ :=
  φ fun i => if a (Sum.inr (Sum.inl i)) = 0 then unitDecode (a (Sum.inr (Sum.inr i)))
    else a (Sum.inl i) / unitDecode (a (Sum.inr (Sum.inl i)))

omit [Fintype ι] in
theorem measurable_weightedReduce {φ : (ι → ℝ) → ℝ} (hφ : Measurable φ) :
    Measurable (weightedReduce φ) := by
  refine hφ.comp (measurable_pi_iff.2 fun i => Measurable.ite ?_ ?_ ?_)
  · exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  · exact measurable_unitDecode.comp (measurable_pi_apply _)
  · exact (measurable_pi_apply _).div (measurable_unitDecode.comp (measurable_pi_apply _))

omit [MeasurableSpace 𝒳] in
/-- The augmented classes of the reduction: `Lₗ𝓕ₗ`, `{unitEncode ∘ Lₗ}`, `{unitEncode ∘ f₀ₗ}`. -/
noncomputable def weightedAugClass (L : ι → 𝒳 → ℝ) (𝓕 : ι → Set (𝒳 → ℝ)) (f₀ : ι → 𝒳 → ℝ) :
    ι ⊕ ι ⊕ ι → Set (𝒳 → ℝ) :=
  Sum.elim (fun i => weightedClass (L i) (𝓕 i))
    (Sum.elim (fun i => {unitEncode ∘ L i}) fun i => {unitEncode ∘ f₀ i})

omit [MeasurableSpace 𝒳] in
/-- The augmented tuple of `f ∈ 𝓕₁ × ⋯ × 𝓕ₖ`. -/
noncomputable def weightedAug (L : ι → 𝒳 → ℝ) (f₀ f : ι → 𝒳 → ℝ) : ι ⊕ ι ⊕ ι → 𝒳 → ℝ :=
  Sum.elim (fun i => L i * f i) (Sum.elim (fun i => unitEncode ∘ L i) fun i => unitEncode ∘ f₀ i)

omit [MeasurableSpace 𝒳] [Fintype ι] in
theorem weightedAug_mem {L : ι → 𝒳 → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)} {f₀ f : ι → 𝒳 → ℝ}
    (hf : f ∈ Set.pi univ 𝓕) : weightedAug L f₀ f ∈ Set.pi univ (weightedAugClass L 𝓕 f₀) := by
  rintro (i | i | i) -
  · exact ⟨f i, hf i (mem_univ i), rfl⟩
  · exact mem_singleton _
  · exact mem_singleton _

omit [MeasurableSpace 𝒳] [Fintype ι] in
theorem exists_eq_weightedAug {L : ι → 𝒳 → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)} {f₀ : ι → 𝒳 → ℝ}
    {a : ι ⊕ ι ⊕ ι → 𝒳 → ℝ} (ha : a ∈ Set.pi univ (weightedAugClass L 𝓕 f₀)) :
    ∃ f ∈ Set.pi univ 𝓕, a = weightedAug L f₀ f := by
  have h : ∀ i, ∃ g ∈ 𝓕 i, L i * g = a (Sum.inl i) := fun i => ha (Sum.inl i) (mem_univ _)
  choose g hg hga using h
  refine ⟨g, fun i _ => hg i, funext ?_⟩
  rintro (i | i | i)
  · exact (hga i).symm
  · exact ha (Sum.inr (Sum.inl i)) (mem_univ _)
  · exact ha (Sum.inr (Sum.inr i)) (mem_univ _)

omit [MeasurableSpace 𝒳] in
/-- **The key identity of the reduction**: under (2.10.14), `weightedReduce φ` applied to the
augmented tuple of `f` is `φ∘f`. Where `Lₗ(x) = 0` the coordinate `fₗ(x)` is replaced by
`f₀ₗ(x)`, which does not change `φ` by (2.10.14). -/
theorem weightedReduce_weightedAug {K : ℝ} {L : ι → 𝒳 → ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓕 : ι → Set (𝒳 → ℝ)} (hφ : IsWeightedLipschitzComp K L φ 𝓕) {f₀ f : ι → 𝒳 → ℝ}
    (hf₀ : f₀ ∈ Set.pi univ 𝓕) (hf : f ∈ Set.pi univ 𝓕) (x : 𝒳) :
    weightedReduce φ (fun j => weightedAug L f₀ f j x) = φ fun i => f i x := by
  classical
  set h : ι → 𝒳 → ℝ := fun i => if L i x = 0 then f₀ i else f i with hh
  have hhm : h ∈ Set.pi univ 𝓕 := fun i _ => by
    by_cases hi : L i x = 0
    · simp only [hh, hi, ite_true]; exact hf₀ i (mem_univ i)
    · simp only [hh, hi, ite_false]; exact hf i (mem_univ i)
  have hred : weightedReduce φ (fun j => weightedAug L f₀ f j x) = φ fun i => h i x := by
    simp only [weightedReduce, weightedAug, Sum.elim_inl, Sum.elim_inr, Function.comp,
      unitEncode_eq_zero_iff, unitDecode_unitEncode]
    congr 1
    funext i
    by_cases hi : L i x = 0
    · simp [hh, hi]
    · simp only [hh, hi, ite_false, Pi.mul_apply]
      field_simp
  rw [hred]
  have hle := hφ f hf h hhm x
  have hz : ∑ i, L i x ^ 2 * (f i x - h i x) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : L i x = 0
    · simp [hi]
    · simp [hh, hi]
  rw [hz, mul_zero] at hle
  have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 (le_antisymm hle (sq_nonneg _))
  linarith

omit [MeasurableSpace 𝒳] in
theorem compClass_weightedReduce {K : ℝ} {L : ι → 𝒳 → ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓕 : ι → Set (𝒳 → ℝ)} (hφ : IsWeightedLipschitzComp K L φ 𝓕) {f₀ : ι → 𝒳 → ℝ}
    (hf₀ : f₀ ∈ Set.pi univ 𝓕) :
    compClass (weightedReduce φ) (weightedAugClass L 𝓕 f₀) = compClass φ 𝓕 := by
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨f, hf, rfl⟩ := exists_eq_weightedAug ha
    exact ⟨f, hf, funext fun x => (weightedReduce_weightedAug hφ hf₀ hf x).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨weightedAug L f₀ f, weightedAug_mem hf,
      funext fun x => weightedReduce_weightedAug hφ hf₀ hf x⟩

omit [MeasurableSpace 𝒳] in
/-- **(2.10.7) for the reduction** (the step "`ψ` is uniformly Lipschitz" in the proof of
Corollary 2.10.15, p. 285), with the same constant `K`. -/
theorem IsWeightedLipschitzComp.isLipschitzComp_weightedReduce {K : ℝ} {L : ι → 𝒳 → ℝ}
    {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)} (hφ : IsWeightedLipschitzComp K L φ 𝓕)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕) :
    IsLipschitzComp K (weightedReduce φ) (weightedAugClass L 𝓕 f₀) := by
  intro a ha b hb x
  obtain ⟨f, hf, rfl⟩ := exists_eq_weightedAug ha
  obtain ⟨g, hg, rfl⟩ := exists_eq_weightedAug hb
  rw [weightedReduce_weightedAug hφ hf₀ hf, weightedReduce_weightedAug hφ hf₀ hg]
  refine (hφ f hf g hg x).trans_eq ?_
  congr 1
  simp only [Fintype.sum_sum_type, weightedAug, Sum.elim_inl, Sum.elim_inr, sub_self,
    Pi.mul_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    add_zero]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
theorem memLp_two_of_abs_le_one {g : 𝒳 → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) :
    MemLp g 2 P :=
  (memLp_const (1 : ℝ)).of_le hg.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one]; exact hb z)

/-- **Corollary 2.10.15 (vdV&W (2023), p. 285) for classes with a dense countable subclass**,
the library's general form. Let `φ` be measurable and satisfy (2.10.14) with measurable weights
`Lₗ` and a constant `K` on `𝓕₁ × ⋯ × 𝓕ₖ`. Let each weighted class `Lₗ𝓕ₗ`
(`weightedClass`) consist of measurable functions, satisfy `IsDonskerL2`, have an envelope in
`L₂(P)`, and lie in the closure `𝓕̄₂` (p. 280) of a countable subclass `𝓒ₗ`. If `φ∘f₀ ∈ L₂(P)`
for one `f₀ ∈ 𝓕₁ × ⋯ × 𝓕ₖ` with measurable coordinates, then `φ∘(𝓕₁, …, 𝓕ₖ)` is `P`-Donsker.

The classes `𝓕ₗ` themselves need no envelope, measurability, or Donsker property; the weights
`Lₗ` may vanish and need not be bounded or positive.

Proof (the book's, made exact): the book divides by `L_α` after assuming `L_α > 0` without loss
of generality, which makes the transformation depend on `x`. Here the dependence on `x` is
carried by extra singleton classes `{unitEncode ∘ Lₗ}` and `{unitEncode ∘ f₀ₗ}` (bounded, hence
Donsker), on which (2.10.7) is automatic; the map `weightedReduce φ` recovers `fₗ = Lₗfₗ/Lₗ`
where `Lₗ ≠ 0` and substitutes `f₀ₗ` where `Lₗ = 0`, which leaves `φ` unchanged by (2.10.14).
It satisfies (2.10.7) with constant `K`, and Theorem 2.10.8
(`isDonsker_compClass_of_isDonskerL2_of_dense`) applies. -/
theorem isDonsker_compClass_of_weighted_of_dense {K : ℝ} {L : ι → 𝒳 → ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓕 : ι → Set (𝒳 → ℝ)} (hφ : IsWeightedLipschitzComp K L φ 𝓕) (hφm : Measurable φ)
    (hLm : ∀ l, Measurable (L l)) (hD : ∀ l, IsDonskerL2 P (weightedClass (L l) (𝓕 l)))
    (hm : ∀ l, ∀ f ∈ weightedClass (L l) (𝓕 l), Measurable f)
    {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P)
    (hF : ∀ l, ∀ f ∈ weightedClass (L l) (𝓕 l), ∀ z, |f z| ≤ F l z)
    (𝓒 : ι → Set (𝒳 → ℝ)) (h𝓒 : ∀ l, 𝓒 l ⊆ weightedClass (L l) (𝓕 l))
    (h𝓒c : ∀ l, (𝓒 l).Countable)
    (hcl : ∀ l, weightedClass (L l) (𝓕 l) ⊆ lpPointwiseClosure 2 P (𝓒 l))
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕) (hf₀m : ∀ l, Measurable (f₀ l))
    (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓕) := by
  rw [← compClass_weightedReduce hφ hf₀]
  have hsing : ∀ g : 𝒳 → ℝ, Measurable g → (∀ z, |g z| ≤ 1) → IsDonskerL2 P {g} :=
    fun g hg hb => isDonskerL2_of_finite (finite_singleton g) fun h hh => by
      rw [mem_singleton_iff.1 hh]; exact memLp_two_of_abs_le_one hg hb
  have hencL : ∀ i, Measurable (unitEncode ∘ L i) := fun i =>
    measurable_unitEncode.comp (hLm i)
  have hencf : ∀ i, Measurable (unitEncode ∘ f₀ i) := fun i =>
    measurable_unitEncode.comp (hf₀m i)
  have h0' : MemLp (fun x => weightedReduce φ fun l => weightedAug L f₀ f₀ l x) 2 P := by
    simp_rw [weightedReduce_weightedAug hφ hf₀ hf₀]; exact h0
  refine isDonsker_compClass_of_isDonskerL2_of_dense
    (Sum.elim 𝓒 (Sum.elim (fun i => {unitEncode ∘ L i}) fun i => {unitEncode ∘ f₀ i}))
    (hφ.isLipschitzComp_weightedReduce hf₀) (measurable_weightedReduce hφm) ?_ ?_
    (F := Sum.elim F fun _ _ => 1) ?_ ?_ ?_ ?_ ?_ (weightedAug_mem hf₀) h0'
  · rintro (i | i | i)
    · exact hD i
    · exact hsing _ (hencL i) fun z => abs_unitEncode_le _
    · exact hsing _ (hencf i) fun z => abs_unitEncode_le _
  · rintro (i | i | i) f hf
    · exact hm i f hf
    · rw [mem_singleton_iff.1 hf]; exact hencL i
    · rw [mem_singleton_iff.1 hf]; exact hencf i
  · rintro (i | i | i)
    · exact hF2 i
    · exact memLp_const 1
    · exact memLp_const 1
  · rintro (i | i | i) f hf z
    · exact hF i f hf z
    · rw [mem_singleton_iff.1 hf]; exact abs_unitEncode_le _
    · rw [mem_singleton_iff.1 hf]; exact abs_unitEncode_le _
  · rintro (i | i | i)
    · exact h𝓒 i
    · exact subset_rfl
    · exact subset_rfl
  · rintro (i | i | i)
    · exact h𝓒c i
    · exact countable_singleton _
    · exact countable_singleton _
  · rintro (i | i | i)
    · exact hcl i
    · exact subset_lpPointwiseClosure _ _ _
    · exact subset_lpPointwiseClosure _ _ _

/-- **Corollary 2.10.15 (vdV&W (2023), p. 285) for pointwise measurable weighted classes**: as
`isDonsker_compClass_of_weighted_of_dense`, with each `Lₗ𝓕ₗ` pointwise measurable
(Example 2.3.4, p. 174) in place of the dense countable subclass. -/
theorem isDonsker_compClass_of_weighted {K : ℝ} {L : ι → 𝒳 → ℝ} {φ : (ι → ℝ) → ℝ}
    {𝓕 : ι → Set (𝒳 → ℝ)} (hφ : IsWeightedLipschitzComp K L φ 𝓕) (hφm : Measurable φ)
    (hLm : ∀ l, Measurable (L l)) (hD : ∀ l, IsDonskerL2 P (weightedClass (L l) (𝓕 l)))
    (hpm : ∀ l, IsPointwiseMeasurable (weightedClass (L l) (𝓕 l)))
    {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P)
    (hF : ∀ l, ∀ f ∈ weightedClass (L l) (𝓕 l), ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕) (hf₀m : ∀ l, Measurable (f₀ l))
    (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓕) := by
  choose 𝓒 h𝓒 h𝓒c hcl using fun l => (hpm l).exists_subset_lpPointwiseClosure (hF l) (hF2 l)
  exact isDonsker_compClass_of_weighted_of_dense hφ hφm hLm hD (fun l => (hpm l).1) hF2 hF 𝓒
    h𝓒 h𝓒c hcl hf₀ hf₀m h0

/-- **Corollary 2.10.15 (vdV&W (2023), p. 285) in the book's Donsker predicate**: as
`isDonsker_compClass_of_weighted`, with each `Lₗ𝓕ₗ` `P`-Donsker (`IsDonsker`, p. 130); the
square-integrable envelope gives `‖P‖_{Lₗ𝓕ₗ} < ∞`, so `IsDonsker.isDonskerL2` applies. -/
theorem isDonsker_compClass_of_weighted_of_isDonsker {K : ℝ} {L : ι → 𝒳 → ℝ}
    {φ : (ι → ℝ) → ℝ} {𝓕 : ι → Set (𝒳 → ℝ)} (hφ : IsWeightedLipschitzComp K L φ 𝓕)
    (hφm : Measurable φ) (hLm : ∀ l, Measurable (L l))
    (hD : ∀ l, IsDonsker P (weightedClass (L l) (𝓕 l)))
    (hpm : ∀ l, IsPointwiseMeasurable (weightedClass (L l) (𝓕 l)))
    {F : ι → 𝒳 → ℝ} (hF2 : ∀ l, MemLp (F l) 2 P)
    (hF : ∀ l, ∀ f ∈ weightedClass (L l) (𝓕 l), ∀ z, |f z| ≤ F l z)
    {f₀ : ι → 𝒳 → ℝ} (hf₀ : f₀ ∈ Set.pi univ 𝓕) (hf₀m : ∀ l, Measurable (f₀ l))
    (h0 : MemLp (fun x => φ fun l => f₀ l x) 2 P) :
    IsDonsker P (compClass φ 𝓕) := by
  have h2 : ∀ l, ∀ f ∈ weightedClass (L l) (𝓕 l), MemLp f 2 P := fun l f hf =>
    (hF2 l).of_le ((hpm l).1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hF l f hf z).trans (le_abs_self _))
  exact isDonsker_compClass_of_weighted hφ hφm hLm
    (fun l => (hD l).isDonskerL2 (hpm l).1 (h2 l)
      (fun f hf => abs_integral_le_integral_of_envelope ((hF2 l).integrable one_le_two)
        (hF l) hf))
    hpm hF2 hF hf₀ hf₀m h0

end WeightedLipschitz

/-! ### Non-vacuity of Corollary 2.10.15: an unbounded class without moments -/

section WeightedExample

/-- The unbounded class `{x ↦ (1 + x²) 1{x ≥ t} : t ∈ ℝ}`. -/
noncomputable def weightedHalfLineClass : Set (ℝ → ℝ) :=
  range fun t : ℝ => fun x => (1 + x ^ 2) * (Ici t).indicator (fun _ => (1 : ℝ)) x

theorem weightedClass_weightedHalfLineClass :
    weightedClass (fun x : ℝ => (1 + x ^ 2)⁻¹) weightedHalfLineClass = realHalfLineClass := by
  have h : ∀ t : ℝ, (fun x : ℝ => (1 + x ^ 2)⁻¹) *
      (fun x => (1 + x ^ 2) * (Ici t).indicator (fun _ => (1 : ℝ)) x) =
      (Ici t).indicator fun _ => 1 := fun t => by
    funext x
    have : (1 + x ^ 2) ≠ 0 := by positivity
    simp only [Pi.mul_apply]
    field_simp
  ext g
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (h t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, h t⟩

/-- (2.10.14) for `φ(a) = arctan(a)/2` on `weightedHalfLineClass` with `L(x) = (1 + x²)⁻¹` and
`K = 1`. The map `φ` is Lipschitz, but the class has envelope `1 + x²`. -/
theorem isWeightedLipschitzComp_arctan_weightedHalfLineClass :
    IsWeightedLipschitzComp 1 (fun _ (x : ℝ) => (1 + x ^ 2)⁻¹)
      (fun a : Fin 1 → ℝ => Real.arctan (a 0) / 2) (fun _ => weightedHalfLineClass) := by
  intro f hf g hg x
  obtain ⟨s, hs⟩ := hf 0 (mem_univ 0)
  obtain ⟨t, ht⟩ := hg 0 (mem_univ 0)
  simp only [Fin.sum_univ_one, one_mul, ← hs, ← ht]
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hne : (1 + x ^ 2) ≠ 0 := hpos.ne'
  have ha := Real.arctan_lt_pi_div_two (1 + x ^ 2)
  have ha0 : 0 ≤ Real.arctan (1 + x ^ 2) := Real.arctan_nonneg.2 hpos.le
  have hpi := Real.pi_le_four
  by_cases hxs : x ∈ Ici s <;> by_cases hxt : x ∈ Ici t <;>
    simp only [hxs, hxt, indicator_of_mem, indicator_of_notMem, not_false_eq_true, mul_one,
      mul_zero, sub_self, Real.arctan_zero, zero_div, sub_zero, zero_sub] <;>
    [simp; skip; skip; simp]
  · rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hne)]
    nlinarith
  · have h1 : (1 + x ^ 2)⁻¹ ^ 2 * (-(1 + x ^ 2)) ^ 2 = 1 := by
      rw [neg_sq]; field_simp
    rw [h1, neg_sq]
    nlinarith

/-- **Illustration of the hypotheses of Corollary 2.10.15** (`isDonsker_compClass_of_weighted`):
for every law `P` on `ℝ` (no moment condition), the class
`{x ↦ arctan((1 + x²) 1{x ≥ t})/2 : t ∈ ℝ}` is `P`-Donsker, obtained from the corollary with
`𝓕 = weightedHalfLineClass` (envelope `1 + x²`) and the weight `L(x) = (1 + x²)⁻¹`, for which
`L𝓕` is the class of half-line indicators. This only shows that the hypotheses can be met by an
unbounded class: the conclusion is also a case of Example 2.10.12 (`isDonsker_mul_fixed`), since
`arctan((1 + x²) 1{x ≥ t})/2 = (arctan(1 + x²)/2) 1{x ≥ t}`, and the weight never vanishes. An
example that needs the corollary (a vanishing weight, with `L𝓕` not a bounded multiple of a
Donsker class) is not formalized. -/
theorem isDonsker_arctan_weightedHalfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P (compClass (fun a : Fin 1 → ℝ => Real.arctan (a 0) / 2)
      (fun _ => weightedHalfLineClass)) := by
  set f₀ : ℝ → ℝ := fun x => (1 + x ^ 2) * (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x
  have hf₀ : f₀ ∈ weightedHalfLineClass := ⟨0, rfl⟩
  have hf₀m : Measurable f₀ := by
    exact ((measurable_const (a := (1 : ℝ))).add (measurable_id.pow_const 2)).mul
      ((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ici (a := (0 : ℝ))))
  refine isDonsker_compClass_of_weighted isWeightedLipschitzComp_arctan_weightedHalfLineClass
    ((Real.continuous_arctan.measurable.comp (measurable_pi_apply 0)).div_const 2)
    (fun _ => (measurable_const.add (measurable_id.pow_const 2)).inv) (fun _ => ?_)
    (fun _ => ?_) (F := fun _ _ => 1) (fun _ => memLp_const 1) (fun _ => ?_)
    (f₀ := fun _ => f₀) (fun _ _ => hf₀) (fun _ => hf₀m) ?_
  · rw [weightedClass_weightedHalfLineClass]; exact isDonskerL2_realHalfLineClass P
  · rw [weightedClass_weightedHalfLineClass]; exact isPointwiseMeasurable_realHalfLineClass
  · rw [weightedClass_weightedHalfLineClass]; exact realHalfLineClass_le_one
  · refine (memLp_const (Real.pi / 4)).of_le
      ((Real.continuous_arctan.measurable.comp hf₀m).div_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h1 := Real.arctan_lt_pi_div_two (f₀ x)
    have h2 := Real.neg_pi_div_two_lt_arctan (f₀ x)
    have hpi := Real.pi_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.pi / 4),
      abs_le]
    constructor <;> linarith

end WeightedExample

/-! ### Examples 2.10.9–2.10.13 and restrictions to subsets (§2.10.3, §2.10.5) -/

section TwoClasses

omit [MeasurableSpace 𝒳] in
/-- A binary pointwise operation as a `compClass` with `k = 2`:
`φ∘(𝓕, 𝓖) = {x ↦ op(f(x), g(x)) : f ∈ 𝓕, g ∈ 𝓖}`. -/
theorem compClass_fin_two_eq_image2 (op : ℝ → ℝ → ℝ) (𝓕 𝓖 : Set (𝒳 → ℝ)) :
    compClass (fun a : Fin 2 → ℝ => op (a 0) (a 1)) ![𝓕, 𝓖] =
      image2 (fun f g x => op (f x) (g x)) 𝓕 𝓖 := by
  ext c
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, by simpa using hf 0 (mem_univ 0), f 1, by simpa using hf 1 (mem_univ 1), rfl⟩
  · rintro ⟨f, hf, g, hg, rfl⟩
    refine ⟨![f, g], fun i _ => ?_, rfl⟩
    fin_cases i
    · simpa using hf
    · simpa using hg

/-- **Theorem 2.10.8 for two classes** (p. 284), in the form used by Examples 2.10.9–2.10.13:
if `𝓕` and `𝓖` are pointwise measurable `P`-Donsker classes (`IsDonsker`) with envelopes in
`L₂(P)`, `op : ℝ² → ℝ` is measurable with (2.10.7) for a constant `K` on `𝓕 × 𝓖`, and
`op(f₀, g₀) ∈ L₂(P)` for one pair, then `{x ↦ op(f(x), g(x))}` is `P`-Donsker.
(`isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable` with `k = 2`.) -/
theorem isDonsker_image2_of_isLipschitzComp {op : ℝ → ℝ → ℝ}
    (hop : Measurable (Function.uncurry op)) {K : ℝ} {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (hφ : IsLipschitzComp K (fun a : Fin 2 → ℝ => op (a 0) (a 1)) ![𝓕, 𝓖])
    (hD𝓕 : IsDonsker P 𝓕) (hD𝓖 : IsDonsker P 𝓖) (hpm𝓕 : IsPointwiseMeasurable 𝓕)
    (hpm𝓖 : IsPointwiseMeasurable 𝓖) {F G : 𝒳 → ℝ} (hF2 : MemLp F 2 P) (hG2 : MemLp G 2 P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hG : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ G z)
    {f₀ g₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) (hg₀ : g₀ ∈ 𝓖)
    (h0 : MemLp (fun x => op (f₀ x) (g₀ x)) 2 P) :
    IsDonsker P (image2 (fun f g x => op (f x) (g x)) 𝓕 𝓖) := by
  rw [← compClass_fin_two_eq_image2]
  refine isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable hφ
    (show Measurable fun a : Fin 2 → ℝ => Function.uncurry op (a 0, a 1) from
      hop.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))) (fun i => ?_)
    (fun i => ?_) (F := ![F, G]) (fun i => ?_) (fun i => ?_) (f₀ := ![f₀, g₀])
    (fun i _ => ?_) (by simpa using h0)
  all_goals fin_cases i
  all_goals simpa

/-- **Example 2.10.9 (vdV&W (2023), p. 284), pairwise maxima**: for pointwise measurable
`P`-Donsker classes `𝓕`, `𝓖` with envelopes in `L₂(P)` (the library's strengthening of the
book's `‖P‖_{𝓕∪𝓖} < ∞`, inherited from its Theorem 2.10.8), `𝓕 ∨ 𝓖` is `P`-Donsker. -/
theorem isDonsker_image2_max {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty 𝓕] [Nonempty 𝓖]
    (hD𝓕 : IsDonsker P 𝓕) (hD𝓖 : IsDonsker P 𝓖) (hpm𝓕 : IsPointwiseMeasurable 𝓕)
    (hpm𝓖 : IsPointwiseMeasurable 𝓖) {F G : 𝒳 → ℝ} (hF2 : MemLp F 2 P) (hG2 : MemLp G 2 P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hG : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ G z) :
    IsDonsker P (image2 (fun f g x => max (f x) (g x)) 𝓕 𝓖) := by
  obtain ⟨f₀, hf₀⟩ := ‹Nonempty 𝓕›
  obtain ⟨g₀, hg₀⟩ := ‹Nonempty 𝓖›
  have hf2 : MemLp f₀ 2 P := hF2.of_le (hpm𝓕.1 f₀ hf₀).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f₀ hf₀ z).trans (le_abs_self _))
  have hg2 : MemLp g₀ 2 P := hG2.of_le (hpm𝓖.1 g₀ hg₀).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG g₀ hg₀ z).trans (le_abs_self _))
  exact isDonsker_image2_of_isLipschitzComp (op := max) (by fun_prop) (isLipschitzComp_max _)
    hD𝓕 hD𝓖 hpm𝓕 hpm𝓖 hF2 hG2 hF hG hf₀ hg₀ (hf2.sup hg2)

/-- **Example 2.10.9 (vdV&W (2023), p. 284), pairwise minima**: as `isDonsker_image2_max`. -/
theorem isDonsker_image2_min {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty 𝓕] [Nonempty 𝓖]
    (hD𝓕 : IsDonsker P 𝓕) (hD𝓖 : IsDonsker P 𝓖) (hpm𝓕 : IsPointwiseMeasurable 𝓕)
    (hpm𝓖 : IsPointwiseMeasurable 𝓖) {F G : 𝒳 → ℝ} (hF2 : MemLp F 2 P) (hG2 : MemLp G 2 P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hG : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ G z) :
    IsDonsker P (image2 (fun f g x => min (f x) (g x)) 𝓕 𝓖) := by
  obtain ⟨f₀, hf₀⟩ := ‹Nonempty 𝓕›
  obtain ⟨g₀, hg₀⟩ := ‹Nonempty 𝓖›
  have hf2 : MemLp f₀ 2 P := hF2.of_le (hpm𝓕.1 f₀ hf₀).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f₀ hf₀ z).trans (le_abs_self _))
  have hg2 : MemLp g₀ 2 P := hG2.of_le (hpm𝓖.1 g₀ hg₀).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG g₀ hg₀ z).trans (le_abs_self _))
  exact isDonsker_image2_of_isLipschitzComp (op := min) (by fun_prop) (isLipschitzComp_min _)
    hD𝓕 hD𝓖 hpm𝓕 hpm𝓖 hF2 hG2 hF hG hf₀ hg₀ (hf2.inf hg2)

/-- **Example 2.10.10 (vdV&W (2023), p. 284)**: for pointwise measurable `P`-Donsker classes
`𝓕`, `𝓖` uniformly bounded by `M`, the pairwise products `𝓕 · 𝓖` form a `P`-Donsker class. -/
theorem isDonsker_image2_mul {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty 𝓕] [Nonempty 𝓖]
    (hD𝓕 : IsDonsker P 𝓕) (hD𝓖 : IsDonsker P 𝓖) (hpm𝓕 : IsPointwiseMeasurable 𝓕)
    (hpm𝓖 : IsPointwiseMeasurable 𝓖) {M : ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ M)
    (hG : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ M) :
    IsDonsker P (image2 (fun f g x => f x * g x) 𝓕 𝓖) := by
  obtain ⟨f₀, hf₀⟩ := ‹Nonempty 𝓕›
  obtain ⟨g₀, hg₀⟩ := ‹Nonempty 𝓖›
  have hM : ∀ i, ∀ f ∈ (![𝓕, 𝓖] : Fin 2 → Set (𝒳 → ℝ)) i, ∀ x, |f x| ≤ M := by
    intro i; fin_cases i
    · simpa using hF
    · simpa using hG
  refine isDonsker_image2_of_isLipschitzComp (op := (· * ·)) (by fun_prop)
    (isLipschitzComp_mul hM) hD𝓕 hD𝓖 hpm𝓕 hpm𝓖 (memLp_const M) (memLp_const M) hF hG hf₀ hg₀
    ((memLp_const (M * M)).of_le
      ((hpm𝓕.1 f₀ hf₀).mul (hpm𝓖.1 g₀ hg₀)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_))
  have h1 := hF f₀ hf₀ z
  have h2 := hG g₀ hg₀ z
  have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hM0 hM0)]
  exact mul_le_mul h1 h2 (abs_nonneg _) hM0

/-- **Example 2.10.12 (vdV&W (2023), p. 284)**: for a pointwise measurable `P`-Donsker class `𝓕`
with an envelope in `L₂(P)` and a measurable `g` with `|g| ≤ M`, the class `𝓕 · g` is
`P`-Donsker. -/
theorem isDonsker_mul_fixed {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {F : 𝒳 → ℝ} (hF2 : MemLp F 2 P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {g : 𝒳 → ℝ} (hgm : Measurable g) {M : ℝ}
    (hg : ∀ x, |g x| ≤ M) :
    IsDonsker P ((fun f x => f x * g x) '' 𝓕) := by
  obtain ⟨f₀, hf₀⟩ := ‹Nonempty 𝓕›
  replace hg : ∀ x, |g x| ≤ |M| := fun x => (hg x).trans (le_abs_self M)
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hg2 : MemLp g 2 P := (memLp_const |M|).of_le hgm.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; exact hg z)
  have himg : image2 (fun f h x => f x * h x) 𝓕 {g} = (fun f x => f x * g x) '' 𝓕 := by
    rw [image2_singleton_right]
  rw [← himg]
  have hf2 : MemLp f₀ 2 P := hF2.of_le (hpm.1 f₀ hf₀).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f₀ hf₀ z).trans (le_abs_self _))
  refine isDonsker_image2_of_isLipschitzComp (op := (· * ·)) (by fun_prop)
    (isLipschitzComp_mul_fixed 𝓕 hg) hD (isDonsker_singleton hgm hg2) hpm
    (isPointwiseMeasurable_of_countable (countable_singleton g) fun h hh => by
      rw [mem_singleton_iff.1 hh]; exact hgm)
    hF2 (memLp_const |M|) hF (fun h hh z => by rw [mem_singleton_iff.1 hh]; exact hg z) hf₀
    (mem_singleton g) ?_
  refine (hf2.const_mul |M|).of_le ((hpm.1 f₀ hf₀).mul hgm).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg z) (abs_nonneg _)

/-- **Restrictions to a subset** (§2.10.5, p. 291: "If the class `𝓕` is … Donsker, then each
class `𝓕ⱼ` is … Donsker", via Theorem 2.10.8): for a pointwise measurable `P`-Donsker class `𝓕`
with an envelope in `L₂(P)` and any measurable set `A`, the restricted class
`{f 1_A : f ∈ 𝓕}` is `P`-Donsker. The set `A` need not belong to a partition. -/
theorem isDonsker_restrict {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {F : 𝒳 → ℝ} (hF2 : MemLp F 2 P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {A : Set 𝒳} (hA : MeasurableSet A) :
    IsDonsker P ((fun f => A.indicator f) '' 𝓕) := by
  have h := isDonsker_mul_fixed hD hpm hF2 hF (measurable_const.indicator hA) (M := 1)
    (g := A.indicator fun _ => (1 : ℝ)) fun x => by
      by_cases hx : x ∈ A <;> simp [hx]
  have heq : (fun f x => f x * A.indicator (fun _ => (1 : ℝ)) x) = fun f => A.indicator f := by
    funext f x
    by_cases hx : x ∈ A <;> simp [hx]
  rwa [heq] at h

/-- **Example 2.10.11 (vdV&W (2023), p. 284)**: for a pointwise measurable `P`-Donsker class `𝓕`
with an envelope in `L₂(P)` and `f ≥ c > 0` for every `f ∈ 𝓕`, the class `1/𝓕` is
`P`-Donsker. -/
theorem isDonsker_inv {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {F : 𝒳 → ℝ} (hF2 : MemLp F 2 P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {c : ℝ} (hc : 0 < c) (hge : ∀ f ∈ 𝓕, ∀ x, c ≤ f x) :
    IsDonsker P ((fun f x => (f x)⁻¹) '' 𝓕) := by
  obtain ⟨f₀, hf₀⟩ := ‹Nonempty 𝓕›
  have heq : compClass (fun a : Fin 1 → ℝ => (a 0)⁻¹) (fun _ => 𝓕) =
      (fun f x => (f x)⁻¹) '' 𝓕 := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h 0, hh 0 (mem_univ 0), rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun _ => f, fun _ _ => hf, rfl⟩
  rw [← heq]
  refine isDonsker_compClass_of_isDonsker_of_pointwiseMeasurable
    (isLipschitzComp_inv (𝓕 := fun _ => 𝓕) hc hge) (measurable_pi_apply 0).inv
    (fun _ => hD) (fun _ => hpm) (F := fun _ => F) (fun _ => hF2) (fun _ => hF)
    (f₀ := fun _ => f₀) (fun _ _ => hf₀) ?_
  refine (memLp_const c⁻¹).of_le (hpm.1 f₀ hf₀).inv.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have h0 : 0 < f₀ z := hc.trans_le (hge f₀ hf₀ z)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0),
    abs_of_pos (inv_pos.2 hc)]
  exact inv_anti₀ hc (hge f₀ hf₀ z)

end TwoClasses

/-! ### Example 2.10.13: truncation at the level sets of a function -/

section Truncation

omit [MeasurableSpace 𝒳] in
/-- The truncation indicators `{1{G ≤ M'} : M' ≤ M}` of Example 2.10.13 (p. 284), for a
function `G` (the book takes `G = F`, the envelope). -/
noncomputable def truncIndicatorClass (G : 𝒳 → ℝ) (M : ℝ) : Set (𝒳 → ℝ) :=
  (fun M' : ℝ => {x | G x ≤ M'}.indicator fun _ => (1 : ℝ)) '' Iic M

omit [MeasurableSpace 𝒳] in
theorem abs_le_one_of_mem_truncIndicatorClass {G : 𝒳 → ℝ} {M : ℝ} :
    ∀ h ∈ truncIndicatorClass G M, ∀ z, |h z| ≤ (fun _ => (1 : ℝ)) z := by
  rintro _ ⟨M', -, rfl⟩ z
  by_cases hz : z ∈ {x | G x ≤ M'} <;> simp [hz]

theorem measurable_of_mem_truncIndicatorClass {G : 𝒳 → ℝ} (hG : Measurable G) {M : ℝ} :
    ∀ h ∈ truncIndicatorClass G M, Measurable h := by
  rintro _ ⟨M', -, rfl⟩
  exact measurable_const.indicator (measurableSet_le hG measurable_const)

omit [MeasurableSpace 𝒳] in
/-- The subgraphs of the truncation indicators are linearly ordered by inclusion ("the class of
sets `{F ≤ M}` is linearly ordered by inclusion, so that it is VC", p. 284). -/
theorem isChain_subgraph_truncIndicatorClass (G : 𝒳 → ℝ) (M : ℝ) :
    IsChain (· ⊆ ·) (subgraph '' truncIndicatorClass G M) := by
  rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _ ⟨_, ⟨b, -, rfl⟩, rfl⟩ -
  have hmono : ∀ r r' : ℝ, r ≤ r' → ∀ x, {x | G x ≤ r}.indicator (fun _ => (1 : ℝ)) x ≤
      {x | G x ≤ r'}.indicator (fun _ => (1 : ℝ)) x := fun r r' h x =>
    Set.indicator_le_indicator_of_subset (show {y | G y ≤ r} ⊆ {y | G y ≤ r'} from fun _ hy => le_trans hy h)
      (fun _ => zero_le_one) x
  rcases le_total a b with h | h
  · exact Or.inl fun p hp => lt_of_lt_of_le hp (hmono a b h p.1)
  · exact Or.inr fun p hp => lt_of_lt_of_le hp (hmono b a h p.1)

/-- The countable subclass of truncation indicators at rational levels and at `M`. -/
noncomputable def truncIndicatorRatClass (G : 𝒳 → ℝ) (M : ℝ) : Set (𝒳 → ℝ) :=
  (fun M' : ℝ => {x | G x ≤ M'}.indicator fun _ => (1 : ℝ)) ''
    insert M (range ((↑) : ℚ → ℝ) ∩ Iic M)

omit [MeasurableSpace 𝒳] in
theorem truncIndicatorRatClass_subset (G : 𝒳 → ℝ) (M : ℝ) :
    truncIndicatorRatClass G M ⊆ truncIndicatorClass G M := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  rcases ha with rfl | ⟨-, ha⟩
  · exact (mem_Iic.2 le_rfl)
  · exact ha

omit [MeasurableSpace 𝒳] in
theorem countable_truncIndicatorRatClass (G : 𝒳 → ℝ) (M : ℝ) :
    (truncIndicatorRatClass G M).Countable :=
  ((countable_range _).mono inter_subset_left).insert _ |>.image _

omit [MeasurableSpace 𝒳] in
/-- Every truncation indicator is a pointwise limit of indicators at rational levels or `M`:
`1{G ≤ qₙ} → 1{G ≤ M'}` for rationals `qₙ ↓ M'`, `M' < qₙ < M`. -/
theorem exists_tendsto_truncIndicatorRatClass (G : 𝒳 → ℝ) (M : ℝ) :
    ∀ h ∈ truncIndicatorClass G M, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ truncIndicatorRatClass G M) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (h x)) := by
  rintro _ ⟨M', hM', rfl⟩
  rcases (mem_Iic.1 hM').eq_or_lt with h | h
  · subst h
    exact ⟨fun _ => _, fun _ => mem_image_of_mem _ (mem_insert _ _),
      fun _ => tendsto_const_nhds⟩
  have hq : ∀ m : ℕ, ∃ q : ℚ, M' < q ∧ (q : ℝ) < min M (M' + 1 / ((m : ℝ) + 1)) := fun m =>
    exists_rat_btwn (lt_min h (lt_add_of_pos_right _ (by positivity)))
  choose q hq1 hq2 using hq
  refine ⟨fun m => {x | G x ≤ q m}.indicator fun _ => (1 : ℝ),
    fun m => mem_image_of_mem _ (mem_insert_of_mem _
      ⟨mem_range_self _, (hq2 m).le.trans (min_le_left _ _)⟩), fun x => ?_⟩
  show Tendsto (fun m => {x | G x ≤ (q m : ℝ)}.indicator (fun _ => (1 : ℝ)) x) atTop
    (𝓝 ({x | G x ≤ M'}.indicator (fun _ => (1 : ℝ)) x))
  by_cases hx : G x ≤ M'
  · have : ∀ m, {x | G x ≤ (q m : ℝ)}.indicator (fun _ => (1 : ℝ)) x = 1 := fun m =>
      indicator_of_mem (show x ∈ {y | G y ≤ (q m : ℝ)} from hx.trans (hq1 m).le) _
    simp only [this, indicator_of_mem (show x ∈ {x | G x ≤ M'} from hx)]
    exact tendsto_const_nhds
  · push Not at hx
    rw [indicator_of_notMem (show x ∉ {x | G x ≤ M'} from not_le.2 hx)]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
    have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    have : ¬ G x ≤ q m := by
      have := (hq2 m).trans_le (min_le_right _ _)
      linarith
    exact (indicator_of_notMem (show x ∉ {x | G x ≤ (q m : ℝ)} from this) _).symm

theorem isPointwiseMeasurable_truncIndicatorClass {G : 𝒳 → ℝ} (hG : Measurable G) (M : ℝ) :
    IsPointwiseMeasurable (truncIndicatorClass G M) := by
  refine ⟨measurable_of_mem_truncIndicatorClass hG, truncIndicatorRatClass G M,
    truncIndicatorRatClass_subset G M, countable_truncIndicatorRatClass G M,
    exists_tendsto_truncIndicatorRatClass G M⟩

/-- The truncation indicators `{1{G ≤ M'} : M' ≤ M}` form a `P`-Donsker class for measurable
`G` and every `P` (a VC class of sets linearly ordered by inclusion, p. 284; Theorem 2.6.8 via
`isDonsker_of_vc`). -/
theorem isDonsker_truncIndicatorClass {G : 𝒳 → ℝ} (hG : Measurable G) (M : ℝ) :
    IsDonsker P (truncIndicatorClass G M) := by
  have : Nonempty (truncIndicatorClass G M) := ⟨⟨_, mem_image_of_mem _ (mem_Iic.2 le_rfl)⟩⟩
  have hm := measurable_of_mem_truncIndicatorClass hG (M := M)
  refine isDonsker_of_vc (isVCClass_of_isChain (isChain_subgraph_truncIndicatorClass G M)) hm
    measurable_const abs_le_one_of_mem_truncIndicatorClass (memLp_const 1)
    (𝓖 := truncIndicatorRatClass G M) (isPointwiseSeparable_of_forall
      (truncIndicatorRatClass_subset G M) (countable_truncIndicatorRatClass G M) fun f hf => ?_)
  obtain ⟨g, hg, hlim⟩ := exists_tendsto_truncIndicatorRatClass G M f hf
  exact ⟨g, hg, tendsto_eLpNorm_sub_of_envelope hm abs_le_one_of_mem_truncIndicatorClass
    (memLp_const 1) (fun m => truncIndicatorRatClass_subset G M (hg m)) hf hlim, hlim⟩

omit [MeasurableSpace 𝒳] in
/-- (2.10.7) for `φ(f, g) = fg` on `𝓕 × {1{G ≤ M'} : M' ≤ M}` when `|f| ≤ C` on `{G ≤ M}`,
with `K = 1 + C²` (Example 2.10.13, p. 284: "`φ(f, g) = fg` is Lipschitz on the set
`{(f, 0)} ∪ {(f, 1) : |f| ≤ M}`"). -/
theorem isLipschitzComp_mul_truncIndicatorClass {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {M C : ℝ}
    (hC : ∀ f ∈ 𝓕, ∀ x, G x ≤ M → |f x| ≤ C) :
    IsLipschitzComp (1 + C ^ 2) (fun a : Fin 2 → ℝ => a 0 * a 1)
      ![𝓕, truncIndicatorClass G M] := by
  intro f hf g hg x
  have hf0 : f 0 ∈ 𝓕 := by simpa using hf 0 (mem_univ 0)
  have hg0 : g 0 ∈ 𝓕 := by simpa using hg 0 (mem_univ 0)
  obtain ⟨a, ha, hfa⟩ : f 1 ∈ truncIndicatorClass G M := by simpa using hf 1 (mem_univ 1)
  obtain ⟨b, hb, hgb⟩ : g 1 ∈ truncIndicatorClass G M := by simpa using hg 1 (mem_univ 1)
  simp only [Fin.sum_univ_two, ← hfa, ← hgb]
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  by_cases hxa : G x ≤ a <;> by_cases hxb : G x ≤ b
  · simp only [indicator_of_mem (show x ∈ {x | G x ≤ a} from hxa),
      indicator_of_mem (show x ∈ {x | G x ≤ b} from hxb), mul_one, sub_self]
    nlinarith [sq_nonneg (f 0 x - g 0 x)]
  · simp only [indicator_of_mem (show x ∈ {x | G x ≤ a} from hxa),
      indicator_of_notMem (show x ∉ {x | G x ≤ b} from hxb), mul_one, mul_zero, sub_zero]
    have h1 := hC _ hf0 x (hxa.trans (mem_Iic.1 ha))
    have h2 : f 0 x ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (f 0 x - g 0 x)]
  · simp only [indicator_of_notMem (show x ∉ {x | G x ≤ a} from hxa),
      indicator_of_mem (show x ∈ {x | G x ≤ b} from hxb), mul_one, mul_zero, zero_sub]
    have h1 := hC _ hg0 x (hxb.trans (mem_Iic.1 hb))
    have h2 : g 0 x ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (f 0 x - g 0 x)]
  · simp only [indicator_of_notMem (show x ∉ {x | G x ≤ a} from hxa),
      indicator_of_notMem (show x ∉ {x | G x ≤ b} from hxb), mul_zero, sub_self]
    nlinarith [sq_nonneg (f 0 x - g 0 x)]

/-- **Example 2.10.13 (vdV&W (2023), p. 284)**, the library's general form: let `𝓕` be a
pointwise measurable `P`-Donsker class with an envelope in `L₂(P)`, `G` measurable, and
`|f| ≤ C` on `{G ≤ M}` for every `f ∈ 𝓕`. Then
`{f 1{G ≤ M'} : f ∈ 𝓕, M' ≤ M}` is `P`-Donsker. The book's statement is `G = F`, `C = M`
(`isDonsker_truncClass_envelope`). -/
theorem isDonsker_truncClass {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {F : 𝒳 → ℝ} (hF2 : MemLp F 2 P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {G : 𝒳 → ℝ} (hGm : Measurable G) {M C : ℝ}
    (hC : ∀ f ∈ 𝓕, ∀ x, G x ≤ M → |f x| ≤ C) :
    IsDonsker P (image2 (fun f h x => f x * h x) 𝓕 (truncIndicatorClass G M)) := by
  obtain ⟨f₀, hf₀⟩ := ‹Nonempty 𝓕›
  have hf2 : MemLp f₀ 2 P := hF2.of_le (hpm.1 f₀ hf₀).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f₀ hf₀ z).trans (le_abs_self _))
  have hg₀ : {x | G x ≤ M}.indicator (fun _ => (1 : ℝ)) ∈ truncIndicatorClass G M :=
    mem_image_of_mem _ (mem_Iic.2 le_rfl)
  refine isDonsker_image2_of_isLipschitzComp (op := (· * ·)) (by fun_prop)
    (isLipschitzComp_mul_truncIndicatorClass hC) hD (isDonsker_truncIndicatorClass hGm M) hpm
    (isPointwiseMeasurable_truncIndicatorClass hGm M) hF2 (memLp_const 1) hF
    abs_le_one_of_mem_truncIndicatorClass hf₀ hg₀ ?_
  refine hf2.of_le ((hpm.1 f₀ hf₀).mul
    (measurable_of_mem_truncIndicatorClass hGm (M := M) _ hg₀)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have := abs_le_one_of_mem_truncIndicatorClass _ hg₀ z
  exact mul_le_of_le_one_right (abs_nonneg _) this

/-- **Example 2.10.13 (vdV&W (2023), p. 284)** as stated in the book, with the library's
hypotheses of Theorem 2.10.8: for a pointwise measurable `P`-Donsker class `𝓕` with a
measurable envelope `F ∈ L₂(P)` (the book: `F` integrable) and every `M`, both
`𝓕_{≤M} = {f 1{F ≤ M'} : f ∈ 𝓕, M' ≤ M}` and `𝓕^M = {f 1{F > M} : f ∈ 𝓕}` are `P`-Donsker.
The second class is obtained here as a restriction (`isDonsker_restrict`), not through the
book's inclusion `𝓕^M ⊆ 𝓕 − 𝓕_{≤M}`. -/
theorem isDonsker_truncClass_envelope {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ) :
    IsDonsker P (image2 (fun f h x => f x * h x) 𝓕 (truncIndicatorClass F M)) ∧
      IsDonsker P ((fun f => {x | M < F x}.indicator f) '' 𝓕) :=
  ⟨isDonsker_truncClass hD hpm hF2 hF hFm (C := M) fun f hf x hx => (hF f hf x).trans hx,
    isDonsker_restrict hD hpm hF2 hF (measurableSet_lt measurable_const hFm)⟩

end Truncation

/-! ### Theorem 2.10.26: Glivenko–Cantelli classes from restrictions -/

section Partition

variable {Ω : Type*}

omit [IsProbabilityMeasure P] in
/-- Additivity of `ℙₙ − P` over finite sums of integrable functions. -/
theorem empDev_finsetSum {X : ℕ → Ω → 𝒳} (n : ℕ) {κ : Type*} (s : Finset κ)
    {g : κ → 𝒳 → ℝ} (hg : ∀ j ∈ s, Integrable (g j) P) (ω : Ω) :
    empDev P X n (fun x => ∑ j ∈ s, g j x) ω = ∑ j ∈ s, empDev P X n (g j) ω := by
  simp only [empDev]
  rw [integral_finsetSum s hg, Finset.sum_comm, Finset.mul_sum, Finset.sum_sub_distrib]

omit [IsProbabilityMeasure P] in
/-- `|(ℙₙ − P) g| ≤ (ℙₙ − P) H + 2 P H` when `|g| ≤ H` (the domination step of the proof of
Theorem 2.10.26, p. 292). -/
theorem abs_empDev_le_of_abs_le {X : ℕ → Ω → 𝒳} (n : ℕ) {g H : 𝒳 → ℝ}
    (hH : Integrable H P) (hgH : ∀ x, |g x| ≤ H x) (ω : Ω) :
    |empDev P X n g ω| ≤ |empDev P X n H ω| + 2 * ∫ x, H x ∂P := by
  have hint : |∫ x, g x ∂P| ≤ ∫ x, H x ∂P := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hH (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hgH x)
  have hsum : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω)| ≤
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, H (X i ω) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hgH _)) (inv_nonneg.2 (Nat.cast_nonneg n))
  simp only [empDev]
  have h1 := abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω)) (∫ x, g x ∂P)
  have h2 := le_abs_self ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, H (X i ω) - ∫ x, H x ∂P)
  linarith

/-- **Theorem 2.10.26 (vdV&W (2023), p. 292)**, the library's general form: let `Bⱼ` be
measurable sets that eventually contain every point (`∀ x, ∀ᶠ J, x ∈ B_J`; no monotonicity or
disjointness is needed), let each restricted class `{f 1_{B_J} : f ∈ 𝓕}` be `P`-Glivenko–Cantelli,
and let `𝓕` have a measurable integrable envelope `F`. Then `𝓕` is `P`-Glivenko–Cantelli.

The proof is not the book's (which bounds `E*‖ℙₙ − P‖_𝓕` by a series and uses dominated
convergence, so that it gives convergence in mean): here
`‖ℙₙ − P‖_𝓕 ≤ ‖ℙₙ − P‖_{𝓕 1_{B_J}} + |(ℙₙ − P)(F 1_{B_Jᶜ})| + 2P(F 1_{B_Jᶜ})` for every `J`,
the first two terms tend to `0` almost surely for all `J` simultaneously (the hypothesis and the
strong law), and `P(F 1_{B_Jᶜ}) → 0` by dominated convergence; the infimum over `J` of the
right side is a measurable majorant tending to `0` almost surely. The book's partition form is
`isGlivenkoCantelli_of_partition`. -/
theorem isGlivenkoCantelli_of_restrict {𝓕 : Set (𝒳 → ℝ)} {B : ℕ → Set 𝒳}
    (hB : ∀ J, MeasurableSet (B J)) (hcover : ∀ x, ∀ᶠ J in atTop, x ∈ B J)
    (hGC : ∀ J, IsGlivenkoCantelli P ((fun f => (B J).indicator f) '' 𝓕))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) :
    IsGlivenkoCantelli P 𝓕 := by
  have hmap := map_canonSample P 0
  -- integrability of the members
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => by
    have hJ : ∀ J, Integrable ((B J).indicator f) P := fun J =>
      (hGC J).1 _ (mem_image_of_mem _ hf)
    have hlim : ∀ x, Tendsto (fun J => (B J).indicator f x) atTop (𝓝 (f x)) := fun x =>
      tendsto_const_nhds.congr' ((hcover x).mono fun J hJx => (indicator_of_mem hJx f).symm)
    exact Integrable.mono' hFi (aestronglyMeasurable_of_tendsto_ae atTop
      (fun J => (hJ J).aestronglyMeasurable) (Eventually.of_forall hlim))
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hF f hf x)
  choose Δ hΔm hΔ hΔlim using fun J => (hGC J).2
  set H : ℕ → 𝒳 → ℝ := fun J => (B J)ᶜ.indicator F with hHdef
  have hHm : ∀ J, Measurable (H J) := fun J => hFm.indicator (hB J).compl
  have hHi : ∀ J, Integrable (H J) P := fun J => hFi.indicator (hB J).compl
  set T : ℕ → ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun J n ω => Δ J n ω +
    ENNReal.ofReal |empDev P canonSample n (H J) ω| + ENNReal.ofReal (2 * ∫ x, H J x ∂P)
    with hTdef
  refine ⟨hint, fun n ω => ⨅ J, T J n ω, fun n => Measurable.iInf fun J => ?_, ?_, ?_⟩
  · exact ((hΔm J n).add ((continuous_abs.measurable.comp
      (measurable_empDev P measurable_canonSample n (hHm J))).ennreal_ofReal)).add
      measurable_const
  · intro n ω
    refine iSup₂_le fun f hf => le_iInf fun J => ?_
    have hsplit : empDev P canonSample n f ω = empDev P canonSample n ((B J).indicator f) ω +
        empDev P canonSample n ((B J)ᶜ.indicator f) ω := by
      have h := empDev_finsetSum (P := P) (X := canonSample) n (Finset.univ : Finset (Fin 2))
        (g := ![(B J).indicator f, (B J)ᶜ.indicator f]) (fun j _ => by
          fin_cases j
          · exact (hint f hf).indicator (hB J)
          · exact (hint f hf).indicator (hB J).compl) ω
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        indicator_self_add_compl_apply] at h
      exact h
    have h1 : ENNReal.ofReal |empDev P canonSample n ((B J).indicator f) ω| ≤ Δ J n ω :=
      (le_iSup₂ (f := fun g (_ : g ∈ (fun f => (B J).indicator f) '' 𝓕) =>
        ENNReal.ofReal |empDev P canonSample n g ω|) _ (mem_image_of_mem _ hf)).trans
        (hΔ J n ω)
    have h2 := abs_empDev_le_of_abs_le (P := P) (X := canonSample) n (hHi J)
      (g := (B J)ᶜ.indicator f) (fun x => by
        by_cases hx : x ∈ (B J)ᶜ
        · simp only [hHdef, indicator_of_mem hx]; exact hF f hf x
        · simp [hHdef, indicator_of_notMem hx]) ω
    have hH0 : 0 ≤ ∫ x, H J x ∂P := integral_nonneg fun x => by
      by_cases hx : x ∈ (B J)ᶜ
      · simp only [hHdef, indicator_of_mem hx]; exact (abs_nonneg _).trans (hF f hf x)
      · simp [hHdef, indicator_of_notMem hx]
    calc ENNReal.ofReal |empDev P canonSample n f ω|
        ≤ ENNReal.ofReal (|empDev P canonSample n ((B J).indicator f) ω| +
            (|empDev P canonSample n (H J) ω| + 2 * ∫ x, H J x ∂P)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hsplit]
          exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
      _ ≤ T J n ω := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),
            ENNReal.ofReal_add (abs_nonneg _) (by positivity), ← add_assoc]
          exact add_le_add (add_le_add h1 le_rfl) le_rfl
  · -- almost sure convergence
    have hSLLN : ∀ J, ∀ᵐ ω ∂canonLaw P,
        Tendsto (fun n => empDev P canonSample n (H J) ω) atTop (𝓝 0) := fun J => by
      have := ae_tendsto_empDev (μ := canonLaw P) measurable_canonSample
        (fun i j hij => (iIndepFun_canonSample P).indepFun hij)
        (identDistrib_canonSample P) (hHm J) (by rw [hmap]; exact hHi J)
      rwa [hmap] at this
    have hPH : Tendsto (fun J => ∫ x, H J x ∂P) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) (fun x => |F x|)
        (fun J => (hHi J).aestronglyMeasurable) hFi.abs (fun J => Eventually.of_forall fun x => by
          by_cases hx : x ∈ (B J)ᶜ
          · simp only [hHdef, indicator_of_mem hx, Real.norm_eq_abs, le_refl]
          · simp [hHdef, indicator_of_notMem hx])
        (Eventually.of_forall fun x => tendsto_const_nhds.congr'
          ((hcover x).mono fun J hJx => by simp [hHdef, hJx]))
      simpa using this
    filter_upwards [ae_all_iff.2 hΔlim, ae_all_iff.2 hSLLN] with ω hΔω hSω
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    set e := ε.toReal with he
    have he0 : 0 < e := ENNReal.toReal_pos hε.ne' hεt
    obtain ⟨J, hJ⟩ := (hPH.eventually (gt_mem_nhds (show (0 : ℝ) < e / 4 by positivity))).exists
    have hA := ENNReal.tendsto_nhds_zero.1 (hΔω J) (ENNReal.ofReal (e / 4))
      (ENNReal.ofReal_pos.2 (by positivity))
    have hB' := (hSω J).abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < e / 4 by
      rw [abs_zero]; positivity))
    filter_upwards [hA, hB'] with n hn hn'
    refine (iInf_le _ J).trans ?_
    calc T J n ω ≤ ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) +
          ENNReal.ofReal (2 * (e / 4)) := by
          refine add_le_add (add_le_add hn (ENNReal.ofReal_le_ofReal hn'.le))
            (ENNReal.ofReal_le_ofReal (by linarith))
      _ = ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ = ε := ENNReal.ofReal_toReal hεt

/-- **Finite sums of restricted Glivenko–Cantelli classes**: if `X₀, …, X_{J−1}` are pairwise
disjoint measurable sets and each `{f 1_{Xⱼ} : f ∈ 𝓕}` is `P`-Glivenko–Cantelli, so is
`{f 1_{X₀ ∪ ⋯ ∪ X_{J−1}} : f ∈ 𝓕}` (majorant: the sum of the majorants). -/
theorem IsGlivenkoCantelli.restrict_biUnion {𝓕 : Set (𝒳 → ℝ)} {X : ℕ → Set 𝒳}
    (hdisj : Pairwise (Function.onFun Disjoint X))
    (hGC : ∀ j, IsGlivenkoCantelli P ((fun f => (X j).indicator f) '' 𝓕)) (J : ℕ) :
    IsGlivenkoCantelli P ((fun f => (⋃ j ∈ Finset.range J, X j).indicator f) '' 𝓕) := by
  have hsum : ∀ f : 𝒳 → ℝ, (⋃ j ∈ Finset.range J, X j).indicator f =
      fun x => ∑ j ∈ Finset.range J, (X j).indicator f x := fun f =>
    Finset.indicator_biUnion _ _ fun i _ j _ hij => hdisj hij
  choose Δ hΔm hΔ hΔlim using fun j => (hGC j).2
  have hint : ∀ f ∈ 𝓕, ∀ j, Integrable ((X j).indicator f) P := fun f hf j =>
    (hGC j).1 _ (mem_image_of_mem _ hf)
  refine ⟨?_, fun n ω => ∑ j ∈ Finset.range J, Δ j n ω,
    fun n => Finset.measurable_sum _ fun j _ => hΔm j n, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    rw [show (fun f => (⋃ j ∈ Finset.range J, X j).indicator f) f = _ from hsum f]
    exact integrable_finsetSum _ fun j _ => hint f hf j
  · intro n ω
    refine iSup₂_le ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [show (fun f => (⋃ j ∈ Finset.range J, X j).indicator f) f = _ from hsum f,
      empDev_finsetSum n _ (fun j _ => hint f hf j)]
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    exact Finset.sum_le_sum fun j _ =>
      (le_iSup₂ (f := fun g (_ : g ∈ (fun f => (X j).indicator f) '' 𝓕) =>
        ENNReal.ofReal |empDev P canonSample n g ω|) _ (mem_image_of_mem _ hf)).trans
        (hΔ j n ω)
  · filter_upwards [ae_all_iff.2 hΔlim] with ω hω
    simpa using tendsto_finsetSum (Finset.range J) fun j _ => hω j

/-- **Theorem 2.10.26 (vdV&W (2023), p. 292)** as stated in the book: if `𝒳 = ⋃ⱼ 𝒳ⱼ` is a
partition into measurable sets, each restriction `𝓕ⱼ = {f 1_{𝒳ⱼ} : f ∈ 𝓕}` is
`P`-Glivenko–Cantelli, and `𝓕` has a measurable integrable envelope (the book: an integrable
envelope), then `𝓕` is `P`-Glivenko–Cantelli (outer almost surely). Obtained from
`isGlivenkoCantelli_of_restrict` with `B_J = 𝒳₀ ∪ ⋯ ∪ 𝒳_{J−1}`. -/
theorem isGlivenkoCantelli_of_partition {𝓕 : Set (𝒳 → ℝ)} {X : ℕ → Set 𝒳}
    (hXm : ∀ j, MeasurableSet (X j)) (hdisj : Pairwise (Function.onFun Disjoint X))
    (hcov : ⋃ j, X j = univ)
    (hGC : ∀ j, IsGlivenkoCantelli P ((fun f => (X j).indicator f) '' 𝓕))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) :
    IsGlivenkoCantelli P 𝓕 := by
  refine isGlivenkoCantelli_of_restrict (B := fun J => ⋃ j ∈ Finset.range J, X j)
    (fun J => Finset.measurableSet_biUnion _ fun j _ => hXm j) (fun x => ?_)
    (IsGlivenkoCantelli.restrict_biUnion hdisj hGC) hFm hFi hF
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ j, X j)
  exact eventually_atTop.2 ⟨j + 1, fun J hJ => mem_biUnion (Finset.mem_range.2 (by omega)) hj⟩

end Partition

/-! ### Theorem 2.10.3 (i): symmetric convex hulls of Glivenko–Cantelli classes -/

section ConvexHull

/-- **Finite symmetric convex hulls preserve the Glivenko–Cantelli property** (the
finite-combination step of Theorem 2.10.3 (i), p. 281, "the supremum over the new class is equal
to the supremum over the original class"): if `𝓕` is `P`-Glivenko–Cantelli, so is `sconv 𝓕`
(finite combinations `∑ aᵢfᵢ` with `∑ |aᵢ| ≤ 1`), with the same majorant. -/
theorem isGlivenkoCantelli_sconv {𝓕 : Set (𝒳 → ℝ)} (h : IsGlivenkoCantelli P 𝓕) :
    IsGlivenkoCantelli P (sconv 𝓕) := by
  obtain ⟨h1, Δ, hm, hle, hae⟩ := h
  have hfun : ∀ {m : ℕ} (a : Fin m → ℝ) (f : Fin m → 𝒳 → ℝ),
      (∑ i, a i • f i) = fun x => ∑ i, a i * f i x := fun a f => by
    funext x; simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨?_, Δ, hm, fun n ω => iSup₂_le ?_, hae⟩
  · rintro _ ⟨m, a, f, hf, -, rfl⟩
    rw [hfun]
    exact integrable_finsetSum _ fun i _ => (h1 _ (hf i)).const_mul (a i)
  · rintro _ ⟨m, a, f, hf, ha, rfl⟩
    have hi : ∀ i, ENNReal.ofReal |empDev P canonSample n (f i) ω| ≤ Δ n ω := fun i =>
      (le_iSup₂ (f := fun g (_ : g ∈ 𝓕) => ENNReal.ofReal |empDev P canonSample n g ω|) _
        (hf i)).trans (hle n ω)
    rcases eq_or_ne (Δ n ω) ⊤ with hΔ | hΔ
    · rw [hΔ]; exact le_top
    have hi' : ∀ i, |empDev P canonSample n (f i) ω| ≤ (Δ n ω).toReal := fun i =>
      (ENNReal.ofReal_le_iff_le_toReal hΔ).1 (hi i)
    have hlin : empDev P canonSample n (∑ i, a i • f i) ω =
        ∑ i, a i * empDev P canonSample n (f i) ω := by
      rw [hfun, empDev_finsetSum n _ (fun i _ => (h1 _ (hf i)).const_mul (a i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [empDev, integral_const_mul]
      rw [← Finset.mul_sum]
      ring
    rw [hlin, ← ENNReal.ofReal_toReal hΔ]
    refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    calc ∑ i, |a i * empDev P canonSample n (f i) ω|
        ≤ ∑ i, |a i| * (Δ n ω).toReal := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi' i) (abs_nonneg _)
      _ = (∑ i, |a i|) * (Δ n ω).toReal := by rw [Finset.sum_mul]
      _ ≤ 1 * (Δ n ω).toReal := mul_le_mul_of_nonneg_right ha ENNReal.toReal_nonneg
      _ = (Δ n ω).toReal := one_mul _

/-- The book's `sconv_r 𝓕` (p. 280): sums `∑ᵢ λᵢfᵢ` of series with `fᵢ ∈ 𝓕`, `∑ |λᵢ| ≤ 1`,
converging both pointwise (at every argument) and in `L_r(P)`. -/
def seriesHullClass (r : ℝ≥0∞) (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) :
    Set (𝒳 → ℝ) :=
  {g | ∃ c : ℕ → ℝ, ∃ f : ℕ → 𝒳 → ℝ, (∀ i, f i ∈ 𝓕) ∧
    (∀ m, ∑ i ∈ Finset.range m, |c i| ≤ 1) ∧
    (∀ x, Tendsto (fun m => ∑ i ∈ Finset.range m, c i * f i x) atTop (𝓝 (g x))) ∧
    Tendsto (fun m => eLpNorm ((fun x => ∑ i ∈ Finset.range m, c i * f i x) - g) r P) atTop
      (𝓝 0)}

omit [IsProbabilityMeasure P] in
/-- `sconv_r 𝓕` lies in the closure `𝓕̄_r` (p. 280) of the finite hull `sconv 𝓕`: its partial
sums are finite symmetric convex combinations. -/
theorem seriesHullClass_subset_lpPointwiseClosure (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) :
    seriesHullClass r P 𝓕 ⊆ lpPointwiseClosure r P (sconv 𝓕) := by
  rintro g ⟨c, f, hf, hc, hpt, hL⟩
  refine ⟨fun m x => ∑ i ∈ Finset.range m, c i * f i x, fun m => ?_, hpt, hL⟩
  refine ⟨m, fun i => c i, fun i => f i, fun i => hf i, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => |c i|)]; exact hc m
  · funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range (fun i => c i * f i x) m).symm

/-- **Theorem 2.10.3 (i) (vdV&W (2023), p. 281)**, the library's general form: if `𝓕` is
`P`-Glivenko–Cantelli, so is the closure `𝓕̄₁` (pointwise and `L₁(P)` limits of sequences) of its
finite symmetric convex hull. This contains the book's `sconv₁ 𝓕`
(`isGlivenkoCantelli_seriesHullClass`). Proof: `isGlivenkoCantelli_sconv` and Theorem 2.10.2 (i)
(`IsGlivenkoCantelli.lpPointwiseClosure`). -/
theorem isGlivenkoCantelli_lpPointwiseClosure_sconv {𝓕 : Set (𝒳 → ℝ)}
    (h : IsGlivenkoCantelli P 𝓕) : IsGlivenkoCantelli P (lpPointwiseClosure 1 P (sconv 𝓕)) :=
  (isGlivenkoCantelli_sconv h).lpPointwiseClosure

/-- **Theorem 2.10.3 (i) (vdV&W (2023), p. 281)** as stated in the book: if `𝓕` is
`P`-Glivenko–Cantelli, so is `sconv₁ 𝓕` (`seriesHullClass 1 P 𝓕`). -/
theorem isGlivenkoCantelli_seriesHullClass {𝓕 : Set (𝒳 → ℝ)} (h : IsGlivenkoCantelli P 𝓕) :
    IsGlivenkoCantelli P (seriesHullClass 1 P 𝓕) :=
  (isGlivenkoCantelli_lpPointwiseClosure_sconv h).mono
    (seriesHullClass_subset_lpPointwiseClosure 1 𝓕)

end ConvexHull

/-! ### Theorem 2.10.27: Donsker classes from restrictions to a partition -/

section DonskerPartition

omit [MeasurableSpace 𝒳] in
/-- For a partition `{Xⱼ}`, the complement of `X₀ ∪ ⋯ ∪ X_{k−1}` is `⋃ⱼ X_{j+k}`. -/
theorem compl_biUnion_range_eq {X : ℕ → Set 𝒳} (hdisj : Pairwise (Function.onFun Disjoint X))
    (hcov : ⋃ j, X j = univ) (k : ℕ) :
    (⋃ j ∈ Finset.range k, X j)ᶜ = ⋃ j, X (j + k) := by
  ext x
  simp only [mem_compl_iff, mem_iUnion, Finset.mem_range, not_exists]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ j, X j)
    have hjk : k ≤ j := by
      by_contra hlt
      exact h j (by omega) hj
    exact ⟨j - k, by rwa [Nat.sub_add_cancel hjk]⟩
  · rintro ⟨j, hj⟩ i hi hxi
    exact Set.disjoint_left.1 (hdisj (show i ≠ j + k by omega)) hxi hj

omit [IsProbabilityMeasure P] in
/-- **`𝔾ₙ` is countably additive over disjoint restrictions**: for pairwise disjoint measurable
`sⱼ` and `f` integrable, `𝔾ₙ(f 1_{⋃ sⱼ}) = ∑ⱼ 𝔾ₙ(f 1_{sⱼ})`. -/
theorem hasSum_empProc_indicator {s : ℕ → Set 𝒳} (hsm : ∀ j, MeasurableSet (s j))
    (hdisj : Pairwise (Function.onFun Disjoint s)) {f : 𝒳 → ℝ} (hf : Integrable f P) {n : ℕ}
    (y : Fin n → 𝒳) :
    HasSum (fun j => empProc P ((s j).indicator f) y) (empProc P ((⋃ j, s j).indicator f) y) := by
  have hpt : ∀ z, HasSum (fun j => (s j).indicator f z) ((⋃ j, s j).indicator f z) := by
    intro z
    by_cases hz : z ∈ ⋃ j, s j
    · obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hz
      rw [indicator_of_mem hz]
      have := hasSum_single (f := fun j => (s j).indicator f z) j₀ fun j hj =>
        indicator_of_notMem (fun hzj => Set.disjoint_left.1 (hdisj hj) hzj hj₀) f
      simpa [indicator_of_mem hj₀] using this
    · rw [indicator_of_notMem hz]
      have : ∀ j, (s j).indicator f z = 0 := fun j =>
        indicator_of_notMem (fun hzj => hz (mem_iUnion.2 ⟨j, hzj⟩)) f
      simp [this]
  have hint : HasSum (fun j => ∫ z, (s j).indicator f z ∂P)
      (∫ z, (⋃ j, s j).indicator f z ∂P) := by
    simp only [integral_indicator (hsm _), integral_indicator (MeasurableSet.iUnion hsm)]
    exact hasSum_integral_iUnion hsm hdisj hf.integrableOn
  simp only [empProc]
  refine HasSum.mul_left _ ?_
  have := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => (hpt (y i)).sub hint
  simpa using this

/-- A real `HasSum` is controlled by the sum of the absolute values in `ℝ≥0∞`. -/
theorem ofReal_abs_le_tsum_of_hasSum {a : ℕ → ℝ} {s : ℝ} (h : HasSum a s) :
    ENNReal.ofReal |s| ≤ ∑' j, ENNReal.ofReal |a j| := by
  have ht : Tendsto (fun m => ENNReal.ofReal |∑ j ∈ Finset.range m, a j|) atTop
      (𝓝 (ENNReal.ofReal |s|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp
      h.tendsto_sum_nat)
  refine le_of_tendsto' ht fun m => ?_
  calc ENNReal.ofReal |∑ j ∈ Finset.range m, a j|
      ≤ ENNReal.ofReal (∑ j ∈ Finset.range m, |a j|) :=
        ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j ∈ Finset.range m, ENNReal.ofReal |a j| :=
        ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _
    _ ≤ ∑' j, ENNReal.ofReal |a j| := ENNReal.sum_le_tsum _

omit [IsProbabilityMeasure P] in
/-- Additivity of `𝔾ₙ` over finite sums of integrable functions. -/
theorem empProc_finsetSum {κ : Type*} (s : Finset κ) {g : κ → 𝒳 → ℝ}
    (hg : ∀ j ∈ s, Integrable (g j) P) {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (fun x => ∑ j ∈ s, g j x) y = ∑ j ∈ s, empProc P (g j) y := by
  simp only [empProc]
  rw [integral_finsetSum s hg, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib]

/-- **Theorem 2.10.27 (vdV&W (2023), p. 292)**, the library's `L₂(P)` form. Let `𝒳 = ⋃ⱼ 𝒳ⱼ` be a
partition into measurable sets, `𝓕` a class of measurable functions with a measurable envelope
`F ∈ L₂(P)`, each restriction `𝓕ⱼ = {f 1_{𝒳ⱼ} : f ∈ 𝓕}` satisfying `IsDonskerL2`, and let
`|𝔾ₙ(f 1_{𝒳ⱼ})| ≤ Dⱼ,ₙ` for `f ∈ 𝓕` with measurable `Dⱼ,ₙ` and `E Dⱼ,ₙ ≤ cⱼ` for all `n`, where
`∑ⱼ cⱼ < ∞` (the book's `E*‖𝔾ₙ‖_{𝓕ⱼ} ≤ C cⱼ` with the constant absorbed into `cⱼ` and the outer
expectation written through a measurable majorant). Then `𝓕` satisfies `IsDonskerL2`.

Deviations: the members of `𝓕` and the envelope `F` are measurable (the book: no measurability
beyond its outer expectations); the book assumes only an integrable envelope (`P*F < ∞`) and
derives total
boundedness of `𝓕` in `L₂(P)` from Sudakov's inequality applied to a Brownian motion built by the
Itô–Nisio theorem; here the envelope is square integrable and total boundedness follows directly
from the nets of the `𝓕ⱼ` and `‖F 1_{⋃_{j ≥ k} 𝒳ⱼ}‖_{P,2} → 0`. The proof is not the book's
(no Brownian bridge is constructed): asymptotic equicontinuity of `𝔾ₙ` on `𝓕` is checked
directly, splitting `𝔾ₙ(f − g)` into the finitely many pieces `𝔾ₙ((f − g)1_{𝒳ⱼ})`, `j < k`
(equicontinuity of each `𝓕ⱼ`), and the tail `𝔾ₙ(f 1_{⋃_{j ≥ k} 𝒳ⱼ}) − 𝔾ₙ(g 1_{⋃_{j ≥ k} 𝒳ⱼ})`,
bounded by `2 ∑_{j ≥ k} Dⱼ,ₙ` and controlled by Markov's inequality. -/
theorem isDonskerL2_of_partition {𝓕 : Set (𝒳 → ℝ)} {X : ℕ → Set 𝒳}
    (hXm : ∀ j, MeasurableSet (X j)) (hdisj : Pairwise (Function.onFun Disjoint X))
    (hcov : ⋃ j, X j = univ) (hm : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF2 : MemLp F 2 P) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hD : ∀ j, IsDonskerL2 P ((fun f => (X j).indicator f) '' 𝓕))
    (D : ℕ → ℕ → (ℕ → 𝒳) → ℝ≥0∞) (hDm : ∀ j n, Measurable (D j n))
    (hDle : ∀ j n ω, ∀ f ∈ 𝓕, ENNReal.ofReal
      |empProc P ((X j).indicator f) (fun i : Fin n => canonSample i ω)| ≤ D j n ω)
    {c : ℕ → ℝ≥0∞} (hDc : ∀ j n, ∫⁻ ω, D j n ω ∂canonLaw P ≤ c j) (hc : ∑' j, c j ≠ ⊤) :
    IsDonskerL2 P 𝓕 := by
  have h2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hF2.of_le (hm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f hf z).trans (le_abs_self _))
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (h2 f hf).integrable one_le_two
  set B : ℕ → Set 𝒳 := fun k => ⋃ j ∈ Finset.range k, X j with hBdef
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    Finset.measurableSet_biUnion _ fun j _ => hXm j
  have hBsum : ∀ (f : 𝒳 → ℝ) k, (B k).indicator f =
      fun x => ∑ j ∈ Finset.range k, (X j).indicator f x := fun f k =>
    Finset.indicator_biUnion _ _ fun i _ j _ hij => hdisj hij
  have hdecomp : ∀ (f : 𝒳 → ℝ) k, f =
      (fun x => ∑ j ∈ Finset.range k, (X j).indicator f x) + (B k)ᶜ.indicator f := by
    intro f k
    funext x
    rw [Pi.add_apply, ← congrFun (hBsum f k) x, indicator_self_add_compl_apply]
  -- the tail of the envelope vanishes in `L₂(P)`
  have htail : Tendsto (fun k => eLpNorm ((B k)ᶜ.indicator F) 2 P) atTop (𝓝 0) := by
    have hcovB : ∀ x, ∀ᶠ k in atTop, x ∈ B k := fun x => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ j, X j)
      exact eventually_atTop.2 ⟨j + 1, fun k hk =>
        mem_biUnion (Finset.mem_range.2 (by omega)) hj⟩
    have := tendsto_eLpNorm_sub_of_dominated (P := P) hF2.abs
      (a := fun k => (B k).indicator F) (f := F) (fun k => hFm.indicator (hBm k)) hFm
      (fun k x => by
        by_cases hx : x ∈ B k
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx])
      (fun x => tendsto_const_nhds.congr' ((hcovB x).mono fun k hk =>
        (indicator_of_mem hk F).symm))
    refine this.congr fun k => ?_
    have he : (B k).indicator F - F = -(B k)ᶜ.indicator F := by
      funext x
      by_cases hx : x ∈ B k
      · simp [hx]
      · simp [hx]
    rw [he, eLpNorm_neg]
  -- the tail of `𝔾ₙ` is controlled by `∑_{j ≥ k} D_{j,n}`
  have htailG : ∀ k n ω, ∀ f ∈ 𝓕, ENNReal.ofReal
      |empProc P ((B k)ᶜ.indicator f) (fun i : Fin n => canonSample i ω)| ≤
        ∑' j, D (j + k) n ω := by
    intro k n ω f hf
    have hc' : (B k)ᶜ = ⋃ j, X (j + k) := compl_biUnion_range_eq hdisj hcov k
    rw [hc']
    refine (ofReal_abs_le_tsum_of_hasSum (hasSum_empProc_indicator (fun j => hXm (j + k))
      (fun i j hij => hdisj (show i + k ≠ j + k by omega)) (hint f hf) _)).trans ?_
    exact ENNReal.tsum_le_tsum fun j => hDle (j + k) n ω f hf
  refine ⟨h2, fun ε hε => ?_, fun x hx η hη => ?_⟩
  · ---------------- total boundedness
    obtain ⟨k, hk⟩ := (htail.eventually (gt_mem_nhds
      (ENNReal.ofReal_pos.2 (show 0 < ε / 4 by positivity)))).exists
    set r : ℝ := ε / (4 * ((k : ℝ) + 1)) with hr
    have hr0 : 0 < r := by positivity
    obtain ⟨N, hNsub, hN⟩ := exists_finset_net_pi (ι := Fin k)
      (𝓕 := fun i => (fun f => (X i).indicator f) '' 𝓕) (Q := P) (p := 2)
      (fun i => (hD i).2.1) hr0
    classical
    let S' : Finset (𝒳 → ℝ) := N.image fun g x => ∑ i, g i x
    have hnet : ∀ f ∈ 𝓕, ∃ s ∈ S', eLpNorm (f - s) 2 P < ENNReal.ofReal (ε / 2) := by
      intro f hf
      obtain ⟨g, hgN, hg⟩ := hN (fun i => (X i).indicator f)
        (fun i _ => mem_image_of_mem _ hf)
      refine ⟨fun x => ∑ i, g i x, Finset.mem_image_of_mem _ hgN, ?_⟩
      have hgm : ∀ i, Measurable (g i) := fun i => by
        obtain ⟨f', hf', he⟩ := hNsub hgN i (mem_univ i)
        rw [← he]; exact (hm f' hf').indicator (hXm i)
      have hfs : f - (fun x => ∑ i, g i x) =
          (fun x => ∑ i : Fin k, ((X i).indicator f - g i) x) + (B k)ᶜ.indicator f := by
        conv_lhs => rw [hdecomp f k]
        funext x
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib]
        rw [← Fin.sum_univ_eq_sum_range (fun j => (X j).indicator f x) k]
        ring
      rw [hfs]
      have hsum : eLpNorm (fun x => ∑ i : Fin k, ((X i).indicator f - g i) x) 2 P ≤
          ∑ i : Fin k, ENNReal.ofReal r := by
        have heq : (fun x => ∑ i : Fin k, ((X i).indicator f - g i) x) =
            ∑ i : Fin k, ((X i).indicator f - g i) := by
          funext x; simp [Finset.sum_apply]
        rw [heq]
        refine (eLpNorm_sum_le one_le_two).trans ?_
        exact Finset.sum_le_sum fun i _ => (hg i).le
      have hsum' : ∑ i : Fin k, ENNReal.ofReal r ≤ ENNReal.ofReal (ε / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hr, mul_div_assoc']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have htl : eLpNorm ((B k)ᶜ.indicator f) 2 P < ENNReal.ofReal (ε / 4) := by
        refine lt_of_le_of_lt (eLpNorm_mono
          ((hm f hf).indicator (hBm k).compl).aestronglyMeasurable fun z => ?_) hk
        by_cases hz : z ∈ (B k)ᶜ
        · simp only [indicator_of_mem hz, Real.norm_eq_abs]
          exact (hF f hf z).trans (le_abs_self _)
        · simp [indicator_of_notMem hz]
      calc eLpNorm ((fun x => ∑ i : Fin k, ((X i).indicator f - g i) x) + (B k)ᶜ.indicator f) 2 P
          ≤ eLpNorm (fun x => ∑ i : Fin k, ((X i).indicator f - g i) x) 2 P +
              eLpNorm ((B k)ᶜ.indicator f) 2 P := by
            exact eLpNorm_add_le one_le_two
        _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
            ENNReal.add_lt_add_of_le_of_lt
              ((hsum.trans hsum').trans_lt ENNReal.ofReal_lt_top).ne (hsum.trans hsum') htl
        _ = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    obtain ⟨T, hT, hTnet⟩ := exists_finset_net_subset_of_net one_le_two subset_rfl S' hnet
    refine ⟨T, hT, fun f hf => ?_⟩
    obtain ⟨t, ht, hft⟩ := hTnet f hf
    exact ⟨t, ht, hft.trans_eq (ofReal_half_add_half hε)⟩
  · ---------------- asymptotic equicontinuity
    -- the tail index `k`
    set u : ℝ≥0∞ := η / 2 with hu
    have hu0 : u ≠ 0 := (ENNReal.half_pos hη.ne').ne'
    set v : ℝ≥0∞ := ENNReal.ofReal (x / 4) with hv
    have hv0 : v ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_sum_nat_add c hc).eventually (gt_mem_nhds
      (show (0 : ℝ≥0∞) < u * v from ENNReal.mul_pos hu0 hv0))).exists
    -- the head: equicontinuity of `𝓕₀, …, 𝓕_{k−1}`
    set x' : ℝ := x / (2 * ((k : ℝ) + 1)) with hx'
    have hx'0 : 0 < x' := by positivity
    set η' : ℝ≥0∞ := u / ((k : ℝ≥0∞) + 1) with hη'
    have hk1 : ((k : ℝ≥0∞) + 1) ≠ 0 := by positivity
    have hk1' : ((k : ℝ≥0∞) + 1) ≠ ⊤ := by simp
    have hη'0 : 0 < η' := ENNReal.div_pos hu0 hk1'
    choose δ hδ hδev using fun j => (hD j).2.2 x' hx'0 η' hη'0
    set δ₀ : ℝ := (Finset.range (k + 1)).inf' ⟨0, by simp⟩ δ with hδ₀
    have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun j _ => hδ j
    have hδ₀le : ∀ j < k, δ₀ ≤ δ j := fun j hj =>
      Finset.inf'_le _ (Finset.mem_range.2 (by omega))
    refine ⟨δ₀, hδ₀pos, ?_⟩
    have hall := (Filter.eventually_all_finset (Finset.range k)).2 fun j _ => hδev j
    filter_upwards [hall] with n hn
    set y : (ℕ → 𝒳) → Fin n → 𝒳 := fun ω i => canonSample i ω
    set E : ℕ → Set (ℕ → 𝒳) := fun j => {ω | ∃ f ∈ (fun f => (X j).indicator f) '' 𝓕,
      ∃ g ∈ (fun f => (X j).indicator f) '' 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal (δ j) ∧
        x' < |empProc P (f - g) (y ω)|}
    set Tk : (ℕ → 𝒳) → ℝ≥0∞ := fun ω => ∑' j, D (j + k) n ω
    have hTm : Measurable Tk := Measurable.tsum fun j => hDm (j + k) n
    have hsub : {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ₀ ∧
        x < |empProc P (f - g) (y ω)|} ⊆ (⋃ j ∈ Finset.range k, E j) ∪ {ω | v ≤ Tk ω} := by
      rintro ω ⟨f, hf, g, hg, hfg, hx⟩
      by_contra hcon
      simp only [mem_union, mem_iUnion, Finset.mem_range, not_or, not_exists] at hcon
      obtain ⟨hE, hT⟩ := hcon
      replace hT : Tk ω < v := not_le.1 hT
      -- head pieces are small
      have hhead : ∀ j < k, |empProc P ((X j).indicator f - (X j).indicator g) (y ω)| ≤ x' := by
        intro j hj
        by_contra hlt
        refine hE j hj ⟨_, mem_image_of_mem _ hf, _, mem_image_of_mem _ hg, ?_, not_le.1 hlt⟩
        refine lt_of_le_of_lt ?_ (hfg.trans_le (ENNReal.ofReal_le_ofReal (hδ₀le j hj)))
        have hind : (X j).indicator f - (X j).indicator g = (X j).indicator (f - g) := by
          funext z
          by_cases hz : z ∈ X j
          · simp [indicator_of_mem hz]
          · simp [indicator_of_notMem hz]
        rw [hind]
        refine eLpNorm_mono (((hm f hf).sub (hm g hg)).indicator (hXm j)).aestronglyMeasurable
          fun z => ?_
        by_cases hz : z ∈ X j
        · simp [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      -- tail pieces are small
      have htl : ∀ h ∈ 𝓕, |empProc P ((B k)ᶜ.indicator h) (y ω)| < x / 4 := fun h hh => by
        have := (htailG k n ω h hh).trans_lt hT
        rwa [hv, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this
      -- decomposition of `𝔾ₙ(f − g)`
      have hintX : ∀ h ∈ 𝓕, ∀ j, Integrable ((X j).indicator h) P := fun h hh j =>
        (hint h hh).indicator (hXm j)
      have hintT : ∀ h ∈ 𝓕, Integrable ((B k)ᶜ.indicator h) P := fun h hh =>
        (hint h hh).indicator (hBm k).compl
      have hdec : empProc P (f - g) (y ω) =
          ∑ j ∈ Finset.range k, empProc P ((X j).indicator f - (X j).indicator g) (y ω) +
            (empProc P ((B k)ᶜ.indicator f) (y ω) - empProc P ((B k)ᶜ.indicator g) (y ω)) := by
        have hfg' : f - g = (fun z => ∑ j ∈ Finset.range k,
            ((X j).indicator f - (X j).indicator g) z) +
            ((B k)ᶜ.indicator f - (B k)ᶜ.indicator g) := by
          conv_lhs => rw [hdecomp f k, hdecomp g k]
          funext z
          simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib]
          ring
        rw [hfg', empProc_add, empProc_finsetSum _ (fun j _ => (hintX f hf j).sub (hintX g hg j)),
          empProc_sub (hintT f hf) (hintT g hg)]
        · exact integrable_finsetSum _ fun j _ => (hintX f hf j).sub (hintX g hg j)
        · exact (hintT f hf).sub (hintT g hg)
      have hsumle : |∑ j ∈ Finset.range k,
          empProc P ((X j).indicator f - (X j).indicator g) (y ω)| ≤ k * x' :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj =>
          hhead j (Finset.mem_range.1 hj)).trans (by simp))
      have hkx : (k : ℝ) * x' ≤ x / 2 := by
        rw [hx', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h1 := htl f hf
      have h2 := htl g hg
      rw [hdec] at hx
      have h3 := abs_add_le (∑ j ∈ Finset.range k,
        empProc P ((X j).indicator f - (X j).indicator g) (y ω))
        (empProc P ((B k)ᶜ.indicator f) (y ω) - empProc P ((B k)ᶜ.indicator g) (y ω))
      have h4 := abs_sub (empProc P ((B k)ᶜ.indicator f) (y ω))
        (empProc P ((B k)ᶜ.indicator g) (y ω))
      linarith
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have hhead : canonLaw P (⋃ j ∈ Finset.range k, E j) ≤ u := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc ∑ j ∈ Finset.range k, canonLaw P (E j) ≤ ∑ j ∈ Finset.range k, η' :=
            Finset.sum_le_sum fun j hj => hn j hj
        _ = k * η' := by simp
        _ ≤ ((k : ℝ≥0∞) + 1) * η' := by gcongr; exact le_self_add
        _ = u := ENNReal.mul_div_cancel hk1 hk1'
    have htailm : canonLaw P {ω | v ≤ Tk ω} ≤ u := by
      refine (meas_ge_le_lintegral_div hTm.aemeasurable hv0 ENNReal.ofReal_ne_top).trans ?_
      refine ENNReal.div_le_of_le_mul ?_
      rw [lintegral_tsum fun j => (hDm (j + k) n).aemeasurable]
      exact (ENNReal.tsum_le_tsum fun j => hDc (j + k) n).trans hk.le
    calc canonLaw P (⋃ j ∈ Finset.range k, E j) + canonLaw P {ω | v ≤ Tk ω} ≤ u + u :=
          add_le_add hhead htailm
      _ = η := ENNReal.add_halves η

/-- **Theorem 2.10.27 (vdV&W (2023), p. 292) in the book's Donsker predicate**: as
`isDonskerL2_of_partition`, with each restriction `𝓕ⱼ` `P`-Donsker (`IsDonsker`, p. 130) and the
conclusion that the nonempty class `𝓕` is `P`-Donsker. The square-integrable envelope converts
between `IsDonsker` and `IsDonskerL2` (`IsDonsker.isDonskerL2`, `IsDonskerL2.isDonsker`). -/
theorem isDonsker_of_partition {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] {X : ℕ → Set 𝒳}
    (hXm : ∀ j, MeasurableSet (X j)) (hdisj : Pairwise (Function.onFun Disjoint X))
    (hcov : ⋃ j, X j = univ) (hm : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF2 : MemLp F 2 P) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hD : ∀ j, IsDonsker P ((fun f => (X j).indicator f) '' 𝓕))
    (D : ℕ → ℕ → (ℕ → 𝒳) → ℝ≥0∞) (hDm : ∀ j n, Measurable (D j n))
    (hDle : ∀ j n ω, ∀ f ∈ 𝓕, ENNReal.ofReal
      |empProc P ((X j).indicator f) (fun i : Fin n => canonSample i ω)| ≤ D j n ω)
    {c : ℕ → ℝ≥0∞} (hDc : ∀ j n, ∫⁻ ω, D j n ω ∂canonLaw P ≤ c j) (hc : ∑' j, c j ≠ ⊤) :
    IsDonsker P 𝓕 := by
  have hFj : ∀ j, ∀ h ∈ (fun f => (X j).indicator f) '' 𝓕, ∀ z, |h z| ≤ F z := by
    rintro j _ ⟨f, hf, rfl⟩ z
    by_cases hz : z ∈ X j
    · simp only [indicator_of_mem hz]; exact hF f hf z
    · simp only [indicator_of_notMem hz, abs_zero]; exact (abs_nonneg _).trans (hF f hf z)
  have hmj : ∀ j, ∀ h ∈ (fun f => (X j).indicator f) '' 𝓕, Measurable h := by
    rintro j _ ⟨f, hf, rfl⟩
    exact (hm f hf).indicator (hXm j)
  have h2 : ∀ {𝓖 : Set (𝒳 → ℝ)}, (∀ h ∈ 𝓖, Measurable h) → (∀ h ∈ 𝓖, ∀ z, |h z| ≤ F z) →
      ∀ h ∈ 𝓖, MemLp h 2 P := fun hm' hF' h hh =>
    hF2.of_le (hm' h hh).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF' h hh z).trans (le_abs_self _))
  have hL2 := isDonskerL2_of_partition hXm hdisj hcov hm hFm hF2 hF
    (fun j => (hD j).isDonskerL2 (hmj j) (h2 (hmj j) (hFj j))
      (fun h hh => abs_integral_le_integral_of_envelope (hF2.integrable one_le_two) (hFj j) hh))
    D hDm hDle hDc hc
  exact hL2.isDonsker hm (hF2.integrable one_le_two) hF

end DonskerPartition

end EmpiricalProcess
