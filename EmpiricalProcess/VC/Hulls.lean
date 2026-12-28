/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Subgraph
import EmpiricalProcess.VC.Permanence
import EmpiricalProcess.VC.PermanenceClosure
import EmpiricalProcess.Entropy.Packing
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Convex hulls, VC-hull classes and VC-major classes

van der Vaart and Wellner (2023), §2.6.3 "Convex Hulls and VC-Hull Classes" (pp. 207–211) and
§2.6.4 "VC-Major Classes" (pp. 211–212).

## Definitions (pp. 207, 211)

* `sconv 𝓕`: the symmetric convex hull, the functions `∑ᵢ αᵢ fᵢ` with `∑ᵢ |αᵢ| ≤ 1`, `fᵢ ∈ 𝓕`
  (p. 207). The convex hull `conv 𝓕` is Mathlib's `convexHull ℝ 𝓕`.
* `IsVCHull 𝓕`: every `f ∈ 𝓕` is a pointwise limit of a sequence in `sconv 𝓖` for a VC-subgraph
  class `𝓖` (p. 207). `IsVCHullForSets 𝓕`: the same with `𝓖` the indicators of a VC-class of
  sets (the library's reading of "`𝓖` can be taken equal to a class of indicator functions").
* `IsVCMajor 𝓕`: the sets `{x : f x > t}`, `f ∈ 𝓕`, `t ∈ ℝ`, form a VC-class (p. 211).

## Main results

* `sconv_subset_convexHull`: `sconv 𝓕 ⊆ conv(𝓕 ∪ −𝓕 ∪ {0})` (p. 209, after the proof of
  Theorem 2.6.9).
* `exists_mem_convexHull_eLpNorm_sub_le`: an `ε`-approximation of `𝓕` by `𝓖` in `L_p(Q)`,
  `p ≥ 1`, gives an `ε`-approximation of `conv 𝓕` by `conv 𝓖` (first sentence of the proof of
  Theorem 2.6.9, p. 208).
* **Maurey's lemma** (`exists_sum_sub_lintegral_sq_le`, `exists_avg_eLpNorm_sq_le`): the
  `L₂(Q)` core of the proof of Lemma 2.6.11 (pp. 209–210), with the book's probabilistic
  argument replaced by a deterministic greedy induction (library's proof).
* **Lemma 2.6.11 for `r = 2`** (`exists_net_convexHull_card_le_multichoose`,
  `lpPackingNumber_convexHull_le_multichoose`).
* `IsVCMajor.isVCHullForSets`, `IsVCHullForSets.isVCHull`: a VC-major class of `[0, 1]`-valued
  functions is VC-hull for sets, with the book's discretization `∑ᵢ m⁻¹ 1{f > i/m}` and the
  uniform rate `1/m` (`abs_vcMajorApprox_sub_le`; p. 211, first paragraph of §2.6.4).
  `IsVCMajor.isVCHullForSets_smul`: a VC-major class bounded by `M` is `3M` times a VC-hull class
  for sets (the book's "scalar multiples of VC-hull classes").
* `isVCSubgraph_indicatorClass_iff`: the indicators of `𝒞` are VC-subgraph iff `𝒞` is VC.

## Elsewhere and not formalized

Theorem 2.6.9 for `r = 2` is in `VC/HullEntropy.lean` (its `sconv` form in `VC/HullsEntropy.lean`);
Lemma 2.6.11 for every `r ≥ 1` is in `VC/MaureyLp.lean` and Theorem 2.6.9 for every `1 < r < ∞`
in `VC/HullEntropyLp.lean`; Theorem 2.6.13 for `V > 2` is in `VC/HullPolyEntropy.lean` and for
`V = 2` (for `ε ≤ 1/2`) and `0 < V < 2` (with the book's exponents) in
`VC/HullEntropyBoundary.lean`. Theorem 2.6.15 for bounded envelopes (the VC-major step of the
p. 211 remark) is `isDonsker_of_isVCMajor_bounded` (`Donsker/VCMajor.lean`), and in full, with
`∫₀^∞ √(P(F > x)) dx < ∞`, `isDonsker_of_isVCMajor` (`Donsker/VCMajorUnbounded.lean`). The
remark of p. 211 that suitably measurable bounded VC-hull classes (sequential closures of `sconv`
of VC classes) are universally Donsker is `isDonsker_of_tendsto_sconv_bounded`, with the case
for sets `isDonsker_of_tendsto_sconv_indicator` and, for square integrable envelopes,
`isDonsker_of_tendsto_sconv` (`Donsker/VCHullDonsker.lean`).
Corollary 2.6.12 is `lpPackingNumber_le_of_tendsto_sconv` (`VC/HullsEntropy.lean`; with the
corrected exponent `2V/(V+1)`) and Lemma 2.6.14 is `lpPackingNumber_le_of_isVCMajor`
(`VC/MajorEntropy.lean`; nonnegative `f`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

variable {α : Type*}

/-! ### Definitions -/

/-- The symmetric convex hull `sconv 𝓕` (van der Vaart and Wellner 2023, p. 207): the functions
`∑_{i=1}^m αᵢ fᵢ` with `∑ᵢ |αᵢ| ≤ 1` and each `fᵢ ∈ 𝓕` (repetitions allowed). The empty sum
`m = 0` is allowed, so `0 ∈ sconv 𝓕` always and `sconv ∅ = {0}` (`sconv_empty`). -/
def sconv (𝓕 : Set (α → ℝ)) : Set (α → ℝ) :=
  {h | ∃ (m : ℕ) (a : Fin m → ℝ) (f : Fin m → α → ℝ), (∀ i, f i ∈ 𝓕) ∧ ∑ i, |a i| ≤ 1 ∧
    h = ∑ i, a i • f i}

/-- The indicators `1_C`, `C ∈ 𝒞`, of a class of sets. -/
noncomputable def indicatorClass (𝒞 : Set (Set α)) : Set (α → ℝ) := (fun C => C.indicator 1) '' 𝒞

/-- **VC-hull class** (p. 207): there is a VC-subgraph class `𝓖` such that every `f ∈ 𝓕` is the
pointwise limit of a sequence in `sconv 𝓖`. Unlike the book, measurability is not required. -/
def IsVCHull (𝓕 : Set (α → ℝ)) : Prop :=
  ∃ 𝓖 : Set (α → ℝ), IsVCSubgraph 𝓖 ∧ ∀ f ∈ 𝓕, ∃ u : ℕ → α → ℝ, (∀ m, u m ∈ sconv 𝓖) ∧
    ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x))

/-- **VC-hull class for sets** (p. 207): as `IsVCHull`, with `𝓖` the indicators of a VC-class of
sets (the library's reading of the book's "`𝓖` can be taken equal to a class of indicator
functions"; by `isVCSubgraph_indicatorClass_iff` the indicators of `𝒞` are VC-subgraph exactly
when `𝒞` is a VC-class). -/
def IsVCHullForSets (𝓕 : Set (α → ℝ)) : Prop :=
  ∃ 𝒞 : Set (Set α), IsVCClass 𝒞 ∧ ∀ f ∈ 𝓕, ∃ u : ℕ → α → ℝ,
    (∀ m, u m ∈ sconv (indicatorClass 𝒞)) ∧ ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x))

/-- The sets `{x : t < f x}`, `f ∈ 𝓕`, `t ∈ ℝ`. -/
def upperLevelSets (𝓕 : Set (α → ℝ)) : Set (Set α) :=
  {C | ∃ f ∈ 𝓕, ∃ t : ℝ, C = {x | t < f x}}

/-- **VC-major class** (p. 211): the sets `{x : f(x) > t}`, `f ∈ 𝓕`, `t ∈ ℝ`, form a VC-class. -/
def IsVCMajor (𝓕 : Set (α → ℝ)) : Prop := IsVCClass (upperLevelSets 𝓕)

/-! ### Elementary facts -/

/-- Every member of `𝓕` is in `sconv 𝓕`. -/
theorem subset_sconv (𝓕 : Set (α → ℝ)) : 𝓕 ⊆ sconv 𝓕 := fun f hf =>
  ⟨1, fun _ => 1, fun _ => f, fun _ => hf, by simp, by simp⟩

theorem sconv_mono {𝓕 𝓖 : Set (α → ℝ)} (h : 𝓕 ⊆ 𝓖) : sconv 𝓕 ⊆ sconv 𝓖 := by
  rintro _ ⟨m, a, f, hf, ha, rfl⟩
  exact ⟨m, a, f, fun i => h (hf i), ha, rfl⟩

/-- The symmetric convex hull of the empty class is `{0}` (the empty sum). -/
theorem sconv_empty : sconv (∅ : Set (α → ℝ)) = {0} := by
  ext h
  constructor
  · rintro ⟨m, a, f, hf, -, rfl⟩
    rcases m with _ | m
    · simp
    · exact absurd (hf 0) (Set.notMem_empty _)
  · rintro rfl
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, by simp⟩

/-- `sconv 𝓕` is closed under `a • h₁ + b • h₂` with `|a| + |b| ≤ 1`. -/
theorem smul_add_smul_mem_sconv {𝓕 : Set (α → ℝ)} {h₁ h₂ : α → ℝ} (h₁m : h₁ ∈ sconv 𝓕)
    (h₂m : h₂ ∈ sconv 𝓕) {a b : ℝ} (hab : |a| + |b| ≤ 1) : a • h₁ + b • h₂ ∈ sconv 𝓕 := by
  obtain ⟨m₁, a₁, f₁, hf₁, ha₁, rfl⟩ := h₁m
  obtain ⟨m₂, a₂, f₂, hf₂, ha₂, rfl⟩ := h₂m
  refine ⟨m₁ + m₂, Fin.append (fun i => a * a₁ i) (fun i => b * a₂ i), Fin.append f₁ f₂,
    fun i => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hf₁ i
    · simpa using hf₂ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, abs_mul, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left ha₁ (abs_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left ha₂ (abs_nonneg b)
    linarith
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

/-- **p. 209.** `sconv 𝓕 ⊆ conv(𝓕 ∪ −𝓕 ∪ {0})`; hence entropy bounds for convex hulls give bounds
for symmetric convex hulls. -/
theorem sconv_subset_convexHull (𝓕 : Set (α → ℝ)) :
    sconv 𝓕 ⊆ convexHull ℝ (𝓕 ∪ -𝓕 ∪ {0}) := by
  rintro h ⟨m, a, f, hf, ha, rfl⟩
  set S := 𝓕 ∪ -𝓕 ∪ {0}
  have hconv := convex_convexHull ℝ S
  have h0 : (0 : α → ℝ) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  set y : Fin m → α → ℝ := fun i => if 0 ≤ a i then f i else -f i
  have hy : ∀ i, y i ∈ convexHull ℝ S := fun i => by
    refine subset_convexHull ℝ S ?_
    by_cases hi : 0 ≤ a i
    · simp [S, y, hi, hf i]
    · simp [S, y, hi, Set.mem_neg, hf i]
  have hay : ∀ i, a i • f i = |a i| • y i := fun i => by
    by_cases hi : 0 ≤ a i
    · simp [y, hi, abs_of_nonneg hi]
    · simp [y, hi, abs_of_neg (not_le.1 hi)]
  simp_rw [hay]
  set t := ∑ i, |a i|
  rcases (Finset.sum_nonneg fun i _ => abs_nonneg (a i) : 0 ≤ t).eq_or_lt with ht | ht
  · have hz : ∀ i, |a i| = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (a i)).1 ht.symm i
        (Finset.mem_univ i)
    simpa [hz] using h0
  · have hz : ∑ i, (|a i| / t) • y i ∈ convexHull ℝ S :=
      hconv.sum_mem (fun i _ => div_nonneg (abs_nonneg _) ht.le)
        (by rw [← Finset.sum_div]; exact div_self ht.ne') fun i _ => hy i
    have := hconv.smul_mem_of_zero_mem h0 hz ⟨ht.le, ha⟩
    convert this using 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_div_cancel₀ _ ht.ne']

/-- A VC-subgraph class is VC-hull. -/
theorem IsVCSubgraph.isVCHull {𝓕 : Set (α → ℝ)} (h : IsVCSubgraph 𝓕) : IsVCHull 𝓕 :=
  ⟨𝓕, h, fun f hf => ⟨fun _ => f, fun _ => subset_sconv 𝓕 hf, fun _ => tendsto_const_nhds⟩⟩

/-- The subgraph of an indicator: `{(x, t) : t < 1_C(x)} = (C × (−∞, 1)) ∪ (α × (−∞, 0))`. -/
theorem subgraph_indicator (C : Set α) :
    subgraph (C.indicator 1) = C ×ˢ Iio 1 ∪ (univ : Set α) ×ˢ Iio 0 := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ C
  · simp only [mem_subgraph, indicator_of_mem hx, Pi.one_apply, mem_union, mem_prod, hx,
      mem_Iio, true_and, mem_univ]
    constructor
    · exact Or.inl
    · rintro (h | h) <;> linarith
  · simp [hx]

/-- The indicators of a VC-class of sets form a VC-subgraph class. -/
theorem isVCSubgraph_indicatorClass {𝒞 : Set (Set α)} (h : IsVCClass 𝒞) :
    IsVCSubgraph (indicatorClass 𝒞) := by
  have := (h.prod (isVCClass_singleton (Iio (1 : ℝ)))).union
    (isVCClass_singleton ((univ : Set α) ×ˢ Iio (0 : ℝ)))
  refine this.mono ?_
  rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
  exact ⟨C ×ˢ Iio 1, ⟨C, hC, Iio 1, rfl, rfl⟩, _, rfl, (subgraph_indicator C).symm⟩

/-- Conversely, if the indicators of `𝒞` form a VC-subgraph class, `𝒞` is a VC-class: the
subgraphs traced on the level `t = 1/2` are the sets of `𝒞`. -/
theorem isVCClass_of_isVCSubgraph_indicatorClass {𝒞 : Set (Set α)}
    (h : IsVCSubgraph (indicatorClass 𝒞)) : IsVCClass 𝒞 := by
  refine (IsVCClass.preimage (fun x : α => (x, (1 / 2 : ℝ))) h).mono ?_
  intro C hC
  refine ⟨subgraph (C.indicator 1), ⟨_, ⟨C, hC, rfl⟩, rfl⟩, ?_⟩
  ext x
  by_cases hx : x ∈ C
  · simp [hx]
    norm_num
  · simp [hx]

theorem isVCSubgraph_indicatorClass_iff {𝒞 : Set (Set α)} :
    IsVCSubgraph (indicatorClass 𝒞) ↔ IsVCClass 𝒞 :=
  ⟨isVCClass_of_isVCSubgraph_indicatorClass, isVCSubgraph_indicatorClass⟩

/-- A VC-hull class for sets is a VC-hull class. -/
theorem IsVCHullForSets.isVCHull {𝓕 : Set (α → ℝ)} (h : IsVCHullForSets 𝓕) : IsVCHull 𝓕 := by
  obtain ⟨𝒞, h𝒞, hF⟩ := h
  exact ⟨_, isVCSubgraph_indicatorClass h𝒞, hF⟩

/-! ### §2.6.4: bounded VC-major classes are VC-hull for sets (p. 211) -/

/-- The book's discretization `f_m = ∑_{i=1}^m m⁻¹ 1{f > i/m}` (p. 211), indexed here by
`n = m`, `i ∈ {0, …, n − 1}` standing for the book's `i + 1`. -/
noncomputable def vcMajorApprox (f : α → ℝ) (n : ℕ) : α → ℝ :=
  ∑ i : Fin n, ((n : ℝ)⁻¹) • {x | ((i : ℝ) + 1) / n < f x}.indicator 1

/-- The count behind `vcMajorApprox`: for `y ∈ [0, 1]` and `n ≥ 1`,
`n⁻¹ #{i < n : (i + 1)/n < y}` is within `1/n` of `y` (from below). -/
theorem vcMajorApprox_apply_bounds {f : α → ℝ} {n : ℕ} (hn : 0 < n) {x : α}
    (h0 : 0 ≤ f x) (h1 : f x ≤ 1) :
    f x - (n : ℝ)⁻¹ ≤ vcMajorApprox f n x ∧ vcMajorApprox f n x ≤ f x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set y := f x
  set K := ⌈(n : ℝ) * y⌉₊ with hK
  have hval : vcMajorApprox f n x = (n : ℝ)⁻¹ * ((K - 1 : ℕ) : ℝ) := by
    simp only [vcMajorApprox, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun i => {x | ((i : ℝ) + 1) / n < f x}.indicator (1 : α → ℝ) x) n]
    congr 1
    have hcond : ∀ i : ℕ, (((i : ℝ) + 1) / n < y ↔ i < K - 1) := by
      intro i
      rw [div_lt_iff₀ hnR, mul_comm, show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; ring,
        ← Nat.lt_ceil]
      omega
    have hKn : K ≤ n := Nat.ceil_le.2 (by nlinarith)
    have : ∀ i ∈ Finset.range n, {x | ((i : ℝ) + 1) / n < f x}.indicator (1 : α → ℝ) x =
        if i < K - 1 then 1 else 0 := by
      intro i _
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      by_cases hi : i < K - 1
      · have : ((i : ℝ) + 1) / n < f x := (hcond i).2 hi
        simp [hi, this]
      · have : ¬ ((i : ℝ) + 1) / n < f x := fun h => hi ((hcond i).1 h)
        simp [hi, this]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    have hset : (Finset.range n).filter (fun i => i < K - 1) = Finset.range (K - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset, Finset.card_range]
  have hle : (K : ℝ) < n * y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hge : (n : ℝ) * y ≤ K := Nat.le_ceil _
  have hsub : (K : ℝ) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h]
    · rw [Nat.cast_sub h]; simp
  have hsub' : ((K - 1 : ℕ) : ℝ) ≤ n * y := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h]; positivity
    · rw [Nat.cast_sub h]; push_cast; linarith
  rw [hval]
  constructor
  · rw [← sub_nonneg]
    have : (n : ℝ)⁻¹ * ((K - 1 : ℕ) : ℝ) - (y - (n : ℝ)⁻¹) =
        (n : ℝ)⁻¹ * (((K - 1 : ℕ) : ℝ) - (n * y - 1)) := by field_simp
    rw [this]
    exact mul_nonneg (inv_nonneg.2 hnR.le) (by linarith)
  · calc (n : ℝ)⁻¹ * ((K - 1 : ℕ) : ℝ) ≤ (n : ℝ)⁻¹ * (n * y) :=
          mul_le_mul_of_nonneg_left hsub' (inv_nonneg.2 hnR.le)
      _ = y := by field_simp

/-- `vcMajorApprox f n ∈ sconv` of the indicators of the upper level sets of `f`. -/
theorem vcMajorApprox_mem_sconv {𝓕 : Set (α → ℝ)} {f : α → ℝ} (hf : f ∈ 𝓕) (n : ℕ) :
    vcMajorApprox f n ∈ sconv (indicatorClass (upperLevelSets 𝓕)) := by
  refine ⟨n, fun _ => (n : ℝ)⁻¹, fun i => {x | ((i : ℝ) + 1) / n < f x}.indicator 1,
    fun i => ⟨_, ⟨f, hf, _, rfl⟩, rfl⟩, ?_, rfl⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · simp [abs_of_nonneg, (Nat.cast_pos.2 h).ne']

/-- The uniform rate (p. 211): for `f` with values in `[0, 1]`, `|f_n − f| ≤ 1/n`. -/
theorem abs_vcMajorApprox_sub_le {f : α → ℝ} {n : ℕ} (hn : 0 < n) {x : α} (h0 : 0 ≤ f x)
    (h1 : f x ≤ 1) : |vcMajorApprox f n x - f x| ≤ (n : ℝ)⁻¹ := by
  obtain ⟨ha, hb⟩ := vcMajorApprox_apply_bounds hn h0 h1
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_vcMajorApprox {f : α → ℝ} {x : α} (h0 : 0 ≤ f x) (h1 : f x ≤ 1) :
    Tendsto (fun m : ℕ => vcMajorApprox f (m + 1) x) atTop (𝓝 (f x)) := by
  have hb : ∀ m : ℕ, |vcMajorApprox f (m + 1) x - f x| ≤ ((m : ℝ) + 1)⁻¹ := fun m => by
    simpa using abs_vcMajorApprox_sub_le (n := m + 1) (Nat.succ_pos m) h0 h1
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m => one_div _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => by simpa [Real.norm_eq_abs] using hb m)
    hlim

/-- **§2.6.4, p. 211.** A VC-major class of functions with values in `[0, 1]` is a VC-hull class
for sets: `f` is the uniform limit of `∑_{i=1}^m m⁻¹ 1{f > i/m}`, with `‖f − f_m‖_∞ ≤ 1/m`
(`abs_vcMajorApprox_sub_le`). For general bounded classes see `IsVCMajor.isVCHullForSets_smul`. -/
theorem IsVCMajor.isVCHullForSets {𝓕 : Set (α → ℝ)} (h : IsVCMajor 𝓕)
    (h01 : ∀ f ∈ 𝓕, ∀ x, 0 ≤ f x ∧ f x ≤ 1) : IsVCHullForSets 𝓕 :=
  ⟨upperLevelSets 𝓕, h, fun f hf => ⟨fun m => vcMajorApprox f (m + 1),
    fun _ => vcMajorApprox_mem_sconv hf _,
    fun x => tendsto_vcMajorApprox (h01 f hf x).1 (h01 f hf x).2⟩⟩

/-- The upper level sets of `a f + b`, `a > 0`, are upper level sets of `f`. -/
theorem upperLevelSets_affine_subset {𝓕 : Set (α → ℝ)} {f : α → ℝ} (hf : f ∈ 𝓕) {a b : ℝ}
    (ha : 0 < a) : upperLevelSets {fun x => a * f x + b} ⊆ upperLevelSets 𝓕 := by
  rintro _ ⟨g, hg, t, rfl⟩
  rw [Set.mem_singleton_iff] at hg
  subst hg
  refine ⟨f, hf, (t - b) / a, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [div_lt_iff₀ ha]
  constructor <;> intro h <;> linarith

/-- **§2.6.4, p. 211, bounded VC-major classes.** If `𝓕` is VC-major and `|f| ≤ M` for all
`f ∈ 𝓕`, `M > 0`, then `(3M)⁻¹ 𝓕` is a VC-hull class for sets (so `𝓕` is a scalar multiple of a
VC-hull class, as the book says). With `g = (f + M)/(2M) ∈ [0, 1]`, whose upper level sets are
those of `f`, `f/(3M) = (2/3) g − (1/3) 1_X`, and `X = {f > −M − 1}` is an upper level set of
`f`. The constant `3` is the library's. -/
theorem IsVCMajor.isVCHullForSets_smul {𝓕 : Set (α → ℝ)} (h : IsVCMajor 𝓕) {M : ℝ}
    (hM : 0 < M) (hb : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) : IsVCHullForSets ((3 * M)⁻¹ • 𝓕) := by
  refine ⟨upperLevelSets 𝓕, h, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  set g : α → ℝ := fun x => (2 * M)⁻¹ * f x + 1 / 2 with hg
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => by
    obtain ⟨hl, hu⟩ := abs_le.1 (hb f hf x)
    have e1 : (2 * M)⁻¹ * f x + 1 / 2 = (f x + M) / (2 * M) := by field_simp
    simp only [hg, e1]
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]; linarith
  have hsub : sconv (indicatorClass (upperLevelSets {g})) ⊆
      sconv (indicatorClass (upperLevelSets 𝓕)) :=
    sconv_mono (Set.image_mono (upperLevelSets_affine_subset hf (by positivity)))
  have huniv : (univ : Set α) ∈ upperLevelSets 𝓕 :=
    ⟨f, hf, -M - 1, by
      ext x
      simp only [mem_univ, Set.mem_ofPred_eq, true_iff]
      linarith [(abs_le.1 (hb f hf x)).1]⟩
  have h1 : (univ : Set α).indicator (1 : α → ℝ) ∈ sconv (indicatorClass (upperLevelSets 𝓕)) :=
    subset_sconv _ ⟨univ, huniv, rfl⟩
  refine ⟨fun m => (2 / 3 : ℝ) • vcMajorApprox g (m + 1) +
      (-1 / 3 : ℝ) • (univ : Set α).indicator 1,
    fun m => smul_add_smul_mem_sconv (hsub (vcMajorApprox_mem_sconv (Set.mem_singleton g) _)) h1
      (by norm_num [abs_of_neg]), fun x => ?_⟩
  have := ((tendsto_vcMajorApprox (hg01 x).1 (hg01 x).2).const_mul (2 / 3 : ℝ)).add_const
    (-1 / 3 : ℝ)
  convert this using 1
  · funext m
    simp
  · simp only [Pi.smul_apply, smul_eq_mul, hg]
    field_simp
    ring_nf

/-! ### Approximation of convex hulls (proof of Theorem 2.6.9, p. 208) -/

variable [MeasurableSpace α] {Q : Measure α}

/-- **Proof of Theorem 2.6.9, first sentence (p. 208).** If every member of `𝓕` is within `ε` of
`𝓖` in `L_p(Q)`, `p ≥ 1`, then every member of `conv 𝓕` is within `ε` of `conv 𝓖`. No
measurability or integrability is needed. -/
theorem exists_mem_convexHull_eLpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {𝓕 𝓖 : Set (α → ℝ)}
    {ε : ℝ≥0∞} (hFG : ∀ f ∈ 𝓕, ∃ g ∈ 𝓖, eLpNorm (f - g) p Q ≤ ε) :
    ∀ h ∈ convexHull ℝ 𝓕, ∃ h' ∈ convexHull ℝ 𝓖, eLpNorm (h - h') p Q ≤ ε := by
  intro h hh
  obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hh
  choose π hπG hπ using fun i => hFG (z i) (hz i)
  refine ⟨∑ i, w i • π i, (convex_convexHull ℝ 𝓖).sum_mem (fun i _ => hw0 i) hw1
    fun i _ => subset_convexHull ℝ 𝓖 (hπG i), ?_⟩
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc eLpNorm (∑ i, w i • (z i - π i)) p Q ≤ ∑ i, eLpNorm (w i • (z i - π i)) p Q :=
        eLpNorm_sum_le hp
    _ ≤ ∑ i, ENNReal.ofReal (w i) * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (hw0 i)]
        exact mul_le_mul_right (hπ i) _
    _ = ε := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw0 i, hw1,
          ENNReal.ofReal_one, one_mul]

/-! ### Maurey's lemma in `L₂(Q)` (proof of Lemma 2.6.11, pp. 209–210) -/

/-- `‖u‖²_{Q,2}` as a lower integral (no integrability needed). -/
theorem eLpNorm_two_sq_eq_lintegral {u : α → ℝ} (hu : AEStronglyMeasurable u Q) :
    eLpNorm u 2 Q ^ 2 = ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂Q := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The pointwise variance identity: if `∑ wᵢ = 1` and `∑ wᵢ aᵢ = 0`, then
`∑ wᵢ (b + aᵢ)² = b² + ∑ wᵢ aᵢ²`. -/
theorem sum_mul_add_sq_eq {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (b : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (ha : ∑ i ∈ s, w i * a i = 0) :
    ∑ i ∈ s, w i * (b + a i) ^ 2 = b ^ 2 + ∑ i ∈ s, w i * a i ^ 2 := by
  have : ∀ i, w i * (b + a i) ^ 2 = b ^ 2 * w i + 2 * b * (w i * a i) + w i * a i ^ 2 :=
    fun i => by ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hw, ha]
  ring

/-- **Maurey's lemma, `L₂(Q)` core (library's form of the proof of Lemma 2.6.11, p. 210).** Let
`g = ∑ᵢ wᵢ fᵢ` be a convex combination of finitely many a.e.-measurable functions, and let
`D = ∑ᵢ wᵢ ∫ (fᵢ − g)² dQ` (a weighted variance, possibly `∞`). For every `k` there are indices
`σ 1, …, σ k` with `∫ (∑ⱼ f_{σ j} − k g)² dQ ≤ k D`.

The book draws `σ j` i.i.d. from `w` and bounds the mean (by the Marcinkiewicz–Zygmund
inequality for general `r`); for `r = 2` the library uses a greedy induction instead: given
`σ 1, …, σ k`, the `w`-average over `i` of `∫ (b + fᵢ − g)²` with `b = ∑ⱼ f_{σ j} − k g` equals
`∫ b² + D`, so some `i` does at most as well. `Q` is any measure; no integrability is needed. -/
theorem exists_sum_sub_lintegral_sq_le {ι : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, AEMeasurable (f i) Q) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (k : ℕ) :
    ∃ σ : Fin k → ι, ∫⁻ x, ENNReal.ofReal ((∑ j, f (σ j) x - k * ∑ i, w i * f i x) ^ 2) ∂Q ≤
      k * ∑ i, ENNReal.ofReal (w i) *
        ∫⁻ x, ENNReal.ofReal ((f i x - ∑ l, w l * f l x) ^ 2) ∂Q := by
  set g : α → ℝ := fun x => ∑ i, w i * f i x with hg
  set D := ∑ i, ENNReal.ofReal (w i) * ∫⁻ x, ENNReal.ofReal ((f i x - g x) ^ 2) ∂Q with hD
  have hgm : AEMeasurable g Q :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hf i).const_mul _
  induction k with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨σ, hσ⟩ := ih
    set b : α → ℝ := fun x => ∑ j, f (σ j) x - k * g x with hb
    have hbm : AEMeasurable b Q :=
      (Finset.aemeasurable_fun_sum _ fun j _ => hf (σ j)).sub (hgm.const_mul _)
    have hkey : ∑ i, ENNReal.ofReal (w i) *
        ∫⁻ x, ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q =
        ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂Q + D := by
      have hm : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (w i) *
          ENNReal.ofReal ((b x + (f i x - g x)) ^ 2)) Q := fun i =>
        (((hbm.add ((hf i).sub hgm)).pow_const 2).ennreal_ofReal).const_mul _
      have hm' : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (w i) *
          ENNReal.ofReal ((f i x - g x) ^ 2)) Q := fun i =>
        ((((hf i).sub hgm).pow_const 2).ennreal_ofReal).const_mul _
      calc _ = ∑ i, ∫⁻ x, ENNReal.ofReal (w i) *
              ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ∫⁻ x, ∑ i, ENNReal.ofReal (w i) *
              ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q :=
            (lintegral_finsetSum' _ fun i _ => hm i).symm
        _ = ∫⁻ x, (ENNReal.ofReal (b x ^ 2) + ∑ i, ENNReal.ofReal (w i) *
              ENNReal.ofReal ((f i x - g x) ^ 2)) ∂Q := by
            refine lintegral_congr fun x => ?_
            simp_rw [← ENNReal.ofReal_mul (hw0 _)]
            rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw0 i; positivity,
              ← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw0 i; positivity,
              ← ENNReal.ofReal_add (sq_nonneg _)
                (Finset.sum_nonneg fun i _ => by have := hw0 i; positivity)]
            congr 1
            refine sum_mul_add_sq_eq _ w (fun i => f i x - g x) (b x) hw1 ?_
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hg,
              sub_self]
        _ = ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂Q + D := by
            rw [lintegral_add_left' (hbm.pow_const 2).ennreal_ofReal,
              lintegral_finsetSum' _ fun i _ => hm' i]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    set T := ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂Q + D
    have hpos : (Finset.univ.filter fun i => 0 < w i).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i hi =>
        le_antisymm (not_lt.1 (hne hi)) (hw0 i)
      linarith
    have hfilt : ∀ c : ι → ℝ≥0∞, ∑ i ∈ Finset.univ.filter (fun i => 0 < w i),
        ENNReal.ofReal (w i) * c i = ∑ i, ENNReal.ofReal (w i) * c i := fun c =>
      Finset.sum_filter_of_ne fun i _ hne =>
        ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (left_ne_zero_of_mul hne))
    obtain ⟨i, hi, hle⟩ := ENNReal.exists_le_of_sum_le hpos
      (f := fun i => ENNReal.ofReal (w i) * ∫⁻ x, ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q)
      (g := fun i => ENNReal.ofReal (w i) * T) (by
        rw [hfilt, hfilt (fun _ => T), hkey, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw0 i, hw1, ENNReal.ofReal_one, one_mul])
    have hwi : 0 < w i := (Finset.mem_filter.1 hi).2
    have hle' : ∫⁻ x, ENNReal.ofReal ((b x + (f i x - g x)) ^ 2) ∂Q ≤ T :=
      (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hwi).ne' ENNReal.ofReal_ne_top).1 hle
    refine ⟨Fin.cons i σ, ?_⟩
    have hfun : (fun x => ∑ j, f ((Fin.cons i σ : Fin (k + 1) → ι) j) x -
        ((k + 1 : ℕ) : ℝ) * g x) = fun x => b x + (f i x - g x) := by
      funext x
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hb]
      push_cast
      ring
    have hfun' : ∀ x, ∑ j, f ((Fin.cons i σ : Fin (k + 1) → ι) j) x -
        ((k + 1 : ℕ) : ℝ) * ∑ l, w l * f l x = b x + (f i x - g x) := fun x => congrFun hfun x
    simp_rw [hfun']
    calc _ ≤ T := hle'
      _ ≤ k * D + D := add_le_add_left hσ _
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * D := by push_cast; ring

/-- **Maurey's lemma in `L₂(Q)`, weighted form (library's general form of the core of
Lemma 2.6.11, p. 210).** If `g = ∑ᵢ wᵢ fᵢ` is a convex combination of a.e.-measurable functions
with `∑ᵢ wᵢ ‖fᵢ − g‖²_{Q,2} ≤ R²`, then for every `k` some average of `k` of the `fᵢ` (with
repetition) is within `R / √k` of `g`: `k ‖k⁻¹ ∑ⱼ f_{σ j} − g‖²_{Q,2} ≤ R²`. Any measure `Q`. -/
theorem exists_avg_eLpNorm_sq_le_of_weighted {ι : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, AEMeasurable (f i) Q) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {R : ℝ≥0∞}
    (hR : ∑ i, ENNReal.ofReal (w i) * eLpNorm (f i - ∑ l, w l • f l) 2 Q ^ 2 ≤ R ^ 2)
    (k : ℕ) :
    ∃ σ : Fin k → ι,
      (k : ℝ≥0∞) * eLpNorm ((k : ℝ)⁻¹ • ∑ j, f (σ j) - ∑ l, w l • f l) 2 Q ^ 2 ≤ R ^ 2 := by
  obtain ⟨σ, hσ⟩ := exists_sum_sub_lintegral_sq_le f hf w hw0 hw1 k
  refine ⟨σ, ?_⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hgm : AEMeasurable (∑ l, w l • f l) Q :=
    Finset.aemeasurable_sum _ fun l _ => (hf l).const_smul _
  have hgx : ∀ x, (∑ l, w l • f l) x = ∑ l, w l * f l x := fun x => by
    simp [Finset.sum_apply]
  -- the variance term is at most `R²`
  have hDR : ∑ i, ENNReal.ofReal (w i) *
      ∫⁻ x, ENNReal.ofReal ((f i x - ∑ l, w l * f l x) ^ 2) ∂Q ≤ R ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hR
    have := eLpNorm_two_sq_eq_lintegral (((hf i).sub hgm).aestronglyMeasurable)
    simp only [Pi.sub_apply, hgx] at this
    rw [← this]
  have hum : AEMeasurable ((k : ℝ)⁻¹ • ∑ j, f (σ j) - ∑ l, w l • f l) Q :=
    ((Finset.aemeasurable_sum _ fun j _ => hf (σ j)).const_smul _).sub hgm
  rw [eLpNorm_two_sq_eq_lintegral hum.aestronglyMeasurable]
  have hpt : ∀ x, ENNReal.ofReal ((((k : ℝ)⁻¹ • ∑ j, f (σ j) - ∑ l, w l • f l) x) ^ 2) =
      ENNReal.ofReal (((k : ℝ)⁻¹) ^ 2) *
        ENNReal.ofReal ((∑ j, f (σ j) x - k * ∑ i, w i * f i x) ^ 2) := fun x => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    congr 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgx, Finset.sum_apply]
    field_simp
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc (k : ℝ≥0∞) * (ENNReal.ofReal (((k : ℝ)⁻¹) ^ 2) *
        ∫⁻ x, ENNReal.ofReal ((∑ j, f (σ j) x - k * ∑ i, w i * f i x) ^ 2) ∂Q)
      ≤ (k : ℝ≥0∞) * (ENNReal.ofReal (((k : ℝ)⁻¹) ^ 2) * (k * R ^ 2)) :=
        mul_le_mul_right (mul_le_mul_right (hσ.trans (mul_le_mul_right hDR _)) _) _
    _ = R ^ 2 := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hkR.le,
          ← ENNReal.ofReal_mul (by positivity)]
        have : (k : ℝ) * ((k : ℝ)⁻¹) ^ 2 * k = 1 := by field_simp
        rw [this, ENNReal.ofReal_one, one_mul]

/-- **Maurey's lemma in `L₂(Q)`, uniform form.** If each `fᵢ` is within `R` of
`g = ∑ᵢ wᵢ fᵢ`, some average of `k` of the `fᵢ` is within `R / √k` of `g`. -/
theorem exists_avg_eLpNorm_sq_le {ι : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, AEMeasurable (f i) Q) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {R : ℝ≥0∞} (hR : ∀ i, eLpNorm (f i - ∑ l, w l • f l) 2 Q ≤ R) (k : ℕ) :
    ∃ σ : Fin k → ι,
      (k : ℝ≥0∞) * eLpNorm ((k : ℝ)⁻¹ • ∑ j, f (σ j) - ∑ l, w l • f l) 2 Q ^ 2 ≤ R ^ 2 := by
  refine exists_avg_eLpNorm_sq_le_of_weighted f hf w hw0 hw1 ?_ k
  calc _ ≤ ∑ i, ENNReal.ofReal (w i) * R ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_right (pow_le_pow_left₀ (by positivity) (hR i) 2) _
    _ = R ^ 2 := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw0 i, hw1,
          ENNReal.ofReal_one, one_mul]

/-! ### Lemma 2.6.11 for `r = 2` -/

/-- A.e.-strong measurability passes to convex hulls. -/
theorem aestronglyMeasurable_of_mem_convexHull {𝓕 : Set (α → ℝ)}
    (h𝓕 : ∀ f ∈ 𝓕, AEStronglyMeasurable f Q) {h : α → ℝ} (hh : h ∈ convexHull ℝ 𝓕) :
    AEStronglyMeasurable h Q := by
  have hconv : Convex ℝ {f : α → ℝ | AEStronglyMeasurable f Q} :=
    fun f hf g hg a b _ _ _ => (hf.const_smul a).add (hg.const_smul b)
  exact convexHull_min (show 𝓕 ⊆ {f | AEStronglyMeasurable f Q} from fun _ hf => h𝓕 _ hf) hconv hh

/-- Covering numbers bound packing numbers at twice the radius: if every member of `T` is within
`ε` of the finite set `N` in `L_p(Q)`, `p ≥ 1`, then `D(2ε, T, L_p(Q)) ≤ #N` (p. 147). -/
theorem lpPackingNumber_two_mul_le_card {p : ℝ≥0∞} (hp : 1 ≤ p) {T : Set (α → ℝ)}
    {N : Finset (α → ℝ)} {ε : ℝ≥0∞} (hnet : ∀ h ∈ T, ∃ c ∈ N, eLpNorm (h - c) p Q ≤ ε) :
    lpPackingNumber p Q (2 * ε) T ≤ N.card := by
  classical
  refine lpPackingNumber_le_of_forall_finset fun S hST hsep => ?_
  choose! c hcN hc using hnet
  refine Finset.card_le_card_of_injOn c (fun h hh => hcN h (hST hh)) fun h hh h' hh' hcc => ?_
  by_contra hne
  have hlt := hsep hh hh' hne
  have : eLpNorm (h - h') p Q ≤ 2 * ε := by
    calc eLpNorm (h - h') p Q = eLpNorm ((h - c h) + (c h' - h')) p Q := by
          rw [hcc]; congr 1; abel
      _ ≤ eLpNorm (h - c h) p Q + eLpNorm (c h' - h') p Q := eLpNorm_add_le hp
      _ ≤ ε + ε := by
          rw [eLpNorm_sub_comm (c h')]
          exact add_le_add (hc h (hST hh)) (hc h' (hST hh'))
      _ = 2 * ε := (two_mul ε).symm
  exact absurd hlt (not_lt.2 this)

/-- **Lemma 2.6.11, `r = 2`, covering form (pp. 209–210).** Let `𝓕` be a finite set of `n`
a.e.-measurable functions of `L₂(Q)`-diameter at most `R`. For every `k`, the averages
`k⁻¹ ∑ⱼ fⱼ` of `k` members of `𝓕` (with repetition) form a set of at most
`multichoose n k = (n + k − 1 choose k)` functions such that every member of `conv 𝓕` is within
`R / √k` of one of them. The book's last step is not formalized here: with
`(n+k−1 choose k) ≤ (e + e n/k)^k`, increasing in `k`, and `k = ⌈ε⁻²⌉ ≤ 2/ε²` for `ε ≤ 1`, it
gives `(e + e n ε²/2)^{2/ε²}`, i.e. the book's form with `b₂ = 2`. `VC/HullEntropy.lean` uses
the multichoose count directly. Any measure. -/
theorem exists_net_convexHull_card_le_multichoose (𝓕 : Finset (α → ℝ))
    (h𝓕 : ∀ f ∈ 𝓕, AEMeasurable f Q) {R : ℝ≥0∞}
    (hR : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) 2 Q ≤ R) (k : ℕ) :
    ∃ N : Finset (α → ℝ), N.card ≤ Nat.multichoose 𝓕.card k ∧
      ∀ h ∈ convexHull ℝ (𝓕 : Set (α → ℝ)), ∃ c ∈ N,
        (k : ℝ≥0∞) * eLpNorm (h - c) 2 Q ^ 2 ≤ R ^ 2 := by
  classical
  let avg : Sym 𝓕 k → α → ℝ := fun m => (k : ℝ)⁻¹ • (m.1.map Subtype.val).sum
  refine ⟨Finset.univ.image avg, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_coe]
  intro h hh
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hh
  have hw1' : ∑ i : 𝓕, w i = 1 := by rw [Finset.sum_coe_sort 𝓕 w]; exact hw1
  have hg : ∑ i : 𝓕, w i • (i : α → ℝ) = ∑ y ∈ 𝓕, w y • y :=
    Finset.sum_coe_sort 𝓕 fun y => w y • y
  have hRi : ∀ i : 𝓕, eLpNorm ((i : α → ℝ) - ∑ l : 𝓕, w l • (l : α → ℝ)) 2 Q ≤ R := by
    intro i
    have hrepr : (i : α → ℝ) - ∑ l : 𝓕, w l • (l : α → ℝ) =
        ∑ l : 𝓕, w l • ((i : α → ℝ) - (l : α → ℝ)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1', one_smul]
    rw [hrepr]
    calc eLpNorm (∑ l : 𝓕, w l • ((i : α → ℝ) - (l : α → ℝ))) 2 Q
        ≤ ∑ l : 𝓕, eLpNorm (w l • ((i : α → ℝ) - (l : α → ℝ))) 2 Q := eLpNorm_sum_le (by norm_num)
      _ ≤ ∑ l : 𝓕, ENNReal.ofReal (w l) * R := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (hw0 l l.2)]
          exact mul_le_mul_right (hR i i.2 l l.2) _
      _ = R := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun (l : 𝓕) _ => hw0 l l.2, hw1',
            ENNReal.ofReal_one, one_mul]
  obtain ⟨σ, hσ⟩ := exists_avg_eLpNorm_sq_le (fun i : 𝓕 => (i : α → ℝ))
    (fun i => h𝓕 i i.2) (fun i => w i) (fun i => hw0 i i.2) hw1' hRi k
  let m : Sym 𝓕 k := ⟨Finset.univ.val.map σ, by simp⟩
  refine ⟨avg m, Finset.mem_image_of_mem _ (Finset.mem_univ m), ?_⟩
  have havg : avg m = (k : ℝ)⁻¹ • ∑ j, ((σ j : 𝓕) : α → ℝ) := by
    simp only [avg, m, Multiset.map_map]
    rfl
  rw [havg, eLpNorm_sub_comm, ← hg]
  exact hσ

/-- **Lemma 2.6.11, `r = 2`, packing form.** Under the hypotheses of
`exists_net_convexHull_card_le_multichoose`, if `R² ≤ k ε²` with `k ≥ 1`, then
`D(2ε, conv 𝓕, L₂(Q)) ≤ multichoose n k`. With `R = diam 𝓕` and `k = ⌈ε⁻²⌉` this is the book's
`N(ε diam 𝓕, conv 𝓕, L₂(Q))` bound up to the packing/covering factor `2`. -/
theorem lpPackingNumber_convexHull_le_multichoose (𝓕 : Finset (α → ℝ))
    (h𝓕 : ∀ f ∈ 𝓕, AEMeasurable f Q) {R ε : ℝ≥0∞}
    (hR : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (f - g) 2 Q ≤ R) {k : ℕ} (hk : 1 ≤ k)
    (hRk : R ^ 2 ≤ k * ε ^ 2) :
    lpPackingNumber 2 Q (2 * ε) (convexHull ℝ (𝓕 : Set (α → ℝ))) ≤ Nat.multichoose 𝓕.card k := by
  obtain ⟨N, hNcard, hN⟩ := exists_net_convexHull_card_le_multichoose 𝓕 h𝓕 hR k
  refine (lpPackingNumber_two_mul_le_card (by norm_num) (N := N) ?_).trans
    (by exact_mod_cast hNcard)
  intro h hh
  obtain ⟨c, hc, hle⟩ := hN h hh
  refine ⟨c, hc, ?_⟩
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk)
  have hsq : eLpNorm (h - c) 2 Q ^ 2 ≤ ε ^ 2 :=
    (ENNReal.mul_le_mul_iff_right hk0 (ENNReal.natCast_ne_top k)).1 (hle.trans hRk)
  by_contra hlt
  exact absurd hsq (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 hlt)))

end EmpiricalProcess
