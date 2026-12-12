/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Uniform tightness of convolution factors (Problem 3.12.4)

van der Vaart and Wellner (2023), §3.12, Problems and Complements 4 (p. 568): if `Lₙ` and `Mₙ`
are uniformly tight sequences of Borel probability measures and `Lₙ = Mₙ ∗ Nₙ` for every `n`,
then the sequence `Nₙ` is uniformly tight. The problem is used in part (a) of the proof of the
convolution theorem (Theorem 3.12.2, p. 562).

## Main results

* `isTightMeasureSet_range_right_of_conv_of_le`: if `{Lᵢ}` is uniformly tight, `Lᵢ = Mᵢ ∗ Nᵢ`
  and there are one compact `K'` and one `c > 0` with `Mᵢ(K') ≥ c` for every `i`, then `{Nᵢ}` is
  uniformly tight. If `Lᵢ(Kᶜ) ≤ cε` then `Nᵢ(Dᶜ) ≤ ε` for the compact `D = −K' + K`, because
  `K' × Dᶜ` is contained in `{(x, y) : x + y ∉ K}`.
* `isTightMeasureSet_range_left_of_conv_of_le`: the same for the left factor `{Mᵢ}`, given a
  compact `K''` with `Nᵢ(K'') ≥ c`.
* `isTightMeasureSet_range_right_of_conv`, `isTightMeasureSet_range_left_of_conv`: **Problem
  3.12.4**: uniform tightness of `{Lᵢ}` and of one family of probability factors gives uniform
  tightness of the other family.
* `isTightMeasureSet_range_right_of_conv'`: the same with `[MeasurableAdd₂ G]` in place of the
  almost-everywhere measurability of addition.

## Deviations from the book

* The book's "metric space" must carry a group structure for `Lₙ = Mₙ ∗ Nₙ` to make sense; the
  statements hold in any topological additive group `G` (not necessarily commutative, metrizable
  or Hausdorff), with any σ-field, for any index set in place of `ℕ`.
* The convolution is the convolution `μ ∗ ν`, the image of `μ ⊗ ν` under `(x, y) ↦ x + y`. Addition
  need not be measurable for the product σ-field (in a nonseparable metric group it is in general
  not): the hypothesis is that it is almost everywhere measurable for each `Mᵢ ⊗ Nᵢ`, which holds
  under `[MeasurableAdd₂ G]`. No measurability of compact sets is used (outer measures suffice).
* The factor that is assumed tight may be any family that puts mass at least `c > 0` on one
  compact set; it need not be tight, and only the right factor `Nᵢ` needs to be s-finite (in the
  left-factor version this is the factor assumed to charge `K''`).

## Non-vacuity

`Mₙ = N(0, 1)` and `Nₙ = δ_{sₙ}` with `sₙ ∈ [0, 1]` on `ℝ` (right factor), and `Mₙ = δ_{sₙ}`,
`Nₙ = N(0, 1)` (left factor), where `{Lₙ}` is shown tight directly.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal

section General

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G]

/-- **Tightness of the right convolution factor**: if `{Lᵢ}` is uniformly tight, `Lᵢ = Mᵢ ∗ Nᵢ`
with addition almost everywhere measurable for `Mᵢ ⊗ Nᵢ`, and `Mᵢ(K') ≥ c` for one compact
`K'`, one `0 < c < ∞` and every `i`, then `{Nᵢ}` is uniformly tight. -/
theorem isTightMeasureSet_range_right_of_conv_of_le {ι : Type*} {L M N : ι → Measure G}
    [∀ i, SFinite (N i)]
    (hadd : ∀ i, AEMeasurable (fun p : G × G => p.1 + p.2) ((M i).prod (N i)))
    (hconv : ∀ i, L i = M i ∗ N i) (hL : IsTightMeasureSet (range L)) {K' : Set G}
    (hK' : IsCompact K') {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) (hc : ∀ i, c ≤ M i K') :
    IsTightMeasureSet (range N) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hL ⊢
  intro ε hε
  obtain ⟨K, hK, hLK⟩ := hL (c * ε) (ENNReal.mul_pos hc0 hε.ne')
  refine ⟨(fun p : G × G => -p.1 + p.2) '' (K' ×ˢ K), (hK'.prod hK).image (by fun_prop), ?_⟩
  rintro _ ⟨i, rfl⟩
  set D := (fun p : G × G => -p.1 + p.2) '' (K' ×ˢ K) with hD
  have hsub : K' ×ˢ Dᶜ ⊆ (fun p : G × G => p.1 + p.2) ⁻¹' Kᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
    exact hy ⟨(x, x + y), ⟨hx, hxy⟩, by simp⟩
  have h1 : c * N i Dᶜ ≤ c * ε :=
    calc c * N i Dᶜ ≤ M i K' * N i Dᶜ := by gcongr; exact hc i
      _ = (M i).prod (N i) (K' ×ˢ Dᶜ) := (Measure.prod_prod _ _).symm
      _ ≤ (M i).prod (N i) ((fun p : G × G => p.1 + p.2) ⁻¹' Kᶜ) := measure_mono hsub
      _ ≤ L i Kᶜ := by rw [hconv i]; exact Measure.le_map_apply (hadd i) _
      _ ≤ c * ε := hLK _ ⟨i, rfl⟩
  exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 h1

/-- **Tightness of the left convolution factor**: if `{Lᵢ}` is uniformly tight, `Lᵢ = Mᵢ ∗ Nᵢ`
with addition almost everywhere measurable for `Mᵢ ⊗ Nᵢ`, and `Nᵢ(K'') ≥ c` for one compact
`K''`, one `0 < c < ∞` and every `i`, then `{Mᵢ}` is uniformly tight. -/
theorem isTightMeasureSet_range_left_of_conv_of_le {ι : Type*} {L M N : ι → Measure G}
    [∀ i, SFinite (N i)]
    (hadd : ∀ i, AEMeasurable (fun p : G × G => p.1 + p.2) ((M i).prod (N i)))
    (hconv : ∀ i, L i = M i ∗ N i) (hL : IsTightMeasureSet (range L)) {K'' : Set G}
    (hK'' : IsCompact K'') {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) (hc : ∀ i, c ≤ N i K'') :
    IsTightMeasureSet (range M) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hL ⊢
  intro ε hε
  obtain ⟨K, hK, hLK⟩ := hL (c * ε) (ENNReal.mul_pos hc0 hε.ne')
  refine ⟨(fun p : G × G => p.1 + -p.2) '' (K ×ˢ K''), (hK.prod hK'').image (by fun_prop), ?_⟩
  rintro _ ⟨i, rfl⟩
  set D := (fun p : G × G => p.1 + -p.2) '' (K ×ˢ K'') with hD
  have hsub : Dᶜ ×ˢ K'' ⊆ (fun p : G × G => p.1 + p.2) ⁻¹' Kᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
    exact hx ⟨(x + y, y), ⟨hxy, hy⟩, by simp⟩
  have h1 : c * M i Dᶜ ≤ c * ε :=
    calc c * M i Dᶜ = M i Dᶜ * c := mul_comm _ _
      _ ≤ M i Dᶜ * N i K'' := by gcongr; exact hc i
      _ = (M i).prod (N i) (Dᶜ ×ˢ K'') := (Measure.prod_prod _ _).symm
      _ ≤ (M i).prod (N i) ((fun p : G × G => p.1 + p.2) ⁻¹' Kᶜ) := measure_mono hsub
      _ ≤ L i Kᶜ := by rw [hconv i]; exact Measure.le_map_apply (hadd i) _
      _ ≤ c * ε := hLK _ ⟨i, rfl⟩
  exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 h1

omit [AddGroup G] [IsTopologicalAddGroup G] in
/-- A uniformly tight family of probability measures puts mass at least `1/2` on one compact
set. -/
private theorem exists_isCompact_half_le {ι : Type*} {M : ι → Measure G}
    [∀ i, IsProbabilityMeasure (M i)] (hM : IsTightMeasureSet (range M)) :
    ∃ K : Set G, IsCompact K ∧ ∀ i, 2⁻¹ ≤ M i K := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hM
  obtain ⟨K, hK, hMK⟩ := hM 2⁻¹ (by simp)
  refine ⟨K, hK, fun i => ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ M i K + 2⁻¹ := by
    calc (1 : ℝ≥0∞) = M i (K ∪ Kᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ M i K + M i Kᶜ := measure_union_le _ _
      _ ≤ M i K + 2⁻¹ := by gcongr; exact hMK _ ⟨i, rfl⟩
  rw [← ENNReal.one_sub_inv_two]
  exact tsub_le_iff_right.2 h1

/-- **Problem 3.12.4** (p. 568), right factor: if `{Lᵢ}` and `{Mᵢ}` are uniformly tight
families of probability measures on a topological additive group and `Lᵢ = Mᵢ ∗ Nᵢ` (addition
almost everywhere measurable for `Mᵢ ⊗ Nᵢ`), then `{Nᵢ}` is uniformly tight. -/
theorem isTightMeasureSet_range_right_of_conv {ι : Type*} {L M N : ι → Measure G}
    [∀ i, IsProbabilityMeasure (M i)] [∀ i, SFinite (N i)]
    (hadd : ∀ i, AEMeasurable (fun p : G × G => p.1 + p.2) ((M i).prod (N i)))
    (hconv : ∀ i, L i = M i ∗ N i) (hL : IsTightMeasureSet (range L))
    (hM : IsTightMeasureSet (range M)) : IsTightMeasureSet (range N) := by
  obtain ⟨K', hK', hMK'⟩ := exists_isCompact_half_le hM
  exact isTightMeasureSet_range_right_of_conv_of_le hadd hconv hL hK' (by simp) (by simp) hMK'

/-- **Problem 3.12.4** (p. 568), left factor: if `{Lᵢ}` and `{Nᵢ}` are uniformly tight
families of probability measures and `Lᵢ = Mᵢ ∗ Nᵢ` (addition almost everywhere measurable for
`Mᵢ ⊗ Nᵢ`), then `{Mᵢ}` is uniformly tight. -/
theorem isTightMeasureSet_range_left_of_conv {ι : Type*} {L M N : ι → Measure G}
    [∀ i, IsProbabilityMeasure (N i)]
    (hadd : ∀ i, AEMeasurable (fun p : G × G => p.1 + p.2) ((M i).prod (N i)))
    (hconv : ∀ i, L i = M i ∗ N i) (hL : IsTightMeasureSet (range L))
    (hN : IsTightMeasureSet (range N)) : IsTightMeasureSet (range M) := by
  obtain ⟨K'', hK'', hNK''⟩ := exists_isCompact_half_le hN
  exact isTightMeasureSet_range_left_of_conv_of_le hadd hconv hL hK'' (by simp) (by simp) hNK''

/-- **Problem 3.12.4** (p. 568) when addition is measurable for the product σ-field (for
instance in a second-countable group with its Borel σ-field). -/
theorem isTightMeasureSet_range_right_of_conv' [MeasurableAdd₂ G] {ι : Type*}
    {L M N : ι → Measure G} [∀ i, IsProbabilityMeasure (M i)] [∀ i, SFinite (N i)]
    (hconv : ∀ i, L i = M i ∗ N i) (hL : IsTightMeasureSet (range L))
    (hM : IsTightMeasureSet (range M)) : IsTightMeasureSet (range N) :=
  isTightMeasureSet_range_right_of_conv (fun _ => measurable_add.aemeasurable) hconv hL hM

end General

section Example

/-- **Non-vacuity of Problem 3.12.4**: on `ℝ`, with `Mₙ = N(0, 1)`, `Nₙ = δ_{sₙ}` for any
`sₙ ∈ [0, 1]` and `Lₙ = Mₙ ∗ Nₙ` (the law `N(sₙ, 1)` written as a convolution), the family
`{Lₙ}` is uniformly tight and `isTightMeasureSet_range_right_of_conv'` applies. -/
example (s : ℕ → ℝ) (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1) :
    IsTightMeasureSet (range fun n => ProbabilityTheory.gaussianReal 0 1 ∗
      Measure.dirac (s n)) ∧
    IsTightMeasureSet (range fun n => Measure.dirac (s n)) := by
  set M := ProbabilityTheory.gaussianReal 0 1
  have hM : IsTightMeasureSet {M} := isTightMeasureSet_singleton
  have hL : IsTightMeasureSet (range fun n => M ∗ Measure.dirac (s n)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hM ⊢
    intro ε hε
    obtain ⟨K, hK, hMK⟩ := hM ε hε
    set K₁ := (fun p : ℝ × ℝ => p.1 + p.2) '' (K ×ˢ Icc 0 1)
    have hK₁ : IsCompact K₁ := (hK.prod isCompact_Icc).image (by fun_prop)
    refine ⟨K₁, hK₁, ?_⟩
    rintro _ ⟨n, rfl⟩
    show (M ∗ Measure.dirac (s n)) K₁ᶜ ≤ ε
    rw [Measure.conv_dirac, Measure.map_apply (by fun_prop) hK₁.isClosed.measurableSet.compl]
    refine (measure_mono fun x hx => ?_).trans (hMK M rfl)
    intro hxK
    exact hx ⟨(x, s n), ⟨hxK, hs n⟩, rfl⟩
  exact ⟨hL, isTightMeasureSet_range_right_of_conv' (M := fun _ => M) (fun _ => rfl) hL
    (by simpa [range_const] using hM)⟩

/-- **Non-vacuity of Problem 3.12.4, left factor**: on `ℝ`, with `Mₙ = δ_{sₙ}` for any
`sₙ ∈ [0, 1]`, `Nₙ = N(0, 1)` and `Lₙ = Mₙ ∗ Nₙ`, the family `{Lₙ}` is uniformly tight and
`isTightMeasureSet_range_left_of_conv` applies. -/
example (s : ℕ → ℝ) (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1) :
    IsTightMeasureSet (range fun n => Measure.dirac (s n) ∗
      ProbabilityTheory.gaussianReal 0 1) ∧
    IsTightMeasureSet (range fun n => Measure.dirac (s n)) := by
  set N := ProbabilityTheory.gaussianReal 0 1
  have hN : IsTightMeasureSet {N} := isTightMeasureSet_singleton
  have hL : IsTightMeasureSet (range fun n => Measure.dirac (s n) ∗ N) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hN ⊢
    intro ε hε
    obtain ⟨K, hK, hNK⟩ := hN ε hε
    set K₁ := (fun p : ℝ × ℝ => p.1 + p.2) '' (Icc 0 1 ×ˢ K)
    have hK₁ : IsCompact K₁ := (isCompact_Icc.prod hK).image (by fun_prop)
    refine ⟨K₁, hK₁, ?_⟩
    rintro _ ⟨n, rfl⟩
    show (Measure.dirac (s n) ∗ N) K₁ᶜ ≤ ε
    rw [Measure.dirac_conv, Measure.map_apply (by fun_prop) hK₁.isClosed.measurableSet.compl]
    refine (measure_mono fun x hx => ?_).trans (hNK N rfl)
    intro hxK
    exact hx ⟨(s n, x), ⟨hs n, hxK⟩, rfl⟩
  exact ⟨hL, isTightMeasureSet_range_left_of_conv (N := fun _ => N)
    (fun _ => measurable_add.aemeasurable) (fun _ => rfl) hL (by simpa [range_const] using hN)⟩

end Example

end EmpiricalProcess
