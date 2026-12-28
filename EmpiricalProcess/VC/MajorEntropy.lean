/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.HullsEntropy

/-!
# Entropy of bounded VC-major classes (Lemma 2.6.14)

van der Vaart and Wellner (2023), Lemma 2.6.14 (pp. 211–212): if `𝓕` is a VC-major class with
envelope `F ≤ 1`, then for every `r ≥ 1` there is `A` such that for every probability measure `Q`
and `0 < ε < 1/2`,
`log N(ε‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ (A/ε) log(1/ε) log(1/(ε‖F‖_{Q,r}))`.

## Main results

* `geomGridFloor b m`: rounding down onto the grid `t_j = b^{-j}`, `0 ≤ j ≤ m`
  (`t_j` for `t_j < s ≤ t_{j-1}`, `0` for `s ≤ t_m`); with `b = 1 + ε` this is the book's
  `f_ε = ∑_{j=1}^m t_j 1{t_j < f ≤ t_{j-1}}` (p. 211) for `0 ≤ f ≤ 1`. It is monotone
  (`geomGridFloor_mono`), lies below the identity, and `s − f_ε ≤ ε s + t_m`
  (`sub_geomGridFloor_le`).
* `card_le_of_shatters_subgraph_comp`: a combinatorial form of the book's decomposition of the
  subgraphs of `𝓕_ε` (p. 211–212, with Problem 2.6.12): if, for every level `t`, membership
  `t < φ(f x)` is `w < f x` for a level `w` from a finite set `T`, then the subgraphs of
  `{φ ∘ f : f ∈ 𝓕}` shatter at most `#T · V` points, `V` bounding the sets shattered by the
  upper level sets of `𝓕`.
* `lpPackingNumber_le_of_isVCMajor`: **Lemma 2.6.14**, with `A = 2 + 215 (1 + r) V`
  (`vcMajorEntropyConst`).

## Deviations from the book

* The functions are assumed nonnegative, `0 ≤ f ≤ F ≤ 1`. The book says this is no loss of
  generality; the reduction (splitting `f = f⁺ − f⁻`, which needs the closed upper level sets
  `{f ≥ t}` for `f⁻`) is not formalized.
* Measurability of the envelope `F` (`hFm`) is an extra hypothesis.
* `V` is a bound on the sets shattered by `{x : f(x) > t}`, `f ∈ 𝓕`, `t ∈ ℝ` (the VC-dimension
  of the VC-major class).
* The book's displayed decomposition of the subgraphs of `f_ε` (p. 211) is incorrect: the union
  of the bands `{f > t_{j-1}} × (t_j, t_{j-1}]`, `1 ≤ j ≤ m`, omits the levels `t ≤ t_m` (the band
  `(0, t_m]`, where the section is `{f > t_m}`, and `t ≤ 0`). Here the subgraphs are handled level
  by level (`card_le_of_shatters_subgraph_comp`) with the `m + 2` levels `{−1} ∪ {t_j : j ≤ m}`,
  giving the count `(m + 2) V` in place of the book's `m V`; this only changes the constant.
* The book's inequality for `m(ε)` (p. 212, `(1 + ε)^{m-1} ≤ ε‖F‖_{Q,r}`) is vacuous as printed,
  since its left side is at least `1`. Here, with `b = 1 + ε/5` and `η = ε‖F‖_{Q,r}/5`, the grid
  size is `m = ⌈log(1/η)/log b⌉`, so that `b^{-m} ≤ η` and `m ≤ 10 ε⁻¹ log(1/η) + 1`.
* Packing numbers, as elsewhere in the library. The constant `A` depends on `r` and `V` only
  (the book's "for every `r ≥ 1` there is a constant `A`" for a fixed class). The case
  `‖F‖_{Q,r} = 0` is included (the right side is then `0`, with Lean's `1/0 = 0`, `log 0 = 0`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

variable {α : Type*}

/-! ### Rounding down onto a geometric grid -/

section GridFloor

variable {b : ℝ} {m : ℕ} {s : ℝ}

/-- Rounding down onto the geometric grid `t_j = (b^j)⁻¹`, `0 ≤ j ≤ m` (p. 211 with
`b = 1 + ε`): `geomGridFloor b m s = t_J` for the least `J` with `t_J < s`, provided
`t_m < s`; otherwise `0`. For `b > 1` and `t_j < s ≤ t_{j-1}`, `1 ≤ j ≤ m`, this is `t_j`. -/
noncomputable def geomGridFloor (b : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  if h : (b ^ m)⁻¹ < s then (b ^ Nat.find (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s))⁻¹ else 0

theorem geomGridFloor_of_lt (h : (b ^ m)⁻¹ < s) :
    geomGridFloor b m s = (b ^ Nat.find (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s))⁻¹ := by
  simp only [geomGridFloor, h, ↓reduceDIte]

theorem geomGridFloor_of_le (h : s ≤ (b ^ m)⁻¹) : geomGridFloor b m s = 0 := by
  simp only [geomGridFloor, not_lt.2 h, ↓reduceDIte]

theorem inv_pow_anti_of_one_le (hb : 1 ≤ b) {i j : ℕ} (hij : i ≤ j) : (b ^ j)⁻¹ ≤ (b ^ i)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hb hij)

theorem geomGridFloor_nonneg (hb : 0 < b) (s : ℝ) : 0 ≤ geomGridFloor b m s := by
  unfold geomGridFloor; split_ifs <;> positivity

theorem geomGridFloor_le (hs : 0 ≤ s) : geomGridFloor b m s ≤ s := by
  by_cases h : (b ^ m)⁻¹ < s
  · rw [geomGridFloor_of_lt h]
    exact (Nat.find_spec (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s)).le
  · rw [geomGridFloor_of_le (not_lt.1 h)]; exact hs

theorem geomGridFloor_mono (hb : 1 ≤ b) : Monotone (geomGridFloor b m) := by
  intro s s' hss'
  by_cases h : (b ^ m)⁻¹ < s
  · have h' : (b ^ m)⁻¹ < s' := h.trans_le hss'
    rw [geomGridFloor_of_lt h, geomGridFloor_of_lt h']
    exact inv_pow_anti_of_one_le hb
      (Nat.find_min' _ ((Nat.find_spec (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s)).trans_le hss'))
  · rw [geomGridFloor_of_le (not_lt.1 h)]
    exact geomGridFloor_nonneg (by linarith) s'

/-- The rounding error (p. 211): for `0 ≤ s ≤ 1`, `s − geomGridFloor b m s ≤ (b − 1) s + t_m`.
(If `t_j < s ≤ t_{j-1}`, the error is at most `t_{j-1} − t_j = (b − 1) t_j ≤ (b − 1) s`; if
`s ≤ t_m` it is `s ≤ t_m`.) -/
theorem sub_geomGridFloor_le (hb : 1 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s - geomGridFloor b m s ≤ (b - 1) * s + (b ^ m)⁻¹ := by
  have hb0 : 0 < b := by linarith
  have hpos : 0 ≤ (b ^ m)⁻¹ := by positivity
  by_cases h : (b ^ m)⁻¹ < s
  · rw [geomGridFloor_of_lt h]
    set J := Nat.find (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s) with hJ
    have hspec : (b ^ J)⁻¹ < s := Nat.find_spec (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s)
    have hJ0 : J ≠ 0 := by
      intro h0; rw [h0, pow_zero, inv_one] at hspec; linarith
    have hlt : J - 1 < J := by omega
    have hmin : ¬ (b ^ (J - 1))⁻¹ < s := Nat.find_min _ hlt
    have hpowJ : b ^ J = b ^ (J - 1) * b := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hJ0)]
    have hstep : (b ^ (J - 1))⁻¹ = b * (b ^ J)⁻¹ := by
      rw [hpowJ]; field_simp
    have h1 : s ≤ b * (b ^ J)⁻¹ := by rw [← hstep]; exact not_lt.1 hmin
    have h2 := mul_le_mul_of_nonneg_left hspec.le (by linarith : 0 ≤ b - 1)
    nlinarith
  · rw [geomGridFloor_of_le (not_lt.1 h)]
    have := mul_nonneg (by linarith : 0 ≤ b - 1) hs0
    linarith [not_lt.1 h]

/-- The level structure of `geomGridFloor` on `[0, 1]`: for every `t` there is `w` in the finite
set `{−1} ∪ {t_j : j ≤ m}` with `t < geomGridFloor b m s ↔ w < s` for all `s ∈ [0, 1]`. This is
the book's decomposition of the subgraphs of `f_ε` into the sets `{f > t_{j-1}}` (p. 211). -/
theorem exists_level_geomGridFloor (hb : 1 ≤ b) (t : ℝ) :
    ∃ w ∈ insert (-1 : ℝ) ((Finset.range (m + 1)).image fun j => (b ^ j)⁻¹),
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (t < geomGridFloor b m s ↔ w < s) := by
  classical
  have hb0 : 0 < b := by linarith
  by_cases ht : t < 0
  · exact ⟨-1, Finset.mem_insert_self _ _, fun s hs0 _ =>
      ⟨fun _ => by linarith, fun _ => ht.trans_le (geomGridFloor_nonneg hb0 s)⟩⟩
  push Not at ht
  by_cases hex : ∃ j, j ≤ m ∧ t < (b ^ j)⁻¹
  · obtain ⟨j₀, hj₀m, hj₀⟩ := hex
    set J := Nat.findGreatest (fun j => t < (b ^ j)⁻¹) m with hJdef
    have hJ : t < (b ^ J)⁻¹ := Nat.findGreatest_spec (P := fun j => t < (b ^ j)⁻¹) hj₀m hj₀
    have hJm : J ≤ m := Nat.findGreatest_le m
    refine ⟨(b ^ J)⁻¹, Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨J, Finset.mem_range.2 (by omega), rfl⟩),
      fun s hs0 hs1 => ⟨fun hts => ?_, fun hJs => ?_⟩⟩
    · by_cases h : (b ^ m)⁻¹ < s
      · rw [geomGridFloor_of_lt h] at hts
        have hfm : Nat.find (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s) ≤ m := Nat.find_min' _ h
        have hle : Nat.find (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s) ≤ J :=
          Nat.le_findGreatest (P := fun j => t < (b ^ j)⁻¹) hfm hts
        exact (inv_pow_anti_of_one_le hb hle).trans_lt
          (Nat.find_spec (⟨m, h⟩ : ∃ j : ℕ, (b ^ j)⁻¹ < s))
      · rw [geomGridFloor_of_le (not_lt.1 h)] at hts; linarith
    · have h : (b ^ m)⁻¹ < s := (inv_pow_anti_of_one_le hb hJm).trans_lt hJs
      rw [geomGridFloor_of_lt h]
      exact hJ.trans_le (inv_pow_anti_of_one_le hb (Nat.find_min' _ hJs))
  · push Not at hex
    have h1 : 1 ≤ t := by simpa using hex 0 (Nat.zero_le _)
    refine ⟨(b ^ 0)⁻¹, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨0, by simp, rfl⟩),
      fun s hs0 hs1 => ⟨fun hts => ?_, fun h => ?_⟩⟩
    · linarith [geomGridFloor_le (b := b) (m := m) hs0]
    · simp only [pow_zero, inv_one] at h; linarith

end GridFloor

/-! ### Subgraphs of compositions with a level-preserving map -/

/-- **Subgraphs of `φ ∘ 𝓕`** (the combinatorial step of Lemma 2.6.14, pp. 211–212, with
Problem 2.6.12). Suppose that for every level `t` there is `w ∈ T` (a finite set) such that
`t < φ(f x) ↔ w < f x` for all `f ∈ 𝓕` and `x`. If the upper level sets `{x : f x > w}` of `𝓕`
shatter no set of more than `V` points, then the subgraphs of `{φ ∘ f : f ∈ 𝓕}` shatter no set of
more than `#T · V` points. -/
theorem card_le_of_shatters_subgraph_comp {𝓕 : Set (α → ℝ)} {φ : ℝ → ℝ} {T : Finset ℝ}
    (hT : ∀ t : ℝ, ∃ w ∈ T, ∀ f ∈ 𝓕, ∀ x, t < φ (f x) ↔ w < f x) {V : ℕ}
    (hV : ∀ s : Finset α, Shatters (upperLevelSets 𝓕) s → s.card ≤ V)
    {s : Finset (α × ℝ)} (hs : Shatters (subgraph '' ((fun f => φ ∘ f) '' 𝓕)) s) :
    s.card ≤ T.card * V := by
  classical
  choose w hwT hw using hT
  have hfib : ∀ v ∈ T, (s.filter fun p => w p.2 = v).card ≤ V := by
    intro v _
    set s' := s.filter fun p => w p.2 = v with hs'
    have hinj : Set.InjOn Prod.fst (s' : Set (α × ℝ)) := by
      intro p hp q hq hpq
      by_contra hne
      have hp' := Finset.mem_filter.1 hp
      have hq' := Finset.mem_filter.1 hq
      obtain ⟨c, hc, hcs⟩ := hs {p} (Finset.singleton_subset_iff.2 hp'.1)
      obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := hc
      have hpc : p.2 < φ (f p.1) := by
        have : p ∈ (s : Set (α × ℝ)) ∩ subgraph (φ ∘ f) := by rw [hcs]; simp
        exact this.2
      have hqc : ¬ q.2 < φ (f q.1) := by
        intro hq''
        have : q ∈ (s : Set (α × ℝ)) ∩ subgraph (φ ∘ f) := ⟨hq'.1, hq''⟩
        rw [hcs] at this
        exact hne (Finset.mem_singleton.1 (Finset.mem_coe.1 this)).symm
      apply hqc
      rw [hw q.2 f hf q.1, hq'.2, ← hpq, ← hp'.2]
      exact (hw p.2 f hf p.1).1 hpc
    have hsh : Shatters (upperLevelSets 𝓕) (s'.image Prod.fst) := by
      intro u hu
      obtain ⟨c, hc, hcs⟩ := hs (s'.filter fun p => p.1 ∈ u)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := hc
      refine ⟨{x | v < f x}, ⟨f, hf, v, rfl⟩, ?_⟩
      ext x
      constructor
      · rintro ⟨hx1, hx2⟩
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx1)
        have hp' := Finset.mem_filter.1 hp
        have hpc : p.2 < φ (f p.1) := (hw p.2 f hf p.1).2 (by rw [hp'.2]; exact hx2)
        have : p ∈ (s : Set (α × ℝ)) ∩ subgraph (φ ∘ f) := ⟨hp'.1, hpc⟩
        rw [hcs] at this
        exact Finset.mem_coe.2 (Finset.mem_filter.1 this).2
      · intro hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hu (Finset.mem_coe.1 hx))
        refine ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp), ?_⟩
        have hp' := Finset.mem_filter.1 hp
        have : p ∈ (s : Set (α × ℝ)) ∩ subgraph (φ ∘ f) := by
          rw [hcs]; exact Finset.mem_filter.2 ⟨hp, hx⟩
        have h2 := (hw p.2 f hf p.1).1 this.2
        rw [hp'.2] at h2
        exact h2
    have := hV _ hsh
    rwa [Finset.card_image_of_injOn hinj] at this
  calc s.card = ∑ v ∈ T, (s.filter fun p => w p.2 = v).card :=
        Finset.card_eq_sum_card_fiberwise fun p _ => hwT p.2
    _ ≤ ∑ _v ∈ T, V := Finset.sum_le_sum hfib
    _ = T.card * V := by rw [Finset.sum_const, smul_eq_mul]

/-! ### Lemma 2.6.14 -/

/-- The constant `A = 2 + 215 (1 + r) V` of Lemma 2.6.14 (`lpPackingNumber_le_of_isVCMajor`;
library's). -/
noncomputable def vcMajorEntropyConst (r : ℝ) (V : ℕ) : ℝ := 2 + 215 * (1 + r) * V

variable [MeasurableSpace α] {Q : Measure α}

/-- **Lemma 2.6.14** (bounded VC-major classes; van der Vaart and Wellner 2023, p. 211). Let `Q`
be a probability measure, `F` a measurable envelope with `0 ≤ F ≤ 1`, and `𝓕` a class of
measurable functions with `0 ≤ f ≤ F` whose upper level sets `{x : f x > t}` (`f ∈ 𝓕`, `t ∈ ℝ`)
shatter no set of more than `V` points (a VC-major class, p. 211). Then for `r ≥ 1` and
`0 < ε < 1/2`,
`log D(ε‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ (A/ε) log(1/ε) log(1/(ε‖F‖_{Q,r}))`
with `A = vcMajorEntropyConst r V = 2 + 215 (1 + r) V`.

Deviations: nonnegative functions (the book's reduction to this case is not formalized);
packing numbers; measurability of `F` (`hFm`) is an extra hypothesis. The book's subgraph
decomposition (p. 211) omits the levels `t ≤ t_m`; the count here is `(m + 2) V`. The book's
inequality defining `m(ε)` is vacuous as printed; here `m = ⌈log(1/η)/log b⌉` with
`η = ε‖F‖/5`. The proof is the book's: with `b = 1 + ε/5` and the grid `t_j = b^{-j}`,
`t_m ≤ ε‖F‖/5`, the rounded class `𝓕_ε = {geomGridFloor b m ∘ f}` approximates `𝓕` within
`2ε‖F‖/5` in `L_r(Q)`, is VC-subgraph with at most `(m + 2) V` shattered points
(`card_le_of_shatters_subgraph_comp`), and Theorem 2.6.7
(`lpPackingNumber_le_of_vcSubgraph_haussler`) bounds its packing numbers; `m ≲ ε⁻¹ log(1/(ε‖F‖))`
(p. 212). -/
theorem lpPackingNumber_le_of_isVCMajor [IsProbabilityMeasure Q] {𝓕 : Set (α → ℝ)}
    {F : α → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ x, 0 ≤ f x ∧ f x ≤ F x) {V : ℕ}
    (hV : ∀ s : Finset α, Shatters (upperLevelSets 𝓕) s → s.card ≤ V) {r : ℝ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ M : ℕ, lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) 𝓕 ≤ M ∧
      log M ≤ vcMajorEntropyConst r V / ε * log (1 / ε) *
        log (1 / (ε * (eLpNorm F (ENNReal.ofReal r) Q).toReal)) := by
  classical
  have hp0 : ENNReal.ofReal r ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  have hptop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (by linarith)
  have hp1 : 1 ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hFle : eLpNorm F (ENNReal.ofReal r) Q ≤ 1 := by
    have := eLpNorm_le_of_ae_bound (μ := Q) (p := ENNReal.ofReal r) (C := 1)
      hFm.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hF0 x)]; exact hF1 x)
    simpa using this
  have hFmem : MemLp F (ENNReal.ofReal r) Q :=
    MemLp.of_bound hFm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hF0 x)]; exact hF1 x)
  set L := (eLpNorm F (ENNReal.ofReal r) Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hL1 : L ≤ 1 := by
    rw [hL]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hFle)
  have hLeq : eLpNorm F (ENNReal.ofReal r) Q = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hFmem.eLpNorm_ne_top).symm
  have hbound : ∀ f ∈ 𝓕, eLpNorm f (ENNReal.ofReal r) Q ≤ eLpNorm F (ENNReal.ofReal r) Q :=
    fun f hf => eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun x => by
      rw [Real.norm_of_nonneg (h𝓕F f hf x).1]; exact (h𝓕F f hf x).2
  rcases hL0.eq_or_lt with hL0' | hLpos
  · -- degenerate case `‖F‖_{Q,r} = 0`
    refine ⟨1, ?_, by rw [← hL0']; simp⟩
    refine lpPackingNumber_le_of_forall_finset fun S hS hsep => Finset.card_le_one.2 ?_
    intro f hf g hg
    by_contra hne
    have h1 := hsep hf hg hne
    have hz : ∀ k ∈ 𝓕, eLpNorm k (ENNReal.ofReal r) Q = 0 := fun k hk =>
      le_antisymm ((hbound k hk).trans (by rw [hLeq, ← hL0', ENNReal.ofReal_zero])) zero_le
    have h2 : eLpNorm (f - g) (ENNReal.ofReal r) Q ≤ 0 := by
      calc eLpNorm (f - g) (ENNReal.ofReal r) Q = eLpNorm (f + -g) (ENNReal.ofReal r) Q := by
            rw [sub_eq_add_neg]
        _ ≤ eLpNorm f (ENNReal.ofReal r) Q + eLpNorm (-g) (ENNReal.ofReal r) Q :=
            eLpNorm_add_le hp1
        _ = 0 := by rw [eLpNorm_neg, hz f (hS hf), hz g (hS hg), add_zero]
    exact absurd h1 (not_lt.2 (h2.trans zero_le))
  -- the grid
  set ε' := ε / 5 with hε'
  have hε'0 : 0 < ε' := by positivity
  set η := ε' * L with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    have : ε' < 1 := by linarith
    nlinarith
  set b := 1 + ε' with hb
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < log b := Real.log_pos hb1
  have hlog1η : 0 ≤ log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  set m := ⌈log (1 / η) / log b⌉₊ with hm
  have htm : (b ^ m)⁻¹ ≤ η := by
    have h1 : log (1 / η) ≤ m * log b := by
      have := Nat.le_ceil (log (1 / η) / log b)
      rwa [div_le_iff₀ hlogb] at this
    have h2 : 1 / η ≤ b ^ m := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]; exact h1
    rw [inv_le_comm₀ (by positivity) hη0]
    rwa [one_div] at h2
  set φ := geomGridFloor b m with hφ
  set 𝓖 : Set (α → ℝ) := (fun f => φ ∘ f) '' 𝓕 with h𝓖
  -- the rounded class is VC-subgraph
  set T : Finset ℝ := insert (-1 : ℝ) ((Finset.range (m + 1)).image fun j => (b ^ j)⁻¹)
    with hT
  have hTcard : T.card ≤ m + 2 := by
    calc T.card ≤ ((Finset.range (m + 1)).image fun j => (b ^ j)⁻¹).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (m + 1) + 1 := by
          have := Finset.card_image_le (s := Finset.range (m + 1)) (f := fun j => (b ^ j)⁻¹)
          rw [Finset.card_range] at this; omega
  set V' := (m + 2) * V with hV'
  have hshat : ∀ s : Finset (α × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V' := by
    intro s hs
    refine (card_le_of_shatters_subgraph_comp (T := T) ?_ hV hs).trans
      (Nat.mul_le_mul_right _ hTcard)
    intro t
    obtain ⟨w, hw, hw'⟩ := exists_level_geomGridFloor (m := m) hb1.le t
    exact ⟨w, hw, fun f hf x => hw' (f x) (h𝓕F f hf x).1 ((h𝓕F f hf x).2.trans (hF1 x))⟩
  have hφm : Measurable φ := (geomGridFloor_mono hb1.le).measurable
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact hφm.comp (h𝓕m f hf)
  have h𝓖F : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ F x := by
    rintro _ ⟨f, hf, rfl⟩ x
    show |φ (f x)| ≤ F x
    rw [abs_of_nonneg (geomGridFloor_nonneg hb0 _)]
    exact (geomGridFloor_le (h𝓕F f hf x).1).trans (h𝓕F f hf x).2
  -- Theorem 2.6.7 for the rounded class
  have hint : Integrable (fun x => F x ^ r) Q := by
    have := hFmem.integrable_norm_rpow hp0 hptop
    simpa [Real.norm_of_nonneg (hF0 _), hpr] using this
  have hLI : L = (∫ x, F x ^ r ∂Q) ^ (1 / r) := by
    rw [hL, hFmem.eLpNorm_eq_integral_rpow_norm hp0 hptop, ENNReal.toReal_ofReal (by positivity)]
    simp [Real.norm_of_nonneg (hF0 _), hpr, one_div]
  have hIpos : 0 < ∫ x, F x ^ r ∂Q := by
    rcases (integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _ :
      0 ≤ ∫ x, F x ^ r ∂Q).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity)] at hLI; linarith
    · exact h0
  have hH := lpPackingNumber_le_of_vcSubgraph_haussler Q 𝓖 F hFm hF0 h𝓖m h𝓖F hshat hr hint
    hIpos (ε := ε') hε'0 (by linarith)
  rw [← hLI] at hH
  set X := 2 * (8 * Real.exp 1) ^ V' * (2 / ε') ^ (r * V') with hX
  have hX1 : 1 ≤ X := by
    have h1 : 1 ≤ (8 * Real.exp 1) ^ V' :=
      one_le_pow₀ (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
    have h2 : 1 ≤ (2 / ε') ^ (r * V') :=
      Real.one_le_rpow (by rw [le_div_iff₀ hε'0]; linarith) (by positivity)
    nlinarith
  set M := ⌈X⌉₊ with hM
  have hDG : lpPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal η) 𝓖 ≤ M := by
    refine ENat.toENNReal_le.1 (hH.trans ?_)
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil X)
  -- approximation of `𝓕` by the rounded class
  have happrox : ∀ f ∈ 𝓕, ∃ g ∈ 𝓖,
      eLpNorm (f - g) (ENNReal.ofReal r) Q ≤ ENNReal.ofReal (2 * η) := by
    intro f hf
    refine ⟨φ ∘ f, ⟨f, hf, rfl⟩, ?_⟩
    have hG : (fun x => ε' * F x + η) = ε' • F + (fun _ : α => η) := by
      ext x; simp [smul_eq_mul]
    have hpt : ∀ x, ‖(f - φ ∘ f) x‖ ≤ ε' * F x + η := by
      intro x
      obtain ⟨h0, hle⟩ := h𝓕F f hf x
      have hlo : φ (f x) ≤ f x := geomGridFloor_le h0
      have hup := sub_geomGridFloor_le (m := m) hb1.le h0 (hle.trans (hF1 x))
      have hb' : b - 1 = ε' := by rw [hb]; ring
      rw [hb'] at hup
      have := mul_le_mul_of_nonneg_left hle hε'0.le
      simp only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc eLpNorm (f - φ ∘ f) (ENNReal.ofReal r) Q
        ≤ eLpNorm (ε' • F + (fun _ : α => η)) (ENNReal.ofReal r) Q := by
          rw [← hG]
          exact eLpNorm_mono_real ((h𝓕m f hf).sub (hφm.comp (h𝓕m f hf))).aestronglyMeasurable hpt
      _ ≤ eLpNorm (ε' • F) (ENNReal.ofReal r) Q +
            eLpNorm (fun _ : α => η) (ENNReal.ofReal r) Q := eLpNorm_add_le hp1
      _ = ENNReal.ofReal (2 * η) := by
          rw [eLpNorm_const_smul, eLpNorm_const' _ hp0 hptop, measure_univ, ENNReal.one_rpow,
            mul_one, hLeq, Real.eNorm_eq_ofReal hε'0.le, Real.eNorm_eq_ofReal hη0.le,
            ← ENNReal.ofReal_mul hε'0.le, ← ENNReal.ofReal_add (by positivity) hη0.le]
          congr 1; rw [hη]; ring
  have hclose := lpPackingNumber_add_two_mul_le (r := ENNReal.ofReal r) hp1 (A := 𝓕) (B := 𝓖)
    happrox hDG
  have hrad : ENNReal.ofReal η + 2 * ENNReal.ofReal (2 * η) = ENNReal.ofReal (ε * L) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add hη0.le (by positivity)]
    congr 1; rw [hη, hε']; ring
  rw [hrad] at hclose
  refine ⟨M, hclose, ?_⟩
  -- the counting
  set a := log (1 / ε) with ha
  set c := log (1 / (ε * L)) with hc
  have hlog2 := Real.log_two_gt_d9
  have hεL : ε * L < 1 / 2 := by nlinarith
  have ha2 : log 2 < a := Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hε]; linarith)
  have hc2 : log 2 < c :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have hcε : 1 ≤ c / ε := by rw [le_div_iff₀ hε]; linarith
  have hlog8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog5 : log 5 ≤ 3 * log 2 := by
    rw [← hlog8]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog10 : log 10 ≤ 4 * log 2 := by
    rw [show (4 : ℝ) * log 2 = log (2 ^ 4) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by norm_num)
  -- `m + 2 ≤ 43 c / ε`
  have hlogb2 : ε' / 2 ≤ log b := by
    have h1 := Real.one_sub_inv_le_log_of_pos hb0
    have h2 : 1 - b⁻¹ = ε' / b := by
      rw [eq_div_iff hb0.ne', sub_mul, inv_mul_cancel₀ hb0.ne', one_mul, hb]; ring
    have h3 : ε' / 2 ≤ ε' / b := div_le_div_of_nonneg_left hε'0.le hb0 (by linarith)
    linarith
  have hlogη : log (1 / η) ≤ 4 * c := by
    have : 1 / η = 5 * (1 / (ε * L)) := by rw [hη, hε']; field_simp
    rw [this, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hmc : (m : ℝ) + 2 ≤ 43 * c / ε := by
    have h1 : (m : ℝ) < log (1 / η) / log b + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog1η hlogb.le)
    have h2 : log (1 / η) / log b ≤ log (1 / η) / (ε' / 2) :=
      div_le_div_of_nonneg_left hlog1η (by positivity) hlogb2
    have h3 : log (1 / η) / (ε' / 2) = 10 * log (1 / η) / ε := by rw [hε']; field_simp; ring
    have h4 : 10 * log (1 / η) / ε ≤ 40 * c / ε :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    have h5 : 43 * c / ε = 40 * c / ε + 3 * (c / ε) := by ring
    linarith
  -- `log M ≤ 2 a + 5 (1 + r) V' a`
  have hX0 : 0 < X := by linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.ceil_pos.2 hX0)
  have hMle : (M : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one hX0.le
    linarith
  have hlogX : log (2 * X) ≤ 2 * a + 5 * (1 + r) * V' * a := by
    have h8e : log (8 * Real.exp 1) ≤ 5 * a := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp, hlog8]; linarith
    have h2ε : log (2 / ε') ≤ 5 * a := by
      have : 2 / ε' = 10 * (1 / ε) := by rw [hε']; field_simp; ring
      rw [this, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hpow : (0 : ℝ) < (8 * Real.exp 1) ^ V' := by positivity
    have hrp : (0 : ℝ) < (2 / ε') ^ (r * V') := by positivity
    rw [hX, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) hrp.ne',
      Real.log_mul (by norm_num) hpow.ne', Real.log_pow, Real.log_rpow (by positivity)]
    have hV'0 : (0 : ℝ) ≤ V' := by positivity
    have e1 := mul_le_mul_of_nonneg_left h8e hV'0
    have e2 := mul_le_mul_of_nonneg_left h2ε (by positivity : (0 : ℝ) ≤ r * V')
    nlinarith
  have ha0 : 0 < a := by linarith
  have hV'r : (V' : ℝ) = ((m : ℝ) + 2) * V := by rw [hV']; push_cast; ring
  have e1 : 5 * (1 + r) * V' * a ≤ 5 * (1 + r) * V * a * (43 * c / ε) := by
    have h0 : 0 ≤ 5 * (1 + r) * V * a := by positivity
    calc 5 * (1 + r) * V' * a = (5 * (1 + r) * V * a) * ((m : ℝ) + 2) := by rw [hV'r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmc h0
  have e2 : 2 * a ≤ 2 * a * (c / ε) := le_mul_of_one_le_right (by positivity) hcε
  calc log M ≤ log (2 * X) := Real.log_le_log hMpos hMle
    _ ≤ 2 * a + 5 * (1 + r) * V' * a := hlogX
    _ ≤ 2 * a * (c / ε) + 5 * (1 + r) * V * a * (43 * c / ε) := by linarith
    _ = vcMajorEntropyConst r V / ε * a * c := by unfold vcMajorEntropyConst; ring

end EmpiricalProcess
