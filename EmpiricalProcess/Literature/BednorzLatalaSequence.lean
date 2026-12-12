/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Talagrand's sequence lemma (Lemma 6.1 of Bednorz and Latała)

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203, Lemma 6.1 (p. 1190), quoting
* M. Talagrand (2014), *Upper and Lower Bounds for Stochastic Processes*, Springer
  (reference [25] of [BL14]), Lemma 2.6.3.

For `α > 1` and a bounded sequence `aₙ ≥ 0`, let `V` be the set of indices `m` that dominate
every other index in the sense `aₙ < aₘ α^{|n − m|}` for `n ≠ m`. Then
`∑ₙ aₙ ≤ 2 (1 − α⁻¹)⁻¹ ∑_{m ∈ V} aₘ`.

## Main declarations

* `exists_dominant_index`: every `n` with `aₙ > 0` is dominated by some `m ∈ V`:
  `aₙ α^{|n − m|} ≤ aₘ`.
* `tsum_ofReal_le_of_dominant`: **Lemma 6.1** of [BL14], with sums in `ℝ≥0∞`;
  `tsum_ofReal_half_pow_le`: an instance (non-vacuity).

## Deviations from [BL14]

* The paper assumes `aₙ > 0`; here `aₙ ≥ 0` suffices (indices with `aₙ = 0` contribute
  nothing).
* The sums are taken in `ℝ≥0∞`, so no summability assumption is needed.
* The paper's proof uses maximal elements of the order `n ≼ m ⟺ aₘ ≥ aₙ α^{|n−m|}` and the
  absence of infinite increasing chains; here the dominating index is chosen directly as a
  maximizer of `m ↦ aₘ α^{−|n−m|}` (which is attained since `a` is bounded), with ties broken by
  the largest `aₘ`.
-/

namespace EmpiricalProcess.BednorzLatala

open Finset
open scoped ENNReal

/-- The set `V` of Lemma 6.1 of [BL14] (p. 1190): indices `m` with `aₙ < aₘ α^{|n − m|}` for
every `n ≠ m`. -/
def dominantIndices (α : ℝ) (a : ℕ → ℝ) : Set ℕ :=
  {m | ∀ k, k ≠ m → a k < a m * α ^ Nat.dist k m}

/-- Every index `n` with `aₙ > 0` is dominated by an index of `V`: `aₙ α^{|n − m|} ≤ aₘ`
(the maximal elements of the order in the proof of Lemma 6.1 of [BL14], p. 1190). -/
theorem exists_dominant_index {α : ℝ} (hα : 1 < α) {a : ℕ → ℝ}
    (hb : BddAbove (Set.range a)) {n : ℕ} (hn : 0 < a n) :
    ∃ m ∈ dominantIndices α a, a n * α ^ Nat.dist n m ≤ a m := by
  classical
  obtain ⟨B, hB⟩ := hb
  have hB' : ∀ k, a k ≤ B := fun k ↦ hB ⟨k, rfl⟩
  have hα0 : 0 < α := by linarith
  set f : ℕ → ℝ := fun m ↦ a m / α ^ Nat.dist n m with hf
  -- a window outside of which `f < aₙ`
  obtain ⟨R, hR⟩ : ∃ R : ℕ, B < a n * α ^ R := by
    obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (B / a n) hα
    exact ⟨R, by rwa [div_lt_iff₀ hn, mul_comm] at hR⟩
  have hout : ∀ m, R ≤ Nat.dist n m → f m < a n := by
    intro m hm
    have hp : α ^ R ≤ α ^ Nat.dist n m := pow_le_pow_right₀ hα.le hm
    rw [hf, div_lt_iff₀ (by positivity)]
    calc a m ≤ B := hB' m
      _ < a n * α ^ R := hR
      _ ≤ a n * α ^ Nat.dist n m := by gcongr
  set W := range (n + R + 1) with hW
  have hnW : n ∈ W := mem_range.2 (by omega)
  have hWne : W.Nonempty := ⟨n, hnW⟩
  have hinW : ∀ m, m ∉ W → R ≤ Nat.dist n m := by
    intro m hm
    rw [hW, mem_range, not_lt] at hm
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  set M₁ := W.sup' hWne f with hM₁
  have hfn : f n = a n := by simp [hf]
  have hM₁n : a n ≤ M₁ := hfn ▸ le_sup' f hnW
  have hfle : ∀ m, f m ≤ M₁ := by
    intro m
    by_cases hm : m ∈ W
    · exact le_sup' f hm
    · exact ((hout m (hinW m hm)).trans_le hM₁n).le
  obtain ⟨m₁, hm₁W, hm₁⟩ := exists_mem_eq_sup' hWne f
  set W' := W.filter fun m ↦ f m = M₁ with hW'
  have hW'ne : W'.Nonempty := ⟨m₁, mem_filter.2 ⟨hm₁W, hm₁.symm⟩⟩
  obtain ⟨m, hmW', hmax⟩ := W'.exists_max_image a hW'ne
  rw [hW', mem_filter] at hmW'
  have hfm : f m = M₁ := hmW'.2
  have hpos : ∀ k, 0 < α ^ Nat.dist n k := fun k ↦ by positivity
  have ham : 0 < a m := by
    have : 0 < f m := hfm ▸ (hn.trans_le hM₁n)
    rw [hf] at this
    exact (div_pos_iff_of_pos_right (hpos m)).1 this
  refine ⟨m, fun k hk ↦ ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    -- `k` is also a maximizer of `f`
    have hfk : M₁ ≤ f k := by
      rw [← hfm, hf]
      simp only
      rw [div_le_div_iff₀ (hpos m) (hpos k)]
      have htri : Nat.dist n k ≤ Nat.dist n m + Nat.dist m k :=
        Nat.dist.triangle_inequality _ _ _
      rw [Nat.dist_comm m k] at htri
      calc a m * α ^ Nat.dist n k ≤ a m * α ^ Nat.dist k m * α ^ Nat.dist n m := by
            rw [mul_assoc, ← pow_add]
            refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hα.le ?_) ham.le
            omega
        _ ≤ a k * α ^ Nat.dist n m := by gcongr
    have hkW : k ∈ W := by
      by_contra hkW
      exact absurd (hout k (hinW k hkW)) (not_lt.2 (hM₁n.trans hfk))
    have hkW' : k ∈ W' := mem_filter.2 ⟨hkW, le_antisymm (hfle k) hfk⟩
    have h1 := hmax k hkW'
    have h2 : a m < a m * α ^ Nat.dist k m :=
      lt_mul_of_one_lt_right ham (one_lt_pow₀ hα (Nat.dist_pos_of_ne hk).ne')
    linarith
  · have : f n ≤ f m := hfle n |>.trans_eq hfm.symm
    rw [hfn, hf] at this
    simp only at this
    rwa [le_div_iff₀ (hpos m)] at this

/-- `∑ₙ β^{|n − m|} ≤ 2 (1 − β)⁻¹` for `0 ≤ β < 1`. -/
theorem tsum_ofReal_pow_dist_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : ℕ) :
    ∑' k, ENNReal.ofReal (β ^ Nat.dist k m) ≤ ENNReal.ofReal (2 * (1 - β)⁻¹) := by
  have hgeo : ∑' j, ENNReal.ofReal (β ^ j) = ENNReal.ofReal (1 - β)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg hβ0 j)
      (summable_geometric_of_lt_one hβ0 hβ1), tsum_geometric_of_lt_one hβ0 hβ1]
  set s : Set ℕ := {k | m ≤ k}
  rw [← ENNReal.summable.tsum_add_tsum_compl (s := s) ENNReal.summable]
  have h1 : ∑' k : s, ENNReal.ofReal (β ^ Nat.dist k m) ≤ ENNReal.ofReal (1 - β)⁻¹ := by
    rw [← hgeo]
    have : ∀ k : s, Nat.dist k m = (k : ℕ) - m := fun k ↦ by
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le k.2]
    simp only [this]
    have hinj : Function.Injective fun k : s ↦ (k : ℕ) - m := by
      intro x y h
      have hx : m ≤ (x : ℕ) := x.2
      have hy : m ≤ (y : ℕ) := y.2
      simp only at h
      exact Subtype.ext (by omega)
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun j ↦ ENNReal.ofReal (β ^ j)
  have h2 : ∑' k : (sᶜ : Set ℕ), ENNReal.ofReal (β ^ Nat.dist k m) ≤
      ENNReal.ofReal (1 - β)⁻¹ := by
    rw [← hgeo]
    have : ∀ k : (sᶜ : Set ℕ), Nat.dist k m = m - k := fun k ↦ by
      have : (k : ℕ) < m := not_le.1 k.2
      rw [Nat.dist_eq_sub_of_le this.le]
    simp only [this]
    have hinj : Function.Injective fun k : (sᶜ : Set ℕ) ↦ m - (k : ℕ) := by
      intro x y h
      have hx : (x : ℕ) < m := not_le.1 x.2
      have hy : (y : ℕ) < m := not_le.1 y.2
      simp only at h
      exact Subtype.ext (by omega)
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun j ↦ ENNReal.ofReal (β ^ j)
  calc _ ≤ ENNReal.ofReal (1 - β)⁻¹ + ENNReal.ofReal (1 - β)⁻¹ := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * (1 - β)⁻¹) := by
        rw [two_mul, ENNReal.ofReal_add (inv_nonneg.2 (by linarith))
          (inv_nonneg.2 (by linarith))]

/-- **Lemma 6.1** of [BL14] (p. 1190; Talagrand (2014), Lemma 2.6.3): for `α > 1` and a
bounded sequence `aₙ ≥ 0`, `∑ₙ aₙ ≤ 2 (1 − α⁻¹)⁻¹ ∑_{m ∈ V} aₘ`, where
`V = {m : aₙ < aₘ α^{|n − m|} for all n ≠ m}` (`dominantIndices`). -/
theorem tsum_ofReal_le_of_dominant {α : ℝ} (hα : 1 < α) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : BddAbove (Set.range a)) :
    ∑' n, ENNReal.ofReal (a n) ≤
      ENNReal.ofReal (2 * (1 - α⁻¹)⁻¹) * ∑' m : dominantIndices α a, ENNReal.ofReal (a m) := by
  classical
  have hα0 : 0 < α := by linarith
  set β := α⁻¹ with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ hα
  have hstep : ∀ n, ENNReal.ofReal (a n) ≤
      ∑' m : dominantIndices α a, ENNReal.ofReal (a m * β ^ Nat.dist n m) := by
    intro n
    rcases (ha n).lt_or_eq with hn | hn
    · obtain ⟨m, hm, hle⟩ := exists_dominant_index hα hb hn
      refine le_trans ?_ (ENNReal.le_tsum (⟨m, hm⟩ : dominantIndices α a))
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hβ, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hle
    · rw [← hn]; simp
  calc ∑' n, ENNReal.ofReal (a n)
      ≤ ∑' n, ∑' m : dominantIndices α a, ENNReal.ofReal (a m * β ^ Nat.dist n m) :=
        ENNReal.tsum_le_tsum hstep
    _ = ∑' m : dominantIndices α a, ∑' n, ENNReal.ofReal (a m * β ^ Nat.dist n m) :=
        ENNReal.tsum_comm
    _ = ∑' m : dominantIndices α a, ENNReal.ofReal (a m) *
          ∑' n, ENNReal.ofReal (β ^ Nat.dist n m) := by
        refine tsum_congr fun m ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun n ↦ ENNReal.ofReal_mul (ha m)
    _ ≤ ∑' m : dominantIndices α a, ENNReal.ofReal (a m) * ENNReal.ofReal (2 * (1 - β)⁻¹) :=
        ENNReal.tsum_le_tsum fun m ↦ by gcongr; exact tsum_ofReal_pow_dist_le hβ0 hβ1 m
    _ = _ := by rw [ENNReal.tsum_mul_right, mul_comm]

/-- Non-vacuity of `tsum_ofReal_le_of_dominant`: its hypotheses hold for `α = 2` and
`aₙ = 2^{−n}`, where it bounds `∑ₙ 2^{−n} = 2` by `4 ∑_{m ∈ V} 2^{−m}`. -/
theorem tsum_ofReal_half_pow_le :
    ∑' n, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤
      ENNReal.ofReal 4 * ∑' m : dominantIndices 2 (fun n ↦ (1 / 2 : ℝ) ^ n),
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (m : ℕ)) := by
  have h := tsum_ofReal_le_of_dominant (α := 2) one_lt_two (a := fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact pow_le_one₀ (by norm_num) (by norm_num)⟩
  convert h using 2
  norm_num

end EmpiricalProcess.BednorzLatala
