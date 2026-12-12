/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Monotone

/-!
# Sharp bracketing numbers of monotone functions in `L₁(Q)`

van der Vaart and Wellner (2023), §2.7.3, Theorem 2.7.9 (p. 239, proof pp. 239–242): the class
`𝓕` of monotone functions `f : ℝ → [0, 1]` satisfies `log N_[](ε, 𝓕, L_r(Q)) ≤ K (1/ε)` for every
probability measure `Q` on `ℝ` and every `r ≥ 1`, with `K` depending on `r` only.

## What is proved

The case `r = 1` of Theorem 2.7.9, with the explicit constant `K = 6` (the library's own):
`log_lpBracketingNumber_monotoneUnitClass_le_one` states, for every probability measure `Q` on
`ℝ` and `0 < ε ≤ 1`,

  `log N_[](ε, 𝓕, L₁(Q)) ≤ 6 ε⁻¹`.

This removes the `log ε⁻¹` of `log_lpBracketingNumber_monotoneUnitClass_le` in
`EmpiricalProcess.Bracketing.Monotone` at `r = 1`.

## Proof (not the book's)

The proof reuses the single-scale step brackets of `EmpiricalProcess.Bracketing.Monotone` and
replaces the crude code count `m^M` there by an exact count of monotone codes:

* the quantile grid `S` of `exists_quantile_grid` with `m = M = ⌈3/ε⌉` (at most `M − 1` points,
  every interval avoiding `S` has `Q`-mass `≤ 1/M`) and value step `δ = ε/3` (the library's
  choices);
* `eLpNorm_stepUpper_sub_stepLower_le` at `r = 1` gives bracket size `≤ δ (1 + M/M) = 2ε/3 < ε`;
* the code `levelCode S M k` of a monotone discretization is antitone
  (`antitone_levelCode`), and antitone maps `Fin M → Fin (n + 1)` number at most `2^{M+n}`
  (`card_filter_antitone_le`): `c ↦ {i + (n − c i) : i < M}` injects them into the subsets of
  `Fin (M + n)` (the stars-and-bars count `C(M + n, M) ≤ 2^{M+n}`; this encoding is the
  library's own);
* hence `N_[] ≤ 2^{2M−1}` for nondecreasing functions (`lpBracketingNumber_increasing_le_one`)
  and `N_[] ≤ 2^{2M}` for monotone ones by the reflection `f ↦ 1 − f`
  (`lpBracketingNumber_monotoneUnitClass_le_one`), so `log N_[] ≤ 2M log 2 ≤ 8 log 2 · ε⁻¹`.

The book instead reduces to Lebesgue measure on `[0, 1]` by the quantile transform and counts
left brackets on adaptively refined dyadic partitions (pp. 239–242). At `r = 1` no adaptivity is
needed, which is why the single-scale construction suffices here.

## `r > 1`

For `r > 1` see `EmpiricalProcess.Bracketing.MonotoneGeneral`. A single fixed grid appears
insufficient (heuristic, not proved): one jump of `f` forces `m ≳ M^r` grid points and a code
of length `≈ (r − 1) M log M`. Intersecting single-scale brackets over the scales `t ≤ m`
suffices, without the book's adaptive partitions or tree count.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal

/-! ### Counting antitone codes -/

section Count

variable (M : ℕ)

/-- The code `levelCode S M k` is antitone in the level, for any `k`: the upper set
`{s ∈ S : i < k s}` shrinks as `i` grows. -/
theorem antitone_levelCode (S : Finset ℝ) (k : ℝ → ℕ) : Antitone (levelCode S M k) := by
  intro i j hij
  rw [Fin.le_iff_val_le_val]
  refine card_le_card fun s hs => ?_
  rw [mem_filter] at hs ⊢
  exact ⟨hs.1, lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hij) hs.2⟩

/-- The shift `i ↦ i + (n − c i)` (the library's own encoding): strictly increasing when `c` is
antitone, so an antitone code is determined by the range of its shift. -/
def antitoneShift {n : ℕ} (c : Fin M → Fin (n + 1)) (i : Fin M) : Fin (M + n) :=
  ⟨i + (n - c i), by have := i.2; omega⟩

variable {M} in
theorem strictMono_antitoneShift {n : ℕ} {c : Fin M → Fin (n + 1)} (hc : Antitone c) :
    StrictMono (antitoneShift M c) := by
  intro i j hij
  have h1 : (c j : ℕ) ≤ c i := Fin.le_iff_val_le_val.1 (hc hij.le)
  have h2 := (c i).2
  have h3 := (c j).2
  have h4 : (i : ℕ) < j := hij
  rw [Fin.lt_def]
  simp only [antitoneShift]
  omega

open scoped Classical in
/-- **Exact count of monotone codes.** Antitone maps `Fin M → Fin (n + 1)` number at most
`2^{M+n}` (their exact number is `C(M + n, M)`). -/
theorem card_filter_antitone_le (n : ℕ) :
    #(univ.filter fun c : Fin M → Fin (n + 1) => Antitone c) ≤ 2 ^ (M + n) := by
  calc #(univ.filter fun c : Fin M → Fin (n + 1) => Antitone c)
      ≤ #(univ : Finset (Finset (Fin (M + n)))) := by
        refine card_le_card_of_injOn (fun c => univ.image (antitoneShift M c))
          (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro c hc c' hc' h
        replace hc := (mem_filter.1 (mem_coe.1 hc)).2
        replace hc' := (mem_filter.1 (mem_coe.1 hc')).2
        have hr : Set.range (antitoneShift M c) = Set.range (antitoneShift M c') := by
          have := congrArg (fun s : Finset (Fin (M + n)) => (s : Set (Fin (M + n)))) h
          simpa only [coe_image, coe_univ, Set.image_univ] using this
        have heq := ((strictMono_antitoneShift hc).range_inj_of_wellFoundedLT
          (strictMono_antitoneShift hc')).1 hr
        funext i
        have hi := congrArg Fin.val (congrFun heq i)
        simp only [antitoneShift] at hi
        have := (c i).2
        have := (c' i).2
        ext
        omega
    _ = 2 ^ (M + n) := by simp [card_univ, Fintype.card_finset]

end Count

/-! ### Theorem 2.7.9 for `r = 1` -/

section Main

variable {Q : Measure ℝ} [IsProbabilityMeasure Q]

open scoped Classical in
/-- **Nondecreasing functions, `r = 1`** (toward Theorem 2.7.9, p. 239): for every probability
measure `Q` on `ℝ` and `ε > 0`, the nondecreasing functions `ℝ → [0, 1]` satisfy
`N_[](ε, ·, L₁(Q)) ≤ 2^{2M−1}` with `M = ⌈3/ε⌉` (the library's choice). -/
theorem lpBracketingNumber_increasing_le_one {ε : ℝ} (hε : 0 < ε) :
    lpBracketingNumber Q 1 (ENNReal.ofReal ε) increasingUnitClass ≤
      ((2 ^ (2 * ⌈3 / ε⌉₊ - 1) : ℕ) : ℕ∞) := by
  set M := ⌈3 / ε⌉₊ with hMdef
  set δ := ε / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have hM : 0 < M := Nat.ceil_pos.2 (by positivity)
  obtain ⟨S, hScard, hS⟩ := exists_quantile_grid (Q := Q) M hM
  set T := (univ.filter fun c : Fin M → Fin (S.card + 1) => Antitone c) with hTdef
  set e := T.equivFin
  set b : Fin T.card → (ℝ → ℝ) × (ℝ → ℝ) := fun j =>
    (stepLower δ S (levelDecode S M (e.symm j).1),
      stepUpper δ S M (levelDecode S M (e.symm j).1))
  have hsize : ENNReal.ofReal δ * (1 + (M : ℝ≥0∞) * ((M : ℝ≥0∞)⁻¹) ^ (1 / (1 : ℝ))) <
      ENNReal.ofReal ε := by
    have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
    rw [div_one, ENNReal.rpow_one, ENNReal.mul_inv_cancel hM0 (ENNReal.natCast_ne_top M),
      show (1 + 1 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul hδ.le,
      ENNReal.ofReal_lt_ofReal_iff hε]
    rw [hδdef]
    linarith
  have hcover : IsBracketCover (LpAdmissible Q 1) (lpBracketSize Q 1) (ENNReal.ofReal ε)
      increasingUnitClass b := by
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · have hk := monotone_levelDecode S M (e.symm j).1
      have hkM := levelDecode_le S M (e.symm j).1
      obtain ⟨hadm, hle⟩ := stepBracket_admissible (Q := Q) hδ.le hk hkM 1
      refine ⟨hadm, hle, ?_⟩
      have h := eLpNorm_stepUpper_sub_stepLower_le (Q := Q) (r := 1) le_rfl hδ.le hM hk hkM hS
      rw [ENNReal.ofReal_one] at h
      exact h.trans_lt hsize
    · obtain ⟨hfm, hf01⟩ := hf
      set kf : ℝ → ℕ := fun x => ⌊f x / δ⌋₊ with hkfdef
      have hkf : Monotone kf := fun x y h =>
        Nat.floor_mono (div_le_div_of_nonneg_right (hfm h) hδ.le)
      have hkfM : ∀ x, kf x ≤ M := by
        intro x
        refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
        rw [hδdef, div_div_eq_mul_div, div_le_div_iff_of_pos_right hε]
        linarith [(hf01 x).2]
      have hagree : ∀ s ∈ S, levelDecode S M (levelCode S M kf) s = kf s :=
        fun s hs => levelDecode_levelCode hkf hkfM hs
      have hmem : levelCode S M kf ∈ T := by
        rw [hTdef, mem_filter]
        exact ⟨mem_univ _, antitone_levelCode M S kf⟩
      refine ⟨e ⟨levelCode S M kf, hmem⟩, fun x => ?_, fun x => ?_⟩
      · simp only [b, Equiv.symm_apply_apply, stepLo_congr S hagree, stepLower]
        have h1 : (stepLo S kf x : ℝ) ≤ kf x := by exact_mod_cast stepLo_le_self S hkf x
        have h2 : (kf x : ℝ) ≤ f x / δ := Nat.floor_le (div_nonneg (hf01 x).1 hδ.le)
        calc δ * (stepLo S kf x : ℝ) ≤ δ * (f x / δ) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) hδ.le
          _ = f x := by field_simp
      · simp only [b, Equiv.symm_apply_apply, stepHi_congr S M hagree, stepUpper]
        have h1 : (kf x : ℝ) ≤ stepHi S M kf x := by
          exact_mod_cast self_le_stepHi S hkf (hkfM x)
        have h2 : f x / δ < kf x + 1 := Nat.lt_floor_add_one _
        calc f x = δ * (f x / δ) := by field_simp
          _ ≤ δ * (stepHi S M kf x + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  calc lpBracketingNumber Q 1 (ENNReal.ofReal ε) increasingUnitClass
      ≤ ((T.card : ℕ) : ℕ∞) := iInf₂_le _ ⟨b, hcover⟩
    _ ≤ ((2 ^ (M + S.card) : ℕ) : ℕ∞) := by
        exact_mod_cast card_filter_antitone_le M S.card
    _ ≤ ((2 ^ (2 * M - 1) : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Monotone functions, `r = 1`** (Theorem 2.7.9, p. 239, at `r = 1`): for every probability
measure `Q` on `ℝ` and `ε > 0`, `N_[](ε, 𝓕, L₁(Q)) ≤ 2^{2M}` with `M = ⌈3/ε⌉` (the library's
choice), for the class `𝓕` of monotone functions `ℝ → [0, 1]`. -/
theorem lpBracketingNumber_monotoneUnitClass_le_one {ε : ℝ} (hε : 0 < ε) :
    lpBracketingNumber Q 1 (ENNReal.ofReal ε) monotoneUnitClass ≤
      ((2 ^ (2 * ⌈3 / ε⌉₊) : ℕ) : ℕ∞) := by
  have hle := lpBracketingNumber_increasing_le_one (Q := Q) hε
  have hne : lpBracketingNumber Q 1 (ENNReal.ofReal ε) increasingUnitClass ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top hne
  set n := (lpBracketingNumber Q 1 (ENNReal.ofReal ε) increasingUnitClass).toNat
  have hn : n ≤ 2 ^ (2 * ⌈3 / ε⌉₊ - 1) := by
    have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
    rwa [ENat.toNat_natCast] at this
  have hM : 0 < ⌈3 / ε⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h2 : 2 ^ (2 * ⌈3 / ε⌉₊) = 2 * 2 ^ (2 * ⌈3 / ε⌉₊ - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc lpBracketingNumber Q 1 (ENNReal.ofReal ε) monotoneUnitClass
      ≤ ((n + n : ℕ) : ℕ∞) := iInf₂_le _ ⟨_, isBracketCover_monotoneUnitClass hb⟩
    _ ≤ _ := by exact_mod_cast (by omega : n + n ≤ 2 ^ (2 * ⌈3 / ε⌉₊))

/-- **Theorem 2.7.9 for `r = 1`** (p. 239): for every probability measure `Q` on `ℝ` and
`0 < ε ≤ 1` (for `ε > 1` the single bracket `[0, 1]` gives `N_[] = 1`),
`log N_[](ε, 𝓕, L₁(Q)) ≤ 6 ε⁻¹` for the class `𝓕` of monotone functions `ℝ → [0, 1]`. The constant
`K = 6` is the library's own (the book's `K` is unspecified). -/
theorem log_lpBracketingNumber_monotoneUnitClass_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    lpBracketingNumber Q 1 (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q 1 (ENNReal.ofReal ε) monotoneUnitClass).toNat ≤
        6 * ε⁻¹ := by
  have hle := lpBracketingNumber_monotoneUnitClass_le_one (Q := Q) hε
  set N := lpBracketingNumber Q 1 (ENNReal.ofReal ε) monotoneUnitClass
  set M := ⌈3 / ε⌉₊ with hMdef
  have hne : N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  refine ⟨hne, ?_⟩
  have hn : N.toNat ≤ 2 ^ (2 * M) := by
    have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
    rwa [ENat.toNat_natCast] at this
  have hu1 : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε, hε1⟩
  have hM : (M : ℝ) ≤ 4 * ε⁻¹ := by
    have h1 : (M : ℝ) < 3 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : 3 / ε = 3 * ε⁻¹ := div_eq_mul_inv _ _
    linarith
  have hl2 := Real.log_two_lt_d9
  have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : Real.log N.toNat ≤ (2 * M) * Real.log 2 := by
    rcases Nat.eq_zero_or_pos N.toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    calc Real.log N.toNat ≤ Real.log ((2 ^ (2 * M) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)
      _ = (2 * M) * Real.log 2 := by
          push_cast
          rw [Real.log_pow]
          push_cast
          ring
  calc Real.log N.toNat ≤ (2 * M) * Real.log 2 := hlogN
    _ ≤ (2 * (4 * ε⁻¹)) * Real.log 2 := by gcongr
    _ ≤ 6 * ε⁻¹ := by nlinarith

end Main

end EmpiricalProcess
