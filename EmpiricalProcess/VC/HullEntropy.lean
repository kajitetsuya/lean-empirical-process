/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.VC.Hulls
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Exponential

/-!
# Entropy of convex hulls in `L₂(Q)` (Theorem 2.6.9, `r = 2`)

van der Vaart and Wellner (2023), Theorem 2.6.9 (pp. 207–209) for `r = 2`: if
`N(ε‖F‖_{Q,2}, 𝓕, L₂(Q)) ≤ C (1/ε)^V` for `0 < ε < 1`, then
`log N(ε‖F‖_{Q,2}, conv 𝓕, L₂(Q)) ≤ K (1/ε)^{2V/(V+2)}`, with `K` depending on `C` and `V` only.
The exponent is the book's (sharp) one. As elsewhere in the library, the statements are for packing
numbers (which bound covering numbers).

## Proof (library's route)

The book proves (2.6.10) by a nested induction and uses a volumetric covering of balls in `ℝ^m`
for the coarse part. The library uses a direct chaining instead, with no volume argument:

* `exists_net_convexHull_chain`: for nets `F₀, F₁, …` with `#F₀ ≤ 1` and each `F_{j+1}` within
  `ρ_j` of `F_j`, `conv F_J ⊆ conv F₀ + ∑_{j<J} conv G_j` with
  `G_j = {f − π_j f : f ∈ F_{j+1}}` (as in the book's proof, p. 208), and each `conv G_j` is
  covered
  by Maurey's lemma (Lemma 2.6.11 for `r = 2`, `VC/Hulls.lean`) with `multichoose #F_{j+1} k_j`
  points;
* `log_multichoose_le_left`, `log_multichoose_le_right`: the two estimates
  `log multichoose n k ≤ (1 + 1/δ) n^{1-δ} (n+k)^δ` and `≤ (1 + 1/δ) k^{1-δ} (n+k)^δ`. The first
  replaces the volumetric bound at the coarse levels (where `k ≫ n`), the second is a relaxation
  of the book's bound `k log(e(1 + n/k))` (Lemma 2.6.11) at the fine levels;
* with nets of size `2^j` at radius `R 2^{-j/V}`, budgets `η_j ∝ 2^{-nW} 2^{-|j-n|/(2V)}`,
  `W = 1/2 + 1/V`, and the `J = n + ⌊nV/2⌋` levels `j < J`, the level costs are geometric
  around `j = n`,
  so the total is `O(2^n)` (`convexHull_lpPackingNumber_dyadic`).

## Main results

* `convexHull_lpPackingNumber_dyadic`: the dyadic form under the net hypothesis
  "`𝓕` has a `R 2^{-j/V}`-net of size `2^j` inside `𝓕` for every `j`" (the book's reformulation
  "covered by `n` balls of radius `L n^{-1/V}`", p. 208). Any measure `Q`, no envelope.
* `convexHull_lpPackingNumber_le`: `log D(εR, conv 𝓕, L₂(Q)) ≤ K (1/ε)^{2V/(V+2)}`, `0 < ε ≤ 1`.
* `convexHull_lpPackingNumber_le_of_envelope`: **Theorem 2.6.9, `r = 2`**, in the book's form with
  an envelope `F`, `‖F‖_{Q,2} < ∞` and the hypothesis on packing numbers (library's convention).

All constants (`hullScale`, `hullCost`, …) are the library's own; they are explicit but not sharp.

## Elsewhere

Theorem 2.6.9 for every `1 < r < ∞` is `convexHull_lpPackingNumber_le_rpow_of_envelope`
(`VC/HullEntropyLp.lean`, with Lemma 2.6.11 for every `r` in `VC/MaureyLp.lean`). The extension to
`sconv 𝓕` (p. 209) is `sconv_lpPackingNumber_le_of_envelope` and Corollary 2.6.12 is
`lpPackingNumber_le_of_tendsto_sconv` (with the corrected exponent `2V/(V+1)`), both in
`VC/HullsEntropy.lean`; Lemma 2.6.14 (nonnegative `f`) is in `VC/MajorEntropy.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {Q : Measure α}

/-! ### Nets for Minkowski sums and for convex hulls of chains -/

omit [MeasurableSpace α] in
/-- The book's decomposition (p. 208): if `pr` maps `F'` into `F`, every point of `conv F'` is a
point of `conv F` plus a point of `conv {f − pr f : f ∈ F'}`. -/
theorem exists_add_of_mem_convexHull [DecidableEq (α → ℝ)] {F' F : Finset (α → ℝ)}
    (pr : (α → ℝ) → α → ℝ) (hpr : ∀ f ∈ F', pr f ∈ F) {h : α → ℝ}
    (hh : h ∈ convexHull ℝ (F' : Set (α → ℝ))) :
    ∃ a ∈ convexHull ℝ (F : Set (α → ℝ)),
      ∃ b ∈ convexHull ℝ ((F'.image fun f => f - pr f : Finset (α → ℝ)) : Set (α → ℝ)),
        h = a + b := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hh
  refine ⟨∑ f ∈ F', w f • pr f, (convex_convexHull ℝ _).sum_mem hw0 hw1
      fun f hf => subset_convexHull ℝ _ (hpr f hf),
    ∑ f ∈ F', w f • (f - pr f), (convex_convexHull ℝ _).sum_mem hw0 hw1
      fun f hf => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hf)), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_sub]
  abel

/-- Nets add under Minkowski sums: radii add and cardinalities multiply. -/
theorem exists_net_of_subset_add {A B C : Set (α → ℝ)}
    (hA : ∀ h ∈ A, ∃ b ∈ B, ∃ c ∈ C, h = b + c) {NB NC : Finset (α → ℝ)} {ηB ηC : ℝ≥0∞}
    (hB : ∀ b ∈ B, ∃ x ∈ NB, eLpNorm (b - x) 2 Q ≤ ηB)
    (hC : ∀ c ∈ C, ∃ x ∈ NC, eLpNorm (c - x) 2 Q ≤ ηC) :
    ∃ N : Finset (α → ℝ), N.card ≤ NB.card * NC.card ∧
      ∀ h ∈ A, ∃ x ∈ N, eLpNorm (h - x) 2 Q ≤ ηB + ηC := by
  classical
  refine ⟨Finset.image₂ (· + ·) NB NC, Finset.card_image₂_le _ _ _, fun h hh => ?_⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := hA h hh
  obtain ⟨xb, hxb, hb'⟩ := hB b hb
  obtain ⟨xc, hxc, hc'⟩ := hC c hc
  refine ⟨xb + xc, Finset.mem_image₂_of_mem hxb hxc, ?_⟩
  calc eLpNorm (b + c - (xb + xc)) 2 Q = eLpNorm ((b - xb) + (c - xc)) 2 Q := by
        congr 1; abel
    _ ≤ eLpNorm (b - xb) 2 Q + eLpNorm (c - xc) 2 Q := eLpNorm_add_le (by norm_num)
    _ ≤ ηB + ηC := add_le_add hb' hc'

/-- Lemma 2.6.11 (`r = 2`) in net form: if `R² ≤ k η²`, the convex hull of a finite set of
`L₂(Q)`-diameter at most `R` has an `η`-net of at most `multichoose n k` points. -/
theorem exists_net_convexHull_of_sq_le (G : Finset (α → ℝ)) (hG : ∀ f ∈ G, AEMeasurable f Q)
    {R η : ℝ≥0∞} (hR : ∀ f ∈ G, ∀ g ∈ G, eLpNorm (f - g) 2 Q ≤ R) {k : ℕ} (hk : 1 ≤ k)
    (hRk : R ^ 2 ≤ k * η ^ 2) :
    ∃ N : Finset (α → ℝ), N.card ≤ Nat.multichoose G.card k ∧
      ∀ h ∈ convexHull ℝ (G : Set (α → ℝ)), ∃ c ∈ N, eLpNorm (h - c) 2 Q ≤ η := by
  obtain ⟨N, hNcard, hN⟩ := exists_net_convexHull_card_le_multichoose G hG hR k
  refine ⟨N, hNcard, fun h hh => ?_⟩
  obtain ⟨c, hc, hle⟩ := hN h hh
  refine ⟨c, hc, ?_⟩
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk)
  have hsq : eLpNorm (h - c) 2 Q ^ 2 ≤ η ^ 2 :=
    (ENNReal.mul_le_mul_iff_right hk0 (ENNReal.natCast_ne_top k)).1 (hle.trans hRk)
  by_contra hlt
  exact absurd hsq (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 hlt)))

theorem multichoose_mono_left {n n' : ℕ} (h : n ≤ n') (k : ℕ) :
    Nat.multichoose n k ≤ Nat.multichoose n' k := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  exact Nat.choose_le_choose _ (by omega)

/-- **The chain (proof of Theorem 2.6.9, p. 208, library's non-inductive form).** Let `F j` be
finite sets of a.e.-measurable functions with `#F 0 ≤ 1` and every member of `F (j+1)` within
`ρ j` of `F j`. If `(2ρ_j)² ≤ k_j η_j²`, `k_j ≥ 1`, then `conv (F J)` has a `∑_{j<J} η_j`-net of at
most `∏_{j<J} multichoose #F(j+1) k_j` points. -/
theorem exists_net_convexHull_chain (F : ℕ → Finset (α → ℝ))
    (hm : ∀ j, ∀ f ∈ F j, AEMeasurable f Q) (h0 : (F 0).card ≤ 1) (ρ : ℕ → ℝ≥0∞)
    (hnet : ∀ j, ∀ f ∈ F (j + 1), ∃ g ∈ F j, eLpNorm (f - g) 2 Q ≤ ρ j) (k : ℕ → ℕ)
    (hk : ∀ j, 1 ≤ k j) (η : ℕ → ℝ≥0∞) (hη : ∀ j, (2 * ρ j) ^ 2 ≤ k j * η j ^ 2) (J : ℕ) :
    ∃ N : Finset (α → ℝ),
      N.card ≤ ∏ j ∈ Finset.range J, Nat.multichoose (F (j + 1)).card (k j) ∧
      ∀ h ∈ convexHull ℝ (F J : Set (α → ℝ)), ∃ c ∈ N,
        eLpNorm (h - c) 2 Q ≤ ∑ j ∈ Finset.range J, η j := by
  classical
  induction J with
  | zero =>
    refine ⟨F 0, by simpa using h0, fun h hh => ⟨h, ?_, by simp⟩⟩
    have hsub : (F 0 : Set (α → ℝ)).Subsingleton := fun a ha b hb =>
      Finset.card_le_one.1 h0 a ha b hb
    exact convexHull_min subset_rfl hsub.convex hh
  | succ J ih =>
    obtain ⟨N, hNcard, hN⟩ := ih
    choose! pr hprF hpr using hnet J
    set G := (F (J + 1)).image fun f => f - pr f
    have hGm : ∀ g ∈ G, AEMeasurable g Q := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      exact (hm _ f hf).sub (hm _ _ (hprF f hf))
    have hGd : ∀ g ∈ G, ∀ g' ∈ G, eLpNorm (g - g') 2 Q ≤ 2 * ρ J := by
      intro g hg g' hg'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hg'
      calc eLpNorm ((f - pr f) - (f' - pr f')) 2 Q
          = eLpNorm ((f - pr f) + -(f' - pr f')) 2 Q := by rw [sub_eq_add_neg]
        _ ≤ eLpNorm (f - pr f) 2 Q + eLpNorm (-(f' - pr f')) 2 Q := eLpNorm_add_le (by norm_num)
        _ ≤ ρ J + ρ J := by rw [eLpNorm_neg]; exact add_le_add (hpr f hf) (hpr f' hf')
        _ = 2 * ρ J := (two_mul _).symm
    obtain ⟨M, hMcard, hM⟩ := exists_net_convexHull_of_sq_le G hGm hGd (hk J) (hη J)
    obtain ⟨N', hN'card, hN'⟩ := exists_net_of_subset_add
      (fun h hh => exists_add_of_mem_convexHull pr hprF hh) hN hM
    refine ⟨N', hN'card.trans ?_, ?_⟩
    · rw [Finset.prod_range_succ]
      exact Nat.mul_le_mul hNcard ((hMcard.trans (multichoose_mono_left
        (Finset.card_image_le) _)))
    · intro h hh
      obtain ⟨c, hc, hle⟩ := hN' h hh
      exact ⟨c, hc, by rwa [Finset.sum_range_succ]⟩

/-- A packing bound gives a net of at most that many points inside the class (p. 147). -/
theorem exists_finset_net_of_lpPackingNumber_le {r : ℝ≥0∞} {ε : ℝ≥0∞} {𝓕 : Set (α → ℝ)}
    {M : ℕ} (h : lpPackingNumber r Q ε 𝓕 ≤ M) :
    ∃ S : Finset (α → ℝ), (S : Set (α → ℝ)) ⊆ 𝓕 ∧ S.card ≤ M ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) r Q ≤ ε := by
  classical
  have hne : lpPackingNumber r Q ε 𝓕 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top M) h
  obtain ⟨S, hS, hsep, hcard⟩ := exists_separated_encard_eq_lpPackingNumber hne
  have hfin : S.Finite := Set.encard_ne_top_iff.1 (hcard ▸ hne)
  refine ⟨hfin.toFinset, by simpa using hS, ?_, fun f hf => ?_⟩
  · have : (hfin.toFinset.card : ℕ∞) ≤ M := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card, hcard]; exact h
    exact_mod_cast this
  by_contra hfar
  push Not at hfar
  have hfar' : ∀ g ∈ S, ε < eLpNorm (f - g) r Q := fun g hg =>
    hfar g (hfin.mem_toFinset.2 hg)
  have hfS : f ∉ S := fun hfS => by
    have := hfar' f hfS
    simp at this
  have hsep' : (insert f S).Pairwise (fun f g => ε < eLpNorm (f - g) r Q) := by
    refine Set.pairwise_insert.2 ⟨hsep, fun g hg _ => ⟨hfar' g hg, ?_⟩⟩
    rw [eLpNorm_sub_comm]
    exact hfar' g hg
  have hle : (insert f S).encard ≤ lpPackingNumber r Q ε 𝓕 :=
    le_iSup₂_of_le (insert f S) (insert_subset hf hS) (le_iSup_of_le hsep' le_rfl)
  rw [encard_insert_of_notMem hfS, hcard] at hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hn] at hle
  have := (Nat.cast_le (α := ℕ∞)).1 (by exact_mod_cast hle : ((n + 1 : ℕ) : ℕ∞) ≤ n)
  omega

/-! ### Two bounds for `log multichoose` -/

/-- `C(m, r) ≤ (e m / r)^r`. -/
theorem choose_le_exp_mul_div_pow {m r : ℕ} (hr : 0 < r) :
    (m.choose r : ℝ) ≤ (exp 1 * m / r) ^ r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (Nat.factorial r) := Nat.choose_le_pow_div r m
  have h2 : (r : ℝ) ^ r / (Nat.factorial r) ≤ exp r :=
    Real.pow_div_factorial_le_exp (r : ℝ) hrR.le r
  have hfac : (0 : ℝ) < (Nat.factorial r) := by exact_mod_cast Nat.factorial_pos r
  have h3 : (1 : ℝ) / (Nat.factorial r) ≤ exp r / (r : ℝ) ^ r := by
    rw [div_le_div_iff₀ hfac (by positivity)]
    rw [div_le_iff₀ hfac] at h2
    linarith
  calc (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (Nat.factorial r) := h1
    _ = (m : ℝ) ^ r * (1 / (Nat.factorial r)) := by ring
    _ ≤ (m : ℝ) ^ r * (exp r / (r : ℝ) ^ r) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (exp 1 * m / r) ^ r := by
        rw [div_pow, mul_pow, ← Real.exp_natCast_mul, mul_one]
        ring

/-- `log C(m, r) ≤ (1 + 1/δ) r^{1-δ} m^δ` for `1 ≤ r ≤ m`, `δ > 0`. -/
theorem log_choose_le {m r : ℕ} (hr : 0 < r) (hrm : r ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    log (m.choose r) ≤ (1 + 1 / δ) * ((r : ℝ) ^ (1 - δ) * (m : ℝ) ^ δ) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hmR : (r : ℝ) ≤ m := by exact_mod_cast hrm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hrR hmR
  have hpos : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos hrm
  have hkey : (r : ℝ) * ((m : ℝ) / r) ^ δ = (r : ℝ) ^ (1 - δ) * (m : ℝ) ^ δ := by
    rw [Real.div_rpow hmpos.le hrR.le, Real.rpow_sub hrR, Real.rpow_one]
    field_simp
  have hge : (r : ℝ) ≤ (r : ℝ) ^ (1 - δ) * (m : ℝ) ^ δ := by
    rw [← hkey]
    exact le_mul_of_one_le_right hrR.le
      (Real.one_le_rpow (by rw [le_div_iff₀ hrR]; linarith) hδ.le)
  calc log (m.choose r) ≤ log ((exp 1 * m / r) ^ r) :=
        Real.log_le_log hpos (choose_le_exp_mul_div_pow hr)
    _ = r * (1 + log ((m : ℝ) / r)) := by
        rw [Real.log_pow, mul_div_assoc, Real.log_mul (exp_pos 1).ne' (by positivity),
          Real.log_exp]
    _ ≤ r * (1 + ((m : ℝ) / r) ^ δ / δ) := by
        gcongr
        exact Real.log_le_rpow_div (by positivity) hδ
    _ = r + (r * ((m : ℝ) / r) ^ δ) / δ := by ring
    _ = r + ((r : ℝ) ^ (1 - δ) * (m : ℝ) ^ δ) / δ := by rw [hkey]
    _ ≤ (1 + 1 / δ) * ((r : ℝ) ^ (1 - δ) * (m : ℝ) ^ δ) := by
        rw [add_mul, one_mul, one_div_mul_eq_div]
        linarith

theorem multichoose_pos {n k : ℕ} (hn : 0 < n) : 0 < Nat.multichoose n k := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- **Coarse-level bound** (library's replacement for the volumetric bound):
`log multichoose n k ≤ (1 + 1/δ) n^{1-δ} (n+k)^δ`. -/
theorem log_multichoose_le_left {n k : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    log (Nat.multichoose n k) ≤ (1 + 1 / δ) * ((n : ℝ) ^ (1 - δ) * ((n + k : ℕ) : ℝ) ^ δ) := by
  have h1 : Nat.multichoose n k ≤ (n + k).choose n := by
    rw [Nat.multichoose_eq, Nat.choose_symm_add]
    exact Nat.choose_le_choose _ (by omega)
  calc log (Nat.multichoose n k) ≤ log ((n + k).choose n) :=
        Real.log_le_log (by exact_mod_cast multichoose_pos hn) (by exact_mod_cast h1)
    _ ≤ _ := log_choose_le hn (by omega) hδ

/-- **Fine-level bound** (the book's): `log multichoose n k ≤ (1 + 1/δ) k^{1-δ} (n+k)^δ`. -/
theorem log_multichoose_le_right {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    :
    log (Nat.multichoose n k) ≤ (1 + 1 / δ) * ((k : ℝ) ^ (1 - δ) * ((n + k : ℕ) : ℝ) ^ δ) := by
  have h1 : Nat.multichoose n k ≤ (n + k).choose k := by
    rw [Nat.multichoose_eq]
    exact Nat.choose_le_choose _ (by omega)
  calc log (Nat.multichoose n k) ≤ log ((n + k).choose k) :=
        Real.log_le_log (by exact_mod_cast multichoose_pos hn) (by exact_mod_cast h1)
    _ ≤ _ := log_choose_le hk (by omega) hδ

/-! ### Level estimates -/

theorem two_rpow_sq (a : ℝ) : ((2 : ℝ) ^ a) ^ 2 = 2 ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

theorem two_rpow_natCast (j : ℕ) : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j : ℝ) := by
  rw [Real.rpow_natCast]
  push_cast
  ring

theorem rpow_le_self_of_one_le {b c : ℝ} (hb : 1 ≤ b) (hc : c ≤ 1) : b ^ c ≤ b := by
  simpa using Real.rpow_le_rpow_of_exponent_le hb hc

/-- `(2^{-c})^s = 2^{-cs}`. -/
theorem two_rpow_neg_pow (c : ℝ) (s : ℕ) : ((2 : ℝ) ^ (-c)) ^ s = 2 ^ (-(c * s)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- A coarse level: `N = 2^a` points, `k ≤ 8 · 2^E`, `2^a ≤ 2 · 2^E`. -/
theorem log_multichoose_le_coarse {N k : ℕ} (hN : 0 < N) {δ a E : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hNa : (N : ℝ) = 2 ^ a) (hk : (k : ℝ) ≤ 8 * 2 ^ E)
    (haE : (2 : ℝ) ^ a ≤ 2 * 2 ^ E) :
    log (Nat.multichoose N k) ≤ (1 + 1 / δ) * (10 * 2 ^ (a * (1 - δ) + E * δ)) := by
  refine (log_multichoose_le_left hN hδ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hNk : ((N + k : ℕ) : ℝ) ≤ 10 * 2 ^ E := by push_cast; linarith
  have h2E : (0 : ℝ) < 2 ^ E := by positivity
  calc (N : ℝ) ^ (1 - δ) * ((N + k : ℕ) : ℝ) ^ δ ≤ (N : ℝ) ^ (1 - δ) * (10 * 2 ^ E) ^ δ := by
        gcongr
    _ = 2 ^ (a * (1 - δ)) * (10 ^ δ * 2 ^ (E * δ)) := by
        rw [hNa, ← Real.rpow_mul (by norm_num), Real.mul_rpow (by norm_num) h2E.le,
          ← Real.rpow_mul (by norm_num)]
    _ ≤ 2 ^ (a * (1 - δ)) * (10 * 2 ^ (E * δ)) := by
        gcongr
        exact rpow_le_self_of_one_le (by norm_num) hδ1
    _ = 10 * 2 ^ (a * (1 - δ) + E * δ) := by rw [Real.rpow_add two_pos]; ring

/-- A fine level: `N = 2^a` points, `1 ≤ k ≤ 8 · 2^E`, `8 · 2^E ≤ 2 · 2^a`. -/
theorem log_multichoose_le_fine {N k : ℕ} (hN : 0 < N) (hk0 : 0 < k) {δ a E : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hNa : (N : ℝ) = 2 ^ a) (hk : (k : ℝ) ≤ 8 * 2 ^ E)
    (hEa : 8 * (2 : ℝ) ^ E ≤ 2 * 2 ^ a) :
    log (Nat.multichoose N k) ≤ (1 + 1 / δ) * (24 * 2 ^ (E * (1 - δ) + a * δ)) := by
  refine (log_multichoose_le_right hN hk0 hδ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hNk : ((N + k : ℕ) : ℝ) ≤ 3 * 2 ^ a := by push_cast; linarith
  have h2E : (0 : ℝ) < 2 ^ E := by positivity
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have h1δ : 0 ≤ 1 - δ := by linarith
  calc (k : ℝ) ^ (1 - δ) * ((N + k : ℕ) : ℝ) ^ δ ≤ (8 * 2 ^ E) ^ (1 - δ) * (3 * 2 ^ a) ^ δ := by
        gcongr
    _ = (8 ^ (1 - δ) * 2 ^ (E * (1 - δ))) * (3 ^ δ * 2 ^ (a * δ)) := by
        rw [Real.mul_rpow (by norm_num) h2E.le, Real.mul_rpow (by norm_num) h2a.le,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    _ ≤ (8 * 2 ^ (E * (1 - δ))) * (3 * 2 ^ (a * δ)) := by
        gcongr
        · exact rpow_le_self_of_one_le (by norm_num) (by linarith)
        · exact rpow_le_self_of_one_le (by norm_num) hδ1
    _ = 24 * 2 ^ (E * (1 - δ) + a * δ) := by rw [Real.rpow_add two_pos]; ring

theorem sum_range_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne m]
  have h : 0 < 1 - q := by linarith
  calc (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
        rw [← neg_sub, ← neg_sub 1 q, neg_div_neg_eq]
    _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) h.le

/-- Sums over the levels `j < J` split at `n`: `∑_{j ≤ n} q^{n-j} + ∑_{n < j} r^{j-n}`. -/
theorem sum_range_split_le (c : ℕ → ℝ) {n J : ℕ} {A B q r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : ∀ j < J, j ≤ n → c j ≤ A * q ^ (n - j)) (hc' : ∀ j < J, n < j → c j ≤ B * r ^ (j - n)) :
    ∑ j ∈ Finset.range J, c j ≤ A / (1 - q) + B / (1 - r) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j => j ≤ n)]
  refine add_le_add ?_ ?_
  · calc ∑ j ∈ (Finset.range J).filter (fun j => j ≤ n), c j
        ≤ ∑ j ∈ (Finset.range J).filter (fun j => j ≤ n), A * q ^ (n - j) :=
          Finset.sum_le_sum fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact hc j hj.1 hj.2
      _ ≤ ∑ j ∈ Finset.range (n + 1), A * q ^ (n - j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => by positivity
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          omega
      _ = A * ∑ s ∈ Finset.range (n + 1), q ^ s := by
          rw [← Finset.mul_sum, ← Finset.sum_range_reflect]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_range] at hj
          congr 1
          omega
      _ ≤ A * (1 / (1 - q)) := mul_le_mul_of_nonneg_left (sum_range_pow_le hq0 hq1 _) hA
      _ = A / (1 - q) := by ring
  · have hset : (Finset.range J).filter (fun j => ¬ j ≤ n) = Finset.Ico (n + 1) J := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hset]
    calc ∑ j ∈ Finset.Ico (n + 1) J, c j ≤ ∑ j ∈ Finset.Ico (n + 1) J, B * r ^ (j - n) :=
          Finset.sum_le_sum fun j hj => by
            simp only [Finset.mem_Ico] at hj
            exact hc' j hj.2 (by omega)
      _ = B * ∑ i ∈ Finset.range (J - (n + 1)), r ^ (i + 1) := by
          rw [Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          omega
      _ ≤ B * ∑ i ∈ Finset.range (J - (n + 1)), r ^ i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ i)) hB
      _ ≤ B * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (sum_range_pow_le hr0 hr1 _) hB
      _ = B / (1 - r) := by ring

/-! ### The constants (library's) -/

/-- The book's exponent `W = 1/2 + 1/V` (`r₀ = 2`), p. 208. -/
noncomputable def hullW (V : ℝ) : ℝ := 1 / 2 + 1 / V

/-- Ratio of the geometric budgets `2^{-1/(2V)}` (library's). -/
noncomputable def hullQ (V : ℝ) : ℝ := (2 : ℝ) ^ (-(1 / (2 * V)))

/-- Exponent `δ` at the coarse levels (library's). -/
noncomputable def hullDelta₁ (V : ℝ) : ℝ := V / (2 * (V + 3))

/-- Exponent `δ` at the fine levels (library's). -/
noncomputable def hullDelta₂ (V : ℝ) : ℝ := 1 / (2 * (V + 1))

/-- Scale constant of `convexHull_lpPackingNumber_dyadic` (library's). -/
noncomputable def hullScale (V : ℝ) : ℝ := 2 * ((2 : ℝ) ^ (1 / V) + 2 / (1 - hullQ V))

/-- Entropy constant of `convexHull_lpPackingNumber_dyadic` (library's). -/
noncomputable def hullCost (V : ℝ) : ℝ :=
  20 * (1 + 1 / hullDelta₁ V) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) +
    48 * (1 + 1 / hullDelta₂ V) / (1 - hullQ V)

theorem hullQ_lt_one {V : ℝ} (hV : 0 < V) : hullQ V < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by have : 0 < 1 / (2 * V) := by positivity
                                                      linarith)

theorem hullQ_pos (V : ℝ) : 0 < hullQ V := by unfold hullQ; positivity

theorem hullCost_nonneg {V : ℝ} (hV : 0 < V) : 0 ≤ hullCost V := by
  have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 := hullQ_lt_one hV
  unfold hullCost hullDelta₁ hullDelta₂
  have : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  have : 0 < 1 - hullQ V := by linarith
  positivity

/-! ### Theorem 2.6.9 for `r = 2`, dyadic form -/

/-- **Theorem 2.6.9, `r = 2`, dyadic form (library's general form).** Let `𝓕` be a class of
a.e.-measurable functions that has, for every `j`, an `R 2^{-j/V}`-net of at most `2^j` members of
`𝓕` in `L₂(Q)` (`Q` any measure; this is the book's "`𝓕` can be covered by `n` balls of radius
`L n^{-1/V}`", p. 208, at `n = 2^j`). Then for every `n` there is `M` with
`D(hullScale V · R · 2^{-nW}, conv 𝓕, L₂(Q)) ≤ M` and `log M ≤ hullCost V · 2^n`,
`W = 1/2 + 1/V`. Since `2^{-nW} = (2^n)^{-W}` this is `log D(ε) ≲ ε^{-1/W} = ε^{-2V/(V+2)}`. -/
theorem convexHull_lpPackingNumber_dyadic {𝓕 : Set (α → ℝ)} (hm : ∀ f ∈ 𝓕, AEMeasurable f Q)
    {V R : ℝ} (hV : 0 < V) (hR : 0 ≤ R)
    (hnet : ∀ j : ℕ, ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧ F.card ≤ 2 ^ j ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ) / V)))
    (n : ℕ) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (hullScale V * R * 2 ^ (-(n : ℝ) * hullW V)))
      (convexHull ℝ 𝓕) ≤ M ∧ log M ≤ hullCost V * 2 ^ n := by
  classical
  choose F hF𝓕 hFcard hFnet using hnet
  set W := hullW V with hW
  set q := hullQ V with hq
  set J := n + ⌊(n : ℝ) * V / 2⌋₊ with hJ
  let m : ℕ → ℕ := fun j => (n - j) + (j - n)
  let ρ : ℕ → ℝ := fun j => R * 2 ^ (-(j : ℝ) / V)
  let e : ℝ := 2 ^ (-(n : ℝ) * W)
  let η : ℕ → ℝ := fun j => R * e * 2 ^ (-(m j : ℝ) / (2 * V))
  let E : ℕ → ℝ := fun j => -2 * j / V + 2 * n * W + m j / V
  let k : ℕ → ℕ := fun j => ⌈4 * (2 : ℝ) ^ E j⌉₊
  have he : 0 < e := by simp only [e]; positivity
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by simp only [ρ]; positivity
  have hη0 : ∀ j, 0 ≤ η j := fun j => by simp only [η]; positivity
  have hk1 : ∀ j, 1 ≤ k j := fun j => Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  -- the identity `(2ρ)² = 4·2^E·η²`
  have hid : ∀ j, (2 * ρ j) ^ 2 = 4 * (2 : ℝ) ^ E j * η j ^ 2 := by
    intro j
    simp only [ρ, η, e, E]
    have h1 : (2 : ℝ) ^ (-2 * (j : ℝ) / V + 2 * n * W + (m j : ℝ) / V) *
        ((2 : ℝ) ^ (-(n : ℝ) * W) * 2 ^ (-(m j : ℝ) / (2 * V))) ^ 2 =
        ((2 : ℝ) ^ (-(j : ℝ) / V)) ^ 2 := by
      rw [← Real.rpow_add two_pos, two_rpow_sq, two_rpow_sq, ← Real.rpow_add two_pos]
      congr 1
      ring
    calc (2 * (R * 2 ^ (-(j : ℝ) / V))) ^ 2 = 4 * R ^ 2 * ((2 : ℝ) ^ (-(j : ℝ) / V)) ^ 2 := by
          ring
      _ = _ := by rw [← h1]; ring
  have hη : ∀ j, (2 * ENNReal.ofReal (ρ j)) ^ 2 ≤ k j * ENNReal.ofReal (η j) ^ 2 := by
    intro j
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (ρ j) = ENNReal.ofReal (2 * ρ j) by
        rw [ENNReal.ofReal_mul (p := 2) (q := ρ j) (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_pow (show 0 ≤ 2 * ρ j by linarith [hρ0 j]), ← ENNReal.ofReal_pow (hη0 j),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (k j))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hid j]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)
  obtain ⟨N, hNcard, hN⟩ := exists_net_convexHull_chain F
    (fun j f hf => hm f (hF𝓕 j hf)) (by simpa using hFcard 0)
    (fun j => ENNReal.ofReal (ρ j)) (fun j f hf => hFnet j f (hF𝓕 (j + 1) hf)) k hk1
    (fun j => ENNReal.ofReal (η j)) hη J
  -- the net for `conv 𝓕`
  have hnetF : ∀ h ∈ convexHull ℝ 𝓕, ∃ c ∈ N,
      eLpNorm (h - c) 2 Q ≤ ENNReal.ofReal (ρ J) + ∑ j ∈ Finset.range J, ENNReal.ofReal (η j) := by
    intro h hh
    obtain ⟨h', hh', hle⟩ := exists_mem_convexHull_eLpNorm_sub_le (by norm_num) (hFnet J) h hh
    obtain ⟨c, hc, hle'⟩ := hN h' hh'
    refine ⟨c, hc, ?_⟩
    calc eLpNorm (h - c) 2 Q = eLpNorm ((h - h') + (h' - c)) 2 Q := by congr 1; abel
      _ ≤ eLpNorm (h - h') 2 Q + eLpNorm (h' - c) 2 Q := eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add hle hle'
  set M : ℕ := ∏ j ∈ Finset.range J, Nat.multichoose (2 ^ (j + 1)) (k j) with hM
  have hNM : N.card ≤ M := hNcard.trans (Finset.prod_le_prod fun j _ =>
    multichoose_mono_left (hFcard (j + 1)) _)
  refine ⟨M, ?_, ?_⟩
  · -- the scale
    refine (lpPackingNumber_anti ?_).trans
      ((lpPackingNumber_two_mul_le_card (by norm_num) hnetF).trans (by exact_mod_cast hNM))
    have hJV : -(J : ℝ) / V ≤ 1 / V + -(n : ℝ) * W := by
      have hfl : (n : ℝ) * V / 2 < ⌊(n : ℝ) * V / 2⌋₊ + 1 := Nat.lt_floor_add_one _
      have hJr : (J : ℝ) = n + ⌊(n : ℝ) * V / 2⌋₊ := by rw [hJ]; push_cast; ring
      rw [hW, hullW]
      have hid' : -(J : ℝ) / V - (1 / V + -(n : ℝ) * (1 / 2 + 1 / V)) =
          (-(J : ℝ) - 1 + n * V / 2 + n) / V := by
        field_simp; ring
      have hnum : -(J : ℝ) - 1 + n * V / 2 + n ≤ 0 := by rw [hJr]; linarith
      have := div_nonpos_of_nonpos_of_nonneg hnum hV.le
      linarith
    have hρJ : ρ J ≤ R * 2 ^ (1 / V) * e := by
      simp only [ρ, e]
      rw [mul_assoc, ← Real.rpow_add two_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hJV) hR
    have hηsum : ∑ j ∈ Finset.range J, η j ≤ R * e * (2 / (1 - q)) := by
      have hqm : ∀ j, (2 : ℝ) ^ (-(m j : ℝ) / (2 * V)) = q ^ m j := fun j => by
        rw [hq, hullQ, two_rpow_neg_pow]; congr 1; ring
      have hsplit := sum_range_split_le (fun j => q ^ m j) (n := n) (J := J) (A := 1) (B := 1)
        (q := q) (r := q) zero_le_one zero_le_one (hullQ_pos V).le (hullQ_lt_one hV)
        (hullQ_pos V).le (hullQ_lt_one hV)
        (fun j _ hj => by simp only [m]; rw [Nat.sub_eq_zero_of_le hj, add_zero, one_mul])
        (fun j _ hj => by simp only [m]; rw [Nat.sub_eq_zero_of_le hj.le, zero_add, one_mul])
      calc ∑ j ∈ Finset.range J, η j = R * e * ∑ j ∈ Finset.range J, q ^ m j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by simp only [η]; rw [hqm]
        _ ≤ R * e * (1 / (1 - q) + 1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left hsplit (mul_nonneg hR he.le)
        _ = R * e * (2 / (1 - q)) := by ring
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hη0 j, ← ENNReal.ofReal_add (hρ0 J)
      (Finset.sum_nonneg fun j _ => hη0 j), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hullScale]
    rw [← hq]
    have : 2 * (ρ J + ∑ j ∈ Finset.range J, η j) ≤
        2 * (R * 2 ^ (1 / V) * e + R * e * (2 / (1 - q))) := by linarith
    refine this.trans (le_of_eq ?_)
    simp only [e]
    ring
  · -- the entropy
    have hpos : ∀ j, 0 < Nat.multichoose (2 ^ (j + 1)) (k j) := fun j =>
      multichoose_pos (by positivity)
    rw [hM, Nat.cast_prod, Real.log_prod fun j _ => by exact_mod_cast (hpos j).ne']
    have hq1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hδ₁ : 0 < hullDelta₁ V := by unfold hullDelta₁; positivity
    have hδ₁1 : hullDelta₁ V ≤ 1 := by
      unfold hullDelta₁; rw [div_le_one (by positivity)]; linarith
    have hδ₂ : 0 < hullDelta₂ V := by unfold hullDelta₂; positivity
    have hδ₂1 : hullDelta₂ V ≤ 1 := by
      unfold hullDelta₂; rw [div_le_one (by positivity)]; linarith
    -- `k ≤ 8 · 2^E` when `E ≥ 0`
    have hkE : ∀ j, 0 ≤ E j → (k j : ℝ) ≤ 8 * 2 ^ E j := by
      intro j hE
      have h1 : (1 : ℝ) ≤ 2 ^ E j := Real.one_le_rpow (by norm_num) hE
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * 2 ^ E j by positivity)
      simp only [k]
      linarith
    have hNa : ∀ j : ℕ, ((2 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((j : ℝ) + 1) := fun j => by
      rw [two_rpow_natCast]; push_cast; ring_nf
    have hcoarse : ∀ j < J, j ≤ n → log (Nat.multichoose (2 ^ (j + 1)) (k j)) ≤
        20 * (1 + 1 / hullDelta₁ V) * 2 ^ n * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n - j) := by
      intro j _ hj
      set s : ℝ := ((n - j : ℕ) : ℝ) with hs
      have hjs : (j : ℝ) = n - s := by rw [hs, Nat.cast_sub hj]; ring
      have hEj : E j = n + 3 * s / V := by
        simp only [E, m]
        rw [Nat.sub_eq_zero_of_le hj, add_zero, ← hs, hjs, hW, hullW]
        field_simp
        ring
      have hs0 : 0 ≤ s := by positivity
      have hE0 : 0 ≤ E j := by rw [hEj]; positivity
      have hb := log_multichoose_le_coarse (N := 2 ^ (j + 1)) (k := k j) (by positivity) hδ₁ hδ₁1
        (hNa j) (hkE j hE0) (by
          rw [show (2 : ℝ) * 2 ^ E j = 2 ^ (E j + 1) by
            rw [Real.rpow_add_one two_ne_zero (E j)]; ring]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [hEj, hjs]
          have : 0 ≤ 3 * s / V := by positivity
          linarith)
      refine hb.trans ?_
      have hexp : ((j : ℝ) + 1) * (1 - hullDelta₁ V) + E j * hullDelta₁ V ≤ n + 1 - s / 2 := by
        have hd : hullDelta₁ V * (1 + 3 / V) = 1 / 2 := by
          unfold hullDelta₁; field_simp
        have : ((j : ℝ) + 1) * (1 - hullDelta₁ V) + E j * hullDelta₁ V =
            n + 1 - hullDelta₁ V - s / 2 := by
          rw [hEj, hjs]
          linear_combination s * hd
        rw [this]
        linarith
      have h2 : (2 : ℝ) ^ (((j : ℝ) + 1) * (1 - hullDelta₁ V) + E j * hullDelta₁ V) ≤
          2 * 2 ^ n * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n - j) := by
        have e2 : (2 : ℝ) * 2 ^ n = 2 ^ ((n : ℝ) + 1) := by
          rw [Real.rpow_add_one two_ne_zero (n : ℝ), Real.rpow_natCast]; ring
        rw [two_rpow_neg_pow, ← hs, e2, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith
      calc (1 + 1 / hullDelta₁ V) * (10 * 2 ^ (((j : ℝ) + 1) * (1 - hullDelta₁ V) +
            E j * hullDelta₁ V))
          ≤ (1 + 1 / hullDelta₁ V) * (10 * (2 * 2 ^ n * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (n - j))) := by
            gcongr
        _ = _ := by ring
    have hfine : ∀ j < J, n < j → log (Nat.multichoose (2 ^ (j + 1)) (k j)) ≤
        48 * (1 + 1 / hullDelta₂ V) * 2 ^ n * q ^ (j - n) := by
      intro j hjJ hj
      set t : ℝ := ((j - n : ℕ) : ℝ) with ht
      have hjt : (j : ℝ) = n + t := by rw [ht, Nat.cast_sub hj.le]; ring
      have htV : t ≤ n * V / 2 := by
        have : j - n < ⌊(n : ℝ) * V / 2⌋₊ := by omega
        have h' : ((j - n : ℕ) : ℝ) < ⌊(n : ℝ) * V / 2⌋₊ := by exact_mod_cast this
        have := Nat.floor_le (show (0 : ℝ) ≤ n * V / 2 by positivity)
        rw [ht]; linarith
      have ht1 : 1 ≤ t := by rw [ht]; exact_mod_cast (show 1 ≤ j - n by omega)
      have hEj : E j = n - t / V := by
        simp only [E, m]
        rw [Nat.sub_eq_zero_of_le hj.le, zero_add, ← ht, hjt, hW, hullW]
        field_simp
        ring
      have hnV : 0 ≤ (n : ℝ) * V := by positivity
      have htV' : t / V ≤ n := by rw [div_le_iff₀ hV]; linarith
      have hE0 : 0 ≤ E j := by rw [hEj]; linarith
      have hEn : E j ≤ n := by
        rw [hEj]; have := div_nonneg (by linarith : (0 : ℝ) ≤ t) hV.le; linarith
      have hb := log_multichoose_le_fine (N := 2 ^ (j + 1)) (k := k j) (by positivity)
        (hk1 j) hδ₂ hδ₂1 (hNa j) (hkE j hE0) (by
          have h1 : (2 : ℝ) ^ E j ≤ 2 ^ (n : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hEn
          have h2 : (2 : ℝ) ^ ((n : ℝ) + 2) ≤ 2 ^ ((j : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hjt]; linarith)
          rw [Real.rpow_add two_pos, Real.rpow_two] at h2
          linarith)
      refine hb.trans ?_
      have hexp : E j * (1 - hullDelta₂ V) + ((j : ℝ) + 1) * hullDelta₂ V ≤
          n + 1 - t / (2 * V) := by
        have hd : hullDelta₂ V * (1 + V) = 1 / 2 := by
          unfold hullDelta₂; field_simp; ring
        have : E j * (1 - hullDelta₂ V) + ((j : ℝ) + 1) * hullDelta₂ V =
            n + hullDelta₂ V - t / (2 * V) := by
          have hVinv : V * V⁻¹ = 1 := mul_inv_cancel₀ hV.ne'
          rw [hEj, hjt]
          linear_combination (t / V) * hd - (t * hullDelta₂ V) * hVinv
        rw [this]
        linarith
      have h2 : (2 : ℝ) ^ (E j * (1 - hullDelta₂ V) + ((j : ℝ) + 1) * hullDelta₂ V) ≤
          2 * 2 ^ n * q ^ (j - n) := by
        have e2 : (2 : ℝ) * 2 ^ n = 2 ^ ((n : ℝ) + 1) := by
          rw [Real.rpow_add_one two_ne_zero (n : ℝ), Real.rpow_natCast]; ring
        rw [hq, hullQ, two_rpow_neg_pow, ← ht, e2, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : -(1 / (2 * V) * t) = -(t / (2 * V)) := by ring
        linarith
      calc (1 + 1 / hullDelta₂ V) * (24 * 2 ^ (E j * (1 - hullDelta₂ V) +
            ((j : ℝ) + 1) * hullDelta₂ V))
          ≤ (1 + 1 / hullDelta₂ V) * (24 * (2 * 2 ^ n * q ^ (j - n))) := by gcongr
        _ = _ := by ring
    have hsplit := sum_range_split_le
      (fun j => log (Nat.multichoose (2 ^ (j + 1)) (k j))) (n := n) (J := J)
      (A := 20 * (1 + 1 / hullDelta₁ V) * 2 ^ n) (B := 48 * (1 + 1 / hullDelta₂ V) * 2 ^ n)
      (q := (2 : ℝ) ^ (-(1 / 2 : ℝ))) (r := q) (by positivity) (by positivity) (by positivity) hq1
      (hullQ_pos V).le (hullQ_lt_one hV) hcoarse hfine
    refine hsplit.trans (le_of_eq ?_)
    simp only [hullCost]
    rw [← hq]
    ring

/-! ### Theorem 2.6.9 for `r = 2`: the `ε` form and the book's form -/

/-- The entropy constant `K(V)` of `convexHull_lpPackingNumber_le` (library's). -/
noncomputable def hullEntropyConst (V : ℝ) : ℝ :=
  2 * hullCost V * hullScale V ^ (2 * V / (V + 2))

theorem one_lt_hullScale {V : ℝ} (hV : 0 < V) : 1 < hullScale V := by
  unfold hullScale
  have h1 : 1 ≤ (2 : ℝ) ^ (1 / V) := Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : 0 < 2 / (1 - hullQ V) := div_pos two_pos (by linarith [hullQ_lt_one hV])
  linarith

/-- **Theorem 2.6.9, `r = 2` (library's general form).** Under the net hypothesis of
`convexHull_lpPackingNumber_dyadic` (nets of `2^j` members of `𝓕` at radius `R 2^{-j/V}`), for
`0 < ε ≤ 1`, `log D(εR, conv 𝓕, L₂(Q)) ≤ K(V) (1/ε)^{2V/(V+2)}` with
`K(V) = hullEntropyConst V`. The exponent `2V/(V+2) = 1/W` is the book's for `r = 2`. -/
theorem convexHull_lpPackingNumber_le {𝓕 : Set (α → ℝ)} (hm : ∀ f ∈ 𝓕, AEMeasurable f Q)
    {V R : ℝ} (hV : 0 < V) (hR : 0 ≤ R)
    (hnet : ∀ j : ℕ, ∃ F : Finset (α → ℝ), (F : Set (α → ℝ)) ⊆ 𝓕 ∧ F.card ≤ 2 ^ j ∧
      ∀ f ∈ 𝓕, ∃ g ∈ F, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ) / V)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * R)) (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ hullEntropyConst V * (1 / ε) ^ (2 * V / (V + 2)) := by
  set S := hullScale V with hSdef
  have hS : 1 < S := one_lt_hullScale hV
  set W := hullW V with hWdef
  have hW : 0 < W := by rw [hWdef, hullW]; positivity
  have hW' : 1 / W = 2 * V / (V + 2) := by rw [hWdef, hullW]; field_simp
  have hy : 1 < S / ε := by rw [lt_div_iff₀ hε]; linarith
  have hy0 : 0 < S / ε := by linarith
  set n := ⌈Real.logb 2 (S / ε) / W⌉₊ with hn
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_dyadic hm hV hR hnet n
  refine ⟨M, (lpPackingNumber_anti ?_).trans hM, hlog.trans ?_⟩
  · apply ENNReal.ofReal_le_ofReal
    have h1 : Real.logb 2 (S / ε) ≤ n * W := by
      have := Nat.le_ceil (Real.logb 2 (S / ε) / W)
      rwa [← hn, div_le_iff₀ hW] at this
    have h2 : S / ε ≤ 2 ^ ((n : ℝ) * W) := by
      calc S / ε = 2 ^ (Real.logb 2 (S / ε)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hy0).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have h2' : S ≤ 2 ^ ((n : ℝ) * W) * ε := by rwa [div_le_iff₀ hε] at h2
    have h3 : S * 2 ^ (-(n : ℝ) * W) ≤ ε := by
      have hpos : (0 : ℝ) < 2 ^ ((n : ℝ) * W) := by positivity
      rw [neg_mul, Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith
    calc S * R * 2 ^ (-(n : ℝ) * W) = (S * 2 ^ (-(n : ℝ) * W)) * R := by ring
      _ ≤ ε * R := mul_le_mul_of_nonneg_right h3 hR
  · have h1 : (n : ℝ) < Real.logb 2 (S / ε) / W + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.logb_nonneg (by norm_num) hy.le) hW.le)
    have h2 : (2 : ℝ) ^ n ≤ 2 * (S / ε) ^ (1 / W) := by
      calc (2 : ℝ) ^ n = 2 ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
        _ ≤ 2 ^ (Real.logb 2 (S / ε) / W + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
        _ = 2 * (S / ε) ^ (1 / W) := by
            rw [Real.rpow_add_one two_ne_zero, div_eq_mul_one_div (Real.logb 2 (S / ε)) W,
              Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy0]
            ring
    have h3 : (S / ε) ^ (1 / W) = S ^ (1 / W) * (1 / ε) ^ (1 / W) := by
      rw [div_eq_mul_one_div S ε, Real.mul_rpow (by positivity) (by positivity)]
    calc hullCost V * 2 ^ n ≤ hullCost V * (2 * (S / ε) ^ (1 / W)) :=
          mul_le_mul_of_nonneg_left h2 (hullCost_nonneg hV)
      _ = hullEntropyConst V * (1 / ε) ^ (2 * V / (V + 2)) := by
          rw [h3, hW', hullEntropyConst, ← hSdef]
          ring

/-- **Theorem 2.6.9, `r = 2`, in the book's form (p. 207).** Let `𝓕` be a class of
a.e.-measurable functions with envelope `F ∈ L₂(Q)` (`|f| ≤ F`), and suppose that for
`0 < ε < 1` the packing number `D(ε‖F‖_{Q,2}, 𝓕, L₂(Q))` is at most `C (1/ε)^V` (stated as: at most
every natural number `≥ C ε^{-V}`), `C ≥ 1`, `V > 0`. Then for `0 < ε ≤ 1`,
`log D(ε‖F‖_{Q,2}, conv 𝓕, L₂(Q)) ≤ K (1/ε)^{2V/(V+2)}` with
`K = hullEntropyConst V · (2 C^{1/V})^{2V/(V+2)}` (library's constant). `Q` is any measure.

The book states hypothesis and conclusion for covering numbers. Since packing is at strict
separation, `D(ε) ≤ N(ε/2)`, so the book's covering hypothesis with constant `C` gives the
library's packing hypothesis with constant `2^V C`; the conclusion for packing numbers is the
stronger one. `C ≥ 1` is no loss of generality: the hypothesis is monotone in `C`, and for
nonempty `𝓕` it forces `N ≥ 1` for every `ε < 1`, so letting `ε → 1` gives `C ≥ 1` anyway (with
the "every natural `N ≥ C ε^{-V}`" encoding, `C < 1` is not vacuous).

For VC-subgraph classes, `hpack` is supplied by `exists_lpPackingNumber_le_of_vcSubgraph`
(`Entropy/VCFunctions.lean`, Theorem 2.6.7) with `r = 2`, for a probability measure `Q`, measurable
`F ≥ 0` with `∫ F² dQ > 0`, and exponent `2(V' + δ)` in place of `V`: its normalization
`(∫ F² dQ)^{1/2}` equals `‖F‖_{Q,2}`; the case `‖F‖_{Q,2} = 0` is trivial. This corollary
(Corollary 2.6.12 before the passage to VC-hulls) is not stated separately; Corollary 2.6.12 itself
is `lpPackingNumber_le_of_tendsto_sconv` (`VC/HullsEntropy.lean`; with the corrected exponent
`2V/(V+1)`). -/
theorem convexHull_lpPackingNumber_le_of_envelope {𝓕 : Set (α → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEMeasurable f Q) {F : α → ℝ} (hF : MemLp F 2 Q)
    (henv : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {C V : ℝ} (hC : 1 ≤ C) (hV : 0 < V)
    (hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, C * ε ^ (-V) ≤ N →
      lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) 𝓕 ≤ N)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ M : ℕ, lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal))
        (convexHull ℝ 𝓕) ≤ M ∧
      log M ≤ hullEntropyConst V * (2 * C ^ (1 / V)) ^ (2 * V / (V + 2)) *
        (1 / ε) ^ (2 * V / (V + 2)) := by
  classical
  set L := (eLpNorm F 2 Q).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLeq : eLpNorm F 2 Q = ENNReal.ofReal L := (ENNReal.ofReal_toReal hF.eLpNorm_ne_top).symm
  have hC0 : 0 < C := by linarith
  set c := C ^ (1 / V) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow hC (by positivity)
  set R := 2 * L * c with hR
  have hR0 : 0 ≤ R := by positivity
  -- the nets
  have hnet : ∀ j : ℕ, ∃ G : Finset (α → ℝ), (G : Set (α → ℝ)) ⊆ 𝓕 ∧ G.card ≤ 2 ^ j ∧
      ∀ f ∈ 𝓕, ∃ g ∈ G, eLpNorm (f - g) 2 Q ≤ ENNReal.ofReal (R * 2 ^ (-(j : ℝ) / V)) := by
    intro j
    set εj := c * 2 ^ (-(j : ℝ) / V) with hεj
    have hεj0 : 0 < εj := by positivity
    have hRj : R * 2 ^ (-(j : ℝ) / V) = 2 * L * εj := by rw [hR, hεj]; ring
    rw [hRj]
    by_cases hlt : εj < 1
    · have hCε : C * εj ^ (-V) ≤ ((2 ^ j : ℕ) : ℝ) := by
        have : C * εj ^ (-V) = 2 ^ j := by
          rw [hεj, Real.mul_rpow (by positivity) (by positivity), hc,
            ← Real.rpow_mul hC0.le, ← Real.rpow_mul (by norm_num)]
          have e1 : 1 / V * -V = -1 := by field_simp
          have e2 : -(j : ℝ) / V * -V = j := by field_simp
          rw [e1, e2, Real.rpow_neg_one, Real.rpow_natCast]
          field_simp
        rw [this]; push_cast; rfl
      obtain ⟨S, hS𝓕, hScard, hSnet⟩ :=
        exists_finset_net_of_lpPackingNumber_le (hpack εj hεj0 hlt _ hCε)
      refine ⟨S, hS𝓕, hScard, fun f hf => ?_⟩
      obtain ⟨g, hg, hle⟩ := hSnet f hf
      refine ⟨g, hg, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      nlinarith
    · rcases 𝓕.eq_empty_or_nonempty with h𝓕 | ⟨f₀, hf₀⟩
      · exact ⟨∅, by simp, by simp, fun f hf => by simp [h𝓕] at hf⟩
      refine ⟨{f₀}, by simpa using hf₀, by simp [Nat.one_le_two_pow], fun f hf => ⟨f₀, by simp, ?_⟩⟩
      have hb : ∀ g ∈ 𝓕, eLpNorm g 2 Q ≤ ENNReal.ofReal L := fun g hg => by
        rw [← hLeq]
        exact eLpNorm_mono_real (hm g hg).aestronglyMeasurable fun x => by
          rw [Real.norm_eq_abs]; exact henv g hg x
      calc eLpNorm (f - f₀) 2 Q = eLpNorm (f + -f₀) 2 Q := by rw [sub_eq_add_neg]
        _ ≤ eLpNorm f 2 Q + eLpNorm (-f₀) 2 Q := eLpNorm_add_le (by norm_num)
        _ ≤ ENNReal.ofReal L + ENNReal.ofReal L := by
            rw [eLpNorm_neg]; exact add_le_add (hb f hf) (hb f₀ hf₀)
        _ = ENNReal.ofReal (2 * L) := by rw [← ENNReal.ofReal_add hL0 hL0]; ring_nf
        _ ≤ ENNReal.ofReal (2 * L * εj) := by
            refine ENNReal.ofReal_le_ofReal ?_
            push Not at hlt
            nlinarith
  -- apply the `ε` form at `ε / (2c)`
  have h2c : 0 < 2 * c := by positivity
  obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le hm hV hR0 hnet
    (ε := ε / (2 * c)) (by positivity) (by rw [div_le_one h2c]; linarith)
  refine ⟨M, ?_, hlog.trans (le_of_eq ?_)⟩
  · convert hM using 3
    rw [hR]; field_simp
  · rw [show 1 / (ε / (2 * c)) = 2 * c * (1 / ε) by field_simp,
      Real.mul_rpow (by positivity) (by positivity)]
    ring

end EmpiricalProcess
