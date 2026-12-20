/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Entropy.Packing
import EmpiricalProcess.VC.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform entropy of VC-classes of sets

van der Vaart and Wellner (2023), Problem 2.6.4 (p. 218): for a VC-class of sets `𝒞` and `δ > 0`,
`N(ε, 𝒞, L_r(Q)) ≤ K (1/ε)^{r(V(𝒞)+δ)}` for every probability measure `Q`, `r ≥ 1` and
`0 < ε < 1`, with `K` depending only on `V(𝒞)` and `δ`. This is the "short proof of a slightly
weaker result" than Theorem 2.6.4 mentioned on p. 202; the exponent `r V(𝒞)` of Theorem 2.6.4 itself
(Haussler's bound, via Lemma 2.6.6) is not formalized here.

The proof follows the hint: for `m` sets with pairwise `Q(Cᵢ △ Cⱼ) > ε`, a sample of
`n ≈ 3 log m / ε` points from `Q` hits every symmetric difference with positive probability, so
`𝒞` picks out at least `m` subsets of some `n` points, and Sauer's lemma bounds this by
`(n + 1)^V`.

## Main results

* `exists_points_mem_symmDiff`: the probabilistic step.
* `card_le_of_separated`: `m ≤ (n + 1)^V`.
* `exists_setPackingNumber_le`: Problem 2.6.4, for packing numbers.
-/

namespace EmpiricalProcess

open MeasureTheory Set Finset
open scoped ENNReal NNReal symmDiff

variable {α : Type*} [MeasurableSpace α]

/-- The probabilistic step of Problem 2.6.4: if `m(m − 1)(1 − ε)ⁿ < 1` for `m` measurable sets with
pairwise `Q(C △ D) > ε`, some `n` points meet every symmetric difference. -/
theorem exists_points_mem_symmDiff (Q : Measure α) [IsProbabilityMeasure Q]
    {S : Finset (Set α)} (hS : ∀ C ∈ S, MeasurableSet C) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsep : ∀ C ∈ S, ∀ D ∈ S, C ≠ D → ENNReal.ofReal ε < Q (C ∆ D)) (n : ℕ)
    (hn : ((S.card * S.card - S.card : ℕ) : ℝ) * (1 - ε) ^ n < 1) :
    ∃ x : Fin n → α, ∀ C ∈ S, ∀ D ∈ S, C ≠ D → ∃ k, x k ∈ C ∆ D := by
  classical
  set μ : Measure (Fin n → α) := Measure.pi fun _ => Q with hμ
  set B : Set α × Set α → Set (Fin n → α) := fun p =>
    Set.pi univ fun _ => (p.1 ∆ p.2)ᶜ with hB
  have hBμ : ∀ p ∈ S.offDiag, μ (B p) ≤ ENNReal.ofReal ((1 - ε) ^ n) := by
    intro p hp
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.1 hp
    rw [hB, hμ, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [prob_compl_eq_one_sub ((hS _ h1).symmDiff (hS _ h2)),
      ENNReal.ofReal_pow (by linarith)]
    gcongr
    rw [ENNReal.ofReal_sub _ hε0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (hsep _ h1 _ h2 hne).le _
  have hU : μ (⋃ p ∈ S.offDiag, B p) < 1 := by
    calc μ (⋃ p ∈ S.offDiag, B p) ≤ ∑ p ∈ S.offDiag, μ (B p) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ S.offDiag, ENNReal.ofReal ((1 - ε) ^ n) := Finset.sum_le_sum hBμ
      _ = ENNReal.ofReal (((S.card * S.card - S.card : ℕ) : ℝ) * (1 - ε) ^ n) := by
          rw [Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hn
  have hne : (⋃ p ∈ S.offDiag, B p) ≠ univ := by
    intro h
    rw [h, measure_univ] at hU
    exact lt_irrefl _ hU
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  refine ⟨x, fun C hC D hD hCD => ?_⟩
  have : x ∉ B (C, D) := fun h =>
    hx (Set.mem_biUnion (Finset.mem_offDiag.2 ⟨hC, hD, hCD⟩) h)
  simp only [hB, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff, true_implies, not_forall,
    not_not] at this
  exact this

/-- `m ≤ (n + 1)^V`: a separated family of `m` sets in a class that shatters no more than `V`
points is picked out from `n` sample points (Problem 2.6.4, with Corollary 2.6.3). -/
theorem card_le_of_separated (Q : Measure α) [IsProbabilityMeasure Q] {𝒞 : Set (Set α)} {V : ℕ}
    (hV : ∀ s : Finset α, Shatters 𝒞 s → s.card ≤ V) {S : Finset (Set α)}
    (hS𝒞 : (S : Set (Set α)) ⊆ 𝒞) (hS : ∀ C ∈ S, MeasurableSet C) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hsep : ∀ C ∈ S, ∀ D ∈ S, C ≠ D → ENNReal.ofReal ε < Q (C ∆ D)) (n : ℕ)
    (hn : ((S.card * S.card - S.card : ℕ) : ℝ) * (1 - ε) ^ n < 1) :
    S.card ≤ (n + 1) ^ V := by
  classical
  obtain ⟨x, hx⟩ := exists_points_mem_symmDiff Q hS hε0 hε1 hsep n hn
  set T : Finset α := Finset.univ.image x with hT
  have hTcard : T.card ≤ n := (Finset.card_image_le).trans (by simp)
  -- distinct sets pick out distinct subsets of `T`
  have hinj : Set.InjOn (fun C : Set α => T.filter (· ∈ C)) S := by
    intro C hC D hD hCD
    by_contra hne
    obtain ⟨k, hk⟩ := hx C hC D hD hne
    have hkT : x k ∈ T := Finset.mem_image_of_mem x (Finset.mem_univ k)
    have h1 := congrArg (x k ∈ ·) hCD
    simp only [Finset.mem_filter, hkT, true_and, eq_iff_iff] at h1
    rcases Set.mem_symmDiff.1 hk with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h' (h1.1 h)
    · exact h' (h1.2 h)
  calc S.card = (S.image fun C => T.filter (· ∈ C)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (trace 𝒞 T).card := by
        refine Finset.card_le_card fun t ht => ?_
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 ht
        exact filter_mem_trace (hS𝒞 hC)
    _ ≤ (T.card + 1) ^ V := card_trace_le_succ_pow hV
    _ ≤ (n + 1) ^ V := by gcongr

/-! ### From `m ≤ (3 log m / ε + 2)^V` to a polynomial bound -/

/-- The choice `n = ⌈3 log m / ε⌉` makes `m(m − 1)(1 − ε)ⁿ < 1`. -/
theorem card_sq_mul_pow_lt_one {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((m * m - m : ℕ) : ℝ) * (1 - ε) ^ ⌈3 * Real.log m / ε⌉₊ < 1 := by
  set n := ⌈3 * Real.log m / ε⌉₊
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hcast : ((m * m - m : ℕ) : ℝ) = (m : ℝ) * m - m := by
    rw [Nat.cast_sub (Nat.le_mul_of_pos_left m hm)]
    push_cast
    ring
  have h1 : (1 - ε) ^ n ≤ Real.exp (-ε * n) := by
    calc (1 - ε) ^ n ≤ Real.exp (-ε) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-ε)]) n
      _ = Real.exp (-ε * n) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : Real.exp (-ε * n) ≤ (m : ℝ)⁻¹ ^ 3 := by
    have hn : 3 * Real.log m / ε ≤ n := Nat.le_ceil _
    have : -ε * n ≤ -(3 * Real.log m) := by
      have := (div_le_iff₀ hε0).1 hn
      nlinarith
    calc Real.exp (-ε * n) ≤ Real.exp (-(3 * Real.log m)) := Real.exp_le_exp.2 this
      _ = (m : ℝ)⁻¹ ^ 3 := by
          rw [show -(3 * Real.log m) = Real.log (((m : ℝ)⁻¹) ^ 3) by
            rw [Real.log_pow, Real.log_inv]; push_cast; ring, Real.exp_log (by positivity)]
  have hnn : (0 : ℝ) ≤ (m : ℝ) * m - m := by nlinarith
  calc ((m * m - m : ℕ) : ℝ) * (1 - ε) ^ n ≤ ((m : ℝ) * m - m) * (m : ℝ)⁻¹ ^ 3 := by
        rw [hcast]
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hnn
    _ = (1 - (m : ℝ)⁻¹) * (m : ℝ)⁻¹ := by field_simp
    _ < 1 := by
        have h3 : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.2 hm0
        have h4 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm'
        nlinarith

/-- The analytic step of Problem 2.6.4: `m ≤ (3 log m / ε + 2)^V` implies
`m ≤ K (1/ε)^{V + δ}` with `K` depending only on `V` and `δ`. -/
theorem exists_le_of_le_log_pow (V : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ m : ℝ, 1 ≤ m →
      m ≤ (3 * Real.log m / ε + 2) ^ V → m ≤ K * (1 / ε) ^ ((V : ℝ) + δ) := by
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · refine ⟨1, one_pos, fun ε hε0 hε1 m hm hle => ?_⟩
    simp only [pow_zero] at hle
    have : 1 ≤ (1 / ε) ^ ((0 : ℕ) + δ : ℝ) :=
      Real.one_le_rpow (by rw [le_div_iff₀ hε0]; linarith) (by simp; linarith)
    linarith
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  set η : ℝ := δ / (V * (V + δ)) with hη
  have hη0 : 0 < η := div_pos hδ (by positivity)
  set c : ℝ := 3 / η + 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c ^ ((V : ℝ) + δ), by positivity, fun ε hε0 hε1 m hm hle => ?_⟩
  set a : ℝ := 1 / ε with ha
  have ha1 : 1 ≤ a := by rw [ha, le_div_iff₀ hε0]; linarith
  have hm0 : 0 < m := by linarith
  have hmη : 1 ≤ m ^ η := Real.one_le_rpow hm hη0.le
  -- `3 log m / ε + 2 ≤ a c m^η`
  have hlog : Real.log m ≤ m ^ η / η := Real.log_le_rpow_div hm0.le hη0
  have hbase : 3 * Real.log m / ε + 2 ≤ a * c * m ^ η := by
    have e1 : 3 * Real.log m / ε = 3 * a * Real.log m := by rw [ha]; field_simp
    rw [e1, hc]
    have : 3 * a * Real.log m ≤ 3 * a * (m ^ η / η) := by gcongr
    have h2 : 2 ≤ 2 * a * m ^ η := by nlinarith
    calc 3 * a * Real.log m + 2 ≤ 3 * a * (m ^ η / η) + 2 * a * m ^ η := by linarith
      _ = a * (3 / η + 2) * m ^ η := by field_simp
  have hbase0 : 0 ≤ 3 * Real.log m / ε + 2 := by
    have : 0 ≤ Real.log m := Real.log_nonneg hm
    positivity
  -- `m ≤ (a c)^V m^{η V}`
  have h1 : m ≤ (a * c) ^ (V : ℝ) * m ^ (η * V) := by
    calc m ≤ (3 * Real.log m / ε + 2) ^ V := hle
      _ ≤ (a * c * m ^ η) ^ V := pow_le_pow_left₀ hbase0 hbase V
      _ = (a * c) ^ (V : ℝ) * m ^ (η * V) := by
          rw [mul_pow, Real.rpow_natCast, ← Real.rpow_natCast (m ^ η), ← Real.rpow_mul hm0.le]
  -- `1 − η V = V / (V + δ)`
  have hexp : 1 - η * V = V / (V + δ) := by
    rw [hη]
    field_simp
    ring
  have hpos : 0 < 1 - η * V := by rw [hexp]; positivity
  have h2 : m ^ (1 - η * V) ≤ (a * c) ^ (V : ℝ) := by
    rw [Real.rpow_sub hm0, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hm0 _)]
    exact h1
  calc m = (m ^ (1 - η * V)) ^ (1 / (1 - η * V)) := by
        rw [← Real.rpow_mul hm0.le, mul_one_div_cancel hpos.ne', Real.rpow_one]
    _ ≤ ((a * c) ^ (V : ℝ)) ^ (1 / (1 - η * V)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hm0.le _) h2 (by positivity)
    _ = (a * c) ^ ((V : ℝ) + δ) := by
        rw [← Real.rpow_mul (by positivity), hexp]
        congr 1
        field_simp
    _ = c ^ ((V : ℝ) + δ) * a ^ ((V : ℝ) + δ) := by
        rw [Real.mul_rpow (by positivity) hc0.le, mul_comm]

/-! ### Problem 2.6.4 -/

/-- **Problem 2.6.4** (p. 218). For every `V` and `δ > 0` there is a constant `K` such that for
every probability measure `Q`, every class `𝒞` of measurable sets shattering no set of more than
`V` points (VC-dimension at most `V`), every `r ≥ 1` and every `0 < ε < 1`,
`D(ε, 𝒞, L_r(Q)) ≤ K (1/ε)^{r(V + δ)}`. Since covering numbers are at most packing numbers, this
gives the bound on `N(ε, 𝒞, L_r(Q))` stated in the book. -/
theorem exists_setPackingNumber_le (V : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type*} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
      (𝒞 : Set (Set α)), (∀ C ∈ 𝒞, MeasurableSet C) →
      (∀ s : Finset α, Shatters 𝒞 s → s.card ≤ V) → ∀ r : ℝ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (setPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal ε) 𝒞 : ℝ≥0∞) ≤
        ENNReal.ofReal (K * (1 / ε) ^ (r * (V + δ))) := by
  obtain ⟨K, hK0, hK⟩ := exists_le_of_le_log_pow V hδ
  refine ⟨K, hK0, fun {α} _ Q _ 𝒞 hmeas hV r hr ε hε0 hε1 => ?_⟩
  classical
  set B : ℝ := K * (1 / ε) ^ (r * (V + δ)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hr0 : 0 < r := by linarith
  set ε' : ℝ := ε ^ r with hε'
  have hε'0 : 0 < ε' := Real.rpow_pos_of_pos hε0 r
  have hε'1 : ε' ≤ 1 := Real.rpow_le_one hε0.le hε1.le hr0.le
  -- the bound for separated families of sets
  have hsets : ∀ S : Finset (Set α), (S : Set (Set α)) ⊆ 𝒞 →
      (∀ C ∈ S, ∀ D ∈ S, C ≠ D → ENNReal.ofReal ε' < Q (C ∆ D)) → (S.card : ℝ) ≤ B := by
    intro S hS hsep
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact hB0
    have hm := card_le_of_separated Q hV hS (fun C hC => hmeas C (hS hC)) hε'0.le hε'1 hsep _
      (card_sq_mul_pow_lt_one hpos hε'0 hε'1)
    have hm' : (S.card : ℝ) ≤ (3 * Real.log S.card / ε' + 2) ^ V := by
      have h1 : ((⌈3 * Real.log S.card / ε'⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log S.card / ε' + 2 := by
        push_cast
        have := Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.log S.card / ε' by
          have : 0 ≤ Real.log S.card := Real.log_nonneg (by exact_mod_cast hpos)
          positivity)
        linarith
      calc (S.card : ℝ) ≤ (((⌈3 * Real.log S.card / ε'⌉₊ + 1) ^ V : ℕ) : ℝ) := by
            exact_mod_cast hm
        _ ≤ (3 * Real.log S.card / ε' + 2) ^ V := by
            push_cast
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) V
    have := hK ε' hε'0 hε'1 S.card (by exact_mod_cast hpos) hm'
    calc (S.card : ℝ) ≤ K * (1 / ε') ^ ((V : ℝ) + δ) := this
      _ = B := by
          rw [hB, hε', one_div, one_div, Real.inv_rpow (Real.rpow_nonneg hε0.le _),
            Real.inv_rpow hε0.le, ← Real.rpow_mul hε0.le]
  -- packing number of indicators
  have hpk : setPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal ε) 𝒞 ≤ ⌊B⌋₊ := by
    refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
    obtain ⟨S₀, hS₀, rfl⟩ := Finset.subset_set_image_iff.1 hS
    have hinj : Set.InjOn (fun C : Set α => C.indicator (1 : α → ℝ)) S₀ := by
      intro C _ D _ hCD
      ext x
      have := congrFun hCD x
      by_cases hc : x ∈ C <;> by_cases hd : x ∈ D <;> simp_all [Set.indicator]
    rw [Finset.card_image_of_injOn hinj]
    refine Nat.le_floor (hsets S₀ hS₀ fun C hC D hD hCD => ?_)
    have hsepCD := hsep (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hC))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hD)) (fun h => hCD (hinj hC hD h))
    simp only at hsepCD
    rw [eLpNorm_indicator_sub_indicator (hmeas C (hS₀ hC)) (hmeas D (hS₀ hD))
      (by simpa using hr0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le] at hsepCD
    -- `ε < Q(C △ D)^{1/r}` gives `ε^r < Q(C △ D)`
    have h1 := ENNReal.rpow_lt_rpow hsepCD hr0
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hε0.le hr0.le] at h1
  calc (setPackingNumber (ENNReal.ofReal r) Q (ENNReal.ofReal ε) 𝒞 : ℝ≥0∞)
      ≤ ((⌊B⌋₊ : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hpk
    _ = ENNReal.ofReal (⌊B⌋₊ : ℝ) := by simp
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (Nat.floor_le hB0)

end EmpiricalProcess
