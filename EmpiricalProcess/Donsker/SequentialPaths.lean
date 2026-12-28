/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Sequential
import EmpiricalProcess.Donsker.GlivenkoCantelliReverse

/-!
# The sequential empirical process: Problems 2.12.3, 2.12.5 and 2.12.6 (partial)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12,
Problems and Complements 2.12.3, 2.12.5 and 2.12.6 (p. 322). The sequential empirical process is
`ℤₙ(t, f) = n^{-1/2} ∑_{i < ⌊nt⌋} (f(Xᵢ) − Pf)` (`seqEmpProc`, `0`-indexed sample).

* **Problem 2.12.3** writes `ℤₙ = n^{-1/2} ∑ᵢ (Z_{ni} − E Z_{ni})` with
  `Z_{ni}(s, f) = f(Xᵢ) 1{i/n ≤ s}` and asks to deduce the convergence of `ℤₙ` from the results
  of Chapter 2.11 (sums of independent processes). (Reading of the book: the printed indicator
  is `1{i/n ≤ t}`, with `t` undefined; the time variable is `s`.) The representation holds for
  `s ≤ 1` only: for `s > 1` the sum over `i ≤ n` stops at `n`, while `ℤₙ(s, f)` sums up to
  `⌊ns⌋`.
* **Problem 2.12.5** states that `(t, f) ↦ ℤₙ(t, f)/(t ∨ 1)` converges weakly in
  `ℓ^∞(ℝ⁺ × 𝓕)`, with the hint `√n (⌊nt⌋/n/(t ∨ 1)) (ℙ_{⌊nt⌋} − P)` and the reverse
  martingale property of `‖ℙₙ − P‖*_𝓕` (Lemma 2.4.6).
* **Problem 2.12.6** states that `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges weakly to
  `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕`.

## Main results

Toward Problem 2.12.3 (the array of Chapter 2.11 and its non-entropy hypotheses):
* `seqEmpArray`: `Z_{ni}(y, (s, f)) = n^{-1/2} f(y) 1{i < ⌊ns⌋}` (the book's `1{i/n ≤ s}` for the
  `1`-indexed `i`, scaled by `n^{-1/2}` as in Chapter 2.11).
* `seqEmpProc_eq_sum_seqEmpArray`: `ℤₙ(s, f) = ∑_{i<n} (Z_{ni}(Xᵢ, (s, f)) − E Z_{ni}(·, (s, f)))`
  for `s ≤ 1`, in the form `X n x t = ∑ᵢ (Z n i (xᵢ) t − ∫ Z n i y t dP)` of Chapter 2.11.
* `sum_integral_cov_seqEmpArray`, `tendsto_sum_integral_cov_seqEmpArray`: the covariances of the
  array are `(⌊n(s ∧ t)⌋/n)(Pfg − PfPg)` and converge to the Kiefer–Müller covariance
  `(s ∧ t)(Pfg − PfPg)` (the covariance hypothesis of Theorems 2.11.1 and 2.11.9).
* `abs_seqEmpArray_le`, `tendsto_sum_integral_indicator_sq_seqEmpArray`: the envelope
  `n^{-1/2} |G|` of the array and the Lindeberg condition
  `∑ᵢ E (n^{-1/2}|G|)² 1{n^{-1/2}|G| > η} = P G² 1{|G| > η√n} → 0` for `G ∈ L₂(P)`.

Toward Problems 2.12.5 and 2.12.6 (the deterministic reduction and a tail bound):
* `centeredPartialSum_eq_mul_empDev`: `∑_{i<m} (f(xᵢ) − Pf) = m (ℙ_m − P) f`.
* `seqEmpProc_natCast_div`: `ℤₙ(m/n, f)/(m/n) = √n (ℙ_m − P) f` for `m, n ≥ 1` (the hint of
  Problem 2.12.5).
* `iSup_abs_seqEmpProc_div_le`: for `T > 0`,
  `sup_{t ≥ T} |ℤₙ(t, f)|/t ≤ sup_{m ≥ ⌊nT⌋, m ≥ 1} √n |(ℙ_m − P) f|`.
* `iSup_abs_seqEmpProc_div_eq`: **the identity toward Problem 2.12.6**, for every sample and
  every class: `sup_{t ≥ 1} sup_f |ℤₙ(t, f)|/(t ∨ 1) = sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` (`n ≥ 1`).
* `mul_measure_exists_le_canonEmpiricalSup`: **Doob's inequality for the reverse submartingale
  of Lemma 2.4.6** (the hint of Problem 2.12.5): for `k ≥ 1`,
  `ε P(∃ m ≥ k : ‖ℙ_m − P‖_𝓕 ≥ ε) ≤ E ‖ℙ_k − P‖_𝓕`.
* `mul_measure_exists_seqEmpProc_div_le`: **a tail bound toward Problem 2.12.5**: for `n ≥ 1`,
  `T > 0` and `ε > 0`,
  `ε P(∃ f ∈ 𝓕, ∃ t ≥ T : |ℤₙ(t, f)|/t ≥ ε) ≤ √n E ‖ℙ_k − P‖_𝓕`, `k = max(1, ⌊nT⌋)`.
  Combined with `E ‖ℙ_k − P‖_𝓕 ≤ C k^{-1/2}` it gives `P(sup_{t ≥ T} ‖ℤₙ(t, ·)/t‖_𝓕 ≥ ε) ≲
  C/(ε √T)` uniformly in `n`, the tail control needed for Problem 2.12.5.

Non-vacuity: all the statements above are unconditional identities or inequalities, except the
measure bounds, whose hypotheses (pointwise measurability through a countable subclass, an
integrable envelope) hold for every countable class of measurable functions with an integrable
envelope (take `𝓖 = 𝓕`); `mul_measure_exists_seqEmpProc_div_le_singleton` instantiates them
for a single integrable function.

## Not formalized here

The weak convergence statements are elsewhere: Problem 2.12.3 through Theorem 2.11.9 under a
bracketing condition (the entropy computation for the time-indicator array) in
`EmpiricalProcess.Donsker.SequentialArray` (`exists_weakConv_seqEmpArray_of_bracketing`), and
Problems 2.12.5 and 2.12.6 (with `sup_k E‖𝔾_k‖_𝓕 < ∞` from Lemma 2.3.11, the process in
`ℓ^∞([0, ∞) × 𝓕)`, and the gluing with the convergence on `[0, M] × 𝓕`) in
`EmpiricalProcess.Donsker.SequentialHalfLine` (`exists_weakConv_seqEmpProcDivLInf`,
`weakConv_iSup_sqrt_mul_canonEmpiricalSup`). Still open: the identification in Problem 2.12.6
of the limit law with that of `sup_{0 < s ≤ 1} ‖ℤ(s, ·)‖_𝓕`, which needs time reversal
(Problem 2.12.4, `IsKieferMullerProcess.timeReversal`, which concerns finite-dimensional laws)
together with a separable version of the limit.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Toward Problem 2.12.3: the array of independent processes -/

section Array

/-- Toward Problem 2.12.3 (p. 322): the summands, scaled as in Chapter 2.11,
`Z_{ni}(y, (s, f)) = n^{-1/2} f(y) 1{i < ⌊ns⌋}` for the `0`-indexed `i < n` (the book's
`f(Xᵢ) 1{i/n ≤ s}` for `1`-indexed `i`, before the factor `n^{-1/2}`; the book prints
`1{i/n ≤ t}`, read as `s`). -/
noncomputable def seqEmpArray (n : ℕ) (i : Fin n) (y : 𝒳) (p : ℝ × (𝒳 → ℝ)) : ℝ :=
  (√(n : ℝ))⁻¹ * (if (i : ℕ) < ⌊(n : ℝ) * p.1⌋₊ then p.2 y else 0)

theorem integral_seqEmpArray (P : Measure 𝒳) (n : ℕ) (i : Fin n) (p : ℝ × (𝒳 → ℝ)) :
    ∫ y, seqEmpArray n i y p ∂P =
      (√(n : ℝ))⁻¹ * (if (i : ℕ) < ⌊(n : ℝ) * p.1⌋₊ then ∫ y, p.2 y ∂P else 0) := by
  unfold seqEmpArray
  rw [integral_const_mul]
  split_ifs <;> simp

/-- **Toward Problem 2.12.3: the representation** (p. 322): for `s ≤ 1` (only), the
sequential empirical process is the centered sum of the array,
`ℤₙ(s, f) = ∑_{i<n} (Z_{ni}(xᵢ, (s, f)) − ∫ Z_{ni}(y, (s, f)) dP(y))`, the form
`Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` of Chapter 2.11. No integrability is needed. -/
theorem seqEmpProc_eq_sum_seqEmpArray (P : Measure 𝒳) (n : ℕ) (x : ℕ → 𝒳) {s : ℝ}
    (hs : s ≤ 1) (f : 𝒳 → ℝ) :
    seqEmpProc P n x s f =
      ∑ i : Fin n, (seqEmpArray n i (x i) (s, f) - ∫ y, seqEmpArray n i y (s, f) ∂P) := by
  simp_rw [integral_seqEmpArray]
  have h : ∀ i : Fin n, seqEmpArray n i (x i) (s, f) -
      (√(n : ℝ))⁻¹ * (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then ∫ y, f y ∂P else 0) =
      (√(n : ℝ))⁻¹ * ((if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) *
        (f (x i) - ∫ y, f y ∂P)) := by
    intro i
    unfold seqEmpArray
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum,
    sum_fin_indicator_mul (fun i => f (x i) - ∫ y, f y ∂P) (natFloor_mul_le hs), seqEmpProc,
    centeredPartialSum]

omit [MeasurableSpace 𝒳] in
/-- The envelope of the array: `|Z_{ni}(y, (s, f))| ≤ n^{-1/2} |G(y)|` when `|f| ≤ |G|`. -/
theorem abs_seqEmpArray_le {n : ℕ} (i : Fin n) {G f : 𝒳 → ℝ} (hf : ∀ z, |f z| ≤ |G z|)
    (s : ℝ) (y : 𝒳) : |seqEmpArray n i y (s, f)| ≤ (√(n : ℝ))⁻¹ * |G y| := by
  unfold seqEmpArray
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  split_ifs
  · exact hf y
  · simp

/-- **The covariances of the array** (toward Problem 2.12.3): for `s ≤ 1` and every `t`,
`∑ᵢ cov(Z_{ni}(·, (s, f)), Z_{ni}(·, (t, g))) = (⌊n(s ∧ t)⌋/n) P((f − Pf)(g − Pg))` (both
sides vanish for `n = 0`). -/
theorem sum_integral_cov_seqEmpArray (P : Measure 𝒳) {n : ℕ} {s t : ℝ}
    (hs : s ≤ 1) (f g : 𝒳 → ℝ) :
    ∑ i : Fin n, ∫ y, (seqEmpArray n i y (s, f) - ∫ y', seqEmpArray n i y' (s, f) ∂P) *
        (seqEmpArray n i y (t, g) - ∫ y', seqEmpArray n i y' (t, g) ∂P) ∂P =
      (⌊(n : ℝ) * min s t⌋₊ : ℝ) / n *
        ∫ y, (f y - ∫ z, f z ∂P) * (g y - ∫ z, g z ∂P) ∂P := by
  simp_rw [integral_seqEmpArray]
  set C := ∫ y, (f y - ∫ z, f z ∂P) * (g y - ∫ z, g z ∂P) ∂P
  set a := ⌊(n : ℝ) * s⌋₊
  set b := ⌊(n : ℝ) * t⌋₊
  have hpt : ∀ i : Fin n, ∫ y, (seqEmpArray n i y (s, f) -
        (√(n : ℝ))⁻¹ * (if (i : ℕ) < a then ∫ y, f y ∂P else 0)) *
      (seqEmpArray n i y (t, g) -
        (√(n : ℝ))⁻¹ * (if (i : ℕ) < b then ∫ y, g y ∂P else 0)) ∂P =
      (n : ℝ)⁻¹ * ((if (i : ℕ) < a then (1 : ℝ) else 0) *
        (if (i : ℕ) < b then (1 : ℝ) else 0)) * C := by
    intro i
    have hsq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    unfold seqEmpArray
    split_ifs
    · have e : ∀ y, ((√(n : ℝ))⁻¹ * f y - (√(n : ℝ))⁻¹ * ∫ y, f y ∂P) *
          ((√(n : ℝ))⁻¹ * g y - (√(n : ℝ))⁻¹ * ∫ y, g y ∂P) =
          (n : ℝ)⁻¹ * ((f y - ∫ z, f z ∂P) * (g y - ∫ z, g z ∂P)) := fun y => by
        rw [← hsq]; ring
      simp only [e]
      rw [integral_const_mul]
      ring
    · simp
    · simp
    · simp
  rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_fin_indicator_mul_indicator (natFloor_mul_le hs)]
  have hmin : min a b = ⌊(n : ℝ) * min s t⌋₊ := by
    simp only [a, b]
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
    exact (Monotone.map_min (fun _ _ h => Nat.floor_le_floor h)).symm
  rw [hmin, inv_mul_eq_div]

/-- **Convergence of the covariances** (toward Problem 2.12.3): for `s, t ∈ [0, 1]`, the
covariances of the array converge to the Kiefer–Müller covariance `(s ∧ t)(Pfg − PfPg)`
(`kieferMullerCov`), the covariance hypothesis of Theorems 2.11.1 and 2.11.9. -/
theorem tendsto_sum_integral_cov_seqEmpArray (P : Measure 𝒳) {s t : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 1) (ht0 : 0 ≤ t) (f g : 𝒳 → ℝ) :
    Tendsto (fun n : ℕ => ∑ i : Fin n,
      ∫ y, (seqEmpArray n i y (s, f) - ∫ y', seqEmpArray n i y' (s, f) ∂P) *
        (seqEmpArray n i y (t, g) - ∫ y', seqEmpArray n i y' (t, g) ∂P) ∂P) atTop
      (𝓝 (kieferMullerCov P s t f g)) := by
  have hlim : Tendsto (fun n : ℕ => (⌊(n : ℝ) * min s t⌋₊ : ℝ) / n) atTop (𝓝 (min s t)) := by
    have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (le_min hs0 ht0)).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, mul_comm]
  exact (hlim.mul_const _).congr fun n => (sum_integral_cov_seqEmpArray P hs f g).symm

/-- **The Lindeberg condition for the array** (toward Problem 2.12.3): for `G ∈ L₂(P)` and
`η > 0`, `∑_{i<n} E (n^{-1/2}|G|)² 1{n^{-1/2}|G| > η} → 0`, the Lindeberg hypothesis of
Theorems 2.11.1 and 2.11.9 for the envelope `n^{-1/2}|G|` of `abs_seqEmpArray_le`. -/
theorem tendsto_sum_integral_indicator_sq_seqEmpArray {P : Measure 𝒳} {G : 𝒳 → ℝ}
    (hG : MemLp G 2 P) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ∑ _i : Fin n, ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2)
      ((√(n : ℝ))⁻¹ * |G y|) ∂P) atTop (𝓝 0) := by
  have hG2 : Integrable (fun y => G y ^ 2) P := hG.integrable_sq
  -- each sum equals `∫ G² 1{η √n < |G|}`
  have hsum : ∀ n : ℕ, 0 < n → ∑ _i : Fin n, ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2)
      ((√(n : ℝ))⁻¹ * |G y|) ∂P =
      ∫ y, (if η * √(n : ℝ) < |G y| then G y ^ 2 else 0) ∂P := by
    intro n hn
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hiff : η < (√(n : ℝ))⁻¹ * |G y| ↔ η * √(n : ℝ) < |G y| := by
      rw [inv_mul_eq_div, lt_div_iff₀ hsn]
    split_ifs with h1 h2 h2
    · rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rw [mul_zero]
  have hlim : Tendsto (fun n : ℕ => ∫ y, (if η * √(n : ℝ) < |G y| then G y ^ 2 else 0) ∂P)
      atTop (𝓝 0) := by
    suffices h : Tendsto (fun n : ℕ => ∫ y, (if η * √(n : ℝ) < |G y| then G y ^ 2 else 0) ∂P)
        atTop (𝓝 (∫ _y, (0 : ℝ) ∂P)) by simpa using h
    refine tendsto_integral_of_dominated_convergence (fun y => G y ^ 2) (fun n => ?_) hG2
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · have hm : Measurable fun r : ℝ => if η * √(n : ℝ) < |r| then r ^ 2 else 0 :=
        Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
          (measurable_id.pow_const 2) measurable_const
      exact (hm.comp_aemeasurable hG.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · simp [sq_nonneg]
    · -- for fixed `y`, eventually `η √n ≥ |G y|`
      have ht : Tendsto (fun n : ℕ => η * √(n : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht.eventually_ge_atTop |G y|] with n hn
      simp [not_lt.2 hn]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hsum n hn).symm

end Array

/-! ### Toward Problems 2.12.5 and 2.12.6: the deterministic reduction -/

section Reduction

/-- `∑_{i<m} (f(xᵢ) − Pf) = m (ℙ_m − P) f`, with `(ℙ_m − P) f = empDev P canonSample m f x`. -/
theorem centeredPartialSum_eq_mul_empDev (P : Measure 𝒳) (f : 𝒳 → ℝ) (x : ℕ → 𝒳) (m : ℕ) :
    centeredPartialSum P f x m = m * empDev P canonSample m f x := by
  unfold centeredPartialSum empDev
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_mul]
    rfl

/-- The hint of Problem 2.12.5 (p. 322) at the times `t = m/n`:
`ℤₙ(m/n, f)/(m/n) = √n (ℙ_m − P) f` for `m, n ≥ 1`. -/
theorem seqEmpProc_natCast_div (P : Measure 𝒳) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : ℕ → 𝒳) (f : 𝒳 → ℝ) :
    seqEmpProc P n x ((m : ℝ) / n) f / ((m : ℝ) / n) = √(n : ℝ) * empDev P canonSample m f x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hfl : ⌊(n : ℝ) * ((m : ℝ) / n)⌋₊ = m := by
    rw [mul_div_cancel₀ _ hn', Nat.floor_natCast]
  rw [seqEmpProc, hfl, centeredPartialSum_eq_mul_empDev]
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
    have h := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
    field_simp
    linarith
  calc (√(n : ℝ))⁻¹ * (m * empDev P canonSample m f x) / ((m : ℝ) / n)
      = ((√(n : ℝ))⁻¹ * n) * empDev P canonSample m f x := by field_simp
    _ = √(n : ℝ) * empDev P canonSample m f x := by rw [hs]

/-- The bound at one time: for `n ≥ 1`, `t > 0` and `m = ⌊nt⌋`,
`|ℤₙ(t, f)|/t ≤ √n |(ℙ_m − P) f|`. -/
theorem abs_seqEmpProc_div_le (P : Measure 𝒳) {n : ℕ} (hn : 0 < n) (x : ℕ → 𝒳) {t : ℝ}
    (ht : 0 < t) (f : 𝒳 → ℝ) :
    |seqEmpProc P n x t f| / t ≤
      √(n : ℝ) * |empDev P canonSample ⌊(n : ℝ) * t⌋₊ f x| := by
  set m := ⌊(n : ℝ) * t⌋₊
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
    have h := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
    field_simp
    linarith
  have hm : (m : ℝ) ≤ n * t := Nat.floor_le (by positivity)
  rw [seqEmpProc, centeredPartialSum_eq_mul_empDev, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hsq.le), abs_of_nonneg (Nat.cast_nonneg m), div_le_iff₀ ht]
  set D := |empDev P canonSample m f x|
  have hD : 0 ≤ D := abs_nonneg _
  calc (√(n : ℝ))⁻¹ * (m * D) ≤ (√(n : ℝ))⁻¹ * ((n * t) * D) := by gcongr
    _ = ((√(n : ℝ))⁻¹ * n) * D * t := by ring
    _ = √(n : ℝ) * D * t := by rw [hs]

/-- **Tail reduction toward Problem 2.12.5** (p. 322): for `n ≥ 1` and `T > 0`, at every sample,
`sup_{f ∈ 𝓕} sup_{t ≥ T} |ℤₙ(t, f)|/t ≤ √n sup_{m ≥ ⌊nT⌋, m ≥ 1} ‖ℙ_m − P‖_𝓕`. -/
theorem iSup_abs_seqEmpProc_div_le (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hT : 0 < T) (x : ℕ → 𝒳) :
    ⨆ (f ∈ 𝓕) (t : ℝ) (_ : T ≤ t), ENNReal.ofReal (|seqEmpProc P n x t f| / t) ≤
      ⨆ (m : ℕ) (_ : ⌊(n : ℝ) * T⌋₊ ≤ m) (_ : 0 < m),
        ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x := by
  refine iSup₂_le fun f hf => iSup₂_le fun t ht => ?_
  have ht0 : 0 < t := hT.trans_le ht
  set m := ⌊(n : ℝ) * t⌋₊ with hmdef
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have : seqEmpProc P n x t f = 0 := by
      rw [seqEmpProc, ← hmdef, hm0, centeredPartialSum]; simp
    rw [this]; simp
  have hTm : ⌊(n : ℝ) * T⌋₊ ≤ m :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))
  refine le_iSup_of_le m (le_iSup_of_le hTm (le_iSup_of_le hmpos ?_))
  calc ENNReal.ofReal (|seqEmpProc P n x t f| / t)
      ≤ ENNReal.ofReal (√(n : ℝ) * |empDev P canonSample m f x|) :=
        ENNReal.ofReal_le_ofReal (abs_seqEmpProc_div_le P hn x ht0 f)
    _ = ENNReal.ofReal √(n : ℝ) * ENNReal.ofReal |empDev P canonSample m f x| :=
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)
    _ ≤ ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x := by
        gcongr
        exact le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) =>
          ENNReal.ofReal |empDev P canonSample m g x|) f hf le_rfl

/-- **The identity toward Problem 2.12.6** (p. 322): for `n ≥ 1`, every sample and every class,
`sup_{f ∈ 𝓕} sup_{t ≥ 1} |ℤₙ(t, f)|/t = sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` (in `[0, ∞]`). The left
side is `sup_{t ≥ 1} ‖ℤₙ(t, ·)/(t ∨ 1)‖_𝓕`, the restriction to `t ≥ 1` of the process of
Problem 2.12.5. No measurability or integrability is needed. -/
theorem iSup_abs_seqEmpProc_div_eq (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) {n : ℕ} (hn : 0 < n)
    (x : ℕ → 𝒳) :
    ⨆ (f ∈ 𝓕) (t : ℝ) (_ : 1 ≤ t), ENNReal.ofReal (|seqEmpProc P n x t f| / t) =
      ⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x := by
  refine le_antisymm ((iSup_abs_seqEmpProc_div_le P 𝓕 hn one_pos x).trans ?_) ?_
  · refine iSup_le fun m => iSup_le fun hm => iSup_le fun _ => ?_
    rw [mul_one, Nat.floor_natCast] at hm
    exact le_iSup₂_of_le (f := fun m (_ : n ≤ m) =>
      ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x) m hm le_rfl
  · refine iSup₂_le fun m hm => ?_
    have hm0 : 0 < m := hn.trans_le hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : (1 : ℝ) ≤ (m : ℝ) / n := by
      rw [le_div_iff₀ hn', one_mul]; exact_mod_cast hm
    rw [canonEmpiricalSup, ENNReal.mul_iSup]
    refine iSup_le fun f => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hf => ?_
    refine le_iSup₂_of_le f hf (le_iSup₂_of_le ((m : ℝ) / n) ht (le_of_eq ?_))
    have e : |seqEmpProc P n x ((m : ℝ) / n) f| / ((m : ℝ) / n) =
        |seqEmpProc P n x ((m : ℝ) / n) f / ((m : ℝ) / n)| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / n)]
    rw [e, seqEmpProc_natCast_div P hn hm0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

end Reduction

/-! ### Toward Problem 2.12.5: the reverse-martingale tail bound -/

section Tail

variable (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- **Doob's inequality for the reverse submartingale `‖ℙ_m − P‖_𝓕`** (the hint of
Problem 2.12.5, p. 322, through Lemma 2.4.6, p. 188): for a class `𝓕` approximated pointwise by
a countable subclass `𝓖` of measurable functions, with an integrable envelope, every `k ≥ 1` and
`ε ≥ 0`, `ε P^∞(∃ m ≥ k : ‖ℙ_m − P‖_𝓕 ≥ ε) ≤ E ‖ℙ_k − P‖_𝓕`. Deviations: pointwise
measurability instead of the book's outer expectations (as in
`ae_le_condExp_canonEmpiricalSup`); the canonical product space. -/
theorem mul_measure_exists_le_canonEmpiricalSup {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {k : ℕ} (hk : 0 < k)
    (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * canonLaw P {ω | ∃ m, k ≤ m ∧ (ε : ℝ≥0∞) ≤ canonEmpiricalSup P 𝓕 m ω} ≤
      ∫⁻ ω, canonEmpiricalSup P 𝓕 k ω ∂canonLaw P := by
  have hF𝓖 : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z := fun g hg => hF g (h𝓖 hg)
  rw [canonEmpiricalSup_eq_of_pointwise P h𝓖 h𝓖m happrox hFi hF]
  have hD := mul_measure_exists_le_reverse (μ := canonLaw P)
    (Y := fun k ω => (canonEmpiricalSup P 𝓖 k ω).toReal)
    antitone_permInvariantSigma permInvariantSigma_le
    (fun k => (measurable_toReal_canonEmpiricalSup P h𝓖c h𝓖m k).stronglyMeasurable)
    (integrable_toReal_canonEmpiricalSup P h𝓖c h𝓖m hFi hF𝓖)
    (fun k ω => ENNReal.toReal_nonneg) (n := k)
    (fun k' hk' s hs => setIntegral_toReal_canonEmpiricalSup_succ_le P h𝓖c h𝓖m hFi hF𝓖
      (hk.trans_le hk') hs) ε
  refine le_trans ?_ (hD.trans (le_of_eq ?_))
  · refine mul_le_mul_right (measure_mono ?_) _
    rintro ω ⟨m, hkm, hm⟩
    refine ⟨m, hkm, ?_⟩
    have := ENNReal.toReal_mono (canonEmpiricalSup_lt_top P hFi hF𝓖 m ω).ne hm
    simpa using this
  · rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_toReal_canonEmpiricalSup P h𝓖c h𝓖m hFi hF𝓖 k)
      (Eventually.of_forall fun ω => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun ω =>
      ENNReal.ofReal_toReal (canonEmpiricalSup_lt_top P hFi hF𝓖 k ω).ne

/-- **A tail bound toward Problem 2.12.5** (p. 322): for `n ≥ 1`, `T > 0`, `ε > 0` and
`k = max(1, ⌊nT⌋)`, under the hypotheses of `mul_measure_exists_le_canonEmpiricalSup`,
`ε P^∞(∃ f ∈ 𝓕, ∃ t ≥ T : |ℤₙ(t, f)|/t ≥ ε) ≤ √n E ‖ℙ_k − P‖_𝓕`. With
`E ‖ℙ_k − P‖_𝓕 ≤ C/√k` (not formalized for general Donsker classes) the right side is at most
`C √(n/k) ≲ C/√T` uniformly in `n`. -/
theorem mul_measure_exists_seqEmpProc_div_le {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ε * canonLaw P
        {ω | ∃ f ∈ 𝓕, ∃ t : ℝ, T ≤ t ∧ ε ≤ |seqEmpProc P n ω t f| / t} ≤
      ENNReal.ofReal √(n : ℝ) *
        ∫⁻ ω, canonEmpiricalSup P 𝓕 (max 1 ⌊(n : ℝ) * T⌋₊) ω ∂canonLaw P := by
  set k := max 1 ⌊(n : ℝ) * T⌋₊
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set ε' : ℝ≥0 := ⟨ε / √(n : ℝ), by positivity⟩
  have hε'e : (ε' : ℝ≥0∞) = ENNReal.ofReal (ε / √(n : ℝ)) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hε' : ENNReal.ofReal ε = ENNReal.ofReal √(n : ℝ) * (ε' : ℝ≥0∞) := by
    rw [hε'e, ← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne']
  have hsub : {ω | ∃ f ∈ 𝓕, ∃ t : ℝ, T ≤ t ∧ ε ≤ |seqEmpProc P n ω t f| / t} ⊆
      {ω | ∃ m, k ≤ m ∧ (ε' : ℝ≥0∞) ≤ canonEmpiricalSup P 𝓕 m ω} := by
    rintro ω ⟨f, hf, t, ht, hεt⟩
    have ht0 : 0 < t := hT.trans_le ht
    set m := ⌊(n : ℝ) * t⌋₊ with hmdef
    have hle := hεt.trans (abs_seqEmpProc_div_le P hn ω ht0 f)
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · exfalso
      have h0 : seqEmpProc P n ω t f = 0 := by
        rw [seqEmpProc, ← hmdef, hm0, centeredPartialSum]; simp
      rw [h0, abs_zero, zero_div] at hεt
      linarith
    have hTm : ⌊(n : ℝ) * T⌋₊ ≤ m :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))
    refine ⟨m, max_le hmpos hTm, ?_⟩
    have h1 : ε / √(n : ℝ) ≤ |empDev P canonSample m f ω| := by
      rw [div_le_iff₀ hsq]; linarith
    calc (ε' : ℝ≥0∞) = ENNReal.ofReal (ε / √(n : ℝ)) := hε'e
      _ ≤ ENNReal.ofReal |empDev P canonSample m f ω| := ENNReal.ofReal_le_ofReal h1
      _ ≤ canonEmpiricalSup P 𝓕 m ω := le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) =>
          ENNReal.ofReal |empDev P canonSample m g ω|) f hf le_rfl
  rw [hε', mul_assoc]
  gcongr
  exact (mul_le_mul_right (measure_mono hsub) _).trans
    (mul_measure_exists_le_canonEmpiricalSup P h𝓖 h𝓖c h𝓖m happrox hFi hF
      (lt_of_lt_of_le one_pos (le_max_left _ _)) ε')

/-- **Non-vacuity** of `mul_measure_exists_le_canonEmpiricalSup` and
`mul_measure_exists_seqEmpProc_div_le`: their hypotheses hold for a single measurable
integrable function (`𝓕 = 𝓖 = {f}`, envelope `|f|`); here the tail bound of Problem 2.12.5 for
the partial-sum process `t ↦ ℤₙ(t, f)`. -/
theorem mul_measure_exists_seqEmpProc_div_le_singleton {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hfi : Integrable f P) {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ε * canonLaw P
        {ω | ∃ g ∈ ({f} : Set (𝒳 → ℝ)), ∃ t : ℝ, T ≤ t ∧ ε ≤ |seqEmpProc P n ω t g| / t} ≤
      ENNReal.ofReal √(n : ℝ) *
        ∫⁻ ω, canonEmpiricalSup P {f} (max 1 ⌊(n : ℝ) * T⌋₊) ω ∂canonLaw P :=
  mul_measure_exists_seqEmpProc_div_le P subset_rfl (Set.countable_singleton f)
    (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hfm)
    (fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩) hfi.abs
    (fun g hg z => by rw [Set.mem_singleton_iff.1 hg]) hn hT hε

end Tail

end EmpiricalProcess
