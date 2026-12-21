/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialProblemsMore
import EmpiricalProcess.Donsker.BracketingArrays
import EmpiricalProcess.Donsker.WeakEnvelopeSpike
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Bracketing.MaximalEnvelope

/-!
# The sequential empirical process through Chapter 2.11: Problem 2.12.3

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12,
Problem and Complement 2.12.3 (p. 322): with `Z_{ni}(s, f) = f(Xᵢ) 1{i/n ≤ s}`, the sequential
empirical process is `ℤₙ = n^{-1/2} ∑ᵢ (Z_{ni} − E Z_{ni})`, and the results of Chapter 2.11 give
its convergence in distribution; the problem asks to compare with §2.12.1.

## Main results

* `exists_weakConv_seqEmpArray_of_bracketing`: **Problem 2.12.3** through the bracketing central
  limit theorem for triangular arrays (Theorem 2.11.9,
  `exists_weakConv_of_bracketing_of_lindeberg`). Let `𝓕 = {f_a : a ∈ S}` be indexed by a totally
  bounded pseudometric space `S`, with measurable members, a measurable envelope `F ∈ L₂(P)`,
  `a ↦ f_a` uniformly continuous into `L₂(P)`, and finite bracketing integral
  `J_[](1, 𝓕, L₂(P)) < ∞`. Then the array process `∑ᵢ (Z_{ni} − E Z_{ni})` indexed by
  `[0, 1] × S` (with the max of `|s − t|` and the metric of `S`) converges weakly in
  `ℓ^∞([0, 1] × S)` to a tight Gaussian limit with the Kiefer–Müller covariance
  `(s ∧ t)(Pf_af_b − Pf_aPf_b)`, almost all of whose paths are uniformly continuous.
* `seqEmpArrayLInf`, `seqEmpArrayLInf_apply`: the array process as an element of
  `ℓ^∞([0, 1] × S)`; it is `ℤₙ(s, f_a)` evaluated at the sample
  (`seqEmpProc_eq_sum_seqEmpArray`).
* `l2BracketingNumber_arrayClass_seqEmpArrayOf_le`: the bracketing numbers of the array class in
  `L₂(νₙ)`, `N_[](2ε, 𝓩ₙ, L₂(νₙ)) ≤ N_[](ε, 𝓕, L₂(P)) (⌊4B²/ε²⌋ + 1)` for `PF² ≤ B²`, uniformly
  in `n`: an `L₂(P)` bracket for `f`, clipped to `[−F, F]`, times a block of the time indicators.
* `sum_lintegral_sq_sub_seqEmpArray_le`: the `L₂(νₙ)` modulus,
  `∑ᵢ E(Z_{ni}(s, g) − Z_{ni}(t, h))² ≤ 2P(g − h)² + 2(|s − t| + 1/n) PF²`.
* Non-vacuity: `exists_weakConv_seqEmpArray_of_bracketing_singleton` (a single square-integrable
  function: Donsker's invariance principle for the partial-sum process).

## Comparison with §2.12.1 (the "compare" of the problem)

The route through Chapter 2.11 needs an entropy condition on `𝓕` (here bracketing) and gives the
limit with uniformly continuous paths for the semimetric `|s − t| ∨ d(a, b)`. The result is a
special case of the book's Theorem 2.12.1 (bracketing classes are Donsker, Theorem 2.5.6),
proved here without the pointwise separability hypothesis of the library's form of
Theorem 2.12.1 (`exists_weakConv_seqEmpProcLInf`).

## Deviations from the book

* The printed indicator `1{i/n ≤ t}` has the undefined `t`; the time variable is `s`. With the
  library's `0`-indexed sample the indicator is `1{i < ⌊ns⌋}`, and the factor `n^{-1/2}` is
  included in `Z_{ni}` as in Chapter 2.11 (`seqEmpArray`).
* The class is a parametrized family `a ↦ f_a` on a pseudometric space `S`, so that
  `[0, 1] × S` is a pseudometric space, as Theorem 2.11.9 requires. The case covered is
  `S = 𝓕` with the `L₂(P)` metric (not the book's `ρ_P`, the `L₂` distance of the centred
  functions: `f` and `f + 1` have `ρ_P = 0` but `P(f − (f + 1))² = 1`). Accordingly the limit
  paths are uniformly continuous for `|s − t| ∨ ‖f − g‖_{P,2}`, which is weaker than continuity
  for `|s − t| ∨ ρ_P(f, g)`.
* The book does not say which theorem of Chapter 2.11 to use; the bracketing theorem is used,
  with `J_[](1, 𝓕, L₂(P)) < ∞` (the integrand is the library's `√(1 + log N)`).

## Not formalized

* Only the bracketing route (Theorem 2.11.9) is done. The uniform-entropy route through
  Theorem 2.11.1 (random entropy of the time-indicator array) is not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset Set
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {S : Type*}

/-! ### The array -/

section Array

/-- The array of Problem 2.12.3 for a parametrized class `a ↦ f_a`, indexed by `[0, 1] × S`:
`Z_{ni}(y, (s, a)) = n^{-1/2} f_a(y) 1{i < ⌊ns⌋}` (`seqEmpArray`). -/
noncomputable def seqEmpArrayOf (f : S → 𝒳 → ℝ) (n : ℕ) (i : Fin n) (y : 𝒳)
    (q : Set.Icc (0 : ℝ) 1 × S) : ℝ :=
  seqEmpArray n i y ((q.1 : ℝ), f q.2)

omit [MeasurableSpace 𝒳] in
theorem seqEmpArray_apply (n : ℕ) (i : Fin n) (y : 𝒳) (s : ℝ) (g : 𝒳 → ℝ) :
    seqEmpArray n i y (s, g) = (√(n : ℝ))⁻¹ * (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then g y else 0) :=
  rfl

theorem measurable_seqEmpArray {g : 𝒳 → ℝ} (hg : Measurable g) (n : ℕ) (i : Fin n) (s : ℝ) :
    Measurable fun y => seqEmpArray n i y (s, g) := by
  simp only [seqEmpArray_apply]
  by_cases h : (i : ℕ) < ⌊(n : ℝ) * s⌋₊
  · simp only [h, ite_true]
    exact measurable_const.mul hg
  · simp only [h, ite_false]
    exact measurable_const.mul measurable_const

omit [MeasurableSpace 𝒳] in
theorem sum_fin_ite_lt (k n : ℕ) :
    ∑ i : Fin n, (if (i : ℕ) < k then (1 : ℝ) else 0) = (min k n : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1 : ℝ) else 0) n, Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i < k) = Finset.range (min k n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

omit [MeasurableSpace 𝒳] in
/-- The pointwise `L₂` modulus: for `|g|, |h| ≤ F`,
`(Z_{ni}(s, g) − Z_{ni}(t, h))² ≤ (2/n)(1{i < k}(g − h)² + (1{i < k} − 1{i < k'})² F²)` with
`k = ⌊ns⌋`, `k' = ⌊nt⌋`. -/
theorem sq_sub_seqEmpArray_le {n : ℕ} (i : Fin n) {F g h : 𝒳 → ℝ} (hg : ∀ y, |g y| ≤ F y)
    (hh : ∀ y, |h y| ≤ F y) (s t : ℝ) (y : 𝒳) :
    (seqEmpArray n i y (s, g) - seqEmpArray n i y (t, h)) ^ 2 ≤
      2 * (1 / (n : ℝ)) * ((if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) * (g y - h y) ^ 2 +
        ((if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) -
          (if (i : ℕ) < ⌊(n : ℝ) * t⌋₊ then (1 : ℝ) else 0)) ^ 2 * F y ^ 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hc : ((√(n : ℝ))⁻¹) ^ 2 = 1 / (n : ℝ) := by
    rw [inv_pow, Real.sq_sqrt hn.le, one_div]
  have hc0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hg2 : g y ^ 2 ≤ F y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg y) 2
  have hh2 : h y ^ 2 ≤ F y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh y) 2
  rw [seqEmpArray_apply, seqEmpArray_apply, ← mul_sub, mul_pow, hc]
  have h1 := mul_nonneg hc0 (sub_nonneg.2 hg2)
  have h2 := mul_nonneg hc0 (sub_nonneg.2 hh2)
  have h3 := mul_nonneg hc0 (sq_nonneg (g y - h y))
  have h4 := mul_nonneg hc0 (sq_nonneg (F y))
  split_ifs <;> nlinarith

/-- **The `L₂(νₙ)` modulus of the array** (toward Problem 2.12.3): for measurable `g, h` with
`|g|, |h| ≤ F ∈ L₂(P)`, `n ≥ 1` and `s, t ∈ [0, 1]`,
`∑ᵢ E(Z_{ni}(s, g) − Z_{ni}(t, h))² ≤ 2 P(g − h)² + 2(|s − t| + 1/n) P F²`. -/
theorem sum_lintegral_sq_sub_seqEmpArray_le (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {F g h : 𝒳 → ℝ} (hF2 : MemLp F 2 P) (hgm : Measurable g)
    (hhm : Measurable h) (hg : ∀ y, |g y| ≤ F y) (hh : ∀ y, |h y| ≤ F y) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ i : Fin n, ∫⁻ y, ENNReal.ofReal ((seqEmpArray n i y (s, g) -
        seqEmpArray n i y (t, h)) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * ∫ y, (g y - h y) ^ 2 ∂P +
        2 * (|s - t| + 1 / n) * ∫ y, F y ^ 2 ∂P) := by
  have hg2 : MemLp g 2 P := hF2.of_le hgm.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hg y).trans (le_abs_self _))
  have hh2 : MemLp h 2 P := hF2.of_le hhm.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hh y).trans (le_abs_self _))
  have hD : Integrable (fun y => (g y - h y) ^ 2) P := (hg2.sub hh2).integrable_sq
  have hFF : Integrable (fun y => F y ^ 2) P := hF2.integrable_sq
  set A := ∫ y, (g y - h y) ^ 2 ∂P
  set B := ∫ y, F y ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun y => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun y => sq_nonneg _
  set k := ⌊(n : ℝ) * s⌋₊
  set k' := ⌊(n : ℝ) * t⌋₊
  set ia : Fin n → ℝ := fun i => if (i : ℕ) < k then 1 else 0
  set ib : Fin n → ℝ := fun i => if (i : ℕ) < k' then 1 else 0
  have hterm : ∀ i : Fin n, ∫⁻ y, ENNReal.ofReal ((seqEmpArray n i y (s, g) -
      seqEmpArray n i y (t, h)) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * (1 / (n : ℝ)) * (ia i * A + (ia i - ib i) ^ 2 * B)) := by
    intro i
    have hint : Integrable (fun y => 2 * (1 / (n : ℝ)) * (ia i * (g y - h y) ^ 2 +
        (ia i - ib i) ^ 2 * F y ^ 2)) P :=
      ((hD.const_mul _).add (hFF.const_mul _)).const_mul _
    have hval : ∫ y, 2 * (1 / (n : ℝ)) * (ia i * (g y - h y) ^ 2 +
        (ia i - ib i) ^ 2 * F y ^ 2) ∂P =
        2 * (1 / (n : ℝ)) * (ia i * A + (ia i - ib i) ^ 2 * B) := by
      rw [integral_const_mul, integral_add (hD.const_mul _) (hFF.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by
      simp only [ia, ib]
      positivity)]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (sq_sub_seqEmpArray_le i hg hh s t y)
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by simp only [ia, ib]; positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hkn : k ≤ n := natFloor_mul_le hs1
  have hk'n : k' ≤ n := natFloor_mul_le ht1
  have hsa : ∑ i : Fin n, ia i = k := by
    simp only [ia]
    rw [sum_fin_ite_lt, min_eq_left hkn]
  have hsb : ∑ i : Fin n, ib i = k' := by
    simp only [ib]
    rw [sum_fin_ite_lt, min_eq_left hk'n]
  have hsab : ∑ i : Fin n, ia i * ib i = ((min k k' : ℕ) : ℝ) :=
    sum_fin_indicator_mul_indicator hkn
  have hsq : ∀ i, (ia i - ib i) ^ 2 = ia i + ib i - 2 * (ia i * ib i) := by
    intro i
    simp only [ia, ib]
    split_ifs <;> ring
  have hdiff : ∑ i : Fin n, (ia i - ib i) ^ 2 = |(k : ℝ) - k'| := by
    simp_rw [hsq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsa, hsb, hsab]
    rcases le_total k k' with hkk | hkk
    · rw [min_eq_left hkk, abs_of_nonpos (by exact_mod_cast (sub_nonpos.2 (by exact_mod_cast hkk)
        : (k : ℝ) - k' ≤ 0))]
      ring
    · rw [min_eq_right hkk, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hkk))]
      ring
  have hfloor : |(k : ℝ) - k'| ≤ n * |s - t| + 1 := by
    have h1 : (k : ℝ) ≤ n * s := Nat.floor_le (by positivity)
    have h2 : (k' : ℝ) ≤ n * t := Nat.floor_le (by positivity)
    have h3 : n * s < k + 1 := Nat.lt_floor_add_one _
    have h4 : n * t < k' + 1 := Nat.lt_floor_add_one _
    have h5 : (n : ℝ) * (s - t) ≤ n * |s - t| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n)
    have h6 : (n : ℝ) * (t - s) ≤ n * |s - t| :=
      mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) (Nat.cast_nonneg n)
    rw [abs_le]
    constructor <;> nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : ∑ i : Fin n, 2 * (1 / (n : ℝ)) * (ia i * A + (ia i - ib i) ^ 2 * B) =
      2 * (1 / (n : ℝ)) * ((k : ℝ) * A + |(k : ℝ) - k'| * B) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsa,
      hdiff]
  rw [hsplit]
  have hkA : (k : ℝ) * A ≤ n * A := mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hA
  have hdB : |(k : ℝ) - k'| * B ≤ (n * |s - t| + 1) * B := mul_le_mul_of_nonneg_right hfloor hB
  have e1 : 2 * (1 / (n : ℝ)) * ((n : ℝ) * A + (n * |s - t| + 1) * B) =
      2 * A + 2 * (|s - t| + 1 / n) * B := by
    field_simp
  rw [← e1]
  gcongr

end Array

/-! ### Bracketing numbers of the array -/

section Bracketing

variable (P : Measure 𝒳)

/-- `∫ g dνₙ = ∑ᵢ ∫ g(i, ·) dP_{ni}` for `g` integrable with respect to `νₙ`. -/
theorem integral_arrayMeasure_of_integrable {m : ℕ} (Q : Fin m → Measure 𝒳)
    {g : Fin m × 𝒳 → ℝ} (hg : Measurable g) (hi : Integrable g (arrayMeasure Q)) :
    ∫ p, g p ∂arrayMeasure Q = ∑ i, ∫ y, g (i, y) ∂Q i := by
  have hi' := (integrable_finsetSum_measure (s := Finset.univ)).1 hi
  rw [arrayMeasure, integral_finsetSum_measure hi']
  exact Finset.sum_congr rfl fun i _ =>
    integral_map measurable_prodMk_left.aemeasurable hg.aestronglyMeasurable

omit [MeasurableSpace 𝒳] in
theorem abs_clamp_envelope_le {F : 𝒳 → ℝ} (hF0 : ∀ y, 0 ≤ F y) (u : 𝒳 → ℝ) (y : 𝒳) :
    |max (-F y) (min (u y) (F y))| ≤ F y := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith [hF0 y]) (min_le_right _ _)

/-- **Bracketing numbers of the array of Problem 2.12.3**: for `n ≥ 1`, `ε > 0`, a nonnegative
measurable envelope `F` with `PF² ≤ B²` (`B > 0`),
`N_[](2ε, 𝓩ₙ, L₂(νₙ)) ≤ N_[](ε, 𝓕, L₂(P)) (⌊4B²/ε²⌋ + 1)`, uniformly in `n`. An `L₂(P)` bracket
`[l, u]` for `f_a` is clipped to `[−F, F]`; the time indicators `1{i < k}` with `k` in a block
`[jL, jL + L − 1]`, `L = ⌊nε²/(4B²)⌋ + 1`, are bracketed by `1{i < jL}` (on which the bracket of
`f_a` is used) and `1{i < jL + L − 1}` (on which `[min(l, 0), max(u, 0)]` is used); at most
`⌊4B²/ε²⌋ + 1` blocks are needed. -/
theorem l2BracketingNumber_arrayClass_seqEmpArrayOf_le [IsProbabilityMeasure P]
    {f : S → 𝒳 → ℝ} {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P)
    (hF0 : ∀ y, 0 ≤ F y) (hfF : ∀ a y, |f a y| ≤ F y) {n : ℕ} (hn : 0 < n) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) (hFB : ∫ y, F y ^ 2 ∂P ≤ B ^ 2) :
    l2BracketingNumber (arrayMeasure fun _ : Fin n => P) (ENNReal.ofReal (2 * ε))
        (arrayClass (seqEmpArrayOf f n)) ≤
      l2BracketingNumber P (ENNReal.ofReal ε) (Set.range f) *
        ((⌊4 * B ^ 2 / ε ^ 2⌋₊ + 1 : ℕ) : ℕ∞) := by
  classical
  by_cases hN : l2BracketingNumber P (ENNReal.ofReal ε) (Set.range f) = ⊤
  · rw [hN, ENat.top_mul (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
    exact le_top
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top hN
  set N := (l2BracketingNumber P (ENNReal.ofReal ε) (Set.range f)).toNat
  set C := ⌊4 * B ^ 2 / ε ^ 2⌋₊ + 1
  set L := ⌊(n : ℝ) * ε ^ 2 / (4 * B ^ 2)⌋₊ + 1 with hLdef
  have hL : 0 < L := Nat.succ_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) ≤ (√(n : ℝ))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  set cl : (𝒳 → ℝ) → 𝒳 → ℝ := fun u y => max (-F y) (min (u y) (F y)) with hcldef
  have hclm : ∀ u, Measurable u → Measurable (cl u) := fun u hu =>
    hFm.neg.max (hu.min hFm)
  have hclF : ∀ u y, |cl u y| ≤ F y := fun u y => abs_clamp_envelope_le hF0 u y
  have hclmono : ∀ u v : 𝒳 → ℝ, u ≤ v → cl u ≤ cl v := fun u v huv y =>
    max_le_max le_rfl (min_le_min (huv y) le_rfl)
  have hclf : ∀ a y, cl (f a) y = f a y := fun a y => by
    have := abs_le.1 (hfF a y)
    simp only [hcldef]
    rw [min_eq_left this.2, max_eq_right this.1]
  -- the brackets
  set lo : Fin N → ℕ → Fin n × 𝒳 → ℝ := fun i₀ j p => (√(n : ℝ))⁻¹ *
    (if (p.1 : ℕ) < j * L then cl (b i₀).1 p.2
      else if (p.1 : ℕ) < j * L + L - 1 then min (cl (b i₀).1 p.2) 0 else 0) with hlodef
  set up : Fin N → ℕ → Fin n × 𝒳 → ℝ := fun i₀ j p => (√(n : ℝ))⁻¹ *
    (if (p.1 : ℕ) < j * L then cl (b i₀).2 p.2
      else if (p.1 : ℕ) < j * L + L - 1 then max (cl (b i₀).2 p.2) 0 else 0) with hupdef
  have hlm : ∀ i₀ j, Measurable (lo i₀ j) := fun i₀ j =>
    measurable_from_prod_countable_right fun i => by
      simp only [hlodef]
      by_cases h1 : (i : ℕ) < j * L
      · simp only [h1, ite_true]
        exact measurable_const.mul (hclm _ (hb.1 i₀).1.1)
      · by_cases h2 : (i : ℕ) < j * L + L - 1
        · simp only [h1, h2, ite_true, ite_false]
          exact measurable_const.mul ((hclm _ (hb.1 i₀).1.1).min measurable_const)
        · simp only [h1, h2, ite_false]
          exact measurable_const.mul (measurable_const)
  have hum : ∀ i₀ j, Measurable (up i₀ j) := fun i₀ j =>
    measurable_from_prod_countable_right fun i => by
      simp only [hupdef]
      by_cases h1 : (i : ℕ) < j * L
      · simp only [h1, ite_true]
        exact measurable_const.mul (hclm _ (hb.1 i₀).1.2.1)
      · by_cases h2 : (i : ℕ) < j * L + L - 1
        · simp only [h1, h2, ite_true, ite_false]
          exact measurable_const.mul ((hclm _ (hb.1 i₀).1.2.1).max measurable_const)
        · simp only [h1, h2, ite_false]
          exact measurable_const.mul (measurable_const)
  -- the dominating function
  have hGm : MemLp (fun p : Fin n × 𝒳 => (√(n : ℝ))⁻¹ * F p.2) 2
      (arrayMeasure fun _ : Fin n => P) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_arrayMeasure_inv_sqrt_mul hn P hFm]
    exact hF2.eLpNorm_lt_top
  have hlo_le : ∀ i₀ j p, |lo i₀ j p| ≤ (√(n : ℝ))⁻¹ * F p.2 := by
    intro i₀ j p
    simp only [hlodef]
    rw [abs_mul, abs_of_nonneg hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have h := hclF (b i₀).1 p.2
    split_ifs
    · exact h
    · rw [abs_le] at h ⊢
      constructor
      · exact le_min h.1 (by linarith [hF0 p.2])
      · exact (min_le_right _ _).trans (hF0 p.2)
    · simp [hF0 p.2]
  have hup_le : ∀ i₀ j p, |up i₀ j p| ≤ (√(n : ℝ))⁻¹ * F p.2 := by
    intro i₀ j p
    simp only [hupdef]
    rw [abs_mul, abs_of_nonneg hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have h := hclF (b i₀).2 p.2
    split_ifs
    · exact h
    · rw [abs_le] at h ⊢
      constructor
      · exact (by linarith [hF0 p.2] : -F p.2 ≤ 0).trans (le_max_right _ _)
      · exact max_le h.2 (hF0 p.2)
    · simp [hF0 p.2]
  have hloL : ∀ i₀ j, MemLp (lo i₀ j) 2 (arrayMeasure fun _ : Fin n => P) := fun i₀ j =>
    hGm.of_le (hlm i₀ j).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hlo_le i₀ j p).trans (le_abs_self _))
  have hupL : ∀ i₀ j, MemLp (up i₀ j) 2 (arrayMeasure fun _ : Fin n => P) := fun i₀ j =>
    hGm.of_le (hum i₀ j).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hup_le i₀ j p).trans (le_abs_self _))
  -- the size of a bracket
  have hsize : ∀ i₀ j, eLpNorm (up i₀ j - lo i₀ j) 2 (arrayMeasure fun _ : Fin n => P) <
      ENNReal.ofReal (2 * ε) := by
    intro i₀ j
    obtain ⟨⟨hl, hu, hLl, hLu⟩, hle, hs⟩ := hb.1 i₀
    have hX : ∫ y, ((b i₀).2 y - (b i₀).1 y) ^ 2 ∂P < ε ^ 2 := by
      have h := hs
      simp only [l2BracketSize] at h
      rw [eLpNorm_two_eq_ofReal_sqrt (hLu.sub hLl), ENNReal.ofReal_lt_ofReal_iff hε] at h
      have := (Real.sqrt_lt' hε).1 h
      simpa only [Pi.sub_apply] using this
    have hmem := (hupL i₀ j).sub (hloL i₀ j)
    rw [eLpNorm_two_eq_ofReal_sqrt hmem, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    rw [integral_arrayMeasure_of_integrable _ (((hum i₀ j).sub (hlm i₀ j)).pow_const 2)
      hmem.integrable_sq]
    -- each slice
    set X := ∫ y, ((b i₀).2 y - (b i₀).1 y) ^ 2 ∂P
    have hFF : Integrable (fun y => F y ^ 2) P := hF2.integrable_sq
    have hdiff2 : Integrable (fun y => ((b i₀).2 y - (b i₀).1 y) ^ 2) P :=
      (hLu.sub hLl).integrable_sq
    have hslice : ∀ i : Fin n, ∫ y, ((up i₀ j - lo i₀ j) (i, y)) ^ 2 ∂P ≤
        1 / (n : ℝ) * ((if (i : ℕ) < j * L then (1 : ℝ) else 0) * X +
          ((if (i : ℕ) < j * L + L - 1 then (1 : ℝ) else 0) -
            (if (i : ℕ) < j * L then (1 : ℝ) else 0)) * (4 * B ^ 2)) := by
      intro i
      have hcsq : ((√(n : ℝ))⁻¹) ^ 2 = 1 / (n : ℝ) := by
        rw [inv_pow, Real.sq_sqrt hn'.le, one_div]
      have hpt : ∀ y, ((up i₀ j - lo i₀ j) (i, y)) ^ 2 = 1 / (n : ℝ) *
          (if (i : ℕ) < j * L then (cl (b i₀).2 y - cl (b i₀).1 y) ^ 2
            else if (i : ℕ) < j * L + L - 1 then
              (max (cl (b i₀).2 y) 0 - min (cl (b i₀).1 y) 0) ^ 2 else 0) := by
        intro y
        simp only [Pi.sub_apply, hupdef, hlodef]
        rw [← mul_sub, mul_pow, hcsq]
        split_ifs <;> ring
      simp_rw [hpt]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases h1 : (i : ℕ) < j * L
      · have h2 : (i : ℕ) < j * L + L - 1 := by omega
        simp only [h1, h2, ite_true, one_mul, sub_self, zero_mul, add_zero]
        refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hdiff2
          (ae_of_all _ fun y => ?_)
        have := abs_clamp_sub_clamp_le (F y) ((b i₀).2 y) ((b i₀).1 y)
        simp only [hcldef]
        rw [← sq_abs, ← sq_abs ((b i₀).2 y - (b i₀).1 y)]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      · by_cases h2 : (i : ℕ) < j * L + L - 1
        · simp only [h1, h2, ite_true, ite_false, zero_mul, zero_add, sub_zero, one_mul]
          calc ∫ y, (max (cl (b i₀).2 y) 0 - min (cl (b i₀).1 y) 0) ^ 2 ∂P
              ≤ ∫ y, 4 * F y ^ 2 ∂P := by
                refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
                  (hFF.const_mul 4) (ae_of_all _ fun y => ?_)
                have hu' := abs_le.1 (hclF (b i₀).2 y)
                have hl' := abs_le.1 (hclF (b i₀).1 y)
                have e1 : 0 ≤ max (cl (b i₀).2 y) 0 - min (cl (b i₀).1 y) 0 := by
                  linarith [le_max_right (cl (b i₀).2 y) 0, min_le_right (cl (b i₀).1 y) 0]
                have e2 : max (cl (b i₀).2 y) 0 - min (cl (b i₀).1 y) 0 ≤ 2 * F y := by
                  have := max_le hu'.2 (hF0 y)
                  have := le_min hl'.1 (by linarith [hF0 y] : -F y ≤ 0)
                  linarith
                nlinarith
            _ = 4 * ∫ y, F y ^ 2 ∂P := integral_const_mul _ _
            _ ≤ 4 * B ^ 2 := by linarith
        · simp only [h1, h2, ite_false, sub_self, zero_mul, add_zero, integral_zero]
          exact le_rfl
    refine (Finset.sum_le_sum fun i _ => hslice i).trans_lt ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_sub_distrib, sum_fin_ite_lt, sum_fin_ite_lt]
    have hX0 : 0 ≤ X := integral_nonneg fun y => sq_nonneg _
    have hmin1 : ((min (j * L) n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right _ _
    have hmin2 : ((min (j * L + L - 1) n : ℕ) : ℝ) - ((min (j * L) n : ℕ) : ℝ) ≤ L - 1 := by
      have : min (j * L + L - 1) n - min (j * L) n ≤ L - 1 := by omega
      have h' : min (j * L) n ≤ min (j * L + L - 1) n := by omega
      rw [← Nat.cast_sub h']
      have := (Nat.cast_le (α := ℝ)).2 this
      rw [Nat.cast_sub (by omega : 1 ≤ L)] at this
      simpa using this
    have hLB : ((L : ℝ) - 1) * (4 * B ^ 2) ≤ n * ε ^ 2 := by
      have hfl := Nat.floor_le (show 0 ≤ (n : ℝ) * ε ^ 2 / (4 * B ^ 2) by positivity)
      have : (L : ℝ) - 1 = ⌊(n : ℝ) * ε ^ 2 / (4 * B ^ 2)⌋₊ := by
        simp only [hLdef]
        push_cast
        ring
      rw [this]
      calc (⌊(n : ℝ) * ε ^ 2 / (4 * B ^ 2)⌋₊ : ℝ) * (4 * B ^ 2)
          ≤ (n : ℝ) * ε ^ 2 / (4 * B ^ 2) * (4 * B ^ 2) := by gcongr
        _ = n * ε ^ 2 := by field_simp
    have hB2 : 0 ≤ 4 * B ^ 2 := by positivity
    calc 1 / (n : ℝ) * (((min (j * L) n : ℕ) : ℝ) * X +
          (((min (j * L + L - 1) n : ℕ) : ℝ) - ((min (j * L) n : ℕ) : ℝ)) * (4 * B ^ 2))
        ≤ 1 / (n : ℝ) * ((n : ℝ) * X + ((L : ℝ) - 1) * (4 * B ^ 2)) := by
          gcongr
      _ ≤ 1 / (n : ℝ) * ((n : ℝ) * X + n * ε ^ 2) := by gcongr
      _ = X + ε ^ 2 := by field_simp
      _ < (2 * ε) ^ 2 := by nlinarith
  -- the cover
  set br : Fin (N * C) → (Fin n × 𝒳 → ℝ) × (Fin n × 𝒳 → ℝ) := fun r =>
    (lo (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2,
      up (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) with hbrdef
  have hcover : IsBracketCover (L2Admissible (arrayMeasure fun _ : Fin n => P))
      (l2BracketSize (arrayMeasure fun _ : Fin n => P)) (ENNReal.ofReal (2 * ε))
      (arrayClass (seqEmpArrayOf f n)) br := by
    refine ⟨fun r => ⟨⟨hlm _ _, hum _ _, hloL _ _, hupL _ _⟩, fun p => ?_, hsize _ _⟩, ?_⟩
    · simp only [hbrdef, hlodef, hupdef]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      have hlu := hclmono _ _ (hb.1 (finProdFinEquiv.symm r).1).2.1 p.2
      split_ifs
      · exact hlu
      · exact (min_le_left _ _).trans (hlu.trans (le_max_left _ _))
      · exact le_rfl
    · rintro _ ⟨q, rfl⟩
      obtain ⟨i₀, hl, hu⟩ := hb.2 (f q.2) ⟨q.2, rfl⟩
      set k := ⌊(n : ℝ) * (q.1 : ℝ)⌋₊ with hkdef
      have hkn : k ≤ n := natFloor_mul_le q.1.2.2
      have hjC : k / L < C := by
        have h1 : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / L := Nat.cast_div_le
        have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
        have h2 : (n : ℝ) / L ≤ 4 * B ^ 2 / ε ^ 2 := by
          rw [div_le_div_iff₀ hLpos (by positivity)]
          have h3 : (n : ℝ) * ε ^ 2 / (4 * B ^ 2) < L := by
            simp only [hLdef]
            push_cast
            exact Nat.lt_floor_add_one _
          rw [div_lt_iff₀ (by positivity)] at h3
          nlinarith
        have h4 : n / L ≤ ⌊4 * B ^ 2 / ε ^ 2⌋₊ := Nat.le_floor (h1.trans h2)
        have h5 : k / L ≤ n / L := Nat.div_le_div_right hkn
        omega
      refine ⟨finProdFinEquiv (i₀, ⟨k / L, hjC⟩), ?_, ?_⟩
      · intro p
        simp only [hbrdef, Equiv.symm_apply_apply, hlodef, seqEmpArrayOf, seqEmpArray_apply]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have hfl := hclmono _ _ hl p.2
        rw [hclf] at hfl
        have ha : k / L * L ≤ k := Nat.div_mul_le_self k L
        have he : k ≤ k / L * L + L - 1 := by
          have := Nat.lt_div_mul_add (a := k) hL
          omega
        split_ifs <;> first
          | exact hfl
          | exact (min_le_left _ _).trans hfl
          | exact min_le_right _ _
          | exact le_rfl
          | omega
      · intro p
        simp only [hbrdef, Equiv.symm_apply_apply, hupdef, seqEmpArrayOf, seqEmpArray_apply]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have hfu := hclmono _ _ hu p.2
        rw [hclf] at hfu
        have ha : k / L * L ≤ k := Nat.div_mul_le_self k L
        have he : k ≤ k / L * L + L - 1 := by
          have := Nat.lt_div_mul_add (a := k) hL
          omega
        split_ifs <;> first
          | exact hfu
          | exact hfu.trans (le_max_left _ _)
          | exact le_max_right _ _
          | exact le_rfl
          | omega
  calc l2BracketingNumber (arrayMeasure fun _ : Fin n => P) (ENNReal.ofReal (2 * ε))
        (arrayClass (seqEmpArrayOf f n))
      ≤ ((N * C : ℕ) : ℕ∞) := iInf₂_le (N * C) ⟨br, hcover⟩
    _ = l2BracketingNumber P (ENNReal.ofReal ε) (Set.range f) * (C : ℕ∞) := by
        rw [Nat.cast_mul, ENat.natCast_toNat hN]

end Bracketing

/-! ### The bracketing integral of the array -/

section Integral

/-- `∫_{(0, δ]} φ → 0` as `δ ↓ 0` when `∫_{(0, 1]} φ < ∞`. -/
theorem tendsto_setLIntegral_Ioc_zero {φ : ℝ → ℝ≥0∞}
    (h : ∫⁻ x in Set.Ioc (0 : ℝ) 1, φ x ≠ ⊤) :
    Tendsto (fun δ : ℝ => ∫⁻ x in Set.Ioc 0 δ, φ x) (𝓝[>] 0) (𝓝 0) := by
  set g := (Set.Ioc (0 : ℝ) 1).indicator φ
  have hg : ∫⁻ t, g t ≠ ⊤ := by rwa [lintegral_indicator measurableSet_Ioc]
  have hs : Tendsto (fun δ : ℝ => volume (Set.Ioc (0 : ℝ) δ)) (𝓝[>] 0) (𝓝 0) := by
    simp only [Real.volume_Ioc, sub_zero]
    have : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    simpa using this
  have hlim := tendsto_setLIntegral_zero hg hs
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  exact Set.indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨ht.1, ht.2.trans hδ.2.le⟩) φ

/-- `√(1 + log NM) ≤ √(1 + log N) + √(1 + log M)`. -/
theorem entropyIntegrand_mul_le (N M : ℕ∞) :
    entropyIntegrand (N * M) ≤ entropyIntegrand N + entropyIntegrand M := by
  by_cases hN : N = ⊤
  · simp [entropyIntegrand, hN]
  by_cases hM : M = ⊤
  · simp [entropyIntegrand, hM]
  have hNM : N * M ≠ ⊤ := by
    rw [← ENat.natCast_toNat hN, ← ENat.natCast_toNat hM, ← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  rcases Nat.eq_zero_or_pos N.toNat with h0 | hNpos
  · have hN0 : N = 0 := by
      rw [← ENat.natCast_toNat hN, h0, Nat.cast_zero]
    rw [hN0, zero_mul]
    exact le_self_add
  rcases Nat.eq_zero_or_pos M.toNat with h0 | hMpos
  · have hM0 : M = 0 := by
      rw [← ENat.natCast_toNat hM, h0, Nat.cast_zero]
    rw [hM0, mul_zero]
    exact le_add_self
  simp only [entropyIntegrand, hN, hM, hNM, ite_false, ENat.toNat_mul]
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [Real.log_mul (by exact_mod_cast hNpos.ne') (by exact_mod_cast hMpos.ne')]
  have ha := Real.log_natCast_nonneg N.toNat
  have hb := Real.log_natCast_nonneg M.toNat
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + Real.log N.toNat by linarith)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + Real.log M.toNat by linarith)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + Real.log N.toNat))
    (Real.sqrt_nonneg (1 + Real.log M.toNat))]

/-- The entropy integral of the time blocks is finite: `∫₀¹ √(1 + log(⌊4B²/ε²⌋ + 1)) dε < ∞`. -/
theorem lintegral_entropyIntegrand_blocks_ne_top (B : ℝ) :
    ∫⁻ ε in Set.Ioc (0 : ℝ) 1,
      entropyIntegrand ((⌊4 * B ^ 2 / ε ^ 2⌋₊ + 1 : ℕ) : ℕ∞) ≠ ⊤ := by
  refine lintegral_entropyIntegrand_ne_top_of_le_div_sq (K := 4 * B ^ 2 + 1) fun ε hε => ?_
  refine ⟨ENat.natCast_ne_top _, ?_⟩
  rw [ENat.toNat_natCast]
  have hε0 : 0 < ε := hε.1
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε.2]
  have h1 : (⌊4 * B ^ 2 / ε ^ 2⌋₊ : ℝ) ≤ 4 * B ^ 2 / ε ^ 2 := Nat.floor_le (by positivity)
  have h2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  rw [add_div]
  linarith

variable (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- **The bracketing integral of the array** (toward Problem 2.12.3): for `n ≥ 1` and `δ > 0`,
`J_[](δ, 𝓩ₙ, L₂(νₙ)) ≤ 2 (J_[](δ/2, 𝓕, L₂(P)) + ∫₀^{δ/2} √(1 + log(⌊4B²/ε²⌋ + 1)) dε)`,
uniformly in `n` (`l2BracketingNumber_arrayClass_seqEmpArrayOf_le` and the substitution
`ε = 2s`). -/
theorem l2BracketingIntegral_arrayClass_seqEmpArrayOf_le {f : S → 𝒳 → ℝ} {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF2 : MemLp F 2 P) (hF0 : ∀ y, 0 ≤ F y)
    (hfF : ∀ a y, |f a y| ≤ F y) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B)
    (hFB : ∫ y, F y ^ 2 ∂P ≤ B ^ 2) (δ : ℝ) :
    l2BracketingIntegral (arrayMeasure fun _ : Fin n => P) δ (arrayClass (seqEmpArrayOf f n)) ≤
      ENNReal.ofReal 2 * (l2BracketingIntegral P (δ / 2) (Set.range f) +
        ∫⁻ ε in Set.Ioc 0 (δ / 2), entropyIntegrand ((⌊4 * B ^ 2 / ε ^ 2⌋₊ + 1 : ℕ) : ℕ∞)) := by
  unfold l2BracketingIntegral bracketingIntegral
  conv_lhs => rw [show δ = 2 * (δ / 2) by ring]
  rw [setLIntegral_Ioc_mul _ two_pos (δ / 2)]
  gcongr
  have hmeas : Measurable fun ε : ℝ => entropyIntegrand
      (bracketingNumber (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) (Set.range f)) :=
    (antitone_entropyIntegrand_bracketingNumber (Set.range f)).measurable
  rw [← lintegral_add_left hmeas]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  exact (entropyIntegrand_mono (l2BracketingNumber_arrayClass_seqEmpArrayOf_le P hFm hF2 hF0 hfF
    hn hs.1 hB hFB)).trans (entropyIntegrand_mul_le _ _)

end Integral

/-! ### Problem 2.12.3 -/

section Main

variable (P : Measure 𝒳)

/-- **The array process of Problem 2.12.3 in `ℓ^∞([0, 1] × S)`**:
`(s, a) ↦ ∑_{i<n} (Z_{ni}(xᵢ, (s, a)) − E Z_{ni}(·, (s, a)))` for the sample `x₀, …, x_{n−1}`,
with `Z_{ni}(y, (s, a)) = n^{-1/2} f_a(y) 1{i < ⌊ns⌋}`. Its paths are bounded by
`n^{-1/2} ∑ᵢ (|F(xᵢ)| + P|F|)` for an integrable envelope `F`. At a sample `x : ℕ → 𝒳` it is the
sequential empirical process `ℤₙ(s, f_a)` (`seqEmpArrayLInf_eq_seqEmpProc`). -/
noncomputable def seqEmpArrayLInf (f : S → 𝒳 → ℝ) {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hfF : ∀ a y, |f a y| ≤ F y) (n : ℕ) (x : Fin n → 𝒳) : LInf (Set.Icc (0 : ℝ) 1 × S) :=
  ⟨fun q => ∑ i, (seqEmpArrayOf f n i (x i) q - ∫ y, seqEmpArrayOf f n i y q ∂P),
    memℓp_infty_iff.2 ⟨∑ i : Fin n, ((√(n : ℝ))⁻¹ * |F (x i)| +
      (√(n : ℝ))⁻¹ * ∫ y, |F y| ∂P), by
      rintro _ ⟨q, rfl⟩
      show ‖∑ i, (seqEmpArrayOf f n i (x i) q - ∫ y, seqEmpArrayOf f n i y q ∂P)‖ ≤ _
      have hb : ∀ (i : Fin n) y, |seqEmpArrayOf f n i y q| ≤ (√(n : ℝ))⁻¹ * |F y| :=
        fun i y => abs_seqEmpArray_le i (fun z => (hfF q.2 z).trans (le_abs_self _)) _ y
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (abs_sub _ _).trans (add_le_add (hb i (x i)) ?_))
      calc |∫ y, seqEmpArrayOf f n i y q ∂P| ≤ ∫ y, |seqEmpArrayOf f n i y q| ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y, (√(n : ℝ))⁻¹ * |F y| ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
              (hFi.abs.const_mul _) (ae_of_all _ fun y => hb i y)
        _ = (√(n : ℝ))⁻¹ * ∫ y, |F y| ∂P := integral_const_mul _ _⟩⟩

theorem seqEmpArrayLInf_apply (f : S → 𝒳 → ℝ) {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hfF : ∀ a y, |f a y| ≤ F y) (n : ℕ) (x : Fin n → 𝒳) (q : Set.Icc (0 : ℝ) 1 × S) :
    seqEmpArrayLInf P f hFi hfF n x q =
      ∑ i, (seqEmpArrayOf f n i (x i) q - ∫ y, seqEmpArrayOf f n i y q ∂P) := rfl

/-- At the first `n` points of a sample `x : ℕ → 𝒳` the array process is the sequential
empirical process: `ℤₙ(s, f_a) = ∑ᵢ (Z_{ni}(xᵢ, (s, a)) − E Z_{ni})`
(`seqEmpProc_eq_sum_seqEmpArray`). -/
theorem seqEmpArrayLInf_eq_seqEmpProc (f : S → 𝒳 → ℝ) {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hfF : ∀ a y, |f a y| ≤ F y) (n : ℕ) (x : ℕ → 𝒳) (q : Set.Icc (0 : ℝ) 1 × S) :
    seqEmpArrayLInf P f hFi hfF n (fun i : Fin n => x i) q = seqEmpProc P n x q.1 (f q.2) :=
  (seqEmpProc_eq_sum_seqEmpArray P n x q.1.2.2 (f q.2)).symm

variable [IsProbabilityMeasure P]

/-- **Problem 2.12.3** (van der Vaart and Wellner (2023), p. 322): the sequential empirical
process through the bracketing central limit theorem for triangular arrays (Theorem 2.11.9).
Let `S` be a nonempty totally bounded pseudometric space and `a ↦ f_a` measurable functions with
a measurable envelope `F ∈ L₂(P)`, uniformly continuous into `L₂(P)`
(`P(f_a − f_b)² ≤ ε` when `d(a, b) < δ`), with finite bracketing integral
`J_[](1, {f_a}, L₂(P)) < ∞`. Then the array process `ℤₙ(s, f_a) = ∑ᵢ (Z_{ni} − E Z_{ni})`
(`seqEmpArrayLInf`) on `(𝒳ⁿ, Pⁿ)` converges weakly in `ℓ^∞([0, 1] × S)` to a tight Borel law
with centred Gaussian marginals of covariance `(s ∧ t)(Pf_af_b − Pf_aPf_b)` (the Kiefer–Müller
covariance), almost all of whose paths are uniformly continuous for the max of `|s − t|` and
`d(a, b)`.

Proof: Theorem 2.11.9 (`exists_weakConv_of_bracketing_of_lindeberg`) for the array
`Z_{ni}(y, (s, a)) = n^{-1/2} f_a(y) 1{i < ⌊ns⌋}` with envelope `n^{-1/2} |F|`: the Lindeberg
condition (`tendsto_sum_integral_indicator_sq_seqEmpArray`), the covariances
(`tendsto_sum_integral_cov_seqEmpArray`), the `L₂` modulus
(`sum_lintegral_sq_sub_seqEmpArray_le`) and the bracketing integrals
(`l2BracketingIntegral_arrayClass_seqEmpArrayOf_le`). -/
theorem exists_weakConv_seqEmpArray_of_bracketing [PseudoMetricSpace S] [Nonempty S]
    (hS : TotallyBounded (Set.univ : Set S)) {f : S → 𝒳 → ℝ} (hfm : ∀ a, Measurable (f a))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hfF : ∀ a y, |f a y| ≤ F y) (hF2 : MemLp F 2 P)
    (hρ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a b, dist a b < δ →
      ∫ y, (f a y - f b y) ^ 2 ∂P ≤ ε)
    (hJ : l2BracketingIntegral P 1 (Set.range f) ≠ ⊤) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × S)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × S)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (seqEmpArrayLInf P f (hF2.integrable one_le_two) hfF) atTop ν ∧
      (∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × S) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(multivariateGaussian 0 (Matrix.of fun j l =>
            kieferMullerCov P (c j).1 (c l).1 (f (c j).2) (f (c l).2)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    (abs_nonneg _).trans (hfF (Classical.arbitrary S) y)
  have hT : TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1 × S)) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t₁, ht₁, h₁⟩ := Metric.totallyBounded_iff.1
      (isCompact_univ.totallyBounded : TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1))) ε hε
    obtain ⟨t₂, ht₂, h₂⟩ := Metric.totallyBounded_iff.1 hS ε hε
    refine ⟨t₁ ×ˢ t₂, ht₁.prod ht₂, fun q _ => ?_⟩
    obtain ⟨y₁, hy₁, hq₁⟩ := Set.mem_iUnion₂.1 (h₁ (Set.mem_univ q.1))
    obtain ⟨y₂, hy₂, hq₂⟩ := Set.mem_iUnion₂.1 (h₂ (Set.mem_univ q.2))
    refine Set.mem_iUnion₂.2 ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hq₁ hq₂
  set B : ℝ := √(∫ y, F y ^ 2 ∂P) + 1 with hBdef
  have hB : 0 < B := by positivity
  have hFB : ∫ y, F y ^ 2 ∂P ≤ B ^ 2 := by
    have h0 : 0 ≤ ∫ y, F y ^ 2 ∂P := integral_nonneg fun y => sq_nonneg _
    have := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (∫ y, F y ^ 2 ∂P)]
  refine exists_weakConv_of_bracketing_of_lindeberg (𝒳 := fun _ => 𝒳) (m := fun n => n)
    (P := fun _ _ => P) (Z := seqEmpArrayOf f)
    (X := seqEmpArrayLInf P f (hF2.integrable one_le_two) hfF)
    (K := fun q q' => kieferMullerCov P q.1 q'.1 (f q.2) (f q'.2)) hT
    (fun n i q => measurable_seqEmpArray (hfm q.2) n i q.1)
    (fun n x q => seqEmpArrayLInf_apply P f _ hfF n x q)
    (fun n _ y => (√(n : ℝ))⁻¹ * |F y|)
    (fun n _ => (continuous_abs.measurable.comp hFm).const_mul _)
    (fun n _ => hF2.abs.const_mul _)
    (fun n i y q => abs_seqEmpArray_le i (fun z => (hfF q.2 z).trans (le_abs_self _)) _ y)
    (fun η hη => tendsto_sum_integral_indicator_sq_seqEmpArray hF2 hη)
    (fun δ _ hδp hδ0 => ?_) (fun δ _ hδp hδ0 => ?_) (fun q q' => ?_)
  · -- the `L₂` modulus
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hne
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
    obtain ⟨δ₁, hδ₁, hρ₁⟩ := hρ (η / 4) (by positivity)
    set c : ℝ := η / (8 * (B ^ 2 + 1))
    have hc : 0 < c := by positivity
    have hδ' : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.2 hδ0
    filter_upwards [hδ'.eventually (gt_mem_nhds (lt_min hδ₁ hc)),
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hc),
      eventually_gt_atTop 0] with n hn h1n hn0
    refine iSup_le fun q => iSup_le fun q' => iSup_le fun hqq' => ?_
    have hd := (Prod.dist_eq (x := q) (y := q')) ▸ hqq'
    have hst : |(q.1 : ℝ) - q'.1| < δ n := by
      rw [← Real.dist_eq, ← Subtype.dist_eq]
      exact lt_of_le_of_lt (le_max_left _ _) hd
    have hab : dist q.2 q'.2 < δ₁ :=
      lt_of_le_of_lt (le_max_right _ _) (hd.trans (lt_of_lt_of_le hn (min_le_left _ _)))
    refine (sum_lintegral_sq_sub_seqEmpArray_le P hn0 hF2 (hfm q.2) (hfm q'.2) (hfF q.2)
      (hfF q'.2) q.1.2.1 q.1.2.2 q'.1.2.1 q'.1.2.2).trans (le_trans ?_ hηε)
    refine ENNReal.ofReal_le_ofReal ?_
    have hI := hρ₁ q.2 q'.2 hab
    have hB0 : 0 ≤ ∫ y, F y ^ 2 ∂P := integral_nonneg fun y => sq_nonneg _
    have hsum : |(q.1 : ℝ) - q'.1| + 1 / n ≤ 2 * c := by
      have := lt_of_lt_of_le hn (min_le_right _ _)
      linarith
    have hcB : 2 * c * (∫ y, F y ^ 2 ∂P) ≤ η / 4 := by
      have : 2 * c * (B ^ 2 + 1) = η / 4 := by
        simp only [c]
        field_simp
        ring
      nlinarith
    nlinarith
  · -- the bracketing integrals
    have hδ2 : Tendsto (fun n => (δ n : ℝ) / 2) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (NNReal.tendsto_coe.2 hδ0).div_const 2
        simpa using this
      · exact half_pos (by exact_mod_cast hδp n)
    have hf := (tendsto_setLIntegral_Ioc_zero (φ := fun ε => entropyIntegrand
      (l2BracketingNumber P (ENNReal.ofReal ε) (Set.range f))) hJ).comp hδ2
    have hc := (tendsto_setLIntegral_Ioc_zero
      (lintegral_entropyIntegrand_blocks_ne_top B)).comp hδ2
    have hup := ENNReal.Tendsto.const_mul (hf.add hc) (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal 2)
    rw [add_zero, mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact l2BracketingIntegral_arrayClass_seqEmpArrayOf_le P hFm hF2 hF0 hfF hn hB hFB _
  · -- the covariances
    exact tendsto_sum_integral_cov_seqEmpArray P q.1.2.1 q.1.2.2 q'.1.2.1 (f q.2) (f q'.2)

/-- **Non-vacuity of Problem 2.12.3**: a single measurable square-integrable function `g`
(`S` a point) satisfies every hypothesis of `exists_weakConv_seqEmpArray_of_bracketing`
(`J_[](1, {g}, L₂(P)) ≤ 1`, `l2BracketingIntegral_singleton_le`). The conclusion is Donsker's
invariance principle for the partial-sum process `s ↦ n^{-1/2} ∑_{i < ⌊ns⌋} (g(Xᵢ) − Pg)`. -/
theorem exists_weakConv_seqEmpArray_of_bracketing_singleton {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg2 : MemLp g 2 P) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × Unit)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × Unit)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (seqEmpArrayLInf P (fun _ : Unit => g) (hg2.abs.integrable one_le_two)
          (fun _ _ => le_rfl)) atTop ν ∧
      (∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × Unit) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν =
          ∫ v, b v ∂(multivariateGaussian 0 (Matrix.of fun j l =>
            kieferMullerCov P (c j).1 (c l).1 g g))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hJ : l2BracketingIntegral P 1 (Set.range fun _ : Unit => g) ≠ ⊤ := by
    rw [Set.range_const]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (l2BracketingIntegral_singleton_le P hgm hg2 1)
  exact exists_weakConv_seqEmpArray_of_bracketing P Set.finite_univ.totallyBounded
    (fun _ => hgm) (continuous_abs.measurable.comp hgm) (fun _ _ => le_rfl) hg2.abs
    (fun ε hε => ⟨1, one_pos, fun a b _ => by simp [hε.le]⟩) hJ

end Main

end EmpiricalProcess
