/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Bracketing.Parametric

/-!
# Example 2.11.16: monotone processes

van der Vaart and Wellner (2023), §2.11.2, **Example 2.11.16** (pp. 305–306): if the sample
paths `t ↦ Z(t)` of a stochastic process indexed by `[a, b]` are nondecreasing and `E Z(a)² < ∞`,
`E Z(b)² < ∞`, then `Z` satisfies the central limit theorem in `ℓ^∞[a, b]`.

## Main declarations

* `exists_monotone_seq_cofinal`, `exists_antitone_seq_cofinal`: monotone sequences in a bounded
  set of reals that eventually exceed (fall below) every element.
* `exists_bracket_of_monotoneOn`: for a set `I ⊆ [a, b]` on which all increments have
  `E(Z(t) − Z(s))² ≤ h`, the pointwise infimum and supremum of `Z` over `I` are a measurable
  bracket of squared `L₂(P)`-size at most `h`.
* `l2BracketingNumber_monotoneOn_le`: `N_[](η, {Z(t) : t ∈ [a, b]}, L₂(P)) ≤ ⌊2V/η²⌋ + 1` with
  `V = E(Z(b) − Z(a))²`.
* `l2BracketingIntegral_one_ne_top_of_le_inv_sq`: bracketing numbers `O(η⁻²)` give a finite
  bracketing integral.
* `isDonsker_of_monotoneOn`: **Example 2.11.16**.

## Relation to the book

* The process is modelled as in the book's i.i.d. specialization of §2.11 (p. 303): `Z(y, t)` is
  a function of the observation `y ∼ P` (for instance the path itself, on a path space), and "`Z`
  satisfies the central limit theorem in `ℓ^∞[a, b]`" is the statement that the class
  `{y ↦ Z(y, t) : t ∈ [a, b]}` is `P`-Donsker (`IsDonsker`).
* The book derives the example from Theorem 2.11.9 with partitions independent of `n`; here the
  same brackets are fed into the bracketing central limit theorem for i.i.d. observations
  (Theorem 2.5.6, `isDonsker_of_l2Bracketing`), which is the i.i.d. case of Theorem 2.11.9.
* The brackets follow the book: with `W = Z(b) − Z(a)` and `F(t) = E Z(t) W` (the book takes
  `Z(a) = 0` and `F(t) = E Z(t) Z(b)`), `E(Z(t) − Z(s))² ≤ F(t) − F(s)` for `s ≤ t`; `[a, b]` is
  cut into the level sets `{t : ⌊(F(t) − F(a))/h⌋ = k}` of `F`, `h = η²/2`, and the bracket of a
  level set is formed by the infimum and the supremum of `Z` over it (in the book the partition
  points include the large jumps of `F`, and the brackets use left limits).
* **The sample paths need only be nondecreasing**: the book's cadlag assumption is not used.
  Measurability is assumed only of each `Z(·, t)`.
* **Real endpoints.** The book allows an interval `[a, b] ⊆ ℝ̄` of extended reals; here
  `a ≤ b` are real. The extended case (reduced to this one by an order isomorphism such as
  `arctan`) is not formalized.
* The bracketing numbers are `≤ 2V/η² + 1`, the book's "smaller than a constant times `1/ε²`".

## Non-vacuity

`isDonsker_indicator_Iic_example`: the class `{1{y ≤ t} : t ∈ [0, 1]}` under any law on `ℝ`
(the classical empirical distribution function; `Z(y, t) = 1{y ≤ t}` is nondecreasing in `t`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Pointwise

/-! ### Cofinal monotone sequences -/

/-- A nonempty set of reals bounded above contains a nondecreasing sequence that eventually
exceeds every element of the set (constant at the maximum if there is one). -/
theorem exists_monotone_seq_cofinal {I : Set ℝ} (hne : I.Nonempty) (hbdd : BddAbove I) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ n, u n ∈ I) ∧ ∀ t ∈ I, ∃ n, t ≤ u n := by
  by_cases hs : sSup I ∈ I
  · exact ⟨fun _ => sSup I, monotone_const, fun _ => hs, fun t ht => ⟨0, le_csSup hbdd ht⟩⟩
  obtain ⟨u, hu, htend, hmem⟩ := exists_seq_tendsto_sSup hne hbdd
  refine ⟨u, hu, hmem, fun t ht => ?_⟩
  have hlt : t < sSup I := lt_of_le_of_ne (le_csSup hbdd ht) fun h => hs (h ▸ ht)
  exact ((htend.eventually (lt_mem_nhds hlt)).exists).imp fun n hn => hn.le

/-- A nonempty set of reals bounded below contains a nonincreasing sequence that eventually falls
below every element of the set. -/
theorem exists_antitone_seq_cofinal {I : Set ℝ} (hne : I.Nonempty) (hbdd : BddBelow I) :
    ∃ l : ℕ → ℝ, Antitone l ∧ (∀ n, l n ∈ I) ∧ ∀ t ∈ I, ∃ n, l n ≤ t := by
  obtain ⟨u, hu, hmem, hcof⟩ := exists_monotone_seq_cofinal (I := -I) hne.neg hbdd.neg
  refine ⟨fun n => -u n, fun m n h => neg_le_neg (hu h), fun n => ?_, fun t ht => ?_⟩
  · have := hmem n
    rwa [Set.mem_neg] at this
  · obtain ⟨n, hn⟩ := hcof (-t) (by rwa [Set.mem_neg, neg_neg])
    exact ⟨n, by linarith⟩

/-! ### Finite bracketing integrals from `O(η⁻²)` bracketing numbers -/

section Integral

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- **Bracketing numbers of order `η⁻²` give a finite bracketing integral**: if
`N_[](η, 𝓕, L₂(P)) ≤ ⌊C/η²⌋ + 1` for `0 < η ≤ 1`, then `J_[](1, 𝓕, L₂(P)) < ∞`. -/
theorem l2BracketingIntegral_one_ne_top_of_le_inv_sq {𝓕 : Set (𝒳 → ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ η : ℝ, 0 < η → η ≤ 1 →
      l2BracketingNumber P (ENNReal.ofReal η) 𝓕 ≤ ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞)) :
    l2BracketingIntegral P 1 𝓕 ≠ ⊤ := by
  have hpt : ∀ η ∈ Ioc (0 : ℝ) 1,
      entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal η) 𝓕) ≤
        ENNReal.ofReal √(1 + C) + ENNReal.ofReal √2 * ENNReal.ofReal (η ^ (-(1 / 2 : ℝ))) := by
    rintro η ⟨hη0, hη1⟩
    refine (entropyIntegrand_mono (hN η hη0 hη1)).trans ?_
    simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
    have hη2 : 0 < η ^ 2 := by positivity
    have hfl : ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ (C + 1) / η ^ 2 := by
      push_cast
      have h1 := Nat.floor_le (div_nonneg hC hη2.le)
      have h2 : (1 : ℝ) ≤ 1 / η ^ 2 := by
        rw [le_div_iff₀ hη2]
        nlinarith
      calc (⌊C / η ^ 2⌋₊ : ℝ) + 1 ≤ C / η ^ 2 + 1 / η ^ 2 := by linarith
        _ = (C + 1) / η ^ 2 := by ring
    have hlog : Real.log ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ C + 2 / η := by
      have hpos : (0 : ℝ) < ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.log (C + 1) ≤ C := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < C + 1 by linarith)
        linarith
      have h2 : -Real.log η ≤ 1 / η := by
        have := Real.log_le_sub_one_of_pos (inv_pos.2 hη0)
        rw [Real.log_inv, ← one_div] at this
        linarith
      calc Real.log ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log ((C + 1) / η ^ 2) :=
            Real.log_le_log hpos hfl
        _ = Real.log (C + 1) - 2 * Real.log η := by
            rw [Real.log_div (by linarith) hη2.ne', Real.log_pow]
            push_cast
            ring
        _ ≤ C + 2 / η := by
            have h3 : 2 / η = 2 * (1 / η) := by ring
            linarith
    have hrpow : η ^ (-(1 / 2 : ℝ)) = (√η)⁻¹ := by
      rw [Real.rpow_neg hη0.le, ← Real.sqrt_eq_rpow]
    rw [hrpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hBη : √2 * (√η)⁻¹ = √(2 / η) := by
      rw [Real.sqrt_div' _ hη0.le, div_eq_mul_inv]
    rw [hBη]
    calc √(1 + Real.log ((⌊C / η ^ 2⌋₊ + 1 : ℕ) : ℝ)) ≤ √((1 + C) + 2 / η) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ √(1 + C) + √(2 / η) := sqrt_add_le_add_sqrt (by linarith) (by positivity)
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hpt)
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioc_rpow_neg_half zero_le_one]
  simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, Real.sqrt_one, mul_one,
    ENNReal.ofReal_one]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

end Integral

/-! ### Brackets for processes with nondecreasing paths -/

section Monotone

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {Z : 𝒳 → ℝ → ℝ} {a b : ℝ}

/-- **The bracket of a set of indices** (proof of Example 2.11.16, p. 306). Let the paths
`t ↦ Z(y, t)` be nondecreasing on `[a, b]`, each `Z(·, t)` measurable, and let `I ⊆ [a, b]` be
nonempty with `E(Z(t) − Z(s))² ≤ h` for all `s, t ∈ I`. Then `L = inf_{t ∈ I} Z(t)` and
`U = sup_{t ∈ I} Z(t)` (limits along monotone sequences in `I`) are measurable,
`Z(a) ≤ L ≤ Z(t) ≤ U ≤ Z(b)` for `t ∈ I`, and `E(U − L)² ≤ h` (Fatou). -/
theorem exists_bracket_of_monotoneOn (hZm : ∀ t, Measurable fun y => Z y t)
    (hmono : ∀ y, MonotoneOn (Z y) (Icc a b)) {I : Set ℝ} (hI : I ⊆ Icc a b) (hne : I.Nonempty)
    {h : ℝ} (hh : ∀ s ∈ I, ∀ t ∈ I, ∫⁻ y, ‖Z y t - Z y s‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal h) :
    ∃ L U : 𝒳 → ℝ, Measurable L ∧ Measurable U ∧ (∀ y, Z y a ≤ L y) ∧ (∀ y, U y ≤ Z y b) ∧
      (∀ t ∈ I, ∀ y, L y ≤ Z y t ∧ Z y t ≤ U y) ∧
      ∫⁻ y, ‖U y - L y‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal h := by
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := hne
    exact (hI ht).1.trans (hI ht).2
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨u, hu, huI, hucof⟩ := exists_monotone_seq_cofinal hne (bddAbove_Icc.mono hI)
  obtain ⟨l, hl, hlI, hlcof⟩ := exists_antitone_seq_cofinal hne (bddBelow_Icc.mono hI)
  have hZu : ∀ y, Monotone fun n => Z y (u n) := fun y m n hmn =>
    hmono y (hI (huI m)) (hI (huI n)) (hu hmn)
  have hZl : ∀ y, Antitone fun n => Z y (l n) := fun y m n hmn =>
    hmono y (hI (hlI n)) (hI (hlI m)) (hl hmn)
  have hZb : ∀ y n, Z y (u n) ≤ Z y b := fun y n => hmono y (hI (huI n)) hbI (hI (huI n)).2
  have hZa : ∀ y n, Z y a ≤ Z y (l n) := fun y n => hmono y haI (hI (hlI n)) (hI (hlI n)).1
  have hbddU : ∀ y, BddAbove (range fun n => Z y (u n)) := fun y =>
    ⟨Z y b, by rintro _ ⟨n, rfl⟩; exact hZb y n⟩
  have hbddL : ∀ y, BddBelow (range fun n => Z y (l n)) := fun y =>
    ⟨Z y a, by rintro _ ⟨n, rfl⟩; exact hZa y n⟩
  set U : 𝒳 → ℝ := fun y => ⨆ n, Z y (u n) with hUdef
  set L : 𝒳 → ℝ := fun y => ⨅ n, Z y (l n) with hLdef
  have hUt : ∀ y, Tendsto (fun n => Z y (u n)) atTop (𝓝 (U y)) := fun y =>
    tendsto_atTop_ciSup (hZu y) (hbddU y)
  have hLt : ∀ y, Tendsto (fun n => Z y (l n)) atTop (𝓝 (L y)) := fun y =>
    tendsto_atTop_ciInf (hZl y) (hbddL y)
  have hcov : ∀ t ∈ I, ∀ y, L y ≤ Z y t ∧ Z y t ≤ U y := by
    intro t ht y
    obtain ⟨n, hn⟩ := hucof t ht
    obtain ⟨m, hm⟩ := hlcof t ht
    exact ⟨(ciInf_le (hbddL y) m).trans (hmono y (hI (hlI m)) (hI ht) hm),
      (hmono y (hI ht) (hI (huI n)) hn).trans (le_ciSup (hbddU y) n)⟩
  refine ⟨L, U, Measurable.iInf fun n => hZm (l n), Measurable.iSup fun n => hZm (u n),
    fun y => le_ciInf fun n => hZa y n, fun y => ciSup_le fun n => hZb y n, hcov, ?_⟩
  -- Fatou along the sequences
  have hlim : ∀ y, Tendsto (fun n => ‖Z y (u n) - Z y (l n)‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (‖U y - L y‖ₑ ^ (2 : ℝ))) := fun y =>
    ((ENNReal.continuous_rpow_const.comp continuous_eNorm).tendsto _).comp
      ((hUt y).sub (hLt y))
  calc ∫⁻ y, ‖U y - L y‖ₑ ^ (2 : ℝ) ∂P
      = ∫⁻ y, liminf (fun n => ‖Z y (u n) - Z y (l n)‖ₑ ^ (2 : ℝ)) atTop ∂P := by
        refine lintegral_congr fun y => (hlim y).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ y, ‖Z y (u n) - Z y (l n)‖ₑ ^ (2 : ℝ) ∂P) atTop :=
        lintegral_liminf_le fun n => (((hZm _).sub (hZm _)).eNorm).pow_const _
    _ ≤ ENNReal.ofReal h := by
        refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
        obtain ⟨n, hn⟩ := hc.exists
        exact hn.trans (hh _ (hlI n) _ (huI n))

/-- **Bracketing numbers of a process with nondecreasing paths** (proof of Example 2.11.16,
p. 306): if the paths `t ↦ Z(y, t)` are nondecreasing on `[a, b]`, each `Z(·, t)` is measurable
and `Z(a), Z(b) ∈ L₂(P)`, then for every `η > 0`,
`N_[](η, {Z(·, t) : t ∈ [a, b]}, L₂(P)) ≤ ⌊2V/η²⌋ + 1` with `V = E(Z(b) − Z(a))²`. -/
theorem l2BracketingNumber_monotoneOn_le (hab : a ≤ b) (hZm : ∀ t, Measurable fun y => Z y t)
    (hmono : ∀ y, MonotoneOn (Z y) (Icc a b)) (ha : MemLp (fun y => Z y a) 2 P)
    (hb : MemLp (fun y => Z y b) 2 P) {η : ℝ} (hη : 0 < η) :
    l2BracketingNumber P (ENNReal.ofReal η) (range fun t : Icc a b => fun y => Z y t) ≤
      ((⌊2 * (∫ y, (Z y b - Z y a) ^ 2 ∂P) / η ^ 2⌋₊ + 1 : ℕ) : ℕ∞) := by
  classical
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  set W : 𝒳 → ℝ := fun y => Z y b - Z y a with hWdef
  have hAZ : ∀ t ∈ Icc a b, ∀ y, Z y a ≤ Z y t := fun t ht y => hmono y haI ht ht.1
  have hZB : ∀ t ∈ Icc a b, ∀ y, Z y t ≤ Z y b := fun t ht y => hmono y ht hbI ht.2
  have hW0 : ∀ y, 0 ≤ W y := fun y => sub_nonneg.2 (hAZ b hbI y)
  have hWL : MemLp W 2 P := hb.sub ha
  have hE : MemLp (fun y => ‖Z y a‖ + ‖Z y b‖) 2 P := ha.norm.add hb.norm
  have hle : ∀ (f : 𝒳 → ℝ), Measurable f → (∀ y, Z y a ≤ f y ∧ f y ≤ Z y b) → MemLp f 2 P := by
    intro f hf hfab
    refine hE.of_le hf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    obtain ⟨h1, h2⟩ := hfab y
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Z y a), abs_nonneg (Z y b)]
    · linarith [le_abs_self (Z y b), abs_nonneg (Z y a)]
  have hZ2 : ∀ t ∈ Icc a b, MemLp (fun y => Z y t) 2 P := fun t ht =>
    hle _ (hZm t) fun y => ⟨hAZ t ht y, hZB t ht y⟩
  -- `G(t) = E Z(t) W`
  set G : ℝ → ℝ := fun t => ∫ y, Z y t * W y ∂P with hGdef
  have hint : ∀ t ∈ Icc a b, Integrable (fun y => Z y t * W y) P := fun t ht =>
    (hZ2 t ht).integrable_mul hWL
  have hGsub : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      G t - G s = ∫ y, (Z y t - Z y s) * W y ∂P := by
    intro s hs t ht
    rw [hGdef, ← integral_sub (hint t ht) (hint s hs)]
    congr 1
    funext y
    ring
  -- `E(Z(t) − Z(s))² ≤ G(t) − G(s)` for `s ≤ t`
  have hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ∫⁻ y, ‖Z y t - Z y s‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (G t - G s) := by
    intro s hs t ht hst
    have hd0 : ∀ y, 0 ≤ Z y t - Z y s := fun y => sub_nonneg.2 (hmono y hs ht hst)
    have hdW : ∀ y, Z y t - Z y s ≤ W y := fun y => by
      have := hAZ s hs y; have := hZB t ht y; simp only [hWdef]; linarith
    have hi : Integrable (fun y => (Z y t - Z y s) * W y) P := by
      have := (hint t ht).sub (hint s hs)
      refine this.congr (ae_of_all _ fun y => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [hGsub s hs t ht, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y => mul_nonneg (hd0 y) (hW0 y))]
    refine lintegral_mono fun y => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hd0 y),
      ENNReal.ofReal_rpow_of_nonneg (hd0 y) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact mul_le_mul_of_nonneg_left (hdW y) (hd0 y)
  have hGmono : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → G s ≤ G t := by
    intro s hs t ht hst
    rw [← sub_nonneg, hGsub s hs t ht]
    exact integral_nonneg fun y => mul_nonneg (sub_nonneg.2 (hmono y hs ht hst)) (hW0 y)
  have hV : G b - G a = ∫ y, (Z y b - Z y a) ^ 2 ∂P := by
    rw [hGsub a haI b hbI]
    congr 1
    funext y
    simp only [hWdef]
    ring
  -- level sets of `G`
  set hh : ℝ := η ^ 2 / 2 with hhdef
  have hh0 : 0 < hh := by positivity
  set K : ℕ := ⌊2 * (∫ y, (Z y b - Z y a) ^ 2 ∂P) / η ^ 2⌋₊ with hKdef
  have hKeq : K = ⌊(G b - G a) / hh⌋₊ := by
    rw [hKdef, hV, hhdef]
    congr 1
    field_simp
  let lev : ℝ → ℕ := fun t => ⌊(G t - G a) / hh⌋₊
  let I : ℕ → Set ℝ := fun k => {t | t ∈ Icc a b ∧ lev t = k}
  have hlevel : ∀ k, ∀ s ∈ I k, ∀ t ∈ I k, G t - G s < hh := by
    rintro k s ⟨hs, hsk⟩ t ⟨ht, htk⟩
    have h1 : 0 ≤ (G s - G a) / hh := div_nonneg (sub_nonneg.2 (hGmono a haI s hs hs.1)) hh0.le
    have h2 : 0 ≤ (G t - G a) / hh := div_nonneg (sub_nonneg.2 (hGmono a haI t ht ht.1)) hh0.le
    have f1 := Nat.floor_le h1
    have f2 := Nat.lt_floor_add_one ((G t - G a) / hh)
    simp only [lev] at hsk htk
    rw [hsk] at f1
    rw [htk] at f2
    have : (G t - G a) / hh - (G s - G a) / hh < 1 := by linarith
    rw [← sub_div, div_lt_one hh0] at this
    linarith
  -- the brackets
  have hbr : ∀ k : ℕ, ∃ p : (𝒳 → ℝ) × (𝒳 → ℝ), L2Admissible P p.1 p.2 ∧ p.1 ≤ p.2 ∧
      l2BracketSize P p.1 p.2 < ENNReal.ofReal η ∧
      ∀ t ∈ I k, p.1 ≤ (fun y => Z y t) ∧ (fun y => Z y t) ≤ p.2 := by
    intro k
    rcases (I k).eq_empty_or_nonempty with hI | hI
    · refine ⟨((fun y => Z y a), (fun y => Z y a)), ⟨hZm a, hZm a, ha, ha⟩, le_rfl, ?_, ?_⟩
      · simp [l2BracketSize, hη]
      · intro t ht
        rw [hI] at ht
        exact absurd ht (Set.notMem_empty t)
    have hpair : ∀ s ∈ I k, ∀ t ∈ I k,
        ∫⁻ y, ‖Z y t - Z y s‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal hh := by
      intro s hs t ht
      rcases le_total s t with hst | hts
      · exact (hinc s hs.1 t ht.1 hst).trans
          (ENNReal.ofReal_le_ofReal (hlevel k s hs t ht).le)
      · have := (hinc t ht.1 s hs.1 hts).trans
          (ENNReal.ofReal_le_ofReal (hlevel k t ht s hs).le)
        simpa only [eNorm_sub_rev] using this
    obtain ⟨L, U, hLm, hUm, hAL, hUB, hcov, hsz⟩ :=
      exists_bracket_of_monotoneOn (P := P) hZm hmono (by exact fun t ht => ht.1) hI hpair
    obtain ⟨t₀, ht₀⟩ := hI
    have hLb : ∀ y, L y ≤ Z y b := fun y => (hcov t₀ ht₀ y).1.trans (hZB t₀ ht₀.1 y)
    have hUa : ∀ y, Z y a ≤ U y := fun y => (hAZ t₀ ht₀.1 y).trans (hcov t₀ ht₀ y).2
    refine ⟨(L, U), ⟨hLm, hUm, hle L hLm fun y => ⟨hAL y, hLb y⟩,
      hle U hUm fun y => ⟨hUa y, hUB y⟩⟩, fun y => (hcov t₀ ht₀ y).1.trans (hcov t₀ ht₀ y).2,
      ?_, fun t ht => ⟨fun y => (hcov t ht y).1, fun y => (hcov t ht y).2⟩⟩
    have hmeas : AEStronglyMeasurable (U - L) P := (hUm.sub hLm).aestronglyMeasurable
    simp only [l2BracketSize]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
    calc (∫⁻ y, ‖U y - L y‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal hh ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsz (by norm_num)
      _ = ENNReal.ofReal (√hh) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hh0.le (by norm_num), Real.sqrt_eq_rpow]
      _ < ENNReal.ofReal η := by
          refine (ENNReal.ofReal_lt_ofReal_iff hη).2 ?_
          rw [Real.sqrt_lt' hη, hhdef]
          nlinarith
  choose p hpadm hple hpsz hpcov using hbr
  unfold l2BracketingNumber bracketingNumber
  refine iInf₂_le (K + 1) ⟨fun i : Fin (K + 1) => p i, fun i => ⟨hpadm i, hple i, hpsz i⟩, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have hk : lev t ≤ K := by
    rw [hKeq]
    refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hh0.le)
    linarith [hGmono t ht b hbI ht.2]
  exact ⟨⟨lev t, Nat.lt_succ_of_le hk⟩, hpcov _ t ⟨ht, rfl⟩⟩

variable [IsProbabilityMeasure P]

/-- **Example 2.11.16 (monotone processes)** (van der Vaart and Wellner (2023), pp. 305–306):
let `Z(y, t)`, `t ∈ [a, b]`, be a process on the observation space with nondecreasing paths
`t ↦ Z(y, t)` on `[a, b]`, each `Z(·, t)` measurable, and `E Z(a)² < ∞`, `E Z(b)² < ∞`. Then
`{y ↦ Z(y, t) : t ∈ [a, b]}` is `P`-Donsker: for i.i.d. copies `Z₁, Z₂, …`,
`n^{-1/2} ∑ᵢ (Zᵢ − E Zᵢ)` converges in distribution in `ℓ^∞` of this class to a tight limit
(a Brownian bridge). Deviations: the book assumes cadlag paths, only monotonicity on `[a, b]` is
used; `a, b` are real (the book allows extended reals); the book argues through Theorem 2.11.9,
here through its i.i.d. case Theorem 2.5.6 (`isDonsker_of_l2Bracketing`) with the bracketing
bound `l2BracketingNumber_monotoneOn_le`. -/
theorem isDonsker_of_monotoneOn (hab : a ≤ b) (hZm : ∀ t, Measurable fun y => Z y t)
    (hmono : ∀ y, MonotoneOn (Z y) (Icc a b)) (ha : MemLp (fun y => Z y a) 2 P)
    (hb : MemLp (fun y => Z y b) 2 P) :
    IsDonsker P (range fun t : Icc a b => fun y => Z y t) := by
  have : Nonempty (range fun t : Icc a b => fun y => Z y t) :=
    ⟨⟨_, mem_range_self ⟨a, le_rfl, hab⟩⟩⟩
  refine isDonsker_of_l2Bracketing (by rintro _ ⟨t, rfl⟩; exact hZm t) ?_
  refine l2BracketingIntegral_one_ne_top_of_le_inv_sq (C := 2 * ∫ y, (Z y b - Z y a) ^ 2 ∂P)
    (by positivity) fun η hη _ => ?_
  exact l2BracketingNumber_monotoneOn_le hab hZm hmono ha hb hη

end Monotone

/-! ### Non-vacuity -/

/-- **Non-vacuity of Example 2.11.16** (`isDonsker_of_monotoneOn`): the class
`{1{y ≤ t} : t ∈ [0, 1]}` of indicators of half-lines is `P`-Donsker for every law `P` on `ℝ`
(the empirical distribution function on `[0, 1]`). -/
theorem isDonsker_indicator_Iic_example (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P (range fun t : Icc (0 : ℝ) 1 => fun y : ℝ => (Iic (t : ℝ)).indicator 1 y) := by
  have hbd : ∀ t, MemLp (fun y : ℝ => (Iic t).indicator (1 : ℝ → ℝ) y) 2 P := fun t =>
    MemLp.of_bound ((measurable_one.indicator measurableSet_Iic).aestronglyMeasurable) 1
      (ae_of_all _ fun y => by
        by_cases hy : y ∈ Iic t <;> simp [hy])
  refine isDonsker_of_monotoneOn (Z := fun y t => (Iic t).indicator 1 y) zero_le_one
    (fun t => measurable_one.indicator measurableSet_Iic) (fun y s _ t _ hst => ?_)
    (hbd 0) (hbd 1)
  by_cases hy : y ≤ s
  · simp [Set.indicator_of_mem (show y ∈ Iic s from hy),
      Set.indicator_of_mem (show y ∈ Iic t from hy.trans hst)]
  · simp only [Set.indicator_of_notMem (show y ∉ Iic s from hy)]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end EmpiricalProcess
