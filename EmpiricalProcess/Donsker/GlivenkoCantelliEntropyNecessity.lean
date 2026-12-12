/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable
import EmpiricalProcess.Donsker.GlivenkoCantelliSeparable
import EmpiricalProcess.Donsker.GlivenkoCantelliNecessity
import EmpiricalProcess.Donsker.GlivenkoCantelliReverseLimit

/-!
# The random entropy condition in mean (display (2.4.5)); Theorem 2.4.3 with `P* F < ∞`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
proof of Theorem 2.4.3 (pp. 186–188): if `‖ℙₙ − P‖*_𝓕 → 0` in probability, then for every
`ε, M > 0`

  (2.4.5)  `E* log N(ε, 𝓕_M, L₂(ℙₙ)) = o(n)`,  `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`.

This file proves (2.4.5) (and the same for `L₁(ℙₙ)`, which is the convergence in outer mean of
the entropy asserted in Theorem 2.4.3) for `P`-measurable classes, and Theorem 2.4.3 with the
book's envelope hypothesis `P* F < ∞` for a possibly non-measurable envelope `F`.

## Main definitions

* `logPackingRate r ε 𝓖 n x`: `n⁻¹ log D(ε, 𝓖, L_r(ℙₙ))` at the sample `x`, in `[0, ∞]`.

## Main results

* `ofReal_mul_sqrt_log_le_of_finset_sq_separated`,
  `ofReal_mul_sqrt_log_le_of_le_lpPackingNumber_truncClass`: Sudakov's inequality at a fixed
  sample for the `L₁(ℙₙ)` and `L₂(ℙₙ)` packing numbers of `𝓕_M`, for any envelope `F`.
* `exists_logPackingRate_truncClass_le`: `n⁻¹ log D(ε, 𝓕_M, L_r(ℙₙ)) ≤ C/n + κ E_ε ‖ℙₙ°‖_𝓕` at
  every sample, `r ∈ {1, 2}`.
* `tendsto_outerLIntegral_logPackingRate_of_tendsto`,
  `tendsto_measure_lpPackingNumber_of_tendsto`: from `E ‖ℙₙ°‖_𝓕 → 0` to the entropy condition
  in outer mean and in outer probability.
* `IsPMeasurableClass.tendsto_outerLIntegral_logPackingRate`: **display (2.4.5)** for
  `P`-measurable Glivenko–Cantelli classes with any real-valued envelope;
  `IsWeakGlivenkoCantelli.tendsto_outerLIntegral_logPackingRate`: under the weak
  Glivenko–Cantelli property and `P* F < ∞`, as in the book.
* `IsPMeasurableClass.hasRandomL1Entropy_truncClass_of_envelope`: necessity in Theorem 2.4.3
  for any real-valued envelope.
* `IsGlivenkoCantelli.iSup_abs_integral_ne_top`: a real-valued envelope forces `‖P‖_𝓕 < ∞`
  for a Glivenko–Cantelli class.
* `IsWeakGlivenkoCantelli.isGlivenkoCantelli_of_outerLIntegral_ne_top`: weak and almost sure
  Glivenko–Cantelli coincide under `P* F < ∞`, for any class.
* `IsPMeasurableClass.isGlivenkoCantelli_iff_hasRandomL1Entropy_of_outerLIntegral`,
  `IsPMeasurableClass.isWeakGlivenkoCantelli_iff_hasRandomL1Entropy_of_outerLIntegral`:
  **Theorem 2.4.3 with `P* F < ∞`** for a non-measurable envelope, through its measurable
  cover; `IsGlivenkoCantelli.tendsto_outerLIntegral_empiricalSup_of_outerLIntegral`: the
  convergence in outer mean of `‖ℙₙ − P‖_𝓕` in that setting.
* `exists_forall_ae_tendsto_of_outerLIntegral_ne_top`: **Lemma 2.4.6, last assertion, with
  `P* F < ∞`** for any class and a possibly non-measurable envelope.
* `isPointwiseMeasurable_range_indicator_Iic` and examples: non-vacuity with the half-lines
  under an arbitrary law on `ℝ`, including a non-measurable envelope `1 + 1_A`.

## Deviations from the book

* **Entropy numbers.** Packing numbers `D` replace covering numbers `N` (equivalent for every
  `ε`, since `N(ε) ≤ D(ε) ≤ N(ε/2)`, p. 147), and `M` ranges over `ℝ`.
* **Measurability for `ℙₙ`.** The library's `L_r(Q)` seminorm (`eLpNorm`) is `∞` for functions
  that are not `Q`-a.e. strongly measurable, while the book's `L_r(ℙₙ)` seminorm is the sample
  average. The results therefore assume the members of `𝓕_M` are `ℙₙ`-a.e. strongly measurable
  (automatic for measurable `F`, or when singletons are measurable,
  `aestronglyMeasurable_empiricalMeasure`); the version of Theorem 2.4.3 with a non-measurable
  envelope assumes measurable singletons.
* **Envelope.** Necessity and (2.4.5) hold for every real-valued envelope, with no
  measurability and without `P* F < ∞` (the book assumes `P* F < ∞`); the integrable envelope
  needed for the convergence in mean comes from Problem 2.4.1.
* **Proof of (2.4.5).** The book bounds `n⁻¹ log N(ε, 𝓕_M, L₂(ℙₙ))` by
  `√(n⁻¹ log (2M/ε)ⁿ) √(n⁻¹ log N(ε, 𝓕, L₂(ℙₙ)))` and applies Sudakov's inequality to `𝓕`.
  Here Sudakov's inequality is applied to separated subsets of `𝓕_M`, the Gaussian multipliers
  are truncated at a level `K` (contraction principle instead of Lemma 2.9.1), and optimizing
  `K` gives a bound linear in `E_ε ‖ℙₙ°‖_𝓕`; no volume bound is needed. (The book's volume
  bound `N(ε, 𝓕_M, L_∞(ℙₙ)) ≤ (2M/ε)ⁿ`, p. 187, holds only for `ε ≤ 2M`; `max(1, 2M/ε)ⁿ` is
  correct in general. This is harmless, since `log N` is nonincreasing in `ε`.)
* **Infinite packing numbers.** `logPackingRate` is `∞` where the packing number is infinite,
  so the convergence in outer mean includes its finiteness; the per-sample bound
  `exists_logPackingRate_truncClass_le` shows it is finite at every sample. Convergence in mean of
  `‖ℙₙ − P‖_𝓕` comes from the almost sure convergence by dominated convergence, not from the
  Hoffmann-Jørgensen inequality; the weak property is upgraded to the almost sure one through
  the reverse submartingale of Lemma 2.4.6.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Empirical norms of arbitrary functions -/

/-- `∫⁻ g dδₐ ≤ g(a)` for every `g`, measurable or not. -/
theorem lintegral_dirac_le_apply (a : 𝒳) (g : 𝒳 → ℝ≥0∞) :
    ∫⁻ y, g y ∂(Measure.dirac a) ≤ g a := by
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac a) g
  rw [heq, lintegral_dirac' a hm]
  exact hle a

/-- `∫⁻ g dℙₙ ≤ n⁻¹ ∑ g(xᵢ)` for every `g`, measurable or not. -/
theorem lintegral_empiricalMeasure_le {n : ℕ} (x : Fin n → 𝒳) (g : 𝒳 → ℝ≥0∞) :
    ∫⁻ y, g y ∂(empiricalMeasure x) ≤ (n : ℝ≥0∞)⁻¹ * ∑ i, g (x i) := by
  rw [empiricalMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  gcongr with i _
  exact lintegral_dirac_le_apply (x i) g

/-- When singletons are measurable, every function is almost everywhere strongly measurable
for an empirical measure. -/
theorem aestronglyMeasurable_empiricalMeasure [MeasurableSingletonClass 𝒳] {n : ℕ}
    (x : Fin n → 𝒳) (g : 𝒳 → ℝ) : AEStronglyMeasurable g (empiricalMeasure x) := by
  rw [empiricalMeasure, ← Measure.sum_fintype]
  exact (aestronglyMeasurable_sum_measure_iff.2 fun _ => aestronglyMeasurable_dirac).smul_measure _

/-- If the `L₁(ℙₙ)` norm of `g` exceeds `ε ≥ 0`, then `ε² < n⁻¹ ∑ g(xᵢ)²`. -/
theorem sq_lt_of_lt_eLpNorm_one {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳) {g : 𝒳 → ℝ} {ε : ℝ}
    (hg : AEStronglyMeasurable g (empiricalMeasure x)) (hε : 0 ≤ ε)
    (h : ENNReal.ofReal ε < eLpNorm g 1 (empiricalMeasure x)) :
    ε ^ 2 < (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : eLpNorm g 1 (empiricalMeasure x) ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, |g (x i)|) := by
    rw [eLpNorm_one_eq_lintegral_enorm hg]
    refine (lintegral_empiricalMeasure_le x _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hnR,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
    simp only [Real.enorm_eq_ofReal_abs]
  have h1 := (ENNReal.ofReal_lt_ofReal_iff'.1 (h.trans_le hle)).1
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |g (x i)|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
  calc ε ^ 2 < ((n : ℝ)⁻¹ * ∑ i, |g (x i)|) ^ 2 := pow_lt_pow_left₀ h1 hε two_ne_zero
    _ = ((n : ℝ)⁻¹) ^ 2 * (∑ i, |g (x i)|) ^ 2 := by ring
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * (n * ∑ i, g (x i) ^ 2) := by gcongr
    _ = (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 := by field_simp

/-- If the `L₂(ℙₙ)` norm of `g` exceeds `ε ≥ 0`, then `ε² < n⁻¹ ∑ g(xᵢ)²`. -/
theorem sq_lt_of_lt_eLpNorm_two {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳) {g : 𝒳 → ℝ} {ε : ℝ}
    (hg : AEStronglyMeasurable g (empiricalMeasure x)) (hε : 0 ≤ ε)
    (h : ENNReal.ofReal ε < eLpNorm g 2 (empiricalMeasure x)) :
    ε ^ 2 < (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set S : ℝ := (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 with hSdef
  have hS : 0 ≤ S := by positivity
  have hle : eLpNorm g 2 (empiricalMeasure x) ≤ ENNReal.ofReal S ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
    simp only [ENNReal.toReal_ofNat]
    gcongr
    refine (lintegral_empiricalMeasure_le x _).trans (le_of_eq ?_)
    rw [hSdef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hnR,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [ENNReal.ofReal_rpow_of_nonneg hS (by norm_num), ← Real.sqrt_eq_rpow] at hle
  have h1 := (ENNReal.ofReal_lt_ofReal_iff'.1 (h.trans_le hle)).1
  exact (Real.lt_sqrt hε).1 h1

/-- Separation in `L_r(ℙₙ)`, `r ∈ {1, 2}`, gives separation of the Euclidean sample values. -/
theorem sq_lt_of_lt_eLpNorm {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳) {r : ℝ≥0∞}
    (hr : r = 1 ∨ r = 2) {g : 𝒳 → ℝ} {ε : ℝ} (hg : AEStronglyMeasurable g (empiricalMeasure x))
    (hε : 0 ≤ ε)
    (h : ENNReal.ofReal ε < eLpNorm g r (empiricalMeasure x)) :
    ε ^ 2 < (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 := by
  rcases hr with rfl | rfl
  · exact sq_lt_of_lt_eLpNorm_one hn x hg hε h
  · exact sq_lt_of_lt_eLpNorm_two hn x hg hε h

/-! ### Sudakov's inequality for separated subsets of the truncated class -/

section Sudakov

open GaussianComparison GaussianApprox Real
open scoped Matrix

omit [MeasurableSpace 𝒳] in
/-- **Sudakov's inequality at a fixed sample for a Euclidean-separated subset of `𝓕_M`** (the
step "by Sudakov's inequality, Proposition A.2.6" of the proof of Theorem 2.4.3, p. 187). Let
`F` be any envelope of `𝓕` (no measurability), `x₁, …, xₙ` a sample (`n > 0`), `M ∈ ℝ`,
`ε ≥ 0`, `K > 0`, `m ≥ e √(2π)`, and `T ⊆ 𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}` with `m + 1` elements
whose pairwise empirical squared distances `n⁻¹ ∑ (g(xᵢ) − h(xᵢ))²` are at least `ε²`. Then
`c ε √(log (m / (e √(2π)))) ≤ √n (K E_ε ‖n⁻¹ ∑ εᵢ f(xᵢ)‖_𝓕 + (M ∨ 0) / (4K))` with
`c = (1 − e⁻¹)/√2`. -/
theorem ofReal_mul_sqrt_log_le_of_finset_sq_separated {n m : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ) {ε K : ℝ}
    (hε : 0 ≤ ε) (hK : 0 < K) (hm : Real.exp 1 * √(2 * π) ≤ m) {T : Finset (𝒳 → ℝ)}
    (hTsub : (T : Set (𝒳 → ℝ)) ⊆ truncClass 𝓕 F M) (hTcard : T.card = m + 1)
    (hTsep : (T : Set (𝒳 → ℝ)).Pairwise
      fun g h => ε ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (g (x i) - h (x i)) ^ 2) :
    ENNReal.ofReal ((1 - Real.exp (-1)) / √2 * ε *
        √(Real.log (m / (Real.exp 1 * √(2 * π))))) ≤
      ENNReal.ofReal √(n : ℝ) * (ENNReal.ofReal K *
        ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) +
          ENNReal.ofReal (max M 0 / (4 * K))) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set h : Fin (m + 1) → 𝒳 → ℝ := fun j => (T.equivFin.symm (Fin.cast hTcard.symm j) : 𝒳 → ℝ)
    with hhdef
  have hhT : ∀ j, h j ∈ T := fun j => (T.equivFin.symm (Fin.cast hTcard.symm j)).2
  have hhinj : Function.Injective h := fun j k hjk => by
    have := Subtype.val_injective hjk
    simpa using this
  choose f hf hfeq using fun j => hTsub (hhT j)
  set A' : Set 𝒳 := {z | F z ≤ M}
  set w : Fin n → ℝ := fun i => A'.indicator 1 (x i) with hwdef
  have hhw : ∀ j i, h j (x i) = w i * f j (x i) := fun j i => by
    rw [← hfeq j, hwdef]
    by_cases hz : x i ∈ A'
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  have hw : ∀ i, |w i| ≤ 1 := fun i => by
    by_cases hz : x i ∈ A'
    · simp [hwdef, indicator_of_mem hz]
    · simp [hwdef, indicator_of_notMem hz]
  have hB : ∀ j i, |w i * f j (x i)| ≤ max M 0 := fun j i => by
    by_cases hz : x i ∈ A'
    · simp only [hwdef, indicator_of_mem hz, Pi.one_apply, one_mul]
      exact ((hF _ (hf j) _).trans hz).trans (le_max_left _ _)
    · simp [hwdef, indicator_of_notMem hz]
  set A : Matrix (Fin (m + 1)) (Fin n) ℝ :=
    Matrix.of fun j i => (√(n : ℝ))⁻¹ * (w i * f j (x i)) with hAdef
  have hsep : ∀ j k, j ≠ k → ε ^ 2 ≤ ∑ i, (A j i - A k i) ^ 2 := by
    intro j k hjk
    have hle := hTsep (hhT j) (hhT k) (fun h' => hjk (hhinj h'))
    have hd : ∀ i, A j i - A k i = (√(n : ℝ))⁻¹ * (h j (x i) - h k (x i)) := fun i => by
      simp only [hAdef, Matrix.of_apply, hhw]; ring
    calc ε ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (h j (x i) - h k (x i)) ^ 2 := hle
      _ = ∑ i, ((√(n : ℝ))⁻¹ * (h j (x i) - h k (x i))) ^ 2 := by
          simp only [mul_pow, inv_pow, Real.sq_sqrt hnR.le, ← Finset.mul_sum]
      _ = ∑ i, (A j i - A k i) ^ 2 := by simp only [hd]
  have hsud := sudakov_minoration A hε hsep hm
  have hint := integrable_vmax_mulVec A
  have hgauss := lintegral_ofReal_vmax_mulVec_le hn x f hw hB hK
  calc ENNReal.ofReal ((1 - Real.exp (-1)) / √2 * ε *
        √(Real.log (m / (Real.exp 1 * √(2 * π)))))
      ≤ ENNReal.ofReal (∫ ξ, vmax (A *ᵥ ξ) ∂gaussPi (Fin n)) := ENNReal.ofReal_le_ofReal hsud
    _ ≤ ENNReal.ofReal (∫ ξ, max (vmax (A *ᵥ ξ)) 0 ∂gaussPi (Fin n)) :=
        ENNReal.ofReal_le_ofReal (integral_mono hint hint.pos_part fun ξ => le_max_left _ _)
    _ = ∫⁻ ξ, ENNReal.ofReal (max (vmax (A *ᵥ ξ)) 0) ∂gaussPi (Fin n) :=
        ofReal_integral_eq_lintegral_ofReal hint.pos_part
          (Eventually.of_forall fun _ => le_max_right _ _)
    _ = ∫⁻ ξ, ENNReal.ofReal (vmax (A *ᵥ ξ)) ∂gaussPi (Fin n) := lintegral_congr fun ξ => by
        rcases le_total (vmax (A *ᵥ ξ)) 0 with h0 | h0
        · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0]
        · rw [max_eq_left h0]
    _ ≤ _ := hgauss
    _ ≤ _ := by
        gcongr with e
        refine iSup_le fun j => ?_
        show _ ≤ ⨆ g ∈ 𝓕, ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * g (x i)‖ₑ
        refine le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) =>
          ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i) * g (x i)‖ₑ) (f j) (hf j) (le_of_eq ?_)
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- **Sudakov's inequality for the random `L_r` packing numbers of `𝓕_M`**, `r ∈ {1, 2}`, at a
fixed sample: if `D(ε, 𝓕_M, L_r(ℙₙ)) ≥ m + 1` with `m ≥ e √(2π)`, the bound of
`ofReal_mul_sqrt_log_le_of_finset_sq_separated` holds. The members of `𝓕_M` are assumed
almost everywhere strongly measurable for `ℙₙ` (the library's `L_r(ℙₙ)` seminorm is `∞` for
other functions); this holds when `F` and the members of `𝓕` are measurable, or when singletons
are measurable (`aestronglyMeasurable_empiricalMeasure`). -/
theorem ofReal_mul_sqrt_log_le_of_le_lpPackingNumber_truncClass {n m : ℕ} (hn : 0 < n)
    (x : Fin n → 𝒳) {r : ℝ≥0∞} (hr : r = 1 ∨ r = 2) {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ)
    (hmeas : ∀ g ∈ truncClass 𝓕 F M, AEStronglyMeasurable g (empiricalMeasure x)) {ε K : ℝ}
    (hε : 0 ≤ ε) (hK : 0 < K) (hm : Real.exp 1 * √(2 * π) ≤ m)
    (hD : ((m + 1 : ℕ) : ℕ∞) ≤
      lpPackingNumber r (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M)) :
    ENNReal.ofReal ((1 - Real.exp (-1)) / √2 * ε *
        √(Real.log (m / (Real.exp 1 * √(2 * π))))) ≤
      ENNReal.ofReal √(n : ℝ) * (ENNReal.ofReal K *
        ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) +
          ENNReal.ofReal (max M 0 / (4 * K))) := by
  obtain ⟨T, hTsub, hTsep, hTcard⟩ := exists_finset_separated_card_eq_of_le_lpPackingNumber hD
  refine ofReal_mul_sqrt_log_le_of_finset_sq_separated hn x hF M hε hK hm hTsub hTcard ?_
  intro g hg h hh hne
  have := sq_lt_of_lt_eLpNorm hn x hr ((hmeas g (hTsub hg)).sub (hmeas h (hTsub hh))) hε
    (hTsep hg hh hne)
  simpa only [Pi.sub_apply] using this.le

end Sudakov

/-! ### The logarithmic entropy bound at a fixed sample -/

/-- The normalized log packing number `n⁻¹ log D(ε, 𝓖, L_r(ℙₙ))` at the sample `x`, in `[0, ∞]`,
with value `∞` when the packing number is infinite. A bound on `logPackingRate` at a sample
thus includes the finiteness of the packing number there. -/
noncomputable def logPackingRate (r : ℝ≥0∞) (ε : ℝ) (𝓖 : Set (𝒳 → ℝ)) (n : ℕ)
    (x : Fin n → 𝒳) : ℝ≥0∞ :=
  if lpPackingNumber r (empiricalMeasure x) (ENNReal.ofReal ε) 𝓖 = ⊤ then ⊤ else
    ENNReal.ofReal ((n : ℝ)⁻¹ *
      Real.log (lpPackingNumber r (empiricalMeasure x) (ENNReal.ofReal ε) 𝓖).toNat)

open Real in
/-- The arithmetic behind the entropy bound: if every `m ≥ e √(2π)` with `m + 1 ≤ D` satisfies
`a √(log (m / (e √(2π)))) ≤ √n (K r + B / (4K))` for all `K > 0`, then `D` is finite and
`log D ≤ log 2 + log (e √(2π) + 2) + (B + 1) a⁻² (n r + 1)`. The choice
`K = √(B + 1) / (2 √(r + 1/n))` balances the two terms. -/
theorem log_toNat_le_of_forall_sudakov {n : ℕ} (hn : 0 < n) {D : ℕ∞} {a B r : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hr : 0 ≤ r)
    (h : ∀ m : ℕ, Real.exp 1 * √(2 * π) ≤ m → ((m + 1 : ℕ) : ℕ∞) ≤ D → ∀ K : ℝ, 0 < K →
      a * √(Real.log (m / (Real.exp 1 * √(2 * π)))) ≤ √(n : ℝ) * (K * r + B / (4 * K))) :
    D ≠ ⊤ ∧ Real.log D.toNat ≤
      Real.log 2 + Real.log (Real.exp 1 * √(2 * π) + 2) + (B + 1) / a ^ 2 * (n * r + 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set c₂ : ℝ := Real.exp 1 * √(2 * π) with hc₂def
  have hc₂ : 0 < c₂ := by positivity
  set X : ℝ := (B + 1) / a ^ 2 * (n * r + 1) with hXdef
  have hX : 0 ≤ X := by positivity
  -- the key bound `log (m / c₂) ≤ X`
  have key : ∀ m : ℕ, c₂ ≤ m → ((m + 1 : ℕ) : ℕ∞) ≤ D → Real.log (m / c₂) ≤ X := by
    intro m hm hD
    have hL : 0 ≤ Real.log (m / c₂) :=
      Real.log_nonneg ((one_le_div hc₂).2 hm)
    set u : ℝ := r + 1 / n with hudef
    have hu : 0 < u := by positivity
    set b : ℝ := B + 1 with hbdef
    have hb : 0 < b := by positivity
    set K : ℝ := √b / (2 * √u) with hKdef
    have hsu : 0 < √u := Real.sqrt_pos.2 hu
    have hsb : 0 < √b := Real.sqrt_pos.2 hb
    have hK : 0 < K := by positivity
    have h1 := h m hm hD K hK
    have h2 : K * r + B / (4 * K) ≤ √b * √u := by
      have e1 : K * u = √b * √u / 2 := by
        rw [hKdef]
        field_simp
        rw [Real.sq_sqrt hu.le]
      have e2 : b / (4 * K) = √b * √u / 2 := by
        rw [hKdef]
        field_simp
        rw [Real.sq_sqrt hb.le]
        ring
      have : K * r ≤ K * u := mul_le_mul_of_nonneg_left (by rw [hudef]; linarith [
        (by positivity : (0 : ℝ) ≤ 1 / n)]) hK.le
      have : B / (4 * K) ≤ b / (4 * K) := by gcongr; rw [hbdef]; linarith
      linarith
    have h3 : a * √(Real.log (m / c₂)) ≤ √(n : ℝ) * (√b * √u) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hnR.le, Real.sq_sqrt hb.le,
      Real.sq_sqrt hu.le] at h4
    rw [hXdef, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (n : ℝ) * u = n * r + 1 := by rw [hudef]; field_simp
    nlinarith [this]
  have hfin : D ≠ ⊤ := by
    intro htop
    -- an infinite packing number contradicts the key bound
    set m : ℕ := ⌈c₂ * Real.exp (X + 1)⌉₊ with hmdef
    have hm1 : c₂ * Real.exp (X + 1) ≤ m := Nat.le_ceil _
    have hexp : 1 ≤ Real.exp (X + 1) := Real.one_le_exp (by linarith)
    have hm : c₂ ≤ m := le_trans (le_mul_of_one_le_right hc₂.le hexp) hm1
    have hk := key m hm (by rw [htop]; exact le_top)
    have hge : X + 1 ≤ Real.log (m / c₂) := by
      rw [Real.le_log_iff_exp_le (div_pos (hc₂.trans_le hm) hc₂), le_div_iff₀ hc₂, mul_comm]
      exact hm1
    linarith
  refine ⟨hfin, ?_⟩
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.1 hfin
  · simp only [ENat.toNat_natCast]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogc : 0 ≤ Real.log (c₂ + 2) := Real.log_nonneg (by linarith)
    by_cases hd : (d : ℝ) ≤ c₂ + 2
    · rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp only [Nat.cast_zero, Real.log_zero]; linarith
      · have : Real.log d ≤ Real.log (c₂ + 2) :=
          Real.log_le_log (by exact_mod_cast hd0) hd
        linarith
    · push Not at hd
      have hd1 : 1 ≤ d := by
        have : (1 : ℝ) ≤ d := by linarith
        exact_mod_cast this
      set m : ℕ := d - 1 with hmdef
      have hmd : m + 1 = d := by omega
      have hmR : (m : ℝ) = d - 1 := by rw [hmdef, Nat.cast_sub hd1, Nat.cast_one]
      have hm : c₂ ≤ m := by rw [hmR]; linarith
      have hmpos : (0 : ℝ) < m := hc₂.trans_le hm
      have hk := key m hm (by rw [hmd])
      have hlogm : Real.log m = Real.log c₂ + Real.log (m / c₂) := by
        rw [Real.log_div hmpos.ne' hc₂.ne']; ring
      have hlogc' : Real.log c₂ ≤ Real.log (c₂ + 2) := Real.log_le_log hc₂ (by linarith)
      have hd2 : Real.log d ≤ Real.log 2 + Real.log m := by
        rw [← Real.log_mul (by norm_num) hmpos.ne']
        refine Real.log_le_log (by exact_mod_cast (show 0 < d by omega)) ?_
        rw [hmR] at *
        linarith
      linarith

omit [MeasurableSpace 𝒳] in
/-- The symmetrized mean `E_ε ‖n⁻¹ ∑ εᵢ δ_{xᵢ}‖_𝓕` is finite when `𝓕` has a real-valued
envelope. -/
theorem lintegral_symmetrizedSup_ne_top {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono fun e =>
    symmetrizedSup_le_of_abs_le hn (M := ∑ i, |F (x i)|) (fun f hf i => ?_) e).trans
      (by rw [lintegral_const, measure_univ, mul_one]))
  exact ((hF f hf (x i)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |F (x i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

open Real in
/-- **The entropy bound at a fixed sample** (the inequalities of the proof of (2.4.5), p. 187,
in the form used here). For `r ∈ {1, 2}`, a class `𝓕` with any envelope `F`, `M ∈ ℝ` and
`ε > 0`, there are constants `C, κ ≥ 0` such that for every `n > 0` and every sample `x` for
which the members of `𝓕_M` are `ℙₙ`-a.e. strongly measurable, `D(ε, 𝓕_M, L_r(ℙₙ))` is finite
and `n⁻¹ log D(ε, 𝓕_M, L_r(ℙₙ)) ≤ C / n + κ E_ε ‖n⁻¹ ∑ εᵢ δ_{xᵢ}‖_𝓕`.

The book bounds `n⁻¹ log N(ε, 𝓕_M, L₂(ℙₙ))` by the product of `√(n⁻¹ log (2M/ε)ⁿ)` and
`√(n⁻¹ log N(ε, 𝓕, L₂(ℙₙ)))` and applies Sudakov's inequality to `𝓕`. Here Sudakov's inequality
is applied to separated subsets of `𝓕_M` (`ofReal_mul_sqrt_log_le_of_le_lpPackingNumber_truncClass`)
and the multiplier truncation level `K` is optimized; this gives a bound linear in the
symmetrized mean, without the volume bound `(2M/ε)ⁿ`. -/
theorem exists_logPackingRate_truncClass_le {r : ℝ≥0∞} (hr : r = 1 ∨ r = 2)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 ≤ κ ∧ ∀ n : ℕ, 0 < n → ∀ x : Fin n → 𝒳,
      (∀ g ∈ truncClass 𝓕 F M, AEStronglyMeasurable g (empiricalMeasure x)) →
      lpPackingNumber r (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) ≠ ⊤ ∧
      logPackingRate r ε (truncClass 𝓕 F M) n x ≤ ENNReal.ofReal (C / n) +
        ENNReal.ofReal κ * ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) := by
  set c₁ : ℝ := (1 - Real.exp (-1)) / √2 with hc₁def
  have hc₁ : 0 < c₁ := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    rw [hc₁def]; exact div_pos (by linarith) (by positivity)
  set a : ℝ := c₁ * ε with hadef
  have ha : 0 < a := by positivity
  set B : ℝ := max M 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  set κ : ℝ := (B + 1) / a ^ 2 with hκdef
  have hκ : 0 ≤ κ := by positivity
  set C₀ : ℝ := Real.log 2 + Real.log (Real.exp 1 * √(2 * π) + 2) with hC₀def
  have hC₀ : 0 ≤ C₀ := by
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (Real.exp 1 * √(2 * π) + 2) :=
      Real.log_nonneg (by have : 0 ≤ Real.exp 1 * √(2 * π) := by positivity
                          linarith)
    linarith
  refine ⟨C₀ + κ, κ, by linarith, hκ, fun n hn x hmeas => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set R : ℝ≥0∞ := ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) with hRdef
  have hRtop : R ≠ ⊤ := lintegral_symmetrizedSup_ne_top hn x hF
  set ρ : ℝ := R.toReal with hρdef
  have hρ : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hRρ : R = ENNReal.ofReal ρ := (ENNReal.ofReal_toReal hRtop).symm
  have hsud : ∀ m : ℕ, Real.exp 1 * √(2 * π) ≤ m → ((m + 1 : ℕ) : ℕ∞) ≤
      lpPackingNumber r (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) →
      ∀ K : ℝ, 0 < K → a * √(Real.log (m / (Real.exp 1 * √(2 * π)))) ≤
        √(n : ℝ) * (K * ρ + B / (4 * K)) := by
    intro m hm hD K hK
    have h := ofReal_mul_sqrt_log_le_of_le_lpPackingNumber_truncClass hn x hr hF M hmeas
      hε.le hK hm hD
    rw [← hRdef, hRρ, ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
    rw [hadef]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  obtain ⟨hfin, hlog⟩ := log_toNat_le_of_forall_sudakov hn ha hB hρ hsud
  refine ⟨hfin, ?_⟩
  rw [hRρ, ← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_add (by positivity) (by positivity),
    logPackingRate, ite_eq_right hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hC₀def, ← hκdef] at hlog
  calc (n : ℝ)⁻¹ * Real.log (lpPackingNumber r (empiricalMeasure x) (ENNReal.ofReal ε)
        (truncClass 𝓕 F M)).toNat ≤ (n : ℝ)⁻¹ * (C₀ + κ * (n * ρ + 1)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (C₀ + κ) / n + κ * ρ := by field_simp; ring

/-! ### From the symmetrized means to the entropy, in outer mean and outer probability -/

/-- The outer integral is at most the integral of an almost everywhere measurable majorant. -/
theorem outerLIntegral_le_lintegral_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T U : Ω → ℝ≥0∞} (hU : AEMeasurable U μ)
    (h : ∀ ω, T ω ≤ U ω) : outerLIntegral μ T ≤ ∫⁻ ω, U ω ∂μ := by
  rw [outerLIntegral_eq_lintegral_measurableCover, lintegral_congr_ae hU.ae_eq_mk]
  refine lintegral_mono_ae (measurableCover_ae_le hU.measurable_mk ?_)
  filter_upwards [hU.ae_eq_mk] with ω hω
  exact (h ω).trans_eq hω

section Mean

variable (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- The majorant behind (2.4.5): under the hypotheses of
`tendsto_outerLIntegral_logPackingRate_of_tendsto`, `n⁻¹ log D(ε, 𝓕_M, L_r(ℙₙ))` has almost
everywhere measurable majorants whose means tend to zero, and the packing numbers are
finite. -/
theorem exists_majorant_logPackingRate_truncClass {r : ℝ≥0∞} (hr : r = 1 ∨ r = 2)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε)
    (hmeas : ∀ (n : ℕ) (x : Fin n → 𝒳), ∀ g ∈ truncClass 𝓕 F M,
      AEStronglyMeasurable g (empiricalMeasure x))
    (hRm : ∀ n, AEMeasurable (fun x => ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n))
      (Measure.pi fun _ : Fin n => P))
    (hR : Tendsto (fun n => ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0)) :
    ∃ U : ∀ n : ℕ, (Fin n → 𝒳) → ℝ≥0∞,
      (∀ n, AEMeasurable (U n) (Measure.pi fun _ : Fin n => P)) ∧
      (∀ n, 0 < n → ∀ x : Fin n → 𝒳,
        lpPackingNumber r (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) ≠ ⊤ ∧
        logPackingRate r ε (truncClass 𝓕 F M) n x ≤ U n x) ∧
      Tendsto (fun n => ∫⁻ x, U n x ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  obtain ⟨C, κ, hC, hκ, hbound⟩ := exists_logPackingRate_truncClass_le hr hF M hε
  refine ⟨fun n x => ENNReal.ofReal (C / n) +
      ENNReal.ofReal κ * ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n),
    fun n => aemeasurable_const.add ((hRm n).const_mul _),
    fun n hn x => hbound n hn x (hmeas n x), ?_⟩
  have hint : ∀ n, ∫⁻ x, (ENNReal.ofReal (C / n) +
      ENNReal.ofReal κ * ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n))
        ∂(Measure.pi fun _ : Fin n => P) = ENNReal.ofReal (C / n) + ENNReal.ofReal κ *
      ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
        ∂(Measure.pi fun _ : Fin n => P) := fun n => by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [hint]
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (C / n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
    rwa [ENNReal.ofReal_zero] at this
  have h2 := ENNReal.Tendsto.const_mul hR (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal κ)
  simpa using h1.add h2

/-- **Display (2.4.5) from the symmetrized means** (p. 187): for `r ∈ {1, 2}`, a class `𝓕` with
an envelope `F` (no measurability or integrability), `M ∈ ℝ` and `ε > 0`, if the members of
`𝓕_M` are `ℙₙ`-a.e. strongly measurable for every sample and
`E_X E_ε ‖n⁻¹ ∑ εᵢ δ_{Xᵢ}‖_𝓕 → 0` (with almost everywhere measurable inner means), then
`E* n⁻¹ log D(ε, 𝓕_M, L_r(ℙₙ)) → 0`, i.e. `E* log D(ε, 𝓕_M, L_r(ℙₙ)) = o(n)`. -/
theorem tendsto_outerLIntegral_logPackingRate_of_tendsto {r : ℝ≥0∞} (hr : r = 1 ∨ r = 2)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε)
    (hmeas : ∀ (n : ℕ) (x : Fin n → 𝒳), ∀ g ∈ truncClass 𝓕 F M,
      AEStronglyMeasurable g (empiricalMeasure x))
    (hRm : ∀ n, AEMeasurable (fun x => ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n))
      (Measure.pi fun _ : Fin n => P))
    (hR : Tendsto (fun n => ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0)) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (logPackingRate r ε (truncClass 𝓕 F M) n)) atTop (𝓝 0) := by
  obtain ⟨U, hUm, hle, hU⟩ :=
    exists_majorant_logPackingRate_truncClass P hr hF M hε hmeas hRm hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact outerLIntegral_le_lintegral_of_aemeasurable (hUm n) fun x => (hle n hn x).2

/-- **The random `L₁` entropy condition from the symmetrized means**: under the hypotheses of
`tendsto_outerLIntegral_logPackingRate_of_tendsto` with `r = 1`, `𝓕_M` satisfies the random
`L₁` entropy condition (`n⁻¹ log D(ε, 𝓕_M, L₁(ℙₙ)) → 0` in outer probability), for this `ε`
and every `δ > 0`. -/
theorem tendsto_measure_lpPackingNumber_of_tendsto {r : ℝ≥0∞} (hr : r = 1 ∨ r = 2)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε)
    (hmeas : ∀ (n : ℕ) (x : Fin n → 𝒳), ∀ g ∈ truncClass 𝓕 F M,
      AEStronglyMeasurable g (empiricalMeasure x))
    (hRm : ∀ n, AEMeasurable (fun x => ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n))
      (Measure.pi fun _ : Fin n => P))
    (hR : Tendsto (fun n => ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P) {x : Fin n → 𝒳 |
      ENNReal.ofReal (Real.exp (δ * n)) <
        (lpPackingNumber r (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) : ℝ≥0∞)})
      atTop (𝓝 0) := by
  obtain ⟨U, hUm, hle, hU⟩ :=
    exists_majorant_logPackingRate_truncClass P hr hF M hε hmeas hRm hR
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have hlim : Tendsto (fun n => (∫⁻ x, U n x ∂(Measure.pi fun _ : Fin n => P)) /
      ENNReal.ofReal δ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const hU (Or.inr hδ0)
    rwa [ENNReal.zero_div] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (measure_mono fun x hx => ?_).trans
    (meas_ge_le_lintegral_div (hUm n) hδ0 ENNReal.ofReal_ne_top)
  simp only [mem_ofPred_eq] at hx ⊢
  obtain ⟨hfin, hxU⟩ := hle n hn x
  refine le_trans ?_ hxU
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hd, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_lt_ofReal_iff'] at hx
  have hdpos : (0 : ℝ) < d := (Real.exp_pos _).trans hx.1
  have hlog : δ * n < Real.log d := (Real.lt_log_iff_exp_lt hdpos).2 hx.1
  rw [logPackingRate, ← hd, ite_eq_right (ENat.natCast_ne_top d), ENat.toNat_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div, le_div_iff₀ hnR]
  linarith

end Mean

/-! ### Modification on a null set -/

section NullModification

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

/-- Almost every sample of size `n` avoids a null set. -/
theorem ae_pi_forall_notMem {N : Set 𝒳} (hN : P N = 0) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), ∀ i, x i ∉ N := by
  refine ae_all_iff.2 fun i => ?_
  have : (Measure.pi fun _ : Fin n => P) (Function.eval i ⁻¹' N) = 0 :=
    Measure.pi_eval_preimage_null _ hN
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx
  exact hx

omit [MeasurableSpace 𝒳] in
/-- On a sample avoiding `N`, setting the members to zero on `N` does not change the symmetrized
supremum. -/
theorem symmetrizedSup_image_indicator_compl {N : Set 𝒳} {n : ℕ} {x : Fin n → 𝒳}
    (hx : ∀ i, x i ∉ N) (e : Fin n → Bool) :
    symmetrizedSup ((fun f => Nᶜ.indicator f) '' 𝓕) n (x, e) = symmetrizedSup 𝓕 n (x, e) := by
  unfold symmetrizedSup
  rw [iSup_image]
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    rw [indicator_of_mem (show x i ∈ Nᶜ from hx i)]

/-- Setting the members of a `P`-measurable class to zero on a measurable null set keeps it
`P`-measurable. -/
theorem IsPMeasurableClass.image_indicator_compl (h : IsPMeasurableClass P 𝓕) {N : Set 𝒳}
    (hNm : MeasurableSet N) (hN : P N = 0) :
    IsPMeasurableClass P ((fun f => Nᶜ.indicator f) '' 𝓕) := by
  refine ⟨?_, fun n e => (h.2 n e).congr ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (h.1 f hf).indicator hNm.compl
  · filter_upwards [ae_pi_forall_notMem hN n] with x hx
    rw [iSup_image]
    refine iSup_congr fun f => iSup_congr fun _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [indicator_of_mem (show x i ∈ Nᶜ from hx i)]

/-- The converse of `IsGlivenkoCantelli.image_indicator_compl`: if setting the members of a
class of integrable functions to zero on a null set gives a `P`-Glivenko–Cantelli class, then
the class itself is `P`-Glivenko–Cantelli. -/
theorem IsGlivenkoCantelli.of_image_indicator_compl (hint : ∀ f ∈ 𝓕, Integrable f P)
    {N : Set 𝒳} (hN : P N = 0)
    (hGC : IsGlivenkoCantelli P ((fun f => Nᶜ.indicator f) '' 𝓕)) : IsGlivenkoCantelli P 𝓕 := by
  obtain ⟨-, Δ, hΔm, hΔ, hae⟩ := hGC
  have hNc : ∀ᵐ z ∂P, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  have heq : ∀ f : 𝒳 → ℝ, Nᶜ.indicator f =ᵐ[P] f := fun f => by
    filter_upwards [hNc] with z hz
    exact indicator_of_mem (show z ∈ Nᶜ from hz) f
  refine isGlivenkoCantelli_of_ae_le hint hΔm ?_ hae
  filter_upwards [ae_forall_coord_of_ae hNc] with ω hω n
  refine (iSup₂_le fun f hf => ?_).trans (hΔ n ω)
  have hdev : empDev P canonSample n (Nᶜ.indicator f) ω = empDev P canonSample n f ω := by
    unfold empDev
    rw [integral_congr_ae (heq f)]
    congr 2
    exact Finset.sum_congr rfl fun i _ =>
      indicator_of_mem (show canonSample i ω ∈ Nᶜ from hω i) f
  rw [← hdev]
  exact le_iSup₂_of_le (f := fun g (_ : g ∈ (fun f => Nᶜ.indicator f) '' 𝓕) =>
    ENNReal.ofReal |empDev P canonSample n g ω|) (Nᶜ.indicator f) ⟨f, hf, rfl⟩ le_rfl

/-- Setting the members of a weak Glivenko–Cantelli class to zero on a null set keeps the weak
Glivenko–Cantelli property. -/
theorem IsWeakGlivenkoCantelli.image_indicator_compl (hW : IsWeakGlivenkoCantelli P 𝓕)
    {N : Set 𝒳} (hN : P N = 0) :
    IsWeakGlivenkoCantelli P ((fun f => Nᶜ.indicator f) '' 𝓕) := by
  have hNc : ∀ᵐ z ∂P, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  have heq : ∀ f : 𝒳 → ℝ, Nᶜ.indicator f =ᵐ[P] f := fun f => by
    filter_upwards [hNc] with z hz
    exact indicator_of_mem (show z ∈ Nᶜ from hz) f
  refine ⟨?_, fun t ht => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (integrable_congr (heq f)).2 (hW.1 f hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW.2 t ht)
    (fun _ => zero_le) fun n => measure_mono_ae ?_
  filter_upwards [ae_forall_coord_of_ae hNc] with ω hω hmem
  obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := hmem
  refine ⟨f, hf, ?_⟩
  have hdev : empDev P canonSample n (Nᶜ.indicator f) ω = empDev P canonSample n f ω := by
    unfold empDev
    rw [integral_congr_ae (heq f)]
    congr 2
    exact Finset.sum_congr rfl fun i _ =>
      indicator_of_mem (show canonSample i ω ∈ Nᶜ from hω i) f
  rwa [hdev] at hlt

/-- An envelope with finite outer integral, `P* F < ∞`, is dominated off a measurable null set by
a measurable, nonnegative, integrable function (its measurable cover, Lemma 1.2.1, p. 6). -/
theorem exists_integrable_le_of_outerLIntegral_ne_top {F : 𝒳 → ℝ}
    (hF : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) :
    ∃ E : 𝒳 → ℝ, Measurable E ∧ Integrable E P ∧ (∀ z, 0 ≤ E z) ∧
      ∃ N : Set 𝒳, MeasurableSet N ∧ P N = 0 ∧ ∀ z ∉ N, F z ≤ E z := by
  set H := measurableCover P fun z => ENNReal.ofReal (F z)
  have hHm : Measurable H := measurable_measurableCover P _
  have hHi : ∫⁻ x, H x ∂P < ∞ := by
    rw [← outerLIntegral_eq_lintegral_measurableCover]
    exact lt_top_iff_ne_top.2 hF
  refine ⟨fun z => (H z).toReal, hHm.ennreal_toReal, ?_, fun z => ENNReal.toReal_nonneg,
    {z | H z = ∞}, measurableSet_eq_fun hHm measurable_const, ?_, fun z hz => ?_⟩
  · refine ⟨hHm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hHi
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · exact measure_eq_zero_iff_ae_notMem.2 ((ae_lt_top hHm hHi.ne).mono fun z hz => hz.ne)
  · have hz' : H z ≠ ∞ := hz
    exact (ENNReal.ofReal_le_iff_le_toReal hz').1
      (le_measurableCover P (fun z => ENNReal.ofReal (F z)) z)

/-- **A real-valued envelope bounds the means of a Glivenko–Cantelli class**: if `𝓕` is
`P`-Glivenko–Cantelli and `|f| ≤ F` everywhere for a real-valued `F` (no measurability or
integrability), then `‖P‖_𝓕 = sup_{f ∈ 𝓕} |P f| < ∞`. By Problem 2.4.1 (p. 189),
`sup_f |f(x) − P f| < ∞` for almost every `x`, and `|P f| ≤ |f(x) − P f| + F(x)` at such `x`. -/
theorem IsGlivenkoCantelli.iSup_abs_integral_ne_top (hGC : IsGlivenkoCantelli P 𝓕)
    {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    (⨆ f ∈ 𝓕, ENNReal.ofReal |∫ z, f z ∂P|) ≠ ⊤ := by
  set h : 𝒳 → ℝ≥0∞ := fun x => ⨆ f ∈ 𝓕, ENNReal.ofReal |f x - ∫ z, f z ∂P|
  set H := measurableCover P h
  have hHm : Measurable H := measurable_measurableCover P h
  have hHi : ∫⁻ x, H x ∂P < ∞ := by
    rw [← outerLIntegral_eq_lintegral_measurableCover]
    exact hGC.outerLIntegral_iSup_abs_sub_lt_top
  have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨x, hx⟩ := (ae_lt_top hHm hHi.ne).exists
  refine ne_top_of_le_ne_top (ENNReal.add_lt_top.2 ⟨hx, ENNReal.ofReal_lt_top (r := F x)⟩).ne
    (iSup₂_le fun f hf => ?_)
  have h1 : ENNReal.ofReal |f x - ∫ z, f z ∂P| ≤ H x :=
    (le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) => ENNReal.ofReal |g x - ∫ z, g z ∂P|) f hf
      le_rfl).trans (le_measurableCover P h x)
  calc ENNReal.ofReal |∫ z, f z ∂P| ≤ ENNReal.ofReal (|f x - ∫ z, f z ∂P| + F x) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := abs_sub_abs_le_abs_sub (∫ z, f z ∂P) (f x)
        have h3 : |∫ z, f z ∂P - f x| = |f x - ∫ z, f z ∂P| := abs_sub_comm _ _
        have h4 := hF f hf x
        linarith
    _ ≤ ENNReal.ofReal |f x - ∫ z, f z ∂P| + ENNReal.ofReal (F x) := ENNReal.ofReal_add_le
    _ ≤ H x + ENNReal.ofReal (F x) := by gcongr

/-- **Weak and almost sure Glivenko–Cantelli coincide under `P* F < ∞`** (p. 187, through
Lemma 2.4.6), for every class with an envelope `F` with finite outer integral; neither the class
nor `F` need be measurable. The members are set to zero on the null set where the measurable
cover of `F` is infinite, which yields an integrable envelope everywhere
(`IsWeakGlivenkoCantelli.isGlivenkoCantelli_of_integrable`). -/
theorem IsWeakGlivenkoCantelli.isGlivenkoCantelli_of_outerLIntegral_ne_top
    (hW : IsWeakGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) : IsGlivenkoCantelli P 𝓕 := by
  obtain ⟨E, -, hEi, hE0, N, hNm, hN0, hFE⟩ := exists_integrable_le_of_outerLIntegral_ne_top hFo
  refine IsGlivenkoCantelli.of_image_indicator_compl hW.1 hN0 ?_
  refine (hW.image_indicator_compl hN0).isGlivenkoCantelli_of_integrable
    (hEi.indicator hNm.compl) ?_
  rintro _ ⟨f, hf, rfl⟩ z
  show |Nᶜ.indicator f z| ≤ Nᶜ.indicator E z
  by_cases hz : z ∈ N
  · rw [indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz),
      indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz), abs_zero]
  · rw [indicator_of_mem (show z ∈ Nᶜ from hz), indicator_of_mem (show z ∈ Nᶜ from hz)]
    exact (hF f hf z).trans (hFE z hz)

/-- `isGlivenkoCantelli_iff_isWeakGlivenkoCantelli_of_integrable` under `P* F < ∞`. -/
theorem isGlivenkoCantelli_iff_isWeakGlivenkoCantelli_of_outerLIntegral_ne_top {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) :
    IsGlivenkoCantelli P 𝓕 ↔ IsWeakGlivenkoCantelli P 𝓕 :=
  ⟨IsGlivenkoCantelli.isWeakGlivenkoCantelli,
    fun hW => hW.isGlivenkoCantelli_of_outerLIntegral_ne_top hF hFo⟩

end NullModification

/-! ### Display (2.4.5) and Theorem 2.4.3 for `P`-measurable classes -/

section PMeasurable

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

omit [IsProbabilityMeasure P] in
/-- Truncation by a measurable envelope keeps members measurable. -/
theorem measurable_of_mem_truncClass (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) {M : ℝ} {g : 𝒳 → ℝ}
    (hg : g ∈ truncClass 𝓕 F M) : Measurable g := by
  obtain ⟨f, hf, rfl⟩ := hg
  exact (h𝓕m f hf).indicator (measurableSet_le hFm measurable_const)

/-- The symmetrized empirical process of a `P`-measurable Glivenko–Cantelli class with a
real-valued envelope converges to zero in mean: `E_X E_ε ‖n⁻¹ ∑ εᵢ δ_{Xᵢ}‖_𝓕 → 0` (proof of
Theorem 2.4.3, p. 187). The envelope need not be measurable or integrable: Problem 2.4.1
(`IsGlivenkoCantelli.exists_integrable_envelope`, with `‖P‖_𝓕 < ∞` from
`IsGlivenkoCantelli.iSup_abs_integral_ne_top`) gives an integrable envelope off a null set, and
the members are set to zero on that null set. -/
theorem IsPMeasurableClass.tendsto_lintegral_symmetrizedSup_of_envelope
    (h : IsPMeasurableClass P 𝓕) (hGC : IsGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    Tendsto (fun n => ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  obtain ⟨E, -, hEi, -, N, hNm, hN0, hEN⟩ :=
    hGC.exists_integrable_envelope (hGC.iSup_abs_integral_ne_top hF)
  have hlim := (h.image_indicator_compl hNm hN0).tendsto_lintegral_symmetrizedSup
    (hGC.image_indicator_compl hN0) (hEi.indicator hNm.compl) (F := Nᶜ.indicator E) ?_
  · refine hlim.congr fun n => lintegral_congr_ae ?_
    filter_upwards [ae_pi_forall_notMem hN0 n] with x hx
    exact lintegral_congr fun e => symmetrizedSup_image_indicator_compl hx e
  · rintro _ ⟨f, hf, rfl⟩ z
    show |Nᶜ.indicator f z| ≤ Nᶜ.indicator E z
    by_cases hz : z ∈ N
    · rw [indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz),
        indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz), abs_zero]
    · rw [indicator_of_mem (show z ∈ Nᶜ from hz), indicator_of_mem (show z ∈ Nᶜ from hz)]
      exact hEN f hf z hz

/-- **Display (2.4.5)** (van der Vaart and Wellner 2023, p. 187): for a `P`-measurable
`P`-Glivenko–Cantelli class `𝓕` with a real-valued envelope `F`, every `M ∈ ℝ`, `ε > 0` and
`r ∈ {1, 2}`, `E* log D(ε, 𝓕_M, L_r(ℙₙ)) = o(n)`, i.e.
`E* n⁻¹ log D(ε, 𝓕_M, L_r(ℙₙ)) → 0`, with `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`. The case `r = 2` is
(2.4.5); the case `r = 1` is the book's "both convergences are also in outer mean" (p. 186) for
the entropy.

Deviations from the book: packing numbers `D` replace covering numbers `N` (equivalent for every
`ε`, p. 147); `M` ranges over `ℝ`; the hypothesis is the almost sure Glivenko–Cantelli property
(for the book's weak form see `IsWeakGlivenkoCantelli.tendsto_outerLIntegral_logPackingRate`);
the envelope need not be measurable or have `P* F < ∞`. The members of `𝓕_M` must be
`ℙₙ`-a.e. strongly measurable for every sample (`hmeas`), because the library's `L_r(ℙₙ)`
seminorm is `∞` for other functions; this holds when `F` is measurable
(`measurable_of_mem_truncClass`) and when singletons are measurable
(`aestronglyMeasurable_empiricalMeasure`). The proof follows the book (convergence in mean,
desymmetrization, Gaussian multipliers, Sudakov's inequality) but bounds the entropy of `𝓕_M`
directly (`exists_logPackingRate_truncClass_le`), without the volume bound `(2M/ε)ⁿ`. -/
theorem IsPMeasurableClass.tendsto_outerLIntegral_logPackingRate (h : IsPMeasurableClass P 𝓕)
    (hGC : IsGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    {r : ℝ≥0∞} (hr : r = 1 ∨ r = 2) (M : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ (n : ℕ) (x : Fin n → 𝒳), ∀ g ∈ truncClass 𝓕 F M,
      AEStronglyMeasurable g (empiricalMeasure x)) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (logPackingRate r ε (truncClass 𝓕 F M) n)) atTop (𝓝 0) :=
  tendsto_outerLIntegral_logPackingRate_of_tendsto P hr hF M hε hmeas
    (fun n => (h.aemeasurable_symmetrizedSup n).lintegral_prod_right')
    (h.tendsto_lintegral_symmetrizedSup_of_envelope hGC hF)

/-- **Display (2.4.5) with a measurable envelope**: `IsPMeasurableClass.tendsto_outerLIntegral_
logPackingRate` when `F` is measurable. -/
theorem IsPMeasurableClass.tendsto_outerLIntegral_logPackingRate_of_measurable
    (h : IsPMeasurableClass P 𝓕) (hGC : IsGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {r : ℝ≥0∞} (hr : r = 1 ∨ r = 2)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (logPackingRate r ε (truncClass 𝓕 F M) n)) atTop (𝓝 0) :=
  h.tendsto_outerLIntegral_logPackingRate hGC hF hr M hε fun _ _ _ hg =>
    (measurable_of_mem_truncClass h.1 hFm hg).aestronglyMeasurable

/-- **Display (2.4.5) under the weak Glivenko–Cantelli property** (p. 187, "convergence to zero
of `‖ℙₙ − P‖*_𝓕` in probability implies (2.4.5)"): as
`IsPMeasurableClass.tendsto_outerLIntegral_logPackingRate`, for a `P`-measurable class with
`‖ℙₙ − P‖*_𝓕 → 0` in outer probability and an envelope `F` with `P* F < ∞`, as in the book. -/
theorem IsWeakGlivenkoCantelli.tendsto_outerLIntegral_logPackingRate
    (h : IsPMeasurableClass P 𝓕) (hW : IsWeakGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) {r : ℝ≥0∞}
    (hr : r = 1 ∨ r = 2) (M : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ (n : ℕ) (x : Fin n → 𝒳), ∀ g ∈ truncClass 𝓕 F M,
      AEStronglyMeasurable g (empiricalMeasure x)) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (logPackingRate r ε (truncClass 𝓕 F M) n)) atTop (𝓝 0) :=
  h.tendsto_outerLIntegral_logPackingRate (hW.isGlivenkoCantelli_of_outerLIntegral_ne_top hF hFo)
    hF hr M hε hmeas

/-- **Theorem 2.4.3, necessity, with any real-valued envelope**: for a `P`-measurable
`P`-Glivenko–Cantelli class and every `M ∈ ℝ`, the truncated class `𝓕_M` satisfies the random
`L₁` entropy condition, for every envelope `F` for which the members of `𝓕_M` are `ℙₙ`-a.e.
strongly measurable (`hmeas`; e.g. measurable `F`, or measurable singletons). The book assumes
`P* F < ∞`; it is not needed for necessity. -/
theorem IsPMeasurableClass.hasRandomL1Entropy_truncClass_of_envelope
    (h : IsPMeasurableClass P 𝓕) (hGC : IsGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ)
    (hmeas : ∀ (n : ℕ) (x : Fin n → 𝒳), ∀ g ∈ truncClass 𝓕 F M,
      AEStronglyMeasurable g (empiricalMeasure x)) :
    HasRandomL1Entropy P (truncClass 𝓕 F M) := fun _ hε _ hδ =>
  tendsto_measure_lpPackingNumber_of_tendsto P (Or.inl rfl) hF M hε hmeas
    (fun n => (h.aemeasurable_symmetrizedSup n).lintegral_prod_right')
    (h.tendsto_lintegral_symmetrizedSup_of_envelope hGC hF) hδ

/-- A contraction onto a class does not increase packing numbers: if every member of `𝓑` is
`φ a` for some `a ∈ 𝓐` and `|φ a − φ a'| ≤ |a − a'|` pointwise on `𝓐`, then
`D(ε, 𝓑, L_r(Q)) ≤ D(ε, 𝓐, L_r(Q))`. -/
theorem lpPackingNumber_le_of_contraction {α : Type*} [MeasurableSpace α] {r : ℝ≥0∞}
    {Q : Measure α} {ε : ℝ≥0∞} {𝓐 𝓑 : Set (α → ℝ)} (φ : (α → ℝ) → (α → ℝ))
    (hsurj : ∀ b ∈ 𝓑, ∃ a ∈ 𝓐, φ a = b)
    (hcontr : ∀ a ∈ 𝓐, ∀ a' ∈ 𝓐, ∀ z, |φ a z - φ a' z| ≤ |a z - a' z|)
    (hm : ∀ a ∈ 𝓐, ∀ a' ∈ 𝓐, AEStronglyMeasurable (φ a - φ a') Q) :
    lpPackingNumber r Q ε 𝓑 ≤ lpPackingNumber r Q ε 𝓐 := by
  classical
  let ψ : (α → ℝ) → (α → ℝ) := fun b => if hb : ∃ a ∈ 𝓐, φ a = b then hb.choose else b
  have hψ : ∀ b ∈ 𝓑, ψ b ∈ 𝓐 ∧ φ (ψ b) = b := fun b hb => by
    simp only [ψ, hsurj b hb, ↓reduceDIte]
    exact (hsurj b hb).choose_spec
  refine lpPackingNumber_le_of_mapsTo ψ (fun b hb => (hψ b hb).1) fun b hb b' hb' hlt => ?_
  obtain ⟨ha, hφa⟩ := hψ b hb
  obtain ⟨ha', hφa'⟩ := hψ b' hb'
  refine hlt.trans_le ?_
  have hle := eLpNorm_mono (p := r) (μ := Q) (f := φ (ψ b) - φ (ψ b')) (g := ψ b - ψ b')
    (hm _ ha _ ha') fun z => by
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    exact hcontr _ ha _ ha' z
  rwa [hφa, hφa'] at hle

/-- **Theorem 2.4.3** (van der Vaart and Wellner 2023, p. 186) **with the book's envelope
hypothesis `P* F < ∞`**: let `𝓕` be `P`-measurable (Definition 2.3.3, p. 173) with an envelope
`F` (not necessarily measurable) such that `P* F < ∞`, and let `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`.
Then `𝓕` is `P`-Glivenko–Cantelli if and only if `n⁻¹ log D(ε, 𝓕_M, L₁(ℙₙ)) → 0` in outer
probability for every `ε > 0` and `M > 0`.

Sufficiency passes to the measurable cover `F*` of `F` (Lemma 1.2.1, p. 6): off the null set
`N = {F* = ∞}`, `F ≤ F*`, so `{F* ≤ M} ⊆ {F ≤ M}` and truncating at `F*` contracts the class
`𝓕_M`; the members are set to zero on `N`, which keeps `P`-measurability and the
Glivenko–Cantelli property, and sufficiency for the measurable integrable envelope `F* 1_{Nᶜ}`
applies (`IsPMeasurableClass.isGlivenkoCantelli_of_hasRandomL1Entropy`). Necessity is
`IsPMeasurableClass.hasRandomL1Entropy_truncClass_of_envelope`.

Deviations from the book: packing numbers replace covering numbers; the sample space has
measurable singletons, so that every function is a.e. strongly measurable for `ℙₙ` (the
library's `L₁(ℙₙ)` seminorm is `∞` for other functions, and `f 1{F ≤ M}` need not be
measurable). With a measurable `F` this is `IsPMeasurableClass.isGlivenkoCantelli_iff_
hasRandomL1Entropy`, which needs no assumption on singletons. -/
theorem IsPMeasurableClass.isGlivenkoCantelli_iff_hasRandomL1Entropy_of_outerLIntegral
    [MeasurableSingletonClass 𝒳] (h : IsPMeasurableClass P 𝓕) {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) :
    IsGlivenkoCantelli P 𝓕 ↔ ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M) := by
  refine ⟨fun hGC M _ => h.hasRandomL1Entropy_truncClass_of_envelope hGC hF M
    fun _ x _ _ => aestronglyMeasurable_empiricalMeasure x _, fun hent => ?_⟩
  obtain ⟨E, hEm, hEi, -, N, hNm, hN0, hFE⟩ := exists_integrable_le_of_outerLIntegral_ne_top hFo
  have hNc : ∀ᵐ z ∂P, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  set E' : 𝒳 → ℝ := Nᶜ.indicator E with hE'def
  have hE' : ∀ g ∈ (fun f => Nᶜ.indicator f) '' 𝓕, ∀ z, |g z| ≤ E' z := by
    rintro _ ⟨f, hf, rfl⟩ z
    show |Nᶜ.indicator f z| ≤ Nᶜ.indicator E z
    by_cases hz : z ∈ N
    · rw [indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz),
        indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz), abs_zero]
    · rw [indicator_of_mem (show z ∈ Nᶜ from hz), indicator_of_mem (show z ∈ Nᶜ from hz)]
      exact (hF f hf z).trans (hFE z hz)
  -- the truncations at `E'` are contractions of the truncations at `F`
  have hent' : ∀ M : ℝ, 0 < M →
      HasRandomL1Entropy P (truncClass ((fun f => Nᶜ.indicator f) '' 𝓕) E' M) := by
    intro M hM ε hε δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hent M hM ε hε δ hδ)
      (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq] at hx ⊢
    refine hx.trans_le (ENat.toENNReal_le.2 (lpPackingNumber_le_of_contraction
      (fun g => {z | E' z ≤ M}.indicator (Nᶜ.indicator g)) ?_ ?_
      fun _ _ _ _ => aestronglyMeasurable_empiricalMeasure x _))
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨{z | F z ≤ M}.indicator f, ⟨f, hf, rfl⟩, funext fun z => ?_⟩
      simp only [Set.indicator_apply, mem_ofPred_eq, hE'def]
      by_cases hz : z ∈ N
      · simp [hz]
      · by_cases hEz : E z ≤ M
        · simp [hz, hEz, (hFE z hz).trans hEz]
        · simp [hz, hEz]
    · intro a _ a' _ z
      show |{z | E' z ≤ M}.indicator (Nᶜ.indicator a) z -
        {z | E' z ≤ M}.indicator (Nᶜ.indicator a') z| ≤ |a z - a' z|
      by_cases h1 : z ∈ {z | E' z ≤ M}
      · rw [indicator_of_mem h1, indicator_of_mem h1]
        by_cases h2 : z ∈ Nᶜ
        · rw [indicator_of_mem h2, indicator_of_mem h2]
        · rw [indicator_of_notMem h2, indicator_of_notMem h2, sub_zero, abs_zero]
          exact abs_nonneg _
      · rw [indicator_of_notMem h1, indicator_of_notMem h1, sub_zero, abs_zero]
        exact abs_nonneg _
  have hGC' := (h.image_indicator_compl hNm hN0).isGlivenkoCantelli_of_hasRandomL1Entropy
    (hEm.indicator hNm.compl) (hEi.indicator hNm.compl) hE' hent'
  refine IsGlivenkoCantelli.of_image_indicator_compl (fun f hf => ?_) hN0 hGC'
  refine hEi.mono' (h.1 f hf).aestronglyMeasurable ?_
  filter_upwards [hNc] with z hz
  rw [Real.norm_eq_abs]
  exact (hF f hf z).trans (hFE z hz)

/-- **Theorem 2.4.3 with `P* F < ∞`, weak form** (as in the book's converse): under the
hypotheses of `IsPMeasurableClass.isGlivenkoCantelli_iff_hasRandomL1Entropy_of_outerLIntegral`,
`‖ℙₙ − P‖*_𝓕 → 0` in outer probability if and only if every `𝓕_M`, `M > 0`, satisfies the
random `L₁` entropy condition. -/
theorem IsPMeasurableClass.isWeakGlivenkoCantelli_iff_hasRandomL1Entropy_of_outerLIntegral
    [MeasurableSingletonClass 𝒳] (h : IsPMeasurableClass P 𝓕) {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) :
    IsWeakGlivenkoCantelli P 𝓕 ↔ ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M) := by
  rw [← isGlivenkoCantelli_iff_isWeakGlivenkoCantelli_of_outerLIntegral_ne_top hF hFo]
  exact h.isGlivenkoCantelli_iff_hasRandomL1Entropy_of_outerLIntegral hF hFo

/-- Outer integrals of almost everywhere equal maps agree (finite measure). -/
theorem outerLIntegral_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S T : Ω → ℝ≥0∞} (h : S =ᵐ[μ] T) :
    outerLIntegral μ S = outerLIntegral μ T := by
  rw [outerLIntegral_eq_lintegral_measurableCover, outerLIntegral_eq_lintegral_measurableCover]
  exact lintegral_congr_ae ((measurableCover_mono_ae h.le).antisymm
    (measurableCover_mono_ae h.symm.le))

/-- **"In that case both convergences are also in outer mean"** (Theorem 2.4.3, p. 186), with
`P* F < ∞`: for a `P`-measurable `P`-Glivenko–Cantelli class with an envelope `F` such that
`P* F < ∞`, `E* ‖ℙₙ − P‖_𝓕 → 0`; the entropy converges in outer mean by
`IsPMeasurableClass.tendsto_outerLIntegral_logPackingRate`. -/
theorem IsGlivenkoCantelli.tendsto_outerLIntegral_empiricalSup_of_outerLIntegral
    (hGC : IsGlivenkoCantelli P 𝓕) {F : 𝒳 → ℝ} (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n))
      atTop (𝓝 0) := by
  obtain ⟨E, -, hEi, -, N, hNm, hN0, hFE⟩ := exists_integrable_le_of_outerLIntegral_ne_top hFo
  have hNc : ∀ᵐ z ∂P, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have heq : ∀ f : 𝒳 → ℝ, Nᶜ.indicator f =ᵐ[P] f := fun f => by
    filter_upwards [hNc] with z hz
    exact indicator_of_mem (show z ∈ Nᶜ from hz) f
  have hGC' := hGC.image_indicator_compl hN0
  have hE' : ∀ g ∈ (fun f => Nᶜ.indicator f) '' 𝓕, ∀ z, |g z| ≤ Nᶜ.indicator E z := by
    rintro _ ⟨f, hf, rfl⟩ z
    show |Nᶜ.indicator f z| ≤ Nᶜ.indicator E z
    by_cases hz : z ∈ N
    · rw [indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz),
        indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz), abs_zero]
    · rw [indicator_of_mem (show z ∈ Nᶜ from hz), indicator_of_mem (show z ∈ Nᶜ from hz)]
      exact (hF f hf z).trans (hFE z hz)
  have hlim := (isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi hGC'.1
    (hEi.indicator hNm.compl) hE').1 hGC'
  refine hlim.congr fun n => outerLIntegral_congr_ae ?_
  filter_upwards [ae_pi_forall_notMem hN0 n] with x hx
  unfold empiricalSup
  rw [iSup_image]
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  rw [integral_congr_ae (heq f)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    rw [indicator_of_mem (show x i ∈ Nᶜ from hx i)]

end PMeasurable

/-! ### Non-vacuity -/

/-- **Non-vacuity of (2.4.5)**: the class `diracSpikes` (not pointwise measurable) is
`P`-measurable and Glivenko–Cantelli under the point mass at `0`, with the measurable envelope
`1`, so `E* n⁻¹ log D(ε, 𝓕_M, L₂(ℙₙ)) → 0`. -/
example (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => Measure.dirac (0 : ℝ))
      (logPackingRate 2 ε (truncClass diracSpikes (fun _ => 1) M) n)) atTop (𝓝 0) :=
  isPMeasurableClass_diracSpikes.tendsto_outerLIntegral_logPackingRate_of_measurable
    isGlivenkoCantelli_diracSpikes measurable_const
    (fun _ hf z => abs_le_one_of_mem_diracSpikes hf z)
    (Or.inr rfl) M hε

/-- **Non-vacuity of Theorem 2.4.3 with `P* F < ∞`**: for `diracSpikes` under the point mass at
`0`, with the envelope `1`, the hypotheses hold and the equivalence yields the random `L₁`
entropy condition from the Glivenko–Cantelli property. -/
example (M : ℝ) (hM : 0 < M) :
    HasRandomL1Entropy (Measure.dirac (0 : ℝ)) (truncClass diracSpikes (fun _ => 1) M) :=
  (isPMeasurableClass_diracSpikes.isGlivenkoCantelli_iff_hasRandomL1Entropy_of_outerLIntegral
    (F := fun _ => 1) (fun _ hf z => abs_le_one_of_mem_diracSpikes hf z)
    (by rw [outerLIntegral_of_measurable measurable_const]; simp)).1
    isGlivenkoCantelli_diracSpikes M hM

/-! ### Lemma 2.4.6, last assertion, with `P* F < ∞` -/

section Cover

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

/-- **Lemma 2.4.6, last assertion, with the book's envelope hypothesis** (p. 188): for any class
`𝓕` (members not necessarily measurable) with an envelope `F` (not necessarily measurable) such
that `P* F < ∞`, there is a constant `c < ∞` such that every sequence of versions `V n` of the
measurable covers `‖ℙₙ − P‖*_𝓕` on `(𝒳^∞, P^∞)` converges almost surely to `c`. Off the null
set `N` where the measurable cover of `F` is infinite, `F` is dominated by an integrable `E`
(`exists_integrable_le_of_outerLIntegral_ne_top`); setting the members to zero on `N` changes
`‖ℙₙ − P‖_𝓕` only on a null set, and `exists_forall_ae_tendsto_of_ae_eq_measurableCover`
applies to the modified class with the envelope `E 1_{Nᶜ}`. -/
theorem exists_forall_ae_tendsto_of_outerLIntegral_ne_top {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ V : ℕ → (ℕ → 𝒳) → ℝ≥0∞,
      (∀ n, V n =ᵐ[canonLaw P] measurableCover (canonLaw P) (canonEmpiricalSup P 𝓕 n)) →
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => V n ω) atTop (𝓝 c) := by
  obtain ⟨E, -, hEi, -, N, hNm, hN0, hFE⟩ := exists_integrable_le_of_outerLIntegral_ne_top hFo
  have hNc : ∀ᵐ z ∂P, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have heq : ∀ f : 𝒳 → ℝ, Nᶜ.indicator f =ᵐ[P] f := fun f => by
    filter_upwards [hNc] with z hz
    exact indicator_of_mem (show z ∈ Nᶜ from hz) f
  have hE' : ∀ g ∈ (fun f => Nᶜ.indicator f) '' 𝓕, ∀ z, |g z| ≤ Nᶜ.indicator E z := by
    rintro _ ⟨f, hf, rfl⟩ z
    show |Nᶜ.indicator f z| ≤ Nᶜ.indicator E z
    by_cases hz : z ∈ N
    · rw [indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz),
        indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz), abs_zero]
    · rw [indicator_of_mem (show z ∈ Nᶜ from hz), indicator_of_mem (show z ∈ Nᶜ from hz)]
      exact (hF f hf z).trans (hFE z hz)
  obtain ⟨c, hc, hlim⟩ := exists_forall_ae_tendsto_of_ae_eq_measurableCover
    (𝓕 := (fun f => Nᶜ.indicator f) '' 𝓕) (hEi.indicator hNm.compl) hE'
  refine ⟨c, hc, fun V hV => hlim V fun n => (hV n).trans ?_⟩
  have hST : canonEmpiricalSup P 𝓕 n =ᵐ[canonLaw P]
      canonEmpiricalSup P ((fun f => Nᶜ.indicator f) '' 𝓕) n := by
    filter_upwards [ae_forall_coord_of_ae hNc] with ω hω
    unfold canonEmpiricalSup
    rw [iSup_image]
    refine iSup_congr fun f => iSup_congr fun _ => ?_
    have hdev : empDev P canonSample n (Nᶜ.indicator f) ω = empDev P canonSample n f ω := by
      unfold empDev
      rw [integral_congr_ae (heq f)]
      congr 2
      exact Finset.sum_congr rfl fun i _ =>
        indicator_of_mem (show canonSample i ω ∈ Nᶜ from hω i) f
    rw [hdev]
  exact (measurableCover_mono_ae hST.le).antisymm (measurableCover_mono_ae hST.symm.le)

end Cover

/-! ### Non-vacuity with half-lines -/

/-- The half-lines `{1_{(−∞, t]} : t ∈ ℝ}` form a pointwise measurable class (approximated by
the rational half-lines from the right). -/
theorem isPointwiseMeasurable_range_indicator_Iic :
    IsPointwiseMeasurable (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) := by
  refine ⟨?_, range fun q : ℚ => (Iic (q : ℝ)).indicator (1 : ℝ → ℝ), ?_,
    countable_range _, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact measurable_const.indicator measurableSet_Iic
  · rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · rintro _ ⟨t, rfl⟩
    have hq : ∀ m : ℕ, ∃ q : ℚ, t < q ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) := fun m =>
      exists_rat_btwn (lt_add_of_pos_right t (by positivity))
    choose q hq1 hq2 using hq
    refine ⟨fun m => (Iic (q m : ℝ)).indicator 1, fun m => ⟨q m, rfl⟩, fun z => ?_⟩
    show Tendsto (fun m => (Iic (q m : ℝ)).indicator (1 : ℝ → ℝ) z) atTop
      (𝓝 ((Iic t).indicator (1 : ℝ → ℝ) z))
    by_cases hz : z ≤ t
    · have : ∀ m, (Iic (q m : ℝ)).indicator (1 : ℝ → ℝ) z = 1 := fun m =>
        indicator_of_mem (show z ∈ Iic (q m : ℝ) from hz.trans (hq1 m).le) _
      simp only [this, indicator_of_mem (show z ∈ Iic t from hz), Pi.one_apply]
      exact tendsto_const_nhds
    · push Not at hz
      rw [indicator_of_notMem (show z ∉ Iic t from not_le.2 hz)]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) := by
        gcongr
      have : (q m : ℝ) < z := by linarith [hq2 m]
      rw [indicator_of_notMem (show z ∉ Iic (q m : ℝ) from not_le.2 this)]

theorem abs_le_one_of_mem_range_indicator_Iic {f : ℝ → ℝ}
    (hf : f ∈ range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) (z : ℝ) : |f z| ≤ 1 := by
  obtain ⟨t, rfl⟩ := hf
  by_cases hz : z ∈ Iic t
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

/-- **Non-vacuity of (2.4.5) with growing entropy**: for the half-lines under any law `P` on `ℝ`
(classical Glivenko–Cantelli theorem, `isGlivenkoCantelli_Iic`), with the envelope `1`,
`E* n⁻¹ log D(ε, 𝓕_M, L₂(ℙₙ)) → 0`; here `D` can grow with `n` (for `ε < 1/2`, `M ≥ 1` and a
continuous `P`). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (logPackingRate 2 ε (truncClass (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ))
        (fun _ => 1) M) n)) atTop (𝓝 0) :=
  (isPointwiseMeasurable_range_indicator_Iic.isPMeasurableClass P
    ).tendsto_outerLIntegral_logPackingRate_of_measurable (isGlivenkoCantelli_Iic P)
    measurable_const (fun _ hf z => abs_le_one_of_mem_range_indicator_Iic hf z) (Or.inr rfl) M hε

/-- **Non-vacuity of the weak form of (2.4.5)**: the half-lines under any law on `ℝ` are weak
Glivenko–Cantelli and the envelope `1` has `P* 1 < ∞`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (logPackingRate 1 ε (truncClass (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ))
        (fun _ => 1) M) n)) atTop (𝓝 0) :=
  IsWeakGlivenkoCantelli.tendsto_outerLIntegral_logPackingRate
    (isPointwiseMeasurable_range_indicator_Iic.isPMeasurableClass P)
    (isGlivenkoCantelli_Iic P).isWeakGlivenkoCantelli
    (fun _ hf z => abs_le_one_of_mem_range_indicator_Iic hf z)
    (by rw [outerLIntegral_of_measurable measurable_const]; simp) (Or.inl rfl) M hε
    fun _ x _ _ => aestronglyMeasurable_empiricalMeasure x _

/-- **Non-vacuity of Theorem 2.4.3 with a possibly non-measurable envelope**: for the half-lines
under any law on `ℝ` and an arbitrary set `A ⊆ ℝ` (measurable or not), the envelope
`F = 1 + 1_A` satisfies `P* F ≤ 2 < ∞`, and the truncations `𝓕_M` at `F` satisfy the random
`L₁` entropy condition. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (A : Set ℝ) (M : ℝ) (hM : 0 < M) :
    HasRandomL1Entropy P (truncClass (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ))
      (fun z => 1 + A.indicator 1 z) M) := by
  have hF : ∀ f ∈ range (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), ∀ z,
      |f z| ≤ 1 + A.indicator 1 z := fun f hf z =>
    (abs_le_one_of_mem_range_indicator_Iic hf z).trans
      (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => zero_le_one) z))
  have hFo : outerLIntegral P (fun z => ENNReal.ofReal (1 + A.indicator 1 z)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal 2 ∂P) ?_
      (outerLIntegral_le_lintegral measurable_const fun z => ENNReal.ofReal_le_ofReal ?_)
    · rw [lintegral_const]; simp
    · have : A.indicator (1 : ℝ → ℝ) z ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) z
      linarith
  exact ((isPointwiseMeasurable_range_indicator_Iic.isPMeasurableClass P
    ).isGlivenkoCantelli_iff_hasRandomL1Entropy_of_outerLIntegral hF hFo).1
    (isGlivenkoCantelli_Iic P) M hM

end EmpiricalProcess
