/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliReverse
import EmpiricalProcess.Statistics.Poissonization

/-!
# Theorem 2.8.1: the uniform Glivenko–Cantelli theorem; Proposition A.5.1

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8.1,
Theorem 2.8.1 (p. 258, proof pp. 258–259), and Appendix A.5, Proposition A.5.1 (p. 626).

The underlying laws form an arbitrary family `P : ι → Measure 𝒳` of probability measures (the
book's class `𝒫`). A class `𝓕` is **Glivenko–Cantelli uniformly in `P`** (p. 257) if for every
`ε > 0`, `sup_P P*(sup_{m ≥ n} ‖ℙ_m − P‖_𝓕 > ε) → 0` as `n → ∞`, the probability being taken
on the canonical sequence space `(𝒳^∞, P^∞)` (`canonLaw`), with `‖ℙ_m − P‖_𝓕` the supremum
`canonEmpiricalSup`.

## Main results

* `eventually_lintegral_empiricalSup_le_of_l1Entropy`: **uniform Glivenko–Cantelli in mean**
  under the hypotheses of Theorem 2.8.1: for a countable class of measurable functions with a
  measurable envelope `F` that is uniformly integrable (`lim_M sup_P P F 1{F > M} = 0`) and the
  entropy condition `sup_{x ∈ 𝒳ⁿ} log D(ε ‖F‖_{ℙₙ,1}, 𝓕, L₁(ℙₙ)) = o(n)` for every `ε > 0`,
  `sup_P E_P ‖ℙₙ − P‖_𝓕 → 0`.
* `eventually_measure_exists_le_canonEmpiricalSup_of_lintegral`: uniform convergence in mean
  implies the uniform almost sure form `sup_P P(∃ m ≥ n, ‖ℙ_m − P‖_𝓕 ≥ ε) → 0`, by Doob's
  maximal inequality for the reverse submartingale `‖ℙ_m − P‖_𝓕` (Lemma 2.4.6). The inequality
  `ε P(∃ m ≥ n, ‖ℙ_m − P‖_𝓕 ≥ ε) ≤ E ‖ℙₙ − P‖_𝓕` is the same for every `P`, so uniformity in
  mean transfers.
* `eventually_measure_le_iSup_canonEmpiricalSup_of_l1Entropy`: **Theorem 2.8.1** for pointwise
  measurable classes: `sup_P P(sup_{m ≥ n} ‖ℙ_m − P‖_𝓕 ≥ ε) → 0`.
* `eventually_measure_le_iSup_abs_average_sub`: **Proposition A.5.1** (uniform strong law of
  large numbers), for a measurable real function `X` on an arbitrary measurable space: if
  `lim_M sup_P E_P |X| 1{|X| > M} = 0`, then `sup_P P(sup_{m ≥ n} |X̄_m − E_P X| ≥ ε) → 0`.
  It is the case `𝓕 = {X}` of Theorem 2.8.1 (a one-point class satisfies the entropy
  condition).
* Non-vacuity: `eventually_measure_le_iSup_canonEmpiricalSup_Iic`: the half-lines
  `{1_{(−∞, t]} : t ∈ ℝ}` are Glivenko–Cantelli uniformly over **all** probability measures on
  `ℝ` (the remark after Theorem 2.8.1, p. 259, for this VC class), and
  `eventually_measure_le_iSup_abs_average_sub_of_sq_le_one`: Proposition A.5.1 for `X = id`
  over all laws on `ℝ` with `E X² ≤ 1` (unbounded variables).

## Method and deviations

* **Proof.** The book (pp. 258–259) truncates at `F ≤ M`, applies the uniform strong law
  (Proposition A.5.1) to `ℙₙ F 1{F > M}`, transfers the entropy condition from `𝓕` to the
  truncated class `𝓕_M` through subsamples, and bounds the symmetrized process by Hoeffding's
  inequality, conditionally on the sample, uniformly in `P`. Here the same truncation and
  conditional Rademacher bound give uniform convergence **in mean**; the entropy condition is
  transferred on the event `ℙₙ F ≤ K` (where `ε ‖F‖_{ℙₙ,1} ≤ ε K`), and the complementary event
  costs at most `M P F / K` (Markov's inequality), which is uniformly small since
  `sup_P P F < ∞`. The almost sure form then follows from the reverse submartingale (Lemma
  2.4.6, as formalized in the library) instead of from Proposition A.5.1, which is
  obtained here as a corollary rather than used.
* **Measurability.** The book assumes `𝓕` is `P`-measurable for every `P`. Here `𝓕` is pointwise
  measurable (a countable class `𝓖 ⊆ 𝓕` of measurable functions approximates every member
  pointwise, Example 2.3.4), so all suprema are measurable and no outer probabilities are needed.
  Pointwise measurability is stronger than the book's assumption: it implies that `𝓕` is
  `P`-measurable for every `P`. The envelope `F ≥ 0` is measurable.
* **Entropy.** Packing numbers `D` replace covering numbers `N`; since `N(ε) ≤ D(ε) ≤ N(ε/2)`
  (p. 147), the conditions for all `ε > 0` agree. The supremum over the book's set `𝒬ₙ` of
  discrete measures with atoms in `n⁻¹ℕ` is the supremum over the empirical measures of all
  samples `x ∈ 𝒳ⁿ`, which are exactly the members of `𝒬ₙ`; so the condition is the book's, not a
  stronger one. The condition `log D = o(n)` is written as: for every `δ > 0`, eventually
  `D ≤ exp(δ n)` for every sample. Samples with `‖F‖_{ℙₙ,1} = 0` (radius `0`) cause no
  difficulty: then every member of `𝓕` vanishes at the sample points, so all members are at
  `L₁(ℙₙ)` distance `0` and the strict-separation packing number is at most `1`.
* **Conclusion.** The event is `{sup_{m ≥ n} ‖ℙ_m − P‖_𝓕 ≥ ε}` (with `≥` as in Proposition
  A.5.1), which contains the book's event `{… > ε}` of p. 257.
-/

namespace EmpiricalProcess
namespace UniformGlivenkoCantelliL1

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Preliminaries -/

/-- The first `n` coordinates of `(𝒳^∞, P^∞)` have law `Pⁿ`, in integral form. -/
private theorem lintegral_canonLaw_take (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ)
    {g : (Fin n → 𝒳) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (fun i : Fin n => ω i) ∂canonLaw P =
      ∫⁻ x, g x ∂(Measure.pi fun _ : Fin n => P) := by
  have h := (measurePreserving_fst (μ := Measure.pi fun _ : Fin n => P)
    (ν := canonLaw P)).comp (measurePreserving_seqSplitAt P n)
  exact h.lintegral_comp hg

/-- `log (2 ⌊exp(δ n)⌋) ≤ log 2 + δ n`. -/
private theorem log_two_mul_floor_exp_le' {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    Real.log (2 * (⌊Real.exp (δ * n)⌋₊ : ℝ)) ≤ Real.log 2 + δ * n := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (δ * n)⌋₊ := by
    exact_mod_cast Nat.le_floor (by
      simpa using Real.one_le_exp (by positivity : (0 : ℝ) ≤ δ * n))
  calc Real.log (2 * (⌊Real.exp (δ * n)⌋₊ : ℝ)) ≤ Real.log (2 * Real.exp (δ * n)) :=
        Real.log_le_log (by positivity) (by gcongr; exact Nat.floor_le (by positivity))
    _ = Real.log 2 + δ * n := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

/-- `∫ ℙₙ g dPⁿ = ∫ g dP` for `g ≥ 0`, in `[0, ∞]`. -/
private theorem lintegral_ofReal_average (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {g : 𝒳 → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) :
    ∫⁻ x, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, g (x i)) ∂(Measure.pi fun _ : Fin n => P) =
      ∫⁻ z, ENNReal.ofReal (g z) ∂P := by
  have hpt : ∀ x : Fin n → 𝒳, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, g (x i)) =
      ((n : ℝ≥0∞))⁻¹ * ∑ i, ENNReal.ofReal (g (x i)) := fun x => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => hg0 _]
  simp only [hpt]
  have hm : ∀ i : Fin n, Measurable fun x : Fin n → 𝒳 => ENNReal.ofReal (g (x i)) := fun i =>
    ENNReal.measurable_ofReal.comp (hgm.comp (measurable_pi_apply i))
  have hms : Measurable fun x : Fin n → 𝒳 => ∑ i, ENNReal.ofReal (g (x i)) :=
    Finset.measurable_sum _ fun i _ => hm i
  rw [lintegral_const_mul _ hms, lintegral_finsetSum _ fun i _ => hm i]
  have he : ∀ i : Fin n, ∫⁻ x, ENNReal.ofReal (g (x i)) ∂(Measure.pi fun _ : Fin n => P) =
      ∫⁻ z, ENNReal.ofReal (g z) ∂P := fun i =>
    (measurePreserving_eval (fun _ : Fin n => P) i).lintegral_comp
      (ENNReal.measurable_ofReal.comp hgm)
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n),
    one_mul]


/-- **The conditional Rademacher bound for the truncated class at a fixed sample** (proof of
Theorem 2.8.1, p. 258). If `D(ε/K · ‖F‖_{ℙₙ,1}, 𝓕, L₁(ℙₙ)) ≤ exp(δ n)`, then
`E_ε ‖ℙₙ°‖_{𝓕_M} ≤ ε + M √(2 (log 2 + δ n)) / √n + (M / K) ℙₙ F`: on `ℙₙ F ≤ K` the entropy
bound applies at radius `ε`, and on `ℙₙ F > K` the trivial bound `M` is at most `(M/K) ℙₙ F`. -/
private theorem lintegral_symmetrizedSup_truncClass_le {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {M K ε δ : ℝ} (hM : 0 < M) (hK : 0 < K) (hε : 0 < ε)
    (hδ : 0 ≤ δ) {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    (hD : (lpPackingNumber 1 (empiricalMeasure x)
      (ENNReal.ofReal (ε / K) * eLpNorm F 1 (empiricalMeasure x)) 𝓕 : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (δ * n))) :
    ∫⁻ e, symmetrizedSup (truncClass 𝓕 F M) n (x, e) ∂(rademacherMeasure n) ≤
      ENNReal.ofReal (ε + M * √(2 * (Real.log 2 + δ * n)) / √n) +
        ENNReal.ofReal (M / K) * ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, F (x i)) := by
  have h𝓑m : ∀ h ∈ truncClass 𝓕 F M, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩
    exact (h𝓕m f hf).indicator (measurableSet_le hFm measurable_const)
  have h𝓑M := abs_le_of_mem_truncClass hF hM.le
  set s := (n : ℝ)⁻¹ * ∑ i, F (x i) with hs
  by_cases hsK : s ≤ K
  · refine le_add_right ?_
    have hnorm : eLpNorm F 1 (empiricalMeasure x) = ENNReal.ofReal s := by
      rw [eLpNorm_one_empiricalMeasure hn x hFm]
      simp only [abs_of_nonneg (hF0 _), hs]
    have hrad : ENNReal.ofReal (ε / K) * eLpNorm F 1 (empiricalMeasure x) ≤
        ENNReal.ofReal ε := by
      rw [hnorm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ε / K * s ≤ ε / K * K := by gcongr
        _ = ε := by field_simp
    have hD' : lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) ≤
        ((⌊Real.exp (δ * n)⌋₊ : ℕ) : ℕ∞) := by
      refine (lpPackingNumber_truncClass_le _ _ _ h𝓕m hFm M).trans ?_
      refine (lpPackingNumber_anti hrad).trans ?_
      exact le_floor_of_not_lt_ofReal (Real.exp_pos _).le (not_lt.2 hD)
    refine (lintegral_symmetrizedSup_le_of_lpPackingNumber_le hn x h𝓑m hM
      (fun f hf i => h𝓑M f hf (x i)) hε.le hD').trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact log_two_mul_floor_exp_le' hδ n
  · refine le_add_left ?_
    push Not at hsK
    calc ∫⁻ e, symmetrizedSup (truncClass 𝓕 F M) n (x, e) ∂(rademacherMeasure n)
        ≤ ∫⁻ _e, ENNReal.ofReal M ∂(rademacherMeasure n) :=
          lintegral_mono fun e =>
            symmetrizedSup_le_of_abs_le hn (fun f hf i => h𝓑M f hf (x i)) e
      _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hK]
          nlinarith

/-- A uniformly integrable envelope has uniformly bounded means: `∫ F dP ≤ max M₁ 0 + 1` for
every `P`, where `M₁` is a level with `sup_P P F 1{F > M₁} ≤ 1`. -/
private theorem lintegral_ofReal_le_of_tail_le {ι : Type*} (P : ι → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {F : 𝒳 → ℝ} {M₁ : ℝ}
    (hM₁ : ∀ i, ∫⁻ z, ENNReal.ofReal ({z | M₁ < F z}.indicator F z) ∂P i ≤ ENNReal.ofReal 1)
    (i : ι) : ∫⁻ z, ENNReal.ofReal (F z) ∂P i ≤ ENNReal.ofReal (max M₁ 0 + 1) := by
  calc ∫⁻ z, ENNReal.ofReal (F z) ∂P i
      ≤ ∫⁻ z, (ENNReal.ofReal (max M₁ 0) +
          ENNReal.ofReal ({z | M₁ < F z}.indicator F z)) ∂P i := by
        refine lintegral_mono fun z => ?_
        by_cases hz : M₁ < F z
        · rw [indicator_of_mem (show z ∈ {z | M₁ < F z} from hz)]
          exact le_add_left le_rfl
        · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
          exact (not_lt.1 hz).trans (le_max_left _ _)
    _ = ENNReal.ofReal (max M₁ 0) +
          ∫⁻ z, ENNReal.ofReal ({z | M₁ < F z}.indicator F z) ∂P i := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (max M₁ 0) + ENNReal.ofReal 1 := add_le_add le_rfl (hM₁ i)
    _ = ENNReal.ofReal (max M₁ 0 + 1) := (ENNReal.ofReal_add (le_max_right _ _) zero_le_one).symm

/-! ### Uniform convergence in mean -/

/-- **Uniform Glivenko–Cantelli in mean under the hypotheses of Theorem 2.8.1** (p. 258). Let
`𝓕` be a countable class of measurable functions with a measurable envelope `F ≥ 0` that is
uniformly integrable over the family `P` (`lim_{M → ∞} sup_P P F 1{F > M} = 0`), and assume
the entropy condition of Theorem 2.8.1 in packing form: for all `ε, δ > 0`, eventually in `n`,
`D(ε ‖F‖_{ℙₙ,1}, 𝓕, L₁(ℙₙ)) ≤ exp(δ n)` for every sample `x ∈ 𝒳ⁿ` (`ℙₙ` its empirical
measure). Then `sup_P E_P ‖ℙₙ − P‖_𝓕 → 0`. -/
theorem eventually_lintegral_empiricalSup_le_of_l1Entropy {ι : Type*} (P : ι → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {𝓕 : Set (𝒳 → ℝ)} (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hUI : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ i,
      ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator F z) ∂P i ≤ ENNReal.ofReal η)
    (hent : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → 𝒳,
      (lpPackingNumber 1 (empiricalMeasure x)
        (ENNReal.ofReal ε * eLpNorm F 1 (empiricalMeasure x)) 𝓕 : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (δ * n)))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      ∫⁻ y, empiricalSup (P i) 𝓕 n y ∂(Measure.pi fun _ : Fin n => P i) ≤ η := by
  -- uniform bound on the means of the envelope
  obtain ⟨M₁, hM₁⟩ := hUI 1 one_pos
  set Cr : ℝ := max M₁ 0 + 1 with hCr
  have hCr1 : 1 ≤ Cr := by rw [hCr]; linarith [le_max_right M₁ 0]
  have hC : ∀ i, ∫⁻ z, ENNReal.ofReal (F z) ∂P i ≤ ENNReal.ofReal Cr :=
    lintegral_ofReal_le_of_tail_le P hM₁
  have hFi : ∀ i, Integrable F (P i) := fun i =>
    ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hF0)).2 ((hC i).trans_lt ENNReal.ofReal_lt_top)⟩
  have h𝓕i : ∀ i, ∀ f ∈ 𝓕, Integrable f (P i) := fun i f hf =>
    (hFi i).mono' (h𝓕m f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hF f hf z)
  -- the constants
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  set a : ℝ := r / 4 with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨M', hM'⟩ := hUI a ha0
  set M : ℝ := max M' 1 with hMdef
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have htail : ∀ i, ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator F z) ∂P i ≤
      ENNReal.ofReal a := fun i => (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by
        by_cases hz : M < F z
        · rw [indicator_of_mem (show z ∈ {z | M < F z} from hz),
            indicator_of_mem (show z ∈ {z | M' < F z} from (le_max_left M' 1).trans_lt hz)]
        · rw [indicator_of_notMem (show z ∉ {z | M < F z} from hz)]
          exact indicator_nonneg (fun z _ => hF0 z) z)).trans (hM' i)
  set K : ℝ := 2 * M * Cr / a with hK
  have hK0 : 0 < K := by positivity
  set ε₀ : ℝ := a / 4 with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  set b : ℝ := (a / (4 * M)) ^ 2 with hb
  have hb0 : 0 < b := by positivity
  set δ : ℝ := b / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hev2 : ∀ᶠ n : ℕ in atTop, M * √(2 * (Real.log 2 + δ * n)) / √n ≤ a / 4 := by
    have hlim : Tendsto (fun n : ℕ => 2 * Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [(hlim.eventually (gt_mem_nhds (show (0 : ℝ) < b / 2 by positivity))),
      eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hsq : √(2 * (Real.log 2 + δ * n)) / √n = √(2 * Real.log 2 / n + 2 * δ) := by
      rw [← Real.sqrt_div' _ hnR.le]
      congr 1
      field_simp
    rw [mul_div_assoc, hsq]
    have hle : 2 * Real.log 2 / n + 2 * δ ≤ b := by rw [hδ]; linarith
    calc M * √(2 * Real.log 2 / n + 2 * δ) ≤ M * √b := by gcongr
      _ = a / 4 := by
          rw [hb, Real.sqrt_sq (by positivity)]
          field_simp
  -- the truncated class
  set 𝓑 := truncClass 𝓕 F M with h𝓑
  have h𝓑c : 𝓑.Countable := h𝓕c.image _
  have hAm : MeasurableSet {z | F z ≤ M} := measurableSet_le hFm measurable_const
  have h𝓑m : ∀ h ∈ 𝓑, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩
    exact (h𝓕m f hf).indicator hAm
  have h𝓑M := abs_le_of_mem_truncClass hF hM.le
  have h𝓑i : ∀ i, ∀ h ∈ 𝓑, Integrable h (P i) := fun i h hh =>
    Integrable.of_bound (h𝓑m h hh).aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h𝓑M h hh z)
  have hset : {z | F z ≤ M}ᶜ = {z | M < F z} := by ext z; simp [not_le]
  set g : 𝒳 → ℝ := {z | M < F z}.indicator F with hg
  have hgm : Measurable g := hFm.indicator (measurableSet_lt measurable_const hFm)
  have hg0 : ∀ z, 0 ≤ g z := indicator_nonneg fun z _ => hF0 z
  filter_upwards [hent (ε₀ / K) (by positivity) δ hδ0, hev2, eventually_gt_atTop 0]
    with n hent' hn2 hn0 i
  -- the truncated class: symmetrization and the conditional bound
  set c : ℝ := ε₀ + M * √(2 * (Real.log 2 + δ * n)) / √n with hc
  have hsym : ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n)
      ∂(Measure.pi fun _ : Fin n => P i) ≤
      ENNReal.ofReal c + ENNReal.ofReal (M / K) * ENNReal.ofReal Cr := by
    have hmF : Measurable fun x : Fin n → 𝒳 => ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ j, F (x j)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ => hFm.comp (measurable_pi_apply j)))
    calc ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓑 n (x, e) ∂(rademacherMeasure n)
          ∂(Measure.pi fun _ : Fin n => P i)
        ≤ ∫⁻ x, (ENNReal.ofReal c + ENNReal.ofReal (M / K) *
            ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ j, F (x j))) ∂(Measure.pi fun _ : Fin n => P i) :=
          lintegral_mono fun x => lintegral_symmetrizedSup_truncClass_le h𝓕m hFm hF0 hF hM hK0
            hε₀0 hδ0.le hn0 x (hent' x)
      _ = ENNReal.ofReal c + ENNReal.ofReal (M / K) * ∫⁻ z, ENNReal.ofReal (F z) ∂P i := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hmF, lintegral_ofReal_average (P i) hn0 hFm hF0]
      _ ≤ _ := by gcongr; exact hC i
  have h𝓑mean := (lintegral_empiricalSup_le_two_mul (P i) h𝓑c h𝓑m (h𝓑i i) n).trans
    (mul_le_mul_right hsym 2)
  -- the truncation step
  have hpt : ∀ y : Fin n → 𝒳, empiricalSup (P i) 𝓕 n y ≤ empiricalSup (P i) 𝓑 n y +
      (ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ j, g (y j)) + ENNReal.ofReal (∫ z, g z ∂P i)) := by
    intro y
    have h := empiricalSup_le_indicator_add (P i) (h𝓕i i) (hFi i) hF hAm n y
    rw [hset] at h
    refine h.trans (add_le_add le_rfl ?_)
    exact ENNReal.ofReal_add_le
  have hgi : Integrable g (P i) := (hFi i).indicator (measurableSet_lt measurable_const hFm)
  have hPg : ENNReal.ofReal (∫ z, g z ∂P i) ≤ ENNReal.ofReal a := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    exact htail i
  have hmg : Measurable fun y : Fin n → 𝒳 => ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ j, g (y j)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ => hgm.comp (measurable_pi_apply j)))
  calc ∫⁻ y, empiricalSup (P i) 𝓕 n y ∂(Measure.pi fun _ : Fin n => P i)
      ≤ ∫⁻ y, (empiricalSup (P i) 𝓑 n y +
          (ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ j, g (y j)) + ENNReal.ofReal (∫ z, g z ∂P i)))
          ∂(Measure.pi fun _ : Fin n => P i) := lintegral_mono hpt
    _ = ∫⁻ y, empiricalSup (P i) 𝓑 n y ∂(Measure.pi fun _ : Fin n => P i) +
          (∫⁻ z, ENNReal.ofReal (g z) ∂P i + ENNReal.ofReal (∫ z, g z ∂P i)) := by
        rw [lintegral_add_left (measurable_empiricalSup_of_countable (P i) h𝓑c h𝓑m n),
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_ofReal_average (P i) hn0 hgm hg0]
    _ ≤ 2 * (ENNReal.ofReal c + ENNReal.ofReal (M / K) * ENNReal.ofReal Cr) +
          (ENNReal.ofReal a + ENNReal.ofReal a) := add_le_add h𝓑mean (add_le_add (htail i) hPg)
    _ = ENNReal.ofReal (2 * (c + M / K * Cr) + (a + a)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add ha0.le ha0.le, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
    _ ≤ ENNReal.ofReal r := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hMK : M / K * Cr = a / 2 := by
          rw [hK]; field_simp
        rw [hMK]
        have : c ≤ a / 2 := by rw [hc, hε₀]; linarith
        linarith
    _ ≤ η := hrη.le

/-! ### From convergence in mean to the uniform almost sure form -/

/-- **Uniform convergence in mean gives the uniform almost sure form** (the step from mean to
`sup_{m ≥ n}` of §2.8.1). For a countable class `𝓖` of measurable functions with an envelope
`F` that is integrable under every `P`, if `sup_P E_P ‖ℙₙ − P‖_𝓖 → 0`, then for every `ε > 0`,
`sup_P P(∃ m ≥ n, ‖ℙ_m − P‖_𝓖 ≥ ε) → 0` on `(𝒳^∞, P^∞)`. The proof is Doob's maximal
inequality `ε P(∃ m ≥ n, ‖ℙ_m − P‖_𝓖 ≥ ε) ≤ E ‖ℙₙ − P‖_𝓖` for the reverse submartingale of
Lemma 2.4.6 (`mul_measure_exists_le_reverse`), whose right side does not depend on anything but
the mean. -/
theorem eventually_measure_exists_le_canonEmpiricalSup_of_lintegral {ι : Type*}
    (P : ι → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) {F : 𝒳 → ℝ}
    (hFi : ∀ i, Integrable F (P i)) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hmean : ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ i,
      ∫⁻ y, empiricalSup (P i) 𝓖 n y ∂(Measure.pi fun _ : Fin n => P i) ≤ η)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i, canonLaw (P i)
      {ω | ∃ m, n ≤ m ∧ ENNReal.ofReal ε ≤ canonEmpiricalSup (P i) 𝓖 m ω} ≤ η := by
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  filter_upwards [hmean (ENNReal.ofReal ε * η) (ENNReal.mul_pos hε' hη.ne'),
    eventually_gt_atTop 0] with n hn hn0 i
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun k ω => (canonEmpiricalSup (P i) 𝓖 k ω).toReal with hY
  set ε' : ℝ≥0 := ⟨ε, hε.le⟩ with hε'def
  have hco : ENNReal.ofReal ε = (ε' : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hε.le
  have hdoob := mul_measure_exists_le_reverse (μ := canonLaw (P i)) (Y := Y)
    antitone_permInvariantSigma permInvariantSigma_le
    (fun k => (measurable_toReal_canonEmpiricalSup (P i) h𝓖c h𝓖m k).stronglyMeasurable)
    (integrable_toReal_canonEmpiricalSup (P i) h𝓖c h𝓖m (hFi i) hF)
    (fun k ω => ENNReal.toReal_nonneg) (n := n)
    (fun k hk s hs => setIntegral_toReal_canonEmpiricalSup_succ_le (P i) h𝓖c h𝓖m (hFi i) hF
      (hn0.trans_le hk) hs) ε'
  have hsub : {ω | ∃ m, n ≤ m ∧ ENNReal.ofReal ε ≤ canonEmpiricalSup (P i) 𝓖 m ω} ⊆
      {ω | ∃ k, n ≤ k ∧ (ε' : ℝ) ≤ Y k ω} := by
    rintro ω ⟨m, hm, hle⟩
    exact ⟨m, hm, (ENNReal.ofReal_le_iff_le_toReal
      (canonEmpiricalSup_lt_top (P i) (hFi i) hF m ω).ne).1 hle⟩
  have hmeanY : ENNReal.ofReal (∫ ω, Y n ω ∂canonLaw (P i)) ≤
      ∫⁻ y, empiricalSup (P i) 𝓖 n y ∂(Measure.pi fun _ : Fin n => P i) := by
    have hm := measurable_canonEmpiricalSup (P i) h𝓖c h𝓖m n
    rw [hY, integral_toReal hm.aemeasurable
      (Eventually.of_forall (canonEmpiricalSup_lt_top (P i) (hFi i) hF n))]
    refine ENNReal.ofReal_toReal_le.trans (le_of_eq ?_)
    have heq : ∀ ω : ℕ → 𝒳, canonEmpiricalSup (P i) 𝓖 n ω =
        empiricalSup (P i) 𝓖 n (fun j : Fin n => ω j) := fun ω => by
      simp only [canonEmpiricalSup, empiricalSup, ofReal_abs_empDev_eq (P i) hn0]
    simp only [heq]
    exact lintegral_canonLaw_take (P i) n
      (measurable_empiricalSup_of_countable (P i) h𝓖c h𝓖m n)
  have hmul : ENNReal.ofReal ε * canonLaw (P i)
      {ω | ∃ m, n ≤ m ∧ ENNReal.ofReal ε ≤ canonEmpiricalSup (P i) 𝓖 m ω} ≤
      ENNReal.ofReal ε * η :=
    calc _ ≤ (ε' : ℝ≥0∞) * canonLaw (P i)
          {ω | ∃ k, n ≤ k ∧ (ε' : ℝ) ≤ Y k ω} := by
          rw [← hco]
          exact mul_le_mul_right (measure_mono hsub) _
      _ ≤ _ := hdoob
      _ ≤ _ := hmeanY
      _ ≤ _ := hn i
  exact (ENNReal.mul_le_mul_iff_right hε' ENNReal.ofReal_ne_top).1 hmul

/-! ### Theorem 2.8.1 -/

/-- A uniformly integrable envelope is integrable under every law of the family. -/
private theorem integrable_of_uniformTail {ι : Type*} (P : ι → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hUI : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ i,
      ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator F z) ∂P i ≤ ENNReal.ofReal η) (i : ι) :
    Integrable F (P i) := by
  obtain ⟨M₁, hM₁⟩ := hUI 1 one_pos
  exact ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall hF0)).2
      ((lintegral_ofReal_le_of_tail_le P hM₁ i).trans_lt ENNReal.ofReal_lt_top)⟩

/-- **Theorem 2.8.1 (uniform Glivenko–Cantelli)** (van der Vaart and Wellner 2023, p. 258), for
pointwise measurable classes. Let `P : ι → Measure 𝒳` be any family of probability measures,
let `𝓕` be a class of functions containing a countable class `𝓖` of measurable functions that
approximates every member of `𝓕` pointwise, and let `F ≥ 0` be a measurable envelope of `𝓕`
with

* `lim_{M → ∞} sup_P P F 1{F > M} = 0` (`hUI`), and
* `sup_{x ∈ 𝒳ⁿ} log D(ε ‖F‖_{ℙₙ,1}, 𝓕, L₁(ℙₙ)) = o(n)` for every `ε > 0` (`hent`: for every
  `δ > 0`, eventually `D(ε ‖F‖_{ℙₙ,1}, 𝓕, L₁(ℙₙ)) ≤ exp(δ n)` for all samples).

Then `𝓕` is Glivenko–Cantelli uniformly in `P`: for every `ε > 0`,
`sup_P P^∞(sup_{m ≥ n} ‖ℙ_m − P‖_𝓕 ≥ ε) → 0` as `n → ∞`.

Deviations (see the module docstring): pointwise measurability (stronger than `P`-measurability
for every `P`) in place of `P`-measurability, packing
numbers `D` for covering numbers `N` (equivalent conditions), the event `{… ≥ ε}` (which
contains the book's `{… > ε}`), and a proof through uniform convergence in mean and the reverse
submartingale instead of Proposition A.5.1. -/
theorem eventually_measure_le_iSup_canonEmpiricalSup_of_l1Entropy {ι : Type*}
    (P : ι → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hUI : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ i,
      ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator F z) ∂P i ≤ ENNReal.ofReal η)
    (hent : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → 𝒳,
      (lpPackingNumber 1 (empiricalMeasure x)
        (ENNReal.ofReal ε * eLpNorm F 1 (empiricalMeasure x)) 𝓕 : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (δ * n)))
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i, canonLaw (P i)
      {ω | ENNReal.ofReal ε ≤ ⨆ m ≥ n, canonEmpiricalSup (P i) 𝓕 m ω} ≤ η := by
  have hFi := integrable_of_uniformTail P hFm hF0 hUI
  have hF𝓖 : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z := fun g hg => hF g (h𝓖 hg)
  have hent𝓖 : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → 𝒳,
      (lpPackingNumber 1 (empiricalMeasure x)
        (ENNReal.ofReal ε * eLpNorm F 1 (empiricalMeasure x)) 𝓖 : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (δ * n)) := fun ε hε δ hδ =>
    (hent ε hε δ hδ).mono fun n hn x =>
      (ENat.toENNReal_le.2 (lpPackingNumber_mono h𝓖)).trans (hn x)
  have hmean := fun η' (hη' : (0 : ℝ≥0∞) < η') =>
    eventually_lintegral_empiricalSup_le_of_l1Entropy P h𝓖c h𝓖m hFm hF0 hF𝓖 hUI hent𝓖 hη'
  filter_upwards [eventually_measure_exists_le_canonEmpiricalSup_of_lintegral P h𝓖c h𝓖m hFi
    hF𝓖 hmean (half_pos hε) hη] with n hn i
  refine le_trans (measure_mono ?_) (hn i)
  intro ω hω
  change ENNReal.ofReal ε ≤ _ at hω
  rw [canonEmpiricalSup_eq_of_pointwise (P i) h𝓖 h𝓖m happrox (hFi i) hF] at hω
  have hlt : ENNReal.ofReal (ε / 2) < ⨆ m ≥ n, canonEmpiricalSup (P i) 𝓖 m ω :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)) hω
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hnm, hm'⟩ := lt_iSup_iff.1 hm
  exact ⟨m, hnm, hm'.le⟩

/-! ### Proposition A.5.1 -/

/-- A finite class satisfies the entropy condition of Theorem 2.8.1. -/
private theorem eventually_lpPackingNumber_le_exp_of_finite {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : 𝓕.Finite)
    (F : 𝒳 → ℝ) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → 𝒳,
      (lpPackingNumber 1 (empiricalMeasure x)
        (ENNReal.ofReal ε * eLpNorm F 1 (empiricalMeasure x)) 𝓕 : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (δ * n)) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp (δ * n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  filter_upwards [hlim.eventually_ge_atTop (h𝓕.toFinset.card : ℝ)] with n hn x
  refine (ENat.toENNReal_le.2 (lpPackingNumber_le_card_of_finite h𝓕)).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hn

/-- **Proposition A.5.1 (uniform law of large numbers)** (van der Vaart and Wellner 2023,
Appendix A.5, p. 626; the book refers to Chung (1951) for the proof). Let `X` be a measurable
real function on `𝒳` and `P : ι → Measure 𝒳` a family of probability measures with
`lim_{M → ∞} sup_P E_P |X| 1{|X| > M} = 0`. Then the strong law of large numbers holds
uniformly in `P`: for every `ε > 0`,
`sup_P P^∞(sup_{m ≥ n} |X̄_m − E_P X| ≥ ε) → 0`, where `X̄_m = m⁻¹ ∑_{k < m} X(ωₖ)` on the
canonical space `(𝒳^∞, P^∞)`.

The book's tail is `E_P |X| 1{|X| ≥ M}`; here it is `E_P |X| 1{|X| > M}`. The two conditions are
equivalent as `M → ∞`, since `1{|X| > M} ≤ 1{|X| ≥ M} ≤ 1{|X| > M − 1}`.

The book states it for i.i.d. real random variables `X₁, X₂, …` with law `P ∈ 𝒫`; taking
`𝒳 = ℝ` and `X = id` recovers that form, and the canonical space carries every i.i.d.
sequence in law. It is the case `𝓕 = {X}`, `F = |X|`, of Theorem 2.8.1
(`eventually_measure_le_iSup_canonEmpiricalSup_of_l1Entropy`), whose proof here does not use
this proposition. -/
theorem eventually_measure_le_iSup_abs_average_sub {ι : Type*} (P : ι → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {X : 𝒳 → ℝ} (hX : Measurable X)
    (hUI : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ i,
      ∫⁻ z, ENNReal.ofReal ({z | M < |X z|}.indicator (fun z => |X z|) z) ∂P i ≤
        ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i, canonLaw (P i)
      {ω | ENNReal.ofReal ε ≤ ⨆ m ≥ n,
        ENNReal.ofReal |(m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, X (ω k) - ∫ z, X z ∂P i|} ≤ η := by
  have h := eventually_measure_le_iSup_canonEmpiricalSup_of_l1Entropy P (𝓕 := {X}) (𝓖 := {X})
    subset_rfl (countable_singleton X) (by simpa using hX)
    (fun f hf => ⟨fun _ => X, fun _ => rfl, fun z => by
      rw [mem_singleton_iff.1 hf]; exact tendsto_const_nhds⟩)
    (F := fun z => |X z|) (continuous_abs.measurable.comp hX) (fun z => abs_nonneg _)
    (fun f hf z => by rw [mem_singleton_iff.1 hf]) hUI
    (fun ε _ δ hδ => eventually_lpPackingNumber_le_exp_of_finite (finite_singleton X) _ ε hδ)
    hε hη
  refine h.mono fun n hn i => le_of_eq_of_le ?_ (hn i)
  congr 1
  ext ω
  simp only [canonEmpiricalSup, iSup_singleton, empDev, canonSample, mem_ofPred_eq]

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorem 2.8.1: half-lines uniformly over all laws on `ℝ`.** The class
`{1_{(−∞, t]} : t ∈ ℝ}` is Glivenko–Cantelli uniformly over the family of **all** probability
measures on `ℝ`: `sup_P P^∞(sup_{m ≥ n} sup_t |𝔽_m(t) − F_P(t)| ≥ ε) → 0` (the remark after
Theorem 2.8.1, p. 259, for this VC class with envelope `F = 1`). All hypotheses of
`eventually_measure_le_iSup_canonEmpiricalSup_of_l1Entropy` are discharged: the rational
half-lines approximate pointwise from the right, the envelope `1` is bounded, and the entropy
bound `lpPackingNumber_Iic_le` does not depend on the sample. -/
theorem eventually_measure_le_iSup_canonEmpiricalSup_Iic {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞}
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      canonLaw μ {ω | ENNReal.ofReal ε ≤ ⨆ m ≥ n, canonEmpiricalSup μ
        (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) m ω} ≤ η := by
  have : ∀ μ : {μ : Measure ℝ // IsProbabilityMeasure μ}, IsProbabilityMeasure μ.1 :=
    fun μ => μ.2
  refine (eventually_measure_le_iSup_canonEmpiricalSup_of_l1Entropy
    (fun μ : {μ : Measure ℝ // IsProbabilityMeasure μ} => μ.1)
    (𝓖 := range fun q : ℚ => (Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) ?_ (countable_range _) ?_ ?_
    (F := fun _ => 1) measurable_const (fun _ => zero_le_one) ?_ ?_ ?_ hε hη).mono
    fun n hn μ hμ => hn ⟨μ, hμ⟩
  · rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · rintro _ ⟨q, rfl⟩; exact measurable_const.indicator measurableSet_Iic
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
  · rintro _ ⟨t, rfl⟩ z
    by_cases hz : z ∈ Iic t
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  · intro η' _
    refine ⟨1, fun μ => ?_⟩
    have : ∀ z : ℝ, {z : ℝ | (1 : ℝ) < 1}.indicator (fun _ => (1 : ℝ)) z = 0 := fun z =>
      indicator_of_notMem (show z ∉ {z : ℝ | (1 : ℝ) < 1} from lt_irrefl (1 : ℝ)) _
    simp only [this, ENNReal.ofReal_zero, lintegral_zero]
    exact zero_le
  · intro ε' hε' δ hδ
    obtain ⟨C, hC⟩ : ∃ C : ℕ, C = max ⌈2 * (4 * Real.exp 1) * (1 / min ε' (1 / 2))⌉₊ 1 :=
      ⟨_, rfl⟩
    have hlim : Tendsto (fun n : ℕ => Real.exp (δ * n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
    filter_upwards [hlim.eventually_ge_atTop (C : ℝ), eventually_gt_atTop 0] with n hn hn0 x
    have hnorm : eLpNorm (fun _ : ℝ => (1 : ℝ)) 1 (empiricalMeasure x) = 1 := by
      rw [eLpNorm_one_empiricalMeasure hn0 x measurable_const]
      simp only [abs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      rw [inv_mul_cancel₀ (by exact_mod_cast hn0.ne'), ENNReal.ofReal_one]
    rw [hnorm, mul_one]
    refine (ENat.toENNReal_le.2 (lpPackingNumber_Iic_le hε' x)).trans ?_
    rw [← hC, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hn

/-- **Non-vacuity of Proposition A.5.1 with unbounded variables**: the uniform strong law holds
for `X = id` over the family of all probability measures on `ℝ` with `E X² ≤ 1` (for instance
all normal laws `N(m, s²)` with `m² + s² ≤ 1`), since then `E |X| 1{|X| > M} ≤ E X² / M ≤ 1/M`. -/
theorem eventually_measure_le_iSup_abs_average_sub_of_sq_le_one {ε : ℝ} (hε : 0 < ε)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ≤ 1 →
      canonLaw μ {ω | ENNReal.ofReal ε ≤ ⨆ m ≥ n,
        ENNReal.ofReal |(m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, ω k - ∫ z, z ∂μ|} ≤ η := by
  have : ∀ μ : {μ : Measure ℝ // IsProbabilityMeasure μ ∧
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ≤ 1}, IsProbabilityMeasure μ.1 := fun μ => μ.2.1
  refine (eventually_measure_le_iSup_abs_average_sub (fun μ : {μ : Measure ℝ //
      IsProbabilityMeasure μ ∧ ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ≤ 1} => μ.1) (X := id)
    measurable_id ?_ hε hη).mono fun n hn μ hμ h2 => hn ⟨μ, hμ, h2⟩
  intro η' hη'
  refine ⟨1 / η', fun μ => ?_⟩
  have hM : 0 < 1 / η' := by positivity
  calc ∫⁻ z, ENNReal.ofReal ({z : ℝ | 1 / η' < |id z|}.indicator (fun z => |id z|) z) ∂μ.1
      ≤ ∫⁻ z, ENNReal.ofReal η' * ENNReal.ofReal (z ^ 2) ∂μ.1 := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul hη'.le]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hz : 1 / η' < |z|
        · rw [indicator_of_mem (show z ∈ {z : ℝ | 1 / η' < |id z|} from hz)]
          simp only [id]
          have h1 : 1 ≤ η' * |z| := by
            rw [div_lt_iff₀ hη'] at hz; linarith
          have := abs_nonneg z
          nlinarith [sq_abs z]
        · rw [indicator_of_notMem (show z ∉ {z : ℝ | 1 / η' < |id z|} from hz)]
          positivity
    _ = ENNReal.ofReal η' * ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂μ.1 :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
    _ ≤ ENNReal.ofReal η' * 1 := mul_le_mul_right μ.2.2 _
    _ = ENNReal.ofReal η' := mul_one _

end UniformGlivenkoCantelliL1
end EmpiricalProcess
