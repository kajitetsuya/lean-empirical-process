/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Donsker.Reduction
import EmpiricalProcess.Symmetrization.Desymmetrization
import EmpiricalProcess.Symmetrization.Contraction
import EmpiricalProcess.Probability.GaussianComparison
import Mathlib.Algebra.Order.Chebyshev

/-!
# Glivenko–Cantelli classes: necessity of the random entropy condition (Theorem 2.4.3)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
Theorem 2.4.3 (p. 186; proof of the converse p. 187): for a `P`-measurable class `𝓕` with
envelope `F`, `P* F < ∞`, and truncations `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`, `‖ℙₙ − P‖*_𝓕 → 0`
almost surely if and only if `n⁻¹ log N(ε, 𝓕_M, L₁(ℙₙ)) → 0` in outer probability for every
`ε, M > 0`. Sufficiency is in `EmpiricalProcess.Donsker.GlivenkoCantelliEntropy`; this file
proves necessity and states the equivalence.

The book's proof: Glivenko–Cantelli implies convergence in mean; desymmetrization
(Lemma 2.3.6) gives `E‖n⁻¹ ∑ εᵢ δ_{Xᵢ}‖_𝓕 → 0`; the multiplier inequality (Lemma 2.9.1) passes
to Gaussian multipliers; and Sudakov's inequality (Proposition A.2.6) for the conditionally
Gaussian process `n^{-1/2} ∑ ξᵢ f(Xᵢ)` bounds `n^{-1/2} √(log N(ε, 𝓕, L₂(ℙₙ)))`.

## Main results

* `tendsto_lintegral_zero_of_le_of_tendsto`: dominated convergence with converging dominating
  functions (zero limit), in `[0, ∞]`.
* `IsGlivenkoCantelli.tendsto_lintegral_empiricalSup`: `E ‖ℙₙ − P‖_𝓕 → 0` for a
  Glivenko–Cantelli class (the convergence in mean asserted in Theorem 2.4.3).
* `lintegral_symmetrizedSup_le_two_mul_add`: desymmetrization without the centering,
  `E ‖ℙₙ°‖_𝓖 ≤ 2 E ‖ℙₙ − P‖_𝓖 + c n^{-1/2}`; `IsGlivenkoCantelli.tendsto_lintegral_symmetrizedSup`.
* `measurePreserving_boolSign_mul_gaussPi`, `lintegral_ofReal_vmax_mulVec_le`: the Gaussian
  multiplier bound at a fixed sample, through truncation of the multipliers and the contraction
  principle (`EmpiricalProcess.Symmetrization.Contraction`).
* `exists_finset_separated_card_eq_of_le_lpPackingNumber`,
  `ofReal_mul_sqrt_log_le_of_le_lpPackingNumber`: Sudakov's inequality for the packing numbers
  of `𝓕_M` in `L₁(ℙₙ)` at a fixed sample.
* `IsGlivenkoCantelli.hasRandomL1Entropy_truncClass`: **Theorem 2.4.3, necessity**.
* `isGlivenkoCantelli_iff_hasRandomL1Entropy`: **Theorem 2.4.3**, the equivalence.

## Deviations from the book

* **Measurability and envelope.** As for sufficiency: `𝓕` is pointwise measurable (a countable
  class `𝓖 ⊆ 𝓕` of measurable functions approximates every member pointwise; Example 2.3.4,
  p. 174) instead of `P`-measurable, and the envelope `F` is measurable with `P F < ∞`.
* **Entropy.** Packing numbers `D` in `L₁(ℙₙ)` replace covering numbers `N`, which is
  equivalent for every `ε` (p. 147). Necessity holds for every `M ∈ ℝ`. The book proves the
  stronger `E* log N(ε, 𝓕_M, L₂(ℙₙ)) = o(n)`; here only the convergence in outer probability of
  `n⁻¹ log D(ε, 𝓕_M, L₁(ℙₙ))` is proved.
* **Hypothesis used.** The book's converse needs only convergence of `‖ℙₙ − P‖*_𝓕` to zero in
  outer probability (the weak Glivenko–Cantelli property). This proof uses the almost sure
  hypothesis (`IsGlivenkoCantelli`), through dominated convergence.
* **Proof.** Convergence in mean follows from almost sure convergence and the domination
  `‖ℙₙ − P‖_𝓕 ≤ ℙₙ|F| + P|F|` with the strong law of large numbers, instead of the
  Hoffmann-Jørgensen inequality. Lemma 2.9.1 is replaced by truncating the Gaussian
  multipliers at a level `K` and the contraction principle (Proposition A.1.11), which also
  absorbs the truncation weights `1{F(xᵢ) ≤ M}`, so that Sudakov's inequality is applied to a
  separated subset of `𝓕_M` directly (the book applies it to `𝓕` in `L₂(ℙₙ)` and bounds the
  entropy of `𝓕_M` by that of `𝓕` and by a volume bound). Sudakov's inequality is the library's
  finite form `sudakov_minoration`, with constants weaker than the book's, which is enough for
  the `o(n)` statement.

## Not formalized

* The convergence in outer mean of `n⁻¹ log D(ε, 𝓕_M, L₁(ℙₙ))` and the `L₂(ℙₙ)` form (2.4.5)
  are in `EmpiricalProcess.Donsker.GlivenkoCantelliEntropyNecessity`
  (`IsPMeasurableClass.tendsto_outerLIntegral_logPackingRate`), not here.
* Pointwise separable classes relative to `L₁(P)` are treated in
  `EmpiricalProcess.Donsker.GlivenkoCantelliSeparable`, and `P`-measurable classes
  (Definition 2.3.3) in `EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Convergence in mean -/

/-- **Dominated convergence with converging dominating functions**, for a zero limit: if
`0 ≤ Yₙ ≤ Gₙ`, `Yₙ → 0` and `Gₙ → g` almost everywhere, and `∫ Gₙ → ∫ g < ∞`, then
`∫ Yₙ → 0`. -/
theorem tendsto_lintegral_zero_of_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Y G : ℕ → α → ℝ≥0∞} {g : α → ℝ≥0∞} (hY : ∀ n, AEMeasurable (Y n) μ)
    (hG : ∀ n, AEMeasurable (G n) μ) (hYG : ∀ n, Y n ≤ᵐ[μ] G n)
    (hY0 : ∀ᵐ a ∂μ, Tendsto (fun n => Y n a) atTop (𝓝 0))
    (hGg : ∀ᵐ a ∂μ, Tendsto (fun n => G n a) atTop (𝓝 (g a)))
    (hint : Tendsto (fun n => ∫⁻ a, G n a ∂μ) atTop (𝓝 (∫⁻ a, g a ∂μ)))
    (hfin : ∫⁻ a, g a ∂μ ≠ ∞) :
    Tendsto (fun n => ∫⁻ a, Y n a ∂μ) atTop (𝓝 0) := by
  set I := ∫⁻ a, g a ∂μ with hI
  -- Fatou's lemma for `Gₙ − Yₙ`
  have hfatou : I ≤ liminf (fun n => ∫⁻ a, (G n - Y n) a ∂μ) atTop := by
    have hlim : ∀ᵐ a ∂μ, liminf (fun n => (G n - Y n) a) atTop = g a := by
      filter_upwards [hY0, hGg] with a h1 h2
      have := ENNReal.Tendsto.sub h2 h1 (Or.inr ENNReal.zero_ne_top)
      rw [tsub_zero] at this
      exact this.liminf_eq
    calc I = ∫⁻ a, liminf (fun n => (G n - Y n) a) atTop ∂μ :=
          (lintegral_congr_ae hlim).symm
      _ ≤ _ := lintegral_liminf_le' fun n => (hG n).sub (hY n)
  have hsplit : ∀ n, ∫⁻ a, G n a ∂μ = ∫⁻ a, (G n - Y n) a ∂μ + ∫⁻ a, Y n a ∂μ := fun n => by
    rw [← lintegral_add_right' _ (hY n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hYG n] with a ha
    exact (tsub_add_cancel_of_le ha).symm
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hev1 : ∀ᶠ n in atTop, ∫⁻ a, G n a ∂μ < I + η / 2 :=
    hint.eventually (gt_mem_nhds (ENNReal.lt_add_right hfin hη2.ne'))
  have hev2 : ∀ᶠ n in atTop, I - η / 2 ≤ ∫⁻ a, (G n - Y n) a ∂μ := by
    rcases eq_or_ne I 0 with h0 | h0
    · simp [h0]
    · exact (eventually_lt_of_lt_liminf ((ENNReal.sub_lt_self hfin h0 hη2.ne').trans_le
        hfatou)).mono fun n hn => hn.le
  filter_upwards [hev1, hev2] with n h1 h2
  have hfin_n : ∫⁻ a, (G n - Y n) a ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ne_top_of_lt h1) ((hsplit n).symm ▸ le_self_add)
  have hYn : ∫⁻ a, Y n a ∂μ = ∫⁻ a, G n a ∂μ - ∫⁻ a, (G n - Y n) a ∂μ := by
    rw [hsplit n, ENNReal.add_sub_cancel_left hfin_n]
  rw [hYn]
  calc ∫⁻ a, G n a ∂μ - ∫⁻ a, (G n - Y n) a ∂μ ≤ (I + η / 2) - (I - η / 2) :=
        tsub_le_tsub h1.le h2
    _ ≤ η := by
        rw [tsub_le_iff_right]
        calc I + η / 2 ≤ (η / 2 + (I - η / 2)) + η / 2 := by gcongr; exact le_add_tsub
          _ = η + (I - η / 2) := by
            rw [add_comm (η / 2) (I - η / 2), add_assoc, ENNReal.add_halves, add_comm]

/-- `‖ℙₙ − P‖_𝓖` is measurable for a countable class of measurable functions. -/
theorem measurable_empiricalSup_of_countable (P : Measure 𝒳) {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (n : ℕ) :
    Measurable (empiricalSup P 𝓖 n) :=
  Measurable.biSup _ h𝓖c fun g hg => (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    ((h𝓖m g hg).comp (measurable_pi_apply i)).sub measurable_const)).enorm

/-- **Glivenko–Cantelli classes converge in mean** (proof of Theorem 2.4.3, p. 187, and the
statement "in that case both convergences are also in outer mean", p. 186): if `𝓕` is
`P`-Glivenko–Cantelli, pointwise measurable (a countable `𝓖 ⊆ 𝓕` of measurable functions
approximates every member pointwise) and has a measurable envelope `F` with `P F < ∞`, then
`E ‖ℙₙ − P‖_𝓕 → 0`.

The book strengthens convergence in probability to convergence in mean through the
Hoffmann-Jørgensen inequality (Proposition A.1.5) and `E maxₖ≤ₙ F(Xₖ)/n → 0`. Here almost sure
convergence is the hypothesis, and the domination `‖ℙₙ − P‖_𝓕 ≤ ℙₙ|F| + P|F|` with the strong law
of large numbers for `ℙₙ|F|` gives convergence in mean by dominated convergence with converging
dominating functions (`tendsto_lintegral_zero_of_le_of_tendsto`). -/
theorem IsGlivenkoCantelli.tendsto_lintegral_empiricalSup (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hGC : IsGlivenkoCantelli P 𝓕) :
    Tendsto (fun n => ∫⁻ y, empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := by
  have hsup := empiricalSup_eq_of_pointwise P h𝓖 h𝓖m happrox hFi hF
  have hEm := measurable_empiricalSup_of_countable P h𝓖c h𝓖m
  have hsm : ∀ n, Measurable (fun ω : ℕ → 𝒳 => fun i : Fin n => ω i) := fun n =>
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hmap : ∀ n, (canonLaw P).map (fun ω : ℕ → 𝒳 => fun i : Fin n => ω i) =
      Measure.pi fun _ : Fin n => P := fun n =>
    map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) n
  set Y : ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun n ω => empiricalSup P 𝓖 n (fun i : Fin n => ω i)
    with hYdef
  have hlint : ∀ n, ∫⁻ y, empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P) =
      ∫⁻ ω, Y n ω ∂canonLaw P := fun n => by
    simp only [hsup]
    rw [← hmap n, lintegral_map (hEm n) (hsm n)]
  simp only [hlint]
  set H : 𝒳 → ℝ := fun z => |F z| with hHdef
  have hHm : Measurable H := continuous_abs.measurable.comp hFm
  have hHi : Integrable H P := hFi.abs
  set c : ℝ := ∫ z, H z ∂P with hcdef
  have hc0 : 0 ≤ c := integral_nonneg fun z => abs_nonneg _
  set G : ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun n ω => ENNReal.ofReal (empDev P canonSample n H ω + 2 * c)
    with hGdef
  have hempDev : ∀ n ω, empDev P canonSample n H ω + 2 * c =
      (n : ℝ)⁻¹ * ∑ i : Fin n, H (ω i) + c := fun n ω => by
    unfold empDev canonSample
    rw [Fin.sum_univ_eq_sum_range (fun i => H (ω i)) n, ← hcdef]
    ring
  have hHint : ∀ i, ∫ ω, H (ω i) ∂canonLaw P = c := fun i => by
    have h := integral_map (μ := canonLaw P) (measurable_canonSample (𝒳 := 𝒳) i).aemeasurable
      (f := H) (by rw [map_canonSample]; exact hHm.aestronglyMeasurable)
    rw [map_canonSample] at h
    exact h.symm
  have hHinti : ∀ i, Integrable (fun ω : ℕ → 𝒳 => H (ω i)) (canonLaw P) := fun i => by
    have hH' : Integrable H ((canonLaw P).map (canonSample i)) := by
      rw [map_canonSample]; exact hHi
    exact (integrable_map_measure hH'.aestronglyMeasurable
      (measurable_canonSample (𝒳 := 𝒳) i).aemeasurable).1 hH'
  refine tendsto_lintegral_zero_of_le_of_tendsto (G := G)
    (g := fun _ => ENNReal.ofReal (2 * c)) (fun n => ((hEm n).comp (hsm n)).aemeasurable)
    (fun n => (ENNReal.measurable_ofReal.comp ((measurable_empDev P measurable_canonSample n
      hHm).add_const _)).aemeasurable) (fun n => Eventually.of_forall fun ω => ?_) ?_ ?_ ?_
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
  · -- the domination `‖ℙₙ − P‖_𝓖 ≤ ℙₙ|F| + P|F|`
    simp only [hYdef, hGdef, hempDev]
    refine iSup₂_le fun g hg => ?_
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgH : ∀ z, |g z| ≤ H z := fun z => (hF g (h𝓖 hg) z).trans (le_abs_self _)
    have hgi : Integrable g P := hHi.mono' (h𝓖m g hg).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgH z)
    have hPg : |∫ z, g z ∂P| ≤ c :=
      (abs_integral_le_integral_abs).trans (integral_mono hgi.abs hHi hgH)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    have hn' : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    rw [abs_mul, abs_of_nonneg hn']
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, (g (ω i) - ∫ z, g z ∂P)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (H (ω i) + c) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (hgH _) hPg))) hn'
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, H (ω i) + c := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add]
          field_simp
  · -- almost sure convergence of `‖ℙₙ − P‖_𝓖`
    obtain ⟨-, Δ, -, hle, hae⟩ := hGC
    filter_upwards [hae] with ω hω
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (iSup₂_le fun g hg => ?_).trans (hle n ω)
    rw [← ofReal_abs_empDev_eq P hn g ω]
    exact le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓕) =>
      ENNReal.ofReal |empDev P canonSample n f ω|) g (h𝓖 hg) le_rfl
  · -- the strong law of large numbers for `ℙₙ|F|`
    have h := ae_tendsto_empDev (μ := canonLaw P) measurable_canonSample
      (fun i j hij => (iIndepFun_canonSample P).indepFun hij) (identDistrib_canonSample P) hHm
      (by rw [map_canonSample]; exact hHi)
    rw [map_canonSample] at h
    filter_upwards [h] with ω hω
    have := ENNReal.tendsto_ofReal (hω.add_const (2 * c))
    rwa [zero_add] at this
  · -- the means of the dominating functions
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hint : Integrable (fun ω : ℕ → 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n, H (ω i) + c)
        (canonLaw P) :=
      ((integrable_finsetSum Finset.univ fun (i : Fin n) _ => hHinti (i : ℕ)).const_mul
        _).add (integrable_const c)
    simp only [hGdef, hempDev]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by
      have : 0 ≤ ∑ i : Fin n, H (ω i) := Finset.sum_nonneg fun i _ => abs_nonneg _
      positivity), integral_add ((integrable_finsetSum Finset.univ fun (i : Fin n) _ =>
        hHinti (i : ℕ)).const_mul _) (integrable_const c), integral_const_mul,
      integral_finsetSum Finset.univ fun (i : Fin n) _ => hHinti (i : ℕ)]
    simp only [hHint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_const, probReal_univ, one_smul, lintegral_const, measure_univ, mul_one]
    congr 1
    field_simp
    ring

/-! ### Desymmetrization -/

omit [MeasurableSpace 𝒳] in
/-- For a class approximated pointwise by a subclass `𝓖`, `‖ℙₙ°‖_𝓕 = ‖ℙₙ°‖_𝓖` at every sample
and every sign vector. -/
theorem symmetrizedSup_eq_of_pointwise {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    (n : ℕ) (p : (Fin n → 𝒳) × (Fin n → Bool)) :
    symmetrizedSup 𝓕 n p = symmetrizedSup 𝓖 n p := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun g hg => le_iSup₂_of_le
    (f := fun h (_ : h ∈ 𝓕) => ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * h (p.1 i)‖ₑ) g (h𝓖 hg)
    le_rfl)
  obtain ⟨g, hg, hpt⟩ := happrox f hf
  have ht : Tendsto (fun m => ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * g m (p.1 i)‖ₑ) atTop
      (𝓝 ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * f (p.1 i)‖ₑ) :=
    (continuous_enorm.tendsto _).comp (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hpt _)))
  exact le_of_tendsto' ht fun m => le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓖) =>
    ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * h (p.1 i)‖ₑ) (g m) (hg m) le_rfl

/-- `E_ε |n⁻¹ ∑ εᵢ| ≤ n^{-1/2}`. -/
theorem lintegral_enorm_inv_mul_sum_boolSign_le (n : ℕ) :
    ∫⁻ e, ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i)‖ₑ ∂(rademacherMeasure n) ≤
      ENNReal.ofReal (√(n : ℝ))⁻¹ := by
  set a : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun _ => 1
  have hai : ∀ i, a i = 1 := fun i => rfl
  have ha : ‖a‖ = √(n : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp [hai]
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  calc ∫⁻ e, ‖(n : ℝ)⁻¹ * ∑ i, boolSign (e i)‖ₑ ∂(rademacherMeasure n)
      = ∫⁻ e, ENNReal.ofReal (n : ℝ)⁻¹ * ‖∑ i, boolSign (e i) * a i‖ₑ
          ∂(rademacherMeasure n) := lintegral_congr fun e => by
        simp only [hai, mul_one]
        rw [enorm_mul, Real.enorm_of_nonneg hn]
    _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ e, ‖∑ i, boolSign (e i) * a i‖ₑ
          ∂(rademacherMeasure n) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ‖a‖ₑ := by gcongr; exact lintegral_enorm_sum_boolSign_le a
    _ = ENNReal.ofReal ((n : ℝ)⁻¹ * √(n : ℝ)) := by
        rw [← ofReal_norm, ha, ← ENNReal.ofReal_mul hn]
    _ = ENNReal.ofReal (√(n : ℝ))⁻¹ := by
        rw [inv_mul_eq_div, Real.sqrt_div_self', one_div]

omit [MeasurableSpace 𝒳] in
/-- Removing the centering: `‖ℙₙ°‖_𝓖 ≤ ‖n⁻¹ ∑ εᵢ (δ_{xᵢ} − P)‖_𝓖 + c |n⁻¹ ∑ εᵢ|` when
`|m f| ≤ c` for every `f ∈ 𝓖`. -/
theorem symmetrizedSup_le_symmetrizedSupCentered_add (𝓖 : Set (𝒳 → ℝ)) {n : ℕ}
    (m : (𝒳 → ℝ) → ℝ) {c : ℝ} (hc : ∀ g ∈ 𝓖, |m g| ≤ c)
    (p : (Fin n → 𝒳) × (Fin n → Bool)) :
    symmetrizedSup 𝓖 n p ≤ symmetrizedSupCentered 𝓖 n (fun _ => m) p +
      ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ := by
  refine iSup₂_le fun g hg => ?_
  have hsplit : (n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * g (p.1 i) =
      (n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * (g (p.1 i) - m g) +
        m g * ((n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  refine (enorm_add_le _ _).trans (add_le_add (le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓖) =>
    ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i) * (h (p.1 i) - m h)‖ₑ) g hg le_rfl) ?_)
  rw [enorm_mul]
  gcongr
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hc g hg)

/-- **Desymmetrization in mean** (Lemma 2.3.6, p. 175, as used in the proof of Theorem 2.4.3,
p. 187): for a countable class of measurable functions with `|P g| ≤ c`,
`E_X E_ε ‖ℙₙ°‖_𝓖 ≤ 2 E ‖ℙₙ − P‖_𝓖 + c n^{-1/2}`. -/
theorem lintegral_symmetrizedSup_le_two_mul_add (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (h𝓖i : ∀ g ∈ 𝓖, Integrable g P) {c : ℝ} (hc : ∀ g ∈ 𝓖, |∫ z, g z ∂P| ≤ c) (n : ℕ) :
    ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓖 n (x, e) ∂(rademacherMeasure n)
        ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * ∫⁻ y, empiricalSup P 𝓖 n y ∂(Measure.pi fun _ : Fin n => P) +
        ENNReal.ofReal c * ENNReal.ofReal (√(n : ℝ))⁻¹ := by
  set Pn := Measure.pi fun _ : Fin n => P
  set ρ := rademacherMeasure n
  have hSm := measurable_symmetrizedSup h𝓖c h𝓖m n
  have hb : Measurable boolSign := measurable_of_countable _
  have hUm : Measurable fun p : (Fin n → 𝒳) × (Fin n → Bool) =>
      ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hb.comp ((measurable_pi_apply i).comp measurable_snd))).enorm
  have hTm : Measurable fun p : (Fin n → 𝒳) × (Fin n → Bool) =>
      ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ := measurable_const.mul hUm
  have hT : ∫⁻ p, ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ ∂(Pn.prod ρ) ≤
      ENNReal.ofReal c * ENNReal.ofReal (√(n : ℝ))⁻¹ := by
    rw [lintegral_const_mul _ hUm]
    gcongr
    rw [lintegral_prod _ hUm.aemeasurable]
    calc ∫⁻ x, ∫⁻ e, ‖(n : ℝ)⁻¹ * ∑ i, boolSign ((x, e).2 i)‖ₑ ∂ρ ∂Pn
        ≤ ∫⁻ _x, ENNReal.ofReal (√(n : ℝ))⁻¹ ∂Pn :=
          lintegral_mono fun x => lintegral_enorm_inv_mul_sum_boolSign_le n
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  calc ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓖 n (x, e) ∂ρ ∂Pn
      = ∫⁻ p, symmetrizedSup 𝓖 n p ∂(Pn.prod ρ) := (lintegral_prod _ hSm.aemeasurable).symm
    _ ≤ outerLIntegral (Pn.prod ρ) (fun p => symmetrizedSupCentered 𝓖 n
          (fun _ f => ∫ y, f y ∂P) p + ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ) :=
        (lintegral_le_outerLIntegral _ _).trans (outerLIntegral_mono fun p =>
          symmetrizedSup_le_symmetrizedSupCentered_add 𝓖 (fun f => ∫ y, f y ∂P) hc p)
    _ ≤ outerLIntegral (Pn.prod ρ) (symmetrizedSupCentered 𝓖 n (fun _ f => ∫ y, f y ∂P)) +
          outerLIntegral (Pn.prod ρ) (fun p =>
            ENNReal.ofReal c * ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ) :=
        outerLIntegral_add_le _ _
    _ ≤ 2 * outerLIntegral Pn (empiricalSup P 𝓖 n) +
          ENNReal.ofReal c * ENNReal.ofReal (√(n : ℝ))⁻¹ := by
        gcongr
        · exact outerLIntegral_symmetrizedSupCentered_le P h𝓖m h𝓖i n
        · rw [outerLIntegral_of_measurable hTm]; exact hT
    _ = _ := by
        rw [outerLIntegral_of_measurable (measurable_empiricalSup_of_countable P h𝓖c h𝓖m n)]

/-! ### Gaussian multipliers at a fixed sample -/

section Gaussian

open GaussianComparison GaussianApprox
open scoped Matrix

/-- The truncation `y ↦ max (−K) (min K y)` moves `y` by at most `y² / (4K)`. -/
private theorem abs_sub_clip_le_sq_div {K : ℝ} (hK : 0 < K) (y : ℝ) :
    |y - max (-K) (min K y)| ≤ y ^ 2 / (4 * K) := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total y K with h1 | h1
  · rcases le_total (-K) y with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero, zero_mul]; positivity
    · rw [min_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg (y + 2 * K)]
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg (y - 2 * K)]

private theorem abs_clip_le {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : |max (-K) (min K y)| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Multiplying the coordinates of a standard normal vector by signs preserves its law. -/
theorem measurePreserving_boolSign_mul_gaussPi {n : ℕ} (e : Fin n → Bool) :
    MeasurePreserving (fun (ξ : Fin n → ℝ) i => boolSign (e i) * ξ i)
      (gaussPi (Fin n)) (gaussPi (Fin n)) := by
  refine measurePreserving_pi (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    (f := fun i y => boolSign (e i) * y) fun i => ⟨by fun_prop, ?_⟩
  cases e i
  · simp only [boolSign_false, neg_one_mul]; rw [gaussianReal_map_neg]; simp
  · simp only [boolSign_true, one_mul]; exact Measure.map_id'

/-- `∫ ξ² dN(0, 1) = 1`, in `[0, ∞]`. -/
private theorem lintegral_ofReal_sq_gaussianReal :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂gaussianReal 0 1 = 1 := by
  have h2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have hv := variance_eq_sub h2
  have h1 : ∫ y, id y ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [variance_id_gaussianReal, h1] at hv
  have hsq : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using hv.symm
  have hi : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) := h2.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => sq_nonneg y), hsq,
    ENNReal.ofReal_one]

omit [MeasurableSpace 𝒳] in
/-- **The Gaussian multiplier bound at a fixed sample** (the step "by the multiplier
inequalities, Lemma 2.9.1" of the proof of Theorem 2.4.3, p. 187, for finitely many functions
with bounded weighted values). Let `x₁, …, xₙ` be a sample (`n > 0`), `f₀, …, f_m` functions,
`|wᵢ| ≤ 1` weights with `|wᵢ fⱼ(xᵢ)| ≤ B`, and `K > 0`. For the Gaussian vector
`Xⱼ = n^{-1/2} ∑ᵢ ξᵢ wᵢ fⱼ(xᵢ)` (`ξᵢ` i.i.d. standard normal),
`E (maxⱼ Xⱼ)⁺ ≤ √n (K E_ε maxⱼ |n⁻¹ ∑ εᵢ fⱼ(xᵢ)| + B / (4K))`.

The book uses Lemma 2.9.1 with `n₀` fixed and then `n₀ → ∞`. Here the multipliers are
truncated at `K`: the signs of the `ξᵢ` are Rademacher and independent of the `|ξᵢ|`, the
truncated part is handled by the contraction principle (`|max(−K, min(K, ξᵢ)) wᵢ| ≤ K`) and the
remainder by `|ξ − max(−K, min(K, ξ))| ≤ ξ² / (4K)`. -/
theorem lintegral_ofReal_vmax_mulVec_le {n m : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    (f : Fin (m + 1) → 𝒳 → ℝ) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {B : ℝ}
    (hB : ∀ j i, |w i * f j (x i)| ≤ B) {K : ℝ} (hK : 0 < K) :
    ∫⁻ ξ, ENNReal.ofReal (vmax ((Matrix.of fun j i => (√(n : ℝ))⁻¹ * (w i * f j (x i))) *ᵥ ξ))
        ∂gaussPi (Fin n) ≤
      ENNReal.ofReal √(n : ℝ) * (ENNReal.ofReal K * ∫⁻ e, ⨆ j,
        ‖∑ i, boolSign (e i) * ((n : ℝ)⁻¹ * f j (x i))‖ₑ ∂(rademacherMeasure n) +
          ENNReal.ofReal (B / (4 * K))) := by
  set A : Matrix (Fin (m + 1)) (Fin n) ℝ :=
    Matrix.of fun j i => (√(n : ℝ))⁻¹ * (w i * f j (x i)) with hAdef
  set γ := gaussPi (Fin n)
  set ρ := rademacherMeasure n
  set q : ℝ := B / (4 * K) with hqdef
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨0, hn⟩)
  have hq0 : 0 ≤ q := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hb : Measurable boolSign := measurable_of_countable _
  set g : (Fin n → ℝ) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (vmax (A *ᵥ ξ)) with hgdef
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp (continuous_vmax.comp (continuous_mulVec A)).measurable
  set φ : (Fin n → Bool) × (Fin n → ℝ) → (Fin n → ℝ) := fun p i => boolSign (p.1 i) * p.2 i
  have hφm : Measurable φ := measurable_pi_iff.2 fun i =>
    (hb.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  -- the sign symmetry of the Gaussian law, and Fubini
  have hsym : ∫⁻ ξ, g ξ ∂γ = ∫⁻ ξ, ∫⁻ e, g (φ (e, ξ)) ∂ρ ∂γ := by
    calc ∫⁻ ξ, g ξ ∂γ = ∫⁻ _e, ∫⁻ ξ, g ξ ∂γ ∂ρ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ e, ∫⁻ ξ, g (φ (e, ξ)) ∂γ ∂ρ := lintegral_congr fun e =>
          ((measurePreserving_boolSign_mul_gaussPi e).lintegral_comp hgm).symm
      _ = _ := lintegral_lintegral_swap (hgm.comp hφm).aemeasurable
  -- the pointwise bound for fixed signs and multipliers
  set a : (Fin n → ℝ) → Fin n → ℝ := fun ξ i => max (-K) (min K (ξ i)) * w i with hadef
  set t : Fin (m + 1) → Fin n → ℝ := fun j i => (n : ℝ)⁻¹ * f j (x i) with htdef
  set T : (Fin n → ℝ) → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal q * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (ξ i ^ 2)) with hTdef
  have hpt : ∀ ξ e, g (φ (e, ξ)) ≤ ENNReal.ofReal √(n : ℝ) *
      ((⨆ j, ‖∑ i, boolSign (e i) * (a ξ i * t j i)‖ₑ) + T ξ) := by
    intro ξ e
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (m + 1)))
      (A *ᵥ φ (e, ξ))
    set S := ∑ i, boolSign (e i) * (a ξ i * t j i)
    set R := ∑ i, boolSign (e i) * ((ξ i - max (-K) (min K (ξ i))) * w i * t j i)
    have hv : vmax (A *ᵥ φ (e, ξ)) = √(n : ℝ) * (S + R) := by
      rw [vmax, hj, mulVec_apply_eq_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hAdef, Matrix.of_apply, φ, hadef, htdef]
      have : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
        field_simp
        rw [Real.sq_sqrt hnR.le]
      rw [this]
      ring
    have hR : |R| ≤ q * ((n : ℝ)⁻¹ * ∑ i, ξ i ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsg : |boolSign (e i)| = 1 := by cases e i <;> simp [boolSign]
      have h1 := abs_sub_clip_le_sq_div hK (ξ i)
      have h2 := hB j i
      rw [abs_mul, hsg, one_mul, htdef]
      calc |(ξ i - max (-K) (min K (ξ i))) * w i * ((n : ℝ)⁻¹ * f j (x i))|
          = |ξ i - max (-K) (min K (ξ i))| * |w i * f j (x i)| * (n : ℝ)⁻¹ := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hnR)]; ring
        _ ≤ ξ i ^ 2 / (4 * K) * B * (n : ℝ)⁻¹ := by gcongr
        _ = q * ((n : ℝ)⁻¹ * ξ i ^ 2) := by rw [hqdef]; ring
    have hreal : vmax (A *ᵥ φ (e, ξ)) ≤
        √(n : ℝ) * (|S| + q * ((n : ℝ)⁻¹ * ∑ i, ξ i ^ 2)) := by
      rw [hv]
      exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self S)
        ((le_abs_self R).trans hR)) hs.le
    have hT : ENNReal.ofReal (q * ((n : ℝ)⁻¹ * ∑ i, ξ i ^ 2)) = T ξ := by
      rw [hTdef, ENNReal.ofReal_mul hq0, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    calc g (φ (e, ξ)) ≤ ENNReal.ofReal (√(n : ℝ) * (|S| + q * ((n : ℝ)⁻¹ * ∑ i, ξ i ^ 2))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal √(n : ℝ) * (‖S‖ₑ + T ξ) := by
          rw [ENNReal.ofReal_mul hs.le, ENNReal.ofReal_add (abs_nonneg _) (by positivity), hT,
            Real.enorm_eq_ofReal_abs]
      _ ≤ _ := by
          gcongr
          exact le_iSup (fun j => ‖∑ i, boolSign (e i) * (a ξ i * t j i)‖ₑ) j
  -- integrate over the signs, with the contraction principle
  have hsign : ∀ ξ, ∫⁻ e, g (φ (e, ξ)) ∂ρ ≤ ENNReal.ofReal √(n : ℝ) *
      (ENNReal.ofReal K * ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ ∂ρ + T ξ) := by
    intro ξ
    have hc := lintegral_iSup_enorm_sum_boolSign_mul_le t (a := a ξ) hK.le fun i => by
      rw [hadef, abs_mul]
      exact (mul_le_mul (abs_clip_le hK.le _) (hw i) (abs_nonneg _) hK.le).trans_eq (mul_one K)
    calc ∫⁻ e, g (φ (e, ξ)) ∂ρ
        ≤ ∫⁻ e, ENNReal.ofReal √(n : ℝ) *
            ((⨆ j, ‖∑ i, boolSign (e i) * (a ξ i * t j i)‖ₑ) + T ξ) ∂ρ :=
          lintegral_mono (hpt ξ)
      _ = ENNReal.ofReal √(n : ℝ) *
            (∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * (a ξ i * t j i)‖ₑ ∂ρ + T ξ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _
            measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by gcongr
  -- integrate over the Gaussian moduli
  have hTint : ∫⁻ ξ, T ξ ∂γ = ENNReal.ofReal q := by
    show ∫⁻ ξ, ENNReal.ofReal q * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (ξ i ^ 2)) ∂γ = _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_pi_mean (gaussianReal 0 1) (q := fun y => ENNReal.ofReal (y ^ 2))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)) hn,
      lintegral_ofReal_sq_gaussianReal, mul_one]
  calc ∫⁻ ξ, g ξ ∂γ = ∫⁻ ξ, ∫⁻ e, g (φ (e, ξ)) ∂ρ ∂γ := hsym
    _ ≤ ∫⁻ ξ, ENNReal.ofReal √(n : ℝ) *
          (ENNReal.ofReal K * ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ ∂ρ + T ξ) ∂γ :=
        lintegral_mono hsign
    _ = ENNReal.ofReal √(n : ℝ) *
          (ENNReal.ofReal K * ∫⁻ e, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ ∂ρ +
            ENNReal.ofReal q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, hTint]

end Gaussian

/-! ### Sudakov's inequality for the packing numbers at a fixed sample -/

section Sudakov

open GaussianComparison GaussianApprox Real
open scoped Matrix

/-- A packing number of at least `m + 1` is witnessed by a finite separated subset of exactly
`m + 1` elements. -/
theorem exists_finset_separated_card_eq_of_le_lpPackingNumber {α : Type*} [MeasurableSpace α]
    {r : ℝ≥0∞} {Q : Measure α} {ε : ℝ≥0∞} {𝓕 : Set (α → ℝ)} {m : ℕ}
    (h : ((m + 1 : ℕ) : ℕ∞) ≤ lpPackingNumber r Q ε 𝓕) :
    ∃ T : Finset (α → ℝ), (T : Set (α → ℝ)) ⊆ 𝓕 ∧
      (T : Set (α → ℝ)).Pairwise (fun f g => ε < eLpNorm (f - g) r Q) ∧ T.card = m + 1 := by
  classical
  by_contra hne
  push Not at hne
  have hle : lpPackingNumber r Q ε 𝓕 ≤ m := by
    refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := m + 1) hlt
    exact hne T ((Finset.coe_subset.2 hTS).trans hS) (hsep.mono (Finset.coe_subset.2 hTS)) hTc
  have := h.trans hle
  norm_cast at this
  omega

/-- **Sudakov's inequality for the random `L₁` packing numbers** (the step "by Sudakov's
inequality, Proposition A.2.6" of the proof of Theorem 2.4.3, p. 187, at a fixed sample). Let
`𝓕` be a class of measurable functions with a measurable envelope `F`, `x₁, …, xₙ` a sample
(`n > 0`), `M ∈ ℝ`, `ε ≥ 0`, `K > 0`, and `m ≥ e √(2π)`. If
`D(ε, 𝓕_M, L₁(ℙₙ)) ≥ m + 1` for the truncated class `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`, then
`c ε √(log (m / (e √(2π)))) ≤ √n (K E_ε ‖n⁻¹ ∑ εᵢ f(xᵢ)‖_𝓕 + (M ∨ 0) / (4K))`
with `c = (1 − e⁻¹)/√2`.

The book bounds the `L₂(ℙₙ)` covering numbers of the untruncated class `𝓕` and passes to `𝓕_M`
afterwards; here the separated points are taken in `𝓕_M` directly, `ε`-separation in
`L₁(ℙₙ)` implies `ε`-separation in `L₂(ℙₙ)`, and the truncation weights `1{F(xᵢ) ≤ M}` are
absorbed into the contraction principle (`lintegral_ofReal_vmax_mulVec_le`). The library's
Sudakov inequality (`sudakov_minoration`) has its own constants (see there). -/
theorem ofReal_mul_sqrt_log_le_of_le_lpPackingNumber {n m : ℕ} (hn : 0 < n) (x : Fin n → 𝒳)
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 < K)
    (hm : Real.exp 1 * √(2 * π) ≤ m)
    (hD : ((m + 1 : ℕ) : ℕ∞) ≤
      lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M)) :
    ENNReal.ofReal ((1 - Real.exp (-1)) / √2 * ε *
        √(Real.log (m / (Real.exp 1 * √(2 * π))))) ≤
      ENNReal.ofReal √(n : ℝ) * (ENNReal.ofReal K *
        ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) +
          ENNReal.ofReal (max M 0 / (4 * K))) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hTsub, hTsep, hTcard⟩ := exists_finset_separated_card_eq_of_le_lpPackingNumber hD
  -- enumerate the separated set
  set h : Fin (m + 1) → 𝒳 → ℝ := fun j => (T.equivFin.symm (Fin.cast hTcard.symm j) : 𝒳 → ℝ)
    with hhdef
  have hhT : ∀ j, h j ∈ T := fun j => (T.equivFin.symm (Fin.cast hTcard.symm j)).2
  have hhinj : Function.Injective h := fun j k hjk => by
    have := Subtype.val_injective hjk
    simpa using this
  choose f hf hfeq using fun j => hTsub (hhT j)
  set A' : Set 𝒳 := {z | F z ≤ M}
  have hA' : MeasurableSet A' := measurableSet_le hFm measurable_const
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
  have hhm : ∀ j, Measurable (h j) := fun j => by
    rw [← hfeq j]; exact (h𝓕m _ (hf j)).indicator hA'
  set A : Matrix (Fin (m + 1)) (Fin n) ℝ :=
    Matrix.of fun j i => (√(n : ℝ))⁻¹ * (w i * f j (x i)) with hAdef
  -- `ε`-separation in `L₁(ℙₙ)` gives `ε`-separation of the Gaussian increments
  have hsep : ∀ j k, j ≠ k → ε ^ 2 ≤ ∑ i, (A j i - A k i) ^ 2 := by
    intro j k hjk
    have hlt : ENNReal.ofReal ε < eLpNorm (h j - h k) 1 (empiricalMeasure x) :=
      hTsep (hhT j) (hhT k) (fun h' => hjk (hhinj h'))
    rw [eLpNorm_one_empiricalMeasure hn x ((hhm j).sub (hhm k))] at hlt
    have hlt' := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1
    simp only [Pi.sub_apply] at hlt'
    set d : Fin n → ℝ := fun i => h j (x i) - h k (x i) with hddef
    have hd : ∀ i, A j i - A k i = (√(n : ℝ))⁻¹ * d i := fun i => by
      simp only [hAdef, Matrix.of_apply, hddef, hhw]; ring
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |d i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    calc ε ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ i, |d i|) ^ 2 := pow_le_pow_left₀ hε hlt'.le 2
      _ = ((n : ℝ)⁻¹) ^ 2 * (∑ i, |d i|) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * (n * ∑ i, d i ^ 2) := by gcongr
      _ = ∑ i, ((√(n : ℝ))⁻¹ * d i) ^ 2 := by
          simp only [mul_pow, inv_pow, Real.sq_sqrt hnR.le, ← Finset.mul_sum]
          field_simp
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

end Sudakov

/-! ### Theorem 2.4.3, necessity -/

/-- The symmetrized empirical process of a Glivenko–Cantelli class converges to zero in mean
(proof of Theorem 2.4.3, p. 187): under the hypotheses of
`IsGlivenkoCantelli.tendsto_lintegral_empiricalSup`, `E_X E_ε ‖n⁻¹ ∑ εᵢ δ_{Xᵢ}‖_𝓕 → 0`. The book
removes the centering `P f` with the law of large numbers for `n⁻¹ ∑ εᵢ`; here
`E_ε |n⁻¹ ∑ εᵢ| ≤ n^{-1/2}` and `|P f| ≤ P|F|`. -/
theorem IsGlivenkoCantelli.tendsto_lintegral_symmetrizedSup (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hGC : IsGlivenkoCantelli P 𝓕) :
    Tendsto (fun n => ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  have hmean := hGC.tendsto_lintegral_empiricalSup P h𝓖 h𝓖c h𝓖m happrox hFm hFi hF
  have hsup := empiricalSup_eq_of_pointwise P h𝓖 h𝓖m happrox hFi hF
  set c : ℝ := ∫ z, |F z| ∂P
  have hgH : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ |F z| := fun g hg z =>
    (hF g (h𝓖 hg) z).trans (le_abs_self _)
  have h𝓖i : ∀ g ∈ 𝓖, Integrable g P := fun g hg => hFi.abs.mono'
    (h𝓖m g hg).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hgH g hg z)
  have hc : ∀ g ∈ 𝓖, |∫ z, g z ∂P| ≤ c := fun g hg =>
    abs_integral_le_integral_abs.trans (integral_mono (h𝓖i g hg).abs hFi.abs (hgH g hg))
  have hsqrt : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => √((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rwa [Real.sqrt_zero] at this
    have := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at this
    simpa only [Real.sqrt_inv] using this
  have hlim : Tendsto (fun n => 2 * ∫⁻ y, empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P) +
      ENNReal.ofReal c * ENNReal.ofReal (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul hmean (Or.inr ENNReal.ofNat_ne_top) (a := 2)).add
      (ENNReal.Tendsto.const_mul hsqrt (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal c))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  simp only [symmetrizedSup_eq_of_pointwise h𝓖 happrox, hsup]
  exact lintegral_symmetrizedSup_le_two_mul_add P h𝓖c h𝓖m h𝓖i hc n

/-- **Theorem 2.4.3, necessity** (van der Vaart and Wellner 2023, p. 186; proof p. 187). Let
`𝓕` be `P`-Glivenko–Cantelli, with a measurable envelope `F` such that `P F < ∞`, and let a
countable class `𝓖 ⊆ 𝓕` of measurable functions approximate every member of `𝓕` pointwise.
Then for every `M` the truncated class `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}` satisfies the random `L₁`
entropy condition: `n⁻¹ log D(ε, 𝓕_M, L₁(ℙₙ)) → 0` in outer probability for every `ε > 0`.

Deviations from the book: measurability is pointwise separability as in
`isGlivenkoCantelli_of_hasRandomL1Entropy` (the book: `P`-measurable classes), the envelope is
measurable, packing numbers replace covering numbers (equivalent for every `ε`), and `M` ranges
over all of `ℝ` (the book: `M > 0`). The book proves the stronger `E* log N(ε, 𝓕_M, L₂(ℙₙ)) =
o(n)`; only the convergence in outer probability of the `L₁` entropy is proved here. The book's
converse needs only convergence of `‖ℙₙ − P‖*_𝓕` in outer probability (weak Glivenko–Cantelli);
here the almost sure hypothesis is used, through dominated convergence. The proof
follows the book's route (convergence in mean, desymmetrization, Gaussian multipliers and
Sudakov's inequality), with these changes: convergence in mean follows from almost sure
convergence by dominated convergence instead of the Hoffmann-Jørgensen inequality
(`IsGlivenkoCantelli.tendsto_lintegral_empiricalSup`); the multiplier inequality Lemma 2.9.1 is
replaced by truncating the Gaussian multipliers and the contraction principle, which also
absorbs the truncation `1{F ≤ M}` (`lintegral_ofReal_vmax_mulVec_le`); and Sudakov's inequality
is applied to a separated subset of `𝓕_M` at each sample
(`ofReal_mul_sqrt_log_le_of_le_lpPackingNumber`). -/
theorem IsGlivenkoCantelli.hasRandomL1Entropy_truncClass (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hGC : IsGlivenkoCantelli P 𝓕) (M : ℝ) : HasRandomL1Entropy P (truncClass 𝓕 F M) := by
  intro ε hε δ hδ
  have h𝓕m : ∀ f ∈ 𝓕, Measurable f := fun f hf =>
    (exists_approx_of_pointwise P h𝓖 h𝓖m happrox hFi hF f hf).1
  -- the constants
  set c₁ : ℝ := (1 - Real.exp (-1)) / √2 with hc₁def
  set c₂ : ℝ := Real.exp 1 * √(2 * Real.pi) with hc₂def
  have hc₁ : 0 < c₁ := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    rw [hc₁def]; exact div_pos (by linarith) (by positivity)
  have hc₂ : 0 < c₂ := by positivity
  set τ : ℝ := c₁ * ε * √(δ / 2) with hτdef
  have hτ : 0 < τ := by rw [hτdef]; have := Real.sqrt_pos.2 (half_pos hδ); positivity
  set B : ℝ := max M 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  set K : ℝ := (B + 1) / τ with hKdef
  have hK : 0 < K := by positivity
  have hq : B / (4 * K) ≤ τ / 4 := by
    rw [hKdef, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  set η : ℝ := 3 * τ / (4 * K) with hηdef
  have hη : 0 < η := by positivity
  -- the symmetrized means
  set R : ∀ n : ℕ, (Fin n → 𝒳) → ℝ≥0∞ := fun n x =>
    ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n) with hRdef
  have hRm : ∀ n, Measurable (R n) := fun n => by
    have : R n = fun x => ∫⁻ e, symmetrizedSup 𝓖 n (x, e) ∂(rademacherMeasure n) := by
      funext x
      simp only [hRdef, symmetrizedSup_eq_of_pointwise h𝓖 happrox]
    rw [this]
    exact (measurable_symmetrizedSup h𝓖c h𝓖m n).lintegral_prod_right'
  have hRlim := hGC.tendsto_lintegral_symmetrizedSup P h𝓖 h𝓖c h𝓖m happrox hFm hFi hF
  -- for large `n`, a large packing number forces a large symmetrized mean
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.exp 1 * √(2 * Real.pi) + 1 ≤ Real.exp (δ * n / 2) := by
    have := (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (half_pos hδ))).eventually_ge_atTop (Real.exp 1 * √(2 * Real.pi) + 1)
    filter_upwards [this] with n hn
    simp only [Function.comp_apply] at hn
    rwa [show δ * n / 2 = δ / 2 * n by ring]
  have hsub : ∀ᶠ n : ℕ in atTop, {x : Fin n → 𝒳 | ENNReal.ofReal (Real.exp (δ * n)) <
      (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) : ℝ≥0∞)} ⊆
      {x | ENNReal.ofReal η ≤ R n x} := by
    filter_upwards [hlarge, eventually_gt_atTop 0] with n hn hn0 x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    set u : ℝ := Real.exp (δ * n / 2) with hudef
    have hu1 : 1 ≤ u := le_trans (by linarith [hc₂.le]) hn
    have hu2 : Real.exp (δ * n) = u ^ 2 := by
      rw [hudef, sq, ← Real.exp_add]; ring_nf
    set m : ℕ := ⌊Real.exp (δ * n)⌋₊ with hmdef
    have hmlt : Real.exp (δ * n) < m + 1 := Nat.lt_floor_add_one _
    have hmu : c₂ * u ≤ m := by
      have : c₂ * u ≤ u ^ 2 - 1 := by nlinarith
      linarith [hu2]
    have hm : c₂ ≤ m := le_trans (le_mul_of_one_le_right hc₂.le hu1) hmu
    have hD : ((m + 1 : ℕ) : ℕ∞) ≤
        lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) (truncClass 𝓕 F M) := by
      have hlt : ((m : ℕ) : ℕ∞) < lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε)
          (truncClass 𝓕 F M) := by
        by_contra hle
        push Not at hle
        refine absurd hx (not_lt.2 ((ENat.toENNReal_le.2 hle).trans ?_))
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (Real.exp_pos _).le)
      exact_mod_cast Order.add_one_le_of_lt hlt
    have hmain := ofReal_mul_sqrt_log_le_of_le_lpPackingNumber hn0 x h𝓕m hFm hF M hε.le hK hm hD
    -- `log (m / c₂) ≥ δ n / 2`
    have hlog : δ * n / 2 ≤ Real.log (m / c₂) := by
      rw [Real.le_log_iff_exp_le (div_pos (hc₂.trans_le hm) hc₂), ← hudef, le_div_iff₀ hc₂]
      linarith
    have hlow : τ * √(n : ℝ) ≤ c₁ * ε * √(Real.log (m / c₂)) := by
      rw [hτdef, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 : ENNReal.ofReal √(n : ℝ) * ENNReal.ofReal τ ≤ ENNReal.ofReal √(n : ℝ) *
        (ENNReal.ofReal K * R n x + ENNReal.ofReal (B / (4 * K))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]
      exact (ENNReal.ofReal_le_ofReal hlow).trans hmain
    have h2 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hnR)).ne'
      ENNReal.ofReal_ne_top).1 h1
    have h3 : ENNReal.ofReal (3 * τ / 4) + ENNReal.ofReal (τ / 4) ≤
        ENNReal.ofReal K * R n x + ENNReal.ofReal (τ / 4) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      calc ENNReal.ofReal (3 * τ / 4 + τ / 4) = ENNReal.ofReal τ := by ring_nf
        _ ≤ _ := h2.trans (by gcongr)
    have h4 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
    have h5 : ENNReal.ofReal K * ENNReal.ofReal η = ENNReal.ofReal (3 * τ / 4) := by
      rw [← ENNReal.ofReal_mul hK.le, hηdef]
      congr 1
      field_simp
    rw [← h5] at h4
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top).1 h4
  -- Markov's inequality
  have hmarkov : Tendsto (fun n => (∫⁻ x, R n x ∂(Measure.pi fun _ : Fin n => P)) /
      ENNReal.ofReal η) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const hRlim (Or.inr (ENNReal.ofReal_pos.2 hη).ne')
    rwa [ENNReal.zero_div] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmarkov
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with n hn
  exact (measure_mono hn).trans (meas_ge_le_lintegral_div (hRm n).aemeasurable
    (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top)

/-- **Theorem 2.4.3** (van der Vaart and Wellner 2023, p. 186), the equivalence: a pointwise
measurable class `𝓕` (a countable class `𝓖 ⊆ 𝓕` of measurable functions approximates every
member pointwise) with a measurable envelope `F`, `P F < ∞`, is `P`-Glivenko–Cantelli if and
only if every truncated class `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}`, `M > 0`, satisfies the random `L₁`
entropy condition. Sufficiency is `isGlivenkoCantelli_of_hasRandomL1Entropy`, necessity is
`IsGlivenkoCantelli.hasRandomL1Entropy_truncClass`; their docstrings list the deviations from
the book. In that case `E ‖ℙₙ − P‖_𝓕 → 0` (`IsGlivenkoCantelli.tendsto_lintegral_empiricalSup`);
convergence in mean of the entropy, and (2.4.5), are
`IsPMeasurableClass.tendsto_outerLIntegral_logPackingRate`. -/
theorem isGlivenkoCantelli_iff_hasRandomL1Entropy (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsGlivenkoCantelli P 𝓕 ↔ ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M) :=
  ⟨fun hGC M _ => hGC.hasRandomL1Entropy_truncClass P h𝓖 h𝓖c h𝓖m happrox hFm hFi hF M,
    isGlivenkoCantelli_of_hasRandomL1Entropy P h𝓖 h𝓖c h𝓖m happrox hFm hFi hF⟩

/-- **Non-vacuity of the necessity part of Theorem 2.4.3**: a finite class of measurable
functions with a measurable integrable envelope is `P`-Glivenko–Cantelli
(`isGlivenkoCantelli_of_finite`), so the hypotheses of
`IsGlivenkoCantelli.hasRandomL1Entropy_truncClass` hold (with `𝓖 = 𝓕`). -/
example (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : 𝓕.Finite)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (M : ℝ) : HasRandomL1Entropy P (truncClass 𝓕 F M) :=
  (isGlivenkoCantelli_of_finite P h𝓕 h𝓕m hFm hFi hF).hasRandomL1Entropy_truncClass P subset_rfl
    h𝓕.countable h𝓕m (fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩) hFm
    hFi hF M

/-- **Non-vacuity with an infinite class**: the half-lines `{1_{(−∞, t]} : t ∈ ℝ}` are
`P`-Glivenko–Cantelli for every `P` on `ℝ` (`isGlivenkoCantelli_Iic`) and are approximated
pointwise by the rational half-lines, so by necessity their truncations satisfy the random `L₁`
entropy condition. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (M : ℝ) :
    HasRandomL1Entropy P (truncClass (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ))
      (fun _ => 1) M) := by
  refine (isGlivenkoCantelli_Iic P).hasRandomL1Entropy_truncClass P (𝓖 := range fun q : ℚ =>
    (Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) ?_ (countable_range _) ?_ ?_ measurable_const
    (integrable_const 1) ?_ M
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

end EmpiricalProcess
