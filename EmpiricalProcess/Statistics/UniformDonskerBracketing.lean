/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformDonskerLimits
import EmpiricalProcess.Bracketing.L2Donsker
import EmpiricalProcess.Bracketing.MaximalEnvelope
import EmpiricalProcess.Donsker.PartitionExamples

/-!
# Theorem 2.8.4: the uniform Donsker theorem with bracketing

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8.2,
Theorem 2.8.4 (p. 263): a class `𝓕` of measurable functions with an envelope `F` that is square
integrable uniformly in `P ∈ 𝒫` and with
`∫₀^∞ sup_{P ∈ 𝒫} √(log N_[](ε ‖F‖_{P,2}, 𝓕, L₂(P))) dε < ∞`
is Donsker and pre-Gaussian uniformly in `P ∈ 𝒫`.

## Main results

* `IsUniformlySqIntegrable.eventually_sqrt_mul_lintegral_tail_le`: the truncation tail
  `√n P(2F 1{2F > a√n}) → 0` uniformly in `P` under a uniformly square integrable envelope.
* `exists_card_le_net_of_l2Bracketing_uniform`: uniform total boundedness in `L₂(P)` (nets of
  members of `𝓕` of uniformly bounded cardinality) when `sup_P J_[](δ₀, 𝓕, L₂(P)) < ∞`.
* `eventually_measure_closeDiff_gt_le_of_l2Bracketing_uniform`,
  `eventually_measure_empModulus_le_of_l2Bracketing_uniform`: uniform asymptotic
  `L₂(P)`-equicontinuity of `𝔾_{n,P}` when `sup_P J_[](δ, 𝓕, L₂(P)) → 0` as `δ → 0` ("by making
  the proof of Theorem 2.5.6 uniform in `P`", p. 263).
* `exists_uniformPreGaussian_uniformDonsker_of_l2Bracketing`: **Theorem 2.8.4** in the library's
  general form, hypothesis `sup_P J_[](δ, 𝓕, L₂(P)) → 0` as `δ ↓ 0`: there are tight
  `P`-Brownian bridges `L_P` on `ℓ^∞(𝓕)` with `𝔾_{n,P} ⇝ L_P` for every `P`, `𝓕` is
  pre-Gaussian uniformly in `P` (probability form) and Donsker uniformly in `P`.
* `exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup`: the same under
  `∫₀^{δ₀} sup_P √(1 + log N_[](ε, 𝓕, L₂(P))) dε < ∞`.
* `exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup_std`: **Theorem 2.8.4 under the
  book's hypotheses**, with the book's standardized bracketing condition
  `∫₀¹ sup_P √(1 + log N_[](ε ‖F‖_{P,2}, 𝓕, L₂(P))) dε < ∞` (the conclusion deviates as listed
  below).
* Non-vacuity: `exists_uniformPreGaussian_uniformDonsker_monotone`,
  `exists_uniformPreGaussian_uniformDonsker_monotone_of_lintegral_iSup` and
  `exists_uniformPreGaussian_uniformDonsker_monotone_of_lintegral_iSup_std`, the class of all
  nondecreasing `f : ℝ → [0, 1]` over an arbitrary family of laws on `ℝ` (for instance all of
  them), with the uniform bracketing bound of Theorem 2.7.9
  (`entropyIntegrand_l2BracketingNumber_monotoneEnvelopeClass_one_le`,
  `lintegral_iSup_entropyIntegrand_monotoneEnvelopeClass_one_ne_top`).

## Proof

The book bounds `E*_P ‖𝔾_{n,P}‖_{𝓕_{δ,P}}` by the maximal inequality of Theorem 2.14.16 and lets
`n → ∞`, then `δ → 0`, uniformly in `P`. Here the library's proof of Theorem 2.5.6
(`eventually_measure_empProc_le_of_l2Bracketing`, a truncation at level `a√n` and the maximal
inequality of Theorem 2.14.17′ for the bounded part) is made uniform in `P`: the truncation
level `a` is chosen from a uniform bound on `J_[](δ, 𝓕, L₂(P))`, the given envelope `F` replaces
the envelope built from a bracket cover, and the tail term is controlled uniformly by the uniform
square integrability of `F`. Total boundedness: `δ √(1 + log N_[](δ)) ≤ J_[](δ)` bounds the
bracketing numbers uniformly. The limits and the conclusion come from
`exists_uniformPreGaussian_uniformDonsker` (Theorem 2.8.2, (ii) ⇒ (i)).

## Deviations (the library's own)

* The library's bracketing integrand is `√(1 + log N_[])` in place of the book's `√(log N_[])`.
  On a bounded interval the two integrals are finite together
  (`√(log N) ≤ √(1 + log N) ≤ 1 + √(log N)`). In the book's standardized integral, for `ε > 2`
  the single bracket `[−F, F]` (of size `2‖F‖_{P,2} < ε‖F‖_{P,2}`) gives `N_[] = 1`, and the
  integrand is antitone in `ε`, so its integral over `[1, 2]` is at most that over `[0, 1]`:
  the book's `∫₀^∞` and the `∫₀¹` here are finite together.
* Bracket endpoints are measurable and square integrable (`L2Admissible`); the book's `ε`
  brackets have size `< ε` as here.
* The book's standardized condition forces `‖F‖_{P,2} > 0` for every `P`: if `‖F‖_{P,2} = 0`,
  no bracket has size `< 0`, so for nonempty `𝓕` the integrand is infinite on `(0, 1]`. The
  standardized form derives this from its integral condition.
* The results here use the `L₂(P)` distance and conclude uniform pre-Gaussianity in probability
  form. The separate source-intrinsic expectation characterization is in
  `EmpiricalProcess.Statistics.UniformDonskerIntrinsic` and
  `EmpiricalProcess.Statistics.UniformDonskerIntrinsicConverse`. The forward direction starts from
  original intrinsic nets and empirical equicontinuity. The converse assumes uniform Donsker
  convergence in bounded-Lipschitz distance and expectation-form pre-Gaussianity and returns those
  intrinsic
  conditions. `EmpiricalProcess.Statistics.UniformDonskerCanonicalConsumers` also propagates
  intrinsic expected moduli and uniformly bounded integrable expected norms from the bracketing
  hypotheses here, preserving the constructed laws and actual weak and uniform BL convergence.
  The statements in this module retain their own L2/probability scope. No measurability of the
  class beyond that of its members is needed here, as in the book.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} {P : ι → Measure 𝒳}

/-! ### Uniform tail and uniform nets -/

/-- **The truncation tail, uniformly in `P`**: under a uniformly square integrable envelope
`F ≥ 0`, for every `a > 0`, `sup_P √n P(2F 1{2F > a√n}) → 0`. -/
theorem IsUniformlySqIntegrable.eventually_sqrt_mul_lintegral_tail_le {F : 𝒳 → ℝ}
    (hSI : IsUniformlySqIntegrable P F) (hF0 : ∀ z, 0 ≤ F z) {a : ℝ} (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i, ENNReal.ofReal (Real.sqrt n) *
      ∫⁻ z, {z | a * Real.sqrt n < 2 * F z}.indicator (fun z => ENNReal.ofReal (2 * F z)) z ∂P i
        ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM⟩ := hSI (ε * a / 4) (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, M ≤ a * Real.sqrt n / 2 := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact ((h1.const_mul_atTop ha).atTop_div_const two_pos).eventually_ge_atTop M
  filter_upwards [hev] with n hn i
  have hpt : ∀ z, ENNReal.ofReal (Real.sqrt n) *
      {z | a * Real.sqrt n < 2 * F z}.indicator (fun z => ENNReal.ofReal (2 * F z)) z ≤
      ENNReal.ofReal (4 / a) * ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) := by
    intro z
    by_cases hz : a * Real.sqrt n < 2 * F z
    · have hMz : M < F z := by linarith
      rw [indicator_of_mem (show z ∈ {z | a * Real.sqrt n < 2 * F z} from hz),
        indicator_of_mem (show z ∈ {z | M < F z} from hMz),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hFz : 0 ≤ F z := hF0 z
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left hz.le (by linarith : (0 : ℝ) ≤ 2 * F z)]
    · rw [indicator_of_notMem (show z ∉ {z | a * Real.sqrt n < 2 * F z} from hz), mul_zero]
      exact zero_le
  calc ENNReal.ofReal (Real.sqrt n) *
        ∫⁻ z, {z | a * Real.sqrt n < 2 * F z}.indicator (fun z => ENNReal.ofReal (2 * F z)) z ∂P i
      = ∫⁻ z, ENNReal.ofReal (Real.sqrt n) *
          {z | a * Real.sqrt n < 2 * F z}.indicator (fun z => ENNReal.ofReal (2 * F z)) z ∂P i :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (4 / a) *
          ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) ∂P i := lintegral_mono hpt
    _ = ENNReal.ofReal (4 / a) *
          ∫⁻ z, ENNReal.ofReal ({z | M < F z}.indicator (fun z => F z ^ 2) z) ∂P i :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 / a) * ENNReal.ofReal (ε * a / 4) := by gcongr; exact hM i
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- A finite bracket cover gives a net of members of the class of no larger cardinality. -/
private theorem exists_card_le_net_of_l2BracketingNumber_ne_top' (Q : Measure 𝒳)
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {ε : ℝ≥0∞}
    (h : l2BracketingNumber Q ε 𝓕 ≠ ⊤) :
    ∃ S : Finset (𝒳 → ℝ), S.card ≤ (l2BracketingNumber Q ε 𝓕).toNat ∧
      (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧ ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 Q < ε := by
  classical
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top h
  rcases 𝓕.eq_empty_or_nonempty with h𝓕 | ⟨f₀, hf₀⟩
  · exact ⟨∅, by simp, by simp, by simp [h𝓕]⟩
  let rep : Fin (l2BracketingNumber Q ε 𝓕).toNat → 𝒳 → ℝ := fun i =>
    if hi : ∃ f ∈ 𝓕, (b i).1 ≤ f ∧ f ≤ (b i).2 then hi.choose else f₀
  have hrep : ∀ i, rep i ∈ 𝓕 := by
    intro i
    simp only [rep]
    split_ifs with hi
    · exact hi.choose_spec.1
    · exact hf₀
  refine ⟨Finset.univ.image rep, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · intro g hg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    exact hrep i
  · intro f hf
    obtain ⟨i, hl, hu⟩ := hb.2 f hf
    have hi : ∃ f ∈ 𝓕, (b i).1 ≤ f ∧ f ≤ (b i).2 := ⟨f, hf, hl, hu⟩
    have hgi : rep i = hi.choose := dite_eq_left_of_eq_true (eq_true hi)
    obtain ⟨-, hgl, hgu⟩ := hi.choose_spec
    refine ⟨rep i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    refine lt_of_le_of_lt (eLpNorm_mono_real
      ((h𝓕m f hf).sub (h𝓕m _ (hrep i))).aestronglyMeasurable fun z => ?_) (hb.1 i).2.2
    rw [hgi, Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply]
    have := hl z; have := hu z; have := hgl z; have := hgu z
    rw [abs_le]; constructor <;> linarith

/-- **Uniform total boundedness under a uniform bracketing bound** (proof of Theorem 2.8.4,
p. 263: "finiteness of the integral implies finiteness of the integrand"): if
`J_[](δ₀, 𝓕, L₂(P)) ≤ C` for every `P`, then for every `r > 0` there is `N` such that for every
`P` the class has an `r`-net in `L₂(P)` of at most `N` of its members. -/
theorem exists_card_le_net_of_l2Bracketing_uniform {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {δ₀ C : ℝ} (hδ₀ : 0 < δ₀)
    (hJ : ∀ i, l2BracketingIntegral (P i) δ₀ 𝓕 ≤ ENNReal.ofReal C) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧ (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (P i) < ENNReal.ofReal r := by
  set ρ := min r δ₀ with hρ
  have hρ0 : 0 < ρ := lt_min hr hδ₀
  refine ⟨⌈Real.exp ((C / ρ) ^ 2)⌉₊, fun i => ?_⟩
  have hJρ : l2BracketingIntegral (P i) ρ 𝓕 ≤ ENNReal.ofReal C :=
    (bracketingIntegral_mono_radius (adm := L2Admissible (P i)) (size := l2BracketSize (P i)) 𝓕
      (min_le_right r δ₀)).trans (hJ i)
  have hJne : l2BracketingIntegral (P i) ρ 𝓕 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJρ
  have hN : l2BracketingNumber (P i) (ENNReal.ofReal ρ) 𝓕 ≠ ⊤ :=
    bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible (P i))
      (size := l2BracketSize (P i)) hρ0 hJne hρ0
  obtain ⟨S, hcard, hS, hcov⟩ := exists_card_le_net_of_l2BracketingNumber_ne_top' (P i) h𝓕m hN
  refine ⟨S, hcard.trans ?_, hS, fun f hf => ?_⟩
  · set m := (l2BracketingNumber (P i) (ENNReal.ofReal ρ) 𝓕).toNat with hm
    have hL1 : 1 ≤ entropyLog m := one_le_entropyLog m
    have hpos : 0 < ρ * √(entropyLog m) := mul_pos hρ0 (Real.sqrt_pos.2 (by linarith))
    have h2 : ρ * √(entropyLog m) ≤ C := by
      rcases ENNReal.ofReal_le_ofReal_iff'.1
          ((ofReal_mul_sqrt_entropyLog_le_l2BracketingIntegral (P i) hρ0 𝓕).trans hJρ) with
        h | h
      · exact h
      · linarith
    have h3 : √(entropyLog m) ≤ C / ρ := by
      rw [le_div_iff₀ hρ0]; linarith
    have h4 : entropyLog m ≤ (C / ρ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have h5 : (m : ℝ) ≤ Real.exp ((C / ρ) ^ 2) := by
      rcases Nat.eq_zero_or_pos m with h0 | hmpos
      · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
      · have hlog : Real.log m ≤ (C / ρ) ^ 2 := by
          have : entropyLog m = 1 + Real.log m := rfl
          linarith
        calc (m : ℝ) = Real.exp (Real.log m) := (Real.exp_log (by exact_mod_cast hmpos)).symm
          _ ≤ Real.exp ((C / ρ) ^ 2) := Real.exp_le_exp.2 hlog
    exact_mod_cast h5.trans (Nat.le_ceil _)
  · obtain ⟨g, hg, hfg⟩ := hcov f hf
    exact ⟨g, hg, hfg.trans_le (ENNReal.ofReal_le_ofReal (min_le_left r δ₀))⟩

/-! ### Uniform asymptotic equicontinuity -/

/-- The bound of the proof of Theorem 2.5.6 for a single law `Q`, with the truncation level `a`
fixed by a bound `b` on the bracketing integral rather than by the integral itself. -/
private theorem measure_exists_closeDiff_gt_le_of_bounds (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGm : Measurable G)
    (hG2 : MemLp G 2 Q) (hdiff : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ z, |(f - g) z| ≤ 2 * G z)
    {δ ε b : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε) (hb0 : 0 ≤ b)
    (hbε : b ≤ ε / (480 * (2 * Real.sqrt 2)))
    (hJb : l2BracketingIntegral Q δ 𝓕 ≤ ENNReal.ofReal b) {n : ℕ} (hn0 : 0 < n)
    (hn : ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, {z | δ ^ 2 / (2 * (2 * Real.sqrt 2) * (b + 1)) *
      Real.sqrt n < 2 * G z}.indicator (fun z => ENNReal.ofReal (2 * G z)) z ∂Q ≤
        ENNReal.ofReal (ε / 4))
    {x : ℝ} (hx : 0 < x) :
    (Measure.pi fun _ : Fin n => Q) {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
        eLpNorm (f - g) 2 Q < ENNReal.ofReal δ ∧ x < |empProc Q (f - g) y|} ≤
      ENNReal.ofReal ε / ENNReal.ofReal x := by
  set k : ℝ := 2 * Real.sqrt 2 with hkdef
  have hk : 0 < k := by positivity
  set J := l2BracketingIntegral Q δ 𝓕 with hJdef
  have hJne : J ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJb
  set Jr := J.toReal with hJrdef
  have hJr0 : 0 ≤ Jr := ENNReal.toReal_nonneg
  have hJeq : J = ENNReal.ofReal Jr := (ENNReal.ofReal_toReal hJne).symm
  have hJr : Jr ≤ b := by
    have := hJb
    rw [hJeq] at this
    exact (ENNReal.ofReal_le_ofReal_iff hb0).1 this
  set a : ℝ := δ ^ 2 / (2 * k * (b + 1)) with hadef
  have ha : 0 < a := by positivity
  set Pn := Measure.pi fun _ : Fin n => Q with hPn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  set K := a * Real.sqrt n with hKdef
  have hK : 0 < K := mul_pos ha hsn
  set c := (2 * K)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  set H := truncLow G K '' closeDiffs Q 𝓕 δ with hHdef
  have hsetm : MeasurableSet {z | K < 2 * G z} := measurableSet_lt measurable_const
    (hGm.const_mul 2)
  set qE : 𝒳 → ℝ≥0∞ := {z | K < 2 * G z}.indicator (fun z => ENNReal.ofReal (2 * G z))
    with hqEdef
  have hqEm : Measurable qE :=
    (ENNReal.measurable_ofReal.comp (hGm.const_mul 2)).indicator hsetm
  set Bd : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt n) *
    ((n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) + ∫⁻ z, qE z ∂Q) with hBddef
  set M : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ⨆ h ∈ closeDiffs Q 𝓕 δ,
    ENNReal.ofReal |empProc Q h y| with hMdef
  have hmemCD : ∀ h ∈ closeDiffs Q 𝓕 δ, Measurable h ∧ (∀ z, |h z| ≤ 2 * G z) ∧
      eLpNorm h 2 Q < ENNReal.ofReal δ := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hp
    exact ⟨(hFm _ hp1).sub (hFm _ hp2), hdiff _ hp1 _ hp2, hp3⟩
  have hG1 : Integrable (fun z => 2 * G z) Q := (hG2.const_mul 2).integrable one_le_two
  have hqI : Integrable ({z | K < 2 * G z}.indicator (fun z => 2 * G z)) Q :=
    hG1.indicator hsetm
  -- the pointwise decomposition
  have hMle : ∀ y, M y ≤ ENNReal.ofReal (2 * K) * empProcSup Q H y + Bd y := by
    intro y
    refine iSup₂_le fun h hh => ?_
    obtain ⟨hhm, hhb, -⟩ := hmemCD h hh
    have hlow_i : Integrable (truncLow G K h) Q :=
      (integrable_const (1 / 2 : ℝ)).mono' (measurable_truncLow hGm K hhm).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_truncLow_le hK hhb z)
    have hhigh_i : Integrable (truncHigh G K h) Q :=
      hqI.mono' (measurable_truncHigh hGm K hhm).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_truncHigh_le hhb z)
    have hsplit : empProc Q h y =
        2 * K * empProc Q (truncLow G K h) y + empProc Q (truncHigh G K h) y := by
      have : h = (fun z => 2 * K * truncLow G K h z) + truncHigh G K h := by
        funext z
        simp only [Pi.add_apply]
        exact (truncLow_add_truncHigh G hK h z).symm
      rw [empProc_congr Q this y, empProc_add Q (hlow_i.const_mul _) hhigh_i,
        empProc_const_mul]
    have hlow : ENNReal.ofReal |empProc Q (truncLow G K h) y| ≤ empProcSup Q H y :=
      le_iSup₂_of_le (truncLow G K h) (mem_image_of_mem _ hh) le_rfl
    have hhigh : ENNReal.ofReal |empProc Q (truncHigh G K h) y| ≤ Bd y := by
      refine (ofReal_abs_empProc_le hhigh_i hqI (fun z => abs_truncHigh_le hhb z) y).trans
        (le_of_eq ?_)
      simp only [hBddef, hqEdef, ofReal_indicator_two_mul]
    rw [hsplit]
    calc ENNReal.ofReal |2 * K * empProc Q (truncLow G K h) y + empProc Q (truncHigh G K h) y|
        ≤ ENNReal.ofReal (2 * K * |empProc Q (truncLow G K h) y| +
            |empProc Q (truncHigh G K h) y|) := by
          refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (le_of_eq ?_))
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * K)]
      _ = ENNReal.ofReal (2 * K) * ENNReal.ofReal |empProc Q (truncLow G K h) y| +
            ENNReal.ofReal |empProc Q (truncHigh G K h) y| := by
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * K) * empProcSup Q H y + Bd y :=
          add_le_add (mul_le_mul_of_nonneg_left hlow zero_le) hhigh
  -- the truncated part
  have hHb : ∀ h' ∈ H, Measurable h' ∧ (∀ z, |h' z| ≤ 1 / 2) ∧
      eLpNorm h' 2 Q ≤ ENNReal.ofReal (c * δ) := by
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨hhm, hhb, hhδ⟩ := hmemCD h hh
    refine ⟨measurable_truncLow hGm K hhm, abs_truncLow_le hK hhb, ?_⟩
    calc eLpNorm (truncLow G K h) 2 Q ≤ ENNReal.ofReal c * eLpNorm h 2 Q :=
          eLpNorm_truncLow_le hGm hK hhm
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal δ := mul_le_mul_of_nonneg_left hhδ.le zero_le
      _ = ENNReal.ofReal (c * δ) := (ENNReal.ofReal_mul hc.le).symm
  have hA := outerLIntegral_empProcSup_le_l2Bracketing_of_bounded Q H hn0 (mul_pos hc hδ0) hHb
  have hsub : H ⊆ truncDiffs G K 𝓕 := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hp1, hp2, -⟩ := hp
    exact ⟨p, Set.mem_prod.2 ⟨hp1, hp2⟩, rfl⟩
  have hJH : l2BracketingIntegral Q (c * δ) H ≤ ENNReal.ofReal (k * c * Jr) := by
    calc l2BracketingIntegral Q (c * δ) H ≤ l2BracketingIntegral Q (c * δ) (truncDiffs G K 𝓕) :=
          bracketingIntegral_mono_set (adm := L2Admissible Q) (size := l2BracketSize Q) hsub
      _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 * c) * J :=
          l2BracketingIntegral_truncDiffs_le hGm hK 𝓕 hδ0
      _ = ENNReal.ofReal (k * c * Jr) := by
          rw [hJeq, ← ENNReal.ofReal_mul (by positivity)]
  set A := k * c * Jr with hAdef
  set D := (c * δ) ^ 2 * Real.sqrt n with hDdef
  have hD : 0 < D := by positivity
  have hSH : outerLIntegral Pn (empProcSup Q H) ≤
      ((120 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal A * (1 + ENNReal.ofReal A / ENNReal.ofReal D) :=
    hA.trans (by gcongr)
  have h120 : ((120 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 120 := by norm_num
  have hreal : 2 * K * (120 * A * (1 + A / D)) ≤ ε / 2 := by
    have e1 : 2 * K * A = k * Jr := by
      rw [hAdef, hcdef]; field_simp
    have e2 : A / D = Jr / (b + 1) := by
      rw [hAdef, hDdef, hcdef, hKdef, hadef]
      have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
      field_simp
    have e3 : Jr / (b + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have : 2 * K * (120 * A * (1 + A / D)) = 120 * (k * Jr) * (1 + Jr / (b + 1)) := by
      rw [← e1, e2]; ring
    rw [this]
    have h4 : Jr * (480 * k) ≤ ε := (le_div_iff₀ (by positivity)).1 (hJr.trans hbε)
    have h5 : 120 * (k * Jr) * (1 + Jr / (b + 1)) ≤ 120 * (k * Jr) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmain : ENNReal.ofReal (2 * K) * outerLIntegral Pn (empProcSup Q H) ≤
      ENNReal.ofReal (ε / 2) := by
    refine (mul_le_mul_of_nonneg_left hSH zero_le).trans (le_of_eq_of_le ?_
      (ENNReal.ofReal_le_ofReal hreal))
    rw [h120, ← ENNReal.ofReal_div_of_pos hD, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  -- the tail
  have hBdm : Measurable Bd :=
    measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hqEm.comp (measurable_pi_apply i))).add measurable_const)
  have hBd : ∫⁻ y, Bd y ∂Pn ≤ ENNReal.ofReal (ε / 2) := by
    have hm : Measurable fun y : Fin n → 𝒳 => (n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ => hqEm.comp (measurable_pi_apply i))
    have hcalc : ∫⁻ y, Bd y ∂Pn = 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, qE z ∂Q) := by
      show ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * ((n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) +
          ∫⁻ z, qE z ∂Q) ∂Pn = _
      rw [lintegral_const_mul _ (hm.add_const _),
        lintegral_add_right _ measurable_const, lintegral_pi_mean Q hqEm hn0, lintegral_const,
        measure_univ, mul_one]
      ring
    rw [hcalc]
    calc 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, qE z ∂Q) ≤ 2 * ENNReal.ofReal (ε / 4) :=
          mul_le_mul_of_nonneg_left hn zero_le
      _ = ENNReal.ofReal (ε / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
          ring_nf
  have hMout : outerLIntegral Pn M ≤ ENNReal.ofReal ε := by
    calc outerLIntegral Pn M
        ≤ outerLIntegral Pn (fun y => ENNReal.ofReal (2 * K) * empProcSup Q H y + Bd y) :=
          outerLIntegral_mono hMle
      _ ≤ outerLIntegral Pn (fun y => ENNReal.ofReal (2 * K) * empProcSup Q H y) +
            outerLIntegral Pn Bd := outerLIntegral_add_le _ _
      _ ≤ ENNReal.ofReal (2 * K) * outerLIntegral Pn (empProcSup Q H) + ∫⁻ y, Bd y ∂Pn :=
          add_le_add (outerLIntegral_const_mul_le _ _)
            (le_of_eq (outerLIntegral_of_measurable hBdm))
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hmain hBd
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  -- Markov's inequality
  calc Pn {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 Q < ENNReal.ofReal δ ∧
        x < |empProc Q (f - g) y|}
      ≤ Pn {y | ENNReal.ofReal x < M y} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨f, hf, g, hg, hfg, hxfg⟩ := hy
        show ENNReal.ofReal x < M y
        have hmem : f - g ∈ closeDiffs Q 𝓕 δ :=
          Set.mem_image_of_mem (fun p => p.1 - p.2)
            (show (f, g) ∈ closePairs Q 𝓕 δ by
              simp only [closePairs, Set.mem_ofPred_eq]; exact ⟨hf, hg, hfg⟩)
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hxfg)).2 hxfg)
          (le_iSup₂_of_le (f - g) hmem le_rfl)
    _ ≤ outerLIntegral Pn M / ENNReal.ofReal x :=
        measure_lt_le_outerLIntegral_div Pn M (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ε / ENNReal.ofReal x := by gcongr

variable [∀ i, IsProbabilityMeasure (P i)]

/-- **Uniform asymptotic equicontinuity under uniform bracketing** (van der Vaart and Wellner
(2023), proof of Theorem 2.8.4, p. 263: "uniform asymptotic equicontinuity follows by making the
proof of Theorem 2.5.6 uniform in `P`"). Let `𝓕` consist of measurable functions with a
measurable envelope `F ≥ 0` that is square integrable uniformly in `P`, and suppose
`sup_P J_[](δ, 𝓕, L₂(P)) → 0` as `δ ↓ 0`. Then for all `x, η > 0` there is `δ > 0` such that,
for all large `n` and every `P`,
`P*ⁿ(∃ f, g ∈ 𝓕 : ‖f − g‖_{P,2} < δ, |𝔾_{n,P}(f − g)| > x) ≤ η`. -/
theorem eventually_measure_closeDiff_gt_le_of_l2Bracketing_uniform {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F)
    (hJ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      l2BracketingIntegral (P i) δ 𝓕 ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i,
      (Measure.pi fun _ : Fin n => P i) {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
        eLpNorm (f - g) 2 (P i) < ENNReal.ofReal δ ∧ x < |empProc (P i) (f - g) y|} ≤ η := by
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n i => hηt ▸ le_top⟩
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt
  set ε := η.toReal * x with hεdef
  have hε : 0 < ε := mul_pos hηr hx
  set b := ε / (480 * (2 * Real.sqrt 2)) with hbdef
  have hb0 : 0 < b := by positivity
  obtain ⟨δ, hδ0, hJδ⟩ := hJ b hb0
  obtain ⟨B, -, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  have hdiff : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ z, |(f - g) z| ≤ 2 * F z := fun f hf g hg z => by
    have h1 := hF f hf z
    have h2 := hF g hg z
    calc |(f - g) z| = |f z - g z| := rfl
      _ ≤ |f z| + |g z| := abs_sub _ _
      _ ≤ 2 * F z := by linarith
  have ha : 0 < δ ^ 2 / (2 * (2 * Real.sqrt 2) * (b + 1)) := by positivity
  refine ⟨δ, hδ0, ?_⟩
  filter_upwards [hSI.eventually_sqrt_mul_lintegral_tail_le hF0 ha
    (show (0 : ℝ) < ε / 4 by positivity), eventually_gt_atTop 0] with n hn hn0 i
  calc _ ≤ ENNReal.ofReal ε / ENNReal.ofReal x :=
        measure_exists_closeDiff_gt_le_of_bounds (P i) h𝓕m hFm (hB i).1 hdiff hδ0 hε hb0.le
          le_rfl (hJδ i) hn0 (hn i) hx
    _ = η := by
        rw [← ENNReal.ofReal_div_of_pos hx, hεdef, mul_div_cancel_right₀ _ hx.ne',
          ENNReal.ofReal_toReal hηt]

/-- `eventually_measure_closeDiff_gt_le_of_l2Bracketing_uniform` in the form of the modulus
`empModulus` (the hypothesis `haec` of Theorem 2.8.2, (ii) ⇒ (i)). -/
theorem eventually_measure_empModulus_le_of_l2Bracketing_uniform {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F)
    (hJ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      l2BracketingIntegral (P i) δ 𝓕 ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i,
      (Measure.pi fun _ : Fin n => P i) {y | ENNReal.ofReal x < empModulus (P i) 𝓕 δ y} ≤ η := by
  obtain ⟨δ, hδ, h⟩ :=
    eventually_measure_closeDiff_gt_le_of_l2Bracketing_uniform h𝓕m hFm hF0 hF hSI hJ hx hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with n hn i
  refine (measure_mono fun y hy => ?_).trans (hn i)
  simp only [empModulus, mem_ofPred_eq, lt_iSup_iff] at hy
  obtain ⟨f, hf, g, hg, hfg, hlt⟩ := hy
  refine ⟨f, hf, g, hg, hfg, ?_⟩
  rw [Real.enorm_eq_ofReal_abs] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).1 hlt

/-! ### From the book's integral conditions to uniformly small bracketing integrals -/

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- **A dominated bracketing integral is uniformly small**: if
`∫₀^{δ₀} sup_P √(1 + log N_[](ε, 𝓕, L₂(P))) dε < ∞`, then `sup_P J_[](δ, 𝓕, L₂(P)) → 0` as
`δ ↓ 0`. -/
theorem exists_l2BracketingIntegral_le_of_lintegral_iSup {𝓕 : Set (𝒳 → ℝ)} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀)
    (h : ∫⁻ ε in Ioc 0 δ₀, ⨆ i, entropyIntegrand (l2BracketingNumber (P i) (ENNReal.ofReal ε) 𝓕)
      ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, l2BracketingIntegral (P i) δ 𝓕 ≤ ENNReal.ofReal ε := by
  set φ := fun t : ℝ => ⨆ i, entropyIntegrand (l2BracketingNumber (P i) (ENNReal.ofReal t) 𝓕)
    with hφ
  set g := (Ioc 0 δ₀).indicator φ with hg
  have hgi : ∫⁻ t, g t ≠ ⊤ := by rwa [hg, lintegral_indicator measurableSet_Ioc]
  have hs : Tendsto (fun δ : ℝ => volume (Ioc (0 : ℝ) δ)) (𝓝[>] 0) (𝓝 0) := by
    simp only [Real.volume_Ioc, sub_zero]
    have : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    simpa using this
  have hlim := tendsto_setLIntegral_zero hgi hs
  obtain ⟨δ, hδ, hδ'⟩ := ((hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
    (Ioo_mem_nhdsGT hδ₀)).exists
  refine ⟨δ, hδ'.1, fun i => le_trans ?_ hδ.le⟩
  unfold l2BracketingIntegral bracketingIntegral
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  rw [hg, indicator_of_mem (show t ∈ Ioc 0 δ₀ from ⟨ht.1, ht.2.trans hδ'.2.le⟩)]
  exact le_iSup (fun i => entropyIntegrand (l2BracketingNumber (P i) (ENNReal.ofReal t) 𝓕)) i

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- **The book's standardized bracketing condition gives uniformly small bracketing integrals**
(proof of Theorem 2.8.4, p. 263). Let `r_P = ‖F‖_{P,2}` satisfy `0 < r_P ≤ R`, and suppose
`∫₀¹ sup_P √(1 + log N_[](ε r_P, 𝓕, L₂(P))) dε < ∞`. Then `sup_P J_[](δ, 𝓕, L₂(P)) → 0` as
`δ ↓ 0`. With `g(s) = sup_P √(1 + log N_[](s r_P))` and `H = ∫₀¹ g`, the change of variables
`ε = s r_P` and `g(s) ≤ g(τ) ≤ H/τ` for `s ≥ τ` give
`J_[](δ, 𝓕, L₂(P)) ≤ R ∫₀^τ g + δ H / τ`. -/
theorem exists_l2BracketingIntegral_le_of_lintegral_iSup_std {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    {R : ℝ} (hR0 : 0 ≤ R) (hFpos : ∀ i, 0 < (eLpNorm F 2 (P i)).toReal)
    (hR : ∀ i, (eLpNorm F 2 (P i)).toReal ≤ R)
    (h : ∫⁻ s in Ioc 0 1, ⨆ i, entropyIntegrand (l2BracketingNumber (P i)
      (ENNReal.ofReal (s * (eLpNorm F 2 (P i)).toReal)) 𝓕) ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, l2BracketingIntegral (P i) δ 𝓕 ≤ ENNReal.ofReal ε := by
  set r : ι → ℝ := fun i => (eLpNorm F 2 (P i)).toReal with hr
  set e : ι → ℝ → ℝ≥0∞ := fun i s =>
    entropyIntegrand (l2BracketingNumber (P i) (ENNReal.ofReal (s * r i)) 𝓕) with he
  set g : ℝ → ℝ≥0∞ := fun s => ⨆ i, e i s with hg
  have heanti : ∀ i, Antitone (e i) := fun i s t hst =>
    antitone_entropyIntegrand_bracketingNumber (adm := L2Admissible (P i))
      (size := l2BracketSize (P i)) 𝓕 (mul_le_mul_of_nonneg_right hst (hFpos i).le)
  have hganti : Antitone g := fun s t hst => iSup_mono fun i => heanti i hst
  set H := ∫⁻ s in Ioc 0 1, g s with hH
  have hHne : H ≠ ⊤ := h
  set Hr := H.toReal with hHr
  have hHr0 : 0 ≤ Hr := ENNReal.toReal_nonneg
  -- choose `τ`
  set ε₁ := ε / (2 * (R + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set g₁ := (Ioc (0 : ℝ) 1).indicator g with hg₁
  have hg₁i : ∫⁻ t, g₁ t ≠ ⊤ := by rwa [hg₁, lintegral_indicator measurableSet_Ioc]
  have hs : Tendsto (fun δ : ℝ => volume (Ioc (0 : ℝ) δ)) (𝓝[>] 0) (𝓝 0) := by
    simp only [Real.volume_Ioc, sub_zero]
    have : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    simpa using this
  obtain ⟨τ, hτI, hτ⟩ := (((tendsto_setLIntegral_zero hg₁i hs).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε₁0))).and (Ioo_mem_nhdsGT one_pos)).exists
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2.le
  have hIτ : ∫⁻ s in Ioc 0 τ, g s ≤ ENNReal.ofReal ε₁ := by
    refine le_trans (le_of_eq ?_) hτI.le
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hg₁, indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.trans hτ1⟩)]
  -- `g(τ) ≤ H / τ`
  set c := Hr / τ with hc
  have hc0 : 0 ≤ c := by positivity
  have hgτ : g τ ≤ ENNReal.ofReal c := by
    have h1 : ENNReal.ofReal τ * g τ ≤ H := by
      calc ENNReal.ofReal τ * g τ = ∫⁻ _ in Ioc 0 τ, g τ := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
        _ ≤ ∫⁻ s in Ioc 0 τ, g s := setLIntegral_mono' measurableSet_Ioc fun s hs => hganti hs.2
        _ ≤ H := lintegral_mono_set (Ioc_subset_Ioc_right hτ1)
    rw [hc, ENNReal.ofReal_div_of_pos hτ0, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hτ0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      hHr, ENNReal.ofReal_toReal hHne]
    exact h1
  -- the standardized integral up to any `t ≥ 0`
  have hstd : ∀ i (t : ℝ), ∫⁻ s in Ioc 0 t, e i s ≤
      ENNReal.ofReal ε₁ + ENNReal.ofReal c * ENNReal.ofReal t := by
    intro i t
    calc ∫⁻ s in Ioc 0 t, e i s
        ≤ ∫⁻ s in Ioc 0 t, ((Ioc (0 : ℝ) τ).indicator g s + ENNReal.ofReal c) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          by_cases hsτ : s ≤ τ
          · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) τ from ⟨hs.1, hsτ⟩)]
            exact (le_iSup (fun i => e i s) i).trans le_self_add
          · calc e i s ≤ e i τ := heanti i (not_le.1 hsτ).le
              _ ≤ g τ := le_iSup (fun i => e i τ) i
              _ ≤ ENNReal.ofReal c := hgτ
              _ ≤ _ := le_add_self
      _ = (∫⁻ s in Ioc 0 t, (Ioc (0 : ℝ) τ).indicator g s) +
            ENNReal.ofReal c * ENNReal.ofReal t := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
            sub_zero]
      _ ≤ ENNReal.ofReal ε₁ + ENNReal.ofReal c * ENNReal.ofReal t := by
          gcongr
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_indicator measurableSet_Ioc]
          exact hIτ
  set δ := ε / (2 * (c + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, fun i => ?_⟩
  have hri := hFpos i
  have hJeq : l2BracketingIntegral (P i) δ 𝓕 =
      ENNReal.ofReal (r i) * ∫⁻ s in Ioc 0 (δ / r i), e i s := by
    have := bracketingIntegral_mul_eq (L2Admissible (P i)) (l2BracketSize (P i)) hri
      (δ / r i) 𝓕
    rw [mul_div_cancel₀ _ hri.ne'] at this
    exact this
  rw [hJeq]
  calc ENNReal.ofReal (r i) * ∫⁻ s in Ioc 0 (δ / r i), e i s
      ≤ ENNReal.ofReal (r i) * (ENNReal.ofReal ε₁ + ENNReal.ofReal c *
          ENNReal.ofReal (δ / r i)) := by gcongr; exact hstd i _
    _ = ENNReal.ofReal (r i * ε₁ + c * δ) := by
        rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add hε₁0.le (by positivity),
          ← ENNReal.ofReal_mul hri.le]
        congr 1
        have hri' : r i ≠ 0 := hri.ne'
        show r i * (ε₁ + c * (δ / r i)) = r i * ε₁ + c * δ
        field_simp
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : r i * ε₁ ≤ ε / 2 := by
          calc r i * ε₁ ≤ R * ε₁ := mul_le_mul_of_nonneg_right (hR i) hε₁0.le
            _ ≤ ε / 2 := by
                rw [hε₁, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
                nlinarith
        have h2 : c * δ ≤ ε / 2 := by
          rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith

/-- For a nonempty class, no bracket has size `< 0`, so `N_[](0, 𝓕, L₂(Q)) = ∞`. -/
private theorem l2BracketingNumber_zero_eq_top (Q : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕.Nonempty) : l2BracketingNumber Q 0 𝓕 = ⊤ := by
  by_contra h
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top (adm := L2Admissible Q)
    (size := l2BracketSize Q) h
  obtain ⟨f, hf⟩ := h𝓕
  obtain ⟨i, -⟩ := hb.2 f hf
  exact ENNReal.not_lt_zero (hb.1 i).2.2

/-- `‖f‖_{Q,2} ≤ √B` when `Q f² ≤ B`. -/
private theorem eLpNorm_two_le_sqrt_of_integral_sq_le {Q : Measure 𝒳} {f : 𝒳 → ℝ}
    (hf : MemLp f 2 Q) {B : ℝ} (h : ∫ z, f z ^ 2 ∂Q ≤ B) :
    eLpNorm f 2 Q ≤ ENNReal.ofReal (√B) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt h

/-! ### Theorem 2.8.4 -/

/-- **Theorem 2.8.4** (van der Vaart and Wellner (2023), §2.8.2, p. 263), in the library's
general form. Let `𝓕` be a nonempty class of measurable functions with a measurable envelope
`F ≥ 0` that is square integrable uniformly in `P` over a family `P : ι → Measure 𝒳`, and
suppose `sup_P J_[](δ, 𝓕, L₂(P)) → 0` as `δ ↓ 0` (`hJ`; implied by the book's condition, see
`exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup_std`). Then `𝓕` is Donsker and
pre-Gaussian uniformly in `P`: there are tight Borel laws `L_P` on `ℓ^∞(𝓕)` with the
`P`-Brownian-bridge marginals, `𝔾_{n,P} ⇝ L_P` for every `P`, uniformly pre-Gaussian in
probability form, and `sup_P sup_{h ∈ BL₁} |E* h(𝔾_{n,P}) − ∫ h dL_P| → 0`.
Deviations: as in `exists_uniformPreGaussian_uniformDonsker` (the `L₂(P)` distance for `ρ_P`;
the expectation form of uniform pre-Gaussianity is not concluded); `hFi` is implied by `hSI`. -/
theorem exists_uniformPreGaussian_uniformDonsker_of_l2Bracketing {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕.Nonempty) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F)
    (hFi : ∀ i, Integrable F (P i))
    (hJ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      l2BracketingIntegral (P i) δ 𝓕 ≤ ENNReal.ofReal ε) :
    ∃ L : ι → Measure (LInf 𝓕), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → 𝓕) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : 𝒳 → ℝ) ξ - ∫ x, (g j : 𝒳 → ℝ) x ∂P i) *
              ((g k : 𝒳 → ℝ) ξ - ∫ x, (g k : 𝒳 → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → 𝒳) => empProcLInf (P i) (hFi i) hF y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε := by
  obtain ⟨δ₀, hδ₀, hJ₀⟩ := hJ 1 one_pos
  exact exists_uniformPreGaussian_uniformDonsker h𝓕 h𝓕m hFm hF0 hF hSI hFi
    (fun r hr => exists_card_le_net_of_l2Bracketing_uniform h𝓕m hδ₀ hJ₀ hr)
    (fun x hx η hη =>
      eventually_measure_empModulus_le_of_l2Bracketing_uniform h𝓕m hFm hF0 hF hSI hJ hx hη)


/-- **Theorem 2.8.4** (van der Vaart and Wellner (2023), §2.8.2, p. 263) under the dominated
bracketing condition `∫₀^{δ₀} sup_P √(1 + log N_[](ε, 𝓕, L₂(P))) dε < ∞` (non-standardized):
the conclusion of `exists_uniformPreGaussian_uniformDonsker_of_l2Bracketing`. -/
theorem exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕.Nonempty) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F)
    (hFi : ∀ i, Integrable F (P i)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hJ : ∫⁻ ε in Ioc 0 δ₀, ⨆ i, entropyIntegrand (l2BracketingNumber (P i) (ENNReal.ofReal ε) 𝓕)
      ≠ ⊤) :
    ∃ L : ι → Measure (LInf 𝓕), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → 𝓕) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : 𝒳 → ℝ) ξ - ∫ x, (g j : 𝒳 → ℝ) x ∂P i) *
              ((g k : 𝒳 → ℝ) ξ - ∫ x, (g k : 𝒳 → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → 𝒳) => empProcLInf (P i) (hFi i) hF y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε :=
  exists_uniformPreGaussian_uniformDonsker_of_l2Bracketing h𝓕 h𝓕m hFm hF0 hF hSI hFi
    fun _ hε => exists_l2BracketingIntegral_le_of_lintegral_iSup hδ₀ hJ hε

/-- **Theorem 2.8.4 under the book's hypotheses** (van der Vaart and Wellner (2023), §2.8.2,
p. 263). Let `𝓕` be a nonempty class of measurable functions with a measurable envelope `F ≥ 0`
that is square integrable uniformly in `P` over a family `P : ι → Measure 𝒳`, and suppose the
book's standardized bracketing condition
`∫₀¹ sup_P √(1 + log N_[](ε ‖F‖_{P,2}, 𝓕, L₂(P))) dε < ∞`. Then `𝓕` is Donsker uniformly in
`P`, with tight `P`-Brownian-bridge limits, and pre-Gaussian uniformly in `P` in probability
form: the conclusion of `exists_uniformPreGaussian_uniformDonsker_of_l2Bracketing`. The
condition forces `‖F‖_{P,2} > 0` for every `P` (otherwise the integrand is infinite), and the
proof derives it.

Deviations in the hypotheses: the integrand `√(1 + log N_[])` for the book's `√(log N_[])` and
`∫₀¹` for the book's `∫₀^∞` (finite together, see the module docstring); `hFi` is implied by
`hSI`. Deviations in the conclusion, which is weaker than the book's "pre-Gaussian uniformly in
`P`": (1) uniform pre-Gaussianity is concluded in probability form only, without
`sup_P E‖𝔾_P‖_𝓕 < ∞` and without the expectation form of the modulus; (2) the modulus is taken
in the `L₂(P)` distance instead of `ρ_P`. -/
theorem exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup_std {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕.Nonempty) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F)
    (hFi : ∀ i, Integrable F (P i))
    (hJ : ∫⁻ s in Ioc 0 1, ⨆ i, entropyIntegrand (l2BracketingNumber (P i)
      (ENNReal.ofReal (s * (eLpNorm F 2 (P i)).toReal)) 𝓕) ≠ ⊤) :
    ∃ L : ι → Measure (LInf 𝓕), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → 𝓕) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : 𝒳 → ℝ) ξ - ∫ x, (g j : 𝒳 → ℝ) x ∂P i) *
              ((g k : 𝒳 → ℝ) ξ - ∫ x, (g k : 𝒳 → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → 𝒳) => empProcLInf (P i) (hFi i) hF y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε := by
  have hFpos : ∀ i, eLpNorm F 2 (P i) ≠ 0 := by
    intro i h0
    apply hJ
    have htop : ∀ s : ℝ, (⨆ j, entropyIntegrand (l2BracketingNumber (P j)
        (ENNReal.ofReal (s * (eLpNorm F 2 (P j)).toReal)) 𝓕)) = ⊤ := by
      intro s
      refine eq_top_iff.2 (le_iSup_of_le i ?_)
      rw [h0, ENNReal.toReal_zero, mul_zero, ENNReal.ofReal_zero,
        l2BracketingNumber_zero_eq_top (P i) h𝓕]
      simp [entropyIntegrand]
    simp [htop, Real.volume_Ioc]
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  have hle : ∀ i, eLpNorm F 2 (P i) ≤ ENNReal.ofReal (√B) := fun i =>
    eLpNorm_two_le_sqrt_of_integral_sq_le (hB i).1 (hB i).2
  refine exists_uniformPreGaussian_uniformDonsker_of_l2Bracketing h𝓕 h𝓕m hFm hF0 hF hSI hFi
    fun _ hε => exists_l2BracketingIntegral_le_of_lintegral_iSup_std (Real.sqrt_nonneg B)
      (fun i => ENNReal.toReal_pos (hFpos i) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle i)))
      (fun i => ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg B) (hle i)) hJ hε


/-! ### Non-vacuity: nondecreasing functions into `[0, 1]`, uniformly over all laws on `ℝ` -/

section Monotone

/-- The class of nondecreasing `f : ℝ → [0, 1]` (Theorem 2.7.9's class, envelope `1`). -/
local notation "𝓜₁" => monotoneEnvelopeClass fun _ : ℝ => (1 : ℝ)

/-- The envelope `1` of the nondecreasing functions into `[0, 1]`. -/
theorem abs_le_one_of_mem_monotoneEnvelopeClass_one :
    ∀ f ∈ 𝓜₁, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z :=
  fun f hf z => abs_le.2 ⟨by linarith [(hf.2 z).1], (hf.2 z).2⟩

/-- **The bracketing entropy integrand of the nondecreasing functions into `[0, 1]`, uniformly
in the law** (Theorem 2.7.9, p. 239): if `K ≥ 0` is a constant with
`log N_[](ε, 𝓕₀, L₂(Q)) ≤ K/ε` for every probability measure `Q` on `ℝ` and `0 < ε ≤ 1`
(`𝓕₀` the monotone functions into `[0, 1]`), then for every probability measure `Q` on `ℝ` and
`0 < ε ≤ 1`: `√(1 + log N_[](ε, 𝓜₁, L₂(Q))) ≤ c + c ε^{-1/2}` with `c = √(1 + K)`. -/
theorem entropyIntegrand_l2BracketingNumber_monotoneEnvelopeClass_one_le (Q : Measure ℝ)
    [IsProbabilityMeasure Q] {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
        Real.log (lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε)
          monotoneUnitClass).toNat ≤ K / ε)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    entropyIntegrand (l2BracketingNumber Q (ENNReal.ofReal ε) 𝓜₁) ≤
      ENNReal.ofReal √(1 + K) + ENNReal.ofReal √(1 + K) * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
  have hPS : Q univ ≠ 0 := by simp
  have := cond_isProbabilityMeasure (μ := Q) hPS
  have himg : (fun g => (univ : Set ℝ).indicator g) '' 𝓜₁ = 𝓜₁ := by
    simp only [indicator_univ, image_id']
  have hN : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → l2BracketingNumber Q (ENNReal.ofReal ε) 𝓜₁ ≠ ⊤ ∧
      1 + Real.log (l2BracketingNumber Q (ENNReal.ofReal ε) 𝓜₁).toNat ≤
        (1 + K) * (1 + 1 / ε) := by
    intro ε hε hε1
    have hle := l2BracketingNumber_indicator_monotone_le Q MeasurableSet.univ hPS one_pos
      (𝓖 := 𝓜₁) (fun f hf => ⟨hf.1, fun y => (hf.2 y).1, fun y _ => (hf.2 y).2⟩) ε
    rw [himg, measure_univ, ENNReal.toReal_one, Real.sqrt_one, one_mul, one_mul] at hle
    obtain ⟨hne, hlog⟩ := hK (Q[|univ]) inferInstance ε hε hε1
    refine ⟨ne_top_of_le_ne_top hne hle, ?_⟩
    have hnat := ENat.toNat_le_toNat hle hne
    have hlog' : Real.log ((l2BracketingNumber Q (ENNReal.ofReal ε) 𝓜₁).toNat : ℝ) ≤ K / ε := by
      refine le_trans ?_ hlog
      rcases Nat.eq_zero_or_pos (l2BracketingNumber Q (ENNReal.ofReal ε) 𝓜₁).toNat with
        h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)
    have h1 : 0 ≤ 1 / ε := by positivity
    have h2 : K / ε = K * (1 / ε) := by ring
    nlinarith [mul_nonneg hK0 h1]
  set c := √(1 + K) with hcdef
  show entropyIntegrand (bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) 𝓜₁)
    ≤ ENNReal.ofReal c + ENNReal.ofReal c * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))
  · obtain ⟨hne, hlog⟩ := hN ε hε hε1
    have hne' : bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) 𝓜₁ ≠ ⊤ :=
      hne
    have he0 : 0 ≤ ε ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hε.le _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    simp only [entropyIntegrand, hne', ite_false]
    refine ENNReal.ofReal_le_ofReal ?_
    set s := ε ^ (-(1 / 2 : ℝ)) with hsdef
    have hs0 : 0 ≤ s := he0
    have hs2 : s ^ 2 = 1 / ε := by
      rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      norm_num
      rw [Real.rpow_neg_one]
    have hT : 1 + Real.log ((bracketingNumber (L2Admissible Q) (l2BracketSize Q)
        (ENNReal.ofReal ε) 𝓜₁).toNat : ℝ) ≤ (c + c * s) ^ 2 := by
      have hc2 : c ^ 2 = 1 + K := Real.sq_sqrt (by linarith)
      have : (c + c * s) ^ 2 = c ^ 2 * (1 + 2 * s + s ^ 2) := by ring
      rw [this, hc2, hs2]
      have hlog' : 1 + Real.log ((bracketingNumber (L2Admissible Q) (l2BracketSize Q)
          (ENNReal.ofReal ε) 𝓜₁).toNat : ℝ) ≤ (1 + K) * (1 + 1 / ε) := hlog
      nlinarith
    calc √(1 + Real.log ((bracketingNumber (L2Admissible Q) (l2BracketSize Q)
          (ENNReal.ofReal ε) 𝓜₁).toNat : ℝ))
        ≤ √((c + c * s) ^ 2) := Real.sqrt_le_sqrt hT
      _ = c + c * s := Real.sqrt_sq (by positivity)

/-- **The bracketing integral of the nondecreasing functions into `[0, 1]`, uniformly in the
law** (Theorem 2.7.9, p. 239): if `K ≥ 0` is a constant with
`log N_[](ε, 𝓕₀, L₂(Q)) ≤ K/ε` for every probability measure `Q` on `ℝ` and `0 < ε ≤ 1`
(`𝓕₀` the monotone functions into `[0, 1]`), then for every probability measure `Q` on `ℝ` and
`0 ≤ δ ≤ 1`: `J_[](δ, 𝓜₁, L₂(Q)) ≤ 3 √(1 + K) √δ`. -/
theorem l2BracketingIntegral_monotoneEnvelopeClass_one_le (Q : Measure ℝ)
    [IsProbabilityMeasure Q] {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
        Real.log (lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε)
          monotoneUnitClass).toNat ≤ K / ε)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    l2BracketingIntegral Q δ 𝓜₁ ≤ ENNReal.ofReal (3 * √(1 + K) * √δ) := by
  set c := √(1 + K) with hcdef
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) δ,
      entropyIntegrand (bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) 𝓜₁)
        ≤ ENNReal.ofReal c + ENNReal.ofReal c * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) :=
    fun ε hε => entropyIntegrand_l2BracketingNumber_monotoneEnvelopeClass_one_le Q hK0 hK hε.1
      (hε.2.trans hδ1)
  have hmeas : Measurable fun ε : ℝ => ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  unfold l2BracketingIntegral bracketingIntegral
  calc ∫⁻ ε in Ioc 0 δ, entropyIntegrand
        (bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) 𝓜₁)
      ≤ ∫⁻ ε in Ioc 0 δ, (ENNReal.ofReal c +
          ENNReal.ofReal c * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal c * ENNReal.ofReal δ +
          ENNReal.ofReal c * ENNReal.ofReal (2 * √δ) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ hmeas, lintegral_Ioc_rpow_neg_half hδ0]
    _ ≤ ENNReal.ofReal (3 * c * √δ) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : √δ ≤ 1 := by
          have := Real.sqrt_le_sqrt hδ1
          rwa [Real.sqrt_one] at this
        have h2 : δ = √δ * √δ := (Real.mul_self_sqrt hδ0).symm
        have hsδ : δ ≤ √δ := by nlinarith [Real.sqrt_nonneg δ]
        have hc0 : 0 ≤ c := Real.sqrt_nonneg _
        nlinarith

/-- **Non-vacuity of Theorem 2.8.4 for an infinite class**: the nondecreasing functions
`f : ℝ → [0, 1]` (envelope `1`) are Donsker and pre-Gaussian uniformly over an arbitrary family
`P : ι → Measure ℝ` of probability measures (for instance all of them), with the limits the tight
`P`-Brownian bridges: every hypothesis of `exists_uniformPreGaussian_uniformDonsker_of_l2Bracketing`
is discharged, the uniform bracketing condition by Theorem 2.7.9
(`l2BracketingIntegral_monotoneEnvelopeClass_one_le`). The limit marginals are nondegenerate:
for `f = 1_{[t, ∞)}` the variance is `P[t, ∞) (1 − P[t, ∞))`. -/
theorem exists_uniformPreGaussian_uniformDonsker_monotone {ι : Type*} (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] :
    ∃ L : ι → Measure (LInf 𝓜₁), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓜₁), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → 𝓜₁) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : ℝ → ℝ) ξ - ∫ x, (g j : ℝ → ℝ) x ∂P i) *
              ((g k : ℝ → ℝ) ξ - ∫ x, (g k : ℝ → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → ℝ) => empProcLInf (P i) (integrable_const (1 : ℝ))
          abs_le_one_of_mem_monotoneEnvelopeClass_one y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : 𝓜₁ => eLpNorm ((f : ℝ → ℝ) - (g : ℝ → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (integrable_const (1 : ℝ))
            abs_le_one_of_mem_monotoneEnvelopeClass_one y) (L i) ≤ ε := by
  obtain ⟨K₀, hK₀⟩ := exists_log_lpBracketingNumber_monotoneUnitClass_le
    (by norm_num : (1 : ℝ) ≤ 2)
  set K := max K₀ 0 with hKdef
  have hK : ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
        Real.log (lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε)
          monotoneUnitClass).toNat ≤ K / ε := fun Q hQ ε hε hε1 => by
    obtain ⟨h1, h2⟩ := hK₀ Q hQ ε hε hε1
    exact ⟨h1, h2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hε.le)⟩
  refine exists_uniformPreGaussian_uniformDonsker_of_l2Bracketing (P := P) (𝓕 := 𝓜₁)
    ⟨fun _ => (0 : ℝ), monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    (fun f hf => hf.1.measurable) measurable_const (fun _ => zero_le_one)
    abs_le_one_of_mem_monotoneEnvelopeClass_one (isUniformlySqIntegrable_one P)
    (fun _ => integrable_const (1 : ℝ)) fun ε hε => ?_
  set c := 3 * √(1 + K) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨min 1 ((ε / c) ^ 2), lt_min one_pos (by positivity), fun i => ?_⟩
  refine (l2BracketingIntegral_monotoneEnvelopeClass_one_le (P i) (le_max_right _ _) hK
    (by positivity) (min_le_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc 3 * √(1 + K) * √(min 1 ((ε / c) ^ 2)) ≤ c * √((ε / c) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) hc0.le
    _ = c * (ε / c) := by rw [Real.sqrt_sq (by positivity)]
    _ = ε := by field_simp

/-- A constant `K ≥ 0` in the uniform bracketing bound `log N_[](ε) ≤ K/ε` of Theorem 2.7.9. -/
private theorem exists_nonneg_log_lpBracketingNumber_monotoneUnitClass_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
        Real.log (lpBracketingNumber Q (ENNReal.ofReal 2) (ENNReal.ofReal ε)
          monotoneUnitClass).toNat ≤ K / ε := by
  obtain ⟨K₀, hK₀⟩ := exists_log_lpBracketingNumber_monotoneUnitClass_le
    (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨max K₀ 0, le_max_right _ _, fun Q hQ ε hε hε1 => ?_⟩
  obtain ⟨h1, h2⟩ := hK₀ Q hQ ε hε hε1
  exact ⟨h1, h2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hε.le)⟩

/-- **The dominated bracketing integral of the nondecreasing functions into `[0, 1]` is finite,
uniformly over all laws** (Theorem 2.7.9): for every family `P : ι → Measure ℝ` of probability
measures, `∫₀¹ sup_P √(1 + log N_[](ε, 𝓜₁, L₂(P))) dε < ∞`. -/
theorem lintegral_iSup_entropyIntegrand_monotoneEnvelopeClass_one_ne_top {ι : Type*}
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    ∫⁻ s in Ioc 0 1, ⨆ i, entropyIntegrand (l2BracketingNumber (P i) (ENNReal.ofReal s) 𝓜₁)
      ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_nonneg_log_lpBracketingNumber_monotoneUnitClass_le
  have hmeas : Measurable fun ε : ℝ => ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  refine ne_top_of_le_ne_top (b := ∫⁻ s in Ioc 0 1, (ENNReal.ofReal √(1 + K) +
      ENNReal.ofReal √(1 + K) * ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))))) ?_
    (setLIntegral_mono' measurableSet_Ioc fun s hs => iSup_le fun i =>
      entropyIntegrand_l2BracketingNumber_monotoneEnvelopeClass_one_le (P i) hK0 hK hs.1 hs.2)
  rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ hmeas,
    lintegral_Ioc_rpow_neg_half zero_le_one]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

/-- **Non-vacuity of the dominated form of Theorem 2.8.4**: the nondecreasing functions
`f : ℝ → [0, 1]` satisfy every hypothesis of
`exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup` with `F = 1` and `δ₀ = 1`, over an
arbitrary family `P : ι → Measure ℝ` of probability measures. -/
theorem exists_uniformPreGaussian_uniformDonsker_monotone_of_lintegral_iSup {ι : Type*}
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    ∃ L : ι → Measure (LInf 𝓜₁), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓜₁), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → 𝓜₁) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : ℝ → ℝ) ξ - ∫ x, (g j : ℝ → ℝ) x ∂P i) *
              ((g k : ℝ → ℝ) ξ - ∫ x, (g k : ℝ → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → ℝ) => empProcLInf (P i) (integrable_const (1 : ℝ))
          abs_le_one_of_mem_monotoneEnvelopeClass_one y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : 𝓜₁ => eLpNorm ((f : ℝ → ℝ) - (g : ℝ → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (integrable_const (1 : ℝ))
            abs_le_one_of_mem_monotoneEnvelopeClass_one y) (L i) ≤ ε :=
  exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup (P := P) (𝓕 := 𝓜₁)
    ⟨fun _ => (0 : ℝ), monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    (fun _ hf => hf.1.measurable) measurable_const (fun _ => zero_le_one)
    abs_le_one_of_mem_monotoneEnvelopeClass_one (isUniformlySqIntegrable_one P)
    (fun _ => integrable_const (1 : ℝ)) one_pos
    (lintegral_iSup_entropyIntegrand_monotoneEnvelopeClass_one_ne_top P)

/-- **Non-vacuity of Theorem 2.8.4 under the book's hypotheses**: the nondecreasing functions
`f : ℝ → [0, 1]` satisfy every hypothesis of
`exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup_std` with `F = 1`
(`‖1‖_{P,2} = 1`), over an arbitrary family `P : ι → Measure ℝ` of probability measures. -/
theorem exists_uniformPreGaussian_uniformDonsker_monotone_of_lintegral_iSup_std {ι : Type*}
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    ∃ L : ι → Measure (LInf 𝓜₁), (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓜₁), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ L i K) ∧
      (∀ (N : ℕ) (g : Fin N → 𝓜₁) i,
        (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
          multivariateGaussian 0 (Matrix.of fun j k =>
            ∫ ξ, ((g j : ℝ → ℝ) ξ - ∫ x, (g j : ℝ → ℝ) x ∂P i) *
              ((g k : ℝ → ℝ) ξ - ∫ x, (g k : ℝ → ℝ) x ∂P i) ∂P i)) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun n (y : Fin n → ℝ) => empProcLInf (P i) (integrable_const (1 : ℝ))
          abs_le_one_of_mem_monotoneEnvelopeClass_one y) atTop (L i)) ∧
      (∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
        L i {z | ENNReal.ofReal x <
          lInfModulus (fun f g : 𝓜₁ => eLpNorm ((f : ℝ → ℝ) - (g : ℝ → ℝ)) 2 (P i)) δ z} ≤
            ENNReal.ofReal η) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (integrable_const (1 : ℝ))
            abs_le_one_of_mem_monotoneEnvelopeClass_one y) (L i) ≤ ε := by
  have h1 : ∀ i, (eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 (P i)).toReal = 1 := fun i => by
    rw [eLpNorm_const (1 : ℝ) two_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp
  refine exists_uniformPreGaussian_uniformDonsker_of_lintegral_iSup_std (P := P) (𝓕 := 𝓜₁)
    ⟨fun _ => (0 : ℝ), monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    (fun _ hf => hf.1.measurable) measurable_const (fun _ => zero_le_one)
    abs_le_one_of_mem_monotoneEnvelopeClass_one (isUniformlySqIntegrable_one P)
    (fun _ => integrable_const (1 : ℝ)) ?_
  simpa only [h1, mul_one] using lintegral_iSup_entropyIntegrand_monotoneEnvelopeClass_one_ne_top P

end Monotone

end EmpiricalProcess
