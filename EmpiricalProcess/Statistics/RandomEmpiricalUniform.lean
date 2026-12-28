/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalMaximal
import EmpiricalProcess.Maximal.UniformEntropyVariance

/-!
# Random empirical processes: the uniform-entropy maximal-inequality steps

van der Vaart and Wellner (2023), §3.13.1 and §3.13.3: the uniform-entropy cases of Theorems
3.13.5 and 3.13.8 (pp. 570–572) and of Lemma 3.13.13 (p. 574), and Lemma 3.13.14 (p. 575). The
companion file `EmpiricalProcess.Statistics.RandomEmpirical` proves the theorems from a modulus
hypothesis (`AsympL2NullModulus`, or its rate form);
`EmpiricalProcess.Statistics.RandomEmpiricalMaximal` discharges it under bracketing entropy, and
this file under uniform entropy, for classes that depend on `n`.

## Main results

* `eventually_measure_empModulus_le_of_uniformEntropy_envelope`: on `(𝒳ⁿ, Pⁿ)`, for countable
  classes `𝓖ₙ` with Lindeberg envelopes `Fₙ` and `J(δₙ, 𝓖ₙ | Fₙ) → 0` for every `δₙ → 0`, the
  modulus `sup {|𝔾ₙ(f − g)| : f, g ∈ 𝓖ₙ, ‖f − g‖_{P,2} < δ}` is small in probability for some
  fixed `δ > 0`, eventually. Its i.i.d. form `asympL2NullModulus_of_uniformEntropy_envelope`.
* `tendsto_lintegral_sqDev_of_uniformEntropy_lindeberg`: the uniform law of large numbers for
  the squared differences of classes depending on `n` (the Glivenko–Cantelli step of the proof
  of Theorem 3.13.5, p. 571).
* `tendsto_measure_sup_empProc_of_uniformEntropy_envelope`: **Lemma 3.13.13**, uniform-entropy
  case.
* `tendsto_measure_sup_empProc_sub_of_uniformEntropy_envelope`: **Theorem 3.13.5**,
  uniform-entropy case, with the book's entropy hypothesis on `𝓕ₙ = {f_{θ,η} : η ∈ Hₙ}` and
  `η₀ ∈ Hₙ`.
* `tendsto_measure_exists_empProc_gt_of_uniformEntropy_rate` (product space, through
  Theorem 2.14.2) and `tendsto_measure_sup_empProc_sub_of_uniformEntropy_rate`:
  **Theorem 3.13.8**, uniform-entropy case.
* `tendsto_measure_sup_empProc_comp_of_uniformEntropy`: **Lemma 3.13.14**, for compositions
  `φ ∘ gₙ − φ ∘ g₀` with arbitrary measurable maps `gₙ, g₀` into any measurable space.
* Entropy permanence: `uniformEntropyIntegral_union_le`
  (`J(δ, A ∪ B | F_A + F_B) ≤ J(δ, A | F_A) + J(δ, B | F_B) + 2δ ψ₂⁻¹(1)`, a case of
  Theorem 2.10.22), `uniformEntropyIntegral_insert_zero_le`, `uniformEntropyIntegral_comp_le`
  (`J(δ, {φ ∘ g} | env ∘ g) ≤ J(δ, Φ | env)`); Lindeberg conditions for sums and dominated
  envelopes (`tendsto_lindeberg_add`, `tendsto_lindeberg_of_le`).
* Non-vacuity, for an i.i.d. sample with any law and the classes
  `{η (θ g₁ + (1 − θ) g₂) : θ, η ∈ [0, 1] ∩ ℚ}` (inside the span of two bounded functions, hence
  VC-subgraph): `tendsto_measure_sup_empProc_rationalMixture_shrinking` (Lemma 3.13.13),
  `tendsto_measure_sup_empProc_rationalMixture` (Theorem 3.13.5, any consistent rational
  estimator), `tendsto_measure_sup_empProc_rationalMixture_of_rate` (Theorem 3.13.8, e.g.
  `rₙ = n^{-1/4}`), `tendsto_measure_sup_empProc_comp_rationalMixture` (Lemma 3.13.14, with
  `1`-Lipschitz `g₁, g₂`, `gₙ = η₀ + n^{-1/2} h₀`, `h₀ ∈ L₂(P)`).

## Deviations from the book (the library's conventions)

* **Classes in this file** are countable (the book: `𝓕_{n,δ}` and `𝓕ₙ²` `P`-measurable, or
  "suitably measurable"); all suprema are then measurable. The arbitrary P-measurable
  shrinking-class theorem is `tendsto_measure_sup_empProc_of_pMeasurable_uniformEntropy`
  in `RandomEmpiricalPMeasurableLocal`, with literal outer means/probabilities. Its localized
  classes and ambient squared classes are separately P-measurable. The non-pointwise
  singleton-spike model is `SingletonSpikes.nonpointwise_spikes_example`.
  `RandomEmpiricalPMeasurableVariance` extends Theorem 2.14.2 to an outer centered mean;
  `RandomEmpiricalPMeasurableRate` supplies the quantitative rate with closed localized
  classes and their localized squares separately P-measurable. The positive-radius,
  non-pointwise model and its sample-dependent nuisance are in
  `RandomEmpiricalPMeasurableModels`. General composition with explicit actual-difference
  and squared-difference P-measurability is in `RandomEmpiricalPMeasurableComposition`;
  `RandomEmpiricalCompositionSpikes` discharges those conditions without pointwise approximants.
* **Entropy integral.** `uniformEntropyIntegral` uses packing numbers, `ψ₂⁻¹(m) = √log(1 + m)`
  and the supremum over empirical measures (see `EmpiricalProcess.Maximal.UniformEntropy`); it is
  compared with the source's open external L2 covering integral in
  `Statistics.CoveringUniformEntropy`, using safe doubled radii and the finitely discrete source
  supremum. The full source supremum dominates that subfamily for nonempty classes or the same
  stated empty-class convention. Source-shaped P-measurable variance, rate and composition
  statements follow. The packing integrand is not bounded below by `1`; where the book uses
  `J(δ) ≥ δ` (Theorem 3.13.8) the term `δ` is added explicitly or absorbed using an eligible
  unit-envelope law in the source-shaped version.
* **Lindeberg condition** (p. 570): `‖Fₙ‖_{P,2} ≤ C` for all `n` (equivalent to `P Fₙ² = O(1)`
  for the asymptotic statements here) and the strict tail
  `P Fₙ² 1{Fₙ > ε √n} → 0`; the envelopes are nonnegative.
* **Pairs instead of differences.** The modulus is taken over pairs of a class, which is how the
  book's reduction to `f_{θ,η₀} = 0` in Theorem 3.13.5 is carried out (with `η₀ ∈ Hₙ`) and how
  Lemma 3.13.13 is obtained (with `0` added to the class). Theorem 3.13.8 is stated, as in the
  bracketing case, with its hypotheses on the difference classes, and with (3.13.7) read as
  `sup_θ ‖f_{θ,η̂ₙ} − f_{θ,η₀}‖_{P,2} = O*_P(rₙ)`.
  Thus squared risk has rate `O*_P(rₙ²)` and entropy is evaluated at radius `rₙ`;
  the literal printed squared-risk premise at its printed entropy radius is not asserted
  to suffice. Actual difference-class control remains explicit in the P-measurable rate.
  The printed base subtraction does not follow from entropy of the original classes alone:
  `BaseClassCounterexample.exists_isDonsker_not_tendsto_sup_empProc` and
  `BaseClassCounterexample.exists_entropy_not_tendsto_sup_empProc` in
  `RandomEmpiricalBaseCounterexample` refute the literal statements without base/difference control,
  the latter through the bracketing branch. The literal rate statement is likewise refuted by
  `BaseClassCounterexample.exists_entropy_rate_not_tendsto_sup_empProc` in
  `RandomEmpiricalRateCounterexample`, with exact source bracketing entropy and rate balance.
  This is independent of the separate norm-versus-squared-risk discrepancy.
  The corrected P-measurable theorem
  `tendsto_measure_sup_empProc_sub_of_pMeasurable_uniformEntropy` in
  `RandomEmpiricalPMeasurableApplication` imposes control of the actual differences, keeping
  closed-localized and ambient-square measurability explicit. The valid positive theorems
  in this file, including their stated base inclusion, remain unchanged.
* **Proof of the Glivenko–Cantelli step.** The book bounds covering numbers of `𝓕ₙ²` in
  `L₁(ℙₙ)` and appeals to an extension of Theorem 2.4.3; here the squared differences are
  truncated at `ε √n` and the uniform-entropy bound for the truncated squares in `L₂(ℙₙ)`
  (`lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy`) is combined with the Lindeberg
  tail. The book's Problem 3.13.3 is `exists_pos_eventually_of_forall_tendsto_zero` with
  `J(a τ) ≤ a J(τ)` for `a ≥ 1` (the problem itself, in the book's form, is
  `exists_eventually_setLIntegral_le_of_forall_tendsto`).
* **Lemma 3.13.14** assumes `J(τ, Φ | env) → 0` as `τ ↓ 0` (the book: `J(1, Φ | env) < ∞`),
  see `tendsto_measure_sup_empProc_comp_of_uniformEntropy`. For a fixed class with a
  measurable envelope, `tendsto_uniformEntropyIntegral_zero_of_ne_top` in
  `RandomEmpiricalFiniteEntropy` now derives this from finite library `J(1)`, keeping the
  supremum outside the integral. The general P-measurable composition theorem uses that
  finite-entropy hypothesis directly. `Statistics.CoveringUniformEntropy` supplies the formal open
  external covering comparison and the source-shaped finite-entropy composition theorem,
  with the finitely discrete and empty-class conventions stated there.

## Not formalized

* Lemmas 3.13.17–3.13.19 (pp. 577–579) are in
  `EmpiricalProcess.Statistics.RandomEmpiricalConditional` (Lemma 3.13.17 for `d = 1`, with
  conditions (i)–(ii) of Theorem 3.13.9, the uniform-entropy part, as hypotheses); those
  conditions, and the random empirical process part of Corollary 3.13.20 (Kendall's process),
  are in `EmpiricalProcess.Statistics.RandomEmpiricalSurvival`.
* Corollary 3.13.21 (the copula process, p. 583) is refuted even under uniform continuous
  marginals by `not_weakConv_copulaRotationCubeProc_canon`. Its proof uses the false
  Lemma 3.13.16 (see `EmpiricalProcess.Statistics.RandomEmpirical`).
  Lemma 3.13.15 in full is in `EmpiricalProcess.Statistics.RandomEmpiricalLipschitz`.
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Entropy of unions -/

/-- `ψ₂⁻¹(a + b) ≤ ψ₂⁻¹(a) + ψ₂⁻¹(b)`, from `1 + a + b ≤ (1 + a)(1 + b)` and subadditivity of
the square root. -/
theorem youngInv_psiExp_two_add_le (a b : ℝ≥0∞) :
    youngInv (psiExp 2) (a + b) ≤ youngInv (psiExp 2) a + youngInv (psiExp 2) b := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  have hab : a + b ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ha, hb⟩
  rw [youngInv_psiExp one_le_two hab, youngInv_psiExp one_le_two ha,
    youngInv_psiExp one_le_two hb, ENNReal.toReal_add ha hb]
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  have hla : 0 ≤ Real.log (1 + a.toReal) := Real.log_nonneg (by linarith)
  have hlb : 0 ≤ Real.log (1 + b.toReal) := Real.log_nonneg (by linarith)
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hla _) (Real.rpow_nonneg hlb _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [← Real.sqrt_eq_rpow]
  have hlog : Real.log (1 + (a.toReal + b.toReal)) ≤
      Real.log (1 + a.toReal) + Real.log (1 + b.toReal) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  calc Real.sqrt (Real.log (1 + (a.toReal + b.toReal)))
      ≤ Real.sqrt (Real.log (1 + a.toReal) + Real.log (1 + b.toReal)) := Real.sqrt_le_sqrt hlog
    _ ≤ _ := sqrt_add_le_add_sqrt hla hlb

/-- Packing numbers are subadditive under unions (in `ℕ∞`). -/
theorem lpPackingNumber_union_le_add (r : ℝ≥0∞) (Q : Measure 𝒳) (ε : ℝ≥0∞)
    (A B : Set (𝒳 → ℝ)) :
    lpPackingNumber r Q ε (A ∪ B) ≤ lpPackingNumber r Q ε A + lpPackingNumber r Q ε B := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  have hSAB : S = (S ∩ A) ∪ (S ∩ B) := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hS]
  rw [hSAB]
  refine (encard_union_le _ _).trans (add_le_add ?_ ?_)
  · exact le_iSup_of_le (S ∩ A) (le_iSup_of_le inter_subset_right
      (le_iSup_of_le (hsep.mono inter_subset_left) le_rfl))
  · exact le_iSup_of_le (S ∩ B) (le_iSup_of_le inter_subset_right
      (le_iSup_of_le (hsep.mono inter_subset_left) le_rfl))

/-- A class of measurable functions dominated by an envelope of norm `0` in `L₂(Q)` has packing
number at most `1` at every radius. -/
theorem lpPackingNumber_le_one_of_eLpNorm_envelope_eq_zero {Q : Measure 𝒳} {A : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hAm : ∀ f ∈ A, Measurable f) (hAF : ∀ f ∈ A, ∀ z, |f z| ≤ F z)
    (hF0 : eLpNorm F 2 Q = 0) (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q ε A ≤ 1 := by
  have h0 : ∀ f ∈ A, eLpNorm f 2 Q = 0 := fun f hf => le_antisymm
    ((eLpNorm_mono_real (hAm f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact hAF f hf z).trans hF0.le) bot_le
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  refine encard_le_one_iff.2 fun f g hf hg => by_contra fun hne => ?_
  have h := hsep hf hg hne
  have hle : eLpNorm (f - g) 2 Q ≤ 0 := by
    calc eLpNorm (f - g) 2 Q ≤ eLpNorm f 2 Q + eLpNorm g 2 Q :=
          eLpNorm_sub_le one_le_two
      _ = 0 := by rw [h0 f (hS hf), h0 g (hS hg), add_zero]
  exact absurd (h.trans_le hle) (not_lt.2 bot_le)

/-- One part of the union bound: at a sample `y`, for a class `A` with envelope `F_A ≥ 0` and a
larger envelope `G ≥ F_A`, the entropy integral of `A` standardized by `G` is at most
`J(δ, A | F_A) + δ ψ₂⁻¹(1)`. The second term covers samples with `‖F_A‖ₙ = 0`, which the
supremum defining `J(δ, A | F_A)` excludes. -/
theorem setLIntegral_entropy_le_of_envelope_le {A : Set (𝒳 → ℝ)} {FA G : 𝒳 → ℝ}
    (hG : Measurable G) (hAm : ∀ f ∈ A, Measurable f)
    (hAF : ∀ f ∈ A, ∀ z, |f z| ≤ FA z) {n : ℕ} (y : Fin n → 𝒳)
    (hle : eLpNorm FA 2 (empiricalMeasure y) ≤ eLpNorm G 2 (empiricalMeasure y)) (δ : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (lpPackingNumber 2 (empiricalMeasure y)
        ((u * (eLpNorm G 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) A) ≤
      uniformEntropyIntegral A FA δ + ENNReal.ofReal δ * youngInv (psiExp 2) 1 := by
  set Q := empiricalMeasure y
  by_cases h0 : eLpNorm FA 2 Q = 0
  · refine le_add_left ?_
    calc ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (lpPackingNumber 2 Q
          ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) A)
        ≤ ∫⁻ _ in Ioc (0 : ℝ) δ, youngInv (psiExp 2) 1 := by
          refine lintegral_mono fun u => youngInv_mono _ ?_
          rw [← ENat.toENNReal_one]
          exact ENat.toENNReal_le.2
            (lpPackingNumber_le_one_of_eLpNorm_envelope_eq_zero hAm hAF h0 _)
      _ = ENNReal.ofReal δ * youngInv (psiExp 2) 1 := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  · refine le_add_right ?_
    refine le_trans ?_ (sampleEntropyIntegral_le_uniform A FA y h0 δ)
    refine setLIntegral_mono' measurableSet_Ioc fun u hu => youngInv_mono _ ?_
    refine ENat.toENNReal_le.2 (lpPackingNumber_anti ?_)
    have hGt : eLpNorm G 2 Q ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hG
    exact_mod_cast Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hGt hle) hu.1.le)

/-- **Uniform entropy of a union** (a case of the permanence argument of Theorem 2.10.22,
van der Vaart and Wellner 2023, p. 290, in the library's packing / `ψ₂⁻¹` form): for classes
`A`, `B` of measurable functions with measurable envelopes `F_A, F_B ≥ 0`,
`J(δ, A ∪ B | F_A + F_B) ≤ J(δ, A | F_A) + J(δ, B | F_B) + 2 δ ψ₂⁻¹(1)`. The term `2 δ ψ₂⁻¹(1)`
accounts for samples at which one of the envelopes vanishes. -/
theorem uniformEntropyIntegral_union_le {A B : Set (𝒳 → ℝ)} {FA FB : 𝒳 → ℝ}
    (hFA : Measurable FA) (hFB : Measurable FB) (hFA0 : ∀ z, 0 ≤ FA z) (hFB0 : ∀ z, 0 ≤ FB z)
    (hAm : ∀ f ∈ A, Measurable f) (hBm : ∀ f ∈ B, Measurable f)
    (hAF : ∀ f ∈ A, ∀ z, |f z| ≤ FA z) (hBF : ∀ f ∈ B, ∀ z, |f z| ≤ FB z) (δ : ℝ) :
    uniformEntropyIntegral (A ∪ B) (FA + FB) δ ≤
      uniformEntropyIntegral A FA δ + uniformEntropyIntegral B FB δ +
        2 * (ENNReal.ofReal δ * youngInv (psiExp 2) 1) := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun _ => ?_
  set Q := empiricalMeasure y
  set G := FA + FB with hGdef
  have hG : Measurable G := hFA.add hFB
  have hleA : eLpNorm FA 2 Q ≤ eLpNorm G 2 Q := eLpNorm_mono_real hFA.aestronglyMeasurable
    fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFA0 z)]
      simp only [hGdef, Pi.add_apply]
      linarith [hFB0 z]
  have hleB : eLpNorm FB 2 Q ≤ eLpNorm G 2 Q := eLpNorm_mono_real hFB.aestronglyMeasurable
    fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFB0 z)]
      simp only [hGdef, Pi.add_apply]
      linarith [hFA0 z]
  unfold sampleEntropyIntegral
  calc ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (lpPackingNumber 2 Q
        ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) (A ∪ B))
      ≤ ∫⁻ u in Ioc (0 : ℝ) δ, (youngInv (psiExp 2) (lpPackingNumber 2 Q
          ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) A) +
        youngInv (psiExp 2) (lpPackingNumber 2 Q
          ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) B)) := by
        refine lintegral_mono fun u => ?_
        refine le_trans (youngInv_mono _ ?_) (youngInv_psiExp_two_add_le _ _)
        rw [← ENat.toENNReal_add]
        exact ENat.toENNReal_le.2 (lpPackingNumber_union_le_add _ _ _ _ _)
    _ = (∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (lpPackingNumber 2 Q
          ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) A)) +
        ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (lpPackingNumber 2 Q
          ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) B) :=
        lintegral_add_left (antitone_sampleEntropyIntegrand A G y).measurable _
    _ ≤ (uniformEntropyIntegral A FA δ + ENNReal.ofReal δ * youngInv (psiExp 2) 1) +
        (uniformEntropyIntegral B FB δ + ENNReal.ofReal δ * youngInv (psiExp 2) 1) :=
        add_le_add (setLIntegral_entropy_le_of_envelope_le hG hAm hAF y hleA δ)
          (setLIntegral_entropy_le_of_envelope_le hG hBm hBF y hleB δ)
    _ = _ := by ring

/-- **Adding the zero function** to a class costs at most `2 δ ψ₂⁻¹(1)` in the uniform entropy
integral: `J(δ, 𝓕 ∪ {0} | F) ≤ J(δ, 𝓕 | F) + 2 δ ψ₂⁻¹(1)` for a class of measurable functions
with a measurable envelope `F ≥ 0`. -/
theorem uniformEntropyIntegral_insert_zero_le {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (δ : ℝ) :
    uniformEntropyIntegral (insert 0 𝓕) F δ ≤
      uniformEntropyIntegral 𝓕 F δ + 2 * (ENNReal.ofReal δ * youngInv (psiExp 2) 1) := by
  have hJ0 : uniformEntropyIntegral ({0} : Set (𝒳 → ℝ)) 0 δ = 0 := by
    refine le_antisymm (iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_) bot_le
    exact absurd (by simp) hy
  have h := uniformEntropyIntegral_union_le (A := 𝓕) (B := {0}) (FA := F) (FB := 0) hF
    measurable_const hF0 (fun _ => le_rfl) h𝓕m (by rintro _ rfl; exact measurable_const)
    h𝓕F (by rintro _ rfl z; simp) δ
  rw [hJ0, add_zero, add_zero, union_comm, ← insert_eq] at h
  exact h

/-! ### The uniform law of large numbers for squares, classes depending on `n` -/

/-- **The truncated bound for the squared differences under uniform entropy**, for a fixed `n`
and truncation level `M > 0` (proof of Theorem 2.5.2, p. 193, as in
`tendsto_lintegral_sqDev_of_uniformEntropy`, before letting `n → ∞`):
`E sup_{f,g ∈ 𝓖} |(ℙₙ − P)(f − g)²| ≤ 2 n^{-1/2} C (1 + P(F + 1)²) + 2 P(4F² 1{F > M})`, with
`C = K · 2 · 16 M · J(1, 𝓖 | F)`, `K = rademacherConst`. -/
theorem lintegral_sqDev_le_of_uniformEntropy (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (h𝓖F : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 P) {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (rademacherConst * (2 * ENNReal.ofReal (16 * M) * uniformEntropyIntegral 𝓖 F 1) +
          rademacherConst * (2 * ENNReal.ofReal (16 * M) * uniformEntropyIntegral 𝓖 F 1) *
            ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P)) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P := by
  set C' : ℝ≥0∞ := rademacherConst * (2 * ENNReal.ofReal (16 * M) *
    uniformEntropyIntegral 𝓖 F 1) with hC'
  have hCy : ∀ y : Fin n → 𝒳,
      ∫⁻ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C' + C' * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) := by
    intro y
    calc _ ≤ _ := lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy hFm h𝓖m h𝓖F hM hn y
      _ = ENNReal.ofReal (Real.sqrt n)⁻¹ * (C' * eLpNorm F 2 (empiricalMeasure y)) := by
          rw [hC']; ring
      _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (C' * (1 + (n : ℝ≥0∞)⁻¹ *
            ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) := by
          gcongr
          exact eLpNorm_empiricalMeasure_le_one_add y hFm hF0
      _ = _ := by ring
  exact lintegral_sup_sq_sub_le P h𝓖c h𝓖m hFm hF2 h𝓖F hn hCy

/-- `P(4F² 1{F > M}) = 4 P F² 1{F > M}`. -/
theorem lintegral_sqTail_eq_four_mul (P : Measure 𝒳) (F : 𝒳 → ℝ) (M : ℝ) :
    ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P =
      4 * ∫⁻ z, {z | M < F z}.indicator (fun z => ENNReal.ofReal (F z ^ 2)) z ∂P := by
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun z => ?_
  simp only [sqTail]
  by_cases hz : M < F z
  · rw [indicator_of_mem (show z ∈ {z | F z ≤ M}ᶜ from not_le.2 hz),
      indicator_of_mem (show z ∈ {z | M < F z} from hz), ENNReal.ofReal_mul (by norm_num)]
    simp
  · rw [indicator_of_notMem (show z ∉ {z | F z ≤ M}ᶜ from fun h => h (not_lt.1 hz)),
      indicator_of_notMem (show z ∉ {z | M < F z} from hz)]
    simp

/-- `P(F + 1)² ≤ 2 ‖F‖²_{P,2} + 2` for a probability measure. -/
theorem lintegral_add_one_sq_le (P : Measure 𝒳) [IsProbabilityMeasure P] {F : 𝒳 → ℝ}
    (hFm : Measurable F) :
    ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P ≤ 2 * eLpNorm F 2 P ^ 2 + 2 := by
  rw [eLpNorm_two_sq_eq_lintegral hFm.aestronglyMeasurable]
  calc ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P
      ≤ ∫⁻ z, (2 * ENNReal.ofReal (F z ^ 2) + 2) ∂P := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (F z - 1)])
    _ = 2 * ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂P + 2 := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul 2 (hFm.pow_const 2).ennreal_ofReal, lintegral_const, measure_univ,
          mul_one]

/-- **Uniform law of large numbers for the squared differences, classes depending on `n`** (the
"straightforward extension of the Glivenko–Cantelli theorem to classes of functions that depend
on `n`" in the proof of Theorem 3.13.5, van der Vaart and Wellner 2023, p. 571, here for the
squared differences of the classes): let `𝓖ₙ` be countable classes of measurable functions with
measurable envelopes `Fₙ ≥ 0` satisfying the Lindeberg condition
(`‖Fₙ‖_{P,2} ≤ C` and `P Fₙ² 1{Fₙ > ε √n} → 0` for every `ε > 0`) and with
`J(1, 𝓖ₙ | Fₙ)` bounded for large `n`. Then
`E sup_{f, g ∈ 𝓖ₙ} |(ℙₙ − P)(f − g)²| → 0`.

The proof truncates at `M = ε √n`: the truncated part is at most a multiple of
`ε J(1, 𝓖ₙ | Fₙ) (1 + P(Fₙ + 1)²)` (`lintegral_sqDev_le_of_uniformEntropy`) and the remainder is
the Lindeberg tail. The book uses covering numbers of the squares in `L₁(ℙₙ)`; here the
uniform entropy bound for the truncated squares in `L₂(ℙₙ)` is used. -/
theorem tendsto_lintegral_sqDev_of_uniformEntropy_lindeberg (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓖 : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ}
    (h𝓖c : ∀ n, (𝓖 n).Countable) (h𝓖m : ∀ n, ∀ f ∈ 𝓖 n, Measurable f)
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (h𝓖F : ∀ n, ∀ f ∈ 𝓖 n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < F n z}.indicator
      (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hJ1 : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) 1 ≤ B) :
    Tendsto (fun n : ℕ => ∫⁻ y, sqDev P (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := by
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set A : ℝ≥0∞ := 2 * ENNReal.ofReal C ^ 2 + 2 with hA
  have hAt : A ≠ ⊤ := by finiteness
  set g : ℝ → ℝ≥0∞ := fun e => 2 * (K * (2 * ENNReal.ofReal (16 * e) * B) * (1 + A)) with hg
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun e : ℝ => ENNReal.ofReal (16 * e)) (𝓝[>] 0) (𝓝 0) := by
      have h1' : Tendsto (fun e : ℝ => ENNReal.ofReal (16 * e)) (𝓝 0)
          (𝓝 (ENNReal.ofReal (16 * 0))) :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, ENNReal.ofReal_zero] at h1'
      exact h1'.mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.mul_const
      (b := 1 + A) (ENNReal.Tendsto.const_mul (a := K) (ENNReal.Tendsto.mul_const (b := B)
        (ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr ENNReal.ofNat_ne_top)) (Or.inr hB))
        (Or.inr ENNReal.coe_ne_top)) (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hAt⟩)))
      (Or.inr ENNReal.ofNat_ne_top)
    simpa [hg] using h2
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨e, hge, he⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 hg0) (ε / 2) hε2).and self_mem_nhdsWithin).exists
  have he : 0 < e := he
  have hε8 : 0 < ε / 2 / 8 := ENNReal.div_pos hε2.ne' (by norm_num)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hLind e he)) (ε / 2 / 8) hε8, hJ1,
    eventually_gt_atTop 0] with n hnT hnJ hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hM : 0 < e * Real.sqrt n := mul_pos he hsn
  have hF2n : MemLp (F n) 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hF2 n).trans_lt ENNReal.ofReal_lt_top)
  have hbound := lintegral_sqDev_le_of_uniformEntropy P (h𝓖c n) (h𝓖m n) (hFm n) (hF0 n)
    (h𝓖F n) hF2n hM hn
  have hmul : ENNReal.ofReal (Real.sqrt n)⁻¹ * ENNReal.ofReal (16 * (e * Real.sqrt n)) =
      ENNReal.ofReal (16 * e) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hsn.le)]
    congr 1
    field_simp
  have hI : ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P ≤ A :=
    (lintegral_add_one_sq_le P (hFm n)).trans (by rw [hA]; gcongr; exact hF2 n)
  refine hbound.trans ?_
  rw [lintegral_sqTail_eq_four_mul]
  calc 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
        (K * (2 * ENNReal.ofReal (16 * (e * Real.sqrt n)) *
          uniformEntropyIntegral (𝓖 n) (F n) 1) +
          K * (2 * ENNReal.ofReal (16 * (e * Real.sqrt n)) *
            uniformEntropyIntegral (𝓖 n) (F n) 1) *
            ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P)) +
        2 * (4 * ∫⁻ z, {z | e * Real.sqrt n < F n z}.indicator
          (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P)
      = 2 * (K * (2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
          ENNReal.ofReal (16 * (e * Real.sqrt n))) * uniformEntropyIntegral (𝓖 n) (F n) 1) *
            (1 + ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P)) +
        8 * ∫⁻ z, {z | e * Real.sqrt n < F n z}.indicator
          (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P := by ring
    _ ≤ g e + 8 * (ε / 2 / 8) := by
        rw [hmul]
        simp only [hg]
        gcongr
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    _ = ε := ENNReal.add_halves ε

/-! ### The modulus of `𝔾ₙ` on classes depending on `n` -/

/-- **The uniform-entropy maximal-inequality step of Lemma 3.13.13 and Theorem 3.13.5**
(van der Vaart and Wellner 2023, pp. 570–571 and 574), on the product space `(𝒳ⁿ, Pⁿ)`: let
`𝓖ₙ` be countable classes of measurable functions with measurable envelopes `Fₙ ≥ 0`
satisfying the Lindeberg condition (`‖Fₙ‖_{P,2} ≤ C`, `P Fₙ² 1{Fₙ > ε √n} → 0` for every
`ε > 0`), and with `J(δₙ, 𝓖ₙ | Fₙ) → 0` for every sequence `δₙ → 0` of positive numbers. Then
for every `x, η > 0` there is `δ > 0` such that eventually
`Pⁿ(sup {|𝔾ₙ(f − g)| : f, g ∈ 𝓖ₙ, ‖f − g‖_{P,2} < δ} > x) ≤ η`.

As in the book, the proof bounds the expected modulus by Theorem 2.14.1 at a fixed sample
(here in the affine form of the proof of Theorem 2.5.2,
`exists_lintegral_rademacher_pairs_le_uniformEntropy` and `lintegral_empModulus_le_of_affine`)
and controls the empirical `L₂` radius by a uniform law of large numbers for the squared
differences of the classes (`tendsto_lintegral_sqDev_of_uniformEntropy_lindeberg`). The book's
Problem 3.13.3 (boundedness of `J(1, 𝓖ₙ | Fₙ)`) is the step
`exists_pos_eventually_of_forall_tendsto_zero` together with `J(a τ) ≤ a J(τ)` for `a ≥ 1`
(the problem itself is `exists_eventually_setLIntegral_le_of_forall_tendsto`).

Compared with the book: the classes are countable (the book: `𝓕_{n,δ}` and `𝓕ₙ²`
`P`-measurable); the modulus is over pairs, which also covers the book's reduction to the
differences `f_{θ,η} − f_{θ,η₀}`; the entropy integral is the library's
`uniformEntropyIntegral` (packing numbers, `ψ₂⁻¹`, empirical measures), and the Lindeberg tail
is the strict form `Fₙ > ε √n`. -/
theorem eventually_measure_empModulus_le_of_uniformEntropy_envelope (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓖 : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ}
    (h𝓖c : ∀ n, (𝓖 n).Countable) (h𝓖m : ∀ n, ∀ f ∈ 𝓖 n, Measurable f)
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (h𝓖F : ∀ n, ∀ f ∈ 𝓖 n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < F n z}.indicator
      (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P) atTop (𝓝 0))
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (𝓖 n) (F n) (δs n)) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal x < empModulus P (𝓖 n) δ y} ≤ η := by
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n => hηt ▸ le_top⟩
  set ε : ℝ≥0∞ := η * ENNReal.ofReal x with hε
  have hε0 : 0 < ε := ENNReal.mul_pos hη.ne' (ENNReal.ofReal_pos.2 hx).ne'
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε0.ne' (by norm_num)
  obtain ⟨K, hK⟩ := exists_lintegral_rademacher_pairs_le_uniformEntropy (𝒳 := 𝒳)
  -- the level `b` of the entropy integral at `τ`
  have hb0 : Tendsto (fun b : ℝ => 2 * ((K : ℝ≥0∞) * ENNReal.ofReal b) * ENNReal.ofReal C)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun b : ℝ => ENNReal.ofReal b) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C) (ENNReal.Tendsto.const_mul
      (a := 2) (ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) h0 (Or.inr ENNReal.coe_ne_top))
      (Or.inr ENNReal.ofNat_ne_top)) (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  obtain ⟨b, hbε, hb⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 hb0) (ε / 3) hε3).and self_mem_nhdsWithin).exists
  have hb : 0 < b := hb
  -- the level τ
  obtain ⟨τ₀, hτ₀, hevτ⟩ := exists_pos_eventually_of_forall_tendsto_zero
    (Q := fun n τ => uniformEntropyIntegral (𝓖 n) (F n) τ ≤ ENNReal.ofReal b)
    fun δs hpos hlim => ENNReal.tendsto_nhds_zero.1 (hJ δs hpos hlim) _
      (ENNReal.ofReal_pos.2 hb)
  set τ := min τ₀ 1 with hτdef
  have hτ : 0 < τ := lt_min hτ₀ one_pos
  have hτ1 : τ ≤ 1 := min_le_right _ _
  set B₂ : ℝ≥0∞ := ENNReal.ofReal (2 / τ) * ENNReal.ofReal b with hB₂
  have hB₂t : B₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hevτ' : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) τ ≤ ENNReal.ofReal b :=
    hevτ.mono fun n hn => (uniformEntropyIntegral_mono _ _ (min_le_left _ _)).trans hn
  have hev2 : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) 2 ≤ B₂ := by
    filter_upwards [hevτ'] with n hn
    have ha : 1 ≤ 2 / τ := by rw [le_div_iff₀ hτ]; linarith
    have h := uniformEntropyIntegral_mul_le (𝓖 n) (F n) ha τ
    rw [div_mul_cancel₀ _ hτ.ne'] at h
    exact h.trans (mul_le_mul_right hn _)
  have hev1 : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) 1 ≤ B₂ :=
    hev2.mono fun n hn => (uniformEntropyIntegral_mono _ _ one_le_two).trans hn
  have hULLN := tendsto_lintegral_sqDev_of_uniformEntropy_lindeberg P h𝓖c h𝓖m hFm hF0 h𝓖F hF2
    hLind hB₂t hev1
  set B : ℝ≥0∞ := K * B₂ * (ENNReal.ofReal τ)⁻¹ with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hB₂t)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hτ).ne')
  -- the choice of `δ`
  have h2 : Tendsto (fun δ : ℝ => 2 * (B * (ENNReal.ofReal δ + ENNReal.ofReal δ / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hδ0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := B)
      (hδ0.add (ENNReal.Tendsto.div_const (b := 2) hδ0 (Or.inr two_ne_zero))) (Or.inr hBt))
      (Or.inr ENNReal.ofNat_ne_top)
    simpa using this
  obtain ⟨δ, hδε, hδ0⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h2) (ε / 3) hε3).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ0
  refine ⟨δ, hδ, ?_⟩
  -- the choice of `n`
  have h3 : Tendsto (fun n : ℕ => 2 * (B * ((∫⁻ y, sqDev P (𝓖 n) y
      ∂(Measure.pi fun _ : Fin n => P)) / ENNReal.ofReal δ / 2))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := B)
      (ENNReal.Tendsto.div_const (b := 2) (ENNReal.Tendsto.div_const (b := ENNReal.ofReal δ)
        hULLN (Or.inr (ENNReal.ofReal_pos.2 hδ).ne')) (Or.inr two_ne_zero)) (Or.inr hBt))
      (Or.inr ENNReal.ofNat_ne_top)
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h3) (ε / 3) hε3, eventually_gt_atTop 0, hevτ',
    hev2] with n hn hn0 hnτ hn2
  set Pn := Measure.pi fun _ : Fin n => P
  set E := ∫⁻ y, sqDev P (𝓖 n) y ∂Pn
  have hF2n : MemLp (F n) 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hF2 n).trans_lt ENNReal.ofReal_lt_top)
  have hper : ∀ {m : ℕ} (y : Fin m → 𝒳), 0 < m → ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))),
      (∀ p ∈ S, p.1 ∈ 𝓖 n ∧ p.2 ∈ 𝓖 n) →
      ∀ θ : ℝ≥0∞, (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure m) ≤
        ((K : ℝ≥0∞) * ENNReal.ofReal b) * eLpNorm (F n) 2 (empiricalMeasure y) + B * θ := by
    intro m y _ S hS θ hθ
    refine (hK y (𝓖 n) (F n) (hFm n) (h𝓖m n) (h𝓖F n) S hS θ hθ hτ (by linarith)).trans ?_
    calc (K : ℝ≥0∞) * (uniformEntropyIntegral (𝓖 n) (F n) τ *
          eLpNorm (F n) 2 (empiricalMeasure y) +
          uniformEntropyIntegral (𝓖 n) (F n) 2 * (θ / ENNReal.ofReal τ))
        ≤ (K : ℝ≥0∞) * (ENNReal.ofReal b * eLpNorm (F n) 2 (empiricalMeasure y) +
          B₂ * (θ / ENNReal.ofReal τ)) := by gcongr
      _ = _ := by rw [hB]; simp only [div_eq_mul_inv]; ring
  have hint : ∫⁻ y, empModulus P (𝓖 n) δ y ∂Pn ≤ ε := by
    calc ∫⁻ y, empModulus P (𝓖 n) δ y ∂Pn
        ≤ 2 * (((K : ℝ≥0∞) * ENNReal.ofReal b) * eLpNorm (F n) 2 P +
            B * (ENNReal.ofReal δ + (E / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2)) :=
          lintegral_empModulus_le_of_affine (h𝓖c n) (h𝓖m n) (hFm n) (h𝓖F n) hF2n hper hδ hn0
      _ = 2 * ((K : ℝ≥0∞) * ENNReal.ofReal b) * eLpNorm (F n) 2 P +
            2 * (B * (ENNReal.ofReal δ + ENNReal.ofReal δ / 2)) +
            2 * (B * (E / ENNReal.ofReal δ / 2)) := by
          rw [ENNReal.add_div]
          ring
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by
          refine add_le_add (add_le_add (le_trans ?_ hbε) hδε) hn
          gcongr
          exact hF2 n
      _ = ε := ENNReal.add_thirds ε
  have hZm := measurable_empModulus P (h𝓖c n) (h𝓖m n) δ n
  calc Pn {y | ENNReal.ofReal x < empModulus P (𝓖 n) δ y}
      ≤ Pn {y | ENNReal.ofReal x ≤ empModulus P (𝓖 n) δ y} :=
        measure_mono fun y (hy : ENNReal.ofReal x < empModulus P (𝓖 n) δ y) =>
          show ENNReal.ofReal x ≤ empModulus P (𝓖 n) δ y from hy.le
    _ ≤ (∫⁻ y, empModulus P (𝓖 n) δ y ∂Pn) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hZm.aemeasurable (ENNReal.ofReal_pos.2 hx).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ε / ENNReal.ofReal x := by gcongr
    _ = η := ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

/-- **The uniform-entropy modulus for an i.i.d. sample**: under the hypotheses of
`eventually_measure_empModulus_le_of_uniformEntropy_envelope` on classes `𝓖ₙ` (with
`P = μ ∘ X₀⁻¹`), `𝔾ₙ` has an `L₂(P)` modulus at `0` (`AsympL2NullModulus`) on any classes `𝓓ₙ`
of differences of members of `𝓖ₙ`. This is the hypothesis `hmod` of
`tendsto_measure_sup_empProc_of_modulus_le` (Lemma 3.13.13) and
`tendsto_measure_sup_empProc_sub_of_modulus` (Theorem 3.13.5). -/
theorem asympL2NullModulus_of_uniformEntropy_envelope [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {𝓖 : ℕ → Set (𝒳 → ℝ)}
    {F : ℕ → 𝒳 → ℝ} (h𝓖c : ∀ n, (𝓖 n).Countable) (h𝓖m : ∀ n, ∀ f ∈ 𝓖 n, Measurable f)
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (h𝓖F : ∀ n, ∀ f ∈ 𝓖 n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 (μ.map (X 0)) ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < F n z}.indicator
      (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂(μ.map (X 0))) atTop (𝓝 0))
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (𝓖 n) (F n) (δs n)) atTop (𝓝 0))
    {D : ℕ → Set (𝒳 → ℝ)} (hD : ∀ n, D n ⊆ pairDiffSet (𝓖 n)) :
    AsympL2NullModulus μ X (μ.map (X 0)) D := by
  intro x hx η hη
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  obtain ⟨δ, hδ, hev⟩ := eventually_measure_empModulus_le_of_uniformEntropy_envelope
    (μ.map (X 0)) h𝓖c h𝓖m hFm hF0 h𝓖F hF2 hLind hJ hx hη
  refine ⟨δ, hδ, hev.mono fun n hn => le_trans (measure_mono ?_)
    ((measure_sample_preimage_le μ X hX hind hid n _).trans hn)⟩
  rintro ω ⟨h, hh, hhδ, hhx⟩
  obtain ⟨f, hf, g, hg, rfl⟩ := hD n hh
  show ENNReal.ofReal x < empModulus (μ.map (X 0)) (𝓖 n) δ (fun i : Fin n => X i ω)
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le f hf (le_iSup₂_of_le g hg (le_iSup_of_le hhδ le_rfl)))
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff (hx.trans hhx)).2 hhx

/-- `J(δₙ, 𝓕ₙ ∪ {0} | Fₙ) → 0` along every `δₙ → 0` when `J(δₙ, 𝓕ₙ | Fₙ) → 0`. -/
theorem tendsto_uniformEntropyIntegral_insert_zero {D : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ}
    (hDm : ∀ n, ∀ f ∈ D n, Measurable f) (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (hDF : ∀ n, ∀ f ∈ D n, ∀ z, |f z| ≤ F n z) {δs : ℕ → ℝ}
    (hlim : Tendsto δs atTop (𝓝 0))
    (hJ : Tendsto (fun n => uniformEntropyIntegral (D n) (F n) (δs n)) atTop (𝓝 0)) :
    Tendsto (fun n => uniformEntropyIntegral (insert 0 (D n)) (F n) (δs n)) atTop (𝓝 0) := by
  have hψ : youngInv (psiExp 2) 1 ≠ ⊤ := by
    rw [youngInv_psiExp one_le_two ENNReal.one_ne_top]; exact ENNReal.ofReal_ne_top
  have hδ : Tendsto (fun n => ENNReal.ofReal (δs n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hlim
  have h := hJ.add (ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.mul_const hδ (Or.inr hψ))
    (Or.inr ENNReal.ofNat_ne_top))
  simp only [zero_mul, mul_zero, add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => uniformEntropyIntegral_insert_zero_le (hFm n) (hF0 n) (hDm n) (hDF n) _

/-- **Lemma 3.13.13** (p. 574), uniform-entropy case, for an i.i.d. sample with law
`P = μ ∘ X₀⁻¹`: let `𝓕ₙ` be countable classes of measurable functions with measurable envelopes
`Fₙ ≥ 0` satisfying the Lindeberg condition (`‖Fₙ‖_{P,2} ≤ C` and
`P Fₙ² 1{Fₙ > ε √n} → 0` for every `ε > 0`) and `J(δₙ, 𝓕ₙ | Fₙ, L₂) → 0` for every sequence
`δₙ → 0` of positive numbers. If `sup_{f ∈ 𝓕ₙ} ‖f‖_{P,2} → 0`, then
`sup_{f ∈ 𝓕ₙ} |𝔾ₙ f| → 0` in outer probability.

Deviations: the classes are countable (the book: "suitably measurable"); the uniform entropy
integral is the library's (`uniformEntropyIntegral`; packing numbers, `ψ₂⁻¹`, supremum over
empirical measures, at most the book's up to constants); the Lindeberg tail is in the strict
form `Fₙ > ε √n`; "for all `δₙ ↓ 0`" is read as "for every positive `δₙ → 0`" (equivalent by
monotonicity in `δ`). The proof applies
`eventually_measure_empModulus_le_of_uniformEntropy_envelope` to `𝓕ₙ ∪ {0}`
(`uniformEntropyIntegral_insert_zero_le`). -/
theorem tendsto_measure_sup_empProc_of_uniformEntropy_envelope [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {D : ℕ → Set (𝒳 → ℝ)}
    {F : ℕ → 𝒳 → ℝ} (hDc : ∀ n, (D n).Countable) (hDm : ∀ n, ∀ f ∈ D n, Measurable f)
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (hDF : ∀ n, ∀ f ∈ D n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 (μ.map (X 0)) ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < F n z}.indicator
      (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂(μ.map (X 0))) atTop (𝓝 0))
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (D n) (F n) (δs n)) atTop (𝓝 0))
    (hL2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ D n,
      eLpNorm f 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ D n,
      x < |empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  refine tendsto_measure_sup_empProc_of_modulus_le ?_ hL2 hx
  refine asympL2NullModulus_of_uniformEntropy_envelope hX hind hid (𝓖 := fun n => insert 0 (D n))
    (fun n => (hDc n).insert 0)
    (fun n f hf => by
      rcases hf with rfl | hf
      · exact measurable_const
      · exact hDm n f hf) hFm hF0
    (fun n f hf z => by
      rcases hf with rfl | hf
      · simpa using hF0 n z
      · exact hDF n f hf z) hF2 hLind
    (fun δs hpos hlim => tendsto_uniformEntropyIntegral_insert_zero hDm hFm hF0 hDF hlim
      (hJ δs hpos hlim)) fun n f hf => ⟨f, mem_insert_of_mem _ hf, 0, mem_insert _ _, by simp⟩

/-- **Theorem 3.13.5** (p. 570), uniform-entropy case, for an i.i.d. sample with law
`P = μ ∘ X₀⁻¹`: if `P(η̂ₙ ∈ Hₙ) → 1`, (3.13.3) holds, `η₀ ∈ Hₙ`, and the classes
`𝓕ₙ = {f_{θ,η} : θ ∈ Θ, η ∈ Hₙ}` are countable classes of measurable functions with measurable
envelopes `Fₙ ≥ 0` satisfying the Lindeberg condition and `J(δₙ, 𝓕ₙ | Fₙ, L₂) → 0` for every
sequence `δₙ → 0` of positive numbers, then (3.13.2) holds:
`sup_θ |𝔾ₙ(f_{θ,η̂ₙ} − f_{θ,η₀})| → 0` in outer probability.

The entropy hypothesis is the book's, on `𝓕ₙ` itself. The book reduces to `f_{θ,η₀} = 0`
("classes with similar entropy integrals relative to the envelopes `2Fₙ`", p. 570), which needs
`{f_{θ,η₀}}` to be controlled; the hypothesis `η₀ ∈ Hₙ` provides this. Replacing `Hₙ` by
`Hₙ ∪ {η₀}` requires the entropy, envelope and countability hypotheses for the enlarged class,
so `η₀ ∈ Hₙ` is a genuine extra condition; the book's reduction tacitly needs something like it.
The proof works with the modulus over pairs of `𝓕ₙ`
(`asympL2NullModulus_of_uniformEntropy_envelope`), so no entropy bound for differences is
needed. Other deviations: countable classes (the book: `𝓕_{n,δ}` and `𝓕ₙ²` `P`-measurable),
the library's uniform entropy integral, the strict Lindeberg tail. -/
theorem tendsto_measure_sup_empProc_sub_of_uniformEntropy_envelope [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {T H : Type*}
    {f : T → H → 𝒳 → ℝ} {Hn : ℕ → Set H} {η₀ : H} (hη₀ : ∀ n, η₀ ∈ Hn n)
    {F : ℕ → 𝒳 → ℝ} {C : ℝ}
    (hc : ∀ n, {g | ∃ θ, ∃ η ∈ Hn n, g = f θ η}.Countable)
    (hm : ∀ n, ∀ θ, ∀ η ∈ Hn n, Measurable (f θ η))
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (henv : ∀ n, ∀ θ, ∀ η ∈ Hn n, ∀ z, |f θ η z| ≤ F n z)
    (hF2 : ∀ n, eLpNorm (F n) 2 (μ.map (X 0)) ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < F n z}.indicator
      (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂(μ.map (X 0))) atTop (𝓝 0))
    (hJ : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral {g | ∃ θ, ∃ η ∈ Hn n, g = f θ η} (F n) (δs n))
        atTop (𝓝 0))
    {ηh : ℕ → Ω → H} (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ θ,
      ENNReal.ofReal ε ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 (μ.map (X 0))}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0)) (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  refine tendsto_measure_sup_empProc_sub_of_modulus ?_ hH hcons hx
  refine asympL2NullModulus_of_uniformEntropy_envelope hX hind hid hc
    (fun n g hg => by obtain ⟨θ, η, hη, rfl⟩ := hg; exact hm n θ η hη) hFm hF0
    (fun n g hg => by obtain ⟨θ, η, hη, rfl⟩ := hg; exact henv n θ η hη) hF2 hLind hJ ?_
  rintro n _ ⟨θ, η, hη, rfl⟩
  exact ⟨f θ η, ⟨θ, η, hη, rfl⟩, f θ η₀, ⟨θ, η₀, hη₀ n, rfl⟩, rfl⟩

/-! ### Theorem 3.13.8: the uniform-entropy maximal-inequality step with a rate -/

/-- `‖1‖_{P,2} = 1` for a probability measure. -/
theorem eLpNorm_one_two_eq_one (P : Measure 𝒳) [IsProbabilityMeasure P] :
    eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P = 1 := by
  rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
  simp

/-- **The uniform-entropy maximal-inequality step of Theorem 3.13.8** (p. 572), on the product
space `(𝒳ⁿ, Pⁿ)`: let `𝓓ₙ` be countable classes of measurable functions bounded by `1` (any
fixed bound, e.g. the bound `2` of the book's differences, reduces to `1` by rescaling), and let
`rₙ > 0` with `Sₙ = rₙ + J(rₙ, 𝓓ₙ | 1, L₂) → 0` and `Sₙ ≤ C √n rₙ²` for large `n`. Then for
every fixed `M > 0` and `x > 0`, `Pⁿ(∃ f ∈ 𝓓ₙ, ‖f‖_{P,2} < M rₙ, |𝔾ₙ f| > x) → 0`, which is the
hypothesis `hmod` of `tendsto_measure_sup_empProc_sub_of_rate`.

As in the book, the proof applies Theorem 2.14.2 (the library's
`lintegral_empiricalSup_le_of_uniformEntropy_variance`, envelope `1`) to
`𝓓_{n,M rₙ} = {f ∈ 𝓓ₙ : ‖f‖_{P,2} ≤ M rₙ}`, with `J(a t) ≤ a J(t)` for `a ≥ 1` to pass from
`rₙ` to `2 M rₙ`. The book's hypotheses `J(δₙ, 𝓕ₙ | 1) → 0` and `J(δₙ, 𝓕ₙ | 1) ≲ √n δₙ²` are
stated for its covering-number integral, whose integrand `√(1 + log N)` is at least `1`, so that
`J_book(δ) ≥ δ`; the library's integral lacks this base-point term, which is therefore added
explicitly in `Sₙ = rₙ + J(rₙ)`. -/
theorem tendsto_measure_exists_empProc_gt_of_uniformEntropy_rate (P : Measure 𝒳)
    [IsProbabilityMeasure P] {D : ℕ → Set (𝒳 → ℝ)} (hDc : ∀ n, (D n).Countable)
    (hD : ∀ n, ∀ f ∈ D n, Measurable f ∧ ∀ z, |f z| ≤ 1) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hS0 : Tendsto (fun n => ENNReal.ofReal (r n) +
      uniformEntropyIntegral (D n) (fun _ => 1) (r n)) atTop (𝓝 0)) {C : ℝ}
    (hSC : ∀ᶠ n in atTop, ENNReal.ofReal (r n) + uniformEntropyIntegral (D n) (fun _ => 1) (r n) ≤
      ENNReal.ofReal (C * Real.sqrt n * r n ^ 2))
    {x : ℝ} (hx : 0 < x) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal (M * r n) ∧ x < |empProc P f y|})
      atTop (𝓝 0) := by
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set a : ℝ := max (2 * M) 1 with hadef
  have ha1 : 1 ≤ a := le_max_right _ _
  set c₁ : ℝ≥0∞ := ENNReal.ofReal M + K * ENNReal.ofReal a with hc₁
  set q : ℝ≥0∞ := ENNReal.ofReal (C / M ^ 2) with hq
  set k : ℝ≥0∞ := 4 * c₁ * (1 + 8 * (c₁ * q)) / ENNReal.ofReal x with hk
  have hkt : k ≠ ⊤ := by
    refine ENNReal.div_ne_top (by finiteness) (ENNReal.ofReal_pos.2 hx).ne'
  set S : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (r n) +
    uniformEntropyIntegral (D n) (fun _ => 1) (r n) with hS
  have hlim : Tendsto (fun n => S n * k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hS0 (Or.inr hkt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hSC, eventually_gt_atTop 0] with n hn hn0
  set Pn := Measure.pi fun _ : Fin n => P
  set δ := M * r n with hδdef
  have hδ : 0 < δ := mul_pos hM (hr n)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  set Dr : Set (𝒳 → ℝ) := {f | f ∈ D n ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ} with hDrdef
  have hDrc : Dr.Countable := (hDc n).mono fun f hf => hf.1
  have hDrm : ∀ f ∈ Dr, Measurable f := fun f hf => (hD n f hf.1).1
  have hone := eLpNorm_one_two_eq_one P
  have hlib := lintegral_empiricalSup_le_of_uniformEntropy_variance P hDrc hDrm
    (F := fun _ => 1) measurable_const (fun f hf z => (hD n f hf.1).2 z) (fun z => by simp)
    (by rw [hone]; exact one_ne_zero) hδ (fun f hf => by rw [hone, mul_one]; exact hf.2) hn0
  rw [hone, mul_one, mul_one] at hlib
  set Φ := ENNReal.ofReal δ + K * uniformEntropyIntegral Dr (fun _ => 1) (2 * δ) with hΦ
  have hJle : uniformEntropyIntegral Dr (fun _ => 1) (2 * δ) ≤
      ENNReal.ofReal a * uniformEntropyIntegral (D n) (fun _ => 1) (r n) := by
    refine (uniformEntropyIntegral_mono_set (show Dr ⊆ D n from fun _ hf => hf.1) _ _).trans ?_
    refine (uniformEntropyIntegral_mono _ _ ?_).trans
      (uniformEntropyIntegral_mul_le _ _ ha1 (r n))
    rw [hδdef, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hr n).le
  have hΦS : Φ ≤ c₁ * S n := by
    rw [hΦ, hδdef, ENNReal.ofReal_mul hM.le, hc₁, hS]
    calc ENNReal.ofReal M * ENNReal.ofReal (r n) +
          K * uniformEntropyIntegral Dr (fun _ => 1) (2 * (M * r n))
        ≤ ENNReal.ofReal M * (ENNReal.ofReal (r n) +
            uniformEntropyIntegral (D n) (fun _ => 1) (r n)) +
          K * ENNReal.ofReal a * (ENNReal.ofReal (r n) +
            uniformEntropyIntegral (D n) (fun _ => 1) (r n)) := by
          refine add_le_add (mul_le_mul_right le_self_add _) ?_
          rw [mul_assoc]
          exact mul_le_mul_right (hJle.trans (mul_le_mul_right le_add_self _)) _
      _ = _ := by ring
  have hΦq : Φ / ENNReal.ofReal (δ ^ 2 * Real.sqrt n) ≤ c₁ * q := by
    have hpos : 0 < δ ^ 2 * Real.sqrt n := by positivity
    calc Φ / ENNReal.ofReal (δ ^ 2 * Real.sqrt n)
        ≤ c₁ * ENNReal.ofReal (C * Real.sqrt n * r n ^ 2) /
            ENNReal.ofReal (δ ^ 2 * Real.sqrt n) := by
          gcongr
          exact hΦS.trans (mul_le_mul_right hn _)
      _ = c₁ * q := by
          rw [mul_div_assoc, ← ENNReal.ofReal_div_of_pos hpos, hq, hδdef]
          congr 2
          have hr0 := (hr n).ne'
          field_simp
  have hE : ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P Dr n y ∂Pn ≤
      4 * c₁ * (1 + 8 * (c₁ * q)) * S n := by
    refine hlib.trans ?_
    rw [mul_div_assoc]
    calc 4 * Φ * (1 + 8 * (Φ / ENNReal.ofReal (δ ^ 2 * Real.sqrt n)))
        ≤ 4 * (c₁ * S n) * (1 + 8 * (c₁ * q)) := by gcongr
      _ = _ := by ring
  have hmeas : Measurable fun y : Fin n → 𝒳 =>
      ENNReal.ofReal (Real.sqrt n) * empiricalSup P Dr n y := by
    refine Measurable.const_mul ?_ _
    exact Measurable.biSup _ hDrc fun g hg => (measurable_const.mul (Finset.measurable_sum _
      fun i _ => ((hDrm g hg).comp (measurable_pi_apply i)).sub measurable_const)).eNorm
  calc Pn {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal δ ∧ x < |empProc P f y|}
      ≤ Pn {y | ENNReal.ofReal x ≤ ENNReal.ofReal (Real.sqrt n) * empiricalSup P Dr n y} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨f, hf, hfδ, hfx⟩ := hy
        show ENNReal.ofReal x ≤ ENNReal.ofReal (Real.sqrt n) * empiricalSup P Dr n y
        rw [← empProcSup_eq_ofReal_sqrt_mul_empiricalSup_of_pos P Dr hn0 y]
        exact (ENNReal.ofReal_le_ofReal hfx.le).trans (le_iSup₂_of_le f ⟨hf, hfδ.le⟩ le_rfl)
    _ ≤ (∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P Dr n y ∂Pn) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hmeas.aemeasurable (ENNReal.ofReal_pos.2 hx).ne'
          ENNReal.ofReal_ne_top
    _ ≤ 4 * c₁ * (1 + 8 * (c₁ * q)) * S n / ENNReal.ofReal x := by gcongr
    _ = S n * k := by
        rw [hk]
        simp only [div_eq_mul_inv]
        ring

/-- **Theorem 3.13.8** (p. 572), uniform-entropy case, for an i.i.d. sample with law
`P = μ ∘ X₀⁻¹`: if `P(η̂ₙ ∈ Hₙ) → 1`, the classes `𝓓ₙ = {f_{θ,η} − f_{θ,η₀} : θ ∈ Θ, η ∈ Hₙ}` are
countable classes of measurable functions bounded by `1`, `Sₙ = rₙ + J(rₙ, 𝓓ₙ | 1, L₂) → 0` and
`Sₙ ≤ C √n rₙ²` for large `n`, and `sup_θ ‖f_{θ,η̂ₙ} − f_{θ,η₀}‖_{P,2} = O*_P(rₙ)`, then (3.13.2)
holds.

Deviations: as in the bracketing case (`tendsto_measure_sup_empProc_sub_of_l2Bracketing_rate`),
the hypotheses are on the difference classes and (3.13.7) is read as
`sup_θ ‖f_{θ,η̂ₙ} − f_{θ,η₀}‖_{P,2} = O*_P(rₙ)`. The differences are bounded by `1` (the book's
are bounded by `2`), which is harmless by rescaling. The base-point term `rₙ` in `Sₙ` stands
for the part of the book's covering-number integral coming from its integrand being at least `1`
(see `tendsto_measure_exists_empProc_gt_of_uniformEntropy_rate`). The classes are countable (the
book: `𝓕_{n,δ}` and `𝓕²_{n,δ}` `P`-measurable). -/
theorem tendsto_measure_sup_empProc_sub_of_uniformEntropy_rate [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {T H : Type*}
    {f : T → H → 𝒳 → ℝ} {Hn : ℕ → Set H} {η₀ : H}
    (hc : ∀ n, (paramDiffSet f (Hn n) η₀).Countable)
    (hD : ∀ n, ∀ h ∈ paramDiffSet f (Hn n) η₀, Measurable h ∧ ∀ z, |h z| ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hS0 : Tendsto (fun n => ENNReal.ofReal (r n) +
      uniformEntropyIntegral (paramDiffSet f (Hn n) η₀) (fun _ => 1) (r n)) atTop (𝓝 0))
    {C : ℝ} (hSC : ∀ᶠ n in atTop, ENNReal.ofReal (r n) +
      uniformEntropyIntegral (paramDiffSet f (Hn n) η₀) (fun _ => 1) (r n) ≤
        ENNReal.ofReal (C * Real.sqrt n * r n ^ 2))
    {ηh : ℕ → Ω → H} (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hrate : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ {ω | ∃ θ,
      ENNReal.ofReal (M * r n) ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 (μ.map (X 0))} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0)) (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  refine tendsto_measure_sup_empProc_sub_of_rate (fun x' hx' M hM => ?_) hH hrate hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_empProc_gt_of_uniformEntropy_rate (μ.map (X 0)) hc hD hr hS0 hSC
      hx' hM)
    (fun _ => zero_le) fun n => measure_sample_preimage_le μ X hX hind hid n
      {y | ∃ h ∈ paramDiffSet f (Hn n) η₀, eLpNorm h 2 (μ.map (X 0)) <
        ENNReal.ofReal (M * r n) ∧ x' < |empProc (μ.map (X 0)) h y|}

/-! ### Non-vacuity: mixtures of two bounded functions -/

/-- The functions `f_{θ,η} = η (θ g₁ + (1 − θ) g₂)`, `θ ∈ [0, 1] ∩ ℚ`, `η ∈ ℚ`, used in the
examples below. -/
noncomputable def rationalMixture (g₁ g₂ : 𝒳 → ℝ) (θ : Icc (0 : ℚ) 1) (η : ℚ) : 𝒳 → ℝ :=
  fun z => (η : ℝ) * ((θ : ℚ) * g₁ z + (1 - ((θ : ℚ) : ℝ)) * g₂ z)

omit [MeasurableSpace 𝒳] in
theorem abs_rationalMixture_le {g₁ g₂ : 𝒳 → ℝ} (hb₁ : ∀ z, |g₁ z| ≤ 1)
    (hb₂ : ∀ z, |g₂ z| ≤ 1) (θ : Icc (0 : ℚ) 1) {η : ℚ} (hη : η ∈ Icc (0 : ℚ) 1) (z : 𝒳) :
    |rationalMixture g₁ g₂ θ η z| ≤ η := by
  have hθ0 : (0 : ℝ) ≤ ((θ : ℚ) : ℝ) := by exact_mod_cast θ.2.1
  have hθ1 : ((θ : ℚ) : ℝ) ≤ 1 := by exact_mod_cast θ.2.2
  have hη0 : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη.1
  have hin : |((θ : ℚ) : ℝ) * g₁ z + (1 - ((θ : ℚ) : ℝ)) * g₂ z| ≤ 1 := by
    calc |((θ : ℚ) : ℝ) * g₁ z + (1 - ((θ : ℚ) : ℝ)) * g₂ z|
        ≤ |((θ : ℚ) : ℝ) * g₁ z| + |(1 - ((θ : ℚ) : ℝ)) * g₂ z| := abs_add_le _ _
      _ = ((θ : ℚ) : ℝ) * |g₁ z| + (1 - ((θ : ℚ) : ℝ)) * |g₂ z| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ0,
            abs_of_nonneg (show (0 : ℝ) ≤ 1 - ((θ : ℚ) : ℝ) by linarith)]
      _ ≤ ((θ : ℚ) : ℝ) * 1 + (1 - ((θ : ℚ) : ℝ)) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hb₁ z) hθ0)
            (mul_le_mul_of_nonneg_left (hb₂ z) (by linarith))
      _ = 1 := by ring
  rw [rationalMixture, abs_mul, abs_of_nonneg hη0]
  exact (mul_le_mul_of_nonneg_left hin hη0).trans (le_of_eq (mul_one _))

theorem measurable_rationalMixture {g₁ g₂ : 𝒳 → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (θ : Icc (0 : ℚ) 1) (η : ℚ) : Measurable (rationalMixture g₁ g₂ θ η) :=
  measurable_const.mul ((measurable_const.mul hg₁).add (measurable_const.mul hg₂))

omit [MeasurableSpace 𝒳] in
theorem rationalMixture_zero (g₁ g₂ : 𝒳 → ℝ) (θ : Icc (0 : ℚ) 1) :
    rationalMixture g₁ g₂ θ 0 = 0 := by
  ext z; simp [rationalMixture]

/-- The class `{f_{θ,η} : θ ∈ [0, 1] ∩ ℚ, η ∈ [0, 1] ∩ ℚ}` (the same for every `n`). -/
def rationalMixtureClass (g₁ g₂ : 𝒳 → ℝ) : Set (𝒳 → ℝ) :=
  {g | ∃ θ, ∃ η ∈ Icc (0 : ℚ) 1, g = rationalMixture g₁ g₂ θ η}

omit [MeasurableSpace 𝒳] in
theorem rationalMixtureClass_countable (g₁ g₂ : 𝒳 → ℝ) :
    (rationalMixtureClass g₁ g₂).Countable :=
  (countable_range fun p : Icc (0 : ℚ) 1 × ℚ => rationalMixture g₁ g₂ p.1 p.2).mono
    (by rintro _ ⟨θ, η, -, rfl⟩; exact ⟨(θ, η), rfl⟩)

omit [MeasurableSpace 𝒳] in
theorem paramDiffSet_rationalMixture (g₁ g₂ : 𝒳 → ℝ) :
    paramDiffSet (rationalMixture g₁ g₂) (Icc (0 : ℚ) 1) 0 = rationalMixtureClass g₁ g₂ := by
  ext g
  simp [paramDiffSet, rationalMixtureClass, rationalMixture_zero]

omit [MeasurableSpace 𝒳] in
/-- The class lies in the span of `g₁` and `g₂`, so it is VC-subgraph (Lemma 2.6.15). -/
theorem isVCSubgraph_rationalMixtureClass (g₁ g₂ : 𝒳 → ℝ) :
    IsVCClass (subgraph '' rationalMixtureClass g₁ g₂) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ ({g₁, g₂} : Set (𝒳 → ℝ))) :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  refine isVCSubgraph_of_subset_finiteDimensional (Submodule.span ℝ {g₁, g₂}) ?_
  · rintro _ ⟨θ, η, -, rfl⟩
    have h : rationalMixture g₁ g₂ θ η =
        ((η : ℝ) * ((θ : ℚ) : ℝ)) • g₁ + ((η : ℝ) * (1 - ((θ : ℚ) : ℝ))) • g₂ := by
      ext z; simp only [rationalMixture, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [SetLike.mem_coe, h]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem eLpNorm_rationalMixture_le {P : Measure 𝒳} [IsProbabilityMeasure P] {g₁ g₂ : 𝒳 → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hb₁ : ∀ z, |g₁ z| ≤ 1)
    (hb₂ : ∀ z, |g₂ z| ≤ 1) (θ : Icc (0 : ℚ) 1) {η : ℚ} (hη : η ∈ Icc (0 : ℚ) 1) :
    eLpNorm (rationalMixture g₁ g₂ θ η - rationalMixture g₁ g₂ θ 0) 2 P ≤
      ENNReal.ofReal (η : ℝ) := by
  rw [rationalMixture_zero, sub_zero]
  have hη0 : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη.1
  calc eLpNorm (rationalMixture g₁ g₂ θ η) 2 P ≤ eLpNorm (fun _ : 𝒳 => (η : ℝ)) 2 P :=
        eLpNorm_mono_real (measurable_rationalMixture hg₁ hg₂ θ η).aestronglyMeasurable
          fun z => by rw [Real.norm_eq_abs]; exact abs_rationalMixture_le hb₁ hb₂ θ hη z
    _ = ENNReal.ofReal (η : ℝ) := by
        rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
        simp [Real.eNorm_eq_ofReal hη0]

theorem tendsto_uniformEntropyIntegral_rationalMixtureClass {g₁ g₂ : 𝒳 → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hb₁ : ∀ z, |g₁ z| ≤ 1)
    (hb₂ : ∀ z, |g₂ z| ≤ 1) {δs : ℕ → ℝ} (hpos : ∀ n, 0 < δs n)
    (hlim : Tendsto δs atTop (𝓝 0)) :
    Tendsto (fun n => uniformEntropyIntegral (rationalMixtureClass g₁ g₂) (fun _ => 1) (δs n))
      atTop (𝓝 0) := by
  have hm : ∀ f ∈ rationalMixtureClass g₁ g₂, Measurable f := by
    rintro _ ⟨θ, η, -, rfl⟩
    exact measurable_rationalMixture hg₁ hg₂ θ η
  have hb : ∀ f ∈ rationalMixtureClass g₁ g₂, ∀ z, |f z| ≤ (fun _ : 𝒳 => (1 : ℝ)) z := by
    rintro _ ⟨θ, η, hη, rfl⟩ z
    exact (abs_rationalMixture_le hb₁ hb₂ θ hη z).trans
      (by show (η : ℝ) ≤ 1; exact_mod_cast hη.2)
  exact (tendsto_uniformEntropyIntegral_of_isVCClass (isVCSubgraph_rationalMixtureClass g₁ g₂)
    hm measurable_const hb).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hpos⟩)

/-- **Non-vacuity of Theorem 3.13.5, uniform-entropy case**
(`tendsto_measure_sup_empProc_sub_of_uniformEntropy_envelope`): for an i.i.d. sample with any
law `P = μ ∘ X₀⁻¹`, measurable `g₁, g₂` bounded by `1`,
`f_{θ,η} = η (θ g₁ + (1 − θ) g₂)` with `θ ∈ [0, 1] ∩ ℚ`, `Hₙ = [0, 1] ∩ ℚ`, `η₀ = 0`, and any
rational estimator `η̂ₙ ∈ [0, 1]` with `η̂ₙ → 0` in outer probability (possibly depending on the
sample), `sup_θ |𝔾ₙ(f_{θ,η̂ₙ} − f_{θ,0})| → 0` in outer probability. The classes lie in the span
of `g₁, g₂` (VC-subgraph), the envelope is the constant `1`. -/
theorem tendsto_measure_sup_empProc_rationalMixture [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {g₁ g₂ : 𝒳 → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hb₁ : ∀ z, |g₁ z| ≤ 1)
    (hb₂ : ∀ z, |g₂ z| ≤ 1) {ηh : ℕ → Ω → ℚ} (hηI : ∀ n ω, ηh n ω ∈ Icc (0 : ℚ) 1)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε ≤ (ηh n ω : ℝ)}) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0))
      (rationalMixture g₁ g₂ θ (ηh n ω) - rationalMixture g₁ g₂ θ 0)
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  have hone := eLpNorm_one_two_eq_one (μ.map (X 0))
  refine tendsto_measure_sup_empProc_sub_of_uniformEntropy_envelope hX hind hid
    (Hn := fun _ => Icc (0 : ℚ) 1) (η₀ := 0) (F := fun _ _ => 1) (C := 1)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => rationalMixtureClass_countable g₁ g₂)
    (fun _ θ η _ => measurable_rationalMixture hg₁ hg₂ θ η) (fun _ => measurable_const)
    (fun _ _ => zero_le_one)
    (fun _ θ η hη z => (abs_rationalMixture_le hb₁ hb₂ θ hη z).trans (by exact_mod_cast hη.2))
    (fun _ => by rw [hone, ENNReal.ofReal_one])
    (fun ε hε => tendsto_lintegral_indicator_sq measurable_const (by simp) hε)
    (fun δs hpos hlim => tendsto_uniformEntropyIntegral_rationalMixtureClass hg₁ hg₂ hb₁ hb₂
      hpos hlim) (by simp [hηI]) (fun ε hε => ?_) hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcons ε hε)
    (fun _ => zero_le) fun n => measure_mono ?_
  rintro ω ⟨θ, hθ⟩
  have h := hθ.trans (eLpNorm_rationalMixture_le hg₁ hg₂ hb₁ hb₂ θ (hηI n ω))
  exact (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast (hηI n ω).1)).1 h

/-- **Non-vacuity of Theorem 3.13.8, uniform-entropy case**
(`tendsto_measure_sup_empProc_sub_of_uniformEntropy_rate`): in the setting of
`tendsto_measure_sup_empProc_rationalMixture`, for a rate `rₙ > 0` with `rₙ → 0` and
`c √rₙ ≤ √n rₙ²` for large `n` and some `c > 0` (for instance `rₙ = n^{-1/4}`, `c = 1`), and a
rational estimator `η̂ₙ ∈ [0, 1]` with `η̂ₙ = O*_P(rₙ)`, `sup_θ |𝔾ₙ(f_{θ,η̂ₙ} − f_{θ,0})| → 0` in
outer probability. The entropy bound `J(r) ≤ a r + b √r` of VC-subgraph classes
(`uniformEntropyIntegral_le_of_vcSubgraph`) gives `rₙ + J(rₙ) ≲ √rₙ ≲ √n rₙ²`. -/
theorem tendsto_measure_sup_empProc_rationalMixture_of_rate [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {g₁ g₂ : 𝒳 → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hb₁ : ∀ z, |g₁ z| ≤ 1)
    (hb₂ : ∀ z, |g₂ z| ≤ 1) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hrc : ∀ᶠ n : ℕ in atTop, c * Real.sqrt (r n) ≤ Real.sqrt n * r n ^ 2)
    {ηh : ℕ → Ω → ℚ} (hηI : ∀ n ω, ηh n ω ∈ Icc (0 : ℚ) 1)
    (hrate : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      μ {ω | M * r n ≤ (ηh n ω : ℝ)} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0))
      (rationalMixture g₁ g₂ θ (ηh n ω) - rationalMixture g₁ g₂ θ 0)
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  set 𝓒 := rationalMixtureClass g₁ g₂
  have hP := paramDiffSet_rationalMixture g₁ g₂
  have h𝓒m : ∀ f ∈ 𝓒, Measurable f := by
    rintro _ ⟨θ, η, -, rfl⟩; exact measurable_rationalMixture hg₁ hg₂ θ η
  have h𝓒b : ∀ f ∈ 𝓒, ∀ z, |f z| ≤ 1 := by
    rintro _ ⟨θ, η, hη, rfl⟩ z
    exact (abs_rationalMixture_le hb₁ hb₂ θ hη z).trans (by exact_mod_cast hη.2)
  obtain ⟨V, hV⟩ := isVCSubgraph_rationalMixtureClass g₁ g₂
  obtain ⟨a, b, ha, hb, hJab⟩ := uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := 𝒳) V
  have hJr : ∀ n, uniformEntropyIntegral 𝓒 (fun _ => 1) (r n) ≤
      ENNReal.ofReal (a * r n + b * Real.sqrt (r n)) := fun n => by
    have h := hJab (𝓕 := 𝓒) (F := fun _ => 1) measurable_const (fun _ => zero_le_one) h𝓒m h𝓒b
      hV (r n).toNNReal
    rwa [Real.coe_toNNReal _ (hr n).le] at h
  refine tendsto_measure_sup_empProc_sub_of_uniformEntropy_rate hX hind hid
    (Hn := fun _ => Icc (0 : ℚ) 1) (η₀ := 0) (r := r)
    (fun _ => by rw [hP]; exact rationalMixtureClass_countable g₁ g₂)
    (fun _ h hh => by rw [hP] at hh; exact ⟨h𝓒m h hh, h𝓒b h hh⟩) hr ?_
    (C := (1 + a + b) / c) ?_ (by simp [hηI]) (fun η hη => ?_) hx
  · simp only [hP]
    have h1 : Tendsto (fun n => ENNReal.ofReal (r n + (a * r n + b * Real.sqrt (r n)))) atTop
        (𝓝 0) := by
      have hc : Continuous fun t : ℝ => t + (a * t + b * Real.sqrt t) := by fun_prop
      have := (hc.tendsto 0).comp hr0
      simp only [Real.sqrt_zero, mul_zero, add_zero] at this
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    rw [ENNReal.ofReal_add (hr n).le (by have := hr n; positivity)]
    exact add_le_add le_rfl (hJr n)
  · simp only [hP]
    filter_upwards [hrc, hr0.eventually (ge_mem_nhds one_pos)] with n hn hn1
    have hrn := hr n
    have hsr : r n ≤ Real.sqrt (r n) := (Real.le_sqrt' hrn).2 (by nlinarith)
    refine (add_le_add le_rfl (hJr n)).trans ?_
    rw [← ENNReal.ofReal_add hrn.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc r n + (a * r n + b * Real.sqrt (r n))
        ≤ Real.sqrt (r n) + (a * Real.sqrt (r n) + b * Real.sqrt (r n)) := by gcongr
      _ = (1 + a + b) * Real.sqrt (r n) := by ring
      _ = (1 + a + b) / c * (c * Real.sqrt (r n)) := by field_simp
      _ ≤ (1 + a + b) / c * (Real.sqrt n * r n ^ 2) := by gcongr
      _ = (1 + a + b) / c * Real.sqrt n * r n ^ 2 := by ring
  · obtain ⟨M, hM, hev⟩ := hrate η hη
    refine ⟨M, hM, hev.mono fun n hn => le_trans (measure_mono ?_) hn⟩
    rintro ω ⟨θ, hθ⟩
    have h := hθ.trans (eLpNorm_rationalMixture_le hg₁ hg₂ hb₁ hb₂ θ (hηI n ω))
    exact (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast (hηI n ω).1)).1 h

/-! ## Lemma 3.13.14: composition -/

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

/-! ### Uniform entropy of a composed class -/

/-- `‖h ∘ g‖_{ℙₙ,2} = ‖h‖_{ℙₙ ∘ g⁻¹,2}`: the empirical `L₂` norm of `h ∘ g` at the sample `y` is
that of `h` at the pushed-forward sample `g ∘ y`. -/
theorem eLpNorm_comp_empiricalMeasure {h : 𝒴 → ℝ} (hh : Measurable h) {g : 𝒳 → 𝒴}
    (hg : Measurable g) {n : ℕ} (y : Fin n → 𝒳) :
    eLpNorm (h ∘ g) 2 (empiricalMeasure y) = eLpNorm h 2 (empiricalMeasure (g ∘ y)) := by
  rw [eLpNorm_empiricalMeasure_eq y (hh.comp hg), eLpNorm_empiricalMeasure_eq (g ∘ y) hh]
  rfl

/-- The packing numbers of `{φ ∘ g : φ ∈ Φ}` in `L₂(ℙₙ)` are at most those of `Φ` in
`L₂(ℙₙ ∘ g⁻¹)`. -/
theorem lpPackingNumber_comp_le {Φ : Set (𝒴 → ℝ)} (hΦm : ∀ φ ∈ Φ, Measurable φ) {g : 𝒳 → 𝒴}
    (hg : Measurable g) {n : ℕ} (y : Fin n → 𝒳) (ε : ℝ≥0∞) :
    lpPackingNumber 2 (empiricalMeasure y) ε ((fun φ => φ ∘ g) '' Φ) ≤
      lpPackingNumber 2 (empiricalMeasure (g ∘ y)) ε Φ := by
  set c : (𝒴 → ℝ) → (𝒳 → ℝ) := fun φ => φ ∘ g
  set ψ := Function.invFunOn c Φ
  have hψ : ∀ f ∈ c '' Φ, ψ f ∈ Φ ∧ c (ψ f) = f := fun f hf =>
    ⟨Function.invFunOn_mem hf, Function.invFunOn_eq hf⟩
  refine lpPackingNumber_le_of_mapsTo ψ (fun f hf => (hψ f hf).1) fun f hf f' hf' hsep => ?_
  have hd : f - f' = (ψ f - ψ f') ∘ g := by
    conv_lhs => rw [← (hψ f hf).2, ← (hψ f' hf').2]
    rfl
  rw [hd, eLpNorm_comp_empiricalMeasure ((hΦm _ (hψ f hf).1).sub (hΦm _ (hψ f' hf').1)) hg]
    at hsep
  exact hsep

/-- **Uniform entropy of a composed class**: for a measurable map `g : 𝒳 → 𝒴`, a class `Φ` of
measurable functions on `𝒴` and a measurable envelope `env`,
`J(δ, {φ ∘ g : φ ∈ Φ} | env ∘ g) ≤ J(δ, Φ | env)`. Every empirical measure on `𝒳` is carried by
`g` to an empirical measure on `𝒴` (the book's remark in the proof of Lemma 3.13.14, p. 575, that
"the law of `Y + n^{-1/2} Z` runs through all possible laws" is the case
`g(y, z) = y + n^{-1/2} z`; only the inequality is needed). -/
theorem uniformEntropyIntegral_comp_le {Φ : Set (𝒴 → ℝ)} (hΦm : ∀ φ ∈ Φ, Measurable φ)
    {env : 𝒴 → ℝ} (henv : Measurable env) {g : 𝒳 → 𝒴} (hg : Measurable g) (δ : ℝ) :
    uniformEntropyIntegral ((fun φ => φ ∘ g) '' Φ) (env ∘ g) δ ≤
      uniformEntropyIntegral Φ env δ := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have he := eLpNorm_comp_empiricalMeasure henv hg y
  rw [he] at hy
  refine le_trans ?_ (sampleEntropyIntegral_le_uniform Φ env (g ∘ y) hy δ)
  unfold sampleEntropyIntegral
  rw [he]
  exact lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2
    (lpPackingNumber_comp_le hΦm hg y _))

/-! ### The Lindeberg condition for sums of envelopes -/

/-- `(a + b)² 1{a + b > t} ≤ 4 a² 1{a > t/2} + 4 b² 1{b > t/2}` for `a, b ≥ 0`. -/
theorem sq_indicator_add_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    {s : ℝ | t < s}.indicator (fun s => ENNReal.ofReal (s ^ 2)) (a + b) ≤
      4 * {s : ℝ | t / 2 < s}.indicator (fun s => ENNReal.ofReal (s ^ 2)) a +
        4 * {s : ℝ | t / 2 < s}.indicator (fun s => ENNReal.ofReal (s ^ 2)) b := by
  by_cases hab : t < a + b
  · rw [indicator_of_mem (show a + b ∈ {s : ℝ | t < s} from hab)]
    rcases le_total b a with h | h
    · have hta : t / 2 < a := by linarith
      rw [indicator_of_mem (show a ∈ {s : ℝ | t / 2 < s} from hta)]
      refine le_add_right ?_
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · have htb : t / 2 < b := by linarith
      rw [indicator_of_mem (show b ∈ {s : ℝ | t / 2 < s} from htb)]
      refine le_add_left ?_
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [indicator_of_notMem (show a + b ∉ {s : ℝ | t < s} from hab)]
    exact zero_le

/-- **The Lindeberg condition for a sum of envelopes**: if `Gₙ, Hₙ ≥ 0` satisfy the tail part
of the Lindeberg condition, `P Gₙ² 1{Gₙ > ε √n} → 0` for every `ε > 0`, so does `Gₙ + Hₙ`. -/
theorem tendsto_lindeberg_add {P : Measure 𝒳} {G H : ℕ → 𝒳 → ℝ} (hGm : ∀ n, Measurable (G n))
    (hHm : ∀ n, Measurable (H n)) (hG0 : ∀ n z, 0 ≤ G n z) (hH0 : ∀ n z, 0 ≤ H n z)
    (hG : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < G n z}.indicator
      (fun z => ENNReal.ofReal (G n z ^ 2)) z ∂P) atTop (𝓝 0))
    (hH : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < H n z}.indicator
      (fun z => ENNReal.ofReal (H n z ^ 2)) z ∂P) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < (G n + H n) z}.indicator
      (fun z => ENNReal.ofReal ((G n + H n) z ^ 2)) z ∂P) atTop (𝓝 0) := by
  have h2 : 0 < ε / 2 := half_pos hε
  have hlim := (ENNReal.Tendsto.const_mul (a := 4) (hG _ h2) (Or.inr (by norm_num))).add
    (ENNReal.Tendsto.const_mul (a := 4) (hH _ h2) (Or.inr (by norm_num)))
  simp only [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have hmeas : ∀ (F : 𝒳 → ℝ), Measurable F → Measurable fun z =>
      {z | ε / 2 * Real.sqrt n < F z}.indicator (fun z => ENNReal.ofReal (F z ^ 2)) z :=
    fun F hF => (ENNReal.measurable_ofReal.comp (hF.pow_const 2)).indicator
      (measurableSet_lt measurable_const hF)
  rw [← lintegral_const_mul _ (hmeas _ (hGm n)), ← lintegral_const_mul _ (hmeas _ (hHm n)),
    ← lintegral_add_left ((hmeas _ (hGm n)).const_mul _)]
  refine lintegral_mono fun z => ?_
  have h := sq_indicator_add_le (t := ε * Real.sqrt n) (hG0 n z) (hH0 n z)
  have he : ε * Real.sqrt n / 2 = ε / 2 * Real.sqrt n := by ring
  rw [he] at h
  exact h

/-- **The Lindeberg condition under domination**: if `0 ≤ Fₙ ≤ G` with `P G² < ∞`, then
`P Fₙ² 1{Fₙ > ε √n} → 0` for every `ε > 0`. -/
theorem tendsto_lindeberg_of_le {P : Measure 𝒳} {F : ℕ → 𝒳 → ℝ} {G : 𝒳 → ℝ}
    (hGm : Measurable G) (hG2 : ∫⁻ z, ENNReal.ofReal (G z ^ 2) ∂P ≠ ⊤)
    (hF0 : ∀ n z, 0 ≤ F n z) (hFG : ∀ n z, F n z ≤ G z) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∫⁻ z, {z | ε * Real.sqrt n < F n z}.indicator
      (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_lintegral_indicator_sq hGm hG2 hε) (fun _ => zero_le) fun n =>
      lintegral_mono fun z => ?_
  by_cases hz : ε * Real.sqrt n < F n z
  · rw [indicator_of_mem (show z ∈ {z | ε * Real.sqrt n < F n z} from hz),
      indicator_of_mem (show z ∈ {z | ε * Real.sqrt n < G z} from hz.trans_le (hFG n z))]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hF0 n z) (hFG n z) 2)
  · rw [indicator_of_notMem (show z ∉ {z | ε * Real.sqrt n < F n z} from hz)]
    exact zero_le

/-- **Lemma 3.13.14** (p. 575), for an i.i.d. sample with law `P = μ ∘ X₀⁻¹`, in a form for
arbitrary measurable maps: let `Φ` be a countable class of measurable functions on a measurable
space `𝒴` with a measurable envelope `env ≥ 0` and `J(τ, Φ | env, L₂) → 0` as `τ ↓ 0`; let
`g₀, gₙ : 𝒳 → 𝒴` be measurable with `P(env ∘ g₀)² < ∞` and `env ∘ gₙ` satisfying the Lindeberg
condition (`‖env ∘ gₙ‖_{P,2} ≤ C` and `P (env ∘ gₙ)² 1{env ∘ gₙ > ε √n} → 0`). If
`sup_{φ ∈ Φ} ‖φ ∘ gₙ − φ ∘ g₀‖_{P,2} → 0`, then `sup_{φ ∈ Φ} |𝔾ₙ(φ ∘ gₙ − φ ∘ g₀)| → 0` in
outer probability.

With `𝒴 = ℝ^d`, `g₀ = η₀` and `gₙ = η₀ + n^{-1/2} h₀` this gives the book's conclusion:
condition (i) of Theorem 3.13.9 for the functions `f_{φ,η} = φ ∘ η`, for each `h₀ ∈ H₀`.

As in the book, the proof applies Lemma 3.13.13 (here its pair form
`asympL2NullModulus_of_uniformEntropy_envelope`) to the classes
`{φ ∘ gₙ} ∪ {φ ∘ g₀}` with envelopes `env ∘ gₙ + env ∘ g₀`: the uniform entropy of
`{φ ∘ g}` relative to `env ∘ g` is at most that of `Φ` relative to `env`
(`uniformEntropyIntegral_comp_le`), and that of the union is at most the sum
(`uniformEntropyIntegral_union_le`, the book's appeal to Theorem 2.10.22).

Deviations: `𝒴` is any measurable space and `gₙ` any measurable maps (the book: `ℝ^d` and
`η₀ + n^{-1/2} h₀`); the class is countable (the book: "suitably measurable"); the entropy
hypothesis is `J(τ, Φ | env) → 0` as `τ ↓ 0` for the library's `uniformEntropyIntegral`.
For fixed `Φ` and measurable `env`, `tendsto_uniformEntropyIntegral_zero_of_ne_top`
in `RandomEmpiricalFiniteEntropy` derives this from finite library `J(1)`, with the
supremum over measures outside the integral. The general P-measurable counterpart is
`tendsto_measure_sup_empProc_comp_of_pMeasurable_uniformEntropy`, with explicit actual-
difference and squared-difference P-measurability. The comparison with the book's
covering-number integral remains outside these statements. -/
theorem tendsto_measure_sup_empProc_comp_of_uniformEntropy [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {Φ : Set (𝒴 → ℝ)}
    (hΦc : Φ.Countable) (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : 𝒴 → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : Tendsto (uniformEntropyIntegral Φ env) (𝓝[>] 0) (𝓝 0)) {g₀ : 𝒳 → 𝒴}
    {g : ℕ → 𝒳 → 𝒴} (hg₀ : Measurable g₀) (hg : ∀ n, Measurable (g n))
    (h₀2 : eLpNorm (env ∘ g₀) 2 (μ.map (X 0)) ≠ ⊤) {C : ℝ}
    (hg2 : ∀ n, eLpNorm (env ∘ g n) 2 (μ.map (X 0)) ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (g n z)}.indicator (fun z => ENNReal.ofReal (env (g n z) ^ 2)) z
        ∂(μ.map (X 0))) atTop (𝓝 0))
    (hL2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ φ ∈ Φ,
      eLpNorm (φ ∘ g n - φ ∘ g₀) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc (μ.map (X 0)) (φ ∘ g n - φ ∘ g₀) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  set A : ℕ → Set (𝒳 → ℝ) := fun n => (fun φ => φ ∘ g n) '' Φ with hA
  set B : Set (𝒳 → ℝ) := (fun φ => φ ∘ g₀) '' Φ with hB
  set D : ℕ → Set (𝒳 → ℝ) := fun n => {h | ∃ φ ∈ Φ, h = φ ∘ g n - φ ∘ g₀} with hD
  have hAm : ∀ n, ∀ f ∈ A n, Measurable f := by
    rintro n _ ⟨φ, hφ, rfl⟩; exact (hΦm φ hφ).comp (hg n)
  have hBm : ∀ f ∈ B, Measurable f := by
    rintro _ ⟨φ, hφ, rfl⟩; exact (hΦm φ hφ).comp hg₀
  have hAF : ∀ n, ∀ f ∈ A n, ∀ z, |f z| ≤ (env ∘ g n) z := by
    rintro n _ ⟨φ, hφ, rfl⟩ z; exact hΦenv φ hφ _
  have hBF : ∀ f ∈ B, ∀ z, |f z| ≤ (env ∘ g₀) z := by
    rintro _ ⟨φ, hφ, rfl⟩ z; exact hΦenv φ hφ _
  have hψ : youngInv (psiExp 2) 1 ≠ ⊤ := by
    rw [youngInv_psiExp one_le_two ENNReal.one_ne_top]; exact ENNReal.ofReal_ne_top
  set c₀ := (eLpNorm (env ∘ g₀) 2 P).toReal
  have hmod : AsympL2NullModulus μ X P D := by
    refine asympL2NullModulus_of_uniformEntropy_envelope hX hind hid
      (𝓖 := fun n => A n ∪ B) (F := fun n => env ∘ g n + env ∘ g₀) (C := max C 0 + c₀)
      (fun n => (hΦc.image _).union (hΦc.image _))
      (fun n f hf => hf.elim (hAm n f) (hBm f))
      (fun n => (henv.comp (hg n)).add (henv.comp hg₀))
      (fun n z => add_nonneg (henv0 _) (henv0 _))
      (fun n f hf z => hf.elim
        (fun hf => (hAF n f hf z).trans (le_add_of_nonneg_right (henv0 _)))
        (fun hf => (hBF f hf z).trans (le_add_of_nonneg_left (henv0 _)))) ?_ ?_ ?_ ?_
    · intro n
      calc eLpNorm (env ∘ g n + env ∘ g₀) 2 P
          ≤ eLpNorm (env ∘ g n) 2 P + eLpNorm (env ∘ g₀) 2 P :=
            eLpNorm_add_le one_le_two
        _ ≤ ENNReal.ofReal (max C 0) + ENNReal.ofReal c₀ := by
            gcongr
            · exact (hg2 n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
            · rw [ENNReal.ofReal_toReal h₀2]
        _ = ENNReal.ofReal (max C 0 + c₀) :=
            (ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg).symm
    · intro ε hε
      have h02 : ∫⁻ z, ENNReal.ofReal ((env ∘ g₀) z ^ 2) ∂P ≠ ⊤ := by
        rw [← eLpNorm_two_sq_eq_lintegral (henv.comp hg₀).aestronglyMeasurable]
        exact ENNReal.pow_ne_top h₀2
      exact tendsto_lindeberg_add (G := fun n => env ∘ g n) (H := fun _ => env ∘ g₀)
        (fun n => henv.comp (hg n)) (fun _ => henv.comp hg₀) (fun n z => henv0 _)
        (fun _ z => henv0 _) hLind
        (fun ε' hε' => tendsto_lintegral_indicator_sq (henv.comp hg₀) h02 hε') hε
    · intro δs hpos hlim
      have hJδ := hJ.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hpos⟩)
      have hδ : Tendsto (fun n => ENNReal.ofReal (δs n)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hlim
      have hsum := (hJδ.add hJδ).add (ENNReal.Tendsto.const_mul (a := 2)
        (ENNReal.Tendsto.mul_const hδ (Or.inr hψ)) (Or.inr ENNReal.ofNat_ne_top))
      simp only [Function.comp_apply, zero_mul, mul_zero, add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
        fun n => ?_
      refine (uniformEntropyIntegral_union_le (henv.comp (hg n)) (henv.comp hg₀)
        (fun z => henv0 _) (fun z => henv0 _) (hAm n) hBm (hAF n) hBF (δs n)).trans ?_
      gcongr
      · exact uniformEntropyIntegral_comp_le hΦm henv (hg n) _
      · exact uniformEntropyIntegral_comp_le hΦm henv hg₀ _
    · rintro n _ ⟨φ, hφ, rfl⟩
      exact ⟨φ ∘ g n, Or.inl ⟨φ, hφ, rfl⟩, φ ∘ g₀, Or.inr ⟨φ, hφ, rfl⟩, rfl⟩
  have hL2' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hL2 ε hε] with n hn
    rintro _ ⟨φ, hφ, rfl⟩
    exact hn φ hφ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_sup_empProc_of_modulus_le hmod hL2' hx) (fun _ => zero_le) fun n => ?_
  refine measure_mono ?_
  rintro ω ⟨φ, hφ, h⟩
  exact ⟨_, ⟨φ, hφ, rfl⟩, h⟩

omit [MeasurableSpace 𝒳] in
/-- For `1`-Lipschitz `g₁, g₂`, every member of `rationalMixtureClass g₁ g₂` is `1`-Lipschitz. -/
theorem abs_rationalMixture_sub_le {g₁ g₂ : ℝ → ℝ} (hL₁ : LipschitzWith 1 g₁)
    (hL₂ : LipschitzWith 1 g₂) {φ : ℝ → ℝ} (hφ : φ ∈ rationalMixtureClass g₁ g₂) (a b : ℝ) :
    |φ a - φ b| ≤ |a - b| := by
  obtain ⟨θ, η, hη, rfl⟩ := hφ
  have hθ0 : (0 : ℝ) ≤ ((θ : ℚ) : ℝ) := by exact_mod_cast θ.2.1
  have hθ1 : ((θ : ℚ) : ℝ) ≤ 1 := by exact_mod_cast θ.2.2
  have hη0 : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη.1
  have hη1 : (η : ℝ) ≤ 1 := by exact_mod_cast hη.2
  have h₁ : |g₁ a - g₁ b| ≤ |a - b| := by
    have := hL₁.dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
  have h₂ : |g₂ a - g₂ b| ≤ |a - b| := by
    have := hL₂.dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
  have hid : rationalMixture g₁ g₂ θ η a - rationalMixture g₁ g₂ θ η b =
      (η : ℝ) * (((θ : ℚ) : ℝ) * (g₁ a - g₁ b) + (1 - ((θ : ℚ) : ℝ)) * (g₂ a - g₂ b)) := by
    simp only [rationalMixture]; ring
  rw [hid, abs_mul, abs_of_nonneg hη0]
  have hin : |((θ : ℚ) : ℝ) * (g₁ a - g₁ b) + (1 - ((θ : ℚ) : ℝ)) * (g₂ a - g₂ b)| ≤ |a - b| := by
    calc _ ≤ |((θ : ℚ) : ℝ) * (g₁ a - g₁ b)| + |(1 - ((θ : ℚ) : ℝ)) * (g₂ a - g₂ b)| :=
          abs_add_le _ _
      _ = ((θ : ℚ) : ℝ) * |g₁ a - g₁ b| + (1 - ((θ : ℚ) : ℝ)) * |g₂ a - g₂ b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ0,
            abs_of_nonneg (show (0 : ℝ) ≤ 1 - ((θ : ℚ) : ℝ) by linarith)]
      _ ≤ ((θ : ℚ) : ℝ) * |a - b| + (1 - ((θ : ℚ) : ℝ)) * |a - b| :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ hθ0)
            (mul_le_mul_of_nonneg_left h₂ (by linarith))
      _ = |a - b| := by ring
  calc (η : ℝ) * _ ≤ 1 * |a - b| :=
        mul_le_mul hη1 hin (abs_nonneg _) zero_le_one
    _ = |a - b| := one_mul _

/-- **Non-vacuity of Lemma 3.13.14** (`tendsto_measure_sup_empProc_comp_of_uniformEntropy`): for
an i.i.d. sample with any law `P = μ ∘ X₀⁻¹`, the class
`Φ = {φ = η (θ g₁ + (1 − θ) g₂) : θ, η ∈ [0, 1] ∩ ℚ}` of functions on `ℝ` built from
`1`-Lipschitz `g₁, g₂` bounded by `1` (envelope `1`, VC-subgraph), and the maps
`gₙ = η₀ + n^{-1/2} h₀` for measurable `η₀ : 𝒳 → ℝ` and `h₀ ∈ L₂(P)`,
`sup_{φ ∈ Φ} |𝔾ₙ(φ(η₀ + n^{-1/2} h₀) − φ(η₀))| → 0` in outer probability (condition (i) of
Theorem 3.13.9 for `f_{φ,η} = φ ∘ η`). -/
theorem tendsto_measure_sup_empProc_comp_rationalMixture [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {g₁ g₂ : ℝ → ℝ}
    (hL₁ : LipschitzWith 1 g₁) (hL₂ : LipschitzWith 1 g₂) (hb₁ : ∀ u, |g₁ u| ≤ 1)
    (hb₂ : ∀ u, |g₂ u| ≤ 1) {η₀ h₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀) (hh₀ : Measurable h₀)
    (hh₀2 : eLpNorm h₀ 2 (μ.map (X 0)) ≠ ⊤) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ φ ∈ rationalMixtureClass g₁ g₂,
      x < |empProc (μ.map (X 0)) (φ ∘ (fun z => η₀ z + (Real.sqrt n)⁻¹ * h₀ z) - φ ∘ η₀)
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  have hg₁ : Measurable g₁ := hL₁.continuous.measurable
  have hg₂ : Measurable g₂ := hL₂.continuous.measurable
  have hone := eLpNorm_one_two_eq_one P
  have hm : ∀ φ ∈ rationalMixtureClass g₁ g₂, Measurable φ := by
    rintro _ ⟨θ, η, -, rfl⟩
    exact measurable_rationalMixture hg₁ hg₂ θ η
  have hb : ∀ φ ∈ rationalMixtureClass g₁ g₂, ∀ u, |φ u| ≤ (fun _ : ℝ => (1 : ℝ)) u := by
    rintro _ ⟨θ, η, hη, rfl⟩ u
    exact (abs_rationalMixture_le hb₁ hb₂ θ hη u).trans
      (by show (η : ℝ) ≤ 1; exact_mod_cast hη.2)
  refine tendsto_measure_sup_empProc_comp_of_uniformEntropy hX hind hid
    (rationalMixtureClass_countable g₁ g₂) hm (env := fun _ => 1) measurable_const
    (fun _ => zero_le_one) hb
    (tendsto_uniformEntropyIntegral_of_isVCClass (isVCSubgraph_rationalMixtureClass g₁ g₂) hm
      measurable_const hb) hη₀ (fun n => hη₀.add (measurable_const.mul hh₀))
    (show eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P ≠ ⊤ by rw [hone]; exact ENNReal.one_ne_top) (C := 1)
    (fun n => show eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 P ≤ ENNReal.ofReal 1 by
      rw [hone, ENNReal.ofReal_one])
    (fun ε hε => tendsto_lintegral_indicator_sq measurable_const (by simp) hε) ?_ hx
  -- the `L₂(P)` distances
  intro ε hε
  have hrate : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹ * eLpNorm h₀ 2 P) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hh₀2)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hrate) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (half_pos hε))] with n hn φ hφ
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hn ((ENNReal.ofReal_lt_ofReal_iff hε).2
    (half_lt_self hε)))
  calc eLpNorm (φ ∘ (fun z => η₀ z + (Real.sqrt n)⁻¹ * h₀ z) - φ ∘ η₀) 2 P
      ≤ eLpNorm ((Real.sqrt n)⁻¹ • fun z => ‖h₀ z‖) 2 P := by
        refine eLpNorm_mono_real (((hm φ hφ).comp (hη₀.add (measurable_const.mul hh₀))).sub
          ((hm φ hφ).comp hη₀)).aestronglyMeasurable fun z => ?_
        have hs : (0 : ℝ) ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
        rw [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply, Function.comp_apply,
          Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        refine (abs_rationalMixture_sub_le hL₁ hL₂ hφ _ _).trans (le_of_eq ?_)
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs]
    _ = ENNReal.ofReal (Real.sqrt n)⁻¹ * eLpNorm h₀ 2 P := by
        rw [eLpNorm_const_smul, eLpNorm_norm, Real.eNorm_eq_ofReal
          (inv_nonneg.2 (Real.sqrt_nonneg _))]
        exact hh₀.aestronglyMeasurable

/-- **Non-vacuity of Lemma 3.13.13, uniform-entropy case**
(`tendsto_measure_sup_empProc_of_uniformEntropy_envelope`): for an i.i.d. sample with any law
`P = μ ∘ X₀⁻¹` and measurable `g₁, g₂` bounded by `1`, the classes
`𝓕ₙ = {η (θ g₁ + (1 − θ) g₂) : θ ∈ [0, 1] ∩ ℚ, η ∈ [0, 1/(n + 1)] ∩ ℚ}` (envelope `1`, inside a
fixed VC-subgraph class, `sup_{𝓕ₙ} ‖f‖_{P,2} ≤ 1/(n + 1)`) satisfy
`sup_{f ∈ 𝓕ₙ} |𝔾ₙ f| → 0` in outer probability. -/
theorem tendsto_measure_sup_empProc_rationalMixture_shrinking [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {g₁ g₂ : 𝒳 → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hb₁ : ∀ z, |g₁ z| ≤ 1)
    (hb₂ : ∀ z, |g₂ z| ≤ 1) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ f ∈ {g | ∃ θ, ∃ η ∈ Icc (0 : ℚ) (1 / ((n : ℚ) + 1)),
      g = rationalMixture g₁ g₂ θ η},
        x < |empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  have hone := eLpNorm_one_two_eq_one (μ.map (X 0))
  have hsub : ∀ n : ℕ, {g | ∃ θ, ∃ η ∈ Icc (0 : ℚ) (1 / ((n : ℚ) + 1)),
      g = rationalMixture g₁ g₂ θ η} ⊆ rationalMixtureClass g₁ g₂ := by
    rintro n _ ⟨θ, η, hη, rfl⟩
    refine ⟨θ, η, ⟨hη.1, hη.2.trans ?_⟩, rfl⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
  have hm : ∀ f ∈ rationalMixtureClass g₁ g₂, Measurable f := by
    rintro _ ⟨θ, η, -, rfl⟩
    exact measurable_rationalMixture hg₁ hg₂ θ η
  have hb : ∀ f ∈ rationalMixtureClass g₁ g₂, ∀ z, |f z| ≤ 1 := by
    rintro _ ⟨θ, η, hη, rfl⟩ z
    exact (abs_rationalMixture_le hb₁ hb₂ θ hη z).trans
      (by show (η : ℝ) ≤ 1; exact_mod_cast hη.2)
  refine tendsto_measure_sup_empProc_of_uniformEntropy_envelope hX hind hid
    (F := fun _ _ => 1) (C := 1)
    (fun n => (rationalMixtureClass_countable g₁ g₂).mono (hsub n))
    (fun n f hf => hm f (hsub n hf)) (fun _ => measurable_const) (fun _ _ => zero_le_one)
    (fun n f hf z => hb f (hsub n hf) z) (fun _ => by rw [hone, ENNReal.ofReal_one])
    (fun ε hε => tendsto_lintegral_indicator_sq measurable_const (by simp) hε)
    (fun δs hpos hlim => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_uniformEntropyIntegral_rationalMixtureClass hg₁ hg₂ hb₁ hb₂ hpos hlim)
      (fun _ => zero_le) fun n => uniformEntropyIntegral_mono_set (hsub n) _ _) ?_ hx
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rintro _ ⟨θ, η, hη, rfl⟩
  have hη' : η ∈ Icc (0 : ℚ) 1 := ⟨hη.1, hη.2.trans (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)])⟩
  have h := eLpNorm_rationalMixture_le (P := μ.map (X 0)) hg₁ hg₂ hb₁ hb₂ θ hη'
  rw [rationalMixture_zero, sub_zero] at h
  refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (lt_of_le_of_lt ?_ hN))
  have hηn : (η : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    have h2 : ((η : ℚ) : ℝ) ≤ ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) := Rat.cast_le.2 hη.2
    push_cast at h2
    exact h2
  refine hηn.trans ?_
  gcongr

end RandomEmpirical

end EmpiricalProcess
