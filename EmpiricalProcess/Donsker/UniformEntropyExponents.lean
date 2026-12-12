/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDiscrete
import EmpiricalProcess.Entropy.SubgraphReduction

/-!
# Uniform entropy in `L_r` for different exponents and scalings

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10,
Problems 2.10.3–2.10.5 (p. 295). For a class `𝓕` with envelope `F`, these compare the
standardized uniform entropy numbers

  `sup_Q N(ε ‖F‖_{Q,r}, 𝓕, L_r(Q))`,

the supremum over all finitely discrete probability measures `Q`, for different exponents
`0 < r < ∞` (with `‖f‖_{Q,r} = (Q|f|^r)^{1/r}` also for `r < 1`), and their behaviour under
scaling of the class and the measure.

## Main definitions

* `finitelyDiscretePackingSup r 𝓕 F c`: `sup_Q D(c ‖F‖_{Q,r}, 𝓕, L_r(Q))` over the finitely
  discrete probability measures `Q` with `‖F‖_{Q,r} > 0`.

## Main results

* `lpPackingNumber_smul_class_smul_measure`: **Problem 2.10.5**, `D(ε ‖aF‖_{bQ,r}, a𝓕, L_r(bQ))`
  does not depend on `a ≠ 0` and `0 < b < ∞`.
* `lpPackingNumber_le_withDensity_of_lt`, `finitelyDiscretePackingSup_le_of_lt`: **Problem
  2.10.3 in corrected form**: for `0 < r < s < ∞`,
  `sup_Q D(2ε ‖F‖_{Q,s}, 𝓕, L_s(Q)) ≤ sup_Q D(2ε^{s/r} ‖F‖_{Q,r}, 𝓕, L_r(Q))`, through the
  measure `dR = (2F)^{s−r} dQ` of the book's hint.
* `not_finitelyDiscretePackingSup_le_book`: the inequality **as printed**, with `ε^{r/s}` in
  place of `ε^{s/r}`, is false: for the class `{0, 1}` with envelope `1`, `r = 1`, `s = 4` and
  `ε = 1/16` the left side is `2` and the right side is `1`.
* `lpPackingNumber_le_withDensity_of_pos`, `finitelyDiscretePackingSup_mono`: **Problem
  2.10.4**: for a strictly positive measurable `F`, `sup_Q D(ε ‖F‖_{Q,r}, 𝓕, L_r(Q))` is
  nondecreasing in `0 < r < ∞`, through the measure `dR = F^{r−s} dQ` of the book's hint.

## Deviations from the book

* **Packing numbers.** As throughout the library, the packing numbers `D` replace the book's
  covering numbers `N` (`N(ε) ≤ D(ε) ≤ N(ε/2)`, p. 147).
* **Problem 2.10.3.** The printed exponent `ε^{r/s}` is a misprint for `ε^{s/r}`: the book's
  hint, `‖f − g‖_{Q,s} ≤ ‖f − g‖_{R,r}^{r/s}` for `dR = (2F)^{s−r} dQ` together with
  `‖F‖_{R,r}^r = 2^{s−r} ‖F‖_{Q,s}^s`, gives `ε^{s/r}`, and the printed form fails
  (`not_finitelyDiscretePackingSup_le_book`). The same parameters also refute the printed form
  for covering numbers with centres in `L_r(Q)` (radius `1/8 < 1/2` on the left forces two balls,
  radius `1` on the right needs one); this remark is not formalized.
* **Problem 2.10.4.** The book takes `F` to be an envelope; the proof does not use this, so `F`
  is any strictly positive measurable function.
* **Measurability.** The library's `L_r(Q)` seminorm (`eLpNorm`) is `∞` for functions that are
  not `Q`-a.e. strongly measurable. The comparisons therefore assume that the differences
  `f − g` of members are a.e. strongly measurable for every finitely discrete `Q`; this holds when
  singletons are measurable (`IsFinitelyDiscrete.aestronglyMeasurable`) or when the members are
  measurable. The function `F` is measurable (it defines the density of `R`).
* **Problem 2.10.5** is stated for real `a ≠ 0` (the class `a𝓕 = {a f}` and the envelope `aF`
  with `‖aF‖_{bQ,r} = |a| ‖F‖_{bQ,r}`), any measure `Q`, any `r` and `0 < b < ∞`; no
  measurability is needed.

## Non-vacuity

The two-point class `{0, 1}` with envelope `1` on `Unit` satisfies the hypotheses of all
results; at small radii its standardized packing number is `2`
(`finitelyDiscretePackingSup_pair_eq_two`), so the comparisons are between nontrivial values
(examples at the end of the file).
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Finitely discrete measures -/

/-- Under a finitely discrete measure every function is a.e. strongly measurable when
singletons are measurable. -/
theorem IsFinitelyDiscrete.aestronglyMeasurable [MeasurableSingletonClass 𝒳] {Q : Measure 𝒳}
    (hQ : IsFinitelyDiscrete Q) (g : 𝒳 → ℝ) : AEStronglyMeasurable g Q := by
  obtain ⟨m, x, w, rfl⟩ := hQ
  rw [← Measure.sum_fintype]
  exact aestronglyMeasurable_sum_measure_iff.2 fun _ => aestronglyMeasurable_dirac.smul_measure _

/-- A finite multiple of a finitely discrete measure is finitely discrete. -/
theorem IsFinitelyDiscrete.smul {Q : Measure 𝒳} (hQ : IsFinitelyDiscrete Q) {k : ℝ≥0∞}
    (hk : k ≠ ⊤) : IsFinitelyDiscrete (k • Q) := by
  obtain ⟨m, x, w, rfl⟩ := hQ
  refine ⟨m, x, fun j => k.toNNReal * w j, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ENNReal.coe_mul, ENNReal.coe_toNNReal hk]

/-- A finitely discrete measure is finite. -/
theorem IsFinitelyDiscrete.measure_univ_ne_top {Q : Measure 𝒳} (hQ : IsFinitelyDiscrete Q) :
    Q univ ≠ ⊤ := by
  obtain ⟨m, x, w, rfl⟩ := hQ
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.coe_ne_top

/-! ### The supremum over finitely discrete probability measures -/

/-- The standardized uniform packing number `sup_Q D(c ‖F‖_{Q,r}, 𝓕, L_r(Q))`, the supremum
over the finitely discrete probability measures `Q` with `‖F‖_{Q,r} > 0` (the uniform entropy
numbers of §2.10, p. 290 and Problems 2.10.3–2.10.4, p. 295, with packing numbers). -/
noncomputable def finitelyDiscretePackingSup (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    (c : ℝ≥0∞) : ℕ∞ :=
  ⨆ (Q : Measure 𝒳) (_ : IsFinitelyDiscrete Q) (_ : IsProbabilityMeasure Q)
    (_ : eLpNorm F r Q ≠ 0), lpPackingNumber r Q (c * eLpNorm F r Q) 𝓕

/-- Every finitely discrete measure, not necessarily a probability measure, is below the
supremum: normalize it to a probability measure, which does not change the standardized packing
number (`lpPackingNumber_smul_measure`). -/
theorem lpPackingNumber_le_finitelyDiscretePackingSup {r : ℝ≥0∞} {R : Measure 𝒳}
    (hR : IsFinitelyDiscrete R) {F : 𝒳 → ℝ} (hF : eLpNorm F r R ≠ 0) (𝓕 : Set (𝒳 → ℝ))
    (c : ℝ≥0∞) :
    lpPackingNumber r R (c * eLpNorm F r R) 𝓕 ≤ finitelyDiscretePackingSup r 𝓕 F c := by
  have hR0 : R ≠ 0 := by rintro rfl; exact hF (by simp)
  set k := R univ with hkdef
  have hk0 : k ≠ 0 := by rwa [hkdef, Ne, Measure.measure_univ_eq_zero]
  have hktop : k ≠ ⊤ := hR.measure_univ_ne_top
  set R' : Measure 𝒳 := k⁻¹ • R with hR'def
  have hRR' : R = k • R' := by rw [hR'def, smul_smul, ENNReal.mul_inv_cancel hk0 hktop, one_smul]
  have hprob : IsProbabilityMeasure R' :=
    ⟨by rw [hR'def, Measure.smul_apply, smul_eq_mul, ← hkdef, ENNReal.inv_mul_cancel hk0 hktop]⟩
  have hR'fd : IsFinitelyDiscrete R' := hR.smul (ENNReal.inv_ne_top.2 hk0)
  have hF' : eLpNorm F r R' ≠ 0 := by
    intro h0
    apply hF
    rw [hRR']
    exact le_antisymm ((eLpNorm_smul_measure_le k F r R').trans (by rw [h0, smul_zero])) zero_le
  rw [hRR', lpPackingNumber_smul_measure R' hk0 hktop]
  exact le_iSup_of_le R' (le_iSup_of_le hR'fd (le_iSup_of_le hprob (le_iSup_of_le hF' le_rfl)))

/-! ### Problem 2.10.5: scaling of the class and the measure -/

/-- Scaling the class and the envelope by `a ≠ 0` does not change the standardized packing
number: `D(c ‖aF‖_{Q,r}, a𝓕, L_r(Q)) = D(c ‖F‖_{Q,r}, 𝓕, L_r(Q))`. -/
theorem lpPackingNumber_smul_class (r : ℝ≥0∞) (Q : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ))
    (F : 𝒳 → ℝ) {a : ℝ} (ha : a ≠ 0) (c : ℝ≥0∞) :
    lpPackingNumber r Q (c * eLpNorm (a • F) r Q) ((a • ·) '' 𝓕) =
      lpPackingNumber r Q (c * eLpNorm F r Q) 𝓕 := by
  have hα0 : ‖a‖ₑ ≠ 0 := enorm_ne_zero.2 ha
  have hαtop : ‖a‖ₑ ≠ ⊤ := enorm_ne_top
  have hdiff : ∀ (b : ℝ) (f g : 𝒳 → ℝ), b • f - b • g = b • (f - g) := fun b f g =>
    (smul_sub b f g).symm
  rw [eLpNorm_const_smul]
  refine le_antisymm ?_ ?_
  · refine lpPackingNumber_le_of_mapsTo (fun f => a⁻¹ • f) ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      simpa [smul_smul, inv_mul_cancel₀ ha] using hf
    · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hlt
      simp only [smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [hdiff, eLpNorm_const_smul] at hlt
      rw [show c * (‖a‖ₑ * eLpNorm F r Q) = ‖a‖ₑ * (c * eLpNorm F r Q) by ring] at hlt
      exact (ENNReal.mul_lt_mul_iff_right hα0 hαtop).1 hlt
  · refine lpPackingNumber_le_of_mapsTo (fun f => a • f) (fun f hf => ⟨f, hf, rfl⟩) ?_
    intro f _ g _ hlt
    rw [hdiff, eLpNorm_const_smul,
      show c * (‖a‖ₑ * eLpNorm F r Q) = ‖a‖ₑ * (c * eLpNorm F r Q) by ring]
    exact (ENNReal.mul_lt_mul_iff_right hα0 hαtop).2 hlt

/-- **Problem 2.10.5** (van der Vaart and Wellner (2023), p. 295): the expression
`D(ε ‖aF‖_{bQ,r}, a𝓕, L_r(bQ))` is constant in `a` and `b`, for real `a ≠ 0` and
`0 < b < ∞` (packing numbers for the book's covering numbers; any measure `Q`, any `r`, any
class, no measurability). -/
theorem lpPackingNumber_smul_class_smul_measure (r : ℝ≥0∞) (Q : Measure 𝒳)
    (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {a : ℝ} (ha : a ≠ 0) {b : ℝ≥0∞} (hb0 : b ≠ 0)
    (hbtop : b ≠ ⊤) (ε : ℝ≥0∞) :
    lpPackingNumber r (b • Q) (ε * eLpNorm (a • F) r (b • Q)) ((a • ·) '' 𝓕) =
      lpPackingNumber r Q (ε * eLpNorm F r Q) 𝓕 := by
  rw [lpPackingNumber_smul_measure Q hb0 hbtop, lpPackingNumber_smul_class r Q 𝓕 F ha]

/-! ### `L_r` norms through lower integrals -/

/-- `‖f‖_{μ,p} = (∫ |f|^p dμ)^{1/p}` for `0 < p < ∞`. -/
theorem eLpNorm_coe_nnreal_eq {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : AEStronglyMeasurable f μ)
    {p : ℝ≥0} (hp : p ≠ 0) :
    eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp) ENNReal.coe_ne_top hf,
    ENNReal.coe_toReal]

/-! ### Problem 2.10.3 -/

section Problem3

variable {r s : ℝ≥0}

/-- The arithmetic of Problem 2.10.3: if `2ε C^{1/s} < A^{1/s}`, `A ≤ B` and `D = 2^{s−r} C`,
then `2 ε^{s/r} D^{1/r} < B^{1/r}`. -/
private theorem two_mul_rpow_lt_of_lt (hr : 0 < r) (hrs : r < s) {A B C D ε : ℝ≥0∞}
    (hAB : A ≤ B) (hD : D = 2 ^ ((s : ℝ) - r) * C)
    (h : 2 * ε * C ^ (1 / (s : ℝ)) < A ^ (1 / (s : ℝ))) :
    2 * ε ^ ((s : ℝ) / r) * D ^ (1 / (r : ℝ)) < B ^ (1 / (r : ℝ)) := by
  have hr0 : (0 : ℝ) < r := hr
  have hs0 : (0 : ℝ) < s := hr.trans hrs
  have h1 : 2 ^ (s : ℝ) * ε ^ (s : ℝ) * C < A := by
    have := ENNReal.rpow_lt_rpow h hs0
    rwa [one_div, ENNReal.rpow_inv_rpow hs0.ne', ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.rpow_inv_rpow hs0.ne'] at this
  have h2 : 2 ^ (r : ℝ) * ε ^ (s : ℝ) * D = 2 ^ (s : ℝ) * ε ^ (s : ℝ) * C := by
    rw [hD, show (2 : ℝ≥0∞) ^ (s : ℝ) = 2 ^ (r : ℝ) * 2 ^ ((s : ℝ) - r) by
      rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, add_sub_cancel]]
    ring
  have h3 := ENNReal.rpow_lt_rpow ((h2 ▸ h1).trans_le hAB) (one_div_pos.2 hr0)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr0).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr0).le, one_div, ENNReal.rpow_rpow_inv hr0.ne',
    ← ENNReal.rpow_mul, ← div_eq_mul_inv] at h3
  simpa only [one_div] using h3

/-- The pointwise step of Problem 2.10.3: `|h|^s ≤ (2F)^{s−r} |h|^r` when `|h| ≤ 2F`. -/
private theorem enorm_rpow_le_mul (hrs : r < s) {h G : ℝ≥0∞} (hhG : h ≤ G) :
    h ^ (s : ℝ) ≤ G ^ ((s : ℝ) - r) * h ^ (r : ℝ) := by
  have hsr : (0 : ℝ) ≤ (s : ℝ) - r := sub_nonneg.2 (by exact_mod_cast hrs.le)
  calc h ^ (s : ℝ) = h ^ ((s : ℝ) - r) * h ^ (r : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hsr r.coe_nonneg, sub_add_cancel]
    _ ≤ G ^ ((s : ℝ) - r) * h ^ (r : ℝ) := by gcongr

/-- **Problem 2.10.3, one measure** (van der Vaart and Wellner (2023), p. 295, with the book's
hint): for `0 < r < s < ∞`, a class `𝓕` with measurable envelope `F` and any measure `Q` under
which the differences of members are a.e. strongly measurable, the measure
`dR = (2|F|)^{s−r} dQ` satisfies
`D(2ε ‖F‖_{Q,s}, 𝓕, L_s(Q)) ≤ D(2ε^{s/r} ‖F‖_{R,r}, 𝓕, L_r(R))`. The book prints `ε^{r/s}`; the
hint gives `ε^{s/r}` (see `not_finitelyDiscretePackingSup_le_book`). -/
theorem lpPackingNumber_le_withDensity_of_lt (hr : 0 < r) (hrs : r < s) {Q : Measure 𝒳}
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hm : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, AEStronglyMeasurable (f - g) Q) (ε : ℝ≥0∞) :
    lpPackingNumber s Q (2 * ε * eLpNorm F s Q) 𝓕 ≤
      lpPackingNumber r (Q.withDensity fun x => (2 * ‖F x‖ₑ) ^ ((s : ℝ) - r))
        (2 * ε ^ ((s : ℝ) / r) * eLpNorm F r
          (Q.withDensity fun x => (2 * ‖F x‖ₑ) ^ ((s : ℝ) - r))) 𝓕 := by
  set w : 𝒳 → ℝ≥0∞ := fun x => (2 * ‖F x‖ₑ) ^ ((s : ℝ) - r) with hwdef
  have hsr : (0 : ℝ) ≤ (s : ℝ) - r := sub_nonneg.2 (by exact_mod_cast hrs.le)
  have hwm : Measurable w := (measurable_const.mul hFm.enorm).pow_const _
  have hwlt : ∀ᵐ x ∂Q, w x < ⊤ := ae_of_all _ fun x =>
    lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_nonneg hsr
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top enorm_ne_top))
  have hac : Q.withDensity w ≪ Q := withDensity_absolutelyContinuous Q w
  have hr0 : r ≠ 0 := hr.ne'
  have hs0 : s ≠ 0 := (hr.trans hrs).ne'
  have hFQ : AEStronglyMeasurable F Q := hFm.aestronglyMeasurable
  -- the envelope norm under `R`
  have hD : ∫⁻ x, ‖F x‖ₑ ^ (r : ℝ) ∂Q.withDensity w =
      2 ^ ((s : ℝ) - r) * ∫⁻ x, ‖F x‖ₑ ^ (s : ℝ) ∂Q := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable Q hwm hwlt,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hsr ENNReal.ofNat_ne_top)]
    refine lintegral_congr fun x => ?_
    simp only [hwdef, Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hsr, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ hsr r.coe_nonneg, sub_add_cancel]
  refine lpPackingNumber_le_of_mapsTo id (fun f hf => hf) fun f hf g hg hlt => ?_
  simp only [id]
  have hfg := hm f hf g hg
  rw [eLpNorm_coe_nnreal_eq hfg hs0, eLpNorm_coe_nnreal_eq hFQ hs0] at hlt
  rw [eLpNorm_coe_nnreal_eq (hfg.mono_ac hac) hr0,
    eLpNorm_coe_nnreal_eq (hFQ.mono_ac hac) hr0]
  refine two_mul_rpow_lt_of_lt hr hrs ?_ hD hlt
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable Q hwm hwlt]
  refine lintegral_mono fun x => enorm_rpow_le_mul hrs ?_
  rw [two_mul]
  calc ‖(f - g) x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ := by rw [Pi.sub_apply]; exact enorm_sub_le
    _ ≤ ‖F x‖ₑ + ‖F x‖ₑ := by
        gcongr
        · rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((hF f hf x).trans (le_abs_self _))
        · rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((hF g hg x).trans (le_abs_self _))

/-- **Problem 2.10.3 in corrected form** (van der Vaart and Wellner (2023), p. 295): for
`0 < r < s < ∞` and a class `𝓕` with measurable envelope `F`,

  `sup_Q D(2ε ‖F‖_{Q,s}, 𝓕, L_s(Q)) ≤ sup_Q D(2ε^{s/r} ‖F‖_{Q,r}, 𝓕, L_r(Q))`,

both suprema over finitely discrete probability measures. The book prints `ε^{r/s}` on the
right, which is false (`not_finitelyDiscretePackingSup_le_book`); its hint gives `ε^{s/r}`.
The differences of members are assumed a.e. strongly measurable under finitely discrete
measures (`hm`; e.g. `IsFinitelyDiscrete.aestronglyMeasurable` for measurable singletons). -/
theorem finitelyDiscretePackingSup_le_of_lt (hr : 0 < r) (hrs : r < s) {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hm : ∀ Q : Measure 𝒳, IsFinitelyDiscrete Q →
      ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, AEStronglyMeasurable (f - g) Q) (ε : ℝ≥0∞) :
    finitelyDiscretePackingSup s 𝓕 F (2 * ε) ≤
      finitelyDiscretePackingSup r 𝓕 F (2 * ε ^ ((s : ℝ) / r)) := by
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ => iSup_le fun hFQ => ?_
  set w : 𝒳 → ℝ≥0∞ := fun x => (2 * ‖F x‖ₑ) ^ ((s : ℝ) - r) with hwdef
  have hsr : (0 : ℝ) ≤ (s : ℝ) - r := sub_nonneg.2 (by exact_mod_cast hrs.le)
  have hwm : Measurable w := (measurable_const.mul hFm.enorm).pow_const _
  have hwtop : ∀ x, w x ≠ ⊤ := fun x => ENNReal.rpow_ne_top_of_nonneg hsr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top enorm_ne_top)
  have hr0 : r ≠ 0 := hr.ne'
  have hs0 : s ≠ 0 := (hr.trans hrs).ne'
  have hFQm : AEStronglyMeasurable F Q := hFm.aestronglyMeasurable
  have hRfd : IsFinitelyDiscrete (Q.withDensity w) := hQ.withDensity hwm hwtop
  -- `‖F‖_{R,r} ≠ 0`
  have hFR : eLpNorm F r (Q.withDensity w) ≠ 0 := by
    rw [eLpNorm_coe_nnreal_eq (hFQm.mono_ac (withDensity_absolutelyContinuous Q w)) hr0,
      lintegral_withDensity_eq_lintegral_mul_non_measurable Q hwm
        (ae_of_all _ fun x => lt_top_iff_ne_top.2 (hwtop x))]
    have hC : ∫⁻ x, ‖F x‖ₑ ^ (s : ℝ) ∂Q ≠ 0 := by
      intro h0
      apply hFQ
      rw [eLpNorm_coe_nnreal_eq hFQm hs0, h0, ENNReal.zero_rpow_of_pos (by positivity)]
    have hEq : ∫⁻ x, (w * fun x => ‖F x‖ₑ ^ (r : ℝ)) x ∂Q =
        2 ^ ((s : ℝ) - r) * ∫⁻ x, ‖F x‖ₑ ^ (s : ℝ) ∂Q := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hsr ENNReal.ofNat_ne_top)]
      refine lintegral_congr fun x => ?_
      simp only [hwdef, Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hsr, mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ hsr r.coe_nonneg, sub_add_cancel]
    rw [hEq]
    intro h0
    rcases (ENNReal.rpow_eq_zero_iff).1 h0 with ⟨h1, -⟩ | ⟨-, h2⟩
    · rcases mul_eq_zero.1 h1 with h3 | h3
      · exact (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne' h3
      · exact hC h3
    · exact absurd h2 (not_lt.2 (one_div_pos.2 (by exact_mod_cast hr)).le)
  exact (lpPackingNumber_le_withDensity_of_lt hr hrs hFm hF (hm Q hQ) ε).trans
    (lpPackingNumber_le_finitelyDiscretePackingSup hRfd hFR 𝓕 _)

end Problem3

/-! ### Problem 2.10.4 -/

section Problem4

variable {r s : ℝ≥0}

/-- **Problem 2.10.4, one measure** (van der Vaart and Wellner (2023), p. 295, with the book's
hint): for `0 < r < s < ∞`, a strictly positive measurable `F` and any measure `Q` under which
the differences of members are a.e. strongly measurable, the measure `dR = F^{r−s} dQ` satisfies
`D(c ‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ D(c ‖F‖_{R,s}, 𝓕, L_s(R))`. By Hölder's inequality with exponents
`(s/r, s/(s − r))`, `Q|f − g|^r ≤ ‖f − g‖_{R,s}^r ‖F‖_{R,s}^{s−r}`, and
`‖F‖_{R,s}^s = ‖F‖_{Q,r}^r`. `F` need not be an envelope. -/
theorem lpPackingNumber_le_withDensity_of_pos (hr : 0 < r) (hrs : r < s) {Q : Measure 𝒳}
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hFm : Measurable F) (hFpos : ∀ x, 0 < F x)
    (hm : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, AEStronglyMeasurable (f - g) Q) (c : ℝ≥0∞) :
    lpPackingNumber r Q (c * eLpNorm F r Q) 𝓕 ≤
      lpPackingNumber s (Q.withDensity fun x => ‖F x‖ₑ ^ ((r : ℝ) - s))
        (c * eLpNorm F s (Q.withDensity fun x => ‖F x‖ₑ ^ ((r : ℝ) - s))) 𝓕 := by
  set w : 𝒳 → ℝ≥0∞ := fun x => ‖F x‖ₑ ^ ((r : ℝ) - s) with hwdef
  have hr0' : (0 : ℝ) < r := hr
  have hs0' : (0 : ℝ) < s := hr.trans hrs
  have hsr : (0 : ℝ) < (s : ℝ) - r := sub_pos.2 (by exact_mod_cast hrs)
  have hF0 : ∀ x, ‖F x‖ₑ ≠ 0 := fun x => enorm_ne_zero.2 (hFpos x).ne'
  have hwm : Measurable w := hFm.enorm.pow_const _
  have hwtop : ∀ x, w x ≠ ⊤ := fun x => by
    simp only [hwdef, Ne, ENNReal.rpow_eq_top_iff, hF0 x, false_and, enorm_ne_top, false_or,
      not_false_eq_true]
  have hwlt : ∀ᵐ x ∂Q, w x < ⊤ := ae_of_all _ fun x => lt_top_iff_ne_top.2 (hwtop x)
  have hac : Q.withDensity w ≪ Q := withDensity_absolutelyContinuous Q w
  have hFQ : AEStronglyMeasurable F Q := hFm.aestronglyMeasurable
  -- `w F^t = F^{t + r − s}`
  have hwF : ∀ (t : ℝ) x, w x * ‖F x‖ₑ ^ t = ‖F x‖ₑ ^ ((r : ℝ) - s + t) := fun t x => by
    rw [hwdef, ← ENNReal.rpow_add _ _ (hF0 x) enorm_ne_top]
  -- `‖F‖_{R,s}^s = ‖F‖_{Q,r}^r`
  have hC : ∫⁻ x, ‖F x‖ₑ ^ (s : ℝ) ∂Q.withDensity w = ∫⁻ x, ‖F x‖ₑ ^ (r : ℝ) ∂Q := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable Q hwm hwlt]
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, hwF, sub_add_cancel]
  refine lpPackingNumber_le_of_mapsTo id (fun f hf => hf) fun f hf g hg hlt => ?_
  simp only [id]
  have hfg := hm f hf g hg
  have hfgR := hfg.mono_ac hac
  rw [eLpNorm_coe_nnreal_eq hfg hr.ne', eLpNorm_coe_nnreal_eq hFQ hr.ne'] at hlt
  rw [eLpNorm_coe_nnreal_eq hfgR (hr.trans hrs).ne',
    eLpNorm_coe_nnreal_eq (hFQ.mono_ac hac) (hr.trans hrs).ne', hC]
  set A := ∫⁻ x, ‖(f - g) x‖ₑ ^ (r : ℝ) ∂Q
  set B := ∫⁻ x, ‖(f - g) x‖ₑ ^ (s : ℝ) ∂Q.withDensity w
  set C := ∫⁻ x, ‖F x‖ₑ ^ (r : ℝ) ∂Q
  by_contra hle
  push Not at hle
  -- Hölder: `A ≤ B^{r/s} C^{(s−r)/s}`
  have hhol : A ≤ B ^ ((r : ℝ) / s) * C ^ (((s : ℝ) - r) / s) := by
    have hpq : ((s : ℝ) / r).HolderConjugate ((s : ℝ) / (s - r)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hr0').2 (by exact_mod_cast hrs), ?_⟩
      field_simp
      ring
    have hA : A = ∫⁻ x, ((fun x => ‖(f - g) x‖ₑ ^ (r : ℝ)) *
        fun x => ‖F x‖ₑ ^ ((s : ℝ) - r)) x ∂Q.withDensity w := by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable Q hwm hwlt]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [mul_comm (‖(f - g) x‖ₑ ^ (r : ℝ)), ← mul_assoc, hwF]
      simp
    rw [hA]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq
      (hfgR.enorm.pow_const _) ((hFm.enorm.pow_const _).aemeasurable)).trans_eq ?_
    have e1 : ∀ x, (‖(f - g) x‖ₑ ^ (r : ℝ)) ^ ((s : ℝ) / r) = ‖(f - g) x‖ₑ ^ (s : ℝ) := fun x => by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr0'.ne']
    have e2 : ∀ x, (‖F x‖ₑ ^ ((s : ℝ) - r)) ^ ((s : ℝ) / (s - r)) = ‖F x‖ₑ ^ (s : ℝ) :=
      fun x => by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hsr.ne']
    simp only [e1, e2, hC]
    congr 2 <;> field_simp
  -- from `B^{1/s} ≤ c C^{1/s}`
  have hB : B ^ ((r : ℝ) / s) ≤ c ^ (r : ℝ) * C ^ ((r : ℝ) / s) := by
    have := ENNReal.rpow_le_rpow hle hr0'.le
    rwa [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hr0'.le, ← ENNReal.rpow_mul,
      one_div_mul_eq_div] at this
  have hAc : A ≤ c ^ (r : ℝ) * C := by
    calc A ≤ B ^ ((r : ℝ) / s) * C ^ (((s : ℝ) - r) / s) := hhol
      _ ≤ c ^ (r : ℝ) * C ^ ((r : ℝ) / s) * C ^ (((s : ℝ) - r) / s) := by gcongr
      _ = c ^ (r : ℝ) * C := by
          rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
            (div_nonneg hsr.le hs0'.le), ← add_div, add_sub_cancel, div_self hs0'.ne',
            ENNReal.rpow_one]
  have := ENNReal.rpow_le_rpow hAc (one_div_pos.2 hr0').le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr0').le, one_div,
    ENNReal.rpow_rpow_inv hr0'.ne', ← one_div] at this
  exact absurd hlt (not_lt.2 this)

/-- **Problem 2.10.4** (van der Vaart and Wellner (2023), p. 295): for a strictly positive
measurable function `F`, `r ↦ sup_Q D(c ‖F‖_{Q,r}, 𝓕, L_r(Q))` (supremum over finitely discrete
probability measures) is nondecreasing on `0 < r < ∞`. `F` need not be an envelope; the
differences of members are assumed a.e. strongly measurable under finitely discrete measures
(`hm`; e.g. `IsFinitelyDiscrete.aestronglyMeasurable` for measurable singletons). -/
theorem finitelyDiscretePackingSup_mono (hr : 0 < r) (hrs : r ≤ s) {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFpos : ∀ x, 0 < F x)
    (hm : ∀ Q : Measure 𝒳, IsFinitelyDiscrete Q →
      ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, AEStronglyMeasurable (f - g) Q) (c : ℝ≥0∞) :
    finitelyDiscretePackingSup r 𝓕 F c ≤ finitelyDiscretePackingSup s 𝓕 F c := by
  rcases hrs.eq_or_lt with rfl | hlt
  · exact le_rfl
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ => iSup_le fun hFQ => ?_
  set w : 𝒳 → ℝ≥0∞ := fun x => ‖F x‖ₑ ^ ((r : ℝ) - s) with hwdef
  have hF0 : ∀ x, ‖F x‖ₑ ≠ 0 := fun x => enorm_ne_zero.2 (hFpos x).ne'
  have hwm : Measurable w := hFm.enorm.pow_const _
  have hwtop : ∀ x, w x ≠ ⊤ := fun x => by
    simp only [hwdef, Ne, ENNReal.rpow_eq_top_iff, hF0 x, false_and, enorm_ne_top, false_or,
      not_false_eq_true]
  have hFQm : AEStronglyMeasurable F Q := hFm.aestronglyMeasurable
  have hRfd : IsFinitelyDiscrete (Q.withDensity w) := hQ.withDensity hwm hwtop
  have hs0 : s ≠ 0 := (hr.trans hlt).ne'
  have hFR : eLpNorm F s (Q.withDensity w) ≠ 0 := by
    rw [eLpNorm_coe_nnreal_eq (hFQm.mono_ac (withDensity_absolutelyContinuous Q w)) hs0,
      lintegral_withDensity_eq_lintegral_mul_non_measurable Q hwm
        (ae_of_all _ fun x => lt_top_iff_ne_top.2 (hwtop x))]
    have hEq : ∫⁻ x, (w * fun x => ‖F x‖ₑ ^ (s : ℝ)) x ∂Q = ∫⁻ x, ‖F x‖ₑ ^ (r : ℝ) ∂Q := by
      refine lintegral_congr fun x => ?_
      simp only [hwdef, Pi.mul_apply]
      rw [← ENNReal.rpow_add _ _ (hF0 x) enorm_ne_top, sub_add_cancel]
    rw [hEq]
    intro h0
    apply hFQ
    rcases (ENNReal.rpow_eq_zero_iff).1 h0 with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [eLpNorm_coe_nnreal_eq hFQm hr.ne', h1, ENNReal.zero_rpow_of_pos (by positivity)]
    · exact absurd h2 (not_lt.2 (one_div_pos.2 (by exact_mod_cast hr.trans hlt)).le)
  exact (lpPackingNumber_le_withDensity_of_pos hr hlt hFm hFpos (hm Q hQ) c).trans
    (lpPackingNumber_le_finitelyDiscretePackingSup hRfd hFR 𝓕 _)

end Problem4

/-! ### The two-point class and the misprint in Problem 2.10.3 -/

section Pair

/-- The two-point class `{0, 1}` of constant functions. -/
def zeroOnePair (𝒳 : Type*) : Set (𝒳 → ℝ) := {fun _ => 0, fun _ => 1}

variable {Q : Measure 𝒳} [IsProbabilityMeasure Q]

/-- Under a probability measure, `‖1‖_{Q,p} = 1` for `p ≠ 0`. -/
theorem eLpNorm_one_const_eq_one {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (fun _ : 𝒳 => (1 : ℝ)) p Q = 1 := by
  rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero Q), measure_univ, ENNReal.one_rpow,
    mul_one, enorm_one]

/-- The two members of `{0, 1}` are at `L_p(Q)` distance `1`. -/
theorem eLpNorm_sub_of_mem_zeroOnePair {p : ℝ≥0∞} (hp : p ≠ 0) {f g : 𝒳 → ℝ}
    (hf : f ∈ zeroOnePair 𝒳) (hg : g ∈ zeroOnePair 𝒳) (hfg : f ≠ g) :
    eLpNorm (f - g) p Q = 1 := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
  · exact absurd rfl hfg
  · have : ((fun _ : 𝒳 => (0 : ℝ)) - fun _ => 1) = -fun _ => (1 : ℝ) := by
      funext; simp
    rw [this, eLpNorm_neg, eLpNorm_one_const_eq_one hp]
  · have : ((fun _ : 𝒳 => (1 : ℝ)) - fun _ => 0) = fun _ => (1 : ℝ) := by
      funext; simp
    rw [this, eLpNorm_one_const_eq_one hp]
  · exact absurd rfl hfg

/-- `D(c ‖1‖_{Q,p}, {0, 1}, L_p(Q)) ≤ 1` for `c ≥ 1`. -/
theorem lpPackingNumber_zeroOnePair_le_one {p : ℝ≥0∞} (hp : p ≠ 0) {c : ℝ≥0∞} (hc : 1 ≤ c) :
    lpPackingNumber p Q (c * eLpNorm (fun _ : 𝒳 => (1 : ℝ)) p Q) (zeroOnePair 𝒳) ≤ 1 := by
  rw [eLpNorm_one_const_eq_one hp, mul_one]
  have := lpPackingNumber_le_of_forall_finset (r := p) (Q := Q) (ε := c) (𝓕 := zeroOnePair 𝒳)
    (M := 1) fun S hS hsep => by
      refine Finset.card_le_one.2 fun f hf g hg => ?_
      by_contra hfg
      have : c < eLpNorm (f - g) p Q := hsep hf hg hfg
      rw [eLpNorm_sub_of_mem_zeroOnePair hp (hS hf) (hS hg) hfg] at this
      exact absurd (hc.trans_lt this) (lt_irrefl _)
  exact_mod_cast this

/-- `D(c ‖1‖_{Q,p}, {0, 1}, L_p(Q)) ≥ 2` for `c < 1`, on a nonempty space. -/
theorem two_le_lpPackingNumber_zeroOnePair [Nonempty 𝒳] {p : ℝ≥0∞} (hp : p ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) :
    2 ≤ lpPackingNumber p Q (c * eLpNorm (fun _ : 𝒳 => (1 : ℝ)) p Q) (zeroOnePair 𝒳) := by
  rw [eLpNorm_one_const_eq_one hp, mul_one]
  have hne : (fun _ : 𝒳 => (0 : ℝ)) ≠ fun _ => 1 := fun h => by
    have := congrFun h (Classical.arbitrary 𝒳)
    norm_num at this
  refine le_iSup_of_le (zeroOnePair 𝒳) (le_iSup_of_le subset_rfl (le_iSup_of_le ?_ ?_))
  · intro f hf g hg hfg
    rw [eLpNorm_sub_of_mem_zeroOnePair hp hf hg hfg]
    exact hc
  · rw [zeroOnePair, encard_pair hne]

/-- The standardized packing number of `{0, 1}` with envelope `1` on `Unit` is `2` for
`c < 1`. -/
theorem finitelyDiscretePackingSup_pair_eq_two {p : ℝ≥0∞} (hp : p ≠ 0) {c : ℝ≥0∞}
    (hc : c < 1) : finitelyDiscretePackingSup p (zeroOnePair Unit) (fun _ => 1) c = 2 := by
  refine le_antisymm (iSup_le fun Q => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_) ?_
  · refine lpPackingNumber_le_of_forall_finset fun S hS _ => ?_
    unfold zeroOnePair at hS
    calc S.card = (S : Set (Unit → ℝ)).ncard := (ncard_coe_finset S).symm
      _ ≤ ({fun _ => 0, fun _ => 1} : Set (Unit → ℝ)).ncard := ncard_le_ncard hS (toFinite _)
      _ ≤ 2 := (ncard_insert_le _ _).trans (by rw [ncard_singleton])
  · have hfd : IsFinitelyDiscrete (Measure.dirac ()) := ⟨1, fun _ => (), fun _ => 1, by simp⟩
    have hF : eLpNorm (fun _ : Unit => (1 : ℝ)) p (Measure.dirac ()) ≠ 0 := by
      rw [eLpNorm_one_const_eq_one hp]; exact one_ne_zero
    exact (two_le_lpPackingNumber_zeroOnePair hp hc).trans
      (le_iSup_of_le (Measure.dirac ()) (le_iSup_of_le hfd (le_iSup_of_le inferInstance
        (le_iSup_of_le hF le_rfl))))

/-- **The printed form of Problem 2.10.3 is false** (van der Vaart and Wellner (2023), p. 295):
with `ε^{r/s}` as printed, the inequality
`sup_Q D(2ε ‖F‖_{Q,s}, 𝓕, L_s(Q)) ≤ sup_Q D(2ε^{r/s} ‖F‖_{Q,r}, 𝓕, L_r(Q))` fails for the class
`{0, 1}` on `Unit` with envelope `1`, `r = 1`, `s = 4` and `ε = 1/16`: the left side is
`D(1/8) = 2` and the right side is `D(1) = 1`. The corrected inequality with `ε^{s/r}` is
`finitelyDiscretePackingSup_le_of_lt`. -/
theorem not_finitelyDiscretePackingSup_le_book :
    ¬ finitelyDiscretePackingSup (4 : ℝ≥0) (zeroOnePair Unit) (fun _ => 1)
        (2 * ((2 : ℝ≥0∞)⁻¹ ^ (4 : ℕ))) ≤
      finitelyDiscretePackingSup (1 : ℝ≥0) (zeroOnePair Unit) (fun _ => 1)
        (2 * ((2 : ℝ≥0∞)⁻¹ ^ (4 : ℕ)) ^ (((1 : ℝ≥0) : ℝ) / ((4 : ℝ≥0) : ℝ))) := by
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have h1 : ((1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have hc : 2 * ((2 : ℝ≥0∞)⁻¹ ^ (4 : ℕ)) < 1 := by
    rw [show (2 : ℝ≥0∞)⁻¹ ^ (4 : ℕ) = 2⁻¹ * 2⁻¹ ^ (3 : ℕ) by ring, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    exact pow_lt_one₀ zero_le (ENNReal.inv_lt_one.2 ENNReal.one_lt_two) (by norm_num)
  have hroot : ((2 : ℝ≥0∞)⁻¹ ^ (4 : ℕ)) ^ (((1 : ℝ≥0) : ℝ) / ((4 : ℝ≥0) : ℝ)) = 2⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [finitelyDiscretePackingSup_pair_eq_two h4 hc, hroot,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, not_le]
  refine lt_of_le_of_lt (iSup_le fun Q => iSup_le fun _ => iSup_le fun hQ => iSup_le fun _ =>
    lpPackingNumber_zeroOnePair_le_one (Q := Q) h1 le_rfl) ?_
  norm_num

end Pair

/-! ### Non-vacuity -/

/-- Problem 2.10.3 (corrected) for the class `{0, 1}` with envelope `1` on `Unit`: the left side
is `2` (`finitelyDiscretePackingSup_pair_eq_two`), so the inequality is between nontrivial
values. -/
example : finitelyDiscretePackingSup (4 : ℝ≥0) (zeroOnePair Unit) (fun _ => 1)
      (2 * ((2 : ℝ≥0∞)⁻¹ ^ (4 : ℕ))) ≤
    finitelyDiscretePackingSup (1 : ℝ≥0) (zeroOnePair Unit) (fun _ => 1)
      (2 * ((2 : ℝ≥0∞)⁻¹ ^ (4 : ℕ)) ^ (((4 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ))) :=
  finitelyDiscretePackingSup_le_of_lt (by norm_num) (by norm_num) measurable_const
    (fun f hf x => by rcases hf with rfl | rfl <;> norm_num)
    (fun _ hQ _ _ _ _ => hQ.aestronglyMeasurable _) _

/-- Problem 2.10.4 for the class `{0, 1}` with the positive function `1` on `Unit`, between
the exponents `1` and `2`; at `c = 1/2` both sides are `2`. -/
example : finitelyDiscretePackingSup (1 : ℝ≥0) (zeroOnePair Unit) (fun _ => 1) 2⁻¹ = 2 ∧
    finitelyDiscretePackingSup (1 : ℝ≥0) (zeroOnePair Unit) (fun _ => 1) 2⁻¹ ≤
      finitelyDiscretePackingSup (2 : ℝ≥0) (zeroOnePair Unit) (fun _ => 1) 2⁻¹ :=
  ⟨finitelyDiscretePackingSup_pair_eq_two (by norm_num) (ENNReal.inv_lt_one.2 ENNReal.one_lt_two),
    finitelyDiscretePackingSup_mono (by norm_num) (by norm_num) measurable_const
      (fun _ => one_pos) (fun _ hQ _ _ _ _ => hQ.aestronglyMeasurable _) _⟩

/-- Problem 2.10.5 for the class `{0, 1}` on `Unit`, scaled by `a = 3` and `b = 5`, at
`Q = δ_()`: the standardized packing number at `c = 1/2` is `2` before and after scaling. -/
example : 2 ≤ lpPackingNumber 1 ((5 : ℝ≥0∞) • Measure.dirac ())
    (2⁻¹ * eLpNorm ((3 : ℝ) • fun _ : Unit => (1 : ℝ)) 1 ((5 : ℝ≥0∞) • Measure.dirac ()))
    (((3 : ℝ) • ·) '' zeroOnePair Unit) := by
  rw [lpPackingNumber_smul_class_smul_measure 1 _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  exact two_le_lpPackingNumber_zeroOnePair one_ne_zero (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)

end EmpiricalProcess
