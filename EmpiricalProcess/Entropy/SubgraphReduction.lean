/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Entropy.Packing
import EmpiricalProcess.VC.Subgraph
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Reduction of packing numbers of functions to packing numbers of subgraphs

van der Vaart and Wellner (2023), proof of Theorem 2.6.7 (p. 206). For a class `𝓕` with envelope
`F` and a probability measure `Q`:

* (`r = 1`) By Fubini's theorem `Q|f − g| = (Q ⊗ λ)(C_f △ C_g)` for the subgraphs `C_f`, and
  `C_f △ C_g ⊆ {(x, t) : |t| ≤ F x}`. Renormalizing `Q ⊗ λ` on this set to the probability
  measure `P = (Q ⊗ λ) / (2 Q F)` turns `L_1(Q)`-separation `ε Q F` of functions into
  `L_1(P)`-separation `ε / 2` of their subgraphs.
* (`r ≥ 1`) `Q|f − g|^r ≤ Q|f − g| (2F)^{r−1} = 2^{r−1} R|f − g| · Q F^{r−1}` for the probability
  measure `R` with density `F^{r−1} / Q F^{r−1}` with respect to `Q`, which turns
  `L_r(Q)`-separation `2 ε ‖F‖_{Q,r}` into `L_1(R)`-separation `ε^r R F`.

The book states these for covering numbers; here they are stated for packing numbers.

## Main declarations

* `lpPackingNumber_le_of_mapsTo`: a separation-preserving map between classes bounds packing
  numbers.
* `subgraphMeasure Q F`: the measure `P` above, `isProbabilityMeasure_subgraphMeasure`.
* `lintegral_enorm_sub_eq_prod_symmDiff`: `Q|f − g| = (Q ⊗ λ)(C_f △ C_g)`.
* `lpPackingNumber_one_le_setPackingNumber_subgraph`: the `r = 1` reduction.
* `envelopeDensityMeasure Q F r`: the measure `R` above,
  `isProbabilityMeasure_envelopeDensityMeasure`, `integral_envelopeDensityMeasure`.
* `lpPackingNumber_le_lpPackingNumber_one_envelopeDensityMeasure`: the `r ≥ 1` reduction.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-! ### Transfer of packing numbers -/

/-- If `φ` maps `𝓕` into `𝓖` and turns `ε`-separated pairs into `δ`-separated pairs, then
`D(ε, 𝓕, L_r(Q)) ≤ D(δ, 𝓖, L_{r'}(Q'))`. Used in the proof of Theorem 2.6.7 (p. 206). -/
theorem lpPackingNumber_le_of_mapsTo {r r' : ℝ≥0∞} {Q : Measure α} {Q' : Measure β}
    {ε δ : ℝ≥0∞} {𝓕 : Set (α → ℝ)} {𝓖 : Set (β → ℝ)} (φ : (α → ℝ) → (β → ℝ))
    (hmaps : MapsTo φ 𝓕 𝓖)
    (hsep : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ε < eLpNorm (f - g) r Q → δ < eLpNorm (φ f - φ g) r' Q') :
    lpPackingNumber r Q ε 𝓕 ≤ lpPackingNumber r' Q' δ 𝓖 := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hSsep => ?_
  have hinj : InjOn φ S := by
    intro f hf g hg hfg
    by_contra hne
    have := hsep f (hS hf) g (hS hg) (hSsep hf hg hne)
    simp [hfg] at this
  refine le_iSup_of_le (φ '' S) (le_iSup_of_le ((image_mono hS).trans hmaps.image_subset)
    (le_iSup_of_le ?_ (hinj.encard_image).ge))
  rw [hinj.pairwise_image]
  intro f hf g hg hne
  exact hsep f (hS hf) g (hS hg) (hSsep hf hg hne)

/-! ### The case `r = 1`: subgraphs -/

/-- Subgraphs of measurable functions are measurable (p. 206). -/
theorem measurableSet_subgraph {f : α → ℝ} (hf : Measurable f) : MeasurableSet (subgraph f) :=
  measurableSet_lt measurable_snd (hf.comp measurable_fst)

/-- The section of `C_f △ C_g` at `x` has Lebesgue measure `|f x − g x|`. -/
theorem volume_Iio_symmDiff_Iio (a b : ℝ) :
    volume (Iio a ∆ Iio b) = ENNReal.ofReal |a - b| := by
  rcases le_total a b with hab | hab
  · have : Iio a ∆ Iio b = Ico a b := by
      ext t; simp only [mem_symmDiff, mem_Iio, mem_Ico]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      · rintro ⟨h1, h2⟩; right; exact ⟨h2, not_lt.2 h1⟩
    rw [this, Real.volume_Ico, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  · have : Iio a ∆ Iio b = Ico b a := by
      ext t; simp only [mem_symmDiff, mem_Iio, mem_Ico]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      · rintro ⟨h1, h2⟩; left; exact ⟨h2, not_lt.2 h1⟩
    rw [this, Real.volume_Ico, abs_of_nonneg (sub_nonneg.2 hab)]

/-- Fubini's theorem in the proof of Theorem 2.6.7 (p. 206): `Q|f − g| = (Q ⊗ λ)(C_f △ C_g)`. -/
theorem lintegral_enorm_sub_eq_prod_symmDiff (Q : Measure α) {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ x, ‖f x - g x‖ₑ ∂Q = (Q.prod volume) (subgraph f ∆ subgraph g) := by
  rw [Measure.prod_apply ((measurableSet_subgraph hf).symmDiff (measurableSet_subgraph hg))]
  refine lintegral_congr fun x => ?_
  have : Prod.mk x ⁻¹' (subgraph f ∆ subgraph g) = Iio (f x) ∆ Iio (g x) := rfl
  rw [this, volume_Iio_symmDiff_Iio, Real.eNorm_eq_ofReal_abs]

omit [MeasurableSpace α] in
/-- `C_f △ C_g ⊆ {(x, t) : |t| ≤ F x}` when `|f|, |g| ≤ F` (p. 206). -/
theorem subgraph_symmDiff_subset {f g F : α → ℝ} (hf : ∀ x, |f x| ≤ F x)
    (hg : ∀ x, |g x| ≤ F x) : subgraph f ∆ subgraph g ⊆ {p | |p.2| ≤ F p.1} := by
  rintro ⟨x, t⟩ h
  simp only [mem_symmDiff, mem_subgraph, not_lt] at h
  have h1 := abs_le.1 (hf x); have h2 := abs_le.1 (hg x)
  simp only [mem_ofPred_eq, abs_le]
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> constructor <;> linarith

/-- The probability measure `P = (Q ⊗ λ) / (2 Q F)` on `{(x, t) : |t| ≤ F x}` of the proof of
Theorem 2.6.7 (p. 206), on `α × ℝ` with its product σ-algebra. -/
noncomputable def subgraphMeasure (Q : Measure α) (F : α → ℝ) : Measure (α × ℝ) :=
  (ENNReal.ofReal (2 * ∫ x, F x ∂Q))⁻¹ • (Q.prod volume).restrict {p | |p.2| ≤ F p.1}

/-- The strip `{(x, t) : |t| ≤ F x}` is measurable for measurable `F`. -/
theorem measurableSet_abs_le {F : α → ℝ} (hF : Measurable F) :
    MeasurableSet {p : α × ℝ | |p.2| ≤ F p.1} :=
  measurableSet_le (continuous_abs.measurable.comp measurable_snd) (hF.comp measurable_fst)

/-- `(Q ⊗ λ){(x, t) : |t| ≤ F x} = 2 Q F`. -/
theorem prod_abs_le_eq (Q : Measure α) {F : α → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F Q) :
    (Q.prod volume) {p : α × ℝ | |p.2| ≤ F p.1} = ENNReal.ofReal (2 * ∫ x, F x ∂Q) := by
  rw [Measure.prod_apply (measurableSet_abs_le hF), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hFi.const_mul 2)
      (Filter.Eventually.of_forall fun x => by simpa using hF0 x)]
  refine lintegral_congr fun x => ?_
  have : Prod.mk x ⁻¹' {p : α × ℝ | |p.2| ≤ F p.1} = Icc (-F x) (F x) := by
    ext t; simp [abs_le]
  rw [this, Real.volume_Icc]; ring_nf

/-- `P` is a probability measure (proof of Theorem 2.6.7, p. 206). -/
theorem isProbabilityMeasure_subgraphMeasure (Q : Measure α) {F : α → ℝ} (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F Q) (hpos : 0 < ∫ x, F x ∂Q) :
    IsProbabilityMeasure (subgraphMeasure Q F) := by
  constructor
  rw [subgraphMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    prod_abs_le_eq Q hF hF0 hFi, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp; linarith) ENNReal.ofReal_ne_top

/-- `‖1_{C_f} − 1_{C_g}‖_{P,1} = (2 Q F)⁻¹ ‖f − g‖_{Q,1}` (proof of Theorem 2.6.7, p. 206). -/
theorem eLpNorm_indicator_subgraph_sub (Q : Measure α) {F f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfF : ∀ x, |f x| ≤ F x) (hgF : ∀ x, |g x| ≤ F x) :
    eLpNorm ((subgraph f).indicator (1 : α × ℝ → ℝ) - (subgraph g).indicator 1) 1
        (subgraphMeasure Q F) =
      (ENNReal.ofReal (2 * ∫ x, F x ∂Q))⁻¹ * eLpNorm (f - g) 1 Q := by
  rw [eLpNorm_indicator_sub_indicator (measurableSet_subgraph hf) (measurableSet_subgraph hg)
    one_ne_zero ENNReal.one_ne_top, subgraphMeasure, Measure.smul_apply,
    Measure.restrict_apply ((measurableSet_subgraph hf).symmDiff (measurableSet_subgraph hg)),
    inter_eq_left.2 (subgraph_symmDiff_subset hfF hgF),
    eLpNorm_one_eq_lintegral_eNorm (hf.sub hg).aestronglyMeasurable,
    ← lintegral_enorm_sub_eq_prod_symmDiff Q hf hg]
  simp

/-- **Proof of Theorem 2.6.7, case `r = 1`** (van der Vaart and Wellner 2023, p. 206), for
packing numbers: `D(ε Q F, 𝓕, L_1(Q)) ≤ D(ε / 2, {C_f : f ∈ 𝓕}, L_1(P))` with
`P = subgraphMeasure Q F = (Q ⊗ λ) / (2 Q F)`. In fact the separations correspond exactly
(`eLpNorm_indicator_subgraph_sub`). The hypothesis `0 < ∫ F ∂Q` forces `F` to be integrable
(a Bochner integral of a non-integrable function is `0`). Neither measurability of `F` nor `Q`, `P`
being probability measures is needed here; `isProbabilityMeasure_subgraphMeasure` gives the latter
for `P` when `F ≥ 0` is measurable and integrable. -/
theorem lpPackingNumber_one_le_setPackingNumber_subgraph (Q : Measure α) {F : α → ℝ}
    (hpos : 0 < ∫ x, F x ∂Q) {𝓕 : Set (α → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber 1 Q (ENNReal.ofReal (ε * ∫ x, F x ∂Q)) 𝓕 ≤
      setPackingNumber 1 (subgraphMeasure Q F) (ENNReal.ofReal (ε / 2)) (subgraph '' 𝓕) := by
  refine lpPackingNumber_le_of_mapsTo (fun f => (subgraph f).indicator 1)
    (fun f hf => ⟨subgraph f, mem_image_of_mem _ hf, rfl⟩) fun f hf g hg hfg => ?_
  rw [eLpNorm_indicator_subgraph_sub Q (h𝓕m f hf) (h𝓕m g hg) (h𝓕F f hf) (h𝓕F g hg)]
  have hc0 : ENNReal.ofReal (2 * ∫ x, F x ∂Q) ≠ 0 := by simp; linarith
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inl hc0)
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
  convert hfg using 2
  ring

/-! ### The case `r ≥ 1`: change of measure -/

/-- `a^r = a · a^{r−1}` for `a ≥ 0` and `r ≥ 1`. -/
theorem rpow_eq_mul_rpow_sub_one {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) : a ^ r = a * a ^ (r - 1) := by
  conv_lhs => rw [show r = 1 + (r - 1) by ring]
  rw [Real.rpow_add' ha (by linarith), Real.rpow_one]

/-- If `Q F^r < ∞` for a finite measure `Q` and `r ≥ 1`, then `Q F^{r−1} < ∞`
(proof of Theorem 2.6.7, p. 206). -/
theorem integrable_rpow_sub_one {Q : Measure α} [IsFiniteMeasure Q] {F : α → ℝ}
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {r : ℝ} (hr : 1 ≤ r)
    (hFr : Integrable (fun x => F x ^ r) Q) : Integrable (fun x => F x ^ (r - 1)) Q := by
  refine ((integrable_const (1 : ℝ)).add hFr).mono' (hF.pow_const _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hF0 x) _)]
  have h0 := Real.rpow_nonneg (hF0 x) r
  show _ ≤ 1 + F x ^ r
  rcases le_total (F x) 1 with h | h
  · have := Real.rpow_le_one (hF0 x) h (by linarith : 0 ≤ r - 1)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : r - 1 ≤ r)
    linarith

/-- If `0 < Q F^r < ∞` for a finite measure `Q` and `r ≥ 1`, then `0 < Q F^{r−1}`. -/
theorem integral_rpow_sub_one_pos {Q : Measure α} [IsFiniteMeasure Q] {F : α → ℝ}
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {r : ℝ} (hr : 1 ≤ r)
    (hFr : Integrable (fun x => F x ^ r) Q) (hpos : 0 < ∫ x, F x ^ r ∂Q) :
    0 < ∫ x, F x ^ (r - 1) ∂Q := by
  have hint := integrable_rpow_sub_one hF hF0 hr hFr
  have hnn : 0 ≤ᵐ[Q] fun x => F x ^ (r - 1) :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hF0 x) _
  refine lt_of_le_of_ne (integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _) fun h => ?_
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h.symm
  have : (fun x => F x ^ r) =ᵐ[Q] 0 := h0.mono fun x hx => by
    simp only [Pi.zero_apply] at hx ⊢
    rw [rpow_eq_mul_rpow_sub_one (hF0 x) hr, hx, mul_zero]
  rw [integral_congr_ae this] at hpos
  simp at hpos

/-- The probability measure `R` of the proof of Theorem 2.6.7 (p. 206): `Q` with density
`F^{r−1} / Q F^{r−1}`. -/
noncomputable def envelopeDensityMeasure (Q : Measure α) (F : α → ℝ) (r : ℝ) : Measure α :=
  Q.withDensity fun x => ENNReal.ofReal (F x ^ (r - 1) / ∫ y, F y ^ (r - 1) ∂Q)

/-- `R` is a probability measure (proof of Theorem 2.6.7, p. 206). -/
theorem isProbabilityMeasure_envelopeDensityMeasure (Q : Measure α) [IsFiniteMeasure Q]
    {F : α → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {r : ℝ} (hr : 1 ≤ r)
    (hFr : Integrable (fun x => F x ^ r) Q) (hpos : 0 < ∫ x, F x ^ r ∂Q) :
    IsProbabilityMeasure (envelopeDensityMeasure Q F r) := by
  have hm := integral_rpow_sub_one_pos hF hF0 hr hFr hpos
  have hint := integrable_rpow_sub_one hF hF0 hr hFr
  constructor
  rw [envelopeDensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun x => div_nonneg (Real.rpow_nonneg (hF0 x) _) hm.le),
    integral_div, div_self hm.ne', ENNReal.ofReal_one]

/-- `R F = Q F^r / Q F^{r−1}` (proof of Theorem 2.6.7, p. 206). -/
theorem integral_envelopeDensityMeasure (Q : Measure α) {F : α → ℝ} (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) {r : ℝ} (hr : 1 ≤ r) :
    ∫ x, F x ∂(envelopeDensityMeasure Q F r) =
      (∫ x, F x ^ r ∂Q) / ∫ x, F x ^ (r - 1) ∂Q := by
  set m := ∫ x, F x ^ (r - 1) ∂Q
  have : (fun x => ENNReal.ofReal (F x ^ (r - 1) / m)) =
      fun x => ((Real.toNNReal (F x ^ (r - 1) / m) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [envelopeDensityMeasure, this,
    integral_withDensity_eq_integral_smul ((hF.pow_const _).div_const _).real_toNNReal,
    ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
  have hm0 : 0 ≤ m := integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  rw [rpow_eq_mul_rpow_sub_one (hF0 x) hr,
    max_eq_left (div_nonneg (Real.rpow_nonneg (hF0 x) _) hm0)]
  ring

/-- `‖f − g‖_{R,1} = Q(F^{r−1} |f − g|) / Q F^{r−1}`. -/
theorem eLpNorm_one_envelopeDensityMeasure (Q : Measure α) {F f : α → ℝ} (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (r : ℝ) (hf : Measurable f) :
    eLpNorm f 1 (envelopeDensityMeasure Q F r) =
      ∫⁻ x, ENNReal.ofReal (F x ^ (r - 1) / (∫ y, F y ^ (r - 1) ∂Q) * |f x|) ∂Q := by
  have hm0 : 0 ≤ ∫ y, F y ^ (r - 1) ∂Q := integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, envelopeDensityMeasure,
    lintegral_withDensity_eq_lintegral_mul _ ((hF.pow_const _).div_const _).ennreal_ofReal
      hf.enorm]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (hF0 x) _) hm0)]

/-- **Proof of Theorem 2.6.7, case `r ≥ 1`** (van der Vaart and Wellner 2023, p. 206), for
packing numbers: `D(2 ε ‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ D(ε^r R F, 𝓕, L_1(R))`, where
`R = envelopeDensityMeasure Q F r` has density `F^{r−1} / Q F^{r−1}` with respect to `Q`, so
that `R F = Q F^r / Q F^{r−1}` (`integral_envelopeDensityMeasure`). It rests on
`Q|f − g|^r ≤ 2^{r−1} R|f − g| · Q F^{r−1}`. -/
theorem lpPackingNumber_le_lpPackingNumber_one_envelopeDensityMeasure (Q : Measure α)
    [IsFiniteMeasure Q] {F : α → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {r : ℝ}
    (hr : 1 ≤ r) (hFr : Integrable (fun x => F x ^ r) Q) (hpos : 0 < ∫ x, F x ^ r ∂Q)
    {𝓕 : Set (α → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber (ENNReal.ofReal r) Q
        (ENNReal.ofReal (2 * ε * (∫ x, F x ^ r ∂Q) ^ (1 / r))) 𝓕 ≤
      lpPackingNumber 1 (envelopeDensityMeasure Q F r)
        (ENNReal.ofReal (ε ^ r * ∫ x, F x ∂(envelopeDensityMeasure Q F r))) 𝓕 := by
  have hm := integral_rpow_sub_one_pos hF hF0 hr hFr hpos
  rw [integral_envelopeDensityMeasure Q hF hF0 hr]
  set m := ∫ x, F x ^ (r - 1) ∂Q with hm_def
  set S := ∫ x, F x ^ r ∂Q with hS_def
  have hr0 : 0 < r := by linarith
  refine lpPackingNumber_le_of_mapsTo id (mapsTo_id _) fun f hf g hg hfg => ?_
  refine lt_of_not_ge fun hle => (not_lt.2 ?_) hfg
  have hfgm := (h𝓕m f hf).sub (h𝓕m g hg)
  have hR := eLpNorm_one_envelopeDensityMeasure Q hF hF0 r hfgm
  rw [← hm_def] at hR
  simp only [id] at hle
  have hc : 0 ≤ (2 : ℝ) ^ (r - 1) * m := mul_nonneg (by positivity) hm.le
  have key : ∫⁻ x, ‖(f - g) x‖ₑ ^ r ∂Q ≤
      ENNReal.ofReal ((2 * ε * S ^ (1 / r)) ^ r) := by
    calc ∫⁻ x, ‖(f - g) x‖ₑ ^ r ∂Q
        ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (r - 1) * m) *
            ENNReal.ofReal (F x ^ (r - 1) / m * |(f - g) x|) ∂Q := by
          refine lintegral_mono fun x => ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le,
            ← ENNReal.ofReal_mul hc]
          refine ENNReal.ofReal_le_ofReal ?_
          have hfx := abs_le.1 (h𝓕F f hf x)
          have hgx := abs_le.1 (h𝓕F g hg x)
          have ha : |(f - g) x| ≤ 2 * F x := by
            rw [Pi.sub_apply, abs_le]; constructor <;> linarith
          calc |(f - g) x| ^ r = |(f - g) x| * |(f - g) x| ^ (r - 1) :=
                rpow_eq_mul_rpow_sub_one (abs_nonneg _) hr
            _ ≤ |(f - g) x| * (2 * F x) ^ (r - 1) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)) (abs_nonneg _)
            _ = 2 ^ (r - 1) * m * (F x ^ (r - 1) / m * |(f - g) x|) := by
                rw [Real.mul_rpow (by norm_num) (hF0 x)]
                field_simp
      _ = ENNReal.ofReal (2 ^ (r - 1) * m) * eLpNorm (f - g) 1 (envelopeDensityMeasure Q F r) := by
          rw [hR, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ (r - 1) * m) * ENNReal.ofReal (ε ^ r * (S / m)) := by
          gcongr
      _ = ENNReal.ofReal (2 ^ (r - 1) * ε ^ r * S) := by
          rw [← ENNReal.ofReal_mul hc]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal ((2 * ε * S ^ (1 / r)) ^ r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hε.le,
            one_div, Real.rpow_inv_rpow hpos.le hr0.ne']
          have h2 : (2 : ℝ) ^ (r - 1) ≤ 2 ^ r :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
            hpos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
    hfgm.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
  calc (∫⁻ x, ‖(f - g) x‖ₑ ^ r ∂Q) ^ (1 / r)
      ≤ ENNReal.ofReal ((2 * ε * S ^ (1 / r)) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = ENNReal.ofReal (2 * ε * S ^ (1 / r)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
          Real.rpow_rpow_inv (by positivity) hr0.ne']

end EmpiricalProcess
