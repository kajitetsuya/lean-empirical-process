/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy
import EmpiricalProcess.Donsker.UniformEntropyDonsker
import EmpiricalProcess.Donsker.Permanence

/-!
# Glivenko–Cantelli classes from finite uniform entropy

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
the remark after the proof of Theorem 2.4.3 (p. 188): if `𝓕` has a measurable envelope `F` with
`P F < ∞`, the random entropy condition of Theorem 2.4.3 is implied by
`log N(ε ‖F‖_{ℙₙ,1}, 𝓕, L₁(ℙₙ)) = o_P(n)`, in particular by finite uniform entropy; and §2.10.4,
Theorem 2.10.22 with Example 2.10.25 (pp. 290–291), the entropy of products `𝓕 · 𝓖`.

## Main definitions

* `HasUniformPackingBound r 𝓕 F`: for every `ε > 0`, `sup_Q D(ε ‖F‖_{Q,r}, 𝓕, L_r(Q)) < ∞`,
  the supremum over the empirical measures `Q` with `‖F‖_{Q,r} > 0` (finite uniform entropy at
  every radius, in packing form).
* `IsSeparableFamily u`: a countable set of indices approximates every member of the family
  `{u a}` pointwise (pointwise separability, Example 2.3.4, p. 174).

## Main results

* `hasUniformPackingBound_of_uniformEntropyIntegral_ne_top`: a finite uniform entropy integral
  `J(δ, 𝓕 | F) < ∞` (the library's `uniformEntropyIntegral`, `δ > 0`) gives uniform `L₂`
  packing bounds.
* `HasUniformPackingBound.of_section`: uniform packing bounds pass from a class `𝓗` to a class
  `{f ∘ π}` whenever `𝓗` contains rescaled copies `c f` of the `f` along a section `σ`
  (used to pass from `𝓕 × 𝓖` to `𝓕` in Theorem 3.9.3).
* `hasRandomL1Entropy_of_hasUniformPackingBound`, `isGlivenkoCantelli_of_hasUniformPackingBound`:
  **a pointwise separable class with uniform `L_r` packing bounds and an envelope with
  `‖F‖_{P,r} < ∞`, `1 ≤ r < ∞`, is `P`-Glivenko–Cantelli** (for `r = 1`: `P F < ∞`);
  `isGlivenkoCantelli_of_uniformEntropyIntegral_ne_top` for the uniform entropy integral.
* `lpPackingNumber_image2_mul_le`: the product entropy bound
  `D(4ε ‖FG‖_{Q,2}, 𝓕 · 𝓖, L₂(Q)) ≤ D(ε ‖F‖_{R,2}, 𝓕, L₂(R)) D(ε ‖G‖_{S,2}, 𝓖, L₂(S))`,
  `R = 2G² · Q`, `S = 2F² · Q`, for every measure `Q`.
* Non-vacuity: an `example` deriving the classical Glivenko–Cantelli theorem (half-line
  indicators, an infinite class) from `isGlivenkoCantelli_of_hasUniformPackingBound` with
  `r = 1`; `isSeparableFamily_indicator_Iic`.

## Deviations from the book

* **Uniform entropy.** The suprema run over empirical measures `ℙₙ` (the library's convention,
  see `uniformEntropyIntegral`), a subfamily of the book's finitely discrete measures; the
  suprema of standardized packing numbers over the two families coincide
  (`iSup_lpPackingNumber_isFinitelyDiscrete_eq` in
  `EmpiricalProcess.Donsker.UniformEntropyDiscrete`), so the hypotheses are the book's in
  packing form. Packing numbers replace covering numbers
  (`N(ε) ≤ D(ε) ≤ N(ε/2)`, p. 147).
* **The remark on p. 188.** The book states the implication for `r = 1` with `o_P(n)` entropy
  and `P F < ∞`, using `ℙₙ F = O(1)` almost surely. Here the entropy is bounded uniformly in the
  sample, any `1 ≤ r < ∞` is allowed with `‖F‖_{P,r} < ∞`, and `‖F‖_{ℙₙ,r} = O_P(1)` is
  obtained from Markov's inequality for `ℙₙ|F|^r`. The class is pointwise separable (Example
  2.3.4) in place of `P`-measurable, and the envelope is measurable.
* **Products.** The product bound is stated for packing numbers and any measure `Q`; the book
  states the corresponding uniform entropy permanence (Example 2.10.25) for a supremum over all
  finitely discrete `Q`. The weighted measures `R`, `S` are finitely discrete but not empirical
  measures when `Q` is; the approximation of the weights by rationals, which shows that uniform
  entropy over finitely discrete measures equals uniform entropy over empirical measures, is in
  `EmpiricalProcess.Donsker.UniformEntropyDiscrete`, and the Donsker conclusion of Example
  2.10.25 in `EmpiricalProcess.Donsker.UniformEntropyPermanence`. Theorem 3.9.3 obtains the
  Glivenko–Cantelli property of products through Theorem 2.10.5 instead
  (`isGlivenkoCantelli_range_mul` in `EmpiricalProcess.Statistics.IndependenceBootstrapEntropy`).
* **Book error in Example 2.10.25** (p. 291). The book takes `L = (G, F)` with orders
  `α = (1, 1)`, which does not satisfy (2.10.21): with `F = G = 1`, `f = g = 1` and
  `f' = g' = 1 − a`, the left side is `(2a − a²)² ≈ 4a²` and the right side is `2a²`
  (`not_holderLipschitz_mul_crossed_constants`, at `a = 1/2`). The correct choice is
  `L = (√2 G, √2 F)` (`enorm_mul_sub_mul_rpow_two_le`), used here; the conclusion of the
  example is unaffected.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Finite uniform entropy at every radius**, in packing form: for every `ε > 0` the packing
numbers `D(ε ‖F‖_{ℙₙ,r}, 𝓕, L_r(ℙₙ))` are bounded uniformly over all empirical measures `ℙₙ`
(of samples of every size) with `‖F‖_{ℙₙ,r} > 0`. -/
def HasUniformPackingBound (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ (n : ℕ) (y : Fin n → 𝒳), eLpNorm F r (empiricalMeasure y) ≠ 0 →
    lpPackingNumber r (empiricalMeasure y) (ENNReal.ofReal ε * eLpNorm F r (empiricalMeasure y))
      𝓕 ≤ K

theorem HasUniformPackingBound.mono {r : ℝ≥0∞} {𝓕 𝓖 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (h : HasUniformPackingBound r 𝓕 F) (h𝓖 : 𝓖 ⊆ 𝓕) : HasUniformPackingBound r 𝓖 F := by
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  exact ⟨K, fun n y hy => (lpPackingNumber_mono h𝓖).trans (hK n y hy)⟩

/-- The empirical measure of a transformed sample is the image of the empirical measure. -/
theorem empiricalMeasure_comp_eq_map {𝒴 : Type*} [MeasurableSpace 𝒴] {g : 𝒳 → 𝒴}
    (hg : Measurable g) {n : ℕ} (v : Fin n → 𝒳) :
    empiricalMeasure (g ∘ v) = (empiricalMeasure v).map g := by
  rw [empiricalMeasure, empiricalMeasure, ← Measure.mapₗ_apply_of_measurable hg, map_smul,
    map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hg, Measure.map_dirac' hg, Function.comp_apply]

/-- A class whose envelope has `L_r(Q)`-norm `0` has packing number at most `1` at every radius. -/
theorem lpPackingNumber_le_one_of_envelope_eLpNorm_eq_zero {r : ℝ≥0∞} (hr : 1 ≤ r)
    {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF0 : eLpNorm F r Q = 0) (ε : ℝ≥0∞) :
    lpPackingNumber r Q ε 𝓕 ≤ 1 := by
  have h0 : ∀ f ∈ 𝓕, eLpNorm f r Q = 0 := fun f hf => le_antisymm
    ((eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact hF f hf z).trans hF0.le) bot_le
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  refine encard_le_one_iff.2 fun f g hf hg => by_contra fun hne => ?_
  have h := hsep hf hg hne
  have hle : eLpNorm (f - g) r Q ≤ 0 := by
    calc eLpNorm (f - g) r Q ≤ eLpNorm f r Q + eLpNorm g r Q :=
          eLpNorm_sub_le hr
      _ = 0 := by rw [h0 f (hS hf), h0 g (hS hg), add_zero]
  exact absurd (h.trans_le hle) (not_lt.2 bot_le)

/-- **Transfer of uniform packing bounds along a scaled section.** Let `π : Z → α` and
`σ : α → β` be measurable, `𝓕` a class on `α` with envelope `F` and `𝓗` a class on `β` with
envelope `E`, and suppose that for constants `c ≠ 0`, `C > 0` every `f ∈ 𝓕` has some `h ∈ 𝓗` with
`h ∘ σ = c f`, and `E ∘ σ = C F`. Then uniform packing bounds for `(𝓗, E)` give uniform packing
bounds for `({f ∘ π : f ∈ 𝓕}, F ∘ π)`: every empirical measure `ℙₙ` on `Z` is carried by
`σ ∘ π` to an empirical measure on `β`, on which distances and envelope norms are multiplied by
`|c|` and `C`. -/
theorem HasUniformPackingBound.of_section {Z α β : Type*} [MeasurableSpace Z] [MeasurableSpace α]
    [MeasurableSpace β] {r : ℝ≥0∞} {𝓕 : Set (α → ℝ)} {F : α → ℝ} {𝓗 : Set (β → ℝ)}
    {E : β → ℝ} {π : Z → α} {σ : α → β} (hπ : Measurable π) (hσ : Measurable σ)
    (h𝓗m : ∀ h ∈ 𝓗, Measurable h) (hEm : Measurable E) {c C : ℝ} (hc : c ≠ 0) (hC : 0 < C)
    (hmem : ∀ f ∈ 𝓕, ∃ h ∈ 𝓗, ∀ x, h (σ x) = c * f x) (hE : ∀ x, E (σ x) = C * F x)
    (hent : HasUniformPackingBound r 𝓗 E) :
    HasUniformPackingBound r ((fun f => f ∘ π) '' 𝓕) (F ∘ π) := by
  classical
  intro ε hε
  obtain ⟨K, hK⟩ := hent (ε * |c| / C) (by positivity)
  refine ⟨K, fun n w hw => ?_⟩
  have hsp : Measurable (σ ∘ π) := hσ.comp hπ
  set v : Fin n → β := (σ ∘ π) ∘ w with hv
  have hmap : ∀ φ : β → ℝ, Measurable φ →
      eLpNorm φ r (empiricalMeasure v) = eLpNorm (φ ∘ (σ ∘ π)) r (empiricalMeasure w) := by
    intro φ hφ
    rw [hv, empiricalMeasure_comp_eq_map hsp, eLpNorm_map_measure hφ.aestronglyMeasurable
      hsp.aemeasurable]
  have hEv : eLpNorm E r (empiricalMeasure v) =
      ENNReal.ofReal C * eLpNorm (F ∘ π) r (empiricalMeasure w) := by
    rw [hmap E hEm]
    have : E ∘ (σ ∘ π) = C • (F ∘ π) := funext fun z => by
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hE]
    rw [this, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hC]
  have hv0 : eLpNorm E r (empiricalMeasure v) ≠ 0 := by
    rw [hEv]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 hC).ne' hw
  refine le_trans ?_ (hK n v hv0)
  -- the map `f ∘ π ↦ h_f`
  have hsel : ∀ k ∈ (fun f => f ∘ π) '' 𝓕, ∃ h ∈ 𝓗, ∀ z, h (σ (π z)) = c * k z := by
    rintro k ⟨f, hf, rfl⟩
    obtain ⟨h, hh, hhf⟩ := hmem f hf
    exact ⟨h, hh, fun z => hhf (π z)⟩
  let Φ : (Z → ℝ) → (β → ℝ) := fun k =>
    if hk : k ∈ (fun f => f ∘ π) '' 𝓕 then (hsel k hk).choose else 0
  have hΦ : ∀ k ∈ (fun f => f ∘ π) '' 𝓕, Φ k ∈ 𝓗 ∧ ∀ z, Φ k (σ (π z)) = c * k z := by
    intro k hk
    simp only [Φ, hk, ↓reduceDIte]
    exact (hsel k hk).choose_spec
  refine lpPackingNumber_le_of_mapsTo Φ (fun k hk => (hΦ k hk).1) fun k hk k' hk' hlt => ?_
  have hdiff : (Φ k - Φ k') ∘ (σ ∘ π) = c • (k - k') := funext fun z => by
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (hΦ k hk).2,
      (hΦ k' hk').2]
    ring
  rw [hmap _ ((h𝓗m _ (hΦ k hk).1).sub (h𝓗m _ (hΦ k' hk').1)), hdiff, eLpNorm_const_smul,
    Real.eNorm_eq_ofReal_abs, hEv]
  have hc0 : 0 < |c| := abs_pos.2 hc
  calc ENNReal.ofReal (ε * |c| / C) * (ENNReal.ofReal C * eLpNorm (F ∘ π) r (empiricalMeasure w))
      = ENNReal.ofReal |c| * (ENNReal.ofReal ε * eLpNorm (F ∘ π) r (empiricalMeasure w)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hC.ne',
          ENNReal.ofReal_mul hε.le, mul_comm (ENNReal.ofReal ε), mul_assoc]
    _ < ENNReal.ofReal |c| * eLpNorm (k - k') r (empiricalMeasure w) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top hlt

/-- **Finite uniform entropy integral gives uniform packing bounds**: if
`J(δ, 𝓕 | F) < ∞` for some `δ > 0` (the library's `uniformEntropyIntegral`), then for every
`ε > 0` the packing numbers `D(ε ‖F‖_{ℙₙ,2}, 𝓕, L₂(ℙₙ))` are bounded uniformly in the
empirical measure: the integrand of `J` is nonincreasing, so `u ψ₂⁻¹(D(u ‖F‖ₙ)) ≤ J(δ)` for
`u ≤ δ`. -/
theorem hasUniformPackingBound_of_uniformEntropyIntegral_ne_top {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hFm : Measurable F) {δ : ℝ} (hδ : 0 < δ)
    (hJ : uniformEntropyIntegral 𝓕 F δ ≠ ⊤) : HasUniformPackingBound 2 𝓕 F := by
  intro ε hε
  set u := min ε δ with hu
  have hu0 : 0 < u := lt_min hε hδ
  set B : ℝ≥0∞ := uniformEntropyIntegral 𝓕 F δ / ENNReal.ofReal u with hB
  have hBt : B ≠ ⊤ := ENNReal.div_ne_top hJ (ENNReal.ofReal_pos.2 hu0).ne'
  set b := B.toReal with hb
  refine ⟨⌈Real.exp (b ^ 2)⌉₊, fun n y hy => ?_⟩
  set Q := empiricalMeasure y
  have hFt : eLpNorm F 2 Q ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hrad : ∀ v : ℝ, 0 ≤ v →
      ((v * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) = ENNReal.ofReal v * eLpNorm F 2 Q := by
    intro v hv
    change ENNReal.ofReal _ = _
    rw [ENNReal.ofReal_mul hv, ENNReal.ofReal_toReal hFt]
  set D := lpPackingNumber 2 Q (ENNReal.ofReal u * eLpNorm F 2 Q) 𝓕 with hD
  -- `u ψ₂⁻¹(D(u ‖F‖ₙ)) ≤ J(δ)`
  have hkey : ENNReal.ofReal u * youngInv (psiExp 2) D ≤ uniformEntropyIntegral 𝓕 F δ := by
    calc ENNReal.ofReal u * youngInv (psiExp 2) D
        = ∫⁻ _ in Ioc (0 : ℝ) u, youngInv (psiExp 2) D := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ v in Ioc (0 : ℝ) u, youngInv (psiExp 2) (lpPackingNumber 2 Q
            ((v * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕) := by
          refine setLIntegral_mono' measurableSet_Ioc fun v hv => ?_
          have := antitone_sampleEntropyIntegrand 𝓕 F y hv.2
          simp only at this
          rw [hD, ← hrad u hu0.le]
          exact this
      _ ≤ sampleEntropyIntegral 𝓕 F y δ := lintegral_mono_set (Ioc_subset_Ioc_right
          (min_le_right _ _))
      _ ≤ uniformEntropyIntegral 𝓕 F δ := sampleEntropyIntegral_le_uniform 𝓕 F y hy δ
  have hinvB : youngInv (psiExp 2) D ≤ B := by
    rw [hB, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hu0).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hkey
  have hDK : D ≤ ⌈Real.exp (b ^ 2)⌉₊ := by
    by_contra hlt
    push Not at hlt
    set K := ⌈Real.exp (b ^ 2)⌉₊
    have hK1 : ((K + 1 : ℕ) : ℕ∞) ≤ D := Order.add_one_le_of_lt hlt
    have hmono : youngInv (psiExp 2) ((K + 1 : ℕ) : ℝ≥0∞) ≤ youngInv (psiExp 2) D :=
      youngInv_mono _ (by exact_mod_cast hK1)
    rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top _)] at hmono
    have h1 := (hmono.trans hinvB)
    rw [← ENNReal.ofReal_toReal hBt, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    have hKe : Real.exp (b ^ 2) ≤ K := Nat.le_ceil _
    have hm : (((K + 1 : ℕ) : ℝ≥0∞)).toReal = (K : ℝ) + 1 := by
      rw [ENNReal.toReal_natCast]; push_cast; ring
    rw [hm] at h1
    have hlog : b ^ 2 < Real.log (1 + ((K : ℝ) + 1)) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      linarith
    have : b < Real.log (1 + ((K : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.lt_sqrt_of_sq_lt hlog
    linarith
  refine le_trans (lpPackingNumber_anti ?_) hDK
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _

/-- On a probability measure, `L₁` packing numbers are at most `L_r` packing numbers, `r ≥ 1`. -/
theorem lpPackingNumber_one_le_of_one_le {r : ℝ≥0∞} (hr1 : 1 ≤ r) {Q : Measure 𝒳}
    [IsProbabilityMeasure Q] {𝓕 : Set (𝒳 → ℝ)} (ε : ℝ≥0∞) :
    lpPackingNumber 1 Q ε 𝓕 ≤ lpPackingNumber r Q ε 𝓕 :=
  lpPackingNumber_le_of_mapsTo id (fun _ hf => hf) fun _ _ _ _ h =>
    h.trans_le (eLpNorm_le_eLpNorm_of_exponent_le hr1)

/-- `‖F‖^r_{ℙₙ,r} = n⁻¹ ∑ᵢ |F(yᵢ)|^r` for `0 < r < ∞`. -/
theorem eLpNorm_empiricalMeasure_rpow_eq {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) {F : 𝒳 → ℝ}
    (hF : Measurable F) {n : ℕ} (y : Fin n → 𝒳) :
    eLpNorm F r (empiricalMeasure y) ^ r.toReal =
      (n : ℝ≥0∞)⁻¹ * ∑ i, ‖F (y i)‖ₑ ^ r.toReal := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr hF.aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hr0 hr).ne', ENNReal.rpow_one,
    lintegral_empiricalMeasure y (hF.eNorm.pow_const _)]

/-- `E ‖F‖^r_{ℙₙ,r} = ‖F‖^r_{P,r}` under `Pⁿ`, for `n > 0` and `0 < r < ∞`. -/
theorem lintegral_eLpNorm_empiricalMeasure_rpow (P : Measure 𝒳) [IsProbabilityMeasure P]
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) {F : 𝒳 → ℝ} (hF : Measurable F) {n : ℕ}
    (hn : 0 < n) :
    ∫⁻ y, eLpNorm F r (empiricalMeasure y) ^ r.toReal ∂(Measure.pi fun _ : Fin n => P) =
      eLpNorm F r P ^ r.toReal := by
  have hq : Measurable fun z => ‖F z‖ₑ ^ r.toReal := hF.eNorm.pow_const _
  simp_rw [eLpNorm_empiricalMeasure_rpow_eq hr0 hr hF]
  have hqi : ∀ i : Fin n, Measurable fun y : Fin n → 𝒳 => ‖F (y i)‖ₑ ^ r.toReal := fun i =>
    hq.comp (measurable_pi_apply i)
  have hsum : Measurable fun y : Fin n → 𝒳 => ∑ i, ‖F (y i)‖ₑ ^ r.toReal :=
    Finset.measurable_sum _ fun i _ => hqi i
  rw [lintegral_const_mul _ hsum, lintegral_finsetSum _ fun i _ => hqi i]
  have hi : ∀ i : Fin n, ∫⁻ y, ‖F (y i)‖ₑ ^ r.toReal ∂(Measure.pi fun _ : Fin n => P) =
      ∫⁻ z, ‖F z‖ₑ ^ r.toReal ∂P := fun i =>
    (measurePreserving_eval (fun _ : Fin n => P) i).lintegral_comp hq
  simp_rw [hi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n), one_mul,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr hF.aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hr0 hr).ne', ENNReal.rpow_one]

/-- **The random `L₁` entropy condition from uniform packing bounds.** If `𝓕` has a measurable
envelope `F` with `‖F‖_{P,r} < ∞` for some `1 ≤ r < ∞` and uniform `L_r` packing bounds
(`HasUniformPackingBound r 𝓕 F`), then `log D(ε, 𝓕, L₁(ℙₙ)) = o_P(n)` for every `ε > 0`. On
`{‖F‖_{ℙₙ,r} ≤ L}` the packing number is at most `sup_Q D((ε/L) ‖F‖_{Q,r}, 𝓕, L_r(Q))`, and
`Pⁿ(‖F‖_{ℙₙ,r} ≥ L) ≤ ‖F‖^r_{P,r} / L^r` by Markov's inequality. -/
theorem hasRandomL1Entropy_of_hasUniformPackingBound (P : Measure 𝒳) [IsProbabilityMeasure P]
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r ≠ ⊤) {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFr : eLpNorm F r P ≠ ⊤) (hK : HasUniformPackingBound r 𝓕 F) : HasRandomL1Entropy P 𝓕 := by
  intro ε hε δ hδ
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  set p := r.toReal with hpdef
  have hp : 0 < p := ENNReal.toReal_pos hr0 hr
  set A := eLpNorm F r P ^ p with hAdef
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hFr
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact Eventually.of_forall fun _ => le_top
  -- the level `L` with `A / L^p ≤ η`
  set a := (A / η).toReal with hadef
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  set L : ℝ := a ^ p⁻¹ + 1 with hLdef
  have hL : 0 < L := by positivity
  have hLp : A / ENNReal.ofReal L ^ p ≤ η := by
    have h1 : A / η ≤ ENNReal.ofReal L ^ p := by
      calc A / η = ENNReal.ofReal a := (ENNReal.ofReal_toReal
            (ENNReal.div_ne_top hA hη.ne')).symm
        _ = ENNReal.ofReal (a ^ p⁻¹) ^ p := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
              Real.rpow_inv_rpow ha hp.ne']
        _ ≤ ENNReal.ofReal L ^ p := ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal (by linarith)) hp.le
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm]
    exact (ENNReal.div_le_iff hη.ne' hηt).1 h1
  obtain ⟨K, hK⟩ := hK (ε / L) (div_pos hε hL)
  have hev : ∀ᶠ n : ℕ in atTop, ((max K 1 : ℕ) : ℝ) ≤ Real.exp (δ * n) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (((max K 1 : ℕ) : ℝ) / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((max K 1 : ℕ) : ℝ) ≤ δ * n := by
      rw [div_le_iff₀ hδ] at hN
      nlinarith
    linarith [Real.add_one_le_exp (δ * n)]
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  set μ := Measure.pi fun _ : Fin n => P
  have hLp0 : ENNReal.ofReal L ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hL) ENNReal.ofReal_ne_top).ne'
  have hLpt : ENNReal.ofReal L ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hmeas : Measurable fun y : Fin n → 𝒳 => eLpNorm F r (empiricalMeasure y) ^ p := by
    simp_rw [hpdef, eLpNorm_empiricalMeasure_rpow_eq hr0 hr hFm]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (hFm.eNorm.pow_const _).comp (measurable_pi_apply i))
  calc μ {x | ENNReal.ofReal (Real.exp (δ * n)) <
        (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓕 : ℝ≥0∞)}
      ≤ μ {x | ENNReal.ofReal L ^ p ≤ eLpNorm F r (empiricalMeasure x) ^ p} := by
        refine measure_mono fun x hx => ?_
        simp only [mem_ofPred_eq] at hx ⊢
        by_contra hlt
        push Not at hlt
        have hlt' : eLpNorm F r (empiricalMeasure x) < ENNReal.ofReal L :=
          (ENNReal.rpow_lt_rpow_iff hp).1 hlt
        have := isProbabilityMeasure_empiricalMeasure x hn0
        have hD : lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓕 ≤
            ((max K 1 : ℕ) : ℕ∞) := by
          refine (lpPackingNumber_one_le_of_one_le hr1 _).trans ?_
          rcases eq_or_ne (eLpNorm F r (empiricalMeasure x)) 0 with h0 | h0
          · exact (lpPackingNumber_le_one_of_envelope_eLpNorm_eq_zero hr1 h𝓕m hF h0 _).trans
              (by exact_mod_cast le_max_right K 1)
          · refine le_trans (lpPackingNumber_anti ?_) ((hK n x h0).trans
              (by exact_mod_cast le_max_left K 1))
            calc ENNReal.ofReal (ε / L) * eLpNorm F r (empiricalMeasure x)
                ≤ ENNReal.ofReal (ε / L) * ENNReal.ofReal L := by gcongr
              _ = ENNReal.ofReal ε := by
                  rw [← ENNReal.ofReal_mul (div_pos hε hL).le, div_mul_cancel₀ _ hL.ne']
        have h2 : ((lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓕 : ℕ∞) : ℝ≥0∞) ≤
            ENNReal.ofReal (Real.exp (δ * n)) := by
          calc ((lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓕 : ℕ∞) : ℝ≥0∞)
              ≤ (((max K 1 : ℕ) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 hD
            _ = ENNReal.ofReal ((max K 1 : ℕ) : ℝ) := by
                rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
            _ ≤ ENNReal.ofReal (Real.exp (δ * n)) := ENNReal.ofReal_le_ofReal hn
        exact absurd hx (not_lt.2 h2)
    _ ≤ (∫⁻ x, eLpNorm F r (empiricalMeasure x) ^ p ∂μ) / ENNReal.ofReal L ^ p :=
        meas_ge_le_lintegral_div hmeas.aemeasurable hLp0 hLpt
    _ = A / ENNReal.ofReal L ^ p := by
        rw [lintegral_eLpNorm_empiricalMeasure_rpow P hr0 hr hFm hn0]
    _ ≤ η := hLp

/-- **Glivenko–Cantelli classes from finite uniform entropy** (van der Vaart and Wellner (2023),
§2.4, the remark after the proof of Theorem 2.4.3, p. 188, in a sample-uniform `L_r` form):
a pointwise separable class `𝓕` (a countable subclass `𝓖` of measurable functions approximates
every member pointwise) with a measurable envelope `F`, `‖F‖_{P,r} < ∞` for some `1 ≤ r < ∞`,
and `sup_Q D(ε ‖F‖_{Q,r}, 𝓕, L_r(Q)) < ∞` for every `ε > 0` (the supremum over empirical
measures `Q`, `HasUniformPackingBound`) is `P`-Glivenko–Cantelli. For `r = 1` the envelope
condition is `P F < ∞`. -/
theorem isGlivenkoCantelli_of_hasUniformPackingBound (P : Measure 𝒳) [IsProbabilityMeasure P]
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r ≠ ⊤) {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hFr : MemLp F r P)
    (hK : HasUniformPackingBound r 𝓕 F) : IsGlivenkoCantelli P 𝓕 := by
  have hFi : Integrable F P := hFr.integrable hr1
  have h𝓕m : ∀ f ∈ 𝓕, Measurable f := fun f hf =>
    (exists_approx_of_pointwise P h𝓖 h𝓖m happrox hFi hF f hf).1
  exact isGlivenkoCantelli_of_hasRandomL1Entropy_self P h𝓖 h𝓖c h𝓖m happrox hFm hFi hF
    (hasRandomL1Entropy_of_hasUniformPackingBound P hr1 hr h𝓕m hFm hF hFr.eLpNorm_ne_top hK)

/-- **Glivenko–Cantelli classes from a finite uniform entropy integral**: a pointwise separable
class with a measurable envelope `F`, `P F² < ∞`, and `J(δ, 𝓕 | F) < ∞` for some `δ > 0` (the
library's `uniformEntropyIntegral`) is `P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_of_uniformEntropyIntegral_ne_top (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    {δ : ℝ} (hδ : 0 < δ) (hJ : uniformEntropyIntegral 𝓕 F δ ≠ ⊤) : IsGlivenkoCantelli P 𝓕 :=
  isGlivenkoCantelli_of_hasUniformPackingBound P one_le_two ENNReal.ofNat_ne_top h𝓖 h𝓖c h𝓖m
    happrox hFm hF hF2 (hasUniformPackingBound_of_uniformEntropyIntegral_ne_top hFm hδ hJ)

/-! ### Products -/

private lemma product_radius_eq (Q : Measure 𝒳) {F G : 𝒳 → ℝ} (hFm : Measurable F)
    (hGm : Measurable G) (ε : ℝ≥0∞) :
    let L : Fin 2 → 𝒳 → ℝ≥0∞ :=
      ![fun x => ENNReal.ofReal (2 * G x ^ 2), fun x => ENNReal.ofReal (2 * F x ^ 2)]
    let E : Fin 2 → 𝒳 → ℝ := ![F, G]
    2 * (ε * (∫⁻ x, ∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) =
      4 * ε * eLpNorm (fun x => F x * G x) 2 Q := by
  intro L E
  have hsum : ∀ x, ∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ) = 4 * ‖F x * G x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [Fin.sum_univ_two]
    simp only [L, E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      enorm_rpow_two_eq_ofReal_sq]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hrad : 2 * (ε * (∫⁻ x, ∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) =
      4 * ε * eLpNorm (fun x => F x * G x) 2 Q := by
    have hFG : Measurable fun x => F x * G x := hFm.mul hGm
    have hq : Measurable fun x => ‖F x * G x‖ₑ ^ (2 : ℝ) := hFG.eNorm.pow_const _
    simp_rw [hsum]
    rw [lintegral_const_mul _ hq,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hFG.aestronglyMeasurable]
    have h4 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
      norm_num
    rw [h4, ENNReal.toReal_ofNat]
    ring
  exact hrad

private lemma packing_product_comp (Q : Measure 𝒳) (𝓒 : Fin 2 → Set (𝒳 → ℝ))
    (L : Fin 2 → 𝒳 → ℝ≥0∞) (E : Fin 2 → 𝒳 → ℝ)
    (h𝓒m : ∀ i, ∀ f ∈ 𝓒 i, Measurable f) (hL : ∀ i, Measurable (L i))
    (hE : ∀ i, Measurable (E i)) (ε : ℝ≥0∞)
    (hLip : ∀ f g : Fin 2 → 𝒳 → ℝ, (∀ i, f i ∈ 𝓒 i) → (∀ i, g i ∈ 𝓒 i) → ∀ x,
      ‖f 0 x * f 1 x - g 0 x * g 1 x‖ₑ ^ (2 : ℝ) ≤
        ∑ i, L i x * ‖f i x - g i x‖ₑ ^ (2 : ℝ)) :
    lpPackingNumber 2 Q (2 * (ε * (∫⁻ x, ∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)))
        (compClass (fun v : Fin 2 → ℝ => v 0 * v 1) 𝓒) ≤
      lpPackingNumber 2 (Q.withDensity (L 0))
          (ε * eLpNorm (E 0) 2 (Q.withDensity (L 0))) (𝓒 0) *
        lpPackingNumber 2 (Q.withDensity (L 1))
          (ε * eLpNorm (E 1) 2 (Q.withDensity (L 1))) (𝓒 1) := by
  have hm : ∀ h ∈ compClass (fun v : Fin 2 → ℝ => v 0 * v 1) 𝓒, AEStronglyMeasurable h Q := by
    rintro _ ⟨w, hw, rfl⟩
    exact ((h𝓒m 0 _ (hw 0 (mem_univ _))).mul (h𝓒m 1 _ (hw 1 (mem_univ _)))).aestronglyMeasurable
  have key := lpPackingNumber_compClass_le_envelope Q h𝓒m (φ := fun v : Fin 2 → ℝ => v 0 * v 1) hL (p := fun _ => 2)
    (fun _ => two_pos) hLip hm hE ε
  simp only [Fin.prod_univ_two, ENNReal.ofReal_ofNat, div_self (two_ne_zero' ℝ),
    ENNReal.rpow_one] at key
  exact key

/-- **Packing numbers of pointwise products** (the entropy bound of Theorem 2.10.22 for
`φ(f, g) = fg` as in Example 2.10.25, §2.10.4, pp. 290–291). For classes `𝓕`, `𝓖`
of measurable functions with measurable envelopes `F`, `G` and any measure `Q`,
`D(4ε ‖FG‖_{Q,2}, 𝓕 · 𝓖, L₂(Q)) ≤ D(ε ‖F‖_{R,2}, 𝓕, L₂(R)) · D(ε ‖G‖_{S,2}, 𝓖, L₂(S))` with
`R = 2G² · Q` and `S = 2F² · Q`, where `𝓕 · 𝓖 = {fg : f ∈ 𝓕, g ∈ 𝓖}` has envelope `FG`. For a
finitely discrete `Q` the measures `R` and `S` are finitely discrete, so finite uniform entropy
of `𝓕` and `𝓖` over finitely discrete measures passes to `𝓕 · 𝓖`; the measures `R`, `S` are
not empirical measures when `Q` is; the bound transfers to the library's suprema over
empirical measures through their equality with the suprema over finitely discrete measures
(`EmpiricalProcess.Donsker.UniformEntropyDiscrete`). The weights are `2G²`
and `2F²`, i.e. `L = (√2 G, √2 F)` in (2.10.21); the book's `L = (G, F)` is too small
(`not_holderLipschitz_mul_crossed_constants`). -/
theorem lpPackingNumber_image2_mul_le (Q : Measure 𝒳) {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) {F G : 𝒳 → ℝ}
    (hFm : Measurable F) (hGm : Measurable G) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hG : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x) (ε : ℝ≥0∞) :
    lpPackingNumber 2 Q (4 * ε * eLpNorm (fun x => F x * G x) 2 Q) (image2 (· * ·) 𝓕 𝓖) ≤
      lpPackingNumber 2 (Q.withDensity fun x => ENNReal.ofReal (2 * G x ^ 2))
          (ε * eLpNorm F 2 (Q.withDensity fun x => ENNReal.ofReal (2 * G x ^ 2))) 𝓕 *
        lpPackingNumber 2 (Q.withDensity fun x => ENNReal.ofReal (2 * F x ^ 2))
          (ε * eLpNorm G 2 (Q.withDensity fun x => ENNReal.ofReal (2 * F x ^ 2))) 𝓖 := by
  set L : Fin 2 → 𝒳 → ℝ≥0∞ :=
    ![fun x => ENNReal.ofReal (2 * G x ^ 2), fun x => ENNReal.ofReal (2 * F x ^ 2)] with hLdef
  set 𝓒 : Fin 2 → Set (𝒳 → ℝ) := ![𝓕, 𝓖] with h𝓒def
  set E : Fin 2 → 𝒳 → ℝ := ![F, G] with hEdef
  have h𝓒m : ∀ i, ∀ f ∈ 𝓒 i, Measurable f := by
    intro i; fin_cases i
    · exact h𝓕m
    · exact h𝓖m
  have hL : ∀ i, Measurable (L i) := by
    intro i; fin_cases i
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul (hGm.pow_const 2))
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul (hFm.pow_const 2))
  have hE : ∀ i, Measurable (E i) := by
    intro i; fin_cases i
    · exact hFm
    · exact hGm
  have hLip : ∀ f g : Fin 2 → 𝒳 → ℝ, (∀ i, f i ∈ 𝓒 i) → (∀ i, g i ∈ 𝓒 i) → ∀ x,
      ‖(fun v : Fin 2 → ℝ => v 0 * v 1) (fun i => f i x) -
          (fun v : Fin 2 → ℝ => v 0 * v 1) (fun i => g i x)‖ₑ ^ (2 : ℝ) ≤
        ∑ i, L i x * ‖f i x - g i x‖ₑ ^ ((fun _ : Fin 2 => (2 : ℝ)) i) := by
    intro f g hf hg x
    rw [Fin.sum_univ_two]
    exact enorm_mul_sub_mul_rpow_two_le (hF _ (hg 0) x) (hG _ (hf 1) x)
  -- the radius
  have hrad : 2 * (ε * (∫⁻ x, ∑ i, L i x * ‖E i x‖ₑ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) =
      4 * ε * eLpNorm (fun x => F x * G x) 2 Q := product_radius_eq Q hFm hGm ε
  have hsub : image2 (· * ·) 𝓕 𝓖 ⊆ compClass (fun v : Fin 2 → ℝ => v 0 * v 1) 𝓒 := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    refine ⟨![f, g], fun i _ => ?_, ?_⟩
    · fin_cases i
      · exact hf
      · exact hg
    · funext x
      simp
  refine (lpPackingNumber_mono hsub).trans ?_
  rw [← hrad]
  exact packing_product_comp Q 𝓒 L E h𝓒m hL hE ε hLip

/-- **The constants of Example 2.10.25 (p. 291) fail (2.10.21).** For `φ(u, v) = uv` with
`F = G = 1`, `L = (G, F)` and orders `(1, 1)`, the condition
`|φ(f, g) − φ(f', g')|² ≤ G² |f − f'|² + F² |g − g'|²` fails at `f = g = 1`,
`f' = g' = 1/2`: the left side is `9/16`, the right side `1/2`. -/
theorem not_holderLipschitz_mul_crossed_constants :
    ¬ ((1 : ℝ) * 1 - (1 / 2) * (1 / 2)) ^ 2 ≤
      (1 : ℝ) ^ 2 * (1 - 1 / 2) ^ 2 + (1 : ℝ) ^ 2 * (1 - 1 / 2) ^ 2 := by
  norm_num

/-! ### Separable indexed families -/

omit [MeasurableSpace 𝒳] in
/-- An indexed family `u : A → 𝒳 → ℝ` is **pointwise separable** if a countable set of indices
`A₀` approximates every member pointwise: for every `a` some sequence `aₖ ∈ A₀` has
`u aₖ x → u a x` for every `x` (the separability of a class of functions in the sense of
Example 2.3.4, p. 174, for the class `{u a : a ∈ A}`). -/
def IsSeparableFamily {A : Type*} (u : A → 𝒳 → ℝ) : Prop :=
  ∃ A₀ : Set A, A₀.Countable ∧ ∀ a, ∃ v : ℕ → A, (∀ k, v k ∈ A₀) ∧
    ∀ x, Tendsto (fun k => u (v k) x) atTop (𝓝 (u a x))

/-- A pointwise separable family of measurable functions, composed with a map `π`, has a
countable subclass of measurable functions approximating every member pointwise. -/
theorem IsSeparableFamily.exists_countable_comp {A Z : Type*} [MeasurableSpace Z]
    {u : A → 𝒳 → ℝ} (hu : IsSeparableFamily u) (hum : ∀ a, Measurable (u a)) {π : Z → 𝒳}
    (hπ : Measurable π) :
    ∃ 𝓖 : Set (Z → ℝ), 𝓖 ⊆ range (fun a z => u a (π z)) ∧ 𝓖.Countable ∧
      (∀ g ∈ 𝓖, Measurable g) ∧ ∀ f ∈ range (fun a z => u a (π z)), ∃ g : ℕ → Z → ℝ,
        (∀ m, g m ∈ 𝓖) ∧ ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)) := by
  obtain ⟨A₀, hA₀c, happ⟩ := hu
  refine ⟨(fun a z => u a (π z)) '' A₀, image_subset_range _ _, hA₀c.image _, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact (hum a).comp hπ
  · rintro _ ⟨a, rfl⟩
    obtain ⟨v, hvA, hv⟩ := happ a
    exact ⟨fun k z => u (v k) (π z), fun k => mem_image_of_mem _ (hvA k), fun z => hv (π z)⟩

omit [MeasurableSpace 𝒳] in
/-- Composition with a map preserves pointwise separability of a family. -/
theorem IsSeparableFamily.comp {A Z : Type*} {u : A → 𝒳 → ℝ} (hu : IsSeparableFamily u)
    (π : Z → 𝒳) : IsSeparableFamily fun a z => u a (π z) := by
  obtain ⟨A₀, hA₀c, happ⟩ := hu
  exact ⟨A₀, hA₀c, fun a => (happ a).imp fun v hv => ⟨hv.1, fun z => hv.2 (π z)⟩⟩

/-! ### Non-vacuity -/

/-- The half-line indicators `{1_{(−∞, t]} : t ∈ ℝ}` form a pointwise separable family: the
rational `t` suffice, by right limits. -/
theorem isSeparableFamily_indicator_Iic :
    IsSeparableFamily fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ) := by
  refine ⟨range ((↑) : ℚ → ℝ), countable_range _, fun t => ?_⟩
  have hq : ∀ m : ℕ, ∃ q : ℚ, t < q ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) := fun m =>
    exists_rat_btwn (lt_add_of_pos_right t (by positivity))
  choose q hq1 hq2 using hq
  refine ⟨fun m => q m, fun m => ⟨q m, rfl⟩, fun z => ?_⟩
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

/-- `|1_{(−∞, t]}| ≤ 1`. -/
theorem abs_indicator_Iic_one_le_one (t x : ℝ) : |(Iic t).indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ Iic t
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

/-- **Non-vacuity of `isGlivenkoCantelli_of_hasUniformPackingBound`** (with `r = 1`), on an
infinite class: the half-line indicators `{1_{(−∞, t]} : t ∈ ℝ}` with envelope `1` have uniform
`L₁` packing bounds (`lpPackingNumber_Iic_le`, from their VC dimension), so they are
`P`-Glivenko–Cantelli for every law `P` on `ℝ` (the classical Glivenko–Cantelli theorem). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsGlivenkoCantelli P (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) := by
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖m, happ⟩ := isSeparableFamily_indicator_Iic.exists_countable_comp
    (fun t => measurable_const.indicator measurableSet_Iic) (π := id) measurable_id
  refine isGlivenkoCantelli_of_hasUniformPackingBound P le_rfl ENNReal.one_ne_top h𝓖 h𝓖c h𝓖m
    happ (F := fun _ => 1) measurable_const
    (by rintro _ ⟨t, rfl⟩ z; exact abs_indicator_Iic_one_le_one t z) (memLp_const 1) ?_
  intro ε hε
  refine ⟨max ⌈2 * (4 * Real.exp 1) * (1 / min ε (1 / 2))⌉₊ 1, fun n x hx => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (by rw [empiricalMeasure_zero]; simp) hx
  have := isProbabilityMeasure_empiricalMeasure x hn
  have h1 : eLpNorm (fun _ : ℝ => (1 : ℝ)) 1 (empiricalMeasure x) = 1 := by
    rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp
  rw [h1, mul_one]
  exact lpPackingNumber_Iic_le hε x

/-- **Non-vacuity of `isGlivenkoCantelli_of_uniformEntropyIntegral_ne_top`**, on an infinite
class: the half-line indicators with envelope `1` form a VC-subgraph class, so their uniform
entropy integral is finite, and they are `P`-Glivenko–Cantelli for every law `P` on `ℝ`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsGlivenkoCantelli P (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) := by
  have hm : ∀ t : ℝ, Measurable ((Iic t).indicator (1 : ℝ → ℝ)) := fun t =>
    measurable_const.indicator measurableSet_Iic
  have hIic : IsVCClass (range (Iic : ℝ → Set ℝ)) :=
    isVCClass_of_isChain (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
      rcases le_total a b with h | h
      · exact Or.inl (Iic_subset_Iic.2 h)
      · exact Or.inr (Iic_subset_Iic.2 h))
  have hset : (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) =
      indicatorClass (range (Iic : ℝ → Set ℝ)) := by
    rw [indicatorClass, ← range_comp]; rfl
  have hJ : Tendsto (uniformEntropyIntegral (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ))
      (fun _ => (1 : ℝ))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_uniformEntropyIntegral_of_isVCClass (hset ▸ isVCSubgraph_indicatorClass hIic)
      (by rintro _ ⟨t, rfl⟩; exact hm t) measurable_const
      (by rintro _ ⟨t, rfl⟩ z; exact abs_indicator_Iic_one_le_one t z)
  obtain ⟨δ, hJδ, hδ⟩ :=
    ((hJ.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
  obtain ⟨𝓖, h𝓖, h𝓖c, h𝓖m, happ⟩ := isSeparableFamily_indicator_Iic.exists_countable_comp
    hm (π := id) measurable_id
  exact isGlivenkoCantelli_of_uniformEntropyIntegral_ne_top P h𝓖 h𝓖c h𝓖m happ
    measurable_const (by rintro _ ⟨t, rfl⟩ z; exact abs_indicator_Iic_one_le_one t z)
    (memLp_const 1) hδ (ne_top_of_lt hJδ)

end EmpiricalProcess
