/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.Stein

/-!
# Gaussian comparison of maxima in Strassen form and the Gaussian multiplier bootstrap for suprema

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.

Locators: [CCK16], Theorem 2.2, p. 3637; Remark 2.3 and Lemma 2.1, p. 3637; Theorem 3.2,
p. 3638; Lemma 4.2 and the proof of Theorem 2.2, (15), p. 3641; (19)–(20) and Steps 1–4,
pp. 3642–3643 (Step 3: the comparison of `Z^{e,ε}` and `Z̃^ε` given the data through
Theorem 3.2 with `Δ = max_{j,k} |Σ̂ⱼₖ − Σⱼₖ|`).

## Main results

Notation: `ℓ = max(1, log p)`, `C = gaussCompConst = 8 c₂ + 16 c₁` with the smoothing constants
`cₖ = bumpC k` of `SupremumCoupling.setSmooth`, `A^δ` the closed `δ`-enlargement (`cthickening`).

1. **Gaussian comparison of maxima, Strassen form** ([CCK16], Theorem 3.2):
   `measureReal_vmax_mulVec_add_mem_le` (explicit smoothing parameters `β, r`),
   `measureReal_vmax_mulVec_add_mem_le_rate`: for centered Gaussian vectors `X = Aξ`, `Y = Bη` in
   `ℝᵖ` with `max_{j,k} |Σˣⱼₖ − Σʸⱼₖ| ≤ Δ`, every shift `a`, `δ > 0` and **every** set
   `S ⊆ ℝ`, `P(maxⱼ (X + a)ⱼ ∈ S) ≤ P(maxⱼ (Y + a)ⱼ ∈ S^δ) + C ℓ Δ/δ²`; and
   `measureReal_vmax_mulVec_add_mem_le_sqrt`, the printed form with `max(C, 1) δ⁻¹ √(ℓ Δ)`.
2. **Suprema from net maxima** (`measureReal_shiftedSup_mem_le_of_shiftedNetMax`): an abstract
   form of the discretization (19)–(20) for arbitrary processes on arbitrary probability spaces.
3. **Gaussian multiplier bootstrap for suprema, given the data** ([CCK16], Theorem 2.2 in the
   form (15), with Step 3): for fixed data `y₁, …, yₙ`, the multiplier process
   `𝔾ₙᵉ f = n^{-1/2} ∑ᵢ eᵢ (f(yᵢ) − Pₙ f)` (`multiplierProc`) with i.i.d. `N(0, 1)` multipliers,
   a net `τ`, a process `G` whose net marginal is `N(0, BBᵀ)` and `Δ ≥ max |Σ̂ⱼₖ − (BBᵀ)ⱼₖ|`,
   `Σ̂ⱼₖ = Pₙ(f_{τj} f_{τk}) − Pₙ f_{τj} Pₙ f_{τk}`:
   `P_e(Zᵉ ∈ A) ≤ Q(Z̃ ∈ A^{2ε + r₁ + r₂ + δ}) + C ℓ Δ/δ² + ρ₁ + ρ₂`
   (`measureReal_multiplierSup_mem_le`) and the reverse inequality
   (`measureReal_gaussianSup_mem_le_multiplier`), where `Zᵉ = sup_t (c t + 𝔾ₙᵉ t)`,
   `Z̃ = sup_t (c t + G t)` and `ρ₁`, `ρ₂` bound the probabilities that the moduli exceed `r₁`,
   `r₂`.
4. **Kolmogorov distance** (`abs_measureReal_multiplierSup_sub_le`, the use of the coupling
   inequality described in [CCK16], Remark 2.3 and Lemma 2.1): if
   `Q(s < Z̃ ≤ s + d) ≤ η` for all `s`, `d = 2ε + r₁ + r₂ + δ`, then
   `sup_s |P_e(Zᵉ ≤ s) − Q(Z̃ ≤ s)| ≤ η + C ℓ Δ/δ² + ρ₁ + ρ₂`.
5. **Random data, bounded classes** (`measureReal_exists_covariance_error_gt_le`,
   `measureReal_multiplierSup_fails_le`): for `|f_t| ≤ b` and i.i.d. data, the data on which the
   inequality of item 3 fails with `Δ = u₁ + 2b u₂` have probability at most
   `2p² exp(−n u₁²/(2b⁴)) + 2p exp(−n u₂²/(2b²))` plus that of a large multiplier modulus.
6. **Non-vacuity**: `gaussPi_vmax_mem_le_smul` (item 1 with `A = I`, `B = s I`,
   `Δ = |1 − s²|`) and `multiplier_vmax_mem_le_example` (items 3 for the class of coordinate
   projections, any data and any `B`).

## Relation to [CCK16], Theorem 2.2

The printed theorem has three ingredients: (a) the comparison given the data (Step 3), item 3
here; (b) an event of probability `≥ 1 − γ − n⁻¹` on which `Δ` and the multiplier modulus are
small ((16)–(18) and Step 2, via Lemmas 6.1–6.2, Dudley's and the Borell–Sudakov–Tsirel'son
inequalities given the data); (c) the conditional Strassen theorem (Lemma 4.2, taken from
[CCK16]'s reference [20]), to turn (15) into a coupling. Items 3–4 are deterministic in the
data: they hold for every data set, with `Δ`, `ρ₁` the data-dependent quantities, so on any
event where these are small they give (15) and the Kolmogorov bound conditionally on the data,
without the conditional Strassen theorem. For (b), the covariance part is proved for uniformly
bounded classes by Hoeffding's inequality and a union bound
(`measureReal_exists_covariance_error_gt_le`, `measureReal_multiplierSup_fails_le`: the data on
which (15) fails have probability at most `2p² e^{−n u₁²/(2b⁴)} + 2p e^{−n u₂²/(2b²)}` plus the
probability that the multiplier modulus is large). The multiplier modulus given the data
((21), Step 2) is bounded in `EmpiricalProcess.SupremumCoupling.BootstrapModulus`. The coupling
(c) is in `EmpiricalProcess.SupremumCoupling.MultiplierCoupling` (bounded classes, through the
conditional Strassen theorem of `EmpiricalProcess.SupremumCoupling.ConditionalStrassen`);
envelopes in `L²` (moment form for `L^q`; by truncation at the envelope) are in
`EmpiricalProcess.SupremumCoupling.EnvelopeBootstrap`.

## Deviations (the library's own)

* **Rate of the comparison.** Item 1 gives `C ℓ Δ/δ²` where [CCK16], Theorem 3.2 prints
  `C₉ δ⁻¹ √(Δ log p)`. With `x = √(ℓΔ)/δ` the two are `C x²` and `C₉ x`; since probabilities are
  at most one: if `x ≤ 1` then `C x² ≤ max(C, 1) x`; if `x > 1` the printed bound exceeds one
  and is trivial. So item 1 implies the printed form
  (`measureReal_vmax_mulVec_add_mem_le_sqrt`, with `log p` replaced by `ℓ`) and is stronger
  in the nontrivial range. The proof is the smooth-max interpolation of
  `GaussianComparisonMax.abs_integral_comp_softMax_sub_le` with the smoothed indicator of an
  arbitrary set (`SupremumCoupling.setSmooth`).
* **Sets.** Every set `S ⊆ ℝ`, not only Borel sets (outer measure); `p ≥ 1` (through `ℓ`).
* **Conditioning.** The multiplier law given the data is computed as the law under
  `gaussPi (Fin n)` with the data fixed; identifying it with a conditional law uses the
  independence of multipliers and data and is done in
  `SupremumCoupling.map_prodMk_eq_compProd` (see also
  `GaussianComparisonMax.abs_multiplier_rect_sub_le_rate`).
* **Data.** The data need not be i.i.d. or random; `Σ` is any positive semidefinite `BBᵀ`.
  For i.i.d. data with law `P`, [CCK16] take `Σⱼₖ = P(f_{τj} f_{τk}) − P f_{τj} P f_{τk}`.

## Not formalized

Not in this file: [CCK16], Theorem 2.3 (empirical bootstrap); the multiplier-modulus part of the
high-probability event of Theorem 2.2 ((16)–(17), (21)) and unbounded envelopes; Lemma 4.2
(conditional Strassen, in `EmpiricalProcess.SupremumCoupling.ConditionalStrassen`); Lemma 2.2
(anti-concentration for non-centered Gaussian suprema), which supplies `η` in item 4. Theorem
2.3 given the data is in
`EmpiricalProcess.SupremumCoupling.EmpiricalBootstrap`; the multiplier modulus given the data
((21)) and Lemma 2.2 are in `EmpiricalProcess.SupremumCoupling.BootstrapModulus`, which also
combines them with item 4. The high-probability bounds (16)–(18) for the data are not
formalized in [CCK16]'s form: for bounded classes item 5 replaces them (and
`SupremumCoupling.measureReal_multiplierModulus_fails_le` reduces the modulus part to the
net-radius event (17)); for envelopes in `L^q` a truncation event replaces them in
`SupremumCoupling.measureReal_multiplierSup_fails_le_of_envelope`.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  GaussianComparisonMax SupremumGaussianApprox SupremumCoupling
open scoped ENNReal NNReal Matrix

/-! ### Gaussian comparison of maxima in Strassen form -/

section Comparison

variable {p : ℕ} [NeZero p] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁]
  [DecidableEq κ₂]

/-- **Gaussian comparison of maxima, Strassen form, explicit smoothing** (the library's form of
[CCK16], Theorem 3.2, p. 3638). For centered Gaussian vectors `X = Aξ` and `Y = Bη` in `ℝᵖ`
(`ξ`, `η` standard normal) with `|(AAᵀ)ⱼₖ − (BBᵀ)ⱼₖ| ≤ Δ`, every shift `a`, `β, r > 0` and every
set `S ⊆ ℝ`,
`P(maxⱼ (X + a)ⱼ ∈ S) ≤ P(maxⱼ (Y + a)ⱼ ∈ S^{2r + 2β⁻¹ log p}) + Δ (c₂/(2r²) + β c₁/r)`. -/
theorem measureReal_vmax_mulVec_add_mem_le (A : Matrix (Fin p) κ₁ ℝ) (B : Matrix (Fin p) κ₂ ℝ)
    {Δ : ℝ} (hΔ : ∀ j k, |(A * A.transpose) j k - (B * B.transpose) j k| ≤ Δ) {β r : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (a : Fin p → ℝ) (S : Set ℝ) :
    (gaussPi κ₁).real {x | vmax (A *ᵥ x + a) ∈ S}
      ≤ (gaussPi κ₂).real {x | vmax (B *ᵥ x + a) ∈ cthickening (2 * r + 2 * (Real.log p / β)) S}
        + Δ * (bumpC 2 / r ^ 2 / 2 + β * (bumpC 1 / r ^ 1)) := by
  set e := Real.log p / β with he_def
  have he : 0 ≤ e := log_card_div_nonneg hβ
  set Bs := cthickening e S with hBs_def
  have hcomp := abs_integral_comp_softMax_sub_le hβ (-a) (hasDerivAt_setSmooth Bs hr 0)
    (hasDerivAt_setSmooth Bs hr 1) (abs_setSmooth_le Bs hr 1) (abs_setSmooth_le Bs hr 2) A B hΔ
  have hcont : Continuous fun z : Fin p → ℝ => setSmooth Bs r 0 (softMax β (z - -a)) :=
    (setSoftMaxThird Bs hβ hr (-a)).continuous
  set h : (Fin p → ℝ) → ℝ := fun z => setSmooth Bs r 0 (softMax β (z - -a)) with hh
  have hintA : Integrable (fun x => h (A *ᵥ x)) (gaussPi κ₁) :=
    Integrable.of_bound ((hcont.comp (continuous_mulVec A)).aestronglyMeasurable) 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_setSmooth_zero_le _ _ _)
  have hintB : Integrable (fun x => h (B *ᵥ x)) (gaussPi κ₂) :=
    Integrable.of_bound ((hcont.comp (continuous_mulVec B)).aestronglyMeasurable) 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_setSmooth_zero_le _ _ _)
  have step1 : (gaussPi κ₁).real {x | vmax (A *ᵥ x + a) ∈ S} ≤ ∫ x, h (A *ᵥ x) ∂gaussPi κ₁ := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x => setSmooth_zero_nonneg Bs r _) hintA 1
    rw [one_mul] at hm
    refine le_trans (measureReal_mono ?_) hm
    intro x hx
    change vmax (A *ᵥ x + a) ∈ S at hx
    show 1 ≤ h (A *ᵥ x)
    have hB : softMax β (A *ᵥ x + a) ∈ Bs :=
      mem_cthickening_of_dist_le _ _ e S hx (by rw [dist_comm]; exact dist_vmax_softMax_le hβ _)
    simp only [h, sub_neg_eq_add, setSmooth_zero_eq_one Bs hr hB, le_refl]
  set C := cthickening (2 * r + 2 * e) S with hC_def
  have hCm : MeasurableSet {x : κ₂ → ℝ | vmax (B *ᵥ x + a) ∈ C} :=
    ((continuous_vmax.comp ((continuous_mulVec B).add continuous_const)).measurable)
      isClosed_cthickening.measurableSet
  have step3 : ∫ x, h (B *ᵥ x) ∂gaussPi κ₂ ≤ (gaussPi κ₂).real {x | vmax (B *ᵥ x + a) ∈ C} := by
    rw [← integral_indicator_one hCm]
    refine integral_mono hintB ((integrable_const (1 : ℝ)).indicator hCm) fun x => ?_
    by_cases hx : x ∈ {x : κ₂ → ℝ | vmax (B *ᵥ x + a) ∈ C}
    · rw [indicator_of_mem hx, Pi.one_apply]; exact setSmooth_zero_le_one _ _ _
    · rw [indicator_of_notMem hx]
      by_contra hpos
      apply hx
      have hne : setSmooth Bs r 0 (softMax β (B *ᵥ x + a)) ≠ 0 := by
        intro h0; apply hpos; simp only [h, sub_neg_eq_add, h0, le_refl]
      have h2r := mem_cthickening_of_setSmooth_ne_zero Bs hr hne
      have h3 := cthickening_cthickening_subset (by positivity : 0 ≤ 2 * r) he S h2r
      have h4 := mem_cthickening_of_dist_le _ _ e _ h3 (dist_vmax_softMax_le hβ _)
      have h5 := cthickening_cthickening_subset he (by positivity) S h4
      show vmax _ ∈ C
      rw [hC_def, show 2 * r + 2 * e = e + (2 * r + e) by ring]
      exact h5
  have := (le_abs_self _).trans hcomp
  simp only [h, sub_neg_eq_add] at step1 step3 this
  linarith

/-- The constant `C = 8 c₂ + 16 c₁` of the comparison rate (`cₖ = bumpC k`). -/
noncomputable def gaussCompConst : ℝ := 8 * bumpC 2 + 16 * bumpC 1

lemma gaussCompConst_nonneg : 0 ≤ gaussCompConst := by
  unfold gaussCompConst; have := bumpC_nonneg 1; have := bumpC_nonneg 2; positivity

omit [NeZero p] in
lemma one_le_max_one_log : (1 : ℝ) ≤ max 1 (Real.log p) := le_max_left _ _

/-- **Gaussian comparison of maxima, Strassen form, rate** ([CCK16], Theorem 3.2, p. 3638, in
the library's form). Under the hypotheses of `measureReal_vmax_mulVec_add_mem_le`, for every
`δ > 0` and every set `S ⊆ ℝ`,
`P(maxⱼ (X + a)ⱼ ∈ S) ≤ P(maxⱼ (Y + a)ⱼ ∈ S^δ) + C ℓ Δ/δ²`, `ℓ = max(1, log p)`,
`C = gaussCompConst` (`r = δ/4`, `β = 4ℓ/δ`). -/
theorem measureReal_vmax_mulVec_add_mem_le_rate (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ) {Δ : ℝ}
    (hΔ : ∀ j k, |(A * A.transpose) j k - (B * B.transpose) j k| ≤ Δ) {δ : ℝ} (hδ : 0 < δ)
    (a : Fin p → ℝ) (S : Set ℝ) :
    (gaussPi κ₁).real {x | vmax (A *ᵥ x + a) ∈ S}
      ≤ (gaussPi κ₂).real {x | vmax (B *ᵥ x + a) ∈ cthickening δ S}
        + gaussCompConst * max 1 (Real.log p) * Δ / δ ^ 2 := by
  set ℓ := max 1 (Real.log p) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_max_one_log
  have hℓ0 : 0 < ℓ := by linarith
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ 0 0)
  have hlog : Real.log p ≤ ℓ := le_max_right _ _
  have hβ : 0 < 4 * ℓ / δ := by positivity
  have hr : 0 < δ / 4 := by positivity
  have h := measureReal_vmax_mulVec_add_mem_le A B hΔ hβ hr a S
  have henl : 2 * (δ / 4) + 2 * (Real.log p / (4 * ℓ / δ)) ≤ δ := by
    have e : Real.log p / (4 * ℓ / δ) = δ * Real.log p / (4 * ℓ) := by field_simp
    rw [e]
    have : δ * Real.log p / (4 * ℓ) ≤ δ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hmono : (gaussPi κ₂).real {x | vmax (B *ᵥ x + a) ∈
      cthickening (2 * (δ / 4) + 2 * (Real.log p / (4 * ℓ / δ))) S}
      ≤ (gaussPi κ₂).real {x | vmax (B *ᵥ x + a) ∈ cthickening δ S} :=
    measureReal_mono fun x hx => cthickening_mono henl S hx
  have herr : Δ * (bumpC 2 / (δ / 4) ^ 2 / 2 + 4 * ℓ / δ * (bumpC 1 / (δ / 4) ^ 1))
      ≤ gaussCompConst * ℓ * Δ / δ ^ 2 := by
    have e : Δ * (bumpC 2 / (δ / 4) ^ 2 / 2 + 4 * ℓ / δ * (bumpC 1 / (δ / 4) ^ 1))
        = (8 * bumpC 2 + 16 * ℓ * bumpC 1) * Δ / δ ^ 2 := by
      field_simp; ring
    rw [e, gaussCompConst]
    have h2 := bumpC_nonneg 2
    have h1 := bumpC_nonneg 1
    have : (8 * bumpC 2 + 16 * ℓ * bumpC 1) ≤ (8 * bumpC 2 + 16 * bumpC 1) * ℓ := by nlinarith
    have hd : 0 < δ ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right hd]
    nlinarith
  linarith

/-- **[CCK16], Theorem 3.2 (p. 3638), printed form**: under the hypotheses of
`measureReal_vmax_mulVec_add_mem_le`, for every `δ > 0` and every set `S ⊆ ℝ`,
`P(maxⱼ (X + a)ⱼ ∈ S) ≤ P(maxⱼ (Y + a)ⱼ ∈ S^δ) + C₉ δ⁻¹ √(ℓ Δ)` with
`C₉ = max(gaussCompConst, 1)` and `ℓ = max(1, log p)` in place of `log p` (which allows `p ≥ 1`).
It follows from `measureReal_vmax_mulVec_add_mem_le_rate`, which is stronger whenever this bound
is below one. For `p ≥ 2`, `ℓ ≤ log p / log 2`, so this implies the printed bound with
`C₉ = max(C, 1)/√(log 2)`. -/
theorem measureReal_vmax_mulVec_add_mem_le_sqrt (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ) {Δ : ℝ}
    (hΔ : ∀ j k, |(A * A.transpose) j k - (B * B.transpose) j k| ≤ Δ) {δ : ℝ} (hδ : 0 < δ)
    (a : Fin p → ℝ) (S : Set ℝ) :
    (gaussPi κ₁).real {x | vmax (A *ᵥ x + a) ∈ S}
      ≤ (gaussPi κ₂).real {x | vmax (B *ᵥ x + a) ∈ cthickening δ S}
        + max gaussCompConst 1 * (δ⁻¹ * √(max 1 (Real.log p) * Δ)) := by
  set ℓ := max 1 (Real.log p) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_max_one_log
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ 0 0)
  set x := δ⁻¹ * √(ℓ * Δ) with hx
  have hx0 : 0 ≤ x := by positivity
  set K := max gaussCompConst 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hCK : gaussCompConst ≤ K := le_max_left _ _
  have hP0 : 0 ≤ (gaussPi κ₂).real {x | vmax (B *ᵥ x + a) ∈ cthickening δ S} :=
    measureReal_nonneg
  rcases le_total 1 x with h1 | h1
  · have : (gaussPi κ₁).real {x | vmax (A *ᵥ x + a) ∈ S} ≤ 1 := measureReal_le_one
    nlinarith
  · have h := measureReal_vmax_mulVec_add_mem_le_rate A B hΔ hδ a S
    have hx2 : gaussCompConst * ℓ * Δ / δ ^ 2 = gaussCompConst * x ^ 2 := by
      rw [hx, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    rw [hx2] at h
    have := gaussCompConst_nonneg
    have : gaussCompConst * x ^ 2 ≤ K * x := by
      calc gaussCompConst * x ^ 2 ≤ K * x ^ 2 := by gcongr
        _ ≤ K * x := by
          have : x ^ 2 ≤ x := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by linarith)
    linarith

end Comparison

/-! ### Suprema from maxima over a net -/

section Suprema

variable {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : ℕ} [NeZero p]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- **Reduction of suprema to net maxima for arbitrary processes** (the discretization of
[CCK16], proof of Theorem 2.2, (19)–(20), p. 3642, in abstract form). Let `U` on `(Ω, P)` and
`V` on `(Ω', Q)` be real processes on `T`, `c` a shift, `τ : Fin p → T` a net with projection
`pr`, `|c t − c (τ (pr t))| ≤ ε`, and `D ≥ sup_t |U t − U (τ (pr t))|`,
`D' ≥ sup_t |V t − V (τ (pr t))|` with `P(D > r₁) ≤ ρ₁`, `Q(D' > r₂) ≤ ρ₂`. If for every closed
`B ⊆ ℝ`, `P(max_{j} (c + U)(τ j) ∈ B) ≤ Q(max_{j} (c + V)(τ j) ∈ B^Δ) + E`, then for every
`A ⊆ ℝ`, `P(sup_t (c t + U t) ∈ A) ≤ Q(sup_t (c t + V t) ∈ A^{2ε + r₁ + r₂ + Δ}) + E + ρ₁ + ρ₂`.
No measurability is assumed. -/
theorem measureReal_shiftedSup_mem_le_of_shiftedNetMax {U : Ω → T → ℝ} {V : Ω' → T → ℝ}
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {Δ E : ℝ} (hΔ : 0 ≤ Δ)
    (hcomp : ∀ B : Set ℝ, IsClosed B →
      P.real {ω | shiftedNetMax c (U ω) τ ∈ B}
        ≤ Q.real {ω' | shiftedNetMax c (V ω') τ ∈ cthickening Δ B} + E)
    {D : Ω → ℝ} (hD : ∀ ω t, |U ω t - U ω (τ (pr t))| ≤ D ω)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |V ω' t - V ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂) (A : Set ℝ) :
    P.real {ω | shiftedSup c (U ω) ∈ A}
      ≤ Q.real {ω' | shiftedSup c (V ω') ∈ cthickening (2 * ε + r₁ + r₂ + Δ) A}
        + E + ρ₁ + ρ₂ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  set B := cthickening (ε + r₁) A with hB
  set C := cthickening Δ B with hC
  have step1 : P.real {ω | shiftedSup c (U ω) ∈ A}
      ≤ P.real {ω | shiftedNetMax c (U ω) τ ∈ B} + ρ₁ := by
    have hsub : {ω | shiftedSup c (U ω) ∈ A}
        ⊆ {ω | shiftedNetMax c (U ω) τ ∈ B} ∪ {ω | r₁ < D ω} := by
      intro ω (hω : shiftedSup c (U ω) ∈ A)
      by_cases hd : D ω ≤ r₁
      · left
        exact mem_cthickening_of_dist_le _ _ _ A hω
          ((dist_shiftedNetMax_shiftedSup_le hc (hD ω)).trans (by linarith))
      · exact Or.inr (not_le.1 hd)
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have step2 := hcomp B isClosed_cthickening
  have step4 : Q.real {ω' | shiftedNetMax c (V ω') τ ∈ C}
      ≤ Q.real {ω' | shiftedSup c (V ω') ∈ cthickening (ε + r₂) C} + ρ₂ := by
    have hsub : {ω' | shiftedNetMax c (V ω') τ ∈ C}
        ⊆ {ω' | shiftedSup c (V ω') ∈ cthickening (ε + r₂) C} ∪ {ω' | r₂ < D' ω'} := by
      intro ω' (hω : shiftedNetMax c (V ω') τ ∈ C)
      by_cases hd : D' ω' ≤ r₂
      · left
        refine mem_cthickening_of_dist_le _ _ _ C hω ?_
        rw [dist_comm]
        exact (dist_shiftedNetMax_shiftedSup_le hc (hD' ω')).trans (by linarith)
      · exact Or.inr (not_le.1 hd)
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have hfin : cthickening (ε + r₂) C ⊆ cthickening (2 * ε + r₁ + r₂ + Δ) A := by
    have i1 : C ⊆ cthickening (Δ + (ε + r₁)) A :=
      cthickening_cthickening_subset hΔ (by linarith) A
    refine (cthickening_subset_of_subset _ i1).trans ?_
    refine (cthickening_cthickening_subset (by linarith) (by linarith) A).trans ?_
    exact cthickening_mono (le_of_eq (by ring)) A
  have step5 := measureReal_mono (μ := Q)
    (ofPred_subset_ofPred.2 fun ω' (h : shiftedSup c (V ω') ∈ cthickening (ε + r₂) C) => hfin h)
  linarith

end Suprema

/-! ### The Gaussian multiplier bootstrap for suprema, given the data -/

section Multiplier

variable {S T : Type*} {n p : ℕ}

/-- The **Gaussian multiplier process** of [CCK16], p. 3633, for fixed data `y₁, …, yₙ`:
`𝔾ₙᵉ f_t = n^{-1/2} ∑ᵢ eᵢ (f_t(yᵢ) − Pₙ f_t)`, `Pₙ f = n⁻¹ ∑ₖ f(yₖ)`. -/
noncomputable def multiplierProc (y : Fin n → S) (f : T → S → ℝ) (t : T) (e : Fin n → ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i, e i * (f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k))

/-- The centered net evaluations of the data, `f_{τ j}(yᵢ) − Pₙ f_{τ j}`. -/
noncomputable def multiplierNetData (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) :
    Fin n → Fin p → ℝ :=
  fun i j => f (τ j) (y i) - (n : ℝ)⁻¹ * ∑ k, f (τ j) (y k)

lemma shiftedNetMax_multiplierProc [NeZero p] (y : Fin n → S) (f : T → S → ℝ) (c : T → ℝ)
    (τ : Fin p → T) (e : Fin n → ℝ) :
    shiftedNetMax c (fun t => multiplierProc y f t e) τ
      = vmax (multiplierMatrix (multiplierNetData y f τ) *ᵥ e + fun j => c (τ j)) := by
  rw [shiftedNetMax_eq_vmax]
  congr 2
  funext j
  rw [multiplierMatrix_mulVec]
  rfl

lemma continuous_multiplierProc (y : Fin n → S) (f : T → S → ℝ) (t : T) :
    Continuous (multiplierProc y f t) := by
  unfold multiplierProc
  fun_prop

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [IsProbabilityMeasure Q] [DecidableEq κ] in
/-- Transfer of the net maximum of `G` to `Bη`: if the net marginal of `G` is `N(0, BBᵀ)`, the
law of its shifted net maximum is that of `maxⱼ (Bη + a)ⱼ` on closed sets. -/
lemma measureReal_shiftedNetMax_eq [NeZero p] {G : Ω' → T → ℝ} {τ : Fin p → T} (c : T → ℝ)
    (B : Matrix (Fin p) κ ℝ) (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·)) {C : Set ℝ}
    (hC : IsClosed C) :
    Q.real {ω' | shiftedNetMax c (G ω') τ ∈ C}
      = (gaussPi κ).real {x | vmax (B *ᵥ x + fun j => c (τ j)) ∈ C} := by
  set a : Fin p → ℝ := fun j => c (τ j)
  set Sset : Set (Fin p → ℝ) := {z | vmax (z + a) ∈ C} with hSset
  have hSm : MeasurableSet Sset :=
    (continuous_vmax.measurable.comp (measurable_id.add_const a)) hC.measurableSet
  have e1 : Q.real {ω' | shiftedNetMax c (G ω') τ ∈ C}
      = (Q.map fun ω' j => G ω' (τ j)).real Sset := by
    rw [map_measureReal_apply_of_aemeasurable hGm hSm]
    congr 1
    ext ω'
    simp only [mem_ofPred_eq, mem_preimage, hSset, shiftedNetMax_eq_vmax]
    exact Iff.rfl
  have e2 : (gaussPi κ).real {x | vmax (B *ᵥ x + a) ∈ C} = ((gaussPi κ).map (B *ᵥ ·)).real Sset :=
    (map_measureReal_apply (continuous_mulVec B).measurable hSm).symm
  rw [e1, e2, hGlaw]

/-- **Gaussian multiplier bootstrap for suprema, given the data** (the library's form of
[CCK16], Theorem 2.2, in the form (15), p. 3641, with Step 3, p. 3643, and the discretization
(19)–(20), p. 3642). Fix data `y : Fin n → S`, a class `f : T → S → ℝ`, a shift `c`, a net
`τ : Fin p → T` with projection `pr` and `|c t − c (τ (pr t))| ≤ ε`. Let `G` on `(Ω', Q)` be a
process whose net marginal `(G (τ j))ⱼ` has the law `N(0, BBᵀ)` of `Bη`, and let
`Δ ≥ |Σ̂ⱼₖ − (BBᵀ)ⱼₖ|`, `Σ̂ⱼₖ = n⁻¹ ∑ᵢ (f_{τj}(yᵢ) − Pₙ f_{τj})(f_{τk}(yᵢ) − Pₙ f_{τk})`. Let
`D(e) ≥ sup_t |𝔾ₙᵉ t − 𝔾ₙᵉ (τ (pr t))|` with `P_e(D > r₁) ≤ ρ₁` (the multipliers `e` i.i.d.
`N(0, 1)`, law `gaussPi (Fin n)`) and `D' ≥ sup_t |G t − G (τ (pr t))|` with
`Q(D' > r₂) ≤ ρ₂`. Then for every `δ > 0` and every set `A ⊆ ℝ`, with
`Zᵉ = sup_t (c t + 𝔾ₙᵉ t)` and `Z̃ = sup_t (c t + G t)`,
`P_e(Zᵉ ∈ A) ≤ Q(Z̃ ∈ A^{2ε + r₁ + r₂ + δ}) + C ℓ Δ/δ² + ρ₁ + ρ₂`, `C = gaussCompConst`,
`ℓ = max(1, log p)`.

The statement is deterministic in the data (see the module docstring for the relation to the
conditional law and to the high-probability event of [CCK16]); [CCK16] take `G = G_P` and
`BBᵀ` the covariance of `(f_{τj})ⱼ` under `P`, and bound `Δ`, `r₁`, `ρ₁` on an event of
probability `≥ 1 − γ − n⁻¹` ((16)–(18), (21)); that step is not formalized. -/
theorem measureReal_multiplierSup_mem_le [NeZero p] (y : Fin n → S) (f : T → S → ℝ)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ) {Δ : ℝ}
    (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
      - (B * B.transpose) j k| ≤ Δ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    {D : (Fin n → ℝ) → ℝ}
    (hD : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ D e)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : (gaussPi (Fin n)).real {e | r₁ < D e} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {δ : ℝ} (hδ : 0 < δ) (A : Set ℝ) :
    (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ A}
      ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + δ) A}
        + gaussCompConst * max 1 (Real.log p) * Δ / δ ^ 2 + ρ₁ + ρ₂ := by
  have hΔ' : ∀ j k, |(multiplierMatrix (multiplierNetData y f τ)
      * (multiplierMatrix (multiplierNetData y f τ)).transpose) j k
      - (B * B.transpose) j k| ≤ Δ := fun j k => by
    rw [multiplierMatrix_mul_transpose]; exact hΔ j k
  refine measureReal_shiftedSup_mem_le_of_shiftedNetMax (U := fun e t => multiplierProc y f t e)
    hc hδ.le (fun Bc hBc => ?_) hD hD' hr₁ hr₂ hρ₁ hρ₂ A
  simp only [shiftedNetMax_multiplierProc]
  rw [measureReal_shiftedNetMax_eq c B hGm hGlaw isClosed_cthickening]
  exact measureReal_vmax_mulVec_add_mem_le_rate _ B hΔ' hδ _ Bc

/-- **The reverse inequality** (Gaussian supremum against the multiplier supremum): under the
hypotheses of `measureReal_multiplierSup_mem_le`, for every `δ > 0` and every set `A ⊆ ℝ`,
`Q(Z̃ ∈ A) ≤ P_e(Zᵉ ∈ A^{2ε + r₁ + r₂ + δ}) + C ℓ Δ/δ² + ρ₁ + ρ₂`. -/
theorem measureReal_gaussianSup_mem_le_multiplier [NeZero p] (y : Fin n → S) (f : T → S → ℝ)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ) {Δ : ℝ}
    (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
      - (B * B.transpose) j k| ≤ Δ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    {D : (Fin n → ℝ) → ℝ}
    (hD : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ D e)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : (gaussPi (Fin n)).real {e | r₁ < D e} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {δ : ℝ} (hδ : 0 < δ) (A : Set ℝ) :
    Q.real {ω' | shiftedSup c (G ω') ∈ A}
      ≤ (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e)
          ∈ cthickening (2 * ε + r₂ + r₁ + δ) A}
        + gaussCompConst * max 1 (Real.log p) * Δ / δ ^ 2 + ρ₂ + ρ₁ := by
  have hΔ' : ∀ j k, |(B * B.transpose) j k - (multiplierMatrix (multiplierNetData y f τ)
      * (multiplierMatrix (multiplierNetData y f τ)).transpose) j k| ≤ Δ := fun j k => by
    rw [multiplierMatrix_mul_transpose, abs_sub_comm]; exact hΔ j k
  refine measureReal_shiftedSup_mem_le_of_shiftedNetMax
    (V := fun e t => multiplierProc y f t e) hc hδ.le (fun Bc hBc => ?_) hD' hD hr₂ hr₁ hρ₂ hρ₁ A
  simp only [shiftedNetMax_multiplierProc]
  rw [measureReal_shiftedNetMax_eq c B hGm hGlaw hBc]
  exact measureReal_vmax_mulVec_add_mem_le_rate B _ hΔ' hδ _ Bc

/-- `(−∞, s]^d ⊆ (−∞, s + d]` for `d ≥ 0`. -/
lemma cthickening_Iic_subset {d : ℝ} (hd : 0 ≤ d) (s : ℝ) :
    cthickening d (Iic s) ⊆ Iic (s + d) := by
  intro x hx
  by_contra hlt
  rw [Set.mem_Iic, not_le] at hlt
  rw [Metric.mem_cthickening_iff] at hx
  have h1 : ENNReal.ofReal (x - s) ≤ infEDist x (Iic s) :=
    le_infEDist.2 fun z hz => by
      have hz' : z ≤ s := hz
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 := h1.trans hx
  rcases (ENNReal.ofReal_le_ofReal_iff' (p := x - s) (q := d)).1 h2 with h | h <;> linarith

/-- **Kolmogorov distance between the multiplier bootstrap and the Gaussian supremum, given the
data** (the conversion of [CCK16], Remark 2.3 and Lemma 2.1, p. 3637, applied to the two-sided
inequality of `measureReal_multiplierSup_mem_le` and `measureReal_gaussianSup_mem_le_multiplier`).
Under their hypotheses, with `d = 2ε + r₁ + r₂ + δ` and the anti-concentration bound
`Q(Z̃ ≤ s + d) − Q(Z̃ ≤ s) ≤ η` for all `s` (supplied in [CCK16] by Lemma 2.2; see
`SupremumCoupling.measureReal_shiftedSup_Ioc_le`),
`|P_e(Zᵉ ≤ s) − Q(Z̃ ≤ s)| ≤ η + C ℓ Δ/δ² + ρ₁ + ρ₂` for every `s`. The hypotheses hold in the
setting of `multiplier_vmax_mem_le_example` with `η = 1`; an example with every term explicit
is `SupremumCoupling.multiplierSup_coord_example`. -/
theorem abs_measureReal_multiplierSup_sub_le [NeZero p] (y : Fin n → S) (f : T → S → ℝ)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ) {Δ : ℝ}
    (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
      - (B * B.transpose) j k| ≤ Δ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    {D : (Fin n → ℝ) → ℝ}
    (hD : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ D e)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : (gaussPi (Fin n)).real {e | r₁ < D e} ≤ ρ₁) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ}
    (hac : ∀ s, Q.real {ω' | shiftedSup c (G ω') ≤ s + (2 * ε + r₁ + r₂ + δ)}
      - Q.real {ω' | shiftedSup c (G ω') ≤ s} ≤ η) (s : ℝ) :
    |(gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ≤ s}
        - Q.real {ω' | shiftedSup c (G ω') ≤ s}|
      ≤ η + gaussCompConst * max 1 (Real.log p) * Δ / δ ^ 2 + ρ₁ + ρ₂ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  set d := 2 * ε + r₁ + r₂ + δ with hd_def
  have hd : 0 ≤ d := by positivity
  set E := gaussCompConst * max 1 (Real.log p) * Δ / δ ^ 2
  have f1 := measureReal_multiplierSup_mem_le y f hc B hΔ hGm hGlaw hD hD' hr₁ hr₂ hρ₁ hρ₂ hδ
    (Iic s)
  have f2 : Q.real {ω' | shiftedSup c (G ω') ∈ cthickening d (Iic s)}
      ≤ Q.real {ω' | shiftedSup c (G ω') ≤ s + d} :=
    measureReal_mono fun ω' hω => cthickening_Iic_subset hd s hω
  have g1 := measureReal_gaussianSup_mem_le_multiplier y f hc B hΔ hGm hGlaw hD hD' hr₁ hr₂ hρ₁
    hρ₂ hδ (Iic (s - d))
  have g2 : (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e)
      ∈ cthickening (2 * ε + r₂ + r₁ + δ) (Iic (s - d))}
      ≤ (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ≤ s} := by
    refine measureReal_mono fun e he => ?_
    have h := cthickening_Iic_subset (s := s - d)
      (by positivity : 0 ≤ 2 * ε + r₂ + r₁ + δ) he
    show _ ≤ s
    have h' : _ ≤ s - d + (2 * ε + r₂ + r₁ + δ) := h
    linarith
  have a1 := hac s
  have a2 := hac (s - d)
  rw [sub_add_cancel] at a2
  have e1 : {ω' | shiftedSup c (G ω') ∈ Iic s} = {ω' | shiftedSup c (G ω') ≤ s} := rfl
  have e2 : {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Iic s}
      = {e | shiftedSup c (fun t => multiplierProc y f t e) ≤ s} := rfl
  have e3 : {ω' | shiftedSup c (G ω') ∈ Iic (s - d)} = {ω' | shiftedSup c (G ω') ≤ s - d} := rfl
  rw [e2] at f1
  rw [e3] at g1
  rw [abs_le]
  constructor <;> linarith

end Multiplier

/-! ### The high-probability event for the covariance error -/

section DataLevel

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n p : ℕ}

lemma coe_nnnorm_sub_neg_div_two_sq (b : ℝ) : (((‖b - -b‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = b ^ 2 := by
  rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
    show b - -b = 2 * b by ring, abs_mul, abs_two, NNReal.coe_ofNat]
  rw [show 2 * |b| / 2 = |b| by ring, sq_abs]

/-- One-sided Hoeffding inequality on the canonical product space: for `|h| ≤ b`,
`Pⁿ(∑ᵢ (h(yᵢ) − P h) ≥ n u) ≤ exp(−n u²/(2b²))`. -/
lemma measureReal_sum_sub_integral_ge_le {h : S → ℝ} (hh : Measurable h) {b : ℝ}
    (hb : ∀ x, |h x| ≤ b) (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n => μ).real {y | (n : ℝ) * u ≤ ∑ i, (h (y i) - ∫ x, h x ∂μ)}
      ≤ Real.exp (-((n : ℝ) * u ^ 2) / (2 * b ^ 2)) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hind : iIndepFun (fun i (y : Fin n → S) => h (y i) - ∫ x, h x ∂μ) Pn :=
    iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ (x : S) => h x - ∫ x, h x ∂μ)
      (fun _ => (hh.sub_const _).aemeasurable)
  have hsg : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF
      (fun y : Fin n → S => h (y i) - ∫ x, h x ∂μ) ((‖b - -b‖₊ / 2) ^ 2) Pn := by
    intro i _
    have H := hasSubgaussianMGF_of_mem_Icc (μ := Pn) (X := fun y : Fin n → S => h (y i))
      (a := -b) (b := b) (hh.comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun y => abs_le.1 (hb (y i)))
    have e : ∫ y, h (y i) ∂Pn = ∫ x, h x ∂μ :=
      integral_comp_eval (μ := fun _ : Fin n => μ) (f := h) (i := i) hh.aestronglyMeasurable
    have hfun : (fun y : Fin n → S => h (y i) - ∫ x, h x ∂μ)
        = fun y => (fun y : Fin n → S => h (y i)) y - Pn[fun y : Fin n → S => h (y i)] := by
      funext y; simp only [e]
    rw [hfun]; exact H
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsg
    (by positivity : (0 : ℝ) ≤ n * u)
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun i _ => coe_nnnorm_sub_neg_div_two_sq b,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_div, neg_div,
    show ((n : ℝ) * u) ^ 2 = n * (n * u ^ 2) by ring,
    show 2 * ((n : ℝ) * b ^ 2) = n * (2 * b ^ 2) by ring, mul_div_mul_left _ _ hn0]

/-- **Hoeffding's inequality for empirical means** on the canonical product space: for
measurable `h` with `|h| ≤ b`, `n ≥ 1` and `u ≥ 0`,
`Pⁿ(|Pₙ h − P h| > u) ≤ 2 exp(−n u²/(2b²))`. -/
lemma measureReal_abs_empMean_sub_gt_le {h : S → ℝ} (hh : Measurable h) {b : ℝ}
    (hb : ∀ x, |h x| ≤ b) (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n => μ).real
        {y | u < |(n : ℝ)⁻¹ * ∑ i, h (y i) - ∫ x, h x ∂μ|}
      ≤ 2 * Real.exp (-((n : ℝ) * u ^ 2) / (2 * b ^ 2)) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 := measureReal_sum_sub_integral_ge_le (μ := μ) hh hb hn hu
  have h2 := measureReal_sum_sub_integral_ge_le (μ := μ) (h := fun x => -h x) hh.neg
    (fun x => by rw [abs_neg]; exact hb x) hn hu
  have hsum : ∀ y : Fin n → S, (n : ℝ)⁻¹ * ∑ i, h (y i) - ∫ x, h x ∂μ
      = (n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ x, h x ∂μ) := fun y => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hsub : {y : Fin n → S | u < |(n : ℝ)⁻¹ * ∑ i, h (y i) - ∫ x, h x ∂μ|}
      ⊆ {y | (n : ℝ) * u ≤ ∑ i, (h (y i) - ∫ x, h x ∂μ)}
        ∪ {y | (n : ℝ) * u ≤ ∑ i, ((fun x => -h x) (y i) - ∫ x, (fun x => -h x) x ∂μ)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    rw [hsum, abs_mul, abs_inv, abs_of_pos hn', lt_inv_mul_iff₀ hn'] at hy
    rcases lt_abs.1 hy with hl | hl
    · exact Or.inl hl.le
    · right
      show (n : ℝ) * u ≤ ∑ i, (-h (y i) - ∫ x, -h x ∂μ)
      rw [integral_neg]
      have : ∑ i, (-h (y i) - -∫ x, h x ∂μ) = -∑ i, (h (y i) - ∫ x, h x ∂μ) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact hl.le
  calc Pn.real _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

omit [MeasurableSpace S] [IsProbabilityMeasure μ] in
/-- The empirical covariance: `n⁻¹ ∑ᵢ (aᵢ − ā)(cᵢ − c̄) = n⁻¹ ∑ᵢ aᵢ cᵢ − ā c̄`. -/
lemma inv_mul_sum_sub_mul_sub (hn : 0 < n) (a c : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, (a i - (n : ℝ)⁻¹ * ∑ k, a k) * (c i - (n : ℝ)⁻¹ * ∑ k, c k)
      = (n : ℝ)⁻¹ * ∑ i, a i * c i - ((n : ℝ)⁻¹ * ∑ k, a k) * ((n : ℝ)⁻¹ * ∑ k, c k) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **High-probability bound on the covariance error of the net** (the role of (16)–(18) and
Step 3 of [CCK16], proof of Theorem 2.2, pp. 3642–3643, for a uniformly bounded class, by
Hoeffding's inequality and a union bound in place of [CCK16]'s Lemmas 6.1–6.2). For a class
with `|f_t| ≤ b`, i.i.d. data `yᵢ ∼ μ`, a net `τ : Fin p → T` and `u₁, u₂ ≥ 0`, with
`Σⱼₖ = P(f_{τj} f_{τk}) − P f_{τj} P f_{τk}` and `Σ̂` the empirical covariance of the net,
`Pⁿ(∃ j k, |Σ̂ⱼₖ − Σⱼₖ| > u₁ + 2 b u₂) ≤ p² · 2 exp(−n u₁²/(2b⁴)) + p · 2 exp(−n u₂²/(2b²))`.
The hypotheses hold for every uniformly bounded measurable class; no separate example is
formalized. -/
theorem measureReal_exists_covariance_error_gt_le {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ t x, |f t x| ≤ b) (τ : Fin p → T) (hn : 0 < n)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    (Measure.pi fun _ : Fin n => μ).real {y | ∃ j k, u₁ + 2 * b * u₂ <
        |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
          - (∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)|}
      ≤ (p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (b ^ 2) ^ 2)))
        + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * b ^ 2))) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set E₁ : Fin p × Fin p → Set (Fin n → S) := fun jk => {y | u₁ <
    |(n : ℝ)⁻¹ * ∑ i, f (τ jk.1) (y i) * f (τ jk.2) (y i)
      - ∫ x, f (τ jk.1) x * f (τ jk.2) x ∂μ|}
  set E₂ : Fin p → Set (Fin n → S) := fun j => {y | u₂ <
    |(n : ℝ)⁻¹ * ∑ i, f (τ j) (y i) - ∫ x, f (τ j) x ∂μ|}
  have hmean_le : ∀ (j : Fin p) (y : Fin n → S), |(n : ℝ)⁻¹ * ∑ i, f (τ j) (y i)| ≤ b :=
    fun j y => by
      rw [abs_mul, abs_inv, abs_of_pos hn', inv_mul_le_iff₀ hn']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |f (τ j) (y i)| ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => hb _ _
        _ = n * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hint_le : ∀ j : Fin p, |∫ x, f (τ j) x ∂μ| ≤ b := fun j => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := f (τ j)) (C := b)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _ x)
    simpa [Real.norm_eq_abs] using this
  have hsub : {y | ∃ j k, u₁ + 2 * b * u₂ <
        |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
          - (∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)|}
      ⊆ (⋃ jk, E₁ jk) ∪ ⋃ j, E₂ j := by
    intro y ⟨j, k, hy⟩
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have a1 : |(n : ℝ)⁻¹ * ∑ i, f (τ j) (y i) * f (τ k) (y i)
        - ∫ x, f (τ j) x * f (τ k) x ∂μ| ≤ u₁ := not_lt.1 (h1 (j, k))
    have a2 : |(n : ℝ)⁻¹ * ∑ i, f (τ j) (y i) - ∫ x, f (τ j) x ∂μ| ≤ u₂ := not_lt.1 (h2 j)
    have a3 : |(n : ℝ)⁻¹ * ∑ i, f (τ k) (y i) - ∫ x, f (τ k) x ∂μ| ≤ u₂ := not_lt.1 (h2 k)
    have hcov := inv_mul_sum_sub_mul_sub hn (fun i => f (τ j) (y i)) (fun i => f (τ k) (y i))
    simp only [multiplierNetData] at hy
    rw [hcov] at hy
    set aj := (n : ℝ)⁻¹ * ∑ i, f (τ j) (y i)
    set ak := (n : ℝ)⁻¹ * ∑ i, f (τ k) (y i)
    set Aj := ∫ x, f (τ j) x ∂μ
    set Ak := ∫ x, f (τ k) x ∂μ
    have e : (n : ℝ)⁻¹ * ∑ i, f (τ j) (y i) * f (τ k) (y i) - aj * ak
        - (∫ x, f (τ j) x * f (τ k) x ∂μ - Aj * Ak)
        = ((n : ℝ)⁻¹ * ∑ i, f (τ j) (y i) * f (τ k) (y i) - ∫ x, f (τ j) x * f (τ k) x ∂μ)
          - (aj * (ak - Ak) + Ak * (aj - Aj)) := by ring
    rw [e] at hy
    have b1 : |aj * (ak - Ak)| ≤ b * u₂ := by
      rw [abs_mul]; exact mul_le_mul (hmean_le j y) a3 (abs_nonneg _) hb0
    have b2 : |Ak * (aj - Aj)| ≤ b * u₂ := by
      rw [abs_mul]; exact mul_le_mul (hint_le k) a2 (abs_nonneg _) hb0
    have := (abs_sub _ _).trans (add_le_add a1 ((abs_add_le _ _).trans (add_le_add b1 b2)))
    linarith
  have hE₁ : ∀ jk, Pn.real (E₁ jk) ≤ 2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (b ^ 2) ^ 2)) :=
    fun jk => measureReal_abs_empMean_sub_gt_le ((hfm _).mul (hfm _))
      (fun x => by
        rw [Pi.mul_apply, abs_mul, sq]
        exact mul_le_mul (hb _ x) (hb _ x) (abs_nonneg _) hb0) hn hu₁
  have hE₂ : ∀ j, Pn.real (E₂ j) ≤ 2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * b ^ 2)) :=
    fun j => measureReal_abs_empMean_sub_gt_le (hfm _) (hb _) hn hu₂
  calc Pn.real _ ≤ Pn.real ((⋃ jk, E₁ jk) ∪ ⋃ j, E₂ j) := measureReal_mono hsub
    _ ≤ Pn.real (⋃ jk, E₁ jk) + Pn.real (⋃ j, E₂ j) := measureReal_union_le _ _
    _ ≤ ∑ jk, Pn.real (E₁ jk) + ∑ j, Pn.real (E₂ j) :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _jk : Fin p × Fin p, 2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (b ^ 2) ^ 2))
          + ∑ _j : Fin p, 2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * b ^ 2)) :=
        add_le_add (Finset.sum_le_sum fun jk _ => hE₁ jk) (Finset.sum_le_sum fun j _ => hE₂ j)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Gaussian multiplier bootstrap for suprema of a bounded class, with the data random** (the
library's form of [CCK16], Theorem 2.2, p. 3637, in the form "(15) holds on an event of high
probability", proof p. 3641). Data `y = (y₁, …, yₙ)` i.i.d. `μ`; a class `|f_t| ≤ b`; a net
`τ` with projection `pr`, `|c t − c (τ (pr t))| ≤ ε`; a process `G` on `(Ω', Q)` whose net
marginal is `N(0, Σ)` with `Σⱼₖ = P(f_{τj} f_{τk}) − P f_{τj} P f_{τk}` (`Σ = BBᵀ`); moduli
`D y e ≥ sup_t |𝔾ₙᵉ t − 𝔾ₙᵉ (τ (pr t))|` (given the data `y`) and
`D' ≥ sup_t |G t − G (τ (pr t))|` with `Q(D' > r₂) ≤ ρ₂`. Then for `δ > 0`, `u₁, u₂ ≥ 0`, the
set of data on which the bootstrap inequality
`∀ A, P_e(Zᵉ ∈ A) ≤ Q(Z̃ ∈ A^{2ε + r₁ + r₂ + δ}) + C ℓ (u₁ + 2b u₂)/δ² + ρ₁ + ρ₂` fails has
`Pⁿ`-outer probability at most
`2p² exp(−n u₁²/(2b⁴)) + 2p exp(−n u₂²/(2b²)) + Pⁿ(P_e(D_y > r₁) > ρ₁)`.
With `u₁ ≍ b² √(log(p/γ)/n)`, `u₂ ≍ b √(log(p/γ)/n)` the first two terms are `≤ γ`, and the
comparison error is `≍ ℓ b² √(log(p/γ)/n)/δ²`. The last term (the multiplier modulus given the
data, [CCK16], Step 2 and (21), via Dudley's and the Borell–Sudakov–Tsirel'son inequalities
given the data) is left as it stands here; it is bounded by
`SupremumCoupling.measureReal_multiplierModulus_gt_le` on the data where the net has small
`L₂(ℙₙ)` radius, whose probability is bounded for VC-type classes in
`SupremumCoupling.measureReal_netRadius_gt_le_of_abs_le`. For envelopes in `L^q` see
`SupremumCoupling.measureReal_multiplierSup_fails_le_of_envelope`; the sharper `δₙ⁽²⁾` of
[CCK16] (with `bσ` in place of `b²`) is derived, with Bernstein's inequality in place of
Hoeffding's, in `SupremumCoupling.exists_multiplierSup_coupled_envelope_rate`. No full example
is formalized (the data-free step is illustrated by `multiplier_vmax_mem_le_example`). -/
theorem measureReal_multiplierSup_fails_le [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ t x, |f t x| ≤ b)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    {D : (Fin n → S) → (Fin n → ℝ) → ℝ}
    (hD : ∀ y e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ D y e)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hn : 0 < n) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => μ).real {y | ¬ ∀ A : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ A}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + δ) A}
            + gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2 + ρ₁ + ρ₂}
      ≤ (p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (b ^ 2) ^ 2)))
        + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * b ^ 2)))
        + (Measure.pi fun _ : Fin n => μ).real
            {y | ¬ (gaussPi (Fin n)).real {e | r₁ < D y e} ≤ ρ₁} := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have hsub : {y | ¬ ∀ A : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ A}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + δ) A}
            + gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2 + ρ₁ + ρ₂}
      ⊆ {y | ∃ j k, u₁ + 2 * b * u₂ <
        |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
          - (∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)|}
        ∪ {y | ¬ (gaussPi (Fin n)).real {e | r₁ < D y e} ≤ ρ₁} := by
    intro y hy
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_lt, not_not] at hnot
    obtain ⟨hcov, hmod⟩ := hnot
    apply hy
    intro A
    exact measureReal_multiplierSup_mem_le y f hc B
      (fun j k => by rw [hB]; exact hcov j k) hGm hGlaw (hD y) hD' hr₁ hr₂ hmod hρ₂ hδ A
  calc Pn.real _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
        have := measureReal_exists_covariance_error_gt_le (μ := μ) hfm hb0 hb τ hn hu₁ hu₂
        linarith

end DataLevel

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of item 1**: standard Gaussian `ξ` against `sξ` in `ℝᵖ`, `Δ = |1 − s²|`:
`P(maxⱼ (ξ + a)ⱼ ∈ S) ≤ P(maxⱼ (sξ + a)ⱼ ∈ S^δ) + C ℓ |1 − s²|/δ²`. -/
theorem gaussPi_vmax_mem_le_smul (p : ℕ) [NeZero p] (s : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (a : Fin p → ℝ) (S : Set ℝ) :
    (gaussPi (Fin p)).real {x | vmax ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ x + a) ∈ S}
      ≤ (gaussPi (Fin p)).real {x | vmax ((s • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x + a)
          ∈ cthickening δ S}
        + gaussCompConst * max 1 (Real.log p) * |1 - s ^ 2| / δ ^ 2 := by
  refine measureReal_vmax_mulVec_add_mem_le_rate _ _ (fun j k => ?_) hδ a S
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.one_mul, smul_smul]
  by_cases h : j = k
  · subst h; simp [sq]
  · simp [Matrix.one_apply_ne h]

/-- **Non-vacuity of item 3**: the class of coordinate projections `f_t(x) = x t` on `ℝᵖ`
(`T = Fin p`, the net is all of `T`, so the moduli vanish), arbitrary data `y₁, …, yₙ ∈ ℝᵖ`
and an arbitrary matrix `B`, with `G = Bη`; `Δ` is the sum of the entrywise covariance
errors. -/
theorem multiplier_vmax_mem_le_example (n p : ℕ) [NeZero p] (y : Fin n → Fin p → ℝ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix (Fin p) κ ℝ) {δ : ℝ} (hδ : 0 < δ)
    (A : Set ℝ) :
    (gaussPi (Fin n)).real {e | shiftedSup (fun _ => (0 : ℝ))
        (fun t => multiplierProc y (fun t x => x t) t e) ∈ A}
      ≤ (gaussPi κ).real {x | shiftedSup (fun _ => (0 : ℝ)) (fun t => (B *ᵥ x) t)
          ∈ cthickening (2 * 0 + 0 + 0 + δ) A}
        + gaussCompConst * max 1 (Real.log p) * (∑ j, ∑ k,
          |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y (fun t x => x t) id i j
            * multiplierNetData y (fun t x => x t) id i k - (B * B.transpose) j k|) / δ ^ 2
        + 0 + 0 := by
  refine measureReal_multiplierSup_mem_le (Q := gaussPi κ) (G := fun x t => (B *ᵥ x) t)
    (D := fun _ => 0) (D' := fun _ => 0) (τ := id) (pr := id) y (fun t x => x t)
    (fun _ => by simp) B
    (fun j k => ?_) ?_ rfl (fun e t => by simp) (fun x t => by simp)
    le_rfl le_rfl (by simp) (by simp) hδ A
  · refine (Finset.single_le_sum (f := fun k => |(n : ℝ)⁻¹ * ∑ i,
        multiplierNetData y (fun t x => x t) id i j * multiplierNetData y (fun t x => x t) id i k
        - (B * B.transpose) j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans ?_
    exact Finset.single_le_sum (f := fun j => ∑ k, |(n : ℝ)⁻¹ * ∑ i,
        multiplierNetData y (fun t x => x t) id i j * multiplierNetData y (fun t x => x t) id i k
        - (B * B.transpose) j k|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  · exact (continuous_mulVec B).aemeasurable

end Examples

end SupremumCoupling
end EmpiricalProcess
