/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.Series
import EmpiricalProcess.BernoulliProcess.SupConcentrationLaplaceFour
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Theorem 2.5 on the coordinate set `ℕ`: integrability, Laplace and mean-centered forms

Theorem 2.5 (p. 1176) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

for a countable index family on the countable coordinate set `ℕ`. Let `(εᵢ)_{i ∈ ℕ}` be i.i.d.
symmetric signs (the infinite product law `signSeqMeasure`), `Xₜ = ∑ᵢ yₜᵢ εᵢ` the almost surely
convergent sign series (`signSeries`) for `y_t ∈ ℓ²(ℕ)` with `‖y_t‖₂ ≤ σ`, and
`S = sup_t (aₜ + Xₜ)` (`seriesShiftedSup`), assumed almost surely finite (bounded above). The
paper states: `E|S| < ∞`, `|E S − Med(S)| ≤ L σ` and `P(|S − E S| ≥ u) ≤ 2 exp(−u²/(L₁ σ²))`.
This file proves, with explicit constants:

* `integrable_seriesShiftedSup`: `E|S| < ∞`.
* `integral_exp_mul_seriesShiftedSup_sub_le`: the sub-Gaussian Laplace-transform form
  `E exp(λ (S − E S)) ≤ exp(4 λ² σ²)` for every real `λ`.
* `measureReal_seriesShiftedSup_sub_ge_le`, `measureReal_seriesShiftedSup_sub_le_le`,
  `measureReal_abs_seriesShiftedSup_sub_ge_le`: the mean-centered tails
  `P(S − E S ≥ u), P(S − E S ≤ −u) ≤ exp(−u²/(16 σ²))` and
  `P(|S − E S| ≥ u) ≤ 2 exp(−u²/(16 σ²))` (the paper's `L₁` is `16` here).
* `abs_median_sub_integral_seriesShiftedSup_le`: `|m − E S| ≤ √(16 σ² log 2)` for every
  median `m` of `S`.
* `integral_exp_mul_sup'_signSeries_sub_le`: the Laplace form for a finite family.
* `seriesShiftedSup_harmonic_laplace`: non-vacuity for an infinite family whose supremum is
  attained nowhere.

## Method

For a finite family `F` and the truncations `S_{F,N} = max_{t ∈ F} (aₜ + ∑_{i < N} yₜᵢ εᵢ)`,
the finite-dimensional Laplace bound with constant `4` (`fintypeAvg_exp_mul_shiftedSup_sub_le_four`)
applies. As `N → ∞`, `S_{F,N} → S_F` almost surely and in `L¹`, and Fatou's lemma gives the
bound for `S_F`. For the countable family, let `F_j` exhaust the index set; `S_{F_j} ↑ S` almost
surely. Integrability of `S`: if `P(S ≤ k) ≥ 1/2` then `P(S_{F_j} ≤ k) ≥ 1/2`, so the lower tail
of `S_{F_j}` around its mean gives `E S_{F_j} ≤ k + √(16 σ'² log 2)` (`σ' = |σ| + 1`), and Fatou's
lemma bounds `E (S − S_{F_0})`. Then `E S_{F_j} → E S` by monotone convergence, and Fatou's
lemma once more gives the Laplace bound for `S`; the tails follow by Chernoff's bound.

## Deviations from [BL14]

* The coordinate set is `ℕ` and the index family is countable; the paper allows an arbitrary
  index set `T ⊆ ℓ²(I)`, leaving the measurability of `S` implicit. Here `S` is measurable
  (a countable supremum of measurable series).
* `|S| < ∞` almost surely is encoded as: almost surely the family `aₜ + Xₜ` is bounded above
  (`S` is a real supremum, and `S ≥ a_{t₀} + X_{t₀} > −∞` always).
* The constants are explicit: Laplace-transform constant `4`, tail constant `16`, and
  `|E S − Med S| ≤ 4 √(log 2) σ`. The tails and the median bound need `σ > 0`.
-/

namespace EmpiricalProcess.BernoulliProcess

open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Measurability of the sign series -/

/-- The sign series `Xₜ = limUnder (S_N(t))` is measurable for every real sequence `t` (as a
`limUnder` of measurable functions with values in a complete metric space). -/
theorem measurable_signSeries (t : ℕ → ℝ) : Measurable (signSeries t) :=
  (StronglyMeasurable.limUnder (l := (atTop : Filter ℕ)) (f := fun N ↦ partialSignSum t N)
    fun N ↦ (measurable_partialSignSum t N).stronglyMeasurable).measurable

/-! ### Generic limit and tail facts -/

private theorem abs_sup'_sub_sup'_le_sum {τ : Type*} (F : Finset τ) (hF : F.Nonempty)
    (f g : τ → ℝ) : |F.sup' hF f - F.sup' hF g| ≤ ∑ t ∈ F, |f t - g t| := by
  have key : ∀ f g : τ → ℝ, F.sup' hF f ≤ F.sup' hF g + ∑ t ∈ F, |f t - g t| := by
    intro f g
    refine Finset.sup'_le _ _ fun t ht ↦ ?_
    have h1 := Finset.le_sup' g ht
    have h2 : |f t - g t| ≤ ∑ s ∈ F, |f s - g s| :=
      Finset.single_le_sum (f := fun s ↦ |f s - g s|) (fun s _ ↦ abs_nonneg _) ht
    linarith [le_abs_self (f t - g t)]
  rw [abs_le]
  have h1 := key f g
  have h2 := key g f
  simp_rw [abs_sub_comm (g _)] at h2
  constructor <;> linarith

/-- A Laplace-transform bound passes to almost sure limits (Fatou's lemma): if `X_j → Y`
almost surely, `c_j → c₀` and `E exp(λ (X_j − c_j)) ≤ B` for all `j`, then
`exp(λ (Y − c₀))` is integrable with `E exp(λ (Y − c₀)) ≤ B`. -/
private theorem integrable_exp_and_integral_le_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {c : ℕ → ℝ} {c₀ l B : ℝ}
    (hY : AEStronglyMeasurable Y μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ X j ω) atTop (𝓝 (Y ω)))
    (hc : Tendsto c atTop (𝓝 c₀))
    (hint : ∀ j, Integrable (fun ω ↦ exp (l * (X j ω - c j))) μ)
    (hB : ∀ j, ∫ ω, exp (l * (X j ω - c j)) ∂μ ≤ B) :
    Integrable (fun ω ↦ exp (l * (Y ω - c₀))) μ ∧ ∫ ω, exp (l * (Y ω - c₀)) ∂μ ≤ B := by
  have hB0 : 0 ≤ B := (integral_nonneg fun _ ↦ (exp_pos _).le).trans (hB 0)
  set g : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ ENNReal.ofReal (exp (l * (X j ω - c j))) with hg
  have hgm : ∀ j, AEMeasurable (g j) μ := fun j ↦ (hint j).aemeasurable.ennreal_ofReal
  have hglim : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ g j ω) atTop
      (𝓝 (ENNReal.ofReal (exp (l * (Y ω - c₀))))) := by
    filter_upwards [hlim] with ω hω
    exact ENNReal.tendsto_ofReal ((continuous_exp.tendsto _).comp ((hω.sub hc).const_mul l))
  have hlint : ∫⁻ ω, ENNReal.ofReal (exp (l * (Y ω - c₀))) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ ω, ENNReal.ofReal (exp (l * (Y ω - c₀))) ∂μ
        = ∫⁻ ω, liminf (fun j ↦ g j ω) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hglim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ liminf (fun j ↦ ∫⁻ ω, g j ω ∂μ) atTop := lintegral_liminf_le' hgm
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun j ↦ ?_).frequently
          simp only [hg]
          rw [← ofReal_integral_eq_lintegral_ofReal (hint j)
            (ae_of_all _ fun _ ↦ (exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal (hB j)
  have hmeas : AEStronglyMeasurable (fun ω ↦ exp (l * (Y ω - c₀))) μ :=
    continuous_exp.comp_aestronglyMeasurable
      ((hY.sub aestronglyMeasurable_const).const_mul l)
  have hI : Integrable (fun ω ↦ exp (l * (Y ω - c₀))) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (exp_pos _).le) hmeas]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hlint

/-- Chernoff's bound from a sub-Gaussian Laplace transform: if
`E exp(λ (X − c)) ≤ exp(4 λ² σ²)` for all `λ` (`σ > 0`), then
`P(X ≥ c + u) ≤ exp(−u²/(16 σ²))` for `u ≥ 0`. -/
private theorem measureReal_add_le_of_laplace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hL : ∀ l : ℝ, Integrable (fun ω ↦ exp (l * (X ω - c))) μ ∧
      ∫ ω, exp (l * (X ω - c)) ∂μ ≤ exp (4 * l ^ 2 * σ ^ 2)) :
    μ.real {ω | c + u ≤ X ω} ≤ exp (-u ^ 2 / (16 * σ ^ 2)) := by
  set t := u / (8 * σ ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have h := measure_ge_le_exp_mul_mgf (X := fun ω ↦ X ω - c) (μ := μ) u ht0 (hL t).1
  have hset : {ω | c + u ≤ X ω} = {ω | u ≤ X ω - c} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  refine h.trans ?_
  simp only [mgf]
  calc exp (-t * u) * ∫ ω, exp (t * (X ω - c)) ∂μ ≤ exp (-t * u) * exp (4 * t ^ 2 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left (hL t).2 (exp_pos _).le
    _ = exp (-u ^ 2 / (16 * σ ^ 2)) := by
        rw [← exp_add]
        congr 1
        rw [ht]
        field_simp
        ring

/-- The lower tail: `P(X ≤ c − u) ≤ exp(−u²/(16 σ²))` under the same Laplace bound. -/
private theorem measureReal_le_sub_of_laplace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hL : ∀ l : ℝ, Integrable (fun ω ↦ exp (l * (X ω - c))) μ ∧
      ∫ ω, exp (l * (X ω - c)) ∂μ ≤ exp (4 * l ^ 2 * σ ^ 2)) :
    μ.real {ω | X ω ≤ c - u} ≤ exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have hL' : ∀ l : ℝ, Integrable (fun ω ↦ exp (l * (-X ω - -c))) μ ∧
      ∫ ω, exp (l * (-X ω - -c)) ∂μ ≤ exp (4 * l ^ 2 * σ ^ 2) := by
    intro l
    have he : ∀ ω, l * (-X ω - -c) = -l * (X ω - c) := fun ω ↦ by ring
    simp_rw [he]
    have := hL (-l)
    rwa [neg_sq] at this
  have h := measureReal_add_le_of_laplace (X := fun ω ↦ -X ω) (c := -c) hσ hu hL'
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- If `1/2 ≤ exp(−u²/(16 σ²))` and `u ≥ 0`, then `u ≤ √(16 σ² log 2)`. -/
private theorem le_sqrt_of_half_le_exp {u σ : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (h : 1 / 2 ≤ exp (-u ^ 2 / (16 * σ ^ 2))) : u ≤ √(16 * σ ^ 2 * Real.log 2) := by
  have hl := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1 / 2)).2 h
  rw [one_div, Real.log_inv] at hl
  have h16 : 0 < 16 * σ ^ 2 := by positivity
  have hsq : u ^ 2 ≤ 16 * σ ^ 2 * Real.log 2 := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ h16] at hl
    linarith
  calc u = √(u ^ 2) := (Real.sqrt_sq hu).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

/-! ### A finite family -/

section Finite

variable {τ : Type*}

/-- `S_F = max_{t ∈ F} (aₜ + Xₜ)` with `Xₜ = ∑ᵢ yₜᵢ εᵢ` the sign series. -/
noncomputable def seriesShiftedMax (a : τ → ℝ) (y : τ → ℕ → ℝ) (F : Finset τ) (hF : F.Nonempty)
    (ω : ℕ → Bool) : ℝ :=
  F.sup' hF fun t ↦ a t + signSeries (y t) ω

theorem measurable_seriesShiftedMax (a : τ → ℝ) (y : τ → ℕ → ℝ) (F : Finset τ)
    (hF : F.Nonempty) : Measurable (seriesShiftedMax a y F hF) := by
  have h := Finset.measurable_sup' hF (f := fun t ω ↦ a t + signSeries (y t) ω) fun t _ ↦
    measurable_const.add (measurable_signSeries (y t))
  convert h using 1
  funext ω
  rw [Finset.sup'_apply]
  rfl

theorem integrable_seriesShiftedMax (a : τ → ℝ) (y : τ → ℕ → ℝ) (F : Finset τ)
    (hF : F.Nonempty) (hy2 : ∀ t ∈ F, Summable fun i ↦ y t i ^ 2) :
    Integrable (seriesShiftedMax a y F hF) signSeqMeasure := by
  refine Integrable.mono' (g := fun ω ↦ ∑ t ∈ F, |a t + signSeries (y t) ω|)
    (integrable_finsetSum _ fun t ht ↦
      ((integrable_const (a t)).add (integrable_signSeries (hy2 t ht))).abs)
    (measurable_seriesShiftedMax a y F hF).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h := abs_sup'_sub_sup'_le_sum F hF (fun t ↦ a t + signSeries (y t) ω) (fun _ ↦ 0)
  simpa only [seriesShiftedMax, Finset.sup'_const, sub_zero, Real.norm_eq_abs] using h

/-- The truncation `S_{F,N}` is the finite-dimensional shifted supremum at the first `N`
signs. -/
private theorem sup'_partialSignSum_eq (a : τ → ℝ) (y : τ → ℕ → ℝ) (F : Finset τ)
    (hF : F.Nonempty) (N : ℕ) (ω : ℕ → Bool) :
    F.sup' hF (fun t ↦ a t + partialSignSum (y t) N ω) =
      bernoulliShiftedSup F hF a (fun t ↦ seqTrunc N (y t)) (firstSigns N ω) := by
  simp only [partialSignSum_eq, bernoulliShiftedSup]

/-- **Theorem 2.5** of [BL14] (p. 1176), Laplace-transform form with constant `4`, for a finite
family on the coordinate set `ℕ`: if `y_t ∈ ℓ²(ℕ)` with `‖y_t‖₂ ≤ σ` on the finite nonempty
`F`, then `S_F = max_{t ∈ F} (aₜ + Xₜ)` satisfies `E exp(λ (S_F − E S_F)) ≤ exp(4 λ² σ²)`
(and the left side is the integral of an integrable function). -/
theorem integral_exp_mul_sup'_signSeries_sub_le (a : τ → ℝ) (y : τ → ℕ → ℝ) (F : Finset τ)
    (hF : F.Nonempty) {σ : ℝ} (hy2 : ∀ t ∈ F, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t ∈ F, ∑' i, y t i ^ 2 ≤ σ ^ 2) (l : ℝ) :
    Integrable (fun ω ↦ exp (l * (seriesShiftedMax a y F hF ω -
        ∫ ω', seriesShiftedMax a y F hF ω' ∂signSeqMeasure))) signSeqMeasure ∧
      ∫ ω, exp (l * (seriesShiftedMax a y F hF ω -
        ∫ ω', seriesShiftedMax a y F hF ω' ∂signSeqMeasure)) ∂signSeqMeasure ≤
        exp (4 * l ^ 2 * σ ^ 2) := by
  set SF := seriesShiftedMax a y F hF with hSF
  set SN : ℕ → (ℕ → Bool) → ℝ :=
    fun N ω ↦ F.sup' hF (fun t ↦ a t + partialSignSum (y t) N ω) with hSN
  set B : (N : ℕ) → (Fin N → Bool) → ℝ := fun N ↦ bernoulliShiftedSup F hF a
    (fun t ↦ seqTrunc N (y t)) with hB
  have hSNB : ∀ N, SN N = fun ω ↦ B N (firstSigns N ω) := fun N ↦ funext fun ω ↦
    sup'_partialSignSum_eq a y F hF N ω
  have hEN : ∀ N, ∫ ω, SN N ω ∂signSeqMeasure = fintypeAvg (B N) := fun N ↦ by
    rw [hSNB N, integral_comp_firstSigns N (B N)]
  -- almost sure convergence
  have hae : ∀ᵐ ω ∂signSeqMeasure, Tendsto (fun N ↦ SN N ω) atTop (𝓝 (SF ω)) := by
    have hall : ∀ᵐ ω ∂signSeqMeasure, ∀ t ∈ F,
        Tendsto (fun N ↦ partialSignSum (y t) N ω) atTop (𝓝 (signSeries (y t) ω)) :=
      (Filter.eventually_all_finset F).2 fun t ht ↦ ae_tendsto_partialSignSum (hy2 t ht)
    filter_upwards [hall] with ω hω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun N ↦ ∑ t ∈ F, |partialSignSum (y t) N ω - signSeries (y t) ω|)
        atTop (𝓝 0) := by
      have := tendsto_finsetSum F fun t ht ↦
        ((continuous_abs.tendsto 0).comp (tendsto_sub_nhds_zero_iff.2 (hω t ht)))
      simpa only [Function.comp_def, abs_zero, sum_const_zero] using this
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hb
    rw [Real.norm_eq_abs]
    have h := abs_sup'_sub_sup'_le_sum F hF (fun t ↦ a t + partialSignSum (y t) N ω)
      (fun t ↦ a t + signSeries (y t) ω)
    simpa only [hSN, hSF, seriesShiftedMax, add_sub_add_left_eq_sub] using h
  -- convergence of the means
  have hSNint : ∀ N, Integrable (SN N) signSeqMeasure := fun N ↦ by
    rw [hSNB N]; exact integrable_comp_firstSigns N (B N)
  have hSFint := integrable_seriesShiftedMax a y F hF hy2
  have hmean : Tendsto (fun N ↦ ∫ ω, SN N ω ∂signSeqMeasure) atTop
      (𝓝 (∫ ω, SF ω ∂signSeqMeasure)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : Tendsto (fun N ↦ ∑ t ∈ F, √(tailSq (y t) N)) atTop (𝓝 0) := by
      have := tendsto_finsetSum F fun t ht ↦
        ((Real.continuous_sqrt.tendsto 0).comp (tendsto_tailSq (hy2 t ht)))
      simpa only [Function.comp_def, Real.sqrt_zero, sum_const_zero] using this
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbound
    rw [Real.norm_eq_abs, ← integral_sub (hSNint N) hSFint]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |SN N ω - SF ω| ∂signSeqMeasure
        ≤ ∫ ω, ∑ t ∈ F, |signSeries (y t) ω - partialSignSum (y t) N ω| ∂signSeqMeasure := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_finsetSum _ fun t ht ↦
              ((integrable_signSeries (hy2 t ht)).sub (integrable_partialSignSum _ N)).abs)
            (ae_of_all _ fun ω ↦ ?_)
          have h := abs_sup'_sub_sup'_le_sum F hF (fun t ↦ a t + partialSignSum (y t) N ω)
            (fun t ↦ a t + signSeries (y t) ω)
          simp only [add_sub_add_left_eq_sub] at h
          simp_rw [abs_sub_comm (partialSignSum _ N ω)] at h
          exact h
      _ = ∑ t ∈ F, ∫ ω, |signSeries (y t) ω - partialSignSum (y t) N ω| ∂signSeqMeasure :=
          integral_finsetSum _ fun t ht ↦
            ((integrable_signSeries (hy2 t ht)).sub (integrable_partialSignSum _ N)).abs
      _ ≤ ∑ t ∈ F, √(tailSq (y t) N) :=
          Finset.sum_le_sum fun t ht ↦ integral_abs_signSeries_sub_le (hy2 t ht) N
  -- the truncated Laplace bounds
  have hintN : ∀ N, Integrable (fun ω ↦ exp (l * (SN N ω -
      ∫ ω', SN N ω' ∂signSeqMeasure))) signSeqMeasure := fun N ↦ by
    rw [hEN N, hSNB N]
    exact integrable_comp_firstSigns N (fun e ↦ exp (l * (B N e - fintypeAvg (B N))))
  have hBN : ∀ N, ∫ ω, exp (l * (SN N ω - ∫ ω', SN N ω' ∂signSeqMeasure)) ∂signSeqMeasure ≤
      exp (4 * l ^ 2 * σ ^ 2) := fun N ↦ by
    rw [hEN N, hSNB N]
    simp only
    rw [integral_comp_firstSigns N (fun e ↦ exp (l * (B N e - fintypeAvg (B N))))]
    refine fintypeAvg_exp_mul_shiftedSup_sub_le_four F hF a _ (fun t ht ↦ ?_) l
    rw [show ∑ i, seqTrunc N (y t) i ^ 2 = ∑ i ∈ range N, y t i ^ 2 from
      Fin.sum_univ_eq_sum_range (fun i ↦ y t i ^ 2) N]
    exact ((hy2 t ht).sum_le_tsum _ fun i _ ↦ sq_nonneg _).trans (hyσ t ht)
  exact integrable_exp_and_integral_le_of_tendsto
    (measurable_seriesShiftedMax a y F hF).aestronglyMeasurable hae hmean hintN hBN

end Finite

/-! ### A countable family -/

section Countable

variable {τ : Type*} [Countable τ] [Nonempty τ]

omit [Nonempty τ] in
theorem measurable_seriesShiftedSup (a : τ → ℝ) (y : τ → ℕ → ℝ) :
    Measurable (seriesShiftedSup a y) :=
  Measurable.iSup fun t ↦ measurable_const.add (measurable_signSeries (y t))

/-- The data of the exhaustion: finite families `F_j ↑ τ` with `S_{F_j} ↑ S` almost surely. -/
private theorem exists_exhaustion (a : τ → ℝ) (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω)) :
    ∃ (F : ℕ → Finset τ) (hF : ∀ j, (F j).Nonempty),
      (∀ ω, Monotone fun j ↦ seriesShiftedMax a y (F j) (hF j) ω) ∧
      (∀ᵐ ω ∂signSeqMeasure, ∀ j, seriesShiftedMax a y (F j) (hF j) ω ≤ seriesShiftedSup a y ω) ∧
      ∀ᵐ ω ∂signSeqMeasure, Tendsto (fun j ↦ seriesShiftedMax a y (F j) (hF j) ω) atTop
        (𝓝 (seriesShiftedSup a y ω)) := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat τ
  set F : ℕ → Finset τ := fun j ↦ (range (j + 1)).image g with hFdef
  have hFne : ∀ j, (F j).Nonempty := fun j ↦ (Finset.nonempty_range_add_one).image g
  have hFmono : Monotone F := fun j j' hjj' ↦
    Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
  have hmono : ∀ ω, Monotone fun j ↦ seriesShiftedMax a y (F j) (hFne j) ω :=
    fun ω j j' hjj' ↦ Finset.sup'_mono _ (hFmono hjj') _
  have hle : ∀ᵐ ω ∂signSeqMeasure, ∀ j,
      seriesShiftedMax a y (F j) (hFne j) ω ≤ seriesShiftedSup a y ω := by
    filter_upwards [hbdd] with ω hω j
    exact Finset.sup'_le _ _ fun t _ ↦ le_ciSup hω t
  refine ⟨F, hFne, hmono, hle, ?_⟩
  filter_upwards [hbdd, hle] with ω hω hleω
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦
    Eventually.of_forall fun j ↦ (hleω j).trans_lt hb⟩
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (f := fun t ↦ a t + signSeries (y t) ω) hb
  obtain ⟨j, rfl⟩ := hg t
  refine (eventually_ge_atTop j).mono fun j' hj' ↦ ht.trans_le ?_
  refine (Finset.le_sup' (fun t ↦ a t + signSeries (y t) ω)
    (Finset.mem_image_of_mem g (Finset.self_mem_range_succ j))).trans ?_
  exact hmono ω hj'

/-- **Theorem 2.5** of [BL14] (p. 1176), integrability: for a countable family with
`y_t ∈ ℓ²(ℕ)`, `‖y_t‖₂ ≤ σ`, and `S = sup_t (aₜ + Xₜ)` almost surely finite, `E|S| < ∞`. -/
theorem integrable_seriesShiftedSup (a : τ → ℝ) (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω))
    {σ : ℝ} (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2) (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    Integrable (seriesShiftedSup a y) signSeqMeasure := by
  obtain ⟨F, hF, hmono, hle, hlim⟩ := exists_exhaustion a y hbdd
  set S := seriesShiftedSup a y with hS
  set SF : ℕ → (ℕ → Bool) → ℝ := fun j ↦ seriesShiftedMax a y (F j) (hF j) with hSF
  set σ' := |σ| + 1 with hσ'
  have hσ'0 : 0 < σ' := by positivity
  have hyσ' : ∀ t, ∑' i, y t i ^ 2 ≤ σ' ^ 2 := fun t ↦ (hyσ t).trans (by
    rw [← sq_abs σ]; nlinarith [abs_nonneg σ])
  have hSFint : ∀ j, Integrable (SF j) signSeqMeasure := fun j ↦
    integrable_seriesShiftedMax a y (F j) (hF j) fun t _ ↦ hy2 t
  have hLj : ∀ j l, Integrable (fun ω ↦ exp (l * (SF j ω -
      ∫ ω', SF j ω' ∂signSeqMeasure))) signSeqMeasure ∧
      ∫ ω, exp (l * (SF j ω - ∫ ω', SF j ω' ∂signSeqMeasure)) ∂signSeqMeasure ≤
        exp (4 * l ^ 2 * σ' ^ 2) := fun j l ↦
    integral_exp_mul_sup'_signSeries_sub_le a y (F j) (hF j) (fun t _ ↦ hy2 t)
      (fun t _ ↦ hyσ' t) l
  -- a level `k` with `P(S ≤ k) ≥ 1/2`
  obtain ⟨k, hk⟩ : ∃ k : ℝ, 1 / 2 ≤ signSeqMeasure.real {ω | S ω ≤ k} := by
    set A : ℕ → Set (ℕ → Bool) := fun n ↦ {ω | S ω ≤ n} with hA
    have hAm : Monotone A := fun n n' hnn' ω hω ↦ by
      have hω' : S ω ≤ n := hω
      show S ω ≤ n'
      exact hω'.trans (by exact_mod_cast hnn')
    have hU : (⋃ n, A n) = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (S ω)
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    have h := tendsto_measure_iUnion_atTop (μ := signSeqMeasure) hAm
    rw [hU, measure_univ] at h
    have h' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
    rw [ENNReal.toReal_one] at h'
    obtain ⟨n, hn⟩ := ((tendsto_order.1 h').1 (1 / 2) (by norm_num)).exists
    exact ⟨n, hn.le⟩
  -- uniform bound on the means
  have hmeanle : ∀ j, ∫ ω, SF j ω ∂signSeqMeasure ≤ k + √(16 * σ' ^ 2 * Real.log 2) := by
    intro j
    by_contra hcon
    push Not at hcon
    set u := ∫ ω, SF j ω ∂signSeqMeasure - k with hu
    have hu0 : 0 ≤ u := by
      have := Real.sqrt_nonneg (16 * σ' ^ 2 * Real.log 2); linarith
    have htail := measureReal_le_sub_of_laplace (X := SF j) hσ'0 hu0 (hLj j)
    have hkj : 1 / 2 ≤ signSeqMeasure.real {ω | SF j ω ≤ ∫ ω', SF j ω' ∂signSeqMeasure - u} := by
      rw [show ∫ ω', SF j ω' ∂signSeqMeasure - u = k by rw [hu]; ring]
      refine hk.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      filter_upwards [hle] with ω hω hωS
      exact (hω j).trans hωS
    have := le_sqrt_of_half_le_exp hσ'0 hu0 (hkj.trans htail)
    linarith
  -- Fatou for `S − S_{F_0}`
  have hD0 : ∀ᵐ ω ∂signSeqMeasure, 0 ≤ S ω - SF 0 ω := by
    filter_upwards [hle] with ω hω
    exact sub_nonneg.2 (hω 0)
  have hDm : Measurable fun ω ↦ S ω - SF 0 ω :=
    (measurable_seriesShiftedSup a y).sub (measurable_seriesShiftedMax a y (F 0) (hF 0))
  have hDlint : ∫⁻ ω, ENNReal.ofReal (S ω - SF 0 ω) ∂signSeqMeasure ≤
      ENNReal.ofReal (k + √(16 * σ' ^ 2 * Real.log 2) - ∫ ω, SF 0 ω ∂signSeqMeasure) := by
    calc ∫⁻ ω, ENNReal.ofReal (S ω - SF 0 ω) ∂signSeqMeasure
        = ∫⁻ ω, liminf (fun j ↦ ENNReal.ofReal (SF j ω - SF 0 ω)) atTop ∂signSeqMeasure := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact (ENNReal.tendsto_ofReal (hω.sub tendsto_const_nhds)).liminf_eq.symm
      _ ≤ liminf (fun j ↦ ∫⁻ ω, ENNReal.ofReal (SF j ω - SF 0 ω) ∂signSeqMeasure) atTop :=
          lintegral_liminf_le' fun j ↦ ((hSFint j).sub (hSFint 0)).aemeasurable.ennreal_ofReal
      _ ≤ _ := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun j ↦ ?_).frequently
          have hj := ofReal_integral_eq_lintegral_ofReal ((hSFint j).sub (hSFint 0))
            (ae_of_all _ fun ω ↦ sub_nonneg.2 (hmono ω (Nat.zero_le j)))
          simp only [Pi.sub_apply] at hj
          rw [← hj, integral_sub (hSFint j) (hSFint 0)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hmeanle j])
  have hDint : Integrable (fun ω ↦ S ω - SF 0 ω) signSeqMeasure :=
    ⟨hDm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hD0).2
      (hDlint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine (hDint.add (hSFint 0)).congr (ae_of_all _ fun ω ↦ ?_)
  simp

/-- **Theorem 2.5** of [BL14] (p. 1176), sub-Gaussian Laplace-transform form with constant
`4`, for a countable index family on the coordinate set `ℕ`: if `y_t ∈ ℓ²(ℕ)` with
`‖y_t‖₂ ≤ σ` for all `t` and `S = sup_t (aₜ + ∑ᵢ yₜᵢ εᵢ)` is almost surely finite, then
`E exp(λ (S − E S)) ≤ exp(4 λ² σ²)` for every real `λ` (the integrand is integrable). -/
theorem integral_exp_mul_seriesShiftedSup_sub_le (a : τ → ℝ) (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω))
    {σ : ℝ} (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2) (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2)
    (l : ℝ) :
    Integrable (fun ω ↦ exp (l * (seriesShiftedSup a y ω -
        ∫ ω', seriesShiftedSup a y ω' ∂signSeqMeasure))) signSeqMeasure ∧
      ∫ ω, exp (l * (seriesShiftedSup a y ω -
        ∫ ω', seriesShiftedSup a y ω' ∂signSeqMeasure)) ∂signSeqMeasure ≤
        exp (4 * l ^ 2 * σ ^ 2) := by
  obtain ⟨F, hF, hmono, -, hlim⟩ := exists_exhaustion a y hbdd
  have hSint := integrable_seriesShiftedSup a y hbdd hy2 hyσ
  have hSFint : ∀ j, Integrable (seriesShiftedMax a y (F j) (hF j)) signSeqMeasure := fun j ↦
    integrable_seriesShiftedMax a y (F j) (hF j) fun t _ ↦ hy2 t
  have hmean := integral_tendsto_of_tendsto_of_monotone hSFint hSint
    (ae_of_all _ fun ω ↦ hmono ω) hlim
  exact integrable_exp_and_integral_le_of_tendsto
    (measurable_seriesShiftedSup a y).aestronglyMeasurable hlim hmean
    (fun j ↦ (integral_exp_mul_sup'_signSeries_sub_le a y (F j) (hF j) (fun t _ ↦ hy2 t)
      (fun t _ ↦ hyσ t) l).1)
    (fun j ↦ (integral_exp_mul_sup'_signSeries_sub_le a y (F j) (hF j) (fun t _ ↦ hy2 t)
      (fun t _ ↦ hyσ t) l).2)

/-- The upper mean-centered tail of **Theorem 2.5** of [BL14] (p. 1176) for a countable family
on `ℕ`: `P(S − E S ≥ u) ≤ exp(−u²/(16 σ²))` for `σ > 0`, `u ≥ 0`. -/
theorem measureReal_seriesShiftedSup_sub_ge_le (a : τ → ℝ) (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    signSeqMeasure.real {ω | u ≤ seriesShiftedSup a y ω -
      ∫ ω', seriesShiftedSup a y ω' ∂signSeqMeasure} ≤ exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have h := measureReal_add_le_of_laplace hσ hu
    (integral_exp_mul_seriesShiftedSup_sub_le a y hbdd hy2 hyσ)
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- The lower mean-centered tail of **Theorem 2.5** of [BL14] (p. 1176) for a countable family
on `ℕ`: `P(S − E S ≤ −u) ≤ exp(−u²/(16 σ²))` for `σ > 0`, `u ≥ 0`. -/
theorem measureReal_seriesShiftedSup_sub_le_le (a : τ → ℝ) (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    signSeqMeasure.real {ω | seriesShiftedSup a y ω -
      ∫ ω', seriesShiftedSup a y ω' ∂signSeqMeasure ≤ -u} ≤ exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have h := measureReal_le_sub_of_laplace hσ hu
    (integral_exp_mul_seriesShiftedSup_sub_le a y hbdd hy2 hyσ)
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- **Theorem 2.5** of [BL14] (p. 1176), mean-centered form, for a countable family on `ℕ`:
`P(|S − E S| ≥ u) ≤ 2 exp(−u²/(16 σ²))` for `σ > 0`, `u ≥ 0` (the paper's `L₁` is `16`). -/
theorem measureReal_abs_seriesShiftedSup_sub_ge_le (a : τ → ℝ) (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    signSeqMeasure.real {ω | u ≤ |seriesShiftedSup a y ω -
      ∫ ω', seriesShiftedSup a y ω' ∂signSeqMeasure|} ≤ 2 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  set E := ∫ ω', seriesShiftedSup a y ω' ∂signSeqMeasure
  refine (measureReal_mono (s₂ := {ω | u ≤ seriesShiftedSup a y ω - E} ∪
    {ω | seriesShiftedSup a y ω - E ≤ -u}) fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans ?_)
  · have hω' : u ≤ |seriesShiftedSup a y ω - E| := hω
    rcases le_abs'.1 hω' with h | h
    · exact Or.inr (show seriesShiftedSup a y ω - E ≤ -u by linarith)
    · exact Or.inl h
  · linarith [measureReal_seriesShiftedSup_sub_ge_le a y hbdd hσ hu hy2 hyσ,
      measureReal_seriesShiftedSup_sub_le_le a y hbdd hσ hu hy2 hyσ]

/-- **Theorem 2.5** of [BL14] (p. 1176), `|E S − Med(S)| ≤ L σ` with `L = 4 √(log 2)`, for a
countable family on `ℕ`: every median `m` of `S` satisfies `|m − E S| ≤ √(16 σ² log 2)`. -/
theorem abs_median_sub_integral_seriesShiftedSup_le (a : τ → ℝ) (y : τ → ℕ → ℝ)
    (hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun t ↦ a t + signSeries (y t) ω))
    {σ m : ℝ} (hσ : 0 < σ) (hy2 : ∀ t, Summable fun i ↦ y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2)
    (hmed₁ : 1 / 2 ≤ signSeqMeasure.real {ω | m ≤ seriesShiftedSup a y ω})
    (hmed₂ : 1 / 2 ≤ signSeqMeasure.real {ω | seriesShiftedSup a y ω ≤ m}) :
    |m - ∫ ω, seriesShiftedSup a y ω ∂signSeqMeasure| ≤ √(16 * σ ^ 2 * Real.log 2) := by
  set E := ∫ ω, seriesShiftedSup a y ω ∂signSeqMeasure
  have hL := integral_exp_mul_seriesShiftedSup_sub_le a y hbdd hy2 hyσ
  rw [abs_le]
  constructor
  · by_contra hcon
    push Not at hcon
    have hu0 : 0 ≤ E - m := by
      have := Real.sqrt_nonneg (16 * σ ^ 2 * Real.log 2); linarith
    have htail := measureReal_le_sub_of_laplace (u := E - m) hσ hu0 hL
    rw [show E - (E - m) = m by ring] at htail
    have := le_sqrt_of_half_le_exp hσ hu0 (hmed₂.trans htail)
    linarith
  · by_contra hcon
    push Not at hcon
    have hu0 : 0 ≤ m - E := by
      have := Real.sqrt_nonneg (16 * σ ^ 2 * Real.log 2); linarith
    have htail := measureReal_add_le_of_laplace (u := m - E) hσ hu0 hL
    rw [show E + (m - E) = m by ring] at htail
    have := le_sqrt_of_half_le_exp hσ hu0 (hmed₁.trans htail)
    linarith

end Countable

/-! ### Non-vacuity -/

/-- Non-vacuity of `integral_exp_mul_seriesShiftedSup_sub_le` for an infinite family whose
supremum is attained nowhere: `τ = ℕ`, `aₖ = −1/(k + 1)`, `yₖ = e₀ = (1, 0, 0, …)`, so that
`S = sup_k (−1/(k + 1) + ε₀) = ε₀` takes both values `±1`; all hypotheses are discharged
(`σ = 1`), `E S = 0`, and the theorem gives `E exp(λ S) ≤ exp(4 λ²)` at `λ = 1`. -/
theorem seriesShiftedSup_harmonic_laplace :
    (∀ ω, seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ ↦ Pi.single 0 1) ω =
      boolSign (ω 0)) ∧
    ∫ ω, seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ ↦ Pi.single 0 1) ω
      ∂signSeqMeasure = 0 ∧
    ∫ ω, exp (1 * (seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ ↦ Pi.single 0 1) ω -
      ∫ ω', seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ ↦ Pi.single 0 1) ω'
        ∂signSeqMeasure)) ∂signSeqMeasure ≤ exp (4 * 1 ^ 2 * 1 ^ 2) := by
  have hS : ∀ ω, seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ ↦ Pi.single 0 1) ω =
      boolSign (ω 0) := by
    intro ω
    have := (bernoulliShiftedISup_harmonic_eq (firstSigns 1 ω)).1
    simp only [seriesShiftedSup, signSeries_single_zero]
    rw [show (fun k : ℕ ↦ -1 / ((k : ℝ) + 1) + boolSign (ω 0)) =
      fun k : ℕ ↦ -1 / ((k : ℝ) + 1) + bernoulliProc (fun _ ↦ (1 : ℝ)) (firstSigns 1 ω) by
        funext k; simp [bernoulliProc, firstSigns]]
    rw [← bernoulliShiftedISup, this]
    simp [firstSigns]
  have hE : ∫ ω, seriesShiftedSup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ ↦ Pi.single 0 1) ω
      ∂signSeqMeasure = 0 := by
    simp_rw [hS]
    have h : ∫ ω, boolSign (ω 0) ∂signSeqMeasure =
        fintypeAvg (fun e : Fin 1 → Bool ↦ boolSign (e 0)) :=
      integral_comp_firstSigns 1 (fun e ↦ boolSign (e 0))
    rw [h, fintypeAvg_fin_one boolSign]
    simp
  have hbdd : ∀ᵐ ω ∂signSeqMeasure, BddAbove (Set.range fun k : ℕ ↦
      -1 / ((k : ℝ) + 1) + signSeries (Pi.single 0 1) ω) := ae_of_all _ fun ω ↦
    ⟨boolSign (ω 0), by
      rintro _ ⟨k, rfl⟩
      show -1 / ((k : ℝ) + 1) + signSeries (Pi.single 0 1) ω ≤ boolSign (ω 0)
      rw [signSeries_single_zero]
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      rw [neg_div]; linarith⟩
  have hsum : Summable fun i ↦ (Pi.single 0 1 : ℕ → ℝ) i ^ 2 := by
    refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
    simp [Finset.mem_singleton.not.1 hi]
  have hnorm : ∑' i, (Pi.single 0 1 : ℕ → ℝ) i ^ 2 ≤ 1 ^ 2 := by
    rw [tsum_eq_single 0 fun i hi ↦ by simp [hi]]
    simp
  exact ⟨hS, hE, (integral_exp_mul_seriesShiftedSup_sub_le (fun k : ℕ ↦ -1 / ((k : ℝ) + 1))
    (fun _ ↦ Pi.single 0 1) hbdd (fun _ ↦ hsum) (fun _ ↦ hnorm) 1).2⟩

end EmpiricalProcess.BernoulliProcess
