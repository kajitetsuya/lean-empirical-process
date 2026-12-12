/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Bases

/-!
# Posterior modes for Gaussian priors (§3.4.3.2, Lemma 3.4.8)

van der Vaart and Wellner (2023), §3.4.3.2 "Posterior Mode for Gaussian Priors" and
Lemma 3.4.8 (pp. 438–440). Let `μ` be a prior on a normed space `Θ` and `M : Θ → ℝ` a continuous
(log-likelihood) function. The posterior is `Ψ(B) = ∫_B e^M dμ / ∫ e^M dμ`; an *`ε`-mode* is a
point `θ_ε` maximizing `θ ↦ Ψ(B(θ, ε))` over `Θ`. Lemma 3.4.8 asserts that, for a centered
Gaussian prior on a separable Banach space with reproducing kernel Hilbert space `H`, if
`M(θ) ≤ M̄ + ‖θ‖²/(10σ²)` then every sequence of `εₘ`-modes with `εₘ → 0` is relatively compact
and every limit point maximizes the penalized criterion `θ ↦ M(θ) − ½‖θ‖²_H` over `H`.

## Formulation

The proof uses the Gaussian prior only through the following properties of the pair
`(μ, H)`, collected in `IsDecenteringPair μ H nH σ` (`nH` is the RKHS norm on `H`):

* `small_ball_pos`: `μ(B(0, ε)) > 0` for `ε > 0`;
* `lower`: the first inequality of (3.4.9), `inf {½‖h‖²_H : h ∈ H, ‖h − θ‖ < ε} ≤
  log (μ(B(0, ε)) / μ(B(θ, ε)))`, in the weaker form with the closed ball and an arbitrary
  slack `η > 0` (implied by the book's inequality);
* `upper`: the second inequality of (3.4.9), `μ(B(θ, ε)) ≥ e^{−½‖θ‖²_H} μ(B(0, ε))` for `θ ∈ H`;
* `norm_le`: `‖h‖ ≤ σ ‖h‖_H` for `h ∈ H` (p. 440, with `σ = σ(μ)` defined on p. 439);
* `isCompact_ball`: the balls `{h ∈ H : ‖h‖_H ≤ r}` are compact in `Θ` (the book's
  "precompactness of the RKHS unit ball" with the lower semicontinuity of Problem 3.4.11).

For a centered Gaussian Borel measure on a separable Banach space these are standard facts not
proved in the book: the decentering inequalities (3.4.9) (Ghosal and van der Vaart (2017),
Lemmas I.27 and I.28, cited on p. 439), the compactness of the RKHS unit ball in `Θ`,
`‖h‖ ≤ σ(μ)‖h‖_H` (used on p. 440), and that `0` lies in the support of `μ`. They enter here
as the hypothesis `IsDecenteringPair`, which is a property of `(μ, H)` and not a further
assumption on `M`.

## Main results

* `isCompact_closure_range_of_isBallMode`: **Lemma 3.4.8**, first assertion (relative
  compactness of the modes).
* `isMaxOn_of_tendsto_isBallMode`, `isMaxOn_of_mapClusterPt_isBallMode`: **Lemma 3.4.8**, second
  assertion: every limit (cluster) point `θ̄` lies in `H` and maximizes `M(θ) − ½‖θ‖²_H` over `H`.
* `posterior_mode_lemma`: the book's form, with the normalized posterior `Ψ` (assumption
  `0 < ∫ e^M dμ < ∞`) and the growth constant `1/10`.

## Generality relative to the book

* The growth condition `M(θ) ≤ M̄ + ‖θ‖²/(10σ²)` is weakened to `M(θ) ≤ M̄ + κ‖θ‖²/σ²` for any
  `κ < 1/2`.
* Modes are taken for the unnormalized posterior `e^M dμ`, which has the same modes as `Ψ`
  (`isBallMode_smul_iff`); the integrability `0 < ∫ e^M dμ < ∞` is then not needed (the growth
  condition makes the posterior mass of every ball finite).
* `Θ` is any normed group with a finite Borel measure satisfying `IsDecenteringPair`; completeness
  is used only for the relative compactness, and separability and Gaussianity are not used
  beyond the hypotheses.
* The second assertion for a convergent sequence of modes (`isMaxOn_of_tendsto_isBallMode`,
  `isMaxOn_of_mapClusterPt_isBallMode`) does not use the growth condition on `M` at all; it is
  needed only for the relative compactness.
* The book uses that the infimum in (3.4.9) is attained (Problem 3.4.12) and remarks that this is
  not needed; the proof here uses near-minimizers.

The existence of `ε`-modes is not asserted (as in the book). A non-degenerate example with the
standard normal prior on `ℝ` is `GaussianPosteriorModeExample.lean`.
-/

namespace EmpiricalProcess.GaussianPosteriorMode

open MeasureTheory Metric Filter Set Topology
open scoped ENNReal

variable {Θ : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- The unnormalized posterior `e^M dμ` (§3.4.3.2, p. 438). -/
noncomputable def postMeasure (μ : Measure Θ) (M : Θ → ℝ) : Measure Θ :=
  μ.withDensity fun θ => ENNReal.ofReal (Real.exp (M θ))

/-- `θ₀` is an `ε`-mode of the measure `ν`: it maximizes `θ ↦ ν(B(θ, ε))` (p. 438). -/
def IsBallMode (ν : Measure Θ) (ε : ℝ) (θ₀ : Θ) : Prop :=
  ∀ θ, ν (ball θ ε) ≤ ν (ball θ₀ ε)

omit [OpensMeasurableSpace Θ] in
/-- Modes are unchanged by a normalizing constant `c ∈ (0, ∞)`. -/
theorem isBallMode_smul_iff (ν : Measure Θ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) (ε : ℝ)
    (θ₀ : Θ) : IsBallMode (c • ν) ε θ₀ ↔ IsBallMode ν ε θ₀ := by
  simp only [IsBallMode, Measure.smul_apply, smul_eq_mul]
  exact forall_congr' fun θ => ENNReal.mul_le_mul_iff_right hc0 hct

/-- The properties of a prior `μ` with "reproducing kernel Hilbert space" `H ⊆ Θ` and norm `nH`
on `H` used in Lemma 3.4.8 (pp. 439–440); for a centered Gaussian Borel measure on a separable
Banach space, its RKHS and `σ = σ(μ)` they hold by the decentering inequalities (3.4.9)
(Ghosal and van der Vaart (2017), Lemmas I.27–I.28, cited on p. 439), the compactness of the
RKHS unit ball in `Θ`, `‖h‖ ≤ σ(μ)‖h‖_H` (p. 440), and `0 ∈ supp μ`. -/
structure IsDecenteringPair (μ : Measure Θ) (H : Set Θ) (nH : Θ → ℝ) (σ : ℝ) : Prop where
  /-- Small balls around `0` have positive mass. -/
  small_ball_pos : ∀ ε, 0 < ε → 0 < μ (ball 0 ε)
  /-- The first inequality of (3.4.9), closed-ball form with slack `η`. -/
  lower : ∀ θ ε, 0 < ε → 0 < μ (ball θ ε) → ∀ η, 0 < η → ∃ h ∈ H, dist h θ ≤ ε ∧
    nH h ^ 2 / 2 ≤ Real.log (μ.real (ball 0 ε) / μ.real (ball θ ε)) + η
  /-- The second inequality of (3.4.9). -/
  upper : ∀ θ ∈ H, ∀ ε, 0 < ε → Real.exp (-(nH θ ^ 2 / 2)) * μ.real (ball 0 ε) ≤ μ.real (ball θ ε)
  /-- `‖h‖ ≤ σ‖h‖_H` (p. 440). -/
  norm_le : ∀ h ∈ H, ‖h‖ ≤ σ * nH h
  /-- Compactness of the RKHS balls in `Θ`. -/
  isCompact_ball : ∀ r, IsCompact {h | h ∈ H ∧ nH h ≤ r}

section Bounds

variable (μ : Measure Θ) {M : Θ → ℝ}

theorem postMeasure_ball_le {θ : Θ} {ε A : ℝ} (hA : ∀ w ∈ ball θ ε, M w ≤ A) :
    postMeasure μ M (ball θ ε) ≤ ENNReal.ofReal (Real.exp A) * μ (ball θ ε) := by
  rw [postMeasure, withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun w hw =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hA w hw))

theorem le_postMeasure_ball (hM : Continuous M) {θ : Θ} {ε B : ℝ}
    (hB : ∀ w ∈ ball θ ε, B ≤ M w) :
    ENNReal.ofReal (Real.exp B) * μ (ball θ ε) ≤ postMeasure μ M (ball θ ε) := by
  rw [postMeasure, withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
  exact setLIntegral_mono (ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp hM).measurable) fun w hw =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hB w hw))

/-- An `ε`-mode has a ball of positive prior mass when `μ(B(0, ε)) > 0`. -/
theorem measure_ball_pos_of_isBallMode (hM : Continuous M) {ε : ℝ} {θ₀ : Θ}
    (h0 : 0 < μ (ball 0 ε)) (hmode : IsBallMode (postMeasure μ M) ε θ₀) :
    0 < μ (ball θ₀ ε) := by
  have hmeas : AEMeasurable (fun θ => ENNReal.ofReal (Real.exp (M θ))) μ :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hM).measurable).aemeasurable
  have hν0 : 0 < postMeasure μ M (ball 0 ε) := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [postMeasure, withDensity_apply_eq_zero' hmeas] at h
    have hset : {x | ENNReal.ofReal (Real.exp (M x)) ≠ 0} = univ :=
      eq_univ_of_forall fun x => by simp [Real.exp_pos]
    rw [hset, univ_inter] at h
    exact h0.ne' h
  refine pos_iff_ne_zero.2 fun h => ?_
  have := withDensity_absolutelyContinuous μ (fun θ => ENNReal.ofReal (Real.exp (M θ))) h
  exact (hν0.trans_le (hmode 0)).ne' this

/-- The mode inequality in real form: if `M ≤ A` on `B(θ₀, ε)` and `M ≥ B` on `B(θ, ε)`, then
`e^B μ(B(θ, ε)) ≤ e^A μ(B(θ₀, ε))` for an `ε`-mode `θ₀`. -/
theorem exp_mul_measureReal_le [IsFiniteMeasure μ] (hM : Continuous M) {ε A B : ℝ} {θ θ₀ : Θ}
    (hmode : IsBallMode (postMeasure μ M) ε θ₀) (hA : ∀ w ∈ ball θ₀ ε, M w ≤ A)
    (hB : ∀ w ∈ ball θ ε, B ≤ M w) :
    Real.exp B * μ.real (ball θ ε) ≤ Real.exp A * μ.real (ball θ₀ ε) := by
  have h := (le_postMeasure_ball μ hM hB).trans ((hmode θ).trans (postMeasure_ball_le μ hA))
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'

/-- `log (x / y) ≤ A − B` from `e^B x ≤ e^A y`. -/
theorem log_div_le_of_exp_mul_le {x y A B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.exp B * x ≤ Real.exp A * y) : Real.log (x / y) ≤ A - B := by
  rw [Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy, Real.exp_sub,
    div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_comm x (Real.exp B)]

end Bounds

section Main

variable {μ : Measure Θ} [IsFiniteMeasure μ] {H : Set Θ} {nH : Θ → ℝ} {σ : ℝ}
  {M : Θ → ℝ} {ε : ℕ → ℝ} {θ : ℕ → Θ}

/-- The near-minimizers `hₘ ∈ H` of the first inequality of (3.4.9) at the modes `θₘ`. -/
theorem exists_near_minimizers (hD : IsDecenteringPair μ H nH σ) (hM : Continuous M)
    (hε : ∀ m, 0 < ε m) (hmode : ∀ m, IsBallMode (postMeasure μ M) (ε m) (θ m)) :
    ∃ h : ℕ → Θ, ∀ m, h m ∈ H ∧ dist (h m) (θ m) ≤ ε m ∧ 0 < μ.real (ball (θ m) (ε m)) ∧
      nH (h m) ^ 2 / 2 ≤
        Real.log (μ.real (ball 0 (ε m)) / μ.real (ball (θ m) (ε m))) + ε m := by
  have hpos : ∀ m, 0 < μ (ball (θ m) (ε m)) := fun m =>
    measure_ball_pos_of_isBallMode μ hM (hD.small_ball_pos _ (hε m)) (hmode m)
  choose h hh using fun m => hD.lower (θ m) (ε m) (hε m) (hpos m) (ε m) (hε m)
  exact ⟨h, fun m => ⟨(hh m).1, (hh m).2.1,
    ENNReal.toReal_pos (hpos m).ne' (measure_ne_top _ _), (hh m).2.2⟩⟩

omit [OpensMeasurableSpace Θ] [IsFiniteMeasure μ] in
theorem nH_nonneg (hD : IsDecenteringPair μ H nH σ) (hσ : 0 < σ) {h : Θ} (hh : h ∈ H) :
    0 ≤ nH h :=
  (mul_nonneg_iff_of_pos_left hσ).1 ((norm_nonneg h).trans (hD.norm_le h hh))

/-- **Step 1 of the proof of Lemma 3.4.8** (p. 439): the RKHS norms of the near-minimizers at
the modes are eventually bounded. -/
theorem eventually_nH_le (hD : IsDecenteringPair μ H nH σ) (hσ : 0 < σ) (hM : Continuous M)
    {κ Mbar : ℝ} (hκ : κ < 1 / 2) (hMb : ∀ t, M t ≤ Mbar + κ * ‖t‖ ^ 2 / σ ^ 2)
    (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hmode : ∀ m, IsBallMode (postMeasure μ M) (ε m) (θ m)) {h : ℕ → Θ}
    (hh : ∀ m, h m ∈ H ∧ dist (h m) (θ m) ≤ ε m ∧ 0 < μ.real (ball (θ m) (ε m)) ∧
      nH (h m) ^ 2 / 2 ≤
        Real.log (μ.real (ball 0 (ε m)) / μ.real (ball (θ m) (ε m))) + ε m) :
    ∃ R, ∀ᶠ m in atTop, nH (h m) ≤ R := by
  set κ' := max κ 0
  have hκ'0 : 0 ≤ κ' := le_max_right _ _
  have hκ'1 : κ' < 1 / 2 := max_lt hκ (by norm_num)
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.1 hM.continuousAt 1 one_pos
  set C := Mbar - M 0 + 2
  set p := 1 / 2 - κ'
  have hp : 0 < p := by simp only [p]; linarith
  set D := |C| + 4 * κ' / σ + 4 * κ' / σ ^ 2
  refine ⟨max 1 (D / p), ?_⟩
  filter_upwards [hε0.eventually (gt_mem_nhds (lt_min hδ₀ one_pos))] with m hm
  have hm1 : ε m < 1 := hm.trans_le (min_le_right _ _)
  have hmδ : ε m < δ₀ := hm.trans_le (min_le_left _ _)
  obtain ⟨hhH, hhd, hposm, hhI⟩ := hh m
  set a := ‖θ m‖
  set e := ε m
  set X := nH (h m)
  have hX0 : 0 ≤ X := nH_nonneg hD hσ hhH
  -- the mode inequality against `θ = 0`
  set A := Mbar + κ' * ((a + e) / σ) ^ 2
  have hA : ∀ w ∈ ball (θ m) e, M w ≤ A := fun w hw => by
    have hw' : ‖w‖ ≤ a + e := by
      have := norm_le_norm_add_norm_sub' w (θ m)
      rw [mem_ball, dist_eq_norm] at hw
      linarith
    have h1 : ‖w‖ ^ 2 / σ ^ 2 ≤ ((a + e) / σ) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw' 2)
        (sq_nonneg _)
    have h2 : κ * ‖w‖ ^ 2 / σ ^ 2 ≤ κ' * (‖w‖ ^ 2 / σ ^ 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 hκ'0
    linarith [hMb w]
  have hB : ∀ w ∈ ball (0 : Θ) e, M 0 - 1 ≤ M w := fun w hw => by
    have := hcont (hw.trans hmδ)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hcmp := exp_mul_measureReal_le μ hM (hmode m) hA hB
  have h0r : 0 < μ.real (ball 0 e) :=
    ENNReal.toReal_pos (hD.small_ball_pos e (hε m)).ne' (measure_ne_top _ _)
  have hL := log_div_le_of_exp_mul_le h0r hposm hcmp
  have hAdef : A = Mbar + κ' * ((a + e) / σ) ^ 2 := rfl
  -- `‖θₘ‖ + εₘ ≤ σ X + 2`
  have hY : ‖h m‖ ≤ σ * X := hD.norm_le _ hhH
  have hae : a + e ≤ σ * X + 2 := by
    have := norm_le_norm_add_norm_sub' (θ m) (h m)
    rw [← dist_eq_norm, dist_comm] at this
    linarith
  have hq : ((a + e) / σ) ^ 2 ≤ (X + 2 / σ) ^ 2 := by
    have h0 : 0 ≤ (a + e) / σ := div_nonneg (add_nonneg (norm_nonneg _) (hε m).le) hσ.le
    refine pow_le_pow_left₀ h0 ?_ 2
    rw [div_le_iff₀ hσ, add_mul, div_mul_cancel₀ _ hσ.ne']
    linarith
  have hquad : p * X ^ 2 ≤ C + 4 * κ' / σ * X + 4 * κ' / σ ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hq hκ'0
    have hexp : κ' * (X + 2 / σ) ^ 2 = κ' * X ^ 2 + 4 * κ' / σ * X + 4 * κ' / σ ^ 2 := by
      field_simp
      ring
    have hfin : X ^ 2 / 2 ≤ C + κ' * X ^ 2 + 4 * κ' / σ * X + 4 * κ' / σ ^ 2 := by
      simp only [C]
      linarith
    have hpX : p * X ^ 2 = X ^ 2 / 2 - κ' * X ^ 2 := by simp only [p]; ring
    rw [hpX]
    linarith
  rcases le_or_gt X 1 with hX1 | hX1
  · exact hX1.trans (le_max_left _ _)
  · refine le_max_of_le_right ?_
    rw [le_div_iff₀ hp]
    have hCa : C ≤ |C| * X := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) hX1.le)
    have h4 : 4 * κ' / σ ^ 2 ≤ 4 * κ' / σ ^ 2 * X :=
      le_mul_of_one_le_right (by positivity) hX1.le
    have hDdef : D * X = |C| * X + 4 * κ' / σ * X + 4 * κ' / σ ^ 2 * X := by simp only [D]; ring
    have hDX : p * X ^ 2 ≤ D * X := by linarith
    have hXpos : 0 < X := by linarith
    nlinarith

/-- **Lemma 3.4.8** (p. 439), first assertion, in the generality of `IsDecenteringPair` and the
growth condition `M(θ) ≤ M̄ + κ‖θ‖²/σ²` with `κ < 1/2` (the book: `κ = 1/10`): every sequence of
`εₘ`-modes of the posterior `e^M dμ` with `εₘ → 0` is relatively compact in `Θ`. -/
theorem isCompact_closure_range_of_isBallMode [CompleteSpace Θ]
    (hD : IsDecenteringPair μ H nH σ) (hσ : 0 < σ) (hM : Continuous M) {κ Mbar : ℝ}
    (hκ : κ < 1 / 2) (hMb : ∀ t, M t ≤ Mbar + κ * ‖t‖ ^ 2 / σ ^ 2) (hε : ∀ m, 0 < ε m)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hmode : ∀ m, IsBallMode (postMeasure μ M) (ε m) (θ m)) :
    IsCompact (closure (range θ)) := by
  obtain ⟨h, hh⟩ := exists_near_minimizers hD hM hε hmode
  obtain ⟨R, hR⟩ := eventually_nH_le hD hσ hM hκ hMb hε hε0 hmode hh
  have hK := hD.isCompact_ball R
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
  refine TotallyBounded.closure (Metric.totallyBounded_iff.2 fun δ hδ => ?_)
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (δ / 2) (half_pos hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.and (hε0.eventually (gt_mem_nhds (half_pos hδ))))
  refine ⟨t ∪ θ '' Iio N, htf.union ((finite_Iio N).image θ), ?_⟩
  rintro _ ⟨m, rfl⟩
  by_cases hm : m < N
  · exact mem_biUnion (mem_union_right _ (mem_image_of_mem θ hm)) (mem_ball_self hδ)
  · obtain ⟨hKm, hεm⟩ := hN m (not_lt.1 hm)
    obtain ⟨y, hy, hyb⟩ := mem_iUnion₂.1 (hcov ⟨(hh m).1, hKm⟩)
    refine mem_biUnion (mem_union_left _ hy) ?_
    rw [mem_ball] at hyb ⊢
    calc dist (θ m) y ≤ dist (θ m) (h m) + dist (h m) y := dist_triangle _ _ _
      _ < δ := by rw [dist_comm]; linarith [(hh m).2.1]

/-- **Lemma 3.4.8** (p. 439), second assertion, for a convergent sequence of modes: if
`θₘ → θ̄`, then `θ̄ ∈ H` and `θ̄` maximizes `θ ↦ M(θ) − ½‖θ‖²_H` over `H`. Same hypotheses as
`isCompact_closure_range_of_isBallMode` without completeness and without the growth condition
on `M` (continuity of `M` suffices). -/
theorem isMaxOn_of_tendsto_isBallMode (hD : IsDecenteringPair μ H nH σ) (hσ : 0 < σ)
    (hM : Continuous M) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hmode : ∀ m, IsBallMode (postMeasure μ M) (ε m) (θ m)) {θbar : Θ}
    (hlim : Tendsto θ atTop (𝓝 θbar)) :
    θbar ∈ H ∧ ∀ θ' ∈ H, M θ' - nH θ' ^ 2 / 2 ≤ M θbar - nH θbar ^ 2 / 2 := by
  obtain ⟨h, hh⟩ := exists_near_minimizers hD hM hε hmode
  -- `hₘ → θ̄`
  have hhlim : Tendsto h atTop (𝓝 θbar) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) (by simpa using hε0.add hlim)
    exact (dist_triangle _ _ _).trans (add_le_add (hh m).2.1 le_rfl)
  -- the key estimate, for every comparison point and slack
  have key : ∀ θ' ∈ H, ∀ δ, 0 < δ → θbar ∈ H ∧
      nH θbar ^ 2 / 2 ≤ M θbar - M θ' + nH θ' ^ 2 / 2 + 3 * δ := by
    intro θ' hθ' δ hδ
    obtain ⟨ρ₁, hρ₁, hc₁⟩ := Metric.continuousAt_iff.1 hM.continuousAt δ hδ
    obtain ⟨ρ₂, hρ₂, hc₂⟩ := Metric.continuousAt_iff.1 (hM.continuousAt (x := θ')) δ hδ
    set c := M θbar - M θ' + nH θ' ^ 2 / 2 + 3 * δ
    have hev : ∀ᶠ m in atTop, h m ∈ H ∧ nH (h m) ^ 2 / 2 ≤ c := by
      have h1 := hε0.eventually (gt_mem_nhds (lt_min (lt_min hρ₂ (half_pos hρ₁)) hδ))
      have h2 := (tendsto_iff_dist_tendsto_zero.1 hlim).eventually (gt_mem_nhds (half_pos hρ₁))
      filter_upwards [h1, h2] with m hm1 hm2
      have hmρ₂ : ε m < ρ₂ := hm1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hmρ₁ : ε m < ρ₁ / 2 := hm1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hmδ : ε m < δ := hm1.trans_le (min_le_right _ _)
      obtain ⟨hhH, -, hposm, hhI⟩ := hh m
      have hA : ∀ w ∈ ball (θ m) (ε m), M w ≤ M θbar + δ := fun w hw => by
        have : dist w θbar < ρ₁ := by
          have := dist_triangle w (θ m) θbar
          rw [mem_ball] at hw
          linarith
        have := hc₁ this
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hB : ∀ w ∈ ball θ' (ε m), M θ' - δ ≤ M w := fun w hw => by
        have := hc₂ (lt_trans (mem_ball.1 hw) hmρ₂)
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hcmp := exp_mul_measureReal_le μ hM (hmode m) hA hB
      have hup := hD.upper θ' hθ' (ε m) (hε m)
      have hcmp' : Real.exp (M θ' - δ - nH θ' ^ 2 / 2) * μ.real (ball 0 (ε m)) ≤
          Real.exp (M θbar + δ) * μ.real (ball (θ m) (ε m)) := by
        rw [sub_eq_add_neg (M θ' - δ), Real.exp_add, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le).trans hcmp
      have h0r : 0 < μ.real (ball 0 (ε m)) :=
        ENNReal.toReal_pos (hD.small_ball_pos _ (hε m)).ne' (measure_ne_top _ _)
      have hL := log_div_le_of_exp_mul_le h0r hposm hcmp'
      refine ⟨hhH, ?_⟩
      simp only [c]
      linarith
    have hc0 : 0 ≤ c := by
      obtain ⟨m, hm⟩ := hev.exists
      exact (div_nonneg (sq_nonneg _) zero_le_two).trans hm.2
    have hmemK : ∀ᶠ m in atTop, h m ∈ {g | g ∈ H ∧ nH g ≤ Real.sqrt (2 * c)} := by
      filter_upwards [hev] with m hm
      refine ⟨hm.1, Real.le_sqrt_of_sq_le ?_⟩
      linarith [hm.2]
    have hbar := (hD.isCompact_ball _).isClosed.mem_of_tendsto hhlim hmemK
    refine ⟨hbar.1, ?_⟩
    have h0 := nH_nonneg hD hσ hbar.1
    have := pow_le_pow_left₀ h0 hbar.2 2
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  obtain ⟨hh0, -⟩ := hh 0
  refine ⟨(key _ hh0 1 one_pos).1, fun θ' hθ' => ?_⟩
  have : nH θbar ^ 2 / 2 ≤ M θbar - M θ' + nH θ' ^ 2 / 2 :=
    le_of_forall_pos_le_add fun δ hδ => by
      have := (key θ' hθ' (δ / 3) (by positivity)).2
      linarith
  linarith

/-- **Lemma 3.4.8** (p. 439), second assertion: every limit point (cluster point) `θ̄` of a
sequence of `εₘ`-modes lies in `H` and maximizes `θ ↦ M(θ) − ½‖θ‖²_H` over `H`. -/
theorem isMaxOn_of_mapClusterPt_isBallMode (hD : IsDecenteringPair μ H nH σ) (hσ : 0 < σ)
    (hM : Continuous M) (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hmode : ∀ m, IsBallMode (postMeasure μ M) (ε m) (θ m)) {θbar : Θ}
    (hcl : MapClusterPt θbar atTop θ) :
    θbar ∈ H ∧ ∀ θ' ∈ H, M θ' - nH θ' ^ 2 / 2 ≤ M θbar - nH θbar ^ 2 / 2 := by
  obtain ⟨ψ, hψ, hlim⟩ := hcl.tendsto_subseq
  exact isMaxOn_of_tendsto_isBallMode (ε := ε ∘ ψ) (θ := θ ∘ ψ) hD hσ hM (fun m => hε _)
    (hε0.comp hψ.tendsto_atTop) (fun m => hmode _) hlim

/-- **Lemma 3.4.8** (p. 439) in the book's form: for the normalized posterior
`Ψ = (∫ e^M dμ)⁻¹ e^M dμ` with `0 < ∫ e^M dμ < ∞` and `M(θ) ≤ M̄ + ‖θ‖²/(10σ²)`, any sequence of
`εₘ`-modes of `Ψ` with `εₘ ↓ 0` is relatively compact and every limit point lies in `H` and
maximizes `M(θ) − ½‖θ‖²_H` over `H`. The Gaussian facts enter through `IsDecenteringPair`. -/
theorem posterior_mode_lemma [CompleteSpace Θ] (hD : IsDecenteringPair μ H nH σ) (hσ : 0 < σ)
    (hM : Continuous M) {Mbar : ℝ} (hMb : ∀ t, M t ≤ Mbar + ‖t‖ ^ 2 / (10 * σ ^ 2))
    (hint0 : 0 < postMeasure μ M univ) (hint : postMeasure μ M univ ≠ ∞)
    (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hmode : ∀ m, IsBallMode ((postMeasure μ M univ)⁻¹ • postMeasure μ M) (ε m) (θ m)) :
    IsCompact (closure (range θ)) ∧ ∀ θbar, MapClusterPt θbar atTop θ →
      θbar ∈ H ∧ ∀ θ' ∈ H, M θ' - nH θ' ^ 2 / 2 ≤ M θbar - nH θbar ^ 2 / 2 := by
  have hmode' : ∀ m, IsBallMode (postMeasure μ M) (ε m) (θ m) := fun m =>
    (isBallMode_smul_iff _ (ENNReal.inv_ne_zero.2 hint) (ENNReal.inv_ne_top.2 hint0.ne') _ _).1
      (hmode m)
  have hMb' : ∀ t, M t ≤ Mbar + (1 / 10) * ‖t‖ ^ 2 / σ ^ 2 := fun t => by
    have := hMb t
    rw [show ‖t‖ ^ 2 / (10 * σ ^ 2) = 1 / 10 * ‖t‖ ^ 2 / σ ^ 2 by field_simp] at this
    exact this
  exact ⟨isCompact_closure_range_of_isBallMode hD hσ hM (by norm_num) hMb' hε hε0 hmode',
    fun θbar hcl => isMaxOn_of_mapClusterPt_isBallMode hD hσ hM hε hε0 hmode' hcl⟩

end Main

end EmpiricalProcess.GaussianPosteriorMode
