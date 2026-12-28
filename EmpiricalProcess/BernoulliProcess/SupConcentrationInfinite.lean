/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.SupConcentrationLaplaceFour

/-!
# Bernoulli concentration for an arbitrary index family

Theorem 2.5 (p. 1176) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

for an arbitrary, possibly infinite (even uncountable), index family `T`: for shifts `aₜ` and
vectors `y_t ∈ ℝⁿ` (`t ∈ T`, `T` nonempty) with `‖y_t‖₂ ≤ σ` for all `t`, and
`S = sup_{t ∈ T} (aₜ + ∑ᵢ yₜᵢ εᵢ)` finite at every sign vector (the paper's `|S| < ∞` almost
surely; on `{−1, 1}ⁿ` every point has positive probability),

* `P(|S − m| ≥ u) ≤ 4 exp(−u²/(16 σ²))` for every median `m` of `S` (the paper's median form,
  with its constant);
* `E exp(λ (S − E S)) ≤ exp(4 λ² σ²)` for every real `λ`, hence
  `P(S − E S ≥ u), P(S − E S ≤ −u) ≤ exp(−u²/(16 σ²))` (the paper's mean-centered form with
  `L = 16`);
* `|E S − m| ≤ √(16 σ² log 2)` (the paper's `|E S − Med(S)| ≤ L σ`).

## Route

On the finite cube the supremum is a uniform limit of maxima over finite subfamilies: for
every `δ > 0` there is a finite nonempty `F ⊆ T` with `S − δ < S_F ≤ S` at every sign vector
(`exists_finset_bernoulliShiftedSup_approx`; pick a `δ`-maximizer for each of the `2ⁿ` sign
vectors). The finite results (`fintypeAvg_exp_mul_fintypeAvg_exp_neg_shiftedSup_le_four`,
`fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le`) applied to `S_F` hold for `S` up to a
factor `exp(2 |λ| δ)`, respectively with `u − δ` in place of `u`, and `δ → 0` removes the slack.

## Main declarations

* `bernoulliShiftedISup`: `S(ε) = sup_{t ∈ T} (aₜ + ∑ᵢ yₜᵢ εᵢ)` for an index type `T`.
* `exists_finset_bernoulliShiftedSup_approx`: the uniform approximation by finite subfamilies.
* `fintypeAvg_exp_mul_bernoulliShiftedISup_sub_le`: **Theorem 2.5**, Laplace-transform form.
* `fintypeAvg_ite_bernoulliShiftedISup_sub_ge_le`, `fintypeAvg_ite_bernoulliShiftedISup_sub_le_le`:
  the mean-centered tails.
* `fintypeAvg_ite_bernoulliShiftedISup_le_mul_ge_le`:
  `P(S ≤ k) · P(S ≥ k + u) ≤ exp(−u²/(16 σ²))`.
* `fintypeAvg_ite_abs_bernoulliShiftedISup_sub_median_le`: **Theorem 2.5**, median form.
* `abs_median_sub_fintypeAvg_bernoulliShiftedISup_le`: `|m − E S| ≤ √(16 σ² log 2)`.
* `bernoulliShiftedISup_harmonic_eq`, `fintypeAvg_ite_abs_bernoulliShiftedISup_harmonic`:
  non-vacuity for `T = ℕ`, `aₖ = −1/(k + 1)`, `yₖ = (1)`, where `S = ε₀` and the supremum is
  attained at no `k`.

## Deviations from [BL14]

* The coordinate set is `Fin n` (the paper allows a countable `I` with `T ⊆ ℓ²(I)`); the
  constants do not depend on `n` or `T`. The median form for a countable family on the
  coordinate set `ℕ` (series under the infinite product of sign laws) is in
  `EmpiricalProcess.BernoulliProcess.Series`; the mean-centered and Laplace forms for an
  infinite coordinate set are not formalized.
* `σ` is any bound with `‖y_t‖₂ ≤ σ` for all `t` (the paper's `σ = sup_t ‖t‖₂`), and `σ > 0`
  is assumed in the tail bounds; `u ≥ 0` in place of `u > 0`.
* A median is any `m` with `P(S ≥ m) ≥ 1/2` and `P(S ≤ m) ≥ 1/2`.
-/

namespace EmpiricalProcess.BernoulliProcess

open Finset Real Filter Topology

section Infinite

variable {n : ℕ} {τ : Type*}

/-- `S(e) = sup_{t ∈ τ} (aₜ + ∑ᵢ y_{t,i} εᵢ)`, the supremum of a shifted Bernoulli process over
an arbitrary index type `τ`, at the sign vector `e` (a real `iSup`: meaningful when the family is
bounded above and `τ` is nonempty). -/
noncomputable def bernoulliShiftedISup (a : τ → ℝ) (y : τ → Fin n → ℝ) (e : Fin n → Bool) :
    ℝ :=
  ⨆ t, a t + bernoulliProc (y t) e

/-- On the finite cube the supremum over `τ` is a uniform limit of maxima over finite
subfamilies: for `δ > 0` there is a finite nonempty `F` with `S − δ < S_F ≤ S` everywhere. -/
theorem exists_finset_bernoulliShiftedSup_approx [Nonempty τ] (a : τ → ℝ)
    (y : τ → Fin n → ℝ)
    (hbdd : ∀ e, BddAbove (Set.range fun t ↦ a t + bernoulliProc (y t) e)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (F : Finset τ) (hF : F.Nonempty), ∀ e,
      bernoulliShiftedISup a y e - δ < bernoulliShiftedSup F hF a y e ∧
        bernoulliShiftedSup F hF a y e ≤ bernoulliShiftedISup a y e := by
  classical
  have hex : ∀ e, ∃ t, bernoulliShiftedISup a y e - δ < a t + bernoulliProc (y t) e :=
    fun e ↦ exists_lt_of_lt_ciSup (sub_lt_self _ hδ)
  choose t ht using hex
  refine ⟨univ.image t, univ_nonempty.image t, fun e ↦ ⟨?_, ?_⟩⟩
  · exact (ht e).trans_le (Finset.le_sup' (fun s ↦ a s + bernoulliProc (y s) e)
      (mem_image_of_mem t (mem_univ e)))
  · exact Finset.sup'_le _ _ fun s _ ↦ le_ciSup (hbdd e) s

/-- Removing a vanishing multiplicative slack: if `A ≤ exp(c δ) C` for every `δ > 0`, then
`A ≤ C`. -/
private theorem le_of_forall_pos_le_exp_mul {A C c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → A ≤ exp (c * δ) * C) : A ≤ C := by
  have ht : Tendsto (fun δ : ℝ ↦ exp (c * δ) * C) (𝓝[>] 0) (𝓝 C) := by
    have hc : Continuous fun δ : ℝ ↦ exp (c * δ) * C := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ ↦ h δ hδ)

/-- The symmetric Laplace bound for an arbitrary family: if `‖y_t‖₂ ≤ σ` for all `t`, then
`E exp(μ S) · E exp(−μ S) ≤ exp(4 μ² σ²)`. -/
theorem fintypeAvg_exp_mul_fintypeAvg_exp_neg_bernoulliShiftedISup_le [Nonempty τ]
    (a : τ → ℝ) (y : τ → Fin n → ℝ)
    (hbdd : ∀ e, BddAbove (Set.range fun t ↦ a t + bernoulliProc (y t) e)) {σ : ℝ}
    (hy : ∀ t, ∑ i, y t i ^ 2 ≤ σ ^ 2) (μ : ℝ) :
    fintypeAvg (fun e ↦ exp (μ * bernoulliShiftedISup a y e)) *
      fintypeAvg (fun e ↦ exp (-(μ * bernoulliShiftedISup a y e))) ≤
        exp (4 * μ ^ 2 * σ ^ 2) := by
  refine le_of_forall_pos_le_exp_mul (c := 2 * |μ|) fun δ hδ ↦ ?_
  obtain ⟨F, hF, hFS⟩ := exists_finset_bernoulliShiftedSup_approx a y hbdd hδ
  set S := bernoulliShiftedISup a y
  set SF := bernoulliShiftedSup F hF a y
  have hdiff : ∀ e, |S e - SF e| ≤ δ := fun e ↦ by
    rw [abs_le]; constructor <;> linarith [(hFS e).1, (hFS e).2]
  have hmu : ∀ e, |μ * S e - μ * SF e| ≤ |μ| * δ := fun e ↦ by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hdiff e) (abs_nonneg μ)
  have h1 : fintypeAvg (fun e ↦ exp (μ * S e)) ≤
      exp (|μ| * δ) * fintypeAvg (fun e ↦ exp (μ * SF e)) := by
    rw [← fintypeAvg_mul_left]
    refine fintypeAvg_mono fun e ↦ ?_
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [(abs_le.1 (hmu e)).2])
  have h2 : fintypeAvg (fun e ↦ exp (-(μ * S e))) ≤
      exp (|μ| * δ) * fintypeAvg (fun e ↦ exp (-(μ * SF e))) := by
    rw [← fintypeAvg_mul_left]
    refine fintypeAvg_mono fun e ↦ ?_
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [(abs_le.1 (hmu e)).1])
  have hfin := fintypeAvg_exp_mul_fintypeAvg_exp_neg_shiftedSup_le_four F hF a y
    (fun t _ ↦ hy t) μ
  have hp1 : 0 ≤ fintypeAvg (fun e ↦ exp (μ * S e)) := (fintypeAvg_pos fun _ ↦ exp_pos _).le
  have hq1 : 0 ≤ fintypeAvg (fun e ↦ exp (-(μ * SF e))) :=
    (fintypeAvg_pos fun _ ↦ exp_pos _).le
  calc fintypeAvg (fun e ↦ exp (μ * S e)) * fintypeAvg (fun e ↦ exp (-(μ * S e)))
      ≤ (exp (|μ| * δ) * fintypeAvg (fun e ↦ exp (μ * SF e))) *
          (exp (|μ| * δ) * fintypeAvg (fun e ↦ exp (-(μ * SF e)))) :=
        mul_le_mul h1 h2 (fintypeAvg_pos fun _ ↦ exp_pos _).le (hp1.trans h1)
    _ = exp (2 * |μ| * δ) * (fintypeAvg (fun e ↦ exp (μ * SF e)) *
          fintypeAvg (fun e ↦ exp (-(μ * SF e)))) := by
        rw [show 2 * |μ| * δ = |μ| * δ + |μ| * δ by ring, exp_add]; ring
    _ ≤ exp (2 * |μ| * δ) * exp (4 * μ ^ 2 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hfin (exp_pos _).le

/-- **Theorem 2.5** of [BL14] (p. 1176), sub-Gaussian Laplace-transform form, for an arbitrary
nonempty index family with `S` finite: if `‖y_t‖₂ ≤ σ` for all `t`, then
`E exp(λ (S − E S)) ≤ exp(4 λ² σ²)` for every real `λ`. -/
theorem fintypeAvg_exp_mul_bernoulliShiftedISup_sub_le [Nonempty τ] (a : τ → ℝ)
    (y : τ → Fin n → ℝ)
    (hbdd : ∀ e, BddAbove (Set.range fun t ↦ a t + bernoulliProc (y t) e)) {σ : ℝ}
    (hy : ∀ t, ∑ i, y t i ^ 2 ≤ σ ^ 2) (l : ℝ) :
    fintypeAvg (fun e ↦ exp (l * (bernoulliShiftedISup a y e -
      fintypeAvg (bernoulliShiftedISup a y)))) ≤ exp (4 * l ^ 2 * σ ^ 2) :=
  (fintypeAvg_exp_mul_sub_fintypeAvg_le _ l).trans
    (fintypeAvg_exp_mul_fintypeAvg_exp_neg_bernoulliShiftedISup_le a y hbdd hy l)

/-- The upper mean-centered tail for an arbitrary family:
`P(S − E S ≥ u) ≤ exp(−u²/(16 σ²))` (`σ > 0`, `u ≥ 0`). -/
theorem fintypeAvg_ite_bernoulliShiftedISup_sub_ge_le [Nonempty τ] (a : τ → ℝ)
    (y : τ → Fin n → ℝ)
    (hbdd : ∀ e, BddAbove (Set.range fun t ↦ a t + bernoulliProc (y t) e)) {σ u : ℝ}
    (hσ : 0 < σ) (hu : 0 ≤ u) (hy : ∀ t, ∑ i, y t i ^ 2 ≤ σ ^ 2) :
    fintypeAvg (fun e ↦ if u ≤ bernoulliShiftedISup a y e -
        fintypeAvg (bernoulliShiftedISup a y) then (1 : ℝ) else 0) ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) :=
  (fintypeAvg_ite_le_exp_of_mgf _ (by norm_num : (0 : ℝ) < 4) hσ hu fun l _ ↦
    fintypeAvg_exp_mul_bernoulliShiftedISup_sub_le a y hbdd hy l).trans_eq (by norm_num)

/-- The lower mean-centered tail for an arbitrary family:
`P(S − E S ≤ −u) ≤ exp(−u²/(16 σ²))` (`σ > 0`, `u ≥ 0`). -/
theorem fintypeAvg_ite_bernoulliShiftedISup_sub_le_le [Nonempty τ] (a : τ → ℝ)
    (y : τ → Fin n → ℝ)
    (hbdd : ∀ e, BddAbove (Set.range fun t ↦ a t + bernoulliProc (y t) e)) {σ u : ℝ}
    (hσ : 0 < σ) (hu : 0 ≤ u) (hy : ∀ t, ∑ i, y t i ^ 2 ≤ σ ^ 2) :
    fintypeAvg (fun e ↦ if bernoulliShiftedISup a y e -
        fintypeAvg (bernoulliShiftedISup a y) ≤ -u then (1 : ℝ) else 0) ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have h := fintypeAvg_ite_le_exp_of_mgf (fun e ↦ -(bernoulliShiftedISup a y e -
    fintypeAvg (bernoulliShiftedISup a y))) (by norm_num : (0 : ℝ) < 4) hσ hu fun l _ ↦ by
      have := fintypeAvg_exp_mul_bernoulliShiftedISup_sub_le a y hbdd hy (-l)
      simpa only [neg_mul, mul_neg, neg_sq] using this
  rw [show (4 : ℝ) * 4 = 16 by norm_num] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext e
  congr 1
  exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The two-level inequality for an arbitrary family: for every level `k` and `u ≥ 0`,
`P(S ≤ k) · P(S ≥ k + u) ≤ exp(−u²/(16 σ²))` (`σ > 0`, `‖y_t‖₂ ≤ σ` for all `t`). -/
theorem fintypeAvg_ite_bernoulliShiftedISup_le_mul_ge_le [Nonempty τ] (a : τ → ℝ)
    (y : τ → Fin n → ℝ)
    (hbdd : ∀ e, BddAbove (Set.range fun t ↦ a t + bernoulliProc (y t) e)) {σ u : ℝ} (k : ℝ)
    (hσ : 0 < σ) (hu : 0 ≤ u) (hy : ∀ t, ∑ i, y t i ^ 2 ≤ σ ^ 2) :
    fintypeAvg (fun e ↦ if bernoulliShiftedISup a y e ≤ k then (1 : ℝ) else 0) *
      fintypeAvg (fun e ↦ if k + u ≤ bernoulliShiftedISup a y e then (1 : ℝ) else 0) ≤
        exp (-u ^ 2 / (16 * σ ^ 2)) := by
  set S := bernoulliShiftedISup a y
  set P₁ := fintypeAvg (fun e ↦ if S e ≤ k then (1 : ℝ) else 0)
  set P₂ := fintypeAvg (fun e ↦ if k + u ≤ S e then (1 : ℝ) else 0)
  have hP₁0 : 0 ≤ P₁ :=
    mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
  rcases hu.eq_or_lt with hu0 | hu0
  · subst hu0
    have h1 : P₁ ≤ 1 := fintypeAvg_ite_one_zero_le_one _
    have h2 : P₂ ≤ 1 := fintypeAvg_ite_one_zero_le_one _
    have hP₂0 : 0 ≤ P₂ :=
      mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      exp_zero]
    nlinarith
  -- the bound with slack `δ ∈ (0, u)`
  have hslack : ∀ δ, 0 < δ → δ < u → P₁ * P₂ ≤ exp (-(u - δ) ^ 2 / (16 * σ ^ 2)) := by
    intro δ hδ hδu
    obtain ⟨F, hF, hFS⟩ := exists_finset_bernoulliShiftedSup_approx a y hbdd hδ
    have hfin := fintypeAvg_ite_shiftedSup_le_mul_fintypeAvg_ite_ge_le F hF a y k hσ
      (sub_nonneg.2 hδu.le) (fun t _ ↦ hy t)
    have h1 : P₁ ≤ fintypeAvg (fun e ↦ if bernoulliShiftedSup F hF a y e ≤ k then (1 : ℝ)
        else 0) :=
      fintypeAvg_mono fun e ↦ ite_one_zero_le_ite_one_zero fun h ↦ (hFS e).2.trans h
    have h2 : P₂ ≤ fintypeAvg (fun e ↦ if k + (u - δ) ≤ bernoulliShiftedSup F hF a y e
        then (1 : ℝ) else 0) :=
      fintypeAvg_mono fun e ↦ ite_one_zero_le_ite_one_zero fun h ↦ by
        linarith [(hFS e).1]
    have hP₂0 : 0 ≤ P₂ :=
      mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
    exact (mul_le_mul h1 h2 hP₂0 (hP₁0.trans h1)).trans hfin
  have ht : Tendsto (fun δ : ℝ ↦ exp (-(u - δ) ^ 2 / (16 * σ ^ 2))) (𝓝[>] 0)
      (𝓝 (exp (-u ^ 2 / (16 * σ ^ 2)))) := by
    have hc : Continuous fun δ : ℝ ↦ exp (-(u - δ) ^ 2 / (16 * σ ^ 2)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine ge_of_tendsto ht ?_
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < u :=
    nhdsWithin_le_nhds (Iio_mem_nhds hu0)
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδu hδ
  exact hslack δ hδ hδu

/-- **Theorem 2.5** of [BL14] (p. 1176), median form with the paper's constant, for an
arbitrary nonempty index family with `S` finite: if `‖y_t‖₂ ≤ σ` for all `t` (`σ > 0`), then
for every median `m` of `S = sup_t (aₜ + ∑ᵢ yₜᵢ εᵢ)` and every `u ≥ 0`,
`P(|S − m| ≥ u) ≤ 4 exp(−u²/(16 σ²))`. -/
theorem fintypeAvg_ite_abs_bernoulliShiftedISup_sub_median_le [Nonempty τ] (a : τ → ℝ)
    (y : τ → Fin n → ℝ)
    (hbdd : ∀ e, BddAbove (Set.range fun t ↦ a t + bernoulliProc (y t) e)) {σ u m : ℝ}
    (hσ : 0 < σ) (hu : 0 ≤ u) (hy : ∀ t, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (hmed₁ : 1 / 2 ≤ fintypeAvg (fun e ↦ if m ≤ bernoulliShiftedISup a y e
      then (1 : ℝ) else 0))
    (hmed₂ : 1 / 2 ≤ fintypeAvg (fun e ↦ if bernoulliShiftedISup a y e ≤ m
      then (1 : ℝ) else 0)) :
    fintypeAvg (fun e ↦ if u ≤ |bernoulliShiftedISup a y e - m| then (1 : ℝ) else 0) ≤
      4 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  set S := bernoulliShiftedISup a y with hS
  set E := exp (-u ^ 2 / (16 * σ ^ 2)) with hE
  have hnn : ∀ p : (Fin n → Bool) → Prop, ∀ _ : DecidablePred p,
      0 ≤ fintypeAvg (fun e ↦ if p e then (1 : ℝ) else 0) := fun p _ ↦
    mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
  have hU := fintypeAvg_ite_bernoulliShiftedISup_le_mul_ge_le a y hbdd m hσ hu hy
  have hU' : fintypeAvg (fun e ↦ if m + u ≤ S e then (1 : ℝ) else 0) ≤ 2 * E := by
    have h0 := hnn (fun e ↦ m + u ≤ S e) inferInstance
    nlinarith
  have hL := fintypeAvg_ite_bernoulliShiftedISup_le_mul_ge_le a y hbdd (m - u) hσ hu hy
  rw [sub_add_cancel] at hL
  have hL' : fintypeAvg (fun e ↦ if S e ≤ m - u then (1 : ℝ) else 0) ≤ 2 * E := by
    have h0 := hnn (fun e ↦ S e ≤ m - u) inferInstance
    nlinarith
  have hsplit : fintypeAvg (fun e ↦ if u ≤ |S e - m| then (1 : ℝ) else 0) ≤
      fintypeAvg (fun e ↦ (if m + u ≤ S e then (1 : ℝ) else 0) +
        if S e ≤ m - u then (1 : ℝ) else 0) := by
    refine fintypeAvg_mono fun e ↦ ?_
    have hB : (0 : ℝ) ≤ if m + u ≤ S e then 1 else 0 := by split_ifs <;> norm_num
    have hC : (0 : ℝ) ≤ if S e ≤ m - u then 1 else 0 := by split_ifs <;> norm_num
    by_cases h1 : m + u ≤ S e
    · simp only [h1, ↓reduceIte] at hB ⊢
      split_ifs <;> linarith
    · by_cases h2 : S e ≤ m - u
      · simp only [h2, ↓reduceIte] at hC ⊢
        split_ifs <;> linarith
      · have h3 : ¬ u ≤ |S e - m| := by
          rw [le_abs']
          rintro (h | h) <;> [exact h2 (by linarith); exact h1 (by linarith)]
        simp only [h1, h2, h3, ↓reduceIte]
        norm_num
  rw [fintypeAvg_add] at hsplit
  linarith

/-- [BL14] Theorem 2.5 (p. 1176), `|E S − Med(S)| ≤ L σ` with `L = 4 √(log 2)`, for an
arbitrary nonempty index family with `S` finite. -/
theorem abs_median_sub_fintypeAvg_bernoulliShiftedISup_le [Nonempty τ] (a : τ → ℝ)
    (y : τ → Fin n → ℝ)
    (hbdd : ∀ e, BddAbove (Set.range fun t ↦ a t + bernoulliProc (y t) e)) {σ m : ℝ}
    (hσ : 0 < σ) (hy : ∀ t, ∑ i, y t i ^ 2 ≤ σ ^ 2)
    (hmed₁ : 1 / 2 ≤ fintypeAvg (fun e ↦ if m ≤ bernoulliShiftedISup a y e
      then (1 : ℝ) else 0))
    (hmed₂ : 1 / 2 ≤ fintypeAvg (fun e ↦ if bernoulliShiftedISup a y e ≤ m
      then (1 : ℝ) else 0)) :
    |m - fintypeAvg (bernoulliShiftedISup a y)| ≤ √(16 * σ ^ 2 * Real.log 2) := by
  set S := bernoulliShiftedISup a y
  have hc : (0 : ℝ) < 16 * σ ^ 2 := by positivity
  have h1 := neg_sqrt_mul_log_two_le_median_sub (X := S) (μ := fintypeAvg S) hc
    (fun v hv ↦ fintypeAvg_ite_bernoulliShiftedISup_sub_le_le a y hbdd hσ hv hy) hmed₂
  have h2 := neg_sqrt_mul_log_two_le_median_sub (X := fun e ↦ -S e) (μ := -fintypeAvg S)
    (m := -m) hc
    (fun v hv ↦ (fintypeAvg_mono fun e ↦ ite_one_zero_le_ite_one_zero fun h ↦ by
      linarith).trans (fintypeAvg_ite_bernoulliShiftedISup_sub_ge_le a y hbdd hσ hv hy))
    (hmed₁.trans (fintypeAvg_mono fun e ↦ ite_one_zero_le_ite_one_zero fun h ↦ by linarith))
  rw [abs_le]
  constructor <;> linarith

/-! ### Non-vacuity: a supremum attained nowhere -/

/-- For `T = ℕ`, `aₖ = −1/(k + 1)` and `yₖ = (1) ∈ ℝ¹`, `S = sup_k (ε₀ − 1/(k + 1)) = ε₀`, and
no `k` attains the supremum. -/
theorem bernoulliShiftedISup_harmonic_eq (e : Fin 1 → Bool) :
    bernoulliShiftedISup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ _ ↦ (1 : ℝ)) e =
        boolSign (e 0) ∧
      ∀ k : ℕ, -1 / ((k : ℝ) + 1) + bernoulliProc (fun _ ↦ (1 : ℝ)) e < boolSign (e 0) := by
  have hP : bernoulliProc (fun _ ↦ (1 : ℝ)) e = boolSign (e 0) := by simp [bernoulliProc]
  have hlt : ∀ k : ℕ, -1 / ((k : ℝ) + 1) + bernoulliProc (fun _ ↦ (1 : ℝ)) e <
      boolSign (e 0) := fun k ↦ by
    rw [hP]
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rw [neg_div]; linarith
  refine ⟨?_, hlt⟩
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun k ↦ (hlt k).le) fun w hw ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hw)
  refine ⟨k, ?_⟩
  rw [hP]
  show w < -1 / ((k : ℝ) + 1) + boolSign (e 0)
  rw [neg_div]
  linarith

/-- Non-vacuity of `fintypeAvg_ite_abs_bernoulliShiftedISup_sub_median_le` for an infinite family
whose supremum is attained nowhere: `T = ℕ`, `aₖ = −1/(k + 1)`, `yₖ = (1)`, so `S = ε₀`; all
hypotheses are discharged (`S` bounded above, `σ = 1`, `m = 0` a median), and at `u = 1` the
event `|S − 0| ≥ 1` has probability `1 ≤ 4 exp(−1/16)`. -/
theorem fintypeAvg_ite_abs_bernoulliShiftedISup_harmonic :
    fintypeAvg (fun e : Fin 1 → Bool ↦ if (1 : ℝ) ≤ |bernoulliShiftedISup
        (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ _ ↦ (1 : ℝ)) e - 0| then (1 : ℝ) else 0) = 1 ∧
    fintypeAvg (fun e : Fin 1 → Bool ↦ if (1 : ℝ) ≤ |bernoulliShiftedISup
        (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ _ ↦ (1 : ℝ)) e - 0| then (1 : ℝ) else 0) ≤
      4 * exp (-(1 : ℝ) ^ 2 / (16 * 1 ^ 2)) := by
  obtain ⟨h1, h2, h3, -⟩ := fintypeAvg_ite_abs_shiftedSup_sub_median_le_single_sign
  have hS : ∀ e : Fin 1 → Bool, bernoulliShiftedISup (fun k : ℕ ↦ -1 / ((k : ℝ) + 1))
      (fun _ _ ↦ (1 : ℝ)) e = bernoulliShiftedSup ({0} : Finset ℕ) (singleton_nonempty 0)
        (fun _ ↦ 0) (fun _ _ ↦ 1) e := by
    intro e
    rw [(bernoulliShiftedISup_harmonic_eq e).1]
    simp [bernoulliShiftedSup, bernoulliProc]
  simp_rw [hS]
  refine ⟨h3, ?_⟩
  have hbdd : ∀ e : Fin 1 → Bool, BddAbove (Set.range fun k : ℕ ↦
      -1 / ((k : ℝ) + 1) + bernoulliProc (fun _ ↦ (1 : ℝ)) e) := fun e ↦
    ⟨boolSign (e 0), by
      rintro _ ⟨k, rfl⟩
      exact ((bernoulliShiftedISup_harmonic_eq e).2 k).le⟩
  have h := fintypeAvg_ite_abs_bernoulliShiftedISup_sub_median_le
    (fun k : ℕ ↦ -1 / ((k : ℝ) + 1)) (fun _ _ ↦ (1 : ℝ)) hbdd (m := 0) one_pos zero_le_one
    (fun _ ↦ by simp) (by simp_rw [hS]; exact h1.ge) (by simp_rw [hS]; exact h2.ge)
  simp_rw [hS] at h
  exact h

end Infinite

end EmpiricalProcess.BernoulliProcess
