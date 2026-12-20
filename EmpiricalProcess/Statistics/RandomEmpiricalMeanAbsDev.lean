/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Random empirical processes: the normal limit of the mean absolute deviation

van der Vaart and Wellner (2023), §3.13, Problem 3.13.4 (p. 584), part (ii) and the
normal-limit statement of (iii). For i.i.d. `X₁, X₂, …` the mean absolute deviation is
`Dₙ = n⁻¹ ∑ᵢ ‖Xᵢ − X̄ₙ‖`; it is the random empirical process `ℙₙ f_{η̂ₙ}` of the chapter with
`f_η(x) = ‖x − η‖` and `η̂ₙ = X̄ₙ`. Part (i) and the almost-sure part of (iii) are the library's
`tendsto_meanAbsDev_ae`.

## Main results

* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub`: in a finite-dimensional real normed space `E`
  with any norm, if `E‖X₁‖² < ∞` and the norm is differentiable at `X₁ − μ₀` almost surely
  (`μ₀ = EX₁`), then `√n (Dₙ − E‖X₁ − μ₀‖) ⇝ N(0, v)` with
  `v = Var(‖X₁ − μ₀‖ − c(X₁ − μ₀))`, `c = E Dφ(X₁ − μ₀)`, `φ = ‖·‖`.
* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real`: **Problem 3.13.4 (ii)** (`d = p = 1`):
  the hypothesis is `P(X₁ = μ₀) = 0`, and `c(z) = s z` with `s = E sign(X₁ − μ₀)`.
* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_of_inner`: the Euclidean norm (`p = 2`, every
  `d`, or any finite-dimensional inner product space), again under `P(X₁ = μ₀) = 0`.
* `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_gaussian`: non-vacuity, with every hypothesis
  discharged, for the canonical standard normal sample on `(ℝ^ℕ, N(0, 1)^∞)`; the limit variance
  is nonzero (`variance_abs_sub_sign_mul_gaussian_ne_zero`).
* Ingredients: the remainder `tendsto_measure_le_abs_meanAbsDev_remainder`; the deterministic
  bound `abs_normRemainder_le_net` for the first-order remainder `normRemainder` of the norm
  (convexity and a finite net of the unit ball); `exists_measure_lt_sqrt_mul_norm_le`
  (`√n (X̄ₙ − μ₀)` is bounded in probability, by Chebyshev's inequality in coordinates); and the
  abstract `tendsto_measure_le_abs_of_le_mul` (bounded in probability times small).

## Deviations from the book and what is not formalized

* The book's part (ii) asks for asymptotic normality "under appropriate additional
  assumptions"; the assumption used is almost sure differentiability of the norm at `X₁ − μ₀`
  (on `ℝ`: no atom at the mean). It is close to necessary: on `ℝ`, an atom of `P` at `μ₀` adds
  `P{μ₀} √n |X̄ₙ − μ₀|` to the leading term and the limit is then in general not normal
  (non-normality not formalized). The limit without any differentiability hypothesis,
  `G + ψ(Z)` with the mean directional derivative `ψ` of the norm, is in
  `EmpiricalProcess.Statistics.RandomEmpiricalMeanAbsDevDir`
  (`tendstoInDistribution_sqrt_mul_meanAbsDev_sub_dir`, every norm, including `ℓ_1` and `ℓ_∞`).
  For `ℓ_1` and `ℓ_∞` norms the hypothesis requires `X₁ − μ₀` to avoid the
  non-differentiability set of the norm (coordinate hyperplanes, respectively ties among the
  largest absolute values of the coordinates, including `0`) almost surely. For `ℓ_p` with
  `1 < p < ∞` the norm is differentiable away from `0`, and the hypothesis reduces to
  `P(X₁ = μ₀) = 0` (module `EmpiricalProcess.Statistics.RandomEmpiricalMeanAbsDevLp`,
  `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_piLp`).
* The space is any finite-dimensional real normed space with its Borel σ-algebra (the book:
  `ℝ^d` with the `ℓ_p` norm, `d, p ∈ ℕ`). The variables are measurable, independent and
  identically distributed (`iIndepFun`, needed for the central limit theorem); the limit
  `N(0, v)` may be degenerate (`v = 0`).
* The limit is identified as a normal law with explicit variance; the book's "for some `v`".
-/

namespace EmpiricalProcess


namespace RandomEmpirical

open MeasureTheory Filter Topology Set ProbabilityTheory Metric Function
open scoped ENNReal

section NormRemainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order remainder of the norm at `y` in the direction `-v`:
`r(y, v) = ‖y − v‖ − ‖y‖ + Dφ(y)v`, `φ = ‖·‖`, with Lean's convention `Dφ(y) = 0` where `φ` is
not differentiable. -/
noncomputable def normRemainder (y v : E) : ℝ :=
  ‖y - v‖ - ‖y‖ + fderiv ℝ (fun u : E => ‖u‖) y v

theorem norm_fderiv_norm_le (y : E) : ‖fderiv ℝ (fun u : E => ‖u‖) y‖ ≤ 1 := by
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := y) (lipschitzWith_one_norm (E := E))

theorem abs_fderiv_norm_apply_le (y v : E) : |fderiv ℝ (fun u : E => ‖u‖) y v| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (fun u : E => ‖u‖) y).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_fderiv_norm_le y))

@[simp] theorem normRemainder_zero (y : E) : normRemainder y 0 = 0 := by
  simp [normRemainder]

theorem abs_normRemainder_sub_le (y a b : E) :
    |normRemainder y a - normRemainder y b| ≤ 2 * ‖a - b‖ := by
  have h1 : |‖y - a‖ - ‖y - b‖| ≤ ‖a - b‖ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  have h2 := abs_fderiv_norm_apply_le y (a - b)
  rw [map_sub] at h2
  have : normRemainder y a - normRemainder y b = (‖y - a‖ - ‖y - b‖) +
      (fderiv ℝ (fun u : E => ‖u‖) y a - fderiv ℝ (fun u : E => ‖u‖) y b) := by
    simp only [normRemainder]; ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem abs_normRemainder_le (y v : E) : |normRemainder y v| ≤ 2 * ‖v‖ := by
  simpa using abs_normRemainder_sub_le y v 0

/-- Convexity of `v ↦ r(y, v)` with `r(y, 0) = 0`. -/
theorem normRemainder_smul_le (y a : E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    normRemainder y (t • a) ≤ t * normRemainder y a := by
  have h : ‖y - t • a‖ ≤ t * ‖y - a‖ + (1 - t) * ‖y‖ := by
    have : y - t • a = t • (y - a) + (1 - t) • y := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [this]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
      abs_of_nonneg (by linarith)]
  simp only [normRemainder, map_smul, smul_eq_mul]
  nlinarith

theorem normRemainder_nonneg {y : E} (hy : DifferentiableAt ℝ (fun u : E => ‖u‖) y) (v : E) :
    0 ≤ normRemainder y v := by
  have h1 : fderiv ℝ (fun u : E => ‖u‖) y (y - v) ≤ ‖y - v‖ :=
    (le_abs_self _).trans (abs_fderiv_norm_apply_le y (y - v))
  rw [map_sub, hy.fderiv_norm_self] at h1
  simp only [normRemainder]
  linarith

theorem neg_norm_le_normRemainder (y v : E) : -‖v‖ ≤ normRemainder y v := by
  by_cases hy : DifferentiableAt ℝ (fun u : E => ‖u‖) y
  · exact (neg_nonpos.2 (norm_nonneg v)).trans (normRemainder_nonneg hy v)
  · have h := norm_sub_norm_le y (y - v)
    rw [sub_sub_cancel] at h
    simp only [normRemainder, fderiv_zero_of_not_differentiableAt hy,
      zero_apply, add_zero]
    linarith

/-- `r(y, εw)/ε → 0` as `ε ↓ 0` at a differentiability point of the norm. -/
theorem tendsto_normRemainder_smul_div {y : E}
    (hy : DifferentiableAt ℝ (fun u : E => ‖u‖) y) (w : E) :
    Tendsto (fun ε : ℝ => normRemainder y (ε • w) / ε) (𝓝[>] 0) (𝓝 0) := by
  have hline : HasDerivAt (fun t : ℝ => y + t • (-w)) (-w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-w)).const_add y
  have hder : HasDerivAt (fun t : ℝ => ‖y + t • (-w)‖) (fderiv ℝ (fun u : E => ‖u‖) y (-w)) 0 :=
    hy.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hder).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt ht))
  have hsum := hsl.add (tendsto_const_nhds (x := fderiv ℝ (fun u : E => ‖u‖) y w))
  rw [map_neg, neg_add_cancel] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [zero_add, zero_smul, smul_eq_mul, normRemainder, map_smul,
    smul_neg, ← sub_eq_add_neg, sub_zero]
  field_simp

/-- **The finite-net bound.** Let `W` be a finite `δ`-net of the closed unit ball. For
`0 < ε` and `‖v‖ ≤ ε`, `|r(y, v)| ≤ ‖v‖ (ε⁻¹ ∑_{w ∈ W} |r(y, εw)| + 2δ + 1_N(y))`, with `N` the
set where the norm is not differentiable. -/
theorem abs_normRemainder_le_net {W : Finset E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ u : E, ‖u‖ ≤ 1 → ∃ w ∈ W, ‖u - w‖ ≤ δ) {ε : ℝ} (hε : 0 < ε) (y : E) {v : E}
    (hv : ‖v‖ ≤ ε) :
    |normRemainder y v| ≤ ‖v‖ * (ε⁻¹ * ∑ w ∈ W, |normRemainder y (ε • w)| + 2 * δ +
      {z : E | ¬ DifferentiableAt ℝ (fun u : E => ‖u‖) z}.indicator 1 y) := by
  set S := ∑ w ∈ W, |normRemainder y (ε • w)| with hS
  set I := {z : E | ¬ DifferentiableAt ℝ (fun u : E => ‖u‖) z}.indicator (1 : E → ℝ) y with hI
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hI0 : 0 ≤ I := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  set s := ‖v‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hv0
  -- upper bound by convexity and the net
  have hup : normRemainder y v ≤ s * (ε⁻¹ * S + 2 * δ) := by
    set u : E := s⁻¹ • v with hu
    have hun : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, inv_mul_cancel₀ hs0.ne']
    obtain ⟨w, hwW, hw⟩ := hW u hun
    have hveq : v = (s / ε) • (ε • u) := by
      rw [smul_smul, div_mul_cancel₀ _ hε.ne', hu, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    have h1 : normRemainder y v ≤ (s / ε) * normRemainder y (ε • u) := by
      rw [hveq]
      exact normRemainder_smul_le y _ (div_nonneg hs0.le hε.le) ((div_le_one hε).2 hv)
    have h2 : normRemainder y (ε • u) ≤ |normRemainder y (ε • w)| + 2 * (ε * δ) := by
      have := abs_normRemainder_sub_le y (ε • u) (ε • w)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at this
      have h3 : ε * ‖u - w‖ ≤ ε * δ := mul_le_mul_of_nonneg_left hw hε.le
      have h4 := (abs_le.1 this).2
      have h5 := le_abs_self (normRemainder y (ε • w))
      linarith
    have h6 : |normRemainder y (ε • w)| ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun w => |normRemainder y (ε • w)|)
        (fun _ _ => abs_nonneg _) hwW
    calc normRemainder y v ≤ (s / ε) * (S + 2 * (ε * δ)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith))
            (div_nonneg hs0.le hε.le))
      _ = s * (ε⁻¹ * S + 2 * δ) := by field_simp
  -- lower bound
  have hlow : -normRemainder y v ≤ s * I := by
    by_cases hy : DifferentiableAt ℝ (fun u : E => ‖u‖) y
    · have := normRemainder_nonneg hy v
      nlinarith
    · have hI1 : I = 1 := by simp [hI, hy]
      rw [hI1, mul_one]
      linarith [neg_norm_le_normRemainder y v]
  have hA : 0 ≤ s * (ε⁻¹ * S + 2 * δ) := by positivity
  have hB : 0 ≤ s * I := mul_nonneg hs0.le hI0
  rw [abs_le, mul_add]
  constructor <;> linarith

end NormRemainder


section Abstract

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **A product of a bounded-in-probability factor and a small factor.** If
`|Tₙ| ≤ Uₙ Aₙ` whenever `Vₙ ≤ ε` (`n ≥ 1`), where `Uₙ ≥ 0` is bounded in probability, `Vₙ → 0`
almost surely, and, for every `ρ > 0`, the radius `ε` and the factor `Aₙ` can be chosen with
`Aₙ` converging almost surely to a constant below `ρ`, then `Tₙ → 0` in probability. -/
theorem tendsto_measure_le_abs_of_le_mul {T U V : ℕ → Ω → ℝ} (hU0 : ∀ n ω, 0 ≤ U n ω)
    (hUb : ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ n, μ {ω | M < U n ω} ≤ ENNReal.ofReal η)
    (hVm : ∀ n, AEStronglyMeasurable (V n) μ)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => V n ω) atTop (𝓝 0))
    (hA : ∀ ρ : ℝ, 0 < ρ → ∃ ε : ℝ, 0 < ε ∧ ∃ A : ℕ → Ω → ℝ, ∃ a : ℝ, a < ρ ∧
      (∀ n, AEStronglyMeasurable (A n) μ) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 a)) ∧
      ∀ n ω, 1 ≤ n → V n ω ≤ ε → |T n ω| ≤ U n ω * A n ω)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n => μ {ω | κ ≤ |T n ω|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η' hη'
  obtain ⟨r, hr0, hr, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη'
  have hr0' : 0 < r := ENNReal.ofReal_pos.1 hr
  set η := r / 3 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨M, hM, hMb⟩ := hUb η hη0
  set ρ := κ / (2 * M) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨ε, hε, A, a, ha, hAm, hAa, hTA⟩ := hA ρ hρ0
  have hVin := (tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae hVm hV)) ε hε
  have hAin := (tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae hAm
    (g := fun _ => a) hAa)) (ρ - a) (by linarith)
  have hηpos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη0
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hVin) _ hηpos,
    (ENNReal.tendsto_nhds_zero.1 hAin) _ hηpos, eventually_ge_atTop 1] with n hn1 hn2 hn
  have hsub : {ω | κ ≤ |T n ω|} ⊆ ({ω | M < U n ω} ∪ {ω | ε ≤ ‖V n ω - 0‖}) ∪
      {ω | ρ - a ≤ ‖A n ω - a‖} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, sub_zero,
      Real.norm_eq_abs] at hnot
    obtain ⟨⟨hU, hVε⟩, hAρ⟩ := hnot
    have hAle : A n ω ≤ ρ := by linarith [le_abs_self (A n ω - a)]
    have h1 := hTA n ω hn ((le_abs_self _).trans hVε.le)
    have h2 : U n ω * A n ω ≤ M * ρ :=
      (mul_le_mul_of_nonneg_left hAle (hU0 n ω)).trans (mul_le_mul_of_nonneg_right hU hρ0.le)
    have h3 : M * ρ = κ / 2 := by rw [hρ]; field_simp
    have : κ ≤ κ / 2 := (show κ ≤ |T n ω| from hω).trans (h1.trans (h2.trans h3.le))
    linarith
  calc μ {ω | κ ≤ |T n ω|}
      ≤ μ {ω | M < U n ω} + μ {ω | ε ≤ ‖V n ω - 0‖} + μ {ω | ρ - a ≤ ‖A n ω - a‖} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _))
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
        gcongr
        · exact hMb n
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add hη0.le hη0.le, ← ENNReal.ofReal_add (by positivity) hη0.le]
        congr 1
        rw [hη]; ring
    _ ≤ η' := hrη.le

end Abstract


section Tight

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Chebyshev's inequality for a linear functional of the centred sample mean.** -/
theorem measure_le_sqrt_mul_abs_le {X : ℕ → Ω → E} (hX2 : MemLp (X 0) 2 μ)
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (ℓ : E →L[ℝ] ℝ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    μ {ω | t ≤ Real.sqrt n * |ℓ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - μ[X 0])|} ≤
      ENNReal.ofReal (Var[fun ω => ℓ (X 0 ω); μ] / t ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine le_of_eq_of_le ?_ zero_le
    convert measure_empty (μ := μ)
    change _ ↔ False
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_le]
    exact ht
  set W : ℕ → Ω → ℝ := fun i ω => ℓ (X i ω) with hW
  have hWm : ∀ i, MemLp (W i) 2 μ := fun i => ℓ.comp_memLp' ((hid i).memLp_iff.2 hX2)
  have hWid : ∀ i, IdentDistrib (W i) (W 0) μ μ := fun i => (hid i).comp ℓ.continuous.measurable
  set S : Ω → ℝ := ∑ i ∈ Finset.range n, W i with hS
  have hSm : MemLp S 2 μ := memLp_finsetSum' _ fun i _ => hWm i
  have hint : ∀ i, Integrable (X i) μ :=
    fun i => ((hid i).memLp_iff.2 hX2).integrable one_le_two
  have hES : μ[S] = n * ℓ μ[X 0] := by
    rw [hS]
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hWm i).integrable one_le_two]
    have : ∀ i ∈ Finset.range n, μ[W i] = ℓ μ[X 0] := fun i _ => by
      rw [(hWid i).integral_eq, hW]
      exact ℓ.integral_comp_comm (hint 0)
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hVS : Var[S; μ] = n * Var[W 0; μ] := by
    rw [hS, IndepFun.variance_sum (fun i _ => hWm i)
      (fun i _ j _ hij => (hind.indepFun hij).comp ℓ.continuous.measurable
        ℓ.continuous.measurable)]
    have : ∀ i ∈ Finset.range n, Var[W i; μ] = Var[W 0; μ] := fun i _ => (hWid i).variance_eq
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hsq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnpos.le
  have hsub : {ω | t ≤ Real.sqrt n * |ℓ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - μ[X 0])|}
      ⊆ {ω | t * Real.sqrt n ≤ |S ω - μ[S]|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have heq : ℓ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - μ[X 0]) =
        (n : ℝ)⁻¹ * (S ω - μ[S]) := by
      rw [hES, map_sub, map_smul, map_sum, smul_eq_mul, hS, Finset.sum_apply]
      field_simp
      rfl
    rw [heq, abs_mul, abs_inv, Nat.abs_cast] at hω
    have : Real.sqrt n * ((n : ℝ)⁻¹ * |S ω - μ[S]|) = |S ω - μ[S]| / Real.sqrt n := by
      have h' : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hnpos.le]
      rw [h', div_eq_mul_inv]
      field_simp
    rw [this, le_div_iff₀ hsq] at hω
    exact hω
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hSm (by positivity)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [hVS, mul_pow, hsq2, hW]
  apply le_of_eq
  field_simp

variable [FiniteDimensional ℝ E]

/-- **`√n (X̄ₙ − EX₁)` is bounded in probability** in a finite-dimensional normed space, for
i.i.d. `X₁, X₂, …` with finite second moment. -/
theorem exists_measure_lt_sqrt_mul_norm_le {X : ℕ → Ω → E} (hX2 : MemLp (X 0) 2 μ)
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      μ {ω | M < Real.sqrt n * ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - μ[X 0]‖} ≤
        ENNReal.ofReal η := by
  classical
  set b := Module.finBasis ℝ E
  set Φ := b.equivFunL with hΦ
  set K := ‖(Φ.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  set ℓ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj j).comp (Φ : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) with hℓ
  set Q := ∑ j, Var[fun ω => ℓ j (X 0 ω); μ] + 1 with hQ
  have hQ0 : 0 < Q := by
    have : 0 ≤ ∑ j, Var[fun ω => ℓ j (X 0 ω); μ] :=
      Finset.sum_nonneg fun j _ => variance_nonneg _ _
    linarith
  set t := Real.sqrt (Q / η) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = Q / η := Real.sq_sqrt (by positivity)
  refine ⟨(K + 1) * t, by positivity, fun n => ?_⟩
  set v : Ω → E := fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - μ[X 0] with hv
  have hsub : {ω | (K + 1) * t < Real.sqrt n * ‖v ω‖} ⊆
      ⋃ j, {ω | t ≤ Real.sqrt n * |ℓ j (v ω)|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    have hlt : ‖Real.sqrt n • Φ (v ω)‖ < t := by
      refine (pi_norm_lt_iff ht0).2 fun j => ?_
      have := hnot j
      simp only [hℓ, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        Function.comp_apply, ContinuousLinearMap.proj_apply] at this
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact this
    have hle : ‖v ω‖ ≤ K * ‖Φ (v ω)‖ := by
      have := (Φ.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).le_opNorm (Φ (v ω))
      simpa using this
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
    have h1 : Real.sqrt n * ‖v ω‖ ≤ K * (Real.sqrt n * ‖Φ (v ω)‖) := by
      have := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg n)
      linarith
    have h2 : K * (Real.sqrt n * ‖Φ (v ω)‖) ≤ K * t := mul_le_mul_of_nonneg_left hlt.le hK0
    nlinarith
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ j, μ {ω | t ≤ Real.sqrt n * |ℓ j (v ω)|}
      ≤ ∑ j, ENNReal.ofReal (Var[fun ω => ℓ j (X 0 ω); μ] / t ^ 2) :=
        Finset.sum_le_sum fun j _ => measure_le_sqrt_mul_abs_le hX2 hind hid (ℓ j) ht0 n
    _ = ENNReal.ofReal (∑ j, Var[fun ω => ℓ j (X 0 ω); μ] / t ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg (variance_nonneg _ _)
          (sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.sum_div, ht2, div_div_eq_mul_div, div_le_iff₀ hQ0]
        nlinarith

end Tight

section MeanAbsDev

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurable_normRemainder (v : E) : Measurable fun y : E => normRemainder y v :=
  ((measurable_id.sub_const v).norm.sub measurable_norm).add
    (measurable_fderiv_apply_const ℝ (fun u : E => ‖u‖) v)

omit [FiniteDimensional ℝ E] in
/-- Dominated convergence for the remainder: `ε⁻¹ E|r(Y, εw)| → 0` as `ε ↓ 0` when the norm is
almost surely differentiable at `Y`. -/
theorem tendsto_inv_mul_integral_abs_normRemainder {Y : Ω → E} (hY : Measurable Y)
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun u : E => ‖u‖) (Y ω)) (w : E) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ ω, |normRemainder (Y ω) (ε • w)| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hF : Tendsto (fun ε : ℝ => ∫ ω, |normRemainder (Y ω) (ε • w) / ε| ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * ‖w‖)
      (Eventually.of_forall fun ε => ?_) ?_ (integrable_const _) ?_
    · exact (continuous_abs.measurable.comp
        (((measurable_normRemainder (ε • w)).comp hY).div_const ε)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hε, div_le_iff₀ hε]
      refine (abs_normRemainder_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      ring
    · filter_upwards [hdiff] with ω hω
      simpa using (tendsto_normRemainder_smul_div hω w).abs
  rw [integral_zero] at hF
  refine hF.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [abs_div, abs_of_pos hε]
  rw [div_eq_inv_mul]

/-- **The remainder of the mean absolute deviation tends to `0` in probability**: with
`c = E Dφ(X₁ − EX₁)` (`φ = ‖·‖`) and `δ = E‖X₁ − EX₁‖`,
`√n (Dₙ − δ) − n^{-1/2} ∑ᵢ (‖Xᵢ − EX₁‖ − c(Xᵢ − EX₁) − δ) → 0` in probability. -/
theorem tendsto_measure_le_abs_meanAbsDev_remainder {X : ℕ → Ω → E}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun u : E => ‖u‖) (X 0 ω - μ[X 0])) {κ : ℝ}
    (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => μ {ω | κ ≤ |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - μ[fun ω => ‖X 0 ω - μ[X 0]‖]) -
      (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, (‖X k ω - μ[X 0]‖ -
        μ[fun ω => fderiv ℝ (fun u : E => ‖u‖) (X 0 ω - μ[X 0])] (X k ω - μ[X 0])) -
        n * μ[fun ω => ‖X 0 ω - μ[X 0]‖])|}) atTop (𝓝 0) := by
  set m := μ[X 0] with hm
  set D : E → E →L[ℝ] ℝ := fderiv ℝ (fun u : E => ‖u‖) with hD
  set c := μ[fun ω => D (X 0 ω - m)] with hc
  set δ := μ[fun ω => ‖X 0 ω - m‖] with hδ
  set v : ℕ → Ω → E := fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - m with hv
  set N : Set E := {z : E | ¬ DifferentiableAt ℝ (fun u : E => ‖u‖) z} with hN
  have hNm : MeasurableSet N := (measurableSet_of_differentiableAt ℝ (fun u : E => ‖u‖)).compl
  have hint : Integrable (X 0) μ := hX2.integrable one_le_two
  have hpair : Pairwise ((· ⟂ᵢ[μ] ·) on X) := fun i j hij => hind.indepFun hij
  have hvm : ∀ n, Measurable (v n) := fun n =>
    ((Finset.measurable_sum _ fun i _ => hX i).const_smul _).sub_const _
  -- the strong law for the sample mean
  have hslln := strong_law_ae X hint hpair hid
  refine tendsto_measure_le_abs_of_le_mul (U := fun n ω => Real.sqrt n * ‖v n ω‖)
    (V := fun n ω => ‖v n ω‖) (fun n ω => by positivity)
    (fun η hη => exists_measure_lt_sqrt_mul_norm_le hX2 hind hid hη)
    (fun n => (hvm n).norm.aestronglyMeasurable) ?_ ?_ hκ
  · filter_upwards [hslln] with ω hω
    exact (tendsto_iff_norm_sub_tendsto_zero).1 hω
  intro ρ hρ
  set δ₀ := ρ / 8 with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  -- a finite `δ₀`-net of the closed unit ball
  obtain ⟨t, htf, htcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : E) 1).totallyBounded δ₀ hδ₀0
  set W := htf.toFinset with hWdef
  have hW : ∀ u : E, ‖u‖ ≤ 1 → ∃ w ∈ W, ‖u - w‖ ≤ δ₀ := by
    intro u hu
    have : u ∈ closedBall (0 : E) 1 := by rwa [mem_closedBall, dist_zero_right]
    obtain ⟨w, hwt, hwu⟩ := mem_iUnion₂.1 (htcov this)
    exact ⟨w, htf.mem_toFinset.2 hwt, (by rw [← dist_eq_norm]; exact (mem_ball.1 hwu).le)⟩
  -- choice of the radius `ε`
  have hsumlim : Tendsto (fun ε : ℝ => ∑ w ∈ W,
      ε⁻¹ * ∫ ω, |normRemainder (X 0 ω - m) (ε • w)| ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum W fun w _ =>
      tendsto_inv_mul_integral_abs_normRemainder ((hX 0).sub_const m) hdiff w
  obtain ⟨ε, hεsmall, hε⟩ := (((tendsto_order.1 hsumlim).2 (ρ / 2) (by positivity)).and
    self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  set r : E → E → ℝ := fun w y => |normRemainder y (ε • w)| with hr
  set L : ℕ → Ω → E →L[ℝ] ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, D (X i ω - m) with hL
  set A : ℕ → Ω → ℝ := fun n ω => ‖L n ω - c‖ +
    ε⁻¹ * ∑ w ∈ W, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r w (X i ω - m) + 2 * δ₀ +
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, N.indicator 1 (X i ω - m) with hA
  set a := ε⁻¹ * ∑ w ∈ W, ∫ ω, r w (X 0 ω - m) ∂μ + 2 * δ₀ with ha
  refine ⟨ε, hε, A, a, ?_, ?_, ?_, ?_⟩
  · -- `a < ρ`
    have : ε⁻¹ * ∑ w ∈ W, ∫ ω, r w (X 0 ω - m) ∂μ < ρ / 2 := by
      rw [Finset.mul_sum]
      exact hεsmall
    rw [ha, hδ₀]
    linarith
  · -- measurability
    intro n
    have hDm : ∀ i, Measurable fun ω => D (X i ω - m) := fun i =>
      (measurable_fderiv ℝ (fun u : E => ‖u‖)).comp ((hX i).sub_const m)
    have hLm : Measurable (L n) :=
      (Finset.measurable_sum (Finset.range n) fun i _ => hDm i).const_smul ((n : ℝ)⁻¹)
    have hrm : ∀ w i, Measurable fun ω => r w (X i ω - m) := fun w i =>
      continuous_abs.measurable.comp
        ((measurable_normRemainder (ε • w)).comp ((hX i).sub_const m))
    have hIm : ∀ i, Measurable fun ω => N.indicator (1 : E → ℝ) (X i ω - m) := fun i =>
      (measurable_one.indicator hNm).comp ((hX i).sub_const m)
    refine Measurable.aestronglyMeasurable ?_
    refine (((hLm.sub_const c).norm.add (measurable_const.mul (Finset.measurable_sum W
      fun w _ => measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ => hrm w i)))).add
      measurable_const).add (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ => hIm i))
  · -- almost sure convergence of `A`
    have hDm : Measurable fun z : E => D (z - m) :=
      (measurable_fderiv ℝ (fun u : E => ‖u‖)).comp (measurable_id.sub_const m)
    have hDint : Integrable (fun ω => D (X 0 ω - m)) μ :=
      Integrable.of_bound (hDm.comp (hX 0)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => norm_fderiv_norm_le _)
    have hLlim := strong_law_ae (fun i ω => D (X i ω - m)) hDint
      (fun i j hij => (hpair hij).comp hDm hDm) (fun i => (hid i).comp hDm)
    have hrlim : ∀ w ∈ W, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, r w (X i ω - m)) atTop (𝓝 (∫ ω, r w (X 0 ω - m) ∂μ)) := by
      intro w _
      have hrm : Measurable fun z : E => r w (z - m) :=
        continuous_abs.measurable.comp
          ((measurable_normRemainder (ε • w)).comp (measurable_id.sub_const m))
      have hrint : Integrable (fun ω => r w (X 0 ω - m)) μ :=
        Integrable.of_bound (hrm.comp (hX 0)).aestronglyMeasurable (2 * ‖ε • w‖)
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_abs]; exact abs_normRemainder_le _ _)
      simpa [smul_eq_mul] using strong_law_ae (fun i ω => r w (X i ω - m)) hrint
        (fun i j hij => (hpair hij).comp hrm hrm) (fun i => (hid i).comp hrm)
    have hIlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, N.indicator 1 (X i ω - m)) atTop (𝓝 0) := by
      have hIm : Measurable fun z : E => N.indicator (1 : E → ℝ) (z - m) :=
        (measurable_one.indicator hNm).comp (measurable_id.sub_const m)
      have hIint : Integrable (fun ω => N.indicator (1 : E → ℝ) (X 0 ω - m)) μ := by
        refine Integrable.of_bound (hIm.comp (hX 0)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs]
        by_cases h : X 0 ω - m ∈ N <;> simp [h]
      have hI0 : ∫ ω, N.indicator (1 : E → ℝ) (X 0 ω - m) ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hdiff] with ω hω
        simp [hN, hω]
      have := strong_law_ae (fun i ω => N.indicator (1 : E → ℝ) (X i ω - m)) hIint
        (fun i j hij => (hpair hij).comp hIm hIm) (fun i => (hid i).comp hIm)
      rw [hI0] at this
      simpa [smul_eq_mul] using this
    filter_upwards [hLlim, (Filter.eventually_all_finset W).2 hrlim, hIlim] with ω h1 h2 h3
    have h1' : Tendsto (fun n => ‖L n ω - c‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero).1 h1
    have h2' := tendsto_finsetSum W h2
    have := ((h1'.add (h2'.const_mul ε⁻¹)).add_const (2 * δ₀)).add h3
    simpa [hA, ha] using this
  · -- the deterministic bound
    intro n ω hn hvε
    set vv := v n ω with hvv
    set Z : ℕ → E := fun i => X i ω - m with hZ
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    set s := Real.sqrt n with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hnpos
    have hn2 : (n : ℝ) = s ^ 2 := (Real.sq_sqrt hnpos.le).symm
    have hF1 : ∀ i, X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω = Z i - vv := by
      intro i; simp only [hZ, hvv, hv]; abel
    have hF2 : ∀ i, ‖Z i - vv‖ = normRemainder (Z i) vv + ‖Z i‖ - D (Z i) vv := by
      intro i; simp only [normRemainder, hD]; ring
    have hF3 : ∑ k ∈ Finset.range n, c (Z k) = n * c vv := by
      rw [← map_sum]
      have : ∑ k ∈ Finset.range n, Z k = (n : ℝ) • vv := by
        simp only [hZ, hvv, hv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          smul_sub, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul, Nat.cast_smul_eq_nsmul]
      rw [this, map_smul, smul_eq_mul]
    have hF4 : L n ω vv = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, D (Z i) vv := by
      simp [hL, hZ]
    set R := ∑ i ∈ Finset.range n, normRemainder (Z i) vv with hR
    have hT : s * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - δ) -
        s⁻¹ * (∑ k ∈ Finset.range n, (‖X k ω - m‖ - c (X k ω - m)) - n * δ) =
        s * ((n : ℝ)⁻¹ * R - (L n ω - c) vv) := by
      simp_rw [hF1, hF2]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      change _ - s⁻¹ * (∑ k ∈ Finset.range n, ‖Z k‖ - ∑ k ∈ Finset.range n, c (Z k) - _) = _
      rw [hF3, sub_apply, hF4, ← hR]
      rw [hn2]
      field_simp
      ring
    -- bound on the remainder sum
    have hbound : ∀ i, |normRemainder (Z i) vv| ≤ ‖vv‖ * (ε⁻¹ * ∑ w ∈ W, r w (Z i) +
        2 * δ₀ + N.indicator 1 (Z i)) := fun i =>
      abs_normRemainder_le_net hδ₀0.le hW hε (Z i) hvε
    have hRb : |R| ≤ ‖vv‖ * (ε⁻¹ * ∑ i ∈ Finset.range n, ∑ w ∈ W, r w (Z i) +
        n * (2 * δ₀) + ∑ i ∈ Finset.range n, N.indicator 1 (Z i)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hbound i).trans
        (le_of_eq ?_))
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hLc : |(L n ω - c) vv| ≤ ‖L n ω - c‖ * ‖vv‖ := by
      rw [← Real.norm_eq_abs]; exact (L n ω - c).le_opNorm vv
    have hAeq : A n ω = ‖L n ω - c‖ + (n : ℝ)⁻¹ * (ε⁻¹ * ∑ i ∈ Finset.range n,
        ∑ w ∈ W, r w (Z i) + n * (2 * δ₀) + ∑ i ∈ Finset.range n, N.indicator 1 (Z i)) := by
      simp only [hA, hZ]
      rw [Finset.sum_comm (s := Finset.range n), ← Finset.mul_sum]
      field_simp
      ring
    change |s * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - δ) -
        s⁻¹ * (∑ k ∈ Finset.range n, (‖X k ω - m‖ - c (X k ω - m)) - n * δ)| ≤
        s * ‖vv‖ * A n ω
    rw [hT, abs_mul, abs_of_pos hs0, hAeq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs0.le
    have hninv : 0 < (n : ℝ)⁻¹ := inv_pos.2 hnpos
    calc |(n : ℝ)⁻¹ * R - (L n ω - c) vv| ≤ (n : ℝ)⁻¹ * |R| + |(L n ω - c) vv| := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_pos hninv]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hRb hninv.le
          nlinarith

end MeanAbsDev
section Normal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Problem 3.13.4 (ii), and the normal limit in (iii)** (p. 584). Let `X₁, X₂, …` be i.i.d.
random vectors in a finite-dimensional real normed space `E` (the book: `ℝ^d` with the `ℓ_p`
norm) with `E‖X₁‖² < ∞`, mean `μ₀ = EX₁`, and let `Dₙ = n⁻¹ ∑ᵢ ‖Xᵢ − X̄ₙ‖`. Assume that the norm
is differentiable at `X₁ − μ₀` almost surely, and let `c = E Dφ(X₁ − μ₀)` be the mean derivative
of `φ = ‖·‖`. Then
`√n (Dₙ − E‖X₁ − μ₀‖) ⇝ N(0, v)`, `v = Var(‖X₁ − μ₀‖ − c(X₁ − μ₀))`.

The differentiability hypothesis is the "appropriate additional assumption" of the book: on
`E = ℝ` it says `P(X₁ = μ₀) = 0`, and then `c = P(X₁ > μ₀) − P(X₁ < μ₀)`. The proof is
elementary (the book's hint): `√n (Dₙ − δ)` equals the normalized sum of the i.i.d. variables
`‖Xᵢ − μ₀‖ − c(Xᵢ − μ₀)` up to a remainder that tends to `0` in probability
(`tendsto_measure_le_abs_meanAbsDev_remainder`), and the central limit theorem and Slutsky's
lemma conclude. The remainder is controlled by the convexity of the norm, a finite net of the
unit ball, the strong law of large numbers and Chebyshev's inequality. -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub {X : ℕ → Ω → E}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun u : E => ‖u‖) (X 0 ω - μ[X 0]))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 (Var[fun ω => ‖X 0 ω - μ[X 0]‖ -
      μ[fun ω => fderiv ℝ (fun u : E => ‖u‖) (X 0 ω - μ[X 0])] (X 0 ω - μ[X 0]); μ]).toNNReal)
      μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - μ[fun ω => ‖X 0 ω - μ[X 0]‖]))
      atTop G (fun _ => μ) μ' := by
  set m := μ[X 0] with hm
  set c := μ[fun ω => fderiv ℝ (fun u : E => ‖u‖) (X 0 ω - m)] with hc
  set δ := μ[fun ω => ‖X 0 ω - m‖] with hδ
  set g : E → ℝ := fun z => ‖z - m‖ - c (z - m) with hg
  have hgm : Measurable g :=
    ((measurable_id.sub_const m).norm.sub (c.continuous.measurable.comp
      (measurable_id.sub_const m)))
  set Y : ℕ → Ω → ℝ := fun i ω => g (X i ω) with hY
  have hX0m : MemLp (fun ω => X 0 ω - m) 2 μ := hX2.sub (memLp_const m)
  have hY2 : MemLp (Y 0) 2 μ := hX0m.norm.sub (c.comp_memLp' hX0m)
  have hYind : iIndepFun Y μ := hind.comp (fun _ => g) (fun _ => hgm)
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (hid i).comp hgm
  have hEY : μ[Y 0] = δ := by
    have h1 : Integrable (fun ω => X 0 ω - m) μ := hX0m.integrable one_le_two
    simp only [hY, hg]
    rw [integral_sub h1.norm (c.integrable_comp h1), c.integral_comp_comm h1,
      integral_sub (hX2.integrable one_le_two) (integrable_const m), integral_const]
    rw [probReal_univ, one_smul, sub_self, map_zero, sub_zero]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := Y) hG hY2 hYind hYid
  rw [hEY] at hclt
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ G hclt ?_ fun n => ?_
  · rw [tendstoInMeasure_iff_norm]
    intro κ hκ
    simpa [Real.norm_eq_abs, hY, hg] using
      tendsto_measure_le_abs_meanAbsDev_remainder hX hX2 hind hid hdiff hκ
  · refine Measurable.aemeasurable ?_
    refine measurable_const.mul ((measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ =>
      ((hX i).sub ((Finset.measurable_sum (Finset.range n) fun k _ => hX k).const_smul (n : ℝ)⁻¹)).norm)).sub
      measurable_const)

end Normal
section Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The derivative of `|·|` on `ℝ`, in Lean's convention (`0` at the origin):
`Dφ(y)z = sign(y) z`. -/
theorem fderiv_norm_real_apply (y z : ℝ) :
    fderiv ℝ (fun u : ℝ => ‖u‖) y z = (SignType.sign y : ℝ) * z := by
  have habs : (fun u : ℝ => ‖u‖) = fun u => |u| := funext fun u => Real.norm_eq_abs u
  rw [habs]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [fderiv_zero_of_not_differentiableAt not_differentiableAt_abs_zero]
    simp
  · rw [(hasDerivAt_abs hy).hasFDerivAt.fderiv]
    simp [mul_comm]

/-- **Problem 3.13.4 (ii)** (p. 584): for i.i.d. real `X₁, X₂, …` with `EX₁² < ∞` and
`P(X₁ = EX₁) = 0` (the additional assumption), the mean absolute deviation
`Dₙ = n⁻¹ ∑ᵢ |Xᵢ − X̄ₙ|` satisfies `√n (Dₙ − E|X₁ − μ₀|) ⇝ N(0, v)` with
`v = Var(|X₁ − μ₀| − s (X₁ − μ₀))`, `s = E sign(X₁ − μ₀) = P(X₁ > μ₀) − P(X₁ < μ₀)`.
Without the assumption the limit is in general not normal: an atom of `P` at `μ₀` contributes
`P{μ₀} √n |X̄ₙ − μ₀|` to the leading term (`tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real_dir`
in `EmpiricalProcess.Statistics.RandomEmpiricalMeanAbsDevDir`; non-normality not formalized). -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hatom : μ {ω | X 0 ω = μ[X 0]} = 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 (Var[fun ω => |X 0 ω - μ[X 0]| -
      μ[fun ω => (SignType.sign (X 0 ω - μ[X 0]) : ℝ)] * (X 0 ω - μ[X 0]); μ]).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        |X i ω - (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω| - μ[fun ω => |X 0 ω - μ[X 0]|]))
      atTop G (fun _ => μ) μ' := by
  set m := μ[X 0] with hm
  have hdiff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun u : ℝ => ‖u‖) (X 0 ω - m) := by
    have : ∀ᵐ ω ∂μ, X 0 ω ≠ m := by
      rw [ae_iff]; simpa using hatom
    filter_upwards [this] with ω hω
    have habs : (fun u : ℝ => ‖u‖) = fun u => |u| := funext fun u => Real.norm_eq_abs u
    rw [habs]
    exact differentiableAt_abs (sub_ne_zero.2 hω)
  have hsgn : Integrable (fun ω => fderiv ℝ (fun u : ℝ => ‖u‖) (X 0 ω - m)) μ :=
    Integrable.of_bound ((measurable_fderiv ℝ (fun u : ℝ => ‖u‖)).comp
      ((hX 0).sub_const m)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_fderiv_norm_le _)
  have hc : ∀ z : ℝ, μ[fun ω => fderiv ℝ (fun u : ℝ => ‖u‖) (X 0 ω - m)] z =
      μ[fun ω => (SignType.sign (X 0 ω - m) : ℝ)] * z := by
    intro z
    rw [ContinuousLinearMap.integral_apply hsgn, ← integral_mul_const]
    simp_rw [fderiv_norm_real_apply]
  have hG' : HasLaw G (gaussianReal 0 (Var[fun ω => ‖X 0 ω - m‖ -
      μ[fun ω => fderiv ℝ (fun u : ℝ => ‖u‖) (X 0 ω - m)] (X 0 ω - m); μ]).toNNReal) μ' := by
    simp_rw [hc, Real.norm_eq_abs]
    exact hG
  simpa [Real.norm_eq_abs, smul_eq_mul] using
    tendstoInDistribution_sqrt_mul_meanAbsDev_sub hX hX2 hind hid hdiff hG'

/-- **Non-vacuity of Problem 3.13.4 (ii)**: for the canonical i.i.d. standard normal sample
`Xᵢ(ω) = ωᵢ` on `(ℝ^ℕ, N(0, 1)^∞)`, `√n (Dₙ − E|X₁|) ⇝ N(0, v)`,
`v = Var(|X₁| − (E sign X₁) X₁)`, with every hypothesis discharged (finite second moment, no
atom at the mean). The limit is non-degenerate: `v ≠ 0` is
`variance_abs_sub_sign_mul_gaussian_ne_zero`. (By symmetry `E sign X₁ = 0` and
`v = Var|X₁| = 1 − 2/π`; these values are not derived.) -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_gaussian :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ω i - (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ω k| -
          (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => |ω 0 -
            (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => ω 0]|]))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (gaussianReal 0 (Var[fun ω : ℕ → ℝ => |ω 0 -
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => ω 0]| -
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => (SignType.sign (ω 0 -
          (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => ω 0]) : ℝ)] *
        (ω 0 - (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => ω 0]);
        Measure.infinitePi fun _ : ℕ => gaussianReal 0 1]).toNNReal) := by
  set P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1 with hP
  have hmap : ∀ i, P.map (fun ω : ℕ → ℝ => ω i) = gaussianReal 0 1 := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).map_eq
  have hXm : ∀ i, Measurable fun ω : ℕ → ℝ => ω i := fun i => measurable_pi_apply i
  have hid : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) P P := fun i =>
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hmap, hmap]⟩
  have hind : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id
  have hX2 : MemLp (fun ω : ℕ → ℝ => ω 0) 2 P := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hmap 0] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hXm 0).aemeasurable).1 this
  have hmean : P[fun ω : ℕ → ℝ => ω 0] = 0 := by
    calc P[fun ω : ℕ → ℝ => ω 0] = ∫ x, x ∂(P.map fun ω : ℕ → ℝ => ω 0) :=
          (integral_map (hXm 0).aemeasurable aestronglyMeasurable_id).symm
      _ = 0 := by rw [hmap 0]; exact integral_id_gaussianReal
  have hatom : P {ω | ω 0 = P[fun ω : ℕ → ℝ => ω 0]} = 0 := by
    rw [hmean]
    have h0 : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
    rw [← hmap 0, Measure.map_apply (hXm 0) (measurableSet_singleton 0)] at h0
    exact h0
  exact tendstoInDistribution_sqrt_mul_meanAbsDev_sub_real
    (X := fun i (ω : ℕ → ℝ) => ω i) hXm hX2 hind
    hid hatom HasLaw.id

/-- A non-constant continuous function of a standard normal variable: for all `s, c`,
`|x| − s x = c` fails on a set of positive `N(0, 1)` probability. -/
theorem not_ae_abs_sub_mul_eq_gaussian (s c : ℝ) :
    ¬ ∀ᵐ x ∂(gaussianReal 0 1), |x| - s * x = c := by
  intro h
  have hv : (fun x : ℝ => |x| - s * x) =ᵐ[volume] fun _ => c :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h
  have heq := (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).1 hv
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq (-1)
  norm_num at h0 h1 h2
  linarith

/-- **The limit in `tendstoInDistribution_sqrt_mul_meanAbsDev_sub_gaussian` is non-degenerate**:
its variance `v = Var(|X₁| − (E sign X₁) X₁)` is not `0`, since `|x| − s x` is not almost surely
constant under `N(0, 1)` for any `s`. -/
theorem variance_abs_sub_sign_mul_gaussian_ne_zero :
    Var[fun ω : ℕ → ℝ => |ω 0 -
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => ω 0]| -
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => (SignType.sign (ω 0 -
          (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => ω 0]) : ℝ)] *
        (ω 0 - (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)[fun ω => ω 0]);
        Measure.infinitePi fun _ : ℕ => gaussianReal 0 1] ≠ 0 := by
  set P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1 with hP
  have hmap : P.map (fun ω : ℕ → ℝ => ω 0) = gaussianReal 0 1 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) 0).map_eq
  have hXm : Measurable fun ω : ℕ → ℝ => ω 0 := measurable_pi_apply 0
  have hX2 : MemLp (fun ω : ℕ → ℝ => ω 0) 2 P := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hmap] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id hXm.aemeasurable).1 this
  set m := P[fun ω : ℕ → ℝ => ω 0] with hm
  set s := P[fun ω : ℕ → ℝ => (SignType.sign (ω 0 - m) : ℝ)] with hs
  have hY2 : MemLp (fun ω : ℕ → ℝ => |ω 0 - m| - s * (ω 0 - m)) 2 P := by
    have h1 : MemLp (fun ω : ℕ → ℝ => ω 0 - m) 2 P := hX2.sub (memLp_const m)
    exact h1.abs.sub (h1.const_mul s)
  intro hvar
  have hae := ae_eq_integral_of_variance_eq_zero hY2 hvar
  set C := P[fun ω : ℕ → ℝ => |ω 0 - m| - s * (ω 0 - m)]
  have hmeas : MeasurableSet {x : ℝ | |x - m| - s * (x - m) = C} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hg : ∀ᵐ x ∂(gaussianReal 0 1), |x - m| - s * (x - m) = C := by
    rw [← hmap, ae_map_iff hXm.aemeasurable hmeas]
    exact hae
  have hm0 : m = 0 := by
    calc m = ∫ x, x ∂(P.map fun ω : ℕ → ℝ => ω 0) :=
          (integral_map hXm.aemeasurable aestronglyMeasurable_id).symm
      _ = 0 := by rw [hmap]; exact integral_id_gaussianReal
  rw [hm0] at hg
  simp only [sub_zero] at hg
  exact not_ae_abs_sub_mul_eq_gaussian s C hg

end Real
section Inner

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **The normal limit in Problem 3.13.4 (iii) for the Euclidean norm** (`p = 2`, any `d`; more
generally any finite-dimensional real inner product space): the differentiability hypothesis
reduces to `P(X₁ = EX₁) = 0`, since the norm is differentiable away from `0`. -/
theorem tendstoInDistribution_sqrt_mul_meanAbsDev_sub_of_inner {X : ℕ → Ω → F}
    (hX : ∀ i, Measurable (X i)) (hX2 : MemLp (X 0) 2 μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hatom : μ {ω | X 0 ω = μ[X 0]} = 0)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 (Var[fun ω => ‖X 0 ω - μ[X 0]‖ -
      μ[fun ω => fderiv ℝ (fun u : F => ‖u‖) (X 0 ω - μ[X 0])] (X 0 ω - μ[X 0]); μ]).toNNReal)
      μ') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ - μ[fun ω => ‖X 0 ω - μ[X 0]‖]))
      atTop G (fun _ => μ) μ' := by
  refine tendstoInDistribution_sqrt_mul_meanAbsDev_sub hX hX2 hind hid ?_ hG
  have : ∀ᵐ ω ∂μ, X 0 ω ≠ μ[X 0] := by
    rw [ae_iff]; simpa using hatom
  filter_upwards [this] with ω hω
  exact ((contDiffAt_norm ℝ (sub_ne_zero.2 hω)).differentiableAt one_ne_zero)

end Inner

end RandomEmpirical

end EmpiricalProcess
