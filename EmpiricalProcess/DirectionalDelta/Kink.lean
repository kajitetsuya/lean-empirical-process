/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.DirectionalDelta.Basic
import EmpiricalProcess.Weak.LInfty

/-!
# Fang and Santos (2019): a map that is not Hadamard directionally differentiable

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Section 2.3.1, display (17) and the surrounding text, p. 386 (a
simplification of the regression kink model of Hansen (2017)).

For `Y = |Z − β₀| α₀ + ε`, the forecast map `φ(α, β)(z) = |z − β| α`, `z ∈ B`, sends
`θ = (α, β) ∈ ℝ²` to `ℓ^∞(B)`, for a bounded `B ⊆ ℝ` containing `β₀` in its interior. At each
fixed `z` the forecast is a Hadamard directionally differentiable function of `(α, β)`
(display (17)), but `φ : ℝ² → ℓ^∞(B)` is not Hadamard directionally differentiable at
`(α₀, β₀)`, because (17) fails to hold uniformly in `z ∈ B`. The paper states this without a
condition on `α₀`; it needs `α₀ ≠ 0` (see the deviations below).

## Main declarations

* `kinkForecast B hB θ` — the map `φ : ℝ² → ℓ^∞(B)`; `kinkForecastDeriv` — the pointwise
  derivative of (17).
* `hadamardDirDiff_kinkForecast_apply` — display (17): at a fixed `z`, `(α, β) ↦ |z − β| α` is
  Hadamard directionally differentiable at every `(α₀, β₀)` tangentially to `ℝ²`.
* `not_hadamardDirDiff_kinkForecast` — the claim of p. 386: for `α₀ ≠ 0` and `β₀` in the
  interior of `B`, `φ` is not Hadamard directionally differentiable at `(α₀, β₀)` tangentially
  to any set containing a direction that moves `β`, for any candidate derivative.

## Conventions and deviations

* `ℝ²` is `ℝ × ℝ` with the sup norm (all norms on `ℝ²` are equivalent, and Definition 2.1 depends
  only on the topology).
* **`α₀ ≠ 0`** is a hypothesis of the negative result that the paper does not state. It is
  necessary: at `α₀ = 0` the difference quotient is `a_n |z − β₀ − t_n η_n|`, which converges to
  `a |z − β₀|` uniformly in `z ∈ B`, so `φ` is Hadamard directionally differentiable there.
* The negative result is slightly stronger than the paper's: it holds tangentially to any `D₀`
  containing some `(a, η)` with `η ≠ 0`, not only `D₀ = ℝ²`.
* The paper's statement that `√n(φ(θ̂_n) − φ(θ₀))` does not converge in distribution in
  `ℓ^∞(B)` (p. 386) is not formalized.
-/

namespace EmpiricalProcess

open Filter Topology Set Metric

/-- The forecast map of Fang and Santos (2019, p. 386): `φ(α, β) = (z ↦ |z − β| α)` as an
element of `ℓ^∞(B)` for a bounded `B ⊆ ℝ`. -/
noncomputable def kinkForecast (B : Set ℝ) (hB : Bornology.IsBounded B) (θ : ℝ × ℝ) :
    LInf B :=
  ⟨fun z => |(z : ℝ) - θ.2| * θ.1, by
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    refine memℓp_infty_iff.2 ⟨(R + |θ.2|) * |θ.1|, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz : |(z : ℝ)| ≤ R := by simpa [Real.dist_eq] using hR z.2
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)⟩

@[simp] theorem kinkForecast_apply (B : Set ℝ) (hB : Bornology.IsBounded B) (θ : ℝ × ℝ)
    (z : B) : kinkForecast B hB θ z = |(z : ℝ) - θ.2| * θ.1 := rfl

/-- The derivative in display (17) of Fang and Santos (2019, p. 386) at a fixed `z`:
`(a, η) ↦ a |z − β₀| + α₀ d(η)`, with `d(η) = η` if `z < β₀`, `|η|` if `z = β₀`, and `−η` if
`z > β₀` (the paper writes `(1{z < β₀} + 1{z = β₀}|η|/η − 1{z > β₀}) η α₀ + |z − β₀| a`). -/
noncomputable def kinkForecastDeriv (z α₀ β₀ : ℝ) (h : ℝ × ℝ) : ℝ :=
  h.1 * |z - β₀| + α₀ * (if z < β₀ then h.2 else if z = β₀ then |h.2| else -h.2)

theorem continuous_kinkForecastDeriv (z α₀ β₀ : ℝ) : Continuous (kinkForecastDeriv z α₀ β₀) := by
  unfold kinkForecastDeriv
  split_ifs <;> fun_prop

/-- The difference quotient of `(α, β) ↦ |z − β| α`, split into an `α`-part and a `β`-part. -/
theorem kink_quotient_eq (z α₀ β₀ t a η : ℝ) (ht : t ≠ 0) :
    t⁻¹ * (|z - (β₀ + t * η)| * (α₀ + t * a) - |z - β₀| * α₀) =
      a * |z - β₀ - t * η| + α₀ * (t⁻¹ * (|z - β₀ - t * η| - |z - β₀|)) := by
  rw [show z - (β₀ + t * η) = z - β₀ - t * η by ring]
  field_simp
  ring

/-- **Display (17)** of Fang and Santos (2019, p. 386): at a fixed `z`, the forecast
`(α, β) ↦ |z − β| α` is Hadamard directionally differentiable at every `(α₀, β₀)` tangentially to
`ℝ²`, with derivative `kinkForecastDeriv z α₀ β₀`. -/
theorem hadamardDirDiff_kinkForecast_apply (z α₀ β₀ : ℝ) :
    HadamardDirDiff (fun θ : ℝ × ℝ => |z - θ.2| * θ.1) univ (α₀, β₀) univ
      (kinkForecastDeriv z α₀ β₀) where
  continuousOn := (continuous_kinkForecastDeriv z α₀ β₀).continuousOn
  tendsto := by
    intro t h h₀ _ ht ht0 hh _
    have h1 : Tendsto (fun n => (h n).1) atTop (𝓝 h₀.1) := (continuous_fst.tendsto _).comp hh
    have h2 : Tendsto (fun n => (h n).2) atTop (𝓝 h₀.2) := (continuous_snd.tendsto _).comp hh
    have hth : Tendsto (fun n => t n * (h n).2) atTop (𝓝 0) := by simpa using ht0.mul h2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    simp only [kink_quotient_eq z α₀ β₀ _ _ _ (ht _).ne']
    have hA : Tendsto (fun n => (h n).1 * |z - β₀ - t n * (h n).2|) atTop
        (𝓝 (h₀.1 * |z - β₀|)) := by
      refine h1.mul ?_
      have := (tendsto_const_nhds (x := z - β₀)).sub hth
      rw [sub_zero] at this
      exact (continuous_abs.tendsto _).comp this
    unfold kinkForecastDeriv
    refine hA.add (Tendsto.const_mul _ ?_)
    rcases lt_trichotomy z β₀ with hz | hz | hz
    · simp only [hz, ite_true]
      have hev : ∀ᶠ n in atTop, z - β₀ - t n * (h n).2 < 0 := by
        have : Tendsto (fun n => z - β₀ - t n * (h n).2) atTop (𝓝 (z - β₀)) := by
          simpa using tendsto_const_nhds.sub hth
        exact this.eventually (gt_mem_nhds (by linarith))
      refine h2.congr' (hev.mono fun n hn => ?_)
      beta_reduce
      rw [abs_of_neg hn, abs_of_neg (by linarith : z - β₀ < 0)]
      field_simp [(ht n).ne']
      ring
    · subst hz
      simp only [lt_irrefl, ite_false, ite_true]
      refine ((continuous_abs.tendsto _).comp h2).congr fun n => ?_
      simp only [Function.comp, sub_self, zero_sub, abs_neg, abs_zero, sub_zero, abs_mul,
        abs_of_pos (ht n)]
      field_simp [(ht n).ne']
    · simp only [hz.not_gt, hz.ne', ite_false]
      have hev : ∀ᶠ n in atTop, 0 < z - β₀ - t n * (h n).2 := by
        have : Tendsto (fun n => z - β₀ - t n * (h n).2) atTop (𝓝 (z - β₀)) := by
          simpa using tendsto_const_nhds.sub hth
        exact this.eventually (lt_mem_nhds (by linarith))
      refine h2.neg.congr' (hev.mono fun n hn => ?_)
      beta_reduce
      rw [abs_of_pos hn, abs_of_pos (by linarith : 0 < z - β₀)]
      field_simp [(ht n).ne']
      ring

/-- `|c − t η| = |c| − t |η|` when `c` and `η` have the same strict sign and `t|η| ≤ |c|`. -/
theorem abs_sub_mul_eq_of_mul_pos {c η t : ℝ} (hcη : 0 < c * η)
    (hle : t * |η| ≤ |c|) : |c - t * η| = |c| - t * |η| := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hcη.ne') with hc | hc
  · have hη : η < 0 := by nlinarith
    rw [abs_of_neg hc, abs_of_neg hη] at *
    rw [abs_of_nonpos (by nlinarith)]
    ring
  · have hη : 0 < η := by nlinarith
    rw [abs_of_pos hc, abs_of_pos hη] at *
    rw [abs_of_nonneg (by nlinarith)]

/-- **The forecast map is not Hadamard directionally differentiable** (Fang and Santos (2019),
p. 386): for `α₀ ≠ 0` and `β₀` in the interior of a bounded `B ⊆ ℝ`, the map
`φ(α, β) = (z ↦ |z − β| α) : ℝ² → ℓ^∞(B)` is not Hadamard directionally differentiable at
`(α₀, β₀)` tangentially to any `D₀` containing a direction `(a, η)` with `η ≠ 0`, whatever the
candidate derivative `φ'`. Along `t_n ↓ 0` and the constant direction `(a, η)`, the difference
quotient at `z_n = β₀ + t_n η/2` stays at distance `|α₀| |η|` from the pointwise limit, so
(17) is not uniform in `z`. -/
theorem not_hadamardDirDiff_kinkForecast {B : Set ℝ} (hB : Bornology.IsBounded B)
    {α₀ β₀ : ℝ} (hα : α₀ ≠ 0) (hβ : β₀ ∈ interior B) {D₀ : Set (ℝ × ℝ)}
    (hD₀ : ∃ h ∈ D₀, h.2 ≠ 0) (φ' : ℝ × ℝ → LInf B) :
    ¬ HadamardDirDiff (kinkForecast B hB) univ (α₀, β₀) D₀ φ' := by
  intro hφ
  obtain ⟨⟨a, η⟩, hD, hη⟩ := hD₀
  simp only at hη
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior β₀ hβ
  have hηpos : 0 < |η| := abs_pos.2 hη
  set t : ℕ → ℝ := fun n => ε / (|η| + 1) * (1 / ((n : ℝ) + 1)) with ht_def
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / (|η| + 1))
    rwa [mul_zero] at this
  have htη : ∀ n, t n * |η| < ε := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h2 : |η| / (|η| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc t n * |η| = ε * (|η| / (|η| + 1)) * (1 / ((n : ℝ) + 1)) := by
          simp only [ht_def]; ring
      _ ≤ ε * (|η| / (|η| + 1)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < ε := by nlinarith
  -- The points `z_m = β₀ + t_m η/2` lie in `B`.
  have hzB : ∀ m, β₀ + t m * η / 2 ∈ B := fun m => by
    refine interior_subset (hball ?_)
    rw [mem_ball, Real.dist_eq, show β₀ + t m * η / 2 - β₀ = t m * η / 2 by ring, abs_div,
      abs_mul, abs_of_pos (htpos m), abs_two]
    linarith [htη m]
  set z : ℕ → B := fun m => ⟨β₀ + t m * η / 2, hzB m⟩ with hz_def
  have hconv := hφ.tendsto t (fun _ => (a, η)) (a, η) hD htpos ht0 tendsto_const_nhds
    (fun _ => trivial)
  set g := φ' (a, η)
  set q : ℕ → LInf B := fun n => (t n)⁻¹ •
    (kinkForecast B hB ((α₀, β₀) + t n • (a, η)) - kinkForecast B hB (α₀, β₀)) with hq_def
  have hq : ∀ n (w : B), q n w = a * |(w : ℝ) - β₀ - t n * η| +
      α₀ * ((t n)⁻¹ * (|(w : ℝ) - β₀ - t n * η| - |(w : ℝ) - β₀|)) := by
    intro n w
    rw [← kink_quotient_eq _ _ _ _ _ _ (htpos n).ne']
    rfl
  -- Pointwise limit at each `z_m`: `g(z_m) = a t_m |η|/2 − α₀ |η|`.
  have hgz : ∀ m, g (z m) = a * (t m * |η| / 2) - α₀ * |η| := by
    intro m
    have hlim := tendsto_apply_of_tendsto_linf hconv (z m)
    have hc : 0 < (t m * η / 2) * η := by
      have := mul_pos (htpos m) (mul_self_pos.2 hη); nlinarith
    have hcabs : |t m * η / 2| = t m * |η| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (htpos m), abs_two]
    have hev : ∀ᶠ n in atTop, q n (z m) = a * (t m * |η| / 2 - t n * |η|) - α₀ * |η| := by
      have hsmall : ∀ᶠ n in atTop, t n * |η| ≤ t m * |η| / 2 := by
        have : Tendsto (fun n => t n * |η|) atTop (𝓝 0) := by simpa using ht0.mul_const |η|
        exact this.eventually (ge_mem_nhds (by have := htpos m; positivity))
      filter_upwards [hsmall] with n hn
      rw [hq]
      simp only [hz_def, show β₀ + t m * η / 2 - β₀ = t m * η / 2 by ring]
      rw [abs_sub_mul_eq_of_mul_pos hc (by rw [hcabs]; exact hn), hcabs]
      field_simp [(htpos n).ne']
      ring
    have hlim' : Tendsto (fun n => q n (z m)) atTop
        (𝓝 (a * (t m * |η| / 2 - 0 * |η|) - α₀ * |η|)) := by
      refine Tendsto.congr' (EventuallyEq.symm hev) ?_
      exact ((tendsto_const_nhds.sub (ht0.mul_const _)).const_mul a).sub tendsto_const_nhds
    rw [zero_mul, sub_zero] at hlim'
    exact tendsto_nhds_unique hlim hlim'
  -- At `z_m` the quotient `q_m` itself is `a t_m |η|/2`.
  have hqz : ∀ m, q m (z m) = a * (t m * |η| / 2) := by
    intro m
    rw [hq]
    simp only [hz_def, show β₀ + t m * η / 2 - β₀ = t m * η / 2 by ring]
    rw [show t m * η / 2 - t m * η = -(t m * η / 2) by ring, abs_neg, sub_self, mul_zero,
      mul_zero, add_zero, abs_div, abs_mul, abs_of_pos (htpos m), abs_two]
  -- Hence `‖q_m − g‖ ≥ |α₀| |η|` for every `m`, contradicting convergence.
  have hnorm : Tendsto (fun n => ‖q n - g‖) atTop (𝓝 0) := by
    simpa using (hconv.sub_const g).norm
  have hlow : ∀ m, |α₀| * |η| ≤ ‖q m - g‖ := by
    intro m
    have := abs_apply_sub_le (q m) g (z m)
    rw [hqz, hgz] at this
    rw [← abs_mul]
    calc |α₀ * η| = |a * (t m * |η| / 2) - (a * (t m * |η| / 2) - α₀ * |η|)| := by
          rw [show a * (t m * |η| / 2) - (a * (t m * |η| / 2) - α₀ * |η|) = α₀ * |η| by ring,
            abs_mul, abs_mul, abs_abs]
      _ ≤ ‖q m - g‖ := this
  have hpos : 0 < |α₀| * |η| := mul_pos (abs_pos.2 hα) hηpos
  obtain ⟨m, hm⟩ := (hnorm.eventually (gt_mem_nhds hpos)).exists
  exact absurd (hlow m) (not_le.2 hm)

/-- **Non-vacuity** of `not_hadamardDirDiff_kinkForecast`: `B = [−1, 1]`, `(α₀, β₀) = (1, 0)`,
tangentially to `ℝ²`. -/
theorem not_hadamardDirDiff_kinkForecast_example (φ' : ℝ × ℝ → LInf (Icc (-1 : ℝ) 1)) :
    ¬ HadamardDirDiff (kinkForecast (Icc (-1) 1) (Metric.isBounded_Icc _ _)) univ (1, 0) univ φ' :=
  not_hadamardDirDiff_kinkForecast _ one_ne_zero
    (by rw [interior_Icc]; constructor <;> norm_num) ⟨(0, 1), mem_univ _, one_ne_zero⟩ φ'

end EmpiricalProcess
