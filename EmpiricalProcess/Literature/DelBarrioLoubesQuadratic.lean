/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesVariance
import EmpiricalProcess.Literature.DelBarrioLoubesEfronStein

/-!
# del Barrio and Loubes (2019): a dual-representation functional with a nonzero remainder

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The abstract forms of Theorems 3.2 and 4.1 (`tendsto_mul_variance_remainder`,
`tendsto_mul_variance`, `tendstoInDistribution_sqrt_mul_sub`) concern a statistic `Tₙ` with a
dual representation `Tₙ(x) = sup_θ [n⁻¹ ∑_{j<n} a θ (xⱼ) + b θ]` and the remainder
`Rₙ = Tₙ − n⁻¹ ∑_{j<n} a₀(xⱼ)`. The non-vacuity examples of
`EmpiricalProcess.Literature.DelBarrioLoubesVariance` have `Rₙ = 0`. This file gives a family in
which the remainder is a genuinely nonlinear function of the sample, and verifies every
hypothesis, including the stability condition `hstab`.

## The quadratic functional

For a bounded measurable `h : 𝒳 → ℝ` with empirical mean `m̂ₙ = n⁻¹ ∑_{j<n} h(xⱼ)` and reals
`α ≥ 0`, `β`, `γ`, let `Tₙ = α m̂ₙ² + β m̂ₙ + γ` (`quadMean`). Convexity gives the dual
representation over `Θ = ℝ` with `a θ = (2αθ + β) h`, `b θ = γ − αθ²` (tangent lines), attained
at `θ = m̂ₙ`. With `p = E h(X₀)` and `a₀ = (2αp + β) h`,
`Rₙ = α (m̂ₙ − p)² + γ − α p²` (`remainder_quadMean`), which is not affine in the sample when
`α ≠ 0`.

For example, if `P` is supported on `{0, 1}` and `Q` is the uniform law on `[0, 1]`, the quantile
coupling gives `W₂²(Pₙ, Q) = m̂ₙ² − m̂ₙ + 1/3` with `h = id` on `{0, 1}`, i.e. `α = 1`, `β = −1`,
`γ = 1/3`; this identification is a remark, not formalized. `Q` then satisfies the paper's
condition (3), while `P` does not, so the example is outside the hypotheses of Theorem 4.1 and
illustrates the setting of Theorem 4.3 (finitely supported `P`).

## Main declarations

* `isDualRep_quadMean`, `remainder_quadMean`.
* `quadMean_hyps` — every hypothesis of the abstract theorems, including `hstab`, which here
  follows from `E(m̂ₙ − p)² = Var h(X₀)/n`.
* `tendsto_mul_variance_quadMean` — `n Var Tₙ → (2αp + β)² Var h(X₀)`.
* `tendstoInDistribution_quadMean` — `√n(Tₙ − E Tₙ) ⇝ N(0, (2αp + β)² Var h(X₀))`.
* `tendsto_mul_variance_remainder_quadMean` — `n Var Rₙ → 0`, the conclusion of Theorem 3.2
  in abstract form, for a remainder that is not identically constant.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {𝒳 : Type*}

/-- `α m̂ₙ² + β m̂ₙ + γ`, `m̂ₙ` the empirical mean of `h`. -/
noncomputable def quadMean (α β γ : ℝ) (h : 𝒳 → ℝ) (n : ℕ) (x : ℕ → 𝒳) : ℝ :=
  α * empiricalMean h n x ^ 2 + β * empiricalMean h n x + γ

theorem inv_mul_sum_const_mul (c : ℝ) (h : 𝒳 → ℝ) (n : ℕ) (x : ℕ → 𝒳) :
    (n : ℝ)⁻¹ * ∑ j ∈ range n, c * h (x j) = c * empiricalMean h n x := by
  rw [← mul_sum, empiricalMean]
  ring

/-- The tangent-line dual representation of `quadMean` (for `α ≥ 0`). -/
theorem isDualRep_quadMean {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ) (h : 𝒳 → ℝ) :
    IsDualRep (quadMean α β γ h) (fun θ y => (2 * α * θ + β) * h y) (fun θ => γ - α * θ ^ 2)
      (fun n x => empiricalMean h n x) where
  le n _ θ x := by
    simp only [dualObj, quadMean, inv_mul_sum_const_mul]
    nlinarith [mul_nonneg hα (sq_nonneg (empiricalMean h n x - θ))]
  eq n _ x := by
    simp only [dualObj, quadMean, inv_mul_sum_const_mul]
    ring

/-- The remainder of `quadMean` relative to `a₀ = (2αp + β) h` is
`α (m̂ₙ − p)² + γ − α p²`. -/
theorem remainder_quadMean (α β γ p : ℝ) (h : 𝒳 → ℝ) (n : ℕ) (x : ℕ → 𝒳) :
    remainder (quadMean α β γ h) (fun y => (2 * α * p + β) * h y) n x =
      α * (empiricalMean h n x - p) ^ 2 + γ - α * p ^ 2 := by
  simp only [remainder, quadMean, inv_mul_sum_const_mul]
  ring

theorem empiricalMean_update (h : 𝒳 → ℝ) {n i : ℕ} (hi : i < n) (x : ℕ → 𝒳) (z : 𝒳) :
    empiricalMean h n (Function.update x i z) =
      empiricalMean h n x + (n : ℝ)⁻¹ * (h z - h (x i)) := by
  simp only [empiricalMean]
  rw [sum_update_eq h hi]
  ring

/-- The increment bound for `quadMean`:
`incr ≤ 16 α² H² (3 (m̂ₙ − p)² + 8 H² n⁻²)` when `|h| ≤ H`. -/
theorem incr_quadMean_le {α : ℝ} (β : ℝ) (p : ℝ) {h : 𝒳 → ℝ} {H : ℝ} (hH : ∀ y, |h y| ≤ H)
    {n i : ℕ} (hi : i < n) (x : ℕ → 𝒳) (z : 𝒳) :
    incr (fun θ y => (2 * α * θ + β) * h y) (fun y => (2 * α * p + β) * h y)
        (fun n x => empiricalMean h n x) n i x z ≤
      16 * α ^ 2 * H ^ 2 * (3 * (empiricalMean h n x - p) ^ 2 + 8 * H ^ 2 * ((n : ℝ)⁻¹) ^ 2)
      := by
  simp only [incr, pdiff]
  rw [empiricalMean_update h hi]
  set m := empiricalMean h n x
  set u := h (x i)
  set v := h z
  set c := (n : ℝ)⁻¹
  have hu : u ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH _) 2
  have hv : v ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH _) 2
  have huv : (u - v) ^ 2 ≤ 4 * H ^ 2 := by nlinarith [sq_nonneg (u + v)]
  have e1 : ((2 * α * m + β) * u - (2 * α * p + β) * u -
      ((2 * α * m + β) * v - (2 * α * p + β) * v)) ^ 2 =
      4 * α ^ 2 * (m - p) ^ 2 * (u - v) ^ 2 := by ring
  have e2 : ((2 * α * (m + c * (v - u)) + β) * v - (2 * α * p + β) * v -
      ((2 * α * (m + c * (v - u)) + β) * u - (2 * α * p + β) * u)) ^ 2 =
      4 * α ^ 2 * (m + c * (v - u) - p) ^ 2 * (u - v) ^ 2 := by ring
  rw [e1, e2]
  have hm' : (m + c * (v - u) - p) ^ 2 ≤ 2 * (m - p) ^ 2 + 8 * H ^ 2 * c ^ 2 := by
    have : (c * (v - u)) ^ 2 ≤ c ^ 2 * (4 * H ^ 2) := by
      rw [mul_pow, sub_sq', ← sub_sq'] at *
      have : (v - u) ^ 2 = (u - v) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left huv (sq_nonneg _)
    nlinarith [sq_nonneg (m - p - c * (v - u))]
  have hA : 0 ≤ 4 * α ^ 2 := by positivity
  have h1 : 4 * α ^ 2 * (m - p) ^ 2 * (u - v) ^ 2 ≤ 4 * α ^ 2 * (m - p) ^ 2 * (4 * H ^ 2) :=
    mul_le_mul_of_nonneg_left huv (by positivity)
  have h2 : 4 * α ^ 2 * (m + c * (v - u) - p) ^ 2 * (u - v) ^ 2 ≤
      4 * α ^ 2 * (2 * (m - p) ^ 2 + 8 * H ^ 2 * c ^ 2) * (4 * H ^ 2) := by
    calc _ ≤ 4 * α ^ 2 * (m + c * (v - u) - p) ^ 2 * (4 * H ^ 2) :=
          mul_le_mul_of_nonneg_left huv (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hA) (by positivity)
  nlinarith [h1, h2]

theorem incr_quadMean_nonneg (α β p : ℝ) (h : 𝒳 → ℝ) (n i : ℕ) (x : ℕ → 𝒳) (z : 𝒳) :
    0 ≤ incr (fun θ y => (2 * α * θ + β) * h y) (fun y => (2 * α * p + β) * h y)
      (fun n x => empiricalMean h n x) n i x z := by
  simp only [incr]
  positivity

/-- The remainder of `quadMean` is not constant when `α ≠ 0`: if `(h a − p)² ≠ (h b − p)²`, the
remainders at the one-point samples `a` and `b` differ. -/
theorem remainder_quadMean_ne {α : ℝ} (hα : α ≠ 0) (β γ p : ℝ) (h : 𝒳 → ℝ) {a b : 𝒳}
    (hab : (h a - p) ^ 2 ≠ (h b - p) ^ 2) :
    remainder (quadMean α β γ h) (fun y => (2 * α * p + β) * h y) 1 (fun _ => a) ≠
      remainder (quadMean α β γ h) (fun y => (2 * α * p + β) * h y) 1 (fun _ => b) := by
  simp only [remainder_quadMean, empiricalMean, Nat.cast_one, inv_one, one_mul, sum_range_one]
  intro heq
  exact hab (mul_left_cancel₀ hα (by linarith))

section Probability

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

omit [IsProbabilityMeasure μ] in
theorem measurable_empiricalMean {h : 𝒳 → ℝ} (hm : Measurable h) (n : ℕ) :
    Measurable (empiricalMean h n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ => hm.comp (measurable_pi_apply j))

/-- `E(m̂ₙ − p)² = Var h(X₀)/n` for i.i.d. `X₀, X₁, …`, `p = E h(X₀)` and `n ≥ 1`. -/
theorem integral_sq_empiricalMean_sub (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ}
    (hH : ∀ y, |h y| ≤ H) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (empiricalMean h n (fun j => X j ω) - ∫ ω', h (X 0 ω') ∂μ) ^ 2 ∂μ =
      (n : ℝ)⁻¹ * Var[fun ω => h (X 0 ω); μ] := by
  let ξ : ℕ → Ω → ℝ := fun i ω => h (X i ω)
  have hξ2 : MemLp (ξ 0) 2 μ := MemLp.of_bound (hm.comp (hXm 0)).aestronglyMeasurable H
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hH (X 0 ω))
  have hξind : iIndepFun ξ μ := iIndepFun.comp hX (fun _ => h) fun _ => hm
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ := fun i => IdentDistrib.comp (hident i) hm
  have key := integral_sq_inv_sqrt_mul_sum_sub hξ2 hξind hξid hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ ω, (empiricalMean h n (fun j => X j ω) - ∫ ω', h (X 0 ω') ∂μ) ^ 2 =
      (n : ℝ)⁻¹ * ((Real.sqrt n)⁻¹ * (∑ i ∈ range n, ξ i ω - n * ∫ ω', ξ 0 ω' ∂μ)) ^ 2 := by
    intro ω
    simp only [empiricalMean, ξ]
    rw [mul_pow, inv_pow, Real.sq_sqrt hn'.le]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, key]

/-- Every hypothesis of the abstract Theorems 3.2 and 4.1 holds for `quadMean` with
`a₀ = (2αp + β) h`, `p = E h(X₀)`. -/
theorem quadMean_hyps (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (β γ : ℝ) {h : 𝒳 → ℝ}
    (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H) :
    (∀ n, Measurable (quadMean α β γ h n)) ∧
      (∃ C, ∀ n x, |quadMean α β γ h n x| ≤ C) ∧
      (∀ n, DependsOn (quadMean α β γ h n) (range n : Set ℕ)) ∧
      Measurable (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y) ∧
      (∃ K, ∀ y, |(2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y| ≤ K) ∧
      (∀ n, ∀ i < n, Integrable (fun ω => incr (fun θ y => (2 * α * θ + β) * h y)
        (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y) (fun n x => empiricalMean h n x)
        n i (fun j => X j ω) (X (n + i) ω)) μ) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, incr
        (fun θ y => (2 * α * θ + β) * h y) (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y)
        (fun n x => empiricalMean h n x) n i (fun j => X j ω) (X (n + i) ω) ∂μ)
        atTop (𝓝 0) := by
  set p := ∫ ω, h (X 0 ω) ∂μ
  have hmean : ∀ n x, |empiricalMean h n x| ≤ H := fun n x => abs_inv_mul_sum_le hH n x
  have hEm := measurable_empiricalMean hm
  refine ⟨fun n => ?_, ⟨|α| * H ^ 2 + |β| * H + |γ|, fun n x => ?_⟩, fun n x y hxy => ?_,
    measurable_const.mul hm, ⟨|2 * α * p + β| * H, fun y => ?_⟩, fun n i hi => ?_, ?_⟩
  · exact ((measurable_const.mul ((hEm n).pow_const 2)).add
      (measurable_const.mul (hEm n))).add measurable_const
  · simp only [quadMean]
    have h1 := hmean n x
    have h2 : |empiricalMean h n x ^ 2| ≤ H ^ 2 := abs_sq_le_of_le h1
    calc _ ≤ |α * empiricalMean h n x ^ 2| + |β * empiricalMean h n x| + |γ| :=
          abs_add_three _ _ _
      _ ≤ _ := by
          rw [abs_mul, abs_mul]
          gcongr
  · simp only [quadMean, empiricalMean]
    rw [sum_congr rfl fun j hj => by rw [hxy j (by simpa using hj)]]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hH y) (abs_nonneg _)
  · -- integrability: bounded and measurable
    have hmeas : Measurable fun x : ℕ → 𝒳 => incr (fun θ y => (2 * α * θ + β) * h y)
        (fun y => (2 * α * p + β) * h y) (fun n x => empiricalMean h n x) n i x (x (n + i)) := by
      simp only [incr, pdiff]
      have hu : Measurable fun x : ℕ → 𝒳 => h (x i) := hm.comp (measurable_pi_apply i)
      have hv : Measurable fun x : ℕ → 𝒳 => h (x (n + i)) := hm.comp (measurable_pi_apply _)
      have hm1 : Measurable fun x : ℕ → 𝒳 => empiricalMean h n x := hEm n
      have hm2 : Measurable fun x : ℕ → 𝒳 => empiricalMean h n
          (Function.update x i (x (n + i))) := (hEm n).comp (measurable_update_copy n i)
      fun_prop
    refine integrable_of_abs_le (hmeas.comp (measurable_pi_iff.2 hXm))
      (C := 16 * α ^ 2 * H ^ 2 * (3 * (H + |p|) ^ 2 + 8 * H ^ 2 * ((n : ℝ)⁻¹) ^ 2))
      fun ω => ?_
    rw [abs_of_nonneg (incr_quadMean_nonneg _ _ _ _ _ _ _ _)]
    refine (incr_quadMean_le β p hH hi _ _).trans ?_
    have : (empiricalMean h n (fun j => X j ω) - p) ^ 2 ≤ (H + |p|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hmean _ _) le_rfl)) 2
    gcongr
  · -- stability: `E(m̂ₙ − p)² = Var h(X₀)/n → 0`
    set V := Var[fun ω => h (X 0 ω); μ]
    have hbound : ∀ n : ℕ, 0 < n → (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, incr
        (fun θ y => (2 * α * θ + β) * h y) (fun y => (2 * α * p + β) * h y)
        (fun n x => empiricalMean h n x) n i (fun j => X j ω) (X (n + i) ω) ∂μ ≤
        16 * α ^ 2 * H ^ 2 * (3 * ((n : ℝ)⁻¹ * V) + 8 * H ^ 2 * ((n : ℝ)⁻¹) ^ 2) := by
      intro n hn
      have hsq := integral_sq_empiricalMean_sub hXm hX hident hm hH hn
      have hi1 : Integrable (fun ω => (empiricalMean h n (fun j => X j ω) - p) ^ 2) μ :=
        integrable_of_abs_le ((((hEm n).comp (measurable_pi_iff.2 hXm)).sub
          measurable_const).pow_const 2) (C := (H + |p|) ^ 2) fun ω => abs_sq_le_of_le
            ((abs_sub _ _).trans (add_le_add (hmean _ _) le_rfl))
      have hterm : ∀ i ∈ range n, ∫ ω, incr (fun θ y => (2 * α * θ + β) * h y)
          (fun y => (2 * α * p + β) * h y) (fun n x => empiricalMean h n x) n i
          (fun j => X j ω) (X (n + i) ω) ∂μ ≤
          16 * α ^ 2 * H ^ 2 * (3 * ((n : ℝ)⁻¹ * V) + 8 * H ^ 2 * ((n : ℝ)⁻¹) ^ 2) := by
        intro i hi
        rw [show (n : ℝ)⁻¹ * V = ∫ ω, (empiricalMean h n (fun j => X j ω) - p) ^ 2 ∂μ
          from hsq.symm]
        have hle := fun ω => incr_quadMean_le (α := α) β p hH (mem_range.1 hi)
          (fun j => X j ω) (X (n + i) ω)
        refine (integral_mono_of_nonneg (Eventually.of_forall fun ω =>
          incr_quadMean_nonneg _ _ _ _ _ _ _ _) ?_ (Eventually.of_forall hle)).trans
          (le_of_eq ?_)
        · exact ((hi1.const_mul 3).add (integrable_const _)).const_mul _
        · rw [integral_const_mul, integral_add (hi1.const_mul 3) (integrable_const _),
            integral_const_mul, integral_const]
          simp
      calc _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ range n,
            16 * α ^ 2 * H ^ 2 * (3 * ((n : ℝ)⁻¹ * V) + 8 * H ^ 2 * ((n : ℝ)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
        _ = _ := by
            rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
    have hlim : Tendsto (fun n : ℕ =>
        16 * α ^ 2 * H ^ 2 * (3 * ((n : ℝ)⁻¹ * V) + 8 * H ^ 2 * ((n : ℝ)⁻¹) ^ 2))
        atTop (𝓝 0) := by
      have h0 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have := ((h0.mul_const V).const_mul 3).add ((h0.pow 2).const_mul (8 * H ^ 2))
      simpa using this.const_mul (16 * α ^ 2 * H ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun n => mul_nonneg (by positivity)
        (sum_nonneg fun i _ => integral_nonneg fun ω => incr_quadMean_nonneg _ _ _ _ _ _ _ _)
    · filter_upwards [eventually_gt_atTop 0] with n hn using hbound n hn

/-- `n Var Tₙ → (2αp + β)² Var h(X₀)` for `Tₙ = α m̂ₙ² + β m̂ₙ + γ`, `α ≥ 0`, `p = E h(X₀)`
(Theorem 4.1, first display, in abstract form, for this functional). -/
theorem tendsto_mul_variance_quadMean (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ)
    {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => quadMean α β γ h n (fun j => X j ω); μ])
      atTop (𝓝 ((2 * α * ∫ ω, h (X 0 ω) ∂μ + β) ^ 2 * Var[fun ω => h (X 0 ω); μ])) := by
  obtain ⟨hTm, ⟨C, hTC⟩, hTd, ha₀m, ⟨K, ha₀K⟩, hint, hstab⟩ :=
    quadMean_hyps (α := α) hXm hX hident β γ hm hH
  have h := tendsto_mul_variance hXm hX hident (isDualRep_quadMean hα β γ h) hTm hTC hTd ha₀m
    ha₀K hint hstab
  rwa [variance_const_mul] at h

/-- `√n(Tₙ − E Tₙ) ⇝ N(0, (2αp + β)² Var h(X₀))` for `Tₙ = α m̂ₙ² + β m̂ₙ + γ`, `α ≥ 0`,
`p = E h(X₀)` (Theorem 4.1, second display, in abstract form, for this functional). -/
theorem tendstoInDistribution_quadMean (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α) (β γ : ℝ)
    {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 ((2 * α * ∫ ω, h (X 0 ω) ∂μ + β) ^ 2 *
      Var[fun ω => h (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (quadMean α β γ h n (fun j => X j ω) - ∫ ω', quadMean α β γ h n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨hTm, ⟨C, hTC⟩, hTd, ha₀m, ⟨K, ha₀K⟩, hint, hstab⟩ :=
    quadMean_hyps (α := α) hXm hX hident β γ hm hH
  refine tendstoInDistribution_sqrt_mul_sub hXm hX hident (isDualRep_quadMean hα β γ h) hTm
    hTC hTd ha₀m ha₀K hint hstab ?_
  rwa [variance_const_mul]

/-- `n Var Rₙ → 0` (Theorem 3.2 in abstract form) for the nonlinear remainder
`Rₙ = α (m̂ₙ − p)² + γ − α p²` of `quadMean`. -/
theorem tendsto_mul_variance_remainder_quadMean (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {α : ℝ} (hα : 0 ≤ α)
    (β γ : ℝ) {h : 𝒳 → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ y, |h y| ≤ H) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder (quadMean α β γ h)
      (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y) n (fun j => X j ω) -
      ∫ ω', remainder (quadMean α β γ h) (fun y => (2 * α * ∫ ω, h (X 0 ω) ∂μ + β) * h y) n
        (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨hTm, ⟨C, hTC⟩, hTd, ha₀m, ⟨K, ha₀K⟩, hint, hstab⟩ :=
    quadMean_hyps (α := α) hXm hX hident β γ hm hH
  exact tendsto_mul_variance_remainder hXm hX (isDualRep_quadMean hα β γ h) hTm hTC hTd ha₀m
    ha₀K hint hstab

end Probability

/-- Non-vacuity on the canonical product space: `P = N(0, 1)`, `h = symmClamp 1` (bounded,
nonconstant), `α = 1`, `β = −1`, `γ = 1/3` (the shape of the `W₂²` remark of the module
docstring); `n Var Tₙ → (2p − 1)² Var h(X₀)` and `n Var Rₙ → 0`, while the remainder is not
constant (`remainder_quadMean_ne`, e.g. at `a = 1`, `b = −1` when `p ≠ 0`, and at `a = 1`,
`b = 0` when `p = 0`). -/
example :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun x : ℕ → ℝ => quadMean 1 (-1) (1 / 3) (symmClamp 1) n
      (fun j => x j); Measure.infinitePi fun _ : ℕ => gaussianReal 0 1]) atTop
      (𝓝 ((2 * 1 * ∫ x, symmClamp 1 ((fun x : ℕ → ℝ => x 0) x)
        ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) + -1) ^ 2 *
        Var[fun x : ℕ → ℝ => symmClamp 1 (x 0); Measure.infinitePi fun _ : ℕ => gaussianReal 0 1]))
      ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, (remainder (quadMean 1 (-1) (1 / 3) (symmClamp 1))
      (fun y => (2 * 1 * ∫ x, symmClamp 1 ((fun x : ℕ → ℝ => x 0) x)
        ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) + -1) * symmClamp 1 y) n
        (fun j => x j) -
      ∫ x', remainder (quadMean 1 (-1) (1 / 3) (symmClamp 1))
        (fun y => (2 * 1 * ∫ x, symmClamp 1 ((fun x : ℕ → ℝ => x 0) x)
          ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) + -1) * symmClamp 1 y) n
        (fun j => x' j) ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) atTop (𝓝 0) := by
  have hXm : ∀ i, Measurable fun x : ℕ → ℝ => x i := measurable_pi_apply
  have hX : iIndepFun (fun i (x : ℕ → ℝ) => x i)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) :=
    iIndepFun_infinitePi (X := fun _ (y : ℝ) => y) fun _ => measurable_id
  have hmap : ∀ i, (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
      (fun x : ℕ → ℝ => x i) = gaussianReal 0 1 := fun i => Measure.infinitePi_map_eval _ i
  have hident : ∀ i, IdentDistrib (fun x : ℕ → ℝ => x i) (fun x : ℕ → ℝ => x 0)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) := fun i =>
    { aemeasurable_fst := (hXm i).aemeasurable
      aemeasurable_snd := (hXm 0).aemeasurable
      map_eq := by rw [hmap, hmap] }
  have hH : ∀ y, |symmClamp 1 y| ≤ 1 := abs_symmClamp_le zero_le_one
  exact ⟨tendsto_mul_variance_quadMean (X := fun i (x : ℕ → ℝ) => x i) hXm hX hident
      zero_le_one (-1) (1 / 3) (measurable_symmClamp 1) hH,
    tendsto_mul_variance_remainder_quadMean (X := fun i (x : ℕ → ℝ) => x i) hXm hX hident
      zero_le_one (-1) (1 / 3) (measurable_symmClamp 1) hH⟩

end EmpiricalProcess.DelBarrioLoubes
