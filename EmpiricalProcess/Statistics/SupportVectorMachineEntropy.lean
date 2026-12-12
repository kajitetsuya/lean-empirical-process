/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SupportVectorMachineRate
import EmpiricalProcess.Statistics.PenalizedSmoothingParameter

/-!
# The modulus (3.4.31): localization radius and entropy of the hinge class

van der Vaart and Wellner (2023), §3.4.12, the discussion of the modulus (3.4.31) (p. 466). The
rate theorem for support vector machines (`svm_rate`) needs a bound on the modulus
`φₙ(δ) = E* sup {|𝔾ₙ(m_θ − m_{θₙ})| : ‖θ‖_ℍ < δ/λₙ, ‖m_θ − m_θ₀‖_{P,2} ≤ ρ(δ)^{1/2}}`, with the
hinge loss `m_θ(x, y) = (1 − yθ(x))⁺` and the margin radius `ρ(δ)` of Lemma 3.4.29. The book
bounds it by entropy integrals, using three facts proved here.

## Main results

* `sqrt_marginRadius_le`: the `L₂` radius of the localization (with the explicit constants `5`
  and `18` of the formalized margin bound, where Lemma 3.4.29 states `≲`),
  `ρ(δ)^{1/2} ≤ √5 √B δ + √18 C^{1/(2ϰ+2)} δ^{ϰ/(ϰ+1)}` when `‖θ − θ₀‖_∞ ≤ B`.
* `sqrt_marginRadius_le_localized`: with `B = k δ/λ + 1` (`k = sup_x √K(x, x)`, by (3.4.32)),
  `ρ(δ)^{1/2} ≤ √5 (√k δ^{3/2}/√λ + δ) + √18 C^{1/(2ϰ+2)} δ^{ϰ/(ϰ+1)}`: the entropy integral can
  be computed over `(0, c sₙ(δ))` with `sₙ(δ) = δ^{3/2}/λ^{1/2} + δ + δ^{ϰ/(ϰ+1)}`.
* `lipschitzWith_hingeVecMap`, `coveringNumber_hingeVec_le`: "because the map `θ ↦ m_θ` is
  Lipschitz, the entropy of a class of functions `m_θ` is bounded by the entropy of the
  corresponding class of functions `θ`": `N(ε, {m_θ : θ ∈ S}, L₂(ℙₙ)) ≤ N(ε, S, L₂(ℙₙ))` for
  every set `S` of classifiers and all data, the empirical `L₂` distances being Euclidean
  distances of the vectors `classifierVec`, `hingeVec`.

## Deviations and remarks

* The book's `sₙ(δ) = δ^{3/2}/λₙ^{1/2} + δ^{ϰ/(ϰ+1)}` omits the term `δ`; it is absorbed by
  `δ^{ϰ/(ϰ+1)}` for `δ ≤ 1`. Example 3.4.36 (p. 471) includes it.
* The entropy transfer is stated for the empirical `L₂(ℙₙ)` distance, which is what a chaining
  bound for the symmetrized process uses; the same `1`-Lipschitz argument gives it for any
  `L₂(Q)` and for the uniform distance.

## Not formalized

The maximal inequality (Theorem 2.14.17) that turns these facts into a bound on `φₙ`, and the
entropy of RKHS balls (Theorems 2.7.4 and 2.7.16) used in Examples 3.4.35 and 3.4.36.
-/

namespace EmpiricalProcess.SupportVectorMachines

open MeasureTheory Metric
open scoped ENNReal NNReal

variable {𝒳 : Type*}

/-! ### The localization radius of (3.4.31) -/

/-- `√(x + y) ≤ √x + √y` for `x, y ≥ 0`. -/
theorem sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, mul_nonneg (Real.sqrt_nonneg x)
    (Real.sqrt_nonneg y)]

/-- `√((δ²)^e) = δ^e` for `δ ≥ 0`. -/
theorem sqrt_rpow_sq_eq {δ e : ℝ} (hδ : 0 ≤ δ) : √((δ ^ 2) ^ e) = δ ^ e := by
  have h : (δ ^ 2) ^ e = (δ ^ e) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ, mul_comm, Real.rpow_mul hδ, Real.rpow_natCast]
  rw [h, Real.sqrt_sq (Real.rpow_nonneg hδ e)]

/-- **The `L₂` radius in the modulus (3.4.31)** (p. 466): the root of the margin radius
`ρ(δ) = 5Bδ² + 18 C^{1/(ϰ+1)} δ^{2ϰ/(ϰ+1)}` of Lemma 3.4.29 is at most
`√5 √B δ + √18 C^{1/(2ϰ+2)} δ^{ϰ/(ϰ+1)}`. -/
theorem sqrt_marginRadius_le {B C kap δ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    √(marginRadius B C kap δ) ≤
      √5 * √B * δ + √18 * √(C ^ (1 / (kap + 1))) * δ ^ (kap / (kap + 1)) := by
  unfold marginRadius
  have h1 : 0 ≤ 5 * B * δ ^ 2 := by positivity
  refine (sqrt_add_le_sqrt_add_sqrt h1 (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hδ,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), sqrt_rpow_sq_eq hδ]

/-- **The localized radius of (3.4.31) for a kernel bounded on the diagonal** (p. 466): with
`‖θ − θ₀‖_∞ ≤ B = k δ/λ + 1`, where `k = sup_x √K(x, x)` (by (3.4.32), `‖θ‖_∞ ≤ k ‖θ‖_ℍ < k δ/λ`),
`√B δ ≤ √k δ^{3/2}/√λ + δ`, so the entropy integral in the modulus can be computed over
`(0, c (δ^{3/2}/√λ + δ + δ^{ϰ/(ϰ+1)}))`. The book's `sₙ(δ) = δ^{3/2}/λ^{1/2} + δ^{ϰ/(ϰ+1)}`
omits the term `δ`, which is absorbed by `δ^{ϰ/(ϰ+1)}` for `δ ≤ 1`. -/
theorem sqrt_marginRadius_le_localized {k lam C kap δ : ℝ} (hk : 0 ≤ k) (hlam : 0 < lam)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    √(marginRadius (k * (δ / lam) + 1) C kap δ) ≤
      √5 * (√k * δ * √(δ / lam) + δ) + √18 * √(C ^ (1 / (kap + 1))) * δ ^ (kap / (kap + 1)) := by
  refine (sqrt_marginRadius_le (by positivity) hC hδ).trans (add_le_add_left ?_ _)
  have h := sqrt_add_le_sqrt_add_sqrt (x := k * (δ / lam)) (y := 1) (by positivity) zero_le_one
  rw [Real.sqrt_one, Real.sqrt_mul hk] at h
  calc √5 * √(k * (δ / lam) + 1) * δ ≤ √5 * (√k * √(δ / lam) + 1) * δ := by gcongr
    _ = √5 * (√k * δ * √(δ / lam) + δ) := by ring

/-! ### Entropy of the hinge class -/

/-- The vector `(n^{−1/2} θ(xᵢ))ᵢ ∈ ℝⁿ`; Euclidean distances are `L₂(ℙₙ)` distances. -/
noncomputable def classifierVec {n : ℕ} (z : Fin n → 𝒳 × Bool) (θ : 𝒳 → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (√(n : ℝ))⁻¹ * θ (z i).1

/-- The vector `(n^{−1/2} m_θ(zᵢ))ᵢ ∈ ℝⁿ` of hinge losses. -/
noncomputable def hingeVec {n : ℕ} (z : Fin n → 𝒳 × Bool) (θ : 𝒳 → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (√(n : ℝ))⁻¹ * hingeLoss θ (z i)

/-- The hinge map on vectors, `u ↦ (n^{−1/2} (1 − yᵢ √n uᵢ)⁺)ᵢ`. -/
noncomputable def hingeVecMap {n : ℕ} (z : Fin n → 𝒳 × Bool) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (√(n : ℝ))⁻¹ * max 0 (1 - sgnB (z i).2 * (√(n : ℝ) * u i))

/-- The hinge vector of `θ` is the hinge map applied to the classifier vector of `θ`. -/
theorem hingeVecMap_classifierVec {n : ℕ} (z : Fin n → 𝒳 × Bool) (θ : 𝒳 → ℝ) :
    hingeVecMap z (classifierVec z θ) = hingeVec z θ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; ext i; exact i.elim0
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
  ext i
  change (√(n : ℝ))⁻¹ * max 0 (1 - sgnB (z i).2 * (√(n : ℝ) * ((√(n : ℝ))⁻¹ * θ (z i).1))) =
    (√(n : ℝ))⁻¹ * hingeLoss θ (z i)
  rw [mul_inv_cancel_left₀ hs]
  rfl

/-- The hinge map on vectors is `1`-Lipschitz. -/
theorem lipschitzWith_hingeVecMap {n : ℕ} (z : Fin n → 𝒳 × Bool) :
    LipschitzWith 1 (hingeVecMap z) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  change |(√(n : ℝ))⁻¹ * max 0 (1 - sgnB (z i).2 * (√(n : ℝ) * u i)) -
    (√(n : ℝ))⁻¹ * max 0 (1 - sgnB (z i).2 * (√(n : ℝ) * v i))| ^ 2 ≤ |u i - v i| ^ 2
  rw [← mul_sub, abs_mul, max_comm 0, max_comm 0]
  have hm := abs_max_sub_max_le_abs (1 - sgnB (z i).2 * (√(n : ℝ) * u i))
    (1 - sgnB (z i).2 * (√(n : ℝ) * v i)) 0
  have hsg : |sgnB (z i).2| = 1 := by cases (z i).2 <;> simp [sgnB]
  have he : |1 - sgnB (z i).2 * (√(n : ℝ) * u i) - (1 - sgnB (z i).2 * (√(n : ℝ) * v i))| =
      √(n : ℝ) * |u i - v i| := by
    rw [show 1 - sgnB (z i).2 * (√(n : ℝ) * u i) - (1 - sgnB (z i).2 * (√(n : ℝ) * v i)) =
      -(sgnB (z i).2 * (√(n : ℝ) * (u i - v i))) by ring, abs_neg, abs_mul, hsg, one_mul,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [he] at hm
  have hle : |(√(n : ℝ))⁻¹| * |max (1 - sgnB (z i).2 * (√(n : ℝ) * u i)) 0 -
      max (1 - sgnB (z i).2 * (√(n : ℝ) * v i)) 0| ≤ |u i - v i| := by
    rw [abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases (Real.sqrt_nonneg (n : ℝ)).lt_or_eq with hs | hs
    · rw [inv_mul_le_iff₀ hs]; exact hm
    · rw [← hs, inv_zero, zero_mul]; exact abs_nonneg _
  exact pow_le_pow_left₀ (by positivity) hle 2

/-- **Entropy of the hinge class** (p. 466: "because the map `θ ↦ m_θ` is Lipschitz, the entropy
of a class of functions `m_θ` is bounded by the entropy of the corresponding class of functions
`θ`"), for the empirical `L₂(ℙₙ)` distance: `N(ε, {m_θ : θ ∈ S}, L₂(ℙₙ)) ≤ N(ε, S, L₂(ℙₙ))`. -/
theorem coveringNumber_hingeVec_le {n : ℕ} (z : Fin n → 𝒳 × Bool) (S : Set (𝒳 → ℝ))
    (ε : ℝ≥0) :
    coveringNumber ε (hingeVec z '' S) ≤ coveringNumber ε (classifierVec z '' S) := by
  have h := EmpiricalProcess.PenalizedSmoothingParameter.coveringNumber_image_le_of_lipschitzWith
    (lipschitzWith_hingeVecMap z) ε (classifierVec z '' S)
  rw [one_mul, Set.image_image] at h
  simpa only [hingeVecMap_classifierVec] using h

/-- **Non-vacuity of `coveringNumber_hingeVec_le`**: for one observation `z = (0, true)` on
`𝒳 = ℝ` and the classifiers `θ_t(x) = t`, `t ∈ [0, 3]`, the hinge class `{(1 − t)⁺}` takes the
two different vectors at `t = 0` and `t = 1` (values `1` and `0`), so the class is not a single
point, and the covering-number bound applies to it. -/
theorem coveringNumber_hingeVec_nonvacuous :
    hingeVec (fun _ : Fin 1 => ((0 : ℝ), true)) (fun _ => 0) ≠
      hingeVec (fun _ : Fin 1 => ((0 : ℝ), true)) (fun _ => 1) ∧
    coveringNumber 0 (hingeVec (fun _ : Fin 1 => ((0 : ℝ), true)) ''
        {θ | ∃ t ∈ Set.Icc (0 : ℝ) 3, θ = fun _ => t}) ≤
      coveringNumber 0 (classifierVec (fun _ : Fin 1 => ((0 : ℝ), true)) ''
        {θ | ∃ t ∈ Set.Icc (0 : ℝ) 3, θ = fun _ => t}) := by
  refine ⟨fun h => ?_, coveringNumber_hingeVec_le _ _ _⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simp [hingeVec, hingeLoss, sgnB] at this

end EmpiricalProcess.SupportVectorMachines
