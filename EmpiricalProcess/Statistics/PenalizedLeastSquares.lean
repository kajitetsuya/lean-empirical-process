/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SievedMEstimators

/-!
# Penalized least-squares regression

van der Vaart and Wellner (2023), §3.4.9 "Penalized Least-Squares Regression" (pp. 451–454).
Observations `Yᵢ = θ₀(xᵢ) + eᵢ`, `i < n`, with fixed design points; the estimator `θ̂ₙ`
minimizes `ℙₙ(Y − θ)² + λₙ² J²(θ)` for a penalty `J ≥ 0` (the book: the Sobolev seminorm
`J²(θ) = ∫₀¹ (θ⁽ᵏ⁾)²`). The book applies Theorem 3.4.6 with the criterion
`Mₙ(θ) = 2ℙₙ(θ − θ₀)e − ℙₙ(θ − θ₀)²`, the centring `M̄ₙ(θ) = −ℙₙ(θ − θ₀)²`, the empirical
`L₂`-distance `dₙ`, and the modulus (3.4.21) of the multiplier process over
`{θ : ℙₙ(θ − θ₀)² < δ², J(θ) < δ/λₙ}`, centered at an approximation `θₙ` of `θ₀`.

## Main results

* `penLSCrit_eq`: the reduction (p. 451): minimizing the penalized sum of squares is
  maximizing `2ℙₙ(θ − θ₀)e − ℙₙ(θ − θ₀)² − λ²J²(θ)`.
* `boundedOuterProb_penalizedLeastSquares`: **the rate theorem** from Theorem 3.4.6, for an
  arbitrary penalty and arbitrary errors: if the modulus (3.4.21) is bounded by `φₙ` with the
  rate equation `φₙ(δₙ) ≤ C sₙ δₙ²`, and the approximation `θₙ` satisfies
  `‖θₙ − θ₀‖_{ℙₙ,2} ≤ δₙ` and `λₙ J(θₙ) ≤ K δₙ`, then
  `max(‖θ̂ₙ − θ₀‖_{ℙₙ,2}, λₙ J(θ̂ₙ)) = O*_P(δₙ)`.
* `sobolevModulus_scaling`, `sobolevModulus_rate`, `lam_mul_rpow_eq`: the rate computations of
  pp. 452–453 for the modulus `φₙ(δ) = (1 + δ/λₙ)^{1/(2k)} δ^{1−1/(2k)}`, with
  `δₙ = n^{−β/(2β+1)}` and `λₙ = n^{−k/(2β+1)}`, `0 < β ≤ k`.
* `boundedOuterProb_penalizedLeastSquares_smooth`: the book's conclusion (pp. 452–453): the
  penalized estimator attains `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(n^{−β/(2β+1)})` for every `β ≤ k`,
  given an approximation `θₙ` with `‖θₙ − θ₀‖_{ℙₙ,2} ≤ δₙ` and `J(θₙ) ≤ B δₙ^{1−k/β}`; the case
  `β = k`, `θₙ = θ₀` is the book's case `J(θ₀) < ∞`.
* Non-vacuity: `penalizedLeastSquares_nonvacuous` (a location model with an exact penalized
  minimizer).

## Generality relative to the book

* The errors are arbitrary (the book: i.i.d. normal); the error law enters only through the
  modulus hypothesis. The penalty `Jₙ ≥ 0` is arbitrary and may depend on `n`; the parameter
  set `Sₙ` is arbitrary; `θ̂ₙ` need only be an `O*_P(δₙ²)`-near minimizer and need not be
  measurable; the normalizer `sₙ` is general.
* In the smoothness corollary `k` is any real number `≥ 1/2` (the book: the integer order of
  the Sobolev penalty) and `β ∈ (0, k]` real; the modulus constant `A` is explicit.
* The conclusion includes the penalty rate `λₙ J(θ̂ₙ) = O*_P(δₙ)` (p. 453, "Theorem 3.4.6 also
  yields").

## Not formalized (hypotheses here)

* The modulus bound itself: sub-Gaussianity of the multiplier process for normal errors
  (Corollary 2.2.9), the entropy of Sobolev balls (Theorem 2.7.4), the equivalence of the
  empirical and uniform norms on polynomials under the design condition (Problem 3.4.8), and
  the shift argument for `θ₀ ∈ C^β` (p. 453–454). These give the modulus
  `φₙ(δ) ≲ (1 + δ/λₙ)^{1/(2k)} δ^{1−1/(2k)}` assumed in the smoothness corollary.
* The construction of the approximations `θₙ` by convolution (p. 453) and the identification of
  the minimizer as a natural spline.
-/

namespace EmpiricalProcess.PenalizedLeastSquares

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MEstimators (BoundedOuterProb)
open SievedMEstimators ConvexRegression

variable {𝒳 : Type*} {n : ℕ}

/-! ### The criterion -/

/-- The penalized least-squares criterion `ℙₙ(Y − θ)² + λ²J²(θ)` (p. 451). -/
noncomputable def penLSCrit (x : Fin n → 𝒳) (Y : Fin n → ℝ) (lam : ℝ) (J : (𝒳 → ℝ) → ℝ)
    (θ : 𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * sumSq x Y θ + lam ^ 2 * J θ ^ 2

/-- **The reduction** (p. 451): with `Yᵢ = θ₀(xᵢ) + eᵢ`,
`2ℙₙ(θ − θ₀)e − ℙₙ(θ − θ₀)² − λ²J²(θ) = ℙₙe² − (ℙₙ(Y − θ)² + λ²J²(θ))`, so the penalized
least-squares estimator maximizes the left side. -/
theorem penLSCrit_eq (x : Fin n → 𝒳) (e : Fin n → ℝ) (θ0 θ : 𝒳 → ℝ) (lam : ℝ)
    (J : (𝒳 → ℝ) → ℝ) :
    (2 * empInner x e (fun z => θ z - θ0 z) - empSq x θ θ0) - lam ^ 2 * J θ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i, e i ^ 2 - penLSCrit x (response x θ0 e) lam J θ := by
  rw [lsCrit_eq, penLSCrit]
  ring

/-- `⟨e, θ − θ₀⟩ₙ − ⟨e, θ₁ − θ₀⟩ₙ = ⟨e, θ − θ₁⟩ₙ`. -/
theorem empInner_sub_sub (x : Fin n → 𝒳) (e : Fin n → ℝ) (θ0 θ1 θ : 𝒳 → ℝ) :
    empInner x e (fun z => θ z - θ0 z) - empInner x e (fun z => θ1 z - θ0 z) =
      empInner x e (fun z => θ z - θ1 z) := by
  simp only [empInner, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The modulus (3.4.21) (p. 451): `sup {s |⟨e, θ − θ₁⟩ₙ| : θ ∈ S, d(θ) < δ, λ J(θ) < δ}`;
for `s = √n`, `d = ‖· − θ₀‖_{ℙₙ,2}` and `θ₁ = θₙ` it is the book's supremum
`sup |n^{-1/2} ∑ (θ − θₙ)(xᵢ) eᵢ|` over `ℙₙ(θ − θ₀)² < δ²`, `J(θ) < δ/λ`. -/
noncomputable def penMultSup (S : Set (𝒳 → ℝ)) (d J : (𝒳 → ℝ) → ℝ) (lam s : ℝ)
    (x : Fin n → 𝒳) (e : Fin n → ℝ) (θ1 : 𝒳 → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (θ : 𝒳 → ℝ) (_ : θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ),
    ENNReal.ofReal (s * |empInner x e (fun z => θ z - θ1 z)|)

/-- The shifted modulus of Theorem 3.4.6 (with `c = 0`) for the least-squares criterion is at
most twice the multiplier modulus (3.4.21). -/
theorem shiftModSup_ls_le (S : Set (𝒳 → ℝ)) (d J : (𝒳 → ℝ) → ℝ) (lam : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (x : Fin n → 𝒳) (e : Fin n → ℝ) (θ0 θ1 : 𝒳 → ℝ) (δ : ℝ) :
    shiftModSup S d J lam 0 s (fun θ => (2 * empInner x e (fun z => θ z - θ0 z) -
      empSq x θ θ0) - -empSq x θ θ0) θ1 δ ≤ 2 * penMultSup S d J lam s x e θ1 δ := by
  unfold shiftModSup
  refine iSup₂_le fun θ hθ => ?_
  have hle : ENNReal.ofReal (s * |empInner x e (fun z => θ z - θ1 z)|) ≤
      penMultSup S d J lam s x e θ1 δ :=
    le_iSup₂_of_le (f := fun θ (_ : θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ) =>
      ENNReal.ofReal (s * |empInner x e (fun z => θ z - θ1 z)|)) θ hθ le_rfl
  refine le_trans ?_ (mul_le_mul_right hle 2)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : (2 * empInner x e (fun z => θ z - θ0 z) - empSq x θ θ0 - -empSq x θ θ0) -
      (2 * empInner x e (fun z => θ1 z - θ0 z) - empSq x θ1 θ0 - -empSq x θ1 θ0) =
        2 * empInner x e (fun z => θ z - θ1 z) := by
    rw [← empInner_sub_sub x e θ0 θ1 θ]; ring
  rw [key, zero_mul, sub_zero]
  have := le_abs_self (empInner x e (fun z => θ z - θ1 z))
  nlinarith [mul_le_mul_of_nonneg_left this hs]

/-! ### The rate theorem -/

/-- **Penalized least squares: rate of convergence** (§3.4.9, pp. 451–453, via Theorem 3.4.6).
Fixed design `xₙ`, arbitrary errors `eₙ`, `Yᵢ = θ₀(xᵢ) + eᵢ`, penalties `Jₙ ≥ 0`, smoothing
parameters `λₙ ≥ 0`, parameter sets `Sₙ`, and `θ̂ₙ ∈ Sₙ` nearly minimizing the penalized
criterion relative to an approximation `θₙ` of `θ₀`:
`ℙₙ(Y − θ̂ₙ)² + λₙ²Jₙ²(θ̂ₙ) ≤ ℙₙ(Y − θₙ)² + λₙ²Jₙ²(θₙ) + O*_P(δₙ²)`. Suppose, for large `n`,
`‖θₙ − θ₀‖_{ℙₙ,2} ≤ δₙ`, `λₙ Jₙ(θₙ) ≤ K δₙ`, and the modulus (3.4.21) satisfies
`E* sup {sₙ |⟨e, θ − θₙ⟩ₙ| : θ ∈ Sₙ, ‖θ − θ₀‖ₙ < δ, λₙJₙ(θ) < δ} ≤ φₙ(δ)` for `δ > δₙ`,
with `φₙ(tδₙ) ≤ t^α φₙ(δₙ)` (`t > 1`, `α < 2`) and `φₙ(δₙ) ≤ C sₙ δₙ²`. Then
`max(‖θ̂ₙ − θ₀‖_{ℙₙ,2}, λₙ Jₙ(θ̂ₙ)) = O*_P(δₙ)`.

The book's two applications take `θₙ = θ₀` (`J(θ₀) < ∞`) and `θₙ` a smoothed `θ₀`
(`θ₀ ∈ C^β`), with `sₙ = √n`. No assumption on the errors is used in this deduction. -/
theorem boundedOuterProb_penalizedLeastSquares {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (x : ∀ n, Fin n → 𝒳)
    (e : ∀ n, Ω n → Fin n → ℝ) (θ0 : 𝒳 → ℝ) (S : ℕ → Set (𝒳 → ℝ)) (θ1 : ℕ → 𝒳 → ℝ)
    (θh : ∀ n, Ω n → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ S n) (J : ℕ → (𝒳 → ℝ) → ℝ)
    (hJ : ∀ n θ, 0 ≤ J n θ) (lam : ℕ → ℝ) (hlam : ∀ n, 0 ≤ lam n) (δ s : ℕ → ℝ)
    (φ : ℕ → ℝ → ℝ) {α C K : ℝ} (hα : α < 2) (hC : 0 ≤ C)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hdisc : ∀ᶠ n in atTop, empNorm (x n) (θ1 n) θ0 ≤ δ n)
    (hpen1 : ∀ᶠ n in atTop, lam n * J n (θ1 n) ≤ K * δ n)
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) (fun ω =>
      penMultSup (S n) (fun θ => empNorm (x n) θ θ0) (J n) (lam n) (s n) (x n) (e n ω) (θ1 n)
        δ') ≤ ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0
      ((penLSCrit (x n) (response (x n) θ0 (e n ω)) (lam n) (J n) (θh n ω) -
        penLSCrit (x n) (response (x n) θ0 (e n ω)) (lam n) (J n) (θ1 n)) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω =>
      max (empNorm (x n) (θh n ω) θ0) (lam n * J n (θh n ω)) / δ n := by
  have key := penalized_rate μ S (fun _ => θ0) θ1 θh hθh
    (fun n ω θ => 2 * empInner (x n) (e n ω) (fun z => θ z - θ0 z) - empSq (x n) θ θ0)
    (fun n _ θ => -empSq (x n) θ θ0) (fun n _ θ => empNorm (x n) θ θ0) (fun n _ θ => J n θ)
    (fun n _ θ => hJ n θ) lam hlam (fun n _ => lam n) (fun _ => univ) (fun _ => -1) δ s
    (fun n δ' => 2 * φ n δ') le_rfl one_pos hα (C := 2 * C) (by positivity) hδ hs ?_ ?_
    (by simp) ?_ ?_ ?_ ?_
  · refine boundedOuterProb_div_of_event (fun n ω => (Real.sqrt_nonneg _).trans
      (le_max_left _ _)) hδ (hδ.mono fun n h => by linarith) fun ε hε => ?_
    obtain ⟨R, hR⟩ := key ε hε
    refine ⟨max R 0 * (1 + K), ?_⟩
    filter_upwards [hR, hpen1, hδ] with n hn hpn hδn
    refine le_trans (measure_mono fun ω hω => ?_) hn
    obtain ⟨_, h2⟩ := hω
    refine ⟨le_rfl, lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Real.sqrt_nonneg _), ?_⟩
    have hJ1 : 0 ≤ lam n * J n (θ1 n) := mul_nonneg (hlam n) (hJ n _)
    calc R * (δ n + lam n * J n (θ1 n)) ≤ max R 0 * (δ n + lam n * J n (θ1 n)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max R 0 * (δ n + K * δ n) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
      _ = max R 0 * (1 + K) * δ n := by ring
      _ < _ := h2
  · refine Eventually.of_forall fun n ω θ _ _ => ?_
    simp only [empSq_self, neg_zero, sub_zero]
    rw [← sq_empNorm]
  · filter_upwards [hdisc] with n hn ω
    simp only [empSq_self, neg_zero, zero_sub, neg_neg]
    rw [← sq_empNorm]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
  · filter_upwards [hmod, hs] with n hn hsn δ' hδ'
    simp only [indicator_univ]
    calc outerLIntegral (μ n) (fun ω => shiftModSup (S n) (fun θ => empNorm (x n) θ θ0) (J n)
          (lam n) 0 (s n) (fun θ => (2 * empInner (x n) (e n ω) (fun z => θ z - θ0 z) -
            empSq (x n) θ θ0) - -empSq (x n) θ θ0) (θ1 n) δ')
        ≤ outerLIntegral (μ n) (fun ω => 2 * penMultSup (S n) (fun θ => empNorm (x n) θ θ0)
            (J n) (lam n) (s n) (x n) (e n ω) (θ1 n) δ') :=
          outerLIntegral_mono fun ω => shiftModSup_ls_le _ _ _ _ hsn.le _ _ _ _ _
      _ ≤ 2 * ENNReal.ofReal (φ n δ') :=
          (outerLIntegral_const_mul_le _ _).trans (by gcongr; exact hn δ' hδ')
      _ = ENNReal.ofReal (2 * φ n δ') := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · filter_upwards [hφ] with n hn t ht
    have := hn t ht
    nlinarith
  · filter_upwards [hrate] with n hn
    nlinarith
  · refine hnear.of_abs_le_mul zero_le_one fun n ω => ?_
    rw [one_mul]
    apply le_of_eq
    congr 3
    have h1 := penLSCrit_eq (x n) (e n ω) θ0 (θ1 n) (lam n) (J n)
    have h2 := penLSCrit_eq (x n) (e n ω) θ0 (θh n ω) (lam n) (J n)
    linarith

/-! ### The rate computations (pp. 452–453) -/

/-- The modulus `φ(δ) = (1 + δ/λ)^a δ^{1−a}` (`a = 1/(2k)` in the book) satisfies the scaling
bound of Theorem 3.4.6 with `α = 1`: `φ(tδ) ≤ t φ(δ)` for `t ≥ 1`, for every `a ≥ 0`. -/
theorem sobolevModulus_scaling {lam δ a t : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ) (ha0 : 0 ≤ a)
    (ht : 1 ≤ t) :
    (1 + t * δ / lam) ^ a * (t * δ) ^ (1 - a) ≤ t * ((1 + δ / lam) ^ a * δ ^ (1 - a)) := by
  have ht0 : 0 < t := by linarith
  have h1 : 1 + t * δ / lam ≤ t * (1 + δ / lam) := by
    rw [mul_add, mul_one, mul_div_assoc]; linarith
  have h2 : (1 + t * δ / lam) ^ a ≤ t ^ a * (1 + δ / lam) ^ a := by
    rw [← Real.mul_rpow ht0.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h1 ha0
  rw [Real.mul_rpow ht0.le hδ]
  calc (1 + t * δ / lam) ^ a * (t ^ (1 - a) * δ ^ (1 - a))
      ≤ t ^ a * (1 + δ / lam) ^ a * (t ^ (1 - a) * δ ^ (1 - a)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = t ^ (a + (1 - a)) * ((1 + δ / lam) ^ a * δ ^ (1 - a)) := by
        rw [Real.rpow_add ht0]; ring
    _ = t * ((1 + δ / lam) ^ a * δ ^ (1 - a)) := by
        rw [show a + (1 - a) = 1 by ring, Real.rpow_one]

/-- **The rate equation** (pp. 452–453): for `n ≥ 1`, `k ≥ 1/2`, `0 < β ≤ k`,
`δ = n^{−β/(2β+1)}` and `λ = n^{−k/(2β+1)}`, the modulus satisfies
`(1 + δ/λ)^{1/(2k)} δ^{1−1/(2k)} ≤ 2 √n δ²`. For `β = k` (so `λ = δ = n^{−k/(2k+1)}`) this is
the book's case `J(θ₀) < ∞`; for `β < k` the book's case `θ₀ ∈ C^β`. -/
theorem sobolevModulus_rate {n : ℕ} (hn : 1 ≤ n) {k β : ℝ} (hk : 1 / 2 ≤ k) (hβ : 0 < β)
    (hβk : β ≤ k) :
    (1 + (n : ℝ) ^ (-β / (2 * β + 1)) / (n : ℝ) ^ (-k / (2 * β + 1))) ^ (1 / (2 * k)) *
        ((n : ℝ) ^ (-β / (2 * β + 1))) ^ (1 - 1 / (2 * k)) ≤
      2 * Real.sqrt n * ((n : ℝ) ^ (-β / (2 * β + 1))) ^ 2 := by
  set N : ℝ := (n : ℝ) with hNdef
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have hk0 : 0 < k := by linarith
  have hp : 0 < 2 * β + 1 := by linarith
  set a : ℝ := 1 / (2 * k) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; linarith
  set δ := N ^ (-β / (2 * β + 1)) with hδ
  set lam := N ^ (-k / (2 * β + 1)) with hlam
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hN _
  have hl0 : 0 < lam := Real.rpow_pos_of_pos hN _
  -- `δ/λ = N^{(k − β)/(2β+1)} ≥ 1`
  have hq : δ / lam = N ^ ((k - β) / (2 * β + 1)) := by
    rw [hδ, hlam, ← Real.rpow_sub hN]; congr 1; ring
  have hq1 : 1 ≤ δ / lam := by
    rw [hq]; exact Real.one_le_rpow hN1 (div_nonneg (by linarith) hp.le)
  have hle : 1 + δ / lam ≤ 2 * (δ / lam) := by linarith
  -- `δ · (δ/λ)^a / δ^a ... ` reduces to powers of `N`
  have hpow : (δ / lam) ^ a * δ ^ (1 - a) = Real.sqrt N * δ ^ 2 := by
    rw [hq, hδ, ← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le, ← Real.rpow_add hN,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    congr 1
    rw [ha]
    field_simp
    ring
  calc (1 + δ / lam) ^ a * δ ^ (1 - a) ≤ (2 * (δ / lam)) ^ a * δ ^ (1 - a) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hle ha0) (by positivity)
    _ = 2 ^ a * ((δ / lam) ^ a * δ ^ (1 - a)) := by
        rw [Real.mul_rpow zero_le_two (by positivity)]; ring
    _ ≤ 2 * ((δ / lam) ^ a * δ ^ (1 - a)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two ha1
          _ = 2 := Real.rpow_one 2
    _ = 2 * Real.sqrt N * δ ^ 2 := by rw [hpow]; ring

/-- The penalty of the approximation (p. 453): with `δ = n^{−β/(2β+1)}`, `λ = n^{−k/(2β+1)}`,
`λ (1/δ)^{k/β − 1} = δ`, so `J(θₙ) ≤ B (1/δₙ)^{k/β − 1}` gives `λₙ J(θₙ) ≤ B δₙ`. -/
theorem lam_mul_rpow_eq {n : ℕ} (hn : 1 ≤ n) {k β : ℝ} (hβ : 0 < β) :
    (n : ℝ) ^ (-k / (2 * β + 1)) * ((n : ℝ) ^ (-β / (2 * β + 1)))⁻¹ ^ (k / β - 1) =
      (n : ℝ) ^ (-β / (2 * β + 1)) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 2 * β + 1 := by linarith
  rw [← Real.rpow_neg hN.le, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
  congr 1
  field_simp
  ring

/-- **The smoothness rates of §3.4.9** (pp. 452–453). In the setting of
`boundedOuterProb_penalizedLeastSquares` with `sₙ = √n`, let `k ≥ 1/2` and `0 < β ≤ k`, take the
smoothing parameter `λₙ = n^{−k/(2β+1)}` and the rate `δₙ = n^{−β/(2β+1)}`, and suppose the
modulus (3.4.21) is bounded by `A (1 + δ/λₙ)^{1/(2k)} δ^{1−1/(2k)}` (the book's entropy bound for
the Sobolev penalty of order `k`) and the approximation `θₙ` satisfies `‖θₙ − θ₀‖_{ℙₙ,2} ≤ δₙ`
and `Jₙ(θₙ) ≤ B (1/δₙ)^{k/β − 1}`. Then
`max(‖θ̂ₙ − θ₀‖_{ℙₙ,2}, λₙ Jₙ(θ̂ₙ)) = O*_P(n^{−β/(2β+1)})`: the minimax rate for `β`-smooth
regression functions, for every `β ≤ k`.

The book's case `J(θ₀) < ∞` is `β = k`, `θₙ = θ₀`, `B = J(θ₀)`; the case `θ₀ ∈ C^β` takes
`θₙ` a smoothed `θ₀`. -/
theorem boundedOuterProb_penalizedLeastSquares_smooth {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (x : ∀ n, Fin n → 𝒳) (e : ∀ n, Ω n → Fin n → ℝ) (θ0 : 𝒳 → ℝ) (S : ℕ → Set (𝒳 → ℝ))
    (θ1 : ℕ → 𝒳 → ℝ) (θh : ∀ n, Ω n → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ S n)
    (J : ℕ → (𝒳 → ℝ) → ℝ) (hJ : ∀ n θ, 0 ≤ J n θ) {k β A B : ℝ} (hk : 1 / 2 ≤ k)
    (hβ : 0 < β) (hβk : β ≤ k) (hA : 0 ≤ A)
    (hdisc : ∀ᶠ n in atTop, empNorm (x n) (θ1 n) θ0 ≤ (n : ℝ) ^ (-β / (2 * β + 1)))
    (hpen1 : ∀ᶠ n in atTop,
      J n (θ1 n) ≤ B * ((n : ℝ) ^ (-β / (2 * β + 1)))⁻¹ ^ (k / β - 1))
    (hmod : ∀ᶠ n : ℕ in atTop, ∀ δ', (n : ℝ) ^ (-β / (2 * β + 1)) < δ' →
      outerLIntegral (μ n) (fun ω => penMultSup (S n) (fun θ => empNorm (x n) θ θ0) (J n)
        ((n : ℝ) ^ (-k / (2 * β + 1))) (Real.sqrt n) (x n) (e n ω) (θ1 n) δ') ≤
        ENNReal.ofReal (A * ((1 + δ' / (n : ℝ) ^ (-k / (2 * β + 1))) ^ (1 / (2 * k)) *
          δ' ^ (1 - 1 / (2 * k)))))
    (hnear : BoundedOuterProb μ fun n ω => max 0
      ((penLSCrit (x n) (response (x n) θ0 (e n ω)) ((n : ℝ) ^ (-k / (2 * β + 1))) (J n)
          (θh n ω) -
        penLSCrit (x n) (response (x n) θ0 (e n ω)) ((n : ℝ) ^ (-k / (2 * β + 1))) (J n)
          (θ1 n)) / ((n : ℝ) ^ (-β / (2 * β + 1))) ^ 2)) :
    BoundedOuterProb μ fun n ω =>
      max (empNorm (x n) (θh n ω) θ0) ((n : ℝ) ^ (-k / (2 * β + 1)) * J n (θh n ω)) /
        (n : ℝ) ^ (-β / (2 * β + 1)) := by
  have hk0 : 0 < k := by linarith
  refine boundedOuterProb_penalizedLeastSquares μ x e θ0 S θ1 θh hθh J hJ
    (fun n => (n : ℝ) ^ (-k / (2 * β + 1))) (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun n => (n : ℝ) ^ (-β / (2 * β + 1))) (fun n => Real.sqrt n)
    (fun n δ' => A * ((1 + δ' / (n : ℝ) ^ (-k / (2 * β + 1))) ^ (1 / (2 * k)) *
      δ' ^ (1 - 1 / (2 * k)))) (α := 1) (C := 2 * A) (K := B) (by norm_num) (by positivity)
    ?_ ?_ hdisc ?_ hmod ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [hpen1, eventually_ge_atTop 1] with n hn h1
    calc (n : ℝ) ^ (-k / (2 * β + 1)) * J n (θ1 n)
        ≤ (n : ℝ) ^ (-k / (2 * β + 1)) *
            (B * ((n : ℝ) ^ (-β / (2 * β + 1)))⁻¹ ^ (k / β - 1)) :=
          mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = B * ((n : ℝ) ^ (-k / (2 * β + 1)) *
            ((n : ℝ) ^ (-β / (2 * β + 1)))⁻¹ ^ (k / β - 1)) := by ring
      _ = B * (n : ℝ) ^ (-β / (2 * β + 1)) := by rw [lam_mul_rpow_eq h1 hβ]
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_one]
    have := sobolevModulus_scaling (a := 1 / (2 * k)) (Real.rpow_pos_of_pos hN (-k / (2 * β + 1)))
      (Real.rpow_pos_of_pos hN (-β / (2 * β + 1))).le (by positivity) ht.le
    refine (mul_le_mul_of_nonneg_left this hA).trans (le_of_eq ?_)
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := sobolevModulus_rate hn hk hβ hβk
    nlinarith [mul_le_mul_of_nonneg_left this hA]


/-! ### Non-vacuity -/

section NonVacuity

/-- The penalized criterion of the location model with penalty `J(θ) = |θ|`:
`n⁻¹ ∑ (eᵢ − c)² + λ²c² − n⁻¹ ∑ eᵢ² = (1 + λ²)c² − 2cē`. -/
theorem penLSCrit_unit_sub {n : ℕ} (hn : 1 ≤ n) (e : Fin n → ℝ) (lam c : ℝ) :
    penLSCrit (fun _ : Fin n => ()) (response (fun _ => ()) 0 e) lam (fun θ => |θ ()|)
        (fun _ => c) -
      penLSCrit (fun _ : Fin n => ()) (response (fun _ => ()) 0 e) lam (fun θ => |θ ()|) 0 =
        (1 + lam ^ 2) * c ^ 2 - 2 * c * ((n : ℝ)⁻¹ * ∑ i, e i) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [penLSCrit, sumSq, response, Pi.zero_apply, zero_add, sub_zero, abs_zero, sq_abs]
  have : ∀ i, (e i - c) ^ 2 = e i ^ 2 - 2 * c * e i + c ^ 2 := fun i => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- **Non-vacuity of `boundedOuterProb_penalizedLeastSquares`**: the location model on the
one-point design space `𝒳 = Unit`, `θ₀ = 0`, penalty `J(θ) = |θ|`, `λₙ = 1/√n`, errors with
`|∑ eᵢ| ≤ √n`, and the exact penalized least-squares estimator `θ̂ₙ = ē/(1 + λₙ²)`; with
`θₙ = 0`, `δₙ = 1/√n`, `sₙ = √n`, `φₙ(δ) = max(δ, 0)`, `α = 1`, `C = 1`, `K = 0`. -/
theorem penalizedLeastSquares_nonvacuous {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (e : ∀ n, Ω → Fin n → ℝ)
    (he : ∀ n ω, |∑ i, e n ω i| ≤ Real.sqrt n) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      max (empNorm (fun _ : Fin n => ())
          (fun _ => ((n : ℝ)⁻¹ * ∑ i, e n ω i) / (1 + (1 / Real.sqrt n) ^ 2)) 0)
        (1 / Real.sqrt n * |((n : ℝ)⁻¹ * ∑ i, e n ω i) / (1 + (1 / Real.sqrt n) ^ 2)|) /
        (1 / Real.sqrt n) := by
  refine boundedOuterProb_penalizedLeastSquares (fun _ => Pr) (fun n _ => ()) e 0
    (fun _ => univ) (fun _ => 0)
    (fun n ω _ => ((n : ℝ)⁻¹ * ∑ i, e n ω i) / (1 + (1 / Real.sqrt n) ^ 2))
    (fun _ _ => mem_univ _) (fun _ θ => |θ ()|) (fun _ _ => abs_nonneg _)
    (fun n => 1 / Real.sqrt n) (fun n => by positivity) (fun n => 1 / Real.sqrt n)
    (fun n => Real.sqrt n) (fun _ δ' => max δ' 0) (α := 1) (C := 1) (K := 0) (by norm_num)
    zero_le_one ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos one_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · refine Eventually.of_forall fun n => ?_
    simp only [empNorm, empSq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, Real.sqrt_zero]
    positivity
  · exact Eventually.of_forall fun n => by simp
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' _
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    refine outerLIntegral_le_ofReal_of_le Pr fun ω => ?_
    refine iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
    have hd : |θ ()| < δ' := by
      have h : empNorm (fun _ : Fin n => ()) θ 0 < δ' := hθ.2.1
      unfold empNorm at h
      rwa [empSq_unit hn, Real.sqrt_sq_eq_abs] at h
    rw [empInner_unit, abs_mul, abs_mul,
      abs_of_nonneg (a := (n : ℝ)⁻¹) (inv_nonneg.2 (Nat.cast_nonneg n))]
    have hnn : Real.sqrt n * (n : ℝ)⁻¹ * |∑ i, e n ω i| ≤ 1 := by
      have h1 := he n ω
      have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have h3 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, div_le_one h3]
      nlinarith
    have := abs_nonneg (θ ())
    calc Real.sqrt n * (|θ ()| * ((n : ℝ)⁻¹ * |∑ i, e n ω i|))
        = |θ ()| * (Real.sqrt n * (n : ℝ)⁻¹ * |∑ i, e n ω i|) := by ring
      _ ≤ |θ ()| * 1 := mul_le_mul_of_nonneg_left hnn this
      _ ≤ max δ' 0 := by rw [mul_one]; exact hd.le.trans (le_max_left _ _)
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have : 0 ≤ 1 / Real.sqrt n := by positivity
    rw [Real.rpow_one, max_eq_left (by positivity), max_eq_left this]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [max_eq_left (by positivity), one_mul, toy_rate hn]
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    rw [max_eq_left, abs_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [penLSCrit, sumSq]
    rw [penLSCrit_unit_sub hn]
    set m := (n : ℝ)⁻¹ * ∑ i, e n ω i
    set L := 1 + (1 / Real.sqrt n) ^ 2
    have hL : 0 < L := by positivity
    have : L * (m / L) ^ 2 - 2 * (m / L) * m = -(m ^ 2 / L) := by field_simp; ring
    rw [this]
    exact neg_nonpos.2 (by positivity)

end NonVacuity

end EmpiricalProcess.PenalizedLeastSquares
