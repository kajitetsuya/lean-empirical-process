/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimatorsNormalityExamples
import EmpiricalProcess.Weak.ConvexProcesses

/-!
# M-estimators with concave criterion functions (Example 3.2.18)

van der Vaart and Wellner (2023), Example 3.2.18 (pp. 409–410) and Problem 3.2.4 (p. 416).
Let `Θ ⊆ E` (a finite-dimensional real inner product space) contain a neighbourhood of `θ₀`,
and let the sample paths `θ ↦ Mₙ(θ)` be concave on `Θ`. If, for a uniformly tight sequence
`Zₙ` and every `h`,
`rₙ²(Mₙ − M)(θ₀ + h/rₙ) − rₙ²(Mₙ − M)(θ₀) − h'Zₙ → 0` in outer probability, and `M` has the
two-term expansion `M(θ₀ + h) = M(θ₀) + ½ h'Vh + o(‖h‖²)` with `V` symmetric and negative
definite, then every (near) maximizer `θ̂ₙ` of `Mₙ` satisfies `rₙ(θ̂ₙ − θ₀) = −V⁻¹Zₙ + o*_P(1)`.

## Main results

* `tendstoZero_mul_sub_add_of_concaveOn`: **Example 3.2.18**, proved along the lines of
  **Problem 3.2.4**: the expansion and concavity give, through Corollary 1.6.3
  (`tendsto_exists_abs_sub_of_convexOn_finiteDim`), uniform convergence on compacta of
  `h ↦ rₙ²(Mₙ(θ₀ + h/rₙ) − Mₙ(θ₀)) − h'Zₙ` to `½ h'Vh`; on the sphere `‖h + V⁻¹Zₙ‖ = ε` the
  limit is at least `cε²/2` below its maximum at `−V⁻¹Zₙ`, and concavity forces the maximizer
  inside the sphere ("spheres of radius `ε`", the hint of Problem 3.2.4). This gives the
  conclusion directly, without Theorem 3.2.16 and without a separate `rₙ`-consistency step.
* `gaussMean_tendstoZero_of_concaveOn`: non-vacuity in the Gaussian mean model, with
  `Mₙ(θ) = ℙₙ(θx − θ²/2)`, `rₙ = √n`, `Zₙ = √n X̄ₙ` (the conclusion is an exact identity there);
  `gaussMean_tendstoZero_of_concaveOn_shifted`: the near maximizer `X̄ₙ + 1/n`, with the nonzero
  remainder `n^{-1/2}`.

## Deviations

* "`θ̂ₙ` maximizes `Mₙ`" is relaxed to `Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(rₙ⁻²)`.
* `Θ` need not be open: it must be convex (part of `ConcaveOn`) and a neighbourhood of `θ₀`.
  `M` is only required to have the two-term expansion at `θ₀` (the book: twice continuously
  differentiable); `V⁻¹` is any continuous linear right inverse `W` of `V`.
* Tightness of `Zₙ` is `‖Zₙ‖ = O*_P(1)` (`BoundedOuterProb`), and the probability measures and
  the sets are arbitrary (outer probabilities); `rₙ → ∞` is assumed (implicit in the book).
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace EmpiricalProcess.MEstimators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Concave

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Example 3.2.18 (concave criterion)** (van der Vaart and Wellner (2023), pp. 409–410), in
the sharper form of **Problem 3.2.4** (p. 416). Let `E` be finite-dimensional, `Θ` a
neighbourhood of `θ₀` on which every sample path `θ ↦ Mₙ(θ)` is concave, `M` with the two-term
expansion `M(θ₀ + h) = M(θ₀) + ½ h'Vh + o(‖h‖²)` (`V` symmetric, `h'Vh ≤ −c‖h‖²`, `W` a
continuous linear right inverse of `V`), `rₙ → ∞`, and `‖Zₙ‖ = O*_P(1)`. If for every `h`
`rₙ²(Mₙ − M)(θ₀ + h/rₙ) − rₙ²(Mₙ − M)(θ₀) − h'Zₙ → 0` in outer probability, then every
`θ̂ₙ ∈ Θ` with `Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(rₙ⁻²)` satisfies `rₙ(θ̂ₙ − θ₀) = −V⁻¹Zₙ + o*_P(1)`.

Proof (Problem 3.2.4: "use spheres of radius `ε`"): `Xₙ(h) = −(rₙ²(Mₙ(θ₀ + h/rₙ) − Mₙ(θ₀)) −
h'Zₙ)` is convex in `h` on a ball (for large `n`) and tends to `−½ h'Vh` in outer probability
for every `h`, so by Corollary 1.6.3 the convergence is uniform on compacta. With probability
close to one, `‖Zₙ‖ ≤ R`, the deviation is at most `γ = cε²/8` on the ball of radius
`‖W‖R + ε`, and the near-maximization slack is at most `γ/rₙ²`. If then
`‖rₙ(θ̂ₙ − θ₀) + WZₙ‖ > ε`, the point `h_λ` of the segment from `−WZₙ` to `rₙ(θ̂ₙ − θ₀)` at
distance `ε` from `−WZₙ` satisfies, by concavity, `rₙ²(Mₙ(θ₀ + h_λ/rₙ) − Mₙ(θ₀ − WZₙ/rₙ)) ≥ −γ`,
while the quadratic separation `quad_add_le_quad_max` and the uniform bound give at most
`−cε²/2 + 2γ`, a contradiction. -/
theorem tendstoZero_mul_sub_add_of_concaveOn [∀ n, IsProbabilityMeasure (μ n)]
    [FiniteDimensional ℝ E] (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0)
    (Mn : ∀ n, Ω n → E → ℝ) (hconc : ∀ n ω, ConcaveOn ℝ Θ (Mn n ω)) (M : E → ℝ)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (W : E →L[ℝ] E) (hW : ∀ z, V (W z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |M (θ0 + h) - M θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (r : ℕ → ℝ) (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖)
    (hexp : ∀ h : E, ∀ γ : ℝ, 0 < γ → Tendsto (fun n => μ n {ω | γ < |r n ^ 2 *
      ((Mn n ω (θ0 + (r n)⁻¹ • h) - M (θ0 + (r n)⁻¹ • h)) - (Mn n ω θ0 - M θ0)) -
        ⟪h, Z n ω⟫|}) atTop (𝓝 0))
    (θh : ∀ n, Ω n → E) (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hmax : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω θ}) atTop (𝓝 0)) :
    TendstoZeroOuterProb μ fun n ω => ‖r n • (θh n ω - θ0) + W (Z n ω)‖ := by
  classical
  intro ε hε
  refine tendsto_of_forall_eventually_le fun e he => ?_
  obtain ⟨R0, hR0⟩ := hZ (e / 3) (by positivity)
  set R : ℝ := max R0 0 with hRdef
  have hR : 0 ≤ R := le_max_right _ _
  set γ : ℝ := c * ε ^ 2 / 8 with hγdef
  have hγ : 0 < γ := by positivity
  set Rb : ℝ := ‖W‖ * R + ε with hRbdef
  have hRb : 0 < Rb := by positivity
  obtain ⟨ρ, hρ, hρΘ⟩ := Metric.mem_nhds_iff.1 hΘ
  set cn : ℕ → Prop := fun n => 0 < r n ∧ Rb + 1 < ρ * r n with hcndef
  have hcn : ∀ᶠ n in atTop, cn n := by
    filter_upwards [hrtop.eventually_gt_atTop (max 0 ((Rb + 1) / ρ))] with n hn
    refine ⟨lt_of_le_of_lt (le_max_left _ _) hn, ?_⟩
    have := lt_of_le_of_lt (le_max_right _ _) hn
    rw [div_lt_iff₀ hρ] at this
    linarith
  -- points of the ball of radius `Rb + 1`, rescaled, lie in `Θ`
  have hmemΘ : ∀ n, cn n → ∀ h : E, ‖h‖ < Rb + 1 → θ0 + (r n)⁻¹ • h ∈ Θ := by
    intro n hn h hh
    refine hρΘ (Metric.mem_ball.2 ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hn.1, inv_mul_lt_iff₀ hn.1]
    linarith [hn.2]
  -- the convex processes
  set X : ∀ n, Ω n → E → ℝ := fun n ω => if cn n then (fun h =>
    -(r n ^ 2 * (Mn n ω (θ0 + (r n)⁻¹ • h) - Mn n ω θ0) - ⟪h, Z n ω⟫)) else fun _ => 0
    with hXdef
  set U : Set E := Metric.ball 0 (Rb + 1) with hUdef
  have hXc : ∀ n ω, ConvexOn ℝ U (X n ω) := by
    intro n ω
    by_cases hn : cn n
    · simp only [hXdef, hn, ↓reduceIte]
      refine ⟨convex_ball 0 _, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' : ‖x‖ < Rb + 1 := mem_ball_zero_iff.1 hx
      have hy' : ‖y‖ < Rb + 1 := mem_ball_zero_iff.1 hy
      have hcv := (hconc n ω).2 (hmemΘ n hn x hx') (hmemΘ n hn y hy') ha hb hab
      have heq : a • (θ0 + (r n)⁻¹ • x) + b • (θ0 + (r n)⁻¹ • y) =
          θ0 + (r n)⁻¹ • (a • x + b • y) := by
        rw [smul_add, smul_add, smul_add, smul_comm a, smul_comm b]
        rw [show a • θ0 + (r n)⁻¹ • a • x + (b • θ0 + (r n)⁻¹ • b • y) =
          (a + b) • θ0 + ((r n)⁻¹ • a • x + (r n)⁻¹ • b • y) by rw [add_smul]; abel, hab,
          one_smul]
      rw [heq, smul_eq_mul, smul_eq_mul] at hcv
      have hr2 : 0 ≤ r n ^ 2 := sq_nonneg _
      have key := mul_le_mul_of_nonneg_left hcv hr2
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
      have h0 : r n ^ 2 * Mn n ω θ0 = a * (r n ^ 2 * Mn n ω θ0) + b * (r n ^ 2 * Mn n ω θ0) := by
        rw [← add_mul, hab, one_mul]
      nlinarith [key, h0]
    · simp only [hXdef, hn, ↓reduceIte]
      exact convexOn_const 0 (convex_ball 0 _)
  set mlim : E → ℝ := fun h => -(1 / 2 * ⟪V h, h⟫) with hmlimdef
  -- pointwise convergence
  have hm : ∀ t ∈ U, ∀ γ' : ℝ, 0 < γ' →
      Tendsto (fun n => μ n {ω | γ' < |X n ω t - mlim t|}) atTop (𝓝 0) := by
    intro t _ γ' hγ'
    -- the deterministic part
    have hb : ∀ᶠ n in atTop, |r n ^ 2 * (M (θ0 + (r n)⁻¹ • t) - M θ0) - 1 / 2 * ⟪V t, t⟫| ≤
        γ' / 2 := by
      obtain ⟨δT, hδT, hT⟩ := hTaylor (γ' / 2 / (‖t‖ ^ 2 + 1)) (by positivity)
      have hinv : Tendsto (fun n => (r n)⁻¹ * ‖t‖) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hrtop).mul_const ‖t‖
      filter_upwards [hinv.eventually (gt_mem_nhds hδT), hrtop.eventually_gt_atTop 0]
        with n hn hrn
      have hnorm : ‖(r n)⁻¹ • t‖ = (r n)⁻¹ * ‖t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrn]
      have h1 := hT ((r n)⁻¹ • t) (by rw [hnorm]; exact hn)
      rw [hnorm, map_smul, real_inner_smul_left, real_inner_smul_right] at h1
      have hr2 : 0 < r n ^ 2 := by positivity
      have hid : r n ^ 2 * (M (θ0 + (r n)⁻¹ • t) - M θ0) - 1 / 2 * ⟪V t, t⟫ =
          r n ^ 2 * (M (θ0 + (r n)⁻¹ • t) - M θ0 -
            1 / 2 * ((r n)⁻¹ * ((r n)⁻¹ * ⟪V t, t⟫))) := by
        field_simp
      rw [hid, abs_mul, abs_of_pos hr2]
      calc r n ^ 2 * |M (θ0 + (r n)⁻¹ • t) - M θ0 -
            1 / 2 * ((r n)⁻¹ * ((r n)⁻¹ * ⟪V t, t⟫))|
          ≤ r n ^ 2 * (γ' / 2 / (‖t‖ ^ 2 + 1) * ((r n)⁻¹ * ‖t‖) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hr2.le
        _ = γ' / 2 * (‖t‖ ^ 2 / (‖t‖ ^ 2 + 1)) := by field_simp
        _ ≤ γ' / 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by positivity)]
            linarith
        _ = γ' / 2 := mul_one _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hexp t (γ' / 2) (by positivity)) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hb, hcn] with n hbn hn
    refine measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq, hXdef, hn, ↓reduceIte, hmlimdef] at hω ⊢
    have hsplit : -(r n ^ 2 * (Mn n ω (θ0 + (r n)⁻¹ • t) - Mn n ω θ0) - ⟪t, Z n ω⟫) -
        -(1 / 2 * ⟪V t, t⟫) = -((r n ^ 2 * ((Mn n ω (θ0 + (r n)⁻¹ • t) -
          M (θ0 + (r n)⁻¹ • t)) - (Mn n ω θ0 - M θ0)) - ⟪t, Z n ω⟫) +
          (r n ^ 2 * (M (θ0 + (r n)⁻¹ • t) - M θ0) - 1 / 2 * ⟪V t, t⟫)) := by ring
    rw [hsplit, abs_neg] at hω
    have := abs_add_le (r n ^ 2 * ((Mn n ω (θ0 + (r n)⁻¹ • t) - M (θ0 + (r n)⁻¹ • t)) -
      (Mn n ω θ0 - M θ0)) - ⟪t, Z n ω⟫)
      (r n ^ 2 * (M (θ0 + (r n)⁻¹ • t) - M θ0) - 1 / 2 * ⟪V t, t⟫)
    linarith
  -- uniform convergence on the compact ball of radius `Rb`
  have hunif := tendsto_exists_abs_sub_of_convexOn_finiteDim (μ := μ) (l := atTop)
    (K := Metric.closedBall (0 : E) Rb) Metric.isOpen_ball hXc mlim hm
    (isCompact_closedBall 0 Rb) (Metric.closedBall_subset_ball (by linarith)) hγ
  filter_upwards [hR0, eventually_le_ofReal_of_tendsto hunif (e := e / 3) (by positivity),
    eventually_le_ofReal_of_tendsto (hmax γ hγ) (e := e / 3) (by positivity), hcn]
    with n h1 h2 h3 hn
  have hrn := hn.1
  refine le_trans (measure_mono (t := {ω | R0 < |‖Z n ω‖|} ∪
    {ω | ∃ t ∈ Metric.closedBall (0 : E) Rb, γ < |X n ω t - mlim t|} ∪
    {ω | ∃ θ ∈ Θ, Mn n ω (θh n ω) + γ / r n ^ 2 < Mn n ω θ}) ?_) ?_
  swap
  · calc _ ≤ μ n {ω | R0 < |‖Z n ω‖|} +
          μ n {ω | ∃ t ∈ Metric.closedBall (0 : E) Rb, γ < |X n ω t - mlim t|} +
          μ n {ω | ∃ θ ∈ Θ, Mn n ω (θh n ω) + γ / r n ^ 2 < Mn n ω θ} :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) :=
          add_le_add (add_le_add h1 h2) h3
      _ = ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  intro ω hω
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hnot
  obtain ⟨⟨hZR, hU⟩, hN⟩ := hnot
  simp only [mem_ofPred_eq, abs_norm] at hω
  rw [abs_norm] at hZR
  have hZR' : ‖Z n ω‖ ≤ R := hZR.trans (le_max_left _ _)
  -- the points
  set hs : E := -W (Z n ω) with hsdef
  set hh : E := r n • (θh n ω - θ0) with hhdef
  have hD : ε < ‖hh - hs‖ := by rw [hsdef, sub_neg_eq_add]; exact hω
  set D : ℝ := ‖hh - hs‖ with hDdef
  have hD0 : 0 < D := hε.trans hD
  set lam : ℝ := ε / D with hlamdef
  have hlam0 : 0 < lam := div_pos hε hD0
  have hlam1 : lam < 1 := (div_lt_one hD0).2 hD
  set hl : E := hs + lam • (hh - hs) with hldef
  have hhl : ‖hl - hs‖ = ε := by
    rw [hldef, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0, hlamdef,
      div_mul_cancel₀ _ hD0.ne']
  have hsn : ‖hs‖ ≤ ‖W‖ * R := by
    rw [hsdef, norm_neg]
    exact (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left hZR' (norm_nonneg _))
  have hsK : hs ∈ Metric.closedBall (0 : E) Rb := by
    rw [mem_closedBall_zero_iff]; linarith
  have hlK : hl ∈ Metric.closedBall (0 : E) Rb := by
    rw [mem_closedBall_zero_iff]
    have := norm_le_insert' hl hs
    have h' : ‖hl‖ ≤ ‖hs‖ + ‖hl - hs‖ := by
      calc ‖hl‖ = ‖hs + (hl - hs)‖ := by rw [add_sub_cancel]
        _ ≤ ‖hs‖ + ‖hl - hs‖ := norm_add_le _ _
    rw [hhl] at h'
    linarith
  -- the parameter points
  have hθs : θ0 + (r n)⁻¹ • hs ∈ Θ := hmemΘ n hn hs (by linarith [mem_closedBall_zero_iff.1 hsK])
  have hθh : θ0 + (r n)⁻¹ • hh = θh n ω := by
    rw [hhdef, smul_smul, inv_mul_cancel₀ hrn.ne', one_smul, add_sub_cancel]
  have hθl : θ0 + (r n)⁻¹ • hl = (1 - lam) • (θ0 + (r n)⁻¹ • hs) + lam • (θ0 + (r n)⁻¹ • hh) := by
    rw [hldef]
    module
  have hcv := (hconc n ω).2 hθs (hθh ▸ hθhΘ n ω) (by linarith : (0 : ℝ) ≤ 1 - lam) hlam0.le
    (by ring)
  rw [← hθl, smul_eq_mul, smul_eq_mul] at hcv
  rw [hθh] at hcv
  have hnear := hN _ hθs
  -- the uniform bounds at `hs` and `hl`
  have hus := hU hs hsK
  have hul := hU hl hlK
  simp only [hXdef, hn, ↓reduceIte, hmlimdef] at hus hul
  rw [abs_le] at hus hul
  -- the quadratic separation
  have hq := quad_add_le_quad_max V hV hVneg (hW (Z n ω)) hl
  have hhl' : ‖hl + W (Z n ω)‖ = ε := by rw [← hhl, hsdef, sub_neg_eq_add]
  rw [sub_neg_eq_add, hhl'] at hq
  -- the concavity bound, rescaled
  have hr2 : 0 < r n ^ 2 := by positivity
  have hslack : γ / r n ^ 2 * r n ^ 2 = γ := div_mul_cancel₀ _ hr2.ne'
  have hconcl : r n ^ 2 * (Mn n ω (θ0 + (r n)⁻¹ • hs)) - γ ≤
      r n ^ 2 * (Mn n ω (θ0 + (r n)⁻¹ • hl)) := by
    have h1 : Mn n ω (θ0 + (r n)⁻¹ • hs) - γ / r n ^ 2 ≤ Mn n ω (θ0 + (r n)⁻¹ • hl) := by
      have hs0 : 0 ≤ γ / r n ^ 2 := by positivity
      nlinarith [mul_nonneg hlam0.le (show 0 ≤ Mn n ω (θh n ω) + γ / r n ^ 2 -
        Mn n ω (θ0 + (r n)⁻¹ • hs) by linarith), mul_nonneg (sub_nonneg.2 hlam1.le) hs0]
    have h2 := mul_le_mul_of_nonneg_left h1 hr2.le
    rw [mul_sub, mul_comm (r n ^ 2) (γ / r n ^ 2), hslack] at h2
    exact h2
  have hcε : 0 < c * ε ^ 2 := by positivity
  nlinarith

end Concave

/-! ### Non-vacuity: the Gaussian mean model -/

section GaussMean

theorem sum_gaussMeanCrit_eq {n : ℕ} (y : Fin n → ℝ) (θ : ℝ) :
    (n : ℝ)⁻¹ * ∑ i, gaussMeanCrit θ (y i) = θ * piMean n y - θ ^ 2 / 2 * ((n : ℝ)⁻¹ * n) := by
  simp only [gaussMeanCrit, piMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- **Non-vacuity of `tendstoZero_mul_sub_add_of_concaveOn`** (Example 3.2.18): in the Gaussian
mean model on `(ℝⁿ, N(0, 1)ⁿ)` with `Mₙ(θ) = ℙₙ(θx − θ²/2)` (concave), `M(θ) = −θ²/2`,
`θ₀ = 0`, `V = W = −1`, `rₙ = √n` and `Zₙ = √n X̄ₙ`, all hypotheses hold for the sample mean
`θ̂ₙ = X̄ₙ` (the exact maximizer). The stochastic expansion is exact here, and so is the
conclusion `√n X̄ₙ − Zₙ = 0`. -/
theorem gaussMean_tendstoZero_of_concaveOn :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      fun n y => ‖Real.sqrt n • (piMean n y - 0) + gaussMeanV (Real.sqrt n * piMean n y)‖ := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendstoZero_mul_sub_add_of_concaveOn (μ := fun n => Measure.pi fun _ : Fin n =>
    gaussianReal 0 1) univ 0 univ_mem (fun n y θ => (n : ℝ)⁻¹ * ∑ i, gaussMeanCrit θ (y i))
    (fun n y => ?_) (fun θ => ∫ x, gaussMeanCrit θ x ∂gaussianReal 0 1) gaussMeanV
    (fun x y => by simp [gaussMeanV]) one_pos
    (fun h => by
      simp only [gaussMeanV, neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
        real_inner_self_eq_norm_sq]
      linarith)
    gaussMeanV (fun z => by simp [gaussMeanV]) gaussMean_taylor (fun n => Real.sqrt n) hs
    (fun n y => Real.sqrt n * piMean n y) ?_ (fun h γ hγ => ?_) piMean (fun _ _ => mem_univ _)
    (fun η hη => ?_)
  · -- concavity
    refine ⟨convex_univ, fun a _ b _ s t hs0 ht0 hst => ?_⟩
    simp only [sum_gaussMeanCrit_eq, smul_eq_mul]
    have hn : 0 ≤ (n : ℝ)⁻¹ * n := by positivity
    have ht : t = 1 - s := by linarith
    subst ht
    nlinarith [mul_nonneg (mul_nonneg hs0 ht0) (mul_nonneg hn (sq_nonneg (a - b)))]
  · -- tightness of `Zₙ`
    refine boundedOuterProb_sqrt_mul_piMean.congr_eventually (Eventually.of_forall fun n y => ?_)
    rw [sub_zero, norm_mul, Real.norm_eq_abs (Real.sqrt n), abs_of_nonneg (Real.sqrt_nonneg _)]
  · -- the stochastic expansion is exact
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun y hy => ?_)
    simp only [mem_ofPred_eq] at hy
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0.ne'
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    rw [sum_gaussMeanCrit_eq, sum_gaussMeanCrit_eq, integral_gaussMeanCrit,
      integral_gaussMeanCrit, h1] at hy
    simp only [RCLike.inner_apply, conj_trivial, zero_add, smul_eq_mul] at hy
    have : Real.sqrt n ^ 2 * ((Real.sqrt n)⁻¹ * h * piMean n y - ((Real.sqrt n)⁻¹ * h) ^ 2 / 2 * 1
        - -(((Real.sqrt n)⁻¹ * h) ^ 2 / 2) - (0 * piMean n y - 0 ^ 2 / 2 * 1 - -(0 ^ 2 / 2))) -
        Real.sqrt n * piMean n y * h = 0 := by
      field_simp
      ring
    rw [this, abs_zero] at hy
    linarith
  · -- near-maximization
    refine (gaussMean_near_pi η hη).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Non-vacuity of `tendstoZero_mul_sub_add_of_concaveOn` with a nonzero remainder**: in the
model of `gaussMean_tendstoZero_of_concaveOn`, the shifted estimator `θ̂ₙ = X̄ₙ + 1/n` is only a
near maximizer (`Mₙ(θ̂ₙ) = sup Mₙ − 1/(2n²)`, which is `o(rₙ⁻²)`), and the conclusion
`√n θ̂ₙ − Zₙ → 0` holds with the nonzero remainder `√n θ̂ₙ − √n X̄ₙ = n^{-1/2}` (`n ≥ 1`). -/
theorem gaussMean_tendstoZero_of_concaveOn_shifted :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      fun n y => ‖Real.sqrt n • (piMean n y + (n : ℝ)⁻¹ - 0) +
        gaussMeanV (Real.sqrt n * piMean n y)‖ := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendstoZero_mul_sub_add_of_concaveOn (μ := fun n => Measure.pi fun _ : Fin n =>
    gaussianReal 0 1) univ 0 univ_mem (fun n y θ => (n : ℝ)⁻¹ * ∑ i, gaussMeanCrit θ (y i))
    (fun n y => ?_) (fun θ => ∫ x, gaussMeanCrit θ x ∂gaussianReal 0 1) gaussMeanV
    (fun x y => by simp [gaussMeanV]) one_pos
    (fun h => by
      simp only [gaussMeanV, neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
        real_inner_self_eq_norm_sq]
      linarith)
    gaussMeanV (fun z => by simp [gaussMeanV]) gaussMean_taylor (fun n => Real.sqrt n) hs
    (fun n y => Real.sqrt n * piMean n y) ?_ (fun h γ hγ => ?_)
    (fun n y => piMean n y + (n : ℝ)⁻¹) (fun _ _ => mem_univ _) (fun η hη => ?_)
  · -- concavity
    refine ⟨convex_univ, fun a _ b _ s t hs0 ht0 hst => ?_⟩
    simp only [sum_gaussMeanCrit_eq, smul_eq_mul]
    have hn : 0 ≤ (n : ℝ)⁻¹ * n := by positivity
    have ht : t = 1 - s := by linarith
    subst ht
    nlinarith [mul_nonneg (mul_nonneg hs0 ht0) (mul_nonneg hn (sq_nonneg (a - b)))]
  · -- tightness of `Zₙ`
    refine boundedOuterProb_sqrt_mul_piMean.congr_eventually (Eventually.of_forall fun n y => ?_)
    rw [sub_zero, norm_mul, Real.norm_eq_abs (Real.sqrt n), abs_of_nonneg (Real.sqrt_nonneg _)]
  · -- the stochastic expansion is exact
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun y hy => ?_)
    simp only [mem_ofPred_eq] at hy
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0.ne'
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    rw [sum_gaussMeanCrit_eq, sum_gaussMeanCrit_eq, integral_gaussMeanCrit,
      integral_gaussMeanCrit, h1] at hy
    simp only [RCLike.inner_apply, conj_trivial, zero_add, smul_eq_mul] at hy
    have : Real.sqrt n ^ 2 * ((Real.sqrt n)⁻¹ * h * piMean n y - ((Real.sqrt n)⁻¹ * h) ^ 2 / 2 * 1
        - -(((Real.sqrt n)⁻¹ * h) ^ 2 / 2) - (0 * piMean n y - 0 ^ 2 / 2 * 1 - -(0 ^ 2 / 2))) -
        Real.sqrt n * piMean n y * h = 0 := by
      field_simp
      ring
    rw [this, abs_zero] at hy
    linarith
  · -- near-maximization with slack `1/(2n²)`
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hinv.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < 2 * η))] with n hn hηn
    symm
    refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun y hy => ?_)
    obtain ⟨θ, -, hlt⟩ := hy
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0.ne'
    rw [sum_gaussMeanCrit_eq, sum_gaussMeanCrit_eq, h1, Real.sq_sqrt hn0.le,
      div_eq_mul_inv η] at hlt
    have hu : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
    nlinarith [sq_nonneg (θ - piMean n y), mul_pos hu (sub_pos.2 hηn)]

end GaussMean

end EmpiricalProcess.MEstimators
