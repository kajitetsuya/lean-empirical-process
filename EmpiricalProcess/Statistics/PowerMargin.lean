/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimators
import EmpiricalProcess.Weak.Argmax

/-!
# Power margins and identified sets

Two extensions of van der Vaart and Wellner (2023), §3.2. Neither the discrepancy
in the rate theorem nor the distance of a selection to an identified set requires
a unique maximizing parameter.
-/

namespace EmpiricalProcess.MEstimators
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {Θ : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Power-margin form of VW (2023), Theorem 3.2.5, pp. 397–398. With global
drift of order p and modulus δ^α, the balance is r^(p-α) ≤ s. For instance
p = 2 and α = 1/2 permit a cube-root rate at s = √n. -/
theorem boundedOuterProb_power_margin
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (Mn Mbar d : ∀ n, Ω n → Θ → ℝ) (θ0 : ℕ → Θ)
    (hd : ∀ᶠ n in atTop, ∀ ω θ, 0 ≤ d n ω θ) (θh : ∀ n, Ω n → Θ)
    (r s : ℕ → ℝ) {p α c C : ℝ} (hp : 0 < p) (hα : α < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hM : ∀ᶠ n in atTop, ∀ ω θ, Mbar n ω θ - Mbar n ω (θ0 n) ≤ -c * d n ω θ ^ p)
    (hmod : ∀ᶠ n in atTop, ∀ δ : ℝ, 1 / r n < δ →
      outerLIntegral (μ n) (fun ω => ENNReal.ofReal (s n) *
        locSup (fun θ => Mn n ω θ - Mbar n ω θ) (d n ω) (θ0 n) δ) ≤ ENNReal.ofReal (C * δ ^ α))
    (hrate : ∀ᶠ n in atTop, r n ^ (p - α) ≤ s n)
    (hnear : BoundedOuterProb μ fun n ω =>
      max 0 (r n ^ p * (Mn n ω (θ0 n) - Mn n ω (θh n ω)))) :
    BoundedOuterProb μ fun n ω => r n * d n ω (θh n ω) := by
  let q := p / 2
  have hq : 0 < q := half_pos hp
  have hinv : 0 < q⁻¹ := inv_pos.mpr hq
  have hsq (x : ℝ) (hx : 0 ≤ x) : (x ^ q) ^ 2 = x ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx, show q * 2 = p by unfold q; ring]
  have hrad (n : ℕ) (hn : 0 < r n) : (1 / r n ^ q) ^ q⁻¹ = 1 / r n := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul hn.le,
      mul_inv_cancel₀ hq.ne', Real.rpow_one, one_div]
  have h : BoundedOuterProb μ fun n ω => r n ^ q * d n ω (θh n ω) ^ q := by
    refine boundedOuterProb_rate_mul_dist_general μ Mn Mbar
      (fun n ω θ => d n ω θ ^ q) θ0 (hd.mono fun n hn ω θ => Real.rpow_nonneg (hn ω θ) _)
      θh (fun n => r n ^ q) s (fun _ δ => (δ ^ q⁻¹) ^ α)
      (α := q⁻¹ * α) (η0 := ⊤) ?_ hc hC (hr.mono fun _ hn => Real.rpow_pos_of_pos hn _)
      hs ?_ ?_ ?_ ?_ ?_ ?_
    · rw [inv_mul_lt_iff₀ hq]
      unfold q
      linarith
    · filter_upwards [hM,hd] with n hn hd'
      intro ω θ _
      rw [hsq _ (hd' ω θ)]
      exact hn ω θ
    · filter_upwards [hmod,hd,hr] with n hn hd' hr'
      intro δ hδ _
      have h0 : 0 < 1 / r n ^ q := by positivity
      have hδ0 := h0.trans hδ
      have h1 : 1 / r n < δ ^ q⁻¹ := by
        rw [← hrad n hr']
        exact Real.rpow_lt_rpow h0.le hδ hinv
      refine le_trans (outerLIntegral_mono fun ω => mul_le_mul_right ?_ _) (hn _ h1)
      refine iSup_le fun θ => iSup_le fun hθ => le_iSup₂_of_le θ ?_ le_rfl
      have hh := Real.rpow_lt_rpow (Real.rpow_nonneg (hd' ω θ) q) hθ hinv
      rwa [← Real.rpow_mul (hd' ω θ), mul_inv_cancel₀ hq.ne', Real.rpow_one] at hh
    · filter_upwards [hr] with n hn
      intro t ht
      have ht' := zero_lt_one.trans ht
      rw [Real.mul_rpow ht'.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ht'.le]
    · filter_upwards [hr,hrate] with n hn hrate'
      rw [hsq _ hn.le, hrad n hn, one_div, Real.inv_rpow hn.le, ← div_eq_mul_inv,
        ← Real.rpow_sub hn]
      exact hrate'
    · intro ε he
      obtain ⟨K,hK⟩ := hnear ε he
      refine ⟨K, ?_⟩
      filter_upwards [hr,hK] with n hn hk
      rwa [hsq _ hn.le]
    · intro ε _
      exact Eventually.of_forall fun n => by
        simp only [top_le_iff, ENNReal.ofReal_ne_top, ofPred_false, measure_empty, zero_le]
  intro ε he
  obtain ⟨K,hK⟩ := h ε he
  refine ⟨(max K 0) ^ q⁻¹, ?_⟩
  filter_upwards [hK,hr,hd] with n hn hr' hd'
  refine (measure_mono ?_).trans hn
  intro ω hw
  have h0 := hd' ω (θh n ω)
  change (max K 0) ^ q⁻¹ < |r n * d n ω (θh n ω)| at hw
  rw [abs_of_nonneg (mul_nonneg hr'.le h0)] at hw
  have ht := Real.rpow_lt_rpow (Real.rpow_nonneg (le_max_right K 0) q⁻¹) hw hq
  rw [← Real.rpow_mul (le_max_right K 0), inv_mul_cancel₀ hq.ne', Real.rpow_one,
    Real.mul_rpow hr'.le h0] at ht
  exact ((le_max_left _ _).trans_lt ht).trans_le (le_abs_self _)

/-- Set version of VW (2023), Corollary 3.2.3(i), p. 395, allowing infeasible
outcomes on a vanishing event. Only excess of the selected point is asserted.
Near maximization only requires comparison against the identified set. -/
theorem tendsto_infDist_argmax [PseudoMetricSpace Θ] {ι : Type*} {l : Filter ι}
    {W : ι → Type*} [∀ i, MeasurableSpace (W i)] (μ : ∀ i, Measure (W i))
    (M : ∀ i, W i → Θ → ℝ) (P : Θ → ℝ) {S : Set Θ} (hs : S.Nonempty)
    (F : Set Θ) (hSF : S ⊆ F) (θ : ∀ i, W i → Θ)
    (hfeas : Tendsto (fun i => μ i {ω | θ i ω ∉ F}) l (𝓝 0))
    (hsep : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ t ∈ F, ε < Metric.infDist t S →
      ∀ u ∈ S, P t ≤ P u - δ)
    (hu : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i
      {ω | ∃ t ∈ F, ε < |M i ω t - P t|}) l (𝓝 0))
    (hn : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i
      {ω | ∃ u ∈ S, M i ω (θ i ω) + ε < M i ω u}) l (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun i => μ i {ω | ε < Metric.infDist (θ i ω) S}) l (𝓝 0) := by
  obtain ⟨u,hU⟩ := hs
  obtain ⟨δ,hδ,h⟩ := hsep ε he
  have h4 : 0 < δ / 4 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hfeas.add ((hu _ h4).add (hn _ h4))) (fun i => zero_le) fun i => ?_
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  intro ω hω
  by_contra hh
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_exists, not_and, not_lt] at hh
  have hh1 := h _ hh.1 hω u hU
  have h2 := abs_le.mp (hh.2.1 _ hh.1)
  have h3 := abs_le.mp (hh.2.1 u (hSF hU))
  linarith [hh.2.2 u hU]

end EmpiricalProcess.MEstimators
