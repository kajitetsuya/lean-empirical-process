/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesPrimal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# del Barrio and Loubes (2019), Remark 4.4: the population cost is not a valid centring

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The second paragraph of Remark 4.4 (p. 949) states that the centring `E W₂²(Pₙ, Q)` of
Theorem 4.1 cannot in general be replaced by `W₂²(P, Q)`: for `P = Q` uniform on the unit cube
of `ℝᵈ`, `d ≥ 5`, `W₂²(P, Q) = 0` and `E W₂²(Pₙ, Q)` is of order `n^{-2/d}` (citing Fournier and
Guillin (2015), Theorem 1), so `√n W₂²(Pₙ, Q) → 0` is impossible. This file proves the needed
lower bound deterministically and draws the conclusion.

## Main declarations

* `le_empiricalTransportCost_of_measureReal_ball_le` — in a pseudometric space, if
  `Q(B(z, r)) ≤ c rˢ` for all balls, then for every sample of size `n ≥ 1`,
  `W₂²(Pₙ, Q) ≥ (2nc)^{-2/s}/2`. (`W₂²(Pₙ, Q)` is `empiricalTransportCost` of
  `EmpiricalProcess.Literature.DelBarrioLoubesPrimal`.)
* `le_sqrt_mul_empiricalTransportCost`, `tendsto_sqrt_mul_empiricalTransportCost_atTop`,
  `not_tendstoInMeasure_sqrt_mul_empiricalTransportCost` — for `s ≥ 4`, `√n W₂²(Pₙ, Q)` is
  bounded below by a positive constant for every sample, so it does not tend to `0` in
  probability for any random sample; for `s > 4` it tends to `∞` for every sample.
* `unitCube`, `uniformCube` — the unit cube of `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`) and the
  uniform law on it; `measureReal_ball_uniformCube_le` — `Q(B(z, r)) ≤ vol(B(0, 1)) rᵈ`.
* `tendsto_sqrt_mul_empiricalTransportCost_uniformCube` and
  `not_tendstoInMeasure_sqrt_mul_empiricalTransportCost_uniformCube` — **Remark 4.4, second
  paragraph**: for `P = Q` uniform on the cube, `√n (W₂²(Pₙ, Q) − W₂²(P, Q)) = √n W₂²(Pₙ, Q)`
  tends to `∞` for every sample when `d ≥ 5`, and does not tend to `0` in probability for any
  random sample when `d ≥ 4`. These are the non-vacuity instances of the general theorems.

## Deviations

* The paper's argument uses the order `n^{-2/d}` of `E W₂²(Pₙ, Q)` from another paper. Only the
  lower bound is needed, and it holds deterministically for every sample: the mass of `Q`
  outside the union of the balls of radius `r = (2nc)^{-1/s}` about the atoms is at least
  `1/2` and must travel at least `r`. No upper bound is formalized.
* The conclusion holds for `d ≥ 4`, not only `d ≥ 5` (for `d = 4` the lower bound
  `√n W₂²(Pₙ, Q) ≥ (2c)^{-1/2}/2` is a positive constant), and for every law with
  `Q(B(z, r)) ≤ c rˢ`, `s ≥ 4`, and a finite second moment, such as any law with a bounded
  density and a finite second moment on `ℝᵈ`, `d ≥ 4`.
  The paper's "d ≥ 5" is a sufficient condition and is not an error.
* `W₂²(P, Q) = 0` for `P = Q` (the identity coupling) is a remark; the theorems are stated for
  `√n W₂²(Pₙ, Q)` directly. The sample may be arbitrary (no independence is used).
* `σ²(P, P) = 0` (the optimal potential for `P = Q` is `‖x‖²/2`, so `‖x‖² − 2φ₀(x)` is
  constant) is a second remark, not formalized. The result proved is stronger than the failure
  of convergence to `0 = N(0, σ²(P, P))`: since `√n W₂²(Pₙ, Q) ≥ k > 0` for every sample and
  every `n ≥ 1` (`le_sqrt_mul_empiricalTransportCost`), every subsequential weak limit is
  carried by `[k, ∞)`, so no centred Gaussian limit, of any variance, is possible.
* The first part of the paper's argument, `√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) → 0` in probability
  for this `P = Q` (from Theorem 4.1 with `σ²(P, P) = 0`), is not needed for the conclusion and
  is not formalized for this `P`; Theorem 4.1 is available only in the abstract form of
  `EmpiricalProcess.Literature.DelBarrioLoubes`, with the stability hypothesis `hstab`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory Filter Finset Metric
open scoped Topology ENNReal

section LowerBound

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **The deterministic lower bound.** If `Q` is a probability with `Q(B(z, r)) ≤ c rˢ` for every
ball, then for every `n ≥ 1` points `x₀, …, x_{n-1}`, every transport plan from `Q` to their
empirical measure costs at least `(2nc)^{-2/s}/2`: the mass of `Q` outside the union of the
balls of radius `r = (2nc)^{-1/s}` about the atoms is at least `1/2`, and it travels at least
`r`. -/
theorem le_empiricalTransportCost_of_measureReal_ball_le {Q : Measure E}
    [IsProbabilityMeasure Q] {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hball : ∀ (z : E) (r : ℝ), 0 < r → Q.real (ball z r) ≤ c * r ^ s) {n : ℕ} (hn : 0 < n)
    {x : ℕ → E} (hint : ∀ i < n, Integrable (fun y => dist (x i) y ^ 2) Q) :
    (2 * n * c) ^ (-(2 / s)) / 2 ≤ empiricalTransportCost Q n x := by
  have hnc : 0 < 2 * (n : ℝ) * c := by positivity
  set r : ℝ := (2 * n * c) ^ (-(1 / s)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hnc _
  have hrs : r ^ s = (2 * n * c)⁻¹ := by
    rw [hr, ← Real.rpow_mul hnc.le, neg_mul, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_neg_one]
  have hr2 : r ^ (2 : ℝ) = (2 * n * c) ^ (-(2 / s)) := by
    rw [hr, ← Real.rpow_mul hnc.le]; congr 1; ring
  set G : Set E := (⋃ j ∈ range n, ball (x j) r)ᶜ with hG
  have hU : MeasurableSet (⋃ j ∈ range n, ball (x j) r) :=
    Finset.measurableSet_biUnion _ fun j _ => measurableSet_ball
  have hGm : MeasurableSet G := hU.compl
  -- `Q(G) ≥ 1/2`
  have hQG : 1 / 2 ≤ Q.real G := by
    rw [hG, measureReal_compl hU, probReal_univ]
    have h1 : Q.real (⋃ j ∈ range n, ball (x j) r) ≤ ∑ j ∈ range n, Q.real (ball (x j) r) :=
      measureReal_biUnion_finset_le _ _
    have h2 : ∑ j ∈ range n, Q.real (ball (x j) r) ≤ ∑ _j ∈ range n, c * r ^ s :=
      sum_le_sum fun j _ => hball _ _ hr0
    rw [sum_const, card_range, nsmul_eq_mul, hrs] at h2
    have h3 : (n : ℝ) * (c * (2 * n * c)⁻¹) = 1 / 2 := by field_simp
    linarith
  -- every plan costs at least `r² Q(G)`
  have := nonempty_transportPlan Q hn
  refine le_ciInf fun ⟨π, hπ⟩ => ?_
  have hterm : ∀ i ∈ range n, r ^ 2 * (π i).real G ≤ ∫ y, dist (x i) y ^ 2 ∂(π i) := by
    intro i hi
    rw [mem_range] at hi
    have := hπ.isFiniteMeasure hi
    have hle : ∀ y, G.indicator (fun _ => r ^ 2) y ≤ dist (x i) y ^ 2 := by
      intro y
      by_cases hy : y ∈ G
      · rw [Set.indicator_of_mem hy]
        have : r ≤ dist (x i) y := by
          simp only [hG, Set.mem_compl_iff, Set.mem_iUnion, mem_ball, not_exists,
            not_lt] at hy
          rw [dist_comm]; exact hy i (mem_range.2 hi)
        exact pow_le_pow_left₀ hr0.le this 2
      · rw [Set.indicator_of_notMem hy]; positivity
    calc r ^ 2 * (π i).real G = ∫ y, G.indicator (fun _ => r ^ 2) y ∂(π i) := by
          rw [integral_indicator_const _ hGm, smul_eq_mul, mul_comm]
      _ ≤ ∫ y, dist (x i) y ^ 2 ∂(π i) :=
          integral_mono ((integrable_const _).indicator hGm)
            ((hint i hi).mono_measure (hπ.le hi)) hle
  have hsumG : ∑ i ∈ range n, (π i).real G = Q.real G := by
    have hfin : ∀ i ∈ range n, π i G ≠ ∞ := fun i hi =>
      ne_top_of_le_ne_top (measure_ne_top Q G) (hπ.le (mem_range.1 hi) G)
    have hsum := congrArg (fun m : Measure E => m G) hπ.sum
    simp only [Measure.coe_finsetSum, Finset.sum_apply] at hsum
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum hfin, hsum]
  calc (2 * n * c) ^ (-(2 / s)) / 2 = r ^ 2 * (1 / 2) := by
        rw [← hr2, Real.rpow_two]; ring
    _ ≤ r ^ 2 * Q.real G := by gcongr
    _ = ∑ i ∈ range n, r ^ 2 * (π i).real G := by rw [← mul_sum, hsumG]
    _ ≤ planCost π n x := sum_le_sum hterm

/-- For `s ≥ 4` the normalised cost `√n · W₂²(Pₙ, Q)` stays above the constant `(2c)^{-2/s}/2`
for every `n ≥ 1` and every sample. -/
theorem le_sqrt_mul_empiricalTransportCost {Q : Measure E} [IsProbabilityMeasure Q] {c s : ℝ}
    (hc : 0 < c) (hs : 4 ≤ s)
    (hball : ∀ (z : E) (r : ℝ), 0 < r → Q.real (ball z r) ≤ c * r ^ s)
    (hint : ∀ z, Integrable (fun y => dist z y ^ 2) Q) {n : ℕ} (hn : 0 < n) (x : ℕ → E) :
    (2 * c) ^ (-(2 / s)) / 2 ≤ Real.sqrt n * empiricalTransportCost Q n x := by
  have hs0 : 0 < s := by linarith
  have hlow := le_empiricalTransportCost_of_measureReal_ball_le hc hs0 hball hn
    (x := x) fun i _ => hint (x i)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hsplit : (2 * n * c) ^ (-(2 / s)) = (2 * c) ^ (-(2 / s)) * (n : ℝ) ^ (-(2 / s)) := by
    rw [show 2 * (n : ℝ) * c = 2 * c * n by ring, Real.mul_rpow (by positivity) hn0.le]
  have hpow : 1 ≤ Real.sqrt n * (n : ℝ) ^ (-(2 / s)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
    exact Real.one_le_rpow hn1 (by
      have : 2 / s ≤ 1 / 2 := by rw [div_le_iff₀ hs0]; linarith
      linarith)
  have hk : 0 < (2 * c) ^ (-(2 / s)) := Real.rpow_pos_of_pos (by positivity) _
  calc (2 * c) ^ (-(2 / s)) / 2 ≤ (2 * c) ^ (-(2 / s)) / 2 *
        (Real.sqrt n * (n : ℝ) ^ (-(2 / s))) := le_mul_of_one_le_right (by positivity) hpow
    _ = Real.sqrt n * ((2 * n * c) ^ (-(2 / s)) / 2) := by rw [hsplit]; ring
    _ ≤ Real.sqrt n * empiricalTransportCost Q n x :=
        mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg _)

/-- For `s > 4`, `√n · W₂²(Pₙ, Q) → ∞` for every sample. -/
theorem tendsto_sqrt_mul_empiricalTransportCost_atTop {Q : Measure E} [IsProbabilityMeasure Q]
    {c s : ℝ} (hc : 0 < c) (hs : 4 < s)
    (hball : ∀ (z : E) (r : ℝ), 0 < r → Q.real (ball z r) ≤ c * r ^ s)
    (hint : ∀ z, Integrable (fun y => dist z y ^ 2) Q) (x : ℕ → E) :
    Tendsto (fun n : ℕ => Real.sqrt n * empiricalTransportCost Q n x) atTop atTop := by
  have hs0 : 0 < s := by linarith
  set k : ℝ := (2 * c) ^ (-(2 / s)) / 2
  have hk : 0 < k := by
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * c by positivity) (-(2 / s)); positivity
  have he : 0 < 1 / 2 - 2 / s := by
    have : 2 / s < 1 / 2 := by rw [div_lt_iff₀ hs0]; linarith
    linarith
  have hlim : Tendsto (fun n : ℕ => k * (n : ℝ) ^ (1 / 2 - 2 / s)) atTop atTop :=
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).const_mul_atTop hk
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow := le_empiricalTransportCost_of_measureReal_ball_le hc hs0 hball hn
    (x := x) fun i _ => hint (x i)
  have hsplit : (2 * n * c) ^ (-(2 / s)) = (2 * c) ^ (-(2 / s)) * (n : ℝ) ^ (-(2 / s)) := by
    rw [show 2 * (n : ℝ) * c = 2 * c * n by ring, Real.mul_rpow (by positivity) hn0.le]
  calc k * (n : ℝ) ^ (1 / 2 - 2 / s) = Real.sqrt n * ((2 * n * c) ^ (-(2 / s)) / 2) := by
        rw [hsplit, Real.sqrt_eq_rpow, sub_eq_add_neg, Real.rpow_add hn0]; ring
    _ ≤ Real.sqrt n * empiricalTransportCost Q n x :=
        mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg _)

/-- For `s ≥ 4`, for every random sample `X` on any probability space, `√n · W₂²(Pₙ, Q)` does not
converge to `0` in probability. -/
theorem not_tendstoInMeasure_sqrt_mul_empiricalTransportCost {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {Q : Measure E} [IsProbabilityMeasure Q] {c s : ℝ}
    (hc : 0 < c) (hs : 4 ≤ s)
    (hball : ∀ (z : E) (r : ℝ), 0 < r → Q.real (ball z r) ≤ c * r ^ s)
    (hint : ∀ z, Integrable (fun y => dist z y ^ 2) Q) (X : Ω → ℕ → E) :
    ¬ TendstoInMeasure ℙ (fun (n : ℕ) ω => Real.sqrt n * empiricalTransportCost Q n (X ω)) atTop
      (fun _ => 0) := by
  intro h
  set k : ℝ := (2 * c) ^ (-(2 / s)) / 2
  have hk : 0 < k := by
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * c by positivity) (-(2 / s)); positivity
  have hlim := h (ENNReal.ofReal k) (ENNReal.ofReal_pos.2 hk)
  have hone : ∀ n : ℕ, 0 < n → ℙ {ω | ENNReal.ofReal k ≤
      edist (Real.sqrt n * empiricalTransportCost Q n (X ω)) 0} = 1 := by
    intro n hn
    rw [← measure_univ (μ := ℙ)]
    apply congrArg (fun s => ℙ s)
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [edist_dist, Real.dist_eq, sub_zero]
    have := le_sqrt_mul_empiricalTransportCost hc hs hball hint hn (X ω)
    exact ENNReal.ofReal_le_ofReal (this.trans (le_abs_self _))
  have : Tendsto (fun n : ℕ => ℙ {ω | ENNReal.ofReal k ≤
      edist (Real.sqrt n * empiricalTransportCost Q n (X ω)) 0}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn => (hone n hn).symm)
  exact one_ne_zero (tendsto_nhds_unique this hlim)

end LowerBound

/-! ### The uniform law on the unit cube -/

section Cube

/-- The unit cube `[0, 1]ᵈ` in Euclidean space `ℝᵈ`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.Icc 0 1

/-- The uniform law on the unit cube of `ℝᵈ`. -/
noncomputable def uniformCube (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (unitCube d)

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 _).measurable

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

instance (d : ℕ) : IsProbabilityMeasure (uniformCube d) :=
  ⟨by rw [uniformCube, Measure.restrict_apply_univ, volume_unitCube]⟩

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have : unitCube d = WithLp.toLp 2 '' Set.Icc (0 : Fin d → ℝ) 1 := by
    ext y
    constructor
    · intro hy; exact ⟨WithLp.ofLp y, hy, WithLp.toLp_ofLp 2 y⟩
    · rintro ⟨z, hz, rfl⟩; simpa [unitCube] using hz
  rw [this]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

theorem integrable_dist_sq_uniformCube (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => dist z y ^ 2) (uniformCube d) :=
  ((continuous_const.dist continuous_id).pow 2).continuousOn.integrableOn_compact
    (isCompact_unitCube d)

/-- The uniform law on the cube has `Q(B(z, r)) ≤ c rᵈ` with `c` the volume of the unit ball. -/
theorem measureReal_ball_uniformCube_le {d : ℕ} (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    (uniformCube d).real (ball z r) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) * r ^ (d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : (uniformCube d).real (ball z r) ≤ volume.real (ball z r) :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (Measure.restrict_le_self _)
  refine h1.trans_eq ?_
  rw [measureReal_def, Measure.addHaar_ball _ _ hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, Real.rpow_natCast,
    measureReal_def, mul_comm]

theorem measureReal_ball_euclideanSpace_pos (d : ℕ) (hd : 0 < d) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- **Remark 4.4, second paragraph** (p. 949): for `P = Q` the uniform law on the unit cube of
`ℝᵈ`, `d ≥ 5`, and every sample, `√n (W₂²(Pₙ, Q) − W₂²(P, Q)) = √n W₂²(Pₙ, Q) → ∞`. -/
theorem tendsto_sqrt_mul_empiricalTransportCost_uniformCube {d : ℕ} (hd : 5 ≤ d)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ => Real.sqrt n * empiricalTransportCost (uniformCube d) n x) atTop
      atTop :=
  tendsto_sqrt_mul_empiricalTransportCost_atTop
    (measureReal_ball_euclideanSpace_pos d (by omega))
    (by exact_mod_cast (show 4 < d by omega))
    (fun z r hr => measureReal_ball_uniformCube_le (by omega) z hr)
    (integrable_dist_sq_uniformCube d) x

/-- **Remark 4.4, second paragraph** (p. 949): for `P = Q` the uniform law on the unit cube of
`ℝᵈ`, `d ≥ 4`, and every random sample `X`, `√n (W₂²(Pₙ, Q) − W₂²(P, Q)) = √n W₂²(Pₙ, Q)` does
not converge to `0` in probability; so the centring `E W₂²(Pₙ, Q)` of Theorem 4.1 cannot be
replaced by `W₂²(P, Q)`. Since `σ²(P, P) = 0` (a remark, not formalized), `0` is the limit
`N(0, σ²(P, P))` that the replaced centring would give; more strongly, the statistic is at least
a constant `k > 0` for every sample (`le_sqrt_mul_empiricalTransportCost`), so it has no centred
Gaussian limit at all. -/
theorem not_tendstoInMeasure_sqrt_mul_empiricalTransportCost_uniformCube {Ω : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {d : ℕ} (hd : 4 ≤ d)
    (X : Ω → ℕ → EuclideanSpace ℝ (Fin d)) :
    ¬ TendstoInMeasure ℙ
      (fun (n : ℕ) ω => Real.sqrt n * empiricalTransportCost (uniformCube d) n (X ω)) atTop
      (fun _ => 0) :=
  not_tendstoInMeasure_sqrt_mul_empiricalTransportCost ℙ
    (measureReal_ball_euclideanSpace_pos d (by omega))
    (by exact_mod_cast hd) (fun z r hr => measureReal_ball_uniformCube_le (by omega) z hr)
    (integrable_dist_sq_uniformCube d) X

end Cube

end EmpiricalProcess.DelBarrioLoubes
