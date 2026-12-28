/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.PreGaussianDonsker

/-!
# Constructions of Gaussian-dominated functions

Tools for verifying the hypothesis "`ρ` is Gaussian-dominated" of Theorem 2.11.11 and
Corollary 2.11.12 (van der Vaart and Wellner (2023), §2.11.2, pp. 302–303) in examples.

## Main declarations

* `IsGaussianDominatedBy.mono`: a function bounded by a Gaussian-dominated function is
  Gaussian-dominated.
* `isGaussianDominatedBy_of_process`: a centered Gaussian process whose standard deviation
  semimetric `σ` is separable (a countable `σ`-dense set) and whose paths are almost surely
  bounded and uniformly `σ`-continuous makes every `d ≤ σ` Gaussian-dominated. Doob separability
  is derived from the uniform continuity of the paths.
* `IsGaussianDominatedBy.const_mul`: `c d` is Gaussian-dominated if `d` is, for `c > 0` (the
  process is multiplied by `c`).
* `isGaussianDominatedBy_mul_sqrt_abs_sub`: `c |φ(s) − φ(t)|^{1/2}` is Gaussian-dominated for
  every bounded `φ : T → ℝ` and `c > 0`, through Brownian motion `W(φ(t))` with variance
  parameter `c²`. In particular the semimetric `|s − t|^{1/2}` on `[0, 1]` of Example 2.11.14
  (p. 304) is Gaussian-dominated; the book argues this through its finite entropy integral.

## Non-vacuity

`isGaussianDominatedBy_mul_sqrt_abs_sub` is itself an existence statement with no hypothesis
beyond boundedness; for `φ = id` on `[0, 1]` the dominating process is a nondegenerate Brownian
motion.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory Metric
open scoped ENNReal NNReal Topology

section Constructions

/-- **Monotonicity**: a function bounded by a Gaussian-dominated function is Gaussian-dominated
(van der Vaart and Wellner (2023), pp. 302–303: the definition is an upper bound). -/
theorem IsGaussianDominatedBy.mono {T : Type} {d d' : T → T → ℝ} (hd : IsGaussianDominatedBy d)
    (h : ∀ s t, d' s t ≤ d s t) : IsGaussianDominatedBy d' := by
  obtain ⟨σ, Ω, _, P, _, G, hG, h0, hσ, hdσ, hsep, hpath⟩ := hd
  exact ⟨σ, Ω, inferInstance, P, inferInstance, G, hG, h0, hσ,
    fun s t => (h s t).trans (hdσ s t), hsep, hpath⟩

/-- **Gaussian domination from a process with uniformly continuous paths.** Let `G` be a centered
Gaussian process on a probability space, with standard deviation semimetric
`σ(s, t) = sd(G_s − G_t)`. Suppose that some countable set is `σ`-dense, and that almost every
path is bounded and uniformly `σ`-continuous. Then every `d ≤ σ` is Gaussian-dominated
(`IsGaussianDominatedBy`, van der Vaart and Wellner (2023), pp. 302–303). The pseudometric space
structure of the definition is `σ`, realized through the embedding `t ↦ G_t` into `L₂`; Doob
separability holds with the countable dense set as separant, by the continuity of the paths. -/
theorem isGaussianDominatedBy_of_process {T Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : T → Ω → ℝ} (hG : IsGaussianProcess G μ)
    (h0 : ∀ t, ∫ ω, G t ω ∂μ = 0) {d : T → T → ℝ}
    (hd : ∀ s t, d s t ≤ √(variance (fun ω => G s ω - G t ω) μ))
    (hsep : ∃ D : Set T, D.Countable ∧ ∀ t, ∀ ε : ℝ, 0 < ε → ∃ u ∈ D,
      √(variance (fun ω => G u ω - G t ω) μ) < ε)
    (hpath : ∀ᵐ ω ∂μ, (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t,
      √(variance (fun ω => G s ω - G t ω) μ) < δ → |G s ω - G t ω| < ε) ∧
      BddAbove (range fun t => |G t ω|)) :
    IsGaussianDominatedBy d := by
  classical
  have h2 : ∀ t, MemLp (G t) 2 μ := fun t => (hG.hasGaussianLaw_eval t).memLp_two
  let v : T → Lp ℝ 2 μ := fun t => (h2 t).toLp (G t)
  let σ : PseudoMetricSpace T := PseudoMetricSpace.induced v inferInstance
  have hσ : ∀ s t, σ.dist s t = √(variance (fun ω => G s ω - G t ω) μ) := fun s t => by
    change dist (v s) (v t) = _
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
      eLpNorm_two_toReal_eq_sqrt ((h2 s).sub (h2 t))]
    have hm : ∫ ω, (G s ω - G t ω) ∂μ = 0 := by
      rw [integral_sub ((h2 s).integrable one_le_two) ((h2 t).integrable one_le_two), h0, h0,
        sub_zero]
    rw [variance_of_integral_eq_zero (X := fun ω => G s ω - G t ω)
      (((h2 s).sub (h2 t)).aemeasurable) hm]
    rfl
  obtain ⟨D, hD, hDa⟩ := hsep
  refine ⟨σ, Ω, inferInstance, μ, inferInstance, G, hG, h0, hσ,
    fun s t => (hd s t).trans (hσ s t).ge, ⟨D, hD, ?_⟩, ?_⟩
  · choose u huD hu using fun t (n : ℕ) => hDa t (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    filter_upwards [hpath] with ω hω t
    let _ : PseudoMetricSpace T := σ
    have hut : Tendsto (u t) atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun n => dist_nonneg) (fun n => ((hσ _ _).trans_lt (hu t n)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨u t, huD t, hut, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδε⟩ := hω.1 ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hut δ hδ
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]; exact hδε _ _ ((hσ _ _).symm.trans_lt (hN n hn))⟩
  · filter_upwards [hpath] with ω hω
    let _ : PseudoMetricSpace T := σ
    refine ⟨Metric.uniformContinuous_iff.2 fun ε hε => ?_, hω.2⟩
    obtain ⟨δ, hδ, hδε⟩ := hω.1 ε hε
    exact ⟨δ, hδ, fun {s t} hst => by
      rw [Real.dist_eq]; exact hδε s t ((hσ s t).symm.trans_lt hst)⟩

/-- **Scaling** (used in Example 2.11.15, van der Vaart and Wellner (2023), p. 305, where the
ball condition of Corollary 2.11.12 holds "up to a multiple"): if `d` is Gaussian-dominated and
`c > 0`, then `c d` is Gaussian-dominated, through the process `c G`. -/
theorem IsGaussianDominatedBy.const_mul {T : Type} {d : T → T → ℝ} (hd : IsGaussianDominatedBy d)
    {c : ℝ} (hc : 0 < c) : IsGaussianDominatedBy fun s t => c * d s t := by
  obtain ⟨σ, Ω, _, μ, _, G, hG, h0, hσ, hdσ, ⟨D, hD, hsep⟩, hpath⟩ := hd
  let _ : PseudoMetricSpace T := σ
  have hvar : ∀ s t, √(variance (fun ω => c * G s ω - c * G t ω) μ) = c * dist s t := by
    intro s t
    rw [hσ, show (fun ω => c * G s ω - c * G t ω) = fun ω => c * (G s ω - G t ω) by
      funext ω; ring, variance_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hcG : IsGaussianProcess (fun t ω => c * G t ω) μ := by
    simpa [smul_eq_mul] using hG.smul fun _ => c
  refine isGaussianDominatedBy_of_process hcG (fun t => by rw [integral_const_mul, h0, mul_zero])
    (fun s t => by rw [hvar]; exact mul_le_mul_of_nonneg_left (hdσ s t) hc.le) ?_ ?_
  · obtain ⟨ω, hω⟩ := hsep.exists
    refine ⟨D, hD, fun t ε hε => ?_⟩
    obtain ⟨u, huD, hut, -⟩ := hω t
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hut (ε / c) (div_pos hε hc)
    refine ⟨u N, huD N, ?_⟩
    rw [hvar]
    have := hN N le_rfl
    rw [lt_div_iff₀ hc] at this
    linarith
  · filter_upwards [hpath] with ω hω
    refine ⟨fun ε hε => ?_, ?_⟩
    · obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 hω.1 (ε / c) (div_pos hε hc)
      refine ⟨c * δ, mul_pos hc hδ, fun s t hst => ?_⟩
      rw [hvar] at hst
      have h1 := hδε (lt_of_mul_lt_mul_left hst hc.le)
      rw [Real.dist_eq, lt_div_iff₀ hc] at h1
      rw [← mul_sub, abs_mul, abs_of_pos hc]
      linarith
    · obtain ⟨B, hB⟩ := hω.2
      refine ⟨c * B, ?_⟩
      rintro _ ⟨t, rfl⟩
      show |c * G t ω| ≤ c * B
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (hB ⟨t, rfl⟩) hc.le

/-- **The semimetric `c |φ(s) − φ(t)|^{1/2}` is Gaussian-dominated** for every bounded
`φ : T → ℝ` and `c > 0`: it is the standard deviation semimetric of `W(φ(t))` for a two-sided
Brownian motion `W` with variance parameter `c²`, whose paths are continuous, hence bounded and
uniformly continuous on `[−R, R]`. For `φ = id` on `[0, 1]` this is the semimetric
`|s − t|^{1/2}` of Example 2.11.14 (van der Vaart and Wellner (2023), p. 304), which the book
shows to be Gaussian-dominated through its finite entropy integral. -/
theorem isGaussianDominatedBy_mul_sqrt_abs_sub {T : Type} (φ : T → ℝ) {R : ℝ}
    (hR : ∀ t, |φ t| ≤ R) {c : ℝ} (hc : 0 < c) :
    IsGaussianDominatedBy fun s t => c * √|φ s - φ t| := by
  obtain ⟨Ω, _, μ, W, hμ, -, hWc, -, hWg, hW⟩ := exists_twoSidedBrownianMotion (c ^ 2) (sq_nonneg c)
  have hvar : ∀ a b : ℝ, √(variance (fun ω => W a ω - W b ω) μ) = c * √|a - b| := by
    intro a b
    have h := hW.variance_sub a b
    rw [twoSidedBrownianCov_incr] at h
    rw [show (fun ω => W a ω - W b ω) = W a - W b from rfl, h, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
  refine isGaussianDominatedBy_of_process (G := fun t ω => W (φ t) ω)
    (hW.isGaussianProcess.comp_right φ) (fun t => hW.integral_eq_zero (φ t))
    (fun s t => (hvar _ _).ge) ?_ (ae_of_all _ fun ω => ⟨fun ε hε => ?_, ?_⟩)
  · -- a countable set whose image is dense in the range of `φ`
    obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (range φ)
    refine ⟨(fun x : range φ => x.2.choose) '' S, hSc.image _, fun t ε hε => ?_⟩
    have hδ : 0 < (ε / c) ^ 2 := by positivity
    obtain ⟨x, hxS, hx⟩ := hSd.exists_dist_lt ⟨φ t, t, rfl⟩ hδ
    refine ⟨x.2.choose, mem_image_of_mem _ hxS, ?_⟩
    rw [hvar, x.2.choose_spec]
    have h1 : |(x : ℝ) - φ t| < (ε / c) ^ 2 := by
      rw [abs_sub_comm]; exact hx
    have h2 : √|(x : ℝ) - φ t| < ε / c := by
      rw [Real.sqrt_lt' (div_pos hε hc)]; exact h1
    rw [lt_div_iff₀ hc] at h2
    linarith
  · -- uniform continuity, from continuity on the compact interval `[−R, R]`
    have huc := (isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous
      (hWc ω).continuousOn
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    have hmem : ∀ t, φ t ∈ Icc (-R) R := fun t => abs_le.1 (hR t)
    refine ⟨c * √δ, mul_pos hc (Real.sqrt_pos.2 hδ), fun s t hst => ?_⟩
    rw [hvar] at hst
    have h1 : √|φ s - φ t| < √δ := lt_of_mul_lt_mul_left hst hc.le
    rw [Real.sqrt_lt_sqrt_iff (abs_nonneg _)] at h1
    have h2 := hδε (φ s) (hmem s) (φ t) (hmem t) (by rw [Real.dist_eq]; exact h1)
    rwa [Real.dist_eq] at h2
  · obtain ⟨M, hM⟩ := hWg ω
    have hM0 : 0 ≤ M := by
      have := hM 0
      have h1 : (0 : ℝ) ≤ 1 + |(0 : ℝ)| := by positivity
      nlinarith [abs_nonneg (W 0 ω), abs_nonneg (0 : ℝ)]
    refine ⟨M * (1 + R), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hM (φ t)).trans (mul_le_mul_of_nonneg_left (by linarith [hR t]) hM0)

end Constructions

end EmpiricalProcess
