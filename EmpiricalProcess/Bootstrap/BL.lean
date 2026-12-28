/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The bounded Lipschitz distance

van der Vaart and Wellner (2023), §1.12: `BL₁(D)` is the set of functions `f : D → ℝ` with
`‖f‖_∞ ≤ 1` and `|f(x) − f(y)| ≤ d(x, y)`, and
`d_BL(L₁, L₂) = sup_{f ∈ BL₁} |∫ f dL₁ − ∫ f dL₂|`. On a separable space, weak convergence of
Borel probability measures along a countably generated filter is equivalent to `d_BL → 0`: the
metrization part of Theorem 1.12.4 (p. 72), which the book states for separable limits on a
general metric space. The separability and completeness assertions of that theorem are in
`EmpiricalProcess.Weak.BoundedLipschitzSeparable`, `EmpiricalProcess.Weak.BoundedLipschitzComplete`
and `EmpiricalProcess.Weak.Metrization`.

## Main declarations

* `BL1`, `dBL`; `dBL_nonneg`, `abs_integral_sub_le_dBL`, `dBL_le_two`, `dBL_comm`, `dBL_triangle`.
* `dBL_map_le_of_lipschitzWith`: `d_BL(μ ∘ g⁻¹, ν ∘ g⁻¹) ≤ max(K, 1) d_BL(μ, ν)` for
  `K`-Lipschitz measurable `g`.
* `integral_sub_le_of_levyProkhorovEDist_lt`: `∫ f dμ − ∫ f dν ≤ 3ε` for `f ∈ BL₁` when the
  Lévy–Prokhorov distance is below `ε` (so `d_BL ≤ 3 d_LP`). The constant `3` is for the
  max-norm class `BL₁` of §1.12 and is sharp; Appendix A.5 (p. 626) uses the factor `2`, which
  holds for the sum-norm class `‖f‖_∞ + ‖f‖_L ≤ 1`.
* `tendsto_iff_tendsto_dBL`: on a separable pseudometric space, `μₙ → μ` weakly iff
  `d_BL(μₙ, μ) → 0`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

variable {B : Type*} [PseudoMetricSpace B]

/-- `BL₁(B)`: functions bounded by `1` and `1`-Lipschitz (§1.12). -/
def BL1 (B : Type*) [PseudoMetricSpace B] : Set (B → ℝ) :=
  {f | (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f}

/-- The bounded Lipschitz distance `d_BL(μ, ν) = sup_{f ∈ BL₁} |∫ f dμ − ∫ f dν|` (§1.12).
Meaningful for probability measures on a space with `OpensMeasurableSpace`; otherwise the
integrals and the real supremum may take junk values. -/
noncomputable def dBL [MeasurableSpace B] (μ ν : Measure B) : ℝ :=
  ⨆ f : BL1 B, |∫ x, (f : B → ℝ) x ∂μ - ∫ x, (f : B → ℝ) x ∂ν|

/-- A member of `BL₁` as a bounded continuous function. -/
noncomputable def BL1.toBCF {f : B → ℝ} (hf : f ∈ BL1 B) : B →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf.2.continuous⟩ 2 fun x y => by
    rw [Real.dist_eq]
    have := hf.1 x; have := hf.1 y
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ 2 := by linarith

theorem BL1.toBCF_apply {f : B → ℝ} (hf : f ∈ BL1 B) (x : B) : BL1.toBCF hf x = f x := rfl

variable [MeasurableSpace B]

theorem abs_integral_BL1_le_one {μ : Measure B} [IsProbabilityMeasure μ] {f : B → ℝ}
    (hf : f ∈ BL1 B) : |∫ x, f x ∂μ| ≤ 1 := by
  calc |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const 1) (Eventually.of_forall hf.1)
    _ = 1 := by simp

theorem abs_integral_sub_BL1_le_two {μ ν : Measure B} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : B → ℝ} (hf : f ∈ BL1 B) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 := by
  have h1 := abs_integral_BL1_le_one (μ := μ) hf
  have h2 := abs_integral_BL1_le_one (μ := ν) hf
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂ν| := abs_sub _ _
    _ ≤ 2 := by linarith

theorem bddAbove_dBL (μ ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (range fun f : BL1 B => |∫ x, (f : B → ℝ) x ∂μ - ∫ x, (f : B → ℝ) x ∂ν|) :=
  ⟨2, by rintro _ ⟨f, rfl⟩; exact abs_integral_sub_BL1_le_two f.2⟩

theorem abs_integral_sub_le_dBL {μ ν : Measure B} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : B → ℝ} (hf : f ∈ BL1 B) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ dBL μ ν :=
  le_ciSup (f := fun f : BL1 B => |∫ x, (f : B → ℝ) x ∂μ - ∫ x, (f : B → ℝ) x ∂ν|)
    (bddAbove_dBL μ ν) ⟨f, hf⟩

theorem dBL_nonneg (μ ν : Measure B) : 0 ≤ dBL μ ν :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem dBL_le_two (μ ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dBL μ ν ≤ 2 :=
  Real.iSup_le (fun f => abs_integral_sub_BL1_le_two f.2) zero_le_two

theorem dBL_comm (μ ν : Measure B) : dBL μ ν = dBL ν μ := by
  simp only [dBL, abs_sub_comm]

theorem dBL_triangle (μ ν ρ : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : dBL μ ρ ≤ dBL μ ν + dBL ν ρ := by
  refine Real.iSup_le (fun f => ?_) (add_nonneg (dBL_nonneg _ _) (dBL_nonneg _ _))
  calc |∫ x, (f : B → ℝ) x ∂μ - ∫ x, (f : B → ℝ) x ∂ρ|
      ≤ |∫ x, (f : B → ℝ) x ∂μ - ∫ x, (f : B → ℝ) x ∂ν| +
        |∫ x, (f : B → ℝ) x ∂ν - ∫ x, (f : B → ℝ) x ∂ρ| := abs_sub_le _ _ _
    _ ≤ dBL μ ν + dBL ν ρ :=
        add_le_add (abs_integral_sub_le_dBL f.2) (abs_integral_sub_le_dBL f.2)

/-! ### Comparison with the Lévy–Prokhorov distance -/

section LevyProkhorov

variable [OpensMeasurableSpace B]

/-- **`d_BL ≤ 3 d_LP`**, one side: if the Lévy–Prokhorov distance of probability measures `μ, ν`
is below `ε`, then `∫ f dμ − ∫ f dν ≤ 3ε` for every `f ∈ BL₁`. -/
theorem integral_sub_le_of_levyProkhorovEDist_lt {μ ν : Measure B} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) (h : levyProkhorovEDist μ ν < ENNReal.ofReal ε)
    {f : B → ℝ} (hf : f ∈ BL1 B) : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ 3 * ε := by
  set g : B →ᵇ ℝ := BL1.toBCF hf + BoundedContinuousFunction.const B 1 with hgdef
  have hg : ∀ x, g x = f x + 1 := fun x => rfl
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; linarith [neg_abs_le (f x), hf.1 x]
  have hgM : ‖g‖ ≤ 2 := by
    refine (BoundedContinuousFunction.norm_le zero_le_two).2 fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x), hg]; linarith [le_abs_self (f x), hf.1 x]
  set M := ‖g‖ with hMdef
  have hM0 : 0 ≤ M := norm_nonneg _
  set φ : ℝ → ℝ := fun s => ν.real {a | s ≤ g a} with hφdef
  have hφa : Antitone φ := fun s s' hss' => measureReal_mono (fun a (ha : s' ≤ g a) =>
    show s ≤ g a from hss'.trans ha)
  have hφ0 : ∀ s, 0 ≤ φ s := fun s => measureReal_nonneg
  have hφ1 : ∀ s, φ s ≤ 1 := fun s =>
    (measureReal_mono (μ := ν) (subset_univ {a | s ≤ g a})).trans_eq probReal_univ
  set ψ : ℝ → ℝ := fun t => ν.real (thickening ε {a | t ≤ g a}) with hψdef
  have hψa : Antitone ψ := fun t t' htt' => measureReal_mono (thickening_subset_of_subset ε
    (show {a | t' ≤ g a} ⊆ {a | t ≤ g a} from fun a ha => le_trans htt' ha))
  -- the Lévy–Prokhorov bound
  have h1 := BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt μ ν hε h g
    (Eventually.of_forall hg0)
  -- the enlarged level sets
  have hsub : ∀ t, ψ t ≤ φ (t - ε) := by
    intro t
    refine measureReal_mono fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    have hlip : dist (g x) (g y) ≤ dist x y := by
      have := hf.2.dist_le_mul x y
      simpa [hg, Real.dist_eq, NNReal.coe_one] using this
    show t - ε ≤ g x
    have hy' : t ≤ g y := hy
    rw [Real.dist_eq] at hlip
    linarith [neg_abs_le (g x - g y)]
  -- the shifted integral
  have h2 : ∫ t in Ioc 0 M, ψ t ≤ ε + ∫ t in Ioc 0 M, φ t := by
    rw [← intervalIntegral.integral_of_le hM0, ← intervalIntegral.integral_of_le hM0]
    calc ∫ t in (0 : ℝ)..M, ψ t ≤ ∫ t in (0 : ℝ)..M, φ (t - ε) :=
          intervalIntegral.integral_mono_on hM0 hψa.intervalIntegrable
            (hφa.comp_monotone fun a b hab => sub_le_sub_right hab ε).intervalIntegrable
            fun t _ => hsub t
      _ = ∫ s in (0 - ε)..(M - ε), φ s := intervalIntegral.integral_comp_sub_right φ ε
      _ ≤ ∫ s in (0 - ε)..M, φ s := by
          refine intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
            (Eventually.of_forall hφ0) hφa.intervalIntegrable
      _ = (∫ s in (0 - ε)..0, φ s) + ∫ s in (0 : ℝ)..M, φ s :=
          (intervalIntegral.integral_add_adjacent_intervals hφa.intervalIntegrable
            hφa.intervalIntegrable).symm
      _ ≤ ε + ∫ s in (0 : ℝ)..M, φ s := by
          refine add_le_add ?_ le_rfl
          calc ∫ s in (0 - ε)..0, φ s ≤ ∫ s in (0 - ε)..0, (1 : ℝ) :=
                intervalIntegral.integral_mono_on (by linarith) hφa.intervalIntegrable
                  intervalIntegrable_const fun s _ => hφ1 s
            _ = ε := by simp
  have h3 : ∫ x, g x ∂ν = ∫ t in Ioc 0 M, φ t :=
    BoundedContinuousFunction.integral_eq_integral_meas_le g ν (Eventually.of_forall hg0)
  have hfi : ∀ ρ : Measure B, IsProbabilityMeasure ρ → Integrable f ρ := fun ρ _ =>
    (BL1.toBCF hf).integrable ρ
  have hgfun : (fun x => g x) = fun x => f x + 1 := funext hg
  have hμ : ∫ x, g x ∂μ = ∫ x, f x ∂μ + 1 := by
    rw [hgfun, integral_add (hfi μ inferInstance) (integrable_const (1 : ℝ))]; simp
  have hν : ∫ x, g x ∂ν = ∫ x, f x ∂ν + 1 := by
    rw [hgfun, integral_add (hfi ν inferInstance) (integrable_const (1 : ℝ))]; simp
  rw [hμ] at h1
  rw [h3] at hν
  nlinarith [h1, h2, hgM, hν]

/-- **`d_BL ≤ 3 d_LP`**: if the Lévy–Prokhorov distance of probability measures is below `ε`,
then `d_BL(μ, ν) ≤ 3ε`. -/
theorem dBL_le_of_levyProkhorovEDist_lt {μ ν : Measure B} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) (h : levyProkhorovEDist μ ν < ENNReal.ofReal ε) :
    dBL μ ν ≤ 3 * ε := by
  refine Real.iSup_le (fun f => ?_) (by positivity)
  rw [abs_le]
  constructor
  · have := integral_sub_le_of_levyProkhorovEDist_lt hε
      (by rwa [levyProkhorovEDist_comm] at h) f.2 (μ := ν) (ν := μ)
    linarith
  · exact integral_sub_le_of_levyProkhorovEDist_lt hε h f.2

end LevyProkhorov

/-! ### Weak convergence and the bounded Lipschitz distance -/

section Tendsto

variable [OpensMeasurableSpace B] {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure B}
  {μ : ProbabilityMeasure B}

/-- Weak convergence implies `d_BL → 0` on a separable space (through the Lévy–Prokhorov
metric). -/
theorem tendsto_dBL_of_tendsto [TopologicalSpace.SeparableSpace B] [BorelSpace B]
    (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i => dBL (μs i : Measure B) μ) l (𝓝 0) := by
  have hLP : Tendsto (fun i => LevyProkhorov.ofMeasure (μs i)) l
      (𝓝 (LevyProkhorov.ofMeasure μ)) :=
    (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto μ).comp h
  rw [tendsto_iff_edist_tendsto_0] at hLP
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hev := (ENNReal.tendsto_nhds_zero.1 hLP) (ENNReal.ofReal (ε / 8))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hev] with i hi
  have hlt : levyProkhorovEDist (μs i : Measure B) (μ : Measure B) < ENNReal.ofReal (ε / 4) :=
    lt_of_le_of_lt hi ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hd := dBL_le_of_levyProkhorovEDist_lt (by positivity) hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)]
  linarith

/-- `d_BL → 0` implies weak convergence (bounded Lipschitz functions determine weak
convergence; Mathlib's `tendsto_iff_forall_lipschitz_integral_tendsto`). -/
theorem tendsto_of_tendsto_dBL [l.IsCountablyGenerated]
    (h : Tendsto (fun i => dBL (μs i : Measure B) μ) l (𝓝 0)) : Tendsto μs l (𝓝 μ) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2
    fun f ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  rcases isEmpty_or_nonempty B with hB | ⟨⟨x₀⟩⟩
  · simp only [integral_of_isEmpty]; exact tendsto_const_nhds
  set K : ℝ := max C L + 1 with hK
  have hK0 : 0 < K := by
    have : 0 ≤ C := (dist_nonneg).trans (hC x₀ x₀)
    positivity
  set g : B → ℝ := fun x => (f x - f x₀) / K with hgdef
  have hgBL : g ∈ BL1 B := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [hgdef, abs_div, abs_of_pos hK0, div_le_one hK0]
      have := hC x x₀
      rw [Real.dist_eq] at this
      linarith [le_max_left C L]
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, hgdef, ← sub_div, abs_div, abs_of_pos hK0,
        div_le_iff₀ hK0]
      have := hL.dist_le_mul x y
      rw [Real.dist_eq] at this
      have h1 : |f x - f x₀ - (f y - f x₀)| = |f x - f y| := by ring_nf
      rw [h1]
      calc |f x - f y| ≤ L * dist x y := this
        _ ≤ dist x y * K := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (by rw [hK]; linarith [le_max_right C (L : ℝ)])
              dist_nonneg
  have hfi : ∀ ρ : Measure B, IsProbabilityMeasure ρ → Integrable f ρ := fun ρ _ =>
    (integrable_const (|f x₀| + C)).mono' hL.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        have := hC x x₀
        rw [Real.dist_eq] at this
        linarith [abs_sub_abs_le_abs_sub (f x) (f x₀)])
  have hrep : ∀ ρ : Measure B, IsProbabilityMeasure ρ →
      ∫ x, f x ∂ρ = K * ∫ x, g x ∂ρ + f x₀ := by
    intro ρ hρ
    have hgi : Integrable g ρ := (BL1.toBCF hgBL).integrable ρ
    have h1 : ∫ x, (K * g x + f x₀) ∂ρ = K * ∫ x, g x ∂ρ + f x₀ := by
      rw [integral_add (hgi.const_mul K) (integrable_const (f x₀)), integral_const_mul,
        integral_const]
      simp
    rw [← h1]
    congr 1
    funext x
    simp only [hgdef]
    field_simp
    ring
  have hsq : Tendsto (fun i => K * dBL (μs i : Measure B) μ) l (𝓝 0) := by
    simpa using h.const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hsq
  rw [hrep _ inferInstance, hrep _ inferInstance, Real.norm_eq_abs,
    show K * ∫ x, g x ∂(μs i : Measure B) + f x₀ - (K * ∫ x, g x ∂(μ : Measure B) + f x₀) =
      K * (∫ x, g x ∂(μs i : Measure B) - ∫ x, g x ∂(μ : Measure B)) by ring, abs_mul,
    abs_of_pos hK0]
  exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_dBL hgBL) hK0.le

/-- **Theorem 1.12.4** (p. 72), metrization part, on a separable pseudometric space and along a
countably generated filter: weak convergence of Borel probability measures is equivalent to
convergence in the bounded Lipschitz distance. The completeness and separability assertions of
the theorem are not formalized. -/
theorem tendsto_iff_tendsto_dBL [TopologicalSpace.SeparableSpace B] [BorelSpace B]
    [l.IsCountablyGenerated] :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i => dBL (μs i : Measure B) μ) l (𝓝 0) :=
  ⟨tendsto_dBL_of_tendsto, tendsto_of_tendsto_dBL⟩

end Tendsto

/-! ### Lipschitz images -/

section LipschitzMap

variable {C : Type*} [PseudoMetricSpace C] [MeasurableSpace C]

/-- A `K`-Lipschitz measurable map changes the bounded Lipschitz distance by at most the factor
`max K 1`: `d_BL(μ ∘ g⁻¹, ν ∘ g⁻¹) ≤ max(K, 1) d_BL(μ, ν)`. (For `h ∈ BL₁(C)`,
`h ∘ g / max(K, 1) ∈ BL₁(B)`, as in the proofs on p. 525.) -/
theorem dBL_map_le_of_lipschitzWith [OpensMeasurableSpace C] {μ ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : B → C} {K : NNReal}
    (hg : LipschitzWith K g) (hgm : Measurable g) :
    dBL (μ.map g) (ν.map g) ≤ max (K : ℝ) 1 * dBL μ ν := by
  have hc : (0 : ℝ) < max (K : ℝ) 1 := lt_max_of_lt_right one_pos
  refine Real.iSup_le (fun f => ?_) (mul_nonneg hc.le (dBL_nonneg _ _))
  have hfm : Measurable (f : C → ℝ) := f.2.2.continuous.measurable
  rw [integral_map hgm.aemeasurable hfm.aestronglyMeasurable,
    integral_map hgm.aemeasurable hfm.aestronglyMeasurable]
  set h : B → ℝ := fun x => (f : C → ℝ) (g x) / max (K : ℝ) 1 with hh
  have hBL : h ∈ BL1 B := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [hh, abs_div, abs_of_pos hc, div_le_one hc]
      exact (f.2.1 _).trans (le_max_right _ _)
    · rw [hh, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc, NNReal.coe_one, one_mul,
        div_le_iff₀ hc]
      have h1 := f.2.2.dist_le_mul (g x) (g y)
      have h2 := hg.dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      calc |(f : C → ℝ) (g x) - (f : C → ℝ) (g y)| ≤ K * dist x y := h1.trans h2
        _ ≤ dist x y * max (K : ℝ) 1 := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) dist_nonneg
  have := abs_integral_sub_le_dBL (μ := μ) (ν := ν) hBL
  rw [hh, integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc] at this
  linarith

end LipschitzMap

/-! ### The bounded Lipschitz distance on a subspace -/

section SubtypeBL

variable [OpensMeasurableSpace B]

/-- **`d_BL` on a subspace is at most `d_BL` of the images.** For probability measures `μ`, `ν`
on a subspace `S ⊆ B`, `d_BL(μ, ν) ≤ d_BL(μ ∘ ι⁻¹, ν ∘ ι⁻¹)`, `ι : S → B` the inclusion: every
`f ∈ BL₁(S)` extends to a member of `BL₁(B)` (McShane extension, `LipschitzOnWith.extend_real`,
clipped to `[−1, 1]`). The reverse inequality (by restriction) is not needed here. -/
theorem dBL_le_dBL_map_subtypeVal {p : B → Prop} (μ ν : Measure (Subtype p))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dBL μ ν ≤ dBL (μ.map Subtype.val) (ν.map Subtype.val) := by
  classical
  have hv : Measurable (Subtype.val : Subtype p → B) := measurable_subtypeVal
  have : IsProbabilityMeasure (μ.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  refine Real.iSup_le (fun f => ?_) (dBL_nonneg _ _)
  set f₀ : B → ℝ := fun x => if h : p x then (f : Subtype p → ℝ) ⟨x, h⟩ else 0 with hf₀def
  have hf₀ : LipschitzOnWith 1 f₀ {x | p x} := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simp only [hf₀def, show p x from hx, show p y from hy, ↓reduceDIte]
    exact f.2.2.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg, hgf⟩ := hf₀.extend_real
  set g' : B → ℝ := fun x => max (-1) (min 1 (g x)) with hg'def
  have hg' : g' ∈ BL1 B :=
    ⟨fun x => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      (hg.const_min 1).const_max (-1)⟩
  have hcomp : ∀ s : Subtype p, g' s = (f : Subtype p → ℝ) s := fun s => by
    have h1 : g s = (f : Subtype p → ℝ) s := by
      rw [← hgf (show p s.1 from s.2)]
      simp [hf₀def, s.2]
    have h2 := abs_le.1 (f.2.1 s)
    simp only [hg'def, h1, min_eq_right h2.2, max_eq_right h2.1]
  have hgm : Measurable g' := hg'.2.continuous.measurable
  have := abs_integral_sub_le_dBL (μ := μ.map Subtype.val) (ν := ν.map Subtype.val) hg'
  rw [integral_map hv.aemeasurable hgm.aestronglyMeasurable,
    integral_map hv.aemeasurable hgm.aestronglyMeasurable] at this
  simpa only [hcomp] using this

end SubtypeBL

end EmpiricalProcess
