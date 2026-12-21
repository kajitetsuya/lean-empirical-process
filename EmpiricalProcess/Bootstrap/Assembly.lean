/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.BL
import EmpiricalProcess.Weak.MarginalLimit

/-!
# Bounded Lipschitz approximation in `ℓ^∞(T)` through finite nets

The projection argument used in the proofs of Theorems 2.9.6–2.9.7 (pp. 271–273; the projection
step is on p. 272) and Theorem 3.7.3 (p. 497), whose proof refers back to them, of van der Vaart
and Wellner (2023) reduces convergence in `ℓ^∞(T)` in the bounded
Lipschitz distance (§1.12, p. 72; §1.13, p. 76) to convergence of finite-dimensional marginals
plus asymptotic equicontinuity. For a finite `δ`-net `φ : Fin m → T` of `T` with respect to an
arbitrary function `ρ : T → T → ℝ` and a choice `jf : T → Fin m` of a net point within `δ` of
each `t`, a path `z` is compared with its projection `t ↦ z (φ (jf t))`, which depends on `z`
only through the vector `(z (φ j))_j`.

## Main declarations

* `oscSup ρ δ z`: the `δ`-oscillation `sup_{ρ(s, t) < δ} |z s − z t|`; `oscSup_le`,
  `oscSup_nonneg`, `oscSup_mono`.
* `norm_sub_realStep_coordVec_le_oscSup`: the projection error is at most the oscillation.
* `dBL_le_osc_add_marginal`: the deterministic inequality
  `d_BL(L, ν) ≤ ∫_* min(2, osc_δ) dL + d_BL(L ∘ π⁻¹, ν ∘ π⁻¹) + ∫ min(2, ‖z − Π z‖) dν`.
* `tendsto_integral_min_norm_sub_proj`: the last term vanishes along nets of radii tending to
  zero when `ν`-almost every path is uniformly `ρ`-continuous.
* `tendsto_dBL_of_marginals_of_osc`: marginal convergence on a set carrying arbitrarily fine
  finite nets, together with asymptotic equicontinuity in lower-integral form (implied by the
  book's outer-expectation condition `E*‖Gₙ‖_{F_δ} → 0`, since the lower integral is at most the
  outer one), gives `d_BL(Lₙ, ν) → 0`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {T : Type*}

/-! ### The oscillation modulus -/

/-- The `δ`-oscillation `sup {|z s − z t| : ρ(s, t) < δ}` of `z ∈ ℓ^∞(T)`, for an arbitrary
function `ρ : T → T → ℝ` (a real supremum; it is `0` when no pair qualifies). -/
noncomputable def oscSup (ρ : T → T → ℝ) (δ : ℝ) (z : LInf T) : ℝ :=
  ⨆ p : {p : T × T // ρ p.1 p.2 < δ}, |z p.1.1 - z p.1.2|

theorem abs_apply_sub_apply_le_two_mul_norm (z : LInf T) (s t : T) :
    |z s - z t| ≤ 2 * ‖z‖ := by
  have h1 := abs_apply_le_norm z s
  have h2 := abs_apply_le_norm z t
  calc |z s - z t| ≤ |z s| + |z t| := abs_sub _ _
    _ ≤ 2 * ‖z‖ := by linarith

theorem bddAbove_oscSup (ρ : T → T → ℝ) (δ : ℝ) (z : LInf T) :
    BddAbove (range fun p : {p : T × T // ρ p.1 p.2 < δ} => |z p.1.1 - z p.1.2|) :=
  ⟨2 * ‖z‖, by rintro _ ⟨p, rfl⟩; exact abs_apply_sub_apply_le_two_mul_norm z _ _⟩

theorem oscSup_nonneg (ρ : T → T → ℝ) (δ : ℝ) (z : LInf T) : 0 ≤ oscSup ρ δ z :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem oscSup_le (ρ : T → T → ℝ) (δ : ℝ) (z : LInf T) : oscSup ρ δ z ≤ 2 * ‖z‖ :=
  Real.iSup_le (fun p => abs_apply_sub_apply_le_two_mul_norm z _ _) (by positivity)

theorem abs_sub_le_oscSup {ρ : T → T → ℝ} {δ : ℝ} (z : LInf T) {s t : T} (h : ρ s t < δ) :
    |z s - z t| ≤ oscSup ρ δ z :=
  le_ciSup (f := fun p : {p : T × T // ρ p.1 p.2 < δ} => |z p.1.1 - z p.1.2|)
    (bddAbove_oscSup ρ δ z) ⟨(s, t), h⟩

theorem oscSup_mono (ρ : T → T → ℝ) {δ δ' : ℝ} (h : δ ≤ δ') (z : LInf T) :
    oscSup ρ δ z ≤ oscSup ρ δ' z :=
  Real.iSup_le (fun p => abs_sub_le_oscSup z (p.2.trans_le h)) (oscSup_nonneg _ _ _)

/-! ### The projection onto a finite net -/

section Projection

variable {m : ℕ}

theorem continuous_realStep_coordVec (φ : Fin m → T) (jf : T → Fin m) :
    Continuous fun z : LInf T => realStep jf (coordVec φ z) :=
  (continuous_realStep jf).comp (continuous_coordVec φ)

/-- The projection of `z` onto its values at a `δ`-net is within the `δ`-oscillation of `z`. -/
theorem norm_sub_realStep_coordVec_le_oscSup {ρ : T → T → ℝ} {δ : ℝ} {φ : Fin m → T}
    {jf : T → Fin m} (hjf : ∀ t, ρ t (φ (jf t)) < δ) (z : LInf T) :
    ‖z - realStep jf (coordVec φ z)‖ ≤ oscSup ρ δ z := by
  refine lp.norm_le_of_forall_le (oscSup_nonneg _ _ _) fun t => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, realStep_apply, Real.norm_eq_abs]
  exact abs_sub_le_oscSup z (hjf t)

theorem continuous_min_two_norm_sub_proj (φ : Fin m → T) (jf : T → Fin m) :
    Continuous fun z : LInf T => min 2 ‖z - realStep jf (coordVec φ z)‖ :=
  continuous_const.min (continuous_id.sub (continuous_realStep_coordVec φ jf)).norm

/-- A member of `BL₁(ℓ^∞(T))` composed with the step map is a member of `BL₁(ℝ^m)`. -/
theorem comp_realStep_mem_BL1 {f : LInf T → ℝ} (hf : f ∈ BL1 (LInf T)) (jf : T → Fin m) :
    (f ∘ realStep jf) ∈ BL1 (EuclideanSpace ℝ (Fin m)) := by
  refine ⟨fun v => hf.1 _, ?_⟩
  have hL : LipschitzWith 1 (realStep jf : EuclideanSpace ℝ (Fin m) → LInf T) :=
    LipschitzWith.of_dist_le_mul fun v w => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact norm_realStep_sub_le jf v w
  simpa using hf.2.comp hL

theorem abs_sub_BL1_le_min {f : LInf T → ℝ} (hf : f ∈ BL1 (LInf T)) (z w : LInf T) :
    |f z - f w| ≤ min 2 ‖z - w‖ := by
  refine le_min ?_ ?_
  · have h1 := hf.1 z; have h2 := hf.1 w
    calc |f z - f w| ≤ |f z| + |f w| := abs_sub _ _
      _ ≤ 2 := by linarith
  · have := hf.2.dist_le_mul z w
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this

theorem abs_integral_sub_integral_proj_le {μ : Measure (LInf T)} [IsProbabilityMeasure μ]
    {f : LInf T → ℝ} (hf : f ∈ BL1 (LInf T)) (φ : Fin m → T) (jf : T → Fin m) :
    |∫ z, f z ∂μ - ∫ z, f (realStep jf (coordVec φ z)) ∂μ|
      ≤ ∫ z, min 2 ‖z - realStep jf (coordVec φ z)‖ ∂μ := by
  have hfi : Integrable f μ := (BL1.toBCF hf).integrable μ
  have hgi : Integrable (fun z => f (realStep jf (coordVec φ z))) μ :=
    ((BL1.toBCF hf).compContinuous ⟨_, continuous_realStep_coordVec φ jf⟩).integrable μ
  have hmi : Integrable (fun z : LInf T => min 2 ‖z - realStep jf (coordVec φ z)‖) μ := by
    refine (integrable_const (2 : ℝ)).mono'
      (continuous_min_two_norm_sub_proj φ jf).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (norm_nonneg _))]
    exact min_le_left _ _
  rw [← integral_sub hfi hgi]
  refine abs_integral_le_integral_abs.trans (integral_mono (hfi.sub hgi).abs hmi fun z => ?_)
  exact abs_sub_BL1_le_min hf _ _

theorem integral_min_two_le_lintegral_osc {μ : Measure (LInf T)} [IsProbabilityMeasure μ]
    {ρ : T → T → ℝ} {δ : ℝ} {φ : Fin m → T} {jf : T → Fin m}
    (hjf : ∀ t, ρ t (φ (jf t)) < δ) :
    ∫ z, min 2 ‖z - realStep jf (coordVec φ z)‖ ∂μ
      ≤ (∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun z => le_min zero_le_two (norm_nonneg _))
    (continuous_min_two_norm_sub_proj φ jf).aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
    (min_le_min_left _ (norm_sub_realStep_coordVec_le_oscSup hjf z)))
  refine ne_top_of_le_ne_top (b := ∫⁻ _z, ENNReal.ofReal 2 ∂μ) (by simp) ?_
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- **The projection inequality** behind the proofs of Theorems 2.9.6–2.9.7 (pp. 271–273; the
projection step is on p. 272) and Theorem 3.7.3 (p. 497), whose proof refers back to them, of
van der Vaart and Wellner (2023), in the bounded Lipschitz distance of §1.12 (p. 72) and §1.13
(p. 76). For probability measures `L`, `ν` on `ℓ^∞(T)`, a finite family
`φ : Fin m → T` and a map `jf : T → Fin m` with `ρ(t, φ (jf t)) < δ` for every `t`, and the
projection `Π = realStep jf : ℝ^m → ℓ^∞(T)`,
`d_BL(L, ν) ≤ ∫_* min(2, osc_δ z) dL(z) + d_BL(L ∘ π_φ⁻¹, ν ∘ π_φ⁻¹)
  + ∫ min(2, ‖z − Π(π_φ z)‖) dν(z)`,
where `π_φ = coordVec φ`. The first term is a lower Lebesgue integral, since the oscillation
need not be measurable. -/
theorem dBL_le_osc_add_marginal (L ν : Measure (LInf T)) [IsProbabilityMeasure L]
    [IsProbabilityMeasure ν] {ρ : T → T → ℝ} {δ : ℝ} (φ : Fin m → T) (jf : T → Fin m)
    (hjf : ∀ t, ρ t (φ (jf t)) < δ) :
    dBL L ν ≤ (∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂L).toReal
      + dBL (L.map (coordVec φ)) (ν.map (coordVec φ))
      + ∫ z, min 2 ‖z - realStep jf (coordVec φ z)‖ ∂ν := by
  have hcm : Measurable (coordVec φ : LInf T → EuclideanSpace ℝ (Fin m)) :=
    (continuous_coordVec φ).measurable
  have : IsProbabilityMeasure (L.map (coordVec φ)) :=
    ⟨by rw [Measure.map_apply hcm MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (ν.map (coordVec φ)) :=
    ⟨by rw [Measure.map_apply hcm MeasurableSet.univ]; simp⟩
  have hnn : 0 ≤ ∫ z, min 2 ‖z - realStep jf (coordVec φ z)‖ ∂ν :=
    integral_nonneg fun z => le_min zero_le_two (norm_nonneg _)
  refine Real.iSup_le (fun f => ?_) (add_nonneg (add_nonneg ENNReal.toReal_nonneg
    (dBL_nonneg _ _)) hnn)
  obtain ⟨f, hf⟩ := f
  have hg := comp_realStep_mem_BL1 hf jf
  have hgc : Continuous (f ∘ realStep jf) := hg.2.continuous
  have hmap : ∀ μ : Measure (LInf T), ∫ v, (f ∘ realStep jf) v ∂(μ.map (coordVec φ))
      = ∫ z, f (realStep jf (coordVec φ z)) ∂μ := fun μ =>
    integral_map hcm.aemeasurable hgc.aestronglyMeasurable
  have h1 := abs_integral_sub_integral_proj_le (μ := L) hf φ jf
  have h1' := integral_min_two_le_lintegral_osc (μ := L) hjf
  have h2 := abs_integral_sub_le_dBL (μ := L.map (coordVec φ)) (ν := ν.map (coordVec φ)) hg
  rw [hmap, hmap] at h2
  have h3 := abs_integral_sub_integral_proj_le (μ := ν) hf φ jf
  simp only
  set a := ∫ z, f z ∂L
  set b := ∫ z, f z ∂ν
  set a' := ∫ z, f (realStep jf (coordVec φ z)) ∂L
  set b' := ∫ z, f (realStep jf (coordVec φ z)) ∂ν
  calc |a - b| ≤ |a - a'| + |a' - b'| + |b' - b| := by
        have := abs_sub_le a a' b; have := abs_sub_le a' b' b; linarith
    _ ≤ _ := by rw [abs_sub_comm b' b]; linarith

end Projection

/-! ### The approximation error vanishes for uniformly continuous limits -/

/-- **The limit term vanishes.** If `ν`-almost every path is uniformly `ρ`-continuous and
`φₙ` are finite nets with choices `jfₙ` of radii `rₙ → 0`, then
`∫ min(2, ‖z − Πₙ(π_{φₙ} z)‖) dν(z) → 0`, by dominated convergence with bound `2`. This is the
step in the proofs of Theorem 2.9.6 (pp. 271–272) and, through it, Theorem 3.7.3 of
van der Vaart and Wellner (2023) where the separable, uniformly continuous limit is approximated
by its finite-dimensional projections. -/
theorem tendsto_integral_min_norm_sub_proj (ν : Measure (LInf T)) [IsProbabilityMeasure ν]
    {ρ : T → T → ℝ}
    (hcont : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    {k : ℕ → ℕ} (φ : ∀ n, Fin (k n) → T) (jf : ∀ n, T → Fin (k n)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hjf : ∀ n t, ρ t (φ n (jf n t)) < r n) :
    Tendsto (fun n => ∫ z, min 2 ‖z - realStep (jf n) (coordVec (φ n) z)‖ ∂ν)
      atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _z, (0 : ℝ) ∂ν := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun n => (continuous_min_two_norm_sub_proj (φ n) (jf n)).aestronglyMeasurable)
    (integrable_const 2) (fun n => Eventually.of_forall fun z => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (norm_nonneg _))]
    exact min_le_left _ _
  · filter_upwards [hcont] with z hz
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hzδ⟩ := hz (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn => ?_⟩
    have hnorm : ‖z - realStep (jf n) (coordVec (φ n) z)‖ ≤ ε / 2 := by
      refine lp.norm_le_of_forall_le (half_pos hε).le fun t => ?_
      rw [FunLike.coe_sub, Pi.sub_apply, realStep_apply, Real.norm_eq_abs]
      exact hzδ _ _ ((hjf n t).trans (hN n hn))
    have hmn : 0 ≤ min 2 ‖z - realStep (jf n) (coordVec (φ n) z)‖ :=
      le_min zero_le_two (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hmn]
    exact ((min_le_right _ _).trans hnorm).trans_lt (half_lt_self hε)

/-- `tendsto_integral_min_norm_sub_proj` for nets of radius `1 / (n + 1)`. -/
theorem tendsto_integral_min_norm_sub_proj_one_div (ν : Measure (LInf T))
    [IsProbabilityMeasure ν] {ρ : T → T → ℝ}
    (hcont : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    {k : ℕ → ℕ} (φ : ∀ n, Fin (k n) → T) (jf : ∀ n, T → Fin (k n))
    (hjf : ∀ n t, ρ t (φ n (jf n t)) < 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => ∫ z, min 2 ‖z - realStep (jf n) (coordVec (φ n) z)‖ ∂ν)
      atTop (𝓝 0) :=
  tendsto_integral_min_norm_sub_proj ν hcont φ jf tendsto_one_div_add_atTop_nhds_zero_nat hjf

/-! ### Convergence from marginals and asymptotic equicontinuity -/

/-- **Bounded Lipschitz convergence from marginals and asymptotic equicontinuity**, the
assembly step in the proofs of Theorems 2.9.6–2.9.7 (pp. 271–273; the projection step is on
p. 272) and Theorem 3.7.3 (p. 497), whose proof refers back to them, of
van der Vaart and Wellner (2023), in the bounded Lipschitz distance of §1.12 (p. 72) and §1.13
(p. 76). Let `Lᵢ` (along a filter `l`) and `ν` be probability measures on `ℓ^∞(T)` and
`ρ : T → T → ℝ` an arbitrary function. Suppose that `D ⊆ T` contains a finite `δ`-net of `T`
for every `δ > 0`; that `ν`-almost every path is uniformly `ρ`-continuous; that the marginals of
`Lᵢ` at finitely many points of `D` converge to those of `ν` in `d_BL`; and that for every
`ε > 0` some `δ > 0` has `limsup ∫_* min(2, osc_δ) dLᵢ ≤ ε`. Then `d_BL(Lᵢ, ν) → 0`. The last
condition is asymptotic equicontinuity in lower-integral form (implied by the book's
outer-expectation condition `E*‖Gₙ‖_{F_δ} → 0`, since the lower integral is at most the outer
one). -/
theorem tendsto_dBL_of_marginals_of_osc {ι : Type*} {l : Filter ι} {L : ι → Measure (LInf T)}
    [∀ i, IsProbabilityMeasure (L i)] {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    {ρ : T → T → ℝ} {D : Set T}
    (hnet : ∀ δ > 0, ∃ m, ∃ φ : Fin m → T, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    (hcont : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ m (φ : Fin m → T), (∀ j, φ j ∈ D) →
      Tendsto (fun i => dBL ((L i).map (coordVec φ)) (ν.map (coordVec φ))) l (𝓝 0))
    (hosc : ∀ ε > 0, ∃ δ > 0,
      limsup (fun i => ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(L i)) l
        ≤ ENNReal.ofReal ε) :
    Tendsto (fun i => dBL (L i) ν) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i =>
    ha.trans_le (dBL_nonneg _ _), fun ε hε => ?_⟩
  set η := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hlim⟩ := hosc η hη0
  -- nets of radius `min δ (1 / (n + 1))` inside `D`
  have hr0 : ∀ n : ℕ, 0 < min δ (1 / ((n : ℝ) + 1)) := fun n => lt_min hδ (by positivity)
  choose k φ hφD hφnet using fun n : ℕ => hnet _ (hr0 n)
  choose jf hjf using hφnet
  have hr : Tendsto (fun n : ℕ => min δ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hr0 n).le) (fun n => min_le_right _ _)
  obtain ⟨N, hN⟩ := ((tendsto_integral_min_norm_sub_proj ν hcont φ jf hr hjf).eventually
    (gt_mem_nhds hη0)).exists
  have hjfN : ∀ t, ρ t (φ N (jf N t)) < δ := fun t => (hjf N t).trans_le (min_le_left _ _)
  have hA : ∀ᶠ i in l, (∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(L i)).toReal < 2 * η := by
    have hlt : limsup (fun i => ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(L i)) l
        < ENNReal.ofReal (2 * η) :=
      hlim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
    exact ENNReal.toReal_lt_of_lt_ofReal hi
  have hB := (hmarg (k N) (φ N) (hφD N)).eventually (gt_mem_nhds hη0)
  filter_upwards [hA, hB] with i hiA hiB
  have := dBL_le_osc_add_marginal (L i) ν (φ N) (jf N) hjfN
  linarith

end EmpiricalProcess
