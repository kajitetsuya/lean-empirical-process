/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.LInfty
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Limits of outer expectations from tightness and marginal convergence

Ingredients for the sufficiency part of Theorem 1.5.4 (van der Vaart and Wellner 2023, p. 34)
in `ℓ^∞(T)`:

* `exists_partition_osc_le`: a compact subset of `ℓ^∞(T)` has, for every `η > 0`, a finite
  partition of `T` (stated as a cover) on whose pieces every member oscillates by at most `η` (as
  in the proof of Theorem 1.5.7, p. 36);
* `exists_uniform_near_compact`: a continuous function is uniformly continuous near a compact
  set;
* `realStep`, `norm_sub_realStep_le`: the step map from the values at representative points, and
  the distance of a function to its step approximation;
* `outerExp_add_indicator_le`: `E*(a + c 1_A) ≤ E* a + c P*(A)`; `outerExp_const_mul`;
  `exists_tendsto_of_forall_eventually_near`;
* `stepComp` and `eventually_abs_outerExp_sub_integral_le`: the main estimate,
  `|E* f(Xα) − ∫ f ∘ step dL| ≤ 3ε` eventually.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

/-! ### Fine covers for compact sets -/

/-- **Fine covers** (proof of Theorem 1.5.7, p. 36): for a compact `K ⊆ ℓ^∞(T)` and `η > 0` there
is a finite cover of `T` such that every `z ∈ K` oscillates by at most `η` on every piece. -/
theorem exists_partition_osc_le {T : Type*} {K : Set (LInf T)} (hK : IsCompact K) {η : ℝ}
    (hη : 0 < η) :
    ∃ (k : ℕ) (P : Fin k → Set T), (∀ t, ∃ j, t ∈ P j) ∧
      ∀ z ∈ K, ∀ j, ∀ s ∈ P j, ∀ t ∈ P j, |z s - z t| ≤ η := by
  classical
  set η' := η / 3 with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨u, hu, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded η' hη'0
  set U := hu.toFinset
  -- the cell index of `t`
  let v : T → U → ℤ := fun t c => ⌊(c : LInf T) t / η'⌋
  set N : ℕ := ⌈(∑ c : U, ‖(c : LInf T)‖) / η'⌉₊
  let B : Finset (U → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ) - 1) N
  have hvB : ∀ t, v t ∈ B := by
    intro t
    refine Fintype.mem_piFinset.2 fun c => Finset.mem_Icc.2 ?_
    have hc : |(c : LInf T) t| ≤ ∑ c : U, ‖(c : LInf T)‖ :=
      (abs_apply_le_norm _ t).trans (Finset.single_le_sum (f := fun c : U => ‖(c : LInf T)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ c))
    have hN : (∑ c : U, ‖(c : LInf T)‖) / η' ≤ N := Nat.le_ceil _
    have h1 : -((∑ c : U, ‖(c : LInf T)‖) / η') ≤ (c : LInf T) t / η' := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [neg_abs_le ((c : LInf T) t)])
        hη'0.le
    have h2 : (c : LInf T) t / η' ≤ (∑ c : U, ‖(c : LInf T)‖) / η' :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans hc) hη'0.le
    constructor
    · have := Int.lt_floor_add_one ((c : LInf T) t / η')
      have h3 : ((-(N : ℤ) - 1 : ℤ) : ℝ) ≤ ⌊(c : LInf T) t / η'⌋ := by push_cast; linarith
      exact_mod_cast h3
    · have := Int.floor_le ((c : LInf T) t / η')
      have h3 : (⌊(c : LInf T) t / η'⌋ : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
  let e := B.equivFin
  refine ⟨B.card, fun j => {t | v t = (e.symm j : U → ℤ)}, fun t => ⟨e ⟨v t, hvB t⟩, ?_⟩, ?_⟩
  · simp
  · intro z hz j s hs t ht
    obtain ⟨c, hcu, hzc⟩ := mem_iUnion₂.1 (hcov hz)
    have hcU : c ∈ U := hu.mem_toFinset.2 hcu
    have hvst : v s ⟨c, hcU⟩ = v t ⟨c, hcU⟩ := by
      have h1 : v s = (e.symm j : U → ℤ) := hs
      have h2 : v t = (e.symm j : U → ℤ) := ht
      rw [h1, h2]
    have hcl : |c s - c t| < η' := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor hvst
      rw [← sub_div, abs_div, abs_of_pos hη'0, div_lt_one hη'0] at this
      exact this
    have hzs := abs_apply_sub_le z c s
    have hzt := abs_apply_sub_le z c t
    rw [← dist_eq_norm] at hzs hzt
    have hd : dist z c < η' := mem_ball.1 hzc
    calc |z s - z t| ≤ |z s - c s| + |c s - c t| + |c t - z t| := by
          have := abs_sub_le (z s) (c s) (z t)
          have := abs_sub_le (c s) (c t) (z t)
          linarith
      _ ≤ η' + η' + η' := by
          rw [abs_sub_comm (c t) (z t)]
          linarith
      _ = η := by rw [hη']; ring

/-! ### Uniform continuity near a compact set -/

/-- A continuous function is uniformly continuous near a compact set: there is `θ > 0` such that
any two points within `θ` of a common point of `K` have values within `ε`. -/
theorem exists_uniform_near_compact {D : Type*} [PseudoMetricSpace D] {f : D → ℝ}
    (hf : Continuous f) {K : Set D} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ z ∈ K, ∀ w w' : D, dist w z < θ → dist w' z < θ → |f w - f w'| < ε := by
  have hopen : ∀ y : D, IsOpen {w | |f w - f y| < ε / 2} := fun y =>
    isOpen_lt (continuous_abs.comp (hf.sub continuous_const)) continuous_const
  have hcov : K ⊆ ⋃ y : D, {w | |f w - f y| < ε / 2} := fun z _ =>
    mem_iUnion.2 ⟨z, by simp [half_pos hε]⟩
  obtain ⟨θ, hθ, hball⟩ := lebesgue_number_lemma_of_metric hK hopen hcov
  refine ⟨θ, hθ, fun z hz w w' hw hw' => ?_⟩
  obtain ⟨y, hy⟩ := hball z hz
  have h1 : |f w - f y| < ε / 2 := hy (mem_ball.2 hw)
  have h2 : |f w' - f y| < ε / 2 := hy (mem_ball.2 hw')
  calc |f w - f w'| ≤ |f w - f y| + |f w' - f y| := by
        have := abs_sub_le (f w) (f y) (f w'); rw [abs_sub_comm (f y) (f w')] at this; exact this
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### The step map -/

section Step

variable {T : Type*} {k : ℕ}

/-- The step map: the function equal to `v j` on the piece `jf t = j`. -/
noncomputable def realStep (jf : T → Fin k) (v : EuclideanSpace ℝ (Fin k)) : LInf T :=
  ⟨fun t => v (jf t), by
    refine memℓp_infty_iff.2 ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (jf t))⟩

theorem realStep_apply (jf : T → Fin k) (v : EuclideanSpace ℝ (Fin k)) (t : T) :
    realStep jf v t = v (jf t) := rfl

theorem norm_realStep_sub_le (jf : T → Fin k) (v w : EuclideanSpace ℝ (Fin k)) :
    ‖realStep jf v - realStep jf w‖ ≤ ‖v - w‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, realStep_apply, realStep_apply]
  have := PiLp.norm_apply_le (v - w) (jf t)
  simpa using this

end Step

section Step2

variable {T : Type*} {k : ℕ}

theorem continuous_realStep (jf : T → Fin k) : Continuous (realStep jf) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun v w => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_realStep_sub_le jf v w)

/-- The values at `k` points, as a vector in `ℝ^k`. -/
noncomputable def coordVec (c : Fin k → T) (z : LInf T) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => z (c j)

theorem continuous_coordVec (c : Fin k → T) : Continuous (coordVec c) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs]
    exact abs_apply_sub_le z w (c j))

/-- **Step approximation**: if every point `t` lies in its piece `P (jf t)`, so does the
representative of that piece, and `z` oscillates by at most `η` on every piece, then `z` is
within `η` of the step function of its values at the representatives. -/
theorem norm_sub_realStep_coordVec_le {P : Fin k → Set T} {jf : T → Fin k}
    (hjf : ∀ t, t ∈ P (jf t)) {c : Fin k → T} (hc : ∀ t, c (jf t) ∈ P (jf t)) {η : ℝ}
    (hη : 0 ≤ η)
    {z : LInf T} (hosc : ∀ j, ∀ s ∈ P j, ∀ t ∈ P j, |z s - z t| ≤ η) :
    ‖z - realStep jf (coordVec c z)‖ ≤ η := by
  refine lp.norm_le_of_forall_le hη fun t => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, realStep_apply, Real.norm_eq_abs]
  exact hosc (jf t) t (hjf t) (c (jf t)) (hc t)

end Step2

/-! ### Outer expectations with indicators -/

section OuterIndicator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem outerExp_indicator_const (A : Set Ω) {c : ℝ} (hc : 0 ≤ c) :
    outerExp μ (A.indicator fun _ => c) = c * (μ A).toReal := by
  have hb : IsBoundedMap (A.indicator fun _ : Ω => c) := ⟨c, fun ω => by
    by_cases h : ω ∈ A <;> simp [h, abs_of_nonneg hc, hc]⟩
  rw [outerExp_eq_toReal_outerLIntegral hb fun ω => by by_cases h : ω ∈ A <;> simp [h, hc]]
  have heq : (fun ω => ENNReal.ofReal (A.indicator (fun _ => c) ω)) =
      fun ω => (c.toNNReal : ℝ≥0∞) * A.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    funext ω; by_cases h : ω ∈ A <;> simp [h, ENNReal.ofReal]
  rw [heq, outerLIntegral_const_mul, ← measure_eq_outerLIntegral_indicator μ A, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Real.coe_toNNReal _ hc]

/-- `E*(a + c 1_A) ≤ E* a + c P*(A)` for bounded `a` and `c ≥ 0`. -/
theorem outerExp_add_indicator_le {a : Ω → ℝ} (ha : IsBoundedMap a) (A : Set Ω) {c : ℝ}
    (hc : 0 ≤ c) :
    outerExp μ (fun ω => a ω + A.indicator (fun _ => c) ω) ≤
      outerExp μ a + c * (μ A).toReal := by
  have hb : IsBoundedMap (A.indicator fun _ : Ω => c) := ⟨c, fun ω => by
    by_cases h : ω ∈ A <;> simp [h, abs_of_nonneg hc, hc]⟩
  exact (outerExp_add_le ha hb).trans_eq (by rw [outerExp_indicator_const A hc])

end OuterIndicator

/-! ### Two general facts -/

/-- A real-valued function along a nontrivial filter that is, for every `ε > 0`, eventually within
`ε` of some number, converges. -/
theorem exists_tendsto_of_forall_eventually_near {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ᶠ i in l, |u i - a| ≤ ε) :
    ∃ L : ℝ, Tendsto u l (𝓝 L) := by
  have hc : Cauchy (map u l) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨a, ha⟩ := h (ε / 3) (by positivity)
    refine ⟨{x | |x - a| ≤ ε / 3}, ha, fun x hx y hy => ?_⟩
    rw [Real.dist_eq]
    have := abs_sub_le x a y
    rw [abs_sub_comm a y] at this
    simp only [mem_ofPred_eq] at hx hy
    linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hc
  exact ⟨L, hL⟩

section OuterSmul

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Positive homogeneity of the outer expectation: `E*(c T) = c E* T` for `c > 0`. -/
theorem outerExp_const_mul {T : Ω → ℝ} (hT : IsBoundedMap T) {c : ℝ} (hc : 0 < c) :
    outerExp μ (fun ω => c * T ω) = c * outerExp μ T := by
  have hcT : IsBoundedMap fun ω => c * T ω := by
    obtain ⟨C, hC⟩ := hT
    refine ⟨c * C, fun ω => ?_⟩
    show |c * T ω| ≤ c * C
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hC ω) hc.le
  refine le_antisymm ?_ ?_
  · have : outerExp μ (fun ω => c * T ω) / c ≤ outerExp μ T := by
      refine le_outerExp hT fun U hU hUi hTU => ?_
      have h := outerExp_le_integral hcT (hU.const_mul c) (hUi.const_mul c)
        (fun ω => mul_le_mul_of_nonneg_left (hTU ω) hc.le)
      rw [integral_const_mul] at h
      rw [div_le_iff₀ hc]; linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  · refine le_outerExp hcT fun U hU hUi hTU => ?_
    have h := outerExp_le_integral hT (hU.const_mul c⁻¹) (hUi.const_mul c⁻¹)
      (fun ω => by
        have := hTU ω
        show T ω ≤ c⁻¹ * U ω
        rw [le_inv_mul_iff₀ hc]; exact this)
    rw [integral_const_mul] at h
    calc c * outerExp μ T ≤ c * (c⁻¹ * ∫ ω, U ω ∂μ) := mul_le_mul_of_nonneg_left h hc.le
      _ = ∫ ω, U ω ∂μ := by field_simp

end OuterSmul

/-! ### The approximation estimate -/

section Approx

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- The bounded continuous function `v ↦ f(step(v))` on `ℝ^k`. -/
noncomputable def stepComp {k : ℕ} (f : LInf T →ᵇ ℝ) (jf : T → Fin k) :
    EuclideanSpace ℝ (Fin k) →ᵇ ℝ :=
  f.compContinuous ⟨realStep jf, continuous_realStep jf⟩

theorem stepComp_apply {k : ℕ} (f : LInf T →ᵇ ℝ) (jf : T → Fin k)
    (v : EuclideanSpace ℝ (Fin k)) : stepComp f jf v = f (realStep jf v) := rfl

/-- **The approximation estimate** behind Theorem 1.5.4: if `Xα` lies within `δ` of a compact
`K` up to outer probability `ε / (4‖f‖ + 4)`, the members of `K` oscillate by at most `δ` on the
pieces of a finite cover, and `f` varies by less than `ε` within `8δ` of each point of `K`, then
eventually `|E* f(Xα) − ∫ f ∘ step dL| ≤ 3ε`, where `L` is the weak limit of the values at the
representatives. -/
theorem eventually_abs_outerExp_sub_integral_le (f : LInf T →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε)
    {K : Set (LInf T)} {δ : ℝ} (hδ : 0 < δ)
    (hK : limsup (fun i => μ i {ω | X i ω ∉ thickening δ K}) l <
      ENNReal.ofReal (ε / (4 * ‖f‖ + 4)))
    (hθ : ∀ z ∈ K, ∀ w w' : LInf T, dist w z < 8 * δ → dist w' z < 8 * δ → |f w - f w'| < ε)
    {k : ℕ} {P : Fin k → Set T} {jf : T → Fin k} (hjf : ∀ t, t ∈ P (jf t)) {c : Fin k → T}
    (hc : ∀ t, c (jf t) ∈ P (jf t)) (hosc : ∀ z ∈ K, ∀ j, ∀ s ∈ P j, ∀ t ∈ P j, |z s - z t| ≤ δ)
    {Lc : Measure (EuclideanSpace ℝ (Fin k))}
    (hL : WeakConv μ (fun i ω => coordVec c (X i ω)) l Lc) :
    ∀ᶠ i in l, |outerExp (μ i) (fun ω => f (X i ω)) - ∫ v, f (realStep jf v) ∂Lc| ≤ 3 * ε := by
  set M := ‖f‖ with hMdef
  have hM : 0 ≤ M := norm_nonneg _
  set ε' := ε / (4 * M + 4) with hε'def
  set g := stepComp f jf
  -- the pointwise estimate
  have hnear : ∀ w : LInf T, w ∈ thickening δ K → |f w - g (coordVec c w)| < ε := by
    intro w hw
    obtain ⟨z, hz, hwz⟩ := mem_thickening_iff.1 hw
    have hosc' : ∀ j, ∀ s ∈ P j, ∀ t ∈ P j, |w s - w t| ≤ 3 * δ := by
      intro j s hs t ht
      have h1 := abs_apply_sub_le w z s
      have h2 := abs_apply_sub_le w z t
      rw [← dist_eq_norm] at h1 h2
      have h3 := hosc z hz j s hs t ht
      calc |w s - w t| ≤ |w s - z s| + |z s - z t| + |z t - w t| := by
            have := abs_sub_le (w s) (z s) (w t)
            have := abs_sub_le (z s) (z t) (w t)
            linarith
        _ ≤ δ + δ + δ := by
            rw [abs_sub_comm (z t) (w t)]
            linarith
        _ = 3 * δ := by ring
    have hstep := norm_sub_realStep_coordVec_le hjf hc (by positivity) hosc'
    rw [stepComp_apply]
    refine hθ z hz w _ (hwz.trans (by linarith)) ?_
    calc dist (realStep jf (coordVec c w)) z
        ≤ dist (realStep jf (coordVec c w)) w + dist w z := dist_triangle _ _ _
      _ < 3 * δ + δ := by
          rw [dist_comm, dist_eq_norm]
          exact add_lt_add_of_le_of_lt hstep hwz
      _ ≤ 8 * δ := by linarith
  have hfb : ∀ x, |f x| ≤ M := fun x => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
  have hgb : ∀ v, |g v| ≤ M := fun v => hfb _
  -- the two pointwise inequalities
  have hpt : ∀ i ω, f (X i ω) ≤ g (coordVec c (X i ω)) + ε +
        {ω | X i ω ∉ thickening δ K}.indicator (fun _ => 2 * M) ω ∧
      g (coordVec c (X i ω)) ≤ f (X i ω) + ε +
        {ω | X i ω ∉ thickening δ K}.indicator (fun _ => 2 * M) ω := by
    intro i ω
    by_cases hω : X i ω ∈ thickening δ K
    · rw [indicator_of_notMem (show ω ∉ {ω | X i ω ∉ thickening δ K} from not_not.2 hω)]
      have := abs_lt.1 (hnear _ hω)
      constructor <;> linarith
    · rw [indicator_of_mem (show ω ∈ {ω | X i ω ∉ thickening δ K} from hω)]
      have h1 := abs_le.1 (hfb (X i ω))
      have h2 := abs_le.1 (hgb (coordVec c (X i ω)))
      constructor <;> linarith
  -- outer expectations
  have hbf : ∀ i, IsBoundedMap fun ω => f (X i ω) := fun i => isBoundedMap_comp f (X i)
  have hbg : ∀ i, IsBoundedMap fun ω => g (coordVec c (X i ω)) := fun i =>
    isBoundedMap_comp g fun ω => coordVec c (X i ω)
  have hE : ∀ i, |outerExp (μ i) (fun ω => f (X i ω)) -
      outerExp (μ i) (fun ω => g (coordVec c (X i ω)))| ≤
        ε + 2 * M * (μ i {ω | X i ω ∉ thickening δ K}).toReal := by
    intro i
    set A := {ω | X i ω ∉ thickening δ K}
    have h1 : outerExp (μ i) (fun ω => f (X i ω)) ≤
        outerExp (μ i) (fun ω => g (coordVec c (X i ω))) + ε + 2 * M * ((μ i) A).toReal := by
      calc outerExp (μ i) (fun ω => f (X i ω))
          ≤ outerExp (μ i) (fun ω => (g (coordVec c (X i ω)) + ε) +
              A.indicator (fun _ => 2 * M) ω) :=
            outerExp_mono (hbf i) (((hbg i).add_const ε).add ⟨2 * M, fun ω => by
              by_cases h : ω ∈ A <;> simp [h, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)] <;>
                positivity⟩)
              fun ω => (hpt i ω).1
        _ ≤ outerExp (μ i) (fun ω => g (coordVec c (X i ω)) + ε) + 2 * M * ((μ i) A).toReal :=
            outerExp_add_indicator_le ((hbg i).add_const ε) A (by positivity)
        _ = _ := by rw [outerExp_add_const (hbg i)]
    have h2 : outerExp (μ i) (fun ω => g (coordVec c (X i ω))) ≤
        outerExp (μ i) (fun ω => f (X i ω)) + ε + 2 * M * ((μ i) A).toReal := by
      calc outerExp (μ i) (fun ω => g (coordVec c (X i ω)))
          ≤ outerExp (μ i) (fun ω => (f (X i ω) + ε) + A.indicator (fun _ => 2 * M) ω) :=
            outerExp_mono (hbg i) (((hbf i).add_const ε).add ⟨2 * M, fun ω => by
              by_cases h : ω ∈ A <;> simp [h, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)] <;>
                positivity⟩)
              fun ω => (hpt i ω).2
        _ ≤ outerExp (μ i) (fun ω => f (X i ω) + ε) + 2 * M * ((μ i) A).toReal :=
            outerExp_add_indicator_le ((hbf i).add_const ε) A (by positivity)
        _ = _ := by rw [outerExp_add_const (hbf i)]
    rw [abs_le]; constructor <;> linarith
  -- eventually small
  have hev1 : ∀ᶠ i in l, μ i {ω | X i ω ∉ thickening δ K} < ENNReal.ofReal ε' :=
    eventually_lt_of_limsup_lt hK
  have hev2 : ∀ᶠ i in l, dist (outerExp (μ i) (fun ω => g (coordVec c (X i ω))))
      (∫ v, g v ∂Lc) < ε := Metric.tendsto_nhds.1 (hL g) ε hε
  filter_upwards [hev1, hev2] with i h1 h2
  have h1' : (μ i {ω | X i ω ∉ thickening δ K}).toReal ≤ ε' :=
    (ENNReal.toReal_lt_of_lt_ofReal h1).le
  have hε'M : 2 * M * ε' ≤ ε := by
    rw [hε'def, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq] at h2
  have h3 := hE i
  have : ∫ v, f (realStep jf v) ∂Lc = ∫ v, g v ∂Lc := rfl
  rw [this]
  calc |outerExp (μ i) (fun ω => f (X i ω)) - ∫ v, g v ∂Lc|
      ≤ |outerExp (μ i) (fun ω => f (X i ω)) -
          outerExp (μ i) (fun ω => g (coordVec c (X i ω)))| +
        |outerExp (μ i) (fun ω => g (coordVec c (X i ω))) - ∫ v, g v ∂Lc| := abs_sub_le _ _ _
    _ ≤ (ε + 2 * M * ε') + ε := by
        refine add_le_add (h3.trans ?_) h2.le
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1' (by positivity))
    _ ≤ 3 * ε := by linarith

end Approx

end EmpiricalProcess
