/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.BoundedFunctions
import EmpiricalProcess.Weak.TightMarginal

/-!
# Spaces of bounded functions: Lemma 1.5.2

van der Vaart and Wellner (2023), Lemma 1.5.2 (p. 34).

## Main declarations

* `outerExp_sub_innerExp_comp_le`: for bounded real maps `U₁, …, U_k` and a bounded function
  `φ` on `ℝ^k` that varies by at most `ε` when every coordinate moves by at most `δ`,
  `E* φ(U) − E_* φ(U) ≤ 2ε + (4M/δ) Σ_j (E* U_j − E_* U_j)`. This is the quantitative core of
  the "if" half of Lemma 1.5.2 (the library's own estimate).
* `asymptoticallyMeasurable_of_coord`, `asymptoticallyMeasurable_iff_coord`: **Lemma 1.5.2**
  (p. 34). An asymptotically tight net `Xα : Ωα → ℓ^∞(T)` is asymptotically measurable if and
  only if every coordinate `Xα(t)` is asymptotically measurable.

## Deviations

* **Lemma 1.5.2.** The book derives the lemma from Lemma 1.3.13 applied to the algebra of
  functions `z ↦ g(z(t₁), …, z(t_k))`. Here the proof is direct. Given `f ∈ C_b(ℓ^∞(T))`, a
  compact `K` of asymptotic tightness and a finite cover of `T` on whose pieces the members of
  `K` oscillate little, `f(z)` is within `ε` of `φ(z(t₁), …, z(t_k))` for `z` near `K`, where `φ`
  is `f` composed with a step map and a truncation, hence uniformly continuous on `ℝ^k`. For such
  `φ`, the gap `E* φ(U) − E_* φ(U)` is controlled by the gaps of the coordinates
  (`outerExp_sub_innerExp_comp_le`), using measurable majorants and minorants of the
  coordinates. The coordinates `Xα(t)` are unbounded; the lemma is applied to their truncations
  at a level that bounds `K` and its neighbourhood.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

/-! ### Outer and inner expectations of a uniformly continuous combination -/

section Combination

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A measurable integrable minorant bounds the inner expectation from below. -/
theorem integral_le_innerExp {T V : Ω → ℝ} (hT : IsBoundedMap T) (hV : Measurable V)
    (hVi : Integrable V μ) (hVT : V ≤ T) : ∫ ω, V ω ∂μ ≤ innerExp μ T := by
  have h : outerExp μ (fun ω => -T ω) ≤ ∫ ω, -V ω ∂μ :=
    outerExp_le_integral (μ := μ) hT.neg hV.neg hVi.neg fun ω => neg_le_neg (hVT ω)
  rw [integral_neg] at h
  rw [innerExp]
  linarith

/-- Near-optimal measurable majorants: for bounded `T` and `η > 0` there is a measurable
integrable `W ≥ T` with `∫ W < E* T + η`. -/
theorem exists_majorant_integral_lt {T : Ω → ℝ} (hT : IsBoundedMap T) {η : ℝ} (hη : 0 < η) :
    ∃ W : Ω → ℝ, Measurable W ∧ Integrable W μ ∧ T ≤ W ∧ ∫ ω, W ω ∂μ < outerExp μ T + η := by
  obtain ⟨M, hM⟩ := hT.le
  obtain ⟨_, ⟨W, ⟨hW, hWi, hTW⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (majorants_nonempty (μ := μ) hM) (lt_add_of_pos_right (outerExp μ T) hη)
  exact ⟨W, hW, hWi, hTW, hlt⟩

/-- Near-optimal measurable minorants: for bounded `T` and `η > 0` there is a measurable
integrable `V ≤ T` with `E_* T − η < ∫ V`. -/
theorem exists_minorant_integral_gt {T : Ω → ℝ} (hT : IsBoundedMap T) {η : ℝ} (hη : 0 < η) :
    ∃ V : Ω → ℝ, Measurable V ∧ Integrable V μ ∧ V ≤ T ∧ innerExp μ T - η < ∫ ω, V ω ∂μ := by
  obtain ⟨W, hW, hWi, hTW, hlt⟩ := exists_majorant_integral_lt (μ := μ) hT.neg hη
  refine ⟨fun ω => -W ω, hW.neg, hWi.neg, fun ω => ?_, ?_⟩
  · have := hTW ω; simp only at this ⊢; linarith
  · rw [integral_neg, innerExp]; linarith

/-- **Uniformly continuous combinations of nearly measurable coordinates** (the library's own
estimate behind Lemma 1.5.2). Let `U₁, …, U_k` be bounded real maps and `φ` a continuous
function on `ℝ^k` with `|φ| ≤ M` such that `|φ(u) − φ(v)| ≤ ε` whenever `|u_j − v_j| ≤ δ` for
every `j`. Then `E* φ(U) − E_* φ(U) ≤ 2ε + (4M/δ) Σ_j (E* U_j − E_* U_j)`. -/
theorem outerExp_sub_innerExp_comp_le {k : ℕ} (U : Fin k → Ω → ℝ) (hU : ∀ j, IsBoundedMap (U j))
    {φ : (Fin k → ℝ) → ℝ} (hφc : Continuous φ) {M : ℝ} (hM : ∀ u, |φ u| ≤ M) {ε δ : ℝ}
    (hδ : 0 < δ) (hφ : ∀ u v : Fin k → ℝ, (∀ j, |u j - v j| ≤ δ) → |φ u - φ v| ≤ ε) :
    outerExp μ (fun ω => φ fun j => U j ω) - innerExp μ (fun ω => φ fun j => U j ω) ≤
      2 * ε + 4 * M / δ * ∑ j, (outerExp μ (U j) - innerExp μ (U j)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set c := 4 * M / δ with hc
  have hc0 : 0 ≤ c := by positivity
  have hb : IsBoundedMap fun ω => φ fun j => U j ω := ⟨M, fun ω => hM _⟩
  refine le_of_forall_pos_le_add fun η' hη' => ?_
  set η := η' / (2 * (c * k + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hW := fun j => exists_majorant_integral_lt (μ := μ) (hU j) hη
  have hV := fun j => exists_minorant_integral_gt (μ := μ) (hU j) hη
  choose W hWm hWi hUW hWlt using hW
  choose V hVm hVi hVU hVgt using hV
  -- the measurable error term
  set S : Ω → ℝ := fun ω => ∑ j, (W j ω - V j ω) with hS
  have hSm : Measurable S := Finset.measurable_sum _ fun j _ => (hWm j).sub (hVm j)
  have hSi : Integrable S μ := integrable_finsetSum _ fun j _ => (hWi j).sub (hVi j)
  have hS0 : ∀ ω j, 0 ≤ W j ω - V j ω := fun ω j => by
    have := hUW j ω; have := hVU j ω; linarith
  have hφV : Measurable fun ω => φ fun j => V j ω :=
    hφc.measurable.comp (measurable_pi_iff.2 hVm)
  have hφVi : Integrable (fun ω => φ fun j => V j ω) μ :=
    (integrable_const M).mono' hφV.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM _)
  -- the pointwise estimate
  have hpt : ∀ ω, |(φ fun j => U j ω) - φ fun j => V j ω| ≤ ε + 2 * M / δ * S ω := by
    intro ω
    have hSω : 0 ≤ S ω := Finset.sum_nonneg fun j _ => hS0 ω j
    by_cases hsmall : ∀ j, W j ω - V j ω ≤ δ
    · have h1 := hφ (fun j => U j ω) (fun j => V j ω) fun j => by
        have := hUW j ω; have := hVU j ω; have := hsmall j
        rw [abs_le]; constructor <;> linarith
      have : 0 ≤ 2 * M / δ * S ω := by positivity
      linarith
    · push Not at hsmall
      obtain ⟨j, hj⟩ := hsmall
      have hSj : W j ω - V j ω ≤ S ω :=
        Finset.single_le_sum (f := fun j => W j ω - V j ω) (fun j _ => hS0 ω j)
          (Finset.mem_univ j)
      have h1 : 2 * M ≤ 2 * M / δ * S ω := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left (hj.le.trans hSj) (by positivity)
      have h2 : |(φ fun j => U j ω) - φ fun j => V j ω| ≤ 2 * M := by
        have := hM (fun j => U j ω); have := hM (fun j => V j ω)
        rw [abs_le] at *; constructor <;> linarith
      have : 0 ≤ ε := (abs_nonneg _).trans (hφ (fun _ => 0) (fun _ => 0) fun _ => by
        simpa using hδ.le)
      linarith
  have i1 : Integrable (fun ω => (φ fun j => V j ω) + ε) μ := hφVi.add (integrable_const ε)
  have i2 : Integrable (fun ω => (φ fun j => V j ω) - ε) μ := hφVi.sub (integrable_const ε)
  have i3 : Integrable (fun ω => 2 * M / δ * S ω) μ := hSi.const_mul _
  have hup : outerExp μ (fun ω => φ fun j => U j ω) ≤
      ∫ ω, (φ fun j => V j ω) + ε + 2 * M / δ * S ω ∂μ :=
    outerExp_le_integral hb ((hφV.add_const ε).add (hSm.const_mul _))
      (i1.add i3) fun ω => by
        have := (abs_le.1 (hpt ω)).2; simp only; linarith
  have hlo : ∫ ω, (φ fun j => V j ω) - ε - 2 * M / δ * S ω ∂μ ≤
      innerExp μ (fun ω => φ fun j => U j ω) :=
    integral_le_innerExp hb ((hφV.sub_const ε).sub (hSm.const_mul _))
      (i2.sub i3) fun ω => by
        have := (abs_le.1 (hpt ω)).1; simp only; linarith
  have hint1 : ∫ ω, (φ fun j => V j ω) + ε + 2 * M / δ * S ω ∂μ =
      (∫ ω, φ fun j => V j ω ∂μ) + ε + 2 * M / δ * ∫ ω, S ω ∂μ := by
    rw [integral_add i1 i3, integral_add hφVi (integrable_const ε), integral_const_mul]
    simp
  have hint2 : ∫ ω, (φ fun j => V j ω) - ε - 2 * M / δ * S ω ∂μ =
      (∫ ω, φ fun j => V j ω ∂μ) - ε - 2 * M / δ * ∫ ω, S ω ∂μ := by
    rw [integral_sub i2 i3, integral_sub hφVi (integrable_const ε), integral_const_mul]
    simp
  have hSint : ∫ ω, S ω ∂μ ≤ ∑ j, (outerExp μ (U j) - innerExp μ (U j) + 2 * η) := by
    show ∫ ω, ∑ j, (W j ω - V j ω) ∂μ ≤ _
    rw [integral_finsetSum (f := fun j ω => W j ω - V j ω) Finset.univ
      fun j _ => (hWi j).sub (hVi j)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_sub (hWi j) (hVi j)]
    have := hWlt j; have := hVgt j
    linarith
  have hsum : ∑ j, (outerExp μ (U j) - innerExp μ (U j) + 2 * η) =
      ∑ j, (outerExp μ (U j) - innerExp μ (U j)) + 2 * η * k := by
    rw [Finset.sum_add_distrib]; simp [mul_comm]
  have hcη : c * (2 * η * k) ≤ η' := by
    rw [hηdef]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : c * (2 * (η' / (2 * (c * k + 1))) * k) = η' * (c * k / (c * k + 1)) := by
      field_simp
    rw [this]
    have : c * k / (c * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hc2 : 2 * M / δ * 2 = c := by rw [hc]; ring
  calc outerExp μ (fun ω => φ fun j => U j ω) - innerExp μ (fun ω => φ fun j => U j ω)
      ≤ 2 * ε + c * ∫ ω, S ω ∂μ := by
        rw [hint1] at hup; rw [hint2] at hlo
        have : c * ∫ ω, S ω ∂μ = 2 * (2 * M / δ * ∫ ω, S ω ∂μ) := by rw [hc]; ring
        linarith
    _ ≤ 2 * ε + c * (∑ j, (outerExp μ (U j) - innerExp μ (U j)) + 2 * η * k) := by
        rw [← hsum]; gcongr
    _ ≤ 2 * ε + c * ∑ j, (outerExp μ (U j) - innerExp μ (U j)) + η' := by nlinarith

end Combination

/-! ### Truncation -/

section Truncation

/-- Truncation of a real number to `[-R, R]`. -/
noncomputable def truncSym (R x : ℝ) : ℝ := max (-R) (min x R)

theorem truncSym_eq {R x : ℝ} (hx : |x| ≤ R) : truncSym R x = x := by
  rw [abs_le] at hx
  rw [truncSym, min_eq_left hx.2, max_eq_right hx.1]

theorem abs_truncSym_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |truncSym R x| ≤ R := by
  rw [abs_le, truncSym]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem mem_Icc_truncSym {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : truncSym R x ∈ Icc (-R) R :=
  abs_le.1 (abs_truncSym_le hR x)

theorem abs_truncSym_sub_le (R x y : ℝ) : |truncSym R x - truncSym R y| ≤ |x - y| := by
  rw [truncSym, truncSym]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))

theorem continuous_truncSym (R : ℝ) : Continuous (truncSym R) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Truncation to `[-R, R]` as a bounded continuous function. -/
noncomputable def truncSymBCF {R : ℝ} (hR : 0 ≤ R) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (truncSym R) (continuous_truncSym R) R
    fun x => by rw [Real.norm_eq_abs]; exact abs_truncSym_le hR x

theorem truncSymBCF_apply {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : truncSymBCF hR x = truncSym R x := rfl

end Truncation

/-! ### Lemma 1.5.2 -/

section Lemma152

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- **Lemma 1.5.2**, "if" direction (p. 34): an asymptotically tight net
`Xα : Ωα → ℓ^∞(T)` whose coordinates `Xα(t)` are asymptotically measurable (in `ℝ`) is
asymptotically measurable. The book derives this from Lemma 1.3.13; the proof here is direct
(see the module docstring). -/
theorem asymptoticallyMeasurable_of_coord (htight : AsymptoticallyTight μ X l)
    (hX : ∀ t, AsymptoticallyMeasurable μ (fun i ω => X i ω t) l) :
    AsymptoticallyMeasurable μ X l := by
  classical
  intro f
  rcases isEmpty_or_nonempty T with hT | hT
  · have hs : ∀ z w : LInf T, z = w := fun z w => lp.ext (funext fun t => isEmptyElim t)
    have h0 : ∀ i, outerExp (μ i) (fun ω => f (X i ω)) -
        innerExp (μ i) (fun ω => f (X i ω)) = 0 := by
      intro i
      have : (fun ω => f (X i ω)) = fun _ => f 0 := funext fun ω => by rw [hs (X i ω) 0]
      rw [this, innerExp, outerExp_const, outerExp_const]
      ring
    simp only [h0]
    exact tendsto_const_nhds
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set ε0 := ε / 7 with hε0
  have hε0p : 0 < ε0 := by positivity
  set M := ‖f‖ with hMdef
  have hM : 0 ≤ M := norm_nonneg _
  have hfb : ∀ x, |f x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
  set ε' := ε0 / (4 * M + 4) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨K, hK, hKlim⟩ := htight (ε' / 2) (half_pos hε')
  obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact f.continuous hK hε0p
  set δ := θ / 8 with hδdef
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k, P, hcov, hosc⟩ := exists_partition_osc_le hK hδ0
  let jf : T → Fin k := fun t => (hcov t).choose
  have hjf : ∀ t, t ∈ P (jf t) := fun t => (hcov t).choose_spec
  let c : Fin k → T := fun j => if h : (P j).Nonempty then h.some else Classical.arbitrary T
  have hc : ∀ t, c (jf t) ∈ P (jf t) := fun t => by
    have h : (P (jf t)).Nonempty := ⟨t, hjf t⟩
    simp only [c]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.some_mem
  obtain ⟨R0, hR0⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  set R := max R0 0 + δ with hRdef
  have hR : 0 ≤ R := by positivity
  -- the pointwise approximation near `K`
  have hnear : ∀ w ∈ thickening δ K,
      |f w - f (realStep jf (coordVec c w))| < ε0 ∧ ∀ j, |w (c j)| ≤ R := by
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
    refine ⟨hθ z hz w _ (hwz.trans (by linarith)) ?_, fun j => ?_⟩
    · calc dist (realStep jf (coordVec c w)) z
          ≤ dist (realStep jf (coordVec c w)) w + dist w z := dist_triangle _ _ _
        _ < 3 * δ + δ := by
            rw [dist_comm, dist_eq_norm]
            exact add_lt_add_of_le_of_lt hstep hwz
        _ ≤ θ := by linarith
    · have h1 := abs_apply_le_norm w (c j)
      have h2 : ‖w‖ ≤ ‖z‖ + δ := by
        have := norm_le_norm_add_norm_sub' w z
        rw [← dist_eq_norm] at this
        linarith
      have h3 := hR0 z hz
      have : R0 ≤ max R0 0 := le_max_left _ _
      linarith
  -- the function `φ` on `ℝ^k`
  let F : (Fin k → ℝ) → ℝ := fun u => f (realStep jf (WithLp.toLp 2 u))
  have hFc : Continuous F :=
    f.continuous.comp ((continuous_realStep jf).comp (PiLp.continuous_toLp 2 _))
  let cl : (Fin k → ℝ) → (Fin k → ℝ) := fun u j => truncSym R (u j)
  let φ : (Fin k → ℝ) → ℝ := fun u => F (cl u)
  have hφc : Continuous φ :=
    hFc.comp (continuous_pi fun j => (continuous_truncSym R).comp (continuous_apply j))
  have hφb : ∀ u, |φ u| ≤ M := fun u => hfb _
  set B : Set (Fin k → ℝ) := Set.pi univ fun _ => Icc (-R) R with hBdef
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨δ', hδ', hδ'F⟩ :=
    Metric.uniformContinuousOn_iff.1 (hB.uniformContinuousOn_of_continuous hFc.continuousOn)
      ε0 hε0p
  have hclB : ∀ u, cl u ∈ B := fun u j _ => mem_Icc_truncSym hR (u j)
  have hφ : ∀ u v : Fin k → ℝ, (∀ j, |u j - v j| ≤ δ' / 2) → |φ u - φ v| ≤ ε0 := by
    intro u v huv
    have hd : dist (cl u) (cl v) < δ' := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun j => ?_) (half_lt_self hδ')
      rw [Real.dist_eq]
      exact (abs_truncSym_sub_le R _ _).trans (huv j)
    have := hδ'F _ (hclB u) _ (hclB v) hd
    rw [Real.dist_eq] at this
    exact this.le
  -- the truncated coordinates
  let U : ∀ i, Fin k → Ω i → ℝ := fun i j ω => truncSym R (X i ω (c j))
  have hUb : ∀ i j, IsBoundedMap (U i j) := fun i j => ⟨R, fun ω => abs_truncSym_le hR _⟩
  have hgap : ∀ i, outerExp (μ i) (fun ω => φ fun j => U i j ω) -
      innerExp (μ i) (fun ω => φ fun j => U i j ω) ≤
        2 * ε0 + 4 * M / (δ' / 2) * ∑ j, (outerExp (μ i) (U i j) - innerExp (μ i) (U i j)) :=
    fun i => outerExp_sub_innerExp_comp_le (U i) (hUb i) hφc hφb (by positivity) hφ
  -- comparison of `f(Xα)` with `φ(Uα)`
  set A : ∀ i, Set (Ω i) := fun i => {ω | X i ω ∉ thickening δ K} with hAdef
  have hcmp : ∀ i ω, |f (X i ω) - φ (fun j => U i j ω)| ≤
      ε0 + (A i).indicator (fun _ => 2 * M) ω := by
    intro i ω
    by_cases hω : X i ω ∈ thickening δ K
    · rw [indicator_of_notMem (show ω ∉ A i from not_not.2 hω), add_zero]
      obtain ⟨h1, h2⟩ := hnear _ hω
      have hcl : cl (fun j => U i j ω) = fun j => X i ω (c j) := funext fun j => by
        simp only [cl, U]
        rw [truncSym_eq (h2 j), truncSym_eq (h2 j)]
      have : φ (fun j => U i j ω) = f (realStep jf (coordVec c (X i ω))) := by
        simp only [φ, F]
        rw [hcl]
        rfl
      rw [this]
      exact h1.le
    · rw [indicator_of_mem (show ω ∈ A i from hω)]
      have h1 := hfb (X i ω)
      have h2 := hφb (fun j => U i j ω)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  have hbf : ∀ i, IsBoundedMap fun ω => f (X i ω) := fun i => isBoundedMap_comp f (X i)
  have hbφ : ∀ i, IsBoundedMap fun ω => φ fun j => U i j ω := fun i => ⟨M, fun ω => hφb _⟩
  have hbI : ∀ i, IsBoundedMap ((A i).indicator fun _ : Ω i => 2 * M) := fun i =>
    ⟨2 * M, fun ω => by
      by_cases h : ω ∈ A i <;> simp [h, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)]
      positivity⟩
  have hfgap : ∀ i, outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) (fun ω => f (X i ω)) ≤
      (outerExp (μ i) (fun ω => φ fun j => U i j ω) -
        innerExp (μ i) (fun ω => φ fun j => U i j ω)) + 2 * ε0 +
        4 * M * (μ i (A i)).toReal := by
    intro i
    have h1 : outerExp (μ i) (fun ω => f (X i ω)) ≤
        outerExp (μ i) (fun ω => φ fun j => U i j ω) + ε0 + 2 * M * (μ i (A i)).toReal := by
      calc outerExp (μ i) (fun ω => f (X i ω))
          ≤ outerExp (μ i) (fun ω => ((φ fun j => U i j ω) + ε0) +
              (A i).indicator (fun _ => 2 * M) ω) :=
            outerExp_mono (hbf i) (((hbφ i).add_const ε0).add (hbI i)) fun ω => by
              have := (abs_le.1 (hcmp i ω)).2; simp only; linarith
        _ ≤ outerExp (μ i) (fun ω => (φ fun j => U i j ω) + ε0) +
              2 * M * (μ i (A i)).toReal :=
            outerExp_add_indicator_le ((hbφ i).add_const ε0) (A i) (by positivity)
        _ = _ := by rw [outerExp_add_const (hbφ i)]
    have h2 : outerExp (μ i) (fun ω => -f (X i ω)) ≤
        outerExp (μ i) (fun ω => -φ fun j => U i j ω) + ε0 + 2 * M * (μ i (A i)).toReal := by
      calc outerExp (μ i) (fun ω => -f (X i ω))
          ≤ outerExp (μ i) (fun ω => (-(φ fun j => U i j ω) + ε0) +
              (A i).indicator (fun _ => 2 * M) ω) :=
            outerExp_mono (hbf i).neg (((hbφ i).neg.add_const ε0).add (hbI i)) fun ω => by
              have := (abs_le.1 (hcmp i ω)).1; simp only; linarith
        _ ≤ outerExp (μ i) (fun ω => -(φ fun j => U i j ω) + ε0) +
              2 * M * (μ i (A i)).toReal :=
            outerExp_add_indicator_le ((hbφ i).neg.add_const ε0) (A i) (by positivity)
        _ = _ := by rw [outerExp_add_const (hbφ i).neg]
    rw [innerExp, innerExp]
    linarith
  -- eventual smallness
  have hev1 : ∀ᶠ i in l, μ i (A i) < ENNReal.ofReal ε' :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt (hKlim δ hδ0)
      ((ENNReal.ofReal_lt_ofReal_iff hε').2 (half_lt_self hε')))
  set c' := 4 * M / (δ' / 2) with hc'
  have hc'0 : 0 ≤ c' := by positivity
  have hcoord : Tendsto (fun i => ∑ j, (outerExp (μ i) (U i j) - innerExp (μ i) (U i j))) l
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ =>
      hX (c j) (truncSymBCF hR)
    simpa [truncSymBCF_apply] using this
  have hev2 : ∀ᶠ i in l, ∑ j, (outerExp (μ i) (U i j) - innerExp (μ i) (U i j)) <
      ε0 / (c' + 1) := (tendsto_order.1 hcoord).2 _ (by positivity)
  filter_upwards [hev1, hev2] with i h1 h2
  have h1' : (μ i (A i)).toReal ≤ ε' := (ENNReal.toReal_lt_of_lt_ofReal h1).le
  have hMε : 4 * M * (μ i (A i)).toReal ≤ ε0 := by
    calc 4 * M * (μ i (A i)).toReal ≤ 4 * M * ε' := by gcongr
      _ ≤ ε0 := by
          rw [hε'def, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hcs : c' * ∑ j, (outerExp (μ i) (U i j) - innerExp (μ i) (U i j)) ≤ ε0 := by
    calc c' * ∑ j, (outerExp (μ i) (U i j) - innerExp (μ i) (U i j))
        ≤ c' * (ε0 / (c' + 1)) := by gcongr
      _ ≤ ε0 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hnn : 0 ≤ outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) (fun ω => f (X i ω)) :=
    sub_nonneg.2 (innerExp_le_outerExp (hbf i))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have := hfgap i
  have := hgap i
  linarith

/-- **Lemma 1.5.2** (p. 34): an asymptotically tight net `Xα : Ωα → ℓ^∞(T)` is asymptotically
measurable if and only if every coordinate `Xα(t)` is asymptotically measurable. -/
theorem asymptoticallyMeasurable_iff_coord (htight : AsymptoticallyTight μ X l) :
    AsymptoticallyMeasurable μ X l ↔
      ∀ t, AsymptoticallyMeasurable μ (fun i ω => X i ω t) l :=
  ⟨fun h t => AsymptoticallyMeasurable.comp_continuous (g := fun z : LInf T => z t) h
      (continuous_apply_linf t),
    asymptoticallyMeasurable_of_coord htight⟩

end Lemma152

end EmpiricalProcess
