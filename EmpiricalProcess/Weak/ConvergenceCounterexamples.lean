/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.OuterConvergence
import EmpiricalProcess.Weak.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Problems 1.10.3 (i) and 1.10.8 (ii): counterexamples on modes of convergence

van der Vaart and Wellner (2023), Problems 1.10.3 (i) and 1.10.8 (ii) (pp. 63–65). Problem
1.10.8 (i) is `DistTendstoOuterProb.piecewise` (`Weak.AlmostSureRepresentation`).

## Main declarations

* `switchOnSet`: for maps `X₀, Y : Ω → D` and a set `B ⊆ D`, the map equal to `Y` on
  `{X₀ ∈ B}` and to `X₀` elsewhere (the `Yₙ` of Problem 1.10.8).
* `weakConv_neg_gaussianReal_and_not_weakConv_switchOnSet`: **Problem 1.10.8 (ii)** (p. 65):
  with `X ∼ N(0, 1)`, `Xₙ = −X` and `B = [0, ∞)`, `Xₙ ⇝ N(0, 1)` but the switched maps
  `Yₙ = −|X|` do not.
* `finsetNet`, `finsetNet_tendstoOuterAS_and_not_tendstoOuterProb`: **Problem 1.10.3 (i)**
  (p. 63): on `[0, 1]` with Lebesgue measure, the net `X_α = 1_{[0,1] − α}` indexed by the
  finite subsets `α` of `ℝ` (directed by inclusion) consists of Borel measurable maps,
  converges to `0` at every point and outer almost surely, but not in outer probability (it
  converges to `1` in probability), and `E X_α = 1` for every `α`.

## Deviations

* **Book error (hint to Problem 1.10.8 (ii)).** The hint says that `Yₙ` is nonnegative with
  probability one. With `Xₙ = −X` and `B = [0, ∞)`, `Yₙ = −X` on `{X ≥ 0}` and `Yₙ = X` on
  `{X < 0}`, so `Yₙ = −|X| ≤ 0`: `Yₙ` is nonpositive. The conclusion is unaffected (here it is
  derived from `E f(Yₙ) = 0` for `f(x) = 0 ∨ (x ∧ 1)`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

/-! ### Problem 1.10.8 -/

section Switch

variable {Ω D : Type*}

/-- The map equal to `Y` on `{X₀ ∈ B}` and to `X₀` on `{X₀ ∉ B}` (Problem 1.10.8, p. 65). -/
noncomputable def switchOnSet (B : Set D) (X₀ Y : Ω → D) : Ω → D := fun ω => by
  classical exact if X₀ ω ∈ B then Y ω else X₀ ω

/-- The bounded continuous function `x ↦ 0 ∨ (x ∧ 1)`. -/
noncomputable def clampUnit : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => max 0 (min x 1), by fun_prop⟩ 1 fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 : 0 ≤ max 0 (min x 1) ∧ max 0 (min x 1) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have h2 : 0 ≤ max 0 (min y 1) ∧ max 0 (min y 1) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem clampUnit_apply (x : ℝ) : clampUnit x = max 0 (min x 1) := rfl

/-- **Problem 1.10.8 (ii)** (p. 65): weak convergence is not preserved by switching. On
`(ℝ, N(0, 1))` let `X = id`, `Xₙ = −X` and `B = [0, ∞)`. Then `Xₙ ⇝ N(0, 1)` (the law of `X`),
but `Yₙ = switchOnSet B X Xₙ = −|X|` does not converge weakly to `N(0, 1)`. (The book's hint
calls `Yₙ` nonnegative; it is nonpositive, see the module docstring.) -/
theorem weakConv_neg_gaussianReal_and_not_weakConv_switchOnSet :
    WeakConv (fun _ : ℕ => gaussianReal 0 1) (fun _ (x : ℝ) => -x) atTop (gaussianReal 0 1) ∧
      ¬ WeakConv (fun _ : ℕ => gaussianReal 0 1)
        (fun _ => switchOnSet (Ici 0) (id : ℝ → ℝ) fun x => -x) atTop (gaussianReal 0 1) := by
  constructor
  · intro f
    have : outerExp (gaussianReal 0 1) (fun x => f (-x)) = ∫ x, f x ∂(gaussianReal 0 1) := by
      rw [outerExp_eq_integral (isBoundedMap_comp f _) (by fun_prop)]
      have h := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at h
      conv_rhs => rw [← h]
      rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
    exact tendsto_const_nhds.congr fun _ => this.symm
  · set N := gaussianReal 0 1
    intro h
    have hY : ∀ x : ℝ, switchOnSet (Ici 0) (id : ℝ → ℝ) (fun x => -x) x = -|x| := by
      intro x
      simp only [switchOnSet, id, mem_Ici]
      split_ifs with hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg (not_le.1 hx), neg_neg]
    have hzero : ∀ x : ℝ, clampUnit (-|x|) = 0 := fun x => by
      rw [clampUnit_apply]
      exact max_eq_left (min_le_of_left_le (by linarith [abs_nonneg x]))
    have hlim := h clampUnit
    simp only [hY, hzero] at hlim
    have h0 : outerExp N (fun _ : ℝ => (0 : ℝ)) = 0 := by
      rw [outerExp_eq_integral ⟨0, fun _ => by simp⟩ measurable_const, integral_zero]
    have hlim' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (∫ x, clampUnit x ∂N)) :=
      hlim.congr fun _ => h0
    have heq := tendsto_nhds_unique tendsto_const_nhds hlim'
    -- but the integral is positive
    have hpos : 0 < ∫ x, clampUnit x ∂N := by
      have hint : Integrable (fun x => clampUnit x) N :=
        (integrable_const (‖clampUnit‖ : ℝ)).mono' clampUnit.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => clampUnit.norm_coe_le_norm x)
      rw [integral_pos_iff_support_of_nonneg (f := fun x => clampUnit x)
        (fun x => show (0 : ℝ) ≤ clampUnit x by rw [clampUnit_apply]; exact le_max_left _ _)
        hint]
      have hsupp : Ioi (0 : ℝ) ⊆ Function.support fun x => clampUnit x := by
        intro x hx
        rw [Function.mem_support, clampUnit_apply]
        exact (lt_max_of_lt_right (lt_min hx one_pos)).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsupp)
      rw [pos_iff_ne_zero]
      intro hN
      have := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero hN
      rw [Real.volume_Ioi] at this
      exact ENNReal.top_ne_zero this
    exact absurd heq.symm hpos.ne'

end Switch

/-! ### Problem 1.10.3 (i): a net of measurable maps -/

section FinsetNet

/-- The net `X_α = 1_{ℝ − α}`, indexed by the finite subsets `α` of `ℝ` (Problem 1.10.3 (i),
p. 63; on `[0, 1]` this is the book's `1_{[0,1] − α}`). -/
noncomputable def finsetNet (α : Finset ℝ) : ℝ → ℝ := (↑α : Set ℝ)ᶜ.indicator fun _ => 1

/-- **Problem 1.10.3 (i)** (p. 63): convergence almost surely of measurable maps does not imply
convergence in probability for nets. On `[0, 1]` with Lebesgue measure, the net `X_α` of
`finsetNet`, indexed by the finite subsets of `ℝ` directed by inclusion (the book: of `[0, 1]`),
* consists of Borel measurable maps;
* converges to `0` at every point, hence outer almost surely;
* does not converge to `0` in outer probability, but converges to `1` in outer probability;
* has `E X_α = 1` for every `α`, so the dominated convergence theorem fails for nets. -/
theorem finsetNet_tendstoOuterAS_and_not_tendstoOuterProb :
    (∀ α, Measurable (finsetNet α)) ∧
    (∀ ω, Tendsto (fun α => finsetNet α ω) atTop (𝓝 0)) ∧
    TendstoOuterAS (volume.restrict (Icc (0 : ℝ) 1)) finsetNet atTop (fun _ => 0) ∧
    ¬ TendstoOuterProb (volume.restrict (Icc (0 : ℝ) 1)) finsetNet atTop (fun _ => 0) ∧
    TendstoOuterProb (volume.restrict (Icc (0 : ℝ) 1)) finsetNet atTop (fun _ => 1) ∧
    ∀ α, ∫ ω, finsetNet α ω ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 := by
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hmeas : ∀ α : Finset ℝ, Measurable (finsetNet α) := fun α =>
    measurable_const.indicator α.finite_toSet.measurableSet.compl
  have hnull : ∀ α : Finset ℝ, μ (↑α : Set ℝ) = 0 := fun α =>
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
      (α.finite_toSet.measure_zero volume)) zero_le
  have hμ1 : μ univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp
  have hcompl : ∀ α : Finset ℝ, μ (↑α : Set ℝ)ᶜ = 1 := fun α => by
    rw [measure_compl α.finite_toSet.measurableSet (measure_ne_top _ _), hμ1, hnull, tsub_zero]
  have hpt : ∀ ω, Tendsto (fun α => finsetNet α ω) atTop (𝓝 0) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({ω} : Finset ℝ)] with α hα
    have : ω ∈ (↑α : Set ℝ) := Finset.mem_coe.2 (hα (Finset.mem_singleton_self ω))
    simp [finsetNet, this]
  have hset : ∀ (α : Finset ℝ) (ε : ℝ), 0 < ε → ε < 1 →
      {ω | ε < dist (finsetNet α ω) 0} = (↑α : Set ℝ)ᶜ := by
    intro α ε hε hε1
    ext ω
    by_cases hω : ω ∈ (↑α : Set ℝ)
    · simp [finsetNet, hω, hε.le]
    · simp [finsetNet, hω, hε1]
  refine ⟨hmeas, hpt, ?_, ?_, ?_, ?_⟩
  · refine TendstoAS.tendstoOuterAS_of_measurable (Eventually.of_forall hpt) fun α => ?_
    exact (hmeas α).edist measurable_const
  · intro h
    have := h (1 / 2) (by norm_num)
    simp only [hset _ (1 / 2) (by norm_num) (by norm_num), hcompl] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
  · intro ε hε
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun α => ?_)
    refine (measure_mono_null (fun ω hω => ?_) (hnull α)).symm
    simp only [mem_ofPred_eq] at hω
    by_contra hω'
    simp [finsetNet, hω'] at hω
    linarith
  · intro α
    rw [finsetNet, integral_indicator α.finite_toSet.measurableSet.compl, setIntegral_const,
      measureReal_def, hcompl]
    simp
end FinsetNet

end EmpiricalProcess
