/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessGrid
import EmpiricalProcess.Statistics.KendallProcessCounterexampleMoments
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov

/-!
# Failure of uniform Kendall convergence for an ordinary regular conditional version

The explicit four-curve law has a continuous score density and a weakly continuous measurable
Markov conditional kernel on `[5/16,7/16]`. Its ordinary disintegration identity holds, while
pointwise properness fails at `3/8`. The actual empirical Kendall process has no uniform weak
limit. The argument uses the proper-version theorem only at off-critical singleton intervals.

This concerns Corollary 3.13.20 of van der Vaart and Wellner (2023), p. 581, with “regular
version” interpreted as the usual almost-everywhere disintegration identity. It preserves the
separate positive theorem under explicit local pointwise level-set support.
-/

namespace EmpiricalProcess.KendallAtomCrossing

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The actual empirical Kendall process on the canonical iid sample from `law`. -/
noncomputable def process (n : ℕ) (ω : ℕ → Fin 2 → ℝ) : LInf (Icc (5 / 16 : ℝ) (7 / 16)) :=
  kendallProcess law (fun x => law.real (Iic x))
    (empDistrib (fun i : Fin n => ω i)) (Icc (5 / 16 : ℝ) (7 / 16))
    (fun i : Fin n => ω i)

private theorem singleton_remainder (r : Icc (5 / 16 : ℝ) (7 / 16)) (hne : (r : ℝ) ≠ 3 / 8)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => canonLaw law {ω | ε < |process n ω r -
      empProc law (kendallInfluence law density kernel r) (fun i : Fin n => ω i)|})
        atTop (𝓝 0) := by
  have hr : (r : ℝ) ∈ Ioo (1 / 4 : ℝ) (23 / 48) :=
    ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
  have he (s : ℝ) (hs : s ∈ Icc (r : ℝ) r) : s = r := le_antisymm hs.2 hs.1
  have h := tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_proper law
    measurable_density density_nonneg (a := r) (b := r)
    (fun s hs => by rw [he s hs]; exact continuousAt_density hr)
    kernel law_map_eq_compProd
    (fun s hs => by rw [he s hs]; exact isWeaklyContinuousAt_kernel hr)
    (fun s hs => by rw [he s hs]; exact kernel_locally_proper hr hne) hε
  let K : ℕ → (ℕ → Fin 2 → ℝ) → ℝ → ℝ := fun n ω θ => Real.sqrt n *
    ((n : ℝ)⁻¹ * ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
      (empDistrib (fun k : Fin n => ω k) (ω i)) -
      ∫ x, (Iic θ).indicator (1 : ℝ → ℝ) (law.real (Iic x)) ∂law)
  have h' : Tendsto (fun n => canonLaw law {ω | ∃ θ ∈ Icc (r : ℝ) r,
      ε < |K n ω θ - empProc law (kendallInfluence law density kernel θ)
        (fun i : Fin n => ω i)|}) atTop (𝓝 0) := h
  have hset : ∀ n : ℕ, {ω | ∃ θ ∈ Icc (r : ℝ) r,
      ε < |K n ω θ - empProc law (kendallInfluence law density kernel θ)
        (fun i : Fin n => ω i)|} = {ω | ε < |process n ω r -
      empProc law (kendallInfluence law density kernel r) (fun i : Fin n => ω i)|} := by
    intro n
    ext ω
    constructor
    · rintro ⟨θ, hθ, hω⟩
      have hθ' := he θ hθ
      subst θ
      exact hω
    · intro hω
      exact ⟨r, ⟨le_rfl, le_rfl⟩, hω⟩
  simpa only [hset] using h'

/-- Every fixed off-critical paired increment has the scalar Gaussian limit supplied by
the iid CLT and the separately proved proper-version Kendall expansion. -/
theorem weakConv_process_increment (j : ℕ) :
    WeakConv (fun _ : ℕ => canonLaw law)
      (fun n ω => process n ω (plusParam j) - process n ω (minusParam j)) atTop
        (gaussianReal 0 Var[influenceDifference j; law].toNNReal) := by
  have hgm : Measurable (influenceDifference j) :=
    (measurable_kendallInfluence _ _ _ _).sub (measurable_kendallInfluence _ _ _ _)
  have hg2 : MemLp (influenceDifference j) 2 law :=
    (memLp_kendallInfluence _ _ _ _).sub (memLp_kendallInfluence _ _ _ _)
  have hfp := (memLp_kendallInfluence law density kernel (plusParam j)).integrable one_le_two
  have hfm := (memLp_kendallInfluence law density kernel (minusParam j)).integrable one_le_two
  refine (weakConv_empProc_gaussianReal law hgm hg2).of_distTendstoOuterProb fun ε hε => ?_
  have hp := singleton_remainder (plusParam j) (ne_of_gt (plusParam_mem j).1)
    (show 0 < ε / 2 by linarith)
  have hm := singleton_remainder (minusParam j) (ne_of_lt (minusParam_mem j).2)
    (show 0 < ε / 2 by linarith)
  have hs : Tendsto (fun n => canonLaw law {ω | ε / 2 < |process n ω (plusParam j) -
      empProc law (kendallInfluence law density kernel (plusParam j)) (fun i : Fin n => ω i)|} +
      canonLaw law {ω | ε / 2 < |process n ω (minusParam j) -
      empProc law (kendallInfluence law density kernel (minusParam j)) (fun i : Fin n => ω i)|})
        atTop (𝓝 0) := by simpa only [add_zero] using hp.add hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) hs
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hp' : ε / 2 < |process n ω (plusParam j) -
      empProc law (kendallInfluence law density kernel (plusParam j)) (fun i : Fin n => ω i)|
  · exact Or.inl hp'
  · right
    by_contra hm'
    have he : empProc law (influenceDifference j) (fun i : Fin n => ω i) -
        (process n ω (plusParam j) - process n ω (minusParam j)) =
        -((process n ω (plusParam j) - empProc law
          (kendallInfluence law density kernel (plusParam j)) (fun i : Fin n => ω i)) -
        (process n ω (minusParam j) - empProc law
          (kendallInfluence law density kernel (minusParam j)) (fun i : Fin n => ω i))) := by
      change empProc law (kendallInfluence law density kernel (plusParam j) -
        kendallInfluence law density kernel (minusParam j)) _ - _ = _
      rw [empProc_sub hfp hfm]
      ring
    change ε < dist (empProc law (influenceDifference j) (fun i : Fin n => ω i))
      (process n ω (plusParam j) - process n ω (minusParam j)) at hω
    rw [Real.dist_eq, he, abs_neg] at hω
    change ¬ ε / 2 < |process n ω (minusParam j) -
      empProc law (kendallInfluence law density kernel (minusParam j))
        (fun i : Fin n => ω i)| at hm'
    have ht := abs_sub (process n ω (plusParam j) - empProc law
      (kendallInfluence law density kernel (plusParam j)) (fun i : Fin n => ω i))
      (process n ω (minusParam j) - empProc law
      (kendallInfluence law density kernel (minusParam j)) (fun i : Fin n => ω i))
    linarith [not_lt.1 hp', not_lt.1 hm']

/-- The actual iid Kendall process for the explicit law has no Borel probability uniform
weak limit. The conditioning kernel satisfies ordinary weak continuity and disintegration,
but its selected critical value is nonproper. -/
theorem not_weakConv_process (ν : Measure (LInf (Icc (5 / 16 : ℝ) (7 / 16))))
    [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => canonLaw law) process atTop ν := by
  have hv : Tendsto (fun j => (Var[influenceDifference j; law].toNNReal : ℝ)) atTop
      (𝓝 (49 / 484)) := by
    simpa only [Real.coe_toNNReal _ (variance_nonneg _ _)] using
      tendsto_variance_influenceDifference
  exact not_weakConv_kendall_grid_of_gaussian_increment_limit law (canonLaw law)
    (Icc (5 / 16 : ℝ) (7 / 16)) (by norm_num) continuous_centering.continuousAt
    (fun i ω => ω i) plusParam minusParam tendsto_plusParam tendsto_minusParam
    (fun j => Var[influenceDifference j; law].toNNReal) (by norm_num) hv
    weakConv_process_increment ν

end EmpiricalProcess.KendallAtomCrossing
