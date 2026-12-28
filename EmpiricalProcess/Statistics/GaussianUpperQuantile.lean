/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianNormStrictMono
import EmpiricalProcess.Statistics.CriticalValues

/-!
# Strict crossing at the upper quantile of the norm of a Gaussian law

van der Vaart and Wellner (2023), §3.8 (p. 509) and §3.9 (p. 516). The convergence of the
permutation and bootstrap critical values `c̃_{m,n} → c_H`, `ĉ_{m,n} → c_H` (pp. 509, 511) and
`ĉₙ → c` (p. 516) rests on the remark (p. 509) that "the distribution of the norm `‖𝔾_H‖` of a
tight Brownian bridge is known to be absolutely continuous with a positive density", for which
the book refers to Beran and Millar (1986), Proposition 2, "or Corollary A.2.10 for a weaker
result". The library's critical-value theorems use instead the condition
`IsStrictUpperQuantile L α c` on the limit law `L` of the norm. This file derives that condition
from Corollary A.2.10 (p. 610) for every tight law on `ℓ^∞(T)` with centered normal marginals, so
that the condition is a theorem rather than a hypothesis in the book's setting.

## Main results

* `continuous_cdf_of_forall_measure_singleton_eq_zero`: the distribution function of an atomless
  probability law on `ℝ` is continuous.
* `isStrictUpperQuantile_upperQuantile_of_strictMonoOn`: if a law `L` on `ℝ` has no atoms, no
  mass on `(−∞, 0]` and a distribution function strictly increasing on `[0, ∞)`, then for every
  `α ∈ (0, 1)` it crosses `α` strictly at its upper `α`-quantile, which is positive.
* `isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`: **for a tight law `ν` on `ℓ^∞(T)`
  with centered multivariate normal marginals (for instance a tight Brownian bridge) and
  `α ∈ (0, 1)`, the law of `‖·‖` under `ν` crosses `α` strictly at its upper `α`-quantile
  `c = inf {t : ν(‖z‖ > t) ≤ α}`.** For `ν ≠ δ₀` also `c > 0` and `ν(‖z‖ = c) = 0`
  (`upperQuantile_map_norm_pos_of_isTight`, `measure_singleton_map_norm_eq_zero_of_isTight`),
  so the exact asymptotic level of the tests is `α`.
* `isStrictUpperQuantile_upperQuantile_map_norm_linfUnit`: non-vacuity, the law of `Z · 1` on
  `ℓ^∞(Unit)` with `Z ∼ N(0, 1)`.

## Relation to the book

The book's positive density (Beran and Millar (1986)) is not formalized; it is not needed.
Corollary A.2.10 (continuity of the distribution function of `‖X‖` and its strict increase on
`ℝ₊`, for a non-degenerate centered Gaussian `X`) is the book's own "weaker result", and it
suffices for the strict crossing at every level `α ∈ (0, 1)`. For the degenerate law `ν = δ₀`
the crossing still holds, at `c = 0`, but the exact level fails (the atom at `0`); the book's
setting excludes it implicitly. No density, separability of `T` or measurability of the norm
beyond Borel measurability on `ℓ^∞(T)` is used.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

section RealLaw

variable {L : Measure ℝ} [IsProbabilityMeasure L]

/-- The upper tail through the distribution function: `L(t, ∞) = 1 − F(t)`. -/
theorem measure_Ioi_eq_ofReal_one_sub_cdf (t : ℝ) :
    L (Ioi t) = ENNReal.ofReal (1 - cdf L t) := by
  rw [cdf_eq_real, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
    ofReal_measureReal (measure_ne_top _ _)]

/-- **The distribution function of an atomless law is continuous**: if `L{c} = 0` for every
`c`, then `t ↦ L(−∞, t]` is continuous on `ℝ`. -/
theorem continuous_cdf_of_forall_measure_singleton_eq_zero (h : ∀ c : ℝ, L {c} = 0) :
    Continuous (cdf L) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [(cdf L).mono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h1 := (cdf L).measure_singleton x
  rw [measure_cdf, h x] at h1
  have h2 := (cdf L).mono.leftLim_le (le_refl x)
  have h3 : cdf L x - Function.leftLim (cdf L) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
  linarith

/-- **Strict crossing at the upper quantile** for a law on `ℝ` with no atoms, no mass on
`(−∞, 0]` and a distribution function strictly increasing on `[0, ∞)`: for every
`α ∈ (0, 1)`, `L` crosses `α` strictly at `upperQuantile L α`, and this quantile is positive.
The proof picks `c > 0` with `L(−∞, c] = 1 − α` by the intermediate value theorem; strict
monotonicity gives the two strict inequalities, and `IsStrictUpperQuantile.upperQuantile_eq`
identifies `c`. -/
theorem isStrictUpperQuantile_upperQuantile_of_strictMonoOn (hatom : ∀ c : ℝ, L {c} = 0)
    (h0 : L (Iic 0) = 0) (hmono : StrictMonoOn (cdf L) (Ici 0)) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    IsStrictUpperQuantile L α (upperQuantile L α) ∧ 0 < upperQuantile L α := by
  have hcont := continuous_cdf_of_forall_measure_singleton_eq_zero hatom
  have hF0 : cdf L 0 = 0 := by rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
  obtain ⟨T, hT⟩ : ∃ T, 1 - α < cdf L T :=
    ((tendsto_cdf_atTop L).eventually (lt_mem_nhds (by linarith))).exists
  have hT0 : 0 ≤ T := by
    by_contra h
    push Not at h
    have := (cdf L).mono h.le
    linarith
  obtain ⟨c, hc, hFc⟩ : ∃ c ∈ Icc 0 T, cdf L c = 1 - α :=
    intermediate_value_Icc hT0 hcont.continuousOn ⟨by linarith, hT.le⟩
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hcross : IsStrictUpperQuantile L α c := by
    intro ε hε
    rw [measure_Ioi_eq_ofReal_one_sub_cdf, measure_Ioi_eq_ofReal_one_sub_cdf]
    constructor
    · have : cdf L c < cdf L (c + ε) :=
        hmono (mem_Ici.2 hc.1) (mem_Ici.2 (by linarith)) (by linarith)
      exact (ENNReal.ofReal_lt_ofReal_iff hα0).2 (by linarith)
    · have : cdf L (c - ε) < cdf L c := by
        rcases le_or_gt 0 (c - ε) with h | h
        · exact hmono (mem_Ici.2 h) (mem_Ici.2 hc.1) (by linarith)
        · calc cdf L (c - ε) ≤ cdf L 0 := (cdf L).mono h.le
            _ < cdf L c := by rw [hF0, hFc]; linarith
      exact (ENNReal.ofReal_lt_ofReal_iff' ).2 ⟨by linarith, by linarith⟩
  rw [hcross.upperQuantile_eq]
  exact ⟨hcross, hc0⟩

end RealLaw

section LInf

variable {T : Type*}

/-- The law of the norm of a probability law on `ℓ^∞(T)` is a probability law. -/
theorem isProbabilityMeasure_map_norm (ν : Measure (LInf T)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (‖·‖)) :=
  (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2 inferInstance

/-- The distribution function of `‖·‖` under `ν`. -/
theorem cdf_map_norm (ν : Measure (LInf T)) [IsProbabilityMeasure ν] (t : ℝ) :
    cdf (ν.map (‖·‖)) t = ν.real {z | ‖z‖ ≤ t} := by
  have := isProbabilityMeasure_map_norm ν
  rw [cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply continuous_norm.measurable measurableSet_Iic]
  rfl

/-- **Strict crossing at the upper quantile of the norm of a tight Gaussian law** (the condition
used for the critical values of §3.8 (pp. 509, 511) and §3.9 (p. 516), from Corollary A.2.10,
p. 610): let `ν` be a tight Borel law on `ℓ^∞(T)` whose finite-dimensional marginals are centered
multivariate normal (e.g. the law of a tight Brownian bridge `𝔾_H`, or of the limit
`Z_{P×Q}` of the independence process). For every `α ∈ (0, 1)` the law of `‖·‖` under `ν`
crosses `α` strictly at its upper `α`-quantile `inf {t : ν(‖z‖ > t) ≤ α}` (the book's `c_H`).

Relative to the book: the book obtains the convergence of the critical values from the positive
density of `‖𝔾_H‖` (Beran and Millar (1986), p. 509); here Corollary A.2.10 is used, through
`GaussianConvexLevel.measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight` (no atoms, strictly
increasing distribution function on `ℝ₊`). The degenerate law `ν = δ₀` is included (crossing
at `0`). -/
theorem isStrictUpperQuantile_upperQuantile_map_norm_of_isTight {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmarg : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) := by
  by_cases hne : ν = Measure.dirac 0
  · subst hne
    rw [Measure.map_dirac' continuous_norm.measurable, norm_zero]
    have h := isStrictUpperQuantile_dirac_zero hα0 hα1
    rw [h.upperQuantile_eq]
    exact h
  · have := isProbabilityMeasure_map_norm ν
    obtain ⟨hz, hsm⟩ :=
      GaussianConvexLevel.measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight ht hmarg hne
    have hatom : ∀ c : ℝ, ν.map (‖·‖) {c} = 0 := fun c => by
      rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton c)]
      exact hz c
    have h0 : ν.map (‖·‖) (Iic 0) = 0 := by
      rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic]
      refine measure_mono_null (fun z hz' => ?_) (hz 0)
      exact le_antisymm hz' (norm_nonneg z)
    have hcdf : (cdf (ν.map (‖·‖)) : ℝ → ℝ) = fun t => ν.real {z | ‖z‖ ≤ t} :=
      funext (cdf_map_norm ν)
    have hmono : StrictMonoOn (cdf (ν.map (‖·‖))) (Ici 0) := by
      rw [hcdf]
      exact hsm
    exact (isStrictUpperQuantile_upperQuantile_of_strictMonoOn hatom h0 hmono hα0 hα1).1

/-- **The critical value of a non-degenerate tight Gaussian law is positive**: under the
hypotheses of `isStrictUpperQuantile_upperQuantile_map_norm_of_isTight` and `ν ≠ δ₀`, the upper
`α`-quantile of `‖·‖` under `ν` is positive. -/
theorem upperQuantile_map_norm_pos_of_isTight {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmarg : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S)
    (hne : ν ≠ Measure.dirac 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < upperQuantile (ν.map (‖·‖)) α := by
  have := isProbabilityMeasure_map_norm ν
  obtain ⟨hz, hsm⟩ :=
    GaussianConvexLevel.measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight ht hmarg hne
  have hatom : ∀ c : ℝ, ν.map (‖·‖) {c} = 0 := fun c => by
    rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton c)]
    exact hz c
  have h0 : ν.map (‖·‖) (Iic 0) = 0 := by
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic]
    exact measure_mono_null (fun z hz' => le_antisymm hz' (norm_nonneg z)) (hz 0)
  have hmono : StrictMonoOn (cdf (ν.map (‖·‖))) (Ici 0) := by
    rw [show (cdf (ν.map (‖·‖)) : ℝ → ℝ) = fun t => ν.real {z | ‖z‖ ≤ t} from
      funext (cdf_map_norm ν)]
    exact hsm
  exact (isStrictUpperQuantile_upperQuantile_of_strictMonoOn hatom h0 hmono hα0 hα1).2

/-- **No atom of the norm of a non-degenerate tight Gaussian law** (Corollary A.2.10, p. 610):
`ν(‖z‖ = c) = 0` for every `c`; with `isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`
this is the hypothesis of the exact asymptotic level `α` of the tests. -/
theorem measure_singleton_map_norm_eq_zero_of_isTight {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmarg : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S)
    (hne : ν ≠ Measure.dirac 0) (c : ℝ) : ν.map (‖·‖) {c} = 0 := by
  rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton c)]
  exact measure_norm_eq_eq_zero_of_isTight ht hmarg hne c

/-- **Non-vacuity of `isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`** with a
non-degenerate law: on `ℓ^∞(Unit)`, let `ν` be the law of `Z · 1` with `Z ∼ N(0, 1)` and `1`
the constant function (so `‖·‖` under `ν` is the law of `|Z|`). For every `α ∈ (0, 1)` the law
of the norm crosses `α` strictly at its upper `α`-quantile, which is positive and carries no
atom. -/
theorem isStrictUpperQuantile_upperQuantile_map_norm_linfUnit {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    let ν := (gaussianReal 0 1).map
      (fun x : ℝ => x • (lp.single ∞ () (1 : ℝ) : LInf Unit))
    IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧ ν.map (‖·‖) {upperQuantile (ν.map (‖·‖)) α} = 0 := by
  set e : LInf Unit := lp.single ∞ () (1 : ℝ) with hedef
  have he : ∀ t : Unit, e t = 1 := fun t => by
    cases t; simp [hedef, lp.single_apply]
  set emb : ℝ → LInf Unit := fun x => x • e with hemb
  have hcont : Continuous emb := continuous_id.smul continuous_const
  intro ν
  have hν : ν = (gaussianReal 0 1).map emb := rfl
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
  have ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf Unit), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K := by
    intro ε hε
    obtain ⟨K, -, hKc, hK⟩ :=
      (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).exists_isCompact_lt_add
        (μ := gaussianReal 0 1) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
    refine ⟨emb '' K, hKc.image hcont, ?_⟩
    rw [hν, Measure.map_apply hcont.measurable (hKc.image hcont).isClosed.measurableSet]
    refine le_trans ?_ (measure_mono (subset_preimage_image emb K))
    rw [measure_univ] at hK
    rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
    exact tsub_le_iff_right.2 hK.le
  have hmarg : ∀ k (c : Fin k → Unit), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S := by
    intro k c
    set v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ => (1 : ℝ)) with hv
    set M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearMap.toSpanSingleton ℝ v
      with hM
    have hcomp : coordVec c ∘ emb = M := by
      funext x
      ext j
      simp [hemb, hM, hv, coordVec, he]
    have hmap : ν.map (coordVec c) = (gaussianReal 0 1).map M := by
      rw [hν, Measure.map_map (continuous_coordVec c).measurable hcont.measurable, hcomp]
    have h0 : ((gaussianReal 0 1).map M)[id] = 0 := by
      rw [integral_map M.continuous.measurable.aemeasurable aestronglyMeasurable_id]
      calc ∫ x, id (M x) ∂gaussianReal 0 1 = M (∫ x, x ∂gaussianReal 0 1) :=
            M.integral_comp_comm (IsGaussian.integrable_id (μ := gaussianReal 0 1))
        _ = 0 := by rw [integral_id_gaussianReal, map_zero]
    exact ⟨_, hmap.trans (eq_multivariateGaussian_gaussianCovMatrix _ h0)⟩
  have hne : ν ≠ Measure.dirac 0 := by
    intro h
    have h1 := congrArg (fun m : Measure (LInf Unit) => m {0}) h
    rw [Measure.dirac_apply_of_mem (mem_singleton 0), hν,
      Measure.map_apply hcont.measurable (measurableSet_singleton 0)] at h1
    have hpre : emb ⁻¹' {0} = {0} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, hemb]
      constructor
      · intro hx
        have := congrArg (fun z : LInf Unit => z ()) hx
        simpa [he] using this
      · intro hx; rw [hx, zero_smul]
    rw [hpre, GaussianIsoperimetry.gaussianReal_zero_one_singleton] at h1
    exact zero_ne_one h1
  exact ⟨isStrictUpperQuantile_upperQuantile_map_norm_of_isTight ht hmarg hα0 hα1,
    upperQuantile_map_norm_pos_of_isTight ht hmarg hne hα0 hα1,
    measure_singleton_map_norm_eq_zero_of_isTight ht hmarg hne _⟩

end LInf

end EmpiricalProcess
