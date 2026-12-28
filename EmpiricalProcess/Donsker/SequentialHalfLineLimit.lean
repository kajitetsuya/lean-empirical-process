/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialHalfLine
import EmpiricalProcess.Donsker.KieferMuller
import EmpiricalProcess.Donsker.SequentialConverse
import EmpiricalProcess.Donsker.UniformEmpirical

/-!
# Problem 2.12.6: identification of the limit

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12,
Problems and Complements 2.12.4–2.12.6 (p. 322). Problem 2.12.6 states that
`sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges weakly to `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕` for a
Kiefer–Müller process `ℤ` (p. 317). The convergence, to the law of
`sup_{t ≥ 1} sup_{f ∈ 𝓕} |z(t, f)|` under the limit law `ν` of Problem 2.12.5, is
`weakConv_iSup_sqrt_mul_canonEmpiricalSup` (`EmpiricalProcess.Donsker.SequentialHalfLine`).
This file identifies that law with the law of `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕` under the limit of
Theorem 2.12.1, which completes Problem 2.12.6.

## Main results

* `timeInvLInf`: the time inversion `z ↦ ((s, f) ↦ z(1/s, f))` from `ℓ^∞([0, ∞) × T)` to
  `ℓ^∞((0, 1] × T)`, `1`-Lipschitz; `norm_timeInvLInf`: its norm is
  `sup_{t ≥ 1} sup_f |z(t, f)|` (`supFromOneLInf`).
* `map_timeInvLInf_eq_map_restrictPosLInf`: **time reversal of tight laws** (Problem 2.12.4 at
  the level of laws on `ℓ^∞`): if `ν` is a tight Borel law on `ℓ^∞([0, ∞) × T)` whose marginals
  are those of `ℤ(t, f)/(t ∨ 1)` for a Kiefer–Müller process with kernel `K`, and `μ` a tight
  Borel law on `ℓ^∞([0, 1] × T)` with the Kiefer–Müller marginals `(s ∧ t) K(f, g)`, then the
  law of `(s, f) ↦ z(1/s, f)` under `ν` equals the law of the restriction of `z` to
  `(0, 1] × T` under `μ`.
* `map_restrictZeroLInf_eq_dirac`, `map_norm_restrictPosLInf_eq`: under `μ`, `z(0, ·) = 0`
  almost surely, so `sup_{0 < s ≤ 1}` and `sup_{0 ≤ s ≤ 1}` have the same law.
* `map_supFromOneLInf_eq_map_norm`: the two suprema have the same law:
  `ν ∘ (sup_{t ≥ 1} ‖z(t, ·)‖)⁻¹ = μ ∘ (sup_{0 ≤ s ≤ 1} ‖z(s, ·)‖)⁻¹`.
* `weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller`: **Problem 2.12.6**. Under the
  hypotheses of Problem 2.12.5 (`exists_weakConv_seqEmpProcDivLInf`), the sequential empirical
  process converges in `ℓ^∞([0, 1] × 𝓕)` to a tight law `μ` with the Kiefer–Müller marginals
  (Theorem 2.12.1), and `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges weakly to the law of
  `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕 = ‖ℤ‖` under `μ` (also the law of `sup_{0 < t ≤ 1}`).
* Non-vacuity: `weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_finite`.

## Proof

For `t ≥ 1` the limit of Problem 2.12.5 is `ℤ(t, f)/t`, so with `s = 1/t` the reversed process
`s ℤ(1/s, f)` of Problem 2.12.4 is exactly the coordinate `z(1/s, f)`: time reversal is a
re-indexing of `ℓ^∞`, and the covariance identity `st (s⁻¹ ∧ t⁻¹) = s ∧ t`
(`mul_mul_min_inv`) shows that the re-indexed law has the Kiefer–Müller marginals on
`(0, 1] × 𝓕`. Both laws are tight, hence equal by Lemma 1.5.3
(`measure_eq_of_map_coordVec_eq_of_isTight`); this replaces the book's appeal to time reversal
of the process and needs no separable version. At `t = 0` the Kiefer–Müller marginals are
degenerate, and Lemma 1.5.3 on `ℓ^∞(𝓕)` gives `ℤ(0, ·) = 0` almost surely.

## Deviations from the book

* The hypotheses are those of the library's Problem 2.12.5 (a nonempty pointwise measurable
  `IsDonskerL2` class, pointwise separable, with an integrable envelope); the book assumes only
  that `𝓕` is Donsker.
* The Kiefer–Müller process is represented by its tight Borel law on `ℓ^∞([0, 1] × 𝓕)`, the
  limit of Theorem 2.12.1 (`IsDonskerL2.exists_weakConv_seqEmpProcLInf`), which the theorem also
  returns. The general identification `map_timeInvLInf_eq_map_restrictPosLInf` is stated for an
  arbitrary covariance kernel `K` on an arbitrary index set.
* The statistic is `(⨆_{m ≥ n} √n ‖ℙ_m − P‖_𝓕).toReal`, the supremum taken in `[0, ∞]`, as in
  `weakConv_iSup_sqrt_mul_canonEmpiricalSup`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Time inversion and restrictions in `ℓ^∞` -/

section Maps

variable {T : Type*}

/-- The inversion `s ↦ 1/s` from `(0, 1]` to `[0, ∞)`. -/
noncomputable def invIocToIci (s : Ioc (0 : ℝ) 1) : Ici (0 : ℝ) :=
  ⟨(s : ℝ)⁻¹, inv_nonneg.2 s.2.1.le⟩

/-- **Time inversion in `ℓ^∞`**: `z ↦ ((s, f) ↦ z(1/s, f))` from `ℓ^∞([0, ∞) × T)` to
`ℓ^∞((0, 1] × T)`. For the limit `z(t, f) = ℤ(t, f)/t` (`t ≥ 1`) of Problem 2.12.5 this is the
reversed process `s ℤ(1/s, f)` of Problem 2.12.4. -/
noncomputable def timeInvLInf (z : LInf (Ici (0 : ℝ) × T)) : LInf (Ioc (0 : ℝ) 1 × T) :=
  ⟨fun p => z (invIocToIci p.1, p.2), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨p, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

@[simp]
theorem timeInvLInf_apply (z : LInf (Ici (0 : ℝ) × T)) (p : Ioc (0 : ℝ) 1 × T) :
    timeInvLInf z p = z (invIocToIci p.1, p.2) := rfl

theorem lipschitzWith_timeInvLInf : LipschitzWith 1 (timeInvLInf (T := T)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun p => ?_
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) (invIocToIci p.1, p.2)
  simpa using h

theorem continuous_timeInvLInf : Continuous (timeInvLInf (T := T)) :=
  lipschitzWith_timeInvLInf.continuous

/-- The restriction of `z ∈ ℓ^∞([0, 1] × T)` to `(0, 1] × T`. -/
noncomputable def restrictPosLInf (z : LInf (Icc (0 : ℝ) 1 × T)) : LInf (Ioc (0 : ℝ) 1 × T) :=
  ⟨fun p => z (⟨p.1, Ioc_subset_Icc_self p.1.2⟩, p.2), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨p, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

@[simp]
theorem restrictPosLInf_apply (z : LInf (Icc (0 : ℝ) 1 × T)) (p : Ioc (0 : ℝ) 1 × T) :
    restrictPosLInf z p = z (⟨p.1, Ioc_subset_Icc_self p.1.2⟩, p.2) := rfl

theorem lipschitzWith_restrictPosLInf : LipschitzWith 1 (restrictPosLInf (T := T)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun p => ?_
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w)
    ((⟨p.1, Ioc_subset_Icc_self p.1.2⟩ : Icc (0 : ℝ) 1), p.2)
  simpa using h

theorem continuous_restrictPosLInf : Continuous (restrictPosLInf (T := T)) :=
  lipschitzWith_restrictPosLInf.continuous

/-- The section `z ↦ z(0, ·)` from `ℓ^∞([0, 1] × T)` to `ℓ^∞(T)`. -/
noncomputable def restrictZeroLInf (z : LInf (Icc (0 : ℝ) 1 × T)) : LInf T :=
  ⟨fun t => z ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), t), memℓp_infty_iff.2
    ⟨‖z‖, by
      rintro _ ⟨t, rfl⟩
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

@[simp]
theorem restrictZeroLInf_apply (z : LInf (Icc (0 : ℝ) 1 × T)) (t : T) :
    restrictZeroLInf z t = z ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), t) := rfl

theorem lipschitzWith_restrictZeroLInf : LipschitzWith 1 (restrictZeroLInf (T := T)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w)
    ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), t)
  simpa using h

theorem continuous_restrictZeroLInf : Continuous (restrictZeroLInf (T := T)) :=
  lipschitzWith_restrictZeroLInf.continuous

/-- If `z(0, ·) = 0`, then `sup_{0 ≤ s ≤ 1} sup_t |z(s, t)| = sup_{0 < s ≤ 1} sup_t |z(s, t)|`. -/
theorem norm_eq_norm_restrictPosLInf {z : LInf (Icc (0 : ℝ) 1 × T)}
    (hz : restrictZeroLInf z = 0) : ‖z‖ = ‖restrictPosLInf z‖ := by
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg _) fun p => ?_)
    (lp.norm_le_of_forall_le (norm_nonneg _) fun p =>
      lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
  rcases eq_or_lt_of_le p.1.2.1 with h0 | hpos
  · have hp : p = ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), p.2) :=
      Prod.ext (Subtype.ext h0.symm) rfl
    have h := congrArg (fun w : LInf T => w p.2) hz
    simp only [restrictZeroLInf_apply] at h
    rw [hp, h]
    simp
  · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (restrictPosLInf z)
      (⟨(p.1 : ℝ), hpos, p.1.2.2⟩, p.2)
    simpa using h

end Maps

/-- The time inversion computes the supremum over `t ≥ 1`:
`‖timeInvLInf z‖ = sup_{t ≥ 1} sup_{f ∈ 𝓕} |z(t, f)|` (`supFromOneLInf`). -/
theorem norm_timeInvLInf {𝒳 : Type*} (𝓕 : Set (𝒳 → ℝ)) (z : LInf (Ici (0 : ℝ) × 𝓕)) :
    ‖timeInvLInf z‖ = supFromOneLInf 𝓕 z := by
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg _) fun p => ?_)
    (supFromOneLInf_le z (norm_nonneg _) fun p hp => ?_)
  · rw [timeInvLInf_apply, Real.norm_eq_abs]
    exact abs_apply_le_supFromOneLInf 𝓕 z _ ((one_le_inv₀ p.1.2.1).2 p.1.2.2)
  · have hp0 : (0 : ℝ) < p.1 := lt_of_lt_of_le one_pos hp
    set s : Ioc (0 : ℝ) 1 := ⟨(p.1 : ℝ)⁻¹, inv_pos.2 hp0, inv_le_one_of_one_le₀ hp⟩
    have hpe : p = (invIocToIci s, p.2) :=
      Prod.ext (Subtype.ext (by simp [invIocToIci, s])) rfl
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (timeInvLInf z) (s, p.2)
    rw [timeInvLInf_apply, ← hpe, Real.norm_eq_abs] at h
    exact h

/-! ### Identification of the laws -/

section Laws

variable {T : Type*}

/-- `st (s⁻¹ ∧ t⁻¹)/((s⁻¹ ∨ 1)(t⁻¹ ∨ 1)) = s ∧ t` for `s, t ∈ (0, 1]`: the covariance of the
Problem 2.12.5 limit at times `1/s`, `1/t` is the Kiefer–Müller covariance at `s`, `t`. -/
theorem min_inv_div_max_inv {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (k : ℝ) : min s⁻¹ t⁻¹ * k / (max s⁻¹ 1 * max t⁻¹ 1) = min s t * k := by
  rw [max_eq_left ((one_le_inv₀ hs.1).2 hs.2), max_eq_left ((one_le_inv₀ ht.1).2 ht.2),
    ← mul_mul_min_inv hs.1 ht.1]
  field_simp [hs.1.ne', ht.1.ne']

/-- **Time reversal of tight laws in `ℓ^∞`** (Problem 2.12.4 at the level of tight laws,
p. 322). Let `K` be a kernel on `T`, `ν` a tight Borel probability measure on
`ℓ^∞([0, ∞) × T)` whose marginals are centered Gaussian with covariance
`(s ∧ t) K(f, g)/((s ∨ 1)(t ∨ 1))` (the law of `ℤ(t, f)/(t ∨ 1)` for a Kiefer–Müller process
`ℤ`, as in Problem 2.12.5), and `μ` a tight Borel probability measure on `ℓ^∞([0, 1] × T)` with
the Kiefer–Müller marginals `(s ∧ t) K(f, g)` (as in Theorem 2.12.1). Then the law of
`(s, f) ↦ z(1/s, f)` under `ν` equals the law of the restriction to `(0, 1] × T` under `μ`.
Proof: both laws are tight with the same marginals (`min_inv_div_max_inv`), so Lemma 1.5.3
(`measure_eq_of_map_coordVec_eq_of_isTight`) applies. No positive semidefiniteness of `K` is
assumed: the hypotheses are then about the library's `multivariateGaussian`, which is a point
mass for a matrix that is not positive semidefinite. -/
theorem map_timeInvLInf_eq_map_restrictPosLInf {K : T → T → ℝ}
    {ν : Measure (LInf (Ici (0 : ℝ) × T))} [IsProbabilityMeasure ν]
    {μ : Measure (LInf (Icc (0 : ℝ) 1 × T))} [IsProbabilityMeasure μ]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Ici (0 : ℝ) × T)), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ ν C)
    (hμt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Icc (0 : ℝ) 1 × T)), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ μ C)
    (hν : ∀ k (c : Fin k → Ici (0 : ℝ) × T) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => min ((c j).1 : ℝ) (c l).1 * K (c j).2 (c l).2 /
          (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))))
    (hμ : ∀ k (c : Fin k → Icc (0 : ℝ) 1 × T) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂μ = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => min ((c j).1 : ℝ) (c l).1 * K (c j).2 (c l).2))) :
    ν.map timeInvLInf = μ.map restrictPosLInf := by
  have hR := continuous_timeInvLInf (T := T)
  have hS := continuous_restrictPosLInf (T := T)
  have : IsProbabilityMeasure (ν.map timeInvLInf) :=
    (Measure.isProbabilityMeasure_map_iff hR.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map restrictPosLInf) :=
    (Measure.isProbabilityMeasure_map_iff hS.measurable.aemeasurable).2 inferInstance
  refine measure_eq_of_map_coordVec_eq_of_isTight (tight_map_of_continuous hνt hR)
    (tight_map_of_continuous hμt hS) fun k c => ?_
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun b => ?_
  have hc := continuous_coordVec c
  rw [integral_map hc.measurable.aemeasurable b.continuous.aestronglyMeasurable,
    integral_map hc.measurable.aemeasurable b.continuous.aestronglyMeasurable,
    integral_map (f := fun x => b (coordVec c x)) hR.measurable.aemeasurable
      (b.continuous.comp hc).aestronglyMeasurable,
    integral_map (f := fun x => b (coordVec c x)) hS.measurable.aemeasurable
      (b.continuous.comp hc).aestronglyMeasurable]
  have e1 : ∀ z : LInf (Ici (0 : ℝ) × T), coordVec c (timeInvLInf z) =
      coordVec (fun j => (invIocToIci (c j).1, (c j).2)) z := fun z => rfl
  have e2 : ∀ z : LInf (Icc (0 : ℝ) 1 × T), coordVec c (restrictPosLInf z) =
      coordVec (fun j => ((⟨(c j).1, Ioc_subset_Icc_self (c j).1.2⟩ : Icc (0 : ℝ) 1),
        (c j).2)) z := fun z => rfl
  simp only [e1, e2]
  rw [hν, hμ]
  congr 3
  ext j l
  simp only [invIocToIci]
  exact min_inv_div_max_inv (c j).1.2 (c l).1.2 _

/-- **`ℤ(0, ·) = 0` for a tight Kiefer–Müller law**: if `μ` is a tight Borel probability measure
on `ℓ^∞([0, 1] × T)` with the Kiefer–Müller marginals `(s ∧ t) K(f, g)`, the law of `z(0, ·)`
is the point mass at `0`. Proof: Lemma 1.5.3 on `ℓ^∞(T)`, the marginals at time `0` being
`N(0, 0)`. -/
theorem map_restrictZeroLInf_eq_dirac {K : T → T → ℝ}
    {μ : Measure (LInf (Icc (0 : ℝ) 1 × T))} [IsProbabilityMeasure μ]
    (hμt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Icc (0 : ℝ) 1 × T)), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ μ C)
    (hμ : ∀ k (c : Fin k → Icc (0 : ℝ) 1 × T) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂μ = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => min ((c j).1 : ℝ) (c l).1 * K (c j).2 (c l).2))) :
    μ.map restrictZeroLInf = Measure.dirac 0 := by
  have hS := continuous_restrictZeroLInf (T := T)
  have : IsProbabilityMeasure (μ.map restrictZeroLInf) :=
    (Measure.isProbabilityMeasure_map_iff hS.measurable.aemeasurable).2 inferInstance
  have htd : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ (Measure.dirac (0 : LInf T)) C := fun ε _ =>
    ⟨{0}, isCompact_singleton, by
      rw [Measure.dirac_apply_of_mem (mem_singleton 0)]
      exact ENNReal.ofReal_le_one.2 (by linarith)⟩
  refine measure_eq_of_map_coordVec_eq_of_isTight (tight_map_of_continuous hμt hS) htd
    fun k c => ?_
  have hc := continuous_coordVec c
  rw [Measure.map_dirac' hc.measurable]
  have h0 : coordVec c (0 : LInf T) = 0 := by
    ext j
    simp [coordVec]
  rw [h0]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun b => ?_
  rw [integral_map hc.measurable.aemeasurable b.continuous.aestronglyMeasurable,
    integral_map (f := fun x => b (coordVec c x)) hS.measurable.aemeasurable
      (b.continuous.comp hc).aestronglyMeasurable]
  have e : ∀ z : LInf (Icc (0 : ℝ) 1 × T), coordVec c (restrictZeroLInf z) =
      coordVec (fun j => ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), c j)) z :=
    fun z => rfl
  simp only [e]
  rw [hμ]
  have hm : (Matrix.of fun j l : Fin k =>
      min (((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)) : ℝ)
        ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) : ℝ) * K (c j) (c l)) = 0 := by
    ext j l
    simp
  rw [hm, multivariateGaussian_zero_zero, integral_dirac]

/-- Under a tight Kiefer–Müller law `μ` on `ℓ^∞([0, 1] × T)`, the suprema over `[0, 1] × T` and
over `(0, 1] × T` have the same law (`z(0, ·) = 0` almost surely,
`map_restrictZeroLInf_eq_dirac`). -/
theorem map_norm_restrictPosLInf_eq {K : T → T → ℝ}
    {μ : Measure (LInf (Icc (0 : ℝ) 1 × T))} [IsProbabilityMeasure μ]
    (hμt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Icc (0 : ℝ) 1 × T)), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ μ C)
    (hμ : ∀ k (c : Fin k → Icc (0 : ℝ) 1 × T) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂μ = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => min ((c j).1 : ℝ) (c l).1 * K (c j).2 (c l).2))) :
    μ.map (fun z => ‖restrictPosLInf z‖) = μ.map (fun z => ‖z‖) := by
  have hS := continuous_restrictZeroLInf (T := T)
  have hd := map_restrictZeroLInf_eq_dirac hμt hμ
  have hae : ∀ᵐ w ∂(μ.map restrictZeroLInf), w = 0 := by
    rw [hd]
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  have hae' := ae_of_ae_map hS.measurable.aemeasurable hae
  refine Measure.map_congr (hae'.mono fun z hz => ?_)
  exact (norm_eq_norm_restrictPosLInf hz).symm

/-- **The two suprema of Problem 2.12.6 have the same law**: under the hypotheses of
`map_timeInvLInf_eq_map_restrictPosLInf` with `T = 𝓕`, the law of
`sup_{t ≥ 1} sup_{f ∈ 𝓕} |z(t, f)|` (`supFromOneLInf`) under `ν` equals the law of
`sup_{0 ≤ s ≤ 1} sup_{f ∈ 𝓕} |z(s, f)| = ‖z‖` under `μ`. -/
theorem map_supFromOneLInf_eq_map_norm {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {K : 𝓕 → 𝓕 → ℝ}
    {ν : Measure (LInf (Ici (0 : ℝ) × 𝓕))} [IsProbabilityMeasure ν]
    {μ : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure μ]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Ici (0 : ℝ) × 𝓕)), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ ν C)
    (hμt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ μ C)
    (hν : ∀ k (c : Fin k → Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => min ((c j).1 : ℝ) (c l).1 * K (c j).2 (c l).2 /
          (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))))
    (hμ : ∀ k (c : Fin k → Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂μ = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => min ((c j).1 : ℝ) (c l).1 * K (c j).2 (c l).2))) :
    ν.map (supFromOneLInf 𝓕) = μ.map (fun z => ‖z‖) := by
  have hR := continuous_timeInvLInf (T := 𝓕)
  have hS := continuous_restrictPosLInf (T := 𝓕)
  have h1 : supFromOneLInf 𝓕 = (fun w => ‖w‖) ∘ timeInvLInf := by
    funext z
    exact (norm_timeInvLInf 𝓕 z).symm
  rw [← map_norm_restrictPosLInf_eq hμt hμ, h1,
    ← Measure.map_map continuous_norm.measurable hR.measurable,
    map_timeInvLInf_eq_map_restrictPosLInf hνt hμt hν hμ,
    Measure.map_map continuous_norm.measurable hS.measurable]
  rfl

end Laws

/-! ### Problem 2.12.6 -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Problem 2.12.6** (van der Vaart and Wellner (2023), p. 322): `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕`
converges weakly to `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕` for a Kiefer–Müller process `ℤ`. Precisely:
let `𝓕` be a nonempty pointwise measurable class (`IsPointwiseMeasurable`) that is Donsker in the
library's `L₂` form (`IsDonskerL2`), pointwise separable, with an integrable envelope `G`. Then
there is a tight Borel probability measure `μ` on `ℓ^∞([0, 1] × 𝓕)` with centered Gaussian
marginals of covariance `(s ∧ t)(Pfg − PfPg)` (`kieferMullerCov`), the weak limit of the
sequential empirical process `ℤₙ` (Theorem 2.12.1), such that

* `(⨆_{m ≥ n} √n ‖ℙ_m − P‖_𝓕).toReal` converges weakly to the law of
  `‖z‖ = sup_{0 ≤ t ≤ 1} sup_{f ∈ 𝓕} |z(t, f)|` under `μ`, and
* this law is also that of `sup_{0 < t ≤ 1} sup_{f ∈ 𝓕} |z(t, f)|` under `μ`.

Proof: `weakConv_iSup_sqrt_mul_canonEmpiricalSup` (the convergence, through Problem 2.12.5 and
the reverse submartingale `‖ℙ_m − P‖_𝓕`) and `map_supFromOneLInf_eq_map_norm` (the
identification, through time reversal and Lemma 1.5.3). The book assumes only that `𝓕` is
Donsker; the hypotheses here are those of the library's Problem 2.12.5. -/
theorem weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) :
    ∃ μ : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure μ ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ μ C) ∧
      (∀ k (c : Fin k → Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂μ = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2))) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInf P hGi hG n (fun i => canonSample i ω)) atTop μ ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x).toReal)
        atTop (μ.map fun z => ‖z‖) ∧
      μ.map (fun z => ‖restrictPosLInf z‖) = μ.map (fun z => ‖z‖) := by
  obtain ⟨ν, hν, hνt, hνm, hw⟩ := weakConv_iSup_sqrt_mul_canonEmpiricalSup hD hpm hGi hG hsep
  obtain ⟨μ, hμ, hμt, hμw, hμm⟩ := hD.exists_weakConv_seqEmpProcLInf hpm.1 hGi hG hsep
  set K : 𝓕 → 𝓕 → ℝ := fun f g =>
    ∫ x, ((f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) * ((g : 𝒳 → ℝ) x - ∫ z, (g : 𝒳 → ℝ) z ∂P) ∂P
  have hνK : ∀ k (c : Fin k → Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => min ((c j).1 : ℝ) (c l).1 * K (c j).2 (c l).2 /
          (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))) := hνm
  have hμK : ∀ k (c : Fin k → Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂μ = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => min ((c j).1 : ℝ) (c l).1 * K (c j).2 (c l).2)) := hμm
  have heq := map_supFromOneLInf_eq_map_norm hνt hμt hνK hμK
  refine ⟨μ, hμ, hμt, hμm, hμw, heq ▸ hw, map_norm_restrictPosLInf_eq hμt hμK⟩

/-- **Non-vacuity of Problem 2.12.6**: a nonempty finite class of measurable square-integrable
functions with an integrable envelope satisfies every hypothesis of
`weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller`. For `𝓕 = {id}` on `ℝ` and a law with
finite variance `σ²`, the statistic is `sup_{m ≥ n} √n |X̄_m − EX|`, and `μ` has the
marginals `σ² (s ∧ t)` of `σ W` for a Brownian motion `W` on `[0, 1]`, the setting of
Müller (1968). -/
theorem weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_finite {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hfin : 𝓕.Finite) (hFm : ∀ f ∈ 𝓕, Measurable f) (h2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ μ : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure μ ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ μ C) ∧
      (∀ k (c : Fin k → Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂μ = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2))) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInf P hGi hG n (fun i => canonSample i ω)) atTop μ ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x).toReal)
        atTop (μ.map fun z => ‖z‖) ∧
      μ.map (fun z => ‖restrictPosLInf z‖) = μ.map (fun z => ‖z‖) :=
  weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller (isDonskerL2_of_finite hfin h2)
    (isPointwiseMeasurable_of_countable hfin.countable hFm) hGi hG
    (isPointwiseSeparable_of_forall subset_rfl hfin.countable fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)

end Main

end EmpiricalProcess
