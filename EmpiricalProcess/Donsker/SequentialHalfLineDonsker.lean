/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialDonsker
import EmpiricalProcess.Donsker.SequentialHalfLineLimit

/-!
# Problems 2.12.5 and 2.12.6 without pointwise separability

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12,
Problems and Complements 2.12.5 and 2.12.6 (p. 322), for the process
`ℤₙ(t, f)/(t ∨ 1) = n^{-1/2} ∑_{i < ⌊nt⌋} (f(Xᵢ) − Pf)/(t ∨ 1)` on `[0, ∞) × 𝓕`
(`seqEmpProcDivLInf`) and the statistic `sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕`.

The forms in `EmpiricalProcess.Donsker.SequentialHalfLine` and
`EmpiricalProcess.Donsker.SequentialHalfLineLimit` assume that `𝓕` is pointwise measurable
(`IsPointwiseMeasurable`), Donsker in the library's `L₂` form (`IsDonskerL2`), with an integrable
envelope, and pointwise separable (`IsPointwiseSeparable`). Pointwise separability entered only
through Theorem 2.12.1. With Theorem 2.12.1 for arbitrary Donsker classes
(`IsDonskerL2.exists_weakConv_seqEmpProcLInf_of_integrable`, through
`IsDonsker.exists_weakConv_seqEmpProcLInfOf`), it is dropped here; the proofs are otherwise those
of the separable forms.

## Main results

* `exists_weakConv_seqEmpProcDivLInf_of_integrable`: **Problem 2.12.5**.
* `weakConv_iSup_sqrt_mul_canonEmpiricalSup_of_integrable`: **Problem 2.12.6, convergence
  part**.
* `weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_integrable`: **Problem 2.12.6**,
  with the limit identified as the law of `sup_{0 ≤ t ≤ 1} ‖ℤ(t, ·)‖_𝓕` for the Kiefer–Müller
  limit `ℤ` of Theorem 2.12.1.

## Deviations from the book

The book assumes only that `𝓕` is Donsker. Here `𝓕` is nonempty, pointwise measurable (used for
the reverse submartingale of Lemma 2.4.6 and for `sup_k E‖𝔾_k‖_𝓕 < ∞`, Lemma 2.3.11, in the tail
bound), `IsDonskerL2`, with an integrable envelope (the library's `seqEmpProcLInf` and the tail
bound use it). Pointwise measurability with an integrable envelope is not known to give the
library's pointwise separability, which asks for `L₂(P)` approximation (it does with a
square-integrable envelope, `IsPointwiseMeasurable.exists_isPointwiseSeparable`); the hypotheses
here no longer include `IsPointwiseSeparable`. The process is `0` on the null set of unbounded
paths, as in the separable form.

## Non-vacuity

Every hypothesis holds for a nonempty finite class of measurable square-integrable functions with
an integrable envelope (`isDonskerL2_of_finite`, `isPointwiseMeasurable_of_countable`), as in
`exists_weakConv_seqEmpProcDivLInf_of_finite`. No example is given of a class satisfying these
hypotheses that is not pointwise separable: a pointwise measurable class with a
square-integrable envelope is pointwise separable
(`IsPointwiseMeasurable.exists_isPointwiseSeparable`), so such an example would need an envelope
that is integrable but not square-integrable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

section HalfLine

open Finset Metric

/-- The truncations at time `M` are asymptotically tight: they are continuous images
(`rescaleDivLInf`) of `ℤ_{Mn}` on `[0, 1] × 𝓕`, which converges weakly to a tight limit by
Theorem 2.12.1 (`IsDonskerL2.exists_weakConv_seqEmpProcLInf_of_integrable`, no separability). -/
theorem asymptoticallyTight_rescaleDivLInf_of_integrable {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {M : ℕ} (hM : 1 ≤ M) :
    AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n x => rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)) atTop := by
  obtain ⟨ν, hν, htν, hconv, -⟩ := hD.exists_weakConv_seqEmpProcLInf_of_integrable hFm hGi hG
  have ht := AsymptoticallyTight.comp_tendsto (hconv.asymptoticallyTight_of_isTight htν)
    (ψ := fun n => M * n)
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) tendsto_id)
  exact ht.comp_continuous (continuous_rescaleDivLInf 𝓕 M)

/-- **Asymptotic tightness of `ℤₙ/(t ∨ 1)` in `ℓ^∞([0, ∞) × 𝓕)`** (toward Problem 2.12.5),
without pointwise separability: the truncations at time `M` are asymptotically tight and
approximate the process within `δ` outside an event of probability at most `C/(√M δ)`, uniformly
in `n` (`asymptoticallyTight_of_forall_isCompact`). -/
theorem asymptoticallyTight_seqEmpProcDivLInf_of_integrable {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    AsymptoticallyTight (fun _ : ℕ => canonLaw P) (fun n x => seqEmpProcDivLInf P 𝓕 n x)
      atTop := by
  obtain ⟨C, -, hC⟩ := hD.exists_lintegral_empProcSup_le hpm hGi hG
  refine asymptoticallyTight_of_forall_isCompact fun ε δ hε hδ => ?_
  obtain ⟨M, hM, hCM⟩ := exists_nat_div_sqrt_le C (ε := ε / 2 * (δ / 2)) (by positivity)
  obtain ⟨K, hK, hKl⟩ :=
    asymptoticallyTight_rescaleDivLInf_of_integrable hD hpm.1 hGi hG hM (ε / 2) (half_pos hε)
  refine ⟨K, hK, ?_⟩
  have hsub : ∀ n : ℕ, 1 ≤ n →
      canonLaw P {x | seqEmpProcDivLInf P 𝓕 n x ∉ thickening δ K} ≤
        canonLaw P {x | rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x) ∉
          thickening (δ / 2) K} + ENNReal.ofReal (ε / 2) := by
    intro n hn
    refine (measure_mono (t := {x | rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x) ∉
        thickening (δ / 2) K} ∪ {x | δ / 2 < dist (seqEmpProcDivLInf P 𝓕 n x)
          (rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x))}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    · intro x hx
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hc
      obtain ⟨a, ha, hda⟩ := mem_thickening_iff.1 hc.1
      refine hx (mem_thickening_iff.2 ⟨a, ha, ?_⟩)
      calc dist (seqEmpProcDivLInf P 𝓕 n x) a
          ≤ dist (seqEmpProcDivLInf P 𝓕 n x)
              (rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)) +
            dist (rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)) a :=
          dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hc.2 hda
        _ = δ := add_halves δ
    · refine (measure_mono (setOf_lt_dist_rescaleDivLInf_subset P hGi hG hM n
        (half_pos hδ))).trans ((measure_tail_seqEmpProc_le hpm hGi hG hC hM hn
          (half_pos hδ)).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [← div_div, div_le_iff₀ (half_pos hδ)]
      exact hCM
  calc limsup (fun n => canonLaw P {x | seqEmpProcDivLInf P 𝓕 n x ∉ thickening δ K}) atTop
      ≤ limsup (fun n => canonLaw P {x | rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)
          ∉ thickening (δ / 2) K} + ENNReal.ofReal (ε / 2)) atTop :=
        limsup_le_limsup (Eventually.mono (eventually_ge_atTop 1) hsub)
    _ ≤ limsup (fun n => canonLaw P {x | rescaleDivLInf 𝓕 M (seqEmpProcLInf P hGi hG (M * n) x)
          ∉ thickening (δ / 2) K}) atTop + limsup (fun _ : ℕ => ENNReal.ofReal (ε / 2)) atTop :=
        limsup_add_le_ennreal _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [limsup_const]
        exact add_le_add (hKl _ (half_pos hδ)) le_rfl
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Problem 2.12.5** (van der Vaart and Wellner (2023), p. 322), without pointwise
separability: let `𝓕` be a nonempty pointwise measurable class (`IsPointwiseMeasurable`) that is
Donsker in the library's `L₂` form (`IsDonskerL2`), with an integrable envelope `G`. Then on
`(𝒳^∞, P^∞)` the process `ℤₙ/(t ∨ 1)` (`seqEmpProcDivLInf`) converges weakly to a tight Borel
probability measure on `ℓ^∞([0, ∞) × 𝓕)` with centered Gaussian marginals of covariance
`(s ∧ t)(Pfg − PfPg)/((s ∨ 1)(t ∨ 1))`. Compared with `exists_weakConv_seqEmpProcDivLInf`, the
hypothesis `IsPointwiseSeparable` is dropped. The book assumes only that `𝓕` is
Donsker; this form adds pointwise measurability, `IsDonskerL2` and an integrable envelope, and
gains over the separable form only for classes whose envelope is integrable but not
square-integrable (with a square-integrable envelope pointwise measurability already gives
pointwise separability). -/
theorem exists_weakConv_seqEmpProcDivLInf_of_integrable {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x => seqEmpProcDivLInf P 𝓕 n x) atTop ν ∧
      ∀ k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1))) := by
  obtain ⟨C, -, hC⟩ := hD.exists_lintegral_empProcSup_le hpm hGi hG
  have ht := asymptoticallyTight_seqEmpProcDivLInf_of_integrable hD hpm hGi hG
  have hm := fun k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) =>
    weakConv_coordVec_seqEmpProcDivLInf hpm hD.1 hGi hG hC k c
  exact exists_weakConv_of_asymptoticallyTight _ ht hm

end HalfLine

section Supremum

open Metric

/-- **Problem 2.12.6, convergence part** (van der Vaart and Wellner (2023), p. 322), without
pointwise separability: under the hypotheses of `exists_weakConv_seqEmpProcDivLInf_of_integrable`,
`sup_{m ≥ n} √n ‖ℙ_m − P‖_𝓕` converges weakly to the law of `sup_{t ≥ 1} ‖z(t, ·)‖_𝓕` under the
limit law `ν` of Problem 2.12.5 (`supFromOneLInf`). The book assumes only that `𝓕` is
Donsker; this form adds pointwise measurability, `IsDonskerL2` and an integrable envelope, and
gains over the separable form only for classes whose envelope is integrable but not
square-integrable (with a square-integrable envelope pointwise measurability already gives
pointwise separability). -/
theorem weakConv_iSup_sqrt_mul_canonEmpiricalSup_of_integrable {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Ici (0 : ℝ) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → Set.Ici (0 : ℝ) × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2 /
            (max ((c j).1 : ℝ) 1 * max ((c l).1 : ℝ) 1)))) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n x =>
        (⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal √(n : ℝ) * canonEmpiricalSup P 𝓕 m x).toReal)
        atTop (ν.map (supFromOneLInf 𝓕)) := by
  obtain ⟨C, -, hC⟩ := hD.exists_lintegral_empProcSup_le hpm hGi hG
  obtain ⟨ν, hν, htν, hconv, hmarg⟩ := exists_weakConv_seqEmpProcDivLInf_of_integrable hD hpm hGi hG
  refine ⟨ν, hν, htν, hmarg, ?_⟩
  have hc := continuous_supFromOneLInf 𝓕
  have : IsProbabilityMeasure (ν.map (supFromOneLInf 𝓕)) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 hν
  refine (hconv.map hc).of_distTendstoOuterProb fun ε hε => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (measure_mono_null ?_ (measure_not_memℓp_seqEmpProcDiv hpm hGi hG hC hn)).symm
  intro x hx hmem
  simp only [Set.mem_ofPred_eq] at hx
  refine absurd hx (not_lt.2 (le_of_eq_of_le ?_ hε.le))
  rw [dist_eq_zero]
  exact supFromOneLInf_seqEmpProcDivLInf 𝓕 (by omega) x hmem

end Supremum

section KieferMuller

open Set

/-- **Problem 2.12.6** (van der Vaart and Wellner (2023), p. 322), without pointwise
separability: let `𝓕` be a nonempty pointwise measurable `IsDonskerL2` class with an integrable
envelope `G`. Then the sequential empirical process converges weakly in `ℓ^∞([0, 1] × 𝓕)` to a
tight law `μ` with the Kiefer–Müller marginals (Theorem 2.12.1), and
`(⨆_{m ≥ n} √n ‖ℙ_m − P‖_𝓕).toReal` converges weakly to the law of
`‖z‖ = sup_{0 ≤ t ≤ 1} sup_{f ∈ 𝓕} |z(t, f)|` under `μ`, which is also that of
`sup_{0 < t ≤ 1} ‖z(t, ·)‖_𝓕`. Compared with
`weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller`, `IsPointwiseSeparable` is dropped.
The book assumes only that `𝓕` is
Donsker; this form adds pointwise measurability, `IsDonskerL2` and an integrable envelope, and
gains over the separable form only for classes whose envelope is integrable but not
square-integrable (with a square-integrable envelope pointwise measurability already gives
pointwise separability). -/
theorem weakConv_iSup_sqrt_mul_canonEmpiricalSup_kieferMuller_of_integrable {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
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
  obtain ⟨ν, hν, hνt, hνm, hw⟩ :=
    weakConv_iSup_sqrt_mul_canonEmpiricalSup_of_integrable hD hpm hGi hG
  obtain ⟨μ, hμ, hμt, hμw, hμm⟩ := hD.exists_weakConv_seqEmpProcLInf_of_integrable hpm.1 hGi hG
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

end KieferMuller

end EmpiricalProcess
