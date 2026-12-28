/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomSampleSizeStable
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess
import EmpiricalProcess.Probability.BrownianContinuous
import EmpiricalProcess.Bootstrap.Exchangeable

/-!
# Random sample size: the Kiefer–Müller limit on `[0, M] × 𝓕`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.1,
proof of Theorem 3.6.1 and Theorem 3.6.2 (p. 488): "by a minor extension of Theorem 2.12.1, the
sequence `ℤₙ` converges in distribution in `ℓ^∞([0, M] × 𝓕)` to a Kiefer–Müller process `ℤ`".

`EmpiricalProcess.Statistics.RandomSampleSizeStable` proves the convergence on `[0, M] × 𝓕` for
natural `M` by rescaling time, `R_M z(s, f) = √M z(s/M, f)` (`rescaleTimeLInf`), with the limit
`L ∘ R_M⁻¹` described as an image law of the limit `L` on `[0, 1] × 𝓕`. This file identifies
the finite-dimensional marginals of that limit: they are the centered Gaussian laws with the
Kiefer–Müller covariance `(s ∧ t)(Pfg − PfPg)` on `[0, M] × 𝓕` (Brownian scaling). Tightness
of `L ∘ R_M⁻¹`, hence its identification as the Kiefer–Müller law, and real `M` are in
`EmpiricalProcess.Statistics.RandomSampleSizeKieferMullerLaw`; continuity of its paths is not
shown.

## Main results

* `posSemidef_min`: the kernel `(s, t) ↦ s ∧ t` on `[0, ∞)` is positive semidefinite (it is the
  covariance of Brownian motion, `exists_brownianMotion`).
* `posSemidef_kieferMullerCov`: the Kiefer–Müller covariance matrices are positive semidefinite
  (Schur product theorem).
* `map_coordVec_eq_of_weakConv_seqEmpProcLInf`: any weak limit `L` of `ℤₙ` on `[0, 1] × 𝓕` has
  the Kiefer–Müller marginals (uniqueness of weak limits).
* `map_coordVec_rescaleTimeLInf_eq`: `L ∘ R_M⁻¹` has the Kiefer–Müller marginals on
  `[0, M] × 𝓕`: the finite-dimensional marginals of the limit of `ℤₙ` on `[0, M] × 𝓕` in
  `stableConv_seqEmpProcLInfM` and `weakConv_seqEmpProcLInfM_prodMk` (Theorem 3.6.2) are those
  of the Kiefer–Müller process.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- **The kernel `s ∧ t` is positive semidefinite on `[0, ∞)`**: it is the covariance of a
Brownian motion (`exists_brownianMotion`). -/
theorem posSemidef_min {k : ℕ} (s : Fin k → ℝ) (hs : ∀ j, 0 ≤ s j) :
    (Matrix.of fun j l => min (s j) (s l)).PosSemidef := by
  obtain ⟨Ω, _, Q, B, -, -, -, -, -, hB⟩ := exists_brownianMotion
  have h := hB.posSemidef (fun j => (s j).toNNReal)
  simpa only [Real.coe_toNNReal _ (hs _)] using h

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The Kiefer–Müller covariance matrices are positive semidefinite** (p. 317): for times
`sⱼ ≥ 0` and `fⱼ ∈ L₂(P)`, `((sⱼ ∧ s_l) P((fⱼ − Pfⱼ)(f_l − Pf_l)))_{j,l}` is the Hadamard
product of two positive semidefinite matrices. -/
theorem posSemidef_kieferMullerCov {k : ℕ} (s : Fin k → ℝ) (hs : ∀ j, 0 ≤ s j)
    (f : Fin k → 𝒳 → ℝ) (hf : ∀ j, MemLp (f j) 2 P) :
    (Matrix.of fun j l => kieferMullerCov P (s j) (s l) (f j) (f l)).PosSemidef := by
  have h1 := posSemidef_min s hs
  have h2 := posSemidef_of_covariance (P := P) (f := f) hf (fun j => j)
  have h := h1.hadamard h2
  convert h using 1
  ext j l
  simp only [Matrix.of_apply, Matrix.hadamard_apply, kieferMullerCov, covariance]

variable {𝓕 : Set (𝒳 → ℝ)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Weak limits of the sequential empirical process have the Kiefer–Müller marginals**
(Theorem 2.12.1, p. 317): if `ℤₙ ⇝ L` in `ℓ^∞([0, 1] × 𝓕)`, then for every `(sⱼ, fⱼ)` the law of
`(z(sⱼ, fⱼ))ⱼ` under `L` is centered Gaussian with covariance `kieferMullerCov`. -/
theorem map_coordVec_eq_of_weakConv_seqEmpProcLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))}
    [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω))
      atTop L) {k : ℕ} (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) :
    L.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2) :=
  (hL.map (continuous_coordVec c)).unique
    (weakConv_coordVec_seqEmpProcLInf hX hind hlaw hFm hf2 hGi hG k c)

/-- **Theorem 3.6.2 and the proof of Theorem 3.6.1: the limit on `[0, M] × 𝓕` has the
Kiefer–Müller marginals** (p. 488). If `ℤₙ ⇝ L` in `ℓ^∞([0, 1] × 𝓕)` and `M > 0` is a natural
number, the limit `L ∘ R_M⁻¹` of the sequential empirical process on `[0, M] × 𝓕`
(`stableConv_seqEmpProcLInfM`, `weakConv_seqEmpProcLInfM_prodMk`) has the finite-dimensional
laws of the Kiefer–Müller process on `[0, M] × 𝓕`: for `(sⱼ, fⱼ) ∈ [0, M] × 𝓕` the law of
`(z(sⱼ, fⱼ))ⱼ` is `N(0, ((sⱼ ∧ s_l)(Pfⱼf_l − PfⱼPf_l))_{j,l})`. Proof: Brownian scaling,
`M (sⱼ/M ∧ s_l/M) = sⱼ ∧ s_l`. Tightness of the image law and real `M` are in
`isKieferMullerLaw_map_rescaleTimeLInf` and `stableConv_seqEmpProcLInfReal`. -/
theorem map_coordVec_rescaleTimeLInf_eq (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))}
    [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInf P hGi hG n (fun i => X i ω))
      atTop L) {M : ℕ} (hM : 0 < M) {k : ℕ} (c : Fin k → Set.Icc (0 : ℝ) M × 𝓕) :
    (L.map (rescaleTimeLInf M)).map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set c' : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕 := fun j =>
    (⟨(c j).1 / M, div_nonneg (c j).1.2.1 (Nat.cast_nonneg M),
      div_le_one_of_le₀ (c j).1.2.2 (Nat.cast_nonneg M)⟩, (c j).2) with hc'def
  have hcomp : coordVec c ∘ rescaleTimeLInf (𝓕 := 𝓕) M =
      (fun v => √(M : ℝ) • v) ∘ coordVec c' := by
    funext z
    ext j
    rfl
  have hRc := continuous_rescaleTimeLInf (𝓕 := 𝓕) M
  have hpsd := posSemidef_kieferMullerCov (P := P) (fun j => ((c' j).1 : ℝ))
    (fun j => (c' j).1.2.1) (fun j => ((c' j).2 : 𝒳 → ℝ)) (fun j => hf2 _ (c' j).2.2)
  rw [Measure.map_map (continuous_coordVec c).measurable hRc.measurable, hcomp,
    ← Measure.map_map (continuous_const_smul _).measurable (continuous_coordVec c').measurable,
    map_coordVec_eq_of_weakConv_seqEmpProcLInf hX hind hlaw hFm hf2 hGi hG hL c',
    multivariateGaussian_map_const_smul hpsd]
  congr 1
  ext j l
  simp only [Matrix.smul_apply, Matrix.of_apply, kieferMullerCov, smul_eq_mul, hc'def,
    Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [min_div_div_right hM'.le, ← mul_assoc, mul_div_cancel₀ _ hM'.ne']

/-- Non-vacuity: for real i.i.d. observations with finite variance and the class `{id}`
(Donsker's invariance principle, `exists_weakConv_seqEmpProcLInf_id`), the limit of the partial-sum
process on `[0, 2] × {id}` has the marginals `N(0, ((sⱼ ∧ s_l) Var X)_{j,l})` of a scaled
Brownian motion on `[0, 2]`. -/
example (Q : Measure ℝ) [IsProbabilityMeasure Q] (h2 : MemLp id 2 Q) {k : ℕ}
    (c : Fin k → Set.Icc (0 : ℝ) 2 × ({id} : Set (ℝ → ℝ))) :
    ∃ L : Measure (LInf (Set.Icc (0 : ℝ) 1 × ({id} : Set (ℝ → ℝ)))), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw Q)
        (fun n ω => seqEmpProcLInf Q (h2.integrable one_le_two).abs
          (fun f hf z => by rw [Set.mem_singleton_iff.1 hf]) n
          (fun i => canonSample i ω)) atTop L ∧
      (L.map (rescaleTimeLInf 2)).map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => kieferMullerCov Q (c j).1 (c l).1 (c j).2 (c l).2) := by
  obtain ⟨L, hL, -, hw, -⟩ := exists_weakConv_seqEmpProcLInf_id Q h2
  refine ⟨L, hL, hw, ?_⟩
  exact map_coordVec_rescaleTimeLInf_eq measurable_canonSample (iIndepFun_canonSample Q)
    (map_canonSample Q) (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact measurable_id)
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact h2) _ _ hw two_pos c

end EmpiricalProcess
