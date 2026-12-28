/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KacProcess
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-!
# The Kac limit is a `P`-Brownian motion

van der Vaart and Wellner (2023), §3.6.2, pp. 490–491. The book states that the limit of the
Kac process `𝐙ₙ = n^{−1/2}(𝐍ₙ − nP)` of a Donsker class is a `P`-Brownian motion: a centered
Gaussian process with covariance `E 𝐙(f) 𝐙(g) = P(fg)`, which follows from the representation
`𝔾 + ξ P` with `𝔾` the `P`-Brownian bridge and `ξ ∼ N(0, 1)` independent of it. The companion
file `EmpiricalProcess.Statistics.KacProcess` proves the weak convergence with the limit's
marginals given as those of `𝔾 + ξ P`; here they are identified.

## Main results

* `gaussianReal_map_smul_eq_multivariateGaussian`: `ξ v ∼ N(0, v vᵀ)` for `ξ ∼ N(0, 1)`.
* `empiricalCovMatrix_canonSample_add_mul_integral`: `cov(f(X₀), g(X₀)) + Pf Pg = P(fg)`.
* `map_coordVec_eq_multivariateGaussian_of_kac`: the marginals of `𝔾 + ξ P` are
  `N(0, (P fⱼ f_l)_{j,l})`, for any weak limit of `𝔾ₙ` (its marginals are identified by the
  multivariate central limit theorem and uniqueness of weak limits).
* `exists_weakConv_kacProcLInf_multivariateGaussian`: **Theorem 3.6.6, "Donsker ⇒ Kac"**, with
  the limit a tight `P`-Brownian motion; `IsDonskerL2.kac_weakConv_multivariateGaussian`: the
  same for pointwise measurable `IsDonskerL2` classes with an integrable envelope.
* Non-vacuity: `kac_weakConv_multivariateGaussian_realHalfLineClass` (all upper half-line
  indicators on `ℝ`, any law).

## Deviations

* The members of `𝓕` are assumed in `L₂(P)` (in `exists_weakConv_kacProcLInf` only integrability
  is assumed); this is implied by the Donsker property in the book's sense and is part of
  `IsDonskerL2`.
* The Gaussian process is described by its finite-dimensional marginals, which determine a
  tight Borel law on `ℓ^∞(𝓕)` (Lemma 1.5.3); no separate Brownian-motion predicate is defined.

## Related files

The converse "Kac ⇒ Donsker" of Theorem 3.6.6 and the equivalence are in
`EmpiricalProcess.Statistics.KacDonskerConverse` (`IsKac.isDonsker`, `isKac_iff_isDonsker`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### A Gaussian line in `ℝᵏ` -/

/-- **A Gaussian line**: for `ξ ∼ N(0, 1)` and `v ∈ ℝᵏ`, `ξ v ∼ N(0, v vᵀ)`. Proved through
characteristic functions. -/
theorem gaussianReal_map_smul_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    (gaussianReal 0 1).map (fun r : ℝ => r • v) =
      multivariateGaussian 0 (Matrix.of fun j l => v j * v l) := by
  have hS : (Matrix.of fun j l => v j * v l).PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star (fun j => v j)
    convert h using 1
    ext j l
    simp [vecMulVec]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_eq_charFun_map_inner_one (by fun_prop), charFun_multivariateGaussian hS]
  have hin : (fun r : ℝ => ⟪r • v, t⟫) = fun r => ⟪v, t⟫ * r := by
    funext r; rw [real_inner_smul_left, mul_comm]
  rw [hin, charFun_map_mul, charFun_gaussianReal]
  congr 1
  have hq : t ⬝ᵥ (Matrix.of fun j l => v j * v l) *ᵥ t = ⟪v, t⟫ ^ 2 := by
    simp only [dotProduct, mulVec, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum, sq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hq]
  simp

/-! ### The covariance of the Kac limit -/

section KacGaussian

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- The covariance of the Donsker limit plus the rank-one term of `ξ P` is the Kac covariance:
`cov(f(X₀), g(X₀)) + Pf Pg = P(fg)`. -/
theorem empiricalCovMatrix_canonSample_add_mul_integral {k : ℕ} {f : Fin k → 𝒳 → ℝ}
    (hfm : ∀ j, Measurable (f j)) (hf2 : ∀ j, MemLp (f j) 2 P) (j l : Fin k) :
    empiricalCovMatrix (canonLaw P) canonSample f j l +
        (∫ z, f j z ∂P) * ∫ z, f l z ∂P = ∫ z, f j z * f l z ∂P := by
  simp only [empiricalCovMatrix, Matrix.of_apply]
  rw [covariance_eq_sub (memLp_comp_canonSample (hfm j) (hf2 j))
    (memLp_comp_canonSample (hfm l) (hf2 l)),
    integral_eq_integral_canonSample (hfm j), integral_eq_integral_canonSample (hfm l),
    integral_eq_integral_canonSample (f := fun z => f j z * f l z) ((hfm j).mul (hfm l))]
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

/-- **The marginals of the Kac limit** (p. 490): if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` for a class of
measurable functions in `L₂(P)`, and the marginals of `ν'` are those of `𝔾 + ξ P` for
independent `𝔾 ∼ ν` and `ξ ∼ N(0, 1)` (the conclusion of `exists_weakConv_kacProcLInf`), then
`ν'` has centered Gaussian marginals with covariance `P(fg)`: the law of
`(z(f₁), …, z(f_k))` under `ν'` is `N(0, (P fⱼ f_l)_{j,l})`. That is, the Kac limit is a
`P`-Brownian motion. -/
theorem map_coordVec_eq_multivariateGaussian_of_kac (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|))
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {ν ν' : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    (hmarg : ∀ k (c : Fin k → 𝓕), ν'.map (coordVec c) =
      ν.map (coordVec c) ∗
        (gaussianReal 0 1).map (fun r : ℝ => r • coordVec c (meanLInfOf P hP)))
    {k : ℕ} (c : Fin k → 𝓕) :
    ν'.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => ∫ z, (c j : 𝒳 → ℝ) z * (c l : 𝒳 → ℝ) z ∂P) := by
  have hcm : ∀ j, Measurable (c j : 𝒳 → ℝ) := fun j => hFm _ (c j).2
  have hc2 : ∀ j, MemLp (c j : 𝒳 → ℝ) 2 P := fun j => hf2 _ (c j).2
  have hG := (hw.map (continuous_coordVec c)).unique
    (weakConv_coordVec_empProcLInfOf hB hFm hf2 c)
  have hS := posSemidef_empiricalCovMatrix (μ := canonLaw P) (X := canonSample)
    (f := fun j => (c j : 𝒳 → ℝ)) fun j => memLp_comp_canonSample (hcm j) (hc2 j)
  set v := coordVec c (meanLInfOf P hP) with hvdef
  have hv : (Matrix.of fun j l => v j * v l).PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star (fun j => v j)
    convert h using 1
    ext j l
    simp [vecMulVec]
  have h := multivariateGaussian_map_smul_conv hS hv 1 1
  simp only [one_smul, one_pow, Measure.map_id'] at h
  rw [hmarg, hG, gaussianReal_map_smul_eq_multivariateGaussian, h]
  congr 1
  ext j l
  simp only [Matrix.add_apply, Matrix.of_apply, hvdef, coordVec, PiLp.toLp_apply,
    meanLInfOf_apply]
  exact empiricalCovMatrix_canonSample_add_mul_integral hcm hc2 j l

/-- **Theorem 3.6.6, "Donsker ⇒ Kac", with the limit identified** (pp. 490–491): under the
hypotheses of `exists_weakConv_kacProcLInf`, with the members of `𝓕` in `L₂(P)` (in place of
integrable), the Kac process `𝐙ₙ = n^{−1/2}(𝐍ₙ − nP)` converges weakly in `ℓ^∞(𝓕)` to a tight
Borel law whose marginals are centered Gaussian with covariance `E 𝐙(f) 𝐙(g) = P(fg)`: the
`P`-Brownian motion of p. 490. -/
theorem exists_weakConv_kacProcLInf_multivariateGaussian [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hB : IsPointwiseCenteredBounded P 𝓕)
    (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, piSumOuterMean P
      (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m)) :
    ∃ ν' : Measure (LInf 𝓕), IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
        (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν' ∧
      ∀ k (c : Fin k → 𝓕), ν'.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => ∫ z, (c j : 𝒳 → ℝ) z * (c l : 𝒳 → ℝ) z ∂P) := by
  obtain ⟨ν', hν', htν', hw', hmarg⟩ := exists_weakConv_kacProcLInf P hFm
    (fun f hf => (hf2 f hf).integrable one_le_two) hB hP ht hw hC0 hC
  exact ⟨ν', hν', htν', hw', fun k c =>
    map_coordVec_eq_multivariateGaussian_of_kac hB hP hFm hf2 hw hmarg c⟩

/-- **Kac central limit theorem for `IsDonskerL2` classes with the limit identified**
(Theorem 3.6.6 and p. 490): a nonempty pointwise measurable class satisfying the library's
`L₂(P)` Donsker property with an integrable envelope is `P`-Kac, and the Kac limit is a tight
`P`-Brownian motion: its marginals are centered Gaussian with covariance `P(fg)`. Pointwise
measurability and the integrable envelope are the hypotheses of
`IsDonskerL2.kac_weakConv_of_integrable`. -/
theorem IsDonskerL2.kac_weakConv_multivariateGaussian [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ (hB : IsPointwiseCenteredBounded P 𝓕)
      (hP : BddAbove (range fun f : 𝓕 => |∫ z, (f : 𝒳 → ℝ) z ∂P|))
      (ν' : Measure (LInf 𝓕)), IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
        (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν' ∧
      ∀ k (c : Fin k → 𝓕), ν'.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => ∫ z, (c j : 𝒳 → ℝ) z * (c l : 𝒳 → ℝ) z ∂P) := by
  obtain ⟨hB, hP, ν, ν', hw, hν, -, hν', htν', hw', hmarg⟩ :=
    hD.kac_weakConv_of_integrable hpm hGi hG
  exact ⟨hB, hP, ν', hν', htν', hw', fun k c =>
    map_coordVec_eq_multivariateGaussian_of_kac hB hP (fun f hf => hpm.1 f hf) hD.1 hw hmarg c⟩

end KacGaussian

/-! ### Non-vacuity -/

/-- The identified Kac limit for all upper half-line indicators `{1_{[t, ∞)} : t ∈ ℝ}` under any
law `P` on `ℝ`: the Kac process converges to a tight law whose marginal at
`(1_{[t₁, ∞)}, …, 1_{[t_k, ∞)})` is `N(0, (P[max(tⱼ, t_l), ∞))_{j,l})`; for `k = 1` this is the
nondegenerate `N(0, P[t, ∞))` whenever `P[t, ∞) > 0`. -/
theorem kac_weakConv_multivariateGaussian_realHalfLineClass (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    haveI : Nonempty realHalfLineClass := ⟨⟨_, 0, rfl⟩⟩
    ∃ (hB : IsPointwiseCenteredBounded P realHalfLineClass)
      (hP : BddAbove (range fun f : realHalfLineClass => |∫ z, (f : ℝ → ℝ) z ∂P|))
      (ν' : Measure (LInf realHalfLineClass)), IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf realHalfLineClass), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun n : ℕ => (canonLaw P).prod (poissonMeasure (n : ℝ≥0)))
        (fun n p => kacProcLInf P hB hP n p.2 p.1) atTop ν' ∧
      ∀ k (c : Fin k → realHalfLineClass), ν'.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => ∫ z, (c j : ℝ → ℝ) z * (c l : ℝ → ℝ) z ∂P) := by
  have : Nonempty realHalfLineClass := ⟨⟨_, 0, rfl⟩⟩
  obtain ⟨hB, hP, ν', hν', htν', hw', hmarg⟩ :=
    IsDonskerL2.kac_weakConv_multivariateGaussian (isDonskerL2_realHalfLineClass P)
      isPointwiseMeasurable_realHalfLineClass (G := fun _ => 1) (integrable_const 1) (by
        rintro _ ⟨t, rfl⟩ z
        by_cases h : z ∈ Ici t <;> simp [Set.indicator, h])
  exact ⟨hB, hP, ν', hν', htν', hw', hmarg⟩

end EmpiricalProcess
