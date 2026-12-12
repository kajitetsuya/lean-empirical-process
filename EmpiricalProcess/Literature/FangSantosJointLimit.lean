/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosQMD
import EmpiricalProcess.Statistics.ConvolutionIID
import EmpiricalProcess.Statistics.ConvolutionLimitPointsGeneral
import EmpiricalProcess.Weak.ProductMeasurability
import EmpiricalProcess.Weak.Prohorov

/-!
# Fang and Santos (2019): the joint limit `hjoint` in a Banach space, the converse of `hcov`,
non-centred limits and multi-parameter local alternatives

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Section 3.4: the path (29) and Assumption 5 (p. 393), Lemma 3.1 and display
(30) (p. 394). The local laws are `P_{λ/√n}ⁿ` for an i.i.d. sample from a path `t ↦ Pₜ`
differentiable in quadratic mean at `0` with score `g` (`DifferentiableInQuadraticMeanPath`);
`𝔾ₙ f = n^{-1/2} ∑ (f(Yᵢ) − Pf)` is the empirical process (`empProc`). The Lean variable `c` is
the paper's local parameter `λ`.

`EmpiricalProcess.Literature.FangSantosQMD` derives contiguity and Assumption 5 (ii) along (29)
from the joint weak convergence `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ N` under `Pⁿ` (`hjoint`), for a centred
Gaussian `N` (`hcent`) satisfying the covariance condition `λ Cov(b(G₀), Z) = b(θ')`, `b ∈ D*`
(`hcov`). This file derives `hjoint` for a general estimator, proves that `hcov` is also
necessary, removes `hcent`, and treats local alternatives in multi-parameter models.

## Main results

* `weakConv_prod_empProc_of_forall_dual`: **the joint central limit theorem `hjoint` in any
  Banach space `D`.** If `Xₙ ⇝ L` under `Pⁿ` with `L` tight, and `Xₙ` is weakly asymptotically
  linear (for each `b ∈ D*` there is a measurable `ψ_b ∈ L₂(P)` with
  `b(Xₙ) = 𝔾ₙ ψ_b + o_{P*}(1)`), then for every measurable `g ∈ L₂(P)`, `(Xₙ, 𝔾ₙ g) ⇝ N` with `N`
  a tight centred Gaussian law on `D × ℝ`, first marginal `L`, second marginal `N(0, Var_P g)`
  and `Cov_N(b(x), z) = cov_P[ψ_b, g]`. `D` need not be separable, and the `Xₙ` need not be
  measurable.
* `weakConv_local_iff_of_qmdPath`: for a Gaussian joint limit `N` (**centred or not**) in a
  separable Banach space, Assumption 5 (ii) along (29) holds **iff** `hcov` holds (the converse
  of `hcov`, and `hcent` removed). `map_sub_leCamLaw_eq_of_isGaussian` computes the local limit
  law `G₀ + K − θ'` for any `K` representing `λ Cov(b(G₀), Z)`, and
  `covariance_fst_snd_eq_integral` gives such a `K` as a Bochner integral.
* `weakConv_local_of_qmdPath_of_forall_dual`: for a weakly asymptotically linear estimator in a
  separable Banach space, `L` is centred Gaussian, the local laws are contiguous, and
  Assumption 5 (ii) holds iff `λ P[ψ_b g] = b(θ')` for every `b ∈ D*` (the pathwise derivative
  condition). `HadamardDirDiff.weakConv_local_of_qmdPath_of_forall_dual` is Lemma 3.1 (display
  (30)) for such estimators.
* `weakConv_local_of_dqmAt_of_forall_dual`: **multi-parameter local alternatives.** For a model
  `θ ↦ P_θ` on a real normed space `E` (for instance `ℝ^k`) differentiable in quadratic mean at
  `θ₀` (`DifferentiableInQuadraticMeanAt`), contiguity of `P_{θ₀ + h/√n}ⁿ` and the equivalence of
  Assumption 5 (ii) with `P_{θ₀}[ψ_b ℓ̇(h)] = b(κ'(h))`, for every direction `h ∈ E`.
  `DifferentiableInQuadraticMeanAt.comp_strongDual`: a model through `v ∈ E*` inherits
  differentiability in quadratic mean.
* Non-vacuity, in the normal location model with the sample mean `ȳ` (`ψ_b(x) = b(1) x`): the
  joint limit (`D = ℝ`); Assumption 5 (ii) for the target `λ/√n`; its failure for the constant
  target `0` (the converse at work); and, in the two-parameter model
  `θ ↦ N(θ₁ + θ₂, 1)` on `ℝ²` (`differentiableInQuadraticMeanAt_gaussianReal_fstAddSndDual`),
  regularity along every `h ∈ ℝ²` for the target `θ₁ + θ₂` and its failure for the target `θ₁`
  along `h = (0, 1)`.

## Literature inputs

None: no literature result enters as a hypothesis. The steps used (Prohorov's theorem for
arbitrary maps, Lemmas 1.3.8, 1.4.3 and 1.4.4 of van der Vaart and Wellner (2023), uniqueness of
tight laws on a Banach space through characteristic functionals, Le Cam's third lemma, the
one-dimensional central limit theorem and Fernique's theorem) are proved in the library or in
Mathlib.

## Relation to the paper and deviations

* The paper's Assumption 5 (ii) is a hypothesis on the local laws, and the paper states no
  covariance condition. Here it is derived, and characterized, from hypotheses under `Pⁿ`:
  weak convergence of `r_n(θ̂_n − θ₀)` to a tight `G₀` (Assumption 2 (i) and the tightness part
  of 2 (ii); the support condition and `r_n → ∞` are not used) and weak asymptotic linearity.
  Asymptotic linearity `r_n(θ̂_n − θ₀) = 𝔾ₙ ψ + o_{P*}(1)` with a Bochner integrable
  `ψ : 𝒳 → D`, `‖ψ‖ ∈ L₂(P)`, implies weak asymptotic linearity with `ψ_b = b ∘ ψ`; weak
  asymptotic linearity is a hypothesis on every `b ∈ D*`. For estimators linear in the
  empirical process of a Donsker class, valued in a nonseparable space such as `ℓ^∞(𝓕)`, the
  route of `Literature/FangSantosDonsker.lean` applies instead.
* The equivalence results and the Lemma 3.1 form assume `D` separable and complete, as does
  `Literature/FangSantosQMD.lean`; the joint limit theorem does not.
* As in `Literature/FangSantosQMD.lean`, `θ_n` is an arbitrary deterministic sequence with
  `r_n(θ_n − θ₀) → θ'`; there is no estimand map on the model.
* The paper's paths are one-dimensional. A multi-parameter local alternative `P_{θ₀ + h/√n}` is
  reduced to the path `t ↦ P_{θ₀ + th}` at `λ = 1` (`DifferentiableInQuadraticMeanAt.path`).

## Not formalized

* The equivalence of Assumption 5 (ii) with `hcov` for a Gaussian joint limit in a nonseparable
  `D` (Le Cam's law of a tight Gaussian law with a nonseparable range); in that case
  `HadamardDirDiff.weakConv_local_of_qmdPath` of `Literature/FangSantosQMD.lean` gives Lemma 3.1
  with the limit expressed through Le Cam's law.
* Dependent data (Supplementary Appendix, Assumption S.1).
* A full-rank multi-parameter example: the two-parameter example has singular information.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section JointCLT

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

omit [IsProbabilityMeasure P] in
/-- `𝔾ₙ(f + a h) = 𝔾ₙ f + a 𝔾ₙ h` for integrable `f`, `h`. -/
theorem empProc_add_const_mul {f h : 𝒳 → ℝ} (hf : Integrable f P) (hh : Integrable h P)
    (a : ℝ) {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (fun x => f x + a * h x) y = empProc P f y + a * empProc P h y := by
  have e : (fun x => f x + a * h x) = f + fun x => a * h x := rfl
  rw [e, empProc_add P hf (hh.const_mul a), empProc_const_mul]

omit [MeasurableSpace D] [BorelSpace D] in
/-- A continuous linear functional on `D × ℝ` is `(x, z) ↦ b(x) + a z` with `b = ℓ ∘ inl` and
`a = ℓ(0, 1)`. -/
theorem strongDual_prod_apply (ℓ : StrongDual ℝ (D × ℝ)) (p : D × ℝ) :
    ℓ p = (ℓ.comp (ContinuousLinearMap.inl ℝ D ℝ)) p.1 + ℓ (0, 1) * p.2 := by
  have hp : p = (p.1, 0) + p.2 • ((0 : D), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The variance of a real function whose law is `N(0, v)`, `v ≥ 0`, is `v`. -/
theorem variance_eq_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {v : ℝ} (hv : 0 ≤ v)
    (h : μ.map f = gaussianReal 0 v.toNNReal) : Var[f; μ] = v := by
  have := variance_map (μ := μ) (X := id) measurable_id.aemeasurable hf.aemeasurable
  rw [h, variance_id_gaussianReal, Real.coe_toNNReal _ hv] at this
  exact this.symm

variable {X : ∀ n, (Fin n → 𝒳) → D} {g : 𝒳 → ℝ} {ψ : StrongDual ℝ D → 𝒳 → ℝ}

/-- **Identification of the limit points.** Let `b(Xₙ) = 𝔾ₙ ψ_b + o_{P*}(1)` under `Pⁿ` for
every `b ∈ D*`, with measurable `ψ_b ∈ L₂(P)`, and let `g ∈ L₂(P)` be measurable. If
`(Xₙ, 𝔾ₙ g) ⇝ ν` along an ultrafilter `U` finer than `atTop`, then for every `b ∈ D*` and
`a ∈ ℝ` the law of `b(x) + a z` under `ν` is `N(0, Var_P(ψ_b + a g))`. -/
theorem map_eq_gaussianReal_of_weakConv_prod_empProc (hgm : Measurable g) (hg2 : MemLp g 2 P)
    (hψm : ∀ b, Measurable (ψ b)) (hψ2 : ∀ b, MemLp (ψ b) 2 P)
    (hlin : ∀ b : StrongDual ℝ D, ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | ε < |b (X n y) - empProc P (ψ b) y|}) atTop (𝓝 0))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {ν : Measure (D × ℝ)}
    [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n y => (X n y, empProc P g y))
      U ν) (b : StrongDual ℝ D) (a : ℝ) :
    ν.map (fun p => b p.1 + a * p.2) =
      gaussianReal 0 (Var[fun x => ψ b x + a * g x; P]).toNNReal := by
  have hclt := weakConv_pi_empProc_gaussianReal (P := P) ((hψm b).add (hgm.const_mul a))
    ((hψ2 b).add (hg2.const_mul a))
  have hd : DistTendstoOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      (fun _ y => empProc P (fun x => ψ b x + a * g x) y)
      (fun n y => b (X n y) + a * empProc P g y) atTop := by
    intro ε hε
    refine (hlin b ε hε).congr fun n => ?_
    congr 1
    ext y
    simp only [mem_ofPred_eq, Real.dist_eq]
    rw [empProc_add_const_mul ((hψ2 b).integrable one_le_two) (hg2.integrable one_le_two)]
    rw [show empProc P (ψ b) y + a * empProc P g y - (b (X n y) + a * empProc P g y) =
      -(b (X n y) - empProc P (ψ b) y) by ring, abs_neg]
  have h1 := hclt.of_distTendstoOuterProb hd
  have h1U : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => b (X n y) + a * empProc P g y) U
      (gaussianReal 0 (Var[fun x => ψ b x + a * g x; P]).toNNReal) := fun f => (h1 f).mono_left hU
  have hc : Continuous fun p : D × ℝ => b p.1 + a * p.2 := by fun_prop
  have h2 := hν.map hc
  exact h2.unique h1U

/-- **The joint central limit theorem `hjoint` for an estimator in a Banach space.** Let `D` be
a Banach space and `Xₙ : 𝒳ⁿ → D` arbitrary maps (for instance `Xₙ = r_n(θ̂_n − θ₀)`) with
`Xₙ ⇝ L` under `Pⁿ` for a tight Borel law `L` (Assumption 2 (i) of Fang and Santos (2019) and
the tightness part of 2 (ii); the support condition and `r_n → ∞` are not used).
Suppose that `Xₙ` is weakly asymptotically linear: for every `b ∈ D*` there is a measurable
`ψ_b ∈ L₂(P)` with `b(Xₙ) = 𝔾ₙ ψ_b + o_{P*}(1)`, and let `g ∈ L₂(P)` be measurable (a score).
Then `(Xₙ, 𝔾ₙ g) ⇝ N` under `Pⁿ` for a tight centred Gaussian law `N` on `D × ℝ` with first
marginal `L` and `Cov_N(b(x), z) = cov_P[ψ_b, g]` for every `b ∈ D*`.

The proof: the pair is asymptotically tight and asymptotically measurable (Lemmas 1.3.8,
1.4.3 and 1.4.4 of van der Vaart and Wellner (2023)); along every ultrafilter it has a tight limit
point (Prohorov's theorem), whose image under each `(x, z) ↦ b(x) + a z` is identified by the
one-dimensional central limit theorem and Slutsky's lemma
(`map_eq_gaussianReal_of_weakConv_prod_empProc`); tight laws on a Banach space are determined by
their characteristic functionals (`ext_of_charFunDual_of_isTight`). No separability of `D` is
assumed. -/
theorem weakConv_prod_empProc_of_forall_dual [CompleteSpace D] {L : Measure D}
    [IsProbabilityMeasure L] (hX : WeakConv (fun n => Measure.pi fun _ : Fin n => P) X atTop L)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hgm : Measurable g) (hg2 : MemLp g 2 P)
    (hψm : ∀ b, Measurable (ψ b)) (hψ2 : ∀ b, MemLp (ψ b) 2 P)
    (hlin : ∀ b : StrongDual ℝ D, ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | ε < |b (X n y) - empProc P (ψ b) y|}) atTop (𝓝 0)) :
    ∃ N : Measure (D × ℝ), IsProbabilityMeasure N ∧ IsGaussian N ∧
      (∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0) ∧ N.map Prod.fst = L ∧
      N.map Prod.snd = gaussianReal 0 (Var[g; P]).toNNReal ∧
      (∀ b : StrongDual ℝ D, cov[fun p => b p.1, Prod.snd; N] = cov[ψ b, g; P]) ∧
      IsTightMeasureSet {N} ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n y => (X n y, empProc P g y))
        atTop N := by
  set μ : ∀ n : ℕ, Measure (Fin n → 𝒳) := fun n => Measure.pi fun _ : Fin n => P with hμ
  have hY := weakConv_pi_empProc_gaussianReal (P := P) hgm hg2
  have hXt := hX.asymptoticallyTight_of_isTight hL
  have hYt := hY.asymptoticallyTight_of_isTight (isTight_of_polishSpace _)
  have hpt := asymptoticallyTight_prod_iff.1 ⟨hXt, hYt⟩
  have hpm := AsymptoticallyMeasurable.prod hXt hYt hX.asymptoticallyMeasurable
    hY.asymptoticallyMeasurable
  obtain ⟨N, hNp, hNt, hN⟩ := exists_weakConv_of_ultrafilter hpt hpm (Ultrafilter.of atTop)
    (Ultrafilter.of_le atTop)
  -- the characteristic functional of every limit point
  have hchar : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ ν : Measure (D × ℝ),
      IsProbabilityMeasure ν → WeakConv μ (fun n y => (X n y, empProc P g y)) U ν →
      ∀ ℓ : StrongDual ℝ (D × ℝ), ν.map ℓ = gaussianReal 0
        (Var[fun x => ψ (ℓ.comp (ContinuousLinearMap.inl ℝ D ℝ)) x + ℓ (0, 1) * g x;
          P]).toNNReal := by
    intro U hU ν hν hc ℓ
    rw [← map_eq_gaussianReal_of_weakConv_prod_empProc hgm hg2 hψm hψ2 hlin hU hc]
    congr 1
    funext p
    exact strongDual_prod_apply ℓ p
  have hconv : WeakConv μ (fun n y => (X n y, empProc P g y)) atTop N := by
    refine weakConv_of_forall_ultrafilter_eq hpt hpm fun U hU ν hν hνt hc => ?_
    refine ext_of_charFunDual_of_isTight (isTightMeasureSet_singleton_of_le hνt)
      (isTightMeasureSet_singleton_of_le hNt) (funext fun ℓ => ?_)
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hchar U hU ν hν hc ℓ,
      hchar _ (Ultrafilter.of_le atTop) N hNp hN ℓ]
  have hmap := hchar _ (Ultrafilter.of_le atTop) N hNp hN
  have hGauss : IsGaussian N :=
    isGaussian_of_map_eq_gaussianReal fun ℓ => ⟨_, _, hmap ℓ⟩
  have hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0 := by
    intro ℓ
    have := integral_map (μ := N) (f := fun x : ℝ => x) ℓ.continuous.measurable.aemeasurable
      aestronglyMeasurable_id
    rw [← this, hmap ℓ, integral_id_gaussianReal]
  have hfst : N.map Prod.fst = L :=
    ((hconv.map continuous_fst).unique hX)
  have hsnd : N.map Prod.snd = gaussianReal 0 (Var[g; P]).toNNReal :=
    ((hconv.map continuous_snd).unique hY)
  -- the law of `b(x) + a z` under `N`
  have hba : ∀ (b : StrongDual ℝ D) (a : ℝ), N.map (fun p => b p.1 + a * p.2) =
      gaussianReal 0 (Var[fun x => ψ b x + a * g x; P]).toNNReal :=
    map_eq_gaussianReal_of_weakConv_prod_empProc hgm hg2 hψm hψ2 hlin
      (Ultrafilter.of_le atTop) hN
  have hcov : ∀ b : StrongDual ℝ D, cov[fun p => b p.1, Prod.snd; N] = cov[ψ b, g; P] := by
    intro b
    have hXN : MemLp (fun p : D × ℝ => b p.1) 2 N :=
      IsGaussian.memLp_dual N (b.comp (ContinuousLinearMap.fst ℝ D ℝ)) 2 (by simp)
    have hZN : MemLp (fun p : D × ℝ => p.2) 2 N :=
      IsGaussian.memLp_dual N (ContinuousLinearMap.snd ℝ D ℝ) 2 (by simp)
    have h1 : Var[fun p : D × ℝ => b p.1 + p.2; N] =
        Var[fun x => ψ b x + g x; P] := by
      refine variance_eq_of_map_eq_gaussianReal (by fun_prop) (variance_nonneg _ _) ?_
      simpa using hba b 1
    have h0 : Var[fun p : D × ℝ => b p.1; N] = Var[ψ b; P] := by
      refine variance_eq_of_map_eq_gaussianReal (by fun_prop) (variance_nonneg _ _) ?_
      simpa using hba b 0
    have h2 : Var[fun p : D × ℝ => p.2; N] = Var[g; P] :=
      variance_eq_of_map_eq_gaussianReal measurable_snd (variance_nonneg _ _) hsnd
    rw [variance_fun_add hXN hZN, h0, h2,
      variance_fun_add (hψ2 b) hg2] at h1
    have : cov[fun p : D × ℝ => b p.1, fun p => p.2; N] = cov[ψ b, g; P] := by linarith
    exact this
  exact ⟨N, hNp, hGauss, hcent, hfst, hsnd, hcov, isTightMeasureSet_singleton_of_le hNt, hconv⟩

end JointCLT

section Shift

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- **The Cameron–Martin shift of a centred Gaussian pair.** For a centred Gaussian law `N` on
`D × ℝ`, `D` a separable Banach space, the Bochner integral `K = E[Z X]`, `(X, Z) ∼ N`, exists
(Fernique's theorem) and represents the covariances: `Cov(b(X), Z) = b(K)` for `b ∈ D*`. -/
theorem covariance_fst_snd_eq_integral [SecondCountableTopology D] [CompleteSpace D]
    (N : Measure (D × ℝ)) [IsGaussian N]
    (hcent : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N = 0) (b : StrongDual ℝ D) :
    cov[fun p => b p.1, Prod.snd; N] = b (∫ p, p.2 • p.1 ∂N) := by
  have h2 : Integrable (fun p : D × ℝ => ‖p‖ ^ 2) N :=
    (IsGaussian.memLp_two_id (μ := N)).integrable_norm_pow (by norm_num)
  have hint : Integrable (fun p : D × ℝ => p.2 • p.1) N := by
    refine h2.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs, sq]
    exact mul_le_mul (norm_snd_le p) (norm_fst_le p) (norm_nonneg _) (norm_nonneg _)
  rw [← ContinuousLinearMap.integral_comp_comm b hint]
  have e1 : ∫ p, b p.1 ∂N = 0 := hcent (b.comp (ContinuousLinearMap.fst ℝ D ℝ))
  have e2 : ∫ p, p.2 ∂N = 0 := hcent (ContinuousLinearMap.snd ℝ D ℝ)
  rw [covariance, e1, e2]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [mul_comm]

/-- If the first marginal of a Gaussian law `N` on `D × ℝ` is invariant under the translation by
`d`, then `b(d) = 0` for every `b ∈ D*` (compare the means). -/
theorem apply_eq_zero_of_map_add_eq (N : Measure (D × ℝ)) [IsGaussian N] {d : D}
    (h : N.map (fun p => p.1 + d) = N.map Prod.fst) (b : StrongDual ℝ D) : b d = 0 := by
  have hb : Integrable (fun p : D × ℝ => b p.1) N :=
    IsGaussian.integrable_dual N (b.comp (ContinuousLinearMap.fst ℝ D ℝ))
  have h1 : ∫ x, b x ∂(N.map fun p => p.1 + d) = ∫ x, b x ∂(N.map Prod.fst) := by rw [h]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at h1
  simp only [map_add] at h1
  rw [integral_add hb (integrable_const _), integral_const] at h1
  simpa using h1

omit [NormedSpace ℝ D] in
/-- Le Cam's law commutes with a translation of the first coordinate:
`leCamLaw (M ∘ (· + m)⁻¹) = leCamLaw M ∘ (· + m₁)⁻¹` when `m₂ = 0`. -/
theorem leCamLaw_map_add_const (M : Measure (D × ℝ)) {m : D × ℝ} (hm : m.2 = 0) :
    leCamLaw (M.map fun p => p + m) = (leCamLaw M).map fun x => x + m.1 := by
  ext B hB
  rw [leCamLaw_apply _ hB, Measure.map_apply (measurable_add_const m.1) hB,
    leCamLaw_apply _ (measurable_add_const m.1 hB),
    setLIntegral_map (measurable_fst hB) (by fun_prop) (measurable_add_const m)]
  simp only [Prod.snd_add, hm, add_zero]
  rfl

end Shift

section ConverseQMD

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] [CompleteSpace D]

/-- The centred version `N ∘ (· − EN)⁻¹` of a Gaussian law `N` on a separable Banach space has
mean zero under every `ℓ ∈ F*`: `∫ ℓ(p − EN) dN(p) = 0`. -/
theorem integral_map_sub_integral_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]
    (N : Measure F) [IsGaussian N] (ℓ : StrongDual ℝ F) :
    ∫ p, ℓ p ∂(N.map fun p => p - ∫ q, q ∂N) = 0 := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [map_sub]
  rw [integral_sub (IsGaussian.integrable_dual N ℓ) (integrable_const _), integral_const,
    IsGaussian.integral_dual (μ := N) ℓ]
  simp

omit [CompleteSpace D] in
/-- Covariances are unchanged by centring. -/
theorem covariance_map_sub_integral (N : Measure (D × ℝ)) [IsGaussian N] (b : StrongDual ℝ D) :
    cov[fun p => b p.1, Prod.snd; N.map fun p => p - ∫ q, q ∂N] =
      cov[fun p => b p.1, Prod.snd; N] := by
  rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  have e1 : ((fun p : D × ℝ => b p.1) ∘ fun p => p - ∫ q, q ∂N) =
      fun p => b p.1 + (-b (∫ q, q ∂N).1) := by
    funext p; simp [sub_eq_add_neg]
  have e2 : (Prod.snd ∘ fun p : D × ℝ => p - ∫ q, q ∂N) =
      fun p => p.2 + (-(∫ q, q ∂N).2) := by
    funext p; simp [sub_eq_add_neg]
  have hb : Integrable (fun p : D × ℝ => b p.1) N :=
    IsGaussian.integrable_dual N (b.comp (ContinuousLinearMap.fst ℝ D ℝ))
  have hz : Integrable (fun p : D × ℝ => p.2) N :=
    IsGaussian.integrable_dual N (ContinuousLinearMap.snd ℝ D ℝ)
  rw [e1, e2, covariance_add_const_left hb, covariance_add_const_right hz]

/-- **The local limit law along the path (29) for a Gaussian joint limit, centred or not.** Let
`(Xₙ, 𝔾ₙ g) ⇝ (G₀, Z) ∼ N` under `Pⁿ` with `N` Gaussian on `D × ℝ` (any mean), `D` a separable
Banach space, and let `K ∈ D` satisfy `λ Cov(b(G₀), Z) = b(K)` for `b ∈ D*`. Then Le Cam's law
of the joint limit of the statistic and the likelihood ratio `dP_{λ/√n}ⁿ/dPⁿ`, shifted by `−θ'`,
is the law of `G₀ + K − θ'`. -/
theorem map_sub_leCamLaw_eq_of_isGaussian (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (c : ℝ) {X : ∀ n, (Fin n → 𝒳) → D}
    (N : Measure (D × ℝ)) [IsGaussian N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (X n y, empProc P g y)) atTop N) {K θ' : D}
    (hK : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b K) :
    (leCamLaw ((N.map (scaleSnd c)).map (logNormalTilt Var[Prod.snd; N.map (scaleSnd c)]))).map
        (fun h => h - θ') = N.map fun p => p.1 + (K - θ') := by
  set m : D × ℝ := ∫ p, p ∂N with hmdef
  have hm2 : m.2 = 0 := by
    have h1 : m.2 = ∫ p, p.2 ∂N :=
      ((ContinuousLinearMap.snd ℝ D ℝ).integral_comp_comm IsGaussian.integrable_id).symm
    have h2 := integral_map (μ := N) (f := fun x : ℝ => x) measurable_snd.aemeasurable
      aestronglyMeasurable_id
    rw [h1, ← h2, hpath.map_snd_eq hgm hjoint, integral_id_gaussianReal]
  set N₀ := N.map fun p => p - m with hN₀
  have hcent₀ : ∀ ℓ : StrongDual ℝ (D × ℝ), ∫ p, ℓ p ∂N₀ = 0 :=
    integral_map_sub_integral_eq_zero N
  have hN : N = N₀.map fun p => p + m := by
    rw [hN₀, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have hsm : ∀ p : D × ℝ, scaleSnd c (p + m) = scaleSnd c p + m := by
    intro p
    ext <;> simp [scaleSnd_apply, hm2]
  set N₀' := N₀.map (scaleSnd c) with hN₀'
  have hN' : N.map (scaleSnd c) = N₀'.map fun p => p + m := by
    rw [hN, hN₀', Measure.map_map (scaleSnd c).continuous.measurable (by fun_prop),
      Measure.map_map (by fun_prop) (scaleSnd c).continuous.measurable]
    congr 1
    funext p
    exact hsm p
  have hvar : Var[Prod.snd; N.map (scaleSnd c)] = Var[Prod.snd; N₀'] := by
    rw [hN', variance_map measurable_snd.aemeasurable (by fun_prop)]
    congr 1
    funext p
    simp [hm2]
  have hcov₀ : ∀ b : StrongDual ℝ D, cov[fun p => b p.1, Prod.snd; N₀'] = b K := by
    intro b
    rw [hN₀', covariance_map_scaleSnd, ← hK b, hN₀, covariance_map_sub_integral]
  have hcent₀' := integral_map_scaleSnd hcent₀ c
  have hlaw := leCamLaw_map_logNormalTilt_eq N₀' hcent₀' hcov₀
  have htilt : (N.map (scaleSnd c)).map (logNormalTilt Var[Prod.snd; N₀']) =
      (N₀'.map (logNormalTilt Var[Prod.snd; N₀'])).map fun p => p + m := by
    rw [hN', Measure.map_map (continuous_logNormalTilt _).measurable (by fun_prop),
      Measure.map_map (by fun_prop) (continuous_logNormalTilt _).measurable]
    congr 1
    funext p
    ext <;> simp [logNormalTilt, hm2]
  rw [hvar, htilt, leCamLaw_map_add_const _ hm2, hlaw, hN₀', map_fst_map_scaleSnd, hN₀,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.fst_sub]
  abel

/-- **Assumption 5 (ii) along the path (29) is equivalent to the covariance condition, for any
Gaussian joint limit.** Let `t ↦ Pₜ` be differentiable in quadratic mean at `0` with measurable
score `g` and `P₀ = P`, `D` a separable Banach space, `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ (G₀, Z) ∼ N`
under `Pⁿ` with `N` Gaussian (not necessarily centred), and `r_n(θ_n − θ₀) → θ'`. Then
`r_n(θ̂_n − θ_n) ⇝ G₀` under `P_{λ/√n}ⁿ` (Assumption 5 (ii) of Fang and Santos (2019)) iff
`λ Cov(b(G₀), Z) = b(θ')` for every `b ∈ D*`.

The "if" direction is Le Cam's third lemma (`map_sub_leCamLaw_eq_of_isGaussian` with `K = θ'`).
For the converse, the shift `K = λ E[(Z − EZ)(G₀ − EG₀)]` (`covariance_fst_snd_eq_integral`)
gives the local limit `G₀ + K − θ'`; weak limits are unique, and comparing means gives
`b(K) = b(θ')`. -/
theorem weakConv_local_iff_of_qmdPath (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ) {r : ℕ → ℝ}
    {θ₀ θ' : D} {θs : ℕ → D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (N : Measure (D × ℝ)) [IsGaussian N]
    (hjoint : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop N) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (fun n y => r n • (θh n y - θs n)) atTop (N.map Prod.fst) ↔
      ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b θ' := by
  have hM := hpath.weakConv_prod_likelihoodRatio_logNormalTilt hgm hP0 c hjoint
  have h1 := ((hpath.contiguous hgm hP0 c).weakConv_local hlim hM).2
  constructor
  · intro hloc b
    set N₀ := N.map fun p => p - ∫ q, q ∂N with hN₀
    set K : D := c • ∫ p, p.2 • p.1 ∂N₀ with hKdef
    have hK : ∀ b : StrongDual ℝ D, c * cov[fun p => b p.1, Prod.snd; N] = b K := by
      intro b
      rw [hKdef, map_smul, smul_eq_mul, ← covariance_fst_snd_eq_integral N₀
        (integral_map_sub_integral_eq_zero N) b, hN₀, covariance_map_sub_integral]
    rw [map_sub_leCamLaw_eq_of_isGaussian hgm hpath c N hjoint hK] at h1
    have h0 := apply_eq_zero_of_map_add_eq N (h1.unique hloc) b
    rw [map_sub] at h0
    rw [hK b]
    linarith
  · intro hcov
    rw [map_sub_leCamLaw_eq_of_isGaussian hgm hpath c N hjoint hcov, sub_self] at h1
    simpa using h1

end ConverseQMD

section AsymptoticallyLinear

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pt : ℝ → Measure 𝒳} [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] [CompleteSpace D]

/-- **Assumption 5 (ii) along the path (29) for a weakly asymptotically linear estimator in a
separable Banach space.** Let `t ↦ Pₜ` be differentiable in quadratic mean at `0` with measurable
score `g` and `P₀ = P`, let `r_n(θ̂_n − θ₀) ⇝ L` under `Pⁿ`, and let `θ̂_n` be weakly
asymptotically linear: `b(r_n(θ̂_n − θ₀)) = 𝔾ₙ ψ_b + o_{P*}(1)` for every `b ∈ D*`, with
measurable `ψ_b ∈ L₂(P)`. Then `L` is a centred Gaussian law, the local laws `P_{λ/√n}ⁿ` are
contiguous to `Pⁿ`, and, for `θ_n` with `r_n(θ_n − θ₀) → θ'`, Assumption 5 (ii)
(`r_n(θ̂_n − θ_n) ⇝ L` under `P_{λ/√n}ⁿ`) holds iff `λ P[ψ_b g] = b(θ')` for every `b ∈ D*`
(the pathwise-derivative condition; `cov_P[ψ_b, g] = P[ψ_b g]` since `Pg = 0`). Every hypothesis
of `weakConv_local_of_qmdPath` (`hjoint`, Gaussianity, `hcent`, `hcov`) is derived. -/
theorem weakConv_local_of_qmdPath_of_forall_dual (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P) (c : ℝ) {r : ℕ → ℝ}
    {θ₀ θ' : D} {θs : ℕ → D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} {L : Measure D} [IsProbabilityMeasure L]
    (hX : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => r n • (θh n y - θ₀)) atTop L)
    {ψ : StrongDual ℝ D → 𝒳 → ℝ} (hψm : ∀ b, Measurable (ψ b)) (hψ2 : ∀ b, MemLp (ψ b) 2 P)
    (hlin : ∀ b : StrongDual ℝ D, ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | ε < |b (r n • (θh n y - θ₀)) - empProc P (ψ b) y|})
      atTop (𝓝 0)) :
    IsGaussian L ∧ (∀ b : StrongDual ℝ D, ∫ x, b x ∂L = 0) ∧
      Contiguous (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
      (WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
          (fun n y => r n • (θh n y - θs n)) atTop L ↔
        ∀ b : StrongDual ℝ D, c * cov[ψ b, g; P] = b θ') := by
  obtain ⟨N, hNp, hNG, hcent, hfst, -, hcov, -, hjoint⟩ :=
    weakConv_prod_empProc_of_forall_dual hX (isTight_of_polishSpace L) hgm
      (hpath.memLp_two hgm) hψm hψ2 hlin
  have hfst' : N.map (ContinuousLinearMap.fst ℝ D ℝ) = L := hfst
  refine ⟨?_, fun b => ?_, hpath.contiguous hgm hP0 c, ?_⟩
  · rw [← hfst']
    infer_instance
  · rw [← hfst, integral_map measurable_fst.aemeasurable (by fun_prop)]
    exact hcent (b.comp (ContinuousLinearMap.fst ℝ D ℝ))
  · rw [← hfst, weakConv_local_iff_of_qmdPath hgm hpath hP0 c hlim N hjoint]
    simp_rw [hcov]

/-- **Lemma 3.1 of Fang and Santos (2019) along the path (29) for a weakly asymptotically linear
estimator** (p. 394, display (30)). Under the hypotheses of
`weakConv_local_of_qmdPath_of_forall_dual` with the pathwise-derivative condition
`λ P[ψ_b g] = b(θ')` (`hreg`), and with `θ_n ∈ D_φ`, `θ' ∈ D₀`, `r_n → ∞`, `θ̂_n ∈ D_φ` and the
null limit `L` concentrated on compacts inside `D₀` (Assumption 5 (iii)), under the local laws
`P_{λ/√n}ⁿ`, `r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(G₀ + θ') − φ'(θ')` with `G₀ ∼ L`.

Deviation (inherited from `HadamardDirDiff.weakConv_local_of_qmdPath_of_isGaussian`): the
derivative `φ'` is assumed continuous on all of `D` (`hφ'`); the paper's Assumption 1 requires
continuity only on `D₀`. -/
theorem HadamardDirDiff.weakConv_local_of_qmdPath_of_forall_dual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {φ : D → E}
    {Dφ : Set D} {D₀ : Set D} {φ' : D → E} {θ₀ : D} (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hgm : Measurable g) (hpath : DifferentiableInQuadraticMeanPath P Pt g)
    (hP0 : Pt 0 = P) (c : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, (Fin n → 𝒳) → D} (hθh : ∀ n y, θh n y ∈ Dφ) {L : Measure D}
    [IsProbabilityMeasure L]
    (hX : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => r n • (θh n y - θ₀)) atTop L)
    (hcpt0 : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {ψ : StrongDual ℝ D → 𝒳 → ℝ} (hψm : ∀ b, Measurable (ψ b)) (hψ2 : ∀ b, MemLp (ψ b) 2 P)
    (hlin : ∀ b : StrongDual ℝ D, ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | ε < |b (r n • (θh n y - θ₀)) - empProc P (ψ b) y|})
      atTop (𝓝 0))
    (hreg : ∀ b : StrongDual ℝ D, c * cov[ψ b, g; P] = b θ') :
    WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
      (fun n y => r n • (φ (θh n y) - φ (θs n))) atTop (L.map fun h => φ' (h + θ') - φ' θ') := by
  obtain ⟨N, hNp, hNG, hcent, hfst, -, hcov, -, hjoint⟩ :=
    weakConv_prod_empProc_of_forall_dual hX (isTight_of_polishSpace L) hgm
      (hpath.memLp_two hgm) hψm hψ2 hlin
  subst hfst
  exact hφ.weakConv_local_of_qmdPath_of_isGaussian hφ' hgm hpath hP0 c hr hθs hθ' hlim hθh N
    hcent (fun b => by rw [hcov b, hreg b]) hjoint hcpt0

end AsymptoticallyLinear

section Parametric

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Pθ : E → Measure 𝒳} [∀ θ, IsProbabilityMeasure (Pθ θ)] {θ₀ : E} {score : E →ₗ[ℝ] 𝒳 → ℝ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] [CompleteSpace D]

/-- **Local analysis of Fang and Santos (2019) in a multi-parameter model.** Let `θ ↦ P_θ`, with
`θ` in a real normed space `E` (for instance `ℝ^k`), be differentiable in quadratic mean at `θ₀`
with measurable scores `ℓ̇(h)` linear in `h` (`DifferentiableInQuadraticMeanAt`), and let the
estimator be as in `weakConv_local_of_qmdPath_of_forall_dual` under `P_{θ₀}ⁿ`. For every local
direction `h ∈ E`, the local laws `P_{θ₀ + h/√n}ⁿ` are contiguous to `P_{θ₀}ⁿ`, and, for targets
`κ_n(h)` (`κs h n`) with `r_n(κ_n(h) − κ₀) → κ'(h)`, Assumption 5 (ii) holds along `h`
(`r_n(θ̂_n − κ_n(h)) ⇝ L`) iff `cov_{P_{θ₀}}[ψ_b, ℓ̇(h)] = b(κ'(h))` for every `b ∈ D*` (equal to
`P_{θ₀}[ψ_b ℓ̇(h)]`, since `P_{θ₀} ℓ̇(h) = 0`). The paper's
paths are one-dimensional; this is the reduction of a `k`-parameter local alternative to the path
`t ↦ P_{θ₀ + th}` (`DifferentiableInQuadraticMeanAt.path`). -/
theorem weakConv_local_of_dqmAt_of_forall_dual (hsm : ∀ h, Measurable (score h))
    (hdqm : DifferentiableInQuadraticMeanAt Pθ θ₀ score) {r : ℕ → ℝ} {κ₀ : D}
    {κs : E → ℕ → D} {κ' : E → D}
    (hlim : ∀ h, Tendsto (fun n => r n • (κs h n - κ₀)) atTop (𝓝 (κ' h)))
    {θh : ∀ n, (Fin n → 𝒳) → D} {L : Measure D} [IsProbabilityMeasure L]
    (hX : WeakConv (fun n => Measure.pi fun _ : Fin n => Pθ θ₀)
      (fun n y => r n • (θh n y - κ₀)) atTop L)
    {ψ : StrongDual ℝ D → 𝒳 → ℝ} (hψm : ∀ b, Measurable (ψ b))
    (hψ2 : ∀ b, MemLp (ψ b) 2 (Pθ θ₀))
    (hlin : ∀ b : StrongDual ℝ D, ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => Pθ θ₀)
        {y | ε < |b (r n • (θh n y - κ₀)) - empProc (Pθ θ₀) (ψ b) y|}) atTop (𝓝 0))
    (h : E) :
    Contiguous (fun n => Measure.pi fun _ : Fin n => Pθ (θ₀ + (1 / Real.sqrt n) • h))
        (fun n => Measure.pi fun _ : Fin n => Pθ θ₀) atTop ∧
      (WeakConv (fun n => Measure.pi fun _ : Fin n => Pθ (θ₀ + (1 / Real.sqrt n) • h))
          (fun n y => r n • (θh n y - κs h n)) atTop L ↔
        ∀ b : StrongDual ℝ D, cov[ψ b, score h; Pθ θ₀] = b (κ' h)) := by
  have hP0 : (fun t : ℝ => Pθ (θ₀ + t • h)) 0 = Pθ θ₀ := by simp
  obtain ⟨-, -, hc, hiff⟩ := weakConv_local_of_qmdPath_of_forall_dual (hsm h) (hdqm.path h) hP0 1
    (hlim h) hX hψm hψ2 hlin
  simp only [one_mul] at hc hiff
  exact ⟨hc, hiff⟩

end Parametric

section Reparametrization

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A model through a linear functional of the parameter.** If `u ↦ Q_u` (`u ∈ ℝ`) is
differentiable in quadratic mean at `v(θ₀)` with score `s`, then for `v ∈ E*` the model
`θ ↦ Q_{v(θ)}` on `E` is differentiable in quadratic mean at `θ₀` with score `s ∘ v`. Its
information is singular when `dim E ≥ 2` (the directions in `ker v` have score `0`). -/
theorem DifferentiableInQuadraticMeanAt.comp_strongDual {Q : ℝ → Measure 𝒳} {θ₀ : E}
    {s : ℝ →ₗ[ℝ] 𝒳 → ℝ} (v : StrongDual ℝ E)
    (hQ : DifferentiableInQuadraticMeanAt Q (v θ₀) s) :
    DifferentiableInQuadraticMeanAt (fun θ => Q (v θ)) θ₀ (s ∘ₗ (v : E →ₗ[ℝ] ℝ)) := by
  unfold DifferentiableInQuadraticMeanAt at hQ ⊢
  set I : ℝ → ℝ≥0∞ := fun u => ∫⁻ x, ENNReal.ofReal (((Real.sqrt
      ((Q u).rnDeriv (Q (v θ₀) + Q u) x).toReal -
      Real.sqrt ((Q (v θ₀)).rnDeriv (Q (v θ₀) + Q u) x).toReal - s (u - v θ₀) x / 2 *
      Real.sqrt ((Q (v θ₀)).rnDeriv (Q (v θ₀) + Q u) x).toReal) / ‖u - v θ₀‖) ^ 2)
      ∂(Q (v θ₀) + Q u) with hI
  have hH : Tendsto (fun u => if u = v θ₀ then 0 else I u) (𝓝 (v θ₀)) (𝓝 0) := by
    rw [← nhdsNE_sup_pure, tendsto_sup]
    refine ⟨hQ.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ v θ₀)
      simp only [hu, ↓reduceIte]
    · rw [tendsto_pure_left]
      intro t ht
      simpa using mem_of_mem_nhds ht
  have hv : Tendsto (fun θ => v θ) (𝓝[≠] θ₀) (𝓝 (v θ₀)) :=
    v.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hG := ENNReal.Tendsto.const_mul (hH.comp hv) (Or.inr (ENNReal.ofReal_ne_top
    (r := ‖v‖ ^ 2)))
  rw [mul_zero] at hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ ≠ θ₀)
  have ha : 0 < ‖θ - θ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hθ)
  simp only [Function.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [show v (θ - θ₀) = v θ - v θ₀ from map_sub v θ θ₀]
  by_cases hvθ : v θ = v θ₀
  · simp only [hvθ, ↓reduceIte, mul_zero]
    simp
  · simp only [hvθ, ↓reduceIte, hI]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw : 0 < ‖v θ - v θ₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hvθ)
    have hn : ‖v θ - v θ₀‖ ≤ ‖v‖ * ‖θ - θ₀‖ := by
      simpa [map_sub] using v.le_opNorm (θ - θ₀)
    have hq : (‖v θ - v θ₀‖ / ‖θ - θ₀‖) ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ha).2 hn) 2
    set t := Real.sqrt ((Q (v θ)).rnDeriv (Q (v θ₀) + Q (v θ)) x).toReal -
      Real.sqrt ((Q (v θ₀)).rnDeriv (Q (v θ₀) + Q (v θ)) x).toReal -
      s (v θ - v θ₀) x / 2 * Real.sqrt ((Q (v θ₀)).rnDeriv (Q (v θ₀) + Q (v θ)) x).toReal
    calc (t / ‖θ - θ₀‖) ^ 2 = (t / ‖v θ - v θ₀‖) ^ 2 * (‖v θ - v θ₀‖ / ‖θ - θ₀‖) ^ 2 := by
          field_simp
      _ ≤ (t / ‖v θ - v θ₀‖) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = ‖v‖ ^ 2 * (t / ‖v θ - v θ₀‖) ^ 2 := mul_comm _ _

end Reparametrization

section Examples

/-- In the normal location model the sample mean is exactly linear: for `b ∈ ℝ*`,
`b(√n ȳ) = 𝔾ₙ ψ_b` with `ψ_b(x) = b(1) x`. -/
theorem apply_sqrt_smul_finMean_sub_empProc (b : StrongDual ℝ ℝ) {n : ℕ} (y : Fin n → ℝ) :
    b (Real.sqrt n • (finMean y - 0)) - empProc (gaussianReal 0 1) (fun x => b 1 * x) y = 0 := by
  rw [sqrt_smul_finMean, show (fun x : ℝ => b 1 * x) = fun x => b 1 * id x from rfl,
    empProc_const_mul]
  have : b (empProc (gaussianReal 0 1) id y) = empProc (gaussianReal 0 1) id y * b 1 := by
    simpa using b.map_smul (empProc (gaussianReal 0 1) id y) 1
  rw [this, mul_comm, sub_self]

/-- The weak asymptotic linearity hypothesis `hlin` for the sample mean (with remainder `0`). -/
theorem tendsto_measure_abs_apply_sqrt_smul_finMean_sub_empProc (b : StrongDual ℝ ℝ) (ε : ℝ)
    (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {y | ε < |b (Real.sqrt n • (finMean y - 0)) -
        empProc (gaussianReal 0 1) (fun x => b 1 * x) y|}) atTop (𝓝 0) := by
  have h : ∀ n : ℕ, {y : Fin n → ℝ | ε < |b (Real.sqrt n • (finMean y - 0)) -
      empProc (gaussianReal 0 1) (fun x => b 1 * x) y|} = ∅ := by
    intro n
    ext y
    simp only [Set.mem_ofPred_eq, apply_sqrt_smul_finMean_sub_empProc, abs_zero,
      Set.mem_empty_iff_false, iff_false, not_lt]
    exact hε.le
  simp only [h, measure_empty]
  exact tendsto_const_nhds

/-- `√n ȳ ⇝ N(0, 1)` under `N(0, 1)ⁿ`. -/
theorem weakConv_sqrt_smul_finMean :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => Real.sqrt n • (finMean y - 0)) atTop (gaussianReal 0 1) := by
  have h := weakConv_pi_empProc_gaussianReal (P := gaussianReal 0 1) measurable_id
    (memLp_id_gaussianReal' 2 (by simp))
  rw [variance_id_gaussianReal] at h
  simp only [NNReal.coe_one, Real.toNNReal_one] at h
  simpa only [sqrt_smul_finMean] using h

/-- `x ↦ a x` is in `L₂(N(0, 1))`. -/
theorem memLp_const_mul_id_gaussianReal (a : ℝ) :
    MemLp (fun x : ℝ => a * x) 2 (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by simp)).const_mul a

/-- `cov[b(1) x, x] = b(1)` under `N(0, 1)`. -/
theorem covariance_const_mul_id_gaussianReal (a : ℝ) :
    cov[fun x : ℝ => a * x, id; gaussianReal 0 1] = a := by
  rw [covariance_const_mul_left]
  change a * cov[id, id; gaussianReal 0 1] = a
  rw [covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
  simp

/-- Non-vacuity of `weakConv_prod_empProc_of_forall_dual`: the sample mean under `N(0, 1)ⁿ`
(`D = ℝ`, `ψ_b(x) = b(1) x`) and the score `g = id`; the joint limit is a centred Gaussian law
with first marginal `N(0, 1)` and `Cov_N(b(x), z) = b(1)`. -/
example : ∃ N : Measure (ℝ × ℝ), IsProbabilityMeasure N ∧ IsGaussian N ∧
      (∀ ℓ : StrongDual ℝ (ℝ × ℝ), ∫ p, ℓ p ∂N = 0) ∧ N.map Prod.fst = gaussianReal 0 1 ∧
      N.map Prod.snd = gaussianReal 0 (Var[id; gaussianReal 0 1]).toNNReal ∧
      (∀ b : StrongDual ℝ ℝ, cov[fun p => b p.1, Prod.snd; N] =
        cov[fun x => b 1 * x, id; gaussianReal 0 1]) ∧ IsTightMeasureSet {N} ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun n y => (Real.sqrt n • (finMean y - 0), empProc (gaussianReal 0 1) id y)) atTop N :=
  weakConv_prod_empProc_of_forall_dual (ψ := fun b x => b 1 * x) weakConv_sqrt_smul_finMean
    (isTight_of_polishSpace _) measurable_id (memLp_id_gaussianReal' 2 (by simp))
    (fun b => measurable_const.mul measurable_id) (fun b => memLp_const_mul_id_gaussianReal _)
    tendsto_measure_abs_apply_sqrt_smul_finMean_sub_empProc

/-- Non-vacuity of `weakConv_local_of_qmdPath_of_forall_dual`, regular case: in the normal
location model `P_t = N(t, 1)` (score `g = id`) the sample mean satisfies Assumption 5 (ii) for
`θ_n = λ/√n` (`θ' = λ`): `√n(ȳ − λ/√n) ⇝ N(0, 1)` under `N(λ/√n, 1)ⁿ`. -/
example (c : ℝ) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
      (fun n y => Real.sqrt n • (finMean y - c / Real.sqrt n)) atTop (gaussianReal 0 1) := by
  obtain ⟨-, -, -, hiff⟩ := weakConv_local_of_qmdPath_of_forall_dual (ψ := fun b x => b 1 * x)
    measurable_id differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c
    (tendsto_sqrt_smul_div_sqrt c) weakConv_sqrt_smul_finMean
    (fun b => measurable_const.mul measurable_id) (fun b => memLp_const_mul_id_gaussianReal _)
    tendsto_measure_abs_apply_sqrt_smul_finMean_sub_empProc
  refine hiff.2 fun b => ?_
  rw [covariance_const_mul_id_gaussianReal, show b c = c * b 1 by simpa using b.map_smul c 1]

/-- Non-vacuity of the converse (`weakConv_local_iff_of_qmdPath`): in the normal location model
with `λ = 1`, the sample mean is not regular for the constant target `θ_n = 0` (`θ' = 0`), since
`λ Cov(G₀, Z) = 1 ≠ 0`: `√n ȳ` does not converge to `N(0, 1)` under `N(1/√n, 1)ⁿ`. -/
example : ¬ WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (1 / Real.sqrt n))
      (fun n y => Real.sqrt n • (finMean y - 0)) atTop (gaussianReal 0 1) := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n • ((0 : ℝ) - 0)) atTop (𝓝 0) := by simp
  obtain ⟨-, -, -, hiff⟩ := weakConv_local_of_qmdPath_of_forall_dual (ψ := fun b x => b 1 * x)
    measurable_id differentiableInQuadraticMeanPath_gaussShift gaussShift_zero 1 hlim
    weakConv_sqrt_smul_finMean (fun b => measurable_const.mul measurable_id)
    (fun b => memLp_const_mul_id_gaussianReal _)
    tendsto_measure_abs_apply_sqrt_smul_finMean_sub_empProc
  intro h
  have := hiff.1 h (ContinuousLinearMap.id ℝ ℝ)
  rw [covariance_const_mul_id_gaussianReal] at this
  norm_num at this

/-- Non-vacuity of `weakConv_local_of_dqmAt_of_forall_dual`: the normal location model
`θ ↦ N(θ, 1)` at `θ₀ = 0` with score `ℓ̇(h)(x) = h x`, the sample mean, and the target
`κ_n(h) = h/√n`; along every direction `h`, `√n(ȳ − h/√n) ⇝ N(0, 1)` under `N(h/√n, 1)ⁿ`. -/
example (h : ℝ) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal (0 + (1 / Real.sqrt n) • h) 1)
      (fun n y => Real.sqrt n • (finMean y - h / Real.sqrt n)) atTop (gaussianReal 0 1) := by
  have hdqm := differentiableInQuadraticMeanAt_gaussianReal
  have hX : WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => Real.sqrt n • (finMean y - 0)) atTop (gaussianReal 0 1) :=
    weakConv_sqrt_smul_finMean
  obtain ⟨-, hiff⟩ := weakConv_local_of_dqmAt_of_forall_dual (Pθ := fun θ : ℝ => gaussianReal θ 1)
    (θ₀ := 0) (ψ := fun b x => b 1 * x) (κs := fun h n => h / Real.sqrt n) (κ' := id)
    (fun c => measurable_id.const_smul c) hdqm (fun h => tendsto_sqrt_smul_div_sqrt h) hX
    (fun b => measurable_const.mul measurable_id) (fun b => memLp_const_mul_id_gaussianReal _)
    tendsto_measure_abs_apply_sqrt_smul_finMean_sub_empProc h
  refine hiff.2 fun b => ?_
  have e : (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun x : ℝ => x)) h =
      fun x => h * x := by
    funext x; simp
  rw [e, covariance_const_mul_right]
  change h * cov[fun x => b 1 * x, id; gaussianReal 0 1] = b h
  rw [covariance_const_mul_id_gaussianReal, show b h = h * b 1 by simpa using b.map_smul h 1]

end Examples

section TwoParameterExample

/-- The functional `θ ↦ θ₁ + θ₂` on `ℝ²` (the parameter through which the two-parameter example
model depends on `θ`). -/
noncomputable def fstAddSndDual : StrongDual ℝ (ℝ × ℝ) :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

/-- `fstAddSndDual θ = θ₁ + θ₂`. -/
theorem fstAddSndDual_apply (θ : ℝ × ℝ) : fstAddSndDual θ = θ.1 + θ.2 := rfl

/-- The two-parameter normal model `θ ↦ N(θ₁ + θ₂, 1)` is differentiable in quadratic mean at
`0` with score `ℓ̇(h)(x) = (h₁ + h₂) x`. Its information is singular: the model depends on `θ`
only through `θ₁ + θ₂`, and the direction `(1, −1)` has score `0`. -/
theorem differentiableInQuadraticMeanAt_gaussianReal_fstAddSndDual :
    DifferentiableInQuadraticMeanAt (fun θ : ℝ × ℝ => gaussianReal (fstAddSndDual θ) 1) 0
      ((LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun x : ℝ => x)) ∘ₗ
        (fstAddSndDual : ℝ × ℝ →ₗ[ℝ] ℝ)) := by
  have h0 : DifferentiableInQuadraticMeanAt (fun u : ℝ => gaussianReal u 1) (fstAddSndDual 0)
      (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun x : ℝ => x)) := by
    rw [map_zero]
    exact differentiableInQuadraticMeanAt_gaussianReal
  exact DifferentiableInQuadraticMeanAt.comp_strongDual (Q := fun u : ℝ => gaussianReal u 1)
    fstAddSndDual h0

/-- The score of the two-parameter example model: `ℓ̇(h)(x) = (h₁ + h₂) x`. -/
theorem score_fstAddSndDual_apply (h : ℝ × ℝ) :
    ((LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun x : ℝ => x)) ∘ₗ
      (fstAddSndDual : ℝ × ℝ →ₗ[ℝ] ℝ)) h = fun x => (h.1 + h.2) * x := by
  funext x
  simp [fstAddSndDual_apply]

/-- Non-vacuity of `weakConv_local_of_dqmAt_of_forall_dual` in a two-parameter model: in
`θ ↦ N(θ₁ + θ₂, 1)` at `0`, along every direction `h ∈ ℝ²` the sample mean is regular for the
target `θ₁ + θ₂`: `√n(ȳ − (h₁ + h₂)/√n) ⇝ N(0, 1)` under `N((h₁ + h₂)/√n, 1)ⁿ`. The information
is singular (the model depends on `θ` only through `θ₁ + θ₂`). -/
example (h : ℝ × ℝ) :
    WeakConv (fun n => Measure.pi fun _ : Fin n =>
        gaussianReal (fstAddSndDual (0 + (1 / Real.sqrt n) • h)) 1)
      (fun n y => Real.sqrt n • (finMean y - (h.1 + h.2) / Real.sqrt n)) atTop
      (gaussianReal 0 1) := by
  have hX : WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal (fstAddSndDual 0) 1)
      (fun n y => Real.sqrt n • (finMean y - 0)) atTop (gaussianReal 0 1) := by
    simpa only [map_zero] using weakConv_sqrt_smul_finMean
  have hlin : ∀ b : StrongDual ℝ ℝ, ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => gaussianReal (fstAddSndDual 0) 1)
        {y | ε < |b (Real.sqrt n • (finMean y - 0)) -
          empProc (gaussianReal (fstAddSndDual 0) 1) (fun x => b 1 * x) y|}) atTop (𝓝 0) := by
    simpa only [map_zero] using tendsto_measure_abs_apply_sqrt_smul_finMean_sub_empProc
  have hψ2 : ∀ b : StrongDual ℝ ℝ,
      MemLp (fun x : ℝ => b 1 * x) 2 (gaussianReal (fstAddSndDual 0) 1) := by
    simpa only [map_zero] using fun b : StrongDual ℝ ℝ => memLp_const_mul_id_gaussianReal (b 1)
  obtain ⟨-, hiff⟩ := weakConv_local_of_dqmAt_of_forall_dual
    (Pθ := fun θ : ℝ × ℝ => gaussianReal (fstAddSndDual θ) 1) (θ₀ := 0) (ψ := fun b x => b 1 * x)
    (κs := fun h n => (h.1 + h.2) / Real.sqrt n) (κ' := fun h => h.1 + h.2)
    (fun c => by rw [score_fstAddSndDual_apply]; exact measurable_id.const_mul _)
    differentiableInQuadraticMeanAt_gaussianReal_fstAddSndDual
    (fun h => tendsto_sqrt_smul_div_sqrt _) hX (fun b => measurable_const.mul measurable_id)
    hψ2 hlin h
  refine hiff.2 fun b => ?_
  rw [score_fstAddSndDual_apply, map_zero, covariance_const_mul_right]
  change (h.1 + h.2) * cov[fun x => b 1 * x, id; gaussianReal 0 1] = _
  rw [covariance_const_mul_id_gaussianReal,
    show b (h.1 + h.2) = (h.1 + h.2) * b 1 by simpa using b.map_smul (h.1 + h.2) 1]

/-- Non-vacuity of the converse in the two-parameter model: the sample mean is not regular for
the target `θ₁` (which is not a function of the identified `θ₁ + θ₂`): along `h = (0, 1)`,
`√n(ȳ − 0)` does not converge to `N(0, 1)` under `N(1/√n, 1)ⁿ`. The information is singular
(the model depends on `θ` only through `θ₁ + θ₂`). -/
example : ¬ WeakConv (fun n => Measure.pi fun _ : Fin n =>
        gaussianReal (fstAddSndDual (0 + (1 / Real.sqrt n) • ((0 : ℝ), (1 : ℝ)))) 1)
      (fun n y => Real.sqrt n • (finMean y - (0 : ℝ) / Real.sqrt n)) atTop
      (gaussianReal 0 1) := by
  have hX : WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal (fstAddSndDual 0) 1)
      (fun n y => Real.sqrt n • (finMean y - 0)) atTop (gaussianReal 0 1) := by
    simpa only [map_zero] using weakConv_sqrt_smul_finMean
  have hlin : ∀ b : StrongDual ℝ ℝ, ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => gaussianReal (fstAddSndDual 0) 1)
        {y | ε < |b (Real.sqrt n • (finMean y - 0)) -
          empProc (gaussianReal (fstAddSndDual 0) 1) (fun x => b 1 * x) y|}) atTop (𝓝 0) := by
    simpa only [map_zero] using tendsto_measure_abs_apply_sqrt_smul_finMean_sub_empProc
  have hψ2 : ∀ b : StrongDual ℝ ℝ,
      MemLp (fun x : ℝ => b 1 * x) 2 (gaussianReal (fstAddSndDual 0) 1) := by
    simpa only [map_zero] using fun b : StrongDual ℝ ℝ => memLp_const_mul_id_gaussianReal (b 1)
  obtain ⟨-, hiff⟩ := weakConv_local_of_dqmAt_of_forall_dual
    (Pθ := fun θ : ℝ × ℝ => gaussianReal (fstAddSndDual θ) 1) (θ₀ := 0) (ψ := fun b x => b 1 * x)
    (κs := fun h n => h.1 / Real.sqrt n) (κ' := fun h => h.1)
    (fun c => by rw [score_fstAddSndDual_apply]; exact measurable_id.const_mul _)
    differentiableInQuadraticMeanAt_gaussianReal_fstAddSndDual
    (fun h => tendsto_sqrt_smul_div_sqrt _) hX (fun b => measurable_const.mul measurable_id)
    hψ2 hlin ((0 : ℝ), (1 : ℝ))
  intro hw
  have := hiff.1 hw (ContinuousLinearMap.id ℝ ℝ)
  rw [score_fstAddSndDual_apply, map_zero, covariance_const_mul_right] at this
  change (0 + 1) * cov[fun x => (1 : ℝ) * x, id; gaussianReal 0 1] = 0 at this
  rw [covariance_const_mul_id_gaussianReal] at this
  norm_num at this

end TwoParameterExample

end EmpiricalProcess
