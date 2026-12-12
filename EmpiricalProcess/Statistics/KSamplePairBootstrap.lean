/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSampleBootstrapNull

/-!
# Bootstrap critical values for the pairwise statistics of the `k`-sample problem

van der Vaart and Wellner (2023), Problem 3.8.3 (p. 512): in the setting of Problem 3.8.2,
"consider tests based on" `∑_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` and
`sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`. The null limit of the pairwise array
`√(nᵢnⱼ/N)(ℙ_{i,nᵢ} − ℙ_{j,nⱼ})` under `nⱼ/N → rⱼ` is `weakConv_kSamplePairProc`
(`EmpiricalProcess.Statistics.KSample`); this file sets critical values by the pooled bootstrap
of §3.8.2 (pp. 510–511), for any continuous statistic `T` of the array (the two statistics of
the problem are `T = kSamplePairSumNorm` and `T = ‖·‖`).

## Main results

* `map_kSamplePairVec_pi_multivariateGaussian`, `kSamplePairCov`: the null limit is a centred
  Gaussian law; the entry `(i, j, f)` has variance `(rᵢ + rⱼ) Var f` (`kSamplePairCov_single`).
* `ne_of_map_coordVec_kSamplePair`: **the null limit depends on `r`**: two laws with the
  marginals of the limits for `r` and `r'` differ as soon as `rᵢ + rⱼ ≠ r'ᵢ + r'ⱼ` for some
  `i ≠ j` and some `f` has positive variance (possible only for `k ≥ 3` when
  `∑ⱼ rⱼ = ∑ⱼ r'ⱼ = 1`).
* `isStrictUpperQuantile_map_norm_kSamplePair`: for the supremum statistic the limit law of
  `‖·‖` crosses every `α ∈ (0, 1)` strictly at its upper `α`-quantile, which is positive and has
  no atom (Corollary A.2.10), for every `r ≥ 0` with `∑ⱼ rⱼ = 1` and `k ≥ 2`.
* `kSamplePairBootProc`, `kSamplePairBootProc_apply`: the bootstrap array
  `√(nᵢnⱼ/N)(ℙ̂ᵢ − ℙ̂ⱼ)` of independent i.i.d. resamples of sizes `nⱼ` from `ℍ_N`;
  `kSamplePairBootLaw`, `kSamplePairBootCritVal`: the conditional law of `T` of it given the
  pooled sample and its upper `α`-quantile.
* `tendsto_dBL_unifLaw_kSamplePairMap` (deterministic core) and
  `exists_pos_forall_dBL_kSamplePairBootLaw_lt` (uniform form): the bootstrap law of `T`
  converges in `d_BL` to `ν ∘ T⁻¹` when the weights converge and the one-sample bootstrap laws
  converge.
* `condWeakConvOuterProb_kSamplePairBootLaw`, `ae_tendsto_dBL_kSamplePairBootLaw`,
  `tendstoOuterProb_kSamplePairBootCritVal`, `ae_tendsto_kSamplePairBootCritVal`: conditional
  convergence and convergence of the critical values, in outer probability and almost surely,
  from the conclusions of Theorems 3.8.6–3.8.7 for each sample size `nⱼ`.
* `tendsto_measure_kSamplePairBootCritVal_lt`: **asymptotic level `α`** of the test rejecting
  for `T > ĉ_α` under the null hypothesis (strict crossing of the limit law of `T` at `c` and no
  atom there assumed; for `T = ‖·‖` both are proved, see above).

The null hypothesis with every bootstrap hypothesis discharged, the tests without convergent
proportions, and examples are in `EmpiricalProcess.Statistics.KSamplePairBootstrapNull`;
permutation critical values for the same statistics are in
`EmpiricalProcess.Statistics.KSamplePairPermutation`.

## Deviations and conditions

* The problem states no limit and no critical values; the bootstrap of §3.8.2 is this
  formalization's choice. The convergence `nⱼ/N → rⱼ` is assumed here (the limit depends on
  `r`); its removal for the level of the tests is in
  `EmpiricalProcess.Statistics.KSamplePairBootstrapNull`.
* For the sum statistic the strict crossing and the absence of atoms of the limit law are
  hypotheses (the limit law of `∑_{i≠j} ‖·‖` is not analysed).
* Probabilities of events in the data are outer probabilities; no measurability of the
  statistics or the critical values is assumed.

Consistency of the tests against fixed alternatives is in
`EmpiricalProcess.Statistics.KSampleAlternatives`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction RealInnerProductSpace Matrix

namespace EmpiricalProcess


attribute [local instance] isProbabilityMeasure_unifLaw

section Gaussian

variable {k d : ℕ}

/-- The coefficient of `yⱼ(a)` in the `a`th coordinate of `kSamplePairVec u I J y`:
`u_{J a} 1{I a = j} − u_{I a} 1{J a = j}`. -/
noncomputable def kSamplePairCoef (u : Fin k → ℝ) (I J : Fin d → Fin k) (j : Fin k)
    (a : Fin d) : ℝ :=
  (if I a = j then u (J a) else 0) - (if J a = j then u (I a) else 0)

/-- `kSamplePairVec` is linear in `y`: `(kSamplePairVec u I J y)(a) = ∑ⱼ cⱼ(a) yⱼ(a)` with the
coefficients `kSamplePairCoef`. -/
theorem kSamplePairVec_apply_eq_sum (u : Fin k → ℝ) (I J : Fin d → Fin k)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    kSamplePairVec u I J y a = ∑ j, kSamplePairCoef u I J j a * y j a := by
  simp only [kSamplePairVec, kSamplePairCoef, PiLp.toLp_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The covariance of the null limit of Problem 3.8.3** at the points `(I a, J a, ·)`:
`∑ⱼ Dⱼ S Dⱼ` with `Dⱼ` the diagonal matrix of the coefficients `cⱼ(a)` (`kSamplePairCoef`). -/
noncomputable def kSamplePairCov (u : Fin k → ℝ) (I J : Fin d → Fin k)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j, Matrix.diagonal (kSamplePairCoef u I J j) * S *
    Matrix.diagonal (kSamplePairCoef u I J j)

/-- Entries of `kSamplePairCov`: `(∑ⱼ cⱼ(a) cⱼ(b)) S(a, b)`. -/
theorem kSamplePairCov_apply (u : Fin k → ℝ) (I J : Fin d → Fin k)
    (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    kSamplePairCov u I J S a b =
      (∑ j, kSamplePairCoef u I J j a * kSamplePairCoef u I J j b) * S a b := by
  simp only [kSamplePairCov, Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `kSamplePairCov` is positive semidefinite when `S` is. -/
theorem posSemidef_kSamplePairCov {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (u : Fin k → ℝ) (I J : Fin d → Fin k) : (kSamplePairCov u I J S).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => by
    simpa [Matrix.diagonal_conjTranspose] using
      hS.mul_mul_conjTranspose_same (Matrix.diagonal (kSamplePairCoef u I J j))

/-- **The null limit of Problem 3.8.3 is Gaussian**: for i.i.d. `Zⱼ ∼ N(0, S)` in `ℝ^d`
(`j < k`), the vector `(u_{J a} Z_{I a}(a) − u_{I a} Z_{J a}(a))ₐ` is
`N(0, kSamplePairCov u I J S)`. Proved through characteristic functions. -/
theorem map_kSamplePairVec_pi_multivariateGaussian {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (u : Fin k → ℝ) (I J : Fin d → Fin k) :
    (Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map (kSamplePairVec u I J) =
      multivariateGaussian 0 (kSamplePairCov u I J S) := by
  have hc : Continuous (kSamplePairVec (d := d) u I J) :=
    (continuous_kSamplePairVec I J).comp (continuous_const.prodMk continuous_id)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  set D : Fin k → Matrix (Fin d) (Fin d) ℝ := fun j => Matrix.diagonal (kSamplePairCoef u I J j)
    with hD
  set w : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 fun j => WithLp.toLp 2 (D j *ᵥ t.ofLp) with hw
  have h1 : charFun ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      (kSamplePairVec u I J)) t = charFun ((Measure.pi fun _ : Fin k =>
        multivariateGaussian 0 S).map (WithLp.toLp 2)) w := by
    rw [charFun_apply, charFun_apply, integral_map hc.aemeasurable (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    congr 3
    simp only [PiLp.inner_apply, hw, hD, Matrix.mulVec_diagonal,
      kSamplePairVec_apply_eq_sum, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h1, charFun_pi, charFun_multivariateGaussian (posSemidef_kSamplePairCov hS u I J)]
  simp only [charFun_multivariateGaussian hS, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]
  congr 3
  symm
  simp only [kSamplePairCov, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  funext a
  simp [hw, hD, Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, mul_comm]

end Gaussian



section Tools

private theorem asymptoticallyTight_comp_eval_pi_pair {ι : Type*} {l : Filter ι} {κ : Type*}
    [Fintype κ] {Ω₀ : ι → κ → Type*} [∀ i j, MeasurableSpace (Ω₀ i j)]
    (μ₀ : ∀ i j, Measure (Ω₀ i j)) [∀ i j, IsProbabilityMeasure (μ₀ i j)] {E : Type*}
    [PseudoMetricSpace E] {j : κ} {X : ∀ i, Ω₀ i j → E}
    (h : AsymptoticallyTight (fun i => μ₀ i j) X l) :
    AsymptoticallyTight (fun i => Measure.pi (μ₀ i)) (fun i ω => X i (ω j)) l := by
  classical
  intro ε hε
  obtain ⟨K, hK, hX⟩ := h ε hε
  refine ⟨K, hK, fun δ hδ => le_of_eq_of_le ?_ (hX δ hδ)⟩
  congr 1
  funext i
  have e : {ω : ∀ m, Ω₀ i m | X i (ω j) ∉ Metric.thickening δ K} =
      univ.pi (Function.update (fun m => (univ : Set (Ω₀ i m))) j
        {x | X i x ∉ Metric.thickening δ K}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hω m
      by_cases hm : m = j
      · subst hm; simpa using hω
      · simp [Function.update_of_ne hm]
    · intro hω
      simpa using hω j
  rw [e, Measure.pi_pi]
  rw [Finset.prod_eq_single j (fun m _ hm => by simp [Function.update_of_ne hm]) (by simp)]
  simp

private theorem tendsto_integral_pi_map_of_tendsto_pair {ι : Type*} {l : Filter ι} {κ : Type*}
    [Fintype κ] {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {U : Type*} [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U] {F : Type*} [TopologicalSpace F]
    {p : ι → κ → ProbabilityMeasure E} {p₀ : κ → ProbabilityMeasure E}
    (hp : ∀ j, Tendsto (fun i => p i j) l (𝓝 (p₀ j))) {u : ι → U} {u₀ : U}
    (hu : Tendsto u l (𝓝 u₀)) {Φ : U × (κ → E) → F} (hΦ : Continuous Φ) (h : F →ᵇ ℝ) :
    Tendsto (fun i => ∫ y, h (Φ (u i, y)) ∂Measure.pi fun j => (p i j : Measure E)) l
      (𝓝 (∫ y, h (Φ (u₀, y)) ∂Measure.pi fun j => (p₀ j : Measure E))) := by
  have hpi : Tendsto (fun i => ProbabilityMeasure.pi fun j => p i j) l
      (𝓝 (ProbabilityMeasure.pi p₀)) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 hp)
  have hd : Tendsto (fun i => diracProba (u i)) l (𝓝 (diracProba u₀)) :=
    (continuous_diracProba.tendsto _).comp hu
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hd.prodMk_nhds hpi)
  let g : U × (κ → E) →ᵇ ℝ := h.compContinuous ⟨Φ, hΦ⟩
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod g
  have hdirac : ∀ (a : U) (ν : Measure (κ → E)) [SFinite ν],
      ∫ x, g x ∂((Measure.dirac a).prod ν) = ∫ y, h (Φ (a, y)) ∂ν := fun a ν _ => by
    rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
      g.continuous.aestronglyMeasurable]
    rfl
  rw [← hdirac u₀]
  exact hlim.congr fun i => hdirac (u i) _

private theorem weakConv_unifLaw_id_of_tendsto_dBL_pair {B : Type*} [PseudoMetricSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {T : ℕ → Type*} [∀ i, Fintype (T i)]
    [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
    (a : ∀ i, T i → B) {L : Measure B} [IsProbabilityMeasure L]
    (ha : Tendsto (fun i => dBL (unifLaw (a i)) L) atTop (𝓝 0)) :
    WeakConv (fun i => unifLaw (id : T i → T i)) a atTop L := by
  intro f
  have ht := tendsto_of_tendsto_dBL
    (μs := fun i => (⟨unifLaw (a i), inferInstance⟩ : ProbabilityMeasure B))
    (μ := ⟨L, inferInstance⟩) ha
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht) f).congr fun i => ?_
  rw [outerExp_comp_eq_integral_map (measurable_of_finite _) f,
    map_unifLaw _ (measurable_of_finite _)]
  rfl

private theorem tendsto_dBL_unifLaw_of_weakConv_pair {T : ℕ → Type*} [∀ i, Fintype (T i)]
    [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
    (a : ∀ i, T i → ℝ) {L : Measure ℝ} [IsProbabilityMeasure L]
    (h : WeakConv (fun i => unifLaw (id : T i → T i)) a atTop L) :
    Tendsto (fun i => dBL (unifLaw (a i)) L) atTop (𝓝 0) := by
  let q : ℕ → ProbabilityMeasure ℝ := fun i => ⟨unifLaw (a i), inferInstance⟩
  let q₀ : ProbabilityMeasure ℝ := ⟨L, inferInstance⟩
  have hq : Tendsto q atTop (𝓝 q₀) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    refine (h g).congr fun i => ?_
    rw [outerExp_comp_eq_integral_map (measurable_of_finite _) g,
      map_unifLaw _ (measurable_of_finite _)]
    rfl
  have h2 := tendsto_dBL_of_tendsto hq
  exact h2

private theorem map_pi_unifLaw_id_pair {κ : Type*} [Fintype κ] {T : κ → Type*}
    [∀ j, Fintype (T j)] [∀ j, Nonempty (T j)] [∀ j, MeasurableSpace (T j)]
    [∀ j, MeasurableSingletonClass (T j)] {E : Type*} [MeasurableSpace E] (Y : ∀ j, T j → E) :
    (Measure.pi fun j => unifLaw (id : T j → T j)).map (fun ω j => Y j (ω j)) =
      Measure.pi fun j => unifLaw (Y j) := by
  rw [Measure.pi_map_pi (f := Y) fun j => (measurable_of_finite _).aemeasurable]
  congr 1
  funext j
  rw [map_unifLaw _ (measurable_of_finite _)]
  rfl

end Tools

section Core

variable {I : Type*} {k : ℕ}

private theorem weakConv_coordVec_kSamplePairMap {T : ℕ → Fin k → Type*}
    [∀ i j, Fintype (T i j)] [∀ i j, Nonempty (T i j)] [∀ i j, MeasurableSpace (T i j)]
    [∀ i j, MeasurableSingletonClass (T i j)] (a : ∀ i j, T i j → LInf I)
    {u : ℕ → Fin k → ℝ} {u₀ : Fin k → ℝ} (hu : Tendsto u atTop (𝓝 u₀))
    {νP : Measure (LInf I)}
    (hW : ∀ j, WeakConv (fun i => unifLaw (id : T i j → T i j)) (fun i => a i j) atTop νP)
    {d : ℕ} (c : Fin d → Fin k × Fin k × I) {S : Matrix (Fin d) (Fin d) ℝ}
    (hmP : νP.map (coordVec fun a => (c a).2.2) = multivariateGaussian 0 S) :
    WeakConv (fun i => Measure.pi fun j => unifLaw (id : T i j → T i j))
      (fun i ω => coordVec c (kSamplePairMap (u i) fun j => a i j (ω j))) atTop
      ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
        (kSamplePairVec u₀ (fun a => (c a).1) (fun a => (c a).2.1))) := by
  intro f
  let p : ℕ → Fin k → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun i j =>
    ⟨unifLaw fun x => coordVec (fun a => (c a).2.2) (a i j x), inferInstance⟩
  let p₀ : Fin k → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun _ =>
    ⟨multivariateGaussian 0 S, inferInstance⟩
  have hp : ∀ j, Tendsto (fun i => p i j) atTop (𝓝 (p₀ j)) := by
    intro j
    have hWc := (hW j).map (continuous_coordVec fun a => (c a).2.2)
    rw [hmP] at hWc
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    refine (hWc g).congr fun i => ?_
    rw [outerExp_comp_eq_integral_map (measurable_of_finite _) g,
      map_unifLaw _ (measurable_of_finite _)]
    rfl
  have hcore := tendsto_integral_pi_map_of_tendsto_pair hp hu
    (Φ := fun q => kSamplePairVec q.1 (fun a => (c a).1) (fun a => (c a).2.1) q.2)
    (continuous_kSamplePairVec _ _) f
  have hstep : ∀ i, outerExp (Measure.pi fun j => unifLaw (id : T i j → T i j))
      (fun ω => f (coordVec c (kSamplePairMap (u i) fun j => a i j (ω j)))) =
      ∫ y, f (kSamplePairVec (u i) (fun a => (c a).1) (fun a => (c a).2.1) y)
        ∂Measure.pi fun j => (p i j : Measure _) := by
    intro i
    simp only [coordVec_kSamplePairMap]
    have hY : Measurable fun (ω : ∀ j, T i j) (j : Fin k) =>
        coordVec (fun a => (c a).2.2) (a i j (ω j)) := measurable_of_finite _
    have hc : Continuous (kSamplePairVec (d := d) (u i) (fun a => (c a).1)
        (fun a => (c a).2.1)) :=
      (continuous_kSamplePairVec _ _).comp (continuous_const.prodMk continuous_id)
    have h1 := outerExp_comp_eq_integral_map
      (μ' := Measure.pi fun j => unifLaw (id : T i j → T i j)) hY (f.compContinuous ⟨_, hc⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h1
    rw [h1, map_pi_unifLaw_id_pair fun j x => coordVec (fun a => (c a).2.2) (a i j x)]
    rfl
  have hc₀ : Continuous (kSamplePairVec (d := d) u₀ (fun a => (c a).1) (fun a => (c a).2.1)) :=
    (continuous_kSamplePairVec _ _).comp (continuous_const.prodMk continuous_id)
  have hlim : ∫ x, f x ∂((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      (kSamplePairVec u₀ (fun a => (c a).1) (fun a => (c a).2.1))) =
      ∫ y, f (kSamplePairVec u₀ (fun a => (c a).1) (fun a => (c a).2.1) y)
        ∂Measure.pi fun j => (p₀ j : Measure _) := by
    rw [integral_map hc₀.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  rw [hlim]
  exact hcore.congr fun i => (hstep i).symm

/-- **Deterministic core of the bootstrap for Problem 3.8.3.** For `i ∈ ℕ` and `j < k` let
`a_{ij} : T_{ij} → ℓ^∞(I)` be maps on finite nonempty sets with `d_BL(unifLaw a_{ij}, ν_P) → 0`,
`ν_P` tight with centred Gaussian marginals `N(0, S c)`, and let weights `u_i ∈ [0, 1]^k`
converge to `u₀`. Let `ν` be a tight law whose marginal at `(iₐ, jₐ, tₐ)ₐ` is the law of
`(u₀(jₐ) Z_{iₐ}(a) − u₀(iₐ) Z_{jₐ}(a))ₐ` for i.i.d. `Zⱼ ∼ N(0, S t)`. Then for every continuous
`T`, the law of `T(kSamplePairMap u_i (a_{ij}(tⱼ))ⱼ)` under independent uniform indices `tⱼ`
converges to `ν ∘ T⁻¹` in `d_BL`. Unlike Problem 3.8.2 the limit depends on `u₀`, so the weights
must converge. -/
theorem tendsto_dBL_unifLaw_kSamplePairMap [NeZero k] [Nonempty I] {T : ℕ → Fin k → Type*}
    [∀ i j, Fintype (T i j)] [∀ i j, Nonempty (T i j)] [∀ i j, MeasurableSpace (T i j)]
    [∀ i j, MeasurableSingletonClass (T i j)] (a : ∀ i j, T i j → LInf I)
    {u : ℕ → Fin k → ℝ} (hub : ∀ i j, u i j ∈ Icc (0 : ℝ) 1) {u₀ : Fin k → ℝ}
    (hu : Tendsto u atTop (𝓝 u₀))
    {νP : Measure (LInf I)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf I), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → I) → Matrix (Fin d) (Fin d) ℝ}
    (hmP : ∀ d (c : Fin d → I), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ν : Measure (LInf (Fin k × Fin k × I))} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin k × Fin k × I)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → Fin k × Fin k × I), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
        (kSamplePairVec u₀ (fun a => (c a).1) (fun a => (c a).2.1)))
    (ha : ∀ j, Tendsto (fun i => dBL (unifLaw (a i j)) νP) atTop (𝓝 0))
    {Ts : LInf (Fin k × Fin k × I) → ℝ} (hT : Continuous Ts) :
    Tendsto (fun i => dBL (unifLaw fun t : (∀ j, T i j) =>
      Ts (kSamplePairMap (u i) fun j => a i j (t j))) (ν.map Ts)) atTop (𝓝 0) := by
  classical
  have hW : ∀ j, WeakConv (fun i => unifLaw (id : T i j → T i j)) (fun i => a i j) atTop νP :=
    fun j => weakConv_unifLaw_id_of_tendsto_dBL_pair (fun i => a i j) (ha j)
  have hGpi : ∀ j, AsymptoticallyTight
      (fun i => Measure.pi fun j => unifLaw (id : T i j → T i j))
      (fun i ω => a i j (ω j)) atTop := fun j =>
    asymptoticallyTight_comp_eval_pi_pair (fun i j => unifLaw (id : T i j → T i j))
      ((hW j).asymptoticallyTight_of_isTight htP)
  have hw : AsymptoticallyTight (fun i => Measure.pi fun j => unifLaw (id : T i j → T i j))
      (fun i _ => u i) atTop :=
    asymptoticallyTight_of_forall_mem_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
      fun i j _ => hub i j
  have hvec := asymptoticallyTight_pi (X := fun j i (ω : ∀ j, T i j) => a i j (ω j)) hGpi
  have hpair := asymptoticallyTight_prod_iff.1 ⟨hw, hvec⟩
  have htight := hpair.comp_continuous (g := fun p => kSamplePairMap p.1 p.2)
    continuous_kSamplePairMap
  obtain ⟨ν', hν', htν', hwν', hint⟩ := exists_weakConv_of_asymptoticallyTight
    (Lm := fun d c => (Measure.pi fun _ : Fin k =>
      multivariateGaussian 0 (S d fun a => (c a).2.2)).map
        (kSamplePairVec u₀ (fun a => (c a).1) (fun a => (c a).2.1))) htight
    fun d c => weakConv_coordVec_kSamplePairMap a hu hW c (hmP d fun a => (c a).2.2)
  have : IsProbabilityMeasure ν' := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d c => by
    rw [map_coordVec_eq (hint d c), hmν]
  rw [heq] at hwν'
  have hνn : IsProbabilityMeasure (ν.map Ts) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  refine tendsto_dBL_unifLaw_of_weakConv_pair (T := fun i => ∀ j, T i j) _ ?_
  intro g
  refine ((hwν'.map hT) g).congr fun i => ?_
  rw [pi_unifLaw fun j => (id : T i j → T i j)]
  rfl

end Core

/-! ### The bootstrap pairwise array -/

section Statistic

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The bootstrap pairwise array of Problem 3.8.3** for pooled data `z : Fin N → 𝒳`, sizes
`nⱼ` and bootstrap index maps `Jⱼ : Fin nⱼ → Fin N` (the `j`th bootstrap sample is
`z(Jⱼ(1)), …, z(Jⱼ(nⱼ))`): `(i, j, f) ↦ uⱼ Ĝᵢ f − uᵢ Ĝⱼ f` with `Ĝⱼ = √nⱼ(ℙ̂ⱼ − ℍ_N)` and
`uⱼ = √(nⱼ/∑ₗ nₗ)`; it equals `√(nᵢnⱼ/∑ₗ nₗ)(ℙ̂ᵢ f − ℙ̂ⱼ f)` (`kSamplePairBootProc_apply`). -/
noncomputable def kSamplePairBootProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (z : Fin N → 𝒳) (n : Fin k → ℕ) (J : ∀ j, Fin (n j) → Fin N) :
    LInf (Fin k × Fin k × 𝓕) :=
  kSamplePairMap (kSampleWeight n) fun j => resampleProcLInf hG z (J j)

/-- **The bootstrap pairwise array in the book's form**:
`√(nᵢnⱼ/∑ₗ nₗ)(ℙ̂ᵢ f − ℙ̂ⱼ f)`; the centring at `ℍ_N` cancels. -/
theorem kSamplePairBootProc_apply (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (z : Fin N → 𝒳) (n : Fin k → ℕ) (J : ∀ j, Fin (n j) → Fin N) (i j : Fin k) (f : 𝓕) :
    kSamplePairBootProc hG z n J (i, j, f) = Real.sqrt (n i * n j / ∑ l, (n l : ℝ)) *
      ((n i : ℝ)⁻¹ * ∑ t, (f : 𝒳 → ℝ) (z (J i t)) -
        (n j : ℝ)⁻¹ * ∑ t, (f : 𝒳 → ℝ) (z (J j t))) := by
  have hG' : ∀ l, resampleProcLInf hG z (J l) f = Real.sqrt (n l) *
      ((n l : ℝ)⁻¹ * ∑ t, (f : 𝒳 → ℝ) (z (J l t)) -
        (N : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (z i)) := fun l => by
    have h := sqrt_mul_inv_sqrt_sum_sub_eq (1 : ℝ) (fun t => (f : 𝒳 → ℝ) (z (J l t)))
      ((N : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (z i))
    simp only [Real.sqrt_one, one_mul, mul_one] at h
    rw [resampleProcLInf_apply, h]
  rw [kSamplePairBootProc, kSamplePairMap_apply]
  simp only
  rw [hG' i, hG' j]
  have h1 : kSampleWeight n j * Real.sqrt (n i) = Real.sqrt (n i * n j / ∑ l, (n l : ℝ)) := by
    rw [kSampleWeight, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun l _ => Nat.cast_nonneg _))]
    congr 1
    ring
  have h2 : kSampleWeight n i * Real.sqrt (n j) = Real.sqrt (n i * n j / ∑ l, (n l : ℝ)) := by
    rw [kSampleWeight, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun l _ => Nat.cast_nonneg _))]
    congr 1
    ring
  rw [← mul_assoc, h1, ← mul_assoc, h2]
  ring

/-- **The conditional law of a statistic `T` of the bootstrap pairwise array** given the pooled
sample: the law of `T(kSamplePairBootProc)` for independent uniform index maps
`Jⱼ : Fin nⱼ → Fin N`, i.e. independent i.i.d. samples of sizes `nⱼ` from `ℍ_N`. The statistics
of Problem 3.8.3 are `T = kSamplePairSumNorm` and `T = ‖·‖`. -/
noncomputable def kSamplePairBootLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (z : Fin N → 𝒳) (n : Fin k → ℕ) (T : LInf (Fin k × Fin k × 𝓕) → ℝ) : Measure ℝ :=
  unifLaw fun J : (∀ j, Fin (n j) → Fin N) => T (kSamplePairBootProc hG z n J)

/-- `kSamplePairBootLaw` is a probability measure for nonempty pooled data. -/
theorem isProbabilityMeasure_kSamplePairBootLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (hN : 0 < N) (z : Fin N → 𝒳) (n : Fin k → ℕ) (T : LInf (Fin k × Fin k × 𝓕) → ℝ) :
    IsProbabilityMeasure (kSamplePairBootLaw hG z n T) :=
  have : ∀ j, Nonempty (Fin (n j) → Fin N) := fun _ => ⟨fun _ => ⟨0, hN⟩⟩
  isProbabilityMeasure_unifLaw _

/-- **The bootstrap critical value** for a statistic `T` of the pairwise array: the upper
`α`-quantile `inf {t : P_Ẑ(T > t) ≤ α}` of `kSamplePairBootLaw`. -/
noncomputable def kSamplePairBootCritVal (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (z : Fin N → 𝒳) (n : Fin k → ℕ) (T : LInf (Fin k × Fin k × 𝓕) → ℝ) (α : ℝ) : ℝ :=
  upperQuantile (kSamplePairBootLaw hG z n T) α

end Statistic

/-- Critical values from conditional laws that are eventually probability measures. -/
private theorem tendstoOuterProb_upperQuantile_of_eventually_pair {L : Measure ℝ}
    [IsProbabilityMeasure L] {α c : ℝ}
    (hc : IsStrictUpperQuantile L α c) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {κ : ι → Ω → Measure ℝ}
    (hκ : ∀ᶠ i in l, ∀ ω, IsProbabilityMeasure (κ i ω)) (h : CondWeakConvOuterProb μ κ l L) :
    TendstoOuterProb μ (fun i ω => upperQuantile (κ i ω) α) l fun _ => c := by
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := exists_pos_forall_dBL_lt_abs_upperQuantile_sub_le hc hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((condWeakConvOuterProb_iff.1 h) (δ / 2) (half_pos hδ))
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hκ] with i hi
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  exact absurd (hq _ (hi ω) (hlt.trans_lt (half_lt_self hδ))) (not_le.2 hω)

/-- Convergence of the weights `√(nⱼ/N)` from that of the proportions. -/
theorem tendsto_kSampleWeight {k : ℕ} {ι : Type*} {l : Filter ι} {n : ι → Fin k → ℕ}
    {r : Fin k → ℝ} (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j))) :
    Tendsto (fun i => kSampleWeight (n i)) l (𝓝 fun j => Real.sqrt (r j)) :=
  tendsto_pi_nhds.2 fun j => (Real.continuous_sqrt.tendsto _).comp (hr j)

/-! ### Conditional convergence of the bootstrap statistics -/

section Conditional

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} [Nonempty 𝓕]
  (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {νP : Measure (LInf 𝓕)} [IsProbabilityMeasure νP]
  (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
  {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ}
  (hmP : ∀ d (c : Fin d → 𝓕), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
  {k : ℕ} [NeZero k] {r : Fin k → ℝ} {ν : Measure (LInf (Fin k × Fin k × 𝓕))}
  [IsProbabilityMeasure ν]
  (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin k × Fin k × 𝓕)), IsCompact K ∧
    ENNReal.ofReal (1 - ε) ≤ ν K)
  (hmν : ∀ d (c : Fin d → Fin k × Fin k × 𝓕), ν.map (coordVec c) =
    (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
      (kSamplePairVec (fun j => Real.sqrt (r j)) (fun a => (c a).1) (fun a => (c a).2.1)))
  {T : LInf (Fin k × Fin k × 𝓕) → ℝ} (hT : Continuous T)
include hG htP hmP htν hmν hT

/-- **Uniform closeness of the bootstrap law of a pairwise statistic.** Let `ν_P` be tight with
centred Gaussian marginals `N(0, S c)`, `ν` the null limit of the pairwise array for proportions
`r` (marginals of `(√r_{jₐ} Zᵢₐ(a) − √r_{iₐ} Zⱼₐ(a))ₐ`, `Zⱼ` i.i.d. `N(0, S)`), and `T`
continuous. For every `ε > 0` there is `δ > 0` such that, for all pooled data `z` of any size
`N > 0` and all sizes `n` whose weights `√(nⱼ/∑ₗ nₗ)` are within `δ` of `√rⱼ`, if each
one-sample bootstrap law `poolBootLawLInf hG z nⱼ` is within `δ` of `ν_P` in `d_BL`, then the
conditional law of `T(kSamplePairBootProc)` is within `ε` of `ν ∘ T⁻¹`. -/
theorem exists_pos_forall_dBL_kSamplePairBootLaw_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (z : Fin N → 𝒳) (n : Fin k → ℕ), 0 < N →
      (∀ j, |kSampleWeight n j - Real.sqrt (r j)| < δ) →
      (∀ j, dBL (poolBootLawLInf hG z (n j)) νP < δ) →
      dBL (kSamplePairBootLaw hG z n T) (ν.map T) < ε := by
  by_contra hcon
  push Not at hcon
  choose N z n hN hw hδ hε' using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hne : ∀ m j, Nonempty (Fin (n m j) → Fin (N m)) := fun m j => ⟨fun _ => ⟨0, hN m⟩⟩
  have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : ∀ j, Tendsto (fun m => dBL (poolBootLawLInf hG (z m) (n m j)) νP) atTop (𝓝 0) :=
    fun j => squeeze_zero (fun m => dBL_nonneg _ _) (fun m => (hδ m j).le) h0
  have hu : Tendsto (fun m => kSampleWeight (n m)) atTop (𝓝 fun j => Real.sqrt (r j)) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _) (fun m => (hw m j).le) h0
  have h := tendsto_dBL_unifLaw_kSamplePairMap
    (T := fun m j => Fin (n m j) → Fin (N m)) (fun m j => resampleProcLInf hG (z m))
    (fun m j => kSampleWeight_mem_Icc (n m) j) hu htP hmP htν hmν ha hT
  obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact absurd (hε' m) (not_le.2 hm)

/-- **Conditional weak convergence of the bootstrap pairwise statistics in outer
probability.** Along any filter, let pooled data `z_α(ω)` of sizes `N_α > 0` (eventually) and
sample sizes `n_α` with `n_{αj}/∑ₗ n_{αl} → rⱼ` be given. If for every `j` the conditional law of
the one-sample bootstrap process `√n_{αj}(ℙ̂ⱼ − ℍ_N)` converges to `ν_P` in outer probability
(Theorem 3.8.6 with resample size `nⱼ`), then the conditional law of `T` of the bootstrap
pairwise array converges in outer probability to `ν ∘ T⁻¹`. -/
theorem condWeakConvOuterProb_kSamplePairBootLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin k → ℕ} (hN : ∀ᶠ i in l, 0 < N i)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j)))
    (h : ∀ j, CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG (z i ω) (n i j)) l νP) :
    CondWeakConvOuterProb μ (fun i ω => kSamplePairBootLaw hG (z i ω) (n i) T) l
      (ν.map T) := by
  simp only [condWeakConvOuterProb_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := exists_pos_forall_dBL_kSamplePairBootLaw_lt hG htP hmP htν hmν hT hε
  have hsum : Tendsto (fun i => ∑ j, μ {ω | δ / 2 < dBL (poolBootLawLInf hG (z i ω) (n i j)) νP})
      l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin k))
      fun j _ => h j (δ / 2) (half_pos hδ)
  have hw : ∀ᶠ i in l, ∀ j, |kSampleWeight (n i) j - Real.sqrt (r j)| < δ :=
    eventually_all.2 fun j => by
      have := ((tendsto_pi_nhds.1 (tendsto_kSampleWeight hr)) j).eventually
        (Metric.ball_mem_nhds _ hδ)
      simpa [Real.dist_eq] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hN, hw] with i hNi hwi
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  push Not at hc
  exact lt_asymm hω (hunif _ _ _ hNi hwi fun j => (hc j).trans_lt (half_lt_self hδ))

/-- **Almost sure conditional convergence of the bootstrap pairwise statistics**: if the
conditional laws of the one-sample bootstrap processes converge to `ν_P` almost surely
(Theorem 3.8.7 with resample size `nⱼ`), so does the conditional law of `T` of the bootstrap
pairwise array to `ν ∘ T⁻¹`. -/
theorem ae_tendsto_dBL_kSamplePairBootLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin k → ℕ} (hN : ∀ᶠ i in l, 0 < N i)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j)))
    (h : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG (z i ω) (n i j)) νP) l
      (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (kSamplePairBootLaw hG (z i ω) (n i) T) (ν.map T)) l
      (𝓝 0) := by
  filter_upwards [ae_all_iff.2 h] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := exists_pos_forall_dBL_kSamplePairBootLaw_lt hG htP hmP htν hmν hT hε
  have hev : ∀ᶠ i in l, ∀ j, dBL (poolBootLawLInf hG (z i ω) (n i j)) νP < δ :=
    eventually_all.2 fun j => (hω j).eventually (gt_mem_nhds hδ)
  have hw : ∀ᶠ i in l, ∀ j, |kSampleWeight (n i) j - Real.sqrt (r j)| < δ :=
    eventually_all.2 fun j => by
      have := ((tendsto_pi_nhds.1 (tendsto_kSampleWeight hr)) j).eventually
        (Metric.ball_mem_nhds _ hδ)
      simpa [Real.dist_eq] using this
  filter_upwards [hev, hN, hw] with i hi hNi hwi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)]
  exact hunif _ _ _ hNi hwi hi

/-- **Convergence of the bootstrap critical values in outer probability**: under the
hypotheses of `condWeakConvOuterProb_kSamplePairBootLaw`, if `ν ∘ T⁻¹` crosses `α` strictly at
`c`, then `ĉ_α → c` in outer probability. -/
theorem tendstoOuterProb_kSamplePairBootCritVal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin k → ℕ} (hN : ∀ᶠ i in l, 0 < N i)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j)))
    (h : ∀ j, CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG (z i ω) (n i j)) l νP)
    {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map T) α c) :
    TendstoOuterProb μ (fun i ω => kSamplePairBootCritVal hG (z i ω) (n i) T α) l
      fun _ => c :=
  have : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  tendstoOuterProb_upperQuantile_of_eventually_pair hc
    (hN.mono fun _ hi _ => isProbabilityMeasure_kSamplePairBootLaw hG hi _ _ _)
    (condWeakConvOuterProb_kSamplePairBootLaw hG htP hmP htν hmν hT hN hr h)

/-- **Almost sure convergence of the bootstrap critical values**: under the hypotheses of
`ae_tendsto_dBL_kSamplePairBootLaw` and a strict crossing of `ν ∘ T⁻¹` at `c`, `ĉ_α → c` almost
surely. -/
theorem ae_tendsto_kSamplePairBootCritVal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin k → ℕ} (hN : ∀ᶠ i in l, 0 < N i)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j)))
    (h : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG (z i ω) (n i j)) νP) l
      (𝓝 0)) {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map T) α c) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => kSamplePairBootCritVal hG (z i ω) (n i) T α) l (𝓝 c) := by
  filter_upwards [ae_tendsto_dBL_kSamplePairBootLaw hG htP hmP htν hmν hT hN hr h] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := exists_pos_forall_dBL_lt_abs_upperQuantile_sub_le hc (half_pos hε)
  filter_upwards [hω.eventually (gt_mem_nhds hδ), hN] with i hi hNi
  rw [Real.dist_eq]
  exact (hq _ (isProbabilityMeasure_kSamplePairBootLaw hG hNi _ _ _) hi).trans_lt
    (half_lt_self hε)

end Conditional

/-! ### The tests under the null hypothesis -/

section Level

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Asymptotic level of the bootstrap tests of Problem 3.8.3.** Under the null hypothesis,
with `k ≥ 1` independent samples from `P` on the product of canonical spaces, every `nⱼ → ∞`
and `nⱼ/N → rⱼ`, let `ν_P` be the limit of the empirical process (tight, centred Gaussian
marginals `N(0, S c)`) and `ν` the null limit of the pairwise array (`weakConv_kSamplePairProc`),
and let `T` be a continuous statistic of the array (for instance `kSamplePairSumNorm` or `‖·‖`).
If the conditional laws of the one-sample bootstrap processes `√nⱼ(ℙ̂ⱼ − ℍ_N)` of the pooled
sample converge to `ν_P` in outer probability, and `ν ∘ T⁻¹` crosses `α` strictly at `c` without
an atom there, then `ĉ_α → c` in outer probability and `P*(T > ĉ_α) → α`. -/
theorem tendsto_measure_kSamplePairBootCritVal_lt {k : ℕ} [NeZero k] [Nonempty 𝓕]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hB : IsPointwiseCentredBounded P 𝓕) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {νP : Measure (LInf 𝓕)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    (hwP : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop νP)
    {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ}
    (hmP : ∀ d (c : Fin d → 𝓕), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {r : Fin k → ℝ} {ν : Measure (LInf (Fin k × Fin k × 𝓕))} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin k × Fin k × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → Fin k × Fin k × 𝓕), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
        (kSamplePairVec (fun j => Real.sqrt (r j)) (fun a => (c a).1) (fun a => (c a).2.1)))
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → Fin k → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j)))
    (hboot : ∀ j, CondWeakConvOuterProb (Measure.pi fun _ : Fin k => canonLaw P)
      (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l νP)
    {T : LInf (Fin k × Fin k × 𝓕) → ℝ} (hT : Continuous T)
    {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map T) α c) (hatom : ν.map T {c} = 0) :
    TendstoOuterProb (Measure.pi fun _ : Fin k => canonLaw P)
        (fun i ω => kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) T α) l
        (fun _ => c) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin k => canonLaw P)
        {ω | kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) T α <
          T (kSamplePairProc hB (n i) ω)}) l (𝓝 (ENNReal.ofReal α)) := by
  have hpos : ∀ᶠ i in l, 0 < ∑ j, n i j := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => Nat.zero_le (n i j))
      (Finset.mem_univ 0))
  have hĉ := tendstoOuterProb_kSamplePairBootCritVal hG htP hmP htν hmν hT
    (N := fun i => ∑ j, n i j) (z := fun i ω => kSamplePool (n i) ω) hpos hr hboot hc
  refine ⟨hĉ, ?_⟩
  obtain ⟨ν', hν', htν', hw', hmν', -, -⟩ := weakConv_kSamplePairProc hFm hB htP hwP hmP hn hr
  have : IsProbabilityMeasure ν' := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d c => by
    rw [hmν', hmν]
  rw [heq] at hw'
  have hνn : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  have h := tendsto_measure_lt_of_weakConv (hw'.map hT) hĉ hatom
  rwa [hc.measure_Ioi_eq hatom] at h

end Level

/-! ### The limit and its dependence on the proportions -/

section Limit

variable {k : ℕ} {I : Type*}

/-- The covariance of a single entry `(i, j)`, `i ≠ j`: `(uⱼ² + uᵢ²) S`. -/
theorem kSamplePairCov_single {S : Matrix (Fin 1) (Fin 1) ℝ} (u : Fin k → ℝ) {i j : Fin k}
    (hij : i ≠ j) :
    kSamplePairCov u (fun _ => i) (fun _ => j) S 0 0 = (u j ^ 2 + u i ^ 2) * S 0 0 := by
  rw [kSamplePairCov_apply]
  congr 1
  rw [Fintype.sum_eq_add i j hij fun l hl => by
    simp [kSamplePairCoef, Ne.symm hl.1, Ne.symm hl.2]]
  simp [kSamplePairCoef, hij, Ne.symm hij]
  ring

private theorem quad_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ) : EuclideanSpace ℝ (Fin 1)).ofLp ⬝ᵥ
      M *ᵥ (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ) : EuclideanSpace ℝ (Fin 1)).ofLp = M 0 0 := by
  simp [dotProduct, Matrix.mulVec]

private theorem quad_one' (M : Matrix (Fin 1) (Fin 1) ℝ) :
    (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ M *ᵥ (fun _ : Fin 1 => (1 : ℝ)) = M 0 0 := by
  simp [dotProduct, Matrix.mulVec]

/-- **The null limit of Problem 3.8.3 depends on the limiting proportions.** Let `ν` and `ν'`
be laws on `ℓ^∞(Fin k × Fin k × I)` with the marginals of the null limit of the pairwise array
(`weakConv_kSamplePairProc`) for proportions `r` and `r'` respectively, written in Gaussian
form (`map_kSamplePairVec_pi_multivariateGaussian`). If `S(f, f) > 0` for some `f` and
`rᵢ + rⱼ ≠ r'ᵢ + r'ⱼ` for some `i ≠ j`, then `ν ≠ ν'`: the entry `(i, j, f)` is
`N(0, (rᵢ + rⱼ) S(f, f))` under `ν`. For `k = 2` (when `∑ⱼ rⱼ = ∑ⱼ r'ⱼ = 1`) the condition never
holds; for `k ≥ 3` it does, e.g. `r = (1/6, 1/3, 1/2)` and `r' = (1/3, 1/3, 1/3)` at
`(i, j) = (0, 1)` (`ne_kSamplePairLimit_ratHalfLine`). -/
theorem ne_of_map_coordVec_kSamplePair {S : ∀ d : ℕ, (Fin d → I) → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ d c, (S d c).PosSemidef) {r r' : Fin k → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (hr0' : ∀ j, 0 ≤ r' j) {ν ν' : Measure (LInf (Fin k × Fin k × I))}
    (hmν : ∀ d (c : Fin d → Fin k × Fin k × I), ν.map (coordVec c) = multivariateGaussian 0
      (kSamplePairCov (fun j => Real.sqrt (r j)) (fun a => (c a).1) (fun a => (c a).2.1)
        (S d fun a => (c a).2.2)))
    (hmν' : ∀ d (c : Fin d → Fin k × Fin k × I), ν'.map (coordVec c) = multivariateGaussian 0
      (kSamplePairCov (fun j => Real.sqrt (r' j)) (fun a => (c a).1) (fun a => (c a).2.1)
        (S d fun a => (c a).2.2)))
    {i j : Fin k} (hij : i ≠ j) {f : I} (hf : 0 < S 1 (fun _ => f) 0 0)
    (hne : r i + r j ≠ r' i + r' j) : ν ≠ ν' := by
  rintro rfl
  have h := congrArg (fun m => charFun m (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ)))
    ((hmν 1 fun _ => (i, j, f)).symm.trans (hmν' 1 fun _ => (i, j, f)))
  simp only [charFun_multivariateGaussian (posSemidef_kSamplePairCov (hS _ _) _ _ _),
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub] at h
  rw [quad_one', quad_one'] at h
  rw [kSamplePairCov_single _ hij, kSamplePairCov_single _ hij] at h
  have hc : ∀ a : ℝ, -((a : ℂ) / 2) = ((-(a / 2) : ℝ) : ℂ) := fun a => by push_cast; ring
  simp only [hc, ← Complex.ofReal_exp] at h
  have h3 := Real.exp_injective (Complex.ofReal_injective h)
  rw [Real.sq_sqrt (hr0 _), Real.sq_sqrt (hr0 _), Real.sq_sqrt (hr0' _),
    Real.sq_sqrt (hr0' _)] at h3
  have h4 : (r j + r i) * S 1 (fun _ => f) 0 0 = (r' j + r' i) * S 1 (fun _ => f) 0 0 := by
    linarith
  exact hne (by linarith [mul_right_cancel₀ hf.ne' h4])

/-- **Strict crossing and no atom for the supremum statistic of Problem 3.8.3.** With at least
two samples, proportions `r ≥ 0` summing to `1`, and `S(f, f) > 0` for some `f`, the norm (the
statistic `sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`) of a tight law `ν` with the marginals of
the null limit has, for every `α ∈ (0, 1)`, a strict crossing at its upper `α`-quantile, which is
positive and carries no atom (Corollary A.2.10, through
`isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`: the limit is a tight centred
Gaussian law, and some entry `(i, j, f)` has variance `(rᵢ + rⱼ) S(f, f) > 0`). -/
theorem isStrictUpperQuantile_map_norm_kSamplePair
    {S : ∀ d : ℕ, (Fin d → I) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    {r : Fin (k + 2) → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∑ j, r j = 1)
    {ν : Measure (LInf (Fin (k + 2) × Fin (k + 2) × I))} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin (k + 2) × Fin (k + 2) × I)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → Fin (k + 2) × Fin (k + 2) × I), ν.map (coordVec c) =
      multivariateGaussian 0 (kSamplePairCov (fun j => Real.sqrt (r j)) (fun a => (c a).1)
        (fun a => (c a).2.1) (S d fun a => (c a).2.2)))
    {f : I} (hf : 0 < S 1 (fun _ => f) 0 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧ ν.map (‖·‖) {upperQuantile (ν.map (‖·‖)) α} = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < r i := by
    by_contra h
    push Not at h
    have : ∑ j, r j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hr0 j)
    linarith
  obtain ⟨j, hj⟩ := exists_ne i
  have hmarg : ∀ d (c : Fin d → Fin (k + 2) × Fin (k + 2) × I), ∃ S' : Matrix (Fin d) (Fin d) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S' := fun d c => ⟨_, hmν d c⟩
  have hne : ν ≠ Measure.dirac 0 := by
    refine ne_dirac_zero_of_map_coordVec_eq (posSemidef_kSamplePairCov (hS _ _) _ _ _)
      (hmν 1 fun _ => (i, j, f)) (x := WithLp.toLp 2 fun _ => (1 : ℝ)) ?_
    rw [quad_one, kSamplePairCov_single _ (Ne.symm hj), Real.sq_sqrt (hr0 _),
      Real.sq_sqrt (hr0 _)]
    exact mul_pos (by linarith [hr0 j]) hf
  exact ⟨isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν hmarg hα0 hα1,
    upperQuantile_map_norm_pos_of_isTight htν hmarg hne hα0 hα1,
    measure_singleton_map_norm_eq_zero_of_isTight htν hmarg hne _⟩

end Limit

end EmpiricalProcess
