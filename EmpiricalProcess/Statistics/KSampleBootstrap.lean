/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSample
import EmpiricalProcess.Statistics.Permutation
import EmpiricalProcess.Statistics.CriticalValues

/-!
# Bootstrap critical values for the `k`-sample statistic

van der Vaart and Wellner (2023), Problem 3.8.2 (p. 512, last sentence: critical values for a
test based on `‖K‖_𝓕` can be set "both by a permutation and a bootstrap procedure"), with the
bootstrap of §3.8.2 (pp. 510–511). As in `EmpiricalProcess.Statistics.KSample`, there are
`k + 1` samples (the book's `k`) and the null limit is `∑_{j=1}^{k} 𝔾ⱼ²`.

Samples `X_{j1}, …, X_{j,nⱼ}` (`j = 0, …, k`) are pooled into `z = (z₁, …, z_N)`; `ℍ_N` is the
pooled empirical measure. The pooled bootstrap draws, independently for each `j`, an i.i.d.
sample of size `nⱼ` from `ℍ_N` (index maps `Jⱼ : Fin nⱼ → Fin N`, uniform); `ℙ̂ⱼ` is its
empirical measure and `ℍ̂` the empirical measure of all `∑ⱼ nⱼ` bootstrap values. The bootstrap
statistic is `K̂ = ∑ⱼ nⱼ (ℙ̂ⱼ − ℍ̂)²` (`kSampleBootProc_apply`), the bootstrap version of
`K = ∑ⱼ nⱼ (ℙ_{j,nⱼ} − ℍ_N)²` of `EmpiricalProcess.Statistics.KSample`, and the critical value is
the upper `α`-quantile of the conditional law of `‖K̂‖_𝓕` given `z`.

## Main results

* `pi_unifLaw`: the product of uniform laws on finite sets is the uniform law on the product.
* `tendsto_dBL_unifLaw_norm_kSampleChiSqMap` (deterministic core): if independent random
  elements `Ĝ_{α,j}` of `ℓ^∞(𝓕)` with finite uniform laws have laws converging in `d_BL` to a
  tight law `ν_P` with centered Gaussian marginals, and `u_α` are unit vectors, then the law of
  `‖∑ⱼ (Ĝⱼ − uⱼ ∑ₗ uₗ Ĝₗ)²‖_𝓕` converges in `d_BL` to `L = ν ∘ ‖·‖⁻¹`, where `ν` is the null
  limit of Problem 3.8.2 (marginals of `∑_{j<k} 𝔾ⱼ²`). No convergence of `u_α` is needed.
* `exists_pos_forall_dBL_kSampleBootLaw_lt`: the uniform form: `d_BL` of the conditional law of
  `‖K̂‖_𝓕` from `L` is below `ε` whenever the `k + 1` one-sample bootstrap laws are within `δ` of
  `ν_P`, for every pooled sample and all sizes with `N > 0` and `∑ⱼ nⱼ > 0`.
* `condWeakConvOuterProb_kSampleBootLaw`, `ae_tendsto_dBL_kSampleBootLaw`: **conditional weak
  convergence of the bootstrap statistic to the null limit of `‖K‖_𝓕`**, in outer probability
  and almost surely, from the conditional convergence of the `k + 1` one-sample bootstrap
  processes `√nⱼ(ℙ̂ⱼ − ℍ_N)` (the conclusion of Theorems 3.8.6, resp. 3.8.7, with resample size
  `nⱼ`). It holds for any data, any sizes and any filter.
* `kSampleBootCritVal`, `tendstoOuterProb_kSampleBootCritVal`, `ae_tendsto_kSampleBootCritVal`:
  the bootstrap critical values converge to the upper `α`-quantile `c` of `L`.
* `tendsto_measure_kSampleBootCritVal_lt`: **asymptotic level** of the test rejecting for
  `‖K‖_𝓕 > ĉ` under the null hypothesis on the product of canonical spaces:
  `P*(‖K‖_𝓕 > ĉ) → α`.

## Deviations and conditions

* The bootstrap convergence of each one-sample process `√nⱼ(ℙ̂ⱼ − ℍ_N)` (Theorems 3.8.6–3.8.7
  with resample size `nⱼ`) enters as a hypothesis on the conditional laws
  `poolBootLawLInf hG z nⱼ`. Under the null hypothesis it is discharged in
  `EmpiricalProcess.Statistics.KSampleBootstrapNull` from the library's Theorem 3.8.6.
* The book draws one bootstrap sample of size `N` from `ℍ_N` and splits it into blocks of sizes
  `nⱼ`; here the blocks are drawn as `k + 1` independent index maps, which is the same law for
  `N = ∑ⱼ nⱼ` (`unifLaw_kSampleBootStat_split`).
* The critical value needs a strict crossing of `L` at `c` (`IsStrictUpperQuantile`), and the
  exact level needs `L{c} = 0`; both are hypotheses here (the law of the norm of the
  non-Gaussian limit `∑ⱼ 𝔾ⱼ²` is not analysed). For two samples (`k = 1`) they are discharged in
  `EmpiricalProcess.Statistics.KSampleBootstrapNull`.
* Probabilities of events in the data are outer probabilities; no measurability of the
  statistic or the critical values is assumed.

See also `EmpiricalProcess.Statistics.KSamplePermutation` and
`EmpiricalProcess.Statistics.KSamplePermutationNull` for the permutation critical values of
Problem 3.8.2 (the joint conditional law of the `k + 1` permutation blocks is not a product law;
a central limit theorem for the dependent blocks is used there).

Consistency of the test against fixed alternatives is in
`EmpiricalProcess.Statistics.KSampleAlternatives`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace EmpiricalProcess

attribute [local instance] isProbabilityMeasure_unifLaw

/-! ### Uniform laws on finite products -/

section UnifPi

/-- A uniform law of a measurable set: `(card W)⁻¹ ∑_w 1_s(f w)`. -/
theorem unifLaw_apply_eq_sum {W B : Type*} [Fintype W] [MeasurableSpace B] (f : W → B)
    {s : Set B} (hs : MeasurableSet s) :
    unifLaw f s = (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, s.indicator 1 (f w) := by
  simp only [unifLaw, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]

private theorem inv_prod_natCast_eq {κ : Type*} (s : Finset κ) (c : κ → ℕ) :
    (∏ j ∈ s, (c j : ℝ≥0∞))⁻¹ = ∏ j ∈ s, (c j : ℝ≥0∞)⁻¹ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ENNReal.mul_inv
      (Or.inr (ENNReal.prod_ne_top fun j _ => ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)), ih]

/-- **The product of uniform laws is the uniform law on the product**: for maps `aⱼ : Tⱼ → Eⱼ`
on finite nonempty sets, `⊗ⱼ unifLaw aⱼ = unifLaw (t ↦ (aⱼ(tⱼ))ⱼ)`, i.e. independent uniform
indices `tⱼ` are a uniform index `t` on `∏ⱼ Tⱼ`. -/
theorem pi_unifLaw {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → Type*} [∀ j, Fintype (T j)]
    [∀ j, Nonempty (T j)] {E : κ → Type*} [∀ j, MeasurableSpace (E j)] (a : ∀ j, T j → E j) :
    Measure.pi (fun j => unifLaw (a j)) = unifLaw fun t : (∀ j, T j) => fun j => a j (t j) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [unifLaw_apply_eq_sum _ (MeasurableSet.univ_pi hs)]
  simp only [unifLaw_apply_eq_sum _ (hs _)]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod,
    inv_prod_natCast_eq]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : ∀ j, a j (t j) ∈ s j
  · rw [Set.indicator_of_mem (show (fun j => a j (t j)) ∈ univ.pi s from fun j _ => h j)]
    simp [Set.indicator_of_mem (h _)]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [Set.indicator_of_notMem (show (fun j => a j (t j)) ∉ univ.pi s from
      fun hm => hj (hm j (mem_univ j))), Finset.prod_eq_zero (Finset.mem_univ j)
      (Set.indicator_of_notMem hj _)]

end UnifPi

/-! ### Tools for independent finite components -/

section Tools

/-- Asymptotic tightness passes from one coordinate of a product of varying probability
spaces. -/
private theorem asymptoticallyTight_comp_eval_pi' {ι : Type*} {l : Filter ι} {κ : Type*}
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

/-- Independent components whose laws converge, composed with a continuous map with a
convergent deterministic parameter: `∫ h(Φ(uα, y)) d(⊗ⱼ pⱼα)(y) → ∫ h(Φ(u₀, y)) d(⊗ⱼ pⱼ)(y)`. -/
private theorem tendsto_integral_pi_map_of_tendsto {ι : Type*} {l : Filter ι} {κ : Type*}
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

end Tools

/-! ### The deterministic core -/

section Core

variable {I : Type*} {k : ℕ}

/-- Coordinates of a unit vector lie in `[-1, 1]`. -/
private theorem mem_Icc_of_sum_sq_eq_one {u : Fin (k + 1) → ℝ} (hu : ∑ j, u j ^ 2 = 1)
    (j : Fin (k + 1)) : u j ∈ Icc (-1 : ℝ) 1 := by
  have h : u j ^ 2 ≤ 1 := hu ▸ Finset.single_le_sum (fun l _ => sq_nonneg (u l))
    (Finset.mem_univ j)
  exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h)

/-- `d_BL` convergence of finite uniform laws is weak convergence of the maps under the uniform
law of the index. -/
private theorem weakConv_unifLaw_id_of_tendsto_dBL {B : Type*} [PseudoMetricSpace B]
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

/-- Weak convergence of real maps under the uniform law of a finite index is `d_BL`
convergence of their uniform laws. -/
private theorem tendsto_dBL_unifLaw_of_weakConv {T : ℕ → Type*} [∀ i, Fintype (T i)]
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

/-- The law of `(Yⱼ(tⱼ))ⱼ` for independent uniform `tⱼ`. -/
private theorem map_pi_unifLaw_id {κ : Type*} [Fintype κ] {T : κ → Type*}
    [∀ j, Fintype (T j)] [∀ j, Nonempty (T j)] [∀ j, MeasurableSpace (T j)]
    [∀ j, MeasurableSingletonClass (T j)] {E : Type*} [MeasurableSpace E] (Y : ∀ j, T j → E) :
    (Measure.pi fun j => unifLaw (id : T j → T j)).map (fun ω j => Y j (ω j)) =
      Measure.pi fun j => unifLaw (Y j) := by
  rw [Measure.pi_map_pi (f := Y) fun j => (measurable_of_finite _).aemeasurable]
  congr 1
  funext j
  rw [map_unifLaw _ (measurable_of_finite _)]
  rfl

private lemma continuous_kSampleQuad_fixed {k d : ℕ} (u : Fin k → ℝ) :
    Continuous (kSampleQuad (d := d) u) := by
  unfold kSampleQuad
  fun_prop

/-- **The marginals of the deterministic core**: the finite-dimensional marginals of
`∑ⱼ (Ĝⱼ − uⱼ ∑ₗ uₗ Ĝₗ)²` converge to those of `∑_{j<k} 𝔾ⱼ²`, by passing to ultrafilters (along
which the unit vectors `u` converge) and the rotation invariance of i.i.d. Gaussian vectors. -/
private theorem weakConv_coordVec_kSampleChiSqMap {T : ℕ → Fin (k + 1) → Type*}
    [∀ i j, Fintype (T i j)] [∀ i j, Nonempty (T i j)] [∀ i j, MeasurableSpace (T i j)]
    [∀ i j, MeasurableSingletonClass (T i j)] (a : ∀ i j, T i j → LInf I)
    {u : ℕ → Fin (k + 1) → ℝ} (hu : ∀ i, ∑ j, u i j ^ 2 = 1) {νP : Measure (LInf I)}
    (hW : ∀ j, WeakConv (fun i => unifLaw (id : T i j → T i j)) (fun i => a i j) atTop νP)
    {d : ℕ} (c : Fin d → I) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hmP : νP.map (coordVec c) = multivariateGaussian 0 S) :
    WeakConv (fun i => Measure.pi fun j => unifLaw (id : T i j → T i j))
      (fun i ω => coordVec c (kSampleChiSqMap (u i) fun j => a i j (ω j))) atTop
      ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map kSampleSqSum) := by
  intro f
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hu_mem : ∀ i j, u i j ∈ Icc (-1 : ℝ) 1 := fun i j => mem_Icc_of_sum_sq_eq_one (hu i) j
  have hK : IsCompact (univ.pi fun _ : Fin (k + 1) => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hle : ↑(U.map u) ≤ 𝓟 (univ.pi fun _ : Fin (k + 1) => Icc (-1 : ℝ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (univ_mem' fun i => fun j _ => hu_mem i j)
  obtain ⟨u₀, -, hu₀⟩ := hK.ultrafilter_le_nhds _ hle
  rw [Ultrafilter.coe_map] at hu₀
  have hsum : ∑ j, u₀ j ^ 2 = 1 := by
    have h1 : Tendsto (fun i => ∑ j, u i j ^ 2) U (𝓝 (∑ j, u₀ j ^ 2)) :=
      ((continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).tendsto u₀).comp hu₀
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun i => (hu i).symm)
  let p : ℕ → Fin (k + 1) → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun i j =>
    ⟨unifLaw fun x => coordVec c (a i j x), inferInstance⟩
  let p₀ : Fin (k + 1) → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun _ =>
    ⟨multivariateGaussian 0 S, inferInstance⟩
  have hp : ∀ j, Tendsto (fun i => p i j) U (𝓝 (p₀ j)) := by
    intro j
    have hWc := (hW j).map (continuous_coordVec c)
    rw [hmP] at hWc
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_).mono_left hU
    refine (hWc g).congr fun i => ?_
    rw [outerExp_comp_eq_integral_map (measurable_of_finite _) g,
      map_unifLaw _ (measurable_of_finite _)]
    rfl
  have hcore := tendsto_integral_pi_map_of_tendsto hp hu₀
    (Φ := fun q => kSampleQuad q.1 q.2) continuous_kSampleQuad f
  have hstep : ∀ i, outerExp (Measure.pi fun j => unifLaw (id : T i j → T i j))
      (fun ω => f (coordVec c (kSampleChiSqMap (u i) fun j => a i j (ω j)))) =
      ∫ y, f (kSampleQuad (u i) y) ∂Measure.pi fun j => (p i j : Measure _) := by
    intro i
    simp only [coordVec_kSampleChiSqMap]
    have hY : Measurable fun (ω : ∀ j, T i j) (j : Fin (k + 1)) => coordVec c (a i j (ω j)) :=
      measurable_of_finite _
    have hc : Continuous (kSampleQuad (d := d) (u i)) :=
      continuous_kSampleQuad_fixed (u i)
    have h1 := outerExp_comp_eq_integral_map
      (μ' := Measure.pi fun j => unifLaw (id : T i j → T i j)) hY (f.compContinuous ⟨_, hc⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h1
    rw [h1, map_pi_unifLaw_id (fun j x => coordVec c (a i j x))]
    rfl
  have hc₀ : Continuous (kSampleQuad (d := d) u₀) :=
    continuous_kSampleQuad_fixed u₀
  have hlim : ∫ x, f x ∂((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      kSampleSqSum) = ∫ y, f (kSampleQuad u₀ y) ∂Measure.pi fun j => (p₀ j : Measure _) := by
    rw [← map_kSampleQuad_pi_multivariateGaussian hS hsum,
      integral_map hc₀.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  rw [hlim]
  exact hcore.congr fun i => (hstep i).symm

/-- **Deterministic core of the bootstrap for Problem 3.8.2.** For each `i ∈ ℕ` and
`j = 0, …, k` let `a_{ij} : T_{ij} → ℓ^∞(I)` be a map on a finite nonempty set, so that
`unifLaw a_{ij}` is the law of `a_{ij}(t)` for uniform `t`, and let `u_i` be unit vectors in
`ℝ^{k+1}`. Suppose `d_BL(unifLaw a_{ij}, ν_P) → 0` for every `j`, where `ν_P` is tight with
centered Gaussian marginals `N(0, S c)`, and let `ν` be a tight law whose marginal at `c` is the
law of `∑_{j<k} Zⱼ²` for i.i.d. `Zⱼ ∼ N(0, S c)`. Then, for independent uniform indices `tⱼ`,
the law of `‖∑ⱼ (a_{ij}(tⱼ) − u_{ij} ∑ₗ u_{il} a_{il}(tₗ))²‖` converges to `ν ∘ ‖·‖⁻¹` in `d_BL`.
The weights `u_i` need not converge. -/
theorem tendsto_dBL_unifLaw_norm_kSampleChiSqMap [Nonempty I] {T : ℕ → Fin (k + 1) → Type*}
    [∀ i j, Fintype (T i j)] [∀ i j, Nonempty (T i j)] [∀ i j, MeasurableSpace (T i j)]
    [∀ i j, MeasurableSingletonClass (T i j)] (a : ∀ i j, T i j → LInf I)
    {u : ℕ → Fin (k + 1) → ℝ} (hu : ∀ i, ∑ j, u i j ^ 2 = 1)
    {νP : Measure (LInf I)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf I), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → I) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hmP : ∀ d (c : Fin d → I), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ν : Measure (LInf I)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf I), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → I), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum)
    (ha : ∀ j, Tendsto (fun i => dBL (unifLaw (a i j)) νP) atTop (𝓝 0)) :
    Tendsto (fun i => dBL (unifLaw fun t : (∀ j, T i j) =>
      ‖kSampleChiSqMap (u i) fun j => a i j (t j)‖) (ν.map (‖·‖))) atTop (𝓝 0) := by
  classical
  have hW : ∀ j, WeakConv (fun i => unifLaw (id : T i j → T i j)) (fun i => a i j) atTop νP :=
    fun j => weakConv_unifLaw_id_of_tendsto_dBL (fun i => a i j) (ha j)
  have hGpi : ∀ j, AsymptoticallyTight
      (fun i => Measure.pi fun j => unifLaw (id : T i j → T i j))
      (fun i ω => a i j (ω j)) atTop := fun j =>
    asymptoticallyTight_comp_eval_pi' (fun i j => unifLaw (id : T i j → T i j))
      ((hW j).asymptoticallyTight_of_isTight htP)
  have hw : AsymptoticallyTight (fun i => Measure.pi fun j => unifLaw (id : T i j → T i j))
      (fun i _ => u i) atTop :=
    asymptoticallyTight_of_forall_mem_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
      fun i j _ => mem_Icc_of_sum_sq_eq_one (hu i) j
  have hvec := asymptoticallyTight_pi (X := fun j i (ω : ∀ j, T i j) => a i j (ω j)) hGpi
  have hpair := asymptoticallyTight_prod_iff.1 ⟨hw, hvec⟩
  have htight := hpair.comp_continuous (g := fun p => kSampleChiSqMap p.1 p.2)
    continuous_kSampleChiSqMap
  obtain ⟨ν', hν', htν', hwν', hint⟩ := exists_weakConv_of_asymptoticallyTight
    (Lm := fun d c => (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map
      kSampleSqSum) htight fun d c => weakConv_coordVec_kSampleChiSqMap a hu hW c (hS d c)
        (hmP d c)
  have : IsProbabilityMeasure ν' := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d c => by
    rw [map_coordVec_eq (hint d c), hmν]
  rw [heq] at hwν'
  have hνn : IsProbabilityMeasure (ν.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  refine tendsto_dBL_unifLaw_of_weakConv (T := fun i => ∀ j, T i j) _ ?_
  intro g
  refine ((hwν'.map continuous_norm) g).congr fun i => ?_
  rw [pi_unifLaw fun j => (id : T i j → T i j)]
  rfl

end Core

/-! ### The bootstrap statistic -/

section Statistic

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The `k`-sample bootstrap process** for pooled data `z : Fin N → 𝒳`, sizes `nⱼ` and
bootstrap index maps `Jⱼ : Fin nⱼ → Fin N` (the `j`th bootstrap sample is `z(Jⱼ(1)), …,
z(Jⱼ(nⱼ))`): `K̂ = ∑ⱼ (Ĝⱼ − uⱼ ∑ₗ uₗ Ĝₗ)²` with `Ĝⱼ = √nⱼ(ℙ̂ⱼ − ℍ_N)` and `uⱼ = √(nⱼ/∑ₗ nₗ)`;
it equals `∑ⱼ nⱼ (ℙ̂ⱼ − ℍ̂)²` (`kSampleBootProc_apply`). -/
noncomputable def kSampleBootProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ} (z : Fin N → 𝒳)
    (n : Fin k → ℕ) (J : ∀ j, Fin (n j) → Fin N) : LInf 𝓕 :=
  kSampleChiSqMap (kSampleWeight n) fun j => resampleProcLInf hG z (J j)

/-- The algebra of `kSampleProc_apply` for an arbitrary common centre `c`. -/
private theorem sum_chiSq_eq {k : ℕ} (n : Fin k → ℕ) (a : ∀ j, Fin (n j) → ℝ) (c : ℝ) :
    ∑ j, (Real.sqrt (n j) * ((n j : ℝ)⁻¹ * ∑ t, a j t - c) -
        kSampleWeight n j * ∑ l, kSampleWeight n l *
          (Real.sqrt (n l) * ((n l : ℝ)⁻¹ * ∑ t, a l t - c))) *
      (Real.sqrt (n j) * ((n j : ℝ)⁻¹ * ∑ t, a j t - c) -
        kSampleWeight n j * ∑ l, kSampleWeight n l *
          (Real.sqrt (n l) * ((n l : ℝ)⁻¹ * ∑ t, a l t - c))) =
      ∑ j, (n j : ℝ) * ((n j : ℝ)⁻¹ * ∑ t, a j t -
        (∑ l, (n l : ℝ))⁻¹ * ∑ l, ∑ t, a l t) ^ 2 := by
  set N := ∑ l, (n l : ℝ) with hN
  set S : Fin k → ℝ := fun j => ∑ t, a j t with hS
  change ∑ j, _ = ∑ j, (n j : ℝ) * ((n j : ℝ)⁻¹ * S j - N⁻¹ * ∑ l, S l) ^ 2
  have hnS : ∀ l, (n l : ℝ) * ((n l : ℝ)⁻¹ * S l) = S l := fun l =>
    natCast_mul_inv_mul_sum_fin _
  rcases (Finset.sum_nonneg fun l _ => Nat.cast_nonneg (n l) : 0 ≤ N).eq_or_lt with h0 | hpos
  · have hz : ∀ l, (n l : ℝ) = 0 := fun l =>
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => Nat.cast_nonneg (n l)).1 h0.symm l
        (Finset.mem_univ l)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hz j, kSampleWeight]
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hpos.le
  have hsN0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hwl : ∀ l, kSampleWeight n l * Real.sqrt (n l) = n l / Real.sqrt N := fun l => by
    rw [kSampleWeight, Real.sqrt_div (Nat.cast_nonneg _), div_mul_eq_mul_div,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have key : ∑ l, kSampleWeight n l * (Real.sqrt (n l) * ((n l : ℝ)⁻¹ * S l - c)) =
      Real.sqrt N * (N⁻¹ * ∑ l, S l - c) := by
    have e : ∀ l, kSampleWeight n l * (Real.sqrt (n l) * ((n l : ℝ)⁻¹ * S l - c)) =
        (S l - n l * c) / Real.sqrt N := fun l => by
      calc kSampleWeight n l * (Real.sqrt (n l) * ((n l : ℝ)⁻¹ * S l - c))
          = n l / Real.sqrt N * ((n l : ℝ)⁻¹ * S l - c) := by rw [← mul_assoc, hwl]
        _ = ((n l : ℝ) * ((n l : ℝ)⁻¹ * S l) - n l * c) / Real.sqrt N := by ring
        _ = _ := by rw [hnS]
    simp only [e]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hN, div_eq_iff hsN0]
    have e2 : Real.sqrt N * (N⁻¹ * ∑ l, S l - c) * Real.sqrt N =
        (Real.sqrt N * Real.sqrt N) * (N⁻¹ * ∑ l, S l - c) := by ring
    rw [e2, hsN, mul_sub, mul_inv_cancel_left₀ hpos.ne']
  have hwj : ∀ j, kSampleWeight n j * Real.sqrt N = Real.sqrt (n j) := fun j => by
    rw [kSampleWeight, Real.sqrt_div (Nat.cast_nonneg _), div_mul_cancel₀ _ hsN0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [key, ← mul_assoc, hwj]
  have hs : Real.sqrt (n j) * Real.sqrt (n j) = n j := Real.mul_self_sqrt (Nat.cast_nonneg _)
  linear_combination ((n j : ℝ)⁻¹ * S j - N⁻¹ * ∑ l, S l) ^ 2 * hs

/-- **The bootstrap statistic in the book's form**: `K̂(f) = ∑ⱼ nⱼ (ℙ̂ⱼ f − ℍ̂ f)²`, where `ℙ̂ⱼ`
is the empirical measure of the `j`th bootstrap sample and `ℍ̂` that of all `∑ⱼ nⱼ` bootstrap
values. (The centring at `ℍ_N` cancels.) -/
theorem kSampleBootProc_apply (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ} (z : Fin N → 𝒳)
    (n : Fin k → ℕ) (J : ∀ j, Fin (n j) → Fin N) (f : 𝓕) :
    kSampleBootProc hG z n J f = ∑ j, (n j : ℝ) *
      ((n j : ℝ)⁻¹ * ∑ t, (f : 𝒳 → ℝ) (z (J j t)) -
        (∑ l, (n l : ℝ))⁻¹ * ∑ l, ∑ t, (f : 𝒳 → ℝ) (z (J l t))) ^ 2 := by
  have hG' : ∀ l, resampleProcLInf hG z (J l) f = Real.sqrt (n l) *
      ((n l : ℝ)⁻¹ * ∑ t, (f : 𝒳 → ℝ) (z (J l t)) -
        (N : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (z i)) := fun l => by
    have h := sqrt_mul_inv_sqrt_sum_sub_eq (1 : ℝ) (fun t => (f : 𝒳 → ℝ) (z (J l t)))
      ((N : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (z i))
    simp only [Real.sqrt_one, one_mul, mul_one] at h
    rw [resampleProcLInf_apply, h]
  simp only [kSampleBootProc, kSampleChiSqMap, FunLike.coe_sum, FunLike.coe_mul, FunLike.coe_sub,
    FunLike.coe_smul, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hG']
  exact sum_chiSq_eq n (fun j t => (f : 𝒳 → ℝ) (z (J j t))) _

/-- **The conditional law of `‖K̂‖_𝓕` given the pooled sample**: the law of `‖K̂‖_𝓕` for
independent uniform index maps `Jⱼ : Fin nⱼ → Fin N`, i.e. independent i.i.d. samples of sizes
`nⱼ` from `ℍ_N`. -/
noncomputable def kSampleBootLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ} (z : Fin N → 𝒳)
    (n : Fin k → ℕ) : Measure ℝ :=
  unifLaw fun J : (∀ j, Fin (n j) → Fin N) => ‖kSampleBootProc hG z n J‖

/-- `kSampleBootLaw` is a probability measure for nonempty pooled data. -/
theorem isProbabilityMeasure_kSampleBootLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (hN : 0 < N) (z : Fin N → 𝒳) (n : Fin k → ℕ) :
    IsProbabilityMeasure (kSampleBootLaw hG z n) :=
  have : ∀ j, Nonempty (Fin (n j) → Fin N) := fun _ => ⟨fun _ => ⟨0, hN⟩⟩
  isProbabilityMeasure_unifLaw _

/-- **The bootstrap critical value** `ĉ = inf {t : P_Ẑ(‖K̂‖_𝓕 > t) ≤ α}`: the upper
`α`-quantile of the conditional law of `‖K̂‖_𝓕` given the pooled sample. -/
noncomputable def kSampleBootCritVal (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (z : Fin N → 𝒳) (n : Fin k → ℕ) (α : ℝ) : ℝ :=
  upperQuantile (kSampleBootLaw hG z n) α

/-- **One bootstrap sample of size `∑ⱼ nⱼ`, split into blocks**: drawing `N' = ∑ⱼ nⱼ` values
from `ℍ_N` by one uniform map `J : Fin N' → Fin N` and letting the `j`th block of `J` be the
`j`th bootstrap sample (the book's construction, p. 510) gives the same conditional law of
`‖K̂‖_𝓕` as `kSampleBootLaw`. -/
theorem unifLaw_kSampleBootStat_split (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (z : Fin N → 𝒳) (n : Fin k → ℕ) :
    unifLaw (fun J : Fin (∑ j, n j) → Fin N => ‖kSampleBootProc hG z n
      fun j t => J (finSigmaFinEquiv ⟨j, t⟩)‖) = kSampleBootLaw hG z n := by
  let e : (Fin (∑ j, n j) → Fin N) ≃ (∀ j, Fin (n j) → Fin N) :=
    (Equiv.arrowCongr finSigmaFinEquiv.symm (Equiv.refl _)).trans
      (Equiv.piCurry fun _ _ => Fin N)
  have h : (fun J : Fin (∑ j, n j) → Fin N => ‖kSampleBootProc hG z n
      fun j t => J (finSigmaFinEquiv ⟨j, t⟩)‖) =
      (fun J : (∀ j, Fin (n j) → Fin N) => ‖kSampleBootProc hG z n J‖) ∘ e := by
    funext J
    rfl
  rw [h, kSampleBootLaw]
  unfold unifLaw
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e fun w => Measure.dirac ‖kSampleBootProc hG z n w‖

end Statistic

/-! ### Conditional convergence of the bootstrap statistic -/

/-- Critical values from conditional laws that are eventually probability measures. -/
private theorem tendstoOuterProb_upperQuantile_of_eventually {L : Measure ℝ}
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

section Conditional

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} [Nonempty 𝓕]
  (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {νP : Measure (LInf 𝓕)} [IsProbabilityMeasure νP]
  (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
  {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
  (hmP : ∀ d (c : Fin d → 𝓕), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
  {k : ℕ} {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
  (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
  (hmν : ∀ d (c : Fin d → 𝓕), ν.map (coordVec c) =
    (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum)
include hG htP hS hmP htν hmν

/-- **Uniform closeness of the bootstrap law** (the quantitative form of the conditional
convergence): with `ν_P` tight with centered Gaussian marginals `N(0, S c)` and `ν` the null limit
of `K` (marginals of `∑_{j<k} Zⱼ²`, `Zⱼ` i.i.d. `N(0, S c)`), for every `ε > 0` there is
`δ > 0` such that, for all pooled data `z` of any size `N > 0` and all sizes `n₀, …, n_k` with
`∑ⱼ nⱼ > 0`, if each one-sample bootstrap law `poolBootLawLInf hG z nⱼ` (the law of
`√nⱼ(ℙ̂ⱼ − ℍ_N)`) is within `δ` of `ν_P` in `d_BL`, then the conditional law of `‖K̂‖_𝓕` is
within `ε` of `ν ∘ ‖·‖⁻¹`. -/
theorem exists_pos_forall_dBL_kSampleBootLaw_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (z : Fin N → 𝒳) (n : Fin (k + 1) → ℕ), 0 < N →
      0 < ∑ j, n j → (∀ j, dBL (poolBootLawLInf hG z (n j)) νP < δ) →
      dBL (kSampleBootLaw hG z n) (ν.map (‖·‖)) < ε := by
  by_contra hcon
  push Not at hcon
  choose N z n hN hn hδ hε' using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hne : ∀ m j, Nonempty (Fin (n m j) → Fin (N m)) := fun m j => ⟨fun _ => ⟨0, hN m⟩⟩
  have hu : ∀ m, ∑ j, kSampleWeight (n m) j ^ 2 = 1 := fun m =>
    sum_sq_kSampleWeight (by exact_mod_cast hn m)
  have ha : ∀ j, Tendsto (fun m => dBL (poolBootLawLInf hG (z m) (n m j)) νP) atTop (𝓝 0) :=
    fun j => squeeze_zero (fun m => dBL_nonneg _ _) (fun m => (hδ m j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h := tendsto_dBL_unifLaw_norm_kSampleChiSqMap
    (T := fun m j => Fin (n m j) → Fin (N m)) (fun m j => resampleProcLInf hG (z m)) hu htP hS
    hmP htν hmν ha
  obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact absurd (hε' m) (not_le.2 hm)

/-- **Conditional weak convergence of the `k`-sample bootstrap statistic in outer
probability.** Let pooled data `z_α(ω)` of sizes `N_α` and sample sizes `n_{α,0}, …, n_{α,k}`
be given along any filter, with eventually `N_α > 0` and `∑ⱼ n_{αj} > 0`. If for every `j` the
conditional law of the one-sample bootstrap process `√n_{αj}(ℙ̂ⱼ − ℍ_N)` converges to `ν_P` in
outer probability (the conclusion of Theorem 3.8.6 with resample size `nⱼ`), then the
conditional law of `‖K̂‖_𝓕` converges in outer probability to `ν ∘ ‖·‖⁻¹`, the null limit law
of `‖K‖_𝓕` (`weakConv_kSampleProc`). No condition on the ratios `nⱼ/N` is needed. -/
theorem condWeakConvOuterProb_kSampleBootLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin (k + 1) → ℕ} (hN : ∀ᶠ i in l, 0 < N i) (hn : ∀ᶠ i in l, 0 < ∑ j, n i j)
    (h : ∀ j, CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG (z i ω) (n i j)) l νP) :
    CondWeakConvOuterProb μ (fun i ω => kSampleBootLaw hG (z i ω) (n i)) l (ν.map (‖·‖)) := by
  simp only [condWeakConvOuterProb_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := exists_pos_forall_dBL_kSampleBootLaw_lt hG htP hS hmP htν hmν hε
  have hsum : Tendsto (fun i => ∑ j, μ {ω | δ / 2 < dBL (poolBootLawLInf hG (z i ω) (n i j)) νP})
      l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1)))
      fun j _ => h j (δ / 2) (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hN, hn] with i hNi hni
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  push Not at hc
  exact lt_asymm hω (hunif _ _ _ hNi hni fun j => (hc j).trans_lt (half_lt_self hδ))

/-- **Almost sure conditional convergence of the `k`-sample bootstrap statistic**: if the
conditional laws of the `k + 1` one-sample bootstrap processes converge to `ν_P` almost surely
(the conclusion of Theorem 3.8.7 with resample size `nⱼ`), so does the conditional law of
`‖K̂‖_𝓕` to `ν ∘ ‖·‖⁻¹`. -/
theorem ae_tendsto_dBL_kSampleBootLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin (k + 1) → ℕ} (hN : ∀ᶠ i in l, 0 < N i) (hn : ∀ᶠ i in l, 0 < ∑ j, n i j)
    (h : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG (z i ω) (n i j)) νP) l
      (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (kSampleBootLaw hG (z i ω) (n i)) (ν.map (‖·‖))) l
      (𝓝 0) := by
  filter_upwards [ae_all_iff.2 h] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := exists_pos_forall_dBL_kSampleBootLaw_lt hG htP hS hmP htν hmν hε
  have hev : ∀ᶠ i in l, ∀ j, dBL (poolBootLawLInf hG (z i ω) (n i j)) νP < δ :=
    eventually_all.2 fun j => (hω j).eventually (gt_mem_nhds hδ)
  filter_upwards [hev, hN, hn] with i hi hNi hni
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)]
  exact hunif _ _ _ hNi hni hi

/-- **Convergence of the bootstrap critical values in outer probability**: under the
hypotheses of `condWeakConvOuterProb_kSampleBootLaw`, if `ν ∘ ‖·‖⁻¹` crosses `α` strictly at
`c`, then `ĉ_α → c` in outer probability. -/
theorem tendstoOuterProb_kSampleBootCritVal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin (k + 1) → ℕ} (hN : ∀ᶠ i in l, 0 < N i) (hn : ∀ᶠ i in l, 0 < ∑ j, n i j)
    (h : ∀ j, CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG (z i ω) (n i j)) l νP)
    {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) :
    TendstoOuterProb μ (fun i ω => kSampleBootCritVal hG (z i ω) (n i) α) l fun _ => c :=
  have : IsProbabilityMeasure (ν.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  tendstoOuterProb_upperQuantile_of_eventually hc
    (hN.mono fun _ hi _ => isProbabilityMeasure_kSampleBootLaw hG hi _ _)
    (condWeakConvOuterProb_kSampleBootLaw hG htP hS hmP htν hmν hN hn h)

/-- **Almost sure convergence of the bootstrap critical values**: under the hypotheses of
`ae_tendsto_dBL_kSampleBootLaw` and a strict crossing of `ν ∘ ‖·‖⁻¹` at `c`, `ĉ_α → c` almost
surely. -/
theorem ae_tendsto_kSampleBootCritVal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin (k + 1) → ℕ} (hN : ∀ᶠ i in l, 0 < N i) (hn : ∀ᶠ i in l, 0 < ∑ j, n i j)
    (h : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG (z i ω) (n i j)) νP) l
      (𝓝 0)) {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => kSampleBootCritVal hG (z i ω) (n i) α) l (𝓝 c) := by
  filter_upwards [ae_tendsto_dBL_kSampleBootLaw hG htP hS hmP htν hmν hN hn h] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := exists_pos_forall_dBL_lt_abs_upperQuantile_sub_le hc (half_pos hε)
  filter_upwards [hω.eventually (gt_mem_nhds hδ), hN] with i hi hNi
  rw [Real.dist_eq]
  exact (hq _ (isProbabilityMeasure_kSampleBootLaw hG hNi _ _) hi).trans_lt (half_lt_self hε)

end Conditional

/-! ### The test under the null hypothesis -/

section Level

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The pooled sample** `z = (X_{0,1}, …, X_{0,n₀}, X_{1,1}, …, X_{k,n_k})` of the `k + 1`
samples on the product of canonical spaces, the `j`th sample being the first `nⱼ` coordinates
of `ωⱼ`. -/
noncomputable def kSamplePool {k : ℕ} (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) :
    Fin (∑ j, n j) → 𝒳 :=
  fun t => ω (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2

omit [MeasurableSpace 𝒳] in
/-- The pooled sample lists the `j`th sample in the `j`th block. -/
theorem kSamplePool_finSigmaFinEquiv {k : ℕ} (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) (j : Fin k)
    (t : Fin (n j)) : kSamplePool n ω (finSigmaFinEquiv ⟨j, t⟩) = ω j t := by
  have h := Equiv.symm_apply_apply (finSigmaFinEquiv (n := n)) ⟨j, t⟩
  unfold kSamplePool
  rw [h]

/-- **Asymptotic level of the bootstrap `k`-sample test** (Problem 3.8.2, last sentence, with
§3.8.2). Under the null hypothesis, with `k + 1` independent samples from `P` on the product of
canonical spaces and every `nⱼ → ∞` (no condition on the ratios), let `ν_P` be the limit of the
empirical process (tight, centered Gaussian marginals `N(0, S c)`) and `ν` the null limit of `K`.
If the conditional laws of the one-sample bootstrap processes `√nⱼ(ℙ̂ⱼ − ℍ_N)` of the pooled
sample converge to `ν_P` in outer probability (Theorem 3.8.6 with resample size `nⱼ`), and
`ν ∘ ‖·‖⁻¹` crosses `α` strictly at `c` without an atom there, then `ĉ_α → c` in outer
probability and `P*(‖K‖_𝓕 > ĉ_α) → α`. -/
theorem tendsto_measure_kSampleBootCritVal_lt [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hFm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCenteredBounded P 𝓕)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {νP : Measure (LInf 𝓕)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    (hwP : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop νP)
    {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hmP : ∀ d (c : Fin d → 𝓕), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {k : ℕ} {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → 𝓕), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum)
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop)
    (hboot : ∀ j, CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
      (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l νP)
    {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) (hatom : ν.map (‖·‖) {c} = 0) :
    TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α) l (fun _ => c) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        {ω | kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α < ‖kSampleProc hB (n i) ω‖})
        l (𝓝 (ENNReal.ofReal α)) := by
  have hpos : ∀ᶠ i in l, 0 < ∑ j, n i j := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => Nat.zero_le (n i j))
      (Finset.mem_univ 0))
  have hĉ := tendstoOuterProb_kSampleBootCritVal hG htP hS hmP htν hmν
    (N := fun i => ∑ j, n i j) (z := fun i ω => kSamplePool (n i) ω) hpos hpos hboot hc
  refine ⟨hĉ, ?_⟩
  obtain ⟨ν', hν', htν', -, hmν', hwN⟩ := weakConv_kSampleProc hFm hB htP hwP hS hmP hn
  have : IsProbabilityMeasure ν' := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d c => by
    rw [hmν', hmν]
  rw [heq] at hwN
  have hνn : IsProbabilityMeasure (ν.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  have h := tendsto_measure_lt_of_weakConv hwN hĉ hatom
  rwa [hc.measure_Ioi_eq hatom] at h

end Level

end EmpiricalProcess
