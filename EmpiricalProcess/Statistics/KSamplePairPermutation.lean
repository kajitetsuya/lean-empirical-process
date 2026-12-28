/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSamplePairBootstrapNull

/-!
# Permutation critical values for the pairwise statistics of the `k`-sample problem

van der Vaart and Wellner (2023), Problem 3.8.3 (p. 512): in the setting of Problem 3.8.2,
"consider tests based on" `∑_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` and
`sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`. The null limit of the pairwise array
`√(nᵢnⱼ/N)(ℙ_{i,nᵢ} − ℙ_{j,nⱼ})` under `nⱼ/N → rⱼ` is `weakConv_kSamplePairProc`
(`EmpiricalProcess.Statistics.KSample`). This file sets critical values by the permutation
procedure of §3.8.1 (pp. 507–510), for any continuous statistic `T` of the array (the two
statistics of the problem are `T = kSamplePairSumNorm` and `T = ‖·‖`).

The `k + 1` samples are pooled into `z = (z₁, …, z_N)`, the `j`th sample occupying the `j`th
block of positions (`kSampleBlock`). For a permutation `σ` of `{1, …, N}` the `j`th permuted
sample is `(z_{σ i})`, `i` in block `j`, with empirical measure `ℙ̃ⱼ`; the permutation array is
`√(nᵢnⱼ/N)(ℙ̃ᵢ − ℙ̃ⱼ)` (`kSamplePairPermProc`, `kSamplePairPermProc_apply`; at the identity it is
the observed array, `kSamplePairPermProc_one_kSamplePool`). The permutation law of `T` is the law
of `T` of the permutation array for `σ` uniform on the `N!` permutations
(`kSamplePairPermLaw`), and the permutation critical value is its upper `α`-quantile
(`kSamplePairPermCritVal`).

## Main results

* `tendsto_dBL_kSamplePairPermLaw` (deterministic core) and
  `exists_pos_forall_dBL_kSamplePairPermLaw_lt` (uniform form): under the conditions of the
  permutation test of Problem 3.8.2 (block proportions `nⱼ/N → rⱼ > 0`, an envelope `F ≥ 1` with
  bounded second moments and the Lindeberg condition, and convergence of the law of every
  permutation block `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` to a tight law with marginals `N(0, (1 − rⱼ) S)`), the
  permutation law of `T` converges in `d_BL` to `ν ∘ T⁻¹`, where `ν` is the null limit of the
  pairwise array for the proportions `r`. The blocks jointly converge to the projection `Π Z` of
  i.i.d. `Zⱼ ∼ N(0, S)` orthogonal to `√r` (`tendsto_charFun_unifLaw_kSamplePermVec`), and the
  pairwise map with weights `√r` annihilates the correction: `√rⱼ (ΠZ)ᵢ − √rᵢ (ΠZ)ⱼ =
  √rⱼ Zᵢ − √rᵢ Zⱼ`. The weights `√(nⱼ/N)` of the finite
  arrays converge, and enter jointly with the blocks through a product with point masses.
* `condWeakConvOuterProb_kSamplePairPermLaw`, `ae_tendsto_dBL_kSamplePairPermLaw`,
  `tendstoOuterProb_kSamplePairPermCritVal`, `ae_tendsto_kSamplePairPermCritVal`: conditional
  convergence and convergence of the critical values, in outer probability and almost surely,
  for arbitrary pooled data.
* `kSamplePairPermTest_of_l2Bracketing`: **the permutation tests under the null hypothesis**,
  with every hypothesis on the data discharged: `T ⇝ ν ∘ T⁻¹`, the permutation law converges to
  `ν ∘ T⁻¹` in outer probability, and given a strict crossing of `ν ∘ T⁻¹` at `c` without an atom
  there, `c̃_α → c` in outer probability and `P*(T > c̃_α) → α`.
* `kSamplePairPermTest_norm_of_l2Bracketing`: for the supremum statistic the strict crossing
  and the absence of an atom are proved (Corollary A.2.10, as for the bootstrap): the critical
  value converges to a positive constant and the test has exact asymptotic level `α`, given one
  `f ∈ 𝓕` of positive variance.
* `tendsto_measure_kSamplePairPermCritVal_norm_lt_of_l2Bracketing`: **the supremum test without
  convergent proportions** (only `nⱼ ≥ c N`): exact asymptotic level `α`, by passing to
  subsequences along which the weights converge.
* Non-vacuity: `kSamplePairPermTest_norm_twoPoint` (fully concrete: three samples of sizes
  `(j + 1)(i + 1)` from the two-point law `½(δ₀ + δ₁)`, the Kolmogorov–Smirnov class),
  `kSamplePairPermTest_norm_oscTwoPoint` (the same law with oscillating proportions,
  `kSamplePairOscSizes`) and `condWeakConvOuterProb_kSamplePairPermLaw_sum_ratHalfLine` (the sum
  statistic, three samples from any law on `ℝ`).

## Deviations and conditions

* The problem states no limit and no critical values; the permutation procedure is this
  formalization's choice (the problem refers to the setting of Problem 3.8.2, whose last
  sentence mentions permutation critical values).
* At least two samples and convergent block proportions `nⱼ/N → rⱼ > 0` are assumed, except for
  the level of the supremum test, where `nⱼ ≥ c N` suffices. The null limit of the pairwise array
  depends on `r` for three or more samples (`ne_of_map_coordVec_kSamplePair`), so the
  convergence of the proportions cannot simply be dropped from the statement of the limit; the
  positivity is used by the Lindeberg bound of the combinatorial central limit theorem and by
  the library's Theorem 3.8.1 for the blocks.
* An envelope `F ≥ 1` of `𝓕` with bounded pooled second moments and the Lindeberg condition is
  assumed for the data (deterministic, in outer probability, or almost surely); under the null
  hypothesis it is `F = G + 1` with a measurable envelope `G ∈ L₂(P)`, and the conditions follow
  from the strong law of large numbers.
* For the sum statistic the strict crossing and the absence of atoms of the limit law are
  hypotheses (the limit law of `∑_{i≠j} ‖·‖` is not analysed).
* Probabilities of events in the data are outer probabilities; no measurability of the
  statistics or the critical values is assumed.

## Not formalized

* The permutation tests with some `rⱼ = 0`, and without convergent proportions for statistics
  other than the supremum (for which the strict crossing is not proved).
* Almost sure statements under the null hypothesis (the block limits are transferred only in
  outer probability).
* The finite-sample level of the permutation tests. (Consistency against fixed alternatives is
  in `EmpiricalProcess.Statistics.KSampleAlternatives`.)
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction RealInnerProductSpace Matrix

namespace EmpiricalProcess

attribute [local instance] isProbabilityMeasure_unifLaw

/-! ### The permutation pairwise array -/

section Statistic

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The permutation pairwise array of Problem 3.8.3.** For pooled data `z : Fin N → 𝒳`,
`N = ∑ⱼ nⱼ`, and a permutation `σ` of `Fin N`, the `j`th permuted sample is `z(σ i)`, `i` in the
`j`th block; the array is `(i, j, f) ↦ uⱼ G̃ᵢ f − uᵢ G̃ⱼ f` with `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` and
`uⱼ = √(nⱼ/N)`, i.e. `√(nᵢnⱼ/N)(ℙ̃ᵢ f − ℙ̃ⱼ f)` (`kSamplePairPermProc_apply`). -/
noncomputable def kSamplePairPermProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (n : Fin k → ℕ) (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l))) :
    LInf (Fin k × Fin k × 𝓕) :=
  kSamplePairBootProc hG z n fun j s => σ (kSampleBlock n j s)

/-- **The permutation pairwise array in the book's form**:
`√(nᵢnⱼ/N)(ℙ̃ᵢ f − ℙ̃ⱼ f)`. -/
theorem kSamplePairPermProc_apply (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l))) (i j : Fin k) (f : 𝓕) :
    kSamplePairPermProc hG n z σ (i, j, f) = Real.sqrt (n i * n j / ∑ l, (n l : ℝ)) *
      ((n i : ℝ)⁻¹ * ∑ s, (f : 𝒳 → ℝ) (z (σ (kSampleBlock n i s))) -
        (n j : ℝ)⁻¹ * ∑ s, (f : 𝒳 → ℝ) (z (σ (kSampleBlock n j s)))) :=
  kSamplePairBootProc_apply hG z n _ i j f

/-- **The permutation law of a statistic `T` of the pairwise array** given the pooled sample:
the law of `T(kSamplePairPermProc)` for `σ` uniform on the `N!` permutations of `Fin N`. -/
noncomputable def kSamplePairPermLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (T : LInf (Fin k × Fin k × 𝓕) → ℝ) : Measure ℝ :=
  unifLaw fun σ : Equiv.Perm (Fin (∑ l, n l)) => T (kSamplePairPermProc hG n z σ)

instance isProbabilityMeasure_kSamplePairPermLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (n : Fin k → ℕ) (z : Fin (∑ l, n l) → 𝒳) (T : LInf (Fin k × Fin k × 𝓕) → ℝ) :
    IsProbabilityMeasure (kSamplePairPermLaw hG n z T) :=
  isProbabilityMeasure_unifLaw _

/-- **The permutation critical value** for a statistic `T` of the pairwise array: the upper
`α`-quantile `inf {t : P_σ(T > t) ≤ α}` of `kSamplePairPermLaw`. -/
noncomputable def kSamplePairPermCritVal (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (n : Fin k → ℕ) (z : Fin (∑ l, n l) → 𝒳) (T : LInf (Fin k × Fin k × 𝓕) → ℝ) (α : ℝ) : ℝ :=
  upperQuantile (kSamplePairPermLaw hG n z T) α

/-- **The observed array is the identity permutation**: with the pooled sample of the `k`
samples, the permutation array at `σ = 1` is the pairwise array `kSamplePairProc`. -/
theorem kSamplePairPermProc_one_kSamplePool [MeasurableSpace 𝒳] {P : Measure 𝒳}
    (hB : IsPointwiseCenteredBounded P 𝓕) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) :
    kSamplePairPermProc hG n (kSamplePool n ω) 1 = kSamplePairProc hB n ω := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, j, f⟩ := p
  change kSamplePairPermProc hG n (kSamplePool n ω) 1 (i, j, f) =
    kSamplePairProc hB n ω (i, j, f)
  rw [kSamplePairPermProc_apply, kSamplePairProc_apply]
  simp only [Equiv.Perm.coe_one, id, kSampleBlock, kSamplePool_finSigmaFinEquiv]

end Statistic

/-! ### Tools -/

section Tools

/-- `d_BL` convergence of finite uniform laws is weak convergence of the maps under the uniform
law of the index. -/
private theorem weakConv_unifLaw_id_of_tendsto_dBL_pp {B : Type*} [PseudoMetricSpace B]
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
private theorem tendsto_dBL_unifLaw_of_weakConv_pp {T : ℕ → Type*} [∀ i, Fintype (T i)]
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

/-- Integrals of a continuous function of converging parameters and converging laws: if
`pᵢ → p₀` weakly and `uᵢ → u₀`, then `∫ h(Φ(uᵢ, y)) dpᵢ(y) → ∫ h(Φ(u₀, y)) dp₀(y)` (through
the product `δ_{uᵢ} ⊗ pᵢ`). -/
private theorem tendsto_integral_comp_prodMk_pp {ι : Type*} {l : Filter ι}
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U : Type*} [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {F : Type*} [TopologicalSpace F] {p : ι → ProbabilityMeasure E} {p₀ : ProbabilityMeasure E}
    (hp : Tendsto p l (𝓝 p₀)) {u : ι → U} {u₀ : U} (hu : Tendsto u l (𝓝 u₀))
    {Φ : U × E → F} (hΦ : Continuous Φ) (h : F →ᵇ ℝ) :
    Tendsto (fun i => ∫ y, h (Φ (u i, y)) ∂(p i : Measure E)) l
      (𝓝 (∫ y, h (Φ (u₀, y)) ∂(p₀ : Measure E))) := by
  have hd : Tendsto (fun i => diracProba (u i)) l (𝓝 (diracProba u₀)) :=
    (continuous_diracProba.tendsto _).comp hu
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hd.prodMk_nhds hp)
  let g : U × E →ᵇ ℝ := h.compContinuous ⟨Φ, hΦ⟩
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod g
  have hdirac : ∀ (a : U) (ν : Measure E) [SFinite ν],
      ∫ x, g x ∂((Measure.dirac a).prod ν) = ∫ y, h (Φ (a, y)) ∂ν := fun a ν _ => by
    rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
      g.continuous.aestronglyMeasurable]
    rfl
  rw [← hdirac u₀]
  exact hlim.congr fun i => hdirac (u i) _

/-- Limits of the block proportions sum to one. -/
private theorem sum_eq_one_of_tendsto_ratio_pp {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {n : ι → Fin k → ℕ} (hN : ∀ᶠ i in l, 0 < ∑ q, n i q) {r : Fin k → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) :
    ∑ j, r j = 1 := by
  have h1 : Tendsto (fun i => ∑ j, (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (∑ j, r j)) :=
    tendsto_finsetSum _ fun j _ => hr j
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hN] with i hi
  have : (0 : ℝ) < ∑ q, (n i q : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hi
  rw [← Finset.sum_div, div_self this.ne']

/-- With at least two blocks and positive limits summing to one, every limit is below one. -/
private theorem lt_one_of_sum_eq_one_pp {k : ℕ} {r : Fin (k + 1) → ℝ} (hk : k ≠ 0)
    (hr0 : ∀ j, 0 < r j) (hrs : ∑ j, r j = 1) (j : Fin (k + 1)) : r j < 1 := by
  have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨l, hl⟩ := exists_ne j
  rw [← hrs, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have := Finset.single_le_sum (f := r) (fun i _ => (hr0 i).le)
    (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  linarith [hr0 l]

/-- Centred scores are dominated by a multiple of an envelope `F ≥ 1` with `N⁻¹ ∑ F² ≤ B`. -/
private theorem abs_centeredScores_le_pp {N : ℕ} {a F : Fin N → ℝ} (hF1 : ∀ i, 1 ≤ F i)
    (haF : ∀ i, |a i| ≤ F i) {B : ℝ} (hB : (N : ℝ)⁻¹ * ∑ i, F i ^ 2 ≤ B) (i : Fin N) :
    |centeredScores a i| ≤ (1 + B) * F i := by
  have hmean : |scoreMean a| ≤ B := by
    simp only [scoreMean]
    rw [abs_mul, abs_inv, Nat.abs_cast]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    nlinarith [haF i, hF1 i]
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hmean
  simp only [centeredScores]
  calc |a i - scoreMean a| ≤ |a i| + |scoreMean a| := abs_sub _ _
    _ ≤ F i + B := add_le_add (haF i) hmean
    _ ≤ (1 + B) * F i := by nlinarith [hF1 i]

end Tools

/-! ### The Gaussian limit of the permutation blocks -/

section Projection

variable {k d : ℕ}

/-- The orthogonal projection of `(yⱼ)ⱼ` onto the complement of `√r`, coordinatewise:
`yⱼ − √rⱼ ∑ₗ √rₗ yₗ`. -/
private noncomputable def permProjPair (r : Fin k → ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    Fin k → EuclideanSpace ℝ (Fin d) :=
  fun j => WithLp.toLp 2 fun a => y j a - √(r j) * ∑ l, √(r l) * y l a

private theorem continuous_permProjPair (r : Fin k → ℝ) :
    Continuous (permProjPair (d := d) r) := by
  unfold permProjPair
  fun_prop

/-- **The pairwise map with weights `√r` annihilates the projection**:
`√r_{J a} (Πy)_{I a}(a) − √r_{I a} (Πy)_{J a}(a) = √r_{J a} y_{I a}(a) − √r_{I a} y_{J a}(a)`.
Hence the permutation limit of the pairwise array is the null limit, although the blocks
converge to the projected law `Π Z` and not to `Z`. -/
private theorem kSamplePairVec_permProjPair (r : Fin k → ℝ) (I J : Fin d → Fin k)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    kSamplePairVec (fun j => √(r j)) I J (permProjPair r y) =
      kSamplePairVec (fun j => √(r j)) I J y := by
  ext a
  simp only [kSamplePairVec, permProjPair, PiLp.toLp_apply]
  ring

/-- The quadratic form `sᵀ A s`. -/
private theorem dotProduct_mulVec_eq_sum_pp (A : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) :
    s ⬝ᵥ A *ᵥ s = ∑ a, ∑ b, s a * s b * A a b := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The inner product on `PiLp 2` of Euclidean spaces, in coordinates. -/
private theorem inner_toLp_toLp_pp (u v : Fin k → EuclideanSpace ℝ (Fin d)) :
    ⟪(WithLp.toLp 2 u : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))), WithLp.toLp 2 v⟫ =
      ∑ j, ∑ a, u j a * v j a := by
  simp [PiLp.inner_apply, mul_comm]

/-- The projection is self-adjoint. -/
private theorem inner_toLp_permProjPair (r : Fin k → ℝ)
    (y w : Fin k → EuclideanSpace ℝ (Fin d)) :
    ⟪(WithLp.toLp 2 (permProjPair r y) : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))),
      WithLp.toLp 2 w⟫ =
    ⟪(WithLp.toLp 2 y : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))),
      WithLp.toLp 2 (permProjPair r w)⟫ := by
  have e1 : ∑ j, ∑ a, √(r j) * (∑ l, √(r l) * y l a) * w j a =
      ∑ a, (∑ l, √(r l) * y l a) * (∑ j, √(r j) * w j a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, ∑ a, y j a * (√(r j) * ∑ l, √(r l) * w l a) =
      ∑ a, (∑ l, √(r l) * y l a) * (∑ j, √(r j) * w j a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc ⟪(WithLp.toLp 2 (permProjPair r y) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))), WithLp.toLp 2 w⟫
      = ∑ j, ∑ a, (y j a - √(r j) * ∑ l, √(r l) * y l a) * w j a := by
        rw [inner_toLp_toLp_pp]; rfl
    _ = ∑ j, ∑ a, y j a * w j a - ∑ j, ∑ a, √(r j) * (∑ l, √(r l) * y l a) * w j a := by
        simp only [sub_mul, Finset.sum_sub_distrib]
    _ = ∑ j, ∑ a, y j a * w j a - ∑ j, ∑ a, y j a * (√(r j) * ∑ l, √(r l) * w l a) := by
        rw [e1, e2]
    _ = ∑ j, ∑ a, y j a * (w j a - √(r j) * ∑ l, √(r l) * w l a) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
    _ = ⟪(WithLp.toLp 2 y : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))),
          WithLp.toLp 2 (permProjPair r w)⟫ := by
        rw [inner_toLp_toLp_pp]; rfl

/-- The quadratic form of the projected vector with a single nonzero block. -/
private theorem quad_permProjPair_single {r : Fin k → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (hr1 : ∑ j, r j = 1) (A : Fin d → Fin d → ℝ) (j : Fin k)
    (s : EuclideanSpace ℝ (Fin d)) :
    ∑ l, ∑ a, ∑ b, ((WithLp.toLp 2 (Pi.single j s) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l a -
        √(r l) * ∑ l', √(r l') * (WithLp.toLp 2 (Pi.single j s) :
          PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l' a) *
      ((WithLp.toLp 2 (Pi.single j s) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l b -
        √(r l) * ∑ l', √(r l') * (WithLp.toLp 2 (Pi.single j s) :
          PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l' b) * A a b =
    (1 - r j) * ∑ a, ∑ b, s a * s b * A a b := by
  classical
  set w : Fin k → ℝ := fun l => (if l = j then 1 else 0) - √(r l) * √(r j) with hw
  have hcoord : ∀ l a, (WithLp.toLp 2 (Pi.single j s) :
      PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l a -
      √(r l) * ∑ l', √(r l') * (WithLp.toLp 2 (Pi.single j s) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l' a = w l * s a := by
    intro l a
    have hsum : ∑ l', √(r l') * (WithLp.toLp 2 (Pi.single j s) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l' a = √(r j) * s a := by
      rw [Finset.sum_eq_single j (fun l' _ hl' => by simp [hl'])
        (by simp)]
      simp
    rw [hsum]
    by_cases hl : l = j
    · subst hl; simp [hw]; ring
    · simp [hw, hl]; ring
  have hw2 : ∑ l, w l ^ 2 = 1 - r j := by
    have e : ∀ l, w l ^ 2 = (if l = j then 1 - 2 * r j else 0) + r l * r j := by
      intro l
      have hl' := Real.mul_self_sqrt (hr0 l)
      have hj' := Real.mul_self_sqrt (hr0 j)
      by_cases hl : l = j
      · subst hl; simp only [hw, ite_true]; nlinarith
      · simp only [hw, hl, ite_false]; nlinarith
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul, hr1]
    ring
  simp only [hcoord]
  rw [← hw2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Pairing with a vector supported on one block. -/
private theorem inner_toLp_single_pp (y : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)))
    (j : Fin k) (s : EuclideanSpace ℝ (Fin d)) :
    ⟪y, (WithLp.toLp 2 (Pi.single j s) : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)))⟫ =
      ⟪y.ofLp j, s⟫ := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single j (fun l _ hl => by simp [hl])
    (by simp)]
  simp

/-- The characteristic function of the projected Gaussian limit. -/
private theorem charFun_map_permProjPair {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (r : Fin k → ℝ) (t : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) :
    charFun (((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      (permProjPair r)).map (WithLp.toLp 2)) t =
      (Real.exp (-((∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b) / 2)) : ℂ) := by
  have hm : Measurable (permProjPair (d := d) r) := (continuous_permProjPair r).measurable
  have h1 : charFun (((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      (permProjPair r)).map (WithLp.toLp 2)) t =
      charFun ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map (WithLp.toLp 2))
        (WithLp.toLp 2 (permProjPair r t.ofLp)) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_map hm.aemeasurable (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with y
    rw [← inner_toLp_permProjPair r y t.ofLp]
  have hq : ∀ j, charFun (multivariateGaussian 0 S)
      ((WithLp.toLp 2 (permProjPair r t.ofLp) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))).ofLp j) =
      (Real.exp (-((∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b) / 2)) : ℂ) := by
    intro j
    rw [charFun_multivariateGaussian hS, Complex.ofReal_exp]
    congr 1
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, dotProduct_mulVec_eq_sum_pp]
    simp only [permProjPair, PiLp.toLp_apply]
    push_cast
    ring
  rw [h1, charFun_pi, Finset.prod_congr rfl fun j _ => hq j, ← Complex.ofReal_prod,
    ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, Finset.sum_div]

end Projection

/-! ### The deterministic core -/

section Core

/-- The discrete σ-algebra on the permutations of `Fin N`. -/
@[instance_reducible] private def permMeasurableSpace_pp (N : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

attribute [local instance] permMeasurableSpace_pp

private theorem permMeasurableSingletonClass_pp (N : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin N)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] permMeasurableSingletonClass_pp

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {k d : ℕ}

/-- The block coordinates of the block vector are the marginals of the block processes. -/
private theorem kSamplePermVec_ofLp_pp (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l))) (c : Fin d → 𝓕) (j : Fin k) :
    (kSamplePermVec (fun a => (c a : 𝒳 → ℝ)) n z σ).ofLp j =
      coordVec c (resampleProcLInf hG z fun s => σ (kSampleBlock n j s)) := by
  ext a
  simp [kSamplePermVec, coordVec, resampleProcLInf_apply, centeredScores, scoreMean]

/-- **The marginals of the permutation pairwise array converge** to those of the null limit
`(√r_{J a} Z_{I a}(a) − √r_{I a} Z_{J a}(a))ₐ`. -/
private theorem weakConv_coordVec_kSamplePairPermProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (c : Fin d → Fin (k + 1) × Fin (k + 1) × 𝓕) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {r : Fin (k + 1) → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {νB : Fin (k + 1) → Measure (LInf 𝓕)} [∀ j, IsProbabilityMeasure (νB j)]
    (hmB : ∀ j, (νB j).map (coordVec fun a => (c a).2.2) =
      multivariateGaussian 0 ((1 - r j) • S))
    {F : 𝒳 → ℝ} (hF1 : ∀ x, 1 ≤ F x) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {B : ℝ}
    {n : ℕ → Fin (k + 1) → ℕ} {z : ∀ m, Fin (∑ l, n m l) → 𝒳}
    (hN : Tendsto (fun m => ∑ l, n m l) atTop atTop)
    (hr : ∀ j, Tendsto (fun m => (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop (𝓝 (r j)))
    (hB : ∀ m, ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, F (z m i) ^ 2 ≤ B)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
      ∑ i, (if ε * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) then F (z m i) ^ 2 else 0)) atTop
      (𝓝 0))
    (hblock : ∀ j, Tendsto (fun m => dBL (kSampleBlockLaw hG (n m) (z m) j) (νB j)) atTop
      (𝓝 0)) :
    WeakConv (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m σ => coordVec c (kSamplePairPermProc hG (n m) (z m) σ)) atTop
      ((Measure.pi fun _ : Fin (k + 1) => multivariateGaussian 0 S).map
        (kSamplePairVec (fun j => √(r j)) (fun a => (c a).1) (fun a => (c a).2.1))) := by
  classical
  intro h
  set c₂ : Fin d → 𝓕 := fun a => (c a).2.2 with hc₂
  set I : Fin d → Fin (k + 1) := fun a => (c a).1 with hI
  set J : Fin d → Fin (k + 1) := fun a => (c a).2.1 with hJ
  obtain ⟨c', hc'⟩ : ∃ c' : Fin d → 𝒳 → ℝ, c' = fun a => (c₂ a : 𝒳 → ℝ) := ⟨_, rfl⟩
  let Φ : (Fin (k + 1) → ℝ) × PiLp 2 (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun p => kSamplePairVec p.1 I J fun j => p.2.ofLp j
  have hΦ : Continuous Φ := (continuous_kSamplePairVec I J).comp
    (continuous_fst.prodMk ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  have hrs : ∑ j, r j = 1 := sum_eq_one_of_tendsto_ratio_pp (hN.eventually_gt_atTop 0) hr
  -- the expectations as integrals against the law of the block vector
  have hE : ∀ m, outerExp (unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun σ => h (coordVec c (kSamplePairPermProc hG (n m) (z m) σ))) =
      ∫ y, h (Φ (kSampleWeight (n m), y)) ∂unifLaw (kSamplePermVec c' (n m) (z m)) := by
    intro m
    rw [outerExp_comp_eq_integral_map (measurable_of_finite _) h,
      map_unifLaw _ (measurable_of_finite _), integral_unifLaw, integral_unifLaw]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Function.comp_apply, id]
    congr 1
    rw [kSamplePairPermProc, kSamplePairBootProc, coordVec_kSamplePairMap]
    show _ = kSamplePairVec (kSampleWeight (n m)) I J
      fun j => (kSamplePermVec c' (n m) (z m) σ).ofLp j
    congr 1
    funext j
    rw [hc', kSamplePermVec_ofLp_pp hG (n m) (z m) σ c₂ j]
  -- the limit law
  set Λ := ((Measure.pi fun _ : Fin (k + 1) => multivariateGaussian 0 S).map
    (permProjPair r)).map (WithLp.toLp 2) with hΛdef
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin (k + 1) =>
      multivariateGaussian 0 S).map (permProjPair r)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_permProjPair r).measurable.aemeasurable).2 inferInstance
  have hΛ : IsProbabilityMeasure Λ :=
    (Measure.isProbabilityMeasure_map_iff
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable).2 inferInstance
  have hu₀ : Continuous fun y => Φ ((fun j => √(r j)), y) :=
    hΦ.comp (continuous_const.prodMk continuous_id)
  have hlimE : ∫ y, h (Φ ((fun j => √(r j)), y)) ∂Λ =
      ∫ x, h x ∂((Measure.pi fun _ : Fin (k + 1) => multivariateGaussian 0 S).map
        (kSamplePairVec (fun j => √(r j)) I J)) := by
    have hpv : Continuous (kSamplePairVec (d := d) (fun j => √(r j)) I J) := by
      unfold kSamplePairVec
      fun_prop
    rw [hΛdef, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
        (show Continuous fun y => h (Φ ((fun j => √(r j)), y)) from
          h.continuous.comp hu₀).aestronglyMeasurable,
      integral_map (continuous_permProjPair r).measurable.aemeasurable
        (show Continuous fun y => h (Φ ((fun j => √(r j)), WithLp.toLp 2 y)) from
          (h.continuous.comp hu₀).comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable,
      integral_map hpv.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    congr 1
    funext y
    show h (kSamplePairVec (fun j => √(r j)) I J (permProjPair r y)) = _
    rw [kSamplePairVec_permProjPair]
  -- the empirical covariances are bounded
  obtain ⟨Sh, hSh⟩ : ∃ Sh : ℕ → Fin d → Fin d → ℝ, Sh = fun m a b =>
      ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, centeredScores (fun i => c' a (z m i)) i *
        centeredScores (fun i => c' b (z m i)) i := ⟨_, rfl⟩
  have hR : 0 ≤ (1 + B) ^ 2 * B := by positivity
  have hShb : ∀ m, Sh m ∈ Metric.closedBall (0 : Fin d → Fin d → ℝ) ((1 + B) ^ 2 * B) := by
    intro m
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
    intro a
    rw [pi_norm_le_iff_of_nonneg hR]
    intro b
    rw [Real.norm_eq_abs, hSh]
    have hxa : ∀ e i, |centeredScores (fun i => c' e (z m i)) i| ≤ (1 + B) * F (z m i) :=
      fun e i => abs_centeredScores_le_pp (fun i => hF1 (z m i))
        (fun i => by rw [hc']; exact hF _ (c₂ e).2 _) (hB m) i
    rw [abs_mul, abs_inv, Nat.abs_cast]
    calc ((∑ l, n m l : ℕ) : ℝ)⁻¹ * |∑ i, centeredScores (fun i => c' a (z m i)) i *
          centeredScores (fun i => c' b (z m i)) i|
        ≤ ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, (1 + B) ^ 2 * F (z m i) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
          rw [abs_mul]
          have h1 := hxa a i
          have h2 := hxa b i
          have h3 : 0 ≤ (1 + B) * F (z m i) := le_trans (abs_nonneg _) h1
          nlinarith [abs_nonneg (centeredScores (fun i => c' a (z m i)) i),
            abs_nonneg (centeredScores (fun i => c' b (z m i)) i)]
      _ = (1 + B) ^ 2 * (((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, F (z m i) ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 + B) ^ 2 * B := mul_le_mul_of_nonneg_left (hB m) (by positivity)
  -- pass to subsequences
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨S', -, ψ, hψ, hSψ⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall
    (fun i => hShb (ns i))
  have hθ : Tendsto (fun i => ns (ψ i)) atTop atTop := hns.comp hψ.tendsto_atTop
  have hSθ : ∀ a b, Tendsto (fun i => ((∑ l, n (ns (ψ i)) l : ℕ) : ℝ)⁻¹ *
      ∑ p, centeredScores (fun p => c' a (z (ns (ψ i)) p)) p *
        centeredScores (fun p => c' b (z (ns (ψ i)) p)) p) atTop (𝓝 (S' a b)) := by
    intro a b
    have := ((continuous_apply b).tendsto _).comp (((continuous_apply a).tendsto _).comp hSψ)
    rw [hSh] at this
    exact this
  -- the combinatorial central limit theorem along the subsequence
  have hclt : ∀ t, Tendsto (fun i => charFun (unifLaw (kSamplePermVec c' (n (ns (ψ i)))
      (z (ns (ψ i))))) t) atTop (𝓝 (Real.exp (-((∑ j, ∑ a, ∑ b,
        (t j a - √(r j) * ∑ l, √(r l) * t l a) * (t j b - √(r j) * ∑ l, √(r l) * t l b) *
          S' a b) / 2)) : ℂ)) := fun t =>
    tendsto_charFun_unifLaw_kSamplePermVec c' (n := fun i => n (ns (ψ i)))
      (z := fun i => z (ns (ψ i))) (hN.comp hθ) hr0 (fun j => (hr j).comp hθ) hF1
      (fun a x => by rw [hc']; exact hF _ (c₂ a).2 x) (fun i => hB (ns (ψ i)))
      (fun ε hε => (hL ε hε).comp hθ) hSθ t
  -- identification of the covariance through the block laws
  have hid : ∀ (j : Fin (k + 1)) (s : EuclideanSpace ℝ (Fin d)),
      ∑ a, ∑ b, s a * s b * S' a b = ∑ a, ∑ b, s a * s b * S a b := by
    intro j s
    have hpm : ∀ i, IsProbabilityMeasure (kSampleBlockLaw hG (n (ns (ψ i))) (z (ns (ψ i))) j) :=
      fun i => isProbabilityMeasure_unifLaw _
    have hp := tendsto_of_tendsto_dBL
      (μs := fun i => (⟨kSampleBlockLaw hG (n (ns (ψ i))) (z (ns (ψ i))) j, hpm i⟩ :
        ProbabilityMeasure (LInf 𝓕)))
      (μ := ⟨νB j, inferInstance⟩) ((hblock j).comp hθ)
    have hpc := ((ProbabilityMeasure.continuous_map (continuous_coordVec c₂)).tendsto _).comp hp
    have hch : Tendsto (fun i => charFun ((kSampleBlockLaw hG (n (ns (ψ i)))
        (z (ns (ψ i))) j).map (coordVec c₂)) s) atTop
        (𝓝 (charFun ((νB j).map (coordVec c₂)) s)) :=
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hpc) s
    rw [hmB j, charFun_multivariateGaussian (hS.smul (by linarith [hr1 j]))] at hch
    have hsame : ∀ i, charFun ((kSampleBlockLaw hG (n (ns (ψ i))) (z (ns (ψ i))) j).map
        (coordVec c₂)) s = charFun (unifLaw (kSamplePermVec c' (n (ns (ψ i)))
          (z (ns (ψ i))))) (WithLp.toLp 2 (Pi.single j s)) := by
      intro i
      rw [kSampleBlockLaw, map_unifLaw _ (continuous_coordVec c₂).measurable, charFun_unifLaw,
        charFun_unifLaw]
      apply congrArg (fun z : ℂ => (Fintype.card (Equiv.Perm (Fin (∑ l, n (ns (ψ i)) l))) : ℂ)⁻¹ * z)
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [inner_toLp_single_pp, hc', kSamplePermVec_ofLp_pp hG _ _ σ c₂ j]
      rfl
    have hlimB : Complex.exp (↑⟪s, (0 : EuclideanSpace ℝ (Fin d))⟫ * Complex.I -
        ↑(s.ofLp ⬝ᵥ ((1 - r j) • S) *ᵥ s.ofLp) / 2) =
        (Real.exp (-(((1 - r j) * ∑ a, ∑ b, s a * s b * S a b) / 2)) : ℂ) := by
      rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_exp]
      congr 1
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_eq_sum_pp]
      push_cast
      ring
    rw [hlimB] at hch
    have h2 := hclt (WithLp.toLp 2 (Pi.single j s))
    rw [quad_permProjPair_single (fun l => (hr0 l).le) hrs S' j s] at h2
    have h3 := tendsto_nhds_unique (hch.congr fun i => hsame i) h2
    have h3' := Real.exp_injective (Complex.ofReal_injective h3)
    have h1r : 0 < 1 - r j := by linarith [hr1 j]
    have h4 : (1 - r j) * ∑ a, ∑ b, s a * s b * S a b =
        (1 - r j) * ∑ a, ∑ b, s a * s b * S' a b := by linarith
    exact (mul_left_cancel₀ h1r.ne' h4).symm
  have hQ : ∀ t : PiLp 2 (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin d)),
      ∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S' a b =
      ∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b := by
    intro t
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hid j (WithLp.toLp 2 fun a => t j a - √(r j) * ∑ l, √(r l) * t l a)
    simpa only [PiLp.toLp_apply] using this
  -- Lévy's continuity theorem
  let pV : ℕ → ProbabilityMeasure (PiLp 2 (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin d))) :=
    fun i => ⟨unifLaw (kSamplePermVec c' (n (ns (ψ i))) (z (ns (ψ i)))),
      isProbabilityMeasure_unifLaw _⟩
  let pΛ : ProbabilityMeasure (PiLp 2 (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin d))) :=
    ⟨Λ, hΛ⟩
  have hlev : Tendsto pV atTop (𝓝 pΛ) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    have e : charFun Λ t = _ := charFun_map_permProjPair hS r t
    show Tendsto (fun i => charFun (unifLaw (kSamplePermVec c' (n (ns (ψ i)))
      (z (ns (ψ i))))) t) atTop (𝓝 (charFun Λ t))
    rw [e, ← hQ t]
    exact hclt t
  -- the weights converge
  have hu : Tendsto (fun i => kSampleWeight (n (ns (ψ i)))) atTop
      (𝓝 fun j => √(r j)) := (tendsto_kSampleWeight hr).comp hθ
  have hint := tendsto_integral_comp_prodMk_pp hlev hu hΦ h
  refine ⟨ψ, ?_⟩
  rw [← hlimE]
  exact hint.congr fun i => (hE _).symm

/-- **Deterministic core of the permutation tests for Problem 3.8.3.** Let pooled data `z_m` of
sizes `N_m = ∑ⱼ n_{mj} → ∞` be given, with at least two blocks (`k ≠ 0`), block proportions
`n_{mj}/N_m → rⱼ > 0`, an envelope `F ≥ 1` of `𝓕` with `N⁻¹ ∑ᵢ F(zᵢ)² ≤ B` and the Lindeberg
condition `N⁻¹ ∑ᵢ F(zᵢ)² 1{F(zᵢ) > ε√N} → 0` for every `ε > 0`. Suppose that the law of each
permutation block process `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` converges in `d_BL` to a tight law `νBⱼ` with
marginals `N(0, (1 − rⱼ) S c)`, and let `ν` be a tight law on `ℓ^∞(Fin (k + 1)² × 𝓕)` whose
marginal at `(iₐ, jₐ, fₐ)ₐ` is the law of `(√r_{jₐ} Z_{iₐ}(a) − √r_{iₐ} Z_{jₐ}(a))ₐ`, `Zⱼ`
i.i.d. `N(0, S (fₐ)ₐ)` (the null limit of the pairwise array, `weakConv_kSamplePairProc`).
Then for every continuous `T` the permutation law of `T` converges in `d_BL` to `ν ∘ T⁻¹`. -/
theorem tendsto_dBL_kSamplePairPermLaw [Nonempty 𝓕] (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hk : k ≠ 0) {r : Fin (k + 1) → ℝ} (hr0 : ∀ j, 0 < r j)
    {νB : Fin (k + 1) → Measure (LInf 𝓕)} [∀ j, IsProbabilityMeasure (νB j)]
    (htB : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ νB j K)
    (hmB : ∀ j d (c : Fin d → 𝓕), (νB j).map (coordVec c) =
      multivariateGaussian 0 ((1 - r j) • S d c))
    {ν : Measure (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕))} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → Fin (k + 1) × Fin (k + 1) × 𝓕), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin (k + 1) => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
        (kSamplePairVec (fun j => √(r j)) (fun a => (c a).1) (fun a => (c a).2.1)))
    {F : 𝒳 → ℝ} (hF1 : ∀ x, 1 ≤ F x) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {B : ℝ}
    {n : ℕ → Fin (k + 1) → ℕ} {z : ∀ m, Fin (∑ l, n m l) → 𝒳}
    (hN : Tendsto (fun m => ∑ l, n m l) atTop atTop)
    (hr : ∀ j, Tendsto (fun m => (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop (𝓝 (r j)))
    (hB : ∀ m, ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, F (z m i) ^ 2 ≤ B)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
      ∑ i, (if ε * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) then F (z m i) ^ 2 else 0)) atTop
      (𝓝 0))
    (hblock : ∀ j, Tendsto (fun m => dBL (kSampleBlockLaw hG (n m) (z m) j) (νB j)) atTop
      (𝓝 0))
    {T : LInf (Fin (k + 1) × Fin (k + 1) × 𝓕) → ℝ} (hT : Continuous T) :
    Tendsto (fun m => dBL (kSamplePairPermLaw hG (n m) (z m) T) (ν.map T)) atTop (𝓝 0) := by
  classical
  have hr1 := lt_one_of_sum_eq_one_pp hk hr0
    (sum_eq_one_of_tendsto_ratio_pp (hN.eventually_gt_atTop 0) hr)
  have hW : ∀ j, WeakConv (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m σ => resampleProcLInf hG (z m) fun s => σ (kSampleBlock (n m) j s)) atTop
      (νB j) := fun j =>
    weakConv_unifLaw_id_of_tendsto_dBL_pp (T := fun m => Equiv.Perm (Fin (∑ l, n m l)))
      (fun m σ => resampleProcLInf hG (z m) fun s => σ (kSampleBlock (n m) j s)) (hblock j)
  have hGj : ∀ j, AsymptoticallyTight
      (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m σ => resampleProcLInf hG (z m) fun s => σ (kSampleBlock (n m) j s)) atTop :=
    fun j => (hW j).asymptoticallyTight_of_isTight (htB j)
  have hw : AsymptoticallyTight (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m _ => kSampleWeight (n m)) atTop :=
    asymptoticallyTight_of_forall_mem_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
      fun m j _ => kSampleWeight_mem_Icc (n m) j
  have hvec := asymptoticallyTight_pi
    (X := fun j m (σ : Equiv.Perm (Fin (∑ l, n m l))) =>
      resampleProcLInf hG (z m) fun s => σ (kSampleBlock (n m) j s)) hGj
  have hpair := asymptoticallyTight_prod_iff.1 ⟨hw, hvec⟩
  have htight : AsymptoticallyTight
      (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m σ => kSamplePairPermProc hG (n m) (z m) σ) atTop :=
    hpair.comp_continuous (g := fun p => kSamplePairMap p.1 p.2) continuous_kSamplePairMap
  have hcoords := fun (d : ℕ) (c : Fin d → Fin (k + 1) × Fin (k + 1) × 𝓕) =>
    weakConv_coordVec_kSamplePairPermProc hG c (hS d fun a => (c a).2.2) hr0 hr1
      (fun j => hmB j d fun a => (c a).2.2) hF1 hF hN hr hB hL hblock
  obtain ⟨ν', hν', htν', hwν', hint⟩ :=
    exists_weakConv_of_asymptoticallyTight (T := Fin (k + 1) × Fin (k + 1) × 𝓕)
      _ htight hcoords
  have : IsProbabilityMeasure ν' := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d c => by
    rw [map_coordVec_eq (hint d c), hmν]
  rw [heq] at hwν'
  have hνn : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  exact tendsto_dBL_unifLaw_of_weakConv_pp (T := fun m => Equiv.Perm (Fin (∑ l, n m l)))
    (fun m σ => T (kSamplePairPermProc hG (n m) (z m) σ)) (hwν'.map hT)

end Core

/-! ### Conditional convergence and critical values -/

section Conditional

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} [Nonempty 𝓕]
  (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
  {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
  (hk : k ≠ 0) {r : Fin (k + 1) → ℝ} (hr0 : ∀ j, 0 < r j)
  {νB : Fin (k + 1) → Measure (LInf 𝓕)} [∀ j, IsProbabilityMeasure (νB j)]
  (htB : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
    ENNReal.ofReal (1 - ε) ≤ νB j K)
  (hmB : ∀ j d (c : Fin d → 𝓕), (νB j).map (coordVec c) =
    multivariateGaussian 0 ((1 - r j) • S d c))
  {ν : Measure (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕))} [IsProbabilityMeasure ν]
  (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsCompact K ∧
    ENNReal.ofReal (1 - ε) ≤ ν K)
  (hmν : ∀ d (c : Fin d → Fin (k + 1) × Fin (k + 1) × 𝓕), ν.map (coordVec c) =
    (Measure.pi fun _ : Fin (k + 1) => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
      (kSamplePairVec (fun j => √(r j)) (fun a => (c a).1) (fun a => (c a).2.1)))
  {F : 𝒳 → ℝ} (hF1 : ∀ x, 1 ≤ F x) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
  {T : LInf (Fin (k + 1) × Fin (k + 1) × 𝓕) → ℝ} (hT : Continuous T)
include hG hS hk hr0 htB hmB htν hmν hF1 hF hT

/-- **Uniform closeness of the permutation law of a pairwise statistic** (the quantitative form
of `tendsto_dBL_kSamplePairPermLaw`): for every bound `B` and `ε > 0` there is `δ > 0` such that
for all sizes `n₀, …, n_k` and pooled data `z` with `N = ∑ⱼ nⱼ > δ⁻¹`, `|nⱼ/N − rⱼ| < δ`,
`N⁻¹ ∑ᵢ F(zᵢ)² ≤ B`, `N⁻¹ ∑ᵢ F(zᵢ)² 1{F(zᵢ) > δ√N} < δ` and `d_BL(law of G̃ⱼ, νBⱼ) < δ` for
every block, the permutation law of `T` is within `ε` of `ν ∘ T⁻¹`. -/
theorem exists_pos_forall_dBL_kSamplePairPermLaw_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : Fin (k + 1) → ℕ) (z : Fin (∑ l, n l) → 𝒳),
      δ⁻¹ < ((∑ l, n l : ℕ) : ℝ) → (∀ j, |(n j : ℝ) / ∑ l, (n l : ℝ) - r j| < δ) →
      ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i, F (z i) ^ 2 ≤ B →
      ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i,
        (if δ * √((∑ l, n l : ℕ) : ℝ) < F (z i) then F (z i) ^ 2 else 0) < δ →
      (∀ j, dBL (kSampleBlockLaw hG n z j) (νB j) < δ) →
      dBL (kSamplePairPermLaw hG n z T) (ν.map T) < ε := by
  by_contra hcon
  push Not at hcon
  choose n z hNm hrm hBm hLm hbm hεm using
    fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hδ0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hN : Tendsto (fun m => ∑ l, n m l) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) (tendsto_add_atTop_nat 1)
    have h := hNm m
    rw [one_div, inv_inv] at h
    exact_mod_cast h.le
  have hr : ∀ j, Tendsto (fun m => (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop (𝓝 (r j)) := by
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _) (fun m => (hrm m j).le) hδ0
  have hL : ∀ ε' : ℝ, 0 < ε' → Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
      ∑ i, (if ε' * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) then F (z m i) ^ 2 else 0)) atTop
      (𝓝 0) := by
    intro ε' hε'
    refine squeeze_zero' (Eventually.of_forall fun m => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)) ?_ hδ0
    filter_upwards [hδ0.eventually (gt_mem_nhds hε')] with m hm
    refine le_trans ?_ (hLm m).le
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    by_cases h : ε' * √((∑ l, n m l : ℕ) : ℝ) < F (z m i)
    · have h' : 1 / ((m : ℝ) + 1) * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm.le (Real.sqrt_nonneg _)) h
      simp only [h, h', ↓reduceIte, le_refl]
    · simp only [h, ↓reduceIte]
      split_ifs <;> positivity
  have hblock : ∀ j, Tendsto (fun m => dBL (kSampleBlockLaw hG (n m) (z m) j) (νB j)) atTop
      (𝓝 0) := fun j =>
    squeeze_zero (fun m => dBL_nonneg _ _) (fun m => (hbm m j).le) hδ0
  have h := tendsto_dBL_kSamplePairPermLaw hG hS hk hr0 htB hmB htν hmν hF1 hF hN hr hBm hL
    hblock hT
  obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact absurd (hεm m) (not_le.2 hm)

/-- **Conditional weak convergence of the permutation pairwise statistics in outer
probability.** Let pooled data `z_α(ω)` with block sizes `n_{α,0}, …, n_{α,k}` be given along
any filter, with `k ≠ 0`, `N_α → ∞` and `n_{αj}/N_α → rⱼ > 0`. Suppose that the envelope `F ≥ 1`
satisfies `P*(N⁻¹ ∑ᵢ F(zᵢ)² > B) → 0` and the Lindeberg condition in outer probability, and that
the conditional law of every permutation block process `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` converges in outer
probability to `νBⱼ` (marginals `N(0, (1 − rⱼ) S c)`; Theorem 3.8.1 for the subsample `j`).
Then the permutation law of `T` converges in outer probability to `ν ∘ T⁻¹`. -/
theorem condWeakConvOuterProb_kSamplePairPermLaw {B : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {n : ι → Fin (k + 1) → ℕ}
    {z : ∀ i, Ω → Fin (∑ q, n i q) → 𝒳} (hN : Tendsto (fun i => ∑ q, n i q) l atTop)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hB : Tendsto (fun i => μ {ω | B < ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (z i ω p) ^ 2}) l
      (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun i => μ {ω | η ≤
      ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, (if ε * √((∑ q, n i q : ℕ) : ℝ) < F (z i ω p) then
        F (z i ω p) ^ 2 else 0)}) l (𝓝 0))
    (hblock : ∀ j, CondWeakConvOuterProb μ (fun i ω => kSampleBlockLaw hG (n i) (z i ω) j) l
      (νB j)) :
    CondWeakConvOuterProb μ (fun i ω => kSamplePairPermLaw hG (n i) (z i ω) T) l (ν.map T) := by
  simp only [condWeakConvOuterProb_iff] at hblock ⊢
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := exists_pos_forall_dBL_kSamplePairPermLaw_lt hG hS hk hr0 htB hmB
    htν hmν hF1 hF hT B hε
  have hsum : Tendsto (fun i => μ {ω | B < ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (z i ω p) ^ 2} +
      μ {ω | δ ≤ ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, (if δ * √((∑ q, n i q : ℕ) : ℝ) <
        F (z i ω p) then F (z i ω p) ^ 2 else 0)} +
      ∑ j, μ {ω | δ / 2 < dBL (kSampleBlockLaw hG (n i) (z i ω) j) (νB j)}) l (𝓝 0) := by
    have h3 := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1)))
      fun j _ => hblock j (δ / 2) (half_pos hδ)
    simpa using (hB.add (hL δ hδ δ hδ)).add h3
  have hNev : ∀ᶠ i in l, δ⁻¹ < ((∑ q, n i q : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN).eventually_gt_atTop _
  have hrev : ∀ᶠ i in l, ∀ j, |(n i j : ℝ) / ∑ q, (n i q : ℝ) - r j| < δ :=
    eventually_all.2 fun j => by
      have := (hr j).eventually (Metric.ball_mem_nhds _ hδ)
      simpa [Real.dist_eq] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hNev, hrev] with i hNi hri
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_iUnion_fintype_le μ _)))
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  push Not at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact lt_asymm hω (hunif _ _ hNi hri h1 h2 fun j => (h3 j).trans_lt (half_lt_self hδ))

/-- **Almost sure conditional convergence of the permutation pairwise statistics**: under the
almost sure forms of the hypotheses of `condWeakConvOuterProb_kSamplePairPermLaw` (eventual
bound `N⁻¹ ∑ᵢ F(zᵢ)² ≤ B`, the Lindeberg condition, and `d_BL` convergence of every block law),
`d_BL` of the permutation law of `T` from `ν ∘ T⁻¹` tends to `0` almost surely. -/
theorem ae_tendsto_dBL_kSamplePairPermLaw {B : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {n : ι → Fin (k + 1) → ℕ}
    {z : ∀ i, Ω → Fin (∑ q, n i q) → 𝒳} (hN : Tendsto (fun i => ∑ q, n i q) l atTop)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hB : ∀ᵐ ω ∂μ, ∀ᶠ i in l, ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (z i ω p) ^ 2 ≤ B)
    (hL : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → Tendsto (fun i => ((∑ q, n i q : ℕ) : ℝ)⁻¹ *
      ∑ p, (if ε * √((∑ q, n i q : ℕ) : ℝ) < F (z i ω p) then F (z i ω p) ^ 2 else 0)) l
      (𝓝 0))
    (hblock : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (kSampleBlockLaw hG (n i) (z i ω) j) (νB j))
      l (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (kSamplePairPermLaw hG (n i) (z i ω) T) (ν.map T)) l
      (𝓝 0) := by
  filter_upwards [hB, hL, ae_all_iff.2 hblock] with ω hBω hLω hbω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := exists_pos_forall_dBL_kSamplePairPermLaw_lt hG hS hk hr0 htB hmB
    htν hmν hF1 hF hT B hε
  have hNev : ∀ᶠ i in l, δ⁻¹ < ((∑ q, n i q : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN).eventually_gt_atTop _
  have hrev : ∀ᶠ i in l, ∀ j, |(n i j : ℝ) / ∑ q, (n i q : ℝ) - r j| < δ :=
    eventually_all.2 fun j => by
      have := (hr j).eventually (Metric.ball_mem_nhds _ hδ)
      simpa [Real.dist_eq] using this
  have hbev : ∀ᶠ i in l, ∀ j, dBL (kSampleBlockLaw hG (n i) (z i ω) j) (νB j) < δ :=
    eventually_all.2 fun j => (hbω j).eventually (gt_mem_nhds hδ)
  filter_upwards [hNev, hrev, hBω, (hLω δ hδ).eventually (gt_mem_nhds hδ), hbev] with i h1 h2
    h3 h4 h5
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)]
  exact hunif _ _ h1 h2 h3 h4 h5

/-- **Convergence of the permutation critical values in outer probability**: under the
hypotheses of `condWeakConvOuterProb_kSamplePairPermLaw`, if `ν ∘ T⁻¹` crosses `α` strictly at
`c`, then `c̃_α → c` in outer probability. -/
theorem tendstoOuterProb_kSamplePairPermCritVal {B : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {n : ι → Fin (k + 1) → ℕ}
    {z : ∀ i, Ω → Fin (∑ q, n i q) → 𝒳} (hN : Tendsto (fun i => ∑ q, n i q) l atTop)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hB : Tendsto (fun i => μ {ω | B < ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (z i ω p) ^ 2}) l
      (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun i => μ {ω | η ≤
      ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, (if ε * √((∑ q, n i q : ℕ) : ℝ) < F (z i ω p) then
        F (z i ω p) ^ 2 else 0)}) l (𝓝 0))
    (hblock : ∀ j, CondWeakConvOuterProb μ (fun i ω => kSampleBlockLaw hG (n i) (z i ω) j) l
      (νB j)) {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map T) α c) :
    TendstoOuterProb μ (fun i ω => kSamplePairPermCritVal hG (n i) (z i ω) T α) l
      fun _ => c :=
  have : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  CondWeakConvOuterProb.tendstoOuterProb_upperQuantile hc
    (condWeakConvOuterProb_kSamplePairPermLaw hG hS hk hr0 htB hmB htν hmν hF1 hF hT hN hr hB
      hL hblock)

/-- **Almost sure convergence of the permutation critical values**: under the hypotheses of
`ae_tendsto_dBL_kSamplePairPermLaw` and a strict crossing of `ν ∘ T⁻¹` at `c`, `c̃_α → c`
almost surely. -/
theorem ae_tendsto_kSamplePairPermCritVal {B : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {n : ι → Fin (k + 1) → ℕ}
    {z : ∀ i, Ω → Fin (∑ q, n i q) → 𝒳} (hN : Tendsto (fun i => ∑ q, n i q) l atTop)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hB : ∀ᵐ ω ∂μ, ∀ᶠ i in l, ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (z i ω p) ^ 2 ≤ B)
    (hL : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → Tendsto (fun i => ((∑ q, n i q : ℕ) : ℝ)⁻¹ *
      ∑ p, (if ε * √((∑ q, n i q : ℕ) : ℝ) < F (z i ω p) then F (z i ω p) ^ 2 else 0)) l
      (𝓝 0))
    (hblock : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (kSampleBlockLaw hG (n i) (z i ω) j) (νB j))
      l (𝓝 0)) {α c : ℝ} (hc : IsStrictUpperQuantile (ν.map T) α c) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => kSamplePairPermCritVal hG (n i) (z i ω) T α) l (𝓝 c) := by
  filter_upwards [ae_tendsto_dBL_kSamplePairPermLaw hG hS hk hr0 htB hmB htν hmν hF1 hF hT hN
    hr hB hL hblock] with ω hω
  have : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := exists_pos_forall_dBL_lt_abs_upperQuantile_sub_le hc (half_pos hε)
  filter_upwards [hω.eventually (gt_mem_nhds hδ)] with i hi
  rw [Real.dist_eq]
  exact (hq _ inferInstance hi).trans_lt (half_lt_self hε)

end Conditional

/-! ### The tests under the null hypothesis -/

section Null

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The permutation tests of Problem 3.8.3 under the null hypothesis.** Let `𝓕` be pointwise
measurable with a measurable envelope `G ∈ L₂(P)` and a finite `L₂(P)` bracketing integral, and
let `k + 1 ≥ 2` independent i.i.d. samples from `P` have sizes `nⱼ → ∞` with `nⱼ/N → rⱼ > 0`,
along a countably generated filter. Then the pairwise array `√(nᵢnⱼ/N)(ℙ_{i,nᵢ} − ℙ_{j,nⱼ})`
converges weakly to a tight law `ν` with centered Gaussian marginals
`N(0, kSamplePairCov √r I J Cov_P)`; for every continuous statistic `T` of the array (the book's
`kSamplePairSumNorm` and `‖·‖`), `T ⇝ ν ∘ T⁻¹`, the permutation law of `T` given the pooled
sample converges to `ν ∘ T⁻¹` in outer probability, and whenever `ν ∘ T⁻¹` crosses `α` strictly
at `c'` without an atom there, the permutation critical value converges to `c'` in outer
probability and `P*(T > c̃_α) → α`. -/
theorem kSamplePairPermTest_of_l2Bracketing [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGm : Measurable G)
    (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) (hk : k ≠ 0) {r : Fin (k + 1) → ℝ}
    (hr0 : ∀ j, 0 < r j)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    {T : LInf (Fin (k + 1) × Fin (k + 1) × 𝓕) → ℝ} (hT : Continuous T) :
    ∃ ν : Measure (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin (k + 1) × Fin (k + 1) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → Fin (k + 1) × Fin (k + 1) × 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (kSamplePairCov (fun j => √(r j)) (fun a => (φ a).1)
          (fun a => (φ a).2.1)
          (covMatrix P fun x => WithLp.toLp 2 fun a => ((φ a).2.2 : 𝒳 → ℝ) x))) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => T (kSamplePairProc hB (n i) ω)) l (ν.map T) ∧
      CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSamplePairPermLaw hG (n i) (kSamplePool (n i) ω) T) l (ν.map T) ∧
      ∀ α c' : ℝ, IsStrictUpperQuantile (ν.map T) α c' → ν.map T {c'} = 0 →
        TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
          (fun i ω => kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) T α) l
          (fun _ => c') ∧
        Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
          {ω | kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) T α <
            T (kSamplePairProc hB (n i) ω)}) l (𝓝 (ENNReal.ofReal α)) := by
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  set S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ := fun d φ =>
    covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x with hSdef
  have hS : ∀ d (φ : Fin d → 𝓕), (S d φ).PosSemidef := fun d φ => by
    have h := posSemidef_covMatrix_of_envelope (μ := canonLaw P) (X := canonSample)
      (measurable_canonSample 0) hpm (by rw [map_canonSample]; exact hGP) hG φ
    rwa [map_canonSample] at h
  -- the null limit of the pairwise array
  obtain ⟨νP, hνP, htP, hwP, hint₀⟩ :=
    (isDonskerL2_of_l2Bracketing hFm hJ).exists_weakConv hFm (hGP.integrable one_le_two) hG
  have : IsProbabilityMeasure νP := hνP
  have hmP : ∀ d (φ : Fin d → 𝓕), νP.map (coordVec φ) = multivariateGaussian 0 (S d φ) :=
    fun d φ => by
      rw [map_coordVec_eq (hint₀ d φ), empiricalCovMatrix_eq_covMatrix_map
        (measurable_canonSample 0) fun j => hFm _ (φ j).2, map_canonSample]
  obtain ⟨ν, hν, htν, hwν, hmν, -, -⟩ :=
    weakConv_kSamplePairProc hFm hB htP (by exact hwP) hmP hn hr
  have : IsProbabilityMeasure ν := hν
  -- the block limits
  choose νB hνB htB hmB hcB using fun j =>
    exists_condWeakConvOuterProb_kSampleBlockLaw hpm hGP hG hJ hn hr0 hr j
  have : ∀ j, IsProbabilityMeasure (νB j) := hνB
  -- the envelope `F = G + 1`
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    obtain ⟨⟨f, hf⟩⟩ := (inferInstance : Nonempty 𝓕)
    exact le_trans (abs_nonneg _) (hG f hf x)
  have hF2 : MemLp (fun x => G x + 1) 2 P := hGP.add (memLp_const 1)
  obtain ⟨hBd, hLd⟩ := tendsto_measure_kSamplePool_moments P (hGm.add_const 1) hF2
    (fun y => by linarith [hG0 y]) hn
  have hNt : Tendsto (fun i => ∑ q, n i q) l atTop := tendsto_atTop_mono
    (fun i => Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0)) (hn 0)
  have hcond := condWeakConvOuterProb_kSamplePairPermLaw hG hS hk hr0 htB
    (fun j d φ => hmB j d φ) htν hmν (F := fun x => G x + 1) (fun x => by linarith [hG0 x])
    (fun f hf x => by linarith [hG f hf x]) hT hNt hr hBd hLd hcB
  refine ⟨ν, hν, htν, fun d φ => (hmν d φ).trans
    (map_kSamplePairVec_pi_multivariateGaussian (hS _ _) _ _ _), hwν.map hT, hcond,
    fun α c' hc' hatom => ?_⟩
  have hνn : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  have hĉ : TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
      (fun i ω => kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) T α) l
      (fun _ => c') :=
    CondWeakConvOuterProb.tendstoOuterProb_upperQuantile hc' hcond
  refine ⟨hĉ, ?_⟩
  have h := tendsto_measure_lt_of_weakConv (hwν.map hT) hĉ hatom
  rwa [hc'.measure_Ioi_eq hatom] at h

/-- **The permutation supremum test of Problem 3.8.3 with the strict crossing discharged.**
Under the hypotheses of `kSamplePairPermTest_of_l2Bracketing` (at least two samples, `k + 2`),
if some `f ∈ 𝓕` has positive variance under `P`, then for every `α ∈ (0, 1)`, with `c` the upper
`α`-quantile of the null limit law of `sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`: `c > 0`,
the permutation critical value converges to `c` in outer probability, and the permutation test
has asymptotic level exactly `α`. The strict crossing and the absence of an atom come from
Corollary A.2.10 (`isStrictUpperQuantile_map_norm_kSamplePair`). -/
theorem kSamplePairPermTest_norm_of_l2Bracketing [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGm : Measurable G)
    (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin (k + 2) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin (k + 2) → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) (hv : 0 < variance f P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ν : Measure (LInf (Fin (k + 2) × Fin (k + 2) × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin (k + 2) × Fin (k + 2) × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → Fin (k + 2) × Fin (k + 2) × 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (kSamplePairCov (fun j => √(r j)) (fun a => (φ a).1)
          (fun a => (φ a).2.1)
          (covMatrix P fun x => WithLp.toLp 2 fun a => ((φ a).2.2 : 𝒳 → ℝ) x))) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      TendstoOuterProb (Measure.pi fun _ : Fin (k + 2) => canonLaw P)
        (fun i ω => kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) (‖·‖) α) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin (k + 2) => canonLaw P)
        {ω | kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) (‖·‖) α <
          ‖kSamplePairProc hB (n i) ω‖}) l (𝓝 (ENNReal.ofReal α)) := by
  obtain ⟨ν, hν, htν, hmν, -, -, hall⟩ := kSamplePairPermTest_of_l2Bracketing (k := k + 1) hpm
    hGm hGP hG hJ hB hn k.succ_ne_zero hr0 hr continuous_norm
  have : IsProbabilityMeasure ν := hν
  have hpos : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => Nat.zero_le (n i j))
      (Finset.mem_univ 0))
  have hr1 : ∑ j, r j = 1 := sum_eq_one_of_tendsto_ratio_pp hpos hr
  have hf' : 0 < (covMatrix P fun x => WithLp.toLp 2 fun _ : Fin 1 => f x) 0 0 := by
    simp only [covMatrix, Matrix.of_apply]
    rw [show (fun ω : 𝒳 => (WithLp.toLp 2 (fun _ : Fin 1 => f ω) : EuclideanSpace ℝ (Fin 1)) 0)
      = f from rfl, covariance_self (hpm.1 f hf).aemeasurable]
    exact hv
  have hS : ∀ d (φ : Fin d → 𝓕), (covMatrix P fun x =>
      WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x).PosSemidef := fun d φ => by
    have h := posSemidef_covMatrix_of_envelope (μ := canonLaw P) (X := canonSample)
      (measurable_canonSample 0) hpm (by rw [map_canonSample]; exact hGP) hG φ
    rwa [map_canonSample] at h
  obtain ⟨h1, h2, h3⟩ := isStrictUpperQuantile_map_norm_kSamplePair
    (S := fun d (φ : Fin d → 𝓕) => covMatrix P fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)
    hS (fun j => (hr0 j).le) hr1 htν hmν (f := ⟨f, hf⟩) (by exact hf') hα0 hα1
  exact ⟨ν, hν, htν, hmν, h2, hall α _ h1 h3⟩

/-- **The permutation supremum test of Problem 3.8.3 without convergent proportions.** Under
the hypotheses of `kSamplePairPermTest_norm_of_l2Bracketing` but with no condition on the ratios
`nⱼ/∑ₗ nₗ` beyond `nⱼ ≥ c ∑ₗ nₗ` eventually (`c > 0`), the permutation test based on
`sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` has asymptotic level exactly `α`. The null limit
depends on the limit proportions and the critical values need not converge; the proof passes to
subsequences along which the weights `√(nⱼ/N)` converge (their limits are at least `√c`). -/
theorem tendsto_measure_kSamplePairPermCritVal_norm_lt_of_l2Bracketing [Nonempty 𝓕]
    {P : Measure 𝒳} [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕)
    (hGm : Measurable G) (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 2) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    (hv : 0 < variance f P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (Measure.pi fun _ : Fin (k + 2) => canonLaw P)
      {ω | kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) (‖·‖) α <
        ‖kSamplePairProc hB (n i) ω‖}) l (𝓝 (ENNReal.ofReal α)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hK : IsCompact (univ.pi fun _ : Fin (k + 2) => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨u₀, -, ψ, hψ, hu₀⟩ := hK.tendsto_subseq (x := fun m => kSampleWeight (n (ns m)))
    fun m j _ => kSampleWeight_mem_Icc _ j
  have hθ : Tendsto (fun m => ns (ψ m)) atTop l := hns.comp hψ.tendsto_atTop
  have hnU : ∀ j, Tendsto (fun m => n (ns (ψ m)) j) atTop atTop := fun j => (hn j).comp hθ
  have hpos : ∀ᶠ m in atTop, 0 < ∑ q, n (ns (ψ m)) q := by
    filter_upwards [(hnU 0).eventually_gt_atTop 0] with m hm
    exact lt_of_lt_of_le hm (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ 0))
  have hr : ∀ j, Tendsto (fun m => (n (ns (ψ m)) j : ℝ) / ∑ q, (n (ns (ψ m)) q : ℝ)) atTop
      (𝓝 (u₀ j ^ 2)) := by
    intro j
    refine ((((continuous_apply j).tendsto u₀).comp hu₀).pow 2).congr fun m => ?_
    simp only [Function.comp_apply, kSampleWeight]
    exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have hrc : ∀ j, c ≤ u₀ j ^ 2 := fun j => ge_of_tendsto (hr j) (by
    filter_upwards [hθ.eventually (hnc j), hpos] with m hm hNm
    rw [le_div_iff₀ (by exact_mod_cast hNm)]
    exact hm)
  obtain ⟨ν, -, -, -, -, -, h⟩ := kSamplePairPermTest_norm_of_l2Bracketing hpm hGm hGP hG hJ hB
    hnU (r := fun j => u₀ j ^ 2) (fun j => hc.trans_le (hrc j)) hr hf hv hα0 hα1
  exact ⟨ψ, h⟩

end Null

/-! ### Non-vacuity -/

section Examples

/-- The class of rational half-line indicators: pointwise measurable, with a finite `L₂(P)`
bracketing integral for every law `P` on `ℝ`. -/
private theorem ratHalfLineClass_facts_pp (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseMeasurable ratHalfLineClass ∧
      l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  exact ⟨⟨hmeas, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)⟩

/-- The proportions of the sizes `nⱼ = (j + 1)(i + 1)` of three samples are `(j + 1)/6`. -/
private theorem tendsto_kSamplePairPermSizes_ratio (j : Fin 3) :
    Tendsto (fun i : ℕ => ((((j : ℕ) + 1) * (i + 1) : ℕ) : ℝ) /
      ∑ m : Fin 3, ((((m : ℕ) + 1) * (i + 1) : ℕ) : ℝ)) atTop (𝓝 (((j : ℕ) + 1 : ℝ) / 6)) := by
  refine tendsto_const_nhds.congr fun i => ?_
  simp only [Fin.sum_univ_three, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  field_simp
  push_cast [Nat.succ_eq_add_one]
  ring

private theorem tendsto_kSamplePairPermSizes (j : Fin 3) :
    Tendsto (fun i : ℕ => ((j : ℕ) + 1) * (i + 1)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (tendsto_add_atTop_nat 1)

/-- **A fully concrete instance of the permutation supremum test**: three samples of sizes
`(j + 1)(i + 1)` (proportions `1/6, 1/3, 1/2`) from the two-point law `½(δ₀ + δ₁)`, the
Kolmogorov–Smirnov class of rational half-line indicators, and `α ∈ (0, 1)`: the permutation
critical value for `sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` converges in outer probability
to a constant `c > 0`, and the permutation test has asymptotic level exactly `α`. -/
theorem kSamplePairPermTest_norm_twoPoint {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c : ℝ, 0 < c ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 3 =>
          canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
        (fun i ω => kSamplePairPermCritVal ratHalfLineClass_le_one
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω) (‖·‖) α) atTop
        (fun _ => c) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 3 =>
          canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
        {ω | kSamplePairPermCritVal ratHalfLineClass_le_one
            (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))
            (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω) (‖·‖) α <
          ‖kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
            ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
            (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω‖}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts_pp
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1))
  obtain ⟨ν, -, -, -, h0, h1, h2⟩ := kSamplePairPermTest_norm_of_l2Bracketing (k := 1) hpm
    measurable_const (memLp_const 1) ratHalfLineClass_le_one hJ _ tendsto_kSamplePairPermSizes
    (r := fun j => ((j : ℕ) + 1 : ℝ) / 6) (fun j => by positivity)
    tendsto_kSamplePairPermSizes_ratio (mem_range_self 1)
    variance_indicator_Ici_one_twoPoint_pos hα0 hα1
  exact ⟨_, h0, h1, h2⟩

private theorem kSamplePairOscSizes_ge_pp (i : ℕ) (j : Fin 3) :
    (1 / 4 : ℝ) * ∑ q, (kSamplePairOscSizes i q : ℝ) ≤ kSamplePairOscSizes i j := by
  have hsum : ∑ q, (kSamplePairOscSizes i q : ℝ) ≤ 4 * ((i : ℝ) + 1) := by
    simp only [Fin.sum_univ_three, kSamplePairOscSizes]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    split_ifs <;> push_cast <;> linarith
  have hge : ((i : ℝ) + 1) ≤ kSamplePairOscSizes i j := by
    fin_cases j <;> simp [kSamplePairOscSizes]
    split_ifs <;> linarith
  linarith

private theorem tendsto_kSamplePairOscSizes_pp (j : Fin 3) :
    Tendsto (fun i => kSamplePairOscSizes i j) atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_add_atTop_nat 1)
  fin_cases j <;> simp [kSamplePairOscSizes]
  split_ifs <;> omega

/-- **A fully concrete instance of the permutation supremum test without convergent
proportions**: three samples of sizes `i + 1`, `i + 1` or `2(i + 1)` (as `i` is even or odd) and
`i + 1` from the two-point law `½(δ₀ + δ₁)`, so that `n₀/N` alternates between `1/3` and `1/4`
(`kSamplePairOscSizes_ratio`), the Kolmogorov–Smirnov class of rational half-line indicators,
and `α ∈ (0, 1)`: the permutation test based on `sup_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`
has asymptotic level exactly `α`. -/
theorem kSamplePairPermTest_norm_oscTwoPoint {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun i => (Measure.pi fun _ : Fin 3 =>
        canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
      {ω | kSamplePairPermCritVal ratHalfLineClass_le_one (kSamplePairOscSizes i)
          (kSamplePool (kSamplePairOscSizes i) ω) (‖·‖) α <
        ‖kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
          (kSamplePairOscSizes i) ω‖}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts_pp
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1))
  exact tendsto_measure_kSamplePairPermCritVal_norm_lt_of_l2Bracketing (k := 1) hpm
    measurable_const (memLp_const 1) ratHalfLineClass_le_one hJ _ tendsto_kSamplePairOscSizes_pp
    (c := 1 / 4) (by norm_num)
    (fun j => Eventually.of_forall fun i => kSamplePairOscSizes_ge_pp i j)
    (mem_range_self 1) variance_indicator_Ici_one_twoPoint_pos hα0 hα1

/-- **Non-vacuity of the permutation sum test**: three samples of sizes `(j + 1)(i + 1)` from
any law `P` on `ℝ` and the class of rational half-line indicators: the statistic
`∑_{i≠j} √(nᵢnⱼ/N)‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` converges weakly to `L = ν ∘ kSamplePairSumNorm⁻¹`,
and its permutation law given the pooled sample converges to `L` in outer probability. -/
theorem condWeakConvOuterProb_kSamplePairPermLaw_sum_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf (Fin 3 × Fin 3 × ratHalfLineClass)), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePairSumNorm (kSamplePairProc
          (isPointwiseCenteredBounded_ratHalfLineClass P)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)) atTop
        (ν.map kSamplePairSumNorm) ∧
      CondWeakConvOuterProb (Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePairPermLaw ratHalfLineClass_le_one
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω) kSamplePairSumNorm) atTop
        (ν.map kSamplePairSumNorm) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts_pp P
  obtain ⟨ν, hν, -, -, hw, hcond, -⟩ := kSamplePairPermTest_of_l2Bracketing (k := 2) hpm
    measurable_const (memLp_const 1) ratHalfLineClass_le_one hJ
    (isPointwiseCenteredBounded_ratHalfLineClass P) tendsto_kSamplePairPermSizes two_ne_zero
    (r := fun j => ((j : ℕ) + 1 : ℝ) / 6) (fun j => by positivity)
    tendsto_kSamplePairPermSizes_ratio continuous_kSamplePairSumNorm
  exact ⟨ν, hν, hw, hcond⟩

end Examples

end EmpiricalProcess
