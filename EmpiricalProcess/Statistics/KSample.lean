/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TwoSample
import EmpiricalProcess.Weak.BallHilbertCriteria
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# The `k`-sample problem

van der Vaart and Wellner (2023), Problems 3.8.2 and 3.8.3 (p. 512).

Samples `X_{j1}, …, X_{j,nⱼ}` (`j = 1, …, k`) live on the product
`((𝒳^∞)^k, (P^∞)^{⊗k})` of canonical spaces, with sample sizes `nⱼ = n α j` along an arbitrary
filter. `N = ∑ⱼ nⱼ`, `ℙ_{j,nⱼ}` is the empirical measure of the `j`th sample and `ℍ_N` that of the
pooled sample.

## Main results

* `kSampleProc`, `kSampleProc_apply`: the process
  `K(f) = ∑ⱼ nⱼ (ℙ_{j,nⱼ} f − ℍ_N f)²` in `ℓ^∞(𝓕)`, written as
  `∑ⱼ (𝔾ⱼ − uⱼ ∑ₗ uₗ 𝔾ₗ)²` with `uⱼ = √(nⱼ/N)` and `𝔾ⱼ` the empirical process of sample `j`.
* `weakConv_kSampleProc`, `IsDonskerL2.weakConv_kSampleProc`: **Problem 3.8.2**. Under the null
  hypothesis `P₁ = ⋯ = P_{k+1} = P`, if every `nⱼ → ∞`, then `K` converges weakly in `ℓ^∞(𝓕)` to a
  tight Borel law whose finite-dimensional marginals are those of `∑_{j=1}^{k} 𝔾ⱼ²` for i.i.d.
  centered Gaussian vectors with the covariance of the `P`-Brownian bridge; hence `‖K‖_𝓕`
  converges weakly to the image law. **No condition on the ratios `nⱼ/N` is needed**: along any
  ultrafilter the weights converge to a unit vector `u`, and the limit `‖𝔾‖² − (u·𝔾)²` has the
  same law for every unit `u`, by rotation invariance of i.i.d. Gaussian vectors
  (`map_kSampleQuad_pi_multivariateGaussian`).
* `kSamplePairProc`, `kSamplePairProc_apply`, `weakConv_kSamplePairProc`,
  `IsDonskerL2.weakConv_kSamplePairProc`: **Problem 3.8.3**. The array
  `√(nᵢnⱼ/N)(ℙ_{i,nᵢ} − ℙ_{j,nⱼ})`, indexed by `(i, j, f)`, converges weakly in
  `ℓ^∞(Fin k × Fin k × 𝓕)` under the null hypothesis when every `nⱼ → ∞` and `nⱼ/N → rⱼ`
  (`rⱼ = 0` allowed); the limit has the marginals of `√rⱼ 𝔾ᵢ − √rᵢ 𝔾ⱼ` for i.i.d. Gaussian
  `𝔾ᵢ`. Consequently the statistics `∑_{i≠j} √(nᵢnⱼ/N) ‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`
  (`kSamplePairSumNorm`) and `sup_{i≠j} √(nᵢnⱼ/N) ‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` (the norm of the
  array, whose diagonal vanishes, `kSamplePairMap_apply_self`) converge weakly to the images of
  the limit. The problem only says to "consider tests based on" these two statistics and states
  no limit; the null limit is this formalization's reading of it, and the ratio condition
  `nⱼ/N → rⱼ` is a hypothesis added here.
* Non-vacuity: `weakConv_kSampleProc_monotoneUnitClass` (three samples of sizes `i + 1`,
  `2i + 1` and alternately `i + 1`, `(i + 1)²`, so that `nⱼ/N` does not converge) and
  `weakConv_kSamplePairProc_monotoneUnitClass` (sizes `(j + 1)(i + 1)`, `rⱼ = (j + 1)/6`), for the
  class of monotone functions `ℝ → [0, 1]` and any law `P` on `ℝ`.
* Tools: `weakConv_pi_map_of_tendsto` (independent finite-dimensional components with a
  convergent deterministic parameter), `asymptoticallyTight_pi`,
  `AsymptoticallyTight.comp_eval_pi`, `asymptoticallyTight_of_forall_mem_isCompact`,
  `lInfStack`, `lInfOfFintype`.

## Conventions and deviations

* The book indexes the samples by `j = 1, …, k` and states the limit `∑_{j=1}^{k−1} 𝔾ⱼ²`; in
  Problem 3.8.2 the library has `k + 1` samples and the limit `∑_{j=1}^{k} 𝔾ⱼ²`.
* The limit is identified through its finite-dimensional marginals: a tight Borel law on
  `ℓ^∞(𝓕)` is determined by them (Lemma 1.5.3, `measure_eq_of_map_coordVec_eq_of_isTight`). The
  joint law of independent copies of a tight law on the non-separable space `ℓ^∞(𝓕)` is not
  constructed.
* Donsker hypotheses: `weakConv_kSampleProc` and `weakConv_kSamplePairProc` assume only that
  `𝔾ₙ` converges weakly to a tight law with centered Gaussian marginals; the `IsDonskerL2`
  versions take the library's `L₂` Donsker predicate with an integrable envelope (the book:
  `𝓕` is `P`-Donsker and `‖P‖_𝓕 < ∞`). The members of `𝓕` are assumed measurable.
* With `N = 0` or `nⱼ = 0` the formulas use Lean's conventions `0⁻¹ = 0`, `√0 = 0`.
* Misprint in the book: Problem 3.8.2 calls the pooled empirical measure `ℍₙ` in the text and
  `ℍ_N` in the display.

## Not formalized

* This file contains the null limits only. The bootstrap and permutation critical values of
  Problem 3.8.2 (the last sentence of the problem) are in
  `EmpiricalProcess.Statistics.KSampleBootstrap`,
  `EmpiricalProcess.Statistics.KSampleBootstrapNull`,
  `EmpiricalProcess.Statistics.KSamplePermutation` and
  `EmpiricalProcess.Statistics.KSamplePermutationNull`; those of Problem 3.8.3 are in
  `EmpiricalProcess.Statistics.KSamplePairBootstrap`,
  `EmpiricalProcess.Statistics.KSamplePairBootstrapNull` and
  `EmpiricalProcess.Statistics.KSamplePairPermutation`; the divergence of the statistics and
  the consistency of the tests under fixed alternatives are in
  `EmpiricalProcess.Statistics.KSampleAlternatives`.
* In Problem 3.8.3 the limit depends on `r = lim nⱼ/N` (for `k = 2` it does not, by
  Problem 3.8.1); see `ne_of_map_coordVec_kSamplePair` and `ne_kSamplePairLimit_ratHalfLine`.
  Two size sequences with different limiting proportions give different limits of the array
  (`ne_kSamplePairLimit_ratHalfLine`); that an interleaved sequence of sizes then has a
  non-convergent array is not formalized. The asymptotic level of the bootstrap tests without
  convergent ratios is `tendsto_measure_kSamplePairBootCritVal_lt_of_l2Bracketing`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace EmpiricalProcess

variable {d : ℕ}

/-- The rotation `y ↦ (∑ⱼ bᵢⱼ yⱼ)ᵢ` of a `k`-tuple of vectors in `ℝ^d` by the orthonormal
basis `b` of `ℝ^k` (rows of an orthogonal matrix). -/
noncomputable def kSampleRot {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
    (y : Fin k → EuclideanSpace ℝ (Fin d)) : Fin k → EuclideanSpace ℝ (Fin d) :=
  fun i => ∑ j, (b i j) • y j

/-- Coordinates of `kSampleRot`. -/
theorem kSampleRot_apply {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
    (y : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) (a : Fin d) :
    kSampleRot b y i a = ∑ j, b i j * y j a := by
  simp [kSampleRot]

/-- Parseval's identity for an orthonormal basis of `ℝ^k`, in coordinates. -/
theorem sum_sq_orthonormalBasis_euclidean {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k)) :
    ∑ i, (∑ j, b i j * v j) ^ 2 = ∑ j, v j ^ 2 := by
  have h := b.sum_inner_mul_inner v v
  have e : ∀ x y : EuclideanSpace ℝ (Fin k), inner ℝ x y = ∑ j, x j * y j := fun x y => by
    simp [PiLp.inner_apply, mul_comm]
  simp only [real_inner_comm v, e] at h
  have h' : ∀ i, ∑ j, b i j * v j = ∑ j, v j * b i j := fun i =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [h', sq]
  exact h

/-- `kSampleRot b` is continuous. -/
theorem continuous_kSampleRot {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) :
    Continuous (kSampleRot (d := d) b) := by
  unfold kSampleRot
  fun_prop

/-- **Rotation invariance**: the law of `k` i.i.d. `N(0, S)` vectors in `ℝ^d` is invariant
under `kSampleRot b` for every orthonormal basis `b` of `ℝ^k`. Proved through characteristic
functions. -/
theorem map_kSampleRot_pi_multivariateGaussian {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    (Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map (kSampleRot b) =
      Measure.pi fun _ : Fin k => multivariateGaussian 0 S := by
  have hm : Measurable (kSampleRot (d := d) b) := (continuous_kSampleRot b).measurable
  refine (charFun_eq_pi_iff).1 fun t => ?_
  set t' : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 (fun j => ∑ i, b i j • t i) with ht'
  have hinner : ∀ y : Fin k → EuclideanSpace ℝ (Fin d),
      inner ℝ (WithLp.toLp 2 (kSampleRot b y)) t = inner ℝ (WithLp.toLp 2 y) t' := by
    intro y
    simp only [PiLp.inner_apply, kSampleRot, ht', sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [Finset.sum_comm]
  have h1 : charFun (((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      (kSampleRot b)).map (WithLp.toLp 2)) t =
      charFun ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map (WithLp.toLp 2)) t' := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_map hm.aemeasurable (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    simp only [hinner]
  rw [h1, charFun_pi]
  simp only [charFun_multivariateGaussian hS, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have horth : ∀ i i', ∑ j, b i j * b i' j = if i = i' then 1 else 0 := by
    intro i i'
    rw [← orthonormal_iff_ite.1 b.orthonormal i i']
    simp [PiLp.inner_apply, mul_comm]
  have hq : ∑ j, (t'.ofLp j).ofLp ⬝ᵥ S.mulVec (t'.ofLp j).ofLp =
      ∑ i, (t.ofLp i).ofLp ⬝ᵥ S.mulVec (t.ofLp i).ofLp := by
    simp only [ht', WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
      dotProduct_sum, sum_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    calc _ = ∑ i, ∑ i', (∑ j, b i j * b i' j) *
          ((t.ofLp i').ofLp ⬝ᵥ S.mulVec (t.ofLp i).ofLp) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by simp [horth]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, hq]

/-- The finite-dimensional form of the `k`-sample statistic:
`a ↦ ∑ⱼ (yⱼ(a) − uⱼ ∑ₗ uₗ yₗ(a))²`. -/
noncomputable def kSampleQuad {k : ℕ} (u : Fin k → ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a => ∑ j, (y j a - u j * ∑ l, u l * y l a) ^ 2

/-- The coordinatewise sum of squares `a ↦ ∑ⱼ zⱼ(a)²`. -/
noncomputable def kSampleSqSum {k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a => ∑ j, z j a ^ 2

/-- `kSampleQuad` is jointly continuous. -/
theorem continuous_kSampleQuad {k : ℕ} :
    Continuous fun p : (Fin k → ℝ) × (Fin k → EuclideanSpace ℝ (Fin d)) =>
      kSampleQuad p.1 p.2 := by
  unfold kSampleQuad
  fun_prop

/-- `kSampleSqSum` is continuous. -/
theorem continuous_kSampleSqSum {k : ℕ} :
    Continuous (kSampleSqSum (d := d) (k := k)) := by
  unfold kSampleSqSum
  fun_prop

/-- For a unit vector `u` and an orthonormal basis `b` with first vector `u`,
`∑ⱼ (yⱼ − uⱼ (u·y))² = ∑_{i ≥ 1} ((b y)ᵢ)²` coordinatewise. -/
theorem kSampleQuad_eq_kSampleSqSum {k : ℕ} {u : Fin (k + 1) → ℝ} (hu : ∑ j, u j ^ 2 = 1)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))))
    (hb : ∀ j, b 0 j = u j) (y : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    kSampleQuad u y = kSampleSqSum (fun i : Fin k => kSampleRot b y i.succ) := by
  simp only [kSampleQuad, kSampleSqSum]
  congr 1
  funext a
  set s := ∑ l, u l * y l a with hs
  have h1 : ∑ j, (y j a - u j * s) ^ 2 = ∑ j, y j a ^ 2 - s ^ 2 := by
    calc ∑ j, (y j a - u j * s) ^ 2
        = ∑ j, (y j a ^ 2 - 2 * s * (u j * y j a) + s ^ 2 * u j ^ 2) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, y j a ^ 2 - 2 * s * s + s ^ 2 * 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hu, ← hs]
      _ = _ := by ring
  have h2 : ∑ j, y j a ^ 2 = ∑ i, kSampleRot b y i a ^ 2 := by
    simp only [kSampleRot_apply]
    have := sum_sq_orthonormalBasis_euclidean b (WithLp.toLp 2 fun j => y j a)
    simpa using this.symm
  have h3 : kSampleRot b y 0 a = s := by
    rw [kSampleRot_apply]
    simp [hb, hs]
  rw [h1, h2, Fin.sum_univ_succ, h3]
  ring

/-- Dropping the first coordinate of an i.i.d. vector. -/
theorem pi_map_fin_succ_eq_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (k : ℕ) :
    (Measure.pi fun _ : Fin (k + 1) => μ).map (fun z (i : Fin k) => z i.succ) =
      Measure.pi fun _ : Fin k => μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).map_eq
  have e : (fun z (i : Fin k) => z i.succ) =
      Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0) := by
    funext z i
    simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
  rw [e, ← Measure.map_map measurable_snd (MeasurableEquiv.measurable _), h,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- **The rotation step of Problem 3.8.2**: for every unit vector `u ∈ ℝ^{k+1}` and i.i.d.
`Y₀, …, Y_k ∼ N(0, S)`, `∑ⱼ (Yⱼ − uⱼ (u·Y))²` has the law of `∑_{j<k} Zⱼ²` for i.i.d.
`Zⱼ ∼ N(0, S)` (squares coordinatewise). In particular the law does not depend on `u`. -/
theorem map_kSampleQuad_pi_multivariateGaussian {k : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {u : Fin (k + 1) → ℝ} (hu : ∑ j, u j ^ 2 = 1) :
    (Measure.pi fun _ : Fin (k + 1) => multivariateGaussian 0 S).map (kSampleQuad u) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map kSampleSqSum := by
  have hv : Orthonormal ℝ (({0} : Set (Fin (k + 1))).domRestrict
      fun _ : Fin (k + 1) => (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (k + 1)))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp only [Set.domRestrict_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    simpa [← sq] using hu
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (by simp) (s := {0})
  have hb0 : ∀ j, b 0 j = u j := fun j => by rw [hb 0 rfl]
  have e : kSampleQuad (d := d) u =
      kSampleSqSum ∘ (fun z (i : Fin k) => z i.succ) ∘ kSampleRot b := by
    funext y
    exact kSampleQuad_eq_kSampleSqSum hu b hb0 y
  have htail : Measurable fun (z : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin k) =>
      z i.succ := by fun_prop
  rw [e, ← Measure.map_map continuous_kSampleSqSum.measurable
      (htail.comp (continuous_kSampleRot b).measurable),
    ← Measure.map_map htail (continuous_kSampleRot b).measurable,
    map_kSampleRot_pi_multivariateGaussian b hS, pi_map_fin_succ_eq_pi]

section Joint

variable {ι : Type*} {l : Filter ι} {κ : Type*} [Fintype κ] {Ω₀ : Type*} [MeasurableSpace Ω₀]
  {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {U : Type*} [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]

/-- **Joint convergence of independent finite-dimensional components with a deterministic
parameter**: if `Yⱼα ⇝ Lⱼ` under `μ₀ j` for each `j` in a finite set, `uα → u₀`, and `Φ` is
continuous, then on the product space `Φ(uα, (Yⱼα(ωⱼ))ⱼ) ⇝ (⊗ⱼ Lⱼ) ∘ Φ(u₀, ·)⁻¹`. -/
theorem weakConv_pi_map_of_tendsto (μ₀ : κ → Measure Ω₀) [∀ j, IsProbabilityMeasure (μ₀ j)]
    {Y : κ → ι → Ω₀ → E} (hYm : ∀ j i, Measurable (Y j i)) {L : κ → Measure E}
    [∀ j, IsProbabilityMeasure (L j)] (hY : ∀ j, WeakConv (fun _ : ι => μ₀ j) (Y j) l (L j))
    {u : ι → U} {u₀ : U} (hu : Tendsto u l (𝓝 u₀)) {Φ : U × (κ → E) → F}
    (hΦ : Continuous Φ) :
    WeakConv (fun _ : ι => Measure.pi μ₀) (fun i ω => Φ (u i, fun j => Y j i (ω j))) l
      ((Measure.pi L).map fun y => Φ (u₀, y)) := by
  intro h
  let p : κ → ι → ProbabilityMeasure E := fun j i => ⟨(μ₀ j).map (Y j i), inferInstance⟩
  let p₀ : κ → ProbabilityMeasure E := fun j => ⟨L j, inferInstance⟩
  have hp : ∀ j, Tendsto (p j) l (𝓝 (p₀ j)) := fun j =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => by
      simpa only [ProbabilityMeasure.coe_mk, p, p₀, outerExp_comp_eq_integral_map (hYm j _)]
        using hY j f
  have hpi : Tendsto (fun i => ProbabilityMeasure.pi fun j => p j i) l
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
  have hYv : ∀ i, Measurable fun (ω : κ → Ω₀) (j : κ) => Y j i (ω j) := fun i =>
    measurable_pi_iff.2 fun j => (hYm j i).comp (measurable_pi_apply j)
  have hZ : ∀ i, Measurable fun ω : κ → Ω₀ => Φ (u i, fun j => Y j i (ω j)) := fun i =>
    hΦ.measurable.comp (measurable_const.prodMk (hYv i))
  have hseq : ∀ i, outerExp (Measure.pi μ₀) (fun ω => h (Φ (u i, fun j => Y j i (ω j)))) =
      ∫ x, g x ∂((Measure.dirac (u i)).prod (Measure.pi fun j => (μ₀ j).map (Y j i))) := by
    intro i
    rw [outerExp_comp_eq_integral_map (hZ i) h, integral_map (hZ i).aemeasurable
      h.continuous.aestronglyMeasurable, hdirac (u i), ← Measure.pi_map_pi
      (fun j => (hYm j i).aemeasurable), integral_map (hYv i).aemeasurable
      (show Continuous fun y => h (Φ (u i, y)) by fun_prop).aestronglyMeasurable]
  have hm₀ : Measurable fun y : κ → E => Φ (u₀, y) := by fun_prop
  show Tendsto _ l (𝓝 (∫ x, h x ∂((Measure.pi L).map fun y => Φ (u₀, y))))
  rw [integral_map hm₀.aemeasurable h.continuous.aestronglyMeasurable, ← hdirac u₀]
  refine (hlim.congr fun i => ?_)
  rw [hseq]
  rfl

end Joint

section Tight

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-- A finite family of asymptotically tight nets is jointly asymptotically tight. -/
theorem asymptoticallyTight_pi {κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ j, PseudoMetricSpace (E j)] {X : ∀ j, ∀ i, Ω i → E j}
    (h : ∀ j, AsymptoticallyTight μ (X j) l) :
    AsymptoticallyTight μ (fun i ω j => X j i ω) l := by
  classical
  intro ε hε
  set c : ℝ := Fintype.card κ + 1 with hc
  have hc0 : 0 < c := by positivity
  choose K hK hKX using fun j => h j (ε / c) (div_pos hε hc0)
  refine ⟨univ.pi K, isCompact_univ_pi hK, fun δ hδ => ?_⟩
  have hsub : ∀ i, μ i {ω | (fun j => X j i ω) ∉ Metric.thickening δ (univ.pi K)} ≤
      ∑ j, μ i {ω | X j i ω ∉ Metric.thickening δ (K j)} := by
    intro i
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
    by_contra hc'
    simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hc'
    choose z hz hzd using fun j => Metric.mem_thickening_iff.1 (hc' j)
    exact hω (Metric.mem_thickening_iff.2 ⟨z, fun j _ => hz j,
      (dist_pi_lt_iff hδ).2 fun j => hzd j⟩)
  calc limsup (fun i => μ i {ω | (fun j => X j i ω) ∉ Metric.thickening δ (univ.pi K)}) l
      ≤ limsup (fun i => ∑ j, μ i {ω | X j i ω ∉ Metric.thickening δ (K j)}) l :=
        limsup_mono_ennreal hsub
    _ ≤ ∑ j, limsup (fun i => μ i {ω | X j i ω ∉ Metric.thickening δ (K j)}) l :=
        limsup_finset_sum_le_ennreal _ _
    _ ≤ ∑ _j : κ, ENNReal.ofReal (ε / c) := Finset.sum_le_sum fun j _ => hKX j δ hδ
    _ ≤ ENNReal.ofReal ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ hc0]
        nlinarith

/-- A deterministic net with values in a fixed compact set is asymptotically tight. -/
theorem asymptoticallyTight_of_forall_mem_isCompact {E : Type*} [PseudoMetricSpace E]
    {a : ι → E} {K : Set E} (hK : IsCompact K) (ha : ∀ i, a i ∈ K) :
    AsymptoticallyTight μ (fun i _ => a i) l := by
  intro ε hε
  refine ⟨K, hK, fun δ hδ => limsup_le_of_le (h := Eventually.of_forall fun i => ?_)⟩
  rw [show {ω : Ω i | a i ∉ Metric.thickening δ K} = ∅ from
    eq_empty_of_forall_notMem fun _ h => h (Metric.self_subset_thickening hδ K (ha i)),
    measure_empty]
  exact bot_le

end Tight

/-- Asymptotic tightness passes from one coordinate of a product space. -/
theorem AsymptoticallyTight.comp_eval_pi {ι : Type*} {l : Filter ι} {κ : Type*} [Fintype κ]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : κ → Measure Ω₀) [∀ j, IsProbabilityMeasure (μ₀ j)]
    {E : Type*} [PseudoMetricSpace E] {X : ι → Ω₀ → E} (j : κ)
    (h : AsymptoticallyTight (fun _ : ι => μ₀ j) X l) :
    AsymptoticallyTight (fun _ : ι => Measure.pi μ₀) (fun i ω => X i (ω j)) l := by
  classical
  intro ε hε
  obtain ⟨K, hK, hX⟩ := h ε hε
  refine ⟨K, hK, fun δ hδ => le_of_eq_of_le ?_ (hX δ hδ)⟩
  congr 1
  funext i
  have e : {ω : κ → Ω₀ | X i (ω j) ∉ Metric.thickening δ K} =
      univ.pi (Function.update (fun _ => univ) j {x | X i x ∉ Metric.thickening δ K}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hω l
      by_cases hl : l = j
      · subst hl; simpa using hω
      · simp [Function.update_of_ne hl]
    · intro hω
      simpa using hω j
  rw [e, Measure.pi_pi]
  rw [Finset.prod_eq_single j (fun l _ hl => by simp [Function.update_of_ne hl])
    (by simp)]
  simp

section Maps

/-- A function on a finite type as an element of `ℓ^∞`. -/
noncomputable def lInfOfFintype {κ : Type*} [Finite κ] (u : κ → ℝ) : LInf κ :=
  ⟨u, memℓp_infty_iff.2 (Set.finite_range _).bddAbove⟩

@[simp] theorem lInfOfFintype_apply {κ : Type*} [Finite κ] (u : κ → ℝ) (j : κ) :
    lInfOfFintype u j = u j := rfl

/-- `lInfOfFintype` is `1`-Lipschitz. -/
theorem lipschitzWith_lInfOfFintype {κ : Type*} [Fintype κ] :
    LipschitzWith 1 (lInfOfFintype (κ := κ)) :=
  LipschitzWith.of_dist_le_mul fun u v => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun j => ?_
    simpa using norm_le_pi_norm (u - v) j

/-- Stacking finitely many elements of `ℓ^∞(T)` into one element of `ℓ^∞(κ × T)`. -/
noncomputable def lInfStack {κ : Type*} [Fintype κ] {T : Type*} (g : κ → LInf T) :
    LInf (κ × T) :=
  ⟨fun p => g p.1 p.2, memℓp_infty_iff.2 ⟨∑ j, ‖g j‖, by
    rintro _ ⟨p, rfl⟩
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (g p.1) p.2).trans
      (Finset.single_le_sum (fun j _ => norm_nonneg (g j)) (Finset.mem_univ p.1))⟩⟩

@[simp] theorem lInfStack_apply {κ : Type*} [Fintype κ] {T : Type*} (g : κ → LInf T)
    (p : κ × T) : lInfStack g p = g p.1 p.2 := rfl

/-- `lInfStack` is `1`-Lipschitz. -/
theorem lipschitzWith_lInfStack {κ : Type*} [Fintype κ] {T : Type*} :
    LipschitzWith 1 (lInfStack (κ := κ) (T := T)) :=
  LipschitzWith.of_dist_le_mul fun g h => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun p => ?_
    calc ‖(lInfStack g - lInfStack h) p‖ = ‖(g - h) p.1 p.2‖ := rfl
      _ ≤ ‖(g - h) p.1‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
      _ ≤ ‖g - h‖ := norm_le_pi_norm (g - h) p.1

end Maps

section KSample

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)}

/-- The weights `uⱼ = √(nⱼ/N)`, `N = ∑ₗ nₗ`; `∑ⱼ uⱼ² = 1` when `N > 0`. -/
noncomputable def kSampleWeight {k : ℕ} (n : Fin k → ℕ) (j : Fin k) : ℝ :=
  Real.sqrt (n j / ∑ l, (n l : ℝ))

/-- The weights lie in `[0, 1]`. -/
theorem kSampleWeight_mem_Icc {k : ℕ} (n : Fin k → ℕ) (j : Fin k) :
    kSampleWeight n j ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (div_le_one_of_le₀ (by
    exact_mod_cast Finset.single_le_sum (fun l _ => Nat.zero_le (n l)) (Finset.mem_univ j))
    (by positivity))⟩

/-- `∑ⱼ nⱼ/N = 1` for `N > 0`. -/
theorem sum_sq_kSampleWeight {k : ℕ} {n : Fin k → ℕ} (hN : 0 < ∑ l, (n l : ℝ)) :
    ∑ j, kSampleWeight n j ^ 2 = 1 := by
  simp only [kSampleWeight, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hN.le)]
  rw [← Finset.sum_div, div_self hN.ne']

/-- The empirical processes `𝔾ⱼ = √nⱼ (ℙ_{j,nⱼ} − Pⱼ)` of the `k` samples on `(𝒳^∞)^k`,
the `j`th sample being the first `nⱼ` coordinates of `ωⱼ`. -/
noncomputable def kSampleEmpProc {k : ℕ} {P : Fin k → Measure 𝒳}
    (hB : ∀ j, IsPointwiseCenteredBounded (P j) 𝓕) (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳)
    (j : Fin k) : LInf 𝓕 :=
  empProcLInfOf (P j) (hB j) (fun t : Fin (n j) => canonSample t (ω j))

/-- The map `(u, g) ↦ ∑ⱼ (gⱼ − uⱼ ∑ₗ uₗ gₗ)²` on `ℝ^k × ℓ^∞(T)^k` (pointwise products). -/
noncomputable def kSampleChiSqMap {k : ℕ} {T : Type*} (u : Fin k → ℝ) (g : Fin k → LInf T) :
    LInf T :=
  ∑ j, (g j - u j • ∑ l, u l • g l) * (g j - u j • ∑ l, u l • g l)

/-- `kSampleChiSqMap` is jointly continuous. -/
theorem continuous_kSampleChiSqMap {k : ℕ} {T : Type*} :
    Continuous fun p : (Fin k → ℝ) × (Fin k → LInf T) => kSampleChiSqMap p.1 p.2 := by
  unfold kSampleChiSqMap
  fun_prop

/-- The marginals of `kSampleChiSqMap` are given by `kSampleQuad`. -/
theorem coordVec_kSampleChiSqMap {k : ℕ} {T : Type*} (u : Fin k → ℝ) (g : Fin k → LInf T)
    {d : ℕ} (c : Fin d → T) :
    coordVec c (kSampleChiSqMap u g) = kSampleQuad u (fun j => coordVec c (g j)) := by
  simp only [coordVec, kSampleChiSqMap, kSampleQuad, sq]
  congr 1
  funext a
  simp only [FunLike.coe_mul, FunLike.coe_sum, FunLike.coe_sub, FunLike.coe_smul]
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- **The `k`-sample process** of Problem 3.8.2 (p. 512) under a common law `P`:
`K = ∑ⱼ (𝔾ⱼ − uⱼ ∑ₗ uₗ 𝔾ₗ)²` with `uⱼ = √(nⱼ/N)`, which equals
`∑ⱼ nⱼ (ℙ_{j,nⱼ} − ℍ_N)²` (`kSampleProc_apply`). -/
noncomputable def kSampleProc {k : ℕ} {P : Measure 𝒳} (hB : IsPointwiseCenteredBounded P 𝓕)
    (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) : LInf 𝓕 :=
  kSampleChiSqMap (kSampleWeight n) (kSampleEmpProc (fun _ => hB) n ω)

/-- `𝔾ⱼ f = √nⱼ (ℙ_{j,nⱼ} f − Pⱼ f)`. -/
theorem kSampleEmpProc_apply_eq {k : ℕ} {P : Fin k → Measure 𝒳}
    (hB : ∀ j, IsPointwiseCenteredBounded (P j) 𝓕) (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳)
    (j : Fin k) (f : 𝓕) :
    kSampleEmpProc hB n ω j f = Real.sqrt (n j) *
      ((n j : ℝ)⁻¹ * ∑ t : Fin (n j), (f : 𝒳 → ℝ) (ω j t) - ∫ z, (f : 𝒳 → ℝ) z ∂P j) := by
  have h := sqrt_mul_inv_sqrt_sum_sub_eq (1 : ℝ) (fun t : Fin (n j) => (f : 𝒳 → ℝ) (ω j t))
    (∫ z, (f : 𝒳 → ℝ) z ∂P j)
  simp only [Real.sqrt_one, one_mul, mul_one] at h
  simpa only [kSampleEmpProc, empProcLInfOf_apply, empProc, canonSample] using h

/-- `n (n⁻¹ ∑ᵢ aᵢ) = ∑ᵢ aᵢ` for a sum over `Fin n`, also for `n = 0`. -/
theorem natCast_mul_inv_mul_sum_fin {m : ℕ} (a : Fin m → ℝ) :
    (m : ℝ) * ((m : ℝ)⁻¹ * ∑ t, a t) = ∑ t, a t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (m : ℝ) ≠ 0 := by positivity
    field_simp

/-- **The `k`-sample statistic in the book's form** (Problem 3.8.2, p. 512):
`K(f) = ∑ⱼ nⱼ (ℙ_{j,nⱼ} f − ℍ_N f)²` with `ℍ_N` the pooled empirical measure. -/
theorem kSampleProc_apply {k : ℕ} {P : Measure 𝒳} (hB : IsPointwiseCenteredBounded P 𝓕)
    (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) (f : 𝓕) :
    kSampleProc hB n ω f = ∑ j, (n j : ℝ) *
      ((n j : ℝ)⁻¹ * ∑ t : Fin (n j), (f : 𝒳 → ℝ) (ω j t) -
        (∑ l, (n l : ℝ))⁻¹ * ∑ l, ∑ t : Fin (n l), (f : 𝒳 → ℝ) (ω l t)) ^ 2 := by
  set c := ∫ z, (f : 𝒳 → ℝ) z ∂P with hc
  set N := ∑ l, (n l : ℝ) with hN
  set S : Fin k → ℝ := fun j => ∑ t : Fin (n j), (f : 𝒳 → ℝ) (ω j t) with hS
  have hG := kSampleEmpProc_apply_eq (fun _ : Fin k => hB) n ω
  simp only [kSampleProc, kSampleChiSqMap, FunLike.coe_sum, FunLike.coe_mul, FunLike.coe_sub,
    FunLike.coe_smul, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hG, ← hc]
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

/-- **Problem 3.8.2** (p. 512), general form. Let `𝓕` be a nonempty class of measurable
functions with pointwise finiteness under `P`, such that `𝔾ₙ` converges weakly in `ℓ^∞(𝓕)` to a
tight law `νP` whose marginals are centered Gaussian, `N(0, S c)`. Let `k + 1` independent samples
from `P` have sizes `nⱼ → ∞` along any filter, with no condition on the ratios `nⱼ/N`. Then
`K = ∑ⱼ nⱼ (ℙ_{j,nⱼ} − ℍ_N)²` converges weakly in `ℓ^∞(𝓕)` to a tight law `ν` whose marginal at
`(f₁, …, f_d)` is the law of `∑_{j<k} Zⱼ²` (squares coordinatewise) for i.i.d.
`Zⱼ ∼ N(0, S c)`: the marginals of `∑_{j=1}^{k} 𝔾ⱼ²` for i.i.d. copies `𝔾ⱼ` of the limit. Hence
`‖K‖_𝓕 ⇝ ‖·‖ ∘ ν`. -/
theorem weakConv_kSampleProc [Nonempty 𝓕] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCenteredBounded P 𝓕)
    {νP : Measure (LInf 𝓕)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    (hwP : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop νP)
    {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hmP : ∀ d (c : Fin d → 𝓕), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSampleProc hB (n i) ω) l ν ∧
      (∀ d (c : Fin d → 𝓕), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => ‖kSampleProc hB (n i) ω‖) l (ν.map (‖·‖)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ι → Measure (Fin (k + 1) → ℕ → 𝒳),
      μ = fun _ => Measure.pi fun _ : Fin (k + 1) => canonLaw P := ⟨_, rfl⟩
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by rw [hμ]; infer_instance
  obtain ⟨G, hG⟩ : ∃ G : Fin (k + 1) → ι → (ℕ → 𝒳) → LInf 𝓕,
      G = fun j i x => empProcLInfOf P hB (fun t : Fin (n i j) => canonSample t x) := ⟨_, rfl⟩
  obtain ⟨hAT, hmarg⟩ := asymptoticallyTight_and_marginals_of_weakConv htP hwP
  have hGpi : ∀ j, AsymptoticallyTight μ (fun i ω => G j i (ω j)) l := fun j => by
    rw [hμ, hG]
    beta_reduce
    exact AsymptoticallyTight.comp_eval_pi (fun _ : Fin (k + 1) => canonLaw P) j
      (X := fun i x => empProcLInfOf P hB (fun t : Fin (n i j) => canonSample t x))
      (hAT.comp_tendsto (hn j))
  have hw : AsymptoticallyTight μ (fun i _ => kSampleWeight (n i)) l :=
    asymptoticallyTight_of_forall_mem_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
      fun i j _ => kSampleWeight_mem_Icc (n i) j
  have hvec : AsymptoticallyTight μ (fun i ω (j : Fin (k + 1)) => G j i (ω j)) l :=
    asymptoticallyTight_pi (X := fun j i (ω : Fin (k + 1) → ℕ → 𝒳) => G j i (ω j)) hGpi
  have hpair := asymptoticallyTight_prod_iff.1 ⟨hw, hvec⟩
  have h3 := hpair.comp_continuous (g := fun p => kSampleChiSqMap p.1 p.2)
    continuous_kSampleChiSqMap
  have htight : AsymptoticallyTight μ (fun i ω => kSampleProc hB (n i) ω) l := by
    convert h3 using 3 with i ω
    rw [hG]
    rfl
  have hmargK : ∀ d (c : Fin d → 𝓕), WeakConv μ
      (fun i ω => coordVec c (kSampleProc hB (n i) ω)) l
      ((Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum) := by
    intro d c f
    rw [tendsto_iff_ultrafilter]
    intro U hU
    have hK : IsCompact (univ.pi fun _ : Fin (k + 1) => Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hle : ↑(U.map fun i => kSampleWeight (n i)) ≤
        𝓟 (univ.pi fun _ : Fin (k + 1) => Icc (0 : ℝ) 1) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (univ_mem' fun i => fun j _ => kSampleWeight_mem_Icc (n i) j)
    obtain ⟨u₀, -, hu₀⟩ := hK.ultrafilter_le_nhds _ hle
    rw [Ultrafilter.coe_map] at hu₀
    have hsum : ∑ j, u₀ j ^ 2 = 1 := by
      have h1 : Tendsto (fun i => ∑ j, kSampleWeight (n i) j ^ 2) U
          (𝓝 (∑ j, u₀ j ^ 2)) :=
        ((continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).tendsto u₀).comp hu₀
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [((hn 0).mono_left hU).eventually_gt_atTop 0] with i hi
      refine (sum_sq_kSampleWeight ?_).symm
      exact lt_of_lt_of_le (by exact_mod_cast hi)
        (Finset.single_le_sum (fun l _ => Nat.cast_nonneg (n i l)) (Finset.mem_univ 0))
    have hY : ∀ j, WeakConv (fun _ : ι => canonLaw P) (fun i x => coordVec c (G j i x))
        (U : Filter ι) (multivariateGaussian 0 (S d c)) := fun j g => by
      have := (hmarg d c g).comp ((hn j).mono_left hU)
      rw [hmP d c] at this
      rw [hG]
      exact this
    have hYm : ∀ j i, Measurable fun x => coordVec c (G j i x) := fun j i => by
      rw [hG]
      exact measurable_coordVec_empProcLInfOf hFm hB c (n i j)
    have hcore := weakConv_pi_map_of_tendsto (fun _ : Fin (k + 1) => canonLaw P) hYm hY hu₀
      (Φ := fun p => kSampleQuad p.1 p.2) continuous_kSampleQuad
    rw [map_kSampleQuad_pi_multivariateGaussian (hS d c) hsum] at hcore
    rw [hμ]
    refine (hcore f).congr fun i => ?_
    simp only [kSampleProc, coordVec_kSampleChiSqMap, hG]
    rfl
  obtain ⟨ν, hν, htν, hwν, hint⟩ := exists_weakConv_of_asymptoticallyTight
    (Lm := fun d c => (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map
      kSampleSqSum) htight hmargK
  rw [hμ] at hwν
  exact ⟨ν, hν, htν, hwν, fun d c => map_coordVec_eq (hint d c), hwν.map continuous_norm⟩

/-- **Problem 3.8.2 under the `L₂` Donsker predicate**: for a `P`-Donsker class (`IsDonskerL2`)
with an integrable envelope, the limit marginals are those of `∑_{j<k} Zⱼ²` for i.i.d.
`Zⱼ ∼ N(0, (cov_P(f_a, f_b))_{a,b})`, i.e. of `∑_{j=1}^{k} 𝔾ⱼ²` for i.i.d. `P`-Brownian
bridges. -/
theorem IsDonskerL2.weakConv_kSampleProc [Nonempty 𝓕] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsDonskerL2 P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hGb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSampleProc hB (n i) ω) l ν ∧
      (∀ d (c : Fin d → 𝓕), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin k => multivariateGaussian 0
          (empiricalCovMatrix (canonLaw P) canonSample fun a => (c a : 𝒳 → ℝ))).map
          kSampleSqSum) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => ‖kSampleProc hB (n i) ω‖) l (ν.map (‖·‖)) := by
  obtain ⟨νP, hνP, htP, hwP, hmP⟩ := hP.exists_weakConv hFm hGi hGb
  exact EmpiricalProcess.weakConv_kSampleProc hFm hB htP (by exact hwP)
    (S := fun d c => empiricalCovMatrix (canonLaw P) canonSample fun a => (c a : 𝒳 → ℝ))
    (fun d c => posSemidef_empiricalCovMatrix_canon hP.1 c)
    (fun d c => map_coordVec_eq (hmP d c)) hn

end KSample

section KSamplePairs

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)}

/-- The array `(i, j, t) ↦ uⱼ gᵢ(t) − uᵢ gⱼ(t)` in `ℓ^∞(Fin k × Fin k × T)`. -/
noncomputable def kSamplePairMap {k : ℕ} {T : Type*} (u : Fin k → ℝ) (g : Fin k → LInf T) :
    LInf (Fin k × Fin k × T) :=
  lInfPrecomp (fun p => p.2.1) (lInfOfFintype u) *
      lInfPrecomp (fun p => (p.1, p.2.2)) (lInfStack g) -
    lInfPrecomp (fun p => p.1) (lInfOfFintype u) *
      lInfPrecomp (fun p => (p.2.1, p.2.2)) (lInfStack g)

/-- Evaluation of `kSamplePairMap`. -/
theorem kSamplePairMap_apply {k : ℕ} {T : Type*} (u : Fin k → ℝ) (g : Fin k → LInf T)
    (p : Fin k × Fin k × T) :
    kSamplePairMap u g p = u p.2.1 * g p.1 p.2.2 - u p.1 * g p.2.1 p.2.2 := by
  simp only [kSamplePairMap, FunLike.coe_sub, FunLike.coe_mul, Pi.sub_apply, Pi.mul_apply,
    lInfPrecomp_apply, lInfOfFintype_apply, lInfStack_apply]

/-- The diagonal of the array vanishes, so its norm is the supremum over `i ≠ j`. -/
theorem kSamplePairMap_apply_self {k : ℕ} {T : Type*} (u : Fin k → ℝ) (g : Fin k → LInf T)
    (j : Fin k) (t : T) : kSamplePairMap u g (j, j, t) = 0 := by
  rw [kSamplePairMap_apply, sub_self]

/-- `kSamplePairMap` is jointly continuous. -/
theorem continuous_kSamplePairMap {k : ℕ} {T : Type*} :
    Continuous fun p : (Fin k → ℝ) × (Fin k → LInf T) => kSamplePairMap p.1 p.2 := by
  have hu := lipschitzWith_lInfOfFintype (κ := Fin k).continuous.comp
    (continuous_fst (X := Fin k → ℝ) (Y := Fin k → LInf T))
  have hg := lipschitzWith_lInfStack (κ := Fin k) (T := T).continuous.comp
    (continuous_snd (X := Fin k → ℝ) (Y := Fin k → LInf T))
  exact (((continuous_lInfPrecomp _).comp hu).mul ((continuous_lInfPrecomp _).comp hg)).sub
    (((continuous_lInfPrecomp _).comp hu).mul ((continuous_lInfPrecomp _).comp hg))

/-- The finite-dimensional form of `kSamplePairMap`:
`a ↦ u_{J a} y_{I a}(a) − u_{I a} y_{J a}(a)`. -/
noncomputable def kSamplePairVec {k d : ℕ} (u : Fin k → ℝ) (I J : Fin d → Fin k)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a => u (J a) * y (I a) a - u (I a) * y (J a) a

/-- `kSamplePairVec` is jointly continuous in the weights and the vectors. -/
theorem continuous_kSamplePairVec {k d : ℕ} (I J : Fin d → Fin k) :
    Continuous fun p : (Fin k → ℝ) × (Fin k → EuclideanSpace ℝ (Fin d)) =>
      kSamplePairVec p.1 I J p.2 := by
  unfold kSamplePairVec
  fun_prop

/-- The marginals of `kSamplePairMap` are given by `kSamplePairVec`. -/
theorem coordVec_kSamplePairMap {k d : ℕ} {T : Type*} (u : Fin k → ℝ) (g : Fin k → LInf T)
    (c : Fin d → Fin k × Fin k × T) :
    coordVec c (kSamplePairMap u g) = kSamplePairVec u (fun a => (c a).1) (fun a => (c a).2.1)
      (fun j => coordVec (fun a => (c a).2.2) (g j)) := by
  simp only [coordVec, kSamplePairVec, kSamplePairMap_apply]

/-- **The pairwise array of Problem 3.8.3** (p. 512):
`(i, j, f) ↦ √(nᵢnⱼ/N) (ℙ_{i,nᵢ} f − ℙ_{j,nⱼ} f)` (`kSamplePairProc_apply`), under a common law
`P`. -/
noncomputable def kSamplePairProc {k : ℕ} {P : Measure 𝒳} (hB : IsPointwiseCenteredBounded P 𝓕)
    (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) : LInf (Fin k × Fin k × 𝓕) :=
  kSamplePairMap (kSampleWeight n) (kSampleEmpProc (fun _ => hB) n ω)

/-- The pairwise array in the book's form. -/
theorem kSamplePairProc_apply {k : ℕ} {P : Measure 𝒳} (hB : IsPointwiseCenteredBounded P 𝓕)
    (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) (i j : Fin k) (f : 𝓕) :
    kSamplePairProc hB n ω (i, j, f) = Real.sqrt (n i * n j / ∑ l, (n l : ℝ)) *
      ((n i : ℝ)⁻¹ * ∑ t : Fin (n i), (f : 𝒳 → ℝ) (ω i t) -
        (n j : ℝ)⁻¹ * ∑ t : Fin (n j), (f : 𝒳 → ℝ) (ω j t)) := by
  rw [kSamplePairProc, kSamplePairMap_apply, kSampleEmpProc_apply_eq,
    kSampleEmpProc_apply_eq]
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
  simp only at h1 h2 ⊢
  rw [← mul_assoc, h1, ← mul_assoc, h2]
  ring

/-- The statistic `∑_{i≠j} ‖z(i, j, ·)‖` (ordered pairs, as in Problem 3.8.3); applied to
`kSamplePairProc` it is `∑_{i≠j} √(nᵢnⱼ/N) ‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`. -/
noncomputable def kSamplePairSumNorm {k : ℕ} {T : Type*} (z : LInf (Fin k × Fin k × T)) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, ‖lInfPrecomp (fun t => (p.1, p.2, t)) z‖

/-- `kSamplePairSumNorm` is continuous. -/
theorem continuous_kSamplePairSumNorm {k : ℕ} {T : Type*} :
    Continuous (kSamplePairSumNorm (k := k) (T := T)) :=
  continuous_finsetSum _ fun _ _ => continuous_norm.comp (continuous_lInfPrecomp _)

private theorem weakConv_kSamplePairProc_coords {k : ℕ} [NeZero k] [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P]
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCenteredBounded P 𝓕)
    {νP : Measure (LInf 𝓕)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    (hwP : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop νP)
    {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ}
    (hmP : ∀ d (c : Fin d → 𝓕), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → Fin k → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin k → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j))) :
    ∀ d (c : Fin d → Fin k × Fin k × 𝓕), WeakConv
      (fun _ : ι => Measure.pi fun _ : Fin k => canonLaw P)
      (fun i ω => coordVec c (kSamplePairProc hB (n i) ω)) l
      ((Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
          (kSamplePairVec (fun j => Real.sqrt (r j)) (fun a => (c a).1)
            (fun a => (c a).2.1))) := by
  obtain ⟨G, hG⟩ : ∃ G : Fin k → ι → (ℕ → 𝒳) → LInf 𝓕,
      G = fun j i x => empProcLInfOf P hB (fun t : Fin (n i j) => canonSample t x) := ⟨_, rfl⟩
  obtain ⟨-, hmarg⟩ := asymptoticallyTight_and_marginals_of_weakConv htP hwP
  have hu : Tendsto (fun i => kSampleWeight (n i)) l (𝓝 fun j => Real.sqrt (r j)) :=
    tendsto_pi_nhds.2 fun j => (Real.continuous_sqrt.tendsto _).comp (hr j)
  intro d c
  have hY : ∀ j, WeakConv (fun _ : ι => canonLaw P)
      (fun i x => coordVec (fun a => (c a).2.2) (G j i x)) l
      (multivariateGaussian 0 (S d fun a => (c a).2.2)) := fun j g => by
    have := (hmarg d (fun a => (c a).2.2) g).comp (hn j)
    rw [hmP d] at this
    rw [hG]
    exact this
  have hYm : ∀ j i, Measurable fun x => coordVec (fun a => (c a).2.2) (G j i x) :=
    fun j i => by
      rw [hG]
      exact measurable_coordVec_empProcLInfOf hFm hB _ (n i j)
  have hcore := weakConv_pi_map_of_tendsto (fun _ : Fin k => canonLaw P) hYm hY hu
    (Φ := fun p => kSamplePairVec p.1 (fun a => (c a).1) (fun a => (c a).2.1) p.2)
    (continuous_kSamplePairVec _ _)
  intro f
  refine (hcore f).congr fun i => ?_
  simp only [kSamplePairProc, coordVec_kSamplePairMap, hG]
  rfl

private theorem tight_kSamplePairProc {k : ℕ} [NeZero k] [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P]
    (hB : IsPointwiseCenteredBounded P 𝓕)
    {νP : Measure (LInf 𝓕)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    (hwP : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop νP)
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → Fin k → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) :
    AsymptoticallyTight (fun _ : ι => Measure.pi fun _ : Fin k => canonLaw P)
      (fun i ω => kSamplePairProc hB (n i) ω) l := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ι → Measure (Fin k → ℕ → 𝒳),
      μ = fun _ => Measure.pi fun _ : Fin k => canonLaw P := ⟨_, rfl⟩
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by rw [hμ]; infer_instance
  obtain ⟨G, hG⟩ : ∃ G : Fin k → ι → (ℕ → 𝒳) → LInf 𝓕,
      G = fun j i x => empProcLInfOf P hB (fun t : Fin (n i j) => canonSample t x) := ⟨_, rfl⟩
  obtain ⟨hAT, -⟩ := asymptoticallyTight_and_marginals_of_weakConv htP hwP
  have hGpi : ∀ j, AsymptoticallyTight μ (fun i ω => G j i (ω j)) l := fun j => by
    rw [hμ, hG]
    beta_reduce
    exact AsymptoticallyTight.comp_eval_pi (fun _ : Fin k => canonLaw P) j
      (X := fun i x => empProcLInfOf P hB (fun t : Fin (n i j) => canonSample t x))
      (hAT.comp_tendsto (hn j))
  have hw : AsymptoticallyTight μ (fun i _ => kSampleWeight (n i)) l :=
    asymptoticallyTight_of_forall_mem_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
      fun i j _ => kSampleWeight_mem_Icc (n i) j
  have hvec : AsymptoticallyTight μ (fun i ω (j : Fin k) => G j i (ω j)) l :=
    asymptoticallyTight_pi (X := fun j i (ω : Fin k → ℕ → 𝒳) => G j i (ω j)) hGpi
  have hpair := asymptoticallyTight_prod_iff.1 ⟨hw, hvec⟩
  have h3 := hpair.comp_continuous (g := fun p => kSamplePairMap p.1 p.2)
    continuous_kSamplePairMap
  have htight : AsymptoticallyTight μ (fun i ω => kSamplePairProc hB (n i) ω) l := by
    convert h3 using 3 with i ω
    rw [hG]
    rfl
  rwa [hμ] at htight

/-- **Problem 3.8.3** (p. 512), general form: hypotheses on `𝓕` as in `weakConv_kSampleProc`;
`k ≥ 1` samples from `P` with `nⱼ → ∞` and `nⱼ/N → rⱼ` (some `rⱼ` may vanish). The array
`√(nᵢnⱼ/N)(ℙ_{i,nᵢ} − ℙ_{j,nⱼ})` converges weakly in `ℓ^∞(Fin k × Fin k × 𝓕)` to a tight law `ν`
whose marginal at `(iₐ, jₐ, fₐ)_{a ≤ d}` is the law of `(√r_{jₐ} Z_{iₐ}(a) − √r_{iₐ} Z_{jₐ}(a))ₐ`
for i.i.d. `Zᵢ ∼ N(0, S (f₁, …, f_d))`; and the statistics
`∑_{i≠j} √(nᵢnⱼ/N) ‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕` and `sup_{i≠j} √(nᵢnⱼ/N) ‖ℙ_{i,nᵢ} − ℙ_{j,nⱼ}‖_𝓕`
(the norm of the array) converge weakly to the images of `ν`. The problem only says to consider
tests based on the two statistics and states no limit; this null limit is the formalization's
reading of it, and the ratio condition `nⱼ/N → rⱼ` is an added hypothesis. -/
theorem weakConv_kSamplePairProc {k : ℕ} [NeZero k] [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P]
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hB : IsPointwiseCenteredBounded P 𝓕)
    {νP : Measure (LInf 𝓕)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    (hwP : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop νP)
    {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ}
    (hmP : ∀ d (c : Fin d → 𝓕), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → Fin k → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin k → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j))) :
    ∃ ν : Measure (LInf (Fin k × Fin k × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin k × Fin k × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin k => canonLaw P)
        (fun i ω => kSamplePairProc hB (n i) ω) l ν ∧
      (∀ d (c : Fin d → Fin k × Fin k × 𝓕), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
          (kSamplePairVec (fun j => Real.sqrt (r j)) (fun a => (c a).1) (fun a => (c a).2.1))) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin k => canonLaw P)
        (fun i ω => kSamplePairSumNorm (kSamplePairProc hB (n i) ω)) l
        (ν.map kSamplePairSumNorm) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin k => canonLaw P)
        (fun i ω => ‖kSamplePairProc hB (n i) ω‖) l (ν.map (‖·‖)) := by
  have htight := tight_kSamplePairProc hB htP hwP hn
  have hcoords := weakConv_kSamplePairProc_coords hFm hB htP hwP hmP hn hr
  obtain ⟨ν, hν, htν, hwν, hint⟩ := exists_weakConv_of_asymptoticallyTight
    (T := Fin k × Fin k × 𝓕) _ htight hcoords
  exact ⟨ν, hν, htν, hwν, fun d c => map_coordVec_eq (hint d c),
    hwν.map continuous_kSamplePairSumNorm, hwν.map continuous_norm⟩

/-- **Problem 3.8.3 under the `L₂` Donsker predicate**, with Brownian-bridge covariances. -/
theorem IsDonskerL2.weakConv_kSamplePairProc {k : ℕ} [NeZero k] [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : IsDonskerL2 P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hGb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hB : IsPointwiseCenteredBounded P 𝓕) {ι : Type*} {l : Filter ι} [l.NeBot]
    {n : ι → Fin k → ℕ} (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin k → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ m, (n i m : ℝ)) l (𝓝 (r j))) :
    ∃ ν : Measure (LInf (Fin k × Fin k × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin k × Fin k × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin k => canonLaw P)
        (fun i ω => kSamplePairProc hB (n i) ω) l ν ∧
      (∀ d (c : Fin d → Fin k × Fin k × 𝓕), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin k => multivariateGaussian 0
          (empiricalCovMatrix (canonLaw P) canonSample fun a => ((c a).2.2 : 𝒳 → ℝ))).map
          (kSamplePairVec (fun j => Real.sqrt (r j)) (fun a => (c a).1) (fun a => (c a).2.1))) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin k => canonLaw P)
        (fun i ω => kSamplePairSumNorm (kSamplePairProc hB (n i) ω)) l
        (ν.map kSamplePairSumNorm) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin k => canonLaw P)
        (fun i ω => ‖kSamplePairProc hB (n i) ω‖) l (ν.map (‖·‖)) := by
  obtain ⟨νP, hνP, htP, hwP, hmP⟩ := hP.exists_weakConv hFm hGi hGb
  exact EmpiricalProcess.weakConv_kSamplePairProc hFm hB htP (by exact hwP)
    (S := fun d c => empiricalCovMatrix (canonLaw P) canonSample fun a => (c a : 𝒳 → ℝ))
    (fun d c => map_coordVec_eq (hmP d c)) hn hr

end KSamplePairs

section KSampleExample

/-- **Non-vacuity of Problem 3.8.2**: three samples from any law `P` on `ℝ`, the class of
monotone functions `ℝ → [0, 1]` (containing the indicators of `(−∞, t]`), sizes `i + 1`,
`2i + 1` and `i + 1` or `(i + 1)²` as `i` is even or odd (the ratios `nⱼ/N` do not converge). -/
theorem weakConv_kSampleProc_monotoneUnitClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf monotoneUnitClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K : Set (LInf monotoneUnitClass), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSampleProc (isPointwiseCenteredBounded_monotoneUnitClass P)
          ![i + 1, 2 * i + 1, if Even i then i + 1 else (i + 1) ^ 2] ω) atTop ν ∧
      (∀ d (c : Fin d → monotoneUnitClass), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin 2 => multivariateGaussian 0
          (empiricalCovMatrix (canonLaw P) canonSample fun a => (c a : ℝ → ℝ))).map
          kSampleSqSum) ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => ‖kSampleProc (isPointwiseCenteredBounded_monotoneUnitClass P)
          ![i + 1, 2 * i + 1, if Even i then i + 1 else (i + 1) ^ 2] ω‖) atTop
        (ν.map (‖·‖)) := by
  have hmeas : ∀ f ∈ monotoneUnitClass, Measurable f := fun _ hf =>
    measurable_of_mem_monotoneUnitClass hf
  refine IsDonskerL2.weakConv_kSampleProc (k := 2)
    (isDonskerL2_of_l2Bracketing hmeas l2BracketingIntegral_monotoneUnitClass_ne_top) hmeas
    (G := fun _ => 1) (integrable_const 1)
    (fun f hf z => abs_le.2 ⟨by linarith [(hf.2 z).1], (hf.2 z).2⟩) _ fun j => ?_
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_add_atTop_nat 1)
  fin_cases j
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    omega
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    split_ifs
    · exact le_rfl
    · exact Nat.le_self_pow two_ne_zero _

/-- **Non-vacuity of Problem 3.8.3**: three samples from any law `P` on `ℝ`, the monotone class,
sizes `nⱼ = (j + 1)(i + 1)`, so `nⱼ/N = (j + 1)/6`. -/
theorem weakConv_kSamplePairProc_monotoneUnitClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf (Fin 3 × Fin 3 × monotoneUnitClass)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin 3 × Fin 3 × monotoneUnitClass)),
        IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePairProc (isPointwiseCenteredBounded_monotoneUnitClass P)
          (fun j => ((j : ℕ) + 1) * (i + 1)) ω) atTop ν ∧
      (∀ d (c : Fin d → Fin 3 × Fin 3 × monotoneUnitClass), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin 3 => multivariateGaussian 0
          (empiricalCovMatrix (canonLaw P) canonSample fun a => ((c a).2.2 : ℝ → ℝ))).map
          (kSamplePairVec (fun j => Real.sqrt (((j : ℕ) + 1 : ℝ) / 6)) (fun a => (c a).1)
            (fun a => (c a).2.1))) ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePairSumNorm (kSamplePairProc
          (isPointwiseCenteredBounded_monotoneUnitClass P)
          (fun j => ((j : ℕ) + 1) * (i + 1)) ω)) atTop (ν.map kSamplePairSumNorm) ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => ‖kSamplePairProc (isPointwiseCenteredBounded_monotoneUnitClass P)
          (fun j => ((j : ℕ) + 1) * (i + 1)) ω‖) atTop (ν.map (‖·‖)) := by
  have hmeas : ∀ f ∈ monotoneUnitClass, Measurable f := fun _ hf =>
    measurable_of_mem_monotoneUnitClass hf
  refine IsDonskerL2.weakConv_kSamplePairProc
    (isDonskerL2_of_l2Bracketing hmeas l2BracketingIntegral_monotoneUnitClass_ne_top) hmeas
    (G := fun _ => 1) (integrable_const 1)
    (fun f hf z => abs_le.2 ⟨by linarith [(hf.2 z).1], (hf.2 z).2⟩) _
    (fun j => tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (tendsto_add_atTop_nat 1)) fun j => tendsto_const_nhds.congr fun i => ?_
  simp only [Fin.sum_univ_three, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  field_simp
  push_cast [Nat.succ_eq_add_one]
  ring

end KSampleExample

end EmpiricalProcess
