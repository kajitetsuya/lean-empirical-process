/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Uniform
import EmpiricalProcess.Weak.UniformCLT
import EmpiricalProcess.Weak.EmpiricalLInf

/-!
# Uniform Donsker theorems for the empirical process

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8.2,
pp. 259–262. This file removes the uniform finite-dimensional convergence hypothesis from the
library's `ℓ^∞(T)` form of Theorem 2.8.2 (`eventually_outerBLDist_lInf_le`,
`Donsker/Uniform.lean`) for the empirical process, by the uniform central limit theorem
(Proposition A.5.2, `Weak/UniformCLT.lean`), and assembles the uniform Donsker conclusion of
Theorem 2.8.3 for VC-subgraph classes.

## Main results

* `eventually_outerBLDist_empProcLInf_le`: **Theorem 2.8.2, (ii) ⇒ (i)**, for the empirical
  process `𝔾_{n,P} ∈ ℓ^∞(𝓕)` (`empProcLInf`): uniform `L₂(P)` total boundedness, uniform
  asymptotic `L₂(P)`-equicontinuity and a uniformly square integrable envelope give
  `sup_P sup_{h ∈ BL₁} |E* h(𝔾_{n,P}) − ∫ h dL_P| → 0`, for `P`-Brownian bridges `L_P` that are
  uniformly pre-Gaussian.
* `eventually_outerBLDist_empProcLInf_le_of_vc`: **Theorem 2.8.3**, Donsker conclusion, for
  countable VC-subgraph classes.
* Supporting results: `lInfComp_eq_euclideanToLInf` (a discretization along a finite net
  factors through `ℝ^N`), `lInfModulus_empProcLInf_le` (the `ℓ^∞` modulus of `𝔾ₙ` is the
  empirical modulus `empModulus`), `IsUniformlySqIntegrable.uniformInt_centeredVec` (uniform
  integrability of the centered marginal vectors).
* Non-vacuity: `eventually_outerBLDist_empProcLInf_le_zeroClass`, the degenerate class `{0}`
  with `L_P = δ₀`; `eventually_outerBLDist_empProcLInf_le_singleton`, a class `{f}` with
  `|f| ≤ 1` and Gaussian limits `N(0, Var_P f)`, for any family of laws (nonzero covariance
  whenever `f` is not `P`-a.s. constant).

## Deviations (the library's own)

* The `L₂(P)` distance replaces the book's `ρ_P`, as in `Donsker/Uniform.lean`.
* The limits `L_P` are given, with their marginals (`hmarg`: `P`-Brownian bridge covariance
  `P(f − Pf)(g − Pg)`) and the probability form of uniform pre-Gaussianity (`hlim`) as
  hypotheses. The book concludes that `𝓕` is pre-Gaussian uniformly in `P` (Theorems 2.8.2 and
  2.8.3); the existence of tight Brownian bridges in `ℓ^∞(𝓕)` and their uniform
  pre-Gaussianity (which the book obtains from the portmanteau theorem, Borell's inequality
  and Sudakov's inequality, or from entropy bounds for Gaussian processes) are not derived in
  this file. `EmpiricalProcess.Statistics.UniformDonskerLimits` constructs the limits and
  derives `hmarg` and the probability form of `hlim` from (ii)
  (`exists_uniformPreGaussian_uniformDonsker`, `exists_uniformPreGaussian_uniformDonsker_of_vc`).
* Classes are nonempty; in the VC corollary they are countable (measurable suprema).

## Not formalized

* In this file, Theorem 2.8.4 (bracketing) and the pre-Gaussianity conclusions; they are in
  `EmpiricalProcess.Statistics.UniformDonskerBracketing` and
  `EmpiricalProcess.Statistics.UniformDonskerLimits`. Theorem 2.8.1 as stated and
  Proposition A.5.1 are in `EmpiricalProcess.Statistics.UniformGlivenkoCantelliL1`. §2.8.3
  (Lemmas 2.8.7, 2.8.8, Theorems 2.8.9, 2.8.10) is in `EmpiricalProcess.Donsker.UniformInP`.
* The expectation form of uniform pre-Gaussianity (Borell's inequality A.2.1); the probability
  form of `hlim` is derived from (ii) by the portmanteau theorem in
  `EmpiricalProcess.Statistics.UniformDonskerLimits`. See also the list in
  `Donsker/Uniform.lean`. The "Furthermore" assertion of Theorem 2.8.2 (uniform
  pre-Gaussianity implies uniform total boundedness, via Sudakov's inequality A.2.6) is
  `exists_packingNumber_le_of_uniformPreGaussian`
  (`EmpiricalProcess.Statistics.UniformPreGaussianEntropy`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Finite-dimensional factorization of a discretization -/

section Factor

variable {T : Type*} {N : ℕ}

/-- The map `v ↦ (t ↦ v(σ t))` from `ℝ^N` into `ℓ^∞(T)`, for a selector `σ : T → Fin N`. -/
noncomputable def euclideanToLInf (σ : T → Fin N) (v : EuclideanSpace ℝ (Fin N)) : LInf T :=
  ⟨fun t => v (σ t), memℓp_infty_iff.2 ⟨‖v‖, by
    rintro _ ⟨t, rfl⟩
    exact PiLp.norm_apply_le v (σ t)⟩⟩

@[simp]
theorem euclideanToLInf_apply (σ : T → Fin N) (v : EuclideanSpace ℝ (Fin N)) (t : T) :
    euclideanToLInf σ v t = v (σ t) := rfl

theorem dist_euclideanToLInf_le (σ : T → Fin N) (v w : EuclideanSpace ℝ (Fin N)) :
    dist (euclideanToLInf σ v) (euclideanToLInf σ w) ≤ dist v w := by
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
  have h := PiLp.norm_apply_le (v - w) (σ t)
  simpa using h

theorem lipschitzWith_euclideanToLInf (σ : T → Fin N) :
    LipschitzWith 1 (euclideanToLInf σ) :=
  LipschitzWith.of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul]; exact dist_euclideanToLInf_le σ v w

/-- `h ∘ (v ↦ (t ↦ v(σ t)))` is in `BL₁(ℝ^N)` for `h ∈ BL₁(ℓ^∞(T))`. -/
theorem comp_euclideanToLInf_mem_BL1 (σ : T → Fin N) {h : LInf T → ℝ}
    (hh : h ∈ BL1 (LInf T)) : (fun v => h (euclideanToLInf σ v)) ∈
      BL1 (EuclideanSpace ℝ (Fin N)) :=
  ⟨fun v => hh.1 _, LipschitzWith.of_dist_le_mul fun v w => by
    have h1 := hh.2.dist_le_mul (euclideanToLInf σ v) (euclideanToLInf σ w)
    have h2 := dist_euclideanToLInf_le σ v w
    simp only [NNReal.coe_one, one_mul] at h1 ⊢
    linarith⟩

/-- A discretization `z ∘ (g ∘ σ)` factors through the finitely many coordinates
`(z(g j))_{j < N}`. -/
theorem lInfComp_eq_euclideanToLInf (g : Fin N → T) (σ : T → Fin N) (z : LInf T) :
    lInfComp (fun t => g (σ t)) z = euclideanToLInf σ (WithLp.toLp 2 fun j => z (g j)) := rfl

theorem continuous_toLp_eval_linf (g : Fin N → T) :
    Continuous fun z : LInf T => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N)) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun j => continuous_apply_linf (g j))

end Factor

/-! ### Uniformly integrable centered vectors -/

section CentredVector

/-- `‖w‖ ≤ √k b` when every coordinate of `w ∈ ℝ^k` is bounded by `b ≥ 0`. -/
theorem norm_le_sqrt_card_mul_of_abs_le {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} {b : ℝ}
    (hb : 0 ≤ b) (hw : ∀ j, |w j| ≤ b) : ‖w‖ ≤ √(k : ℝ) * b := by
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq hb, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_sq_le_card_mul_sq_of_abs_le hw)

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} {P : ι → Measure 𝒳}
  [∀ i, IsProbabilityMeasure (P i)]

/-- Under uniform square integrability of `F ≥ 0`, `sup_P |∫ g dP| ≤ 1 + B` for `|g| ≤ F`. -/
theorem IsUniformlySqIntegrable.exists_abs_integral_le {F : 𝒳 → ℝ}
    (hSI : IsUniformlySqIntegrable P F) (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, Integrable F (P i) ∧ ∀ g : 𝒳 → ℝ, (∀ z, |g z| ≤ F z) →
      |∫ z, g z ∂P i| ≤ c := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  refine ⟨1 + B, by positivity, fun i => ⟨(hB i).1.integrable one_le_two, fun g hg => ?_⟩⟩
  have hFi : Integrable F (P i) := (hB i).1.integrable one_le_two
  have hF2 : Integrable (fun z => F z ^ 2) (P i) := (hB i).1.integrable_sq
  calc |∫ z, g z ∂P i| ≤ ∫ z, |g z| ∂P i := abs_integral_le_integral_abs
    _ ≤ ∫ z, F z ∂P i := integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
        hFi (Eventually.of_forall hg)
    _ ≤ ∫ z, (1 + F z ^ 2) ∂P i :=
        integral_mono hFi ((integrable_const 1).add hF2) fun z => by nlinarith [sq_nonneg (F z - 1)]
    _ ≤ 1 + B := by
        rw [integral_add (integrable_const 1) hF2]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        linarith [(hB i).2]

/-- The centered vector `ξ ↦ (g_j(ξ) − P g_j)_{j < N}` of finitely many functions, used for the
finite-dimensional marginals of the empirical process. -/
theorem measurable_centeredVec {Q : Measure 𝒳} {N : ℕ} {g : Fin N → 𝒳 → ℝ}
    (hg : ∀ j, Measurable (g j)) :
    Measurable fun ξ => (WithLp.toLp 2 fun j => g j ξ - ∫ x, g j x ∂Q :
      EuclideanSpace ℝ (Fin N)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => (hg j).sub_const _)

/-- **Uniform integrability of the centered vectors** (the hypothesis of the uniform CLT,
Proposition A.5.2, in the proof of Theorem 2.8.2, p. 261): if `F ≥ 0` is square integrable
uniformly in `P` and `|g_{i,j}| ≤ F`, then the vectors `(g_{i,j} − P_i g_{i,j})_{j < N}` have
uniformly integrable squared norms under `P_i`. The functions may depend on `i`. -/
theorem IsUniformlySqIntegrable.uniformInt_centeredVec {F : 𝒳 → ℝ}
    (hSI : IsUniformlySqIntegrable P F) (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) {N : ℕ}
    (g : ι → Fin N → 𝒳 → ℝ) (hg : ∀ i j z, |g i j z| ≤ F z) :
    ∀ η > 0, ∃ M : ℝ, ∀ i, ∫ ξ, {x : ℝ | M < x}.indicator (fun x => x ^ 2)
      ‖(WithLp.toLp 2 fun j => g i j ξ - ∫ x, g i j x ∂P i : EuclideanSpace ℝ (Fin N))‖ ∂P i ≤
        η := by
  intro η hη
  obtain ⟨c, hc0, hc⟩ := hSI.exists_abs_integral_le hFm hF0
  set K : ℝ := (N : ℝ) + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨M₀, hM₀⟩ := hSI (η / (4 * K)) (by positivity)
  set m := max M₀ c with hm
  refine ⟨√K * (2 * m), fun i => ?_⟩
  obtain ⟨hFi, hcI⟩ := hc i
  have hF2 : MemLp F 2 (P i) := ((hSI.exists_integral_sq_le hFm hF0).choose_spec.2 i).1
  have hind : Integrable (fun z => {z | M₀ < F z}.indicator (fun z => F z ^ 2) z) (P i) :=
    hF2.integrable_sq.indicator (measurableSet_lt measurable_const hFm)
  have htail : ∫ z, {z | M₀ < F z}.indicator (fun z => F z ^ 2) z ∂P i ≤ η / (4 * K) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
      indicator_nonneg (fun z _ => sq_nonneg (F z)) z) hind.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hM₀ i)
  have hpt : ∀ ξ, {x : ℝ | √K * (2 * m) < x}.indicator (fun x => x ^ 2)
      ‖(WithLp.toLp 2 fun j => g i j ξ - ∫ x, g i j x ∂P i : EuclideanSpace ℝ (Fin N))‖ ≤
      4 * K * {z | M₀ < F z}.indicator (fun z => F z ^ 2) ξ := by
    intro ξ
    set y := ‖(WithLp.toLp 2 fun j => g i j ξ - ∫ x, g i j x ∂P i : EuclideanSpace ℝ (Fin N))‖
    have hu0 : 0 ≤ F ξ + c := by have := hF0 ξ; linarith
    have hy : y ≤ √K * (F ξ + c) := by
      refine (norm_le_sqrt_card_mul_of_abs_le hu0 fun j => ?_).trans ?_
      · exact (abs_sub _ _).trans (add_le_add (hg i j ξ) (hcI _ (hg i j)))
      · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hu0
    by_cases hyM : √K * (2 * m) < y
    · rw [indicator_of_mem (show y ∈ {x : ℝ | √K * (2 * m) < x} from hyM)]
      have hsK : 0 < √K := Real.sqrt_pos.2 hK0
      have hu : 2 * m < F ξ + c := lt_of_mul_lt_mul_left (hyM.trans_le hy) hsK.le
      have hmc : c ≤ m := le_max_right _ _
      have hmM : M₀ ≤ m := le_max_left _ _
      have hFM : M₀ < F ξ := by linarith
      rw [indicator_of_mem (show ξ ∈ {z | M₀ < F z} from hFM)]
      have hy0 : 0 ≤ y := norm_nonneg _
      have h1 : y ^ 2 ≤ (√K * (F ξ + c)) ^ 2 := pow_le_pow_left₀ hy0 hy 2
      rw [mul_pow, Real.sq_sqrt hK0.le] at h1
      have h2 : F ξ + c ≤ 2 * F ξ := by linarith
      have h3 : (F ξ + c) ^ 2 ≤ (2 * F ξ) ^ 2 := pow_le_pow_left₀ hu0 h2 2
      nlinarith
    · rw [indicator_of_notMem (show y ∉ {x : ℝ | √K * (2 * m) < x} from hyM)]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun z _ => sq_nonneg (F z)) _)
  calc _ ≤ ∫ ξ, 4 * K * {z | M₀ < F z}.indicator (fun z => F z ^ 2) ξ ∂P i :=
        integral_mono_of_nonneg (Eventually.of_forall fun ξ =>
          indicator_nonneg (fun x _ => sq_nonneg x) _) (hind.const_mul _)
          (Eventually.of_forall hpt)
    _ = 4 * K * ∫ ξ, {z | M₀ < F z}.indicator (fun z => F z ^ 2) ξ ∂P i := integral_const_mul _ _
    _ ≤ 4 * K * (η / (4 * K)) := by gcongr
    _ = η := by field_simp

end CentredVector

/-! ### The empirical modulus as a modulus in `ℓ^∞(𝓕)` -/

section Modulus

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The modulus of `𝔾ₙ ∈ ℓ^∞(𝓕)` for the `L₂(P)` distance `(f, g) ↦ ‖f − g‖_{P,2}` is bounded by
the library's empirical modulus `empModulus` (the two are equal; only `≤` is needed). -/
theorem lInfModulus_empProcLInf_le {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (δ : ℝ) {n : ℕ} (y : Fin n → 𝒳) :
    lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P) (ENNReal.ofReal δ)
      (empProcLInf P hGi hG y) ≤ empModulus P 𝓕 δ y := by
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (h𝓕m f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hG f hf z)
  refine iSup₂_le fun s t => iSup_le fun hst => ?_
  have heq : ENNReal.ofReal |empProcLInf P hGi hG y s - empProcLInf P hGi hG y t| =
      ‖empProc P ((s : 𝒳 → ℝ) - t) y‖ₑ := by
    rw [empProcLInf_apply, empProcLInf_apply, ← empProc_sub (hint _ s.2) (hint _ t.2),
      Real.eNorm_eq_ofReal_abs]
  rw [heq]
  exact le_iSup₂_of_le (s : 𝒳 → ℝ) s.2
    (le_iSup₂_of_le (t : 𝒳 → ℝ) t.2 (le_iSup_of_le hst le_rfl))

end Modulus

/-! ### Theorem 2.8.2, (ii) ⇒ (i), for the empirical process -/

section EmpiricalUniform

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} {P : ι → Measure 𝒳}
  [∀ i, IsProbabilityMeasure (P i)]

/-- A finite `r`-net of cardinality at most `N` inside a nonempty class can be indexed by
`Fin N`. -/
theorem exists_fin_net_of_finset {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : 𝓕.Nonempty) {N : ℕ} {Q : Measure 𝒳}
    {r : ℝ≥0∞} {S : Finset (𝒳 → ℝ)} (hcard : S.card ≤ N) (hS : (S : Set (𝒳 → ℝ)) ⊆ 𝓕)
    (hcov : ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 Q < r) :
    ∃ g : Fin N → 𝓕, ∀ f ∈ 𝓕, ∃ j, eLpNorm (f - (g j : 𝒳 → ℝ)) 2 Q < r := by
  classical
  obtain ⟨f₀, hf₀⟩ := h𝓕
  let e := S.equivFin
  refine ⟨fun j => if h : (j : ℕ) < S.card then
    ⟨((e.symm ⟨j, h⟩ : S) : 𝒳 → ℝ), hS (e.symm ⟨j, h⟩).2⟩ else ⟨f₀, hf₀⟩, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hcov f hf
  have hj : ((e ⟨g, hg⟩ : Fin S.card) : ℕ) < S.card := (e ⟨g, hg⟩).2
  refine ⟨⟨e ⟨g, hg⟩, hj.trans_le hcard⟩, ?_⟩
  simp only [hj, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  exact hfg

/-- **Theorem 2.8.2, (ii) ⇒ (i), for the empirical process** (van der Vaart and Wellner, 2023,
§2.8.2, p. 260, proof pp. 260–261), with the uniform finite-dimensional convergence derived
from the uniform central limit theorem (Proposition A.5.2,
`eventually_dBL_inv_sqrt_smul_sum_le_of_identDistrib`) instead of assumed. Let `𝓕` be a
nonempty class of measurable functions with a measurable envelope `F ≥ 0` that is square
integrable uniformly in `P` over a family `P : ι → Measure 𝒳`, and assume

* (`hnet`) uniform total boundedness in `L₂(P)`: for every `r > 0` there is `N` such that for
  every `P` the class has an `r`-net in `L₂(P)` of at most `N` of its members;
* (`haec`) uniform asymptotic `L₂(P)`-equicontinuity of `𝔾_{n,P}`;
* (`hmarg`) the limit `L_P` is a `P`-Brownian bridge on `ℓ^∞(𝓕)`: its marginal at any
  `(f₁, …, f_N)` is `N(0, (P(f_j − P f_j)(f_k − P f_k))_{j,k})`;
* (`hlim`) uniform pre-Gaussianity of the `L_P` (defined p. 260; probability form p. 261).

Then `𝓕` is Donsker uniformly in `P`:
`sup_P sup_{h ∈ BL₁} |E* h(𝔾_{n,P}) − ∫ h dL_P| → 0`.

Deviations (the library's own): the `L₂(P)` distance replaces the book's `ρ_P` (nets in `L₂(P)`
are `ρ_P` nets, so `hnet` is stronger than the book's condition, while the conclusion is the
same); `haec` and `hlim` use the `L₂(P)` modulus, which is weaker than the `ρ_P` modulus, as
in the book's own proof of Theorem 2.8.3, so these hypotheses neither imply nor are implied by
the book's (ii); the book's uniform pre-Gaussianity (part of (i), and derived in its proof of
(ii) ⇒ (i) from (ii) and the existence of `𝔾_P`) and the identification of the Brownian
bridges `L_P` enter as hypotheses (`hlim`, `hmarg`); uniform square integrability of the
envelope is the section's
standing assumption (p. 260). `hFi` is implied by `hSI` and only names the
envelope's integrability for `empProcLInf`. Nonemptiness of `𝓕` is a convenience (for the empty
class `ℓ^∞(𝓕)` is a point). -/
theorem eventually_outerBLDist_empProcLInf_le {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : 𝓕.Nonempty)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F)
    (hFi : ∀ i, Integrable F (P i))
    (hnet : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧
      (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧ ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (P i) < ENNReal.ofReal r)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ i,
      (Measure.pi fun _ : Fin n => P i) {y | ENNReal.ofReal x < empModulus (P i) 𝓕 δ y} ≤ η)
    {L : ι → Measure (LInf 𝓕)} [∀ i, IsProbabilityMeasure (L i)]
    (hmarg : ∀ (N : ℕ) (g : Fin N → 𝓕) i,
      (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
        multivariateGaussian 0 (Matrix.of fun j k =>
          ∫ ξ, ((g j : 𝒳 → ℝ) ξ - ∫ x, (g j : 𝒳 → ℝ) x ∂P i) *
            ((g k : 𝒳 → ℝ) ξ - ∫ x, (g k : 𝒳 → ℝ) x ∂P i) ∂P i))
    (hlim : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
      L i {z | ENNReal.ofReal x <
        lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) δ z} ≤
          ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      outerBLDist (Measure.pi fun _ : Fin n => P i)
        (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε := by
  refine eventually_outerBLDist_lInf_le (T := 𝓕) (l := atTop) (Ω := fun n _ => Fin n → 𝒳)
    (μ := fun n i => Measure.pi fun _ : Fin n => P i)
    (X := fun n i y => empProcLInf (P i) (hFi i) hF y) (L := L)
    (fun i f g => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) ?_ ?_ hlim
  · intro δ hδ
    obtain ⟨r, -, hr, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr
    obtain ⟨N, hN⟩ := hnet r hrpos
    have hfin : ∀ i, ∃ g : Fin N → 𝓕, ∀ f ∈ 𝓕, ∃ j,
        eLpNorm (f - (g j : 𝒳 → ℝ)) 2 (P i) < ENNReal.ofReal r := fun i => by
      obtain ⟨S, hcard, hS, hcov⟩ := hN i
      exact exists_fin_net_of_finset h𝓕 hcard hS hcov
    choose g hg using hfin
    choose σ hσ using fun i (f : 𝓕) => hg i f f.2
    refine ⟨fun i f => g i (σ i f), fun i t => ?_, fun η hη => ?_⟩
    · show eLpNorm ((g i (σ i t) : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (P i) < δ
      rw [eLpNorm_sub_comm]
      exact (hσ i t).trans hrδ
    set v : ι → 𝒳 → EuclideanSpace ℝ (Fin N) := fun i ξ =>
      WithLp.toLp 2 fun j => (g i j : 𝒳 → ℝ) ξ - ∫ x, (g i j : 𝒳 → ℝ) x ∂P i with hv
    have hvm : ∀ i, Measurable (v i) := fun i =>
      measurable_centeredVec (Q := P i) fun j => h𝓕m _ (g i j).2
    obtain ⟨c, hc0, hc⟩ := hSI.exists_abs_integral_le hFm hF0
    obtain ⟨B, -, hB⟩ := hSI.exists_integral_sq_le hFm hF0
    have hv2 : ∀ i, MemLp (v i) 2 (P i) := by
      intro i
      refine MemLp.of_le ((((hB i).1.add (memLp_const c)).const_mul √(N : ℝ)))
        (hvm i).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      have hu0 : 0 ≤ F ξ + c := by have := hF0 ξ; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [Pi.add_apply]; positivity)]
      exact norm_le_sqrt_card_mul_of_abs_le hu0 fun j =>
        (abs_sub _ _).trans (add_le_add (hF _ (g i j).2 ξ) ((hc i).2 _ (hF _ (g i j).2)))
    have hv0 : ∀ i, ∫ ξ, v i ξ ∂P i = 0 := by
      intro i
      refine PiLp.ext fun j => ?_
      have hint : Integrable (v i) (P i) := (hv2 i).integrable one_le_two
      have h1 := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).integral_comp_comm
        hint
      have hgi : Integrable (g i j : 𝒳 → ℝ) (P i) :=
        ((hc i).1).mono' (h𝓕m _ (g i j).2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hF _ (g i j).2 z)
      simp only [PiLp.proj_apply, hv] at h1
      rw [← h1, integral_sub hgi (integrable_const _)]
      simp
    have hUI := hSI.uniformInt_centeredVec hFm hF0 (fun i j => (g i j : 𝒳 → ℝ))
      (fun i j z => hF _ (g i j).2 z)
    have hind : ∀ (n : ℕ) i, iIndepFun (fun (k : Fin n) (y : Fin n → 𝒳) => v i (y k))
        (Measure.pi fun _ : Fin n => P i) := fun n i =>
      iIndepFun_pi (μ := fun _ : Fin n => P i) (X := fun _ => v i)
        fun _ => (hvm i).aemeasurable
    have hid : ∀ (n : ℕ) i (k : Fin n), IdentDistrib (fun y : Fin n → 𝒳 => v i (y k)) (v i)
        (Measure.pi fun _ : Fin n => P i) (P i) := fun n i k =>
      ⟨((hvm i).comp (measurable_pi_apply k)).aemeasurable, (hvm i).aemeasurable, by
        show (Measure.pi fun _ : Fin n => P i).map (v i ∘ Function.eval k) = _
        rw [← Measure.map_map (hvm i) (measurable_pi_apply k),
          (measurePreserving_eval (fun _ : Fin n => P i) k).map_eq]⟩
    have hCLT := eventually_dBL_inv_sqrt_smul_sum_le_of_identDistrib
      (Ω := fun n _ => Fin n → 𝒳) (μ := fun n i => Measure.pi fun _ : Fin n => P i)
      (X := fun n i k y => v i (y k)) (Z := v) (ν := P) hind hid hv2 hv0 hUI η hη
    filter_upwards [hCLT] with n hn i h hh
    set V : (Fin n → 𝒳) → EuclideanSpace ℝ (Fin N) := fun y =>
      (√(n : ℝ))⁻¹ • ∑ k, v i (y k) with hV
    have hS : Measurable fun y : Fin n → 𝒳 => ∑ k, v i (y k) :=
      Finset.measurable_fun_sum _ fun k _ => (hvm i).comp (measurable_pi_apply k)
    have hVm : Measurable V := hS.const_smul (√(n : ℝ))⁻¹
    have hev : ∀ y : Fin n → 𝒳,
        (WithLp.toLp 2 fun j => empProcLInf (P i) (hFi i) hF y (g i j) :
          EuclideanSpace ℝ (Fin N)) = V y := by
      intro y
      refine PiLp.ext fun j => ?_
      simp [hV, hv, empProc]
    set H : EuclideanSpace ℝ (Fin N) → ℝ := fun w => h (euclideanToLInf (σ i) w) with hH
    have hBL : H ∈ BL1 (EuclideanSpace ℝ (Fin N)) := comp_euclideanToLInf_mem_BL1 (σ i) hh
    have hHc : Continuous H := hBL.2.continuous
    have hPV : IsProbabilityMeasure ((Measure.pi fun _ : Fin n => P i).map V) :=
      (Measure.isProbabilityMeasure_map_iff hVm.aemeasurable).2 inferInstance
    have e1 : outerExp (Measure.pi fun _ : Fin n => P i)
        (fun y => h (lInfComp (fun f => g i (σ i f)) (empProcLInf (P i) (hFi i) hF y))) =
        ∫ w, H w ∂(Measure.pi fun _ : Fin n => P i).map V := by
      have hfun : (fun y => h (lInfComp (fun f => g i (σ i f))
          (empProcLInf (P i) (hFi i) hF y))) = fun y => H (V y) := by
        funext y
        rw [lInfComp_eq_euclideanToLInf, hev]
      rw [hfun, outerExp_eq_integral ⟨1, fun y => hBL.1 _⟩ (hHc.measurable.comp hVm),
        integral_map hVm.aemeasurable hHc.aestronglyMeasurable]
    have e2 : ∫ z, h (lInfComp (fun f => g i (σ i f)) z) ∂L i =
        ∫ w, H w ∂multivariateGaussian 0 (Matrix.of fun j k =>
          ∫ ξ, ((g i j : 𝒳 → ℝ) ξ - ∫ x, (g i j : 𝒳 → ℝ) x ∂P i) *
            ((g i k : 𝒳 → ℝ) ξ - ∫ x, (g i k : 𝒳 → ℝ) x ∂P i) ∂P i) := by
      rw [← hmarg N (g i) i, integral_map (continuous_toLp_eval_linf (g i)).aemeasurable
        hHc.aestronglyMeasurable]
      rfl
    rw [e1, e2]
    exact (abs_integral_sub_le_dBL hBL).trans (hn i)
  · intro x hx η hη
    obtain ⟨δ, hδ, h⟩ := haec x hx (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, ?_⟩
    filter_upwards [h] with n hn i
    refine le_trans (measure_mono ?_) (hn i)
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    exact lt_of_lt_of_le hy (lInfModulus_empProcLInf_le (hFi i) hF h𝓕m δ y)

end EmpiricalUniform

/-! ### Theorem 2.8.3: the assembled uniform Donsker conclusion for VC-subgraph classes -/

section UniformVCDonsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} {P : ι → Measure 𝒳}
  [∀ i, IsProbabilityMeasure (P i)]

/-- **Theorem 2.8.3, Donsker conclusion, for VC-subgraph classes** (van der Vaart and Wellner,
2023, §2.8.2, p. 262). Let `𝓕` be a nonempty countable class of measurable functions whose
subgraphs shatter no set of more than `V` points, with a measurable envelope `F ≥ 0` that is
square integrable uniformly in `P` over a family `P : ι → Measure 𝒳`. Let `L_P` be
`P`-Brownian bridges on `ℓ^∞(𝓕)` (`hmarg`) that are uniformly pre-Gaussian in probability
form (`hlim`). Then `𝓕` is Donsker uniformly in `P`:
`sup_P sup_{h ∈ BL₁} |E* h(𝔾_{n,P}) − ∫ h dL_P| → 0`.

This assembles `eventually_outerBLDist_empProcLInf_le` (Theorem 2.8.2, (ii) ⇒ (i), with the
uniform CLT of Proposition A.5.2) with the uniform total boundedness
`exists_card_le_net_of_vc_uniform` and the uniform asymptotic equicontinuity
`eventually_measure_empModulus_le_of_vc_uniform`. Deviations: the class is countable and
VC-subgraph instead of `P`-measurable under the general uniform entropy condition (the
library's uniform entropy bounds are proved for VC-subgraph classes, Theorem 2.6.7); the
existence of the Brownian bridges and their uniform pre-Gaussianity, which the book concludes,
enter as hypotheses (`hmarg`, `hlim`); `hFi` is implied by `hSI`. -/
theorem eventually_outerBLDist_empProcLInf_le_of_vc (V : ℕ) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕.Nonempty) (h𝓕c : 𝓕.Countable) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V)
    (hSI : IsUniformlySqIntegrable P F) (hFi : ∀ i, Integrable F (P i))
    {L : ι → Measure (LInf 𝓕)} [∀ i, IsProbabilityMeasure (L i)]
    (hmarg : ∀ (N : ℕ) (g : Fin N → 𝓕) i,
      (L i).map (fun z => (WithLp.toLp 2 fun j => z (g j) : EuclideanSpace ℝ (Fin N))) =
        multivariateGaussian 0 (Matrix.of fun j k =>
          ∫ ξ, ((g j : 𝒳 → ℝ) ξ - ∫ x, (g j : 𝒳 → ℝ) x ∂P i) *
            ((g k : 𝒳 → ℝ) ξ - ∫ x, (g k : 𝒳 → ℝ) x ∂P i) ∂P i))
    (hlim : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
      L i {z | ENNReal.ofReal x <
        lInfModulus (fun f g : 𝓕 => eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 (P i)) δ z} ≤
          ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      outerBLDist (Measure.pi fun _ : Fin n => P i)
        (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  exact eventually_outerBLDist_empProcLInf_le h𝓕 h𝓕m hFm hF0 hF hSI hFi
    (fun r hr => exists_card_le_net_of_vc_uniform V h𝓕m hFm hF0 hF hV (fun i => (hB i).1) hB0
      (fun i => (hB i).2) hr)
    (fun x hx η hη => eventually_measure_empModulus_le_of_vc_uniform V h𝓕c h𝓕m hFm hF0 hF hV
      hSI hx hη) hmarg hlim

end UniformVCDonsker

/-! ### Non-vacuity (degenerate instance) -/

section Examples

/-- The centered Gaussian law with zero covariance is the point mass at `0`. -/
theorem multivariateGaussian_zero_zero {ι' : Type*} [Fintype ι'] [DecidableEq ι'] :
    multivariateGaussian (0 : EuclideanSpace ℝ ι') 0 = Measure.dirac 0 := by
  simp [multivariateGaussian, Measure.map_const]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} (P : ι → Measure 𝒳)
  [∀ i, IsProbabilityMeasure (P i)]

/-- **Non-vacuity of `eventually_outerBLDist_empProcLInf_le`** (degenerate instance): for the
class `{0}`, envelope `1`, any family of laws and `L_P = δ₀`, all hypotheses hold (the
Brownian bridge of `{0}` is `δ₀`), so the empirical process converges uniformly in `P`. -/
theorem eventually_outerBLDist_empProcLInf_le_zeroClass
    (hFi : ∀ i, Integrable (fun _ : 𝒳 => (1 : ℝ)) (P i))
    (hF : ∀ f ∈ ({0} : Set (𝒳 → ℝ)), ∀ z, |f z| ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      outerBLDist (Measure.pi fun _ : Fin n => P i)
        (fun y => empProcLInf (P i) (hFi i) hF y)
        (Measure.dirac (0 : LInf ({0} : Set (𝒳 → ℝ)))) ≤ ε := by
  have hmem : ∀ f ∈ ({0} : Set (𝒳 → ℝ)), f = 0 := fun f hf => hf
  refine eventually_outerBLDist_empProcLInf_le (𝓕 := ({0} : Set (𝒳 → ℝ)))
    (L := fun _ => Measure.dirac 0) ⟨0, rfl⟩
    (fun f hf => by rw [hmem f hf]; exact measurable_const) measurable_const
    (fun _ => zero_le_one) hF (isUniformlySqIntegrable_one P) hFi ?_ ?_ ?_ ?_
  · intro r hr
    refine ⟨1, fun i => ⟨{0}, by simp, by simp, fun f hf => ⟨0, by simp, ?_⟩⟩⟩
    rw [hmem f hf, sub_zero, eLpNorm_zero]
    exact ENNReal.ofReal_pos.2 hr
  · intro x hx η hη
    refine ⟨1, one_pos, Eventually.of_forall fun n i => ?_⟩
    have h0 : ∀ y : Fin n → 𝒳, empModulus (P i) ({0} : Set (𝒳 → ℝ)) 1 y = 0 := by
      intro y
      refine le_antisymm (iSup₂_le fun f hf => iSup₂_le fun g hg => iSup_le fun _ => ?_)
        zero_le
      rw [hmem f hf, hmem g hg, sub_zero]
      simp [empProc]
    simp [h0]
  · intro N g i
    have hg : ∀ j, (g j : 𝒳 → ℝ) = 0 := fun j => hmem _ (g j).2
    rw [Measure.map_dirac' (continuous_toLp_eval_linf g).measurable]
    simp only [hg, Pi.zero_apply, integral_zero, sub_zero, mul_zero]
    rw [show (Matrix.of fun _ _ => (0 : ℝ) : Matrix (Fin N) (Fin N) ℝ) = 0 from rfl,
      multivariateGaussian_zero_zero]
    congr 1
  · intro x hx η hη
    refine ⟨1, one_pos, fun i => ?_⟩
    rw [Measure.dirac_apply' _ (isOpen_lt_lInfModulus _ _ _).measurableSet]
    simp [lInfModulus_zero]

end Examples


/-! ### Non-vacuity with a nonzero covariance: one function, Gaussian limits -/

section ExampleSingleton

/-- The image of `N(0, V)` on `ℝ` under the diagonal map `x ↦ (x, …, x) ∈ ℝ^N` is the centered
Gaussian law on `ℝ^N` whose covariance matrix has all entries `V`. -/
theorem map_gaussianReal_diag {N : ℕ} {V : ℝ} (hV : 0 ≤ V) :
    (gaussianReal 0 V.toNNReal).map
        (fun x => (WithLp.toLp 2 fun _ : Fin N => x : EuclideanSpace ℝ (Fin N))) =
      multivariateGaussian 0 (Matrix.of fun _ _ => V) := by
  have hq : ∀ t : Fin N → ℝ, t ⬝ᵥ (Matrix.of fun (_ : Fin N) (_ : Fin N) => V) *ᵥ t =
      V * (∑ j, t j) ^ 2 := fun t => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : (Matrix.of fun (_ : Fin N) (_ : Fin N) => V).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
    · ext j k; simp
    · simp only [star_trivial, hq]; positivity
  have hm : Measurable fun x : ℝ => (WithLp.toLp 2 fun _ : Fin N => x : EuclideanSpace ℝ (Fin N)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun _ => measurable_id)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map hm.aemeasurable
    (by fun_prop)]
  have hin : ∀ x : ℝ, ⟪(WithLp.toLp 2 fun _ : Fin N => x : EuclideanSpace ℝ (Fin N)), t⟫ =
      (∑ j, t j) * x := fun x => by
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  simp_rw [hin, Complex.ofReal_mul]
  rw [← charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal _ hV, hq]
  simp

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} (P : ι → Measure 𝒳)
  [∀ i, IsProbabilityMeasure (P i)]

/-- **Non-vacuity of `eventually_outerBLDist_empProcLInf_le` with nonzero covariance**: for a
single measurable function `f` with `|f| ≤ 1` and any family of laws, the limits
`L_P = law of (t ↦ Z)` with `Z ~ N(0, Var_P f)` (the `P`-Brownian bridge of `{f}`) satisfy
every hypothesis, so `𝔾_{n,P} f ⇝ N(0, Var_P f)` uniformly in `P` in the bounded Lipschitz
sense on `ℓ^∞({f})`. The covariance `Var_P f` is nonzero whenever `f` is not `P`-a.s.
constant. -/
theorem eventually_outerBLDist_empProcLInf_le_singleton {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hFi : ∀ i, Integrable (fun _ : 𝒳 => (1 : ℝ)) (P i))
    (hF : ∀ g ∈ ({f} : Set (𝒳 → ℝ)), ∀ z, |g z| ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      outerBLDist (Measure.pi fun _ : Fin n => P i)
        (fun y => empProcLInf (P i) (hFi i) hF y)
        ((gaussianReal 0 (∫ ξ, (f ξ - ∫ x, f x ∂P i) * (f ξ - ∫ x, f x ∂P i) ∂P i).toNNReal).map
          fun x => euclideanToLInf (T := ({f} : Set (𝒳 → ℝ))) (fun _ => (0 : Fin 1))
            (WithLp.toLp 2 fun _ => x)) ≤ ε := by
  have hmem : ∀ g ∈ ({f} : Set (𝒳 → ℝ)), g = f := fun g hg => hg
  set V : ι → ℝ := fun i => ∫ ξ, (f ξ - ∫ x, f x ∂P i) * (f ξ - ∫ x, f x ∂P i) ∂P i with hVdef
  have hV : ∀ i, 0 ≤ V i := fun i => integral_nonneg fun ξ => mul_self_nonneg _
  set c : ℝ → LInf ({f} : Set (𝒳 → ℝ)) := fun x =>
    euclideanToLInf (fun _ => (0 : Fin 1)) (WithLp.toLp 2 fun _ => x) with hc
  have hcm : Measurable c := ((lipschitzWith_euclideanToLInf _).continuous.comp
    ((PiLp.continuous_toLp _ _).comp (continuous_pi fun _ => continuous_id))).measurable
  have hL : ∀ i, IsProbabilityMeasure ((gaussianReal 0 (V i).toNNReal).map c) := fun i =>
    (Measure.isProbabilityMeasure_map_iff hcm.aemeasurable).2 inferInstance
  refine eventually_outerBLDist_empProcLInf_le (𝓕 := ({f} : Set (𝒳 → ℝ)))
    (L := fun i => (gaussianReal 0 (V i).toNNReal).map c) ⟨f, rfl⟩
    (fun g hg => by rw [hmem g hg]; exact hfm) measurable_const
    (fun _ => zero_le_one) hF (isUniformlySqIntegrable_one P) hFi ?_ ?_ ?_ ?_
  · intro r hr
    refine ⟨1, fun i => ⟨{f}, by simp, by simp, fun g hg => ⟨f, by simp, ?_⟩⟩⟩
    rw [hmem g hg, sub_self, eLpNorm_zero]
    exact ENNReal.ofReal_pos.2 hr
  · intro x hx η hη
    refine ⟨1, one_pos, Eventually.of_forall fun n i => ?_⟩
    have h0 : ∀ y : Fin n → 𝒳, empModulus (P i) ({f} : Set (𝒳 → ℝ)) 1 y = 0 := by
      intro y
      refine le_antisymm (iSup₂_le fun g hg => iSup₂_le fun g' hg' => iSup_le fun _ => ?_)
        zero_le
      rw [hmem g hg, hmem g' hg', sub_self]
      simp [empProc]
    simp [h0]
  · intro N g i
    have hg : ∀ j, (g j : 𝒳 → ℝ) = f := fun j => hmem _ (g j).2
    rw [Measure.map_map (continuous_toLp_eval_linf g).measurable hcm]
    simp only [hg]
    exact map_gaussianReal_diag (hV i)
  · intro x hx η hη
    refine ⟨1, one_pos, fun i => ?_⟩
    have h0 : ∀ z : LInf ({f} : Set (𝒳 → ℝ)), lInfModulus
        (fun g g' : ({f} : Set (𝒳 → ℝ)) =>
          eLpNorm ((g : 𝒳 → ℝ) - (g' : 𝒳 → ℝ)) 2 (P i)) 1 z = 0 := by
      intro z
      have : Subsingleton ({f} : Set (𝒳 → ℝ)) := Set.subsingleton_singleton.coe_sort
      refine le_antisymm (iSup₂_le fun s t => iSup_le fun _ => ?_) zero_le
      rw [Subsingleton.elim s t]
      simp
    simp [h0]

end ExampleSingleton

end EmpiricalProcess
