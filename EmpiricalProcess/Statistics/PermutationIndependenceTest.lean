/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PermutationIndependence
import EmpiricalProcess.Statistics.GaussianUpperQuantile
import EmpiricalProcess.Statistics.KSampleBootstrap
import EmpiricalProcess.Statistics.ContiguousAlternatives
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeConverse

/-!
# The permutation test of independence

van der Vaart and Wellner (2023), §3.9, p. 517. Let `(X₁, Y₁), (X₂, Y₂), …` be i.i.d. pairs with
law `H` on `𝒳 × 𝒴` and marginals `P`, `Q`. The test of independence rejects for large values of
`Kₙ = ‖ℤₙ‖`, `ℤₙ = √n (ℍₙ − ℙₙ × ℚₙ)`; its permutation critical value is the upper
`α`-quantile of the conditional law of `‖Z̃ₙ‖` given the data, `Z̃ₙ` the permutation
independence process (`permIndepProc`). The book states that the conclusions of Theorem 3.9.3
carry over to the permutation independence process. Here the index set is finite: the
statistic is `maxₐ |·|` over finitely many pairs `(fₐ, gₐ)`, `a < d`.

## Main results

* `upperQuantile_le_iff`, `measurable_upperQuantile_unifLaw`: the upper quantile of a finite
  measure is attained, and the upper quantile of a finite uniform law is a measurable function
  of the atoms.
* `isStrictUpperQuantile_map_norm_lInfOfFintype`, `upperQuantile_map_norm_lInfOfFintype_pos`:
  the law of `maxₐ |Zₐ|`, `Z ∼ N(0, S)`, crosses every `α ∈ (0, 1)` strictly at its upper
  `α`-quantile; the quantile is positive and not an atom when some `S a a ≠ 0` (Corollary
  A.2.10, p. 610).
* `permIndepSupStat`, `permIndepSupLaw`, `permIndepCritVal`: the permutation statistic
  `maxₐ |Z̃ₙ(fₐ, gₐ)|`, its conditional law and the permutation critical value `c̃ₙ`;
  `permIndepSupStat_one`: at the identity permutation it is the observed statistic.
* `ae_tendsto_dBL_permIndepSupLaw_canon`: for every law `H` (null hypothesis or not) and
  `fₐ ∈ L₂(P)`, `gₐ ∈ L₂(Q)` measurable, the conditional law of `maxₐ |Z̃ₙ(fₐ, gₐ)|` converges
  almost surely in the bounded Lipschitz distance to the law of `maxₐ |ℤ_{P×Q}(fₐ, gₐ)|`
  (`permIndepSupLimit`).
* `ae_tendsto_permIndepCritVal_canon`: **the permutation critical values converge almost
  surely** to the upper `α`-quantile `c_α` of that law, for every `α ∈ (0, 1)` and every `H`.
* `measurable_permIndepCritVal`, `tendsto_measure_abs_permIndepCritVal_sub_gt`: `c̃ₙ` is a
  measurable function of the sample and `c̃ₙ → c_α` in `Hⁿ`-probability on `(𝒳 × 𝒴)ⁿ`.
* `permIndepCritVal_example`: non-vacuity with dependent coordinates and a non-degenerate
  limit (`c_α > 0`).

## Relation to the book

* The book uses the critical value `inf {t > 0 : P_R(K̃ₙ > t) < α}` with a strict inequality;
  here the upper quantile `inf {t : P_σ(K̃ₙ > t) ≤ α}` of `CriticalValues` is used, as for the
  other critical values of the library. The convergence is proved for this definition.
* Only square integrability of the finitely many functions involved is used; the book (p. 517)
  uses the conditions of Theorem 3.9.3 (uniform entropy condition with `H`-square-integrable
  envelopes).

## Not formalized

* Infinite classes `𝓕 × 𝓖`: the conditional weak convergence of the whole permutation
  independence process in `ℓ^∞(𝓕 × 𝓖)` is not proved, only its finite-dimensional marginals
  (`ae_tendsto_dBL_permIndepLaw`).
* The asymptotic level of the permutation test and its power under contiguous alternatives:
  they need the identification of `permIndepSupLimit` with the law of the norm of the limit of
  the independence process indexed by the finite class of pairs.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace Matrix

attribute [local instance] isProbabilityMeasure_unifLaw

/-! ### Upper quantiles of finite uniform laws are measurable -/

section Quantile

/-- **The upper quantile is attained**: for a finite measure `ν` on `ℝ` for which
`{t : ν(t, ∞) ≤ α}` is nonempty and bounded below, `upperQuantile ν α ≤ t` if and only if
`ν(t, ∞) ≤ α` (right continuity of `t ↦ ν(t, ∞)`). -/
theorem upperQuantile_le_iff {ν : Measure ℝ} [IsFiniteMeasure ν] {α : ℝ}
    (hne : ∃ t, ν (Ioi t) ≤ ENNReal.ofReal α)
    (hbdd : BddBelow {t : ℝ | ν (Ioi t) ≤ ENNReal.ofReal α}) (t : ℝ) :
    upperQuantile ν α ≤ t ↔ ν (Ioi t) ≤ ENNReal.ofReal α := by
  set A := {t : ℝ | ν (Ioi t) ≤ ENNReal.ofReal α} with hA
  have hmono : ∀ s s', s ≤ s' → s ∈ A → s' ∈ A := fun s s' hss' hs =>
    (measure_mono (Ioi_subset_Ioi hss')).trans hs
  constructor
  · intro hq
    have hgt : ∀ s, upperQuantile ν α < s → s ∈ A := fun s hs => by
      obtain ⟨a, haA, has⟩ := (csInf_lt_iff hbdd hne).1 hs
      exact hmono a s has.le haA
    rcases hq.lt_or_eq with hlt | heq
    · exact hgt t hlt
    · subst heq
      have hU : Ioi (upperQuantile ν α) =
          ⋃ m : ℕ, Ioi (upperQuantile ν α + 1 / ((m : ℝ) + 1)) := by
        ext x
        simp only [mem_Ioi, mem_iUnion]
        constructor
        · intro hx
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
          exact ⟨m, by linarith⟩
        · rintro ⟨m, hm⟩
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
          linarith
      have hmon : Monotone fun m : ℕ => Ioi (upperQuantile ν α + 1 / ((m : ℝ) + 1)) := by
        intro a b hab
        refine Ioi_subset_Ioi ?_
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        gcongr
      rw [hU, hmon.measure_iUnion]
      exact iSup_le fun m => hgt _ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  · intro ht
    exact csInf_le hbdd ht

/-- **Measurability of the upper quantile of a finite uniform law**: if `a_w` are measurable
real functions on `Ω` indexed by a nonempty finite set `W` and `α < 1`, then
`ω ↦ upperQuantile (unifLaw (a · ω)) α` is measurable. -/
theorem measurable_upperQuantile_unifLaw {Ω : Type*} [MeasurableSpace Ω] {W : Type*}
    [Fintype W] [Nonempty W] {a : Ω → W → ℝ} (ha : ∀ w, Measurable fun ω => a ω w) {α : ℝ}
    (hα1 : α < 1) :
    Measurable fun ω => upperQuantile (unifLaw (a ω)) α := by
  have hcount : ∀ ω t, unifLaw (a ω) (Ioi t) =
      (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, (Ioi t).indicator 1 (a ω w) := fun ω t =>
    unifLaw_apply_eq_sum _ measurableSet_Ioi
  have hne : ∀ ω, ∃ t, unifLaw (a ω) (Ioi t) ≤ ENNReal.ofReal α := fun ω => by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty (a ω), ?_⟩
    rw [hcount]
    have : ∀ w, (Ioi (Finset.univ.sup' Finset.univ_nonempty (a ω))).indicator 1 (a ω w) =
        (0 : ℝ≥0∞) := fun w => indicator_of_notMem (fun h => (not_lt.2
          (Finset.le_sup' (a ω) (Finset.mem_univ w))) h) _
    simp [this]
  have hbdd : ∀ ω, BddBelow {t : ℝ | unifLaw (a ω) (Ioi t) ≤ ENNReal.ofReal α} := fun ω => by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (a ω), fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have hall : ∀ w, (Ioi t).indicator (1 : ℝ → ℝ≥0∞) (a ω w) = 1 := fun w =>
      indicator_of_mem (lt_of_lt_of_le hlt (Finset.inf'_le _ (Finset.mem_univ w))) _
    change unifLaw (a ω) (Ioi t) ≤ _ at ht
    rw [hcount] at ht
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at ht
    rw [ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)] at ht
    exact absurd (ENNReal.one_le_ofReal.1 ht) (not_le.2 hα1)
  refine measurable_of_Iic fun t => ?_
  have e : (fun ω => upperQuantile (unifLaw (a ω)) α) ⁻¹' Iic t =
      {ω | (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, (Ioi t).indicator 1 (a ω w) ≤
        ENNReal.ofReal α} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, upperQuantile_le_iff (hne ω) (hbdd ω),
      hcount]
  rw [e]
  refine measurableSet_le (Measurable.const_mul (Finset.measurable_sum _ fun w _ => ?_) _)
    measurable_const
  exact (measurable_const.indicator measurableSet_Ioi).comp (ha w)

end Quantile

/-! ### Gaussian vectors under the maximum norm -/

section Gaussian

variable {d : ℕ}

/-- `v ↦ maxₐ |vₐ|` is `1`-Lipschitz on `ℝ^d`. -/
private theorem lipschitzWith_norm_lInfOfFintype_ofLp :
    LipschitzWith 1 fun v : EuclideanSpace ℝ (Fin d) => ‖lInfOfFintype v.ofLp‖ :=
  LipschitzWith.of_dist_le_mul fun u v => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun j => ?_
    simpa using PiLp.norm_apply_le (u - v) j

private theorem continuous_norm_lInfOfFintype_ofLp :
    Continuous fun v : EuclideanSpace ℝ (Fin d) => ‖lInfOfFintype v.ofLp‖ :=
  lipschitzWith_norm_lInfOfFintype_ofLp.continuous

private theorem continuous_lInfOfFintype_ofLp :
    Continuous fun v : EuclideanSpace ℝ (Fin d) => lInfOfFintype v.ofLp :=
  lipschitzWith_lInfOfFintype.continuous.comp (PiLp.continuous_ofLp 2 _)

/-- The law `N(0, S)` on `ℝ^d` carried to `ℓ^∞(Fin d)` is tight with centered normal
marginals. -/
private theorem isTight_and_gaussian_map_lInfOfFintype (S : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure ((multivariateGaussian 0 S).map fun v => lInfOfFintype v.ofLp) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin d)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤
      ((multivariateGaussian 0 S).map fun v => lInfOfFintype v.ofLp) K) ∧
    ∀ k (c : Fin k → Fin d), ∃ S' : Matrix (Fin k) (Fin k) ℝ,
      ((multivariateGaussian 0 S).map fun v => lInfOfFintype v.ofLp).map (coordVec c) =
        multivariateGaussian 0 S' := by
  set emb : EuclideanSpace ℝ (Fin d) → LInf (Fin d) := fun v => lInfOfFintype v.ofLp
    with hemb
  have hcont : Continuous emb := continuous_lInfOfFintype_ofLp
  refine ⟨(Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2
    inferInstance, ?_, ?_⟩
  · intro ε hε
    obtain ⟨K, -, hKc, hK⟩ :=
      (MeasurableSet.univ :
        MeasurableSet (univ : Set (EuclideanSpace ℝ (Fin d)))).exists_isCompact_lt_add
        (μ := multivariateGaussian 0 S) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
    refine ⟨emb '' K, hKc.image hcont, ?_⟩
    rw [Measure.map_apply hcont.measurable (hKc.image hcont).isClosed.measurableSet]
    refine le_trans ?_ (measure_mono (subset_preimage_image emb K))
    rw [measure_univ] at hK
    rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
    exact tsub_le_iff_right.2 hK.le
  · intro k c
    let Ml : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      { toFun := fun v => WithLp.toLp 2 fun i => v (c i)
        map_add' := fun u v => by ext i; simp
        map_smul' := fun r v => by ext i; simp }
    set M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      LinearMap.toContinuousLinearMap Ml with hM
    have hcomp : coordVec c ∘ emb = M := by
      funext v
      ext i
      simp [hemb, hM, Ml, coordVec]
    have hmap : ((multivariateGaussian 0 S).map emb).map (coordVec c) =
        (multivariateGaussian 0 S).map M := by
      rw [Measure.map_map (continuous_coordVec c).measurable hcont.measurable, hcomp]
    have h0 : ((multivariateGaussian 0 S).map M)[id] = 0 := by
      rw [integral_map M.continuous.measurable.aemeasurable aestronglyMeasurable_id]
      calc ∫ x, id (M x) ∂multivariateGaussian 0 S = M (∫ x, x ∂multivariateGaussian 0 S) :=
            M.integral_comp_comm IsGaussian.integrable_id
        _ = 0 := by rw [integral_id_multivariateGaussian, map_zero]
    exact ⟨_, hmap.trans (eq_multivariateGaussian_gaussianCovMatrix _ h0)⟩

/-- **Strict crossing for the maximum norm of a centered normal vector** (Corollary A.2.10,
p. 610): for every matrix `S` and `α ∈ (0, 1)`, the law of `maxₐ |Zₐ|`, `Z ∼ N(0, S)`, crosses
`α` strictly at its upper `α`-quantile. -/
theorem isStrictUpperQuantile_map_norm_lInfOfFintype (S : Matrix (Fin d) (Fin d) ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsStrictUpperQuantile ((multivariateGaussian 0 S).map fun v => ‖lInfOfFintype v.ofLp‖) α
      (upperQuantile ((multivariateGaussian 0 S).map fun v => ‖lInfOfFintype v.ofLp‖) α) := by
  obtain ⟨hp, ht, hm⟩ := isTight_and_gaussian_map_lInfOfFintype S
  have h := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight ht hm hα0 hα1
  rwa [Measure.map_map continuous_norm.measurable continuous_lInfOfFintype_ofLp.measurable]
    at h

/-- **Positivity and continuity at the critical value**: if some variance `S a a` is nonzero,
then for `α ∈ (0, 1)` the upper `α`-quantile of `maxₐ |Zₐ|`, `Z ∼ N(0, S)`, is positive and is
not an atom of that law. -/
theorem upperQuantile_map_norm_lInfOfFintype_pos {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {a : Fin d} (ha : S a a ≠ 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < upperQuantile ((multivariateGaussian 0 S).map fun v => ‖lInfOfFintype v.ofLp‖) α ∧
      (multivariateGaussian 0 S).map (fun v => ‖lInfOfFintype v.ofLp‖)
        {upperQuantile ((multivariateGaussian 0 S).map fun v => ‖lInfOfFintype v.ofLp‖) α} =
        0 := by
  obtain ⟨hp, ht, hm⟩ := isTight_and_gaussian_map_lInfOfFintype S
  have hne : (multivariateGaussian 0 S).map (fun v => lInfOfFintype v.ofLp) ≠
      Measure.dirac 0 := by
    intro h
    have h1 := congrArg (fun m : Measure (LInf (Fin d)) =>
      m.map (coordVec (id : Fin d → Fin d))) h
    simp only at h1
    rw [Measure.map_map (continuous_coordVec _).measurable
      continuous_lInfOfFintype_ofLp.measurable,
      Measure.map_dirac' (continuous_coordVec _).measurable] at h1
    have hid : (coordVec (id : Fin d → Fin d) ∘ fun v : EuclideanSpace ℝ (Fin d) =>
        lInfOfFintype v.ofLp) = id := by
      funext v; ext i; simp [coordVec]
    rw [hid, Measure.map_id] at h1
    have hc0 : coordVec (id : Fin d → Fin d) (0 : LInf (Fin d)) = 0 := by
      ext i; simp [coordVec]
    rw [hc0] at h1
    set t : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single a 1 with ht
    have h2 := congrArg (fun m => charFun m t) h1
    simp only [charFun_dirac, charFun_multivariateGaussian hS] at h2
    have hq : t ⬝ᵥ S *ᵥ t = S a a := by
      simp [ht, EuclideanSpace.single, Matrix.mulVec, dotProduct]
    simp [hq] at h2
    have h3 : ((Real.exp (-(S a a) / 2) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_exp]; push_cast; rw [neg_div]; exact h2
    have h4 : Real.exp (-(S a a) / 2) = 1 := by exact_mod_cast h3
    have h5 := Real.exp_eq_one_iff _ |>.1 h4
    exact ha (by linarith)
  have h1 := upperQuantile_map_norm_pos_of_isTight ht hm hne hα0 hα1
  have h2 := measure_singleton_map_norm_eq_zero_of_isTight ht hm hne
  rw [Measure.map_map continuous_norm.measurable continuous_lInfOfFintype_ofLp.measurable]
    at h1 h2
  exact ⟨h1, h2 _⟩

end Gaussian

/-! ### The permutation test of independence -/

section Test

variable {𝒳 𝒴 : Type*}

/-- **The permutation statistic** `maxₐ |Z̃ₙ(fₐ, gₐ)|` at the permutation `σ`, for finitely many
index pairs `(fₐ, gₐ)`, `a < d`. At `σ = 1` it is the observed statistic
`Kₙ = maxₐ |ℤₙ(fₐ, gₐ)|`, `ℤₙ = √n (ℍₙ − ℙₙ × ℚₙ)` (`permIndepSupStat_one`). -/
noncomputable def permIndepSupStat {n d : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (f : Fin d → 𝒳 → ℝ) (g : Fin d → 𝒴 → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ‖lInfOfFintype fun a => permIndepProc x y (f a) (g a) σ‖

/-- The conditional law of `maxₐ |Z̃ₙ(fₐ, gₐ)|` given the data, for `σ` uniform on the `n!`
permutations. -/
noncomputable def permIndepSupLaw {n d : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (f : Fin d → 𝒳 → ℝ) (g : Fin d → 𝒴 → ℝ) : Measure ℝ :=
  unifLaw (permIndepSupStat x y f g)

/-- **The permutation critical value** of the test of independence (p. 517): the upper
`α`-quantile `inf {t : P_σ(maxₐ |Z̃ₙ(fₐ, gₐ)| > t) ≤ α}` of `permIndepSupLaw`. -/
noncomputable def permIndepCritVal {n d : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (f : Fin d → 𝒳 → ℝ) (g : Fin d → 𝒴 → ℝ) (α : ℝ) : ℝ :=
  upperQuantile (permIndepSupLaw x y f g) α

/-- At the identity permutation the permutation statistic is the observed statistic
`maxₐ |√n (ℍₙ − ℙₙ × ℚₙ)(fₐ × gₐ)|`. -/
theorem permIndepSupStat_one {n d : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (f : Fin d → 𝒳 → ℝ) (g : Fin d → 𝒴 → ℝ) :
    permIndepSupStat x y f g 1 = ‖lInfOfFintype fun a => √(n : ℝ) *
      ((n : ℝ)⁻¹ * ∑ i, f a (x i) * g a (y i) -
        ((n : ℝ)⁻¹ * ∑ i, f a (x i)) * ((n : ℝ)⁻¹ * ∑ j, g a (y j)))‖ := rfl

instance isProbabilityMeasure_permIndepSupLaw {n d : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (f : Fin d → 𝒳 → ℝ) (g : Fin d → 𝒴 → ℝ) :
    IsProbabilityMeasure (permIndepSupLaw x y f g) :=
  isProbabilityMeasure_unifLaw _

/-- The law of the permutation statistic is the image of the conditional law of the vector
`(Z̃ₙ(fₐ, gₐ))ₐ` (`permIndepLaw`) under `v ↦ maxₐ |vₐ|`. -/
theorem permIndepSupLaw_eq_map {n d : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (f : Fin d → 𝒳 → ℝ) (g : Fin d → 𝒴 → ℝ) :
    permIndepSupLaw x y f g =
      (permIndepLaw x y f g).map fun v => ‖lInfOfFintype v.ofLp‖ := by
  rw [permIndepLaw, map_unifLaw _ continuous_norm_lInfOfFintype_ofLp.measurable]
  rfl

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **The limit law of the permutation statistic**: the law of `maxₐ |ℤ_{P×Q}(fₐ, gₐ)|`, where
`(ℤ_{P×Q}(fₐ, gₐ))ₐ` is centered normal with covariance
`(P fₐ f_b − P fₐ P f_b)(Q gₐ g_b − Q gₐ Q g_b)` (`covMatrix_centeredProdVec`), `P`, `Q` the
marginals of `H`. -/
noncomputable def permIndepSupLimit {d : ℕ} (H : Measure (𝒳 × 𝒴)) (f : Fin d → 𝒳 → ℝ)
    (g : Fin d → 𝒴 → ℝ) : Measure ℝ :=
  (multivariateGaussian 0 (covMatrix ((H.map Prod.fst).prod (H.map Prod.snd))
    (centeredProdVec H f g))).map fun v => ‖lInfOfFintype v.ofLp‖

variable {H : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure H] {d : ℕ} {f : Fin d → 𝒳 → ℝ}
  {g : Fin d → 𝒴 → ℝ}

/-- **Conditional convergence of the permutation statistic** (p. 517, for finitely many index
pairs): for any law `H` (independence or not), measurable `fₐ ∈ L₂(P)` and `gₐ ∈ L₂(Q)`, and
`H^∞`-almost every sequence of pairs, the conditional law of `maxₐ |Z̃ₙ(fₐ, gₐ)|` converges in
the bounded Lipschitz distance to `permIndepSupLimit H f g`. -/
theorem ae_tendsto_dBL_permIndepSupLaw_canon (hf : ∀ a, Measurable (f a))
    (hg : ∀ a, Measurable (g a)) (hf2 : ∀ a, MemLp (fun z : 𝒳 × 𝒴 => f a z.1) 2 H)
    (hg2 : ∀ a, MemLp (fun z : 𝒳 × 𝒴 => g a z.2) 2 H) :
    ∀ᵐ ω ∂canonLaw H, Tendsto (fun n : ℕ => dBL (permIndepSupLaw
        (fun i : Fin n => (canonSample i ω).1) (fun i : Fin n => (canonSample i ω).2) f g)
      (permIndepSupLimit H f g)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_dBL_permIndepLaw_canon H hf hg hf2 hg2] with ω hω
  refine squeeze_zero (fun n => dBL_nonneg _ _) (fun n => ?_) hω
  rw [permIndepSupLaw_eq_map, permIndepSupLimit]
  have : IsProbabilityMeasure (permIndepLaw (fun i : Fin n => (canonSample i ω).1)
      (fun i : Fin n => (canonSample i ω).2) f g) := isProbabilityMeasure_unifLaw _
  have h := dBL_map_le_of_lipschitzWith
    (μ := permIndepLaw (fun i : Fin n => (canonSample i ω).1)
      (fun i : Fin n => (canonSample i ω).2) f g)
    (ν := multivariateGaussian 0 (covMatrix ((H.map Prod.fst).prod (H.map Prod.snd))
      (centeredProdVec H f g)))
    lipschitzWith_norm_lInfOfFintype_ofLp continuous_norm_lInfOfFintype_ofLp.measurable
  simpa using h

/-- **Convergence of the permutation critical values of the test of independence** (p. 517:
the conclusions of Theorem 3.9.3 carry over to the permutation independence process; here for
finitely many index pairs). For any law `H` (under the null hypothesis `H = P × Q` or not),
measurable `fₐ ∈ L₂(P)`, `gₐ ∈ L₂(Q)` and `α ∈ (0, 1)`, the permutation critical values
`c̃ₙ` converge `H^∞`-almost surely to the upper `α`-quantile `c_α` of
`maxₐ |ℤ_{P×Q}(fₐ, gₐ)|`. If some `Var_P fₐ · Var_Q gₐ ≠ 0`, then `c_α > 0` and `c_α` is not an
atom of the limit law (`upperQuantile_map_norm_lInfOfFintype_pos`). -/
theorem ae_tendsto_permIndepCritVal_canon (hf : ∀ a, Measurable (f a))
    (hg : ∀ a, Measurable (g a)) (hf2 : ∀ a, MemLp (fun z : 𝒳 × 𝒴 => f a z.1) 2 H)
    (hg2 : ∀ a, MemLp (fun z : 𝒳 × 𝒴 => g a z.2) 2 H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStrictUpperQuantile (permIndepSupLimit H f g) α
      (upperQuantile (permIndepSupLimit H f g) α) ∧
    ∀ᵐ ω ∂canonLaw H, Tendsto (fun n : ℕ => permIndepCritVal
        (fun i : Fin n => (canonSample i ω).1) (fun i : Fin n => (canonSample i ω).2) f g α)
      atTop (𝓝 (upperQuantile (permIndepSupLimit H f g) α)) := by
  have hc := isStrictUpperQuantile_map_norm_lInfOfFintype
    (covMatrix ((H.map Prod.fst).prod (H.map Prod.snd)) (centeredProdVec H f g)) hα0 hα1
  refine ⟨hc, ?_⟩
  exact ae_tendsto_upperQuantile hc (ae_tendsto_dBL_permIndepSupLaw_canon hf hg hf2 hg2)

/-- Measurability of the permutation critical value as a function of the sample. -/
theorem measurable_permIndepCritVal {n : ℕ} (hf : ∀ a, Measurable (f a))
    (hg : ∀ a, Measurable (g a)) {α : ℝ} (hα1 : α < 1) :
    Measurable fun z : Fin n → 𝒳 × 𝒴 =>
      permIndepCritVal (fun i => (z i).1) (fun i => (z i).2) f g α := by
  have hσ : ∀ σ : Equiv.Perm (Fin n), Measurable fun z : Fin n → 𝒳 × 𝒴 =>
      permIndepSupStat (fun i => (z i).1) (fun i => (z i).2) f g σ := by
    intro σ
    unfold permIndepSupStat
    refine (lipschitzWith_lInfOfFintype.continuous.norm).measurable.comp
      (Measurable.of_eval fun a => ?_)
    simp only [permIndepProc]
    refine measurable_const.mul (Measurable.sub ?_ ?_)
    · exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        ((hf a).comp (measurable_fst.comp (measurable_pi_apply i))).mul
          ((hg a).comp (measurable_snd.comp (measurable_pi_apply (σ i)))))
    · exact (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (hf a).comp (measurable_fst.comp (measurable_pi_apply i)))).mul
        (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
          (hg a).comp (measurable_snd.comp (measurable_pi_apply i))))
  unfold permIndepCritVal permIndepSupLaw
  exact measurable_upperQuantile_unifLaw hσ hα1

/-- **Convergence of the permutation critical values in probability** under `Hⁿ`, on the
sample space `(𝒳 × 𝒴)ⁿ` of `n` pairs: under the hypotheses of
`ae_tendsto_permIndepCritVal_canon`, `Hⁿ(|c̃ₙ − c_α| > ε) → 0` for every `ε > 0`. This is the
form of the hypothesis on the critical values in the local power theorem for the independence
process under contiguous alternatives. -/
theorem tendsto_measure_abs_permIndepCritVal_sub_gt (hf : ∀ a, Measurable (f a))
    (hg : ∀ a, Measurable (g a)) (hf2 : ∀ a, MemLp (fun z : 𝒳 × 𝒴 => f a z.1) 2 H)
    (hg2 : ∀ a, MemLp (fun z : 𝒳 × 𝒴 => g a z.2) 2 H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => H) {z | ε <
      |permIndepCritVal (fun i => (z i).1) (fun i => (z i).2) f g α -
        upperQuantile (permIndepSupLimit H f g) α|}) atTop (𝓝 0) := by
  set c := upperQuantile (permIndepSupLimit H f g) α with hcdef
  have hm : ∀ n, Measurable fun ω : ℕ → 𝒳 × 𝒴 => permIndepCritVal
      (fun i : Fin n => (seqTake n ω i).1) (fun i => (seqTake n ω i).2) f g α := fun n =>
    (measurable_permIndepCritVal hf hg hα1).comp (Measurable.of_eval fun i =>
      measurable_pi_apply (i : ℕ))
  have hae := (ae_tendsto_permIndepCritVal_canon hf hg hf2 hg2 hα0 hα1).2
  have h1 := tendstoInMeasure_of_tendsto_ae (g := fun _ => c)
    (fun n => (hm n).aestronglyMeasurable) (by
      filter_upwards [hae] with ω hω
      exact hω)
  have h2 := h1 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun n => ?_
  have hS : MeasurableSet {z : Fin n → 𝒳 × 𝒴 | ε <
      |permIndepCritVal (fun i => (z i).1) (fun i => (z i).2) f g α - c|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((measurable_permIndepCritVal hf hg hα1).sub measurable_const))
  have hT : Measurable (seqTake (𝒳 := 𝒳 × 𝒴) n) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  rw [← map_canonLaw_seqTake H n, Measure.map_apply hT hS]
  refine measure_mono fun ω hω => ?_
  simp only [mem_preimage, mem_ofPred_eq, edist_dist, Real.dist_eq] at hω ⊢
  exact ENNReal.ofReal_le_ofReal hω.le

end Test

/-! ### Non-vacuity -/

section Example

/-- **Non-vacuity of the permutation test of independence, with a non-degenerate limit and
dependent coordinates**: for `H = (δ_{(0,0)} + δ_{(1,1)})/2` (so `X = Y` almost surely and
`H ≠ P × Q`), `f = g = 1_{(1/2, ∞)}` and `α ∈ (0, 1)`, the limit law `L` of the permutation
statistic `|Z̃ₙ(f, g)|` (the law of `|ℤ_{P×Q}(f, g)|`, variance `1/16`) crosses `α` strictly at
its upper `α`-quantile `c_α`, which is positive and not an atom of `L`, and the permutation
critical values converge to `c_α` almost surely. -/
theorem permIndepCritVal_example {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let L := permIndepSupLimit permIndepExampleLaw
      (fun _ : Fin 1 => permIndepExampleIndicator) (fun _ : Fin 1 => permIndepExampleIndicator)
    0 < upperQuantile L α ∧ L {upperQuantile L α} = 0 ∧
      IsStrictUpperQuantile L α (upperQuantile L α) ∧
      ∀ᵐ ω ∂canonLaw permIndepExampleLaw, Tendsto (fun n : ℕ => permIndepCritVal
        (fun i : Fin n => (canonSample i ω).1) (fun i : Fin n => (canonSample i ω).2)
        (fun _ : Fin 1 => permIndepExampleIndicator)
        (fun _ : Fin 1 => permIndepExampleIndicator) α) atTop (𝓝 (upperQuantile L α)) := by
  intro L
  have hf : ∀ _ : Fin 1, Measurable permIndepExampleIndicator := fun _ =>
    measurable_permIndepExampleIndicator
  have hf2 : ∀ _ : Fin 1, MemLp (fun z : ℝ × ℝ => permIndepExampleIndicator z.1) 2
      permIndepExampleLaw := fun _ => memLp_permIndepExampleIndicator_fst
  have hg2 : ∀ _ : Fin 1, MemLp (fun z : ℝ × ℝ => permIndepExampleIndicator z.2) 2
      permIndepExampleLaw := fun _ => memLp_permIndepExampleIndicator_snd
  have hS := posSemidef_covMatrix (memLp_centeredProdVec hf hf hf2 hg2)
  have h0 := ae_tendsto_dBL_permIndepLaw_example.2
  obtain ⟨hpos, hatom⟩ := upperQuantile_map_norm_lInfOfFintype_pos hS (a := 0)
    (by rw [h0]; norm_num) hα0 hα1
  obtain ⟨hc, hae⟩ := ae_tendsto_permIndepCritVal_canon hf hf hf2 hg2 hα0 hα1
  exact ⟨hpos, hatom, hc, hae⟩

end Example

end EmpiricalProcess
