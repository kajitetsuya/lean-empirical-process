/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianBanachIsoperimetry
import EmpiricalProcess.Probability.Anderson
import EmpiricalProcess.Statistics.DeltaMethodGaussian
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess

/-!
# Continuity of the distribution function of the norm of a Gaussian law

van der Vaart and Wellner (2023), Appendix A.2, Corollary A.2.10 (p. 610): for a non-degenerate
Gaussian random element `X` of a separable Banach space whose support contains `0`, the
distribution function of `‖X‖` is continuous on `ℝ` (and strictly increasing on `ℝ₊`); in
particular this holds if `X` is zero-mean and non-zero. Continuity of the distribution function
is the statement that `‖X‖` has no atoms.

## Main results

* `measure_norm_eq_eq_zero_of_isGaussian_of_support`: **Corollary A.2.10, continuity part**, in
  the book's generality: for a Gaussian measure `μ` of any mean on a separable real Banach space,
  not a point mass, whose support contains `0`, `μ{‖x‖ = c} = 0` for every real `c`;
  `measure_norm_eq_eq_zero_of_isGaussian_of_pos_of_support` is the case `c > 0`, which needs only
  the support condition.
* `measure_closedBall_zero_pos_of_isGaussian`: a symmetric Gaussian measure on a separable real
  Banach space gives positive mass to every closed ball around `0` (the support contains `0`).
* `measure_norm_eq_eq_zero_of_isGaussian` (and `_of_pos`): the symmetric case, for `μ ≠ δ₀`,
  derived from the general one (a symmetric `μ ≠ δ₀` is not a point mass,
  `ne_dirac_of_map_neg_eq_self`).
* `measure_norm_eq_eq_zero_of_isTight`: the same for a tight law on `ℓ^∞(T)` (not separable)
  whose finite-dimensional marginals are centered multivariate normal, for instance the law of a
  tight Brownian bridge. The law is carried by a separable closed subspace, on which it is
  Gaussian (Lemma 3.10.8 and the Hahn–Banach theorem) and symmetric.
* `multivariateGaussian_map_neg`: `N(0, Σ)` on `ℝᵏ` is symmetric.

## Route and deviations

* The general form takes the book's hypotheses: support containing `0`, written
  `μ(B̄(0, r)) > 0` for all `r > 0`, and non-degeneracy, written `μ ≠ δ_y` for all `y`. In the
  zero-mean case the book's "In particular", with "symmetric" (`μ ∘ (−·)⁻¹ = μ`) in place of
  "zero-mean" (for a Gaussian measure the two agree), the support condition is proved here
  (`measure_closedBall_zero_pos_of_isGaussian`) from the Ehrhard–Latała–Borell inequality
  (Proposition A.2.7) with `λ = 1/2`, `A = B̄(x₀, r)` and `B = B̄(−x₀, r) = −A`, where
  `μ(A) > 0` for some `x₀` by separability. The book uses Anderson's lemma instead, which the
  library also has for balls (`measure_norm_add_le_le_of_centeredGaussian` in
  `EmpiricalProcess.Probability.Anderson`); that route is not used here.
* The book derives the corollary from the concavity of `Φ⁻¹(P(‖X‖ ≤ λ))` (Corollary A.2.9).
  Here an atom at `c > 0` is excluded directly by Proposition A.2.7 applied to `A = B̄(0, c)` and
  `B = B̄(0, c/2)`: with `Φ(a) ≤ μ(A)` and `λ ↑ 1` it gives `Φ(a) ≤ μ(B(0, c))`, which is
  impossible for `Φ(a)` chosen strictly between `μ(B(0, c))` and `μ(B̄(0, c))`.
* The strict increase of the distribution function on `ℝ₊`, and Corollary A.2.9, are in
  `EmpiricalProcess.Probability.GaussianConvexLevel` (book's hypotheses, book's route:
  `GaussianConvexLevel.measure_norm_eq_eq_zero_and_strictMonoOn`) and
  `EmpiricalProcess.Probability.GaussianNormStrictMono` (symmetric case and tight laws on
  `ℓ^∞(T)`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Pointwise

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-- For every `p > 0` some `a` has `Φ(a) ≤ p`. -/
theorem exists_cdf_stdGaussian_le {p : ℝ} (hp : 0 < p) : ∃ a : ℝ, Φ a ≤ p := by
  have h0 : 0 < min p (1 / 2) := lt_min hp (by norm_num)
  have h1 : min p (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  exact ⟨GaussianIsoperimetry.stdGaussianQuantile (min p (1 / 2)), by
    rw [GaussianIsoperimetry.cdf_stdGaussianQuantile h0 h1]; exact min_le_left _ _⟩

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

/-- **The support of a symmetric Gaussian measure contains `0`** (van der Vaart and Wellner
(2023), proof of Corollary A.2.10, p. 610): on a separable real Banach space, a Gaussian measure
`μ` with `μ ∘ (−·)⁻¹ = μ` gives positive mass to every closed ball `B̄(0, r)`, `r > 0`. The proof
uses Proposition A.2.7 with `λ = 1/2` for a ball `B̄(x₀, r)` of positive mass and its reflection,
instead of the book's Anderson lemma. -/
theorem measure_closedBall_zero_pos_of_isGaussian (hsymm : μ.map (fun x => -x) = μ) {r : ℝ}
    (hr : 0 < r) : 0 < μ (Metric.closedBall 0 r) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, 0 < μ (Metric.closedBall x₀ r) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
    have hcov : (⋃ n, Metric.closedBall (u n) r) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := hu.exists_dist_lt x hr
      exact ⟨n, Metric.mem_closedBall.2 hn.le⟩
    have h0 : μ univ = 0 := by
      rw [← hcov]
      exact measure_iUnion_null fun n => le_antisymm (hcon _) zero_le
    simp at h0
  have hneg : μ (Metric.closedBall (-x₀) r) = μ (Metric.closedBall x₀ r) := by
    conv_lhs => rw [← hsymm]
    rw [Measure.map_apply measurable_neg measurableSet_closedBall]
    congr 1
    ext x
    simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  have hpos : 0 < μ.real (Metric.closedBall x₀ r) :=
    ENNReal.toReal_pos hx₀.ne' (measure_ne_top _ _)
  obtain ⟨a, ha⟩ := exists_cdf_stdGaussian_le hpos
  have hb : Φ a ≤ μ.real (Metric.closedBall (-x₀) r) := by
    rw [measureReal_def, hneg]; exact ha
  obtain ⟨K, -, hKsub, hKμ⟩ := GaussianBanach.exists_sigmaCompact_subset_add_of_isGaussian μ
    measurableSet_closedBall measurableSet_closedBall (lam := 1 / 2) (by norm_num) (by norm_num)
    ha hb
  have hsub : (1 / 2 : ℝ) • Metric.closedBall x₀ r + (1 - 1 / 2 : ℝ) • Metric.closedBall (-x₀) r
      ⊆ Metric.closedBall 0 r := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hp hq
    rw [mem_closedBall_zero_iff]
    show ‖(1 / 2 : ℝ) • p + (1 - 1 / 2 : ℝ) • q‖ ≤ r
    have he : (1 / 2 : ℝ) • p + (1 - 1 / 2 : ℝ) • q =
        (1 / 2 : ℝ) • (p - x₀) + (1 / 2 : ℝ) • (q - -x₀) := by module
    rw [he]
    calc ‖(1 / 2 : ℝ) • (p - x₀) + (1 / 2 : ℝ) • (q - -x₀)‖
        ≤ ‖(1 / 2 : ℝ) • (p - x₀)‖ + ‖(1 / 2 : ℝ) • (q - -x₀)‖ := norm_add_le _ _
      _ = 1 / 2 * ‖p - x₀‖ + 1 / 2 * ‖q - -x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ r := by linarith
  have h1 : 0 < μ.real (Metric.closedBall (0 : E) r) :=
    (GaussianIsoperimetry.cdf_stdGaussian_pos _).trans_le
      (hKμ.trans (measureReal_mono (hKsub.trans hsub)))
  exact (ENNReal.toReal_pos_iff.1 h1).1

/-- **No atom at a positive level**, any mean: for a Gaussian measure `μ` on a separable real
Banach space whose support contains `0` (`μ(B̄(0, r)) > 0` for every `r > 0`) and `c > 0`,
`μ{‖x‖ = c} = 0` (van der Vaart and Wellner (2023), Corollary A.2.10, p. 610). The proof applies
Proposition A.2.7 to `B̄(0, c)` and `B̄(0, c/2)` and lets `λ ↑ 1` (see the module docstring); the
book argues through the concavity of Corollary A.2.9. -/
theorem measure_norm_eq_eq_zero_of_isGaussian_of_pos_of_support
    (hsupp : ∀ r : ℝ, 0 < r → 0 < μ (Metric.closedBall 0 r)) {c : ℝ} (hc : 0 < c) :
    μ {x | ‖x‖ = c} = 0 := by
  by_contra hne
  set q := μ.real (Metric.ball (0 : E) c) with hqdef
  set p := μ.real (Metric.closedBall (0 : E) c) with hpdef
  have hsplit : Metric.closedBall (0 : E) c = Metric.ball 0 c ∪ {x | ‖x‖ = c} := by
    ext x
    simp only [mem_closedBall_zero_iff, mem_union, mem_ball_zero_iff, mem_ofPred_eq]
    exact le_iff_lt_or_eq
  have hdisj : Disjoint (Metric.ball (0 : E) c) {x | ‖x‖ = c} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_ball_zero_iff] at hx
    exact hx.ne hx'
  have hmeas : MeasurableSet {x : E | ‖x‖ = c} :=
    measurableSet_eq_fun measurable_norm measurable_const
  have hpq : q < p := by
    have h1 : p = q + μ.real {x | ‖x‖ = c} := by
      rw [hpdef, hsplit, measureReal_union hdisj hmeas]
    have h2 : 0 < μ.real {x | ‖x‖ = c} := ENNReal.toReal_pos hne (measure_ne_top _ _)
    linarith
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    rw [hpdef, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  set m := (q + p) / 2 with hmdef
  have hm0 : 0 < m := by rw [hmdef]; linarith
  have hm1 : m < 1 := by rw [hmdef]; linarith
  set a := GaussianIsoperimetry.stdGaussianQuantile m
  have hΦa : Φ a = m := GaussianIsoperimetry.cdf_stdGaussianQuantile hm0 hm1
  have ha : Φ a ≤ p := by rw [hΦa, hmdef]; linarith
  have hs : 0 < μ.real (Metric.closedBall (0 : E) (c / 2)) :=
    ENNReal.toReal_pos (hsupp _ (half_pos hc)).ne'
      (measure_ne_top _ _)
  obtain ⟨b, hb⟩ := exists_cdf_stdGaussian_le hs
  have key : ∀ lam : ℝ, 0 < lam → lam < 1 → Φ (lam * a + (1 - lam) * b) ≤ q := by
    intro lam h0 h1
    obtain ⟨K, -, hKsub, hKμ⟩ := GaussianBanach.exists_sigmaCompact_subset_add_of_isGaussian μ
      measurableSet_closedBall measurableSet_closedBall h0 h1 ha hb
    refine hKμ.trans (measureReal_mono (hKsub.trans ?_))
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hu hv
    rw [mem_ball_zero_iff]
    calc ‖lam • u + (1 - lam) • v‖ ≤ lam * ‖u‖ + (1 - lam) * ‖v‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le,
            Real.norm_of_nonneg (by linarith)]
      _ ≤ lam * c + (1 - lam) * (c / 2) := by
          gcongr
      _ < c := by nlinarith
  have hcont : Continuous fun lam : ℝ => Φ (lam * a + (1 - lam) * b) :=
    GaussianIsoperimetry.continuous_cdf_stdGaussian.comp (by fun_prop)
  have hlim : Tendsto (fun lam : ℝ => Φ (lam * a + (1 - lam) * b)) (𝓝[<] 1) (𝓝 (Φ a)) := by
    have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using this
  have hev : ∀ᶠ lam in 𝓝[<] (1 : ℝ), Φ (lam * a + (1 - lam) * b) ≤ q := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with lam hl
    exact key lam hl.1 hl.2
  have hle := le_of_tendsto hlim hev
  rw [hΦa, hmdef] at hle
  linarith

/-- **No atom at a positive level** for a symmetric Gaussian measure `μ` on a separable real
Banach space: `μ{‖x‖ = c} = 0` for `c > 0`; the support condition of
`measure_norm_eq_eq_zero_of_isGaussian_of_pos_of_support` holds by
`measure_closedBall_zero_pos_of_isGaussian`. -/
theorem measure_norm_eq_eq_zero_of_isGaussian_of_pos (hsymm : μ.map (fun x => -x) = μ)
    {c : ℝ} (hc : 0 < c) : μ {x | ‖x‖ = c} = 0 :=
  measure_norm_eq_eq_zero_of_isGaussian_of_pos_of_support
    (fun _ hr => measure_closedBall_zero_pos_of_isGaussian hsymm hr) hc

/-- **Corollary A.2.10, continuity part, any mean** (van der Vaart and Wellner (2023), p. 610):
for a non-degenerate Gaussian measure `μ` (`μ ≠ δ_y` for every `y`) on a separable real Banach
space whose support contains `0` (`μ(B̄(0, r)) > 0` for every `r > 0`), `μ{‖x‖ = c} = 0` for
every real `c`; that is, the distribution function of `‖X‖` is continuous on `ℝ`. This is the
book's hypothesis set. The strict increase on `ℝ₊` is
`GaussianConvexLevel.measure_norm_eq_eq_zero_and_strictMonoOn`. Non-vacuity: the symmetric
case `measure_norm_eq_eq_zero_of_isGaussian` is derived from this theorem, and
`measure_norm_eq_eq_zero_gaussianReal` applies it to `N(0, 1)`. -/
theorem measure_norm_eq_eq_zero_of_isGaussian_of_support
    (hsupp : ∀ r : ℝ, 0 < r → 0 < μ (Metric.closedBall 0 r))
    (hnd : ∀ y : E, μ ≠ Measure.dirac y) (c : ℝ) : μ {x | ‖x‖ = c} = 0 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have : {x : E | ‖x‖ = c} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => absurd (norm_nonneg x) (by rw [h]; exact not_le.2 hc)
    rw [this, measure_empty]
  · have : {x : E | ‖x‖ = 0} = {0} := by ext x; simp
    rw [this]
    have := IsGaussian.nullSingletonClass hnd
    exact measure_singleton 0
  · exact measure_norm_eq_eq_zero_of_isGaussian_of_pos_of_support hsupp hc

omit [CompleteSpace E] [SecondCountableTopology E] [IsGaussian μ] in
/-- A symmetric measure `μ ≠ δ₀` is not a point mass. -/
theorem ne_dirac_of_map_neg_eq_self (hsymm : μ.map (fun x => -x) = μ)
    (hne : μ ≠ Measure.dirac 0) (y : E) : μ ≠ Measure.dirac y := by
  classical
  intro hy
  apply hne
  have h1 : Measure.dirac (-y) = Measure.dirac y := by
    calc Measure.dirac (-y) = (Measure.dirac y).map (fun x : E => -x) :=
          (Measure.map_dirac' measurable_neg y).symm
      _ = Measure.dirac y := by rw [← hy, hsymm]
  have h2 : (Measure.dirac (-y) : Measure E) {y} = 1 := by
    rw [h1, Measure.dirac_apply_of_mem (mem_singleton y)]
  rw [Measure.dirac_apply' _ (measurableSet_singleton y), indicator_apply] at h2
  by_cases hy' : -y = y
  · have : y = 0 := by
      have h2y : (2 : ℝ) • y = 0 := by rw [two_smul]; nth_rw 1 [← hy']; exact neg_add_cancel y
      exact (smul_eq_zero.1 h2y).resolve_left two_ne_zero
    rw [hy, this]
  · simp [hy'] at h2

/-- A symmetric Gaussian measure `μ ≠ δ₀` has no atoms. -/
theorem measure_singleton_eq_zero_of_isGaussian (hsymm : μ.map (fun x => -x) = μ)
    (hne : μ ≠ Measure.dirac 0) (x : E) : μ {x} = 0 := by
  have := IsGaussian.nullSingletonClass (ne_dirac_of_map_neg_eq_self hsymm hne)
  exact measure_singleton x

/-- **Corollary A.2.10, continuity part** (van der Vaart and Wellner (2023), p. 610): for a
symmetric Gaussian measure `μ ≠ δ₀` on a separable real Banach space, the distribution function
of the norm is continuous on `ℝ`, i.e. `μ{‖x‖ = c} = 0` for every real `c`. The book states it
for a non-degenerate Gaussian law whose support contains `0`, in particular for a zero-mean
non-zero one; here "symmetric" replaces "zero-mean". The strict increase on `ℝ₊` is
`GaussianConvexLevel.measure_norm_eq_eq_zero_and_strictMonoOn_of_map_neg_eq_self`. Non-vacuity:
`N(0, 1)` on `ℝ` (`measure_norm_eq_eq_zero_gaussianReal`). -/
theorem measure_norm_eq_eq_zero_of_isGaussian (hsymm : μ.map (fun x => -x) = μ)
    (hne : μ ≠ Measure.dirac 0) (c : ℝ) : μ {x | ‖x‖ = c} = 0 :=
  measure_norm_eq_eq_zero_of_isGaussian_of_support
    (fun _ hr => measure_closedBall_zero_pos_of_isGaussian hsymm hr)
    (ne_dirac_of_map_neg_eq_self hsymm hne) c

/-- Non-vacuity of `measure_norm_eq_eq_zero_of_isGaussian`: `N(0, 1)` on `ℝ` is symmetric and
not `δ₀`, so `|X|` has no atoms. -/
theorem measure_norm_eq_eq_zero_gaussianReal (c : ℝ) :
    gaussianReal 0 1 {x : ℝ | ‖x‖ = c} = 0 := by
  have hs : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  refine measure_norm_eq_eq_zero_of_isGaussian hs (fun h => ?_) c
  have h1 := congrArg (fun m : Measure ℝ => m {0}) h
  simp only [Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ))] at h1
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measure_singleton] at h1
  exact zero_ne_one h1

end Banach

/-- `N(0, Σ)` on `ℝᵏ` is symmetric. -/
theorem multivariateGaussian_map_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    (multivariateGaussian 0 S).map (fun x => -x) = multivariateGaussian 0 S := by
  refine map_neg_eq_self_of_centeredGaussian fun L => ⟨(Var[L; multivariateGaussian 0 S]).toNNReal,
    ?_⟩
  rw [IsGaussian.map_eq_gaussianReal L, IsGaussian.integral_dual, integral_id_multivariateGaussian,
    map_zero]

section LInf

variable {T : Type*}

/-- A tight law on `ℓ^∞(T)` with centered multivariate normal marginals is symmetric. -/
theorem map_neg_eq_self_of_isTight {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmarg : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S) :
    ν.map (fun z => -z) = ν := by
  refine measure_eq_of_map_coordVec_eq_of_isTight (isTight_map_of_continuous ht continuous_neg)
    ht fun k c => ?_
  obtain ⟨S, hS⟩ := hmarg k c
  have hcomm : coordVec c ∘ (fun z : LInf T => -z) =
      (fun x : EuclideanSpace ℝ (Fin k) => -x) ∘ coordVec c := by
    funext z
    ext j
    simp [coordVec]
  rw [Measure.map_map (continuous_coordVec c).measurable measurable_neg, hcomm,
    ← Measure.map_map measurable_neg (continuous_coordVec c).measurable, hS,
    multivariateGaussian_map_neg]

/-- **Corollary A.2.10 for tight Gaussian laws on `ℓ^∞(T)`** (van der Vaart and Wellner (2023),
p. 610, continuity part; the strict increase is
`GaussianConvexLevel.measure_norm_eq_eq_zero_and_strictMonoOn_of_isTight`): let `ν` be a
tight law on `ℓ^∞(T)` whose finite-dimensional marginals are centered multivariate normal (for
instance the law of a tight Brownian bridge), and `ν ≠ δ₀`.
Then `ν{‖z‖ = c} = 0` for every real `c`. The space `ℓ^∞(T)` need not be separable: `ν` is carried
by the closed linear span `V` of a σ-compact set of full measure, which is separable; the
restriction of `ν` to `V` is Gaussian (Lemma 3.10.8, `isGaussian_map_of_isGaussianProcess`, and
the Hahn–Banach theorem) and symmetric, and `measure_norm_eq_eq_zero_of_isGaussian` applies.
Non-vacuity: the Brownian bridge law `ν` of
`EmpiricalProcess.tendsto_measure_norm_gt_linPath_singleton` satisfies all hypotheses (its
marginals are centered normal by `map_add_absolutelyContinuous_of_weakConv_empProc`, and
`ν ≠ δ₀`). -/
theorem measure_norm_eq_eq_zero_of_isTight {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmarg : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S)
    (hne : ν ≠ Measure.dirac 0) (c : ℝ) : ν {z | ‖z‖ = c} = 0 := by
  -- a σ-compact set of full measure
  choose K hKc hKν using fun n : ℕ => ht (1 / ((n : ℝ) + 1)) (by positivity)
  set S0 := ⋃ n, K n with hS0
  have hS0m : MeasurableSet S0 := MeasurableSet.iUnion fun n => (hKc n).isClosed.measurableSet
  have hS0ν : ν S0ᶜ = 0 := by
    have hge : ∀ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) ≤ ν S0 := fun n =>
      (hKν n).trans (measure_mono (subset_iUnion K n))
    have h1 : (1 : ℝ≥0∞) ≤ ν S0 := by
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal (1 - 0))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [sub_zero, ENNReal.ofReal_one] at hlim
      exact le_of_tendsto' hlim hge
    rw [measure_compl hS0m (measure_ne_top _ _), measure_univ]
    exact tsub_eq_zero_of_le h1
  -- the separable closed subspace `V`
  set V : Submodule ℝ (LInf T) := (Submodule.span ℝ S0).topologicalClosure with hVdef
  have hVc : IsClosed (V : Set (LInf T)) := Submodule.isClosed_topologicalClosure _
  have hVsep : TopologicalSpace.IsSeparable (V : Set (LInf T)) := by
    rw [hVdef, Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.iUnion fun n => (hKc n).isSeparable).span.closure
  have hS0V : S0 ⊆ V := Submodule.subset_span.trans
    (Submodule.le_topologicalClosure (Submodule.span ℝ S0))
  have hVν : ∀ᵐ z ∂ν, z ∈ (V : Set (LInf T)) :=
    measure_mono_null (compl_subset_compl.2 hS0V) hS0ν
  have : TopologicalSpace.SeparableSpace V := hVsep.separableSpace
  have : SecondCountableTopology V := UniformSpace.secondCountable_of_separable V
  have : CompleteSpace V := hVc.completeSpace_coe
  have : BorelSpace V := Subtype.borelSpace _
  have hemb : MeasurableEmbedding (Subtype.val : V → LInf T) :=
    MeasurableEmbedding.subtypeVal hVc.measurableSet
  set μV : Measure V := ν.comap Subtype.val with hμVdef
  have hmapV : μV.map Subtype.val = ν := by
    rw [hμVdef, hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hVν
  have : IsProbabilityMeasure μV := ⟨by
    have := congrArg (fun m : Measure (LInf T) => m univ) hmapV
    simp only [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ,
      measure_univ] at this
    exact this⟩
  -- `ν` is Gaussian on `ℓ^∞(T)`
  have hGP : IsGaussianProcess (fun t (z : LInf T) => z t) ν :=
    isGaussianProcess_coord_of_map_coordVec_eq (m := fun _ _ => 0)
      (S := fun k c => (hmarg k c).choose) fun k c => (hmarg k c).choose_spec
  have hνG : IsGaussian ν := by
    have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧
        ν ((fun z : LInf T => z) ⁻¹' Cᶜ) ≤ ε := by
      intro ε hε
      rcases eq_or_ne ε ⊤ with rfl | hεt
      · exact ⟨∅, isCompact_empty, le_top⟩
      obtain ⟨C, hC, hνC⟩ := ht ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
      refine ⟨C, hC, ?_⟩
      have := measure_compl_le_of_ofReal_one_sub_le hC.isClosed.measurableSet hνC
      rwa [ENNReal.ofReal_toReal hεt] at this
    have := isGaussian_map_of_isGaussianProcess (P := ν) (X := fun z => z) htight hGP
    rwa [Measure.map_id'] at this
  -- `μV` is Gaussian
  have : IsGaussian μV := by
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq V L
    have hL : (L : V → ℝ) = g ∘ Subtype.val := by funext x; exact (hg x).symm
    refine ⟨ν[g], (Var[g; ν]).toNNReal, ?_⟩
    rw [hL, ← Measure.map_map g.continuous.measurable hemb.measurable, hmapV,
      IsGaussian.map_eq_gaussianReal g]
  -- `μV` is symmetric and not `δ₀`
  have hsymm : μV.map (fun x => -x) = μV := by
    have hcomm : (Subtype.val : V → LInf T) ∘ (fun x => -x) = (fun z => -z) ∘ Subtype.val := by
      funext x; rfl
    have h1 : (μV.map (fun x => -x)).map Subtype.val = μV.map Subtype.val := by
      rw [Measure.map_map hemb.measurable measurable_neg, hcomm,
        ← Measure.map_map measurable_neg hemb.measurable, hmapV,
        map_neg_eq_self_of_isTight ht hmarg]
    rw [← hemb.comap_map (μV.map fun x => -x), h1, hemb.comap_map]
  have hneV : μV ≠ Measure.dirac 0 := by
    intro h
    apply hne
    rw [← hmapV, h, Measure.map_dirac' hemb.measurable]
    rfl
  have hV := measure_norm_eq_eq_zero_of_isGaussian hsymm hneV c
  rw [← hmapV, Measure.map_apply hemb.measurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  exact hV

end LInf

end EmpiricalProcess
