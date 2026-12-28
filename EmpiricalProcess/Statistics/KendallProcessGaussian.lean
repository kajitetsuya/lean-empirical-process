/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalSurvivalBivariate
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-!
# The limit of Kendall's process as a Gaussian process

van der Vaart and Wellner (2023), §3.13.4.2, Corollary 3.13.20 (p. 581): Kendall's process
`√n(𝕂ₙ − K₀)` of an i.i.d. sample from a law `P` on `ℝ^d` converges in `ℓ^∞[a, b]` to the
process `𝔾_P f_θ`, `θ ∈ [a, b]`, where `𝔾_P` is the `P`-Brownian bridge and
`f_θ(x) = 1{F(x) ≤ θ} − k₀(θ) κ(θ)[x, ∞)`, `F(x) = P(−∞, x]`, `k₀` the density of `F(X₁)` and
`κ(θ)` the conditional law of `X₁` given `F(X₁) = θ`.

`weakConv_kendall_edf_pi` gives the weak convergence of Kendall's process and of `(𝔾ₙ f_θ)` to
a tight limit `ν` whose one-dimensional increments `z(θ) − z(θ')` are centered normal.
Here the limit is identified in full: `ν` is the law of a centered Gaussian process with
covariance kernel `cov_P(f_s, f_t)`, i.e. the law of `(𝔾_P f_θ)_θ`, a Gaussian measure on
`ℓ^∞[a, b]`, and it is the only tight Borel law with this description.

## Setting

`ι` is a finite index set (so `ℝ^ι = ℝ^d`, `d = #ι`), the sample is the canonical i.i.d.
sequence on `((ℝ^ι)^∞, P^∞)`, and the hypotheses are those of `weakConv_kendall_edf_pi`:
(i) the law of `F(X₁)` has a density `k₀` continuous at the points of `[a, b]`; (ii) `κ` is a
version of the conditional law of `X₁` given `F(X₁) = s` (`hlaw`), weakly continuous at every
`s ∈ [a, b]`; and the coordinate marginals of `P` have no atoms (`hatom`, equivalent to the
continuity of `F`; see the docstring of `weakConv_kendall_edf_pi` for why it is used).

## Main results

* `kendallInfluence`: the influence function `f_θ`.
* `weakConv_kendall_edf_pi_gaussian`: **Corollary 3.13.20 with the limit identified**: there is
  a tight Borel probability measure `ν` on `ℓ^∞[a, b]` under which the coordinate process is a
  centered Gaussian process with covariance `cov_P(f_s, f_t)` (equivalently, every marginal
  `(z(θ₁), …, z(θ_k))` is `N(0, (cov_P(f_{θⱼ}, f_{θₗ}))_{j,l})`); `ν` is a Gaussian measure on
  `ℓ^∞[a, b]`; it is the only tight Borel probability measure with these marginals; and both
  `(𝔾ₙ f_θ)` and Kendall's process converge weakly to `ν`.
* `weakConv_kendall_edf_pi_of_isCenteredGaussianProcess`: the same statement in the book's
  direction: Kendall's process converges to *every* tight Borel law under which the coordinate
  process is centered Gaussian with covariance `cov_P(f_s, f_t)` (the law of `𝔾_P f_θ`).
* `weakConv_kendall_edf_tent_gaussian`: **non-vacuity** for `d = 2`, `X = (U, tent(U))`, with a
  covariance kernel that does not vanish identically.

## Deviations from the book

The hypotheses are those of `weakConv_kendall_edf_pi` (atomless coordinate marginals beyond the
book; `[a, b]` arbitrary and `k₀` continuous only at the points of `[a, b]`, weaker than the
book). The book describes the limit as `𝔾_{η₀} f_θ` without separately naming the Gaussian law;
here it is described by its kernel, which determines a tight law on `ℓ^∞[a, b]`
(Lemma 1.5.3, p. 34).

## Related results

* `exists_weakConv_empProc_kendallInfluence_gaussian`: the Gaussian limit of `(𝔾ₙ f_θ)` exists
  for every law `P` (no continuity of `F`, `k₀` or `κ`): the class `{f_θ}` is Donsker for every
  `P` (`isDonsker_kendallInfluence`).
* `EmpiricalProcess.Statistics.KendallProcessAtoms`: the corollary when `F` has jumps, under the
  condition that the conditional laws `κ(θ)`, `θ ∈ [a, b]`, do not charge the hyperplanes
  `{x_j = t}` with `P(x_j = t) > 0` (`weakConv_kendall_edf_pi_gaussian_of_atoms`).
* `EmpiricalProcess.Statistics.KendallProcessCdfGraph`: the corollary with atoms under ordinary
  weak continuity and explicit local pointwise support on the exact conditioning levels
  (`weakConv_kendall_edf_pi_gaussian_of_proper`). A nondegenerate model approaching an atomic
  hyperplane from below is in `KendallProcessCdfGraphModel`. Under the ordinary measurable
  Markov/a.e. regular-version interpretation, the printed conditions fail:
  `KendallAtomCrossing.unitSquare_counterexample` in `KendallProcessCounterexampleSquare`
  supplies a law on the unit square whose actual Kendall process has no uniform weak limit.
  Its selected critical conditional value is nonproper; the locally proper theorem remains
  valid.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

section Gaussian

variable {ι : Type*} [Fintype ι]

/-- The **influence function of Kendall's process** (van der Vaart and Wellner (2023), p. 581):
`f_θ(x) = 1{F(x) ≤ θ} − k₀(θ) κ(θ)[x, ∞)` with `F(x) = P(−∞, x]`. -/
noncomputable def kendallInfluence (P : Measure (ι → ℝ)) (k₀ : ℝ → ℝ) (κ : Kernel ℝ (ι → ℝ))
    (θ : ℝ) (x : ι → ℝ) : ℝ :=
  (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic x)) - k₀ θ * (κ θ).real (Ici x)

theorem measurable_kendallInfluence (P : Measure (ι → ℝ)) [IsFiniteMeasure P] (k₀ : ℝ → ℝ)
    (κ : Kernel ℝ (ι → ℝ)) [IsFiniteKernel κ] (θ : ℝ) :
    Measurable (kendallInfluence P k₀ κ θ) :=
  ((measurable_one.indicator measurableSet_Iic).comp
    (measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi P)).sub
    (measurable_const.mul (measurable_measureReal_Ici_pi _))

omit [Fintype ι] in
theorem abs_kendallInfluence_le (P : Measure (ι → ℝ)) (k₀ : ℝ → ℝ) (κ : Kernel ℝ (ι → ℝ))
    [IsMarkovKernel κ] (θ : ℝ) (x : ι → ℝ) : |kendallInfluence P k₀ κ θ x| ≤ 1 + |k₀ θ| := by
  have h1 := abs_indicator_one_le_one (Iic θ) (P.real (Iic x))
  have h2 : |(κ θ).real (Ici x)| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans (by simp)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg (k₀ θ), abs_nonneg ((κ θ).real (Ici x))]

theorem memLp_kendallInfluence (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] (k₀ : ℝ → ℝ)
    (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ] (θ : ℝ) :
    MemLp (kendallInfluence P k₀ κ θ) 2 P :=
  MemLp.of_bound (measurable_kendallInfluence P k₀ κ θ).aestronglyMeasurable (1 + |k₀ θ|)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_kendallInfluence_le P k₀ κ θ x)

/-- The covariance under the canonical sample is the covariance under `P`. -/
theorem covariance_comp_canonSample {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    cov[f ∘ canonSample 0, g ∘ canonSample 0; canonLaw P] = cov[f, g; P] := by
  rw [← covariance_map hf.aestronglyMeasurable hg.aestronglyMeasurable
    (measurable_canonSample 0).aemeasurable, map_canonSample]

/-- The covariance kernel `(s, t) ↦ cov_P(f_s, f_t)` of Kendall's limit on `[a, b]` is positive
semidefinite. -/
theorem posSemidef_kendallCov (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] (k₀ : ℝ → ℝ)
    (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ] (a b : ℝ) (k : ℕ) (c : Fin k → Icc a b) :
    (Matrix.of fun j l => cov[kendallInfluence P k₀ κ (c j), kendallInfluence P k₀ κ (c l);
      P]).PosSemidef :=
  posSemidef_of_covariance (f := fun θ : Icc a b => kendallInfluence P k₀ κ θ)
    (fun θ => memLp_kendallInfluence P k₀ κ θ) c

/-- **The Gaussian limit of `(𝔾ₙ f_θ)`, for every law `P` on `ℝ^ι`** (van der Vaart and
Wellner (2023), p. 581, the limit `𝔾_{η₀} f_θ` of Corollary 3.13.20): for any Markov kernel `κ`
and any `k₀` bounded on `[a, b]`, with `f_θ = kendallInfluence P k₀ κ θ`, there is a tight
Borel probability measure `ν` on `ℓ^∞[a, b]` such that

* under `ν` the coordinate process is a centered Gaussian process with covariance
  `cov_P(f_s, f_t)`, i.e. every marginal `(z(θ₁), …, z(θ_k))` is
  `N(0, (cov_P(f_{θⱼ}, f_{θₗ}))_{j,l})`;
* `ν` is a Gaussian measure on `ℓ^∞[a, b]` (Lemma 3.10.8, p. 522), and the only tight Borel
  probability measure with these marginals (Lemma 1.5.3, p. 34);
* the empirical process `(𝔾ₙ f_θ)_{θ ∈ [a, b]}` of the canonical i.i.d. sample, which is a
  bounded function of `θ`, converges weakly to `ν` in `ℓ^∞[a, b]`.

No continuity of `F`, of `k₀` or of `κ` is needed: the class `{f_θ}` is Donsker for every `P`
(`isDonsker_kendallInfluence`), and the marginals of its limit are identified by the
multivariate central limit theorem and the uniqueness of weak limits. -/
theorem exists_weakConv_empProc_kendallInfluence_gaussian (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {k₀ : ℝ → ℝ} {a b M : ℝ} (hM : ∀ θ ∈ Icc a b, |k₀ θ| ≤ M)
    (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ] :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (Icc a b)) => z θ)
        (fun s t => cov[kendallInfluence P k₀ κ s, kendallInfluence P k₀ κ t; P]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => cov[kendallInfluence P k₀ κ (c j),
          kendallInfluence P k₀ κ (c l); P])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ K) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∃ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b), ∀ n ω (θ : Icc a b),
        G n ω θ = empProc P (kendallInfluence P k₀ κ θ) (fun i : Fin n => canonSample i ω)) ∧
      (∀ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b),
        (∀ n ω (θ : Icc a b), G n ω θ = empProc P (kendallInfluence P k₀ κ θ)
          (fun i : Fin n => canonSample i ω)) →
        WeakConv (fun _ : ℕ => canonLaw P) G atTop ν) := by
  have hη₀ : Measurable fun z : ι → ℝ => P.real (Iic z) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi P
  obtain ⟨hB, ν', hν', htν', hw'⟩ := isDonsker_kendallInfluence P hη₀ hM κ
  let φ : Icc a b → ↥(range fun θ : Icc a b => fun z : ι → ℝ =>
      (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) - k₀ θ * (κ θ).real (Ici z)) :=
    fun θ => ⟨_, θ, rfl⟩
  have hcont := continuous_lInfPrecomp φ
  have hw := hw'.map hcont
  set ν := ν'.map (lInfPrecomp φ) with hνdef
  have hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K := isTight_map_of_continuous htν' hcont
  have hFm : ∀ f ∈ (range fun θ : Icc a b => fun z : ι → ℝ =>
      (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) - k₀ θ * (κ θ).real (Ici z)),
      Measurable f := by
    rintro _ ⟨θ, rfl⟩
    exact measurable_kendallInfluence P k₀ κ θ
  have hf2 : ∀ f ∈ (range fun θ : Icc a b => fun z : ι → ℝ =>
      (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) - k₀ θ * (κ θ).real (Ici z)),
      MemLp f 2 P := by
    rintro _ ⟨θ, rfl⟩
    exact memLp_kendallInfluence P k₀ κ θ
  have hmarg : ∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[kendallInfluence P k₀ κ (c j),
        kendallInfluence P k₀ κ (c l); P]) := by
    intro k c
    have hcomp : coordVec c ∘ lInfPrecomp φ = coordVec (φ ∘ c) := rfl
    rw [hνdef, Measure.map_map (continuous_coordVec c).measurable hcont.measurable, hcomp,
      (hw'.map (continuous_coordVec (φ ∘ c))).unique
        (weakConv_coordVec_empProcLInfOf hB hFm hf2 (φ ∘ c))]
    congr 1
    ext j l
    simp only [empiricalCovMatrix, Matrix.of_apply]
    exact covariance_comp_canonSample P (measurable_kendallInfluence P k₀ κ (c j))
      (measurable_kendallInfluence P k₀ κ (c l))
  have hGP : IsCenteredGaussianProcess (fun θ (z : LInf (Icc a b)) => z θ)
      (fun s t => cov[kendallInfluence P k₀ κ s, kendallInfluence P k₀ κ t; P]) ν :=
    isCenteredGaussianProcess_coord_of_map_coordVec_eq
      (fun k c => posSemidef_kendallCov P k₀ κ a b k c) hmarg
  refine ⟨ν, inferInstance, hνt, hGP, hmarg, isGaussian_of_isGaussianProcess_coord
    hGP.isGaussianProcess hνt, fun ν₂ hν₂ ht₂ hm₂ =>
      measure_eq_of_map_coordVec_eq_of_isTight ht₂ hνt hm₂,
    ⟨fun n ω => lInfPrecomp φ (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)),
      fun n ω θ => rfl⟩, fun G hG => ?_⟩
  have heq : G = fun n ω => lInfPrecomp φ
      (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) := by
    funext n ω
    ext θ
    rw [hG]
    rfl
  rw [heq]
  exact hw

/-- **Corollary 3.13.20 with the limit identified** (van der Vaart and Wellner (2023), p. 581).
For an i.i.d. sample from a law `P` on `ℝ^ι` (`ι` finite) whose coordinate marginals have no
atoms, under (i) a density `k₀` of `F(X₁)` continuous at the points of `[a, b]` and (ii) a
version `κ` of the conditional law of `X₁` given `F(X₁) = s` weakly continuous at every
`s ∈ [a, b]`, there is a tight Borel probability measure `ν` on `ℓ^∞[a, b]` such that

* under `ν` the coordinate process `θ ↦ z(θ)` is a centered Gaussian process with covariance
  `cov_P(f_s, f_t)`, `f_θ = kendallInfluence P k₀ κ θ`; equivalently, the law of
  `(z(θ₁), …, z(θ_k))` is `N(0, (cov_P(f_{θⱼ}, f_{θₗ}))_{j,l})` for all `θ₁, …, θ_k`: `ν` is
  the law of `(𝔾_P f_θ)_{θ ∈ [a, b]}`;
* `ν` is a Gaussian measure on `ℓ^∞[a, b]` (Lemma 3.10.8, p. 522);
* `ν` is the only tight Borel probability measure on `ℓ^∞[a, b]` with these marginals
  (Lemma 1.5.3, p. 34);
* `(𝔾ₙ f_θ)_θ ⇝ ν` and Kendall's process `√n(𝕂ₙ − K₀) ⇝ ν` in `ℓ^∞[a, b]`.

The marginals are identified from the multivariate central limit theorem for `(𝔾ₙ f_θ)` and the
uniqueness of weak limits. Hypotheses and deviations from the book are those of
`weakConv_kendall_edf_pi` (atomless coordinate marginals beyond the book; `[a, b]` arbitrary and
`k₀` continuous only at the points of `[a, b]`, weaker than the book). Non-vacuity:
`weakConv_kendall_edf_tent_gaussian`. -/
theorem weakConv_kendall_edf_pi_gaussian (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ j t, P {x | x j = t} = 0)
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (Icc a b)) => z θ)
        (fun s t => cov[kendallInfluence P k₀ κ s, kendallInfluence P k₀ κ t; P]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => cov[kendallInfluence P k₀ κ (c j),
          kendallInfluence P k₀ κ (c l); P])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ K) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b),
        (∀ n ω (θ : Icc a b), G n ω θ = empProc P (kendallInfluence P k₀ κ θ)
          (fun i : Fin n => canonSample i ω)) →
        WeakConv (fun _ : ℕ => canonLaw P) G atTop ν) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => kendallProcess P
        (fun z => P.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
        (fun i : Fin n => canonSample i ω)) atTop ν := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuousAt_Icc hk₀K
  obtain ⟨ν, hνP, hνt, hGP, hmarg, hGa, huniq, ⟨G₀, hG₀⟩, hGν⟩ :=
    exists_weakConv_empProc_kendallInfluence_gaussian P hM κ
  obtain ⟨ν₀, hν₀, -, hGν₀, -, hK⟩ :=
    weakConv_kendall_edf_pi P hatom hk₀m hk₀0 hk₀K κ hlaw hκ
  have hνeq : ν₀ = ν := (hGν₀ G₀ hG₀).unique (hGν G₀ hG₀)
  rw [hνeq] at hK
  exact ⟨ν, hνP, hνt, hGP, hmarg, hGa, huniq, hGν, hK⟩

/-- **Corollary 3.13.20 in the book's form** (van der Vaart and Wellner (2023), p. 581): under
the hypotheses of `weakConv_kendall_edf_pi_gaussian`, Kendall's process `√n(𝕂ₙ − K₀)`
converges weakly in `ℓ^∞[a, b]` to every tight Borel law `L` under which the coordinate process
is a centered Gaussian process with covariance `cov_P(f_s, f_t)`, i.e. to the law of
`(𝔾_P f_θ)_{θ ∈ [a, b]}`, `𝔾_P` the `P`-Brownian bridge. (Such an `L` exists and is unique,
`weakConv_kendall_edf_pi_gaussian`.) Deviations from the book: those of
`weakConv_kendall_edf_pi`. Non-vacuity: `weakConv_kendall_edf_tent_gaussian` gives an `L`. -/
theorem weakConv_kendall_edf_pi_of_isCenteredGaussianProcess (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (hatom : ∀ j t, P {x | x j = t} = 0)
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) {L : Measure (LInf (Icc a b))}
    (hL : IsCenteredGaussianProcess (fun θ (z : LInf (Icc a b)) => z θ)
      (fun s t => cov[kendallInfluence P k₀ κ s, kendallInfluence P k₀ κ t; P]) L)
    (htL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L K) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => kendallProcess P
      (fun z => P.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
      (fun i : Fin n => canonSample i ω)) atTop L := by
  obtain ⟨ν, -, hνt, hGP, -, -, -, -, hK⟩ :=
    weakConv_kendall_edf_pi_gaussian P hatom hk₀m hk₀0 hk₀K κ hlaw hκ
  rwa [eq_of_isCenteredGaussianProcess_coord hL hGP htL hνt]

end Gaussian

/-! ### Non-vacuity, `d = 2` -/

section Tent

/-- **Non-vacuity of `weakConv_kendall_edf_pi_gaussian`** on `ℝ²`: for `X = (U, tent(U))`, `U`
uniform on `[0, 1]`, `tent(u) = min(2u, 2 − 2u)` (the example of `weakConv_kendall_edf_tent`:
`F(X) = min(U, 1 − U)` with density `2 · 1_{[0, 1/2]}`, conditional law
`(δ_{(s, 2s)} + δ_{(1 − s, 2s)})/2`), Kendall's process converges in `ℓ^∞[1/8, 3/8]` to a tight
law `ν` under which the coordinate process is centered Gaussian with covariance
`cov_P(f_s, f_t)`, and this kernel does not vanish identically: `cov_P(f_s, f_t) ≠ 0` for some
`s, t` (the limit is not the point mass at zero). -/
theorem weakConv_kendall_edf_tent_gaussian :
    ∃ ν : Measure (LInf (Icc (1 / 8 : ℝ) (3 / 8))), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (1 / 8 : ℝ) (3 / 8))), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (Icc (1 / 8 : ℝ) (3 / 8))) => z θ)
        (fun s t => cov[kendallInfluence tentLaw tentDensity tentKernel s,
          kendallInfluence tentLaw tentDensity tentKernel t; tentLaw]) ν ∧
      WeakConv (fun _ : ℕ => canonLaw tentLaw) (fun n ω => kendallProcess tentLaw
        (fun z => tentLaw.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω))
        (Icc (1 / 8 : ℝ) (3 / 8)) (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∃ s t : Icc (1 / 8 : ℝ) (3 / 8), cov[kendallInfluence tentLaw tentDensity tentKernel s,
        kendallInfluence tentLaw tentDensity tentKernel t; tentLaw] ≠ 0 := by
  obtain ⟨ν, hν, hνt, hGP, -, -, -, -, hK⟩ := weakConv_kendall_edf_pi_gaussian tentLaw
    (a := 1 / 8) (b := 3 / 8) tentLaw_coord_eq (measurable_const.indicator measurableSet_Icc)
    (fun s => indicator_nonneg (fun _ _ => zero_le_two) s)
    (fun s hs => continuousAt_tentDensity ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    tentKernel tentLaw_map_eq_compProd (fun s _ => isWeaklyContinuous_tentKernel s)
  refine ⟨ν, hν, hνt, hGP, hK, ?_⟩
  have hpos := weakConv_kendall_edf_tent.2 (1 / 8) ⟨le_rfl, by norm_num⟩ (3 / 8)
    ⟨by norm_num, le_rfl⟩ (by norm_num)
  set f : ℝ → (Fin 2 → ℝ) → ℝ := kendallInfluence tentLaw tentDensity tentKernel with hf
  have hv : Var[f (1 / 8) - f (3 / 8); tentLaw] = cov[f (1 / 8), f (1 / 8); tentLaw] -
      2 * cov[f (1 / 8), f (3 / 8); tentLaw] + cov[f (3 / 8), f (3 / 8); tentLaw] := by
    rw [variance_sub (memLp_kendallInfluence _ _ _ _) (memLp_kendallInfluence _ _ _ _),
      covariance_self (measurable_kendallInfluence _ _ _ _).aemeasurable,
      covariance_self (measurable_kendallInfluence _ _ _ _).aemeasurable]
  by_contra! hall
  have h1 := hall ⟨1 / 8, le_rfl, by norm_num⟩ ⟨1 / 8, le_rfl, by norm_num⟩
  have h2 := hall ⟨1 / 8, le_rfl, by norm_num⟩ ⟨3 / 8, by norm_num, le_rfl⟩
  have h3 := hall ⟨3 / 8, by norm_num, le_rfl⟩ ⟨3 / 8, by norm_num, le_rfl⟩
  simp only at h1 h2 h3
  have : Var[f (1 / 8) - f (3 / 8); tentLaw] = 0 := by rw [hv, h1, h2, h3]; ring
  exact hpos.ne' this

end Tent

end EmpiricalProcess
