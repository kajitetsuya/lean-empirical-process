/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BanachLevyUpward
import EmpiricalProcess.Probability.GeometricBorell
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.CovarianceBilinDual
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Series representation of a Gaussian measure on a separable Banach space

Let `μ` be a centered Gaussian measure on a separable real Banach space `E` (Mathlib's
`IsGaussian`: every continuous linear functional has a normal law under `μ`). There are vectors
`hⱼ ∈ E` such that for every i.i.d. `N(0, 1)` sequence `Z₀, Z₁, …` the series `∑ⱼ Zⱼ hⱼ`
converges almost surely in `E` and its sum has law `μ`. This is the series representation that
van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., use in the
proof of Proposition A.2.13 (p. 612), citing van der Vaart and van Zanten (2008), *Reproducing
kernel Hilbert spaces of Gaussian priors*, Section 4; see also Ledoux and Talagrand (1991),
*Probability in Banach Spaces*, Chapter 3, and Bogachev (1998), *Gaussian Measures*, Chapter 3
(chapter-level locators, not checked against the sources).

## Main results

* `ae_tendsto_partialSum`: on `(E, μ)` itself, with the functionals `ℓⱼ` (`dualBasis`) and
  vectors `hⱼ = ∫ ℓⱼ(x) x dμ(x)` (`seriesVec`), `x = ∑ⱼ ℓⱼ(x) hⱼ` for `μ`-almost every `x`.
* `iIndepFun_dualBasis`, `map_dualBasis`: the `ℓⱼ` are independent under `μ`, and each is
  `N(0, 1)` or almost surely `0` (in which case `hⱼ = 0`).
* `ae_exists_tendsto_seriesVec`, `map_seriesLimit_seriesVec`: **the series representation on
  the canonical space** `(ℝ^ℕ, N(0, 1)^ℕ)`: the series `∑ⱼ zⱼ hⱼ` converges for almost every `z`
  and its sum has law `μ`.
* `ae_tendsto_seriesVec_of_iIndepFun`, `map_seriesLimit_of_iIndepFun`: the same for every
  i.i.d. `N(0, 1)` sequence on any probability space; `map_add_seriesLimit_seriesVec` for a
  Gaussian `μ` with any mean (series for the centered part `centered μ`, plus the mean).
* `seriesUnitBall_subset_rkhsUnitBall`: the image of the open unit ball of `ℓ²` under the series
  map lies in the open unit ball of the reproducing kernel Hilbert space (`rkhsUnitBall`: the
  vectors `∫ f(x) x dμ(x)`, `f` in the closure of `E*` in `L²(μ)`, `‖f‖ < 1`).
* `map_seriesLimit_seriesVec_gaussianReal`: non-vacuity, `μ = N(0, 1)` on `ℝ`.

## Method

Not the book's route through the reproducing kernel Hilbert space and the Itô–Nisio theorem,
but a martingale argument. Let `sₖ` be norm-one functionals norming a dense sequence of `E`
(`normingSeq`), and let `eⱼ` be the Gram–Schmidt orthonormalisation of the `sₖ` in `L²(μ)`
(zero where `sₖ` depends linearly on the earlier ones). Each `eⱼ` is (the class of) a
functional `ℓⱼ`. The `ℓⱼ` are jointly Gaussian and uncorrelated, hence independent, and with
`ℱₙ = σ(ℓ₀, …, ℓₙ)` the residual `L − ∑_{j ≤ n} L(hⱼ) ℓⱼ` of every functional `L` is
uncorrelated with, hence independent of, `ℱₙ`. So `E[x | ℱₙ] = ∑_{j ≤ n} ℓⱼ(x) hⱼ`
(tested against all functionals). Each `sₖ` is a combination of `ℓ₀, …, ℓₖ` in `L²(μ)`, so
`E[x | ℱ_∞] = x`, and Lévy's upward theorem in `E` (`ae_tendsto_condExp_iSup`) gives
`∑_{j ≤ n} ℓⱼ(x) hⱼ → x` almost surely. Fernique's theorem (Mathlib's
`IsGaussian.memLp_two_id`) gives the integrability of `‖x‖²`.

## Deviations from the book

* **Index set and degenerate terms.** The book's `hⱼ` are an orthonormal basis of the
  reproducing kernel Hilbert space, finite or countable. Here the index set is always `ℕ`; where
  the Gram–Schmidt step produces `0`, `hⱼ = 0` and the term vanishes, so finite-rank measures
  (for example a Dirac mass at `0`) are included.
* **Separability.** `E` is second countable (separable), complete, with its Borel σ-algebra.
-/

namespace EmpiricalProcess
namespace GaussianSeries

open MeasureTheory ProbabilityTheory Filter Set Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### A norming sequence of functionals -/

section Norming

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]

/-- Functionals of norm at most one with `sₖ(dₖ) = ‖dₖ‖` for a dense sequence `dₖ` of `E`
(Hahn–Banach). They separate the points of `E` (`eq_zero_of_forall_normingSeq`). -/
noncomputable def normingSeq (k : ℕ) : StrongDual ℝ E :=
  (exists_dual_vector'' ℝ (TopologicalSpace.denseSeq E k)).choose

/-- The norming functionals have norm at most one. -/
lemma norm_normingSeq_le (k : ℕ) : ‖normingSeq E k‖ ≤ 1 :=
  (exists_dual_vector'' ℝ (TopologicalSpace.denseSeq E k)).choose_spec.1

/-- `sₖ(dₖ) = ‖dₖ‖` for the dense sequence `dₖ`. -/
lemma normingSeq_denseSeq (k : ℕ) :
    normingSeq E k (TopologicalSpace.denseSeq E k) = ‖TopologicalSpace.denseSeq E k‖ :=
  (exists_dual_vector'' ℝ (TopologicalSpace.denseSeq E k)).choose_spec.2

variable {E}

/-- The functionals `normingSeq` separate the points of `E`. -/
lemma eq_zero_of_forall_normingSeq {y : E} (h : ∀ k, normingSeq E k y = 0) : y = 0 := by
  by_contra hy
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt y
    (show 0 < ‖y‖ / 2 by positivity)
  set d := TopologicalSpace.denseSeq E k
  have h1 : ‖d‖ ≤ ‖d - y‖ := by
    have e : ‖d‖ = normingSeq E k (d - y) := by
      rw [map_sub, h k, sub_zero, normingSeq_denseSeq]
    rw [e]
    refine (le_abs_self _).trans ?_
    refine ((normingSeq E k).le_opNorm (d - y)).trans ?_
    calc ‖normingSeq E k‖ * ‖d - y‖ ≤ 1 * ‖d - y‖ := by
          gcongr; exact norm_normingSeq_le E k
      _ = ‖d - y‖ := one_mul _
  have h2 : ‖d - y‖ < ‖y‖ / 2 := by rw [← dist_eq_norm, dist_comm]; exact hk
  have : ‖y‖ ≤ ‖y - d‖ + ‖d‖ := by
    calc ‖y‖ = ‖(y - d) + d‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - d‖ + ‖d‖ := norm_add_le _ _
  rw [norm_sub_rev] at this
  linarith

end Norming

/-! ### Functionals in `L²(μ)` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

section L2

variable (μ : Measure E) [IsGaussian μ]

/-- The `L²(μ)` inner product of two functionals is `∫ L M dμ`. -/
lemma inner_toLp (L M : StrongDual ℝ E) :
    ⟪StrongDual.toLp μ 2 L, StrongDual.toLp μ 2 M⟫ = ∫ x, L x * M x ∂μ := by
  rw [← uncenteredCovarianceBilinDual_apply (IsGaussian.memLp_two_id (μ := μ))]
  rfl

variable {μ}

/-- Every functional has mean zero under a centered Gaussian `μ`. -/
lemma integral_dual_of_centered (hμ : ∫ x, x ∂μ = 0) (L : StrongDual ℝ E) :
    ∫ x, L x ∂μ = 0 := by
  rw [IsGaussian.integral_dual L, hμ, map_zero]

/-- Under a centered Gaussian `μ`, `Cov(L, M)` is the `L²(μ)` inner product. -/
lemma covariance_dual_of_centered (hμ : ∫ x, x ∂μ = 0) (L M : StrongDual ℝ E) :
    cov[L, M; μ] = ⟪StrongDual.toLp μ 2 L, StrongDual.toLp μ 2 M⟫ := by
  rw [inner_toLp, covariance]
  simp only [integral_dual_of_centered hμ, sub_zero]

/-- Under a centered Gaussian `μ`, `Var(L)` is the squared `L²(μ)` norm. -/
lemma variance_dual_of_centered (hμ : ∫ x, x ∂μ = 0) (L : StrongDual ℝ E) :
    Var[L; μ] = ‖StrongDual.toLp μ 2 L‖ ^ 2 := by
  rw [← covariance_self (by fun_prop), covariance_dual_of_centered hμ, real_inner_self_eq_norm_sq]

/-- Under a centered Gaussian `μ`, the law of `L` is `N(0, ‖L‖²_{L²(μ)})`. -/
lemma map_dual_of_centered (hμ : ∫ x, x ∂μ = 0) (L : StrongDual ℝ E) :
    μ.map L = gaussianReal 0 (‖StrongDual.toLp μ 2 L‖ ^ 2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal L, integral_dual_of_centered hμ,
    variance_dual_of_centered hμ]

/-- Functionals with the same class in `L²(μ)` agree `μ`-almost everywhere. -/
lemma ae_eq_of_toLp_eq {L M : StrongDual ℝ E}
    (h : StrongDual.toLp μ 2 L = StrongDual.toLp μ 2 M) : (L : E → ℝ) =ᵐ[μ] M := by
  rw [StrongDual.toLp_apply IsGaussian.memLp_two_id, StrongDual.toLp_apply
    IsGaussian.memLp_two_id, MemLp.toLp_eq_toLp_iff] at h
  exact h

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Every family of continuous linear functionals is a Gaussian process under `μ`. -/
lemma isGaussianProcess_dual {ι : Type*} (M : ι → StrongDual ℝ E) :
    IsGaussianProcess (fun i x => M i x) μ := by
  refine ⟨fun I => ?_⟩
  have h := (IsGaussian.hasGaussianLaw_id (μ := μ)).map (ContinuousLinearMap.pi fun i : I => M i)
  convert h using 1
  funext x
  rfl

end L2

/-! ### The orthonormal sequence and the coefficient vectors -/

section Construction

variable (μ : Measure E) [IsGaussian μ]

/-- The norming functionals `sₖ` as elements of `L²(μ)`. -/
noncomputable abbrev normingL2 (k : ℕ) : Lp ℝ 2 μ := StrongDual.toLp μ 2 (normingSeq E k)

/-- The Gram–Schmidt orthonormalisation `eⱼ` of the norming functionals in `L²(μ)`. Each `eⱼ`
is a unit vector or `0`. -/
noncomputable def orthoSeq (j : ℕ) : Lp ℝ 2 μ := gramSchmidtNormed ℝ (normingL2 μ) j

omit [CompleteSpace E] [IsGaussian μ] in
/-- `eⱼ` is the class of a combination of `s₀, …, sⱼ`. -/
lemma orthoSeq_mem_span (j : ℕ) :
    orthoSeq μ j ∈ (Submodule.span ℝ (normingSeq E '' Iic j)).map
      (StrongDual.toLp μ 2 : StrongDual ℝ E →L[ℝ] Lp ℝ 2 μ).toLinearMap := by
  rw [← Submodule.span_image, ← Set.image_comp]
  change orthoSeq μ j ∈ Submodule.span ℝ (normingL2 μ '' Iic j)
  rw [← span_gramSchmidt_Iic ℝ, ← span_gramSchmidtNormed]
  exact Submodule.subset_span (mem_image_of_mem _ (Set.mem_Iic.2 le_rfl))

/-- A continuous linear functional `ℓⱼ` whose class in `L²(μ)` is `eⱼ` (`orthoSeq`). -/
noncomputable def dualBasis (j : ℕ) : StrongDual ℝ E :=
  (Submodule.mem_map.1 (orthoSeq_mem_span μ j)).choose

omit [CompleteSpace E] [IsGaussian μ] in
/-- The class of `ℓⱼ` in `L²(μ)` is `eⱼ`. -/
lemma toLp_dualBasis (j : ℕ) : StrongDual.toLp μ 2 (dualBasis μ j) = orthoSeq μ j :=
  (Submodule.mem_map.1 (orthoSeq_mem_span μ j)).choose_spec.2

omit [CompleteSpace E] [IsGaussian μ] in
/-- The `eⱼ` are pairwise orthogonal in `L²(μ)`. -/
lemma inner_orthoSeq_of_ne {i j : ℕ} (hij : i ≠ j) : ⟪orthoSeq μ i, orthoSeq μ j⟫ = 0 := by
  simp [orthoSeq, gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
    gramSchmidt_orthogonal ℝ (normingL2 μ) hij]

omit [CompleteSpace E] [IsGaussian μ] in
/-- Each `eⱼ` is `0` or a unit vector. -/
lemma orthoSeq_eq_zero_or_norm_eq_one (j : ℕ) : orthoSeq μ j = 0 ∨ ‖orthoSeq μ j‖ = 1 := by
  by_cases h : orthoSeq μ j = 0
  · exact Or.inl h
  · exact Or.inr (gramSchmidtNormed_unit_length' h)

omit [CompleteSpace E] [IsGaussian μ] in
/-- Each norming functional `sₖ` is, in `L²(μ)`, a combination of `ℓ₀, …, ℓₖ`. -/
lemma exists_mem_span_dualBasis (k : ℕ) :
    ∃ M ∈ Submodule.span ℝ (dualBasis μ '' Iic k),
      StrongDual.toLp μ 2 M = StrongDual.toLp μ 2 (normingSeq E k) := by
  have h : normingL2 μ k ∈ Submodule.span ℝ (orthoSeq μ '' Iic k) := by
    unfold orthoSeq
    rw [span_gramSchmidtNormed, span_gramSchmidt_Iic ℝ]
    exact Submodule.subset_span (mem_image_of_mem _ (Set.mem_Iic.2 le_rfl))
  have e : orthoSeq μ '' Iic k =
      (StrongDual.toLp μ 2 : StrongDual ℝ E →L[ℝ] Lp ℝ 2 μ).toLinearMap ''
        (dualBasis μ '' Iic k) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun j _ => ?_
    exact (toLp_dualBasis μ j).symm
  rw [e, Submodule.span_image] at h
  obtain ⟨M, hM, hMe⟩ := Submodule.mem_map.1 h
  exact ⟨M, hM, hMe⟩

/-- `x ↦ L(x) x` is Bochner integrable under a Gaussian `μ`. -/
lemma integrable_dual_smul (L : StrongDual ℝ E) : Integrable (fun x => L x • x) μ := by
  have h2 : Integrable (fun x : E => ‖x‖ ^ 2) μ := by
    have := (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (by norm_num)
    simpa using this
  refine (h2.const_mul ‖L‖).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((L.le_opNorm x).trans_eq' (Real.norm_eq_abs _).symm)
    (norm_nonneg x)

/-- The coefficient vectors `hⱼ = ∫ ℓⱼ(x) x dμ(x)`. -/
noncomputable def seriesVec (j : ℕ) : E := ∫ x, dualBasis μ j x • x ∂μ

/-- `L(hⱼ) = ⟨L, eⱼ⟩_{L²(μ)}`. -/
lemma apply_seriesVec (L : StrongDual ℝ E) (j : ℕ) :
    L (seriesVec μ j) = ⟪StrongDual.toLp μ 2 L, orthoSeq μ j⟫ := by
  rw [seriesVec, ← toLp_dualBasis, inner_toLp, ← L.integral_comp_comm (integrable_dual_smul μ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

/-- `hⱼ = 0` when `eⱼ = 0`. -/
lemma seriesVec_eq_zero_of_orthoSeq_eq_zero {j : ℕ} (h : orthoSeq μ j = 0) :
    seriesVec μ j = 0 := by
  have hz : StrongDual.toLp μ 2 (dualBasis μ j) = StrongDual.toLp μ 2 0 := by
    rw [toLp_dualBasis, h, map_zero]
  have hae := ae_eq_of_toLp_eq hz
  rw [seriesVec, integral_congr_ae (hae.mono fun x hx => by rw [hx])]
  simp

/-- The partial sums `Sₙ(x) = ∑_{j ≤ n} ℓⱼ(x) hⱼ`. -/
noncomputable def partialSum (n : ℕ) (x : E) : E :=
  ∑ j ∈ Finset.range (n + 1), dualBasis μ j x • seriesVec μ j

/-- The filtration `ℱₙ = σ(ℓ₀, …, ℓₙ)`. -/
noncomputable def dualFiltration : Filtration ℕ ‹MeasurableSpace E› :=
  Filtration.natural (fun j (x : E) => dualBasis μ j x)
    fun j => (dualBasis μ j).continuous.stronglyMeasurable

omit [CompleteSpace E] [IsGaussian μ] in
/-- `ℓⱼ` is `ℱₙ`-measurable for `j ≤ n`. -/
lemma stronglyMeasurable_dualBasis {j n : ℕ} (hjn : j ≤ n) :
    StronglyMeasurable[dualFiltration μ n] (dualBasis μ j : E → ℝ) :=
  (Filtration.stronglyAdapted_natural (u := fun j (x : E) => dualBasis μ j x)
    (fun j => (dualBasis μ j).continuous.stronglyMeasurable) j).mono
    ((dualFiltration μ).mono hjn)

omit [CompleteSpace E] [IsGaussian μ] in
/-- Combinations of `ℓ₀, …, ℓₙ` are `ℱₙ`-measurable. -/
lemma stronglyMeasurable_of_mem_span {n : ℕ} {M : StrongDual ℝ E}
    (hM : M ∈ Submodule.span ℝ (dualBasis μ '' Iic n)) :
    StronglyMeasurable[dualFiltration μ n] (M : E → ℝ) := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact stronglyMeasurable_dualBasis μ hj
  | zero => exact stronglyMeasurable_const
  | add x y _ _ hx hy =>
    exact hx.add hy
  | smul a x _ hx =>
    exact hx.const_smul a

end Construction

/-! ### Conditional expectations and almost sure convergence -/

section Convergence

variable {μ : Measure E} [IsGaussian μ]

/-- The residual `L − ∑_{j ≤ n} L(hⱼ) ℓⱼ` is orthogonal to `e₀, …, eₙ` in `L²(μ)`. -/
lemma inner_toLp_residual (L : StrongDual ℝ E) (n : ℕ) {t : ℕ} (ht : t ≤ n) :
    ⟪StrongDual.toLp μ 2 (L - ∑ j ∈ Finset.range (n + 1), L (seriesVec μ j) • dualBasis μ j),
      orthoSeq μ t⟫ = 0 := by
  simp only [map_sub, map_sum, map_smul, toLp_dualBasis, inner_sub_left, sum_inner,
    real_inner_smul_left]
  rw [Finset.sum_eq_single t (fun j _ hjt => by rw [inner_orthoSeq_of_ne μ hjt, mul_zero])
    (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le ht)) h), apply_seriesVec]
  rcases orthoSeq_eq_zero_or_norm_eq_one μ t with h | h
  · simp [h]
  · rw [real_inner_self_eq_norm_sq, h]; ring

/-- **Gaussian conditional expectation.** For centered `μ`, every functional `L` and every `n`,
`E[L | ℱₙ] = ∑_{j ≤ n} L(hⱼ) ℓⱼ` almost surely. -/
lemma condExp_dual (hμ : ∫ x, x ∂μ = 0) (L : StrongDual ℝ E) (n : ℕ) :
    μ[(L : E → ℝ) | dualFiltration μ n] =ᵐ[μ]
      fun x => ∑ j ∈ Finset.range (n + 1), L (seriesVec μ j) * dualBasis μ j x := by
  set R := L - ∑ j ∈ Finset.range (n + 1), L (seriesVec μ j) • dualBasis μ j with hR
  set g : E → ℝ := fun x => ∑ j ∈ Finset.range (n + 1), L (seriesVec μ j) * dualBasis μ j x
  have hL : (L : E → ℝ) = (R : E → ℝ) + g := by
    funext x
    simp [R, g]
  -- independence of `R` and `ℱₙ`
  have hindep : Indep (MeasurableSpace.comap (R : E → ℝ) inferInstance)
      (dualFiltration μ n) μ := by
    set M : Unit ⊕ Set.Iic n → StrongDual ℝ E := Sum.elim (fun _ => R) fun t => dualBasis μ t
    have hGP : IsGaussianProcess (Sum.elim (fun _ : Unit => (R : E → ℝ))
        fun t : Set.Iic n => (dualBasis μ t : E → ℝ)) μ := by
      have h := isGaussianProcess_dual (μ := μ) M
      convert h using 1
      funext i
      cases i <;> rfl
    have hI := hGP.indepFun_of_covariance_eq_zero (fun _ => R.continuous.aemeasurable)
      (fun t => (dualBasis μ t).continuous.aemeasurable) fun _ t => by
        rw [covariance_dual_of_centered hμ, toLp_dualBasis]
        exact inner_toLp_residual L n t.2
    rw [IndepFun_iff_Indep] at hI
    have hF : (dualFiltration μ n : MeasurableSpace E) = MeasurableSpace.comap
        (fun x (t : Set.Iic n) => dualBasis μ t x) inferInstance :=
      Filtration.natural_eq_comap _ _ n
    rw [hF]
    refine indep_of_indep_of_le_left hI ?_
    have e : (R : E → ℝ) = (fun f : Unit → ℝ => f ()) ∘ fun x (_ : Unit) => R x := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
  have hRce : μ[(R : E → ℝ) | dualFiltration μ n] =ᵐ[μ] 0 := by
    have := condExp_indep_eq R.continuous.measurable.comap_le ((dualFiltration μ).le n)
      (comap_measurable (R : E → ℝ)).stronglyMeasurable hindep
    rw [integral_dual_of_centered hμ] at this
    exact this
  have hgm : StronglyMeasurable[dualFiltration μ n] g := by
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
    exact (stronglyMeasurable_dualBasis μ
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).const_mul _
  have hgi : Integrable g μ :=
    integrable_finsetSum _ fun j _ => (IsGaussian.integrable_dual μ _).const_mul _
  rw [hL]
  refine (condExp_add (IsGaussian.integrable_dual μ R) hgi _).trans ?_
  rw [condExp_of_stronglyMeasurable ((dualFiltration μ).le n) hgm hgi]
  filter_upwards [hRce] with x hx
  simp [hx]

/-- `E[x | ℱₙ] = Sₙ(x)` almost surely, for centered `μ`. -/
lemma condExp_id_eq_partialSum (hμ : ∫ x, x ∂μ = 0) (n : ℕ) :
    μ[id | dualFiltration μ n] =ᵐ[μ] partialSum μ n := by
  have hid : Integrable (id : E → E) μ := IsGaussian.integrable_id
  have h : μ[id | dualFiltration μ n] - partialSum μ n =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_dual ℝ fun L => ?_
    filter_upwards [L.comp_condExp_comm (m := dualFiltration μ n) hid, condExp_dual hμ L n]
      with x h1 h2
    simp only [Function.comp_apply, Pi.sub_apply, map_sub, Pi.zero_apply] at h1 ⊢
    rw [h1]
    change μ[(L : E → ℝ) | dualFiltration μ n] x - _ = 0
    rw [h2, partialSum, map_sum]
    simp [mul_comm]
  filter_upwards [h] with x hx
  exact sub_eq_zero.1 hx

/-- `E[x | ℱ_∞] = x` almost surely: each norming functional is `ℱ_∞`-measurable modulo `μ`. -/
lemma condExp_id_iSup :
    μ[id | ⨆ n, dualFiltration μ n] =ᵐ[μ] id := by
  have hle : (⨆ n, dualFiltration μ n) ≤ ‹MeasurableSpace E› :=
    iSup_le fun n => (dualFiltration μ).le n
  have hid : Integrable (id : E → E) μ := IsGaussian.integrable_id
  have hk : ∀ k, (normingSeq E k : E → ℝ) ∘ μ[id | ⨆ n, dualFiltration μ n] =ᵐ[μ]
      (normingSeq E k : E → ℝ) := by
    intro k
    obtain ⟨M, hM, hMe⟩ := exists_mem_span_dualBasis μ k
    have hae : (normingSeq E k : E → ℝ) =ᵐ[μ] M := (ae_eq_of_toLp_eq hMe).symm
    have hmeas : AEStronglyMeasurable[⨆ n, dualFiltration μ n] (normingSeq E k : E → ℝ) μ :=
      ⟨M, (stronglyMeasurable_of_mem_span μ hM).mono
        (le_iSup (fun n => (dualFiltration μ n : MeasurableSpace E)) k), hae⟩
    refine ((normingSeq E k).comp_condExp_comm hid).trans ?_
    exact condExp_of_aestronglyMeasurable' hle hmeas (IsGaussian.integrable_dual μ _)
  filter_upwards [ae_all_iff.2 hk] with x hx
  refine sub_eq_zero.1 (eq_zero_of_forall_normingSeq fun k => ?_)
  rw [map_sub, sub_eq_zero]
  exact hx k

/-- **The series representation on `(E, μ)`.** For a centered Gaussian measure `μ` on a separable
Banach space, `∑_{j ≤ n} ℓⱼ(x) hⱼ → x` for `μ`-almost every `x`. -/
theorem ae_tendsto_partialSum (hμ : ∫ x, x ∂μ = 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n => partialSum μ n x) atTop (𝓝 x) := by
  filter_upwards [ae_tendsto_condExp_iSup (dualFiltration μ) (id : E → E), condExp_id_iSup,
    ae_all_iff.2 fun n => condExp_id_eq_partialSum hμ n] with x h1 h2 h3
  simp only [h2, h3, id] at h1
  exact h1

end Convergence

/-! ### Independence and laws of the coordinates -/

section Laws

variable {μ : Measure E} [IsGaussian μ]

/-- The functionals `ℓⱼ` are independent under a centered Gaussian `μ`. -/
theorem iIndepFun_dualBasis (hμ : ∫ x, x ∂μ = 0) :
    iIndepFun (fun j (x : E) => dualBasis μ j x) μ := by
  have hGP := isGaussianProcess_dual (μ := μ) (ι := (t : ℕ) × (fun _ : ℕ => Unit) t)
    (fun p => dualBasis μ p.1)
  have hcov : ∀ i j : ℕ, i ≠ j → ∀ (_ : Unit) (_ : Unit),
      cov[(dualBasis μ i : E → ℝ), (dualBasis μ j : E → ℝ); μ] = 0 := by
    intro i j hij _ _
    rw [covariance_dual_of_centered hμ, toLp_dualBasis, toLp_dualBasis]
    exact inner_orthoSeq_of_ne μ hij
  have h := @IsGaussianProcess.iIndepFun_of_covariance_eq_zero ℕ E _ μ (fun _ => Unit)
    (fun j _ (x : E) => dualBasis μ j x) hGP
    (fun j _ => (dualBasis μ j).continuous.aemeasurable) hcov
  exact h.comp (fun _ f => f ()) fun _ => measurable_pi_apply ()

/-- The law of `ℓⱼ` under a centered Gaussian `μ` is `N(0, ‖eⱼ‖²)`, with `‖eⱼ‖ ∈ {0, 1}`. -/
theorem map_dualBasis (hμ : ∫ x, x ∂μ = 0) (j : ℕ) :
    μ.map (dualBasis μ j) = gaussianReal 0 (‖orthoSeq μ j‖ ^ 2).toNNReal := by
  rw [map_dual_of_centered hμ, toLp_dualBasis]

/-- `‖eⱼ‖ hⱼ = hⱼ`, since `hⱼ = 0` when `eⱼ = 0`. -/
lemma norm_orthoSeq_smul_seriesVec (j : ℕ) :
    ‖orthoSeq μ j‖ • seriesVec μ j = seriesVec μ j := by
  rcases orthoSeq_eq_zero_or_norm_eq_one μ j with h | h
  · rw [seriesVec_eq_zero_of_orthoSeq_eq_zero μ h, smul_zero]
  · rw [h, one_smul]

/-- The joint law of `(ℓⱼ)ⱼ` under a centered Gaussian `μ` is the image of `N(0, 1)^ℕ` under
`z ↦ (‖eⱼ‖ zⱼ)ⱼ`. -/
theorem map_dualBasis_seq (hμ : ∫ x, x ∂μ = 0) :
    μ.map (fun x j => dualBasis μ j x) =
      GeometricBorell.gaussianSeq.map fun z j => ‖orthoSeq μ j‖ * z j := by
  have hpi : (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
      (fun z j => ‖orthoSeq μ j‖ * z j) =
        Measure.infinitePi fun j => (gaussianReal 0 1).map fun r => ‖orthoSeq μ j‖ * r :=
    Measure.infinitePi_map_pi _ fun j => measurable_const.mul measurable_id
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun j => (dualBasis μ j).continuous.measurable)).1 (iIndepFun_dualBasis hμ),
    GeometricBorell.gaussianSeq, hpi]
  congr 1
  funext j
  rw [map_dualBasis hμ, gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp

end Laws

/-! ### The series representation -/

section Representation

variable {μ : Measure E} [IsGaussian μ]

/-- The sum `∑ⱼ zⱼ hⱼ` of a series in a normed space, as the limit of the partial sums
`∑_{j < n} zⱼ hⱼ` (`limUnder`; an arbitrary point if the series diverges). -/
noncomputable def seriesLimit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : ℕ → V) (z : ℕ → ℝ) : V :=
  limUnder atTop fun n => ∑ j ∈ Finset.range n, z j • h j

omit [SecondCountableTopology E] in
/-- The series sum `z ↦ ∑ⱼ zⱼ hⱼ` is measurable. -/
lemma measurable_seriesLimit (h : ℕ → E) : Measurable (seriesLimit h) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n (z : ℕ → ℝ) => ∑ j ∈ Finset.range n, z j • h j)
    fun n => (GeometricBorell.continuous_partialSum h n).stronglyMeasurable).measurable

omit [CompleteSpace E] [IsGaussian μ] in
/-- `Sₙ(x)` as a partial sum of the series with coefficients `(ℓⱼ(x))ⱼ`. -/
lemma partialSum_eq (n : ℕ) (x : E) :
    partialSum μ n x = ∑ j ∈ Finset.range (n + 1), (fun j => dualBasis μ j x) j • seriesVec μ j :=
  rfl

/-- Scaling the coefficients by `‖eⱼ‖` does not change the partial sums. -/
lemma sum_smul_norm_orthoSeq (n : ℕ) (z : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, (‖orthoSeq μ j‖ * z j) • seriesVec μ j =
      ∑ j ∈ Finset.range n, z j • seriesVec μ j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, mul_smul, norm_orthoSeq_smul_seriesVec]

/-- **The series representation of a centered Gaussian measure, canonical space** (van der Vaart
and Wellner (2023), proof of Proposition A.2.13, p. 612, citing van der Vaart and van Zanten
(2008), Section 4). For a centered Gaussian measure `μ` on a separable real Banach space, the
series `∑ⱼ zⱼ hⱼ` (`hⱼ = seriesVec μ j`) converges for `N(0, 1)^ℕ`-almost every `z`. -/
theorem ae_exists_tendsto_seriesVec (hμ : ∫ x, x ∂μ = 0) :
    ∀ᵐ z ∂GeometricBorell.gaussianSeq, ∃ y,
      Tendsto (fun n => ∑ j ∈ Finset.range n, z j • seriesVec μ j) atTop (𝓝 y) := by
  set C := {z : ℕ → ℝ | ∃ y,
    Tendsto (fun n => ∑ j ∈ Finset.range n, z j • seriesVec μ j) atTop (𝓝 y)}
  have hC : MeasurableSet C := GeometricBorell.measurableSet_setOf_exists_tendsto_partialSum _
  have hΦ : Measurable fun (x : E) j => dualBasis μ j x :=
    measurable_pi_iff.2 fun j => (dualBasis μ j).continuous.measurable
  have hD : Measurable fun (z : ℕ → ℝ) j => ‖orthoSeq μ j‖ * z j :=
    measurable_pi_iff.2 fun j => measurable_const.mul (measurable_pi_apply j)
  have h1 : ∀ᵐ z ∂μ.map (fun (x : E) j => dualBasis μ j x), z ∈ C := by
    refine (ae_map_iff hΦ.aemeasurable hC).2 ?_
    filter_upwards [ae_tendsto_partialSum hμ] with x hx
    refine ⟨x, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
    simpa only [partialSum_eq] using hx
  rw [map_dualBasis_seq hμ] at h1
  filter_upwards [(ae_map_iff hD.aemeasurable hC).1 h1] with z hz
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, by simpa only [sum_smul_norm_orthoSeq] using hy⟩

/-- **The series representation of a centered Gaussian measure, canonical space** (van der Vaart
and Wellner (2023), proof of Proposition A.2.13, p. 612). For a centered Gaussian measure `μ` on a
separable real Banach space, the sum of the series `∑ⱼ zⱼ hⱼ` under `z ∼ N(0, 1)^ℕ` has law `μ`.
Convergence holds almost surely by `ae_exists_tendsto_seriesVec`. -/
theorem map_seriesLimit_seriesVec (hμ : ∫ x, x ∂μ = 0) :
    GeometricBorell.gaussianSeq.map (seriesLimit (seriesVec μ)) = μ := by
  have hΦ : Measurable fun (x : E) j => dualBasis μ j x :=
    measurable_pi_iff.2 fun j => (dualBasis μ j).continuous.measurable
  have hD : Measurable fun (z : ℕ → ℝ) j => ‖orthoSeq μ j‖ * z j :=
    measurable_pi_iff.2 fun j => measurable_const.mul (measurable_pi_apply j)
  have hY := measurable_seriesLimit (seriesVec μ)
  have hYD : seriesLimit (seriesVec μ) ∘ (fun (z : ℕ → ℝ) j => ‖orthoSeq μ j‖ * z j) =
      seriesLimit (seriesVec μ) := by
    funext z
    simp only [Function.comp_apply, seriesLimit, sum_smul_norm_orthoSeq]
  have hYΦ : seriesLimit (seriesVec μ) ∘ (fun (x : E) j => dualBasis μ j x) =ᵐ[μ] id := by
    filter_upwards [ae_tendsto_partialSum hμ] with x hx
    have hx' : Tendsto (fun n => ∑ j ∈ Finset.range n, dualBasis μ j x • seriesVec μ j) atTop
        (𝓝 x) := (tendsto_add_atTop_iff_nat 1).1 (by simpa only [partialSum_eq] using hx)
    exact hx'.limUnder_eq
  calc GeometricBorell.gaussianSeq.map (seriesLimit (seriesVec μ))
      = (GeometricBorell.gaussianSeq.map fun z j => ‖orthoSeq μ j‖ * z j).map
          (seriesLimit (seriesVec μ)) := by rw [Measure.map_map hY hD, hYD]
    _ = (μ.map fun (x : E) j => dualBasis μ j x).map (seriesLimit (seriesVec μ)) := by
          rw [map_dualBasis_seq hμ]
    _ = μ := by rw [Measure.map_map hY hΦ, Measure.map_congr hYΦ, Measure.map_id]

/-- **The series representation of a centered Gaussian measure** (van der Vaart and Wellner
(2023), proof of Proposition A.2.13, p. 612, citing van der Vaart and van Zanten (2008),
Section 4). Let `μ` be a centered Gaussian measure on a separable real Banach space and let
`Z₀, Z₁, …` be i.i.d. `N(0, 1)` on any probability space. Then `∑ⱼ Zⱼ hⱼ` converges almost
surely, `hⱼ = seriesVec μ j`, to `X = seriesLimit (seriesVec μ) Z`. -/
theorem ae_tendsto_seriesVec_of_iIndepFun (hμ : ∫ x, x ∂μ = 0) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j, P.map (Z j) = gaussianReal 0 1) (hind : iIndepFun Z P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ j ∈ Finset.range n, Z j ω • seriesVec μ j) atTop
      (𝓝 (seriesLimit (seriesVec μ) fun j => Z j ω)) := by
  have hΨ : Measurable fun ω j => Z j ω := measurable_pi_iff.2 hZm
  have hlaw : P.map (fun ω j => Z j ω) = GeometricBorell.gaussianSeq := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hZm).1 hind]
    simp_rw [hZ]
  have hC := GeometricBorell.measurableSet_setOf_exists_tendsto_partialSum (seriesVec μ)
  have h := ae_exists_tendsto_seriesVec hμ
  rw [← hlaw] at h
  filter_upwards [(ae_map_iff hΨ.aemeasurable hC).1 h] with ω hω
  obtain ⟨y, hy⟩ := hω
  rw [seriesLimit, hy.limUnder_eq]
  exact hy

/-- **The series representation of a centered Gaussian measure: the law.** In the setting of
`ae_tendsto_seriesVec_of_iIndepFun`, the sum `X = ∑ⱼ Zⱼ hⱼ` has law `μ`. -/
theorem map_seriesLimit_of_iIndepFun (hμ : ∫ x, x ∂μ = 0) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j, P.map (Z j) = gaussianReal 0 1) (hind : iIndepFun Z P) :
    P.map (fun ω => seriesLimit (seriesVec μ) fun j => Z j ω) = μ := by
  have hΨ : Measurable fun ω j => Z j ω := measurable_pi_iff.2 hZm
  have hlaw : P.map (fun ω j => Z j ω) = GeometricBorell.gaussianSeq := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hZm).1 hind]
    simp_rw [hZ]
  calc P.map (fun ω => seriesLimit (seriesVec μ) fun j => Z j ω)
      = (P.map fun ω j => Z j ω).map (seriesLimit (seriesVec μ)) :=
        (Measure.map_map (measurable_seriesLimit _) hΨ).symm
    _ = μ := by rw [hlaw, map_seriesLimit_seriesVec hμ]

end Representation

/-! ### Non-centered measures and the canonical coordinates -/

section NonCentred

/-- The coordinates of `ℝ^ℕ` are i.i.d. `N(0, 1)` under `N(0, 1)^ℕ`. -/
lemma iIndepFun_coord_gaussianSeq :
    iIndepFun (fun j (z : ℕ → ℝ) => z j) GeometricBorell.gaussianSeq :=
  iIndepFun_infinitePi (X := fun _ (r : ℝ) => r) fun _ => measurable_id

/-- Each coordinate of `ℝ^ℕ` has law `N(0, 1)` under `N(0, 1)^ℕ`. -/
lemma map_coord_gaussianSeq (j : ℕ) :
    GeometricBorell.gaussianSeq.map (fun z : ℕ → ℝ => z j) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ j

variable (μ : Measure E) [IsGaussian μ]

/-- The centered version `μ(· + m)` of a Gaussian measure `μ` with mean `m = ∫ x dμ(x)`. -/
noncomputable abbrev centered : Measure E := μ.map fun x => x - ∫ y, y ∂μ

/-- The centered version of `μ` has mean zero. -/
lemma integral_centered : ∫ x, x ∂centered μ = 0 := by
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_sub (IsGaussian.integrable_fun_id (μ := μ)) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

omit [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] [IsGaussian μ] in
/-- A centered `μ` is its own centered version. -/
lemma centered_eq_self (hμ : ∫ x, x ∂μ = 0) : centered μ = μ := by
  simp [centered, hμ]

omit [CompleteSpace E] [SecondCountableTopology E] [IsGaussian μ] in
/-- Translating the centered version by the mean recovers `μ`. -/
lemma map_add_centered : (centered μ).map (fun x => ∫ y, y ∂μ + x) = μ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  funext x
  simp

/-- **The series representation of a Gaussian measure with any mean, canonical space.** For a
Gaussian measure `μ` on a separable real Banach space with mean `m = ∫ x dμ(x)`, and
`hⱼ = seriesVec (centered μ) j`, the series `m + ∑ⱼ zⱼ hⱼ` converges for `N(0, 1)^ℕ`-almost every
`z` (by `ae_exists_tendsto_seriesVec`) and its sum has law `μ`. -/
theorem map_add_seriesLimit_seriesVec :
    GeometricBorell.gaussianSeq.map
      (fun z => ∫ y, y ∂μ + seriesLimit (seriesVec (centered μ)) z) = μ := by
  calc GeometricBorell.gaussianSeq.map
        (fun z => ∫ y, y ∂μ + seriesLimit (seriesVec (centered μ)) z)
      = (GeometricBorell.gaussianSeq.map (seriesLimit (seriesVec (centered μ)))).map
          (fun x => ∫ y, y ∂μ + x) :=
        (Measure.map_map (by fun_prop) (measurable_seriesLimit _)).symm
    _ = μ := by rw [map_seriesLimit_seriesVec (integral_centered μ), map_add_centered]

end NonCentred

/-! ### The reproducing kernel Hilbert space -/

section RKHS

variable (μ : Measure E) [IsGaussian μ]

/-- The closure of the dual `E*` in `L²(μ)`. -/
noncomputable def dualClosure : Submodule ℝ (Lp ℝ 2 μ) :=
  (LinearMap.range
    (StrongDual.toLp μ 2 : StrongDual ℝ E →L[ℝ] Lp ℝ 2 μ).toLinearMap).topologicalClosure

/-- The open unit ball of the reproducing kernel Hilbert space of a Gaussian measure `μ`
(van der Vaart and Wellner (2023), p. 612): the vectors `∫ f(x) x dμ(x)` with `f` in the closure
of `E*` in `L²(μ)` and `‖f‖_{L²(μ)} < 1`. For centered `μ` this is the image of the open unit
ball under the isometry `f ↦ E[f(X) X]` from the closure of `E*` onto the reproducing kernel
Hilbert space. -/
def rkhsUnitBall : Set E :=
  {y | ∃ f ∈ dualClosure μ, ‖f‖ < 1 ∧ ∫ x, f x • x ∂μ = y}

variable {μ}

omit [CompleteSpace E] [IsGaussian μ] in
/-- Bessel-type bound `‖∑ αⱼ eⱼ‖² ≤ ∑ αⱼ²` for the orthogonal `eⱼ`. -/
lemma norm_sum_orthoSeq_sq_le (s : Finset ℕ) (α : ℕ → ℝ) :
    ‖∑ j ∈ s, α j • orthoSeq μ j‖ ^ 2 ≤ ∑ j ∈ s, α j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hji => by
    rw [real_inner_smul_left, real_inner_smul_right, inner_orthoSeq_of_ne μ hji.symm,
      mul_zero, mul_zero]) (fun h => absurd hi h), real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have h1 : ‖orthoSeq μ i‖ ^ 2 ≤ 1 := by
    rcases orthoSeq_eq_zero_or_norm_eq_one μ i with h | h <;> simp [h]
  nlinarith [sq_nonneg (α i)]

/-- `x ↦ f(x) x` is Bochner integrable for `f ∈ L²(μ)`. -/
lemma integrable_Lp_smul (f : Lp ℝ 2 μ) : Integrable (fun x => f x • x) μ := by
  have hf2 : Integrable (fun x => f x ^ 2) μ := (Lp.memLp f).integrable_sq
  have h2 : Integrable (fun x : E => ‖x‖ ^ 2) μ := by
    have := (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (by norm_num)
    simpa using this
  refine ((hf2.add h2).div_const 2).mono'
    ((Lp.aestronglyMeasurable f).smul aestronglyMeasurable_id) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have := two_mul_le_add_sq |f x| ‖x‖
  rw [sq_abs] at this
  simp only [Pi.add_apply]
  linarith

/-- `L(∫ f(x) x dμ) = ⟨L, f⟩_{L²(μ)}`. -/
lemma apply_integral_Lp_smul (f : Lp ℝ 2 μ) (L : StrongDual ℝ E) :
    L (∫ x, f x • x ∂μ) = ⟪StrongDual.toLp μ 2 L, f⟫ := by
  rw [← L.integral_comp_comm (integrable_Lp_smul f), StrongDual.toLp_apply
    IsGaussian.memLp_two_id, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (IsGaussian.memLp_two_id.continuousLinearMap_comp L)]
    with x hx
  simp only [id_eq] at hx
  rw [hx, map_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial]

/-- **The series ball lies in the reproducing kernel Hilbert space ball.** For a Gaussian `μ` on a
separable Banach space, the image of the open unit ball of `ℓ²` under the series map
`α ↦ ∑ⱼ αⱼ hⱼ` of the representation `hⱼ = seriesVec μ j` (`GeometricBorell.seriesUnitBall`) is
contained in the open unit ball `rkhsUnitBall μ` of the reproducing kernel Hilbert space. -/
theorem seriesUnitBall_subset_rkhsUnitBall :
    GeometricBorell.seriesUnitBall (seriesVec μ) ⊆ rkhsUnitBall μ := by
  rintro y ⟨α, hα, hy⟩
  have hfin : ∑' j, ENNReal.ofReal (α j ^ 2) ≠ ∞ := (hα.trans ENNReal.one_lt_top).ne
  have hsq : Summable fun j => α j ^ 2 := by
    have := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have hsq1 : ∑' j, α j ^ 2 < 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hsq] at hα
    exact (ENNReal.ofReal_lt_one).1 hα
  -- the series `f = ∑ⱼ αⱼ eⱼ` converges in `L²(μ)`
  have hsum : Summable fun j => α j • orthoSeq μ j := by
    refine summable_iff_vanishing_norm.2 fun ε hε => ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsq (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h1
    have h2 := norm_sum_orthoSeq_sq_le (μ := μ) t α
    nlinarith [norm_nonneg (∑ j ∈ t, α j • orthoSeq μ j)]
  set f := ∑' j, α j • orthoSeq μ j
  have hF : Tendsto (fun n => ∑ j ∈ Finset.range n, α j • orthoSeq μ j) atTop (𝓝 f) :=
    hsum.hasSum.tendsto_sum_nat
  refine ⟨f, ?_, ?_, ?_⟩
  · -- `f` lies in the closure of `E*`
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hF
      (Eventually.of_forall fun n => Submodule.le_topologicalClosure _ ?_)
    refine ⟨∑ j ∈ Finset.range n, α j • dualBasis μ j, ?_⟩
    simp [map_sum, map_smul, toLp_dualBasis]
  · -- `‖f‖ < 1`
    have hle : ‖f‖ ^ 2 ≤ ∑' j, α j ^ 2 := by
      refine le_of_tendsto' ((continuous_norm.tendsto f).pow 2 |>.comp hF) fun n => ?_
      exact (norm_sum_orthoSeq_sq_le (μ := μ) _ α).trans
        (hsq.sum_le_tsum _ fun j _ => sq_nonneg _)
    have : ‖f‖ ^ 2 < 1 := hle.trans_lt hsq1
    nlinarith [norm_nonneg f]
  · -- `∫ f(x) x dμ(x) = y`, tested against the norming functionals
    refine (sub_eq_zero.1 (eq_zero_of_forall_normingSeq fun k => ?_)).symm
    set L := normingSeq E k
    rw [map_sub, sub_eq_zero]
    have h1 : Tendsto (fun n => ⟪StrongDual.toLp μ 2 L,
        ∑ j ∈ Finset.range n, α j • orthoSeq μ j⟫) atTop (𝓝 ⟪StrongDual.toLp μ 2 L, f⟫) :=
      (continuous_const.inner continuous_id).tendsto f |>.comp hF
    have h2 : (fun n => ⟪StrongDual.toLp μ 2 L, ∑ j ∈ Finset.range n, α j • orthoSeq μ j⟫) =
        fun n => L (∑ j ∈ Finset.range n, α j • seriesVec μ j) := by
      funext n
      simp [inner_sum, real_inner_smul_right, apply_seriesVec, map_sum]
    rw [h2] at h1
    rw [apply_integral_Lp_smul]
    exact tendsto_nhds_unique ((L.continuous.tendsto y).comp hy) h1

end RKHS

/-- **Non-vacuity of the series representation.** `N(0, 1)` on `ℝ` is a centered Gaussian measure,
so the series `∑ⱼ zⱼ hⱼ` of its representation converges `N(0, 1)^ℕ`-almost surely and its sum
has law `N(0, 1)`. -/
theorem map_seriesLimit_seriesVec_gaussianReal :
    (∀ᵐ z ∂GeometricBorell.gaussianSeq, ∃ y, Tendsto
      (fun n => ∑ j ∈ Finset.range n, z j • seriesVec (gaussianReal 0 1) j) atTop (𝓝 y)) ∧
    GeometricBorell.gaussianSeq.map (seriesLimit (seriesVec (gaussianReal 0 1))) =
      gaussianReal 0 1 := by
  have h : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  exact ⟨ae_exists_tendsto_seriesVec h, map_seriesLimit_seriesVec h⟩

end GaussianSeries
end EmpiricalProcess
