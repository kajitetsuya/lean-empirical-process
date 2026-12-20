/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.RandomProjectionMatrix
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.HasCondDistrib
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Gaussian mixtures over random covariance matrices (Problem 1.13.2 (i)–(ii))

van der Vaart and Wellner (2023), Problem 1.13.2 (i)–(ii), p. 81 (§1.13, Problems and
Complements). Let `Yₙ` be random `p`-vectors and `Σₙ` random nonnegative-definite `p × p`
matrices with `Yₙ | Σₙ ∼ N_p(0, Σₙ)`.

* (i) If `Σₙ` converges in distribution, then so does `Yₙ`.
* (ii) If `Yₙ` converges in distribution, then `Σₙ` is tight and `sᵗ Σₙ s` converges in
  distribution for every `s ∈ ℝᵖ`.

## Setting

Vectors live in `EuclideanSpace ℝ (Fin p)` and covariance matrices in
`Matrix (Fin p) (Fin p) ℝ` (product topology, Borel σ-field). `covGaussianKernel p` is the
Markov kernel `S ↦ N_p(0, S)` (Mathlib's `multivariateGaussian 0 S`), and "`Yₙ | Σₙ ∼ N_p(0, Σₙ)`"
is Mathlib's `HasCondDistrib (Y n) (C n) (covGaussianKernel p) (P n)`: the joint law of
`(Σₙ, Yₙ)` is the law of `Σₙ` composed with this kernel, i.e. `N_p(0, Σₙ)` is a regular
conditional distribution of `Yₙ` given `Σₙ`. Each pair lives on its own probability space
`(Ωₙ, Pₙ)`. The law of `Yₙ` is then the mixture `covGaussMix π = ∫ N_p(0, S) dπ(S)` over the law
`π` of `Σₙ` (`map_eq_covGaussMix_of_hasCondDistrib`), with characteristic function
`t ↦ ∫ exp(−tᵗ S t / 2) dπ(S)` when `π` is concentrated on nonnegative-definite matrices
(`charFun_covGaussMix`). Both parts are proved for these mixtures of laws and then transferred
to random variables.

## Main declarations

* `covGaussianKernel`, `covGaussMix`, `covGaussMixP`: the kernel and the mixture.
* `tendsto_covGaussMixP_of_tendsto`: **Problem 1.13.2 (i)** for laws, with the limit identified
  as the mixture over the limit law of `Σₙ`;
  `tendstoInDistribution_of_hasCondDistrib_covGaussianKernel` for random variables.
* `exists_tendsto_covQuadLaw_of_tendsto_covGaussMixP`: **Problem 1.13.2 (ii), the quadratic
  forms**, with the limit law of `sᵗ Σₙ s` identified through its Laplace transform
  `u ↦ Re φ(√(2u) s)`, `φ` the characteristic function of the limit of `Yₙ`.
* `isTightMeasureSet_of_tendsto_covGaussMixP`: **Problem 1.13.2 (ii), tightness**.
* `isTightMeasureSet_and_tendstoInDistribution_quad_of_hasCondDistrib`: (ii) for random
  variables.
* `two_mul_abs_apply_le_of_posSemidef`: `2 |Sᵢⱼ| ≤ Sᵢᵢ + Sⱼⱼ` for nonnegative-definite `S`.

## Deviations

* The proof of (i) goes through characteristic functions instead of the hint's representation
  `Yₙ = Σₙ^{1/2} Z` and the continuous mapping theorem: the characteristic function of the
  mixture is `∫ f_t dπ` for the bounded continuous `f_t(S) = exp(−max(tᵗ S t, 0) / 2)`, and
  Lévy's continuity theorem concludes. The statements are for sequences, as in the book.
* (i) states more than the book: the limit is the mixture over the limit law of `Σₙ`, which is
  again concentrated on nonnegative-definite matrices (`ae_posSemidef_of_tendsto`).
* (ii) states more than the book: the limit `ρₛ` of `sᵗ Σₙ s` lives on `[0, ∞)` and is
  constructed from the limit of `Yₙ` (Example 1.3.5 (B), through
  `exists_tendsto_normSqLaw_of_tendsto_laplace`).
* Nonnegative definiteness of `Σₙ` is assumed almost surely, as in the book. It cannot be
  dropped, since for indefinite `S`, `multivariateGaussian 0 S` is the point mass at `0`. With
  `Σₙ = diag(1, (−1)ⁿ/n) → diag(1, 0)`, `Yₙ` alternates between `N₂(0, diag(1, 1/n))` and the
  point mass at `0` and has no limit, so (i) fails; with `Σₙ = −n I`, `Yₙ = 0` converges while
  `Σₙ` is not tight, so (ii) fails.
* Problem 1.13.2 (iii) (the partitioned case) is in `Weak.GaussianCovarianceBlocks`; its use in
  Example 1.13.5 is replaced by a direct criterion (`Weak.RandomProjectionMixture`).

## Book notes

* Problem 1.13.2 (iii) writes `Yₙ | Σₙ ∼ N_p(0, Σₙ)` for random `2p`-vectors; `N_{2p}` is meant.
* In the hint to (iii), `A = s₁ᵗ Σ₁,₁ s₁ + s₂ᵗ Σ₂,₂ s₂` and `B = 2 s₁ᵗ Σ₁,₂ s₂` drop the factor
  `1/2` of the preceding display `E e^{−sᵗ Σ s / 2}`. The argument is unaffected, since `s` is
  arbitrary (replace `s` by `√2 s`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set WithLp Matrix
open scoped MatrixOrder RealInnerProductSpace ENNReal BoundedContinuousFunction

variable {p : ℕ}

private lemma measurable_section_of_uncurry {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {f : A → B → C}
    (hf : Measurable f.uncurry) (a : A) : Measurable (f a) :=
  hf.comp measurable_prodMk_left

/-- The Markov kernel `S ↦ N_p(0, S)` from covariance matrices to `ℝᵖ` (Problem 1.13.2,
p. 81): Mathlib's `multivariateGaussian 0 S`, the point mass at `0` when `S` is not
nonnegative definite. -/
noncomputable def covGaussianKernel (p : ℕ) :
    Kernel (Matrix (Fin p) (Fin p) ℝ) (EuclideanSpace ℝ (Fin p)) where
  toFun S := multivariateGaussian 0 S
  measurable' := measurable_section_of_uncurry (f := multivariateGaussian (ι := Fin p))
    measurable_multivariateGaussian 0

theorem covGaussianKernel_apply (S : Matrix (Fin p) (Fin p) ℝ) :
    covGaussianKernel p S = multivariateGaussian 0 S := rfl

instance : IsMarkovKernel (covGaussianKernel p) := ⟨fun S => by
  rw [covGaussianKernel_apply]; infer_instance⟩

/-- The Gaussian mixture `∫ N_p(0, S) dπ(S)`: the law of `Y` when `Y | Σ ∼ N_p(0, Σ)` and
`Σ ∼ π` (Problem 1.13.2, p. 81). -/
noncomputable def covGaussMix (π : Measure (Matrix (Fin p) (Fin p) ℝ)) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  covGaussianKernel p ∘ₘ π

instance (π : Measure (Matrix (Fin p) (Fin p) ℝ)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (covGaussMix π) := by
  unfold covGaussMix; infer_instance

/-- The characteristic function of the mixture: `E e^{i⟨t, Y⟩} = E exp(−tᵗ Σ t / 2)` for
`Y | Σ ∼ N_p(0, Σ)` with `Σ` nonnegative definite (the hint to Problem 1.13.2 (ii), p. 81). -/
theorem charFun_covGaussMix {π : Measure (Matrix (Fin p) (Fin p) ℝ)} [IsProbabilityMeasure π]
    (hπ : ∀ᵐ S ∂π, S.PosSemidef) (t : EuclideanSpace ℝ (Fin p)) :
    charFun (covGaussMix π) t = ((∫ S, Real.exp (-(t ⬝ᵥ S *ᵥ t) / 2) ∂π : ℝ) : ℂ) := by
  have hb : ∀ x : EuclideanSpace ℝ (Fin p),
      ‖Complex.exp (((⟪x, t⟫ : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := fun x => by
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply, covGaussMix, ← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    Measure.integral_compProd (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => hb _)),
    ← integral_complex_ofReal]
  refine integral_congr_ae (hπ.mono fun S hS => ?_)
  show charFun (covGaussianKernel p S) t = _
  rw [covGaussianKernel_apply, charFun_multivariateGaussian hS]
  simp [Complex.ofReal_exp, neg_div]

theorem continuous_dotProduct_mulVec_self (t : EuclideanSpace ℝ (Fin p)) :
    Continuous fun S : Matrix (Fin p) (Fin p) ℝ => t ⬝ᵥ S *ᵥ t := by
  fun_prop

/-- The bounded continuous function `S ↦ exp(−max(tᵗ S t, 0) / 2)` on matrices; on
nonnegative-definite `S` it is `exp(−tᵗ S t / 2)`. -/
noncomputable def expNegHalfQuad (t : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun S => Real.exp (-max (t ⬝ᵥ S *ᵥ t) 0 / 2), by
      have := continuous_dotProduct_mulVec_self t; fun_prop⟩ 1 fun x y => by
      have h1 : ∀ S : Matrix (Fin p) (Fin p) ℝ, 0 < Real.exp (-max (t ⬝ᵥ S *ᵥ t) 0 / 2) ∧
          Real.exp (-max (t ⬝ᵥ S *ᵥ t) 0 / 2) ≤ 1 := fun S =>
        ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by
          have := le_max_right (t ⬝ᵥ S *ᵥ t) 0; linarith)⟩
      obtain ⟨hx0, hx1⟩ := h1 x
      obtain ⟨hy0, hy1⟩ := h1 y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith

theorem expNegHalfQuad_apply_of_posSemidef (t : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    expNegHalfQuad t S = Real.exp (-(t ⬝ᵥ S *ᵥ t) / 2) := by
  have h0 : 0 ≤ t ⬝ᵥ S *ᵥ t := by
    simpa using hS.dotProduct_mulVec_nonneg (WithLp.ofLp t)
  show Real.exp (-max (t ⬝ᵥ S *ᵥ t) 0 / 2) = _
  rw [max_eq_left h0]

/-- `covGaussMix` as a map of probability measures. -/
noncomputable def covGaussMixP (π : ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
  ⟨covGaussMix (π : Measure (Matrix (Fin p) (Fin p) ℝ)), inferInstance⟩

open scoped Matrix.Norms.L2Operator in
/-- A weak limit of laws concentrated on nonnegative-definite matrices is concentrated on them
(the set of nonnegative-definite matrices is closed; portmanteau theorem). -/
theorem ae_posSemidef_of_tendsto {π : ℕ → ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ)}
    {π₀ : ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ)}
    (hπ : ∀ n, ∀ᵐ S ∂(π n : Measure (Matrix (Fin p) (Fin p) ℝ)), S.PosSemidef)
    (h : Tendsto π atTop (𝓝 π₀)) :
    ∀ᵐ S ∂(π₀ : Measure (Matrix (Fin p) (Fin p) ℝ)), S.PosSemidef := by
  have hO : IsOpen {S : Matrix (Fin p) (Fin p) ℝ | S.PosSemidef}ᶜ :=
    isClosed_setOfPred_posSemidef.isOpen_compl
  refine le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hO).trans ?_)
    zero_le
  have : ∀ n, (π n : Measure (Matrix (Fin p) (Fin p) ℝ)) {S | S.PosSemidef}ᶜ = 0 :=
    fun n => hπ n
  simp [this]

/-- **Problem 1.13.2 (i)** (p. 81), for laws: if the laws `πₙ` of the random
nonnegative-definite matrices `Σₙ` converge weakly to `π₀`, then the laws of `Yₙ` with
`Yₙ | Σₙ ∼ N_p(0, Σₙ)`, the mixtures `covGaussMix πₙ`, converge weakly to `covGaussMix π₀`. The
book asserts only that the laws of `Yₙ` converge; the limit is identified here. -/
theorem tendsto_covGaussMixP_of_tendsto
    {π : ℕ → ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ)}
    {π₀ : ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ)}
    (hπ : ∀ n, ∀ᵐ S ∂(π n : Measure (Matrix (Fin p) (Fin p) ℝ)), S.PosSemidef)
    (h : Tendsto π atTop (𝓝 π₀)) :
    Tendsto (fun n => covGaussMixP (π n)) atTop (𝓝 (covGaussMixP π₀)) := by
  have hπ₀ := ae_posSemidef_of_tendsto hπ h
  have key : ∀ (ρ : ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ)),
      (∀ᵐ S ∂(ρ : Measure (Matrix (Fin p) (Fin p) ℝ)), S.PosSemidef) →
      ∀ t, charFun (covGaussMixP ρ : Measure (EuclideanSpace ℝ (Fin p))) t =
        ((∫ S, expNegHalfQuad t S ∂(ρ : Measure (Matrix (Fin p) (Fin p) ℝ)) : ℝ) : ℂ) := by
    intro ρ hρ t
    change charFun (covGaussMix (ρ : Measure (Matrix (Fin p) (Fin p) ℝ))) t = _
    rw [charFun_covGaussMix hρ]
    congr 1
    exact integral_congr_ae (hρ.mono fun S hS => (expNegHalfQuad_apply_of_posSemidef t hS).symm)
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  rw [key π₀ hπ₀]
  simp_rw [key _ (hπ _)]
  exact (Complex.continuous_ofReal.tendsto _).comp
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h (expNegHalfQuad t))

theorem smul_dotProduct_mulVec_smul (c : ℝ) (s : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    (c • s) ⬝ᵥ S *ᵥ (c • s) = c ^ 2 * (s ⬝ᵥ S *ᵥ s) := by
  simp only [WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem dotProduct_mulVec_self_nonneg_of_posSemidef (s : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) : 0 ≤ s ⬝ᵥ S *ᵥ s := by
  simpa using hS.dotProduct_mulVec_nonneg (WithLp.ofLp s)

/-- The law of the quadratic form `sᵗ Σ s` for `Σ ∼ π`. -/
noncomputable def covQuadLaw (π : ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ))
    (s : EuclideanSpace ℝ (Fin p)) : ProbabilityMeasure ℝ :=
  ⟨(π : Measure (Matrix (Fin p) (Fin p) ℝ)).map fun S => s ⬝ᵥ S *ᵥ s,
    (Measure.isProbabilityMeasure_map_iff
      (continuous_dotProduct_mulVec_self s).measurable.aemeasurable).2
      inferInstance⟩

/-- **Problem 1.13.2 (ii), the quadratic forms** (p. 81), for laws: if the mixtures
`covGaussMix πₙ` (the laws of `Yₙ`) converge weakly to `ν` and each `πₙ` is concentrated on
nonnegative-definite matrices, then for every `s` the laws of `sᵗ Σₙ s` converge weakly to a law
`ρ` on `[0, ∞)` with Laplace transform `u ↦ Re φ(√(2u) s)`, `φ` the characteristic function of
`ν` (the hint: `E e^{−u sᵗ Σₙ s} = E e^{i⟨√(2u) s, Yₙ⟩}`). The limit is constructed by
Example 1.3.5 (B) (`exists_tendsto_normSqLaw_of_tendsto_laplace`). -/
theorem exists_tendsto_covQuadLaw_of_tendsto_covGaussMixP
    {π : ℕ → ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ)}
    (hπ : ∀ n, ∀ᵐ S ∂(π n : Measure (Matrix (Fin p) (Fin p) ℝ)), S.PosSemidef)
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))}
    (h : Tendsto (fun n => covGaussMixP (π n)) atTop (𝓝 ν)) (s : EuclideanSpace ℝ (Fin p)) :
    ∃ ρ : ProbabilityMeasure ℝ, (ρ : Measure ℝ) (Iio 0) = 0 ∧
      (∀ u : ℝ, 0 ≤ u → (charFun (ν : Measure (EuclideanSpace ℝ (Fin p)))
        (Real.sqrt (2 * u) • s)).re = ∫ r, Real.exp (-(u * r)) ∂(ρ : Measure ℝ)) ∧
      Tendsto (fun n => covQuadLaw (π n) s) atTop (𝓝 ρ) := by
  set q : Matrix (Fin p) (Fin p) ℝ → ℝ := fun S => s ⬝ᵥ S *ᵥ s with hq
  have hqm : Measurable q := (continuous_dotProduct_mulVec_self s).measurable
  set μ : ℕ → Measure ℝ := fun n =>
    (π n : Measure (Matrix (Fin p) (Fin p) ℝ)).map fun S => Real.sqrt (q S) with hμ
  have hsm : Measurable fun S => Real.sqrt (q S) := Real.continuous_sqrt.measurable.comp hqm
  have : ∀ n, IsProbabilityMeasure (μ n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have hsq : ∀ n, ∀ᵐ S ∂(π n : Measure (Matrix (Fin p) (Fin p) ℝ)),
      ‖Real.sqrt (q S)‖ ^ 2 = q S := fun n => (hπ n).mono fun S hS => by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (dotProduct_mulVec_self_nonneg_of_posSemidef s hS)]
  set ψ : ℝ → ℝ := fun u => (charFun (ν : Measure (EuclideanSpace ℝ (Fin p)))
    (Real.sqrt (2 * u) • s)).re with hψ
  have hlap : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun n => ∫ x, Real.exp (-(u * ‖x‖ ^ 2)) ∂μ n) atTop (𝓝 (ψ u)) := by
    intro u hu
    have hc := (Complex.continuous_re.tendsto _).comp
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h (Real.sqrt (2 * u) • s))
    refine hc.congr fun n => ?_
    simp only [Function.comp_apply]
    change (charFun (covGaussMix (π n : Measure (Matrix (Fin p) (Fin p) ℝ)))
      (Real.sqrt (2 * u) • s)).re = _
    rw [charFun_covGaussMix (hπ n), Complex.ofReal_re, hμ,
      integral_map hsm.aemeasurable (by fun_prop)]
    refine integral_congr_ae ((hsq n).mono fun S hS => ?_)
    show Real.exp (-((Real.sqrt (2 * u) • s) ⬝ᵥ S *ᵥ (Real.sqrt (2 * u) • s)) / 2) =
      Real.exp (-(u * ‖Real.sqrt (q S)‖ ^ 2))
    rw [hS, smul_dotProduct_mulVec_smul, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * u by linarith)]
    congr 1
    simp only [hq]
    ring
  have hψ1 : Tendsto ψ (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous ψ := by
      have := continuous_charFun (μ := (ν : Measure (EuclideanSpace ℝ (Fin p))))
      fun_prop
    have h0 : ψ 0 = 1 := by simp [hψ]
    exact h0 ▸ tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  obtain ⟨ρ, hρ0, hid, hlim⟩ :=
    exists_tendsto_normSqLaw_of_tendsto_laplace (E := fun _ => ℝ) (μ := μ) hlap hψ1
  refine ⟨ρ, hρ0, hid, hlim.congr fun n => ?_⟩
  refine Subtype.ext ?_
  change (μ n).map (fun x => ‖x‖ ^ 2) = (π n : Measure (Matrix (Fin p) (Fin p) ℝ)).map q
  rw [hμ, Measure.map_map (by fun_prop) hsm]
  exact Measure.map_congr (hsq n)

/-- For a real nonnegative-definite matrix, `2 |Sᵢⱼ| ≤ Sᵢᵢ + Sⱼⱼ` (the quadratic form at
`eᵢ ± eⱼ`). The hint to Problem 1.13.2 (ii) uses `Sᵢⱼ² ≤ Sᵢᵢ Sⱼⱼ`; either bound gives tightness
of the off-diagonal entries from that of the diagonal ones. -/
theorem two_mul_abs_apply_le_of_posSemidef {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i j : Fin p) : 2 * |S i j| ≤ S i i + S j j := by
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hS.diag_nonneg (i := i))]
    linarith
  have hsym : S j i = S i j := by simpa using hS.1.apply i j
  have key : ∀ c : ℝ, 0 ≤ S i i + 2 * c * S i j + c ^ 2 * S j j := by
    intro c
    have := hS.dotProduct_mulVec_nonneg (Pi.single i 1 + c • Pi.single j 1)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, single_dotProduct, mulVec_single, smul_eq_mul,
      one_mul] at this
    simp [col, hsym] at this
    nlinarith [this]
  rcases abs_cases (S i j) with ⟨h, _⟩ | ⟨h, _⟩
  · have := key (-1); rw [h]; nlinarith
  · have := key 1; rw [h]; nlinarith

theorem single_dotProduct_mulVec_single_one (k : Fin p) (S : Matrix (Fin p) (Fin p) ℝ) :
    EuclideanSpace.single k (1 : ℝ) ⬝ᵥ S *ᵥ EuclideanSpace.single k (1 : ℝ) = S k k := by
  simp [EuclideanSpace.single, col]

/-- **Problem 1.13.2 (ii), tightness** (p. 81), for laws: if the mixtures `covGaussMix πₙ`
converge weakly and each `πₙ` is concentrated on nonnegative-definite matrices, then `{πₙ}` is
tight. As in the hint: the diagonal entries `eₖᵗ Σₙ eₖ` converge in distribution, hence are
tight, and `2 |Σₙ,ᵢⱼ| ≤ Σₙ,ᵢᵢ + Σₙ,ⱼⱼ` bounds the off-diagonal entries. -/
theorem isTightMeasureSet_of_tendsto_covGaussMixP
    {π : ℕ → ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ)}
    (hπ : ∀ n, ∀ᵐ S ∂(π n : Measure (Matrix (Fin p) (Fin p) ℝ)), S.PosSemidef)
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))}
    (h : Tendsto (fun n => covGaussMixP (π n)) atTop (𝓝 ν)) :
    IsTightMeasureSet (range fun n => (π n : Measure (Matrix (Fin p) (Fin p) ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  set e : Fin p → EuclideanSpace ℝ (Fin p) := fun k => EuclideanSpace.single k 1 with he
  have htight : ∀ k, IsTightMeasureSet
      (range fun n => (covQuadLaw (π n) (e k) : Measure ℝ)) := by
    intro k
    obtain ⟨ρ, -, -, hlim⟩ := exists_tendsto_covQuadLaw_of_tendsto_covGaussMixP hπ h (e k)
    exact isTightMeasureSet_of_tendsto_charFun
      (continuous_charFun (μ := (ρ : Measure ℝ))).continuousAt
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim)
  set δ : ℝ≥0∞ := ε / p with hδ
  have hδ0 : 0 < δ := ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top p)
  have hev : ∀ᶠ r : ℝ in atTop, ∀ k, (⨆ μ ∈ range fun n => (covQuadLaw (π n) (e k) : Measure ℝ),
      μ {x | r < ‖x‖}) ≤ δ :=
    eventually_all.2 fun k =>
      (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_norm_gt_of_isTightMeasureSet (htight k)))
        δ hδ0
  obtain ⟨R, hR⟩ := hev.exists
  set K : Set (Matrix (Fin p) (Fin p) ℝ) := {S | ∀ i j, |S i j| ≤ R} with hK
  have hKc : IsCompact K := by
    have : K = Set.pi univ fun _ : Fin p => Set.pi univ fun _ : Fin p => Icc (-R) R := by
      ext S
      exact ⟨fun hS i _ j _ => abs_le.1 (hS i j),
        fun hS i j => abs_le.2 (hS i (mem_univ _) j (mem_univ _))⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨K, hKc, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsub : Kᶜ ⊆ {S : Matrix (Fin p) (Fin p) ℝ | S.PosSemidef}ᶜ ∪
      ⋃ k, {S | R < ‖e k ⬝ᵥ S *ᵥ e k‖} := by
    intro S hS
    by_contra hcon
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_not, mem_iUnion, not_or,
      not_exists, not_lt] at hcon
    obtain ⟨hpsd, hle⟩ := hcon
    refine hS fun i j => ?_
    have hi := hle i
    have hj := hle j
    rw [he, single_dotProduct_mulVec_single_one, Real.norm_eq_abs] at hi hj
    have := two_mul_abs_apply_le_of_posSemidef hpsd i j
    have := le_abs_self (S i i)
    have := le_abs_self (S j j)
    linarith
  calc (π n : Measure (Matrix (Fin p) (Fin p) ℝ)) Kᶜ
      ≤ (π n : Measure (Matrix (Fin p) (Fin p) ℝ)) ({S | S.PosSemidef}ᶜ ∪
          ⋃ k, {S | R < ‖e k ⬝ᵥ S *ᵥ e k‖}) := measure_mono hsub
    _ ≤ (π n : Measure (Matrix (Fin p) (Fin p) ℝ)) {S | S.PosSemidef}ᶜ +
          ∑ k, (π n : Measure (Matrix (Fin p) (Fin p) ℝ)) {S | R < ‖e k ⬝ᵥ S *ᵥ e k‖} :=
        (measure_union_le _ _).trans (by gcongr; exact measure_iUnion_fintype_le _ _)
    _ ≤ 0 + ∑ _k : Fin p, δ := by
        gcongr with k
        · exact (hπ n).le
        · refine le_trans ?_ (hR k)
          refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (covQuadLaw (π n) (e k) : Measure ℝ)
            ⟨n, rfl⟩ le_rfl)
          change _ = ((π n : Measure (Matrix (Fin p) (Fin p) ℝ)).map
            fun S => e k ⬝ᵥ S *ᵥ e k) {x | R < ‖x‖}
          rw [Measure.map_apply (continuous_dotProduct_mulVec_self (e k)).measurable
            (measurableSet_lt measurable_const measurable_norm)]
          rfl
    _ ≤ ε := by
        rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ]
        exact ENNReal.mul_div_le

/-- If `Y | Σ ∼ N_p(0, Σ)` (`HasCondDistrib Y Σ (covGaussianKernel p) P`), the law of `Y` is the
mixture over the law of `Σ`. -/
theorem map_eq_covGaussMix_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → Matrix (Fin p) (Fin p) ℝ} {Y : Ω → EuclideanSpace ℝ (Fin p)}
    (h : HasCondDistrib Y C (covGaussianKernel p) P) : P.map Y = covGaussMix (P.map C) := by
  rw [covGaussMix, ← Measure.snd_compProd, ← h.map_eq,
    Measure.snd_map_prodMk₀ h.aemeasurable_fst h.aemeasurable_snd]

/-- Existence: for every law `π` of covariance matrices, the coordinates `(Σ, Y)` under
`π ⊗ₘ N_p(0, ·)` satisfy `Y | Σ ∼ N_p(0, Σ)` and `Σ ∼ π`. -/
theorem hasCondDistrib_snd_fst_covGaussianKernel (π : Measure (Matrix (Fin p) (Fin p) ℝ))
    [IsProbabilityMeasure π] :
    HasCondDistrib Prod.snd Prod.fst (covGaussianKernel p) (π ⊗ₘ covGaussianKernel p) where
  aemeasurable := measurable_id.aemeasurable
  map_eq := by
    rw [Measure.map_id', ← Measure.fst, Measure.fst_compProd]

section RandomVariables

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {C : ∀ n, Ω n → Matrix (Fin p) (Fin p) ℝ}
  {Y : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)}

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem ae_posSemidef_map_of_hasCondDistrib
    (hY : ∀ n, HasCondDistrib (Y n) (C n) (covGaussianKernel p) (P n))
    (hC : ∀ n, ∀ᵐ ω ∂P n, (C n ω).PosSemidef) (n : ℕ) :
    ∀ᵐ S ∂((P n).map (C n)), S.PosSemidef :=
  (ae_map_iff (hY n).aemeasurable_fst isClosed_setOfPred_posSemidef.measurableSet).2 (hC n)

theorem probabilityMeasure_map_eq_covGaussMixP
    (hY : ∀ n, HasCondDistrib (Y n) (C n) (covGaussianKernel p) (P n)) (n : ℕ) :
    (⟨(P n).map (Y n), inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
      covGaussMixP ⟨(P n).map (C n), inferInstance⟩ :=
  Subtype.ext (map_eq_covGaussMix_of_hasCondDistrib (hY n))

/-- **Problem 1.13.2 (i)** (p. 81): let `Yₙ | Σₙ ∼ N_p(0, Σₙ)` with `Σₙ` nonnegative definite
almost surely. If `Σₙ ⇝ Σ'`, then `Yₙ ⇝ Y'` for every `Y'` with `Y' | Σ' ∼ N_p(0, Σ')` (such a
`Y'` exists, `hasCondDistrib_snd_fst_covGaussianKernel`). Nonnegative definiteness of `Σ'` is not
assumed; it follows. -/
theorem tendstoInDistribution_of_hasCondDistrib_covGaussianKernel
    (hY : ∀ n, HasCondDistrib (Y n) (C n) (covGaussianKernel p) (P n))
    (hC : ∀ n, ∀ᵐ ω ∂P n, (C n ω).PosSemidef) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {C' : Ω' → Matrix (Fin p) (Fin p) ℝ}
    {Y' : Ω' → EuclideanSpace ℝ (Fin p)} (hY' : HasCondDistrib Y' C' (covGaussianKernel p) P')
    (h : TendstoInDistribution C atTop C' P P') :
    TendstoInDistribution Y atTop Y' P P' where
  forall_aemeasurable n := (hY n).aemeasurable_snd
  aemeasurable_limit := hY'.aemeasurable_snd
  tendsto := by
    have e' : (⟨P'.map Y', inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
        covGaussMixP ⟨P'.map C', inferInstance⟩ :=
      Subtype.ext (map_eq_covGaussMix_of_hasCondDistrib hY')
    simp only [Measure.toProbabilityMeasure]
    rw [e']
    simp_rw [probabilityMeasure_map_eq_covGaussMixP hY]
    exact tendsto_covGaussMixP_of_tendsto (ae_posSemidef_map_of_hasCondDistrib hY hC) h.tendsto

/-- **Problem 1.13.2 (ii)** (p. 81): let `Yₙ | Σₙ ∼ N_p(0, Σₙ)` with `Σₙ` nonnegative definite
almost surely. If `Yₙ` converges in distribution, then the laws of `Σₙ` are tight and, for
every `s`, `sᵗ Σₙ s` converges in distribution. The limit laws are identified in
`exists_tendsto_covQuadLaw_of_tendsto_covGaussMixP`. -/
theorem isTightMeasureSet_and_tendstoInDistribution_quad_of_hasCondDistrib
    (hY : ∀ n, HasCondDistrib (Y n) (C n) (covGaussianKernel p) (P n))
    (hC : ∀ n, ∀ᵐ ω ∂P n, (C n ω).PosSemidef) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y' : Ω' → EuclideanSpace ℝ (Fin p)}
    (h : TendstoInDistribution Y atTop Y' P P') :
    IsTightMeasureSet (range fun n => (P n).map (C n)) ∧
      ∀ s : EuclideanSpace ℝ (Fin p), ∃ ρ : ProbabilityMeasure ℝ,
        TendstoInDistribution (fun n ω => s ⬝ᵥ C n ω *ᵥ s) atTop id P (ρ : Measure ℝ) := by
  have h' := h.tendsto
  simp only [Measure.toProbabilityMeasure] at h'
  simp_rw [probabilityMeasure_map_eq_covGaussMixP hY] at h'
  have hT :=
    isTightMeasureSet_of_tendsto_covGaussMixP (ae_posSemidef_map_of_hasCondDistrib hY hC) h'
  refine ⟨hT, fun s => ?_⟩
  obtain ⟨ρ, -, -, hlim⟩ :=
    exists_tendsto_covQuadLaw_of_tendsto_covGaussMixP
      (ae_posSemidef_map_of_hasCondDistrib hY hC) h' s
  have hm : ∀ n, AEMeasurable (fun ω => s ⬝ᵥ C n ω *ᵥ s) (P n) := fun n =>
    (continuous_dotProduct_mulVec_self s).measurable.comp_aemeasurable (hY n).aemeasurable_fst
  have hid : (⟨(ρ : Measure ℝ).map id, inferInstance⟩ : ProbabilityMeasure ℝ) = ρ :=
    Subtype.ext Measure.map_id
  have hlaw : ∀ n, (⟨(P n).map (fun ω => s ⬝ᵥ C n ω *ᵥ s), inferInstance⟩ :
      ProbabilityMeasure ℝ) = covQuadLaw ⟨(P n).map (C n), inferInstance⟩ s := fun n => by
    refine Subtype.ext ?_
    change _ = ((P n).map (C n)).map (fun S => s ⬝ᵥ S *ᵥ s)
    rw [AEMeasurable.map_map_of_aemeasurable
      (continuous_dotProduct_mulVec_self s).measurable.aemeasurable
      (hY n).aemeasurable_fst]
    rfl
  refine ⟨ρ, ⟨hm, measurable_id.aemeasurable, ?_⟩⟩
  simp only [Measure.toProbabilityMeasure]
  rw [hid]
  simp_rw [hlaw]
  exact hlim

end RandomVariables

/-! ### Point masses and non-vacuity -/

/-- The mixture over a point mass is the Gaussian law itself. -/
theorem covGaussMix_dirac (S : Matrix (Fin p) (Fin p) ℝ) :
    covGaussMix (Measure.dirac S) = multivariateGaussian 0 S := by
  rw [covGaussMix, Measure.dirac_bind (covGaussianKernel p).measurable, covGaussianKernel_apply]

/-- Non-vacuity of Problem 1.13.2 (i): with the deterministic covariances
`Σₙ = (1 + 1/(n+1)) I₂`, the laws `N₂(0, Σₙ)` converge to the standard Gaussian law on `ℝ²`. -/
example : Tendsto (fun n : ℕ => covGaussMixP (diracProba
      ((1 + 1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
      atTop (𝓝 (covGaussMixP (diracProba 1))) ∧
    (covGaussMixP (diracProba (1 : Matrix (Fin 2) (Fin 2) ℝ)) : Measure (EuclideanSpace ℝ (Fin 2)))
      = stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨tendsto_covGaussMixP_of_tendsto (fun n => ?_) ?_, ?_⟩
  · refine (ae_dirac_iff isClosed_setOfPred_posSemidef.measurableSet).2 ?_
    exact PosSemidef.one.smul (by positivity)
  · refine (continuous_diracProba.tendsto _).comp ?_
    have h : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    simpa using h.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  · change covGaussMix (Measure.dirac 1) = _
    rw [covGaussMix_dirac, multivariateGaussian_zero_one]

/-- The law `½ δ_A + ½ δ_B` of a covariance matrix taking two values with probability `½` each
(used in the examples below). -/
noncomputable def halfDiracPairLaw (A B : Matrix (Fin p) (Fin p) ℝ) :
    ProbabilityMeasure (Matrix (Fin p) (Fin p) ℝ) :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac A + (2⁻¹ : ℝ≥0∞) • Measure.dirac B, ⟨by
    simp [ENNReal.inv_two_add_inv_two]⟩⟩

theorem integral_halfDiracPairLaw (A B : Matrix (Fin p) (Fin p) ℝ)
    (g : Matrix (Fin p) (Fin p) ℝ →ᵇ ℝ) :
    ∫ S, g S ∂(halfDiracPairLaw A B : Measure (Matrix (Fin p) (Fin p) ℝ)) =
      2⁻¹ * g A + 2⁻¹ * g B := by
  have hi : ∀ x : Matrix (Fin p) (Fin p) ℝ,
      Integrable (fun S => g S) ((2⁻¹ : ℝ≥0∞) • Measure.dirac x) := fun x =>
    (BoundedContinuousFunction.integrable (Measure.dirac x) g).smul_measure (by simp)
  change ∫ S, g S ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac A + (2⁻¹ : ℝ≥0∞) • Measure.dirac B) = _
  rw [integral_add_measure (hi A) (hi B), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

theorem tendsto_halfDiracPairLaw {A : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {A₀ : Matrix (Fin p) (Fin p) ℝ} (hA : Tendsto A atTop (𝓝 A₀))
    (B : Matrix (Fin p) (Fin p) ℝ) :
    Tendsto (fun n => halfDiracPairLaw (A n) B) atTop (𝓝 (halfDiracPairLaw A₀ B)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
  have e : (fun n => ∫ S, g S ∂(halfDiracPairLaw (A n) B : Measure (Matrix (Fin p) (Fin p) ℝ)))
      = fun n => 2⁻¹ * g (A n) + 2⁻¹ * g B := funext fun n => integral_halfDiracPairLaw _ _ g
  rw [e, integral_halfDiracPairLaw]
  exact (tendsto_const_nhds.mul ((g.continuous.tendsto _).comp hA)).add tendsto_const_nhds

theorem ae_posSemidef_halfDiracPairLaw {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    ∀ᵐ S ∂(halfDiracPairLaw A B : Measure (Matrix (Fin p) (Fin p) ℝ)), S.PosSemidef := by
  have e : (halfDiracPairLaw A B : Measure (Matrix (Fin p) (Fin p) ℝ)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac A + (2⁻¹ : ℝ≥0∞) • Measure.dirac B := rfl
  rw [e, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff isClosed_setOfPred_posSemidef.measurableSet).2 hA) _,
    Measure.ae_smul_measure ((ae_dirac_iff isClosed_setOfPred_posSemidef.measurableSet).2 hB) _⟩

/-- `diag(1, 0)` is nonnegative definite. -/
theorem posSemidef_diagonal_one_zero : (diagonal ![(1 : ℝ), 0]).PosSemidef :=
  PosSemidef.diagonal fun i => by fin_cases i <;> simp

theorem tendsto_smul_one_example :
    Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) atTop
      (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h
  simpa using h.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Non-vacuity of Problem 1.13.2 (i)–(ii) with a genuinely random covariance: `Σₙ` equals
`cₙ I₂` (`cₙ = 1 + 1/(n+1)`) or `diag(1, 0)` with probability `½` each. Then `Σₙ ⇝ Σ` with
`Σ ∈ {I₂, diag(1, 0)}` equally likely, the laws of `Yₙ` converge to the mixture
`½ N₂(0, I₂) + ½ N₂(0, diag(1, 0))`, the laws of `Σₙ` are tight, and every `sᵗ Σₙ s` converges in
distribution. -/
example : Tendsto (fun n : ℕ => covGaussMixP (halfDiracPairLaw
      ((1 + 1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (diagonal ![1, 0]))) atTop
      (𝓝 (covGaussMixP (halfDiracPairLaw 1 (diagonal ![1, 0])))) ∧
    IsTightMeasureSet (range fun n : ℕ => (halfDiracPairLaw
      ((1 + 1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (diagonal ![1, 0]) :
        Measure (Matrix (Fin 2) (Fin 2) ℝ))) ∧
    ∀ s : EuclideanSpace ℝ (Fin 2), ∃ ρ : ProbabilityMeasure ℝ,
      Tendsto (fun n : ℕ => covQuadLaw (halfDiracPairLaw
        ((1 + 1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (diagonal ![1, 0])) s)
        atTop (𝓝 ρ) := by
  have hπ : ∀ n : ℕ, ∀ᵐ S ∂(halfDiracPairLaw ((1 + 1 / ((n : ℝ) + 1)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) (diagonal ![1, 0]) : Measure (Matrix (Fin 2) (Fin 2) ℝ)),
        S.PosSemidef := fun n =>
    ae_posSemidef_halfDiracPairLaw (PosSemidef.one.smul (by positivity))
      posSemidef_diagonal_one_zero
  have hY := tendsto_covGaussMixP_of_tendsto hπ
    (tendsto_halfDiracPairLaw tendsto_smul_one_example (diagonal ![1, 0]))
  refine ⟨hY, isTightMeasureSet_of_tendsto_covGaussMixP hπ hY, fun s => ?_⟩
  obtain ⟨ρ, -, -, hρ⟩ := exists_tendsto_covQuadLaw_of_tendsto_covGaussMixP hπ hY s
  exact ⟨ρ, hρ⟩

/-- Non-vacuity of Problem 1.13.2 (i)–(ii) for random variables, with the random covariance of
the previous example: on `Ωₙ = M₂(ℝ) × ℝ²` with `Pₙ = πₙ ⊗ₘ N₂(0, ·)`,
`πₙ = ½ δ_{cₙ I} + ½ δ_{diag(1, 0)}`, the coordinates satisfy `Yₙ | Σₙ ∼ N₂(0, Σₙ)` and
`Σₙ ⇝ Σ`, and both theorems apply. -/
example : TendstoInDistribution (fun (_ : ℕ) (ω : Matrix (Fin 2) (Fin 2) ℝ ×
      EuclideanSpace ℝ (Fin 2)) => ω.2) atTop Prod.snd
      (fun n : ℕ => (halfDiracPairLaw ((1 + 1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (diagonal ![1, 0]) : Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ covGaussianKernel 2)
      ((halfDiracPairLaw 1 (diagonal ![1, 0]) : Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ
        covGaussianKernel 2) ∧
    ∀ s : EuclideanSpace ℝ (Fin 2), ∃ ρ : ProbabilityMeasure ℝ,
      TendstoInDistribution (fun (_ : ℕ) (ω : Matrix (Fin 2) (Fin 2) ℝ ×
        EuclideanSpace ℝ (Fin 2)) => s ⬝ᵥ ω.1 *ᵥ s) atTop id
        (fun n : ℕ => (halfDiracPairLaw ((1 + 1 / ((n : ℝ) + 1)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) (diagonal ![1, 0]) :
            Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ covGaussianKernel 2) (ρ : Measure ℝ) := by
  set π : ℕ → ProbabilityMeasure (Matrix (Fin 2) (Fin 2) ℝ) := fun n =>
    halfDiracPairLaw ((1 + 1 / ((n : ℝ) + 1)) • 1) (diagonal ![1, 0]) with hπdef
  set π₀ := halfDiracPairLaw (1 : Matrix (Fin 2) (Fin 2) ℝ) (diagonal ![1, 0])
  have hY : ∀ n, HasCondDistrib Prod.snd Prod.fst (covGaussianKernel 2)
      ((π n : Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ covGaussianKernel 2) := fun n =>
    hasCondDistrib_snd_fst_covGaussianKernel _
  have hfst : ∀ ρ : ProbabilityMeasure (Matrix (Fin 2) (Fin 2) ℝ),
      ((ρ : Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ covGaussianKernel 2).map Prod.fst =
        (ρ : Measure (Matrix (Fin 2) (Fin 2) ℝ)) := fun ρ => by
    rw [← Measure.fst, Measure.fst_compProd]
  have hC : ∀ n, ∀ᵐ ω ∂((π n : Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ covGaussianKernel 2),
      (ω.1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := fun n =>
    ae_of_ae_map measurable_fst.aemeasurable (by
      rw [hfst]
      exact ae_posSemidef_halfDiracPairLaw (PosSemidef.one.smul (by positivity))
        posSemidef_diagonal_one_zero)
  have hlim : TendstoInDistribution (fun (_ : ℕ) (ω : Matrix (Fin 2) (Fin 2) ℝ ×
      EuclideanSpace ℝ (Fin 2)) => ω.1) atTop Prod.fst
      (fun n => (π n : Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ covGaussianKernel 2)
      ((π₀ : Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ covGaussianKernel 2) := by
    refine ⟨fun n => measurable_fst.aemeasurable, measurable_fst.aemeasurable, ?_⟩
    have e : ∀ ρ : ProbabilityMeasure (Matrix (Fin 2) (Fin 2) ℝ),
        (⟨((ρ : Measure (Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₘ covGaussianKernel 2).map Prod.fst,
          inferInstance⟩ : ProbabilityMeasure (Matrix (Fin 2) (Fin 2) ℝ)) = ρ := fun ρ =>
      Subtype.ext (hfst ρ)
    simp only [Measure.toProbabilityMeasure]
    simp_rw [e]
    exact tendsto_halfDiracPairLaw tendsto_smul_one_example (diagonal ![1, 0])
  have hYn := tendstoInDistribution_of_hasCondDistrib_covGaussianKernel (C := fun _ => Prod.fst)
    (Y := fun _ => Prod.snd) hY hC (hasCondDistrib_snd_fst_covGaussianKernel _) hlim
  exact ⟨hYn, (isTightMeasureSet_and_tendstoInDistribution_quad_of_hasCondDistrib
    (C := fun _ => Prod.fst) hY hC hYn).2⟩

end EmpiricalProcess
