/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalCopula
import Mathlib.Probability.CentralLimitTheorem

/-!
# Corollary 3.13.21 fails when a marginal has atoms

van der Vaart and Wellner (2023), §3.13.4.3, Corollary 3.13.21 (p. 583) asserts: for every
suitably measurable class `Θ` of continuously differentiable `θ : [0, 1]^d → ℝ` with
`sup_u ‖θ̇(u)‖_∞ ≤ 1` and `J(1, Θ | 1, L₂) < ∞`, the copula process `√n(Ĉₙθ − C₀θ)`, `θ ∈ Θ`,
converges in distribution in `ℓ^∞(Θ)`. Its proof identifies the limit as
`𝔾[f_{θ,η₀} + g_{θ,η₀}]` through the expansion `√n(Ĉₙθ − C₀θ) = 𝔾ₙ(f_θ + g_θ) + o_P(1)` uniformly
in `θ`. Here `Ĉₙθ = ℙₙ θ(η̂ₙ)` with the marginal empirical distribution functions `η̂ₙ`. The
book introduces `Ĉₙθ` as an estimator of `P₀θ(η₀)`, which equals `∫ θ dC₀` when the marginals
are continuous; the statement of the corollary assumes no continuity of the marginals.

This file shows that the corollary is false without continuous marginals. Take `d = 1`,
`P₀ = (δ₀ + δ₁)/2` (`copulaAtomLaw`) and
`Θ = {θₖ(u) = sin((k + 1)(u − 1/2))/(k + 1) : k ∈ ℕ}` (`copulaAtomSin`). With `s` the fraction of
sample points at `0` and `h = √n(s − 1/2)`,

  `√n(Ĉₙθₖ − P₀θₖ(η₀)) = √n s θₖ(s) + √n(1/2 − s) θₖ(1)`, `𝔾ₙ(fₖ + gₖ) = h(1/2 − θₖ(1))`,

so the remainder of the linear expansion is `√n s θₖ(s) − h/2 → −h/2` as `k → ∞`, and its
supremum over `k` is at least `|h|/2`, which does not tend to zero since `h ⇝ N(0, 1/4)`.

## Main results

* `copulaAtomSin_hypotheses`: every hypothesis of the corollary holds for `Θ`: each `θₖ` is
  continuously differentiable with `|θₖ'| ≤ 1` and `|θₖ| ≤ 1`, `Θ` is countable, and the
  uniform entropy integral with envelope `1` is finite on `[0, 1]` (`J(1) < ∞`) and satisfies the
  library's stronger `J(τ) → 0` as `τ ↓ 0` on every closed ball. The derivatives are not
  equicontinuous, which is the extra hypothesis of the library's version of the corollary,
  `tendsto_measure_sup_copulaSmooth_sub_empProc`.
* `not_tendsto_measure_sup_copulaSmooth_sub_empProc_copulaAtom`: **the asymptotic linear
  expansion fails**: for any i.i.d. sample with law `P₀`,
  `P(sup_k |√n(Ĉₙθₖ − C₀θₖ) − 𝔾ₙ(fₖ + gₖ)| > 1/8)` does not tend to `0`. This is the negation
  of the conclusion of `tendsto_measure_sup_copulaSmooth_sub_empProc` for this class.
* `not_weakConv_copulaSmooth_copulaAtom`: **no weak limit at all**: the copula process does not
  converge weakly in `ℓ^∞(ℕ)` to any Borel probability measure, tight or not
  (`not_weakConv_copulaAtomProc` for the process `copulaAtomProc`, which exists).
* `not_weakConv_copulaAtom_of_centering_nonpos`: the readings `C₀θ = ∫ θ dC₀` fail as well,
  already in the single coordinate `θ₀(u) = sin(u − 1/2)`: for any centring `c ≤ 0`,
  `√n(Ĉₙθ₀ − c) ≥ √n/8`. This covers the book's own copula `C₀(u) = η₀(η₀⁻¹(u))` (p. 582), whose
  measure is `(δ₀ + δ_{1/2})/2` here (`copulaAtomCheckerboard`, identified with the book's formula
  in `copulaAtomCheckerboard_real_le_eq`), giving `C₀θ₀ = −sin(1/2)/2`
  (`not_weakConv_copulaAtom_checkerboard`), and the uniform law on `[0, 1]`, the only copula of
  Sklar's theorem in dimension one, giving `C₀θ₀ = 0` (`not_weakConv_copulaAtom_uniformCopula`).
* `not_tendsto_measure_sup_copulaSmooth_sub_empProc_copulaAtom_canon`,
  `not_weakConv_copulaAtomProc_canon`: the two failures for the canonical i.i.d. sample of
  `P₀` (all hypotheses on the sample discharged).

## Method

Every path of the process satisfies `|zₖ| ≤ 2√n/(k + 1)`, so it lies in the closure of the
finitely supported sequences, and a weak limit `ν` must be concentrated there (test function
`min(d(z, ·), 1)`). For every fixed index `M ≥ 7` the coordinate `√n(Ĉₙθ_M − C₀θ_M)` is at least
`1/16` in absolute value on the event `{1/4 < |h| < 1}`, whose probability is eventually bounded
below by the central limit theorem (Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum`) and the
portmanteau theorem. So `∫ min(d(z, {zⱼ = 0 for j ≥ M}), 1/16) dν` is bounded below uniformly in
`M`, while it tends to `0` by dominated convergence. The entropy bound uses `|θₖ| ≤ 1/(k + 1)`:
an `L₂(Q)`-separated subset of `Θ` has at most one member with index `k ≥ ⌈2/δ⌉`, so the packing
numbers satisfy `D(δ) ≤ 2/δ + 2`.

## Conventions

The sample is any i.i.d. sequence `X` in `ℝ^1 = Fin 1 → ℝ` with `μ ∘ X₀⁻¹ = P₀`. The processes are
written exactly as in the library's statement of the corollary (`margCdf`, `margEmpCdf`,
`smoothCopulaInfluence`, `empProc`). The functions `θₖ` are defined on all of `ℝ`; the estimator
evaluates them only at points of `[0, 1]`. The main reading of `C₀θ` is `P₀θ(η₀)`, the quantity
the book says `Ĉₙθ` estimates and the one used by the library.

## Not formalized

Higher-dimensional atomic examples, other atomic laws and the value of the limit inferior
of the probability in the failure of the linear expansion. A two-dimensional example with
uniform continuous marginals is `not_weakConv_copulaRotationCubeProc_canon`. The book's
`C₀(u) = η₀(η₀⁻¹(u))` is not right-continuous at the jump `u = 1/2`; it is identified with the
distribution function of `copulaAtomCheckerboard` on `(0, 1) \ {1/2}`, which determines the
measure `dC₀`.
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The law `P₀ = (δ₀ + δ₁)/2` on `ℝ^1 = Fin 1 → ℝ`. -/
noncomputable def copulaAtomLaw : Measure (Fin 1 → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure copulaAtomLaw := ⟨by
  simp only [copulaAtomLaw, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- `∫ F dP₀ = (F(0) + F(1))/2` for every `F`. -/
theorem integral_copulaAtomLaw (F : (Fin 1 → ℝ) → ℝ) :
    ∫ x, F x ∂copulaAtomLaw = (F 0 + F 1) / 2 := by
  rw [copulaAtomLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, smul_eq_mul, ENNReal.toReal_inv]
  norm_num
  ring

/-- The class `θₖ(u) = sin((k + 1)(u − 1/2))/(k + 1)`, `k ∈ ℕ`, on `ℝ^1`. -/
noncomputable def copulaAtomSin (k : ℕ) (u : Fin 1 → ℝ) : ℝ :=
  Real.sin ((k + 1 : ℝ) * (u 0 - 1 / 2)) / (k + 1 : ℝ)

/-- The derivative `v ↦ cos((k + 1)(u − 1/2)) v` of `θₖ` at `u`. -/
noncomputable def copulaAtomSinFDeriv (k : ℕ) (u : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  Real.cos ((k + 1 : ℝ) * (u 0 - 1 / 2)) • ContinuousLinearMap.proj 0

/-- Evaluation of `copulaAtomSinFDeriv`. -/
theorem copulaAtomSinFDeriv_apply (k : ℕ) (u v : Fin 1 → ℝ) :
    copulaAtomSinFDeriv k u v = Real.cos ((k + 1 : ℝ) * (u 0 - 1 / 2)) * v 0 := rfl

/-- `θₖ` is differentiable with derivative `copulaAtomSinFDeriv k`. -/
theorem hasFDerivAt_copulaAtomSin (k : ℕ) (u : Fin 1 → ℝ) :
    HasFDerivAt (copulaAtomSin k) (copulaAtomSinFDeriv k u) u := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hg : HasDerivAt (fun x : ℝ => Real.sin ((k + 1 : ℝ) * (x - 1 / 2)) / (k + 1 : ℝ))
      (Real.cos ((k + 1 : ℝ) * (u 0 - 1 / 2))) (u 0) := by
    have := ((((hasDerivAt_id (u 0)).sub_const (1 / 2)).const_mul (k + 1 : ℝ)).sin).div_const
      (k + 1 : ℝ)
    refine this.congr_deriv ?_
    simp only [id, mul_one]
    field_simp
  exact hg.comp_hasFDerivAt u (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
    0).hasFDerivAt

/-- `θₖ` is continuously differentiable. -/
theorem continuous_copulaAtomSinFDeriv (k : ℕ) : Continuous (copulaAtomSinFDeriv k) :=
  (Real.continuous_cos.comp (continuous_const.mul ((continuous_apply 0).sub
    continuous_const))).smul continuous_const

/-- The book's derivative bound `sup_u ‖θ̇ₖ(u)‖_∞ ≤ 1`. -/
theorem norm_copulaAtomSinFDeriv_le (k : ℕ) (u : Fin 1 → ℝ) : ‖copulaAtomSinFDeriv k u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [copulaAtomSinFDeriv_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (Real.abs_cos_le_one _) (by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0) (abs_nonneg _) zero_le_one

/-- `|θₖ| ≤ 1/(k + 1)`. -/
theorem abs_copulaAtomSin_le (k : ℕ) (u : Fin 1 → ℝ) : |copulaAtomSin k u| ≤ 1 / (k + 1) := by
  rw [copulaAtomSin, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- The derivatives of `{θₖ}` are not uniformly equicontinuous. -/
theorem not_equicontinuous_copulaAtomSinFDeriv :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ k u v, ‖u - v‖ < ρ →
      ‖copulaAtomSinFDeriv k u - copulaAtomSinFDeriv k v‖ ≤ ε := by
  intro h
  obtain ⟨ρ, hρ, hc⟩ := h 1 one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / ρ)
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hlt : Real.pi / (k + 1) < ρ := by
    rw [div_lt_iff₀ hk1]
    rw [div_lt_iff₀ hρ] at hk
    nlinarith
  set u : Fin 1 → ℝ := fun _ => 1 / 2 + Real.pi / (k + 1)
  set v : Fin 1 → ℝ := fun _ => 1 / 2
  have huv : ‖u - v‖ < ρ := by
    have : u - v = fun _ => Real.pi / (k + 1) := by
      funext j; simp [u, v]
    rw [this, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact hlt
  have h1 := hc k u v huv
  have h2 := (copulaAtomSinFDeriv k u - copulaAtomSinFDeriv k v).le_opNorm (fun _ => 1)
  rw [FunLike.coe_sub, Pi.sub_apply, copulaAtomSinFDeriv_apply,
    copulaAtomSinFDeriv_apply,
    pi_norm_const, norm_one, mul_one] at h2
  have hu : (k + 1 : ℝ) * (u 0 - 1 / 2) = Real.pi := by
    simp only [u]; field_simp; ring
  have hv : (k + 1 : ℝ) * (v 0 - 1 / 2) = 0 := by simp [v]
  rw [hu, hv, Real.cos_pi, Real.cos_zero] at h2
  norm_num at h2
  linarith

/-! ### The sample: pseudo-observations at the two atoms -/

/-- The fraction `s = n⁻¹ #{i : yᵢ ≤ 0}` of sample points at the atom `0`. -/
noncomputable def copulaAtomFrac {n : ℕ} (y : Fin n → Fin 1 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (y i 0)

/-- `0 ≤ s ≤ 1`. -/
theorem copulaAtomFrac_mem_Icc {n : ℕ} (y : Fin n → Fin 1 → ℝ) :
    0 ≤ copulaAtomFrac y ∧ copulaAtomFrac y ≤ 1 := by
  have hb : ∀ i, 0 ≤ (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (y i 0) ∧
      (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (y i 0) ≤ 1 := fun i => by
    by_cases h : y i 0 ≤ 0 <;> simp [h]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hb i).1), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [copulaAtomFrac]
  · rw [copulaAtomFrac, inv_mul_le_iff₀ (by exact_mod_cast hn), mul_one]
    calc ∑ i, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (y i 0) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (hb i).2
      _ = n := by simp

/-- `η₀(0) = 1/2`. -/
theorem margCdf_copulaAtomLaw_zero : margCdf copulaAtomLaw 0 = fun _ => 1 / 2 := by
  funext j
  show copulaAtomLaw.real {x : Fin 1 → ℝ | x j ≤ (0 : Fin 1 → ℝ) j} = 1 / 2
  rw [← integral_indicator_one (measurableSet_le (measurable_pi_apply j) measurable_const),
    integral_copulaAtomLaw]
  norm_num [indicator_apply]

/-- `η₀(1) = 1`. -/
theorem margCdf_copulaAtomLaw_one : margCdf copulaAtomLaw 1 = fun _ => 1 := by
  funext j
  show copulaAtomLaw.real {x : Fin 1 → ℝ | x j ≤ (1 : Fin 1 → ℝ) j} = 1
  rw [← integral_indicator_one (measurableSet_le (measurable_pi_apply j) measurable_const),
    integral_copulaAtomLaw]
  norm_num [indicator_apply]

/-- `η̂ₙ(0) = s`. -/
theorem margEmpCdf_zero_eq_copulaAtomFrac {n : ℕ} (y : Fin n → Fin 1 → ℝ) :
    margEmpCdf y 0 = fun _ => copulaAtomFrac y := by
  funext j
  rw [Subsingleton.elim j 0]
  rfl

/-- `η̂ₙ(1) = 1` for a sample in `{0, 1}`. -/
theorem margEmpCdf_one_of_mem {n : ℕ} (hn : 0 < n) {y : Fin n → Fin 1 → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) : margEmpCdf y 1 = fun _ => 1 := by
  funext j
  rw [Subsingleton.elim j 0]
  show (n : ℝ)⁻¹ * ∑ i, (Iic ((1 : Fin 1 → ℝ) 0)).indicator (1 : ℝ → ℝ) (y i 0) = 1
  have : ∀ i, (Iic ((1 : Fin 1 → ℝ) 0)).indicator (1 : ℝ → ℝ) (y i 0) = 1 := fun i => by
    rcases hy i with h | h <;> simp [h]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast hn.ne')

/-- For a sample in `{0, 1}`, `ℙₙF = s F(0) + (1 − s) F(1)`. -/
theorem inv_mul_sum_eq_copulaAtomFrac {n : ℕ} (hn : 0 < n) {y : Fin n → Fin 1 → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) (F : (Fin 1 → ℝ) → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, F (y i) = copulaAtomFrac y * F 0 + (1 - copulaAtomFrac y) * F 1 := by
  have hpt : ∀ i, F (y i) = (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (y i 0) * F 0 +
      (1 - (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (y i 0)) * F 1 := fun i => by
    rcases hy i with h | h <;> simp [h]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, Finset.sum_sub_distrib, copulaAtomFrac]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

/-- The copula process of the two-point law at `θₖ`:
`√n(Ĉₙθₖ − P₀θₖ(η₀)) = √n(s θₖ(s) + (1/2 − s) θₖ(1))`. -/
theorem copulaAtom_copulaProc_eq {n : ℕ} (hn : 0 < n) {y : Fin n → Fin 1 → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) (k : ℕ) :
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, copulaAtomSin k (margEmpCdf y (y i)) -
      ∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw) =
    Real.sqrt n * (copulaAtomFrac y *
      (Real.sin ((k + 1 : ℝ) * (copulaAtomFrac y - 1 / 2)) / (k + 1)) +
      (1 / 2 - copulaAtomFrac y) * (Real.sin ((k + 1 : ℝ) / 2) / (k + 1))) := by
  rw [inv_mul_sum_eq_copulaAtomFrac hn hy (fun z => copulaAtomSin k (margEmpCdf y z)),
    integral_copulaAtomLaw, margEmpCdf_zero_eq_copulaAtomFrac, margEmpCdf_one_of_mem hn hy,
    margCdf_copulaAtomLaw_zero, margCdf_copulaAtomLaw_one]
  simp only [copulaAtomSin]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    mul_zero, Real.sin_zero, zero_div, mul_one_div]
  ring

/-- `(fₖ + gₖ)(0) = (1 + cos((k + 1)/2))/2`. -/
theorem smoothCopulaInfluence_copulaAtom_zero (k : ℕ) :
    smoothCopulaInfluence copulaAtomLaw (copulaAtomSin k) (copulaAtomSinFDeriv k) 0 =
      (1 + Real.cos ((k + 1 : ℝ) / 2)) / 2 := by
  simp only [smoothCopulaInfluence, Fin.sum_univ_one, integral_copulaAtomLaw,
    margCdf_copulaAtomLaw_zero, margCdf_copulaAtomLaw_one, copulaAtomSinFDeriv_apply,
    copulaAtomSin]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    mul_zero, Real.sin_zero, zero_div, Real.cos_zero, mul_one_div]
  norm_num [indicator_apply]

/-- `(fₖ + gₖ)(1) = θₖ(1) + cos((k + 1)/2)/2`. -/
theorem smoothCopulaInfluence_copulaAtom_one (k : ℕ) :
    smoothCopulaInfluence copulaAtomLaw (copulaAtomSin k) (copulaAtomSinFDeriv k) 1 =
      Real.sin ((k + 1 : ℝ) / 2) / (k + 1) + Real.cos ((k + 1 : ℝ) / 2) / 2 := by
  simp only [smoothCopulaInfluence, Fin.sum_univ_one, integral_copulaAtomLaw,
    margCdf_copulaAtomLaw_zero, margCdf_copulaAtomLaw_one, copulaAtomSinFDeriv_apply,
    copulaAtomSin]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    mul_zero, Real.cos_zero, mul_one_div]
  norm_num [indicator_apply]

/-- `𝔾ₙ(fₖ + gₖ) = √n(s − 1/2)(1/2 − θₖ(1))` for a sample in `{0, 1}`. -/
theorem empProc_smoothCopulaInfluence_copulaAtom {n : ℕ} (hn : 0 < n)
    {y : Fin n → Fin 1 → ℝ} (hy : ∀ i, y i = 0 ∨ y i = 1) (k : ℕ) :
    empProc copulaAtomLaw (smoothCopulaInfluence copulaAtomLaw (copulaAtomSin k)
      (copulaAtomSinFDeriv k)) y =
    Real.sqrt n * (copulaAtomFrac y - 1 / 2) *
      (1 / 2 - Real.sin ((k + 1 : ℝ) / 2) / (k + 1)) := by
  rw [empProc_eq_sqrt_mul, inv_mul_sum_eq_copulaAtomFrac hn hy, integral_copulaAtomLaw,
    smoothCopulaInfluence_copulaAtom_zero, smoothCopulaInfluence_copulaAtom_one]
  ring

/-! ### The standardized count: a central limit lower bound -/

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 1 → ℝ}

/-- The fraction `s` is measurable in the sample. -/
theorem measurable_copulaAtomFrac (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω => copulaAtomFrac (fun i : Fin n => X i ω) :=
  measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    (measurable_one.indicator measurableSet_Iic).comp ((measurable_pi_apply 0).comp (hX i)))

/-- Almost surely every observation is `0` or `1`. -/
theorem ae_copulaAtom_mem [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hP : μ.map (X 0) = copulaAtomLaw) :
    ∀ᵐ ω ∂μ, ∀ i, X i ω = 0 ∨ X i ω = 1 := by
  refine ae_all_iff.2 fun i => ?_
  have hs : MeasurableSet ({0, 1} : Set (Fin 1 → ℝ)) := (Set.toFinite _).measurableSet
  have h0 : copulaAtomLaw ({0, 1} : Set (Fin 1 → ℝ))ᶜ = 0 := by
    simp [copulaAtomLaw, Measure.dirac_apply' _ hs.compl]
  have : (μ.map (X i)) ({0, 1} : Set (Fin 1 → ℝ))ᶜ = 0 := by rw [(hid i).map_eq, hP, h0]
  rw [Measure.map_apply (hX i) hs.compl] at this
  exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun ω hω => by
    simpa [or_iff_not_imp_left] using hω

/-- The event that every observation is `0` or `1` is measurable. -/
theorem measurableSet_copulaAtom_mem (hX : ∀ i, Measurable (X i)) :
    MeasurableSet {ω | ∀ i, X i ω = 0 ∨ X i ω = 1} := by
  have : {ω | ∀ i, X i ω = 0 ∨ X i ω = 1} = ⋂ i, X i ⁻¹' ({0, 1} : Set (Fin 1 → ℝ)) := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun i => hX i (Set.toFinite _).measurableSet

/-- The event that every observation is `0` or `1` has full probability. -/
theorem measure_compl_copulaAtom_mem [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hP : μ.map (X 0) = copulaAtomLaw) :
    μ {ω | ∀ i, X i ω = 0 ∨ X i ω = 1}ᶜ = 0 := by
  exact ae_iff.1 (ae_copulaAtom_mem hX hid hP)

/-- **Anti-concentration of `h = √n(s − 1/2)`** (the central limit theorem and the
portmanteau theorem): `P(1/4 < |h| < 1)` is eventually bounded below by some `η > 0`. -/
theorem copulaAtom_eventually_lt_measure [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = copulaAtomLaw) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ᶠ n : ℕ in atTop, η < μ {ω | 1 / 4 <
      |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => X i ω) - 1 / 2)| ∧
      |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => X i ω) - 1 / 2)| < 1} := by
  set g : (Fin 1 → ℝ) → ℝ := fun x => 2 * (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (x 0) - 1
    with hg
  have hgm : Measurable g := (measurable_const.mul
    ((measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply 0))).sub
      measurable_const
  set ξ : ℕ → Ω → ℝ := fun k ω => g (X k ω) with hξ
  have hind' : iIndepFun ξ μ := hind.comp (fun _ => g) fun _ => hgm
  have hid' : ∀ k, IdentDistrib (ξ k) (ξ 0) μ μ := fun k => (hid k).comp hgm
  have h0 : μ[ξ 0] = 0 := by
    have : ∫ ω, ξ 0 ω ∂μ = ∫ x, g x ∂(μ.map (X 0)) :=
      (integral_map (hX 0).aemeasurable hgm.aestronglyMeasurable).symm
    rw [this, hP, integral_copulaAtomLaw]
    norm_num [hg, indicator_apply]
  have h1 : μ[ξ 0 ^ 2] = 1 := by
    have : ξ 0 ^ 2 = fun _ => (1 : ℝ) := by
      funext ω
      simp only [Pi.pow_apply, hξ, hg]
      by_cases h : X 0 ω 0 ≤ 0 <;> norm_num [h]
    rw [this]
    simp
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (P' := gaussianReal 0 1) (Y := id)
    HasLaw.id h0 h1 hind' hid'
  set G : Set ℝ := {y | 1 / 2 < |y| ∧ |y| < 2} with hG
  have hGo : IsOpen G := (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) continuous_abs).inter
    (isOpen_lt continuous_abs (continuous_const (y := (2 : ℝ))))
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto hGo
  set S : ℕ → Ω → ℝ := fun n ω => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, ξ k ω with hS
  have hSm : ∀ n, Measurable (S n) := fun n =>
    measurable_const.mul (Finset.measurable_sum (Finset.range n) fun k _ => hgm.comp (hX k))
  have hlim' : gaussianReal 0 1 G ≤ liminf (fun n => μ.map (S n) G) atTop := by
    simpa using hlim
  have hpos : 0 < gaussianReal 0 1 G := by
    have hsub : Ioo (1 : ℝ) (3 / 2) ⊆ G := fun y hy => by
      have h1 := hy.1
      have h2 := hy.2
      show 1 / 2 < |y| ∧ |y| < 2
      rw [abs_of_pos (by linarith)]
      constructor <;> linarith
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => ?_) (measure_mono hsub)
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioo] at this
    norm_num at this
  have hrel : ∀ n ω, S n ω =
      2 * (Real.sqrt n * (copulaAtomFrac (fun i : Fin n => X i ω) - 1 / 2)) := by
    intro n ω
    simp only [hS, hξ, hg, copulaAtomFrac]
    rw [Finset.sum_range (fun k => 2 * (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (X k ω 0) - 1),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    set r := Real.sqrt n with hr
    have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    have hn2 : (n : ℝ) = r ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
    rw [hn2]
    field_simp
  refine ⟨gaussianReal 0 1 G / 2, ENNReal.half_pos hpos.ne', ?_⟩
  have hlt : gaussianReal 0 1 G / 2 < liminf (fun n => μ.map (S n) G) atTop :=
    (ENNReal.half_lt_self hpos.ne' (measure_ne_top _ _)).trans_le hlim'
  filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
  rw [Measure.map_apply (hSm n) hGo.measurableSet] at hn
  refine hn.trans_le (measure_mono fun ω hω => ?_)
  have hω' : 1 / 2 < |S n ω| ∧ |S n ω| < 2 := hω
  rw [hrel, abs_mul, abs_two] at hω'
  exact ⟨by linarith [hω'.1], by linarith [hω'.2]⟩

/-! ### Failure of the asymptotic linear expansion -/

/-- **Corollary 3.13.21 fails: the asymptotic linear expansion** (van der Vaart and Wellner
(2023), p. 583, proof). For an i.i.d. sample with law `P₀ = (δ₀ + δ₁)/2` and the class `{θₖ}`,
which satisfies every hypothesis of the corollary (`copulaAtomSin_hypotheses`),
`P(sup_k |√n(Ĉₙθₖ − C₀θₖ) − 𝔾ₙ(fₖ + gₖ)| > 1/8)` does not tend to `0`, with `C₀θ = P₀θ(η₀)`
and the influence functions `fₖ + gₖ` of the book's proof. This is the negation of the
conclusion of `tendsto_measure_sup_copulaSmooth_sub_empProc` (`x = 1/8`) for this class, so
that theorem's added hypothesis of equicontinuous derivatives cannot be dropped. -/
theorem not_tendsto_measure_sup_copulaSmooth_sub_empProc_copulaAtom [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hP : μ.map (X 0) = copulaAtomLaw) :
    ¬ Tendsto (fun n : ℕ => μ {ω | ∃ k, 1 / 8 < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaAtomSin k (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ z, copulaAtomSin k (margCdf (μ.map (X 0)) z) ∂(μ.map (X 0))) -
      empProc (μ.map (X 0)) (smoothCopulaInfluence (μ.map (X 0)) (copulaAtomSin k)
        (copulaAtomSinFDeriv k)) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  intro hT
  obtain ⟨η, hη, hev⟩ := copulaAtom_eventually_lt_measure hX hind hid hP
  have hgood := ae_copulaAtom_mem hX hid hP
  rw [hP] at hT
  obtain ⟨n, hn1, hn2, hn0⟩ :=
    ((hT.eventually (gt_mem_nhds hη)).and (hev.and (eventually_gt_atTop 0))).exists
  refine absurd (hn2.trans_le (measure_mono_ae ?_)) (not_lt.2 hn1.le)
  filter_upwards [hgood] with ω hω hE
  have hE' : 1 / 4 < |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => X i ω) - 1 / 2)| ∧
      |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => X i ω) - 1 / 2)| < 1 := hE
  show ∃ k, 1 / 8 < |_|
  set s := copulaAtomFrac (fun i : Fin n => X i ω) with hs
  set h := Real.sqrt n * (s - 1 / 2) with hh
  have hs01 := copulaAtomFrac_mem_Icc (fun i : Fin n => X i ω)
  have hpos : 0 < |h| / 2 - 1 / 8 := by linarith [hE'.1]
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt n / (|h| / 2 - 1 / 8))
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hkb : Real.sqrt n / (k + 1) < |h| / 2 - 1 / 8 := by
    rw [div_lt_iff₀ hk1]
    rw [div_lt_iff₀ hpos] at hk
    nlinarith
  refine ⟨k, ?_⟩
  rw [copulaAtom_copulaProc_eq hn0 (fun i : Fin n => hω i) k,
    empProc_smoothCopulaInfluence_copulaAtom hn0 (fun i : Fin n => hω i) k]
  set A := Real.sqrt n * (s * (Real.sin ((k + 1 : ℝ) * (s - 1 / 2)) / (k + 1))) with hA
  have heq : Real.sqrt n * (s * (Real.sin ((k + 1 : ℝ) * (s - 1 / 2)) / (k + 1)) +
      (1 / 2 - s) * (Real.sin ((k + 1 : ℝ) / 2) / (k + 1))) -
      Real.sqrt n * (s - 1 / 2) * (1 / 2 - Real.sin ((k + 1 : ℝ) / 2) / (k + 1)) =
      A - h / 2 := by
    rw [hA, hh]; ring
  rw [heq]
  have hAb : |A| ≤ Real.sqrt n / (k + 1) := by
    have hs1 : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs01.1], hs01.2⟩
    calc |A| = Real.sqrt n * (|s| * (|Real.sin ((k + 1 : ℝ) * (s - 1 / 2))| / (k + 1))) := by
          rw [hA, abs_mul, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_pos hk1]
      _ ≤ Real.sqrt n * (1 * (1 / (k + 1))) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = Real.sqrt n / (k + 1) := by ring
  have h2 : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
  have := abs_sub_abs_le_abs_sub (h / 2) A
  rw [abs_sub_comm (h / 2) A, h2] at this
  linarith

end Sample

/-! ### No weak limit in `ℓ^∞(ℕ)` -/

section NoLimit

/-- The bounded continuous function `z ↦ min (d(z, A)) |c|`. -/
noncomputable def copulaAtomCutoff {E : Type*} [PseudoMetricSpace E] (A : Set E) (c : ℝ) :
    E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (infDist z A) |c|, (continuous_infDist_pt A).min continuous_const⟩ |c|
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have hx := le_min (infDist_nonneg (x := x) (s := A)) (abs_nonneg c)
      have hy := le_min (infDist_nonneg (x := y) (s := A)) (abs_nonneg c)
      have hx' := min_le_right (infDist x A) |c|
      have hy' := min_le_right (infDist y A) |c|
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Evaluation of `copulaAtomCutoff`. -/
theorem copulaAtomCutoff_apply {E : Type*} [PseudoMetricSpace E] (A : Set E) (c : ℝ) (z : E) :
    copulaAtomCutoff A c z = min (infDist z A) |c| := rfl

/-- `|n⁻¹ ∑ fᵢ| ≤ B` when every `|fᵢ| ≤ B`. -/
private theorem abs_inv_mul_sum_le_copulaAtom {n : ℕ} (f : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ B) : |(n : ℝ)⁻¹ * ∑ i, f i| ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hB]
  rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by exact_mod_cast hn)]
  calc |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hf i
    _ = n * B := by simp

/-- An element of `ℓ^∞(ℕ)` with `|zₖ| ≤ A/(k + 1)` is a limit of finitely supported ones. -/
private theorem infDist_iUnion_tail_eq_zero (z : LInf ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ k : ℕ, |z k| ≤ A / (k + 1)) :
    infDist z (⋃ M : ℕ, {y : LInf ℕ | ∀ k, M ≤ k → y k = 0}) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) infDist_nonneg
  obtain ⟨M, hM⟩ := exists_nat_gt (A / δ)
  set t : LInf ℕ := ∑ k ∈ Finset.range M, lp.single ∞ k (z k) with ht
  have htj : ∀ j, t j = if j ∈ Finset.range M then z j else 0 := fun j => by
    rw [ht, FunLike.coe_sum, Finset.sum_apply]
    simp only [lp.single_apply]
    exact Finset.sum_pi_single j (fun k => z k) _
  have htU : t ∈ ⋃ M : ℕ, {y : LInf ℕ | ∀ k, M ≤ k → y k = 0} :=
    mem_iUnion.2 ⟨M, fun k hk => by
      rw [htj]
      simp only [Finset.mem_range, ite_eq_right_iff]
      intro h
      omega⟩
  refine (infDist_le_dist_of_mem htU).trans ?_
  rw [dist_eq_norm, zero_add]
  refine lp.norm_le_of_forall_le hδ.le fun j => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, htj]
  split_ifs with hj
  · simp [hδ.le]
  · rw [sub_zero, Real.norm_eq_abs]
    refine (hz j).trans ?_
    have hjM : (M : ℝ) ≤ j := by
      simp only [Finset.mem_range, not_lt] at hj
      exact_mod_cast hj
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    rw [div_le_iff₀ hj1]
    rw [div_lt_iff₀ hδ] at hM
    nlinarith

/-- `|zₖ| ≤ d(z, {y : yⱼ = 0 for j ≥ M})` for `k ≥ M`. -/
private theorem abs_le_infDist_tail (z : LInf ℕ) {M k : ℕ} (hk : M ≤ k) :
    |z k| ≤ infDist z {y : LInf ℕ | ∀ j, M ≤ j → y j = 0} := by
  refine (le_infDist (s := {y : LInf ℕ | ∀ j, M ≤ j → y j = 0})
    ⟨0, fun j _ => rfl⟩).2 fun y hy => ?_
  rw [dist_eq_norm]
  have := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - y) k
  rwa [FunLike.coe_sub, Pi.sub_apply, hy k hk, sub_zero, Real.norm_eq_abs] at this

/-- The deterministic lower bound behind the escape of mass: for `m ≥ 8`,
`1/4 < |r(s − 1/2)| < 1` and `m²/(12r²) + 1/r ≤ 1/32`,
`|r(s sin(m(s − 1/2))/m + (1/2 − s) sin(m/2)/m)| > 1/16`. -/
private theorem copulaAtom_lower_bound {r s m : ℝ} (hr : 0 < r) (hm : 8 ≤ m)
    (h1 : 1 / 4 < |r * (s - 1 / 2)|) (h2 : |r * (s - 1 / 2)| < 1)
    (hc : m ^ 2 / (12 * r ^ 2) + r⁻¹ ≤ 1 / 32) :
    1 / 16 < |r * (s * (Real.sin (m * (s - 1 / 2)) / m) +
      (1 / 2 - s) * (Real.sin (m / 2) / m))| := by
  set d := s - 1 / 2 with hd
  set h := r * d with hh
  have hm0 : 0 < m := by linarith
  set a := Real.sin (m * d) with ha
  set b := Real.sin (m / 2) with hb
  have hsd : s = 1 / 2 + d := by rw [hd]; ring
  set T1 := r / (2 * m) * (a - m * d) with hT1
  set T2 := h * (a / m) with hT2
  set T3 := h * (b / m) with hT3
  have hE : r * (s * (a / m) + (1 / 2 - s) * (b / m)) = h / 2 + T1 + T2 - T3 := by
    rw [hsd, hT1, hT2, hT3, hh]
    field_simp
    ring
  have hdabs : |d| = |h| / r := by
    rw [hh, abs_mul, abs_of_pos hr]; field_simp
  have hh0 : 0 ≤ |h| := abs_nonneg h
  -- `|T1| ≤ m² / (12 r²)`
  have e1 : |a - m * d| ≤ |m * d| ^ 3 / 6 := by
    have := Real.abs_sub_sin_le (m * d)
    rwa [abs_sub_comm] at this
  have hT1b : |T1| ≤ m ^ 2 / (12 * r ^ 2) := by
    have hpos : 0 ≤ r / (2 * m) := by positivity
    calc |T1| = r / (2 * m) * |a - m * d| := by
          rw [hT1, abs_mul, abs_of_nonneg hpos]
      _ ≤ r / (2 * m) * (|m * d| ^ 3 / 6) := mul_le_mul_of_nonneg_left e1 hpos
      _ = m ^ 2 * |h| ^ 3 / (12 * r ^ 2) := by
          rw [abs_mul, abs_of_pos hm0, hdabs]
          field_simp
          ring
      _ ≤ m ^ 2 / (12 * r ^ 2) := by
          gcongr
          calc m ^ 2 * |h| ^ 3 ≤ m ^ 2 * 1 := by
                gcongr
                exact pow_le_one₀ hh0 h2.le
            _ = m ^ 2 := mul_one _
  -- `|T2| ≤ 1 / r`
  have hT2b : |T2| ≤ r⁻¹ := by
    calc |T2| = |h| * (|a| / m) := by rw [hT2, abs_mul, abs_div, abs_of_pos hm0]
      _ ≤ |h| * (|m * d| / m) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Real.abs_sin_le_abs hm0.le) hh0
      _ = |h| ^ 2 / r := by
          rw [abs_mul m d, abs_of_pos hm0, hdabs]
          field_simp
      _ ≤ 1 / r := by
          gcongr
          exact pow_le_one₀ hh0 h2.le
      _ = r⁻¹ := one_div r
  -- `|T3| ≤ |h| / 8`
  have hT3b : |T3| ≤ |h| / 8 := by
    calc |T3| = |h| * (|b| / m) := by rw [hT3, abs_mul, abs_div, abs_of_pos hm0]
      _ ≤ |h| * (1 / m) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ ≤ |h| * (1 / 8) := by
          gcongr
      _ = |h| / 8 := by ring
  rw [hE]
  have key : |h / 2| ≤ |h / 2 + T1 + T2 - T3| + |T1| + |T2| + |T3| := by
    have e : h / 2 = (h / 2 + T1 + T2 - T3) + -T1 + -T2 + T3 := by ring
    calc |h / 2| = |(h / 2 + T1 + T2 - T3) + -T1 + -T2 + T3| := by rw [← e]
      _ ≤ |(h / 2 + T1 + T2 - T3) + -T1 + -T2| + |T3| := abs_add_le _ _
      _ ≤ |(h / 2 + T1 + T2 - T3) + -T1| + |-T2| + |T3| := by gcongr; exact abs_add_le _ _
      _ ≤ |h / 2 + T1 + T2 - T3| + |-T1| + |-T2| + |T3| := by gcongr; exact abs_add_le _ _
      _ = |h / 2 + T1 + T2 - T3| + |T1| + |T2| + |T3| := by rw [abs_neg, abs_neg]
  have hh2 : |h / 2| = |h| / 2 := by rw [abs_div, abs_two]
  rw [hh2] at key
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 1 → ℝ}

/-- **Corollary 3.13.21 fails: no weak limit** (van der Vaart and Wellner (2023), p. 583). For
an i.i.d. sample with law `P₀ = (δ₀ + δ₁)/2`, the copula process `C = (√n(Ĉₙθₖ − C₀θₖ))ₖ`,
`C₀θ = P₀θ(η₀)`, does not converge weakly in `ℓ^∞(ℕ)` (in the library's sense, with outer
expectations) to any Borel probability measure `ν`, tight or not, although the class `{θₖ}`
satisfies every hypothesis of the corollary (`copulaAtomSin_hypotheses`). The process is given
through its coordinates (`hC`); `copulaAtomProc` is such a process
(`not_weakConv_copulaAtomProc`). -/
theorem not_weakConv_copulaSmooth_copulaAtom [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hP : μ.map (X 0) = copulaAtomLaw)
    {C : ℕ → Ω → LInf ℕ}
    (hC : ∀ n ω k, C n ω k = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaAtomSin k (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ z, copulaAtomSin k (margCdf (μ.map (X 0)) z) ∂(μ.map (X 0))))
    (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) C atTop ν := by
  intro hW
  rw [hP] at hC
  set S : ℕ → Set (LInf ℕ) := fun M => {y : LInf ℕ | ∀ k, M ≤ k → y k = 0} with hS
  set U : Set (LInf ℕ) := ⋃ M : ℕ, S M with hU
  -- every path is in the closure of the finitely supported sequences
  have hCb : ∀ n ω k, |C n ω k| ≤ 2 * Real.sqrt n / (k + 1) := by
    intro n ω k
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hB : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
    have ha := abs_inv_mul_sum_le_copulaAtom
      (fun i : Fin n => copulaAtomSin k (margEmpCdf (fun i : Fin n => X i ω) (X i ω))) hB
      fun i => abs_copulaAtomSin_le k _
    have hi : |∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw| ≤ 1 / (k + 1) := by
      rw [integral_copulaAtomLaw, abs_div, abs_two]
      have := abs_add_le (copulaAtomSin k (margCdf copulaAtomLaw 0))
        (copulaAtomSin k (margCdf copulaAtomLaw 1))
      linarith [abs_copulaAtomSin_le k (margCdf copulaAtomLaw 0),
        abs_copulaAtomSin_le k (margCdf copulaAtomLaw 1)]
    rw [hC, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt n * |(n : ℝ)⁻¹ * ∑ i : Fin n,
          copulaAtomSin k (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
          ∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw| ≤
          Real.sqrt n * (1 / (k + 1) + 1 / (k + 1)) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add ha hi)
      _ = 2 * Real.sqrt n / (k + 1) := by ring
  have hCU : ∀ n ω, infDist (C n ω) U = 0 := fun n ω =>
    infDist_iUnion_tail_eq_zero (C n ω) (by positivity) (hCb n ω)
  -- step 1: the limit charges only the closure of the finitely supported sequences
  have hint0 : ∫ z, copulaAtomCutoff U 1 z ∂ν = 0 := by
    have h := hW (copulaAtomCutoff U 1)
    have hz : ∀ n, outerExp μ (fun ω => copulaAtomCutoff U 1 (C n ω)) = 0 := fun n => by
      have : (fun ω => copulaAtomCutoff U 1 (C n ω)) = fun _ => 0 := by
        funext ω
        rw [copulaAtomCutoff_apply, hCU, abs_one, min_eq_left zero_le_one]
      rw [this, outerExp_const]
    simp only [hz] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hae : ∀ᵐ z ∂ν, infDist z U = 0 := by
    have hnn : 0 ≤ fun z => copulaAtomCutoff U 1 z := fun z => by
      show (0 : ℝ) ≤ copulaAtomCutoff U 1 z
      rw [copulaAtomCutoff_apply]; exact le_min infDist_nonneg (abs_nonneg _)
    have := (integral_eq_zero_iff_of_nonneg hnn
      ((copulaAtomCutoff U 1).integrable ν)).1 hint0
    filter_upwards [this] with z hz
    rw [copulaAtomCutoff_apply, abs_one, Pi.zero_apply] at hz
    rcases (min_eq_iff.1 hz) with h | h
    · exact h.1
    · exact absurd h.1 one_ne_zero
  -- step 2: the tail cutoffs integrate to zero in the limit `M → ∞`
  have hlim0 : Tendsto (fun M : ℕ => ∫ z, copulaAtomCutoff (S M) (1 / 16) z ∂ν) atTop
      (𝓝 0) := by
    have hpt : ∀ᵐ z ∂ν, Tendsto (fun M : ℕ => copulaAtomCutoff (S M) (1 / 16) z) atTop
        (𝓝 0) := by
      filter_upwards [hae] with z hz
      have hU0 : U.Nonempty := ⟨0, mem_iUnion.2 ⟨0, fun k _ => rfl⟩⟩
      have hd : Tendsto (fun M : ℕ => infDist z (S M)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨y, hyU, hyd⟩ := (infDist_lt_iff hU0).1 (hz.trans_lt hδ)
        obtain ⟨M₀, hM₀⟩ := mem_iUnion.1 hyU
        refine ⟨M₀, fun M hM => ?_⟩
        have hyS : y ∈ S M := fun k hk => hM₀ k (hM.trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
        exact (infDist_le_dist_of_mem hyS).trans_lt hyd
      refine squeeze_zero (fun M => ?_) (fun M => ?_) hd
      · rw [copulaAtomCutoff_apply]; exact le_min infDist_nonneg (abs_nonneg _)
      · rw [copulaAtomCutoff_apply]; exact min_le_left _ _
    have := tendsto_integral_of_dominated_convergence (fun _ => |(1 / 16 : ℝ)|)
      (fun M => (copulaAtomCutoff (S M) (1 / 16)).continuous.aestronglyMeasurable)
      (integrable_const _) (fun M => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, copulaAtomCutoff_apply,
          abs_of_nonneg (le_min infDist_nonneg (abs_nonneg _))]
        exact min_le_right _ _) hpt
    simpa using this
  -- step 3: a uniform lower bound from the central limit theorem
  obtain ⟨η, hη, hev⟩ := copulaAtom_eventually_lt_measure hX hind hid hP
  have hηtop : η ≠ ⊤ := by
    obtain ⟨n, hn⟩ := hev.exists
    exact (hn.trans_le prob_le_one).ne_top
  set Ω₀ : Set Ω := {ω | ∀ i, X i ω = 0 ∨ X i ω = 1} with hΩ₀
  have hΩ₀m : MeasurableSet Ω₀ := measurableSet_copulaAtom_mem hX
  have hΩ₀c : μ Ω₀ᶜ = 0 := measure_compl_copulaAtom_mem hX hid hP
  have hlow : ∀ M : ℕ, 7 ≤ M →
      1 / 16 * η.toReal ≤ ∫ z, copulaAtomCutoff (S M) (1 / 16) z ∂ν := by
    intro M hM
    set m : ℝ := M + 1 with hm
    have hm8 : 8 ≤ m := by
      have : (7 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hrate : Tendsto (fun n : ℕ => m ^ 2 / (12 * Real.sqrt n ^ 2) + (Real.sqrt n)⁻¹)
        atTop (𝓝 0) := by
      have e : (fun n : ℕ => m ^ 2 / (12 * Real.sqrt n ^ 2) + (Real.sqrt n)⁻¹) =
          fun n : ℕ => m ^ 2 / 12 / n + (Real.sqrt n)⁻¹ := by
        funext n
        rw [Real.sq_sqrt (Nat.cast_nonneg n), div_div]
      rw [e]
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (m ^ 2 / 12)).add
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have hrate' := (tendsto_order.1 hrate).2 (1 / 32) (by norm_num)
    refine ge_of_tendsto (hW (copulaAtomCutoff (S M) (1 / 16))) ?_
    filter_upwards [hev, hrate', eventually_gt_atTop 0] with n hn hrn hn0
    set E : Set Ω := {ω | 1 / 4 <
      |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => X i ω) - 1 / 2)| ∧
      |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => X i ω) - 1 / 2)| < 1} with hE
    have hEm : MeasurableSet E := by
      have hf : Measurable fun ω =>
          |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => X i ω) - 1 / 2)| :=
        continuous_abs.measurable.comp
          (measurable_const.mul ((measurable_copulaAtomFrac hX n).sub measurable_const))
      exact (measurableSet_lt (measurable_const (a := (1 / 4 : ℝ))) hf).inter
        (measurableSet_lt hf (measurable_const (a := (1 : ℝ))))
    set T : Ω → ℝ := (E ∩ Ω₀).indicator fun _ => (1 / 16 : ℝ) with hT
    have hTle : T ≤ fun ω => copulaAtomCutoff (S M) (1 / 16) (C n ω) := by
      intro ω
      simp only [hT]
      by_cases hω : ω ∈ E ∩ Ω₀
      · rw [indicator_of_mem hω, copulaAtomCutoff_apply,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
        refine le_min ?_ le_rfl
        refine le_trans ?_ (abs_le_infDist_tail (C n ω) (le_refl M))
        rw [hC, copulaAtom_copulaProc_eq hn0 (fun i : Fin n => hω.2 i) M]
        have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
        have hl := copulaAtom_lower_bound (s := copulaAtomFrac (fun i : Fin n => X i ω)) hr hm8
          hω.1.1 hω.1.2 hrn.le
        rw [hm] at hl
        exact hl.le
      · rw [indicator_of_notMem hω, copulaAtomCutoff_apply]
        exact le_min infDist_nonneg (abs_nonneg _)
    have hTb : IsBoundedMap T := ⟨1 / 16, fun ω => by
      simp only [hT]
      by_cases hω : ω ∈ E ∩ Ω₀
      · rw [indicator_of_mem hω]; norm_num
      · rw [indicator_of_notMem hω]; norm_num⟩
    have hCb' : IsBoundedMap fun ω => copulaAtomCutoff (S M) (1 / 16) (C n ω) :=
      ⟨1 / 16, fun ω => by
        show |copulaAtomCutoff (S M) (1 / 16) (C n ω)| ≤ 1 / 16
        rw [copulaAtomCutoff_apply, abs_of_nonneg (le_min infDist_nonneg (abs_nonneg _))]
        exact (min_le_right _ _).trans (by norm_num)⟩
    refine le_trans ?_ (outerExp_mono hTb hCb' hTle)
    rw [outerExp_eq_integral hTb (measurable_const.indicator (hEm.inter hΩ₀m)), hT,
      integral_indicator_const _ (hEm.inter hΩ₀m), smul_eq_mul, mul_comm]
    gcongr
    rw [measureReal_def, measure_inter_conull hΩ₀c]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hn.le
  have hfin := ge_of_tendsto hlim0 ((eventually_ge_atTop 7).mono hlow)
  have hpos : 0 < 1 / 16 * η.toReal := mul_pos (by norm_num) (ENNReal.toReal_pos hη.ne' hηtop)
  linarith

end NoLimit

/-! ### The hypotheses of the corollary hold -/

section Hypotheses

/-- `θₖ` is continuous. -/
theorem continuous_copulaAtomSin (k : ℕ) : Continuous (copulaAtomSin k) :=
  (Real.continuous_sin.comp (continuous_const.mul ((continuous_apply 0).sub
    continuous_const))).div_const _

/-- A sequence of functions with `|fₖ| ≤ 1/(k + 1)` has `L₂(Q)`-packing numbers
`D(δ) ≤ ⌈2/δ⌉ + 1`: at most one member of a `δ`-separated set has index `k ≥ ⌈2/δ⌉`. -/
theorem lpPackingNumber_two_range_le_of_abs_le {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {f : ℕ → α → ℝ} (hfm : ∀ k, Measurable (f k))
    (hf : ∀ k x, |f k x| ≤ 1 / (k + 1)) {δ : ℝ} (hδ : 0 < δ) :
    lpPackingNumber 2 Q (ENNReal.ofReal δ) (range f) ≤ (⌈2 / δ⌉₊ : ℕ∞) + 1 := by
  set N := ⌈2 / δ⌉₊ with hN
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hpair => ?_
  have hsub : S ⊆ f '' (Finset.range N : Set ℕ) ∪ (S ∩ f '' {k | N ≤ k}) := by
    intro g hg
    obtain ⟨k, rfl⟩ := hS hg
    by_cases hk : k < N
    · exact Or.inl ⟨k, by simpa using hk, rfl⟩
    · exact Or.inr ⟨hg, k, not_lt.1 hk, rfl⟩
  have hb' : ∀ i, N ≤ i → 1 / ((i : ℝ) + 1) ≤ δ / 2 := fun i hi => by
    have h1 : 2 / δ ≤ N := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ i := by exact_mod_cast hi
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  have hone : (S ∩ f '' {k | N ≤ k}).encard ≤ 1 := by
    refine Set.encard_le_one_iff.2 fun a b ha hb => ?_
    by_contra hab
    have hlt := hpair ha.1 hb.1 hab
    obtain ⟨j, hj, rfl⟩ := ha.2
    obtain ⟨k, hk, rfl⟩ := hb.2
    refine absurd hlt (not_lt.2 ?_)
    calc eLpNorm (f j - f k) 2 Q ≤ Q univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal δ :=
          eLpNorm_le_of_ae_bound ((hfm j).sub (hfm k)).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Pi.sub_apply, Real.norm_eq_abs]
              refine (abs_sub _ _).trans ?_
              linarith [hf j x, hf k x, hb' j hj, hb' k hk])
      _ = ENNReal.ofReal δ := by simp
  calc S.encard ≤ (f '' (Finset.range N : Set ℕ) ∪ (S ∩ f '' {k | N ≤ k})).encard :=
        Set.encard_le_encard hsub
    _ ≤ (f '' (Finset.range N : Set ℕ)).encard + (S ∩ f '' {k | N ≤ k}).encard :=
        Set.encard_union_le _ _
    _ ≤ N + 1 := by
        gcongr
        exact (Set.encard_image_le _ _).trans
          (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range])

/-- **Uniform entropy of a sequence with `|fₖ| ≤ 1/(k + 1)`**, envelope `1`: the library's
`J(τ, {fₖ} | 1, L₂) ≤ √(log 5 + 2) τ + 2 √τ` for `τ ≥ 0`. -/
theorem uniformEntropyIntegral_range_le_of_abs_le {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hfm : ∀ k, Measurable (f k)) (hf : ∀ k x, |f k x| ≤ 1 / (k + 1))
    (τ : ℝ) :
    uniformEntropyIntegral (range f) (fun _ => 1) τ ≤
      ENNReal.ofReal (Real.sqrt (Real.log (1 + 4) + 2 * 1) * τ.toNNReal +
        2 * Real.sqrt (1 * 1) * Real.sqrt τ.toNNReal) := by
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y with hQ
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hF : (eLpNorm (fun _ : α => (1 : ℝ)) 2 Q).toReal = 1 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero Q)]
    simp
  set D : ℝ → ℝ≥0∞ := fun u => (lpPackingNumber 2 Q
    ((u * (eLpNorm (fun _ : α => (1 : ℝ)) 2 Q).toReal).toNNReal : ℝ≥0∞) (range f) : ℝ≥0∞)
  have hanti : ∀ u v : ℝ, 0 < u → u ≤ v → D v ≤ D u := by
    intro u v _ huv
    refine ENat.toENNReal_le.2 (iSup₂_mono fun S _ => iSup_mono' fun hS => ⟨?_, le_rfl⟩)
    refine Set.Pairwise.mono' (fun f g hfg => lt_of_le_of_lt ?_ hfg) hS
    exact_mod_cast Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right huv ENNReal.toReal_nonneg)
  have hD : ∀ u : ℝ, 0 < u → u < 1 → D u ≤ ENNReal.ofReal (4 * (1 / u) ^ (1 : ℝ)) := by
    intro u hu0 hu1
    have h := lpPackingNumber_two_range_le_of_abs_le Q hfm hf hu0
    have hc : (⌈2 / u⌉₊ : ℝ) + 1 ≤ 4 * (1 / u) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 / u)
      have h2 : 1 ≤ 1 / u := by rw [le_div_iff₀ hu0]; linarith
      have h3 : 2 / u = 2 * (1 / u) := by ring
      linarith
    calc D u = (lpPackingNumber 2 Q (ENNReal.ofReal u) (range f) : ℝ≥0∞) := by
          simp only [D, hF, mul_one]; rfl
      _ ≤ (((⌈2 / u⌉₊ : ℕ∞) + 1 : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 h
      _ = ENNReal.ofReal ((⌈2 / u⌉₊ : ℝ) + 1) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast]
          simp
      _ ≤ ENNReal.ofReal (4 * (1 / u) ^ (1 : ℝ)) := ENNReal.ofReal_le_ofReal hc
  have hJ := setLIntegral_youngInv_psiExp_two_le hanti (by norm_num : (0 : ℝ) ≤ 4) zero_le_one
    hD τ.toNNReal
  refine le_trans ?_ hJ
  exact lintegral_mono_set (Ioc_subset_Ioc_right (Real.le_coe_toNNReal τ))

/-- The class `{θₖ ∘ g}` has uniform entropy integral `J(τ) → 0` as `τ ↓ 0`, for any
measurable `g` (in particular the restrictions to closed balls). -/
theorem tendsto_uniformEntropyIntegral_copulaAtomSin {β : Type*} [MeasurableSpace β]
    {g : β → Fin 1 → ℝ} (hg : Measurable g) :
    Tendsto (uniformEntropyIntegral (range fun k => fun u => copulaAtomSin k (g u))
      fun _ => 1) (𝓝[>] 0) (𝓝 0) := by
  have hb := uniformEntropyIntegral_range_le_of_abs_le (f := fun k u => copulaAtomSin k (g u))
    (fun k => (continuous_copulaAtomSin k).measurable.comp hg)
    (fun k x => abs_copulaAtomSin_le k _)
  have hc : Continuous fun τ : ℝ => Real.sqrt (Real.log (1 + 4) + 2 * 1) * (τ.toNNReal : ℝ) +
      2 * Real.sqrt (1 * 1) * Real.sqrt (τ.toNNReal : ℝ) := by
    have h1 : Continuous fun τ : ℝ => (τ.toNNReal : ℝ) :=
      NNReal.continuous_coe.comp continuous_real_toNNReal
    exact (continuous_const.mul h1).add (continuous_const.mul (Real.continuous_sqrt.comp h1))
  have hlim : Tendsto (fun τ : ℝ => ENNReal.ofReal (Real.sqrt (Real.log (1 + 4) + 2 * 1) *
      (τ.toNNReal : ℝ) + 2 * Real.sqrt (1 * 1) * Real.sqrt (τ.toNNReal : ℝ))) (𝓝[>] 0)
      (𝓝 0) := by
    have := ((ENNReal.continuous_ofReal.comp hc).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    all_goals simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hb

/-- **Every hypothesis of Corollary 3.13.21 holds for the class `{θₖ}`** (van der Vaart and
Wellner (2023), p. 583): each `θₖ` is continuously differentiable with `‖θ̇ₖ‖ ≤ 1` (in dimension
one the book's `sup_u ‖θ̇(u)‖_∞ ≤ 1`) and `|θₖ| ≤ 1` (envelope `1`); the index set `ℕ` is
countable (so the class is suitably measurable); the uniform entropy integral with envelope `1`
is finite at `1` for the restrictions to `[0, 1]` (the book's `J(1, Θ | 1, L₂) < ∞`) and tends to
`0` at `0` for the restrictions to every closed ball (the library's form). The only hypothesis
of the library's `tendsto_measure_sup_copulaSmooth_sub_empProc` concerning the class that fails
is the uniform equicontinuity of the derivatives, an addition to the book. -/
theorem copulaAtomSin_hypotheses :
    (∀ k u, HasFDerivAt (copulaAtomSin k) (copulaAtomSinFDeriv k u) u) ∧
    (∀ k, Continuous (copulaAtomSinFDeriv k)) ∧
    (∀ k u, ‖copulaAtomSinFDeriv k u‖ ≤ 1) ∧
    (∀ k u, |copulaAtomSin k u| ≤ 1) ∧
    (∀ R : ℝ, Tendsto (uniformEntropyIntegral
      (range fun k => fun u : closedBall (0 : Fin 1 → ℝ) R => copulaAtomSin k u) fun _ => 1)
      (𝓝[>] 0) (𝓝 0)) ∧
    uniformEntropyIntegral (range fun k =>
      fun u : (univ.pi fun _ => Icc (0 : ℝ) 1 : Set (Fin 1 → ℝ)) => copulaAtomSin k u)
      (fun _ => 1) 1 < ⊤ ∧
    ¬ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ k u v, ‖u - v‖ < ρ →
      ‖copulaAtomSinFDeriv k u - copulaAtomSinFDeriv k v‖ ≤ ε := by
  refine ⟨hasFDerivAt_copulaAtomSin, continuous_copulaAtomSinFDeriv,
    norm_copulaAtomSinFDeriv_le, fun k u => (abs_copulaAtomSin_le k u).trans ?_,
    fun R => tendsto_uniformEntropyIntegral_copulaAtomSin measurable_subtypeVal, ?_,
    not_equicontinuous_copulaAtomSinFDeriv⟩
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · exact (uniformEntropyIntegral_range_le_of_abs_le
      (f := fun k (u : (univ.pi fun _ => Icc (0 : ℝ) 1 : Set (Fin 1 → ℝ))) =>
        copulaAtomSin k u)
      (fun k => (continuous_copulaAtomSin k).measurable.comp measurable_subtypeVal)
      (fun k x => abs_copulaAtomSin_le k _) 1).trans_lt ENNReal.ofReal_lt_top

end Hypotheses

/-! ### The process exists; the reading with the uniform copula -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 1 → ℝ}

/-- The coordinates of the copula process are bounded by `2√n`. -/
theorem abs_copulaAtom_copulaProc_le {n : ℕ} (y : Fin n → Fin 1 → ℝ) (k : ℕ) :
    |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, copulaAtomSin k (margEmpCdf y (y i)) -
      ∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw)| ≤ 2 * Real.sqrt n := by
  have hB : (0 : ℝ) ≤ 1 := zero_le_one
  have hk : ∀ u, |copulaAtomSin k u| ≤ 1 := fun u =>
    (abs_copulaAtomSin_le k u).trans (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have ha := abs_inv_mul_sum_le_copulaAtom
    (fun i => copulaAtomSin k (margEmpCdf y (y i))) hB fun i => hk _
  have hi : |∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw| ≤ 1 := by
    rw [integral_copulaAtomLaw, abs_div, abs_two]
    have := abs_add_le (copulaAtomSin k (margCdf copulaAtomLaw 0))
      (copulaAtomSin k (margCdf copulaAtomLaw 1))
    linarith [hk (margCdf copulaAtomLaw 0), hk (margCdf copulaAtomLaw 1)]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt n * |(n : ℝ)⁻¹ * ∑ i, copulaAtomSin k (margEmpCdf y (y i)) -
        ∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw| ≤
        Real.sqrt n * (1 + 1) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add ha hi)
    _ = 2 * Real.sqrt n := by ring

/-- The copula process `(√n(Ĉₙθₖ − C₀θₖ))ₖ` of the two-point law, as an element of
`ℓ^∞(ℕ)`. -/
noncomputable def copulaAtomProc (X : ℕ → Ω → Fin 1 → ℝ) (n : ℕ) (ω : Ω) : LInf ℕ :=
  ⟨fun k => Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaAtomSin k (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw),
    memℓp_infty_iff.2 ⟨2 * Real.sqrt n, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs]
      exact abs_copulaAtom_copulaProc_le _ k⟩⟩

omit [MeasurableSpace Ω] in
/-- The coordinates of `copulaAtomProc`. -/
theorem copulaAtomProc_apply (X : ℕ → Ω → Fin 1 → ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :
    copulaAtomProc X n ω k = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaAtomSin k (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw) := rfl

/-- `not_weakConv_copulaSmooth_copulaAtom` for the process `copulaAtomProc`, which satisfies its
coordinate hypothesis. -/
theorem not_weakConv_copulaAtomProc [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = copulaAtomLaw) (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) (copulaAtomProc X) atTop ν :=
  not_weakConv_copulaSmooth_copulaAtom hX hind hid hP (fun n ω k => by
    rw [copulaAtomProc_apply, hP]) ν

/-- `s sin(s − 1/2) + (1 − s) sin(1/2) ≥ 1/8` on `[0, 1]`. -/
private theorem copulaAtom_sin_avg_ge {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    1 / 8 ≤ s * Real.sin (s - 1 / 2) + (1 - s) * Real.sin (1 / 2) := by
  have hs12 : 15 / 32 ≤ Real.sin (1 / 2) := by
    have := Real.sin_ge_sub_cube (x := 1 / 2) (by norm_num)
    norm_num at this ⊢
    linarith
  rcases le_total s (1 / 2) with hs | hs
  · have hsin : s - 1 / 2 ≤ Real.sin (s - 1 / 2) := Real.le_sin (by linarith)
    have e1 : s * (s - 1 / 2) ≤ s * Real.sin (s - 1 / 2) := mul_le_mul_of_nonneg_left hsin h0
    have e2 : (1 - s) * (15 / 32) ≤ (1 - s) * Real.sin (1 / 2) :=
      mul_le_mul_of_nonneg_left hs12 (by linarith)
    nlinarith
  · have hx0 : 0 ≤ s - 1 / 2 := by linarith
    have hsin := Real.sin_ge_sub_cube hx0
    have hcube : (s - 1 / 2) ^ 3 / 6 ≤ (s - 1 / 2) / 16 := by
      have : (s - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have e1 : s * (15 / 16 * (s - 1 / 2)) ≤ s * Real.sin (s - 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have e2 : (1 - s) * (15 / 32) ≤ (1 - s) * Real.sin (1 / 2) :=
      mul_le_mul_of_nonneg_left hs12 (by linarith)
    nlinarith

/-- **Any nonpositive centring of the `θ₀`-coordinate fails.** For `θ₀(u) = sin(u − 1/2)`,
`Ĉₙθ₀ ≥ 1/8` almost surely, so `√n(Ĉₙθ₀ − c) ≥ √n/8` for every `c ≤ 0`, and no process whose
`θ₀`-coordinate is `√n(Ĉₙθ₀ − c)` converges weakly in `ℓ^∞(ℕ)`. -/
theorem not_weakConv_copulaAtom_of_centering_nonpos [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = copulaAtomLaw) {c : ℝ} (hc : c ≤ 0) {C : ℕ → Ω → LInf ℕ}
    (hC : ∀ n ω, C n ω 0 = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaAtomSin 0 (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) - c))
    (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) C atTop ν := by
  intro hW
  set Ω₀ : Set Ω := {ω | ∀ i, X i ω = 0 ∨ X i ω = 1} with hΩ₀
  have hΩ₀m : MeasurableSet Ω₀ := measurableSet_copulaAtom_mem hX
  have hΩ₀c : μ Ω₀ᶜ = 0 := measure_compl_copulaAtom_mem hX hid hP
  have hlow : ∀ n : ℕ, 0 < n → ∀ ω ∈ Ω₀, Real.sqrt n / 8 ≤ C n ω 0 := by
    intro n hn ω hω
    have hy : ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1 := fun i => hω i
    rw [hC, inv_mul_sum_eq_copulaAtomFrac hn hy
      (fun z => copulaAtomSin 0 (margEmpCdf (fun i : Fin n => X i ω) z)),
      margEmpCdf_zero_eq_copulaAtomFrac, margEmpCdf_one_of_mem hn hy]
    have hs := copulaAtomFrac_mem_Icc (fun i : Fin n => X i ω)
    have := copulaAtom_sin_avg_ge hs.1 hs.2
    simp only [copulaAtomSin, Nat.cast_zero, zero_add, one_mul, div_one]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have hsq := Real.sqrt_nonneg (n : ℝ)
    have hcn := mul_nonneg hsq (neg_nonneg.2 hc)
    nlinarith
  set A : ℕ → Set (LInf ℕ) := fun R => {y : LInf ℕ | y 0 ≤ R} with hA
  have hge : ∀ R : ℕ, 1 ≤ ∫ z, copulaAtomCutoff (A R) 1 z ∂ν := by
    intro R
    have hgrow : Tendsto (fun n : ℕ => Real.sqrt n / 8) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    refine ge_of_tendsto (hW (copulaAtomCutoff (A R) 1)) ?_
    filter_upwards [hgrow.eventually_ge_atTop ((R : ℝ) + 1), eventually_gt_atTop 0]
      with n hnR hn0
    set T : Ω → ℝ := Ω₀.indicator fun _ => (1 : ℝ) with hT
    have hTle : T ≤ fun ω => copulaAtomCutoff (A R) 1 (C n ω) := by
      intro ω
      simp only [hT]
      by_cases hω : ω ∈ Ω₀
      · rw [indicator_of_mem hω, copulaAtomCutoff_apply, abs_one]
        refine le_min ?_ le_rfl
        refine (le_infDist ⟨0, show (0 : LInf ℕ) 0 ≤ R by simp⟩).2 fun y hy => ?_
        have hy' : y 0 ≤ R := hy
        rw [dist_eq_norm]
        have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (C n ω - y) 0
        rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h1
        have h2 := le_abs_self (C n ω 0 - y 0)
        linarith [hlow n hn0 ω hω]
      · rw [indicator_of_notMem hω, copulaAtomCutoff_apply]
        exact le_min infDist_nonneg (abs_nonneg _)
    have hTb : IsBoundedMap T := ⟨1, fun ω => by
      simp only [hT]
      by_cases hω : ω ∈ Ω₀
      · rw [indicator_of_mem hω]; norm_num
      · rw [indicator_of_notMem hω]; norm_num⟩
    have hCb : IsBoundedMap fun ω => copulaAtomCutoff (A R) 1 (C n ω) :=
      ⟨1, fun ω => by
        show |copulaAtomCutoff (A R) 1 (C n ω)| ≤ 1
        rw [copulaAtomCutoff_apply, abs_of_nonneg (le_min infDist_nonneg (abs_nonneg _)),
          abs_one]
        exact min_le_right _ _⟩
    refine le_trans ?_ (outerExp_mono hTb hCb hTle)
    rw [outerExp_eq_integral hTb (measurable_const.indicator hΩ₀m), hT,
      integral_indicator_const _ hΩ₀m, smul_eq_mul, mul_one, measureReal_def,
      (prob_compl_eq_zero_iff hΩ₀m).1 hΩ₀c, ENNReal.toReal_one]
  have hlim0 : Tendsto (fun R : ℕ => ∫ z, copulaAtomCutoff (A R) 1 z ∂ν) atTop (𝓝 0) := by
    have hpt : ∀ z : LInf ℕ, Tendsto (fun R : ℕ => copulaAtomCutoff (A R) 1 z) atTop
        (𝓝 0) := by
      intro z
      obtain ⟨R₀, hR₀⟩ := exists_nat_ge (z 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop R₀] with R hR
      have hz : z ∈ A R := by
        show z 0 ≤ R
        exact hR₀.trans (by exact_mod_cast hR)
      rw [copulaAtomCutoff_apply, infDist_zero_of_mem hz, abs_one, min_eq_left zero_le_one]
    have := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun R => (copulaAtomCutoff (A R) 1).continuous.aestronglyMeasurable)
      (integrable_const (μ := ν) _) (fun R => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, copulaAtomCutoff_apply,
          abs_of_nonneg (le_min infDist_nonneg (abs_nonneg _)), abs_one]
        exact min_le_right _ _) (ae_of_all _ hpt)
    simpa using this
  have := ge_of_tendsto hlim0 (Eventually.of_forall hge)
  linarith

/-- **The reading with the uniform copula fails.** Sklar's theorem gives, in dimension one, only
the uniform law on `[0, 1]` as copula; with `C₀θ = ∫₀¹ θ(u) du` the `θ₀`-coordinate escapes to
infinity (`∫₀¹ θ₀ = 0`). -/
theorem not_weakConv_copulaAtom_uniformCopula [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = copulaAtomLaw) {C : ℕ → Ω → LInf ℕ}
    (hC : ∀ n ω, C n ω 0 = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaAtomSin 0 (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ u in (0 : ℝ)..1, copulaAtomSin 0 (fun _ => u)))
    (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) C atTop ν := by
  have hint : ∫ u in (0 : ℝ)..1, copulaAtomSin 0 (fun _ => u) = 0 := by
    simp only [copulaAtomSin, Nat.cast_zero, zero_add, one_mul, div_one]
    rw [intervalIntegral.integral_comp_sub_right (fun x => Real.sin x), integral_sin]
    norm_num
  exact not_weakConv_copulaAtom_of_centering_nonpos hX hid hP hint.le hC ν

/-- The measure `dC₀ = (δ₀ + δ_{1/2})/2` on `ℝ^1` of the book's copula
`C₀(u) = η₀(η₀⁻¹(u))` of `P₀ = (δ₀ + δ₁)/2` (`copulaAtomCheckerboard_real_le_eq`). -/
noncomputable def copulaAtomCheckerboard : Measure (Fin 1 → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac fun _ => 1 / 2)

/-- `∫ F dC₀ = (F(0) + F(1/2))/2`. -/
theorem integral_copulaAtomCheckerboard (F : (Fin 1 → ℝ) → ℝ) :
    ∫ x, F x ∂copulaAtomCheckerboard = (F 0 + F fun _ => 1 / 2) / 2 := by
  rw [copulaAtomCheckerboard, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, smul_eq_mul, ENNReal.toReal_inv]
  norm_num
  ring

/-- The distribution function of `P₀`: `η₀(t) = 1{0 ≤ t}/2 + 1{1 ≤ t}/2`. -/
theorem margCdf_copulaAtomLaw_const (t : ℝ) :
    margCdf copulaAtomLaw (fun _ => t) 0 =
      (if 0 ≤ t then 1 / 2 else 0) + (if 1 ≤ t then 1 / 2 else 0) := by
  show copulaAtomLaw.real {x : Fin 1 → ℝ | x 0 ≤ t} = _
  rw [← integral_indicator_one (measurableSet_le (measurable_pi_apply 0) measurable_const),
    integral_copulaAtomLaw]
  simp only [indicator_apply, Set.mem_ofPred_eq, Pi.zero_apply, Pi.one_apply]
  split_ifs <;> norm_num

/-- **`copulaAtomCheckerboard` is the book's copula** (van der Vaart and Wellner (2023), p. 582,
`C(u) = η(η⁻¹(u))` with the quantile function `η⁻¹(u) = inf {t : η(t) ≥ u}`): its distribution
function equals `η₀(η₀⁻¹(u))` at every `u ∈ (0, 1)` other than the jump point `1/2`. -/
theorem copulaAtomCheckerboard_real_le_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hu : u ≠ 1 / 2) :
    copulaAtomCheckerboard.real {x : Fin 1 → ℝ | x 0 ≤ u} =
      margCdf copulaAtomLaw (fun _ => sInf {t : ℝ | u ≤ margCdf copulaAtomLaw (fun _ => t) 0}) 0 :=
    by
  rw [← integral_indicator_one (measurableSet_le (measurable_pi_apply 0) measurable_const),
    integral_copulaAtomCheckerboard]
  simp only [margCdf_copulaAtomLaw_const]
  rcases lt_or_gt_of_ne hu with h | h
  · have hset : {t : ℝ | u ≤ (if 0 ≤ t then 1 / 2 else 0) + (if 1 ≤ t then 1 / 2 else 0)} =
        Ici 0 := by
      refine Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
      · change u ≤ _ at ht
        change 0 ≤ t
        split_ifs at ht <;> linarith
      · change 0 ≤ t at ht
        change u ≤ _
        split_ifs <;> linarith
    rw [hset, csInf_Ici]
    have h' : ¬ (1 / 2 : ℝ) ≤ u := not_le.2 h
    norm_num [indicator_apply, hu0.le, h']
  · have hset : {t : ℝ | u ≤ (if 0 ≤ t then 1 / 2 else 0) + (if 1 ≤ t then 1 / 2 else 0)} =
        Ici 1 := by
      refine Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
      · change u ≤ _ at ht
        change 1 ≤ t
        split_ifs at ht <;> linarith
      · change 1 ≤ t at ht
        change u ≤ _
        split_ifs <;> linarith
    rw [hset, csInf_Ici]
    norm_num [indicator_apply, hu0.le, h.le]

/-- **The reading with the book's own copula fails.** With `C₀θ = ∫ θ dC₀` for the book's
`C₀(u) = η₀(η₀⁻¹(u))` (measure `(δ₀ + δ_{1/2})/2`, `copulaAtomCheckerboard`),
`C₀θ₀ = −sin(1/2)/2 < 0`, and the `θ₀`-coordinate escapes to infinity. -/
theorem not_weakConv_copulaAtom_checkerboard [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hP : μ.map (X 0) = copulaAtomLaw) {C : ℕ → Ω → LInf ℕ}
    (hC : ∀ n ω, C n ω 0 = Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, copulaAtomSin 0 (margEmpCdf (fun i : Fin n => X i ω) (X i ω)) -
        ∫ z, copulaAtomSin 0 z ∂copulaAtomCheckerboard))
    (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) C atTop ν := by
  have hint : ∫ z, copulaAtomSin 0 z ∂copulaAtomCheckerboard = -Real.sin (1 / 2) / 2 := by
    rw [integral_copulaAtomCheckerboard]
    simp only [copulaAtomSin, Nat.cast_zero, zero_add, one_mul, div_one, Pi.zero_apply]
    rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num, Real.sin_neg, sub_self, Real.sin_zero]
    ring
  have hneg : ∫ z, copulaAtomSin 0 z ∂copulaAtomCheckerboard ≤ 0 := by
    rw [hint]
    have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Real.two_le_pi])
    linarith
  exact not_weakConv_copulaAtom_of_centering_nonpos hX hid hP hneg hC ν

/-- **Non-vacuity: the asymptotic linear expansion fails for the canonical i.i.d. sample** of
`P₀ = (δ₀ + δ₁)/2` (coordinate projections under `P₀^∞`), with every hypothesis discharged. -/
theorem not_tendsto_measure_sup_copulaSmooth_sub_empProc_copulaAtom_canon :
    ¬ Tendsto (fun n : ℕ => canonLaw copulaAtomLaw {ω | ∃ k, 1 / 8 < |Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, copulaAtomSin k
        (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample i ω)) -
        ∫ z, copulaAtomSin k (margCdf copulaAtomLaw z) ∂copulaAtomLaw) -
      empProc copulaAtomLaw (smoothCopulaInfluence copulaAtomLaw (copulaAtomSin k)
        (copulaAtomSinFDeriv k)) (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have := not_tendsto_measure_sup_copulaSmooth_sub_empProc_copulaAtom
    (μ := canonLaw copulaAtomLaw) measurable_canonSample (iIndepFun_canonSample _)
    (identDistrib_canonSample _) (map_canonSample _ 0)
  rwa [map_canonSample] at this

/-- **Non-vacuity: no weak limit for the canonical i.i.d. sample** of `P₀ = (δ₀ + δ₁)/2`, with
every hypothesis discharged. -/
theorem not_weakConv_copulaAtomProc_canon (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => canonLaw copulaAtomLaw) (copulaAtomProc canonSample) atTop ν :=
  not_weakConv_copulaAtomProc measurable_canonSample (iIndepFun_canonSample _)
    (identDistrib_canonSample _) (map_canonSample _ 0) ν

end Process

end RandomEmpirical

end EmpiricalProcess
