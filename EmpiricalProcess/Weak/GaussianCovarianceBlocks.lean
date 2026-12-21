/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.GaussianCovarianceMixture

/-!
# Gaussian mixtures with partitioned random covariances (Problem 1.13.2 (iii))

van der Vaart and Wellner (2023), Problem 1.13.2 (iii), p. 81 (§1.13, Problems and
Complements). Let `Yₙ = (Yₙ₁, Yₙ₂)` be random vectors and `Σₙ = (Σₙ,ᵢⱼ)ᵢ,ⱼ₌₁,₂` correspondingly
partitioned random nonnegative-definite matrices with `Yₙ | Σₙ ∼ N(0, Σₙ)`. If `Σₙ,₁,₁` and
`Σₙ,₂,₂` are independent and `Yₙ` converges in distribution to a vector `Y = (Y₁, Y₂)` with
independent components, then `Σₙ,₁,₂ → 0` in probability.

## Setting

As in `Weak.GaussianCovarianceMixture`: vectors live in `EuclideanSpace ℝ (Fin (p + q))`, the
first block being the coordinates `Fin.castAdd q i` and the second `Fin.natAdd p j`
(`euclidFst`, `euclidSnd`; `euclidAppend` joins two blocks). The blocks of a matrix `S` are
`S.submatrix (Fin.castAdd q) (Fin.castAdd q)` (`Σ₁,₁`), `S.submatrix (Fin.natAdd p) (Fin.natAdd p)`
(`Σ₂,₂`) and `S.submatrix (Fin.castAdd q) (Fin.natAdd p)` (`Σ₁,₂`). "`Yₙ | Σₙ ∼ N(0, Σₙ)`" is
`HasCondDistrib (Y n) (C n) (covGaussianKernel (p + q)) (P n)`, with `(Ωₙ, Pₙ)` varying with `n`.

## Main declarations

* `ae_submatrix_castAdd_natAdd_eq_zero`: the hint's computation for one law `π` of `Σ`: if the
  diagonal blocks are independent (through the Laplace-type functionals used) and the mixture
  `∫ N(0, S) dπ(S)` has independent components, then `Σ₁,₂ = 0` almost surely.
* `tendsto_measure_offDiagBlock_of_tendsto_covGaussMixP`: **Problem 1.13.2 (iii)** for laws.
* `tendsto_measure_offDiagBlock_of_hasCondDistrib`: **Problem 1.13.2 (iii)** for random
  variables: `Pₙ(|Σₙ,₁,₂(i, j)| > ε) → 0` for every entry and every `ε > 0`.

## Deviations

* The blocks may have different sizes `p` and `q`; the book takes `p = q`.
* The proof is the hint's (every weak limit point `Γ` of `Σₙ` has `Γ₁,₂ = 0`), with the limit
  points extracted by Prohorov's theorem from the tightness of Problem 1.13.2 (ii)
  (`isTightMeasureSet_of_tendsto_covGaussMixP`). The independence of `Γ₁,₁` and `Γ₂,₂` that the
  hint asserts for a limit point is used only through
  `E e^{−s₁ᵗ Γ₁,₁ s₁ / 2 − s₂ᵗ Γ₂,₂ s₂ / 2} = E e^{−s₁ᵗ Γ₁,₁ s₁ / 2} E e^{−s₂ᵗ Γ₂,₂ s₂ / 2}`,
  which passes to weak limits because both sides are integrals of bounded continuous functions.
* Instead of the symmetric `B = 2 s₁ᵗ Γ₁,₂ s₂` the proof uses `s₁ᵗ Γ₁,₂ s₂ + s₂ᵗ Γ₂,₁ s₁`, which
  is the same for symmetric `Γ`; with `s₁, s₂` unit vectors and the symmetry of nonnegative
  definite matrices this gives `Γ₁,₂ = 0`.
* Convergence in probability of `Σₙ,₁,₂` (on varying sample spaces) is stated entrywise:
  `Pₙ(|Σₙ,₁,₂(i, j)| > ε) → 0`.

## Book notes

* The book writes `Yₙ | Σₙ ∼ N_p(0, Σₙ)` for the random `2p`-vectors; `N_{2p}` is meant (already
  recorded in `Weak.GaussianCovarianceMixture`).
* In the hint, `A` and `B` drop the factor `1/2` of the display; this is harmless.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set WithLp Matrix
open scoped MatrixOrder RealInnerProductSpace ENNReal BoundedContinuousFunction

variable {p q : ℕ}

/-! ### Blocks of vectors -/

/-- The first block `(y_{castAdd q i})ᵢ` of a vector `y ∈ ℝ^{p+q}`. -/
noncomputable def euclidFst (y : EuclideanSpace ℝ (Fin (p + q))) : EuclideanSpace ℝ (Fin p) :=
  toLp 2 fun i => y (Fin.castAdd q i)

/-- The second block `(y_{natAdd p j})ⱼ` of a vector `y ∈ ℝ^{p+q}`. -/
noncomputable def euclidSnd (y : EuclideanSpace ℝ (Fin (p + q))) : EuclideanSpace ℝ (Fin q) :=
  toLp 2 fun j => y (Fin.natAdd p j)

/-- The vector `(s, t) ∈ ℝ^{p+q}` with blocks `s ∈ ℝᵖ` and `t ∈ ℝ^q`. -/
noncomputable def euclidAppend (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin (p + q)) :=
  toLp 2 (Fin.append (ofLp s) (ofLp t))

@[simp] theorem euclidFst_euclidAppend (s : EuclideanSpace ℝ (Fin p))
    (t : EuclideanSpace ℝ (Fin q)) : euclidFst (euclidAppend s t) = s := by
  ext i; simp [euclidFst, euclidAppend]

@[simp] theorem euclidSnd_euclidAppend (s : EuclideanSpace ℝ (Fin p))
    (t : EuclideanSpace ℝ (Fin q)) : euclidSnd (euclidAppend s t) = t := by
  ext j; simp [euclidSnd, euclidAppend]

theorem euclidAppend_euclidFst_euclidSnd (y : EuclideanSpace ℝ (Fin (p + q))) :
    euclidAppend (euclidFst y) (euclidSnd y) = y := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [euclidFst, euclidSnd, euclidAppend]

theorem continuous_euclidFst : Continuous (euclidFst (p := p) (q := q)) := by
  unfold euclidFst; fun_prop

theorem continuous_euclidSnd : Continuous (euclidSnd (p := p) (q := q)) := by
  unfold euclidSnd; fun_prop

theorem continuous_euclidAppend :
    Continuous fun x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) =>
      euclidAppend x.1 x.2 := by
  unfold euclidAppend
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

theorem inner_euclidAppend_left (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin (p + q))) :
    ⟪euclidAppend s t, y⟫ = ⟪s, euclidFst y⟫ + ⟪t, euclidSnd y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_add, euclidAppend, euclidFst, euclidSnd]

/-- The quadratic form of `S` at `(s, t)` in terms of the blocks of `S`. -/
theorem euclidAppend_dotProduct_mulVec (S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
    (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)) :
    euclidAppend s t ⬝ᵥ S *ᵥ euclidAppend s t =
      s ⬝ᵥ S.submatrix (Fin.castAdd q) (Fin.castAdd q) *ᵥ s +
        t ⬝ᵥ S.submatrix (Fin.natAdd p) (Fin.natAdd p) *ᵥ t +
        (s ⬝ᵥ S.submatrix (Fin.castAdd q) (Fin.natAdd p) *ᵥ t +
          t ⬝ᵥ S.submatrix (Fin.natAdd p) (Fin.castAdd q) *ᵥ s) := by
  simp only [dotProduct, mulVec, euclidAppend, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, submatrix_apply, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  ring

theorem single_dotProduct_mulVec_single {m n : ℕ} (i : Fin m) (j : Fin n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m)) ⬝ᵥ
      M *ᵥ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) = M i j := by
  simp [EuclideanSpace.single, dotProduct, mulVec]

/-- The block `Σ₁,₁` as a continuous map. -/
theorem continuous_submatrix_castAdd_castAdd :
    Continuous fun S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ =>
      S.submatrix (Fin.castAdd q) (Fin.castAdd q) := by
  fun_prop

theorem continuous_submatrix_natAdd_natAdd :
    Continuous fun S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ =>
      S.submatrix (Fin.natAdd p) (Fin.natAdd p) := by
  fun_prop

/-! ### Independent components of the limit -/

/-- If the blocks of `y ∼ ν` are independent, the characteristic function of `ν` at `(s, t)`
factorizes. -/
theorem charFun_euclidAppend_of_indepFun {ν : Measure (EuclideanSpace ℝ (Fin (p + q)))}
    [IsProbabilityMeasure ν] (hν : IndepFun euclidFst euclidSnd ν)
    (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)) :
    charFun ν (euclidAppend s t) =
      charFun ν (euclidAppend s 0) * charFun ν (euclidAppend 0 t) := by
  have key : ∀ (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)),
      charFun ν (euclidAppend s t) = ∫ y, Complex.exp (((⟪euclidFst y, s⟫ : ℝ) : ℂ) *
        Complex.I) * Complex.exp (((⟪euclidSnd y, t⟫ : ℝ) : ℂ) * Complex.I) ∂ν := by
    intro s t
    rw [charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← Complex.exp_add, real_inner_comm, inner_euclidAppend_left, real_inner_comm s,
      real_inner_comm t]
    push_cast
    ring_nf
  rw [key, key, key]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    one_mul]
  exact hν.integral_fun_comp_mul_comp (f := fun u => Complex.exp (((⟪u, s⟫ : ℝ) : ℂ) *
      Complex.I)) (g := fun u => Complex.exp (((⟪u, t⟫ : ℝ) : ℂ) * Complex.I))
    continuous_euclidFst.measurable.aemeasurable continuous_euclidSnd.measurable.aemeasurable
    (by fun_prop) (by fun_prop)

/-! ### The hint's computation for one law -/

/-- `e^{x} + e^{−x} − 2 ≥ 0`. -/
theorem exp_add_exp_neg_sub_two_nonneg (x : ℝ) : 0 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

/-- `e^{x} + e^{−x} = 2` only for `x = 0`. -/
theorem eq_zero_of_exp_add_exp_neg_eq_two {x : ℝ} (h : Real.exp x + Real.exp (-x) = 2) :
    x = 0 := by
  by_contra hx
  have h1 := Real.add_one_lt_exp hx
  have h2 := Real.add_one_lt_exp (neg_ne_zero.2 hx)
  linarith

/-- **The hint to Problem 1.13.2 (iii)** (p. 81) for one law `π` of nonnegative-definite
matrices: if the diagonal blocks satisfy
`∫ e^{−sᵗ S₁,₁ s / 2} e^{−tᵗ S₂,₂ t / 2} dπ = ∫ e^{−sᵗ S₁,₁ s / 2} dπ ∫ e^{−tᵗ S₂,₂ t / 2} dπ` (as
when they are independent) and the characteristic function of the mixture `∫ N(0, S) dπ(S)`
factorizes over the blocks (as when its components are independent), then `S₁,₂ = 0` for
`π`-almost every `S`. -/
theorem ae_submatrix_castAdd_natAdd_eq_zero
    {π : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)} [IsProbabilityMeasure π]
    (hπ : ∀ᵐ S ∂π, S.PosSemidef)
    (hind : ∀ (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)),
      ∫ S, expNegHalfQuad s (S.submatrix (Fin.castAdd q) (Fin.castAdd q)) *
          expNegHalfQuad t (S.submatrix (Fin.natAdd p) (Fin.natAdd p)) ∂π =
        (∫ S, expNegHalfQuad s (S.submatrix (Fin.castAdd q) (Fin.castAdd q)) ∂π) *
          ∫ S, expNegHalfQuad t (S.submatrix (Fin.natAdd p) (Fin.natAdd p)) ∂π)
    (hfac : ∀ (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)),
      charFun (covGaussMix π) (euclidAppend s t) =
        charFun (covGaussMix π) (euclidAppend s 0) * charFun (covGaussMix π) (euclidAppend 0 t)) :
    ∀ᵐ S ∂π, S.submatrix (Fin.castAdd q) (Fin.natAdd p) = 0 := by
  set E : EuclideanSpace ℝ (Fin (p + q)) → ℝ := fun u => ∫ S, expNegHalfQuad u S ∂π with hE
  have hchar : ∀ u, charFun (covGaussMix π) u = ((E u : ℝ) : ℂ) := fun u => by
    rw [charFun_covGaussMix hπ]
    apply congrArg (fun a : ℝ => (a : ℂ))
    exact integral_congr_ae (hπ.mono fun S hS => (expNegHalfQuad_apply_of_posSemidef u hS).symm)
  -- the quadratic form at `(s, 0)` and `(0, t)` only sees the diagonal blocks
  have hq1 : ∀ (s : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ),
      expNegHalfQuad (euclidAppend s (0 : EuclideanSpace ℝ (Fin q))) S =
        expNegHalfQuad s (S.submatrix (Fin.castAdd q) (Fin.castAdd q)) := fun s S => by
    show Real.exp (-max _ 0 / 2) = Real.exp (-max _ 0 / 2)
    rw [euclidAppend_dotProduct_mulVec]
    simp
  have hq2 : ∀ (t : EuclideanSpace ℝ (Fin q)) (S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ),
      expNegHalfQuad (euclidAppend (0 : EuclideanSpace ℝ (Fin p)) t) S =
        expNegHalfQuad t (S.submatrix (Fin.natAdd p) (Fin.natAdd p)) := fun t S => by
    show Real.exp (-max _ 0 / 2) = Real.exp (-max _ 0 / 2)
    rw [euclidAppend_dotProduct_mulVec]
    simp
  have hneg : ∀ (t : EuclideanSpace ℝ (Fin q)) (T : Matrix (Fin q) (Fin q) ℝ),
      expNegHalfQuad (-t) T = expNegHalfQuad t T := fun t T => by
    show Real.exp (-max _ 0 / 2) = Real.exp (-max _ 0 / 2)
    simp [mulVec_neg]
  have hbcf : ∀ (u : EuclideanSpace ℝ (Fin (p + q))), Integrable (fun S => expNegHalfQuad u S) π :=
    fun u => (expNegHalfQuad u).integrable π
  have hbcf12 : ∀ (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)),
      Integrable (fun S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ =>
        expNegHalfQuad s (S.submatrix (Fin.castAdd q) (Fin.castAdd q)) *
          expNegHalfQuad t (S.submatrix (Fin.natAdd p) (Fin.natAdd p))) π := fun s t => by
    simpa using (((expNegHalfQuad s).compContinuous
      ⟨_, continuous_submatrix_castAdd_castAdd⟩) * ((expNegHalfQuad t).compContinuous
        ⟨_, continuous_submatrix_natAdd_natAdd⟩)).integrable π
  -- the identity `E(s, ±t) = ∫ e^{−a/2} e^{−b/2}`
  have hE_pm : ∀ (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)),
      E (euclidAppend s t) = ∫ S, expNegHalfQuad s (S.submatrix (Fin.castAdd q) (Fin.castAdd q)) *
          expNegHalfQuad t (S.submatrix (Fin.natAdd p) (Fin.natAdd p)) ∂π := fun s t => by
    have h := hfac s t
    rw [hchar, hchar, hchar, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
    rw [h, hind, hE]
    simp only [hq1, hq2]
  have hcross : ∀ (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)),
      ∀ᵐ S ∂π, s ⬝ᵥ S.submatrix (Fin.castAdd q) (Fin.natAdd p) *ᵥ t +
        t ⬝ᵥ S.submatrix (Fin.natAdd p) (Fin.castAdd q) *ᵥ s = 0 := by
    intro s t
    set H : Matrix (Fin (p + q)) (Fin (p + q)) ℝ → ℝ := fun S =>
      expNegHalfQuad (euclidAppend s t) S + expNegHalfQuad (euclidAppend s (-t)) S -
        2 * (expNegHalfQuad s (S.submatrix (Fin.castAdd q) (Fin.castAdd q)) *
          expNegHalfQuad t (S.submatrix (Fin.natAdd p) (Fin.natAdd p))) with hH
    have hHi : Integrable H π :=
      ((hbcf _).add (hbcf _)).sub ((hbcf12 s t).const_mul 2)
    have hint0 : ∫ S, H S ∂π = 0 := by
      simp only [hH]
      rw [integral_sub (f := fun S => expNegHalfQuad (euclidAppend s t) S +
          expNegHalfQuad (euclidAppend s (-t)) S) ((hbcf _).add (hbcf _))
          ((hbcf12 s t).const_mul 2),
        integral_add (hbcf _) (hbcf _), integral_const_mul]
      have h1 := hE_pm s t
      have h2 := hE_pm s (-t)
      simp only [hneg] at h2
      simp only [hE] at h1 h2
      rw [h1, h2]
      ring
    -- on nonnegative-definite `S`, `H S = e^{−(a+b)/2} (e^{−c/2} + e^{c/2} − 2)`
    have hform : ∀ S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ, S.PosSemidef →
        H S = Real.exp (-(s ⬝ᵥ S.submatrix (Fin.castAdd q) (Fin.castAdd q) *ᵥ s +
            t ⬝ᵥ S.submatrix (Fin.natAdd p) (Fin.natAdd p) *ᵥ t) / 2) *
          (Real.exp ((s ⬝ᵥ S.submatrix (Fin.castAdd q) (Fin.natAdd p) *ᵥ t +
            t ⬝ᵥ S.submatrix (Fin.natAdd p) (Fin.castAdd q) *ᵥ s) / 2) +
           Real.exp (-((s ⬝ᵥ S.submatrix (Fin.castAdd q) (Fin.natAdd p) *ᵥ t +
            t ⬝ᵥ S.submatrix (Fin.natAdd p) (Fin.castAdd q) *ᵥ s) / 2)) - 2) := by
      intro S hS
      simp only [hH]
      rw [expNegHalfQuad_apply_of_posSemidef _ hS, expNegHalfQuad_apply_of_posSemidef _ hS,
        expNegHalfQuad_apply_of_posSemidef _ (hS.submatrix _),
        expNegHalfQuad_apply_of_posSemidef _ (hS.submatrix _),
        euclidAppend_dotProduct_mulVec, euclidAppend_dotProduct_mulVec]
      simp only [WithLp.ofLp_neg, neg_dotProduct, dotProduct_neg, mulVec_neg, neg_neg]
      have e : ∀ x y : ℝ, Real.exp x * Real.exp y = Real.exp (x + y) := fun x y =>
        (Real.exp_add x y).symm
      simp only [mul_sub, mul_add, e]
      ring_nf
    have hnn : 0 ≤ᵐ[π] H := hπ.mono fun S hS => by
      rw [Pi.zero_apply, hform S hS]
      refine mul_nonneg (Real.exp_pos _).le ?_
      exact exp_add_exp_neg_sub_two_nonneg _
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hHi).1 hint0
    filter_upwards [hz, hπ] with S hS hpsd
    rw [Pi.zero_apply, hform S hpsd] at hS
    have h2 := (mul_eq_zero.1 hS).resolve_left (Real.exp_pos _).ne'
    have := eq_zero_of_exp_add_exp_neg_eq_two (x := (s ⬝ᵥ S.submatrix (Fin.castAdd q)
      (Fin.natAdd p) *ᵥ t + t ⬝ᵥ S.submatrix (Fin.natAdd p) (Fin.castAdd q) *ᵥ s) / 2)
      (by linarith)
    linarith
  have hall : ∀ᵐ S ∂π, ∀ ij : Fin p × Fin q,
      (EuclideanSpace.single ij.1 (1 : ℝ) : EuclideanSpace ℝ (Fin p)) ⬝ᵥ
          S.submatrix (Fin.castAdd q) (Fin.natAdd p) *ᵥ
          (EuclideanSpace.single ij.2 (1 : ℝ) : EuclideanSpace ℝ (Fin q)) +
        (EuclideanSpace.single ij.2 (1 : ℝ) : EuclideanSpace ℝ (Fin q)) ⬝ᵥ
          S.submatrix (Fin.natAdd p) (Fin.castAdd q) *ᵥ
          (EuclideanSpace.single ij.1 (1 : ℝ) : EuclideanSpace ℝ (Fin p)) = 0 :=
    ae_all_iff.2 fun ij => hcross _ _
  filter_upwards [hall, hπ] with S hS hpsd
  ext i j
  have h := hS (i, j)
  simp only [single_dotProduct_mulVec_single, submatrix_apply] at h
  have hsym : S (Fin.natAdd p j) (Fin.castAdd q i) = S (Fin.castAdd q i) (Fin.natAdd p j) := by
    simpa using hpsd.1.apply (Fin.castAdd q i) (Fin.natAdd p j)
  simp only [submatrix_apply, Matrix.zero_apply]
  linarith

/-! ### Problem 1.13.2 (iii) -/

/-- Two functions of a random element are independent under its law if they are independent as
functions on the sample space. -/
theorem indepFun_map_of_indepFun_comp {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α}
    (hX : AEMeasurable X P) {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (fun ω => f (X ω)) (fun ω => g (X ω)) P) : IndepFun f g (P.map X) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hX,
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf.comp_aemeasurable hX)
    (hg.comp_aemeasurable hX)).1 h

/-- **Problem 1.13.2 (iii)** (p. 81), for laws: let `πₙ` be laws of nonnegative-definite
`(p + q) × (p + q)` matrices under which the diagonal blocks `S₁,₁` and `S₂,₂` are independent. If
the Gaussian mixtures `∫ N(0, S) dπₙ(S)` (the laws of `Yₙ` with `Yₙ | Σₙ ∼ N(0, Σₙ)`, `Σₙ ∼ πₙ`)
converge weakly to a law `ν` under which the blocks `y₁ ∈ ℝᵖ`, `y₂ ∈ ℝ^q` are independent, then
every entry of the off-diagonal block `S₁,₂` tends to `0` in probability under `πₙ`. -/
theorem tendsto_measure_offDiagBlock_of_tendsto_covGaussMixP
    {π : ℕ → ProbabilityMeasure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)}
    (hπ : ∀ n, ∀ᵐ S ∂(π n : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)), S.PosSemidef)
    (hind : ∀ n, IndepFun
      (fun S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ => S.submatrix (Fin.castAdd q) (Fin.castAdd q))
      (fun S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ => S.submatrix (Fin.natAdd p) (Fin.natAdd p))
      (π n : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)))
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin (p + q)))}
    (h : Tendsto (fun n => covGaussMixP (π n)) atTop (𝓝 ν))
    (hν : IndepFun euclidFst euclidSnd (ν : Measure (EuclideanSpace ℝ (Fin (p + q)))))
    (i : Fin p) (j : Fin q) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (π n : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ))
      {S | ε < |S (Fin.castAdd q i) (Fin.natAdd p j)|}) atTop (𝓝 0) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin (p + q) → Fin (p + q) → ℝ))
  have : TopologicalSpace.SeparableSpace (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Fin (p + q) → Fin (p + q) → ℝ))
  have hT := isTightMeasureSet_of_tendsto_covGaussMixP hπ h
  have hT' : IsTightMeasureSet {x : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) |
      ∃ μ ∈ range π, (μ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) = x} := by
    convert hT using 1
    ext x
    simp
  set F : Set (Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :=
    {S | ε ≤ |S (Fin.castAdd q i) (Fin.natAdd p j)|} with hF
  have hFc : IsClosed F := isClosed_le continuous_const (by fun_prop)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨π₀, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet hT').tendsto_subseq
    (x := π ∘ ns) fun n => subset_closure ⟨ns n, rfl⟩
  have hψ : Tendsto (ns ∘ φ) atTop atTop := hns.comp hφ.tendsto_atTop
  have hlim' : Tendsto (fun k => π (ns (φ k))) atTop (𝓝 π₀) := hlim
  have hπ₀ := ae_posSemidef_of_tendsto (fun k => hπ (ns (φ k))) hlim'
  have hmix : covGaussMixP π₀ = ν :=
    tendsto_nhds_unique (tendsto_covGaussMixP_of_tendsto (fun k => hπ (ns (φ k))) hlim')
      (h.comp hψ)
  -- the factorization over the diagonal blocks passes to the limit
  have hind₀ : ∀ (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)),
      ∫ S, expNegHalfQuad s (S.submatrix (Fin.castAdd q) (Fin.castAdd q)) *
          expNegHalfQuad t (S.submatrix (Fin.natAdd p) (Fin.natAdd p))
            ∂(π₀ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) =
        (∫ S, expNegHalfQuad s (S.submatrix (Fin.castAdd q) (Fin.castAdd q))
            ∂(π₀ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ))) *
          ∫ S, expNegHalfQuad t (S.submatrix (Fin.natAdd p) (Fin.natAdd p))
            ∂(π₀ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) := by
    intro s t
    set g₁ : Matrix (Fin (p + q)) (Fin (p + q)) ℝ →ᵇ ℝ :=
      (expNegHalfQuad s).compContinuous ⟨_, continuous_submatrix_castAdd_castAdd⟩
    set g₂ : Matrix (Fin (p + q)) (Fin (p + q)) ℝ →ᵇ ℝ :=
      (expNegHalfQuad t).compContinuous ⟨_, continuous_submatrix_natAdd_natAdd⟩
    have hconv := fun g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ →ᵇ ℝ =>
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim' g
    have h12 := hconv (g₁ * g₂)
    have hprod := (hconv g₁).mul (hconv g₂)
    have heq : ∀ k, ∫ S, (g₁ * g₂) S ∂(π (ns (φ k)) :
        Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) =
        (∫ S, g₁ S ∂(π (ns (φ k)) : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ))) *
          ∫ S, g₂ S ∂(π (ns (φ k)) : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) :=
      fun k => (hind (ns (φ k))).integral_fun_comp_mul_comp
        (f := fun T => expNegHalfQuad s T) (g := fun T => expNegHalfQuad t T)
        continuous_submatrix_castAdd_castAdd.measurable.aemeasurable
        continuous_submatrix_natAdd_natAdd.measurable.aemeasurable
        (expNegHalfQuad s).continuous.aestronglyMeasurable
        (expNegHalfQuad t).continuous.aestronglyMeasurable
    have := tendsto_nhds_unique (h12.congr heq) hprod
    simpa [g₁, g₂] using this
  have hfac : ∀ (s : EuclideanSpace ℝ (Fin p)) (t : EuclideanSpace ℝ (Fin q)),
      charFun (covGaussMix (π₀ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)))
          (euclidAppend s t) =
        charFun (covGaussMix (π₀ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)))
            (euclidAppend s 0) *
          charFun (covGaussMix (π₀ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)))
            (euclidAppend 0 t) := by
    have e : covGaussMix (π₀ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) =
        (ν : Measure (EuclideanSpace ℝ (Fin (p + q)))) := congrArg Subtype.val hmix
    rw [e]
    exact charFun_euclidAppend_of_indepFun hν
  have hzero := ae_submatrix_castAdd_natAdd_eq_zero hπ₀ hind₀ hfac
  have hF0 : (π₀ : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) F = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hzero.mono fun S hS hSF => ?_)
    have h0 : S (Fin.castAdd q i) (Fin.natAdd p j) = 0 := by
      simpa using congrFun (congrFun hS i) j
    simp only [hF, mem_ofPred_eq, h0, abs_zero] at hSF
    linarith
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim' hFc
  rw [hF0] at hlimsup
  have hFlim : Tendsto (fun k => (π (ns (φ k)) : Measure (Matrix (Fin (p + q)) (Fin (p + q)) ℝ))
      F) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le zero_le hlimsup
  refine ⟨φ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFlim
    (fun _ => zero_le) fun k => measure_mono ?_⟩
  intro S hS
  exact le_of_lt (show ε < |S (Fin.castAdd q i) (Fin.natAdd p j)| from hS)

/-- **Problem 1.13.2 (iii)** (p. 81): let `Yₙ | Σₙ ∼ N(0, Σₙ)` on probability spaces
`(Ωₙ, Pₙ)`, with `Σₙ` nonnegative definite almost surely, partitioned as
`Σₙ = (Σₙ,ᵢⱼ)ᵢ,ⱼ₌₁,₂` with blocks of sizes `p` and `q`. If `Σₙ,₁,₁` and `Σₙ,₂,₂` are independent
and `Yₙ ⇝ Y'` for a random vector `Y' = (Y'₁, Y'₂)` with independent components, then
`Σₙ,₁,₂ → 0` in probability: `Pₙ(|Σₙ,₁,₂(i, j)| > ε) → 0` for every entry `(i, j)` and every
`ε > 0`. The book takes `p = q`. -/
theorem tendsto_measure_offDiagBlock_of_hasCondDistrib
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {C : ∀ n, Ω n → Matrix (Fin (p + q)) (Fin (p + q)) ℝ}
    {Y : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p + q))}
    (hY : ∀ n, HasCondDistrib (Y n) (C n) (covGaussianKernel (p + q)) (P n))
    (hC : ∀ n, ∀ᵐ ω ∂P n, (C n ω).PosSemidef)
    (hind : ∀ n, IndepFun (fun ω => (C n ω).submatrix (Fin.castAdd q) (Fin.castAdd q))
      (fun ω => (C n ω).submatrix (Fin.natAdd p) (Fin.natAdd p)) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y' : Ω' → EuclideanSpace ℝ (Fin (p + q))}
    (hY' : IndepFun (fun ω => euclidFst (Y' ω)) (fun ω => euclidSnd (Y' ω)) P')
    (h : TendstoInDistribution Y atTop Y' P P') (i : Fin p) (j : Fin q) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε < |C n ω (Fin.castAdd q i) (Fin.natAdd p j)|}) atTop
      (𝓝 0) := by
  have hlaw := tendsto_measure_offDiagBlock_of_tendsto_covGaussMixP
    (π := fun n => ⟨(P n).map (C n), inferInstance⟩)
    (ae_posSemidef_map_of_hasCondDistrib hY hC)
    (fun n => indepFun_map_of_indepFun_comp (hY n).aemeasurable_fst
      continuous_submatrix_castAdd_castAdd.measurable
      continuous_submatrix_natAdd_natAdd.measurable (hind n))
    (ν := ⟨P'.map Y', inferInstance⟩)
    (by
      have h' := h.tendsto
      simp only [Measure.toProbabilityMeasure] at h'
      simp_rw [probabilityMeasure_map_eq_covGaussMixP hY] at h'
      exact h')
    (indepFun_map_of_indepFun_comp h.aemeasurable_limit continuous_euclidFst.measurable
      continuous_euclidSnd.measurable hY') i j hε
  refine hlaw.congr fun n => ?_
  show (P n).map (C n) _ = _
  rw [Measure.map_apply_of_aemeasurable (hY n).aemeasurable_fst
    (measurableSet_lt measurable_const (by fun_prop))]
  rfl

/-! ### Non-vacuity -/

/-- The image of `N(0, I_p) ⊗ N(0, I_q)` under `(s, t) ↦ (s, t) ∈ ℝ^{p+q}` is `N(0, I_{p+q})`. -/
theorem map_euclidAppend_prod_stdGaussian :
    ((stdGaussian (EuclideanSpace ℝ (Fin p))).prod (stdGaussian (EuclideanSpace ℝ (Fin q)))).map
      (fun x => euclidAppend x.1 x.2) = stdGaussian (EuclideanSpace ℝ (Fin (p + q))) := by
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [charFun_apply, integral_map continuous_euclidAppend.measurable.aemeasurable (by fun_prop),
    charFun_stdGaussian]
  have e : ∀ x : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      Complex.exp (((⟪euclidAppend x.1 x.2, u⟫ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((⟪x.1, euclidFst u⟫ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((⟪x.2, euclidSnd u⟫ : ℝ) : ℂ) * Complex.I) := fun x => by
    rw [← Complex.exp_add, inner_euclidAppend_left]
    push_cast
    ring_nf
  simp_rw [e]
  rw [integral_prod_mul (f := fun a : EuclideanSpace ℝ (Fin p) =>
      Complex.exp (((⟪a, euclidFst u⟫ : ℝ) : ℂ) * Complex.I))
    (g := fun b : EuclideanSpace ℝ (Fin q) =>
      Complex.exp (((⟪b, euclidSnd u⟫ : ℝ) : ℂ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have hn : ‖u‖ ^ 2 = ‖euclidFst u‖ ^ 2 + ‖euclidSnd u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← euclidAppend_euclidFst_euclidSnd u]
    rw [inner_euclidAppend_left, euclidFst_euclidAppend, euclidSnd_euclidAppend]
  have hn' : ((‖u‖ : ℝ) : ℂ) ^ 2 =
      ((‖euclidFst u‖ : ℝ) : ℂ) ^ 2 + ((‖euclidSnd u‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hn
  rw [hn']
  ring_nf

/-- A law `½ δ_A + ½ δ_B` charges only the closed sets containing `A` and `B`. -/
theorem ae_mem_halfDiracPairLaw {A B : Matrix (Fin p) (Fin p) ℝ}
    {Q : Set (Matrix (Fin p) (Fin p) ℝ)} (hQ : IsClosed Q) (hA : A ∈ Q) (hB : B ∈ Q) :
    ∀ᵐ S ∂(halfDiracPairLaw A B : Measure (Matrix (Fin p) (Fin p) ℝ)), S ∈ Q := by
  have e : (halfDiracPairLaw A B : Measure (Matrix (Fin p) (Fin p) ℝ)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac A + (2⁻¹ : ℝ≥0∞) • Measure.dirac B := rfl
  rw [e, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hQ.measurableSet).2 hA) _,
    Measure.ae_smul_measure ((ae_dirac_iff hQ.measurableSet).2 hB) _⟩

theorem tendsto_halfDiracPairLaw_diracProba {A B : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {A₀ : Matrix (Fin p) (Fin p) ℝ} (hA : Tendsto A atTop (𝓝 A₀))
    (hB : Tendsto B atTop (𝓝 A₀)) :
    Tendsto (fun n => halfDiracPairLaw (A n) (B n)) atTop (𝓝 (diracProba A₀)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
  simp_rw [integral_halfDiracPairLaw]
  have h := (tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul ((g.continuous.tendsto _).comp hA) |>.add
    ((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul ((g.continuous.tendsto _).comp hB))
  convert h using 2
  · rfl
  · show ∫ x, g x ∂(Measure.dirac A₀) = _
    rw [integral_dirac]
    ring

/-- The covariance matrix `[[1, c], [c, 1]] = (1 − c) I + c (1, 1)(1, 1)ᵗ`. -/
noncomputable def pairCovPlus (c : ℝ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ :=
  (1 - c) • 1 + c • vecMulVec ![1, 1] (star ![1, 1])

/-- The covariance matrix `[[1, −c], [−c, 1]] = (1 − c) I + c (1, −1)(1, −1)ᵗ`. -/
noncomputable def pairCovMinus (c : ℝ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ :=
  (1 - c) • 1 + c • vecMulVec ![1, -1] (star ![1, -1])

theorem posSemidef_pairCovPlus {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (pairCovPlus c).PosSemidef :=
  (PosSemidef.one.smul (sub_nonneg.2 h1)).add ((posSemidef_vecMulVec_self_star _).smul h0)

theorem posSemidef_pairCovMinus {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (pairCovMinus c).PosSemidef :=
  (PosSemidef.one.smul (sub_nonneg.2 h1)).add ((posSemidef_vecMulVec_self_star _).smul h0)

theorem submatrix_castAdd_pairCovPlus (c : ℝ) :
    (pairCovPlus c).submatrix (Fin.castAdd 1) (Fin.castAdd 1) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [pairCovPlus, vecMulVec]

theorem submatrix_natAdd_pairCovPlus (c : ℝ) :
    (pairCovPlus c).submatrix (Fin.natAdd 1) (Fin.natAdd 1) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [pairCovPlus, vecMulVec]

theorem submatrix_castAdd_pairCovMinus (c : ℝ) :
    (pairCovMinus c).submatrix (Fin.castAdd 1) (Fin.castAdd 1) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [pairCovMinus, vecMulVec]

theorem submatrix_natAdd_pairCovMinus (c : ℝ) :
    (pairCovMinus c).submatrix (Fin.natAdd 1) (Fin.natAdd 1) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [pairCovMinus, vecMulVec]

theorem pairCovPlus_zero : pairCovPlus 0 = 1 := by simp [pairCovPlus]

theorem pairCovMinus_zero : pairCovMinus 0 = 1 := by simp [pairCovMinus]

theorem continuous_pairCovPlus : Continuous pairCovPlus := by
  unfold pairCovPlus; fun_prop

theorem continuous_pairCovMinus : Continuous pairCovMinus := by
  unfold pairCovMinus; fun_prop

/-- Non-vacuity of Problem 1.13.2 (iii) with genuinely random covariances (`p = q = 1`): with
`cₙ = 1/(n+2)`, `Σₙ` equals `[[1, cₙ], [cₙ, 1]]` or `[[1, −cₙ], [−cₙ, 1]]` with probability `½`
each, on `Ωₙ = M₂(ℝ) × ℝ²` with `Pₙ = πₙ ⊗ₘ N(0, ·)`, `Yₙ` the second coordinate. The diagonal
blocks are almost surely constant, hence independent; `Yₙ` converges to `Y' = (Z₁, Z₂)` with
independent standard normal components; and the theorem gives `Σₙ,₁,₂ = ±cₙ → 0` in
probability. -/
example (i j : Fin 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((halfDiracPairLaw (pairCovPlus (1 / ((n : ℝ) + 2)))
        (pairCovMinus (1 / ((n : ℝ) + 2))) : Measure (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)) ⊗ₘ
        covGaussianKernel (1 + 1))
      {ω | ε < |ω.1 (Fin.castAdd 1 i) (Fin.natAdd 1 j)|}) atTop (𝓝 0) := by
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    simp only [hc]
    rw [div_le_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  set π : ℕ → ProbabilityMeasure (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) := fun n =>
    halfDiracPairLaw (pairCovPlus (c n)) (pairCovMinus (c n)) with hπ
  set P : ℕ → Measure (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ × EuclideanSpace ℝ (Fin (1 + 1))) :=
    fun n => (π n : Measure (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)) ⊗ₘ covGaussianKernel (1 + 1)
    with hP
  have hfst : ∀ n, (P n).map Prod.fst = (π n : Measure (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)) :=
    fun n => by rw [hP, ← Measure.fst, Measure.fst_compProd]
  have hae : ∀ n {Q : Set (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)}, IsClosed Q →
      pairCovPlus (c n) ∈ Q → pairCovMinus (c n) ∈ Q → ∀ᵐ ω ∂P n, ω.1 ∈ Q :=
    fun n Q hQ hA hB => ae_of_ae_map measurable_fst.aemeasurable (by
      rw [hfst]; exact ae_mem_halfDiracPairLaw hQ hA hB)
  have hY : ∀ n, HasCondDistrib (fun ω : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ ×
      EuclideanSpace ℝ (Fin (1 + 1)) => ω.2) Prod.fst (covGaussianKernel (1 + 1)) (P n) :=
    fun n => hasCondDistrib_snd_fst_covGaussianKernel _
  have hC : ∀ n, ∀ᵐ ω ∂P n, (ω.1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ).PosSemidef := fun n =>
    hae n isClosed_setOfPred_posSemidef (posSemidef_pairCovPlus (hc0 n) (hc1 n))
      (posSemidef_pairCovMinus (hc0 n) (hc1 n))
  have hind : ∀ n, IndepFun
      (fun ω : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ × EuclideanSpace ℝ (Fin (1 + 1)) =>
        ω.1.submatrix (Fin.castAdd 1) (Fin.castAdd 1))
      (fun ω : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ × EuclideanSpace ℝ (Fin (1 + 1)) =>
        ω.1.submatrix (Fin.natAdd 1) (Fin.natAdd 1)) (P n) := fun n => by
    have h1 : ∀ᵐ ω ∂P n, ω.1 ∈ {S : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ |
        S.submatrix (Fin.castAdd 1) (Fin.castAdd 1) = 1} :=
      hae n (isClosed_eq continuous_submatrix_castAdd_castAdd continuous_const)
        (submatrix_castAdd_pairCovPlus _) (submatrix_castAdd_pairCovMinus _)
    have h2 : ∀ᵐ ω ∂P n, ω.1 ∈ {S : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ |
        S.submatrix (Fin.natAdd 1) (Fin.natAdd 1) = 1} :=
      hae n (isClosed_eq continuous_submatrix_natAdd_natAdd continuous_const)
        (submatrix_natAdd_pairCovPlus _) (submatrix_natAdd_pairCovMinus _)
    exact (indepFun_const_left (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ × EuclideanSpace ℝ (Fin (1 + 1)) =>
        (1 : Matrix (Fin 1) (Fin 1) ℝ))).congr (h1.mono fun ω hω => hω.symm)
      (h2.mono fun ω hω => hω.symm)
  set P' : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).prod (stdGaussian (EuclideanSpace ℝ (Fin 1)))
  have hY' : IndepFun (fun ω : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      euclidFst (euclidAppend ω.1 ω.2)) (fun ω => euclidSnd (euclidAppend ω.1 ω.2)) P' := by
    simp only [euclidFst_euclidAppend, euclidSnd_euclidAppend]
    exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hcn : Tendsto c atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hπlim : Tendsto π atTop (𝓝 (diracProba 1)) := by
    refine tendsto_halfDiracPairLaw_diracProba ?_ ?_
    · have h := (continuous_pairCovPlus.tendsto 0).comp hcn
      rw [pairCovPlus_zero] at h
      exact h
    · have h := (continuous_pairCovMinus.tendsto 0).comp hcn
      rw [pairCovMinus_zero] at h
      exact h
  have hlim : TendstoInDistribution (fun (_ : ℕ) (ω : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ ×
      EuclideanSpace ℝ (Fin (1 + 1))) => ω.2) atTop
      (fun ω : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => euclidAppend ω.1 ω.2)
      P P' := by
    refine ⟨fun n => measurable_snd.aemeasurable,
      continuous_euclidAppend.measurable.aemeasurable, ?_⟩
    have e : (⟨P'.map fun ω => euclidAppend ω.1 ω.2, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin (1 + 1)))) = covGaussMixP (diracProba 1) := by
      refine Subtype.ext ?_
      show (P'.map fun ω => euclidAppend ω.1 ω.2) = covGaussMix (Measure.dirac 1)
      rw [map_euclidAppend_prod_stdGaussian, covGaussMix_dirac, multivariateGaussian_zero_one]
    simp only [Measure.toProbabilityMeasure]
    rw [e]
    have e' : ∀ n, (⟨(P n).map (fun ω => ω.2), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin (1 + 1)))) = covGaussMixP (π n) := fun n => by
      refine Subtype.ext ?_
      show (P n).map (fun ω => ω.2) =
        covGaussMix (π n : Measure (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ))
      rw [map_eq_covGaussMix_of_hasCondDistrib (hY n), hfst]
    simp_rw [e']
    refine tendsto_covGaussMixP_of_tendsto (π := π) (fun n => ?_) hπlim
    rw [← hfst]
    exact (ae_map_iff measurable_fst.aemeasurable isClosed_setOfPred_posSemidef.measurableSet).2 (hC n)
  exact tendsto_measure_offDiagBlock_of_hasCondDistrib (C := fun _ => Prod.fst) hY hC hind hY'
    hlim i j hε

end EmpiricalProcess
