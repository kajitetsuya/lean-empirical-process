/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLVectorVariance

/-!
# Double/debiased machine learning: Corollary 3.2 (semiparametric efficiency)

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Corollary 3.2 (p. C27) states that if the score `ψ` is efficient for estimating `θ₀` at `P`
in the semiparametric sense of van der Vaart (1998, *Asymptotic Statistics*, Chapter 25), then
the large-sample variance `σ² = J₀⁻¹ P[ψψ′] (J₀⁻¹)′` of the DML estimator (Theorem 3.1) reaches
the semiparametric efficiency bound. This file proves the algebraic content of the corollary
for a vector parameter and a linear score, and combines it with the vector Theorem 3.1.

## Formalization of efficiency

Let `ℓ̃` be the efficient score at `P` (an `ℝ^d`-valued function with `P ‖ℓ̃‖² < ∞`) and
`Ĩ = P[ℓ̃ ℓ̃′]` the efficient information (`infoMatrix`), assumed nonsingular. The efficiency
bound is `Ĩ⁻¹`, the covariance `P[ψ̃ ψ̃′]` of the efficient influence function `ψ̃ = Ĩ⁻¹ ℓ̃`.
"The score `ψ` is efficient" is formalized as:

* `ψ(·; θ₀, η₀) = A ℓ̃` `P`-a.e. for some matrix `A` (the score is the efficient score up to a
  linear transformation), and
* `J₀ = −P[ψ ℓ̃′]`, the derivative identity `∂_θ P ψ(·; θ, η₀)|_{θ₀} = −P[ψ ℓ̃′]` satisfied by an
  unbiased estimating function orthogonal to the nuisance tangent space in a regular model.

Both enter as hypotheses. The second is a regularity property of the model and the score,
not derived here: differentiating the unbiasedness `P_{θ,η₀} ψ(·; θ, η₀) = 0` under the
integral along the parametric submodel gives `∂_θ P ψ = −P[ψ ℓ̇′]` with `ℓ̇` the score for
`θ`, and orthogonality of `ψ` to the nuisance tangent space replaces `ℓ̇` by `ℓ̃` (van der
Vaart, 1998, *Asymptotic Statistics*, Chapter 25, the setting of the paper's citation; the
chapter is cited as a whole, without a section number).

## Main statements

* `dmlVarianceVec_eq_inv_infoMatrix_of_efficient`: **Corollary 3.2**, algebraic form:
  `σ² = Ĩ⁻¹`.
* `infoMatrix_inv_mulVec`: `Ĩ⁻¹ = P[ψ̃ ψ̃′]` for `ψ̃ = Ĩ⁻¹ ℓ̃`.
* `tendstoInDistribution_dml2Vec_of_efficient`, `tendstoInDistribution_dml1Vec_of_efficient`:
  **Corollary 3.2** with Theorem 3.1: `√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for any `σₙ` with
  `σₙ σₙ′ = Ĩₙ⁻¹`, i.e. the DML estimators are asymptotically normal with variance equal to the
  efficiency bound.
* Non-vacuity: `dmlVarianceVec_signLawPi_eq_inv_infoMatrix` (independent two-point
  coordinates, `ℓ̃(w) = w`, `A = I`, `Ĩ = I`).

## Deviations from the paper

* The paper states the corollary at a single `P ∈ 𝒫 ⊂ 𝒫_N`; here the algebraic identity is
  stated for each law `Pₙ` of a sequence and the distributional form along a sequence. The
  invertibility of `A` is not assumed: it follows from the identities (`J₀ = −A Ĩ` with `J₀`
  and `Ĩ` invertible).
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

section Efficiency

variable {d : ℕ} {𝒲 : Type*} [MeasurableSpace 𝒲]

/-- The information matrix `P[g g′]` of an `ℝ^d`-valued function `g` (for the efficient score
`g = ℓ̃` this is the efficient information `Ĩ`). -/
noncomputable def infoMatrix (Q : Measure 𝒲) (g : 𝒲 → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i l => ∫ w, g w i * g w l ∂Q

theorem transpose_infoMatrix (Q : Measure 𝒲) (g : 𝒲 → Fin d → ℝ) :
    (infoMatrix Q g)ᵀ = infoMatrix Q g := by
  funext i l
  simp only [transpose_apply, infoMatrix, mul_comm]

/-- `P[(A g)(A g)′] = A P[g g′] A′` for square-integrable `g`. -/
theorem infoMatrix_mulVec (Q : Measure 𝒲) {g : 𝒲 → Fin d → ℝ}
    (hg : ∀ i, MemLp (fun w => g w i) 2 Q) (A : Matrix (Fin d) (Fin d) ℝ) :
    infoMatrix Q (fun w => A *ᵥ g w) = A * infoMatrix Q g * Aᵀ := by
  funext i l
  have hint : ∀ a b, Integrable (fun w => g w a * g w b) Q := fun a b =>
    (hg a).integrable_mul (hg b)
  have hpt : ∀ w, (A *ᵥ g w) i * (A *ᵥ g w) l =
      ∑ p, ∑ m, A i m * A l p * (g w m * g w p) := fun w => by
    simp only [mulVec, dotProduct, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [infoMatrix, hpt]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun m _ => (hint m p).const_mul _]
  rw [mul_mul_transpose_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun m _ => (hint m p).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul]
  simp only [infoMatrix]
  ring

/-- The covariance of the efficient influence function `ψ̃ = Ĩ⁻¹ ℓ̃` is `Ĩ⁻¹`, the
semiparametric efficiency bound. -/
theorem infoMatrix_inv_mulVec (Q : Measure 𝒲) {g : 𝒲 → Fin d → ℝ}
    (hg : ∀ i, MemLp (fun w => g w i) 2 Q) (hI : IsUnit (infoMatrix Q g)) :
    infoMatrix Q (fun w => (infoMatrix Q g)⁻¹ *ᵥ g w) = (infoMatrix Q g)⁻¹ := by
  have hdet : IsUnit (infoMatrix Q g).det := (isUnit_iff_isUnit_det _).1 hI
  rw [infoMatrix_mulVec Q hg, transpose_nonsing_inv, transpose_infoMatrix,
    nonsing_inv_mul _ hdet, Matrix.one_mul]

variable {𝒵 : Type*}

/-- **Corollary 3.2** (p. C27), algebraic form, for a vector linear score at the law `Pₙ`: if
the score is efficient in the sense that `ψ(·; θ₀, η₀) = A ℓ̃` `Pₙ`-a.e. for a matrix `A` and a
square-integrable `ℓ̃` with nonsingular information `Ĩ = Pₙ[ℓ̃ ℓ̃′]`, and the Jacobian satisfies
`J₀ = −Pₙ[ψ ℓ̃′]` (the derivative identity of an unbiased estimating function orthogonal to the
nuisance tangent space), and `J₀` is nonsingular (Assumption 3.1(e)), then the asymptotic
variance of Theorem 3.1 is the efficiency bound:
`σ² = J₀⁻¹ Pₙ[ψψ′] (J₀⁻¹)′ = Ĩ⁻¹`. -/
theorem dmlVarianceVec_eq_inv_infoMatrix_of_efficient {P : ℕ → Measure 𝒲}
    {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ}
    {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} (n : ℕ) {ℓ : 𝒲 → Fin d → ℝ}
    (hℓ : ∀ i, MemLp (fun w => ℓ w i) 2 (P n)) (hI : IsUnit (infoMatrix (P n) ℓ))
    (hJu : IsUnit (vecJacobian P ψa η₀ n)) {A : Matrix (Fin d) (Fin d) ℝ}
    (heff : ∀ᵐ w ∂(P n), vecScore ψa ψb (θ₀ n) (η₀ n) w = A *ᵥ ℓ w)
    (hJ : ∀ i l, vecJacobian P ψa η₀ n i l =
      -∫ w, vecScore ψa ψb (θ₀ n) (η₀ n) w i * ℓ w l ∂(P n)) :
    dmlVarianceVec P ψa ψb θ₀ η₀ n = (infoMatrix (P n) ℓ)⁻¹ := by
  set I := infoMatrix (P n) ℓ with hIdef
  have hIdet : IsUnit I.det := (isUnit_iff_isUnit_det _).1 hI
  have hint : ∀ a b, Integrable (fun w => ℓ w a * ℓ w b) (P n) := fun a b =>
    (hℓ a).integrable_mul (hℓ b)
  -- `Pₙ[ψψ′] = A Ĩ A′`
  have hcov : vecScoreCov P ψa ψb θ₀ η₀ n = A * I * Aᵀ := by
    rw [hIdef, ← infoMatrix_mulVec (P n) hℓ A]
    funext i l
    simp only [vecScoreCov, infoMatrix]
    refine integral_congr_ae (heff.mono fun w hw => ?_)
    simp only [hw]
  -- `J₀ = −A Ĩ`
  have hJA : vecJacobian P ψa η₀ n = -(A * I) := by
    funext i l
    rw [hJ i l, Matrix.neg_apply, Matrix.mul_apply]
    congr 1
    have hae : (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w i * ℓ w l) =ᵐ[P n]
        fun w => ∑ m, A i m * (ℓ w m * ℓ w l) := heff.mono fun w hw => by
      simp only [hw, mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [integral_congr_ae hae, integral_finsetSum _ fun m _ => (hint m l).const_mul _]
    exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul]; rfl
  set J := vecJacobian P ψa η₀ n with hJdef
  have hJdet : IsUnit J.det := (isUnit_iff_isUnit_det _).1 hJu
  have hJTdet : IsUnit Jᵀ.det := by rwa [det_transpose]
  have hAeq : A = -(J * I⁻¹) := by
    rw [hJA, neg_mul, neg_neg, Matrix.mul_assoc, mul_nonsing_inv _ hIdet, Matrix.mul_one]
  have hIT : (I⁻¹)ᵀ = I⁻¹ := by rw [transpose_nonsing_inv, hIdef, transpose_infoMatrix]
  show J⁻¹ * vecScoreCov P ψa ψb θ₀ η₀ n * (J⁻¹)ᵀ = I⁻¹
  rw [hcov, hAeq]
  calc J⁻¹ * (-(J * I⁻¹) * I * (-(J * I⁻¹))ᵀ) * (J⁻¹)ᵀ
      = (J⁻¹ * J) * ((I⁻¹ * I) * ((I⁻¹)ᵀ * (Jᵀ * (J⁻¹)ᵀ))) := by
        simp only [transpose_neg, transpose_mul, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
    _ = I⁻¹ := by
        rw [nonsing_inv_mul _ hJdet, nonsing_inv_mul _ hIdet, transpose_nonsing_inv J,
          mul_nonsing_inv _ hJTdet, hIT]
        simp

end Efficiency

section Corollary32

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

/-- **Corollary 3.2** (p. C27) with Theorem 3.1, DML2: under the hypotheses of the vector
Theorem 3.1 (`tendstoInDistribution_dml2Vec`), if at every `Pₙ` the score is efficient in the
sense of `dmlVarianceVec_eq_inv_infoMatrix_of_efficient` (efficient score `ℓ̃ₙ`, information
`Ĩₙ`), then `√N σₙ⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` for any `σₙ` with `σₙ σₙ′ = Ĩₙ⁻¹`: the
large-sample variance of the DML2 estimator is the semiparametric efficiency bound. -/
theorem tendstoInDistribution_dml2Vec_of_efficient (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} (hθm : ∀ n, Measurable (θh n)) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω))
    {ℓ : ℕ → 𝒲 → Fin d → ℝ} (hℓ : ∀ n i, MemLp (fun w => ℓ n w i) 2 (P n))
    (hI : ∀ n, IsUnit (infoMatrix (P n) (ℓ n))) {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (heff : ∀ n, ∀ᵐ w ∂(P n), vecScore ψa ψb (θ₀ n) (η₀ n) w = A n *ᵥ ℓ n w)
    (hJ : ∀ n i l, vecJacobian P ψa η₀ n i l =
      -∫ w, vecScore ψa ψb (θ₀ n) (η₀ n) w i * ℓ n w l ∂(P n))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = (infoMatrix (P n) (ℓ n))⁻¹) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      WithLp.toLp 2 (Real.sqrt (K * n) • ((σ n)⁻¹ *ᵥ (θh n ω - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) :=
  tendstoInDistribution_dml2Vec hK hS hA hZT hθm hε hθ fun n => by
    rw [hσ n, dmlVarianceVec_eq_inv_infoMatrix_of_efficient n (hℓ n) (hI n)
      (hA.isUnit_vecJacobian n) (heff n) (hJ n)]

/-- **Corollary 3.2** (p. C27) with Theorem 3.1, DML1: as
`tendstoInDistribution_dml2Vec_of_efficient`, for `θ̃ = K⁻¹ ∑ₖ θ̌ₖ` with vector DML1 fold
estimates `θ̌ₖ`. -/
theorem tendstoInDistribution_dml1Vec_of_efficient (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecCLTAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → Fin d → ℝ} (hθm : ∀ n k, Measurable fun ω => θc n ω k)
    {ε : ℕ → ℝ} (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1EstimateVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω))
    {ℓ : ℕ → 𝒲 → Fin d → ℝ} (hℓ : ∀ n i, MemLp (fun w => ℓ n w i) 2 (P n))
    (hI : ∀ n, IsUnit (infoMatrix (P n) (ℓ n))) {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (heff : ∀ n, ∀ᵐ w ∂(P n), vecScore ψa ψb (θ₀ n) (η₀ n) w = A n *ᵥ ℓ n w)
    (hJ : ∀ n i l, vecJacobian P ψa η₀ n i l =
      -∫ w, vecScore ψa ψb (θ₀ n) (η₀ n) w i * ℓ n w l ∂(P n))
    {σ : ℕ → Matrix (Fin d) (Fin d) ℝ} (hσ : ∀ n, σ n * (σ n)ᵀ = (infoMatrix (P n) (ℓ n))⁻¹) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
      (Real.sqrt (K * n) • ((σ n)⁻¹ *ᵥ ((K : ℝ)⁻¹ • ∑ k, θc n ω k - θ₀ n))))
      atTop id (fun _ => μ) (multivariateGaussian 0 1) :=
  tendstoInDistribution_dml1Vec hK hS hA hZT hθm hε hθ fun n => by
    rw [hσ n, dmlVarianceVec_eq_inv_infoMatrix_of_efficient n (hℓ n) (hI n)
      (hA.isUnit_vecJacobian n) (heff n) (hJ n)]

end Corollary32

/-! ### Non-vacuity -/

section Example

/-- `P[w w′] = I` under `signLawPi d`. -/
theorem infoMatrix_signLawPi (d : ℕ) : infoMatrix (signLawPi d) (fun w => w) = 1 := by
  funext i l
  simp only [infoMatrix]
  rw [integral_mul_eval_signLawPi, Matrix.one_apply]

/-- **Non-vacuity of Corollary 3.2** (`dmlVarianceVec_eq_inv_infoMatrix_of_efficient`): for `d`
independent two-point coordinates and the score `ψ(w; θ) = −θ + w`, the hypotheses hold with
`ℓ̃(w) = w`, `A = I` and `Ĩ = I` (`J₀ = −I = −P[ψ ℓ̃′]`), and the conclusion is `σ² = I`. The
example checks the hypotheses as identities; it does not exhibit a semiparametric model in which
`ℓ̃` is the efficient score. -/
theorem dmlVarianceVec_signLawPi_eq_inv_infoMatrix (d n : ℕ) :
    dmlVarianceVec (fun _ => signLawPi d) (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ w => w) (fun _ => 0) (fun _ => ()) n =
      (infoMatrix (signLawPi d) (fun w => w))⁻¹ := by
  have hL2 : ∀ i, MemLp (fun w : Fin d → ℝ => w i) 2 (signLawPi d) := fun i => by
    rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
    exact integrable_comp_eval_signLawPi (fun x => x ^ 2) i
  refine dmlVarianceVec_eq_inv_infoMatrix_of_efficient (P := fun _ => signLawPi d) n
    (ℓ := fun w => w) hL2 (by rw [infoMatrix_signLawPi]; exact isUnit_one) ?_ (A := 1)
    (Eventually.of_forall fun w => by simp [vecScore]) fun i l => ?_
  · have : vecJacobian (fun _ => signLawPi d)
        (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => ()) n = -1 := by
      funext i l; simp [vecJacobian]
    rw [this]
    exact isUnit_one.neg
  · have h := integral_mul_eval_signLawPi (d := d) i l
    simp only [vecJacobian, vecScore, mulVec_zero, zero_add]
    rw [h]
    by_cases hil : i = l <;> simp [hil, Matrix.neg_apply]

end Example

end EmpiricalProcess.DoubleML
