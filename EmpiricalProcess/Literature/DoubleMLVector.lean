/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLLinear

/-!
# Double/debiased machine learning with a vector parameter

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

This file proves the linear expansion of Theorem 3.1 (p. C26, display (3.10)) for a vector
parameter `θ ∈ ℝ^d` (`d` fixed), a linear score `ψ(w; θ, η) = ψᵃ(w; η) θ + ψᵇ(w; η)` with
`ψᵃ` a `d × d` matrix (display (3.6), p. C24), and the DML2 estimator with cross-fitting
(Definition 3.2, p. C23), along an arbitrary sequence of laws. The setting (folds, `foldMean`,
`CrossFitSample`) is that of the scalar case.

## Main statements

* `tendstoInMeasure_vecJacobian_mulVec_dml2_add`: **Theorem 3.1, DML2, vector case**, Jacobian
  form: `J₀ √N (θ̃ − θ₀) + N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0` in probability, coordinatewise.
* `tendstoInMeasure_sqrt_mul_dml2Vec_sub`: the same in the form
  `√N (θ̃ − θ₀) + J₀⁻¹ N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0`. The normalization by `σ⁻¹` and the
  limit `N(0, I_d)` are in `EmpiricalProcess.Literature.DoubleMLVectorCLT`.
* `tendstoInMeasure_dmlJacobianVec_sub`, `tendstoInMeasure_dml2ScoreVec_sub`: Steps 2–3 of the
  proof ((A.13), (A.15)) entry by entry, from the scalar fold bounds.
* `le_norm_mulVec_of_abs_sub_le`, `isUnit_of_le_norm_mulVec`: the inversion of `Ĵ₀` (Step 1,
  pp. C53–C54) via the lower bound `‖Ĵ₀ v‖ ≥ (c₀/2) ‖v‖` on an event of probability tending
  to one.
* Non-vacuity: `vecLinearScoreAssumptions_signLaw`, `isDML2EstimateVec_signLaw_mean` and
  `tendstoInMeasure_sqrt_mul_dml2Vec_sub_signLaw` (replicated two-point mean, any `d`; the
  remainder vanishes identically there, and for `d ≥ 2` the matrix `E ψψ′` is singular, so
  Assumption 3.2(d) fails).

## Deviations from the paper

* Norms on `ℝ^d` are sup norms, and Assumption 3.1(e) enters as `c₀ ‖v‖ ≤ ‖J₀ v‖`, which the
  paper's singular-value bound implies with `c₀/√d`; the moment and rate conditions of
  Assumption 3.2(b)–(c) are imposed coordinate by coordinate (implied by the paper's norm
  bounds). Only `q ≥ 2` is used.
* The DML2 estimate enters through the condition used in the proof: whenever `Ĵ₀` is
  invertible, `‖K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})‖ ≤ εₙ` (sup norm). The paper's definition
  (3.5) implies it in any norm dominating the sup norm (on that event the infimum in (3.5) is
  `0`); `IsDML2EstimateVec.norm_le` derives it from the sup-norm form of (3.5).
* The remainder is `o_P(1)` coordinatewise, not `O_P(ρ_N)`; the bias condition is the
  conclusion of the Taylor argument for `I_{4,k}` (p. C56), as in the scalar case.

## Related files

The `O_P(ρ_N)` rate for a vector parameter is in
`EmpiricalProcess.Literature.DoubleMLVectorRates` (the scalar rate is in
`EmpiricalProcess.Literature.DoubleMLRates`), and Corollary 3.2 in
`EmpiricalProcess.Literature.DoubleMLEfficiency`. The vector DML1 estimator and
the central limit theorem `⇝ N(0, I_d)` are in
`EmpiricalProcess.Literature.DoubleMLVectorCLT`; the matrix variance estimator of Theorem 3.2
and Corollary 3.1 for `ℓ′θ₀` are in `EmpiricalProcess.Literature.DoubleMLVectorVariance`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

/-! ### Linear algebra in the sup norm -/

section Linalg

variable {d : ℕ}

/-- `‖M v‖ ≤ d a ‖v‖` (sup norms) when all entries of `M` are bounded by `a ≥ 0`. -/
theorem norm_mulVec_le_of_abs_le {M : Matrix (Fin d) (Fin d) ℝ} {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ i l, |M i l| ≤ a) (v : Fin d → ℝ) : ‖M *ᵥ v‖ ≤ d * a * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  simp only [mulVec, dotProduct]
  calc |∑ l, M i l * v l| ≤ ∑ l, |M i l| * |v l| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun l _ => abs_mul _ _
    _ ≤ ∑ _l : Fin d, a * ‖v‖ := Finset.sum_le_sum fun l _ =>
        mul_le_mul (ha i l) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v l)
          (abs_nonneg _) ha0
    _ = d * a * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- A lower bound `c ‖v‖ ≤ ‖J v‖` survives entrywise perturbations of size
`c / (2(d + 1))`, with constant `c / 2`. -/
theorem le_norm_mulVec_of_abs_sub_le {J Jh : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c)
    (hJ : ∀ v, c * ‖v‖ ≤ ‖J *ᵥ v‖) (hJh : ∀ i l, |Jh i l - J i l| ≤ c / (2 * (d + 1)))
    (v : Fin d → ℝ) : c / 2 * ‖v‖ ≤ ‖Jh *ᵥ v‖ := by
  have h1 := norm_mulVec_le_of_abs_le (M := Jh - J) (a := c / (2 * (d + 1))) (by positivity)
    (fun i l => by simpa using hJh i l) v
  have h2 : J *ᵥ v = Jh *ᵥ v - (Jh - J) *ᵥ v := by rw [sub_mulVec]; abel
  have h3 : ‖J *ᵥ v‖ ≤ ‖Jh *ᵥ v‖ + ‖(Jh - J) *ᵥ v‖ := by
    rw [h2]; exact norm_sub_le _ _
  have hd : (d : ℝ) * (c / (2 * (d + 1))) ≤ c / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h4 : (d : ℝ) * (c / (2 * (d + 1))) * ‖v‖ ≤ c / 2 * ‖v‖ :=
    mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  linarith [hJ v]

/-- A matrix with `c ‖v‖ ≤ ‖J v‖`, `c > 0`, is invertible. -/
theorem isUnit_of_le_norm_mulVec {J : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c)
    (hJ : ∀ v, c * ‖v‖ ≤ ‖J *ᵥ v‖) : IsUnit J := by
  refine mulVec_injective_iff_isUnit.1 fun v w hvw => ?_
  have h := hJ (v - w)
  rw [mulVec_sub, hvw, sub_self, norm_zero] at h
  have : ‖v - w‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (v - w)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The sup norm is at most the sum of the absolute values of the coordinates. -/
theorem norm_le_sum_abs (v : Fin d → ℝ) : ‖v‖ ≤ ∑ i, |v i| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)

end Linalg

/-! ### Boundedness in probability on events of probability tending to one -/

section OnEvents

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If `|Xₙ| ≤ |Yₙ|` on events `Aₙ` with `Pr(Aₙᶜ) → 0` and `Yₙ = O_P(1)`, then `Xₙ = O_P(1)`. -/
theorem IsBoundedInProbability.of_abs_le_on {X Y : ℕ → Ω → ℝ} {A : ℕ → Set Ω}
    (hA : Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0)) (hY : IsBoundedInProbability μ Y)
    (hle : ∀ n, ∀ ω ∈ A n, |X n ω| ≤ |Y n ω|) : IsBoundedInProbability μ X := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨M, ?_⟩
  filter_upwards [hM, (ENNReal.tendsto_nhds_zero.1 hA) (δ / 2) (ENNReal.half_pos hδ.ne')]
    with n hn1 hn2
  calc μ {ω | M ≤ |X n ω|} ≤ μ ((A n)ᶜ ∪ {ω | M ≤ |Y n ω|}) := by
        refine measure_mono fun ω hω => ?_
        by_cases hωA : ω ∈ A n
        · exact Or.inr ((show M ≤ |X n ω| from hω).trans (hle n ω hωA))
        · exact Or.inl hωA
    _ ≤ μ (A n)ᶜ + μ {ω | M ≤ |Y n ω|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn2 hn1
    _ = δ := ENNReal.add_halves δ

end OnEvents

/-! ### The vector linear score and the DML2 estimator -/

section VecEstimator

variable {d : ℕ} {𝒲 𝒵 : Type*}

/-- The vector linear score `ψ(w; θ, η) = ψᵃ(w; η) θ + ψᵇ(w; η)` of display (3.6), p. C24,
with `ψᵃ` a `d × d` matrix and `θ, ψᵇ ∈ ℝ^d`. -/
def vecScore (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ) (ψb : 𝒵 → 𝒲 → Fin d → ℝ)
    (θ : Fin d → ℝ) (z : 𝒵) (w : 𝒲) : Fin d → ℝ :=
  ψa z w *ᵥ θ + ψb z w

/-- The pooled Jacobian `Ĵ₀ = K⁻¹ ∑ₖ E_{n,k} ψᵃ(W; η̂_{0,k})` (p. C53), a `d × d` matrix. -/
noncomputable def dmlJacobianVec {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) : Matrix (Fin d) (Fin d) ℝ :=
  fun i l => (K : ℝ)⁻¹ * ∑ k, foldMean y k (fun w => ψa (z k) w i l)

/-- The pooled DML2 estimating function `θ ↦ K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂_{0,k})` of (3.4),
p. C23, with values in `ℝ^d`. -/
noncomputable def dml2ScoreVec {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (θ : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => (K : ℝ)⁻¹ * ∑ k, foldMean y k (fun w => vecScore ψa ψb θ (z k) w i)

theorem foldMean_sub_foldMean {K n : ℕ} (y : Fin K × Fin n → 𝒲) (k : Fin K) (f g : 𝒲 → ℝ) :
    foldMean y k f - foldMean y k g = foldMean y k (fun w => f w - g w) := by
  unfold foldMean; rw [← mul_sub, ← Finset.sum_sub_distrib]

theorem foldMean_sum {K n : ℕ} {ι : Type*} (s : Finset ι) (y : Fin K × Fin n → 𝒲)
    (k : Fin K) (f : ι → 𝒲 → ℝ) :
    foldMean y k (fun w => ∑ l ∈ s, f l w) = ∑ l ∈ s, foldMean y k (f l) := by
  unfold foldMean; rw [Finset.sum_comm, Finset.mul_sum]

theorem foldMean_mul_const {K n : ℕ} (y : Fin K × Fin n → 𝒲) (k : Fin K) (f : 𝒲 → ℝ)
    (c : ℝ) : foldMean y k (fun w => f w * c) = foldMean y k f * c := by
  unfold foldMean; rw [← Finset.sum_mul]; ring

theorem dml2ScoreVec_sub {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (θ θ' : Fin d → ℝ) :
    dml2ScoreVec ψa ψb y z θ - dml2ScoreVec ψa ψb y z θ' =
      dmlJacobianVec ψa y z *ᵥ (θ - θ') := by
  funext i
  have hpt : ∀ k w, vecScore ψa ψb θ (z k) w i - vecScore ψa ψb θ' (z k) w i =
      ∑ l, ψa (z k) w i l * (θ l - θ' l) := fun k w => by
    simp only [vecScore, Pi.add_apply, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [Pi.sub_apply, dml2ScoreVec, dmlJacobianVec, mulVec, dotProduct]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [foldMean_sub_foldMean, hpt, foldMean_sum, foldMean_mul_const]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The DML2 estimator, vector case** (Definition 3.2, p. C23): `θ̃` is an approximate
`ε`-solution of (3.4) in the sense of (3.5), with the sup norm on `ℝ^d` and `Θ = ℝ^d`. -/
def IsDML2EstimateVec {K n : ℕ} (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵) (ε : ℝ)
    (θ : Fin d → ℝ) : Prop :=
  ∀ θ', ‖dml2ScoreVec ψa ψb y z θ‖ ≤ ‖dml2ScoreVec ψa ψb y z θ'‖ + ε

/-- If the pooled Jacobian is invertible, a vector DML2 estimate solves (3.4) up to `ε`. -/
theorem IsDML2EstimateVec.norm_le {K n : ℕ} {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ}
    {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {y : Fin K × Fin n → 𝒲} {z : Fin K → 𝒵} {ε : ℝ}
    {θ : Fin d → ℝ} (h : IsDML2EstimateVec ψa ψb y z ε θ) (hJ : IsUnit (dmlJacobianVec ψa y z)) :
    ‖dml2ScoreVec ψa ψb y z θ‖ ≤ ε := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.2 hJ (-dml2ScoreVec ψa ψb y z θ)
  have h0 : dml2ScoreVec ψa ψb y z (v + θ) = 0 := by
    have := dml2ScoreVec_sub ψa ψb y z (v + θ) θ
    rw [add_sub_cancel_right, hv, sub_eq_iff_eq_add] at this
    rw [this, neg_add_cancel]
  simpa [h0] using h (v + θ)

/-- An exact solution of (3.4) is a vector DML2 estimate with `ε = 0`. -/
theorem isDML2EstimateVec_of_eq_zero {K n : ℕ} {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ}
    {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {y : Fin K × Fin n → 𝒲} {z : Fin K → 𝒵} {θ : Fin d → ℝ}
    (h : dml2ScoreVec ψa ψb y z θ = 0) : IsDML2EstimateVec ψa ψb y z 0 θ := fun θ' => by
  rw [h, norm_zero, add_zero]; exact norm_nonneg _

variable [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]

/-- The Jacobian `J₀ = Pₙ ψᵃ(·; η₀)` (Assumption 3.1(e)), a `d × d` matrix. -/
noncomputable def vecJacobian (P : ℕ → Measure 𝒲) (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ)
    (η₀ : ℕ → 𝒵) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i l => ∫ w, ψa (η₀ n) w i l ∂(P n)

/-- **Assumptions 3.1 and 3.2(b)–(c)** (pp. C24–C25) for a vector linear score along a
sequence of laws `Pₙ`, coordinate by coordinate, with constants `c₀ > 0`, `c₁`, `q ≥ 2` and a
sequence `δₙ → 0`; the realization sets `Tₙ` contain `η₀ₙ`. Norms on `ℝ^d` are sup norms.

* `integral_score`: Assumption 3.1(a), `Pₙ ψ(·; θ₀, η₀) = 0`.
* `jacobian_lower`: `c₀ ‖v‖ ≤ ‖J₀ v‖`. The paper's Assumption 3.1(e) (singular values of `J₀`
  at least `c₀`, Euclidean norm) implies this with `c₀ / √d` in place of `c₀`.
* `bias`: `√n |Pₙ ψᵢ(·; θ₀, η)| ≤ δₙ` for `η ∈ Tₙ` and every coordinate `i`; as in the scalar
  case (`LinearScoreAssumptions.bias`) it is the conclusion of the Taylor argument for `I_{4,k}`
  on p. C56 from Assumptions 3.1(c)–(d) and the bound on `λ′_N`.
* `moment_score`, `moment_ψa`: Assumption 3.2(b) coordinatewise, `Pₙ |ψᵢ|^q ≤ c₁^q`,
  `Pₙ |ψᵃᵢₗ|^q ≤ c₁^q` on `Tₙ` (implied by the paper's norm bounds).
* `rate_jacobian`, `rate_score`: Assumption 3.2(c) coordinatewise, `r_N ≤ δ_N`, `r′_N ≤ δ_N`
  (implied by the paper's norm bounds).

The upper bound on the singular values of `J₀` and Assumption 3.2(d) are not needed for the
linear expansion. Only `q ≥ 2` is used (the paper has `q > 2`, needed for the CLT). -/
structure VecLinearScoreAssumptions (P : ℕ → Measure 𝒲)
    (ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ) (ψb : 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : ℕ → Fin d → ℝ)
    (η₀ : ℕ → 𝒵) (T : ℕ → Set 𝒵) (c₀ c₁ q : ℝ) (δ : ℕ → ℝ) : Prop where
  c₀_pos : 0 < c₀
  two_le_q : 2 ≤ q
  tendsto_δ : Tendsto δ atTop (𝓝 0)
  measurable_ψa : ∀ i l, Measurable (Function.uncurry fun z w => ψa z w i l)
  measurable_ψb : ∀ i, Measurable (Function.uncurry fun z w => ψb z w i)
  integral_score : ∀ n i, ∫ w, vecScore ψa ψb (θ₀ n) (η₀ n) w i ∂(P n) = 0
  jacobian_lower : ∀ n v, c₀ * ‖v‖ ≤ ‖vecJacobian P ψa η₀ n *ᵥ v‖
  bias : ∀ n i, ∀ z ∈ T n,
    Real.sqrt n * |∫ w, vecScore ψa ψb (θ₀ n) z w i ∂(P n)| ≤ δ n
  measurableSet_T : ∀ n, MeasurableSet (T n)
  mem_T : ∀ n, η₀ n ∈ T n
  integrable_score : ∀ n i, ∀ z ∈ T n,
    Integrable (fun w => |vecScore ψa ψb (θ₀ n) z w i| ^ q) (P n)
  moment_score : ∀ n i, ∀ z ∈ T n, ∫ w, |vecScore ψa ψb (θ₀ n) z w i| ^ q ∂(P n) ≤ c₁ ^ q
  integrable_ψa : ∀ n i l, ∀ z ∈ T n, Integrable (fun w => |ψa z w i l| ^ q) (P n)
  moment_ψa : ∀ n i l, ∀ z ∈ T n, ∫ w, |ψa z w i l| ^ q ∂(P n) ≤ c₁ ^ q
  rate_jacobian : ∀ n i l, ∀ z ∈ T n,
    |∫ w, ψa z w i l ∂(P n) - ∫ w, ψa (η₀ n) w i l ∂(P n)| ≤ δ n
  rate_score : ∀ n i, ∀ z ∈ T n, ∫ w, (vecScore ψa ψb (θ₀ n) z w i -
    vecScore ψa ψb (θ₀ n) (η₀ n) w i) ^ 2 ∂(P n) ≤ δ n ^ 2

namespace VecLinearScoreAssumptions

variable {P : ℕ → Measure 𝒲} {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ}
  {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵}
  {c₀ c₁ q : ℝ} {δ : ℕ → ℝ} (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
include hA

theorem measurable_score_uncurry (θ : Fin d → ℝ) (i : Fin d) :
    Measurable (Function.uncurry fun z w => vecScore ψa ψb θ z w i) := by
  simp only [vecScore, Pi.add_apply, mulVec, dotProduct]
  exact (Finset.measurable_sum _ fun l _ => (hA.measurable_ψa i l).mul_const _).add
    (hA.measurable_ψb i)

theorem measurable_score (θ : Fin d → ℝ) (i : Fin d) (z : 𝒵) :
    Measurable fun w => vecScore ψa ψb θ z w i :=
  (hA.measurable_score_uncurry θ i).comp (measurable_const.prodMk measurable_id)

theorem measurable_ψa_apply (i l : Fin d) (z : 𝒵) : Measurable fun w => ψa z w i l :=
  (hA.measurable_ψa i l).comp (measurable_const.prodMk measurable_id)

variable [∀ n, IsProbabilityMeasure (P n)]

theorem memLp_ψa (n : ℕ) (i l : Fin d) (z : 𝒵) (hz : z ∈ T n) :
    MemLp (fun w => ψa z w i l) 2 (P n) :=
  memLp_two_of_integrable_abs_rpow (hA.measurable_ψa_apply i l z).aestronglyMeasurable
    hA.two_le_q (hA.integrable_ψa n i l z hz)

theorem integral_ψa_sq_le (n : ℕ) (i l : Fin d) (z : 𝒵) (hz : z ∈ T n) :
    ∫ w, ψa z w i l ^ 2 ∂(P n) ≤ 1 + c₁ ^ q :=
  (integral_sq_le_one_add_integral_abs_rpow (hA.measurable_ψa_apply i l z).aestronglyMeasurable
    hA.two_le_q (hA.integrable_ψa n i l z hz)).trans (by linarith [hA.moment_ψa n i l z hz])

theorem memLp_score (n : ℕ) (i : Fin d) (z : 𝒵) (hz : z ∈ T n) :
    MemLp (fun w => vecScore ψa ψb (θ₀ n) z w i) 2 (P n) :=
  memLp_two_of_integrable_abs_rpow (hA.measurable_score (θ₀ n) i z).aestronglyMeasurable
    hA.two_le_q (hA.integrable_score n i z hz)

theorem integral_score_sq_le (n : ℕ) (i : Fin d) :
    ∫ w, vecScore ψa ψb (θ₀ n) (η₀ n) w i ^ 2 ∂(P n) ≤ 1 + c₁ ^ q :=
  (integral_sq_le_one_add_integral_abs_rpow
    (hA.measurable_score (θ₀ n) i (η₀ n)).aestronglyMeasurable hA.two_le_q
    (hA.integrable_score n i _ (hA.mem_T n))).trans
    (by linarith [hA.moment_score n i _ (hA.mem_T n)])

end VecLinearScoreAssumptions

end VecEstimator

/-! ### Theorem 3.1 for a vector parameter: the linear expansion -/

section Theorem31Vec

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa : 𝒵 → 𝒲 → Matrix (Fin d) (Fin d) ℝ} {ψb : 𝒵 → 𝒲 → Fin d → ℝ} {θ₀ : ℕ → Fin d → ℝ}
  {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem IsBoundedInProbability.abs {X : ℕ → Ω → ℝ} (hX : IsBoundedInProbability μ X) :
    IsBoundedInProbability μ (fun n ω => |X n ω|) := by
  simpa only [IsBoundedInProbability, abs_abs] using hX

/-- Step 2 (A.13), vector case: every entry of `Ĵ₀ − J₀` tends to `0` in probability. -/
theorem tendstoInMeasure_dmlJacobianVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (i l : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω) i l - vecJacobian P ψa η₀ n i l)
      atTop 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hfold : ∀ k : Fin K, TendstoInMeasure μ (fun (n : ℕ) ω =>
      foldMean (fun j => X n j ω) k (fun w => ψa (Z n k ω) w i l) - vecJacobian P ψa η₀ n i l)
      atTop 0 := fun k =>
    tendstoInMeasure_foldMean_sub (g := fun _ z w => ψa z w i l)
      (J := fun n => vecJacobian P ψa η₀ n i l) hS.measurable_sample hS.iIndepFun_sample
      hS.map_sample k (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k)
      hA.measurableSet_T (hZT k) (fun _ => hA.measurable_ψa i l)
      (fun n z hz => hA.memLp_ψa n i l z hz) (fun n z hz => hA.integral_ψa_sq_le n i l z hz)
      hA.tendsto_δ (fun n z hz => hA.rate_jacobian n i l z hz)
  have h := tendstoInMeasure_zero_const_mul (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|)
    (tendstoInMeasure_zero_sum Finset.univ fun k _ => hfold k) fun _ => le_rfl
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [dmlJacobianVec]
  exact inv_mul_sum_sub_const hK0 _ _

/-- Step 3 (A.15), vector case, coordinate `i`:
`√N K⁻¹ ∑ₖ E_{n,k} ψᵢ(W; θ₀, η̂_{0,k}) − K^{-1/2} ∑ₖ 𝔾_{n,k} ψᵢ(·; θ₀, η₀) → 0`. -/
theorem tendstoInMeasure_dml2ScoreVec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (i : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θ₀ n) i -
      (Real.sqrt K)⁻¹ * ∑ k, empProc (P n) (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w i)
        (foldSample (fun j => X n j ω) k)) atTop 0 := by
  have hfold : ∀ k : Fin K, TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
      foldMean (fun j => X n j ω) k (fun w => vecScore ψa ψb (θ₀ n) (Z n k ω) w i) -
      empProc (P n) (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w i)
        (foldSample (fun j => X n j ω) k)) atTop 0 := fun k =>
    tendstoInMeasure_sqrt_mul_foldMean_sub_empProc
      (g := fun n z w => vecScore ψa ψb (θ₀ n) z w i) hS.measurable_sample hS.iIndepFun_sample
      hS.map_sample k (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k)
      hA.measurableSet_T (hZT k) (fun n => hA.measurable_score_uncurry (θ₀ n) i) hA.mem_T
      (fun n z hz => hA.memLp_score n i z hz) (fun n => hA.integral_score n i)
      (v := fun n => δ n ^ 2) (by simpa using hA.tendsto_δ.pow 2)
      (fun n z hz => hA.rate_score n i z hz) hA.tendsto_δ (fun n z hz => hA.bias n i z hz)
  have h := tendstoInMeasure_zero_const_mul (c := fun _ => (Real.sqrt K)⁻¹)
    (C := |(Real.sqrt K)⁻¹|) (tendstoInMeasure_zero_sum Finset.univ fun k _ => hfold k)
    fun _ => le_rfl
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [dml2ScoreVec]
  rw [sqrt_mul_mul_inv_mul hK, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]

/-- **Theorem 3.1, DML2 case, vector parameter** (p. C26, display (3.10), linear expansion with
an `o_P(1)` remainder; proof pp. C53–C56), in Jacobian form, coordinate `i`: along an arbitrary
sequence of laws, under the cross-fitting scheme, `VecLinearScoreAssumptions`,
`Pr(η̂_{0,k} ∉ T_N) → 0` and `√N εₙ → 0`, every `θ̃` with `‖K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})‖ ≤ εₙ`
whenever `Ĵ₀` is invertible (implied by the DML2 definition (3.5)) satisfies
`J₀ √N (θ̃ − θ₀) + N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0` in probability, `N = K n`. The proof follows
Step 1 of the paper with the inversion of `Ĵ₀` replaced by the lower bound
`‖Ĵ₀ v‖ ≥ (c₀/2) ‖v‖` on an event of probability tending to one. -/
theorem tendstoInMeasure_vecJacobian_mulVec_dml2_add (hK : 0 < K)
    (hS : CrossFitSample μ K X P Z) (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsUnit (dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω)) →
      ‖dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤ ε n)
    (i : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      (vecJacobian P ψa η₀ n *ᵥ (Real.sqrt (K * n) • (θh n ω - θ₀ n))) i +
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i) atTop 0 := by
  have hc₀ := hA.c₀_pos
  set J := vecJacobian P ψa η₀ with hJ
  set Jh : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω) with hJh
  set Sv : ℕ → Ω → Fin d → ℝ := fun n ω =>
    Real.sqrt (K * n) • dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θ₀ n) with hSv
  set Uv : ℕ → Ω → Fin d → ℝ := fun n ω =>
    Real.sqrt (K * n) • dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) with hUv
  set Lv : ℕ → Ω → Fin d → ℝ := fun n ω i => (Real.sqrt K)⁻¹ * ∑ k,
    empProc (P n) (fun w => vecScore ψa ψb (θ₀ n) (η₀ n) w i)
      (foldSample (fun j => X n j ω) k) with hLv
  set Dv : ℕ → Ω → Fin d → ℝ := fun n ω => Real.sqrt (K * n) • (θh n ω - θ₀ n) with hDv
  have hJconv : ∀ i l, TendstoInMeasure μ (fun n ω => Jh n ω i l - J n i l) atTop 0 :=
    tendstoInMeasure_dmlJacobianVec_sub hK hS hA hZT
  have hSL : ∀ i, TendstoInMeasure μ (fun n ω => Sv n ω i - Lv n ω i) atTop 0 :=
    tendstoInMeasure_dml2ScoreVec_sub hK hS hA hZT
  have hL : ∀ i, IsBoundedInProbability μ (fun n ω => Lv n ω i) := fun i =>
    (IsBoundedInProbability.sum Finset.univ fun k _ =>
      isBoundedInProbability_empProc_fold hS.measurable_sample hS.iIndepFun_sample
        hS.map_sample k (fun n => hA.memLp_score n i _ (hA.mem_T n))
        (fun n => hA.integral_score_sq_le n i)).const_mul
      (c := fun _ => (Real.sqrt K)⁻¹) (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  have hid : ∀ n ω, Jh n ω *ᵥ Dv n ω = Uv n ω - Sv n ω := fun n ω => by
    simp only [hDv, hUv, hSv, hJh]
    rw [mulVec_smul, ← smul_sub, dml2ScoreVec_sub]
  set a : ℝ := c₀ / (2 * (d + 1)) with ha
  have ha0 : 0 < a := by positivity
  set G : ℕ → Set Ω := fun n => {ω | ∀ i l, |Jh n ω i l - J n i l| < a} with hG
  have hGc : Tendsto (fun n => μ (G n)ᶜ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ p : Fin d × Fin d,
        μ {ω | a ≤ |Jh n ω p.1 p.2 - J n p.1 p.2|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (p : Fin d × Fin d) _ =>
        (tendstoInMeasure_zero_iff_abs.1 (hJconv p.1 p.2)) a ha0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine le_trans (measure_mono fun ω hω => ?_) (measure_iUnion_fintype_le μ _)
    simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨i, l, h⟩ := hω
    exact Set.mem_iUnion.2 ⟨(i, l), h⟩
  have hlow : ∀ n, ∀ ω ∈ G n, ∀ v, c₀ / 2 * ‖v‖ ≤ ‖Jh n ω *ᵥ v‖ := fun n ω hω v =>
    le_norm_mulVec_of_abs_sub_le hc₀ (hA.jacobian_lower n) (fun i l => (hω i l).le) v
  have hU : ∀ i, TendstoInMeasure μ (fun n ω => Uv n ω i) atTop 0 := fun i =>
    tendstoInMeasure_zero_of_abs_le_const_on hGc (a := fun n => |Real.sqrt (K * n) * ε n|)
      (by simpa using hε.abs) (Eventually.of_forall fun n ω hω => by
        have hunit := isUnit_of_le_norm_mulVec (half_pos hc₀) (hlow n ω hω)
        have hle := hθ n ω hunit
        have hi : |dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) i| ≤
            ‖dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm
            (dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)) i
        simp only [hUv, Pi.smul_apply, smul_eq_mul]
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hi.trans (hle.trans (le_abs_self _))) (abs_nonneg _))
  have hSb : ∀ i, IsBoundedInProbability μ (fun n ω => Sv n ω i) := fun i => by
    have h := (IsBoundedInProbability.of_tendstoInMeasure (hSL i)).add (hL i)
    simpa using h
  have hD : ∀ l, IsBoundedInProbability μ (fun n ω => Dv n ω l) := by
    intro l
    have hY : IsBoundedInProbability μ
        (fun n ω => 2 / c₀ * ∑ i, (|Uv n ω i| + |Sv n ω i|)) :=
      (IsBoundedInProbability.sum Finset.univ fun i _ =>
        ((IsBoundedInProbability.of_tendstoInMeasure (hU i)).abs).add (hSb i).abs).const_mul
        (c := fun _ => 2 / c₀) (C := |2 / c₀|) fun _ => le_rfl
    refine IsBoundedInProbability.of_abs_le_on hGc hY fun n ω hω => ?_
    have h1 := hlow n ω hω (Dv n ω)
    rw [hid] at h1
    have h2 := norm_le_sum_abs (Uv n ω - Sv n ω)
    have h3 : ∑ i, |(Uv n ω - Sv n ω) i| ≤ ∑ i, (|Uv n ω i| + |Sv n ω i|) :=
      Finset.sum_le_sum fun i _ => by simpa using abs_sub (Uv n ω i) (Sv n ω i)
    have h4 : |Dv n ω l| ≤ ‖Dv n ω‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (Dv n ω) l
    have hY0 : 0 ≤ 2 / c₀ * ∑ i, (|Uv n ω i| + |Sv n ω i|) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
    rw [abs_of_nonneg hY0]
    refine h4.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith [h1, h2, h3]
  have hfinal : TendstoInMeasure μ (fun n ω => -1 * (∑ l, Dv n ω l * (Jh n ω i l - J n i l)) +
      Uv n ω i + -1 * (Sv n ω i - Lv n ω i)) atTop 0 := by
    have h1 : TendstoInMeasure μ (fun n ω => ∑ l, Dv n ω l * (Jh n ω i l - J n i l)) atTop 0 :=
      tendstoInMeasure_zero_sum _ fun l _ =>
        tendstoInMeasure_zero_mul_of_isBoundedInProbability (hD l) (hJconv i l)
    exact tendstoInMeasure_zero_add (tendstoInMeasure_zero_add
      (tendstoInMeasure_zero_const_mul (c := fun _ => -1) (C := 1) h1 (by simp)) (hU i))
      (tendstoInMeasure_zero_const_mul (c := fun _ => -1) (C := 1) (hSL i) (by simp))
  refine hfinal.congr_left fun n => Eventually.of_forall fun ω => ?_
  have h4 := congrFun (hid n ω) i
  have hLeq : Lv n ω i = (Real.sqrt (K * n))⁻¹ *
      ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) i :=
    sum_empProc_foldSample_eq (P n) (hA.integral_score n i) (fun j => X n j ω)
  have hsum : ∑ l, Dv n ω l * (Jh n ω i l - J n i l) =
      ∑ l, Jh n ω i l * Dv n ω l - ∑ l, J n i l * Dv n ω l := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  simp only [mulVec, dotProduct, Pi.sub_apply] at h4
  show _ = (J n *ᵥ Dv n ω) i + _
  simp only [mulVec, dotProduct]
  rw [← hLeq]
  linear_combination -hsum - h4

/-- **Theorem 3.1, DML2 case, vector parameter** (p. C26, display (3.10) with an `o_P(1)`
remainder), coordinate `i`: `√N (θ̃ − θ₀) + J₀⁻¹ N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀) → 0` in probability,
under the hypotheses of `tendstoInMeasure_vecJacobian_mulVec_dml2_add`. The paper's
normalization by `σ⁻¹` and the limit `N(0, I_d)` are `tendstoInDistribution_dml2Vec`. -/
theorem tendstoInMeasure_sqrt_mul_dml2Vec_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : VecLinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → Fin d → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsUnit (dmlJacobianVec ψa (fun j => X n j ω) (fun k => Z n k ω)) →
      ‖dml2ScoreVec ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω)‖ ≤ ε n)
    (i : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt (K * n) * (θh n ω i - θ₀ n i) +
      ((vecJacobian P ψa η₀ n)⁻¹ *ᵥ fun l =>
        (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l) i) atTop 0 := by
  have hc₀ := hA.c₀_pos
  set J := vecJacobian P ψa η₀ with hJ
  set Dv : ℕ → Ω → Fin d → ℝ := fun n ω => Real.sqrt (K * n) • (θh n ω - θ₀ n) with hDv
  set Lv : ℕ → Ω → Fin d → ℝ := fun n ω l =>
    (Real.sqrt (K * n))⁻¹ * ∑ j, vecScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) l with hLv
  set w : ℕ → Ω → Fin d → ℝ := fun n ω => J n *ᵥ Dv n ω + Lv n ω with hw
  have hwc : ∀ i, TendstoInMeasure μ (fun n ω => w n ω i) atTop 0 :=
    tendstoInMeasure_vecJacobian_mulVec_dml2_add hK hS hA hZT hε hθ
  have hY : TendstoInMeasure μ (fun n ω => c₀⁻¹ * ∑ i, |w n ω i|) atTop 0 :=
    tendstoInMeasure_zero_const_mul (c := fun _ => c₀⁻¹) (C := |c₀⁻¹|)
      (tendstoInMeasure_zero_sum _ fun i _ => tendstoInMeasure_zero_abs (hwc i)) fun _ => le_rfl
  refine tendstoInMeasure_zero_of_abs_le_on (A := fun _ => Set.univ) (by simp) hY
    (Eventually.of_forall fun n ω _ => ?_)
  have hdet : IsUnit (J n).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_of_le_norm_mulVec hc₀ (hA.jacobian_lower n))
  have heq : (J n)⁻¹ *ᵥ w n ω = Dv n ω + (J n)⁻¹ *ᵥ Lv n ω := by
    rw [hw, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have htgt : Real.sqrt (K * n) * (θh n ω i - θ₀ n i) + ((J n)⁻¹ *ᵥ Lv n ω) i =
      ((J n)⁻¹ *ᵥ w n ω) i := by
    rw [heq]; rfl
  have hnorm : c₀ * ‖(J n)⁻¹ *ᵥ w n ω‖ ≤ ‖w n ω‖ := by
    have h := hA.jacobian_lower n ((J n)⁻¹ *ᵥ w n ω)
    rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h
  have hi : |((J n)⁻¹ *ᵥ w n ω) i| ≤ ‖(J n)⁻¹ *ᵥ w n ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm ((J n)⁻¹ *ᵥ w n ω) i
  show |Real.sqrt (K * n) * (θh n ω i - θ₀ n i) + ((J n)⁻¹ *ᵥ Lv n ω) i| ≤ _
  rw [htgt]
  refine le_trans ?_ (le_abs_self _)
  refine hi.trans ?_
  rw [inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
  exact hnorm.trans (norm_le_sum_abs _)

end Theorem31Vec

/-! ### Non-vacuity: a replicated two-point mean -/

section Example

/-- **Non-vacuity of `VecLinearScoreAssumptions`** in every dimension `d`: the score
`ψ(w; θ) = −θ + (w, …, w)` (`ψᵃ = −I`, `ψᵇ(w) = (w, …, w)`) under the two-point law
`(δ₁ + δ₋₁)/2`, with `θ₀ = 0`, `c₀ = c₁ = 1`, `q = 3`, the trivial nuisance, `T = univ` and
`δ = 0`. For `d ≥ 2` the matrix `E ψψ′` is singular, so Assumption 3.2(d) (not part of
`VecLinearScoreAssumptions`) fails in this example. -/
theorem vecLinearScoreAssumptions_signLaw (d : ℕ) :
    VecLinearScoreAssumptions (fun _ => signLaw)
      (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w _ => w) (fun _ => 0)
      (fun _ => ()) (fun _ => Set.univ) 1 1 3 (fun _ => 0) where
  c₀_pos := one_pos
  two_le_q := by norm_num
  tendsto_δ := tendsto_const_nhds
  measurable_ψa i l := measurable_const
  measurable_ψb i := measurable_snd
  integral_score n i := by simp [vecScore, integral_signLaw]
  jacobian_lower n v := by
    have : vecJacobian (fun _ => signLaw) (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ => ()) n = -1 := by
      funext i l; simp [vecJacobian]
    rw [this, neg_mulVec, one_mulVec, norm_neg, one_mul]
  bias n i z _ := by simp [vecScore, integral_signLaw]
  measurableSet_T n := MeasurableSet.univ
  mem_T n := Set.mem_univ _
  integrable_score n i z _ := integrable_signLaw _
  moment_score n i z _ := by simp [vecScore, integral_signLaw]
  integrable_ψa n i l z _ := integrable_signLaw _
  moment_ψa n i l z _ := by
    by_cases h : i = l <;> simp [Matrix.neg_apply, h]
  rate_jacobian n i l z _ := by simp
  rate_score n i z _ := by simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- In the example, the replicated fold-averaged sample mean solves the vector DML2 equation
exactly. -/
theorem isDML2EstimateVec_signLaw_mean {d : ℕ} {Y : ℕ × ℕ × ℕ → Ω → ℝ} {K : ℕ} (hK : 0 < K)
    (n : ℕ) (ω : Ω) :
    IsDML2EstimateVec (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w _ => w)
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) 0
      (fun _ => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω) := by
  refine isDML2EstimateVec_of_eq_zero (funext fun r => ?_)
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  set θ := (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω with hθdef
  have hs : ∀ (k : Fin K) (i : Fin n),
      vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w _ => w)
        (fun _ => θ) () (Y (n, k, i) ω) r = -θ + Y (n, k, i) ω := fun k i => by
    simp [vecScore, neg_mulVec, one_mulVec]
  show (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n,
    vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ w _ => w)
      (fun _ => θ) () (Y (n, k, i) ω) r = 0
  simp only [hs]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hk : ∀ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, (-θ + Y (n, k, i) ω) =
        -θ + (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω := fun k => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add]
      field_simp
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← hθdef]
    field_simp
    ring

/-- **Non-vacuity of the vector Theorem 3.1** (`tendstoInMeasure_sqrt_mul_dml2Vec_sub`): all
its hypotheses hold for an i.i.d. array with the two-point law, the replicated score of
`vecLinearScoreAssumptions_signLaw` and the replicated sample mean. In this example the
remainder vanishes identically (the score is exactly linear in the data and the nuisance is
trivial); no example with a nonzero remainder is given. For `d ≥ 2` the replicated score has
a singular `E ψψ′`, so Assumption 3.2(d) (not part of `VecLinearScoreAssumptions`) fails. -/
theorem tendstoInMeasure_sqrt_mul_dml2Vec_sub_signLaw {d : ℕ} {Y : ℕ × ℕ × ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLaw)
    {K : ℕ} (hK : 0 < K) (r : Fin d) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt (K * n) *
      ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω - 0) +
      ((vecJacobian (fun _ => signLaw) (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ => ()) n)⁻¹ *ᵥ fun l => (Real.sqrt (K * n))⁻¹ *
          ∑ j : Fin K × Fin n, vecScore (fun (_ : Unit) _ => (-1 : Matrix (Fin d) (Fin d) ℝ))
            (fun _ w _ => w) 0 () (Y (n, j.1, j.2) ω) l) r) atTop 0 :=
  tendstoInMeasure_sqrt_mul_dml2Vec_sub hK (crossFitSample_of_iid hY hind hlaw K)
    (vecLinearScoreAssumptions_signLaw d) (fun k => by simp)
    (θh := fun n ω _ => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω)
    (ε := fun _ => 0) (by simp) (fun n ω h => (isDML2EstimateVec_signLaw_mean hK n ω).norm_le h) r

end Example

end EmpiricalProcess.DoubleML
