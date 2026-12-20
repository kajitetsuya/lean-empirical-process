/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ReproducingKernelSeries
import EmpiricalProcess.Statistics.SupportVectorMachineMargin
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Symmetrization.Contraction
import EmpiricalProcess.Literature.BednorzLatalaEstimates
import EmpiricalProcess.Outer.Basic

/-!
# Series kernels (Example 3.4.37): the modulus (3.4.31) and the rate inequalities

van der Vaart and Wellner (2023), §3.4.12, Example 3.4.37 (pp. 472–473). A support vector
machine with the hinge loss `m_θ(x, y) = (1 − yθ(x))⁺` and the series kernel
`K(x, x') = ∑ⱼ μⱼ ψⱼ(x) ψⱼ(x')` (`μⱼ > 0`, `∑ⱼ μⱼ ψⱼ(x)² < ∞`) works with classifiers
`θ = ∑ⱼ θⱼ ψⱼ` and RKHS norm `‖θ‖²_ℍ = ∑ⱼ θⱼ²/μⱼ` (valid when the expansion is unique; see
`ReproducingKernelSeries.lean`). The example bounds the modulus (3.4.31) in four steps:
symmetrization, the contraction `𝔾ₙ°(m_θ − m_{θₙ}) ↦ 𝔾ₙ°(θ − θₙ)` at the cost of a factor `2`,
the Cauchy–Schwarz split at a level `N`,
`|∑ⱼ θⱼ 𝔾ₙ°ψⱼ| ≤ (∑_{j≤N} θⱼ²)^{1/2} (∑_{j≤N} |𝔾ₙ°ψⱼ|²)^{1/2} +
(∑_{j>N} θⱼ²/μⱼ)^{1/2} (∑_{j>N} μⱼ |𝔾ₙ°ψⱼ|²)^{1/2}`, and `E|𝔾ₙ°ψⱼ|² = Pψⱼ²`. It then reads off
the modulus `φₙ(δ)` and the system of inequalities for the rate `δₙ`. Here
`𝔾ₙ° f = n^{−1/2} ∑ᵢ εᵢ f(Xᵢ)` with Rademacher signs `εᵢ`.

## Main results

* `abs_tsum_mul_le_split`: the Cauchy–Schwarz split (two applications of the inequality).
* `sum_iSup_enorm_contraction_le`: the contraction inequality for Rademacher sums,
  `∑_e sup_j |∑ᵢ eᵢ φᵢ(tⱼᵢ)| ≤ 2 ∑_e sup_j |∑ᵢ eᵢ tⱼᵢ|` for contractions `φᵢ` with `φᵢ(0) = 0`
  and an arbitrary family of vectors `tⱼ ∈ ℝⁿ`, derived from Talagrand's comparison theorem for
  Bernoulli processes (Theorem 2.2 of Bednorz and Latała (2014), formalized in this library).
* `lintegral_iSup_symmEmpProc_hinge_le`: **the contraction step**:
  `E_ε sup_{θ ∈ S} |𝔾ₙ°(m_θ − m_{θₙ})| ≤ 2 E_ε sup_{θ ∈ S} |𝔾ₙ°(θ − θₙ)|`, for any set `S`.
* `lintegral_iSup_symmEmpProc_seriesFun_le`: **the series bound** for fixed design points:
  `E_ε sup_{θ ∈ Θ} |𝔾ₙ°θ| ≤ A (∑_{j<N} ℙₙψⱼ²)^{1/2} + B (∑_{j≥N} μⱼ ℙₙψⱼ²)^{1/2}` when the
  coefficients satisfy `∑_{j<N} θⱼ² ≤ A²` and `∑_{j≥N} θⱼ²/μⱼ ≤ B²`.
* `lintegral_iSup_symmEmpProc_hinge_series_le`: the two combined, for `m_θ − m_{θₙ}`.
* `outerLIntegral_iSup_hinge_series_le`: **the modulus bound of Example 3.4.37**, averaged
  over the data with the outer integral `E*_X` of the book and of `svm_rate`:
  `E*_X E_ε sup_θ |𝔾ₙ°(m_θ − m_{θₙ})| ≤
  2 (A (∑_{j<N} Pψⱼ²)^{1/2} + B (∑_{j≥N} μⱼ Pψⱼ²)^{1/2})`, when each input `Xᵢ` has law `P`.
* `seriesModulus_mul_le`, `seriesModulus_le_of_rate`: the modulus
  `φₙ(δ) = √N (δ + δ^{3/2}/√λ + δ^{ϰ/(ϰ+1)} + ‖Π_N(θₙ − θ₀)‖_{P,2}) + (δ/λ + ‖θₙ‖_ℍ)
  (∑_{j>N} μⱼ)^{1/2}` satisfies `φₙ(tδ) ≤ t^{3/2} φₙ(δ)` for `t ≥ 1`, and the (corrected) rate
  inequalities give `φₙ(δₙ) ≤ 4 √n δₙ²`: the hypotheses `hφ` (with `α = 3/2`) and `hrate` of
  `svm_rate`.
* `outerLIntegral_iSup_hinge_series_nonvacuous`: the averaged bound for the indicator basis
  on `ℕ`, the unit ball of `ℓ²` (an infinite-dimensional set) and i.i.d. data.

## Generality and deviations

* The fixed-design results hold for arbitrary points; the averaged result assumes only that
  every input `Xᵢ` has law `P` (no independence is used: the signs are integrated first, and
  `E ℙₙψⱼ² = Pψⱼ²` needs only the marginals). The expectation over the signs is a finite average
  and the expectation over the data is the outer integral `outerLIntegral` (the book's `E*`,
  as in the hypothesis `hmod` of `svm_rate`), so no measurability of the supremum is needed; it
  is bounded through a measurable majorant.
* The book bounds `E* sup |𝔾ₙ°(θ − θₙ)|²` and takes a root; here the first moment is bounded
  directly through Jensen's inequality for the square root, with the same constants.
* The coefficient bounds `A`, `B` are hypotheses. In the book `A²` is bounded through the
  assumed equivalence of `‖∑ θⱼψⱼ‖_{P,2}` and `‖(θⱼ)‖₂`, by a multiple of
  `‖Π_N(θ − θₙ)‖²_{P,2} ≲ (‖θ − θ₀‖_{P,2} + ‖Π_N(θₙ − θ₀)‖_{P,2})²`, and `B ≤ ‖θ − θₙ‖_ℍ ≤
  δ/λ + ‖θₙ‖_ℍ`.
* **Citation error** (p. 473): the book attributes the contraction step to the contraction
  principle, Proposition A.1.11 (p. 600). That proposition concerns multipliers
  `0 ≤ γᵢ ≤ 1` that do not depend on the index of the process, whereas
  `(m_θ − m_{θₙ})(Xᵢ, Yᵢ) = γ_{θ,i} (θ − θₙ)(Xᵢ)` has multipliers in `[−1, 1]` depending on
  `θ`. The step is true, with the stated factor `2`, by the contraction inequality for Lipschitz
  maps proved here.
* **Misprint** (p. 473, the system of rate inequalities): the second inequality reads
  `‖Π_{Nₙ}(θ − θ₀)‖_{P,2} ≤ √n δₙ²`; since the modulus contains `√N ‖Π_N(θₙ − θ₀)‖_{P,2}`, the
  inequality needed is `√Nₙ ‖Π_{Nₙ}(θₙ − θ₀)‖_{P,2} ≤ √n δₙ²` (`θ` is printed for `θₙ`, and
  the factor `√Nₙ` is missing). Without the factor the system does not bound `φₙ(δₙ)` by a
  multiple of `√n δₙ²` when `Nₙ → ∞`. The book's later choice `θₙ = Π_{Nₙ} θ₀` makes this term
  vanish.
* The localization displayed on p. 472 has `δ^{ϰ/(2ϰ+1)}`, while Lemma 3.4.29, (3.4.31) and the
  modulus `φₙ` use `δ^{ϰ/(ϰ+1)}` (`sqrt_marginRadius_le` in
  `SupportVectorMachineEntropy.lean`); for `δ ≤ 1` the displayed set is the larger one, so the
  display is a weaker (still valid) localization.

## Not formalized

* The symmetrization step `E* ‖𝔾ₙ‖ ≤ 2 E* ‖𝔾ₙ°‖` (proved elsewhere in the library) is not
  repeated; the results bound the symmetrized process.
* The passage from the localization `‖m_θ − m_θ₀‖_{P,2} ≤ …` to the coefficient bounds `A`, `B`
  (norm equivalence, `η` bounded away from `0` and `1`, Lemma 3.4.29 (ii)), the bias terms, and
  a complete application of `svm_rate` with a random estimator.
-/

namespace EmpiricalProcess.SupportVectorMachines

open MeasureTheory Finset
open scoped ENNReal

/-! ### Two applications of the Cauchy–Schwarz inequality -/

/-- `2|ta| ≤ t²/m + m a²` for `m > 0`. -/
theorem two_mul_abs_mul_le_div_add {m t a : ℝ} (hm : 0 < m) :
    2 * |t * a| ≤ t ^ 2 / m + m * a ^ 2 := by
  have h : t ^ 2 / m + m * a ^ 2 - 2 * |t * a| = (|t| - m * |a|) ^ 2 / m := by
    rw [abs_mul]
    field_simp
    linear_combination -(sq_abs t) - m ^ 2 * sq_abs a
  have : 0 ≤ (|t| - m * |a|) ^ 2 / m := by positivity
  linarith

/-- `∑ θⱼ aⱼ` converges absolutely when `∑ θⱼ²/μⱼ < ∞` and `∑ μⱼ aⱼ² < ∞`. -/
theorem summable_mul_of_summable_sq_div {μ θ a : ℕ → ℝ} (hμ : ∀ j, 0 < μ j)
    (hθ : Summable fun j => θ j ^ 2 / μ j) (ha : Summable fun j => μ j * a j ^ 2) :
    Summable fun j => θ j * a j := by
  refine Summable.of_norm_bounded ((hθ.add ha).div_const 2) fun j => ?_
  rw [Real.norm_eq_abs, le_div_iff₀ two_pos]
  have := two_mul_abs_mul_le_div_add (t := θ j) (a := a j) (hμ j)
  simpa [mul_comm] using this

/-- The weighted Cauchy–Schwarz inequality for series:
`|∑ θⱼ aⱼ| ≤ (∑ θⱼ²/μⱼ)^{1/2} (∑ μⱼ aⱼ²)^{1/2}`. -/
theorem abs_tsum_mul_le_sqrt_mul_sqrt {μ θ a : ℕ → ℝ} (hμ : ∀ j, 0 < μ j)
    (hθ : Summable fun j => θ j ^ 2 / μ j) (ha : Summable fun j => μ j * a j ^ 2) :
    |∑' j, θ j * a j| ≤ √(∑' j, θ j ^ 2 / μ j) * √(∑' j, μ j * a j ^ 2) := by
  have hs := summable_mul_of_summable_sq_div hμ hθ ha
  have hn : Summable fun j => ‖θ j * a j‖ := hs.norm
  have habs : |∑' j, θ j * a j| ≤ ∑' j, |θ j * a j| :=
    calc |∑' j, θ j * a j| = ‖∑' j, θ j * a j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, ‖θ j * a j‖ := norm_tsum_le_tsum_norm hn
      _ = ∑' j, |θ j * a j| := by simp only [Real.norm_eq_abs]
  refine habs.trans ?_
  refine tsum_le_of_sum_le' (by positivity) fun s => ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun j => |θ j| / √(μ j)) (fun j => √(μ j) * |a j|)
  have e1 : ∀ j, |θ j| / √(μ j) * (√(μ j) * |a j|) = |θ j * a j| := fun j => by
    rw [abs_mul]; field_simp [(Real.sqrt_pos.2 (hμ j)).ne']
  have e2 : ∀ j, (|θ j| / √(μ j)) ^ 2 = θ j ^ 2 / μ j := fun j => by
    rw [div_pow, sq_abs, Real.sq_sqrt (hμ j).le]
  have e3 : ∀ j, (√(μ j) * |a j|) ^ 2 = μ j * a j ^ 2 := fun j => by
    rw [mul_pow, sq_abs, Real.sq_sqrt (hμ j).le]
  simp only [e1, e2, e3] at hcs
  refine hcs.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (by positivity)
    (by positivity))
  · exact hθ.sum_le_tsum s fun j _ => by have := hμ j; positivity
  · exact ha.sum_le_tsum s fun j _ => by have := hμ j; positivity

/-- **The Cauchy–Schwarz split of Example 3.4.37** (p. 473): for every level `N`,
`|∑ⱼ θⱼ aⱼ| ≤ (∑_{j<N} θⱼ²)^{1/2} (∑_{j<N} aⱼ²)^{1/2} +
(∑_{j≥N} θⱼ²/μⱼ)^{1/2} (∑_{j≥N} μⱼ aⱼ²)^{1/2}`. -/
theorem abs_tsum_mul_le_split {μ θ a : ℕ → ℝ} (hμ : ∀ j, 0 < μ j)
    (hθ : Summable fun j => θ j ^ 2 / μ j) (ha : Summable fun j => μ j * a j ^ 2) (N : ℕ) :
    |∑' j, θ j * a j| ≤
      √(∑ j ∈ range N, θ j ^ 2) * √(∑ j ∈ range N, a j ^ 2) +
        √(∑' j, θ (j + N) ^ 2 / μ (j + N)) * √(∑' j, μ (j + N) * a (j + N) ^ 2) := by
  have hs := summable_mul_of_summable_sq_div hμ hθ ha
  rw [← hs.sum_add_tsum_nat_add N]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have := Real.sum_mul_le_sqrt_mul_sqrt (range N) (fun j => |θ j|) (fun j => |a j|)
    simpa only [abs_mul, sq_abs] using this
  · exact abs_tsum_mul_le_sqrt_mul_sqrt (fun j => hμ (j + N))
      ((summable_nat_add_iff N).2 hθ) ((summable_nat_add_iff N).2 ha)


/-! ### Rademacher averages -/

variable {𝒳 : Type*}

/-- `∫ √g ≤ √(∫ g)` against the Rademacher law (Jensen's inequality for the square root). -/
theorem integral_sqrt_le_sqrt_integral {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ e, 0 ≤ g e) :
    ∫ e, √(g e) ∂(rademacherMeasure n) ≤ √(∫ e, g e ∂(rademacherMeasure n)) := by
  set c := ∫ e, √(g e) ∂(rademacherMeasure n)
  have hc : 0 ≤ c := integral_nonneg fun e => Real.sqrt_nonneg _
  have h0 : 0 ≤ ∫ e, (√(g e) - c) ^ 2 ∂(rademacherMeasure n) :=
    integral_nonneg fun e => sq_nonneg _
  have hexp : ∀ e, (√(g e) - c) ^ 2 = g e - 2 * c * √(g e) + c ^ 2 := fun e => by
    rw [sub_sq, Real.sq_sqrt (hg e)]; ring
  simp_rw [hexp] at h0
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    probReal_univ, one_smul] at h0
  rw [← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Integrals against the Rademacher law commute with convergent series. -/
theorem hasSum_integral_rademacher {n : ℕ} {g : ℕ → (Fin n → Bool) → ℝ}
    {G : (Fin n → Bool) → ℝ} (h : ∀ e, HasSum (fun j => g j e) (G e)) :
    HasSum (fun j => ∫ e, g j e ∂(rademacherMeasure n)) (∫ e, G e ∂(rademacherMeasure n)) := by
  have hint : ∀ f : (Fin n → Bool) → ℝ, ∫ e, f e ∂(rademacherMeasure n) =
      ∑ e, (rademacherMeasure n).real {e} • f e := fun f => integral_fintype Integrable.of_finite
  simp_rw [hint]
  exact hasSum_sum fun e _ => (h e).const_smul _

/-- The symmetrized empirical process `𝔾ₙ° f = n^{−1/2} ∑ᵢ εᵢ f(xᵢ)` at the design points `x` and
the signs `e`. -/
noncomputable def symmEmpProc {n : ℕ} (x : Fin n → 𝒳) (e : Fin n → Bool) (f : 𝒳 → ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i, boolSign (e i) * f (x i)

/-- The empirical second moment `ℙₙ f² = n⁻¹ ∑ᵢ f(xᵢ)²`. -/
noncomputable def empMeanSq {n : ℕ} (x : Fin n → 𝒳) (f : 𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f (x i) ^ 2

/-- `ℙₙ f² ≥ 0`. -/
theorem empMeanSq_nonneg {n : ℕ} (x : Fin n → 𝒳) (f : 𝒳 → ℝ) : 0 ≤ empMeanSq x f := by
  unfold empMeanSq; positivity

/-- `E_ε (𝔾ₙ° f)² = ℙₙ f²`. -/
theorem integral_symmEmpProc_sq {n : ℕ} (x : Fin n → 𝒳) (f : 𝒳 → ℝ) :
    ∫ e, symmEmpProc x e f ^ 2 ∂(rademacherMeasure n) = empMeanSq x f := by
  have h := integral_sum_boolSign_sq (WithLp.toLp 2 fun i => (√(n : ℝ))⁻¹ * f (x i))
  have hl : ∀ e : Fin n → Bool, (∑ i, boolSign (e i) *
      (WithLp.toLp 2 fun i => (√(n : ℝ))⁻¹ * f (x i) : EuclideanSpace ℝ (Fin n)) i) =
      symmEmpProc x e f := fun e => by
    simp only [symmEmpProc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hl] at h
  rw [h, EuclideanSpace.real_norm_sq_eq, empMeanSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- `(𝔾ₙ° f)² ≤ ∑ᵢ f(xᵢ)²`. -/
theorem symmEmpProc_sq_le {n : ℕ} (x : Fin n → 𝒳) (e : Fin n → Bool) (f : 𝒳 → ℝ) :
    symmEmpProc x e f ^ 2 ≤ ∑ i, f (x i) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [symmEmpProc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
    (fun i => boolSign (e i) * f (x i))
  have hsq : ∀ i, (boolSign (e i) * f (x i)) ^ 2 = f (x i) ^ 2 := fun i => by
    have h1 : boolSign (e i) ^ 2 = 1 := by cases e i <;> simp [boolSign]
    rw [mul_pow, h1, one_mul]
  simp only [hsq, one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [symmEmpProc, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [inv_mul_le_iff₀ hn']
  exact hcs

/-- The weighted second moments of the symmetrized process are summable. -/
theorem summable_mul_symmEmpProc_sq {n : ℕ} (x : Fin n → 𝒳) (e : Fin n → Bool) {μ : ℕ → ℝ}
    {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2) :
    Summable fun j => μ j * symmEmpProc x e (ψ j) ^ 2 := by
  refine Summable.of_nonneg_of_le (f := fun j => ∑ i, μ j * ψ j (x i) ^ 2)
    (fun j => mul_nonneg (hμ j) (sq_nonneg _))
    (fun j => ?_) (summable_sum (s := Finset.univ) fun i _ => hs (x i))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (symmEmpProc_sq_le x e (ψ j)) (hμ j)

/-- The series `x ↦ ∑ⱼ θⱼ ψⱼ(x)`. -/
noncomputable def seriesFun (ψ : ℕ → 𝒳 → ℝ) (θ : ℕ → ℝ) (x : 𝒳) : ℝ := ∑' j, θ j * ψ j x

/-- `𝔾ₙ°(∑ⱼ θⱼ ψⱼ) = ∑ⱼ θⱼ 𝔾ₙ° ψⱼ`. -/
theorem symmEmpProc_seriesFun {n : ℕ} (x : Fin n → 𝒳) (e : Fin n → Bool) {μ : ℕ → ℝ}
    {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 < μ j) (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2)
    {θ : ℕ → ℝ} (hθ : Summable fun j => θ j ^ 2 / μ j) :
    symmEmpProc x e (seriesFun ψ θ) = ∑' j, θ j * symmEmpProc x e (ψ j) := by
  have hsi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Summable fun j => boolSign (e i) * (θ j * ψ j (x i)) := fun i _ =>
    (summable_mul_of_summable_sq_div hμ hθ (hs (x i))).mul_left _
  simp only [symmEmpProc, seriesFun]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsi, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring


/-- **The modulus bound of Example 3.4.37** (p. 473), for a fixed design `x₁, …, xₙ`. Let
`μⱼ > 0` with `∑ⱼ μⱼ ψⱼ(x)² < ∞` for every `x`, and let `Θ` be a set of coefficient sequences with
`∑ θⱼ²/μⱼ < ∞`, `∑_{j<N} θⱼ² ≤ A²` and `∑_{j≥N} θⱼ²/μⱼ ≤ B²`. Then
`E_ε sup_{θ ∈ Θ} |𝔾ₙ°(∑ⱼ θⱼ ψⱼ)| ≤ A (∑_{j<N} ℙₙψⱼ²)^{1/2} + B (∑_{j≥N} μⱼ ℙₙψⱼ²)^{1/2}`. -/
theorem lintegral_iSup_symmEmpProc_seriesFun_le {n : ℕ} (x : Fin n → 𝒳) {μ : ℕ → ℝ}
    {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 < μ j) (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2)
    (Θ : Set (ℕ → ℝ)) (N : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΘ : ∀ θ ∈ Θ, Summable (fun j => θ j ^ 2 / μ j) ∧ ∑ j ∈ range N, θ j ^ 2 ≤ A ^ 2 ∧
      ∑' j, θ (j + N) ^ 2 / μ (j + N) ≤ B ^ 2) :
    ∫⁻ e, ⨆ θ ∈ Θ, ‖symmEmpProc x e (seriesFun ψ θ)‖ₑ ∂(rademacherMeasure n) ≤
      ENNReal.ofReal (A * √(∑ j ∈ range N, empMeanSq x (ψ j)) +
        B * √(∑' j, μ (j + N) * empMeanSq x (ψ (j + N)))) := by
  set a : ℕ → (Fin n → Bool) → ℝ := fun j e => symmEmpProc x e (ψ j) with ha_def
  set S : (Fin n → Bool) → ℝ := fun e => ∑ j ∈ range N, a j e ^ 2
  set T : (Fin n → Bool) → ℝ := fun e => ∑' j, μ (j + N) * a (j + N) e ^ 2
  have hsum : ∀ e, Summable fun j => μ j * a j e ^ 2 := fun e =>
    summable_mul_symmEmpProc_sq x e (fun j => (hμ j).le) hs
  have hS0 : ∀ e, 0 ≤ S e := fun e => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hT0 : ∀ e, 0 ≤ T e := fun e => tsum_nonneg fun j => mul_nonneg (hμ _).le (sq_nonneg _)
  -- the pointwise bound
  have hpt : ∀ e, ⨆ θ ∈ Θ, ‖symmEmpProc x e (seriesFun ψ θ)‖ₑ ≤
      ENNReal.ofReal (A * √(S e) + B * √(T e)) := fun e => by
    refine iSup₂_le fun θ hθ => ?_
    obtain ⟨hθs, hθA, hθB⟩ := hΘ θ hθ
    rw [symmEmpProc_seriesFun x e hμ hs hθs, ← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_tsum_mul_le_split hμ hθs (hsum e) N).trans ?_)
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    · exact (Real.sqrt_le_sqrt hθA).trans_eq (Real.sqrt_sq hA)
    · exact (Real.sqrt_le_sqrt hθB).trans_eq (Real.sqrt_sq hB)
  refine (lintegral_mono hpt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Filter.Eventually.of_forall fun e => by
      have := hS0 e; have := hT0 e; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul]
  have hIS : ∫ e, S e ∂(rademacherMeasure n) = ∑ j ∈ range N, empMeanSq x (ψ j) := by
    rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
    exact Finset.sum_congr rfl fun j _ => integral_symmEmpProc_sq x (ψ j)
  have hIT : ∫ e, T e ∂(rademacherMeasure n) = ∑' j, μ (j + N) * empMeanSq x (ψ (j + N)) := by
    have h := hasSum_integral_rademacher (g := fun j e => μ (j + N) * a (j + N) e ^ 2)
      (G := T) fun e => ((summable_nat_add_iff N).2 (hsum e)).hasSum
    refine (h.tsum_eq.symm.trans (tsum_congr fun j => ?_))
    rw [integral_const_mul]
    exact congrArg _ (integral_symmEmpProc_sq x (ψ (j + N)))
  rw [← hIS, ← hIT]
  exact add_le_add (mul_le_mul_of_nonneg_left (integral_sqrt_le_sqrt_integral hS0) hA)
    (mul_le_mul_of_nonneg_left (integral_sqrt_le_sqrt_integral hT0) hB)


/-! ### The contraction step -/

/-- The finite core of the contraction inequality: for a finite set `F` of indices,
`∑_e max_{j ∈ F} |∑ᵢ eᵢ φᵢ(tⱼᵢ)| ≤ 2 ∑_e sup_j |∑ᵢ eᵢ tⱼᵢ|`. -/
theorem sum_biSup_enorm_contraction_le {n : ℕ} {ι : Type*} (t : ι → Fin n → ℝ)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i u v, |φ i u - φ i v| ≤ |u - v|) (hφ0 : ∀ i, φ i 0 = 0)
    (F : Finset ι) :
    ∑ e : Fin n → Bool, ⨆ j ∈ F, ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ ≤
      2 * ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ := by
  classical
  set G : Finset (Option ι) := insert none (F.map Function.Embedding.some) with hG
  have hGne : G.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
  set x : Option ι → Fin n → ℝ := fun o => o.elim 0 t with hx
  set X : (Fin n → Bool) → Option ι → ℝ := fun e o => 0 + ∑ i, x o i * boolSign (e i)
  set Y : (Fin n → Bool) → Option ι → ℝ := fun e o => 0 + ∑ i, φ i (x o i) * boolSign (e i)
  set Y' : (Fin n → Bool) → Option ι → ℝ :=
    fun e o => 0 + ∑ i, (-φ i (x o i)) * boolSign (e i)
  have hnone : none ∈ G := Finset.mem_insert_self _ _
  have hsome : ∀ j ∈ F, some j ∈ G := fun j hj =>
    Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hj)
  have hY0 : ∀ e, 0 ≤ G.sup' hGne (Y e) := fun e =>
    le_trans (by simp [Y, x, hφ0]) (Finset.le_sup' (Y e) hnone)
  have hY'0 : ∀ e, 0 ≤ G.sup' hGne (Y' e) := fun e =>
    le_trans (by simp [Y', x, hφ0]) (Finset.le_sup' (Y' e) hnone)
  have hX0 : ∀ e, 0 ≤ G.sup' hGne (X e) := fun e =>
    le_trans (by simp [X, x]) (Finset.le_sup' (X e) hnone)
  -- pointwise bound by the two one-sided maxima
  have hpt : ∀ e, ⨆ j ∈ F, ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ ≤
      ENNReal.ofReal (G.sup' hGne (Y e) + G.sup' hGne (Y' e)) := fun e => by
    refine iSup₂_le fun j hj => ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Y e (some j) = ∑ i, boolSign (e i) * φ i (t j i) := by
      simp only [Y, x, Option.elim, zero_add]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : Y' e (some j) = -∑ i, boolSign (e i) * φ i (t j i) := by
      simp only [Y', x, Option.elim, zero_add, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hl1 := Finset.le_sup' (Y e) (hsome j hj)
    have hl2 := Finset.le_sup' (Y' e) (hsome j hj)
    rw [h1] at hl1; rw [h2] at hl2
    rcases abs_cases (∑ i, boolSign (e i) * φ i (t j i)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      linarith [hY0 e, hY'0 e]
  -- the two comparisons
  have hc1 := EmpiricalProcess.BednorzLatala.sum_sup'_le_of_abs_sub_le hGne (fun _ => 0) x
    (fun o i => φ i (x o i)) fun i s _ u _ => hφ i _ _
  have hc2 := EmpiricalProcess.BednorzLatala.sum_sup'_le_of_abs_sub_le hGne (fun _ => 0) x
    (fun o i => -φ i (x o i)) fun i s _ u _ => by rw [neg_sub_neg, abs_sub_comm]; exact hφ i _ _
  -- the maximum of the linear process is at most the supremum of its absolute value
  have hXle : ∀ e, ENNReal.ofReal (G.sup' hGne (X e)) ≤
      ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ := fun e => by
    obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' hGne (X e)
    rw [ho]
    cases o with
    | none => simp [X, x]
    | some j =>
      refine le_trans ?_ (le_iSup _ j)
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_abs_self _))
      simp only [X, x, Option.elim, zero_add]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc ∑ e : Fin n → Bool, ⨆ j ∈ F, ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ
      ≤ ∑ e : Fin n → Bool, ENNReal.ofReal (G.sup' hGne (Y e) + G.sup' hGne (Y' e)) :=
        Finset.sum_le_sum fun e _ => hpt e
    _ = ENNReal.ofReal (∑ e : Fin n → Bool, G.sup' hGne (Y e) +
          ∑ e : Fin n → Bool, G.sup' hGne (Y' e)) := by
        rw [← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun e _ =>
          add_nonneg (hY0 e) (hY'0 e)]
    _ ≤ ENNReal.ofReal (2 * ∑ e : Fin n → Bool, G.sup' hGne (X e)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 * ∑ e : Fin n → Bool, ENNReal.ofReal (G.sup' hGne (X e)) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_sum_of_nonneg fun e _ => hX0 e]
        simp
    _ ≤ 2 * ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ := by
        gcongr with e
        exact hXle e

/-- **The contraction inequality for Rademacher sums** (Ledoux and Talagrand (1991),
Theorem 4.12, for `F(t) = t`): for contractions `φᵢ` with `φᵢ(0) = 0` and any family of
vectors `tⱼ ∈ ℝⁿ`,
`∑_e sup_j |∑ᵢ eᵢ φᵢ(tⱼᵢ)| ≤ 2 ∑_e sup_j |∑ᵢ eᵢ tⱼᵢ|`. -/
theorem sum_iSup_enorm_contraction_le {n : ℕ} {ι : Type*} (t : ι → Fin n → ℝ)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i u v, |φ i u - φ i v| ≤ |u - v|) (hφ0 : ∀ i, φ i 0 = 0) :
    ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ ≤
      2 * ∑ e : Fin n → Bool, ⨆ j, ‖∑ i, boolSign (e i) * t j i‖ₑ := by
  classical
  have hdir : ∀ (F G : Finset ι), ∃ K : Finset ι, ∀ e : Fin n → Bool,
      (⨆ j ∈ F, ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ) ≤
          ⨆ j ∈ K, ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ ∧
        (⨆ j ∈ G, ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ) ≤
          ⨆ j ∈ K, ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ := fun F G =>
    ⟨F ∪ G, fun e => ⟨biSup_mono fun j hj => Finset.mem_union_left _ hj,
      biSup_mono fun j hj => Finset.mem_union_right _ hj⟩⟩
  rw [Finset.sum_congr rfl fun e _ => iSup_eq_iSup_finset
    (fun j => ‖∑ i, boolSign (e i) * φ i (t j i)‖ₑ), ENNReal.finsetSum_iSup hdir]
  exact iSup_le fun F => sum_biSup_enorm_contraction_le t φ hφ hφ0 F


/-- A constant factor pulled out of the supremum of the symmetrized process. -/
theorem iSup_enorm_symmEmpProc_eq {n : ℕ} {𝒴 : Type*} (z : Fin n → 𝒴) (e : Fin n → Bool)
    {ι : Type*} (S : Set ι) (f : ι → 𝒴 → ℝ) :
    ⨆ θ ∈ S, ‖symmEmpProc z e (f θ)‖ₑ =
      ‖(√(n : ℝ))⁻¹‖ₑ * ⨆ θ ∈ S, ‖∑ i, boolSign (e i) * f θ (z i)‖ₑ := by
  simp only [ENNReal.mul_iSup, symmEmpProc, eNorm_mul]

/-- **The contraction step of Example 3.4.37** (p. 473): for the hinge loss
`m_θ(x, y) = (1 − yθ(x))⁺`, any set `S` of classifiers and any `θₙ`,
`E_ε sup_{θ ∈ S} |𝔾ₙ°(m_θ − m_{θₙ})| ≤ 2 E_ε sup_{θ ∈ S} |𝔾ₙ°(θ − θₙ)|`, for fixed data
`z₁, …, zₙ`. The book attributes this to the contraction principle, Proposition A.1.11, whose
multipliers lie in `[0, 1]` and do not depend on the index; the multipliers
`(m_θ − m_{θₙ})/(θ − θₙ)` lie in `[−1, 1]` and depend on `θ`, so the step needs the
Ledoux–Talagrand contraction inequality for Lipschitz maps (`sum_iSup_enorm_contraction_le`). -/
theorem lintegral_iSup_symmEmpProc_hinge_le {n : ℕ} (z : Fin n → 𝒳 × Bool) (S : Set (𝒳 → ℝ))
    (θ1 : 𝒳 → ℝ) :
    ∫⁻ e, ⨆ θ ∈ S, ‖symmEmpProc z e (fun w => hingeLoss θ w - hingeLoss θ1 w)‖ₑ
        ∂(rademacherMeasure n) ≤
      2 * ∫⁻ e, ⨆ θ ∈ S, ‖symmEmpProc (fun i => (z i).1) e (fun u => θ u - θ1 u)‖ₑ
        ∂(rademacherMeasure n) := by
  simp_rw [iSup_enorm_symmEmpProc_eq z _ S (fun θ w => hingeLoss θ w - hingeLoss θ1 w),
    iSup_enorm_symmEmpProc_eq (fun i => (z i).1) _ S (fun θ u => θ u - θ1 u)]
  rw [lintegral_rademacherMeasure_eq_sum, lintegral_rademacherMeasure_eq_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm 2, mul_left_comm 2]
  gcongr
  set φ : Fin n → ℝ → ℝ := fun i u =>
    hingeLoss (fun _ => θ1 (z i).1 + u) (z i) - hingeLoss (fun _ => θ1 (z i).1) (z i)
  have hφ : ∀ i u v, |φ i u - φ i v| ≤ |u - v| := fun i u v => by
    have h := abs_hingeLoss_sub_le (fun _ : 𝒳 => θ1 (z i).1 + u) (fun _ => θ1 (z i).1 + v)
      (z i).1 (z i).2
    simp only [φ, sub_sub_sub_cancel_right]
    simpa using h
  have hφ0 : ∀ i, φ i 0 = 0 := fun i => by simp [φ]
  have hc := sum_iSup_enorm_contraction_le
    (fun θ : S => fun i => (θ : 𝒳 → ℝ) (z i).1 - θ1 (z i).1) φ hφ hφ0
  have hφt : ∀ (θ : 𝒳 → ℝ) (i : Fin n), φ i (θ (z i).1 - θ1 (z i).1) =
      hingeLoss θ (z i) - hingeLoss θ1 (z i) := fun θ i => by
    simp only [φ, hingeLoss, add_sub_cancel]
  simp_rw [hφt] at hc
  simp_rw [iSup_subtype']
  exact hc


/-! ### The modulus (3.4.31) for a series kernel -/

/-- `∑ (cⱼ − dⱼ)²/μⱼ < ∞` when `∑ cⱼ²/μⱼ < ∞` and `∑ dⱼ²/μⱼ < ∞`. -/
theorem summable_sub_sq_div {μ c d : ℕ → ℝ} (hμ : ∀ j, 0 < μ j)
    (hc : Summable fun j => c j ^ 2 / μ j) (hd : Summable fun j => d j ^ 2 / μ j) :
    Summable fun j => (c j - d j) ^ 2 / μ j := by
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (sq_nonneg _) (hμ j).le) (fun j => ?_)
    ((hc.add hd).mul_left 2)
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (c j + d j)]) (hμ j).le

/-- `∑ⱼ cⱼψⱼ − ∑ⱼ dⱼψⱼ = ∑ⱼ (cⱼ − dⱼ)ψⱼ`. -/
theorem seriesFun_sub {μ : ℕ → ℝ} {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 < μ j)
    (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2) {c d : ℕ → ℝ}
    (hc : Summable fun j => c j ^ 2 / μ j) (hd : Summable fun j => d j ^ 2 / μ j) :
    (fun x => seriesFun ψ c x - seriesFun ψ d x) = seriesFun ψ (fun j => c j - d j) := by
  funext x
  simp only [seriesFun, sub_mul]
  exact (Summable.tsum_sub (summable_mul_of_summable_sq_div hμ hc (hs x))
    (summable_mul_of_summable_sq_div hμ hd (hs x))).symm

/-- **The modulus (3.4.31) for a series kernel** (Example 3.4.37, pp. 472–473), for fixed data
`zᵢ = (xᵢ, yᵢ)`: for a set `Θ` of coefficient sequences, an approximation `θₙ = ∑ⱼ cₙⱼψⱼ`
and a level `N`, if every `θ = ∑ⱼ cⱼψⱼ` with `c ∈ Θ` satisfies `∑_{j<N} (cⱼ − cₙⱼ)² ≤ A²` and
`∑_{j≥N} (cⱼ − cₙⱼ)²/μⱼ ≤ B²`, then
`E_ε sup_θ |𝔾ₙ°(m_θ − m_{θₙ})| ≤ 2 (A (∑_{j<N} ℙₙψⱼ²)^{1/2} + B (∑_{j≥N} μⱼ ℙₙψⱼ²)^{1/2})`. -/
theorem lintegral_iSup_symmEmpProc_hinge_series_le {n : ℕ} (z : Fin n → 𝒳 × Bool)
    {μ : ℕ → ℝ} {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 < μ j)
    (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2) (Θ : Set (ℕ → ℝ)) {cn : ℕ → ℝ}
    (hcn : Summable fun j => cn j ^ 2 / μ j) (N : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΘ : ∀ c ∈ Θ, Summable (fun j => c j ^ 2 / μ j) ∧
      ∑ j ∈ range N, (c j - cn j) ^ 2 ≤ A ^ 2 ∧
      ∑' j, (c (j + N) - cn (j + N)) ^ 2 / μ (j + N) ≤ B ^ 2) :
    ∫⁻ e, ⨆ θ ∈ seriesFun ψ '' Θ,
        ‖symmEmpProc z e (fun w => hingeLoss θ w - hingeLoss (seriesFun ψ cn) w)‖ₑ
        ∂(rademacherMeasure n) ≤
      2 * ENNReal.ofReal (A * √(∑ j ∈ range N, empMeanSq (fun i => (z i).1) (ψ j)) +
        B * √(∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)))) := by
  refine (lintegral_iSup_symmEmpProc_hinge_le z _ _).trans ?_
  gcongr
  set Θ' : Set (ℕ → ℝ) := (fun c j => c j - cn j) '' Θ
  have hΘ' : ∀ θ ∈ Θ', Summable (fun j => θ j ^ 2 / μ j) ∧ ∑ j ∈ range N, θ j ^ 2 ≤ A ^ 2 ∧
      ∑' j, θ (j + N) ^ 2 / μ (j + N) ≤ B ^ 2 := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hΘ c hc
    exact ⟨summable_sub_sq_div hμ h1 hcn, h2, h3⟩
  refine le_trans (le_of_eq ?_) (lintegral_iSup_symmEmpProc_seriesFun_le
    (fun i => (z i).1) hμ hs Θ' N hA hB hΘ')
  refine lintegral_congr fun e => ?_
  rw [iSup_image, iSup_image]
  refine iSup_congr fun c => iSup_congr fun hc => ?_
  rw [seriesFun_sub hμ hs (hΘ c hc).1 hcn]


/-! ### The rate inequalities of Example 3.4.37 -/

/-- The modulus of Example 3.4.37 (p. 473):
`φₙ(δ) = √N (δ + δ^{3/2}/√λ + δ^{ϰ/(ϰ+1)} + a) + (δ/λ + h) s`, where in the example
`a = ‖Π_N(θₙ − θ₀)‖_{P,2}`, `h = ‖θₙ‖_ℍ` and `s = (∑_{j>N} μⱼ)^{1/2}`. -/
noncomputable def seriesModulus (N lam kap a h s δ : ℝ) : ℝ :=
  √N * (δ + δ ^ (3 / 2 : ℝ) / √lam + δ ^ (kap / (kap + 1)) + a) + (δ / lam + h) * s

/-- The modulus of Example 3.4.37 grows at most like `δ^{3/2}`:
`φₙ(tδ) ≤ t^{3/2} φₙ(δ)` for `t ≥ 1`, the hypothesis `hφ` of `svm_rate` with `α = 3/2 < 2`. -/
theorem seriesModulus_mul_le {N lam kap a h s δ t : ℝ} (hlam : 0 ≤ lam)
    (hk : 0 < kap) (ha : 0 ≤ a) (hh : 0 ≤ h) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (ht : 1 ≤ t) :
    seriesModulus N lam kap a h s (t * δ) ≤ t ^ (3 / 2 : ℝ) * seriesModulus N lam kap a h s δ := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  set T := t ^ (3 / 2 : ℝ)
  have hT1 : 1 ≤ T := Real.one_le_rpow ht (by norm_num)
  have htT : t ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  have he : kap / (kap + 1) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hte : t ^ (kap / (kap + 1)) ≤ T := Real.rpow_le_rpow_of_exponent_le ht he
  have hX : 0 ≤ δ ^ (3 / 2 : ℝ) / √lam := by positivity
  have hY : 0 ≤ δ ^ (kap / (kap + 1)) := by positivity
  have hdl : 0 ≤ δ / lam := by positivity
  unfold seriesModulus
  rw [Real.mul_rpow ht0 hδ, Real.mul_rpow ht0 hδ, mul_div_assoc, mul_div_assoc]
  have h1 : t * δ + T * (δ ^ (3 / 2 : ℝ) / √lam) + t ^ (kap / (kap + 1)) * δ ^ (kap / (kap + 1))
      + a ≤ T * (δ + δ ^ (3 / 2 : ℝ) / √lam + δ ^ (kap / (kap + 1)) + a) := by
    nlinarith [mul_le_mul_of_nonneg_right htT hδ, mul_le_mul_of_nonneg_right hte hY,
      mul_le_mul_of_nonneg_right hT1 ha]
  have h2 : t * (δ / lam) + h ≤ T * (δ / lam + h) := by
    nlinarith [mul_le_mul_of_nonneg_right htT hdl, mul_le_mul_of_nonneg_right hT1 hh]
  calc √N * (t * δ + T * (δ ^ (3 / 2 : ℝ) / √lam) +
        t ^ (kap / (kap + 1)) * δ ^ (kap / (kap + 1)) + a) + (t * (δ / lam) + h) * s
      ≤ √N * (T * (δ + δ ^ (3 / 2 : ℝ) / √lam + δ ^ (kap / (kap + 1)) + a)) +
          T * (δ / lam + h) * s := by
        gcongr
    _ = T * (√N * (δ + δ ^ (3 / 2 : ℝ) / √lam + δ ^ (kap / (kap + 1)) + a) +
          (δ / lam + h) * s) := by ring

/-- **The rate inequalities of Example 3.4.37** (p. 473), corrected: if
`√N (δ + δ^{3/2}/√λ + δ^{ϰ/(ϰ+1)}) ≤ √n δ²`, `√N a ≤ √n δ²`, `(δ/λ) s ≤ √n δ²` and `h ≤ δ/λ`,
then `φₙ(δ) ≤ 4 √n δ²` (the hypothesis `hrate` of `svm_rate`). The book's display has
`‖Π_N(θ − θ₀)‖_{P,2} ≤ √n δ²` in place of `√N ‖Π_N(θₙ − θ₀)‖_{P,2} ≤ √n δ²`; without the
factor `√N` the inequalities do not bound the term `√N a` of the modulus. -/
theorem seriesModulus_le_of_rate {N lam kap a h s δ rn : ℝ} (hs : 0 ≤ s)
    (h1 : √N * (δ + δ ^ (3 / 2 : ℝ) / √lam + δ ^ (kap / (kap + 1))) ≤ rn * δ ^ 2)
    (h2 : √N * a ≤ rn * δ ^ 2) (h3 : δ / lam * s ≤ rn * δ ^ 2) (h4 : h ≤ δ / lam) :
    seriesModulus N lam kap a h s δ ≤ 4 * rn * δ ^ 2 := by
  unfold seriesModulus
  nlinarith [mul_le_mul_of_nonneg_right h4 hs]


/-! ### Averaging over the data -/

/-- Jensen's inequality for the square root: `∫ g^{1/2} dν ≤ (∫ g dν)^{1/2}` for a probability
measure `ν`. -/
theorem lintegral_rpow_half_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) :
    ∫⁻ a, g a ^ (1 / 2 : ℝ) ∂ν ≤ (∫⁻ a, g a ∂ν) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun a => g a ^ (1 / 2 : ℝ)) (g := fun _ => 1) (hg.pow_const _) aemeasurable_const
  have e1 : ∀ a, (g a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = g a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, mul_one, e1, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  exact h

variable [MeasurableSpace 𝒳]

/-- `E ℙₙ f² ≤ P f²` when every observation has law `P` (no independence is needed). -/
theorem lintegral_ofReal_empMeanSq_le {n : ℕ} (ν : Measure (Fin n → 𝒳 × Bool)) (P : Measure 𝒳)
    (hmarg : ∀ i, ν.map (fun z => (z i).1) = P) {f : 𝒳 → ℝ} (hf : Measurable f) :
    ∫⁻ z, ENNReal.ofReal (empMeanSq (fun i => (z i).1) f) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P := by
  have hm : ∀ i : Fin n, Measurable fun z : Fin n → 𝒳 × Bool => (z i).1 :=
    fun i => measurable_fst.comp (measurable_pi_apply i)
  have hpt : ∀ z : Fin n → 𝒳 × Bool, ENNReal.ofReal (empMeanSq (fun i => (z i).1) f) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ i, ENNReal.ofReal (f (z i).1 ^ 2) := fun z => by
    rw [empMeanSq, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  have hmi : ∀ i : Fin n, Measurable fun z : Fin n → 𝒳 × Bool =>
      ENNReal.ofReal (f (z i).1 ^ 2) := fun i => ((hf.comp (hm i)).pow_const 2).ennreal_ofReal
  have hms : Measurable fun z : Fin n → 𝒳 × Bool => ∑ i, ENNReal.ofReal (f (z i).1 ^ 2) :=
    Finset.measurable_sum _ fun i _ => hmi i
  simp_rw [hpt]
  rw [lintegral_const_mul _ hms, lintegral_finsetSum _ fun i _ => hmi i]
  have hi : ∀ i : Fin n, ∫⁻ z, ENNReal.ofReal (f (z i).1 ^ 2) ∂ν =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P := fun i => by
    rw [← hmarg i, lintegral_map ((hf.pow_const 2).ennreal_ofReal) (hm i)]
  simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_of_le_one_left zero_le ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast,
      ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)]

/-- The averaged bound of Example 3.4.37 is a measurable function of the data. -/
theorem measurable_seriesBound {n : ℕ} {μ : ℕ → ℝ} {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 < μ j)
    (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2) (hψ : ∀ j, Measurable (ψ j)) (N : ℕ)
    (A B : ℝ) :
    Measurable fun z : Fin n → 𝒳 × Bool =>
      ENNReal.ofReal (A * √(∑ j ∈ range N, empMeanSq (fun i => (z i).1) (ψ j)) +
        B * √(∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)))) := by
  have hm : ∀ i : Fin n, Measurable fun z : Fin n → 𝒳 × Bool => (z i).1 :=
    fun i => measurable_fst.comp (measurable_pi_apply i)
  have hE : ∀ j, Measurable fun z : Fin n → 𝒳 × Bool => empMeanSq (fun i => (z i).1) (ψ j) :=
    fun j => (Finset.measurable_sum _ fun i _ => ((hψ j).comp (hm i)).pow_const 2).const_mul _
  have hTs : ∀ z : Fin n → 𝒳 × Bool,
      Summable fun j => μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)) := fun z => by
    refine (summable_nat_add_iff (f := fun j => μ j * empMeanSq (fun i => (z i).1) (ψ j)) N).2 ?_
    have : Summable fun j => (n : ℝ)⁻¹ * ∑ i, μ j * ψ j (z i).1 ^ 2 :=
      (summable_sum (s := Finset.univ) fun i _ => hs (z i).1).mul_left _
    refine this.congr fun j => ?_
    rw [empMeanSq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT0 : ∀ z : Fin n → 𝒳 × Bool,
      0 ≤ ∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)) := fun z =>
    tsum_nonneg fun j => mul_nonneg (hμ _).le (empMeanSq_nonneg _ _)
  have hTm : Measurable fun z : Fin n → 𝒳 × Bool =>
      ENNReal.ofReal (∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N))) := by
    have : (fun z : Fin n → 𝒳 × Bool =>
        ENNReal.ofReal (∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)))) =
        fun z => ∑' j, ENNReal.ofReal (μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N))) :=
      funext fun z => ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (hμ _).le (empMeanSq_nonneg _ _)) (hTs z)
    rw [this]
    exact Measurable.tsum fun j => ((hE (j + N)).const_mul _).ennreal_ofReal
  have hTr : Measurable fun z : Fin n → 𝒳 × Bool =>
      ∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)) := by
    have : (fun z : Fin n → 𝒳 × Bool =>
        ∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N))) = fun z =>
        (ENNReal.ofReal (∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)))).toReal :=
      funext fun z => (ENNReal.toReal_ofReal (hT0 z)).symm
    rw [this]
    exact hTm.ennreal_toReal
  exact ((measurable_const.mul (Finset.measurable_sum _ fun j _ => hE j).sqrt).add
    (measurable_const.mul hTr.sqrt)).ennreal_ofReal

/-- **The averaged bound of Example 3.4.37** (p. 473): when every observation `Xᵢ` has law `P`,
`E_X [A (∑_{j<N} ℙₙψⱼ²)^{1/2} + B (∑_{j≥N} μⱼ ℙₙψⱼ²)^{1/2}] ≤
A (∑_{j<N} Pψⱼ²)^{1/2} + B (∑_{j≥N} μⱼ Pψⱼ²)^{1/2}` (Jensen's inequality and
`E ℙₙψⱼ² = Pψⱼ²`), with the integrals in `[0, ∞]`. -/
theorem lintegral_seriesBound_le {n : ℕ} (ν : Measure (Fin n → 𝒳 × Bool))
    [IsProbabilityMeasure ν] (P : Measure 𝒳) (hmarg : ∀ i, ν.map (fun z => (z i).1) = P)
    {μ : ℕ → ℝ} {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 < μ j)
    (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2)
    (hψ : ∀ j, Measurable (ψ j)) (N : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫⁻ z, ENNReal.ofReal (A * √(∑ j ∈ range N, empMeanSq (fun i => (z i).1) (ψ j)) +
        B * √(∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)))) ∂ν ≤
      ENNReal.ofReal A * (∑ j ∈ range N, ∫⁻ x, ENNReal.ofReal (ψ j x ^ 2) ∂P) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal B * (∑' j, ENNReal.ofReal (μ (j + N)) *
          ∫⁻ x, ENNReal.ofReal (ψ (j + N) x ^ 2) ∂P) ^ (1 / 2 : ℝ) := by
  have hm : ∀ i : Fin n, Measurable fun z : Fin n → 𝒳 × Bool => (z i).1 :=
    fun i => measurable_fst.comp (measurable_pi_apply i)
  have hE : ∀ j, Measurable fun z : Fin n → 𝒳 × Bool => empMeanSq (fun i => (z i).1) (ψ j) :=
    fun j => (Finset.measurable_sum _ fun i _ => ((hψ j).comp (hm i)).pow_const 2).const_mul _
  set S : (Fin n → 𝒳 × Bool) → ℝ := fun z => ∑ j ∈ range N, empMeanSq (fun i => (z i).1) (ψ j)
  set T : (Fin n → 𝒳 × Bool) → ℝ :=
    fun z => ∑' j, μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N))
  have hTs : ∀ z : Fin n → 𝒳 × Bool,
      Summable fun j => μ (j + N) * empMeanSq (fun i => (z i).1) (ψ (j + N)) := fun z => by
    refine (summable_nat_add_iff (f := fun j => μ j * empMeanSq (fun i => (z i).1) (ψ j)) N).2 ?_
    have : Summable fun j => (n : ℝ)⁻¹ * ∑ i, μ j * ψ j (z i).1 ^ 2 :=
      (summable_sum (s := Finset.univ) fun i _ => hs (z i).1).mul_left _
    refine this.congr fun j => ?_
    rw [empMeanSq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS0 : ∀ z, 0 ≤ S z := fun z => Finset.sum_nonneg fun j _ => empMeanSq_nonneg _ _
  have hT0 : ∀ z, 0 ≤ T z := fun z =>
    tsum_nonneg fun j => mul_nonneg (hμ _).le (empMeanSq_nonneg _ _)
  have hSm : Measurable S := Finset.measurable_sum _ fun j _ => hE j
  have hTeq : (fun z => ENNReal.ofReal (T z)) = fun z => ∑' j,
      ENNReal.ofReal (μ (j + N)) * ENNReal.ofReal (empMeanSq (fun i => (z i).1) (ψ (j + N))) := by
    funext z
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hμ _).le
      (empMeanSq_nonneg _ _)) (hTs z)]
    exact tsum_congr fun j => ENNReal.ofReal_mul (hμ _).le
  have hTm : Measurable fun z => ENNReal.ofReal (T z) := by
    rw [hTeq]
    exact Measurable.tsum fun j => ((hE (j + N)).ennreal_ofReal).const_mul _
  have hsq : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (√x) = ENNReal.ofReal x ^ (1 / 2 : ℝ) :=
    fun x hx => by rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  have hpt : ∀ z, ENNReal.ofReal (A * √(S z) + B * √(T z)) =
      ENNReal.ofReal A * ENNReal.ofReal (S z) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal B * ENNReal.ofReal (T z) ^ (1 / 2 : ℝ) := fun z => by
    rw [ENNReal.ofReal_add (by have := hS0 z; positivity) (by have := hT0 z; positivity),
      ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hB, hsq _ (hS0 z), hsq _ (hT0 z)]
  refine (le_of_eq (lintegral_congr fun z => hpt z)).trans ?_
  rw [lintegral_add_left (((hSm.ennreal_ofReal).pow_const _).const_mul _),
    lintegral_const_mul _ ((hSm.ennreal_ofReal).pow_const _),
    lintegral_const_mul _ (hTm.pow_const _)]
  gcongr
  · refine (lintegral_rpow_half_le ν hSm.ennreal_ofReal.aemeasurable).trans ?_
    gcongr
    rw [show (fun z => ENNReal.ofReal (S z)) = fun z => ∑ j ∈ range N,
        ENNReal.ofReal (empMeanSq (fun i => (z i).1) (ψ j)) from funext fun z =>
      ENNReal.ofReal_sum_of_nonneg fun j _ => empMeanSq_nonneg _ _,
      lintegral_finsetSum _ fun j _ => (hE j).ennreal_ofReal]
    exact Finset.sum_le_sum fun j _ => lintegral_ofReal_empMeanSq_le ν P hmarg (hψ j)
  · refine (lintegral_rpow_half_le ν hTm.aemeasurable).trans ?_
    gcongr
    rw [hTeq, lintegral_tsum fun j => (((hE (j + N)).ennreal_ofReal).const_mul _).aemeasurable]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [lintegral_const_mul _ (hE (j + N)).ennreal_ofReal]
    gcongr
    exact lintegral_ofReal_empMeanSq_le ν P hmarg (hψ (j + N))


/-- **The modulus (3.4.31) for a series kernel, averaged over the data** (Example 3.4.37,
p. 473): when every input `Xᵢ` has law `P`, the outer expectation over the data of the
expectation over the signs of `sup_θ |𝔾ₙ°(m_θ − m_{θₙ})|` is at most
`2 (A (∑_{j<N} Pψⱼ²)^{1/2} + B (∑_{j≥N} μⱼ Pψⱼ²)^{1/2})`, under the coefficient bounds of
`lintegral_iSup_symmEmpProc_hinge_series_le`. The outer integral is the book's `E*` and the
one in the hypothesis `hmod` of `svm_rate`; no measurability of the supremum is assumed. -/
theorem outerLIntegral_iSup_hinge_series_le {n : ℕ} (ν : Measure (Fin n → 𝒳 × Bool))
    [IsProbabilityMeasure ν] (P : Measure 𝒳) (hmarg : ∀ i, ν.map (fun z => (z i).1) = P)
    {μ : ℕ → ℝ} {ψ : ℕ → 𝒳 → ℝ} (hμ : ∀ j, 0 < μ j)
    (hs : ∀ x, Summable fun j => μ j * ψ j x ^ 2) (hψ : ∀ j, Measurable (ψ j))
    (Θ : Set (ℕ → ℝ)) {cn : ℕ → ℝ} (hcn : Summable fun j => cn j ^ 2 / μ j) (N : ℕ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΘ : ∀ c ∈ Θ, Summable (fun j => c j ^ 2 / μ j) ∧
      ∑ j ∈ range N, (c j - cn j) ^ 2 ≤ A ^ 2 ∧
      ∑' j, (c (j + N) - cn (j + N)) ^ 2 / μ (j + N) ≤ B ^ 2) :
    outerLIntegral ν (fun z => ∫⁻ e, ⨆ θ ∈ seriesFun ψ '' Θ,
        ‖symmEmpProc z e (fun w => hingeLoss θ w - hingeLoss (seriesFun ψ cn) w)‖ₑ
        ∂(rademacherMeasure n)) ≤
      2 * (ENNReal.ofReal A * (∑ j ∈ range N, ∫⁻ x, ENNReal.ofReal (ψ j x ^ 2) ∂P) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal B * (∑' j, ENNReal.ofReal (μ (j + N)) *
          ∫⁻ x, ENNReal.ofReal (ψ (j + N) x ^ 2) ∂P) ^ (1 / 2 : ℝ)) := by
  refine (outerLIntegral_le_lintegral ((measurable_seriesBound hμ hs hψ N A B).const_mul 2)
    fun z => lintegral_iSup_symmEmpProc_hinge_series_le z hμ hs Θ hcn N hA hB hΘ).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  gcongr
  exact lintegral_seriesBound_le ν P hmarg hμ hs hψ N hA hB


/-! ### Non-vacuity -/

/-- The unit ball of `ℓ²`, as a set of coefficient sequences. -/
def l2UnitBall : Set (ℕ → ℝ) := {c | Summable (fun j => c j ^ 2) ∧ ∑' j, c j ^ 2 ≤ 1}

/-- The unit vectors lie in the unit ball of `ℓ²`. -/
theorem single_mem_l2UnitBall (k : ℕ) : (fun j => if j = k then (1 : ℝ) else 0) ∈ l2UnitBall := by
  have hs : Summable fun j => (if j = k then (1 : ℝ) else 0) ^ 2 :=
    summable_of_ne_finset_zero (s := {k}) fun j hj => by
      simp only [Finset.mem_singleton] at hj; simp [hj]
  refine ⟨hs, le_of_eq ?_⟩
  rw [tsum_eq_single k fun j hj => by simp [hj]]
  simp

/-- **Non-vacuity of `outerLIntegral_iSup_hinge_series_le`**: on `𝒳 = ℕ` with the
indicator basis `ψⱼ = 1_{\{j\}}`, weights `μⱼ = 1`, `θₙ = 0`, the infinite-dimensional set `Θ`
of coefficient sequences in the unit ball of `ℓ²` (it contains every unit vector), any level
`N`, `A = B = 1`, and i.i.d. data `(Xᵢ, Yᵢ) ~ P ⊗ R` for arbitrary probability measures `P` on
`ℕ` and `R` on `Bool`, every hypothesis holds, so the averaged modulus bound applies. -/
theorem outerLIntegral_iSup_hinge_series_nonvacuous (n N : ℕ) (P : Measure ℕ)
    [IsProbabilityMeasure P] (R : Measure Bool) [IsProbabilityMeasure R] :
    (∀ k, (fun j => if j = k then (1 : ℝ) else 0) ∈ l2UnitBall) ∧
    outerLIntegral (Measure.pi fun _ : Fin n => P.prod R) (fun z => ∫⁻ e,
        ⨆ θ ∈ seriesFun indPsi '' l2UnitBall,
        ‖symmEmpProc z e (fun w => hingeLoss θ w - hingeLoss (seriesFun indPsi 0) w)‖ₑ
        ∂(rademacherMeasure n)) ≤
      2 * (ENNReal.ofReal 1 * (∑ j ∈ range N, ∫⁻ x, ENNReal.ofReal (indPsi j x ^ 2) ∂P) ^
          (1 / 2 : ℝ) +
        ENNReal.ofReal 1 * (∑' j, ENNReal.ofReal ((fun _ : ℕ => (1 : ℝ)) (j + N)) *
          ∫⁻ x, ENNReal.ofReal (indPsi (j + N) x ^ 2) ∂P) ^ (1 / 2 : ℝ)) := by
  classical
  refine ⟨single_mem_l2UnitBall, ?_⟩
  have hmarg : ∀ i : Fin n, (Measure.pi fun _ : Fin n => P.prod R).map (fun z => (z i).1) = P :=
    fun i => by
      have h1 : (fun z : Fin n → ℕ × Bool => (z i).1) = Prod.fst ∘ Function.eval i := rfl
      rw [h1, ← Measure.map_map measurable_fst (measurable_pi_apply i), Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul, Measure.map_fst_prod]
  refine outerLIntegral_iSup_hinge_series_le _ P hmarg (μ := fun _ => 1)
    (fun _ => one_pos) summable_indPsi_sq (fun j => measurable_of_countable _) l2UnitBall
    (by simp) N zero_le_one zero_le_one fun c hc => ?_
  obtain ⟨hcs, hc1⟩ := hc
  simp only [Pi.zero_apply, sub_zero, div_one, one_pow]
  refine ⟨hcs, (hcs.sum_le_tsum _ fun j _ => sq_nonneg _).trans hc1, ?_⟩
  refine le_trans ?_ hc1
  rw [← hcs.sum_add_tsum_nat_add N]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)


/-- **Non-vacuity of `seriesModulus_le_of_rate`**: with `N = λ = ϰ = δ = ‖Π_N(θₙ − θ₀)‖ = ‖θₙ‖_ℍ =
s = 1` and `√n = 4`, all four rate inequalities hold. -/
theorem seriesModulus_le_of_rate_nonvacuous :
    √1 * (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / √1 + (1 : ℝ) ^ ((1 : ℝ) / (1 + 1))) ≤ 4 * 1 ^ 2 ∧
    √1 * 1 ≤ (4 : ℝ) * 1 ^ 2 ∧ (1 : ℝ) / 1 * 1 ≤ 4 * 1 ^ 2 ∧ (1 : ℝ) ≤ 1 / 1 ∧
    seriesModulus 1 1 1 1 1 1 1 ≤ 4 * 4 * 1 ^ 2 := by
  have h1 : √1 * (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / √1 + (1 : ℝ) ^ ((1 : ℝ) / (1 + 1))) ≤ 4 * 1 ^ 2 := by
    simp only [Real.sqrt_one, Real.one_rpow]; norm_num
  refine ⟨h1, by norm_num, by norm_num, by norm_num, ?_⟩
  exact seriesModulus_le_of_rate zero_le_one h1 (by norm_num) (by norm_num) (by norm_num)

end EmpiricalProcess.SupportVectorMachines
