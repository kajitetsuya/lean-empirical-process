/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianConcentration
import EmpiricalProcess.Donsker.Permanence

/-!
# Gaussian maximal inequalities for the proof of Theorem 2.10.8

Finite-dimensional Gaussian steps of the proof of vdV&W (2023), Theorem 2.10.8 (pp. 287–289):
Lemma 2.10.18 (p. 287) for maxima of finite Gaussian vectors, with the concentration (2.10.19)
supplied by the Borell-type inequality of `GaussianConcentration` (Maurey–Pisier constant)
instead of a hypothesis, and the Slepian step
"`E_ξ ‖Hₙ − Hₙ(hⱼ)‖_{Hⱼ}` is bounded by two times the same expression with `Gₙ`" (p. 288) for
finite index sets.

## Main results

* `measure_lt_abs_vmax_sub_le_subGaussianTail`: the concentration (2.10.19) of `maxᵢ (Aξ)ᵢ`
  about its mean, in the library's `subGaussianTail` form, with `σ` replaced by `(π/2) σ`.
* `exists_lintegral_sup_vmax_le`: **Lemma 2.10.18** (p. 287) for finitely many finite Gaussian
  vectors `Z⁽ⁱ⁾ = A⁽ⁱ⁾ ξ` on a common standard normal `ξ`: there is a universal `K` with
  `E maxᵢ (maxₜ Z⁽ⁱ⁾ₜ)⁺ ≤ K (maxᵢ E (maxₜ Z⁽ⁱ⁾ₜ)⁺ + √(log m) maxᵢ σᵢ)`.
* `integral_vmax_abs_sub_le`: the **Slepian step** of the proof of Theorem 2.10.8 (p. 288): if
  `E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`, then
  `E maxᵢ |Xᵢ − X_{i₀}| ≤ 2 E maxᵢ |Yᵢ − Y_{i₀}|`.

## Deviations (the library's own)

* The book's `Yᵢ = ‖Zᵢ‖_{Tᵢ}` is the supremum of the absolute value of a separable Gaussian
  process; here `Yᵢ = maxₜ Z⁽ⁱ⁾ₜ` for a finite index set. The absolute value is the maximum of
  the stacked vector `(Z⁽ⁱ⁾, −Z⁽ⁱ⁾)`, i.e. of the matrix `GaussianConcentration.stackNeg A⁽ⁱ⁾`
  (`vmax_stackNeg_mulVec`), which has the same row norms (`sum_stackNeg_sq_le`), so the book's
  finite case is a special case. Separable processes (monotone limits along
  finite subsets) are not treated.
* The concentration enters with `σᵢ` replaced by `(π/2) σᵢ` (Maurey–Pisier constant, see
  `GaussianConcentration.measure_le_abs_vmax_sub_le`); this only changes the universal constant.
  The centres are the means `E Yᵢ`, not medians (the library's Lemma 2.10.18 allows any centres).
* The Slepian step is deduced from the Sudakov–Fernique inequality for expected maxima
  (`GaussianComparison.integral_vmax_mulVec_le`) applied to `A` and to `−A`, instead of the
  comparison of `E sup |Xₛ − Xₜ|` in the second inequality of Proposition A.2.5 (p. 606, with
  `Φ(x) = x`), whose proof the book cites; the constant `2` is the book's.

## Not formalized

The remaining steps of the proof of Theorem 2.10.8: Lemma 2.10.16 (needs the unconditional and
conditional multiplier theorems 2.9.2 and 2.9.6), the second assertion of Lemma 2.10.17 (the
first assertion is in `EmpiricalProcess.Donsker.LipschitzDonsker`), the passage from finite to
separable index sets, asymptotic tightness via Theorem 1.5.6 and the removal of separability via
Theorem 2.3.15. Consequently the hypothesis `IsCompEquicontinuous` of
`EmpiricalProcess.Donsker.LipschitzTransform` is still not discharged for Lipschitz `φ`.
-/

namespace EmpiricalProcess
namespace LipschitzGaussian

open MeasureTheory ProbabilityTheory Real Set Filter
open GaussianApprox GaussianComparison GaussianConcentration
open scoped ENNReal NNReal Topology Matrix

variable {κ : Type*} [Fintype κ] {p : ℕ}

/-- The concentration (2.10.19) for the maximum of a finite Gaussian vector `X = Aξ`, in the
library's `subGaussianTail` form (vdV&W (2023), p. 287, from Borell's inequality A.2.1), about
the mean and with `σ` replaced by `(π/2) σ`. -/
theorem measure_lt_abs_vmax_sub_le_subGaussianTail [NeZero p] (A : Matrix (Fin p) κ ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hA : ∀ i, ∑ k, A i k ^ 2 ≤ σ ^ 2) {x : ℝ} (hx : 0 < x) :
    gaussPi κ {ω | x < |vmax (A *ᵥ ω) - ∫ y, vmax (A *ᵥ y) ∂gaussPi κ|}
      ≤ subGaussianTail (ENNReal.ofReal (π / 2 * σ)) x := by
  have hpos : 0 < π / 2 * σ := by positivity
  have hne : ENNReal.ofReal (π / 2 * σ) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hpos
  simp only [subGaussianTail, hne, ↓reduceIte, ENNReal.toReal_ofReal hpos.le]
  refine le_trans (measure_mono ?_) ((measure_le_abs_vmax_sub_le A hA hx.le).trans (le_of_eq ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le
  congr 3
  field_simp

/-- **Lemma 2.10.18** (vdV&W (2023), p. 287) for finite Gaussian vectors. There is a universal
constant `K` such that for Gaussian vectors `Z⁽ⁱ⁾ = A⁽ⁱ⁾ ξ` (`i ∈ I`, `ξ ~ N(0, I)` on `ℝ^κ`,
arbitrary dependence between the `Z⁽ⁱ⁾`) whose coordinates have standard deviations at most
`σᵢ > 0` (`∑ₖ A⁽ⁱ⁾ⱼₖ² ≤ σᵢ²`),
`E maxᵢ (maxⱼ Z⁽ⁱ⁾ⱼ)⁺ ≤ K (maxᵢ E (maxⱼ Z⁽ⁱ⁾ⱼ)⁺ + √(log |I|) maxᵢ σᵢ)`.

The book states it for `‖Zᵢ‖_{Tᵢ} = supₜ |Zᵢ,ₜ|` of separable processes; for finite `Tᵢ` this is
the case of the stacked matrices `(A⁽ⁱ⁾; −A⁽ⁱ⁾)`. Proof: `exists_lintegral_sup_le_of_tail'` with
the concentration `measure_lt_abs_vmax_sub_le_subGaussianTail`; `K` is twice the constant there
(`π/2 ≤ 2`). -/
theorem exists_lintegral_sup_vmax_le :
    ∃ K : ℝ≥0, ∀ {κ : Type*} [Fintype κ] {ι : Type*} (I : Finset ι) (p : ι → ℕ)
      [∀ i, NeZero (p i)] (A : (i : ι) → Matrix (Fin (p i)) κ ℝ) (σ : ι → ℝ),
      (∀ i ∈ I, 0 < σ i) → (∀ i ∈ I, ∀ j, ∑ k, A i j k ^ 2 ≤ σ i ^ 2) →
      ∫⁻ ω, I.sup (fun i => ENNReal.ofReal (vmax (A i *ᵥ ω))) ∂gaussPi κ ≤
        K * (I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (vmax (A i *ᵥ ω)) ∂gaussPi κ) +
          ENNReal.ofReal (Real.sqrt (Real.log I.card)) *
            I.sup (fun i => ENNReal.ofReal (σ i))) := by
  obtain ⟨K, hK⟩ := exists_lintegral_sup_le_of_tail'
  refine ⟨K * 2, fun {κ} _ {ι} I p _ A σ hσ hA => ?_⟩
  have h := hK (gaussPi κ) I (fun i ω => vmax (A i *ᵥ ω))
    (fun i => ∫ y, vmax (A i *ᵥ y) ∂gaussPi κ) (fun i => ENNReal.ofReal (π / 2 * σ i))
    (fun i _ => (continuous_vmax.comp (continuous_mulVec (A i))).measurable.aemeasurable)
    (fun i hi x hx => measure_lt_abs_vmax_sub_le_subGaussianTail (A i) (hσ i hi) (hA i hi) hx)
  refine h.trans ?_
  set E := I.sup (fun i => ∫⁻ ω, ENNReal.ofReal (vmax (A i *ᵥ ω)) ∂gaussPi κ)
  set s := ENNReal.ofReal (Real.sqrt (Real.log I.card))
  have hsup : I.sup (fun i => ENNReal.ofReal (π / 2 * σ i))
      ≤ 2 * I.sup (fun i => ENNReal.ofReal (σ i)) := by
    refine Finset.sup_le fun i hi => ?_
    have h2 : ENNReal.ofReal (π / 2 * σ i) ≤ 2 * ENNReal.ofReal (σ i) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hσ i hi).le)
      linarith [Real.pi_lt_four]
    exact h2.trans (mul_le_mul' le_rfl
      (Finset.le_sup (f := fun i => ENNReal.ofReal (σ i)) hi))
  calc (K : ℝ≥0∞) * (E + s * I.sup (fun i => ENNReal.ofReal (π / 2 * σ i)))
      ≤ K * (E + s * (2 * I.sup (fun i => ENNReal.ofReal (σ i)))) := by gcongr
    _ ≤ K * (2 * (E + s * I.sup (fun i => ENNReal.ofReal (σ i)))) := by
        gcongr
        calc E + s * (2 * I.sup (fun i => ENNReal.ofReal (σ i)))
            ≤ 2 * E + 2 * (s * I.sup (fun i => ENNReal.ofReal (σ i))) := by
              rw [mul_left_comm]
              gcongr
              exact le_mul_of_one_le_left' one_le_two
          _ = _ := by rw [mul_add]
    _ = _ := by push_cast; ring

/-! ### The Slepian step -/

section Slepian

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

/-- **Slepian step of the proof of Theorem 2.10.8** (vdV&W (2023), p. 288, via Proposition
A.2.5, finite index set). Let `X = Aξ`, `Y = Bη` be centered Gaussian vectors indexed by `Fin p`
with `E(Xᵢ − Xⱼ)² ≤ E(Yᵢ − Yⱼ)²` for all `i, j`. Then for every `i₀`,
`E maxᵢ |Xᵢ − X_{i₀}| ≤ 2 E maxᵢ |Yᵢ − Y_{i₀}|`.

Proof: `maxᵢ |Xᵢ − X_{i₀}| ≤ maxᵢ Xᵢ + maxᵢ (−Xᵢ)`; both `X` and `−X = (−A)ξ` have the increments
of `X`, so Sudakov–Fernique (`integral_vmax_mulVec_le`) bounds each mean by `E maxᵢ Yᵢ`, and
`E maxᵢ Yᵢ = E maxᵢ (Yᵢ − Y_{i₀}) ≤ E maxᵢ |Yᵢ − Y_{i₀}|`. -/
theorem integral_vmax_abs_sub_le [NeZero p] (A : Matrix (Fin p) κ₁ ℝ)
    (B : Matrix (Fin p) κ₂ ℝ)
    (hinc : ∀ i j, ∑ k, (A i k - A j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2) (i₀ : Fin p) :
    ∫ x, vmax (fun i => |(A *ᵥ x) i - (A *ᵥ x) i₀|) ∂gaussPi κ₁
      ≤ 2 * ∫ x, vmax (fun i => |(B *ᵥ x) i - (B *ᵥ x) i₀|) ∂gaussPi κ₂ := by
  have hneg : ∀ i j, ∑ k, ((-A) i k - (-A) j k) ^ 2 ≤ ∑ k, (B i k - B j k) ^ 2 := by
    intro i j
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hinc i j)
    simp only [Matrix.neg_apply]; ring
  have hSA := integral_vmax_mulVec_le A B hinc
  have hSnA := integral_vmax_mulVec_le (-A) B hneg
  -- pointwise bound on the left
  have hpt : ∀ x, vmax (fun i => |(A *ᵥ x) i - (A *ᵥ x) i₀|)
      ≤ vmax (A *ᵥ x) + vmax ((-A) *ᵥ x) := by
    intro x
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h1 := le_vmax (A *ᵥ x) i
    have h2 := le_vmax (A *ᵥ x) i₀
    have h3 := le_vmax ((-A) *ᵥ x) i
    have h4 := le_vmax ((-A) *ᵥ x) i₀
    simp only [Matrix.neg_mulVec, Pi.neg_apply] at h3 h4
    rw [Matrix.neg_mulVec]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hB : ∫ x, vmax (B *ᵥ x) ∂gaussPi κ₂
      ≤ ∫ x, vmax (fun i => |(B *ᵥ x) i - (B *ᵥ x) i₀|) ∂gaussPi κ₂ := by
    have hI : Integrable (fun x => vmax (fun i => |(B *ᵥ x) i - (B *ᵥ x) i₀|) + (B *ᵥ x) i₀)
        (gaussPi κ₂) := (integrable_vmax_abs_sub B i₀).add (integrable_mulVec_apply B i₀)
    have := integral_mono (integrable_vmax_mulVec B) hI fun x => by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have := le_vmax (fun i => |(B *ᵥ x) i - (B *ᵥ x) i₀|) i
      have := le_abs_self ((B *ᵥ x) i - (B *ᵥ x) i₀)
      show (B *ᵥ x) i ≤ vmax (fun i => |(B *ᵥ x) i - (B *ᵥ x) i₀|) + (B *ᵥ x) i₀
      linarith
    rwa [integral_add (integrable_vmax_abs_sub B i₀) (integrable_mulVec_apply B i₀),
      integral_mulVec_apply_eq_zero, add_zero] at this
  calc ∫ x, vmax (fun i => |(A *ᵥ x) i - (A *ᵥ x) i₀|) ∂gaussPi κ₁
      ≤ ∫ x, (vmax (A *ᵥ x) + vmax ((-A) *ᵥ x)) ∂gaussPi κ₁ :=
        integral_mono (integrable_vmax_abs_sub A i₀)
          ((integrable_vmax_mulVec A).add (integrable_vmax_mulVec (-A))) hpt
    _ = ∫ x, vmax (A *ᵥ x) ∂gaussPi κ₁ + ∫ x, vmax ((-A) *ᵥ x) ∂gaussPi κ₁ :=
        integral_add (integrable_vmax_mulVec A) (integrable_vmax_mulVec (-A))
    _ ≤ 2 * ∫ x, vmax (fun i => |(B *ᵥ x) i - (B *ᵥ x) i₀|) ∂gaussPi κ₂ := by linarith

end Slepian

/-! ### Non-vacuity checks -/

section Examples

/-- The hypotheses of the Gaussian Lemma 2.10.18 are satisfiable: two copies of three i.i.d.
standard normals (`A⁽ⁱ⁾ = I`, `σᵢ = 1`). -/
example : ∃ K : ℝ≥0,
    ∫⁻ ω, (Finset.univ : Finset (Fin 2)).sup
        (fun _ => ENNReal.ofReal (vmax ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ω))) ∂gaussPi (Fin 3)
      ≤ K * ((Finset.univ : Finset (Fin 2)).sup
          (fun _ => ∫⁻ ω, ENNReal.ofReal (vmax ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ω))
            ∂gaussPi (Fin 3)) +
        ENNReal.ofReal (Real.sqrt (Real.log (Finset.univ : Finset (Fin 2)).card)) *
          (Finset.univ : Finset (Fin 2)).sup (fun _ => ENNReal.ofReal 1)) := by
  obtain ⟨K, hK⟩ := exists_lintegral_sup_vmax_le
  exact ⟨K, hK (κ := Fin 3) Finset.univ (fun _ => 3) (fun _ => 1) (fun _ => 1)
    (fun _ _ => one_pos) (fun _ _ j => sum_one_apply_sq_le 3 j)⟩

/-- A non-trivial Slepian step: `(1/2) Z` against `Z` on three i.i.d. normals, about `i₀ = 0`. -/
example : ∫ x, vmax (fun i => |(((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) i
      - (((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) 0|) ∂gaussPi (Fin 3)
    ≤ 2 * ∫ x, vmax (fun i => |((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) i
      - ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) 0|) ∂gaussPi (Fin 3) := by
  refine integral_vmax_abs_sub_le _ _ (fun i j => ?_) 0
  by_cases hij : i = j
  · subst hij; simp
  · rw [sum_sq_sub_smul_one _ hij]
    have := sum_sq_sub_smul_one (N := 3) 1 hij
    simp only [one_smul] at this
    rw [this]; norm_num

end Examples

end LipschitzGaussian
end EmpiricalProcess
