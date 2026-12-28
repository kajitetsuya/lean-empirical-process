/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Weak.Marginals
import EmpiricalProcess.Weak.TightMarginal
import EmpiricalProcess.Bracketing.L2Aux
import EmpiricalProcess.Maximal.UniformEntropy
import EmpiricalProcess.Weak.WeakConvergence
import EmpiricalProcess.Probability.LindebergFeller

/-!
# The central limit theorem for sums of independent processes

van der Vaart and Wellner (2023), §2.11 (pp. 296–312): sums `∑ᵢ (Z_{ni} − E Z_{ni})` of
independent, not identically distributed processes indexed by a semimetric space `(T, ρ)`.
As in the book (p. 296), `Z_{ni}(t) = Z n i (xᵢ, t)` depends only on the `i`-th coordinate of the
product probability space `(𝒳ₙ^{m_n}, ⊗ᵢ P_{ni})`. A single sample space `𝒳ₙ` per `n` with
laws `P_{ni}` depending on `i` loses no generality: take `𝒳ₙ` to be a sum of the book's
`𝒳_{ni}`.

## Main declarations

* `outerLIntegral_indepCenteredSup_le`: **symmetrization for independent processes**,
  `E*‖∑ᵢ (Zᵢ − E Zᵢ)‖_ι ≤ 2 E*‖∑ᵢ εᵢ Zᵢ‖_ι`: Lemma 2.3.6 (p. 175), right inequality, with
  `Φ(x) = x` and `μᵢ = −E Zᵢ`, for arbitrary index sets and no measurability of suprema (the
  i.i.d. analogue is Lemma 2.3.1, p. 172).
* `lintegral_closePairSup_le_entropyModulus`, `outerLIntegral_closePairSup_le`: the conditional
  chaining step of the proof of Theorem 2.11.1 (pp. 297–298) and the resulting bound
  `E* sup_{ρ(s,t)<δ} |Xₙ(s) − Xₙ(t)| ≤ 2K E* entropyModulus(Zₙ, δ)`. Here `entropyModulus`
  combines the random entropy integral for `dₙ` and the radius `θₙ` of the book's proof.
* `asymptoticallyEquicontinuous_of_entropyModulus`: **Theorem 2.11.1, equicontinuity part, under
  a random entropy condition in mean** (see the deviations below).
* `entropyModulus_pathVec_le`, `asymptoticallyEquicontinuous_of_lipschitz`: processes with
  `|Z_{ni}(s) − Z_{ni}(t)| ≤ M_{ni} ρ(s, t)` (the Jain–Marcus setting of Example 2.11.13, p. 304).
* `exists_weakConv_of_equicontinuous`: the assembly step shared by Theorems 2.11.1, 2.11.9 and
  2.11.11. Asymptotic equicontinuity on a totally bounded `T` and marginal convergence give weak
  convergence in `ℓ^∞(T)` to a tight limit with a.s. uniformly continuous paths (Theorems 1.5.4,
  1.5.7, Addendum 1.5.8).
* `exists_weakConv_of_lipschitz`, `exists_weakConv_of_lipschitz_sq`: **Example 2.11.13 (the
  Jain–Marcus theorem)**, with the measurability condition discharged
  (`measurable_indepSignedSup_of_lipschitz`) and the book's `∑ E M_{ni}² = O(1)` reduced to the
  weaker `E*(∑ M_{ni}²)^{1/2} = O(1)` (`outerLIntegral_sqrt_sum_sq_le`).
* `exists_weakConv_of_lipschitz_of_lindeberg`, `exists_weakConv_of_lipschitz_of_lindeberg_envelope`:
  Example 2.11.13 with the marginal hypothesis discharged by the Lindeberg–Feller theorem
  (`Probability/LindebergFeller.lean`): Lindeberg condition on envelopes of the centered, resp.
  uncentred, processes plus convergence of covariances give Gaussian marginals
  `N(0, (K(tⱼ, tₗ))ⱼₗ)`. Non-vacuity: `exists_weakConv_unitInterval_lindeberg_example`.
* `measure_sum_ne_sum_truncation_le`: the truncation reduction of Example 2.11.4 (p. 299).
* Auxiliary: `packingNumber_image_le_of_lipschitz`, `coveringIntegral_image_le_of_lipschitz`,
  `exists_coveringIntegral_le`, `coveringIntegral_ne_top_of_finite`,
  `totallyBounded_of_coveringIntegral_ne_top`.
* Non-vacuity on `[0, 1]` (`packingNumber_Icc_le`, `coveringIntegral_Icc_ne_top`):
  `asymptoticallyEquicontinuous_unitInterval_example` (`Z_{ni}(x, t) = n^{-1/2} xᵢ t`, `xᵢ`
  i.i.d. with finite second moment) and `exists_weakConv_unitInterval_example` (one process
  `Z(x, t) = x t`); also `exists_weakConv_of_lipschitz_zero_example` (finite `T`).

## Conventions and deviations (the library's own)

* Entropy integrals are the library's `coveringIntegral (psiExp 2)`, with packing numbers and
  `ψ₂⁻¹(m) = √(log(1 + m))`, as in `Maximal.UniformEntropy`. The book uses `√(log N)`.
* `K = incrementRademacherConst` is a universal constant whose value is not computed.
* **Theorem 2.11.1** is proved under the mean condition "for every `η > 0` there is `δ > 0` with
  `E* entropyModulus(Zₙ, δ) ≤ η` eventually". The book's condition is in outer probability,
  together with the Lindeberg condition on norms and `L₂`-equicontinuity of the increments. The
  mean condition needs no moment beyond integrability and no Lindeberg condition. It is not
  shown here to follow from the book's hypotheses. Marginal convergence, which the book obtains
  from the Lindeberg–Feller CLT and the convergence of covariances, is a hypothesis of the
  assembly step (`exists_weakConv_of_equicontinuous`); for Example 2.11.13 it is derived from the
  Lindeberg condition (`exists_weakConv_of_lipschitz_of_lindeberg`).
* **Example 2.11.13** is derived from Theorem 2.11.1 rather than from Theorems 2.11.9 and 2.11.11.
  The Lindeberg condition is not needed for tightness. The entropy condition is required on
  some `(0, δ₀]` instead of `(0, ∞)`; it implies that `T` is totally bounded
  (`totallyBounded_of_coveringIntegral_ne_top`).
* The measurability condition of p. 296 is used for sign vectors in `{±1}^m` only.

## Not formalized

* Theorem 2.11.1 under the book's in-probability entropy condition, with Gaussian marginals and
  the probability form of symmetrization (Lemma 2.3.7), is in
  `EmpiricalProcess.Donsker.IndependentProcessesCLT`, with `θₙ → 0` in probability as a
  hypothesis; the book's derivation of `θₙ → 0` (Hoffmann-Jørgensen's inequality, Proposition
  A.1.5, and Lemma 2.3.6) is not formalized in general. For i.i.d. changing classes under a
  uniform entropy condition, `θₙ → 0` is derived in `EmpiricalProcess.Donsker.ChangingClasses`
  (`tendsto_measure_dist_pathVec_changingClassArray`). The mean-entropy form above with Gaussian
  marginals is `exists_weakConv_of_entropyModulus_of_lindeberg` there.
* Lemma 2.11.6 and Examples 2.11.7–2.11.8 (measurelike processes, weighted empirical processes)
  are in `EmpiricalProcess.Donsker.MeasurelikeProcesses`.
* §2.11.2 (bracketing): Lemma 2.11.21, Corollary 2.11.12, Examples 2.11.14–2.11.16
  (Lemma 2.11.17 is in `EmpiricalProcess.Donsker.BernsteinTailIndicator`). Theorem 2.11.9 is in
  `EmpiricalProcess.Donsker.BracketingArrays` (in bracket form, by Bernstein-type chaining
  without majorizing measures); Theorem 2.11.11 is in
  `EmpiricalProcess.Donsker.GaussianDominatedCLT` (chaining with weak-`L₂` brackets along
  admissible partitions, `EmpiricalProcess.Donsker.WeakBracketChaining`).
* §2.11.3: Theorem 2.11.25 is in `EmpiricalProcess.Donsker.BracketingArrays`; Theorem 2.11.24
  and Example 2.11.26 are in `EmpiricalProcess.Donsker.ChangingClasses`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Symmetrization for independent, non-identically distributed processes -/

section Symmetrization

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {ι : Type*}

/-- `sup_{k ∈ ι} |∑ᵢ (gᵢ(xᵢ, k) − ∫ gᵢ(·, k) dPᵢ)|`: the supremum norm of the centered sum
`∑ᵢ (Zᵢ − E Zᵢ)` of the processes `Zᵢ(k) = gᵢ(xᵢ, k)`. -/
noncomputable def indepCenteredSup (P : Fin m → Measure 𝒳) (g : Fin m → 𝒳 → ι → ℝ)
    (x : Fin m → 𝒳) : ℝ≥0∞ :=
  ⨆ k, ‖∑ i, (g i (x i) k - ∫ y, g i y k ∂P i)‖ₑ

/-- `sup_{k ∈ ι} |∑ᵢ εᵢ gᵢ(xᵢ, k)|`: the supremum norm of the symmetrized sum `∑ᵢ εᵢ Zᵢ`. -/
noncomputable def indepSignedSup (g : Fin m → 𝒳 → ι → ℝ) (p : (Fin m → 𝒳) × (Fin m → Bool)) :
    ℝ≥0∞ :=
  ⨆ k, ‖∑ i, boolSign (p.2 i) * g i (p.1 i) k‖ₑ

/-- `sup_{k} |∑ᵢ eᵢ (gᵢ(xᵢ, k) − gᵢ(yᵢ, k))|` for two samples and fixed signs. -/
noncomputable def indepDiffSup (g : Fin m → 𝒳 → ι → ℝ) (e : Fin m → Bool)
    (p : (Fin m → 𝒳) × (Fin m → 𝒳)) : ℝ≥0∞ :=
  ⨆ k, ‖∑ i, boolSign (e i) * (g i (p.1 i) k - g i (p.2 i) k)‖ₑ

/-- `swapBySign e` preserves `(⊗ᵢ Pᵢ) ⊗ (⊗ᵢ Pᵢ)` for arbitrary laws `Pᵢ`: it is a coordinatewise
swap under `(∏ 𝒳, ⊗ Pᵢ) × (∏ 𝒳, ⊗ Pᵢ) ≅ (∏ (𝒳 × 𝒳), ⊗ (Pᵢ ⊗ Pᵢ))`. -/
theorem measurePreserving_swapBySign_pi (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    (e : Fin m → Bool) :
    MeasurePreserving (swapBySign e) ((Measure.pi P).prod (Measure.pi P))
      ((Measure.pi P).prod (Measure.pi P)) := by
  have hAm := measurePreserving_arrowProdEquivProdArrow 𝒳 𝒳 (Fin m) P P
  set g : (Fin m → 𝒳 × 𝒳) → (Fin m → 𝒳 × 𝒳) := fun z i =>
    (if e i then id else Prod.swap) (z i)
  have hg : MeasurePreserving g (Measure.pi fun i => (P i).prod (P i))
      (Measure.pi fun i => (P i).prod (P i)) := by
    refine measurePreserving_pi (fun i => (P i).prod (P i)) (fun i => (P i).prod (P i))
      (f := fun i => if e i then id else Prod.swap) fun i => ?_
    by_cases h : e i
    · simp only [h, ite_true]
      exact MeasurePreserving.id _
    · simp only [h]
      exact Measure.measurePreserving_swap
  have hcomp := (hAm.comp hg).comp hAm.symm
  convert hcomp using 1
  ext p i <;> by_cases h : e i <;> simp [swapBySign, g, h,
    MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

omit [MeasurableSpace 𝒳] in
/-- Exchanging coordinates turns the difference of samples into its signed version. -/
theorem indepDiffSup_comp_swapBySign (g : Fin m → 𝒳 → ι → ℝ) (e : Fin m → Bool) :
    indepDiffSup g (fun _ => true) ∘ swapBySign e = indepDiffSup g e := by
  funext p
  simp only [Function.comp_apply, indepDiffSup, swapBySign, boolSign_true, one_mul]
  refine iSup_congr fun k => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : e i <;> simp [h]

/-- First step of the symmetrization (p. 172): for a fixed sample `x`, the centered supremum is
at most the outer expectation over an independent copy `Y` of `sup_k |∑ (gᵢ(xᵢ) − gᵢ(Yᵢ))|`. -/
theorem indepCenteredSup_le_outerLIntegral (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {g : Fin m → 𝒳 → ι → ℝ}
    (hgm : ∀ i k, Measurable fun y => g i y k) (hgi : ∀ i k, Integrable (fun y => g i y k) (P i))
    (x : Fin m → 𝒳) :
    indepCenteredSup P g x ≤
      outerLIntegral (Measure.pi P) (fun y => indepDiffSup g (fun _ => true) (x, y)) := by
  refine iSup_le fun k => ?_
  set Pn := Measure.pi P
  have hint : ∀ i, Integrable (fun y : Fin m → 𝒳 => g i (y i) k) Pn := fun i =>
    ((measurePreserving_eval (μ := P) i).integrable_comp
      (hgm i k).aestronglyMeasurable).2 (hgi i k)
  have heval : ∀ i, ∫ y, g i (y i) k ∂Pn = ∫ y, g i y k ∂P i := fun i => by
    have hmap : Pn.map (fun y : Fin m → 𝒳 => y i) = P i :=
      (measurePreserving_eval (μ := P) i).map_eq
    have := integral_map (μ := Pn) (measurable_pi_apply i).aemeasurable
      (f := fun z => g i z k) (by rw [hmap]; exact (hgm i k).aestronglyMeasurable)
    rw [hmap] at this
    exact this.symm
  have hint' : ∀ i, Integrable (fun y : Fin m → 𝒳 => g i (x i) k - g i (y i) k) Pn := fun i =>
    (integrable_const _).sub (hint i)
  have hkey : ∑ i, (g i (x i) k - ∫ y, g i y k ∂P i) =
      ∫ y, ∑ i, (g i (x i) k - g i (y i) k) ∂Pn := by
    rw [integral_finsetSum _ fun i _ => hint' i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (integrable_const _) (hint i), integral_const, heval i]
    simp
  rw [hkey]
  calc ‖∫ y, ∑ i, (g i (x i) k - g i (y i) k) ∂Pn‖ₑ
      ≤ ∫⁻ y, ‖∑ i, (g i (x i) k - g i (y i) k)‖ₑ ∂Pn := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, indepDiffSup g (fun _ => true) (x, y) ∂Pn := by
        refine lintegral_mono fun y => le_iSup_of_le k ?_
        simp only [boolSign_true, one_mul]
        exact le_rfl
    _ ≤ _ := lintegral_le_outerLIntegral _ _

/-- **Symmetrization for independent processes** (van der Vaart and Wellner (2023),
Lemma 2.3.6, p. 175, right inequality, with `Φ(x) = x` and `μᵢ = −E Zᵢ`; the i.i.d. analogue is
Lemma 2.3.1, p. 172; the setting is that of §2.3.3 and §2.11, p. 296): for independent
coordinates `x₁, …, x_m` with possibly different laws `P₁, …, P_m` (the product space
`(𝒳^m, ⊗ Pᵢ)`), processes `Zᵢ(k) = gᵢ(xᵢ, k)` indexed by an arbitrary set `ι`, with
`gᵢ(·, k)` measurable and integrable,
`E*‖∑ᵢ (Zᵢ − E Zᵢ)‖_ι ≤ 2 E*‖∑ᵢ εᵢ Zᵢ‖_ι`,
the right side on `(𝒳^m, ⊗ Pᵢ) × ({±1}^m, uniform)`. No measurability of the suprema is needed.
The proof is the book's (an independent copy and sign-swaps); its sign-swap step uses only
that each pair `(xᵢ, yᵢ)` is exchangeable, which holds for non-identical `Pᵢ`. The i.i.d. empirical
case is `outerLIntegral_empiricalSup_le`. -/
theorem outerLIntegral_indepCenteredSup_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {g : Fin m → 𝒳 → ι → ℝ}
    (hgm : ∀ i k, Measurable fun y => g i y k)
    (hgi : ∀ i k, Integrable (fun y => g i y k) (P i)) :
    outerLIntegral (Measure.pi P) (indepCenteredSup P g) ≤
      2 * outerLIntegral ((Measure.pi P).prod (rademacherMeasure m)) (indepSignedSup g) := by
  set Pn := Measure.pi P with hPn
  set ρ := rademacherMeasure m
  set μ₂ := Pn.prod Pn
  set D := indepDiffSup g (fun _ => true)
  set S := indepSignedSup g
  have h1 : outerLIntegral Pn (indepCenteredSup P g) ≤ outerLIntegral μ₂ D :=
    (outerLIntegral_mono fun x => indepCenteredSup_le_outerLIntegral P hgm hgi x).trans
      (outer_outer_le_outerLIntegral_prod D)
  have h2 : ∀ e : Fin m → Bool, outerLIntegral μ₂ D = outerLIntegral μ₂ (indepDiffSup g e) :=
    fun e => by
      rw [← indepDiffSup_comp_swapBySign g e, outerLIntegral_comp_involutive
        (measurePreserving_swapBySign_pi P e) (swapBySign_involutive e)]
  have h3 : outerLIntegral μ₂ D ≤
      outerLIntegral (ρ.prod μ₂) fun q => indepDiffSup g q.1 q.2 := by
    calc outerLIntegral μ₂ D = ∫⁻ e, outerLIntegral μ₂ D ∂ρ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ e, outerLIntegral μ₂ (indepDiffSup g e) ∂ρ := lintegral_congr h2
      _ ≤ outerLIntegral ρ (fun e => outerLIntegral μ₂ (indepDiffSup g e)) :=
          lintegral_le_outerLIntegral _ _
      _ ≤ _ := outer_outer_le_outerLIntegral_prod (fun q => indepDiffSup g q.1 q.2)
  have h4 : ∀ q : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)),
      indepDiffSup g q.1 q.2 ≤ S (q.2.1, q.1) + S (q.2.2, q.1) := by
    rintro ⟨e, x, y⟩
    refine iSup_le fun k => ?_
    calc ‖∑ i, boolSign (e i) * (g i (x i) k - g i (y i) k)‖ₑ
        = ‖∑ i, boolSign (e i) * g i (x i) k - ∑ i, boolSign (e i) * g i (y i) k‖ₑ := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          simp only [mul_sub]
      _ ≤ ‖∑ i, boolSign (e i) * g i (x i) k‖ₑ + ‖∑ i, boolSign (e i) * g i (y i) k‖ₑ :=
          eNorm_sub_le
      _ ≤ S (x, e) + S (y, e) := add_le_add (le_iSup_of_le k le_rfl) (le_iSup_of_le k le_rfl)
  set E₁ : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) ≃ᵐ
      ((Fin m → 𝒳) × (Fin m → Bool)) × (Fin m → 𝒳) :=
    MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)) with hE₁
  have hE₁ : MeasurePreserving E₁ (ρ.prod μ₂) ((Pn.prod ρ).prod Pn) :=
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id Pn))).comp
      (measurePreserving_prodAssoc ρ Pn Pn).symm
  set E₀ : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) ≃ᵐ
      (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm with hE₀
  have hE₀ : MeasurePreserving E₀ (ρ.prod μ₂) (ρ.prod μ₂) :=
    (MeasurePreserving.id ρ).prod Measure.measurePreserving_swap
  have hX : outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1)) =
      outerLIntegral (Pn.prod ρ) S := by
    have : (fun q : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) => S (q.2.1, q.1)) =
        (S ∘ Prod.fst) ∘ E₁ := by
      funext q
      rfl
    rw [this, outerLIntegral_comp_measurableEquiv E₁ hE₁, outerLIntegral_comp_fst]
  have hY : outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.2, q.1)) =
      outerLIntegral (Pn.prod ρ) S := by
    have : (fun q : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) => S (q.2.2, q.1)) =
        (fun q => S (q.2.1, q.1)) ∘ E₀ := by
      funext q
      rfl
    rw [this, outerLIntegral_comp_measurableEquiv E₀ hE₀, hX]
  calc outerLIntegral Pn (indepCenteredSup P g) ≤ outerLIntegral μ₂ D := h1
    _ ≤ outerLIntegral (ρ.prod μ₂) fun q => indepDiffSup g q.1 q.2 := h3
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1) + S (q.2.2, q.1)) :=
        outerLIntegral_mono h4
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1)) +
          outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.2, q.1)) := outerLIntegral_add_le _ _
    _ = 2 * outerLIntegral (Pn.prod ρ) S := by rw [hX, hY, two_mul]

end Symmetrization

/-! ### Packing numbers of Lipschitz images -/

section Lipschitz

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- If `v` is `L`-Lipschitz and `L ε' ≤ ε`, then `D(ε, v(A)) ≤ D(ε', A)`: preimages of an
`ε`-separated subset of `v(A)` are `ε'`-separated. -/
theorem packingNumber_image_le_of_lipschitz {v : X → Y} {L ε ε' : ℝ≥0}
    (hv : ∀ s t, edist (v s) (v t) ≤ L * edist s t) (hε : L * ε' ≤ ε) (A : Set X) :
    Metric.packingNumber ε (v '' A) ≤ Metric.packingNumber ε' A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  have : Nonempty X := ⟨a₀⟩
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
  set φ := Function.invFunOn v A
  have hφ : ∀ c ∈ C, φ c ∈ A ∧ v (φ c) = c := fun c hc => by
    have : ∃ a ∈ A, v a = c := hC hc
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hinj : InjOn φ C := fun c hc d hd hcd => by rw [← (hφ c hc).2, ← (hφ d hd).2, hcd]
  rw [← hinj.encard_image]
  refine le_iSup_of_le (φ '' C) (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro _ ⟨c, hc, rfl⟩
    exact (hφ c hc).1
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    have hcd : c ≠ d := fun h => hne (h ▸ rfl)
    have h1 := hsep hc hd hcd
    rw [← (hφ c hc).2, ← (hφ d hd).2] at h1
    by_contra hle
    push Not at hle
    have : edist (v (φ c)) (v (φ d)) ≤ ε :=
      calc edist (v (φ c)) (v (φ d)) ≤ L * edist (φ c) (φ d) := hv _ _
        _ ≤ L * ε' := by gcongr
        _ ≤ ε := by exact_mod_cast hε
    exact absurd h1 (not_lt.2 this)

/-- **Entropy integrals of Lipschitz images**: if `v` is `L`-Lipschitz with `L > 0`, then
`∫₀^{L δ} ψ₂⁻¹(D(ε, v(A))) dε ≤ L ∫₀^δ ψ₂⁻¹(D(u, A)) du` (change of variables `ε = L u`). -/
theorem coveringIntegral_image_le_of_lipschitz {v : X → Y} {L : ℝ≥0} (hL : 0 < L)
    (hv : ∀ s t, edist (v s) (v t) ≤ L * edist s t) (A : Set X) (δ : ℝ≥0) :
    coveringIntegral (psiExp 2) (v '' A) (L * δ) ≤ L * coveringIntegral (psiExp 2) A δ := by
  unfold coveringIntegral
  have hc : (0 : ℝ) < L := hL
  rw [NNReal.coe_mul, setLIntegral_Ioc_mul_left hc, ENNReal.ofReal_coe_nnreal]
  gcongr with u
  refine youngInv_mono _ ?_
  have hle : L * u.toNNReal ≤ ((L : ℝ) * u).toNNReal := by
    rw [Real.toNNReal_mul L.coe_nonneg, Real.toNNReal_coe]
  exact_mod_cast packingNumber_image_le_of_lipschitz hv hle A

end Lipschitz

/-! ### The random entropy bound at a fixed sample -/

section RandomEntropy

variable {T : Type*} [PseudoMetricSpace T]

/-- The vector `(Z₁(x₁, t), …, Z_m(x_m, t)) ∈ ℝ^m` of the values of the processes at `t` for the
sample `x`. The Euclidean distance between `pathVec Z x s` and `pathVec Z x t` is the random
semimetric `d_n(s, t) = (∑ᵢ (Zᵢ(s) − Zᵢ(t))²)^{1/2}` of §2.11.1 (p. 297), so packing numbers of
the range of `pathVec Z x` are the packing numbers `D(ε, T, d_n)`. -/
noncomputable def pathVec {𝒳 : Type*} {m : ℕ} (Z : Fin m → 𝒳 → T → ℝ) (x : Fin m → 𝒳)
    (t : T) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => Z i (x i) t

/-- The increments `Zᵢ(s) − Zᵢ(t)` indexed by the pairs with `ρ(s, t) < δ`. -/
def closePairIncr {𝒳 : Type*} {m : ℕ} (Z : Fin m → 𝒳 → T → ℝ) (δ : ℝ) :
    Fin m → 𝒳 → {p : T × T // dist p.1 p.2 < δ} → ℝ :=
  fun i y p => Z i y p.1.1 - Z i y p.1.2

/-- **The random entropy modulus** `inf_θ ∫₀^θ ψ₂⁻¹(D(ε, T, d)) dε`, the infimum over the radii
`θ > 0` with `d(s, t) ≤ θ` whenever `ρ(s, t) < δ`, where `d(s, t) = ‖v s − v t‖` and the packing
numbers are those of the range of `v`. For `v = pathVec Z x` it combines the two random
quantities of the proof of Theorem 2.11.1 (pp. 297–298): the entropy integral for `d_n` and the
radius `θ_n = sup_{ρ(s,t) < δ} d_n(s, t)`. (The library's convention for entropy integrals:
packing numbers and `ψ₂⁻¹(m) = √(log(1 + m))`.) -/
noncomputable def entropyModulus {m : ℕ} (v : T → EuclideanSpace ℝ (Fin m)) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (θ : ℝ≥0) (_ : 0 < θ) (_ : ∀ s t, dist s t < δ → edist (v s) (v t) ≤ θ),
    coveringIntegral (psiExp 2) (range v) θ

/-- A universal constant for the Rademacher increment bound (Corollary 2.2.9 for the Rademacher
process, `exists_lintegral_rademacher_increment_le`), enlarged by `1` so that it is positive. Its
value is not computed. -/
noncomputable def incrementRademacherConst : ℝ≥0 :=
  Classical.choose exists_lintegral_rademacher_increment_le + 1

theorem incrementRademacherConst_pos : 0 < incrementRademacherConst :=
  add_pos_of_nonneg_of_pos zero_le one_pos

/-- **The conditional chaining step of Theorem 2.11.1** (p. 297): for fixed values `v(t) ∈ ℝ^m`
of the processes, the Rademacher modulus over the pairs with `ρ(s, t) < δ` is bounded by the
random entropy modulus:
`E_ε sup_{ρ(s,t) < δ} |∑ εᵢ (vᵢ(s) − vᵢ(t))| ≤ K · entropyModulus v δ`
(Hoeffding's inequality and Corollary 2.2.9). `K` is universal. -/
theorem lintegral_closePairSup_le_entropyModulus {m : ℕ} (v : T → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) :
    ∫⁻ e, ⨆ p : {p : T × T // dist p.1 p.2 < δ},
        ‖∑ i, boolSign (e i) * (v p.1.1 i - v p.1.2 i)‖ₑ ∂(rademacherMeasure m) ≤
      incrementRademacherConst * entropyModulus v δ := by
  have hK := Classical.choose_spec exists_lintegral_rademacher_increment_le
  have hK0 : (incrementRademacherConst : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast incrementRademacherConst_pos.ne'
  unfold entropyModulus
  simp_rw [ENNReal.mul_iInf_of_ne hK0 ENNReal.coe_ne_top]
  refine le_iInf fun θ => le_iInf fun hθ => le_iInf fun hadm => ?_
  refine (lintegral_mono fun e => ?_).trans ((hK m (range v) θ hθ).trans ?_)
  · refine iSup_le fun p => ?_
    exact le_iSup₂_of_le (v p.1.1) ⟨_, rfl⟩ (le_iSup₂_of_le (v p.1.2) ⟨_, rfl⟩
      (le_iSup_of_le (hadm _ _ p.2) le_rfl))
  · gcongr
    unfold incrementRademacherConst
    exact_mod_cast le_self_add

/-- **Theorem 2.11.1, the expectation bound at a fixed `m`** (pp. 297–298): for independent
processes `Zᵢ(t) = Zᵢ(xᵢ, t)` on `(𝒳^m, ⊗ Pᵢ)` with `Zᵢ(·, t)` measurable and integrable, and with
the book's measurability hypothesis (p. 296: for every sign vector `e`, the map
`x ↦ sup_{ρ(s,t) < δ} |∑ eᵢ (Zᵢ(s) − Zᵢ(t))|` is measurable),
`E* sup_{ρ(s,t) < δ} |∑ᵢ (Zᵢ°(s) − Zᵢ°(t))| ≤ 2K E* entropyModulus(Z(x), δ)`,
`Zᵢ° = Zᵢ − E Zᵢ`. Only sign vectors in `{±1}^m` are used. Since the sign space is finite,
measurability of these maps for the completion of `⊗ Pᵢ` (as the book allows) would suffice;
that variant is not formalized. -/
theorem outerLIntegral_closePairSup_le {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : Fin m → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] (Z : Fin m → 𝒳 → T → ℝ)
    (hZm : ∀ i t, Measurable fun y => Z i y t)
    (hZi : ∀ i t, Integrable (fun y => Z i y t) (P i)) (δ : ℝ)
    (hmeas : ∀ e : Fin m → Bool,
      Measurable fun x => indepSignedSup (closePairIncr Z δ) (x, e)) :
    outerLIntegral (Measure.pi P) (indepCenteredSup P (closePairIncr Z δ)) ≤
      2 * incrementRademacherConst *
        outerLIntegral (Measure.pi P) (fun x => entropyModulus (pathVec Z x) δ) := by
  set g := closePairIncr Z δ
  have hgm : ∀ i k, Measurable fun y => g i y k := fun i k =>
    (hZm i k.1.1).sub (hZm i k.1.2)
  have hgi : ∀ i k, Integrable (fun y => g i y k) (P i) := fun i k =>
    (hZi i k.1.1).sub (hZi i k.1.2)
  have hS : Measurable (indepSignedSup g) := measurable_from_prod_countable_left hmeas
  have hcond : ∀ x, ∫⁻ e, indepSignedSup g (x, e) ∂(rademacherMeasure m) ≤
      incrementRademacherConst * entropyModulus (pathVec Z x) δ := fun x =>
    lintegral_closePairSup_le_entropyModulus (pathVec Z x) δ
  calc outerLIntegral (Measure.pi P) (indepCenteredSup P g)
      ≤ 2 * outerLIntegral ((Measure.pi P).prod (rademacherMeasure m)) (indepSignedSup g) :=
        outerLIntegral_indepCenteredSup_le P hgm hgi
    _ = 2 * ∫⁻ x, ∫⁻ e, indepSignedSup g (x, e) ∂(rademacherMeasure m) ∂(Measure.pi P) := by
        rw [outerLIntegral_of_measurable hS, lintegral_prod _ hS.aemeasurable]
    _ ≤ 2 * ∫⁻ x, incrementRademacherConst * entropyModulus (pathVec Z x) δ
          ∂(Measure.pi P) := by
        gcongr with x
        exact hcond x
    _ ≤ 2 * outerLIntegral (Measure.pi P)
          (fun x => incrementRademacherConst * entropyModulus (pathVec Z x) δ) := by
        gcongr
        exact lintegral_le_outerLIntegral _ _
    _ ≤ 2 * (incrementRademacherConst *
          outerLIntegral (Measure.pi P) (fun x => entropyModulus (pathVec Z x) δ)) := by
        gcongr
        exact outerLIntegral_const_mul_le _ _
    _ = _ := by ring

end RandomEntropy

/-! ### Small entropy integrals -/

/-- A finite covering integral is small near zero: if `∫₀^{δ₀} ψ⁻¹(D(ε, A)) dε < ∞` with
`δ₀ > 0`, then for every `η > 0` there is `δ ∈ (0, δ₀]` with `∫₀^δ ψ⁻¹(D(ε, A)) dε ≤ η`. -/
theorem exists_coveringIntegral_le {X : Type*} [PseudoEMetricSpace X] {ψ : ℝ → ℝ} {A : Set X}
    {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (h : coveringIntegral ψ A δ₀ ≠ ⊤) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ δ₀ ∧ coveringIntegral ψ A δ ≤ η := by
  set f : ℝ → ℝ≥0∞ := fun ε => youngInv ψ (Metric.packingNumber ε.toNNReal A)
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) δ₀)
  obtain ⟨r, hr0, hr⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := μ) (f := f) h hη
  obtain ⟨q, hq0, hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr0
  have hq0' : 0 < q := by exact_mod_cast hq0
  refine ⟨min δ₀ q, lt_min hδ₀ hq0', min_le_left _ _,
    (hr (Ioc 0 (min δ₀ q : ℝ≥0)) ?_).le.trans' (le_of_eq ?_)⟩
  · calc μ (Ioc 0 (min δ₀ q : ℝ≥0)) ≤ volume (Ioc (0 : ℝ) (min δ₀ q : ℝ≥0)) :=
          Measure.restrict_apply_le _ _
      _ = (min δ₀ q : ℝ≥0) := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
      _ ≤ q := by exact_mod_cast min_le_right _ _
      _ < r := hqr
  · unfold coveringIntegral
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2]
    exact Ioc_subset_Ioc_right (by exact_mod_cast min_le_left _ _)

/-- **A finite entropy integral forces total boundedness**: if
`∫₀^{δ₀} ψ⁻¹(D(ε, A)) dε < ∞` with `δ₀ > 0` and `ψ⁻¹(∞) = ∞`, then `A` is totally bounded. If
`D(u, A) = ∞` for some `u ∈ (0, δ₀]`, the antitone packing numbers would make the integrand
infinite on `(0, u]`; so `D(u, A) < ∞` for small `u > 0`, and a maximal `u`-separated set is a
finite `u`-cover. -/
theorem totallyBounded_of_coveringIntegral_ne_top {X : Type*} [PseudoEMetricSpace X]
    {ψ : ℝ → ℝ} {A : Set X} {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (h : coveringIntegral ψ A δ₀ ≠ ⊤) :
    TotallyBounded A := by
  have hfin : ∀ u : ℝ≥0, 0 < u → u ≤ δ₀ → Metric.packingNumber u A ≠ ⊤ := by
    intro u hu huδ hD
    refine h (eq_top_iff.2 ?_)
    have hu' : (0 : ℝ) < u := hu
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioc (0 : ℝ) u, (⊤ : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.top_mul]
          exact (ENNReal.ofReal_pos.2 hu').ne'
      _ ≤ ∫⁻ v in Ioc (0 : ℝ) u, youngInv ψ (Metric.packingNumber v.toNNReal A) := by
          refine setLIntegral_mono' measurableSet_Ioc fun v hv => ?_
          have hle : v.toNNReal ≤ u := by
            rw [Real.toNNReal_le_iff_le_coe]; exact hv.2
          have := packingNumber_anti (A := A) hle
          rw [hD, top_le_iff] at this
          rw [this]
          simp
      _ ≤ coveringIntegral ψ A δ₀ :=
          lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast huδ))
  refine EMetric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨q, hq0, hqε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hq0' : 0 < q := by exact_mod_cast hq0
  set u : ℝ≥0 := min q δ₀
  have hu : 0 < u := lt_min hq0' hδ₀
  have hD := hfin u hu (min_le_right _ _)
  refine ⟨Metric.maximalSeparatedSet u A, ?_, fun x hx => ?_⟩
  · have := Metric.encard_maximalSeparatedSet hD
    exact Set.finite_of_encard_eq_coe (this.trans (ENat.natCast_toNat hD).symm)
  · obtain ⟨y, hy, hxy⟩ := Metric.isCover_maximalSeparatedSet hD hx
    refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
    have hxy' : edist x y ≤ u := hxy
    exact Metric.mem_eball.2 (lt_of_le_of_lt hxy' (lt_of_le_of_lt (by
      exact_mod_cast min_le_left q δ₀) hqε))

/-! ### Asymptotic equicontinuity of sums of independent processes -/

section Array

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- The event of the asymptotic equicontinuity condition lies in a level set of the centered
pair supremum. -/
theorem setOf_dist_lt_subset_indepCenteredSup {𝒳' : Type*} [MeasurableSpace 𝒳'] {k : ℕ}
    (Q : Fin k → Measure 𝒳') (W : Fin k → 𝒳' → T → ℝ)
    (hWi : ∀ i t, Integrable (fun y => W i y t) (Q i)) (Y : (Fin k → 𝒳') → LInf T)
    (hY : ∀ x t, Y x t = ∑ i, (W i (x i) t - ∫ y, W i y t ∂Q i)) (δ : ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    {x | ∃ s t, dist s t < δ ∧ ε < |Y x s - Y x t|} ⊆
      {x | ENNReal.ofReal ε < indepCenteredSup Q (closePairIncr W δ) x} := by
  rintro x ⟨s, t, hst, hε⟩
  simp only [mem_ofPred_eq, indepCenteredSup]
  refine lt_of_lt_of_le ?_ (le_iSup_of_le (⟨(s, t), hst⟩ : {p : T × T // dist p.1 p.2 < δ}) le_rfl)
  have hsum : ∑ i, (closePairIncr W δ i (x i) ⟨(s, t), hst⟩ -
      ∫ y, closePairIncr W δ i y ⟨(s, t), hst⟩ ∂Q i) = Y x s - Y x t := by
    simp only [closePairIncr, hY]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (hWi i s) (hWi i t)]
    ring
  rw [hsum, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hε, hε0.trans_lt hε⟩

/-- **Theorem 2.11.1, asymptotic equicontinuity, in mean form** (van der Vaart and Wellner
(2023), p. 297). For each `n`, let `Z_{n1}, …, Z_{n m_n}` be independent processes indexed by a
semimetric space `(T, ρ)`, `Z_{ni}(t) = Z n i (x_i, t)` on the product space
`(𝒳ₙ^{m_n}, ⊗ P_{ni})` (the book's convention, p. 296), with `Z_{ni}(·, t)` measurable and
integrable, and let `Xₙ ∈ ℓ^∞(T)` be the centered sum `∑ᵢ (Z_{ni} − E Z_{ni})`. Assume the book's
measurability hypothesis (p. 296, sign vectors in `{±1}^{m_n}`) and the random entropy condition
in mean:
for every `η > 0` there is `δ > 0` with `E* entropyModulus(Zₙ(x), δ) ≤ η` eventually.
Then `Xₙ` is asymptotically uniformly `ρ`-equicontinuous in probability.

The book's hypotheses are different: the Lindeberg condition on norms, `L₂`-continuity of the
increments, and the entropy condition (2.11.2) in outer probability. It derives the convergence
in probability of the random radius `θₙ = sup_{ρ<δₙ} dₙ` (through Hoffmann-Jørgensen's
inequality) and then argues conditionally, as here. The mean condition here contains both the
entropy integral and `θₙ`. It needs neither the Lindeberg condition nor any moment beyond
integrability. It is not shown here to follow from the book's hypotheses. The in-probability
version is `asymptoticallyEquicontinuous_of_randomEntropy` in
`EmpiricalProcess.Donsker.IndependentProcessesCLT` (with `θₙ → 0` assumed). The proof uses
symmetrization (`outerLIntegral_indepCenteredSup_le`), the conditional chaining bound
(`lintegral_closePairSup_le_entropyModulus`), and Markov's inequality for outer probabilities. -/
theorem asymptoticallyEquicontinuous_of_entropyModulus
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZi : ∀ n i t, Integrable (fun y => Z n i y t) (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (hent : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (Measure.pi (P n)) (fun x => entropyModulus (pathVec (Z n) x) δ) ≤
        ENNReal.ofReal η) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop := by
  intro ε η hε hη
  set K : ℝ := 2 * (incrementRademacherConst : ℝ) with hKdef
  have hK : 0 < K := by
    have := incrementRademacherConst_pos
    rw [hKdef]
    positivity
  obtain ⟨δ, hδ, hev⟩ := hent (η * ε / (2 * K)) (by positivity)
  refine ⟨δ, hδ, lt_of_le_of_lt (limsup_le_of_le (h := ?_) (a := ENNReal.ofReal (η / 2)))
    ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))⟩
  filter_upwards [hev] with n hn
  have hεne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  calc Measure.pi (P n) {x | ∃ s t, dist s t < δ ∧ ε < |X n x s - X n x t|}
      ≤ Measure.pi (P n)
          {x | ENNReal.ofReal ε < indepCenteredSup (P n) (closePairIncr (Z n) δ) x} :=
        measure_mono
          (setOf_dist_lt_subset_indepCenteredSup (P n) (Z n) (hZi n) (X n) (hX n) δ hε.le)
    _ ≤ outerLIntegral (Measure.pi (P n)) (indepCenteredSup (P n) (closePairIncr (Z n) δ)) /
          ENNReal.ofReal ε :=
        measure_lt_le_outerLIntegral_div _ _ hεne ENNReal.ofReal_ne_top
    _ ≤ (2 * incrementRademacherConst * ENNReal.ofReal (η * ε / (2 * K))) /
          ENNReal.ofReal ε := by
        gcongr
        exact (outerLIntegral_closePairSup_le (P n) (Z n) (hZm n) (hZi n) δ (hmeas n δ hδ)).trans
          (by gcongr)
    _ = ENNReal.ofReal (η / 2) := by
        have h2 : (2 : ℝ≥0∞) * incrementRademacherConst = ENNReal.ofReal K := by
          rw [hKdef, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_coe_nnreal]
        rw [h2, ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_div_of_pos hε]
        congr 1
        field_simp

/-- The sample-vector map of processes with `|Zᵢ(s) − Zᵢ(t)| ≤ Mᵢ ρ(s, t)` is Lipschitz with
constant `(∑ᵢ Mᵢ²)^{1/2}` into `ℝ^m`. -/
theorem dist_pathVec_le {𝒳' : Type*} {k : ℕ} {W : Fin k → 𝒳' → T → ℝ} {M : Fin k → 𝒳' → ℝ}
    (hM : ∀ i y s t, |W i y s - W i y t| ≤ M i y * dist s t) (x : Fin k → 𝒳') (s t : T) :
    dist (pathVec W x s) (pathVec W x t) ≤ √(∑ i, M i (x i) ^ 2) * dist s t := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i, dist (pathVec W x s i) (pathVec W x t i) ^ 2 ≤
      (∑ i, M i (x i) ^ 2) * dist s t ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    show dist (W i (x i) s) (W i (x i) t) ^ 2 ≤ M i (x i) ^ 2 * dist s t ^ 2
    rw [Real.dist_eq, ← mul_pow]
    exact sq_le_sq.2 (by rw [abs_abs]; exact (hM i (x i) s t).trans (le_abs_self _))
  refine (Real.sqrt_le_sqrt hsum).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), Real.sqrt_sq dist_nonneg]

/-- **The random entropy modulus of Lipschitz processes** (the step from Theorem 2.11.1 to
Example 2.11.13, p. 304): if `|Zᵢ(s) − Zᵢ(t)| ≤ Mᵢ ρ(s, t)`, then with `L = (∑ᵢ Mᵢ²)^{1/2}`,
`entropyModulus(Z(x), δ) ≤ (L + 1) ∫₀^δ ψ₂⁻¹(D(ε, T, ρ)) dε`.
(The `+ 1` makes the Lipschitz constant positive; it costs nothing in the limit theorems.) -/
theorem entropyModulus_pathVec_le {𝒳' : Type*} {k : ℕ} {W : Fin k → 𝒳' → T → ℝ}
    {M : Fin k → 𝒳' → ℝ} (hM : ∀ i y s t, |W i y s - W i y t| ≤ M i y * dist s t)
    (x : Fin k → 𝒳') {δ : ℝ≥0} (hδ : 0 < δ) :
    entropyModulus (pathVec W x) δ ≤
      ENNReal.ofReal (√(∑ i, M i (x i) ^ 2) + 1) *
        coveringIntegral (psiExp 2) (univ : Set T) δ := by
  set L : ℝ≥0 := (√(∑ i, M i (x i) ^ 2)).toNNReal + 1 with hLdef
  have hL : 0 < L := add_pos_of_nonneg_of_pos zero_le one_pos
  have hLr : ENNReal.ofReal (√(∑ i, M i (x i) ^ 2) + 1) = L := by
    rw [hLdef, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_add,
      Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_one]
  have hlip : ∀ s t, edist (pathVec W x s) (pathVec W x t) ≤ L * edist s t := fun s t => by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ((dist_pathVec_le hM x s t).trans ?_)
    have hLc : (L : ℝ) = √(∑ i, M i (x i) ^ 2) + 1 := by
      rw [hLdef, NNReal.coe_add, Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_one]
    rw [hLc]
    nlinarith [dist_nonneg (x := s) (y := t)]
  rw [hLr]
  refine iInf_le_of_le (L * δ) (iInf_le_of_le (mul_pos hL hδ) (iInf_le_of_le ?_ ?_))
  · intro s t hst
    calc edist (pathVec W x s) (pathVec W x t) ≤ L * edist s t := hlip s t
      _ ≤ L * δ := by
          gcongr
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hst.le
      _ = ((L * δ : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  · rw [← image_univ]
    exact coveringIntegral_image_le_of_lipschitz hL hlip univ δ

/-- **The Jain–Marcus equicontinuity** (van der Vaart and Wellner (2023), Example 2.11.13,
p. 304), in mean form. Let `Z_{ni}` be independent processes with
`|Z_{ni}(s) − Z_{ni}(t)| ≤ M_{ni} ρ(s, t)` for random variables `M_{ni} = M n i (xᵢ)`, assume
`limsup E*(∑ᵢ M_{ni}²)^{1/2} < ∞` and `∫₀^{δ₀} ψ₂⁻¹(D(ε, T, ρ)) dε < ∞` for some `δ₀ > 0`, with
the measurability and integrability conditions of `asymptoticallyEquicontinuous_of_entropyModulus`.
Then the centered sums are asymptotically uniformly `ρ`-equicontinuous in probability.

The book assumes `∑ᵢ E M_{ni}² = O(1)`. By Jensen's inequality this implies the condition here
(`outerLIntegral_sqrt_sum_sq_le`). The book also assumes the Lindeberg condition on the norms
`‖Z_{ni}‖_T`, which it needs only for the marginal central limit theorem, and
`∫₀^∞ √(log N(ε, T, ρ)) dε < ∞` (library form: packing numbers, `√(log(1 + D))`, integral up to
some `δ₀ > 0`). The book derives the example from Theorems 2.11.9 and 2.11.11. The proof here
goes through Theorem 2.11.1 instead, by symmetrization and the conditional chaining bound, since
`dₙ ≤ (∑ᵢ M_{ni}²)^{1/2} ρ` (`entropyModulus_pathVec_le`). -/
theorem asymptoticallyEquicontinuous_of_lipschitz
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZi : ∀ n i t, Integrable (fun y => Z n i y t) (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (M : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hMC : ∀ᶠ n in atTop, outerLIntegral (Measure.pi (P n))
      (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) ≤ C)
    {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (hJ : coveringIntegral (psiExp 2) (univ : Set T) δ₀ ≠ ⊤) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop := by
  refine asymptoticallyEquicontinuous_of_entropyModulus hZm hZi hX hmeas fun η hη => ?_
  have hC1 : C + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩
  have hC1' : C + 1 ≠ 0 := by simp
  obtain ⟨δ, hδ, -, hJδ⟩ := exists_coveringIntegral_le hδ₀ hJ
    (η := ENNReal.ofReal η / (C + 1)) (ENNReal.div_pos (ENNReal.ofReal_pos.2 hη).ne' hC1).ne'
  refine ⟨δ, by exact_mod_cast hδ, ?_⟩
  filter_upwards [hMC] with n hn
  set J := coveringIntegral (psiExp 2) (univ : Set T) δ
  calc outerLIntegral (Measure.pi (P n)) (fun x => entropyModulus (pathVec (Z n) x) (δ : ℝ))
      ≤ outerLIntegral (Measure.pi (P n))
          (fun x => J * ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2) + 1)) :=
        outerLIntegral_mono fun x => (entropyModulus_pathVec_le (hM n) x hδ).trans_eq (mul_comm _ _)
    _ ≤ J * outerLIntegral (Measure.pi (P n))
          (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2)) + 1) := by
        refine (outerLIntegral_const_mul_le _ _).trans_eq' ?_
        congr 1
        funext x
        rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) zero_le_one, ENNReal.ofReal_one]
    _ ≤ J * (C + 1) := by
        gcongr
        refine (outerLIntegral_add_le _ _).trans (add_le_add hn ?_)
        rw [outerLIntegral_of_measurable measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal η / (C + 1) * (C + 1) := by gcongr
    _ = ENNReal.ofReal η := ENNReal.div_mul_cancel hC1' hC1

end Array

/-! ### From equicontinuity to weak convergence -/

section Assembly

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- Weak convergence of the one-dimensional marginal `Xα(t)` (as a vector in `ℝ¹`) makes the
coordinate `Xα(t)` asymptotically tight in `ℝ` (Lemma 1.3.8 (ii) and Lemma 1.3.2). -/
theorem asymptoticallyTight_apply_of_weakConv [l.NeBot] (t : T)
    {L : Measure (EuclideanSpace ℝ (Fin 1))}
    (h : WeakConv μ (fun i ω => coordVec ![t] (X i ω)) l L) :
    AsymptoticallyTight μ (fun i ω => X i ω t) l := by
  have := h.isProbabilityMeasure
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := fun v => v 0
  have hg : Continuous g := (PiLp.continuous_apply 2 _ 0)
  have hmap := h.map hg
  exact hmap.asymptoticallyTight_of_isTight (isTight_of_polishSpace _)

/-- **Weak convergence from asymptotic equicontinuity** (Theorems 1.5.4 and 1.5.7, pp. 34–36, in
the form used at the end of the proofs of Theorems 2.11.1, 2.11.9 and 2.11.11). Let `(T, ρ)` be
totally bounded. Let `Xα` in `ℓ^∞(T)` be asymptotically uniformly `ρ`-equicontinuous in
probability, with finite-dimensional marginals converging weakly to laws `Lm k c`. Then `Xα`
converges weakly to a tight Borel probability measure `ν` with these marginals, and almost all
paths of `ν` are uniformly `ρ`-continuous (Addendum 1.5.8). Coordinate tightness, needed for
Theorem 1.5.7, comes from the one-dimensional marginals. -/
theorem exists_weakConv_of_equicontinuous [PseudoMetricSpace T] [Nonempty T] [l.NeBot]
    (hT : TotallyBounded (univ : Set T)) (heq : AsymptoticallyEquicontinuous μ X l)
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T), WeakConv μ (fun i ω => coordVec c (X i ω)) l (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c)) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hcoord : ∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l := fun t =>
    asymptoticallyTight_apply_of_weakConv t (hmarg 1 ![t])
  have htight := asymptoticallyTight_of_equicontinuous hT hcoord heq
  obtain ⟨ν, hν, htν, hw, hm⟩ := exists_weakConv_of_asymptoticallyTight Lm htight hmarg
  exact ⟨ν, hν, htν, hw, hm, ae_uniformContinuous_of_weakConv hw dist heq⟩

end Assembly

/-! ### Measurability for Lipschitz processes on a separable index set -/

section Separable

variable {T : Type*} [PseudoMetricSpace T]

/-- **The measurability hypothesis holds for Lipschitz processes on a separable index set**:
if `|Zᵢ(y, s) − Zᵢ(y, t)| ≤ Mᵢ(y) ρ(s, t)`, `Zᵢ(·, t)` is measurable for every `t` and `(T, ρ)` is
separable, then `x ↦ sup_{ρ(s,t) < δ} |∑ eᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))|` is measurable for every
sign vector `e`. The paths are continuous, so the supremum may be taken over pairs from a
countable dense set. This is the measurability condition of p. 296 for the Jain–Marcus
processes; the book leaves it implicit. -/
theorem measurable_indepSignedSup_of_lipschitz {𝒳' : Type*} [MeasurableSpace 𝒳'] {k : ℕ}
    {W : Fin k → 𝒳' → T → ℝ} (hWm : ∀ i t, Measurable fun y => W i y t)
    {M : Fin k → 𝒳' → ℝ} (hM : ∀ i y s t, |W i y s - W i y t| ≤ M i y * dist s t)
    (hsep : TopologicalSpace.IsSeparable (univ : Set T)) (δ : ℝ) (e : Fin k → Bool) :
    Measurable fun x => indepSignedSup (closePairIncr W δ) (x, e) := by
  obtain ⟨D, hDc, hD⟩ := hsep
  set g : (Fin k → 𝒳') → T → T → ℝ := fun x s t =>
    ∑ i, boolSign (e i) * (W i (x i) s - W i (x i) t) with hg
  set F : (Fin k → 𝒳') → ℝ≥0∞ := fun x =>
    ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : dist s t < δ), ‖g x s t‖ₑ with hF
  have hFm : Measurable F := by
    refine Measurable.biSup _ hDc fun s _ => Measurable.biSup _ hDc fun t _ =>
      Measurable.iSup_Prop _ ?_
    refine (Finset.measurable_sum _ fun i _ => ?_).eNorm
    exact (((hWm i s).comp (measurable_pi_apply i)).sub
      ((hWm i t).comp (measurable_pi_apply i))).const_mul _
  -- the increments of `g x` are controlled by `c = ∑ |Mᵢ(xᵢ)|`
  have hinc : ∀ x s t s' t', |g x s t - g x s' t'| ≤
      (∑ i, |M i (x i)|) * (dist s s' + dist t t') := by
    intro x s t s' t'
    simp only [hg]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := hM i (x i) s s'
    have h2 := hM i (x i) t t'
    have hb : |boolSign (e i)| = 1 := by cases e i <;> simp [boolSign]
    rw [← mul_sub, abs_mul, hb, one_mul]
    calc |W i (x i) s - W i (x i) t - (W i (x i) s' - W i (x i) t')|
        ≤ |W i (x i) s - W i (x i) s'| + |W i (x i) t - W i (x i) t'| := by
          rw [show W i (x i) s - W i (x i) t - (W i (x i) s' - W i (x i) t') =
            (W i (x i) s - W i (x i) s') - (W i (x i) t - W i (x i) t') by ring]
          exact abs_sub _ _
      _ ≤ M i (x i) * dist s s' + M i (x i) * dist t t' := add_le_add h1 h2
      _ ≤ |M i (x i)| * dist s s' + |M i (x i)| * dist t t' := by
          gcongr <;> exact le_abs_self _
      _ = |M i (x i)| * (dist s s' + dist t t') := by ring
  have heq : (fun x => indepSignedSup (closePairIncr W δ) (x, e)) = F := by
    funext x
    refine le_antisymm ?_ ?_
    · refine iSup_le fun p => ?_
      obtain ⟨⟨s, t⟩, hst⟩ := p
      set c : ℝ := ∑ i, |M i (x i)| with hc
      have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => abs_nonneg _
      refine ENNReal.le_of_forall_pos_le_add fun τ hτ _ => ?_
      have hgap : 0 < δ - dist s t := sub_pos.2 hst
      set r : ℝ := min ((δ - dist s t) / 3) (τ / (2 * (c + 1))) with hr
      have hr0 : 0 < r := lt_min (by positivity) (by positivity)
      obtain ⟨s', hs'D, hss'⟩ := Metric.mem_closure_iff.1 (hD (mem_univ s)) r hr0
      obtain ⟨t', ht'D, htt'⟩ := Metric.mem_closure_iff.1 (hD (mem_univ t)) r hr0
      have hs't' : dist s' t' < δ := by
        have := dist_triangle4 s' s t t'
        rw [dist_comm s' s] at this
        have : r ≤ (δ - dist s t) / 3 := min_le_left _ _
        linarith
      have hval : ‖g x s' t'‖ₑ ≤ F x :=
        le_iSup₂_of_le s' hs'D (le_iSup₂_of_le t' ht'D (le_iSup_of_le hs't' le_rfl))
      have hcr : c * (dist s s' + dist t t') ≤ τ := by
        have h2r : dist s s' + dist t t' ≤ 2 * r := by linarith
        have hrτ : r ≤ τ / (2 * (c + 1)) := min_le_right _ _
        calc c * (dist s s' + dist t t') ≤ (c + 1) * (2 * r) := by
              gcongr
              · linarith
          _ ≤ (c + 1) * (2 * (τ / (2 * (c + 1)))) := by gcongr
          _ = τ := by field_simp
      show ‖∑ i, boolSign (e i) * closePairIncr W δ i (x i) ⟨(s, t), hst⟩‖ₑ ≤ F x + τ
      have hgst : ∑ i, boolSign (e i) * closePairIncr W δ i (x i) ⟨(s, t), hst⟩ = g x s t := rfl
      rw [hgst, ← ofReal_norm, Real.norm_eq_abs]
      calc ENNReal.ofReal |g x s t| ≤ ENNReal.ofReal (|g x s' t'| + τ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := hinc x s t s' t'
            have := abs_sub_abs_le_abs_sub (g x s t) (g x s' t')
            linarith
        _ = ‖g x s' t'‖ₑ + τ := by
            rw [ENNReal.ofReal_add (abs_nonneg _) τ.coe_nonneg, ← Real.norm_eq_abs, ofReal_norm,
              ENNReal.ofReal_coe_nnreal]
        _ ≤ F x + τ := by gcongr
    · refine iSup₂_le fun s _ => iSup₂_le fun t _ => iSup_le fun hst => ?_
      exact le_iSup_of_le (⟨(s, t), hst⟩ : {p : T × T // dist p.1 p.2 < δ}) le_rfl
  rw [heq]
  exact hFm

end Separable

/-! ### The Jain–Marcus central limit theorem -/

section JainMarcus

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **Jensen's inequality for the Lipschitz constants**: on `(𝒳^k, ⊗ Pᵢ)`,
`E (∑ᵢ Mᵢ(xᵢ)²)^{1/2} ≤ (∑ᵢ E Mᵢ²)^{1/2}`. Hence the book's condition `∑ᵢ E M_{ni}² = O(1)`
in Example 2.11.13 implies the condition of `asymptoticallyEquicontinuous_of_lipschitz`. -/
theorem outerLIntegral_sqrt_sum_sq_le {𝒳' : Type*} [MeasurableSpace 𝒳'] {k : ℕ}
    (Q : Fin k → Measure 𝒳') [∀ i, IsProbabilityMeasure (Q i)] {M : Fin k → 𝒳' → ℝ}
    (hM : ∀ i, Measurable (M i)) :
    outerLIntegral (Measure.pi Q) (fun x => ENNReal.ofReal (√(∑ i, M i (x i) ^ 2))) ≤
      (∑ i, ∫⁻ y, ENNReal.ofReal (M i y ^ 2) ∂Q i) ^ (1 / 2 : ℝ) := by
  set Y : (Fin k → 𝒳') → ℝ≥0∞ := fun x => ENNReal.ofReal (∑ i, M i (x i) ^ 2)
  have hYm : Measurable Y := ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun i _ => ((hM i).comp (measurable_pi_apply i)).pow_const 2)
  have hsq : (fun x => ENNReal.ofReal (√(∑ i, M i (x i) ^ 2))) =
      fun x => Y x ^ (1 / 2 : ℝ) := by
    funext x
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)]
  have hm : Measurable fun x => Y x ^ (1 / 2 : ℝ) := hYm.pow_const _
  rw [hsq, outerLIntegral_of_measurable hm]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.pi Q) Real.HolderConjugate.two_two
    hm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hH
  have hY2 : ∀ x, (Y x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Y x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [hY2] at hH
  have hint : ∫⁻ x, Y x ∂(Measure.pi Q) = ∑ i, ∫⁻ y, ENNReal.ofReal (M i y ^ 2) ∂Q i := by
    calc ∫⁻ x, Y x ∂(Measure.pi Q)
        = ∫⁻ x, ∑ i, ENNReal.ofReal (M i (x i) ^ 2) ∂(Measure.pi Q) :=
          lintegral_congr fun x => ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
      _ = ∑ i, ∫⁻ x, ENNReal.ofReal (M i (x i) ^ 2) ∂(Measure.pi Q) :=
          lintegral_finsetSum _ fun i _ => ENNReal.measurable_ofReal.comp
            (((hM i).comp (measurable_pi_apply i)).pow_const 2)
      _ = _ := Finset.sum_congr rfl fun i _ =>
          (measurePreserving_eval (μ := Q) i).lintegral_comp
            (f := fun y => ENNReal.ofReal (M i y ^ 2))
            (ENNReal.measurable_ofReal.comp ((hM i).pow_const 2))
  rw [hint] at hH
  convert hH using 1

/-- **Example 2.11.13 (the Jain–Marcus theorem)** (van der Vaart and Wellner (2023), p. 304), in a
general form. Let `Z_{ni}` be independent processes indexed by a semimetric space `(T, ρ)` on
`(𝒳ₙ^{m_n}, ⊗ P_{ni})` with `|Z_{ni}(s) − Z_{ni}(t)| ≤ M_{ni} ρ(s, t)`, with
`limsup E*(∑ᵢ M_{ni}²)^{1/2} < ∞` and `∫₀^{δ₀} ψ₂⁻¹(D(ε, T, ρ)) dε < ∞`, and with `Z_{ni}(·, t)`
measurable and integrable. `T` is then totally bounded
(`totallyBounded_of_coveringIntegral_ne_top`), and the measurability condition of p. 296 holds
automatically (`measurable_indepSignedSup_of_lipschitz`). If the
finite-dimensional marginals of `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` converge weakly, then `Xₙ`
converges weakly in `ℓ^∞(T)` to a tight Borel law with those marginals, and almost all of its
paths are uniformly `ρ`-continuous.

The book derives marginal convergence to a Gaussian limit from the Lindeberg condition on norms
and the convergence of the covariance functions, through the Lindeberg–Feller central limit
theorem. Here marginal convergence is a hypothesis, as in the conclusions of Theorems 2.11.9 and
2.11.11 ("provided it converges marginally"), so that any limit is allowed; with that hypothesis
the Lindeberg condition is not needed. The book's Gaussian form, with the Lindeberg condition, is
`exists_weakConv_of_lipschitz_of_lindeberg`. The book-form
condition `∑ᵢ E M_{ni}² = O(1)` is `exists_weakConv_of_lipschitz_sq`. -/
theorem exists_weakConv_of_lipschitz [Nonempty T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZi : ∀ n i t, Integrable (fun y => Z n i y t) (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (M : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hMC : ∀ᶠ n in atTop, outerLIntegral (Measure.pi (P n))
      (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) ≤ C)
    {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (hJ : coveringIntegral (psiExp 2) (univ : Set T) δ₀ ≠ ⊤)
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T), WeakConv (fun n => Measure.pi (P n))
      (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c)) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  have hT := totallyBounded_of_coveringIntegral_ne_top hδ₀ hJ
  exists_weakConv_of_equicontinuous hT
    (asymptoticallyEquicontinuous_of_lipschitz hZm hZi hX
      (fun n δ _ e => measurable_indepSignedSup_of_lipschitz (hZm n) (hM n) hT.isSeparable δ e)
      M hM hC hMC hδ₀ hJ) Lm hmarg

/-- **Example 2.11.13 with the book's moment condition** `∑ᵢ E M_{ni}² ≤ C` eventually
(p. 304), for measurable `M_{ni}`; it implies the condition of `exists_weakConv_of_lipschitz` by
Jensen's inequality (`outerLIntegral_sqrt_sum_sq_le`). -/
theorem exists_weakConv_of_lipschitz_sq [Nonempty T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hZi : ∀ n i t, Integrable (fun y => Z n i y t) (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (M : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hMm : ∀ n i, Measurable (M n i))
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hMC : ∀ᶠ n in atTop, ∑ i, ∫⁻ y, ENNReal.ofReal (M n i y ^ 2) ∂P n i ≤ C)
    {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (hJ : coveringIntegral (psiExp 2) (univ : Set T) δ₀ ≠ ⊤)
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T), WeakConv (fun n => Measure.pi (P n))
      (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c)) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  refine exists_weakConv_of_lipschitz hZm hZi hX M hM
    (C := C ^ (1 / 2 : ℝ)) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) ?_ hδ₀ hJ Lm hmarg
  filter_upwards [hMC] with n hn
  exact (outerLIntegral_sqrt_sum_sq_le (P n) (hMm n)).trans
    (ENNReal.rpow_le_rpow hn (by norm_num))

/-- **Example 2.11.13 with Gaussian marginals from the Lindeberg–Feller theorem**: the hypotheses of
`exists_weakConv_of_lipschitz`, with the marginal hypothesis replaced by the book's route
(p. 297): centered envelopes `F_{ni} ≥ |Z_{ni}(·, t) − E Z_{ni}(·, t)|` with `E F_{ni}² < ∞` and
`∑ᵢ E F_{ni}² 1{F_{ni} > ε} → 0`, and convergence of the covariance functions to `K`. Then `Xₙ`
converges weakly in `ℓ^∞(T)` to a tight Borel law whose marginals are the centered Gaussian laws
`N(0, (K(tⱼ, tₗ))ⱼₗ)` (`weakConv_coordVec_multivariateGaussian_of_lindeberg`), with almost all
paths uniformly `ρ`-continuous. Integrability of `Z_{ni}(·, t)` follows from the envelope. -/
theorem exists_weakConv_of_lipschitz_of_lindeberg [Nonempty T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (M : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hMC : ∀ᶠ n in atTop, outerLIntegral (Measure.pi (P n))
      (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) ≤ C)
    {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (hJ : coveringIntegral (psiExp 2) (univ : Set T) δ₀ ≠ ⊤)
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hF2 : ∀ n i, MemLp (F n i) 2 (P n i))
    (hF : ∀ n i y t, |Z n i y t - ∫ y', Z n i y' t ∂P n i| ≤ F n i y)
    (hFL : ∀ ε > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) (F n i y) ∂P n i) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hZi : ∀ n i t, Integrable (fun y => Z n i y t) (P n i) := by
    intro n i t
    by_contra h
    refine h (((hF2 n i).integrable one_le_two).mono' (hZm n i t).aestronglyMeasurable
      (ae_of_all _ fun y => ?_))
    have := hF n i y t
    rwa [integral_undef h, sub_zero, ← Real.norm_eq_abs] at this
  exact exists_weakConv_of_lipschitz hZm hZi hX M hM hC hMC hδ₀ hJ _
    fun k c => weakConv_coordVec_multivariateGaussian_of_lindeberg hZm hX F hF2 hF hFL hK k c

/-- **Example 2.11.13 under the book's Lindeberg condition on the uncentred processes**: as
`exists_weakConv_of_lipschitz_of_lindeberg`, with a measurable envelope `G_{ni} ≥ |Z_{ni}(·, t)|`
(e.g. a measurable cover of `‖Z_{ni}‖_T`), `E G_{ni}² < ∞` and
`∑ᵢ E G_{ni}² 1{G_{ni} > η} → 0` for every `η > 0` (`tendsto_sum_lindeberg_add_integral`). -/
theorem exists_weakConv_of_lipschitz_of_lindeberg_envelope [Nonempty T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (M : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hMC : ∀ᶠ n in atTop, outerLIntegral (Measure.pi (P n))
      (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) ≤ C)
    {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (hJ : coveringIntegral (psiExp 2) (univ : Set T) δ₀ ≠ ⊤)
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hG2 : ∀ n i, MemLp (G n i) 2 (P n i))
    (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hZi : ∀ n i t, Integrable (fun y => Z n i y t) (P n i) := fun n i t =>
    ((hG2 n i).integrable one_le_two).mono' (hZm n i t).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hG n i y t)
  exact exists_weakConv_of_lipschitz hZm hZi hX M hM hC hMC hδ₀ hJ _
    fun k c => weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope hZm hX G hG2 hG hGL
      hK k c

end JainMarcus

/-! ### Finite index sets, truncation, non-vacuity -/

/-- A finite set has a finite `ψ₂` covering integral: the integrand is at most
`ψ₂⁻¹(#A) = √(log(1 + #A))`. -/
theorem coveringIntegral_ne_top_of_finite {X : Type*} [PseudoEMetricSpace X] {A : Set X}
    (hA : A.Finite) (δ : ℝ≥0) : coveringIntegral (psiExp 2) A δ ≠ ⊤ := by
  have hfin : A.encard ≠ ⊤ := hA.encard_lt_top.ne
  have hc : youngInv (psiExp 2) (A.encard : ℝ≥0∞) ≠ ⊤ := by
    rw [youngInv_psiExp one_le_two (by exact_mod_cast hfin)]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (b := youngInv (psiExp 2) (A.encard : ℝ≥0∞) * volume (Ioc (0 : ℝ) δ))
    (ENNReal.mul_ne_top hc (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
  unfold coveringIntegral
  calc ∫⁻ ε in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (Metric.packingNumber ε.toNNReal A)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (A.encard : ℝ≥0∞) :=
        lintegral_mono fun ε => youngInv_mono _ (by
          exact_mod_cast Metric.packingNumber_le_encard_self A)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- **Truncation** (Example 2.11.4, p. 299): the sum of processes `Zᵢ` and the sum of their
truncations `Zᵢ 1{‖Zᵢ‖ ≤ η}` differ only on `⋃ᵢ {‖Zᵢ‖ > η}`, so
`P*(‖∑ Zᵢ − ∑ Zᵢ 1{‖Zᵢ‖ ≤ η}‖ > 0) ≤ ∑ᵢ P*(‖Zᵢ‖ > η)`. No independence or measurability is
needed. If `∑ᵢ P*(‖Z_{ni}‖_T > η) → 0` for every `η > 0`, the difference tends to zero in
outer probability, which is the reduction of the example. -/
theorem measure_sum_ne_sum_truncation_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Type*} {k : ℕ} (Y : Fin k → Ω → LInf T) (η : ℝ) :
    μ {ω | 0 < ‖∑ i, Y i ω - ∑ i, (if ‖Y i ω‖ ≤ η then Y i ω else 0)‖} ≤
      ∑ i, μ {ω | η < ‖Y i ω‖} := by
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le μ _)
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  simp only [mem_iUnion, mem_ofPred_eq]
  by_contra hall
  push Not at hall
  have : ∑ i, Y i ω - ∑ i, (if ‖Y i ω‖ ≤ η then Y i ω else 0) = 0 := by
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by simp [hall i]
  rw [this, norm_zero] at hω
  exact lt_irrefl _ hω

section NonVacuity

variable {T : Type*} [PseudoMetricSpace T] [Finite T] [Nonempty T]

/-- **Non-vacuity of `exists_weakConv_of_lipschitz`**: on any finite nonempty index set, with
arbitrary sample spaces, laws and array sizes, the zero processes with `M = 0` satisfy every
hypothesis of the theorem (with `C = 0`, entropy radius `1`, and Dirac limit marginals at `0`),
so its conclusion is attained. -/
theorem exists_weakConv_of_lipschitz_zero_example {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
    {m : ℕ → ℕ} (P : ∀ n, Fin (m n) → Measure (𝒳 n)) [∀ n i, IsProbabilityMeasure (P n i)] :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi (P n)) (fun _ _ => (0 : LInf T)) atTop ν := by
  obtain ⟨ν, hν, -, hw, -⟩ := exists_weakConv_of_lipschitz (T := T) (P := P)
    (Z := fun _ _ _ _ => 0) (X := fun _ _ => 0) (fun _ _ _ => measurable_const)
    (fun _ _ _ => integrable_const 0) (fun n x t => by simp)
    (fun _ _ _ => 0) (fun _ _ _ _ _ => by simp) (C := 0) ENNReal.zero_ne_top
    (Eventually.of_forall fun n => by simp [outerLIntegral_of_measurable measurable_const])
    one_pos (coveringIntegral_ne_top_of_finite Set.finite_univ 1)
    (fun k _ => Measure.dirac 0) (fun k c f => by
      simp only [outerExp_const, integral_dirac]
      have : coordVec c (0 : LInf T) = 0 := by
        ext j; simp [coordVec]
      rw [this]
      exact tendsto_const_nhds)
  exact ⟨ν, hν, hw⟩

end NonVacuity

/-! ### Non-vacuity on the unit interval -/

section UnitInterval

/-- **Packing numbers of `[0, 1]`**: `D(ε, [0, 1]) ≤ ⌊1/ε⌋ + 1`, since the map `t ↦ ⌊t/ε⌋` is
injective on an `ε`-separated set. -/
theorem packingNumber_Icc_le {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε (univ : Set (Icc (0 : ℝ) 1)) ≤ (⌊(1 : ℝ) / ε⌋₊ + 1 : ℕ) := by
  have hε' : (0 : ℝ) < ε := hε
  refine iSup_le fun C => iSup_le fun _ => iSup_le fun hsep => ?_
  set φ : Icc (0 : ℝ) 1 → ℕ := fun c => ⌊(c : ℝ) / ε⌋₊
  have hinj : InjOn φ C := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hsep ha hb hne
    have ha0 : 0 ≤ (a : ℝ) / ε := div_nonneg a.2.1 hε'.le
    have hb0 : 0 ≤ (b : ℝ) / ε := div_nonneg b.2.1 hε'.le
    have hfa := Nat.floor_le ha0
    have hfa' := Nat.lt_floor_add_one ((a : ℝ) / ε)
    have hfb := Nat.floor_le hb0
    have hfb' := Nat.lt_floor_add_one ((b : ℝ) / ε)
    have hab' : (⌊(a : ℝ) / ε⌋₊ : ℝ) = ⌊(b : ℝ) / ε⌋₊ := by exact_mod_cast hab
    have hlt : |(a : ℝ) - b| < ε := by
      have h2 : |(a : ℝ) / ε - b / ε| < 1 := by rw [abs_lt]; constructor <;> linarith
      rwa [← sub_div, abs_div, abs_of_pos hε', div_lt_one hε'] at h2
    have h3 : edist a b ≤ ε := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hlt.le
    exact absurd h1 (not_lt.2 h3)
  rw [← hinj.encard_image]
  calc (φ '' C).encard ≤ ((Finset.range (⌊(1 : ℝ) / ε⌋₊ + 1) : Finset ℕ) : Set ℕ).encard := by
        refine Set.encard_le_encard ?_
        rintro _ ⟨c, -, rfl⟩
        simp only [Finset.coe_range, mem_Iio, φ]
        exact Nat.lt_succ_of_le
          (Nat.floor_le_floor (div_le_div_of_nonneg_right c.2.2 hε'.le))
    _ = _ := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- `[0, 1]` has a finite `ψ₂` covering integral at every radius, from `D(u, [0, 1]) ≤ 2/u` for
`0 < u < 1` and `coveringIntegral_psiExp_two_le`. -/
theorem coveringIntegral_Icc_ne_top (δ : ℝ≥0) :
    coveringIntegral (psiExp 2) (univ : Set (Icc (0 : ℝ) 1)) δ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (coveringIntegral_psiExp_two_le (N := 1)
    (K := 2) (c := 1) one_pos zero_le_two zero_le_one (fun u hu0 hu1 => ?_) δ)
  rw [mul_one]
  have hk := packingNumber_Icc_le (Real.toNNReal_pos.2 hu0)
  rw [Real.coe_toNNReal _ hu0.le] at hk
  have hk' : (Metric.packingNumber u.toNNReal (univ : Set (Icc (0 : ℝ) 1)) : ℝ≥0∞) ≤
      ((⌊(1 : ℝ) / u⌋₊ + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast hk
  refine hk'.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (⌊(1 : ℝ) / u⌋₊ : ℝ) ≤ 1 / u := Nat.floor_le (by positivity)
  have h2 : (1 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ hu0]; linarith
  push_cast
  rw [Real.rpow_one]
  linarith

/-- The path `t ↦ c t` on `[0, 1]`, as an element of `ℓ^∞([0, 1])`. -/
noncomputable def unitLinearPath (c : ℝ) : LInf (Icc (0 : ℝ) 1) :=
  ⟨fun t => c * t, memℓp_infty ⟨|c|, by
    rintro _ ⟨t, rfl⟩
    simp only [Real.norm_eq_abs, abs_mul]
    have : |(t : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩
    nlinarith [abs_nonneg c, abs_nonneg (t : ℝ)]⟩⟩

theorem unitLinearPath_apply (c : ℝ) (t : Icc (0 : ℝ) 1) : unitLinearPath c t = c * t := rfl

/-- `n · ofReal(1/n) ≤ 1`. -/
theorem natCast_mul_ofReal_inv_le_one (n : ℕ) :
    (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    mul_inv_cancel₀ (by exact_mod_cast hn.ne'), ENNReal.ofReal_one]

/-- The processes `|Z(y, s) − Z(y, t)| ≤ |a y| |s − t|` for `Z(y, t) = a y t` on `[0, 1]`. -/
theorem abs_mul_sub_mul_le_unit (a y : ℝ) (s t : Icc (0 : ℝ) 1) :
    |a * y * s - a * y * t| ≤ |a * y| * dist s t := by
  rw [Subtype.dist_eq, Real.dist_eq, ← abs_mul, mul_sub]

/-- **Non-vacuity of `asymptoticallyEquicontinuous_of_lipschitz`** on `T = [0, 1]` with
`ρ(s, t) = |s − t|`: for i.i.d. real `x₁, x₂, …` with law `Q` and `E x² < ∞` (e.g. Rademacher
signs), the processes `Z_{ni}(x, t) = n^{-1/2} xᵢ t`, `i < n`, have centered sums
`Xₙ(t) = t n^{-1/2} ∑ᵢ (xᵢ − E x)`, which are asymptotically uniformly equicontinuous in
probability. Here `M_{ni} = n^{-1/2} |xᵢ|`, `∑ᵢ E M_{ni}² = E x²`, and the entropy integral of
`[0, 1]` is finite. -/
theorem asymptoticallyEquicontinuous_unitInterval_example (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ : Integrable (fun y => y) Q)
    (hQ2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q ≠ ⊤) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => Q)
      (fun n x => unitLinearPath ((√(n : ℝ))⁻¹ * ∑ i, (x i - ∫ y, y ∂Q))) atTop := by
  set c : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹
  have hc : ∀ n, 0 ≤ c n := fun n => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hMm : ∀ (n : ℕ) (i : Fin n), Measurable fun y : ℝ => |c n * y| :=
    fun n i => continuous_abs.measurable.comp (measurable_id.const_mul _)
  have hM : ∀ (n : ℕ) (i : Fin n) (y : ℝ) (s t : Icc (0 : ℝ) 1),
      |c n * y * s - c n * y * t| ≤ |c n * y| * dist s t := fun n i y s t =>
    abs_mul_sub_mul_le_unit _ _ s t
  have hZm : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1), Measurable fun y : ℝ => c n * y * t :=
    fun n i t => (measurable_id.const_mul _).mul_const _
  refine asymptoticallyEquicontinuous_of_lipschitz (T := Icc (0 : ℝ) 1) (m := fun n => n)
    (𝒳 := fun _ => ℝ) (P := fun _ _ => Q) (Z := fun n _ y t => c n * y * t)
    (X := fun n x => unitLinearPath (c n * ∑ i, (x i - ∫ y, y ∂Q))) hZm
    (fun n i t => (hQ.const_mul _).mul_const _) ?_
    (fun n δ _ e => measurable_indepSignedSup_of_lipschitz (hZm n) (hM n)
      (TopologicalSpace.isSeparable_univ_iff.2 inferInstance) δ e)
    (fun n _ y => |c n * y|) hM
    (C := (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q) ^ (1 / 2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hQ2) (Eventually.of_forall fun n => ?_)
    one_pos (coveringIntegral_Icc_ne_top 1)
  · intro n x t
    simp only [unitLinearPath_apply, integral_mul_const]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring
  · refine (outerLIntegral_sqrt_sum_sq_le (fun _ : Fin n => Q) (hMm n)).trans
      (ENNReal.rpow_le_rpow ?_ (by norm_num))
    have hsq : ∀ y : ℝ, ENNReal.ofReal (|c n * y| ^ 2) =
        ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (y ^ 2) := fun y => by
      rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    calc (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q
        ≤ 1 * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q := by
          gcongr
          exact natCast_mul_ofReal_inv_le_one n
      _ = _ := one_mul _

/-- **Non-vacuity of `exists_weakConv_of_lipschitz_sq`** with a non-degenerate limit: one process
per `n` (`m_n = 1`), `Z(x, t) = x t` on `[0, 1]` with `x ~ Q`, `E x² < ∞`. Then
`Xₙ(t) = (x − E x) t` does not depend on `n`, its marginals converge trivially to their own laws,
and the theorem gives weak convergence in `ℓ^∞([0, 1])`. -/
theorem exists_weakConv_unitInterval_example (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable (fun y => y) Q) (hQ2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q ≠ ⊤) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 1 => Q)
        (fun _ x => unitLinearPath (x 0 - ∫ y, y ∂Q)) atTop ν := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  set a : ℝ := ∫ y, y ∂Q
  set Pn : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 => Q
  set G : ∀ k, (Fin k → Icc (0 : ℝ) 1) → (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun k c x => coordVec c (unitLinearPath (x 0 - a))
  have hGm : ∀ k c, Measurable (G k c) := fun k c => by
    have : G k c = fun x => WithLp.toLp 2 fun j => (x 0 - a) * (c j : ℝ) := rfl
    rw [this]
    exact (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.2 fun j => ((measurable_pi_apply 0).sub_const _).mul_const _)
  have hZm : ∀ (n : ℕ) (i : Fin 1) (t : Icc (0 : ℝ) 1), Measurable fun y : ℝ => 1 * y * t :=
    fun n i t => (measurable_id.const_mul _).mul_const _
  obtain ⟨ν, hν, -, hw, -⟩ := exists_weakConv_of_lipschitz_sq (T := Icc (0 : ℝ) 1)
    (m := fun _ => 1)
    (𝒳 := fun _ => ℝ) (P := fun _ _ => Q) (Z := fun _ _ y t => 1 * y * t)
    (X := fun _ x => unitLinearPath (x 0 - a)) hZm
    (fun n i t => (hQ.const_mul _).mul_const _)
    (fun n x t => by
      simp only [unitLinearPath_apply, Fin.sum_univ_one, one_mul, integral_mul_const]
      ring)
    (fun _ _ y => |1 * y|) (fun n i => continuous_abs.measurable.comp (measurable_id.const_mul _))
    (fun n i y s t => abs_mul_sub_mul_le_unit 1 y s t) hQ2
    (Eventually.of_forall fun n => by simp [sq_abs])
    one_pos (coveringIntegral_Icc_ne_top 1)
    (fun k c => Pn.map (G k c)) (fun k c f => by
      have hb : IsBoundedMap fun x => f (G k c x) := ⟨‖f‖, fun x => by
        rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
      have heq : outerExp Pn (fun x => f (G k c x)) = ∫ v, f v ∂(Pn.map (G k c)) := by
        rw [outerExp_eq_integral hb (f.continuous.measurable.comp (hGm k c)),
          integral_map (hGm k c).aemeasurable f.continuous.aestronglyMeasurable]
      show Tendsto (fun _ => outerExp Pn (fun x => f (G k c x))) atTop _
      rw [heq]
      exact tendsto_const_nhds)
  exact ⟨ν, hν, hw⟩

/-- **Non-vacuity of `exists_weakConv_of_lipschitz_of_lindeberg`** on `T = [0, 1]`: for i.i.d.
real `x₁, x₂, …` with law `Q`, mean `a` and `σ² = E (x − a)² < ∞`, the processes
`Z_{ni}(x, t) = n^{-1/2} xᵢ t` (`i < n`) have centered sums `Xₙ(t) = t n^{-1/2} ∑ᵢ (xᵢ − a)`.
The centered envelopes `F_{ni} = n^{-1/2} |xᵢ − a|` satisfy the Lindeberg condition
(`tendsto_natCast_mul_integral_indicator_inv_sqrt_mul`) and the covariances are `s t σ²`, so
`Xₙ` converges weakly in `ℓ^∞([0, 1])` to a tight law with marginals
`N(0, (tⱼ tₗ σ²)ⱼₗ)`, the law of `t ↦ σ t ξ` with `ξ ~ N(0, 1)`. -/
theorem exists_weakConv_unitInterval_lindeberg_example (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp (fun y : ℝ => y) 2 Q) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n x => unitLinearPath ((√(n : ℝ))⁻¹ * ∑ i, (x i - ∫ y, y ∂Q))) atTop ν ∧
      ∀ k (c : Fin k → Icc (0 : ℝ) 1) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun j l => (c j : ℝ) * c l * ∫ y, (y - ∫ y', y' ∂Q) ^ 2 ∂Q)) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  set a : ℝ := ∫ y, y ∂Q with ha
  set σ2 : ℝ := ∫ y, (y - a) ^ 2 ∂Q with hσ2
  set c : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ with hcdef
  have hc : ∀ n, 0 ≤ c n := fun n => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hQ : Integrable (fun y : ℝ => y) Q := hQ2.integrable one_le_two
  have hQl : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q ≠ ⊤ := hQ2.integrable_sq.lintegral_lt_top.ne
  have hd2 : MemLp (fun y : ℝ => y - a) 2 Q := hQ2.sub (memLp_const a)
  have hMm : ∀ (n : ℕ) (i : Fin n), Measurable fun y : ℝ => |c n * y| :=
    fun n i => continuous_abs.measurable.comp (measurable_id.const_mul _)
  have hZm : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1), Measurable fun y : ℝ => c n * y * t :=
    fun n i t => (measurable_id.const_mul _).mul_const _
  have hZint : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1), ∫ y, c n * y * t ∂Q = c n * a * t := by
    intro n t; rw [integral_mul_const, integral_const_mul]
  refine Exists.imp (fun ν h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
    (exists_weakConv_of_lipschitz_of_lindeberg
    (T := Icc (0 : ℝ) 1) (m := fun n => n) (𝒳 := fun _ => ℝ) (P := fun _ _ => Q)
    (Z := fun n _ y t => c n * y * t)
    (X := fun n x => unitLinearPath (c n * ∑ i, (x i - a))) hZm ?_
    (fun n _ y => |c n * y|) (fun n i y s t => abs_mul_sub_mul_le_unit _ _ s t)
    (C := (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q) ^ (1 / 2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hQl) (Eventually.of_forall fun n => ?_)
    one_pos (coveringIntegral_Icc_ne_top 1)
    (fun n _ y => |c n * (y - a)|) (fun n i => (hd2.const_mul (c n)).abs) ?_ ?_
    (K := fun s t => (s : ℝ) * t * σ2) ?_)
  · intro n x t
    simp only [unitLinearPath_apply, hZint]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · refine (outerLIntegral_sqrt_sum_sq_le (fun _ : Fin n => Q) (hMm n)).trans
      (ENNReal.rpow_le_rpow ?_ (by norm_num))
    have hsq : ∀ y : ℝ, ENNReal.ofReal (|c n * y| ^ 2) =
        ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (y ^ 2) := fun y => by
      rw [sq_abs, mul_pow, hcdef, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    calc (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q
        ≤ 1 * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q := by
          gcongr
          exact natCast_mul_ofReal_inv_le_one n
      _ = _ := one_mul _
  · intro n i y t
    simp only [hZint]
    have ht : |(t : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩
    rw [show c n * y * t - c n * a * t = c n * (y - a) * t by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  · intro ε hε
    refine (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul hd2 hε).congr fun n => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hcdef]
    by_cases h : ε < |(√(n : ℝ))⁻¹ * (y - a)|
    · rw [indicator_of_mem (show (√(n : ℝ))⁻¹ * (y - a) ∈ {y : ℝ | ε < |y|} from h),
        indicator_of_mem (show |(√(n : ℝ))⁻¹ * (y - a)| ∈ {x : ℝ | ε < x} from h), sq_abs]
    · rw [indicator_of_notMem (show (√(n : ℝ))⁻¹ * (y - a) ∉ {y : ℝ | ε < |y|} from h),
        indicator_of_notMem (show |(√(n : ℝ))⁻¹ * (y - a)| ∉ {x : ℝ | ε < x} from h)]
  · intro s t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hZint]
    have hpt : ∀ y : ℝ, (c n * y * s - c n * a * s) * (c n * y * t - c n * a * t) =
        (n : ℝ)⁻¹ * ((s : ℝ) * t) * (y - a) ^ 2 := fun y => by
      have : c n ^ 2 = (n : ℝ)⁻¹ := by rw [hcdef, inv_pow, Real.sq_sqrt hn'.le]
      rw [← this]; ring
    simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    rfl

end UnitInterval

end EmpiricalProcess
