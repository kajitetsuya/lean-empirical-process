/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductIntegralTwoParam

/-!
# The Peano series of the product integral over simplices

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Problem 3.10.5 (p. 545): the product integral is the Peano series
`φ(A)(t) = 1 + Σ_{n ≥ 1} ∫⋯∫_{0 < t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ)`.
This file writes each term as the mass of a simplex under the `n`-fold product of the Stieltjes
measure `dA`, the product measure of the hint to Problem 3.10.7 (p. 546), defined on boxes by
`A^n(C₁ × ⋯ × Cₙ) = A(C₁) ⋯ A(Cₙ)`.

## Main declarations

* `stieltjesDensity hD`: a measurable function `σ` with `|σ| ≤ 1` and `dD = σ d|dD|`
  (`vectorMeasure_eq_setIntegral_stieltjesDensity`), so that
  `∫_E g dD = ∫_E g σ d|dD|` (`stieltjesInt_eq_setIntegral_mul`).
* `stieltjesPi hD n`: the `n`-fold product of the Stieltjes measure of `D`, a real vector measure
  on `ℝⁿ`, defined as the measure with density `x ↦ σ(x₁) ⋯ σ(xₙ)` with respect to
  `|dD|^{⊗n}`; on boxes it is the product of the masses (`stieltjesPi_univ_pi`).
* `simplexSet n E = {x ∈ Eⁿ : x₁ < ⋯ < xₙ}`.
* **`peanoTerm_eq_stieltjesPi`** and **`peanoTerm_cutLeft_eq_stieltjesPi`**: the library's
  recursively defined Peano terms are the simplex masses
  `dA^{⊗n}{t₁ < ⋯ < tₙ ≤ t}` and `dA^{⊗n}{s < t₁ < ⋯ < tₙ ≤ t}`.
* **`hasSum_stieltjesPi_simplexSet`** and **`hasSum_stieltjesPi_simplexSet_Ioc`**: the Peano
  series in simplex form, `φ(A)(t) = Σ_n dA^{⊗n}{t₁ < ⋯ < tₙ ≤ t}` and
  `φ(A)(s, t] = Σ_n dA^{⊗n}{s < t₁ < ⋯ < tₙ ≤ t}`, with the bound
  `|dA^{⊗n}{s < t₁ < ⋯ < tₙ ≤ t}| ≤ |dA|(s, t]^n / n!` (`abs_stieltjesPi_simplexSet_Ioc_le`).

## Proof strategy

Write `dA = σ d|dA|` by the Radon–Nikodym theorem, with `σ` clipped to `[−1, 1]`. Then the
simplex mass is a Lebesgue integral of `σ(x₁) ⋯ σ(xₙ)` against the finite product measure
`|dA|^{⊗n}`. Splitting off the last coordinate (Fubini) gives
`dA^{⊗(n+1)}{x ∈ (S ∩ (−∞, t])^{n+1} increasing} = ∫_{S ∩ (−∞, t]} J_n(u) dA(u)` with
`J_n(u) = dA^{⊗n}{x ∈ (S ∩ (−∞, u))ⁿ increasing}`, and dominated convergence shows that `J_n(u)` is
the left limit at `u` of `t ↦ dA^{⊗n}{x ∈ (S ∩ (−∞, t])ⁿ increasing}`. This is exactly the
recursion `T_{n+1}(t) = ∫ T_n(u−) dA(u)` defining the library's Peano terms.

## Deviations and generality

* `A` is any function of bounded variation on `ℝ` (the book: `A ∈ D(0, b]`), and the lower end
  `s` is arbitrary (the book: `0`); the book's `φ(A)(t)` is `prodIntFrom A 0 t`, which equals
  `prodInt A t` when `|dA|(−∞, 0] = 0` (`prodIntFrom_eq_prodInt`).
* The product measure is constructed through a density with respect to `|dA|^{⊗n}`; that it is
  the unique vector measure with the box values of the hint to Problem 3.10.7 is not formalized
  (only the box values, `stieltjesPi_univ_pi`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal Nat

section Density

variable {D : ℝ → ℝ}

/-- A **density of the Stieltjes measure with respect to its variation**: the Radon–Nikodym
derivative of `dD` with respect to `|dD|`, clipped to `[−1, 1]`. -/
noncomputable def stieltjesDensity (hD : BoundedVariationOn D univ) : ℝ → ℝ :=
  fun x => max (-1) (min 1 (SignedMeasure.rnDeriv hD.vectorMeasure hD.vectorMeasure.variation x))

theorem measurable_stieltjesDensity (hD : BoundedVariationOn D univ) :
    Measurable (stieltjesDensity hD) :=
  measurable_const.max (measurable_const.min (SignedMeasure.measurable_rnDeriv _ _))

theorem abs_stieltjesDensity_le (hD : BoundedVariationOn D univ) (x : ℝ) :
    |stieltjesDensity hD x| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `dD = σ d|dD|`: the Stieltjes measure has density `stieltjesDensity hD` with respect to its
variation. -/
theorem vectorMeasure_eq_setIntegral_stieltjesDensity (hD : BoundedVariationOn D univ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    hD.vectorMeasure E = ∫ x in E, stieltjesDensity hD x ∂hD.vectorMeasure.variation := by
  have := isFiniteMeasure_variation hD
  set s := hD.vectorMeasure with hs
  set ν := s.variation with hν
  have hac : s ≪ᵥ ν.toENNRealVectorMeasure := by
    intro F hF
    by_cases hm : MeasurableSet F
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hm] at hF
      have h := VectorMeasure.eNorm_measure_le_variation s F
      rw [← hν, hF, nonpos_iff_eq_zero, eNorm_eq_zero] at h
      exact h
    · exact s.not_measurable hm
  have hw := SignedMeasure.withDensityᵥ_rnDeriv_eq s ν hac
  set r := SignedMeasure.rnDeriv s ν with hr
  have hri : Integrable r ν := SignedMeasure.integrable_rnDeriv s ν
  have hsE : ∀ F, MeasurableSet F → s F = ∫ x in F, r x ∂ν := fun F hF => by
    conv_lhs => rw [← hw]
    exact withDensityᵥ_apply hri hF
  have hup : r ≤ᵐ[ν] fun _ => (1 : ℝ) :=
    ae_le_of_forall_setIntegral_le hri (integrable_const 1) fun F hF _ => by
      rw [← hsE F hF, setIntegral_const, smul_eq_mul, mul_one]
      exact (le_abs_self _).trans (abs_vectorMeasure_le_variation s F)
  have hlo : (fun _ => (-1 : ℝ)) ≤ᵐ[ν] r :=
    ae_le_of_forall_setIntegral_le (integrable_const (-1)) hri fun F hF _ => by
      rw [← hsE F hF, setIntegral_const, smul_eq_mul, mul_neg_one, neg_le]
      exact (neg_le_abs _).trans (abs_vectorMeasure_le_variation s F)
  rw [hsE E hE]
  refine setIntegral_congr_ae hE ?_
  filter_upwards [hup, hlo] with x h1 h2 _
  simp only [stieltjesDensity, ← hr, ← hs, ← hν]
  rw [min_eq_right h1, max_eq_right h2]

/-- Integrals against a real vector measure with a bounded density with respect to a finite
measure. -/
theorem setIntegral_vectorMeasure_eq_of_density {μ : VectorMeasure ℝ ℝ} {ν : Measure ℝ}
    [IsFiniteMeasure ν] {σ : ℝ → ℝ} (hσm : Measurable σ) (hσb : ∀ x, |σ x| ≤ 1)
    (hμ : ∀ E, MeasurableSet E → μ E = ∫ x in E, σ x ∂ν) {g : ℝ → ℝ} (hg : Measurable g)
    {c : ℝ} (hgc : ∀ x, |g x| ≤ c) {E : Set ℝ} (hE : MeasurableSet E) :
    ∫ᵛ x in E, g x ∂• μ = ∫ x in E, g x * σ x ∂ν := by
  have hfin : IsFiniteMeasure ν.toSignedMeasure.variation := by
    rw [Measure.variation_toSignedMeasure]; infer_instance
  have hσi : ν.toSignedMeasure.Integrable σ := by
    simp only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hσm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hσb x)
  have he : μ = ν.toSignedMeasure.withDensity σ (ContinuousLinearMap.lsmul ℝ ℝ) := by
    ext F hF
    rw [hμ F hF, VectorMeasure.withDensity_apply hσi, ← lsmul_flip_real,
      VectorMeasure.setIntegral_toSignedMeasure hF]
  subst he
  rw [setIntegral_withDensity_lsmul hσm hσb hg hgc hE, ← lsmul_flip_real,
    VectorMeasure.setIntegral_toSignedMeasure hE]

/-- **Stieltjes integrals as Lebesgue integrals**: `∫_E g dD = ∫_E g σ d|dD|` for bounded
measurable `g`, with `σ = stieltjesDensity hD`. -/
theorem stieltjesInt_eq_setIntegral_mul (hD : BoundedVariationOn D univ) {g : ℝ → ℝ}
    (hg : Measurable g) {c : ℝ} (hgc : ∀ x, |g x| ≤ c) {E : Set ℝ} (hE : MeasurableSet E) :
    stieltjesInt E g D =
      ∫ x in E, g x * stieltjesDensity hD x ∂hD.vectorMeasure.variation := by
  have := isFiniteMeasure_variation hD
  rw [stieltjesInt_of_bv hD]
  exact setIntegral_vectorMeasure_eq_of_density (measurable_stieltjesDensity hD)
    (abs_stieltjesDensity_le hD) (fun F hF => vectorMeasure_eq_setIntegral_stieltjesDensity hD hF)
    hg hgc hE

end Density

section Simplex

/-- The **increasing tuples** with coordinates in `E`: `{x ∈ Eⁿ : x₁ < ⋯ < xₙ}`. -/
def simplexSet (n : ℕ) (E : Set ℝ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ E}

theorem simplexSet_mono {n : ℕ} {E F : Set ℝ} (h : E ⊆ F) : simplexSet n E ⊆ simplexSet n F :=
  fun _ hx => ⟨hx.1, fun i => h (hx.2 i)⟩

theorem simplexSet_zero (E : Set ℝ) : simplexSet 0 E = univ := by
  ext x
  simp only [simplexSet, mem_ofPred_eq, mem_univ, iff_true]
  exact ⟨fun i => i.elim0, fun i => i.elim0⟩

theorem simplexSet_one (E : Set ℝ) : simplexSet 1 E = univ.pi fun _ => E := by
  ext x
  constructor
  · rintro ⟨-, h⟩
    exact fun i _ => h i
  · intro h
    exact ⟨fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _),
      fun i => h i (mem_univ i)⟩

theorem measurableSet_setOf_strictMono (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
  have e : {x : Fin n → ℝ | StrictMono x} = ⋂ i, ⋂ j, {x | i < j → x i < x j} := by
    ext x; simp [StrictMono]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i < j
  · simpa [hij] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [hij]

theorem measurableSet_simplexSet (n : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    MeasurableSet (simplexSet n E) := by
  have e : simplexSet n E = {x : Fin n → ℝ | StrictMono x} ∩ univ.pi fun _ => E := by
    ext x; simp [simplexSet]
  rw [e]
  exact (measurableSet_setOf_strictMono n).inter (MeasurableSet.univ_pi fun _ => hE)

/-- The set `{(u, y) : y ∈ (E ∩ (−∞, u))ⁿ increasing}` is measurable. -/
theorem measurableSet_simplexSet_Iio_prod (n : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ simplexSet n (E ∩ Iio p.1)} := by
  have e : {p : ℝ × (Fin n → ℝ) | p.2 ∈ simplexSet n (E ∩ Iio p.1)} =
      Prod.snd ⁻¹' {x : Fin n → ℝ | StrictMono x} ∩
        ⋂ i, (Prod.snd ⁻¹' {x : Fin n → ℝ | x i ∈ E} ∩ {p | p.2 i < p.1}) := by
    ext p; simp [simplexSet, forall_and]
  rw [e]
  refine (measurable_snd (measurableSet_setOf_strictMono n)).inter
    (MeasurableSet.iInter fun i => ?_)
  exact (measurable_snd (measurable_pi_apply i hE)).inter
    (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst)

/-- Splitting off the last coordinate of an increasing tuple. -/
theorem mem_simplexSet_succ {n : ℕ} {E : Set ℝ} (x : Fin (n + 1) → ℝ) :
    x ∈ simplexSet (n + 1) E ↔
      x (Fin.last n) ∈ E ∧ Fin.init x ∈ simplexSet n (E ∩ Iio (x (Fin.last n))) := by
  constructor
  · rintro ⟨hx, hE⟩
    exact ⟨hE _, fun i j hij => hx (Fin.castSucc_lt_castSucc_iff.2 hij),
      fun i => ⟨hE _, hx (Fin.castSucc_lt_last i)⟩⟩
  · rintro ⟨hl, hi, hiE⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i => exact (hiE i).2
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.le_last _))
        | cast i => exact hi (Fin.castSucc_lt_castSucc_iff.1 hij)
    · induction i using Fin.lastCases with
      | last => exact hl
      | cast i => exact (hiE i).1

end Simplex

section ProductMeasure

variable {D : ℝ → ℝ}

/-- The product `|dD|^{⊗n}` of the variation of the Stieltjes measure of `D`. -/
noncomputable def stieltjesVarPi (hD : BoundedVariationOn D univ) (n : ℕ) :
    Measure (Fin n → ℝ) :=
  haveI := isFiniteMeasure_variation hD
  Measure.pi fun _ : Fin n => hD.vectorMeasure.variation

/-- The density `x ↦ σ(x₁) ⋯ σ(xₙ)` of the product Stieltjes measure. -/
noncomputable def stieltjesPiDensity (hD : BoundedVariationOn D univ) (n : ℕ) :
    (Fin n → ℝ) → ℝ :=
  fun x => ∏ i, stieltjesDensity hD (x i)

/-- **The `n`-fold product of the Stieltjes measure `dD`**, the real vector measure on `ℝⁿ` with
density `x ↦ σ(x₁) ⋯ σ(xₙ)` with respect to `|dD|^{⊗n}`; on boxes it is the product measure of
the hint to Problem 3.10.7 (van der Vaart and Wellner (2023), p. 546),
`dD^{⊗n}(C₁ × ⋯ × Cₙ) = dD(C₁) ⋯ dD(Cₙ)` (`stieltjesPi_univ_pi`). -/
noncomputable def stieltjesPi (hD : BoundedVariationOn D univ) (n : ℕ) :
    VectorMeasure (Fin n → ℝ) ℝ :=
  (stieltjesVarPi hD n).withDensityᵥ (stieltjesPiDensity hD n)

theorem isFiniteMeasure_stieltjesVarPi (hD : BoundedVariationOn D univ) (n : ℕ) :
    IsFiniteMeasure (stieltjesVarPi hD n) := by
  have := isFiniteMeasure_variation hD
  unfold stieltjesVarPi
  infer_instance

theorem measurable_stieltjesPiDensity (hD : BoundedVariationOn D univ) (n : ℕ) :
    Measurable (stieltjesPiDensity hD n) :=
  Finset.measurable_prod _ fun i _ => (measurable_stieltjesDensity hD).comp (measurable_pi_apply i)

theorem abs_stieltjesPiDensity_le (hD : BoundedVariationOn D univ) (n : ℕ) (x : Fin n → ℝ) :
    |stieltjesPiDensity hD n x| ≤ 1 := by
  rw [stieltjesPiDensity, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => abs_stieltjesDensity_le hD _

theorem integrable_stieltjesPiDensity (hD : BoundedVariationOn D univ) (n : ℕ) :
    Integrable (stieltjesPiDensity hD n) (stieltjesVarPi hD n) := by
  have := isFiniteMeasure_stieltjesVarPi hD n
  exact Integrable.of_bound (measurable_stieltjesPiDensity hD n).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_stieltjesPiDensity_le hD n x)

theorem stieltjesPi_apply (hD : BoundedVariationOn D univ) (n : ℕ) {F : Set (Fin n → ℝ)}
    (hF : MeasurableSet F) :
    stieltjesPi hD n F = ∫ x in F, stieltjesPiDensity hD n x ∂stieltjesVarPi hD n :=
  withDensityᵥ_apply (integrable_stieltjesPiDensity hD n) hF

/-- **The product Stieltjes measure on boxes**: `dD^{⊗n}(E₁ × ⋯ × Eₙ) = dD(E₁) ⋯ dD(Eₙ)`. -/
theorem stieltjesPi_univ_pi (hD : BoundedVariationOn D univ) (n : ℕ) {E : Fin n → Set ℝ}
    (hE : ∀ i, MeasurableSet (E i)) :
    stieltjesPi hD n (univ.pi E) = ∏ i, hD.vectorMeasure (E i) := by
  have := isFiniteMeasure_variation hD
  rw [stieltjesPi_apply hD n (MeasurableSet.univ_pi hE), ← integral_indicator
    (MeasurableSet.univ_pi hE)]
  have e : (univ.pi E).indicator (stieltjesPiDensity hD n) =
      fun x => ∏ i, (E i).indicator (stieltjesDensity hD) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi E
    · rw [indicator_of_mem hx, stieltjesPiDensity]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [e, stieltjesVarPi, integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hE i), vectorMeasure_eq_setIntegral_stieltjesDensity hD (hE i)]

/-- The empty product: `dD^{⊗0}(ℝ⁰) = 1`. -/
theorem stieltjesPi_zero_simplexSet (hD : BoundedVariationOn D univ) (E : Set ℝ) :
    stieltjesPi hD 0 (simplexSet 0 E) = 1 := by
  have h := stieltjesPi_univ_pi hD 0 (E := fun _ => univ) fun _ => MeasurableSet.univ
  rw [Set.pi_univ] at h
  rw [simplexSet_zero, h, Finset.univ_eq_empty, Finset.prod_empty]

/-- The one-dimensional simplex: `dD^{⊗1}{x ∈ E} = dD(E)`. -/
theorem stieltjesPi_one_simplexSet (hD : BoundedVariationOn D univ) {E : Set ℝ}
    (hE : MeasurableSet E) : stieltjesPi hD 1 (simplexSet 1 E) = hD.vectorMeasure E := by
  rw [simplexSet_one, stieltjesPi_univ_pi hD 1 fun _ => hE, Fin.prod_univ_one]

/-- The simplex integral `J_n(E) = dD^{⊗n}(simplexSet n E)` as an integral of an indicator. -/
theorem stieltjesPi_simplexSet_eq_integral (hD : BoundedVariationOn D univ) (n : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    stieltjesPi hD n (simplexSet n E) =
      ∫ x, (simplexSet n E).indicator (stieltjesPiDensity hD n) x ∂stieltjesVarPi hD n := by
  rw [stieltjesPi_apply hD n (measurableSet_simplexSet n hE),
    integral_indicator (measurableSet_simplexSet n hE)]

theorem abs_stieltjesPi_simplexSet_le (hD : BoundedVariationOn D univ) (n : ℕ) (E : Set ℝ) :
    |stieltjesPi hD n (simplexSet n E)| ≤ (stieltjesVarPi hD n).real univ := by
  have := isFiniteMeasure_stieltjesVarPi hD n
  by_cases hE : MeasurableSet (simplexSet n E)
  · rw [stieltjesPi_apply hD n hE, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x _ => by
      rw [Real.norm_eq_abs]; exact abs_stieltjesPiDensity_le hD n x).trans ?_
    rw [one_mul]
    exact measureReal_mono (subset_univ _)
  · rw [VectorMeasure.not_measurable _ hE, abs_zero]
    exact measureReal_nonneg

/-- **Fubini for the simplex masses**: splitting off the last coordinate,
`dD^{⊗(n+1)}(simplexSet (n+1) E) = ∫_E dD^{⊗n}(simplexSet n (E ∩ (−∞, u))) dD(u)`, written
against `|dD|` with the density. -/
theorem stieltjesPi_simplexSet_succ (hD : BoundedVariationOn D univ) (n : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    stieltjesPi hD (n + 1) (simplexSet (n + 1) E) =
      ∫ u in E, stieltjesDensity hD u * stieltjesPi hD n (simplexSet n (E ∩ Iio u))
        ∂hD.vectorMeasure.variation := by
  have hfin := isFiniteMeasure_variation hD
  have := isFiniteMeasure_stieltjesVarPi hD n
  set ν := hD.vectorMeasure.variation with hν
  set σ := stieltjesDensity hD with hσ
  set w := stieltjesPiDensity hD n with hw
  set T : Set (ℝ × (Fin n → ℝ)) := {p | p.1 ∈ E ∧ p.2 ∈ simplexSet n (E ∩ Iio p.1)} with hT
  have hTm : MeasurableSet T := by
    have e : T = Prod.fst ⁻¹' E ∩ {p : ℝ × (Fin n → ℝ) | p.2 ∈ simplexSet n (E ∩ Iio p.1)} := by
      ext p; simp [hT]
    rw [e]
    exact (measurable_fst hE).inter (measurableSet_simplexSet_Iio_prod n hE)
  set g : ℝ × (Fin n → ℝ) → ℝ := fun p => σ p.1 * w p.2 with hg
  have hgm : Measurable g :=
    ((measurable_stieltjesDensity hD).comp measurable_fst).mul
      ((measurable_stieltjesPiDensity hD n).comp measurable_snd)
  have hgb : ∀ p, |g p| ≤ 1 := fun p => by
    rw [hg, abs_mul]
    exact (mul_le_mul (abs_stieltjesDensity_le hD _) (abs_stieltjesPiDensity_le hD n _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hGi : Integrable (T.indicator g) (ν.prod (stieltjesVarPi hD n)) :=
    Integrable.of_bound ((hgm.indicator hTm).aestronglyMeasurable) 1
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        by_cases hp : p ∈ T
        · rw [indicator_of_mem hp]; exact hgb p
        · rw [indicator_of_notMem hp, abs_zero]; exact zero_le_one)
  -- the measure-preserving split of the last coordinate
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
  have hpt : (simplexSet (n + 1) E).indicator (stieltjesPiDensity hD (n + 1)) =
      fun x => T.indicator g (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n) x) := by
    funext x
    have hx : MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n) x =
        (x (Fin.last n), Fin.init x) := by
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rw [hx]
    by_cases hm : x ∈ simplexSet (n + 1) E
    · have hm' : (x (Fin.last n), Fin.init x) ∈ T := (mem_simplexSet_succ x).1 hm
      rw [indicator_of_mem hm, indicator_of_mem hm', hg, stieltjesPiDensity,
        Fin.prod_univ_castSucc, mul_comm]
      rfl
    · have hm' : (x (Fin.last n), Fin.init x) ∉ T := fun h => hm ((mem_simplexSet_succ x).2 h)
      rw [indicator_of_notMem hm, indicator_of_notMem hm']
  rw [stieltjesPi_simplexSet_eq_integral hD (n + 1) hE, hpt]
  have hsp : stieltjesVarPi hD (n + 1) = Measure.pi fun _ : Fin (n + 1) => ν := rfl
  rw [hsp, hmp.integral_comp' (T.indicator g)]
  have hsp' : (Measure.pi fun j : Fin n => (fun _ : Fin (n + 1) => ν) ((Fin.last n).succAbove j))
      = stieltjesVarPi hD n := rfl
  rw [hsp', integral_prod _ hGi, ← integral_indicator hE]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ E
  · rw [indicator_of_mem hu, stieltjesPi_simplexSet_eq_integral hD n (hE.inter measurableSet_Iio),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ simplexSet n (E ∩ Iio u)
    · rw [indicator_of_mem (show (u, y) ∈ T from ⟨hu, hy⟩), indicator_of_mem hy]
    · rw [indicator_of_notMem (show (u, y) ∉ T from fun h => hy h.2), indicator_of_notMem hy,
        mul_zero]
  · rw [indicator_of_notMem hu]
    refine (integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_))
    show T.indicator g (u, y) = 0
    exact indicator_of_notMem (show (u, y) ∉ T from fun h => hu h.1) _

/-- `u ↦ dD^{⊗n}(simplexSet n (E ∩ (−∞, u)))` is measurable. -/
theorem measurable_stieltjesPi_simplexSet_Iio (hD : BoundedVariationOn D univ) (n : ℕ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable fun u => stieltjesPi hD n (simplexSet n (E ∩ Iio u)) := by
  have := isFiniteMeasure_stieltjesVarPi hD n
  set T := {p : ℝ × (Fin n → ℝ) | p.2 ∈ simplexSet n (E ∩ Iio p.1)} with hT
  have hTm : MeasurableSet T := measurableSet_simplexSet_Iio_prod n hE
  have hf : StronglyMeasurable (T.indicator fun p => stieltjesPiDensity hD n p.2) :=
    (((measurable_stieltjesPiDensity hD n).comp measurable_snd).indicator hTm).stronglyMeasurable
  have e : (fun u => stieltjesPi hD n (simplexSet n (E ∩ Iio u))) =
      fun u => ∫ y, (T.indicator fun p => stieltjesPiDensity hD n p.2) (u, y)
        ∂stieltjesVarPi hD n := by
    funext u
    rw [stieltjesPi_simplexSet_eq_integral hD n (hE.inter measurableSet_Iio)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ simplexSet n (E ∩ Iio u)
    · rw [indicator_of_mem hy]
      exact (indicator_of_mem (show (u, y) ∈ T from hy)
        (fun p => stieltjesPiDensity hD n p.2)).symm
    · rw [indicator_of_notMem hy]
      exact (indicator_of_notMem (show (u, y) ∉ T from hy)
        (fun p => stieltjesPiDensity hD n p.2)).symm
  rw [e]
  exact hf.integral_prod_right'.measurable

/-- **Left limits of the simplex masses**: as `t ↑ u`,
`dD^{⊗n}(simplexSet n (E ∩ (−∞, t])) → dD^{⊗n}(simplexSet n (E ∩ (−∞, u)))`. -/
theorem tendsto_stieltjesPi_simplexSet_Iic (hD : BoundedVariationOn D univ) (n : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) (u : ℝ) :
    Tendsto (fun t => stieltjesPi hD n (simplexSet n (E ∩ Iic t))) (𝓝[<] u)
      (𝓝 (stieltjesPi hD n (simplexSet n (E ∩ Iio u)))) := by
  have := isFiniteMeasure_stieltjesVarPi hD n
  set w := stieltjesPiDensity hD n with hw
  have e : (fun t => stieltjesPi hD n (simplexSet n (E ∩ Iic t))) =
      fun t => ∫ x, (simplexSet n (E ∩ Iic t)).indicator w x ∂stieltjesVarPi hD n := by
    funext t; exact stieltjesPi_simplexSet_eq_integral hD n (hE.inter measurableSet_Iic)
  rw [e, stieltjesPi_simplexSet_eq_integral hD n (hE.inter measurableSet_Iio)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t => ((measurable_stieltjesPiDensity hD n).indicator
      (measurableSet_simplexSet n (hE.inter measurableSet_Iic))).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_) (integrable_const 1)
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs]
    by_cases hx : x ∈ simplexSet n (E ∩ Iic t)
    · rw [indicator_of_mem hx]; exact abs_stieltjesPiDensity_le hD n x
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
  · by_cases hx : x ∈ simplexSet n (E ∩ Iio u)
    · rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ t in 𝓝[<] u, ∀ i, x i < t :=
        eventually_all.2 fun i => mem_of_superset (Ioo_mem_nhdsLT (hx.2 i).2)
          fun t ht => ht.1
      filter_upwards [hev] with t ht
      rw [indicator_of_mem (show x ∈ simplexSet n (E ∩ Iic t) from
        ⟨hx.1, fun i => ⟨(hx.2 i).1, (ht i).le⟩⟩)]
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < u)
      have hsub : simplexSet n (E ∩ Iic t) ⊆ simplexSet n (E ∩ Iio u) :=
        simplexSet_mono (inter_subset_inter_right _ fun y hy => lt_of_le_of_lt (mem_Iic.1 hy) ht)
      rw [indicator_of_notMem fun h => hx (hsub h)]

/-- **Simplex form of a Volterra iteration**: if `P₀ = 1` and
`P_{n+1}(t) = ∫_{S ∩ (−∞, t]} P_n(u−) dD(u)`, then
`P_n(t) = dD^{⊗n}{x ∈ (S ∩ (−∞, t])ⁿ : x₁ < ⋯ < xₙ}`. -/
theorem eq_stieltjesPi_simplexSet_of_succ (hD : BoundedVariationOn D univ) {S : Set ℝ}
    (hS : MeasurableSet S) {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1)
    (hsucc : ∀ n t, P (n + 1) t = stieltjesInt (S ∩ Iic t) (leftLim (P n)) D) :
    ∀ n t, P n t = stieltjesPi hD n (simplexSet n (S ∩ Iic t)) := by
  intro n
  induction n with
  | zero => intro t; rw [h0, stieltjesPi_zero_simplexSet]
  | succ n ih =>
    intro t
    have hP : P n = fun t => stieltjesPi hD n (simplexSet n (S ∩ Iic t)) := funext ih
    have hL : leftLim (P n) = fun u => stieltjesPi hD n (simplexSet n (S ∩ Iio u)) := by
      funext u
      rw [hP]
      exact leftLim_eq_of_tendsto (tendsto_stieltjesPi_simplexSet_Iic hD n hS u)
    rw [hsucc, hL, stieltjesInt_eq_setIntegral_mul hD
      (measurable_stieltjesPi_simplexSet_Iio hD n hS)
      (fun u => abs_stieltjesPi_simplexSet_le hD n _) (hS.inter measurableSet_Iic),
      stieltjesPi_simplexSet_succ hD n (hS.inter measurableSet_Iic)]
    refine setIntegral_congr_fun (hS.inter measurableSet_Iic) fun u hu => ?_
    have e : S ∩ Iic t ∩ Iio u = S ∩ Iio u := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Iio]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hu.2⟩, h.2⟩⟩
    rw [e, mul_comm]

end ProductMeasure

section Peano

variable {A : LInf ℝ}

/-- **The Peano terms over simplices** (Problem 3.10.5, p. 545): the library's recursively defined
Peano term is the iterated integral over the simplex,
`T_n(t) = ∫⋯∫_{t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ) = dA^{⊗n}{t₁ < ⋯ < tₙ ≤ t}`. -/
theorem peanoTerm_eq_stieltjesPi (hA : BoundedVariationOn (⇑A) univ) (n : ℕ) (t : ℝ) :
    peanoTerm A n t = stieltjesPi hA n (simplexSet n (Iic t)) := by
  have h := eq_stieltjesPi_simplexSet_of_succ hA MeasurableSet.univ
    (P := fun n t => peanoTerm A n t) peanoTerm_zero_apply (fun n t => by
      rw [univ_inter]; exact peanoTerm_succ_apply n t) n t
  rwa [univ_inter] at h

/-- **The two-parameter Peano terms over simplices**:
`T_n^{(s)}(t) = ∫⋯∫_{s < t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ) = dA^{⊗n}{s < t₁ < ⋯ < tₙ ≤ t}`. -/
theorem peanoTerm_cutLeft_eq_stieltjesPi (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) (n : ℕ)
    (t : ℝ) : peanoTerm (cutLeft A s) n t = stieltjesPi hA n (simplexSet n (Ioc s t)) := by
  have h := eq_stieltjesPi_simplexSet_of_succ hA measurableSet_Ioi
    (P := fun n t => peanoTerm (cutLeft A s) n t) peanoTerm_zero_apply (fun n t => by
      rw [Ioi_inter_Iic]; exact peanoTerm_cutLeft_succ_apply hA s n t) n t
  rwa [Ioi_inter_Iic] at h

/-- **The Peano series in simplex form** (van der Vaart and Wellner (2023), Problem 3.10.5,
p. 545): for `A` of bounded variation,
`φ(A)(t) = Σ_{n ≥ 0} ∫⋯∫_{t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ)`, the `n`-th term the mass of the
simplex under the `n`-fold product of `dA` (`1` for `n = 0`). The book's form, with
`0 < t₁`, is `hasSum_stieltjesPi_simplexSet_Ioc` with `s = 0`, or this theorem when
`|dA|(−∞, 0] = 0`. -/
theorem hasSum_stieltjesPi_simplexSet (hA : BoundedVariationOn (⇑A) univ) (t : ℝ) :
    HasSum (fun n => stieltjesPi hA n (simplexSet n (Iic t))) (prodInt A t) := by
  simpa only [peanoTerm_eq_stieltjesPi hA] using hasSum_peanoTerm hA t

/-- **The two-parameter Peano series in simplex form** (Problem 3.10.5, p. 545, with lower end
`s`; the book's form is `s = 0`): for `A` of bounded variation,
`φ(A)(s, t] = Σ_{n ≥ 0} ∫⋯∫_{s < t₁ < ⋯ < tₙ ≤ t} dA(t₁) ⋯ dA(tₙ)`. -/
theorem hasSum_stieltjesPi_simplexSet_Ioc (hA : BoundedVariationOn (⇑A) univ) (s t : ℝ) :
    HasSum (fun n => stieltjesPi hA n (simplexSet n (Ioc s t))) (prodIntFrom A s t) := by
  simpa only [peanoTerm_cutLeft_eq_stieltjesPi hA s] using hasSum_peanoTerm_cutLeft hA s t

/-- **The simplex bound**: `|dA^{⊗n}{s < t₁ < ⋯ < tₙ ≤ t}| ≤ |dA|(s, t]^n / n!`; in particular
the Peano series converges absolutely. -/
theorem abs_stieltjesPi_simplexSet_Ioc_le (hA : BoundedVariationOn (⇑A) univ) (s : ℝ) (n : ℕ)
    (t : ℝ) : |stieltjesPi hA n (simplexSet n (Ioc s t))| ≤
      hA.vectorMeasure.variation.real (Ioc s t) ^ n / n ! := by
  rw [← peanoTerm_cutLeft_eq_stieltjesPi hA s]
  exact abs_peanoTerm_cutLeft_le hA s n t

/-- `|dA^{⊗n}{t₁ < ⋯ < tₙ ≤ t}| ≤ |dA|(−∞, t]^n / n!`. -/
theorem abs_stieltjesPi_simplexSet_Iic_le (hA : BoundedVariationOn (⇑A) univ) (n : ℕ) (t : ℝ) :
    |stieltjesPi hA n (simplexSet n (Iic t))| ≤
      hA.vectorMeasure.variation.real (Iic t) ^ n / n ! := by
  rw [← peanoTerm_eq_stieltjesPi hA]
  exact abs_peanoTerm_le hA n t

end Peano

/-! ### Non-vacuity -/

section NonVacuity

private theorem bv_ex : BoundedVariationOn (⇑(indLInf (Iic (0 : ℝ)))) univ :=
  boundedVariationOn_indLInf (Or.inr (Or.inl ⟨0, rfl⟩))

/-- For the integrator `A = 1_{(−∞, 0]}`, with a jump of `−1` at `0`, the first Peano term over
`(−1, 1]` is `dA(−1, 1] = −1`; the hypotheses of `hasSum_stieltjesPi_simplexSet_Ioc` hold with
a nonzero first-order term. -/
private theorem stieltjesPi_ex_one : stieltjesPi bv_ex 1 (simplexSet 1 (Ioc (-1) 1)) = -1 := by
  rw [stieltjesPi_one_simplexSet bv_ex measurableSet_Ioc,
    bv_ex.vectorMeasure_Ioc (by norm_num : (-1 : ℝ) ≤ 1), coe_indLInf]
  have h1 : rightLim ((Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) 1 = 0 := by
    refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    rw [indicator_of_notMem (show x ∉ Iic (0 : ℝ) from fun h => by
      linarith [mem_Iic.1 h])]
  have h2 : rightLim ((Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) (-1) = 1 := by
    refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by norm_num)] with x hx
    rw [indicator_of_mem (show x ∈ Iic (0 : ℝ) from mem_Iic.2 hx.2.le), Pi.one_apply]
  rw [h1, h2]
  norm_num

example : stieltjesPi bv_ex 1 (simplexSet 1 (Ioc (-1) 1)) = -1 := stieltjesPi_ex_one

/-- The variation of `A = 1_{(−∞, 0]}` is concentrated at `0`. -/
private theorem variation_ex_compl : bv_ex.vectorMeasure.variation ({0}ᶜ : Set ℝ) = 0 := by
  have hc : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
    ext x
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => by rcases h with h | h <;> [exact h.ne; exact h.ne']⟩
  have hL : bv_ex.vectorMeasure.variation (Iio 0) = 0 := by
    rw [bv_ex.variation_vectorMeasure_Iio]
    refine eVariationOn.constant_on ?_
    have hv : ∀ x ∈ Iio (0 : ℝ), leftLim (⇑(indLInf (Iic (0 : ℝ)))) x = 1 := fun x hx => by
      rw [coe_indLInf]
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      rw [indicator_of_mem (show y ∈ Iic (0 : ℝ) from mem_Iic.2 (hy.trans hx).le),
        Pi.one_apply]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hv x hx, hv y hy]
  have hR : bv_ex.vectorMeasure.variation (Ioi 0) = 0 := by
    rw [bv_ex.variation_vectorMeasure_Ioi]
    refine eVariationOn.constant_on ?_
    have hv : ∀ x ∈ Ioi (0 : ℝ), rightLim (⇑(indLInf (Iic (0 : ℝ)))) x = 0 := fun x hx => by
      rw [coe_indLInf]
      refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      rw [indicator_of_notMem (show y ∉ Iic (0 : ℝ) from fun h =>
        absurd (mem_Iic.1 h) (not_le.2 ((mem_Ioi.1 hx).trans hy)))]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hv x hx, hv y hy]
  rw [hc]
  exact le_antisymm ((measure_union_le _ _).trans (by rw [hL, hR, add_zero])) bot_le

/-- **The strict simplex matters**: for `A = 1_{(−∞, 0]}`, whose Stieltjes measure is `−δ₀`,
the second Peano term over `(−1, 1]` is `dA^{⊗2}{−1 < t₁ < t₂ ≤ 1} = 0`, while
`dA(−1, 1]² / 2 = 1/2` (the product measure of the whole square `(−1, 1]²` is `1`). -/
example : stieltjesPi bv_ex 2 (simplexSet 2 (Ioc (-1) 1)) = 0 ∧
    stieltjesPi bv_ex 1 (simplexSet 1 (Ioc (-1) 1)) ^ 2 / 2 = 1 / 2 := by
  refine ⟨?_, by rw [stieltjesPi_ex_one]; norm_num⟩
  have := isFiniteMeasure_variation bv_ex
  set ν := bv_ex.vectorMeasure.variation with hν
  set Z : Set ℝ := {0}ᶜ
  have hsub : simplexSet 2 (Ioc (-1) 1) ⊆
      univ.pi ![Z, univ] ∪ univ.pi ![univ, Z] := by
    intro x hx
    by_cases h0 : x 0 = 0
    · refine Or.inr fun i _ => ?_
      fin_cases i
      · exact mem_univ _
      · have h01 : x 0 < x 1 := hx.1 (by decide)
        show x 1 ∈ Z
        simp only [Z, mem_compl_iff, mem_singleton_iff]
        linarith
    · refine Or.inl fun i _ => ?_
      fin_cases i
      · exact h0
      · exact mem_univ _
  have hnull : stieltjesVarPi bv_ex 2 (simplexSet 2 (Ioc (-1) 1)) = 0 := by
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
    simp only [stieltjesVarPi, Measure.pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Z, ← hν]
    have h0 : ν ({0}ᶜ : Set ℝ) = 0 := variation_ex_compl
    rw [h0, zero_mul, mul_zero, add_zero]
  rw [stieltjesPi_apply bv_ex 2 (measurableSet_simplexSet 2 measurableSet_Ioc),
    Measure.restrict_eq_zero.2 hnull, integral_zero_measure]

end NonVacuity

end EmpiricalProcess
