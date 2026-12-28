/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BorellTIS
import EmpiricalProcess.Probability.GaussianConcentrationSharp

/-!
# Borell's inequality with the sharp constant for countable Gaussian processes

van der Vaart and Wellner (2023), Proposition A.2.1 (Borell's inequality, p. 603), second and
third inequalities, for the supremum of a Gaussian process (Mathlib's `IsGaussianProcess`) on a
countable index set, with the book's constant: if `Var Xₜ ≤ σ²` for all `t`, then
`P(|‖X‖ − E‖X‖| ≥ u) ≤ 2 exp(−u²/(2σ²))` and `P(‖X‖ ≥ u) ≤ 2 exp(−u²/(8 E(‖X‖²)))`.

The finite-dimensional input is the sharp form of Lemma A.2.2,
`GaussianConcentrationSharp.lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp`; the
reduction of a finite Gaussian vector to a Lipschitz image of a standard Gaussian vector and the
integrability of the supremum are taken from `EmpiricalProcess.BorellTIS`, whose statements carry
the weaker Maurey–Pisier constant (`σ` replaced by `(π/2) σ`).

## Main results

* `lintegral_exp_mul_iSup_sub_le_of_finite_sharp`: finite index set,
  `E exp(r (maxᵢ Xᵢ − E maxᵢ Xᵢ)) ≤ exp(r² σ² / 2)`.
* `lintegral_exp_mul_iSup_sub_le_sharp`, `lintegral_exp_mul_iSup_sub_le_of_ae_bddAbove_sharp`:
  the same for `supₜ Xₜ` on a countable index set (integrable supremum, resp. sample paths a.s.
  bounded above).
* `measure_le_iSup_sub_le_sharp`, `measure_iSup_sub_le_neg_le_sharp`,
  `measure_le_abs_iSup_sub_le_sharp`, `hasSubgaussianMGF_iSup_sub_sharp`: the tails of
  `supₜ Xₜ − E supₜ Xₜ` are bounded by `exp(−u²/(2σ²))`; variance proxy `σ²`.
* `lintegral_exp_mul_iSup_abs_sub_le_sharp`, `measure_le_abs_iSup_abs_sub_le_sharp`,
  `measure_le_iSup_abs_sub_le_sharp`: the same for `‖X‖ = supₜ |Xₜ|`
  (**Proposition A.2.1, second inequality**).
* `measure_le_iSup_abs_le_sharp`: **Proposition A.2.1, third inequality**,
  `P(‖X‖ ≥ u) ≤ 2 exp(−u²/(8 E(‖X‖²)))`, with `‖X‖²` integrable.
* `abs_median_sub_integral_iSup_le_sharp`: every median of `supₜ Xₜ` is within
  `2 |σ| √(log 2 / 2)` of the mean.
* `integral_sq_iSup_sub_le_sharp`: `E (supₜ Xₜ − E supₜ Xₜ)² ≤ σ²`.

## Deviations from the book

* **Hypotheses.** As in `EmpiricalProcess.BorellTIS`: a countable index set instead of a separable
  process; a.s. boundedness of the sample paths and a bound `σ² ≥ supₜ Var Xₜ` instead of a finite
  median (from which the book deduces `σ²(X) < ∞`); no centring. The integrability of `‖X‖` and of
  `‖X‖²` is proved.
* **Third inequality.** `E‖X‖²` is read as `E(‖X‖²)`; the proof uses `σ²(X) ≤ E(‖X‖²)`, which
  fails for `(E‖X‖)²` (a single `N(0, 1)` variable has `σ² = 1 > 2/π = (E|Z|)²`). Here every
  `Var Xₜ ≤ E Xₜ² ≤ E(‖X‖²)` is used, so no centring is needed.
* **Inequalities.** Tail events `≥ u` rather than `> u` (stronger).

## Not formalized

Separable processes on uncountable index sets, and Propositions A.2.3–A.2.4. The first
inequality of Proposition A.2.1 (deviations from the median, via the Gaussian isoperimetric
inequality, Corollary A.2.12) and the uniqueness of the median are in
`EmpiricalProcess.Probability.GaussianIsoperimetry`, with the isoperimetric inequality as a
hypothesis.
-/

namespace EmpiricalProcess
namespace BorellTISSharp

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open GaussianConcentration GaussianLipschitz GaussianConcentrationSharp BorellTIS
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Finite index sets -/

/-- **Borell's inequality, moment generating function form, finite index set, sharp constant**
(vdV&W (2023), Proposition A.2.1, p. 603): for a Gaussian process `(Xᵢ)` on a finite nonempty
index set with `Var Xᵢ ≤ σ²`, `E exp(r (maxᵢ Xᵢ − E maxᵢ Xᵢ)) ≤ exp(r² σ² / 2)` for every real
`r`. The process need not be centered. -/
theorem lintegral_exp_mul_iSup_sub_le_of_finite_sharp {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ i, Var[X i; P] ≤ σ ^ 2)
    (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ i, X i ω) - ∫ ω', ⨆ i, X i ω' ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (r ^ 2 * σ ^ 2 / 2)) := by
  obtain ⟨h, hh, hlaw⟩ := exists_lipschitzWith_map_iSup_eq hX hσ
  have hM : AEMeasurable (fun ω => ⨆ i, X i ω) P := AEMeasurable.iSup hX.aemeasurable
  have hint : ∫ ω, (⨆ i, X i ω) ∂P = ∫ x, h x ∂stdGaussian (EuclideanSpace ℝ ι) :=
    calc ∫ ω, (⨆ i, X i ω) ∂P = ∫ y, y ∂(P.map fun ω => ⨆ i, X i ω) :=
          (integral_map hM aestronglyMeasurable_id).symm
      _ = ∫ y, y ∂((stdGaussian (EuclideanSpace ℝ ι)).map h) := by rw [hlaw]
      _ = _ := integral_map hh.continuous.measurable.aemeasurable aestronglyMeasurable_id
  have hmeas : Measurable fun y : ℝ =>
      ENNReal.ofReal (Real.exp (r * (y - ∫ x, h x ∂stdGaussian (EuclideanSpace ℝ ι)))) := by
    fun_prop
  rw [hint, ← lintegral_map' hmeas.aemeasurable hM, hlaw,
    lintegral_map hmeas hh.continuous.measurable]
  have := lintegral_exp_mul_sub_integral_le_of_lipschitzWith_sharp hh r
  rwa [Real.coe_nnabs, sq_abs] at this

/-! ### Countable index sets -/

section Countable

variable {T : Type*}

/-- **Borell's inequality, moment generating function form, sharp constant** (vdV&W (2023),
Proposition A.2.1, p. 603). Let `(Xₜ)_{t ∈ T}` be a Gaussian process on a countable nonempty
index set with `Var Xₜ ≤ σ²` for all `t`, whose sample paths are a.s. bounded above and whose
supremum is integrable. Then `E exp(r (supₜ Xₜ − E supₜ Xₜ)) ≤ exp(r² σ² / 2)` for every
real `r`. The proof follows the book: finite index sets exhausting `T`, monotone convergence for
the means and Fatou's lemma for the moment generating functions. -/
theorem lintegral_exp_mul_iSup_sub_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω))
    (hint : Integrable (fun ω => ⨆ t, X t ω) P) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (r ^ 2 * σ ^ 2 / 2)) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat T
  set I : ℕ → Finset T := fun n => (Finset.range (n + 1)).image e with hI
  have hmem : ∀ n, e n ∈ I n := fun n =>
    Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), rfl⟩
  have hmem0 : ∀ n, e 0 ∈ I n := fun n =>
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos n), rfl⟩
  have hIne : ∀ n, Nonempty (I n) := fun n => ⟨⟨e 0, hmem0 n⟩⟩
  have hImono : Monotone I := fun m n hmn =>
    Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
  set M : Ω → ℝ := fun ω => ⨆ t, X t ω with hMdef
  set Mn : ℕ → Ω → ℝ := fun n ω => ⨆ t : I n, X t ω with hMndef
  have hmono : ∀ ω, Monotone fun n => Mn n ω := fun ω m n hmn => by
    have := hIne m
    exact ciSup_le fun t => le_ciSup_of_le (Set.finite_range _).bddAbove
      (⟨t, hImono hmn t.2⟩ : I n) le_rfl
  have hle : ∀ ω, BddAbove (range fun t => X t ω) → ∀ n, Mn n ω ≤ M ω := fun ω hb n => by
    have := hIne n
    exact ciSup_le fun t => le_ciSup hb t.1
  have hge : ∀ ω n, X (e 0) ω ≤ Mn n ω := fun ω n =>
    le_ciSup (Set.finite_range fun t : I n => X t ω).bddAbove (⟨e 0, hmem0 n⟩ : I n)
  have htend : ∀ ω, BddAbove (range fun t => X t ω) →
      Tendsto (fun n => Mn n ω) atTop (𝓝 (M ω)) := by
    intro ω hb
    have hb' : BddAbove (range fun n => Mn n ω) :=
      ⟨M ω, by rintro _ ⟨n, rfl⟩; exact hle ω hb n⟩
    convert tendsto_atTop_ciSup (hmono ω) hb' using 2
    refine le_antisymm (ciSup_le fun t => ?_) (ciSup_le fun n => hle ω hb n)
    obtain ⟨n, rfl⟩ := he t
    exact (le_ciSup (Set.finite_range fun t : I n => X t ω).bddAbove
      (⟨e n, hmem n⟩ : I n)).trans (le_ciSup hb' n)
  have hXm : ∀ t, AEMeasurable (X t) P := hX.aemeasurable
  have hMnm : ∀ n, AEMeasurable (Mn n) P := fun n => AEMeasurable.iSup fun t => hXm t.1
  have hX0 : Integrable (X (e 0)) P := (hX.hasGaussianLaw_eval _).integrable
  have hMni : ∀ n, Integrable (Mn n) P := fun n =>
    Integrable.mono' (hX0.abs.add hint.abs) (hMnm n).aestronglyMeasurable (by
      filter_upwards [hbdd] with ω hb
      have h1 := hge ω n
      have h2 := hle ω hb n
      rw [Real.norm_eq_abs]
      show |Mn n ω| ≤ |X (e 0) ω| + |M ω|
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (X (e 0) ω), abs_nonneg (M ω)]
      · linarith [le_abs_self (M ω), abs_nonneg (X (e 0) ω)])
  have hE : Tendsto (fun n => ∫ ω, Mn n ω ∂P) atTop (𝓝 (∫ ω, M ω ∂P)) :=
    integral_tendsto_of_tendsto_of_monotone hMni hint (ae_of_all _ hmono)
      (by filter_upwards [hbdd] with ω hb using htend ω hb)
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Real.exp (r * (Mn n ω - ∫ ω', Mn n ω' ∂P))) with hf
  have hfm : ∀ n, AEMeasurable (f n) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable
      (((hMnm n).sub aemeasurable_const).const_mul r))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (r * (M ω - ∫ ω', M ω' ∂P))))) := by
    filter_upwards [hbdd] with ω hb
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      (((htend ω hb).sub hE).const_mul r))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (r * (M ω - ∫ ω', M ω' ∂P))) ∂P
      = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P :=
        lintegral_congr_ae (by filter_upwards [hlim] with ω h using h.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' hfm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
        have := hIne n
        exact lintegral_exp_mul_iSup_sub_le_of_finite_sharp
          (hX.comp_right (Subtype.val : I n → T)) (fun t => hσ t.1) r)

/-- The sharp moment generating function bound under a.s. boundedness of the sample paths
from above (the supremum is then integrable, `BorellTIS.integrable_iSup_of_ae_bddAbove`). -/
theorem lintegral_exp_mul_iSup_sub_le_of_ae_bddAbove_sharp [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (r ^ 2 * σ ^ 2 / 2)) :=
  lintegral_exp_mul_iSup_sub_le_sharp hX hσ hbdd (integrable_iSup_of_ae_bddAbove hX hσ hbdd) r

/-- **Borell's inequality, upper tail, sharp constant** (vdV&W (2023), Proposition A.2.1,
p. 603, for `supₜ Xₜ`): under a.s. boundedness from above and `Var Xₜ ≤ σ²`, for `u ≥ 0`,
`P(supₜ Xₜ − E supₜ Xₜ ≥ u) ≤ exp(−u²/(2σ²))`. -/
theorem measure_le_iSup_sub_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P}
      ≤ ENNReal.ofReal (Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by
  have hint := integrable_iSup_of_ae_bddAbove hX hσ hbdd
  have := measure_le_le_of_lintegral_exp_le (hint.aemeasurable.sub aemeasurable_const)
    (K := σ ^ 2 / 2) (by positivity) (fun r _ => by
      have h := lintegral_exp_mul_iSup_sub_le_sharp hX hσ hbdd hint r
      convert h using 3; ring) hu
  convert this using 4
  ring

/-- **Borell's inequality, lower tail, sharp constant**: under the hypotheses of
`measure_le_iSup_sub_le_sharp`, `P(supₜ Xₜ − E supₜ Xₜ ≤ −u) ≤ exp(−u²/(2σ²))` for `u ≥ 0`. -/
theorem measure_iSup_sub_le_neg_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P ≤ -u}
      ≤ ENNReal.ofReal (Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by
  have hint := integrable_iSup_of_ae_bddAbove hX hσ hbdd
  have := measure_le_le_of_lintegral_exp_le
    (X := fun ω => -((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P))
    (hint.aemeasurable.sub aemeasurable_const).neg (K := σ ^ 2 / 2) (by positivity)
    (fun r _ => by
      have h := lintegral_exp_mul_iSup_sub_le_sharp hX hσ hbdd hint (-r)
      convert h using 3 <;> ring_nf) hu
  refine le_of_eq_of_le (congrArg _ ?_) (this.trans_eq ?_)
  · ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hω <;> linarith
  · congr 2; ring

/-- **Borell's inequality, two-sided, sharp constant** (vdV&W (2023), Proposition A.2.1, second
inequality, p. 603, for `supₜ Xₜ`): `P(|supₜ Xₜ − E supₜ Xₜ| ≥ u) ≤ 2 exp(−u²/(2σ²))`. -/
theorem measure_le_abs_iSup_sub_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |(⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by
  have hint := integrable_iSup_of_ae_bddAbove hX hσ hbdd
  have := measure_le_abs_le_of_lintegral_exp_le (hint.aemeasurable.sub aemeasurable_const)
    (K := σ ^ 2 / 2) (by positivity) (fun r => by
      have h := lintegral_exp_mul_iSup_sub_le_sharp hX hσ hbdd hint r
      convert h using 3; ring) hu
  convert this using 4
  ring

/-- `supₜ Xₜ − E supₜ Xₜ` has a sub-Gaussian moment generating function with variance proxy
`σ²` (sharp constant), when the sample paths are a.s. bounded above. -/
theorem hasSubgaussianMGF_iSup_sub_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) :
    HasSubgaussianMGF (fun ω => (⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P)
      ⟨σ ^ 2, sq_nonneg σ⟩ P :=
  hasSubgaussianMGF_of_lintegral_exp_le
    ((integrable_iSup_of_ae_bddAbove hX hσ hbdd).aemeasurable.sub aemeasurable_const) _
    fun r => by
      have h := lintegral_exp_mul_iSup_sub_le_of_ae_bddAbove_sharp hX hσ hbdd r
      convert h using 3
      show σ ^ 2 * r ^ 2 / 2 = r ^ 2 * σ ^ 2 / 2
      ring

end Countable

/-! ### The supremum norm `‖X‖ = supₜ |Xₜ|` -/

section Norm

variable {T : Type*}

/-- **Borell's inequality for `‖X‖ = supₜ |Xₜ|`, moment generating function form, sharp
constant** (vdV&W (2023), Proposition A.2.1, p. 603): for a Gaussian process on a countable
nonempty index set with `Var Xₜ ≤ σ²` and a.s. bounded `t ↦ |Xₜ|`,
`E exp(r (‖X‖ − E‖X‖)) ≤ exp(r² σ² / 2)`. -/
theorem lintegral_exp_mul_iSup_abs_sub_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (r * ((⨆ t, |X t ω|) - ∫ ω', ⨆ t, |X t ω'| ∂P))) ∂P
      ≤ ENNReal.ofReal (Real.exp (r ^ 2 * σ ^ 2 / 2)) := by
  set Z : T × Bool → Ω → ℝ := fun p ω => (if p.2 then 1 else -1 : ℝ) * X p.1 ω with hZdef
  have hZ : IsGaussianProcess Z P :=
    (hX.comp_right Prod.fst).smul (fun p : T × Bool => if p.2 then (1 : ℝ) else -1)
  have hZσ : ∀ p, Var[Z p; P] ≤ σ ^ 2 := by
    rintro ⟨t, b⟩
    have h := variance_const_mul (if b then (1 : ℝ) else -1) (X t) P
    cases b <;> simp only [hZdef, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      rw [h] <;> simpa using hσ t
  have hpt := hbdd.mono fun ω hb => bddAbove_and_iSup_signed_eq hb
  have heq : ∀ᵐ ω ∂P, (⨆ p, Z p ω) = ⨆ t, |X t ω| := hpt.mono fun ω h => h.2
  have h := lintegral_exp_mul_iSup_sub_le_of_ae_bddAbove_sharp hZ hZσ
    (hpt.mono fun ω h => h.1) r
  rw [integral_congr_ae heq] at h
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [heq] with ω hω
  rw [hω]

/-- **Proposition A.2.1, second inequality, sharp constant** (vdV&W (2023), p. 603), for
`‖X‖ = supₜ |Xₜ|` on a countable index set: if `‖X‖ < ∞` a.s. and `Var Xₜ ≤ σ²`, then
`E‖X‖ < ∞` (`BorellTIS.integrable_iSup_abs_of_ae_bddAbove`) and for `u ≥ 0`,
`P(|‖X‖ − E‖X‖| ≥ u) ≤ 2 exp(−u²/(2σ²))`. -/
theorem measure_le_abs_iSup_abs_sub_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |(⨆ t, |X t ω|) - ∫ ω', ⨆ t, |X t ω'| ∂P|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by
  have hint := integrable_iSup_abs_of_ae_bddAbove hX hσ hbdd
  have := measure_le_abs_le_of_lintegral_exp_le (hint.aemeasurable.sub aemeasurable_const)
    (K := σ ^ 2 / 2) (by positivity) (fun r => by
      have h := lintegral_exp_mul_iSup_abs_sub_le_sharp hX hσ hbdd r
      convert h using 3; ring) hu
  convert this using 4
  ring

/-- Upper tail of `‖X‖`, sharp constant: `P(‖X‖ − E‖X‖ ≥ u) ≤ exp(−u²/(2σ²))` for `u ≥ 0`. -/
theorem measure_le_iSup_abs_sub_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ (⨆ t, |X t ω|) - ∫ ω', ⨆ t, |X t ω'| ∂P}
      ≤ ENNReal.ofReal (Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by
  have hint := integrable_iSup_abs_of_ae_bddAbove hX hσ hbdd
  have := measure_le_le_of_lintegral_exp_le (hint.aemeasurable.sub aemeasurable_const)
    (K := σ ^ 2 / 2) (by positivity) (fun r _ => by
      have h := lintegral_exp_mul_iSup_abs_sub_le_sharp hX hσ hbdd r
      convert h using 3; ring) hu
  convert this using 4
  ring

end Norm

/-! ### Medians and second moments -/

section Consequences

variable {T : Type*}

/-- **A median of the supremum is within `2 σ √(log 2 / 2) = σ √(2 log 2)` of its mean**
(sharp-constant form of `BorellTIS.abs_median_sub_integral_iSup_le`): for a Gaussian process on
a countable nonempty index set with `Var Xₜ ≤ σ²` whose sample paths are a.s. bounded above,
every median `m` of `supₜ Xₜ` satisfies `|m − E supₜ Xₜ| ≤ 2 |σ| √(log 2 / 2)` (`≈ 1.18 |σ|`). -/
theorem abs_median_sub_integral_iSup_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) {m : ℝ}
    (hm1 : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, X t ω}) (hm2 : 2⁻¹ ≤ P {ω | (⨆ t, X t ω) ≤ m}) :
    |m - ∫ ω, ⨆ t, X t ω ∂P| ≤ 2 * |σ| * √(Real.log 2 / 2) := by
  have key : ∀ ε : ℝ, 0 < ε →
      |m - ∫ ω, ⨆ t, X t ω ∂P| ≤ 2 * (|σ| + ε) * √(Real.log 2 / 2) := fun ε hε => by
    have hs : 0 < |σ| + ε := by positivity
    have hσ' : ∀ t, Var[X t; P] ≤ (|σ| + ε) ^ 2 := fun t => (hσ t).trans (by
      rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) (by linarith) 2)
    have hs' : 0 < 2 * (|σ| + ε) / π := by positivity
    have hconv : ∀ u : ℝ, -(u ^ 2 / (2 * (|σ| + ε) ^ 2))
        = -(2 * u ^ 2 / (π ^ 2 * (2 * (|σ| + ε) / π) ^ 2)) := fun u => by
      field_simp
    have h := abs_sub_integral_le_of_tails (Y := fun ω => ⨆ t, X t ω) hs'
      (fun u hu => (measure_le_iSup_sub_le_sharp hX hσ' hbdd hu).trans_eq (by rw [hconv]))
      (fun u hu => (measure_iSup_sub_le_neg_le_sharp hX hσ' hbdd hu).trans_eq
        (by rw [hconv])) hm1 hm2
    refine h.trans_eq ?_
    field_simp
  have hc : Continuous fun ε : ℝ => 2 * (|σ| + ε) * √(Real.log 2 / 2) := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- **Second moment of the supremum, sharp constant**: for a Gaussian process on a countable
nonempty index set with `Var Xₜ ≤ σ²` whose sample paths are a.s. bounded above,
`E (supₜ Xₜ − E supₜ Xₜ)² ≤ σ²` (the Gaussian Poincaré bound for the supremum). -/
theorem integral_sq_iSup_sub_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => X t ω)) :
    Integrable (fun ω => ((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P) ^ 2) P ∧
      ∫ ω, ((⨆ t, X t ω) - ∫ ω', ⨆ t, X t ω' ∂P) ^ 2 ∂P ≤ σ ^ 2 := by
  have := hX.isProbabilityMeasure
  have hint := integrable_iSup_of_ae_bddAbove hX hσ hbdd
  have h := integral_sq_le_of_lintegral_exp_le (s := 2 * σ / π)
    (hint.aemeasurable.sub aemeasurable_const) (fun r => by
      have h := lintegral_exp_mul_iSup_sub_le_sharp hX hσ hbdd hint r
      convert h using 3
      field_simp
      ring)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp
  ring

/-- **Proposition A.2.1, third inequality** (vdV&W (2023), p. 603): for a Gaussian process on a
countable nonempty index set with a.s. bounded `t ↦ |Xₜ|` and `Var Xₜ ≤ σ²` for some `σ`,
`‖X‖²` is integrable and `P(‖X‖ ≥ u) ≤ 2 exp(−u²/(8 E‖X‖²))` for `u ≥ 0`, where
`‖X‖ = supₜ |Xₜ|` and `E‖X‖²` is `E(‖X‖²)`.

The proof is the book's: the second inequality with `σ²` replaced by `E(‖X‖²)`, which bounds
every `Var Xₜ ≤ E Xₜ²`, for `u ≥ 2 E‖X‖`, and the trivial bound `P ≤ 1 ≤ 2 e^{−1/2}` for
`u < 2 E‖X‖` (using `(E‖X‖)² ≤ E(‖X‖²)`). The hypothesis `Var Xₜ ≤ σ²` (with any `σ`) replaces
the book's finite median and is used only for the integrability of `‖X‖` and `‖X‖²`; the process
need not be centered. -/
theorem measure_le_iSup_abs_le_sharp [Countable T] [Nonempty T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun ω => (⨆ t, |X t ω|) ^ 2) P ∧
      P {ω | u ≤ ⨆ t, |X t ω|}
        ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (8 * ∫ ω, (⨆ t, |X t ω|) ^ 2 ∂P)))) := by
  have := hX.isProbabilityMeasure
  set S : Ω → ℝ := fun ω => ⨆ t, |X t ω| with hS
  have hSi : Integrable S P := integrable_iSup_abs_of_ae_bddAbove hX hσ hbdd
  set μ := ∫ ω, S ω ∂P with hμ
  -- `(S − μ)²` and `S²` are integrable
  have hsq := integral_sq_le_of_lintegral_exp_le (s := 2 * σ / π)
    (hSi.aemeasurable.sub aemeasurable_const) (fun r => by
      have h := lintegral_exp_mul_iSup_abs_sub_le_sharp hX hσ hbdd r
      convert h using 3
      field_simp
      ring)
  have hS2 : Integrable (fun ω => S ω ^ 2) P := by
    have : (fun ω => S ω ^ 2) = fun ω => (S ω - μ) ^ 2 + (2 * μ * (S ω - μ) + μ ^ 2) := by
      funext ω; ring
    rw [this]
    exact hsq.1.add (((hSi.sub (integrable_const μ)).const_mul _).add (integrable_const _))
  refine ⟨hS2, ?_⟩
  set V := ∫ ω, S ω ^ 2 ∂P with hV
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Real.iSup_nonneg fun t => abs_nonneg _
  have hμ0 : 0 ≤ μ := integral_nonneg hS0
  have hV0 : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hSm : MemLp S 2 P := (memLp_two_iff_integrable_sq hSi.aestronglyMeasurable).2 hS2
  have hμV : μ ^ 2 ≤ V := by
    have h := variance_nonneg S P
    rw [variance_eq_sub hSm] at h
    have e : P[S ^ 2] = V := rfl
    linarith
  have hσV : ∀ t, Var[X t; P] ≤ (√V) ^ 2 := by
    intro t
    rw [Real.sq_sqrt hV0]
    refine (variance_le_expectation_sq (hX.aemeasurable t).aestronglyMeasurable).trans ?_
    have hXm : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
    refine integral_mono_ae (hXm.integrable_sq) hS2 ?_
    filter_upwards [hbdd] with ω hb
    show X t ω ^ 2 ≤ S ω ^ 2
    rw [← sq_abs (X t ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_ciSup hb t) 2
  rcases le_or_gt (2 * μ) u with h2 | h2
  · -- the second inequality with `σ² = E‖X‖²`
    have hv : 0 ≤ u - μ := by linarith
    have h := measure_le_iSup_abs_sub_le_sharp hX hσV hbdd hv
    rw [Real.sq_sqrt hV0] at h
    have hsub : {ω | u ≤ S ω} ⊆ {ω | u - μ ≤ S ω - μ} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    refine (measure_mono hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    have h4 : u ^ 2 / 4 ≤ (u - μ) ^ 2 := by nlinarith
    have h5 : u ^ 2 / (8 * V) ≤ (u - μ) ^ 2 / (2 * V) := by
      calc u ^ 2 / (8 * V) = (u ^ 2 / 4) / (2 * V) := by
            rw [div_div]; ring_nf
        _ ≤ (u - μ) ^ 2 / (2 * V) := div_le_div_of_nonneg_right h4 (by positivity)
    have h6 := Real.exp_le_exp.2 (neg_le_neg h5)
    linarith [Real.exp_pos (-(u ^ 2 / (8 * V)))]
  · -- the trivial bound
    have hVpos : 0 < V := by nlinarith
    have h7 : u ^ 2 / (8 * V) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h8 : 1 ≤ 2 * Real.exp (-(u ^ 2 / (8 * V))) := by
      have := Real.add_one_le_exp (-(u ^ 2 / (8 * V)))
      linarith
    exact prob_le_one.trans (ENNReal.one_le_ofReal.2 h8)

end Consequences

/-! ### Non-vacuity -/

section Examples

/-- The sharp two-sided inequality applies to the alternating process `Xₜ(ω) = (−1)ᵗ ω` on
`(ℝ, N(0, 1))`, whose supremum `|ω|` is not Gaussian (`σ = 1`). -/
example {u : ℝ} (hu : 0 ≤ u) :
    gaussianReal 0 1
        {ω | u ≤ |(⨆ t : ℕ, (-1 : ℝ) ^ t * ω) - ∫ ω', ⨆ t : ℕ, (-1 : ℝ) ^ t * ω' ∂gaussianReal 0 1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (2 * 1 ^ 2)))) :=
  measure_le_abs_iSup_sub_le_sharp isGaussianProcess_alternating variance_alternating_le
    (ae_of_all _ fun ω => ⟨|ω|, by
      rintro _ ⟨t, rfl⟩
      rcases neg_one_pow_eq_or ℝ t with h | h
      · simp [h, le_abs_self]
      · simp [h, neg_le_abs]⟩) hu

/-- The sharp second-moment bound for `Xₜ(ω) = ω` on `(ℝ, N(0, 1))`: `E (sup X − E sup X)² ≤ 1`,
the bound is attained since `Var N(0, 1) = 1` (not proved here). -/
example : ∫ ω, ((⨆ _ : ℕ, ω) - ∫ ω', ⨆ _ : ℕ, ω' ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1
    ≤ 1 ^ 2 :=
  (integral_sq_iSup_sub_le_sharp isGaussianProcess_const_id variance_const_id_le
    (ae_of_all _ fun ω => by simp)).2

/-- The third inequality applies to `Xₜ(ω) = ω` on `(ℝ, N(0, 1))` (`‖X‖ = |ω|`). -/
example {u : ℝ} (hu : 0 ≤ u) :
    gaussianReal 0 1 {ω | u ≤ ⨆ _ : ℕ, |ω|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (8 * ∫ ω, (⨆ _ : ℕ, |ω|) ^ 2
          ∂gaussianReal 0 1)))) :=
  (measure_le_iSup_abs_le_sharp isGaussianProcess_const_id variance_const_id_le
    (ae_of_all _ fun ω => by simp) hu).2

end Examples

end BorellTISSharp
end EmpiricalProcess
