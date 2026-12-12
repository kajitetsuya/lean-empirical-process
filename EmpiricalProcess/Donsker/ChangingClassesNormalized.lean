/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.BracketingArrays
import EmpiricalProcess.Bracketing.L2Donsker

/-!
# Theorem 2.11.25 under the book's normalized bracketing condition

van der Vaart and Wellner (2023), §2.11.3, **Theorem 2.11.25** (pp. 311–312). For each `n` let
`𝓕ₙ = {f_{n,t} : t ∈ T}` be measurable functions with envelopes `Fₙ`. Besides (2.11.23), the book
assumes the *normalized* bracketing condition
`∫₀^{δₙ} √(log N_[](ε ‖Fₙ‖_{P,2}, 𝓕ₙ, L₂(P))) dε → 0` for every `δₙ ↓ 0`, where (2.11.23)
includes `P Fₙ² = O(1)`. The library's `exists_weakConv_changingClasses_of_bracketing` assumes
instead the unnormalized condition `J_[](δₙ, 𝓕ₙ, L₂(P)) → 0`, with the integrand
`√(1 + log N)` of `l2BracketingIntegral`. This file compares the two and proves the theorem under
the book's condition.

## Main declarations

* `sqrtLogIntegrand_mono`: `√(log N)` is monotone in `N`.
* `normalizedL2BracketingIntegral P δ F 𝓕 = ∫₀^δ √(log N_[](ε ‖F‖_{P,2}, 𝓕, L₂(P))) dε`, the
  book's normalized integral.
* `l2BracketingIntegral_le_normalized`: for `C ≥ 1` with `‖F‖_{P,2} ≤ C`,
  `J_[](δ, 𝓕, L₂(P)) ≤ δ + C · ∫₀^δ √(log N_[](ε ‖F‖_{P,2}, 𝓕, L₂(P))) dε` (`δ ≥ 0`).
* `tendsto_l2BracketingIntegral_of_normalized`: under `‖Fₙ‖_{P,2} = O(1)` the book's condition
  implies the unnormalized one, for every `δₙ ↓ 0`.
* `exists_weakConv_changingClasses_of_normalizedBracketing`: **Theorem 2.11.25** under the
  book's normalized condition.
* `exists_weakConv_changingClasses_of_normalizedBracketing_cos`: non-vacuity (one function); an
  infinite class (`{1{· ≤ t} : t ∈ [0, 1]}`, the classical Donsker theorem) is
  `exists_weakConv_changingClasses_of_normalizedBracketing_edf` in
  `EmpiricalProcess.Donsker.BracketingArraysPartitionExamples`.

## Relation to the book

* The book's proof of Theorem 2.11.24 (p. 312) replaces `Fₙ` by `Fₙ ∨ 1`; the comparison here
  does the same through the constant `C = max(1, sup ‖Fₙ‖_{P,2})`: the change of variables
  `ε = C s` turns `∫₀^δ √(log N_[](ε)) dε` into `C ∫₀^{δ/C} √(log N_[](C s)) ds`, and
  `N_[](C s) ≤ N_[](s ‖Fₙ‖_{P,2})`, `δ/C ≤ δ`. The integrand `√(1 + log N)` adds at most `δ`.
* Only this direction is formalized. The library's theorem is stated with the unnormalized
  condition, and the book's form is derived from it as a corollary.
* `P Fₙ² = O(1)` is used as `‖Fₙ‖_{P,2} ≤ C` for all large `n`. As in
  `exists_weakConv_changingClasses_of_bracketing`, `Fₙ ∈ L₂(P)` is assumed for every `n` (the
  book's `O(1)` allows finitely many exceptions), and `Fₙ` is measurable (the book's `P*`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

theorem sqrtLogIntegrand_mono {N N' : ℕ∞} (h : N ≤ N') :
    sqrtLogIntegrand N ≤ sqrtLogIntegrand N' := by
  by_cases hN' : N' = ⊤
  · simp [sqrtLogIntegrand, hN']
  have hN : N ≠ ⊤ := ne_top_of_le_ne_top hN' h
  have hle : N.toNat ≤ N'.toNat := ENat.toNat_le_toNat h hN'
  simp only [sqrtLogIntegrand, hN, hN', ite_false]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  rcases Nat.eq_zero_or_pos N.toNat with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)

/-- `√(log N) = 0` for `N ≤ 1`. -/
theorem sqrtLogIntegrand_eq_zero_of_le_one {N : ℕ∞} (h : N ≤ 1) : sqrtLogIntegrand N = 0 := by
  refine le_antisymm ((sqrtLogIntegrand_mono h).trans ?_) zero_le
  simp [sqrtLogIntegrand]

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A single measurable square-integrable function has `N_[](ε, {g}, L₂(P)) ≤ 1` for `ε > 0`
(the bracket `[g, g]`). -/
theorem l2BracketingNumber_singleton_le_one (P : Measure 𝒳) {g : 𝒳 → ℝ} (hg : Measurable g)
    (hg2 : MemLp g 2 P) {ε : ℝ≥0∞} (hε : 0 < ε) : l2BracketingNumber P ε {g} ≤ 1 := by
  refine iInf₂_le_of_le 1 ⟨fun _ => (g, g), fun _ => ⟨⟨hg, hg, hg2, hg2⟩, le_rfl, ?_⟩,
    fun f hf => ⟨0, by rw [mem_singleton_iff.1 hf], by rw [mem_singleton_iff.1 hf]⟩⟩ ?_
  · simpa [l2BracketSize] using hε
  · simp

/-- **The normalized bracketing integral of Theorem 2.11.25** (van der Vaart and Wellner (2023),
p. 312): `∫₀^δ √(log N_[](ε ‖F‖_{P,2}, 𝓕, L₂(P))) dε`, in extended values, with the book's
integrand `√(log N)` (`sqrtLogIntegrand`). -/
noncomputable def normalizedL2BracketingIntegral (P : Measure 𝒳) (δ : ℝ) (F : 𝒳 → ℝ)
    (𝓕 : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc 0 δ,
    sqrtLogIntegrand (l2BracketingNumber P (ENNReal.ofReal ε * eLpNorm F 2 P) 𝓕)

/-- **Normalized versus unnormalized bracketing integrals** (the comparison behind Theorem
2.11.25, p. 312): if `C ≥ 1` and `‖F‖_{P,2} ≤ C`, then for `δ ≥ 0`
`J_[](δ, 𝓕, L₂(P)) ≤ δ + C ∫₀^δ √(log N_[](ε ‖F‖_{P,2}, 𝓕, L₂(P))) dε`. -/
theorem l2BracketingIntegral_le_normalized (P : Measure 𝒳) {δ : ℝ} (hδ : 0 ≤ δ) {F : 𝒳 → ℝ}
    {C : ℝ} (hC : 1 ≤ C) (hFC : eLpNorm F 2 P ≤ ENNReal.ofReal C) (𝓕 : Set (𝒳 → ℝ)) :
    l2BracketingIntegral P δ 𝓕 ≤
      ENNReal.ofReal δ + ENNReal.ofReal C * normalizedL2BracketingIntegral P δ F 𝓕 := by
  have hC0 : 0 < C := one_pos.trans_le hC
  set g : ℝ → ℝ≥0∞ := fun ε => sqrtLogIntegrand (l2BracketingNumber P (ENNReal.ofReal ε) 𝓕)
  have h1 : l2BracketingIntegral P δ 𝓕 ≤ ∫⁻ ε in Ioc 0 δ, (1 + g ε) :=
    lintegral_mono fun ε => entropyIntegrand_le_one_add_sqrtLogIntegrand _
  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul, Real.volume_Ioc,
    sub_zero] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  have hδC : δ = C * (δ / C) := by field_simp
  calc ∫⁻ ε in Ioc 0 δ, g ε
      = ENNReal.ofReal C * ∫⁻ s in Ioc 0 (δ / C), g (C * s) := by
        rw [← setLIntegral_Ioc_mul g hC0, ← hδC]
    _ ≤ ENNReal.ofReal C * ∫⁻ s in Ioc 0 δ, g (C * s) := by
        gcongr
        exact div_le_self hδ hC
    _ ≤ ENNReal.ofReal C * normalizedL2BracketingIntegral P δ F 𝓕 := by
        gcongr
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => sqrtLogIntegrand_mono ?_
        refine bracketingNumber_antitone_radius ?_
        rw [mul_comm C s, ENNReal.ofReal_mul hs.1.le]
        gcongr

/-- **The book's normalized condition implies the unnormalized one** (Theorem 2.11.25, p. 312):
if `‖Fₙ‖_{P,2} ≤ C` for all large `n` and
`∫₀^{δₙ} √(log N_[](ε ‖Fₙ‖_{P,2}, 𝓕ₙ, L₂(P))) dε → 0` for every `δₙ ↓ 0`, then
`J_[](δₙ, 𝓕ₙ, L₂(P)) → 0` for every `δₙ ↓ 0`. -/
theorem tendsto_l2BracketingIntegral_of_normalized (P : Measure 𝒳) {𝓕 : ℕ → Set (𝒳 → ℝ)}
    {F : ℕ → 𝒳 → ℝ} {C : ℝ} (hFC : ∀ᶠ n in atTop, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => normalizedL2BracketingIntegral P (δ n) (F n) (𝓕 n)) atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => l2BracketingIntegral P (δ n) (𝓕 n)) atTop (𝓝 0) := by
  set C' : ℝ := max C 1
  have hup : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ) +
      ENNReal.ofReal C' * normalizedL2BracketingIntegral P (δ n) (F n) (𝓕 n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_coe_nnreal]
      simpa using ENNReal.tendsto_coe.2 hδ0
    have h2 := ENNReal.Tendsto.const_mul (hJ δ hδa hδp hδ0)
      (a := ENNReal.ofReal C') (Or.inr ENNReal.ofReal_ne_top)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hFC] with n hn
  exact l2BracketingIntegral_le_normalized P (δ n).2 (le_max_right C 1)
    (hn.trans (ENNReal.ofReal_le_ofReal (le_max_left C 1))) _

variable {T : Type*} [PseudoMetricSpace T]

/-- **Theorem 2.11.25 under the book's normalized bracketing condition** (van der Vaart and
Wellner (2023), §2.11.3, pp. 311–312). Let `X₁, X₂, …` be i.i.d. with law `P` and, for each `n`,
let `𝓕ₙ = {f_{n,t} : t ∈ T}` be measurable functions indexed by a totally bounded semimetric
space `(T, ρ)`, with measurable square-integrable envelopes `Fₙ ≥ |f_{n,t}|`. Assume (2.11.23)
(p. 311): `‖Fₙ‖_{P,2} ≤ C` for all large `n` (the book's `P Fₙ² = O(1)`), the Lindeberg condition
`P Fₙ² 1{Fₙ > η√n} → 0` and `sup_{ρ(s,t)<δₙ} P(f_{n,s} − f_{n,t})² → 0` for every `δₙ ↓ 0`;
and the book's bracketing condition
`∫₀^{δₙ} √(log N_[](ε ‖Fₙ‖_{P,2}, 𝓕ₙ, L₂(P))) dε → 0` for every `δₙ ↓ 0`. If the covariances
`P f_{n,s} f_{n,t} − P f_{n,s} P f_{n,t}` converge pointwise to `K`, then `𝔾ₙ f_{n,t}` converges
weakly in `ℓ^∞(T)` to a tight Borel law with marginals `N(0, (K(tⱼ, tₗ))ⱼₗ)`, almost all of whose
paths are uniformly `ρ`-continuous.

**Compared with the book.** `Fₙ` is measurable and in `L₂(P)` for every `n` (the book's `P*`
and `O(1)`). **Proof**: the normalized condition implies the unnormalized one
(`tendsto_l2BracketingIntegral_of_normalized`), and the theorem under the unnormalized
condition is `exists_weakConv_changingClasses_of_bracketing` (Theorem 2.11.9 for the array
`f_{n,t}(Xᵢ)/√n`, as in the book). -/
theorem exists_weakConv_changingClasses_of_normalizedBracketing [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (P : Measure 𝒳) [IsProbabilityMeasure P] {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hF2 : ∀ n, MemLp (F n) 2 P)
    (hFO : ∃ C : ℝ, ∀ᶠ n in atTop, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => normalizedL2BracketingIntegral P (δ n) (F n) (range (f n))) atTop
        (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (K s t)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  obtain ⟨C, hC⟩ := hFO
  exact exists_weakConv_changingClasses_of_bracketing hT P hfm hFm hfF hF2 hLind hL2
    (tendsto_l2BracketingIntegral_of_normalized P hC hJ) hK hX

/-! ### Non-vacuity -/

/-- The empirical process `n^{-1/2} ∑ᵢ (cos xᵢ − P cos)` on the one-point index set, as an element
of `ℓ^∞(Unit)`. -/
noncomputable def cosEmpiricalProcess (n : ℕ) (x : Fin n → ℝ) : LInf Unit :=
  ⟨fun _ => (Real.sqrt n)⁻¹ * ∑ i, (Real.cos (x i) -
      ∫ z, Real.cos z ∂(volume.restrict (Icc (0 : ℝ) 1))),
    memℓp_infty (Set.finite_range _).bddAbove⟩

/-- **Non-vacuity of `exists_weakConv_changingClasses_of_normalizedBracketing`**: for the uniform
law on `[0, 1]`, the constant class `f_{n,t} = cos` on `T = Unit`, and the envelope `Fₙ = 1`, every
hypothesis holds (the normalized bracketing integral vanishes since `N_[](ε, {cos}, L₂(P)) ≤ 1`),
and the conclusion is the classical central limit theorem for `cos X`, with limit
`N(0, Var cos X)`. -/
theorem exists_weakConv_changingClasses_of_normalizedBracketing_cos :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf Unit), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
        cosEmpiricalProcess atTop ν ∧
      (∀ k (c : Fin k → Unit) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun _ _ => ∫ z, (Real.cos z - ∫ z', Real.cos z'
              ∂(volume.restrict (Icc (0 : ℝ) 1))) * (Real.cos z - ∫ z', Real.cos z'
              ∂(volume.restrict (Icc (0 : ℝ) 1))) ∂(volume.restrict (Icc (0 : ℝ) 1))))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  set P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hcos2 : MemLp Real.cos 2 P :=
    MemLp.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one z)
  have hone : eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 P = 1 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
    simp
  refine exists_weakConv_changingClasses_of_normalizedBracketing (T := Unit)
    (f := fun _ _ => Real.cos) (F := fun _ _ => 1) (K := fun _ _ => _)
    (X := cosEmpiricalProcess)
    (isCompact_univ.totallyBounded) P (fun _ _ => Real.continuous_cos.measurable)
    (fun _ => measurable_const) (fun _ _ z => Real.abs_cos_le_one z)
    (fun _ => memLp_const 1) ⟨1, Eventually.of_forall fun _ => by rw [hone]; simp⟩
    (fun η hη => ?_) (fun _ _ _ _ => by simp) (fun δ _ _ _ => ?_)
    (fun _ _ => tendsto_const_nhds) (fun _ _ _ => rfl)
  · refine tendsto_const_nhds.congr' ?_
    have hgrow : Tendsto (fun n : ℕ => η * Real.sqrt n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
    filter_upwards [hgrow.eventually_ge_atTop 1] with n hn
    have h0 : {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (1 : ℝ) = 0 :=
      indicator_of_notMem (by simpa using hn) _
    rw [h0, integral_zero]
  · refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine le_antisymm ?_ zero_le
    refine (setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_).trans_eq (lintegral_zero)
    refine le_of_eq (sqrtLogIntegrand_eq_zero_of_le_one ?_)
    rw [range_const]
    refine l2BracketingNumber_singleton_le_one P Real.continuous_cos.measurable hcos2 ?_
    rw [hone, mul_one]
    exact ENNReal.ofReal_pos.2 hε.1

end EmpiricalProcess
