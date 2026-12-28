/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Bernstein
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Conditioning on independent data, linear functionals, and Bernstein for means

General tools used by the high-dimensional bootstrap
(`EmpiricalProcess.GaussianApproximation.Bootstrap`); none is specific to that source.

## Main results

* `condExp_indicator_ae_eq_of_indepFun`: if `D` and `e` are independent and `e ∼ ν`, then
  `ω ↦ ν{e' : (D ω, e') ∈ S}` is a version of `P((D, e) ∈ S | σ(D))` (with the set and real
  forms `measure_inter_eq_setLIntegral_of_indepFun`,
  `measureReal_inter_eq_setIntegral_of_indepFun`).
* `strongDual_apply_eq_sum`, `variance_map_strongDual`, `integral_strongDual_eq_zero`: a
  continuous linear functional on `ℝᵖ` is `x ↦ ∑ⱼ cⱼ xⱼ`; for centered square-integrable `U`,
  `Var L(U) = ∑ⱼₖ cⱼ cₖ E UⱼUₖ`.
* `measure_lt_abs_mean_sub_le`: Bernstein's inequality (van der Vaart and Wellner,
  Lemma 2.2.10, `measure_lt_abs_sum_sub_integral_le`) restated for the mean
  `n⁻¹ ∑ᵢ (Yᵢ − EYᵢ)`: `P(|·| > t) ≤ 2 exp(−n t²/(2(v + M t)))`.
* `bernsteinMoment_of_bounded`: `|Yᵢ| ≤ K` a.s. gives Bernstein's moment condition with
  `M = K`, `v = 2K²`; `bernsteinMoment_of_expMoment`: `E e^{|Yᵢ|/B} ≤ 2` gives it with
  `M = B`, `v = 4B²` (the library's own constants).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

/-! ### The conditional law given the data -/

section ConditionalLaw

variable {Ω 𝓓 𝓔 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓓] [MeasurableSpace 𝓔]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Conditioning on independent data, set form.** If the data `D` and the auxiliary variable
`e` are independent and `e` has law `ν`, then for every measurable `S ⊆ 𝓓 × 𝓔` and measurable
`A ⊆ 𝓓`, `P(D ∈ A, (D, e) ∈ S) = ∫_{D ∈ A} ν{e' : (D, e') ∈ S} dP`. -/
theorem measure_inter_eq_setLIntegral_of_indepFun {D : Ω → 𝓓} {e : Ω → 𝓔}
    (hD : Measurable D) (he : Measurable e) (hind : IndepFun D e P) {ν : Measure 𝓔}
    [SFinite ν] (hν : P.map e = ν) {S : Set (𝓓 × 𝓔)} (hS : MeasurableSet S) {A : Set 𝓓}
    (hA : MeasurableSet A) :
    P (D ⁻¹' A ∩ {ω | (D ω, e ω) ∈ S}) = ∫⁻ ω in D ⁻¹' A, ν (Prod.mk (D ω) ⁻¹' S) ∂P := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable he.aemeasurable).1 hind
  have hDe : Measurable fun ω => (D ω, e ω) := hD.prodMk he
  have hT : MeasurableSet (A ×ˢ (univ : Set 𝓔) ∩ S) := (hA.prod MeasurableSet.univ).inter hS
  have e1 : D ⁻¹' A ∩ {ω | (D ω, e ω) ∈ S}
      = (fun ω => (D ω, e ω)) ⁻¹' (A ×ˢ (univ : Set 𝓔) ∩ S) := by
    ext ω; simp
  have hf : Measurable fun x => ν (Prod.mk x ⁻¹' S) := measurable_measure_prodMk_left hS
  have e2 : (fun x => ν (Prod.mk x ⁻¹' (A ×ˢ (univ : Set 𝓔) ∩ S)))
      = A.indicator fun x => ν (Prod.mk x ⁻¹' S) := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]; congr 1; ext y; simp [hx]
    · rw [indicator_of_notMem hx]; convert measure_empty (μ := ν); ext y; simp [hx]
  rw [e1, ← Measure.map_apply hDe hT, hprod, hν, Measure.prod_apply hT, e2,
    lintegral_indicator hA, setLIntegral_map hA hf hD]

/-- **Conditioning on independent data, real form**:
`P(D ∈ A, (D, e) ∈ S) = ∫_{D ∈ A} ν{e' : (D, e') ∈ S} dP` for a probability law `ν` of `e`. -/
theorem measureReal_inter_eq_setIntegral_of_indepFun {D : Ω → 𝓓} {e : Ω → 𝓔}
    (hD : Measurable D) (he : Measurable e) (hind : IndepFun D e P) {ν : Measure 𝓔}
    [IsProbabilityMeasure ν] (hν : P.map e = ν) {S : Set (𝓓 × 𝓔)} (hS : MeasurableSet S)
    {A : Set 𝓓} (hA : MeasurableSet A) :
    P.real (D ⁻¹' A ∩ {ω | (D ω, e ω) ∈ S})
      = ∫ ω in D ⁻¹' A, ν.real (Prod.mk (D ω) ⁻¹' S) ∂P := by
  have hf : Measurable fun x => ν (Prod.mk x ⁻¹' S) := measurable_measure_prodMk_left hS
  rw [measureReal_def, measure_inter_eq_setLIntegral_of_indepFun hD he hind hν hS hA]
  exact (integral_toReal (hf.comp hD).aemeasurable
    (ae_of_all _ fun ω => measure_lt_top _ _)).symm

/-- **The conditional law given independent data** (conditional expectation form): for
independent `D` and `e` with `e ∼ ν`, the function `ω ↦ ν{e' : (D ω, e') ∈ S}` is a version of
`P((D, e) ∈ S | σ(D))`. -/
theorem condExp_indicator_ae_eq_of_indepFun {D : Ω → 𝓓} {e : Ω → 𝓔}
    (hD : Measurable D) (he : Measurable e) (hind : IndepFun D e P) {ν : Measure 𝓔}
    [IsProbabilityMeasure ν] (hν : P.map e = ν) {S : Set (𝓓 × 𝓔)} (hS : MeasurableSet S) :
    (fun ω => ν.real (Prod.mk (D ω) ⁻¹' S))
      =ᵐ[P] P[({ω | (D ω, e ω) ∈ S}).indicator (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap D inferInstance] := by
  have hm : MeasurableSpace.comap D inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hD.comap_le
  have hT : MeasurableSet {ω | (D ω, e ω) ∈ S} := (hD.prodMk he) hS
  have hf : Measurable fun x => ν.real (Prod.mk x ⁻¹' S) :=
    (measurable_measure_prodMk_left hS).ennreal_toReal
  refine ae_eq_condExp_of_forall_setIntegral_eq hm
    ((integrable_const (1 : ℝ)).indicator hT) (fun s _ _ => ?_) (fun s hs _ => ?_) ?_
  · refine (integrable_const (1 : ℝ)).integrableOn.mono' (hf.comp hD).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · obtain ⟨A, hA, rfl⟩ := hs
    rw [← measureReal_inter_eq_setIntegral_of_indepFun hD he hind hν hS hA,
      integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, measureReal_def, Measure.restrict_apply hT, inter_comm]
  · exact (hf.comp (comap_measurable D)).aestronglyMeasurable

end ConditionalLaw

/-! ### Linear functionals on `ℝᵖ` -/

section LinearFunctional

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma strongDual_apply_eq_sum (L : StrongDual ℝ (Fin p → ℝ)) (x : Fin p → ℝ) :
    L x = ∑ j, L (fun i => if j = i then 1 else 0) * x j := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- For a vector `U` with square-integrable centered coordinates,
`Var L(U) = ∑ⱼₖ cⱼ cₖ E UⱼUₖ` with `cⱼ = L(eⱼ)`. -/
lemma variance_map_strongDual {U : Ω → Fin p → ℝ} (hU : AEMeasurable U P)
    (hm : ∀ j, MemLp (fun ω => U ω j) 2 P) (h0 : ∀ j, ∫ ω, U ω j ∂P = 0)
    (L : StrongDual ℝ (Fin p → ℝ)) :
    Var[L; P.map U] = ∑ j, ∑ k, L (fun i => if j = i then 1 else 0)
      * L (fun i => if k = i then 1 else 0) * ∫ ω, U ω j * U ω k ∂P := by
  set c : Fin p → ℝ := fun j => L (fun i => if j = i then 1 else 0) with hc
  rw [variance_map L.continuous.aemeasurable hU]
  have e : (⇑L ∘ U) = fun ω => ∑ j, c j * U ω j := funext fun ω => strongDual_apply_eq_sum L _
  rw [e]
  have hmem : MemLp (fun ω => ∑ j, c j * U ω j) 2 P := by
    have := memLp_finsetSum' (Finset.univ : Finset (Fin p)) fun j _ => (hm j).const_mul (c j)
    convert this using 1; funext ω; simp [Finset.sum_apply]
  have hint : ∀ j k, Integrable (fun ω => U ω j * U ω k) P := fun j k =>
    (hm j).integrable_mul (hm k)
  rw [variance_eq_sub hmem]
  have hmean : ∫ ω, ∑ j, c j * U ω j ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ => ((hm j).integrable one_le_two).const_mul _]
    simp [integral_const_mul, h0]
  rw [hmean]
  simp only [Pi.pow_apply, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => by
    simpa [mul_mul_mul_comm] using (hint j k).const_mul (c j * c k)]
  simp only [zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => by
    simpa [mul_mul_mul_comm] using (hint j k).const_mul (c j * c k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1; funext ω; ring

lemma integral_strongDual_eq_zero (μ : Measure (Fin p → ℝ))
    (hint : ∀ j, Integrable (fun x : Fin p → ℝ => x j) μ) (h0 : ∀ j, ∫ x, x j ∂μ = 0)
    (L : StrongDual ℝ (Fin p → ℝ)) : ∫ x, L x ∂μ = 0 := by
  have e : (fun x => L x) = fun x => ∑ j, L (fun i => if j = i then 1 else 0) * x j :=
    funext fun x => strongDual_apply_eq_sum L x
  rw [e, integral_finsetSum _ fun j _ => (hint j).const_mul _]
  simp [integral_const_mul, h0]

end LinearFunctional

/-! ### Bernstein's inequality for means -/

section BernsteinMean

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Bernstein's inequality for a normalized sum: under the moment condition
`n⁻¹ ∑ᵢ E|Yᵢ|^m ≤ m! M^{m-2} v / 2` (`m ≥ 2`), for `t > 0`,
`P(|n⁻¹ ∑ᵢ (Yᵢ − EYᵢ)| > t) ≤ 2 exp(−n t²/(2(v + M t)))`. -/
lemma measure_lt_abs_mean_sub_le (hn : 0 < n) {Y : Fin n → Ω → ℝ} (hind : iIndepFun Y P)
    (hY : ∀ i, Measurable (Y i)) {M v : ℝ}
    (hmom : ∀ m : ℕ, 2 ≤ m → ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P ≤
      ENNReal.ofReal (m ! * M ^ (m - 2) * v / 2)) {t : ℝ} (ht : 0 < t) :
    P {ω | t < |(n : ℝ)⁻¹ * ∑ i, (Y i ω - ∫ ω', Y i ω' ∂P)|}
      ≤ ENNReal.ofReal (2 * exp (-(1 / 2) * (n * t ^ 2 / (v + M * t)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := measure_lt_abs_sum_sub_integral_le hind (fun i => (hY i).aemeasurable)
    (M := M) (v := v) (by simpa only [Fintype.card_fin] using hmom) (mul_pos hn' ht)
  rw [Fintype.card_fin] at h
  have hset : {ω | t < |(n : ℝ)⁻¹ * ∑ i, (Y i ω - ∫ ω', Y i ω' ∂P)|}
      = {ω | n * t < |∑ i, (Y i ω - ∫ ω', Y i ω' ∂P)|} := by
    ext ω
    simp only [mem_ofPred_eq, abs_mul, abs_inv, Nat.abs_cast]
    rw [← div_eq_inv_mul, lt_div_iff₀ hn', mul_comm]
  have he : (n * t) ^ 2 / (n * v + M * (n * t)) = n * t ^ 2 / (v + M * t) := by
    rw [show n * v + M * (n * t) = n * (v + M * t) by ring, mul_pow, sq (n : ℝ), mul_assoc,
      mul_div_mul_left _ _ hn'.ne']
  rw [hset]
  rw [he] at h
  exact h

/-- Bernstein's moment condition for bounded variables: if `|Yᵢ| ≤ K` a.s., then
`n⁻¹ ∑ᵢ E|Yᵢ|^m ≤ m! K^{m-2} (2K²)/2` for `m ≥ 2` (constants `M = K`, `v = 2K²`). -/
lemma bernsteinMoment_of_bounded {Y : Fin n → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ K) (m : ℕ) (hm : 2 ≤ m) :
    ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P
      ≤ ENNReal.ofReal (m ! * K ^ (m - 2) * (2 * K ^ 2) / 2) := by
  have hi : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal (K ^ m) := fun i => by
    calc ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P ≤ ∫⁻ _, ENNReal.ofReal (K ^ m) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hbd i] with ω hω
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hω m)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hK' : K ^ m ≤ m ! * K ^ (m - 2) * (2 * K ^ 2) / 2 := by
    have e : K ^ m = K ^ (m - 2) * K ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hm]
    have h1 : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
    rw [e]
    have : 0 ≤ K ^ (m - 2) * K ^ 2 := by positivity
    nlinarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P
      ≤ ((n : ℝ≥0∞))⁻¹ * ∑ _i : Fin n, ENNReal.ofReal (K ^ m) := by gcongr with i; exact hi i
    _ = ENNReal.ofReal (K ^ m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.inv_mul_cancel_left (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hK'

omit [IsProbabilityMeasure P] in
/-- Bernstein's moment condition from an exponential moment (the form of [CCK17]'s (E.1),
p. 2314): if `E e^{|Yᵢ|/B} ≤ 2` for all `i` (`B > 0`), then
`n⁻¹ ∑ᵢ E|Yᵢ|^m ≤ m! B^{m-2} (4B²)/2` for `m ≥ 2` (constants `M = B`, `v = 4B²`, the library's
own), from `t^m/m! ≤ e^t`. -/
lemma bernsteinMoment_of_expMoment {Y : Fin n → Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hi : ∀ i, Integrable (fun ω => rexp (|Y i ω| / B)) P)
    (h2 : ∀ i, ∫ ω, rexp (|Y i ω| / B) ∂P ≤ 2) (m : ℕ) (hm : 2 ≤ m) :
    ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P
      ≤ ENNReal.ofReal (m ! * B ^ (m - 2) * (4 * B ^ 2) / 2) := by
  have hc : (0 : ℝ) ≤ m ! * B ^ m := by positivity
  have hi' : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal (2 * (m ! * B ^ m)) := fun i => by
    calc ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (m ! * B ^ m) * ENNReal.ofReal (rexp (|Y i ω| / B)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
            ← ENNReal.ofReal_mul hc]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := Real.pow_div_factorial_le_exp (|Y i ω| / B) (div_nonneg (abs_nonneg _) hB.le) m
          have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
          rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
          nlinarith [pow_pos hB m]
      _ = ENNReal.ofReal (m ! * B ^ m) * ENNReal.ofReal (∫ ω, rexp (|Y i ω| / B) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ fun ω => (Real.exp_pos _).le)]
      _ ≤ ENNReal.ofReal (m ! * B ^ m) * ENNReal.ofReal 2 := by
          gcongr; exact h2 i
      _ = ENNReal.ofReal (2 * (m ! * B ^ m)) := by
          rw [← ENNReal.ofReal_mul hc, mul_comm]
  have he : 2 * (m ! * B ^ m) = m ! * B ^ (m - 2) * (4 * B ^ 2) / 2 := by
    have e : B ^ m = B ^ (m - 2) * B ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hm]
    rw [e]; ring
  rw [← he]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P
      ≤ ((n : ℝ≥0∞))⁻¹ * ∑ _i : Fin n, ENNReal.ofReal (2 * (m ! * B ^ m)) := by
        gcongr with i; exact hi' i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.inv_mul_cancel_left (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)]

end BernsteinMean

end EmpiricalProcess
