/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KaplanMeier

/-!
# Product-limit formulas (van der Vaart and Wellner (2023), §3.10.5.5)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.5 "The Product Integral", pp. 538–540: the product formula `∏ (1 + ΔA(s))` of p. 538 for
integrators without continuous part, the identity `1 − F = φ(−Λ)` of p. 539, and the
Kaplan–Meier estimator of Example 3.10.33 (p. 540) in its classical product-limit form. The
product integral `φ(A) = prodInt A` is the unique bounded regulated solution of the Volterra
equation `Y(t) = 1 + ∫_{(−∞, t]} Y(s−) dA(s)` (`Statistics/ProductIntegral.lean`, Problem 3.10.5),
and every formula here is proved by checking that the candidate solves this equation and
applying uniqueness (`eq_prodInt`).

## Main declarations

* **Pure-jump integrators** (p. 538, the case `A^c = 0`): `prodInt_eq_prod_of_pureJump`: if
  `A(t) = c + Σ_{s ∈ S, s ≤ t} j(s)` for a finite set `S ⊆ ℝ`, then
  `φ(A)(t) = ∏_{s ∈ S, s ≤ t} (1 + j(s))`; `prodInt_eq_prod_jump`: the same with
  `j(s) = ΔA(s) = A(s) − A(s−)` (`sub_leftLim_pureJump`).
* **`1 − F = φ(−Λ)`** (p. 539): `stoppedHazard P τ` is the cumulative hazard
  `Λ_τ(t) = ∫_{(−∞, t ∧ τ]} dF(s) / (1 − F(s−))` of a probability measure `P` on `ℝ` with
  distribution function `F`, stopped at `τ`; `prodInt_neg_stoppedHazard`: if `F(τ−) < 1`, then
  `φ(−Λ_τ)(t) = 1 − F(t ∧ τ)` for all `t`, so `φ(−Λ_τ) = 1 − F` on `(−∞, τ]`
  (`prodInt_neg_stoppedHazard_of_le`).
* **Kaplan–Meier** (Example 3.10.33): `kaplanMeierMap_eq_prod`: for the map
  `(A, B) ↦ φ(−Λ(A, B))` of `Statistics/KaplanMeier.lean`, if `A` is pure-jump as above and `1/B`
  is bounded, then `φ(−Λ(A, B))(t) = ∏_{s ∈ S, s ≤ t} (1 − j(s)/B(s))`. `kaplanMeierMap_emp`:
  for observations `Z_1, …, Z_n` with censoring indicators `d_i`, the empirical pair
  `(H_n^{uc}, H̄_n)` (`empSubdistLInf`, `empAtRiskLInf`) gives the classical estimator
  `∏_{s ≤ t} (1 − ΔN(s)/Y(s))` over the distinct observed values, `ΔN(s) = Σ_{Z_i = s} d_i`,
  `Y(s) = #{i : Z_i ≥ s}`.
* Tools: `stieltjesInt_pureJump` (`∫_E f dD = Σ_{s ∈ S ∩ E} f(s) j(s)` for pure-jump `D`, any
  `f`) through `vectorMeasure_pureJump` (the Stieltjes measure is `Σ_s j(s) δ_s`);
  Mathlib's `Finset.prod_one_add_ordered` (the telescoping identity); `isRegulated_finsetStep`,
  `leftLim_finsetStep`, `rightLim_finsetStep` (functions `t ↦ Φ(S ∩ (−∞, t])` are regulated
  step functions); `vectorMeasure_smul` (`d(kD) = k dD`); `vectorMeasure_measureReal_Iic` and
  `stieltjesInt_measureReal_Iic` (the Stieltjes measure of `t ↦ c ν(−∞, t]` for a finite measure
  `ν` is `c ν`); `stieltjesInt_cdf` (Stieltjes integrals against a distribution function are
  Lebesgue integrals); `empSubdistLInf_eq_pureJump` (the empirical subdistribution function is
  pure-jump); `coe_nelsonAalenMap_of_abs_le` (the Nelson–Aalen map when only `1/B` is
  bounded).
* Non-vacuity: a jump of size `−1` (`φ(A)` vanishes after it); the hazard identity for `δ₁`
  with `τ = 1` (`F(τ) = 1`, `F(τ−) = 0`, `Λ_τ = 1_{[1, ∞)}`); the Kaplan–Meier estimator for
  two uncensored observations and for three observations with one censored.

## Deviations and generality

* Pure-jump integrators: any finite set of jump points and any real jump sizes (a jump of size
  `−1` is allowed and makes `φ(A)` vanish from there on); the constant `c` is arbitrary (the book
  normalizes `A(0) = 0`). Functions live on `ℝ`, so the product runs over `s ∈ (−∞, t]` instead
  of the book's `(0, t]`.
* `1 − F = φ(−Λ)`: `P` is any probability measure on `ℝ` (the book: a distribution on
  `[0, ∞)`, with `Λ` integrated over `[0, t]`). The book states the identity for all `t`; here
  `Λ` is stopped at a `τ` with `F(τ−) < 1`, which keeps `1/(1 − F(s−))` bounded on the
  integration range, so that `Λ_τ` is of bounded variation and lies in the domain of `prodInt`.
  `F(τ) = 1` is allowed: a distribution with a largest atom `τ` is covered on all of `ℝ` by
  stopping at that atom. The integrand is written with the left limit `F(s−)` as in the book.
* Kaplan–Meier: `B` may vanish (with `1/0 = 0`), so the empirical at-risk proportion needs no
  stopping; the censoring indicators `d_i` may be arbitrary real weights.

The continuous case `φ(A) = exp(A − A(−∞))` and the formula
`φ(A)(t) = ∏_{s ≤ t} (1 + ΔA(s)) exp(A^c(t))` of p. 538 for finitely many jumps are in
`Statistics/ProductIntegralFormula.lean`; integrators with countably many jumps are in
`Statistics/ProductIntegralJumps.lean`.

## Not formalized

* `1 − F = φ(−Λ)` without stopping. If `F(s−) < 1` for all `s` but `F(s−) → 1` (for instance
  `F(τ−) = 1` at a finite `τ` without an atom there, or `F < 1` everywhere), then `Λ` is
  unbounded and not of bounded variation, so only stopped statements fit the `ℓ^∞(ℝ)` encoding
  of `prodInt`.
* (Formalized elsewhere.) The identification of `kaplanMeierMap` at the population pair
  `(H^{uc}, H̄)` with the survival function under independent censoring is
  `kaplanMeierMap_censPair_censLaw` in `Statistics/KaplanMeierSurvival.lean`.

## See also

* The product-limit representation `lim ∏ (1 + A(tᵢ) − A(tᵢ₋₁))` over partitions (p. 538):
  `exists_abs_prodInt_sub_partitionProd_le` and its variants in
  `Statistics/DeltaMethodAnalytic.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped ENNReal

section FinsetStep

variable (S : Finset ℝ)

/-- Just to the right of `t`, `S ∩ (−∞, u] = S ∩ (−∞, t]`. -/
theorem eventually_filter_le_nhdsGT (t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, S.filter (· ≤ u) = S.filter (· ≤ t) := by
  have h : ∀ᶠ u in 𝓝[>] t, ∀ s ∈ S, t < s → u < s := by
    rw [Filter.eventually_all_finset]
    intro s _
    by_cases hts : t < s
    · filter_upwards [Ioo_mem_nhdsGT hts] with u hu _ using hu.2
    · exact Eventually.of_forall fun u h => absurd h hts
  filter_upwards [h, self_mem_nhdsWithin] with u hu (htu : t < u)
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs, hsu⟩
    refine ⟨hs, not_lt.1 fun hst => ?_⟩
    exact absurd hsu (not_le.2 (hu s hs hst))
  · rintro ⟨hs, hst⟩
    exact ⟨hs, hst.trans htu.le⟩

/-- Just to the left of `t`, `S ∩ (−∞, u] = S ∩ (−∞, t)`. -/
theorem eventually_filter_le_nhdsLT (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, S.filter (· ≤ u) = S.filter (· < t) := by
  have h : ∀ᶠ u in 𝓝[<] t, ∀ s ∈ S, s < t → s < u := by
    rw [Filter.eventually_all_finset]
    intro s _
    by_cases hst : s < t
    · filter_upwards [Ioo_mem_nhdsLT hst] with u hu _ using hu.1
    · exact Eventually.of_forall fun u h => absurd h hst
  filter_upwards [h, self_mem_nhdsWithin] with u hu (hut : u < t)
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs, hsu⟩
    exact ⟨hs, hsu.trans_lt hut⟩
  · rintro ⟨hs, hst⟩
    exact ⟨hs, (hu s hs hst).le⟩

/-- Eventually at `−∞`, `S ∩ (−∞, u] = ∅`. -/
theorem eventually_filter_le_atBot : ∀ᶠ u in atBot, S.filter (· ≤ u) = ∅ := by
  have h : ∀ᶠ u in atBot, ∀ s ∈ S, u < s := by
    rw [Filter.eventually_all_finset]
    exact fun s _ => eventually_lt_atBot s
  filter_upwards [h] with u hu
  exact Finset.filter_eq_empty_iff.2 fun s hs => not_le.2 (hu s hs)

/-- Eventually at `+∞`, `S ∩ (−∞, u] = S`. -/
theorem eventually_filter_le_atTop : ∀ᶠ u in atTop, S.filter (· ≤ u) = S := by
  have h : ∀ᶠ u in atTop, ∀ s ∈ S, s ≤ u := by
    rw [Filter.eventually_all_finset]
    exact fun s _ => eventually_ge_atTop s
  filter_upwards [h] with u hu
  exact Finset.filter_true_of_mem hu

variable (Φ : Finset ℝ → ℝ)

/-- Step functions `t ↦ Φ(S ∩ (−∞, t])` are right-continuous. -/
theorem rightLim_finsetStep (t : ℝ) :
    rightLim (fun u => Φ (S.filter (· ≤ u))) t = Φ (S.filter (· ≤ t)) :=
  rightLim_eq_of_tendsto (tendsto_const_nhds.congr'
    ((eventually_filter_le_nhdsGT S t).mono fun _ hu => (congrArg Φ hu).symm))

/-- The left limit of `t ↦ Φ(S ∩ (−∞, t])` at `t` is `Φ(S ∩ (−∞, t))`. -/
theorem leftLim_finsetStep (t : ℝ) :
    leftLim (fun u => Φ (S.filter (· ≤ u))) t = Φ (S.filter (· < t)) :=
  leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
    ((eventually_filter_le_nhdsLT S t).mono fun _ hu => (congrArg Φ hu).symm))

/-- Step functions `t ↦ Φ(S ∩ (−∞, t])` are regulated. -/
theorem isRegulated_finsetStep : IsRegulated fun u => Φ (S.filter (· ≤ u)) where
  left t := ⟨_, tendsto_const_nhds.congr'
    ((eventually_filter_le_nhdsLT S t).mono fun _ hu => (congrArg Φ hu).symm)⟩
  right t := ⟨_, tendsto_const_nhds.congr'
    ((eventually_filter_le_nhdsGT S t).mono fun _ hu => (congrArg Φ hu).symm)⟩
  atBot := ⟨_, tendsto_const_nhds.congr'
    ((eventually_filter_le_atBot S).mono fun _ hu => (congrArg Φ hu).symm)⟩
  atTop := ⟨_, tendsto_const_nhds.congr'
    ((eventually_filter_le_atTop S).mono fun _ hu => (congrArg Φ hu).symm)⟩

/-- Step functions `t ↦ Φ(S ∩ (−∞, t])` are bounded. -/
theorem abs_finsetStep_le (t : ℝ) :
    |Φ (S.filter (· ≤ t))| ≤ ∑ T ∈ S.powerset, |Φ T| :=
  Finset.single_le_sum (f := fun T => |Φ T|) (fun _ _ => abs_nonneg _)
    (Finset.mem_powerset.2 (Finset.filter_subset _ S))

end FinsetStep

section PureJump

variable {S : Finset ℝ} {c : ℝ} {j : ℝ → ℝ}

/-- A finite sum of jumps is of bounded variation. -/
theorem boundedVariationOn_pureJump (S : Finset ℝ) (c : ℝ) (j : ℝ → ℝ) :
    BoundedVariationOn (fun t => c + ∑ s ∈ S with s ≤ t, j s) univ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using boundedVariationOn_const c
  | insert s S hs ih =>
    have hmono : Monotone fun t : ℝ => if s ≤ t then (1 : ℝ) else 0 := fun x y hxy => by
      by_cases hx : s ≤ x
      · simp [hx, hx.trans hxy]
      · by_cases hy : s ≤ y <;> simp [hx, hy]
    have hind : BoundedVariationOn (fun t : ℝ => if s ≤ t then (1 : ℝ) else 0) univ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_univ_le_of_monotone hmono
        (c := 0) (d := 1) (fun x => by split_ifs <;> norm_num)
        (fun x => by split_ifs <;> norm_num))
    have := boundedVariationOn_add ih (boundedVariationOn_const_mul (j s) hind)
    convert this using 1
    funext t
    simp only [Pi.add_apply, Finset.sum_filter, Finset.sum_insert hs]
    split_ifs <;> ring

/-- The Stieltjes vector measure of a pure-jump function `c + Σ_{s ∈ S, s ≤ t} j(s)` is the
discrete measure `Σ_{s ∈ S} j(s) δ_s`. -/
theorem vectorMeasure_pureJump {D : ℝ → ℝ} (hDe : ∀ t, D t = c + ∑ s ∈ S with s ≤ t, j s)
    (hD : BoundedVariationOn D univ) :
    hD.vectorMeasure = ∑ s ∈ S, VectorMeasure.dirac s (j s) := by
  classical
  set Φ : Finset ℝ → ℝ := fun T => c + ∑ s ∈ T, j s with hΦ
  have hDf : D = fun t => Φ (S.filter (· ≤ t)) := funext hDe
  refine VectorMeasure.ext_of_Icc _ _ fun x y hxy => ?_
  rw [hD.vectorMeasure_Icc hxy]
  rw [hDf, rightLim_finsetStep, leftLim_finsetStep, FunLike.coe_sum]
  simp only [hΦ, Finset.sum_apply, Finset.sum_filter]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ∈ Icc x y
  · rw [VectorMeasure.dirac_apply_of_mem measurableSet_Icc h]
    simp [h.2, not_lt.2 h.1]
  · rw [VectorMeasure.dirac_apply_of_notMem h]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · simp [h, h.le.trans hxy]
    · simp [not_le.2 h, not_lt.2 (hxy.trans h.le)]

/-- The Stieltjes integral against a pure-jump function is a finite sum:
`∫_E f dD = Σ_{s ∈ S ∩ E} f(s) j(s)`, for every `f` and every Borel set `E`. -/
theorem stieltjesInt_pureJump {D : ℝ → ℝ} (hDe : ∀ t, D t = c + ∑ s ∈ S with s ≤ t, j s)
    {E : Set ℝ} [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (f : ℝ → ℝ) :
    stieltjesInt E f D = ∑ s ∈ S with s ∈ E, f s * j s := by
  have hD : BoundedVariationOn D univ := by
    have : D = fun t => c + ∑ s ∈ S with s ≤ t, j s := funext hDe
    rw [this]; exact boundedVariationOn_pureJump S c j
  rw [stieltjesInt_of_bv hD, vectorMeasure_pureJump hDe hD,
    ← VectorMeasure.integral_indicator hE, VectorMeasure.integral_finsetSum_vectorMeasure,
    Finset.sum_filter]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [VectorMeasure.integral_dirac]
    by_cases hs : s ∈ E <;> simp [hs]
  · intro s _
    change MeasureTheory.Integrable _ (VectorMeasure.dirac s (j s)).variation
    rw [VectorMeasure.variation_dirac]
    exact (integrable_dirac eNorm_lt_top).smul_measure eNorm_ne_top

/-- **The product-limit formula for pure-jump integrators** (van der Vaart and Wellner (2023),
§3.10.5.5, p. 538, the product `∏_{0<s≤t} (1 + ΔA(s))` when `A` has no continuous part): if
`A(t) = c + Σ_{s ∈ S, s ≤ t} j(s)` for a finite set `S` and jump sizes `j`, then
`φ(A)(t) = ∏_{s ∈ S, s ≤ t} (1 + j(s))`. -/
theorem prodInt_eq_prod_of_pureJump {A : LInf ℝ} (hA : ∀ t, A t = c + ∑ s ∈ S with s ≤ t, j s)
    (t : ℝ) : prodInt A t = ∏ s ∈ S with s ≤ t, (1 + j s) := by
  classical
  set Φ : Finset ℝ → ℝ := fun T => ∏ s ∈ T, (1 + j s) with hΦ
  set Y : LInf ℝ := linfOfFun fun u => Φ (S.filter (· ≤ u)) with hYdef
  have hY : ⇑Y = fun u => Φ (S.filter (· ≤ u)) :=
    funext (linfOfFun_apply (abs_finsetStep_le S Φ))
  have hAbv : BoundedVariationOn (⇑A) univ := by
    have : ⇑A = fun t => c + ∑ s ∈ S with s ≤ t, j s := funext hA
    rw [this]; exact boundedVariationOn_pureJump S c j
  have hYreg : Y ∈ regLInf := by
    change IsRegulated _
    rw [hY]
    exact isRegulated_finsetStep S Φ
  have key : ∀ u, Y u = 1 + stieltjesInt (Iic u) (leftLim ⇑Y) A := by
    intro u
    rw [stieltjesInt_pureJump hA measurableSet_Iic, hY]
    simp only [leftLim_finsetStep S Φ]
    simp only [hΦ, mem_Iic]
    rw [Finset.prod_one_add_ordered]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mul_comm, Finset.filter_filter]
    congr 2
    refine Finset.filter_congr fun x _ => ?_
    have hsu : s ≤ u := (Finset.mem_filter.1 hs).2
    exact ⟨fun h => h.2, fun h => ⟨h.le.trans hsu, h⟩⟩
  rw [← eq_prodInt hAbv hYreg key, hY]

/-- The jumps of a pure-jump function: `D(s) − D(s−) = j(s)` for `s ∈ S`. -/
theorem sub_leftLim_pureJump {D : ℝ → ℝ} (hDe : ∀ t, D t = c + ∑ s ∈ S with s ≤ t, j s)
    {s : ℝ} (hs : s ∈ S) : D s - leftLim D s = j s := by
  classical
  set Φ : Finset ℝ → ℝ := fun T => c + ∑ u ∈ T, j u with hΦ
  have hDf : D = fun t => Φ (S.filter (· ≤ t)) := funext hDe
  have h1 : D s = Φ (S.filter (· ≤ s)) := congrFun hDf s
  rw [h1, hDf, leftLim_finsetStep]
  simp only [hΦ, Finset.sum_filter]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · simp [h, h.le]
    · simp [not_le.2 h, not_lt.2 h.le]
  · exact fun h => absurd hs h

/-- **The product-limit formula**, in terms of the jumps `ΔA(s) = A(s) − A(s−)`: for a pure-jump
`A(t) = c + Σ_{s ∈ S, s ≤ t} j(s)`, `φ(A)(t) = ∏_{s ∈ S, s ≤ t} (1 + ΔA(s))`. -/
theorem prodInt_eq_prod_jump {A : LInf ℝ} (hA : ∀ t, A t = c + ∑ s ∈ S with s ≤ t, j s)
    (t : ℝ) : prodInt A t = ∏ s ∈ S with s ≤ t, (1 + (A s - leftLim (⇑A) s)) := by
  rw [prodInt_eq_prod_of_pureJump hA]
  exact Finset.prod_congr rfl fun s hs => by
    rw [sub_leftLim_pureJump hA (Finset.mem_filter.1 hs).1]

end PureJump

section FiniteMeasure

/-- The Stieltjes vector measure depends only on the function. -/
theorem vectorMeasure_congr {f g : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hg : BoundedVariationOn g univ) (h : f = g) : hf.vectorMeasure = hg.vectorMeasure := by
  subst h; rfl

/-- The Stieltjes vector measure is homogeneous: `d(kD) = k dD`. -/
theorem vectorMeasure_smul {D : ℝ → ℝ} (hD : BoundedVariationOn D univ) (k : ℝ)
    (hkD : BoundedVariationOn (k • D) univ) : hkD.vectorMeasure = k • hD.vectorMeasure := by
  refine VectorMeasure.ext_of_Icc _ _ fun a b hab => ?_
  rw [hkD.vectorMeasure_Icc hab, smul_apply, hD.vectorMeasure_Icc hab, smul_eq_mul,
    rightLim_smul_of_exists k ⟨_, hD.tendsto_rightLim b⟩,
    leftLim_smul_of_exists k ⟨_, hD.tendsto_leftLim a⟩]
  ring

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- A probability measure proportional to the finite measure `ν` (`δ₀` if `ν = 0`). -/
private noncomputable def normalizedMeasure : Measure ℝ := by
  classical exact if ν univ = 0 then Measure.dirac 0 else (ν univ)⁻¹ • ν

private theorem isProbabilityMeasure_normalizedMeasure :
    IsProbabilityMeasure (normalizedMeasure ν) := by
  classical
  unfold normalizedMeasure
  split_ifs with h
  · infer_instance
  · constructor
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top ν univ)]

/-- `ν = ν(ℝ) · normalizedMeasure ν`. -/
private theorem measureReal_eq_mul_normalizedMeasure (s : Set ℝ) :
    ν.real s = ν.real univ * (normalizedMeasure ν).real s := by
  classical
  by_cases h : ν univ = 0
  · have h0 : ν = 0 := Measure.measure_univ_eq_zero.1 h
    simp [h0]
  · simp only [normalizedMeasure, h, ↓reduceIte, measureReal_def, _root_.smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    field_simp [ENNReal.toReal_ne_zero.2 ⟨h, measure_ne_top ν univ⟩]

/-- Distribution functions are of bounded variation (the function form of
`boundedVariationOn_cdfLInf`). -/
theorem boundedVariationOn_cdf (P : Measure ℝ) : BoundedVariationOn (cdf P) univ :=
  coe_cdfLInf P ▸ boundedVariationOn_cdfLInf P

/-- For a finite measure `ν` on `ℝ` and `c ∈ ℝ`, `t ↦ c ν(−∞, t]` is of bounded variation. -/
theorem boundedVariationOn_measureReal_Iic (c : ℝ) :
    BoundedVariationOn (fun t => c * ν.real (Iic t)) univ := by
  have := isProbabilityMeasure_normalizedMeasure ν
  have e : (fun t => c * ν.real (Iic t)) =
      fun t => (c * ν.real univ) * cdf (normalizedMeasure ν) t := by
    funext t
    rw [cdf_eq_real, measureReal_eq_mul_normalizedMeasure ν (Iic t)]
    ring
  rw [e]
  exact boundedVariationOn_const_mul _ (boundedVariationOn_cdf _)

/-- The Stieltjes vector measure of `t ↦ c ν(−∞, t]` is `c ν`. -/
theorem vectorMeasure_measureReal_Iic (c : ℝ)
    (h : BoundedVariationOn (fun t => c * ν.real (Iic t)) univ) :
    h.vectorMeasure = c • ν.toSignedMeasure := by
  have := isProbabilityMeasure_normalizedMeasure ν
  set k := c * ν.real univ
  have hk : BoundedVariationOn (k • (⇑(cdf (normalizedMeasure ν)) : ℝ → ℝ)) univ :=
    boundedVariationOn_const_mul _ (boundedVariationOn_cdf _)
  have e : (fun t => c * ν.real (Iic t)) = k • (⇑(cdf (normalizedMeasure ν)) : ℝ → ℝ) := by
    funext t
    rw [Pi.smul_apply, smul_eq_mul, cdf_eq_real, measureReal_eq_mul_normalizedMeasure ν (Iic t)]
    ring
  rw [vectorMeasure_congr h hk e, vectorMeasure_smul (boundedVariationOn_cdf _) k hk,
    vectorMeasure_cdf _ (boundedVariationOn_cdf _)]
  ext s hs
  rw [smul_apply, smul_apply, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs, smul_eq_mul, smul_eq_mul,
    measureReal_eq_mul_normalizedMeasure ν s]
  ring

/-- **Stieltjes integrals against `t ↦ c ν(−∞, t]`** are Lebesgue integrals against `c ν`. -/
theorem stieltjesInt_measureReal_Iic (c : ℝ) {E : Set ℝ} (hE : MeasurableSet E) (f : ℝ → ℝ) :
    stieltjesInt E f (fun t => c * ν.real (Iic t)) = c * ∫ x in E, f x ∂ν := by
  have h := boundedVariationOn_measureReal_Iic ν c
  rw [stieltjesInt_of_bv h, vectorMeasure_measureReal_Iic ν c h, VectorMeasure.restrict_smul,
    VectorMeasure.integral_smul_vectorMeasure, ← lsmul_flip_real,
    VectorMeasure.setIntegral_toSignedMeasure hE, smul_eq_mul]

/-- Stieltjes integrals against a distribution function are Lebesgue integrals (the set form of
`stieltjesInt_univ_cdf`). -/
theorem stieltjesInt_cdf (P : Measure ℝ) [IsProbabilityMeasure P] {E : Set ℝ}
    (hE : MeasurableSet E) (f : ℝ → ℝ) : stieltjesInt E f (cdf P) = ∫ x in E, f x ∂P := by
  have hQ := boundedVariationOn_cdf P
  rw [stieltjesInt_of_bv hQ, vectorMeasure_cdf P hQ, ← lsmul_flip_real,
    VectorMeasure.setIntegral_toSignedMeasure hE]

end FiniteMeasure

section Hazard

variable (P : Measure ℝ) [IsProbabilityMeasure P] (τ : ℝ)

/-- The **cumulative hazard function** of `P` stopped at `τ`:
`Λ_τ(t) = ∫_{(−∞, t ∧ τ]} dF(s) / (1 − F(s−))`, with `F` the distribution function of `P`. -/
noncomputable def stoppedHazard : LInf ℝ :=
  linfOfFun fun t => stieltjesInt (Iic (min t τ)) (fun s => (1 - leftLim (cdf P) s)⁻¹) (cdf P)

/-- **The survival function is the product integral of minus the cumulative hazard**
(van der Vaart and Wellner (2023), p. 539, `1 − F = φ(−Λ)`), on the range where `F(s−) < 1`: if
`F(τ−) < 1`, then `φ(−Λ_τ)(t) = 1 − F(t ∧ τ)` for all `t`. -/
theorem prodInt_neg_stoppedHazard (hτ : leftLim (cdf P) τ < 1) (t : ℝ) :
    prodInt (-stoppedHazard P τ) t = 1 - cdf P (min t τ) := by
  set δ := 1 - leftLim (cdf P) τ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hlow : ∀ s ≤ τ, δ ≤ 1 - leftLim (cdf P) s := fun s hs => by
    have := (cdf P).mono.leftLim hs
    rw [hδ]; linarith
  have hlim1 : ∀ s, leftLim (cdf P) s ≤ 1 := fun s =>
    ((cdf P).mono.leftLim_le le_rfl).trans (cdf_le_one P s)
  set g : ℝ → ℝ := (Iic τ).indicator fun s => (1 - leftLim (cdf P) s)⁻¹ with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => by
    by_cases hs : s ∈ Iic τ
    · rw [hg, indicator_of_mem hs]; exact inv_nonneg.2 (sub_nonneg.2 (hlim1 s))
    · rw [hg, indicator_of_notMem hs]
  have hgle : ∀ s, g s ≤ δ⁻¹ := fun s => by
    by_cases hs : s ∈ Iic τ
    · rw [hg, indicator_of_mem hs]; exact inv_anti₀ hδ0 (hlow s hs)
    · rw [hg, indicator_of_notMem hs]; positivity
  have hgm : Measurable g :=
    (((cdf P).mono.leftLim.measurable.const_sub 1).inv).indicator measurableSet_Iic
  have hgi : Integrable g P := Integrable.of_bound hgm.aestronglyMeasurable δ⁻¹
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s)]; exact hgle s)
  set ν := P.withDensity fun s => ENNReal.ofReal (g s) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hgi.hasFiniteIntegral
  have hint : ∀ u, ∫ s in Iic u, g s ∂P = ν.real (Iic u) := fun u => by
    rw [measureReal_def, hν, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgm.aestronglyMeasurable]
  have hΛ : ∀ u, stieltjesInt (Iic (min u τ)) (fun s => (1 - leftLim (cdf P) s)⁻¹) (cdf P) =
      ν.real (Iic u) := fun u => by
    rw [stieltjesInt_cdf P measurableSet_Iic, ← hint u, hg, setIntegral_indicator measurableSet_Iic,
      Iic_inter_Iic]
  have hbd : ∀ u, |stieltjesInt (Iic (min u τ)) (fun s => (1 - leftLim (cdf P) s)⁻¹) (cdf P)| ≤
      ν.real univ := fun u => by
    rw [hΛ u, abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _)
  have hcoe : ⇑(-stoppedHazard P τ) = fun u => (-1) * ν.real (Iic u) := by
    funext u
    rw [FunLike.coe_neg, Pi.neg_apply, stoppedHazard, linfOfFun_apply hbd u, hΛ u]
    ring
  have hAbv : BoundedVariationOn (⇑(-stoppedHazard P τ)) univ := by
    rw [hcoe]; exact boundedVariationOn_measureReal_Iic ν (-1)
  -- the candidate solution `Y = 1 − F(· ∧ τ)`
  set Y : LInf ℝ := linfOfFun fun u => 1 - cdf P (min u τ) with hYdef
  have hYb : ∀ u, |1 - cdf P (min u τ)| ≤ 1 := fun u => by
    rw [abs_le]; constructor <;> linarith [cdf_nonneg P (min u τ), cdf_le_one P (min u τ)]
  have hYc : ⇑Y = fun u => 1 - cdf P (min u τ) := funext (linfOfFun_apply hYb)
  have hYanti : Antitone fun u => 1 - cdf P (min u τ) := fun a b hab => by
    have := (cdf P).mono (min_le_min_right τ hab)
    simp only; linarith
  have hYreg : Y ∈ regLInf := by
    change IsRegulated _
    rw [hYc]
    exact BoundedVariationOn.isRegulated (boundedVariationOn_of_antitone hYanti hYb)
  have hYl : ∀ s ≤ τ, leftLim (⇑Y) s = 1 - leftLim (cdf P) s := fun s hs => by
    rw [hYc]
    refine leftLim_eq_of_tendsto ((((cdf P).mono.tendsto_leftLim s).const_sub 1).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < s)
    rw [min_eq_left (hu.le.trans hs)]
  have key : ∀ u, Y u = 1 + stieltjesInt (Iic u) (leftLim ⇑Y) ⇑(-stoppedHazard P τ) := by
    intro u
    rw [hcoe, stieltjesInt_measureReal_Iic ν (-1) measurableSet_Iic, hν,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (f := fun s => ENNReal.ofReal (g s))
        hgm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Iic]
    have e : ∫ s in Iic u, (ENNReal.ofReal (g s)).toReal • leftLim (⇑Y) s ∂P =
        ∫ s in Iic u, (Iic τ).indicator 1 s ∂P := by
      refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
      simp only [ENNReal.toReal_ofReal (hg0 s), smul_eq_mul]
      by_cases hs : s ∈ Iic τ
      · rw [hg, indicator_of_mem hs, indicator_of_mem hs, hYl s hs, Pi.one_apply]
        exact inv_mul_cancel₀ (hδ0.trans_le (hlow s hs)).ne'
      · rw [hg, indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]
    rw [e, setIntegral_indicator measurableSet_Iic, Iic_inter_Iic, Pi.one_def, setIntegral_const,
      hYc]
    simp only [cdf_eq_real, smul_eq_mul, mul_one]
    ring
  rw [← eq_prodInt hAbv hYreg key, hYc]

/-- `1 − F = φ(−Λ_τ)` on `(−∞, τ]` when `F(τ−) < 1`. -/
theorem prodInt_neg_stoppedHazard_of_le (hτ : leftLim (cdf P) τ < 1) {t : ℝ} (ht : t ≤ τ) :
    prodInt (-stoppedHazard P τ) t = 1 - cdf P t := by
  rw [prodInt_neg_stoppedHazard P τ hτ t, min_eq_left ht]

end Hazard

section KaplanMeierProduct

/-- `1/B` as an element of `ℓ^∞(ℝ)` when it is bounded. -/
theorem coe_compMapLInf_inv_of_abs_le {B : LInf ℝ} {M : ℝ} (hB : ∀ x, |(B x)⁻¹| ≤ M) :
    ⇑(compMapLInf (fun y => y⁻¹) B) = fun x => (B x)⁻¹ :=
  funext (linfOfFun_apply hB)

/-- The Nelson–Aalen map is `t ↦ ∫_{(−∞, t]} (1/B) dA` whenever `1/B` is bounded (with the
convention `1/0 = 0`, so `B` may vanish). -/
theorem coe_nelsonAalenMap_of_abs_le {p : LInf ℝ × LInf ℝ} {M : ℝ}
    (hB : ∀ x, |(p.2 x)⁻¹| ≤ M) :
    ⇑(nelsonAalenMap p) = fun t => stieltjesInt (Iic t) (fun x => (p.2 x)⁻¹) p.1 := by
  funext t
  rw [nelsonAalenMap, stieltjesProcMap]
  refine (linfOfFun_apply (M := ‖compMapLInf (fun y => y⁻¹) p.2‖ *
    (eVariationOn (⇑p.1) univ).toReal) (fun y => abs_stieltjesInt_le _ (abs_apply_le_norm _))
    t).trans ?_
  rw [coe_compMapLInf_inv_of_abs_le hB]

variable {S : Finset ℝ} {c : ℝ} {j : ℝ → ℝ}

/-- **The Kaplan–Meier map at a pure-jump `A` is a product-limit estimator**: if
`A(t) = c + Σ_{s ∈ S, s ≤ t} j(s)` and `1/B` is bounded (`1/0 = 0`), then
`φ(−Λ(A, B))(t) = ∏_{s ∈ S, s ≤ t} (1 − j(s)/B(s))`. By the convention `1/0 = 0`, a jump of `A`
at a point `s` with `B(s) = 0` contributes the factor `1`. -/
theorem kaplanMeierMap_eq_prod {A B : LInf ℝ} (hA : ∀ t, A t = c + ∑ s ∈ S with s ≤ t, j s)
    {M : ℝ} (hB : ∀ x, |(B x)⁻¹| ≤ M) (t : ℝ) :
    kaplanMeierMap (A, B) t = ∏ s ∈ S with s ≤ t, (1 - j s / B s) := by
  classical
  have hNA : ∀ u, (-nelsonAalenMap (A, B)) u = 0 + ∑ s ∈ S with s ≤ u, -(j s / B s) := by
    intro u
    have h1 : nelsonAalenMap (A, B) u = stieltjesInt (Iic u) (fun x => (B x)⁻¹) A :=
      congrFun (coe_nelsonAalenMap_of_abs_le (p := (A, B)) hB) u
    rw [FunLike.coe_neg, Pi.neg_apply, h1, stieltjesInt_pureJump hA measurableSet_Iic, zero_add,
      Finset.sum_neg_distrib]
    simp only [mem_Iic, div_eq_inv_mul]
  rw [kaplanMeierMap, prodInt_eq_prod_of_pureJump hNA]
  simp only [sub_eq_add_neg]

end KaplanMeierProduct

section EmpiricalKaplanMeier

open scoped Finset

variable {n : ℕ} (Z : Fin n → ℝ) (d : Fin n → ℝ)

/-- The empirical subdistribution function of the uncensored observations,
`H_n^{uc}(t) = n⁻¹ Σ_i d_i 1{Z_i ≤ t}` (`d_i = 1` if `Z_i` is uncensored and `0` otherwise; any
real weights are allowed). -/
noncomputable def empSubdistLInf : LInf ℝ :=
  linfOfFun fun t => (n : ℝ)⁻¹ * ∑ i, if Z i ≤ t then d i else 0

/-- The empirical at-risk proportion `H̄_n(t) = n⁻¹ #{i : Z_i ≥ t}`. -/
noncomputable def empAtRiskLInf : LInf ℝ :=
  linfOfFun fun t => (n : ℝ)⁻¹ * (#{i | t ≤ Z i} : ℝ)

/-- The values of `empSubdistLInf`. -/
theorem coe_empSubdistLInf :
    ⇑(empSubdistLInf Z d) = fun t => (n : ℝ)⁻¹ * ∑ i, if Z i ≤ t then d i else 0 := by
  refine funext (linfOfFun_apply (M := ∑ i, |d i|) fun t => ?_)
  rw [abs_mul, abs_inv, Nat.abs_cast]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Nat.cast_inv_le_one n)).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  split_ifs <;> simp

/-- The values of `empAtRiskLInf`. -/
theorem coe_empAtRiskLInf :
    ⇑(empAtRiskLInf Z) = fun t => (n : ℝ)⁻¹ * (#{i | t ≤ Z i} : ℝ) := by
  refine funext (linfOfFun_apply (M := 1) fun t => ?_)
  rw [abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hc : (#{i | t ≤ Z i} : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_fin n).le
  calc (n : ℝ)⁻¹ * (#{i | t ≤ Z i} : ℝ) ≤ (n : ℝ)⁻¹ * n :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hn.ne')

/-- The empirical subdistribution function is a pure-jump function: its jump at an observed
value `s` is `n⁻¹ Σ_{i : Z_i = s} d_i`. -/
theorem empSubdistLInf_eq_pureJump (u : ℝ) :
    empSubdistLInf Z d u =
      0 + ∑ s ∈ Finset.univ.image Z with s ≤ u, (n : ℝ)⁻¹ * ∑ i with Z i = s, d i := by
  classical
  simp only [coe_empSubdistLInf, zero_add]
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => Z i ≤ u)
    (t := (Finset.univ.image Z).filter (· ≤ u)) (g := Z)
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_image_of_mem Z (Finset.mem_univ i),
      (Finset.mem_filter.1 hi).2⟩)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  have hsu : s ≤ u := (Finset.mem_filter.1 hs).2
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hsu, h⟩⟩

/-- **The Kaplan–Meier estimator in product-limit form** (van der Vaart and Wellner (2023),
Example 3.10.33, p. 540): for observations `Z_1, …, Z_n` with censoring indicators `d_i`, the
product integral `φ(−Λ̂_n)` of minus the Nelson–Aalen estimator `Λ̂_n = Λ(H_n^{uc}, H̄_n)` is
`∏_{s ≤ t} (1 − ΔN(s)/Y(s))`, the product over the distinct observed values `s ≤ t`, with
`ΔN(s) = Σ_{i : Z_i = s} d_i` the number of uncensored observations at `s` and
`Y(s) = #{i : Z_i ≥ s}` the number at risk. -/
theorem kaplanMeierMap_emp (t : ℝ) :
    kaplanMeierMap (empSubdistLInf Z d, empAtRiskLInf Z) t =
      ∏ s ∈ Finset.univ.image Z with s ≤ t,
        (1 - (∑ i with Z i = s, d i) / (#{i | s ≤ Z i} : ℝ)) := by
  classical
  have hA : ∀ u, empSubdistLInf Z d u =
      0 + ∑ s ∈ Finset.univ.image Z with s ≤ u, (n : ℝ)⁻¹ * ∑ i with Z i = s, d i :=
    empSubdistLInf_eq_pureJump Z d
  have hB : ∀ x, |(empAtRiskLInf Z x)⁻¹| ≤ n := fun x => by
    rw [coe_empAtRiskLInf, mul_inv, inv_inv, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) (Nat.cast_inv_le_one _)
  rw [kaplanMeierMap_eq_prod hA hB t]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [coe_empAtRiskLInf]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mul_div_mul_left _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))]

end EmpiricalKaplanMeier

/-! ### Non-vacuity -/

section NonVacuity

open scoped Finset

/-- A single jump of size `−1` at `0` makes the product integral vanish from `0` on. -/
example : prodInt (-indLInf (Ici 0)) 1 = 0 := by
  have hA : ∀ t, (-indLInf (Ici 0)) t = 0 + ∑ s ∈ ({0} : Finset ℝ) with s ≤ t, (-1 : ℝ) := by
    intro t
    rw [FunLike.coe_neg, Pi.neg_apply, coe_indLInf]
    by_cases ht : (0 : ℝ) ≤ t
    · simp [ht, Finset.filter_singleton]
    · simp [ht, Finset.filter_singleton]
  rw [prodInt_eq_prod_of_pureJump hA]
  simp [Finset.filter_singleton]

/-- `prodInt_neg_stoppedHazard` for `P = δ₁` stopped at its atom `τ = 1`: here `F(1) = 1` but
`F(1−) = 0 < 1`, and `Λ_1 = 1_{[1, ∞)}`, so `φ(−Λ_1) = 1 − F`. -/
example (t : ℝ) : prodInt (-stoppedHazard (Measure.dirac (1 : ℝ)) 1) t =
    1 - cdf (Measure.dirac (1 : ℝ)) (min t 1) := by
  refine prodInt_neg_stoppedHazard _ 1 ?_ t
  have h0 : leftLim (cdf (Measure.dirac (1 : ℝ))) 1 = 0 := by
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp [not_le.2 hu]
  rw [h0]
  norm_num

/-- The Kaplan–Meier estimator for two uncensored observations `0 < 1`, at `t = 0`:
`1 − 1/2`. -/
example : kaplanMeierMap (empSubdistLInf ![0, 1] ![1, 1], empAtRiskLInf ![(0 : ℝ), 1]) 0 =
    1 / 2 := by
  rw [kaplanMeierMap_emp]
  have himg : Finset.univ.image ![(0 : ℝ), 1] = {0, 1} := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  have hf : ({0, 1} : Finset ℝ).filter (· ≤ 0) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · norm_num at h
    · rintro rfl
      exact ⟨Or.inl rfl, le_rfl⟩
  have hs : (∑ i with ![(0 : ℝ), 1] i = 0, ![(1 : ℝ), 1] i) = 1 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num
  have hc : (#{i | (0 : ℝ) ≤ ![(0 : ℝ), 1] i} : ℝ) = 2 := by
    rw [Finset.card_filter, Fin.sum_univ_two]
    norm_num
  rw [himg, hf, Finset.prod_singleton, hs, hc]
  norm_num

/-- The Kaplan–Meier estimator for observations `0, 1, 2` with the one at `1` censored, at
`t = 1`: `(1 − 1/3)(1 − 0/2) = 2/3`. -/
example : kaplanMeierMap (empSubdistLInf ![0, 1, 2] ![1, 0, 1],
    empAtRiskLInf ![(0 : ℝ), 1, 2]) 1 = 2 / 3 := by
  rw [kaplanMeierMap_emp]
  have himg : Finset.univ.image ![(0 : ℝ), 1, 2] = {0, 1, 2} := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  have hf : ({0, 1, 2} : Finset ℝ).filter (· ≤ 1) = {0, 1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num at h
    · rintro (rfl | rfl) <;> norm_num
  rw [himg, hf, Finset.prod_pair (by norm_num)]
  simp only [Finset.sum_filter, Finset.card_filter, Fin.sum_univ_three]
  norm_num

end NonVacuity

end EmpiricalProcess
