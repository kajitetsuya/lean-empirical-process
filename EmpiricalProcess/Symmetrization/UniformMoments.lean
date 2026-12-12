/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.UniformTail

/-!
# Moments of order `r < 2` from uniform weak second moments

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., the
remark after Lemma 2.3.9 and the last assertion of Lemma 2.3.11 (p. 178).

A distribution with tails `o(x⁻²)` has moments of all orders `0 < r < 2`. The book uses this
with Lemma 2.3.9: the sequence `E*‖n^{-1/2} ∑_{i ≤ n} Zᵢ‖^r_𝓕` is uniformly bounded for
`0 < r < 2` and, given the weak convergence, converges to `E‖𝔾‖^r_𝓕`. Here the tail bound
`x² sup_n P(‖𝔾ₙ‖_𝓕 > x) → 0` of `EmpiricalProcess.Symmetrization.UniformTail` is integrated.

## Main results

* `lintegral_indicator_rpow_le_of_sq_mul_le`: if `t² P(V > t) ≤ C` for `t ≥ K`, then
  `E V^r 1{V > K} ≤ 2^r (1 − 2^{r−2})⁻¹ C K^{r−2}` for `r ≥ 0` (a dyadic sum; the bound is
  `∞`, so the statement is trivial, for `r ≥ 2` unless `C = 0`).
* `exists_forall_lintegral_indicator_rpow_le` and `exists_forall_lintegral_rpow_le`: for a family
  `V_i` with `x² sup_i P(V_i > x) → 0` and `0 ≤ r < 2`, the family `V_i^r` is uniformly
  integrable and its moments are uniformly bounded.
* `exists_lintegral_empProcSup_rpow_le`: **the remark after Lemma 2.3.9** for the empirical
  process: `sup_n E‖𝔾ₙ‖^r_𝓕 < ∞` for `0 ≤ r < 2`, under the hypotheses of
  `tendsto_sq_mul_iSup_measure_lt_empProcSup`; `IsDonskerL2.exists_lintegral_empProcSup_rpow_le`
  and `IsDonsker.exists_lintegral_empProcSup_rpow_le` for Donsker classes.
* `tendsto_lintegral_enorm_empProcLInf_rpow_of_lt_two`: **the last assertion of Lemma 2.3.11**:
  if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` with `ν` tight, then `E‖𝔾ₙ‖^r_𝓕 → ∫ ‖z‖^r dν < ∞` for
  `0 < r < 2`, with no moment condition on the envelope beyond integrability.

## Conventions (the library's own)

As elsewhere in the library, the class is pointwise measurable (Example 2.3.4, p. 174) with an
integrable envelope, so all suprema are measurable and outer expectations are ordinary ones;
members are in `L₂(P)` (the book obtains this from the marginal convergence).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Integrating a weak second moment -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `2^{r − 2} < 1` for `r < 2`. -/
theorem two_rpow_sub_two_lt_one {r : ℝ} (hr2 : r < 2) : (2 : ℝ≥0∞) ^ (r - 2) < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- The constant `2^r (1 − 2^{r−2})⁻¹` is finite and positive for `r < 2`. -/
theorem two_rpow_mul_inv_one_sub_ne_top {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    (2 : ℝ≥0∞) ^ r * (1 - 2 ^ (r - 2))⁻¹ ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0 ENNReal.ofNat_ne_top)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (two_rpow_sub_two_lt_one hr2)).ne')

theorem two_rpow_mul_inv_one_sub_ne_zero (r : ℝ) : (2 : ℝ≥0∞) ^ r * (1 - 2 ^ (r - 2))⁻¹ ≠ 0 :=
  mul_ne_zero (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
    (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))

/-- **A truncated moment from a weak second moment** (the remark after Lemma 2.3.9, p. 178:
"if a distribution has tails of the order `o(x⁻²)`, then all its moments of order `0 < r < 2`
exist"): for a measurable, almost surely finite `V ≥ 0`, `r ≥ 0`, `K > 0` and
`t² μ(V > t) ≤ C` for every `t ≥ K`,
`∫ V^r 1{V > K} dμ ≤ 2^r (1 − 2^{r−2})⁻¹ C K^{r−2}`. The proof sums over the dyadic shells
`2^k K < V ≤ 2^{k+1} K`. The bound is finite when `r < 2` and `C < ∞`, and also when
`C = 0`. -/
theorem lintegral_indicator_rpow_le_of_sq_mul_le {V : Ω → ℝ≥0∞} (hV : Measurable V)
    (hfin : ∀ᵐ ω ∂μ, V ω ≠ ⊤) {r : ℝ} (hr0 : 0 ≤ r) {K : ℝ≥0} (hK : 0 < K)
    {C : ℝ≥0∞} (hC : ∀ t : ℝ≥0, K ≤ t → (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < V ω} ≤ C) :
    ∫⁻ ω, {ω | (K : ℝ≥0∞) < V ω}.indicator (fun ω => V ω ^ r) ω ∂μ ≤
      2 ^ r * (1 - 2 ^ (r - 2))⁻¹ * C * (K : ℝ≥0∞) ^ (r - 2) := by
  classical
  set T : ℕ → ℝ≥0 := fun k => 2 ^ k * K with hTdef
  set g : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    (2 * (T k : ℝ≥0∞)) ^ r * {ω | (T k : ℝ≥0∞) < V ω}.indicator 1 ω with hgdef
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (measurable_const.indicator (measurableSet_lt measurable_const hV)).const_mul _
  have hT0 : (T 0 : ℝ≥0∞) = K := by simp [T]
  have hTs : ∀ k, (T (k + 1) : ℝ≥0∞) = 2 * T k := fun k => by
    simp only [T]; push_cast; ring
  -- the pointwise dyadic bound
  have hpt : ∀ᵐ ω ∂μ, {ω | (K : ℝ≥0∞) < V ω}.indicator (fun ω => V ω ^ r) ω ≤
      ∑' k, g k ω := by
    filter_upwards [hfin] with ω hω
    by_cases hKV : (K : ℝ≥0∞) < V ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (K : ℝ≥0∞) < V ω} from hKV)]
      have hex : ∃ k, V ω ≤ 2 * (T k : ℝ≥0∞) := by
        obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hω
          (ENNReal.coe_ne_zero.2 hK.ne'))
        refine ⟨k, ?_⟩
        have h1 : V ω ≤ k * K := by
          rw [ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.2 hK.ne'))
            (Or.inl ENNReal.coe_ne_top)] at hk
          exact hk.le
        refine h1.trans ?_
        simp only [T]; push_cast
        have hk2 : (k : ℝ≥0∞) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
        calc (k : ℝ≥0∞) * K ≤ 2 ^ k * K := by gcongr
          _ ≤ 2 * (2 ^ k * K) := le_mul_of_one_le_left' one_le_two
      set k₀ := Nat.find hex
      have hk₀ : V ω ≤ 2 * (T k₀ : ℝ≥0∞) := Nat.find_spec hex
      have hlow : (T k₀ : ℝ≥0∞) < V ω := by
        rcases Nat.eq_zero_or_eq_succ_pred k₀ with h0 | hs
        · rw [h0, hT0]; exact hKV
        · have := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
          rw [not_le, ← hTs] at this
          rwa [show k₀ - 1 + 1 = k₀ by omega] at this
      calc V ω ^ r ≤ (2 * (T k₀ : ℝ≥0∞)) ^ r := ENNReal.rpow_le_rpow hk₀ hr0
        _ = g k₀ ω := by
            simp only [g, Set.indicator_of_mem (show ω ∈ {ω | (T k₀ : ℝ≥0∞) < V ω} from hlow),
              Pi.one_apply, mul_one]
        _ ≤ ∑' k, g k ω := ENNReal.le_tsum (f := fun k => g k ω) k₀
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (K : ℝ≥0∞) < V ω} from hKV)]
      exact zero_le
  -- each shell
  set q : ℝ≥0∞ := 2 ^ (r - 2)
  have hshell : ∀ k, ∫⁻ ω, g k ω ∂μ ≤ 2 ^ r * C * (K : ℝ≥0∞) ^ (r - 2) * q ^ k := by
    intro k
    have hT0' : (T k : ℝ≥0∞) ≠ 0 := by simp [T, hK.ne']
    have hTt : (T k : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hKT : K ≤ T k := le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
    simp only [g]
    rw [lintegral_const_mul _ (measurable_one.indicator
      (measurableSet_lt measurable_const hV)), lintegral_indicator_one
      (measurableSet_lt measurable_const hV)]
    have hsplit : (2 * (T k : ℝ≥0∞)) ^ r =
        2 ^ r * (T k : ℝ≥0∞) ^ (r - 2) * (T k : ℝ≥0∞) ^ 2 := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0, mul_assoc, ← ENNReal.rpow_two,
        ← ENNReal.rpow_add _ _ hT0' hTt, sub_add_cancel]
    have hTk : (T k : ℝ≥0∞) ^ (r - 2) = (K : ℝ≥0∞) ^ (r - 2) * q ^ k := by
      simp only [T, q]
      push_cast
      rw [ENNReal.mul_rpow_of_ne_top (by simp) ENNReal.coe_ne_top, mul_comm,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast (2 ^ (r - 2)),
        ← ENNReal.rpow_mul, mul_comm]
      rw [mul_comm (r - 2) (k : ℝ), mul_comm]
    calc (2 * (T k : ℝ≥0∞)) ^ r * μ {ω | (T k : ℝ≥0∞) < V ω}
        = 2 ^ r * (T k : ℝ≥0∞) ^ (r - 2) *
            ((T k : ℝ≥0∞) ^ 2 * μ {ω | (T k : ℝ≥0∞) < V ω}) := by rw [hsplit]; ring
      _ ≤ 2 ^ r * (T k : ℝ≥0∞) ^ (r - 2) * C := by gcongr; exact hC _ hKT
      _ = 2 ^ r * C * (K : ℝ≥0∞) ^ (r - 2) * q ^ k := by rw [hTk]; ring
  calc ∫⁻ ω, {ω | (K : ℝ≥0∞) < V ω}.indicator (fun ω => V ω ^ r) ω ∂μ
      ≤ ∫⁻ ω, ∑' k, g k ω ∂μ := lintegral_mono_ae hpt
    _ = ∑' k, ∫⁻ ω, g k ω ∂μ := lintegral_tsum fun k => (hgm k).aemeasurable
    _ ≤ ∑' k, 2 ^ r * C * (K : ℝ≥0∞) ^ (r - 2) * q ^ k := ENNReal.tsum_le_tsum hshell
    _ = 2 ^ r * (1 - q)⁻¹ * C * (K : ℝ≥0∞) ^ (r - 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring

/-- **Uniform integrability of `V_i^r`, `r < 2`, from a uniform weak second moment** (the
remark after Lemma 2.3.9, p. 178): if `x² sup_i μ(V_i > x) → 0` for measurable `V_i ≥ 0`, then
for every `ε > 0` there is `K > 0` with `∫ V_i^r 1{V_i > K'} dμ ≤ ε` for all `K' ≥ K` and all
`i`, for every `0 ≤ r < 2`. -/
theorem exists_forall_lintegral_indicator_rpow_le {ι : Type*} {V : ι → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i))
    (hlim : Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 * ⨆ i, μ {ω | (x : ℝ≥0∞) < V i ω}) atTop
      (𝓝 0))
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ K' : ℝ≥0, K ≤ K' → ∀ i,
      ∫⁻ ω, {ω | (K' : ℝ≥0∞) < V i ω}.indicator (fun ω => V i ω ^ r) ω ∂μ ≤ ε := by
  set c : ℝ≥0∞ := 2 ^ r * (1 - 2 ^ (r - 2))⁻¹
  have hct : c ≠ ⊤ := two_rpow_mul_inv_one_sub_ne_top hr0 hr2
  have hc0 : c ≠ 0 := two_rpow_mul_inv_one_sub_ne_zero r
  have hδ : 0 < ε / c := ENNReal.div_pos hε.ne' hct
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hlim _ hδ)
  have hfin : ∀ i, ∀ᵐ ω ∂μ, V i ω ≠ ⊤ := fun i => by
    refine ae_ne_top_of_tendsto_sq_mul (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim (fun _ => zero_le) fun x => ?_)
    exact mul_le_mul_right (le_iSup (fun i => μ {ω | (x : ℝ≥0∞) < V i ω}) i) _
  refine ⟨max T 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun K' hK' i => ?_⟩
  have hK'1 : (1 : ℝ≥0) ≤ K' := (le_max_right _ _).trans hK'
  have h := lintegral_indicator_rpow_le_of_sq_mul_le (μ := μ) (hV i) (hfin i) hr0
    (lt_of_lt_of_le one_pos hK'1) (C := ε / c) fun t ht =>
      (mul_le_mul_right (le_iSup (fun i => μ {ω | (t : ℝ≥0∞) < V i ω}) i) _).trans
        (hT t (((le_max_left _ _).trans hK').trans ht))
  refine h.trans ?_
  have hKr : (K' : ℝ≥0∞) ^ (r - 2) ≤ 1 :=
    ENNReal.rpow_le_one_of_one_le_of_neg (by exact_mod_cast hK'1) (by linarith)
  calc 2 ^ r * (1 - 2 ^ (r - 2))⁻¹ * (ε / c) * (K' : ℝ≥0∞) ^ (r - 2)
      = ε * (K' : ℝ≥0∞) ^ (r - 2) := by
        rw [show (2 : ℝ≥0∞) ^ r * (1 - 2 ^ (r - 2))⁻¹ = c from rfl,
          ENNReal.mul_div_cancel hc0 hct]
    _ ≤ ε * 1 := by gcongr
    _ = ε := mul_one ε

/-- **Uniform moments of order `r < 2` from a uniform weak second moment** (the remark after
Lemma 2.3.9, p. 178): if `x² sup_i μ(V_i > x) → 0` for measurable `V_i ≥ 0` and a finite
measure `μ`, then `sup_i ∫ V_i^r dμ < ∞` for every `0 ≤ r < 2`. -/
theorem exists_forall_lintegral_rpow_le [IsFiniteMeasure μ] {ι : Type*} {V : ι → Ω → ℝ≥0∞}
    (hV : ∀ i, Measurable (V i))
    (hlim : Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 * ⨆ i, μ {ω | (x : ℝ≥0∞) < V i ω}) atTop
      (𝓝 0))
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ i, ∫⁻ ω, V i ω ^ r ∂μ ≤ B := by
  obtain ⟨K, -, hK⟩ := exists_forall_lintegral_indicator_rpow_le hV hlim hr0 hr2 one_pos
  refine ⟨(K : ℝ≥0∞) ^ r * μ univ + 1, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hr0 ENNReal.coe_ne_top) (measure_ne_top _ _),
    ENNReal.one_ne_top⟩, fun i => ?_⟩
  have hm : Measurable fun ω => {ω | (K : ℝ≥0∞) < V i ω}.indicator (fun ω => V i ω ^ r) ω :=
    ((hV i).pow_const r).indicator (measurableSet_lt measurable_const (hV i))
  calc ∫⁻ ω, V i ω ^ r ∂μ
      ≤ ∫⁻ ω, ((K : ℝ≥0∞) ^ r +
          {ω | (K : ℝ≥0∞) < V i ω}.indicator (fun ω => V i ω ^ r) ω) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases h : (K : ℝ≥0∞) < V i ω
        · rw [Set.indicator_of_mem (show ω ∈ {ω | (K : ℝ≥0∞) < V i ω} from h)]
          exact le_add_self
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | (K : ℝ≥0∞) < V i ω} from h), add_zero]
          exact ENNReal.rpow_le_rpow (not_lt.1 h) hr0
    _ = (K : ℝ≥0∞) ^ r * μ univ +
          ∫⁻ ω, {ω | (K : ℝ≥0∞) < V i ω}.indicator (fun ω => V i ω ^ r) ω ∂μ := by
        rw [lintegral_add_right _ hm, lintegral_const]
    _ ≤ (K : ℝ≥0∞) ^ r * μ univ + 1 := by gcongr; exact hK K le_rfl i

end Tail

/-! ### The empirical process -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Uniform moments of `‖𝔾ₙ‖_𝓕` of order `r < 2`** (the remark after Lemma 2.3.9, p. 178):
for an i.i.d. sequence with law `P` and a pointwise measurable class `𝓕` (Example 2.3.4,
p. 174) with an integrable envelope, if `‖𝔾ₙ‖_𝓕` is stochastically bounded and
`t² P(‖f(X₀) − Pf‖_𝓕 > t) → 0`, then `sup_n E‖𝔾ₙ‖^r_𝓕 < ∞` for every `0 ≤ r < 2`. The book
assumes weak convergence to a tight Gaussian limit, which gives both hypotheses
(`tendsto_lintegral_enorm_empProcLInf_rpow_of_lt_two`). No moment condition on the envelope
beyond integrability is used. -/
theorem exists_lintegral_empProcSup_rpow_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0))
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) < empProcSup (μ.map (X 0)) 𝓕 (fun i : Fin n => X i ω)} ≤ ε)
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n : ℕ,
      ∫⁻ ω, empProcSup (μ.map (X 0)) 𝓕 (fun i : Fin n => X i ω) ^ r ∂μ ≤ B :=
  exists_forall_lintegral_rpow_le (V := fun n ω => empProcSup (μ.map (X 0)) 𝓕
      (fun i : Fin n => X i ω))
    (fun n => (measurable_empProcSup_of_pointwise hpm hGi hG n).comp
      (measurable_pi_iff.2 fun _ => hX _))
    (tendsto_sq_mul_iSup_measure_lt_empProcSup hX hind hid hpm hGi hG hwm hsb) hr0 hr2

/-- **Convergence of moments of order `r < 2` of the empirical process** (van der Vaart and
Wellner (2023), the last assertion of Lemma 2.3.11 and the remark after Lemma 2.3.9, p. 178):
for an i.i.d. sequence with law `P`, a pointwise measurable class `𝓕` (Example 2.3.4, p. 174)
of `L₂(P)` functions with an integrable envelope, if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` with `ν` tight,
then `E‖𝔾ₙ‖^r_𝓕 → ∫ ‖z‖^r dν < ∞` for every `0 < r < 2`.

No moment condition on the envelope beyond integrability is assumed (compare
`tendsto_lintegral_enorm_empProcLInf_rpow`, which reaches `r ≤ p` under `P G^p < ∞`). The
weak second moment comes from Corollary 2.3.13
(`tendsto_sq_mul_measure_lt_iSup_centred_of_tight`), the uniform tail bound from Lemma 2.3.9
(`tendsto_sq_mul_iSup_measure_lt_empProcSup`), uniform integrability from
`exists_forall_lintegral_indicator_rpow_le`, and the convergence from Theorem 1.11.3 (i),
p. 68 (`tendsto_outerLIntegral_of_unifIntegrable`). -/
theorem tendsto_lintegral_enorm_empProcLInf_rpow_of_lt_two (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν) {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ‖empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)‖ₑ ^ r ∂μ) atTop (𝓝 (∫⁻ z, ‖z‖ₑ ^ r ∂ν)) ∧
      ∫⁻ z, ‖z‖ₑ ^ r ∂ν < ⊤ := by
  set P := μ.map (X 0)
  set Y : ℕ → Ω → LInf 𝓕 := fun n ω => empProcLInf P hGi hG (fun i : Fin n => X i ω)
  set V : ℕ → Ω → ℝ≥0∞ := fun n ω => empProcSup P 𝓕 (fun i : Fin n => X i ω)
  have hYV : ∀ n ω, ‖Y n ω‖ₑ = V n ω := fun n ω => enorm_empProcLInf_eq hGi hG _
  have hVm : ∀ n, Measurable (V n) := fun n =>
    (measurable_empProcSup_of_pointwise hpm hGi hG n).comp (measurable_pi_iff.2 fun _ => hX _)
  have hwm := tendsto_sq_mul_measure_lt_iSup_centred_of_tight hX hind hid hpm hGi hG hf2
    htight hw
  have hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) < V n ω} ≤ ε := fun ε hε => by
    obtain ⟨M, hM⟩ := hw.exists_eventually_measure_lt_enorm_le hε
    exact ⟨M, hM.mono fun n hn => by simpa only [hYV] using hn⟩
  have htail := tendsto_sq_mul_iSup_measure_lt_empProcSup hX hind hid hpm hGi hG hwm hsb
  -- uniform integrability
  have hUI : Tendsto (fun M : ℝ => limsup (fun n => outerLIntegral μ fun ω =>
      {ω' | M < |‖Y n ω'‖ ^ r|}.indicator (fun ω' => ENNReal.ofReal |‖Y n ω'‖ ^ r|) ω) atTop)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨K, -, hK⟩ := exists_forall_lintegral_indicator_rpow_le (V := V) hVm htail
      hr.le hr2 hε
    filter_upwards [eventually_ge_atTop ((K : ℝ) ^ r)] with M hM
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
    have hpt : ∀ ω, {ω' | M < |‖Y n ω'‖ ^ r|}.indicator
        (fun ω' => ENNReal.ofReal |‖Y n ω'‖ ^ r|) ω ≤
        {ω | (K : ℝ≥0∞) < V n ω}.indicator (fun ω => V n ω ^ r) ω := by
      intro ω
      set a := ‖Y n ω‖
      have ha0 : 0 ≤ a := norm_nonneg _
      have hae : ENNReal.ofReal a = V n ω := by rw [ofReal_norm]; exact hYV n ω
      by_cases h : M < |a ^ r|
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | M < |‖Y n ω'‖ ^ r|} from h)]
        rw [abs_of_nonneg (Real.rpow_nonneg ha0 r)] at h ⊢
        have hKa : (K : ℝ) < a := by
          by_contra hKa
          have := Real.rpow_le_rpow ha0 (not_lt.1 hKa) hr.le
          linarith
        have hKa' : (K : ℝ≥0∞) < V n ω := by
          rw [← hae, ← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg K.2).2 hKa
        rw [Set.indicator_of_mem (show ω ∈ {ω | (K : ℝ≥0∞) < V n ω} from hKa'), ← hae,
          ENNReal.ofReal_rpow_of_nonneg ha0 hr.le]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω' | M < |‖Y n ω'‖ ^ r|} from h)]
        exact zero_le
    exact (outerLIntegral_le_lintegral (((hVm n).pow_const r).indicator
      (measurableSet_lt measurable_const (hVm n))) hpt).trans (hK K le_rfl n)
  -- Theorem 1.11.3
  have hf0 : ∀ z : LInf 𝓕, 0 ≤ ‖z‖ ^ r := fun z => Real.rpow_nonneg (norm_nonneg _) r
  have hc : ∀ z ∈ (Set.univ : Set (LInf 𝓕)), ContinuousAt (fun z : LInf 𝓕 => ‖z‖ ^ r) z :=
    fun z _ => (continuous_norm.rpow_const fun _ => Or.inr hr.le).continuousAt
  have hw' : WeakConv (fun _ : ℕ => μ) Y atTop (ν.map id) := by rwa [Measure.map_id]
  have hlim := tendsto_outerLIntegral_of_unifIntegrable hf0 hc measurable_id
    (fun _ => Set.mem_univ _) hw' hUI
  have hfin := lintegral_lt_top_of_unifIntegrable hf0 hc measurable_id
    (fun _ => Set.mem_univ _) hw' hUI
  have hconv : ∀ z : LInf 𝓕, ENNReal.ofReal (‖z‖ ^ r) = ‖z‖ₑ ^ r := fun z => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
  simp only [hconv, id] at hlim hfin
  refine ⟨hlim.congr fun n => ?_, hfin⟩
  refine outerLIntegral_of_measurable ?_
  simp only [Y, hYV]
  exact (hVm n).pow_const r

end EmpProc

/-! ### Donsker classes -/

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Uniform moments of order `r < 2` for `IsDonskerL2` classes** (the remark after
Lemma 2.3.9, p. 178): for a pointwise measurable class with an integrable envelope satisfying
the library's `L₂(P)` Donsker property, `sup_n E‖𝔾ₙ‖^r_𝓕 < ∞` on the canonical space for every
`0 ≤ r < 2`. -/
theorem IsDonskerL2.exists_lintegral_empProcSup_rpow_le {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {r : ℝ} (hr0 : 0 ≤ r)
    (hr2 : r < 2) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n : ℕ,
      ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => canonSample i ω) ^ r ∂canonLaw P ≤ B :=
  exists_forall_lintegral_rpow_le (V := fun n ω => empProcSup P 𝓕
      (fun i : Fin n => canonSample i ω))
    (fun n => (measurable_empProcSup_of_pointwise hpm hGi hG n).comp
      (measurable_pi_iff.2 fun i => measurable_canonSample i))
    (hD.tendsto_sq_mul_iSup_measure_lt_empProcSup hpm hGi hG) hr0 hr2

/-- **Uniform moments of order `r < 2` for `P`-Donsker classes** (the remark after
Lemma 2.3.9, p. 178): a pointwise measurable `P`-Donsker class (`IsDonsker`) of
square-integrable functions with an integrable envelope satisfies `sup_n E‖𝔾ₙ‖^r_𝓕 < ∞` for
every `0 ≤ r < 2`. The hypothesis `hf2` is the library's (the book obtains finite variances
from the marginal convergence). -/
theorem IsDonsker.exists_lintegral_empProcSup_rpow_le {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {r : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r < 2) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n : ℕ,
      ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => canonSample i ω) ^ r ∂canonLaw P ≤ B :=
  exists_forall_lintegral_rpow_le (V := fun n ω => empProcSup P 𝓕
      (fun i : Fin n => canonSample i ω))
    (fun n => (measurable_empProcSup_of_pointwise hpm hGi hG n).comp
      (measurable_pi_iff.2 fun i => measurable_canonSample i))
    (hD.tendsto_sq_mul_iSup_measure_lt_empProcSup hpm hf2 hGi hG) hr0 hr2

end Donsker

/-! ### Non-vacuity -/

/-- `tendsto_lintegral_enorm_empProcLInf_rpow_of_lt_two` applies to the half-line indicator
`1_{(−∞, 0]}` under any i.i.d. sequence of real random variables: the moments
`E‖𝔾ₙ‖^{3/2}_𝓕 = E|𝔾ₙ 1_{(−∞, 0]}|^{3/2}` converge to a finite limit. The weak convergence and
tightness come from `exists_weakConv_empProcLInf` (a single function is totally bounded and
asymptotically equicontinuous). The function is bounded, so this example does not exercise the
regime in which the result is new (an envelope outside `L₂(P)`, where
`tendsto_lintegral_enorm_empProcLInf_rpow` does not apply); it only shows that the hypotheses
can hold together. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ Tendsto (fun n : ℕ => ∫⁻ ω, empProcSup (μ.map (X 0))
      ({(Iic (0 : ℝ)).indicator 1} : Set (ℝ → ℝ)) (fun i : Fin n => X i ω) ^ (3 / 2 : ℝ) ∂μ)
      atTop (𝓝 L) := by
  set f : ℝ → ℝ := (Iic (0 : ℝ)).indicator 1
  set 𝓕 : Set (ℝ → ℝ) := {f}
  set P := μ.map (X 0)
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 ‹_›
  have : Nonempty 𝓕 := ⟨⟨f, rfl⟩⟩
  have hfm : Measurable f := measurable_one.indicator measurableSet_Iic
  have hFm : ∀ g ∈ 𝓕, Measurable g := fun g hg => by rw [mem_singleton_iff.1 hg]; exact hfm
  have hG : ∀ g ∈ 𝓕, ∀ z, |g z| ≤ (fun _ => (1 : ℝ)) z := fun g hg z => by
    rw [mem_singleton_iff.1 hg]
    by_cases h : z ∈ Iic (0 : ℝ) <;> simp [f, h]
  have hGi : Integrable (fun _ : ℝ => (1 : ℝ)) P := integrable_const _
  have hf2 : ∀ g ∈ 𝓕, MemLp g 2 P := fun g hg => by
    rw [mem_singleton_iff.1 hg]
    exact (memLp_const (1 : ℝ)).indicator
      (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))).nullMeasurableSet
  have hpm : IsPointwiseMeasurable 𝓕 :=
    ⟨hFm, 𝓕, subset_rfl, countable_singleton f,
      fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩⟩
  have hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (ℝ → ℝ), (S : Set (ℝ → ℝ)) ⊆ 𝓕 ∧
      ∀ g ∈ 𝓕, ∃ h ∈ S, eLpNorm (g - h) 2 P < ENNReal.ofReal ε := fun ε hε =>
    ⟨{f}, by simp [𝓕], fun g hg => ⟨f, Finset.mem_singleton_self f, by
      rw [mem_singleton_iff.1 hg, sub_self, eLpNorm_zero]; exact ENNReal.ofReal_pos.2 hε⟩⟩
  have haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ g ∈ 𝓕, ∃ h ∈ 𝓕, eLpNorm (g - h) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (g - h) (fun i : Fin n => X i ω)|} ≤ η := by
    intro x hx η _
    refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    have : {ω | ∃ g ∈ 𝓕, ∃ h ∈ 𝓕, eLpNorm (g - h) 2 P < ENNReal.ofReal 1 ∧
        x < |empProc P (g - h) (fun i : Fin n => X i ω)|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨g, hg, h, hh, _, hlt⟩ => ?_
      rw [mem_singleton_iff.1 hg, mem_singleton_iff.1 hh, sub_self] at hlt
      simp [empProc] at hlt
      linarith
    rw [this, measure_empty]; exact zero_le
  obtain ⟨ν, hν, htight, hw, -⟩ := exists_weakConv_empProcLInf hX hind hid hFm hGi hG hf2
    hnet haec
  obtain ⟨hlim, hfin⟩ := tendsto_lintegral_enorm_empProcLInf_rpow_of_lt_two hX hind hid hpm
    hGi hG hf2 htight hw (r := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨_, hfin, hlim.congr fun n => ?_⟩
  simp only [enorm_empProcLInf_eq]; rfl

end EmpiricalProcess
