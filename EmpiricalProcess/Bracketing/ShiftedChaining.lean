/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.Bracketing.L2Defs

/-!
# The shifted bracketing maximal inequality (Lemma 2.14.19)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes* (2nd ed.), §2.14.2,
Lemma 2.14.19 (statement p. 339, proof pp. 339–340). Let `F` be covered by `m ≤ N_[](δ, F)`
brackets `[l_i, u_i]` of size `< δ`, with representatives `r_i` and envelopes `D_i` such that
`|f − r_i| ≤ D_i ≤ u_i − l_i` for `f ∈ F ∩ [l_i, u_i]`. If `0 ≤ γ` and `2γ < δ`, there are
centerings `e(f)` with `|e(f)| ≤ 8 γ √n` and, for every `p ≥ 1`,

`‖sup_{f ∈ F} (𝔾ₙ f − e(f))⁺‖*_{Pⁿ,p} ≤ 164 (1 + p) J̃_γ(δ) + ‖max_i |𝔾ₙ r_i|‖_{Pⁿ,p}
  + ‖max_i |𝔾ₙ D_i|‖_{Pⁿ,p}`,

where `J̃_γ(δ) = ∫_γ^δ √(1 + log N_[](ε, F)) dε`.

The proof is the chaining of Theorem 2.14.18′ (`EmpiricalProcess.Bracketing.Maximal`, p. 339)
with level `0` replaced by the given cover, stopped at the depth `Q` with
`δ / 2^{Q+2} < γ ≤ δ / 2^{Q+1}`; the remainder `(f − π_Q f) A_Q f` is centered by
`e(f) = 2 √n P (Δ_Q f A_Q f)`. Each chain family is bounded in `L_p` by an `L_p` form of the
library's Lemma M* for bounded families (`lintegral_iSup_empProc_le_of_bounded`, proved again
from the moment generating function bound), the families are summed by Minkowski's inequality,
and the dyadic entropy sums are compared with `J̃_γ(δ)`. For `γ = 0` the depth is sent to
infinity and `e = 0`.

## Main results

* `lintegral_iSup_empProc_rpow_le_of_bounded`: for `|g_i| ≤ K`, `P g_i² ≤ σ²` and `p ≥ 1`,
  `‖max_{i ≤ N} |𝔾ₙ g_i|‖_{Pⁿ,p} ≤ 2 (1 + p) (σ √L + K L / √n)`, `L = 1 + log N`.
* `exists_shiftMajorant_of_cover`: the lemma at a fixed depth `Q`, with a measurable majorant.
* `outerLIntegral_shiftedEmpProcSup_rpow_le`: **Lemma 2.14.19**, with one centering `e` for
  every `p ≥ 1`.
* `outerLIntegral_shiftedEmpProcSup_le`: the case `p = 1`, with constant `328`.
* `outerLIntegral_sample_shiftedEmpProcSup_le`: the Bernstein-norm form (p. 338) for an i.i.d.
  sample, with the root terms bounded as in Theorem 2.14.18′:
  `E* sup_{f ∈ F} (𝔾ₙ f − e(f))⁺ ≤ 336 J̃_γ(δ) (1 + J̃_γ(δ) / (δ² √n))`.
* `outerLIntegral_shiftedEmpProcSup_rpow_le_singleton`: non-vacuity (a single function meets
  every hypothesis).

## Deviations

* The bracket "norm" is an abstract size `size l u` on admissible pairs; only
  `P(u − l)² ≤ size(l, u)²` and measurability of the endpoints are used (`DominatesL2`; the
  Bernstein "norm" and the `L₂(P)` norm both qualify). Minimality is `m ≤ N_[](δ, F)` and bracket
  sizes are `< δ` (the convention of `bracketingNumber`).
* The cells are `F ∩ [l_i, u_i]`, with each `f` assigned to one cell by choice. The book's
  `f_i ∈ F_i` and `sup_{F_i} |f − f_i|*` are replaced by any measurable integrable `r_i` and any
  measurable `D_i` with `0 ≤ D_i ≤ u_i − l_i` and `|f − r_i| ≤ D_i` on the cell.
* Explicit constants: `164 (1 + p)` in general, `328` for `p = 1`, `336` in the Bernstein form;
  the outer `L_p` norm is `(E* (·)^p)^{1/p}` on the product space `Pⁿ`, transferred to an i.i.d.
  sample in the Bernstein form.
* The level-`0` term `(f − r_i) B_0 f` of the decomposition is bounded through
  `D_i B_0 f = D_i − D_i A_0 f`, which adds the family `D_i A_0 f` to the families of the book's
  first display; the links `(π_q f − π_{q−1} f) A_{q−1} f` are bounded by `2 t_{q−1}`.
* `e` is defined on all functions (`0` off `F`), and `e = 0` when `γ = 0`.
* The hypothesis is `2γ < δ` (the book: `δ > 3γ`), which admits the choice `γ = cδ² ∧ δ/3` of
  §3.4.2 (p. 433; `EmpiricalProcess.Statistics.RateShiftedBracketing`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-! ### An `L_p` form of Lemma M* -/

/-- `y^p ≤ (p/t)^p e^{t y}` for `y ≥ 0`, `t > 0` and `p > 0`. -/
theorem rpow_le_div_rpow_mul_exp {y t p : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (hp : 0 < p) :
    y ^ p ≤ (p / t) ^ p * Real.exp (t * y) := by
  have hz : 0 ≤ t * y / p := by positivity
  have h1 : t * y / p ≤ Real.exp (t * y / p) := by
    linarith [Real.add_one_le_exp (t * y / p)]
  have h2 : (t * y / p) ^ p ≤ Real.exp (t * y / p) ^ p := Real.rpow_le_rpow hz h1 hp.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne'] at h2
  have htn := ht.ne'
  have hpn := hp.ne'
  have hy' : y = p / t * (t * y / p) := by field_simp
  calc y ^ p = (p / t) ^ p * (t * y / p) ^ p := by
        rw [← Real.mul_rpow (by positivity) hz, ← hy']
    _ ≤ (p / t) ^ p * Real.exp (t * y) := by gcongr

/-- The choice of the exponent in the `L_p` form of Lemma M*: for `σ, T > 0`, `L ≥ 1/2` and
`p ≥ 0` there is `t ∈ (0, T]` with `L/t + σ²t + p/t ≤ 2(1 + p)(σ√L + L/T)`. -/
theorem exists_pos_le_bound_rpow {σ T L p : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hL : 1 / 2 ≤ L)
    (hp : 0 ≤ p) :
    ∃ t, 0 < t ∧ t ≤ T ∧ L / t + σ ^ 2 * t + p / t ≤ 2 * (1 + p) * (σ * √L + L / T) := by
  have hL0 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr hL0
  have hsq : √L ^ 2 = L := Real.sq_sqrt hL0.le
  have hLT : 0 ≤ L / T := by positivity
  set t₀ := √L / σ with ht₀def
  have ht₀ : 0 < t₀ := div_pos hsL hσ
  rcases le_or_gt t₀ T with h | h
  · refine ⟨t₀, ht₀, h, ?_⟩
    have e1 : L / t₀ + σ ^ 2 * t₀ = 2 * σ * √L := by
      rw [ht₀def]
      field_simp
      nlinarith [hsq]
    have e2 : p / t₀ = p * σ / √L := by
      rw [ht₀def]
      field_simp
    have e3 : p * σ / √L ≤ 2 * p * (σ * √L) := by
      rw [div_le_iff₀ hsL]
      rw [show 2 * p * (σ * √L) * √L = 2 * p * σ * √L ^ 2 by ring, hsq]
      nlinarith [mul_nonneg hp hσ.le]
    have e4 : 0 ≤ p * (L / T) := by positivity
    rw [e2, e1]
    nlinarith [e3, e4]
  · refine ⟨T, hT, le_rfl, ?_⟩
    have h1 : σ * T < √L := by
      rw [ht₀def, lt_div_iff₀ hσ, mul_comm] at h
      exact h
    have h2 : σ ^ 2 * T ^ 2 ≤ L := by
      rw [← hsq]; nlinarith [mul_pos hσ hT]
    have h3 : σ ^ 2 * T ≤ L / T := by
      rw [le_div_iff₀ hT]; nlinarith
    have h4 : p / T ≤ 2 * p * (L / T) := by
      rw [show 2 * p * (L / T) = p * (2 * L) / T by ring]
      gcongr
      nlinarith
    have h5 : 0 ≤ σ * √L := by positivity
    have h6 : 0 ≤ p * (σ * √L) := by positivity
    nlinarith [h3, h4, h5, h6]

/-- **`L_p` form of Lemma M*** (the abstract log-sum-exp maximal inequality,
`lintegral_iSup_abs_le_of_mgf` for `p = 1`): if `E e^{±t Zᵢ} ≤ e^{t²σ²}` for `0 < t ≤ T`, then
for every `p ≥ 1`,
`‖maxᵢ |Zᵢ|‖_p ≤ 2(1 + p)(σ√(log 2m) + log(2m)/T)`, `m` the number of variables. -/
theorem lintegral_iSup_abs_rpow_le_of_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] (Z : ι → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (hmgf : ∀ t, 0 < t → t ≤ T → ∀ i,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Z i ω)) ∂μ ≤ ENNReal.ofReal (Real.exp (t ^ 2 * σ ^ 2)) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((-t) * Z i ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (t ^ 2 * σ ^ 2))) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, (⨆ i, ENNReal.ofReal |Z i ω|) ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (1 + p) * (σ * √(Real.log (2 * Fintype.card ι)) +
        Real.log (2 * Fintype.card ι) / T)) := by
  have hp0 : 0 < p := by linarith
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hm1 : (1 : ℝ) ≤ m := by
    rw [hm]; exact_mod_cast Fintype.card_pos
  set L := Real.log (2 * m) with hL
  have hL2 : 1 / 2 ≤ L := by
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  set W : Ω → ℝ := fun ω ↦ ⨆ i, |Z i ω| with hW
  have hWm : Measurable W := Measurable.iSup fun i ↦ continuous_abs.measurable.comp (hZ i)
  have hsup : ∀ ω, (⨆ i, ENNReal.ofReal |Z i ω|) ≤ ENNReal.ofReal (W ω) := fun ω ↦
    iSup_le fun i ↦ ENNReal.ofReal_le_ofReal
      (le_ciSup (Set.finite_range fun i ↦ |Z i ω|).bddAbove i)
  have hstep : ∀ t, 0 < t → t ≤ T →
      (∫⁻ ω, ENNReal.ofReal (W ω) ^ p ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (L / t + σ ^ 2 * t + p / t) := by
    intro t ht htT
    set e := Real.exp (t ^ 2 * σ ^ 2) with he
    have hpt : ∀ ω, Real.exp (t * W ω) ≤
        ∑ i, (Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω)) := by
      intro ω
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ |Z i ω|)
      have hWi : W ω = |Z i ω| := hi.symm
      rw [hWi]
      have h1 : Real.exp (t * |Z i ω|) ≤ Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω) := by
        rcases abs_choice (Z i ω) with h | h
        · rw [h]; linarith [Real.exp_pos ((-t) * Z i ω)]
        · rw [h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * Z i ω)]
      refine h1.trans ?_
      exact Finset.single_le_sum (f := fun i ↦ Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω))
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
    have hlin : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W ω)) ∂μ ≤ ENNReal.ofReal (2 * m * e) := by
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W ω)) ∂μ
          ≤ ∫⁻ ω, ∑ i, (ENNReal.ofReal (Real.exp (t * Z i ω)) +
              ENNReal.ofReal (Real.exp ((-t) * Z i ω))) ∂μ := by
            refine lintegral_mono fun ω ↦ ?_
            refine (ENNReal.ofReal_le_ofReal (hpt ω)).trans (le_of_eq ?_)
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
            exact Finset.sum_congr rfl fun i _ ↦
              ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le
        _ = ∑ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (t * Z i ω)) ∂μ +
              ∫⁻ ω, ENNReal.ofReal (Real.exp ((-t) * Z i ω)) ∂μ) := by
            rw [lintegral_finsetSum _ (fun i _ ↦ by
              have := hZ i
              fun_prop)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact lintegral_add_left (by have := hZ i; fun_prop) _
        _ ≤ ∑ _i : ι, (ENNReal.ofReal e + ENNReal.ofReal e) :=
            Finset.sum_le_sum fun i _ ↦ add_le_add (hmgf t ht htT i).1 (hmgf t ht htT i).2
        _ = ENNReal.ofReal (2 * m * e) := by
            have he0 : 0 ≤ e := (Real.exp_pos _).le
            rw [← ENNReal.ofReal_add he0 he0,
              ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
            congr 1
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
            ring
    set a := L / t + σ ^ 2 * t with ha
    have ha0 : 0 ≤ a := by
      have : 0 ≤ L := by linarith
      positivity
    set c := (p / t) ^ p * Real.exp (-(t * a)) with hc
    have hc0 : 0 ≤ c := by positivity
    have hca : c * (2 * m * e) = (p / t) ^ p := by
      have hta : t * a = L + t ^ 2 * σ ^ 2 := by
        rw [ha]
        field_simp
      have h2m : Real.exp L = 2 * m := Real.exp_log (by linarith)
      rw [hc, he, hta, Real.exp_neg, Real.exp_add, h2m]
      have : 0 < Real.exp (t ^ 2 * σ ^ 2) := Real.exp_pos _
      have : (0 : ℝ) < 2 * m := by linarith
      field_simp
    have hpt2 : ∀ ω, ENNReal.ofReal (W ω - a) ^ p ≤
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp (t * W ω)) := by
      intro ω
      rcases le_or_gt (W ω) a with h | h
      · rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.zero_rpow_of_pos hp0]
        positivity
      · rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) hp0.le, ← ENNReal.ofReal_mul hc0]
        apply ENNReal.ofReal_le_ofReal
        have key := rpow_le_div_rpow_mul_exp (y := W ω - a) (by linarith) ht hp0
        have hexp : Real.exp (t * (W ω - a)) = Real.exp (-(t * a)) * Real.exp (t * W ω) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp, ← mul_assoc] at key
        exact key
    have hint : ∫⁻ ω, ENNReal.ofReal (W ω - a) ^ p ∂μ ≤ ENNReal.ofReal ((p / t) ^ p) := by
      calc ∫⁻ ω, ENNReal.ofReal (W ω - a) ^ p ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal c * ENNReal.ofReal (Real.exp (t * W ω)) ∂μ :=
            lintegral_mono hpt2
        _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W ω)) ∂μ :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * m * e) := by gcongr
        _ = ENNReal.ofReal ((p / t) ^ p) := by rw [← ENNReal.ofReal_mul hc0, hca]
    set G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (W ω - a) with hG
    have h1 : ∀ ω, ENNReal.ofReal (W ω) ≤ ((fun _ : Ω ↦ ENNReal.ofReal a) + G) ω := by
      intro ω
      simp only [Pi.add_apply]
      calc ENNReal.ofReal (W ω) = ENNReal.ofReal (a + (W ω - a)) := by ring_nf
        _ ≤ _ := ENNReal.ofReal_add_le
    have hWa : Measurable G := by rw [hG]; fun_prop
    calc (∫⁻ ω, ENNReal.ofReal (W ω) ^ p ∂μ) ^ (1 / p)
        ≤ (∫⁻ ω, ((fun _ : Ω ↦ ENNReal.ofReal a) + G) ω ^ p ∂μ) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (h1 ω) hp0.le)
            (by positivity)
      _ ≤ (∫⁻ _ω, ENNReal.ofReal a ^ p ∂μ) ^ (1 / p) +
            (∫⁻ ω, G ω ^ p ∂μ) ^ (1 / p) :=
          ENNReal.lintegral_Lp_add_le aemeasurable_const hWa.aemeasurable hp
      _ ≤ ENNReal.ofReal a + ENNReal.ofReal ((p / t) ^ p) ^ (1 / p) := by
          gcongr
          rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ = ENNReal.ofReal (L / t + σ ^ 2 * t + p / t) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
            Real.rpow_rpow_inv (by positivity) hp0.ne', ← ENNReal.ofReal_add ha0 (by positivity)]
  obtain ⟨t, ht, htT, hb⟩ := exists_pos_le_bound_rpow hσ hT hL2 hp0.le
  calc (∫⁻ ω, (⨆ i, ENNReal.ofReal |Z i ω|) ^ p ∂μ) ^ (1 / p)
      ≤ (∫⁻ ω, ENNReal.ofReal (W ω) ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hsup ω) hp0.le)
          (by positivity)
    _ ≤ ENNReal.ofReal (L / t + σ ^ 2 * t + p / t) := hstep t ht htT
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

/-- **`L_p` form of Lemma M* (b)** (`lintegral_iSup_empProc_le_of_bounded` for `p = 1`): for
finitely many measurable `gᵢ` with `|gᵢ| ≤ K` and `P gᵢ² ≤ σ²`, and every `p ≥ 1`,
`‖maxᵢ |𝔾ₙ gᵢ|‖_{P,p} ≤ 2(1 + p)(σ√(1 + log m) + (K/√n)(1 + log m))`, `m` the number of
functions. -/
theorem lintegral_iSup_empProc_rpow_le_of_bounded {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → 𝒳 → ℝ) (hg : ∀ i, Measurable (g i)) {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (hbd : ∀ i x, |g i x| ≤ K) (h2 : ∀ i, ∫ x, g i x ^ 2 ∂P ≤ σ ^ 2) {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (⨆ i, ENNReal.ofReal |empProc P (g i) x|) ^ p ∂(Measure.pi fun _ : Fin n ↦ P))
        ^ (1 / p) ≤
      ENNReal.ofReal (2 * (1 + p) * (σ * √(entropyLog (Fintype.card ι)) +
        K / √(n : ℝ) * entropyLog (Fintype.card ι))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  have hT : 0 < Real.sqrt n / K := div_pos hsn hK
  have hexp : ∀ t : ℝ, Real.exp (n * ((t / Real.sqrt n) ^ 2 * σ ^ 2)) =
      Real.exp (t ^ 2 * σ ^ 2) := by
    intro t
    congr 1
    rw [div_pow, hsq]; field_simp
  refine (lintegral_iSup_abs_rpow_le_of_mgf (Measure.pi fun _ : Fin n ↦ P) _
    (fun i ↦ measurable_empProc P (hg i) n) hσ hT ?_ hp).trans ?_
  · intro t ht htT i
    have hl0 : 0 ≤ t / Real.sqrt n := (div_pos ht hsn).le
    have hl1 : t / Real.sqrt n ≤ 1 / K := by
      rw [div_le_iff₀ hsn, one_div_mul_eq_div]
      exact htT
    constructor
    · obtain ⟨hI, hb⟩ := mgf_le_of_bounded P (hg i) hK (hbd i) (h2 i) hl0 hl1
      exact (lintegral_exp_empProc_le P hn hI hb).trans (le_of_eq (by rw [hexp]))
    · obtain ⟨hI, hb⟩ := mgf_neg_le_of_bounded P (hg i) hK (hbd i) (h2 i) hl0 hl1
      rw [← neg_div] at hI hb
      exact (lintegral_exp_empProc_le P hn hI hb).trans (le_of_eq (by rw [hexp]))
  · apply ENNReal.ofReal_le_ofReal
    have hc1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hc : (0 : ℝ) < Fintype.card ι := by linarith
    have hlog := log_two_mul_le hc
    have hlog0 : 0 ≤ Real.log (2 * Fintype.card ι) := Real.log_nonneg (by linarith)
    have h1 : √(Real.log (2 * Fintype.card ι)) ≤ √(1 + Real.log (Fintype.card ι)) :=
      Real.sqrt_le_sqrt hlog
    have h3 : Real.log (2 * Fintype.card ι) / (Real.sqrt n / K) =
        K / √(n : ℝ) * Real.log (2 * Fintype.card ι) := by
      field_simp
    rw [h3]
    unfold entropyLog
    have hp1 : 0 ≤ 2 * (1 + p) := by linarith
    have hKn : 0 ≤ K / √(n : ℝ) := by positivity
    gcongr

/-! ### Finite Minkowski inequality -/

/-- Minkowski's inequality in `L_p`, `p ≥ 1`, for a finite sum of `[0, ∞]`-valued functions. -/
theorem lintegral_finsetSum_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, (∑ i ∈ s, f i ω) ^ p ∂μ) ^ (1 / p) ≤ ∑ i ∈ s, (∫⁻ ω, f i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0, hp0]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine (ENNReal.lintegral_Lp_add_le (f := f a) (g := fun ω ↦ ∑ i ∈ s, f i ω) (hf a)
      (Finset.aemeasurable_fun_sum s fun i _ ↦ hf i) hp).trans ?_
    exact add_le_add le_rfl ih

/-- Minkowski's inequality in `L_p`, `p ≥ 1`, in pointwise form. -/
theorem lintegral_add_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, (f ω + g ω) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) + (∫⁻ ω, g ω ^ p ∂μ) ^ (1 / p) :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hp

/-- `‖c‖_p = c` for a constant on a probability space. -/
theorem lintegral_const_rpow_rpow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∫⁻ _ω, c ^ p ∂μ) ^ (1 / p) = c := by
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

/-! ### Brackets dominating the `L₂(P)` norm -/

section Domination

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The bracket size `size` dominates the `L₂(P)` norm of the width of admissible brackets, whose
endpoints are measurable: `P(u − l)² ≤ size(l, u)²`. -/
def DominatesL2 (P : Measure 𝒳) (adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop)
    (size : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ≥0∞) : Prop :=
  ∀ l u, adm l u → Measurable l ∧ Measurable u ∧
    ∫⁻ x, ENNReal.ofReal ((u x - l x) ^ 2) ∂P ≤ size l u ^ 2

/-- The Bernstein "norm" `‖·‖_{P,B}` dominates the `L₂(P)` norm (p. 338). -/
theorem dominatesL2_bernstein (P : Measure 𝒳) :
    DominatesL2 P (BernsteinAdmissible P) (bernsteinBracketSize P) := by
  intro l u h
  refine ⟨h.1, h.2.1, (lintegral_sq_le_bernsteinFunSq P (u - l)).trans (le_of_eq ?_)⟩
  rw [bernsteinBracketSize, bernsteinFun, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The `L₂(P)` norm dominates itself. -/
theorem dominatesL2_l2 (P : Measure 𝒳) : DominatesL2 P (L2Admissible P) (l2BracketSize P) := by
  intro l u h
  refine ⟨h.1, h.2.1, le_of_eq ?_⟩
  have hf : AEStronglyMeasurable (u - l) P := (h.2.1.sub h.1).aestronglyMeasurable
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h2
  rw [l2BracketSize, h2]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rfl

end Domination

/-! ### The shifted bracketing integral -/

section ShiftedIntegral

variable {𝒳 β : Type*} [Preorder β] {adm : (𝒳 → β) → (𝒳 → β) → Prop}
  {size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞}

/-- The shifted bracketing integral `∫_γ^δ √(1 + log N_[](ε, F, ‖·‖)) dε` of Lemma 2.14.19, in
extended values; for `γ = 0` it is `bracketingIntegral`. -/
noncomputable def bracketingIntegralFrom (adm : (𝒳 → β) → (𝒳 → β) → Prop)
    (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞) (γ δ : ℝ) (F : Set (𝒳 → β)) : ℝ≥0∞ :=
  ∫⁻ ε in Set.Ioc γ δ, entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal ε) F)

theorem bracketingIntegralFrom_zero (δ : ℝ) (F : Set (𝒳 → β)) :
    bracketingIntegralFrom adm size 0 δ F = bracketingIntegral adm size δ F := rfl

theorem bracketingIntegralFrom_anti {γ γ' δ : ℝ} (h : γ ≤ γ') (F : Set (𝒳 → β)) :
    bracketingIntegralFrom adm size γ' δ F ≤ bracketingIntegralFrom adm size γ δ F :=
  lintegral_mono_set (Set.Ioc_subset_Ioc_left h)

/-- A finite shifted integral forces `N(ε) < ∞` for every `ε > γ`. -/
theorem bracketingNumber_ne_top_of_bracketingIntegralFrom_ne_top {γ δ : ℝ} (hγδ : γ < δ)
    {F : Set (𝒳 → β)} (hJ : bracketingIntegralFrom adm size γ δ F ≠ ⊤) {ε : ℝ} (hε : γ < ε) :
    bracketingNumber adm size (ENNReal.ofReal ε) F ≠ ⊤ := by
  intro htop
  apply hJ
  refine eq_top_iff.mpr ?_
  have hm : γ < min ε δ := lt_min hε hγδ
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Set.Ioc γ (min ε δ), (⊤ : ℝ≥0∞) := by
        rw [setLIntegral_const, Real.volume_Ioc,
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    _ ≤ ∫⁻ t in Set.Ioc γ (min ε δ),
          entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal t) F) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        have hle := bracketingNumber_antitone_radius (adm := adm) (size := size) (F := F)
          (ENNReal.ofReal_le_ofReal (ht.2.trans (min_le_left ε δ)))
        rw [htop, top_le_iff] at hle
        simp [entropyIntegrand, hle]
    _ ≤ bracketingIntegralFrom adm size γ δ F :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_right (min_le_right ε δ))

/-- `√L(a) ≤` the integrand at `ε` whenever `a ≤ N(ε)`. -/
theorem ofReal_sqrt_entropyLog_le {a : ℕ} {ε : ℝ≥0∞} {F : Set (𝒳 → β)}
    (ha : (a : ℕ∞) ≤ bracketingNumber adm size ε F) :
    ENNReal.ofReal √(entropyLog a) ≤ entropyIntegrand (bracketingNumber adm size ε F) := by
  have h1 := entropyIntegrand_mono ha
  rwa [entropyIntegrand_eq_of_ne_top (ENat.natCast_ne_top _), ENat.toNat_natCast] at h1

/-- The dyadic entropy sum inside `(γ, δ]`: if `a_p ≤ N(δ/2^p)` for `p ≤ Q` and
`γ ≤ δ/2^{Q+1}`, then `Σ_{p ≤ Q} (δ/2^p) √L(a_p) ≤ 2 J̃_γ`. -/
theorem sum_dyadic_entropy_le_from {γ δ : ℝ} (hδ : 0 < δ) {F : Set (𝒳 → β)}
    (hJ : bracketingIntegralFrom adm size γ δ F ≠ ⊤) {Q : ℕ} (hγ : γ ≤ δ / 2 ^ (Q + 1))
    (a : ℕ → ℕ)
    (ha : ∀ p ≤ Q, (a p : ℕ∞) ≤ bracketingNumber adm size (ENNReal.ofReal (δ / 2 ^ p)) F) :
    ∑ p ∈ range (Q + 1), δ / 2 ^ p * √(entropyLog (a p))
      ≤ 2 * (bracketingIntegralFrom adm size γ δ F).toReal := by
  have hanti := antitone_entropyIntegrand_bracketingNumber (adm := adm) (size := size) F
  have he_anti : Antitone fun p : ℕ ↦ δ / 2 ^ p := fun m n h ↦
    div_le_div_of_nonneg_left hδ.le (by positivity) (pow_le_pow_right₀ one_le_two h)
  have hterm : ∀ p ∈ range (Q + 1),
      ENNReal.ofReal (δ / 2 ^ p * √(entropyLog (a p)))
        ≤ 2 * ∫⁻ x in Set.Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p),
          entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal x) F) := by
    intro p hp
    have hpQ : p ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hsub : δ / 2 ^ p - δ / 2 ^ (p + 1) = δ / 2 ^ p / 2 := by
      rw [pow_succ]; field_simp; ring
    calc ENNReal.ofReal (δ / 2 ^ p * √(entropyLog (a p)))
        = 2 * (ENNReal.ofReal (δ / 2 ^ p - δ / 2 ^ (p + 1))
            * ENNReal.ofReal √(entropyLog (a p))) := by
          rw [hsub, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
      _ ≤ 2 * (ENNReal.ofReal (δ / 2 ^ p - δ / 2 ^ (p + 1))
            * entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal (δ / 2 ^ p)) F)) := by
          gcongr
          exact ofReal_sqrt_entropyLog_le (ha p hpQ)
      _ ≤ _ := by
          gcongr
          exact ofReal_sub_mul_le_setLIntegral_Ioc hanti _ _
  have hdisj : Set.PairwiseDisjoint (↑(range (Q + 1)) : Set ℕ)
      fun p ↦ Set.Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p) := by
    have h := Antitone.pairwise_disjoint_on_Ioc_succ he_anti
    simp only [Order.succ_eq_add_one] at h
    exact h.set_pairwise _
  have hunion : (⋃ p ∈ range (Q + 1), Set.Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p)) ⊆
      Set.Ioc γ δ := by
    refine Set.iUnion₂_subset fun p hp ↦ Set.Ioc_subset_Ioc ?_ ?_
    · have hpQ : p + 1 ≤ Q + 1 := by have := Finset.mem_range.mp hp; omega
      exact hγ.trans (he_anti hpQ)
    · simpa using he_anti (Nat.zero_le p)
  have hsum : ENNReal.ofReal
      (∑ p ∈ range (Q + 1), δ / 2 ^ p * √(entropyLog (a p)))
        ≤ 2 * bracketingIntegralFrom adm size γ δ F := by
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by positivity]
    calc _ ≤ ∑ p ∈ range (Q + 1), 2 * ∫⁻ x in Set.Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p),
              entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal x) F) :=
          sum_le_sum hterm
      _ = 2 * ∫⁻ x in ⋃ p ∈ range (Q + 1), Set.Ioc (δ / 2 ^ (p + 1)) (δ / 2 ^ p),
              entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal x) F) := by
          rw [← mul_sum, lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc]
      _ ≤ 2 * bracketingIntegralFrom adm size γ δ F := by
          gcongr
          exact lintegral_mono_set hunion
  have h2J : 2 * bracketingIntegralFrom adm size γ δ F ≠ ⊤ := ENNReal.mul_ne_top (by simp) hJ
  have := (ENNReal.ofReal_le_iff_le_toReal h2J).mp hsum
  simpa [ENNReal.toReal_mul] using this

/-- `(δ − γ) √L(m) ≤ J̃_γ` whenever `m ≤ N(δ)`. -/
theorem sub_mul_sqrt_entropyLog_le_from {γ δ : ℝ} {F : Set (𝒳 → β)}
    (hJ : bracketingIntegralFrom adm size γ δ F ≠ ⊤) {m : ℕ}
    (hm : (m : ℕ∞) ≤ bracketingNumber adm size (ENNReal.ofReal δ) F) :
    (δ - γ) * √(entropyLog m) ≤ (bracketingIntegralFrom adm size γ δ F).toReal := by
  rcases le_or_gt δ γ with hle | hlt
  · have : (δ - γ) * √(entropyLog m) ≤ 0 := by
      nlinarith [Real.sqrt_nonneg (entropyLog m)]
    exact this.trans ENNReal.toReal_nonneg
  have hanti := antitone_entropyIntegrand_bracketingNumber (adm := adm) (size := size) F
  have h := ofReal_sub_mul_le_setLIntegral_Ioc hanti γ δ
  refine (ENNReal.ofReal_le_iff_le_toReal hJ).mp ?_
  rw [ENNReal.ofReal_mul (by linarith)]
  calc ENNReal.ofReal (δ - γ) * ENNReal.ofReal √(entropyLog m)
      ≤ ENNReal.ofReal (δ - γ) *
          entropyIntegrand (bracketingNumber adm size (ENNReal.ofReal δ) F) := by
        gcongr
        exact ofReal_sqrt_entropyLog_le hm
    _ ≤ _ := h

end ShiftedIntegral

/-! ### Integrals controlled by a bracket width in `L₂(P)` -/

section Width

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {l u : 𝒳 → ℝ} {s : ℝ} (hl : Measurable l) (hu : Measurable u)
  (hs : ∫⁻ x, ENNReal.ofReal ((u x - l x) ^ 2) ∂P ≤ ENNReal.ofReal s)
include hl hu hs

omit [IsProbabilityMeasure P] in
theorem integrable_sq_sub_of_lintegral_le :
    Integrable (fun x ↦ (u x - l x) ^ 2) P :=
  ⟨((hu.sub hl).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
      (hs.trans_lt ENNReal.ofReal_lt_top)⟩

omit [IsProbabilityMeasure P] in
theorem integral_sq_sub_le_of_lintegral_le (hs0 : 0 ≤ s) : ∫ x, (u x - l x) ^ 2 ∂P ≤ s := by
  have hm2 : Measurable fun x ↦ (u x - l x) ^ 2 := (hu.sub hl).pow_const 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hm2.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hs0 hs

omit [IsProbabilityMeasure P] in
/-- `g² ≤ a (u − l)²` with `g` measurable gives `P g² ≤ a s`. -/
theorem integral_sq_le_of_sq_le {g : 𝒳 → ℝ} (hg : Measurable g) {a : ℝ} (ha : 0 ≤ a)
    (hgh : ∀ x, g x ^ 2 ≤ a * (u x - l x) ^ 2) (hs0 : 0 ≤ s) : ∫ x, g x ^ 2 ∂P ≤ a * s := by
  have h2 := integrable_sq_sub_of_lintegral_le hl hu hs
  have hg2 : Integrable (fun x ↦ g x ^ 2) P :=
    Integrable.mono' (h2.const_mul a) (hg.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hgh x)
  calc ∫ x, g x ^ 2 ∂P ≤ ∫ x, a * (u x - l x) ^ 2 ∂P :=
        integral_mono hg2 (h2.const_mul a) hgh
    _ = a * ∫ x, (u x - l x) ^ 2 ∂P := integral_const_mul _ _
    _ ≤ a * s := by gcongr; exact integral_sq_sub_le_of_lintegral_le hl hu hs hs0

/-- `g² ≤ a (u − l)²` with `g` measurable gives `g ∈ L₁(P)`. -/
theorem integrable_of_sq_le {g : 𝒳 → ℝ} (hg : Measurable g) {a : ℝ}
    (hgh : ∀ x, g x ^ 2 ≤ a * (u x - l x) ^ 2) : Integrable g P := by
  have h2 := integrable_sq_sub_of_lintegral_le hl hu hs
  refine Integrable.mono' ((h2.const_mul a).add (integrable_const 1)) hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := hgh x
  have h3 := sq_abs (g x)
  have h4 := abs_nonneg (g x)
  simp only [Pi.add_apply]
  nlinarith

omit [IsProbabilityMeasure P] in
/-- `g ≤ (u − l)²/t` gives `P g ≤ s/t`. -/
theorem integral_le_of_le_sq_div {g : 𝒳 → ℝ} {t : ℝ} (ht : 0 < t)
    (hgle : ∀ x, g x ≤ (u x - l x) ^ 2 / t) (hs0 : 0 ≤ s) : ∫ x, g x ∂P ≤ s / t := by
  by_cases hgI : Integrable g P
  · have h2 := integrable_sq_sub_of_lintegral_le hl hu hs
    calc ∫ x, g x ∂P ≤ ∫ x, (u x - l x) ^ 2 / t ∂P := integral_mono hgI (h2.div_const t) hgle
      _ = (∫ x, (u x - l x) ^ 2 ∂P) / t := integral_div _ _
      _ ≤ s / t := by gcongr; exact integral_sq_sub_le_of_lintegral_le hl hu hs hs0
  · rw [integral_undef hgI]; positivity

/-- `g² ≤ (u − l)²` and `s = ε²` give `P g ≤ ε`. -/
theorem integral_le_of_sq_le {g : 𝒳 → ℝ} (hg : Measurable g)
    (hgh : ∀ x, g x ^ 2 ≤ (u x - l x) ^ 2) {ε : ℝ} (hε : 0 < ε) (hsε : s = ε ^ 2) :
    ∫ x, g x ∂P ≤ ε := by
  by_cases hgI : Integrable g P
  · have h2 := integrable_sq_sub_of_lintegral_le hl hu hs
    have hg2 : Integrable (fun x ↦ g x ^ 2) P :=
      Integrable.mono' h2 (hg.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hgh x)
    have hI2 : ∫ x, g x ^ 2 ∂P ≤ ε ^ 2 := by
      have := integral_sq_le_of_sq_le hl hu hs hg zero_le_one (fun x ↦ by
        rw [one_mul]; exact hgh x) (by rw [hsε]; positivity)
      rwa [one_mul, hsε] at this
    have hpt : ∀ x, g x ≤ g x ^ 2 / (2 * ε) + ε / 2 := by
      intro x
      have : g x ^ 2 / (2 * ε) + ε / 2 - g x = (g x - ε) ^ 2 / (2 * ε) := by
        field_simp; ring
      have h0 : 0 ≤ (g x - ε) ^ 2 / (2 * ε) := by positivity
      linarith
    calc ∫ x, g x ∂P ≤ ∫ x, (g x ^ 2 / (2 * ε) + ε / 2) ∂P :=
          integral_mono hgI ((hg2.div_const _).add (integrable_const _)) hpt
      _ = (∫ x, g x ^ 2 ∂P) / (2 * ε) + ε / 2 := by
          rw [integral_add (hg2.div_const _) (integrable_const _), integral_div]
          simp
      _ ≤ ε ^ 2 / (2 * ε) + ε / 2 := by gcongr
      _ = ε := by field_simp; ring
  · rw [integral_undef hgI]; exact hε.le

end Width

/-! ### Root terms and level counts -/

/-- `‖max_i |𝔾ₙ g_i|‖_{Pⁿ,p}`: the `L_p(Pⁿ)` norm of the maximum of the empirical processes of a
family `g`, the form of the root terms of Lemma 2.14.19. -/
noncomputable def lpNormMaxEmpProc {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) (n : ℕ)
    (p : ℝ) {ι : Type*} (g : ι → 𝒳 → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, (⨆ i, ENNReal.ofReal |empProc P (g i) x|) ^ p ∂(Measure.pi fun _ : Fin n ↦ P)) ^ (1 / p)

theorem card_tup_eq_prod_range (N : ℕ → ℕ) (q : ℕ) :
    Fintype.card (Tup N q) = ∏ p ∈ range (q + 1), N p := by
  rw [Tup.card, Fin.prod_univ_eq_prod_range]

/-! ### Arithmetic of the shifted chain -/

/-- `Σ_{q ≤ Q} ε_q Σ_{p ≤ q} a_p ≤ 2 Σ_{p ≤ Q} ε_p a_p` for `ε_p = δ / 2^p`. -/
theorem sum_dyadic_partialSum_self_le {δ : ℝ} (hδ : 0 ≤ δ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (Q : ℕ) :
    ∑ q ∈ range (Q + 1), δ / 2 ^ q * ∑ p ∈ range (q + 1), a p
      ≤ 2 * ∑ p ∈ range (Q + 1), δ / 2 ^ p * a p := by
  have key : ∀ Q : ℕ, ∑ q ∈ range (Q + 1), δ / 2 ^ q * ∑ p ∈ range (q + 1), a p
      + δ / 2 ^ Q * ∑ p ∈ range (Q + 1), a p ≤ 2 * ∑ p ∈ range (Q + 1), δ / 2 ^ p * a p := by
    intro Q
    induction Q with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, pow_zero, div_one]
      linarith
    | succ Q ih =>
      rw [sum_range_succ (fun q ↦ δ / 2 ^ q * ∑ p ∈ range (q + 1), a p) (Q + 1),
        sum_range_succ a (Q + 1), sum_range_succ (fun p ↦ δ / 2 ^ p * a p) (Q + 1)]
      have h1 : δ / 2 ^ (Q + 1) = δ / 2 ^ Q / 2 := by rw [pow_succ, div_div]
      rw [h1]
      nlinarith [ih]
  have h := key Q
  have : 0 ≤ δ / 2 ^ Q * ∑ p ∈ range (Q + 1), a p :=
    mul_nonneg (by positivity) (sum_nonneg fun p _ ↦ ha p)
  linarith

/-- The real budget of the shifted chain with truncation levels
`t_q = s ε_q / √E_{min(q+1, Q)}`: the five families sum to at most `(19 c + 6) Σ_{q ≤ Q} ε_q √E_q`.
-/
theorem shiftBudget_le {δ : ℝ} (hδ : 0 < δ) {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (Q : ℕ)
    {E : ℕ → ℝ} (hE : ∀ q, 1 ≤ E q) (hE0 : E 0 ≤ E (min 1 Q)) {t : ℕ → ℝ}
    (ht : ∀ q, t q = s * (δ / 2 ^ q / √(E (min (q + 1) Q)))) :
    ∑ q ∈ range (Q + 1), 2 * s * ((δ / 2 ^ q) ^ 2 / t q)
      + c * (δ / 2 ^ 0 * √(E 0) + t 0 / s * E 0)
      + ∑ q ∈ Ico 1 (Q + 1), c * (δ / 2 ^ q * √(E q) + t (q - 1) / s * E q)
      + ∑ q ∈ Ico 1 (Q + 1), c * (2 * (δ / 2 ^ (q - 1)) * √(E q) + 2 * t (q - 1) / s * E q)
      + c * (δ / 2 ^ Q * √(E Q) + t Q / s * E Q)
    ≤ (19 * c + 6) * ∑ q ∈ range (Q + 1), δ / 2 ^ q * √(E q) := by
  have hsE : ∀ q, 1 ≤ √(E q) := fun q ↦ Real.one_le_sqrt.2 (hE q)
  have hsE0 : ∀ q, 0 < √(E q) := fun q ↦ zero_lt_one.trans_le (hsE q)
  set U := ∑ q ∈ range (Q + 1), δ / 2 ^ q * √(E q) with hU
  set V := ∑ q ∈ range (Q + 1), δ / 2 ^ q * √(E (min (q + 1) Q)) with hV
  have hterm : ∀ q, 0 ≤ δ / 2 ^ q * √(E q) := fun q ↦ by positivity
  -- the constant term
  have h1 : ∑ q ∈ range (Q + 1), 2 * s * ((δ / 2 ^ q) ^ 2 / t q) = 2 * V := by
    rw [hV, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [ht q]
    exact two_mul_sq_div_thr (by positivity) (hsE0 _) hs
  -- `V ≤ 3 U`
  have hV3 : V ≤ 3 * U := by
    rw [hV, sum_range_succ, show min (Q + 1) Q = Q by omega]
    have e1 : ∑ q ∈ range Q, δ / 2 ^ q * √(E (min (q + 1) Q)) =
        2 * ∑ q ∈ range Q, δ / 2 ^ (q + 1) * √(E (q + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun q hq ↦ ?_
      have hm : min (q + 1) Q = q + 1 := by have := mem_range.1 hq; omega
      have h2 : δ / 2 ^ q = 2 * (δ / 2 ^ (q + 1)) := by rw [pow_succ]; field_simp
      rw [hm, h2]
      ring
    have e2 : U = ∑ q ∈ range Q, δ / 2 ^ (q + 1) * √(E (q + 1)) + δ / 2 ^ 0 * √(E 0) := by
      rw [hU, sum_range_succ']
    have e3 : δ / 2 ^ Q * √(E Q) ≤ U := single_le_sum (fun q _ ↦ hterm q) (self_mem_range_succ Q)
    have e4 := hterm 0
    rw [e1]
    linarith
  -- the `D`-family at level `0`
  have hw0 : δ / 2 ^ 0 * √(E (min (0 + 1) Q)) ≤ V :=
    single_le_sum (f := fun q ↦ δ / 2 ^ q * √(E (min (q + 1) Q)))
      (fun q _ ↦ show 0 ≤ δ / 2 ^ q * √(E (min (q + 1) Q)) by positivity)
      (mem_range.2 (Nat.succ_pos Q))
  have h2 : c * (δ / 2 ^ 0 * √(E 0) + t 0 / s * E 0) ≤
      c * (2 * (δ / 2 ^ 0 * √(E (min (0 + 1) Q)))) := by
    apply mul_le_mul_of_nonneg_left _ hc
    have hE0' : E 0 ≤ E (min (0 + 1) Q) := hE0
    have hl : √(E 0) ≤ √(E (min (0 + 1) Q)) := Real.sqrt_le_sqrt hE0'
    have ht0 : t 0 / s * E 0 = δ / 2 ^ 0 * (E 0 / √(E (min (0 + 1) Q))) := by
      rw [ht 0, mul_div_cancel_left₀ _ hs.ne']
      ring
    have h3 : E 0 / √(E (min (0 + 1) Q)) ≤ √(E (min (0 + 1) Q)) := by
      rw [div_le_iff₀ (hsE0 _), Real.mul_self_sqrt (zero_le_one.trans (hE _))]
      exact hE0'
    rw [ht0]
    have e1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ δ / 2 ^ 0)
    have e2 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ δ / 2 ^ 0)
    linarith
  -- the `B`- and link families
  have hB : ∀ q ∈ Ico 1 (Q + 1), c * (δ / 2 ^ q * √(E q) + t (q - 1) / s * E q) +
      c * (2 * (δ / 2 ^ (q - 1)) * √(E q) + 2 * t (q - 1) / s * E q) ≤
      11 * c * (δ / 2 ^ q * √(E q)) := by
    intro q hq
    obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by have := (mem_Ico.1 hq).1; omega⟩
    have hjQ : min (j + 1) Q = j + 1 := by have := (mem_Ico.1 hq).2; omega
    simp only [Nat.add_sub_cancel]
    rw [ht j, hjQ]
    have h2 : δ / 2 ^ j = 2 * (δ / 2 ^ (j + 1)) := by rw [pow_succ]; field_simp
    have hdiv : s * (δ / 2 ^ j / √(E (j + 1))) / s * E (j + 1) =
        δ / 2 ^ j * √(E (j + 1)) := by
      rw [mul_div_cancel_left₀ _ hs.ne', div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
    have hdiv2 : 2 * (s * (δ / 2 ^ j / √(E (j + 1)))) / s * E (j + 1) =
        2 * (δ / 2 ^ j * √(E (j + 1))) := by
      rw [← hdiv]
      ring
    rw [hdiv, hdiv2, h2]
    exact le_of_eq (by ring)
  have hBL : ∑ q ∈ Ico 1 (Q + 1), c * (δ / 2 ^ q * √(E q) + t (q - 1) / s * E q) +
      ∑ q ∈ Ico 1 (Q + 1), c * (2 * (δ / 2 ^ (q - 1)) * √(E q) + 2 * t (q - 1) / s * E q) ≤
      11 * c * U := by
    rw [← sum_add_distrib]
    calc _ ≤ ∑ q ∈ Ico 1 (Q + 1), 11 * c * (δ / 2 ^ q * √(E q)) := sum_le_sum hB
      _ = 11 * c * ∑ q ∈ Ico 1 (Q + 1), δ / 2 ^ q * √(E q) := by rw [mul_sum]
      _ ≤ 11 * c * U := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
            (fun q hq ↦ mem_range.2 (mem_Ico.1 hq).2) fun q _ _ ↦ hterm q) (by positivity)
  -- the remainder family at level `Q`
  have hA : c * (δ / 2 ^ Q * √(E Q) + t Q / s * E Q) ≤ 2 * c * U := by
    have hQ : min (Q + 1) Q = Q := by omega
    have hq : δ / 2 ^ Q / √(E Q) * E Q = δ / 2 ^ Q * √(E Q) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
    have e : c * (δ / 2 ^ Q * √(E Q) + t Q / s * E Q) = 2 * c * (δ / 2 ^ Q * √(E Q)) := by
      rw [ht Q, hQ, mul_div_cancel_left₀ _ hs.ne', hq]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun q _ ↦ hterm q) (self_mem_range_succ Q))
      (by positivity)
  have hD2 : c * (2 * (δ / 2 ^ 0 * √(E (min (0 + 1) Q)))) ≤ c * (2 * (3 * U)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  rw [h1]
  linarith

/-! ### Chains with given level-`0` representatives -/

namespace BracketChain

variable {𝒳 : Type*} {F : Set (𝒳 → ℝ)} (C : BracketChain F) (t : ℕ → ℝ)

/-- **Lemma D** (`sub_proj_zero_eq`) for an arbitrary sequence `pr` of approximants of `f`:
`f − pr_0 = Σ_{q ≤ Q} (f − pr_q) B_q f + Σ_{1 ≤ q ≤ Q} (pr_q − pr_{q−1}) A_{q−1} f
  + (f − pr_Q) A_Q f`. -/
theorem sub_eq_chain_of_seq (f : F) (pr : ℕ → 𝒳 → ℝ) (Q : ℕ) (x : 𝒳) :
    (f : 𝒳 → ℝ) x - pr 0 x =
      ∑ q ∈ range (Q + 1), ((f : 𝒳 → ℝ) x - pr q x) * C.indB t q (C.idx q f) x
      + ∑ q ∈ Ico 1 (Q + 1), (pr q x - pr (q - 1) x) * C.indA t (q - 1) (C.idx (q - 1) f) x
      + ((f : 𝒳 → ℝ) x - pr Q x) * C.indA t Q (C.idx Q f) x := by
  induction Q with
  | zero =>
    have h0 := C.indB_zero_add_indA_zero t (C.idx 0 f) x
    simp only [zero_add, range_one, sum_singleton, Ico_self, sum_empty, add_zero]
    linear_combination (-((f : 𝒳 → ℝ) x - pr 0 x)) * h0
  | succ Q ih =>
    have h1 := C.indB_succ_add_indA_succ t Q (C.idx (Q + 1) f) x
    rw [C.restrict_idx] at h1
    rw [sum_range_succ, sum_Ico_succ_top (by omega : 1 ≤ Q + 1), Nat.add_sub_cancel]
    linear_combination ih - ((f : 𝒳 → ℝ) x - pr (Q + 1) x) * h1

theorem lowerB_zero (k : Tup C.N 0) : C.lowerB 0 k = C.l 0 (k 0) := by
  refine le_antisymm ((C.lowerB_le_iff k _).2 fun p ↦ ?_) (C.l_le_lowerB k 0)
  obtain rfl := Fin.fin_one_eq_zero p
  exact le_rfl

theorem upperB_zero (k : Tup C.N 0) : C.upperB 0 k = C.u 0 (k 0) := by
  refine le_antisymm (C.upperB_le_u k 0) ((C.le_upperB_iff k _).2 fun p ↦ ?_)
  obtain rfl := Fin.fin_one_eq_zero p
  exact le_rfl

/-- At level `0` the cell width is the width of the bracket. -/
theorem width_zero (k : Tup C.N 0) (x : 𝒳) :
    C.width 0 k x = C.u 0 (k 0) x - C.l 0 (k 0) x := by
  rw [width_apply, lowerB_zero, upperB_zero]

/-- The approximants with the level-`0` representatives replaced by `r`: `r_{k_0}` at level `0`
and the representatives `π_q` of the chain above. -/
noncomputable def shiftRep (r : Fin (C.N 0) → 𝒳 → ℝ) : (q : ℕ) → Tup C.N q → 𝒳 → ℝ
  | 0, k => r (k 0)
  | q + 1, k => C.rep (q + 1) k

theorem shiftRep_of_pos (r : Fin (C.N 0) → 𝒳 → ℝ) {q : ℕ} (hq : 1 ≤ q) (k : Tup C.N q) :
    C.shiftRep r q k = C.rep q k := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rfl

/-- The `D`-family at level `0`: `D_{k_0} A_0(k)`. -/
noncomputable def gShiftD (D : Fin (C.N 0) → 𝒳 → ℝ) (k : Tup C.N 0) (x : 𝒳) : ℝ :=
  D (k 0) x * C.indA t 0 k x

open Classical in
/-- The link family `(pr_q − pr_{q−1}) A_{q−1}` with level-`0` representatives `r`, the zero
function off realized tuples. -/
noncomputable def gShiftLink (r : Fin (C.N 0) → 𝒳 → ℝ) (q : ℕ) (k : Tup C.N q) : 𝒳 → ℝ :=
  if C.Realized q k then fun x ↦ (C.shiftRep r q k x -
      C.shiftRep r (q - 1) (Tup.restrict (Nat.sub_le q 1) k) x) *
    C.indA t (q - 1) (Tup.restrict (Nat.sub_le q 1) k) x else 0

open Classical in
/-- The remainder family `Δ_q A_q`, the zero function off realized tuples. -/
noncomputable def gShiftA (q : ℕ) (k : Tup C.N q) : 𝒳 → ℝ :=
  if C.Realized q k then C.termA t q k else 0

theorem gShiftLink_idx (r : Fin (C.N 0) → 𝒳 → ℝ) (q : ℕ) (f : F) (x : 𝒳) :
    C.gShiftLink t r q (C.idx q f) x =
      (C.shiftRep r q (C.idx q f) x - C.shiftRep r (q - 1) (C.idx (q - 1) f) x) *
        C.indA t (q - 1) (C.idx (q - 1) f) x := by
  unfold gShiftLink
  exact congrFun (ite_eq_left (⟨f, rfl⟩ : C.Realized q (C.idx q f))) x

theorem gShiftA_idx (q : ℕ) (f : F) : C.gShiftA t q (C.idx q f) = C.termA t q (C.idx q f) := by
  unfold gShiftA
  exact ite_eq_left ⟨f, rfl⟩

theorem termA_idx_nonneg (q : ℕ) (f : F) (x : 𝒳) : 0 ≤ C.termA t q (C.idx q f) x :=
  mul_nonneg (C.width_idx_nonneg q f x) (C.indA_nonneg t q _ x)

theorem termA_idx_le (q : ℕ) (f : F) (x : 𝒳) :
    C.termA t q (C.idx q f) x ≤ C.u q (C.cell q f) x - C.l q (C.cell q f) x :=
  (mul_le_of_le_one_right (C.width_idx_nonneg q f x) (C.indA_le_one t q _ x)).trans
    (C.width_idx_le q f x)

theorem abs_gShiftA_le {q : ℕ} (ht : 0 ≤ t q) (k : Tup C.N q) (x : 𝒳) :
    |C.gShiftA t q k x| ≤ t q := by
  unfold gShiftA
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    rw [abs_of_nonneg (C.termA_idx_nonneg t q f x)]
    exact C.width_mul_indA_le_of_nonneg t ht _ x
  · simpa using ht

theorem sq_gShiftA_le (q : ℕ) (k : Tup C.N q) (x : 𝒳) :
    C.gShiftA t q k x ^ 2 ≤ 1 * (C.u q (k (Fin.last q)) x - C.l q (k (Fin.last q)) x) ^ 2 := by
  rw [one_mul]
  unfold gShiftA
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    have h1 := C.termA_idx_nonneg t q f x
    have h2 : C.termA t q (C.idx q f) x ≤
        C.u q (C.idx q f (Fin.last q)) x - C.l q (C.idx q f (Fin.last q)) x :=
      C.termA_idx_le t q f x
    exact pow_le_pow_left₀ h1 h2 2
  · rw [Pi.zero_apply, zero_pow two_ne_zero]; positivity

theorem sq_gB_le (q : ℕ) (k : Tup C.N q) (x : 𝒳) :
    C.gB t q k x ^ 2 ≤ 1 * (C.u q (k (Fin.last q)) x - C.l q (k (Fin.last q)) x) ^ 2 := by
  rw [one_mul]
  unfold gB
  split_ifs with h
  · obtain ⟨f, rfl⟩ := h
    have h1 := C.termB_idx_nonneg t q f x
    have h2 : C.termB t q (C.idx q f) x ≤
        C.u q (C.idx q f (Fin.last q)) x - C.l q (C.idx q f (Fin.last q)) x :=
      C.termB_idx_le t q f x
    exact pow_le_pow_left₀ h1 h2 2
  · rw [Pi.zero_apply, zero_pow two_ne_zero]; positivity

section Representatives

variable {r D : Fin (C.N 0) → 𝒳 → ℝ}

theorem abs_gShiftD_le (hD0 : ∀ i x, 0 ≤ D i x) (hD : ∀ i x, D i x ≤ C.u 0 i x - C.l 0 i x)
    (ht : 0 ≤ t 0) (k : Tup C.N 0) (x : 𝒳) : |C.gShiftD t D k x| ≤ t 0 := by
  unfold gShiftD
  rw [abs_of_nonneg (mul_nonneg (hD0 _ x) (C.indA_nonneg t 0 k x))]
  have h1 : D (k 0) x ≤ C.width 0 k x := by rw [C.width_zero]; exact hD _ x
  exact (mul_le_mul_of_nonneg_right h1 (C.indA_nonneg t 0 k x)).trans
    (C.width_mul_indA_le_of_nonneg t ht k x)

theorem sq_gShiftD_le (hD0 : ∀ i x, 0 ≤ D i x) (hD : ∀ i x, D i x ≤ C.u 0 i x - C.l 0 i x)
    (k : Tup C.N 0) (x : 𝒳) :
    C.gShiftD t D k x ^ 2 ≤ 1 * (C.u 0 (k 0) x - C.l 0 (k 0) x) ^ 2 := by
  unfold gShiftD
  have h0 := hD0 (k 0) x
  have hA0 := C.indA_nonneg t 0 k x
  have h2 : D (k 0) x * C.indA t 0 k x ≤ C.u 0 (k 0) x - C.l 0 (k 0) x :=
    (mul_le_of_le_one_right h0 (C.indA_le_one t 0 k x)).trans (hD (k 0) x)
  rw [one_mul]
  exact pow_le_pow_left₀ (mul_nonneg h0 hA0) h2 2

variable (hD : ∀ i x, D i x ≤ C.u 0 i x - C.l 0 i x)
  (hfD : ∀ (f : F) x, |(f : 𝒳 → ℝ) x - r (C.cell 0 f) x| ≤ D (C.cell 0 f) x)
include hD hfD

/-- `|f − pr_q f| ≤ Δ_q f`. -/
theorem abs_sub_shiftRep_le (q : ℕ) (f : F) (x : 𝒳) :
    |(f : 𝒳 → ℝ) x - C.shiftRep r q (C.idx q f) x| ≤ C.width q (C.idx q f) x := by
  rcases q with _ | q
  · have hw0 : C.width 0 (C.idx 0 f) x = C.u 0 (C.cell 0 f) x - C.l 0 (C.cell 0 f) x :=
      C.width_zero _ x
    rw [hw0]
    exact (hfD f x).trans (hD _ x)
  · exact C.abs_sub_proj_le (q + 1) f x

/-- `|pr_q f − pr_{q−1} f| ≤ 2 Δ_{q−1} f`. -/
theorem abs_shiftRep_sub_pred_le (q : ℕ) (f : F) (x : 𝒳) :
    |C.shiftRep r q (C.idx q f) x - C.shiftRep r (q - 1) (C.idx (q - 1) f) x| ≤
      2 * C.width (q - 1) (C.idx (q - 1) f) x := by
  rcases q with _ | _ | q
  · have hw := C.width_idx_nonneg 0 f x
    show |C.shiftRep r 0 (C.idx 0 f) x - C.shiftRep r 0 (C.idx 0 f) x| ≤
      2 * C.width 0 (C.idx 0 f) x
    rw [sub_self, abs_zero]
    linarith
  · have h1 : |(f : 𝒳 → ℝ) x - C.proj 1 f x| ≤ C.width 1 (C.idx 1 f) x :=
      C.abs_sub_proj_le 1 f x
    have h2 : C.width 1 (C.idx 1 f) x ≤ C.width 0 (C.idx 0 f) x := C.width_idx_le_pred 1 f x
    have h3 := hfD f x
    have h4 := hD (C.cell 0 f) x
    have hw0 : C.width 0 (C.idx 0 f) x = C.u 0 (C.cell 0 f) x - C.l 0 (C.cell 0 f) x :=
      C.width_zero _ x
    show |C.proj 1 f x - r (C.cell 0 f) x| ≤ 2 * C.width 0 (C.idx 0 f) x
    have h5 := abs_sub_le (C.proj 1 f x) ((f : 𝒳 → ℝ) x) (r (C.cell 0 f) x)
    rw [abs_sub_comm] at h1
    linarith
  · have h : |C.proj (q + 2) f x - C.proj (q + 1) f x| ≤ C.width (q + 1) (C.idx (q + 1) f) x :=
      C.abs_proj_sub_proj_pred_le (q + 2) f x
    have hw := C.width_idx_nonneg (q + 1) f x
    show |C.proj (q + 2) f x - C.proj (q + 1) f x| ≤ 2 * C.width (q + 1) (C.idx (q + 1) f) x
    linarith

theorem abs_gShiftLink_idx_le (q : ℕ) (f : F) (x : 𝒳) :
    |C.gShiftLink t r q (C.idx q f) x| ≤
      2 * (C.width (q - 1) (C.idx (q - 1) f) x * C.indA t (q - 1) (C.idx (q - 1) f) x) := by
  rw [C.gShiftLink_idx, abs_mul, abs_of_nonneg (C.indA_nonneg t _ _ x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (C.abs_shiftRep_sub_pred_le hD hfD q f x)
    (C.indA_nonneg t _ _ x)

theorem abs_gShiftLink_le {q : ℕ} (ht : 0 ≤ t (q - 1)) (k : Tup C.N q) (x : 𝒳) :
    |C.gShiftLink t r q k x| ≤ 2 * t (q - 1) := by
  by_cases h : C.Realized q k
  · obtain ⟨f, rfl⟩ := h
    refine (C.abs_gShiftLink_idx_le t hD hfD q f x).trans ?_
    gcongr
    exact C.width_mul_indA_le_of_nonneg t ht _ x
  · have h0 : C.gShiftLink t r q k = 0 := by unfold gShiftLink; exact ite_eq_right h
    rw [h0, Pi.zero_apply, abs_zero]
    linarith

theorem sq_gShiftLink_le (q : ℕ) (k : Tup C.N q) (x : 𝒳) :
    C.gShiftLink t r q k x ^ 2 ≤
      4 * (C.u (q - 1) (Tup.restrict (Nat.sub_le q 1) k (Fin.last (q - 1))) x -
        C.l (q - 1) (Tup.restrict (Nat.sub_le q 1) k (Fin.last (q - 1))) x) ^ 2 := by
  by_cases h : C.Realized q k
  · obtain ⟨f, rfl⟩ := h
    have h1 := C.abs_gShiftLink_idx_le t hD hfD q f x
    have h2 : C.width (q - 1) (C.idx (q - 1) f) x ≤
        C.u (q - 1) (Tup.restrict (Nat.sub_le q 1) (C.idx q f) (Fin.last (q - 1))) x -
          C.l (q - 1) (Tup.restrict (Nat.sub_le q 1) (C.idx q f) (Fin.last (q - 1))) x :=
      C.width_idx_le (q - 1) f x
    have h0 := C.width_idx_nonneg (q - 1) f x
    have hA := C.indA_le_one t (q - 1) (C.idx (q - 1) f) x
    have hA0 := C.indA_nonneg t (q - 1) (C.idx (q - 1) f) x
    have h3 : C.width (q - 1) (C.idx (q - 1) f) x * C.indA t (q - 1) (C.idx (q - 1) f) x ≤
        C.width (q - 1) (C.idx (q - 1) f) x := mul_le_of_le_one_right h0 hA
    calc C.gShiftLink t r q (C.idx q f) x ^ 2 = |C.gShiftLink t r q (C.idx q f) x| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (2 * (C.u (q - 1) (Tup.restrict (Nat.sub_le q 1) (C.idx q f) (Fin.last (q - 1))) x -
            C.l (q - 1) (Tup.restrict (Nat.sub_le q 1) (C.idx q f) (Fin.last (q - 1))) x)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      _ = _ := by ring
  · have h0 : C.gShiftLink t r q k = 0 := by unfold gShiftLink; exact ite_eq_right h
    rw [h0, Pi.zero_apply, zero_pow two_ne_zero]
    positivity

end Representatives

/-! ### Measurability of the families -/

section MeasurabilityShift

variable [MeasurableSpace 𝒳] {C} {r D : Fin (C.N 0) → 𝒳 → ℝ}
  (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
include hm

theorem measurable_gShiftA (q : ℕ) (k : Tup C.N q) : Measurable (C.gShiftA t q k) := by
  unfold gShiftA
  split_ifs
  · exact measurable_termA t hm q k
  · exact measurable_const

theorem measurable_gShiftD (hDm : ∀ i, Measurable (D i)) (k : Tup C.N 0) :
    Measurable (C.gShiftD t D k) :=
  (hDm (k 0)).mul (measurable_indA t hm 0 k)

omit hm in
theorem measurable_shiftRep (hFm : ∀ g ∈ F, Measurable g) (hr : ∀ i, Measurable (r i))
    (q : ℕ) (k : Tup C.N q) : Measurable (C.shiftRep r q k) := by
  rcases q with _ | q
  · exact hr _
  · exact measurable_rep hFm (q + 1) k

theorem measurable_gShiftLink (hFm : ∀ g ∈ F, Measurable g) (hr : ∀ i, Measurable (r i))
    (q : ℕ) (k : Tup C.N q) : Measurable (C.gShiftLink t r q k) := by
  unfold gShiftLink
  split_ifs
  · exact ((measurable_shiftRep hFm hr q k).sub (measurable_shiftRep hFm hr _ _)).mul
      (measurable_indA t hm _ _)
  · exact measurable_const

end MeasurabilityShift

/-! ### The centering and the pointwise shifted chaining bound -/

open Classical in
/-- The centering `e(f) = 2 √n P Δ_Q f A_Q f` of Lemma 2.14.19 (with `q₂ = Q`), and `0` off
`F`. -/
noncomputable def shiftCenter [MeasurableSpace 𝒳] (P : Measure 𝒳) (n Q : ℕ) (g : 𝒳 → ℝ) : ℝ :=
  if h : g ∈ F then 2 * Real.sqrt n * ∫ y, C.termA t Q (C.idx Q ⟨g, h⟩) y ∂P else 0

theorem shiftCenter_of_mem [MeasurableSpace 𝒳] (P : Measure 𝒳) (n Q : ℕ) (f : F) :
    C.shiftCenter t P n Q f = 2 * Real.sqrt n * ∫ y, C.termA t Q (C.idx Q f) y ∂P := by
  unfold shiftCenter
  exact dite_eq_left f.2

section Core

variable [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {C}
  {r D : Fin (C.N 0) → 𝒳 → ℝ} {δ : ℝ} {Q : ℕ}
  (hFm : ∀ g ∈ F, Measurable g) (hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i))
  (hs : ∀ q ≤ Q, ∀ i, ∫⁻ x, ENNReal.ofReal ((C.u q i x - C.l q i x) ^ 2) ∂P ≤
    ENNReal.ofReal ((δ / 2 ^ q) ^ 2))
  (hr : ∀ i, Measurable (r i) ∧ Integrable (r i) P) (hDm : ∀ i, Measurable (D i))
  (hD0 : ∀ i x, 0 ≤ D i x) (hD : ∀ i x, D i x ≤ C.u 0 i x - C.l 0 i x)
  (hfD : ∀ (f : F) x, |(f : 𝒳 → ℝ) x - r (C.cell 0 f) x| ≤ D (C.cell 0 f) x)

include hm hs hDm hD0 hD in
theorem integrable_envelope_zero (i : Fin (C.N 0)) : Integrable (D i) P :=
  integrable_of_sq_le (hm 0 i).1 (hm 0 i).2 (hs 0 (Nat.zero_le Q) i) (hDm i) (a := 1)
    fun x ↦ by rw [one_mul]; exact pow_le_pow_left₀ (hD0 i x) (hD i x) 2

include hFm hm hs hr hDm hD0 hD hfD in
theorem integrable_of_mem_shift {g : 𝒳 → ℝ} (hg : g ∈ F) : Integrable g P := by
  let f : F := ⟨g, hg⟩
  have hDi := integrable_envelope_zero hm hs hDm hD0 hD (C.cell 0 f)
  have hdiff : Integrable (fun x ↦ g x - r (C.cell 0 f) x) P :=
    hDi.mono' ((hFm g hg).sub (hr _).1).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hfD f x)
  refine ((hr (C.cell 0 f)).2.add hdiff).congr (ae_of_all _ fun x ↦ ?_)
  simp

include hFm hm hs hr hDm hD0 hD hfD in
/-- The chain decomposition with level-`0` representatives `r` (`sub_eq_chain_of_seq`), linearity
and the bounds on its pieces, pointwise in the sample. -/
theorem empProc_sub_shiftCenter_le (ht : ∀ q, 0 < t q) (f : F) {n : ℕ} (x : Fin n → 𝒳) :
    empProc P (f : 𝒳 → ℝ) x - 2 * Real.sqrt n * ∫ y, C.termA t Q (C.idx Q f) y ∂P ≤
      ∑ q ∈ range (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q)
      + |empProc P (C.gShiftD t D (C.idx 0 f)) x|
      + ∑ q ∈ Ico 1 (Q + 1), |empProc P (C.gB t q (C.idx q f)) x|
      + ∑ q ∈ Ico 1 (Q + 1), |empProc P (C.gShiftLink t r q (C.idx q f)) x|
      + |empProc P (C.gShiftA t Q (C.idx Q f)) x|
      + |empProc P (r (C.cell 0 f)) x| + |empProc P (D (C.cell 0 f)) x| := by
  have hint : ∀ g ∈ F, Integrable g P := fun g hg ↦
    integrable_of_mem_shift hFm hm hs hr hDm hD0 hD hfD hg
  have hf := hint f f.2
  have hpr : ∀ q, Integrable (C.shiftRep r q (C.idx q f)) P := by
    intro q
    rcases q with _ | q
    · exact (hr _).2
    · exact hint _ (C.proj_mem (q + 1) f)
  have hDc := integrable_envelope_zero hm hs hDm hD0 hD (C.cell 0 f)
  have hpB : ∀ q, Integrable (fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r q (C.idx q f) y) *
      C.indB t q (C.idx q f) y) P := fun q ↦
    integrable_mul_ind (hf.sub (hpr q)) (measurable_indB t hm _ _)
      (C.indB_nonneg t q _) (C.indB_le_one t q _)
  have hpL : ∀ q, Integrable (fun y ↦ (C.shiftRep r q (C.idx q f) y -
      C.shiftRep r (q - 1) (C.idx (q - 1) f) y) * C.indA t (q - 1) (C.idx (q - 1) f) y) P :=
    fun q ↦ integrable_mul_ind ((hpr q).sub (hpr (q - 1))) (measurable_indA t hm _ _)
      (C.indA_nonneg t _ _) (C.indA_le_one t _ _)
  have hrem : Integrable (fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r Q (C.idx Q f) y) *
      C.indA t Q (C.idx Q f) y) P :=
    integrable_mul_ind (hf.sub (hpr Q)) (measurable_indA t hm _ _)
      (C.indA_nonneg t _ _) (C.indA_le_one t _ _)
  have hsplit : ∀ y, ∑ q ∈ range (Q + 1), ((f : 𝒳 → ℝ) y - C.shiftRep r q (C.idx q f) y) *
      C.indB t q (C.idx q f) y =
      ((f : 𝒳 → ℝ) y - C.shiftRep r 0 (C.idx 0 f) y) * C.indB t 0 (C.idx 0 f) y +
      ∑ q ∈ Ico 1 (Q + 1), ((f : 𝒳 → ℝ) y - C.shiftRep r q (C.idx q f) y) *
        C.indB t q (C.idx q f) y := by
    intro y
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < Q + 1)]
  have hdecomp : (f : 𝒳 → ℝ) = C.shiftRep r 0 (C.idx 0 f) +
      ((fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r 0 (C.idx 0 f) y) * C.indB t 0 (C.idx 0 f) y) +
        (((∑ q ∈ Ico 1 (Q + 1), fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r q (C.idx q f) y) *
            C.indB t q (C.idx q f) y)
          + (∑ q ∈ Ico 1 (Q + 1), fun y ↦ (C.shiftRep r q (C.idx q f) y -
            C.shiftRep r (q - 1) (C.idx (q - 1) f) y) * C.indA t (q - 1) (C.idx (q - 1) f) y))
          + fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r Q (C.idx Q f) y) *
            C.indA t Q (C.idx Q f) y)) := by
    funext y
    have h := C.sub_eq_chain_of_seq t f (fun q ↦ C.shiftRep r q (C.idx q f)) Q y
    rw [hsplit y] at h
    simp only [Pi.add_apply, Finset.sum_apply]
    linarith
  have hSB := integrable_finsetSum' (Ico 1 (Q + 1)) fun q _ ↦ hpB q
  have hSL := integrable_finsetSum' (Ico 1 (Q + 1)) fun q _ ↦ hpL q
  have hG : empProc P (f : 𝒳 → ℝ) x = empProc P (C.shiftRep r 0 (C.idx 0 f)) x +
      (empProc P (fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r 0 (C.idx 0 f) y) *
          C.indB t 0 (C.idx 0 f) y) x +
        ((∑ q ∈ Ico 1 (Q + 1), empProc P (fun y ↦ ((f : 𝒳 → ℝ) y -
            C.shiftRep r q (C.idx q f) y) * C.indB t q (C.idx q f) y) x
          + ∑ q ∈ Ico 1 (Q + 1), empProc P (fun y ↦ (C.shiftRep r q (C.idx q f) y -
            C.shiftRep r (q - 1) (C.idx (q - 1) f) y) *
              C.indA t (q - 1) (C.idx (q - 1) f) y) x)
          + empProc P (fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r Q (C.idx Q f) y) *
            C.indA t Q (C.idx Q f) y) x)) := by
    rw [empProc_congr P hdecomp x,
      empProc_add P (hpr 0) ((hpB 0).add ((hSB.add hSL).add hrem)),
      empProc_add P (hpB 0) ((hSB.add hSL).add hrem), empProc_add P (hSB.add hSL) hrem,
      empProc_add P hSB hSL, empProc_finset_sum P _ (fun q _ ↦ hpB q),
      empProc_finset_sum P _ (fun q _ ↦ hpL q)]
  have hsn : (0 : ℝ) ≤ 2 * Real.sqrt n := by positivity
  -- level `0`: `(f − r_c) B₀ = D_c B₀ ± …` and `D_c B₀ = D_c − D_c A₀`
  have hB0 : empProc P (fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r 0 (C.idx 0 f) y) *
      C.indB t 0 (C.idx 0 f) y) x ≤ |empProc P (D (C.cell 0 f)) x| +
        |empProc P (C.gShiftD t D (C.idx 0 f)) x| +
          2 * Real.sqrt n * ((δ / 2 ^ 0) ^ 2 / t 0) := by
    have hhI : Integrable (fun y ↦ D (C.cell 0 f) y * C.indB t 0 (C.idx 0 f) y) P :=
      integrable_mul_ind hDc (measurable_indB t hm _ _) (C.indB_nonneg t 0 _)
        (C.indB_le_one t 0 _)
    have hAI : Integrable (C.gShiftD t D (C.idx 0 f)) P :=
      integrable_mul_ind hDc (measurable_indA t hm _ _) (C.indA_nonneg t 0 _)
        (C.indA_le_one t 0 _)
    have hle : ∀ y, |((f : 𝒳 → ℝ) y - C.shiftRep r 0 (C.idx 0 f) y) *
        C.indB t 0 (C.idx 0 f) y| ≤ D (C.cell 0 f) y * C.indB t 0 (C.idx 0 f) y := fun y ↦ by
      rw [abs_mul, abs_of_nonneg (C.indB_nonneg t 0 _ y)]
      exact mul_le_mul_of_nonneg_right (hfD f y) (C.indB_nonneg t 0 _ y)
    have h1 := abs_empProc_le_of_abs_le P (hpB 0) hhI hle x
    have h2 : empProc P (D (C.cell 0 f)) x =
        empProc P (fun y ↦ D (C.cell 0 f) y * C.indB t 0 (C.idx 0 f) y) x +
          empProc P (C.gShiftD t D (C.idx 0 f)) x := by
      rw [← empProc_add P hhI hAI]
      refine empProc_congr P (funext fun y ↦ ?_) x
      have h01 := C.indB_zero_add_indA_zero t (C.idx 0 f) y
      show D (C.cell 0 f) y = D (C.cell 0 f) y * C.indB t 0 (C.idx 0 f) y +
        D (C.cell 0 f) y * C.indA t 0 (C.idx 0 f) y
      rw [← mul_add, h01, mul_one]
    have h3 : ∫ y, D (C.cell 0 f) y * C.indB t 0 (C.idx 0 f) y ∂P ≤
        (δ / 2 ^ 0) ^ 2 / t 0 := by
      refine integral_le_of_le_sq_div (hm 0 (C.cell 0 f)).1 (hm 0 (C.cell 0 f)).2
        (hs 0 (Nat.zero_le Q) (C.cell 0 f)) (ht 0) (fun y ↦ ?_) (by positivity)
      have hw0 : C.width 0 (C.idx 0 f) y = C.u 0 (C.cell 0 f) y - C.l 0 (C.cell 0 f) y :=
        C.width_zero _ y
      calc D (C.cell 0 f) y * C.indB t 0 (C.idx 0 f) y
          ≤ C.width 0 (C.idx 0 f) y * C.indB t 0 (C.idx 0 f) y :=
            mul_le_mul_of_nonneg_right (by rw [hw0]; exact hD _ y) (C.indB_nonneg t 0 _ y)
        _ ≤ C.width 0 (C.idx 0 f) y ^ 2 / t 0 := C.termB_le_sq_div t (ht 0) _ y
        _ = _ := by rw [hw0]
    have h5 := mul_le_mul_of_nonneg_left h3 hsn
    have h6 := abs_add_le (empProc P (D (C.cell 0 f)) x)
      (-(empProc P (C.gShiftD t D (C.idx 0 f)) x))
    rw [abs_neg] at h6
    have e : empProc P (fun y ↦ D (C.cell 0 f) y * C.indB t 0 (C.idx 0 f) y) x =
        empProc P (D (C.cell 0 f)) x + -(empProc P (C.gShiftD t D (C.idx 0 f)) x) := by
      linarith
    rw [e] at h1
    exact (le_abs_self _).trans (by linarith)
  -- levels `1 ≤ q ≤ Q`
  have hBq : ∀ q ∈ Ico 1 (Q + 1), empProc P (fun y ↦ ((f : 𝒳 → ℝ) y -
      C.shiftRep r q (C.idx q f) y) * C.indB t q (C.idx q f) y) x ≤
        |empProc P (C.gB t q (C.idx q f)) x| + 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q) := by
    intro q hq
    have hqQ : q ≤ Q := by have := (Finset.mem_Ico.1 hq).2; omega
    have hsq := hs q hqQ (C.cell q f)
    have hTI : Integrable (C.termB t q (C.idx q f)) P :=
      integrable_of_sq_le (hm q _).1 (hm q _).2 hsq (measurable_termB t hm q _) (a := 1)
        fun y ↦ by
          rw [one_mul]
          exact pow_le_pow_left₀ (C.termB_idx_nonneg t q f y) (C.termB_idx_le t q f y) 2
    have hle : ∀ y, |((f : 𝒳 → ℝ) y - C.shiftRep r q (C.idx q f) y) *
        C.indB t q (C.idx q f) y| ≤ C.termB t q (C.idx q f) y := fun y ↦ by
      rw [abs_mul, abs_of_nonneg (C.indB_nonneg t q _ y)]
      exact mul_le_mul_of_nonneg_right (C.abs_sub_shiftRep_le hD hfD q f y)
        (C.indB_nonneg t q _ y)
    have h1 := abs_empProc_le_of_abs_le P (hpB q) hTI hle x
    have e : empProc P (C.termB t q (C.idx q f)) x = empProc P (C.gB t q (C.idx q f)) x := by
      rw [C.gB_idx]
    rw [e] at h1
    have h3 : ∫ y, C.termB t q (C.idx q f) y ∂P ≤ (δ / 2 ^ q) ^ 2 / t q := by
      refine integral_le_of_le_sq_div (hm q _).1 (hm q _).2 hsq (ht q) (fun y ↦ ?_)
        (by positivity)
      exact (C.termB_le_sq_div t (ht q) _ y).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (C.width_idx_nonneg q f y) (C.width_idx_le q f y) 2) (ht q).le)
    have h4 := mul_le_mul_of_nonneg_left h3 hsn
    exact (le_abs_self _).trans (by linarith)
  -- links
  have hL : ∀ q, empProc P (fun y ↦ (C.shiftRep r q (C.idx q f) y -
      C.shiftRep r (q - 1) (C.idx (q - 1) f) y) * C.indA t (q - 1) (C.idx (q - 1) f) y) x =
      empProc P (C.gShiftLink t r q (C.idx q f)) x := fun q ↦
    empProc_congr P (show _ = C.gShiftLink t r q (C.idx q f) from
      funext fun y ↦ (C.gShiftLink_idx t r q f y).symm) x
  -- the remainder at level `Q`
  have hR : empProc P (fun y ↦ ((f : 𝒳 → ℝ) y - C.shiftRep r Q (C.idx Q f) y) *
      C.indA t Q (C.idx Q f) y) x - 2 * Real.sqrt n * ∫ y, C.termA t Q (C.idx Q f) y ∂P ≤
        |empProc P (C.gShiftA t Q (C.idx Q f)) x| := by
    have hsq := hs Q le_rfl (C.cell Q f)
    have hTI : Integrable (C.termA t Q (C.idx Q f)) P :=
      integrable_of_sq_le (hm Q _).1 (hm Q _).2 hsq (measurable_termA t hm Q _) (a := 1)
        fun y ↦ by
          rw [one_mul]
          exact pow_le_pow_left₀ (C.termA_idx_nonneg t Q f y) (C.termA_idx_le t Q f y) 2
    have hle : ∀ y, |((f : 𝒳 → ℝ) y - C.shiftRep r Q (C.idx Q f) y) *
        C.indA t Q (C.idx Q f) y| ≤ C.termA t Q (C.idx Q f) y := fun y ↦ by
      rw [abs_mul, abs_of_nonneg (C.indA_nonneg t Q _ y)]
      exact mul_le_mul_of_nonneg_right (C.abs_sub_shiftRep_le hD hfD Q f y)
        (C.indA_nonneg t Q _ y)
    have h1 := abs_empProc_le_of_abs_le P hrem hTI hle x
    have e : empProc P (C.termA t Q (C.idx Q f)) x = empProc P (C.gShiftA t Q (C.idx Q f)) x := by
      rw [C.gShiftA_idx]
    rw [e] at h1
    have h2 := le_abs_self (empProc P (fun y ↦ ((f : 𝒳 → ℝ) y -
      C.shiftRep r Q (C.idx Q f) y) * C.indA t Q (C.idx Q f) y) x)
    linarith
  have hsumB := Finset.sum_le_sum hBq
  rw [Finset.sum_add_distrib] at hsumB
  have hsumL : ∑ q ∈ Ico 1 (Q + 1), empProc P (fun y ↦ (C.shiftRep r q (C.idx q f) y -
      C.shiftRep r (q - 1) (C.idx (q - 1) f) y) * C.indA t (q - 1) (C.idx (q - 1) f) y) x ≤
      ∑ q ∈ Ico 1 (Q + 1), |empProc P (C.gShiftLink t r q (C.idx q f)) x| :=
    Finset.sum_le_sum fun q _ ↦ (hL q).le.trans (le_abs_self _)
  have hconst : ∑ q ∈ range (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q) =
      2 * Real.sqrt n * ((δ / 2 ^ 0) ^ 2 / t 0) +
        ∑ q ∈ Ico 1 (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < Q + 1)]
  have h0 : empProc P (C.shiftRep r 0 (C.idx 0 f)) x ≤ |empProc P (r (C.cell 0 f)) x| :=
    le_abs_self _
  rw [hG]
  linarith

include hm hs in
/-- `|e(f)| ≤ 2 √n ε_Q`. -/
theorem abs_shiftCenter_le (hδ : 0 < δ) (n : ℕ) (g : 𝒳 → ℝ) :
    |C.shiftCenter t P n Q g| ≤ 2 * Real.sqrt n * (δ / 2 ^ Q) := by
  by_cases hg : g ∈ F
  · have he : C.shiftCenter t P n Q g =
        2 * Real.sqrt n * ∫ y, C.termA t Q (C.idx Q ⟨g, hg⟩) y ∂P :=
      C.shiftCenter_of_mem t P n Q ⟨g, hg⟩
    have hsq := hs Q le_rfl (C.cell Q ⟨g, hg⟩)
    have h0 : 0 ≤ ∫ y, C.termA t Q (C.idx Q ⟨g, hg⟩) y ∂P :=
      integral_nonneg fun y ↦ C.termA_idx_nonneg t Q _ y
    have h1 : ∫ y, C.termA t Q (C.idx Q ⟨g, hg⟩) y ∂P ≤ δ / 2 ^ Q :=
      integral_le_of_sq_le (hm Q _).1 (hm Q _).2 hsq (measurable_termA t hm Q _)
        (fun y ↦ pow_le_pow_left₀ (C.termA_idx_nonneg t Q _ y) (C.termA_idx_le t Q _ y) 2)
        (by positivity) rfl
    rw [he, abs_of_nonneg (mul_nonneg (by positivity) h0)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · unfold shiftCenter
    rw [dite_eq_right hg, abs_zero]
    positivity

include hFm hm hs hr hDm hD0 hD hfD in
/-- The shifted empirical supremum is dominated pointwise by the chain majorant. -/
theorem iSup_sub_shiftCenter_le (ht : ∀ q, 0 < t q) {n : ℕ} (x : Fin n → 𝒳) :
    ⨆ g ∈ F, ENNReal.ofReal (empProc P g x - C.shiftCenter t P n Q g) ≤
      ENNReal.ofReal (∑ q ∈ range (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q))
      + (⨆ k, ENNReal.ofReal |empProc P (C.gShiftD t D k) x|)
      + ∑ q ∈ Ico 1 (Q + 1), (⨆ k, ENNReal.ofReal |empProc P (C.gB t q k) x|)
      + ∑ q ∈ Ico 1 (Q + 1), (⨆ k, ENNReal.ofReal |empProc P (C.gShiftLink t r q k) x|)
      + (⨆ k, ENNReal.ofReal |empProc P (C.gShiftA t Q k) x|)
      + (⨆ i, ENNReal.ofReal |empProc P (r i) x|)
      + (⨆ i, ENNReal.ofReal |empProc P (D i) x|) := by
  refine iSup₂_le fun g hg ↦ ?_
  have he : C.shiftCenter t P n Q g =
      2 * Real.sqrt n * ∫ y, C.termA t Q (C.idx Q ⟨g, hg⟩) y ∂P :=
    C.shiftCenter_of_mem t P n Q ⟨g, hg⟩
  have h := empProc_sub_shiftCenter_le t hFm hm hs hr hDm hD0 hD hfD ht ⟨g, hg⟩ x
  rw [← he] at h
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  refine ENNReal.ofReal_add_le.trans
    (add_le_add ?_ (le_iSup (fun i ↦ ENNReal.ofReal |empProc P (D i) x|) _))
  refine ENNReal.ofReal_add_le.trans
    (add_le_add ?_ (le_iSup (fun i ↦ ENNReal.ofReal |empProc P (r i) x|) _))
  refine ENNReal.ofReal_add_le.trans
    (add_le_add ?_ (le_iSup (fun k ↦ ENNReal.ofReal |empProc P (C.gShiftA t Q k) x|) _))
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl
        (le_iSup (fun k ↦ ENNReal.ofReal |empProc P (C.gShiftD t D k) x|) _))
    · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
      exact sum_le_sum fun q _ ↦ le_iSup (fun k ↦ ENNReal.ofReal |empProc P (C.gB t q k) x|) _
  · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact sum_le_sum fun q _ ↦
      le_iSup (fun k ↦ ENNReal.ofReal |empProc P (C.gShiftLink t r q k) x|) _

include hFm hm hs hr hDm hD0 hD hfD in
/-- The `L_p(Pⁿ)` norm of the chain majorant, family by family (Lemma M*ₚ). -/
theorem lintegral_rpow_shiftMajorant_le (ht : ∀ q, 0 < t q) (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : 1 ≤ p) (hne : F.Nonempty) {E : ℕ → ℝ}
    (hE : ∀ q, E q = entropyLog (Fintype.card (Tup C.N q))) :
    (∫⁻ x, (ENNReal.ofReal (∑ q ∈ range (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q))
      + (⨆ k, ENNReal.ofReal |empProc P (C.gShiftD t D k) x|)
      + ∑ q ∈ Ico 1 (Q + 1), (⨆ k, ENNReal.ofReal |empProc P (C.gB t q k) x|)
      + ∑ q ∈ Ico 1 (Q + 1), (⨆ k, ENNReal.ofReal |empProc P (C.gShiftLink t r q k) x|)
      + (⨆ k, ENNReal.ofReal |empProc P (C.gShiftA t Q k) x|)) ^ p
        ∂(Measure.pi fun _ : Fin n ↦ P)) ^ (1 / p) ≤
      ENNReal.ofReal (∑ q ∈ range (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q)
        + 2 * (1 + p) * (δ / 2 ^ 0 * √(E 0) + t 0 / Real.sqrt n * E 0)
        + ∑ q ∈ Ico 1 (Q + 1),
            2 * (1 + p) * (δ / 2 ^ q * √(E q) + t (q - 1) / Real.sqrt n * E q)
        + ∑ q ∈ Ico 1 (Q + 1), 2 * (1 + p) *
            (2 * (δ / 2 ^ (q - 1)) * √(E q) + 2 * t (q - 1) / Real.sqrt n * E q)
        + 2 * (1 + p) * (δ / 2 ^ Q * √(E Q) + t Q / Real.sqrt n * E Q)) := by
  obtain ⟨f₀, hf₀⟩ := hne
  have hnek : ∀ q, Nonempty (Tup C.N q) := fun q ↦ ⟨C.idx q ⟨f₀, hf₀⟩⟩
  have hp0 : 0 < p := by linarith
  have hE0 : ∀ q, 0 ≤ E q := fun q ↦ by rw [hE]; exact zero_le_one.trans (one_le_entropyLog _)
  have mD := measurable_iSup_abs_empProc (P := P) (C.gShiftD t D)
    (measurable_gShiftD t hm hDm) n
  have mB : ∀ q, Measurable fun x : Fin n → 𝒳 ↦
      ⨆ k, ENNReal.ofReal |empProc P (C.gB t q k) x| := fun q ↦
    measurable_iSup_abs_empProc (P := P) (C.gB t q) (measurable_gB t hm q) n
  have mL : ∀ q, Measurable fun x : Fin n → 𝒳 ↦
      ⨆ k, ENNReal.ofReal |empProc P (C.gShiftLink t r q k) x| := fun q ↦
    measurable_iSup_abs_empProc (P := P) (C.gShiftLink t r q)
      (measurable_gShiftLink t hm hFm (fun i ↦ (hr i).1) q) n
  have mA := measurable_iSup_abs_empProc (P := P) (C.gShiftA t Q) (measurable_gShiftA t hm Q) n
  have mSB := Finset.measurable_sum (Ico 1 (Q + 1)) fun q _ ↦ mB q
  have mSL := Finset.measurable_sum (Ico 1 (Q + 1)) fun q _ ↦ mL q
  have hD' : (∫⁻ x, (⨆ k, ENNReal.ofReal |empProc P (C.gShiftD t D k) x|) ^ p
      ∂(Measure.pi fun _ : Fin n ↦ P)) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (1 + p) * (δ / 2 ^ 0 * √(E 0) + t 0 / Real.sqrt n * E 0)) := by
    have := hnek 0
    rw [hE 0]
    refine lintegral_iSup_empProc_rpow_le_of_bounded P (C.gShiftD t D)
      (measurable_gShiftD t hm hDm) (by positivity) (ht 0)
      (fun k x ↦ C.abs_gShiftD_le t hD0 hD (ht 0).le k x) (fun k ↦ ?_) hn hp
    have := integral_sq_le_of_sq_le (hm 0 (k 0)).1 (hm 0 (k 0)).2 (hs 0 (Nat.zero_le Q) (k 0))
      (measurable_gShiftD t hm hDm k) zero_le_one (C.sq_gShiftD_le t hD0 hD k) (by positivity)
    rwa [one_mul] at this
  have hBq : ∀ q ∈ Ico 1 (Q + 1), (∫⁻ x, (⨆ k, ENNReal.ofReal |empProc P (C.gB t q k) x|) ^ p
      ∂(Measure.pi fun _ : Fin n ↦ P)) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (1 + p) * (δ / 2 ^ q * √(E q) + t (q - 1) / Real.sqrt n * E q)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.1 hq).1
    have hqQ : q ≤ Q := by have := (Finset.mem_Ico.1 hq).2; omega
    have := hnek q
    rw [hE q]
    refine lintegral_iSup_empProc_rpow_le_of_bounded P (C.gB t q) (measurable_gB t hm q)
      (by positivity) (ht (q - 1)) (fun k x ↦ abs_gB_le t hq1 (ht (q - 1)).le k x)
      (fun k ↦ ?_) hn hp
    have := integral_sq_le_of_sq_le (hm q (k (Fin.last q))).1 (hm q (k (Fin.last q))).2
      (hs q hqQ (k (Fin.last q))) (measurable_gB t hm q k) zero_le_one (C.sq_gB_le t q k)
      (by positivity)
    rwa [one_mul] at this
  have hLq : ∀ q ∈ Ico 1 (Q + 1), (∫⁻ x, (⨆ k, ENNReal.ofReal
      |empProc P (C.gShiftLink t r q k) x|) ^ p ∂(Measure.pi fun _ : Fin n ↦ P)) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (1 + p) *
        (2 * (δ / 2 ^ (q - 1)) * √(E q) + 2 * t (q - 1) / Real.sqrt n * E q)) := by
    intro q hq
    have hqQ : q - 1 ≤ Q := by have := (Finset.mem_Ico.1 hq).2; omega
    have := hnek q
    have htq := ht (q - 1)
    rw [hE q]
    refine lintegral_iSup_empProc_rpow_le_of_bounded P (C.gShiftLink t r q)
      (measurable_gShiftLink t hm hFm (fun i ↦ (hr i).1) q) (by positivity) (by positivity)
      (fun k x ↦ C.abs_gShiftLink_le t hD hfD htq.le k x) (fun k ↦ ?_) hn hp
    have := integral_sq_le_of_sq_le
      (hm (q - 1) (Tup.restrict (Nat.sub_le q 1) k (Fin.last (q - 1)))).1
      (hm (q - 1) (Tup.restrict (Nat.sub_le q 1) k (Fin.last (q - 1)))).2
      (hs (q - 1) hqQ (Tup.restrict (Nat.sub_le q 1) k (Fin.last (q - 1))))
      (measurable_gShiftLink t hm hFm (fun i ↦ (hr i).1) q k) (by norm_num : (0 : ℝ) ≤ 4)
      (C.sq_gShiftLink_le t hD hfD q k) (by positivity)
    calc _ ≤ 4 * (δ / 2 ^ (q - 1)) ^ 2 := this
      _ = (2 * (δ / 2 ^ (q - 1))) ^ 2 := by ring
  have hA : (∫⁻ x, (⨆ k, ENNReal.ofReal |empProc P (C.gShiftA t Q k) x|) ^ p
      ∂(Measure.pi fun _ : Fin n ↦ P)) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (1 + p) * (δ / 2 ^ Q * √(E Q) + t Q / Real.sqrt n * E Q)) := by
    have := hnek Q
    rw [hE Q]
    refine lintegral_iSup_empProc_rpow_le_of_bounded P (C.gShiftA t Q)
      (measurable_gShiftA t hm Q) (by positivity) (ht Q)
      (fun k x ↦ C.abs_gShiftA_le t (ht Q).le k x) (fun k ↦ ?_) hn hp
    have := integral_sq_le_of_sq_le (hm Q (k (Fin.last Q))).1 (hm Q (k (Fin.last Q))).2
      (hs Q le_rfl (k (Fin.last Q))) (measurable_gShiftA t hm Q k) zero_le_one
      (C.sq_gShiftA_le t Q k) (by positivity)
    rwa [one_mul] at this
  have n1 : 0 ≤ ∑ q ∈ range (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q) :=
    sum_nonneg fun q _ ↦ by have := ht q; positivity
  have n2 : 0 ≤ 2 * (1 + p) * (δ / 2 ^ 0 * √(E 0) + t 0 / Real.sqrt n * E 0) := by
    have := ht 0; have := hE0 0; positivity
  have hB0 : ∀ q ∈ Ico 1 (Q + 1),
      0 ≤ 2 * (1 + p) * (δ / 2 ^ q * √(E q) + t (q - 1) / Real.sqrt n * E q) := fun q _ ↦ by
    have := ht (q - 1); have := hE0 q; positivity
  have hL0 : ∀ q ∈ Ico 1 (Q + 1), 0 ≤ 2 * (1 + p) *
      (2 * (δ / 2 ^ (q - 1)) * √(E q) + 2 * t (q - 1) / Real.sqrt n * E q) := fun q _ ↦ by
    have := ht (q - 1); have := hE0 q; positivity
  have n5 : 0 ≤ 2 * (1 + p) * (δ / 2 ^ Q * √(E Q) + t Q / Real.sqrt n * E Q) := by
    have := ht Q; have := hE0 Q; positivity
  have n3 := sum_nonneg hB0
  have n4 := sum_nonneg hL0
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg n1 n2) n3) n4) n5,
    ENNReal.ofReal_add (add_nonneg (add_nonneg n1 n2) n3) n4,
    ENNReal.ofReal_add (add_nonneg n1 n2) n3, ENNReal.ofReal_add n1 n2,
    ENNReal.ofReal_sum_of_nonneg hB0, ENNReal.ofReal_sum_of_nonneg hL0]
  have hc := lintegral_const_rpow_rpow (Measure.pi fun _ : Fin n ↦ P)
    (ENNReal.ofReal (∑ q ∈ range (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q))) hp0
  refine (lintegral_add_rpow_le (((measurable_const.add mD).add mSB).add mSL) mA hp).trans
    (add_le_add ?_ hA)
  refine (lintegral_add_rpow_le ((measurable_const.add mD).add mSB) mSL hp).trans
    (add_le_add ?_ ?_)
  · refine (lintegral_add_rpow_le (measurable_const.add mD) mSB hp).trans (add_le_add ?_ ?_)
    · exact (lintegral_add_rpow_le measurable_const mD hp).trans (add_le_add (le_of_eq hc) hD')
    · exact (lintegral_finsetSum_rpow_le _ _ (fun q ↦ (mB q).aemeasurable) hp).trans
        (sum_le_sum hBq)
  · exact (lintegral_finsetSum_rpow_le _ _ (fun q ↦ (mL q).aemeasurable) hp).trans
      (sum_le_sum hLq)

include hFm hm hs hr hDm hD0 hD hfD in
/-- The chain at depth `Q` with truncation levels `t_q = √n ε_q / √E_{min(q+1,Q)}`: a measurable
majorant of the shifted supremum (independent of `p`) and its `L_p(Pⁿ)` norm for every
`p ≥ 1`. -/
theorem exists_shiftMajorant (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hne : F.Nonempty) {E : ℕ → ℝ} (hE : ∀ q, E q = entropyLog (Fintype.card (Tup C.N q)))
    (ht : ∀ q, t q = Real.sqrt n * (δ / 2 ^ q / √(E (min (q + 1) Q)))) :
    ∃ Φ : (Fin n → 𝒳) → ℝ≥0∞, Measurable Φ ∧
      (∀ x, ⨆ g ∈ F, ENNReal.ofReal (empProc P g x - C.shiftCenter t P n Q g) ≤ Φ x) ∧
      ∀ p : ℝ, 1 ≤ p → (∫⁻ x, Φ x ^ p ∂(Measure.pi fun _ : Fin n ↦ P)) ^ (1 / p) ≤
        ENNReal.ofReal ((19 * (2 * (1 + p)) + 6) *
          ∑ q ∈ range (Q + 1), δ / 2 ^ q * √(E q)) +
          lpNormMaxEmpProc P n p r + lpNormMaxEmpProc P n p D := by
  obtain ⟨f₀, hf₀⟩ := hne
  have hE1 : ∀ q, 1 ≤ E q := fun q ↦ by rw [hE]; exact one_le_entropyLog _
  have htpos : ∀ q, 0 < t q := fun q ↦ by
    rw [ht q]
    have : 0 < E (min (q + 1) Q) := zero_lt_one.trans_le (hE1 _)
    positivity
  have hE0 : E 0 ≤ E (min 1 Q) := by
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · exact le_rfl
    · rw [show min 1 Q = 1 by omega, hE 0, hE 1, card_tup_eq_prod_range,
        card_tup_eq_prod_range, prod_range_one, prod_range_succ, prod_range_one]
      have h0 : 0 < C.N 0 := (C.cell 0 ⟨f₀, hf₀⟩).pos
      have h1 : 0 < C.N 1 := (C.cell 1 ⟨f₀, hf₀⟩).pos
      unfold entropyLog
      have := Real.log_le_log (Nat.cast_pos.2 h0)
        (Nat.cast_le.2 (Nat.le_mul_of_pos_right (C.N 0) h1))
      linarith
  have mD := measurable_iSup_abs_empProc (P := P) (C.gShiftD t D)
    (measurable_gShiftD t hm hDm) n
  have mB : ∀ q, Measurable fun x : Fin n → 𝒳 ↦
      ⨆ k, ENNReal.ofReal |empProc P (C.gB t q k) x| := fun q ↦
    measurable_iSup_abs_empProc (P := P) (C.gB t q) (measurable_gB t hm q) n
  have mL : ∀ q, Measurable fun x : Fin n → 𝒳 ↦
      ⨆ k, ENNReal.ofReal |empProc P (C.gShiftLink t r q k) x| := fun q ↦
    measurable_iSup_abs_empProc (P := P) (C.gShiftLink t r q)
      (measurable_gShiftLink t hm hFm (fun i ↦ (hr i).1) q) n
  have mA := measurable_iSup_abs_empProc (P := P) (C.gShiftA t Q) (measurable_gShiftA t hm Q) n
  have mSB := Finset.measurable_sum (Ico 1 (Q + 1)) fun q _ ↦ mB q
  have mSL := Finset.measurable_sum (Ico 1 (Q + 1)) fun q _ ↦ mL q
  have mr := measurable_iSup_abs_empProc (P := P) r (fun i ↦ (hr i).1) n
  have mDD := measurable_iSup_abs_empProc (P := P) D hDm n
  refine ⟨fun x ↦
      ENNReal.ofReal (∑ q ∈ range (Q + 1), 2 * Real.sqrt n * ((δ / 2 ^ q) ^ 2 / t q))
      + (⨆ k, ENNReal.ofReal |empProc P (C.gShiftD t D k) x|)
      + ∑ q ∈ Ico 1 (Q + 1), (⨆ k, ENNReal.ofReal |empProc P (C.gB t q k) x|)
      + ∑ q ∈ Ico 1 (Q + 1), (⨆ k, ENNReal.ofReal |empProc P (C.gShiftLink t r q k) x|)
      + (⨆ k, ENNReal.ofReal |empProc P (C.gShiftA t Q k) x|)
      + (⨆ i, ENNReal.ofReal |empProc P (r i) x|)
      + (⨆ i, ENNReal.ofReal |empProc P (D i) x|), ?_,
    fun x ↦ iSup_sub_shiftCenter_le t hFm hm hs hr hDm hD0 hD hfD htpos x, fun p hp ↦ ?_⟩
  · exact (((((measurable_const.add mD).add mSB).add mSL).add mA).add mr).add mDD
  have hM := lintegral_rpow_shiftMajorant_le t hFm hm hs hr hDm hD0 hD hfD htpos hδ hn hp
    ⟨f₀, hf₀⟩ hE
  have hB := shiftBudget_le hδ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
    (by positivity : (0 : ℝ) ≤ 2 * (1 + p)) Q hE1 hE0 ht
  refine (lintegral_add_rpow_le
    ((((((measurable_const.add mD).add mSB).add mSL).add mA).add mr)) mDD hp).trans
    (add_le_add ?_ le_rfl)
  refine (lintegral_add_rpow_le
    (((((measurable_const.add mD).add mSB).add mSL).add mA)) mr hp).trans
    (add_le_add ?_ le_rfl)
  exact hM.trans (ENNReal.ofReal_le_ofReal hB)

end Core

end BracketChain

/-! ### Lemma 2.14.19 -/

/-- An outer `L_p` norm is at most the `L_p` norm of a measurable majorant. -/
theorem outerLIntegral_rpow_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S Φ : Ω → ℝ≥0∞} (hΦ : Measurable Φ) (hSΦ : ∀ ω, S ω ≤ Φ ω) {p : ℝ} (hp : 0 < p) :
    outerLIntegral μ (fun ω ↦ S ω ^ p) ^ (1 / p) ≤ (∫⁻ ω, Φ ω ^ p ∂μ) ^ (1 / p) :=
  ENNReal.rpow_le_rpow (outerLIntegral_le_lintegral (hΦ.pow_const p)
    fun ω ↦ ENNReal.rpow_le_rpow (hSΦ ω) hp.le) (by positivity)

/-- Level counts of the chain: `m` at level `0`, then `c q`. -/
private def chainCount (m : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => m
  | q + 1 => c (q + 1)

/-- Brackets of the chain: `b₀` at level `0`, then `b q`. -/
private def chainBracket {α : Type*} {m : ℕ} {c : ℕ → ℕ} (b₀ : Fin m → α)
    (b : (q : ℕ) → Fin (c q) → α) : (q : ℕ) → Fin (chainCount m c q) → α
  | 0, i => b₀ i
  | q + 1, i => b (q + 1) i

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
  {adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop} {size : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ≥0∞}

/-- Lemma 2.14.19 at a fixed depth `Q` with `γ ≤ δ / 2^{Q+1}`: level `0` is the given cover `b`
with representatives `r` and envelopes `D`, levels `q ≥ 1` are minimal covers at radius
`δ / 2^{min q Q}`. The centering `e` and the majorant `Φ` do not depend on `p`. -/
theorem exists_shiftMajorant_of_cover (hdom : DominatesL2 P adm size) {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) (hne : F.Nonempty) {γ δ : ℝ} (hδ : 0 < δ) {Q : ℕ}
    (hγQ : γ ≤ δ / 2 ^ (Q + 1)) (hJ : bracketingIntegralFrom adm size γ δ F ≠ ⊤) {m : ℕ}
    {b : Fin m → (𝒳 → ℝ) × (𝒳 → ℝ)} (hb : IsBracketCover adm size (ENNReal.ofReal δ) F b)
    (hmin : (m : ℕ∞) ≤ bracketingNumber adm size (ENNReal.ofReal δ) F)
    {r D : Fin m → 𝒳 → ℝ} (hr : ∀ i, Measurable (r i) ∧ Integrable (r i) P)
    (hD : ∀ i, Measurable (D i) ∧ 0 ≤ D i ∧ D i ≤ (b i).2 - (b i).1)
    (hrD : ∀ i, ∀ f ∈ F, (b i).1 ≤ f → f ≤ (b i).2 → ∀ x, |f x - r i x| ≤ D i x)
    {n : ℕ} (hn : 0 < n) :
    ∃ e : (𝒳 → ℝ) → ℝ, ∃ Φ : (Fin n → 𝒳) → ℝ≥0∞, Measurable Φ ∧
      (∀ f ∈ F, |e f| ≤ 2 * Real.sqrt n * (δ / 2 ^ Q)) ∧
      (∀ x, ⨆ f ∈ F, ENNReal.ofReal (empProc P f x - e f) ≤ Φ x) ∧
      ∀ p : ℝ, 1 ≤ p → (∫⁻ x, Φ x ^ p ∂(Measure.pi fun _ : Fin n ↦ P)) ^ (1 / p) ≤
        ENNReal.ofReal (164 * (1 + p)) * bracketingIntegralFrom adm size γ δ F +
          lpNormMaxEmpProc P n p r + lpNormMaxEmpProc P n p D := by
  obtain ⟨f₀, hf₀⟩ := hne
  have h2Q : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k ↦ by positivity
  have hγδ : γ < δ :=
    hγQ.trans_lt (div_lt_self hδ (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero Q)))
  have hlt : ∀ q, γ < δ / 2 ^ (min q Q) := fun q ↦ hγQ.trans_lt
    (div_lt_div_of_pos_left hδ (h2Q _) (pow_lt_pow_right₀ one_lt_two (by omega)))
  have hNq : ∀ q, bracketingNumber adm size (ENNReal.ofReal (δ / 2 ^ (min q Q))) F ≠ ⊤ :=
    fun q ↦ bracketingNumber_ne_top_of_bracketingIntegralFrom_ne_top hγδ hJ (hlt q)
  choose bq hbq using fun q ↦ exists_cover_of_bracketingNumber_ne_top (hNq q)
  let c : ℕ → ℕ := fun q ↦
    (bracketingNumber adm size (ENNReal.ofReal (δ / 2 ^ (min q Q))) F).toNat
  let C : BracketChain F :=
    { N := chainCount m c
      l := fun q i ↦ (chainBracket (c := c) b bq q i).1
      u := fun q i ↦ (chainBracket (c := c) b bq q i).2
      cover := fun q f hf ↦ by
        rcases q with _ | q
        · exact hb.2 f hf
        · exact (hbq (q + 1)).2 f hf }
  have hadm : ∀ q (i : Fin (C.N q)), adm (C.l q i) (C.u q i) ∧ C.l q i ≤ C.u q i ∧
      size (C.l q i) (C.u q i) < ENNReal.ofReal (δ / 2 ^ (min q Q)) := by
    intro q i
    rcases q with _ | q
    · rw [Nat.zero_min, pow_zero, div_one]
      exact hb.1 i
    · exact (hbq (q + 1)).1 i
  have hm : ∀ q i, Measurable (C.l q i) ∧ Measurable (C.u q i) := fun q i ↦
    ⟨(hdom _ _ (hadm q i).1).1, (hdom _ _ (hadm q i).1).2.1⟩
  have hs : ∀ q ≤ Q, ∀ i, ∫⁻ x, ENNReal.ofReal ((C.u q i x - C.l q i x) ^ 2) ∂P ≤
      ENNReal.ofReal ((δ / 2 ^ q) ^ 2) := by
    intro q hq i
    have h2 := (hadm q i).2.2
    rw [min_eq_left hq] at h2
    rw [ENNReal.ofReal_pow (div_pos hδ (h2Q q)).le]
    exact (hdom _ _ (hadm q i).1).2.2.trans (pow_le_pow_left₀ zero_le h2.le 2)
  have hDm : ∀ i : Fin (C.N 0), Measurable (D i) := fun i ↦ (hD i).1
  have hD0 : ∀ (i : Fin (C.N 0)) x, 0 ≤ D i x := fun i x ↦ (hD i).2.1 x
  have hDu : ∀ (i : Fin (C.N 0)) x, D i x ≤ C.u 0 i x - C.l 0 i x := fun i x ↦ (hD i).2.2 x
  have hfD : ∀ (f : F) x, |(f : 𝒳 → ℝ) x - r (C.cell 0 f) x| ≤ D (C.cell 0 f) x :=
    fun f x ↦ hrD (C.cell 0 f) f f.2 (C.l_cell_le 0 f) (C.le_u_cell 0 f) x
  let t : ℕ → ℝ := fun q ↦
    Real.sqrt n * (δ / 2 ^ q / √(entropyLog (Fintype.card (Tup C.N (min (q + 1) Q)))))
  obtain ⟨Φ, hΦm, hΦ, hΦp⟩ := BracketChain.exists_shiftMajorant (C := C) t hFm hm hs hr hDm
    hD0 hDu hfD hδ hn ⟨f₀, hf₀⟩ (E := fun q ↦ entropyLog (Fintype.card (Tup C.N q)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨C.shiftCenter t P n Q, Φ, hΦm,
    fun f _ ↦ BracketChain.abs_shiftCenter_le t hm hs hδ n f, hΦ,
    fun p hp ↦ (hΦp p hp).trans ?_⟩
  -- `Σ_{q ≤ Q} ε_q √E_q ≤ 4 J̃_γ(δ)`
  have hcount : ∀ q ≤ Q, ((C.N q : ℕ) : ℕ∞) ≤
      bracketingNumber adm size (ENNReal.ofReal (δ / 2 ^ q)) F := by
    intro q hq
    rcases q with _ | q
    · rw [pow_zero, div_one]
      exact hmin
    · have h : ((C.N (q + 1) : ℕ) : ℕ∞) =
          bracketingNumber adm size (ENNReal.ofReal (δ / 2 ^ (min (q + 1) Q))) F :=
        ENat.natCast_toNat (hNq (q + 1))
      rw [h, min_eq_left hq]
  have hU : ∑ q ∈ range (Q + 1), δ / 2 ^ q * √(entropyLog (Fintype.card (Tup C.N q))) ≤
      4 * (bracketingIntegralFrom adm size γ δ F).toReal := by
    calc _ ≤ ∑ q ∈ range (Q + 1), δ / 2 ^ q * ∑ p ∈ range (q + 1), √(entropyLog (C.N p)) := by
          refine sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (div_pos hδ (h2Q q)).le
          rw [card_tup_eq_prod_range]
          exact sqrt_entropyLog_prod_le C.N q
      _ ≤ 2 * ∑ p ∈ range (Q + 1), δ / 2 ^ p * √(entropyLog (C.N p)) :=
          sum_dyadic_partialSum_self_le hδ.le (fun p ↦ Real.sqrt_nonneg _) Q
      _ ≤ 2 * (2 * (bracketingIntegralFrom adm size γ δ F).toReal) :=
          mul_le_mul_of_nonneg_left (sum_dyadic_entropy_le_from hδ hJ hγQ C.N hcount)
            zero_le_two
      _ = 4 * (bracketingIntegralFrom adm size γ δ F).toReal := by ring
  have hJ0 : 0 ≤ (bracketingIntegralFrom adm size γ δ F).toReal := ENNReal.toReal_nonneg
  have hle : (19 * (2 * (1 + p)) + 6) *
      ∑ q ∈ range (Q + 1), δ / 2 ^ q * √(entropyLog (Fintype.card (Tup C.N q))) ≤
      164 * (1 + p) * (bracketingIntegralFrom adm size γ δ F).toReal := by
    nlinarith [mul_le_mul_of_nonneg_left hU (by linarith : (0 : ℝ) ≤ 19 * (2 * (1 + p)) + 6),
      mul_nonneg (by linarith : (0 : ℝ) ≤ p - 1) hJ0]
  rw [← ENNReal.ofReal_toReal hJ, ← ENNReal.ofReal_mul (by positivity)]
  exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hle) le_rfl) le_rfl

/-- **van der Vaart and Wellner (2023), Lemma 2.14.19** (p. 339; proof pp. 339–340), in `L_p`
for every `p ≥ 1`: for a cover `b` of `F` by `m ≤ N_[](δ, F)` brackets of size `< δ`, with
representatives `r_i` and envelopes `|f − r_i| ≤ D_i ≤ u_i − l_i` on the cells, there are
`e : F → ℝ` with `|e(f)| ≤ 8 γ √n`, not depending on `p`, such that for every `p ≥ 1`
`‖sup_{f ∈ F} (𝔾ₙ f − e(f))⁺‖*_{Pⁿ,p} ≤ 164 (1 + p) J̃_γ(δ) + ‖max_i |𝔾ₙ r_i|‖_p +
‖max_i |𝔾ₙ D_i|‖_p`. -/
theorem outerLIntegral_shiftedEmpProcSup_rpow_le (hdom : DominatesL2 P adm size)
    {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f) {γ δ : ℝ} (hγ : 0 ≤ γ)
    (hγδ : 2 * γ < δ) {m : ℕ} {b : Fin m → (𝒳 → ℝ) × (𝒳 → ℝ)}
    (hb : IsBracketCover adm size (ENNReal.ofReal δ) F b)
    (hmin : (m : ℕ∞) ≤ bracketingNumber adm size (ENNReal.ofReal δ) F)
    {r D : Fin m → 𝒳 → ℝ} (hr : ∀ i, Measurable (r i) ∧ Integrable (r i) P)
    (hD : ∀ i, Measurable (D i) ∧ 0 ≤ D i ∧ D i ≤ (b i).2 - (b i).1)
    (hrD : ∀ i, ∀ f ∈ F, (b i).1 ≤ f → f ≤ (b i).2 → ∀ x, |f x - r i x| ≤ D i x)
    {n : ℕ} (hn : 0 < n) :
    ∃ e : (𝒳 → ℝ) → ℝ, (∀ f ∈ F, |e f| ≤ 8 * γ * Real.sqrt n) ∧
      ∀ p : ℝ, 1 ≤ p → outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
          (fun x ↦ (⨆ f ∈ F, ENNReal.ofReal (empProc P f x - e f)) ^ p) ^ (1 / p) ≤
        ENNReal.ofReal (164 * (1 + p)) * bracketingIntegralFrom adm size γ δ F +
          lpNormMaxEmpProc P n p r + lpNormMaxEmpProc P n p D := by
  have hδ : 0 < δ := by linarith
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  rcases F.eq_empty_or_nonempty with hFe | hne
  · refine ⟨0, fun f hf ↦ by simp [hFe] at hf, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    refine (outerLIntegral_rpow_rpow_le (Φ := fun _ ↦ 0) measurable_const (fun x ↦ ?_)
      hp0).trans ?_
    · simp [hFe]
    · exact (le_of_eq (lintegral_const_rpow_rpow _ 0 hp0)).trans zero_le
  by_cases hJ : bracketingIntegralFrom adm size γ δ F = ⊤
  · refine ⟨0, fun f _ ↦ by rw [Pi.zero_apply, abs_zero]; positivity, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    rw [hJ, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add, top_add]
    exact le_top
  rcases hγ.eq_or_lt with hγ0 | hγ0
  · -- `γ = 0`: let the depth `Q` go to infinity
    subst hγ0
    refine ⟨0, fun f _ ↦ by simp, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hA : 0 < 2 * Real.sqrt n * δ := by
      have : (0 : ℝ) < n := Nat.cast_pos.2 hn
      positivity
    obtain ⟨Q, hQ⟩ := exists_pow_lt_of_lt_one (div_pos (NNReal.coe_pos.2 hε) hA)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hQε : 2 * Real.sqrt n * (δ / 2 ^ Q) < ε := by
      have e1 : 2 * Real.sqrt n * (δ / 2 ^ Q) = 2 * Real.sqrt n * δ * (1 / 2) ^ Q := by
        rw [one_div_pow, mul_one_div, ← mul_div_assoc]
      rw [e1]
      calc _ < 2 * Real.sqrt n * δ * (ε / (2 * Real.sqrt n * δ)) :=
            mul_lt_mul_of_pos_left hQ hA
        _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hA.ne']
    obtain ⟨e, Φ, hΦm, he, hΦ, hΦp⟩ := exists_shiftMajorant_of_cover P hdom hFm hne hδ
      (Q := Q) (by positivity) hJ hb hmin hr hD hrD hn
    have hc : ENNReal.ofReal (2 * Real.sqrt n * (δ / 2 ^ Q)) ≤ ε :=
      (ENNReal.ofReal_le_ofReal hQε.le).trans_eq ENNReal.ofReal_coe_nnreal
    refine (outerLIntegral_rpow_rpow_le
      (hΦm.add (measurable_const (a := ENNReal.ofReal (2 * Real.sqrt n * (δ / 2 ^ Q)))))
      (fun x ↦ ?_) hp0).trans ?_
    · refine iSup₂_le fun f hf ↦ ?_
      have h1 : ENNReal.ofReal (empProc P f x - e f) ≤ Φ x :=
        (le_iSup₂ (f := fun f (_ : f ∈ F) ↦ ENNReal.ofReal (empProc P f x - e f)) f hf).trans
          (hΦ x)
      have h2 := (le_abs_self (e f)).trans (he f hf)
      calc ENNReal.ofReal (empProc P f x - 0)
          ≤ ENNReal.ofReal ((empProc P f x - e f) + 2 * Real.sqrt n * (δ / 2 ^ Q)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal (empProc P f x - e f) +
              ENNReal.ofReal (2 * Real.sqrt n * (δ / 2 ^ Q)) := ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add h1 le_rfl
    · refine (lintegral_add_rpow_le hΦm measurable_const hp).trans ?_
      rw [lintegral_const_rpow_rpow _ _ hp0]
      exact add_le_add (hΦp p hp) hc
  · -- `γ > 0`: the depth `Q` with `δ / 2^{Q+2} < γ ≤ δ / 2^{Q+1}`
    have h2 : (2 : ℝ) < δ / γ := by rw [lt_div_iff₀ hγ0]; linarith
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ δ / γ)
      (by norm_num : (1 : ℝ) < 2)
    obtain ⟨Q, rfl⟩ : ∃ Q, k = Q + 1 := by
      refine ⟨k - 1, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [zero_add, pow_one] at hk2
        exfalso
        linarith
      · omega
    rw [le_div_iff₀ hγ0] at hk1
    rw [div_lt_iff₀ hγ0] at hk2
    have hγQ : γ ≤ δ / 2 ^ (Q + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hQ4 : δ / 2 ^ Q ≤ 4 * γ := by
      rw [div_le_iff₀ (by positivity)]
      have e : (2 : ℝ) ^ (Q + 1 + 1) = 4 * 2 ^ Q := by ring
      rw [e] at hk2
      linarith
    obtain ⟨e, Φ, hΦm, he, hΦ, hΦp⟩ :=
      exists_shiftMajorant_of_cover P hdom hFm hne hδ hγQ hJ hb hmin hr hD hrD hn
    refine ⟨e, fun f hf ↦ (he f hf).trans ?_, fun p hp ↦
      (outerLIntegral_rpow_rpow_le hΦm hΦ (by linarith)).trans (hΦp p hp)⟩
    have := mul_le_mul_of_nonneg_left hQ4 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt n)
    linarith

/-- Lemma 2.14.19 with `p = 1`: `E* sup_{f ∈ F} (𝔾ₙ f − e(f))⁺ ≤ 328 J̃_γ(δ) +
E max_i |𝔾ₙ r_i| + E max_i |𝔾ₙ D_i|`. -/
theorem outerLIntegral_shiftedEmpProcSup_le (hdom : DominatesL2 P adm size)
    {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f) {γ δ : ℝ} (hγ : 0 ≤ γ)
    (hγδ : 2 * γ < δ) {m : ℕ} {b : Fin m → (𝒳 → ℝ) × (𝒳 → ℝ)}
    (hb : IsBracketCover adm size (ENNReal.ofReal δ) F b)
    (hmin : (m : ℕ∞) ≤ bracketingNumber adm size (ENNReal.ofReal δ) F)
    {r D : Fin m → 𝒳 → ℝ} (hr : ∀ i, Measurable (r i) ∧ Integrable (r i) P)
    (hD : ∀ i, Measurable (D i) ∧ 0 ≤ D i ∧ D i ≤ (b i).2 - (b i).1)
    (hrD : ∀ i, ∀ f ∈ F, (b i).1 ≤ f → f ≤ (b i).2 → ∀ x, |f x - r i x| ≤ D i x)
    {n : ℕ} (hn : 0 < n) :
    ∃ e : (𝒳 → ℝ) → ℝ, (∀ f ∈ F, |e f| ≤ 8 * γ * Real.sqrt n) ∧
      outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
          (fun x ↦ ⨆ f ∈ F, ENNReal.ofReal (empProc P f x - e f)) ≤
        ENNReal.ofReal 328 * bracketingIntegralFrom adm size γ δ F +
          (∫⁻ x, (⨆ i, ENNReal.ofReal |empProc P (r i) x|) ∂(Measure.pi fun _ : Fin n ↦ P)) +
          (∫⁻ x, (⨆ i, ENNReal.ofReal |empProc P (D i) x|) ∂(Measure.pi fun _ : Fin n ↦ P)) := by
  obtain ⟨e, he, h⟩ :=
    outerLIntegral_shiftedEmpProcSup_rpow_le P hdom hFm hγ hγδ hb hmin hr hD hrD hn
  refine ⟨e, he, ?_⟩
  have h := h 1 le_rfl
  simp only [lpNormMaxEmpProc, div_one, ENNReal.rpow_one] at h
  have h328 : (164 : ℝ) * (1 + 1) = 328 := by norm_num
  rwa [h328] at h

/-- Non-vacuity: a single function of finite Bernstein norm, with the one bracket `[f, f]`,
`r = f` and `D = 0`, meets every hypothesis of `outerLIntegral_shiftedEmpProcSup_rpow_le`. -/
theorem outerLIntegral_shiftedEmpProcSup_rpow_le_singleton {f : 𝒳 → ℝ} (hf : Measurable f)
    (hfB : bernsteinFun P f < ⊤) (hfi : Integrable f P) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : 0 < n) :
    ∃ e : (𝒳 → ℝ) → ℝ, (∀ g ∈ ({f} : Set (𝒳 → ℝ)), e g = 0) ∧
      ∀ p : ℝ, 1 ≤ p → outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
          (fun x ↦ (⨆ g ∈ ({f} : Set (𝒳 → ℝ)), ENNReal.ofReal (empProc P g x - e g)) ^ p) ^
            (1 / p) ≤
        ENNReal.ofReal (164 * (1 + p)) *
            bracketingIntegralFrom (BernsteinAdmissible P) (bernsteinBracketSize P) 0 δ {f} +
          lpNormMaxEmpProc P n p (fun _ : Fin 1 ↦ f) +
          lpNormMaxEmpProc P n p (fun _ : Fin 1 ↦ (0 : 𝒳 → ℝ)) := by
  have hsize : bernsteinBracketSize P f f < ENNReal.ofReal δ := by
    rw [bernsteinBracketSize, sub_self, bernsteinFun_lt_ofReal_iff P 0 hδ.le]
    have h0 : bernsteinFunSq P (0 : 𝒳 → ℝ) = 0 := by simp [bernsteinFunSq, bernsteinKernel]
    rw [h0]
    positivity
  obtain ⟨e, he, h⟩ := outerLIntegral_shiftedEmpProcSup_rpow_le P (dominatesL2_bernstein P)
    (F := {f}) (by simpa using hf) le_rfl (by linarith) (b := fun _ : Fin 1 ↦ (f, f))
    ⟨fun _ ↦ ⟨⟨hf, hf, hfB, hfB⟩, le_rfl, hsize⟩, fun g hg ↦ ⟨0, by
      rw [Set.mem_singleton_iff] at hg
      exact ⟨hg.ge, hg.le⟩⟩⟩
    (le_iInf₂ fun k ⟨_, hb⟩ ↦ by
      obtain ⟨i, -⟩ := hb.2 f (Set.mem_singleton f)
      exact_mod_cast i.pos)
    (r := fun _ ↦ f) (D := fun _ ↦ 0) (fun _ ↦ ⟨hf, hfi⟩)
    (fun _ ↦ ⟨measurable_const, le_rfl, by simp⟩)
    (fun _ g hg _ _ x ↦ by rw [Set.mem_singleton_iff] at hg; subst hg; simp) hn
  exact ⟨e, fun g hg ↦ by simpa using he g hg, h⟩

end Main

/-! ### The Bernstein-norm form -/

/-- The real arithmetic of the Bernstein form: if `(δ − γ) √L ≤ J` and `2γ < δ`, then
`328 J + 2 (2δ√L + 2L/s) ≤ 336 J (1 + J / (δ² s))`. -/
theorem shiftRoot_budget_le {J δ γ L s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hγδ : 2 * γ < δ)
    (hL : 1 ≤ L) (hJL : (δ - γ) * √L ≤ J) :
    328 * J + (2 * δ * √L + 2 * (1 / s) * L) + (2 * δ * √L + 2 * (1 / s) * L) ≤
      336 * (J * (1 + J / (δ ^ 2 * s))) := by
  have hL0 : 0 < L := by linarith
  have h1 : δ * √L ≤ 2 * J := by
    have h' : δ / 2 * √L ≤ (δ - γ) * √L :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg L)
    linarith
  have h2 : δ ^ 2 * L ≤ 4 * J ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ δ * √L) h1 2
    rw [mul_pow, Real.sq_sqrt hL0.le] at this
    linarith
  have h3 : 1 / s * L ≤ 4 * J ^ 2 / (δ ^ 2 * s) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hs (by positivity)]
    calc L * (δ ^ 2 * s) = δ ^ 2 * L * s := by ring
      _ ≤ 4 * J ^ 2 * s := mul_le_mul_of_nonneg_right h2 hs.le
  have h4 : 0 ≤ J ^ 2 / (δ ^ 2 * s) := by positivity
  have k1 : 2 * δ * √L ≤ 4 * J := by
    calc 2 * δ * √L = 2 * (δ * √L) := by ring
      _ ≤ 2 * (2 * J) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 * J := by ring
  have k2 : 2 * (1 / s) * L ≤ 8 * (J ^ 2 / (δ ^ 2 * s)) := by
    calc 2 * (1 / s) * L = 2 * (1 / s * L) := by ring
      _ ≤ 2 * (4 * J ^ 2 / (δ ^ 2 * s)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 8 * (J ^ 2 / (δ ^ 2 * s)) := by ring
  have e1 : J * (1 + J / (δ ^ 2 * s)) = J + J ^ 2 / (δ ^ 2 * s) := by ring
  rw [e1]
  linarith

/-- `ofReal a · J + I₁ + I₂ ≤ ofReal b · J (1 + J / ofReal y)` from its real form. -/
theorem ofReal_mul_add_add_le_of_toReal {J I₁ I₂ : ℝ≥0∞} (hJ : J ≠ ⊤) {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 < y) (h₁ : I₁ ≤ ENNReal.ofReal x)
    (h₂ : I₂ ≤ ENNReal.ofReal x)
    (h : a * J.toReal + x + x ≤ b * (J.toReal * (1 + J.toReal / y))) :
    ENNReal.ofReal a * J + I₁ + I₂ ≤ ENNReal.ofReal b * (J * (1 + J / ENNReal.ofReal y)) := by
  have hJ0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  have hax : 0 ≤ a * J.toReal := mul_nonneg ha hJ0
  calc ENNReal.ofReal a * J + I₁ + I₂
      ≤ ENNReal.ofReal (a * J.toReal) + ENNReal.ofReal x + ENNReal.ofReal x := by
        rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hJ]
        exact add_le_add (add_le_add le_rfl h₁) h₂
    _ = ENNReal.ofReal (a * J.toReal + x + x) := by
        rw [ENNReal.ofReal_add (add_nonneg hax hx) hx, ENNReal.ofReal_add hax hx]
    _ ≤ ENNReal.ofReal (b * (J.toReal * (1 + J.toReal / y))) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal b * (J * (1 + J / ENNReal.ofReal y)) := by
        rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hJ0,
          ENNReal.ofReal_add zero_le_one (div_nonneg hJ0 hy.le), ENNReal.ofReal_one,
          ENNReal.ofReal_div_of_pos hy, ENNReal.ofReal_toReal hJ]

/-- Representatives for a Bernstein cover: a member of `F` in each nonempty bracket, `0` in the
others. -/
theorem exists_bernstein_representatives {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {F : Set (𝒳 → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ f ∈ F, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal δ) {m : ℕ}
    (b : Fin m → (𝒳 → ℝ) × (𝒳 → ℝ)) :
    ∃ r : Fin m → 𝒳 → ℝ, ∀ i, (Measurable (r i) ∧
      bernsteinFunSq P (r i) ≤ ENNReal.ofReal (δ ^ 2)) ∧
      ∀ f ∈ F, (b i).1 ≤ f → f ≤ (b i).2 → ∀ x, |f x - r i x| ≤ (b i).2 x - (b i).1 x := by
  have hrex : ∀ i, ∃ g : 𝒳 → ℝ, (Measurable g ∧ bernsteinFunSq P g ≤ ENNReal.ofReal (δ ^ 2)) ∧
      ∀ f ∈ F, (b i).1 ≤ f → f ≤ (b i).2 → ∀ x, |f x - g x| ≤ (b i).2 x - (b i).1 x := by
    intro i
    by_cases h : ∃ f ∈ F, (b i).1 ≤ f ∧ f ≤ (b i).2
    · obtain ⟨g, hg, hlg, hgu⟩ := h
      refine ⟨g, ⟨(hF g hg).1, (bernsteinFun_le_ofReal_iff P g hδ).1 (hF g hg).2⟩,
        fun f _ hlf hfu x ↦ ?_⟩
      have := hlf x
      have := hfu x
      have := hlg x
      have := hgu x
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · refine ⟨0, ⟨measurable_zero, ?_⟩, fun f hf hlf hfu ↦ absurd ⟨f, hf, hlf, hfu⟩ h⟩
      simp [bernsteinFunSq, bernsteinKernel]
  choose r hr using hrex
  exact ⟨r, hr⟩

/-- **van der Vaart and Wellner (2023), Lemma 2.14.19** (p. 339) in the Bernstein "norm"
`‖·‖_{P,B}` (p. 338) for an i.i.d. sample, with `p = 1` and the root terms bounded as in
Theorem 2.14.18′ (p. 339): if `0 ≤ γ`, `2γ < δ` and `‖f‖_{P,B} ≤ δ` on `F`, there are
`e : F → ℝ` with `|e(f)| ≤ 8 γ √n` and
`E* sup_{f ∈ F} (𝔾ₙ f − e(f))⁺ ≤ 336 J̃_γ(δ) (1 + J̃_γ(δ) / (δ² √n))`. -/
theorem outerLIntegral_sample_shiftedEmpProcSup_le {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X Pr) (hlaw : ∀ i, Pr.map (X i) = P) {n : ℕ} (hn : 0 < n)
    {F : Set (𝒳 → ℝ)} {γ δ : ℝ} (hγ : 0 ≤ γ) (hγδ : 2 * γ < δ)
    (hF : ∀ f ∈ F, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal δ) :
    ∃ e : (𝒳 → ℝ) → ℝ, (∀ f ∈ F, |e f| ≤ 8 * γ * Real.sqrt n) ∧
      outerLIntegral Pr (fun ω ↦ ⨆ f ∈ F,
          ENNReal.ofReal (empProc P f (fun i : Fin n ↦ X i ω) - e f)) ≤
        ENNReal.ofReal 336 *
          (bracketingIntegralFrom (BernsteinAdmissible P) (bernsteinBracketSize P) γ δ F *
            (1 + bracketingIntegralFrom (BernsteinAdmissible P) (bernsteinBracketSize P) γ δ F /
              ENNReal.ofReal (δ ^ 2 * Real.sqrt n))) := by
  have hδ : 0 < δ := by linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rcases F.eq_empty_or_nonempty with hFe | ⟨f₀, hf₀⟩
  · refine ⟨0, fun f hf ↦ by simp [hFe] at hf, ?_⟩
    refine (outerLIntegral_le_lintegral (U := fun _ ↦ 0) measurable_const fun ω ↦ ?_).trans ?_
    · simp [hFe]
    · exact (le_of_eq lintegral_zero).trans zero_le
  by_cases hJ : bracketingIntegralFrom (BernsteinAdmissible P) (bernsteinBracketSize P) γ δ F = ⊤
  · refine ⟨0, fun f _ ↦ by rw [Pi.zero_apply, abs_zero]; positivity, ?_⟩
    have h1 : (1 : ℝ≥0∞) + ⊤ / ENNReal.ofReal (δ ^ 2 * Real.sqrt n) ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos zero_le).ne'
    rw [hJ, ENNReal.top_mul h1, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne']
    exact le_top
  have hγδ' : γ < δ := by linarith
  have hNδ := bracketingNumber_ne_top_of_bracketingIntegralFrom_ne_top hγδ' hJ hγδ'
  obtain ⟨m, b, hb, hmin⟩ : ∃ m : ℕ, ∃ b : Fin m → (𝒳 → ℝ) × (𝒳 → ℝ),
      IsBracketCover (BernsteinAdmissible P) (bernsteinBracketSize P) (ENNReal.ofReal δ) F b ∧
        (m : ℕ∞) ≤ bracketingNumber (BernsteinAdmissible P) (bernsteinBracketSize P)
          (ENNReal.ofReal δ) F := by
    obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top hNδ
    exact ⟨_, b, hb, (ENat.natCast_toNat hNδ).le⟩
  obtain ⟨r, hr⟩ := exists_bernstein_representatives hδ.le hF b
  have hbm : ∀ i, Measurable (b i).1 ∧ Measurable (b i).2 := fun i ↦
    ⟨(hb.1 i).1.1, (hb.1 i).1.2.1⟩
  have hDB : ∀ i, bernsteinFunSq P ((b i).2 - (b i).1) ≤ ENNReal.ofReal (δ ^ 2) := fun i ↦
    ((bernsteinFun_lt_ofReal_iff P ((b i).2 - (b i).1) hδ.le).1 (hb.1 i).2.2).le
  obtain ⟨e, he, hbound⟩ := outerLIntegral_shiftedEmpProcSup_le P (dominatesL2_bernstein P)
    (fun f hf ↦ (hF f hf).1) hγ hγδ hb hmin (r := r) (D := fun i ↦ (b i).2 - (b i).1)
    (fun i ↦ ⟨(hr i).1.1, integrable_of_bernsteinFunSq_lt_top P (hr i).1.1
      ((hr i).1.2.trans_lt ENNReal.ofReal_lt_top)⟩)
    (fun i ↦ ⟨(hbm i).2.sub (hbm i).1, fun x ↦ sub_nonneg.2 ((hb.1 i).2.1 x), le_rfl⟩)
    (fun i f hf hlf hfu x ↦ (hr i).2 f hf hlf hfu x) hn
  have : Nonempty (Fin m) := ⟨(hb.2 f₀ hf₀).choose⟩
  have hR1 := lintegral_iSup_empProc_le_of_bernstein (P := P) r (fun i ↦ (hr i).1.1) hδ
    (fun i ↦ (hr i).1.2) hn
  have hR2 := lintegral_iSup_empProc_le_of_bernstein (P := P) (fun i ↦ (b i).2 - (b i).1)
    (fun i ↦ (hbm i).2.sub (hbm i).1) hδ hDB hn
  rw [Fintype.card_fin] at hR1 hR2
  have hreal := shiftRoot_budget_le hδ hsn hγδ (one_le_entropyLog m)
    (sub_mul_sqrt_entropyLog_le_from hJ hmin)
  have hlog : 0 ≤ 1 + Real.log m := zero_le_one.trans (one_le_entropyLog m)
  have hX0 : 0 ≤ 2 * δ * √(1 + Real.log m) + 2 * (1 / Real.sqrt n) * (1 + Real.log m) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hlog)
  refine ⟨e, he, (outerLIntegral_sample_le hX hind hlaw n
    (fun x ↦ ⨆ f ∈ F, ENNReal.ofReal (empProc P f x - e f))).trans (hbound.trans ?_)⟩
  exact ofReal_mul_add_add_le_of_toReal hJ (by norm_num) (by norm_num) hX0 (by positivity)
    hR1 hR2 hreal

end EmpiricalProcess
