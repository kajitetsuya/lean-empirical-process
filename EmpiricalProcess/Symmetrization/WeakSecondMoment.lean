/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.HoffmannJorgensenApps
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Weak.EmpiricalLInf
import EmpiricalProcess.Bootstrap.InProbability

/-!
# Weak second moments: Lemma 2.3.9 and Lemma 2.3.11 without a square-integrable envelope

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.:

* Problems and Complements 2.3.2 (p. 183): `P(maxᵢ ξᵢ > x) ≥ ∑ pᵢ / (1 + ∑ pᵢ)` for independent
  variables, and `∑ pᵢ ≤ 2 P(maxᵢ ξᵢ > x)` when the latter is at most `1/2`
  (`sum_measure_lt_le_measure_lt_sup_mul`, `sum_measure_lt_le_two_mul`);
* Problem 2.3.3 (i) (p. 183) for identically distributed variables with a weak second moment
  `t² P(V > t) → 0` (`tendsto_lintegral_sup_div_sqrt_of_weak`), generalizing
  `tendsto_lintegral_sup_div_sqrt` of `EmpiricalProcess.Symmetrization.HoffmannJorgensenApps`;
* Lemma 2.3.9 (p. 177), **second assertion** (`‖Z₁‖` has a weak second moment), in the strong
  form `t² P(‖Z₁‖ > t) → 0` used in Lemma 2.3.11: `tendsto_sq_mul_measure_lt_supNorm` from the
  tail bound (2.3.10), and display (2.3.10) itself from weak convergence
  (`eventually_sq_mul_measure_lt_enorm_le_of_weakConv`); for the empirical process,
  `tendsto_sq_mul_measure_lt_supNorm_centredEval`;
* Lemma 2.3.11, (ii) ⇒ (iii) (p. 178), using (i) through Lemma 2.3.9 as in the book, for a
  countable subclass (`exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakConv`). The
  book assumes no envelope; the library's framework needs one. Here `G ∈ L₁(P)` suffices, where
  `exists_eventually_lintegral_empProcSup_pairDiff_le` needs `L₂`.

## Setting and conventions (the library's own)

* Processes are measurable maps `Z i : Ω → (T → ℝ)` with `T` countable and `‖·‖ = supNorm`
  (values in `[0, ∞]`), as in `EmpiricalProcess.Probability.HoffmannJorgensen`; `Z 0` is the
  reference copy for identical distribution and `S_n = Z 1 + ⋯ + Z n`. Thresholds are in
  `ℝ≥0`; "weak second moment" is `Tendsto (t ↦ t² P(V > t)) atTop (𝓝 0)`.
* The book's index set is arbitrary and `‖Z₁‖*_𝓕` is a measurable cover; here the empirical
  results use a countable subclass `𝓖 ⊆ 𝓕` (for a pointwise measurable class, Example 2.3.4,
  p. 174, the suprema agree).

## Deviations and gaps

* **Proposition A.2.3** (p. 605; moments of the norm of a Gaussian process) is not used here.
  Where the book uses it, the limit law `ν` of `𝔾ₙ` is assumed to satisfy `E_ν ‖z‖² < ∞`
  (`hν2`), a consequence of A.2.3 for the tight Gaussian limit. Gaussianity of the limit is not
  otherwise used. For a tight limit `hν2` is
  `lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf`
  (`EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`). The tail bound (2.3.10) is derived
  from `hν2` and the portmanteau theorem (Theorem 1.3.4, p. 17), with any margin in place of
  the book's factor `2`.
* Desymmetrization in the proof of Lemma 2.3.9: the book uses the intermediate step of
  Lemma 2.3.7 (p. 176) with the bound `1 − 4α²/x²`, which needs mean zero and
  `α² = sup_f var Z(f) < ∞` (from the tight limit). Here the median step
  `P(‖Z‖ > c + m) P(‖Z‖ ≤ m) ≤ P(‖Z − Y‖ > c)` is used instead
  (`measure_mul_measure_le_copyDiff`); it needs only `P(‖Z‖ ≤ m) > 0` for some finite `m`
  (implied by `hfin`, which the book leaves implicit and which holds under an integrable
  envelope); unlike Lemma 2.3.7 it does not transfer the first assertion. The route also differs
  from the book's: the book reduces the whole lemma to the symmetric `Zᵢ − Yᵢ` and
  desymmetrizes sums via Lemma 2.3.7 (needing `E Z = 0`, `α² < ∞`); here the hypothesis is pushed
  to the symmetrized sums by the triangle inequality and only the single term is
  desymmetrized, which is valid for the second assertion only. The book's constant `8ε` becomes
  the library's `8 P(‖S_n‖ > c)` with threshold `2c + m` (`nat_mul_measure_le_eight_mul`); the
  step from the grid `x√n` to all `t` ("this immediately implies the second assertion") is made
  explicit with the factor `2` (`eventually_sq_mul_le_of_grid`).
* The **first assertion** of Lemma 2.3.9 (`x² sup_n P*(‖n^{-1/2} ∑ Zᵢ‖ > x) → 0`) is in
  `EmpiricalProcess.Symmetrization.UniformTail` (by Hoffmann-Jørgensen's inequality instead of
  the "accelerated" blocks); the remark on moments of order `r < 2` after it is **not
  formalized**; Lemma 2.3.11 needs only the second assertion. In
  `EmpiricalProcess.Symmetrization.MomentConvergence`: for general i.i.d. sums, the uniform
  bound `sup_n E ‖n^{-1/2} ∑ Zᵢ‖ < ∞` from stochastic boundedness, and the uniform
  integrability of `‖n^{-1/2} ∑ Zᵢ‖^p` under `E ‖Z‖^p < ∞`, `p ≥ 2`; the convergence of
  moments of order `r ≤ p` is proved there for the empirical process only.
* Problem 2.3.3 (i) is formalized for identically distributed variables only (the book allows
  triangular arrays). Its proof uses the dyadic bound `v 1{v > c} ≤ ∑_j 2^{j+1} c 1{v > 2^j c}`
  instead of the integral in the hint, giving the constant `4` in
  `E V 1{V > c} ≤ 4 η / c`. Problem 2.3.3 (ii) and the final equivalence (for i.i.d. variables)
  are not formalized.
* Lemma 2.3.11 is proved for the countable subclass `𝓖` (the analogue of
  `exists_eventually_lintegral_empProcSup_pairDiff_le` in `EmpiricalProcess.Bootstrap.Donsker`),
  in the library's `ε`-`δ` form with the uncentred `L₂(P)` distance, which dominates `ρ_P`: so
  `haec` is implied by the book's (ii), but the conclusion over `pairDiff` (uncentred distance
  `< δ`) is weaker than the book's (iii) over `𝓕_δ` with `ρ_P`. The assertion on moments of
  order `r < 2` is not formalized; (iii) ⇒ (ii), the equivalence (ii) ⇔ (iii) and the uniform
  bound `sup_n E‖𝔾ₙ‖_𝓕 < ∞` are in `EmpiricalProcess.Symmetrization.DonskerMoments`, while
  (i) ⇒ (ii) is not formalized. Passing to `𝓕` itself
  (`closeDiffs`) and to the bootstrap theorems is not done: the library's reduction
  `empProcSup_pairDiff_eq` and the bootstrap theorems of `EmpiricalProcess.Bootstrap` use the
  envelope `G ∈ L₂(P)` themselves (dominated convergence in `L₂(P)`, `bootSupMean`), so dropping
  it there would require reproving those results.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-! ### Problem 2.3.2 -/

section MaxIndep

/-- The real inequality behind Problems and Complements 2.3.2 (p. 183): for `0 ≤ pᵢ ≤ 1`,
`∑ pᵢ ≤ (1 − ∏ (1 − pᵢ)) (1 + ∑ pᵢ)`, from `1 − p ≤ e^{−p}` and `1 + s ≤ e^s`. -/
theorem sum_le_one_sub_prod_mul {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) :
    ∑ i ∈ s, p i ≤ (1 - ∏ i ∈ s, (1 - p i)) * (1 + ∑ i ∈ s, p i) := by
  set S := ∑ i ∈ s, p i
  have hS : 0 ≤ S := Finset.sum_nonneg h0
  have hprod : ∏ i ∈ s, (1 - p i) ≤ Real.exp (-S) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i hi => by linarith [h1 i hi])
      fun i _ => Real.one_sub_le_exp_neg _
  have hexp : Real.exp (-S) * (1 + S) ≤ 1 := by
    have h := Real.add_one_le_exp S
    have h' : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-S)]
  nlinarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Problems and Complements 2.3.2** (van der Vaart and Wellner (2023), p. 183), first
assertion, multiplied out: for independent `[0, ∞]`-valued `ξ_i`, `i ∈ s`,
`∑ᵢ P(ξᵢ > x) ≤ P(maxᵢ ξᵢ > x) (1 + ∑ᵢ P(ξᵢ > x))`, i.e.
`P(maxᵢ ξᵢ > x) ≥ ∑ᵢ P(ξᵢ > x) / (1 + ∑ᵢ P(ξᵢ > x))`. The book's `|ξᵢ|` are the `ξᵢ` here.
Independence is assumed for the whole sequence (`iIndepFun` over `ℕ`) rather than for the
book's finite family; only the indices in `s` are used, so this is harmless. -/
theorem sum_measure_lt_le_measure_lt_sup_mul {V : ℕ → Ω → ℝ≥0∞} (hVm : ∀ i, Measurable (V i))
    (hV : iIndepFun V μ) (s : Finset ℕ) (x : ℝ≥0∞) :
    ∑ i ∈ s, μ {ω | x < V i ω} ≤
      μ {ω | x < s.sup fun i => V i ω} * (1 + ∑ i ∈ s, μ {ω | x < V i ω}) := by
  have hcompl : ∀ i, μ {ω | V i ω ≤ x} = 1 - μ {ω | x < V i ω} := fun i => by
    rw [← prob_compl_eq_one_sub (measurableSet_lt measurable_const (hVm i))]
    congr 1
    ext ω
    simp
  have hinter : μ {ω | (s.sup fun i => V i ω) ≤ x} = ∏ i ∈ s, μ {ω | V i ω ≤ x} := by
    have := hV.measure_inter_preimage_eq_mul s (sets := fun _ => Set.Iic x)
      (fun _ _ => measurableSet_Iic)
    convert this using 2 <;> first | rfl | (ext ω; simp [Finset.sup_le_iff])
  have hsup : μ {ω | x < s.sup fun i => V i ω} = 1 - μ {ω | (s.sup fun i => V i ω) ≤ x} := by
    rw [← prob_compl_eq_one_sub (measurableSet_le (measurable_finset_sup_ennreal s
      fun k _ => hVm k) measurable_const)]
    congr 1
    ext ω
    simp
  set p : ℕ → ℝ := fun i => (μ {ω | x < V i ω}).toReal
  have hp1 : ∀ i, p i ≤ 1 := fun i => ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hreal := sum_le_one_sub_prod_mul s (p := p) (fun i _ => ENNReal.toReal_nonneg)
    fun i _ => hp1 i
  have hfin : ∀ i, μ {ω | x < V i ω} ≠ ⊤ := fun i => measure_ne_top _ _
  have hsumfin : ∑ i ∈ s, μ {ω | x < V i ω} ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => hfin i
  refine (ENNReal.toReal_le_toReal hsumfin (ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hsumfin⟩))).1 ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hsumfin,
    ENNReal.toReal_sum fun i _ => hfin i, hsup,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, hinter, ENNReal.toReal_prod]
  simp_rw [hcompl, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simpa [p] using hreal

/-- **Problems and Complements 2.3.2** (p. 183), second assertion: if
`P(maxᵢ ξᵢ > x) ≤ 1/2`, then `∑ᵢ P(ξᵢ > x) ≤ 2 P(maxᵢ ξᵢ > x)`. -/
theorem sum_measure_lt_le_two_mul {V : ℕ → Ω → ℝ≥0∞} (hVm : ∀ i, Measurable (V i))
    (hV : iIndepFun V μ) (s : Finset ℕ) (x : ℝ≥0∞)
    (hhalf : 2 * μ {ω | x < s.sup fun i => V i ω} ≤ 1) :
    ∑ i ∈ s, μ {ω | x < V i ω} ≤ 2 * μ {ω | x < s.sup fun i => V i ω} := by
  set σ := ∑ i ∈ s, μ {ω | x < V i ω}
  set u := μ {ω | x < s.sup fun i => V i ω}
  have hσ : σ ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => measure_ne_top _ _
  have h := sum_measure_lt_le_measure_lt_sup_mul hVm hV s x
  refine ENNReal.le_of_add_le_add_right hσ ?_
  calc σ + σ = 2 * σ := (two_mul σ).symm
    _ ≤ 2 * (u * (1 + σ)) := by gcongr
    _ = 2 * u + (2 * u) * σ := by ring
    _ ≤ 2 * u + 1 * σ := by gcongr
    _ = 2 * u + σ := by rw [one_mul]

end MaxIndep

/-! ### Problem 2.3.3 under a weak second moment -/

section WeakMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The dyadic bound `v 1{v > c} ≤ ∑_j 2^{j+1} c 1{v > 2^j c}` (the library's device in place of
the integral `∫_{ε√n}^∞ x⁻² dx` of the hint to Problem 2.3.3, p. 183). -/
theorem indicator_le_tsum_dyadic {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (v : ℝ≥0∞) :
    {x | c < x}.indicator id v ≤
      ∑' j : ℕ, 2 ^ (j + 1) * c * {x | 2 ^ j * c < x}.indicator 1 v := by
  by_cases hv : c < v
  · rw [Set.indicator_of_mem (show v ∈ {x | c < x} from hv), id]
    rcases eq_or_ne v ⊤ with rfl | hvt
    · calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc0).symm
        _ ≤ _ := ENNReal.tsum_le_tsum fun j => by
            rw [Set.indicator_of_mem (show (⊤ : ℝ≥0∞) ∈ {x | 2 ^ j * c < x} from
              lt_top_iff_ne_top.2 (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
                hct)), Pi.one_apply, mul_one]
            exact le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
    · have hex : ∃ j : ℕ, v ≤ 2 ^ (j + 1) * c := by
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hvt hc0)
        refine ⟨n, (ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct)).1 (hn.le.trans ?_)⟩
        have : n ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le.trans
          (Nat.pow_le_pow_right two_pos n.le_succ)
        exact_mod_cast this
      classical
      set j := Nat.find hex
      have hj : v ≤ 2 ^ (j + 1) * c := Nat.find_spec hex
      have hlow : 2 ^ j * c < v := by
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · rw [h0, pow_zero, one_mul]; exact hv
        · have := Nat.find_min hex (show j - 1 < j by omega)
          rw [not_le, show j - 1 + 1 = j by omega] at this
          exact this
      calc v ≤ 2 ^ (j + 1) * c := hj
        _ = 2 ^ (j + 1) * c * {x | 2 ^ j * c < x}.indicator 1 v := by
            rw [Set.indicator_of_mem (show v ∈ {x | 2 ^ j * c < x} from hlow), Pi.one_apply,
              mul_one]
        _ ≤ _ := ENNReal.le_tsum (f := fun j => 2 ^ (j + 1) * c *
            {x | 2 ^ j * c < x}.indicator 1 v) j
  · rw [Set.indicator_of_notMem (show v ∉ {x | c < x} from hv)]
    exact zero_le

/-- The truncated first moment under a weak second moment: if `s² P(V > s) ≤ η` for every finite
`s ≥ c`, then `E V 1{V > c} ≤ 4 η / c` (the hint to Problem 2.3.3, p. 183, with the library's
dyadic constant `4` in place of `2`). -/
theorem lintegral_indicator_le_of_tail {V : Ω → ℝ≥0∞} (hV : Measurable V) {c η : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (htail : ∀ s : ℝ≥0∞, c ≤ s → s ≠ ⊤ → s ^ 2 * μ {ω | s < V ω} ≤ η) :
    ∫⁻ ω, {x | c < x}.indicator id (V ω) ∂μ ≤ 4 * η * c⁻¹ := by
  have hset : ∀ a : ℝ≥0∞, (fun ω => {x | a < x}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (V ω)) =
      {ω | a < V ω}.indicator 1 := fun a => by
    funext ω
    by_cases h : a < V ω
    · rw [Set.indicator_of_mem (show V ω ∈ {x | a < x} from h),
        Set.indicator_of_mem (show ω ∈ {ω | a < V ω} from h)]
      rfl
    · rw [Set.indicator_of_notMem (show V ω ∉ {x | a < x} from h),
        Set.indicator_of_notMem (show ω ∉ {ω | a < V ω} from h)]
  have hterm : ∀ j : ℕ, 2 ^ (j + 1) * c * μ {ω | 2 ^ j * c < V ω} ≤
      2 * η * c⁻¹ * 2⁻¹ ^ j := fun j => by
    set u : ℝ≥0∞ := 2 ^ j * c with hu
    have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
    have hut : u ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hct
    have hcu : c ≤ u := le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
    have hP : μ {ω | u < V ω} ≤ η * u⁻¹ * u⁻¹ := by
      have h := htail u hcu hut
      calc μ {ω | u < V ω} = (u * u⁻¹) * (u * u⁻¹) * μ {ω | u < V ω} := by
            rw [ENNReal.mul_inv_cancel hu0 hut, one_mul, one_mul]
        _ = u ^ 2 * μ {ω | u < V ω} * u⁻¹ * u⁻¹ := by ring
        _ ≤ η * u⁻¹ * u⁻¹ := by gcongr
    have hinv : u⁻¹ = c⁻¹ * 2⁻¹ ^ j := by
      rw [hu, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ENNReal.inv_pow, mul_comm]
    calc 2 ^ (j + 1) * c * μ {ω | u < V ω} ≤ 2 ^ (j + 1) * c * (η * u⁻¹ * u⁻¹) := by gcongr
      _ = 2 * η * u⁻¹ * (u * u⁻¹) := by rw [hu]; ring
      _ = 2 * η * c⁻¹ * 2⁻¹ ^ j := by rw [ENNReal.mul_inv_cancel hu0 hut, mul_one, hinv]; ring
  calc ∫⁻ ω, {x | c < x}.indicator id (V ω) ∂μ
      ≤ ∫⁻ ω, ∑' j : ℕ, 2 ^ (j + 1) * c * {x | 2 ^ j * c < x}.indicator 1 (V ω) ∂μ :=
        lintegral_mono fun ω => indicator_le_tsum_dyadic hc0 hct (V ω)
    _ = ∑' j : ℕ, ∫⁻ ω, 2 ^ (j + 1) * c * {x | 2 ^ j * c < x}.indicator 1 (V ω) ∂μ :=
        lintegral_tsum fun j => (measurable_const.mul ((measurable_one.indicator
          (measurableSet_lt measurable_const measurable_id)).comp hV)).aemeasurable
    _ = ∑' j : ℕ, 2 ^ (j + 1) * c * μ {ω | 2 ^ j * c < V ω} := by
        refine tsum_congr fun j => ?_
        have hm : Measurable fun ω => {x | 2 ^ j * c < x}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (V ω) :=
          (measurable_one.indicator (measurableSet_lt measurable_const measurable_id)).comp hV
        rw [lintegral_const_mul _ hm, hset,
          lintegral_indicator_one (measurableSet_lt measurable_const hV)]
    _ ≤ ∑' j : ℕ, 2 * η * c⁻¹ * 2⁻¹ ^ j := ENNReal.tsum_le_tsum hterm
    _ = 4 * η * c⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        ring

/-- `v ≤ c + v 1{v > c}`. -/
theorem le_add_indicator_id (c v : ℝ≥0∞) : v ≤ c + {x | c < x}.indicator id v := by
  by_cases h : c < v
  · rw [Set.indicator_of_mem (show v ∈ {x | c < x} from h)]
    exact le_add_self
  · exact le_add_right (not_lt.1 h)

/-- **Problem 2.3.3 (i)** (van der Vaart and Wellner (2023), p. 183) for identically
distributed variables with a **weak second moment** `s² P(V > s) → 0` (the condition supplied by
Lemma 2.3.9 for a Donsker class, p. 177): `E max_{1 ≤ k ≤ n} V_k / √n → 0`. No independence is
needed. This strengthens `tendsto_lintegral_sup_div_sqrt` (finite second moment). The proof is
the book's hint: truncation at `c = ε√n/2` and the tail bound
`E V 1{V > c} ≤ 4 sup_{s ≥ c} s² P(V > s) / c` (`lintegral_indicator_le_of_tail`). -/
theorem tendsto_lintegral_sup_div_sqrt_of_weak [IsProbabilityMeasure μ] {V : ℕ → Ω → ℝ≥0∞}
    (hV : ∀ k, Measurable (V k)) (hid : ∀ k, IdentDistrib (V k) (V 0) μ μ)
    (hw : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < V 0 ω}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ω, (Icc 1 n).sup (fun k => V k ω) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  set a := ε / 2 with ha
  have ha0 : a ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hat : a ≠ ⊤ := ENNReal.div_ne_top hεt two_ne_zero
  have h2a : 2 * a = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  set η := a * a / 4 with hη
  have hη0 : 0 < η := ENNReal.div_pos (mul_ne_zero ha0 ha0) ENNReal.ofNat_ne_top
  have h4η : 4 * η = a * a := ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hw) η hη0)
  set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal √(n : ℝ) with hsdef
  have hs : Tendsto s atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have has : Tendsto (fun n => a * s n) atTop (𝓝 ⊤) := by
    have := ENNReal.Tendsto.const_mul (a := a) hs (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top ha0] at this
  set ind : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun c => {x | c < x}.indicator id with hind
  have hindm : ∀ c, Measurable (ind c) := fun c =>
    measurable_id.indicator (measurableSet_lt measurable_const measurable_id)
  filter_upwards [has.eventually (Ioi_mem_nhds (ENNReal.coe_lt_top (r := t₀))),
    eventually_ge_atTop 1] with n hn hn1
  have hsn0 : s n ≠ 0 := by
    simp only [hsdef, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hsnt : s n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hss : s n * s n = n := by
    simp only [hsdef]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  set c := a * s n with hc
  have hc0 : c ≠ 0 := mul_ne_zero ha0 hsn0
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top hat hsnt
  have htail : ∀ u : ℝ≥0∞, c ≤ u → u ≠ ⊤ → u ^ 2 * μ {ω | u < V 0 ω} ≤ η := by
    intro u hcu hut
    have h := ht₀ u.toNNReal (by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hut]
      exact (le_of_lt hn).trans hcu)
    rwa [ENNReal.coe_toNNReal hut] at h
  have hI := lintegral_indicator_le_of_tail (μ := μ) (hV 0) hc0 hct htail
  have hpt : ∀ ω, (Icc 1 n).sup (fun k => V k ω) ≤ c + ∑ k ∈ Icc 1 n, ind c (V k ω) := fun ω =>
    Finset.sup_le fun k hk => (le_add_indicator_id c (V k ω)).trans (by
      gcongr
      exact Finset.single_le_sum (f := fun k => ind c (V k ω)) (fun _ _ => zero_le) hk)
  have hk : ∀ k, ∫⁻ ω, ind c (V k ω) ∂μ = ∫⁻ ω, ind c (V 0 ω) ∂μ := fun k =>
    ((hid k).comp (hindm c)).lintegral_eq
  have hint : ∫⁻ ω, (Icc 1 n).sup (fun k => V k ω) ∂μ ≤ ε * s n := by
    calc ∫⁻ ω, (Icc 1 n).sup (fun k => V k ω) ∂μ
        ≤ ∫⁻ ω, (c + ∑ k ∈ Icc 1 n, ind c (V k ω)) ∂μ := lintegral_mono hpt
      _ = c * μ Set.univ + ∑ k ∈ Icc 1 n, ∫⁻ ω, ind c (V k ω) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_finsetSum' (f := fun k ω => ind c (V k ω)) _
              fun k _ => ((hindm c).comp (hV k)).aemeasurable]
      _ ≤ c * 1 + n * (4 * η * c⁻¹) := by
          gcongr
          · exact prob_le_one
          · simp only [hk, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            gcongr
      _ = c + c * (c * c⁻¹) := by
          rw [mul_one, ← hss, h4η, hc]
          ring
      _ = 2 * c := by rw [ENNReal.mul_inv_cancel hc0 hct, mul_one, two_mul]
      _ = ε * s n := by rw [hc, ← mul_assoc, h2a]
  calc (s n)⁻¹ * ∫⁻ ω, (Icc 1 n).sup (fun k => V k ω) ∂μ ≤ (s n)⁻¹ * (ε * s n) := by gcongr
    _ = ε := by
        rw [mul_comm ε, ← mul_assoc, ENNReal.inv_mul_cancel hsn0 hsnt, one_mul]

end WeakMoment

/-! ### Lemma 2.3.9 -/

section Lemma239

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Countable T] {Z : ℕ → Ω → T → ℝ}

/-- `P(‖S_n − T_n‖ > 2c) ≤ 2 P(‖S_n‖ > c)` for an independent copy `T_n` (triangle inequality),
on the product `(Fin 2 → Ω, μ ⊗ μ)` of `copyDiff`. -/
theorem measure_lt_supNorm_partialSum_copyDiff_le (hZm : ∀ i, Measurable (Z i)) (n : ℕ)
    (c : ℝ≥0∞) :
    (Measure.pi fun _ : Fin 2 => μ) {ω | 2 * c < supNorm (partialSum (copyDiff Z) n ω)} ≤
      2 * μ {ω | c < supNorm (partialSum Z n ω)} := by
  set Q := Measure.pi fun _ : Fin 2 => μ
  set S := partialSum Z n
  have hN := isSupNormLike_supNorm (T := T)
  set A := {ω | c < supNorm (S ω)}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (hN.measurable.comp (measurable_partialSum hZm n))
  have hsub : {ω | 2 * c < supNorm (partialSum (copyDiff Z) n ω)} ⊆
      (fun ω : Fin 2 → Ω => ω 0) ⁻¹' A ∪ (fun ω : Fin 2 → Ω => ω 1) ⁻¹' A := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_preimage, not_or, A, Set.mem_ofPred_eq, not_lt] at hc
    have hω' : 2 * c < supNorm (partialSum (copyDiff Z) n ω) := hω
    rw [partialSum_copyDiff] at hω'
    have := (hN.sub_le (S (ω 0)) (S (ω 1))).trans (add_le_add hc.1 hc.2)
    rw [← two_mul] at this
    exact absurd hω' (not_lt.2 this)
  calc Q {ω | 2 * c < supNorm (partialSum (copyDiff Z) n ω)}
      ≤ Q ((fun ω : Fin 2 → Ω => ω 0) ⁻¹' A ∪ (fun ω : Fin 2 → Ω => ω 1) ⁻¹' A) :=
        measure_mono hsub
    _ ≤ Q ((fun ω : Fin 2 → Ω => ω 0) ⁻¹' A) + Q ((fun ω : Fin 2 → Ω => ω 1) ⁻¹' A) :=
        measure_union_le _ _
    _ = μ A + μ A := by
        rw [← Measure.map_apply (measurable_pi_apply 0) hA,
          ← Measure.map_apply (measurable_pi_apply 1) hA, map_eval_pi_fin_two,
          map_eval_pi_fin_two]
    _ = 2 * μ A := (two_mul _).symm

/-- The median step of desymmetrization: `P(‖Z‖ > c + m) P(‖Z‖ ≤ m) ≤ P(‖Z − Y‖ > c)` for an
independent copy `Y` of `Z` and `m < ∞` (the library's replacement for the variance bound of
Lemma 2.3.7 used in the proof of Lemma 2.3.9; it needs no moments). -/
theorem measure_mul_measure_le_copyDiff (k : ℕ) (c : ℝ≥0∞) {m : ℝ≥0∞} (hm : m ≠ ⊤) :
    μ {ω | c + m < supNorm (Z k ω)} * μ {ω | supNorm (Z k ω) ≤ m} ≤
      (Measure.pi fun _ : Fin 2 => μ) {ω | c < supNorm (copyDiff Z k ω)} := by
  have hN := isSupNormLike_supNorm (T := T)
  set A := {ω | c + m < supNorm (Z k ω)}
  set B := {ω | supNorm (Z k ω) ≤ m}
  have hpi : (Measure.pi fun _ : Fin 2 => μ) (Set.univ.pi ![A, B]) = μ A * μ B := by
    rw [Measure.pi_pi, Fin.prod_univ_two]
    rfl
  rw [← hpi]
  refine measure_mono fun ω hω => ?_
  have h0 : ω 0 ∈ A := hω 0 (Set.mem_univ _)
  have h1 : ω 1 ∈ B := hω 1 (Set.mem_univ _)
  simp only [A, B, Set.mem_ofPred_eq] at h0 h1
  show c < supNorm (Z k (ω 0) - Z k (ω 1))
  have htri : supNorm (Z k (ω 0)) ≤ supNorm (Z k (ω 0) - Z k (ω 1)) + m := by
    calc supNorm (Z k (ω 0)) = supNorm ((Z k (ω 0) - Z k (ω 1)) + Z k (ω 1)) := by
          rw [sub_add_cancel]
      _ ≤ supNorm (Z k (ω 0) - Z k (ω 1)) + supNorm (Z k (ω 1)) := hN.add_le _ _
      _ ≤ _ := by gcongr
  exact (ENNReal.add_lt_add_iff_right hm).1 (h0.trans_le htri)

/-- **The key inequality in the proof of Lemma 2.3.9** (van der Vaart and Wellner (2023),
p. 177): for i.i.d. processes `Z_1, Z_2, …` indexed by a countable `T`, `n ≥ 0`, `c` and
`m < ∞` with `8 P(‖S_n‖ > c) ≤ 1`,
`n P(‖Z‖ ≤ m) P(‖Z‖ > 2c + m) ≤ 8 P(‖S_n‖ > c)`.

The proof is the book's: symmetrize with an independent copy (`copyDiff`), apply Lévy's
inequality (Proposition A.1.2, `levy_maxTerm`) and Problem 2.3.2
(`sum_measure_lt_le_two_mul`) to the symmetrized terms. The book desymmetrizes through
Lemma 2.3.7 with the variance bound `1 − 4α²/x²`; here the median step
`measure_mul_measure_le_copyDiff` is used instead, which needs neither mean zero nor finite
variances (the library's own route). -/
theorem nat_mul_measure_le_eight_mul (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (n : ℕ) (c : ℝ≥0∞) {m : ℝ≥0∞} (hm : m ≠ ⊤)
    (hc : 8 * μ {ω | c < supNorm (partialSum Z n ω)} ≤ 1) :
    n * (μ {ω | supNorm (Z 0 ω) ≤ m} * μ {ω | 2 * c + m < supNorm (Z 0 ω)}) ≤
      8 * μ {ω | c < supNorm (partialSum Z n ω)} := by
  set Q := Measure.pi fun _ : Fin 2 => μ
  set D := copyDiff Z
  have hN := isSupNormLike_supNorm (T := T)
  set p := μ {ω | c < supNorm (partialSum Z n ω)}
  have h1 := measure_lt_supNorm_partialSum_copyDiff_le (μ := μ) hZm n c
  have h2 := levy_maxTerm hN (measurable_copyDiff hZm) (iIndepFun_copyDiff hZm hZ)
    (identDistrib_copyDiff hZm) n (2 * c)
  set V : ℕ → (Fin 2 → Ω) → ℝ≥0∞ := fun k ω => supNorm (D k ω)
  have hVm : ∀ k, Measurable (V k) := fun k => hN.measurable.comp (measurable_copyDiff hZm k)
  have hV : iIndepFun V Q := (iIndepFun_copyDiff hZm hZ).comp (fun _ => supNorm)
    fun _ => hN.measurable
  have hmax : Q {ω | 2 * c < maxTerm supNorm D n ω} ≤ 4 * p := by
    calc _ ≤ 2 * Q {ω | 2 * c < supNorm (partialSum D n ω)} := h2
      _ ≤ 2 * (2 * p) := by gcongr
      _ = 4 * p := by ring
  have hhalf : 2 * Q {ω | 2 * c < (Icc 1 n).sup fun k => V k ω} ≤ 1 := by
    calc _ = 2 * Q {ω | 2 * c < maxTerm supNorm D n ω} := rfl
      _ ≤ 2 * (4 * p) := by gcongr
      _ = 8 * p := by ring
      _ ≤ 1 := hc
  have h3 := sum_measure_lt_le_two_mul hVm hV (Icc 1 n) (2 * c) hhalf
  have hset : MeasurableSet {x : T → ℝ | 2 * c + m < supNorm x} :=
    measurableSet_lt measurable_const hN.measurable
  have hset' : MeasurableSet {x : T → ℝ | supNorm x ≤ m} :=
    measurableSet_le hN.measurable measurable_const
  have h4 : ∀ k, μ {ω | supNorm (Z 0 ω) ≤ m} * μ {ω | 2 * c + m < supNorm (Z 0 ω)} ≤
      Q {ω | 2 * c < V k ω} := fun k => by
    have e1 : μ {ω | 2 * c + m < supNorm (Z k ω)} = μ {ω | 2 * c + m < supNorm (Z 0 ω)} :=
      (hid k).measure_mem_eq hset
    have e2 : μ {ω | supNorm (Z k ω) ≤ m} = μ {ω | supNorm (Z 0 ω) ≤ m} :=
      (hid k).measure_mem_eq hset'
    rw [← e1, ← e2, mul_comm]
    exact measure_mul_measure_le_copyDiff k (2 * c) hm
  calc (n : ℝ≥0∞) * (μ {ω | supNorm (Z 0 ω) ≤ m} * μ {ω | 2 * c + m < supNorm (Z 0 ω)})
      = ∑ k ∈ Icc 1 n, μ {ω | supNorm (Z 0 ω) ≤ m} * μ {ω | 2 * c + m < supNorm (Z 0 ω)} := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Icc 1 n, Q {ω | 2 * c < V k ω} := Finset.sum_le_sum fun k _ => h4 k
    _ ≤ 2 * Q {ω | 2 * c < (Icc 1 n).sup fun k => V k ω} := h3
    _ = 2 * Q {ω | 2 * c < maxTerm supNorm D n ω} := rfl
    _ ≤ 2 * (4 * p) := by gcongr
    _ = 8 * p := by ring

omit [IsProbabilityMeasure μ] [Countable T] in
/-- From a grid to all thresholds: if `a² n g(a√n) ≤ K` for every `n ≥ N`, with `g` antitone,
then `t² g(t) ≤ 2K` for all large `t` (the last step of the proof of Lemma 2.3.9, p. 177, "this
immediately implies the second assertion", made explicit). -/
theorem eventually_sq_mul_le_of_grid {g : ℝ≥0∞ → ℝ≥0∞} (hg : Antitone g) {a : ℝ≥0}
    (ha : a ≠ 0) {N : ℕ} {K : ℝ≥0∞}
    (h : ∀ n ≥ N, (a : ℝ≥0∞) ^ 2 * n * g (a * ENNReal.ofReal √(n : ℝ)) ≤ K) :
    ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ≥0∞) ^ 2 * g t ≤ 2 * K := by
  refine eventually_atTop.2 ⟨a * NNReal.sqrt (N + 1), fun t ht => ?_⟩
  set A : ℝ := ↑a
  set T : ℝ := ↑t
  have hA : 0 < A := lt_of_le_of_ne a.2 (by simpa [A, eq_comm] using ha)
  have hT0 : 0 ≤ T := t.2
  have ht' : A * √((N : ℝ) + 1) ≤ T := by
    have := NNReal.coe_le_coe.2 ht
    simpa [A, T, NNReal.coe_mul, Real.coe_sqrt] using this
  have hsq : ((N : ℝ) + 1) ≤ (T / A) ^ 2 := by
    have h1 : √((N : ℝ) + 1) ≤ T / A := (le_div_iff₀' hA).2 ht'
    calc ((N : ℝ) + 1) = √((N : ℝ) + 1) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (T / A) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  set n := ⌊(T / A) ^ 2⌋₊ with hn
  have hNn : N + 1 ≤ n := Nat.le_floor (by exact_mod_cast hsq)
  have hfl : (n : ℝ) ≤ (T / A) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hlt : (T / A) ^ 2 < n + 1 := Nat.lt_floor_add_one _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hle : A * √(n : ℝ) ≤ T := by
    have : √(n : ℝ) ≤ T / A := by
      calc √(n : ℝ) ≤ √((T / A) ^ 2) := Real.sqrt_le_sqrt hfl
        _ = T / A := Real.sqrt_sq (div_nonneg hT0 hA.le)
    calc A * √(n : ℝ) ≤ A * (T / A) := by gcongr
      _ = T := by field_simp
  have hTsq : T ^ 2 ≤ 2 * A ^ 2 * n := by
    have e : T ^ 2 = A ^ 2 * (T / A) ^ 2 := by field_simp
    have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < A ^ 2)
    nlinarith
  have hgle : g t ≤ g (a * ENNReal.ofReal √(n : ℝ)) := hg (by
    rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_mul hA.le,
      ← ENNReal.ofReal_coe_nnreal (p := t)]
    exact ENNReal.ofReal_le_ofReal hle)
  have htsq : (t : ℝ≥0∞) ^ 2 ≤ 2 * ((a : ℝ≥0∞) ^ 2 * n) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := t), ← ENNReal.ofReal_coe_nnreal (p := a),
      ← ENNReal.ofReal_pow hT0, ← ENNReal.ofReal_pow hA.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact hTsq)
  calc (t : ℝ≥0∞) ^ 2 * g t ≤ 2 * ((a : ℝ≥0∞) ^ 2 * n) * g (a * ENNReal.ofReal √(n : ℝ)) := by
        gcongr
    _ = 2 * ((a : ℝ≥0∞) ^ 2 * n * g (a * ENNReal.ofReal √(n : ℝ))) := by ring
    _ ≤ 2 * K := by gcongr; exact h n (by omega)

omit [Countable T] in
/-- An a.s. finite variable has a finite level `m` with `P(V ≤ m) > 0`. -/
theorem exists_measure_le_ne_zero {V : Ω → ℝ≥0∞} (hfin : ∀ᵐ ω ∂μ, V ω ≠ ⊤) :
    ∃ m : ℕ, μ {ω | V ω ≤ m} ≠ 0 := by
  by_contra! h
  have hae : ∀ᵐ ω ∂μ, ∀ m : ℕ, ¬ V ω ≤ m := ae_all_iff.2 fun m => by
    rw [ae_iff]
    simpa only [not_not] using h m
  obtain ⟨ω, hω, hω'⟩ := (hfin.and hae).exists
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hω
  exact hω' m hm.le

/-- **Lemma 2.3.9, second assertion** (van der Vaart and Wellner (2023), p. 177): for i.i.d.
processes `Z_1, Z_2, …` indexed by a countable `T` with `‖Z‖` finite almost surely, if the
partial sums satisfy the tail bound (2.3.10) — for every `ε > 0` there is `x₀` such that for
every `x ≥ x₀`, eventually `x² P(‖Z_1 + ⋯ + Z_n‖ > x√n) ≤ ε` — then `‖Z‖` has a weak second
moment in the strong sense `t² P(‖Z‖ > t) → 0`.

In the book the tail bound (2.3.10) comes from the weak convergence of `n^{-1/2} ∑ Zᵢ` to a tight
Gaussian limit `G`, via the portmanteau theorem and the moments of `‖G‖` (Proposition A.2.3);
that derivation is `eventually_sq_mul_measure_lt_enorm_le_of_weakConv` below. The proof is the
book's (`nat_mul_measure_le_eight_mul`), with the "immediately implies" step made explicit
(`eventually_sq_mul_le_of_grid`). The book's index set is arbitrary and `‖Z_1‖*_𝓕` is the
measurable cover; here `T` is countable, so the norm is measurable. The finiteness hypothesis
`hfin` is implicit in the book. The internal constants (the grid `3x`, the bounds `72` and `144`,
`ε₁ = min (ε q / 144) (1/8)` with `q = P(‖Z‖ ≤ m)`) are the library's own, and the proof uses
`htail` only at the single level `x = max x₀ 1`. -/
theorem tendsto_sq_mul_measure_lt_supNorm (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (hfin : ∀ᵐ ω ∂μ, supNorm (Z 0 ω) ≠ ⊤)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ x₀ : ℝ≥0, ∀ x : ℝ≥0, x₀ ≤ x → ∀ᶠ n : ℕ in atTop,
      (x : ℝ≥0∞) ^ 2 * μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) <
        supNorm (partialSum Z n ω)} ≤ ε) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < supNorm (Z 0 ω)}) atTop
      (𝓝 0) := by
  have hN := isSupNormLike_supNorm (T := T)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨m, hq0⟩ := exists_measure_le_ne_zero hfin
  set q := μ {ω | supNorm (Z 0 ω) ≤ m}
  have hqt : q ≠ ⊤ := measure_ne_top _ _
  set ε₁ := min (ε * q / 144) 8⁻¹ with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (ENNReal.div_pos (mul_ne_zero hε.ne' hq0) (by norm_num))
    (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top)
  obtain ⟨x₀, hx₀⟩ := htail ε₁ hε₁0
  set x : ℝ≥0 := max x₀ 1
  have hx1 : (1 : ℝ≥0∞) ≤ x := by exact_mod_cast le_max_right x₀ 1
  have hx0 : x ≠ 0 := (lt_of_lt_of_le one_pos (le_max_right x₀ 1)).ne'
  set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal √(n : ℝ) with hsdef
  have hs : Tendsto s atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hxs : Tendsto (fun n => (x : ℝ≥0∞) * s n) atTop (𝓝 ⊤) := by
    have := ENNReal.Tendsto.const_mul (a := (x : ℝ≥0∞)) hs (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top (by exact_mod_cast hx0)] at this
  obtain ⟨N, hNev⟩ := eventually_atTop.1 ((hx₀ x (le_max_left x₀ 1)).and
    (hxs.eventually (Ioi_mem_nhds (ENNReal.natCast_lt_top m))))
  set V : Ω → ℝ≥0∞ := fun ω => supNorm (Z 0 ω)
  set g : ℝ≥0∞ → ℝ≥0∞ := fun u => q * μ {ω | u < V ω}
  have hg : Antitone g := fun u u' huu' => by
    simp only [g]
    gcongr
  have hgrid : ∀ n ≥ N, ((3 * x : ℝ≥0) : ℝ≥0∞) ^ 2 * n * g ((3 * x : ℝ≥0) * s n) ≤
      72 * ε₁ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hNev n hn
    set c := (x : ℝ≥0∞) * s n
    have hmc : (m : ℝ≥0∞) ≤ c := le_of_lt h2
    have hP : μ {ω | c < supNorm (partialSum Z n ω)} ≤ ε₁ :=
      (le_mul_of_one_le_left' (one_le_pow₀ hx1)).trans h1
    have h8 : 8 * μ {ω | c < supNorm (partialSum Z n ω)} ≤ 1 := by
      calc _ ≤ 8 * 8⁻¹ := by gcongr; exact hP.trans (min_le_right _ _)
        _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hkey := nat_mul_measure_le_eight_mul hZm hZ hid n c (ENNReal.natCast_ne_top m) h8
    have h3c : ((3 * x : ℝ≥0) : ℝ≥0∞) * s n = 3 * c := by push_cast; ring
    have hmono : μ {ω | 3 * c < V ω} ≤ μ {ω | 2 * c + m < V ω} := by
      refine measure_mono fun ω (hω : 3 * c < V ω) => (show 2 * c + m < V ω from ?_)
      refine lt_of_le_of_lt ?_ hω
      calc 2 * c + m ≤ 2 * c + c := by gcongr
        _ = 3 * c := by ring
    calc ((3 * x : ℝ≥0) : ℝ≥0∞) ^ 2 * n * g ((3 * x : ℝ≥0) * s n)
        = 9 * (x : ℝ≥0∞) ^ 2 * (n * (q * μ {ω | 3 * c < V ω})) := by
          rw [h3c]; simp only [g]; push_cast; ring
      _ ≤ 9 * (x : ℝ≥0∞) ^ 2 * (n * (q * μ {ω | 2 * c + m < V ω})) := by gcongr
      _ ≤ 9 * (x : ℝ≥0∞) ^ 2 * (8 * μ {ω | c < supNorm (partialSum Z n ω)}) := by
          gcongr
      _ = 72 * ((x : ℝ≥0∞) ^ 2 * μ {ω | c < supNorm (partialSum Z n ω)}) := by ring
      _ ≤ 72 * ε₁ := by gcongr
  have h3x : (3 * x : ℝ≥0) ≠ 0 := mul_ne_zero (by norm_num) hx0
  filter_upwards [eventually_sq_mul_le_of_grid hg h3x hgrid] with t ht
  have hq144 : 144 * ε₁ ≤ ε * q := by
    calc 144 * ε₁ ≤ 144 * (ε * q / 144) := by gcongr; exact min_le_left _ _
      _ = ε * q := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have : q * ((t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < V ω}) ≤ q * ε := by
    calc q * ((t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < V ω}) = (t : ℝ≥0∞) ^ 2 * g t := by
          simp only [g]; ring
      _ ≤ 2 * (72 * ε₁) := ht
      _ = 144 * ε₁ := by ring
      _ ≤ ε * q := hq144
      _ = q * ε := mul_comm _ _
  exact (ENNReal.mul_le_mul_iff_right hq0 hqt).1 this

end Lemma239

/-! ### Display (2.3.10): the tail bound from weak convergence -/

section Tail2310

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite second moment of `‖G‖` gives `x² P(‖G‖ ≥ x) → 0`. -/
theorem tendsto_sq_mul_measure_le_enorm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} (hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤) :
    Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 * ν {z | (x : ℝ≥0∞) ≤ ‖z‖ₑ}) atTop (𝓝 0) := by
  have hmeas : ∀ x : ℝ≥0, MeasurableSet {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ} := fun x =>
    measurableSet_le measurable_const measurable_enorm
  have hle : ∀ x : ℝ≥0, (x : ℝ≥0∞) ^ 2 * ν {z | (x : ℝ≥0∞) ≤ ‖z‖ₑ} ≤
      ∫⁻ z, {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ}.indicator (fun z => ‖z‖ₑ ^ 2) z ∂ν := fun x => by
    rw [← lintegral_indicator_const (hmeas x)]
    refine lintegral_mono fun z => ?_
    by_cases hz : (x : ℝ≥0∞) ≤ ‖z‖ₑ
    · rw [Set.indicator_of_mem (show z ∈ {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ} from hz),
        Set.indicator_of_mem (show z ∈ {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ} from hz)]
      gcongr
    · rw [Set.indicator_of_notMem (show z ∉ {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ} from hz)]
      exact zero_le
  have hlim : Tendsto (fun x : ℝ≥0 =>
      ∫⁻ z, {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ}.indicator (fun z => ‖z‖ₑ ^ 2) z ∂ν) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂ν := by simp
    rw [h0]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun z => ‖z‖ₑ ^ 2)
      (Eventually.of_forall fun x => (measurable_enorm.pow_const 2).indicator (hmeas x))
      (Eventually.of_forall fun x => ae_of_all _ fun z => Set.indicator_le_self _ _ _) hν2
      (ae_of_all _ fun z => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (‖z‖₊)] with x hx
    refine (Set.indicator_of_notMem ?_ _).symm
    simp only [Set.mem_ofPred_eq, not_le, enorm]
    exact_mod_cast hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

/-- **Display (2.3.10)** (van der Vaart and Wellner (2023), p. 177): if `Yₙ ⇝ G` in a normed
space and `E ‖G‖² < ∞`, then for every `ε > 0` there is `x₀` such that for every `x ≥ x₀`,
eventually `x² P*(‖Yₙ‖ > x) ≤ ε`. The book takes `x` with `P(‖G‖ ≥ x) ≤ ε/x²` and applies the
portmanteau theorem (Theorem 1.3.4, p. 17; `WeakConv.limsup_measure_le_of_isClosed`) to the
closed set `{‖z‖ ≥ x}`; the moment hypothesis `hν2` is what the book takes from Proposition A.2.3
(p. 605: the norm of a mean-zero separable Gaussian process with `‖G‖ < ∞` a.s. has
exponential, hence all, moments), which is **not formalized** and enters here as a hypothesis on
the limit; `hν2` is strictly weaker than what A.2.3 gives for a tight Gaussian limit. The
book's constant `2` is replaced by any margin (`limsup < ε`). For non-measurable `Yₙ` the
probability is the outer measure, the book's `P*`. -/
theorem eventually_sq_mul_measure_lt_enorm_le_of_weakConv {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Y : ℕ → Ω → E} {ν : Measure E}
    [IsProbabilityMeasure ν] (hY : WeakConv (fun _ : ℕ => μ) Y atTop ν)
    (hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ x₀ : ℝ≥0, ∀ x : ℝ≥0, x₀ ≤ x → ∀ᶠ n : ℕ in atTop,
      (x : ℝ≥0∞) ^ 2 * μ {ω | (x : ℝ≥0∞) < ‖Y n ω‖ₑ} ≤ ε := by
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, fun _ _ => Eventually.of_forall fun _ => le_top⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 (tendsto_sq_mul_measure_le_enorm hν2)) (ε / 2) hε2)
  refine ⟨x₀, fun x hx => ?_⟩
  have hF : IsClosed {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ} := isClosed_le continuous_const continuous_enorm
  have hlim := hY.limsup_measure_le_of_isClosed hF
  have hxt : ((x : ℝ≥0∞) ^ 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hlt : limsup (fun n => (x : ℝ≥0∞) ^ 2 * μ {ω | Y n ω ∈ {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ}})
      atTop < ε := by
    rw [ENNReal.limsup_const_mul_of_ne_top hxt]
    calc (x : ℝ≥0∞) ^ 2 * limsup (fun n => μ {ω | Y n ω ∈ {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ}}) atTop
        ≤ (x : ℝ≥0∞) ^ 2 * ν {z : E | (x : ℝ≥0∞) ≤ ‖z‖ₑ} := by gcongr
      _ ≤ ε / 2 := hx₀ x hx
      _ < ε := ENNReal.half_lt_self hε.ne' hεt
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  refine le_trans ?_ hn.le
  gcongr
  exact fun hω => le_of_lt hω

end Tail2310

/-! ### Lemma 2.3.9 for the empirical process and Lemma 2.3.11 -/

section EmpProc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A weak second moment of `V` passes to `2V`. -/
theorem tendsto_sq_mul_measure_lt_two_mul {V : Ω → ℝ≥0∞}
    (hw : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < V ω}) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < 2 * V ω}) atTop (𝓝 0) := by
  have hcomp := hw.comp (tendsto_id.atTop_div_const (r := (2 : ℝ≥0)) two_pos)
  have h4 := ENNReal.Tendsto.const_mul (a := 4) hcomp (Or.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at h4
  refine h4.congr fun t => ?_
  have ht : t = 2 * (t / 2) := by field_simp
  simp only [Function.comp_apply, id]
  set u := t / 2
  rw [ht]
  push_cast
  have hset : {ω | 2 * (u : ℝ≥0∞) < 2 * V ω} = {ω | (u : ℝ≥0∞) < V ω} := by
    ext ω
    exact ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top
  rw [hset]
  ring

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- `‖𝔾ₙ‖_𝓖 ≤ ‖𝔾ₙ‖_{ℓ^∞(𝓕)}` for `𝓖 ⊆ 𝓕`. -/
theorem empProcSup_le_enorm_empProcLInf [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h : 𝓖 ⊆ 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (y : Fin n → 𝒳) :
    empProcSup P 𝓖 y ≤ ‖empProcLInf P hGi hG y‖ₑ := by
  refine iSup₂_le fun f hf => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (abs_apply_le_norm (empProcLInf P hGi hG y) ⟨f, h hf⟩)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- `|h(z) − P h| ≤ G(z) + P G` under an integrable envelope. -/
theorem enorm_sub_integral_le {P : Measure 𝒳} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    {f : 𝒳 → ℝ} (hf : ∀ z, |f z| ≤ G z) (z : 𝒳) :
    ‖f z - ∫ y, f y ∂P‖ₑ ≤ ENNReal.ofReal (G z + ∫ y, G y ∂P) := by
  have h := abs_empProc_le_envelope hGi hf (fun _ : Fin 1 => z)
  simp only [empProc, Nat.cast_one, Real.sqrt_one, inv_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton] at h
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal h

/-- **Lemma 2.3.9 for the empirical process** (van der Vaart and Wellner (2023), p. 177, second
assertion, with `Zᵢ(f) = f(Xᵢ) − P f` as on p. 178): for an i.i.d. sequence with law `P`, a
class `𝓕` with an integrable envelope `G` whose empirical process converges weakly in `ℓ^∞(𝓕)`
to a Borel law `ν` with `E_ν ‖z‖² < ∞`, and any countable subclass `𝓖 ⊆ 𝓕` of measurable
functions, `t² P(‖f(X) − P f‖_𝓖 > t) → 0`.

The hypothesis `hν2` stands for what the book takes from the Gaussianity and tightness of the
limit via Proposition A.2.3 (p. 605); for tight limits with centred Gaussian marginals that is
`lintegral_enorm_sq_ne_top_of_isGaussian` (`EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`).
The countable
subclass replaces the book's measurable cover `‖Z_1‖*_𝓕`; for a pointwise measurable class
(Example 2.3.4, p. 174) with this envelope the two suprema agree. -/
theorem tendsto_sq_mul_measure_lt_supNorm_centredEval (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν)
    (hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      μ {ω | (t : ℝ≥0∞) < supNorm (centredEval (μ.map (X 0)) 𝓖 X 0 ω)}) atTop (𝓝 0) := by
  have : Countable 𝓖 := h𝓖c.to_subtype
  set P := μ.map (X 0)
  have hlaw : ∀ i, μ.map (X i) = P := fun i => (hid i).map_eq
  set Z := centredEval P 𝓖 X
  set φ : 𝒳 → 𝓖 → ℝ := fun z h => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P
  have hφ : Measurable φ := measurable_pi_iff.2 fun h => (h𝓖m h h.2).sub_const _
  have hZm : ∀ i, Measurable (Z i) := fun i => hφ.comp (hX i)
  have hZind : iIndepFun Z μ := hind.comp (fun _ => φ) fun _ => hφ
  have hZid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i => (hid i).comp hφ
  have hfin : ∀ᵐ ω ∂μ, supNorm (Z 0 ω) ≠ ⊤ := ae_of_all _ fun ω => by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := G (X 0 ω) + ∫ y, G y ∂P))
      (iSup_le fun h => ?_)
    exact enorm_sub_integral_le hGi (hG h (h𝓖𝓕 h.2)) (X 0 ω)
  refine tendsto_sq_mul_measure_lt_supNorm hZm hZind hZid hfin ?_
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := eventually_sq_mul_measure_lt_enorm_le_of_weakConv hw hν2 ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  filter_upwards [hx₀ x hx, eventually_ge_atTop 1] with n hn hn1
  refine le_trans ?_ hn
  gcongr 1
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  set c := ENNReal.ofReal (√(n : ℝ))⁻¹ with hcdef
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.2 hpos
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcs : (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) = x / c := by
    rw [div_eq_mul_inv, hcdef, ENNReal.ofReal_inv_of_pos hpos, inv_inv]
  have hFm : Measurable fun y : Fin n → 𝒳 => empProcSup P 𝓖 y :=
    measurable_empProcSup h𝓖c h𝓖m n
  have hset : {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < supNorm (partialSum Z n ω)} =
      {ω | (x : ℝ≥0∞) < empProcSup P 𝓖 (fun i : Fin n => X (i + 1) ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empProcSup_succ_eq]
    rw [hcs, ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct), mul_comm]
  rw [hset, measure_sample_succ_eq hX hind hlaw hFm]
  refine measure_mono fun ω (hω : (x : ℝ≥0∞) < empProcSup P 𝓖 (fun i : Fin n => X i ω)) =>
    (show (x : ℝ≥0∞) < ‖empProcLInf P hGi hG (fun i : Fin n => X i ω)‖ₑ from ?_)
  exact hω.trans_le (empProcSup_le_enorm_empProcLInf h𝓖𝓕 hGi hG _)

/-- **Lemma 2.3.11, (ii) ⇒ (iii), under a weak second moment** (van der Vaart and Wellner
(2023), p. 178): `exists_eventually_lintegral_empProcSup_le` with the square-integrable
dominating `W` replaced by one with `t² P(W > t) → 0`, which is what Lemma 2.3.9 provides for a
Donsker class. The proof is the book's: Hoffmann-Jørgensen's inequality
(`lintegral_empProcSup_le_of_measure`) and Problem 2.3.3
(`tendsto_lintegral_sup_div_sqrt_of_weak`). -/
theorem exists_eventually_lintegral_empProcSup_le_of_weak {P : Measure 𝒳}
    (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : ℝ → Set (𝒳 → ℝ)}
    (hc : ∀ δ, (𝓗 δ).Countable) (hm : ∀ δ, ∀ h ∈ 𝓗 δ, Measurable h)
    (hi : ∀ δ, ∀ h ∈ 𝓗 δ, Integrable h P) {W : ℕ → Ω → ℝ≥0∞} (hWm : ∀ k, Measurable (W k))
    (hWid : ∀ k, IdentDistrib (W k) (W 0) μ μ)
    (hWw : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < W 0 ω}) atTop (𝓝 0))
    (hW : ∀ δ k ω, supNorm (centredEval P (𝓗 δ) X k ω) ≤ W k ω)
    (hprob : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ENNReal.ofReal x < empProcSup P (𝓗 δ) (fun i : Fin n => X i ω)} ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) ∂μ ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hev⟩ := hprob (ε / 24) (by positivity) 48⁻¹ (by simp)
  refine ⟨δ, hδ, ?_⟩
  have hmax := (tendsto_lintegral_sup_div_sqrt_of_weak hWm hWid hWw).eventually
    (Iic_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 24)))
  filter_upwards [hev, hmax, eventually_ge_atTop 1] with n h1 h2 hn
  have hτ : 48 * μ {ω | ENNReal.ofReal (ε / 24) <
      empProcSup P (𝓗 δ) (fun i : Fin n => X i ω)} ≤ 1 := by
    calc _ ≤ 48 * 48⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc ∫⁻ ω, empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) ∂μ
      ≤ 12 * (ENNReal.ofReal (ε / 24) + ENNReal.ofReal (√(n : ℝ))⁻¹ *
          ∫⁻ ω, (Icc 1 n).sup (fun k => supNorm (centredEval P (𝓗 δ) X k ω)) ∂μ) :=
        lintegral_empProcSup_le_of_measure hX hind hlaw (hc δ) (hm δ) (hi δ) hn hτ
    _ ≤ 12 * (ENNReal.ofReal (ε / 24) + (ENNReal.ofReal √(n : ℝ))⁻¹ *
          ∫⁻ ω, (Icc 1 n).sup (fun k => W k ω) ∂μ) := by
        rw [ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))]
        gcongr with ω
        exact hW δ k ω
    _ ≤ 12 * (ENNReal.ofReal (ε / 24) + ENNReal.ofReal (ε / 24)) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- **Lemma 2.3.11, (i) and (ii) ⇒ (iii)** (van der Vaart and Wellner (2023), p. 178), for a
countable subclass `𝓖 ⊆ 𝓕` of measurable functions, **without a square-integrable envelope**
(the book assumes no envelope; the library's framework needs one, and here `G ∈ L₁(P)` suffices):
for an i.i.d. sequence with law `P` and a class `𝓕` with an integrable envelope `G` such that
`𝔾ₙ` converges weakly in `ℓ^∞(𝓕)` to a Borel law `ν` with `E_ν ‖z‖² < ∞` (`hw`, `hν2`: the
book's (i), with the moment of the tight Gaussian limit from Proposition A.2.3, p. 605, as a
hypothesis) and is asymptotically `L₂(P)`-equicontinuous in probability (`haec`, the library's
form of (ii)), for every `ε > 0` there is `δ > 0` with `E ‖𝔾ₙ‖_{𝓖_δ} ≤ ε` for all large `n`,
`𝓖_δ = pairDiff 𝓖 P δ`.

This is `exists_eventually_lintegral_empProcSup_pairDiff_le` (Bootstrap/Donsker.lean) with the
hypothesis `G ∈ L₂(P)` weakened to `G ∈ L₁(P)`, at the price of the weak convergence hypothesis,
which enters exactly as in the book: through Lemma 2.3.9
(`tendsto_sq_mul_measure_lt_supNorm_centredEval`), giving `P(‖Z₁‖_𝓖 > t) = o(t⁻²)`, and then
Problem 2.3.3 (`tendsto_lintegral_sup_div_sqrt_of_weak`) and Hoffmann-Jørgensen's inequality.
The maximal term over `𝓖_δ` is dominated by `2 ‖Z_k‖_𝓖` ("in view of the triangle
inequality"). The closeness is the library's uncentred `L₂(P)` distance, which dominates the
book's `ρ_P`: `haec` is implied by the book's (ii), but the conclusion over `pairDiff`
(uncentred distance `< δ`) is weaker than the book's (iii) over `𝓕_δ` with `ρ_P`. The book
assumes no envelope (only bounded sample paths); the integrable envelope is the library's extra
hypothesis. The assertion on moments of order `r < 2` is not formalized; for (iii) ⇒ (ii) see
`exists_eventually_measure_lt_empProcSup_le_of_lintegral` (`Symmetrization.DonskerMoments`). -/
theorem exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakConv
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν)
    (hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup (μ.map (X 0)) (pairDiff 𝓖 (μ.map (X 0)) δ) (fun i : Fin n => X i ω) ∂μ ≤
        ENNReal.ofReal ε := by
  have : Countable 𝓖 := h𝓖c.to_subtype
  set P := μ.map (X 0)
  have hN := isSupNormLike_supNorm (T := 𝓖)
  have hi𝓖 : ∀ f ∈ 𝓖, Integrable f P := fun f hf =>
    hGi.mono' (h𝓖m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f (h𝓖𝓕 hf) z)
  set Z := centredEval P 𝓖 X
  set φ : 𝒳 → 𝓖 → ℝ := fun z h => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P
  have hφ : Measurable φ := measurable_pi_iff.2 fun h => (h𝓖m h h.2).sub_const _
  have hWw := tendsto_sq_mul_measure_lt_two_mul
    (tendsto_sq_mul_measure_lt_supNorm_centredEval hX hind hid h𝓖𝓕 h𝓖c h𝓖m hGi hG hw hν2)
  have hWm : ∀ k, Measurable fun ω => 2 * supNorm (Z k ω) := fun k =>
    measurable_const.mul (hN.measurable.comp (hφ.comp (hX k)))
  refine exists_eventually_lintegral_empProcSup_le_of_weak hX hind (fun i => (hid i).map_eq)
    (𝓗 := fun δ => pairDiff 𝓖 P δ) (fun δ => countable_pairDiff h𝓖c δ) ?_ ?_
    (W := fun k ω => 2 * supNorm (Z k ω)) hWm
    (fun k => ((hid k).comp hφ).comp (measurable_const.mul hN.measurable)) hWw ?_ ?_ hε
  · rintro δ _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  · rintro δ _ ⟨f, hf, g, hg, -, rfl⟩
    exact (hi𝓖 f hf).sub (hi𝓖 g hg)
  · intro δ k ω
    refine iSup_le fun ⟨h, f, hf, g, hg, _, he⟩ => ?_
    subst he
    have hle : ∀ u (hu : u ∈ 𝓖), ‖u (X k ω) - ∫ y, u y ∂P‖ₑ ≤ supNorm (Z k ω) := fun u hu =>
      le_iSup (fun h : 𝓖 => ‖Z k ω h‖ₑ) ⟨u, hu⟩
    show ‖(f - g) (X k ω) - ∫ y, (f - g) y ∂P‖ₑ ≤ 2 * supNorm (Z k ω)
    have heq : (f - g) (X k ω) - ∫ y, (f - g) y ∂P =
        (f (X k ω) - ∫ y, f y ∂P) - (g (X k ω) - ∫ y, g y ∂P) := by
      simp only [Pi.sub_apply]
      rw [integral_sub (hi𝓖 f hf) (hi𝓖 g hg)]
      ring
    rw [heq, two_mul]
    exact enorm_sub_le.trans (add_le_add (hle f hf) (hle g hg))
  · intro x hx η hη
    obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
    obtain ⟨h, ⟨f, hf, g, hg, hfg, rfl⟩, hlt⟩ := lt_biSup_iff.1 (show ENNReal.ofReal x <
      empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) from hω)
    exact ⟨f, h𝓖𝓕 hf, g, h𝓖𝓕 hg, hfg, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).1 hlt⟩

end EmpProc

end EmpiricalProcess
