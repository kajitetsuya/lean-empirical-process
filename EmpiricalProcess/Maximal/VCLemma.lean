/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Basic
import EmpiricalProcess.VC.KFold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Lemma 2.14.22 (Vapnik–Červonenkis)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.4,
Lemma 2.14.22 (p. 343): for a VC-class `𝒞` of sets and `2n ≥ V`, as printed,
`E* ‖𝔾ₙ‖_𝒞 ≤ √(2 log(2 max_{x ∈ 𝒳²ⁿ} Δ₂ₙ(𝒞, x))) ≤ 2 √(2 V(𝒞) (1 + (log n)/V(𝒞)))`.

## Main results

* `sum_sup_abs_rademacher_le`: the finite maximal inequality for Rademacher sums with the sharp
  constant (Problem 2.2.26): for a nonempty finite `V ⊆ ℝⁿ` with `‖v‖ ≤ σ`,
  `E_ε max_{v ∈ V} |∑ εᵢ vᵢ| ≤ σ √(2 log(2 |V|))`.
* `lintegral_empiricalSup_le_sqrt_log_patterns`: the first inequality of Lemma 2.14.22 for a
  countable class of measurable functions with values in `[0, 1]` (not only indicators): if
  for every pair of samples `x, y ∈ 𝒳ⁿ` the vectors `(f(xᵢ) − f(yᵢ))ᵢ`, `f ∈ 𝓕`, take at most
  `N` values, then `E ‖𝔾ₙ‖_𝓕 ≤ √(2 log(2N))`.
* `lintegral_empiricalSup_indicator_le_sqrt_log_trace`: **Lemma 2.14.22**, first inequality:
  for a countable class of measurable sets picking out at most `N` subsets of any set of at most
  `2n` points, `E ‖𝔾ₙ‖_𝒞 ≤ √(2 log(2N))`.
* `lintegral_empiricalSup_indicator_le_vc`: the VC form for `1 ≤ V ≤ 2n` (the book's range),
  `E ‖𝔾ₙ‖_𝒞 ≤ √(2 (log 2 + V log(2 e n / V)))`, and
  `lintegral_empiricalSup_indicator_le_vc_of_le`: the final bound in the reading
  `E ‖𝔾ₙ‖_𝒞 ≤ 2 √(2 V (1 + log(n / V)))`, for `1 ≤ V ≤ 2n` (the book prints
  `1 + (log n)/V`, which its proof does not establish; see below).
* `lintegral_empiricalSup_indicator_le_sqrt_log_two_pow`: the trivial case `Δ₂ₙ ≤ 2²ⁿ`, valid for
  every countable class of measurable sets (non-vacuity of the trace hypothesis).

## Conventions and deviations

* The class is countable (the book: `P`-measurable), so `E*` is an ordinary expectation on
  `(𝒳ⁿ, Pⁿ)`; `‖𝔾ₙ‖_𝒞 = √n ‖ℙₙ − P‖_𝒞`. `V` is any bound on the cardinality of shattered sets
  (the book's `V(𝒞)`, up to its convention on the index of a VC-class).
* The constants are the book's. The book's proof gives
  `log(2 Δ) ≤ log 2 + V log(2e) + V log(n/V)`, which yields `2 √(2 V (1 + log(n/V)))`, the
  reading formalized here; the printed `2 √(2 V (1 + (log n)/V))` is not established by the
  proof. The book's one-line simplification uses `log(n/V) ≥ 0`, i.e. `V ≤ n`; for
  `n < V ≤ 2n` the library uses instead the trivial bound `E ‖𝔾ₙ‖_𝒞 ≤ √n`.
* The number of patterns is bounded through the traces of `𝒞` on the set of the `≤ 2n`
  distinct sample points (`trace`), which is the book's `Δ₂ₙ(𝒞, x)` when the points are
  distinct and at most it otherwise.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

/-! ### The finite maximal inequality for Rademacher sums -/

/-- The moment generating function of a Rademacher sum:
`2⁻ⁿ ∑_{ε ∈ {±1}ⁿ} exp(∑ εᵢ aᵢ) = ∏ᵢ cosh aᵢ`. -/
theorem avg_exp_sum_boolSign (n : ℕ) (a : Fin n → ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool, exp (∑ i, boolSign (e i) * a i) =
      ∏ i, cosh (a i) := by
  have h1 : ∑ e : Fin n → Bool, exp (∑ i, boolSign (e i) * a i) =
      ∏ i, ∑ b : Bool, exp (boolSign b * a i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [exp_sum]
  have h2 : ∀ i, ∑ b : Bool, exp (boolSign b * a i) = 2 * cosh (a i) := fun i => by
    rw [Fintype.sum_bool, boolSign_true, boolSign_false, cosh_eq]
    ring_nf
  rw [h1, Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The sub-Gaussian bound for a Rademacher sum:
`2⁻ⁿ ∑_ε exp(∑ εᵢ aᵢ) ≤ exp(∑ aᵢ² / 2)`. -/
theorem avg_exp_sum_boolSign_le (n : ℕ) (a : Fin n → ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool, exp (∑ i, boolSign (e i) * a i) ≤
      exp ((∑ i, a i ^ 2) / 2) := by
  rw [avg_exp_sum_boolSign, Finset.sum_div, exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (cosh_pos _).le) fun i _ => cosh_le_exp_half_sq _

/-- **The finite maximal inequality for Rademacher sums** with the sharp constant (van der
Vaart and Wellner 2023, Problem 2.2.26, used in the proof of Lemma 2.14.22, p. 343): for a
nonempty finite set `V ⊆ ℝⁿ` with `∑ᵢ vᵢ² ≤ σ²` for `v ∈ V`, `σ > 0`,
`E_ε max_{v ∈ V} |∑ εᵢ vᵢ| ≤ σ √(2 log(2 |V|))`, the expectation being the average over
`ε ∈ {±1}ⁿ`. Proof: `exp(λ E max|Z_v|) ≤ E ∑_v (e^{λ Z_v} + e^{−λ Z_v}) ≤ 2 |V| e^{λ² σ²/2}`
(Jensen for `log` on a finite average) at `λ = √(2 log(2|V|)) / σ`. -/
theorem sum_sup_abs_rademacher_le {n : ℕ} (V : Finset (Fin n → ℝ)) (hV : V.Nonempty) {σ : ℝ}
    (hσ : 0 < σ) (hv : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ σ ^ 2) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool, V.sup' hV (fun v => |∑ i, boolSign (e i) * v i|) ≤
      σ * √(2 * Real.log (2 * V.card)) := by
  set Z : (Fin n → ℝ) → (Fin n → Bool) → ℝ := fun v e => ∑ i, boolSign (e i) * v i with hZ
  set m : (Fin n → Bool) → ℝ := fun e => V.sup' hV (fun v => |Z v e|) with hm
  set L := Real.log (2 * V.card) with hLdef
  have hcard : (1 : ℝ) ≤ V.card := by exact_mod_cast hV.card_pos
  have hL : 0 < L := Real.log_pos (by linarith)
  set r := √(2 * L) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 2 * L := Real.sq_sqrt (by linarith)
  set lam := r / σ with hlam
  have hlam0 : 0 < lam := div_pos hr hσ
  set W : (Fin n → Bool) → ℝ := fun e => ∑ v ∈ V, (exp (lam * Z v e) + exp (-(lam * Z v e)))
    with hW
  have hWpos : ∀ e, 0 < W e := fun e =>
    Finset.sum_pos (fun v _ => by positivity) hV
  -- `λ m(e) ≤ log W(e)`
  have h1 : ∀ e, lam * m e ≤ Real.log (W e) := by
    intro e
    rw [Real.le_log_iff_exp_le (hWpos e)]
    obtain ⟨v, hvV, hve⟩ := Finset.exists_mem_eq_sup' hV (fun v => |Z v e|)
    rw [hm]
    simp only
    rw [hve]
    calc exp (lam * |Z v e|) ≤ exp (lam * Z v e) + exp (-(lam * Z v e)) := by
          rcases abs_cases (Z v e) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; linarith [exp_pos (-(lam * Z v e))]
          · rw [h, mul_neg]; linarith [exp_pos (lam * Z v e)]
      _ ≤ W e := Finset.single_le_sum
          (f := fun v => exp (lam * Z v e) + exp (-(lam * Z v e)))
          (fun _ _ => by positivity) hvV
  -- Jensen for `log` on the uniform average
  set w : ℝ := ((2 : ℝ) ^ n)⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have hwsum : ∑ _e : Fin n → Bool, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, hw]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have h2 : ∑ e : Fin n → Bool, w * Real.log (W e) ≤
      Real.log (∑ e : Fin n → Bool, w * W e) := by
    have := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ)
      (w := fun _ => w) (p := W) (fun _ _ => hw0) hwsum (fun e _ => hWpos e)
    simpa only [smul_eq_mul] using this
  -- the moment generating function
  have h3 : ∑ e : Fin n → Bool, w * W e ≤ 2 * V.card * exp (lam ^ 2 * σ ^ 2 / 2) := by
    have hmgf : ∀ v ∈ V, ∀ μ : ℝ, μ ^ 2 = lam ^ 2 →
        ∑ e : Fin n → Bool, w * exp (μ * Z v e) ≤ exp (lam ^ 2 * σ ^ 2 / 2) := by
      intro v hvV μ hμ
      have h := avg_exp_sum_boolSign_le n (fun i => μ * v i)
      rw [← Finset.mul_sum]
      have he : ∀ e : Fin n → Bool, exp (μ * Z v e) =
          exp (∑ i, boolSign (e i) * (μ * v i)) := fun e => by
        rw [hZ]
        simp only
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [he]
      refine h.trans (exp_le_exp.2 ?_)
      have : ∑ i, (μ * v i) ^ 2 = μ ^ 2 * ∑ i, v i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hμ]
      have := hv v hvV
      have : 0 ≤ lam ^ 2 := sq_nonneg _
      nlinarith
    calc ∑ e : Fin n → Bool, w * W e
        = ∑ v ∈ V, (∑ e : Fin n → Bool, w * exp (lam * Z v e) +
            ∑ e : Fin n → Bool, w * exp ((-lam) * Z v e)) := by
          rw [hW]
          simp only [Finset.mul_sum, mul_add]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by rw [neg_mul]
      _ ≤ ∑ _v ∈ V, (exp (lam ^ 2 * σ ^ 2 / 2) + exp (lam ^ 2 * σ ^ 2 / 2)) :=
          Finset.sum_le_sum fun v hvV => add_le_add (hmgf v hvV lam rfl)
            (hmgf v hvV (-lam) (by ring))
      _ = 2 * V.card * exp (lam ^ 2 * σ ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- combine
  have h4 : lam * (w * ∑ e : Fin n → Bool, m e) ≤ L + lam ^ 2 * σ ^ 2 / 2 := by
    calc lam * (w * ∑ e : Fin n → Bool, m e) = ∑ e : Fin n → Bool, w * (lam * m e) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ e : Fin n → Bool, w * Real.log (W e) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 e) hw0
      _ ≤ Real.log (∑ e : Fin n → Bool, w * W e) := h2
      _ ≤ Real.log (2 * V.card * exp (lam ^ 2 * σ ^ 2 / 2)) :=
          Real.log_le_log (Finset.sum_pos (fun e _ => mul_pos (by positivity) (hWpos e))
            Finset.univ_nonempty) h3
      _ = L + lam ^ 2 * σ ^ 2 / 2 := by
          rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
  have hlamσ : lam ^ 2 * σ ^ 2 = r ^ 2 := by
    rw [hlam, div_pow]; field_simp
  rw [hlamσ, hr2] at h4
  -- `λ A ≤ 2L = r²` with `λ = r/σ` gives `A ≤ σ r`
  have h5 : r * (w * ∑ e : Fin n → Bool, m e) ≤ r * (σ * r) := by
    have : lam * (w * ∑ e : Fin n → Bool, m e) ≤ r ^ 2 := by rw [hr2]; linarith
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ hσ] at this
    nlinarith
  exact le_of_mul_le_mul_left h5 hr

/-! ### Symmetrization with an independent copy -/

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- For a countable class of measurable functions, `diffSup` is measurable on `𝒳ⁿ × 𝒳ⁿ`. -/
theorem measurable_diffSup {𝓕 : Set (𝒳 → ℝ)} (hc : 𝓕.Countable)
    (hm : ∀ f ∈ 𝓕, Measurable f) (n : ℕ) (e : Fin n → Bool) :
    Measurable (diffSup 𝓕 n e) := by
  refine Measurable.biSup _ hc fun f hf => ?_
  refine Measurable.enorm (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ?_))
  exact ((hm f hf).comp ((measurable_pi_apply i).comp measurable_fst)).sub
    ((hm f hf).comp ((measurable_pi_apply i).comp measurable_snd))

/-- The symmetrization step of the proof of Lemma 2.14.22 (p. 343), without the factor `2` of
Lemma 2.3.1: for a countable class of measurable `P`-integrable functions,
`E ‖ℙₙ − P‖_𝓕 ≤ E_{X,Y} E_ε sup_f |n⁻¹ ∑ εᵢ (f(Xᵢ) − f(Yᵢ))|` with `Y` an independent copy of
`X`. -/
theorem lintegral_empiricalSup_le_lintegral_diffSup (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hi : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    ∫⁻ x, empiricalSup P 𝓕 n x ∂(Measure.pi fun _ : Fin n => P) ≤
      ∫⁻ p, ∫⁻ e, diffSup 𝓕 n e p ∂(rademacherMeasure n)
        ∂((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)) := by
  set Pn := Measure.pi fun _ : Fin n => P
  set μ₂ := Pn.prod Pn
  set D := diffSup 𝓕 n (fun _ => true)
  have hD : ∀ e, Measurable (diffSup 𝓕 n e) := measurable_diffSup hc hm n
  have h1 : ∫⁻ x, empiricalSup P 𝓕 n x ∂Pn ≤ ∫⁻ p, D p ∂μ₂ := by
    rw [lintegral_prod _ (hD _).aemeasurable]
    refine lintegral_mono fun x => (empiricalSup_le_outerLIntegral P hm hi x).trans (le_of_eq ?_)
    exact outerLIntegral_of_measurable ((hD _).comp measurable_prodMk_left)
  have h2 : ∀ e, ∫⁻ p, diffSup 𝓕 n e p ∂μ₂ = ∫⁻ p, D p ∂μ₂ := fun e => by
    rw [← diffSup_comp_swapBySign 𝓕 e]
    exact (measurePreserving_swapBySign P e).lintegral_comp (hD _)
  have hρ : ∀ g : (Fin n → Bool) → ℝ≥0∞,
      ∫⁻ e, g e ∂(rademacherMeasure n) = ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ e, g e := fun g => by
    rw [rademacherMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
  have hne : ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ := by simp
  calc ∫⁻ x, empiricalSup P 𝓕 n x ∂Pn ≤ ∫⁻ p, D p ∂μ₂ := h1
    _ = ∫⁻ e, ∫⁻ p, diffSup 𝓕 n e p ∂μ₂ ∂(rademacherMeasure n) := by
        simp_rw [h2]
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ p, ∫⁻ e, diffSup 𝓕 n e p ∂(rademacherMeasure n) ∂μ₂ := by
        simp_rw [hρ]
        rw [lintegral_const_mul' _ _ hne, lintegral_finsetSum _ fun e _ => hD e]

/-! ### The conditional bound at fixed samples -/

omit [MeasurableSpace 𝒳] in
/-- At fixed samples `x, y ∈ 𝒳ⁿ`, for a class with values in `[0, 1]` whose difference vectors
`(f(xᵢ) − f(yᵢ))ᵢ` take at most `N` values:
`E_ε sup_f |n⁻¹ ∑ εᵢ (f(xᵢ) − f(yᵢ))| ≤ n⁻¹ √n √(2 log(2N))` (proof of Lemma 2.14.22, p. 343,
by `sum_sup_abs_rademacher_le` with `σ = √n`). -/
theorem lintegral_diffSup_le_of_encard_le {𝓕 : Set (𝒳 → ℝ)}
    (hb : ∀ f ∈ 𝓕, ∀ z, 0 ≤ f z ∧ f z ≤ 1) {n : ℕ} (hn : 0 < n) {N : ℕ} (x y : Fin n → 𝒳)
    (hN : ((fun f (i : Fin n) => f (x i) - f (y i)) '' 𝓕).encard ≤ N) :
    ∫⁻ e, diffSup 𝓕 n e (x, y) ∂(rademacherMeasure n) ≤
      ENNReal.ofReal ((n : ℝ)⁻¹ * (√(n : ℝ) * √(2 * Real.log (2 * N)))) := by
  set S := (fun f (i : Fin n) => f (x i) - f (y i)) '' 𝓕 with hSdef
  rcases S.eq_empty_or_nonempty with hS | hS
  · have h𝓕 : 𝓕 = ∅ := Set.image_eq_empty.1 hS
    simp [diffSup, h𝓕]
  have hSfin : S.Finite := Set.finite_of_encard_le_coe hN
  obtain ⟨V, hVS⟩ : ∃ V : Finset (Fin n → ℝ), (V : Set (Fin n → ℝ)) = S :=
    ⟨hSfin.toFinset, hSfin.coe_toFinset⟩
  have hmemV : ∀ v, v ∈ V ↔ v ∈ S := fun v => by rw [← Finset.mem_coe, hVS]
  have hVne : V.Nonempty := by rw [← Finset.coe_nonempty, hVS]; exact hS
  have hVN : (V.card : ℝ) ≤ N := by
    have h : (V.card : ℕ∞) ≤ N := by rw [← Set.encard_coe_eq_coe_finsetCard, hVS]; exact hN
    exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ √(n : ℝ) ^ 2 := by
    intro v hvV
    rw [Real.sq_sqrt hn'.le]
    obtain ⟨f, hf, rfl⟩ := (hmemV _).1 hvV
    calc ∑ i, (f (x i) - f (y i)) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hb f hf (x i)
          have h2 := hb f hf (y i)
          nlinarith
      _ = n := by simp
  obtain ⟨m, hm⟩ : ∃ m : (Fin n → Bool) → ℝ,
      m = fun e => V.sup' hVne (fun v => |∑ i, boolSign (e i) * v i|) := ⟨_, rfl⟩
  obtain ⟨v₀, hv₀⟩ := id hVne
  have hm0 : ∀ e, 0 ≤ m e := fun e => by
    have h := Finset.le_sup' (fun v : Fin n → ℝ => |∑ i, boolSign (e i) * v i|) hv₀
    have h0 : 0 ≤ |∑ i, boolSign (e i) * v₀ i| := abs_nonneg _
    rw [hm]
    exact h0.trans h
  have hpt : ∀ e, diffSup 𝓕 n e (x, y) ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * m e) := by
    intro e
    simp only [hm]
    refine iSup₂_le fun f hf => ?_
    have hvV : (fun i => f (x i) - f (y i)) ∈ V := (hmemV _).2 ⟨f, hf, rfl⟩
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 hn')]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun v : Fin n → ℝ => |∑ i, boolSign (e i) * v i|) hvV) (by positivity)
  have hmax := sum_sup_abs_rademacher_le V hVne (Real.sqrt_pos.2 hn') hv
  have hlog : √(2 * Real.log (2 * V.card)) ≤ √(2 * Real.log (2 * N)) := by
    gcongr
  calc ∫⁻ e, diffSup 𝓕 n e (x, y) ∂(rademacherMeasure n)
      ≤ ∫⁻ e, ENNReal.ofReal ((n : ℝ)⁻¹ * m e) ∂(rademacherMeasure n) := lintegral_mono hpt
    _ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool, (n : ℝ)⁻¹ * m e) := by
        rw [rademacherMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun e _ => by have := hm0 e; positivity),
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, mul_left_comm, hm]
        refine mul_le_mul_of_nonneg_left (hmax.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)

/-! ### Lemma 2.14.22 -/

/-- **Lemma 2.14.22**, first inequality, for classes of functions (van der Vaart and Wellner
2023, p. 343, generalized from indicators to functions with values in `[0, 1]`): let `𝓕` be a
countable class of measurable functions `𝒳 → [0, 1]` such that, for all samples
`x, y ∈ 𝒳ⁿ`, the vectors `(f(xᵢ) − f(yᵢ))ᵢ`, `f ∈ 𝓕`, take at most `N` values. Then
`E ‖𝔾ₙ‖_𝓕 ≤ √(2 log(2N))` for `n ≥ 1`, where `‖𝔾ₙ‖_𝓕 = √n ‖ℙₙ − P‖_𝓕` on `(𝒳ⁿ, Pⁿ)`. -/
theorem lintegral_empiricalSup_le_sqrt_log_patterns (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (hc : 𝓕.Countable) (hm : ∀ f ∈ 𝓕, Measurable f)
    (hb : ∀ f ∈ 𝓕, ∀ z, 0 ≤ f z ∧ f z ≤ 1) {n : ℕ} (hn : 0 < n) {N : ℕ}
    (hN : ∀ x y : Fin n → 𝒳, ((fun f (i : Fin n) => f (x i) - f (y i)) '' 𝓕).encard ≤ N) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (√(2 * Real.log (2 * N))) := by
  set Pn := Measure.pi fun _ : Fin n => P
  have hi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    (integrable_const (1 : ℝ)).mono' (hm f hf).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb f hf z).1]; exact (hb f hf z).2)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c := (n : ℝ)⁻¹ * (√(n : ℝ) * √(2 * Real.log (2 * N)))
  calc ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y ∂Pn
      = ENNReal.ofReal (√(n : ℝ)) * ∫⁻ y, empiricalSup P 𝓕 n y ∂Pn :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (√(n : ℝ)) * ∫⁻ _p, ENNReal.ofReal c ∂(Pn.prod Pn) := by
        gcongr
        refine (lintegral_empiricalSup_le_lintegral_diffSup P hc hm hi n).trans
          (lintegral_mono fun p => ?_)
        exact lintegral_diffSup_le_of_encard_le hb hn p.1 p.2 (hN p.1 p.2)
    _ = ENNReal.ofReal (√(2 * Real.log (2 * N))) := by
        rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        have hs : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
        calc √(n : ℝ) * c = (√(n : ℝ) * √(n : ℝ)) * (n : ℝ)⁻¹ * √(2 * Real.log (2 * N)) := by
              ring
          _ = _ := by rw [hs, mul_inv_cancel₀ hn'.ne', one_mul]

omit [MeasurableSpace 𝒳] in
open Classical in
/-- The difference vectors of a class of indicators at samples `x, y ∈ 𝒳ⁿ` are determined by
the trace of `𝒞` on the set of sample points, so there are at most `Δ(𝒞, x, y)` of them. -/
theorem encard_patterns_indicator_le (𝒞 : Set (Set 𝒳)) {n : ℕ} (x y : Fin n → 𝒳) :
    ((fun f (i : Fin n) => f (x i) - f (y i)) ''
        ((fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞)).encard ≤
      (trace 𝒞 (Finset.univ.image x ∪ Finset.univ.image y)).card := by
  classical
  set S := Finset.univ.image x ∪ Finset.univ.image y
  set φ : Finset 𝒳 → (Fin n → ℝ) := fun T i =>
    (if x i ∈ T then 1 else 0) - (if y i ∈ T then 1 else 0)
  have hsub : (fun f (i : Fin n) => f (x i) - f (y i)) ''
      ((fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞) ⊆ ↑((trace 𝒞 S).image φ) := by
    rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨S.filter (· ∈ C), filter_mem_trace hC, ?_⟩)
    funext i
    simp [φ, S, Set.indicator_apply]
  calc _ ≤ (↑((trace 𝒞 S).image φ) : Set (Fin n → ℝ)).encard := Set.encard_le_encard hsub
    _ = ((trace 𝒞 S).image φ).card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (trace 𝒞 S).card := by exact_mod_cast Finset.card_image_le

/-- **Lemma 2.14.22** (Vapnik–Červonenkis; van der Vaart and Wellner 2023, p. 343), first
inequality, for a countable class `𝒞` of measurable sets: if `𝒞` picks out at most `N` subsets
of every set of at most `2n` points, then `E ‖𝔾ₙ‖_𝒞 ≤ √(2 log(2N))` for `n ≥ 1`. With
`N = max_{x ∈ 𝒳²ⁿ} Δ₂ₙ(𝒞, x)` this is the book's bound. -/
theorem lintegral_empiricalSup_indicator_le_sqrt_log_trace (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝒞 : Set (Set 𝒳)} (hc : 𝒞.Countable)
    (hm : ∀ C ∈ 𝒞, MeasurableSet C) {n : ℕ} (hn : 0 < n) {N : ℕ}
    (hN : ∀ S : Finset 𝒳, S.card ≤ 2 * n → (trace 𝒞 S).card ≤ N) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) *
        empiricalSup P ((fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞) n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (√(2 * Real.log (2 * N))) := by
  classical
  refine lintegral_empiricalSup_le_sqrt_log_patterns P (hc.image _) ?_ ?_ hn fun x y => ?_
  · rintro _ ⟨C, hC, rfl⟩
    exact measurable_const.indicator (hm C hC)
  · rintro _ ⟨C, hC, rfl⟩ z
    by_cases hz : z ∈ C <;> simp [hz]
  · have hS : (Finset.univ.image x ∪ Finset.univ.image y).card ≤ 2 * n :=
      calc (Finset.univ.image x ∪ Finset.univ.image y).card
          ≤ (Finset.univ.image x).card + (Finset.univ.image y).card := Finset.card_union_le _ _
        _ ≤ n + n := by
            gcongr <;> exact Finset.card_image_le.trans (by simp)
        _ = 2 * n := by ring
    exact (encard_patterns_indicator_le 𝒞 x y).trans (by exact_mod_cast hN _ hS)

/-- **Lemma 2.14.22** for VC-classes (van der Vaart and Wellner 2023, p. 343), in the form
reached by the book's proof before its last simplification: if `𝒞` is a countable class of
measurable sets shattering no set of more than `V` points, `1 ≤ V ≤ 2n`, then
`E ‖𝔾ₙ‖_𝒞 ≤ √(2 (log 2 + V log(e · 2n / V)))`, through Sauer's lemma (Corollary 2.6.3) and
`∑_{j ≤ V} (2n choose j) ≤ (e · 2n / V)^V` (Problem 2.6.7). -/
theorem lintegral_empiricalSup_indicator_le_vc (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝒞 : Set (Set 𝒳)} (hc : 𝒞.Countable) (hm : ∀ C ∈ 𝒞, MeasurableSet C) {n V : ℕ}
    (hV : ∀ s : Finset 𝒳, Shatters 𝒞 s → s.card ≤ V) (hV1 : 1 ≤ V) (hV2 : V ≤ 2 * n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) *
        empiricalSup P ((fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞) n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (√(2 * (Real.log 2 + V * Real.log (exp 1 * (2 * n) / V)))) := by
  have hn : 0 < n := by omega
  set N := ∑ k ∈ Finset.range (V + 1), (2 * n).choose k with hNdef
  have hN : ∀ S : Finset 𝒳, S.card ≤ 2 * n → (trace 𝒞 S).card ≤ N := fun S hS =>
    (card_trace_le_sum_choose hV).trans
      (Finset.sum_le_sum fun k _ => Nat.choose_le_choose k hS)
  refine (lintegral_empiricalSup_indicator_le_sqrt_log_trace P hc hm hn hN).trans
    (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := by
      rw [hNdef, Finset.sum_range_succ']
      simp
    exact_mod_cast this
  have hsauer := sum_choose_le_exp_mul_div_pow (m := 2 * n) hV1 hV2
  rw [← hNdef] at hsauer
  push_cast at hsauer
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < exp 1 * (2 * n) / V := by positivity
  gcongr
  calc Real.log (2 * N) ≤ Real.log (2 * (exp 1 * (2 * n) / V) ^ V) :=
        Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + V * Real.log (exp 1 * (2 * n) / V) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]

/-- For a class of functions with values in `[0, 1]`, `‖ℙₙ − P‖_𝓕 ≤ 1` at every sample. -/
theorem empiricalSup_le_one_of_unit (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (hm : ∀ f ∈ 𝓕, Measurable f) (hb : ∀ f ∈ 𝓕, ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (n : ℕ) (x : Fin n → 𝒳) : empiricalSup P 𝓕 n x ≤ 1 := by
  refine iSup₂_le fun f hf => ?_
  have hi : Integrable f P :=
    (integrable_const (1 : ℝ)).mono' (hm f hf).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb f hf z).1]; exact (hb f hf z).2)
  have h0 : 0 ≤ ∫ z, f z ∂P := integral_nonneg fun z => (hb f hf z).1
  have h1 : ∫ z, f z ∂P ≤ 1 := by
    calc ∫ z, f z ∂P ≤ ∫ _z, (1 : ℝ) ∂P :=
          integral_mono hi (integrable_const 1) fun z => (hb f hf z).2
      _ = 1 := by simp
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsum : |∑ i, (f (x i) - ∫ z, f z ∂P)| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |f (x i) - ∫ z, f z ∂P| ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => abs_le.2
            ⟨by linarith [(hb f hf (x i)).1], by linarith [(hb f hf (x i)).2]⟩
      _ = n := by simp
  rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by exact_mod_cast hn), mul_one]
  exact hsum

/-- **Lemma 2.14.22** (van der Vaart and Wellner 2023, p. 343), final bound, in the reading
`2 √(2 V (1 + log(n / V)))`: if `𝒞` is a countable class of measurable sets shattering no set
of more than `V` points and `1 ≤ V ≤ 2n` (the book's range `2n ≥ V`), then
`E ‖𝔾ₙ‖_𝒞 ≤ 2 √(2 V (1 + log(n / V)))`. The book prints `2 √(2 V(𝒞) (1 + (log n)/V(𝒞)))`;
its proof only gives `log(2Δ) ≤ log 2 + V log(2e) + V log(n/V)`, which yields the reading
`1 + log(n/V)` formalized here; the printed form is not established by the book's proof.
For `V ≤ n` the bound follows from `lintegral_empiricalSup_indicator_le_vc` with
`log(n/V) ≥ 0` (the book's one-line step); for `n < V ≤ 2n` it follows from the trivial bound
`E ‖𝔾ₙ‖_𝒞 ≤ √n` (`empiricalSup_le_one_of_unit`) and `n < 8 V (1 − log 2)`. -/
theorem lintegral_empiricalSup_indicator_le_vc_of_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝒞 : Set (Set 𝒳)} (hc : 𝒞.Countable) (hm : ∀ C ∈ 𝒞, MeasurableSet C) {n V : ℕ}
    (hV : ∀ s : Finset 𝒳, Shatters 𝒞 s → s.card ≤ V) (hV1 : 1 ≤ V) (hV2 : V ≤ 2 * n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) *
        empiricalSup P ((fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞) n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (2 * √(2 * V * (1 + Real.log (n / V)))) := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set ℓ := Real.log (n / V) with hℓ
  have h4 : 2 * √(2 * V * (1 + ℓ)) = √(2 * (4 * (V * (1 + ℓ)))) := by
    have h : √((2 : ℝ) ^ 2 * (2 * V * (1 + ℓ))) = 2 * √(2 * V * (1 + ℓ)) := by
      rw [Real.sqrt_mul (by norm_num) (2 * V * (1 + ℓ)), Real.sqrt_sq (by norm_num)]
    rw [show 2 * (4 * (V * (1 + ℓ))) = (2 : ℝ) ^ 2 * (2 * V * (1 + ℓ)) by ring, h]
  have hlog2 := Real.log_two_lt_d9
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases le_or_gt V n with hVn | hnV
  · refine (lintegral_empiricalSup_indicator_le_vc P hc hm hV hV1 hV2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hnV : (1 : ℝ) ≤ n / V := by
      rw [le_div_iff₀ hV0, one_mul]; exact_mod_cast hVn
    have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hnV
    have hsplit : Real.log (exp 1 * (2 * n) / V) = 1 + Real.log 2 + ℓ := by
      rw [show exp 1 * (2 * n) / V = exp 1 * (2 * (n / V)) by ring,
        Real.log_mul (exp_pos 1).ne' (by positivity), Real.log_exp,
        Real.log_mul (by norm_num) (by positivity)]
      ring
    have hlog21 : Real.log 2 ≤ 1 := by linarith
    rw [h4, hsplit]
    refine Real.sqrt_le_sqrt ?_
    have hV1' : (1 : ℝ) ≤ V := by exact_mod_cast hV1
    nlinarith [mul_le_mul_of_nonneg_left hlog21 hV0.le, mul_nonneg hV0.le hℓ0,
      mul_nonneg hlog20 (sub_nonneg.2 hV1')]
  · -- the trivial bound `E ‖𝔾ₙ‖_𝒞 ≤ √n`
    have hb : ∀ f ∈ (fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞, ∀ z,
        0 ≤ f z ∧ f z ≤ 1 := by
      rintro _ ⟨C, hC, rfl⟩ z
      by_cases hz : z ∈ C <;> simp [hz]
    have hmi : ∀ f ∈ (fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞, Measurable f := by
      rintro _ ⟨C, hC, rfl⟩
      exact measurable_const.indicator (hm C hC)
    have hhalf : (1 : ℝ) / 2 ≤ n / V := by
      rw [div_le_div_iff₀ (by norm_num) hV0, one_mul]
      exact_mod_cast (show V ≤ n * 2 by omega)
    have hℓ' : -Real.log 2 ≤ ℓ := by
      rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log (by norm_num) hhalf
    have hnV' : (n : ℝ) < V := by exact_mod_cast hnV
    calc ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) *
          empiricalSup P ((fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞) n y
          ∂(Measure.pi fun _ : Fin n => P)
        ≤ ∫⁻ _y, ENNReal.ofReal (√(n : ℝ)) * 1 ∂(Measure.pi fun _ : Fin n => P) :=
          lintegral_mono fun y => by
            gcongr
            exact empiricalSup_le_one_of_unit P hmi hb n y
      _ = ENNReal.ofReal (√(n : ℝ)) := by simp
      _ ≤ _ := by
          rw [h4]
          refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
          nlinarith [mul_le_mul_of_nonneg_left hℓ' hV0.le]

/-- **Lemma 2.14.22** with the trivial bound `Δ₂ₙ ≤ 2²ⁿ` (non-vacuity of the trace hypothesis of
`lintegral_empiricalSup_indicator_le_sqrt_log_trace`): for every countable class `𝒞` of
measurable sets, `E ‖𝔾ₙ‖_𝒞 ≤ √(2 log(2 · 2²ⁿ))`. -/
theorem lintegral_empiricalSup_indicator_le_sqrt_log_two_pow (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝒞 : Set (Set 𝒳)} (hc : 𝒞.Countable)
    (hm : ∀ C ∈ 𝒞, MeasurableSet C) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) *
        empiricalSup P ((fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) '' 𝒞) n y
        ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (√(2 * Real.log (2 * ((2 ^ (2 * n) : ℕ) : ℝ)))) :=
  lintegral_empiricalSup_indicator_le_sqrt_log_trace P hc hm hn fun _ hS =>
    card_trace_le_two_pow.trans (Nat.pow_le_pow_right two_pos hS)

end EmpiricalProcess
