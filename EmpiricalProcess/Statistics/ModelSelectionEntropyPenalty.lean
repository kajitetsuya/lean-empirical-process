/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ModelSelectionMassart

/-!
# Structural risk minimization with the book's VC-entropy penalties

van der Vaart and Wellner (2023), §3.5.2, Example 3.5.13 (printed pp. 484–485), for classes of
indicators: the data-dependent penalty `J(k) = 4 √(log Δₙ(𝓜ₖ, X)/n) + c₁ √(xₖ/(2n))` with the
book's constants `C = 2√(log 2)` and `c₁ = 4.1`, and the deterministic penalty
`J(k) = √(2 log(2 ‖Δ₂ₙ(𝓜ₖ, ·)‖_∞)/n) + √(xₖ/(2n))` (`C = 0`).

For a class `𝒞` of sets and a sample `y = (y₁, …, yₙ)`, `Δₙ(𝒞, y)` (`patternCount`) is the
number of subsets of `{y₁, …, yₙ}` picked out by `𝒞`. The contrasts are the shifted indicators
`m_θ = 1_{A_θ} − 1/2` (`B = 1/2`), and `θ̂` is a penalized selector for the empirical contrast
`ℙₙ m_θ` over countably many countable models `Θₖ` with weights `∑ₖ e^{−xₖ} ≤ 1`.

## Main results

* `sum_sup_rademacher_le`: the one-sided finite maximal inequality for Rademacher sums,
  `E_ε max_{v ∈ V} ∑ εᵢ vᵢ ≤ σ √(2 log |V|)` for a nonempty finite `V ⊆ ℝⁿ` with `‖v‖ ≤ σ`
  (no absolute values, hence `log |V|` in place of `log(2|V|)`).
* `negContrastSupMean_le_two_mul_integral_signedRademacherMean`: one-sided symmetrization,
  `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ) ≤ 2 E E_ε sup_{θ ∈ S} n^{−1/2} ∑ εᵢ m_θ(Xᵢ)` for a countable
  nonempty model of bounded measurable contrasts (the proof of Lemma 2.3.1 without the absolute
  values).
* `negContrastSupMean_le_sqrt_two_mul_integral_log_patternCount`:
  `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ) ≤ √(2 E log Δₙ(𝓜, X))` for shifted indicators.
* `measure_sqrt_mul_entropyPenalty_lt_le`: the penalty
  `J = a √(log Δₙ(𝓜ₖ, X)/n) + c₁ √(xₖ/(2n))` (`entropyPenalty`) satisfies the condition of
  Theorem 3.5.11 whenever `a ≥ 2`, `c₁ ≥ 1 + 2√(2 log 2)` and `C ≥ √(2 log 2)`, assuming the
  lower-tail inequality `PatternEntropyLowerTail` for the empirical VC-entropy (Boucheron, Lugosi
  and Massart (2000)).
* `structural_risk_minimization_entropyPenalty` and
  `structural_risk_minimization_of_patternEntropy`:
  **Example 3.5.13** (data-dependent penalty) with **Theorem 3.5.11**; the latter is the book's
  penalty with `a = 4`, `c₁ = 4.1`, `C = 2√(log 2)`:
  `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + √(2π)(1/2 + 2√(log 2))/√n`.
* `structural_risk_minimization_traceIndicator`: **Example 3.5.13** with the deterministic
  penalty `√(2 log(2 Nₖ)/n) + √(xₖ/(2n))`, where `Nₖ` bounds the number of subsets of any set of
  at most `2n` points picked out by `𝓜ₖ` (the book: `Nₖ = ‖Δ₂ₙ(𝓜ₖ, ·)‖_∞`), through
  Lemma 2.14.22.
* Non-vacuity examples for both penalties, with the complementary half-lines `(−∞, 0]` and
  `(0, ∞)` (`patternCount_pair_compl`).

## Relation to the book

* The book's data-dependent penalty is stated without proof (p. 485, with a reference to
  Massart (2000), Section 2.1.3, for the concentration display). The argument here: one-sided
  symmetrization and the one-sided maximal inequality give
  `E* sup 𝔾ₙ(−m_θ) ≤ √(2 E log Δₙ)`; on the event of the concentration display,
  `E log Δₙ ≤ 2 log Δₙ + 2 (log 2)(xₖ + ξ)`, and the penalty's three terms absorb
  `2√(log Δₙ)`, `2√(2 log 2) √(xₖ/2)` and `√(2 log 2) √(2ξ)`. The book's constants `4`, `4.1`,
  `2√(log 2)` exceed the needed `2`, `1 + 2√(2 log 2) ≈ 3.35`, `√(2 log 2)`. In particular the
  book's penalty is valid also on the event `{Δₙ(𝓜ₖ, X) = 1}`, where it reduces to
  `c₁ √(xₖ/(2n))`.
* The concentration display of p. 485 enters through the hypothesis `PatternEntropyLowerTail`
  (a true statement for every countable class of measurable sets; see its docstring), from
  which `measure_two_mul_log_patternCount_lt_le` derives the display.
* The models are countable and nonempty and the sets measurable (the book: separable processes);
  the penalties are required to be measurable and integrable implicitly in the book's `E J(k)`;
  here they are proved to be.
* For the deterministic penalty the book takes `Nₖ = max_{x ∈ 𝒳²ⁿ} Δ₂ₙ(𝓜ₖ, x)`; here any bound
  `Nₖ` on the number of subsets picked out of a set of at most `2n` points is allowed; the least
  such `Nₖ` is the book's `‖Δ₂ₙ(𝓜ₖ, ·)‖_∞`.
-/

namespace EmpiricalProcess.ModelSelectionEntropyPenalty

open MeasureTheory Set Real
open EmpiricalProcess.ModelSelection EmpiricalProcess.ModelSelectionConcentration
  EmpiricalProcess.ModelSelectionPenalties EmpiricalProcess.ModelSelectionRademacher
  EmpiricalProcess.ModelSelectionMassart
open scoped ENNReal

/-! ### The one-sided finite maximal inequality for Rademacher sums -/

/-- If `λ a ≤ L + λ² s/2` for every `λ > 0`, where `s > 0`, then `a ≤ √(2Ls)`. -/
theorem le_sqrt_of_forall_mul_le {a L s : ℝ} (hs : 0 < s)
    (h : ∀ lam : ℝ, 0 < lam → lam * a ≤ L + lam ^ 2 * s / 2) : a ≤ √(2 * L * s) := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (Real.sqrt_nonneg _)
  set t := a / s with ht
  have hat : a = t * s := by rw [ht]; field_simp
  have h1 := h t (div_pos ha hs)
  rw [hat] at h1 ⊢
  have h2 : t ^ 2 * s ≤ 2 * L := by nlinarith
  have h3 : (t * s) ^ 2 ≤ 2 * L * s := by
    have := mul_le_mul_of_nonneg_right h2 hs.le
    nlinarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

/-- **The one-sided finite maximal inequality for Rademacher sums**: for a nonempty finite set
`V ⊆ ℝⁿ` with `∑ᵢ vᵢ² ≤ σ²` for `v ∈ V`, `σ > 0`,
`E_ε max_{v ∈ V} ∑ εᵢ vᵢ ≤ σ √(2 log |V|)`, the expectation being the average over
`ε ∈ {±1}ⁿ`. Without absolute values the factor `2` inside the logarithm of the two-sided bound
(van der Vaart and Wellner 2023, Problem 2.2.26; `sum_sup_abs_rademacher_le`) is not needed; in
particular the bound is `0` for `|V| = 1`. Proof: `exp(λ E max Z_v) ≤ E ∑_v e^{λ Z_v} ≤
|V| e^{λ² σ²/2}` (Jensen for `log` on a finite average) for every `λ > 0`. -/
theorem sum_sup_rademacher_le {n : ℕ} (V : Finset (Fin n → ℝ)) (hV : V.Nonempty) {σ : ℝ}
    (hσ : 0 < σ) (hv : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ σ ^ 2) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool, V.sup' hV (fun v => ∑ i, boolSign (e i) * v i) ≤
      σ * √(2 * Real.log V.card) := by
  set Z : (Fin n → ℝ) → (Fin n → Bool) → ℝ := fun v e => ∑ i, boolSign (e i) * v i with hZ
  set w : ℝ := ((2 : ℝ) ^ n)⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have hwsum : ∑ _e : Fin n → Bool, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, hw]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hcard : (1 : ℝ) ≤ V.card := by exact_mod_cast hV.card_pos
  have key : ∀ lam : ℝ, 0 < lam → lam * (w * ∑ e : Fin n → Bool, V.sup' hV (fun v => Z v e)) ≤
      Real.log V.card + lam ^ 2 * σ ^ 2 / 2 := by
    intro lam hlam
    set W : (Fin n → Bool) → ℝ := fun e => ∑ v ∈ V, exp (lam * Z v e) with hW
    have hWpos : ∀ e, 0 < W e := fun e => Finset.sum_pos (fun v _ => exp_pos _) hV
    have h1 : ∀ e, lam * V.sup' hV (fun v => Z v e) ≤ Real.log (W e) := by
      intro e
      rw [Real.le_log_iff_exp_le (hWpos e)]
      obtain ⟨v, hvV, hve⟩ := Finset.exists_mem_eq_sup' hV (fun v => Z v e)
      rw [hve]
      exact Finset.single_le_sum (f := fun v => exp (lam * Z v e)) (fun _ _ => (exp_pos _).le)
        hvV
    have h2 : ∑ e : Fin n → Bool, w * Real.log (W e) ≤
        Real.log (∑ e : Fin n → Bool, w * W e) := by
      have := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ)
        (w := fun _ => w) (p := W) (fun _ _ => hw0) hwsum (fun e _ => hWpos e)
      simpa only [smul_eq_mul] using this
    have hmgf : ∀ v ∈ V, ∑ e : Fin n → Bool, w * exp (lam * Z v e) ≤
        exp (lam ^ 2 * σ ^ 2 / 2) := by
      intro v hvV
      have h := avg_exp_sum_boolSign_le n (fun i => lam * v i)
      rw [← Finset.mul_sum]
      have he : ∀ e : Fin n → Bool, exp (lam * Z v e) =
          exp (∑ i, boolSign (e i) * (lam * v i)) := fun e => by
        rw [hZ]
        simp only
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [he]
      refine h.trans (exp_le_exp.2 ?_)
      have : ∑ i, (lam * v i) ^ 2 = lam ^ 2 * ∑ i, v i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      have := hv v hvV
      have : 0 ≤ lam ^ 2 := sq_nonneg _
      nlinarith
    have h3 : ∑ e : Fin n → Bool, w * W e ≤ V.card * exp (lam ^ 2 * σ ^ 2 / 2) := by
      calc ∑ e : Fin n → Bool, w * W e
          = ∑ v ∈ V, ∑ e : Fin n → Bool, w * exp (lam * Z v e) := by
            rw [hW]
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
        _ ≤ ∑ _v ∈ V, exp (lam ^ 2 * σ ^ 2 / 2) := Finset.sum_le_sum hmgf
        _ = V.card * exp (lam ^ 2 * σ ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc lam * (w * ∑ e : Fin n → Bool, V.sup' hV (fun v => Z v e))
        = ∑ e : Fin n → Bool, w * (lam * V.sup' hV (fun v => Z v e)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ e : Fin n → Bool, w * Real.log (W e) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 e) hw0
      _ ≤ Real.log (∑ e : Fin n → Bool, w * W e) := h2
      _ ≤ Real.log (V.card * exp (lam ^ 2 * σ ^ 2 / 2)) :=
          Real.log_le_log (Finset.sum_pos (fun e _ => mul_pos (by positivity) (hWpos e))
            Finset.univ_nonempty) h3
      _ = Real.log V.card + lam ^ 2 * σ ^ 2 / 2 := by
          rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
  have := le_sqrt_of_forall_mul_le (pow_pos hσ 2) key
  calc _ ≤ √(2 * Real.log V.card * σ ^ 2) := this
    _ = σ * √(2 * Real.log V.card) := by
        rw [Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ.le, mul_comm]

/-! ### One-sided symmetrization -/

section Symmetrization

variable {Θ : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `sup_{θ ∈ S} n^{−1/2} ∑ εᵢ m_θ(xᵢ)` at the sample `x` and the signs `e` (no absolute
value). -/
noncomputable def signedRademacherSup (n : ℕ) (S : Set Θ) (m : Θ → 𝒳 → ℝ) (x : Fin n → 𝒳)
    (e : Fin n → Bool) : ℝ :=
  ⨆ θ : S, (√(n : ℝ))⁻¹ * ∑ i, boolSign (e i) * m θ (x i)

/-- The average of `signedRademacherSup` over the signs `e ∈ {±1}ⁿ`:
`E_ε sup_{θ ∈ S} n^{−1/2} ∑ εᵢ m_θ(xᵢ)` at the sample `x`. -/
noncomputable def signedRademacherMean (n : ℕ) (S : Set Θ) (m : Θ → 𝒳 → ℝ) (x : Fin n → 𝒳) :
    ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool, signedRademacherSup n S m x e

/-- `|n^{−1/2} ∑ aᵢ| ≤ √n M` when `|aᵢ| ≤ M`. -/
theorem abs_inv_sqrt_mul_sum_le_of_abs_le {n : ℕ} {a : Fin n → ℝ} {M : ℝ}
    (ha : ∀ i, |a i| ≤ M) : |(√(n : ℝ))⁻¹ * ∑ i, a i| ≤ √(n : ℝ) * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsum : |∑ i, a i| ≤ n * M := by
    calc |∑ i, a i| ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => ha i
      _ = n * M := by simp
  rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
  calc |∑ i, a i| ≤ n * M := hsum
    _ = √(n : ℝ) * (√(n : ℝ) * M) := by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- A supremum over a nonempty index type of reals bounded in absolute value by `c` is bounded
in absolute value by `c`. -/
private theorem abs_iSup_le_of_forall_abs_le {ι : Type*} [Nonempty ι] {g : ι → ℝ} {c : ℝ}
    (h : ∀ i, |g i| ≤ c) : |⨆ i, g i| ≤ c := by
  have hb : BddAbove (range g) := ⟨c, by rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (h i)⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine abs_le.2 ⟨?_, ciSup_le fun i => (le_abs_self _).trans (h i)⟩
  exact (neg_le_of_abs_le (h i₀)).trans (le_ciSup hb i₀)

private theorem integrable_of_abs_le' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {c : ℝ} (h : ∀ a, |f a| ≤ c) :
    Integrable f μ :=
  (integrable_const c).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact h a)

/-- `boolSign (¬b) = −boolSign b`. -/
theorem boolSign_bnot_eq_neg (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

/-- **One-sided symmetrization**: for a countable nonempty model `S` and measurable contrasts
`|m_θ| ≤ B`, `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ) ≤ 2 E E_ε sup_{θ ∈ S} n^{−1/2} ∑ εᵢ m_θ(Xᵢ)`. This is
the proof of Lemma 2.3.1 (van der Vaart and Wellner 2023, p. 172) without absolute values: with
an independent copy `Y` of the sample, `sup_θ (P − ℙₙ) m_θ ≤ E_Y sup_θ (ℙₙ^Y − ℙₙ) m_θ`;
exchanging `Xᵢ` and `Yᵢ` according to the signs does not change the law, and
`sup_θ ∑ εᵢ (m_θ(Yᵢ) − m_θ(Xᵢ)) ≤ sup_θ ∑ εᵢ m_θ(Yᵢ) + sup_θ ∑ (−εᵢ) m_θ(Xᵢ)`, where `−ε` has
the law of `ε`. -/
theorem negContrastSupMean_le_two_mul_integral_signedRademacherMean {P : Measure 𝒳}
    [IsProbabilityMeasure P] {n : ℕ} {S : Set Θ} (hSc : S.Countable) (hS : S.Nonempty)
    {m : Θ → 𝒳 → ℝ} (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ}
    (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B) :
    negContrastSupMean P n S m ≤
      2 * ∫ x, signedRademacherMean n S m x ∂(Measure.pi fun _ : Fin n => P) := by
  classical
  have := hSc.to_subtype
  have : Nonempty S := hS.to_subtype
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set μ₂ := Pn.prod Pn with hμ₂
  set w : ℝ := ((2 : ℝ) ^ n)⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have hwsum : ∑ _e : Fin n → Bool, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, hw]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hmi : ∀ θ ∈ S, Integrable (m θ) P := fun θ hθ =>
    integrable_of_abs_le' (hm θ hθ) (hmB θ hθ)
  have hPB : ∀ θ ∈ S, |∫ z, m θ z ∂P| ≤ B := fun θ hθ =>
    abs_integral_le_of_forall_abs_le (hmB θ hθ)
  -- the processes
  set T' : (Fin n → 𝒳) → ℝ := fun x =>
    ⨆ θ : S, (√(n : ℝ))⁻¹ * ∑ i, (∫ z, m θ z ∂P - m θ (x i)) with hT'
  set D : (Fin n → 𝒳) × (Fin n → 𝒳) → ℝ := fun p =>
    ⨆ θ : S, (√(n : ℝ))⁻¹ * ∑ i, (m θ (p.2 i) - m θ (p.1 i)) with hD
  set De : (Fin n → Bool) → (Fin n → 𝒳) × (Fin n → 𝒳) → ℝ := fun e p =>
    ⨆ θ : S, (√(n : ℝ))⁻¹ * ∑ i, boolSign (e i) * (m θ (p.2 i) - m θ (p.1 i)) with hDe
  set R := signedRademacherSup n S m with hR
  set M := signedRademacherMean n S m with hM
  -- measurability
  have hT'm : Measurable T' := by
    refine Measurable.iSup fun θ => measurable_const.mul (Finset.measurable_sum Finset.univ
      (f := fun i (x : Fin n → 𝒳) => ∫ z, m θ z ∂P - m θ (x i)) fun i _ => ?_)
    exact measurable_const.sub ((hm θ θ.2).comp (measurable_pi_apply i))
  have hDem : ∀ e, Measurable (De e) := fun e => by
    refine Measurable.iSup fun θ => measurable_const.mul (Finset.measurable_sum Finset.univ
      (f := fun i (p : (Fin n → 𝒳) × (Fin n → 𝒳)) => boolSign (e i) * (m θ (p.2 i) - m θ (p.1 i))) fun i _ => ?_)
    exact measurable_const.mul
      (((hm θ θ.2).comp ((measurable_pi_apply i).comp measurable_snd)).sub
        ((hm θ θ.2).comp ((measurable_pi_apply i).comp measurable_fst)))
  have hDm : Measurable D := by
    refine Measurable.iSup fun θ => measurable_const.mul (Finset.measurable_sum Finset.univ
      (f := fun i (p : (Fin n → 𝒳) × (Fin n → 𝒳)) => m θ (p.2 i) - m θ (p.1 i)) fun i _ => ?_)
    exact ((hm θ θ.2).comp ((measurable_pi_apply i).comp measurable_snd)).sub
      ((hm θ θ.2).comp ((measurable_pi_apply i).comp measurable_fst))
  have hRm : ∀ e, Measurable fun x => R x e := fun e => by
    refine Measurable.iSup fun θ => measurable_const.mul (Finset.measurable_sum Finset.univ
      (f := fun i (x : Fin n → 𝒳) => boolSign (e i) * m θ (x i)) fun i _ => ?_)
    exact measurable_const.mul ((hm θ θ.2).comp (measurable_pi_apply i))
  -- bounds
  have hT'b : ∀ x, |T' x| ≤ √(n : ℝ) * (2 * B) := fun x =>
    abs_iSup_le_of_forall_abs_le fun θ => abs_inv_sqrt_mul_sum_le_of_abs_le fun i =>
      (abs_sub _ _).trans (by linarith [hPB θ θ.2, hmB θ θ.2 (x i)])
  have hDb : ∀ p, |D p| ≤ √(n : ℝ) * (2 * B) := fun p =>
    abs_iSup_le_of_forall_abs_le fun θ => abs_inv_sqrt_mul_sum_le_of_abs_le fun i =>
      (abs_sub _ _).trans (by linarith [hmB θ θ.2 (p.1 i), hmB θ θ.2 (p.2 i)])
  have hDeb : ∀ e p, |De e p| ≤ √(n : ℝ) * (2 * B) := fun e p =>
    abs_iSup_le_of_forall_abs_le fun θ => abs_inv_sqrt_mul_sum_le_of_abs_le fun i => by
      rw [abs_mul, abs_boolSign, one_mul]
      exact (abs_sub _ _).trans (by linarith [hmB θ θ.2 (p.1 i), hmB θ θ.2 (p.2 i)])
  have hRb : ∀ x e, |R x e| ≤ √(n : ℝ) * B := fun x e =>
    abs_iSup_le_of_forall_abs_le fun θ => abs_inv_sqrt_mul_sum_le_of_abs_le fun i => by
      rw [abs_mul, abs_boolSign, one_mul]
      exact hmB θ θ.2 (x i)
  have hRi : ∀ e, Integrable (fun x => R x e) Pn := fun e =>
    integrable_of_abs_le' (hRm e) (fun x => hRb x e)
  have hMi : Integrable M Pn :=
    (integrable_finsetSum _ fun e _ => hRi e).const_mul w
  have hDi : Integrable D μ₂ := integrable_of_abs_le' hDm hDb
  have hDei : ∀ e, Integrable (De e) μ₂ := fun e => integrable_of_abs_le' (hDem e) (hDeb e)
  -- Step 1: `E* sup 𝔾ₙ(−m_θ) ≤ E T'`
  have h1 : negContrastSupMean P n S m ≤ ∫ x, T' x ∂Pn := by
    have hneg : ∀ θ ∈ S, ∀ x : Fin n → 𝒳, empProc P (fun z => -m θ z) x =
        (√(n : ℝ))⁻¹ * ∑ i, (∫ z, m θ z ∂P - m θ (x i)) := fun θ _ x => by
      simp only [empProc, integral_neg]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hbdd : ∀ x : Fin n → 𝒳, BddAbove (range fun θ : S =>
        (√(n : ℝ))⁻¹ * ∑ i, (∫ z, m θ z ∂P - m θ (x i))) := fun x =>
      ⟨√(n : ℝ) * (2 * B), by
        rintro _ ⟨θ, rfl⟩
        exact (le_abs_self _).trans (abs_inv_sqrt_mul_sum_le_of_abs_le fun i =>
          (abs_sub _ _).trans (by linarith [hPB θ θ.2, hmB θ θ.2 (x i)]))⟩
    have : Nonempty ((fun θ x => -m θ x) '' S) := ⟨⟨_, mem_image_of_mem _ hS.some_mem⟩⟩
    refine outerExp_le_integral ⟨√(n : ℝ) * (2 * B), fun x : Fin n → 𝒳 => ?_⟩ hT'm
      (integrable_of_abs_le' hT'm hT'b) fun x : Fin n → 𝒳 => ?_
    · refine abs_iSup_le_of_forall_abs_le fun g => ?_
      obtain ⟨g, θ, hθ, rfl⟩ := g
      rw [hneg θ hθ x]
      exact abs_inv_sqrt_mul_sum_le_of_abs_le fun i =>
        (abs_sub _ _).trans (by linarith [hPB θ hθ, hmB θ hθ (x i)])
    · refine ciSup_le fun g => ?_
      obtain ⟨g, θ, hθ, rfl⟩ := g
      show empProc P (fun z => -m θ z) x ≤ T' x
      rw [hneg θ hθ x]
      exact le_ciSup (hbdd x) ⟨θ, hθ⟩
  -- Step 2: `T'(x) ≤ E_Y D(x, Y)`
  have h2 : ∀ x, T' x ≤ ∫ y, D (x, y) ∂Pn := by
    intro x
    have hDx : Integrable (fun y => D (x, y)) Pn :=
      integrable_of_abs_le' (hDm.comp measurable_prodMk_left) fun y => hDb _
    refine ciSup_le fun θ => ?_
    have hint : ∀ i, Integrable (fun y : Fin n → 𝒳 => m θ (y i)) Pn := fun i =>
      ((measurePreserving_eval (μ := fun _ : Fin n => P) i).integrable_comp
        (hm θ θ.2).aestronglyMeasurable).2 (hmi θ θ.2)
    have heval : ∀ i, ∫ y, m θ (y i) ∂Pn = ∫ z, m θ z ∂P := fun i => by
      rw [← (measurePreserving_eval (μ := fun _ : Fin n => P) i).map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable
        (hm θ θ.2).aestronglyMeasurable).symm
    have hti : Integrable (fun y : Fin n → 𝒳 =>
        (√(n : ℝ))⁻¹ * ∑ i, (m θ (y i) - m θ (x i))) Pn :=
      (integrable_finsetSum _ fun i _ => (hint i).sub (integrable_const _)).const_mul _
    have heq : (√(n : ℝ))⁻¹ * ∑ i, (∫ z, m θ z ∂P - m θ (x i)) =
        ∫ y, (√(n : ℝ))⁻¹ * ∑ i, (m θ (y i) - m θ (x i)) ∂Pn := by
      have hti' : ∀ i, Integrable (fun y : Fin n → 𝒳 => m θ (y i) - m θ (x i)) Pn := fun i =>
        (hint i).sub (integrable_const _)
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hti' i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub (hint i) (integrable_const _), integral_const, heval i]
      simp
    rw [heq]
    refine integral_mono hti hDx fun y => ?_
    have hbdd : BddAbove (range fun θ : S =>
        (√(n : ℝ))⁻¹ * ∑ i, (m θ ((x, y).2 i) - m θ ((x, y).1 i))) :=
      ⟨√(n : ℝ) * (2 * B), by
        rintro _ ⟨θ', rfl⟩
        exact (le_abs_self _).trans (abs_inv_sqrt_mul_sum_le_of_abs_le fun i =>
          (abs_sub _ _).trans (by linarith [hmB θ' θ'.2 (x i), hmB θ' θ'.2 (y i)]))⟩
    exact le_ciSup hbdd θ
  have h3 : ∫ x, T' x ∂Pn ≤ ∫ p, D p ∂μ₂ := by
    rw [integral_prod D hDi]
    exact integral_mono (integrable_of_abs_le' hT'm hT'b) hDi.integral_prod_left h2
  -- Step 3: exchanging coordinates according to the signs
  have hcomp : ∀ e, D ∘ swapBySign e = De e := fun e => by
    funext p
    simp only [Function.comp_apply, hD, hDe, swapBySign]
    refine iSup_congr fun θ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : e i <;> simp [h, boolSign]
  have h4 : ∀ e, ∫ p, D p ∂μ₂ = ∫ p, De e p ∂μ₂ := fun e => by
    have hmp : MeasurePreserving (swapBySign e) μ₂ μ₂ := measurePreserving_swapBySign P e
    rw [← hcomp e]
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hDm.aestronglyMeasurable)
  have h5 : ∫ p, D p ∂μ₂ = ∫ p, w * ∑ e : Fin n → Bool, De e p ∂μ₂ := by
    rw [integral_const_mul, integral_finsetSum _ fun e _ => hDei e]
    calc ∫ p, D p ∂μ₂ = ∑ _e : Fin n → Bool, w * ∫ p, D p ∂μ₂ := by
          rw [← Finset.sum_mul, hwsum, one_mul]
      _ = ∑ e : Fin n → Bool, w * ∫ p, De e p ∂μ₂ :=
          Finset.sum_congr rfl fun e _ => by rw [h4 e]
      _ = _ := by rw [Finset.mul_sum]
  -- Step 4: separating the two samples
  have h6 : ∀ e p, De e p ≤ R p.2 e + R p.1 (fun i => !(e i)) := by
    intro e p
    refine ciSup_le fun θ => ?_
    have hb1 : BddAbove (range fun θ : S =>
        (√(n : ℝ))⁻¹ * ∑ i, boolSign (e i) * m θ (p.2 i)) :=
      ⟨√(n : ℝ) * B, by
        rintro _ ⟨θ', rfl⟩
        exact (le_abs_self _).trans (abs_inv_sqrt_mul_sum_le_of_abs_le fun i => by
          rw [abs_mul, abs_boolSign, one_mul]; exact hmB θ' θ'.2 _)⟩
    have hb2 : BddAbove (range fun θ : S =>
        (√(n : ℝ))⁻¹ * ∑ i, boolSign (!(e i)) * m θ (p.1 i)) :=
      ⟨√(n : ℝ) * B, by
        rintro _ ⟨θ', rfl⟩
        exact (le_abs_self _).trans (abs_inv_sqrt_mul_sum_le_of_abs_le fun i => by
          rw [abs_mul, abs_boolSign, one_mul]; exact hmB θ' θ'.2 _)⟩
    have hsplit : (√(n : ℝ))⁻¹ * ∑ i, boolSign (e i) * (m θ (p.2 i) - m θ (p.1 i)) =
        (√(n : ℝ))⁻¹ * ∑ i, boolSign (e i) * m θ (p.2 i) +
          (√(n : ℝ))⁻¹ * ∑ i, boolSign (!(e i)) * m θ (p.1 i) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [boolSign_bnot_eq_neg]; ring
    rw [hsplit]
    exact add_le_add (le_ciSup hb1 θ) (le_ciSup hb2 θ)
  have hnot : ∀ x, ∑ e : Fin n → Bool, R x (fun i => !(e i)) = ∑ e : Fin n → Bool, R x e := by
    intro x
    exact Fintype.sum_equiv (Function.Involutive.toPerm (fun e : Fin n → Bool => fun i => !(e i))
      fun e => by funext i; simp) _ _ fun e => rfl
  have h7 : ∀ p, w * ∑ e : Fin n → Bool, De e p ≤ M p.2 + M p.1 := by
    intro p
    have := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h6 e p
    rw [Finset.sum_add_distrib, hnot] at this
    calc w * ∑ e : Fin n → Bool, De e p
        ≤ w * (∑ e : Fin n → Bool, R p.2 e + ∑ e : Fin n → Bool, R p.1 e) :=
          mul_le_mul_of_nonneg_left this hw0
      _ = M p.2 + M p.1 := by rw [hM, mul_add]; rfl
  have h8 : ∫ p, w * ∑ e : Fin n → Bool, De e p ∂μ₂ ≤ ∫ p, (M p.2 + M p.1) ∂μ₂ :=
    integral_mono ((integrable_finsetSum _ fun e _ => hDei e).const_mul w)
      ((hMi.comp_snd Pn).add (hMi.comp_fst Pn)) h7
  have h9 : ∫ p, (M p.2 + M p.1) ∂μ₂ = 2 * ∫ x, M x ∂Pn := by
    rw [integral_add (hMi.comp_snd Pn) (hMi.comp_fst Pn), integral_fun_snd, integral_fun_fst]
    simp only [probReal_univ, one_smul]
    ring
  calc negContrastSupMean P n S m ≤ ∫ x, T' x ∂Pn := h1
    _ ≤ ∫ p, D p ∂μ₂ := h3
    _ = ∫ p, w * ∑ e : Fin n → Bool, De e p ∂μ₂ := h5
    _ ≤ ∫ p, (M p.2 + M p.1) ∂μ₂ := h8
    _ = 2 * ∫ x, M x ∂Pn := h9

end Symmetrization

/-! ### The mean through the empirical VC-entropy -/

section Mean

variable {Θ : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
open Classical in
/-- At a fixed sample `y`, `E_ε sup_{θ ∈ S} n^{−1/2} ∑ εᵢ m_θ(yᵢ) ≤ (1/2) √(2 log Δₙ(𝓜, y))`
for the shifted indicators `m_θ = 1_{A_θ} − 1/2`, `θ ∈ S` nonempty, `𝓜 = {A_θ : θ ∈ S}`: the
vectors `(m_θ(yᵢ)/√n)ᵢ` take at most `Δₙ(𝓜, y)` values and have Euclidean norm `1/2`
(`sum_sup_rademacher_le`). -/
theorem signedRademacherMean_indicator_le {S : Set Θ} (hS : S.Nonempty) (A : Θ → Set 𝒳)
    {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) :
    signedRademacherMean n S (fun θ z => (A θ).indicator 1 z - 1 / 2) y ≤
      1 / 2 * √(2 * Real.log (patternCount (A '' S) y)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set F := Finset.univ.filter fun p : Fin n → Bool => ∃ C ∈ A '' S, ∀ i, (y i ∈ C ↔ p i = true)
    with hF
  set φ : (Fin n → Bool) → (Fin n → ℝ) :=
    fun p i => (√(n : ℝ))⁻¹ * (if p i then 1 / 2 else -1 / 2) with hφ
  set V := F.image φ with hV
  obtain ⟨θ₀, hθ₀⟩ := hS
  have hpat : ∀ θ ∈ S, φ (fun i => decide (y i ∈ A θ)) ∈ V := fun θ hθ =>
    Finset.mem_image_of_mem φ (mem_filter_pattern (𝒞 := A '' S) (C := A θ) ⟨θ, hθ, rfl⟩ y)
  have hVne : V.Nonempty := ⟨φ (fun i => decide (y i ∈ A θ₀)), hpat θ₀ hθ₀⟩
  have hv : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    intro v hvV
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hvV
    have h1 : ∀ i, (φ p i) ^ 2 = (n : ℝ)⁻¹ * (1 / 4) := fun i => by
      simp only [hφ, mul_pow, inv_pow, Real.sq_sqrt hn'.le]
      split_ifs <;> norm_num
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  have hcard : (V.card : ℝ) ≤ patternCount (A '' S) y := by
    have := Finset.card_image_le (s := F) (f := φ)
    exact_mod_cast this
  have hpt : ∀ e, signedRademacherSup n S (fun θ z => (A θ).indicator 1 z - 1 / 2) y e ≤
      V.sup' hVne (fun v => ∑ i, boolSign (e i) * v i) := by
    intro e
    have : Nonempty S := ⟨⟨θ₀, hθ₀⟩⟩
    unfold signedRademacherSup
    refine ciSup_le fun θ => ?_
    have heq : (√(n : ℝ))⁻¹ * ∑ i, boolSign (e i) * ((A θ).indicator 1 (y i) - 1 / 2) =
        ∑ i, boolSign (e i) * φ (fun i => decide (y i ∈ A θ)) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hφ]
      by_cases h : y i ∈ A θ
      · simp only [h, Set.indicator_of_mem, Pi.one_apply, decide_true, ite_true]; ring
      · simp only [h, not_false_eq_true, Set.indicator_of_notMem, decide_false]; norm_num; ring
    rw [heq]
    exact Finset.le_sup' (s := V) (b := φ (fun i => decide (y i ∈ A θ)))
      (fun v => ∑ i, boolSign (e i) * v i) (hpat θ θ.2)
  unfold signedRademacherMean
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ e, signedRademacherSup n S
        (fun θ z => (A θ).indicator 1 z - 1 / 2) y e
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool,
          V.sup' hVne (fun v => ∑ i, boolSign (e i) * v i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hpt e) (by positivity)
    _ ≤ 1 / 2 * √(2 * Real.log V.card) :=
        sum_sup_rademacher_le V hVne (by norm_num) hv
    _ ≤ 1 / 2 * √(2 * Real.log (patternCount (A '' S) y)) := by
        have hV1 : (1 : ℝ) ≤ V.card := by exact_mod_cast hVne.card_pos
        gcongr

/-- **The mean through the empirical VC-entropy, one-sided** (Example 3.5.13, p. 485): for a
countable nonempty model `S` and measurable sets `A_θ`, with `m_θ = 1_{A_θ} − 1/2`,
`E* sup_{θ ∈ S} 𝔾ₙ(−m_θ) ≤ √(2 E log Δₙ(𝓜, X))`, `𝓜 = {A_θ : θ ∈ S}`. This sharpens
`negContrastSupMean_le_sqrt_log_patternCount` (which has `2 log 2 + 2 E log Δₙ` under the
root): in particular the mean vanishes when `Δₙ(𝓜, X) = 1` almost surely. -/
theorem negContrastSupMean_le_sqrt_two_mul_integral_log_patternCount (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {S : Set Θ} (hSc : S.Countable)
    (hS : S.Nonempty) (A : Θ → Set 𝒳) (hA : ∀ θ ∈ S, MeasurableSet (A θ)) :
    negContrastSupMean P n S (fun θ z => (A θ).indicator 1 z - 1 / 2) ≤
      √(2 * ∫ y, Real.log (patternCount (A '' S) y) ∂(Measure.pi fun _ : Fin n => P)) := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set m : Θ → 𝒳 → ℝ := fun θ z => (A θ).indicator 1 z - 1 / 2 with hmdef
  have h𝒞c : (A '' S).Countable := hSc.image A
  have h𝒞m : ∀ C ∈ A '' S, MeasurableSet C := by rintro _ ⟨θ, hθ, rfl⟩; exact hA θ hθ
  have hm : ∀ θ ∈ S, Measurable (m θ) := fun θ hθ =>
    (measurable_const.indicator (hA θ hθ)).sub measurable_const
  have hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ 1 / 2 := fun θ _ z => by
    by_cases h : z ∈ A θ <;> norm_num [hmdef, h, abs_of_nonneg, abs_of_nonpos]
  have h1 := negContrastSupMean_le_two_mul_integral_signedRademacherMean (P := P) (n := n) hSc
    hS hm hmB
  set M := signedRademacherMean n S m with hM
  set G : (Fin n → 𝒳) → ℝ := fun y => 2 * Real.log (patternCount (A '' S) y) with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y =>
    mul_nonneg zero_le_two (Real.log_natCast_nonneg _)
  have hLi : Integrable (fun y => Real.log (patternCount (A '' S) y)) Pn :=
    integrable_log_patternCount P h𝒞c h𝒞m n
  have hGi : Integrable G Pn := hLi.const_mul 2
  have hGm : Measurable G := measurable_const.mul (measurable_patternCount h𝒞c h𝒞m n).log
  have hsGi : Integrable (fun y => √(G y)) Pn := by
    refine (hGi.add (integrable_const 1)).mono'
      (Real.continuous_sqrt.measurable.comp hGm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    show √(G y) ≤ G y + 1
    have := hG0 y
    nlinarith [Real.sq_sqrt this, sq_nonneg (√(G y) - 1)]
  have hRm : ∀ e, Measurable fun x => signedRademacherSup n S m x e := fun e => by
    have := hSc.to_subtype
    refine Measurable.iSup fun θ => measurable_const.mul (Finset.measurable_sum Finset.univ
      (f := fun i (x : Fin n → 𝒳) => boolSign (e i) * m θ (x i)) fun i _ => ?_)
    exact measurable_const.mul ((hm θ θ.2).comp (measurable_pi_apply i))
  have hMm : Measurable M := measurable_const.mul (Finset.measurable_sum Finset.univ fun e _ => hRm e)
  have hpt : ∀ y, M y ≤ 1 / 2 * √(G y) := fun y =>
    signedRademacherMean_indicator_le ⟨_, hS.some_mem⟩ A hn y
  have hMlow : ∀ y, -(√(n : ℝ) * (1 / 2)) ≤ M y := by
    intro y
    have : Nonempty S := hS.to_subtype
    have hR : ∀ e, -(√(n : ℝ) * (1 / 2)) ≤ signedRademacherSup n S m y e := fun e =>
      (neg_le_of_abs_le (abs_iSup_le_of_forall_abs_le fun θ =>
        abs_inv_sqrt_mul_sum_le_of_abs_le fun i => by
          rw [abs_mul, abs_boolSign, one_mul]; exact hmB θ θ.2 (y i)))
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Fin n → Bool))) => hR e
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hM, signedRademacherMean]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    calc -(√(n : ℝ) * (1 / 2)) = ((2 : ℝ) ^ n)⁻¹ * (((2 ^ n : ℕ) : ℝ) * -(√(n : ℝ) * (1 / 2))) := by
          push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hMi : Integrable M Pn := by
    refine (hsGi.add (integrable_const (√(n : ℝ) * (1 / 2)))).mono' hMm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    show |M y| ≤ √(G y) + √(n : ℝ) * (1 / 2)
    rw [abs_le]
    have := hpt y
    have := hMlow y
    have : 0 ≤ √(G y) := Real.sqrt_nonneg _
    constructor <;> nlinarith
  have hJ : ∫ y, √(G y) ∂Pn ≤ √(∫ y, G y ∂Pn) :=
    Real.strictConcaveOn_sqrt.concaveOn.le_map_integral (Real.continuous_sqrt.continuousOn)
      isClosed_Ici (Filter.Eventually.of_forall fun y => hG0 y) hGi hsGi
  have hGint : ∫ y, G y ∂Pn = 2 * ∫ y, Real.log (patternCount (A '' S) y) ∂Pn := by
    rw [hG, integral_const_mul]
  calc negContrastSupMean P n S m ≤ 2 * ∫ y, M y ∂Pn := h1
    _ ≤ 2 * ∫ y, 1 / 2 * √(G y) ∂Pn :=
        mul_le_mul_of_nonneg_left (integral_mono hMi (hsGi.const_mul _) hpt) (by norm_num)
    _ = ∫ y, √(G y) ∂Pn := by rw [integral_const_mul]; ring
    _ ≤ _ := hJ.trans (le_of_eq (by rw [hGint]))

end Mean

/-! ### The book's data-dependent penalty -/

section Penalty

variable {Θ : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem sqrt_mul_sqrt_div' {n : ℕ} (hn : 0 < n) (a : ℝ) :
    √(n : ℝ) * √(a / n) = √a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_mul hn'.le, mul_div_cancel₀ _ hn'.ne']

/-- The data-dependent penalty of Example 3.5.13 (p. 485) with free constants:
`J = a √(log Δₙ(𝒞, y)/n) + c₁ √(x/(2n))`. The book's choice is `a = 4`, `c₁ = 4.1`. -/
noncomputable def entropyPenalty (𝒞 : Set (Set 𝒳)) {n : ℕ} (a c₁ x : ℝ) (y : Fin n → 𝒳) : ℝ :=
  a * √(Real.log (patternCount 𝒞 y) / n) + c₁ * √(x / (2 * n))

/-- **Example 3.5.13** (p. 485): the data-dependent penalty
`J = a √(log Δₙ(𝓜, X)/n) + c₁ √(x/(2n))` satisfies the condition of Theorem 3.5.11 whenever
`a ≥ 2`, `c₁ ≥ 1 + 2√(2 log 2)` and `C ≥ √(2 log 2)`: for a countable nonempty model `S`,
measurable sets `A_θ`, `m_θ = 1_{A_θ} − 1/2` (`B = 1/2`), `x ≥ 0` and `ξ ≥ 0`, under
`PatternEntropyLowerTail` for `𝓜 = {A_θ : θ ∈ S}`,
`P(√n J < E* sup_S 𝔾ₙ(−m_θ) + (1/2)√(2x) − C √(2ξ)) ≤ e^{−x−ξ}`. -/
theorem measure_sqrt_mul_entropyPenalty_lt_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {S : Set Θ} (hSc : S.Countable) (hS : S.Nonempty) (A : Θ → Set 𝒳)
    (hA : ∀ θ ∈ S, MeasurableSet (A θ)) (hT : PatternEntropyLowerTail P n (A '' S))
    {a c₁ C : ℝ} (ha : 2 ≤ a) (hc₁ : 1 + 2 * √(2 * Real.log 2) ≤ c₁)
    (hC : √(2 * Real.log 2) ≤ C) {x ξ : ℝ} (hx : 0 ≤ x) (hξ : 0 ≤ ξ) :
    (Measure.pi fun _ : Fin n => P)
      {y | √(n : ℝ) * entropyPenalty (A '' S) a c₁ x y <
        negContrastSupMean P n S (fun θ z => (A θ).indicator 1 z - 1 / 2) + 1 / 2 * √(2 * x) -
          C * √(2 * ξ)} ≤ ENNReal.ofReal (exp (-(x + ξ))) := by
  set Pn := Measure.pi fun _ : Fin n => P
  set L := ∫ y, Real.log (patternCount (A '' S) y) ∂Pn with hL
  have hM := negContrastSupMean_le_sqrt_two_mul_integral_log_patternCount P hn hSc hS A hA
  refine (measure_mono fun y hy => ?_).trans
    (measure_two_mul_log_patternCount_lt_le hT (ξ := x + ξ) (by linarith))
  simp only [mem_ofPred_eq] at hy ⊢
  by_contra hcon
  push Not at hcon
  set ℓ := Real.log (patternCount (A '' S) y) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJ : √(n : ℝ) * entropyPenalty (A '' S) a c₁ x y = a * √ℓ + c₁ * √(x / 2) := by
    rw [entropyPenalty, mul_add, ← mul_assoc, mul_comm (√(n : ℝ)) a, mul_assoc,
      ← mul_assoc (√(n : ℝ)) c₁, mul_comm (√(n : ℝ)) c₁, mul_assoc,
      show x / (2 * n) = (x / 2) / n by ring, sqrt_mul_sqrt_div' hn, sqrt_mul_sqrt_div' hn]
  -- the mean, on the complement of the exceptional event
  have hM' : negContrastSupMean P n S (fun θ z => (A θ).indicator 1 z - 1 / 2) ≤
      2 * √ℓ + √(4 * Real.log 2 * x) + √(4 * Real.log 2 * ξ) := by
    refine hM.trans ?_
    have h1 : 2 * L ≤ 4 * ℓ + 4 * Real.log 2 * x + 4 * Real.log 2 * ξ := by nlinarith
    have h4 : √(4 * ℓ) = 2 * √ℓ := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    calc √(2 * L) ≤ √(4 * ℓ + 4 * Real.log 2 * x + 4 * Real.log 2 * ξ) :=
          Real.sqrt_le_sqrt h1
      _ ≤ √(4 * ℓ + 4 * Real.log 2 * x) + √(4 * Real.log 2 * ξ) :=
          sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
      _ ≤ √(4 * ℓ) + √(4 * Real.log 2 * x) + √(4 * Real.log 2 * ξ) := by
          gcongr
          exact sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
      _ = _ := by rw [h4]
  have hx2 : √(4 * Real.log 2 * x) = 2 * √(2 * Real.log 2) * √(x / 2) := by
    have : (2 * √(2 * Real.log 2) * √(x / 2)) ^ 2 = 4 * Real.log 2 * x := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [← this, Real.sqrt_sq (by positivity)]
  have hξ2 : √(4 * Real.log 2 * ξ) = √(2 * Real.log 2) * √(2 * ξ) := by
    have : (√(2 * Real.log 2) * √(2 * ξ)) ^ 2 = 4 * Real.log 2 * ξ := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [← this, Real.sqrt_sq (by positivity)]
  have hx3 : 1 / 2 * √(2 * x) = √(x / 2) := by
    rw [show 2 * x = 2 ^ 2 * (x / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  rw [hJ, hx3] at hy
  rw [hx2, hξ2] at hM'
  have hsl : 0 ≤ √ℓ := Real.sqrt_nonneg _
  have hsx : 0 ≤ √(x / 2) := Real.sqrt_nonneg _
  have hsξ : 0 ≤ √(2 * ξ) := Real.sqrt_nonneg _
  have e1 : 2 * √ℓ ≤ a * √ℓ := mul_le_mul_of_nonneg_right ha hsl
  have e2 : (1 + 2 * √(2 * Real.log 2)) * √(x / 2) ≤ c₁ * √(x / 2) :=
    mul_le_mul_of_nonneg_right hc₁ hsx
  have e3 : √(2 * Real.log 2) * √(2 * ξ) ≤ C * √(2 * ξ) := mul_le_mul_of_nonneg_right hC hsξ
  nlinarith

/-- `y ↦ J(y)` is measurable for a countable class of measurable sets. -/
theorem measurable_entropyPenalty {𝒞 : Set (Set 𝒳)} (h𝒞c : 𝒞.Countable)
    (h𝒞m : ∀ C ∈ 𝒞, MeasurableSet C) (n : ℕ) (a c₁ x : ℝ) :
    Measurable fun y : Fin n → 𝒳 => entropyPenalty 𝒞 a c₁ x y := by
  unfold entropyPenalty
  exact (measurable_const.mul (Real.continuous_sqrt.measurable.comp
    ((measurable_patternCount h𝒞c h𝒞m n).log.div_const _))).add measurable_const

omit [MeasurableSpace 𝒳] in
theorem abs_entropyPenalty_le (𝒞 : Set (Set 𝒳)) {n : ℕ} (a c₁ x : ℝ) (y : Fin n → 𝒳) :
    |entropyPenalty 𝒞 a c₁ x y| ≤ |a| * √(n * Real.log 2 / n) + |c₁ * √(x / (2 * n))| := by
  unfold entropyPenalty
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (log_patternCount_le 𝒞 y) (Nat.cast_nonneg _))) (abs_nonneg _)

/-- **Example 3.5.13** (data-dependent penalty, p. 485) with **Theorem 3.5.11** (p. 483), with
free constants. Let `θ̂` be a penalized selector (slack `ε`, measurable and integrable) for
`ℙₙ m_θ` over countably many countable nonempty models `Θₖ`, with the shifted indicators
`m_θ = 1_{A_θ} − 1/2` of measurable sets, `∑ₖ e^{−xₖ} ≤ 1`, and the penalty
`J(k) = a √(log Δₙ(𝓜ₖ, X)/n) + c₁ √(xₖ/(2n))`, `𝓜ₖ = {A_θ : θ ∈ Θₖ}` (`entropyPenalty`), where
`a ≥ 2`, `c₁ ≥ 1 + 2√(2 log 2)` and `C ≥ √(2 log 2)`. If the empirical VC-entropy of every `𝓜ₖ`
satisfies `PatternEntropyLowerTail` (Boucheron, Lugosi and Massart (2000)), then for every
`θ₀`, `k` and `θ ∈ Θₖ`,
`E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + √(2π)(1/2 + C)/√n`. -/
theorem structural_risk_minimization_entropyPenalty {K : Type*} [Countable K] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (hΘne : ∀ k, (Θk k).Nonempty) (A : Θ → Set 𝒳) (hA : ∀ k, ∀ θ ∈ Θk k, MeasurableSet (A θ))
    (hT : ∀ k, PatternEntropyLowerTail P n (A '' Θk k))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    {a c₁ C : ℝ} (ha : 2 ≤ a) (hc₁ : 1 + 2 * √(2 * Real.log 2) ≤ c₁)
    (hC : √(2 * Real.log 2) ≤ C)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk
      (fun θ => (n : ℝ)⁻¹ * ∑ i, ((A θ).indicator 1 (y i) - 1 / 2))
      (fun k => entropyPenalty (A '' Θk k) a c₁ (x k) y) (ε y) (kh y) (θh y))
    (hεm : Measurable ε) (hεi : Integrable ε (Measure.pi fun _ : Fin n => P))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp (Measure.pi fun _ : Fin n => P) (fun y =>
        ∫ z, ((A (θh y)).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P) ≤
      ∫ z, ((A θ).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P +
        ∫ y, entropyPenalty (A '' Θk k) a c₁ (x k) y ∂(Measure.pi fun _ : Fin n => P) +
        ∫ y, ε y ∂(Measure.pi fun _ : Fin n => P) + √(2 * π) * (1 / 2 + C) / √n := by
  have hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |(A θ).indicator (1 : 𝒳 → ℝ) z - 1 / 2| ≤ 1 / 2 :=
    fun _ θ _ z => by
      by_cases h : z ∈ A θ <;> norm_num [h, abs_of_nonneg, abs_of_nonpos]
  have h𝒞c : (A '' Θk k).Countable := (hΘc k).image A
  have h𝒞m : ∀ D ∈ A '' Θk k, MeasurableSet D := by
    rintro _ ⟨θ', hθ', rfl⟩; exact hA k θ' hθ'
  have hC0 : 0 ≤ C := (Real.sqrt_nonneg _).trans hC
  refine structural_risk_minimization_expectation P hn Θk hΘc
    (fun θ z => (A θ).indicator 1 z - 1 / 2)
    (fun k θ hθ => (measurable_const.indicator (hA k θ hθ)).sub measurable_const)
    (by norm_num) hmB (fun y k => entropyPenalty (A '' Θk k) a c₁ (x k) y) ε kh θh hsel hx
    (C := C) (by linarith) (fun k' ξ hξ => ?_)
    (measurable_entropyPenalty h𝒞c h𝒞m n a c₁ (x k))
    ((integrable_const _).mono'
      (measurable_entropyPenalty h𝒞c h𝒞m n a c₁ (x k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact abs_entropyPenalty_le _ a c₁ (x k) y)) hεm hεi hθ θ₀
  exact measure_sqrt_mul_entropyPenalty_lt_le hn (hΘc k') (hΘne k') A (hA k') (hT k') ha hc₁
    hC (nonneg_of_tsum_exp_neg_le_one hx k') hξ.le

/-- The book's constants satisfy the requirements: `1 + 2√(2 log 2) ≤ 4.1`. -/
theorem one_add_two_mul_sqrt_two_mul_log_two_le : 1 + 2 * √(2 * Real.log 2) ≤ 4.1 := by
  have h : √(2 * Real.log 2) ≤ 1.55 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  linarith

/-- `√(2 log 2) ≤ 2 √(log 2)`. -/
theorem sqrt_two_mul_log_two_le : √(2 * Real.log 2) ≤ 2 * √(Real.log 2) := by
  rw [Real.sqrt_mul (by norm_num)]
  gcongr
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- **Example 3.5.13** (data-dependent penalty, p. 485) with **Theorem 3.5.11** (p. 483), in the
book's form: the penalty `J(k) = 4 √(log Δₙ(𝓜ₖ, X)/n) + 4.1 √(xₖ/(2n))` with `C = 2√(log 2)`.
Hypotheses: `n ≥ 1`; countably many countable nonempty models `Θₖ`; measurable sets `A_θ` with
`m_θ = 1_{A_θ} − 1/2`; `PatternEntropyLowerTail` (Boucheron, Lugosi and Massart (2000)) for
every `𝓜ₖ = {A_θ : θ ∈ Θₖ}`; `∑ₖ e^{−xₖ} ≤ 1`; `θ̂` a penalized selector for `ℙₙ m_θ` with this
penalty and measurable integrable slack `ε`. Then for every `θ₀`, `k` and `θ ∈ Θₖ`,
`E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + √(2π)(1/2 + 2√(log 2))/√n`. The book's
constants are larger than needed (`a = 2`, `c₁ = 1 + 2√(2 log 2)`, `C = √(2 log 2)` suffice);
in particular the penalty is valid also where `Δₙ(𝓜ₖ, X) = 1`. -/
theorem structural_risk_minimization_of_patternEntropy {K : Type*} [Countable K] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (hΘne : ∀ k, (Θk k).Nonempty) (A : Θ → Set 𝒳) (hA : ∀ k, ∀ θ ∈ Θk k, MeasurableSet (A θ))
    (hT : ∀ k, PatternEntropyLowerTail P n (A '' Θk k))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk
      (fun θ => (n : ℝ)⁻¹ * ∑ i, ((A θ).indicator 1 (y i) - 1 / 2))
      (fun k => entropyPenalty (A '' Θk k) 4 4.1 (x k) y) (ε y) (kh y) (θh y))
    (hεm : Measurable ε) (hεi : Integrable ε (Measure.pi fun _ : Fin n => P))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp (Measure.pi fun _ : Fin n => P) (fun y =>
        ∫ z, ((A (θh y)).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P) ≤
      ∫ z, ((A θ).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P +
        ∫ y, entropyPenalty (A '' Θk k) 4 4.1 (x k) y ∂(Measure.pi fun _ : Fin n => P) +
        ∫ y, ε y ∂(Measure.pi fun _ : Fin n => P) +
        √(2 * π) * (1 / 2 + 2 * √(Real.log 2)) / √n :=
  structural_risk_minimization_entropyPenalty P hn Θk hΘc hΘne A hA hT hx (by norm_num)
    one_add_two_mul_sqrt_two_mul_log_two_le sqrt_two_mul_log_two_le ε kh θh hsel hεm hεi hθ θ₀

end Penalty

/-! ### The deterministic penalty through the number of patterns on `2n` points -/

section Trace

variable {Θ : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {n : ℕ}

/-- The mean `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ)` for the shifted indicators `m_θ = 1_{A_θ} − 1/2` of a
countable family of measurable sets picking out at most `N` subsets of any set of at most `2n`
points: by Lemma 2.14.22 (p. 343) it is at most `√(2 log(2N))` (Example 3.5.13, p. 485). -/
theorem negContrastSupMean_traceIndicator_le (hn : 0 < n) {S : Set Θ} (hSc : S.Countable)
    (A : Θ → Set 𝒳) (hA : ∀ θ ∈ S, MeasurableSet (A θ)) {N : ℕ}
    (hN : ∀ s : Finset 𝒳, s.card ≤ 2 * n → (trace (A '' S) s).card ≤ N) :
    negContrastSupMean P n S (fun θ z => (A θ).indicator 1 z - 1 / 2) ≤
      √(2 * Real.log (2 * N)) := by
  have hind : ∀ (C : Set 𝒳) (z : 𝒳), C.indicator (1 : 𝒳 → ℝ) z = 0 ∨
      C.indicator (1 : 𝒳 → ℝ) z = 1 := fun C z => by
    by_cases h : z ∈ C <;> simp [h]
  refine negContrastSupMean_le_of_shift (B := 1 / 2) (by norm_num) (fun θ _ z => ?_)
    ((hSc.image A).image fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) ?_ zero_le_one ?_ ?_
    (Real.sqrt_nonneg _)
    (lintegral_empiricalSup_indicator_le_sqrt_log_trace P (hSc.image A) ?_ hn hN)
  · rcases hind (A θ) z with h | h <;> rw [h] <;> norm_num [abs_of_nonneg, abs_of_nonpos]
  · rintro _ ⟨C, ⟨θ, hθ, rfl⟩, rfl⟩
    exact measurable_const.indicator (hA θ hθ)
  · rintro _ ⟨C, -, rfl⟩ z
    simp only
    rcases hind C z with h | h <;> rw [h] <;> norm_num
  · intro θ hθ
    exact ⟨_, ⟨A θ, ⟨θ, hθ, rfl⟩, rfl⟩, -1 / 2, fun z => by ring⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hA θ hθ

/-- The deterministic penalty of Example 3.5.13 (p. 485) through a bound `N` on the number of
subsets picked out of `2n` points: `√(2 log(2N)/n) + √(x/(2n))`. -/
noncomputable def traceIndicatorPenalty (n N : ℕ) (x : ℝ) : ℝ :=
  √(2 * Real.log (2 * N) / n) + √(x / (2 * n))

/-- **Example 3.5.13** (pp. 484–485), the first deterministic penalty for indicators. The
contrasts are the shifted indicators `m_θ = 1_{A_θ} − 1/2` (`B = 1/2`), the models `Θₖ` are
countable and the sets `A_θ` measurable, and `{A_θ : θ ∈ Θₖ}` picks out at most `Nₖ` subsets of
every set of at most `2n` points (the book: `Nₖ = ‖Δ₂ₙ(𝓜ₖ, ·)‖_∞`). With `∑ₖ e^{−xₖ} ≤ 1` and
`θ̂` a penalized selector with the penalty `J(k) = √(2 log(2Nₖ)/n) + √(xₖ/(2n))`
(`traceIndicatorPenalty`) and measurable integrable slack `ε`, for every `θ₀`, `k` and
`θ ∈ Θₖ`, `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + J(k) + E ε + √(2π)/(2√n)`. -/
theorem structural_risk_minimization_traceIndicator {K : Type*} [Countable K] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (A : Θ → Set 𝒳) (hA : ∀ k, ∀ θ ∈ Θk k, MeasurableSet (A θ)) (N : K → ℕ)
    (hN : ∀ k, ∀ s : Finset 𝒳, s.card ≤ 2 * n → (trace (A '' Θk k) s).card ≤ N k)
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk
      (fun θ => (n : ℝ)⁻¹ * ∑ i, ((A θ).indicator 1 (y i) - 1 / 2))
      (fun k => traceIndicatorPenalty n (N k) (x k)) (ε y) (kh y) (θh y))
    (hεm : Measurable ε) (hεi : Integrable ε (Measure.pi fun _ : Fin n => P))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp (Measure.pi fun _ : Fin n => P) (fun y =>
        ∫ z, ((A (θh y)).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P) ≤
      ∫ z, ((A θ).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P +
        traceIndicatorPenalty n (N k) (x k) + ∫ y, ε y ∂(Measure.pi fun _ : Fin n => P) +
        √(2 * π) * (1 / 2) / √n := by
  have hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |(A θ).indicator (1 : 𝒳 → ℝ) z - 1 / 2| ≤ 1 / 2 :=
    fun _ θ _ z => by
      by_cases h : z ∈ A θ <;> norm_num [h, abs_of_nonneg, abs_of_nonpos]
  refine structural_risk_minimization_deterministic P hn Θk hΘc
    (fun θ z => (A θ).indicator 1 z - 1 / 2)
    (fun k θ hθ => (measurable_const.indicator (hA k θ hθ)).sub measurable_const)
    (by norm_num) hmB hx (fun k => traceIndicatorPenalty n (N k) (x k)) (fun k => ?_) ε kh θh
    hsel hεm hεi hθ θ₀
  have hx0 := nonneg_of_tsum_exp_neg_le_one hx k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := negContrastSupMean_traceIndicator_le (P := P) hn (hΘc k) A (hA k) (hN k)
  have h2 : 1 / 2 * √(2 * x k) = √(n : ℝ) * √(x k / (2 * n)) := by
    rw [← Real.sqrt_mul hn'.le, show (n : ℝ) * (x k / (2 * n)) = (1 / 2) ^ 2 * (2 * x k) by
      field_simp, Real.sqrt_mul' _ (by positivity : (0 : ℝ) ≤ 2 * x k),
      Real.sqrt_sq (by norm_num)]
  have h3 : √(n : ℝ) * traceIndicatorPenalty n (N k) (x k) =
      √(2 * Real.log (2 * N k)) + √(n : ℝ) * √(x k / (2 * n)) := by
    rw [traceIndicatorPenalty, mul_add, sqrt_mul_sqrt_div' hn]
  rw [h3]
  linarith

end Trace

/-! ### Non-vacuity -/

open Classical in
/-- A set and its complement pick out exactly two patterns from every sample of size `n ≥ 1`. -/
theorem patternCount_pair_compl {𝒳 : Type*} (C : Set 𝒳) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) : patternCount ({C, Cᶜ} : Set (Set 𝒳)) y = 2 := by
  unfold patternCount
  have hset : (Finset.univ.filter fun p : Fin n → Bool =>
      ∃ D ∈ ({C, Cᶜ} : Set (Set 𝒳)), ∀ i, (y i ∈ D ↔ p i = true)) =
      {fun i => decide (y i ∈ C), fun i => decide (y i ∈ Cᶜ)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left]
    constructor
    · rintro (h | h)
      · left; funext i; have := h i; by_cases hc : y i ∈ C <;> simp_all
      · right; funext i; have := h i; by_cases hc : y i ∈ Cᶜ <;> simp_all
    · rintro (rfl | rfl)
      · left; intro i; simp
      · right; intro i; simp
  rw [hset, Finset.card_pair]
  intro h
  have := congrFun h ⟨0, hn⟩
  by_cases hy : y ⟨0, hn⟩ ∈ C <;> simp [hy] at this

/-- The two complementary half-lines `(−∞, 0]` and `(0, ∞)` as a family indexed by `θ ∈ ℕ`
(`θ = 0` and `θ ≠ 0`). -/
theorem image_halfLines :
    (fun θ : ℕ => if θ = 0 then Iic (0 : ℝ) else Ioi 0) '' {0, 1} =
      ({Iic 0, (Iic (0 : ℝ))ᶜ} : Set (Set ℝ)) := by
  rw [compl_Iic]
  ext C
  simp only [mem_image, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  simp [eq_comm]

/-- Non-vacuity of `structural_risk_minimization_of_patternEntropy`: the two complementary half-line
classifiers `A₀ = (−∞, 0]`, `A₁ = (0, ∞)` in one model, `x = 0`, any law `P` on `ℝ` and
`n ≥ 1`. The selector picks the half-line with the smaller empirical mass (a genuinely random
choice); the VC-entropy hypothesis holds because `Δₙ({A₀, A₁}, y) = 2` for every sample. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    let A : ℕ → Set ℝ := fun θ => if θ = 0 then Iic 0 else Ioi 0
    let m : ℕ → ℝ → ℝ := fun θ z => (A θ).indicator 1 z - 1 / 2
    let θh : (Fin n → ℝ) → ℕ := fun y =>
      if (n : ℝ)⁻¹ * ∑ i, m 0 (y i) ≤ (n : ℝ)⁻¹ * ∑ i, m 1 (y i) then 0 else 1
    outerExp (Measure.pi fun _ : Fin n => P)
        (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m 0 z ∂P) ≤
      ∫ y, entropyPenalty (A '' {0, 1}) 4 4.1 0 y ∂(Measure.pi fun _ : Fin n => P) +
        √(2 * π) * (1 / 2 + 2 * √(Real.log 2)) / √n := by
  intro A m θh
  have hT : PatternEntropyLowerTail P n (A '' {0, 1}) :=
    patternEntropyLowerTail_of_forall_eq (d := 2) fun y => by
      rw [image_halfLines]; exact patternCount_pair_compl _ hn y
  have h := structural_risk_minimization_of_patternEntropy (K := Unit) (Θ := ℕ) P hn
    (fun _ => {0, 1}) (fun _ => (countable_singleton 1).insert 0) (fun _ => ⟨0, by simp⟩) A
    (fun _ θ _ => by
      simp only [A]; split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Ioi)
    (fun _ => hT) (x := fun _ => 0) (by simp) (fun _ => 0) (fun _ => ()) θh (fun y => ?_)
    measurable_const (integrable_const _) (k := ()) (θ := 0) (by simp) 0
  · simpa [m] using h
  refine ⟨?_, fun _ θ hθ => ?_⟩
  · simp only [θh]; split_ifs <;> simp
  · simp only [mem_insert_iff, mem_singleton_iff] at hθ
    simp only [θh, add_zero]
    split_ifs with hle
    · rcases hθ with rfl | rfl
      · exact le_rfl
      · simpa [m] using hle
    · rcases hθ with rfl | rfl
      · have := le_of_lt (not_le.1 hle); simpa [m] using this
      · exact le_rfl

/-- Non-vacuity of `structural_risk_minimization_traceIndicator`: under any law `P` on `ℝ` and
for every `n ≥ 1`, the choice between the complementary half-lines `(−∞, 0]` and `(0, ∞)` by
minimizing `ℙₙ(1_{A_θ} − 1/2)` (one model, `x = 0`; a genuinely random choice). Two sets pick
out at most two subsets of any finite set, so `N = 2` and
`E* P(m_θ̂ − m_0) ≤ √(2 log 4/n) + √(2π)/(2√n)`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    let A : ℕ → Set ℝ := fun θ => if θ = 0 then Iic 0 else Ioi 0
    let m : ℕ → ℝ → ℝ := fun θ z => (A θ).indicator 1 z - 1 / 2
    let θh : (Fin n → ℝ) → ℕ := fun y =>
      if (n : ℝ)⁻¹ * ∑ i, m 0 (y i) ≤ (n : ℝ)⁻¹ * ∑ i, m 1 (y i) then 0 else 1
    outerExp (Measure.pi fun _ : Fin n => P)
        (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m 0 z ∂P) ≤
      traceIndicatorPenalty n 2 0 + √(2 * π) * (1 / 2) / √n := by
  intro A m θh
  have hN : ∀ s : Finset ℝ, s.card ≤ 2 * n → (trace (A '' {0, 1}) s).card ≤ 2 := by
    classical
    intro s _
    rw [show A '' {0, 1} = ({Iic 0, (Iic (0 : ℝ))ᶜ} : Set (Set ℝ)) from image_halfLines]
    have hsub : trace ({Iic 0, (Iic (0 : ℝ))ᶜ} : Set (Set ℝ)) s ⊆
        {s.filter (· ∈ Iic (0 : ℝ)), s.filter (· ∈ (Iic (0 : ℝ))ᶜ)} := by
      intro t ht
      obtain ⟨-, c, hc, hct⟩ := mem_trace.1 ht
      have ht' : t = s.filter (· ∈ c) := by
        ext a
        have := congrArg (a ∈ ·) hct
        simp only [Set.mem_inter_iff, Finset.mem_coe, eq_iff_iff] at this
        rw [Finset.mem_filter, ← this]
      rcases hc with rfl | hc
      · simp [ht']
      · rw [Set.mem_singleton_iff] at hc
        subst hc
        simp [ht']
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have h := structural_risk_minimization_traceIndicator (K := Unit) (Θ := ℕ) P hn
    (fun _ => {0, 1}) (fun _ => (countable_singleton 1).insert 0) A
    (fun _ θ _ => by
      simp only [A]; split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Ioi)
    (fun _ => 2) (fun _ => hN)
    (x := fun _ => 0) (by simp) (fun _ => 0) (fun _ => ()) θh (fun y => ?_) measurable_const
    (integrable_const _) (k := ()) (θ := 0) (by simp) 0
  · simpa [m] using h
  refine ⟨?_, fun _ θ hθ => ?_⟩
  · simp only [θh]; split_ifs <;> simp
  · simp only [mem_insert_iff, mem_singleton_iff] at hθ
    simp only [θh, add_zero]
    split_ifs with hle
    · rcases hθ with rfl | rfl
      · exact le_rfl
      · simpa [m] using hle
    · rcases hθ with rfl | rfl
      · have := le_of_lt (not_le.1 hle); simpa [m] using this
      · exact le_rfl

end EmpiricalProcess.ModelSelectionEntropyPenalty
