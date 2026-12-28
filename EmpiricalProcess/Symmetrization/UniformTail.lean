/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail
import EmpiricalProcess.Symmetrization.MomentConvergence

/-!
# Lemma 2.3.9, first assertion: uniform weak second moments of normalized sums

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Lemma 2.3.9 (p. 177, first assertion, proof on p. 178) and Proposition A.1.4 (p. 597).

For i.i.d. processes `Z_1, Z_2, …` whose normalized sums converge weakly to a tight Gaussian
limit, the book proves `lim_{x → ∞} x² sup_n P*(‖n^{-1/2} ∑_{i ≤ n} Zᵢ‖ > x) = 0`.

## Main results

* `tendsto_sq_mul_of_le_sq_add`: an elementary iteration. If `p ≤ 1`, `p(x) → 0`,
  `x² r(x) → 0` and `p(4x) ≤ p(x)² + r(x)` for large `x`, then `x² p(x) → 0`.
* `tendsto_sq_mul_iSup_measure_lt_maxSum` (**general form**): for i.i.d. `Zᵢ` in an additive
  group with a norm `N` satisfying `IsSupNormLike` (a sup norm over a countable index set, or the
  norm of a separable Banach space), if `‖S_n‖/√n` is stochastically bounded and
  `t² P(‖Z‖ > t) → 0` (the second assertion of Lemma 2.3.9), then
  `x² sup_n P(max_{k ≤ n} ‖S_k‖ > x √n) → 0`. The same holds for `‖S_n‖`
  (`tendsto_sq_mul_iSup_measure_lt_partialSum`).
* `tendsto_sq_mul_iSup_measure_lt_supNorm_of_tail`: **Lemma 2.3.9, first assertion**, in the
  setting of the library's second assertion (`tendsto_sq_mul_measure_lt_supNorm`): processes
  indexed by a countable set, under the tail bound (2.3.10).
* `tendsto_sq_mul_iSup_measure_lt_empProcSup` (empirical process, pointwise measurable class
  with an integrable envelope, under stochastic boundedness and the weak second moment of
  `‖f − Pf‖_𝓕`) and `IsDonskerL2.tendsto_sq_mul_iSup_measure_lt_empProcSup`,
  `IsDonsker.tendsto_sq_mul_iSup_measure_lt_empProcSup` (for Donsker classes):
  `x² sup_n P(‖𝔾ₙ‖_𝓕 > x) → 0`.

## Deviations from the book (the library's own route)

* The book applies the proof of the second assertion to "accelerated" blocks
  `m^{-1/2} ∑_{j ≤ m} Z_{i,j}`. Here the first assertion is derived from the second one and
  stochastic boundedness by Hoffmann-Jørgensen's inequality (Proposition A.1.4, p. 597,
  `hoffmannJorgensen`) with `λ = η = x√n`:
  `p(4x) ≤ p(x)² + sup_n n P(‖Z‖ > x√n)` for `p(x) = sup_n P(max_{k ≤ n} ‖S_k‖ > x√n)`, and the
  iteration `tendsto_sq_mul_of_le_sq_add`. No symmetry, no mean zero and no Gaussian limit are
  used; the conclusion is for the maxima `max_{k ≤ n} ‖S_k‖`, which is stronger than the
  book's.
* The hypotheses are stochastic boundedness and `t² P(‖Z‖ > t) → 0`, both consequences of
  the book's hypothesis (weak convergence to a tight limit with a square-integrable norm). The
  book form `tendsto_sq_mul_iSup_measure_lt_supNorm_of_tail` assumes the tail bound (2.3.10)
  for all `x ≥ x₀`, which weak convergence implies
  (`eventually_sq_mul_measure_lt_enorm_le_of_weakConv`); the weak second moment then comes from
  the second assertion (`tendsto_sq_mul_measure_lt_supNorm`).
* All events are measurable (countable index sets or pointwise measurable classes); the outer
  probabilities of the book are ordinary probabilities.
* The empirical-process versions use, as elsewhere in the library, a pointwise measurable class
  (Example 2.3.4, p. 174) with an integrable envelope; the Donsker versions take the library's
  Donsker predicates. The `IsDonsker` form also assumes the members square-integrable
  (`hf2`), which the book derives from the marginal convergence (proof of Lemma 2.3.9, p. 177).

## Consequences

* The remark after Lemma 2.3.9 for `0 ≤ r < 2` (uniform bounds on `E‖𝔾ₙ‖^r_𝓕`) and the last
  assertion of Lemma 2.3.11 (their convergence) follow by integrating the tail bound proved
  here; see `EmpiricalProcess.Symmetrization.UniformMoments`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-! ### The iteration -/

section Iteration

/-- **An iteration for tails** (the library's own step replacing the accelerated blocks in the
proof of Lemma 2.3.9, p. 178): if `p ≤ 1`, `p(x) → 0`, `x² r(x) → 0` and
`p(4x) ≤ p(x)² + r(x)` for all large `x`, then `x² p(x) → 0`. -/
theorem tendsto_sq_mul_of_le_sq_add {p r : ℝ≥0 → ℝ≥0∞} (hp1 : ∀ x, p x ≤ 1)
    (hp : Tendsto p atTop (𝓝 0))
    (hr : Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 * r x) atTop (𝓝 0))
    (hrec : ∀ᶠ x in atTop, p (4 * x) ≤ p x ^ 2 + r x) :
    Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 * p x) atTop (𝓝 0) := by
  set q : ℝ≥0 → ℝ≥0∞ := fun x => (x : ℝ≥0∞) ^ 2 * p x with hq
  have hqle : ∀ x, q x ≤ (x : ℝ≥0∞) ^ 2 := fun x => by
    simpa [q] using mul_le_mul_right (hp1 x) ((x : ℝ≥0∞) ^ 2)
  -- the one-step bound
  have hstep : ∀ x, p (4 * x) ≤ p x ^ 2 + r x →
      q (4 * x) ≤ 16 * p x * q x + 16 * ((x : ℝ≥0∞) ^ 2 * r x) := by
    intro x hx
    calc q (4 * x) = 16 * (x : ℝ≥0∞) ^ 2 * p (4 * x) := by
          simp only [q]; push_cast; ring
      _ ≤ 16 * (x : ℝ≥0∞) ^ 2 * (p x ^ 2 + r x) := by gcongr
      _ = 16 * p x * q x + 16 * ((x : ℝ≥0∞) ^ 2 * r x) := by simp only [q]; ring
  have hp32 := (ENNReal.tendsto_nhds_zero.1 hp) 32⁻¹ (by simp)
  have hr1 := (ENNReal.tendsto_nhds_zero.1 hr) 1 one_pos
  obtain ⟨x₁', hx₁'⟩ := eventually_atTop.1 ((hrec.and hp32).and hr1)
  set x₁ : ℝ≥0 := max x₁' 1
  have hx₁ : ∀ x, x₁ ≤ x → (p (4 * x) ≤ p x ^ 2 + r x ∧ p x ≤ 32⁻¹) ∧
      (x : ℝ≥0∞) ^ 2 * r x ≤ 1 := fun x hx => hx₁' x ((le_max_left _ _).trans hx)
  have hx₁1 : (1 : ℝ≥0) ≤ x₁ := le_max_right _ _
  set B : ℝ≥0∞ := 16 * (x₁ : ℝ≥0∞) ^ 2 + 32 with hB
  have hBt : B ≠ ⊤ := by
    simp only [B, ne_eq, ENNReal.add_eq_top, ENNReal.ofNat_ne_top, or_false]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hB0 : B ≠ 0 := by simp [B]
  -- stage 1: `q ≤ B` beyond `x₁`
  have hk : ∀ k : ℕ, ∀ t : ℝ≥0, x₁ ≤ t → t ≤ 4 ^ k * x₁ → q t ≤ B := by
    intro k
    induction k with
    | zero =>
      intro t _ ht
      simp only [pow_zero, one_mul] at ht
      refine (hqle t).trans ?_
      calc (t : ℝ≥0∞) ^ 2 ≤ (x₁ : ℝ≥0∞) ^ 2 := by gcongr
        _ ≤ 16 * (x₁ : ℝ≥0∞) ^ 2 := le_mul_of_one_le_left' (by norm_num)
        _ ≤ B := le_self_add
    | succ k ih =>
      intro t ht1 ht2
      rcases le_or_gt t (4 * x₁) with h4 | h4
      · refine (hqle t).trans ?_
        calc (t : ℝ≥0∞) ^ 2 ≤ ((4 * x₁ : ℝ≥0) : ℝ≥0∞) ^ 2 := by gcongr
          _ = 16 * (x₁ : ℝ≥0∞) ^ 2 := by push_cast; ring
          _ ≤ B := le_self_add
      · set s : ℝ≥0 := t / 4
        have hts : t = 4 * s := by simp only [s]; field_simp
        have hs1 : x₁ ≤ s := by
          rw [hts] at h4
          exact ((mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ≥0) < 4)).1 h4).le
        have hs2 : s ≤ 4 ^ k * x₁ := by
          rw [hts, pow_succ', mul_assoc] at ht2
          exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ≥0) < 4)).1 ht2
        obtain ⟨⟨hrs, hps⟩, hrs1⟩ := hx₁ s hs1
        rw [hts]
        refine (hstep s hrs).trans ?_
        calc 16 * p s * q s + 16 * ((s : ℝ≥0∞) ^ 2 * r s) ≤ 16 * 32⁻¹ * B + 16 * 1 := by
              gcongr; exact ih s hs1 hs2
          _ ≤ B := by
              have h16 : (16 : ℝ≥0∞) * 32⁻¹ = 2⁻¹ := by
                rw [show (32 : ℝ≥0∞) = 2 * 16 by norm_num, ENNReal.mul_inv (by simp) (by simp),
                  mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
              have h32 : (32 : ℝ≥0∞) ≤ B := le_add_self
              calc 16 * 32⁻¹ * B + 16 * 1 = 2⁻¹ * B + 2⁻¹ * 32 := by
                    rw [h16]
                    congr 1
                    rw [show (32 : ℝ≥0∞) = 2 * 16 by norm_num, ← mul_assoc,
                      ENNReal.inv_mul_cancel (by simp) (by simp)]
                    ring
                _ ≤ 2⁻¹ * B + 2⁻¹ * B := by gcongr
                _ = B := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hbound : ∀ t : ℝ≥0, x₁ ≤ t → q t ≤ B := by
    intro t ht
    obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (t / x₁) (by norm_num : (1 : ℝ≥0) < 4)
    refine hk k t ht ?_
    have hx₁0 : (0 : ℝ≥0) < x₁ := lt_of_lt_of_le one_pos hx₁1
    have := (div_lt_iff₀ hx₁0).1 hk'
    exact this.le
  -- stage 2
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hc : 0 < ε / 2 / (16 * B) :=
    ENNReal.div_pos hε2.ne' (ENNReal.mul_ne_top (by simp) hBt)
  have hpε := (ENNReal.tendsto_nhds_zero.1 hp) _ hc
  have hrε := (ENNReal.tendsto_nhds_zero.1 hr) (ε / 2 / 16) (ENNReal.div_pos hε2.ne' (by simp))
  obtain ⟨x₂', hx₂'⟩ := eventually_atTop.1 ((hrec.and hpε).and hrε)
  set x₂ : ℝ≥0 := max x₂' x₁
  refine eventually_atTop.2 ⟨4 * x₂, fun t ht => ?_⟩
  set s : ℝ≥0 := t / 4
  have hts : t = 4 * s := by simp only [s]; field_simp
  have hs : x₂ ≤ s := by
    rw [hts] at ht
    exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ≥0) < 4)).1 ht
  obtain ⟨⟨hrs, hps⟩, hrs'⟩ := hx₂' s ((le_max_left _ _).trans hs)
  have hqs : q s ≤ B := hbound s ((le_max_right _ _).trans hs)
  show q t ≤ ε
  rw [hts]
  refine (hstep s hrs).trans ?_
  calc 16 * p s * q s + 16 * ((s : ℝ≥0∞) ^ 2 * r s)
      ≤ 16 * (ε / 2 / (16 * B)) * B + 16 * (ε / 2 / 16) := by gcongr
    _ = ε / 2 + ε / 2 := by
        congr 1
        · rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
          calc 16 * ((16⁻¹ * B⁻¹) * (ε / 2)) * B
              = (16 * 16⁻¹) * (B⁻¹ * B) * (ε / 2) := by ring
            _ = ε / 2 := by
                rw [ENNReal.mul_inv_cancel (by simp) (by simp),
                  ENNReal.inv_mul_cancel hB0 hBt]
                ring
        · exact ENNReal.mul_div_cancel (by simp) (by simp)
    _ = ε := ENNReal.add_halves ε

end Iteration

/-! ### The general i.i.d. form -/

section General

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {N : E → ℝ≥0∞} {Z : ℕ → Ω → E}

omit [IsProbabilityMeasure μ] [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] in
/-- A weak second moment makes a variable almost surely finite. -/
theorem ae_ne_top_of_tendsto_sq_mul {V : Ω → ℝ≥0∞}
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < V ω}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, V ω ≠ ⊤ := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine le_antisymm (ge_of_tendsto hwm ?_) zero_le
  filter_upwards [eventually_ge_atTop 1] with t ht
  calc μ {ω | V ω = ⊤} ≤ μ {ω | (t : ℝ≥0∞) < V ω} :=
        measure_mono fun ω (h : V ω = ⊤) => (show (t : ℝ≥0∞) < V ω by simp [h])
    _ ≤ (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < V ω} :=
        le_mul_of_one_le_left' (one_le_pow₀ (by exact_mod_cast ht))

omit [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] in
/-- `ENNReal.ofReal √n` is the coercion of `NNReal.sqrt n`. -/
theorem ofReal_sqrt_natCast_eq (n : ℕ) :
    ENNReal.ofReal √(n : ℝ) = ((NNReal.sqrt n : ℝ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, NNReal.coe_natCast]

omit [MeasurableAdd₂ E] [IsProbabilityMeasure μ] in
/-- `P(max_{k ≤ n} ‖Z_k‖ > c) ≤ n P(‖Z‖ > c)` for identically distributed `Z_k`. -/
theorem measure_lt_maxTerm_le (hN : IsSupNormLike N)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (n : ℕ) (c : ℝ≥0∞) :
    μ {ω | c < maxTerm N Z n ω} ≤ n * μ {ω | c < N (Z 0 ω)} := by
  have hsub : {ω | c < maxTerm N Z n ω} ⊆ ⋃ k ∈ Icc 1 n, {ω | c < N (Z k ω)} := by
    intro ω hω
    obtain ⟨k, hk, hlt⟩ := Finset.lt_sup_iff.1 (show c < maxTerm N Z n ω from hω)
    exact Set.mem_biUnion hk hlt
  have he : ∀ k, μ {ω | c < N (Z k ω)} = μ {ω | c < N (Z 0 ω)} := fun k =>
    ((hid k).comp hN.measurable).measure_mem_eq (s := {y : ℝ≥0∞ | c < y})
      (measurableSet_lt measurable_const measurable_id)
  calc μ {ω | c < maxTerm N Z n ω} ≤ μ (⋃ k ∈ Icc 1 n, {ω | c < N (Z k ω)}) := measure_mono hsub
    _ ≤ ∑ k ∈ Icc 1 n, μ {ω | c < N (Z k ω)} := measure_biUnion_finset_le _ _
    _ = n * μ {ω | c < N (Z 0 ω)} := by
        rw [Finset.sum_congr rfl fun k _ => he k, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]

/-- **Lemma 2.3.9, first assertion, general form** (van der Vaart and Wellner (2023), p. 177;
the library's route through Hoffmann-Jørgensen's inequality, Proposition A.1.4, p. 597): for
i.i.d. `Z_1, Z_2, …` in an additive group with an `IsSupNormLike` norm, if `‖S_n‖/√n` is
stochastically bounded and `‖Z‖` has a weak second moment `t² P(‖Z‖ > t) → 0` (the second
assertion of Lemma 2.3.9), then `x² sup_n P(max_{k ≤ n} ‖S_k‖ > x√n) → 0`.

The book assumes weak convergence of `n^{-1/2} S_n` to a tight Gaussian limit, which gives both
hypotheses; it does not consider the maxima. -/
theorem tendsto_sq_mul_iSup_measure_lt_maxSum (hN : IsSupNormLike N)
    (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < N (Z 0 ω)}) atTop
      (𝓝 0))
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (partialSum Z n ω)} ≤ ε) :
    Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 *
      ⨆ n : ℕ, μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < maxSum N Z n ω}) atTop (𝓝 0) := by
  have hfin := ae_ne_top_of_tendsto_sq_mul hwm
  set p : ℝ≥0 → ℝ≥0∞ := fun x =>
    ⨆ n : ℕ, μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < maxSum N Z n ω} with hpdef
  set r : ℝ≥0 → ℝ≥0∞ := fun x =>
    ⨆ n : ℕ, (n : ℝ≥0∞) * μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (Z 0 ω)} with hrdef
  have hp1 : ∀ x, p x ≤ 1 := fun x => iSup_le fun _ => prob_le_one
  -- `p(x) → 0`
  have hp : Tendsto p atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_eventually_measure_lt_maxSum_le hN hZm hZ hid hfin hsb hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hM
    have hfin' : ∀ m, ∀ᵐ ω ∂μ, maxSum N Z m ω ≠ ⊤ := fun m => by
      have hi : ∀ i, ∀ᵐ ω ∂μ, N (Z i ω) ≠ ⊤ := fun i =>
        ((hid i).symm.comp hN.measurable).ae_snd (p := fun x : ℝ≥0∞ => x ≠ ⊤)
          (measurableSet_singleton ⊤).compl hfin
      filter_upwards [ae_all_iff.2 hi] with ω hω
      refine ne_top_of_le_ne_top ?_ (maxSum_le_mul_maxTerm hN m ω)
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m)
        ((Finset.sup_lt_iff (WithTop.coe_lt_top 0)).2 fun k _ => (hω k).lt_top).ne
    have hsmall : ∀ m, Tendsto (fun x : ℕ => μ {ω | (x : ℝ≥0∞) < maxSum N Z m ω}) atTop
        (𝓝 0) := fun m =>
      tendsto_measure_lt_of_ae_ne_top (measurable_maxSum hN hZm m) (hfin' m)
        ENNReal.tendsto_nat_nhds_top
    have hsmall' : ∀ᶠ x : ℕ in atTop, ∀ m ∈ range N₀,
        μ {ω | (x : ℝ≥0∞) < maxSum N Z m ω} ≤ ε :=
      (eventually_all_finset _).2 fun m _ => (hsmall m).eventually (Iic_mem_nhds hε)
    obtain ⟨K, hK⟩ := eventually_atTop.1 hsmall'
    refine eventually_atTop.2 ⟨max M K, fun x hx => iSup_le fun n => ?_⟩
    have hMx : (M : ℝ≥0∞) ≤ x := by exact_mod_cast (le_max_left _ _).trans hx
    have hKx : ((K : ℝ≥0) : ℝ≥0∞) ≤ x := by exact_mod_cast (le_max_right _ _).trans hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : {ω | (x : ℝ≥0∞) * ENNReal.ofReal √((0 : ℕ) : ℝ) < maxSum N Z 0 ω} = ∅ := by
        ext ω; simp [maxSum]
      rw [this, measure_empty]; exact zero_le
    rcases le_or_gt N₀ n with hn0 | hn0
    · refine (measure_mono fun ω hω => ?_).trans (hN₀ n hn0)
      exact lt_of_le_of_lt (mul_le_mul_left hMx _) hω
    · have hs1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal √(n : ℝ) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 (by exact_mod_cast hn))
      refine le_trans (measure_mono ?_) (hK K le_rfl n (mem_range.2 hn0))
      intro ω hω
      change (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) <
          maxSum N Z n ω at hω
      show ((K : ℕ) : ℝ≥0∞) < maxSum N Z n ω
      calc ((K : ℕ) : ℝ≥0∞) = ((K : ℝ≥0) : ℝ≥0∞) := by simp
        _ ≤ x := hKx
        _ ≤ (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) := le_mul_of_one_le_right' hs1
        _ < _ := hω
  -- `x² r(x) → 0`
  have hr : Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 * r x) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hwm) ε hε)
    refine eventually_atTop.2 ⟨T, fun x hx => ?_⟩
    simp only [r, ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hs1 : (1 : ℝ≥0) ≤ NNReal.sqrt n := by
      rw [NNReal.one_le_sqrt]; exact_mod_cast hn
    have h := hT (x * NNReal.sqrt n) (hx.trans (le_mul_of_one_le_right' hs1))
    rw [ofReal_sqrt_natCast_eq]
    calc (x : ℝ≥0∞) ^ 2 * ((n : ℝ≥0∞) *
          μ {ω | (x : ℝ≥0∞) * ((NNReal.sqrt n : ℝ≥0) : ℝ≥0∞) < N (Z 0 ω)})
        = ((x * NNReal.sqrt n : ℝ≥0) : ℝ≥0∞) ^ 2 *
          μ {ω | ((x * NNReal.sqrt n : ℝ≥0) : ℝ≥0∞) < N (Z 0 ω)} := by
          have hsq : ((NNReal.sqrt n : ℝ≥0) : ℝ≥0∞) ^ 2 = n := by
            rw [← ENNReal.coe_pow, NNReal.sq_sqrt]; simp
          push_cast
          rw [mul_pow, hsq]
          ring
      _ ≤ ε := h
  -- the Hoffmann-Jørgensen recursion
  have hrec : ∀ᶠ x in atTop, p (4 * x) ≤ p x ^ 2 + r x := by
    refine Eventually.of_forall fun x => iSup_le fun n => ?_
    set c := (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ)
    have hHJ := hoffmannJorgensen hN hZm hZ n c c
    have h4 : 3 * c + c = ((4 * x : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) := by
      simp only [c]; push_cast; ring
    rw [h4] at hHJ
    refine hHJ.trans (add_le_add ?_ ?_)
    · gcongr
      exact le_iSup (fun n : ℕ => μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) <
        maxSum N Z n ω}) n
    · exact (measure_lt_maxTerm_le hN hid n c).trans (le_iSup (fun n : ℕ => (n : ℝ≥0∞) *
        μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (Z 0 ω)}) n)
  exact tendsto_sq_mul_of_le_sq_add hp1 hp hr hrec

/-- **Lemma 2.3.9, first assertion, general form, for the sums** (p. 177):
`x² sup_n P(‖S_n‖ > x√n) → 0` under the hypotheses of
`tendsto_sq_mul_iSup_measure_lt_maxSum`. -/
theorem tendsto_sq_mul_iSup_measure_lt_partialSum (hN : IsSupNormLike N)
    (hZm : ∀ i, Measurable (Z i)) (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < N (Z 0 ω)}) atTop
      (𝓝 0))
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (partialSum Z n ω)} ≤ ε) :
    Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 *
      ⨆ n : ℕ, μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < N (partialSum Z n ω)}) atTop
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sq_mul_iSup_measure_lt_maxSum hN hZm hZ hid hwm hsb) (fun _ => zero_le)
    fun x => ?_
  refine mul_le_mul_right (iSup_mono fun n => measure_mono fun ω hω => ?_) _
  exact lt_of_lt_of_le hω (norm_partialSum_le_maxSum hN n ω)

end General

/-! ### Lemma 2.3.9 in the book's setting -/

section Book

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Countable T] {Z : ℕ → Ω → T → ℝ}

/-- **Lemma 2.3.9, first assertion** (van der Vaart and Wellner (2023), p. 177): for i.i.d.
processes `Z_1, Z_2, …` indexed by a countable `T` with `‖Z‖` finite almost surely, if the
partial sums satisfy the tail bound (2.3.10) — for every `ε > 0` there is `x₀` such that for
every `x ≥ x₀`, eventually `x² P(‖Z_1 + ⋯ + Z_n‖ > x√n) ≤ ε` — then
`x² sup_n P(‖n^{-1/2} ∑_{i ≤ n} Zᵢ‖ > x) → 0`.

These are the hypotheses of the library's second assertion `tendsto_sq_mul_measure_lt_supNorm`;
in the book (2.3.10) comes from weak convergence to a tight Gaussian limit
(`eventually_sq_mul_measure_lt_enorm_le_of_weakConv`). The proof is the library's
(`tendsto_sq_mul_iSup_measure_lt_partialSum`, through Hoffmann-Jørgensen's inequality), not the
book's accelerated blocks. -/
theorem tendsto_sq_mul_iSup_measure_lt_supNorm_of_tail (hZm : ∀ i, Measurable (Z i))
    (hZ : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hfin : ∀ᵐ ω ∂μ, supNorm (Z 0 ω) ≠ ⊤)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ x₀ : ℝ≥0, ∀ x : ℝ≥0, x₀ ≤ x → ∀ᶠ n : ℕ in atTop,
      (x : ℝ≥0∞) ^ 2 * μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) <
        supNorm (partialSum Z n ω)} ≤ ε) :
    Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 *
      ⨆ n : ℕ, μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < supNorm (partialSum Z n ω)})
      atTop (𝓝 0) := by
  have hN := isSupNormLike_supNorm (T := T)
  refine tendsto_sq_mul_iSup_measure_lt_partialSum hN hZm hZ hid
    (tendsto_sq_mul_measure_lt_supNorm hZm hZ hid hfin htail) fun ε hε => ?_
  obtain ⟨x₀, hx₀⟩ := htail ε hε
  refine ⟨max x₀ 1, (hx₀ (max x₀ 1) (le_max_left _ _)).mono fun n hn => le_trans ?_ hn⟩
  exact le_mul_of_one_le_left' (one_le_pow₀ (by exact_mod_cast le_max_right x₀ 1))

end Book

/-! ### The empirical process -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **Lemma 2.3.9, first assertion, for the empirical process** (p. 177, with
`Zᵢ(f) = f(Xᵢ) − Pf`, p. 178): for an i.i.d. sequence with law `P` and a pointwise measurable
class `𝓕` (Example 2.3.4, p. 174) with an integrable envelope, if `‖𝔾ₙ‖_𝓕` is stochastically
bounded and `t² P(‖f(X₀) − Pf‖_𝓕 > t) → 0`, then `x² sup_n P(‖𝔾ₙ‖_𝓕 > x) → 0`.

The book's hypothesis (weak convergence to a tight Gaussian limit) gives both conditions (see
`IsDonskerL2.tendsto_sq_mul_iSup_measure_lt_empProcSup`). -/
theorem tendsto_sq_mul_iSup_measure_lt_empProcSup (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0))
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) < empProcSup (μ.map (X 0)) 𝓕 (fun i : Fin n => X i ω)} ≤ ε) :
    Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 *
      ⨆ n : ℕ, μ {ω | (x : ℝ≥0∞) < empProcSup (μ.map (X 0)) 𝓕 (fun i : Fin n => X i ω)})
      atTop (𝓝 0) := by
  set P := μ.map (X 0)
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have : Countable 𝓖 := h𝓖c.to_subtype
  have hlaw : ∀ i, μ.map (X i) = P := fun i => (hid i).map_eq
  have heq : ∀ n (y : Fin n → 𝒳), empProcSup P 𝓕 y = empProcSup P 𝓖 y := fun n y =>
    empProcSup_eq_of_pointwise h𝓖𝓕 (fun f hf => (h𝓕m f hf).aestronglyMeasurable) happrox
      hGi hG y
  have heq1 : ∀ z, (⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ) = ⨆ g ∈ 𝓖, ‖g z - ∫ y, g y ∂P‖ₑ :=
    iSup_enorm_sub_integral_eq_of_pointwise h𝓖𝓕
      (fun f hf => (h𝓕m f hf).aestronglyMeasurable) happrox hGi hG
  have hm𝓖 : ∀ g ∈ 𝓖, Measurable g := fun g hg => h𝓕m g (h𝓖𝓕 hg)
  set Z := centeredEval P 𝓖 X
  obtain ⟨hZm, hZ, hZid, -⟩ := centeredEval_iid hX hind hid hm𝓖 hGi fun g hg => hG g (h𝓖𝓕 hg)
  have hN := isSupNormLike_supNorm (T := 𝓖)
  have hFm := measurable_empProcSup (P := P) h𝓖c hm𝓖
  have hsup : ∀ ω, supNorm (Z 0 ω) = ⨆ g ∈ 𝓖, ‖g (X 0 ω) - ∫ y, g y ∂P‖ₑ := fun ω => by
    simp only [supNorm, Z, centeredEval]
    rw [iSup_subtype']
  -- the measures agree for `n ≥ 1`
  have hconv : ∀ n, 1 ≤ n → ∀ M : ℝ≥0∞, μ {ω | M < empProcSup P 𝓕 (fun i : Fin n => X i ω)} =
      μ {ω | M * ENNReal.ofReal √(n : ℝ) < supNorm (partialSum Z n ω)} := fun n hn M => by
    simp_rw [heq]
    rw [← measure_sample_succ_eq hX hind hlaw (hFm n), setOf_lt_empProcSup_succ_eq 𝓖 hn]
  have hwm' : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < supNorm (Z 0 ω)})
      atTop (𝓝 0) := by
    simp_rw [hsup, ← heq1]; exact hwm
  have hsb' : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < supNorm (partialSum Z n ω)} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hsb ε hε
    refine ⟨M, ?_⟩
    filter_upwards [hM, eventually_ge_atTop 1] with n h hn
    rwa [← hconv n hn]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sq_mul_iSup_measure_lt_partialSum hN hZm hZ hZid hwm' hsb') (fun _ => zero_le)
    fun x => mul_le_mul_right (iSup_le fun n => ?_) _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {ω | (x : ℝ≥0∞) < empProcSup P 𝓕 (fun i : Fin 0 => X i ω)} = ∅ := by
      ext ω; simp [empProcSup, empProc]
    rw [this, measure_empty]; exact zero_le
  · rw [hconv n hn]
    exact le_iSup (fun n : ℕ => μ {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) <
      supNorm (partialSum Z n ω)}) n

end EmpProc

/-! ### Donsker classes -/

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Lemma 2.3.9, first assertion, for `IsDonskerL2` classes** (p. 177): for a pointwise
measurable class with an integrable envelope satisfying the library's `L₂(P)` Donsker property,
`x² sup_n P(‖𝔾ₙ‖_𝓕 > x) → 0` on the canonical space. Stochastic boundedness comes from the
uniform mean bound `IsDonskerL2.exists_lintegral_empProcSup_le` and the weak second moment from
Corollary 2.3.13 (`tendsto_sq_mul_measure_lt_iSup_centered_of_donsker`). -/
theorem IsDonskerL2.tendsto_sq_mul_iSup_measure_lt_empProcSup {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 *
      ⨆ n : ℕ, canonLaw P {ω | (x : ℝ≥0∞) < empProcSup P 𝓕 (fun i : Fin n => canonSample i ω)})
      atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := hD.exists_lintegral_empProcSup_le hpm hGi hG
  obtain ⟨hf2, hnet, haec⟩ := hD
  have hmap := map_canonSample P 0
  have hwm := tendsto_sq_mul_measure_lt_iSup_centered_of_donsker (μ := canonLaw P)
    (X := canonSample) measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) hpm (G := G) (by rw [hmap]; exact hGi) hG
    (by rw [hmap]; exact hf2) (by rw [hmap]; exact hnet) (by rw [hmap]; exact haec)
  have hFm := measurable_empProcSup_of_pointwise (P := P) hpm hGi hG
  have hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      canonLaw P {ω | (M : ℝ≥0∞) <
        empProcSup ((canonLaw P).map (canonSample 0)) 𝓕
          (fun i : Fin n => canonSample i ω)} ≤ ε := by
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
    set M : ℝ≥0 := (ENNReal.ofReal C / ε).toNNReal + 1
    have hMε : ENNReal.ofReal C / ε ≤ M := by
      have hne : ENNReal.ofReal C / ε ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hε.ne'
      calc ENNReal.ofReal C / ε = ((ENNReal.ofReal C / ε).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal hne).symm
        _ ≤ M := by simp [M]
    have hM0 : (M : ℝ≥0∞) ≠ 0 := by simp [M]
    refine ⟨M, Eventually.of_forall fun n => ?_⟩
    rw [hmap]
    calc canonLaw P {ω | (M : ℝ≥0∞) < empProcSup P 𝓕 (fun i : Fin n => canonSample i ω)}
        ≤ canonLaw P {ω | (M : ℝ≥0∞) ≤ empProcSup P 𝓕 (fun i : Fin n => canonSample i ω)} :=
          measure_mono fun ω (hω : (M : ℝ≥0∞) < _) => hω.le
      _ ≤ (∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => canonSample i ω) ∂canonLaw P) / M :=
          meas_ge_le_lintegral_div ((hFm n).comp
            (measurable_pi_iff.2 fun i => measurable_canonSample i)).aemeasurable hM0
            ENNReal.coe_ne_top
      _ ≤ ENNReal.ofReal C / M := by gcongr; exact hC n
      _ ≤ ε := by
          rw [ENNReal.div_le_iff hM0 ENNReal.coe_ne_top]
          calc ENNReal.ofReal C = ENNReal.ofReal C / ε * ε :=
                (ENNReal.div_mul_cancel hε.ne' hεt).symm
            _ ≤ M * ε := by gcongr
            _ = ε * M := mul_comm _ _
  have h := EmpiricalProcess.tendsto_sq_mul_iSup_measure_lt_empProcSup (μ := canonLaw P)
    (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm
    (by rw [hmap]; exact hGi) hG hwm hsb
  rwa [hmap] at h

/-- **Lemma 2.3.9, first assertion, for `P`-Donsker classes** (p. 177): a pointwise measurable
`P`-Donsker class (`IsDonsker`) of square-integrable functions with an integrable envelope
satisfies `x² sup_n P(‖𝔾ₙ‖_𝓕 > x) → 0`. Through `IsDonsker.isDonskerL2`. The hypothesis `hf2`
(members in `L₂(P)`) is added: the book obtains finite variances from the marginal convergence
to a Gaussian limit (p. 177). -/
theorem IsDonsker.tendsto_sq_mul_iSup_measure_lt_empProcSup {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    Tendsto (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2 *
      ⨆ n : ℕ, canonLaw P {ω | (x : ℝ≥0∞) < empProcSup P 𝓕 (fun i : Fin n => canonSample i ω)})
      atTop (𝓝 0) :=
  (hD.isDonskerL2 hpm.1 hf2 fun _ hf => abs_integral_le_integral_of_envelope hGi hG hf)
    |>.tendsto_sq_mul_iSup_measure_lt_empProcSup hpm hGi hG

end Donsker

end EmpiricalProcess
