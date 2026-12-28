/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Classes

/-!
# Corollary 2.7.3 with the optimized weights

van der Vaart and Wellner (2023), Corollary 2.7.3 (pp. 225–226). The bracket construction over a
countable partition is `lpBracketingNumber_le_of_partition` (`Bracketing/Classes.lean`). This file
adds the last step of the book's proof: the choice of the weights

  `a_j^{V+r} = λ(𝒳_j¹) M_j^V / Q(𝒳_j)`

(p. 226), which makes both series of the proof equal to
`S = Σ_j λ(𝒳_j¹)^{r/(V+r)} M_j^{Vr/(V+r)} Q(𝒳_j)^{V/(V+r)}`, so that brackets of `L_r(Q)`-size
`2ε S^{1/r}` and log-cardinality at most `K ε^{-V} S` exist.

## Main results

* `partitionWeight`, `partitionTerm`: the weight `a_j` and the summand of `S`.
* `partitionWeight_rpow_mul`, `mul_div_partitionWeight_rpow`: the two identities
  `a^r q = λ^{r/(V+r)} M^{Vr/(V+r)} q^{V/(V+r)} = λ (M/a)^V`.
* `lpBracketingNumber_le_of_partition_weights`: **Corollary 2.7.3, optimized form.** If, on each
  cell `j` of a finite set `J₀`, the class has a uniform `ε a_j`-net `S_j` with
  `log #S_j ≤ K λ_j (M_j/(ε a_j))^V` (Theorem 2.7.1 with `V ≥ d/α`, as in the book) and
  `|f| ≤ ε a_j` on the other cells, then
  `log N_[](η, 𝓕, L_r(Q)) ≤ K ε^{-V} S` for every `η > 2ε S^{1/r}`. Writing `η = 2ε S^{1/r}`
  this is the book's `log N_[](η) ≲ (1/η)^V S^{(V+r)/r}`.

## Deviations from the book

* `λ(𝒳_j¹)` is an arbitrary positive number `λ_j` and `M_j > 0`; every cell is assumed to have
  positive `Q`-mass (for a null cell the book's weight is undefined; such cells can be merged into
  a neighbour beforehand). The bound for each cell's net is a hypothesis: Theorem 2.7.1 is in the
  library only for `α ≤ 1` (`Bracketing/Classes.lean`). The book's `J₀ = {j : ε a_j ≤ M_j}`
  (where `|f| ≤ M_j < ε a_j` elsewhere) is left to the user, who must also make `J₀` finite;
  for the book's choice this holds when `S < ∞`, because each `j ∈ J₀` contributes
  `λ_j (M_j/a_j)^V ≥ λ_j ε^V` to `S` and `λ(𝒳_j¹)` is at least the volume of a unit ball.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

/-! ### The weights -/

/-- The weight `a = (λ M^V / q)^{1/(V+r)}` of Corollary 2.7.3 (p. 226). -/
noncomputable def partitionWeight (V r lam M q : ℝ) : ℝ := (lam * M ^ V / q) ^ (1 / (V + r))

/-- The summand `λ^{r/(V+r)} M^{Vr/(V+r)} q^{V/(V+r)}` of Corollary 2.7.3 (p. 225). -/
noncomputable def partitionTerm (V r lam M q : ℝ) : ℝ :=
  lam ^ (r / (V + r)) * M ^ (V * r / (V + r)) * q ^ (V / (V + r))

section Weights

variable {V r lam M q : ℝ}

theorem partitionWeight_pos (hlam : 0 < lam) (hM : 0 < M) (hq : 0 < q) :
    0 < partitionWeight V r lam M q := by
  unfold partitionWeight; positivity

theorem partitionTerm_nonneg (hlam : 0 ≤ lam) (hM : 0 ≤ M) (hq : 0 ≤ q) :
    0 ≤ partitionTerm V r lam M q := by
  unfold partitionTerm; positivity

/-- The first series of the proof of Corollary 2.7.3 (p. 226): `a^r q = λ^{r/(V+r)}
M^{Vr/(V+r)} q^{V/(V+r)}`. -/
theorem partitionWeight_rpow_mul (hV : 0 < V) (hr : 0 < r) (hlam : 0 < lam) (hM : 0 < M)
    (hq : 0 < q) : partitionWeight V r lam M q ^ r * q = partitionTerm V r lam M q := by
  have hVr : V + r ≠ 0 := by positivity
  have hw : 0 < lam * M ^ V / q := by positivity
  set x := r / (V + r) with hx
  have h1 : partitionWeight V r lam M q ^ r = (lam * M ^ V / q) ^ x := by
    unfold partitionWeight
    rw [← Real.rpow_mul hw.le, hx]
    congr 1
    field_simp
  have h2 : (lam * M ^ V / q) ^ x = lam ^ x * M ^ (V * x) / q ^ x := by
    rw [Real.div_rpow (by positivity) hq.le, Real.mul_rpow hlam.le (by positivity),
      ← Real.rpow_mul hM.le]
  have h3 : q ^ (V / (V + r)) = q / q ^ x := by
    rw [show V / (V + r) = 1 - x by rw [hx]; field_simp; ring, Real.rpow_sub hq, Real.rpow_one]
  have hqx : q ^ x ≠ 0 := by positivity
  rw [h1, h2]
  unfold partitionTerm
  rw [h3, ← hx, show V * x = V * r / (V + r) by rw [hx]; ring]
  field_simp

/-- The second series of the proof of Corollary 2.7.3 (p. 226): `λ (M/a)^V = λ^{r/(V+r)}
M^{Vr/(V+r)} q^{V/(V+r)}`. -/
theorem mul_div_partitionWeight_rpow (hV : 0 < V) (hr : 0 < r) (hlam : 0 < lam) (hM : 0 < M)
    (hq : 0 < q) : lam * (M / partitionWeight V r lam M q) ^ V = partitionTerm V r lam M q := by
  have hVr : V + r ≠ 0 := by positivity
  have hw : 0 < lam * M ^ V / q := by positivity
  set y := V / (V + r) with hy
  have ha : 0 < partitionWeight V r lam M q := partitionWeight_pos hlam hM hq
  have h1 : partitionWeight V r lam M q ^ V = lam ^ y * M ^ (V * y) / q ^ y := by
    unfold partitionWeight
    rw [← Real.rpow_mul hw.le, show 1 / (V + r) * V = y by rw [hy]; field_simp,
      Real.div_rpow (by positivity) hq.le, Real.mul_rpow hlam.le (by positivity),
      ← Real.rpow_mul hM.le]
  have h2 : lam ^ (r / (V + r)) = lam / lam ^ y := by
    rw [show r / (V + r) = 1 - y by rw [hy]; field_simp; ring, Real.rpow_sub hlam,
      Real.rpow_one]
  have h3 : M ^ (V * r / (V + r)) = M ^ V / M ^ (V * y) := by
    rw [show V * r / (V + r) = V - V * y by rw [hy]; field_simp; ring, Real.rpow_sub hM]
  have hly : lam ^ y ≠ 0 := by positivity
  have hMy : M ^ (V * y) ≠ 0 := by positivity
  have hqy : q ^ y ≠ 0 := by positivity
  rw [Real.div_rpow hM.le ha.le, h1]
  unfold partitionTerm
  rw [h2, h3, ← hy]
  field_simp

end Weights

/-! ### Corollary 2.7.3, optimized form -/

section Partition

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {J : Type*} [MeasurableSpace J]
  [MeasurableSingletonClass J] [Countable J]

/-- **Corollary 2.7.3 with the optimized weights** (van der Vaart and Wellner 2023,
pp. 225–226). Let `κ : 𝒳 → J` index a countable measurable partition into cells
`𝒳_j = κ⁻¹{j}` of positive `Q`-mass `q_j` (`Q` a finite measure), let `λ_j, M_j > 0`, `V > 0`,
`r ≥ 1`, and let `a_j = partitionWeight V r λ_j M_j q_j`, so that `a_j^{V+r} = λ_j M_j^V / q_j`.
Suppose that `S = Σ_j λ_j^{r/(V+r)} M_j^{Vr/(V+r)} q_j^{V/(V+r)}` is finite, and that for some
`ε > 0`, `K ≥ 0` and finite `J₀`:
* for `j ∈ J₀`, the class has a uniform `ε a_j`-net `S_j` on `𝒳_j` (measurable centers in
  `L_r(Q)`) with `log #S_j ≤ K λ_j (M_j/(ε a_j))^V` (the book's Theorem 2.7.1 bound with
  `V ≥ d/α` and `λ_j = λ(𝒳_j¹)`);
* for `j ∉ J₀`, `|f| ≤ ε a_j` on `𝒳_j` for every `f` in the class.
Then `log N_[](η, 𝓕, L_r(Q)) ≤ K ε^{-V} S` for every `η > 2εS^{1/r}`; the book's display at
equality uses brackets of size exactly `η`, while brackets here have size strictly below the
radius (Definition 2.1.6). In terms of `η`, `K ε^{-V} S` is about `K 2^V η^{-V} S^{(V+r)/r}`.

Deviations: see the module docstring (positive cell masses, the per-cell nets as hypotheses,
`J₀` finite). `Q` need only be a finite measure (the book takes a probability measure), which is
a generalization. `S < ∞` (`hS : Summable …`) is an extra hypothesis, harmless since the bound is
vacuous otherwise. -/
theorem lpBracketingNumber_le_of_partition_weights {Q : Measure 𝒳} [IsFiniteMeasure Q]
    {F : Set (𝒳 → ℝ)} {κ : 𝒳 → J} (hκ : Measurable κ) {V r : ℝ} (hV : 0 < V) (hr : 1 ≤ r)
    (lam M : J → ℝ) (hlam : ∀ j, 0 < lam j) (hM : ∀ j, 0 < M j)
    (hQ : ∀ j, 0 < Q (κ ⁻¹' {j}))
    (hS : Summable fun j => partitionTerm V r (lam j) (M j) (Q (κ ⁻¹' {j})).toReal)
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (J₀ : Finset J) (S : J → Finset (𝒳 → ℝ))
    (hSm : ∀ j ∈ J₀, ∀ g ∈ S j, Measurable g)
    (hSL : ∀ j ∈ J₀, ∀ g ∈ S j, MemLp g (ENNReal.ofReal r) Q)
    (hnet : ∀ f ∈ F, ∀ j ∈ J₀, ∃ g ∈ S j, ∀ x, κ x = j →
      |f x - g x| ≤ ε * partitionWeight V r (lam j) (M j) (Q (κ ⁻¹' {j})).toReal)
    (hlogS : ∀ j ∈ J₀, log (S j).card ≤
      K * lam j * (M j / (ε * partitionWeight V r (lam j) (M j) (Q (κ ⁻¹' {j})).toReal)) ^ V)
    (hout : ∀ f ∈ F, ∀ x, κ x ∉ J₀ →
      |f x| ≤ ε * partitionWeight V r (lam (κ x)) (M (κ x)) (Q (κ ⁻¹' {κ x})).toReal)
    {η : ℝ≥0∞} (hη : ENNReal.ofReal
      (2 * ε * (∑' j, partitionTerm V r (lam j) (M j) (Q (κ ⁻¹' {j})).toReal) ^ (1 / r)) < η) :
    ∃ N : ℕ, lpBracketingNumber Q (ENNReal.ofReal r) η F ≤ N ∧
      log N ≤ K * ε ^ (-V) * ∑' j, partitionTerm V r (lam j) (M j) (Q (κ ⁻¹' {j})).toReal := by
  classical
  have hr0 : 0 < r := by linarith
  set q : J → ℝ := fun j => (Q (κ ⁻¹' {j})).toReal with hqdef
  have hq : ∀ j, 0 < q j := fun j => ENNReal.toReal_pos (hQ j).ne' (measure_ne_top _ _)
  set a : J → ℝ := fun j => partitionWeight V r (lam j) (M j) (q j) with hadef
  have ha : ∀ j, 0 < a j := fun j => partitionWeight_pos (hlam j) (hM j) (hq j)
  set T : J → ℝ := fun j => partitionTerm V r (lam j) (M j) (q j) with hTdef
  have hT0 : ∀ j, 0 ≤ T j := fun j =>
    partitionTerm_nonneg (hlam j).le (hM j).le (hq j).le
  set Ssum := ∑' j, T j with hSsum
  have hSsum0 : 0 ≤ Ssum := tsum_nonneg hT0
  have hp0 : ENNReal.ofReal r ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hr0
  have hptop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  -- the size of the brackets
  have hsize : eLpNorm (fun x => ε * a (κ x)) (ENNReal.ofReal r) Q =
      ENNReal.ofReal (ε * Ssum ^ (1 / r)) := by
    rw [eLpNorm_comp_cell hκ (fun j => ε * a j) (fun j => (mul_pos hε (ha j)).le) hp0 hptop,
      hpr]
    have hterm : ∀ j, ENNReal.ofReal (ε * a j) ^ r * Q (κ ⁻¹' {j}) =
        ENNReal.ofReal (ε ^ r * T j) := by
      intro j
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q (κ ⁻¹' {j})),
        ENNReal.ofReal_rpow_of_nonneg (mul_pos hε (ha j)).le hr0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hε (ha j)).le _)]
      congr 1
      rw [Real.mul_rpow hε.le (ha j).le, mul_assoc]
      congr 1
      exact partitionWeight_rpow_mul hV hr0 (hlam j) (hM j) (hq j)
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := hT0 j; positivity)
      (hS.mul_left _), tsum_mul_left, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by positivity), Real.mul_rpow (by positivity) hSsum0, ← Real.rpow_mul hε.le,
      mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hwL : MemLp (fun x => ε * a (κ x)) (ENNReal.ofReal r) Q := by
    rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hr0).ne', hsize]; exact ENNReal.ofReal_lt_top
  have hN := lpBracketingNumber_le_of_partition (Q := Q) (p := ENNReal.ofReal r) (F := F) hκ J₀
    S hSm (fun j hj g hg => (hSL j hj g hg).eLpNorm_lt_top) (fun j => ε * a j)
    (fun j => (mul_pos hε (ha j)).le) hwL.eLpNorm_lt_top hnet hout (η := η) (by
      rw [hsize, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← mul_assoc]
      exact hη)
  refine ⟨∏ j ∈ J₀, (S j).card, by exact_mod_cast hN, ?_⟩
  have hRHS : 0 ≤ K * ε ^ (-V) * Ssum :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hε.le _)) hSsum0
  by_cases h0 : ∀ j ∈ J₀, (S j).card ≠ 0
  · push_cast
    rw [Real.log_prod (fun j hj => by exact_mod_cast h0 j hj)]
    have hterm : ∀ j, K * lam j * (M j / (ε * a j)) ^ V = K * ε ^ (-V) * T j := by
      intro j
      rw [show M j / (ε * a j) = ε⁻¹ * (M j / a j) by field_simp,
        Real.mul_rpow (by positivity) (div_pos (hM j) (ha j)).le, Real.inv_rpow hε.le,
        ← Real.rpow_neg hε.le]
      have := mul_div_partitionWeight_rpow hV hr0 (hlam j) (hM j) (hq j)
      simp only [hTdef, hadef]
      rw [← this]
      ring
    calc ∑ j ∈ J₀, log ((S j).card : ℝ) ≤ ∑ j ∈ J₀, K * lam j * (M j / (ε * a j)) ^ V :=
          Finset.sum_le_sum hlogS
      _ = K * ε ^ (-V) * ∑ j ∈ J₀, T j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hterm j
      _ ≤ K * ε ^ (-V) * Ssum :=
          mul_le_mul_of_nonneg_left (hS.sum_le_tsum J₀ fun j _ => hT0 j) (by positivity)
  · push Not at h0
    obtain ⟨j, hj, hcard⟩ := h0
    rw [Finset.prod_eq_zero hj hcard]
    simpa using hRHS

end Partition

end EmpiricalProcess
