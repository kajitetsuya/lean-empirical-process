/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Bernstein
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Chaining with weak-`L₂` brackets along admissible partitions

van der Vaart and Wellner (2023), §2.11.2, proof of Theorems 2.11.9 and 2.11.11 (pp. 307–310):
the chaining argument for sums of independent processes whose oscillations over the sets of a
nested sequence of partitions are bounded in the weak-`L₂` sense,

`sup_{x>0} x² ∑ᵢ P*(sup_{s,t ∈ 𝓕_{qj}} |Zᵢ(s) − Zᵢ(t)| > x) ≤ r²`.

Here the chaining is carried out at a fixed `n`, for *admissible* nested partitions (the `j`th
partition has at most `e^{2ʲ} − 1` sets, as in the definition of `γ₂`, p. 160) whose sets carry
radii `rⱼ(t)` that bound both the weak-`L₂` oscillations and the `L₂` distances
`∑ᵢ E (Zᵢ(s) − Zᵢ(t))²` inside the set.

## Main declarations

* `sum_lintegral_indicator_le_of_weakL2`: the truncated first moment of a weak-`L₂` array,
  `∑ᵢ E Dᵢ 1{Dᵢ > a} ≤ 2 r²/a` (the inequality the book takes from Problem 2.5.5).
* `measure_lt_abs_sum_sub_integral_le_of_abs_le`: Bernstein's inequality (Lemma 2.2.10) for
  independent variables bounded by `M` with `∑ᵢ E Yᵢ² ≤ V`.
* `WeakBracketChain`: the data of the chaining (labelings `c j : T → ℕ` of nested admissible
  partitions, radii `r`, measurable oscillation majorants `D`).
* `WeakBracketChain.measure_exists_lt_abs_le`: **the chaining inequality**: if the oscillations
  at level `j₀` are at most `a_{j₀} = r_{j₀}/√(2^{j₀+1})` and
  `∑_{j₀ < j ≤ Q} (r_{j−1}(t) + r_j(t)) 2^{j/2} ≤ B` for all `t` and `Q`, then for `u ≥ 1`
  `P(∃ t : |∑ᵢ (Uᵢ(t) − E Uᵢ(t))| > 12 u B) ≤ ∑ⱼ 4 e^{(1−u) 2ʲ}`, where
  `Uᵢ(t) = Zᵢ(t) − Zᵢ(π_{j₀} t)` and `π_{j₀} t` is the chosen point of the set containing `t`.
* `exists_tsum_ofReal_four_mul_exp_lt`: the bound `∑ⱼ 4 e^{(1−u) 2ʲ}` is small for large `u`.

The theorems that use the chaining inequality are in
`EmpiricalProcess.Donsker.MajorizingBracketCLT` (partition form of Theorem 2.11.11) and
`EmpiricalProcess.Donsker.GaussianDominatedCLT` (Theorem 2.11.11). Non-vacuity examples for
those theorems (`partitionCondition_bool_example`, `partitionCondition_unit_example`) are in the
latter file; through them the chaining data of this file are realized.

## The argument and how it differs from the book

The decomposition (2.11.19) of the book, with truncation levels `a_j` and the indicators
`A_{j−1}`, `B_j`, is used verbatim (`sub_rep_eq_sum`). The book's truncation levels are
`a_q f = 2^{−q}/√(log(1/μ(𝓕_{q+1} f)))` for a majorizing measure `μ`; they depend on the set at
level `q + 1`, so `B_q f` is constant on the sets of level `q + 1`, not of level `q` as the book
states (p. 308). With a nonuniform `μ` the union bound for the `B`-term at level `q` then costs
`log(1/μ(𝓕_{q+1} f))` against a summand bound `a_{q−1} f`, whose product with it is not
controlled by the chaining sum when `μ(𝓕_{q+1} f) ≪ μ(𝓕_q f)`. Here the partitions are
admissible and the weights uniform (`log` of the number of sets is `2ʲ`, which doubles from level
to level), the truncation level `a_j(t) = r_j(t)/√(2^{j+1})` depends only on the set of level `j`,
and the cell-dependent radii `r_j(t)` carry the nonuniformity instead. The final estimate is the
tail form of the union bound (Bernstein's inequality with `x = 2√(V s) + 4 M s`, `s = u 2ʲ`)
rather than the book's expectation form through Lemma 2.11.17; it needs no measurability of
suprema, since the event `{∃ t : …}` is covered by countably many measurable events. The book's
partition form also assumes `∑ᵢ E(Zᵢ(s) − Zᵢ(t))² ≤ r²` only through the `L₂` hypothesis of the
theorem; it is a separate field here (`L2`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped ENNReal NNReal Nat

/-! ### Two inequalities -/

section Inequalities

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `{t < D 1{D > a}} = {max t a < D}` for `t > 0`. -/
theorem setOf_lt_indicator_eq {D : ℝ} {a t : ℝ} (ht : 0 < t) :
    (t < {z : ℝ | a < z}.indicator id D) ↔ max t a < D := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, id, max_lt_iff]
  split_ifs with h
  · exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
  · exact ⟨fun h' => absurd h' (not_lt.2 ht.le), fun h' => absurd h'.2 h⟩

/-- `∫_{(0, ∞)} r²/max(t, a)² dt = 2 r²/a` for `a > 0`. -/
theorem lintegral_Ioi_ofReal_div_max_sq {r a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 / max t a ^ 2) =
      ENNReal.ofReal (2 * r ^ 2 / a) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (r ^ 2 / max t a ^ 2) =
      ENNReal.ofReal (r ^ 2 / a) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc
      (g := fun _ => ENNReal.ofReal (r ^ 2 / a ^ 2)) (fun t ht => by
        rw [max_eq_right ht.2])]
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h2 : ∫⁻ t in Ioi a, ENNReal.ofReal (r ^ 2 / max t a ^ 2) =
      ENNReal.ofReal (r ^ 2 / a) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := fun t => ENNReal.ofReal (r ^ 2 * t ^ (-2 : ℝ))) (fun t ht => by
        rw [max_eq_left (le_of_lt ht)]
        congr 1
        have ht0 : 0 < t := ha.trans ht
        rw [Real.rpow_neg ht0.le, div_eq_mul_inv]
        norm_num)]
    have hint : IntegrableOn (fun t : ℝ => r ^ 2 * t ^ (-2 : ℝ)) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht => by have := ha.trans ht; positivity), integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) ha]
    congr 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Truncated first moments of a weak-`L₂` array** (the inequality behind Problem 2.5.5 as
used on p. 308): if `x² ∑ᵢ Qᵢ(Dᵢ > x) ≤ r²` for every `x > 0` and `a > 0`, then
`∑ᵢ E Dᵢ 1{Dᵢ > a} ≤ 2 r²/a`. The proof is the layer-cake formula. -/
theorem sum_lintegral_indicator_le_of_weakL2 {ι : Type*} (s : Finset ι)
    (Q : ι → Measure 𝒳) (D : ι → 𝒳 → ℝ) (hDm : ∀ i, Measurable (D i))
    {r a : ℝ} (ha : 0 < a)
    (hweak : ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i ∈ s, Q i {y | x < D i y} ≤
      ENNReal.ofReal (r ^ 2)) :
    ∑ i ∈ s, ∫⁻ y, ENNReal.ofReal ({z : ℝ | a < z}.indicator id (D i y)) ∂Q i ≤
      ENNReal.ofReal (2 * r ^ 2 / a) := by
  have hmeas : ∀ i, Measurable fun y => {z : ℝ | a < z}.indicator id (D i y) := fun i =>
    (measurable_id.indicator measurableSet_Ioi).comp (hDm i)
  have hlc : ∀ i ∈ s, ∫⁻ y, ENNReal.ofReal ({z : ℝ | a < z}.indicator id (D i y)) ∂Q i =
      ∫⁻ t in Ioi (0 : ℝ), Q i {y | max t a < D i y} := by
    intro i _
    rw [lintegral_eq_lintegral_meas_lt (Q i) (ae_of_all _ fun y => ?_) (hmeas i).aemeasurable]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      congr 1
      ext y
      exact setOf_lt_indicator_eq ht
    · simp only [Pi.zero_apply, Set.indicator_apply, Set.mem_ofPred_eq, id]
      split_ifs with h
      · exact ha.le.trans h.le
      · exact le_rfl
  rw [Finset.sum_congr rfl hlc]
  have hanti : ∀ i, Measurable fun t : ℝ => Q i {y | max t a < D i y} := by
    intro i
    refine Antitone.measurable fun t t' htt' => measure_mono fun y hy => ?_
    exact lt_of_le_of_lt (max_le_max htt' le_rfl) hy
  rw [← lintegral_finsetSum' s fun i _ => (hanti i).aemeasurable,
    ← lintegral_Ioi_ofReal_div_max_sq (r := r) ha]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hx : 0 < max t a := lt_max_of_lt_right ha
  have h := hweak (max t a) hx
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp; positivity)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact h

/-- **Bernstein's inequality for bounded summands** (Lemma 2.2.10, p. 152, with the moment
condition checked for `|Yᵢ| ≤ M`): for independent variables with `|Yᵢ| ≤ M`, `M > 0`, and
`∑ᵢ E Yᵢ² ≤ V`, `P(|∑ᵢ (Yᵢ − EYᵢ)| > x) ≤ 2 exp(−½ x²/(V + M x))` for `x > 0`. -/
theorem measure_lt_abs_sum_sub_integral_le_of_abs_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {Y : ι → Ω → ℝ} (hind : iIndepFun Y μ)
    (hY : ∀ i, Measurable (Y i)) {M V : ℝ} (hM : 0 < M) (hV0 : 0 ≤ V) (hb : ∀ i ω, |Y i ω| ≤ M)
    (hV : ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal V) {x : ℝ} (hx : 0 < x) :
    μ {ω | x < |∑ i, (Y i ω - μ[Y i])|} ≤
      ENNReal.ofReal (2 * exp (-(1 / 2) * (x ^ 2 / (V + M * x)))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : {ω | x < |∑ i, (Y i ω - μ[Y i])|} = ∅ := by
      ext ω
      simp [Finset.univ_eq_empty, hx.le.not_gt]
    rw [this, measure_empty]
    exact zero_le
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set S : ℝ≥0∞ := ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ with hS
  have hSt : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  set v : ℝ := S.toReal / n with hv
  have hv0 : 0 ≤ v := by positivity
  have hnv : n * v ≤ V := by
    rw [hv, mul_div_cancel₀ _ hn0.ne']
    exact ENNReal.toReal_le_of_le_ofReal hV0 hV
  have hmom : ∀ m : ℕ, 2 ≤ m → (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤
      ENNReal.ofReal (m ! * M ^ (m - 2) * v / 2) := by
    intro m hm
    have hpt : ∀ i ω, ‖Y i ω‖ₑ ^ m ≤ ENNReal.ofReal (M ^ (m - 2)) * ‖Y i ω‖ₑ ^ 2 := by
      intro i ω
      have hle : ‖Y i ω‖ₑ ≤ ENNReal.ofReal M := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hb i ω)
      calc ‖Y i ω‖ₑ ^ m = ‖Y i ω‖ₑ ^ (m - 2) * ‖Y i ω‖ₑ ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel hm]
        _ ≤ ENNReal.ofReal M ^ (m - 2) * ‖Y i ω‖ₑ ^ 2 := by gcongr
        _ = ENNReal.ofReal (M ^ (m - 2)) * ‖Y i ω‖ₑ ^ 2 := by
            rw [ENNReal.ofReal_pow hM.le]
    have hsum : ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ ≤ ENNReal.ofReal (M ^ (m - 2)) * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← lintegral_const_mul _ ((hY i).enorm.pow_const 2)]
      exact lintegral_mono fun ω => hpt i ω
    have hcard : (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal n := by rw [hn]; simp
    have hfac : (1 : ℝ) ≤ m ! / 2 := by
      have : (2 : ℝ) ≤ m ! := by
        have h2 : (2 : ℕ)! ≤ m ! := Nat.factorial_le hm
        exact_mod_cast (show (2 : ℕ) ≤ m ! from le_trans (by decide) h2)
      linarith
    calc (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂μ
        ≤ (ENNReal.ofReal n)⁻¹ * (ENNReal.ofReal (M ^ (m - 2)) * S) := by
          rw [hcard]; gcongr
      _ = ENNReal.ofReal (M ^ (m - 2) * v) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hSt]
          rw [hv, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_inv_of_pos hn0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal (m ! * M ^ (m - 2) * v / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ M ^ (m - 2) * v := by positivity
          nlinarith
  have h := measure_lt_abs_sum_sub_integral_le hind (fun i => (hY i).aemeasurable) hmom hx
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hn]
  have hd1 : 0 < n * v + M * x := by positivity
  have hd2 : 0 < V + M * x := by positivity
  have h3 : x ^ 2 / (V + M * x) ≤ x ^ 2 / (n * v + M * x) :=
    div_le_div_of_nonneg_left (by positivity) hd1 (by linarith)
  have h4 := Real.exp_le_exp.2
    (by linarith : -(1 / 2) * (x ^ 2 / (n * v + M * x)) ≤ -(1 / 2) * (x ^ 2 / (V + M * x)))
  linarith

/-- **Inverting Bernstein's tail**: for `V ≥ 0`, `M > 0`, `s > 0` and `x = 2√(V s) + 4 M s`,
`2 exp(−½ x²/(V + M x)) ≤ 2 e^{−s}`. -/
theorem two_mul_exp_bernstein_le {V M s : ℝ} (hV : 0 ≤ V) (hM : 0 < M) (hs : 0 < s) :
    2 * exp (-(1 / 2) * ((2 * √(V * s) + 4 * M * s) ^ 2 /
      (V + M * (2 * √(V * s) + 4 * M * s)))) ≤ 2 * exp (-s) := by
  set x := 2 * √(V * s) + 4 * M * s with hx
  have hx0 : 0 < x := by positivity
  have hd : 0 < V + M * x := by positivity
  have hsq : (√(V * s)) ^ 2 = V * s := Real.sq_sqrt (by positivity)
  have h1 : 4 * V * s ≤ x ^ 2 / 2 * 2 := by
    have : 2 * √(V * s) ≤ x := by rw [hx]; nlinarith
    nlinarith [Real.sqrt_nonneg (V * s)]
  have h2 : 4 * M * s * x ≤ x ^ 2 := by
    have : 4 * M * s ≤ x := by rw [hx]; nlinarith [Real.sqrt_nonneg (V * s)]
    nlinarith
  have key : s ≤ (1 / 2) * (x ^ 2 / (V + M * x)) := by
    rw [show (1 / 2 : ℝ) * (x ^ 2 / (V + M * x)) = x ^ 2 / (2 * (V + M * x)) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have : -(1 / 2) * (x ^ 2 / (V + M * x)) ≤ -s := by linarith
  gcongr

end Inequalities

/-! ### Representatives of the sets of nested partitions -/

section Cells

variable {T : Type*}

/-- A chosen point of the set `{s : c j s = c j t}` of the `j`th partition that contains `t`;
it depends only on the label `c j t` (`cellRep_congr`). -/
noncomputable def cellRep (c : ℕ → T → ℕ) (j : ℕ) (t : T) : T :=
  (⟨t, rfl⟩ : ∃ s, c j s = c j t).choose

theorem cellRep_spec (c : ℕ → T → ℕ) (j : ℕ) (t : T) : c j (cellRep c j t) = c j t :=
  (⟨t, rfl⟩ : ∃ s, c j s = c j t).choose_spec

theorem cellRep_congr {c : ℕ → T → ℕ} {j : ℕ} {s t : T} (h : c j s = c j t) :
    cellRep c j s = cellRep c j t := by
  have key : ∀ a b : ℕ, a = b → ∀ (ha : ∃ x, c j x = a) (hb : ∃ x, c j x = b),
      ha.choose = hb.choose := by
    rintro a _ rfl ha hb
    rfl
  exact key _ _ h _ _

/-- Nested labelings: equal labels at level `j` give equal labels at every level `p ≤ j`. -/
theorem label_eq_of_le {c : ℕ → T → ℕ}
    (hnest : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t)
    {p j : ℕ} (hpj : p ≤ j) {s t : T} (h : c j s = c j t) : c p s = c p t := by
  induction j, hpj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ih (hnest j s t h)

end Cells

/-! ### The chaining data -/

variable {T 𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}

/-- **Data for chaining with weak-`L₂` brackets** for independent processes
`Zᵢ(t) = W i (xᵢ) t`, `xᵢ ∼ Qᵢ`, `i < k`:

* nested partitions of `T`, encoded by labelings `c j : T → ℕ` (the sets are the fibers), the
  `j`th with at most `e^{2ʲ} − 1` sets (the admissible partitions of `γ₂`, p. 160);
* positive radii `r j t`, constant on the sets of level `j`;
* measurable majorants `D j i y t` of the oscillations `|W i y s − W i y t|` over the set of level
  `j` containing `t`, constant on that set, nonincreasing in `j`, with weak-`L₂` sums bounded by
  `r j t²`: `x² ∑ᵢ Qᵢ(D j i · t > x) ≤ r j t²` (the third display of Theorem 2.11.11, p. 303, for
  the measurable covers of the oscillations);
* `L₂` distances inside the sets bounded by the radii:
  `∑ᵢ E (W i · s − W i · t)² ≤ r j t²` (the second display of Theorem 2.11.11). -/
structure WeakBracketChain (Q : Fin k → Measure 𝒳) (W : Fin k → 𝒳 → T → ℝ) where
  /-- The labelings of the nested partitions. -/
  c : ℕ → T → ℕ
  nested : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t
  card_le : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)
  /-- The radii of the sets. -/
  r : ℕ → T → ℝ
  r_pos : ∀ j t, 0 < r j t
  r_cell : ∀ j s t, c j s = c j t → r j s = r j t
  /-- The oscillation majorants. -/
  D : ℕ → Fin k → 𝒳 → T → ℝ
  D_meas : ∀ j i t, Measurable fun y => D j i y t
  D_cell : ∀ j i y s t, c j s = c j t → D j i y s = D j i y t
  D_osc : ∀ j i y s t, c j s = c j t → |W i y s - W i y t| ≤ D j i y t
  D_anti : ∀ j i y t, D (j + 1) i y t ≤ D j i y t
  D_weak : ∀ j t (x : ℝ), 0 < x →
    ENNReal.ofReal (x ^ 2) * ∑ i, Q i {y | x < D j i y t} ≤ ENNReal.ofReal (r j t ^ 2)
  W_meas : ∀ i t, Measurable fun y => W i y t
  L2 : ∀ j s t, c j s = c j t →
    ∑ i, ∫⁻ y, ‖W i y s - W i y t‖ₑ ^ 2 ∂Q i ≤ ENNReal.ofReal (r j t ^ 2)

namespace WeakBracketChain

variable {Q : Fin k → Measure 𝒳} {W : Fin k → 𝒳 → T → ℝ} (C : WeakBracketChain Q W)

/-- The truncation level `a_j(t) = r_j(t)/√(2^{j+1})`. -/
noncomputable def lev (j : ℕ) (t : T) : ℝ := C.r j t / √(2 ^ (j + 1))

/-- `(Δ_j t)ᵢ ≤ a_j(t)`. -/
def good (j : ℕ) (i : Fin k) (y : 𝒳) (t : T) : Prop := C.D j i y t ≤ C.lev j t

/-- All levels `p` with `j₀ ≤ p < j` are good: the book's `A_{j−1}`. -/
def pre (j₀ j : ℕ) (i : Fin k) (y : 𝒳) (t : T) : Prop := ∀ p ∈ Finset.Ico j₀ j, C.good p i y t

/-- The chosen point `π_j t`. -/
noncomputable def rep (j : ℕ) (t : T) : T := cellRep C.c j t

open scoped Classical in
/-- `(Z(t) − Z(π_j t)) B_j`. -/
noncomputable def bPiece (j₀ j : ℕ) (i : Fin k) (y : 𝒳) (t : T) : ℝ :=
  if C.pre j₀ j i y t ∧ ¬ C.good j i y t then W i y t - W i y (C.rep j t) else 0

open scoped Classical in
/-- `(Δ_j) B_j`. -/
noncomputable def βPiece (j₀ j : ℕ) (i : Fin k) (y : 𝒳) (t : T) : ℝ :=
  if C.pre j₀ j i y t ∧ ¬ C.good j i y t then C.D j i y t else 0

open scoped Classical in
/-- `(Z(π_j t) − Z(π_{j−1} t)) A_{j−1}`. -/
noncomputable def lPiece (j₀ j : ℕ) (i : Fin k) (y : 𝒳) (t : T) : ℝ :=
  if C.pre j₀ j i y t then W i y (C.rep j t) - W i y (C.rep (j - 1) t) else 0

open scoped Classical in
/-- `(Z(t) − Z(π_q t)) A_q`. -/
noncomputable def ePiece (j₀ q : ℕ) (i : Fin k) (y : 𝒳) (t : T) : ℝ :=
  if C.pre j₀ (q + 1) i y t then W i y t - W i y (C.rep q t) else 0

theorem lev_pos (j : ℕ) (t : T) : 0 < C.lev j t := by
  unfold lev
  have := C.r_pos j t
  positivity

theorem D_nonneg (j : ℕ) (i : Fin k) (y : 𝒳) (t : T) : 0 ≤ C.D j i y t :=
  by simpa using C.D_osc j i y t t rfl

theorem pre_self (j₀ : ℕ) (i : Fin k) (y : 𝒳) (t : T) : C.pre j₀ j₀ i y t := by
  intro p hp
  exact absurd hp (by simp)

theorem pre_succ {j₀ j : ℕ} (h : j₀ ≤ j) (i : Fin k) (y : 𝒳) (t : T) :
    C.pre j₀ (j + 1) i y t ↔ C.pre j₀ j i y t ∧ C.good j i y t := by
  unfold pre
  constructor
  · intro hp
    exact ⟨fun p hp' => hp p (by simp at hp' ⊢; omega), hp j (by simp; omega)⟩
  · rintro ⟨hp, hg⟩ p hp'
    simp at hp'
    rcases eq_or_lt_of_le hp'.2 with h' | h'
    · exact h' ▸ hg
    · exact hp p (by simp; omega)

theorem good_of_pre {j₀ j p : ℕ} (hp : j₀ ≤ p) (hpj : p < j) {i : Fin k} {y : 𝒳} {t : T}
    (h : C.pre j₀ j i y t) : C.good p i y t :=
  h p (by simp; omega)

theorem rep_label (j : ℕ) (t : T) : C.c j (C.rep j t) = C.c j t := cellRep_spec _ _ _

theorem label_rep_of_le {p j : ℕ} (hpj : p ≤ j) (t : T) : C.c p (C.rep j t) = C.c p t :=
  label_eq_of_le C.nested hpj (C.rep_label j t)

theorem D_rep (j : ℕ) (i : Fin k) (y : 𝒳) (t : T) : C.D j i y (C.rep j t) = C.D j i y t :=
  C.D_cell j i y _ _ (C.rep_label j t)

/-- **The decomposition (2.11.19)** at a finite depth `q ≥ j₀`:
`Z(t) − Z(π_{j₀} t) = ∑_{j₀ ≤ j ≤ Q} (Z(t) − Z(π_j t)) B_j + ∑_{j₀ < j ≤ Q} (Z(π_j t) −
Z(π_{j−1} t)) A_{j−1} + (Z(t) − Z(π_Q t)) A_Q`. -/
theorem sub_rep_eq_sum {j₀ q : ℕ} (hq : j₀ ≤ q) (i : Fin k) (y : 𝒳) (t : T) :
    W i y t - W i y (C.rep j₀ t) = ∑ j ∈ Finset.Icc j₀ q, C.bPiece j₀ j i y t +
      ∑ j ∈ Finset.Ioc j₀ q, C.lPiece j₀ j i y t + C.ePiece j₀ q i y t := by
  induction q, hq using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Ioc_self, Finset.sum_empty, add_zero]
    unfold bPiece ePiece
    have hpre := C.pre_self j₀ i y t
    have hsucc := C.pre_succ (le_refl j₀) i y t
    by_cases hg : C.good j₀ i y t
    · rw [ite_eq_right (fun h => h.2 hg), ite_eq_left (hsucc.2 ⟨hpre, hg⟩)]
      ring
    · rw [ite_eq_left ⟨hpre, hg⟩, ite_eq_right (fun h => hg (hsucc.1 h).2)]
      ring
  | succ q hq ih =>
    rw [ih, Finset.sum_Icc_succ_top (by omega), Finset.sum_Ioc_succ_top hq]
    suffices h : C.ePiece j₀ q i y t =
        C.bPiece j₀ (q + 1) i y t + C.lPiece j₀ (q + 1) i y t + C.ePiece j₀ (q + 1) i y t by
      rw [h]
      ring
    unfold bPiece lPiece ePiece
    rw [Nat.add_sub_cancel]
    have hsucc := C.pre_succ (le_trans hq (Nat.le_succ q)) i y t
    by_cases hP : C.pre j₀ (q + 1) i y t
    · by_cases hg : C.good (q + 1) i y t
      · rw [ite_eq_left hP, ite_eq_right (fun h => h.2 hg), ite_eq_left hP,
          ite_eq_left (hsucc.2 ⟨hP, hg⟩)]
        ring
      · rw [ite_eq_left hP, ite_eq_left ⟨hP, hg⟩, ite_eq_left hP,
          ite_eq_right (fun h => hg (hsucc.1 h).2)]
        ring
    · rw [ite_eq_right hP, ite_eq_right (fun h => hP h.1), ite_eq_right hP,
        ite_eq_right (fun h => hP (hsucc.1 h).1)]
      ring

/-! #### Pointwise bounds on the pieces -/

theorem abs_bPiece_le (j₀ j : ℕ) (i : Fin k) (y : 𝒳) (t : T) :
    |C.bPiece j₀ j i y t| ≤ C.βPiece j₀ j i y t := by
  unfold bPiece βPiece
  split_ifs
  · have := C.D_osc j i y t (C.rep j t) (C.rep_label j t).symm
    rwa [C.D_rep] at this
  · simp

theorem βPiece_nonneg (j₀ j : ℕ) (i : Fin k) (y : 𝒳) (t : T) : 0 ≤ C.βPiece j₀ j i y t := by
  unfold βPiece
  split_ifs
  · exact C.D_nonneg _ _ _ _
  · exact le_rfl

theorem βPiece_le {j₀ j : ℕ} (hj : j₀ < j) (i : Fin k) (y : 𝒳) (t : T) :
    C.βPiece j₀ j i y t ≤ C.lev (j - 1) t := by
  unfold βPiece
  split_ifs with h
  · have hg := C.good_of_pre (p := j - 1) (by omega) (by omega) h.1
    have ha := C.D_anti (j - 1) i y t
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at ha
    exact ha.trans hg
  · exact (C.lev_pos _ _).le

theorem βPiece_le_indicator (j₀ j : ℕ) (i : Fin k) (y : 𝒳) (t : T) :
    C.βPiece j₀ j i y t ≤ {z : ℝ | C.lev j t < z}.indicator id (C.D j i y t) := by
  unfold βPiece
  split_ifs with h
  · have : C.lev j t < C.D j i y t := not_le.1 h.2
    simp [this]
  · exact Set.indicator_nonneg (fun z hz => (C.lev_pos j t).le.trans (le_of_lt hz)) _

theorem abs_lPiece_le {j₀ j : ℕ} (hj : j₀ < j) (i : Fin k) (y : 𝒳) (t : T) :
    |C.lPiece j₀ j i y t| ≤ C.lev (j - 1) t := by
  unfold lPiece
  split_ifs with h
  · have hlab : C.c (j - 1) (C.rep j t) = C.c (j - 1) (C.rep (j - 1) t) := by
      rw [C.label_rep_of_le (by omega), C.rep_label]
    have := C.D_osc (j - 1) i y _ _ hlab
    rw [C.D_rep] at this
    exact this.trans (C.good_of_pre (by omega) (by omega) h)
  · simpa using (C.lev_pos _ _).le

theorem abs_lPiece_le_abs (j₀ j : ℕ) (i : Fin k) (y : 𝒳) (t : T) :
    |C.lPiece j₀ j i y t| ≤ |W i y (C.rep j t) - W i y (C.rep (j - 1) t)| := by
  unfold lPiece
  split_ifs
  · exact le_rfl
  · simp

theorem abs_ePiece_le {j₀ q : ℕ} (hq : j₀ ≤ q) (i : Fin k) (y : 𝒳) (t : T) :
    |C.ePiece j₀ q i y t| ≤ C.lev q t := by
  unfold ePiece
  split_ifs with h
  · have := C.D_osc q i y t (C.rep q t) (C.rep_label q t).symm
    rw [C.D_rep] at this
    exact this.trans (C.good_of_pre hq (by omega) h)
  · simpa using (C.lev_pos _ _).le

theorem bPiece_eq_zero {j₀ : ℕ} (htr : ∀ i y t, C.D j₀ i y t ≤ C.lev j₀ t) (i : Fin k)
    (y : 𝒳) (t : T) : C.bPiece j₀ j₀ i y t = 0 := by
  unfold bPiece
  exact ite_eq_right fun h => h.2 (htr i y t)

/-! #### Measurability -/

theorem measurableSet_pre (j₀ j : ℕ) (i : Fin k) (t : T) :
    MeasurableSet {y | C.pre j₀ j i y t} := by
  have : {y | C.pre j₀ j i y t} = ⋂ p ∈ Finset.Ico j₀ j, {y | C.D p i y t ≤ C.lev p t} := by
    ext y
    simp [pre, good]
  rw [this]
  exact Finset.measurableSet_biInter _ fun p _ => measurableSet_le (C.D_meas p i t)
    measurable_const

theorem measurableSet_good (j : ℕ) (i : Fin k) (t : T) :
    MeasurableSet {y | C.good j i y t} :=
  measurableSet_le (C.D_meas j i t) measurable_const

theorem measurable_βPiece (j₀ j : ℕ) (i : Fin k) (t : T) :
    Measurable fun y => C.βPiece j₀ j i y t := by
  unfold βPiece
  exact Measurable.ite ((C.measurableSet_pre j₀ j i t).inter (C.measurableSet_good j i t).compl)
    (C.D_meas j i t) measurable_const

theorem measurable_bPiece (j₀ j : ℕ) (i : Fin k) (t : T) :
    Measurable fun y => C.bPiece j₀ j i y t := by
  unfold bPiece
  exact Measurable.ite ((C.measurableSet_pre j₀ j i t).inter (C.measurableSet_good j i t).compl)
    ((C.W_meas i t).sub (C.W_meas i _)) measurable_const

theorem measurable_lPiece (j₀ j : ℕ) (i : Fin k) (t : T) :
    Measurable fun y => C.lPiece j₀ j i y t := by
  unfold lPiece
  exact Measurable.ite (C.measurableSet_pre j₀ j i t) ((C.W_meas i _).sub (C.W_meas i _))
    measurable_const

theorem measurable_ePiece (j₀ q : ℕ) (i : Fin k) (t : T) :
    Measurable fun y => C.ePiece j₀ q i y t := by
  unfold ePiece
  exact Measurable.ite (C.measurableSet_pre j₀ (q + 1) i t)
    ((C.W_meas i t).sub (C.W_meas i _)) measurable_const

end WeakBracketChain

namespace WeakBracketChain

variable {Q : Fin k → Measure 𝒳} {W : Fin k → 𝒳 → T → ℝ} (C : WeakBracketChain Q W)

/-! #### Invariance on the sets of the partitions -/

theorem label_eq {j : ℕ} {s t : T} (h : C.c j s = C.c j t) {p : ℕ} (hp : p ≤ j) :
    C.c p s = C.c p t :=
  label_eq_of_le C.nested hp h

theorem lev_congr {j : ℕ} {s t : T} (h : C.c j s = C.c j t) : C.lev j s = C.lev j t := by
  unfold lev
  rw [C.r_cell j s t h]

theorem pre_congr {j₀ j : ℕ} {s t : T} (h : C.c j s = C.c j t) (i : Fin k) (y : 𝒳) :
    C.pre j₀ j i y s ↔ C.pre j₀ j i y t := by
  unfold pre good
  refine forall₂_congr fun p hp => ?_
  have hpj : p ≤ j := by simp at hp; omega
  rw [C.D_cell p i y s t (C.label_eq h hpj), C.lev_congr (C.label_eq h hpj)]

theorem good_congr {j : ℕ} {s t : T} (h : C.c j s = C.c j t) (i : Fin k) (y : 𝒳) :
    C.good j i y s ↔ C.good j i y t := by
  unfold good
  rw [C.D_cell j i y s t h, C.lev_congr h]

theorem βPiece_congr {j₀ j : ℕ} {s t : T} (h : C.c j s = C.c j t) (i : Fin k) (y : 𝒳) :
    C.βPiece j₀ j i y s = C.βPiece j₀ j i y t := by
  have hiff : (C.pre j₀ j i y s ∧ ¬C.good j i y s) ↔ (C.pre j₀ j i y t ∧ ¬C.good j i y t) := by
    rw [C.pre_congr h i y, C.good_congr h i y]
  unfold βPiece
  split_ifs with h1 h2 h2
  · exact C.D_cell j i y s t h
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

theorem lPiece_congr {j₀ j : ℕ} {s t : T} (h : C.c j s = C.c j t) (i : Fin k) (y : 𝒳) :
    C.lPiece j₀ j i y s = C.lPiece j₀ j i y t := by
  have hiff := C.pre_congr (j₀ := j₀) h i y
  unfold lPiece rep
  rw [cellRep_congr h, cellRep_congr (C.label_eq h (Nat.sub_le j 1))]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

/-! #### The events of the union bound -/

/-- The Bernstein threshold for the `B`-term at level `j`:
`2 √(V s) + 4 M s` with `V = 2√2 r_{j−1} r_j`, `M = a_{j−1}`, `s = u 2ʲ`. -/
noncomputable def xβ (u : ℝ) (j : ℕ) (t : T) : ℝ :=
  2 * √(2 * √2 * C.r (j - 1) t * C.r j t * (u * 2 ^ j)) + 4 * C.lev (j - 1) t * (u * 2 ^ j)

/-- The Bernstein threshold for the link term at level `j`:
`2 √(V s) + 4 M s` with `V = r_{j−1}²`, `M = a_{j−1}`, `s = u 2ʲ`. -/
noncomputable def xl (u : ℝ) (j : ℕ) (t : T) : ℝ :=
  2 * √(C.r (j - 1) t ^ 2 * (u * 2 ^ j)) + 4 * C.lev (j - 1) t * (u * 2 ^ j)

/-- The exceptional event at level `j` and the set containing `t`. -/
def bad (j₀ : ℕ) (u : ℝ) (j : ℕ) (t : T) : Set (Fin k → 𝒳) :=
  {x | C.xβ u j t < |∑ i, (C.βPiece j₀ j i (x i) t - ∫ y, C.βPiece j₀ j i y t ∂Q i)|} ∪
    {x | C.xl u j t < |∑ i, (C.lPiece j₀ j i (x i) t - ∫ y, C.lPiece j₀ j i y t ∂Q i)|}

theorem bad_congr {j₀ j : ℕ} {u : ℝ} {s t : T} (h : C.c j s = C.c j t) :
    C.bad j₀ u j s = C.bad j₀ u j t := by
  have hr : C.r j s = C.r j t := C.r_cell j s t h
  have hr' : C.r (j - 1) s = C.r (j - 1) t :=
    C.r_cell (j - 1) s t (C.label_eq h (Nat.sub_le j 1))
  have hl : C.lev (j - 1) s = C.lev (j - 1) t := C.lev_congr (C.label_eq h (Nat.sub_le j 1))
  unfold bad xβ xl
  simp only [hr, hr', hl, C.βPiece_congr h, C.lPiece_congr h]

theorem sqrt_two_pow_succ (j : ℕ) : √(2 ^ (j + 1) : ℝ) = √2 * √(2 ^ j) := by
  rw [pow_succ, mul_comm, Real.sqrt_mul (by norm_num)]

theorem lev_sub_one {j : ℕ} (hj : 1 ≤ j) (t : T) : C.lev (j - 1) t = C.r (j - 1) t / √(2 ^ j) := by
  unfold lev
  rw [Nat.sub_add_cancel hj]

/-- `∑ᵢ E βᵢ² ≤ 2√2 r_{j−1} r_j` and `∑ᵢ E βᵢ ≤ 2 r_j²/a_j`. -/
theorem sum_lintegral_βPiece_le {j₀ j : ℕ} (t : T) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (C.βPiece j₀ j i y t) ∂Q i ≤
      ENNReal.ofReal (2 * C.r j t ^ 2 / C.lev j t) := by
  refine le_trans (Finset.sum_le_sum fun i _ => lintegral_mono fun y =>
    ENNReal.ofReal_le_ofReal (C.βPiece_le_indicator j₀ j i y t)) ?_
  exact sum_lintegral_indicator_le_of_weakL2 Finset.univ Q (fun i y => C.D j i y t)
    (fun i => C.D_meas j i t) (C.lev_pos j t) (C.D_weak j t)

theorem sum_lintegral_βPiece_sq_le {j₀ j : ℕ} (hj : j₀ < j) (t : T) :
    ∑ i, ∫⁻ y, ‖C.βPiece j₀ j i y t‖ₑ ^ 2 ∂Q i ≤
      ENNReal.ofReal (2 * √2 * C.r (j - 1) t * C.r j t) := by
  have hpt : ∀ i y, ‖C.βPiece j₀ j i y t‖ₑ ^ 2 ≤
      ENNReal.ofReal (C.lev (j - 1) t) * ENNReal.ofReal (C.βPiece j₀ j i y t) := by
    intro i y
    have h0 := C.βPiece_nonneg j₀ j i y t
    have h1 := C.βPiece_le hj i y t
    rw [← ENNReal.ofReal_mul (C.lev_pos _ _).le, Real.eNorm_eq_ofReal_abs, abs_of_nonneg h0,
      ← ENNReal.ofReal_pow h0]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc ∑ i, ∫⁻ y, ‖C.βPiece j₀ j i y t‖ₑ ^ 2 ∂Q i
      ≤ ∑ i, ENNReal.ofReal (C.lev (j - 1) t) *
          ∫⁻ y, ENNReal.ofReal (C.βPiece j₀ j i y t) ∂Q i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← lintegral_const_mul _ (C.measurable_βPiece j₀ j i t).ennreal_ofReal]
        exact lintegral_mono fun y => hpt i y
    _ = ENNReal.ofReal (C.lev (j - 1) t) *
          ∑ i, ∫⁻ y, ENNReal.ofReal (C.βPiece j₀ j i y t) ∂Q i := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (C.lev (j - 1) t) * ENNReal.ofReal (2 * C.r j t ^ 2 / C.lev j t) := by
        gcongr
        exact C.sum_lintegral_βPiece_le t
    _ = ENNReal.ofReal (2 * √2 * C.r (j - 1) t * C.r j t) := by
        rw [← ENNReal.ofReal_mul (C.lev_pos _ _).le]
        congr 1
        rw [C.lev_sub_one (by omega)]
        unfold lev
        rw [sqrt_two_pow_succ]
        have hσ : 0 < √(2 ^ j : ℝ) := Real.sqrt_pos.2 (by positivity)
        have hr := C.r_pos j t
        field_simp

theorem sum_lintegral_lPiece_sq_le (j₀ j : ℕ) (t : T) :
    ∑ i, ∫⁻ y, ‖C.lPiece j₀ j i y t‖ₑ ^ 2 ∂Q i ≤ ENNReal.ofReal (C.r (j - 1) t ^ 2) := by
  have hlab : C.c (j - 1) (C.rep j t) = C.c (j - 1) (C.rep (j - 1) t) := by
    rw [C.label_rep_of_le (Nat.sub_le j 1), C.rep_label]
  have h := C.L2 (j - 1) _ _ hlab
  rw [C.r_cell (j - 1) _ t (C.rep_label (j - 1) t)] at h
  refine le_trans (Finset.sum_le_sum fun i _ => lintegral_mono fun y => ?_) h
  gcongr
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (C.abs_lPiece_le_abs j₀ j i y t)

variable [∀ i, IsProbabilityMeasure (Q i)]

theorem measure_bad_le {j₀ j : ℕ} (hj : j₀ < j) {u : ℝ} (hu : 0 < u) (t : T) :
    Measure.pi Q (C.bad j₀ u j t) ≤ ENNReal.ofReal (4 * exp (-(u * 2 ^ j))) := by
  have hs : 0 < u * 2 ^ j := by positivity
  have hM : 0 < C.lev (j - 1) t := C.lev_pos _ _
  have hβ : Measure.pi Q {x | C.xβ u j t <
      |∑ i, (C.βPiece j₀ j i (x i) t - ∫ y, C.βPiece j₀ j i y t ∂Q i)|} ≤
      ENNReal.ofReal (2 * exp (-(u * 2 ^ j))) := by
    have hind := iIndepFun_pi (μ := Q) (X := fun i y => C.βPiece j₀ j i y t)
      fun i => (C.measurable_βPiece j₀ j i t).aemeasurable
    have hV0 : 0 ≤ 2 * √2 * C.r (j - 1) t * C.r j t := by
      have := C.r_pos (j - 1) t; have := C.r_pos j t; positivity
    have hmom : ∑ i, ∫⁻ x, ‖C.βPiece j₀ j i (x i) t‖ₑ ^ 2 ∂Measure.pi Q ≤
        ENNReal.ofReal (2 * √2 * C.r (j - 1) t * C.r j t) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        (C.sum_lintegral_βPiece_sq_le hj t)
      exact (measurePreserving_eval Q i).lintegral_comp
        ((C.measurable_βPiece j₀ j i t).enorm.pow_const 2)
    have hb : ∀ i (x : Fin k → 𝒳), |C.βPiece j₀ j i (x i) t| ≤ C.lev (j - 1) t := fun i x => by
      rw [abs_of_nonneg (C.βPiece_nonneg _ _ _ _ _)]
      exact C.βPiece_le hj _ _ _
    have hx : 0 < C.xβ u j t := by unfold xβ; positivity
    have h := measure_lt_abs_sum_sub_integral_le_of_abs_le hind
      (fun i => (C.measurable_βPiece j₀ j i t).comp (measurable_pi_apply i)) hM hV0 hb hmom hx
    have heq : ∀ i, ∫ x, C.βPiece j₀ j i (x i) t ∂Measure.pi Q =
        ∫ y, C.βPiece j₀ j i y t ∂Q i := fun i =>
      integral_comp_eval (μ := Q) (i := i) (f := fun y => C.βPiece j₀ j i y t)
        (C.measurable_βPiece j₀ j i t).aestronglyMeasurable
    simp only [heq] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact two_mul_exp_bernstein_le hV0 hM hs
  have hl : Measure.pi Q {x | C.xl u j t <
      |∑ i, (C.lPiece j₀ j i (x i) t - ∫ y, C.lPiece j₀ j i y t ∂Q i)|} ≤
      ENNReal.ofReal (2 * exp (-(u * 2 ^ j))) := by
    have hind := iIndepFun_pi (μ := Q) (X := fun i y => C.lPiece j₀ j i y t)
      fun i => (C.measurable_lPiece j₀ j i t).aemeasurable
    have hV0 : 0 ≤ C.r (j - 1) t ^ 2 := sq_nonneg _
    have hmom : ∑ i, ∫⁻ x, ‖C.lPiece j₀ j i (x i) t‖ₑ ^ 2 ∂Measure.pi Q ≤
        ENNReal.ofReal (C.r (j - 1) t ^ 2) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        (C.sum_lintegral_lPiece_sq_le j₀ j t)
      exact (measurePreserving_eval Q i).lintegral_comp
        ((C.measurable_lPiece j₀ j i t).enorm.pow_const 2)
    have hb : ∀ i (x : Fin k → 𝒳), |C.lPiece j₀ j i (x i) t| ≤ C.lev (j - 1) t :=
      fun i x => C.abs_lPiece_le hj _ _ _
    have hx : 0 < C.xl u j t := by unfold xl; positivity
    have h := measure_lt_abs_sum_sub_integral_le_of_abs_le hind
      (fun i => (C.measurable_lPiece j₀ j i t).comp (measurable_pi_apply i)) hM hV0 hb hmom hx
    have heq : ∀ i, ∫ x, C.lPiece j₀ j i (x i) t ∂Measure.pi Q =
        ∫ y, C.lPiece j₀ j i y t ∂Q i := fun i =>
      integral_comp_eval (μ := Q) (i := i) (f := fun y => C.lPiece j₀ j i y t)
        (C.measurable_lPiece j₀ j i t).aestronglyMeasurable
    simp only [heq] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact two_mul_exp_bernstein_le hV0 hM hs
  unfold bad
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add hβ hl).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

/-- **The union bound at one level**: at most `e^{2ʲ}` sets, each exceptional with
probability at most `4 e^{−u 2ʲ}`. -/
theorem measure_iUnion_bad_le {j₀ j : ℕ} (hj : j₀ < j) {u : ℝ} (hu : 0 < u) :
    Measure.pi Q (⋃ t, C.bad j₀ u j t) ≤ ENNReal.ofReal (4 * exp ((1 - u) * 2 ^ j)) := by
  classical
  have hfin : (range (C.c j)).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro htop
    have := C.card_le j
    rw [htop] at this
    simp at this
  set F := hfin.toFinset with hF
  set g : ℕ → Set (Fin k → 𝒳) := fun l =>
    if h : ∃ t, C.c j t = l then C.bad j₀ u j h.choose else ∅ with hg
  have hsub : (⋃ t, C.bad j₀ u j t) ⊆ ⋃ l ∈ F, g l := by
    intro x hx
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
    have hex : ∃ t', C.c j t' = C.c j t := ⟨t, rfl⟩
    refine Set.mem_biUnion (x := C.c j t) (by simp [hF]) ?_
    simp only [hg, dite_eq_left hex]
    rwa [C.bad_congr hex.choose_spec]
  have hcard : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j)) := by
    have h := C.card_le j
    rw [hfin.encard_eq_coe_toFinset_card] at h
    refine le_trans (by exact_mod_cast h) (ENNReal.ofReal_le_ofReal (by push_cast; linarith))
  calc Measure.pi Q (⋃ t, C.bad j₀ u j t)
      ≤ Measure.pi Q (⋃ l ∈ F, g l) := measure_mono hsub
    _ ≤ ∑ l ∈ F, Measure.pi Q (g l) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ F, ENNReal.ofReal (4 * exp (-(u * 2 ^ j))) := by
        refine Finset.sum_le_sum fun l _ => ?_
        simp only [hg]
        split_ifs with h
        · exact C.measure_bad_le hj hu _
        · simp
    _ = F.card * ENNReal.ofReal (4 * exp (-(u * 2 ^ j))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (2 ^ j)) * ENNReal.ofReal (4 * exp (-(u * 2 ^ j))) := by
        gcongr
    _ = ENNReal.ofReal (4 * exp ((1 - u) * 2 ^ j)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (1 - u) * 2 ^ j = 2 ^ j + -(u * 2 ^ j) by ring, Real.exp_add]
        ring

end WeakBracketChain

/-- The arithmetic of the chaining sum: with `σ = 2^{j/2}`, `a_{j−1} = r₀/σ`, `a_j = r₁/(√2 σ)`,
`s = u σ²`, the two Bernstein thresholds plus the centering of the `B`-term are at most
`12 u (r₀ + r₁) σ`. -/
theorem chain_threshold_le {r₀ r₁ u σ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hu : 1 ≤ u)
    (hσ : 0 < σ) :
    (2 * √(2 * √2 * r₀ * r₁ * (u * σ ^ 2)) + 4 * (r₀ / σ) * (u * σ ^ 2)) +
      2 * (2 * r₁ ^ 2 / (r₁ / (√2 * σ))) +
      (2 * √(r₀ ^ 2 * (u * σ ^ 2)) + 4 * (r₀ / σ) * (u * σ ^ 2)) ≤
      12 * u * (r₀ + r₁) * σ := by
  have hs2 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2' : 0 < √2 := by positivity
  have h1 : √(2 * √2 * r₀ * r₁ * (u * σ ^ 2)) ≤ u * (r₀ + r₁) * σ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hrr : 0 < r₀ * r₁ := mul_pos hr₀ hr₁
    have hq : 2 * √2 * (r₀ * r₁) ≤ (r₀ + r₁) ^ 2 := by nlinarith [sq_nonneg (r₀ - r₁)]
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have hσ2 : 0 < σ ^ 2 := by positivity
    calc 2 * √2 * r₀ * r₁ * (u * σ ^ 2) = (2 * √2 * (r₀ * r₁)) * u * σ ^ 2 := by ring
      _ ≤ (r₀ + r₁) ^ 2 * u * σ ^ 2 := by gcongr
      _ ≤ (r₀ + r₁) ^ 2 * u ^ 2 * σ ^ 2 := by gcongr
      _ = (u * (r₀ + r₁) * σ) ^ 2 := by ring
  have h2 : √(r₀ ^ 2 * (u * σ ^ 2)) ≤ u * r₀ * σ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hu2 : u ≤ u ^ 2 := by nlinarith
    calc r₀ ^ 2 * (u * σ ^ 2) = r₀ ^ 2 * σ ^ 2 * u := by ring
      _ ≤ r₀ ^ 2 * σ ^ 2 * u ^ 2 := by gcongr
      _ = (u * r₀ * σ) ^ 2 := by ring
  have h3 : 4 * (r₀ / σ) * (u * σ ^ 2) = 4 * u * r₀ * σ := by field_simp
  have h4 : 2 * (2 * r₁ ^ 2 / (r₁ / (√2 * σ))) = 4 * √2 * r₁ * σ := by
    field_simp
    norm_num
  rw [h3, h4]
  have h5 : 4 * √2 * r₁ * σ ≤ 6 * u * r₁ * σ := by
    have : 4 * √2 ≤ 6 * u := by nlinarith
    have := mul_pos hr₁ hσ
    nlinarith
  nlinarith

namespace WeakBracketChain

variable {Q : Fin k → Measure 𝒳} {W : Fin k → 𝒳 → T → ℝ} (C : WeakBracketChain Q W)
  [∀ i, IsProbabilityMeasure (Q i)]

theorem integrable_of_abs_le_const {μ : Measure 𝒳} [IsFiniteMeasure μ] {f : 𝒳 → ℝ}
    (hf : Measurable f) {c : ℝ} (h : ∀ y, |f y| ≤ c) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable c
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact h y)

theorem abs_integral_le_const {μ : Measure 𝒳} [IsProbabilityMeasure μ] {f : 𝒳 → ℝ}
    {c : ℝ} (h : ∀ y, |f y| ≤ c) : |∫ y, f y ∂μ| ≤ c := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := c)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact h y)
  simpa [Real.norm_eq_abs] using this

omit [∀ i, IsProbabilityMeasure (Q i)] in
theorem abs_bPiece_le_lev {j₀ j : ℕ} (htr : ∀ i y t, C.D j₀ i y t ≤ C.lev j₀ t)
    (hj : j₀ ≤ j) (i : Fin k) (y : 𝒳) (t : T) : |C.bPiece j₀ j i y t| ≤ C.lev (j - 1) t := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [C.bPiece_eq_zero htr, abs_zero]
    exact (C.lev_pos _ _).le
  · exact (C.abs_bPiece_le _ _ _ _ _).trans (C.βPiece_le hlt _ _ _)

/-- The centred chain increment `∑ᵢ (Uᵢ(t) − E Uᵢ(t))`, `Uᵢ(t) = Zᵢ(t) − Zᵢ(π_{j₀} t)`. -/
noncomputable def centeredIncr (j₀ : ℕ) (x : Fin k → 𝒳) (t : T) : ℝ :=
  ∑ i, ((W i (x i) t - W i (x i) (C.rep j₀ t)) -
    ∫ y, (W i y t - W i y (C.rep j₀ t)) ∂Q i)

/-- **The pathwise chaining bound**: outside the exceptional events of the levels `j > j₀`,
`|∑ᵢ (Uᵢ(t) − E Uᵢ(t))| ≤ 12 u ∑_{j₀ < j ≤ q} (r_{j−1}(t) + r_j(t)) 2^{j/2} + 2 k a_q(t)` for
every `q ≥ j₀`. -/
theorem abs_centeredIncr_le {j₀ : ℕ} (htr : ∀ i y t, C.D j₀ i y t ≤ C.lev j₀ t) {u : ℝ}
    (hu : 1 ≤ u) {x : Fin k → 𝒳} (hx : ∀ j, j₀ < j → ∀ t, x ∉ C.bad j₀ u j t) (t : T) {q : ℕ}
    (hq : j₀ ≤ q) :
    |C.centeredIncr j₀ x t| ≤
      12 * u * ∑ j ∈ Finset.Ioc j₀ q, (C.r (j - 1) t + C.r j t) * √(2 ^ j) +
        2 * k * C.lev q t := by
  have hib : ∀ j ∈ Finset.Icc j₀ q, ∀ i, Integrable (fun y => C.bPiece j₀ j i y t) (Q i) :=
    fun j hj i => integrable_of_abs_le_const (C.measurable_bPiece j₀ j i t)
      (C.abs_bPiece_le_lev htr (Finset.mem_Icc.1 hj).1 i · t)
  have hil : ∀ j ∈ Finset.Ioc j₀ q, ∀ i, Integrable (fun y => C.lPiece j₀ j i y t) (Q i) :=
    fun j hj i => integrable_of_abs_le_const (C.measurable_lPiece j₀ j i t)
      (C.abs_lPiece_le (Finset.mem_Ioc.1 hj).1 i · t)
  have hie : ∀ i, Integrable (fun y => C.ePiece j₀ q i y t) (Q i) := fun i =>
    integrable_of_abs_le_const (C.measurable_ePiece j₀ q i t) (C.abs_ePiece_le hq i · t)
  have hEU : ∀ i, ∫ y, (W i y t - W i y (C.rep j₀ t)) ∂Q i =
      ∑ j ∈ Finset.Icc j₀ q, ∫ y, C.bPiece j₀ j i y t ∂Q i +
        ∑ j ∈ Finset.Ioc j₀ q, ∫ y, C.lPiece j₀ j i y t ∂Q i +
        ∫ y, C.ePiece j₀ q i y t ∂Q i := by
    intro i
    have h1 := integrable_finsetSum (Finset.Icc j₀ q) fun j hj => hib j hj i
    have h2 := integrable_finsetSum (Finset.Ioc j₀ q) fun j hj => hil j hj i
    calc ∫ y, (W i y t - W i y (C.rep j₀ t)) ∂Q i
        = ∫ y, ((∑ j ∈ Finset.Icc j₀ q, C.bPiece j₀ j i y t +
            ∑ j ∈ Finset.Ioc j₀ q, C.lPiece j₀ j i y t) + C.ePiece j₀ q i y t) ∂Q i :=
          integral_congr_ae (ae_of_all _ fun y => C.sub_rep_eq_sum hq i y t)
      _ = ∫ y, (∑ j ∈ Finset.Icc j₀ q, C.bPiece j₀ j i y t +
            ∑ j ∈ Finset.Ioc j₀ q, C.lPiece j₀ j i y t) ∂Q i +
          ∫ y, C.ePiece j₀ q i y t ∂Q i :=
          integral_add (f := fun y => ∑ j ∈ Finset.Icc j₀ q, C.bPiece j₀ j i y t +
            ∑ j ∈ Finset.Ioc j₀ q, C.lPiece j₀ j i y t) (h1.add h2) (hie i)
      _ = _ := by
          rw [integral_add (f := fun y => ∑ j ∈ Finset.Icc j₀ q, C.bPiece j₀ j i y t) h1 h2,
            integral_finsetSum _ fun j hj => hib j hj i,
            integral_finsetSum _ fun j hj => hil j hj i]
  have hS : C.centeredIncr j₀ x t =
      ∑ j ∈ Finset.Icc j₀ q, ∑ i, (C.bPiece j₀ j i (x i) t - ∫ y, C.bPiece j₀ j i y t ∂Q i) +
      ∑ j ∈ Finset.Ioc j₀ q, ∑ i, (C.lPiece j₀ j i (x i) t - ∫ y, C.lPiece j₀ j i y t ∂Q i) +
      ∑ i, (C.ePiece j₀ q i (x i) t - ∫ y, C.ePiece j₀ q i y t ∂Q i) := by
    unfold centeredIncr
    rw [Finset.sum_comm (s := Finset.Icc j₀ q), Finset.sum_comm (s := Finset.Ioc j₀ q),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.sub_rep_eq_sum hq i (x i) t, hEU i, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  have h0 : ∑ i, (C.bPiece j₀ j₀ i (x i) t - ∫ y, C.bPiece j₀ j₀ i y t ∂Q i) = 0 := by
    simp [C.bPiece_eq_zero htr]
  rw [Finset.Icc_eq_cons_Ioc hq, Finset.sum_cons, h0, zero_add] at hS
  have hSb : ∀ j ∈ Finset.Ioc j₀ q,
      |∑ i, (C.bPiece j₀ j i (x i) t - ∫ y, C.bPiece j₀ j i y t ∂Q i)| ≤
        C.xβ u j t + 2 * (2 * C.r j t ^ 2 / C.lev j t) := by
    intro j hj
    have hj' : j₀ < j := (Finset.mem_Ioc.1 hj).1
    have hβi : ∀ i, Integrable (fun y => C.βPiece j₀ j i y t) (Q i) := fun i =>
      integrable_of_abs_le_const (C.measurable_βPiece j₀ j i t) (fun y => by
        rw [abs_of_nonneg (C.βPiece_nonneg _ _ _ _ _)]; exact C.βPiece_le hj' _ _ _)
    have hEβ : ∑ i, ∫ y, C.βPiece j₀ j i y t ∂Q i ≤ 2 * C.r j t ^ 2 / C.lev j t := by
      have h := C.sum_lintegral_βPiece_le (j₀ := j₀) (j := j) t
      have heq : ∑ i, ∫ y, C.βPiece j₀ j i y t ∂Q i =
          (∑ i, ∫⁻ y, ENNReal.ofReal (C.βPiece j₀ j i y t) ∂Q i).toReal := by
        rw [ENNReal.toReal_sum (fun i _ => ?_)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          exact integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun y => C.βPiece_nonneg _ _ _ _ _)
            (C.measurable_βPiece j₀ j i t).aestronglyMeasurable
        · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            ((Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ i)).trans h)
      rw [heq]
      exact ENNReal.toReal_le_of_le_ofReal
        (by have := C.r_pos j t; have := C.lev_pos j t; positivity) h
    have hnotbad := hx j hj' t
    simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnotbad
    have hβ := hnotbad.1
    calc |∑ i, (C.bPiece j₀ j i (x i) t - ∫ y, C.bPiece j₀ j i y t ∂Q i)|
        ≤ ∑ i, (C.βPiece j₀ j i (x i) t + ∫ y, C.βPiece j₀ j i y t ∂Q i) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (abs_sub _ _).trans (add_le_add (C.abs_bPiece_le _ _ _ _ _) ?_)
          refine abs_integral_le_integral_abs.trans
            (integral_mono ?_ (hβi i) fun y => C.abs_bPiece_le _ _ _ _ _)
          exact (integrable_of_abs_le_const (C.measurable_bPiece j₀ j i t)
            (C.abs_bPiece_le_lev htr hj'.le i · t)).abs
      _ = ∑ i, (C.βPiece j₀ j i (x i) t - ∫ y, C.βPiece j₀ j i y t ∂Q i) +
            2 * ∑ i, ∫ y, C.βPiece j₀ j i y t ∂Q i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ C.xβ u j t + 2 * (2 * C.r j t ^ 2 / C.lev j t) :=
          add_le_add ((le_abs_self _).trans hβ) (by linarith)
  have hSl : ∀ j ∈ Finset.Ioc j₀ q,
      |∑ i, (C.lPiece j₀ j i (x i) t - ∫ y, C.lPiece j₀ j i y t ∂Q i)| ≤ C.xl u j t := by
    intro j hj
    have hnotbad := hx j (Finset.mem_Ioc.1 hj).1 t
    simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnotbad
    exact hnotbad.2
  have hSe : |∑ i, (C.ePiece j₀ q i (x i) t - ∫ y, C.ePiece j₀ q i y t ∂Q i)| ≤
      2 * k * C.lev q t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |C.ePiece j₀ q i (x i) t - ∫ y, C.ePiece j₀ q i y t ∂Q i|
        ≤ ∑ _i : Fin k, (C.lev q t + C.lev q t) := Finset.sum_le_sum fun i _ =>
          (abs_sub _ _).trans (add_le_add (C.abs_ePiece_le hq _ _ _)
            (abs_integral_le_const (C.abs_ePiece_le hq i · t)))
      _ = 2 * k * C.lev q t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have halg : ∀ j ∈ Finset.Ioc j₀ q, C.xβ u j t + 2 * (2 * C.r j t ^ 2 / C.lev j t) +
      C.xl u j t ≤ 12 * u * ((C.r (j - 1) t + C.r j t) * √(2 ^ j)) := by
    intro j hj
    have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.1 hj).1; omega
    have hl1 : C.lev j t = C.r j t / (√2 * √(2 ^ j)) := by
      unfold lev
      rw [sqrt_two_pow_succ]
    unfold xβ xl
    rw [C.lev_sub_one hj1, hl1]
    have hσ : 0 < √((2 : ℝ) ^ j) := Real.sqrt_pos.2 (by positivity)
    have hσ2 : (2 : ℝ) ^ j = √((2 : ℝ) ^ j) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    set σ := √((2 : ℝ) ^ j) with hσdef
    rw [hσ2]
    have := chain_threshold_le (C.r_pos (j - 1) t) (C.r_pos j t) hu hσ
    linarith
  rw [hS]
  calc |∑ j ∈ Finset.Ioc j₀ q,
        ∑ i, (C.bPiece j₀ j i (x i) t - ∫ y, C.bPiece j₀ j i y t ∂Q i) +
      ∑ j ∈ Finset.Ioc j₀ q, ∑ i, (C.lPiece j₀ j i (x i) t - ∫ y, C.lPiece j₀ j i y t ∂Q i) +
      ∑ i, (C.ePiece j₀ q i (x i) t - ∫ y, C.ePiece j₀ q i y t ∂Q i)|
      ≤ ∑ j ∈ Finset.Ioc j₀ q,
          |∑ i, (C.bPiece j₀ j i (x i) t - ∫ y, C.bPiece j₀ j i y t ∂Q i)| +
        ∑ j ∈ Finset.Ioc j₀ q,
          |∑ i, (C.lPiece j₀ j i (x i) t - ∫ y, C.lPiece j₀ j i y t ∂Q i)| +
        |∑ i, (C.ePiece j₀ q i (x i) t - ∫ y, C.ePiece j₀ q i y t ∂Q i)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))) le_rfl)
    _ ≤ ∑ j ∈ Finset.Ioc j₀ q, (C.xβ u j t + 2 * (2 * C.r j t ^ 2 / C.lev j t)) +
        ∑ j ∈ Finset.Ioc j₀ q, C.xl u j t + 2 * k * C.lev q t := by
        gcongr with j hj j hj
        · exact hSb j hj
        · exact hSl j hj
    _ ≤ ∑ j ∈ Finset.Ioc j₀ q, 12 * u * ((C.r (j - 1) t + C.r j t) * √(2 ^ j)) +
        2 * k * C.lev q t := by
        rw [← Finset.sum_add_distrib]
        gcongr with j hj
        exact halg j hj
    _ = _ := by rw [Finset.mul_sum]

end WeakBracketChain

namespace WeakBracketChain

variable {Q : Fin k → Measure 𝒳} {W : Fin k → 𝒳 → T → ℝ} (C : WeakBracketChain Q W)
  [∀ i, IsProbabilityMeasure (Q i)]

omit [∀ i, IsProbabilityMeasure (Q i)] in
/-- `a_q(t) ≤ B/2^q` when the chaining sum up to `q > j₀` is at most `B`. -/
theorem lev_le_of_sum_le {j₀ q : ℕ} (hq : j₀ < q) {t : T} {B : ℝ}
    (hB : ∑ j ∈ Finset.Ioc j₀ q, (C.r (j - 1) t + C.r j t) * √(2 ^ j) ≤ B) :
    C.lev q t ≤ B / 2 ^ q := by
  have hσ : 0 < √((2 : ℝ) ^ q) := Real.sqrt_pos.2 (by positivity)
  have hterm : (C.r (q - 1) t + C.r q t) * √(2 ^ q) ≤ B := by
    refine le_trans ?_ hB
    refine Finset.single_le_sum (f := fun j => (C.r (j - 1) t + C.r j t) * √(2 ^ j))
      (fun j _ => ?_) (Finset.mem_Ioc.2 ⟨hq, le_rfl⟩)
    have := C.r_pos (j - 1) t; have := C.r_pos j t; positivity
  have hrq : C.r q t * √(2 ^ q) ≤ B := by
    have := C.r_pos (q - 1) t
    nlinarith
  have hsq : √((2 : ℝ) ^ q) * √((2 : ℝ) ^ q) = 2 ^ q := Real.mul_self_sqrt (by positivity)
  unfold lev
  rw [sqrt_two_pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs2 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hr := C.r_pos q t
  calc C.r q t * 2 ^ q = C.r q t * √(2 ^ q) * √(2 ^ q) := by rw [mul_assoc, hsq]
    _ ≤ B * √(2 ^ q) := by gcongr
    _ ≤ B * (√2 * √(2 ^ q)) := by
        have hB0 : 0 ≤ B := le_trans (by positivity) hrq
        have : √(2 ^ q) ≤ √2 * √(2 ^ q) := le_mul_of_one_le_left hσ.le hs2
        exact mul_le_mul_of_nonneg_left this hB0

/-- **The chaining inequality for weak-`L₂` brackets** (the core of the proof of
Theorems 2.11.9 and 2.11.11, pp. 307–310, at a fixed `n`, in the tail form). Assume the
oscillations at level `j₀` are at most the truncation level, `D_{j₀} ≤ a_{j₀}`, and the chaining
sums `∑_{j₀ < j ≤ q} (r_{j−1}(t) + r_j(t)) 2^{j/2}` are at most `B` for all `t` and `q`. Then for
every `u ≥ 1`

`P(∃ t : |∑ᵢ (Uᵢ(t) − E Uᵢ(t))| > 12 u B) ≤ ∑ⱼ 4 e^{(1 − u) 2ʲ}`,

where `Uᵢ(t) = Zᵢ(t) − Zᵢ(π_{j₀} t)`. The event need not be measurable; the bound is for the
outer measure `Measure.pi Q`. -/
theorem measure_exists_lt_abs_le {j₀ : ℕ} (htr : ∀ i y t, C.D j₀ i y t ≤ C.lev j₀ t) {u B : ℝ}
    (hu : 1 ≤ u)
    (hB : ∀ t q, ∑ j ∈ Finset.Ioc j₀ q, (C.r (j - 1) t + C.r j t) * √(2 ^ j) ≤ B) :
    Measure.pi Q {x | ∃ t, 12 * u * B < |C.centeredIncr j₀ x t|} ≤
      ∑' j : ℕ, ENNReal.ofReal (4 * exp ((1 - u) * 2 ^ j)) := by
  have hsub : {x | ∃ t, 12 * u * B < |C.centeredIncr j₀ x t|} ⊆
      ⋃ j, ⋃ (_ : j₀ < j), ⋃ t, C.bad j₀ u j t := by
    rintro x ⟨t, ht⟩
    by_contra hx
    have hx' : ∀ j, j₀ < j → ∀ t, x ∉ C.bad j₀ u j t := fun j hj t h =>
      hx (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, mem_iUnion.2 ⟨t, h⟩⟩⟩)
    set g := |C.centeredIncr j₀ x t| - 12 * u * B with hgdef
    have hg : 0 < g := by rw [hgdef]; linarith
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * k * B / g) (one_lt_two : (1 : ℝ) < 2)
    set q := max N (j₀ + 1) with hqdef
    have hq : j₀ < q := by omega
    have hle := C.abs_centeredIncr_le htr hu hx' t hq.le
    have hlev := C.lev_le_of_sum_le hq (hB t q)
    have hsum := hB t q
    have hB0 : 0 ≤ B := by
      refine le_trans (Finset.sum_nonneg fun j _ => ?_) hsum
      have := C.r_pos (j - 1) t; have := C.r_pos j t; positivity
    have h2q : 2 * k * B / g < 2 ^ q :=
      lt_of_lt_of_le hN (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
    have hkey : 2 * k * C.lev q t < g := by
      have h1 : 2 * k * C.lev q t ≤ 2 * k * (B / 2 ^ q) := by gcongr
      have h2 : 2 * k * (B / 2 ^ q) < g := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hg] at h2q
        linarith
      linarith
    have : 12 * u * ∑ j ∈ Finset.Ioc j₀ q, (C.r (j - 1) t + C.r j t) * √(2 ^ j) ≤
        12 * u * B := by gcongr
    linarith
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_))
  by_cases hj : j₀ < j
  · simp only [hj, Set.iUnion_true]
    exact C.measure_iUnion_bad_le hj (by linarith)
  · simp [hj]

end WeakBracketChain

/-- The bound of `WeakBracketChain.measure_exists_lt_abs_le` is small for large `u`:
`∑ⱼ 4 e^{(1−u) 2ʲ} < η` for some `u ≥ 1`. -/
theorem exists_tsum_ofReal_four_mul_exp_lt {η : ℝ} (hη : 0 < η) :
    ∃ u : ℝ, 1 ≤ u ∧ ∑' j : ℕ, ENNReal.ofReal (4 * exp ((1 - u) * 2 ^ j)) < ENNReal.ofReal η := by
  set u : ℝ := 1 + max (Real.log 2) (Real.log (16 / η)) with hu
  have hm : 0 ≤ max (Real.log 2) (Real.log (16 / η)) :=
    le_max_of_le_left (Real.log_nonneg (by norm_num))
  refine ⟨u, by linarith, ?_⟩
  set q : ℝ := exp (1 - u) with hq
  have hq0 : 0 < q := exp_pos _
  have hq2 : q ≤ 1 / 2 := by
    rw [hq, hu, show 1 - (1 + max (Real.log 2) (Real.log (16 / η))) =
      -max (Real.log 2) (Real.log (16 / η)) by ring, Real.exp_neg]
    rw [inv_le_comm₀ (exp_pos _) (by norm_num), one_div, inv_inv]
    calc (2 : ℝ) = exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_max_left _ _)
  have hqη : q ≤ η / 16 := by
    rw [hq, hu, show 1 - (1 + max (Real.log 2) (Real.log (16 / η))) =
      -max (Real.log 2) (Real.log (16 / η)) by ring, Real.exp_neg]
    rw [inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
    calc 16 / η = exp (Real.log (16 / η)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)
  have hpt : ∀ j : ℕ, exp ((1 - u) * 2 ^ j) ≤ q ^ (j + 1) := by
    intro j
    rw [hq, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h1u : 1 - u ≤ 0 := by linarith
    have hj : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ j := by
      have := Nat.lt_two_pow_self (n := j)
      exact_mod_cast this
    push_cast at hj ⊢
    nlinarith
  have hsum : HasSum (fun j : ℕ => 4 * q ^ (j + 1)) (4 * (q / (1 - q))) := by
    have h := (hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left (4 * q)
    convert h using 1
    · ext j; ring
    · field_simp
  calc ∑' j : ℕ, ENNReal.ofReal (4 * exp ((1 - u) * 2 ^ j))
      ≤ ∑' j : ℕ, ENNReal.ofReal (4 * q ^ (j + 1)) :=
        ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (by
          have := hpt j; linarith)
    _ = ENNReal.ofReal (4 * (q / (1 - q))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable,
          hsum.tsum_eq]
    _ < ENNReal.ofReal η := by
        refine (ENNReal.ofReal_lt_ofReal_iff hη).2 ?_
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

end EmpiricalProcess
