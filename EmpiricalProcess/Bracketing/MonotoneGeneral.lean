/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.MonotoneSharp

/-!
# Theorem 2.7.9 for every `r ≥ 1`

van der Vaart and Wellner (2023), §2.7.3, Theorem 2.7.9 (p. 239, proof pp. 239–242): the class
`𝓕` of monotone functions `f : ℝ → [0, 1]` satisfies `log N_[](ε, 𝓕, L_r(Q)) ≤ K (1/ε)` for every
probability measure `Q` on `ℝ` and every `r ≥ 1`, with `K` depending on `r` only.

## What is proved

The theorem as stated in the book, for every `r ≥ 1` and every probability measure `Q` on `ℝ`
(no continuity or other condition on `Q`):
`log_lpBracketingNumber_monotoneUnitClass_le_general` states, for `0 < ε ≤ 1`,

  `log N_[](ε, 𝓕, L_r(Q)) ≤ K(r) ε⁻¹`,  `K(r) = 1 + 4 (R + 4)(3 + 2^{R+2})`, `R = ⌈r⌉`.

The constant (`monotoneGeneralConst`) is the library's own; the book's `K` is unspecified.
`exists_log_lpBracketingNumber_monotoneUnitClass_le` is the existential form. For `ε > 1` the
single bracket `[0, 1]` suffices (not stated formally), so only `ε ≤ 1` is stated. This improves
the rate of `log_lpBracketingNumber_monotoneUnitClass_le` of
`EmpiricalProcess.Bracketing.Monotone` (removes `log ε⁻¹`) and extends the rate (not the
constant `6`) of `MonotoneSharp` to all `r ≥ 1`.

## Proof (not the book's)

The book reduces to Lebesgue measure on `[0, 1]` through the quantile transform `f ∘ Q⁻¹` and
builds left brackets on adaptively halved dyadic partitions ((2.7.10), (2.7.11)), counting the
partitions along a tree (`2^{2C/ε}`, p. 241). Neither the quantile transform nor the tree count
is formalized here. Instead the adaptivity is obtained pointwise, by intersecting non-adaptive
step brackets at several scales, directly for `Q` (all choices below are the library's own):

* scales `t = 0, …, m`: value step `δ_t = 2^t / 2^m`, `V_t = 2^{m−t}` levels, and a quantile grid
  `S_t` of `exists_quantile_grid` with parameter `g_t = 2^{m + R t}` (`msStep`, `msLevels`,
  `msGridSize`, `msGrid`); coarser value steps go with finer grids;
* at each scale the single-scale step bracket of `EmpiricalProcess.Bracketing.Monotone` built
  from the monotone code of `⌊f/δ_t⌋` on `S_t`; the multiscale bracket is
  `[L, max(L, U)]` with `L = max_t lower_t`, `U = min_t upper_t` (`msLower`, `msUpper`); the
  upper end is `max(L, U)`, which equals `U` for codes of members of the class;
* width: at `x`, the scale-`t` width is `≤ δ_t (1 + c_t(x))`, `c_t(x)` the number of levels
  whose jump cell contains `x`. With `t*` the first scale where `c_t(x) ≤ 1`, the width is
  `≤ 2 δ_{t*}` and `c_{t*−1}(x) ≥ 2`, whence (`ofReal_rpow_le_multiscale`)
  `w^r ≤ (2δ₀)^r + ∑_{t<m} (2δ_{t+1})^r c_t(x)`. Integrating with `∫ c_t dQ ≤ V_t / g_t`
  (`lintegral_card_levelCell_le`) gives `‖w‖_{Q,r} ≤ (2/2^m)(1 + 2^{R+1})`
  (`eLpNorm_msBracket_le`);
* count: antitone codes `Fin V → Fin (n + 1)` number at most `C(V + n, V)`
  (`card_filter_antitone_le_choose`), and `C(n, k) ≤ (4a)^k` when `n ≤ a k`
  (`choose_le_four_mul_pow`), so scale `t` contributes at most `2^{((R+1)t+3) V_t}` codes and
  all scales together at most `2^{(R+4) 2^{m+1}}` (`card_msCodes_le`);
* choosing `2^m ≈ 2(1 + 2^{R+1})/ε` gives `N_[] ≤ 2 · 2^{(R+4) 2^{m+1}}` for the monotone class
  (reflection `f ↦ 1 − f`, as in the book's first reduction) and the bound above.

Brackets are measurable, bounded, monotone functions on `ℝ`; `L_r(Q)` brackets are as in
`EmpiricalProcess.Bracketing.Monotone` (`LpAdmissible`, `lpBracketSize`, exponent
`ENNReal.ofReal r`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal

/-! ### Counting -/

section Count

open scoped Classical in
/-- **Exact count of monotone codes.** Antitone maps `Fin M → Fin (n + 1)` number at most
`C(M + n, M)`: the shift `antitoneShift` maps them injectively onto `M`-element subsets of
`Fin (M + n)`. -/
theorem card_filter_antitone_le_choose (M n : ℕ) :
    #(univ.filter fun c : Fin M → Fin (n + 1) => Antitone c) ≤ (M + n).choose M := by
  calc #(univ.filter fun c : Fin M → Fin (n + 1) => Antitone c)
      ≤ #(powersetCard M (univ : Finset (Fin (M + n)))) := by
        refine card_le_card_of_injOn (fun c => univ.image (antitoneShift M c))
          (fun c hc => ?_) ?_
        · have hc' := (mem_filter.1 (mem_coe.1 hc)).2
          rw [mem_coe, mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          rw [card_image_of_injective _ (strictMono_antitoneShift hc').injective, card_univ,
            Fintype.card_fin]
        · intro c hc c' hc' h
          replace hc := (mem_filter.1 (mem_coe.1 hc)).2
          replace hc' := (mem_filter.1 (mem_coe.1 hc')).2
          have hr : Set.range (antitoneShift M c) = Set.range (antitoneShift M c') := by
            have := congrArg (fun s : Finset (Fin (M + n)) => (s : Set (Fin (M + n)))) h
            simpa only [coe_image, coe_univ, Set.image_univ] using this
          have heq := ((strictMono_antitoneShift hc).range_inj_of_wellFoundedLT
            (strictMono_antitoneShift hc')).1 hr
          funext i
          have hi := congrArg Fin.val (congrFun heq i)
          simp only [antitoneShift] at hi
          have := (c i).2
          have := (c' i).2
          ext
          omega
    _ = (M + n).choose M := by rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- `C(n, k) ≤ (4a)^k` whenever `n ≤ a k` (from `C(n, k) ≤ n^k / k!` and `k^k / k! ≤ e^k`). -/
theorem choose_le_four_mul_pow {n k a : ℕ} (h : n ≤ a * k) : n.choose k ≤ (4 * a) ^ k := by
  have h1 : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have h3 : Real.exp k ≤ 4 ^ k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k
  have h4 : (n : ℝ) ^ k ≤ (a : ℝ) ^ k * (k : ℝ) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) k
  have : ((n.choose k : ℕ) : ℝ) ≤ ((4 * a) ^ k : ℕ) := by
    push_cast
    calc ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / k.factorial := h1
      _ ≤ (a : ℝ) ^ k * (k : ℝ) ^ k / k.factorial := by gcongr
      _ = (a : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by ring
      _ ≤ (a : ℝ) ^ k * 4 ^ k := by gcongr; exact h2.trans h3
      _ = (4 * a) ^ k := by ring
  exact_mod_cast this

/-- `∑_{t ≤ m} (a t + b) 2^{m − t} + a (m + 2) + b = (a + b) 2^{m + 1}`. -/
theorem sum_range_mul_two_pow_sub (a b m : ℕ) :
    ∑ t ∈ range (m + 1), (a * t + b) * 2 ^ (m - t) + a * (m + 2) + b =
      (a + b) * 2 ^ (m + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ]
    have hs : ∑ t ∈ range (m + 1), (a * t + b) * 2 ^ (m + 1 - t) =
        2 * ∑ t ∈ range (m + 1), (a * t + b) * 2 ^ (m - t) := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have ht' : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
      rw [Nat.succ_sub ht', pow_succ]; ring
    rw [hs, Nat.sub_self, pow_zero, pow_succ 2 (m + 1)]
    nlinarith [ih]

end Count

/-! ### A pointwise multiscale bound -/

/-- If `w ≤ δ_t (1 + c_t)` for every `t ≤ m` and `c_m ≤ 1`, then, with `t*` the first scale at
which `c_t ≤ 1` (so that `c_{t*−1} ≥ 2` when `t* ≥ 1`),
`w^r ≤ (2δ₀)^r + ∑_{t < m} (2δ_{t+1})^r c_t`. -/
theorem ofReal_rpow_le_multiscale {w r : ℝ} (hr : 0 ≤ r) {m : ℕ} {δ : ℕ → ℝ}
    (hδ : ∀ t, 0 ≤ δ t) {c : ℕ → ℕ} (hw : ∀ t ≤ m, w ≤ δ t * (1 + c t)) (hm : c m ≤ 1) :
    ENNReal.ofReal w ^ r ≤ ENNReal.ofReal (2 * δ 0) ^ r +
      ∑ t ∈ range m, ENNReal.ofReal (2 * δ (t + 1)) ^ r * (c t : ℝ≥0∞) := by
  classical
  have hex : ∃ t, c t ≤ 1 := ⟨m, hm⟩
  set s := Nat.find hex with hs
  have hsm : s ≤ m := Nat.find_min' hex hm
  have hcs : c s ≤ 1 := Nat.find_spec hex
  have hws : ENNReal.ofReal w ^ r ≤ ENNReal.ofReal (2 * δ s) ^ r := by
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hr
    have h1 := hw s hsm
    have h2 : (c s : ℝ) ≤ 1 := by exact_mod_cast hcs
    nlinarith [hδ s]
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · rw [h0] at hws; exact hws.trans le_self_add
  · obtain ⟨u, hu⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    rw [hu] at hws
    have hcu : ¬ c u ≤ 1 := Nat.find_min hex (by omega)
    have hum : u ∈ range m := mem_range.2 (by omega)
    calc ENNReal.ofReal w ^ r ≤ ENNReal.ofReal (2 * δ (u + 1)) ^ r * (c u : ℝ≥0∞) := by
          refine hws.trans (le_mul_of_one_le_right zero_le ?_)
          exact_mod_cast (by omega : 1 ≤ c u)
      _ ≤ ∑ t ∈ range m, ENNReal.ofReal (2 * δ (t + 1)) ^ r * (c t : ℝ≥0∞) :=
          single_le_sum (f := fun t => ENNReal.ofReal (2 * δ (t + 1)) ^ r * (c t : ℝ≥0∞))
            (fun _ _ => zero_le) hum
      _ ≤ _ := le_add_self

/-! ### Single-scale step brackets, pointwise -/

section Steps

open scoped Classical in
/-- Pointwise width of a step bracket: `0 ≤ δ (stepHi + 1) − δ stepLo ≤ δ (1 + c(x))`, with
`c(x)` the number of levels `i < M` whose cell contains `x`. -/
theorem stepUpper_sub_stepLower_le {S : Finset ℝ} {M : ℕ} {k : ℝ → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hk : Monotone k) (hkM : ∀ x, k x ≤ M) (x : ℝ) :
    0 ≤ stepUpper δ S M k x - stepLower δ S k x ∧
      stepUpper δ S M k x - stepLower δ S k x ≤
        δ * (1 + (#((range M).filter fun i => x ∈ levelCell S k i) : ℝ)) := by
  have h1 := stepLo_le_self S hk x
  have h2 := self_le_stepHi S hk (hkM x)
  have h3 := stepHi_sub_stepLo_le S M k x
  have h4 : ((stepHi S M k x : ℝ) - stepLo S k x) ≤
      (#((range M).filter fun i => x ∈ levelCell S k i) : ℝ) := by
    rw [← Nat.cast_sub (h1.trans h2)]; exact_mod_cast h3
  have h5 : (stepLo S k x : ℝ) ≤ stepHi S M k x := by exact_mod_cast h1.trans h2
  simp only [stepUpper, stepLower]
  constructor <;> nlinarith

open scoped Classical in
theorem measurable_card_levelCell (S : Finset ℝ) (M : ℕ) (k : ℝ → ℕ) :
    Measurable fun x => (#((range M).filter fun i => x ∈ levelCell S k i) : ℝ≥0∞) := by
  have : (fun x => (#((range M).filter fun i => x ∈ levelCell S k i) : ℝ≥0∞)) =
      fun x => ∑ i ∈ range M, (levelCell S k i).indicator 1 x := by
    funext x
    rw [card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ levelCell S k i <;> simp [hx]
  rw [this]
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.indicator (levelCell_ordConnected S k i).measurableSet

/-- A monotone `f : ℝ → [0, 1]` lies in the step bracket built from any `k'` that agrees with
`⌊f / δ⌋` on the grid, provided `δ M ≥ 1`. -/
theorem stepBracket_mem {f : ℝ → ℝ} (hfm : Monotone f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) {S : Finset ℝ} {M : ℕ} (hM : 1 ≤ δ * M) {k' : ℝ → ℕ}
    (hagree : ∀ s ∈ S, k' s = ⌊f s / δ⌋₊) (x : ℝ) :
    stepLower δ S k' x ≤ f x ∧ f x ≤ stepUpper δ S M k' x := by
  set kf : ℝ → ℕ := fun x => ⌊f x / δ⌋₊ with hkfdef
  have hkf : Monotone kf := fun x y h => Nat.floor_le_floor (div_le_div_of_nonneg_right (hfm h)
    hδ.le)
  have hkfM : ∀ x, kf x ≤ M := by
    intro x
    refine (Nat.floor_le_floor (b := (M : ℝ)) ?_).trans (Nat.floor_natCast M).le
    rw [div_le_iff₀ hδ]
    linarith [(hf01 x).2]
  constructor
  · rw [stepLower, stepLo_congr S hagree]
    have h1 : (stepLo S kf x : ℝ) ≤ kf x := by exact_mod_cast stepLo_le_self S hkf x
    have h2 : (kf x : ℝ) ≤ f x / δ := Nat.floor_le (div_nonneg (hf01 x).1 hδ.le)
    calc δ * (stepLo S kf x : ℝ) ≤ δ * (f x / δ) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hδ.le
      _ = f x := by field_simp
  · rw [stepUpper, stepHi_congr S M hagree]
    have h1 : (kf x : ℝ) ≤ stepHi S M kf x := by
      exact_mod_cast self_le_stepHi S hkf (hkfM x)
    have h2 : f x / δ < kf x + 1 := Nat.lt_floor_add_one _
    calc f x = δ * (f x / δ) := by field_simp
      _ ≤ δ * (stepHi S M kf x + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le

end Steps

/-! ### Multiscale brackets -/

section Multiscale

/-- The value step at scale `t`: `δ_t = 2^t / 2^m` (the library's own choice). -/
noncomputable def msStep (m t : ℕ) : ℝ := 2 ^ t / 2 ^ m

/-- The number of value levels at scale `t`: `V_t = 2^{m − t}`. -/
def msLevels (m t : ℕ) : ℕ := 2 ^ (m - t)

/-- The grid parameter at scale `t`: `g_t = 2^{m + R t}`. -/
def msGridSize (m R t : ℕ) : ℕ := 2 ^ (m + R * t)

theorem msStep_pos (m t : ℕ) : 0 < msStep m t := by unfold msStep; positivity

theorem msStep_mul_msLevels {m t : ℕ} (ht : t ≤ m) : msStep m t * msLevels m t = 1 := by
  unfold msStep msLevels
  have h : (2 : ℝ) ^ t * 2 ^ (m - t) = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' ht]
  push_cast
  rw [div_mul_eq_mul_div, h, div_self (by positivity)]

theorem msStep_le_one {m t : ℕ} (ht : t ≤ m) : msStep m t ≤ 1 := by
  unfold msStep
  rw [div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) ht

theorem msGridSize_pos (m R t : ℕ) : 0 < msGridSize m R t := by unfold msGridSize; positivity

variable (Q : Measure ℝ) [IsProbabilityMeasure Q]

/-- The quantile grid of `exists_quantile_grid` at scale `t`: at most `g_t − 1` points, every
interval avoiding it has `Q`-mass at most `1/g_t`. -/
noncomputable def msGrid (m R t : ℕ) : Finset ℝ :=
  (exists_quantile_grid (Q := Q) (msGridSize m R t) (msGridSize_pos m R t)).choose

theorem msGrid_card (m R t : ℕ) : (msGrid Q m R t).card ≤ msGridSize m R t - 1 :=
  (exists_quantile_grid (Q := Q) (msGridSize m R t) (msGridSize_pos m R t)).choose_spec.1

theorem msGrid_spec (m R t : ℕ) (I : Set ℝ) (hI : I.OrdConnected)
    (hIS : ∀ s ∈ msGrid Q m R t, s ∉ I) : Q I ≤ (msGridSize m R t : ℝ≥0∞)⁻¹ :=
  (exists_quantile_grid (Q := Q) (msGridSize m R t) (msGridSize_pos m R t)).choose_spec.2 I
    hI hIS

/-- A multiscale code: one monotone level code (`levelCode`) per scale `t ≤ m`. -/
abbrev MsCode (m R : ℕ) : Type :=
  (t : Fin (m + 1)) → Fin (msLevels m t) → Fin ((msGrid Q m R t).card + 1)

variable {Q} {m R : ℕ}

/-- The level function decoded at scale `t` (`0` beyond `m`). -/
noncomputable def msDecode (C : MsCode Q m R) (t : ℕ) : ℝ → ℕ :=
  if h : t < m + 1 then levelDecode (msGrid Q m R t) (msLevels m t) (C ⟨t, h⟩) else 0

/-- Lower multiscale bracket: the maximum over the scales `t ≤ m` of the step lower brackets. -/
noncomputable def msLower (C : MsCode Q m R) (x : ℝ) : ℝ :=
  (range (m + 1)).sup' ⟨0, mem_range.2 (Nat.succ_pos m)⟩ fun t =>
    stepLower (msStep m t) (msGrid Q m R t) (msDecode C t) x

/-- Upper multiscale bracket: the minimum over the scales `t ≤ m` of the step upper brackets. -/
noncomputable def msUpper (C : MsCode Q m R) (x : ℝ) : ℝ :=
  (range (m + 1)).inf' ⟨0, mem_range.2 (Nat.succ_pos m)⟩ fun t =>
    stepUpper (msStep m t) (msGrid Q m R t) (msLevels m t) (msDecode C t) x

open scoped Classical in
/-- The level-cell count at scale `t` and point `x`. -/
noncomputable def msCount (C : MsCode Q m R) (t : ℕ) (x : ℝ) : ℕ :=
  #((range (msLevels m t)).filter fun i => x ∈ levelCell (msGrid Q m R t) (msDecode C t) i)

theorem monotone_msDecode (C : MsCode Q m R) (t : ℕ) : Monotone (msDecode C t) := by
  unfold msDecode; split_ifs
  · exact monotone_levelDecode _ _ _
  · exact monotone_const

theorem msDecode_le (C : MsCode Q m R) (t : ℕ) (x : ℝ) : msDecode C t x ≤ msLevels m t := by
  unfold msDecode; split_ifs
  · exact levelDecode_le _ _ _ x
  · exact Nat.zero_le _

theorem lower_le_msLower (C : MsCode Q m R) {t : ℕ} (ht : t ≤ m) (x : ℝ) :
    stepLower (msStep m t) (msGrid Q m R t) (msDecode C t) x ≤ msLower C x :=
  le_sup' (fun t => stepLower (msStep m t) (msGrid Q m R t) (msDecode C t) x)
    (mem_range.2 (by omega))

theorem msUpper_le_upper (C : MsCode Q m R) {t : ℕ} (ht : t ≤ m) (x : ℝ) :
    msUpper C x ≤ stepUpper (msStep m t) (msGrid Q m R t) (msLevels m t) (msDecode C t) x :=
  inf'_le (fun t => stepUpper (msStep m t) (msGrid Q m R t) (msLevels m t) (msDecode C t) x)
    (mem_range.2 (by omega))

theorem monotone_msLower (C : MsCode Q m R) : Monotone (msLower C) := by
  intro x y hxy
  refine sup'_le _ _ fun t ht => ?_
  exact (monotone_stepLower (msStep_pos m t).le _ _ hxy).trans
    (lower_le_msLower C (Nat.lt_succ_iff.1 (mem_range.1 ht)) y)

theorem monotone_msUpper (C : MsCode Q m R) : Monotone (msUpper C) := by
  intro x y hxy
  refine le_inf' _ _ fun t ht => ?_
  exact (msUpper_le_upper C (Nat.lt_succ_iff.1 (mem_range.1 ht)) x).trans
    (monotone_stepUpper (msStep_pos m t).le _ _ _ hxy)

theorem msLower_mem (C : MsCode Q m R) (x : ℝ) : msLower C x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_trans ?_ (lower_le_msLower C (Nat.zero_le m) x), sup'_le _ _ fun t ht => ?_⟩
  · exact mul_nonneg (msStep_pos m 0).le (Nat.cast_nonneg _)
  · have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
    have h1 : (stepLo (msGrid Q m R t) (msDecode C t) x : ℝ) ≤ msLevels m t := by
      exact_mod_cast stepLo_le_of_le (msDecode_le C t) x
    calc stepLower (msStep m t) (msGrid Q m R t) (msDecode C t) x
        ≤ msStep m t * msLevels m t := mul_le_mul_of_nonneg_left h1 (msStep_pos m t).le
      _ = 1 := msStep_mul_msLevels htm

theorem msUpper_mem (C : MsCode Q m R) (x : ℝ) : msUpper C x ∈ Icc (0 : ℝ) 2 := by
  refine ⟨le_inf' _ _ fun t _ => ?_, (msUpper_le_upper C (Nat.zero_le m) x).trans ?_⟩
  · exact mul_nonneg (msStep_pos m t).le (by positivity)
  · have h1 : (stepHi (msGrid Q m R 0) (msLevels m 0) (msDecode C 0) x : ℝ) ≤ msLevels m 0 := by
      exact_mod_cast stepHi_le _ _ _ x
    have h2 := msStep_mul_msLevels (m := m) (Nat.zero_le m)
    have h3 := msStep_le_one (m := m) (Nat.zero_le m)
    have h4 := msStep_pos m 0
    simp only [stepUpper]
    nlinarith

/-- The multiscale brackets are admissible `L_p(Q)` brackets. -/
theorem msBracket_admissible (C : MsCode Q m R) (p : ℝ≥0∞) :
    LpAdmissible Q p (msLower C) fun x => max (msLower C x) (msUpper C x) := by
  have hmL := (monotone_msLower C).measurable
  have hmU := ((monotone_msLower C).sup (monotone_msUpper C)).measurable
  simp only [LpAdmissible, ← memLp_iff_eLpNorm_of_isFiniteMeasure]
  refine ⟨hmL, hmU, MemLp.of_bound hmL.aestronglyMeasurable 2
    (Eventually.of_forall fun x => ?_), MemLp.of_bound hmU.aestronglyMeasurable 2
    (Eventually.of_forall fun x => ?_)⟩
  · have := msLower_mem C x
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; linarith [this.2]
  · have h1 := msLower_mem C x
    have h2 := msUpper_mem C x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left h1.1)]
    exact max_le (by linarith [h1.2]) h2.2

/-- Pointwise width of a multiscale bracket at every scale `t ≤ m`. -/
theorem msWidth_le (C : MsCode Q m R) (x : ℝ) {t : ℕ} (ht : t ≤ m) :
    max (msLower C x) (msUpper C x) - msLower C x ≤ msStep m t * (1 + msCount C t x) := by
  have hL := lower_le_msLower C ht x
  have hU := msUpper_le_upper C ht x
  obtain ⟨h0, h1⟩ := stepUpper_sub_stepLower_le (S := msGrid Q m R t) (M := msLevels m t)
    (msStep_pos m t).le (monotone_msDecode C t) (msDecode_le C t) x
  have h1' : _ ≤ msStep m t * (1 + (msCount C t x : ℝ)) := h1
  rcases le_total (msLower C x) (msUpper C x) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h, sub_self]
    exact h0.trans h1'

open scoped Classical in
theorem msCount_last_le (C : MsCode Q m R) (x : ℝ) : msCount C m x ≤ 1 := by
  unfold msCount
  refine (card_filter_le _ _).trans ?_
  simp [msLevels]

/-- The real arithmetic of one scale: for `t < m`,
`(2 δ_{t+1})^r V_t / g_t ≤ (2/2^m)^r 2^R (1/2)^t` when `1 ≤ r ≤ R`. -/
theorem msTerm_le {r : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) {t : ℕ} (ht : t < m) :
    (2 * msStep m (t + 1)) ^ r * ((msLevels m t : ℝ) * (msGridSize m R t : ℝ)⁻¹) ≤
      (2 / 2 ^ m) ^ r * (2 ^ R * (1 / 2) ^ t) := by
  have hr0 : 0 ≤ r := by linarith
  have h2 : 2 * msStep m (t + 1) = 2 / 2 ^ m * 2 ^ (t + 1) := by unfold msStep; ring
  rw [h2, Real.mul_rpow (by positivity) (by positivity)]
  have h3 : ((2 : ℝ) ^ (t + 1)) ^ r ≤ (2 : ℝ) ^ ((t + 1) * R) := by
    calc ((2 : ℝ) ^ (t + 1)) ^ r ≤ ((2 : ℝ) ^ (t + 1)) ^ (R : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hR
      _ = (2 : ℝ) ^ ((t + 1) * R) := by rw [Real.rpow_natCast, ← pow_mul]
  have h4 : (2 : ℝ) ^ ((t + 1) * R) * (msLevels m t : ℝ) * (msGridSize m R t : ℝ)⁻¹ =
      2 ^ R * (1 / 2) ^ t := by
    unfold msLevels msGridSize
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht.le
    rw [Nat.add_sub_cancel_left]
    push_cast
    rw [one_div_pow]
    field_simp
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [mul_assoc]
  calc (2 / 2 ^ m : ℝ) ^ r * (((2 : ℝ) ^ (t + 1)) ^ r *
        ((msLevels m t : ℝ) * (msGridSize m R t : ℝ)⁻¹))
      ≤ (2 / 2 ^ m : ℝ) ^ r * ((2 : ℝ) ^ ((t + 1) * R) *
        ((msLevels m t : ℝ) * (msGridSize m R t : ℝ)⁻¹)) := by gcongr
    _ = (2 / 2 ^ m) ^ r * (2 ^ R * (1 / 2) ^ t) := by rw [← h4]; ring

/-- **Size of a multiscale bracket.** For every multiscale code (not only those of members of
the class), `‖max(L, U) − L‖_{Q,r} ≤ (2/2^m)(1 + 2^{R+1})` when `1 ≤ r ≤ R`. -/
theorem eLpNorm_msBracket_le {r : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) (C : MsCode Q m R) :
    eLpNorm ((fun x => max (msLower C x) (msUpper C x)) - msLower C) (ENNReal.ofReal r) Q ≤
      ENNReal.ofReal (2 / 2 ^ m * (1 + 2 ^ (R + 1))) := by
  have hr0 : 0 ≤ r := by linarith
  have hp0 : ENNReal.ofReal r ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  set w := (fun x => max (msLower C x) (msUpper C x)) - msLower C with hwdef
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    simp only [hwdef, Pi.sub_apply]; linarith [le_max_left (msLower C x) (msUpper C x)]
  have hwm : Measurable w :=
    ((monotone_msLower C).sup (monotone_msUpper C)).measurable.sub
      (monotone_msLower C).measurable
  set a : ℝ := 2 / 2 ^ m with hadef
  have ha : 0 < a := by positivity
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * msStep m 0) ^ r
  set B : ℕ → ℝ≥0∞ := fun t => ENNReal.ofReal (2 * msStep m (t + 1)) ^ r
  have hpt : ∀ x, ‖w x‖ₑ ^ r ≤ A + ∑ t ∈ range m, B t * (msCount C t x : ℝ≥0∞) := by
    intro x
    rw [Real.eNorm_eq_ofReal (hw0 x)]
    exact ofReal_rpow_le_multiscale hr0 (fun t => (msStep_pos m t).le)
      (fun t ht => msWidth_le C x ht) (msCount_last_le C x)
  have hmc : ∀ t, Measurable fun x => (msCount C t x : ℝ≥0∞) := fun t => by
    unfold msCount; exact measurable_card_levelCell _ _ _
  have hint : ∫⁻ x, ‖w x‖ₑ ^ r ∂Q ≤ ENNReal.ofReal (a ^ r * (1 + 2 ^ (R + 1))) := by
    calc ∫⁻ x, ‖w x‖ₑ ^ r ∂Q
        ≤ ∫⁻ x, (A + ∑ t ∈ range m, B t * (msCount C t x : ℝ≥0∞)) ∂Q := lintegral_mono hpt
      _ = A + ∑ t ∈ range m, B t * ∫⁻ x, (msCount C t x : ℝ≥0∞) ∂Q := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum _ fun t _ => (hmc t).const_mul _]
          congr 1
          exact sum_congr rfl fun t _ => lintegral_const_mul _ (hmc t)
      _ ≤ A + ∑ t ∈ range m, B t * ((msLevels m t : ℝ≥0∞) * (msGridSize m R t : ℝ≥0∞)⁻¹) := by
          gcongr with t ht
          unfold msCount
          exact lintegral_card_levelCell_le _ _ _ (msGrid_spec Q m R t)
      _ ≤ ENNReal.ofReal (a ^ r) +
            ∑ t ∈ range m, ENNReal.ofReal (a ^ r * (2 ^ R * (1 / 2) ^ t)) := by
          gcongr with t ht
          · have : 2 * msStep m 0 = a := by simp only [msStep, pow_zero, hadef]; ring
            show ENNReal.ofReal (2 * msStep m 0) ^ r ≤ _
            rw [this, ENNReal.ofReal_rpow_of_nonneg ha.le hr0]
          · have hg : (0 : ℝ) < msGridSize m R t := by exact_mod_cast msGridSize_pos m R t
            show ENNReal.ofReal (2 * msStep m (t + 1)) ^ r * _ ≤ _
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (msGridSize m R t),
              ← ENNReal.ofReal_inv_of_pos hg, ← ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (mul_pos two_pos (msStep_pos m _)).le hr0,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos two_pos (msStep_pos m _)).le r)]
            exact ENNReal.ofReal_le_ofReal (msTerm_le hr hR (mem_range.1 ht))
      _ = ENNReal.ofReal (a ^ r + ∑ t ∈ range m, a ^ r * (2 ^ R * (1 / 2) ^ t)) := by
          rw [ENNReal.ofReal_add (by positivity)
              (sum_nonneg fun t _ => by positivity),
            ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity]
      _ ≤ ENNReal.ofReal (a ^ r * (1 + 2 ^ (R + 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_sum, ← mul_sum]
          have := sum_geometric_two_le m
          have h2 : (0 : ℝ) < 2 ^ R := by positivity
          have h3 : (2 : ℝ) ^ (R + 1) = 2 ^ R * 2 := pow_succ _ _
          have h4 : 0 < a ^ r := Real.rpow_pos_of_pos ha r
          have h5 := mul_le_mul_of_nonneg_left this h2.le
          nlinarith [mul_le_mul_of_nonneg_left h5 h4.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hwm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr0]
  calc (∫⁻ x, ‖w x‖ₑ ^ r ∂Q) ^ (1 / r)
      ≤ ENNReal.ofReal (a ^ r * (1 + 2 ^ (R + 1))) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal (a * (1 + 2 ^ (R + 1)) ^ (1 / r)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), one_div,
          Real.rpow_rpow_inv ha.le (by linarith)]
    _ ≤ ENNReal.ofReal (a * (1 + 2 ^ (R + 1))) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ha.le)
        calc ((1 : ℝ) + 2 ^ (R + 1)) ^ (1 / r) ≤ (1 + 2 ^ (R + 1)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [pow_pos (two_pos (α := ℝ)) (R + 1)])
                (by rw [div_le_one (by linarith)]; exact hr)
          _ = 1 + 2 ^ (R + 1) := Real.rpow_one _

variable (Q m R) in
/-- The multiscale code of `f`: at each scale `t ≤ m`, the level code of `⌊f / δ_t⌋` on the
grid of scale `t`. -/
noncomputable def msCodeOf (f : ℝ → ℝ) : MsCode Q m R := fun t =>
  levelCode (msGrid Q m R t) (msLevels m t) fun x => ⌊f x / msStep m t⌋₊

/-- A monotone `f : ℝ → [0, 1]` lies in the multiscale bracket of its own code. -/
theorem msBracket_mem {f : ℝ → ℝ} (hfm : Monotone f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (x : ℝ) :
    msLower (msCodeOf Q m R f) x ≤ f x ∧ f x ≤ msUpper (msCodeOf Q m R f) x := by
  have key : ∀ t ≤ m,
      stepLower (msStep m t) (msGrid Q m R t) (msDecode (msCodeOf Q m R f) t) x ≤ f x ∧
        f x ≤ stepUpper (msStep m t) (msGrid Q m R t) (msLevels m t)
          (msDecode (msCodeOf Q m R f) t) x := by
    intro t ht
    have hδ := msStep_pos m t
    have hM : 1 ≤ msStep m t * msLevels m t := (msStep_mul_msLevels ht).ge
    have hkf : Monotone fun x => ⌊f x / msStep m t⌋₊ := fun x y h =>
      Nat.floor_le_floor (div_le_div_of_nonneg_right (hfm h) hδ.le)
    have hkfM : ∀ x, ⌊f x / msStep m t⌋₊ ≤ msLevels m t := by
      intro x
      refine (Nat.floor_le_floor (b := ((msLevels m t : ℕ) : ℝ)) ?_).trans
        (Nat.floor_natCast _).le
      rw [div_le_iff₀ hδ]
      linarith [(hf01 x).2]
    refine stepBracket_mem hfm hf01 hδ hM (fun s hs => ?_) x
    unfold msDecode
    split_ifs with h
    · exact levelDecode_levelCode hkf hkfM hs
    · omega
  refine ⟨sup'_le _ _ fun t ht => (key t (Nat.lt_succ_iff.1 (mem_range.1 ht))).1,
    le_inf' _ _ fun t ht => (key t (Nat.lt_succ_iff.1 (mem_range.1 ht))).2⟩

end Multiscale

/-! ### Counting the multiscale codes and Theorem 2.7.9 -/

section Main

variable {Q : Measure ℝ} [IsProbabilityMeasure Q]

/-- The count of one scale: `C(V_t + g_t, V_t) ≤ 2^{((R+1) t + 3) V_t}` for `t ≤ m`. -/
theorem msScale_choose_le {m R t : ℕ} (ht : t ≤ m) :
    (msLevels m t + msGridSize m R t).choose (msLevels m t) ≤
      2 ^ (((R + 1) * t + 3) * msLevels m t) := by
  refine (choose_le_four_mul_pow (a := 2 ^ ((R + 1) * t + 1)) ?_).trans (le_of_eq ?_)
  · unfold msLevels msGridSize
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_sub_cancel_left]
    have h1 : 2 ^ d ≤ 2 ^ (t + d + R * t) := Nat.pow_le_pow_right two_pos (by omega)
    have h2 : 2 ^ ((R + 1) * t + 1) * 2 ^ d = 2 * 2 ^ (t + d + R * t) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    rw [h2]; linarith
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_mul]; congr 1; ring

open scoped Classical in
/-- **Number of multiscale codes**: at most `2^{(R+4) 2^{m+1}}`. -/
theorem card_msCodes_le (m R : ℕ) :
    #(Fintype.piFinset fun t : Fin (m + 1) =>
      (univ.filter fun c : Fin (msLevels m t) → Fin ((msGrid Q m R t).card + 1) => Antitone c))
      ≤ 2 ^ ((R + 4) * 2 ^ (m + 1)) := by
  rw [Fintype.card_piFinset]
  calc ∏ t : Fin (m + 1), #(univ.filter
        fun c : Fin (msLevels m t) → Fin ((msGrid Q m R t).card + 1) => Antitone c)
      ≤ ∏ t : Fin (m + 1), 2 ^ (((R + 1) * (t : ℕ) + 3) * msLevels m t) := by
        refine Finset.prod_le_prod fun t _ => ?_
        refine (card_filter_antitone_le_choose _ _).trans ?_
        refine (Nat.choose_le_choose _ (Nat.add_le_add_left
          ((msGrid_card Q m R t).trans (Nat.sub_le _ _)) _)).trans ?_
        exact msScale_choose_le (Nat.lt_succ_iff.1 t.2)
    _ = 2 ^ ∑ t ∈ range (m + 1), ((R + 1) * t + 3) * 2 ^ (m - t) := by
        rw [prod_pow_eq_pow_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun t => ((R + 1) * t + 3) * 2 ^ (m - t)) (m + 1)
    _ ≤ _ := by
        refine Nat.pow_le_pow_right two_pos ?_
        have h := sum_range_mul_two_pow_sub (R + 1) 3 m
        rw [show R + 1 + 3 = R + 4 by ring] at h
        rw [← h, add_assoc]
        exact Nat.le_add_right _ _

open scoped Classical in
/-- **Multiscale count for nondecreasing functions** (toward Theorem 2.7.9, p. 239): for every
probability measure `Q` on `ℝ`, `1 ≤ r ≤ R` and `m` with `(2/2^m)(1 + 2^{R+1}) < ε`, the
nondecreasing functions `ℝ → [0, 1]` satisfy `N_[](ε, ·, L_r(Q)) ≤ 2^{(R+4) 2^{m+1}}`. -/
theorem lpBracketingNumber_increasing_le_multiscale {r ε : ℝ} (hr : 1 ≤ r) {m R : ℕ}
    (hR : r ≤ R) (hm : 2 / 2 ^ m * (1 + 2 ^ (R + 1)) < ε) :
    lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) increasingUnitClass ≤
      ((2 ^ ((R + 4) * 2 ^ (m + 1)) : ℕ) : ℕ∞) := by
  have hε : 0 < ε := lt_of_le_of_lt (by positivity) hm
  set T : Finset (MsCode Q m R) := Fintype.piFinset fun t =>
    (univ.filter fun c : Fin (msLevels m t) → Fin ((msGrid Q m R t).card + 1) => Antitone c)
  set e := T.equivFin
  set b : Fin T.card → (ℝ → ℝ) × (ℝ → ℝ) := fun j =>
    (msLower (e.symm j).1, fun x => max (msLower (e.symm j).1 x) (msUpper (e.symm j).1 x))
  have hcover : IsBracketCover (LpAdmissible Q (ENNReal.ofReal r))
      (lpBracketSize Q (ENNReal.ofReal r)) (ENNReal.ofReal ε) increasingUnitClass b := by
    refine ⟨fun j => ⟨msBracket_admissible _ _, fun x => le_max_left _ _, ?_⟩, fun f hf => ?_⟩
    · exact (eLpNorm_msBracket_le hr hR _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hm)
    · obtain ⟨hfm, hf01⟩ := hf
      have hmem : msCodeOf Q m R f ∈ T := Fintype.mem_piFinset.2 fun t =>
        mem_filter.2 ⟨mem_univ _, antitone_levelCode _ _ _⟩
      refine ⟨e ⟨msCodeOf Q m R f, hmem⟩, fun x => ?_, fun x => ?_⟩
      · simp only [b, Equiv.symm_apply_apply]
        exact (msBracket_mem (Q := Q) (m := m) (R := R) hfm hf01 x).1
      · simp only [b, Equiv.symm_apply_apply]
        exact le_max_of_le_right (msBracket_mem (Q := Q) (m := m) (R := R) hfm hf01 x).2
  calc lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) increasingUnitClass
      ≤ ((T.card : ℕ) : ℕ∞) := iInf₂_le _ ⟨b, hcover⟩
    _ ≤ _ := by exact_mod_cast card_msCodes_le m R

/-- **Multiscale count for monotone functions** (Theorem 2.7.9, p. 239, before taking
logarithms): under the hypotheses of `lpBracketingNumber_increasing_le_multiscale`,
`N_[](ε, 𝓕, L_r(Q)) ≤ 2 · 2^{(R+4) 2^{m+1}}`, by the reflection `f ↦ 1 − f`. -/
theorem lpBracketingNumber_monotoneUnitClass_le_multiscale {r ε : ℝ} (hr : 1 ≤ r) {m R : ℕ}
    (hR : r ≤ R) (hm : 2 / 2 ^ m * (1 + 2 ^ (R + 1)) < ε) :
    lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass ≤
      ((2 * 2 ^ ((R + 4) * 2 ^ (m + 1)) : ℕ) : ℕ∞) := by
  have hle := lpBracketingNumber_increasing_le_multiscale (Q := Q) hr hR hm
  have hne : lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) increasingUnitClass
      ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top hne
  set n := (lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε)
    increasingUnitClass).toNat
  have hn : n ≤ 2 ^ ((R + 4) * 2 ^ (m + 1)) := by
    have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
    rwa [ENat.toNat_natCast] at this
  calc lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass
      ≤ ((n + n : ℕ) : ℕ∞) := iInf₂_le _ ⟨_, isBracketCover_monotoneUnitClass hb⟩
    _ ≤ _ := by exact_mod_cast (by omega : n + n ≤ 2 * 2 ^ ((R + 4) * 2 ^ (m + 1)))

/-- The constant `K(r) = 1 + 4 (R + 4)(3 + 2^{R+2})`, `R = ⌈r⌉`, of
`log_lpBracketingNumber_monotoneUnitClass_le_general` (the library's own; the book's `K` is
unspecified). -/
noncomputable def monotoneGeneralConst (r : ℝ) : ℝ :=
  1 + 4 * ((⌈r⌉₊ : ℝ) + 4) * (3 + 2 ^ (⌈r⌉₊ + 2))

/-- **Theorem 2.7.9** (p. 239): for every probability measure `Q` on `ℝ`, every `r ≥ 1` and
`0 < ε ≤ 1` (for `ε > 1` the single bracket `[0, 1]` suffices; not stated formally),
`log N_[](ε, 𝓕, L_r(Q)) ≤ K(r) ε⁻¹` for the class `𝓕` of monotone functions `ℝ → [0, 1]`, with
`K(r) = monotoneGeneralConst r` depending on `r` only. -/
theorem log_lpBracketingNumber_monotoneUnitClass_le_general {r ε : ℝ} (hr : 1 ≤ r)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
      Real.log (lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε)
        monotoneUnitClass).toNat ≤ monotoneGeneralConst r * ε⁻¹ := by
  set R := ⌈r⌉₊ with hRdef
  have hR : r ≤ R := Nat.le_ceil r
  set A : ℝ := 2 * (1 + 2 ^ (R + 1)) / ε with hAdef
  have hA : 0 < A := by positivity
  set n0 := ⌈A⌉₊ with hn0
  have hn0pos : 0 < n0 := Nat.ceil_pos.2 hA
  set m := Nat.log 2 n0 + 1 with hmdef
  have h1 : n0 < 2 ^ m := Nat.lt_pow_succ_log_self one_lt_two n0
  have h2 : 2 ^ m ≤ 2 * n0 := by
    rw [hmdef, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn0pos.ne')
  have hAm : A < 2 ^ m := by
    have : ((n0 : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    exact (Nat.le_ceil A).trans_lt this
  have hm2 : (2 : ℝ) ^ m ≤ 2 * (A + 1) := by
    have h3 : (n0 : ℝ) < A + 1 := Nat.ceil_lt_add_one hA.le
    have h4 : ((2 ^ m : ℕ) : ℝ) ≤ ((2 * n0 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h4
    linarith
  have hm : 2 / 2 ^ m * (1 + 2 ^ (R + 1)) < ε := by
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2m]
    rw [hAdef, div_lt_iff₀ hε] at hAm
    linarith
  have hle := lpBracketingNumber_monotoneUnitClass_le_multiscale (Q := Q) hr hR hm
  set N := lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass
  have hne : N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  refine ⟨hne, ?_⟩
  set E := (R + 4) * 2 ^ (m + 1) with hEdef
  have hn : N.toNat ≤ 2 * 2 ^ E := by
    have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)
    rwa [ENat.toNat_natCast] at this
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : Real.log N.toNat ≤ (1 + E) * Real.log 2 := by
    rcases Nat.eq_zero_or_pos N.toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    calc Real.log N.toNat ≤ Real.log ((2 * 2 ^ E : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)
      _ = (1 + E) * Real.log 2 := by
          rw [← pow_succ', Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hE : (E : ℝ) ≤ 4 * ((R : ℝ) + 4) * (A + 1) := by
    rw [hEdef]; push_cast; rw [pow_succ]
    have : (0 : ℝ) ≤ (R : ℝ) + 4 := by positivity
    nlinarith
  have hu : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε, hε1⟩
  have hA1 : A + 1 ≤ (3 + 2 ^ (R + 2)) * ε⁻¹ := by
    have h5 : (2 : ℝ) ^ (R + 2) = 2 * 2 ^ (R + 1) := by ring
    have h6 : A = 2 * (1 + 2 ^ (R + 1)) * ε⁻¹ := by rw [hAdef, div_eq_mul_inv]
    rw [h6, h5]
    nlinarith
  have hR4 : (0 : ℝ) ≤ 4 * ((R : ℝ) + 4) := by positivity
  unfold monotoneGeneralConst
  rw [← hRdef]
  calc Real.log N.toNat ≤ (1 + E) * Real.log 2 := hlogN
    _ ≤ 1 + E := by nlinarith
    _ ≤ 1 + 4 * ((R : ℝ) + 4) * ((3 + 2 ^ (R + 2)) * ε⁻¹) := by
        have := mul_le_mul_of_nonneg_left hA1 hR4
        linarith
    _ ≤ (1 + 4 * ((R : ℝ) + 4) * (3 + 2 ^ (R + 2))) * ε⁻¹ := by nlinarith

/-- **Theorem 2.7.9** (p. 239), existential form: there is `K` depending only on `r` such that
`log N_[](ε, 𝓕, L_r(Q)) ≤ K/ε` for every probability measure `Q` on `ℝ` and `0 < ε ≤ 1`. -/
theorem exists_log_lpBracketingNumber_monotoneUnitClass_le {r : ℝ} (hr : 1 ≤ r) :
    ∃ K : ℝ, ∀ (Q : Measure ℝ), IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε) monotoneUnitClass ≠ ⊤ ∧
        Real.log (lpBracketingNumber Q (ENNReal.ofReal r) (ENNReal.ofReal ε)
          monotoneUnitClass).toNat ≤ K / ε :=
  ⟨monotoneGeneralConst r, fun Q _ ε hε hε1 => by
    rw [div_eq_mul_inv]
    exact log_lpBracketingNumber_monotoneUnitClass_le_general hr hε hε1⟩

end Main

end EmpiricalProcess
