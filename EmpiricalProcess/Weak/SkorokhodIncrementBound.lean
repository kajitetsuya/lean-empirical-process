/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness
import EmpiricalProcess.Weak.SkorokhodHalfLineCounterexamples
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Theorem 1.14.22: tightness in `D[0, ∞)` under mixed increment bounds

van der Vaart and Wellner (2023), §1.14.2.2, pp. 98–100: **Theorem 1.14.22** (tightness under
bounds on `E(|X(u) − X(t)| ∧ |X(t) − X(s)| ∧ 1)^p`) and its chaining inequality **(1.14.23)**.

## Main declarations

* `minIncrement a b c = min (d(c, b), d(b, a), 1)`: the capped smaller increment of a triple.
* `minIncrement_grid_le`: **(1.14.23)**, the chaining inequality on the dyadic grids: for a
  window `[(j₀ − 1)2^{-k}, (j₀ + 1)2^{-k}]`, every ordered triple of points of the grid
  `2^{-m}ℤ` in the window has `minIncrement ≤ 3 ∑_{l=k}^m β_l`, where `β_l` bounds the
  `minIncrement` of consecutive triples of the grid `2^{-l}ℤ` in the window.
* `minIncrement_le_tsum`: its consequence for a right-continuous function and all triples
  `s ≤ t ≤ u` with `u − s < 2^{-k}`.
* `exists_forall_measure_lt_minIncrement_le`: **Theorem 1.14.22, first assertion**, in a uniform
  form: for every `T, ε, η > 0` there is `δ > 0` with
  `P*(sup_{t ≤ T} sup_{s < t < u, u − s < δ} d(X(u), X(t)) ∧ d(X(t), X(s)) > ε) ≤ η` for every `n`.
* `asymptoticallyTight_skorokhodHalfLine_of_minIncrement`: **Theorem 1.14.22, second assertion**,
  corrected: with marginal tightness on a dense set and `Xₙ(δₙ) − Xₙ(0) → 0` in probability
  added to the hypotheses.
* `not_asymptoticallyTight_const_nat`, `not_asymptoticallyTight_halfLineJump_inv`: the
  counterexamples to the second assertion as printed.
* `lintegral_rpow_le_of_measure_lt_le`, `exists_moment_minIncrement_of_tail`:
  **Problem 1.14.26**, tail bounds `P(· > x) ≤ x^{-q} (F(u) − F(s))^{1 + r}` give the moment
  condition for `p > q`.

## Conventions and deviations

* The paths are evaluated at real times through `t ↦ X(t ∨ 0)`. The first assertion holds for
  values in any metric space with its Borel σ-field and second countable topology (the book:
  `ℝ`), measurable coordinates and any measures (the book: probability measures); the moment
  hypothesis is a Lebesgue integral of `ofReal`, and the function `F` need only be continuous and
  strictly increasing on `[0, T]` (the book: on `[0, ∞)`, with values in `[0, ∞)`).
* The first assertion is proved uniformly in `n` (the book: as `n → ∞` followed by `δ → 0`). As
  in the book, the general case is reduced to `F = id` by a time change, here the inverse of `F`
  on `[0, T + 1]`, extended by constants (`timeChangeInverse`). The chaining replaces the book's
  sums `Δ_m` (sums of `p`-th powers over the grid) by maxima over the grid, controlled by Markov's
  inequality at thresholds `η_l = 2^{-l r / (2p)}`; this handles `p ≥ 1` and `p < 1` at once.
  In the induction (1.14.23) the triples are only required to be ordered (`s₁ ≤ s₂ ≤ s₃`), which
  absorbs the book's remark on triplets that lose strict order.
* **Book error (Theorem 1.14.22, "in particular", p. 99).** The asymptotic tightness does not
  follow from the moment condition. The constant paths `Xₙ ≡ n` satisfy it (all increments
  vanish) and are not asymptotically tight (`not_asymptoticallyTight_const_nat`); the paths
  `Xₙ = 1[1/(n + 1), ∞)` satisfy it (a single jump makes one of any two adjacent increments
  vanish), have marginals in `{0, 1}`, and are not asymptotically tight
  (`not_asymptoticallyTight_halfLineJump_inv`). The book's proof applies Theorem 1.14.18, whose
  hypotheses also include marginal tightness on a dense set and `Xₙ(δₙ) − Xₙ(0) → 0` in
  probability; neither follows from the moment condition. With these two hypotheses added the
  conclusion holds (`asymptoticallyTight_skorokhodHalfLine_of_minIncrement`, values in a separable
  real Banach space).
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### The capped minimal increment -/

section MinIncrement

variable {E : Type*} [PseudoMetricSpace E]

/-- **The capped smaller increment** `d(c, b) ∧ d(b, a) ∧ 1` of a triple `(a, b, c)`
(for `a = X(s)`, `b = X(t)`, `c = X(u)`, the quantity of Theorem 1.14.22). -/
noncomputable def minIncrement (a b c : E) : ℝ := min (min (dist c b) (dist b a)) 1

theorem minIncrement_nonneg (a b c : E) : 0 ≤ minIncrement a b c :=
  le_min (le_min dist_nonneg dist_nonneg) zero_le_one

theorem minIncrement_le_one (a b c : E) : minIncrement a b c ≤ 1 := min_le_right _ _

theorem minIncrement_self_left (a c : E) : minIncrement a a c = 0 := by
  simp [minIncrement, dist_self]

theorem minIncrement_self_right (a b : E) : minIncrement a b b = 0 := by
  simp [minIncrement, dist_self]

theorem lt_minIncrement_of_lt {a b c : E} {ε : ℝ} (h : ε < min (dist c b) (dist b a)) :
    min ε (1 / 2) < minIncrement a b c :=
  lt_min ((min_le_left _ _).trans_lt h) ((min_le_right _ _).trans_lt (by norm_num))

private theorem min_one_le_add_of_le {A A' x y z : ℝ} (hA' : 0 ≤ A') (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (h : A ≤ A' + x + y + z) :
    min A 1 ≤ min A' 1 + min x 1 + min y 1 + min z 1 := by
  simp only [min_def]; split_ifs <;> linarith

/-- **Perturbation of the minimal increment**: moving the three points by `d(a, a')`,
`d(b, b')`, `d(c, c')` changes the capped smaller increment by at most the sum of the capped
displacements (the two applications of the triangle inequality on p. 99). -/
theorem minIncrement_le_add (a b c a' b' c' : E) :
    minIncrement a b c ≤ minIncrement a' b' c' + min (dist a a') 1 + min (dist b b') 1 +
      min (dist c c') 1 := by
  have h1 : dist c b ≤ dist c' b' + dist a a' + dist b b' + dist c c' := by
    have := dist_triangle4 c c' b' b
    rw [dist_comm b' b] at this; linarith [dist_nonneg (x := a) (y := a')]
  have h2 : dist b a ≤ dist b' a' + dist a a' + dist b b' + dist c c' := by
    have := dist_triangle4 b b' a' a
    rw [dist_comm a' a] at this; linarith [dist_nonneg (x := c) (y := c')]
  have h3 : min (dist c b) (dist b a) ≤
      min (dist c' b') (dist b' a') + dist a a' + dist b b' + dist c c' := by
    simp only [min_def]; split_ifs <;> linarith
  exact min_one_le_add_of_le (le_min dist_nonneg dist_nonneg) dist_nonneg dist_nonneg
    dist_nonneg h3

theorem continuous_minIncrement : Continuous fun p : E × E × E => minIncrement p.1 p.2.1 p.2.2 :=
  (((continuous_snd.comp continuous_snd).dist (continuous_fst.comp continuous_snd)).min
    ((continuous_fst.comp continuous_snd).dist continuous_fst)).min continuous_const

end MinIncrement

/-! ### The chaining inequality (1.14.23) -/

section Chaining

variable {E : Type*} [PseudoMetricSpace E]

/-- The value of `y` at the point `c 2^{-l}` of the dyadic grid of level `l`. -/
noncomputable def dyadicEval (y : ℝ → E) (l : ℕ) (c : ℤ) : E := y ((c : ℝ) / 2 ^ l)

omit [PseudoMetricSpace E] in
theorem dyadicEval_two_mul (y : ℝ → E) (l : ℕ) (c : ℤ) :
    dyadicEval y (l + 1) (2 * c) = dyadicEval y l c := by
  simp only [dyadicEval]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- At an odd point of the grid of level `l + 1` one of the two neighbours (points of the grid of
level `l`) realizes the smaller increment; at an even point the point itself is on the coarser
grid. The chosen point `c'` is even, within distance `1` of `c`, and
`d(y(c 2^{-l-1}), y(c' 2^{-l-1})) ∧ 1` is the capped minimal increment of
`(c − 1, c, c + 1)` (or `0`). -/
private theorem exists_even_near (y : ℝ → E) (l : ℕ) (c : ℤ) :
    ∃ c' : ℤ, c' % 2 = 0 ∧ (c % 2 = 0 → c' = c) ∧ (c' = c - 1 ∨ c' = c ∨ c' = c + 1) ∧
      (c % 2 ≠ 0 → min (dist (dyadicEval y l c) (dyadicEval y l c')) 1 =
        minIncrement (dyadicEval y l (c - 1)) (dyadicEval y l c) (dyadicEval y l (c + 1))) := by
  by_cases hc : c % 2 = 0
  · exact ⟨c, hc, fun _ => rfl, Or.inr (Or.inl rfl), fun h => absurd hc h⟩
  · by_cases hd : dist (dyadicEval y l c) (dyadicEval y l (c - 1)) ≤
        dist (dyadicEval y l c) (dyadicEval y l (c + 1))
    · refine ⟨c - 1, by omega, fun h => absurd h hc, Or.inl rfl, fun _ => ?_⟩
      unfold minIncrement
      rw [dist_comm (dyadicEval y l (c + 1)), min_eq_right hd]
    · refine ⟨c + 1, by omega, fun h => absurd h hc, Or.inr (Or.inr rfl), fun _ => ?_⟩
      unfold minIncrement
      rw [dist_comm (dyadicEval y l (c + 1)), min_eq_left (not_le.1 hd).le]

/-- **The chaining inequality (1.14.23)** (p. 99): fix `k ≤ m`, `j₀ ∈ ℤ` and numbers `β_l ≥ 0`
bounding the capped minimal increments `minIncrement(y((b − 1)2^{-l}), y(b 2^{-l}),
y((b + 1)2^{-l}))` of consecutive triples of the grid of level `l ≥ k` with
`(j₀ − 1)2^{-k} < b 2^{-l} < (j₀ + 1)2^{-k}`. Then every ordered triple `c₁ ≤ c₂ ≤ c₃` of points of
the grid of level `m` in `[(j₀ − 1)2^{-k}, (j₀ + 1)2^{-k}]` has capped minimal increment at most
`3 ∑_{l=k}^m β_l`. (The book states it for strictly ordered triples and with `Δ_l^{1/p}` in
place of `β_l`, where `Δ_l` is the sum over the grid of the `p`-th powers of the capped minimal
increments; ordered triples make the induction close without the book's remark on degenerate
triples.) -/
theorem minIncrement_grid_le (y : ℝ → E) (β : ℕ → ℝ) (k : ℕ) (j₀ : ℤ) (hβ0 : ∀ l, 0 ≤ β l)
    (hβ : ∀ l, k ≤ l → ∀ b : ℤ, (j₀ - 1) * 2 ^ (l - k) < b → b < (j₀ + 1) * 2 ^ (l - k) →
      minIncrement (dyadicEval y l (b - 1)) (dyadicEval y l b) (dyadicEval y l (b + 1)) ≤ β l)
    (m : ℕ) (hkm : k ≤ m) :
    ∀ c₁ c₂ c₃ : ℤ, c₁ ≤ c₂ → c₂ ≤ c₃ → (j₀ - 1) * 2 ^ (m - k) ≤ c₁ →
      c₃ ≤ (j₀ + 1) * 2 ^ (m - k) →
      minIncrement (dyadicEval y m c₁) (dyadicEval y m c₂) (dyadicEval y m c₃) ≤
        3 * ∑ l ∈ Finset.Icc k m, β l := by
  induction m, hkm using Nat.le_induction with
  | base =>
    intro c₁ c₂ c₃ h12 h23 h1 h3
    simp only [Nat.sub_self, pow_zero, mul_one] at h1 h3
    have hsum : β k ≤ ∑ l ∈ Finset.Icc k k, β l := by simp
    rcases eq_or_lt_of_le h12 with h | h
    · rw [h, minIncrement_self_left]; linarith [hβ0 k]
    rcases eq_or_lt_of_le h23 with h' | h'
    · rw [h', minIncrement_self_right]; linarith [hβ0 k]
    have e1 : c₁ = j₀ - 1 := by omega
    have e2 : c₂ = j₀ := by omega
    have e3 : c₃ = j₀ + 1 := by omega
    have := hβ k le_rfl j₀ (by simp) (by simp)
    rw [e1, e2, e3]
    linarith [hβ0 k]
  | succ m hkm ih =>
    intro c₁ c₂ c₃ h12 h23 h1 h3
    set Lm : ℤ := (j₀ - 1) * 2 ^ (m - k) with hLm
    set Um : ℤ := (j₀ + 1) * 2 ^ (m - k) with hUm
    have hpow : (2 : ℤ) ^ (m + 1 - k) = 2 * 2 ^ (m - k) := by
      rw [Nat.sub_add_comm hkm, pow_succ, mul_comm]
    have hL : (j₀ - 1) * 2 ^ (m + 1 - k) = 2 * Lm := by rw [hpow, hLm]; ring
    have hU : (j₀ + 1) * 2 ^ (m + 1 - k) = 2 * Um := by rw [hpow, hUm]; ring
    rw [hL] at h1
    rw [hU] at h3
    choose r hr0 hreven hrnear hrmin using exists_even_near y (m + 1)
    -- the capped displacement is bounded by `β (m + 1)` inside the window
    have hdisp : ∀ c, 2 * Lm ≤ c → c ≤ 2 * Um →
        min (dist (dyadicEval y (m + 1) c) (dyadicEval y (m + 1) (r c))) 1 ≤ β (m + 1) := by
      intro c hc1 hc2
      by_cases hc : c % 2 = 0
      · rw [hreven c hc, dist_self, min_eq_left zero_le_one]; exact hβ0 _
      · rw [hrmin c hc]
        refine hβ (m + 1) (Nat.le_succ_of_le hkm) c ?_ ?_
        · rw [hL]; omega
        · rw [hU]; omega
    have hcoarse : ∀ c, dyadicEval y m (r c / 2) = dyadicEval y (m + 1) (r c) := by
      intro c
      rw [← dyadicEval_two_mul]
      congr 1
      have := hr0 c
      omega
    have hmono : ∀ a b : ℤ, a ≤ b → r a / 2 ≤ r b / 2 := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 := hrnear a; have h2 := hrnear b; have h3 := hr0 a; have h4 := hr0 b
        omega
    have hwin : ∀ c, 2 * Lm ≤ c → c ≤ 2 * Um → Lm ≤ r c / 2 ∧ r c / 2 ≤ Um := by
      intro c hc1 hc2
      have h1 := hrnear c; have h2 := hr0 c
      by_cases hc : c % 2 = 0
      · have := hreven c hc; omega
      · omega
    have hIH := ih (r c₁ / 2) (r c₂ / 2) (r c₃ / 2) (hmono _ _ h12) (hmono _ _ h23)
      (hwin c₁ h1 (h12.trans (h23.trans h3))).1
      (hwin c₃ ((h1.trans h12).trans h23) h3).2
    rw [hcoarse, hcoarse, hcoarse] at hIH
    have hpert := minIncrement_le_add (dyadicEval y (m + 1) c₁) (dyadicEval y (m + 1) c₂)
      (dyadicEval y (m + 1) c₃) (dyadicEval y (m + 1) (r c₁)) (dyadicEval y (m + 1) (r c₂))
      (dyadicEval y (m + 1) (r c₃))
    have d1 := hdisp c₁ h1 (h12.trans (h23.trans h3))
    have d2 := hdisp c₂ (h1.trans h12) (h23.trans h3)
    have d3 := hdisp c₃ ((h1.trans h12).trans h23) h3
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hkm)]
    linarith

/-- The partial sums of a nonnegative summable sequence from `k` on are bounded by its tail. -/
private theorem sum_Icc_le_tsum_add {β : ℕ → ℝ} (hβ0 : ∀ l, 0 ≤ β l) (hβs : Summable β) (k m : ℕ) :
    ∑ l ∈ Finset.Icc k m, β l ≤ ∑' i, β (k + i) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  exact Summable.sum_le_tsum _ (fun i _ => hβ0 _) ((summable_nat_add_iff k).2 hβs |>.congr
    fun i => by rw [add_comm])

/-- **The chaining bound for all triples** (p. 100): let `y : ℝ → E` be right-continuous and let
`β_l ≥ 0` be summable numbers bounding, for every `l ≥ k`, the capped minimal increments of the
consecutive triples `((b − 1)2^{-l}, b 2^{-l}, (b + 1)2^{-l})` of the grid of level `l` inside
`[lo, hi]`. Then every triple `s ≤ t ≤ u` with `u − s < 2^{-k}`, `lo + 2^{-k} ≤ s` and
`s + 2 · 2^{-k} ≤ hi` has `minIncrement(y(s), y(t), y(u)) ≤ 3 ∑_{l ≥ k} β_l`. The triple is
approximated from the right by the triples of upper grid points of level `m → ∞`, which lie in
the fixed window `[(j₀ − 1)2^{-k}, (j₀ + 1)2^{-k}]`, `j₀ = ⌊s 2^k⌋ + 1`. -/
theorem minIncrement_le_tsum (y : ℝ → E) (hy : ∀ x, ContinuousWithinAt y (Ici x) x)
    {β : ℕ → ℝ} (hβ0 : ∀ l, 0 ≤ β l) (hβs : Summable β) (k : ℕ) {lo hi : ℝ}
    (hβ : ∀ l, k ≤ l → ∀ b : ℤ, lo ≤ ((b - 1 : ℤ) : ℝ) / 2 ^ l → ((b + 1 : ℤ) : ℝ) / 2 ^ l ≤ hi →
      minIncrement (dyadicEval y l (b - 1)) (dyadicEval y l b) (dyadicEval y l (b + 1)) ≤ β l)
    {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) (hus : u - s < (2 ^ k)⁻¹)
    (hlo : lo + (2 ^ k)⁻¹ ≤ s) (hhi : s + 2 * (2 ^ k)⁻¹ ≤ hi) :
    minIncrement (y s) (y t) (y u) ≤ 3 * ∑' i, β (k + i) := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  set j₀ : ℤ := ⌊s * 2 ^ k⌋ + 1 with hj₀
  have hj1 : ((j₀ - 1 : ℤ) : ℝ) ≤ s * 2 ^ k := by
    rw [hj₀]; push_cast; simp only [add_sub_cancel_right]; exact Int.floor_le _
  have hj2 : s * 2 ^ k < (j₀ : ℝ) := by rw [hj₀]; push_cast; exact Int.lt_floor_add_one _
  -- the window of `j₀` lies in `[lo, hi]`
  have hwinlo : lo ≤ ((j₀ - 1 : ℤ) : ℝ) / 2 ^ k := by
    rw [le_div_iff₀ h2k]
    have : ((j₀ - 1 : ℤ) : ℝ) = (j₀ : ℝ) - 1 := by push_cast; ring
    rw [this]
    have h := mul_le_mul_of_nonneg_right hlo h2k.le
    rw [add_mul, inv_mul_cancel₀ h2k.ne'] at h
    linarith
  have hwinhi : ((j₀ + 1 : ℤ) : ℝ) / 2 ^ k ≤ hi := by
    rw [div_le_iff₀ h2k]
    have : ((j₀ + 1 : ℤ) : ℝ) = ((j₀ - 1 : ℤ) : ℝ) + 2 := by push_cast; ring
    rw [this]
    have h := mul_le_mul_of_nonneg_right hhi h2k.le
    rw [add_mul, mul_assoc, inv_mul_cancel₀ h2k.ne'] at h
    linarith
  -- the grid hypothesis in the form of `minIncrement_grid_le`
  have hβ' : ∀ l, k ≤ l → ∀ b : ℤ, (j₀ - 1) * 2 ^ (l - k) < b → b < (j₀ + 1) * 2 ^ (l - k) →
      minIncrement (dyadicEval y l (b - 1)) (dyadicEval y l b) (dyadicEval y l (b + 1)) ≤ β l := by
    intro l hkl b hb1 hb2
    have hpl : (2 : ℝ) ^ l = 2 ^ (l - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkl]
    have hpos : (0 : ℝ) < 2 ^ (l - k) := by positivity
    refine hβ l hkl b ?_ ?_
    · refine hwinlo.trans ?_
      rw [hpl, div_le_div_iff₀ h2k (by positivity)]
      have : (((j₀ - 1) * 2 ^ (l - k) : ℤ) : ℝ) ≤ ((b - 1 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (j₀ - 1) * 2 ^ (l - k) ≤ b - 1)
      push_cast at this ⊢
      nlinarith
    · refine le_trans ?_ hwinhi
      rw [hpl, div_le_div_iff₀ (by positivity) h2k]
      have : ((b + 1 : ℤ) : ℝ) ≤ (((j₀ + 1) * 2 ^ (l - k) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : b + 1 ≤ (j₀ + 1) * 2 ^ (l - k))
      push_cast at this ⊢
      nlinarith
  -- upper grid points
  set g : ℕ → ℝ → ℤ := fun m x => ⌈x * 2 ^ m⌉ with hg
  have hgrid : ∀ m, k ≤ m → minIncrement (dyadicEval y m (g m s)) (dyadicEval y m (g m t))
      (dyadicEval y m (g m u)) ≤ 3 * ∑' i, β (k + i) := by
    intro m hkm
    have hpm : (2 : ℝ) ^ m = 2 ^ (m - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    have hpos : (0 : ℝ) < 2 ^ (m - k) := by positivity
    refine (minIncrement_grid_le y β k j₀ hβ0 hβ' m hkm (g m s) (g m t) (g m u)
      (Int.ceil_mono (by gcongr)) (Int.ceil_mono (by gcongr)) ?_ ?_).trans
      (by linarith [sum_Icc_le_tsum_add hβ0 hβs k m])
    · refine Int.cast_le.1 (le_trans ?_ (Int.le_ceil _))
      have e : (((j₀ - 1) * 2 ^ (m - k) : ℤ) : ℝ) = ((j₀ : ℝ) - 1) * 2 ^ (m - k) := by
        push_cast; ring
      rw [e, hpm]
      have h1' : (j₀ : ℝ) - 1 ≤ s * 2 ^ k := by
        have : ((j₀ - 1 : ℤ) : ℝ) = (j₀ : ℝ) - 1 := by push_cast; ring
        rw [← this]; exact hj1
      have := mul_le_mul_of_nonneg_right h1' hpos.le
      linarith [show s * 2 ^ k * 2 ^ (m - k) = s * (2 ^ (m - k) * 2 ^ k) by ring]
    · refine Int.ceil_le.2 ?_
      push_cast
      rw [hpm, ← mul_assoc]
      have hu : u * 2 ^ k ≤ (j₀ : ℝ) + 1 := by
        have h := mul_lt_mul_of_pos_right hus h2k
        rw [sub_mul, inv_mul_cancel₀ h2k.ne'] at h
        linarith
      nlinarith
  -- right limits
  have hlim : ∀ x : ℝ, Tendsto (fun m => dyadicEval y m (g m x)) atTop (𝓝 (y x)) := by
    intro x
    have hup : Tendsto (fun m : ℕ => ((g m x : ℤ) : ℝ) / 2 ^ m) atTop (𝓝[≥] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have h0 : Tendsto (fun m : ℕ => x + 1 / (2 : ℝ) ^ m) atTop (𝓝 (x + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
        rw [add_zero] at h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun m => ?_)
          fun m => ?_
        · rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
        · rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
          exact (Int.ceil_lt_add_one _).le
      · rw [mem_Ici, le_div_iff₀ (by positivity)]; exact Int.le_ceil _
    exact (hy x).tendsto.comp hup
  have hlim3 := (continuous_minIncrement (E := E)).tendsto (y s, y t, y u) |>.comp
    ((hlim s).prodMk_nhds ((hlim t).prodMk_nhds (hlim u)))
  exact le_of_tendsto hlim3 (eventually_atTop.2 ⟨k, hgrid⟩)

end Chaining

/-! ### The inverse time change -/

section TimeChange

variable {F : ℝ → ℝ} {T : ℝ}

/-- **The inverse of a continuous strictly increasing `F` on `[0, T]`**, extended by constants:
`φ(v) = F⁻¹(v)` for `v ∈ [F(0), F(T)]`, `φ = 0` below and `φ = T` above. -/
noncomputable def timeChangeInverse (hT : 0 ≤ T) (hFc : ContinuousOn F (Icc 0 T))
    (hFm : StrictMonoOn F (Icc 0 T)) (v : ℝ) : ℝ :=
  let e : Icc (0 : ℝ) T → Icc (F 0) (F T) := fun t =>
    ⟨F t, hFm.monotoneOn ⟨le_rfl, hT⟩ t.2 t.2.1, hFm.monotoneOn t.2 ⟨hT, le_rfl⟩ t.2.2⟩
  have hmono : StrictMono e := fun a b hab => hFm a.2 b.2 hab
  have hsurj : Surjective e := fun w => by
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hT hFc w.2
    exact ⟨⟨t, ht⟩, Subtype.ext hFt⟩
  ((StrictMono.orderIsoOfSurjective e hmono hsurj).symm
    (projIcc (F 0) (F T) (hFm.monotoneOn ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT) v) : ℝ)

theorem timeChangeInverse_spec (hT : 0 ≤ T) (hFc : ContinuousOn F (Icc 0 T))
    (hFm : StrictMonoOn F (Icc 0 T)) :
    (∀ v, timeChangeInverse hT hFc hFm v ∈ Icc 0 T) ∧
    Continuous (timeChangeInverse hT hFc hFm) ∧ Monotone (timeChangeInverse hT hFc hFm) ∧
    (∀ v, F (timeChangeInverse hT hFc hFm v) =
      projIcc (F 0) (F T) (hFm.monotoneOn ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT) v) ∧
    ∀ t ∈ Icc 0 T, timeChangeInverse hT hFc hFm (F t) = t := by
  set hle := hFm.monotoneOn ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  set e : Icc (0 : ℝ) T → Icc (F 0) (F T) := fun t =>
    ⟨F t, hFm.monotoneOn ⟨le_rfl, hT⟩ t.2 t.2.1, hFm.monotoneOn t.2 ⟨hT, le_rfl⟩ t.2.2⟩
  have hmono : StrictMono e := fun a b hab => hFm a.2 b.2 hab
  have hsurj : Surjective e := fun w => by
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hT hFc w.2
    exact ⟨⟨t, ht⟩, Subtype.ext hFt⟩
  set o := StrictMono.orderIsoOfSurjective e hmono hsurj
  have hdef : ∀ v, timeChangeInverse hT hFc hFm v = (o.symm (projIcc (F 0) (F T) hle v) : ℝ) :=
    fun v => rfl
  refine ⟨fun v => by rw [hdef]; exact (o.symm _).2, ?_, ?_, fun v => ?_, fun t ht => ?_⟩
  · have : Continuous fun v => (o.symm (projIcc (F 0) (F T) hle v) : ℝ) :=
      continuous_subtypeVal.comp (o.symm.continuous.comp continuous_projIcc)
    exact this
  · intro v w hvw
    rw [hdef, hdef]
    exact o.symm.monotone (monotone_projIcc hle hvw)
  · rw [hdef]
    have := StrictMono.orderIsoOfSurjective_self_symm_apply e hmono hsurj
      (projIcc (F 0) (F T) hle v)
    exact congrArg Subtype.val this
  · rw [hdef]
    have hp : projIcc (F 0) (F T) hle (F t) = e ⟨t, ht⟩ :=
      projIcc_of_mem hle ⟨hFm.monotoneOn ⟨le_rfl, hT⟩ ht ht.1,
        hFm.monotoneOn ht ⟨hT, le_rfl⟩ ht.2⟩
    rw [hp, StrictMono.orderIsoOfSurjective_symm_apply_self]

end TimeChange

/-! ### The probability bound -/

section Probability

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- **The chaining probability bound for one process** (proof of Theorem 1.14.22, p. 100): let
`X` have measurable coordinates and satisfy, for `0 ≤ s < t < u ≤ T`,
`E minIncrement(X(s), X(t), X(u))^p ≤ (F(u) − F(s))^{1 + r}` with `F` continuous and strictly
increasing on `[0, T]`. With `ρ = 2^{-r/2}` and the thresholds `η_l = (2^{-r/(2p)})^l`, the
probability that some `0 ≤ s ≤ t ≤ u ≤ T` with `F(u) − F(s) < 2^{-k}` has
`minIncrement(X(s), X(t), X(u)) > 3 ∑_{l ≥ k} η_l` is at most
`(F(T) − F(0) + 3) 2^{1 + r} ρ^k / (1 − ρ)`. The process is run at the times `F⁻¹(v)`
(`timeChangeInverse`), the chaining bound `minIncrement_le_tsum` is applied on the event that every
consecutive triple of every grid of level `l ≥ k` has `minIncrement ≤ η_l`, and the complement is
bounded by Markov's inequality and the union bound. -/
theorem measure_lt_minIncrement_le_geometric {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → SkorokhodHalfLine E} (hX : ∀ t, Measurable fun ω => X ω t)
    {T : ℝ} (hT : 0 < T) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) {F : ℝ → ℝ}
    (hFc : ContinuousOn F (Icc 0 T)) (hFm : StrictMonoOn F (Icc 0 T))
    (hmom : ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ T →
      ∫⁻ ω, ENNReal.ofReal (minIncrement (X ω (Real.toNNReal s)) (X ω (Real.toNNReal t))
        (X ω (Real.toNNReal u)) ^ p) ∂μ ≤ ENNReal.ofReal ((F u - F s) ^ (1 + r)))
    (k : ℕ) :
    μ {ω | ∃ s t u : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ u ∧ u ≤ T ∧ F u - F s < (2 ^ k)⁻¹ ∧
        3 * ∑' i, ((2 : ℝ) ^ (-(r / (2 * p)))) ^ (k + i) <
          minIncrement (X ω (Real.toNNReal s)) (X ω (Real.toNNReal t))
            (X ω (Real.toNNReal u))} ≤
      ENNReal.ofReal ((F T - F 0 + 3) * 2 ^ (1 + r) * ((2 : ℝ) ^ (-(r / 2))) ^ k *
        (1 - (2 : ℝ) ^ (-(r / 2)))⁻¹) := by
  classical
  set ρ : ℝ := (2 : ℝ) ^ (-(r / 2)) with hρdef
  set ρ₂ : ℝ := (2 : ℝ) ^ (-(r / (2 * p))) with hρ₂def
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hρ₂0 : 0 < ρ₂ := Real.rpow_pos_of_pos two_pos _
  have hρ₂1 : ρ₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (by positivity))
  set η : ℕ → ℝ := fun l => ρ₂ ^ l with hηdef
  have hη0 : ∀ l, 0 ≤ η l := fun l => pow_nonneg hρ₂0.le l
  have hηs : Summable η := summable_geometric_of_lt_one hρ₂0.le hρ₂1
  obtain ⟨hφmem, hφc, hφmono, hFφ, hφF⟩ := timeChangeInverse_spec hT.le hFc hFm
  set φ := timeChangeInverse hT.le hFc hFm with hφdef
  have hFle : F 0 ≤ F T := hFm.monotoneOn ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  set lo : ℝ := F 0 - 1 with hlo
  set hi : ℝ := F T + 2 with hhi
  set y : Ω → ℝ → E := fun ω v => X ω (Real.toNNReal (φ v)) with hydef
  set a : ℕ → ℤ → Ω → ℝ := fun l b ω => minIncrement (dyadicEval (y ω) l (b - 1))
    (dyadicEval (y ω) l b) (dyadicEval (y ω) l (b + 1)) with hadef
  set W : ℕ → Finset ℤ := fun l => Finset.Icc (⌈lo * 2 ^ l⌉ + 1) (⌊hi * 2 ^ l⌋ - 1) with hWdef
  have hW : ∀ l (b : ℤ), lo ≤ ((b - 1 : ℤ) : ℝ) / 2 ^ l → ((b + 1 : ℤ) : ℝ) / 2 ^ l ≤ hi →
      b ∈ W l := by
    intro l b h1 h2
    have hpos : (0 : ℝ) < 2 ^ l := by positivity
    rw [le_div_iff₀ hpos] at h1
    rw [div_le_iff₀ hpos] at h2
    have c1 : ⌈lo * 2 ^ l⌉ ≤ b - 1 := Int.ceil_le.2 h1
    have c2 : b + 1 ≤ ⌊hi * 2 ^ l⌋ := Int.le_floor.2 h2
    rw [hWdef, Finset.mem_Icc]
    omega
  -- right continuity of the time-changed paths
  have hy : ∀ ω x, ContinuousWithinAt (y ω) (Ici x) x := by
    intro ω x
    have hX' := continuousWithinAt_Ioi_iff_Ici.1
      ((X ω).isCadlag.isRightContinuous (Real.toNNReal (φ x)))
    have hf : Continuous fun v => Real.toNNReal (φ v) := continuous_real_toNNReal.comp hφc
    exact ContinuousWithinAt.comp (g := ⇑(X ω)) (f := fun v => Real.toNNReal (φ v)) hX'
      hf.continuousWithinAt fun v hv => Real.toNNReal_le_toNNReal (hφmono (mem_Ici.1 hv))
  -- inclusion in the union of the bad events
  have hsub : {ω | ∃ s t u : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ u ∧ u ≤ T ∧ F u - F s < (2 ^ k)⁻¹ ∧
      3 * ∑' i, ρ₂ ^ (k + i) < minIncrement (X ω (Real.toNNReal s)) (X ω (Real.toNNReal t))
        (X ω (Real.toNNReal u))} ⊆ ⋃ i, ⋃ b ∈ W (k + i), {ω | η (k + i) < a (k + i) b ω} := by
    intro ω hω
    obtain ⟨s, t, u, hs0, hst, htu, huT, hF, hlt⟩ := hω
    by_contra hn
    simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_lt] at hn
    have hsI : s ∈ Icc 0 T := ⟨hs0, hst.trans (htu.trans huT)⟩
    have htI : t ∈ Icc 0 T := ⟨hs0.trans hst, htu.trans huT⟩
    have huI : u ∈ Icc 0 T := ⟨(hs0.trans hst).trans htu, huT⟩
    have hk1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have h0s : F 0 ≤ F s := hFm.monotoneOn ⟨le_rfl, hT.le⟩ hsI hs0
    have hsT : F s ≤ F T := hFm.monotoneOn hsI ⟨hT.le, le_rfl⟩ hsI.2
    have hbound := minIncrement_le_tsum (y ω) (hy ω) hη0 hηs k (lo := lo) (hi := hi)
      (fun l hkl b h1 h2 => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkl
        exact hn i b (hW _ b h1 h2))
      (hFm.monotoneOn hsI htI hst) (hFm.monotoneOn htI huI htu) hF
      (by rw [hlo]; linarith) (by rw [hhi]; linarith)
    have e : ∀ x ∈ Icc 0 T, y ω (F x) = X ω (Real.toNNReal x) := fun x hx => by
      simp only [hydef, hφF x hx]
    rw [e s hsI, e t htI, e u huI] at hbound
    exact absurd hlt (not_lt.2 hbound)
  -- the moment bound on the grids
  have hmb : ∀ l (b : ℤ), ∫⁻ ω, ENNReal.ofReal (a l b ω ^ p) ∂μ ≤
      ENNReal.ofReal ((2 / 2 ^ l : ℝ) ^ (1 + r)) := by
    intro l b
    set s' := φ (((b - 1 : ℤ) : ℝ) / 2 ^ l)
    set t' := φ (((b : ℤ) : ℝ) / 2 ^ l)
    set u' := φ (((b + 1 : ℤ) : ℝ) / 2 ^ l)
    have hpos : (0 : ℝ) < 2 ^ l := by positivity
    have hst' : s' ≤ t' := hφmono (div_le_div_of_nonneg_right (by push_cast; linarith) hpos.le)
    have htu' : t' ≤ u' := hφmono (div_le_div_of_nonneg_right (by push_cast; linarith) hpos.le)
    have ha : ∀ ω, a l b ω = minIncrement (X ω (Real.toNNReal s')) (X ω (Real.toNNReal t'))
        (X ω (Real.toNNReal u')) := fun ω => rfl
    rcases eq_or_lt_of_le hst' with h | h
    · have : ∀ ω, ENNReal.ofReal (a l b ω ^ p) = 0 := fun ω => by
        rw [ha, h, minIncrement_self_left, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
      simp only [this, lintegral_zero, zero_le]
    rcases eq_or_lt_of_le htu' with h' | h'
    · have : ∀ ω, ENNReal.ofReal (a l b ω ^ p) = 0 := fun ω => by
        rw [ha, h', minIncrement_self_right, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
      simp only [this, lintegral_zero, zero_le]
    refine (hmom s' t' u' (hφmem _).1 h h' (hφmem _).2).trans (ENNReal.ofReal_le_ofReal ?_)
    have hFs : F s' ≤ F u' := hFm.monotoneOn (hφmem _) (hφmem _) (h.le.trans h'.le)
    refine Real.rpow_le_rpow (sub_nonneg.2 hFs) ?_ (by linarith)
    rw [hFφ, hFφ]
    refine (le_abs_self _).trans ((abs_projIcc_sub_projIcc _).trans_eq ?_)
    rw [abs_of_nonneg (by rw [← sub_div]; push_cast; exact div_nonneg (by linarith) hpos.le),
      ← sub_div]
    push_cast; ring
  -- the bound for one level
  set D : ℝ := (F T - F 0 + 3) * 2 ^ (1 + r) with hDdef
  have hlev : ∀ l, μ (⋃ b ∈ W l, {ω | η l < a l b ω}) ≤ ENNReal.ofReal (D * ρ ^ l) := by
    intro l
    have hpos : (0 : ℝ) < 2 ^ l := by positivity
    have hηp : 0 < η l ^ p := Real.rpow_pos_of_pos (pow_pos hρ₂0 l) p
    have hηpe : η l ^ p = ρ ^ l := by
      simp only [hηdef]
      rw [(Real.rpow_pow_comm hρ₂0.le _ _).symm, hρ₂def, ← Real.rpow_mul (by norm_num), hρdef]
      congr 2
      field_simp
    have hone : ∀ b ∈ W l, μ {ω | η l < a l b ω} ≤
        ENNReal.ofReal ((2 / 2 ^ l : ℝ) ^ (1 + r)) / ENNReal.ofReal (η l ^ p) := by
      intro b _
      have hmeas : Measurable fun ω => a l b ω := by
        have hm : ∀ c : ℤ, Measurable fun ω => dyadicEval (y ω) l c := fun c => hX _
        exact continuous_minIncrement.measurable.comp
          ((hm (b - 1)).prodMk ((hm b).prodMk (hm (b + 1))))
      refine (measure_mono fun ω hω => ?_).trans ((meas_ge_le_lintegral_div
        (ENNReal.measurable_ofReal.comp (hmeas.pow_const p)).aemeasurable
        (ENNReal.ofReal_pos.2 hηp).ne' ENNReal.ofReal_ne_top).trans ?_)
      · simp only [mem_ofPred_eq] at hω ⊢
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hη0 l) hω.le hp.le)
      · exact ENNReal.div_le_div_right (hmb l b) _
    have hcard : ((W l).card : ℝ) ≤ (F T - F 0 + 3) * 2 ^ l := by
      have hz : ((W l).card : ℤ) ≤ max (⌊hi * 2 ^ l⌋ - 1 - ⌈lo * 2 ^ l⌉) 0 := by
        rw [hWdef, Int.card_Icc]; omega
      have hz' : ((W l).card : ℝ) ≤ max (((⌊hi * 2 ^ l⌋ - 1 - ⌈lo * 2 ^ l⌉ : ℤ)) : ℝ) 0 := by
        exact_mod_cast hz
      refine hz'.trans (max_le ?_ (by nlinarith))
      push_cast
      have key : ((⌊hi * 2 ^ l⌋ : ℤ) : ℝ) - 1 - ((⌈lo * 2 ^ l⌉ : ℤ) : ℝ) ≤
          hi * 2 ^ l - 1 - lo * 2 ^ l := by
        linarith [Int.floor_le (hi * 2 ^ l), Int.le_ceil (lo * 2 ^ l)]
      refine key.trans ?_
      rw [hhi, hlo]
      nlinarith
    calc μ (⋃ b ∈ W l, {ω | η l < a l b ω})
        ≤ ∑ b ∈ W l, μ {ω | η l < a l b ω} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ W l, ENNReal.ofReal ((2 / 2 ^ l : ℝ) ^ (1 + r)) /
            ENNReal.ofReal (η l ^ p) := Finset.sum_le_sum hone
      _ = ENNReal.ofReal ((W l).card * ((2 / 2 ^ l : ℝ) ^ (1 + r) / η l ^ p)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos hηp]
      _ ≤ ENNReal.ofReal (D * ρ ^ l) := by
          refine ENNReal.ofReal_le_ofReal ?_
          set Q : ℝ := (2 : ℝ) ^ r with hQ
          have hQpos : 0 < Q := Real.rpow_pos_of_pos two_pos r
          have hQρ : Q * ρ * ρ = 1 := by
            rw [hQ, hρdef, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
              show r + (-(r / 2) + -(r / 2)) = 0 by ring, Real.rpow_zero]
          have hM : (2 / 2 ^ l : ℝ) ^ (1 + r) = 2 ^ (1 + r) / (2 ^ l * Q ^ l) := by
            rw [Real.div_rpow (by norm_num) hpos.le, Real.rpow_add hpos, Real.rpow_one,
              (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) r l).symm]
          rw [hM, hηpe]
          have hQl : Q ^ l * ρ ^ l * ρ ^ l = 1 := by rw [← mul_pow, ← mul_pow, hQρ, one_pow]
          have hρl : 0 < ρ ^ l := pow_pos hρ0 l
          have hQl' : 0 < Q ^ l := pow_pos hQpos l
          have h2r : (0 : ℝ) < 2 ^ (1 + r) := by positivity
          calc ((W l).card : ℝ) * (2 ^ (1 + r) / (2 ^ l * Q ^ l) / ρ ^ l)
              ≤ (F T - F 0 + 3) * 2 ^ l * (2 ^ (1 + r) / (2 ^ l * Q ^ l) / ρ ^ l) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = D * ρ ^ l := by
                rw [div_div, ← mul_div_assoc, div_eq_iff (by positivity), hDdef]
                linear_combination (-((F T - F 0 + 3) * 2 ^ (1 + r) * 2 ^ l)) * hQl
  have hD : 0 ≤ D := by
    rw [hDdef]; exact mul_nonneg (by linarith) (by positivity)
  calc μ _ ≤ μ (⋃ i, ⋃ b ∈ W (k + i), {ω | η (k + i) < a (k + i) b ω}) := measure_mono hsub
    _ ≤ ∑' i, μ (⋃ b ∈ W (k + i), {ω | η (k + i) < a (k + i) b ω}) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (D * ρ ^ (k + i)) := tsum_le_tsum fun i => hlev (k + i)
    _ = ENNReal.ofReal (D * ρ ^ k * (1 - ρ)⁻¹) := by
        have hfun : (fun i => D * ρ ^ (k + i)) = fun i => D * ρ ^ k * ρ ^ i :=
          funext fun i => by rw [pow_add]; ring
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
          (by rw [hfun]; exact (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _), hfun,
          tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]

end Probability

/-! ### Theorem 1.14.22 -/

section Theorem

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → SkorokhodHalfLine E}

/-- **Theorem 1.14.22, first assertion** (p. 98), uniformly in `n`: let `Xₙ` be maps into
`D[0, ∞)` with measurable coordinates and values in a second countable metric space (the book:
real random elements) such that for every `T > 0` there are `p, r > 0` and a function `F`,
continuous and strictly increasing on `[0, T]`, with
`E minIncrement(Xₙ(s), Xₙ(t), Xₙ(u))^p ≤ (F(u) − F(s))^{1 + r}` for `0 ≤ s < t < u ≤ T` and every
`n`, where `minIncrement(a, b, c) = d(c, b) ∧ d(b, a) ∧ 1`. Then for all `T` and `ε, η > 0` there is
`δ > 0` such that, for every `n`,
`P*(∃ 0 ≤ s < t < u, t ≤ T, u − s < δ, d(Xₙ(u), Xₙ(t)) ∧ d(Xₙ(t), Xₙ(s)) > ε) ≤ η`; in particular
`sup_{t ≤ T} sup_{s < t < u, u − s < δ} d(Xₙ(u), Xₙ(t)) ∧ d(Xₙ(t), Xₙ(s)) → 0` in probability as
`n → ∞` followed by `δ → 0`, the book's statement. The measures are arbitrary (the book:
probability measures). -/
theorem exists_forall_measure_lt_minIncrement_le (hX : ∀ i t, Measurable fun ω => X i ω t)
    (hmom : ∀ T : ℝ, 0 < T → ∃ p : ℝ, 0 < p ∧ ∃ r : ℝ, 0 < r ∧ ∃ F : ℝ → ℝ,
      ContinuousOn F (Icc 0 T) ∧
      StrictMonoOn F (Icc 0 T) ∧ ∀ i, ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ T →
        ∫⁻ ω, ENNReal.ofReal (minIncrement (X i ω (Real.toNNReal s)) (X i ω (Real.toNNReal t))
          (X i ω (Real.toNNReal u)) ^ p) ∂μ i ≤ ENNReal.ofReal ((F u - F s) ^ (1 + r)))
    (T : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ i, μ i {ω | ∃ s t u : ℝ, 0 ≤ s ∧ s < t ∧ t < u ∧ t ≤ T ∧ u - s < δ ∧
      ε < min (dist (X i ω (Real.toNNReal u)) (X i ω (Real.toNNReal t)))
        (dist (X i ω (Real.toNNReal t)) (X i ω (Real.toNNReal s)))} ≤ ENNReal.ofReal η := by
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨1, one_pos, fun i => le_of_eq_of_le (measure_mono_null (fun ω hω => ?_)
      measure_empty) zero_le⟩
    obtain ⟨s, t, u, hs, hst, -, htT, -⟩ := hω
    linarith
  set T' : ℝ := T + 1 with hT'
  have hT'pos : 0 < T' := by linarith
  obtain ⟨p, hp, r, hr, F, hFc, hFm, hmomF⟩ := hmom T' hT'pos
  set ρ : ℝ := (2 : ℝ) ^ (-(r / 2)) with hρdef
  set ρ₂ : ℝ := (2 : ℝ) ^ (-(r / (2 * p))) with hρ₂def
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hρ₂0 : 0 < ρ₂ := Real.rpow_pos_of_pos two_pos _
  have hρ₂1 : ρ₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (by positivity))
  set D : ℝ := (F T' - F 0 + 3) * 2 ^ (1 + r) with hDdef
  set ε' : ℝ := min ε (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε one_half_pos
  -- choice of the level `k`
  have hlim1 : Tendsto (fun k : ℕ => D * ρ ^ k * (1 - ρ)⁻¹) atTop (𝓝 (D * 0 * (1 - ρ)⁻¹)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul D).mul_const _
  have hlim2 : Tendsto (fun k : ℕ => 3 * (ρ₂ ^ k * (1 - ρ₂)⁻¹)) atTop
      (𝓝 (3 * (0 * (1 - ρ₂)⁻¹))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₂0.le hρ₂1).mul_const _).const_mul 3
  simp only [mul_zero, zero_mul] at hlim1 hlim2
  obtain ⟨k, hk1, hk2⟩ := ((hlim1.eventually (gt_mem_nhds hη)).and
    (hlim2.eventually (gt_mem_nhds hε'pos))).exists
  have htail : ∑' j, ρ₂ ^ (k + j) = ρ₂ ^ k * (1 - ρ₂)⁻¹ := by
    rw [show (fun j => ρ₂ ^ (k + j)) = fun j => ρ₂ ^ k * ρ₂ ^ j from
      funext fun j => pow_add _ _ _, tsum_mul_left, tsum_geometric_of_lt_one hρ₂0.le hρ₂1]
  -- uniform continuity of `F`
  obtain ⟨δ₀, hδ₀, hF⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hFc) ((2 : ℝ) ^ k)⁻¹ (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun i => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans ((measure_lt_minIncrement_le_geometric (hX i)
    hT'pos hp hr hFc hFm (hmomF i) k).trans (ENNReal.ofReal_le_ofReal hk1.le))
  obtain ⟨s, t, u, hs0, hst, htu, htT, hus, hlt⟩ := hω
  have huT : u ≤ T' := by
    have := min_le_right δ₀ 1; rw [hT']; linarith
  have hsI : s ∈ Icc 0 T' := ⟨hs0, by linarith⟩
  have huI : u ∈ Icc 0 T' := ⟨by linarith, huT⟩
  have hFsu : F u - F s < ((2 : ℝ) ^ k)⁻¹ := by
    have h := hF u huI s hsI (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      exact hus.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans_lt h
  refine ⟨s, t, u, hs0, hst.le, htu.le, huT, hFsu, ?_⟩
  rw [htail]
  exact hk2.le.trans_lt (lt_minIncrement_of_lt hlt)

end Theorem

/-! ### Tightness -/

section Tightness

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
  [BorelSpace B] [SecondCountableTopology B] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodHalfLine B}

/-- **Theorem 1.14.22, second assertion, corrected** (p. 99): maps `Xₙ` into `D[0, ∞)` with
measurable coordinates and values in a separable real Banach space (the book: real random
elements) are asymptotically tight if they satisfy the moment condition of
`exists_forall_measure_lt_minIncrement_le`, **and** `Xₙ(t)` is asymptotically tight for every
`t` in a dense set, **and** `Xₙ(δₙ) − Xₙ(0) → 0` in outer probability for every `δₙ ↓ 0`. The
last two hypotheses are not in the book's statement, which is false without them
(`not_asymptoticallyTight_const_nat`, `not_asymptoticallyTight_halfLineJump_inv`); they are
hypotheses of Theorem 1.14.18, which the book's proof applies. The two-sided condition of
Theorem 1.14.18 follows from the first assertion, for all random times. The measures need only be
s-finite. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_minIncrement [CompleteSpace B]
    [∀ n, SFinite (μ n)] (hX : ∀ n t, Measurable fun ω => X n ω t) {S : Set ℝ≥0}
    (hS : Dense S) (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hstart : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (Real.toNNReal (δ n))) (X n ω 0)}) atTop
        (𝓝 0))
    (hmom : ∀ T : ℝ, 0 < T → ∃ p : ℝ, 0 < p ∧ ∃ r : ℝ, 0 < r ∧ ∃ F : ℝ → ℝ,
      ContinuousOn F (Icc 0 T) ∧
      StrictMonoOn F (Icc 0 T) ∧ ∀ n, ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ T →
        ∫⁻ ω, ENNReal.ofReal (minIncrement (X n ω (Real.toNNReal s)) (X n ω (Real.toNNReal t))
          (X n ω (Real.toNNReal u)) ^ p) ∂μ n ≤ ENNReal.ofReal ((F u - F s) ^ (1 + r))) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_stoppingIncrements hX hS hmarg hstart
    fun c τ hτ δ hδ0 _ hδ v _ hv r hr => ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hne
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨δ', hδ', hbound⟩ := exists_forall_measure_lt_minIncrement_le hX hmom c hr
    (ENNReal.toReal_pos hε.ne' hne)
  filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hδ'))] with n hn
  refine (measure_mono fun ω hω => ?_).trans ((hbound n).trans (ENNReal.ofReal_toReal hne).le)
  simp only [mem_ofPred_eq] at hω ⊢
  obtain ⟨hv0, hvδ⟩ := hv n ω
  rcases eq_or_lt_of_le hv0 with h0 | hvpos
  · rw [← h0, sub_zero, dist_self, min_eq_right dist_nonneg] at hω
    exact absurd hω (not_lt.2 hr.le)
  have hτ0 := ((hτ n).1 ω).1
  refine ⟨τ n ω - v n ω, τ n ω, τ n ω + δ n, by linarith [min_le_right (δ n) (τ n ω)],
    by linarith, by linarith [hδ0 n], ((hτ n).1 ω).2, ?_, hω⟩
  linarith [min_le_left (δ n) (τ n ω)]

end Tightness

/-! ### The book's second assertion fails: counterexamples -/

section Counterexamples

/-- A path with at most one jump satisfies the moment condition of Theorem 1.14.22 trivially:
for `s < t < u`, one of the increments over `[s, t]` and `[t, u]` vanishes. -/
theorem minIncrement_halfLineJump (b : ℝ≥0) (s t u : ℝ≥0) (hst : s ≤ t) (htu : t ≤ u) :
    minIncrement (halfLineJump b s) (halfLineJump b t) (halfLineJump b u) = 0 := by
  simp only [halfLineJump_apply]
  by_cases hbt : b ≤ t
  · have hu : (if b ≤ u then (1 : ℝ) else 0) = if b ≤ t then 1 else 0 := by
      simp [hbt, hbt.trans htu]
    rw [hu, minIncrement_self_right]
  · have hs : (if b ≤ s then (1 : ℝ) else 0) = if b ≤ t then 1 else 0 := by
      have hbs : ¬ b ≤ s := fun h => hbt (h.trans hst)
      simp [hbt, hbs]
    rw [hs, minIncrement_self_left]

/-- **Counterexample to the second assertion of Theorem 1.14.22 as printed, I**: the constant
paths `Xₙ ≡ n` (on a one-point probability space) satisfy the moment condition (all increments
vanish), but are not asymptotically tight in `D[0, ∞)`: their values at `0` are not. -/
theorem not_asymptoticallyTight_const_nat :
    (∀ T : ℝ, 0 < T → ∃ p : ℝ, 0 < p ∧ ∃ r : ℝ, 0 < r ∧ ∃ F : ℝ → ℝ,
      ContinuousOn F (Icc 0 T) ∧ StrictMonoOn F (Icc 0 T) ∧
      ∀ n : ℕ, ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ T →
        ∫⁻ _ω, ENNReal.ofReal (minIncrement (halfLineConst n (Real.toNNReal s))
          (halfLineConst n (Real.toNNReal t)) (halfLineConst n (Real.toNNReal u)) ^ p)
          ∂(Measure.dirac ()) ≤ ENNReal.ofReal ((F u - F s) ^ (1 + r))) ∧
    ¬ AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) => halfLineConst n) atTop := by
  refine ⟨fun T _ => ⟨1, one_pos, 1, one_pos, id, continuous_id.continuousOn,
    strictMono_id.strictMonoOn _, fun n s t u _ _ _ _ => ?_⟩, fun h => ?_⟩
  · have h0 : minIncrement (halfLineConst n (Real.toNNReal s))
        (halfLineConst n (Real.toNNReal t)) (halfLineConst n (Real.toNNReal u)) = 0 :=
      minIncrement_self_left _ _
    rw [h0, Real.zero_rpow one_ne_zero, ENNReal.ofReal_zero, lintegral_zero]
    exact zero_le
  have h0 := h.apply_skorokhodHalfLine 0
  obtain ⟨K, hK, hKl⟩ := h0 (1 / 2) one_half_pos
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hev : ∀ᶠ n : ℕ in atTop, Measure.dirac () {ω : Unit |
      halfLineConst n 0 ∉ thickening 1 K} = 1 := by
    filter_upwards [eventually_gt_atTop ⌈R + 1⌉₊] with n hn
    have hnR : R + 1 < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have hnot : (halfLineConst n 0 : ℝ) ∉ thickening 1 K := by
      intro hm
      obtain ⟨x, hx, hdx⟩ := mem_thickening_iff.1 hm
      have hxR := hR hx
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxR
      rw [Real.dist_eq] at hdx
      have : (halfLineConst n 0 : ℝ) = n := rfl
      rw [this] at hdx
      have := abs_lt.1 hdx
      have := abs_le.1 hxR
      linarith
    rw [show {ω : Unit | halfLineConst n 0 ∉ thickening 1 K} = univ from
      eq_univ_of_forall fun _ => hnot, measure_univ]
  have hlim := hKl 1 one_pos
  rw [limsup_congr hev, limsup_const] at hlim
  have : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
  exact absurd hlim (not_le.2 this)

/-- The block of `0` in a partition for `w'_{∞, T}` contains a jump at `b ∈ (0, δ]` when
`b < T`: the infinite-time modulus of `1[b, ∞)` is then at least `1`. -/
theorem one_le_halfLineModulus_halfLineJump {b : ℝ≥0} {T δ : ℝ} (hbδ : (b : ℝ) ≤ δ)
    (hbT : (b : ℝ) < T) (hb : 0 < b) : 1 ≤ halfLineModulus (halfLineJump b) T δ := by
  refine le_iInf₂ fun P hP => ?_
  obtain ⟨h0, ⟨q, hq, hTq⟩, -, hsp⟩ := hP
  have hval : edist (halfLineJump b b) (halfLineJump b 0) = 1 := by
    simp [halfLineJump_apply, not_le.2 hb, edist_dist]
  rw [← hval]
  refine edist_le_halfLineBlockOsc h0 zero_le (fun q' hq' h0q' => ?_) ⟨q, hq, ?_⟩
  · have := hsp 0 h0 q' hq' h0q'
    rw [NNReal.coe_zero, zero_add] at this
    exact NNReal.coe_lt_coe.1 (hbδ.trans_lt this)
  · exact NNReal.coe_lt_coe.1 (hbT.trans_le hTq)

/-- **Counterexample to the second assertion of Theorem 1.14.22 as printed, II**: the jumps
`Xₙ = 1[1/(n + 1), ∞)` (on a one-point probability space) satisfy the moment condition
(`minIncrement_halfLineJump`) and have marginals in the compact set `{0, 1}`, but are not
asymptotically tight in `D[0, ∞)`: their infinite-time modulus `w'_{∞, 1}(Xₙ, δ)` is `≥ 1` as
soon as `1/(n + 1) ≤ δ`, against Theorem 1.14.17. (They violate `Xₙ(δₙ) − Xₙ(0) → 0`.) -/
theorem not_asymptoticallyTight_halfLineJump_inv :
    (∀ T : ℝ, 0 < T → ∃ p : ℝ, 0 < p ∧ ∃ r : ℝ, 0 < r ∧ ∃ F : ℝ → ℝ,
      ContinuousOn F (Icc 0 T) ∧ StrictMonoOn F (Icc 0 T) ∧
      ∀ n : ℕ, ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ T →
        ∫⁻ _ω, ENNReal.ofReal (minIncrement
          (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal s))
          (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal t))
          (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal u)) ^ p) ∂(Measure.dirac ()) ≤
          ENNReal.ofReal ((F u - F s) ^ (1 + r))) ∧
    ¬ AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) => halfLineJump (1 / ((n : ℝ≥0) + 1))) atTop := by
  refine ⟨fun T _ => ⟨1, one_pos, 1, one_pos, id, continuous_id.continuousOn,
    strictMono_id.strictMonoOn _, fun n s t u _ hst htu _ => ?_⟩, fun h => ?_⟩
  · rw [minIncrement_halfLineJump _ _ _ _ (Real.toNNReal_le_toNNReal hst.le)
      (Real.toNNReal_le_toNNReal htu.le), Real.zero_rpow one_ne_zero, ENNReal.ofReal_zero,
      lintegral_zero]
    exact zero_le
  obtain ⟨δ, hδ, hlt⟩ := h.limsup_halfLineModulus_lt zero_le_one one_half_pos one_half_pos
  have hev : ∀ᶠ n : ℕ in atTop, Measure.dirac () {ω : Unit | ENNReal.ofReal (1 / 2) <
      halfLineModulus (halfLineJump (1 / ((n : ℝ≥0) + 1))) 1 δ} = 1 := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (ge_mem_nhds hδ), eventually_ge_atTop 1] with n hn hn1
    have hcoe : (((1 / ((n : ℝ≥0) + 1)) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    have hpos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hmod := one_le_halfLineModulus_halfLineJump (T := 1) (δ := δ)
      (by rw [hcoe]; exact hn) (by rw [hcoe]; exact h1) hpos
    have : ENNReal.ofReal (1 / 2) < halfLineModulus (halfLineJump (1 / ((n : ℝ≥0) + 1))) 1 δ :=
      lt_of_lt_of_le (by rw [← ENNReal.ofReal_one]
                         exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)) hmod
    rw [show {ω : Unit | ENNReal.ofReal (1 / 2) <
        halfLineModulus (halfLineJump (1 / ((n : ℝ≥0) + 1))) 1 δ} = univ from
      eq_univ_of_forall fun _ => this, measure_univ]
  rw [limsup_congr hev, limsup_const] at hlt
  have : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
  exact absurd hlt (not_lt.2 this.le)

/-- The jumps `1[1/(n + 1), ∞)` satisfy the moment condition of Theorem 1.14.22 with `p = r = 1`
and `F = id`, so the first assertion applies to them (non-vacuity of
`exists_forall_measure_lt_minIncrement_le`; the bad events are empty here). No example with a
nondegenerate conclusion (a random process with nonempty bad events) is given. -/
example (T : ℝ) : ∃ δ > 0, ∀ n : ℕ, Measure.dirac () {_ω : Unit | ∃ s t u : ℝ, 0 ≤ s ∧ s < t ∧
    t < u ∧ t ≤ T ∧ u - s < δ ∧ (1 / 2 : ℝ) < min
      (dist (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal u))
        (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal t)))
      (dist (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal t))
        (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal s)))} ≤ ENNReal.ofReal (1 / 4) := by
  refine exists_forall_measure_lt_minIncrement_le (μ := fun _ : ℕ => Measure.dirac ())
    (X := fun (n : ℕ) (_ : Unit) => halfLineJump (1 / ((n : ℝ≥0) + 1)))
    (fun _ _ => measurable_const) (fun T _ => ⟨1, one_pos, 1, one_pos, id,
      continuous_id.continuousOn, strictMono_id.strictMonoOn _, fun n s t u _ hst htu _ => ?_⟩)
    T (by norm_num) (by norm_num)
  rw [minIncrement_halfLineJump _ _ _ _ (Real.toNNReal_le_toNNReal hst.le)
    (Real.toNNReal_le_toNNReal htu.le), Real.zero_rpow one_ne_zero, ENNReal.ofReal_zero,
    lintegral_zero]
  exact zero_le

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_minIncrement`**: the constant
path `0` on a one-point probability space satisfies all its hypotheses. No example with a
nondegenerate conclusion (a nonconstant or random sequence) is given. -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
    (fun (_ : ℕ) (_ : Unit) => halfLineConst 0) atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_minIncrement (B := ℝ)
    (fun _ _ => measurable_const) dense_univ
    (fun t _ => asymptoticallyTight_of_forall_mem (K := {0}) isCompact_singleton
      fun _ _ => rfl) (fun ε hε δ _ _ _ => ?_)
    (fun T _ => ⟨1, one_pos, 1, one_pos, id, continuous_id.continuousOn,
      strictMono_id.strictMonoOn _, fun n s t u _ _ _ _ => ?_⟩)
  · refine tendsto_const_nhds.congr fun n => (measure_mono_null (fun ω hω => ?_)
      measure_empty).symm
    simp only [mem_ofPred_eq] at hω
    have : dist (halfLineConst 0 (Real.toNNReal (δ n))) (halfLineConst 0 0) = 0 := dist_self _
    rw [this] at hω
    exact absurd hω (not_lt.2 hε.le)
  · have h0 : minIncrement (halfLineConst 0 (Real.toNNReal s)) (halfLineConst 0 (Real.toNNReal t))
        (halfLineConst 0 (Real.toNNReal u)) = 0 := minIncrement_self_left _ _
    rw [h0, Real.zero_rpow one_ne_zero, ENNReal.ofReal_zero, lintegral_zero]
    exact zero_le

end Counterexamples

/-! ### Problem 1.14.26: tail bounds give the moment condition -/

section Tail

/-- **Moments from tail bounds** (the computation behind Problem 1.14.26, p. 112): a measurable
`Y` with values in `[0, 1]` and `P(Y > x) ≤ x^{-q} c` for `0 < x ≤ 1` has
`E Y^p ≤ p c / (p − q)` for every `p > q ≥ 0`, by the layer-cake formula
`E Y^p = ∫_0^1 p x^{p − 1} P(Y > x) dx`. -/
theorem lintegral_rpow_le_of_measure_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) (hYm : Measurable Y) {p q c : ℝ}
    (hq : 0 ≤ q) (hpq : q < p) (hc : 0 ≤ c)
    (htail : ∀ x : ℝ, 0 < x → x ≤ 1 → μ {ω | x < Y ω} ≤ ENNReal.ofReal (x ^ (-q) * c)) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂μ ≤ ENNReal.ofReal (p / (p - q) * c) := by
  have hp : 0 < p := hq.trans_lt hpq
  have hpq' : 0 < p - q := sub_pos.2 hpq
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hY0) hYm.aemeasurable hp]
  set g : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator fun t => ENNReal.ofReal (c * t ^ (p - 1 - q))
  have hpt : ∀ t ∈ Ioi (0 : ℝ), μ {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1)) ≤ g t := by
    intro t ht
    rcases le_or_gt t 1 with h1 | h1
    · rw [show g t = ENNReal.ofReal (c * t ^ (p - 1 - q)) from
        indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h1⟩) _]
      calc μ {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ENNReal.ofReal (t ^ (-q) * c) * ENNReal.ofReal (t ^ (p - 1)) :=
            mul_le_mul_left (htail t ht h1) _
        _ = ENNReal.ofReal (c * t ^ (p - 1 - q)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) hc)]
            congr 1
            rw [mul_comm (t ^ (-q)), mul_assoc, ← Real.rpow_add ht]
            ring_nf
    · have : {ω | t < Y ω} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => absurd (hY1 ω) (not_le.2 (h1.trans hω))
      rw [this, measure_empty, zero_mul]
      exact zero_le
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (p - 1 - q)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval : ∫ t in (0 : ℝ)..1, t ^ (p - 1 - q) = 1 / (p - q) := by
    rw [integral_rpow (Or.inl (by linarith)), show p - 1 - q + 1 = p - q by ring,
      Real.one_rpow, Real.zero_rpow hpq'.ne', sub_zero]
  have hlin : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (c * t ^ (p - 1 - q)) =
      ENNReal.ofReal (c * (1 / (p - q))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, hval]
    · exact ((hint.1).const_mul c)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg hc (Real.rpow_nonneg ht.1.le _)
  calc ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi 0, g t := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi hpt)
    _ ≤ ENNReal.ofReal p * ∫⁻ t, g t := by
        exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
    _ = ENNReal.ofReal p * ENNReal.ofReal (c * (1 / (p - q))) := by
        rw [lintegral_indicator measurableSet_Ioc, hlin]
    _ = ENNReal.ofReal (p / (p - q) * c) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        field_simp

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → SkorokhodHalfLine E}

/-- **Problem 1.14.26** (p. 112): if for every `T > 0` there are `q ≥ 0`, `r > 0` and `F`,
continuous and strictly increasing on `[0, T]`, with
`P(d(Xₙ(u), Xₙ(t)) ∧ d(Xₙ(t), Xₙ(s)) > x) ≤ x^{-q} (F(u) − F(s))^{1 + r}` for `0 < x ≤ 1`,
`0 ≤ s < t < u ≤ T` and every `n`, then the moment condition of Theorem 1.14.22
(`exists_forall_measure_lt_minIncrement_le`) holds with every `p > q`, the same `r`, and `F`
replaced by `(p / (p − q))^{1/(1 + r)} F`. The book states it for real processes and probability
measures; the measures are arbitrary and the coordinates measurable here. -/
theorem exists_moment_minIncrement_of_tail (hX : ∀ i t, Measurable fun ω => X i ω t)
    (htail : ∀ T : ℝ, 0 < T → ∃ q : ℝ, 0 ≤ q ∧ ∃ r : ℝ, 0 < r ∧ ∃ F : ℝ → ℝ,
      ContinuousOn F (Icc 0 T) ∧ StrictMonoOn F (Icc 0 T) ∧
      ∀ i, ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ T → ∀ x : ℝ, 0 < x → x ≤ 1 →
        μ i {ω | x < min (dist (X i ω (Real.toNNReal u)) (X i ω (Real.toNNReal t)))
          (dist (X i ω (Real.toNNReal t)) (X i ω (Real.toNNReal s)))} ≤
          ENNReal.ofReal (x ^ (-q) * (F u - F s) ^ (1 + r))) :
    ∀ T : ℝ, 0 < T → ∃ q : ℝ, 0 ≤ q ∧ ∃ r : ℝ, 0 < r ∧ ∀ p : ℝ, q < p → ∃ F : ℝ → ℝ,
      ContinuousOn F (Icc 0 T) ∧ StrictMonoOn F (Icc 0 T) ∧
      ∀ i, ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ T →
        ∫⁻ ω, ENNReal.ofReal (minIncrement (X i ω (Real.toNNReal s)) (X i ω (Real.toNNReal t))
          (X i ω (Real.toNNReal u)) ^ p) ∂μ i ≤ ENNReal.ofReal ((F u - F s) ^ (1 + r)) := by
  intro T hT
  obtain ⟨q, hq, r, hr, F, hFc, hFm, hF⟩ := htail T hT
  refine ⟨q, hq, r, hr, fun p hpq => ?_⟩
  set K : ℝ := p / (p - q) with hK
  have hK0 : 0 < K := div_pos (by linarith) (by linarith)
  set c : ℝ := K ^ (1 / (1 + r)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hK0 _
  refine ⟨fun x => c * F x, continuousOn_const.mul hFc,
    fun a ha b hb hab => mul_lt_mul_of_pos_left (hFm ha hb hab) hc0,
    fun i s t u hs hst htu huT => ?_⟩
  have hFsu : 0 ≤ F u - F s := sub_nonneg.2 (hFm.monotoneOn ⟨hs, by linarith⟩ ⟨by linarith, huT⟩
    (by linarith))
  have hmeas : Measurable fun ω => minIncrement (X i ω (Real.toNNReal s))
      (X i ω (Real.toNNReal t)) (X i ω (Real.toNNReal u)) :=
    continuous_minIncrement.measurable.comp ((hX i _).prodMk ((hX i _).prodMk (hX i _)))
  refine (lintegral_rpow_le_of_measure_lt_le (fun ω => minIncrement_nonneg _ _ _)
    (fun ω => minIncrement_le_one _ _ _) hmeas hq hpq (Real.rpow_nonneg hFsu _)
    fun x hx hx1 => (measure_mono fun ω hω => ?_).trans
      (hF i s t u hs hst htu huT x hx hx1)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · simp only [mem_ofPred_eq] at hω ⊢
    exact hω.trans_le (min_le_left _ _)
  · rw [← mul_sub, Real.mul_rpow hc0.le hFsu, hc, ← Real.rpow_mul hK0.le,
      one_div_mul_cancel (by linarith), Real.rpow_one]

/-- **Non-vacuity of Problem 1.14.26** (`exists_moment_minIncrement_of_tail`): the jumps
`1[1/(n + 1), ∞)` have vanishing tail probabilities, so the tail hypothesis holds with
`q = 0`, `r = 1` and `F = id`; the theorem then gives the moment condition of Theorem 1.14.22
with `p = q + 1`. -/
example : ∀ T : ℝ, 0 < T → ∃ p : ℝ, 0 < p ∧ ∃ r : ℝ, 0 < r ∧ ∃ F : ℝ → ℝ,
    ContinuousOn F (Icc 0 T) ∧ StrictMonoOn F (Icc 0 T) ∧
    ∀ n : ℕ, ∀ s t u : ℝ, 0 ≤ s → s < t → t < u → u ≤ T →
      ∫⁻ _ω, ENNReal.ofReal (minIncrement
        (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal s))
        (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal t))
        (halfLineJump (1 / ((n : ℝ≥0) + 1)) (Real.toNNReal u)) ^ p) ∂(Measure.dirac ()) ≤
        ENNReal.ofReal ((F u - F s) ^ (1 + r)) := by
  intro T hT
  obtain ⟨q, hq, r, hr, h⟩ := exists_moment_minIncrement_of_tail
    (μ := fun _ : ℕ => Measure.dirac ())
    (X := fun (n : ℕ) (_ : Unit) => halfLineJump (1 / ((n : ℝ≥0) + 1)))
    (fun _ _ => measurable_const) (fun T _ => ⟨0, le_rfl, 1, one_pos, id,
      continuous_id.continuousOn, strictMono_id.strictMonoOn _,
      fun n s t u _ hst htu _ x hx _ => le_of_eq_of_le
        (measure_mono_null (fun ω hω => by
          simp only [mem_ofPred_eq] at hω
          have h0 := minIncrement_halfLineJump (1 / ((n : ℝ≥0) + 1)) _ _ _
            (Real.toNNReal_le_toNNReal hst.le) (Real.toNNReal_le_toNNReal htu.le)
          have := lt_minIncrement_of_lt hω
          rw [h0] at this
          exact absurd this (not_lt.2 (le_min hx.le (by norm_num)))) measure_empty) zero_le⟩)
      T hT
  exact ⟨q + 1, by linarith, r, hr, h (q + 1) (by linarith)⟩

end Tail

end EmpiricalProcess
