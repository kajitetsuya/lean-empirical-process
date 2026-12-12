/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaEstimates

/-!
# Chopping maps and the chopped distances of Bednorz and Latała

Section 4 ("Chopping maps", pp. 1183–1186) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

in the setting of `EmpiricalProcess.Literature.BednorzLatala` (index set `I = Fin n`).

For `u < v` the chopping map `φ_{u,v}(x) = min{v, max{x, u}} − min{v, max{0, u}}` is constant
on `(−∞, u]` and `[v, ∞)`, has slope `1` on `[u, v]` and vanishes at `0`. Chopping an interval
into consecutive pieces splits `φ` additively (display (16)), and the increments add up to the
increment of the coarse map (Lemma 4.1). For an integer `r ≥ 1`, integers `j ≥ k`, a point
`u ∈ ℝⁿ` and `J ⊆ I`, the process `X_t(J, u, k, j)` chops, for each `i ∈ J`, the interval
`[(p_k(uᵢ) − 4) r^{−k}, (p_k(uᵢ) + 3) r^{−k}]` (`p_k(x) = ⌈r^k x⌉`) into pieces of length
`r^{−j}`; its canonical distance is `d(J, u, k, j)`.

## Main declarations

* `chop`: the chopping map `φ_{a,b}`; `chop_add_chop`: display **(16)** for two pieces;
  `sum_abs_chop_sub`: **Lemma 4.1**, display **(17)**, for a monotone chain of chopping points;
  `sum_abs_chop_le`, `sum_chop_sq_le`: display **(18)**.
* `chopDistSq r J u k j s t`: `d(J, u, k, j)(s, t)²` of [BL14], p. 1185, written as the sum of
  squared increments of the chopping maps; `chopDistSq_le_sum_sq`: display **(20)**,
  `d(J, u, k, j)(s, t) ≤ ‖s − t‖₂`; `chopDistSq_mono`: monotonicity in `J`.
* `chopDiam`: the diameter `Δ(T, J, u, k, j)` of [BL14], p. 1186 (in `ℝ≥0∞`).
* `chopFunctional`: `F(T, J, u, k, j) = E sup_{t ∈ T} X_t(J, u, k, j)` (p. 1185), with the
  `7 r^{j−k}` signs `ε_{i,l}` per coordinate.
* `chopFunctional_le_bernoulliB`, `chopDiam_le_lTwoDiam`: **Proposition 4.4** (p. 1186),
  `F(T, J, u, k, j) ≤ b(T)` and `Δ(T, J, u, k, j) ≤ Δ₂(T)`.
* `half_sum_min_le_chopDistSq`: **Lemma 4.6** (p. 1186),
  `d(J, u, k, j)(t, s)² ≥ ½ ∑_{i ∈ J} min{|sᵢ − tᵢ|², r^{−2j}} 1{|sᵢ − uᵢ| ≤ 2 r^{−k}}`.

All results are unconditional; their hypotheses (`r ≥ 1`, `k ≤ j`, a monotone chain) are
satisfiable, so none is vacuous.

## Deviations from [BL14]

* `r` is a positive integer (the paper takes an integer `r ≥ 4`); Lemma 4.6 needs only `r ≥ 1`.
* The chopped distance is defined by the formula for `d_G(s, t)²` displayed on p. 1184, and
  the functional by the finite-subset convention of p. 1167.
* Proposition 4.2(ii), Proposition 4.3 and the monotonicity of `F` and `Δ` in `J`, `k` and `j`
  (Proposition 4.5) are proved in `EmpiricalProcess.Literature.BednorzLatalaSection4`; only the
  monotonicity of `d` in `J` is proved here.
* [BL14], p. 1183, calls `φ_{u,v}` nonincreasing; it is nondecreasing (`chop_mono`), which is
  what the proof of Lemma 4.1 uses.
* Lemma 4.1 is stated for a monotone chain `u₀ ≤ u₁ ≤ ⋯ ≤ u_k` (the paper: strictly
  increasing).
-/

namespace EmpiricalProcess.BednorzLatala

open Finset
open scoped ENNReal

variable {n : ℕ}

/-! ### Chopping maps -/

/-- The chopping map `φ_{a,b}(x) = min{b, max{x, a}} − min{b, max{0, a}}` of [BL14], p. 1183. -/
def chop (a b x : ℝ) : ℝ := min b (max x a) - min b (max 0 a)

theorem chop_sub_chop (a b x y : ℝ) :
    chop a b x - chop a b y = min b (max x a) - min b (max y a) := by
  unfold chop; ring

/-- Display (16) of [BL14] for two pieces: `φ_{a,c} = φ_{a,b} + φ_{b,c}` for `a ≤ b ≤ c`. -/
theorem chop_add_chop {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    chop a b x + chop b c x = chop a c x := by
  have key : ∀ y : ℝ, min b (max y a) + min c (max y b) = min c (max y a) + b := by
    intro y
    simp only [max_def, min_def]
    split_ifs <;> linarith
  unfold chop
  linarith [key x, key 0]

theorem chop_mono (a b : ℝ) {x y : ℝ} (h : x ≤ y) : chop a b x ≤ chop a b y := by
  unfold chop
  have : min b (max x a) ≤ min b (max y a) := min_le_min_left _ (max_le_max_right a h)
  linarith

theorem abs_chop_sub_le (a b x y : ℝ) : |chop a b x - chop a b y| ≤ |x - y| := by
  rw [chop_sub_chop]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  exact max_le (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _)

/-- Display (16) of [BL14] (p. 1183): `φ_{u₀,u_k} = ∑_{l=1}^k φ_{u_{l−1},u_l}` for a monotone
chain of chopping points. -/
theorem sum_chop_eq {u : ℕ → ℝ} (hu : Monotone u) (k : ℕ) (x : ℝ) :
    ∑ l ∈ range k, chop (u l) (u (l + 1)) x = chop (u 0) (u k) x := by
  induction k with
  | zero => simp [chop]
  | succ k ih =>
    rw [sum_range_succ, ih, chop_add_chop (hu (Nat.zero_le k)) (hu (Nat.le_succ k))]

/-- **Lemma 4.1** of [BL14] (p. 1183), display (17): for `u₀ ≤ u₁ ≤ ⋯ ≤ u_k`,
`∑_{l=1}^k |φ_{u_{l−1},u_l}(x) − φ_{u_{l−1},u_l}(y)| = |φ_{u₀,u_k}(x) − φ_{u₀,u_k}(y)| ≤ |x − y|`
(the equality). -/
theorem sum_abs_chop_sub {u : ℕ → ℝ} (hu : Monotone u) (k : ℕ) (x y : ℝ) :
    ∑ l ∈ range k, |chop (u l) (u (l + 1)) x - chop (u l) (u (l + 1)) y| =
      |chop (u 0) (u k) x - chop (u 0) (u k) y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (chop_mono _ _ h)), ← sum_chop_eq hu, ← sum_chop_eq hu,
      ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ abs_of_nonneg (sub_nonneg.2 (chop_mono _ _ h))
  · rw [abs_of_nonpos (sub_nonpos.2 (chop_mono _ _ h)), ← sum_chop_eq hu, ← sum_chop_eq hu,
      ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun l _ ↦ abs_of_nonpos (sub_nonpos.2 (chop_mono _ _ h))

/-- **Lemma 4.1** of [BL14], the inequality in (17). -/
theorem sum_abs_chop_sub_le {u : ℕ → ℝ} (hu : Monotone u) (k : ℕ) (x y : ℝ) :
    ∑ l ∈ range k, |chop (u l) (u (l + 1)) x - chop (u l) (u (l + 1)) y| ≤ |x - y| :=
  (sum_abs_chop_sub hu k x y).trans_le (abs_chop_sub_le _ _ _ _)

theorem chop_zero (a b : ℝ) : chop a b 0 = 0 := by simp [chop]

/-- Display (18) of [BL14] (p. 1183), first half: `∑ₗ |φ_{u_{l−1},u_l}(x)| ≤ |x|`. -/
theorem sum_abs_chop_le {u : ℕ → ℝ} (hu : Monotone u) (k : ℕ) (x : ℝ) :
    ∑ l ∈ range k, |chop (u l) (u (l + 1)) x| ≤ |x| := by
  simpa [chop_zero] using sum_abs_chop_sub_le hu k x 0

/-- `∑ₗ aₗ² ≤ (∑ₗ |aₗ|)²`. -/
theorem sum_sq_le_sq_sum_abs {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∑ l ∈ s, a l ^ 2 ≤ (∑ l ∈ s, |a l|) ^ 2 := by
  calc ∑ l ∈ s, a l ^ 2 = ∑ l ∈ s, |a l| * |a l| := by
        refine sum_congr rfl fun l _ ↦ ?_; rw [← sq, sq_abs]
    _ ≤ ∑ l ∈ s, |a l| * ∑ m ∈ s, |a m| := by
        refine sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact single_le_sum (fun m _ ↦ abs_nonneg (a m)) hl
    _ = (∑ l ∈ s, |a l|) ^ 2 := by rw [← sum_mul, sq]

/-- Display (18) of [BL14] (p. 1183), second half: `∑ₗ φ_{u_{l−1},u_l}(x)² ≤ x²`; more
generally `∑ₗ (φₗ(x) − φₗ(y))² ≤ (x − y)²`. -/
theorem sum_chop_sub_sq_le {u : ℕ → ℝ} (hu : Monotone u) (k : ℕ) (x y : ℝ) :
    ∑ l ∈ range k, (chop (u l) (u (l + 1)) x - chop (u l) (u (l + 1)) y) ^ 2 ≤ (x - y) ^ 2 := by
  refine (sum_sq_le_sq_sum_abs _ _).trans ?_
  rw [← sq_abs (x - y)]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) (sum_abs_chop_sub_le hu k x y) 2

/-! ### The grid and the chopped distances -/

/-- `p_k(x) = ⌈r^k x⌉` ([BL14], p. 1185). -/
noncomputable def gridIdx (r : ℕ) (k : ℤ) (x : ℝ) : ℤ := ⌈(r : ℝ) ^ k * x⌉

/-- The lower end `w_{k,j}(x) = (p_k(x) − 4) r^{j−k}` of the grid `G(x, k, j)` in units of
`r^{−j}` ([BL14], p. 1185). -/
noncomputable def gridLo (r : ℕ) (k j : ℤ) (x : ℝ) : ℤ := (gridIdx r k x - 4) * r ^ (j - k).toNat

/-- The upper end `v_{k,j}(x) = (p_k(x) + 3) r^{j−k}` of the grid `G(x, k, j)` in units of
`r^{−j}` ([BL14], p. 1185). -/
noncomputable def gridHi (r : ℕ) (k j : ℤ) (x : ℝ) : ℤ := (gridIdx r k x + 3) * r ^ (j - k).toNat

/-- The squared chopped distance `d(J, u, k, j)(s, t)²` of [BL14], p. 1185:
`∑_{i ∈ J} ∑_{p = w_{k,j}(uᵢ)+1}^{v_{k,j}(uᵢ)} (φ_{(p−1)r^{−j}, p r^{−j}}(tᵢ) −
φ_{(p−1)r^{−j}, p r^{−j}}(sᵢ))²`. -/
noncomputable def chopDistSq (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ)
    (s t : Fin n → ℝ) : ℝ :=
  ∑ i ∈ J, ∑ p ∈ Ioc (gridLo r k j (u i)) (gridHi r k j (u i)),
    (chop ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) (t i) -
      chop ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) (s i)) ^ 2

theorem chopDistSq_nonneg (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ)
    (s t : Fin n → ℝ) : 0 ≤ chopDistSq r J u k j s t :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem chopDistSq_comm (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ)
    (s t : Fin n → ℝ) : chopDistSq r J u k j s t = chopDistSq r J u k j t s := by
  unfold chopDistSq
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun p _ ↦ ?_
  rw [← neg_sub, neg_sq]

/-- Monotonicity of `d(J, u, k, j)` in `J` ([BL14], Proposition 4.5, the part in `J`). -/
theorem chopDistSq_mono {J J' : Finset (Fin n)} (h : J ⊆ J') (r : ℕ) (u : Fin n → ℝ) (k j : ℤ)
    (s t : Fin n → ℝ) : chopDistSq r J u k j s t ≤ chopDistSq r J' u k j s t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Reindexing the pieces `[(p−1) r^{−j}, p r^{−j}]`, `p = w + 1, …, v`, as
`[(w + l) r^{−j}, (w + l + 1) r^{−j}]`, `l = 0, …, v − w − 1`. -/
theorem sum_Ioc_chop_eq_range (r : ℕ) (j : ℤ) (w v : ℤ) (f : ℝ → ℝ → ℝ) :
    ∑ p ∈ Ioc w v, f ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) =
      ∑ l ∈ range (v - w).toNat, f ((w + l) * (r : ℝ) ^ (-j)) ((w + (l + 1)) * (r : ℝ) ^ (-j)) := by
  rcases le_or_gt v w with hvw | hvw
  · rw [Ioc_eq_empty (not_lt.2 hvw), Int.toNat_of_nonpos (by omega)]; simp
  · refine (sum_nbij' (fun p ↦ (p - w - 1).toNat) (fun l ↦ w + 1 + l) ?_ ?_ ?_ ?_ ?_)
    · intro p hp; rw [mem_Ioc] at hp; rw [mem_range]; omega
    · intro l hl; rw [mem_range] at hl; rw [mem_Ioc]; omega
    · intro p hp; rw [mem_Ioc] at hp; omega
    · intro l _; omega
    · intro p hp
      rw [mem_Ioc] at hp
      have h1 : ((p - w - 1).toNat : ℤ) = p - w - 1 := Int.toNat_of_nonneg (by omega)
      have e1 : ((w : ℝ) + ((p - w - 1).toNat : ℕ)) = (p : ℝ) - 1 := by
        rw [← Int.cast_natCast, h1]; push_cast; ring
      have e2 : ((w : ℝ) + (((p - w - 1).toNat : ℕ) + 1)) = (p : ℝ) := by
        rw [← Int.cast_natCast, h1]; push_cast; ring
      simp only [e1, e2]

/-- Display (20) of [BL14] (p. 1185): `d(J, u, k, j)(s, t) ≤ ‖s − t‖₂`. -/
theorem chopDistSq_le_sum_sq (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ)
    (s t : Fin n → ℝ) : chopDistSq r J u k j s t ≤ ∑ i, (s i - t i) ^ 2 := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ (-j) := zpow_nonneg (Nat.cast_nonneg r) _
  calc chopDistSq r J u k j s t ≤ ∑ i ∈ J, (s i - t i) ^ 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [sum_Ioc_chop_eq_range r j _ _ fun a b ↦ (chop a b (t i) - chop a b (s i)) ^ 2]
        set w := gridLo r k j (u i)
        have hmono : Monotone fun l : ℕ ↦ (w + l) * (r : ℝ) ^ (-j) := fun a b hab ↦ by
          simp only
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : w + (a : ℤ) ≤ w + b))
            hr0
        have := sum_chop_sub_sq_le hmono (gridHi r k j (u i) - w).toNat (t i) (s i)
        rw [show (s i - t i) ^ 2 = (t i - s i) ^ 2 by ring]
        simpa only [Nat.cast_add, Nat.cast_one] using this
    _ ≤ ∑ i, (s i - t i) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- The diameter `Δ(T, J, u, k, j)` of `T` for `d(J, u, k, j)` ([BL14], p. 1186), in `ℝ≥0∞`. -/
noncomputable def chopDiam (r : ℕ) (T : Set (Fin n → ℝ)) (J : Finset (Fin n)) (u : Fin n → ℝ)
    (k j : ℤ) : ℝ≥0∞ :=
  ⨆ s ∈ T, ⨆ t ∈ T, ENNReal.ofReal √(chopDistSq r J u k j s t)

theorem chopDistSq_le_of_chopDiam_le {r : ℕ} {T : Set (Fin n → ℝ)} {J : Finset (Fin n)}
    {u : Fin n → ℝ} {k j : ℤ} {D : ℝ} (hD : chopDiam r T J u k j ≤ ENNReal.ofReal D)
    {s t : Fin n → ℝ} (hs : s ∈ T) (ht : t ∈ T) (hD0 : 0 ≤ D) :
    chopDistSq r J u k j s t ≤ D ^ 2 := by
  have h : ENNReal.ofReal √(chopDistSq r J u k j s t) ≤ ENNReal.ofReal D :=
    le_trans (le_iSup₂_of_le (f := fun s (_ : s ∈ T) ↦ ⨆ t ∈ T,
      ENNReal.ofReal √(chopDistSq r J u k j s t)) s hs
      (le_iSup₂_of_le (f := fun t (_ : t ∈ T) ↦ ENNReal.ofReal √(chopDistSq r J u k j s t))
        t ht le_rfl)) hD
  rw [ENNReal.ofReal_le_ofReal_iff hD0] at h
  calc chopDistSq r J u k j s t = √(chopDistSq r J u k j s t) ^ 2 :=
        (Real.sq_sqrt (chopDistSq_nonneg _ _ _ _ _ _ _)).symm
    _ ≤ D ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2


/-! ### Lemma 4.6 -/

/-- The core of Lemma 4.6 of [BL14] (p. 1186): if `x ≤ y` lie in `[w h, v h]` and
`y − x ≤ h`, the segment `[x, y]` meets at most two of the pieces `[(p−1)h, p h]`, so
`(y − x)² ≤ 2 ∑_{p = w+1}^{v} (φ_{(p−1)h, ph}(y) − φ_{(p−1)h, ph}(x))²`. -/
theorem sq_sub_le_two_mul_sum_chop {h : ℝ} (hh : 0 < h) {w v : ℤ} {x y : ℝ}
    (hwx : (w : ℝ) * h ≤ x) (hxy : x ≤ y) (hyv : y ≤ (v : ℝ) * h) (hyx : y - x ≤ h) :
    (y - x) ^ 2 ≤
      2 * ∑ p ∈ Ioc w v, (chop ((p - 1) * h) (p * h) y - chop ((p - 1) * h) (p * h) x) ^ 2 := by
  set g : ℤ → ℝ := fun p ↦ (chop ((p - 1) * h) (p * h) y - chop ((p - 1) * h) (p * h) x) ^ 2
    with hg
  have hg0 : ∀ p ∈ Ioc w v, 0 ≤ g p := fun p _ ↦ sq_nonneg _
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq, sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg zero_le_two (sum_nonneg hg0)
  set q := ⌊x / h⌋ with hq
  have hq1 : (q : ℝ) * h ≤ x := by
    have := Int.floor_le (x / h); rwa [le_div_iff₀ hh] at this
  have hq2 : x < ((q : ℝ) + 1) * h := by
    have := Int.lt_floor_add_one (x / h); rwa [div_lt_iff₀ hh] at this
  have hwq : w ≤ q := Int.le_floor.2 (by rwa [le_div_iff₀ hh])
  have hqv : q < v := by
    rw [hq, Int.floor_lt, div_lt_iff₀ hh]; linarith
  have hd : ∀ p : ℤ, chop ((p - 1) * h) (p * h) y - chop ((p - 1) * h) (p * h) x =
      min (p * h) (max y ((p - 1) * h)) - min (p * h) (max x ((p - 1) * h)) :=
    fun p ↦ chop_sub_chop _ _ _ _
  have hmem1 : q + 1 ∈ Ioc w v := mem_Ioc.2 ⟨by omega, by omega⟩
  have hg1 : g (q + 1) = (min (((q : ℝ) + 1) * h) y - x) ^ 2 := by
    simp only [hg, hd]
    push_cast
    rw [show (q : ℝ) + 1 - 1 = q by ring, max_eq_left (hq1.trans hxy), max_eq_left hq1,
      min_eq_right hq2.le]
  by_cases hyq : y ≤ ((q : ℝ) + 1) * h
  · have := single_le_sum hg0 hmem1
    rw [hg1, min_eq_right hyq] at this
    nlinarith [sq_nonneg (y - x)]
  · push Not at hyq
    have hqv' : q + 1 < v := by
      have : ((q : ℝ) + 1) * h < (v : ℝ) * h := hyq.trans_le hyv
      have := lt_of_mul_lt_mul_right this hh.le
      exact_mod_cast this
    have hmem2 : q + 2 ∈ Ioc w v := mem_Ioc.2 ⟨by omega, by omega⟩
    have hg2 : g (q + 2) = (y - ((q : ℝ) + 1) * h) ^ 2 := by
      simp only [hg, hd]
      push_cast
      rw [show (q : ℝ) + 2 - 1 = q + 1 by ring, max_eq_left hyq.le, max_eq_right hq2.le,
        min_eq_right (by linarith : y ≤ ((q : ℝ) + 2) * h),
        min_eq_right (by nlinarith : ((q : ℝ) + 1) * h ≤ ((q : ℝ) + 2) * h)]
    have hsub : ({q + 1, q + 2} : Finset ℤ) ⊆ Ioc w v := by
      intro p hp
      rw [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hmem1
      · exact hmem2
    have := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hg0 p hp
    rw [sum_pair (by omega), hg1, hg2, min_eq_left hyq.le] at this
    nlinarith [sq_nonneg ((((q : ℝ) + 1) * h - x) - (y - ((q : ℝ) + 1) * h))]

theorem gridLo_mul_le {r : ℕ} (hr : 1 ≤ r) {k j : ℤ} (hkj : k ≤ j) (x : ℝ) :
    (gridLo r k j x : ℝ) * (r : ℝ) ^ (-j) ≤ x - 3 * (r : ℝ) ^ (-k) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hpow : (r : ℝ) ^ (j - k).toNat * (r : ℝ) ^ (-j) = (r : ℝ) ^ (-k) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hr0.ne']
    ring_nf
  have hc := Int.ceil_lt_add_one ((r : ℝ) ^ k * x)
  have hrk : (r : ℝ) ^ (-k) * (r : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ hr0.ne']; simp
  have hrk0 : 0 < (r : ℝ) ^ (-k) := zpow_pos hr0 _
  unfold gridLo gridIdx
  push_cast
  rw [mul_assoc, hpow]
  have : ((⌈(r : ℝ) ^ k * x⌉ : ℝ) - 4) * (r : ℝ) ^ (-k) <
      ((r : ℝ) ^ k * x + 1 - 4) * (r : ℝ) ^ (-k) := mul_lt_mul_of_pos_right (by linarith) hrk0
  have e : ((r : ℝ) ^ k * x + 1 - 4) * (r : ℝ) ^ (-k) = x - 3 * (r : ℝ) ^ (-k) := by
    linear_combination x * hrk
  linarith

theorem le_gridHi_mul {r : ℕ} (hr : 1 ≤ r) {k j : ℤ} (hkj : k ≤ j) (x : ℝ) :
    x + 3 * (r : ℝ) ^ (-k) ≤ (gridHi r k j x : ℝ) * (r : ℝ) ^ (-j) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hpow : (r : ℝ) ^ (j - k).toNat * (r : ℝ) ^ (-j) = (r : ℝ) ^ (-k) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hr0.ne']
    ring_nf
  have hc := Int.le_ceil ((r : ℝ) ^ k * x)
  have hrk : (r : ℝ) ^ (-k) * (r : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ hr0.ne']; simp
  have hrk0 : 0 < (r : ℝ) ^ (-k) := zpow_pos hr0 _
  unfold gridHi gridIdx
  push_cast
  rw [mul_assoc, hpow]
  have : ((r : ℝ) ^ k * x + 3) * (r : ℝ) ^ (-k) ≤
      ((⌈(r : ℝ) ^ k * x⌉ : ℝ) + 3) * (r : ℝ) ^ (-k) :=
    mul_le_mul_of_nonneg_right (by linarith) hrk0.le
  have e : ((r : ℝ) ^ k * x + 3) * (r : ℝ) ^ (-k) = x + 3 * (r : ℝ) ^ (-k) := by
    linear_combination x * hrk
  linarith

/-- One coordinate of Lemma 4.6 of [BL14] (p. 1186). -/
theorem half_min_le_sum_chop {r : ℕ} (hr : 1 ≤ r) {k j : ℤ} (hkj : k ≤ j) {u s t : ℝ}
    (hsu : |s - u| ≤ 2 * (r : ℝ) ^ (-k)) :
    min ((s - t) ^ 2) (((r : ℝ) ^ (-j)) ^ 2) / 2 ≤
      ∑ p ∈ Ioc (gridLo r k j u) (gridHi r k j u),
        (chop ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) t -
          chop ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) s) ^ 2 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set h := (r : ℝ) ^ (-j) with hh
  have hh0 : 0 < h := zpow_pos hr0 _
  have hhk : h ≤ (r : ℝ) ^ (-k) := zpow_le_zpow_right₀ (by exact_mod_cast hr) (by omega)
  have hlo := gridLo_mul_le hr hkj u
  have hhi := le_gridHi_mul hr hkj u
  rw [abs_le] at hsu
  set δ := max (-h) (min h (t - s)) with hδ
  have hδ1 : -h ≤ δ := le_max_left _ _
  have hδ2 : δ ≤ h := max_le (by linarith) (min_le_left _ _)
  have hδsq : δ ^ 2 = min ((s - t) ^ 2) (h ^ 2) := by
    have e : (s - t) ^ 2 = (t - s) ^ 2 := by ring
    rw [e, hδ]
    rcases le_total (t - s) (-h) with h1 | h1
    · rw [min_eq_right (by linarith : t - s ≤ h), max_eq_left h1, min_eq_right (by nlinarith)]
      ring
    · rcases le_total (t - s) h with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, min_eq_left (by nlinarith)]
      · rw [min_eq_left h2, max_eq_right (by linarith), min_eq_right (by nlinarith)]
  set t' := s + δ
  set G : ℝ → ℝ := fun z ↦ ∑ p ∈ Ioc (gridLo r k j u) (gridHi r k j u),
    (chop ((p - 1) * h) (p * h) z - chop ((p - 1) * h) (p * h) s) ^ 2 with hG
  have hcore : δ ^ 2 ≤ 2 * G t' := by
    rcases le_total 0 δ with hd | hd
    · have := sq_sub_le_two_mul_sum_chop hh0 (w := gridLo r k j u) (v := gridHi r k j u)
        (x := s) (y := t') (by linarith) (by simp [t', hd]) (by simp only [t']; linarith)
        (by simp only [t']; linarith)
      have e1 : δ ^ 2 = (t' - s) ^ 2 := by simp only [t']; ring
      rw [e1]; exact this
    · have := sq_sub_le_two_mul_sum_chop hh0 (w := gridLo r k j u) (v := gridHi r k j u)
        (x := t') (y := s) (by simp only [t']; linarith) (by simp [t', hd]) (by linarith)
        (by simp only [t']; linarith)
      have e1 : δ ^ 2 = (s - t') ^ 2 := by simp only [t']; ring
      have e2 : G t' = ∑ p ∈ Ioc (gridLo r k j u) (gridHi r k j u),
          (chop ((p - 1) * h) (p * h) s - chop ((p - 1) * h) (p * h) t') ^ 2 :=
        sum_congr rfl fun p _ ↦ by rw [← neg_sub, neg_sq]
      rw [e1, e2]; exact this
  have hmono : G t' ≤ G t := by
    refine sum_le_sum fun p _ ↦ ?_
    rcases le_total s t with hst | hst
    · have h1 : s ≤ t' := by
        have h0 : 0 ≤ min h (t - s) := le_min hh0.le (sub_nonneg.2 hst)
        have : 0 ≤ δ := h0.trans (le_max_right _ _)
        simp only [t']; linarith
      have h2 : t' ≤ t := by
        simp only [t']
        rw [hδ, max_eq_right (by linarith [le_min hh0.le (sub_nonneg.2 hst)])]
        linarith [min_le_right h (t - s)]
      have a1 := chop_mono ((p - 1) * h) (p * h) h1
      have a2 := chop_mono ((p - 1) * h) (p * h) h2
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · have h1 : t' ≤ s := by
        simp only [t']; rw [hδ]
        have : min h (t - s) ≤ 0 := (min_le_right _ _).trans (by linarith)
        have : max (-h) (min h (t - s)) ≤ 0 := max_le (by linarith) this
        linarith
      have h2 : t ≤ t' := by
        simp only [t']; rw [hδ]
        have : t - s ≤ min h (t - s) := le_min (by linarith) le_rfl
        linarith [le_max_right (-h) (min h (t - s))]
      have a1 := chop_mono ((p - 1) * h) (p * h) h1
      have a2 := chop_mono ((p - 1) * h) (p * h) h2
      rw [← neg_sq, ← neg_sq (chop _ _ t - _)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have : G t = ∑ p ∈ Ioc (gridLo r k j u) (gridHi r k j u),
      (chop ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) t -
        chop ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) s) ^ 2 := rfl
  rw [← this, ← hδsq]
  linarith

/-- **Lemma 4.6** of [BL14] (p. 1186): for `j ≥ k`,
`d(J, u, k, j)(s, t)² ≥ ½ ∑_{i ∈ J} min{|sᵢ − tᵢ|², r^{−2j}} 1{|sᵢ − uᵢ| ≤ 2r^{−k}}`. -/
theorem half_sum_min_le_chopDistSq {r : ℕ} (hr : 1 ≤ r) {k j : ℤ} (hkj : k ≤ j)
    (J : Finset (Fin n)) (u s t : Fin n → ℝ) :
    (∑ i ∈ J.filter (fun i ↦ |s i - u i| ≤ 2 * (r : ℝ) ^ (-k)),
        min ((s i - t i) ^ 2) (((r : ℝ) ^ (-j)) ^ 2)) / 2 ≤ chopDistSq r J u k j s t := by
  rw [sum_div]
  calc ∑ i ∈ J.filter (fun i ↦ |s i - u i| ≤ 2 * (r : ℝ) ^ (-k)),
        min ((s i - t i) ^ 2) (((r : ℝ) ^ (-j)) ^ 2) / 2
      ≤ ∑ i ∈ J.filter (fun i ↦ |s i - u i| ≤ 2 * (r : ℝ) ^ (-k)),
          ∑ p ∈ Ioc (gridLo r k j (u i)) (gridHi r k j (u i)),
            (chop ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) (t i) -
              chop ((p - 1) * (r : ℝ) ^ (-j)) (p * (r : ℝ) ^ (-j)) (s i)) ^ 2 :=
        sum_le_sum fun i hi ↦ half_min_le_sum_chop hr hkj (mem_filter.1 hi).2
    _ ≤ chopDistSq r J u k j s t :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
          sum_nonneg fun _ _ ↦ sq_nonneg _


/-! ### The functional `F(T, J, u, k, j)` and Proposition 4.4 -/

/-- The number `v_{k,j}(x) − w_{k,j}(x) = 7 r^{j−k}` of pieces of the grid `G(x, k, j)`. -/
def chopCount (r : ℕ) (k j : ℤ) : ℕ := 7 * r ^ (j - k).toNat

theorem gridHi_sub_gridLo (r : ℕ) (k j : ℤ) (x : ℝ) :
    gridHi r k j x - gridLo r k j x = chopCount r k j := by
  unfold gridHi gridLo chopCount; push_cast; ring

/-- The coefficient `φ_{(w+l) r^{−j}, (w+l+1) r^{−j}}(tᵢ) 1{i ∈ J}` of `ε_{i,l}` in the chopped
process `X_t(J, u, k, j)` ([BL14], p. 1185), with `w = w_{k,j}(uᵢ)` and
`l = 0, …, 7 r^{j−k} − 1`. -/
noncomputable def chopCoef (r : ℕ) (J : Finset (Fin n)) (u : Fin n → ℝ) (k j : ℤ) (i : Fin n)
    (l : Fin (chopCount r k j)) (t : Fin n → ℝ) : ℝ :=
  if i ∈ J then
    chop ((gridLo r k j (u i) + (l : ℕ)) * (r : ℝ) ^ (-j))
      ((gridLo r k j (u i) + ((l : ℕ) + 1)) * (r : ℝ) ^ (-j)) (t i)
  else 0

/-- The functional `F(T, J, u, k, j) = E sup_{t ∈ T} X_t(J, u, k, j)` of [BL14], p. 1185, with
the finite-subset convention of p. 1167 (in `ℝ≥0∞`): the supremum over finite nonempty
`F ⊆ T` of the average over all sign vectors `(ε_{i,l})` of `max_{t ∈ F} X_t(J, u, k, j)`. -/
noncomputable def chopFunctional (r : ℕ) (T : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (u : Fin n → ℝ) (k j : ℤ) : ℝ≥0∞ :=
  ⨆ (F : Finset (Fin n → ℝ)) (_ : (F : Set (Fin n → ℝ)) ⊆ T) (hF : F.Nonempty),
    ENNReal.ofReal ((Fintype.card (Fin n × Fin (chopCount r k j) → Bool) : ℝ)⁻¹ *
      ∑ e : Fin n × Fin (chopCount r k j) → Bool,
        F.sup' hF fun t ↦ ∑ p, chopCoef r J u k j p.1 p.2 t * boolSign (e p))

/-- **Proposition 4.4** of [BL14] (p. 1186), first half (via Proposition 4.2(i) and
Corollary 2.4): `F(T, J, u, k, j) ≤ b(T)`. Here `r ≥ 0` and `j`, `k` are arbitrary. -/
theorem chopFunctional_le_bernoulliB (r : ℕ) (T : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (u : Fin n → ℝ) (k j : ℤ) : chopFunctional r T J u k j ≤ bernoulliB T := by
  refine iSup₂_le fun F hFT ↦ iSup_le fun hF ↦ ?_
  set L := chopCount r k j
  have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ (-j) := zpow_nonneg (Nat.cast_nonneg r) _
  have hcmp := sum_sup'_sum_prod_le hF (fun i l t ↦ chopCoef r J u k j i l t)
    (fun i t ↦ t i) fun i s _ t _ ↦ by
      unfold chopCoef
      split_ifs with hi
      · set w := gridLo r k j (u i)
        have hmono : Monotone fun l : ℕ ↦ (w + l) * (r : ℝ) ^ (-j) := fun a b hab ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : w + (a : ℤ) ≤ w + b)) hr0
        have := sum_abs_chop_sub_le hmono L (s i) (t i)
        rw [Fin.sum_univ_eq_sum_range (fun l ↦ |chop ((w + l) * (r : ℝ) ^ (-j))
          ((w + ((l : ℕ) + 1)) * (r : ℝ) ^ (-j)) (s i) - chop ((w + l) * (r : ℝ) ^ (-j))
          ((w + ((l : ℕ) + 1)) * (r : ℝ) ^ (-j)) (t i)|) L]
        simpa only [Nat.cast_add, Nat.cast_one] using this
      · simp
  have hc1 : (0 : ℝ) < Fintype.card (Fin n → Bool) := by positivity
  have hc2 : (0 : ℝ) < Fintype.card (Fin n × Fin L → Bool) := by positivity
  set A := ∑ e : Fin n × Fin L → Bool, F.sup' hF (fun t ↦ ∑ p, chopCoef r J u k j p.1 p.2 t *
    boolSign (e p)) with hA
  set B := ∑ d : Fin n → Bool, F.sup' hF (fun t ↦ ∑ i, t i * boolSign (d i)) with hB
  set c1 := (Fintype.card (Fin n → Bool) : ℝ)
  set c2 := (Fintype.card (Fin n × Fin L → Bool) : ℝ)
  have key : c2⁻¹ * A ≤ c1⁻¹ * B := by
    calc c2⁻¹ * A = (c1 * A) / (c1 * c2) := by field_simp
      _ ≤ (c2 * B) / (c1 * c2) := div_le_div_of_nonneg_right hcmp (by positivity)
      _ = c1⁻¹ * B := by field_simp
  have hcard : c1 = 2 ^ n := by simp [c1]
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  rw [hcard]
  exact ofReal_avg_le_bernoulliB hF hFT _ fun e ↦ le_rfl

/-- **Proposition 4.4** of [BL14] (p. 1186), second half (via (20)):
`Δ(T, J, u, k, j) ≤ Δ₂(T)`. -/
theorem chopDiam_le_lTwoDiam (r : ℕ) (T : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (u : Fin n → ℝ) (k j : ℤ) : chopDiam r T J u k j ≤ lTwoDiam T := by
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_
  refine le_trans ?_ (le_iSup₂_of_le (f := fun s (_ : s ∈ T) ↦ ⨆ t ∈ T,
    ENNReal.ofReal (lTwoDist s t)) s hs
    (le_iSup₂_of_le (f := fun t (_ : t ∈ T) ↦ ENNReal.ofReal (lTwoDist s t)) t ht le_rfl))
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (chopDistSq_le_sum_sq r J u k j s t))

end EmpiricalProcess.BednorzLatala
