/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.GenericChaining

/-!
# The partitioning scheme: a growth condition bounds `γ₂`

Talagrand's partitioning scheme (M. Talagrand (2014), *Upper and Lower Bounds for Stochastic
Processes*, Springer, Chapter 2), in the form used for the lower half of the majorizing
measure theorem (van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*,
2nd ed., Proposition 2.2.18, p. 161, where it is cited to Talagrand (2014), Chapter 2).

Let `(T, d)` be a finite pseudo-metric space and `F` a real functional on the nonempty subsets
of `T`, monotone and nonnegative. `F` satisfies the *growth condition* with parameters
`r, c > 0`, starting index `n₀` and counts `m n` (`FunctionalGrowth F r c n₀ m`) if, for
every `n ≥ n₀`, every `a ≥ 0`, all points `s₁, …, s_{m n}` with `d(sᵢ, sₖ) > a` for `i ≠ k`
and all sets `Hᵢ ∋ sᵢ` contained in the closed balls `B(sᵢ, 2a/r)`,
`F(⋃ᵢ Hᵢ) ≥ c 2^{n/2} a + minᵢ F(Hᵢ)`.

`gammaFunctional_le_of_functionalGrowth`: if `r ≥ 4`, `m n ≥ n + 1`,
`∏_{k<n} m k ≤ e^{2ⁿ} − 1` and every distance is at most `R₀`, then
`γ₂(T, d) ≤ 4 R₀ (1 + √2 ∑_{n<n₀} 2^{n/2}) + 8√2 (2 + √2) (r/c) F(T)`.

## The construction

The partitions are built greedily (`greedyRest`, `greedyIdx`, `schemeState`). A set `C` of
the `n`-th partition carries an integer `j` and lies in a closed ball of radius `R₀ r^{-j}`.
With `R = R₀ r^{-(j+1)}` and `ρ = 2R/r`, repeatedly choose a point `x` of the remaining set
`D` maximizing `F(D ∩ B(x, ρ))` and split off `D ∩ B(x, R)`, at most `m n − 1` times; the
split pieces get the integer `j + 1`, the remainder keeps `j`. If a point `t` is in the
remainder, the centres and `t` are `R`-separated and the growth condition gives
`F(remainder ∩ B(t, ρ)) ≤ F(C) − c 2^{n/2} R` (`gain_of_mem_greedyRest`); every later set
containing `t` with integer at least `j + 2` lies in this ball. The integers increase at least
once every step from `n = |T|` on, and the sum `∑ₙ 2^{n/2} r^{-jₙ}` is bounded by a telescoping
argument (`sum_le_of_gain`).

## Deviations from the source

* The growth condition is the single-functional version (Talagrand uses a decreasing sequence
  `Fₙ`), without the localization `sᵢ ∈ B(s, ra)`, and with the gain asked only for
  `n ≥ n₀`; balls of radius `2a/r` replace Talagrand's `a/r` (the centre of a ball of the
  construction is not the point `t`, which doubles radii). The greedy step looks one scale
  ahead (`ρ = 2R/r`) instead of one level of `n` ahead.
* The bookkeeping (`sum_le_of_gain`) pairs each remainder step with the drop of `F` that
  occurs by the time the integer has increased by two, which avoids Talagrand's auxiliary
  numbers `bₙ(C)`.
* Only finite `T` is treated; the constants are explicit.
-/

namespace EmpiricalProcess
namespace PartitionScheme

open Finset
open scoped ENNReal NNReal

/-! ### The sequence lemma -/

section Sequence

/-- The geometric sum `∑_{n ≤ N} 2^{n/2} ≤ (2 + √2) 2^{N/2}`. -/
lemma sum_range_sqrt_two_pow_le (N : ℕ) :
    ∑ n ∈ range (N + 1), √2 ^ n ≤ (2 + √2) * √2 ^ N := by
  have hs : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [geom_sum_eq hs.ne' (N + 1), div_le_iff₀ (by linarith), pow_succ]
  have hp : 0 ≤ √2 ^ N := by positivity
  nlinarith [hp]

/-- **The bookkeeping lemma of the partitioning scheme.** Let `jₙ ∈ ℕ` start at `0`, increase
by `0` or `1` at each step and be unbounded, and let `Φ` be antitone and nonnegative. If at
every step `n ≥ n₀` with `j_{n+1} = jₙ` (a *remainder step*) the potential drops by
`κ 2^{n/2} R₀ r^{-jₙ}` by the time the integer has increased by two
(`Φ_k ≤ Φₙ − κ 2^{n/2} R₀ r^{-jₙ}` whenever `j_k ≥ jₙ + 2`), then for every `N`,
`∑_{n<N} 2^{n/2} R₀ r^{-jₙ} ≤ 2 R₀ (1 + √2 ∑_{n<n₀} 2^{n/2}) + 4√2 (2 + √2) Φ₀ / κ`
(`r ≥ 4`). -/
theorem sum_le_of_gain {j : ℕ → ℕ} {Φ : ℕ → ℝ} {r R₀ κ : ℝ} {n₀ : ℕ}
    (hr : 4 ≤ r) (hR₀ : 0 ≤ R₀) (hκ : 0 < κ)
    (hj0 : j 0 = 0) (hstep : ∀ n, j (n + 1) = j n ∨ j (n + 1) = j n + 1)
    (hunb : ∀ V, ∃ n, V ≤ j n) (hΦ : Antitone Φ) (hΦ0 : ∀ n, 0 ≤ Φ n)
    (hgain : ∀ n, n₀ ≤ n → j (n + 1) = j n → ∀ k, j n + 2 ≤ j k →
      κ * (√2 ^ n * (R₀ / r ^ j n)) + Φ k ≤ Φ n) (N : ℕ) :
    ∑ n ∈ range N, √2 ^ n * (R₀ / r ^ j n) ≤
      2 * R₀ * (1 + √2 * ∑ n ∈ range n₀, √2 ^ n) + 4 * √2 * (2 + √2) * Φ 0 / κ := by
  classical
  set u : ℕ → ℝ := fun n => √2 ^ n * (R₀ / r ^ j n) with hu
  have hr0 : 0 < r := by linarith
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsle : √2 ≤ 2 := by nlinarith
  have hu0 : ∀ n, 0 ≤ u n := fun n => by positivity
  have hule : ∀ n, u n ≤ √2 ^ n * R₀ := fun n => by
    have h1 : (1 : ℝ) ≤ r ^ j n := one_le_pow₀ (by linarith)
    have : R₀ / r ^ j n ≤ R₀ := div_le_self hR₀ h1
    simp only [hu]; gcongr
  -- the one-step recursion
  have hrec : ∀ n, u (n + 1) ≤ √2 / r * u n + (if j (n + 1) = j n then √2 * u n else 0) := by
    intro n
    rcases hstep n with h | h
    · simp only [h, ↓reduceIte]
      have : u (n + 1) = √2 * u n := by simp only [hu, h, pow_succ]; ring
      rw [this]
      have : 0 ≤ √2 / r * u n := by have := hu0 n; positivity
      linarith
    · have hne : j (n + 1) ≠ j n := by omega
      simp only [hne, ↓reduceIte, add_zero]
      simp only [hu, h, pow_succ]
      field_simp
      rfl
  -- the remainder sum
  set Rem : ℝ := ∑ n ∈ range N, (if j (n + 1) = j n then u n else 0) with hRem
  have hA : ∑ n ∈ range N, u n ≤ 2 * (R₀ + √2 * Rem) := by
    have h1 : ∑ n ∈ range N, u n ≤ ∑ n ∈ range (N + 1), u n :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun n _ _ => hu0 n
    have h2 : ∑ n ∈ range (N + 1), u n = u 0 + ∑ n ∈ range N, u (n + 1) := by
      rw [sum_range_succ']; ring
    have h3 : ∑ n ∈ range N, u (n + 1) ≤
        √2 / r * ∑ n ∈ range N, u n + √2 * Rem := by
      calc ∑ n ∈ range N, u (n + 1)
          ≤ ∑ n ∈ range N, (√2 / r * u n + (if j (n + 1) = j n then √2 * u n else 0)) :=
            sum_le_sum fun n _ => hrec n
        _ = √2 / r * ∑ n ∈ range N, u n + √2 * Rem := by
            rw [sum_add_distrib, mul_sum, hRem, mul_sum]
            congr 1
            refine sum_congr rfl fun n _ => ?_
            split_ifs <;> simp
    have hu00 : u 0 = R₀ := by simp [hu, hj0]
    have hθ : √2 / r ≤ 1 / 2 := by rw [div_le_iff₀ hr0]; linarith
    have hS : 0 ≤ ∑ n ∈ range N, u n := sum_nonneg fun n _ => hu0 n
    have : √2 / r * ∑ n ∈ range N, u n ≤ 1 / 2 * ∑ n ∈ range N, u n :=
      mul_le_mul_of_nonneg_right hθ hS
    linarith
  -- first-passage times
  let p : ℕ → ℕ := fun V => Nat.find (hunb V)
  have hp_spec : ∀ V, V ≤ j (p V) := fun V => Nat.find_spec (hunb V)
  have hp_min : ∀ V n, V ≤ j n → p V ≤ n := fun V n h => Nat.find_min' (hunb V) h
  set φ : ℕ → ℝ := fun V => Φ (p V) with hφ
  have hφanti : ∀ V, φ (V + 2) ≤ φ V := fun V =>
    hΦ (hp_min V _ ((Nat.le_add_right V 2).trans (hp_spec (V + 2))))
  have hp0 : p 0 = 0 := Nat.le_zero.1 (hp_min 0 0 (Nat.zero_le _))
  have hφ0 : φ 0 = Φ 0 := by simp [hφ, hp0]
  have hφ1 : φ 1 ≤ Φ 0 := hΦ (Nat.zero_le _)
  -- the gain at a remainder step
  have hstepgain : ∀ n, n₀ ≤ n → j (n + 1) = j n → κ * u n ≤ φ (j n) - φ (j n + 2) := by
    intro n hn hrem
    have h1 := hgain n hn hrem (p (j n + 2)) (hp_spec _)
    have h2 : Φ n ≤ φ (j n) := hΦ (hp_min _ _ le_rfl)
    simp only [hφ, hu] at h1 h2 ⊢
    linarith
  -- the fibre over a level
  have hfib : ∀ V, ∑ n ∈ (range N).filter (fun n => n₀ ≤ n ∧ j (n + 1) = j n ∧ j n = V), u n
      ≤ (2 + √2) * (φ V - φ (V + 2)) / κ := by
    intro V
    set S := (range N).filter (fun n => n₀ ≤ n ∧ j (n + 1) = j n ∧ j n = V) with hSdef
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, sum_empty]
      have := hφanti V
      have : 0 ≤ (2 + √2) * (φ V - φ (V + 2)) := by nlinarith
      positivity
    · set M := S.max' hS
      have hMS : M ∈ S := S.max'_mem hS
      rw [hSdef, mem_filter] at hMS
      obtain ⟨-, hM0, hMrem, hMV⟩ := hMS
      have hval : ∀ n ∈ S, u n = √2 ^ n * (R₀ / r ^ V) := by
        intro n hn
        rw [hSdef, mem_filter] at hn
        simp [hu, hn.2.2.2]
      have hsub : S ⊆ range (M + 1) := fun n hn =>
        mem_range.2 (Nat.lt_succ_of_le (S.le_max' n hn))
      have hsum : ∑ n ∈ S, u n ≤ (2 + √2) * u M := by
        rw [sum_congr rfl hval, ← sum_mul]
        have h1 : ∑ n ∈ S, √2 ^ n ≤ ∑ n ∈ range (M + 1), √2 ^ n :=
          sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
        have h2 := sum_range_sqrt_two_pow_le M
        have hpos : 0 ≤ R₀ / r ^ V := by positivity
        have : u M = √2 ^ M * (R₀ / r ^ V) := by simp [hu, hMV]
        rw [this, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h1.trans h2) hpos
      have hg := hstepgain M hM0 hMrem
      rw [hMV] at hg
      rw [le_div_iff₀ hκ]
      calc (∑ n ∈ S, u n) * κ ≤ (2 + √2) * u M * κ :=
            mul_le_mul_of_nonneg_right hsum hκ.le
        _ = (2 + √2) * (κ * u M) := by ring
        _ ≤ (2 + √2) * (φ V - φ (V + 2)) := by gcongr
  -- the remainder sum over steps `n ≥ n₀`
  have hB : Rem ≤ R₀ * ∑ n ∈ range n₀, √2 ^ n + 2 * (2 + √2) * Φ 0 / κ := by
    have hsplit : Rem = ∑ n ∈ (range N).filter (fun n => j (n + 1) = j n ∧ n < n₀), u n +
        ∑ n ∈ (range N).filter (fun n => n₀ ≤ n ∧ j (n + 1) = j n), u n := by
      rw [hRem, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases h1 : j (n + 1) = j n <;> by_cases h2 : n < n₀ <;> simp [h1, h2]
    have hsmall : ∑ n ∈ (range N).filter (fun n => j (n + 1) = j n ∧ n < n₀), u n ≤
        R₀ * ∑ n ∈ range n₀, √2 ^ n := by
      rw [mul_sum]
      calc ∑ n ∈ (range N).filter (fun n => j (n + 1) = j n ∧ n < n₀), u n
          ≤ ∑ n ∈ (range N).filter (fun n => j (n + 1) = j n ∧ n < n₀), √2 ^ n * R₀ :=
            sum_le_sum fun n _ => hule n
        _ ≤ ∑ n ∈ range n₀, √2 ^ n * R₀ := by
            refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => by positivity
            rw [mem_filter] at hn
            exact mem_range.2 hn.2.2
        _ = ∑ n ∈ range n₀, R₀ * √2 ^ n := sum_congr rfl fun n _ => mul_comm _ _
    have hbig : ∑ n ∈ (range N).filter (fun n => n₀ ≤ n ∧ j (n + 1) = j n), u n ≤
        2 * (2 + √2) * Φ 0 / κ := by
      have hjle : ∀ n, j n ≤ n := by
        intro n
        induction n with
        | zero => simp [hj0]
        | succ n ih => rcases hstep n with h | h <;> omega
      have hmaps : ∀ n ∈ (range N).filter (fun n => n₀ ≤ n ∧ j (n + 1) = j n),
          j n ∈ range N := by
        intro n hn
        rw [mem_filter, mem_range] at hn
        exact mem_range.2 ((hjle n).trans_lt hn.1)
      rw [← sum_fiberwise_of_maps_to hmaps]
      calc ∑ V ∈ range N, ∑ n ∈ ((range N).filter (fun n => n₀ ≤ n ∧ j (n + 1) = j n)).filter
              (fun n => j n = V), u n
          = ∑ V ∈ range N, ∑ n ∈ (range N).filter
              (fun n => n₀ ≤ n ∧ j (n + 1) = j n ∧ j n = V), u n := by
            refine sum_congr rfl fun V _ => ?_
            rw [filter_filter]
            simp only [and_assoc]
        _ ≤ ∑ V ∈ range N, (2 + √2) * (φ V - φ (V + 2)) / κ := sum_le_sum fun V _ => hfib V
        _ = (2 + √2) / κ * ((φ 0 - φ N) + (φ 1 - φ (N + 1))) := by
            rw [← sum_range_sub' φ N, ← sum_range_sub' (fun V => φ (V + 1)) N, ← sum_add_distrib,
              mul_sum]
            refine sum_congr rfl fun V _ => ?_
            ring
        _ ≤ (2 + √2) / κ * (2 * Φ 0) := by
            have h1 := hΦ0 (p N)
            have h2 := hΦ0 (p (N + 1))
            gcongr
            simp only [hφ] at hφ0 hφ1 ⊢
            linarith
        _ = 2 * (2 + √2) * Φ 0 / κ := by ring
    rw [hsplit]
    linarith
  calc ∑ n ∈ range N, √2 ^ n * (R₀ / r ^ j n) = ∑ n ∈ range N, u n := rfl
    _ ≤ 2 * (R₀ + √2 * Rem) := hA
    _ ≤ 2 * (R₀ + √2 * (R₀ * ∑ n ∈ range n₀, √2 ^ n + 2 * (2 + √2) * Φ 0 / κ)) := by
        gcongr
    _ = 2 * R₀ * (1 + √2 * ∑ n ∈ range n₀, √2 ^ n) + 4 * √2 * (2 + √2) * Φ 0 / κ := by ring

end Sequence

/-! ### The greedy split -/

section Greedy

variable {T : Type*} [PseudoMetricSpace T]

/-- `D ∩ B(t, ρ)`, with `B(t, ρ)` the closed ball. -/
noncomputable def greedyBall (D : Finset T) (t : T) (ρ : ℝ) : Finset T :=
  D.filter fun u => dist u t ≤ ρ

lemma mem_greedyBall {D : Finset T} {t u : T} {ρ : ℝ} : u ∈ greedyBall D t ρ ↔ u ∈ D ∧ dist u t ≤
ρ :=
  mem_filter

lemma greedyBall_subset (D : Finset T) (t : T) (ρ : ℝ) : greedyBall D t ρ ⊆ D := filter_subset _ _

lemma greedyBall_mono {D D' : Finset T} (h : D ⊆ D') (t : T) (ρ : ℝ) :
    greedyBall D t ρ ⊆ greedyBall D' t ρ := filter_subset_filter _ h

variable (F : Finset T → ℝ) (ρ R : ℝ)

lemma exists_greedyCenter {D : Finset T} (h : D.Nonempty) :
    ∃ x ∈ D, ∀ t ∈ D, F (greedyBall D t ρ) ≤ F (greedyBall D x ρ) :=
  D.exists_max_image (fun t => F (greedyBall D t ρ)) h

/-- A point `x ∈ D` maximizing `F(D ∩ B(x, ρ))`. -/
noncomputable def greedyCenter (D : Finset T) (h : D.Nonempty) : T := (exists_greedyCenter F ρ
h).choose

lemma greedyCenter_mem {D : Finset T} (h : D.Nonempty) : greedyCenter F ρ D h ∈ D :=
  (exists_greedyCenter F ρ h).choose_spec.1

lemma le_greedyCenter {D : Finset T} (h : D.Nonempty) {t : T} (ht : t ∈ D) :
    F (greedyBall D t ρ) ≤ F (greedyBall D (greedyCenter F ρ D h) ρ) :=
  (exists_greedyCenter F ρ h).choose_spec.2 t ht

/-- The piece `D ∩ B(x, R)` split off around the centre `x` (empty if `D` is). -/
noncomputable def greedyPiece (D : Finset T) : Finset T :=
  if h : D.Nonempty then greedyBall D (greedyCenter F ρ D h) R else ∅

variable [DecidableEq T]

/-- What remains of `D` after `ℓ` greedy steps. -/
noncomputable def greedyRest (D : Finset T) : ℕ → Finset T
  | 0 => D
  | ℓ + 1 => greedyRest D ℓ \ greedyPiece F ρ R (greedyRest D ℓ)

variable {F ρ R}

lemma greedyRest_zero (D : Finset T) : greedyRest F ρ R D 0 = D := rfl

lemma greedyRest_succ (D : Finset T) (ℓ : ℕ) :
    greedyRest F ρ R D (ℓ + 1) =
      greedyRest F ρ R D ℓ \ greedyPiece F ρ R (greedyRest F ρ R D ℓ) := rfl

lemma greedyRest_anti (D : Finset T) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    greedyRest F ρ R D ℓ' ⊆ greedyRest F ρ R D ℓ := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact sdiff_subset.trans ih

lemma greedyRest_subset (D : Finset T) (ℓ : ℕ) : greedyRest F ρ R D ℓ ⊆ D :=
  greedyRest_anti D (Nat.zero_le ℓ)

omit [DecidableEq T] in
lemma greedyCenter_mem_greedyPiece (hR : 0 ≤ R) {D : Finset T} (h : D.Nonempty) :
    greedyCenter F ρ D h ∈ greedyPiece F ρ R D := by
  rw [greedyPiece, dite_eq_left h, mem_greedyBall]
  exact ⟨greedyCenter_mem F ρ h, by simpa using hR⟩

lemma card_greedyRest_le (hR : 0 ≤ R) (D : Finset T) (ℓ : ℕ) :
    (greedyRest F ρ R D ℓ).card ≤ D.card - ℓ := by
  induction ℓ with
  | zero => simp [greedyRest_zero]
  | succ ℓ ih =>
    rw [greedyRest_succ]
    rcases (greedyRest F ρ R D ℓ).eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · have hlt : (greedyRest F ρ R D ℓ \ greedyPiece F ρ R (greedyRest F ρ R D ℓ)).card <
          (greedyRest F ρ R D ℓ).card := by
        refine card_lt_card ⟨sdiff_subset, fun hsub => ?_⟩
        have hc := hsub (greedyCenter_mem F ρ hne)
        rw [mem_sdiff] at hc
        exact hc.2 (greedyCenter_mem_greedyPiece hR hne)
      omega

open Classical in
/-- The index of the piece containing `t` when at most `q` greedy steps are made from `D`:
the first `ℓ < q` with `t ∉ greedyRest (ℓ + 1)`, and `q` if `t` is in the remainder. -/
noncomputable def greedyIdx (D : Finset T) (q : ℕ) (t : T) : ℕ :=
  if h : ∃ ℓ, ℓ < q ∧ t ∉ greedyRest F ρ R D (ℓ + 1) then Nat.find h else q

lemma greedyIdx_le (D : Finset T) (q : ℕ) (t : T) :
    greedyIdx (F := F) (ρ := ρ) (R := R) D q t ≤ q := by
  unfold greedyIdx
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

lemma mem_greedyRest_greedyIdx {D : Finset T} (q : ℕ) {t : T} (ht : t ∈ D) :
    t ∈ greedyRest F ρ R D (greedyIdx (F := F) (ρ := ρ) (R := R) D q t) := by
  unfold greedyIdx
  split_ifs with h
  · have hspec := (Nat.find_spec h).1
    have hmin : ∀ k < Nat.find h, ¬ (k < q ∧ t ∉ greedyRest F ρ R D (k + 1)) :=
      fun k hk => Nat.find_min h hk
    rcases hk : Nat.find h with _ | k
    · simpa [greedyRest_zero] using ht
    · have := hmin k (by omega)
      push Not at this
      exact this (by omega)
  · push Not at h
    cases q with
    | zero => simpa [greedyRest_zero] using ht
    | succ q => exact h q (Nat.lt_succ_self q)

lemma notMem_greedyRest_succ_greedyIdx {D : Finset T} {q : ℕ} {t : T}
    (hlt : greedyIdx (F := F) (ρ := ρ) (R := R) D q t < q) :
    t ∉ greedyRest F ρ R D (greedyIdx (F := F) (ρ := ρ) (R := R) D q t + 1) := by
  unfold greedyIdx at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Nat.find_spec h).2
  · exact absurd hlt (lt_irrefl _)

lemma exists_dist_greedyCenter_le {D : Finset T} {q : ℕ} {t : T} (ht : t ∈ D)
    (hlt : greedyIdx (F := F) (ρ := ρ) (R := R) D q t < q) :
    ∃ h : (greedyRest F ρ R D (greedyIdx (F := F) (ρ := ρ) (R := R) D q t)).Nonempty,
      dist t (greedyCenter F ρ (greedyRest F ρ R D (greedyIdx (F := F) (ρ := ρ) (R := R) D q t)) h)
          ≤ R := by
  have h1 := mem_greedyRest_greedyIdx (F := F) (ρ := ρ) (R := R) q ht
  have h2 := notMem_greedyRest_succ_greedyIdx hlt
  refine ⟨⟨t, h1⟩, ?_⟩
  rw [greedyRest_succ, mem_sdiff] at h2
  push Not at h2
  have h3 := h2 h1
  rw [greedyPiece, dite_eq_left ⟨t, h1⟩, mem_greedyBall] at h3
  exact h3.2

lemma greedyIdx_lt_of_notMem_greedyRest {D : Finset T} {q : ℕ} {t : T} (ht : t ∈ D)
    (hq : t ∉ greedyRest F ρ R D q) : greedyIdx (F := F) (ρ := ρ) (R := R) D q t < q := by
  rcases (greedyIdx_le (F := F) (ρ := ρ) (R := R) D q t).lt_or_eq with h | h
  · exact h
  · have := mem_greedyRest_greedyIdx (F := F) (ρ := ρ) (R := R) q ht
    rw [h] at this
    exact absurd this hq

/-- **The growth condition** (Talagrand (2014), Chapter 2, single-functional form; see
the module docstring for the deviations). For every `n ≥ n₀`, `a ≥ 0`, points
`s₁, …, s_{m n}` with `d(sᵢ, sₖ) > a` for `i ≠ k`, sets `Hᵢ ∋ sᵢ` within distance `2a/r` of
`sᵢ` and every lower bound `M ≤ F(Hᵢ)`, `F(⋃ᵢ Hᵢ) ≥ c 2^{n/2} a + M`. -/
def FunctionalGrowth (F : Finset T → ℝ) (r c : ℝ) (n₀ : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ n, n₀ ≤ n → ∀ (a : ℝ) (s : Fin (m n) → T) (H : Fin (m n) → Finset T) (M : ℝ), 0 ≤ a →
    (∀ i k, i ≠ k → a < dist (s i) (s k)) → (∀ i, s i ∈ H i) →
    (∀ i, ∀ u ∈ H i, dist u (s i) ≤ 2 * a / r) → (∀ i, M ≤ F (H i)) →
    c * √2 ^ n * a + M ≤ F (univ.biUnion H)

/-- **The gain at a remainder step.** If `t` survives `m n − 1` greedy steps from `D` (radii
`R` and `ρ = 2R/r`), the centres and `t` are `R`-separated, and the growth condition gives
`F(greedyRest ∩ B(t, ρ)) ≤ F(D) − c 2^{n/2} R`. -/
theorem gain_of_mem_greedyRest {r c : ℝ} {n₀ : ℕ} {m : ℕ → ℕ} (hr : 0 < r)
    (hmono : ∀ A B : Finset T, A.Nonempty → A ⊆ B → F A ≤ F B)
    (hG : FunctionalGrowth F r c n₀ m) {n : ℕ} (hn : n₀ ≤ n) (hm : 1 ≤ m n) (hR : 0 ≤ R)
    {D : Finset T} {t : T} (ht : t ∈ greedyRest F (2 * R / r) R D (m n - 1)) :
    c * √2 ^ n * R + F (greedyBall (greedyRest F (2 * R / r) R D (m n - 1)) t (2 * R / r)) ≤ F D :=
        by
  set ρ := 2 * R / r with hρ
  set q := m n - 1 with hq
  have hρ0 : 0 ≤ ρ := by positivity
  have hne : ∀ i, i ≤ q → (greedyRest F ρ R D i).Nonempty := fun i hi => ⟨t, greedyRest_anti D hi
      ht⟩
  let s : Fin (m n) → T := fun i =>
    if h : (i : ℕ) < q then greedyCenter F ρ (greedyRest F ρ R D i) (hne i h.le) else t
  let H : Fin (m n) → Finset T := fun i =>
    if (i : ℕ) < q then greedyBall (greedyRest F ρ R D i) (s i) ρ else greedyBall (greedyRest F ρ R
        D q) t ρ
  have hs_lt : ∀ i : Fin (m n), ∀ h : (i : ℕ) < q,
      s i = greedyCenter F ρ (greedyRest F ρ R D i) (hne i h.le) := fun i h => by simp [s, h]
  have hs_ge : ∀ i : Fin (m n), ¬ (i : ℕ) < q → s i = t := fun i h => by simp [s, h]
  have hH_lt : ∀ i : Fin (m n), (i : ℕ) < q → H i = greedyBall (greedyRest F ρ R D i) (s i) ρ :=
    fun i h => by simp [H, h]
  have hH_ge : ∀ i : Fin (m n), ¬ (i : ℕ) < q → H i = greedyBall (greedyRest F ρ R D q) t ρ :=
    fun i h => by simp [H, h]
  have hsmem : ∀ i : Fin (m n), s i ∈ greedyRest F ρ R D i := by
    intro i
    by_cases h : (i : ℕ) < q
    · rw [hs_lt i h]; exact greedyCenter_mem F ρ _
    · have : (i : ℕ) = q := by have := i.2; omega
      rw [hs_ge i h, this]; exact ht
  have hsep' : ∀ i k : Fin (m n), (i : ℕ) < k → R < dist (s k) (s i) := by
    intro i k hik
    have hiq : (i : ℕ) < q := by have := k.2; omega
    have hk : s k ∈ greedyRest F ρ R D ((i : ℕ) + 1) := greedyRest_anti D hik (hsmem k)
    rw [greedyRest_succ, mem_sdiff] at hk
    have hnot := hk.2
    rw [greedyPiece, dite_eq_left (hne i hiq.le), mem_greedyBall] at hnot
    push Not at hnot
    rw [hs_lt i hiq]
    exact hnot hk.1
  have hsep : ∀ i k : Fin (m n), i ≠ k → R < dist (s i) (s k) := by
    intro i k hik
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with h | h
    · rw [dist_comm]; exact hsep' i k h
    · exact hsep' k i h
  have hmem : ∀ i, s i ∈ H i := by
    intro i
    by_cases h : (i : ℕ) < q
    · rw [hH_lt i h, mem_greedyBall]; exact ⟨hsmem i, by simpa using hρ0⟩
    · rw [hH_ge i h, hs_ge i h, mem_greedyBall]
      refine ⟨ht, by simpa using hρ0⟩
  have hrad : ∀ i, ∀ u ∈ H i, dist u (s i) ≤ 2 * R / r := by
    intro i u hu
    by_cases h : (i : ℕ) < q
    · rw [hH_lt i h, mem_greedyBall] at hu; exact hu.2
    · rw [hH_ge i h, mem_greedyBall] at hu; rw [hs_ge i h]; exact hu.2
  have hbd : ∀ i, F (greedyBall (greedyRest F ρ R D q) t ρ) ≤ F (H i) := by
    intro i
    by_cases h : (i : ℕ) < q
    · rw [hH_lt i h, hs_lt i h]
      have hti : t ∈ greedyRest F ρ R D i := greedyRest_anti D h.le ht
      refine le_trans ?_ (le_greedyCenter F ρ (hne i h.le) hti)
      refine hmono _ _ ⟨t, mem_greedyBall.2 ⟨ht, by simpa using hρ0⟩⟩ (greedyBall_mono ?_ t ρ)
      exact greedyRest_anti D h.le
    · rw [hH_ge i h]
  have key := hG n hn R s H _ hR hsep hmem hrad hbd
  refine key.trans (hmono _ _ ?_ ?_)
  · refine ⟨t, mem_biUnion.2 ⟨⟨q, by omega⟩, mem_univ _, ?_⟩⟩
    rw [hH_ge _ (lt_irrefl _), mem_greedyBall]
    exact ⟨ht, by simpa using hρ0⟩
  · intro u hu
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hu
    by_cases h : (i : ℕ) < q
    · rw [hH_lt i h] at hi; exact greedyRest_subset D _ (greedyBall_subset _ _ _ hi)
    · rw [hH_ge i h] at hi; exact greedyRest_subset D _ (greedyBall_subset _ _ _ hi)

end Greedy

/-! ### The partitions -/

section Scheme

variable {T : Type*} [PseudoMetricSpace T] [Fintype T] [DecidableEq T]
variable (F : Finset T → ℝ) (r R₀ : ℝ) (m : ℕ → ℕ)

/-- The radius `R₀ r^{-j}` attached to the integer `j`. -/
noncomputable def schemeScale (j : ℕ) : ℝ := R₀ / r ^ j

/-- The index of the piece of `t` when the set `C` with integer `j` is split at step `n`:
`m n − 1` greedy steps with radii `R = R₀ r^{-(j+1)}` and `ρ = 2R/r`. -/
noncomputable def schemeStepIdx (n : ℕ) (C : Finset T) (j : ℕ) (t : T) : ℕ :=
  greedyIdx (F := F) (ρ := 2 * schemeScale r R₀ (j + 1) / r) (R := schemeScale r R₀ (j + 1)) C (m n
      - 1) t

/-- The set `Aₙ(t)` of the `n`-th partition containing `t`, and its integer `jₙ(t)`. -/
noncomputable def schemeState : ℕ → T → Finset T × ℕ
  | 0, _ => (univ, 0)
  | n + 1, t =>
    ((schemeState n t).1.filter fun u => schemeStepIdx F r R₀ m n (schemeState n t).1 (schemeState n
        t).2 u =
        schemeStepIdx F r R₀ m n (schemeState n t).1 (schemeState n t).2 t,
      if schemeStepIdx F r R₀ m n (schemeState n t).1 (schemeState n t).2 t < m n - 1 then
          (schemeState n t).2 + 1
      else (schemeState n t).2)

/-- The labels of the partitions, in the encoding of `gammaFunctional`. -/
noncomputable def schemeLabel : ℕ → T → ℕ
  | 0, _ => 0
  | n + 1, t => Nat.pair (schemeLabel n t)
      (schemeStepIdx F r R₀ m n (schemeState F r R₀ m n t).1 (schemeState F r R₀ m n t).2 t)

variable {F r R₀ m}

lemma schemeState_succ (n : ℕ) (t : T) : schemeState F r R₀ m (n + 1) t =
    ((schemeState F r R₀ m n t).1.filter fun u =>
        schemeStepIdx F r R₀ m n (schemeState F r R₀ m n t).1 (schemeState F r R₀ m n t).2 u =
        schemeStepIdx F r R₀ m n (schemeState F r R₀ m n t).1 (schemeState F r R₀ m n t).2 t,
      if schemeStepIdx F r R₀ m n (schemeState F r R₀ m n t).1 (schemeState F r R₀ m n t).2 t < m n
          - 1 then
        (schemeState F r R₀ m n t).2 + 1 else (schemeState F r R₀ m n t).2) := rfl

lemma mem_schemeState (n : ℕ) (t : T) : t ∈ (schemeState F r R₀ m n t).1 := by
  induction n with
  | zero => exact mem_univ t
  | succ n ih => rw [schemeState_succ]; exact mem_filter.2 ⟨ih, rfl⟩

lemma schemeState_eq_of_mem {n : ℕ} {s t : T} (h : s ∈ (schemeState F r R₀ m n t).1) :
    schemeState F r R₀ m n s = schemeState F r R₀ m n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [schemeState_succ, mem_filter] at h
    have h0 := ih h.1
    rw [schemeState_succ, schemeState_succ, h0, h.2]

lemma schemeState_succ_subset (n : ℕ) (t : T) :
    (schemeState F r R₀ m (n + 1) t).1 ⊆ (schemeState F r R₀ m n t).1 := by
  rw [schemeState_succ]; exact filter_subset _ _

lemma schemeState_anti {n n' : ℕ} (h : n ≤ n') (t : T) :
    (schemeState F r R₀ m n' t).1 ⊆ (schemeState F r R₀ m n t).1 := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact (schemeState_succ_subset _ t).trans ih

lemma schemeState_snd_succ (n : ℕ) (t : T) :
    (schemeState F r R₀ m (n + 1) t).2 = (schemeState F r R₀ m n t).2 ∨
      (schemeState F r R₀ m (n + 1) t).2 = (schemeState F r R₀ m n t).2 + 1 := by
  rw [schemeState_succ]; dsimp only; split_ifs <;> simp

lemma schemeState_snd_mono {n n' : ℕ} (h : n ≤ n') (t : T) :
    (schemeState F r R₀ m n t).2 ≤ (schemeState F r R₀ m n' t).2 := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    rcases schemeState_snd_succ (F := F) (r := r) (R₀ := R₀) (m := m) k t with h | h
    · exact h.ge
    · rw [h]; exact Nat.le_succ _

lemma schemeLabel_eq_of_succ {n : ℕ} {s t : T}
    (h : schemeLabel F r R₀ m (n + 1) s = schemeLabel F r R₀ m (n + 1) t) :
    schemeLabel F r R₀ m n s = schemeLabel F r R₀ m n t := by
  simp only [schemeLabel, Nat.pair_eq_pair] at h
  exact h.1

lemma mem_schemeState_of_schemeLabel_eq {n : ℕ} {s t : T}
    (h : schemeLabel F r R₀ m n s = schemeLabel F r R₀ m n t) : s ∈ (schemeState F r R₀ m n t).1 :=
        by
  induction n generalizing s t with
  | zero => exact mem_univ s
  | succ n ih =>
    simp only [schemeLabel, Nat.pair_eq_pair] at h
    have hs := ih h.1
    have h0 := schemeState_eq_of_mem hs
    rw [h0] at h
    rw [schemeState_succ, mem_filter]
    exact ⟨hs, h.2⟩

lemma card_image_schemeLabel_le (hm : ∀ n, 1 ≤ m n) (n : ℕ) :
    (univ.image (schemeLabel F r R₀ m n)).card ≤ ∏ k ∈ range n, m k := by
  induction n with
  | zero =>
    simp only [range_zero, prod_empty]
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_image] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    rfl
  | succ n ih =>
    have hsub : univ.image (schemeLabel F r R₀ m (n + 1)) ⊆
        ((univ.image (schemeLabel F r R₀ m n)) ×ˢ range (m n)).image fun p => Nat.pair p.1 p.2 := by
      intro x hx
      obtain ⟨t, -, rfl⟩ := mem_image.1 hx
      refine mem_image.2 ⟨(schemeLabel F r R₀ m n t,
        schemeStepIdx F r R₀ m n (schemeState F r R₀ m n t).1 (schemeState F r R₀ m n t).2 t), ?_,
            rfl⟩
      refine mem_product.2 ⟨mem_image_of_mem _ (mem_univ t), mem_range.2 ?_⟩
      have := greedyIdx_le (F := F) (ρ := 2 * schemeScale r R₀ ((schemeState F r R₀ m n t).2 + 1) /
          r)
        (R := schemeScale r R₀ ((schemeState F r R₀ m n t).2 + 1)) (schemeState F r R₀ m n t).1 (m n
            - 1) t
      have := hm n
      simp only [schemeStepIdx]
      omega
    calc (univ.image (schemeLabel F r R₀ m (n + 1))).card
        ≤ (((univ.image (schemeLabel F r R₀ m n)) ×ˢ range (m n)).image
            fun p => Nat.pair p.1 p.2).card := card_le_card hsub
      _ ≤ ((univ.image (schemeLabel F r R₀ m n)) ×ˢ range (m n)).card := card_image_le
      _ = (univ.image (schemeLabel F r R₀ m n)).card * m n := by rw [card_product, card_range]
      _ ≤ (∏ k ∈ range n, m k) * m n := Nat.mul_le_mul_right _ ih
      _ = ∏ k ∈ range (n + 1), m k := (prod_range_succ _ _).symm

lemma schemeScale_nonneg (hr : 0 < r) (hR₀ : 0 ≤ R₀) (j : ℕ) : 0 ≤ schemeScale r R₀ j := by
  unfold schemeScale; positivity

lemma schemeScale_anti (hr : 1 ≤ r) (hR₀ : 0 ≤ R₀) {j j' : ℕ} (h : j ≤ j') :
    schemeScale r R₀ j' ≤ schemeScale r R₀ j := by
  unfold schemeScale
  exact div_le_div_of_nonneg_left hR₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hr h)

lemma schemeScale_succ (j : ℕ) : schemeScale r R₀ (j + 1) = schemeScale r R₀ j / r := by
  unfold schemeScale; rw [pow_succ, div_div]

/-- Every set of the `n`-th partition with integer `j` lies in a closed ball of radius
`R₀ r^{-j}`. -/
lemma exists_dist_le_schemeScale (hR₀ : ∀ u v : T, dist u v ≤ R₀) (n : ℕ) (t : T) :
    ∃ x, ∀ u ∈ (schemeState F r R₀ m n t).1, dist u x ≤ schemeScale r R₀ (schemeState F r R₀ m n
        t).2 := by
  induction n generalizing t with
  | zero => exact ⟨t, fun u _ => by simpa [schemeState, schemeScale] using hR₀ u t⟩
  | succ n ih =>
    set C := (schemeState F r R₀ m n t).1
    set j := (schemeState F r R₀ m n t).2
    by_cases hlt : schemeStepIdx F r R₀ m n C j t < m n - 1
    · obtain ⟨hne, hd⟩ := exists_dist_greedyCenter_le (mem_schemeState (F := F) (r := r) (R₀ := R₀)
        (m := m) n t) hlt
      refine ⟨greedyCenter F (2 * schemeScale r R₀ (j + 1) / r) (greedyRest F (2 * schemeScale r R₀
          (j + 1) / r)
        (schemeScale r R₀ (j + 1)) C (schemeStepIdx F r R₀ m n C j t)) hne, fun u hu => ?_⟩
      rw [schemeState_succ, mem_filter] at hu
      have hult : schemeStepIdx F r R₀ m n C j u < m n - 1 := hu.2 ▸ hlt
      obtain ⟨hne', hd'⟩ := exists_dist_greedyCenter_le hu.1 hult
      rw [schemeState_succ]
      simp only [C, j] at hlt ⊢
      rw [ite_eq_left hlt]
      have : schemeStepIdx F r R₀ m n C j u = schemeStepIdx F r R₀ m n C j t := hu.2
      have hcen : ∀ (a b : ℕ) (ha : (greedyRest F (2 * schemeScale r R₀ (j + 1) / r)
          (schemeScale r R₀ (j + 1)) C a).Nonempty) (hb : (greedyRest F (2 * schemeScale r R₀ (j +
              1) / r)
          (schemeScale r R₀ (j + 1)) C b).Nonempty), a = b →
          greedyCenter F (2 * schemeScale r R₀ (j + 1) / r) (greedyRest F (2 * schemeScale r R₀ (j +
              1) / r)
            (schemeScale r R₀ (j + 1)) C a) ha =
          greedyCenter F (2 * schemeScale r R₀ (j + 1) / r) (greedyRest F (2 * schemeScale r R₀ (j +
              1) / r)
            (schemeScale r R₀ (j + 1)) C b) hb := by
        rintro a b ha hb rfl; rfl
      rw [hcen _ _ hne' hne this] at hd'
      exact hd'
    · obtain ⟨x, hx⟩ := ih t
      refine ⟨x, fun u hu => ?_⟩
      have hu' := schemeState_succ_subset n t hu
      rw [schemeState_succ]
      simp only [C, j] at hlt ⊢
      rw [ite_eq_right hlt]
      exact hx u hu'

/-- At a remainder step (`j_{n+1}(t) = jₙ(t)`), `t` survives all greedy steps and so does
the whole set `A_{n+1}(t)`. -/
lemma mem_greedyRest_of_snd_eq {n : ℕ} {t : T}
    (h : (schemeState F r R₀ m (n + 1) t).2 = (schemeState F r R₀ m n t).2) :
    t ∈ greedyRest F (2 * schemeScale r R₀ ((schemeState F r R₀ m n t).2 + 1) / r)
        (schemeScale r R₀ ((schemeState F r R₀ m n t).2 + 1)) (schemeState F r R₀ m n t).1 (m n - 1)
            ∧
      (schemeState F r R₀ m (n + 1) t).1 ⊆ greedyRest F (2 * schemeScale r R₀ ((schemeState F r R₀ m
          n t).2 + 1) / r)
        (schemeScale r R₀ ((schemeState F r R₀ m n t).2 + 1)) (schemeState F r R₀ m n t).1 (m n -
            1) := by
  set C := (schemeState F r R₀ m n t).1
  set j := (schemeState F r R₀ m n t).2
  have hnlt : ¬ schemeStepIdx F r R₀ m n C j t < m n - 1 := by
    intro hlt
    rw [schemeState_succ] at h
    simp only [C, j] at hlt h
    rw [ite_eq_left hlt] at h
    omega
  have hidx : schemeStepIdx F r R₀ m n C j t = m n - 1 :=
    le_antisymm (greedyIdx_le _ _ _) (not_lt.1 hnlt)
  refine ⟨?_, fun u hu => ?_⟩
  · have := mem_greedyRest_greedyIdx (F := F) (ρ := 2 * schemeScale r R₀ (j + 1) / r) (R :=
      schemeScale r R₀ (j + 1))
      (m n - 1) (mem_schemeState (F := F) (r := r) (R₀ := R₀) (m := m) n t)
    have h' : greedyIdx (F := F) (ρ := 2 * schemeScale r R₀ (j + 1) / r) (R := schemeScale r R₀ (j +
        1)) C
        (m n - 1) t = m n - 1 := hidx
    rwa [h'] at this
  · rw [schemeState_succ, mem_filter] at hu
    have := mem_greedyRest_greedyIdx (F := F) (ρ := 2 * schemeScale r R₀ (j + 1) / r) (R :=
        schemeScale r R₀ (j + 1))
      (m n - 1) hu.1
    have h' : greedyIdx (F := F) (ρ := 2 * schemeScale r R₀ (j + 1) / r) (R := schemeScale r R₀ (j +
        1)) C
        (m n - 1) u = m n - 1 := hu.2.trans hidx
    rwa [h'] at this

/-- **The gain of the scheme.** At a remainder step `n ≥ n₀`, every later set `A_k(t)` with
`j_k(t) ≥ jₙ(t) + 2` satisfies `F(A_k(t)) ≤ F(Aₙ(t)) − c 2^{n/2} R₀ r^{-(jₙ(t)+1)}`. -/
theorem gain_schemeState {c : ℝ} {n₀ : ℕ} (hr : 1 ≤ r) (hR₀ : ∀ u v : T, dist u v ≤ R₀)
    (hR₀0 : 0 ≤ R₀) (hmono : ∀ A B : Finset T, A.Nonempty → A ⊆ B → F A ≤ F B)
    (hG : FunctionalGrowth F r c n₀ m) (hm : ∀ n, 1 ≤ m n) {n : ℕ} (hn : n₀ ≤ n) {t : T}
    (h : (schemeState F r R₀ m (n + 1) t).2 = (schemeState F r R₀ m n t).2) {k : ℕ}
    (hk : (schemeState F r R₀ m n t).2 + 2 ≤ (schemeState F r R₀ m k t).2) :
    c * √2 ^ n * schemeScale r R₀ ((schemeState F r R₀ m n t).2 + 1) + F (schemeState F r R₀ m k
        t).1 ≤
      F (schemeState F r R₀ m n t).1 := by
  set C := (schemeState F r R₀ m n t).1
  set j := (schemeState F r R₀ m n t).2
  have hr0 : 0 < r := by linarith
  obtain ⟨hmem, hsub⟩ := mem_greedyRest_of_snd_eq h
  have key := gain_of_mem_greedyRest hr0 hmono hG hn (hm n) (schemeScale_nonneg hr0 hR₀0 (j + 1))
      hmem
  refine le_trans (add_le_add_right ?_ _) key
  refine hmono _ _ ⟨t, mem_schemeState k t⟩ fun u hu => mem_greedyBall.2 ⟨?_, ?_⟩
  · have hnk : n + 1 ≤ k := by
      by_contra hcon
      have := schemeState_snd_mono (F := F) (r := r) (R₀ := R₀) (m := m) (show k ≤ n by omega) t
      omega
    exact hsub (schemeState_anti hnk t hu)
  · obtain ⟨x, hx⟩ := exists_dist_le_schemeScale (F := F) (m := m) hR₀ k t
    have h1 := hx u hu
    have h2 := hx t (mem_schemeState k t)
    have h3 : schemeScale r R₀ (schemeState F r R₀ m k t).2 ≤ schemeScale r R₀ (j + 2) :=
        schemeScale_anti hr hR₀0 hk
    have h4 : 2 * schemeScale r R₀ (j + 1) / r = 2 * schemeScale r R₀ (j + 2) := by
      rw [schemeScale_succ (j + 1)]; ring
    rw [h4]
    calc dist u t ≤ dist u x + dist t x := dist_triangle_right u t x
      _ ≤ 2 * schemeScale r R₀ (j + 2) := by linarith

/-- From step `n` on with `m n − 1 ≥ |T|`, no point is in a remainder. -/
lemma snd_succ_of_card_le (hr : 0 < r) (hR₀0 : 0 ≤ R₀) {n : ℕ}
    (hn : Fintype.card T ≤ m n - 1) (t : T) :
    (schemeState F r R₀ m (n + 1) t).2 = (schemeState F r R₀ m n t).2 + 1 := by
  set C := (schemeState F r R₀ m n t).1
  set j := (schemeState F r R₀ m n t).2
  have hempty : greedyRest F (2 * schemeScale r R₀ (j + 1) / r) (schemeScale r R₀ (j + 1)) C (m n -
      1) = ∅ := by
    have h1 := card_greedyRest_le (F := F) (ρ := 2 * schemeScale r R₀ (j + 1) / r)
      (schemeScale_nonneg hr hR₀0 (j + 1)) C (m n - 1)
    have h2 : C.card ≤ Fintype.card T := card_le_univ C
    exact card_eq_zero.1 (by omega)
  have hlt : schemeStepIdx F r R₀ m n C j t < m n - 1 :=
    greedyIdx_lt_of_notMem_greedyRest (mem_schemeState n t) (by rw [hempty]; exact notMem_empty t)
  rw [schemeState_succ]
  simp only [C, j] at hlt ⊢
  rw [ite_eq_left hlt]

lemma le_snd_add_card (hr : 0 < r) (hR₀0 : 0 ≤ R₀) (hm : ∀ n, n + 1 ≤ m n) (i : ℕ) (t : T) :
    i ≤ (schemeState F r R₀ m (Fintype.card T + i) t).2 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hc : Fintype.card T ≤ m (Fintype.card T + i) - 1 := by
      have := hm (Fintype.card T + i); omega
    have := snd_succ_of_card_le (F := F) (m := m) hr hR₀0 hc t
    rw [← add_assoc, this]
    omega

/-- **The partitioning scheme** (Talagrand (2014), Chapter 2, in the form described in the
module docstring). If `F` is monotone and nonnegative on the nonempty subsets of the finite
pseudo-metric space `T`, satisfies the growth condition with `r ≥ 4`, `c > 0`, counts
`m n ≥ n + 1` with `∏_{k<n} m k ≤ e^{2ⁿ} − 1`, and all distances are at most `R₀`, then
`γ₂(T, d) ≤ 4 R₀ (1 + √2 ∑_{n<n₀} 2^{n/2}) + 8√2 (2 + √2) (r/c) F(T)`.

Non-vacuity: the hypotheses hold for `F(A) = E max_{v ∈ A} ⟨v, g⟩` on finite subsets of
Euclidean space (`r = 64`, `c = 1/8`, `n₀ = 3`, `m n = 2^{2ⁿ}`), as verified in the proof of
`MajorizingMeasureLower.gammaFunctional_le_gaussSupMean`. -/
theorem gammaFunctional_le_of_functionalGrowth {c : ℝ} {n₀ : ℕ} (hr : 4 ≤ r) (hc : 0 < c)
    (hR₀ : ∀ u v : T, dist u v ≤ R₀) (hR₀0 : 0 ≤ R₀)
    (hmono : ∀ A B : Finset T, A.Nonempty → A ⊆ B → F A ≤ F B)
    (hnn : ∀ A : Finset T, A.Nonempty → 0 ≤ F A) (hG : FunctionalGrowth F r c n₀ m)
    (hm : ∀ n, n + 1 ≤ m n)
    (hcount : ∀ n, (∏ k ∈ range n, (m k : ℝ)) ≤ Real.exp (2 ^ n) - 1) :
    gammaFunctional T 2 ≤ ENNReal.ofReal (4 * R₀ * (1 + √2 * ∑ n ∈ range n₀, √2 ^ n) +
      8 * √2 * (2 + √2) * (r / c) * F univ) := by
  have hr0 : 0 < r := by linarith
  have hm1 : ∀ n, 1 ≤ m n := fun n => (Nat.le_add_left 1 n).trans (hm n)
  unfold gammaFunctional
  refine iInf_le_of_le (schemeLabel F r R₀ m) (iInf_le_of_le (fun j s t h => schemeLabel_eq_of_succ
      h)
    (iInf_le_of_le (fun j => ?_) ?_))
  · have hrange : Set.range (schemeLabel F r R₀ m j) =
        ((univ.image (schemeLabel F r R₀ m j) : Finset ℕ) : Set ℕ) := by
      ext x; simp
    rw [hrange, Set.encard_coe_eq_coe_finsetCard]
    have h1 := card_image_schemeLabel_le (F := F) (r := r) (R₀ := R₀) hm1 j
    calc (((univ.image (schemeLabel F r R₀ m j)).card : ℕ∞) : ℝ≥0∞)
        = ((univ.image (schemeLabel F r R₀ m j)).card : ℝ≥0∞) := rfl
      _ ≤ ((∏ k ∈ range j, m k : ℕ) : ℝ≥0∞) := by exact_mod_cast h1
      _ = ENNReal.ofReal (∏ k ∈ range j, (m k : ℝ)) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      _ ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) := ENNReal.ofReal_le_ofReal (hcount j)
  · refine iSup_le fun t => ENNReal.tsum_le_of_sum_range_le fun N => ?_
    set jn : ℕ → ℕ := fun n => (schemeState F r R₀ m n t).2 with hjn
    set Φ : ℕ → ℝ := fun n => F (schemeState F r R₀ m n t).1 with hΦ
    have hterm : ∀ n, Metric.ediam {s | schemeLabel F r R₀ m n s = schemeLabel F r R₀ m n t} *
        ENNReal.ofReal (2 ^ ((n : ℝ) / 2)) ≤
        ENNReal.ofReal (2 * (√2 ^ n * (R₀ / r ^ jn n))) := by
      intro n
      obtain ⟨x, hx⟩ := exists_dist_le_schemeScale (F := F) (m := m) hR₀ n t
      have hdiam : Metric.ediam {s | schemeLabel F r R₀ m n s = schemeLabel F r R₀ m n t} ≤
          ENNReal.ofReal (2 * schemeScale r R₀ (jn n)) := by
        refine Metric.ediam_le fun a ha b hb => ?_
        have ha' := hx a (mem_schemeState_of_schemeLabel_eq ha)
        have hb' := hx b (mem_schemeState_of_schemeLabel_eq hb)
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        calc dist a b ≤ dist a x + dist b x := dist_triangle_right a b x
          _ ≤ 2 * schemeScale r R₀ (jn n) := by simp only [hjn]; linarith
      have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) = √2 ^ n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [h2]
      calc Metric.ediam {s | schemeLabel F r R₀ m n s = schemeLabel F r R₀ m n t} *
            ENNReal.ofReal (√2 ^ n)
          ≤ ENNReal.ofReal (2 * schemeScale r R₀ (jn n)) * ENNReal.ofReal (√2 ^ n) := by gcongr
        _ = ENNReal.ofReal (2 * (√2 ^ n * (R₀ / r ^ jn n))) := by
            rw [← ENNReal.ofReal_mul (by have := schemeScale_nonneg hr0 hR₀0 (jn n); positivity)]
            congr 1; unfold schemeScale; ring
    have hseq := sum_le_of_gain (j := jn) (Φ := Φ) (κ := c / r) (n₀ := n₀) hr hR₀0
      (div_pos hc hr0) rfl (fun n => schemeState_snd_succ n t)
      (fun V => ⟨Fintype.card T + V, le_snd_add_card hr0 hR₀0 hm V t⟩)
      (fun a b hab => hmono _ _ ⟨t, mem_schemeState b t⟩ (schemeState_anti hab t))
      (fun n => hnn _ ⟨t, mem_schemeState n t⟩)
      (fun n hn h k hk => by
        have := gain_schemeState (by linarith) hR₀ hR₀0 hmono hG hm1 hn h hk
        simp only [hΦ, hjn] at this ⊢
        have e : c * √2 ^ n * schemeScale r R₀ ((schemeState F r R₀ m n t).2 + 1) =
            c / r * (√2 ^ n * (R₀ / r ^ (schemeState F r R₀ m n t).2)) := by
          unfold schemeScale; rw [pow_succ]; field_simp
        linarith) N
    have hΦ0 : Φ 0 = F univ := rfl
    calc ∑ n ∈ range N, Metric.ediam {s | schemeLabel F r R₀ m n s = schemeLabel F r R₀ m n t} *
          ENNReal.ofReal (2 ^ ((n : ℝ) / 2))
        ≤ ∑ n ∈ range N, ENNReal.ofReal (2 * (√2 ^ n * (R₀ / r ^ jn n))) :=
          sum_le_sum fun n _ => hterm n
      _ = ENNReal.ofReal (∑ n ∈ range N, 2 * (√2 ^ n * (R₀ / r ^ jn n))) :=
          (ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_sum]
          rw [hΦ0] at hseq
          have e : 4 * √2 * (2 + √2) * F univ / (c / r) =
              4 * √2 * (2 + √2) * (r / c) * F univ := by field_simp
          rw [e] at hseq
          linarith

end Scheme

end PartitionScheme
end EmpiricalProcess
