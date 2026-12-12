/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaSequence
import Mathlib.Order.OrderIsoNat
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The bound (23) of Bednorz and Latała for one point

The last part of the proof of Proposition 6.2 (pp. 1192–1194) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

stated for the numbers attached to one point `t`: the integers `jₙ = jₙ(t)`, the counters
`pₙ = pₙ(t)` and the values `Fₙ = Fₙ(t) ≥ 0` of the functionals. The conditions (P2), (P6)–(P11)
of [BL14] that the proof of (23) uses are the fields of `ChopSeq`; the conclusion is
`∑_{n < N} 2ⁿ r^{−jₙ} ≤ K (r^{−j₀} + F₀)` with an explicit `K = K(r, L₁₀, L₁₁, L₁₂)`
(`ChopSeq.sum_le`).

## Main declarations

* `ChopSeq`: the conditions on `(jₙ, pₙ, Fₙ)`.
* `ChopSeq.le_supBound`: `sup_n 2ⁿ r^{−jₙ} ≤ 2 r^{−j₀} + 2 r L₁₁ F₀` (p. 1192–1193).
* `ChopSeq.sum_le`: display **(23)** for one point, through Lemma 6.1 applied twice
  (pp. 1193–1194).

Non-vacuity: `constructedSeq` (`EmpiricalProcess.Literature.BednorzLatalaProposition62`) gives
a `ChopSeq` for every point of every `T` with `b(T) < ∞`, for `r = 2^92`.

## Deviations from [BL14]

* (P11) enters in the form in which the proof of (23) uses it, combined with (P3) and (P5):
  if `m ≥ 2`, `p_m = p_{m−1} = 0`, `j_m = j_{m−1}`, `pᵢ = 0` for `m ≤ i ≤ m'`,
  `j_{m'} = j_m + 2` and `2^{m'/2} r^{−j_{m'}} ≤ 2^{(m−1)/2} r^{−j_m−1} / L₁₀`, then
  `F_{m'} + 2^{m−1} r^{−j_m−1} / L₁₁ ≤ F_{m−1}` (`dec_far`), together with its case `D = {t}`
  (`dec_single`), which the paper uses for the bound on `sup aₙ`.
* The paper's `r ≥ max(r₀, 4 L₁₀²)` with `r = 2^κ` is assumed as `r = 2^κ`, `κ ≥ 2` and
  `4 L₁₀² ≤ r`.
* The constant is explicit: `K = 16 (2 + 2 r L₁₁ + 3 (r² L₁₂ + 2 r L₁₁))`.
-/

namespace EmpiricalProcess.BednorzLatala

open Finset
open scoped ENNReal

/-- The conditions of Proposition 6.2 of [BL14] (p. 1191) on the integers `jₙ = jₙ(t)`, the
counters `pₙ = pₙ(t)` and the values `Fₙ = F(Aₙ(t), Jₙ(t), uₙ(t), kₙ(t), jₙ(t))` of one point `t`
that the proof of (23) uses. -/
structure ChopSeq (r κ : ℕ) (L₁₀ L₁₁ L₁₂ : ℝ) where
  /-- `jₙ(t)`. -/
  j : ℕ → ℤ
  /-- `pₙ(t)`. -/
  p : ℕ → ℕ
  /-- `Fₙ(t)`. -/
  F : ℕ → ℝ
  F_nonneg : ∀ m, 0 ≤ F m
  /-- `Fₙ(A) ≤ F_{n−1}(A')` (p. 1192). -/
  F_succ_le : ∀ m, F (m + 1) ≤ F m
  /-- (P2). -/
  j_le_succ : ∀ m, j m ≤ j (m + 1)
  /-- (P2). -/
  j_succ_le : ∀ m, j (m + 1) ≤ j m + 2
  /-- (P7). -/
  j_succ_of_ne : ∀ m, p m ≠ 0 → j (m + 1) = j m
  /-- (P8). -/
  p_succ_of_ne : ∀ m, p (m + 1) ≠ 0 → p (m + 1) = p m + 1
  /-- (P9). -/
  p_of_succ_eq : ∀ m, p (m + 1) = 0 → (p m = 0 ∨ p m + 1 = 2 * κ) ∧ j (m + 1) ≤ j m + 1
  /-- `pₙ ≤ 2κ − 1`. -/
  p_lt : ∀ m, p m < 2 * κ
  /-- (P1) and the start of the construction: `p₀ = p₁ = 0`, `j₁ = j₀`. -/
  p_zero : p 0 = 0
  p_one : p 1 = 0
  j_one : j 1 = j 0
  /-- (P6) and (P10). -/
  dec_of_eq_one : ∀ m, p (m + 1) = 1 →
    j (m + 1) = j m + 2 ∧ F (m + 1) + 2 ^ m * (r : ℝ) ^ (-j (m + 1) + 1) / L₁₂ ≤ F m
  /-- (P11), with (P3) and (P5), for `D = A_{m'}(t)`. -/
  dec_far : ∀ m, 2 ≤ m → p m = 0 → p (m - 1) = 0 → j m = j (m - 1) → ∀ m', m ≤ m' →
    (∀ i, m ≤ i → i ≤ m' → p i = 0) → j m' = j m + 2 →
    √2 ^ m' * (r : ℝ) ^ (-j m') ≤ √2 ^ (m - 1) * (r : ℝ) ^ (-j m - 1) / L₁₀ →
    F m' + 2 ^ (m - 1) * (r : ℝ) ^ (-j m - 1) / L₁₁ ≤ F (m - 1)
  /-- (P11) for `D = {t}`. -/
  dec_single : ∀ m, 2 ≤ m → p m = 0 → p (m - 1) = 0 → j m = j (m - 1) →
    2 ^ (m - 1) * (r : ℝ) ^ (-j m - 1) / L₁₁ ≤ F (m - 1)

namespace ChopSeq

variable {r κ : ℕ} {L₁₀ L₁₁ L₁₂ : ℝ} (S : ChopSeq r κ L₁₀ L₁₁ L₁₂)

/-- `aₙ = 2ⁿ r^{−jₙ}`. -/
noncomputable def a (n : ℕ) : ℝ := 2 ^ n * (r : ℝ) ^ (-S.j n)

section Basic

variable (hr : 1 ≤ r)
include hr

theorem a_pos (n : ℕ) : 0 < S.a n := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  unfold a; positivity

omit hr in
theorem a_succ_of_eq {n : ℕ} (h : S.j (n + 1) = S.j n) : S.a (n + 1) = 2 * S.a n := by
  unfold a; rw [h, pow_succ]; ring

theorem a_succ_le_of_lt {n : ℕ} (h : S.j n < S.j (n + 1)) :
    S.a (n + 1) * r ≤ 2 * S.a n := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold a
  have e : (r : ℝ) ^ (-S.j (n + 1)) * r ≤ (r : ℝ) ^ (-S.j n) := by
    rw [← zpow_add_one₀ hr0.ne']
    exact zpow_le_zpow_right₀ hr1 (by omega)
  rw [pow_succ]
  nlinarith [pow_pos (two_pos (α := ℝ)) n]

omit hr in
theorem j_mono : Monotone S.j := monotone_nat_of_le_succ S.j_le_succ

omit hr in
theorem F_anti : Antitone S.F := antitone_nat_of_succ_le S.F_succ_le

end Basic

theorem p_eq_one_of_jump {n : ℕ} (h : S.j n + 2 ≤ S.j (n + 1)) : S.p (n + 1) = 1 := by
  by_cases h0 : S.p (n + 1) = 0
  · have := (S.p_of_succ_eq n h0).2; omega
  · have h1 := S.p_succ_of_ne n h0
    by_cases hn : S.p n = 0
    · omega
    · have := S.j_succ_of_ne n hn; omega

theorem p_succ_eq_zero_of_step {n : ℕ} (h : S.j (n + 1) = S.j n + 1) : S.p (n + 1) = 0 := by
  by_contra h0
  have h1 := S.p_succ_of_ne n h0
  by_cases hn : S.p n = 0
  · have := (S.dec_of_eq_one n (by omega)).1; omega
  · have := S.j_succ_of_ne n hn; omega

theorem p_eq_zero_of_lt {n : ℕ} (h : S.j n < S.j (n + 1)) : S.p n = 0 := by
  by_contra h0
  have := S.j_succ_of_ne n h0
  omega

/-- A counter `pₙ = c ≥ 1` started `c − 1` steps earlier with `p = 1` (P8), after a jump of
`j` by `2` (P6), and `j` has not changed since (P7). -/
theorem back_block : ∀ c n, S.p n = c + 1 →
    c < n ∧ S.p (n - c) = 1 ∧ S.p (n - c - 1) = 0 ∧ S.j (n - c) = S.j (n - c - 1) + 2 ∧
      ∀ i, n - c ≤ i → i ≤ n → S.j i = S.j n := by
  intro c
  induction c with
  | zero =>
    intro n hn
    have hn0 : n ≠ 0 := by rintro rfl; rw [S.p_zero] at hn; omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := S.p_succ_of_ne m (by omega)
    have h2 := (S.dec_of_eq_one m (by omega)).1
    refine ⟨by omega, by simpa using hn, by simp; omega, by simpa using h2, fun i hi hi' ↦ ?_⟩
    have : i = m + 1 := by omega
    rw [this]
  | succ c ih =>
    intro n hn
    have hn0 : n ≠ 0 := by rintro rfl; rw [S.p_zero] at hn; omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := S.p_succ_of_ne m (by omega)
    obtain ⟨hc, hp1, hp0, hj, hjc⟩ := ih m (by omega)
    have hjm : S.j (m + 1) = S.j m := S.j_succ_of_ne m (by omega)
    refine ⟨by omega, by rwa [show m + 1 - (c + 1) = m - c by omega],
      by rwa [show m + 1 - (c + 1) - 1 = m - c - 1 by omega],
      by rwa [show m + 1 - (c + 1) = m - c by omega], fun i hi hi' ↦ ?_⟩
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · rw [hjc i (by omega) (by omega), hjm]
    · rw [show i = m + 1 by omega]

/-- A positive counter returns to `0` with the same `j` (P7, P8 and `pₙ < 2κ`). -/
theorem forward_block : ∀ d n, S.p n ≠ 0 → 2 * κ - S.p n = d →
    ∃ n', n < n' ∧ S.p n' = 0 ∧ S.j n' = S.j n := by
  intro d
  induction d with
  | zero => intro n hn hd; have := S.p_lt n; omega
  | succ d ih =>
    intro n hn hd
    have hj := S.j_succ_of_ne n hn
    by_cases h0 : S.p (n + 1) = 0
    · exact ⟨n + 1, by omega, h0, hj⟩
    · have h1 := S.p_succ_of_ne n h0
      obtain ⟨n', hn', hp, hj'⟩ := ih (n + 1) h0 (by omega)
      exact ⟨n', by omega, hp, hj'.trans hj⟩

/-- `r = 2^κ` gives `2^{2κ} r^{−j} = r · r^{−j+1}`. -/
theorem two_pow_two_mul_zpow (hrk : (r : ℝ) = 2 ^ κ) (hr : 1 ≤ r) (j : ℤ) :
    (2 : ℝ) ^ (2 * κ) * (r : ℝ) ^ (-j) = r * (r : ℝ) ^ (-j + 1) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [pow_mul', ← hrk, zpow_add_one₀ hr0.ne']
  ring

section Sup

variable (hr : 1 ≤ r) (hrk : (r : ℝ) = 2 ^ κ) (hκ : 1 ≤ κ) (hL₁₁ : 0 < L₁₁)
include hr hrk hκ hL₁₁

/-- The bound on `sup aₙ` (pp. 1192–1193): `aₙ ≤ 2 r^{−j₀} + 2 r L₁₁ F₀`. -/
theorem le_supBound (n : ℕ) : S.a n ≤ 2 * (r : ℝ) ^ (-S.j 0) + 2 * r * L₁₁ * S.F 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set M := 2 * (r : ℝ) ^ (-S.j 0) + 2 * r * L₁₁ * S.F 0 with hM
  have hF0 : 0 ≤ S.F 0 := S.F_nonneg 0
  have hz0 : 0 ≤ (r : ℝ) ^ (-S.j 0) := (zpow_pos hr0 _).le
  have hrL : 0 ≤ 2 * r * L₁₁ * S.F 0 := by positivity
  -- indices with `p = 0`
  have key : ∀ n, S.p n = 0 → S.a n ≤ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hpn
      rcases Nat.lt_or_ge n 2 with hn | hn
      · rcases n with _ | _ | n
        · simp only [a, pow_zero, one_mul]; linarith
        · simp only [a, zero_add, pow_one, S.j_one]; linarith
        · omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hpm, hjm⟩ := S.p_of_succ_eq m hpn
      rcases (S.j_le_succ m).lt_or_eq with hlt | heq
      · have := S.a_succ_le_of_lt hr hlt
        have h2 := ih m (by omega) (S.p_eq_zero_of_lt hlt)
        have ha := S.a_pos hr m
        have ha' := S.a_pos hr (m + 1)
        have : S.a (m + 1) ≤ S.a m := by
          have h4 : (2 : ℝ) ≤ r := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) hκ
              _ = r := hrk.symm
          nlinarith
        linarith
      · rcases hpm with hpm | hpm
        · have h := S.dec_single (m + 1) hn hpn (by simpa using hpm) (by simpa using heq.symm)
          simp only [Nat.add_sub_cancel] at h
          have hFm : S.F m ≤ S.F 0 := S.F_anti (Nat.zero_le m)
          have e : S.a (m + 1) = 2 * r * (2 ^ m * (r : ℝ) ^ (-S.j (m + 1) - 1)) := by
            unfold a
            rw [zpow_sub_one₀ hr0.ne', pow_succ]
            field_simp
          rw [div_le_iff₀ hL₁₁] at h
          have : S.a (m + 1) ≤ 2 * r * L₁₁ * S.F m := by
            rw [e]; nlinarith
          have : 2 * r * L₁₁ * S.F m ≤ 2 * r * L₁₁ * S.F 0 :=
            mul_le_mul_of_nonneg_left hFm (by positivity)
          linarith
        · obtain ⟨hc, hp1, hp0, hj2, hjc⟩ := S.back_block (2 * κ - 2) m (by omega)
          set n0 := m - (2 * κ - 2) - 1 with hn0
          have hlt : n0 < m + 1 := by omega
          have h := ih n0 hlt hp0
          have hjn : S.j (m + 1) = S.j n0 + 2 := by
            rw [heq.symm, ← hjc (m - (2 * κ - 2)) le_rfl (by omega), hj2]
          have e : S.a (m + 1) = S.a n0 := by
            unfold a
            have hm : m + 1 = n0 + 2 * κ := by omega
            rw [hjn, hm, pow_add, pow_mul', ← hrk, neg_add, zpow_add₀ hr0.ne']
            have : (r : ℝ) ^ (-(2 : ℤ)) = ((r : ℝ) ^ 2)⁻¹ := by
              rw [zpow_neg, zpow_ofNat]
            rw [this]
            field_simp
          rw [e]; exact h
  by_cases hpn : S.p n = 0
  · exact key n hpn
  · obtain ⟨n', hn', hp, hj⟩ := S.forward_block _ n hpn rfl
    have h := key n' hp
    have : S.a n ≤ S.a n' := by
      unfold a
      rw [hj]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn'.le)
        (zpow_pos hr0 _).le
    linarith

theorem bddAbove_a : BddAbove (Set.range S.a) :=
  ⟨_, by rintro _ ⟨n, rfl⟩; exact S.le_supBound hr hrk hκ hL₁₁ n⟩

/-- `j` increases infinitely often. -/
theorem jump_infinite : {n | S.j n < S.j (n + 1)}.Infinite := by
  intro hfin
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨N0, hN0⟩ := hfin.bddAbove
  have hconst : ∀ k, S.j (N0 + 1 + k) = S.j (N0 + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have : ¬ S.j (N0 + 1 + k) < S.j (N0 + 1 + k + 1) := fun h ↦ by
        have := hN0 h; omega
      have := S.j_le_succ (N0 + 1 + k)
      rw [← add_assoc]; omega
  set M := 2 * (r : ℝ) ^ (-S.j 0) + 2 * r * L₁₁ * S.F 0
  have ha := S.a_pos hr (N0 + 1)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / S.a (N0 + 1)) (one_lt_two (α := ℝ))
  have h1 := S.le_supBound hr hrk hκ hL₁₁ (N0 + 1 + k)
  have e : S.a (N0 + 1 + k) = 2 ^ k * S.a (N0 + 1) := by
    unfold a; rw [hconst k, pow_add]; ring
  have hk' := (div_lt_iff₀ ha).1 hk
  linarith

end Sup

theorem le_mul_sub_of_add_div_le {x y z L : ℝ} (hL : 0 < L) (h : y + x / L ≤ z) :
    x ≤ L * (z - y) := by
  have := (div_le_iff₀ hL).1 (by linarith : x / L ≤ z - y)
  linarith

/-- The jump indices `V₁ = {n : jₙ < j_{n+1}}` of the proof of (23) ([BL14], p. 1193). -/
def jumps : Set ℕ := {n | S.j n < S.j (n + 1)}

/-- A run of steps of `j` by at most `1` starting from `p = 0` keeps `p = 0` (P6, P8). -/
theorem p_zero_run {a b : ℕ} (ha : S.p a = 0)
    (h : ∀ i, a < i → i ≤ b → S.j i ≤ S.j (i - 1) + 1) :
    ∀ i, a ≤ i → i ≤ b → S.p i = 0 := by
  intro i hai hib
  induction i, hai using Nat.le_induction with
  | base => exact ha
  | succ i hai ih =>
    by_contra h0
    have h1 := S.p_succ_of_ne i h0
    rw [ih (by omega)] at h1
    have h2 := (S.dec_of_eq_one i h1).1
    have h3 := h (i + 1) (by omega) hib
    simp only [Nat.add_sub_cancel] at h3
    omega

section Enum

variable (e : ℕ ≃o S.jumps)

theorem enum_mem (q : ℕ) : (e q : ℕ) ∈ S.jumps := (e q).2

theorem enum_lt {q q' : ℕ} (h : q < q') : (e q : ℕ) < e q' := e.strictMono h

/-- The next jump after `e q` is `e (q + 1)`. -/
theorem enum_succ_le {q x : ℕ} (hx : x ∈ S.jumps) (h : (e q : ℕ) < x) : (e (q + 1) : ℕ) ≤ x := by
  obtain ⟨q', hq'⟩ := e.surjective ⟨x, hx⟩
  have h1 : e q < e q' := by rw [hq']; exact h
  have h2 : q < q' := e.lt_iff_lt.1 h1
  have h3 : e (q + 1) ≤ e q' := e.le_iff_le.2 h2
  rw [hq'] at h3
  exact h3

/-- `j` is constant between consecutive jumps. -/
theorem j_between (q : ℕ) : ∀ x, (e q : ℕ) < x → x ≤ e (q + 1) → S.j x = S.j (e q + 1) := by
  intro x hx hx'
  induction x, (show (e q : ℕ) + 1 ≤ x by omega) using Nat.le_induction with
  | base => rfl
  | succ x hx1 ih =>
    rw [← ih (by omega) (by omega)]
    by_contra hne
    have hlt : S.j x < S.j (x + 1) := lt_of_le_of_ne (S.j_le_succ x) (Ne.symm hne)
    have := S.enum_succ_le e (q := q) hlt (by omega)
    omega

theorem one_le_enum (q : ℕ) : 1 ≤ (e q : ℕ) := by
  by_contra h
  have h0 : (e q : ℕ) = 0 := by omega
  have h := S.enum_mem e q
  change S.j (e q : ℕ) < S.j ((e q : ℕ) + 1) at h
  rw [h0, zero_add, S.j_one] at h
  exact lt_irrefl _ h

end Enum

section Cases

variable (hr : 1 ≤ r)
include hr

/-- Case 1 of [BL14], p. 1193: a jump of `j` by `2` after `n` gives
`aₙ ≤ r L₁₂ (Fₙ − F_{n+1})` (by (P10)). -/
theorem a_le_of_jump_two (hL₁₂ : 0 < L₁₂) {n : ℕ} (hd : S.j (n + 1) = S.j n + 2) :
    S.a n ≤ r * L₁₂ * (S.F n - S.F (n + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hp1 := S.p_eq_one_of_jump (n := n) (by omega)
  have h := le_mul_sub_of_add_div_le hL₁₂ (S.dec_of_eq_one n hp1).2
  rw [hd] at h
  have e1 : S.a n = r * (2 ^ n * (r : ℝ) ^ (-(S.j n + 2) + 1)) := by
    unfold a
    rw [show -(S.j n + 2) + 1 = -S.j n - 1 by ring, zpow_sub_one₀ hr0.ne']
    field_simp
  rw [e1, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hr0.le

/-- Case 2 of [BL14], p. 1193: if `j` steps by `1` after `n`, stays constant up to `n₁` and
jumps by `2` after `n₁`, then `aₙ ≤ r² L₁₂ (F_{n₁} − F_{n₁+1})`. -/
theorem a_le_of_next_jump_two (hL₁₂ : 0 < L₁₂) {n n₁ : ℕ} (h : n ≤ n₁)
    (hj : S.j n₁ = S.j n + 1) (hd : S.j (n₁ + 1) = S.j n₁ + 2) :
    S.a n ≤ r ^ 2 * L₁₂ * (S.F n₁ - S.F (n₁ + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := S.a_le_of_jump_two hr hL₁₂ hd
  have e1 : S.a n ≤ r * S.a n₁ := by
    unfold a
    rw [hj, neg_add, zpow_add₀ hr0.ne', zpow_neg_one]
    have : (2 : ℝ) ^ n ≤ 2 ^ n₁ := pow_le_pow_right₀ (by norm_num) h
    have hz := zpow_pos hr0 (-S.j n)
    calc (2 : ℝ) ^ n * (r : ℝ) ^ (-S.j n) ≤ 2 ^ n₁ * (r : ℝ) ^ (-S.j n) :=
          mul_le_mul_of_nonneg_right this hz.le
      _ = r * (2 ^ n₁ * ((r : ℝ) ^ (-S.j n) * (r : ℝ)⁻¹)) := by field_simp
  calc S.a n ≤ r * S.a n₁ := e1
    _ ≤ r * (r * L₁₂ * (S.F n₁ - S.F (n₁ + 1))) := mul_le_mul_of_nonneg_left h1 hr0.le
    _ = r ^ 2 * L₁₂ * (S.F n₁ - S.F (n₁ + 1)) := by ring

/-- Case 3 of [BL14], p. 1193: if the counter ends at `n − 1` (`p_{n−1} = 2κ − 1`), the jump by
`2` that started it is at `m₀ = n − 2κ`, `j` is constant on `[m₀ + 1, n]`, and
`aₙ ≤ r L₁₂ (F_{m₀} − F_{m₀+1})`. -/
theorem a_le_of_counter (hrk : (r : ℝ) = 2 ^ κ) (hL₁₂ : 0 < L₁₂) {n : ℕ} (hn : 1 ≤ n)
    (hpk : S.p (n - 1) + 1 = 2 * κ) (hjprev : S.j (n - 1) = S.j n) :
    ∃ m₀, m₀ + 1 ≤ n ∧ (∀ i, m₀ + 1 ≤ i → i ≤ n → S.j i = S.j n) ∧
      S.a n ≤ r * L₁₂ * (S.F m₀ - S.F (m₀ + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨hc, hp1, hp0, hj2, hjc⟩ := S.back_block (2 * κ - 2) (n - 1) (by omega)
  set m₀ := n - 1 - (2 * κ - 2) - 1 with hm₀
  have hm₀' : n - 1 - (2 * κ - 2) = m₀ + 1 := by omega
  rw [hm₀'] at hp1 hjc
  have hjc' : ∀ i, m₀ + 1 ≤ i → i ≤ n → S.j i = S.j n := by
    intro i h1 h2
    rcases Nat.lt_or_ge i n with h | h
    · rw [hjc i h1 (by omega), hjprev]
    · rw [show i = n by omega]
  refine ⟨m₀, by omega, hjc', ?_⟩
  have h := le_mul_sub_of_add_div_le hL₁₂ (S.dec_of_eq_one m₀ hp1).2
  rw [hjc' (m₀ + 1) le_rfl (by omega)] at h
  have hnm : n = m₀ + 2 * κ := by omega
  have e1 : S.a n = r * (2 ^ m₀ * (r : ℝ) ^ (-S.j n + 1)) := by
    unfold a
    rw [hnm, pow_add, mul_assoc, ← hnm, two_pow_two_mul_zpow hrk hr]
    ring
  rw [e1, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hr0.le

/-- The diameter condition in case 4 of [BL14], p. 1194: if `n₁ ≤ n + κ` and `4 L₁₀² ≤ r = 2^κ`,
then `2^{(n₁+1)/2} r^{−j−2} ≤ 2^{(n−1)/2} r^{−j−1} / L₁₀`. -/
theorem diam_cond (hrk : (r : ℝ) = 2 ^ κ) (hL₁₀ : 0 < L₁₀) (hL : 4 * L₁₀ ^ 2 ≤ r) {n n₁ : ℕ}
    (hn : 1 ≤ n) (hgap : n₁ ≤ n + κ) (j : ℤ) :
    √2 ^ (n₁ + 1) * (r : ℝ) ^ (-(j + 2)) ≤ √2 ^ (n - 1) * (r : ℝ) ^ (-j - 1) / L₁₀ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set s := √2 ^ κ with hs
  have hs2 : s * s = r := by
    rw [hs, ← mul_pow, Real.mul_self_sqrt (by norm_num), hrk]
  have hs0 : 0 ≤ s := by positivity
  have hsL : 2 * L₁₀ ≤ s := by
    by_contra h
    push Not at h
    have := mul_self_lt_mul_self hs0 h
    nlinarith
  have hpow : √2 ^ (n₁ + 1) ≤ √2 ^ (n - 1) * 2 * s := by
    calc √2 ^ (n₁ + 1) ≤ √2 ^ (n - 1 + 2 + κ) :=
          pow_le_pow_right₀ Real.one_lt_sqrt_two.le (by omega)
      _ = √2 ^ (n - 1) * 2 * s := by
          rw [pow_add, pow_add, Real.sq_sqrt (by norm_num)]
  set z := (r : ℝ) ^ (-j - 1) with hz
  have hz' : (r : ℝ) ^ (-(j + 2)) = z / r := by
    rw [hz, show -(j + 2) = -j - 1 - 1 by ring, zpow_sub_one₀ hr0.ne']; ring
  have hz0 : 0 < z := zpow_pos hr0 _
  have hq0 : 0 ≤ √2 ^ (n - 1) := by positivity
  rw [hz', le_div_iff₀ hL₁₀, ← hs2]
  have hsr : 0 < s := by nlinarith
  have key : √2 ^ (n₁ + 1) * L₁₀ ≤ √2 ^ (n - 1) * (s * s) := by
    calc √2 ^ (n₁ + 1) * L₁₀ ≤ √2 ^ (n - 1) * 2 * s * L₁₀ :=
          mul_le_mul_of_nonneg_right hpow hL₁₀.le
      _ = √2 ^ (n - 1) * s * (2 * L₁₀) := by ring
      _ ≤ √2 ^ (n - 1) * s * s := mul_le_mul_of_nonneg_left hsL (by positivity)
      _ = √2 ^ (n - 1) * (s * s) := by ring
  calc √2 ^ (n₁ + 1) * (z / (s * s)) * L₁₀ = √2 ^ (n₁ + 1) * L₁₀ * (z / (s * s)) := by ring
    _ ≤ √2 ^ (n - 1) * (s * s) * (z / (s * s)) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = √2 ^ (n - 1) * z := by field_simp

/-- In case 4 of [BL14], p. 1194, the dominance `a_{n₁} < 2 aₙ` with `j_{n₁} = jₙ + 1` forces
`n₁ ≤ n + κ`. -/
theorem gap_le (hrk : (r : ℝ) = 2 ^ κ) {n n₁ : ℕ} (hj : S.j n₁ = S.j n + 1)
    (hnext : S.a n₁ < 2 * S.a n) : n₁ ≤ n + κ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold a at hnext
  rw [hj] at hnext
  set z := (r : ℝ) ^ (-S.j n) with hz
  have hz0 : 0 < z := zpow_pos hr0 _
  have e1 : (r : ℝ) ^ (-(S.j n + 1)) = z / r := by
    rw [hz, neg_add, zpow_add₀ hr0.ne', zpow_neg_one]; ring
  rw [e1, mul_div_assoc', div_lt_iff₀ hr0] at hnext
  rw [hrk] at hnext
  have h' : (2 : ℝ) ^ n₁ * z < 2 ^ (n + 1 + κ) * z := by
    rw [pow_add, pow_add, pow_one]; linarith
  have := lt_of_mul_lt_mul_right h' hz0.le
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  omega

/-- Case 4 of [BL14], p. 1194, by (P11): `aₙ ≤ 2 r L₁₁ (F_{n−1} − F_{n₁+1})`. -/
theorem a_le_of_far (hrk : (r : ℝ) = 2 ^ κ) (hL₁₀ : 0 < L₁₀) (hL₁₁ : 0 < L₁₁)
    (hL : 4 * L₁₀ ^ 2 ≤ r) {n n₁ : ℕ} (hn : 2 ≤ n) (hnn : n ≤ n₁) (hgap : n₁ ≤ n + κ)
    (hpn : S.p n = 0) (hp0 : S.p (n - 1) = 0) (hjprev : S.j n = S.j (n - 1))
    (hzero : ∀ i, n ≤ i → i ≤ n₁ + 1 → S.p i = 0) (hj : S.j (n₁ + 1) = S.j n + 2) :
    S.a n ≤ 2 * r * L₁₁ * (S.F (n - 1) - S.F (n₁ + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hdiam := diam_cond hr hrk hL₁₀ hL (n := n) (n₁ := n₁) (by omega) hgap (S.j n)
  rw [← hj] at hdiam
  have h := le_mul_sub_of_add_div_le hL₁₁
    (S.dec_far n hn hpn hp0 hjprev (n₁ + 1) (by omega) hzero hj hdiam)
  have e1 : S.a n = 2 * r * (2 ^ (n - 1) * (r : ℝ) ^ (-S.j n - 1)) := by
    unfold a
    rw [zpow_sub_one₀ hr0.ne']
    have : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; field_simp
  rw [e1]
  have h2 : (0 : ℝ) ≤ 2 * r := by positivity
  calc 2 * r * (2 ^ (n - 1) * (r : ℝ) ^ (-S.j n - 1)) ≤
      2 * r * (L₁₁ * (S.F (n - 1) - S.F (n₁ + 1))) := mul_le_mul_of_nonneg_left h h2
    _ = 2 * r * L₁₁ * (S.F (n - 1) - S.F (n₁ + 1)) := by ring

variable (hrk : (r : ℝ) = 2 ^ κ) (hκ : 2 ≤ κ) (hL₁₀ : 0 < L₁₀) (hL₁₁ : 0 < L₁₁)
  (hL₁₂ : 0 < L₁₂) (hL : 4 * L₁₀ ^ 2 ≤ r)
include hrk hκ hL₁₀ hL₁₁ hL₁₂ hL

/-- The four cases of the proof of (23) ([BL14], pp. 1193–1194): if the jump `n = n_{q+1}` is
dominant among its neighbours, `a_{n_q} < 2 aₙ` and `a_{n_{q+2}} < 2 aₙ`, then
`aₙ ≤ (r² L₁₂ + 2 r L₁₁) (F_{n_q} − F_{n_{q+3}})`. -/
theorem a_le_of_dominant (e : ℕ ≃o S.jumps) (q : ℕ) (hprev : S.a (e q) < 2 * S.a (e (q + 1)))
    (hnext : S.a (e (q + 2)) < 2 * S.a (e (q + 1))) :
    S.a (e (q + 1)) ≤ (r ^ 2 * L₁₂ + 2 * r * L₁₁) * (S.F (e q) - S.F (e (q + 3))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr4 : (4 : ℝ) ≤ r := by
    rw [hrk]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  set n₀ := (e q : ℕ) with hn₀
  set n := (e (q + 1) : ℕ) with hn
  set n₁ := (e (q + 2) : ℕ) with hn₁
  set n₂ := (e (q + 3) : ℕ) with hn₂
  have h01 : n₀ < n := S.enum_lt e (by omega)
  have h12 : n < n₁ := S.enum_lt e (by omega)
  have h23 : n₁ < n₂ := S.enum_lt e (by omega)
  have hjn : S.j n < S.j (n + 1) := S.enum_mem e (q + 1)
  have hjn₁ : S.j n₁ < S.j (n₁ + 1) := S.enum_mem e (q + 2)
  have hbetween : ∀ x, n < x → x ≤ n₁ → S.j x = S.j (n + 1) := S.j_between e (q + 1)
  have hD : 0 ≤ S.F n₀ - S.F n₂ := by linarith [S.F_anti (show n₀ ≤ n₂ by omega)]
  have hn1 : 1 ≤ n₀ := S.one_le_enum e q
  have hK1 : (r : ℝ) * L₁₂ ≤ r ^ 2 * L₁₂ + 2 * r * L₁₁ := by
    have hrr : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hrr hL₁₂.le
    have := mul_pos hr0 hL₁₁
    linarith
  have hK2 : (r : ℝ) ^ 2 * L₁₂ ≤ r ^ 2 * L₁₂ + 2 * r * L₁₁ := by
    have := mul_pos hr0 hL₁₁; linarith
  have hK3 : 2 * (r : ℝ) * L₁₁ ≤ r ^ 2 * L₁₂ + 2 * r * L₁₁ := by
    have := mul_pos (pow_pos hr0 2) hL₁₂; linarith
  -- `F` differences along `n₀ ≤ x ≤ y ≤ n₂`
  have hFsub : ∀ x y, n₀ ≤ x → x ≤ y → y ≤ n₂ → S.F x - S.F y ≤ S.F n₀ - S.F n₂ := by
    intro x y h1 h2 h3
    linarith [S.F_anti h1, S.F_anti h3]
  have hFnn : ∀ x y, x ≤ y → 0 ≤ S.F x - S.F y := fun x y h ↦ by linarith [S.F_anti h]
  -- (i) `j_{n−1} = jₙ`
  have hjprev : S.j (n - 1) = S.j n := by
    by_contra hne
    have hlt : S.j (n - 1) < S.j (n - 1 + 1) := by
      rw [show n - 1 + 1 = n by omega]
      exact lt_of_le_of_ne (by simpa [show n - 1 + 1 = n by omega] using S.j_le_succ (n - 1)) hne
    have hle : n₀ = n - 1 := by
      by_contra hne'
      have := S.enum_succ_le e (q := q) hlt (by omega)
      omega
    have h1 := S.a_succ_le_of_lt hr hlt
    rw [show n - 1 + 1 = n by omega, ← hle] at h1
    have hpos := S.a_pos hr n
    nlinarith
  have hpn : S.p n = 0 := S.p_eq_zero_of_lt hjn
  have hP9 := (S.p_of_succ_eq (n - 1) (by rwa [show n - 1 + 1 = n by omega])).1
  rcases (show S.j (n + 1) = S.j n + 1 ∨ S.j (n + 1) = S.j n + 2 by
    have := S.j_succ_le n; omega) with hd | hd
  swap
  · -- case 1
    have h := S.a_le_of_jump_two hr hL₁₂ hd
    have := hFsub n (n + 1) h01.le (by omega) (by omega)
    have := hFnn n (n + 1) (by omega)
    calc S.a n ≤ r * L₁₂ * (S.F n - S.F (n + 1)) := h
      _ ≤ (r ^ 2 * L₁₂ + 2 * r * L₁₁) * (S.F n₀ - S.F n₂) := by nlinarith
  rcases hP9 with hp0 | hpk
  swap
  · -- case 3
    obtain ⟨m₀, hm₀n, hjc, h⟩ := S.a_le_of_counter hr hrk hL₁₂ (by omega) hpk hjprev
    have hm₀le : n₀ ≤ m₀ := by
      by_contra hlt
      have hn₀j := S.enum_mem e q
      have h1 := hjc n₀ (by omega) (by omega)
      have h2 := hjc (n₀ + 1) (by omega) (by omega)
      change S.j n₀ < S.j (n₀ + 1) at hn₀j
      omega
    have := hFsub m₀ (m₀ + 1) hm₀le (by omega) (by omega)
    have := hFnn m₀ (m₀ + 1) (by omega)
    calc S.a n ≤ r * L₁₂ * (S.F m₀ - S.F (m₀ + 1)) := h
      _ ≤ (r ^ 2 * L₁₂ + 2 * r * L₁₁) * (S.F n₀ - S.F n₂) := by nlinarith
  have hjn₁' : S.j n₁ = S.j n + 1 := by
    rw [hbetween n₁ h12 le_rfl, hd]
  rcases (show S.j (n₁ + 1) = S.j n₁ + 1 ∨ S.j (n₁ + 1) = S.j n₁ + 2 by
    have := S.j_succ_le n₁; omega) with hd' | hd'
  swap
  · -- case 2
    have h := S.a_le_of_next_jump_two hr hL₁₂ h12.le hjn₁' hd'
    have := hFsub n₁ (n₁ + 1) (by omega) (by omega) (by omega)
    have := hFnn n₁ (n₁ + 1) (by omega)
    calc S.a n ≤ r ^ 2 * L₁₂ * (S.F n₁ - S.F (n₁ + 1)) := h
      _ ≤ (r ^ 2 * L₁₂ + 2 * r * L₁₁) * (S.F n₀ - S.F n₂) := by nlinarith
  -- case 4
  have hgap := S.gap_le hr hrk hjn₁' hnext
  have hzero : ∀ i, n ≤ i → i ≤ n₁ + 1 → S.p i = 0 := by
    refine S.p_zero_run hpn fun i hi hi' ↦ ?_
    rcases Nat.lt_or_ge i (n₁ + 1) with h | h
    · rw [hbetween i (by omega) (by omega)]
      rcases Nat.lt_or_ge (n + 1) i with h' | h'
      · rw [hbetween (i - 1) (by omega) (by omega)]; omega
      · rw [show i - 1 = n by omega, hd]
    · rw [show i = n₁ + 1 by omega, Nat.add_sub_cancel, hd']
  have h := S.a_le_of_far hr hrk hL₁₀ hL₁₁ hL (by omega) h12.le hgap hpn hp0 hjprev.symm hzero
    (by rw [hd', hjn₁']; ring)
  have := hFsub (n - 1) (n₁ + 1) (by omega) (by omega) (by omega)
  have := hFnn (n - 1) (n₁ + 1) (by omega)
  calc S.a n ≤ 2 * r * L₁₁ * (S.F (n - 1) - S.F (n₁ + 1)) := h
    _ ≤ (r ^ 2 * L₁₂ + 2 * r * L₁₁) * (S.F n₀ - S.F n₂) := by nlinarith

end Cases

section Sum

variable (hr : 1 ≤ r) (hrk : (r : ℝ) = 2 ^ κ) (hκ : 2 ≤ κ) (hL₁₀ : 0 < L₁₀) (hL₁₁ : 0 < L₁₁)
  (hL₁₂ : 0 < L₁₂) (hL : 4 * L₁₀ ^ 2 ≤ r)
include hr hrk hκ hL₁₀ hL₁₁ hL₁₂ hL

omit hL₁₀ hL₁₂ hL in
/-- Lemma 6.1 of [BL14] applied to `aₙ`: its dominant indices are jumps of `j`, so
`∑ₙ aₙ ≤ 4 ∑_{n ∈ V₁} aₙ` (p. 1193). -/
theorem tsum_le_tsum_jumps :
    ∑' m, ENNReal.ofReal (S.a m) ≤ ENNReal.ofReal 4 * ∑' x : S.jumps, ENNReal.ofReal (S.a x) := by
  have hκ1 : 1 ≤ κ := by omega
  have ha0 : ∀ m, 0 ≤ S.a m := fun m ↦ (S.a_pos hr m).le
  have h4 : (2 : ℝ) * (1 - 2⁻¹)⁻¹ = 4 := by norm_num
  have h1 := tsum_ofReal_le_of_dominant one_lt_two ha0 (S.bddAbove_a hr hrk hκ1 hL₁₁)
  rw [h4] at h1
  have hsub : dominantIndices 2 S.a ⊆ S.jumps := by
    intro m hm
    have h := hm (m + 1) (by omega)
    have hd : Nat.dist (m + 1) m = 1 := by simp [Nat.dist]
    rw [hd, pow_one] at h
    by_contra hj
    have heq : S.j (m + 1) = S.j m := le_antisymm (not_lt.1 hj) (S.j_le_succ m)
    rw [S.a_succ_of_eq heq] at h
    linarith
  exact h1.trans (by gcongr; exact ENNReal.tsum_mono_subtype (fun m ↦ ENNReal.ofReal (S.a m)) hsub)

/-- The bound on a dominant jump `n_q = e q` ([BL14], pp. 1192–1194): `a_{n_0} ≤ sup a` and, for
`q ≥ 1`, the four cases. -/
theorem ofReal_a_enum_le (e : ℕ ≃o S.jumps) (q : ℕ)
    (hq : q ∈ dominantIndices 2 (fun q ↦ S.a (e q))) :
    ENNReal.ofReal (S.a (e q)) ≤ if q = 0 then
      ENNReal.ofReal (2 * (r : ℝ) ^ (-S.j 0) + 2 * r * L₁₁ * S.F 0)
      else ENNReal.ofReal ((r ^ 2 * L₁₂ + 2 * r * L₁₁) *
        (S.F (e (q - 1)) - S.F (e (q + 2)))) := by
  have hκ1 : 1 ≤ κ := by omega
  rcases q with _ | q
  · simp only [ite_true]
    exact ENNReal.ofReal_le_ofReal (S.le_supBound hr hrk hκ1 hL₁₁ _)
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      show q + 1 + 2 = q + 3 by ring]
    have hprev : S.a (e q) < S.a (e (q + 1)) * 2 ^ Nat.dist q (q + 1) := hq q (by omega)
    have hnext : S.a (e (q + 2)) < S.a (e (q + 1)) * 2 ^ Nat.dist (q + 2) (q + 1) :=
      hq (q + 2) (by omega)
    have d1 : Nat.dist q (q + 1) = 1 := by simp [Nat.dist]
    have d2 : Nat.dist (q + 2) (q + 1) = 1 := by simp [Nat.dist]
    rw [d1, pow_one] at hprev
    rw [d2, pow_one] at hnext
    exact ENNReal.ofReal_le_ofReal (S.a_le_of_dominant hr hrk hκ hL₁₀ hL₁₁ hL₁₂ hL e q
      (by linarith) (by linarith))

/-- Lemma 6.1 of [BL14] applied to the jumps `n_q = e q` and the four cases (pp. 1193–1194). -/
theorem tsum_jumps_le (e : ℕ ≃o S.jumps) :
    ∑' x : S.jumps, ENNReal.ofReal (S.a x) ≤
      ENNReal.ofReal 4 * (ENNReal.ofReal (2 * (r : ℝ) ^ (-S.j 0) + 2 * r * L₁₁ * S.F 0) +
        ∑' q, ENNReal.ofReal ((r ^ 2 * L₁₂ + 2 * r * L₁₁) * (S.F (e q) - S.F (e (q + 3))))) := by
  have hκ1 : 1 ≤ κ := by omega
  have h3 : ∑' x : S.jumps, ENNReal.ofReal (S.a x) = ∑' q, ENNReal.ofReal (S.a (e q)) :=
    (e.toEquiv.tsum_eq (fun x : S.jumps ↦ ENNReal.ofReal (S.a x))).symm
  have hb0 : ∀ q, 0 ≤ S.a (e q) := fun q ↦ (S.a_pos hr _).le
  have hbb : BddAbove (Set.range fun q ↦ S.a (e q)) :=
    ⟨_, by rintro _ ⟨q, rfl⟩; exact S.le_supBound hr hrk hκ1 hL₁₁ _⟩
  have h5 := tsum_ofReal_le_of_dominant one_lt_two hb0 hbb
  have h4 : (2 : ℝ) * (1 - 2⁻¹)⁻¹ = 4 := by norm_num
  rw [h4] at h5
  rw [h3]
  refine h5.trans (mul_le_mul_right ?_ _)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ≥0∞, c = fun q ↦ if q = 0 then
      ENNReal.ofReal (2 * (r : ℝ) ^ (-S.j 0) + 2 * r * L₁₁ * S.F 0)
      else ENNReal.ofReal ((r ^ 2 * L₁₂ + 2 * r * L₁₁) * (S.F (e (q - 1)) - S.F (e (q + 2)))) :=
    ⟨_, rfl⟩
  have h6 : ∀ q : dominantIndices 2 (fun q ↦ S.a (e q)), ENNReal.ofReal (S.a (e q)) ≤ c q := by
    intro q
    rw [hc]
    exact S.ofReal_a_enum_le hr hrk hκ hL₁₀ hL₁₁ hL₁₂ hL e q.1 q.2
  refine (ENNReal.tsum_le_tsum h6).trans
    ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective c).trans (le_of_eq ?_))
  rw [tsum_eq_zero_add' ENNReal.summable, hc]
  simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    show ∀ q : ℕ, q + 1 + 2 = q + 3 from fun q ↦ by ring]

omit hr hrk hκ hL₁₀ hL₁₁ hL₁₂ hL in
/-- The telescoping sum of [BL14], p. 1194: `∑_q (F_{n_q} − F_{n_{q+3}}) ≤ 3 F₀`. -/
theorem tsum_telescope_le (e : ℕ ≃o S.jumps) {K : ℝ} (hK : 0 ≤ K) :
    ∑' q, ENNReal.ofReal (K * (S.F (e q) - S.F (e (q + 3)))) ≤
      ENNReal.ofReal K * (3 * ENNReal.ofReal (S.F 0)) := by
  have hG0 : ∀ i, 0 ≤ S.F (e i) - S.F (e (i + 1)) := fun i ↦ by
    linarith [S.F_anti (S.enum_lt e (Nat.lt_succ_self i)).le]
  have hGsum : ∑' i, ENNReal.ofReal (S.F (e i) - S.F (e (i + 1))) ≤
      ENNReal.ofReal (S.F 0) := by
    refine ENNReal.tsum_le_of_sum_range_le fun Q ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hG0 i]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_range_sub' (fun i ↦ S.F (e i)) Q]
    linarith [S.F_anti (Nat.zero_le (e 0 : ℕ)), S.F_nonneg (e Q)]
  have h9 : ∀ q, ENNReal.ofReal (K * (S.F (e q) - S.F (e (q + 3)))) =
      ENNReal.ofReal K * (ENNReal.ofReal (S.F (e q) - S.F (e (q + 1))) +
        ENNReal.ofReal (S.F (e (q + 1)) - S.F (e (q + 1 + 1))) +
        ENNReal.ofReal (S.F (e (q + 2)) - S.F (e (q + 2 + 1)))) := by
    intro q
    have h01 := add_nonneg (hG0 q) (hG0 (q + 1))
    rw [← ENNReal.ofReal_add (hG0 _) (hG0 _), ← ENNReal.ofReal_add h01 (hG0 _),
      ← ENNReal.ofReal_mul hK]
    congr 1
    ring_nf
  have hshift : ∀ k, ∑' q, ENNReal.ofReal (S.F (e (q + k)) - S.F (e (q + k + 1))) ≤
      ENNReal.ofReal (S.F 0) := fun k ↦
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective k)
      (fun i ↦ ENNReal.ofReal (S.F (e i) - S.F (e (i + 1))))).trans hGsum
  simp_rw [h9]
  rw [ENNReal.tsum_mul_left]
  gcongr
  rw [ENNReal.tsum_add, ENNReal.tsum_add]
  have e0 := hshift 0
  have e1 := hshift 1
  have e2 := hshift 2
  simp only [add_zero] at e0
  calc _ ≤ ENNReal.ofReal (S.F 0) + ENNReal.ofReal (S.F 0) + ENNReal.ofReal (S.F 0) :=
        add_le_add (add_le_add e0 e1) e2
    _ = 3 * ENNReal.ofReal (S.F 0) := by ring

/-- The proof of (23) of [BL14] (pp. 1192–1194) in `ℝ≥0∞`. -/
theorem tsum_a_le :
    ∑' m, ENNReal.ofReal (S.a m) ≤
      ENNReal.ofReal 16 * (ENNReal.ofReal (2 * (r : ℝ) ^ (-S.j 0) + 2 * r * L₁₁ * S.F 0) +
        ENNReal.ofReal (r ^ 2 * L₁₂ + 2 * r * L₁₁) * (3 * ENNReal.ofReal (S.F 0))) := by
  have hκ1 : 1 ≤ κ := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hinf := S.jump_infinite hr hrk hκ1 hL₁₁
  have : Infinite S.jumps := hinf.to_subtype
  have hK : (0 : ℝ) ≤ r ^ 2 * L₁₂ + 2 * r * L₁₁ := by positivity
  have h1 := S.tsum_le_tsum_jumps hr hrk hκ hL₁₁
  have h2 := S.tsum_jumps_le hr hrk hκ hL₁₀ hL₁₁ hL₁₂ hL (Nat.Subtype.orderIsoOfNat S.jumps)
  have h3 := S.tsum_telescope_le (Nat.Subtype.orderIsoOfNat S.jumps) hK
  calc _ ≤ _ := h1
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal 4 * (ENNReal.ofReal (2 * (r : ℝ) ^ (-S.j 0) +
          2 * r * L₁₁ * S.F 0) + ENNReal.ofReal (r ^ 2 * L₁₂ + 2 * r * L₁₁) *
          (3 * ENNReal.ofReal (S.F 0)))) := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- Display **(23)** of [BL14] (p. 1191) for one point, from the conditions `ChopSeq` and
`r = 2^κ ≥ 4 L₁₀²`, `κ ≥ 2`: for every `N`,
`∑_{n < N} 2ⁿ r^{−jₙ} ≤ K (r^{−j₀} + F₀)` with
`K = 16 (2 + 2 r L₁₁ + 3 (r² L₁₂ + 2 r L₁₁))`. -/
theorem sum_le (N : ℕ) :
    ∑ m ∈ range N, 2 ^ m * (r : ℝ) ^ (-S.j m) ≤
      16 * (2 + 2 * r * L₁₁ + 3 * (r ^ 2 * L₁₂ + 2 * r * L₁₁)) *
        ((r : ℝ) ^ (-S.j 0) + S.F 0) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hF0 := S.F_nonneg 0
  have hz := zpow_pos hr0 (-S.j 0)
  have hK : 0 ≤ (r : ℝ) ^ 2 * L₁₂ + 2 * r * L₁₁ := by positivity
  have ht := S.tsum_a_le hr hrk hκ hL₁₀ hL₁₁ hL₁₂ hL
  have hsum : ENNReal.ofReal (∑ m ∈ range N, S.a m) ≤ ∑' m, ENNReal.ofReal (S.a m) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ (S.a_pos hr m).le]
    exact ENNReal.sum_le_tsum _
  set M := 2 * (r : ℝ) ^ (-S.j 0) + 2 * r * L₁₁ * S.F 0 with hM
  set K := (r : ℝ) ^ 2 * L₁₂ + 2 * r * L₁₁ with hKdef
  have hM0 : 0 ≤ M := by positivity
  have hKF : 0 ≤ K * (3 * S.F 0) := by positivity
  have hR : ENNReal.ofReal 16 * (ENNReal.ofReal M + ENNReal.ofReal K * (3 * ENNReal.ofReal (S.F 0)))
      = ENNReal.ofReal (16 * (M + K * (3 * S.F 0))) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_add hM0 hKF,
      ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [ENNReal.ofReal_ofNat]
  rw [hR] at ht
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hsum.trans ht)
  have hL₁₁r : 0 ≤ 2 * (r : ℝ) * L₁₁ := by positivity
  calc ∑ m ∈ range N, 2 ^ m * (r : ℝ) ^ (-S.j m) = ∑ m ∈ range N, S.a m := rfl
    _ ≤ _ := h
    _ ≤ _ := by nlinarith

end Sum

end ChopSeq

end EmpiricalProcess.BednorzLatala
