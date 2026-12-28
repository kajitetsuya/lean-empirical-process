/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SelectorProcess.Cover

/-!
# Park and Pham (2024), Theorem 3.1 for the full family of multisets

J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a consequence on
positive empirical processes*, Ann. of Math. (2) 199 (2024), 1293–1321, Theorem 3.1, p. 1308.

Let `Ω` be a finite set with probability weights `μ`, let `N ≥ 1`, let `Λ` be a finite collection
of nonnegative weight functions on `Ω`, and let `E = E sup_{λ ∈ Λ} ∑_{j ≤ N} λ(Y_j)` for
`Y_1, …, Y_N` i.i.d. `μ`. Theorem 3.1 asserts that the family (34) of *all* multisets `S` over `Ω`
(of any size) with `sup_{λ ∈ Λ} ∑_x S(x) λ(x) ≥ L E` has a cover `G` (every member of the family
contains a member of `G`) of cost `∑_{g ∈ G} ∏_x (e N μ(x))^{g(x)} / g(x)! ≤ 1/2` (display (35)).

## Main results

* `MultisetFamilyCoverBound L`: Theorem 3.1 with constant `L` for the full family (34).
* `multisetFamilyCoverBound_2048`: it holds with `L = 2048`.
* `multisetSelectorCoverBound_of_multisetFamilyCoverBound`: it implies the restricted form
  `MultisetSelectorCoverBound L` (the family (34) cut down to the multisets of samples of size `N`)
  used for Theorem 1.3.
* `isMultisetSmall_of_le_multisetSup`: every *finite* family of multisets whose suprema are at
  least `2048 E` has a cover of cost at most `1/2`.

## Method

The family (34) is infinite, but it is determined by a finite part. With
`B = max_{λ ∈ Λ, λ(x) > 0} ⌈L E / λ(x)⌉`, the truncation `x ↦ min(S(x), B)` of a member `S` of the
family is again a member (`le_multisetSup_truncate`): for a `λ` attaining the supremum at `S`,
either some coordinate with `λ(x) > 0` is truncated, and then that coordinate alone contributes
`B λ(x) ≥ L E`, or no such coordinate is truncated and the sum for `λ` is unchanged. So the finitely
many members with all multiplicities at most `B` form a finite subfamily that every member of
(34) contains a member of, and a cover of this subfamily covers (34). No well-quasi-order argument
(Dickson's lemma) is needed. The finite subfamily is small by the argument of the restricted form:
the multiset Key Lemma of Bednorz, Martynek and Meller (arXiv:2212.14636v3, 2026, Section 5),
applied at sample size `384 N`, and subadditivity of the mean in the sample size.

## Deviations

* As in the restricted form, the hypothesis `E > 0` is added; without it the statement fails (the
  zero multiset is then in the family and every cover costs at least `1`).
* `Λ` is finite and `G` is finite (Theorem 3.1 allows any collection `Λ` of nonnegative sequences;
  the finite form is what Section 3.2 uses).
-/

open Finset

namespace EmpiricalProcess.SelectorProcess

open scoped NNReal

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ### Finite families with large suprema are small -/

omit [DecidableEq Ω] in
lemma sum_mul_le_multisetSup {Λ : Finset (Ω → ℝ≥0)} {l : Ω → ℝ≥0} (hl : l ∈ Λ) (s : Ω → ℕ) :
    ∑ x, (s x : ℝ) * (l x : ℝ) ≤ (multisetSup Λ s : ℝ) := by
  have h := le_sup (f := fun l : Ω → ℝ≥0 => ∑ x, (s x : ℝ≥0) * l x) hl
  have h' : ((∑ x, (s x : ℝ≥0) * l x : ℝ≥0) : ℝ) ≤ (multisetSup Λ s : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'

/-- **The core of Theorem 3.1** (Park–Pham 2024, p. 1308): a finite family `F` of multisets over
`Ω`, all of whose suprema `sup_{λ ∈ Λ} ∑_x r(x) λ(x)` are at least `2048 E`, has a cover of cost
at most `1/2` for the cost `∏_x (e N μ(x))^{g(x)} / g(x)!`. The members of `F` may have any size.
The proof is that of Bednorz–Martynek–Meller (2026, Section 5, Theorems 5.9 and 5.11): the
multiset Key Lemma at sample size `384 N` and subadditivity of the mean in the sample size. It is
the argument of `multisetSelectorCoverBound_2048`, generalized from the family of large samples of
size `N` to any finite family with large suprema. -/
theorem isMultisetSmall_of_le_multisetSup {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) {N : ℕ} (hN : 0 < N) {Λ : Finset (Ω → ℝ≥0)}
    (hE : 0 < sampleSupMean μ N Λ) {F : Finset (Ω → ℕ)}
    (hF : ∀ r ∈ F, 2048 * sampleSupMean μ N Λ ≤ (multisetSup Λ r : ℝ)) :
    IsMultisetSmall (Real.exp 1 * N) μ F := by
  classical
  set E := sampleSupMean μ N Λ with hEdef
  set a : ℝ := Real.exp 1 * N with ha
  by_contra hsmall
  have hΛ : Λ.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    simp [hEdef, sampleSupMean, sampleSup] at hE
  have hτ : ∀ r : Ω → ℕ, ∃ l ∈ Λ, multisetSup Λ r = ∑ x, (r x : ℝ≥0) * l x :=
    fun r => exists_mem_eq_sup Λ hΛ _
  choose τ hτmem hτeq using hτ
  set ρ : (Ω → ℕ) → Ω → ℝ := fun r x => (τ r x : ℝ) / (multisetSup Λ r : ℝ) with hρ
  have hτreal : ∀ r, (multisetSup Λ r : ℝ) = ∑ x, (r x : ℝ) * (τ r x : ℝ) := by
    intro r
    rw [hτeq r]
    push_cast
    rfl
  have hρ0 : ∀ r ∈ F, ∀ x, 0 ≤ ρ r x := fun r _ x => div_nonneg (τ r x).2 (multisetSup Λ r).2
  have hρ1 : ∀ r ∈ F, ∑ x, (r x : ℝ) * ρ r x = 1 := by
    intro r hr
    have hpos : (0 : ℝ) < multisetSup Λ r := by linarith [hF r hr]
    simp only [hρ, mul_div_assoc', ← sum_div, ← hτreal]
    exact div_self hpos.ne'
  set Φ : (Ω → ℕ) → ℝ := fun s => (multisetSup Λ s : ℝ) / (2048 * E) with hΦ
  have hΦ0 : ∀ s, 0 ≤ Φ s := fun s => div_nonneg (multisetSup Λ s).2 (by positivity)
  have hΦ1 : ∀ s, ¬ IsBadMultiset F ρ s → 1 / 2 ≤ Φ s := by
    intro s hs
    unfold IsBadMultiset at hs
    push Not at hs
    obtain ⟨r, hr, hge⟩ := hs
    have hpos : (0 : ℝ) < multisetSup Λ r := by linarith [hF r hr]
    have h1 : ∑ x, ((min (r x) (s x) : ℕ) : ℝ) * ρ r x ≤
        (multisetSup Λ s : ℝ) / multisetSup Λ r := by
      simp only [hρ, mul_div_assoc', ← sum_div]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      calc ∑ x, ((min (r x) (s x) : ℕ) : ℝ) * (τ r x : ℝ) ≤ ∑ x, (s x : ℝ) * (τ r x : ℝ) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast min_le_right _ _) (τ r x).2
        _ ≤ multisetSup Λ s := sum_mul_le_multisetSup (hτmem r) s
    have h2 : (multisetSup Λ r : ℝ) / 2 ≤ multisetSup Λ s := by
      have := hge.trans h1
      rw [le_div_iff₀ hpos] at this
      linarith
    simp only [hΦ]
    rw [le_div_iff₀ (by positivity)]
    linarith [hF r hr]
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hma : 128 * a ≤ ((384 * N : ℕ) : ℝ) := by
    rw [ha]; push_cast; nlinarith
  have hq := quarter_le_sum_multinomialWeight_mul hμ0 hμ1 (by positivity) hsmall hρ0 hρ1
    (by positivity : 0 < 384 * N) hma hΦ0 hΦ1
  rw [← sum_prod_mul_sampleCount μ (384 * N) Φ] at hq
  have hmean : ∑ y : Fin (384 * N) → Ω, (∏ j, μ (y j)) * Φ (sampleCount y) =
      sampleSupMean μ (384 * N) Λ / (2048 * E) := by
    rw [sampleSupMean, sum_div]
    refine sum_congr rfl fun y _ => ?_
    simp only [hΦ, sampleSup_eq_multisetSup]
    ring
  rw [hmean] at hq
  have hsub := sampleSupMean_mul_le hμ0 hμ1 384 N Λ
  rw [le_div_iff₀ (by positivity)] at hq
  push_cast at hsub
  nlinarith

/-! ### Truncation -/

omit [DecidableEq Ω] in
/-- The truncation level `max_{λ ∈ Λ, x} ⌈t / λ(x)⌉₊` (terms with `λ(x) = 0` contribute `0`). -/
noncomputable def truncLevel (Λ : Finset (Ω → ℝ≥0)) (t : ℝ) : ℕ :=
  (Λ ×ˢ (univ : Finset Ω)).sup fun p => ⌈t / (p.1 p.2 : ℝ)⌉₊

omit [DecidableEq Ω] in
/-- Truncating a multiset at `truncLevel Λ t` keeps its supremum at least `t`. -/
theorem le_multisetSup_truncate (Λ : Finset (Ω → ℝ≥0)) {t : ℝ} {s : Ω → ℕ}
    (h : t ≤ (multisetSup Λ s : ℝ)) :
    t ≤ (multisetSup Λ (fun x => min (s x) (truncLevel Λ t)) : ℝ) := by
  classical
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ
  · simp [multisetSup] at h ⊢
    exact h
  obtain ⟨l, hl, hls⟩ := exists_mem_eq_sup Λ hΛ fun l => ∑ x, (s x : ℝ≥0) * l x
  have hls' : (multisetSup Λ s : ℝ) = ∑ x, (s x : ℝ) * (l x : ℝ) := by
    rw [multisetSup, hls]; push_cast; rfl
  set B := truncLevel Λ t
  refine le_trans ?_ (sum_mul_le_multisetSup hl _)
  by_cases hx : ∃ x, l x ≠ 0 ∧ B ≤ s x
  · obtain ⟨x, hlx, hBx⟩ := hx
    have hlx' : (0 : ℝ) < l x := by
      have : (0 : ℝ≥0) < l x := pos_iff_ne_zero.2 hlx
      exact_mod_cast this
    have hB : t / (l x : ℝ) ≤ B := by
      refine (Nat.le_ceil _).trans ?_
      have hmem : (l, x) ∈ Λ ×ˢ (univ : Finset Ω) := mem_product.2 ⟨hl, mem_univ x⟩
      have := le_sup (f := fun p : (Ω → ℝ≥0) × Ω => ⌈t / (p.1 p.2 : ℝ)⌉₊) hmem
      exact_mod_cast this
    have hmin : min (s x) B = B := min_eq_right hBx
    calc t ≤ (B : ℝ) * (l x : ℝ) := by rwa [div_le_iff₀ hlx'] at hB
      _ = ((min (s x) B : ℕ) : ℝ) * (l x : ℝ) := by rw [hmin]
      _ ≤ ∑ y, ((min (s y) B : ℕ) : ℝ) * (l y : ℝ) :=
          single_le_sum (f := fun y => ((min (s y) B : ℕ) : ℝ) * (l y : ℝ))
            (fun y _ => mul_nonneg (Nat.cast_nonneg _) (l y).2) (mem_univ x)
  · push Not at hx
    rw [hls'] at h
    refine h.trans (le_of_eq (sum_congr rfl fun y _ => ?_))
    by_cases hly : l y = 0
    · simp [hly]
    · rw [min_eq_left (hx y hly).le]

/-! ### Theorem 3.1 for the full family -/

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308) for the full family (34), with constant `L`, as a
predicate. For probability weights `μ` on a finite set `Ω`, `N ≥ 1` and a finite collection `Λ` of
nonnegative weight functions with `E = E sup_{λ ∈ Λ} ∑_{j ≤ N} λ(Y_j) > 0` (`Y_1, …, Y_N` i.i.d.
`μ`), there is a finite family `G` of multisets such that every multiset `s : Ω → ℕ`, of any size,
with `sup_{λ ∈ Λ} ∑_x s(x) λ(x) ≥ L E` contains a member of `G`, and
`∑_{g ∈ G} ∏_x (e N μ(x))^{g(x)} / g(x)! ≤ 1/2` (display (35)).

Deviations: `E > 0` is assumed (without it the statement fails: the zero multiset is then in the
family and every cover costs at least `1`); `Λ` is finite; `G` is finite (stronger). -/
def MultisetFamilyCoverBound (L : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
    ∀ N : ℕ, 0 < N → ∀ Λ : Finset (Ω → ℝ≥0), 0 < sampleSupMean μ N Λ →
      ∃ G : Finset (Ω → ℕ),
        (∀ s : Ω → ℕ, L * sampleSupMean μ N Λ ≤ (multisetSup Λ s : ℝ) → ∃ g ∈ G, g ≤ s) ∧
        ∑ g ∈ G, multisetCost (Real.exp 1 * N) μ g ≤ 1 / 2

/-- **Theorem 3.1** of Park–Pham (2024, p. 1308) for the full family (34) of multisets, with
`L = 2048`. The members of (34) whose multiplicities are at most `truncLevel Λ (2048 E)` form a
finite subfamily, small by `isMultisetSmall_of_le_multisetSup`; by `le_multisetSup_truncate`
every member of (34) contains its truncation, which lies in the subfamily. -/
theorem multisetFamilyCoverBound_2048 : MultisetFamilyCoverBound 2048 := by
  intro Ω _ _ μ hμ0 hμ1 N hN Λ hE
  classical
  set t := 2048 * sampleSupMean μ N Λ
  set B := truncLevel Λ t
  set F := (Fintype.piFinset fun _ : Ω => range (B + 1)).filter
    fun s => t ≤ (multisetSup Λ s : ℝ)
  obtain ⟨G, hG, hc⟩ := isMultisetSmall_of_le_multisetSup hμ0 hμ1 hN hE (F := F)
    fun r hr => (mem_filter.1 hr).2
  refine ⟨G, fun s hs => ?_, hc⟩
  have hmem : (fun x => min (s x) B) ∈ F := by
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, le_multisetSup_truncate Λ hs⟩
    exact mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
  obtain ⟨g, hg, hle⟩ := hG _ hmem
  exact ⟨g, hg, fun x => (hle x).trans (min_le_left _ _)⟩

/-- The full-family form of Theorem 3.1 implies the restricted form `MultisetSelectorCoverBound`
(the family (34) cut down to the multisets of samples of size `N`), with the same constant. -/
theorem multisetSelectorCoverBound_of_multisetFamilyCoverBound {L : ℝ}
    (h : MultisetFamilyCoverBound L) : MultisetSelectorCoverBound L := by
  intro Ω _ _ μ hμ0 hμ1 N hN Λ hE
  obtain ⟨G, hG, hc⟩ := h Ω μ hμ0 hμ1 N hN Λ hE
  refine ⟨G, fun y hy => ?_, hc⟩
  rw [sampleSup_eq_multisetSup] at hy
  obtain ⟨g, hg, hle⟩ := hG _ hy
  exact ⟨g, hg, fun x => hle x⟩

theorem exists_multisetFamilyCoverBound : ∃ L : ℝ, 0 < L ∧ MultisetFamilyCoverBound L :=
  ⟨2048, by norm_num, multisetFamilyCoverBound_2048⟩

/-! ### Non-vacuity -/

section Examples

/-- The weights `μ(true) = 1/4096`, `μ(false) = 4095/4096` on `Bool`. -/
private noncomputable def fullExWeight : Bool → ℝ :=
  fun b => if b then 1 / 4096 else 4095 / 4096

/-- The single weight function `λ = 1_{true}` on `Bool`. -/
private noncomputable def fullExLambda : Finset (Bool → ℝ≥0) := {fun b => if b then 1 else 0}

private lemma sampleSupMean_fullEx : sampleSupMean fullExWeight 1 fullExLambda = 1 / 4096 := by
  unfold sampleSupMean sampleSup fullExLambda fullExWeight
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp

/-- Non-vacuity of `multisetFamilyCoverBound_2048`: for `Ω = Bool`, `μ(true) = 1/4096`, `N = 1`
and `Λ = {1_{true}}`, the mean is `1/4096 > 0`, and the multiset with multiplicities `5` at
`true` and `7` at `false`, of size `12 > N`, lies in the family (34) (its supremum `5` exceeds
`2048/4096`), so it contains a member of the cover. -/
theorem multisetFamilyCover_example :
    0 < sampleSupMean fullExWeight 1 fullExLambda ∧
      2048 * sampleSupMean fullExWeight 1 fullExLambda ≤
        (multisetSup fullExLambda (fun b => if b then 5 else 7) : ℝ) ∧
      ∃ G : Finset (Bool → ℕ),
        (∀ s : Bool → ℕ, 2048 * sampleSupMean fullExWeight 1 fullExLambda ≤
            (multisetSup fullExLambda s : ℝ) → ∃ g ∈ G, g ≤ s) ∧
          ∑ g ∈ G, multisetCost (Real.exp 1 * (1 : ℕ)) fullExWeight g ≤ 1 / 2 := by
  have hE := sampleSupMean_fullEx
  have hpos : 0 < sampleSupMean fullExWeight 1 fullExLambda := by rw [hE]; norm_num
  refine ⟨hpos, ?_, multisetFamilyCoverBound_2048 Bool fullExWeight
    (fun b => by unfold fullExWeight; split_ifs <;> norm_num)
    (by simp [fullExWeight]; norm_num) 1 one_pos fullExLambda hpos⟩
  rw [hE]
  simp [multisetSup, fullExLambda]
  norm_num

end Examples

end EmpiricalProcess.SelectorProcess
