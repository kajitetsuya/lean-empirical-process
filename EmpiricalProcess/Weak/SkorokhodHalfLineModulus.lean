/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLinePolish

/-!
# The infinite-time Skorokhod modulus on `D[0, ∞)`

van der Vaart and Wellner (2023), §1.14.2, pp. 95–96: the "infinite-time" Skorokhod modulus
`w'_{∞, T}` of p. 95 and the two deterministic inequalities in the proof of Theorem 1.14.17
(p. 96), together with the comparison of `w'_{∞, T}` with the modulus of a function on `[0, u]`
that agrees with the path up to a time `c > T` (used for the necessity half of
Theorem 1.14.17).

## Main declarations

* `IsHalfLinePartition`, `halfLineBlockOsc`, `halfLineModulus`: the partitions
  `0 = t₀ < t₁ < ⋯ < t_{k−1} < T ≤ t_k` with spacings bigger than `δ`, the largest oscillation
  `maxᵢ sup_{t ∈ [tᵢ₋₁, tᵢ)} d(z(t), z(tᵢ₋₁))` over the blocks of a partition, and
  `w'_{∞, T}(z, δ)`, their infimum over the partitions.
* `skorokhodModulus_smul_le`: the first inequality of p. 96 in corrected form,
  `w'_u(h z, δ) ≤ 2 w'_{∞, T}(z, δ) + 11 δ ‖z‖_T`, for a `1`-Lipschitz `h` with `|h| ≤ 1`
  vanishing after `T ≤ u`; `skorokhodModulus_taperRestrict_le` is the case of the tapered
  restrictions `(z g_m)|[0, m]`.
* `edist_le_two_mul_halfLineModulus_add`: the second inequality of p. 96 in a general form:
  `d(z(t), e) ≤ 2 w'_{∞, T'}(z, δ) + M` for `t ≤ T < T'`, if every `a ∈ [0, T]` has a point `s`
  of a set `F` in `[a, a + δ]` and `d(z(s), e) ≤ M` on `F`.
* `halfLineModulus_le_skorokhodModulus`: `w'_{∞, T}(z, δ) ≤ w'_u(y, δ)` if `y = z` on
  `[0, c]` with `T + δ < c ≤ u`.
* Non-vacuity: the inequalities are applied in `EmpiricalProcess.Weak.SkorokhodHalfLineCriteria`,
  whose examples (moving jumps, with `halfLineModulus_halfLineJump_eq_zero`) exercise them.

## Conventions and deviations

* Paths take values in a pseudometric space (the book: `ℝ`); the first inequality needs a real
  normed space. Partitions are finite sets of times; the block of a point `p` of a partition `P`
  is the set of `t ≥ p` with no point of `P` in `(p, t]` and some point of `P` after `t`, so the
  blocks are the intervals `[tᵢ₋₁, tᵢ)`, `1 ≤ i ≤ k`, as in the book.
* **The first inequality of p. 96 is false as stated.** The book claims
  `w_T(z g_T, δ) ≤ 4 δ ‖z‖_T + w'_{∞, T}(z, 2δ)` and justifies the reduction to partitions with
  spacings at most `2δ` by "the modulus does not increase if intervals are subdivided". With the
  modulus anchored at the left end points of the blocks (definition (1.14.4)) subdivision can
  double the oscillation. For `T = 2`, `z(t) = 1 + κ u(t)` with `u = 0` on `[0, η)` and
  `u = ±1` alternating on the intervals `[jη, (j + 1)η)`, `j ≥ 1`, the single block `[0, 2)`
  gives `w'_{∞, 2}(z, 2δ) ≤ κ`, while every admissible partition for `z g_2` has a second point
  `t₁ ∈ (δ, 2)`; with `g = g_2(t₁)`, the block anchored at `t₁` oscillates by at least
  `2κg − 2η` and the first block `[0, t₁)` by at least `1 − (1 − κ)g − 2η`, so the maximum is
  at least `2κ/(1 + κ) − 2η` (the single block `[0, 2]` oscillates by about `1`); for
  `κ = 1/10`, `δ = 10⁻³`, `η = 10⁻⁵` this exceeds `4δ ‖z‖_2 + κ`. The proof here interleaves
  the partition of `z` with a grid of mesh `3δ` instead of subdividing, and gets the factor `2`
  in front of `w'_{∞, T}(z, δ)` (with the same `δ` on both sides). For the tightness criteria any
  constants do.
* The second inequality is stated with any `T' > T` (the book: `T' = T + 1`) and with any set of
  points meeting every interval `[a, a + δ]`, `a ∈ [0, T]` (the book: a partition
  `s₀ < s₁ < ⋯ < s_l` with mesh smaller than `δ`, using the points `s_j`, `j > 0`; the book does
  not say that `s₀ = 0`, which is needed for the first block).
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric
open scoped ENNReal NNReal

/-! ### The modulus -/

section Definition

variable {E : Type*} [PseudoMetricSpace E]

/-- **The partitions of the infinite-time modulus** (p. 95): finite sets
`{0 = t₀ < t₁ < ⋯ < t_k}` of times with `t_{k−1} < T ≤ t_k` (exactly one point at or after
`T`) and spacings `tᵢ − tᵢ₋₁ > δ`. -/
def IsHalfLinePartition (T δ : ℝ) (P : Finset ℝ≥0) : Prop :=
  0 ∈ P ∧ (∃ p ∈ P, T ≤ p) ∧ (∀ p ∈ P, ∀ q ∈ P, T ≤ p → T ≤ q → p = q) ∧
    ∀ p ∈ P, ∀ q ∈ P, p < q → (p : ℝ) + δ < q

/-- **The oscillation over the blocks of a partition**:
`maxᵢ sup_{t ∈ [tᵢ₋₁, tᵢ)} d(z(t), z(tᵢ₋₁))`. The block of `p ∈ P` is the set of `t ≥ p` with no
point of `P` in `(p, t]` and some point of `P` after `t`. -/
noncomputable def halfLineBlockOsc (z : ℝ≥0 → E) (P : Finset ℝ≥0) : ℝ≥0∞ :=
  ⨆ p ∈ P, ⨆ (t : ℝ≥0) (_ : p ≤ t ∧ (∀ q ∈ P, p < q → t < q) ∧ ∃ q ∈ P, t < q),
    edist (z t) (z p)

/-- **The infinite-time Skorokhod modulus** `w'_{∞, T}(z, δ)` (p. 95): the infimum of the block
oscillation over the partitions `0 = t₀ < ⋯ < t_{k−1} < T ≤ t_k` with spacings bigger than `δ`.
The last point may lie beyond `T`, unlike for the modulus of the restriction to `[0, T]`.
Values in `[0, ∞]`. -/
noncomputable def halfLineModulus (z : ℝ≥0 → E) (T δ : ℝ) : ℝ≥0∞ :=
  ⨅ (P : Finset ℝ≥0) (_ : IsHalfLinePartition T δ P), halfLineBlockOsc z P

theorem edist_le_halfLineBlockOsc {z : ℝ≥0 → E} {P : Finset ℝ≥0} {p t : ℝ≥0} (hp : p ∈ P)
    (hpt : p ≤ t) (hnext : ∀ q ∈ P, p < q → t < q) (hlast : ∃ q ∈ P, t < q) :
    edist (z t) (z p) ≤ halfLineBlockOsc z P :=
  le_iSup₂_of_le p hp (le_iSup₂_of_le (α := ℝ≥0∞) t ⟨hpt, hnext, hlast⟩ le_rfl)

theorem halfLineModulus_le {z : ℝ≥0 → E} {T δ : ℝ} {P : Finset ℝ≥0}
    (hP : IsHalfLinePartition T δ P) : halfLineModulus z T δ ≤ halfLineBlockOsc z P :=
  iInf₂_le P hP

/-- The infinite-time modulus is nondecreasing in `δ`. -/
theorem halfLineModulus_mono (z : ℝ≥0 → E) (T : ℝ) {δ δ' : ℝ} (h : δ ≤ δ') :
    halfLineModulus z T δ ≤ halfLineModulus z T δ' :=
  iInf_mono fun _ => iInf_mono' fun hP =>
    ⟨⟨hP.1, hP.2.1, hP.2.2.1, fun p hp q hq hpq => by linarith [hP.2.2.2 p hp q hq hpq]⟩,
      le_rfl⟩

/-- The infinite-time modulus is invariant under isometries of the values. -/
theorem halfLineModulus_comp_isometry {F : Type*} [PseudoMetricSpace F] {f : E → F}
    (hf : Isometry f) (z : ℝ≥0 → E) (T δ : ℝ) :
    halfLineModulus (f ∘ z) T δ = halfLineModulus z T δ := by
  simp only [halfLineModulus, halfLineBlockOsc, comp_apply, hf.edist_eq]

/-- A bound `a ≤ 2 osc(P) + c` for every partition gives `a ≤ 2 w'_{∞, T}(z, δ) + c`. -/
theorem le_two_mul_halfLineModulus_add {z : ℝ≥0 → E} {T δ : ℝ} {a c : ℝ≥0∞}
    (h : ∀ P, IsHalfLinePartition T δ P → a ≤ 2 * halfLineBlockOsc z P + c) :
    a ≤ 2 * halfLineModulus z T δ + c := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2' : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  calc a ≤ ⨅ (P : Finset ℝ≥0) (_ : IsHalfLinePartition T δ P), 2 * halfLineBlockOsc z P + c :=
        le_iInf₂ h
    _ = 2 * halfLineModulus z T δ + c := by
        simp only [halfLineModulus, ENNReal.mul_iInf_of_ne h2 h2', ENNReal.iInf_add]

end Definition

/-! ### The second inequality of p. 96: a bound on the sup norm -/

section SupBound

variable {E : Type*} [PseudoMetricSpace E]

/-- **The second inequality in the proof of Theorem 1.14.17** (p. 96), in a general form: if
`T < T'`, every `a ∈ [0, T]` has a point `s` of `F` with `a ≤ s ≤ a + δ`, and `d(z(s), e) ≤ M`
for `s ∈ F`, then `d(z(t), e) ≤ 2 w'_{∞, T'}(z, δ) + M` for every `t ≤ T`. The book: real
values, `e = 0`, `T' = T + 1` and the points `s_j`, `0 < j ≤ l`, of a partition of mesh smaller
than `δ` starting at `s₀ = 0`. The proof is the book's: the block of a partition for
`w'_{∞, T'}` containing `t` also contains a point of `F`. -/
theorem edist_le_two_mul_halfLineModulus_add {z : ℝ≥0 → E} {T T' δ : ℝ} (hTT' : T < T')
    {F : Set ℝ≥0} (hF : ∀ a : ℝ≥0, (a : ℝ) ≤ T → ∃ s ∈ F, a ≤ s ∧ (s : ℝ) ≤ a + δ) {e : E}
    {M : ℝ≥0∞} (hM : ∀ s ∈ F, edist (z s) e ≤ M) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    edist (z t) e ≤ 2 * halfLineModulus z T' δ + M := by
  classical
  refine le_two_mul_halfLineModulus_add fun P hP => ?_
  obtain ⟨q₁, hq₁, hTq₁⟩ := hP.2.1
  have htq₁ : t < q₁ := by
    have : (t : ℝ) < q₁ := by linarith
    exact_mod_cast this
  have hne : (P.filter fun q => q ≤ t).Nonempty := ⟨0, Finset.mem_filter.2 ⟨hP.1, zero_le⟩⟩
  set p₀ := (P.filter fun q => q ≤ t).max' hne with hp₀
  have hp₀m := Finset.mem_filter.1 ((P.filter fun q => q ≤ t).max'_mem hne)
  have hmax : ∀ q ∈ P, q ≤ t → q ≤ p₀ := fun q hq hqt =>
    (P.filter fun q => q ≤ t).le_max' q (Finset.mem_filter.2 ⟨hq, hqt⟩)
  have hnext_t : ∀ q ∈ P, p₀ < q → t < q := fun q hq hpq => by
    by_contra h
    exact absurd (hmax q hq (not_lt.1 h)) (not_le.2 hpq)
  have hp₀T : (p₀ : ℝ) ≤ T := (NNReal.coe_le_coe.2 hp₀m.2).trans ht
  obtain ⟨s, hsF, hps, hsδ⟩ := hF p₀ hp₀T
  have hnext_s : ∀ q ∈ P, p₀ < q → s < q := fun q hq hpq => by
    have := hP.2.2.2 p₀ hp₀m.1 q hq hpq
    have : (s : ℝ) < q := by linarith
    exact_mod_cast this
  have h1 := edist_le_halfLineBlockOsc (z := z) hp₀m.1 hp₀m.2 hnext_t ⟨q₁, hq₁, htq₁⟩
  have h2 := edist_le_halfLineBlockOsc (z := z) hp₀m.1 hps hnext_s
    ⟨q₁, hq₁, hnext_s q₁ hq₁ (hp₀m.2.trans_lt htq₁)⟩
  calc edist (z t) e ≤ edist (z t) (z p₀) + edist (z p₀) (z s) + edist (z s) e :=
        edist_triangle4 _ _ _ _
    _ ≤ halfLineBlockOsc z P + halfLineBlockOsc z P + M := by
        rw [edist_comm (z p₀)]; gcongr; exact hM s hsF
    _ = 2 * halfLineBlockOsc z P + M := by rw [two_mul]

end SupBound

/-! ### The first inequality of p. 96: tapering -/

section Taper

variable {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]

/-- The tapering bound for a single partition: if the blocks of a partition `P` with spacings
bigger than `δ` and a point at or after `T` oscillate by at most `η`, then
`w'_u(h z, δ) ≤ 2η + 11 δ C`. The partition of `[0, u]` consists of the points of `P` and of the
grid `3δℕ` at distance at least `2δ` from `P`, all before `u − δ`, and `u`. -/
private theorem skorokhodModulus_smul_le_of_partition (z : ℝ≥0 → B) {h : ℝ → ℝ}
    (hh : LipschitzWith 1 h) (hh1 : ∀ t, |h t| ≤ 1) {T u δ C η : ℝ} (hTu : T ≤ u)
    (hδ : 0 < δ) (hδu : δ < u) (hhT : ∀ t, T ≤ t → h t = 0)
    (hC : ∀ t : ℝ≥0, (t : ℝ) ≤ T → ‖z t‖ ≤ C) (hC0 : 0 ≤ C) (hη : 0 ≤ η)
    {P : Finset ℝ≥0} (hP0 : (0 : ℝ≥0) ∈ P) (hPT : ∃ p ∈ P, T ≤ p)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p < q → (p : ℝ) + δ < q)
    (hosc : ∀ p ∈ P, ∀ t : ℝ≥0, p ≤ t → (∀ q ∈ P, p < q → t < q) → (∃ q ∈ P, t < q) →
      dist (z t) (z p) ≤ η) :
    skorokhodModulus (fun t : Icc (0 : ℝ) u => h t • z ⟨t, t.2.1⟩) δ ≤
      ENNReal.ofReal (2 * η + 11 * δ * C) := by
  classical
  have hu : 0 ≤ u := by linarith
  have h3δ : 0 < 3 * δ := by positivity
  have hhle : ∀ a, a ≤ T → |h a| ≤ T - a := fun a ha => by
    have := hh.dist_le_mul a T
    rw [hhT T le_rfl, Real.dist_eq, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul,
      abs_of_nonpos (by linarith : a - T ≤ 0)] at this
    linarith
  have hhsub : ∀ a b, |h a - h b| ≤ |a - b| := fun a b => by
    have := hh.dist_le_mul a b
    rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
  set P' : Finset ℝ := P.image fun p : ℝ≥0 => (p : ℝ) with hP'
  set N : ℕ := ⌈u / (3 * δ)⌉₊ with hN
  set G : Finset ℝ := (Finset.range (N + 1)).image fun j : ℕ => 3 * δ * j with hG
  set A : Finset ℝ :=
    (P' ∪ G.filter fun x => ∀ p ∈ P', 2 * δ ≤ |x - p|).filter (· < u - δ) with hA
  have hP'nn : ∀ x ∈ P', 0 ≤ x := fun x hx => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx; exact p.2
  have hmemA : ∀ x ∈ A, (x ∈ P' ∨ ((∃ j : ℕ, x = 3 * δ * j) ∧ ∀ p ∈ P', 2 * δ ≤ |x - p|)) ∧
      x < u - δ := fun x hx => by
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    refine ⟨?_, hx2⟩
    rcases Finset.mem_union.1 hx1 with h | h
    · exact Or.inl h
    · obtain ⟨hg, hfar⟩ := Finset.mem_filter.1 h
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hg
      exact Or.inr ⟨⟨j, rfl⟩, hfar⟩
  have hAnn : ∀ x ∈ A, 0 ≤ x := fun x hx => by
    rcases (hmemA x hx).1 with h | ⟨⟨j, rfl⟩, -⟩
    · exact hP'nn x h
    · positivity
  have hPA : ∀ x ∈ P', x < u - δ → x ∈ A := fun x hx hxu =>
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ hx, hxu⟩
  have h0P' : (0 : ℝ) ∈ P' := by
    exact Finset.mem_image.2 ⟨0, hP0, by simp⟩
  have h0A : (0 : ℝ) ∈ A := hPA 0 h0P' (by linarith)
  -- spacing
  have hsepA : ∀ x ∈ A, ∀ y ∈ A, x < y → x + δ < y := by
    intro x hx y hy hxy
    rcases (hmemA x hx).1 with hxP | ⟨⟨i, hi⟩, hxf⟩ <;>
      rcases (hmemA y hy).1 with hyP | ⟨⟨j, hj⟩, hyf⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hxP
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hyP
      exact hsep p hp q hq (by exact_mod_cast hxy)
    · have := hyf x hxP
      rw [abs_of_pos (by linarith)] at this
      linarith
    · have := hxf y hyP
      rw [abs_of_neg (by linarith)] at this
      linarith
    · have hij : i < j := by
        by_contra hc
        have h1 : (j : ℝ) ≤ i := by exact_mod_cast not_lt.1 hc
        have : 3 * δ * j ≤ 3 * δ * i := mul_le_mul_of_nonneg_left h1 h3δ.le
        linarith
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      rw [hi, hj]
      nlinarith
  have hsepU : ∀ x ∈ insert u A, ∀ y ∈ insert u A, x < y → x + δ < y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hy with hyu | hy
    · rcases Finset.mem_insert.1 hx with hxu | hx
      · rw [hxu, hyu] at hxy; exact absurd hxy (lt_irrefl _)
      · rw [hyu]; linarith [(hmemA x hx).2]
    · rcases Finset.mem_insert.1 hx with hxu | hx
      · rw [hxu] at hxy; linarith [(hmemA y hy).2]
      · exact hsepA x hx y hy hxy
  -- the gaps of `A` are at most `9δ` before `u − δ`
  have hgap : ∀ x : ℝ, 0 ≤ x → ∀ s, x + 9 * δ ≤ s → s < u - δ → ∃ y ∈ A, x < y ∧ y ≤ s := by
    intro x hx s hxs hsu
    set k : ℕ := ⌊x / (3 * δ)⌋₊ with hk
    have hfl : (k : ℝ) ≤ x / (3 * δ) := Nat.floor_le (div_nonneg hx h3δ.le)
    have hlt : x / (3 * δ) < k + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ h3δ] at hfl
    rw [div_lt_iff₀ h3δ] at hlt
    set y₀ : ℝ := 3 * δ * ((k + 2 : ℕ) : ℝ) with hy₀
    have hy1 : x + 3 * δ < y₀ := by rw [hy₀]; push_cast; nlinarith
    have hy2 : y₀ ≤ x + 6 * δ := by rw [hy₀]; push_cast; nlinarith
    have hy₀G : y₀ ∈ G := by
      refine Finset.mem_image.2 ⟨k + 2, Finset.mem_range.2 ?_, rfl⟩
      have h1 : ((k + 2 : ℕ) : ℝ) < u / (3 * δ) := by
        rw [lt_div_iff₀ h3δ]; rw [hy₀] at hy2; linarith
      have h2 : ((k + 2 : ℕ) : ℝ) < N := h1.trans_le (Nat.le_ceil _)
      have : k + 2 < N := by exact_mod_cast h2
      omega
    by_cases hfar : ∀ p ∈ P', 2 * δ ≤ |y₀ - p|
    · exact ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hy₀G, hfar⟩), by linarith⟩, by linarith, by linarith⟩
    · push Not at hfar
      obtain ⟨p, hp, hpy⟩ := hfar
      obtain ⟨hpy1, hpy2⟩ := abs_lt.1 hpy
      exact ⟨p, hPA p hp (by linarith), by linarith, by linarith⟩
  -- the partition of `[0, u]`
  have hIcc : ∀ x ∈ insert u A, x ∈ Icc (0 : ℝ) u := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨hu, le_rfl⟩
    · exact ⟨hAnn x hx, by linarith [(hmemA x hx).2]⟩
  set Q : Finset (Icc (0 : ℝ) u) := (insert u A).image (projIcc 0 u hu) with hQ
  have hQmem : ∀ q ∈ Q, (q : ℝ) ∈ insert u A := fun q hq => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    rw [projIcc_of_mem hu (hIcc x hx)]
    exact hx
  have hQof : ∀ x (hx : x ∈ insert u A), (⟨x, hIcc x hx⟩ : Icc (0 : ℝ) u) ∈ Q := fun x hx =>
    Finset.mem_image.2 ⟨x, hx, projIcc_of_mem hu (hIcc x hx)⟩
  have h1 : ∀ t : Icc (0 : ℝ) u, ∃ p ∈ Q, p ≤ t := fun t =>
    ⟨_, hQof 0 (Finset.mem_insert_of_mem h0A), Subtype.coe_le_coe.1 t.2.1⟩
  have h2 : ∀ t : Icc (0 : ℝ) u, ∃ p ∈ Q, t ≤ p := fun t =>
    ⟨_, hQof u (Finset.mem_insert_self _ _), Subtype.coe_le_coe.1 t.2.2⟩
  have h3 : ∀ p ∈ Q, ∀ q ∈ Q, p < q → δ < dist p q := fun p hp q hq hpq => by
    have hpq' : (p : ℝ) < q := Subtype.coe_lt_coe.2 hpq
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hpq')]
    linarith [hsepU _ (hQmem p hp) _ (hQmem q hq) hpq']
  refine (iInf₂_le Q ⟨h1, h2, h3⟩).trans (iSup₂_le fun p hp => iSup₂_le fun t ht => ?_)
  obtain ⟨hpt, hnextQ⟩ := ht
  have hxτ : (p : ℝ) ≤ t := Subtype.coe_le_coe.2 hpt
  have hblockA : ∀ y ∈ A, (p : ℝ) < y → (t : ℝ) < y := fun y hy hpy =>
    Subtype.coe_lt_coe.2 (hnextQ _ (hQof y (Finset.mem_insert_of_mem hy))
      (Subtype.coe_lt_coe.1 hpy))
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbound : 0 ≤ 2 * η + 11 * δ * C := by positivity
  rcases Finset.mem_insert.1 (hQmem p hp) with hpu | hpA
  · have : t = p := Subtype.ext (le_antisymm (by rw [hpu]; exact t.2.2) hxτ)
    rw [this, dist_self]
    exact hbound
  have hpu' : (p : ℝ) < u - δ := (hmemA _ hpA).2
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  -- the length of the block
  have hgap1 : (t : ℝ) < u - δ → (t : ℝ) - p < 9 * δ := fun htu' => by
    by_contra hc
    obtain ⟨y, hyA, hpy, hyt⟩ := hgap p hp0 t (by linarith) htu'
    exact absurd (hblockA y hyA hpy) (not_lt.2 hyt)
  have hgap2 : u - δ ≤ (t : ℝ) → u - p ≤ 10 * δ := fun htu' => by
    by_contra hc
    obtain ⟨y, hyA, hpy, hyt⟩ := hgap p hp0 (p + 9 * δ) le_rfl (by linarith)
    linarith [hblockA y hyA hpy]
  have htp : (t : ℝ) - p ≤ 10 * δ := by
    by_cases h' : (t : ℝ) < u - δ
    · linarith [hgap1 h']
    · linarith [hgap2 (not_lt.1 h'), t.2.2]
  set zt := z ⟨t, t.2.1⟩ with hzt
  set zp := z ⟨p, p.2.1⟩ with hzp
  show dist (h t • zt) (h p • zp) ≤ 2 * η + 11 * δ * C
  rw [dist_eq_norm]
  by_cases htT : T ≤ (t : ℝ)
  · rw [hhT _ htT, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
    by_cases hpT : T ≤ (p : ℝ)
    · rw [hhT _ hpT, abs_zero, zero_mul]; exact hbound
    · push Not at hpT
      calc |h p| * ‖zp‖ ≤ (T - p) * C :=
            mul_le_mul (hhle _ hpT.le) (hC _ hpT.le) (norm_nonneg _) (by linarith)
        _ ≤ (10 * δ) * C := mul_le_mul_of_nonneg_right (by linarith) hC0
        _ ≤ 2 * η + 11 * δ * C := by nlinarith
  push Not at htT
  have hCp : ‖zp‖ ≤ C := hC _ (hxτ.trans htT.le)
  by_cases htu' : (t : ℝ) < u - δ
  · -- the block of `P` containing `t` contains `p`
    have hne : (P.filter fun q : ℝ≥0 => (q : ℝ) ≤ t).Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨hP0, t.2.1⟩⟩
    set p₀ := (P.filter fun q : ℝ≥0 => (q : ℝ) ≤ t).max' hne with hp₀
    have hp₀m := Finset.mem_filter.1 ((P.filter fun q : ℝ≥0 => (q : ℝ) ≤ t).max'_mem hne)
    have hmax : ∀ q ∈ P, (q : ℝ) ≤ t → q ≤ p₀ := fun q hq hqt =>
      (P.filter fun q : ℝ≥0 => (q : ℝ) ≤ t).le_max' q (Finset.mem_filter.2 ⟨hq, hqt⟩)
    have hp₀p : (p₀ : ℝ) ≤ p := by
      by_contra hc
      push Not at hc
      have hA' : (p₀ : ℝ) ∈ A := hPA _ (Finset.mem_image_of_mem _ hp₀m.1) (by linarith)
      linarith [hblockA _ hA' hc]
    have hnext : ∀ q ∈ P, p₀ < q → (⟨t, t.2.1⟩ : ℝ≥0) < q := fun q hq hpq => by
      by_contra hc
      exact absurd (hmax q hq (not_lt.1 hc)) (not_le.2 hpq)
    obtain ⟨q₁, hq₁, hTq₁⟩ := hPT
    have hlast : ∃ q ∈ P, (⟨t, t.2.1⟩ : ℝ≥0) < q :=
      ⟨q₁, hq₁, show (t : ℝ) < q₁ by linarith⟩
    have d1 := hosc p₀ hp₀m.1 ⟨t, t.2.1⟩ hp₀m.2 hnext hlast
    have d2 := hosc p₀ hp₀m.1 ⟨p, p.2.1⟩ hp₀p
      (fun q hq hpq => lt_of_le_of_lt hxτ (hnext q hq hpq))
      ⟨q₁, hq₁, show (p : ℝ) < q₁ by linarith⟩
    have hzz : ‖zt - zp‖ ≤ 2 * η := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right zt zp (z p₀)]
    have key : h t • zt - h p • zp = h t • (zt - zp) + (h t - h p) • zp := by
      rw [smul_sub, sub_smul]; abel
    rw [key]
    calc ‖h t • (zt - zp) + (h t - h p) • zp‖
        ≤ |h t| * ‖zt - zp‖ + |h t - h p| * ‖zp‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * (2 * η) + ((t : ℝ) - p) * C := by
          gcongr
          · exact hh1 _
          · rw [← abs_of_nonneg (sub_nonneg.2 hxτ)]; exact hhsub _ _
      _ ≤ 2 * η + 11 * δ * C := by nlinarith [hgap1 htu']
  · push Not at htu'
    have hup := hgap2 htu'
    calc ‖h t • zt - h p • zp‖ ≤ |h t| * ‖zt‖ + |h p| * ‖zp‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (T - t) * C + (T - p) * C := by
          exact add_le_add (mul_le_mul (hhle _ htT.le) (hC _ htT.le) (norm_nonneg _)
            (by linarith)) (mul_le_mul (hhle _ (hxτ.trans htT.le)) hCp (norm_nonneg _)
            (by linarith))
      _ ≤ δ * C + 10 * δ * C := by
          gcongr
          · linarith [t.2.2]
          · linarith
      _ ≤ 2 * η + 11 * δ * C := by nlinarith

/-- **The first inequality in the proof of Theorem 1.14.17** (p. 96), corrected: for a path
`z`, a `1`-Lipschitz `h : ℝ → ℝ` with `|h| ≤ 1` and `h = 0` on `[T, ∞)`, times
`0 ≤ T ≤ u`, `0 < δ < u`, and a bound `‖z(t)‖ ≤ C` for `t ≤ T`, the Skorokhod modulus on `[0, u]`
of `t ↦ h(t) z(t)` satisfies `w'_u(h z, δ) ≤ 2 w'_{∞, T}(z, δ) + 11 δ C`. The book (with
`h = g_T`, `u = T ≥ 1`, `δ < 1`) claims `w_T(z g_T, δ) ≤ 4δ ‖z‖_T + w'_{∞, T}(z, 2δ)`, which is
false (see the module docstring); the factor `2` cannot be replaced by any constant `< 2`
(let `δ, η → 0` and then `κ → 0` in the example). Values in a real seminormed space (the
book: `ℝ`). -/
theorem skorokhodModulus_smul_le (z : ℝ≥0 → B) {h : ℝ → ℝ} (hh : LipschitzWith 1 h)
    (hh1 : ∀ t, |h t| ≤ 1) {T u δ C : ℝ} (hT : 0 ≤ T) (hTu : T ≤ u) (hδ : 0 < δ) (hδu : δ < u)
    (hhT : ∀ t, T ≤ t → h t = 0) (hC : ∀ t : ℝ≥0, (t : ℝ) ≤ T → ‖z t‖ ≤ C) :
    skorokhodModulus (fun t : Icc (0 : ℝ) u => h t • z ⟨t, t.2.1⟩) δ ≤
      2 * halfLineModulus z T δ + ENNReal.ofReal (11 * δ * C) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simpa using hT))
  refine le_two_mul_halfLineModulus_add fun P hP => ?_
  rcases eq_or_ne (halfLineBlockOsc z P) ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top two_ne_zero, top_add]; exact le_top
  have hosc : ∀ p ∈ P, ∀ t : ℝ≥0, p ≤ t → (∀ q ∈ P, p < q → t < q) → (∃ q ∈ P, t < q) →
      dist (z t) (z p) ≤ (halfLineBlockOsc z P).toReal := fun p hp t h1 h2 h3 => by
    have := edist_le_halfLineBlockOsc (z := z) hp h1 h2 h3
    rw [edist_dist] at this
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1 this
  refine (skorokhodModulus_smul_le_of_partition z hh hh1 hTu hδ hδu hhT hC hC0
    ENNReal.toReal_nonneg hP.1 hP.2.1 hP.2.2.2 hosc).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal htop]

end Taper

section TaperRestrict

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **The first inequality of p. 96 for the tapered restrictions** `(z g_m)|[0, m]`
(`SkorokhodHalfLine.taperRestrict`, whose taper vanishes on `[m − 1, ∞)`): for `0 < δ < m` and
`‖z(t)‖ ≤ C` on `[0, m]`, `w'_m((z g_m)|[0, m], δ) ≤ 2 w'_{∞, m}(z, δ) + 11 δ C`. -/
theorem skorokhodModulus_taperRestrict_le (z : SkorokhodHalfLine B) (m : ℕ) {δ C : ℝ}
    (hδ : 0 < δ) (hδm : δ < m) (hC : ∀ t : ℝ≥0, (t : ℝ) ≤ m → ‖z t‖ ≤ C) :
    skorokhodModulus (SkorokhodHalfLine.taperRestrict m z : Icc (0 : ℝ) m → B) δ ≤
      2 * halfLineModulus z m δ + ENNReal.ofReal (11 * δ * C) :=
  skorokhodModulus_smul_le z (lipschitzWith_halfLineTaper m) (abs_halfLineTaper_le_one m)
    (Nat.cast_nonneg m) le_rfl hδ hδm (fun t ht => halfLineTaper_of_ge (by linarith)) hC

end TaperRestrict

/-! ### Comparison with the modulus of a function on `[0, u]` -/

section Comparison

variable {E : Type*} [PseudoMetricSpace E]

/-- **The infinite-time modulus is at most the modulus on `[0, u]` of any function that agrees
with the path up to a time `c` with `T + δ < c ≤ u`**: if `y(t) = z(t)` for `t ≤ c`, then
`w'_{∞, T}(z, δ) ≤ w'(y, δ)`. A partition of `[0, u]` is cut after its first point `p* ≥ T`,
moved back to `c` if `p* > c`. Used for the necessity half of Theorem 1.14.17 (p. 96), with the
tapered restrictions `(z g_m)|[0, m]`, which agree with `z` on `[0, m − 2]`. -/
theorem halfLineModulus_le_skorokhodModulus {z : ℝ≥0 → E} {u c T δ : ℝ} (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hTc : T + δ < c) (hcu : c ≤ u) {y : Icc (0 : ℝ) u → E}
    (hy : ∀ t : Icc (0 : ℝ) u, (t : ℝ) ≤ c → y t = z ⟨t, t.2.1⟩) :
    halfLineModulus z T δ ≤ skorokhodModulus y δ := by
  classical
  have hu : 0 ≤ u := by linarith
  refine le_iInf₂ fun Q hQ => ?_
  obtain ⟨hQ1, hQ2, hQ3⟩ := hQ
  set Q' : Finset ℝ := Q.image fun q : Icc (0 : ℝ) u => (q : ℝ) with hQ'
  have hQ'mem : ∀ b ∈ Q', ∃ q ∈ Q, (q : ℝ) = b := fun b hb => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb; exact ⟨q, hq, rfl⟩
  have hQ'of : ∀ q ∈ Q, (q : ℝ) ∈ Q' := fun q hq => Finset.mem_image_of_mem _ hq
  have hQ'nn : ∀ b ∈ Q', 0 ≤ b := fun b hb => by
    obtain ⟨q, -, rfl⟩ := hQ'mem b hb; exact q.2.1
  -- the points `0` and `u` belong to `Q`
  obtain ⟨q0, hq0, hq0le⟩ := hQ1 ⟨0, le_rfl, hu⟩
  have hq0v : (q0 : ℝ) = 0 := le_antisymm (Subtype.coe_le_coe.2 hq0le) q0.2.1
  obtain ⟨qu, hqu, hqule⟩ := hQ2 ⟨u, hu, le_rfl⟩
  have hquv : (qu : ℝ) = u := le_antisymm qu.2.2 (Subtype.coe_le_coe.2 hqule)
  set kept := Q'.filter (· < T) with hkept
  have hge : (Q'.filter (T ≤ ·)).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨hquv ▸ hQ'of qu hqu, by linarith⟩⟩
  set pst := (Q'.filter (T ≤ ·)).min' hge with hpst
  have hpstm := Finset.mem_filter.1 ((Q'.filter (T ≤ ·)).min'_mem hge)
  have hpstle : ∀ b ∈ Q', T ≤ b → pst ≤ b := fun b hb hTb =>
    (Q'.filter (T ≤ ·)).min'_le b (Finset.mem_filter.2 ⟨hb, hTb⟩)
  set tk := min pst c with htk
  have hTtk : T ≤ tk := le_min hpstm.2 (by linarith)
  have htk0 : 0 ≤ tk := hT.trans hTtk
  set P : Finset ℝ≥0 := (insert tk kept).image Real.toNNReal with hP
  have hPmem : ∀ p ∈ P, ∃ b ∈ insert tk kept, Real.toNNReal b = p := fun p hp => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp; exact ⟨b, hb, rfl⟩
  have hnn : ∀ b ∈ insert tk kept, 0 ≤ b := fun b hb => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact htk0
    · exact hQ'nn b (Finset.mem_filter.1 hb).1
  have hcoe : ∀ b ∈ insert tk kept, ((Real.toNNReal b : ℝ≥0) : ℝ) = b := fun b hb =>
    Real.coe_toNNReal b (hnn b hb)
  have hle_tk : ∀ b ∈ insert tk kept, b ≤ tk := fun b hb => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact le_rfl
    · linarith [(Finset.mem_filter.1 hb).2]
  -- spacing of `insert tk kept`
  have hQsep : ∀ a ∈ Q', ∀ b ∈ Q', a < b → a + δ < b := fun a ha b hb hab => by
    obtain ⟨p, hp, rfl⟩ := hQ'mem a ha
    obtain ⟨q, hq, rfl⟩ := hQ'mem b hb
    have := hQ3 p hp q hq (Subtype.coe_lt_coe.1 hab)
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hab)] at this
    linarith
  have hsep : ∀ a ∈ insert tk kept, ∀ b ∈ insert tk kept, a < b → a + δ < b := by
    intro a ha b hb hab
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact absurd hab (lt_irrefl _)
      · have ha' := Finset.mem_filter.1 ha
        rcases min_choice pst c with h | h
        · rw [htk, h]; exact hQsep a ha'.1 pst hpstm.1 (by linarith)
        · rw [htk, h]; linarith
    · have hb' := Finset.mem_filter.1 hb
      rcases Finset.mem_insert.1 ha with rfl | ha
      · linarith
      · exact hQsep a (Finset.mem_filter.1 ha).1 b hb'.1 hab
  have hPpart : IsHalfLinePartition T δ P := by
    refine ⟨?_, ⟨Real.toNNReal tk, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), ?_⟩,
      ?_, ?_⟩
    · rcases eq_or_lt_of_le hT with h0 | h0
      · have : pst = 0 := le_antisymm (hpstle 0 (hq0v ▸ hQ'of q0 hq0) h0.ge)
          (hQ'nn _ hpstm.1)
        have htk' : tk = 0 := by rw [htk, this]; exact min_eq_left (by linarith)
        rw [← Real.toNNReal_zero, ← htk']
        exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
      · rw [← Real.toNNReal_zero]
        exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨hq0v ▸ hQ'of q0 hq0, h0⟩))
    · rw [hcoe tk (Finset.mem_insert_self _ _)]; exact hTtk
    · intro p hp q hq hTp hTq
      obtain ⟨a, ha, rfl⟩ := hPmem p hp
      obtain ⟨b, hb, rfl⟩ := hPmem q hq
      rw [hcoe a ha] at hTp
      rw [hcoe b hb] at hTq
      have ha' : a = tk := by
        rcases Finset.mem_insert.1 ha with h | h
        · exact h
        · linarith [(Finset.mem_filter.1 h).2]
      have hb' : b = tk := by
        rcases Finset.mem_insert.1 hb with h | h
        · exact h
        · linarith [(Finset.mem_filter.1 h).2]
      rw [ha', hb']
    · intro p hp q hq hpq
      obtain ⟨a, ha, rfl⟩ := hPmem p hp
      obtain ⟨b, hb, rfl⟩ := hPmem q hq
      rw [hcoe a ha, hcoe b hb]
      have : a < b := by
        have := NNReal.coe_lt_coe.2 hpq
        rwa [hcoe a ha, hcoe b hb] at this
      exact hsep a ha b hb this
  refine (halfLineModulus_le hPpart).trans (iSup₂_le fun p hp => iSup₂_le fun t ht => ?_)
  obtain ⟨hpt, hnext, q, hqP, htq⟩ := ht
  obtain ⟨a, ha, rfl⟩ := hPmem p hp
  have htq' : (t : ℝ) < tk := by
    obtain ⟨b, hb, rfl⟩ := hPmem q hqP
    have := NNReal.coe_lt_coe.2 htq
    rw [hcoe b hb] at this
    linarith [hle_tk b hb]
  have hat : a ≤ t := by
    have := NNReal.coe_le_coe.2 hpt
    rwa [hcoe a ha] at this
  -- the anchor lies before `T`
  have hakept : a ∈ kept := by
    rcases Finset.mem_insert.1 ha with h | h
    · exact absurd (h ▸ hat) (not_le.2 htq')
    · exact h
  have ha' := Finset.mem_filter.1 hakept
  obtain ⟨pa, hpa, hpav⟩ := hQ'mem a ha'.1
  have htc : (t : ℝ) ≤ c := htq'.le.trans (min_le_right _ _)
  set tt : Icc (0 : ℝ) u := ⟨t, t.2, htc.trans hcu⟩ with htt
  have hblock : pa ≤ tt ∧ ∀ q ∈ Q, pa < q → tt < q := by
    refine ⟨Subtype.coe_le_coe.1 (by rw [hpav]; exact hat), fun q hq hpq => ?_⟩
    rw [← Subtype.coe_lt_coe] at hpq ⊢
    rw [hpav] at hpq
    by_cases hqT : (q : ℝ) < T
    · have hqk : (q : ℝ) ∈ insert tk kept :=
        Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hQ'of q hq, hqT⟩)
      have hlt : Real.toNNReal a < Real.toNNReal q := by
        rw [← NNReal.coe_lt_coe, hcoe a ha, hcoe _ hqk]; exact hpq
      have := NNReal.coe_lt_coe.2 (hnext _ (Finset.mem_image_of_mem _ hqk) hlt)
      rwa [hcoe _ hqk] at this
    · have := hpstle q (hQ'of q hq) (not_lt.1 hqT)
      show (t : ℝ) < q
      linarith [min_le_left pst c]
  have hya : y pa = z (Real.toNNReal a) := by
    rw [hy pa (by rw [hpav]; linarith [ha'.2])]
    congr 1
    exact NNReal.eq (by rw [hcoe a ha]; exact hpav)
  have hyt : y tt = z t := hy tt htc
  calc edist (z t) (z (Real.toNNReal a)) = edist (y tt) (y pa) := by rw [hya, hyt]
    _ ≤ _ := le_iSup₂_of_le pa hpa (le_iSup₂_of_le (f := fun (t : Icc (0 : ℝ) u)
          (_ : pa ≤ t ∧ ∀ q ∈ Q, pa < q → t < q) => edist (y t) (y pa)) tt hblock le_rfl)

end Comparison

end EmpiricalProcess
