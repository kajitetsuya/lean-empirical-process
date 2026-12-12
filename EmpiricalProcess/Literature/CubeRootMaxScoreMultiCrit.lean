/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootThreshold
import EmpiricalProcess.VC.Permanence2
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1 with `d ≥ 1`: the criterion and its classes

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.1 (pp. 2211–2212), and its
Supplemental Material, Section A.2 (Condition MS and Corollary MS, pp. 14–17).

The maximum score criterion with `d` free coefficients is
`m_MS(z, θ) = (2y − 1) 1(x₁ + x₂′θ ≥ 0)`, `z = (y, x₁, x₂)`, `x₂, θ ∈ ℝᵈ`. Here `ℝᵈ` is any
finite-dimensional real inner product space `E` and `x₂′θ = ⟪x₂, θ⟫` (`msCritVec`).

## A pointwise separable version of the criterion

The library's maximal inequality and equicontinuity arguments (through Theorems 2.14.1 and
2.11.24 of van der Vaart and Wellner (2023)) need the classes to be pointwise separable. For
`d ≥ 1` the class `{m_MS(·, θ) : θ ∈ U}` is not pointwise separable for any `U` with nonempty
interior: if `m_MS(·, θₖ) → m_MS(·, θ)` at every point with `x₁ + ⟪x₂, θ⟫ = 0`, then
`⟪x₂, θₖ − θ⟫ ≥ 0` eventually for every `x₂`, which forces `θₖ = θ` eventually (take `x₂` in the
direction of a limit point of `−(θₖ − θ)/‖θₖ − θ‖`).

The criterion is therefore modified on the ties `{x₁ + ⟪x₂, θ⟫ = 0}`, which are null under the
continuity conditions of the paper. For a fixed `θ₀` and a basis `b₁, …, b_p` of `E`
(`p = dim E`), the tie at `θ` is broken by the lexicographic sign of the vector
`(⟪x₂, θ₀ − θ⟫, ⟪x₂, b₁⟫, …, ⟪x₂, b_p⟫)` (`msFrame`, `lexNonneg`), giving the criterion
`m̃(z, θ) = (2y − 1) 1̃_θ(z)` (`msTiltCrit`). This is the pointwise limit of `m_MS(·, θₖ)` along
`θₖ = θ + ε(θ₀ − θ) + ε² b₁ + ⋯ + ε^{p+1} b_p + o(ε^{p+1})`, `ε ↓ 0`, and of `m̃(·, θₖ)` along
the same sequences (`eventually_msTiltInd_eq`). Since the first direction points towards `θ₀`,
the points `θₖ` lie in every convex set that contains `θ` and a ball around `θ₀`; with a
countable dense set this gives pointwise separability on every such set
(`exists_countable_approx_msTilt`), including the balls `‖θ − θ₀‖ ≤ R/rₙ` of the localized classes.

## Main declarations

* `msIndex`, `msCritVec`, `msFrame`, `lexNonneg`, `msTiltInd`, `msTiltCrit`.
* `exists_lex_sign`: the sign of `∑ⱼ cⱼ εʲ⁺¹ + O(ε^{m+1})` for small `ε` is the lexicographic sign
  of `c ≠ 0`.
* `eventually_msTiltInd_eq`: pointwise convergence along the tilted sequences.
* `exists_countable_approx_msTilt`: pointwise separability on convex sets containing a ball
  around `θ₀`; `exists_countable_approx_cubeRootClass_msTilt`: the same for the localized
  classes on the balls `{‖s‖ ≤ R}`, when `Θ` is closed and convex.
* `msEnv`, `abs_msTiltCrit_sub_le_msEnv`: the envelope `d̄^δ(z) = 1(|x₁ + ⟪x₂, θ₀⟫| ≤ ‖x₂‖δ)`.
* `vcDim_msHalfSpace_le`, `vcDim_msTiltSet_le`: the closed half-spaces
  `{x₁ + ⟪x₂, θ⟫ ≥ 0}` and the tilted sets `{1̃_θ = 1}` have VC-dimension at most `dim E + 2`
  (Lemma 2.6.16 and Lemma 2.6.19 (v), (vi) of van der Vaart and Wellner (2023), pp. 210, 214).
* `card_le_of_shatters_subgraph_ite`: a class of functions that equal `a` on a set of a class `𝒜`
  and `b` off it has subgraphs shattering no more points than `𝒜`.
* `exists_uniformEntropyIntegral_msTilt_le`: a common uniform entropy bound for
  `{m̃(·, θ)}` and the classes `𝒟^δ` of increments (Theorem 2.6.7, p. 206).
* `exists_pollard_msTilt`: Pollard's maximal inequality (Pollard (1989), *Asymptotics via
  empirical processes*, Statist. Sci. 4, 341–354, Theorem 4.2, in the forms used in the
  Supplemental Material, pp. 1, 4–5) for these classes, proved from the library's Theorem 2.14.1.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The criterion -/

section Criterion

/-- The index `x₁ + ⟪x₂, θ⟫` of the maximum score criterion, `z = (y, x₁, x₂)`. -/
def msIndex (θ : E) (z : Bool × ℝ × E) : ℝ := z.2.1 + ⟪z.2.2, θ⟫

/-- The maximum score criterion `m_MS(z, θ) = (2y − 1) 1(x₁ + ⟪x₂, θ⟫ ≥ 0)` of Section 4.1
(p. 2212), `z = (y, x₁, x₂)`, with `y` coded as a `Bool` (`true` for `y = 1`). -/
noncomputable def msCritVec (θ : E) (z : Bool × ℝ × E) : ℝ :=
  boolSign z.1 * if 0 ≤ msIndex θ z then 1 else 0

/-- Lexicographic nonnegativity of a finite vector: its first nonzero coordinate, if any, is
positive. -/
def lexNonneg {m : ℕ} (c : Fin m → ℝ) : Prop := ∀ j, (∀ i < j, c i = 0) → 0 ≤ c j

/-- The directions `θ₀ − θ, b₁, …, b_k` (`b` the basis `Module.finBasis`) along which the
ties at `θ` are broken. -/
noncomputable def msFrame (θ0 θ : E) : Fin (Module.finrank ℝ E + 1) → E :=
  Fin.cons (θ0 - θ) (Module.finBasis ℝ E)

/-- The tilted indicator `1̃_θ(z)`: `1(x₁ + ⟪x₂, θ⟫ > 0)`, with a tie `x₁ + ⟪x₂, θ⟫ = 0` counted
as `1` exactly when `(⟪x₂, θ₀ − θ⟫, ⟪x₂, b₁⟫, …, ⟪x₂, b_k⟫)` is lexicographically nonnegative. -/
noncomputable def msTiltInd (θ0 θ : E) (z : Bool × ℝ × E) : ℝ := by
  classical
  exact if 0 < msIndex θ z then 1
    else if msIndex θ z = 0 ∧ lexNonneg (fun j => ⟪z.2.2, msFrame θ0 θ j⟫) then 1 else 0

/-- The tilted criterion `m̃(z, θ) = (2y − 1) 1̃_θ(z)`; it equals `m_MS(z, θ)` off the ties. -/
noncomputable def msTiltCrit (θ0 θ : E) (z : Bool × ℝ × E) : ℝ :=
  boolSign z.1 * msTiltInd θ0 θ z

theorem msTiltInd_eq_zero_or_one (θ0 θ : E) (z : Bool × ℝ × E) :
    msTiltInd θ0 θ z = 0 ∨ msTiltInd θ0 θ z = 1 := by
  unfold msTiltInd; split_ifs <;> simp

theorem msTiltInd_of_pos {θ0 θ : E} {z : Bool × ℝ × E} (h : 0 < msIndex θ z) :
    msTiltInd θ0 θ z = 1 := by
  unfold msTiltInd; rw [ite_eq_left h]

theorem msTiltInd_of_neg {θ0 θ : E} {z : Bool × ℝ × E} (h : msIndex θ z < 0) :
    msTiltInd θ0 θ z = 0 := by
  unfold msTiltInd; rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (fun h' => h.ne h'.1)]

theorem msTiltInd_of_ne_zero {θ0 θ : E} {z : Bool × ℝ × E} (h : msIndex θ z ≠ 0) :
    msTiltInd θ0 θ z = if 0 < msIndex θ z then 1 else 0 := by
  rcases h.lt_or_gt with h' | h'
  · rw [msTiltInd_of_neg h', ite_eq_right (not_lt.2 h'.le)]
  · rw [msTiltInd_of_pos h', ite_eq_left h']

theorem abs_msTiltCrit_le_one (θ0 θ : E) (z : Bool × ℝ × E) : |msTiltCrit θ0 θ z| ≤ 1 := by
  unfold msTiltCrit
  rw [abs_mul, abs_boolSign, one_mul]
  rcases msTiltInd_eq_zero_or_one θ0 θ z with h | h <;> rw [h] <;> simp

omit [FiniteDimensional ℝ E] in
theorem abs_msCritVec_le_one (θ : E) (z : Bool × ℝ × E) : |msCritVec θ z| ≤ 1 := by
  unfold msCritVec
  rw [abs_mul, abs_boolSign, one_mul]
  split_ifs <;> simp

/-- Off the ties the two criteria agree. -/
theorem msTiltCrit_eq_msCritVec {θ0 θ : E} {z : Bool × ℝ × E} (h : msIndex θ z ≠ 0) :
    msTiltCrit θ0 θ z = msCritVec θ z := by
  unfold msTiltCrit msCritVec
  rw [msTiltInd_of_ne_zero h]
  congr 1
  by_cases h' : 0 < msIndex θ z
  · rw [ite_eq_left h', ite_eq_left h'.le]
  · rw [ite_eq_right h', ite_eq_right (fun h'' => h' (lt_of_le_of_ne h'' h.symm))]

/-- The tilted criterion as a function of the indicator of `{1̃_θ = 1}`. -/
theorem msTiltCrit_eq_ite (θ0 θ : E) (z : Bool × ℝ × E) :
    msTiltCrit θ0 θ z = if z ∈ {z | msTiltInd θ0 θ z = 1} then boolSign z.1 else 0 := by
  unfold msTiltCrit
  rcases msTiltInd_eq_zero_or_one θ0 θ z with h | h <;> simp [h]

end Criterion

/-! ### Lexicographic signs of polynomials -/

section Lex

/-- **The sign of a polynomial with a lexicographic leading coefficient**: for `c ≠ 0` in
`ℝᵐ` and `C ≥ 0` there is `ε₁ > 0` such that for `0 < ε < ε₁` and `|r| ≤ C ε^{m+1}`,
`p = ∑ⱼ cⱼ ε^{j+1} + r` is nonzero, and positive exactly when `c` is lexicographically
nonnegative. -/
theorem exists_lex_sign {m : ℕ} {c : Fin m → ℝ} (hc : ∃ j, c j ≠ 0) (C : ℝ) :
    ∃ ε1 > 0, ∀ ε : ℝ, 0 < ε → ε < ε1 → ∀ r : ℝ, |r| ≤ C * ε ^ (m + 1) →
      (∑ j, c j * ε ^ ((j : ℕ) + 1)) + r ≠ 0 ∧
        (0 < (∑ j, c j * ε ^ ((j : ℕ) + 1)) + r ↔ lexNonneg c) := by
  classical
  -- the first nonzero coordinate
  have hex : ∃ n : ℕ, ∃ h : n < m, c ⟨n, h⟩ ≠ 0 := by
    obtain ⟨j, hj⟩ := hc; exact ⟨j, j.2, hj⟩
  set n0 := Nat.find hex with hn0
  obtain ⟨hn0m, hcn0⟩ := Nat.find_spec hex
  set j0 : Fin m := ⟨n0, hn0m⟩ with hj0
  have hbefore : ∀ i : Fin m, i < j0 → c i = 0 := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex (show (i : ℕ) < n0 from hi) ⟨i.2, hne⟩
  -- the lexicographic sign is the sign of `c j0`
  have hlex : lexNonneg c ↔ 0 < c j0 := by
    constructor
    · intro h; exact lt_of_le_of_ne (h j0 hbefore) (Ne.symm hcn0)
    · intro h j hj
      rcases lt_trichotomy j j0 with hjj | hjj | hjj
      · rw [hbefore j hjj]
      · rw [hjj]; exact h.le
      · exact absurd (hj j0 hjj) hcn0
  set A : ℝ := (∑ j, |c j|) + |C| + 1 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min 1 (|c j0| / A), lt_min one_pos (div_pos (abs_pos.2 hcn0) hA0),
    fun ε hε hε1 r hr => ?_⟩
  have hε1' : ε < 1 := lt_of_lt_of_le hε1 (min_le_left _ _)
  have hεA : ε * A < |c j0| := by
    have := lt_of_lt_of_le hε1 (min_le_right _ _)
    rwa [lt_div_iff₀ hA0] at this
  -- the remainder after the leading term
  have hrest : |(∑ j, c j * ε ^ ((j : ℕ) + 1)) + r - c j0 * ε ^ (n0 + 1)| ≤
      (A - 1) * ε ^ (n0 + 2) := by
    have hsum : (∑ j, c j * ε ^ ((j : ℕ) + 1)) - c j0 * ε ^ (n0 + 1) =
        ∑ j ∈ Finset.univ.filter (fun j => j0 < j), c j * ε ^ ((j : ℕ) + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j0 < j)]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j0 < j), c j * ε ^ ((j : ℕ) + 1) =
          c j0 * ε ^ (n0 + 1) := by
        rw [Finset.sum_eq_single j0]
        · intro j hj hne
          have hj' : j < j0 := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hne
          rw [hbefore j hj', zero_mul]
        · intro h
          exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j0, lt_irrefl j0⟩) h
      rw [h2]; ring
    have hbound : ∀ j ∈ Finset.univ.filter (fun j => j0 < j),
        |c j * ε ^ ((j : ℕ) + 1)| ≤ |c j| * ε ^ (n0 + 2) := by
      intro j hj
      have hjn : n0 + 2 ≤ (j : ℕ) + 1 := by
        have := (Finset.mem_filter.1 hj).2
        have : n0 < (j : ℕ) := this
        omega
      rw [abs_mul, abs_of_pos (pow_pos hε _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1'.le hjn) (abs_nonneg _)
    have hr' : |r| ≤ |C| * ε ^ (n0 + 2) := by
      refine hr.trans ?_
      have hmn : n0 + 2 ≤ m + 1 := by omega
      calc C * ε ^ (m + 1) ≤ |C| * ε ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hε.le _)
        _ ≤ |C| * ε ^ (n0 + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1'.le hmn) (abs_nonneg _)
    calc |(∑ j, c j * ε ^ ((j : ℕ) + 1)) + r - c j0 * ε ^ (n0 + 1)|
        = |(∑ j ∈ Finset.univ.filter (fun j => j0 < j), c j * ε ^ ((j : ℕ) + 1)) + r| := by
          rw [show (∑ j, c j * ε ^ ((j : ℕ) + 1)) + r - c j0 * ε ^ (n0 + 1) =
            ((∑ j, c j * ε ^ ((j : ℕ) + 1)) - c j0 * ε ^ (n0 + 1)) + r by ring, hsum]
      _ ≤ |∑ j ∈ Finset.univ.filter (fun j => j0 < j), c j * ε ^ ((j : ℕ) + 1)| + |r| :=
          abs_add_le _ _
      _ ≤ (∑ j ∈ Finset.univ.filter (fun j => j0 < j), |c j| * ε ^ (n0 + 2)) +
            |C| * ε ^ (n0 + 2) :=
          add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbound)) hr'
      _ ≤ (∑ j, |c j| * ε ^ (n0 + 2)) + |C| * ε ^ (n0 + 2) := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j => j0 < j)
            Finset.univ) (f := fun j => |c j| * ε ^ (n0 + 2)) fun _ _ _ => by positivity
          linarith
      _ = (A - 1) * ε ^ (n0 + 2) := by rw [← Finset.sum_mul, hA]; ring
  -- the leading term dominates
  have hdom : (A - 1) * ε ^ (n0 + 2) < |c j0 * ε ^ (n0 + 1)| := by
    rw [abs_mul, abs_of_pos (pow_pos hε _), pow_succ]
    have hp := pow_pos hε (n0 + 1)
    have : (A - 1) * ε < |c j0| := by nlinarith
    calc (A - 1) * (ε ^ (n0 + 1) * ε) = ((A - 1) * ε) * ε ^ (n0 + 1) := by ring
      _ < |c j0| * ε ^ (n0 + 1) := mul_lt_mul_of_pos_right this hp
  set p := (∑ j, c j * ε ^ ((j : ℕ) + 1)) + r
  have hp := abs_le.1 (hrest.trans hdom.le)
  have hpow := pow_pos hε (n0 + 1)
  rcases lt_or_gt_of_ne hcn0 with hneg | hpos
  · have hl : c j0 * ε ^ (n0 + 1) < 0 := mul_neg_of_neg_of_pos hneg hpow
    rw [abs_of_neg hl] at hdom
    have hpneg : p < 0 := by linarith [abs_le.1 hrest]
    refine ⟨hpneg.ne, ?_⟩
    rw [hlex]
    exact ⟨fun h => absurd h (not_lt.2 hpneg.le), fun h => absurd h (not_lt.2 hneg.le)⟩
  · have hl : 0 < c j0 * ε ^ (n0 + 1) := mul_pos hpos hpow
    rw [abs_of_pos hl] at hdom
    have hppos : 0 < p := by linarith [abs_le.1 hrest]
    exact ⟨hppos.ne', ⟨fun _ => hlex.2 hpos, fun _ => hppos⟩⟩

end Lex

/-! ### Tilted sequences -/

section Approx

/-- A nonzero `x₂` has a nonzero coordinate along the frame `θ₀ − θ, b₁, …, b_p`. -/
theorem exists_inner_msFrame_ne_zero (θ0 θ : E) {v : E} (hv : v ≠ 0) :
    ∃ j, ⟪v, msFrame θ0 θ j⟫ ≠ 0 := by
  by_contra h
  push Not at h
  refine hv (InnerProductSpace.ext_inner_right_basis (Module.finBasis ℝ E) fun i => ?_)
  have := h i.succ
  simpa [msFrame] using this

/-- The tilted path `θ + ∑ⱼ ε^{j+1} wⱼ` with the frame `w = (θ₀ − θ, b₁, …, b_k)`. -/
noncomputable def msPath (θ0 θ : E) (ε : ℝ) : E :=
  θ + ∑ j : Fin (Module.finrank ℝ E + 1), ε ^ ((j : ℕ) + 1) • msFrame θ0 θ j

omit [FiniteDimensional ℝ E] in
theorem msIndex_eq_add (θ θ' : E) (z : Bool × ℝ × E) :
    msIndex θ' z = msIndex θ z + ⟪z.2.2, θ' - θ⟫ := by
  unfold msIndex; rw [inner_sub_right]; ring

theorem inner_msPath_sub (θ0 θ : E) (ε : ℝ) (v : E) :
    ⟪v, msPath θ0 θ ε - θ⟫ = ∑ j, ⟪v, msFrame θ0 θ j⟫ * ε ^ ((j : ℕ) + 1) := by
  unfold msPath
  rw [add_sub_cancel_left, inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]

theorem continuous_msPath (θ0 θ : E) : Continuous (msPath θ0 θ) := by
  unfold msPath; fun_prop

theorem msPath_zero (θ0 θ : E) : msPath θ0 θ 0 = θ := by
  simp [msPath]

/-- **Convergence along tilted sequences**: if `uₖ` is within `εₖ^{k+2}` of the tilted path at
`εₖ ↓ 0`, then for every `z`, eventually `1̃_{uₖ}(z) = 1̃_θ(z)` and
`1(x₁ + ⟪x₂, uₖ⟫ ≥ 0) = 1̃_θ(z)`. -/
theorem eventually_msTiltInd_eq (θ0 θ : E) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0))
    {u : ℕ → E} (hu : ∀ k, ‖u k - msPath θ0 θ (ε k)‖ ≤ ε k ^ (Module.finrank ℝ E + 1 + 1))
    (z : Bool × ℝ × E) :
    ∀ᶠ k in atTop, msTiltInd θ0 (u k) z = msTiltInd θ0 θ z ∧
      (if 0 ≤ msIndex (u k) z then (1 : ℝ) else 0) = msTiltInd θ0 θ z := by
  classical
  set m := Module.finrank ℝ E + 1
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hε
  have hεpos : ∀ᶠ k in atTop, 0 < ε k := eventually_mem_of_tendsto_nhdsWithin hε
  have hdiff : Tendsto (fun k => u k - msPath θ0 θ (ε k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hε0.pow (m + 1)))
    exact Eventually.of_forall hu
  have hpath : Tendsto (fun k => msPath θ0 θ (ε k)) atTop (𝓝 θ) := by
    have := ((continuous_msPath θ0 θ).tendsto 0).comp hε0
    rwa [msPath_zero] at this
  have huθ : Tendsto u atTop (𝓝 θ) := by
    have := hdiff.add hpath
    simpa using this
  have hidx : Tendsto (fun k => msIndex (u k) z) atTop (𝓝 (msIndex θ z)) := by
    unfold msIndex
    exact tendsto_const_nhds.add (tendsto_const_nhds.inner huθ)
  rcases lt_trichotomy (msIndex θ z) 0 with hneg | hzero | hpos
  · filter_upwards [hidx.eventually (gt_mem_nhds hneg)] with k hk
    rw [msTiltInd_of_neg hneg, msTiltInd_of_neg hk, ite_eq_right (not_le.2 hk)]
    exact ⟨rfl, rfl⟩
  · by_cases hv : z.2.2 = 0
    · -- `x₂ = 0`: the index does not depend on the parameter
      have hconst : ∀ θ', msIndex θ' z = msIndex θ z := fun θ' => by
        simp [msIndex, hv]
      have hlex : ∀ θ', lexNonneg (fun j => ⟪z.2.2, msFrame θ0 θ' j⟫) := fun θ' j _ => by
        simp [hv]
      have hone : ∀ θ', msTiltInd θ0 θ' z = 1 := by
        intro θ'
        unfold msTiltInd
        rw [hconst, hzero, ite_eq_right (lt_irrefl 0), ite_eq_left ⟨rfl, hlex _⟩]
      refine Eventually.of_forall fun k => ?_
      rw [hone, hone, hconst, hzero, ite_eq_left le_rfl]
      exact ⟨rfl, rfl⟩
    · -- a tie with `x₂ ≠ 0`: the lexicographic sign decides
      obtain ⟨ε1, hε1, hsign⟩ := exists_lex_sign (exists_inner_msFrame_ne_zero θ0 θ hv)
        ‖z.2.2‖
      have hT : msTiltInd θ0 θ z =
          if lexNonneg (fun j => ⟪z.2.2, msFrame θ0 θ j⟫) then 1 else 0 := by
        unfold msTiltInd
        rw [hzero, ite_eq_right (lt_irrefl 0)]
        by_cases hl : lexNonneg (fun j => ⟪z.2.2, msFrame θ0 θ j⟫)
        · rw [ite_eq_left ⟨rfl, hl⟩, ite_eq_left hl]
        · rw [ite_eq_right (fun h => hl h.2), ite_eq_right hl]
      filter_upwards [hεpos, hε0.eventually (gt_mem_nhds hε1)] with k hk hk1
      have hrep : msIndex (u k) z = (∑ j, ⟪z.2.2, msFrame θ0 θ j⟫ * ε k ^ ((j : ℕ) + 1)) +
          ⟪z.2.2, u k - msPath θ0 θ (ε k)⟫ := by
        rw [msIndex_eq_add θ, hzero, zero_add, ← inner_msPath_sub θ0 θ (ε k), ← inner_add_right]
        congr 1; abel
      have hr : |⟪z.2.2, u k - msPath θ0 θ (ε k)⟫| ≤ ‖z.2.2‖ * ε k ^ (m + 1) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _))
      obtain ⟨hne, hiff⟩ := hsign (ε k) hk hk1 _ hr
      rw [← hrep] at hne hiff
      rw [msTiltInd_of_ne_zero hne, hT]
      by_cases hl : lexNonneg (fun j => ⟪z.2.2, msFrame θ0 θ j⟫)
      · rw [ite_eq_left (hiff.2 hl), ite_eq_left hl, ite_eq_left (hiff.2 hl).le]
        exact ⟨rfl, rfl⟩
      · have hnp : ¬ 0 < msIndex (u k) z := fun h => hl (hiff.1 h)
        have hnn : ¬ 0 ≤ msIndex (u k) z := fun h => hnp (lt_of_le_of_ne h (Ne.symm hne))
        rw [ite_eq_right hnp, ite_eq_right hl, ite_eq_right hnn]; exact ⟨rfl, rfl⟩
  · filter_upwards [hidx.eventually (lt_mem_nhds hpos)] with k hk
    rw [msTiltInd_of_pos hpos, msTiltInd_of_pos hk, ite_eq_left hk.le]
    exact ⟨rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Points of a convex set `C ⊇ ball θ₀ η` near the segment from `θ ∈ C` towards `θ₀`:
`(1 − ε)θ + εθ₀ + v ∈ C` for `0 < ε ≤ 1` and `‖v‖ < εη`. -/
theorem convex_add_mem_of_ball_subset {C : Set E} (hC : Convex ℝ C) {θ0 θ : E} {η : ℝ}
    (hball : ball θ0 η ⊆ C) (hθ : θ ∈ C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {v : E}
    (hv : ‖v‖ < ε * η) : (1 - ε) • θ + ε • θ0 + v ∈ C := by
  have hmem : θ0 + ε⁻¹ • v ∈ C := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hε), inv_mul_lt_iff₀ hε]
    exact hv
  have h := hC hθ hmem (by linarith : (0 : ℝ) ≤ 1 - ε) hε.le (by ring)
  convert h using 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_assoc]

/-- The tilted path in terms of the segment towards `θ₀`:
`msPath θ₀ θ ε = (1 − ε)θ + εθ₀ + ∑ⱼ ε^{j+2} bⱼ`. -/
theorem msPath_eq (θ0 θ : E) (ε : ℝ) :
    msPath θ0 θ ε = (1 - ε) • θ + ε • θ0 +
      ∑ j : Fin (Module.finrank ℝ E), ε ^ ((j : ℕ) + 2) • Module.finBasis ℝ E j := by
  unfold msPath msFrame
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add, pow_one]
  rw [smul_sub, sub_smul, one_smul]
  abel

/-- **Pointwise separability of the tilted criterion on convex sets**: for a convex `C` with
`ball θ₀ η ⊆ C` and an open `O`, there is a countable `S ⊆ C ∩ O` such that every `θ ∈ C ∩ O` is
the limit of some `uₖ ∈ S` with `1̃_{uₖ}(z) = 1̃_θ(z)` eventually, for every `z`. -/
theorem exists_countable_approx_msTilt (θ0 : E) {C : Set E} (hC : Convex ℝ C) {η : ℝ}
    (hη : 0 < η) (hball : ball θ0 η ⊆ C) {O : Set E} (hO : IsOpen O) :
    ∃ S ⊆ C ∩ O, S.Countable ∧ ∀ θ ∈ C ∩ O, ∃ u : ℕ → E, (∀ k, u k ∈ S) ∧
      Tendsto u atTop (𝓝 θ) ∧ ∀ z, ∀ᶠ k in atTop, msTiltInd θ0 (u k) z = msTiltInd θ0 θ z := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  refine ⟨D ∩ (C ∩ O), inter_subset_right, hDc.mono inter_subset_left, fun θ hθ => ?_⟩
  set m := Module.finrank ℝ E + 1
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO θ hθ.2
  set W : ℝ := ∑ j, ‖msFrame θ0 θ j‖ with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set a : ℝ := min (1 / 2) (min (η / (2 * (W + 1))) (ρ / (2 * (W + 1)))) with ha
  have ha0 : 0 < a := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set ε : ℕ → ℝ := fun k => a / ((k : ℝ) + 1) with hεdef
  have hεpos : ∀ k, 0 < ε k := fun k => div_pos ha0 (by positivity)
  have hεa : ∀ k, ε k ≤ a := fun k => div_le_self ha0.le (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  have hε1 : ∀ k, ε k ≤ 1 / 2 := fun k => (hεa k).trans (min_le_left _ _)
  have hεη : ∀ k, ε k * (W + 1) < η := fun k => by
    have h1 := (hεa k).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : η / (2 * (W + 1)) * (W + 1) = η / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ W + 1)]
  have hερ : ∀ k, ε k * (W + 1) < ρ := fun k => by
    have h1 := (hεa k).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ρ / (2 * (W + 1)) * (W + 1) = ρ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ W + 1)]
  -- every point of the small ball around the path lies in `C ∩ O`
  have hpow : ∀ k, ε k ^ (m + 1) ≤ ε k ^ 2 := fun k =>
    pow_le_pow_of_le_one (hεpos k).le (by linarith [hε1 k]) (by omega)
  have hpathθ : ∀ k, ‖msPath θ0 θ (ε k) - θ‖ ≤ ε k * W := by
    intro k
    unfold msPath
    rw [add_sub_cancel_left, hW, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (hεpos k) _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ε k ^ ((j : ℕ) + 1) ≤ ε k ^ 1 :=
          pow_le_pow_of_le_one (hεpos k).le (by linarith [hε1 k]) (by omega)
      _ = ε k := pow_one _
  have hWs : ∑ j : Fin (Module.finrank ℝ E), ‖Module.finBasis ℝ E j‖ ≤ W := by
    rw [hW, Fin.sum_univ_succ]
    have : ∑ j : Fin (Module.finrank ℝ E), ‖msFrame θ0 θ j.succ‖ =
        ∑ j : Fin (Module.finrank ℝ E), ‖Module.finBasis ℝ E j‖ := by
      simp [msFrame]
    rw [this]; linarith [norm_nonneg (msFrame θ0 θ 0)]
  have hsub : ∀ k, ball (msPath θ0 θ (ε k)) (ε k ^ (m + 1)) ⊆ C ∩ O := by
    intro k y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hy2 : ‖y - msPath θ0 θ (ε k)‖ < ε k ^ 2 := lt_of_lt_of_le hy (hpow k)
    refine ⟨?_, hρO ?_⟩
    · -- membership in `C`
      set v : E := ∑ j : Fin (Module.finrank ℝ E), ε k ^ ((j : ℕ) + 2) • Module.finBasis ℝ E j
        + (y - msPath θ0 θ (ε k)) with hvdef
      have hy' : y = (1 - ε k) • θ + ε k • θ0 + v := by
        rw [hvdef, ← add_assoc, ← msPath_eq]; abel
      have hvb : ‖∑ j : Fin (Module.finrank ℝ E), ε k ^ ((j : ℕ) + 2) •
          Module.finBasis ℝ E j‖ ≤ ε k ^ 2 * W := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin (Module.finrank ℝ E), ‖ε k ^ ((j : ℕ) + 2) • Module.finBasis ℝ E j‖
            ≤ ∑ j : Fin (Module.finrank ℝ E), ε k ^ 2 * ‖Module.finBasis ℝ E j‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (hεpos k) _)]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (hεpos k).le
                (by linarith [hε1 k]) (by omega)) (norm_nonneg _)
          _ = ε k ^ 2 * ∑ j : Fin (Module.finrank ℝ E), ‖Module.finBasis ℝ E j‖ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ε k ^ 2 * W := mul_le_mul_of_nonneg_left hWs (by positivity)
      have hv : ‖v‖ < ε k * η := by
        calc ‖v‖ ≤ ε k ^ 2 * W + ε k ^ 2 := (norm_add_le _ _).trans
              (add_le_add hvb hy2.le)
          _ = ε k * (ε k * (W + 1)) := by ring
          _ < ε k * η := mul_lt_mul_of_pos_left (hεη k) (hεpos k)
      rw [hy']
      exact convex_add_mem_of_ball_subset hC hball hθ.1 (hεpos k) (by linarith [hε1 k]) hv
    · -- membership in `O`
      rw [mem_ball, dist_eq_norm]
      have hεk2 : ε k ^ 2 ≤ ε k := by nlinarith [hεpos k, hε1 k]
      calc ‖y - θ‖ = ‖(y - msPath θ0 θ (ε k)) + (msPath θ0 θ (ε k) - θ)‖ := by
            congr 1; abel
        _ ≤ ε k ^ 2 + ε k * W := (norm_add_le _ _).trans (add_le_add hy2.le (hpathθ k))
        _ ≤ ε k * (W + 1) := by nlinarith
        _ < ρ := hερ k
  have hex : ∀ k, ∃ d ∈ D, d ∈ ball (msPath θ0 θ (ε k)) (ε k ^ (m + 1)) := fun k =>
    hDd.exists_mem_open isOpen_ball ⟨_, mem_ball_self (pow_pos (hεpos k) _)⟩
  choose u huD hub using hex
  have hu : ∀ k, ‖u k - msPath θ0 θ (ε k)‖ ≤ ε k ^ (m + 1) := fun k => by
    have := hub k; rw [mem_ball, dist_eq_norm] at this; exact this.le
  have hεt : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hεpos⟩
    have := (tendsto_const_nhds (x := a)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [hεdef] using this
  refine ⟨u, fun k => ⟨huD k, hsub k (hub k)⟩, ?_, fun z =>
    (eventually_msTiltInd_eq θ0 θ hεt hu z).mono fun k hk => hk.1⟩
  -- convergence of `uₖ`
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hεt
  have hpath : Tendsto (fun k => msPath θ0 θ (ε k)) atTop (𝓝 θ) := by
    have := ((continuous_msPath θ0 θ).tendsto 0).comp hε0
    rwa [msPath_zero] at this
  have hdiff : Tendsto (fun k => u k - msPath θ0 θ (ε k)) atTop (𝓝 0) :=
    squeeze_zero_norm hu (by simpa using hε0.pow (m + 1))
  simpa using hdiff.add hpath

end Approx

/-! ### VC-dimension -/

section VC

/-- The closed half-space `{x₁ + ⟪x₂, θ⟫ ≥ 0}`. -/
def msHalfSpace (θ : E) : Set (Bool × ℝ × E) := {z | 0 ≤ msIndex θ z}

/-- The set `{1̃_θ = 1}` of the tilted criterion. -/
def msTiltSet (θ0 θ : E) : Set (Bool × ℝ × E) := {z | msTiltInd θ0 θ z = 1}

noncomputable instance (θ0 θ : E) : DecidablePred (· ∈ msTiltSet θ0 θ) := fun z =>
  inferInstanceAs (Decidable (msTiltInd θ0 θ z = 1))

/-- The linear map `(a, θ) ↦ (z ↦ a x₁ + ⟪x₂, θ⟫)`. -/
noncomputable def msLinFun : (ℝ × E) →ₗ[ℝ] (Bool × ℝ × E → ℝ) where
  toFun p z := p.1 * z.2.1 + ⟪z.2.2, p.2⟫
  map_add' p q := by
    funext z
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, Pi.add_apply]
    ring
  map_smul' c p := by
    funext z
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
      RingHom.id_apply, Pi.smul_apply]
    ring

/-- **The closed half-spaces form a VC-class** of dimension at most `dim E + 2`: they are
complements of preimages of subgraphs of a vector space of functions of dimension at most
`dim E + 1` (Lemma 2.6.16, p. 210, and Lemma 2.6.19 (i), (v), p. 213). -/
theorem vcDim_msHalfSpace_le :
    vcDim (range (msHalfSpace (E := E))) ≤ (Module.finrank ℝ E + 2 : ℕ) := by
  have hfin : Module.finrank ℝ (LinearMap.range (msLinFun (E := E))) ≤
      Module.finrank ℝ E + 1 := by
    have := LinearMap.finrank_range_le (msLinFun (E := E))
    rw [Module.finrank_prod, Module.finrank_self] at this
    omega
  have hsub : range (msHalfSpace (E := E)) ⊆
      compl '' (Set.preimage (fun z : Bool × ℝ × E => (z, (0 : ℝ))) ''
        (subgraph '' (LinearMap.range (msLinFun (E := E)) : Set (Bool × ℝ × E → ℝ)))) := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨_, ⟨_, ⟨msLinFun (-1, -θ), LinearMap.mem_range_self _ _, rfl⟩, rfl⟩, ?_⟩
    ext z
    simp only [msHalfSpace, msIndex, mem_compl_iff, mem_preimage, subgraph, mem_ofPred_eq,
      msLinFun, LinearMap.coe_mk, AddHom.coe_mk, inner_neg_right]
    constructor <;> intro h <;> linarith
  set V := LinearMap.range (msLinFun (E := E)) with hV
  calc vcDim (range (msHalfSpace (E := E)))
      ≤ vcDim (compl '' (Set.preimage (fun z : Bool × ℝ × E => (z, (0 : ℝ))) ''
          (subgraph '' (V : Set (Bool × ℝ × E → ℝ))))) := vcDim_mono hsub
    _ = vcDim (Set.preimage (fun z : Bool × ℝ × E => (z, (0 : ℝ))) ''
          (subgraph '' (V : Set (Bool × ℝ × E → ℝ)))) := vcDim_compl
    _ ≤ vcDim (subgraph '' (V : Set (Bool × ℝ × E → ℝ))) := vcDim_preimage_le _
    _ ≤ (Module.finrank ℝ V + 1 : ℕ) := vcDim_subgraph_le_finrank _
    _ ≤ (Module.finrank ℝ E + 2 : ℕ) := by exact_mod_cast (by omega)

/-- **The tilted sets form a VC-class** of dimension at most `dim E + 2`: each `{1̃_θ = 1}` is
the pointwise limit of closed half-spaces along the tilted path (Lemma 2.6.19 (vi), p. 214). -/
theorem vcDim_msTiltSet_le (θ0 : E) :
    vcDim (range (msTiltSet θ0)) ≤ (Module.finrank ℝ E + 2 : ℕ) := by
  refine le_trans ?_ ((vcDim_seqClosure_indicator _).le.trans vcDim_msHalfSpace_le)
  refine vcDim_mono ?_
  rintro _ ⟨θ, rfl⟩
  simp only [mem_ofPred_eq]
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hεt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity⟩
  have hu : ∀ k, ‖msPath θ0 θ (ε k) - msPath θ0 θ (ε k)‖ ≤
      ε k ^ (Module.finrank ℝ E + 1 + 1) := fun k => by
    rw [sub_self, norm_zero]
    exact pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)) _
  refine ⟨fun k => indicatorFun (msHalfSpace (msPath θ0 θ (ε k))),
    fun k => mem_image_of_mem _ (mem_range_self _), ?_⟩
  refine tendsto_pi_nhds.2 fun z => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_msTiltInd_eq θ0 θ hεt hu z] with k hk
  have h1 : indicatorFun (msTiltSet θ0 θ) z = msTiltInd θ0 θ z := by
    simp only [indicatorFun, msTiltSet, Set.indicator, mem_ofPred_eq, Pi.one_apply]
    rcases msTiltInd_eq_zero_or_one θ0 θ z with h | h <;> simp [h]
  have h2 : indicatorFun (msHalfSpace (msPath θ0 θ (ε k))) z =
      if 0 ≤ msIndex (msPath θ0 θ (ε k)) z then 1 else 0 := by
    simp only [indicatorFun, msHalfSpace, Set.indicator, mem_ofPred_eq, Pi.one_apply]
    exact if_congr Iff.rfl rfl rfl
  rw [h1, h2, hk.2]

omit [FiniteDimensional ℝ E] in
/-- **Subgraphs of a class of two-valued switches**: if `gᵢ = a` on `Aᵢ` and `gᵢ = b` off `Aᵢ`,
for fixed `a`, `b`, then a set shattered by the subgraphs of `{gᵢ}` has at most `vcDim {Aᵢ}`
points: each shattered point's membership is a nonconstant function of the bit `1(x ∈ Aᵢ)`. -/
theorem card_le_of_shatters_subgraph_ite {𝒳 ι : Type*} (A : ι → Set 𝒳) (a b : 𝒳 → ℝ)
    [∀ i, DecidablePred (· ∈ A i)] {s : Finset (𝒳 × ℝ)}
    (hs : Shatters (subgraph '' range fun i z => if z ∈ A i then a z else b z) s) :
    (s.card : ℕ∞) ≤ vcDim (range A) := by
  classical
  set g : ι → 𝒳 → ℝ := fun i z => if z ∈ A i then a z else b z with hg
  set M : 𝒳 × ℝ → Prop → Prop := fun p P => p.2 < if P then a p.1 else b p.1 with hM
  have hmem : ∀ i p, p ∈ subgraph (g i) ↔ M p (p.1 ∈ A i) := fun i p => by
    simp only [subgraph, mem_ofPred_eq, hg, hM]
    constructor <;> intro h <;> convert h using 2
  -- every shattered point switches with the bit
  have hswitch : ∀ p ∈ s, ¬ (M p True ↔ M p False) := by
    intro p hp hiff
    obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hi⟩ := hs {p} (Finset.singleton_subset_iff.2 hp)
    obtain ⟨_, ⟨_, ⟨i', rfl⟩, rfl⟩, hi'⟩ := hs ∅ (Finset.empty_subset _)
    have h1 : p ∈ subgraph (g i) := by
      have : p ∈ (s : Set (𝒳 × ℝ)) ∩ subgraph (g i) := by rw [hi]; simp
      exact this.2
    have h2 : p ∉ subgraph (g i') := by
      intro h
      have : p ∈ (s : Set (𝒳 × ℝ)) ∩ subgraph (g i') := ⟨hp, h⟩
      rw [hi'] at this; simp at this
    rw [hmem] at h1 h2
    have key : ∀ P : Prop, M p P ↔ M p True := fun P => by
      by_cases hP : P
      · simp only [hP]
      · simp only [hP, hiff]
    exact h2 ((key _).2 ((key _).1 h1))
  refine card_le_vcDim_of_forall (e := Prod.fst) fun t ht => ?_
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hi⟩ :=
    hs (s.filter fun p => M p (p ∈ t)) (Finset.filter_subset _ _)
  refine ⟨A i, mem_range_self i, fun p hp => ?_⟩
  have hp1 : p ∈ subgraph (g i) ↔ M p (p ∈ t) := by
    have : p ∈ (s : Set (𝒳 × ℝ)) ∩ subgraph (g i) ↔
        p ∈ ((s.filter fun p => M p (p ∈ t) : Finset (𝒳 × ℝ)) : Set (𝒳 × ℝ)) := by
      rw [hi]
    simpa [hp] using this
  rw [hmem] at hp1
  have hsw := hswitch p hp
  by_cases h1 : p.1 ∈ A i <;> by_cases h2 : p ∈ t
  · exact iff_of_true h1 h2
  · exfalso; apply hsw
    have e1 : M p (p.1 ∈ A i) ↔ M p True := by simp [h1]
    have e2 : M p (p ∈ t) ↔ M p False := by simp [h2]
    exact e1.symm.trans (hp1.trans e2)
  · exfalso; apply hsw
    have e1 : M p (p.1 ∈ A i) ↔ M p False := by simp [h1]
    have e2 : M p (p ∈ t) ↔ M p True := by simp [h2]
    exact (e2.symm.trans (hp1.symm.trans e1))
  · exact iff_of_false h1 h2

end VC

/-! ### Measurability and envelopes -/

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The set where a finite vector of measurable functions is lexicographically nonnegative is
measurable. -/
theorem measurableSet_lexNonneg {α : Type*} [MeasurableSpace α] {m : ℕ} {g : Fin m → α → ℝ}
    (hg : ∀ j, Measurable (g j)) : MeasurableSet {x | lexNonneg fun j => g j x} := by
  have h1 : {x | lexNonneg fun j => g j x} =
      ⋂ j, ({x | ∀ i < j, g i x = 0}ᶜ ∪ {x | 0 ≤ g j x}) := by
    ext x
    simp only [lexNonneg, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    exact forall_congr' fun j => imp_iff_not_or
  rw [h1]
  refine MeasurableSet.iInter fun j => (MeasurableSet.compl ?_).union
    (measurableSet_le measurable_const (hg j))
  have h2 : {x | ∀ i < j, g i x = 0} = ⋂ i, ⋂ (_ : i < j), {x | g i x = 0} := by
    ext x; simp
  rw [h2]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (hg i) measurable_const

omit [FiniteDimensional ℝ E] in
theorem measurable_msIndex (θ : E) : Measurable (msIndex θ) := by
  have h2 : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have h1 : Measurable fun z : Bool × ℝ × E => z.2.1 := measurable_fst.comp measurable_snd
  exact h1.add ((continuous_id.inner continuous_const).measurable.comp h2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_boolSign_fst_msVec : Measurable fun z : Bool × ℝ × E => boolSign z.1 :=
  (measurable_of_countable boolSign).comp measurable_fst

theorem measurable_msTiltInd (θ0 θ : E) : Measurable (msTiltInd θ0 θ) := by
  classical
  unfold msTiltInd
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_msIndex θ))
    measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_eq_fun (measurable_msIndex θ) measurable_const).inter
    (measurableSet_lexNonneg fun j =>
      (continuous_id.inner continuous_const).measurable.comp
        (show Measurable fun z : Bool × ℝ × E => z.2.2 from measurable_snd.comp measurable_snd))

theorem measurable_msTiltCrit (θ0 θ : E) : Measurable (msTiltCrit θ0 θ) :=
  measurable_boolSign_fst_msVec.mul (measurable_msTiltInd θ0 θ)

omit [FiniteDimensional ℝ E] in
theorem measurable_msCritVec (θ : E) : Measurable (msCritVec θ) :=
  measurable_boolSign_fst_msVec.mul (Measurable.ite
    (measurableSet_le measurable_const (measurable_msIndex θ)) measurable_const measurable_const)

theorem measurableSet_msTiltSet (θ0 θ : E) : MeasurableSet (msTiltSet θ0 θ) :=
  measurableSet_eq_fun (measurable_msTiltInd θ0 θ) measurable_const

/-- The envelope `d̄^δ(z) = 1(|x₁ + ⟪x₂, θ₀⟫| ≤ ‖x₂‖δ)` of the classes `𝒟^δ`. -/
noncomputable def msEnv (θ0 : E) (δ : ℝ) (z : Bool × ℝ × E) : ℝ :=
  if |msIndex θ0 z| ≤ ‖z.2.2‖ * δ then 1 else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem msEnv_nonneg (θ0 : E) (δ : ℝ) (z : Bool × ℝ × E) : 0 ≤ msEnv θ0 δ z := by
  unfold msEnv; split_ifs <;> norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem msEnv_le_one (θ0 : E) (δ : ℝ) (z : Bool × ℝ × E) : msEnv θ0 δ z ≤ 1 := by
  unfold msEnv; split_ifs <;> norm_num

omit [FiniteDimensional ℝ E] in
theorem measurable_msEnv (θ0 : E) (δ : ℝ) : Measurable (msEnv θ0 δ) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_msIndex θ0))
    ((measurable_snd.comp measurable_snd).norm.mul measurable_const)) measurable_const
    measurable_const

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The envelope bounds the increments**: `|m̃(z, θ) − m̃(z, θ')| ≤ 1(|x₁ + ⟪x₂, θ'⟫| ≤ ‖x₂‖δ)`
for `‖θ − θ'‖ ≤ δ`; with `θ' = θ₀` this is `d̄^δ`. -/
theorem abs_msTiltCrit_sub_le_msEnv (θ0 : E) {θ θ' : E} {δ : ℝ} (h : ‖θ - θ'‖ ≤ δ)
    (z : Bool × ℝ × E) : |msTiltCrit θ0 θ z - msTiltCrit θ0 θ' z| ≤ msEnv θ' δ z := by
  by_cases heq : msTiltInd θ0 θ z = msTiltInd θ0 θ' z
  · rw [msTiltCrit, msTiltCrit, heq, sub_self, abs_zero]; exact msEnv_nonneg _ _ _
  have hdiff : |msTiltCrit θ0 θ z - msTiltCrit θ0 θ' z| ≤ 1 := by
    rw [msTiltCrit, msTiltCrit, ← mul_sub, abs_mul, abs_boolSign, one_mul]
    rcases msTiltInd_eq_zero_or_one θ0 θ z with h1 | h1 <;>
      rcases msTiltInd_eq_zero_or_one θ0 θ' z with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hin : |⟪z.2.2, θ - θ'⟫| ≤ ‖z.2.2‖ * δ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have hidx := msIndex_eq_add θ' θ z
  have hbound : |msIndex θ' z| ≤ ‖z.2.2‖ * δ := by
    rcases lt_trichotomy (msIndex θ' z) 0 with hneg | hzero | hpos
    · -- `1̃_{θ'} = 0`, so `1̃_θ = 1` and the index at `θ` is nonnegative
      have h0 := msTiltInd_of_neg (θ0 := θ0) hneg
      have h1 : 0 ≤ msIndex θ z := by
        by_contra hlt
        exact heq (by rw [msTiltInd_of_neg (not_le.1 hlt), h0])
      rw [abs_of_neg hneg]
      linarith [le_abs_self ⟪z.2.2, θ - θ'⟫]
    · rw [hzero, abs_zero]
      have : 0 ≤ ‖θ - θ'‖ := norm_nonneg _
      exact mul_nonneg (norm_nonneg _) (this.trans h)
    · have h0 := msTiltInd_of_pos (θ0 := θ0) hpos
      have h1 : msIndex θ z ≤ 0 := by
        by_contra hlt
        exact heq (by rw [msTiltInd_of_pos (not_le.1 hlt), h0])
      rw [abs_of_pos hpos]
      linarith [neg_abs_le ⟪z.2.2, θ - θ'⟫]
  unfold msEnv
  rw [ite_eq_left hbound]
  exact hdiff

end Measurability

/-! ### Uniform entropy -/

section Entropy

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The tilted criteria as two-valued switches on the tilted sets. -/
theorem range_msTiltCrit_eq (θ0 : E) :
    range (msTiltCrit θ0) = range fun θ z =>
      if z ∈ msTiltSet θ0 θ then boolSign z.1 else (0 : ℝ) := by
  congr 1
  funext θ z
  rw [msTiltCrit_eq_ite]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- The increments `m̃(·, θ) − m̃(·, θ₀)` as two-valued switches on the tilted sets. -/
theorem incrClass_msTiltCrit_subset (Θ : Set E) (θ0 : E) (δ : ℝ) :
    incrClass Θ θ0 (msTiltCrit θ0) δ ⊆ range fun θ z =>
      if z ∈ msTiltSet θ0 θ then boolSign z.1 - msTiltCrit θ0 θ0 z
        else 0 - msTiltCrit θ0 θ0 z := by
  rintro _ ⟨θ, -, rfl⟩
  refine ⟨θ, funext fun z => ?_⟩
  rcases msTiltInd_eq_zero_or_one θ0 θ z with h | h <;> simp [msTiltCrit, msTiltSet, h]

/-- **Uniform entropy of the tilted classes** (Condition CRA (i) and (iii), manageability):
there are `a, b ≥ 0` with `J(x, 𝓕 | 1) ≤ a x⁺ + b √x⁺` for every `𝓕 ⊆ {m̃(·, θ)}` and
`J(x, 𝒟^δ | d̄^δ) ≤ a x⁺ + b √x⁺` for every `Θ`, `δ`, by the VC bound
`uniformEntropyIntegral_le_of_vcSubgraph` (van der Vaart and Wellner (2023), Theorem 2.6.7,
p. 206) with the VC-dimension `dim E + 2` of the tilted sets. -/
theorem exists_uniformEntropyIntegral_msTilt_le (θ0 : E) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (∀ 𝓕 ⊆ range (msTiltCrit θ0), ∀ x : ℝ,
        uniformEntropyIntegral 𝓕 (fun _ => 1) x ≤
          ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0))) ∧
      ∀ (Θ : Set E) (δ x : ℝ), uniformEntropyIntegral (incrClass Θ θ0 (msTiltCrit θ0) δ)
        (msEnv θ0 δ) x ≤ ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)) := by
  classical
  obtain ⟨a, b, ha, hb, h⟩ :=
    uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := Bool × ℝ × E) (Module.finrank ℝ E + 2)
  have hV : ∀ (c d : Bool × ℝ × E → ℝ) (s : Finset ((Bool × ℝ × E) × ℝ)),
      Shatters (subgraph '' range fun θ z => if z ∈ msTiltSet θ0 θ then c z else d z) s →
        s.card ≤ Module.finrank ℝ E + 2 := by
    intro c d s hs
    have := (card_le_of_shatters_subgraph_ite (msTiltSet θ0) c d hs).trans
      (vcDim_msTiltSet_le θ0)
    exact_mod_cast this
  refine ⟨a, b, ha, hb, fun 𝓕 h𝓕 x => ?_, fun Θ δ x => ?_⟩
  · have hbound := h (𝓕 := 𝓕) (F := fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one)
      (fun f hf => by obtain ⟨θ, rfl⟩ := h𝓕 hf; exact measurable_msTiltCrit θ0 θ)
      (fun f hf z => by obtain ⟨θ, rfl⟩ := h𝓕 hf; exact abs_msTiltCrit_le_one θ0 θ z)
      (fun s hs => hV (fun z => boolSign z.1) (fun _ => 0) s (hs.mono_left (image_mono (h𝓕.trans
        (range_msTiltCrit_eq θ0).le)))) x.toNNReal
    rw [Real.coe_toNNReal'] at hbound
    exact (uniformEntropyIntegral_mono _ _ (le_max_left x 0)).trans hbound
  · have hbound := h (𝓕 := incrClass Θ θ0 (msTiltCrit θ0) δ) (F := msEnv θ0 δ)
      (measurable_msEnv θ0 δ) (msEnv_nonneg θ0 δ)
      (by
        rintro _ ⟨θ, -, rfl⟩
        exact (measurable_msTiltCrit θ0 θ).sub (measurable_msTiltCrit θ0 θ0))
      (by
        rintro _ ⟨θ, hθ, rfl⟩ z
        exact abs_msTiltCrit_sub_le_msEnv θ0 hθ.2 z)
      (fun s hs => hV _ _ s (hs.mono_left (image_mono (incrClass_msTiltCrit_subset Θ θ0 δ))))
      x.toNNReal
    rw [Real.coe_toNNReal'] at hbound
    exact (uniformEntropyIntegral_mono _ _ (le_max_left x 0)).trans hbound

end Entropy

/-! ### Pollard's maximal inequality -/

section Pollard

variable [MeasurableSpace E] [BorelSpace E]

-- A copy of the private lemma `inv_ofReal_sqrt_mul_le_of_le` of `CubeRootThreshold.lean`.
/-- Conversion of the bound of Theorem 2.14.1 to the form `C √(I / n)`. -/
private theorem inv_ofReal_sqrt_mul_le_of_le' {n : ℕ} (hn : 0 < n) {A : ℝ≥0∞} {C : ℝ}
    (hA : A ≤ ENNReal.ofReal C) (hC : 0 ≤ C) {I : ℝ} (hI : 0 ≤ I) :
    (ENNReal.ofReal (Real.sqrt n))⁻¹ * (A * ENNReal.ofReal (Real.sqrt I)) ≤
      ENNReal.ofReal (C * Real.sqrt (I / n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [← ENNReal.ofReal_inv_of_pos hs]
  calc ENNReal.ofReal (Real.sqrt n)⁻¹ * (A * ENNReal.ofReal (Real.sqrt I))
      ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt I)) := by
        gcongr
    _ = ENNReal.ofReal ((Real.sqrt n)⁻¹ * (C * Real.sqrt I)) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    _ = ENNReal.ofReal (C * Real.sqrt (I / n)) := by
        rw [Real.sqrt_div hI]; ring_nf

/-- **Pollard's maximal inequality for the tilted classes** (Pollard (1989), *Asymptotics via
empirical processes*, Statist. Sci. 4, Theorem 4.2, in the two forms used in the Supplemental
Material, pp. 1, 4–5): there is a constant `C ≥ 0` such that for every law `P` of `z` and every
`n ≥ 1`,
* `E* sup_{θ ∈ Θ} |ℙₙ m̃(θ) − P m̃(θ)| ≤ C √(1/n)` for every convex `Θ` containing a ball around
  `θ₀` (envelope `1`);
* `E* sup_{‖θ − θ₀‖ < δ} |(ℙₙ − P)(m̃(θ) − m̃(θ₀))| ≤ C √(P(d̄^δ)² / n)` for all `δ > 0`.
Proof: the library's Theorem 2.14.1 (van der Vaart and Wellner 2023, p. 330) for pointwise
separable families (`outerLIntegral_iSup_le_uniformEntropy_of_approx`), with the pointwise
separability of `exists_countable_approx_msTilt` and the VC bound of Theorem 2.6.7 (p. 206). -/
theorem exists_pollard_msTilt (θ0 : E) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P] {n : ℕ}, 0 < n →
      (∀ Θ : Set E, Convex ℝ Θ → ∀ η : ℝ, 0 < η → ball θ0 η ⊆ Θ →
        outerLIntegral (Measure.pi fun _ : Fin n => P)
          (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) -
            ∫ z, msTiltCrit θ0 θ z ∂P|) ≤ ENNReal.ofReal (C * Real.sqrt (1 / n))) ∧
      (∀ δ : ℝ, 0 < δ → outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => MEstimators.locSup
          (fun θ => (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) - ∫ z, msTiltCrit θ0 θ z ∂P)
          (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, msEnv θ0 δ z ^ 2 ∂P) / n))) := by
  obtain ⟨a, b, ha, hb, hJ1, hJ2⟩ := exists_uniformEntropyIntegral_msTilt_le θ0
  set κ : ℝ := a * max 2 0 + b * Real.sqrt (max 2 0)
  have hκ : 0 ≤ κ := by positivity
  have hm := measurable_msTiltCrit θ0
  refine ⟨2 * (1 + (rademacherConst : ℝ) * κ), by positivity, fun P _ n hn =>
    ⟨fun Θ hΘ η hη hball => ?_, fun δ hδ => ?_⟩⟩
  · obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_msTilt θ0 hΘ hη hball isOpen_univ
    have hS' : ∀ θ ∈ Θ, ∃ u : ℕ → E, (∀ k, u k ∈ S) ∧
        ∀ z, Tendsto (fun k => msTiltCrit θ0 (u k) z) atTop (𝓝 (msTiltCrit θ0 θ z)) := by
      intro θ hθ
      obtain ⟨u, huS, -, hu⟩ := hS θ ⟨hθ, mem_univ θ⟩
      refine ⟨u, huS, fun z => tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hu z] with k hk
      rw [msTiltCrit, msTiltCrit, hk]
    refine (outerLIntegral_iSup_le_uniformEntropy_of_approx P (fun θ _ => hm θ)
      (hSU.trans inter_subset_left) hSc hS' (measurable_const (a := (1 : ℝ)))
      (fun θ _ z => abs_msTiltCrit_le_one θ0 θ z) hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P measurable_const
      (B := 1) (fun _ => by norm_num)]
    have hI : ∫ _ : Bool × ℝ × E, (1 : ℝ) ^ 2 ∂P = 1 := by simp
    rw [hI]
    exact inv_ofReal_sqrt_mul_le_of_le' hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      (hJ1 _ (image_subset_range _ _) 2)) (by positivity) (by norm_num)
  · set U : Set E := {θ | ‖θ - θ0‖ < δ}
    have hUb : U = ball θ0 δ := by ext θ; simp [U, dist_eq_norm]
    set g : E → Bool × ℝ × E → ℝ := fun θ z => msTiltCrit θ0 θ z - msTiltCrit θ0 θ0 z
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_msTilt θ0 (convex_ball θ0 δ) hδ
      subset_rfl isOpen_univ
    have hS' : ∀ θ ∈ U, ∃ u : ℕ → E, (∀ k, u k ∈ S) ∧
        ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g θ z)) := by
      intro θ hθ
      obtain ⟨u, huS, -, hu⟩ := hS θ ⟨hUb ▸ hθ, mem_univ θ⟩
      refine ⟨u, huS, fun z => tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hu z] with k hk
      simp only [g, msTiltCrit, hk]
    have hgF : ∀ θ ∈ U, ∀ z, |g θ z| ≤ msEnv θ0 δ z := fun θ hθ z =>
      abs_msTiltCrit_sub_le_msEnv θ0 (le_of_lt hθ) z
    have hle : ∀ x : Fin n → Bool × ℝ × E, MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) - ∫ z, msTiltCrit θ0 θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ ≤
        ⨆ θ ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, g θ (x i) - ∫ z, g θ z ∂P| := by
      intro x
      refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ (show θ ∈ U from hθ) (le_of_eq ?_)
      have hi : ∀ θ', Integrable (msTiltCrit θ0 θ') P := fun θ' =>
        Integrable.of_bound (hm θ').aestronglyMeasurable 1
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs]; exact abs_msTiltCrit_le_one θ0 θ' z)
      simp only [g]
      rw [integral_sub (hi θ) (hi θ0), Finset.sum_sub_distrib]
      ring_nf
    refine (outerLIntegral_mono hle).trans ?_
    refine (outerLIntegral_iSup_le_uniformEntropy_of_approx P
      (fun θ _ => (hm θ).sub (hm θ0)) (by rw [hUb]; exact hSU.trans inter_subset_left) hSc hS'
      (measurable_msEnv θ0 δ) hgF hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P (measurable_msEnv θ0 δ)
      (B := 1) (fun z => by
        rw [abs_of_nonneg (msEnv_nonneg θ0 δ z)]; exact msEnv_le_one θ0 δ z)]
    have hsub : g '' S ⊆ incrClass univ θ0 (msTiltCrit θ0) δ := by
      rintro _ ⟨θ, hθ, rfl⟩
      have : θ ∈ ball θ0 δ := (hSU hθ).1
      rw [mem_ball, dist_eq_norm] at this
      exact ⟨θ, ⟨mem_univ θ, this.le⟩, rfl⟩
    exact inv_ofReal_sqrt_mul_le_of_le' hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      ((uniformEntropyIntegral_mono_set hsub _ _).trans (hJ2 univ δ 2))) (by positivity)
      (integral_nonneg fun z => sq_nonneg _)

end Pollard

/-! ### Separability of the localized classes -/

section LocalizedSeparability

/-- The localized class of the tilted criterion at `s`, in terms of `θ = θ₀ + s/rₙ`. -/
theorem cubeRootClass_msTilt_apply (Θ : Set E) (r : ℕ → ℝ) (θ0 : E) (K : Set E) (n : ℕ)
    (s : K) (z : Bool × ℝ × E) :
    cubeRootClass Θ r θ0 (fun _ => msTiltCrit θ0) K n s z = (Real.sqrt n)⁻¹ *
      Θ.indicator (fun θ => r n ^ 2 * (msTiltCrit θ0 θ z - msTiltCrit θ0 θ0 z))
        (θ0 + (r n)⁻¹ • (s : E)) := rfl

/-- **Countable approximation of the localized classes on balls**: for a closed convex `Θ`
containing a ball around `θ₀` and `K = {‖s‖ ≤ R}`, there is a countable `S ⊆ K` such that every
`s ∈ K` is the limit of some `wⱼ ∈ S` along which the localized class functions are eventually
equal at every point. -/
theorem exists_countable_approx_cubeRootClass_msTilt (θ0 : E) {Θ : Set E} (hΘ : Convex ℝ Θ)
    (hΘc : IsClosed Θ) {η : ℝ} (hη : 0 < η) (hball : ball θ0 η ⊆ Θ) (r : ℕ → ℝ) {R : ℝ}
    (hR : 0 < R) (n : ℕ) (hr : 0 ≤ r n) :
    ∃ S : Set (closedBall (0 : E) R), S.Countable ∧ ∀ s : closedBall (0 : E) R,
      ∃ w : ℕ → closedBall (0 : E) R, (∀ j, w j ∈ S) ∧ Tendsto w atTop (𝓝 s) ∧
        ∀ z, ∀ᶠ j in atTop,
          cubeRootClass Θ r θ0 (fun _ => msTiltCrit θ0) (closedBall 0 R) n (w j) z =
            cubeRootClass Θ r θ0 (fun _ => msTiltCrit θ0) (closedBall 0 R) n s z := by
  set K := closedBall (0 : E) R
  rcases hr.eq_or_lt with hr0 | hrpos
  · -- `rₙ = 0`: the class does not depend on `s`
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
    refine ⟨D, hDc, fun s => ?_⟩
    obtain ⟨w, hwD, hw⟩ := mem_closure_iff_seq_limit.1 (hDd.closure_eq ▸ mem_univ s)
    refine ⟨w, hwD, hw, fun z => Eventually.of_forall fun j => ?_⟩
    rw [cubeRootClass_msTilt_apply, cubeRootClass_msTilt_apply, ← hr0, inv_zero, zero_smul,
      zero_smul]
  · set ρ := r n
    set φ : E → E := fun s => θ0 + ρ⁻¹ • s with hφ
    set ψ : E → E := fun θ => ρ • (θ - θ0) with hψ
    have hφψ : ∀ θ, φ (ψ θ) = θ := fun θ => by
      simp only [hφ, hψ, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul, add_sub_cancel]
    have hψφ : ∀ s, ψ (φ s) = s := fun s => by
      simp only [hφ, hψ, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
    have hRρ : 0 < R / ρ := div_pos hR hrpos
    have hballK : ∀ θ, θ ∈ closedBall θ0 (R / ρ) ↔ ψ θ ∈ K := fun θ => by
      simp only [K, mem_closedBall, dist_eq_norm, sub_zero, hψ, norm_smul, Real.norm_eq_abs,
        abs_of_pos hrpos]
      rw [le_div_iff₀ hrpos, mul_comm]
    have hφK : ∀ s : K, φ s ∈ closedBall θ0 (R / ρ) := fun s => by
      rw [hballK, hψφ]; exact s.2
    -- the two regions
    obtain ⟨S1, hS1, hS1c, hS1a⟩ := exists_countable_approx_msTilt θ0
      (hΘ.inter (convex_closedBall θ0 (R / ρ))) (lt_min hη hRρ)
      (subset_inter ((ball_subset_ball (min_le_left _ _)).trans hball)
        ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall)) isOpen_univ
    obtain ⟨S2, hS2, hS2c, hS2a⟩ := exists_countable_approx_msTilt θ0
      (convex_closedBall θ0 (R / ρ)) hRρ ball_subset_closedBall hΘc.isOpen_compl
    have hφinj : Function.Injective fun s : K => φ s := by
      intro a b hab
      have := congrArg ψ hab
      simp only [hψφ] at this
      exact Subtype.ext this
    refine ⟨(fun s : K => φ s) ⁻¹' (S1 ∪ S2), (hS1c.union hS2c).preimage hφinj, fun s => ?_⟩
    have hψc : Continuous ψ := by rw [hψ]; fun_prop
    -- a sequence `uₖ → φ s` from `Sᵢ` gives `wₖ = ψ uₖ → s`
    have key : ∀ (Si : Set E), Si ⊆ closedBall θ0 (R / ρ) → Si ⊆ S1 ∪ S2 →
        ∀ u : ℕ → E, (∀ k, u k ∈ Si) → Tendsto u atTop (𝓝 (φ s)) →
        ∃ w : ℕ → K, (∀ j, w j ∈ (fun s : K => φ s) ⁻¹' (S1 ∪ S2)) ∧ Tendsto w atTop (𝓝 s) ∧
          ∀ j, φ (w j) = u j := by
      intro Si hSi hSS u huS hu
      refine ⟨fun j => ⟨ψ (u j), (hballK _).1 (hSi (huS j))⟩, fun j => ?_, ?_, fun j => ?_⟩
      · show φ (ψ (u j)) ∈ S1 ∪ S2
        rw [hφψ]; exact hSS (huS j)
      · refine tendsto_subtype_rng.2 ?_
        have := (hψc.tendsto _).comp hu
        rwa [Function.comp_def, hψφ] at this
      · exact hφψ _
    by_cases hs : φ s ∈ Θ
    · obtain ⟨u, huS, hu, hueq⟩ := hS1a (φ s) ⟨⟨hs, hφK s⟩, mem_univ _⟩
      obtain ⟨w, hwS, hw, hwu⟩ := key S1 (fun θ hθ => (hS1 hθ).1.2) subset_union_left u huS hu
      refine ⟨w, hwS, hw, fun z => ?_⟩
      filter_upwards [hueq z] with j hj
      rw [cubeRootClass_msTilt_apply, cubeRootClass_msTilt_apply]
      change (Real.sqrt n)⁻¹ * Θ.indicator _ (φ (w j)) = (Real.sqrt n)⁻¹ * Θ.indicator _ (φ s)
      rw [hwu, indicator_of_mem (hS1 (huS j)).1.1, indicator_of_mem hs]
      simp only [msTiltCrit, hj]
    · obtain ⟨u, huS, hu, -⟩ := hS2a (φ s) ⟨hφK s, hs⟩
      obtain ⟨w, hwS, hw, hwu⟩ := key S2 (fun θ hθ => (hS2 hθ).1) subset_union_right u huS hu
      refine ⟨w, hwS, hw, fun z => Eventually.of_forall fun j => ?_⟩
      rw [cubeRootClass_msTilt_apply, cubeRootClass_msTilt_apply]
      change (Real.sqrt n)⁻¹ * Θ.indicator _ (φ (w j)) = (Real.sqrt n)⁻¹ * Θ.indicator _ (φ s)
      rw [hwu, indicator_of_notMem (hS2 (huS j)).2, indicator_of_notMem hs]

end LocalizedSeparability

end CubeRoot

end EmpiricalProcess
