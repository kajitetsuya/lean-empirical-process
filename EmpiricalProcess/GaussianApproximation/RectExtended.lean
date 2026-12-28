/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.BootstrapEmpirical
import EmpiricalProcess.GaussianApproximation.BootstrapConvex

/-!
# Rectangles with infinite endpoints for [CCK17]

Continuation of `EmpiricalProcess.GaussianApproximation.CLTRate`,
`EmpiricalProcess.GaussianApproximation.CLTRateApplications`,
`EmpiricalProcess.GaussianApproximation.CLTRectangles`,
`EmpiricalProcess.GaussianApproximation.BootstrapMaximal` and
`EmpiricalProcess.GaussianApproximation.BootstrapEmpirical`. Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: the class `A^{re}` of hyperrectangles, (4),
p. 2312: all sets `{w ∈ ℝᵖ : aⱼ ≤ wⱼ ≤ bⱼ for all j}` with `−∞ ≤ aⱼ ≤ bⱼ ≤ ∞`; Theorem 2.1,
p. 2313; Proposition 2.1, p. 2314; Corollary 4.2, p. 2320; Proposition 4.3, p. 2322.

The rectangle results of the files above are stated for closed rectangles with finite endpoints
`a, c ∈ ℝᵖ`, whereas `A^{re}` allows `aⱼ = −∞` and `bⱼ = +∞`. This file closes that gap.

## Main results

1. **Extended rectangles** (`extRect a c`, `a, c : Fin p → EReal`): the closed rectangle
   `{x : aⱼ ≤ xⱼ ≤ cⱼ ∀ j}` with endpoints in `[−∞, ∞]`, closed where finite; with finite
   endpoints it is the library's rectangle (`preimage_extRect_coe`). Also `openExtRect a c`, the
   open rectangle `{x : aⱼ < xⱼ < cⱼ ∀ j}`.
2. **Transfer lemma** (`abs_measureReal_extRect_sub_le`): for finite measures `μ`, `ν` on possibly
   different spaces and arbitrary maps `S`, `T` into `ℝᵖ`, if
   `|μ(a ≤ S ≤ c) − ν(a ≤ T ≤ c)| ≤ δ` for all `a, c ∈ ℝᵖ`, then
   `|μ(S ∈ extRect a c) − ν(T ∈ extRect a c)| ≤ δ` for all `a, c ∈ [−∞, ∞]ᵖ`. The proof is
   continuity from below (`abs_measureReal_sub_le_of_monotone`) along the truncations
   `extRect a c ∩ [−k, k]ᵖ`, each a finite closed rectangle (possibly empty). No measurability of
   `S`, `T` is needed. The open version is `abs_measureReal_openExtRect_sub_le` (along the closed
   rectangles `[a + 1/(k+1), c − 1/(k+1)]`).
3. **The headline results on `A^{re}`**, each a wrapper around the finite-endpoint theorem with
   the same hypotheses (verbatim) and the same bound; only the class of rectangles in the
   conclusion changes:
   * [CCK17], Theorem 2.1: `abs_rect_sub_le_rate_extRect` (abstract hypotheses, from
     `HighDimCLTRate.abs_rect_sub_le_rate`) and `abs_rect_sub_le_rate_gaussCopy_extRect`
     (Gaussian copies, from `HighDimCLTRateApplications.abs_rect_sub_le_rate_gaussCopy`);
   * [CCK17], Proposition 2.1: `abs_rect_sub_le_extRect_of_expMoment`,
     `abs_rect_sub_le_extRect_of_polyMoment` (from `HighDimCLT`);
   * [CCK17], Corollary 4.2: `multiplierBootstrap_rect_extRect_of_expMoment`,
     `multiplierBootstrap_rect_extRect_of_polyMoment` (from
     `GaussianApproximation.BootstrapMaximal`);
   * [CCK17], Proposition 4.3: `empBootstrap_rect_extRect_of_expMoment`,
     `empBootstrap_rect_extRect_of_polyMoment` (from `HighDimBootstrap`).
   In the bootstrap results the event `G` is that of the finite-endpoint theorem, and the transfer
   is applied at each fixed `ω ∈ G` (to the multiplier law `gaussPi (Fin n)`, resp. the bootstrap
   law `ebMeasure (X ω)`, against `gaussPi κ`); so the bound holds on `G` simultaneously for
   every rectangle in `A^{re}`, that is, `ρ^{MB}_n(A^{re})`, resp. `ρ^{EB}_n(A^{re})`, is bounded
   on `G`.

## Conventions (the library's own)

* **Encoding.** Endpoints are `EReal`; the rectangle is
  `{x | ∀ j, a j ≤ (x j : EReal) ∧ (x j : EReal) ≤ c j}`. [CCK17]'s side condition `aⱼ ≤ bⱼ` is
  not imposed: otherwise the rectangle is empty, and the bounds hold trivially as well. Endpoints
  `aⱼ = +∞` or `cⱼ = −∞` are allowed and also give the empty set.
* **Statements are per rectangle**, which is equivalent to the bound on the supremum over
  `A^{re}`. The suprema `rhoRect` of `GaussianApproximation.CLTRate` (over finite-endpoint
  rectangles) are not restated.
* **Other interval types.** Open rectangles are covered by `abs_measureReal_openExtRect_sub_le`;
  half-open rectangles (and mixed types across coordinates) are increasing unions of finite closed
  rectangles as well and follow from `abs_measureReal_sub_le_of_monotone` in the same way, but are
  not stated.
-/

namespace EmpiricalProcess
namespace HighDimRectExtended

open MeasureTheory ProbabilityTheory Real Filter Topology Set GaussianComparison
  GaussianComparisonMax HighDimCLT HighDimCLTRate HighDimCLTRateApplications HighDimBootstrap
  HighDimBootstrapMaximal
open scoped ENNReal NNReal Matrix

/-! ### Extended rectangles and their truncations -/

/-- The **closed rectangle with extended endpoints** `{x ∈ ℝᵖ : aⱼ ≤ xⱼ ≤ cⱼ for all j}`, with
`a, c ∈ [−∞, ∞]ᵖ` (encoded in `EReal`). This is the class `A^{re}` of [CCK17], (4), p. 2312
(which also asks `aⱼ ≤ cⱼ`; here any `a, c` are allowed, the rectangle being empty otherwise). -/
def extRect {p : ℕ} (a c : Fin p → EReal) : Set (Fin p → ℝ) :=
  {x | ∀ j, a j ≤ (x j : EReal) ∧ (x j : EReal) ≤ c j}

/-- The **open rectangle with extended endpoints** `{x ∈ ℝᵖ : aⱼ < xⱼ < cⱼ for all j}`,
`a, c ∈ [−∞, ∞]ᵖ` (the library's own addition; [CCK17]'s `A^{re}` consists of closed ones). -/
def openExtRect {p : ℕ} (a c : Fin p → EReal) : Set (Fin p → ℝ) :=
  {x | ∀ j, a j < (x j : EReal) ∧ (x j : EReal) < c j}

/-- With finite endpoints, `extRect` is the library's closed rectangle `{a ≤ x ≤ c}`. -/
lemma preimage_extRect_coe {Ω : Type*} {p : ℕ} (S : Ω → Fin p → ℝ) (a c : Fin p → ℝ) :
    S ⁻¹' extRect (fun j => (a j : EReal)) (fun j => (c j : EReal))
      = {ω | ∀ j, a j ≤ S ω j ∧ S ω j ≤ c j} := by
  ext ω
  simp [extRect]

/-- Lower truncation of an extended endpoint at level `k`: `−k` for `−∞`, `max(a, −k)` for finite
`a`, and `k + 1` for `+∞` (which, together with `x ≤ k`, gives the empty set). -/
noncomputable def ereLoTrunc (k : ℕ) (a : EReal) : ℝ :=
  if a = ⊥ then -(k : ℝ) else if a = ⊤ then (k : ℝ) + 1 else max a.toReal (-(k : ℝ))

/-- Upper truncation of an extended endpoint at level `k`: `k` for `+∞`, `min(c, k)` for finite
`c`, and `−k − 1` for `−∞`. -/
noncomputable def ereHiTrunc (k : ℕ) (c : EReal) : ℝ :=
  if c = ⊤ then (k : ℝ) else if c = ⊥ then -(k : ℝ) - 1 else min c.toReal (k : ℝ)

/-- The extended interval `[a, c]` cut to `[−k, k]` is the finite closed interval
`[ereLoTrunc k a, ereHiTrunc k c]`. -/
lemma extRect_trunc_iff (k : ℕ) (a c : EReal) (x : ℝ) :
    (a ≤ (x : EReal) ∧ (x : EReal) ≤ c ∧ -(k : ℝ) ≤ x ∧ x ≤ k)
      ↔ (ereLoTrunc k a ≤ x ∧ x ≤ ereHiTrunc k c) := by
  induction a using EReal.rec with
  | bot =>
    induction c using EReal.rec with
    | bot => simp [ereLoTrunc, ereHiTrunc]; intro h; linarith
    | coe c =>
      simp only [ereLoTrunc, ereHiTrunc, bot_le, EReal.coe_le_coe_iff, true_and, ↓reduceIte,
        EReal.coe_ne_top, EReal.coe_ne_bot, EReal.toReal_coe, le_min_iff]
      tauto
    | top => simp [ereLoTrunc, ereHiTrunc]
  | coe a =>
    induction c using EReal.rec with
    | bot =>
      simp [ereLoTrunc, ereHiTrunc]
      intro h1 h2; linarith
    | coe c =>
      simp only [ereLoTrunc, ereHiTrunc, EReal.coe_le_coe_iff, EReal.coe_ne_top,
        EReal.coe_ne_bot, EReal.toReal_coe, le_min_iff, max_le_iff, ↓reduceIte]
      tauto
    | top =>
      simp only [ereLoTrunc, ereHiTrunc, EReal.coe_le_coe_iff, EReal.coe_ne_top,
        EReal.coe_ne_bot, EReal.toReal_coe, max_le_iff, le_top, ↓reduceIte, true_and]
      tauto
  | top =>
    simp only [ereLoTrunc, top_le_iff, EReal.coe_ne_top, false_and, false_iff, not_and,
      ↓reduceIte, top_ne_bot]
    intro h1 h2
    have : ereHiTrunc k c ≤ k := by
      unfold ereHiTrunc; split_ifs <;> simp; linarith
    linarith

/-! ### The transfer lemmas -/

/-- **Continuity from below for a difference of two finite measures.** If `sₖ ↑` and `tₖ ↑`
(arbitrary, not necessarily measurable sets) and `|μ(sₖ) − ν(tₖ)| ≤ δ` for every `k`, then
`|μ(⋃ sₖ) − ν(⋃ tₖ)| ≤ δ`. For non-measurable sets `μ.real` is the outer measure. -/
theorem abs_measureReal_sub_le_of_monotone {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s : ℕ → Set Ω} {t : ℕ → Set Ω'} (hs : Monotone s) (ht : Monotone t)
    {δ : ℝ} (h : ∀ k, |μ.real (s k) - ν.real (t k)| ≤ δ) :
    |μ.real (⋃ k, s k) - ν.real (⋃ k, t k)| ≤ δ := by
  have hμ : Tendsto (fun k => μ.real (s k)) atTop (𝓝 (μ.real (⋃ k, s k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)
  have hν : Tendsto (fun k => ν.real (t k)) atTop (𝓝 (ν.real (⋃ k, t k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ht)
  exact le_of_tendsto' ((hμ.sub hν).abs) h

/-- The preimage of an extended closed rectangle is the increasing union over `k` of the
preimages of the finite closed rectangles `[ereLoTrunc k a, ereHiTrunc k c]`. -/
lemma iUnion_extRectTrunc_eq {Ω : Type*} {p : ℕ} (S : Ω → Fin p → ℝ) (a c : Fin p → EReal) :
    (⋃ k : ℕ, {ω | ∀ j, ereLoTrunc k (a j) ≤ S ω j ∧ S ω j ≤ ereHiTrunc k (c j)})
      = {ω | ∀ j, a j ≤ (S ω j : EReal) ∧ (S ω j : EReal) ≤ c j} := by
  ext ω
  simp only [mem_iUnion, mem_ofPred_eq, ← extRect_trunc_iff]
  constructor
  · rintro ⟨k, h⟩ j
    exact ⟨(h j).1, (h j).2.1⟩
  · intro h
    obtain ⟨k, hk⟩ := exists_nat_ge (∑ j, |S ω j|)
    refine ⟨k, fun j => ⟨(h j).1, (h j).2, ?_⟩⟩
    have h1 : |S ω j| ≤ ∑ j, |S ω j| :=
      Finset.single_le_sum (f := fun j => |S ω j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
    exact abs_le.1 (h1.trans hk)

lemma monotone_extRectTrunc {Ω : Type*} {p : ℕ} (S : Ω → Fin p → ℝ) (a c : Fin p → EReal) :
    Monotone (fun k : ℕ =>
      {ω | ∀ j, ereLoTrunc k (a j) ≤ S ω j ∧ S ω j ≤ ereHiTrunc k (c j)}) := by
  intro k l hkl ω hω
  simp only [mem_ofPred_eq, ← extRect_trunc_iff] at hω ⊢
  have : (k : ℝ) ≤ l := by exact_mod_cast hkl
  exact fun j => ⟨(hω j).1, (hω j).2.1, by linarith [(hω j).2.2.1],
    by linarith [(hω j).2.2.2]⟩

/-- **Transfer from finite to extended closed rectangles.** Let `μ`, `ν` be finite measures on
possibly different spaces and `S`, `T` arbitrary maps into `ℝᵖ` (no measurability is needed;
`μ.real` is then the outer measure).
If `|μ(a ≤ S ≤ c) − ν(a ≤ T ≤ c)| ≤ δ` for all `a, c ∈ ℝᵖ`, then
`|μ(S ∈ R) − ν(T ∈ R)| ≤ δ` for every rectangle `R = extRect a c` with endpoints
`a, c ∈ [−∞, ∞]ᵖ`, i.e. for [CCK17]'s whole class `A^{re}` ((4), p. 2312). The proof is
continuity from below along `R ∩ [−k, k]ᵖ ↑ R`. -/
theorem abs_measureReal_extRect_sub_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {p : ℕ} (S : Ω → Fin p → ℝ) (T : Ω' → Fin p → ℝ) {δ : ℝ}
    (h : ∀ a c : Fin p → ℝ, |μ.real {ω | ∀ j, a j ≤ S ω j ∧ S ω j ≤ c j}
      - ν.real {ω | ∀ j, a j ≤ T ω j ∧ T ω j ≤ c j}| ≤ δ)
    (a c : Fin p → EReal) :
    |μ.real (S ⁻¹' extRect a c) - ν.real (T ⁻¹' extRect a c)| ≤ δ := by
  change |μ.real {ω | ∀ j, a j ≤ (S ω j : EReal) ∧ (S ω j : EReal) ≤ c j}
    - ν.real {ω | ∀ j, a j ≤ (T ω j : EReal) ∧ (T ω j : EReal) ≤ c j}| ≤ δ
  rw [← iUnion_extRectTrunc_eq S a c, ← iUnion_extRectTrunc_eq T a c]
  exact abs_measureReal_sub_le_of_monotone (monotone_extRectTrunc S a c)
    (monotone_extRectTrunc T a c) fun k => h _ _

lemma ereal_lt_coe_iff_exists_add_le (a : EReal) (x : ℝ) :
    a < (x : EReal) ↔ ∃ k : ℕ, a + ((1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ x := by
  induction a using EReal.rec with
  | bot => simp
  | coe a =>
    rw [EReal.coe_lt_coe_iff]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  | top => simp

lemma ereal_coe_lt_iff_exists_le_sub (c : EReal) (x : ℝ) :
    (x : EReal) < c ↔ ∃ k : ℕ, (x : EReal) ≤ c - ((1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
  induction c using EReal.rec with
  | bot => simp [EReal.bot_sub]
  | coe c =>
    rw [EReal.coe_lt_coe_iff]
    simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  | top => simp

lemma ereal_one_div_succ_anti {k l : ℕ} (h : k ≤ l) :
    ((1 / ((l : ℝ) + 1) : ℝ) : EReal) ≤ ((1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
  rw [EReal.coe_le_coe_iff]
  have : (k : ℝ) ≤ l := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The preimage of an extended open rectangle is the increasing union over `k` of the preimages
of the extended closed rectangles `[a + 1/(k+1), c − 1/(k+1)]`. -/
lemma iUnion_openExtRectTrunc_eq {Ω : Type*} {p : ℕ} (S : Ω → Fin p → ℝ)
    (a c : Fin p → EReal) :
    (⋃ k : ℕ, S ⁻¹' extRect (fun j => a j + ((1 / ((k : ℝ) + 1) : ℝ) : EReal))
        (fun j => c j - ((1 / ((k : ℝ) + 1) : ℝ) : EReal)))
      = S ⁻¹' openExtRect a c := by
  ext ω
  simp only [mem_iUnion, mem_preimage, extRect, openExtRect, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩ j
    exact ⟨(ereal_lt_coe_iff_exists_add_le _ _).2 ⟨k, (hk j).1⟩,
      (ereal_coe_lt_iff_exists_le_sub _ _).2 ⟨k, (hk j).2⟩⟩
  · intro hω
    choose k₁ hk₁ using fun j => (ereal_lt_coe_iff_exists_add_le _ _).1 (hω j).1
    choose k₂ hk₂ using fun j => (ereal_coe_lt_iff_exists_le_sub _ _).1 (hω j).2
    have hsum : ∀ j, k₁ j + k₂ j ≤ ∑ j, (k₁ j + k₂ j) := fun j =>
      Finset.single_le_sum (f := fun j => k₁ j + k₂ j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    refine ⟨∑ j, (k₁ j + k₂ j), fun j => ⟨?_, ?_⟩⟩
    · exact (add_le_add le_rfl
        (ereal_one_div_succ_anti ((Nat.le_add_right _ _).trans (hsum j)))).trans (hk₁ j)
    · exact (hk₂ j).trans (EReal.sub_le_sub le_rfl
        (ereal_one_div_succ_anti ((Nat.le_add_left _ _).trans (hsum j))))

lemma monotone_openExtRectTrunc {Ω : Type*} {p : ℕ} (S : Ω → Fin p → ℝ)
    (a c : Fin p → EReal) :
    Monotone (fun k : ℕ => S ⁻¹' extRect (fun j => a j + ((1 / ((k : ℝ) + 1) : ℝ) : EReal))
        (fun j => c j - ((1 / ((k : ℝ) + 1) : ℝ) : EReal))) := by
  intro k l hkl ω hω j
  exact ⟨(add_le_add le_rfl (ereal_one_div_succ_anti hkl)).trans (hω j).1,
    (hω j).2.trans (EReal.sub_le_sub le_rfl (ereal_one_div_succ_anti hkl))⟩

/-- **Transfer from finite closed to extended open rectangles** (the library's own addition):
under the hypothesis of `abs_measureReal_extRect_sub_le`, the same bound holds for every open
rectangle `{a < x < c}` with `a, c ∈ [−∞, ∞]ᵖ`. -/
theorem abs_measureReal_openExtRect_sub_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {p : ℕ} (S : Ω → Fin p → ℝ) (T : Ω' → Fin p → ℝ) {δ : ℝ}
    (h : ∀ a c : Fin p → ℝ, |μ.real {ω | ∀ j, a j ≤ S ω j ∧ S ω j ≤ c j}
      - ν.real {ω | ∀ j, a j ≤ T ω j ∧ T ω j ≤ c j}| ≤ δ)
    (a c : Fin p → EReal) :
    |μ.real (S ⁻¹' openExtRect a c) - ν.real (T ⁻¹' openExtRect a c)| ≤ δ := by
  rw [← iUnion_openExtRectTrunc_eq S a c, ← iUnion_openExtRectTrunc_eq T a c]
  exact abs_measureReal_sub_le_of_monotone (monotone_openExtRectTrunc S a c)
    (monotone_openExtRectTrunc T a c) fun k => abs_measureReal_extRect_sub_le S T h
      (fun j => a j + ((1 / ((k : ℝ) + 1) : ℝ) : EReal))
      (fun j => c j - ((1 / ((k : ℝ) + 1) : ℝ) : EReal))

/-! ### The headline results of [CCK17] on extended rectangles -/

section Corollaries

variable {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y W : Fin n → Ω → Fin p → ℝ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK17], Theorem 2.1, p. 2313, on the full class `A^{re}`** ((4), p. 2312: endpoints
in `[−∞, ∞]`). Under the hypotheses of `HighDimCLTRate.abs_rect_sub_le_rate` (verbatim), for
all `a, b ∈ [−∞, ∞]ᵖ`, `|P(S^X ∈ [a, b]) − P(S^Y ∈ [a, b])| ≤ 5 K'² ((L² log⁷ p/n)^{1/6} +
Mₙ(φₙ)/L)`, `K' = 8 keyConst A`, `φₙ = K'⁻¹ (L² log⁴ p/n)^{-1/6}`. Via
`abs_measureReal_extRect_sub_le`. -/
theorem abs_rect_sub_le_rate_extRect [NeZero p] (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hXW : ∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0)
    (hYW : ∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hWW : ∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {A : ℝ} (hac : ∀ (a b : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, a j - t ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j + t}
        - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j}
        ≤ A * √(Real.log (2 * p)) * t)
    {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L)
    (hp : 1 ≤ Real.log p) (a b : Fin p → EReal) :
    |P.real (normSum X ⁻¹' extRect a b) - P.real (normSum Y ⁻¹' extRect a b)|
      ≤ 5 * (8 * keyConst A) ^ 2 * ((L ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum P X Y W (8 * keyConst A * (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / L) :=
  abs_measureReal_extRect_sub_le (normSum X) (normSum Y)
    (abs_rect_sub_le_rate hn hX hY hW hind hX3 hY3 hW3 hX1 hY1 hW1 hXY hXW hYW hYY hWW hlaw hac
      hL0 hL hp) a b

/-- **[CCK17], Theorem 2.1, p. 2313, for Gaussian copies, on the full class `A^{re}`.** Under
the hypotheses of `HighDimCLTRateApplications.abs_rect_sub_le_rate_gaussCopy` (verbatim), its
bound holds for all rectangles with endpoints in `[−∞, ∞]`. Via
`abs_measureReal_extRect_sub_le`. -/
theorem abs_rect_sub_le_rate_gaussCopy_extRect [NeZero p] (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {L : ℝ} (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ L)
    (hp : 1 ≤ Real.log p) (a c : Fin p → EReal) :
    |P.real (normSum X ⁻¹' extRect a c) - P.real (normSum Y ⁻¹' extRect a c)|
      ≤ 5 * (8 * keyConst ((√2 + 2) / √b)) ^ 2
      * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum P X Y Y (8 * keyConst ((√2 + 2) / √b)
            * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / ((1 + 12 * √3) * L)) :=
  abs_measureReal_extRect_sub_le (normSum X) (normSum Y)
    (abs_rect_sub_le_rate_gaussCopy hX hY hW hind hG hlawW hX3 hX1 hY1 hYY hb hM1 hL hp) a c

/-- **[CCK17], Proposition 2.1, p. 2314, case (E.1), on the full class `A^{re}`.** Under the
hypotheses of `HighDimCLT.abs_rect_sub_le_of_expMoment` (verbatim), for all
`a, c ∈ [−∞, ∞]ᵖ`, `|P(S^X ∈ [a, c]) − P(S^Y ∈ [a, c])| ≤ C₁(b) (B² log⁷(pn)/n)^{1/6}`,
`C₁ = rectCLTConstExp b`; that is, `ρₙ(A^{re}) ≤ C₁(b) D_n^{(1)}`. -/
theorem abs_rect_sub_le_extRect_of_expMoment [NeZero p] (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → EReal) :
    |P.real (normSum X ⁻¹' extRect a c) - P.real (normSum Y ⁻¹' extRect a c)|
      ≤ rectCLTConstExp b * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
  abs_measureReal_extRect_sub_le (normSum X) (normSum Y)
    (abs_rect_sub_le_of_expMoment hX hY hW hind hG hlawW hX1 hY1 hYY hb hM1 hB hM2 hE1i hE1 hp) a c

/-- **[CCK17], Proposition 2.1, p. 2314, case (E.2) (`q ≥ 3`), on the full class `A^{re}`.**
Under the hypotheses of `HighDimCLT.abs_rect_sub_le_of_polyMoment` (verbatim), for all
`a, c ∈ [−∞, ∞]ᵖ`, `|P(S^X ∈ [a, c]) − P(S^Y ∈ [a, c])| ≤ C₂(b, q) (D_n^{(1)} + D_{n,q}^{(2)})`,
`C₂ = rectCLTConstPoly b q`. -/
theorem abs_rect_sub_le_extRect_of_polyMoment [NeZero p] (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q) (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hp : 1 ≤ Real.log p) (a c : Fin p → EReal) :
    |P.real (normSum X ⁻¹' extRect a c) - P.real (normSum Y ⁻¹' extRect a c)|
      ≤ rectCLTConstPoly b q * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ)) :=
  abs_measureReal_extRect_sub_le (normSum X) (normSum Y)
    (abs_rect_sub_le_of_polyMoment hX hY hW hind hG hlawW hX1 hY1 hYY hb hM1 hB hM2 hq hE2i hE2 hp)
      a c

/-- **[CCK17], Corollary 4.2, p. 2320, under (E.1), on the full class `A^{re}`.** Under the
hypotheses of `HighDimBootstrapMaximal.multiplierBootstrap_rect_of_expMoment` (verbatim), for every
`α ∈ (0, e⁻¹)` there is a measurable event `G` with `P(G) ≥ 1 − α` on which, for every rectangle
`R` with endpoints in `[−∞, ∞]`, `|P_e(S^{eX} ∈ R) − P(Bη ∈ R)| ≤ C(b) D_n^{(1)}(α)`; that is,
`ρ^{MB}_n(A^{re}) ≤ C(b) D_n^{(1)}(α)` on `G`. `G` is the event of the finite-endpoint theorem;
the transfer is made at each fixed `ω ∈ G`. -/
theorem multiplierBootstrap_rect_extRect_of_expMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → EReal,
      |(gaussPi (Fin n)).real (multStat (fun i => X i ω) ⁻¹' extRect a c)
        - (gaussPi κ).real ((fun y => B *ᵥ y) ⁻¹' extRect a c)|
        ≤ multBootConstExp b * bootRateExp n p Bn α := by
  obtain ⟨G, hGm, hPG, hGb⟩ := multiplierBootstrap_rect_of_expMoment hn hX hind h0 B hB hb hM1 hBn
    hE1i hE1 hM22 hp hα hαe
  exact ⟨G, hGm, hPG, fun ω hω =>
    abs_measureReal_extRect_sub_le (multStat (fun i => X i ω)) (fun y => B *ᵥ y) (hGb ω hω)⟩

/-- **[CCK17], Corollary 4.2, p. 2320, under (E.2), on the full class `A^{re}`.** Under the
hypotheses of `HighDimBootstrapMaximal.multiplierBootstrap_rect_of_polyMoment` (verbatim, any
`q > 0`), on a measurable event `G` with `P(G) ≥ 1 − α`, for every rectangle `R` with endpoints in
`[−∞, ∞]`, `|P_e(S^{eX} ∈ R) − P(Bη ∈ R)| ≤ C(b, q) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))`.
The transfer is made at each fixed `ω ∈ G`. -/
theorem multiplierBootstrap_rect_extRect_of_polyMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq0 : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → EReal,
      |(gaussPi (Fin n)).real (multStat (fun i => X i ω) ⁻¹' extRect a c)
        - (gaussPi κ).real ((fun y => B *ᵥ y) ⁻¹' extRect a c)|
        ≤ multBootConstPoly b q * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
  obtain ⟨G, hGm, hPG, hGb⟩ := multiplierBootstrap_rect_of_polyMoment hn hX hind h0 B hB hb hM1 hBn
    hq0 hE2i hE2 hM22 hp hα hαe
  exact ⟨G, hGm, hPG, fun ω hω =>
    abs_measureReal_extRect_sub_le (multStat (fun i => X i ω)) (fun y => B *ᵥ y) (hGb ω hω)⟩

/-- **[CCK17], Proposition 4.3, p. 2322, (16) under (E.1), on the full class `A^{re}`.** Under
the hypotheses of `HighDimBootstrap.empBootstrap_rect_of_expMoment` (verbatim), on a measurable
event `G` with `P(G) ≥ 1 − α`, for every rectangle `R` with endpoints in `[−∞, ∞]`,
`|P*(S^{X*} ∈ R) − P(Bη ∈ R)| ≤ C(b, K) D_n^{(1)}`, `C = empBootConstExp b K`; that is,
`ρ^{EB}_n(A^{re}) ≤ C D_n^{(1)}` on `G`. The transfer is made at each fixed `ω ∈ G`, for the
bootstrap law `ebMeasure (X ω)`. -/
theorem empBootstrap_rect_extRect_of_expMoment [NeZero n] [NeZero p]
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM21 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ Bn)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) {K : ℝ}
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → EReal,
      |(ebMeasure (fun i => X i ω)).real (normSum (ebVec 0) ⁻¹' extRect a c)
        - (gaussPi κ).real ((fun y => B *ᵥ y) ⁻¹' extRect a c)|
        ≤ empBootConstExp b K * cltRateExp n p Bn := by
  obtain ⟨G, hGm, hPG, hGb⟩ := empBootstrap_rect_of_expMoment hX hind h0 B hB hb hM1 hBn hE1i hE1
    hM21 hM22 hp hα hαe hK
  exact ⟨G, hGm, hPG, fun ω hω =>
    abs_measureReal_extRect_sub_le (normSum (ebVec 0)) (fun y => B *ᵥ y) (hGb ω hω)⟩

/-- **[CCK17], Proposition 4.3, p. 2322, (17) under (E.2), on the full class `A^{re}`.** Under
the hypotheses of `HighDimBootstrap.empBootstrap_rect_of_polyMoment` (verbatim, any `q > 0`), on a
measurable event `G` with `P(G) ≥ 1 − α`, for every rectangle `R` with endpoints in `[−∞, ∞]`,
`|P*(S^{X*} ∈ R) − P(Bη ∈ R)| ≤ C(b, q, K) (D_n^{(1)} + D_{n,q}^{(2)}(α))`,
`C = empBootConstPoly b q K`. The transfer is made at each fixed `ω ∈ G`. -/
theorem empBootstrap_rect_extRect_of_polyMoment [NeZero n] [NeZero p]
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq0 : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM21 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 3 ∂P ≤ ENNReal.ofReal Bn)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) {K : ℝ}
    (hK : Real.log (1 / α) ≤ K * Real.log (p * n)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → EReal,
      |(ebMeasure (fun i => X i ω)).real (normSum (ebVec 0) ⁻¹' extRect a c)
        - (gaussPi κ).real ((fun y => B *ᵥ y) ⁻¹' extRect a c)|
        ≤ empBootConstPoly b q K * (cltRateExp n p Bn + bootRatePoly n p Bn q α) := by
  obtain ⟨G, hGm, hPG, hGb⟩ := empBootstrap_rect_of_polyMoment hX hind h0 B hB hb hM1 hBn hq0 hE2i
    hE2 hM21 hM22 hp hα hαe hK
  exact ⟨G, hGm, hPG, fun ω hω =>
    abs_measureReal_extRect_sub_le (normSum (ebVec 0)) (fun y => B *ᵥ y) (hGb ω hω)⟩

end Corollaries

end HighDimRectExtended
end EmpiricalProcess
