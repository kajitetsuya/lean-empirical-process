/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.TailBoundsHoeffding
import EmpiricalProcess.Entropy.Packing
import EmpiricalProcess.Probability.KleinRio

/-!
# Theorem 2.14.28 with the power `V`: the printed range of `t` and a corrected form

van der Vaart and Wellner (2023), §2.14.6, **Theorem 2.14.28** (printed p. 346): for a pointwise
separable class `F` of measurable functions `f : 𝒳 → [0, 1]` satisfying (2.14.25),
`sup_Q N(ε, F, L₂(Q)) ≤ (K/ε)^V` for `0 < ε < K`, the book asserts, for every `t > 0`,
`P(‖𝔾ₙ‖_F > t) ≤ ((D t ∨ √V)/√V)^V e^{−2t²}` with `D` depending on `K` only.
The book proves only the power `3V + δ` (p. 350; in the library as
`measure_lt_iSup_abs_empProc_le_polyCovering`) and refers to Talagrand (1994) for the power `V`.

## Main results

* `iSup_abs_empProc_singleton_eq_half`, `measure_lt_iSup_abs_empProc_singleton_eq_one`: for one
  `{0, 1}`-valued function `f` with `P f = 1/2` and one observation, `‖𝔾₁‖_{{f}} = 1/2`
  identically, so `P(‖𝔾₁‖_{{f}} > t) = 1` for `0 ≤ t < 1/2`.
* `exists_measure_tail_gt_printed_polyCovering`, `not_forall_tail_le_printed_polyCovering`:
  **the printed Theorem 2.14.28 is false for small `t`**. For every `K`, `V > 0` and every
  constant `D`, the fair coin and the single indicator `1{true}` satisfy all hypotheses
  (pointwise separability, measurability, values in `[0, 1]`, (2.14.25) for all probability
  measures `Q` in the stronger packing form, and its empirical form), but for small `t > 0`
  the printed bound is `e^{−2t²} < 1 = P(‖𝔾₁‖_F > t)`. The reason: when `D t ≤ √V` the printed
  factor `((D t ∨ √V)/√V)^V` equals `1`, so no constant can absorb the small-`t` range.
* `exists_measure_tail_gt_printed_localEntropy`: the same example refutes the printed
  Theorem 2.14.33 (p. 348) in the case `W = 0` (bound `D t^{2V′} e^{−2t²}` for every `t > 0`).
* `polyTailBound_corrected_eq_printed`: the **corrected form**
  `((D (t ∨ √V))/√V)^V e^{−2t²}` agrees with the printed one for `t ≥ √V` (and `D ≥ 1`), and it
  is at least `1` for `t ≤ √V` once `D ≥ e²` (`one_le_polyTailBound_corrected`).
* `TalagrandPolyTailBound`: the power-`V` tail bound for `t ≥ √V` and `K ≥ 1`, which the book
  attributes to Talagrand (1994) (Theorem 1.3 there, display (1.8), pp. 31–32) and does not
  prove, as an explicit hypothesis.
* `exists_measure_lt_iSup_abs_empProc_le_corrected`: **Theorem 2.14.28 in the corrected form,
  for every `t > 0`**, from `TalagrandPolyTailBound`.
* `hasPolyUniformPacking_smulClass`: non-vacuity. The infinite class `{c g : 0 ≤ c ≤ 1}` for a
  measurable `g : 𝒳 → [0, 1]` satisfies (2.14.25) for all `Q` with `K = 2`, `V = 1`, and is
  pointwise separable; its supremum `‖𝔾ₙ‖ = |𝔾ₙ g|` is nondegenerate.

## Deviations from the book

* The book's power `V` is not proved here: the book gives no proof of it (p. 350: "For complete
  proofs of Theorems 2.14.28, 2.14.32, and 2.14.33, we refer the interested reader to Talagrand
  (1994)"); the relevant result is Talagrand (1994), Theorem 1.3 (pp. 31–32). It enters as the
  hypothesis `TalagrandPolyTailBound`, for `t ≥ √V` and `K ≥ 1` only, with (2.14.25) in the
  stronger packing form for every probability measure `Q`. Packing numbers dominate covering
  numbers (p. 147, `N(ε) ≤ D(ε)`), so the class condition is at least as strong as the cited
  theorem's, and the statement assumed is no stronger than what that theorem gives.
* Talagrand's Theorem 1.3 as printed has the same defect as the book's Theorem 2.14.28: it
  claims the bound for every `M > 0`, which the singleton counterexample below refutes for small
  `M`. His proof (Section 6, the remark after Theorem 6.6) covers small `M` by enlarging the
  constant until the right side is at least `1`, which works only for `M ≥ √v` (his `v` is the
  book's `V`). This is why the hypothesis is restricted to `t ≥ √V`. His condition (1.6) is
  stated "given `ε > 0`", which no nonempty class satisfies for `ε` beyond his `V` (the book's
  `K`); it is read here, as intended, for `0 < ε < K`.
* Theorem 2.14.28 under the bracketing condition (2.14.26) is treated separately
  (`exists_measure_lt_iSup_abs_empProc_le_corrected_bracketing`, from the bracketing case of
  Talagrand's Theorem 1.3); the book proves no form of it (p. 350: its proof assumes (2.14.25)).

## Book notes (checked)

* p. 346, Theorem 2.14.28: "for every `t > 0`" fails for `t < √V / D` (see above). The printed
  factor should read `(D (t ∨ √V)/√V)^V`, equivalently the bound is asserted for `t ≥ √V`.
* p. 348, Theorem 2.14.33: if (2.14.34) is read for `ε ≤ δ ≤ 1/2` (the sets `𝒞_δ` stop growing
  at `δ = 1/2`), the case `W = 0` is admissible and the assertion fails for small `t`, as above.
  If (2.14.34) is read literally, for all `δ ≥ ε > 0`, then for a nonempty class and
  `ε = δ → ∞` the left side is `1` while the right side is `K′ δ^{W − V′}`, which forces
  `W ≥ V′`; then the book's example of lower-left subrectangles of `[0, 1]^d` (`V′ = d`, `W = 1`)
  does not satisfy (2.14.34) for `d ≥ 2`. Either reading contradicts part of the page.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The empirical process of one `{0, 1}`-valued function at one observation -/

/-- For a single function `f` with values in `{0, 1}` and mean `P f = 1/2`, the empirical process
at one observation has absolute value `1/2` at every sample. -/
theorem iSup_abs_empProc_singleton_eq_half (P : Measure 𝒳) {f : 𝒳 → ℝ}
    (h01 : ∀ x, f x = 0 ∨ f x = 1) (hmean : ∫ x, f x ∂P = 1 / 2) (y : Fin 1 → 𝒳) :
    ⨆ g : ({f} : Set (𝒳 → ℝ)), |empProc P (g : 𝒳 → ℝ) y| = 1 / 2 := by
  rw [ciSup_unique]
  simp only [Set.default_coe_singleton, empProc, hmean, Nat.cast_one, Real.sqrt_one, inv_one,
    one_mul, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  rcases h01 (y 0) with h | h <;> rw [h] <;> norm_num [abs_of_neg, abs_of_pos]

/-- For a single `{0, 1}`-valued function with `P f = 1/2`, the tail probability of `‖𝔾₁‖` at
every `t < 1/2` is `1`. -/
theorem measure_lt_iSup_abs_empProc_singleton_eq_one (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (h01 : ∀ x, f x = 0 ∨ f x = 1) (hmean : ∫ x, f x ∂P = 1 / 2) {t : ℝ}
    (ht : t < 1 / 2) :
    (Measure.pi fun _ : Fin 1 => P)
        {y | t < ⨆ g : ({f} : Set (𝒳 → ℝ)), |empProc P (g : 𝒳 → ℝ) y|} = 1 := by
  have : {y : Fin 1 → 𝒳 | t < ⨆ g : ({f} : Set (𝒳 → ℝ)), |empProc P (g : 𝒳 → ℝ) y|} =
      Set.univ := Set.eq_univ_of_forall fun y => by
    simp only [Set.mem_ofPred_eq]
    rw [iSup_abs_empProc_singleton_eq_half P h01 hmean y]
    exact ht
  rw [this, measure_univ]

/-- A singleton class has packing numbers at most `1` in every `L_r(Q)` and at every `ε`. -/
theorem lpPackingNumber_singleton_le_one (r : ℝ≥0∞) (Q : Measure 𝒳) (ε : ℝ≥0∞)
    (f : 𝒳 → ℝ) : lpPackingNumber r Q ε ({f} : Set (𝒳 → ℝ)) ≤ 1 :=
  iSup_le fun _ => iSup_le fun hS => iSup_le fun _ =>
    (Set.encard_le_encard hS).trans (by rw [Set.encard_singleton])

/-! ### Condition (2.14.25) in packing form -/

/-- Condition (2.14.25) (p. 346) in packing form for every probability measure: for every
probability measure `Q` on `𝒳` and every `0 < ε < K`, the `L₂(Q)` packing number
`D(ε, F, L₂(Q))` is at most `(K/ε)^V`. Since `N(ε, F, L₂(Q)) ≤ D(ε, F, L₂(Q))` (p. 147), this
implies (2.14.25) with covering numbers. -/
def HasPolyUniformPacking (F : Set (𝒳 → ℝ)) (K V : ℝ) : Prop :=
  ∀ Q : Measure 𝒳, IsProbabilityMeasure Q → ∀ ε : ℝ, 0 < ε → ε < K →
    (lpPackingNumber 2 Q (ENNReal.ofReal ε) F : ℝ≥0∞) ≤ ENNReal.ofReal ((K / ε) ^ V)

/-- A singleton class satisfies (2.14.25) in packing form for every `K`, `V ≥ 0`. -/
theorem hasPolyUniformPacking_singleton (f : 𝒳 → ℝ) {K V : ℝ} (hV : 0 ≤ V) :
    HasPolyUniformPacking ({f} : Set (𝒳 → ℝ)) K V := by
  intro Q _ ε hε hεK
  have h1 : (1 : ℝ) ≤ (K / ε) ^ V :=
    Real.one_le_rpow (by rw [le_div_iff₀ hε]; linarith) hV
  calc (lpPackingNumber 2 Q (ENNReal.ofReal ε) ({f} : Set (𝒳 → ℝ)) : ℝ≥0∞)
      ≤ ((1 : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 (lpPackingNumber_singleton_le_one _ _ _ f)
    _ = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal ((K / ε) ^ V) := ENNReal.ofReal_le_ofReal h1

omit [MeasurableSpace 𝒳] in
/-- A singleton class satisfies the empirical form of (2.14.25) for every `K`, `V ≥ 0`. -/
theorem hasPolyEmpiricalCovering_singleton_of_nonneg (f : 𝒳 → ℝ) {K V : ℝ} (hV : 0 ≤ V) :
    HasPolyEmpiricalCovering ({f} : Set (𝒳 → ℝ)) K V := by
  intro N z ε hε hεK
  refine ⟨{fun i => f (z i)}, ?_, fun g hg => ⟨fun i => f (z i), Finset.mem_singleton_self _,
    ?_⟩⟩
  · rw [Finset.card_singleton, Nat.cast_one]
    exact Real.one_le_rpow (by rw [le_div_iff₀ hε]; linarith) hV
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity

/-! ### The printed Theorem 2.14.28 fails for small `t` -/

/-- The indicator of `true` on `Bool`. -/
private noncomputable def indTrue : Bool → ℝ := fun b => if b then 1 else 0

private theorem indTrue_mem (b : Bool) : indTrue b = 0 ∨ indTrue b = 1 := by
  cases b <;> simp [indTrue]

private theorem integral_indTrue : ∫ b, indTrue b ∂KleinRio.fairCoin = 1 / 2 := by
  rw [KleinRio.integral_fairCoin]; simp [indTrue]

private theorem isPointwiseSeparable_singleton (P : Measure 𝒳) (f : 𝒳 → ℝ) :
    IsPointwiseSeparable P {f} {f} :=
  isPointwiseSeparable_of_forall subset_rfl (Set.countable_singleton f)
    fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun _ => tendsto_const_nhds⟩

/-- **The printed Theorem 2.14.28 (p. 346) is false for small `t`.** For every `K`, `V > 0`
and every constant `D`, there are a probability space (the fair coin on `Bool`), a class (the
single indicator `1{true}`) satisfying every hypothesis of the theorem (pointwise separable,
measurable, `[0, 1]`-valued, (2.14.25) for every probability measure `Q` in packing form and in
the empirical covering form of the library), a sample size (`n = 1`) and `t > 0` with
`((D t ∨ √V)/√V)^V e^{−2t²} < P(‖𝔾ₙ‖_F > t)`. -/
theorem exists_measure_tail_gt_printed_polyCovering (K : ℝ) {V : ℝ} (hV : 0 < V) (D : ℝ) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (f : Bool → ℝ) (t : ℝ),
      IsPointwiseSeparable P {f} {f} ∧ Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      HasPolyUniformPacking ({f} : Set (Bool → ℝ)) K V ∧
      HasPolyEmpiricalCovering ({f} : Set (Bool → ℝ)) K V ∧ 0 < t ∧
      ENNReal.ofReal ((max (D * t) (√V) / √V) ^ V * exp (-(2 * t ^ 2))) <
        (Measure.pi fun _ : Fin 1 => P)
          {y | t < ⨆ g : ({f} : Set (Bool → ℝ)), |empProc P (g : Bool → ℝ) y|} := by
  have hsV : 0 < √V := Real.sqrt_pos.2 hV
  -- choose `t > 0` small enough that `D t ≤ √V` and `t < 1/2`
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), D * t < √V ∧ t < 1 / 2 := by
    refine (Filter.Eventually.and ?_ ?_).filter_mono nhdsWithin_le_nhds
    · have : Tendsto (fun t : ℝ => D * t) (𝓝 0) (𝓝 (D * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds hsV)
    · exact gt_mem_nhds (by norm_num)
  obtain ⟨t, ⟨hDt, ht2⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨KleinRio.fairCoin, inferInstance, indTrue, t, isPointwiseSeparable_singleton _ _,
    Measurable.of_discrete, fun b => by cases b <;> simp [indTrue],
    hasPolyUniformPacking_singleton _ hV.le,
    hasPolyEmpiricalCovering_singleton_of_nonneg _ hV.le, ht0, ?_⟩
  rw [measure_lt_iSup_abs_empProc_singleton_eq_one _ indTrue_mem integral_indTrue ht2,
    max_eq_right hDt.le, div_self hsV.ne', Real.one_rpow, one_mul, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.exp_lt_one_iff.2 ?_)
  have : 0 < t ^ 2 := pow_pos (Set.mem_Ioi.1 ht0) 2
  linarith

universe u

/-- The printed statement of **Theorem 2.14.28** (p. 346) for a given `K`: some constant `D`
works for every `V ≥ 1`, every pointwise separable class of measurable `[0, 1]`-valued functions
satisfying (2.14.25) (in packing form for all probability measures), every `n ≥ 1` and every
`t > 0`. It is false (`not_forall_tail_le_printed_polyCovering`). -/
def PrintedPolyTailBound (K : ℝ) : Prop :=
  ∃ D : ℝ, ∀ V : ℝ, 1 ≤ V → ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
    (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    HasPolyUniformPacking F K V → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
    (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal ((max (D * t) (√V) / √V) ^ V * exp (-(2 * t ^ 2)))

/-- **The printed Theorem 2.14.28 is false** for every `K` (already on `Bool`, with `V = 1`,
`n = 1` and a single indicator). -/
theorem not_forall_tail_le_printed_polyCovering (K : ℝ) :
    ¬ PrintedPolyTailBound.{0} K := by
  rintro ⟨D, hD⟩
  obtain ⟨P, hP, f, t, hsep, hfm, hf01, hpack, -, ht, hlt⟩ :=
    exists_measure_tail_gt_printed_polyCovering K one_pos D
  have := hD 1 le_rfl P {f} {f} hsep (by simpa using hfm) (by simpa using hf01) hpack 1
    one_pos t ht
  exact (lt_irrefl _ (hlt.trans_le this))

/-- **The printed Theorem 2.14.33 (p. 348) fails for `W = 0`.** With `W = 0` the threshold
`t > K √W` is `t > 0` and the bound is `D t^{2V′} e^{−2t²}`. For every `D` and `V′ > 0` there is
`0 < t < 1/2` at which this bound is below `1`, while for the fair coin and the single indicator
`1{true}` (a class of one set `C = {true}` with `P(C) = 1/2`, so `𝒞_δ = 𝒞` for every `δ ≥ 0`;
(2.14.30) holds with any `K ≥ 1`, `V ≥ 1`, and (2.14.34) holds for `ε ≤ δ ≤ 1/2` with `W = 0`,
`K′ = 1`, since all covering numbers are `1`), `P(‖𝔾₁‖_𝒞 > t) = 1`. The facts in parentheses
about (2.14.30) and (2.14.34) are checked in prose only; the theorem formalizes the comparison of
the bound with the tail probability. -/
theorem exists_measure_tail_gt_printed_localEntropy (D : ℝ) {V' : ℝ} (hV' : 0 < V') :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧
      ENNReal.ofReal (D * t ^ (2 * V') * exp (-(2 * t ^ 2))) <
        (Measure.pi fun _ : Fin 1 => KleinRio.fairCoin)
          {y | t < ⨆ g : ({indTrue} : Set (Bool → ℝ)),
            |empProc KleinRio.fairCoin (g : Bool → ℝ) y|} := by
  have hlim : Tendsto (fun t : ℝ => D * t ^ (2 * V') * exp (-(2 * t ^ 2))) (𝓝 0)
      (𝓝 (D * (0 : ℝ) ^ (2 * V') * exp (-(2 * (0 : ℝ) ^ 2)))) := by
    refine (tendsto_const_nhds.mul ?_).mul ?_
    · exact (Real.continuousAt_rpow_const 0 (2 * V') (Or.inr (by linarith))).tendsto
    · exact ((continuous_exp.comp ((continuous_const.mul
        (continuous_pow 2)).neg))).tendsto 0
  rw [Real.zero_rpow (by linarith), mul_zero, zero_mul] at hlim
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      D * t ^ (2 * V') * exp (-(2 * t ^ 2)) < 1 ∧ t < 1 / 2 :=
    ((hlim.eventually (gt_mem_nhds one_pos)).and (gt_mem_nhds (by norm_num))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨hb, ht2⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨t, ht0, ht2, ?_⟩
  rw [measure_lt_iSup_abs_empProc_singleton_eq_one _ indTrue_mem integral_indTrue ht2,
    ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hb

/-! ### The corrected form -/

/-- For `D ≥ 1` and `t ≥ √V`, the printed factor `(D t ∨ √V)/√V` of Theorem 2.14.28 equals the
corrected factor `D (t ∨ √V)/√V`. -/
theorem polyTailBound_corrected_eq_printed {D V t : ℝ} (hD : 1 ≤ D) (ht : √V ≤ t) :
    max (D * t) (√V) / √V = D * max t (√V) / √V := by
  have ht0 : 0 ≤ t := (Real.sqrt_nonneg V).trans ht
  rw [max_eq_left ht, max_eq_left (ht.trans (le_mul_of_one_le_left ht0 hD))]

/-- For `D ≥ e²`, `V > 0` and `|t| ≤ √V`, the corrected bound `(D (t ∨ √V)/√V)^V e^{−2t²}` is at
least `1`, so it holds trivially there. -/
theorem one_le_polyTailBound_corrected {D V t : ℝ} (hD : exp 2 ≤ D) (hV : 0 < V)
    (ht : t ^ 2 ≤ V) : 1 ≤ (D * max t (√V) / √V) ^ V * exp (-(2 * t ^ 2)) := by
  have hsV : 0 < √V := Real.sqrt_pos.2 hV
  have htV : t ≤ √V := by
    rcases le_or_gt t 0 with h | h
    · exact h.trans hsV.le
    · exact Real.le_sqrt_of_sq_le ht
  have hD0 : 0 < D := (exp_pos 2).trans_le hD
  rw [max_eq_right htV, mul_div_assoc, div_self hsV.ne', mul_one,
    Real.rpow_def_of_pos hD0, ← Real.exp_add, Real.one_le_exp_iff]
  have hlog : 2 ≤ Real.log D := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (exp_pos 2) hD
  nlinarith

/-- **Theorem 2.14.28 with the power `V`** (p. 346) for `t ≥ √V`, the result the book attributes
to Talagrand (1994), *Sharper bounds for Gaussian and empirical processes*, Ann. Probab. 22,
28–76 (Theorem 1.3, display (1.8), pp. 31–32: for a countable class of measurable `f` with
`0 ≤ f ≤ 1`, `V, v ≥ 1` and `N(F, L₂(Q), ε) ≤ (V/ε)^v` for finitely supported `Q`,
`P(‖∑ᵢ (f(Xᵢ) − Pf)‖_F ≥ M√n) ≤ (K(V) M/√v)^v e^{−2M²}` with `K(V)` depending on `V` only; his
`V, v, M` are the book's `K, V, t`; the claim for `M < √v` is false, see the module docstring),
and does not prove
(p. 350). As in the book (p. 346), `K ≥ 1`: for `K ≤ 0` condition (2.14.25) is vacuous and the
bound fails (e.g. indicators of finite unions of rational intervals in `[0, 1]`, for which
`‖𝔾ₙ‖ = √n` can occur). For `K ≥ 1` there is `D > 0` such that for every
`V ≥ 1`, every pointwise separable class `F` of measurable functions `f : 𝒳 → [0, 1]` satisfying
(2.14.25) (here in the stronger packing form for every probability measure `Q`), every `n ≥ 1`
and every `t ≥ √V`, `P(‖𝔾ₙ‖_F > t) ≤ (D t/√V)^V e^{−2t²}`. This is the book's statement on the
range `t ≥ √V`, where the printed factor `(D t ∨ √V)/√V` equals `D t/√V` (for `D ≥ 1`), with a
hypothesis at least as strong (packing numbers dominate covering numbers, p. 147); it is used
only as an explicit hypothesis. Talagrand assumes the class countable; a pointwise separable `F`
has, for almost every sample, the same supremum as its countable subclass `G`, which inherits the
other hypotheses. -/
def TalagrandPolyTailBound (K : ℝ) : Prop :=
  1 ≤ K → ∃ D : ℝ, 0 < D ∧ ∀ V : ℝ, 1 ≤ V → ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
    (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    HasPolyUniformPacking F K V → ∀ n : ℕ, 0 < n → ∀ t : ℝ, √V ≤ t →
    (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal ((D * t / √V) ^ V * exp (-(2 * t ^ 2)))

/-- **Theorem 2.14.28** (p. 346) **in the corrected form, for every `t > 0`**: given the power-`V`
bound of Talagrand (1994) on `t ≥ √V` (`TalagrandPolyTailBound K`) and `K ≥ 1` (as in the book),
there is `D > 0`, depending on
`K` only (through the constant of the hypothesis), such that for every `V ≥ 1`, every pointwise
separable class `F` of measurable `f : 𝒳 → [0, 1]` satisfying (2.14.25) in packing form for
every probability measure, every `n ≥ 1` and every `t > 0`,
`P(‖𝔾ₙ‖_F > t) ≤ (D (t ∨ √V)/√V)^V e^{−2t²}`.

Deviation from the book: the printed factor is `(D t ∨ √V)/√V`, which makes the statement false
for `t < √V / D` (`not_forall_tail_le_printed_polyCovering`); the two factors agree for `t ≥ √V`
(`polyTailBound_corrected_eq_printed`). The power `V` itself is not proved: it is the hypothesis.
The power `3V + δ`, which the book proves, is `measure_lt_iSup_abs_empProc_le_polyCovering`. -/
theorem exists_measure_lt_iSup_abs_empProc_le_corrected {K : ℝ} (hK : 1 ≤ K)
    (hT : TalagrandPolyTailBound.{u} K) :
    ∃ D : ℝ, 0 < D ∧ ∀ V : ℝ, 1 ≤ V → ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
      (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      HasPolyUniformPacking F K V → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal ((D * max t (√V) / √V) ^ V * exp (-(2 * t ^ 2))) := by
  obtain ⟨D₀, hD₀, hT⟩ := hT hK
  refine ⟨max D₀ (exp 2), lt_max_of_lt_left hD₀, ?_⟩
  intro V hV 𝒳 _ P _ F G hsep hFm hF01 hpack n hn t ht
  have hV0 : 0 < V := one_pos.trans_le hV
  have hsV : 0 < √V := Real.sqrt_pos.2 hV0
  rcases le_or_gt (√V) t with htV | htV
  · refine (hT V hV P F G hsep hFm hF01 hpack n hn t htV).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    all_goals exact le_max_left _ _
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_polyTailBound_corrected (le_max_right _ _) hV0 ?_)
    have := Real.sq_sqrt hV0.le
    nlinarith

/-! ### Non-vacuity: an infinite class with `K = 2`, `V = 1` -/

/-- The class `{c g : 0 ≤ c ≤ 1}` of multiples of a fixed function `g`. -/
def smulClass (g : 𝒳 → ℝ) : Set (𝒳 → ℝ) := (fun c : ℝ => c • g) '' Set.Icc 0 1

omit [MeasurableSpace 𝒳] in
/-- An `ε`-separated finite subset of `[0, 1]` has at most `⌊1/ε⌋ + 1` points. -/
theorem card_le_of_separated_Icc {S : Finset ℝ} (hS : ∀ c ∈ S, c ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → ε < |c - c'|) :
    S.card ≤ ⌊1 / ε⌋₊ + 1 := by
  have hmap : ∀ c ∈ S, ⌊c / ε⌋₊ ∈ Finset.range (⌊1 / ε⌋₊ + 1) := fun c hc => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hS c hc).2 hε.le)
  have hinj : Set.InjOn (fun c => ⌊c / ε⌋₊) S := by
    intro c hc c' hc' heq
    by_contra hne
    have h := hsep c hc c' hc' hne
    have hc0 : 0 ≤ c / ε := div_nonneg (hS c hc).1 hε.le
    have hc0' : 0 ≤ c' / ε := div_nonneg (hS c' hc').1 hε.le
    have h1 := Nat.floor_le hc0
    have h2 := Nat.lt_floor_add_one (c / ε)
    have h3 := Nat.floor_le hc0'
    have h4 := Nat.lt_floor_add_one (c' / ε)
    simp only at heq
    rw [heq] at h1 h2
    have : |c / ε - c' / ε| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at this
    linarith
  simpa using Finset.card_le_card_of_injOn _ hmap hinj

/-- **Non-vacuity of `HasPolyUniformPacking`** with an infinite class: for a measurable
`g : 𝒳 → [0, 1]`, the class `{c g : 0 ≤ c ≤ 1}` satisfies (2.14.25) in packing form for every
probability measure `Q`, with `K = 2` and `V = 1`. -/
theorem hasPolyUniformPacking_smulClass {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    HasPolyUniformPacking (smulClass g) 2 1 := by
  classical
  intro Q _ ε hε hε2
  -- distances in the class are at most the distances of the coefficients
  have hdist : ∀ c c' : ℝ, eLpNorm (c • g - c' • g) 2 Q ≤ ENNReal.ofReal |c - c'| := by
    intro c c'
    refine (eLpNorm_le_of_ae_bound (C := |c - c'|)
      ((hgm.const_smul c).sub (hgm.const_smul c')).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, ← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg (hg x).1]; exact (hg x).2)
    · simp
  -- bound every finite separated subset
  have hfin : lpPackingNumber 2 Q (ENNReal.ofReal ε) (smulClass g) ≤ (⌊1 / ε⌋₊ + 1 : ℕ) := by
    refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
    choose! c hc hcg using fun f (hf : f ∈ S) => hS hf
    have hcsep : ∀ a ∈ S.image c, ∀ b ∈ S.image c, a ≠ b → ε < |a - b| := by
      intro a ha b hb hab
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hb
      have hff' : f ≠ f' := fun h => hab (h ▸ rfl)
      have h := hsep (Finset.mem_coe.2 hf) (Finset.mem_coe.2 hf') hff'
      rw [← hcg f hf, ← hcg f' hf'] at h
      have := h.trans_le (hdist _ _)
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 this
    have hinj : Set.InjOn c S := by
      intro f hf f' hf' heq
      by_contra hne
      have h := hsep hf hf' hne
      rw [← hcg f hf, ← hcg f' hf', heq, sub_self, eLpNorm_zero] at h
      simp at h
    rw [← Finset.card_image_of_injOn hinj]
    exact card_le_of_separated_Icc (fun a ha => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 ha; exact hc f hf) hε hcsep
  have hreal : ((⌊1 / ε⌋₊ + 1 : ℕ) : ℝ) ≤ (2 / ε) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    rcases le_or_gt ε 1 with h1 | h1
    · have := Nat.floor_le (div_nonneg zero_le_one hε.le)
      push_cast
      have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
      calc (⌊1 / ε⌋₊ : ℝ) + 1 ≤ 1 / ε + 1 / ε := by linarith
        _ = 2 / ε := by ring
    · rw [Nat.floor_eq_zero.2 ((div_lt_one hε).2 h1)]
      norm_num
      rw [le_div_iff₀ hε]; linarith
  calc (lpPackingNumber 2 Q (ENNReal.ofReal ε) (smulClass g) : ℝ≥0∞)
      ≤ (((⌊1 / ε⌋₊ + 1 : ℕ) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 hfin
    _ = ENNReal.ofReal ((⌊1 / ε⌋₊ + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
    _ ≤ ENNReal.ofReal ((2 / ε) ^ (1 : ℝ)) := ENNReal.ofReal_le_ofReal hreal

/-- The multiples `c g` with `c = min 1 (k/(m+1))`, `k, m ∈ ℕ`: a countable subclass of
`smulClass g`. -/
noncomputable def smulClassRat (g : 𝒳 → ℝ) : Set (𝒳 → ℝ) :=
  Set.range fun p : ℕ × ℕ => min 1 ((p.1 : ℝ) / (p.2 + 1)) • g

/-- **Non-vacuity of pointwise separability** for `smulClass g`, through the countable subclass
`smulClassRat g`, for a measurable `g : 𝒳 → [0, 1]` and a probability measure `P`. -/
theorem isPointwiseSeparable_smulClass (P : Measure 𝒳) [IsProbabilityMeasure P] {g : 𝒳 → ℝ}
    (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    IsPointwiseSeparable P (smulClass g) (smulClassRat g) := by
  refine isPointwiseSeparable_of_forall ?_ (Set.countable_range _) ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    set q : ℕ → ℝ := fun m => min 1 ((⌊c * (m + 1)⌋₊ : ℝ) / (m + 1)) with hq
    have hqc : Tendsto q atTop (𝓝 c) := by
      have h1 : Tendsto (fun m : ℕ => (⌊c * (m + 1)⌋₊ : ℝ) / (m + 1)) atTop (𝓝 c) := by
        have hlow : ∀ m : ℕ, c - 1 / (m + 1) ≤ (⌊c * (m + 1)⌋₊ : ℝ) / (m + 1) := fun m => by
          have hm : (0 : ℝ) < m + 1 := by positivity
          rw [le_div_iff₀ hm, sub_mul, div_mul_cancel₀ _ hm.ne']
          linarith [Nat.lt_floor_add_one (c * (m + 1))]
        have hup : ∀ m : ℕ, (⌊c * (m + 1)⌋₊ : ℝ) / (m + 1) ≤ c := fun m => by
          have hm : (0 : ℝ) < m + 1 := by positivity
          rw [div_le_iff₀ hm]
          exact Nat.floor_le (mul_nonneg hc.1 hm.le)
        have hl : Tendsto (fun m : ℕ => c - 1 / ((m : ℝ) + 1)) atTop (𝓝 c) := by
          have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa using this
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup
      have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).min h1
      rwa [min_eq_right hc.2] at h2
    refine ⟨fun m => q m • g, fun m => ⟨(⌊c * (m + 1)⌋₊, m), by simp [hq]⟩, ?_, fun z => ?_⟩
    · have hle : ∀ m, eLpNorm (q m • g - c • g) 2 P ≤ ENNReal.ofReal |q m - c| := by
        intro m
        refine (eLpNorm_le_of_ae_bound (C := |q m - c|)
          ((hgm.const_smul _).sub (hgm.const_smul c)).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)).trans ?_
        · rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul, ← sub_mul, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (by rw [abs_of_nonneg (hg x).1]; exact (hg x).2)
        · simp
      have hlim : Tendsto (fun m => ENNReal.ofReal |q m - c|) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have := (hqc.sub_const c).abs
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => zero_le) hle
    · exact (hqc.mul_const (g z))

/-- **Non-vacuity of `exists_measure_lt_iSup_abs_empProc_le_corrected`**: apart from the cited
hypothesis, its hypotheses hold for an infinite class with `K = 2`, `V = 1`: for a measurable
`g : 𝒳 → [0, 1]`, the class `{c g : 0 ≤ c ≤ 1}` is pointwise separable, measurable,
`[0, 1]`-valued and satisfies (2.14.25) in packing form. Its supremum
`‖𝔾ₙ‖ = sup_c |c 𝔾ₙ g| = |𝔾ₙ g|` is nondegenerate whenever `g` is not `P`-a.s. constant; the
conclusion then bounds `P(|𝔾ₙ g| > t)` by `(D (t ∨ 1))^1 e^{−2t²}`, which is below `1` for large
`t`. -/
example (P : Measure 𝒳) [IsProbabilityMeasure P] {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    IsPointwiseSeparable P (smulClass g) (smulClassRat g) ∧
      (∀ f ∈ smulClass g, Measurable f) ∧ (∀ f ∈ smulClass g, ∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      HasPolyUniformPacking (smulClass g) 2 1 := by
  refine ⟨isPointwiseSeparable_smulClass P hgm hg, ?_, ?_, hasPolyUniformPacking_smulClass hgm hg⟩
  · rintro _ ⟨c, -, rfl⟩
    exact hgm.const_smul c
  · rintro _ ⟨c, hc, rfl⟩ x
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc.1 (hg x).1, by nlinarith [hc.1, hc.2, (hg x).1, (hg x).2]⟩

end EmpiricalProcess.SamplingWithoutReplacement
