/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Signed

/-!
# Extended-real outer integrals

van der Vaart and Wellner (2023), §1.2, pp. 6–12, for arbitrary maps `T : Ω → EReal`.

## Lemma 1.2.2 (iv) for signed measurable `S`

`erealCover_mul_ae_eq_of_measurable`: for a measurable real-valued `S` and arbitrary
`T : Ω → EReal`, `(S T)* = S 1{S > 0} T* + S 1{S < 0} T_*` almost surely (Lemma 1.2.2 (iv),
p. 7), in the book's form, with Mathlib's `EReal` products (`0 · (±∞) = 0`). The book allows
extended-real `S` "provided the statement is well-defined"; the finiteness of `S` is the
library's hypothesis. With finite `S` the right side is always defined: at most one of the two
terms is nonzero. The proof is the book's (p. 8), with division by `S` on `{S ≠ 0}` replaced by
multiplication by the real number `S⁻¹`.

## The extended-real outer integral (p. 6)

The expectation of a measurable `U : Ω → EReal` is `E U = E U⁺ − E U⁻` (`erealIntegral`), with
`E U⁺ = ∫⁻ U⁺` and `E U⁻ = ∫⁻ (−U)⁺` Mathlib lower integrals; it *exists*
(`ErealIntegralExists`) if at least one of `E U⁺`, `E U⁻` is finite, as on p. 6. When neither is
finite, `erealIntegral` takes Mathlib's value `∞ − ∞ = −∞` (a junk value, never used under an
existence hypothesis below). The outer integral (p. 6) is
`E*T = inf {E U : U ≥ T, U : Ω → EReal measurable, E U exists}` (`erealOuterExp`), and the
inner integral is `E_* T = −E*(−T)` (`erealInnerExp`).

Here `U ≥ T` is required everywhere, as in the book's definition. The measure is any finite
measure where covers are used (the book: a probability measure).

## Main declarations

* `erealCover_mul_ae_eq_of_measurable`: **Lemma 1.2.2 (iv)**.
* `erealIntegral`, `ErealIntegralExists`, `erealOuterExp`, `erealInnerExp`;
  `erealIntegral_mono_ae` (monotonicity needs no existence hypothesis with Mathlib's
  conventions).
* **Lemma 1.2.1** (p. 6), last two sentences:
  `erealOuterExp_eq_erealIntegral_erealCover` (`E*T = E T*` provided `E T*` exists),
  `erealIntegralExists_erealCover_of_lt_top` ("the latter is certainly true if `E*T < ∞`"),
  `erealIntegral_erealCover_le_erealOuterExp` (`E T* ≤ E*T` always, with Mathlib's value of
  `∞ − ∞`). Combined: `erealOuterExp_eq_top_of_not_exists` (if `E T*` does not exist, then
  `E*T = ∞`, the phenomenon of Problem 1.2.2, p. 12) and the case split `erealOuterExp_eq_ite`.
  The inner version: `erealInnerExp_eq_erealIntegral_erealMinorant`.
* Comparison with the library's other outer integrals:
  `erealOuterExp_coe_ennreal` (equals `outerLIntegral` of `Outer/Basic.lean` for
  `[0, ∞]`-valued maps), `erealOuterExp_coe_eq_outerExp` and `erealInnerExp_coe_eq_innerExp`
  (equal the real `outerExp` / `innerExp` of `Outer/Real.lean` for bounded real maps on a
  probability space). `erealOuterExp_of_measurable`: `E*T = E T` for measurable `T` whose
  expectation exists.
* Maps bounded below (the library's reduction, not in the book):
  `erealIntegral_eq_lintegral_sub_of_ge` (`E U = E (U + c)⁺ − c P(Ω)` for measurable
  `U ≥ −c`), `erealOuterExp_eq_outerLIntegral_sub_of_ge` (`E*T = E*(T + c)⁺ − c P(Ω)`).
* **Lemma 1.2.7** (p. 11), signed form for real maps bounded below:
  `erealOuterExp_prod_eq_of_ge` (`E*T = E₁ E₂* T`), derived from the `[0, ∞]` version in
  `Outer/InnerCoverFubini.lean`.

Not formalized here: Lemma 1.2.7 for real `T` unbounded below (the book's statement, under
"whenever the left side is finite"), Lemma 1.2.2 (iv) for extended-real `S`, and the concrete
Cauchy example of Problem 1.2.2 (only the general mechanism
`erealOuterExp_eq_top_of_not_exists` is given).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Lemma 1.2.2 (iv) for signed measurable `S` -/

/-- `c · (c⁻¹ · x) = x` for a nonzero real `c` and an extended real `x`. -/
theorem ereal_coe_mul_inv_mul {c : ℝ} (hc : c ≠ 0) (x : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc, EReal.coe_one, one_mul]

/-- `c⁻¹ · (c · x) = x` for a nonzero real `c` and an extended real `x`. -/
theorem ereal_coe_inv_mul_mul {c : ℝ} (hc : c ≠ 0) (x : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc, EReal.coe_one, one_mul]

omit [MeasurableSpace Ω] in
/-- The book's right side `S 1{S>0} T* + S 1{S<0} T_*` of Lemma 1.2.2 (iv) in case form. -/
theorem mul_indicator_add_mul_indicator_eq (S : Ω → ℝ) (A B : Ω → EReal) (ω : Ω) :
    (S ω : EReal) * {ω | 0 < S ω}.indicator (fun _ => (1 : EReal)) ω * A ω +
      (S ω : EReal) * {ω | S ω < 0}.indicator (fun _ => (1 : EReal)) ω * B ω =
    if 0 < S ω then (S ω : EReal) * A ω else if S ω < 0 then (S ω : EReal) * B ω else 0 := by
  rcases lt_trichotomy (S ω) 0 with h | h | h
  · have h' : ¬ 0 < S ω := not_lt.2 h.le
    simp [indicator, h, h']
  · simp [indicator, h]
  · have h' : ¬ S ω < 0 := not_lt.2 h.le
    simp [indicator, h, h']

/-- **Lemma 1.2.2 (iv)** (p. 7): for measurable `S`, `(S T)* = S 1{S>0} T* + S 1{S<0} T_*`
almost surely, for a measurable real-valued (finite) `S` and arbitrary `T : Ω → EReal` (finite
measure). The finiteness of `S` is the library's hypothesis (the book: "provided the statement
is well-defined"). Mathlib's `0 · (±∞) = 0` is used on both sides; on `{S = 0}` both sides
are `0`. -/
theorem erealCover_mul_ae_eq_of_measurable [IsFiniteMeasure μ] {S : Ω → ℝ} (hS : Measurable S)
    (T : Ω → EReal) :
    erealCover μ (fun ω => (S ω : EReal) * T ω) =ᵐ[μ] fun ω =>
      (S ω : EReal) * {ω | 0 < S ω}.indicator (fun _ => (1 : EReal)) ω * erealCover μ T ω +
        (S ω : EReal) * {ω | S ω < 0}.indicator (fun _ => (1 : EReal)) ω *
          erealMinorant μ T ω := by
  simp_rw [mul_indicator_add_mul_indicator_eq]
  set W := erealCover μ (fun ω => (S ω : EReal) * T ω) with hW
  have hWm : Measurable W := measurable_erealCover μ _
  have hSe : Measurable fun ω => (S ω : EReal) := measurable_coe_real_ereal.comp hS
  have hSi : Measurable fun ω => (((S ω)⁻¹ : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp hS.inv
  have hpos : MeasurableSet {ω | 0 < S ω} := measurableSet_lt measurable_const hS
  have hneg : MeasurableSet {ω | S ω < 0} := measurableSet_lt hS measurable_const
  have hTW : ∀ ω, (S ω : EReal) * T ω ≤ W ω := le_erealCover μ _
  -- the right side is a measurable majorant of `S T`
  refine (erealCover_ae_le (Measurable.ite hpos (hSe.mul (measurable_erealCover μ T))
    (Measurable.ite hneg (hSe.mul (measurable_erealMinorant μ T)) measurable_const))
    (Eventually.of_forall fun ω => ?_)).antisymm ?_
  · simp only [Pi.mul_apply]
    split_ifs with h1 h2
    · exact mul_le_mul_of_nonneg_left (le_erealCover μ T ω) (EReal.coe_nonneg.2 h1.le)
    · rw [mul_comm, mul_comm (S ω : EReal)]
      exact EReal.mul_le_mul_of_nonpos_right (erealMinorant_le μ T ω)
        (EReal.coe_nonpos.2 h2.le)
    · rw [le_antisymm (not_lt.1 h1) (not_lt.1 h2), EReal.coe_zero, zero_mul]
  -- `T ≤ W / S` on `{S > 0}` and `W / S ≤ T` on `{S < 0}`
  set V : Ω → EReal := fun ω =>
    if 0 < S ω then (((S ω)⁻¹ : ℝ) : EReal) * W ω else ⊤ with hV
  set V' : Ω → EReal := fun ω =>
    if S ω < 0 then (((S ω)⁻¹ : ℝ) : EReal) * W ω else ⊥ with hV'
  have hVm : Measurable V := Measurable.ite hpos (hSi.mul hWm) measurable_const
  have hV'm : Measurable V' := Measurable.ite hneg (hSi.mul hWm) measurable_const
  have hTV : ∀ ω, T ω ≤ V ω := by
    intro ω
    simp only [hV]
    split_ifs with h
    · calc T ω = (((S ω)⁻¹ : ℝ) : EReal) * ((S ω : EReal) * T ω) :=
            (ereal_coe_inv_mul_mul h.ne' (T ω)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hTW ω) (EReal.coe_nonneg.2 (inv_pos.2 h).le)
    · exact le_top
  have hV'T : ∀ ω, V' ω ≤ T ω := by
    intro ω
    simp only [hV']
    split_ifs with h
    · calc (((S ω)⁻¹ : ℝ) : EReal) * W ω
          ≤ (((S ω)⁻¹ : ℝ) : EReal) * ((S ω : EReal) * T ω) := by
            rw [mul_comm _ (W ω), mul_comm _ ((S ω : EReal) * T ω)]
            exact EReal.mul_le_mul_of_nonpos_right (hTW ω)
              (EReal.coe_nonpos.2 (inv_lt_zero.2 h).le)
        _ = T ω := ereal_coe_inv_mul_mul h.ne _
    · exact bot_le
  filter_upwards [erealCover_ae_le (μ := μ) hVm (Eventually.of_forall hTV),
    ae_le_erealMinorant (μ := μ) hV'm (Eventually.of_forall hV'T)] with ω h1 h2
  split_ifs with hp hn
  · simp only [hV, hp, ↓reduceIte] at h1
    calc (S ω : EReal) * erealCover μ T ω
        ≤ (S ω : EReal) * ((((S ω)⁻¹ : ℝ) : EReal) * W ω) :=
          mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 hp.le)
      _ = W ω := ereal_coe_mul_inv_mul hp.ne' _
  · simp only [hV', hn, ↓reduceIte] at h2
    calc (S ω : EReal) * erealMinorant μ T ω
        ≤ (S ω : EReal) * ((((S ω)⁻¹ : ℝ) : EReal) * W ω) := by
          rw [mul_comm, mul_comm (S ω : EReal)]
          exact EReal.mul_le_mul_of_nonpos_right h2 (EReal.coe_nonpos.2 hn.le)
      _ = W ω := ereal_coe_mul_inv_mul hn.ne _
  · have h0 : S ω = 0 := le_antisymm (not_lt.1 hp) (not_lt.1 hn)
    have := hTW ω
    rwa [h0, EReal.coe_zero, zero_mul] at this

/-! ### The extended-real integral and the outer integral -/

/-- The expectation `E U = E U⁺ − E U⁻` of an extended-real map (p. 6), with `E U⁺ = ∫⁻ U⁺` and
`E U⁻ = ∫⁻ (−U)⁺`. When both are infinite it is Mathlib's `∞ − ∞ = −∞` (the library's junk
value; the book leaves `E U` undefined then). Intended for measurable `U`; for non-measurable
`U` the value is built from Mathlib's lower integrals and is not the book's `E U`. -/
noncomputable def erealIntegral (μ : Measure Ω) (U : Ω → EReal) : EReal :=
  ((∫⁻ ω, (U ω).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ ω, (-U ω).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- `E U` *exists* if at least one of `E U⁺`, `E U⁻` is finite (p. 6). -/
def ErealIntegralExists (μ : Measure Ω) (U : Ω → EReal) : Prop :=
  ∫⁻ ω, (U ω).toENNReal ∂μ ≠ ∞ ∨ ∫⁻ ω, (-U ω).toENNReal ∂μ ≠ ∞

/-- The outer integral `E*T = inf {E U : U ≥ T, U : Ω → EReal measurable, E U exists}` (p. 6),
for an arbitrary map `T : Ω → EReal`. -/
noncomputable def erealOuterExp (μ : Measure Ω) (T : Ω → EReal) : EReal :=
  ⨅ (U : Ω → EReal) (_ : Measurable U) (_ : ∀ ω, T ω ≤ U ω) (_ : ErealIntegralExists μ U),
    erealIntegral μ U

/-- The inner integral `E_* T = −E*(−T)` (p. 6). -/
noncomputable def erealInnerExp (μ : Measure Ω) (T : Ω → EReal) : EReal :=
  -erealOuterExp μ (fun ω => -T ω)

/-- Monotonicity of `E U`; with Mathlib's conventions no existence hypothesis is needed. -/
theorem erealIntegral_mono_ae {U V : Ω → EReal} (h : U ≤ᵐ[μ] V) :
    erealIntegral μ U ≤ erealIntegral μ V :=
  EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (h.mono fun _ hω => EReal.toENNReal_le_toENNReal hω)))
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (h.mono fun _ hω =>
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hω))))

theorem erealIntegral_congr_ae {U V : Ω → EReal} (h : U =ᵐ[μ] V) :
    erealIntegral μ U = erealIntegral μ V :=
  le_antisymm (erealIntegral_mono_ae h.le) (erealIntegral_mono_ae h.symm.le)

theorem ErealIntegralExists.congr {U V : Ω → EReal} (hU : ErealIntegralExists μ U)
    (h : U =ᵐ[μ] V) : ErealIntegralExists μ V := by
  have h1 : ∫⁻ ω, (U ω).toENNReal ∂μ = ∫⁻ ω, (V ω).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun ω hω => by dsimp only; rw [hω])
  have h2 : ∫⁻ ω, (-U ω).toENNReal ∂μ = ∫⁻ ω, (-V ω).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun ω hω => by dsimp only; rw [hω])
  unfold ErealIntegralExists at hU ⊢
  rwa [h1, h2] at hU

/-- If `U ≤ V` almost surely and `E V⁺ < ∞`, then `E U` exists. -/
theorem ErealIntegralExists.of_ae_le {U V : Ω → EReal} (h : U ≤ᵐ[μ] V)
    (hV : ∫⁻ ω, (V ω).toENNReal ∂μ ≠ ∞) : ErealIntegralExists μ U :=
  Or.inl (ne_top_of_le_ne_top hV
    (lintegral_mono_ae (h.mono fun _ hω => EReal.toENNReal_le_toENNReal hω)))

theorem ErealIntegralExists.neg {U : Ω → EReal} (h : ErealIntegralExists μ U) :
    ErealIntegralExists μ fun ω => -U ω := by
  unfold ErealIntegralExists at h ⊢
  simp only [neg_neg]
  exact h.symm

/-- `E(−U) = −E U` when `E U` exists. -/
theorem erealIntegral_neg {U : Ω → EReal} (h : ErealIntegralExists μ U) :
    erealIntegral μ (fun ω => -U ω) = -erealIntegral μ U := by
  unfold erealIntegral
  simp only [neg_neg]
  rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _))
    (h.imp (fun h' => EReal.coe_ennreal_eq_top_iff.not.2 h')
      (fun h' => EReal.coe_ennreal_eq_top_iff.not.2 h')), sub_eq_add_neg, add_comm]

/-- If `E U` exists and `E U < ∞`, then `E U⁺ < ∞`. -/
theorem lintegral_toENNReal_ne_top_of_erealIntegral_lt_top {U : Ω → EReal}
    (hU : ErealIntegralExists μ U) (h : erealIntegral μ U < ⊤) :
    ∫⁻ ω, (U ω).toENNReal ∂μ ≠ ∞ := by
  intro htop
  have hneg : ∫⁻ ω, (-U ω).toENNReal ∂μ ≠ ∞ := hU.resolve_left (not_not.2 htop)
  rw [erealIntegral, htop, EReal.coe_ennreal_top,
    EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.2 hneg)] at h
  exact lt_irrefl _ h

theorem erealOuterExp_le {T U : Ω → EReal} (hU : Measurable U) (hTU : ∀ ω, T ω ≤ U ω)
    (hE : ErealIntegralExists μ U) : erealOuterExp μ T ≤ erealIntegral μ U :=
  iInf_le_of_le U (iInf_le_of_le hU (iInf_le_of_le hTU (iInf_le (fun _ => _) hE)))

theorem le_erealOuterExp {T : Ω → EReal} {c : EReal}
    (h : ∀ U : Ω → EReal, Measurable U → (∀ ω, T ω ≤ U ω) → ErealIntegralExists μ U →
      c ≤ erealIntegral μ U) : c ≤ erealOuterExp μ T :=
  le_iInf fun U => le_iInf fun hU => le_iInf fun hTU => le_iInf fun hE => h U hU hTU hE

/-- `E*T = E T` for a measurable `T` whose expectation exists. -/
theorem erealOuterExp_of_measurable {T : Ω → EReal} (hT : Measurable T)
    (h : ErealIntegralExists μ T) : erealOuterExp μ T = erealIntegral μ T :=
  le_antisymm (erealOuterExp_le hT (fun _ => le_rfl) h)
    (le_erealOuterExp fun _ _ hTU _ => erealIntegral_mono_ae (Eventually.of_forall hTU))

/-! ### Lemma 1.2.1: `E*T = E T*` -/

/-- Half of the identity of **Lemma 1.2.1** (p. 6): `E T* ≤ E*T` for an arbitrary
`T : Ω → EReal`, with no existence hypothesis (when `E T*` does not exist, the left side is
Mathlib's `∞ − ∞ = −∞`). -/
theorem erealIntegral_erealCover_le_erealOuterExp [IsFiniteMeasure μ] (T : Ω → EReal) :
    erealIntegral μ (erealCover μ T) ≤ erealOuterExp μ T :=
  le_erealOuterExp fun _ hU hTU _ =>
    erealIntegral_mono_ae (erealCover_ae_le hU (Eventually.of_forall hTU))

/-- **Lemma 1.2.1** (p. 6): `E*T = E T*`, provided `E T*` exists, for an arbitrary
`T : Ω → EReal` (finite measure). -/
theorem erealOuterExp_eq_erealIntegral_erealCover [IsFiniteMeasure μ] {T : Ω → EReal}
    (h : ErealIntegralExists μ (erealCover μ T)) :
    erealOuterExp μ T = erealIntegral μ (erealCover μ T) :=
  le_antisymm (erealOuterExp_le (measurable_erealCover μ T) (le_erealCover μ T) h)
    (erealIntegral_erealCover_le_erealOuterExp T)

/-- **Lemma 1.2.1** (p. 6) for any `T*` satisfying the requirements (i) and (ii) of the lemma:
`E*T = E T*`, provided `E T*` exists. -/
theorem erealOuterExp_eq_erealIntegral_of_isCover [IsFiniteMeasure μ] {T V : Ω → EReal}
    (hV : Measurable V) (hTV : ∀ ω, T ω ≤ V ω)
    (hmin : ∀ U : Ω → EReal, Measurable U → T ≤ᵐ[μ] U → V ≤ᵐ[μ] U)
    (h : ErealIntegralExists μ V) : erealOuterExp μ T = erealIntegral μ V := by
  have hae : erealCover μ T =ᵐ[μ] V :=
    erealCover_ae_eq_of hV hTV (hmin _ (measurable_erealCover μ T)
      (Eventually.of_forall (le_erealCover μ T)))
  rw [erealOuterExp_eq_erealIntegral_erealCover (h.congr hae.symm), erealIntegral_congr_ae hae]

/-- **Lemma 1.2.1** (p. 6): "The latter is certainly true if `E*T < ∞`": if `E*T < ∞`, then
`E T*` exists (indeed `E (T*)⁺ < ∞`). -/
theorem erealIntegralExists_erealCover_of_lt_top [IsFiniteMeasure μ] {T : Ω → EReal}
    (h : erealOuterExp μ T < ⊤) : ErealIntegralExists μ (erealCover μ T) := by
  obtain ⟨U, hU, hTU, hE, hlt⟩ : ∃ U : Ω → EReal, Measurable U ∧ (∀ ω, T ω ≤ U ω) ∧
      ErealIntegralExists μ U ∧ erealIntegral μ U < ⊤ := by
    by_contra hne
    push Not at hne
    exact (not_lt.2 (le_erealOuterExp hne)) h
  exact ErealIntegralExists.of_ae_le (erealCover_ae_le hU (Eventually.of_forall hTU))
    (lintegral_toENNReal_ne_top_of_erealIntegral_lt_top hE hlt)

/-- If `E T*` does not exist, then `E*T = ∞` (the contrapositive of the last sentence of
**Lemma 1.2.1**, p. 6; this is the situation of Problem 1.2.2, p. 12). -/
theorem erealOuterExp_eq_top_of_not_exists [IsFiniteMeasure μ] {T : Ω → EReal}
    (h : ¬ ErealIntegralExists μ (erealCover μ T)) : erealOuterExp μ T = ⊤ :=
  not_lt_top_iff.1 fun h' => h (erealIntegralExists_erealCover_of_lt_top h')

open scoped Classical in
/-- The outer integral in terms of the cover: `E*T = E T*` if `E T*` exists and `E*T = ∞`
otherwise (Lemma 1.2.1, p. 6, with Problem 1.2.2). -/
theorem erealOuterExp_eq_ite [IsFiniteMeasure μ] (T : Ω → EReal) :
    erealOuterExp μ T =
      if ErealIntegralExists μ (erealCover μ T) then erealIntegral μ (erealCover μ T) else ⊤ := by
  split_ifs with h
  · exact erealOuterExp_eq_erealIntegral_erealCover h
  · exact erealOuterExp_eq_top_of_not_exists h

/-- The inner version of **Lemma 1.2.1**: `E_* T = E T_*`, provided `E T_*` exists. -/
theorem erealInnerExp_eq_erealIntegral_erealMinorant [IsFiniteMeasure μ] {T : Ω → EReal}
    (h : ErealIntegralExists μ (erealMinorant μ T)) :
    erealInnerExp μ T = erealIntegral μ (erealMinorant μ T) := by
  have h' : ErealIntegralExists μ (erealCover μ fun ω => -T ω) := by
    rw [erealCover_neg]
    exact h.neg
  rw [erealInnerExp, erealOuterExp_eq_erealIntegral_erealCover h', erealCover_neg,
    erealIntegral_neg h, neg_neg]

/-! ### Comparison with `outerLIntegral` and `outerExp` -/

theorem ereal_toENNReal_neg_coe_ennreal (x : ℝ≥0∞) : (-(x : EReal)).toENNReal = 0 :=
  EReal.toENNReal_of_nonpos (EReal.neg_le.2 (by rw [neg_zero]; exact EReal.coe_ennreal_nonneg _))

/-- For a `[0, ∞]`-valued map, `E U` is the lower integral (`E U⁻ = 0`). -/
theorem erealIntegral_coe_ennreal (V : Ω → ℝ≥0∞) :
    erealIntegral μ (fun ω => (V ω : EReal)) = ((∫⁻ ω, V ω ∂μ : ℝ≥0∞) : EReal) := by
  simp only [erealIntegral, EReal.toENNReal_coe, ereal_toENNReal_neg_coe_ennreal, lintegral_zero,
    EReal.coe_ennreal_zero, sub_zero]

theorem erealIntegralExists_coe_ennreal (V : Ω → ℝ≥0∞) :
    ErealIntegralExists μ fun ω => (V ω : EReal) :=
  Or.inr (by simp only [ereal_toENNReal_neg_coe_ennreal, lintegral_zero]; exact ENNReal.zero_ne_top)

/-- For a `[0, ∞]`-valued map, the extended-real outer integral is the outer integral
`outerLIntegral` of `Outer/Basic.lean` (finite measure). -/
theorem erealOuterExp_coe_ennreal [IsFiniteMeasure μ] (T : Ω → ℝ≥0∞) :
    erealOuterExp μ (fun ω => (T ω : EReal)) = (outerLIntegral μ T : EReal) := by
  have hae := erealCover_coe_ae_eq (μ := μ) T
  have hE : ErealIntegralExists μ (erealCover μ fun ω => (T ω : EReal)) :=
    (erealIntegralExists_coe_ennreal _).congr hae.symm
  rw [erealOuterExp_eq_erealIntegral_erealCover hE, erealIntegral_congr_ae hae,
    erealIntegral_coe_ennreal, outerLIntegral_eq_lintegral_measurableCover]

/-- For an almost surely finite `U` with integrable `toReal`, `E U` is the Bochner integral. -/
theorem erealIntegral_eq_integral_toReal {U : Ω → EReal}
    (hfin : ∀ᵐ ω ∂μ, U ω ≠ ⊤ ∧ U ω ≠ ⊥) (hi : Integrable (fun ω => (U ω).toReal) μ) :
    erealIntegral μ U = ((∫ ω, (U ω).toReal ∂μ : ℝ) : EReal) := by
  have h1 : (fun ω => (U ω).toENNReal) =ᵐ[μ] fun ω => ENNReal.ofReal (U ω).toReal :=
    hfin.mono fun ω h => EReal.toENNReal_of_ne_top h.1
  have h2 : (fun ω => (-U ω).toENNReal) =ᵐ[μ] fun ω => ENNReal.ofReal (-(U ω).toReal) :=
    hfin.mono fun ω h => by
      dsimp only
      rw [EReal.toENNReal_of_ne_top (fun h' => h.2 (EReal.neg_eq_top_iff.1 h')),
        EReal.toReal_neg_eq]
  have hp : ∫⁻ a, ENNReal.ofReal (U a).toReal ∂μ ≠ ∞ :=
    ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.2).ne
  have hn : ∫⁻ a, ENNReal.ofReal (-(U a).toReal) ∂μ ≠ ∞ :=
    ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.neg.2).ne
  rw [erealIntegral, lintegral_congr_ae h1, lintegral_congr_ae h2,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub,
    EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]

/-- For a bounded real map on a probability space, the extended-real outer integral is the real
outer expectation `outerExp` of `Outer/Real.lean`. -/
theorem erealOuterExp_coe_eq_outerExp [IsProbabilityMeasure μ] {T : Ω → ℝ}
    (hT : IsBoundedMap T) :
    erealOuterExp μ (fun ω => (T ω : EReal)) = (outerExp μ T : EReal) := by
  obtain ⟨M, hM⟩ := hT.le
  obtain ⟨m, hm⟩ := hT.ge
  set C := erealCover μ (fun ω => (T ω : EReal)) with hC
  have hCm : Measurable C := measurable_erealCover μ _
  have hmC : ∀ ω, (m : EReal) ≤ C ω := fun ω =>
    (EReal.coe_le_coe_iff.2 (hm ω)).trans (le_erealCover μ (fun ω => (T ω : EReal)) ω)
  have hCM : C ≤ᵐ[μ] fun _ => (M : EReal) :=
    erealCover_ae_le measurable_const
      (Eventually.of_forall fun ω => EReal.coe_le_coe_iff.2 (hM ω))
  have hE : ErealIntegralExists μ C := ErealIntegralExists.of_ae_le hCM (by
    rw [lintegral_const, measure_univ, mul_one]
    exact EReal.toENNReal_ne_top_iff.2 (EReal.coe_ne_top M))
  have hfin : ∀ᵐ ω ∂μ, C ω ≠ ⊤ ∧ C ω ≠ ⊥ := hCM.mono fun ω hω =>
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top M) hω,
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (hmC ω)⟩
  have hi : Integrable (fun ω => (C ω).toReal) μ :=
    (integrable_const (max |m| |M|)).mono' hCm.ereal_toReal.aestronglyMeasurable
      (hCM.mono fun ω hω => by
        obtain ⟨h1, h2⟩ := ereal_le_toReal_and_toReal_le (hmC ω) hω
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [neg_abs_le m, le_max_left |m| |M|]
        · linarith [le_abs_self M, le_max_right |m| |M|])
  rw [erealOuterExp_eq_erealIntegral_erealCover hE, erealIntegral_eq_integral_toReal hfin hi,
    outerExp_eq_integral_erealCover hT]

/-- For a bounded real map on a probability space, the extended-real inner integral is the real
inner expectation `innerExp` of `Outer/Real.lean`. -/
theorem erealInnerExp_coe_eq_innerExp [IsProbabilityMeasure μ] {T : Ω → ℝ}
    (hT : IsBoundedMap T) :
    erealInnerExp μ (fun ω => (T ω : EReal)) = (innerExp μ T : EReal) := by
  rw [erealInnerExp]
  simp_rw [← EReal.coe_neg]
  rw [erealOuterExp_coe_eq_outerExp hT.neg, innerExp, EReal.coe_neg]

/-! ### Maps bounded below: reduction to `[0, ∞]`-valued maps -/

/-- Pointwise identity behind `erealIntegral_eq_lintegral_sub_of_ge`: for `u ≥ −c`,
`u⁺ + c = (u + c)⁺ + u⁻`. -/
theorem ereal_toENNReal_add_ofReal {u : EReal} {c : ℝ} (hc : 0 ≤ c) (hu : -(c : EReal) ≤ u) :
    u.toENNReal + ENNReal.ofReal c = (u + c).toENNReal + (-u).toENNReal := by
  induction u using EReal.rec with
  | bot => exact absurd hu (not_le.2 (by rw [← EReal.coe_neg]; exact EReal.bot_lt_coe _))
  | top => simp
  | coe u =>
    rw [← EReal.coe_neg] at hu ⊢
    rw [← EReal.coe_add, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, EReal.toReal_coe,
      EReal.toReal_coe]
    have hu' : -c ≤ u := EReal.coe_le_coe_iff.1 hu
    rcases le_total 0 u with h | h
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero, ENNReal.ofReal_add h hc]
    · rw [ENNReal.ofReal_of_nonpos h, zero_add, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring

/-- For `U ≥ −c` (`c ≥ 0` real; finite measure), `E U⁻ ≤ c P(Ω) < ∞`, so `E U` exists
(measurability is not needed for this). -/
theorem erealIntegralExists_of_ge [IsFiniteMeasure μ] {U : Ω → EReal} {c : ℝ}
    (hUc : ∀ ω, -(c : EReal) ≤ U ω) : ErealIntegralExists μ U := by
  refine Or.inr (ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal c ∂μ) ?_
    (lintegral_mono fun ω => ?_))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · calc (-U ω).toENNReal ≤ ((c : ℝ) : EReal).toENNReal :=
          EReal.toENNReal_le_toENNReal (EReal.neg_le.1 (hUc ω))
      _ = ENNReal.ofReal c := by
          rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

/-- For a measurable `U ≥ −c` (`c ≥ 0` real; finite measure),
`E U = E (U + c)⁺ − c P(Ω)` (the library's reduction to lower integrals; and
`E U⁻ ≤ c P(Ω) < ∞`, so `E U` exists: `erealIntegralExists_of_ge`). -/
theorem erealIntegral_eq_lintegral_sub_of_ge [IsFiniteMeasure μ] {U : Ω → EReal}
    (hU : Measurable U) {c : ℝ} (hc : 0 ≤ c) (hUc : ∀ ω, -(c : EReal) ≤ U ω) :
    erealIntegral μ U =
      ((∫⁻ ω, (U ω + c).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((c * μ.real univ : ℝ) : EReal) := by
  set P := ∫⁻ ω, (U ω).toENNReal ∂μ with hP
  set N := ∫⁻ ω, (-U ω).toENNReal ∂μ with hN
  set V := ∫⁻ ω, (U ω + c).toENNReal ∂μ with hV
  have hK : ∫⁻ _, ENNReal.ofReal c ∂μ = ENNReal.ofReal (c * μ.real univ) := by
    rw [lintegral_const, ENNReal.ofReal_mul hc, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum : P + ENNReal.ofReal (c * μ.real univ) = V + N := by
    rw [← hK, ← lintegral_add_right _ measurable_const,
      ← lintegral_add_left (hU.add_const _).ereal_toENNReal]
    exact lintegral_congr fun ω => ereal_toENNReal_add_ofReal hc (hUc ω)
  have hNK : N ≤ ENNReal.ofReal (c * μ.real univ) := by
    rw [← hK]
    refine lintegral_mono fun ω => ?_
    calc (-U ω).toENNReal ≤ ((c : ℝ) : EReal).toENNReal :=
          EReal.toENNReal_le_toENNReal (EReal.neg_le.1 (hUc ω))
      _ = ENNReal.ofReal c := by
          rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have hNfin : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNK
  have hcμ : 0 ≤ c * μ.real univ := mul_nonneg hc measureReal_nonneg
  rw [erealIntegral]
  by_cases hPt : P = ⊤
  · have hVt : V = ⊤ := by
      by_contra hVt
      rw [hPt, top_add] at hsum
      exact ENNReal.add_ne_top.2 ⟨hVt, hNfin⟩ hsum.symm
    show (P : EReal) - N = V - _
    rw [hPt, hVt, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.2 hNfin), EReal.top_sub_coe]
  · have hVfin : V ≠ ⊤ := fun hVt => by
      rw [hVt, top_add] at hsum
      exact ENNReal.add_ne_top.2 ⟨hPt, ENNReal.ofReal_ne_top⟩ hsum
    have hr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hPt ENNReal.ofReal_ne_top, ENNReal.toReal_add hVfin hNfin,
      ENNReal.toReal_ofReal hcμ] at hr
    show (P : EReal) - N = V - _
    rw [← EReal.coe_ennreal_toReal hPt, ← EReal.coe_ennreal_toReal hNfin,
      ← EReal.coe_ennreal_toReal hVfin, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    linarith

/-- For an arbitrary `T ≥ −c` (`c ≥ 0` real; finite measure), the outer integral reduces to the
`[0, ∞]` outer integral of `Outer/Basic.lean`: `E*T = E*(T + c)⁺ − c P(Ω)`. -/
theorem erealOuterExp_eq_outerLIntegral_sub_of_ge [IsFiniteMeasure μ] {T : Ω → EReal} {c : ℝ}
    (hc : 0 ≤ c) (hTc : ∀ ω, -(c : EReal) ≤ T ω) :
    erealOuterExp μ T = ((outerLIntegral μ (fun ω => (T ω + c).toENNReal) : ℝ≥0∞) : EReal) -
      ((c * μ.real univ : ℝ) : EReal) := by
  set C := erealCover μ T with hC
  have hCc : ∀ ω, -(c : EReal) ≤ C ω := fun ω => (hTc ω).trans (le_erealCover μ T ω)
  have hE : ErealIntegralExists μ C := by
    refine Or.inr (ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal c ∂μ) ?_
      (lintegral_mono fun ω => ?_))
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · calc (-C ω).toENNReal ≤ ((c : ℝ) : EReal).toENNReal :=
            EReal.toENNReal_le_toENNReal (EReal.neg_le.1 (hCc ω))
        _ = ENNReal.ofReal c := by
            rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  rw [erealOuterExp_eq_erealIntegral_erealCover hE,
    erealIntegral_eq_lintegral_sub_of_ge (measurable_erealCover μ T) hc hCc,
    outerLIntegral_eq_lintegral_measurableCover]
  congr 2
  refine lintegral_congr_ae ?_
  -- `(T* + c)⁺ = ((T + c)⁺)*` almost surely
  set W : Ω → ℝ≥0∞ := fun ω => (T ω + c).toENNReal with hW
  have hTW : (fun ω => (W ω : EReal)) = fun ω => ((c : ℝ) : EReal) + T ω := by
    ext ω
    rw [hW, EReal.coe_toENNReal (by
      have := add_le_add_right (hTc ω) (c : EReal)
      rwa [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_comm] at this),
      add_comm]
  have h1 := erealCover_coe_ae_eq (μ := μ) W
  rw [hTW] at h1
  filter_upwards [h1, erealCover_add_ae_eq_of_measurable (μ := μ)
    (measurable_const (a := c)) T] with ω h1 h2
  rw [h2] at h1
  rw [add_comm, h1, EReal.toENNReal_coe]

/-! ### Lemma 1.2.7 for real maps bounded below -/

section LipschitzFubiniSigned

variable {X Ω₂ : Type*} [PseudoEMetricSpace X] [MeasurableSpace Ω₂] [MeasurableSpace X]
  [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X]
  {P₁ : Measure X} [IsFiniteMeasure P₁] {P₂ : Measure Ω₂} [IsFiniteMeasure P₂]

omit [PseudoEMetricSpace X] [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X] in
/-- For a real map `T ≥ −c` on `X × Ω₂`, the section outer integrals `x ↦ E₂*T(x,·)` are
bounded below by `−c P₂(Ω₂)`, so their `E₁` exists (`P₁`, `P₂` finite). -/
theorem erealIntegralExists_outer_section_of_ge {T : X × Ω₂ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hTc : ∀ p, -c ≤ T p) :
    ErealIntegralExists P₁ (fun x => erealOuterExp P₂ (fun y => (T (x, y) : EReal))) := by
  refine erealIntegralExists_of_ge (c := c * P₂.real univ) fun x => ?_
  rw [erealOuterExp_eq_outerLIntegral_sub_of_ge hc (fun y => by
    rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.2 (hTc (x, y))),
    sub_eq_add_neg, ← EReal.coe_neg]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

/-- **Lemma 1.2.7** (p. 11), Fubini's theorem for outer integrals, for real maps bounded below:
if `T ≥ −c`, `T (x, y) ≤ T (x', y) + d(x, x') H(y)` whenever `d(x, x') < δ`, and `E₂* H < ∞`,
then `E*T = E₁ E₂* T`, with the extended-real outer integral `erealOuterExp` on both sides
(and the extended-real expectation `erealIntegral` for `E₁`). No finiteness of `E*T` is needed.
The lower bound `T ≥ −c` is the library's hypothesis (the book: arbitrary real `T`, with `E*T`
finite); it reduces the statement to the `[0, ∞]` version
`outerLIntegral_prod_eq_lintegral_outerLIntegral` (whose encoding of the hypotheses is used: a
one-sided bound for all ordered pairs, a fixed radius `δ`, `H : Ω₂ → ℝ≥0`, finite `P₁`, `P₂`,
`X` a separable pseudo-emetric space with `OpensMeasurableSpace`). The map `x ↦ E₂*T(x,·)` is
continuous (hence measurable) and bounded below by `−c P₂(Ω₂)`, so its `E₁` exists in the
book's sense (`erealIntegralExists_outer_section_of_ge`). -/
theorem erealOuterExp_prod_eq_of_ge {T : X × Ω₂ → ℝ} {H : Ω₂ → ℝ≥0} {δ : ℝ≥0} {c : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hTc : ∀ p, -c ≤ T p)
    (hT : ∀ x x' y, edist x x' < δ → T (x, y) ≤ T (x', y) + (edist x x').toReal * H y)
    (hH : outerLIntegral P₂ (fun y => (H y : ℝ≥0∞)) ≠ ⊤) :
    erealOuterExp (P₁.prod P₂) (fun p => (T p : EReal)) =
      erealIntegral P₁ (fun x => erealOuterExp P₂ (fun y => (T (x, y) : EReal))) := by
  set W : X × Ω₂ → ℝ≥0∞ := fun p => ENNReal.ofReal (T p + c) with hW
  have hWe : ∀ p, ((T p : EReal) + (c : EReal)).toENNReal = W p := fun p => by
    rw [← EReal.coe_add, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have hTc' : ∀ p, -(c : EReal) ≤ (T p : EReal) := fun p => by
    rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.2 (hTc p)
  have hWlip : ∀ x x' y, edist x x' < δ →
      W (x, y) ≤ W (x', y) + edist x x' * (H y : ℝ≥0∞) := by
    intro x x' y hxx'
    have hfin : edist x x' ≠ ⊤ := ne_top_of_lt (hxx'.trans ENNReal.coe_lt_top)
    calc W (x, y) ≤ ENNReal.ofReal ((T (x', y) + c) + (edist x x').toReal * H y) :=
          ENNReal.ofReal_le_ofReal (by linarith [hT x x' y hxx'])
      _ ≤ W (x', y) + ENNReal.ofReal ((edist x x').toReal * H y) := ENNReal.ofReal_add_le
      _ = W (x', y) + edist x x' * (H y : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
            ENNReal.ofReal_coe_nnreal]
  -- the inner outer integrals
  set g : X → ℝ≥0∞ := fun x => outerLIntegral P₂ (fun y => W (x, y)) with hg
  have hgm : Measurable g := (continuous_outerLIntegral_section hδ hWlip hH).measurable
  have hinner : ∀ x, erealOuterExp P₂ (fun y => (T (x, y) : EReal)) =
      (g x : EReal) - ((c * P₂.real univ : ℝ) : EReal) := fun x => by
    rw [erealOuterExp_eq_outerLIntegral_sub_of_ge hc (fun y => hTc' (x, y))]
    simp only [hWe, hg]
  have hc₂ : 0 ≤ c * P₂.real univ := mul_nonneg hc measureReal_nonneg
  have hUc : ∀ x, -((c * P₂.real univ : ℝ) : EReal) ≤
      (g x : EReal) - ((c * P₂.real univ : ℝ) : EReal) := fun x => by
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)
  have hUm : Measurable fun x => (g x : EReal) - ((c * P₂.real univ : ℝ) : EReal) :=
    (measurable_coe_ennreal_ereal.comp hgm).sub measurable_const
  simp_rw [hinner]
  rw [erealIntegral_eq_lintegral_sub_of_ge hUm hc₂ hUc,
    erealOuterExp_eq_outerLIntegral_sub_of_ge hc hTc']
  simp only [hWe, EReal.sub_add_cancel, EReal.toENNReal_coe]
  rw [outerLIntegral_prod_eq_lintegral_outerLIntegral hδ hWlip hH, measureReal_def,
    measureReal_def, measureReal_def, ← univ_prod_univ, Measure.prod_prod,
    ENNReal.toReal_mul]
  congr 2
  ring

end LipschitzFubiniSigned

end EmpiricalProcess
