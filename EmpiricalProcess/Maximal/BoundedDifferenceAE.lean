/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BoundedDifference

/-!
# The bounded difference inequality under an almost-sure condition

van der Vaart and Wellner (2023), §2.15.1, **Proposition 2.15.3** (printed p. 365) in the form
stated there: the bounded difference condition (2.15.2) is only required for almost every
`(x₁, …, xₙ, yᵢ)` relative to the law of `(X₁, …, Xₙ, Yᵢ)`, with `Yᵢ` an independent copy of
`Xᵢ`.

## Main results

* `BoundedDifference.AEBoundedDifferences`: the almost-sure form of (2.15.2) on a finite product
  `∏ᵢ Eᵢ` of probability spaces: for each `i`, `|T x − T(x with xᵢ replaced by a)| ≤ cᵢ` for
  `(∏ⱼ Pⱼ) × Pᵢ`-almost every `(x, a)`.
* `BoundedDifference.AEBoundedDifferences.exists_ae_abs_le`: such a measurable `T` is essentially
  bounded (so `ET` exists).
* `BoundedDifference.integral_exp_mul_sub_le_of_ae`: the Laplace transform bound
  `E e^{λ(T − ET)} ≤ exp(λ² ∑ᵢ cᵢ²/8)`; `hasSubgaussianMGF_of_ae` its sub-Gaussian form.
* `BoundedDifference.measureReal_sub_integral_ge_le_of_ae`,
  `measureReal_sub_integral_le_neg_le_of_ae`, `measureReal_abs_sub_integral_ge_le_of_ae`:
  **Proposition 2.15.3**, both tails and the two-sided bound, under the almost-sure condition.
* `BoundedDifference.HasBoundedDifferences.aeBoundedDifferences`: the everywhere condition
  implies the almost-sure one, so the results of `EmpiricalProcess.Probability.BoundedDifference`
  are special cases.
* `BoundedDifference.aeBoundedDifferences_indicator_example`: the almost-sure condition is
  strictly weaker (a measurable `T` satisfying it with `c = 1` but not the everywhere condition),
  with the nontrivial conclusion `P(T − ET ≥ t) ≤ exp(−2t²)`.

## Proof

As in `EmpiricalProcess.Probability.BoundedDifference`, the book's Doob-martingale argument is run
as an induction on the number of coordinates through the product structure, without conditional
expectations. Writing `x = (a, y)`, the function `g(a) = ∫ T(a, y) dy` satisfies
`g(a) − g(a') ≤ c₀` for almost every `(a, a')` (integrate the condition at coordinate `0` over `y`,
by Fubini), hence takes its values in `[L, L + c₀]` almost surely with `L` the essential infimum
of `g`: this is the book's use of the essential infimum and supremum in the definitions of `Aᵢ`
and `Bᵢ`. For almost every `a`, the section `y ↦ T(a, y)` satisfies the almost-sure condition for
the remaining coordinates (Fubini again), and the induction hypothesis applies to it. Essential
boundedness of `T` is carried along the induction: the section at a suitable fixed `a'` is
essentially bounded, and `|T(a, y) − T(a', y)| ≤ c₀` almost surely.

## Conventions

* Coordinates are indexed by `Fin n`; the coordinate spaces may differ (the book: independent
  variables `X₁, …, Xₙ`, not necessarily identically distributed).
* `T` is measurable (as in the book).
-/

namespace EmpiricalProcess.BoundedDifference

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal

universe u

/-! ### Fubini helpers -/

section Fubini

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν] [SFinite ρ]

omit [SFinite μ] in
/-- From an almost-sure statement on `(μ × ν) × ρ` to iterated almost-sure statements in the
order `α`, `γ`, `β` (no measurability needed). -/
theorem ae_ae_ae_of_ae_prod_prod {p : α → β → γ → Prop}
    (h : ∀ᵐ q ∂(μ.prod ν).prod ρ, p q.1.1 q.1.2 q.2) :
    ∀ᵐ a ∂μ, ∀ᵐ c ∂ρ, ∀ᵐ b ∂ν, p a b c := by
  have h1 : ∀ᵐ r ∂μ.prod (ν.prod ρ), p r.1 r.2.1 r.2.2 :=
    (measurePreserving_prodAssoc μ ν ρ).symm.quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with a ha
  have h2 : ∀ᵐ r ∂ρ.prod ν, p a r.2 r.1 :=
    (Measure.measurePreserving_swap (μ := ρ) (ν := ν)).quasiMeasurePreserving.ae ha
  exact Measure.ae_ae_of_ae_prod h2

omit [SFinite μ] in
/-- From an almost-sure statement on `(μ × ν) × ρ` to iterated almost-sure statements in the
order `α`, `β`, `γ`. -/
theorem ae_ae_ae_of_ae_prod_prod' {p : α → β → γ → Prop}
    (h : ∀ᵐ q ∂(μ.prod ν).prod ρ, p q.1.1 q.1.2 q.2) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂ρ, p a b c := by
  have h1 : ∀ᵐ r ∂μ.prod (ν.prod ρ), p r.1 r.2.1 r.2.2 :=
    (measurePreserving_prodAssoc μ ν ρ).symm.quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with a ha
  exact Measure.ae_ae_of_ae_prod ha

omit [SFinite μ] in
/-- From an almost-sure statement on `(μ × ν) × ρ` to: for `μ`-almost every `a`, the statement
holds `ν × ρ`-almost everywhere. -/
theorem ae_ae_prod_of_ae_prod_prod {p : α → β × γ → Prop}
    (h : ∀ᵐ q ∂(μ.prod ν).prod ρ, p q.1.1 (q.1.2, q.2)) :
    ∀ᵐ a ∂μ, ∀ᵐ r ∂ν.prod ρ, p a r := by
  have h1 : ∀ᵐ r ∂μ.prod (ν.prod ρ), p r.1 r.2 :=
    (measurePreserving_prodAssoc μ ν ρ).symm.quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h1

/-- From an almost-sure statement on `μ' × ρ` to: for `ρ`-almost every `c`, the statement holds
`μ'`-almost everywhere. -/
theorem ae_ae_of_ae_prod_swap {δ : Type*} [MeasurableSpace δ] {μ' : Measure δ} [SFinite μ']
    {p : δ → γ → Prop} (h : ∀ᵐ q ∂μ'.prod ρ, p q.1 q.2) :
    ∀ᵐ c ∂ρ, ∀ᵐ d ∂μ', p d c := by
  have h2 : ∀ᵐ r ∂ρ.prod μ', p r.2 r.1 :=
    (Measure.measurePreserving_swap (μ := ρ) (ν := μ')).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

end Fubini

/-! ### The almost-sure condition -/

section Defs

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]

/-- The almost-sure form of the bounded difference condition (2.15.2) in **Proposition 2.15.3**
(p. 365): for each coordinate `i`, `|T x − T(x with xᵢ replaced by a)| ≤ cᵢ` for almost every
`(x, a)` under `(∏ⱼ Pⱼ) × Pᵢ`, the law of `(X₁, …, Xₙ, Yᵢ)` with `Yᵢ` an independent copy of
`Xᵢ`. -/
def AEBoundedDifferences (P : ∀ i, Measure (E i)) (T : (∀ i, E i) → ℝ) (c : Fin n → ℝ) :
    Prop :=
  ∀ i, ∀ᵐ p ∂(Measure.pi P).prod (P i), |T p.1 - T (Function.update p.1 i p.2)| ≤ c i

/-- The everywhere condition (2.15.2) implies the almost-sure one. -/
theorem HasBoundedDifferences.aeBoundedDifferences (P : ∀ i, Measure (E i))
    {T : (∀ i, E i) → ℝ} {c : Fin n → ℝ} (hc : HasBoundedDifferences T c) :
    AEBoundedDifferences P T c := fun i =>
  Eventually.of_forall fun _ => hc i _ _ fun _ hj => (Function.update_of_ne hj _ _).symm

theorem AEBoundedDifferences.neg {P : ∀ i, Measure (E i)} {T : (∀ i, E i) → ℝ}
    {c : Fin n → ℝ} (hc : AEBoundedDifferences P T c) :
    AEBoundedDifferences P (fun x => -T x) c := fun i =>
  (hc i).mono fun p hp => by rwa [neg_sub_neg, abs_sub_comm]

/-- The constants of the almost-sure condition are nonnegative (the measures are
probability measures). -/
theorem AEBoundedDifferences.nonneg {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]
    {T : (∀ i, E i) → ℝ} {c : Fin n → ℝ} (hc : AEBoundedDifferences P T c) (i : Fin n) :
    0 ≤ c i := by
  obtain ⟨p, hp⟩ := (hc i).exists
  exact (abs_nonneg _).trans hp

end Defs

/-! ### The induction -/

section Laplace

private theorem integrable_of_ae_abs_le' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {T : α → ℝ} (hT : Measurable T) {C : ℝ} (hC : ∀ᵐ x ∂μ, |T x| ≤ C) :
    Integrable T μ :=
  (integrable_const C).mono' hT.aestronglyMeasurable
    (hC.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)

private theorem integrable_exp_of_ae_abs_le' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {T : α → ℝ} (hT : Measurable T) {C : ℝ} (hC : ∀ᵐ x ∂μ, |T x| ≤ C)
    (t m : ℝ) : Integrable (fun x => exp (t * (T x - m))) μ := by
  refine (integrable_const (exp (|t| * (C + |m|)))).mono'
    ((measurable_const.mul (hT.sub measurable_const)).exp.aestronglyMeasurable)
    (hC.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  gcongr
  exact (abs_sub _ _).trans (add_le_add hx le_rfl)

/-- **Proposition 2.15.3** (p. 365) under the almost-sure condition, in one statement: a
measurable `T` satisfying `AEBoundedDifferences P T c` is essentially bounded, and
`E e^{λ(T − ET)} ≤ exp(λ² ∑ᵢ cᵢ²/8)` for every real `λ`. -/
theorem aeBoundedDifferences_bound :
    ∀ {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)] (P : ∀ i, Measure (E i))
      [∀ i, IsProbabilityMeasure (P i)] {T : (∀ i, E i) → ℝ}, Measurable T →
      ∀ {c : Fin n → ℝ}, AEBoundedDifferences P T c →
      (∃ C, ∀ᵐ x ∂Measure.pi P, |T x| ≤ C) ∧
      ∀ t : ℝ, ∫ x, exp (t * (T x - ∫ y, T y ∂Measure.pi P)) ∂Measure.pi P ≤
        exp (t ^ 2 * (∑ i, c i ^ 2) / 8)
  | 0, E, _, P, _, T, _, c, _ => by
    have hsub : ∀ x y : ∀ i, E i, T x = T y := fun x y => by rw [Subsingleton.elim x y]
    refine ⟨?_, fun t => ?_⟩
    · rcases isEmpty_or_nonempty (∀ i, E i) with h | ⟨⟨x₀⟩⟩
      · exact ⟨0, Eventually.of_forall fun x => isEmptyElim x⟩
      · exact ⟨|T x₀|, Eventually.of_forall fun x => by rw [hsub x x₀]⟩
    have h : ∀ x : ∀ i, E i, T x - ∫ y, T y ∂Measure.pi P = 0 := fun x => by
      have : (fun y => T y) = fun _ => T x := funext fun y => hsub y x
      rw [this, integral_const]; simp
    simp [h]
  | n + 1, E, _, P, _, T, hT, c, hc => by
    classical
    set ν := Measure.pi fun j => P (Fin.succAbove 0 j) with hνdef
    have hν : IsProbabilityMeasure ν := by simp only [ν]; infer_instance
    have hmp := measurePreserving_piFinSuccAbove P 0
    have hmps := hmp.symm
    set e := MeasurableEquiv.piFinSuccAbove E 0
    have he : ∀ p : E 0 × ∀ j, E (Fin.succAbove 0 j), e.symm p = Fin.insertNth 0 p.1 p.2 :=
      fun p => rfl
    set S : E 0 → (∀ j, E (Fin.succAbove 0 j)) → ℝ := fun a y => T (Fin.insertNth 0 a y)
      with hSdef
    have hS : Measurable fun p : E 0 × (∀ j, E (Fin.succAbove 0 j)) => S p.1 p.2 :=
      hT.comp e.symm.measurable
    have hSa : ∀ a, Measurable (S a) := fun a => hS.comp measurable_prodMk_left
    have hTe : ∀ x, T x = S (e x).1 (e x).2 := fun x => by
      show T x = T (e.symm (e x))
      rw [e.symm_apply_apply]
    -- the condition at coordinate `0`
    have h0 : ∀ᵐ q ∂((P 0).prod ν).prod (P 0), |S q.1.1 q.1.2 - S q.2 q.1.2| ≤ c 0 := by
      have hΦ := hmps.prod (MeasurePreserving.id (P 0))
      filter_upwards [hΦ.quasiMeasurePreserving.ae (hc 0)] with q hq
      simp only [Prod.map_fst, Prod.map_snd, id, he, Fin.update_insertNth] at hq
      exact hq
    -- the conditions at the other coordinates
    have hsucc : ∀ j : Fin n, ∀ᵐ q ∂((P 0).prod ν).prod (P (Fin.succAbove 0 j)),
        |S q.1.1 q.1.2 - S q.1.1 (Function.update q.1.2 j q.2)| ≤ c (Fin.succAbove 0 j) := by
      intro j
      have hΦ := hmps.prod (MeasurePreserving.id (P (Fin.succAbove 0 j)))
      filter_upwards [hΦ.quasiMeasurePreserving.ae (hc (Fin.succAbove 0 j))] with q hq
      have : Fin.insertNth 0 q.1.1 (Function.update q.1.2 j q.2) =
          Function.update (Fin.insertNth 0 q.1.1 q.1.2) (Fin.succAbove 0 j) q.2 :=
        Fin.insertNth_update _ _ _ _ _
      simp only [S, this]
      simp only [Prod.map_fst, Prod.map_snd, id, he] at hq
      exact hq
    -- almost every section satisfies the condition for the remaining coordinates
    have hsec : ∀ᵐ a ∂(P 0), AEBoundedDifferences (fun j => P (Fin.succAbove 0 j)) (S a)
        (fun j => c (Fin.succAbove 0 j)) := by
      refine ae_all_iff.2 fun j => ?_
      exact ae_ae_prod_of_ae_prod_prod
        (p := fun a r => |S a r.1 - S a (Function.update r.1 j r.2)| ≤ c (Fin.succAbove 0 j))
        (hsucc j)
    have ih := fun a (ha : AEBoundedDifferences (fun j => P (Fin.succAbove 0 j)) (S a)
        (fun j => c (Fin.succAbove 0 j))) =>
      aeBoundedDifferences_bound (fun j => P (Fin.succAbove 0 j)) (hSa a) ha
    -- essential boundedness
    have hA : ∃ C, ∀ᵐ x ∂Measure.pi P, |T x| ≤ C := by
      have hIHA : ∀ᵐ a ∂(P 0), ∃ C, ∀ᵐ y ∂ν, |S a y| ≤ C := hsec.mono fun a ha => (ih a ha).1
      have h0' : ∀ᵐ a' ∂(P 0), ∀ᵐ p ∂(P 0).prod ν, |S p.1 p.2 - S a' p.2| ≤ c 0 :=
        ae_ae_of_ae_prod_swap (μ' := (P 0).prod ν) (ρ := P 0)
          (p := fun p a' => |S p.1 p.2 - S a' p.2| ≤ c 0) h0
      obtain ⟨a', ⟨C', hC'⟩, ha'⟩ := (hIHA.and h0').exists
      refine ⟨C' + c 0, ?_⟩
      have hprod : ∀ᵐ p ∂(P 0).prod ν, |S p.1 p.2| ≤ C' + c 0 := by
        filter_upwards [ha', Measure.quasiMeasurePreserving_snd.ae hC'] with p h1 h2
        calc |S p.1 p.2| = |(S p.1 p.2 - S a' p.2) + S a' p.2| := by ring_nf
          _ ≤ |S p.1 p.2 - S a' p.2| + |S a' p.2| := abs_add_le _ _
          _ ≤ C' + c 0 := by linarith
      filter_upwards [hmp.quasiMeasurePreserving.ae hprod] with x hx
      rw [hTe x]; exact hx
    refine ⟨hA, fun t => ?_⟩
    obtain ⟨C, hC⟩ := hA
    have hCprod : ∀ᵐ p ∂(P 0).prod ν, |S p.1 p.2| ≤ C := hmps.quasiMeasurePreserving.ae hC
    have hCsec : ∀ᵐ a ∂(P 0), ∀ᵐ y ∂ν, |S a y| ≤ C := Measure.ae_ae_of_ae_prod hCprod
    have hisec : ∀ᵐ a ∂(P 0), Integrable (S a) ν :=
      hCsec.mono fun a ha => integrable_of_ae_abs_le' (hSa a) ha
    set g : E 0 → ℝ := fun a => ∫ y, S a y ∂ν with hg
    have hgm : Measurable g := (hS.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    have hgC : ∀ᵐ a ∂(P 0), |g a| ≤ C := hCsec.mono fun a ha => by
      have := norm_integral_le_of_norm_le_const (μ := ν) (C := C) (f := S a)
        (ha.mono fun y hy => by rwa [Real.norm_eq_abs])
      rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
    -- `g(a) − g(a') ≤ c₀` almost surely
    have hpair : ∀ᵐ a ∂(P 0), ∀ᵐ a' ∂(P 0), g a - g a' ≤ c 0 := by
      have h3 := ae_ae_ae_of_ae_prod_prod (p := fun a y a' => |S a y - S a' y| ≤ c 0) h0
      filter_upwards [h3, hisec] with a ha hia
      filter_upwards [ha, hisec] with a' ha' hia'
      simp only [hg]
      rw [← integral_sub hia hia']
      calc ∫ y, (S a y - S a' y) ∂ν ≤ ∫ _y, c 0 ∂ν :=
            integral_mono_ae (hia.sub hia') (integrable_const _)
              (ha'.mono fun y hy => (le_abs_self _).trans hy)
        _ = c 0 := by rw [integral_const, probReal_univ, one_smul]
    -- the range of `g` is at most `c₀`, with the essential infimum as left end point
    have hbddb : IsBoundedUnder (· ≥ ·) (ae (P 0)) g :=
      isBoundedUnder_of_eventually_ge (a := -C) (hgC.mono fun a h => (abs_le.1 h).1)
    have hcob : IsCoboundedUnder (· ≥ ·) (ae (P 0)) g :=
      isCoboundedUnder_ge_of_eventually_le _ (x := C) (hgC.mono fun a h => (abs_le.1 h).2)
    set L := essInf g (P 0) with hL
    have hL1 : ∀ᵐ a ∂(P 0), L ≤ g a := ae_essInf_le hbddb
    have hL2 : ∀ᵐ a ∂(P 0), g a ≤ L + c 0 := hpair.mono fun a ha => by
      have := le_essInf_of_ae_le (μ := P 0) (f := g) (g a - c 0)
        (ha.mono fun a' h => by simp only; linarith) hcob
      linarith
    have hIcc : ∀ᵐ a ∂(P 0), g a ∈ Icc L (L + c 0) := (hL1.and hL2).mono fun a h => h
    have hc0 : 0 ≤ c 0 := hc.nonneg 0
    -- Hoeffding's lemma for `g`
    have hH := hasSubgaussianMGF_of_mem_Icc (μ := P 0) hgm.aemeasurable hIcc
    have hmgf := hH.mgf_le t
    simp only [mgf] at hmgf
    have hpar : (((‖L + c 0 - L‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2 = t ^ 2 * c 0 ^ 2 / 8 := by
      simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm,
        Real.norm_eq_abs, abs_of_nonneg hc0, NNReal.coe_ofNat]
      ring
    rw [hpar] at hmgf
    -- the induction hypothesis on almost every section
    have hIH : ∀ᵐ a ∂(P 0), ∫ y, exp (t * (S a y - g a)) ∂ν ≤
        exp (t ^ 2 * (∑ j, c (Fin.succAbove 0 j) ^ 2) / 8) :=
      hsec.mono fun a ha => (ih a ha).2 t
    -- the integral of `T` is the integral of `g`
    have hTint : Integrable (fun p : E 0 × (∀ j, E (Fin.succAbove 0 j)) => S p.1 p.2)
        ((P 0).prod ν) := integrable_of_ae_abs_le' hS hCprod
    have hint : ∫ y, T y ∂Measure.pi P = ∫ a, g a ∂(P 0) := by
      rw [← hmps.integral_comp' (g := T)]
      exact integral_prod (fun p => S p.1 p.2) hTint
    set m := ∫ y, T y ∂Measure.pi P with hm
    rw [← hmps.integral_comp' (g := fun x => exp (t * (T x - m)))]
    rw [show (∫ x, exp (t * (T (e.symm x) - m)) ∂((P 0).prod ν)) =
        ∫ a, ∫ y, exp (t * (T (e.symm (a, y)) - m)) ∂ν ∂(P 0) from
      integral_prod (fun p => exp (t * (S p.1 p.2 - m)))
        (integrable_exp_of_ae_abs_le' hS hCprod t m)]
    have hsplit : ∀ a, ∫ y, exp (t * (T (e.symm (a, y)) - m)) ∂ν =
        exp (t * (g a - m)) * ∫ y, exp (t * (S a y - g a)) ∂ν := fun a => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [he, S]
      rw [← exp_add]; ring_nf
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun a => hsplit a))) ?_
    have hgexp : Integrable (fun a => exp (t * (g a - m))) (P 0) :=
      integrable_exp_of_ae_abs_le' hgm hgC t m
    calc ∫ a, exp (t * (g a - m)) * ∫ y, exp (t * (S a y - g a)) ∂ν ∂(P 0)
        ≤ ∫ a, exp (t * (g a - m)) * exp (t ^ 2 * (∑ j, c (Fin.succAbove 0 j) ^ 2) / 8)
            ∂(P 0) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun a => ?_)
            (hgexp.mul_const _) (hIH.mono fun a ha => ?_)
          · exact mul_nonneg (exp_pos _).le (integral_nonneg fun y => (exp_pos _).le)
          · exact mul_le_mul_of_nonneg_left ha (exp_pos _).le
      _ = (∫ a, exp (t * (g a - m)) ∂(P 0)) *
            exp (t ^ 2 * (∑ j, c (Fin.succAbove 0 j) ^ 2) / 8) := integral_mul_const _ _
      _ ≤ exp (t ^ 2 * c 0 ^ 2 / 8) * exp (t ^ 2 * (∑ j, c (Fin.succAbove 0 j) ^ 2) / 8) := by
          gcongr
          rw [hint]; exact hmgf
      _ = exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
          rw [← exp_add, Fin.sum_univ_succAbove _ 0]; ring_nf

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]
  (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]

/-- A measurable `T` satisfying the almost-sure bounded difference condition is essentially
bounded; in particular `ET` exists. -/
theorem AEBoundedDifferences.exists_ae_abs_le {T : (∀ i, E i) → ℝ} (hT : Measurable T)
    {c : Fin n → ℝ} (hc : AEBoundedDifferences P T c) : ∃ C, ∀ᵐ x ∂Measure.pi P, |T x| ≤ C :=
  (aeBoundedDifferences_bound P hT hc).1

/-- **Proposition 2.15.3** (p. 365), the Laplace transform bound of its proof, under the
almost-sure condition: `E e^{λ(T − ET)} ≤ exp(λ² ∑ᵢ cᵢ²/8)` for every real `λ`. -/
theorem integral_exp_mul_sub_le_of_ae {T : (∀ i, E i) → ℝ} (hT : Measurable T)
    {c : Fin n → ℝ} (hc : AEBoundedDifferences P T c) (t : ℝ) :
    ∫ x, exp (t * (T x - ∫ y, T y ∂Measure.pi P)) ∂Measure.pi P ≤
      exp (t ^ 2 * (∑ i, c i ^ 2) / 8) :=
  (aeBoundedDifferences_bound P hT hc).2 t

/-- **Proposition 2.15.3** (p. 365) under the almost-sure condition, sub-Gaussian form: `T − ET`
has a sub-Gaussian moment generating function with variance proxy `∑ᵢ cᵢ²/4`. -/
theorem hasSubgaussianMGF_of_ae {T : (∀ i, E i) → ℝ} (hT : Measurable T) {c : Fin n → ℝ}
    (hc : AEBoundedDifferences P T c) :
    HasSubgaussianMGF (fun x => T x - ∫ y, T y ∂Measure.pi P)
      (∑ i, c i ^ 2 / 4).toNNReal (Measure.pi P) where
  integrable_exp_mul t := by
    obtain ⟨C, hC⟩ := hc.exists_ae_abs_le P hT
    exact integrable_exp_of_ae_abs_le' hT hC t _
  mgf_le t := by
    have hS : 0 ≤ ∑ i, c i ^ 2 / 4 := Finset.sum_nonneg fun i _ => by positivity
    simp only [mgf, Real.coe_toNNReal _ hS]
    refine (integral_exp_mul_sub_le_of_ae P hT hc t).trans (le_of_eq ?_)
    congr 1
    rw [← Finset.sum_div]; ring

/-- **Proposition 2.15.3** (p. 365, McDiarmid's inequality) under the almost-sure condition of
the book, upper tail: `P(T − ET ≥ t) ≤ exp(−2t²/∑ᵢ cᵢ²)` for `t ≥ 0` (the book: `t > 0`; when
`∑ cᵢ² = 0` the right side is `1`). -/
theorem measureReal_sub_integral_ge_le_of_ae {T : (∀ i, E i) → ℝ} (hT : Measurable T)
    {c : Fin n → ℝ} (hc : AEBoundedDifferences P T c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | t ≤ T x - ∫ y, T y ∂Measure.pi P} ≤
      exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  refine ((hasSubgaussianMGF_of_ae P hT hc).measure_ge_le ht).trans (le_of_eq ?_)
  have hS : 0 ≤ ∑ i, c i ^ 2 / 4 := Finset.sum_nonneg fun i _ => by positivity
  rw [Real.coe_toNNReal _ hS, ← Finset.sum_div]
  congr 1
  rcases eq_or_ne (∑ i, c i ^ 2) 0 with h | h
  · simp [h]
  · field_simp; ring

/-- **Proposition 2.15.3** (p. 365) under the almost-sure condition, lower tail:
`P(T − ET ≤ −t) ≤ exp(−2t²/∑ᵢ cᵢ²)`. -/
theorem measureReal_sub_integral_le_neg_le_of_ae {T : (∀ i, E i) → ℝ} (hT : Measurable T)
    {c : Fin n → ℝ} (hc : AEBoundedDifferences P T c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | T x - ∫ y, T y ∂Measure.pi P ≤ -t} ≤
      exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  refine le_trans (le_of_eq ?_) (measureReal_sub_integral_ge_le_of_ae P hT.neg hc.neg ht)
  congr 1
  ext x
  simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg]
  constructor <;> intro h <;> linarith

/-- **Proposition 2.15.3** (p. 365) under the almost-sure condition, two-sided:
`P(|T − ET| ≥ t) ≤ 2 exp(−2t²/∑ᵢ cᵢ²)`. -/
theorem measureReal_abs_sub_integral_ge_le_of_ae {T : (∀ i, E i) → ℝ} (hT : Measurable T)
    {c : Fin n → ℝ} (hc : AEBoundedDifferences P T c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | t ≤ |T x - ∫ y, T y ∂Measure.pi P|} ≤
      2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hsub : {x | t ≤ |T x - ∫ y, T y ∂Measure.pi P|} ⊆
      {x | t ≤ T x - ∫ y, T y ∂Measure.pi P} ∪ {x | T x - ∫ y, T y ∂Measure.pi P ≤ -t} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  calc _ ≤ (Measure.pi P).real ({x | t ≤ T x - ∫ y, T y ∂Measure.pi P} ∪
        {x | T x - ∫ y, T y ∂Measure.pi P ≤ -t}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (measureReal_sub_integral_ge_le_of_ae P hT hc ht)
          (measureReal_sub_integral_le_neg_le_of_ae P hT hc ht)

end Laplace

/-! ### The almost-sure condition is strictly weaker -/

/-- The almost-sure condition is strictly weaker than (2.15.2): for one coordinate with law
`δ_true` on `Bool`, the measurable map `T x = 0` if `x₀ = true` and `5` otherwise satisfies the
almost-sure condition with `c = 1` but not the everywhere condition with `c = 1`, and
Proposition 2.15.3 gives the nontrivial bound `P(T − ET ≥ t) ≤ exp(−2t²)` for every `t ≥ 0`. -/
theorem aeBoundedDifferences_indicator_example :
    AEBoundedDifferences (fun _ : Fin 1 => Measure.dirac true)
        (fun x : Fin 1 → Bool => if x 0 = true then (0 : ℝ) else 5) (fun _ => 1) ∧
      ¬ HasBoundedDifferences (fun x : Fin 1 → Bool => if x 0 = true then (0 : ℝ) else 5)
        (fun _ => 1) ∧
      ∀ t : ℝ, 0 ≤ t →
        (Measure.pi fun _ : Fin 1 => Measure.dirac true).real
          {x | t ≤ (if x 0 = true then (0 : ℝ) else 5) -
            ∫ y, (if y 0 = true then (0 : ℝ) else 5)
              ∂Measure.pi fun _ : Fin 1 => Measure.dirac true} ≤ exp (-2 * t ^ 2) := by
  have hae : AEBoundedDifferences (fun _ : Fin 1 => Measure.dirac true)
      (fun x : Fin 1 → Bool => if x 0 = true then (0 : ℝ) else 5) (fun _ => 1) := by
    intro i
    have hb : ∀ᵐ b ∂(Measure.dirac true : Measure Bool), b = true :=
      (ae_dirac_iff (MeasurableSet.of_discrete)).2 rfl
    have h1 : ∀ᵐ x ∂Measure.pi (fun _ : Fin 1 => Measure.dirac true), x 0 = true :=
      (measurePreserving_eval (μ := fun _ : Fin 1 => Measure.dirac true)
        0).quasiMeasurePreserving.ae hb
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae hb] with p hp1 hp2
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [hp1, hp2]
  have hT : Measurable fun x : Fin 1 → Bool => if x 0 = true then (0 : ℝ) else 5 :=
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
      measurable_const measurable_const
  refine ⟨hae, fun h => ?_, fun t ht => ?_⟩
  · have := h 0 (fun _ => true) (fun _ => false) fun j hj => absurd (Subsingleton.elim j 0) hj
    norm_num at this
  · have := measureReal_sub_integral_ge_le_of_ae (fun _ : Fin 1 => Measure.dirac true) hT hae ht
    simpa using this

end EmpiricalProcess.BoundedDifference
