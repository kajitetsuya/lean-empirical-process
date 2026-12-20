/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.WeakConvCovers
import EmpiricalProcess.Weak.ConvergenceModesNets
import EmpiricalProcess.Maximal.BoundedDifferenceOuter
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Data.EReal.BigOperators

/-!
# Limit theorems for sample sums force measurability (Problem 1.10.2)

van der Vaart and Wellner (2023), Problem 1.10.2 (p. 63). Let `(Ωₙ, 𝒜ₙ, Pₙ)` be the product of
`n` copies of a probability space `(Ω, 𝒜, P)`, let `X : Ω → ℝ` be an arbitrary map, `Xᵢ = X` for
every coordinate, and `Sₙ(ω₁, …, ωₙ) = ∑ᵢ X(ωᵢ)`. Then the central limit theorem
`Sₙ/√n ⇝ N(0, 1)` can hold only if `X` is measurable for the `P`-completion of `𝒜`; similarly
for the law of large numbers `Sₙ/n ⇝ 0`.

The `n`-fold product is `Fin n → Ω` with `Measure.pi`. Measurability for the completion is
`AEMeasurable X P` (equivalently `NullMeasurable X P` for real-valued `X`).

## Main declarations

* `erealCover_add_le_erealCover_prod`: on a product of probability spaces,
  `F*(x) + G*(y) ≤ (F(x) + G(y))*` almost surely, for arbitrary real `F`, `G`.
* `sum_erealCover_le_erealCover_sum`: `∑ᵢ X*(ωᵢ) ≤ Sₙ*` almost surely under `Pⁿ` (the hint's
  `Sₙ* = ∑ᵢ Xᵢ*`, in the direction used).
* `aemeasurable_of_weakConv_sum_sub_div`: **Problem 1.10.2**, general form: if
  `(Sₙ − aₙ)/rₙ ⇝ L` for some Borel probability law `L`, constants `aₙ` and `0 < rₙ ≤ C n`,
  then `X` is `P`-almost everywhere measurable.
* `aemeasurable_of_weakConv_sum_div_sqrt`, `aemeasurable_of_weakConv_sum_div`: the central limit
  theorem and the law of large numbers forms in the book, for an arbitrary limit law;
  `aemeasurable_of_weakConv_sum_div_sqrt_gaussian`: the book's form with `N(0, 1)`.
* `weakConv_sum_div_sqrt_pi_gaussian`: the central limit theorem on the product spaces `Pⁿ`
  (from Mathlib's), used for non-vacuity of the `N(0, 1)` form.
* `not_weakConv_sum_div_sqrt_indicator`: non-vacuity, a map for which `Sₙ/√n` has no weak limit.

## Deviations from the book

The book's hint goes through Problem 1.10.1 (ii) and the necessity of `E X* = 0` in the central
limit theorem for the measurable `X*` (and `E X_* = 0` "by an analogous argument"). The proof here
does not use the converse of the central limit theorem: weak convergence of `Zₙ = (Sₙ − aₙ)/rₙ`
gives `P(Zₙ_* + ε < Zₙ*) → 0` (`WeakConv.tendsto_measure_erealMinorant_add_lt_erealCover`), while
`Zₙ* − Zₙ_* ≥ rₙ⁻¹ ∑ᵢ (X* − X_*)(ωᵢ)`; if `X* − X_*` were not almost surely zero, a reverse Markov
inequality for the bounded variable `(X* − X_*) ∧ 1` would keep this gap away from zero with
probability at least `E[(X* − X_*) ∧ 1]/2`. This covers every limit law, centring and scaling
`rₙ = O(n)`, so the central limit theorem and the law of large numbers are special cases.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

/-! ### Covers of sums of functions of independent coordinates -/

section TwoFactor

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
  {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- On a product of probability spaces, `F*(x) + G*(y) ≤ (F(x) + G(y))*` almost surely, for
arbitrary real-valued `F` and `G` (`*` the minimal measurable majorant). Only this inequality
is proved; the reverse inequality is not used. -/
theorem erealCover_add_le_erealCover_prod (F : Ω₁ → ℝ) (G : Ω₂ → ℝ) :
    ∀ᵐ p ∂(μ₁.prod μ₂), erealCover μ₁ (fun x => (F x : EReal)) p.1 +
        erealCover μ₂ (fun y => (G y : EReal)) p.2 ≤
      erealCover (μ₁.prod μ₂) (fun p => ((F p.1 + G p.2 : ℝ) : EReal)) p := by
  classical
  set h := erealCover (μ₁.prod μ₂) (fun p => ((F p.1 + G p.2 : ℝ) : EReal)) with hh
  set Fs := erealCover μ₁ (fun x => (F x : EReal)) with hFs
  set Gs := erealCover μ₂ (fun y => (G y : EReal)) with hGs
  have hm : Measurable h := measurable_erealCover _ _
  have hFm : Measurable Fs := measurable_erealCover _ _
  have hGm : Measurable Gs := measurable_erealCover _ _
  -- step 1: for each `y`, `F* + G(y) ≤ h(·, y)` almost everywhere
  have step1 : ∀ y, ∀ᵐ x ∂μ₁, Fs x + G y ≤ h (x, y) := by
    intro y
    have hle : ∀ x, (F x : EReal) ≤ h (x, y) - G y := by
      intro x
      have h0 : ((G y : ℝ) : EReal) + F x ≤ h (x, y) := by
        rw [← EReal.coe_add, add_comm]
        exact le_erealCover (μ₁.prod μ₂) (fun p => ((F p.1 + G p.2 : ℝ) : EReal)) (x, y)
      calc (F x : EReal) = (G y : EReal) + F x - G y := EReal.add_sub_cancel_left.symm
        _ ≤ h (x, y) - G y := EReal.sub_le_sub h0 le_rfl
    have hmeas : Measurable fun x => h (x, y) - (G y : EReal) :=
      (hm.comp measurable_prodMk_right).sub measurable_const
    filter_upwards [erealCover_ae_le hmeas (Eventually.of_forall hle)] with x hx
    calc Fs x + G y ≤ (h (x, y) - G y) + G y := add_le_add hx le_rfl
      _ = h (x, y) := EReal.sub_add_cancel
  -- step 2: an essential lower bound `m(y)` of `h(·, y) − F*`, measurable in `y`, with `G ≤ m`
  set E : ℚ → Set (Ω₁ × Ω₂) := fun q => {p | h p < Fs p.1 + ((q : ℝ) : EReal)} with hE
  have hEm : ∀ q, MeasurableSet (E q) := fun q =>
    measurableSet_lt hm ((hFm.comp measurable_fst).add measurable_const)
  have hEmono : ∀ {q q' : ℚ}, q ≤ q' → E q ⊆ E q' := fun hqq' p hp =>
    lt_of_lt_of_le hp (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (Rat.cast_le.2 hqq')))
  set φ : ℚ → Ω₂ → ℝ≥0∞ := fun q y => μ₁ ((fun x => (x, y)) ⁻¹' E q) with hφ
  have hφm : ∀ q, Measurable (φ q) := fun q => measurable_measure_prodMk_right (hEm q)
  have hφ0 : ∀ (q : ℚ) y, ((q : ℝ) : EReal) ≤ G y → φ q y = 0 := by
    intro q y hq
    refine measure_mono_null (fun x (hx : h (x, y) < Fs x + ((q : ℝ) : EReal)) => ?_)
      (ae_iff.1 (step1 y))
    show ¬(Fs x + G y ≤ h (x, y))
    exact not_le.2 (lt_of_lt_of_le hx (add_le_add le_rfl hq))
  set m : Ω₂ → EReal := fun y => ⨆ q : ℚ, if φ q y = 0 then ((q : ℝ) : EReal) else ⊥ with hmdef
  have hmm : Measurable m := Measurable.iSup fun q =>
    Measurable.ite ((hφm q) (measurableSet_singleton 0)) measurable_const measurable_const
  have hGm' : ∀ y, (G y : EReal) ≤ m y := by
    intro y
    by_contra hlt
    obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
    have h0 := hφ0 q y hq2.le
    have : ((q : ℝ) : EReal) ≤ m y := le_iSup_of_le q (by simp [h0])
    exact absurd this (not_le.2 hq1)
  have hGsm : Gs ≤ᵐ[μ₂] m := erealCover_ae_le hmm (Eventually.of_forall hGm')
  -- step 3: the exceptional set is null
  set B : Set (Ω₁ × Ω₂) := ⋃ q : ℚ, E q ∩ {p | ((q : ℝ) : EReal) < Gs p.2} with hB
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun q =>
    (hEm q).inter (measurableSet_lt measurable_const (hGm.comp measurable_snd))
  have hB0 : (μ₁.prod μ₂) B = 0 := by
    rw [Measure.prod_apply_symm hBm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hGsm] with y hy
    rw [hB, preimage_iUnion]
    refine measure_iUnion_null fun q => ?_
    by_cases hq : ((q : ℝ) : EReal) < Gs y
    · obtain ⟨q', hq'⟩ := lt_iSup_iff.1 (hq.trans_le hy)
      by_cases h0 : φ q' y = 0
      · simp only [h0, ↓reduceIte] at hq'
        refine measure_mono_null (fun x hx => ?_) h0
        exact hEmono (Rat.cast_le.1 (EReal.coe_le_coe_iff.1 hq'.le)) hx.1
      · simp [h0] at hq'
    · exact measure_mono_null (fun x hx => absurd hx.2 hq) measure_empty
  -- step 4: off the exceptional set, `F* + G* ≤ h`
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with p hp
  refine EReal.add_le_of_forall_lt fun a ha b hb => ?_
  obtain ⟨q, hbq, hqG⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
  have hle : Fs p.1 + ((q : ℝ) : EReal) ≤ h p := by
    by_contra hlt
    exact hp (mem_iUnion.2 ⟨q, not_le.1 hlt, hqG⟩)
  exact (add_le_add ha.le hbq.le).trans hle

end TwoFactor

section Sums

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The cover of a sample sum** (the hint to Problem 1.10.2, p. 63): under the product measure
`Pⁿ`, `∑ᵢ X*(ωᵢ) ≤ (∑ᵢ X(ωᵢ))*` almost surely, for an arbitrary `X : Ω → ℝ`. -/
theorem sum_erealCover_le_erealCover_sum (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    ∀ n : ℕ, ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => P),
      ∑ i, erealCover P (fun x => (X x : EReal)) (ω i) ≤
        erealCover (Measure.pi fun _ : Fin n => P) (fun ω => ((∑ i, X (ω i) : ℝ) : EReal)) ω
  | 0 => Eventually.of_forall fun ω => by
      simpa using le_erealCover (Measure.pi fun _ : Fin 0 => P)
        (fun ω => ((∑ i, X (ω i) : ℝ) : EReal)) ω
  | n + 1 => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0 with he
    have hep : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => P)
        (P.prod (Measure.pi fun _ : Fin n => P)) :=
      measurePreserving_piFinSuccAbove (fun _ => P) 0
    set U : Ω × (Fin n → Ω) → EReal := fun p => ((X p.1 + ∑ j, X (p.2 j) : ℝ) : EReal) with hU
    have hUe : U ∘ e = fun ω => ((∑ i, X (ω i) : ℝ) : EReal) := by
      funext ω
      simp [hU, he, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
    have h2 := erealCover_add_le_erealCover_prod (μ₁ := P)
      (μ₂ := Measure.pi fun _ : Fin n => P) X (fun y => ∑ j, X (y j))
    have hIH := (measurePreserving_snd (μ := P)
      (ν := Measure.pi fun _ : Fin n => P)).quasiMeasurePreserving.ae
        (sum_erealCover_le_erealCover_sum P X n)
    have hcomb : ∀ᵐ p ∂(P.prod (Measure.pi fun _ : Fin n => P)),
        erealCover P (fun x => (X x : EReal)) p.1 +
          ∑ j, erealCover P (fun x => (X x : EReal)) (p.2 j) ≤
          erealCover (P.prod (Measure.pi fun _ : Fin n => P)) U p := by
      filter_upwards [h2, hIH] with p h2p hIp
      exact (add_le_add le_rfl hIp).trans h2p
    have hpull := hep.quasiMeasurePreserving.ae hcomb
    have hcov := BoundedDifferenceOuter.erealCover_comp_measurableEquiv_ae_eq e hep U
    filter_upwards [hpull, hcov] with ω h1 h3
    rw [hUe] at h3
    rw [h3, Function.comp_apply]
    convert h1 using 1
    simp [he, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- `∑ᵢ X*(ωᵢ) ≤ r Zₙ* + b` almost surely, for `Zₙ = (Sₙ − b)/r` with `r > 0`. -/
theorem sum_erealCover_le_mul_erealCover_add (X : Ω → ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => P),
      ∑ i, erealCover P (fun x => (X x : EReal)) (ω i) ≤
        (r : EReal) * erealCover (Measure.pi fun _ : Fin n => P)
          (fun ω => (((∑ i, X (ω i) - b) / r : ℝ) : EReal)) ω + b := by
  set Zc := erealCover (Measure.pi fun _ : Fin n => P)
    (fun ω => (((∑ i, X (ω i) - b) / r : ℝ) : EReal)) with hZc
  have hZm : Measurable Zc := measurable_erealCover _ _
  have hle : ∀ ω : Fin n → Ω, ((∑ i, X (ω i) : ℝ) : EReal) ≤ (r : EReal) * Zc ω + b := by
    intro ω
    calc ((∑ i, X (ω i) : ℝ) : EReal)
        = (r : EReal) * (((∑ i, X (ω i) - b) / r : ℝ) : EReal) + b := by
          rw [← EReal.coe_mul, ← EReal.coe_add]
          congr 1
          field_simp
          ring
      _ ≤ (r : EReal) * Zc ω + b :=
          add_le_add (mul_le_mul_of_nonneg_left (le_erealCover (Measure.pi fun _ : Fin n => P)
            (fun ω => (((∑ i, X (ω i) - b) / r : ℝ) : EReal)) ω)
            (EReal.coe_nonneg.2 hr.le)) le_rfl
  have hcov := erealCover_ae_le (μ := Measure.pi fun _ : Fin n => P)
    ((measurable_const.mul hZm).add measurable_const) (Eventually.of_forall hle)
  filter_upwards [sum_erealCover_le_erealCover_sum P X n, hcov] with ω h1 h2
  exact h1.trans h2

omit [MeasurableSpace Ω] in
/-- A finite sum of extended reals, none `−∞`, one of which is `+∞`, is `+∞`. -/
private theorem ereal_sum_eq_top_of_mem {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) : ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hi₀, htop]
  refine EReal.top_add_of_ne_bot ?_
  exact Finset.sum_induction _ (· ≠ ⊥) (fun a b ha hb => EReal.add_ne_bot_iff.2 ⟨ha, hb⟩)
    (by simp) fun i hi => hbot i (Finset.mem_of_mem_erase hi)

/-- If `⊤ ≤ r c + b` with `r > 0` and `b` real, then `c = ⊤`. -/
private theorem ereal_eq_top_of_top_le_coe_mul_add {r b : ℝ} (hr : 0 < r) {c : EReal}
    (h : ⊤ ≤ (r : EReal) * c + b) : c = ⊤ := by
  induction c using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hr, EReal.bot_add] at h
    exact absurd h (by simp)
  | coe c =>
    rw [← EReal.coe_mul, ← EReal.coe_add] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))
  | top => rfl

/-- If `(Sₙ − aₙ)/rₙ ⇝ L` with `rₙ > 0` eventually, then `X* < ∞` almost surely. -/
theorem measure_erealCover_eq_top_eq_zero_of_weakConv {X : Ω → ℝ} {a r : ℕ → ℝ}
    {L : Measure ℝ} [IsProbabilityMeasure L] (hr : ∀ᶠ n in atTop, 0 < r n)
    (h : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n ω => (∑ i, X (ω i) - a n) / r n) atTop L) :
    P {x | erealCover P (fun x => (X x : EReal)) x = ⊤} = 0 := by
  set Xs := erealCover P (fun x => (X x : EReal)) with hXs
  have hlim := h.tendsto_measure_erealCover_eq_top
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [hr, eventually_ge_atTop 1] with n hrn hn
  have hmp := measurePreserving_eval (fun _ : Fin n => P) ⟨0, hn⟩
  have hTm : MeasurableSet {x | Xs x = ⊤} := measurable_erealCover _ _ (measurableSet_singleton ⊤)
  calc P {x | Xs x = ⊤}
      = (Measure.pi fun _ : Fin n => P) ((fun ω => ω ⟨0, hn⟩) ⁻¹' {x | Xs x = ⊤}) :=
        (hmp.measure_preimage hTm.nullMeasurableSet).symm
    _ ≤ _ := by
      refine measure_mono_ae ?_
      filter_upwards [sum_erealCover_le_mul_erealCover_add X n hrn (a n)] with ω hω hω0
      have hsum : ∑ i, Xs (ω i) = ⊤ := ereal_sum_eq_top_of_mem
        (fun i _ => ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
          (le_erealCover P (fun x => (X x : EReal)) (ω i)))
        (Finset.mem_univ _) hω0
      rw [hsum] at hω
      exact ereal_eq_top_of_top_le_coe_mul_add hrn hω

/-- The extended-real step of the proof of Problem 1.10.2: from `s ≤ r u + b`, `s' ≤ r v − b`,
`u, v > −∞` and `ε r < s + s'` (`r > 0`), it follows that `−v + ε < u`. -/
private theorem ereal_neg_add_lt_of_le_mul_add {r b s s' ε : ℝ} (hr : 0 < r) {u v : EReal}
    (hu : (s : EReal) ≤ (r : EReal) * u + b) (hv : (s' : EReal) ≤ (r : EReal) * v + (-b : ℝ))
    (hubot : u ≠ ⊥) (hvbot : v ≠ ⊥) (hε : ε * r < s + s') : -v + ε < u := by
  induction u using EReal.rec with
  | bot => exact absurd rfl hubot
  | top =>
    have hv' : -v ≠ ⊤ := fun h => hvbot (EReal.neg_eq_top_iff.1 h)
    exact EReal.add_lt_top hv' (EReal.coe_ne_top _)
  | coe u =>
    induction v using EReal.rec with
    | bot => exact absurd rfl hvbot
    | top => simp
    | coe v =>
      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu hv
      rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      by_contra hc
      have : r * (u + v) ≤ r * ε := mul_le_mul_of_nonneg_left (by linarith) hr.le
      nlinarith

/-- A reverse Markov inequality on the product space: for measurable `0 ≤ V ≤ 1` with mean `m`,
`Pⁿ(∑ᵢ V(ωᵢ) > n m / 2) ≥ m / 2`. -/
theorem ofReal_half_integral_le_measure_lt_sum {V : Ω → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) (hV1 : ∀ x, V x ≤ 1) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal ((∫ x, V x ∂P) / 2) ≤ (Measure.pi fun _ : Fin n => P)
      {ω | (n : ℝ) * (∫ x, V x ∂P) / 2 < ∑ i, V (ω i)} := by
  set μn := Measure.pi fun _ : Fin n => P with hμn
  set m := ∫ x, V x ∂P with hm
  set E := {ω : Fin n → Ω | (n : ℝ) * m / 2 < ∑ i, V (ω i)} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ =>
      hV.comp (measurable_pi_apply i))
  have hint_i : ∀ i : Fin n, Integrable (fun ω : Fin n → Ω => V (ω i)) μn := fun i =>
    (integrable_const (1 : ℝ)).mono' (hV.comp (measurable_pi_apply i)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hV0 _)]
        exact hV1 _)
  have hmean : ∫ ω, ∑ i, V (ω i) ∂μn = n * m := by
    rw [integral_finsetSum _ fun i _ => hint_i i]
    have : ∀ i : Fin n, ∫ ω, V (ω i) ∂μn = m := fun i => by
      have h := integral_map (μ := μn) (measurable_pi_apply i).aemeasurable
        hV.aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : Fin n => P) i).map_eq] at h
      exact h.symm
    simp [this]
  have hle : ∀ ω, ∑ i, V (ω i) ≤ (n : ℝ) * m / 2 + E.indicator (fun _ => (n : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      have h1 : ∑ i, V (ω i) ≤ n := by
        calc ∑ i, V (ω i) ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hV1 _
          _ = n := by simp
      have h2 : 0 ≤ (n : ℝ) * m / 2 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg hV0)) zero_le_two
      linarith
    · rw [indicator_of_notMem hω, add_zero]
      exact not_lt.1 hω
  have hint : ∫ ω, ∑ i, V (ω i) ∂μn ≤ (n : ℝ) * m / 2 + μn.real E * n := by
    calc ∫ ω, ∑ i, V (ω i) ∂μn
        ≤ ∫ ω, ((n : ℝ) * m / 2 + E.indicator (fun _ => (n : ℝ)) ω) ∂μn :=
          integral_mono (integrable_finsetSum _ fun i _ => hint_i i)
            ((integrable_const _).add ((integrable_const _).indicator hEm)) hle
      _ = (n : ℝ) * m / 2 + μn.real E * n := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hEm),
            integral_const, integral_indicator_const _ hEm]
          simp
  rw [hmean] at hint
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp : m / 2 ≤ μn.real E := by nlinarith
  calc ENNReal.ofReal (m / 2) ≤ ENNReal.ofReal (μn.real E) := ENNReal.ofReal_le_ofReal hp
    _ = μn E := ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **Problem 1.10.2** (p. 63), general form: let `Pⁿ` be the product of `n` copies of `P` and
`Sₙ(ω) = ∑ᵢ X(ωᵢ)` for an arbitrary `X : Ω → ℝ`. If `(Sₙ − aₙ)/rₙ ⇝ L` for a Borel probability
law `L` on `ℝ`, constants `aₙ` and `0 < rₙ ≤ C n` eventually, then `X` is measurable for the
`P`-completion (`AEMeasurable X P`). The book's statements are `aₙ = 0` with `rₙ = √n`,
`L = N(0, 1)` and `rₙ = n`, `L = δ₀` (`aemeasurable_of_weakConv_sum_div_sqrt`,
`aemeasurable_of_weakConv_sum_div`). The proof is described in the module docstring. -/
theorem aemeasurable_of_weakConv_sum_sub_div {X : Ω → ℝ} {a r : ℕ → ℝ} {L : Measure ℝ}
    [IsProbabilityMeasure L] (hr : ∃ C : ℝ, ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ C * n)
    (h : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n ω => (∑ i, X (ω i) - a n) / r n) atTop L) :
    AEMeasurable X P := by
  obtain ⟨C₀, hC₀⟩ := hr
  set C := max C₀ 1 with hCdef
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hr' : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ C * n := hC₀.mono fun n hn =>
    ⟨hn.1, hn.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))⟩
  -- the negated sums
  have : IsProbabilityMeasure (L.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  have hfneg : (fun n (ω : Fin n → Ω) => (∑ i, -X (ω i) - -a n) / r n) =
      fun n ω => -((∑ i, X (ω i) - a n) / r n) := by
    funext n ω
    rw [Finset.sum_neg_distrib]
    ring
  have hneg : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n ω => (∑ i, -X (ω i) - -a n) / r n) atTop (L.map Neg.neg) := by
    rw [hfneg]
    exact h.map continuous_neg
  have htop1 := measure_erealCover_eq_top_eq_zero_of_weakConv (hr'.mono fun n hn => hn.1) h
  have htop2 := measure_erealCover_eq_top_eq_zero_of_weakConv (X := fun x => -X x)
    (a := fun n => -a n) (hr'.mono fun n hn => hn.1) hneg
  set Xs := erealCover P (fun x => (X x : EReal)) with hXs
  set Ys := erealCover P (fun x => ((-X x : ℝ) : EReal)) with hYs
  set A : Ω → ℝ := fun x => (Xs x).toReal with hA
  set A' : Ω → ℝ := fun x => (Ys x).toReal with hA'
  have hAm : Measurable A := (measurable_erealCover _ _).ereal_toReal
  have hA'm : Measurable A' := (measurable_erealCover _ _).ereal_toReal
  -- the good set: both covers finite
  have good : ∀ᵐ x ∂P, Xs x = (A x : EReal) ∧ Ys x = (A' x : EReal) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 htop1,
      measure_eq_zero_iff_ae_notMem.1 htop2] with x h1 h2
    exact ⟨(EReal.coe_toReal h1 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
        (le_erealCover P (fun x => (X x : EReal)) x))).symm,
      (EReal.coe_toReal h2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
        (le_erealCover P (fun x => ((-X x : ℝ) : EReal)) x))).symm⟩
  have hXA : ∀ x, Xs x = (A x : EReal) → X x ≤ A x := fun x hx =>
    EReal.coe_le_coe_iff.1 (hx ▸ le_erealCover P (fun x => (X x : EReal)) x)
  have hXA' : ∀ x, Ys x = (A' x : EReal) → -X x ≤ A' x := fun x hx =>
    EReal.coe_le_coe_iff.1 (hx ▸ le_erealCover P (fun x => ((-X x : ℝ) : EReal)) x)
  set V : Ω → ℝ := fun x => max 0 (min (A x + A' x) 1) with hV
  have hVm : Measurable V := measurable_const.max ((hAm.add hA'm).min measurable_const)
  have hV0 : ∀ x, 0 ≤ V x := fun x => le_max_left _ _
  have hV1 : ∀ x, V x ≤ 1 := fun x => max_le zero_le_one (min_le_right _ _)
  have hVint : Integrable V P := (integrable_const (1 : ℝ)).mono' hVm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hV0 x)]; exact hV1 x)
  -- the mean of `V` vanishes
  have hm0 : ∫ x, V x ∂P = 0 := by
    set m := ∫ x, V x ∂P with hm
    by_contra hmne
    have hmpos : 0 < m := lt_of_le_of_ne (integral_nonneg hV0) (Ne.symm hmne)
    set ε := m / (2 * C) with hε
    have hεpos : 0 < ε := div_pos hmpos (mul_pos two_pos hC)
    have hgap := h.tendsto_measure_erealMinorant_add_lt_erealCover hεpos
    have hsmall := (tendsto_order.1 hgap).2 _ (ENNReal.ofReal_pos.2 (half_pos hmpos))
    obtain ⟨n, hn1, hn2, hn3⟩ := (hsmall.and (hr'.and (eventually_ge_atTop 1))).exists
    have hnpos : 0 < n := hn3
    set μn := Measure.pi fun _ : Fin n => P with hμn
    have hallgood : ∀ᵐ ω ∂μn, ∀ i, Xs (ω i) = (A (ω i) : EReal) ∧
        Ys (ω i) = (A' (ω i) : EReal) :=
      ae_all_iff.2 fun i =>
        (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae
        good
    have hfm : (fun ω : Fin n → Ω => -(((∑ i, X (ω i) - a n) / r n : ℝ) : EReal)) =
        fun ω => (((∑ i, -X (ω i) - -a n) / r n : ℝ) : EReal) := by
      funext ω
      rw [← EReal.coe_neg]
      congr 1
      rw [Finset.sum_neg_distrib]
      ring
    have hlow : ENNReal.ofReal (m / 2) ≤ μn {ω | erealMinorant μn
        (fun ω => (((∑ i, X (ω i) - a n) / r n : ℝ) : EReal)) ω + ε <
        erealCover μn (fun ω => (((∑ i, X (ω i) - a n) / r n : ℝ) : EReal)) ω} := by
      refine (ofReal_half_integral_le_measure_lt_sum hVm hV0 hV1 hnpos).trans
        (measure_mono_ae ?_)
      filter_upwards [sum_erealCover_le_mul_erealCover_add X n hn2.1 (a n),
        sum_erealCover_le_mul_erealCover_add (fun x => -X x) n hn2.1 (-a n), hallgood]
        with ω hX hY hg hω
      simp only [erealMinorant, hfm]
      have hsX : ∑ i, Xs (ω i) = ((∑ i, A (ω i) : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        exact Finset.sum_congr rfl fun i _ => (hg i).1
      have hsY : ∑ i, Ys (ω i) = ((∑ i, A' (ω i) : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        exact Finset.sum_congr rfl fun i _ => (hg i).2
      rw [hsX] at hX
      rw [hsY] at hY
      refine ereal_neg_add_lt_of_le_mul_add hn2.1 hX hY ?_ ?_ ?_
      · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
          (le_erealCover μn (fun ω => (((∑ i, X (ω i) - a n) / r n : ℝ) : EReal)) ω)
      · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
          (le_erealCover μn (fun ω => (((∑ i, -X (ω i) - -a n) / r n : ℝ) : EReal)) ω)
      · have hVA : ∀ i, V (ω i) ≤ A (ω i) + A' (ω i) := fun i => by
          have h1 := hXA _ (hg i).1
          have h2 := hXA' _ (hg i).2
          exact max_le (by linarith) (min_le_left _ _)
        have hsum : ∑ i, V (ω i) ≤ ∑ i, A (ω i) + ∑ i, A' (ω i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => hVA i
        have hεr : ε * r n ≤ (n : ℝ) * m / 2 := by
          rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos two_pos hC) two_pos]
          nlinarith [hn2.2, hmpos.le]
        linarith
    exact absurd (hlow.trans_lt hn1) (lt_irrefl _)
  -- conclusion: `X = A` almost surely
  have hV0ae : V =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hV0 hVint).1 hm0
  refine ⟨A, hAm, ?_⟩
  filter_upwards [good, hV0ae] with x hg hv
  have h1 := hXA x hg.1
  have h2 := hXA' x hg.2
  have h3 : A x + A' x ≤ 0 := by
    have : min (A x + A' x) 1 ≤ 0 := by
      have := hv
      simp only [hV, Pi.zero_apply] at this
      exact (max_eq_left_iff.1 this)
    rcases min_le_iff.1 this with h | h
    · exact h
    · linarith
  linarith

/-- **Problem 1.10.2** (p. 63), the central limit theorem: if `Sₙ/√n ⇝ L` under the `n`-fold
product of `P` for some Borel probability law `L` (the book: `L = N(0, 1)`), then `X` is
measurable for the `P`-completion. -/
theorem aemeasurable_of_weakConv_sum_div_sqrt {X : Ω → ℝ} {L : Measure ℝ}
    [IsProbabilityMeasure L]
    (h : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n ω => (∑ i, X (ω i)) / Real.sqrt n) atTop L) :
    AEMeasurable X P := by
  refine aemeasurable_of_weakConv_sum_sub_div (a := fun _ => 0) (r := fun n => Real.sqrt n)
    ⟨1, ?_⟩ (by simpa using h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  rw [one_mul, Real.sqrt_le_left]
  · nlinarith
  · linarith

/-- **The central limit theorem on the product spaces** `Pⁿ`: for measurable `X` with `E X = 0`
and `E X² = 1`, `Sₙ/√n ⇝ N(0, 1)` under the `n`-fold product of `P`. This is Mathlib's central
limit theorem (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum`, for one sequence on a
single space) transferred to the coordinates of `Fin n → Ω` through characteristic functions. -/
theorem weakConv_sum_div_sqrt_pi_gaussian {X : Ω → ℝ} (hX : Measurable X) (h0 : P[X] = 0)
    (h1 : P[X ^ 2] = 1) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n ω => (∑ i, X (ω i)) / Real.sqrt n) atTop (gaussianReal 0 1) := by
  have hZ : ∀ n : ℕ, Measurable fun ω : Fin n → Ω => (∑ i, X (ω i)) / Real.sqrt n := fun n =>
    (Finset.measurable_sum _ fun i _ => hX.comp (measurable_pi_apply i)).div_const _
  rw [← Measure.map_id (μ := gaussianReal 0 1)]
  refine (weakConv_iff_tendstoInDistribution hZ measurable_id).2
    ⟨fun n => (hZ n).aemeasurable, aemeasurable_id, ?_⟩
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have hc : ∀ n : ℕ, charFun ((Measure.pi fun _ : Fin n => P).map
      fun ω => (∑ i, X (ω i)) / Real.sqrt n) t = (charFun (P.map X) ((Real.sqrt n)⁻¹ * t)) ^ n := by
    intro n
    have hsum : Measurable fun ω : Fin n → Ω => ∑ i, X (ω i) :=
      Finset.measurable_sum _ fun i _ => hX.comp (measurable_pi_apply i)
    have he : (fun ω : Fin n → Ω => (∑ i, X (ω i)) / Real.sqrt n) =
        fun ω => (Real.sqrt n)⁻¹ * ∑ i, X (ω i) := by
      funext ω
      rw [div_eq_inv_mul]
    rw [he, charFun_map_mul_comp hsum.aemeasurable]
    have hind := iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ : Fin n => X)
      fun _ => hX.aemeasurable
    have hfs : (fun ω : Fin n → Ω => ∑ i, X (ω i)) = ∑ i, fun ω : Fin n → Ω => X (ω i) := by
      funext ω
      simp
    rw [hfs, hind.charFun_map_sum_eq_prod (X := fun (i : Fin n) (ω : Fin n → Ω) => X (ω i))
      fun i => (hX.comp (measurable_pi_apply i)).aemeasurable]
    have hmap : ∀ i : Fin n, (Measure.pi fun _ : Fin n => P).map (fun ω => X (ω i)) = P.map X :=
      fun i => by
        rw [show (fun ω : Fin n → Ω => X (ω i)) = X ∘ fun ω => ω i from rfl,
          ← Measure.map_map hX (measurable_pi_apply i),
          (measurePreserving_eval (fun _ : Fin n => P) i).map_eq]
    simp [hmap]
  simp only [Measure.coe_toProbabilityMeasure, hc, Measure.map_id, charFun_gaussianReal]
  simpa [neg_div] using tendsto_charFun_inv_sqrt_mul_pow hX.aemeasurable h0 h1 t

/-- Non-vacuity of `aemeasurable_of_weakConv_sum_div_sqrt_gaussian`: for `X` the identity under
`P = N(0, 1)`, `Sₙ/√n ⇝ N(0, 1)` under `Pⁿ`. -/
example : WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (fun n ω => (∑ i, id (ω i)) / Real.sqrt n) atTop (gaussianReal 0 1) := by
  have h0 : (gaussianReal 0 1)[id] = 0 := by simp
  refine weakConv_sum_div_sqrt_pi_gaussian measurable_id h0 ?_
  have := variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id h0
  rw [show (id : ℝ → ℝ) = fun x => x from rfl, variance_fun_id_gaussianReal] at this
  simpa using this.symm

/-- **Problem 1.10.2** (p. 63), the book's central limit theorem form with `N(0, 1)`. The
hypothesis holds for measurable `X` with `E X = 0` and `E X² = 1`
(`weakConv_sum_div_sqrt_pi_gaussian`); the theorem says it fails for every `X` that is not
measurable for the `P`-completion. -/
theorem aemeasurable_of_weakConv_sum_div_sqrt_gaussian {X : Ω → ℝ}
    (h : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n ω => (∑ i, X (ω i)) / Real.sqrt n) atTop (gaussianReal 0 1)) :
    AEMeasurable X P :=
  aemeasurable_of_weakConv_sum_div_sqrt h

/-- **Problem 1.10.2** (p. 63), the law of large numbers: if `Sₙ/n ⇝ L` under the `n`-fold
product of `P` for some Borel probability law `L` (the book: `L = δ₀`), then `X` is measurable
for the `P`-completion. -/
theorem aemeasurable_of_weakConv_sum_div {X : Ω → ℝ} {L : Measure ℝ} [IsProbabilityMeasure L]
    (h : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n ω => (∑ i, X (ω i)) / n) atTop L) :
    AEMeasurable X P := by
  refine aemeasurable_of_weakConv_sum_sub_div (a := fun _ => 0) (r := fun n => (n : ℝ))
    ⟨1, ?_⟩ (by simpa using h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ⟨Nat.cast_pos.2 hn, by rw [one_mul]⟩

end Sums

/-! ### Non-vacuity -/

/-- Non-vacuity of the hypotheses of `aemeasurable_of_weakConv_sum_div`: for `X = 0` the sample
means are `0` and converge weakly to `δ₀`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n (ω : Fin n → Ω) => (∑ i, (fun _ : Ω => (0 : ℝ)) (ω i)) / n) atTop
      (Measure.dirac 0) := by
  simpa using weakConv_const_dirac (μ := fun n => Measure.pi fun _ : Fin n => P)
    (l := atTop) (0 : ℝ)

/-- **Non-vacuity of Problem 1.10.2**: for the indicator `X = 1_B` of a non-measurable
`B ⊆ [0, 1]` with `λ*(B) = 1` and `λ*([0, 1] − B) > 0`, under the uniform law on `[0, 1]`, the
normalized sums `Sₙ/√n` and the sample means `Sₙ/n` have no weak limit. -/
theorem not_weakConv_sum_div_sqrt_indicator :
    ∃ B : Set ℝ, B ⊆ Icc 0 1 ∧ volume B = 1 ∧ 0 < volume (Icc (0 : ℝ) 1 \ B) ∧
      ∀ L : Measure ℝ, IsProbabilityMeasure L →
        ¬ WeakConv (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
            (fun n ω => (∑ i, B.indicator (fun _ => (1 : ℝ)) (ω i)) / Real.sqrt n) atTop L ∧
          ¬ WeakConv (fun n => Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
            (fun n ω => (∑ i, B.indicator (fun _ => (1 : ℝ)) (ω i)) / n) atTop L := by
  obtain ⟨B, hBI, hB1, hBpos⟩ := exists_subset_unitInterval_volume_eq_one_and_volume_diff_pos
  have hP : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_lebesgue_restrict_Icc_zero_one
  have hnot : ¬ AEMeasurable (B.indicator fun _ => (1 : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    rintro ⟨g, hg, hgae⟩
    set S := g ⁻¹' {1} with hS
    have hSm : MeasurableSet S := hg (measurableSet_singleton 1)
    have hBS : B =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] S := by
      filter_upwards [hgae] with x hx
      simp only [hS, mem_preimage, mem_singleton_iff, ← hx, eq_iff_iff]
      by_cases hxB : x ∈ B <;> simp [hxB]
    have h1 : volume.restrict (Icc (0 : ℝ) 1) Bᶜ = 0 := by
      rw [measure_congr hBS.compl, prob_compl_eq_one_sub hSm, ← measure_congr hBS,
        Measure.restrict_apply' measurableSet_Icc, inter_eq_left.2 hBI, hB1, tsub_self]
    rw [Measure.restrict_apply' measurableSet_Icc, ← sdiff_eq_compl_inter] at h1
    exact hBpos.ne' h1
  exact ⟨B, hBI, hB1, hBpos, fun L hL => ⟨fun h => hnot (aemeasurable_of_weakConv_sum_div_sqrt h),
    fun h => hnot (aemeasurable_of_weakConv_sum_div h)⟩⟩

end EmpiricalProcess
