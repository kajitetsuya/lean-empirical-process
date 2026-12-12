/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.TalagrandProof

/-!
# The `ψ` form of Theorem 2.15.5 and the norm version of Corollary 2.15.7

van der Vaart and Wellner (2023), §2.15.2 (printed pp. 366–368).

## Main results

* `bousquetPsi`: the function `ψ(t) = 2t^{−2} h(1 + t)` of (2.15.4) (p. 366), with `h` the
  function `Talagrand.bennettH`.
* `exp_bennettH_eq_psi`: the identity behind the second expression in **Theorem 2.15.5**,
  `exp(−(nw/b²) h(1 + bt/(√n w))) = exp(−(t²/(2w)) ψ(bt/(√n w)))` (book: `b = 1`, `w = w_n`).
* `measure_iSup_empProc_ge_le_psi`, `measure_iSup_abs_empProc_ge_le_psi`: **Theorem 2.15.5** in
  the `ψ` form, for `sup_F 𝔾ₙ f` and for `‖𝔾ₙ‖_F`.
* `measure_iSup_abs_empProc_ge_le_exp_bernstein`: **Corollary 2.15.7** (p. 368) as stated in the
  book, for `‖𝔾ₙ‖_F` with `|f − Pf| ≤ b` (book: `b = 1`):
  `Pⁿ(‖𝔾ₙ‖_F − E‖𝔾ₙ‖_F ≥ x) ≤ exp(−½x²/(w + bx/(3√n)))`.
* `measure_iSup_abs_empProc_ge_le_exp_neg`: the norm version of (2.15.9).

The square integrability and the integrability of the supremum, hypotheses of the general
results in `EmpiricalProcess.Probability.TalagrandProof`, follow here from `|f − Pf| ≤ b`.
-/

namespace EmpiricalProcess.TalagrandForms

open MeasureTheory ProbabilityTheory Real Set TalagrandProof

/-- `ψ(t) = 2t^{−2} h(1 + t)` (p. 366). (At `t = 0` Lean's convention gives `ψ(0) = 0`; the
book's `ψ` extends continuously by `ψ(0) = 1`, which plays no role in the bounds, since `ψ` is
always multiplied by `t²`.) -/
noncomputable def bousquetPsi (t : ℝ) : ℝ := 2 / t ^ 2 * Talagrand.bennettH (1 + t)

/-- The `ψ` form of the exponent in Theorem 2.15.5 (p. 366): for `n ≥ 1`, `w, b > 0`, `t ≥ 0`,
`(nw/b²) h(1 + bt/(√n w)) = (t²/(2w)) ψ(bt/(√n w))`. -/
theorem bennettH_eq_psi {n : ℕ} (hn : 0 < n) {w b t : ℝ} (hw : 0 < w) (hb : 0 < b)
    (ht : 0 ≤ t) :
    n * w / b ^ 2 * Talagrand.bennettH (1 + b * t / (√n * w)) =
      t ^ 2 / (2 * w) * bousquetPsi (b * t / (√n * w)) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rcases ht.eq_or_lt with rfl | ht
  · simp [Talagrand.bennettH, bousquetPsi]
  unfold bousquetPsi
  obtain ⟨s, hs⟩ : ∃ s, s = √(n : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ hsn
  have hns : (n : ℝ) = s ^ 2 := by rw [hs, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← hs, hns]
  field_simp

/-- The identity behind the second expression in **Theorem 2.15.5** (p. 366):
`exp(−(nw/b²) h(1 + bt/(√n w))) = exp(−(t²/(2w)) ψ(bt/(√n w)))`. -/
theorem exp_bennettH_eq_psi {n : ℕ} (hn : 0 < n) {w b t : ℝ} (hw : 0 < w) (hb : 0 < b)
    (ht : 0 ≤ t) :
    exp (-(n * w / b ^ 2) * Talagrand.bennettH (1 + b * t / (√n * w))) =
      exp (-(t ^ 2 / (2 * w)) * bousquetPsi (b * t / (√n * w))) := by
  rw [neg_mul, neg_mul, bennettH_eq_psi hn hw hb ht]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- **Theorem 2.15.5** in the `ψ` form (p. 366): under the hypotheses of
`TalagrandProof.measure_iSup_empProc_ge_le` with `n ≥ 1`,
`Pⁿ(sup_F 𝔾ₙ f ≥ E sup_F 𝔾ₙ f + t) ≤ exp(−(t²/(2w)) ψ(bt/(√n w)))` (book: `b = 1`,
`w = w_n`). -/
theorem measure_iSup_empProc_ge_le_psi (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) (hFL2 : ∀ f ∈ F, MemLp f 2 P) {b σ2 w t : ℝ}
    (hb : 0 < b) (hFb : ∀ f ∈ F, ∀ x, f x - ∫ z, f z ∂P ≤ b)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hint : Integrable (fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y)
      (Measure.pi fun _ : Fin n => P)) (hn : 0 < n) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ g : F, empProc P (g : 𝒳 → ℝ) y} ≤
      ENNReal.ofReal (exp (-(t ^ 2 / (2 * w)) * bousquetPsi (b * t / (√n * w)))) := by
  rw [← exp_bennettH_eq_psi hn hw hb ht]
  exact measure_iSup_empProc_ge_le F hF hFm hFL2 hb hFb hvar hint hw hwn ht

omit [IsProbabilityMeasure P] in
/-- `‖𝔾ₙ‖_F ≤ √n b` and `≥ 0` when `|f − Pf| ≤ b` on `F`. -/
theorem abs_iSup_abs_empProc_le {F : Set (𝒳 → ℝ)} {b : ℝ} (hb : 0 ≤ b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (y : Fin n → 𝒳) :
    |(⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|)| ≤ √n * b := by
  have hbnd : ∀ f ∈ F, |empProc P f y| ≤ √n * b := fun f hf => by
    have h1 := empProc_le_of_sub_le (P := P) (fun x => (le_abs_self _).trans (hFb f hf x)) y
    have h2 := empProc_le_of_sub_le (P := P) (f := fun x => -f x) (b := b) (fun x => by
      rw [integral_neg]; have := neg_abs_le (f x - ∫ z, f z ∂P); have := hFb f hf x; linarith) y
    rw [empProc_neg] at h2
    rw [abs_le]; constructor <;> linarith
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  have : Nonempty F := hne.to_subtype
  have h0 : 0 ≤ ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y| := by
    obtain ⟨f⟩ := (inferInstance : Nonempty F)
    exact (abs_nonneg _).trans (le_ciSup ⟨√n * b, by
      rintro _ ⟨g, rfl⟩; exact hbnd g g.2⟩ f)
  rw [abs_of_nonneg h0]
  exact ciSup_le fun f => hbnd f f.2

/-- The supremum `‖𝔾ₙ‖_F` is integrable when `F` is countable and `|f − Pf| ≤ b` on `F`. -/
theorem integrable_iSup_abs_empProc {F : Set (𝒳 → ℝ)} (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {b : ℝ} (hb : 0 ≤ b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) :
    Integrable (fun y => ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) (Measure.pi fun _ : Fin n => P) := by
  have : Countable F := hF.to_subtype
  exact EntropyMethod.integrable_of_measurable_abs_le
    (Measurable.iSup fun f : F =>
      continuous_abs.measurable.comp (measurable_empProc P (hFm f f.2) n))
    (abs_iSup_abs_empProc_le hb hFb)

/-- A measurable function with `|f − Pf| ≤ b` is in `L₂(P)`. -/
theorem memLp_two_of_abs_sub_le {f : 𝒳 → ℝ} (hf : Measurable f) {b : ℝ}
    (hfb : ∀ x, |f x - ∫ z, f z ∂P| ≤ b) : MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable (|∫ z, f z ∂P| + b) (Filter.Eventually.of_forall
    fun x => by
      rw [Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (f x) (∫ z, f z ∂P)
      linarith [hfb x])

/-- **Theorem 2.15.5**, second assertion, in the `ψ` form (p. 366): for a countable class with
`|f − Pf| ≤ b`, `Var f ≤ σ²`, `n ≥ 1` and `w ≥ σ² + 2b n^{−1/2} E‖𝔾ₙ‖_F`, `w > 0`,
`Pⁿ(‖𝔾ₙ‖_F ≥ E‖𝔾ₙ‖_F + t) ≤ exp(−(t²/(2w)) ψ(bt/(√n w)))`. -/
theorem measure_iSup_abs_empProc_ge_le_psi (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {b σ2 w t : ℝ} (hb : 0 < b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hn : 0 < n) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y'|) ∂(Measure.pi fun _ : Fin n => P)) + t ≤
        ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(t ^ 2 / (2 * w)) * bousquetPsi (b * t / (√n * w)))) := by
  rw [← exp_bennettH_eq_psi hn hw hb ht]
  exact measure_iSup_abs_empProc_ge_le F hF hFm
    (fun f hf => memLp_two_of_abs_sub_le (hFm f hf) (hFb f hf)) hb hFb hvar
    (integrable_iSup_abs_empProc hF hFm hb.le hFb) hw hwn ht

/-- The class `F ∪ (−F)` used for the norm versions, with its properties. -/
theorem union_neg_props {F : Set (𝒳 → ℝ)} (hF : F.Countable) (hFm : ∀ f ∈ F, Measurable f)
    {b σ2 : ℝ} (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b)
    (hvar : ∀ f ∈ F, variance f P ≤ σ2) :
    (F ∪ (fun f x => -f x) '' F).Countable ∧
      (∀ g ∈ F ∪ (fun f x => -f x) '' F, Measurable g) ∧
      (∀ g ∈ F ∪ (fun f x => -f x) '' F, MemLp g 2 P) ∧
      (∀ g ∈ F ∪ (fun f x => -f x) '' F, ∀ x, g x - ∫ z, g z ∂P ≤ b) ∧
      (∀ g ∈ F ∪ (fun f x => -f x) '' F, variance g P ≤ σ2) := by
  refine ⟨hF.union (hF.image _), ?_, ?_, ?_, ?_⟩
  · rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hFm g hg
    · exact (hFm f hf).neg
  · rintro g (hg | ⟨f, hf, rfl⟩)
    · exact memLp_two_of_abs_sub_le (hFm g hg) (hFb g hg)
    · exact (memLp_two_of_abs_sub_le (hFm f hf) (hFb f hf)).neg
  · rintro g (hg | ⟨f, hf, rfl⟩) x
    · exact (le_abs_self _).trans (hFb g hg x)
    · simp only; rw [integral_neg]
      have := neg_abs_le (f x - ∫ z, f z ∂P); have := hFb f hf x; linarith
  · rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hvar g hg
    · rw [variance_fun_neg]; exact hvar f hf

/-- **Corollary 2.15.7** (p. 368): for a countable class `F` of measurable functions with
`|f − Pf| ≤ b` (`b > 0`; book: `b = 1`), `Var f ≤ σ²` on `F`, `n ≥ 1` and
`w ≥ σ² + 2b n^{−1/2} E‖𝔾ₙ‖_F`, `w > 0` (book: `w = w_n`), for every `x ≥ 0`, (2.15.8):
`Pⁿ(‖𝔾ₙ‖_F − E‖𝔾ₙ‖_F ≥ x) ≤ exp(−½ x²/(w + bx/(3√n)))`. -/
theorem measure_iSup_abs_empProc_ge_le_exp_bernstein (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {b σ2 w : ℝ} (hb : 0 < b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hn : 0 < n) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y'|) ∂(Measure.pi fun _ : Fin n => P)) + x ≤
        ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-(1 / 2) * x ^ 2 / (w + b * x / (3 * √n)))) := by
  obtain ⟨hGc, hGm, hGL2, hGb, hGv⟩ := union_neg_props (P := P) hF hFm hFb hvar
  have hZ' : ∀ y : Fin n → 𝒳, (⨆ g : ↥(F ∪ (fun f x => -f x) '' F),
      empProc P (g : 𝒳 → ℝ) y) = ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y| :=
    iSup_union_neg_eq hFb
  have := Talagrand.measure_iSup_ge_le_exp_bernstein (bousquetBound P n) hn hGc hGm hGL2 hb hGb
    hGv (by simp only [hZ']; exact integrable_iSup_abs_empProc hF hFm hb.le hFb) hw
    (by simp only [hZ']; exact hwn) hx
  simpa only [hZ'] using this

/-- The norm version of **(2.15.9)** (p. 368): under the hypotheses of
`measure_iSup_abs_empProc_ge_le_exp_bernstein`, for every `t ≥ 0`,
`Pⁿ(‖𝔾ₙ‖_F ≥ E‖𝔾ₙ‖_F + √(2tw) + bt/(3√n)) ≤ e^{−t}`. -/
theorem measure_iSup_abs_empProc_ge_le_exp_neg (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {b σ2 w : ℝ} (hb : 0 < b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hn : 0 < n) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂(Measure.pi fun _ : Fin n => P) ≤ w)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P)
      {y | (∫ y', (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y'|) ∂(Measure.pi fun _ : Fin n => P)) +
          (√(2 * t * w) + b * t / (3 * √n)) ≤ ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal (exp (-t)) := by
  obtain ⟨hGc, hGm, hGL2, hGb, hGv⟩ := union_neg_props (P := P) hF hFm hFb hvar
  have hZ' : ∀ y : Fin n → 𝒳, (⨆ g : ↥(F ∪ (fun f x => -f x) '' F),
      empProc P (g : 𝒳 → ℝ) y) = ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y| :=
    iSup_union_neg_eq hFb
  have := Talagrand.measure_iSup_ge_le_exp_neg (bousquetBound P n) hn hGc hGm hGL2 hb hGb
    hGv (by simp only [hZ']; exact integrable_iSup_abs_empProc hF hFm hb.le hFb) hw
    (by simp only [hZ']; exact hwn) ht
  simpa only [hZ'] using this

end EmpiricalProcess.TalagrandForms
