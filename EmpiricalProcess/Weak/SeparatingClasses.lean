/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.MarginalLimit
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Separating classes: Lemmas 1.3.12 (ii) and 1.3.13

van der Vaart and Wellner (2023), §1.3, pp. 23–24.

## Main declarations

* `exists_near_of_vectorLattice`, `exists_near_of_subalgebra`: the two versions of the
  Stone–Weierstrass theorem used in the book (Jameson (1974), pp. 263, 266), transported from
  `C(K)` to the restrictions to a compact `K` of a class of bounded continuous functions on `D`.
* **Lemma 1.3.12 (ii)**: `ext_of_integral_eq_of_vectorLattice`: two tight Borel probability
  measures on a metric space that agree on a vector lattice of bounded continuous functions
  containing the constants and separating points are equal.
* `outerExp_sub_innerExp_le_of_abs_sub_le`: if `|a − b| ≤ e` on a measurable set `B` and
  `|a| ≤ M`, then `E* a − E_* a ≤ E* b − E_* b + 2e + 2M P(Bᶜ)`.
* **Lemma 1.3.13**: `AsymptoticallyTight.asymptoticallyMeasurable_of_subalgebra`: an
  asymptotically tight net with `E* f(Xα) − E_* f(Xα) → 0` for every `f` in a subalgebra of
  `C_b(D)` (in the book's sense: a linear subspace closed under products, not necessarily
  containing the constants) that separates points is asymptotically measurable.

## Deviations from the book

* A vector lattice (p. 23, footnote) is a `Submodule ℝ (D →ᵇ ℝ)` closed under `f ↦ f ⊔ 0`; it
  contains the constants when it contains `1`. A subalgebra (p. 24, footnote) is a
  `NonUnitalSubalgebra ℝ (D →ᵇ ℝ)`. Tightness of a measure is `L(K) ≥ 1 − ε` for compact `K`,
  the library's form.
* The book's proof of Lemma 1.3.12 (ii) treats `0 ≤ g ≤ 1` and approximates by `(f ∧ 1)⁺`; the
  proof here clamps the approximant to `[−‖g‖, ‖g‖]` instead, which handles every `g` at once.
* The book's proof of Lemma 1.3.13 shows `f(Xα)* − f(Xα)_* → 0` in probability for measurable
  covers and concludes by dominated convergence. The proof here bounds `E* f(Xα) − E_* f(Xα)`
  directly by comparing with an approximant `g` on a measurable subset of `{Xα ∈ K^δ}`
  (`outerExp_sub_innerExp_le_of_abs_sub_le`), which avoids measurable covers of real maps.
* Lemma 1.3.13 is stated for a pseudometric space `D`; the book's `D` is metric.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

/-! ### Stone–Weierstrass on a compact subset -/

section StoneWeierstrass

variable {D : Type*} [PseudoMetricSpace D]

/-- **Stone–Weierstrass for vector lattices**, on a compact subset (Jameson (1974), p. 263, as
used in the proof of Lemma 1.3.12 (ii), p. 23): if `F ⊆ C_b(D)` is a vector lattice containing
the constants and separating points, every bounded continuous `g` is approximated uniformly on a
compact `K` by members of `F`. -/
theorem exists_near_of_vectorLattice (F : Submodule ℝ (D →ᵇ ℝ)) (hone : (1 : D →ᵇ ℝ) ∈ F)
    (hpos : ∀ f ∈ F, f ⊔ 0 ∈ F) (hsep : ∀ x y : D, x ≠ y → ∃ f ∈ F, f x ≠ f y)
    {K : Set D} (hK : IsCompact K) (g : D →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ F, ∀ x ∈ K, |g x - f x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hsup : ∀ f ∈ F, ∀ h ∈ F, f ⊔ h ∈ F := fun f hf h hh => by
    have e : f ⊔ h = f + (h - f) ⊔ 0 := by
      ext x
      simp only [BoundedContinuousFunction.coe_sup, BoundedContinuousFunction.coe_add,
        BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_zero, Pi.sup_apply,
        Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      rcases le_total (f x) (h x) with hle | hle
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
    rw [e]
    exact F.add_mem hf (hpos _ (F.sub_mem hh hf))
  have hinf : ∀ f ∈ F, ∀ h ∈ F, f ⊓ h ∈ F := fun f hf h hh => by
    have e : f ⊓ h = f - (f - h) ⊔ 0 := by
      ext x
      simp only [BoundedContinuousFunction.coe_inf, BoundedContinuousFunction.coe_sup,
        BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_zero, Pi.inf_apply,
        Pi.sup_apply, Pi.sub_apply, Pi.zero_apply]
      rcases le_total (f x) (h x) with hle | hle
      · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
      · rw [min_eq_right hle, max_eq_left (by linarith)]; ring
    rw [e]
    exact F.sub_mem hf (hpos _ (F.sub_mem hf hh))
  let R : (D →ᵇ ℝ) → C(K, ℝ) := fun f => f.toContinuousMap.restrict K
  set L : Set C(K, ℝ) := R '' F
  have hL : closure L = ⊤ := by
    refine ContinuousMap.sublattice_closure_eq_top L ⟨R 0, 0, F.zero_mem, rfl⟩ ?_ ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩ _ ⟨h, hh, rfl⟩
      exact ⟨f ⊓ h, hinf f hf h hh, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩ _ ⟨h, hh, rfl⟩
      exact ⟨f ⊔ h, hsup f hf h hh, rfl⟩
    · intro v x y
      by_cases hxy : x = y
      · subst hxy
        exact ⟨R (v x • 1), ⟨_, F.smul_mem _ hone, rfl⟩, by simp [R], by simp [R]⟩
      · obtain ⟨f, hf, hne⟩ := hsep x y fun h => hxy (Subtype.ext h)
        have hd : f x - f y ≠ 0 := sub_ne_zero.2 hne
        set a := (v x - v y) / (f x - f y)
        refine ⟨R (a • f + (v x - a * f x) • 1),
          ⟨_, F.add_mem (F.smul_mem _ hf) (F.smul_mem _ hone), rfl⟩, ?_, ?_⟩
        · show a * f x + (v x - a * f x) * 1 = v x
          ring
        · show a * f y + (v x - a * f x) * 1 = v y
          have hcan : a * (f x - f y) = v x - v y := div_mul_cancel₀ _ hd
          linear_combination (-1 : ℝ) * hcan
  have hg : R g ∈ closure L := by rw [hL]; trivial
  obtain ⟨_, ⟨f, hf, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hg ε hε
  refine ⟨f, hf, fun x hx => ?_⟩
  have := ContinuousMap.dist_apply_le_dist (f := R g) (g := R f) ⟨x, hx⟩
  rw [← Real.dist_eq]
  exact this.trans_lt hb

/-- **Stone–Weierstrass for algebras**, on a compact subset (Jameson (1974), p. 266, as used in
the proof of Lemma 1.3.13, p. 24): if `F ⊆ C_b(D)` is a subalgebra (not necessarily containing
the constants) separating points, every bounded continuous `f` is approximated uniformly on a
compact `K` by `g + c` with `g ∈ F` and `c` a constant. -/
theorem exists_near_of_subalgebra (F : NonUnitalSubalgebra ℝ (D →ᵇ ℝ))
    (hsep : ∀ x y : D, x ≠ y → ∃ f ∈ F, f x ≠ f y) {K : Set D} (hK : IsCompact K)
    (f : D →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ F, ∃ c : ℝ, ∀ x ∈ K, |f x - (g x + c)| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : (D →ᵇ ℝ) → C(K, ℝ) := fun f => f.toContinuousMap.restrict K
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {h | ∃ g ∈ F, ∃ c : ℝ, ∀ x : K, h x = g x + c}
      mul_mem' := by
        rintro _ _ ⟨g, hg, c, hgc⟩ ⟨g', hg', c', hgc'⟩
        refine ⟨g * g' + c' • g + c • g', F.add_mem (F.add_mem (F.mul_mem hg hg')
          (F.smul_mem c' hg)) (F.smul_mem c hg'), c * c', fun x => ?_⟩
        simp only [ContinuousMap.mul_apply, hgc, hgc', BoundedContinuousFunction.coe_add,
          BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul, Pi.add_apply,
          Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        ring
      add_mem' := by
        rintro _ _ ⟨g, hg, c, hgc⟩ ⟨g', hg', c', hgc'⟩
        refine ⟨g + g', F.add_mem hg hg', c + c', fun x => ?_⟩
        simp only [ContinuousMap.add_apply, hgc, hgc', BoundedContinuousFunction.coe_add,
          Pi.add_apply]
        ring
      algebraMap_mem' := fun r => ⟨0, F.zero_mem, r, fun x => by simp⟩ }
  have hsepA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨g, hg, hne⟩ := hsep x y fun h => hxy (Subtype.ext h)
    exact ⟨_, ⟨R g, ⟨g, hg, 0, fun x => by simp [R]⟩, rfl⟩, hne⟩
  have hcl := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsepA
  have hf : R f ∈ closure (A : Set C(K, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, hcl]; trivial
  obtain ⟨h, ⟨g, hg, c, hgc⟩, hb⟩ := Metric.mem_closure_iff.1 hf ε hε
  refine ⟨g, hg, c, fun x hx => ?_⟩
  have := ContinuousMap.dist_apply_le_dist (f := R f) (g := h) ⟨x, hx⟩
  rw [hgc] at this
  rw [← Real.dist_eq]
  exact this.trans_lt hb

end StoneWeierstrass

/-! ### Lemma 1.3.12 (ii) -/

section Lemma1312

variable {D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]

/-- Clamping to `[−M, M]` does not increase the distance to a point of `[−M, M]`. -/
theorem abs_sub_clamp_le {a b M : ℝ} (ha : |a| ≤ M) : |a - max (min b M) (-M)| ≤ |a - b| := by
  rw [abs_le] at ha
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  by_cases hb1 : b ≤ -M
  · rw [min_eq_left (by linarith), max_eq_right hb1, abs_of_nonneg (by linarith)]
    linarith
  · by_cases hb2 : b ≤ M
    · rw [min_eq_left hb2, max_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      linarith

/-- The integral of `g` against a probability measure `L` is within `ε + 2‖g‖ L(Kᶜ)` of that of
the clamp `h` of a uniform `ε`-approximant of `g` on a measurable `K`. -/
theorem abs_integral_sub_le_of_near {L : Measure D} [IsProbabilityMeasure L] (g h : D →ᵇ ℝ)
    {K : Set D} (hK : MeasurableSet K) {ε : ℝ}
    (hgh : ∀ x, |g x - h x| ≤ ε + Kᶜ.indicator (fun _ => 2 * ‖g‖) x) :
    |∫ x, g x ∂L - ∫ x, h x ∂L| ≤ ε + 2 * ‖g‖ * (L Kᶜ).toReal := by
  rw [← integral_sub (g.integrable L) (h.integrable L)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi : Integrable (fun x => ε + Kᶜ.indicator (fun _ => 2 * ‖g‖) x) L :=
    (integrable_const ε).add ((integrable_const _).indicator hK.compl)
  refine (integral_mono ((g - h).integrable L).abs hi hgh).trans_eq ?_
  rw [integral_add (integrable_const ε) ((integrable_const _).indicator hK.compl),
    integral_const, integral_indicator_const _ hK.compl]
  simp [measureReal_def]
  ring

/-- **Lemma 1.3.12 (ii)** (p. 23): two tight Borel probability measures on a metric space that
give the same integral to every member of a vector lattice `F ⊆ C_b(D)` containing the constants
and separating points of `D` are equal. -/
theorem ext_of_integral_eq_of_vectorLattice {L₁ L₂ : Measure D} [IsProbabilityMeasure L₁]
    [IsProbabilityMeasure L₂]
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L₁ K)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L₂ K)
    (F : Submodule ℝ (D →ᵇ ℝ)) (hone : (1 : D →ᵇ ℝ) ∈ F) (hpos : ∀ f ∈ F, f ⊔ 0 ∈ F)
    (hsep : ∀ x y : D, x ≠ y → ∃ f ∈ F, f x ≠ f y)
    (heq : ∀ f ∈ F, ∫ x, f x ∂L₁ = ∫ x, f x ∂L₂) : L₁ = L₂ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  set M := ‖g‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg g
  -- the bound `|∫ g dL₁ − ∫ g dL₂| ≤ (2 + 4M) ε`
  have key : ∀ ε : ℝ, 0 < ε → |∫ x, g x ∂L₁ - ∫ x, g x ∂L₂| ≤ (2 + 4 * M) * ε := by
    intro ε hε
    obtain ⟨K₁, hK₁, hL₁⟩ := h₁ ε hε
    obtain ⟨K₂, hK₂, hL₂⟩ := h₂ ε hε
    set K := K₁ ∪ K₂
    have hK : IsCompact K := hK₁.union hK₂
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    have hcompl : ∀ (L : Measure D) [IsProbabilityMeasure L] (K' : Set D),
        ENNReal.ofReal (1 - ε) ≤ L K' → K' ⊆ K → (L Kᶜ).toReal ≤ ε := by
      intro L _ K' hLK' hK'
      rw [prob_compl_eq_one_sub hKm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
      have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top L K)).1
        (hLK'.trans (measure_mono hK'))
      linarith
    obtain ⟨f, hf, hfg⟩ := exists_near_of_vectorLattice F hone hpos hsep hK g hε
    -- the clamp `h = (f ∧ M) ∨ (−M)` of `f`
    set h : D →ᵇ ℝ := (f ⊓ (M • 1)) ⊔ (-(M • 1))
    have hcl : ∀ f' ∈ F, ∀ h' ∈ F, f' ⊔ h' ∈ F ∧ f' ⊓ h' ∈ F := by
      intro f' hf' h' hh'
      have e1 : f' ⊔ h' = f' + (h' - f') ⊔ 0 := by
        ext x
        simp only [BoundedContinuousFunction.coe_sup, BoundedContinuousFunction.coe_add,
          BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_zero, Pi.sup_apply,
          Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
        rcases le_total (f' x) (h' x) with hle | hle
        · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
      have e2 : f' ⊓ h' = f' - (f' - h') ⊔ 0 := by
        ext x
        simp only [BoundedContinuousFunction.coe_inf, BoundedContinuousFunction.coe_sup,
          BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_zero, Pi.inf_apply,
          Pi.sup_apply, Pi.sub_apply, Pi.zero_apply]
        rcases le_total (f' x) (h' x) with hle | hle
        · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
        · rw [min_eq_right hle, max_eq_left (by linarith)]; ring
      exact ⟨e1 ▸ F.add_mem hf' (hpos _ (F.sub_mem hh' hf')),
        e2 ▸ F.sub_mem hf' (hpos _ (F.sub_mem hf' hh'))⟩
    have hMF : M • (1 : D →ᵇ ℝ) ∈ F := F.smul_mem _ hone
    have hh : h ∈ F := (hcl _ (hcl f hf _ hMF).2 _ (F.neg_mem hMF)).1
    have happ : ∀ x, h x = max (min (f x) M) (-M) := fun x => by simp [h]
    have hgx : ∀ x, |g x| ≤ M := fun x => (Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm x)
    have hpt : ∀ x, |g x - h x| ≤ ε + Kᶜ.indicator (fun _ => 2 * M) x := by
      intro x
      rw [happ]
      by_cases hx : x ∈ K
      · rw [indicator_of_notMem (by simpa using hx), add_zero]
        exact (abs_sub_clamp_le (hgx x)).trans (hfg x hx).le
      · rw [indicator_of_mem (by simpa using hx)]
        have h1 := hgx x
        have h2 : |max (min (f x) M) (-M)| ≤ M := by
          rw [abs_le]; constructor
          · exact le_max_right _ _
          · exact max_le (min_le_right _ _) (by linarith)
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
    have b₁ := abs_integral_sub_le_of_near (L := L₁) g h hKm hpt
    have b₂ := abs_integral_sub_le_of_near (L := L₂) g h hKm hpt
    have c₁ := hcompl L₁ K₁ hL₁ subset_union_left
    have c₂ := hcompl L₂ K₂ hL₂ subset_union_right
    have e := heq h hh
    have d₁ : 2 * M * (L₁ Kᶜ).toReal ≤ 2 * M * ε := mul_le_mul_of_nonneg_left c₁ (by positivity)
    have d₂ : 2 * M * (L₂ Kᶜ).toReal ≤ 2 * M * ε := mul_le_mul_of_nonneg_left c₂ (by positivity)
    rw [abs_le] at b₁ b₂ ⊢
    constructor <;> nlinarith
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  have hpos' : 0 < 2 + 4 * M := by positivity
  have := key (ε / (2 + 4 * M)) (by positivity)
  rwa [mul_div_cancel₀ _ hpos'.ne'] at this

end Lemma1312

/-! ### Lemma 1.3.13 -/

section Compare

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An integrable measurable majorant of a bounded map whose integral is within `η` of the
outer expectation. -/
theorem exists_measurable_majorant_lt {b : Ω → ℝ} (hb : IsBoundedMap b) {η : ℝ} (hη : 0 < η) :
    ∃ U : Ω → ℝ, Measurable U ∧ Integrable U μ ∧ b ≤ U ∧ ∫ ω, U ω ∂μ < outerExp μ b + η := by
  obtain ⟨M, hM⟩ := hb.le
  obtain ⟨_, ⟨U, ⟨hUm, hUi, hbU⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (majorants_nonempty (μ := μ) hM) (lt_add_of_pos_right (outerExp μ b) hη)
  exact ⟨U, hUm, hUi, hbU, hlt⟩

/-- **Comparison of outer-minus-inner expectations.** If `|a − b| ≤ e` on a measurable set `B` and
`|a| ≤ M` everywhere, then `E* a − E_* a ≤ E* b − E_* b + 2e + 2M P(Bᶜ)`. -/
theorem outerExp_sub_innerExp_le_of_abs_sub_le {a b : Ω → ℝ} (ha : IsBoundedMap a)
    (hb : IsBoundedMap b) {B : Set Ω} (hB : MeasurableSet B) {e M : ℝ} (he : 0 ≤ e)
    (hab : ∀ ω ∈ B, |a ω - b ω| ≤ e) (haM : ∀ ω, |a ω| ≤ M) :
    outerExp μ a - innerExp μ a ≤
      outerExp μ b - innerExp μ b + 2 * e + 2 * M * (μ Bᶜ).toReal := by
  classical
  refine le_of_forall_pos_lt_add fun η' hη' => ?_
  set η := η' / 2
  have hη : 0 < η := half_pos hη'
  obtain ⟨U, hUm, hUi, hbU, hU⟩ := exists_measurable_majorant_lt (μ := μ) hb hη
  obtain ⟨U', hU'm, hU'i, hbU', hU'⟩ := exists_measurable_majorant_lt (μ := μ) hb.neg hη
  set W : Ω → ℝ := B.piecewise (fun ω => U ω + e) fun _ => M with hW
  set W' : Ω → ℝ := B.piecewise (fun ω => -U' ω - e) fun _ => -M with hW'
  have hWm : Measurable W := (hUm.add_const e).piecewise hB measurable_const
  have hW'm : Measurable W' := (hU'm.neg.sub_const e).piecewise hB measurable_const
  have hWi : Integrable W μ := Integrable.piecewise hB.nullMeasurableSet
    (hUi.add (integrable_const e)).integrableOn (integrable_const M).integrableOn
  have hW'i : Integrable W' μ := Integrable.piecewise hB.nullMeasurableSet
    (hU'i.neg.sub (integrable_const e)).integrableOn (integrable_const (-M)).integrableOn
  have hWin : ∀ ω ∈ B, W ω = U ω + e := fun ω hω => by
    rw [hW, Set.piecewise_eq_of_mem _ _ _ hω]
  have hWout : ∀ ω ∉ B, W ω = M := fun ω hω => by
    rw [hW, Set.piecewise_eq_of_notMem _ _ _ hω]
  have hW'in : ∀ ω ∈ B, W' ω = -U' ω - e := fun ω hω => by
    rw [hW', Set.piecewise_eq_of_mem _ _ _ hω]
  have hW'out : ∀ ω ∉ B, W' ω = -M := fun ω hω => by
    rw [hW', Set.piecewise_eq_of_notMem _ _ _ hω]
  have haW : a ≤ W := fun ω => by
    by_cases hω : ω ∈ B
    · rw [hWin ω hω]
      have := (abs_le.1 (hab ω hω)).2
      linarith [hbU ω]
    · rw [hWout ω hω]
      exact (le_abs_self _).trans (haM ω)
  have hW'a : W' ≤ a := fun ω => by
    by_cases hω : ω ∈ B
    · rw [hW'in ω hω]
      have := (abs_le.1 (hab ω hω)).1
      have := hbU' ω
      simp only at this
      linarith
    · rw [hW'out ω hω]
      exact neg_le_of_abs_le (haM ω)
  have h1 : outerExp μ a ≤ ∫ ω, W ω ∂μ := outerExp_le_integral ha hWm hWi haW
  have h2 : ∫ ω, W' ω ∂μ ≤ innerExp μ a := by
    have := outerExp_le_integral (μ := μ) (U := fun ω => -W' ω) ha.neg hW'm.neg hW'i.neg
      fun ω => neg_le_neg (hW'a ω)
    rw [integral_neg] at this
    show _ ≤ -outerExp μ (fun ω => -a ω)
    linarith
  -- `W − W' ≤ U + U' + 2e + 2M 1_{Bᶜ}`
  have hind : Integrable (Bᶜ.indicator fun _ => 2 * M) μ :=
    (integrable_const _).indicator hB.compl
  have hpt : ∀ ω, W ω - W' ω ≤ (U ω + U' ω + 2 * e) + Bᶜ.indicator (fun _ => 2 * M) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [hWin ω hω, hW'in ω hω, indicator_of_notMem (by simpa using hω)]
      linarith
    · rw [hWout ω hω, hW'out ω hω, indicator_of_mem (by simpa using hω)]
      have := hbU ω
      have := hbU' ω
      simp only at this
      linarith
  have hUU' : Integrable (fun ω => U ω + U' ω) μ := hUi.add hU'i
  have h3 : Integrable (fun ω => U ω + U' ω + 2 * e) μ := hUU'.add (integrable_const _)
  have hint := integral_mono (f := fun ω => W ω - W' ω)
    (g := fun ω => (U ω + U' ω + 2 * e) + Bᶜ.indicator (fun _ => 2 * M) ω)
    (hWi.sub hW'i) (h3.add hind) hpt
  have I0 : ∫ ω, (W ω - W' ω) ∂μ = ∫ ω, W ω ∂μ - ∫ ω, W' ω ∂μ := integral_sub hWi hW'i
  have I1 : ∫ ω, ((U ω + U' ω + 2 * e) + Bᶜ.indicator (fun _ => 2 * M) ω) ∂μ =
      ∫ ω, U ω ∂μ + ∫ ω, U' ω ∂μ + 2 * e + 2 * M * (μ Bᶜ).toReal := by
    rw [integral_add h3 hind, integral_add hUU' (integrable_const _), integral_add hUi hU'i,
      integral_const, integral_indicator_const _ hB.compl]
    simp only [measureReal_def, smul_eq_mul, measure_univ, ENNReal.toReal_one, one_mul]
    ring
  rw [I0, I1] at hint
  have hinner : innerExp μ b = -outerExp μ fun ω => -b ω := rfl
  have hηd : η = η' / 2 := rfl
  rw [hinner]
  linarith

end Compare

section Lemma1313

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [PseudoMetricSpace D]
  {X : ∀ i, Ω i → D}

/-- `E*(T + c) − E_*(T + c) = E* T − E_* T`. -/
theorem outerExp_sub_innerExp_add_const {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {T : Ω → ℝ} (hT : IsBoundedMap T) (c : ℝ) :
    outerExp ν (fun ω => T ω + c) - innerExp ν (fun ω => T ω + c) =
      outerExp ν T - innerExp ν T := by
  have h1 := outerExp_add_const (μ := ν) hT c
  have h2 := outerExp_add_const (μ := ν) hT.neg (-c)
  have e : (fun ω => -(T ω + c)) = fun ω => -T ω + -c := by funext ω; ring
  simp only [innerExp, e, h1, h2]
  ring

/-- **Lemma 1.3.13** (p. 24): an asymptotically tight net `Xα` with `E* f(Xα) − E_* f(Xα) → 0`
for every `f` in a subalgebra `F` of `C_b(D)` (a linear subspace closed under products) that
separates points of `D` is asymptotically measurable. -/
theorem AsymptoticallyTight.asymptoticallyMeasurable_of_subalgebra
    (htight : AsymptoticallyTight μ X l) (F : NonUnitalSubalgebra ℝ (D →ᵇ ℝ))
    (hsep : ∀ x y : D, x ≠ y → ∃ f ∈ F, f x ≠ f y)
    (hF : ∀ f ∈ F, Tendsto (fun i => outerExp (μ i) (fun ω => f (X i ω)) -
      innerExp (μ i) fun ω => f (X i ω)) l (𝓝 0)) :
    AsymptoticallyMeasurable μ X l := by
  intro f
  set u := fun i => outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) fun ω => f (X i ω)
  have hu0 : ∀ i, 0 ≤ u i := fun i => sub_nonneg.2 (innerExp_le_outerExp (isBoundedMap_comp f _))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (hu0 i),
    fun ε' hε' => ?_⟩
  set C := 5 + 4 * ‖f‖
  have hC : 0 < C := by positivity
  set ε := ε' / (2 * C)
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK, hKl⟩ := htight ε hε
  obtain ⟨g, hg, c, hgc⟩ := exists_near_of_subalgebra F hsep hK f hε
  obtain ⟨θ, hθ0, hθ⟩ := exists_uniform_near_compact
    (f := fun x => f x - (g x + c)) (by fun_prop) hK hε
  have hev : ∀ᶠ i in l, μ i {ω | X i ω ∉ thickening θ K} < ENNReal.ofReal (2 * ε) :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt (hKl θ hθ0)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have hgev : ∀ᶠ i in l, outerExp (μ i) (fun ω => g (X i ω)) -
      innerExp (μ i) (fun ω => g (X i ω)) < ε :=
    (tendsto_order.1 (hF g hg)).2 ε hε
  filter_upwards [hev, hgev] with i hi hgi
  set A := {ω | X i ω ∉ thickening θ K}
  set B := (toMeasurable (μ i) A)ᶜ
  have hB : MeasurableSet B := (measurableSet_toMeasurable _ _).compl
  have hBc : (μ i) Bᶜ = (μ i) A := by rw [compl_compl, measure_toMeasurable]
  have hab : ∀ ω ∈ B, |f (X i ω) - (g (X i ω) + c)| ≤ 2 * ε := by
    intro ω hω
    have hω' : X i ω ∈ thickening θ K := by
      by_contra h
      exact hω (subset_toMeasurable _ _ h)
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 hω'
    have h1 := hθ z hz (X i ω) z hd (by rw [dist_self]; exact hθ0)
    have h2 := hgc z hz
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hcmp := outerExp_sub_innerExp_le_of_abs_sub_le (μ := μ i) (isBoundedMap_comp f (X i))
    ((isBoundedMap_comp g (X i)).add_const c) hB (by positivity) hab
    (fun ω => (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _))
  rw [outerExp_sub_innerExp_add_const (isBoundedMap_comp g (X i)), hBc] at hcmp
  have hA : ((μ i) A).toReal ≤ 2 * ε := (ENNReal.toReal_lt_of_lt_ofReal hi).le
  have hfA : 2 * ‖f‖ * ((μ i) A).toReal ≤ 2 * ‖f‖ * (2 * ε) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have : u i ≤ C * ε := by
    show outerExp (μ i) (fun ω => f (X i ω)) - innerExp (μ i) (fun ω => f (X i ω)) ≤ C * ε
    simp only [C]
    linarith
  have hCε : C * ε = ε' / 2 := by simp only [ε]; field_simp
  linarith

end Lemma1313

end EmpiricalProcess
