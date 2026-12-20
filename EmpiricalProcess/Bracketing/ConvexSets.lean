/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.LatticeConvex
import EmpiricalProcess.Bracketing.Classes
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Bracketing numbers of convex sets in the plane (§2.7.4)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.7.4,
Lemma 2.7.12 and Corollary 2.7.13 (p. 243). The book cites Lemma 2.7.12 (Bronštein's bound
`log N(ε, 𝒞, h) ≍ ε^{−(d−1)/2}` for the Hausdorff metric) to Bronštein (1976) and Dudley and
does not prove it; Corollary 2.7.13 is derived from it and from the area bound
`λ(C^ε ∖ εC) ≤ K₀ε`, also stated without proof. This file proves, for `d = 2` and without
Lemma 2.7.12, a weaker bracketing bound that still gives a finite `L₂` bracketing integral:
`log N_[](ε, 𝒞, L₂(Q)) ≤ 326144 (r/ε)^{5/3}` for `0 < ε ≤ r`, convex subsets of a square of side
`s`, `Q(X ∩ ·) ≤ κ λ` (for instance `Q` with density at most `κ` on `X`) and `κ s² ≤ r²` (the
book: `≲ ε^{−1}`).

## Main results

* `volume_hDil_vDil_diff_vEro_hEro_le`: the area bound of the proof of Corollary 2.7.13 for
  `d = 2` and axis-parallel (sup-norm) neighbourhoods: the layer between the `h`-dilation and
  the `h`-erosion of a compact convex subset of `[a, a + s] × [b, b + s]` has area
  `≤ 2h(4s + 2h)`.
* `lpBracketingNumber_convexInter_le`: for integers `n, t ≥ 1`, `L_p(Q)` brackets of size
  `(12 c s²/n)^{1/p}` for `{1_{C ∩ X} : C closed convex}`, `X` inside the square and
  `Q(X ∩ ·) ≤ c λ`, numbering at most `((n + 1)² + 1)^{2(2 + 2(2t + 1)² + ⌊6n/t⌋)}`.
* `log_l2BracketingNumber_convexInter_le`, `l2BracketingIntegral_convexInter_le`: the entropy
  bound above and `J̃_[](r, ·, L₂(Q)) ≤ 3433 r`.

## Method

For a convex `K` in the square and the grid `G` of mesh `h = s/n`, the brackets are
`conv(K ∩ G) ⊆ K ⊆ conv(K' ∩ G)` with `K'` the axis-parallel `h`-dilation of `K`. The two
hulls differ only within the boundary layer of `K`, whose area is `O(h)` by slicing along
vertical and horizontal lines (the sections are intervals). Each hull is the hull of its extreme
points, a set of grid points in convex position, which has `O(n^{2/3})` elements by Jarník's
bound (`card_mul_le_of_subset_extremePoints`); this bounds the number of brackets.

## Deviations from the book

* Only `d = 2`, the exponent `5/3` in place of `1` (for `r = 2`), and library constants.
* The class may be any family of closed convex sets intersected with a measurable subset of the
  square; `Q` need only satisfy `Q(X ∩ A) ≤ c λ(A)`.
* Lemma 2.7.12 is not used here. Bronštein's bound (the lower bound, and the upper bound up to a
  factor `log(1/ε)`) and
  Corollary 2.7.13 in every dimension, with exponent `1` and a logarithm for `d = r = 2`, are in
  `Bracketing/BronsteinEntropy.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Set
open scoped ENNReal

/-! ### One-dimensional dilations and erosions -/

section OneDim

variable {S : Set ℝ}

/-- A nonempty convex subset of `ℝ` contains the open interval between its infimum and
supremum. -/
theorem Ioo_csInf_csSup_subset_of_convex (hS : Convex ℝ S) (hne : S.Nonempty) :
    Ioo (sInf S) (sSup S) ⊆ S := fun y hy => by
  obtain ⟨s1, hs1, h1⟩ := exists_lt_of_csInf_lt hne hy.1
  obtain ⟨s2, hs2, h2⟩ := exists_lt_of_lt_csSup hne hy.2
  exact (convex_iff_ordConnected.1 hS).out hs1 hs2 ⟨h1.le, h2.le⟩

/-- The `h`-dilation of a bounded interval adds at most `2h` to its length. -/
theorem volume_dilation_diff_le (hS : Convex ℝ S) (hbb : BddBelow S) (hba : BddAbove S)
    {h : ℝ} (hh : 0 ≤ h) :
    volume ({y | ∃ t ∈ Icc (-h) h, y - t ∈ S} \ S) ≤ ENNReal.ofReal (2 * h) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hsub : {y | ∃ t ∈ Icc (-h) h, y - t ∈ S} \ S ⊆
      Icc (sInf S - h) (sInf S) ∪ Icc (sSup S) (sSup S + h) := by
    rintro y ⟨⟨t, ht, hyt⟩, hyS⟩
    have h1 := csInf_le hbb hyt
    have h2 := le_csSup hba hyt
    have hnot : y ∉ Ioo (sInf S) (sSup S) := fun hy =>
      hyS (Ioo_csInf_csSup_subset_of_convex hS hne hy)
    rw [mem_Ioo] at hnot
    push Not at hnot
    rcases le_or_gt y (sInf S) with hy | hy
    · exact Or.inl ⟨by linarith [ht.1], hy⟩
    · exact Or.inr ⟨hnot hy, by linarith [ht.2]⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The `h`-erosion of a bounded interval removes at most `2h` from its length. -/
theorem volume_diff_erosion_le (hS : Convex ℝ S) (hbb : BddBelow S) (hba : BddAbove S)
    {h : ℝ} (hh : 0 ≤ h) :
    volume (S \ {y | ∀ t ∈ Icc (-h) h, y + t ∈ S}) ≤ ENNReal.ofReal (2 * h) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hsub : S \ {y | ∀ t ∈ Icc (-h) h, y + t ∈ S} ⊆
      Icc (sInf S) (sInf S + h) ∪ Icc (sSup S - h) (sSup S) := by
    rintro y ⟨hyS, hy⟩
    simp only [mem_ofPred_eq, not_forall] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    have h1 := csInf_le hbb hyS
    have h2 := le_csSup hba hyS
    have hnot : y + t ∉ Ioo (sInf S) (sSup S) := fun hy =>
      hyt (Ioo_csInf_csSup_subset_of_convex hS hne hy)
    rw [mem_Ioo] at hnot
    push Not at hnot
    rcases le_or_gt (y + t) (sInf S) with hy | hy
    · exact Or.inl ⟨h1, by linarith [ht.1]⟩
    · exact Or.inr ⟨by linarith [hnot hy, ht.2], h2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end OneDim

/-! ### Measures of planar sets from their sections -/

section Sections

/-- A measurable set in `ℝ²` whose vertical sections have length at most `w` and whose first
coordinates lie in an interval of length `L` has area at most `wL`. -/
theorem volume_le_of_vsection {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {α L w : ℝ}
    (hsec : ∀ x, volume {y | (x, y) ∈ A} ≤ ENNReal.ofReal w)
    (hx : ∀ z ∈ A, z.1 ∈ Icc α (α + L)) :
    volume A ≤ ENNReal.ofReal w * ENNReal.ofReal L := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hA]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹' A)
      ≤ ∫⁻ x, (Icc α (α + L)).indicator (fun _ => ENNReal.ofReal w) x := lintegral_mono fun x => by
        by_cases hxI : x ∈ Icc α (α + L)
        · rw [indicator_of_mem hxI]; exact hsec x
        · rw [indicator_of_notMem hxI]
          have : Prod.mk x ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun y hy => hxI (hx _ hy)
          simp [this]
    _ = ENNReal.ofReal w * ENNReal.ofReal L := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
        congr 2; ring

/-- The horizontal-section version of `volume_le_of_vsection`. -/
theorem volume_le_of_hsection {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {α L w : ℝ}
    (hsec : ∀ y, volume {x | (x, y) ∈ A} ≤ ENNReal.ofReal w)
    (hy : ∀ z ∈ A, z.2 ∈ Icc α (α + L)) :
    volume A ≤ ENNReal.ofReal w * ENNReal.ofReal L := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hA]
  calc ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' A)
      ≤ ∫⁻ y, (Icc α (α + L)).indicator (fun _ => ENNReal.ofReal w) y := lintegral_mono fun y => by
        by_cases hyI : y ∈ Icc α (α + L)
        · rw [indicator_of_mem hyI]; exact hsec y
        · rw [indicator_of_notMem hyI]
          have : (fun x => (x, y)) ⁻¹' A = ∅ :=
            eq_empty_of_forall_notMem fun x hx => hyI (hy _ hx)
          simp [this]
    _ = ENNReal.ofReal w * ENNReal.ofReal L := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
        congr 2; ring

/-- Vertical sections of a convex subset of `ℝ²` are convex. -/
theorem convex_vsection {A : Set (ℝ × ℝ)} (hA : Convex ℝ A) (x : ℝ) :
    Convex ℝ {y | (x, y) ∈ A} := by
  intro y1 h1 y2 h2 a b ha hb hab
  have := hA h1 h2 ha hb hab
  show (x, a • y1 + b • y2) ∈ A
  convert this using 1
  refine Prod.ext ?_ rfl
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  rw [← add_mul, hab, one_mul]

/-- Horizontal sections of a convex subset of `ℝ²` are convex. -/
theorem convex_hsection {A : Set (ℝ × ℝ)} (hA : Convex ℝ A) (y : ℝ) :
    Convex ℝ {x | (x, y) ∈ A} := by
  intro x1 h1 x2 h2 a b ha hb hab
  have := hA h1 h2 ha hb hab
  show (a • x1 + b • x2, y) ∈ A
  convert this using 1
  refine Prod.ext rfl ?_
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rw [← add_mul, hab, one_mul]

end Sections

/-! ### Axis-parallel dilations and erosions -/

section DilationErosion

/-- Vertical `h`-dilation `{z : (z₁, z₂ − t) ∈ K for some |t| ≤ h}`. -/
def vDil (h : ℝ) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {z | ∃ t ∈ Icc (-h) h, (z.1, z.2 - t) ∈ K}

/-- Horizontal `h`-dilation `{z : (z₁ − t, z₂) ∈ K for some |t| ≤ h}`. -/
def hDil (h : ℝ) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {z | ∃ t ∈ Icc (-h) h, (z.1 - t, z.2) ∈ K}

/-- Horizontal `h`-erosion `{z : (z₁ + t, z₂) ∈ K for all |t| ≤ h}`. -/
def hEro (h : ℝ) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {z | ∀ t ∈ Icc (-h) h, (z.1 + t, z.2) ∈ K}

/-- Vertical `h`-erosion `{z : (z₁, z₂ + t) ∈ K for all |t| ≤ h}`. -/
def vEro (h : ℝ) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {z | ∀ t ∈ Icc (-h) h, (z.1, z.2 + t) ∈ K}

variable {h : ℝ} {K : Set (ℝ × ℝ)}

/-- For `h ≥ 0`, erosions shrink and dilations enlarge a set. -/
theorem subset_vDil (hh : 0 ≤ h) : K ⊆ vDil h K := fun z hz =>
  ⟨0, ⟨by linarith, hh⟩, by simpa using hz⟩

theorem subset_hDil (hh : 0 ≤ h) : K ⊆ hDil h K := fun z hz =>
  ⟨0, ⟨by linarith, hh⟩, by simpa using hz⟩

theorem hEro_subset (hh : 0 ≤ h) : hEro h K ⊆ K := fun z hz => by
  simpa using hz 0 ⟨by linarith, hh⟩

theorem vEro_subset (hh : 0 ≤ h) : vEro h K ⊆ K := fun z hz => by
  simpa using hz 0 ⟨by linarith, hh⟩

/-- Axis-parallel dilations and erosions of convex sets are convex. -/
theorem convex_vDil (hK : Convex ℝ K) : Convex ℝ (vDil h K) := by
  rintro z1 ⟨t1, ht1, h1⟩ z2 ⟨t2, ht2, h2⟩ a b ha hb hab
  refine ⟨a * t1 + b * t2, convex_Icc (-h) h ht1 ht2 ha hb hab, ?_⟩
  convert hK h1 h2 ha hb hab using 1
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem convex_hDil (hK : Convex ℝ K) : Convex ℝ (hDil h K) := by
  rintro z1 ⟨t1, ht1, h1⟩ z2 ⟨t2, ht2, h2⟩ a b ha hb hab
  refine ⟨a * t1 + b * t2, convex_Icc (-h) h ht1 ht2 ha hb hab, ?_⟩
  convert hK h1 h2 ha hb hab using 1
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem convex_hEro (hK : Convex ℝ K) : Convex ℝ (hEro h K) := by
  intro z1 h1 z2 h2 a b ha hb hab t ht
  convert hK (h1 t ht) (h2 t ht) ha hb hab using 1
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul]
  linear_combination (-t) * hab

theorem convex_vEro (hK : Convex ℝ K) : Convex ℝ (vEro h K) := by
  intro z1 h1 z2 h2 a b ha hb hab t ht
  convert hK (h1 t ht) (h2 t ht) ha hb hab using 1
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul]
  linear_combination (-t) * hab

/-- Axis-parallel dilations of compact sets are compact; erosions of closed sets are
closed. -/
theorem isCompact_vDil (hK : IsCompact K) : IsCompact (vDil h K) := by
  have : vDil h K = (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2 + p.2)) '' (K ×ˢ Icc (-h) h) := by
    ext z
    constructor
    · rintro ⟨t, ht, hz⟩
      exact ⟨((z.1, z.2 - t), t), ⟨hz, ht⟩, by simp⟩
    · rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      exact ⟨t, ht, by simpa using hw⟩
  rw [this]
  exact (hK.prod isCompact_Icc).image (by fun_prop)

theorem isCompact_hDil (hK : IsCompact K) : IsCompact (hDil h K) := by
  have : hDil h K = (fun p : (ℝ × ℝ) × ℝ => (p.1.1 + p.2, p.1.2)) '' (K ×ˢ Icc (-h) h) := by
    ext z
    constructor
    · rintro ⟨t, ht, hz⟩
      exact ⟨((z.1 - t, z.2), t), ⟨hz, ht⟩, by simp⟩
    · rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      exact ⟨t, ht, by simpa using hw⟩
  rw [this]
  exact (hK.prod isCompact_Icc).image (by fun_prop)

theorem isClosed_hEro (hK : IsClosed K) : IsClosed (hEro h K) := by
  have : hEro h K = ⋂ t ∈ Icc (-h) h, (fun z : ℝ × ℝ => (z.1 + t, z.2)) ⁻¹' K := by
    ext z; simp [hEro]
  rw [this]
  exact isClosed_biInter fun t _ => hK.preimage (by fun_prop)

theorem isClosed_vEro (hK : IsClosed K) : IsClosed (vEro h K) := by
  have : vEro h K = ⋂ t ∈ Icc (-h) h, (fun z : ℝ × ℝ => (z.1, z.2 + t)) ⁻¹' K := by
    ext z; simp [vEro]
  rw [this]
  exact isClosed_biInter fun t _ => hK.preimage (by fun_prop)

/-- **The boundary layer of a convex set has small area.** For a compact convex `K` in the
square `[a, a + s] × [b, b + s]` and `h ≥ 0`, the set between the axis-parallel `h`-dilation
and the axis-parallel `h`-erosion of `K` has area at most `2h(4s + 2h)`. This is the bound
`λ(C^ε ∖ εC) ≲ ε` stated without proof in the proof of Corollary 2.7.13 (p. 243), for the
sup-norm neighbourhoods of `ℝ²`; the proof slices along vertical and horizontal lines, on which
the sections are intervals. -/
theorem volume_hDil_vDil_diff_vEro_hEro_le (hK : IsCompact K) (hKc : Convex ℝ K) {a b s : ℝ}
    (hs : 0 ≤ s) (hKsq : K ⊆ Icc a (a + s) ×ˢ Icc b (b + s)) (hh : 0 ≤ h) :
    volume (hDil h (vDil h K) \ vEro h (hEro h K)) ≤ ENNReal.ofReal (2 * h * (4 * s + 2 * h)) := by
  set D₁ := vDil h K with hD₁
  set D₂ := hDil h D₁ with hD₂
  set E₁ := hEro h K with hE₁
  set E₂ := vEro h E₁ with hE₂
  have hKD₁ : K ⊆ D₁ := subset_vDil hh
  have hD₁D₂ : D₁ ⊆ D₂ := subset_hDil hh
  have hE₁K : E₁ ⊆ K := hEro_subset hh
  have hE₂E₁ : E₂ ⊆ E₁ := vEro_subset hh
  have hD₁c : IsCompact D₁ := isCompact_vDil hK
  have hD₂c : IsCompact D₂ := isCompact_hDil hD₁c
  have hE₁c : IsClosed E₁ := isClosed_hEro hK.isClosed
  have hE₂c : IsClosed E₂ := isClosed_vEro hE₁c
  have hD₁sq : ∀ z ∈ D₁, z.1 ∈ Icc a (a + s) ∧ z.2 ∈ Icc (b - h) ((b - h) + (s + 2 * h)) := by
    rintro z ⟨t, ht, hz⟩
    have := hKsq hz
    simp only [mem_prod, mem_Icc] at this ht ⊢
    exact ⟨this.1, by linarith, by linarith⟩
  have h2h : (0 : ℝ) ≤ 2 * h := by linarith
  -- the four layers
  have ha : volume (D₂ \ D₁) ≤ ENNReal.ofReal (2 * h) * ENNReal.ofReal (s + 2 * h) := by
    refine volume_le_of_hsection (hD₂c.isClosed.measurableSet.diff hD₁c.isClosed.measurableSet)
      (α := b - h) (fun y => ?_) (fun z hz => ?_)
    · have hcv : Convex ℝ {x | (x, y) ∈ D₁} := convex_hsection (convex_vDil hKc) y
      have hsub : {x | (x, y) ∈ D₁} ⊆ Icc a (a + s) := fun x hx => (hD₁sq _ hx).1
      exact volume_dilation_diff_le hcv (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub) hh
    · obtain ⟨t, ht, hz'⟩ := hz.1
      have := (hD₁sq _ hz').2
      simp only [mem_Icc] at this ht ⊢
      constructor <;> linarith
  have hb : volume (D₁ \ K) ≤ ENNReal.ofReal (2 * h) * ENNReal.ofReal s := by
    have hs' : s = (a + s) - a := by ring
    refine volume_le_of_vsection (hD₁c.isClosed.measurableSet.diff hK.isClosed.measurableSet)
      (α := a) (fun x => ?_) (fun z hz => by simpa using (hD₁sq z hz.1).1)
    have hcv : Convex ℝ {y | (x, y) ∈ K} := convex_vsection hKc x
    have hsub : {y | (x, y) ∈ K} ⊆ Icc b (b + s) := fun y hy => (hKsq hy).2
    exact volume_dilation_diff_le hcv (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub) hh
  have hc : volume (K \ E₁) ≤ ENNReal.ofReal (2 * h) * ENNReal.ofReal s := by
    refine volume_le_of_hsection (hK.isClosed.measurableSet.diff hE₁c.measurableSet)
      (α := b) (fun y => ?_) (fun z hz => (hKsq hz.1).2)
    have hcv : Convex ℝ {x | (x, y) ∈ K} := convex_hsection hKc y
    have hsub : {x | (x, y) ∈ K} ⊆ Icc a (a + s) := fun x hx => (hKsq hx).1
    exact volume_diff_erosion_le hcv (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub) hh
  have hd : volume (E₁ \ E₂) ≤ ENNReal.ofReal (2 * h) * ENNReal.ofReal s := by
    refine volume_le_of_vsection (hE₁c.measurableSet.diff hE₂c.measurableSet)
      (α := a) (fun x => ?_) (fun z hz => (hKsq (hE₁K hz.1)).1)
    have hcv : Convex ℝ {y | (x, y) ∈ E₁} := convex_vsection (convex_hEro hKc) x
    have hsub : {y | (x, y) ∈ E₁} ⊆ Icc b (b + s) := fun y hy => (hKsq (hE₁K hy)).2
    exact volume_diff_erosion_le hcv (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub) hh
  have hsub : D₂ \ E₂ ⊆ (D₂ \ D₁) ∪ (D₁ \ K) ∪ (K \ E₁) ∪ (E₁ \ E₂) := by
    rintro z ⟨hz2, hzE⟩
    by_cases h1 : z ∈ D₁
    · by_cases h2 : z ∈ K
      · by_cases h3 : z ∈ E₁
        · exact Or.inr ⟨h3, hzE⟩
        · exact Or.inl (Or.inr ⟨h2, h3⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hz2, h1⟩))
  have hu : volume ((D₂ \ D₁) ∪ (D₁ \ K) ∪ (K \ E₁) ∪ (E₁ \ E₂)) ≤
      volume (D₂ \ D₁) + volume (D₁ \ K) + volume (K \ E₁) + volume (E₁ \ E₂) := by
    refine (measure_union_le _ _).trans ?_
    gcongr
    refine (measure_union_le _ _).trans ?_
    gcongr
    exact measure_union_le _ _
  have hhs : 0 ≤ 2 * h * s := mul_nonneg h2h hs
  calc volume (D₂ \ E₂)
      ≤ volume (D₂ \ D₁) + volume (D₁ \ K) + volume (K \ E₁) + volume (E₁ \ E₂) :=
        (measure_mono hsub).trans hu
    _ ≤ ENNReal.ofReal (2 * h) * ENNReal.ofReal (s + 2 * h) +
          ENNReal.ofReal (2 * h) * ENNReal.ofReal s + ENNReal.ofReal (2 * h) * ENNReal.ofReal s +
          ENNReal.ofReal (2 * h) * ENNReal.ofReal s := by gcongr
    _ = ENNReal.ofReal (2 * h * (4 * s + 2 * h)) := by
        rw [show 2 * h * (4 * s + 2 * h) = 2 * h * (s + 2 * h) + 2 * h * s + 2 * h * s +
          2 * h * s by ring, ENNReal.ofReal_add (by nlinarith) hhs,
          ENNReal.ofReal_add (by nlinarith) hhs, ENNReal.ofReal_add (by nlinarith) hhs,
          ENNReal.ofReal_mul h2h, ENNReal.ofReal_mul h2h]

end DilationErosion

/-! ### Grids, cells and convex hulls of grid points -/

section Grid

/-- The grid `{(a + h i, b + h j) : 0 ≤ i, j ≤ n}`. -/
noncomputable def gridPts (a b h : ℝ) (n : ℕ) : Finset (ℝ × ℝ) :=
  ((Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)).image fun q => (a + h * q.1, b + h * q.2)

/-- The grid has at most `(n + 1)²` points. -/
theorem card_gridPts_le (a b h : ℝ) (n : ℕ) : (gridPts a b h n).card ≤ (n + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc, sub_zero, sq]
  have : ((n : ℤ) + 1).toNat = n + 1 := by omega
  rw [this]

/-- Membership in the grid. -/
theorem mem_gridPts {a b h : ℝ} {n : ℕ} {z : ℝ × ℝ} :
    z ∈ gridPts a b h n ↔ ∃ q : ℤ × ℤ, 0 ≤ q.1 ∧ q.1 ≤ n ∧ 0 ≤ q.2 ∧ q.2 ≤ n ∧
      z = (a + h * q.1, b + h * q.2) := by
  simp only [gridPts, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨q, h1, h2, h3, h4, rfl⟩
  · rintro ⟨q, h1, h2, h3, h4, rfl⟩
    exact ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩

/-- Every `u ∈ [0, n]` lies in a unit cell `[i, i + 1]` with `0 ≤ i ≤ n − 1`. -/
theorem exists_int_cell {u : ℝ} {n : ℕ} (hn : 0 < n) (hu0 : 0 ≤ u) (hun : u ≤ n) :
    ∃ i : ℤ, 0 ≤ i ∧ i + 1 ≤ n ∧ (i : ℝ) ≤ u ∧ u ≤ i + 1 := by
  rcases hun.lt_or_eq with hlt | heq
  · refine ⟨⌊u⌋, Int.floor_nonneg.2 hu0, ?_, Int.floor_le u, (Int.lt_floor_add_one u).le⟩
    have : ⌊u⌋ < (n : ℤ) := Int.floor_lt.2 (by exact_mod_cast hlt)
    omega
  · refine ⟨(n : ℤ) - 1, by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Every point of the square `[a, a + s] × [b, b + s]` lies in the convex hull of those points of
the grid of mesh `s/n` that are within `s/n` of it in each coordinate. -/
theorem mem_convexHull_of_near_grid {a b s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n)
    {z : ℝ × ℝ} (hz : z ∈ Icc a (a + s) ×ˢ Icc b (b + s)) {T : Set (ℝ × ℝ)}
    (hT : ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ n → 0 ≤ q.2 → q.2 ≤ n →
      (∃ t1 ∈ Icc (-(s / n)) (s / n), ∃ t2 ∈ Icc (-(s / n)) (s / n),
        (a + s / n * q.1, b + s / n * q.2) = (z.1 + t1, z.2 + t2)) →
      (a + s / n * q.1, b + s / n * q.2) ∈ T) :
    z ∈ convexHull ℝ T := by
  set h := s / n with hhdef
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := div_pos hs hnr
  have hsn : s = h * n := by rw [hhdef]; field_simp
  simp only [mem_prod, mem_Icc] at hz
  obtain ⟨i, hi0, hin, hi1, hi2⟩ := exists_int_cell (u := (z.1 - a) / h) hn
    (div_nonneg (by linarith) hh.le) ((div_le_iff₀ hh).2 (by nlinarith))
  obtain ⟨j, hj0, hjn, hj1, hj2⟩ := exists_int_cell (u := (z.2 - b) / h) hn
    (div_nonneg (by linarith) hh.le) ((div_le_iff₀ hh).2 (by nlinarith))
  rw [le_div_iff₀ hh] at hi1 hj1
  rw [div_le_iff₀ hh] at hi2 hj2
  set P : Set (ℝ × ℝ) := ({a + h * i, a + h * (i + 1)} : Set ℝ) ×ˢ
    ({b + h * j, b + h * (j + 1)} : Set ℝ) with hP
  have hzP : z ∈ convexHull ℝ P := by
    rw [hP, convexHull_prod, convexHull_pair, convexHull_pair,
      segment_eq_Icc (by nlinarith), segment_eq_Icc (by nlinarith)]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine convexHull_mono (fun w hw => ?_) hzP
  rw [hP, mem_prod, mem_insert_iff, mem_singleton_iff, mem_insert_iff,
    mem_singleton_iff] at hw
  have key : ∀ i' j' : ℤ, 0 ≤ i' → i' ≤ n → 0 ≤ j' → j' ≤ n →
      (a + h * i' - z.1) ∈ Icc (-h) h → (b + h * j' - z.2) ∈ Icc (-h) h →
      (a + h * i', b + h * j') ∈ T := by
    intro i' j' h1 h2 h3 h4 h5 h6
    exact hT (i', j') h1 h2 h3 h4 ⟨_, h5, _, h6, by ext <;> simp⟩
  have hw' : ∃ i' j' : ℤ, 0 ≤ i' ∧ i' ≤ n ∧ 0 ≤ j' ∧ j' ≤ n ∧
      (a + h * i' - z.1) ∈ Icc (-h) h ∧ (b + h * j' - z.2) ∈ Icc (-h) h ∧
      w = (a + h * i', b + h * j') := by
    rcases hw with ⟨hw1 | hw1, hw2 | hw2⟩
    · exact ⟨i, j, hi0, by omega, hj0, by omega, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, Prod.ext hw1 hw2⟩
    · exact ⟨i, j + 1, hi0, by omega, by omega, hjn, ⟨by linarith, by linarith⟩,
        ⟨by push_cast; linarith, by push_cast; linarith⟩, Prod.ext hw1 (by push_cast; exact hw2)⟩
    · exact ⟨i + 1, j, by omega, hin, hj0, by omega,
        ⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by linarith, by linarith⟩,
        Prod.ext (by push_cast; exact hw1) hw2⟩
    · exact ⟨i + 1, j + 1, by omega, hin, by omega, hjn,
        ⟨by push_cast; linarith, by push_cast; linarith⟩,
        ⟨by push_cast; linarith, by push_cast; linarith⟩,
        Prod.ext (by push_cast; exact hw1) (by push_cast; exact hw2)⟩
  obtain ⟨i', j', h1, h2, h3, h4, h5, h6, rfl⟩ := hw'
  exact key i' j' h1 h2 h3 h4 h5 h6

/-- The extreme points of the convex hull of a finite set `F`, as a finset. -/
noncomputable def extremeFinset (F : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) := by
  classical
  exact F.filter (· ∈ (convexHull ℝ (F : Set (ℝ × ℝ))).extremePoints ℝ)

/-- The extreme points of the hull of `F` belong to `F`. -/
theorem extremeFinset_subset (F : Finset (ℝ × ℝ)) : extremeFinset F ⊆ F := by
  classical
  unfold extremeFinset
  exact Finset.filter_subset _ _

/-- The convex hull of a finite set is the convex hull of its extreme points. -/
theorem convexHull_extremeFinset (F : Finset (ℝ × ℝ)) :
    convexHull ℝ (extremeFinset F : Set (ℝ × ℝ)) = convexHull ℝ (F : Set (ℝ × ℝ)) := by
  classical
  refine (convexHull_mono (by exact_mod_cast extremeFinset_subset F)).antisymm ?_
  set H := convexHull ℝ (F : Set (ℝ × ℝ))
  have hcomp : IsCompact H := F.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hext : H.extremePoints ℝ = (extremeFinset F : Set (ℝ × ℝ)) := by
    ext x
    simp only [extremeFinset, Finset.coe_filter, mem_ofPred_eq]
    exact ⟨fun hx => ⟨extremePoints_convexHull_subset hx, hx⟩, fun hx => hx.2⟩
  have hKM := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
  rw [hext] at hKM
  have hcl : IsClosed (convexHull ℝ (extremeFinset F : Set (ℝ × ℝ))) :=
    (extremeFinset F).finite_toSet.isCompact_convexHull (𝕜 := ℝ).isClosed
  rw [← hKM, hcl.closure_eq]

/-- The extreme points of the hull of `F` are in convex position. -/
theorem extremeFinset_subset_extremePoints (F : Finset (ℝ × ℝ)) :
    (extremeFinset F : Set (ℝ × ℝ)) ⊆
      (convexHull ℝ (extremeFinset F : Set (ℝ × ℝ))).extremePoints ℝ := by
  classical
  rw [convexHull_extremeFinset]
  intro x hx
  simp only [extremeFinset, Finset.coe_filter, mem_ofPred_eq] at hx
  exact hx.2

/-- Jarník's bound for the extreme points of the convex hull of grid points:
`#ext ≤ 2 + 2(2t + 1)² + ⌊6n/t⌋`. -/
theorem card_extremeFinset_le {a b h : ℝ} (hh : 0 < h) {n t : ℕ} (ht : 0 < t)
    {F : Finset (ℝ × ℝ)} (hF : F ⊆ gridPts a b h n) :
    (extremeFinset F).card ≤ 2 + 2 * (2 * t + 1) ^ 2 + 6 * n / t := by
  have hJ := card_mul_le_of_subset_extremePoints hh n t ht (extremeFinset F)
    (fun e he => mem_gridPts.1 (hF (extremeFinset_subset F he)))
    (extremeFinset_subset_extremePoints F)
  set k := (extremeFinset F).card
  set B := 2 + 2 * (2 * t + 1) ^ 2
  have hk : k * t ≤ B * t + 6 * n := by
    have : ((k * t : ℕ) : ℤ) ≤ ((B * t + 6 * n : ℕ) : ℤ) := by
      push_cast [B]; nlinarith
    exact_mod_cast this
  have h1 : (k - B) * t ≤ 6 * n := by
    rw [Nat.sub_mul]; omega
  have h2 : k - B ≤ 6 * n / t := (Nat.le_div_iff_mul_le ht).2 h1
  omega

/-- The number of subsets of a finite set of size `N` with at most `M` elements is at most
`(N + 1)^M`. -/
theorem card_filter_powerset_card_le {α : Type*} [DecidableEq α] (G : Finset α) (M : ℕ) :
    (G.powerset.filter fun E => E.card ≤ M).card ≤ (G.card + 1) ^ M := by
  calc (G.powerset.filter fun E => E.card ≤ M).card
      ≤ ((Finset.range (M + 1)).biUnion fun k => G.powersetCard k).card := by
        refine Finset.card_le_card fun E hE => ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hE
        exact Finset.mem_biUnion.2 ⟨E.card, Finset.mem_range.2 (Nat.lt_succ_of_le hE.2),
          Finset.mem_powersetCard.2 ⟨hE.1, rfl⟩⟩
    _ ≤ ∑ k ∈ Finset.range (M + 1), (G.powersetCard k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (M + 1), G.card.choose k := by
        simp only [Finset.card_powersetCard]
    _ ≤ ∑ k ∈ Finset.range (M + 1), G.card ^ k * 1 ^ (M - k) * M.choose k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [one_pow, mul_one]
        have h1 : 1 ≤ M.choose k :=
          Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        calc G.card.choose k ≤ G.card ^ k := Nat.choose_le_pow _ _
          _ ≤ G.card ^ k * M.choose k := Nat.le_mul_of_pos_right _ h1
    _ = (G.card + 1) ^ M := (add_pow _ _ _).symm

end Grid

/-! ### Brackets for convex sets -/

section Brackets

/-- **Brackets for convex subsets of a square** (§2.7.4; a form of Corollary 2.7.13, p. 243,
for `d = 2`). Let `X ⊆ [a, a + s] × [b, b + s]` be measurable and `Q` a finite measure with
`Q(X ∩ A) ≤ c λ(A)` for measurable `A` (for instance `Q` with a density bounded by `c` on `X`).
For integers `n, t ≥ 1`, the class `{1_{C ∩ X} : C ⊆ ℝ² closed and convex}` has
`N_[](η, ·, L_p(Q)) ≤ ((n + 1)² + 1)^{2M}`, `M = 2 + 2(2t + 1)² + ⌊6n/t⌋`, for every `η` with
`(12 c s²/n)^{1/p} < η`, `0 < p < ∞`.

The brackets are `[1_{X ∩ conv(K ∩ G)}, 1_{X ∩ conv(K' ∩ G)}]` with `K = C ∩ [a, a + s] ×
[b, b + s]`, `G` the grid of mesh `s/n` and `K'` the axis-parallel `s/n`-dilation of `K`;
their number is controlled by Jarník's bound on lattice points in convex position
(`card_mul_le_of_subset_extremePoints`) and their size by the area of the boundary layer
(`volume_hDil_vDil_diff_vEro_hEro_le`). Heuristically, `t ≍ n^{1/3}` gives
`log N_[](η) ≲ n^{2/3} log n` at `η ≍ n^{−1/p}`; only `p = 2` is stated as a theorem
(`log_l2BracketingNumber_convexInter_le`). The book's Corollary 2.7.13 (from Bronštein's
Lemma 2.7.12) has `log N_[](ε) ≲ ε^{−p/2}`; this weaker bound is proved without Lemma 2.7.12 and
suffices for the Donsker property in the plane (`p = 2`). The form `ε^{−1} log(1/ε)` for
`d = p = 2` is `lpBracketingNumber_convexBodies_le` (`Bracketing/BronsteinEntropy.lean`). -/
theorem lpBracketingNumber_convexInter_le {Q : Measure (ℝ × ℝ)} [IsFiniteMeasure Q]
    {X : Set (ℝ × ℝ)} (hX : MeasurableSet X) {a b s : ℝ} (hs : 0 < s)
    (hXsq : X ⊆ Icc a (a + s) ×ˢ Icc b (b + s)) {c : ℝ≥0∞}
    (hQ : ∀ A, MeasurableSet A → Q (X ∩ A) ≤ c * volume A) {n t : ℕ} (hn : 0 < n)
    (ht : 0 < t) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {η : ℝ≥0∞}
    (hη : (c * ENNReal.ofReal (12 * s ^ 2 / n)) ^ (1 / p.toReal) < η) :
    lpBracketingNumber Q p η ((fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) ''
        {C | IsClosed C ∧ Convex ℝ C}) ≤
      (((n + 1) ^ 2 + 1) ^ (2 + 2 * (2 * t + 1) ^ 2 + 6 * n / t)) ^ 2 := by
  classical
  set h := s / n with hhdef
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := div_pos hs hnr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhs : h ≤ s := div_le_self hs.le hn1
  set Sq := Icc a (a + s) ×ˢ Icc b (b + s) with hSq
  have hSqc : IsCompact Sq := isCompact_Icc.prod isCompact_Icc
  set G := gridPts a b h n with hG
  set M := 2 + 2 * (2 * t + 1) ^ 2 + 6 * n / t with hM
  set A := G.powerset.filter fun E => E.card ≤ M with hA
  set Φ := (A ×ˢ A).filter fun e : Finset (ℝ × ℝ) × Finset (ℝ × ℝ) =>
    convexHull ℝ (e.1 : Set (ℝ × ℝ)) ⊆ convexHull ℝ (e.2 : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ (e.2 : Set (ℝ × ℝ)) \ convexHull ℝ (e.1 : Set (ℝ × ℝ))) ≤
        ENNReal.ofReal (12 * s ^ 2 / n) with hΦ
  have hcardΦ : Φ.card ≤ (((n + 1) ^ 2 + 1) ^ M) ^ 2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, ← sq]
    refine Nat.pow_le_pow_left ((card_filter_powerset_card_le G M).trans ?_) 2
    exact Nat.pow_le_pow_left (by linarith [card_gridPts_le a b h n]) M
  have hhull : ∀ E : Finset (ℝ × ℝ), MeasurableSet (convexHull ℝ (E : Set (ℝ × ℝ))) :=
    fun E => E.finite_toSet.isCompact_convexHull (𝕜 := ℝ).isClosed.measurableSet
  have hmem : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → MemLp (S.indicator (1 : ℝ × ℝ → ℝ)) p Q :=
    fun hS => MemLp.of_bound ((measurable_const.indicator hS).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun z => by
        simp only [Set.indicator, Pi.one_apply]
        split_ifs <;> simp)
  have hind : ∀ {S T : Set (ℝ × ℝ)}, S ⊆ T → S.indicator (1 : ℝ × ℝ → ℝ) ≤ T.indicator 1 :=
    fun hST z => Set.indicator_le_indicator_of_subset hST (fun _ => zero_le_one) z
  refine (lpBracketingNumber_le_of_family Φ
    (l := fun e => (X ∩ convexHull ℝ (e.1 : Set (ℝ × ℝ))).indicator 1)
    (u := fun e => (X ∩ convexHull ℝ (e.2 : Set (ℝ × ℝ))).indicator 1)
    (fun e _ => ⟨measurable_const.indicator (hX.inter (hhull _)),
      measurable_const.indicator (hX.inter (hhull _)), (hmem (hX.inter (hhull _))).eLpNorm_lt_top,
      (hmem (hX.inter (hhull _))).eLpNorm_lt_top⟩)
    (fun e he => hind (inter_subset_inter_right _ (Finset.mem_filter.1 he).2.1))
    (fun e he => ?_) ?_).trans (by exact_mod_cast hcardΦ)
  · -- the bracket sizes
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 he).2
    have hsub : X ∩ convexHull ℝ (e.1 : Set (ℝ × ℝ)) ⊆ X ∩ convexHull ℝ (e.2 : Set (ℝ × ℝ)) :=
      inter_subset_inter_right _ h1
    have heq : (X ∩ convexHull ℝ (e.2 : Set (ℝ × ℝ))).indicator (1 : ℝ × ℝ → ℝ) -
        (X ∩ convexHull ℝ (e.1 : Set (ℝ × ℝ))).indicator 1 =
        ((X ∩ convexHull ℝ (e.2 : Set (ℝ × ℝ))) \ (X ∩ convexHull ℝ (e.1 : Set (ℝ × ℝ)))).indicator
          (fun _ => (1 : ℝ)) := (Set.indicator_sdiff hsub _).symm
    rw [heq, eLpNorm_indicator_const ((hX.inter (hhull _)).diff
      (hX.inter (hhull _))).nullMeasurableSet hp0 hptop, eNorm_one, one_mul]
    refine lt_of_le_of_lt ?_ hη
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hdiff : (X ∩ convexHull ℝ (e.2 : Set (ℝ × ℝ))) \ (X ∩ convexHull ℝ (e.1 : Set (ℝ × ℝ))) =
        X ∩ (convexHull ℝ (e.2 : Set (ℝ × ℝ)) \ convexHull ℝ (e.1 : Set (ℝ × ℝ))) := by
      ext z; simp only [mem_sdiff, mem_inter_iff]; tauto
    rw [hdiff]
    exact (hQ _ ((hhull _).diff (hhull _))).trans (by gcongr)
  · -- every set is bracketed
    rintro _ ⟨C, ⟨hCc, hCv⟩, rfl⟩
    set K := C ∩ Sq with hK
    have hKc : IsCompact K := hSqc.inter_left hCc
    have hKv : Convex ℝ K := hCv.inter ((convex_Icc _ _).prod (convex_Icc _ _))
    have hKsq : K ⊆ Sq := inter_subset_right
    set D := hDil h (vDil h K) with hD
    have hDv : Convex ℝ D := convex_hDil (convex_vDil hKv)
    set F1 := G.filter (· ∈ K) with hF1
    set F2 := G.filter (· ∈ D) with hF2
    have hF1K : convexHull ℝ (F1 : Set (ℝ × ℝ)) ⊆ K :=
      convexHull_min (fun z hz => (Finset.mem_filter.1 hz).2) hKv
    have hF2D : convexHull ℝ (F2 : Set (ℝ × ℝ)) ⊆ D :=
      convexHull_min (fun z hz => (Finset.mem_filter.1 hz).2) hDv
    have hgrid : ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ n → 0 ≤ q.2 → q.2 ≤ n →
        (a + s / n * q.1, b + s / n * q.2) ∈ G := fun q h1 h2 h3 h4 =>
      mem_gridPts.2 ⟨q, h1, h2, h3, h4, rfl⟩
    -- the outer hull contains `K`
    have hKF2 : K ⊆ convexHull ℝ (F2 : Set (ℝ × ℝ)) := by
      intro z hz
      refine mem_convexHull_of_near_grid hs hn (hKsq hz) fun q h1 h2 h3 h4 ⟨t1, ht1, t2, ht2, he⟩ =>
        ?_
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hgrid q h1 h2 h3 h4, ?_⟩)
      rw [he]
      exact ⟨t1, ht1, t2, ht2, by simpa using hz⟩
    -- the inner hull contains the eroded set
    have hEF1 : vEro h (hEro h K) ∩ Sq ⊆ convexHull ℝ (F1 : Set (ℝ × ℝ)) := by
      rintro z ⟨hzE, hzS⟩
      refine mem_convexHull_of_near_grid hs hn hzS fun q h1 h2 h3 h4 ⟨t1, ht1, t2, ht2, he⟩ =>
        ?_
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hgrid q h1 h2 h3 h4, ?_⟩)
      rw [he]
      exact hzE t2 ht2 t1 ht1
    have hF1sub : F1 ⊆ G := Finset.filter_subset _ _
    have hF2sub : F2 ⊆ G := Finset.filter_subset _ _
    refine ⟨(extremeFinset F1, extremeFinset F2), Finset.mem_filter.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          ((extremeFinset_subset F1).trans hF1sub), card_extremeFinset_le hh ht hF1sub⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          ((extremeFinset_subset F2).trans hF2sub), card_extremeFinset_le hh ht hF2sub⟩
    · simp only [convexHull_extremeFinset]
      exact hF1K.trans hKF2
    · simp only [convexHull_extremeFinset]
      have hsub2 : convexHull ℝ (F2 : Set (ℝ × ℝ)) \ convexHull ℝ (F1 : Set (ℝ × ℝ)) ⊆
          D \ vEro h (hEro h K) := by
        rintro z ⟨hz2, hz1⟩
        refine ⟨hF2D hz2, fun hzE => hz1 (hEF1 ⟨hzE, ?_⟩)⟩
        exact hKsq ((vEro_subset hh.le).trans (hEro_subset hh.le) hzE)
      refine (measure_mono hsub2).trans ((volume_hDil_vDil_diff_vEro_hEro_le hKc hKv hs.le
        hKsq hh.le).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [hhdef, le_div_iff₀ hnr]
      have : s / n * n = s := by field_simp
      nlinarith [div_nonneg hs.le hnr.le]
    · simp only [convexHull_extremeFinset]
      exact hind fun z hz => ⟨(inter_subset_left : K ⊆ C) (hF1K hz.2), hz.1⟩
    · simp only [convexHull_extremeFinset]
      exact hind fun z hz => ⟨hz.2, hKF2 ⟨hz.1, hXsq hz.2⟩⟩

end Brackets

/-! ### The entropy bound and the bracketing integral -/

section Entropy

/-- `∫₀^θ ε^{-5/6} dε = 6 θ^{1/6}`. -/
theorem lintegral_Ioc_rpow_neg_five_sixths {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ε in Ioc (0 : ℝ) θ, ENNReal.ofReal (ε ^ (-(5 / 6 : ℝ))) =
      ENNReal.ofReal (6 * θ ^ (1 / 6 : ℝ)) := by
  have hint : IntegrableOn (fun ε : ℝ => ε ^ (-(5 / 6 : ℝ))) (Ioc 0 θ) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := θ) (by norm_num)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
          using Real.rpow_nonneg hε.1.le _),
    ← intervalIntegral.integral_of_le hθ, integral_rpow (Or.inl (by norm_num))]
  congr 1
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- **Bracketing entropy of convex sets in a square** (§2.7.4; Corollary 2.7.13 for `d = 2`,
`r = 2`, in a weaker form). Let `X ⊆ [a, a + s] × [b, b + s]` be measurable and `Q` a finite
measure with `Q(X ∩ A) ≤ κ λ(A)` for measurable `A`, and let `κ s² ≤ r²`. Then for
`0 < ε ≤ r` the class `{1_{C ∩ X} : C ⊆ ℝ² closed and convex}` has a finite bracketing number
with `log N_[](ε, ·, L₂(Q)) ≤ 326144 (r/ε)^{5/3}`.

The book's Corollary 2.7.13 gives the exponent `(d − 1)r/2 = 1` in place of `5/3`, through
Bronštein's entropy bound for the Hausdorff metric (Lemma 2.7.12, which the book cites and does
not prove). Here the brackets are built directly from lattice polygons
(`lpBracketingNumber_convexInter_le`); any exponent below `2` gives a finite bracketing
integral. Constants are the library's. -/
theorem log_l2BracketingNumber_convexInter_le {Q : Measure (ℝ × ℝ)} [IsFiniteMeasure Q]
    {X : Set (ℝ × ℝ)} (hX : MeasurableSet X) {a b s : ℝ} (hs : 0 < s)
    (hXsq : X ⊆ Icc a (a + s) ×ˢ Icc b (b + s)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hQ : ∀ A, MeasurableSet A → Q (X ∩ A) ≤ ENNReal.ofReal κ * volume A) {r : ℝ}
    (hr : κ * s ^ 2 ≤ r ^ 2) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    l2BracketingNumber Q (ENNReal.ofReal ε) ((fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) ''
        {C | IsClosed C ∧ Convex ℝ C}) ≠ ⊤ ∧
      Real.log (l2BracketingNumber Q (ENNReal.ofReal ε)
        ((fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) ''
          {C | IsClosed C ∧ Convex ℝ C})).toNat ≤ 326144 * (r / ε) ^ (5 / 3 : ℝ) := by
  set 𝒞 := (fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) '' {C | IsClosed C ∧ Convex ℝ C}
  have hr0 : 0 < r := hε.trans_le hεr
  set y := r / ε with hy
  have hy1 : 1 ≤ y := (one_le_div hε).2 hεr
  set x := y ^ (1 / 3 : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hy1 (by norm_num)
  have hx6 : x ^ 6 = y ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hx5 : x ^ 5 = y ^ (5 / 3 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  set m := ⌈x ^ 2⌉₊ with hm
  have hmx : x ^ 2 ≤ m := Nat.le_ceil _
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := by nlinarith
    exact_mod_cast this
  have hm0 : 0 < m := hm1
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmx2 : (m : ℝ) ≤ 2 * x ^ 2 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ x ^ 2)
    rw [← hm] at this; nlinarith
  set n := 13 * m ^ 3 with hn
  have hn0 : 0 < n := by positivity
  have hnr : (n : ℝ) = 13 * (m : ℝ) ^ 3 := by rw [hn]; push_cast; ring
  -- the bracket size condition
  have hη : (ENNReal.ofReal κ * ENNReal.ofReal (12 * s ^ 2 / n)) ^ (1 / (2 : ℝ≥0∞).toReal) <
      ENNReal.ofReal ε := by
    have hz0 : 0 ≤ κ * (12 * s ^ 2 / n) := by positivity
    rw [← ENNReal.ofReal_mul hκ, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg hz0 (by norm_num)]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' hε]
    have hm3 : y ^ 2 ≤ (m : ℝ) ^ 3 := by
      rw [← hx6]
      have : (x ^ 2) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hmx 3
      calc x ^ 6 = (x ^ 2) ^ 3 := by ring
        _ ≤ _ := this
    have hy2 : y ^ 2 * ε ^ 2 = r ^ 2 := by rw [hy]; field_simp
    rw [hnr, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε, sq_nonneg y]
  have hN := lpBracketingNumber_convexInter_le hX hs hXsq hQ hn0 hm0 (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hη
  rw [← l2BracketingNumber_eq_lpBracketingNumber] at hN
  set B := (((n + 1) ^ 2 + 1) ^ (2 + 2 * (2 * m + 1) ^ 2 + 6 * n / m)) ^ 2 with hB
  have hne : l2BracketingNumber Q (ENNReal.ofReal ε) 𝒞 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hN
  refine ⟨hne, ?_⟩
  have hN' : l2BracketingNumber Q (ENNReal.ofReal ε) 𝒞 ≤ (B : ℕ∞) := by
    rw [hB]; push_cast; exact hN
  have hnat : (l2BracketingNumber Q (ENNReal.ofReal ε) 𝒞).toNat ≤ B := by
    have := ENat.toNat_le_toNat hN' (by simp)
    rwa [ENat.toNat_natCast] at this
  -- arithmetic bounds
  have hM : 2 + 2 * (2 * m + 1) ^ 2 + 6 * n / m ≤ 98 * m ^ 2 := by
    have h1 : 6 * n / m ≤ 78 * m ^ 2 := Nat.div_le_of_le_mul (by rw [hn]; ring_nf; rfl)
    nlinarith
  have hbase : (n + 1) ^ 2 + 1 ≤ 197 * m ^ 6 := by
    have : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm0
    rw [hn]; nlinarith
  have hlogB : Real.log B ≤ 2 * (98 * m ^ 2) * Real.log (197 * m ^ 6) := by
    rw [hB]; push_cast
    rw [Real.log_pow, Real.log_pow]
    have h1 : Real.log (((n : ℝ) + 1) ^ 2 + 1) ≤ Real.log (197 * (m : ℝ) ^ 6) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hbase)
    have h2 : ((2 + 2 * (2 * m + 1) ^ 2 + 6 * n / m : ℕ) : ℝ) ≤ 98 * (m : ℝ) ^ 2 := by
      exact_mod_cast hM
    have h3 : 0 ≤ Real.log (((n : ℝ) + 1) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
    have h4 : 0 ≤ Real.log (197 * (m : ℝ) ^ 6) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hmr
      linarith)
    push_cast at h2
    calc (2 : ℝ) * (((2 + 2 * (2 * m + 1) ^ 2 + 6 * n / m : ℕ) : ℝ) *
          Real.log (((n : ℝ) + 1) ^ 2 + 1))
        ≤ 2 * ((98 * (m : ℝ) ^ 2) * Real.log (197 * (m : ℝ) ^ 6)) := by
          push_cast
          gcongr
      _ = _ := by ring
  have hsqrtm : Real.sqrt m ≤ 2 * x := by
    rw [show 2 * x = Real.sqrt ((2 * x) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrtm1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.2 hmr
  have hlog197 : Real.log (197 * (m : ℝ) ^ 6) ≤ 208 * Real.sqrt m := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 197 ≤ 196 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 197); linarith
    have h2 : Real.log m ≤ 2 * Real.sqrt m := by
      have := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ m) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at this; linarith
    push_cast; nlinarith
  have hlogN : Real.log (l2BracketingNumber Q (ENNReal.ofReal ε) 𝒞).toNat ≤ Real.log B := by
    rcases Nat.eq_zero_or_pos (l2BracketingNumber Q (ENNReal.ofReal ε) 𝒞).toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)
  have hm2 : (m : ℝ) ^ 2 ≤ 4 * x ^ 4 := by nlinarith
  calc Real.log (l2BracketingNumber Q (ENNReal.ofReal ε) 𝒞).toNat
      ≤ 2 * (98 * m ^ 2) * (208 * Real.sqrt m) :=
        hlogN.trans (hlogB.trans (by gcongr))
    _ ≤ 2 * (98 * (4 * x ^ 4)) * (208 * (2 * x)) := by gcongr
    _ = 326144 * x ^ 5 := by ring
    _ = 326144 * y ^ (5 / 3 : ℝ) := by rw [hx5]

/-- **The bracketing integral of convex sets in a square.** In the setting of
`log_l2BracketingNumber_convexInter_le`, for every `r > 0` with `κ s² ≤ r²`,
`J̃_[](r, {1_{C ∩ X} : C closed convex}, L₂(Q)) ≤ 3433 r`. -/
theorem l2BracketingIntegral_convexInter_le {Q : Measure (ℝ × ℝ)} [IsFiniteMeasure Q]
    {X : Set (ℝ × ℝ)} (hX : MeasurableSet X) {a b s : ℝ} (hs : 0 < s)
    (hXsq : X ⊆ Icc a (a + s) ×ˢ Icc b (b + s)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hQ : ∀ A, MeasurableSet A → Q (X ∩ A) ≤ ENNReal.ofReal κ * volume A) {r : ℝ}
    (hr0 : 0 < r) (hr : κ * s ^ 2 ≤ r ^ 2) :
    l2BracketingIntegral Q r ((fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) ''
        {C | IsClosed C ∧ Convex ℝ C}) ≤ ENNReal.ofReal (3433 * r) := by
  set 𝒞 := (fun C => (C ∩ X).indicator (1 : ℝ × ℝ → ℝ)) '' {C | IsClosed C ∧ Convex ℝ C}
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) r,
      entropyIntegrand (bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) 𝒞)
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal (572 * r ^ (5 / 6 : ℝ)) *
          ENNReal.ofReal (ε ^ (-(5 / 6 : ℝ))) := by
    rintro ε ⟨hε, hεr⟩
    obtain ⟨hne, hlog⟩ := log_l2BracketingNumber_convexInter_le hX hs hXsq hκ hQ hr hε hεr
    have hne' : bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) 𝒞 ≠ ⊤ :=
      hne
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num)
      (by positivity)]
    simp only [entropyIntegrand, hne', ite_false]
    refine ENNReal.ofReal_le_ofReal ?_
    set w := (r / ε) ^ (5 / 6 : ℝ) with hw
    have hw0 : 0 ≤ w := by positivity
    have hw2 : w ^ 2 = (r / ε) ^ (5 / 3 : ℝ) := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hwr : w = r ^ (5 / 6 : ℝ) * ε ^ (-(5 / 6 : ℝ)) := by
      rw [hw, Real.div_rpow hr0.le hε.le, Real.rpow_neg hε.le, div_eq_mul_inv]
    have hlog' : Real.log ((l2BracketingNumber Q (ENNReal.ofReal ε) 𝒞).toNat : ℝ) ≤
        326144 * w ^ 2 := by rw [hw2]; exact hlog
    have hT : 1 + Real.log ((bracketingNumber (L2Admissible Q) (l2BracketSize Q)
        (ENNReal.ofReal ε) 𝒞).toNat : ℝ) ≤ (1 + 572 * w) ^ 2 := by
      have : Real.log ((bracketingNumber (L2Admissible Q) (l2BracketSize Q)
          (ENNReal.ofReal ε) 𝒞).toNat : ℝ) ≤ 326144 * w ^ 2 := hlog'
      nlinarith
    calc Real.sqrt (1 + Real.log ((bracketingNumber (L2Admissible Q) (l2BracketSize Q)
          (ENNReal.ofReal ε) 𝒞).toNat : ℝ))
        ≤ Real.sqrt ((1 + 572 * w) ^ 2) := Real.sqrt_le_sqrt hT
      _ = 1 + 572 * w := Real.sqrt_sq (by positivity)
      _ = 1 + 572 * r ^ (5 / 6 : ℝ) * ε ^ (-(5 / 6 : ℝ)) := by rw [hwr]; ring
  have hmeas : Measurable fun ε : ℝ => ENNReal.ofReal (ε ^ (-(5 / 6 : ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  unfold l2BracketingIntegral bracketingIntegral
  calc ∫⁻ ε in Ioc 0 r, entropyIntegrand
        (bracketingNumber (L2Admissible Q) (l2BracketSize Q) (ENNReal.ofReal ε) 𝒞)
      ≤ ∫⁻ ε in Ioc 0 r, (ENNReal.ofReal 1 +
          ENNReal.ofReal (572 * r ^ (5 / 6 : ℝ)) * ENNReal.ofReal (ε ^ (-(5 / 6 : ℝ)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal 1 * ENNReal.ofReal r +
          ENNReal.ofReal (572 * r ^ (5 / 6 : ℝ)) * ENNReal.ofReal (6 * r ^ (1 / 6 : ℝ)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ hmeas, lintegral_Ioc_rpow_neg_five_sixths hr0.le]
    _ = ENNReal.ofReal (3433 * r) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have : r ^ (5 / 6 : ℝ) * r ^ (1 / 6 : ℝ) = r := by
          rw [← Real.rpow_add hr0]; norm_num
        linear_combination 3432 * this

end Entropy

end EmpiricalProcess
