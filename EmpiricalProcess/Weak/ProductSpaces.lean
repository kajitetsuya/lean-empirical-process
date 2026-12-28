/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.WeakConvergence
import EmpiricalProcess.Weak.ExtendedContinuousMapping
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# Product spaces

van der Vaart and Wellner (2023), §1.4, pp. 29–32.

## Main declarations

* `prod_measurableSpace_eq_borel`: **Lemma 1.4.1** (p. 29).
* `ext_of_integral_mul_bcf`: **Lemma 1.4.2** (p. 29), in Mathlib's form.
* `asymptoticallyTight_prod_iff`: **Lemma 1.4.3** (p. 30).
* `AsymptoticallyMeasurable.fst_snd`: Lemma 1.4.4, the easy half (p. 30).
* `WeakConv.restrict_finset`: Theorem 1.4.8, the easy half (p. 32).
* `weakConv_of_dist_le`: a perturbation lemma (the library's own).
* `WeakConv.prodMk_const`: **Example 1.4.7** (Slutsky's lemma, p. 31);
  `WeakConv.add_const`, `WeakConv.smul_const` (its consequences, p. 32). These are the forms
  with `Yα ⇝ δ_c`; they are derived from the forms with `Yα →P* c` in
  `EmpiricalProcess.Weak.ExtendedContinuousMapping` (`tendsto_outerExp_prod_const`,
  `weakConv_add_const`, `weakConv_smul_const`) through Lemma 1.10.2 (iii) (`weakConv_dirac_iff`).

## Conventions and deviations

* `D × E` carries Mathlib's product metric `max(d, e)` (the first metric on p. 29) and Mathlib's
  product σ-field. The portmanteau results need `OpensMeasurableSpace (D × E)`: the product
  σ-field contains the open sets of the product topology, which holds as soon as one factor is
  second countable (Mathlib's `Prod.opensMeasurableSpace`); it is the hypothesis this file uses
  in place of the book's Borel σ-field on `D × E`.
* Slutsky's lemma (Example 1.4.7) is not proved through Prohorov's theorem and Lemma 1.4.2 as in
  the book: the core `tendsto_outerExp_prod_const`
  (`EmpiricalProcess.Weak.ExtendedContinuousMapping`) uses Lemma 1.10.2 (i). It needs no
  separability of the limit `X` (the book assumes `X` separable), only the σ-field condition above.
* `Yα ⇝ c` is `WeakConv μ Y l (Measure.dirac c)`.

## Formalized elsewhere

Lemma 1.4.4 (converse half) is `AsymptoticallyMeasurable.prod` in
`EmpiricalProcess.Weak.ProductMeasurability`; Corollary 1.4.5 and Example 1.4.6 are in
`EmpiricalProcess.Weak.ProductConvergence`, under stronger hypotheses than the book's (tight
limits, all bounded continuous `f`, `g`).

## Not formalized

Corollary 1.4.5 and Example 1.4.6 in the book's generality
(separable limits, nonnegative Lipschitz `f`, `g`); the quotient `Xα / Yα ⇝ X / c` of p. 32.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-- **Lemma 1.4.1** (p. 29): if `D` and `E` are separable, the product of the Borel σ-fields
is the Borel σ-field of the product topology. Mathlib's version needs only one factor to be
second countable (for metric spaces: separable). -/
theorem prod_measurableSpace_eq_borel (D E : Type*) [TopologicalSpace D] [MeasurableSpace D]
    [BorelSpace D] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopologyEither D E] :
    (inferInstance : MeasurableSpace (D × E)) = borel (D × E) :=
  BorelSpace.measurable_eq

/-- **Lemma 1.4.2** (p. 29), in Mathlib's form: a finite measure on `D × E` (product σ-field)
is determined by the integrals `∫ f(x) g(y) dL(x, y)` for bounded continuous `f`, `g`. The book
states this for separable Borel probability measures and nonnegative Lipschitz `f`, `g`; the
reduction from bounded continuous to Lipschitz functions is not formalized. Mathlib's statement
is for the product σ-field, so it matches the book only when that equals the Borel σ-field of
`D × E` (for instance when `D` or `E` is separable, Lemma 1.4.1). -/
theorem ext_of_integral_mul_bcf {D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [BorelSpace D] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {L₁ L₂ : Measure (D × E)} [IsFiniteMeasure L₁] [IsFiniteMeasure L₂]
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ),
      ∫ p, f p.1 * g p.2 ∂L₁ = ∫ p, f p.1 * g p.2 ∂L₂) :
    L₁ = L₂ :=
  Measure.ext_of_integral_mul_boundedContinuousFunction h

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} {l : Filter ι}

/-- **Lemma 1.4.3** (p. 30): nets `Xα` in `D` and `Yα` in `E` are both asymptotically tight if
and only if `(Xα, Yα)` is asymptotically tight in `D × E`. -/
theorem asymptoticallyTight_prod_iff {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E]
    {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E} :
    (AsymptoticallyTight μ X l ∧ AsymptoticallyTight μ Y l) ↔
      AsymptoticallyTight μ (fun i ω => (X i ω, Y i ω)) l := by
  constructor
  · rintro ⟨hX, hY⟩ ε hε
    obtain ⟨K₁, hK₁, h₁⟩ := hX (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂, h₂⟩ := hY (ε / 2) (half_pos hε)
    refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, fun δ hδ => ?_⟩
    have hsub : ∀ i, μ i {ω | (X i ω, Y i ω) ∉ thickening δ (K₁ ×ˢ K₂)} ≤
        μ i {ω | X i ω ∉ thickening δ K₁} + μ i {ω | Y i ω ∉ thickening δ K₂} := by
      intro i
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
      obtain ⟨⟨a, ha, hda⟩, ⟨b, hb, hdb⟩⟩ :=
        And.intro (mem_thickening_iff.1 hc.1) (mem_thickening_iff.1 hc.2)
      exact hω (mem_thickening_iff.2 ⟨(a, b), ⟨ha, hb⟩, by
        rw [Prod.dist_eq]; exact max_lt hda hdb⟩)
    calc limsup (fun i => μ i {ω | (X i ω, Y i ω) ∉ thickening δ (K₁ ×ˢ K₂)}) l
        ≤ limsup (fun i => μ i {ω | X i ω ∉ thickening δ K₁} +
            μ i {ω | Y i ω ∉ thickening δ K₂}) l := limsup_mono_ennreal hsub
      _ ≤ limsup (fun i => μ i {ω | X i ω ∉ thickening δ K₁}) l +
            limsup (fun i => μ i {ω | Y i ω ∉ thickening δ K₂}) l := limsup_add_le_ennreal _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (h₁ δ hδ) (h₂ δ hδ)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · intro h
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨K, hK, hKX⟩ := h ε hε
      refine ⟨Prod.fst '' K, hK.image continuous_fst, fun δ hδ => ?_⟩
      refine (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans (hKX δ hδ)
      intro h'
      obtain ⟨p, hp, hd⟩ := mem_thickening_iff.1 h'
      exact hω (mem_thickening_iff.2 ⟨p.1, mem_image_of_mem _ hp,
        (le_max_left (dist (X i ω) p.1) (dist (Y i ω) p.2)).trans_lt
          (by simpa [Prod.dist_eq] using hd)⟩)
    · obtain ⟨K, hK, hKX⟩ := h ε hε
      refine ⟨Prod.snd '' K, hK.image continuous_snd, fun δ hδ => ?_⟩
      refine (limsup_mono_ennreal fun i => measure_mono fun ω hω => ?_).trans (hKX δ hδ)
      intro h'
      obtain ⟨p, hp, hd⟩ := mem_thickening_iff.1 h'
      exact hω (mem_thickening_iff.2 ⟨p.2, mem_image_of_mem _ hp,
        (le_max_right (dist (X i ω) p.1) (dist (Y i ω) p.2)).trans_lt
          (by simpa [Prod.dist_eq] using hd)⟩)

/-- **Lemma 1.4.4, joint ⇒ marginals** (p. 30; "trivially", via Problem 1.3.7): if
`(Xα, Yα)` is asymptotically measurable, so are `Xα` and `Yα`. The converse (under asymptotic
tightness) is `AsymptoticallyMeasurable.prod` in `EmpiricalProcess.Weak.ProductMeasurability`. -/
theorem AsymptoticallyMeasurable.fst_snd {D E : Type*} [TopologicalSpace D]
    [TopologicalSpace E] {X : ∀ i, Ω i → D} {Y : ∀ i, Ω i → E}
    (h : AsymptoticallyMeasurable μ (fun i ω => (X i ω, Y i ω)) l) :
    AsymptoticallyMeasurable μ X l ∧ AsymptoticallyMeasurable μ Y l :=
  ⟨h.comp_continuous (g := Prod.fst) continuous_fst,
    h.comp_continuous (g := Prod.snd) continuous_snd⟩

/-- **Theorem 1.4.8, "⇒"** (p. 32, by the continuous mapping theorem): weak convergence in a
countable product `Π k, D k` implies weak convergence of every finite set of coordinates, here
the restriction to any finite set `s` of indices. The converse, for separable coordinate
spaces, is `weakConv_pi_of_forall_finset` in `EmpiricalProcess.Weak.WeakConvThroughMaps`. -/
theorem WeakConv.restrict_finset {D : ℕ → Type*} [∀ k, TopologicalSpace (D k)]
    [MeasurableSpace (∀ k, D k)] [BorelSpace (∀ k, D k)] (s : Finset ℕ)
    [MeasurableSpace (∀ k : s, D k)] [BorelSpace (∀ k : s, D k)] [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → ∀ k, D k} {L : Measure (∀ k, D k)} (h : WeakConv μ X l L) :
    WeakConv μ (fun i ω (k : s) => X i ω k) l (L.map fun x (k : s) => x k) :=
  h.map (g := fun x (k : s) => x k) (continuous_pi fun _ => continuous_apply _)

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- `E_*(S − T) ≥ E_* S − E* T` for bounded `S`, `T`. -/
theorem innerExp_sub_ge {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {S T : Ω' → ℝ} (hS : IsBoundedMap S) (hT : IsBoundedMap T) :
    innerExp ν S - outerExp ν T ≤ innerExp ν fun ω => S ω - T ω := by
  have h := outerExp_add_le (μ := ν) hS.neg hT
  have e : (fun ω => -(S ω - T ω)) = fun ω => -S ω + T ω := by funext ω; ring
  rw [innerExp, innerExp, e]
  linarith

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- If `Xα ⇝ L` then also `E_* f(Xα) → ∫ f dL` for bounded continuous `f`. -/
theorem WeakConv.tendsto_innerExp {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {X : ∀ i, Ω i → D} {L : Measure D} (h : WeakConv μ X l L) (f : D →ᵇ ℝ) :
    Tendsto (fun i => innerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)) := by
  have := (h (-f)).neg
  simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg, neg_neg] at this
  exact this.congr fun i => by simp [innerExp]

/-- **A perturbation lemma** (the library's own; a direct route to Slutsky's lemma, Example 1.4.7,
p. 31, which this library derives instead from `tendsto_outerExp_prod_const`): if `Xα ⇝ L` in
`D`, `φ : D → P` is continuous and measurable, and `Zα` lies within `Rα` of `φ(Xα)`, where the
real maps `Rα ⇝ 0`, then `Zα ⇝ L ∘ φ⁻¹`. The proof checks part (vii) of the portmanteau
theorem: for `K`-Lipschitz `f`, `f(Zα) ≥ f(φ(Xα)) − (K |Rα| ∧ 2‖f‖)`. -/
theorem weakConv_of_dist_le {D P : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [PseudoMetricSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] (hX : WeakConv μ X l L)
    {φ : D → P} (hφ : Continuous φ) (hφm : Measurable φ)
    {Z : ∀ i, Ω i → P} {R : ∀ i, Ω i → ℝ} (hR : WeakConv μ R l (Measure.dirac 0))
    (hZ : ∀ i ω, dist (Z i ω) (φ (X i ω)) ≤ R i ω) :
    WeakConv μ Z l (L.map φ) := by
  refine weakConv_of_lipschitz fun f hlip hf0 c hc => ?_
  obtain ⟨K, hK⟩ := hlip
  rw [integral_map hφm.aemeasurable f.continuous.aestronglyMeasurable] at hc
  set M : ℝ := 2 * ‖f‖ with hMdef
  have hM : 0 ≤ M := by positivity
  set h : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun r => min ((K : ℝ) * |r|) M, (continuous_const.mul continuous_abs).min
      continuous_const⟩ M (fun x y => by
        have h1 : 0 ≤ min ((K : ℝ) * |x|) M := le_min (by positivity) hM
        have h2 : 0 ≤ min ((K : ℝ) * |y|) M := le_min (by positivity) hM
        have h3 := min_le_right ((K : ℝ) * |x|) M
        have h4 := min_le_right ((K : ℝ) * |y|) M
        change dist (min ((K : ℝ) * |x|) M) (min ((K : ℝ) * |y|) M) ≤ M
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith) with hhdef
  have hh : ∀ r, h r = min ((K : ℝ) * |r|) M := fun r => rfl
  set g : D →ᵇ ℝ := f.compContinuous ⟨φ, hφ⟩
  have hg : ∀ x, g x = f (φ x) := fun x => rfl
  -- the pointwise bound
  have hpt : ∀ i ω, g (X i ω) - h (R i ω) ≤ f (Z i ω) := by
    intro i ω
    rw [hg, hh]
    have e1 : f (φ (X i ω)) - f (Z i ω) ≤ K * |R i ω| := by
      have := hK.dist_le_mul (φ (X i ω)) (Z i ω)
      rw [Real.dist_eq, dist_comm] at this
      calc f (φ (X i ω)) - f (Z i ω) ≤ |f (φ (X i ω)) - f (Z i ω)| := le_abs_self _
        _ ≤ K * dist (Z i ω) (φ (X i ω)) := this
        _ ≤ K * |R i ω| := by gcongr; exact (hZ i ω).trans (le_abs_self _)
    have e2 : f (φ (X i ω)) - f (Z i ω) ≤ M := by
      have := f.dist_le_two_norm (φ (X i ω)) (Z i ω)
      rw [Real.dist_eq] at this
      exact (le_abs_self _).trans this
    have := le_min e1 e2
    linarith
  -- the two limits
  have t1 := hX.tendsto_innerExp g
  have t2 := hR h
  rw [integral_dirac, hh, abs_zero, mul_zero, min_eq_left hM] at t2
  set η := (∫ x, f (φ x) ∂L - c) / 2 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  filter_upwards [t1.eventually (lt_mem_nhds (show ∫ x, g x ∂L - η < ∫ x, g x ∂L by linarith)),
    t2.eventually (gt_mem_nhds hηpos)] with i h1 h2
  have hb1 : IsBoundedMap fun ω => g (X i ω) := isBoundedMap_comp g (X i)
  have hb2 : IsBoundedMap fun ω => h (R i ω) := isBoundedMap_comp h (R i)
  have h3 := innerExp_sub_ge (ν := μ i) hb1 hb2
  have h4 := innerExp_mono (μ := μ i) (hb1.add hb2.neg) (isBoundedMap_comp f (Z i))
    fun ω => by simpa [sub_eq_add_neg] using hpt i ω
  have e : (fun ω => g (X i ω) - h (R i ω)) = fun ω => g (X i ω) + -h (R i ω) := by
    funext ω; ring
  rw [e] at h3
  have hgi : ∫ x, g x ∂L = ∫ x, f (φ x) ∂L := rfl
  linarith

/-- **Example 1.4.7 (Slutsky's lemma)** (p. 31): if `Xα ⇝ L` and `Yα ⇝ c` for a constant `c`,
then `(Xα, Yα) ⇝ L ⊗ δ_c`, the law of `(X, c)`. Needs no separability (the book assumes `X`
separable). `OpensMeasurableSpace (D × E)` only makes Mathlib's product σ-field contain the
Borel sets, so that `WeakConv` on `D × E` is meaningful; it holds if `D` or `E` is separable.
Derived from `tendsto_outerExp_prod_const` (`EmpiricalProcess.Weak.ExtendedContinuousMapping`), the
form without this σ-field condition and with `Yα →P* c`, via Lemma 1.10.2 (iii)
(`weakConv_dirac_iff`). -/
theorem WeakConv.prodMk_const {D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace (D × E)]
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] (hX : WeakConv μ X l L)
    {Y : ∀ i, Ω i → E} {c : E} (hY : WeakConv μ Y l (Measure.dirac c)) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l (L.map fun x => (x, c)) := by
  -- the open sets of `D` are measurable: `U = (x ↦ (x, c))⁻¹ (U × E)`
  have : OpensMeasurableSpace D := ⟨MeasurableSpace.generateFrom_le fun U hU => by
    simpa using measurable_prodMk_right (hU.prod isOpen_univ).measurableSet (m := ‹_›)
      (y := c)⟩
  intro f
  rw [integral_map measurable_prodMk_right.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_outerExp_prod_const hX ((weakConv_dirac_iff c).1 hY) f

/-- **Slutsky's lemma, sums** (p. 32): in a normed group, `Xα ⇝ L` and `Yα ⇝ c` imply
`Xα + Yα ⇝ L ∘ (x ↦ x + c)⁻¹`, the law of `X + c`. No separability is needed. The form of
`weakConv_add_const` (`EmpiricalProcess.Weak.ExtendedContinuousMapping`) with `Yα ⇝ δ_c` in place of
`Yα →P* c` (Lemma 1.10.2 (iii), `weakConv_dirac_iff`). -/
theorem WeakConv.add_const {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D]
    [BorelSpace D] {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (hX : WeakConv μ X l L) {Y : ∀ i, Ω i → D} {c : D}
    (hY : WeakConv μ Y l (Measure.dirac c)) :
    WeakConv μ (fun i ω => X i ω + Y i ω) l (L.map fun x => x + c) :=
  weakConv_add_const hX ((weakConv_dirac_iff c).1 hY)

/-- **Slutsky's lemma, scalar products** (p. 32): in a real normed space, `Xα ⇝ L` and real
`Yα ⇝ c` imply `Yα Xα ⇝ L ∘ (x ↦ c x)⁻¹`, the law of `cX`. The form of `weakConv_smul_const`
(`EmpiricalProcess.Weak.ExtendedContinuousMapping`) with `Yα ⇝ δ_c` in place of `Yα →P* c` (Lemma
1.10.2 (iii), `weakConv_dirac_iff`). -/
theorem WeakConv.smul_const {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasurableSpace D] [BorelSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (hX : WeakConv μ X l L) {Y : ∀ i, Ω i → ℝ} {c : ℝ}
    (hY : WeakConv μ Y l (Measure.dirac c)) :
    WeakConv μ (fun i ω => Y i ω • X i ω) l (L.map fun x => c • x) :=
  weakConv_smul_const hX ((weakConv_dirac_iff c).1 hY)

end EmpiricalProcess
