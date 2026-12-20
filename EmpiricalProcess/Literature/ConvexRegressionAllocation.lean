/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Classes

/-!
# Bracketing of `L_p` balls by adaptive allocation over pieces

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The proofs of their
Theorem 4.5 and of its Lemma B.5 (Supplement, Appendix B.5, pp. 16–21) bracket an `L_p` ball
`{f : ∫ |f − f̃|^p ≤ t^p}` by splitting the domain into pieces, recording for each `f` and each
piece `K_i` the integer `t_i(f)`, the smallest positive integer with
`∫_{K_i} |f − f̃|^p ≤ |K_i| t_i^p t^p` ((129), (132)), and bracketing each class
`F_T = {f : t_i(f) = t_i ∀ i}` piece by piece with accuracies `ε_i ≍ ε t_i |K_i|^{1/p}` ((143)).
The overlap bound ((133)–(134)) makes `∑ ε_i^p ≤ ε^p`, and on each piece the ratio
"local radius over local accuracy" is `≲ t/ε`, whatever `T` is.

This file isolates that allocation argument in an abstract measure space.

## Main results

* `sum_setLIntegral_le_of_overlap`: if every point lies in at most `M` of the sets `Ã_i`, then
  `∑_i ∫_{Ã_i} φ ≤ M ∫ φ` (any `φ ≥ 0`, no measurability).
* `lpBracketingNumber_lpBall_le_of_localBound`: in a finite measure space, let `A_i` be disjoint
  measurable pieces with enlargements `A_i ⊆ Ā_i ⊆ Ã_i` of overlap at most `M`, and let `F` be a
  class with `|f − g₀| ≤ G`. Assume (i) the *local bound*
  `|f − g₀|^p μ(Ã_i) ≤ κ ∫_{Ã_i} |f − g₀|^p` on `Ā_i`, and (ii) a *piece bound*: the functions of
  `F` with `|f − g₀|^p ≤ β` on `Ā_i` have brackets on `A_i` of `L_p` size `e^{1/p}` numbering at
  most `exp(C (β μ(Ā_i)/e)^q)`. Then, for `L ≥ 1` with `G^p μ(X) ≤ L^p t^p` and the leftover set
  `Z = (⋃ A_i)ᶜ` of mass `(2G)^p μ(Z) < ε^p/2`,
  `log N_[](ε, {f ∈ F : ∫ |f − g₀|^p ≤ t^p}, L_p(μ)) ≤ #ι (log L + C (2^{p+2} κ M t^p/ε^p)^q)`.

## Method

As in the source, with two changes of bookkeeping that make the argument scale-free: levels are
normalized by `μ(Ã_i)/μ(X)` rather than by `|K_i|` in a domain of volume at most one, and the
lower bound `ε_i ≥ ε (4(2m + 2))^{−1/p}` of (143), whose logarithm enters the count, is not
needed. The number of level vectors `T` is at most `L^{#ι}`, which is the term `#ι log L`; in the
source this is the term `(2m + 2) log⌈Γ/t⌉` of (136).
-/

namespace EmpiricalProcess.ConvexRegression

open Set MeasureTheory Function
open scoped ENNReal

section Allocation

variable {X : Type*} [MeasurableSpace X]

/-- **Overlap bound.** If every point lies in at most `M` of the measurable sets `Ã_i`, then
`∑_i ∫_{Ã_i} φ dμ ≤ M ∫ φ dμ` for every `φ : X → [0, ∞]` (no measurability of `φ` needed). This is
the step "every point in `Ω` is contained in `K̃_i` for at most three different `i`" of Kur, Gao,
Guntuboyina and Sen (2024), Supplement, proof of Lemma B.5 (p. 20), for any multiplicity. -/
theorem sum_setLIntegral_le_of_overlap {μ : Measure X} {ι : Type*} [Fintype ι]
    {Ã : ι → Set X} (hÃ : ∀ i, MeasurableSet (Ã i)) {M : ℕ}
    (hover : ∀ x, ∀ s : Finset ι, (∀ i ∈ s, x ∈ Ã i) → s.card ≤ M) (φ : X → ℝ≥0∞) :
    ∑ i, ∫⁻ x in Ã i, φ x ∂μ ≤ M * ∫⁻ x, φ x ∂μ := by
  classical
  rw [← lintegral_finsetSum_measure]
  have hle : ∑ i, μ.restrict (Ã i) ≤ (M : ℝ≥0∞) • μ := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    simp_rw [Measure.restrict_apply hs]
    calc ∑ i, μ (s ∩ Ã i) = ∑ i, ∫⁻ x in s, (Ã i).indicator 1 x ∂μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_indicator_one (hÃ i), Measure.restrict_apply (hÃ i), inter_comm]
      _ = ∫⁻ x in s, ∑ i, (Ã i).indicator 1 x ∂μ :=
          (lintegral_finsetSum _ fun i _ => measurable_one.indicator (hÃ i)).symm
      _ ≤ ∫⁻ _ in s, (M : ℝ≥0∞) ∂μ := by
          refine lintegral_mono fun x => ?_
          simp only [Set.indicator_apply, Pi.one_apply]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          exact_mod_cast hover x _ fun i hi => (Finset.mem_filter.1 hi).2
      _ = M * μ s := setLIntegral_const _ _
  calc ∫⁻ x, φ x ∂(∑ i, μ.restrict (Ã i)) ≤ ∫⁻ x, φ x ∂((M : ℝ≥0∞) • μ) :=
        lintegral_mono' hle le_rfl
    _ = M * ∫⁻ x, φ x ∂μ := by rw [lintegral_smul_measure, smul_eq_mul]

omit [MeasurableSpace X] in
/-- On a piece of a disjoint family, a sum of indicators plus the indicator of the complement
of the union picks out the corresponding term. -/
theorem sum_indicator_add_indicator_compl_of_mem {β : Type*} [AddCommMonoid β] {ι : Type*}
    [Fintype ι] {A : ι → Set X} (hdisj : Pairwise (Disjoint on A)) (φ : ι → X → β)
    (ψ : X → β) {x : X} {i : ι} (hx : x ∈ A i) :
    ∑ j, (A j).indicator (φ j) x + (⋃ j, A j)ᶜ.indicator ψ x = φ i x := by
  classical
  rw [Finset.sum_eq_single i, indicator_of_mem hx, indicator_of_notMem, add_zero]
  · exact fun h => h (mem_iUnion.2 ⟨i, hx⟩)
  · intro j _ hji
    exact indicator_of_notMem (fun hj => (hdisj hji).le_bot ⟨hj, hx⟩) _
  · simp

omit [MeasurableSpace X] in
/-- Off the pieces, the sum of indicators plus the indicator of the complement of the union is
the complementary term. -/
theorem sum_indicator_add_indicator_compl_of_notMem {β : Type*} [AddCommMonoid β] {ι : Type*}
    [Fintype ι] {A : ι → Set X} (φ : ι → X → β) (ψ : X → β) {x : X} (hx : ∀ i, x ∉ A i) :
    ∑ j, (A j).indicator (φ j) x + (⋃ j, A j)ᶜ.indicator ψ x = ψ x := by
  rw [Finset.sum_eq_zero fun j _ => indicator_of_notMem (hx j) _, zero_add,
    indicator_of_mem]
  simpa using hx

/-- `(k + 1)^p ≤ 2^p (k^p + 1)` for `k ≥ 0`, `p ≥ 0`. -/
theorem add_one_rpow_le {k p : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) :
    (k + 1) ^ p ≤ 2 ^ p * (k ^ p + 1) := by
  have h1 : k + 1 ≤ 2 * max k 1 := by
    rcases le_total k 1 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (k + 1) ^ p ≤ (2 * max k 1) ^ p := Real.rpow_le_rpow (by positivity) h1 hp
    _ = 2 ^ p * (max k 1) ^ p := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ p * (k ^ p + 1) := by
        gcongr
        rcases le_total k 1 with h | h
        · rw [max_eq_right h, Real.one_rpow]
          linarith [Real.rpow_nonneg hk p]
        · rw [max_eq_left h]
          linarith

/-- **Bracketing an `L_p` ball by adaptive allocation over pieces.** Let `μ` be a finite measure
on `X`, `p ≥ 1`, and let `A_i` (`i ∈ ι`, finite) be disjoint measurable pieces with
enlargements `A_i ⊆ Ā_i ⊆ Ã_i`, `Ã_i` measurable, such that every point lies in at most `M ≥ 1`
of the `Ã_i`. Let `F` be a class of functions with `|f − g₀| ≤ G` (`g₀` measurable, in
`L_p(μ)`), and assume:

* *local bound*: `|f(x) − g₀(x)|^p μ(Ã_i) ≤ κ ∫_{Ã_i} |f − g₀|^p dμ` for `f ∈ F`, `x ∈ Ā_i`;
* *piece bound*: for all `β, e > 0` there are at most `exp(C (β μ(Ā_i)/e)^q)` measurable
  brackets `[l, u]`, `l ≤ u` on `A_i`, `l, u ∈ L_p(μ|_{A_i})`, with `∫_{A_i} |u − l|^p ≤ e`,
  that bracket on `A_i` every `f ∈ F` with `|f − g₀|^p ≤ β` on `Ā_i`.

Let `t, ε > 0`, `L ≥ 1` with `G^p μ(X) ≤ L^p t^p`, and let the leftover set
`Z = (⋃_i A_i)ᶜ` satisfy `(2G)^p μ(Z) < ε^p/2`. Then the ball
`B = {f ∈ F : ∫ |f − g₀|^p dμ ≤ t^p}` has `N_[](ε, B, L_p(μ)) ≤ N` with
`log N ≤ #ι (log L + C (2^{p+2} κ M t^p/ε^p)^q)`.

This is the allocation argument in Kur, Gao, Guntuboyina and Sen (2024), Supplement, proofs of
Theorem 4.5 and Lemma B.5 (pp. 16–21): levels `t_i(f)` ((129), (132)), the overlap bound
((133)–(134)) and piecewise accuracies `ε_i ∝ t_i μ(Ã_i)^{1/p}` ((143)). Deviations: the
domain need not be Euclidean and the measure is arbitrary; levels are normalized by `μ(X)`, which
makes the bound scale-free; the count of level vectors is the term `#ι log L`. -/
theorem lpBracketingNumber_lpBall_le_of_localBound {μ : Measure X} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) {ι : Type*} [Fintype ι] (A Abar Ã : ι → Set X)
    (hAm : ∀ i, MeasurableSet (A i)) (hÃm : ∀ i, MeasurableSet (Ã i))
    (hdisj : Pairwise (Disjoint on A)) (hAAbar : ∀ i, A i ⊆ Abar i)
    (hAbarÃ : ∀ i, Abar i ⊆ Ã i) {M : ℕ} (hM : 0 < M)
    (hover : ∀ x, ∀ s : Finset ι, (∀ i ∈ s, x ∈ Ã i) → s.card ≤ M)
    {F : Set (X → ℝ)} {g₀ : X → ℝ} (hg₀ : Measurable g₀)
    (hg₀L : MemLp g₀ (ENNReal.ofReal p) μ) {G : ℝ} (hG : 0 ≤ G)
    (hFG : ∀ f ∈ F, ∀ x, |f x - g₀ x| ≤ G) {κ : ℝ} (hκ : 0 < κ)
    (hloc : ∀ f ∈ F, ∀ i, ∀ x ∈ Abar i, ENNReal.ofReal (|f x - g₀ x| ^ p) * μ (Ã i) ≤
      ENNReal.ofReal κ * ∫⁻ y in Ã i, ENNReal.ofReal (|f y - g₀ y| ^ p) ∂μ)
    {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hpiece : ∀ i, ∀ β e : ℝ, 0 < β → 0 < e → ∃ T : Finset ((X → ℝ) × (X → ℝ)),
      Real.log T.card ≤ C * (β * (μ (Abar i)).toReal / e) ^ q ∧
      (∀ b ∈ T, Measurable b.1 ∧ Measurable b.2 ∧
        MemLp b.1 (ENNReal.ofReal p) (μ.restrict (A i)) ∧
        MemLp b.2 (ENNReal.ofReal p) (μ.restrict (A i)) ∧ (∀ x ∈ A i, b.1 x ≤ b.2 x) ∧
        ∫⁻ x in A i, ENNReal.ofReal (|b.2 x - b.1 x| ^ p) ∂μ ≤ ENNReal.ofReal e) ∧
      ∀ f ∈ F, (∀ x ∈ Abar i, |f x - g₀ x| ^ p ≤ β) →
        ∃ b ∈ T, ∀ x ∈ A i, b.1 x ≤ f x ∧ f x ≤ b.2 x)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L)
    (hLt : G ^ p * (μ univ).toReal ≤ (L : ℝ) ^ p * t ^ p)
    (hZ : ENNReal.ofReal ((2 * G) ^ p) * μ (⋃ i, A i)ᶜ < ENNReal.ofReal (ε ^ p / 2)) :
    ∃ N : ℕ, Real.log N ≤ Fintype.card ι *
        (Real.log L + C * (2 ^ (p + 2) * κ * M * t ^ p / ε ^ p) ^ q) ∧
      lpBracketingNumber μ (ENNReal.ofReal p) (ENNReal.ofReal ε)
        {f | f ∈ F ∧ ∫⁻ x, ENNReal.ofReal (|f x - g₀ x| ^ p) ∂μ ≤ ENNReal.ofReal (t ^ p)} ≤
        N := by
  classical
  have hp0 : 0 < p := by linarith
  set V := (μ univ).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set m : ι → ℝ := fun i => (μ (Ã i)).toReal with hmdef
  have hm0 : ∀ i, 0 ≤ m i := fun i => ENNReal.toReal_nonneg
  have hmV : ∀ i, m i ≤ V := fun i =>
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
  set Z := (⋃ i, A i)ᶜ with hZdef
  have hZm : MeasurableSet Z := (MeasurableSet.iUnion hAm).compl
  set c₀ : ℝ := 1 / (2 ^ (p + 2) * M) with hc₀
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hc₀0 : 0 < c₀ := by positivity
  set Bnd : ℝ := C * (2 ^ (p + 2) * κ * M * t ^ p / ε ^ p) ^ q with hBnd
  have hBnd0 : 0 ≤ Bnd := by positivity
  set e : ι → ℕ → ℝ := fun i j => if 0 < m i then c₀ * ε ^ p * ((j : ℝ) + 1) ^ p * m i / V
    else 0 with hedef
  have he0 : ∀ i j, 0 ≤ e i j := by
    intro i j
    simp only [hedef]
    split_ifs
    · exact div_nonneg (by have := hm0 i; positivity) hV0
    · exact le_rfl
  set triv : (X → ℝ) × (X → ℝ) := (fun x => g₀ x - G, fun x => g₀ x + G) with htriv
  have htrivL : MemLp (fun x => g₀ x - G) (ENNReal.ofReal p) μ ∧
      MemLp (fun x => g₀ x + G) (ENNReal.ofReal p) μ :=
    ⟨hg₀L.sub (memLp_const G), hg₀L.add (memLp_const G)⟩
  -- per piece and per level `j + 1`, a family of brackets
  have hT : ∀ i (j : ℕ), ∃ T : Finset ((X → ℝ) × (X → ℝ)), Real.log T.card ≤ Bnd ∧
      (∀ b ∈ T, Measurable b.1 ∧ Measurable b.2 ∧
        MemLp b.1 (ENNReal.ofReal p) (μ.restrict (A i)) ∧
        MemLp b.2 (ENNReal.ofReal p) (μ.restrict (A i)) ∧ (∀ x ∈ A i, b.1 x ≤ b.2 x) ∧
        ∫⁻ x in A i, ENNReal.ofReal (|b.2 x - b.1 x| ^ p) ∂μ ≤ ENNReal.ofReal (e i j)) ∧
      ∀ f ∈ F, (0 < m i → ∀ x ∈ Abar i, |f x - g₀ x| ^ p * V ≤ κ * ((j : ℝ) + 1) ^ p * t ^ p) →
        ∃ b ∈ T, ∀ x ∈ A i, b.1 x ≤ f x ∧ f x ≤ b.2 x := by
    intro i j
    by_cases hmi : 0 < m i
    · have hVp : 0 < V := lt_of_lt_of_le hmi (hmV i)
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      obtain ⟨T, hTlog, hTb, hTcov⟩ := hpiece i (κ * ((j : ℝ) + 1) ^ p * t ^ p / V)
        (c₀ * ε ^ p * ((j : ℝ) + 1) ^ p * m i / V) (by positivity) (by positivity)
      refine ⟨T, hTlog.trans ?_, fun b hb => ?_, fun f hf hfb => hTcov f hf fun x hx => ?_⟩
      · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hq) hC
        have hAb : (μ (Abar i)).toReal ≤ m i :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hAbarÃ i))
        have hAb0 : 0 ≤ (μ (Abar i)).toReal := ENNReal.toReal_nonneg
        have heq : κ * ((j : ℝ) + 1) ^ p * t ^ p / V * (μ (Abar i)).toReal /
            (c₀ * ε ^ p * ((j : ℝ) + 1) ^ p * m i / V) =
            2 ^ (p + 2) * κ * M * t ^ p / ε ^ p * ((μ (Abar i)).toReal / m i) := by
          simp only [hc₀]
          field_simp
        rw [heq]
        refine mul_le_of_le_one_right (by positivity) ?_
        exact (div_le_one hmi).2 hAb
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hTb b hb
        refine ⟨h1, h2, h3, h4, h5, h6.trans_eq ?_⟩
        simp only [hedef, hmi, ite_true]
      · rw [le_div_iff₀ hVp]
        exact hfb hmi x hx
    · refine ⟨{triv}, by simpa using hBnd0, fun b hb => ?_, fun f hf _ => ⟨triv, by simp,
        fun x _ => ?_⟩⟩
      · rw [Finset.mem_singleton] at hb
        subst hb
        refine ⟨hg₀.sub measurable_const, hg₀.add measurable_const, htrivL.1.restrict _,
          htrivL.2.restrict _, fun x _ => by simp only [triv]; linarith, ?_⟩
        have hμA : μ (A i) = 0 := by
          have hmi0 : m i = 0 := le_antisymm (not_lt.1 hmi) (hm0 i)
          have : μ (Ã i) = 0 := by
            rcases (ENNReal.toReal_eq_zero_iff _).1 hmi0 with h | h
            · exact h
            · exact absurd h (measure_ne_top μ _)
          exact measure_mono_null ((hAAbar i).trans (hAbarÃ i)) this
        have : (μ.restrict (A i)) = 0 := Measure.restrict_eq_zero.2 hμA
        rw [this, lintegral_zero_measure]
        exact zero_le
      · have := hFG f hf x
        simp only [triv]
        constructor <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]
  choose T hTlog hTb hTcov using hT
  -- local masses
  set I : (X → ℝ) → ι → ℝ≥0∞ := fun f i => ∫⁻ y in Ã i, ENNReal.ofReal (|f y - g₀ y| ^ p) ∂μ
    with hIdef
  have hIle : ∀ f ∈ F, ∀ i, I f i ≤ ENNReal.ofReal (G ^ p) * μ (Ã i) := by
    intro f hf i
    calc I f i ≤ ∫⁻ _ in Ã i, ENNReal.ofReal (G ^ p) ∂μ := by
          refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
          exact Real.rpow_le_rpow (abs_nonneg _) (hFG f hf y) hp0.le
      _ = ENNReal.ofReal (G ^ p) * μ (Ã i) := setLIntegral_const _ _
  have hIfin : ∀ f ∈ F, ∀ i, I f i ≠ ⊤ := fun f hf i =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
      (hIle f hf i)
  set τ : (X → ℝ) → ι → ℝ := fun f i => (I f i).toReal with hτdef
  have hτ0 : ∀ f i, 0 ≤ τ f i := fun f i => ENNReal.toReal_nonneg
  have hτle : ∀ f ∈ F, ∀ i, τ f i ≤ G ^ p * m i := by
    intro f hf i
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
      (hIle f hf i)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  -- the ball
  set Bset := {f | f ∈ F ∧ ∫⁻ x, ENNReal.ofReal (|f x - g₀ x| ^ p) ∂μ ≤ ENNReal.ofReal (t ^ p)}
  have hsumτ : ∀ f ∈ Bset, ∑ i, τ f i ≤ M * t ^ p := by
    rintro f ⟨hf, hball⟩
    have h := (sum_setLIntegral_le_of_overlap hÃm hover
      (fun x => ENNReal.ofReal (|f x - g₀ x| ^ p)) (μ := μ)).trans
      (by gcongr : (M : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (|f x - g₀ x| ^ p) ∂μ ≤
        M * ENNReal.ofReal (t ^ p))
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top) h
    rwa [ENNReal.toReal_sum fun i _ => hIfin f hf i, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h'
  have hsumm : ∑ i, m i ≤ M * V := by
    have h := sum_setLIntegral_le_of_overlap hÃm hover (fun _ => (1 : ℝ≥0∞)) (μ := μ)
    simp only [one_mul, lintegral_const, Measure.restrict_apply_univ] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (measure_ne_top μ _)) h
    rwa [ENNReal.toReal_sum fun i _ => measure_ne_top μ _, ENNReal.toReal_mul,
      ENNReal.toReal_natCast] at h'
  -- levels
  have hlev : ∀ f ∈ Bset, ∀ i, ∃ j : ℕ, j < L ∧
      τ f i * V ≤ ((j : ℝ) + 1) ^ p * t ^ p * m i ∧ (j : ℝ) ^ p * t ^ p * m i ≤ τ f i * V := by
    intro f hf i
    have hex : ∃ j : ℕ, τ f i * V ≤ ((j : ℝ) + 1) ^ p * t ^ p * m i := by
      refine ⟨L - 1, ?_⟩
      have hL' : ((L - 1 : ℕ) : ℝ) + 1 = L := by
        rw [Nat.cast_sub hL, Nat.cast_one, sub_add_cancel]
      rw [hL']
      calc τ f i * V ≤ G ^ p * m i * V :=
            mul_le_mul_of_nonneg_right (hτle f hf.1 i) hV0
        _ = m i * (G ^ p * V) := by ring
        _ ≤ m i * ((L : ℝ) ^ p * t ^ p) := mul_le_mul_of_nonneg_left hLt (hm0 i)
        _ = (L : ℝ) ^ p * t ^ p * m i := by ring
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
    · have := Nat.find_min' hex (show τ f i * V ≤ (((L - 1 : ℕ) : ℝ) + 1) ^ p * t ^ p * m i by
        have hL' : ((L - 1 : ℕ) : ℝ) + 1 = L := by
          rw [Nat.cast_sub hL, Nat.cast_one, sub_add_cancel]
        rw [hL']
        calc τ f i * V ≤ G ^ p * m i * V :=
              mul_le_mul_of_nonneg_right (hτle f hf.1 i) hV0
          _ = m i * (G ^ p * V) := by ring
          _ ≤ m i * ((L : ℝ) ^ p * t ^ p) := mul_le_mul_of_nonneg_left hLt (hm0 i)
          _ = (L : ℝ) ^ p * t ^ p * m i := by ring)
      omega
    · rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | hs
      · rw [h0, Nat.cast_zero, Real.zero_rpow hp0.ne', zero_mul, zero_mul]
        exact mul_nonneg (hτ0 f i) hV0
      · have hmin := Nat.find_min hex (Nat.pred_lt (by omega : Nat.find hex ≠ 0))
        push Not at hmin
        rw [hs]
        have : ((Nat.find hex).pred : ℝ) + 1 = (((Nat.find hex).pred.succ : ℕ) : ℝ) := by
          push_cast; ring
        rw [this] at hmin
        exact hmin.le
  choose! k hkL hk1 hk2 using hlev
  -- admissible level vectors
  set Kset : Finset (ι → ℕ) := (Fintype.piFinset fun _ : ι => Finset.range L).filter
    (fun k => ∑ i, ((k i : ℝ) + 1) ^ p * m i ≤ 2 ^ (p + 1) * M * V) with hKset
  have hkadm : ∀ f ∈ Bset, k f ∈ Kset := by
    intro f hf
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
      (hkL f hf i), ?_⟩
    have h1 : t ^ p * ∑ i, ((k f i : ℝ)) ^ p * m i ≤ t ^ p * (M * V) := by
      calc t ^ p * ∑ i, ((k f i : ℝ)) ^ p * m i = ∑ i, (k f i : ℝ) ^ p * t ^ p * m i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i, τ f i * V := Finset.sum_le_sum fun i _ => hk2 f hf i
        _ = V * ∑ i, τ f i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ V * (M * t ^ p) := mul_le_mul_of_nonneg_left (hsumτ f hf) hV0
        _ = t ^ p * (M * V) := by ring
    have h1' := le_of_mul_le_mul_left h1 (by positivity)
    calc ∑ i, ((k f i : ℝ) + 1) ^ p * m i ≤ ∑ i, 2 ^ p * (((k f i : ℝ)) ^ p + 1) * m i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (add_one_rpow_le (Nat.cast_nonneg _) hp0.le) (hm0 i)
      _ = 2 ^ p * (∑ i, ((k f i : ℝ)) ^ p * m i + ∑ i, m i) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 2 ^ p * (M * V + M * V) := by gcongr
      _ = 2 ^ (p + 1) * M * V := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  -- glued brackets
  let glue : (ι → (X → ℝ) × (X → ℝ)) → (X → ℝ) × (X → ℝ) := fun σ =>
    (fun x => ∑ i, (A i).indicator (σ i).1 x + Z.indicator (fun x => g₀ x - G) x,
      fun x => ∑ i, (A i).indicator (σ i).2 x + Z.indicator (fun x => g₀ x + G) x)
  set S : Finset ((X → ℝ) × (X → ℝ)) :=
    Kset.biUnion fun k => (Fintype.piFinset fun i => T i (k i)).image glue with hSdef
  have hmemS : ∀ b ∈ S, ∃ k ∈ Kset, ∃ σ : ι → (X → ℝ) × (X → ℝ),
      (∀ i, σ i ∈ T i (k i)) ∧ b = glue σ := by
    intro b hb
    obtain ⟨k, hk, hb⟩ := Finset.mem_biUnion.1 hb
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨k, hk, σ, Fintype.mem_piFinset.1 hσ, rfl⟩
  have hglue1 : ∀ σ : ι → (X → ℝ) × (X → ℝ), ∀ x i, x ∈ A i → (glue σ).1 x = (σ i).1 x :=
    fun σ x i hx => sum_indicator_add_indicator_compl_of_mem hdisj (fun i => (σ i).1) _ hx
  have hglue2 : ∀ σ : ι → (X → ℝ) × (X → ℝ), ∀ x i, x ∈ A i → (glue σ).2 x = (σ i).2 x :=
    fun σ x i hx => sum_indicator_add_indicator_compl_of_mem hdisj (fun i => (σ i).2) _ hx
  have hglueZ1 : ∀ σ : ι → (X → ℝ) × (X → ℝ), ∀ x, (∀ i, x ∉ A i) →
      (glue σ).1 x = g₀ x - G :=
    fun σ x hx => sum_indicator_add_indicator_compl_of_notMem (fun i => (σ i).1) _ hx
  have hglueZ2 : ∀ σ : ι → (X → ℝ) × (X → ℝ), ∀ x, (∀ i, x ∉ A i) →
      (glue σ).2 x = g₀ x + G :=
    fun σ x hx => sum_indicator_add_indicator_compl_of_notMem (fun i => (σ i).2) _ hx
  have hbr : lpBracketingNumber μ (ENNReal.ofReal p) (ENNReal.ofReal ε) Bset ≤ S.card := by
    refine lpBracketingNumber_le_of_family S (l := Prod.fst) (u := Prod.snd) ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨k, -, σ, hσ, rfl⟩ := hmemS b hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (Finset.measurable_sum _ fun i _ =>
          (hTb i (k i) (σ i) (hσ i)).1.indicator (hAm i)).add
          ((hg₀.sub measurable_const).indicator hZm)
      · exact (Finset.measurable_sum _ fun i _ =>
          (hTb i (k i) (σ i) (hσ i)).2.1.indicator (hAm i)).add
          ((hg₀.add measurable_const).indicator hZm)
      · exact ((memLp_finsetSum Finset.univ fun i _ => (memLp_indicator_iff_restrict
          (hAm i).nullMeasurableSet).2 (hTb i (k i) (σ i) (hσ i)).2.2.1).add
          (htrivL.1.indicator hZm.nullMeasurableSet)).eLpNorm_lt_top
      · exact ((memLp_finsetSum Finset.univ fun i _ => (memLp_indicator_iff_restrict
          (hAm i).nullMeasurableSet).2 (hTb i (k i) (σ i) (hσ i)).2.2.2.1).add
          (htrivL.2.indicator hZm.nullMeasurableSet)).eLpNorm_lt_top
    · intro b hb x
      obtain ⟨k, -, σ, hσ, rfl⟩ := hmemS b hb
      by_cases hx : ∃ i, x ∈ A i
      · obtain ⟨i, hi⟩ := hx
        rw [hglue1 σ x i hi, hglue2 σ x i hi]
        exact (hTb i (k i) (σ i) (hσ i)).2.2.2.2.1 x hi
      · push Not at hx
        rw [hglueZ1 σ x hx, hglueZ2 σ x hx]
        linarith
    · intro b hb
      obtain ⟨k, hk, σ, hσ, rfl⟩ := hmemS b hb
      have hmeas : ∀ i, Measurable fun x =>
          ENNReal.ofReal (|(σ i).2 x - (σ i).1 x| ^ p) := fun i =>
        ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp
            ((hTb i (k i) (σ i) (hσ i)).2.1.sub (hTb i (k i) (σ i) (hσ i)).1)).pow_const p)
      have hpt : ∀ x, ENNReal.ofReal (|(glue σ).2 x - (glue σ).1 x| ^ p) =
          ∑ i, (A i).indicator (fun x => ENNReal.ofReal (|(σ i).2 x - (σ i).1 x| ^ p)) x +
            Z.indicator (fun _ => ENNReal.ofReal ((2 * G) ^ p)) x := by
        intro x
        by_cases hx : ∃ i, x ∈ A i
        · obtain ⟨i, hi⟩ := hx
          rw [sum_indicator_add_indicator_compl_of_mem hdisj
            (fun i x => ENNReal.ofReal (|(σ i).2 x - (σ i).1 x| ^ p)) _ hi,
            hglue1 σ x i hi, hglue2 σ x i hi]
        · push Not at hx
          rw [sum_indicator_add_indicator_compl_of_notMem
            (fun i x => ENNReal.ofReal (|(σ i).2 x - (σ i).1 x| ^ p)) _ hx,
            hglueZ1 σ x hx, hglueZ2 σ x hx]
          congr 2
          rw [abs_of_nonneg (by linarith)]
          ring
      have hint : ∫⁻ x, ENNReal.ofReal (|(glue σ).2 x - (glue σ).1 x| ^ p) ∂μ <
          ENNReal.ofReal (ε ^ p) := by
        simp_rw [hpt]
        rw [lintegral_add_left (Finset.measurable_sum _ fun i _ => (hmeas i).indicator (hAm i)),
          lintegral_finsetSum _ fun i _ => (hmeas i).indicator (hAm i),
          lintegral_indicator_const hZm]
        simp_rw [lintegral_indicator (hAm _)]
        have hsum : ∑ i, ∫⁻ x in A i, ENNReal.ofReal (|(σ i).2 x - (σ i).1 x| ^ p) ∂μ ≤
            ENNReal.ofReal (ε ^ p / 2) := by
          refine (Finset.sum_le_sum fun i _ => (hTb i (k i) (σ i) (hσ i)).2.2.2.2.2).trans ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => he0 i (k i)]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases hV0.eq_or_lt with hV | hV
          · have : ∀ i, e i (k i) = 0 := by
              intro i
              have : m i = 0 := le_antisymm (hV ▸ hmV i) (hm0 i)
              simp [hedef, this]
            simp only [this, Finset.sum_const_zero]
            positivity
          · calc ∑ i, e i (k i) ≤ ∑ i, c₀ * ε ^ p * ((k i : ℝ) + 1) ^ p * m i / V := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  simp only [hedef]
                  split_ifs
                  · exact le_rfl
                  · exact div_nonneg (by have := hm0 i; positivity) hV0
              _ = c₀ * ε ^ p / V * ∑ i, ((k i : ℝ) + 1) ^ p * m i := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by ring
              _ ≤ c₀ * ε ^ p / V * (2 ^ (p + 1) * M * V) :=
                  mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hk).2 (by positivity)
              _ = ε ^ p / 2 := by
                  simp only [hc₀]
                  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
                    Real.rpow_two]
                  field_simp
        calc ∑ i, ∫⁻ x in A i, ENNReal.ofReal (|(σ i).2 x - (σ i).1 x| ^ p) ∂μ +
              ENNReal.ofReal ((2 * G) ^ p) * μ Z
            < ENNReal.ofReal (ε ^ p / 2) + ENNReal.ofReal (ε ^ p / 2) :=
              ENNReal.add_lt_add_of_le_of_lt (hsum.trans_lt ENNReal.ofReal_lt_top).ne hsum hZ
          _ = ENNReal.ofReal (ε ^ p) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      have hmD : Measurable fun x => (glue σ).2 x - (glue σ).1 x := by
        refine Measurable.sub ?_ ?_
        · exact (Finset.measurable_sum _ fun i _ =>
            (hTb i (k i) (σ i) (hσ i)).2.1.indicator (hAm i)).add
            ((hg₀.add measurable_const).indicator hZm)
        · exact (Finset.measurable_sum _ fun i _ =>
            (hTb i (k i) (σ i) (hσ i)).1.indicator (hAm i)).add
            ((hg₀.sub measurable_const).indicator hZm)
      show eLpNorm (fun x => (glue σ).2 x - (glue σ).1 x) (ENNReal.ofReal p) μ < _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
        hmD.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      have hpt' : ∀ x, ‖(glue σ).2 x - (glue σ).1 x‖ₑ ^ p =
          ENNReal.ofReal (|(glue σ).2 x - (glue σ).1 x| ^ p) := fun x => by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      simp_rw [hpt']
      calc (∫⁻ x, ENNReal.ofReal (|(glue σ).2 x - (glue σ).1 x| ^ p) ∂μ) ^ (1 / p)
          < ENNReal.ofReal (ε ^ p) ^ (1 / p) := ENNReal.rpow_lt_rpow hint (by positivity)
        _ = ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
              Real.rpow_rpow_inv hε.le hp0.ne']
    · intro f hf
      have hcov : ∀ i, ∃ b ∈ T i (k f i), ∀ x ∈ A i, b.1 x ≤ f x ∧ f x ≤ b.2 x := by
        intro i
        refine hTcov i (k f i) f hf.1 fun hmi x hx => ?_
        have hVp : 0 < V := lt_of_lt_of_le hmi (hmV i)
        have h := hloc f hf.1 i x hx
        have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (hIfin f hf.1 i)) h
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal hκ.le] at h'
        -- `|h x|^p m_i ≤ κ τ_i` and `τ_i V ≤ (k + 1)^p t^p m_i`
        have h2 : |f x - g₀ x| ^ p * V * m i ≤ κ * ((k f i : ℝ) + 1) ^ p * t ^ p * m i := by
          calc |f x - g₀ x| ^ p * V * m i = |f x - g₀ x| ^ p * m i * V := by ring
            _ ≤ κ * τ f i * V := mul_le_mul_of_nonneg_right h' hV0
            _ = κ * (τ f i * V) := by ring
            _ ≤ κ * (((k f i : ℝ) + 1) ^ p * t ^ p * m i) :=
                mul_le_mul_of_nonneg_left (hk1 f hf i) hκ.le
            _ = κ * ((k f i : ℝ) + 1) ^ p * t ^ p * m i := by ring
        exact le_of_mul_le_mul_right h2 hmi
      choose σ hσT hσ using hcov
      refine ⟨glue σ, Finset.mem_biUnion.2 ⟨k f, hkadm f hf, Finset.mem_image.2
        ⟨σ, Fintype.mem_piFinset.2 hσT, rfl⟩⟩, fun x => ?_, fun x => ?_⟩
      · by_cases hx : ∃ i, x ∈ A i
        · obtain ⟨i, hi⟩ := hx
          rw [hglue1 σ x i hi]
          exact (hσ i x hi).1
        · push Not at hx
          rw [hglueZ1 σ x hx]
          linarith [(abs_le.1 (hFG f hf.1 x)).1]
      · by_cases hx : ∃ i, x ∈ A i
        · obtain ⟨i, hi⟩ := hx
          rw [hglue2 σ x i hi]
          exact (hσ i x hi).2
        · push Not at hx
          rw [hglueZ2 σ x hx]
          linarith [(abs_le.1 (hFG f hf.1 x)).2]
  -- counting
  refine ⟨S.card, ?_, hbr⟩
  have hTcard : ∀ i j, ((T i j).card : ℝ) ≤ Real.exp Bnd := by
    intro i j
    rcases Nat.eq_zero_or_pos (T i j).card with h0 | hpos
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · calc ((T i j).card : ℝ) = Real.exp (Real.log (T i j).card) :=
            (Real.exp_log (by exact_mod_cast hpos)).symm
        _ ≤ Real.exp Bnd := Real.exp_le_exp.2 (hTlog i j)
  have hcard : (S.card : ℝ) ≤ (L : ℝ) ^ Fintype.card ι * Real.exp (Fintype.card ι * Bnd) := by
    have h1 : S.card ≤ ∑ k ∈ Kset, ∏ i, (T i (k i)).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      exact Finset.card_image_le.trans (Fintype.card_piFinset _).le
    have h2 : (Kset.card : ℝ) ≤ (L : ℝ) ^ Fintype.card ι := by
      have : Kset.card ≤ L ^ Fintype.card ι := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Fintype.card_piFinset]
        simp
      exact_mod_cast this
    calc (S.card : ℝ) ≤ ∑ k ∈ Kset, ∏ i, ((T i (k i)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ k ∈ Kset, ∏ _i : ι, Real.exp Bnd :=
          Finset.sum_le_sum fun k _ => Finset.prod_le_prod₀ (fun i _ => by positivity)
            fun i _ => hTcard i (k i)
      _ = Kset.card * Real.exp (Fintype.card ι * Bnd) := by
          rw [Finset.sum_const, Finset.prod_const, Real.exp_natCast_mul, nsmul_eq_mul,
            Finset.card_univ]
      _ ≤ (L : ℝ) ^ Fintype.card ι * Real.exp (Fintype.card ι * Bnd) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · calc Real.log S.card
        ≤ Real.log ((L : ℝ) ^ Fintype.card ι * Real.exp (Fintype.card ι * Bnd)) :=
          Real.log_le_log (by exact_mod_cast hpos) hcard
      _ = Fintype.card ι * (Real.log L + Bnd) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
          ring

end Allocation

end EmpiricalProcess.ConvexRegression
