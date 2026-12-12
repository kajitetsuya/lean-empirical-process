/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianIsoperimetry

/-!
# Gaussian isoperimetry in higher dimensions: reduction to the plane

van der Vaart and Wellner (2023), Appendix A.2, Corollary A.2.12 (p. 611). Throughout
`γ = N(0, I_E)` is the standard Gaussian measure on a finite-dimensional real inner product
space `E`, `Φ` is the distribution function of `N(0, 1)`, `Aᵗ = {x : d(x, A) < t}` is the open
`t`-enlargement of `A`, and `E ×₂ F = WithLp 2 (E × F)` is the product with the Euclidean norm
`‖(x, y)‖² = ‖x‖² + ‖y‖²`.

## Main results

* `stdGaussian_withLp_prod`: `N(0, I_{E ×₂ F}) = N(0, I_E) ⊗ N(0, I_F)`.
* `gaussianSubgraph g = {(x, s) ∈ E ×₂ ℝ : Φ(s) < g(x)}` for `g : E → [0, 1]`, the Gaussian
  "subgraph" of `g`; `stdGaussian_gaussianSubgraph`: its measure is `∫ g dγ`.
* `GaussianSubgraphIsoperimetricInequality E`: the isoperimetric inequality on `E ×₂ ℝ`,
  restricted to the sets `gaussianSubgraph g` with `g` measurable. It is implied by the full
  inequality on `E ×₂ ℝ` (`GaussianIsoperimetricInequality.toGaussianSubgraph`).
* `GaussianSubgraphIsoperimetricInequality.withLpProd` (**tensorization**): the subgraph
  inequality over `E` and the isoperimetric inequality on `F` give the isoperimetric inequality on
  `E ×₂ F`.
* `GaussianSubgraphIsoperimetricInequality.gaussianIsoperimetricInequality`: the subgraph
  inequality over `ℝ` (a statement about subsets of the plane) gives the Gaussian isoperimetric
  inequality on every finite-dimensional real inner product space;
  `gaussianIsoperimetricInequalityEuclidean_of_two` and
  `gaussianIsoperimetricInequalityEuclidean_iff_two`: the isoperimetric inequality in every
  dimension is equivalent to the isoperimetric inequality in dimension `2`.
* `GaussianIsoperimetricInequality.of_finrank_eq`: the inequality depends on `E` only through its
  dimension.
* Corollaries of Corollary A.2.12, Lemma A.2.2 and Proposition A.2.1 (first inequalities, about
  the median) under the two-dimensional hypothesis only (`cdf_le_of_half_le_of_two`,
  `measure_le_sub_median_le_half_exp_of_lipschitzWith_of_two`,
  `measure_le_abs_sub_median_le_exp_of_lipschitzWith_of_two`,
  `measure_le_abs_iSup_abs_sub_median_le_exp_of_two`).
* `one_sub_exp_le_stdGaussian_real_thickening` (**unconditional, every dimension**): a weaker
  isoperimetric inequality, `γ(Aᵗ) ≥ 1 − exp(−(t − m)²/2)` for `t ≥ m = √(2 log(1/γ(A)))`, from
  the sharp concentration of `d(·, A)` about its mean;
  `one_sub_exp_le_stdGaussian_real_thickening_of_half_le` for `γ(A) ≥ 1/2`.

## Method

Gaussian (Ehrhard) symmetrization in the `F`-direction. For a Borel set `A ⊆ E ×₂ F` let
`g(x) = γ_F(A_x)` be the Gaussian measure of the section `A_x = {y : (x, y) ∈ A}` and let
`S = {(x, s) : Φ(s) < g(x)} ⊆ E ×₂ ℝ`. By Fubini both `A` and `S` have measure `∫ g dγ_E`.
If `(x, s)` lies in the `t`-enlargement of `S`, there is `(x', s') ∈ S` with
`‖x − x'‖² + (s − s')² < t²`. If `s ≤ s'` then `Φ(s) ≤ Φ(s') < γ_F(A_{x'}) ≤ γ_F((Aᵗ)_x)`; if
`s > s'`, the isoperimetric inequality on `F` applied to `A_{x'}` with `γ_F(A_{x'}) ≥ Φ(s')`
gives `γ_F((A_{x'})^{s − s'}) ≥ Φ(s)`, and `(A_{x'})^{s − s'} ⊆ (Aᵗ)_x`. Hence the section of
`Sᵗ` at `x` lies in `{s : Φ(s) ≤ γ_F((Aᵗ)_x)}`, whose `N(0, 1)`-measure is at most
`γ_F((Aᵗ)_x)`, and integrating over `x`, `γ(Sᵗ) ≤ γ(Aᵗ)`. The inequality for `S` therefore
gives it for `A`. Induction on the dimension (`F = ℝⁿ`, `E = ℝ`) reduces every dimension to
sets in the plane.

## The hypothesis

The isoperimetric inequality is not proved in this file in dimension `2`; the theorems above
take as a hypothesis either `GaussianSubgraphIsoperimetricInequality ℝ` (the inequality for the
subgraph sets `{(x, s) ∈ ℝ² : Φ(s) < g(x)}`; its infinitesimal (perimeter) form, for smooth `g`, is
Bobkov's functional inequality `I(E g) ≤ E √(I(g)² + |∇g|²)` on the line, `I = φ ∘ Φ⁻¹`) or
`GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2))`. Both are true: the Gaussian
isoperimetric inequality is due to V. N. Sudakov and B. S. Tsirel'son, *Extremal properties of
half-spaces for spherically invariant measures*, Zap. Nauchn. Sem. LOMI 41 (1974), 14–24, and
C. Borell, *The Brunn–Minkowski inequality in Gauss space*, Invent. Math. 30 (1975), 207–216; the
book derives it from the Ehrhard–Latała–Borell inequality (Proposition A.2.7, pp. 607–609). In
dimensions `0` and `1` the inequality is proved
(`gaussianIsoperimetricInequality_of_subsingleton`, `gaussianIsoperimetricInequality_real`).
Proposition A.2.7 is proved in `EmpiricalProcess.Probability.Ehrhard` (in finite dimension and
for Gaussian series) and `EmpiricalProcess.Probability.GaussianBanachIsoperimetry` (for every
Gaussian measure on a separable Banach space) but is not used here. Both hypotheses are proved in
`EmpiricalProcess.Probability.BobkovSets` (`gaussianSubgraphIsoperimetricInequality_real`,
`gaussianIsoperimetricInequality`) from Bobkov's functional inequality on the line
(`EmpiricalProcess.Probability.BobkovInequality`, `EmpiricalProcess.Probability.BobkovLipschitz`),
where the unconditional forms of the corollaries below are also stated.

## Deviations from the book

The book proves Corollary A.2.12 in every dimension at once from Proposition A.2.7. Here the
dimension is reduced to `2` by symmetrization, a different argument; it holds for arbitrary
finite-dimensional factors `E`, `F`.
-/

namespace EmpiricalProcess
namespace GaussianIsoperimetry

open MeasureTheory ProbabilityTheory Real Set Filter Metric WithLp
open scoped ENNReal NNReal Topology InnerProductSpace

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-! ### Level sets of `Φ` -/

/-- Every `c ∈ (0, 1)` (in `ℝ≥0∞`) is `Φ(x)` for some `x`. -/
lemma exists_ofReal_cdf_stdGaussian_eq {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c < 1) :
    ∃ x, ENNReal.ofReal (Φ x) = c := by
  have hct : c ≠ ⊤ := (hc1.trans ENNReal.one_lt_top).ne
  obtain ⟨x, hx⟩ := exists_cdf_stdGaussian_eq (ENNReal.toReal_pos hc0 hct)
    (ENNReal.toReal_lt_of_lt_ofReal (by simpa using hc1))
  exact ⟨x, by rw [hx, ENNReal.ofReal_toReal hct]⟩

lemma stdGaussian_real_Iio (x : ℝ) : stdGaussian ℝ (Iio x) = ENNReal.ofReal (Φ x) := by
  rw [← gaussianReal_zero_one_real_Iio, ← stdGaussian_real, ofReal_measureReal]

lemma stdGaussian_real_Iic (x : ℝ) : stdGaussian ℝ (Iic x) = ENNReal.ofReal (Φ x) := by
  rw [cdf_stdGaussian_eq_real, ← stdGaussian_real, ofReal_measureReal]

/-- `γ{s : Φ(s) < c} = c` for `c ∈ [0, 1]`: `Φ(Z)` is uniform for `Z ~ N(0, 1)`. -/
lemma stdGaussian_real_setOf_ofReal_cdf_lt {c : ℝ≥0∞} (hc : c ≤ 1) :
    stdGaussian ℝ {s | ENNReal.ofReal (Φ s) < c} = c := by
  rcases eq_or_lt_of_le hc with rfl | hc1
  · have : {s : ℝ | ENNReal.ofReal (Φ s) < 1} = univ :=
      eq_univ_of_forall fun s => ENNReal.ofReal_lt_one.2 (cdf_stdGaussian_lt_one s)
    rw [this, measure_univ]
  · rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · obtain ⟨x, rfl⟩ := exists_ofReal_cdf_stdGaussian_eq hc0 hc1
      have hset : {s | ENNReal.ofReal (Φ s) < ENNReal.ofReal (Φ x)} = Iio x := by
        ext s
        rw [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff (cdf_stdGaussian_pos x),
          strictMono_cdf_stdGaussian.lt_iff_lt, mem_Iio]
      rw [hset, stdGaussian_real_Iio]

/-- `γ{s : Φ(s) ≤ c} ≤ c` for every `c`. -/
lemma stdGaussian_real_setOf_ofReal_cdf_le (c : ℝ≥0∞) :
    stdGaussian ℝ {s | ENNReal.ofReal (Φ s) ≤ c} ≤ c := by
  rcases le_or_gt 1 c with hc1 | hc1
  · exact prob_le_one.trans hc1
  · rcases eq_or_ne c 0 with rfl | hc0
    · have : {s : ℝ | ENNReal.ofReal (Φ s) ≤ 0} = ∅ :=
        eq_empty_of_forall_notMem fun s hs =>
          (ENNReal.ofReal_pos.2 (cdf_stdGaussian_pos s)).ne' (nonpos_iff_eq_zero.1 hs)
      rw [this, measure_empty]
    · obtain ⟨x, rfl⟩ := exists_ofReal_cdf_stdGaussian_eq hc0 hc1
      have hset : {s | ENNReal.ofReal (Φ s) ≤ ENNReal.ofReal (Φ x)} = Iic x := by
        ext s
        rw [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (cdf_stdGaussian_pos x).le,
          strictMono_cdf_stdGaussian.le_iff_le, mem_Iic]
      rw [hset, stdGaussian_real_Iic]

/-! ### The standard Gaussian measure on a Euclidean product -/

section Product

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- `N(0, I_{E ×₂ F}) = N(0, I_E) ⊗ N(0, I_F)` on the Euclidean product `E ×₂ F`. -/
theorem stdGaussian_withLp_prod :
    stdGaussian (WithLp 2 (E × F)) = ((stdGaussian E).prod (stdGaussian F)).map (toLp 2) := by
  refine (Measure.ext_of_charFun (funext fun t => ?_)).symm
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have h : ((‖t‖ : ℝ) : ℂ) ^ 2 = ((‖t.fst‖ : ℝ) : ℂ) ^ 2 + ((‖t.snd‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast prod_norm_sq_eq_of_L2 t
  simp only [ofLp_fst, ofLp_snd]
  rw [h]
  ring_nf

/-- Fubini for `N(0, I_{E ×₂ F})`: `γ(B) = ∫ γ_F(B_x) dγ_E(x)` with `B_x = {y : (x, y) ∈ B}`. -/
theorem stdGaussian_withLp_prod_apply {B : Set (WithLp 2 (E × F))} (hB : MeasurableSet B) :
    stdGaussian (WithLp 2 (E × F)) B
      = ∫⁻ x, stdGaussian F {y | toLp 2 (x, y) ∈ B} ∂stdGaussian E := by
  have hm : Measurable (toLp 2 : E × F → WithLp 2 (E × F)) :=
    (MeasurableEquiv.toLp 2 (E × F)).measurable
  rw [stdGaussian_withLp_prod, Measure.map_apply hm hB, Measure.prod_apply (hm hB)]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [BorelSpace F] in
lemma measurable_stdGaussian_section {B : Set (WithLp 2 (E × F))} (hB : MeasurableSet B) :
    Measurable fun x => stdGaussian F {y | toLp 2 (x, y) ∈ B} :=
  measurable_measure_prodMk_left ((MeasurableEquiv.toLp 2 (E × F)).measurable hB)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] in
lemma measurableSet_withLp_prod_section {B : Set (WithLp 2 (E × F))} (hB : MeasurableSet B)
    (x : E) :
    MeasurableSet {y : F | toLp 2 (x, y) ∈ B} :=
  measurable_prodMk_left ((MeasurableEquiv.toLp 2 (E × F)).measurable hB)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- If `(x', y') ∈ A` and `‖x − x'‖² + ‖y − y'‖² < t²` then `(x, y) ∈ Aᵗ`. -/
lemma toLp_mem_thickening_of_sq_lt {A : Set (WithLp 2 (E × F))} {x x' : E} {y y' : F} {t : ℝ}
    (hA : toLp 2 (x', y') ∈ A) (ht : 0 < t) (hd : dist x x' ^ 2 + dist y y' ^ 2 < t ^ 2) :
    toLp 2 (x, y) ∈ thickening t A :=
  mem_thickening_iff.2 ⟨_, hA, by rw [prod_dist_eq_of_L2]; exact (Real.sqrt_lt' ht).2 hd⟩

end Product

/-! ### Gaussian subgraphs -/

section Subgraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian subgraph `{(x, s) ∈ E ×₂ ℝ : Φ(s) < g(x)}` of `g : E → [0, ∞]`. When `g` takes
values in `[0, 1]`, its section at `x` is a half-line of `N(0, 1)`-measure `g(x)`. -/
def gaussianSubgraph (g : E → ℝ≥0∞) : Set (WithLp 2 (E × ℝ)) :=
  {p | ENNReal.ofReal (Φ p.snd) < g p.fst}

omit [FiniteDimensional ℝ E] in
lemma measurableSet_gaussianSubgraph {g : E → ℝ≥0∞} (hg : Measurable g) :
    MeasurableSet (gaussianSubgraph g) := by
  have h1 : Measurable fun p : WithLp 2 (E × ℝ) => ENNReal.ofReal (Φ p.snd) :=
    ENNReal.measurable_ofReal.comp
      (continuous_cdf_stdGaussian.measurable.comp (WithLp.sndL 2 ℝ E ℝ).continuous.measurable)
  have h2 : Measurable fun p : WithLp 2 (E × ℝ) => g p.fst :=
    hg.comp (WithLp.fstL 2 ℝ E ℝ).continuous.measurable
  exact measurableSet_lt h1 h2

/-- The Gaussian measure of the subgraph of `g : E → [0, 1]` is `∫ g dγ`. -/
theorem stdGaussian_gaussianSubgraph {g : E → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ x, g x ≤ 1) :
    stdGaussian (WithLp 2 (E × ℝ)) (gaussianSubgraph g) = ∫⁻ x, g x ∂stdGaussian E := by
  rw [stdGaussian_withLp_prod_apply (measurableSet_gaussianSubgraph hg)]
  exact lintegral_congr fun x => stdGaussian_real_setOf_ofReal_cdf_lt (hg1 x)

/-- **The Gaussian isoperimetric inequality for subgraphs over `E`**: the inequality of
`GaussianIsoperimetricInequality (WithLp 2 (E × ℝ))` restricted to the sets
`gaussianSubgraph g = {(x, s) : Φ(s) < g(x)}` with `g : E → [0, 1]` measurable. Its
infinitesimal (perimeter) form, for smooth `g`, is Bobkov's functional inequality
`I(E g) ≤ E √(I(g)² + |∇g|²)` on `E`, `I = φ ∘ Φ⁻¹` (S. G. Bobkov, *An isoperimetric inequality on
the discrete cube, and an elementary proof of the
isoperimetric inequality in Gauss space*, Ann. Probab. 25 (1997), 206–214). It holds because the
full isoperimetric inequality holds on `E ×₂ ℝ` (Sudakov and Tsirel'son 1974; Borell 1975;
vdV&W (2023), Corollary A.2.12, p. 611). -/
def GaussianSubgraphIsoperimetricInequality (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ ⦃g : E → ℝ≥0∞⦄, Measurable g → (∀ x, g x ≤ 1) → ∀ ⦃a t : ℝ⦄, 0 < t →
    Φ a ≤ (stdGaussian (WithLp 2 (E × ℝ))).real (gaussianSubgraph g) →
    Φ (a + t) ≤ (stdGaussian (WithLp 2 (E × ℝ))).real (thickening t (gaussianSubgraph g))

/-- The isoperimetric inequality on `E ×₂ ℝ` gives it for subgraphs over `E`. -/
theorem GaussianIsoperimetricInequality.toGaussianSubgraph
    (h : GaussianIsoperimetricInequality (WithLp 2 (E × ℝ))) :
    GaussianSubgraphIsoperimetricInequality E :=
  fun _ hg _ _ _ ht ha => h (measurableSet_gaussianSubgraph hg) ht ha

end Subgraph

/-! ### Tensorization -/

section Tensorization

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Symmetrization bound.** Let `A ⊆ E ×₂ F` be Borel, `g(x) = γ_F(A_x)` and `t > 0`. Under the
isoperimetric inequality on `F`, the `t`-enlargement of the Gaussian subgraph of `g` has
Gaussian measure at most that of `Aᵗ`. -/
theorem stdGaussian_thickening_gaussianSubgraph_le (hF : GaussianIsoperimetricInequality F)
    {A : Set (WithLp 2 (E × F))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    stdGaussian (WithLp 2 (E × ℝ))
        (thickening t (gaussianSubgraph fun x => stdGaussian F {y | toLp 2 (x, y) ∈ A}))
      ≤ stdGaussian (WithLp 2 (E × F)) (thickening t A) := by
  rw [stdGaussian_withLp_prod_apply isOpen_thickening.measurableSet,
    stdGaussian_withLp_prod_apply isOpen_thickening.measurableSet]
  refine lintegral_mono fun x => (measure_mono fun s hs => ?_).trans
    (stdGaussian_real_setOf_ofReal_cdf_le _)
  obtain ⟨p, hp, hd⟩ := mem_thickening_iff.1 hs
  set x' := p.fst
  set s' := p.snd
  have hp' : ENNReal.ofReal (Φ s') < stdGaussian F {y | toLp 2 (x', y) ∈ A} := hp
  have hdist : dist x x' ^ 2 + dist s s' ^ 2 < t ^ 2 := by
    rw [prod_dist_eq_of_L2, Real.sqrt_lt' ht] at hd
    simpa using hd
  show ENNReal.ofReal (Φ s) ≤ stdGaussian F {y | toLp 2 (x, y) ∈ thickening t A}
  rcases le_or_gt s s' with hss | hss
  · refine (ENNReal.ofReal_le_ofReal (monotone_cdf _ hss)).trans (hp'.le.trans
      (measure_mono fun y hy => toLp_mem_thickening_of_sq_lt hy ht ?_))
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    nlinarith [sq_nonneg (dist s s')]
  · have hδ : 0 < s - s' := sub_pos.2 hss
    have hiso := hF (measurableSet_withLp_prod_section hA x') hδ (a := s')
      ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hp'.le)
    rw [add_sub_cancel] at hiso
    refine (ENNReal.ofReal_le_ofReal hiso).trans ?_
    rw [ofReal_measureReal]
    refine measure_mono fun y hy => ?_
    obtain ⟨y', hy', hyd⟩ := mem_thickening_iff.1 hy
    refine toLp_mem_thickening_of_sq_lt hy' ht ?_
    have h1 : dist s s' = s - s' := by rw [Real.dist_eq, abs_of_pos hδ]
    rw [h1] at hdist
    nlinarith [dist_nonneg (x := y) (y := y')]

/-- **Tensorization of the Gaussian isoperimetric inequality.** The isoperimetric inequality for
Gaussian subgraphs over `E` (in `E ×₂ ℝ`) and the isoperimetric inequality on `F` give the
isoperimetric inequality on `E ×₂ F`: a tensorization step toward Corollary A.2.12 of vdV&W
(2023) (p. 611). The proof symmetrizes the `F`-sections of a set into half-lines of the same
Gaussian
measure; it is not the book's argument. -/
theorem GaussianSubgraphIsoperimetricInequality.withLpProd
    (hE : GaussianSubgraphIsoperimetricInequality E) (hF : GaussianIsoperimetricInequality F) :
    GaussianIsoperimetricInequality (WithLp 2 (E × F)) := by
  intro A hA a t ht ha
  set g : E → ℝ≥0∞ := fun x => stdGaussian F {y | toLp 2 (x, y) ∈ A} with hgdef
  have hg : Measurable g := measurable_stdGaussian_section hA
  have hg1 : ∀ x, g x ≤ 1 := fun x => prob_le_one
  have hS : stdGaussian (WithLp 2 (E × ℝ)) (gaussianSubgraph g)
      = stdGaussian (WithLp 2 (E × F)) A := by
    rw [stdGaussian_gaussianSubgraph hg hg1, stdGaussian_withLp_prod_apply hA]
  have hSa : Φ a ≤ (stdGaussian (WithLp 2 (E × ℝ))).real (gaussianSubgraph g) := by
    rwa [measureReal_def, hS, ← measureReal_def]
  exact (hE hg hg1 ht hSa).trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (stdGaussian_thickening_gaussianSubgraph_le hF hA ht))

/-- Tensorization with a full isoperimetric hypothesis on `E ×₂ ℝ`. -/
theorem GaussianIsoperimetricInequality.withLpProd
    (hE : GaussianIsoperimetricInequality (WithLp 2 (E × ℝ)))
    (hF : GaussianIsoperimetricInequality F) :
    GaussianIsoperimetricInequality (WithLp 2 (E × F)) :=
  hE.toGaussianSubgraph.withLpProd hF

end Tensorization

/-! ### Every dimension from dimension two -/

section Dimension

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The isoperimetric inequality depends only on the dimension. -/
theorem GaussianIsoperimetricInequality.of_finrank_eq (h : GaussianIsoperimetricInequality E)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) : GaussianIsoperimetricInequality F :=
  h.of_linearIsometryEquiv ((stdOrthonormalBasis ℝ E).repr.trans
    ((stdOrthonormalBasis ℝ F).reindex (finCongr hEF.symm)).repr.symm)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
lemma finrank_withLp_prod :
    Module.finrank ℝ (WithLp 2 (E × F)) = Module.finrank ℝ E + Module.finrank ℝ F := by
  rw [(WithLp.linearEquiv 2 ℝ (E × F)).finrank_eq, Module.finrank_prod]

/-- **Corollary A.2.12 in every dimension, from subgraphs in the plane** (vdV&W (2023), p. 611).
The isoperimetric inequality for the Gaussian subgraphs `{(x, s) ∈ ℝ² : Φ(s) < g(x)}`
(`GaussianSubgraphIsoperimetricInequality ℝ`) gives the Gaussian isoperimetric inequality on
every finite-dimensional real inner product space: by induction on the dimension with
`GaussianSubgraphIsoperimetricInequality.withLpProd` (`ℝⁿ⁺¹ = ℝ ×₂ ℝⁿ`), starting from
dimension `0`. The hypothesis is true (Sudakov and Tsirel'son 1974; Borell 1975) and is proved as
`gaussianSubgraphIsoperimetricInequality_real` in `EmpiricalProcess.Probability.BobkovSets`. -/
theorem GaussianSubgraphIsoperimetricInequality.gaussianIsoperimetricInequalityEuclidean
    (h : GaussianSubgraphIsoperimetricInequality ℝ) : GaussianIsoperimetricInequalityEuclidean := by
  intro n
  induction n with
  | zero => exact gaussianIsoperimetricInequality_of_subsingleton
  | succ n ih =>
    refine (h.withLpProd ih).of_finrank_eq ?_
    rw [finrank_withLp_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, add_comm]

/-- The subgraph inequality over `ℝ` gives the isoperimetric inequality on every `E`. The hypothesis
is true (Sudakov and Tsirel'son 1974; Borell 1975); it is proved in
`EmpiricalProcess.Probability.BobkovSets`. -/
theorem GaussianSubgraphIsoperimetricInequality.gaussianIsoperimetricInequality
    (h : GaussianSubgraphIsoperimetricInequality ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    GaussianIsoperimetricInequality E :=
  h.gaussianIsoperimetricInequalityEuclidean.gaussianIsoperimetricInequality E

/-- **Corollary A.2.12 in every dimension from dimension two** (vdV&W (2023), p. 611): the Gaussian
isoperimetric inequality on `ℝ²` gives it on `ℝⁿ` for every `n`. The hypothesis is true (Sudakov and
Tsirel'son 1974; Borell 1975); it is proved in `EmpiricalProcess.Probability.BobkovSets`. -/
theorem gaussianIsoperimetricInequalityEuclidean_of_two
    (h2 : GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2))) :
    GaussianIsoperimetricInequalityEuclidean := by
  refine GaussianSubgraphIsoperimetricInequality.gaussianIsoperimetricInequalityEuclidean
    (GaussianIsoperimetricInequality.toGaussianSubgraph (h2.of_finrank_eq ?_))
  rw [finrank_withLp_prod, Module.finrank_self, finrank_euclideanSpace_fin]

/-- The subgraph inequality over `ℝ` is equivalent to the isoperimetric inequality on `ℝ²`. -/
theorem gaussianSubgraphIsoperimetricInequality_real_iff_two :
    GaussianSubgraphIsoperimetricInequality ℝ ↔
      GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun h => h.gaussianIsoperimetricInequality _, fun h2 =>
    GaussianIsoperimetricInequality.toGaussianSubgraph (h2.of_finrank_eq (by
      rw [finrank_withLp_prod, Module.finrank_self, finrank_euclideanSpace_fin]))⟩

/-- The isoperimetric inequality holds in every dimension iff it holds in dimension `2`. -/
theorem gaussianIsoperimetricInequalityEuclidean_iff_two :
    GaussianIsoperimetricInequalityEuclidean ↔
      GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun h => h 2, gaussianIsoperimetricInequalityEuclidean_of_two⟩

/-- The isoperimetric inequality in dimension `2` gives it on every finite-dimensional real inner
product space. The hypothesis is true (Sudakov and Tsirel'son 1974; Borell 1975); it is proved in
`EmpiricalProcess.Probability.BobkovSets`. -/
theorem gaussianIsoperimetricInequality_of_two
    (h2 : GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2))) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : GaussianIsoperimetricInequality E :=
  (gaussianIsoperimetricInequalityEuclidean_of_two h2).gaussianIsoperimetricInequality E

end Dimension

/-! ### Consequences under the two-dimensional hypothesis -/

section Consequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {L : ℝ≥0}

/-- **Corollary A.2.12, final statement, from dimension two** (vdV&W (2023), p. 611): under the
isoperimetric inequality on `ℝ²`, `γ(A) ≥ 1/2` implies `γ(Aᵗ) ≥ Φ(t)` for every `t > 0`. The
hypothesis is true (Sudakov and Tsirel'son 1974; Borell 1975); it is proved in
`EmpiricalProcess.Probability.BobkovSets`. -/
theorem cdf_le_of_half_le_of_two (h2 : GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2)))
    {A : Set E} (hA : MeasurableSet A) (hhalf : 2⁻¹ ≤ (stdGaussian E).real A) {t : ℝ}
    (ht : 0 < t) : Φ t ≤ (stdGaussian E).real (thickening t A) :=
  (gaussianIsoperimetricInequality_of_two h2 E).cdf_le_of_half_le hA hhalf ht

/-- **Lemma A.2.2, first inequality, from dimension two** (vdV&W (2023), p. 604): under the
isoperimetric inequality on `ℝ²`, for `F : E → ℝ` `L`-Lipschitz and `m` with `P(F(X) ≤ m) ≥ 1/2`,
`P(F(X) − m ≥ t) ≤ ½ exp(−t²/(2L²))` for `t > 0`. The hypothesis is true (Sudakov and Tsirel'son
1974; Borell 1975); it is proved in `EmpiricalProcess.Probability.BobkovSets`. -/
theorem measure_le_sub_median_le_half_exp_of_lipschitzWith_of_two
    (h2 : GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2))) (hF : LipschitzWith L F)
    {m t : ℝ} (hm : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m}) (ht : 0 < t) :
    stdGaussian E {x | m + t ≤ F x} ≤ ENNReal.ofReal (2⁻¹ * rexp (-(t ^ 2 / (2 * L ^ 2)))) :=
  measure_le_sub_median_le_half_exp_of_lipschitzWith (gaussianIsoperimetricInequality_of_two h2 E)
    hF hm ht

/-- **Lemma A.2.2, two-sided form, from dimension two**: under the isoperimetric inequality on `ℝ²`,
for a median `m` of `F(X)`, `P(|F(X) − m| ≥ t) ≤ exp(−t²/(2L²))` for `t > 0`. The hypothesis is true
(Sudakov and Tsirel'son 1974; Borell 1975); it is proved in
`EmpiricalProcess.Probability.BobkovSets`. -/
theorem measure_le_abs_sub_median_le_exp_of_lipschitzWith_of_two
    (h2 : GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2))) (hF : LipschitzWith L F)
    {m t : ℝ} (hm₁ : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m}) (hm₂ : 2⁻¹ ≤ stdGaussian E {x | m ≤ F x})
    (ht : 0 < t) :
    stdGaussian E {x | t ≤ |F x - m|} ≤ ENNReal.ofReal (rexp (-(t ^ 2 / (2 * L ^ 2)))) :=
  measure_le_abs_sub_median_le_exp_of_lipschitzWith (gaussianIsoperimetricInequality_of_two h2 E)
    hF hm₁ hm₂ ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Type*}

/-- **Proposition A.2.1, first inequality, from dimension two** (vdV&W (2023), p. 603): under the
isoperimetric inequality on `ℝ²`, for a Gaussian process on a countable nonempty index set with `Var
Xₜ ≤ σ²` and `‖X‖ = supₜ |Xₜ| < ∞` a.s., and a median `m` of `‖X‖`, `P(|‖X‖ − m| ≥ u) ≤
exp(−u²/(2σ²))` for `u > 0`. The hypothesis is true (Sudakov and Tsirel'son 1974; Borell 1975); it
is proved in `EmpiricalProcess.Probability.BobkovSets`. -/
theorem measure_le_abs_iSup_abs_sub_median_le_exp_of_two [Countable T] [Nonempty T]
    (h2 : GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin 2))) {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {m : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | (⨆ t, |X t ω|) ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, |X t ω|}) {u : ℝ}
    (hu : 0 < u) :
    P {ω | u ≤ |(⨆ t, |X t ω|) - m|} ≤ ENNReal.ofReal (rexp (-(u ^ 2 / (2 * σ ^ 2)))) :=
  measure_le_abs_iSup_abs_sub_median_le_exp (gaussianIsoperimetricInequalityEuclidean_of_two h2)
    hX hσ hbdd hm₁ hm₂ hu

end Consequences

/-! ### A dimension-free isoperimetric-type bound without hypotheses -/

section DimensionFree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A weak isoperimetric inequality in every dimension, unconditionally.** For every set
`A ⊆ E` with `γ(A) > 0`, writing `m = √(2 log(1/γ(A)))`,
`γ(Aᵗ) ≥ 1 − exp(−(t − m)²/2)` for every `t ≥ m`.

This is weaker than Corollary A.2.12 of vdV&W (2023), p. 611 (which gives
`γ(Aᵗ) ≥ Φ(Φ⁻¹(γ(A)) + t)`), but needs no hypothesis: it follows from the concentration of the
`1`-Lipschitz function `d(·, A)` about its mean with the sharp constant (Lemma A.2.2, second
inequality, p. 604, proved as
`GaussianConcentrationSharp.measure_le_sub_integral_le_of_lipschitzWith_sharp`). The lower tail and
`d = 0` on `A`
bound the mean by `m`; the upper tail bounds `γ{d ≥ t}`. -/
theorem one_sub_exp_le_stdGaussian_real_thickening {A : Set E}
    (hpos : 0 < (stdGaussian E).real A) {t : ℝ}
    (ht : √(2 * Real.log ((stdGaussian E).real A)⁻¹) ≤ t) :
    1 - rexp (-((t - √(2 * Real.log ((stdGaussian E).real A)⁻¹)) ^ 2 / 2))
      ≤ (stdGaussian E).real (thickening t A) := by
  set γ := stdGaussian E
  set m := √(2 * Real.log (γ.real A)⁻¹)
  have hne : A.Nonempty := nonempty_of_measure_ne_zero
    (fun h => hpos.ne' (by rw [measureReal_def, h, ENNReal.toReal_zero]))
  set d : E → ℝ := fun x => infDist x A
  have hd : LipschitzWith 1 d := lipschitz_infDist_pt A
  set μ := ∫ x, d x ∂γ
  have hμ0 : 0 ≤ μ := integral_nonneg fun x => infDist_nonneg
  -- the mean is at most `m`
  have hlow := GaussianConcentrationSharp.measure_sub_integral_le_neg_le_of_lipschitzWith_sharp
    hd hμ0
  have hA : γ A ≤ ENNReal.ofReal (rexp (-(μ ^ 2 / 2))) := by
    refine (measure_mono fun x hx => ?_).trans (le_of_le_of_eq hlow (by simp))
    show d x - μ ≤ -μ
    simp [d, infDist_zero_of_mem hx]
  have hA' : γ.real A ≤ rexp (-(μ ^ 2 / 2)) :=
    ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hA
  have hμm : μ ≤ m := by
    refine (le_abs_self μ).trans (Real.abs_le_sqrt ?_)
    have := (Real.log_le_iff_le_exp hpos).2 hA'
    rw [Real.log_inv]
    linarith
  -- the upper tail
  have hup := GaussianConcentrationSharp.measure_le_sub_integral_le_of_lipschitzWith_sharp
    hd (t := t - μ) (by linarith)
  have hc : γ (thickening t A)ᶜ ≤ ENNReal.ofReal (rexp (-((t - m) ^ 2 / 2))) := by
    refine (measure_mono fun x hx => ?_).trans (hup.trans (ENNReal.ofReal_le_ofReal ?_))
    · have : t ≤ d x := by
        by_contra h
        exact hx ((mem_thickening_iff_infDist_lt hne).2 (not_le.1 h))
      show t - μ ≤ d x - μ
      linarith
    · simp only [NNReal.coe_one, one_pow, mul_one, exp_le_exp, neg_le_neg_iff]
      have h1 : 0 ≤ t - m := sub_nonneg.2 ht
      have h2 : t - m ≤ t - μ := by linarith
      have := pow_le_pow_left₀ h1 h2 2
      linarith
  have hc' : γ.real (thickening t A)ᶜ ≤ rexp (-((t - m) ^ 2 / 2)) :=
    ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hc
  rw [probReal_compl_eq_one_sub isOpen_thickening.measurableSet] at hc'
  linarith

/-- **The weak isoperimetric inequality for sets of measure at least `1/2`**: if
`γ(A) ≥ 1/2` then `γ(Aᵗ) ≥ 1 − exp(−(t − √(2 log 2))²/2)` for every `t ≥ √(2 log 2)`. Compare
Corollary A.2.12 of vdV&W (2023), p. 611, which gives `γ(Aᵗ) ≥ Φ(t) ≥ 1 − ½ exp(−t²/2)`. -/
theorem one_sub_exp_le_stdGaussian_real_thickening_of_half_le {A : Set E}
    (hhalf : 2⁻¹ ≤ (stdGaussian E).real A) {t : ℝ} (ht : √(2 * Real.log 2) ≤ t) :
    1 - rexp (-((t - √(2 * Real.log 2)) ^ 2 / 2)) ≤ (stdGaussian E).real (thickening t A) := by
  have hpos : 0 < (stdGaussian E).real A := lt_of_lt_of_le (by norm_num) hhalf
  have hm : √(2 * Real.log ((stdGaussian E).real A)⁻¹) ≤ √(2 * Real.log 2) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine Real.log_le_log (inv_pos.2 hpos) ?_
    rw [inv_le_comm₀ hpos (by norm_num)]
    exact hhalf
  refine le_trans ?_ (one_sub_exp_le_stdGaussian_real_thickening hpos (hm.trans ht))
  have h1 : 0 ≤ t - √(2 * Real.log 2) := sub_nonneg.2 ht
  have h2 : t - √(2 * Real.log 2) ≤ t - √(2 * Real.log ((stdGaussian E).real A)⁻¹) := by
    linarith
  have := pow_le_pow_left₀ h1 h2 2
  have : rexp (-((t - √(2 * Real.log ((stdGaussian E).real A)⁻¹)) ^ 2 / 2))
      ≤ rexp (-((t - √(2 * Real.log 2)) ^ 2 / 2)) := exp_le_exp.2 (by linarith)
  linarith

end DimensionFree

/-! ### Non-vacuity -/

section Examples

/-- The subgraph inequality over a zero-dimensional space holds (the plane `E ×₂ ℝ` is then a
line). -/
theorem gaussianSubgraphIsoperimetricInequality_of_finrank_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hE : Module.finrank ℝ E = 0) : GaussianSubgraphIsoperimetricInequality E :=
  GaussianIsoperimetricInequality.toGaussianSubgraph
    (gaussianIsoperimetricInequality_real.of_finrank_eq
      (by rw [finrank_withLp_prod, hE, Module.finrank_self, zero_add]))

/-- Non-vacuity of the tensorization theorem: both hypotheses hold for `E = ℝ⁰` and `F = ℝ`, and
the conclusion is the isoperimetric inequality on the line `ℝ⁰ ×₂ ℝ`. -/
example : GaussianIsoperimetricInequality (WithLp 2 (EuclideanSpace ℝ (Fin 0) × ℝ)) :=
  (gaussianSubgraphIsoperimetricInequality_of_finrank_eq_zero
    finrank_euclideanSpace_fin).withLpProd gaussianIsoperimetricInequality_real

/-- Non-vacuity of the dimension-free bound: the half-space `{x₁ ≤ 0}` of `ℝ²` has measure `1/2`,
so its `t`-enlargement has measure at least `1 − exp(−(t − √(2 log 2))²/2)`. -/
example {t : ℝ} (ht : √(2 * Real.log 2) ≤ t) :
    1 - rexp (-((t - √(2 * Real.log 2)) ^ 2 / 2)) ≤ (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
      (thickening t {x | ⟪x, EuclideanSpace.single 0 1⟫_ℝ ≤ 0}) := by
  refine one_sub_exp_le_stdGaussian_real_thickening_of_half_le ?_ ht
  rw [stdGaussian_real_setOf_inner_le (by simp), zero_div, cdf_stdGaussian_zero]

end Examples

end GaussianIsoperimetry
end EmpiricalProcess
