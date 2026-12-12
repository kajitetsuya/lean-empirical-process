/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.BobkovLipschitz

/-!
# The Gaussian isoperimetric inequality from Bobkov's functional inequality

van der Vaart and Wellner (2023), Appendix A.2, Corollary A.2.12 (p. 611), the Gaussian
isoperimetric inequality, proved along the route of S. G. Bobkov, *An isoperimetric inequality on
the discrete cube, and an elementary proof of the isoperimetric inequality in Gauss space*, Ann.
Probab. 25 (1997), 206–214. Throughout `Φ` and `φ` are the distribution function and the density
of `N(0, 1)`, `Φ⁻¹` is its quantile function, `I = φ ∘ Φ⁻¹` is the Gaussian isoperimetric profile,
`γ₁ = N(0, 1)`, `γ₂ = N(0, I₂)` is the standard Gaussian measure on the Euclidean plane
`ℝ ×₂ ℝ = WithLp 2 (ℝ × ℝ)`, and `Aᵗ = {p : d(p, A) < t}` is the open `t`-enlargement of `A`.

## Main results

* `planeSubgraph u = {(x, s) : s < u(x)}`, the strict subgraph of `u : ℝ → ℝ` in the plane;
  `stdGaussian_real_planeSubgraph`: `γ₂(planeSubgraph u) = ∫ Φ(u) dγ₁`.
* `thickening_planeSubgraph`: the `t`-enlargement of `planeSubgraph u` is the subgraph of the
  semicircle sup-convolution `u_t(x) = sup_{|y| < t} (u(x + y) + √(t² − y²))`
  (`semicircleSupConv`), which is `K`-Lipschitz when `u` is.
* `exists_add_mul_le_stdGaussian_thickening_planeSubgraph` (**perimeter inequality**): for a
  Lipschitz `u` and `T = planeSubgraph u`, the upper right Dini derivative of `h ↦ γ₂(Tʰ)` at `0`
  is at least `I(γ₂(T))`.
* `add_le_of_forall_exists_add_mul_le` (**integration of a Dini inequality**): a monotone
  `W` whose upper right Dini derivative is at least `1` on `[0, b)` satisfies
  `W(0) + b ≤ W(b)`; jumps are allowed.
* `cdf_add_le_stdGaussian_thickening_planeSubgraph` (**isoperimetry for Lipschitz subgraphs**):
  `γ₂(T) ≥ Φ(a)` implies `γ₂(Tᵗ) ≥ Φ(a + t)` for `T = planeSubgraph u`, `u` Lipschitz.
* `gaussianSubgraphIsoperimetricInequality_real`: `GaussianSubgraphIsoperimetricInequality ℝ`,
  the isoperimetric inequality for all Gaussian subgraphs `{(x, s) : Φ(s) < g(x)}` with
  `g : ℝ → [0, 1]` measurable.
* `gaussianIsoperimetricInequality` (**Corollary A.2.12**, p. 611): the Gaussian isoperimetric
  inequality on every finite-dimensional real inner product space,
  unconditionally (no isoperimetric hypothesis), and
  `gaussianIsoperimetricInequalityEuclidean`.
* Unconditional forms of the median results: `cdf_le_stdGaussian_real_thickening_of_half_le`
  (Corollary A.2.12, final statement), `stdGaussian_le_sub_median_le_half_exp` and
  `stdGaussian_le_abs_sub_median_le_exp` (Lemma A.2.2, first inequality, p. 604),
  `measure_le_abs_iSup_abs_sub_median_le_exp_of_isGaussianProcess` (Proposition A.2.1, first
  inequality, p. 603).

## Method

* **Perimeter.** For `u` Lipschitz, at a point `x` where `u` is differentiable with
  `u'(x) = p`, the point `x + hθ`, `θ = p/√(1 + p²)`, shows that the section of `Tʰ` over `x`
  contains `{s < u(x + hθ) + h√(1 − θ²)}`, and `u(x + hθ) + h√(1 − θ²) = u(x) + h√(1 + p²) + o(h)`.
  By Fubini and Fatou's lemma, `liminf_{h ↓ 0} (γ₂(Tʰ) − γ₂(T))/h ≥ ∫ φ(u) √(1 + u'²) dγ₁`, which
  is at least `I(γ₂(T))` by Bobkov's inequality for Lipschitz functions
  (`gaussianIsoperimetricProfile_integral_cdf_comp_le`).
* **Integration.** With `V(s) = γ₂(Tˢ)` and `W = Φ⁻¹ ∘ V`, every `Tˢ` is again the subgraph of a
  Lipschitz function and `(Tˢ)ʰ ⊆ Tˢ⁺ʰ`, so the perimeter inequality at `Tˢ` and the expansion
  `Φ(w + k) ≤ Φ(w) + φ(w) k + k²` (`φ` is `1`-Lipschitz) give
  `W(s + h) ≥ W(s) + (1 − ε) h` for arbitrarily small `h > 0`. A monotone function with this
  property satisfies `W(t) ≥ W(0) + t`.
* **Approximation.** For a measurable `g : ℝ → [0, 1]` and `S = {Φ(s) < g(x)}`, clamping
  `Φ⁻¹ ∘ g` to `[−M, M]` gives a bounded `ũ` with `planeSubgraph ũ ⊆ S ∪ {s < −M}`; its
  `ρ`-sup-convolution `v` is lower semicontinuous, and the inf-convolutions
  `w_n(x) = inf_z (v(z) + n|x − z|)` are `n`-Lipschitz and increase to `v`. Applying the Lipschitz
  case to `w_n` with `t − ρ` and letting `n → ∞`, `M → ∞`, `ρ → 0` gives the inequality for `S`.
* **All dimensions.** The subgraph inequality over `ℝ` gives the isoperimetric inequality in every
  dimension by the tensorization in `EmpiricalProcess.Probability.GaussianIsoperimetryHigher`.

## Deviations from the source

The book proves Corollary A.2.12 from the Ehrhard–Latała–Borell inequality (Proposition A.2.7,
pp. 607–609). Here it is proved from Bobkov's functional inequality in dimension one, through
subgraphs in the plane and Gaussian symmetrization; Bobkov derives the set inequality from the
functional inequality in every dimension at once, applied to Lipschitz approximations of
indicator functions.
-/

namespace EmpiricalProcess
namespace GaussianIsoperimetry

open MeasureTheory ProbabilityTheory Real Set Filter Metric WithLp
open scoped Topology ENNReal NNReal

/-- `Φ`, the distribution function of `N(0, 1)`. -/
local notation "Φ" => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-- `φ`, the density of `N(0, 1)`. -/
local notation "φ" => ProbabilityTheory.gaussianPDFReal 0 1

/-- `I`, the Gaussian isoperimetric profile. -/
local notation "𝓘" => gaussianIsoperimetricProfile

/-- `γ₂`, the standard Gaussian measure on the Euclidean plane. -/
local notation "γ₂" => stdGaussian (WithLp 2 (ℝ × ℝ))

/-! ### Subgraphs in the plane -/

/-- The strict subgraph `{(x, s) : s < u(x)}` of `u : ℝ → ℝ` in the Euclidean plane. -/
def planeSubgraph (u : ℝ → ℝ) : Set (WithLp 2 (ℝ × ℝ)) :=
  {p | p.snd < u p.fst}

lemma gaussianSubgraph_ofReal_cdf (u : ℝ → ℝ) :
    gaussianSubgraph (fun x => ENNReal.ofReal (Φ (u x))) = planeSubgraph u := by
  ext p
  simp only [gaussianSubgraph, planeSubgraph, mem_ofPred_eq]
  rw [ENNReal.ofReal_lt_ofReal_iff (cdf_stdGaussian_pos _), strictMono_cdf_stdGaussian.lt_iff_lt]

/-- `γ₂(planeSubgraph u) = ∫ Φ(u) dγ₁`. -/
lemma stdGaussian_real_planeSubgraph {u : ℝ → ℝ} (hu : Measurable u) :
    (γ₂).real (planeSubgraph u) = ∫ x, Φ (u x) ∂gaussianReal 0 1 := by
  have hm : Measurable fun x => Φ (u x) := continuous_cdf_stdGaussian.measurable.comp hu
  rw [measureReal_def, ← gaussianSubgraph_ofReal_cdf, stdGaussian_gaussianSubgraph
    hm.ennreal_ofReal (fun x => ENNReal.ofReal_le_one.2 (cdf_le_one _ _)), stdGaussian_real,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => cdf_nonneg _ _)
      hm.aestronglyMeasurable]

lemma integrable_cdf_comp {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℝ → ℝ} (hu : Measurable u) :
    Integrable (fun x => Φ (u x)) μ :=
  (integrable_const 1).mono' (continuous_cdf_stdGaussian.measurable.comp hu).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)

lemma integral_cdf_comp_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ → ℝ}
    (hu : Measurable u) : 0 < ∫ x, Φ (u x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => cdf_nonneg _ _) (integrable_cdf_comp hu)]
  have : Function.support (fun x => Φ (u x)) = univ :=
    eq_univ_of_forall fun x => (cdf_stdGaussian_pos _).ne'
  rw [this, measure_univ]
  exact one_pos

lemma integral_cdf_comp_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ → ℝ}
    (hu : Measurable u) : ∫ x, Φ (u x) ∂μ < 1 := by
  have h : 0 < ∫ x, (1 - Φ (u x)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.2 (cdf_le_one _ _))
      ((integrable_const 1).sub (integrable_cdf_comp hu))]
    have : Function.support (fun x => 1 - Φ (u x)) = univ :=
      eq_univ_of_forall fun x => (sub_pos.2 (cdf_stdGaussian_lt_one _)).ne'
    rw [this, measure_univ]
    exact one_pos
  rw [integral_sub (integrable_const 1) (integrable_cdf_comp hu)] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  linarith

/-! ### Enlargements of subgraphs -/

/-- If `|y| < t` and `s < u(x + y) + √(t² − y²)` then `(x, s)` lies in the `t`-enlargement of the
subgraph of `u`. -/
lemma toLp_mem_thickening_planeSubgraph {u : ℝ → ℝ} {t x s y : ℝ} (hy : |y| < t)
    (hs : s < u (x + y) + √(t ^ 2 - y ^ 2)) :
    toLp 2 (x, s) ∈ thickening t (planeSubgraph u) := by
  have ht : 0 < t := (abs_nonneg y).trans_lt hy
  have hy2 : y ^ 2 < t ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hy (abs_nonneg _) two_ne_zero
  have hdx : dist x (x + y) ^ 2 = y ^ 2 := by
    rw [Real.dist_eq, sq_abs]; ring
  by_cases hsu : s < u (x + y)
  · refine toLp_mem_thickening_of_sq_lt (x' := x + y) (y' := s) hsu ht ?_
    rw [hdx, dist_self]
    simpa using hy2
  · push Not at hsu
    set r := √(t ^ 2 - y ^ 2) with hr
    have hr2 : r ^ 2 = t ^ 2 - y ^ 2 := sq_sqrt (by linarith)
    set d := s - u (x + y) with hd
    have hd0 : 0 ≤ d := by rw [hd]; linarith
    have hdr : d < r := by rw [hd]; linarith
    refine toLp_mem_thickening_of_sq_lt (x' := x + y) (y' := u (x + y) - (r - d) / 2)
      (show u (x + y) - (r - d) / 2 < u (x + y) by linarith) ht ?_
    rw [hdx, Real.dist_eq, show s - (u (x + y) - (r - d) / 2) = (r + d) / 2 by rw [hd]; ring,
      sq_abs]
    nlinarith

/-- A point of the `t`-enlargement of the subgraph of `u` lies below
`u(x + y) + √(t² − y²)` for some `|y| < t`. -/
lemma exists_lt_of_mem_thickening_planeSubgraph {u : ℝ → ℝ} {t : ℝ} {p : WithLp 2 (ℝ × ℝ)}
    (hp : p ∈ thickening t (planeSubgraph u)) :
    ∃ y ∈ Ioo (-t) t, p.snd < u (p.fst + y) + √(t ^ 2 - y ^ 2) := by
  obtain ⟨q, hq, hd⟩ := mem_thickening_iff.1 hp
  rw [prod_dist_eq_of_L2, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at hd
  have ht : 0 < t := (sqrt_nonneg _).trans_lt hd
  rw [Real.sqrt_lt' ht] at hd
  have hq' : q.snd < u q.fst := hq
  refine ⟨q.fst - p.fst, ⟨by nlinarith [sq_nonneg (p.snd - q.snd)],
    by nlinarith [sq_nonneg (p.snd - q.snd)]⟩, ?_⟩
  rw [add_sub_cancel]
  by_cases hs : p.snd ≤ q.snd
  · linarith [sqrt_nonneg (t ^ 2 - (q.fst - p.fst) ^ 2)]
  · push Not at hs
    have : p.snd - q.snd < √(t ^ 2 - (q.fst - p.fst) ^ 2) :=
      (Real.lt_sqrt (by linarith)).2 (by nlinarith)
    linarith

/-- The enlargement of the half-plane `{s < c}` lies in `{s < c + r}`. -/
lemma thickening_planeSubgraph_const_subset (c r : ℝ) :
    thickening r (planeSubgraph fun _ => c) ⊆ planeSubgraph fun _ => c + r := by
  intro p hp
  obtain ⟨y, hy, hlt⟩ := exists_lt_of_mem_thickening_planeSubgraph hp
  have hr : 0 ≤ r := by linarith [hy.1, hy.2]
  have : √(r ^ 2 - y ^ 2) ≤ r := by
    rw [show r = √(r ^ 2) from (sqrt_sq hr).symm]
    rw [sqrt_sq hr]
    exact (sqrt_le_sqrt (by nlinarith : r ^ 2 - y ^ 2 ≤ r ^ 2)).trans_eq (sqrt_sq hr)
  show p.snd < c + r
  linarith

/-! ### The semicircle sup-convolution -/

/-- The **semicircle sup-convolution** `u_t(x) = sup_{|y| < t} (u(x + y) + √(t² − y²))`, whose
subgraph is the `t`-enlargement of the subgraph of `u` (`thickening_planeSubgraph`). -/
noncomputable def semicircleSupConv (t : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨆ y : Ioo (-t) t, u (x + y) + √(t ^ 2 - (y : ℝ) ^ 2)

lemma nonempty_Ioo_neg {t : ℝ} (ht : 0 < t) : Nonempty (Ioo (-t) t) :=
  ⟨⟨0, neg_lt_zero.2 ht, ht⟩⟩

/-- The `t`-enlargement of the subgraph of `u` is the subgraph of the semicircle
sup-convolution `u_t`, provided the suprema defining `u_t` are finite. -/
theorem thickening_planeSubgraph {u : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hbdd : ∀ x, BddAbove (range fun y : Ioo (-t) t => u (x + y) + √(t ^ 2 - (y : ℝ) ^ 2))) :
    thickening t (planeSubgraph u) = planeSubgraph (semicircleSupConv t u) := by
  have := nonempty_Ioo_neg ht
  ext p
  constructor
  · intro hp
    obtain ⟨y, hy, hlt⟩ := exists_lt_of_mem_thickening_planeSubgraph hp
    exact hlt.trans_le (le_ciSup (hbdd p.fst) ⟨y, hy⟩)
  · intro hp
    obtain ⟨⟨y, hy⟩, hlt⟩ :=
      exists_lt_of_lt_ciSup (show p.snd < semicircleSupConv t u p.fst from hp)
    have e : toLp 2 (p.fst, p.snd) = p := rfl
    rw [← e]
    exact toLp_mem_thickening_planeSubgraph (abs_lt.2 hy) hlt

lemma sqrt_sq_sub_sq_le {t y : ℝ} (ht : 0 ≤ t) : √(t ^ 2 - y ^ 2) ≤ t :=
  (sqrt_le_sqrt (by nlinarith : t ^ 2 - y ^ 2 ≤ t ^ 2)).trans_eq (sqrt_sq ht)

lemma bddAbove_semicircle_of_lipschitzWith {K : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzWith K u)
    (t x : ℝ) : BddAbove (range fun y : Ioo (-t) t => u (x + y) + √(t ^ 2 - (y : ℝ) ^ 2)) := by
  refine ⟨u x + K * t + t, ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  have ht : 0 ≤ t := by linarith [hy.1, hy.2]
  have h1 := hu.le_add_mul (x + y) x
  rw [Real.dist_eq, add_sub_cancel_left] at h1
  have h2 : (K : ℝ) * |y| ≤ K * t :=
    mul_le_mul_of_nonneg_left (abs_le.2 ⟨hy.1.le, hy.2.le⟩) (NNReal.coe_nonneg K)
  have h3 := sqrt_sq_sub_sq_le (y := y) ht
  dsimp only
  linarith

lemma bddAbove_semicircle_of_le {u : ℝ → ℝ} {B : ℝ} (hB : ∀ x, u x ≤ B) (t x : ℝ) :
    BddAbove (range fun y : Ioo (-t) t => u (x + y) + √(t ^ 2 - (y : ℝ) ^ 2)) := by
  refine ⟨B + t, ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  have ht : 0 ≤ t := by linarith [hy.1, hy.2]
  have := sqrt_sq_sub_sq_le (y := y) ht
  dsimp only
  linarith [hB (x + y)]

/-- The semicircle sup-convolution of a `K`-Lipschitz function is `K`-Lipschitz. -/
theorem lipschitzWith_semicircleSupConv {K : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzWith K u) {t : ℝ}
    (ht : 0 < t) : LipschitzWith K (semicircleSupConv t u) := by
  have := nonempty_Ioo_neg ht
  refine LipschitzWith.of_le_add_mul K fun x x' => ciSup_le fun y => ?_
  have h1 := hu.le_add_mul (x + y) (x' + y)
  rw [dist_add_right] at h1
  have h2 := le_ciSup (bddAbove_semicircle_of_lipschitzWith hu t x') y
  simp only [semicircleSupConv] at h2 ⊢
  linarith

lemma add_le_semicircleSupConv {u : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hbdd : ∀ x, BddAbove (range fun y : Ioo (-t) t => u (x + y) + √(t ^ 2 - (y : ℝ) ^ 2)))
    (x : ℝ) : u x + t ≤ semicircleSupConv t u x := by
  have := le_ciSup (hbdd x) ⟨0, neg_lt_zero.2 ht, ht⟩
  simpa [semicircleSupConv, sqrt_sq ht.le] using this

/-- The semicircle sup-convolution is lower semicontinuous: its subgraph is open. -/
theorem lowerSemicontinuous_semicircleSupConv {u : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hbdd : ∀ x, BddAbove (range fun y : Ioo (-t) t => u (x + y) + √(t ^ 2 - (y : ℝ) ^ 2))) :
    LowerSemicontinuous (semicircleSupConv t u) := by
  intro x s hs
  have hmem : toLp 2 (x, s) ∈ thickening t (planeSubgraph u) := by
    rw [thickening_planeSubgraph ht hbdd]; exact hs
  have hopen : IsOpen ((fun x' : ℝ => toLp 2 (x', s)) ⁻¹' thickening t (planeSubgraph u)) :=
    isOpen_thickening.preimage (by fun_prop)
  filter_upwards [hopen.mem_nhds hmem] with x' hx'
  rw [mem_preimage, thickening_planeSubgraph ht hbdd] at hx'
  exact hx'

/-! ### Lipschitz minorants by inf-convolution -/

/-- The inf-convolution `inf_z (v(z) + n |x − z|)`, an `n`-Lipschitz minorant of `v` when `v` is
bounded below (`lipschitzWith_infConvAbs`, `infConvAbs_le`). -/
noncomputable def infConvAbs (n : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨅ z, v z + n * |x - z|

section InfConv

variable {v : ℝ → ℝ} {B : ℝ}

lemma bddBelow_infConvAbs (hB : ∀ z, B ≤ v z) {n : ℝ} (hn : 0 ≤ n) (x : ℝ) :
    BddBelow (range fun z => v z + n * |x - z|) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨z, rfl⟩
  have := mul_nonneg hn (abs_nonneg (x - z))
  linarith [hB z]

lemma infConvAbs_le (hB : ∀ z, B ≤ v z) {n : ℝ} (hn : 0 ≤ n) (x : ℝ) :
    infConvAbs n v x ≤ v x :=
  (ciInf_le (bddBelow_infConvAbs hB hn x) x).trans_eq (by simp)

lemma le_infConvAbs (hB : ∀ z, B ≤ v z) {n : ℝ} (hn : 0 ≤ n) (x : ℝ) : B ≤ infConvAbs n v x :=
  le_ciInf fun z => by
    have := mul_nonneg hn (abs_nonneg (x - z))
    linarith [hB z]

/-- The inf-convolution with slope `n` is `n`-Lipschitz. -/
theorem lipschitzWith_infConvAbs (hB : ∀ z, B ≤ v z) (n : ℝ≥0) :
    LipschitzWith n (infConvAbs n v) := by
  refine LipschitzWith.of_le_add_mul n fun x y => ?_
  have : infConvAbs n v x - n * dist x y ≤ infConvAbs n v y := le_ciInf fun z => by
    show infConvAbs n v x - n * dist x y ≤ v z + n * |y - z|
    have h1 : infConvAbs n v x ≤ v z + n * |x - z| :=
      ciInf_le (bddBelow_infConvAbs hB (NNReal.coe_nonneg n) x) z
    have h2 : |x - z| ≤ dist x y + |y - z| := by
      rw [Real.dist_eq]
      calc |x - z| = |(x - y) + (y - z)| := by ring_nf
        _ ≤ |x - y| + |y - z| := abs_add_le _ _
    have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg n)
    rw [mul_add] at h3
    linarith
  linarith

/-- The inf-convolutions of a lower semicontinuous function bounded below increase to it. -/
theorem tendsto_infConvAbs (hv : LowerSemicontinuous v) (hB : ∀ z, B ≤ v z) (x : ℝ) :
    Tendsto (fun n : ℕ => infConvAbs n v x) atTop (𝓝 (v x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (hv x (v x - ε / 2) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt ((v x - B) / r)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlow : v x - ε / 2 ≤ infConvAbs n v x := le_ciInf fun z => by
    by_cases hz : dist z x < r
    · have := hr' hz
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (abs_nonneg (x - z))
      linarith
    · push Not at hz
      rw [Real.dist_eq, abs_sub_comm] at hz
      have h1 : v x - B < N * r := (div_lt_iff₀ hr).1 hN
      have h2 : (N : ℝ) * r ≤ n * |x - z| :=
        mul_le_mul hn' hz hr.le (Nat.cast_nonneg n)
      linarith [hB z]
  have hup := infConvAbs_le hB (Nat.cast_nonneg n) x
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end InfConv

/-! ### Integration of a Dini inequality -/

/-- **Integration of an upper Dini inequality.** Let `W` be monotone on `[0, b]` and suppose that
for every `s ∈ [0, b)`, `ε ∈ (0, 1)` and `η > 0` there is `h ∈ (0, η)` with
`W(s) + (1 − ε) h ≤ W(s + h)` (the upper right Dini derivative of `W` is at least `1`). Then
`W(0) + b ≤ W(b)`. `W` may jump. Its hypotheses hold, e.g., for `W(s) = s`; it is applied with
nontrivial data in `cdf_add_le_stdGaussian_thickening_planeSubgraph`. -/
theorem add_le_of_forall_exists_add_mul_le {W : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hW : MonotoneOn W (Icc 0 b))
    (hD : ∀ s ∈ Ico 0 b, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ η > 0, ∃ h ∈ Ioo 0 η,
      W s + (1 - ε) * h ≤ W (s + h)) :
    W 0 + b ≤ W b := by
  have key : ∀ ε ∈ Ioo (0 : ℝ) 1, W 0 + (1 - ε) * b ≤ W b := by
    intro ε hε
    have h1ε : 0 < 1 - ε := by linarith [hε.2]
    set A := {s ∈ Icc 0 b | W 0 + (1 - ε) * s ≤ W s} with hAdef
    have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hb⟩, by simp⟩
    have hAbdd : BddAbove A := ⟨b, fun s hs => hs.1.2⟩
    set c := sSup A
    have hc0 : 0 ≤ c := le_csSup hAbdd hA0
    have hcb : c ≤ b := csSup_le ⟨0, hA0⟩ fun s hs => hs.1.2
    have hcA : W 0 + (1 - ε) * c ≤ W c := by
      have h1 : ∀ s ∈ A, s ≤ (W c - W 0) / (1 - ε) := fun s hs => by
        rw [le_div_iff₀ h1ε]
        have := hW hs.1 ⟨hc0, hcb⟩ (le_csSup hAbdd hs)
        linarith [hs.2]
      have h2 := csSup_le ⟨0, hA0⟩ h1
      rw [le_div_iff₀ h1ε] at h2
      linarith
    rcases eq_or_lt_of_le hcb with hcb' | hcb'
    · rw [← hcb']; exact hcA
    · obtain ⟨h, hh, hW'⟩ := hD c ⟨hc0, hcb'⟩ ε hε (b - c) (by linarith)
      have e : (1 - ε) * (c + h) = (1 - ε) * c + (1 - ε) * h := by ring
      have hmem : c + h ∈ A := ⟨⟨by linarith [hh.1], by linarith [hh.2]⟩, by linarith⟩
      have := le_csSup hAbdd hmem
      linarith [hh.1]
  by_contra H
  push Not at H
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have := key 2⁻¹ ⟨by norm_num, by norm_num⟩
    linarith
  · set d := W 0 + b - W b
    have hd : 0 < d := by linarith
    set ε := min 2⁻¹ (d / (2 * b))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hεb : ε * b ≤ d / 2 := by
      calc ε * b ≤ d / (2 * b) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb
        _ = d / 2 := by field_simp
    have := key ε ⟨hε0, hε1⟩
    nlinarith

/-! ### The perimeter inequality for Lipschitz subgraphs -/

/-- **The perimeter inequality for Lipschitz subgraphs.** For a Lipschitz `v : ℝ → ℝ` and
`T = planeSubgraph v`, the upper right Dini derivative of `h ↦ γ₂(Tʰ)` at `0` is at least
`I(γ₂(T))`: for every `c < I(γ₂(T))` and `η > 0` there is `h ∈ (0, η)` with
`γ₂(T) + c h ≤ γ₂(Tʰ)`. By Fubini and Fatou's lemma the Dini derivative is at least the Gaussian
length `∫ φ(v) √(1 + v'²) dγ₁` of the graph, which is at least `I(γ₂(T))` by Bobkov's inequality
(`gaussianIsoperimetricProfile_integral_cdf_comp_le`). Its hypotheses hold, e.g., for `v = 0`
and `c = 0 < I(1/2)`; it is applied with nontrivial data in
`cdf_add_le_stdGaussian_thickening_planeSubgraph`. -/
theorem exists_add_mul_le_stdGaussian_thickening_planeSubgraph {K : ℝ≥0} {v : ℝ → ℝ}
    (hv : LipschitzWith K v) {c η : ℝ} (hc : c < 𝓘 ((γ₂).real (planeSubgraph v))) (hη : 0 < η) :
    ∃ h ∈ Ioo 0 η, (γ₂).real (planeSubgraph v) + c * h ≤
      (γ₂).real (thickening h (planeSubgraph v)) := by
  have hvc := hv.continuous
  have hvm : Measurable v := hvc.measurable
  set m := (γ₂).real (planeSubgraph v) with hmdef
  have hm : m = ∫ x, Φ (v x) ∂gaussianReal 0 1 := stdGaussian_real_planeSubgraph hvm
  by_cases hc0 : c ≤ 0
  · refine ⟨η / 2, ⟨half_pos hη, half_lt_self hη⟩, ?_⟩
    have : m ≤ (γ₂).real (thickening (η / 2) (planeSubgraph v)) :=
      measureReal_mono (self_subset_thickening (half_pos hη) _)
    nlinarith
  push Not at hc0
  by_contra H
  push Not at H
  set p := deriv v with hpdef
  set θ : ℝ → ℝ := fun x => p x / √(1 + p x ^ 2) with hθdef
  set r : ℝ → ℝ := fun x => √(1 - θ x ^ 2) with hrdef
  set M : ℝ → ℝ → ℝ := fun h x => max (v x + h) (v (x + h * θ x) + h * r x) with hMdef
  set f : ℝ → ℝ → ℝ := fun h x => (Φ (M h x) - Φ (v x)) / h with hfdef
  set target : ℝ → ℝ := fun x => φ (v x) * √(1 + p x ^ 2) with htdef
  have hpm : Measurable p := measurable_deriv v
  have hθm : Measurable θ := hpm.div ((hpm.pow_const 2).const_add 1).sqrt
  have hrm : Measurable r := ((hθm.pow_const 2).const_sub 1).sqrt
  have hMm : ∀ h, Measurable (M h) := fun h =>
    (hvm.add_const h).max ((hvm.comp (measurable_id.add (hθm.const_mul h))).add
      (hrm.const_mul h))
  have hΦm : Measurable Φ := continuous_cdf_stdGaussian.measurable
  have hfm : ∀ h, Measurable (f h) := fun h =>
    ((hΦm.comp (hMm h)).sub (hΦm.comp hvm)).div_const h
  have hθ1 : ∀ x, |θ x| < 1 := fun x => by
    have hq : 0 < √(1 + p x ^ 2) := sqrt_pos.2 (by positivity)
    simp only [hθdef]
    rw [abs_div, abs_of_pos hq, div_lt_one hq]
    exact (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)
  have hr : ∀ h, 0 < h → ∀ x, h * r x = √(h ^ 2 - (h * θ x) ^ 2) := fun h hh x => by
    rw [show h ^ 2 - (h * θ x) ^ 2 = h ^ 2 * (1 - θ x ^ 2) by ring, sqrt_mul (sq_nonneg h),
      sqrt_sq hh.le]
  have hsub : ∀ h, 0 < h → ∀ x, ∀ s < M h x, toLp 2 (x, s) ∈ thickening h (planeSubgraph v) := by
    intro h hh x s hs
    rcases lt_max_iff.1 hs with hs | hs
    · refine toLp_mem_thickening_planeSubgraph (y := 0) (by simpa using hh) ?_
      simpa [sqrt_sq hh.le] using hs
    · refine toLp_mem_thickening_planeSubgraph (y := h * θ x) ?_ ?_
      · rw [abs_mul, abs_of_pos hh]
        exact mul_lt_of_lt_one_right hh (hθ1 x)
      · rw [← hr h hh x]; exact hs
  have hA : ∀ h, 0 < h →
      ∫ x, Φ (M h x) ∂gaussianReal 0 1 ≤ (γ₂).real (thickening h (planeSubgraph v)) := by
    intro h hh
    have hlin : ∫⁻ x, ENNReal.ofReal (Φ (M h x)) ∂stdGaussian ℝ ≤
        γ₂ (thickening h (planeSubgraph v)) := by
      rw [stdGaussian_withLp_prod_apply isOpen_thickening.measurableSet]
      refine lintegral_mono fun x => ?_
      rw [← stdGaussian_real_Iio]
      exact measure_mono fun s hs => hsub h hh x s hs
    rw [stdGaussian_real] at hlin
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => cdf_nonneg _ _)
      (hΦm.comp (hMm h)).aestronglyMeasurable, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hlin
  have hdiff : ∀ᵐ x ∂gaussianReal 0 1, DifferentiableAt ℝ v x :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hv.ae_differentiableAt_real
  have hB : ∀ᵐ x ∂gaussianReal 0 1, Tendsto
      (fun h => (Φ (v (x + h * θ x) + h * r x) - Φ (v x)) / h) (𝓝[>] 0) (𝓝 (target x)) := by
    filter_upwards [hdiff] with x hx
    set ψ : ℝ → ℝ := fun h => v (x + h * θ x) + h * r x with hψ
    have h1 : HasDerivAt (fun h : ℝ => x + h * θ x) (θ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (θ x)).const_add x
    have h2 : HasDerivAt v (p x) (x + 0 * θ x) := by
      rw [zero_mul, add_zero]; exact hx.hasDerivAt
    have hd : HasDerivAt ψ (p x * θ x + r x) 0 := by
      have := (h2.comp (0 : ℝ) h1).add ((hasDerivAt_id (0 : ℝ)).mul_const (r x))
      rw [one_mul] at this
      exact this
    have hψ0 : ψ 0 = v x := by simp [hψ]
    have hval : p x * θ x + r x = √(1 + p x ^ 2) := by
      have hq : 0 < √(1 + p x ^ 2) := sqrt_pos.2 (by positivity)
      have hq2 : √(1 + p x ^ 2) ^ 2 = 1 + p x ^ 2 := sq_sqrt (by positivity)
      have h1θ : 1 - θ x ^ 2 = (1 / √(1 + p x ^ 2)) ^ 2 := by
        simp only [hθdef]
        rw [div_pow, div_pow, hq2]
        field_simp
        ring
      simp only [hrdef]
      rw [h1θ, sqrt_sq (by positivity)]
      simp only [hθdef]
      field_simp
      rw [hq2]
      ring
    have hΦd := (hasDerivAt_cdf_stdGaussian (ψ 0)).comp 0 hd
    rw [hψ0, hval] at hΦd
    refine hΦd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun h => ?_)
    simp only [Function.comp_apply, zero_add, smul_eq_mul, hψ0]
    rw [div_eq_inv_mul]
  have hC : ∀ᵐ x ∂gaussianReal 0 1,
      ENNReal.ofReal (target x) ≤ liminf (fun h => ENNReal.ofReal (f h x)) (𝓝[>] 0) := by
    filter_upwards [hB] with x hx
    rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hh.le)
    exact sub_le_sub_right (monotone_cdf _ (le_max_right _ _)) _
  have hfnn : ∀ h, 0 < h → ∀ x, 0 ≤ f h x := fun h hh x =>
    div_nonneg (sub_nonneg.2 (monotone_cdf _ ((by linarith : v x ≤ v x + h).trans
      (le_max_left _ _)))) hh.le
  have hfint : ∀ h, Integrable (f h) (gaussianReal 0 1) := fun h =>
    ((integrable_cdf_comp (hMm h)).sub (integrable_cdf_comp hvm)).div_const h
  have hint : ∀ h ∈ Ioo 0 η, ∫ x, f h x ∂gaussianReal 0 1 < c := by
    intro h hh
    have h1 := H h hh
    have h2 := hA h hh.1
    simp only [hfdef]
    rw [integral_div, integral_sub (integrable_cdf_comp (hMm h)) (integrable_cdf_comp hvm), ← hm,
      div_lt_iff₀ hh.1]
    linarith
  have hfatou := lintegral_liminf_le' (μ := gaussianReal 0 1) (u := 𝓝[>] (0 : ℝ))
    (f := fun h x => ENNReal.ofReal (f h x)) fun h => (hfm h).ennreal_ofReal.aemeasurable
  have hlim : liminf (fun h => ∫⁻ x, ENNReal.ofReal (f h x) ∂gaussianReal 0 1) (𝓝[>] 0) ≤
      ENNReal.ofReal c := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hη] with h hh
    rw [← ofReal_integral_eq_lintegral_ofReal (hfint h) (ae_of_all _ (hfnn h hh.1))]
    exact ENNReal.ofReal_le_ofReal (hint h hh).le
  have htm : Measurable target :=
    (continuous_gaussianPDFReal_zero_one.measurable.comp hvm).mul
      ((hpm.pow_const 2).const_add 1).sqrt
  have htint : Integrable target (gaussianReal 0 1) := by
    refine (integrable_const (√(1 + (K : ℝ) ^ 2))).mono' htm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hpK : |p x| ≤ K := by
      have := norm_deriv_le_of_lipschitz (x₀ := x) hv
      rwa [Real.norm_eq_abs] at this
    have h1 : √(1 + p x ^ 2) ≤ √(1 + (K : ℝ) ^ 2) := by
      refine sqrt_le_sqrt ?_
      rw [← sq_abs (p x)]
      nlinarith [abs_nonneg (p x)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 _)
      (sqrt_nonneg _))]
    calc φ (v x) * √(1 + p x ^ 2) ≤ 1 * √(1 + (K : ℝ) ^ 2) :=
          mul_le_mul (gaussianPDFReal_zero_one_le_one _) h1 (sqrt_nonneg _) zero_le_one
      _ = √(1 + (K : ℝ) ^ 2) := one_mul _
  have hfin : ENNReal.ofReal (∫ x, target x ∂gaussianReal 0 1) ≤ ENNReal.ofReal c := by
    rw [ofReal_integral_eq_lintegral_ofReal htint (ae_of_all _ fun x =>
      mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (sqrt_nonneg _))]
    exact (lintegral_mono_ae hC).trans (hfatou.trans hlim)
  rw [ENNReal.ofReal_le_ofReal_iff hc0.le] at hfin
  have hbob := gaussianIsoperimetricProfile_integral_cdf_comp_le hv
  rw [← hm] at hbob
  linarith

/-! ### The isoperimetric inequality for Lipschitz subgraphs -/

/-- **The Gaussian isoperimetric inequality for Lipschitz subgraphs.** For a Lipschitz
`u : ℝ → ℝ`, `T = planeSubgraph u = {(x, s) : s < u(x)}`, every `a` and every `t > 0`, if
`γ₂(T) ≥ Φ(a)` then `γ₂(Tᵗ) ≥ Φ(a + t)`. The enlargements `Tˢ` are subgraphs of Lipschitz
functions (`thickening_planeSubgraph`, `lipschitzWith_semicircleSupConv`), so the perimeter
inequality (`exists_add_mul_le_stdGaussian_thickening_planeSubgraph`) applies to each of them,
and `W(s) = Φ⁻¹(γ₂(Tˢ))` has upper right Dini derivative at least `1`
(`add_le_of_forall_exists_add_mul_le`). For an example see
`cdf_le_stdGaussian_thickening_planeSubgraph_zero`. -/
theorem cdf_add_le_stdGaussian_thickening_planeSubgraph {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzWith K u) {a t : ℝ} (ht : 0 < t) (ha : Φ a ≤ (γ₂).real (planeSubgraph u)) :
    Φ (a + t) ≤ (γ₂).real (thickening t (planeSubgraph u)) := by
  set vs : ℝ → ℝ → ℝ := fun s => if 0 < s then semicircleSupConv s u else u with hvsdef
  have hvsL : ∀ s, LipschitzWith K (vs s) := fun s => by
    by_cases hs : 0 < s
    · simp only [hvsdef, hs, ↓reduceIte]; exact lipschitzWith_semicircleSupConv hu hs
    · simp only [hvsdef, hs, ↓reduceIte]; exact hu
  have hvs_pos : ∀ s, 0 < s → planeSubgraph (vs s) = thickening s (planeSubgraph u) :=
    fun s hs => by
      simp only [hvsdef, hs, ↓reduceIte]
      exact (thickening_planeSubgraph hs (bddAbove_semicircle_of_lipschitzWith hu s)).symm
  have hvs0 : vs 0 = u := by simp [hvsdef]
  set V : ℝ → ℝ := fun s => (γ₂).real (planeSubgraph (vs s)) with hVdef
  have hV01 : ∀ s, 0 < V s ∧ V s < 1 := fun s => by
    simp only [hVdef]
    rw [stdGaussian_real_planeSubgraph (hvsL s).continuous.measurable]
    exact ⟨integral_cdf_comp_pos (hvsL s).continuous.measurable,
      integral_cdf_comp_lt_one (hvsL s).continuous.measurable⟩
  set W : ℝ → ℝ := fun s => stdGaussianQuantile (V s) with hWdef
  have hΦW : ∀ s, Φ (W s) = V s := fun s => cdf_stdGaussianQuantile (hV01 s).1 (hV01 s).2
  have hmonoSet : ∀ s s', 0 ≤ s → s ≤ s' →
      planeSubgraph (vs s) ⊆ planeSubgraph (vs s') := by
    intro s s' hs hss'
    rcases eq_or_lt_of_le hs with rfl | hs
    · rw [hvs0]
      rcases eq_or_lt_of_le hss' with rfl | hs'
      · rw [hvs0]
      · rw [hvs_pos s' hs']; exact self_subset_thickening hs' _
    · rw [hvs_pos s hs, hvs_pos s' (hs.trans_le hss')]
      exact thickening_mono hss' _
  have hWmono : MonotoneOn W (Icc 0 t) := fun s hs s' _ hss' =>
    strictMonoOn_stdGaussianQuantile.monotoneOn (hV01 s) (hV01 s')
      (measureReal_mono (hmonoSet s s' hs.1 hss'))
  have hthick : ∀ s, 0 ≤ s → ∀ h, 0 < h →
      thickening h (planeSubgraph (vs s)) ⊆ planeSubgraph (vs (s + h)) := by
    intro s hs h hh
    rw [hvs_pos (s + h) (by linarith)]
    rcases eq_or_lt_of_le hs with rfl | hs
    · rw [hvs0, zero_add]
    · rw [hvs_pos s hs, add_comm s h]
      exact thickening_thickening_subset h s _
  have hD : ∀ s ∈ Ico 0 t, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ η > 0, ∃ h ∈ Ioo 0 η,
      W s + (1 - ε) * h ≤ W (s + h) := by
    intro s hs ε hε η hη
    set w := W s with hw
    have hφw : 0 < φ w := gaussianPDFReal_zero_one_pos w
    have hI : 𝓘 (V s) = φ w :=
      gaussianIsoperimetricProfile_of_mem (hV01 s).1 (hV01 s).2
    obtain ⟨h, hh, hle⟩ := exists_add_mul_le_stdGaussian_thickening_planeSubgraph (hvsL s)
      (c := (1 - ε / 2) * φ w) (by
        show (1 - ε / 2) * φ w < 𝓘 (V s)
        rw [hI]; nlinarith [hε.1])
      (lt_min hη (by nlinarith [hε.1]) : 0 < min η (ε / 2 * φ w))
    refine ⟨h, ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩, ?_⟩
    have hh2 : h ≤ ε / 2 * φ w := hh.2.le.trans (min_le_right _ _)
    set k := (1 - ε) * h with hk
    have hk0 : 0 ≤ k := mul_nonneg (by linarith [hε.2]) hh.1.le
    have hkh : k ≤ h := by rw [hk]; nlinarith [hε.1, hh.1]
    have htay := abs_sub_sub_mul_le_of_hasDerivAt hasDerivAt_cdf_stdGaussian (a := w)
      (b := w + k) (ε := k) fun y hy => by
        rw [uIcc_of_le (by linarith)] at hy
        have := lipschitzWith_gaussianPDFReal_zero_one.dist_le_mul y w
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
        exact this.trans (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2])
    rw [add_sub_cancel_left, abs_of_nonneg hk0] at htay
    have hup := (abs_le.1 htay).2
    rw [hΦW s] at hup
    have hkk : k * k ≤ h * (ε / 2 * φ w) :=
      (mul_le_mul hkh hkh hk0 hh.1.le).trans (mul_le_mul_of_nonneg_left hh2 hh.1.le)
    have hΦk : Φ (w + k) ≤ V s + (1 - ε / 2) * φ w * h := by
      have e1 : φ w * k = (1 - ε) * h * φ w := by rw [hk]; ring
      have e2 : (1 - ε / 2) * φ w * h = (1 - ε) * h * φ w + h * (ε / 2 * φ w) := by ring
      linarith
    have hfin := hΦk.trans (hle.trans (measureReal_mono (hthick s hs.1 h hh.1)))
    rw [show (γ₂).real (planeSubgraph (vs (s + h))) = Φ (W (s + h)) from (hΦW (s + h)).symm]
      at hfin
    exact strictMono_cdf_stdGaussian.le_iff_le.1 hfin
  have hdini := add_le_of_forall_exists_add_mul_le ht.le hWmono hD
  have hV0 : V 0 = (γ₂).real (planeSubgraph u) := by simp only [hVdef, hvs0]
  have ha0 : a ≤ W 0 := by
    rw [← strictMono_cdf_stdGaussian.le_iff_le, hΦW, hV0]; exact ha
  have := monotone_cdf (gaussianReal 0 1) (show a + t ≤ W t by linarith)
  rw [hΦW] at this
  simpa only [hVdef, hvs_pos t ht] using this

/-- Non-vacuity of `cdf_add_le_stdGaussian_thickening_planeSubgraph` (and hence of the perimeter
inequality `exists_add_mul_le_stdGaussian_thickening_planeSubgraph` and of
`add_le_of_forall_exists_add_mul_le`, which its proof applies with nontrivial data): for the
half-plane `{s < 0}`, of measure `1/2 = Φ(0)`, it gives `γ₂(Tᵗ) ≥ Φ(t)`. -/
theorem cdf_le_stdGaussian_thickening_planeSubgraph_zero {t : ℝ} (ht : 0 < t) :
    Φ t ≤ (γ₂).real (thickening t (planeSubgraph fun _ => 0)) := by
  have := cdf_add_le_stdGaussian_thickening_planeSubgraph (LipschitzWith.const (0 : ℝ)) (a := 0)
    ht (by rw [stdGaussian_real_planeSubgraph measurable_const, integral_const, probReal_univ,
      smul_eq_mul, one_mul])
  rwa [zero_add] at this

/-! ### General Gaussian subgraphs -/

/-- **The Gaussian isoperimetric inequality for subgraphs over `ℝ`**:
`GaussianSubgraphIsoperimetricInequality ℝ`. For every measurable `g : ℝ → [0, 1]`, every `a` and
every `t > 0`, the Gaussian subgraph `S = {(x, s) ∈ ℝ² : Φ(s) < g(x)}` satisfies
`γ₂(Sᵗ) ≥ Φ(a + t)` whenever `γ₂(S) ≥ Φ(a)`. It is the two-dimensional case of Corollary A.2.12
of vdV&W (2023) (p. 611) for these sets; with the tensorization of
`EmpiricalProcess.Probability.GaussianIsoperimetryHigher` it gives the inequality in every
dimension (`gaussianIsoperimetricInequality`).

The proof approximates `S` from inside, up to the half-plane `{s < −M}`, by subgraphs of Lipschitz
functions (inf-convolutions of a semicircle sup-convolution of `Φ⁻¹ ∘ g` clamped to `[−M, M]`)
and applies `cdf_add_le_stdGaussian_thickening_planeSubgraph`. -/
theorem gaussianSubgraphIsoperimetricInequality_real :
    GaussianSubgraphIsoperimetricInequality ℝ := by
  intro g hg hg1 a t ht ha
  set S := gaussianSubgraph g with hSdef
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set ρ := min (ε / 4) (t / 2) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρε : ρ ≤ ε / 4 := min_le_left _ _
  have hρt : ρ ≤ t / 2 := min_le_right _ _
  have hκ : Φ (a - ρ) < Φ a := strictMono_cdf_stdGaussian (by linarith)
  have hlim1 : Tendsto (fun M : ℝ => Φ (t - M)) atTop (𝓝 0) := by
    refine (tendsto_cdf_atBot _).comp (tendsto_atBot.2 fun b => ?_)
    filter_upwards [eventually_ge_atTop (t - b)] with M hM
    linarith
  have hlim2 : Tendsto (fun M : ℝ => 1 - Φ M) atTop (𝓝 0) := by
    have := (tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1
    rwa [sub_self] at this
  obtain ⟨M, hM1, hM2, hM0⟩ := ((hlim1.eventually (gt_mem_nhds (half_pos hε))).and
    ((hlim2.eventually (gt_mem_nhds (sub_pos.2 hκ))).and (eventually_ge_atTop 0))).exists
  -- the clamped quantile transform of `g`
  set pM : ℝ → ℝ := fun x => max (Φ (-M)) (min (Φ M) (g x).toReal) with hpMdef
  have hp0 : ∀ x, 0 < pM x := fun x =>
    (cdf_stdGaussian_pos _).trans_le (le_max_left _ _)
  have hp1 : ∀ x, pM x < 1 := fun x =>
    max_lt (cdf_stdGaussian_lt_one _) ((min_le_left _ _).trans_lt (cdf_stdGaussian_lt_one _))
  set ũ : ℝ → ℝ := fun x => stdGaussianQuantile (pM x) with hũdef
  have hΦũ : ∀ x, Φ (ũ x) = pM x := fun x => cdf_stdGaussianQuantile (hp0 x) (hp1 x)
  have hũM : ∀ x, ũ x ≤ M := fun x => by
    rw [← strictMono_cdf_stdGaussian.le_iff_le, hΦũ]
    exact max_le (monotone_cdf _ (by linarith)) (min_le_left _ _)
  have hũM' : ∀ x, -M ≤ ũ x := fun x => by
    rw [← strictMono_cdf_stdGaussian.le_iff_le, hΦũ]
    exact le_max_left _ _
  have hsubũ : planeSubgraph ũ ⊆ S ∪ planeSubgraph fun _ => -M := by
    intro q hq
    have h1 : Φ q.snd < pM q.fst := hΦũ q.fst ▸ strictMono_cdf_stdGaussian hq
    by_cases h2 : Φ q.snd < Φ (-M)
    · exact Or.inr (strictMono_cdf_stdGaussian.lt_iff_lt.1 h2)
    · left
      have h3 : Φ q.snd < min (Φ M) (g q.fst).toReal := by
        rcases lt_max_iff.1 h1 with h | h
        · exact absurd h h2
        · exact h
      show ENNReal.ofReal (Φ q.snd) < g q.fst
      exact (ENNReal.ofReal_lt_iff_lt_toReal (cdf_nonneg _ _)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 _))).2 (h3.trans_le (min_le_right _ _))
  -- its semicircle sup-convolution
  have hbdd := bddAbove_semicircle_of_le hũM ρ
  set v := semicircleSupConv ρ ũ with hvdef
  have hũv : ∀ x, ũ x ≤ v x := fun x => by
    have := add_le_semicircleSupConv hρ hbdd x; linarith
  have hvB : ∀ x, -M ≤ v x := fun x => (hũM' x).trans (hũv x)
  have hvlsc : LowerSemicontinuous v := lowerSemicontinuous_semicircleSupConv hρ hbdd
  have hsubv : planeSubgraph v ⊆ thickening ρ S ∪ planeSubgraph fun _ => -M + ρ := by
    rw [hvdef, ← thickening_planeSubgraph hρ hbdd]
    refine (thickening_subset_of_subset ρ hsubũ).trans ?_
    rw [thickening_union]
    exact union_subset_union_right _ (thickening_planeSubgraph_const_subset _ _)
  -- its Lipschitz minorants
  set w : ℕ → ℝ → ℝ := fun n => infConvAbs ((n : ℝ≥0) : ℝ) v with hwdef
  have hwL : ∀ n : ℕ, LipschitzWith (n : ℝ≥0) (w n) := fun n => lipschitzWith_infConvAbs hvB _
  have hwle : ∀ n x, w n x ≤ v x := fun n x => infConvAbs_le hvB (NNReal.coe_nonneg _) x
  have hconv : Tendsto (fun n => ∫ x, Φ (w n x) ∂gaussianReal 0 1) atTop
      (𝓝 (∫ x, Φ (v x) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (continuous_cdf_stdGaussian.comp (hwL n).continuous).aestronglyMeasurable)
      (integrable_const 1) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
    · refine (continuous_cdf_stdGaussian.tendsto _).comp ?_
      have := tendsto_infConvAbs hvlsc hvB x
      simpa only [hwdef, NNReal.coe_natCast] using this
  have hvint : Φ (a - ρ) < ∫ x, Φ (v x) ∂gaussianReal 0 1 := by
    have hgm : Measurable fun x => (g x).toReal := hg.ennreal_toReal
    have hgint : Integrable (fun x => (g x).toReal) (gaussianReal 0 1) :=
      (integrable_const 1).mono' hgm.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg1 x))
    have hSint : (γ₂).real S = ∫ x, (g x).toReal ∂gaussianReal 0 1 := by
      rw [measureReal_def, hSdef, stdGaussian_gaussianSubgraph hg hg1, stdGaussian_real,
        integral_toReal hg.aemeasurable (ae_of_all _ fun x =>
          (hg1 x).trans_lt ENNReal.one_lt_top)]
    have hle : ∫ x, ((g x).toReal - (1 - Φ M)) ∂gaussianReal 0 1 ≤
        ∫ x, Φ (v x) ∂gaussianReal 0 1 := by
      refine integral_mono (hgint.sub (integrable_const _))
        (integrable_cdf_comp hvlsc.measurable) fun x => ?_
      have hg1' : (g x).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg1 x)
      have hΦM : Φ M ≤ 1 := cdf_le_one _ _
      calc (g x).toReal - (1 - Φ M) ≤ min (Φ M) (g x).toReal :=
            le_min (by linarith) (by linarith)
        _ ≤ pM x := le_max_right _ _
        _ = Φ (ũ x) := (hΦũ x).symm
        _ ≤ Φ (v x) := monotone_cdf _ (hũv x)
    rw [integral_sub hgint (integrable_const _), ← hSint] at hle
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    linarith
  obtain ⟨n, hn⟩ := (hconv.eventually (lt_mem_nhds hvint)).exists
  have hmain := cdf_add_le_stdGaussian_thickening_planeSubgraph (hwL n) (a := a - ρ)
    (t := t - ρ) (by linarith) (by
      rw [stdGaussian_real_planeSubgraph (hwL n).continuous.measurable]; exact hn.le)
  have hsubset : thickening (t - ρ) (planeSubgraph (w n)) ⊆
      thickening t S ∪ planeSubgraph fun _ => -M + t := by
    calc thickening (t - ρ) (planeSubgraph (w n))
        ⊆ thickening (t - ρ) (planeSubgraph v) :=
          thickening_subset_of_subset _ fun q hq => lt_of_lt_of_le hq (hwle n _)
      _ ⊆ thickening (t - ρ) (thickening ρ S ∪ planeSubgraph fun _ => -M + ρ) :=
          thickening_subset_of_subset _ hsubv
      _ = thickening (t - ρ) (thickening ρ S) ∪
          thickening (t - ρ) (planeSubgraph fun _ => -M + ρ) := thickening_union _ _ _
      _ ⊆ thickening t S ∪ planeSubgraph fun _ => -M + ρ + (t - ρ) :=
          union_subset_union ((thickening_thickening_subset _ _ _).trans_eq (by
            rw [sub_add_cancel])) (thickening_planeSubgraph_const_subset _ _)
      _ = thickening t S ∪ planeSubgraph fun _ => -M + t := by
          rw [show -M + ρ + (t - ρ) = -M + t by ring]
  have hhalf : (γ₂).real (planeSubgraph fun _ => -M + t) = Φ (t - M) := by
    rw [stdGaussian_real_planeSubgraph measurable_const, integral_const, probReal_univ,
      smul_eq_mul, one_mul, show -M + t = t - M by ring]
  have hmeas : (γ₂).real (thickening (t - ρ) (planeSubgraph (w n))) ≤
      (γ₂).real (thickening t S) + Φ (t - M) := by
    refine (measureReal_mono hsubset).trans ((measureReal_union_le _ _).trans ?_)
    rw [hhalf]
  have hΦ2 : Φ (a + t) ≤ Φ (a - ρ + (t - ρ)) + 2 * ρ := by
    have := cdf_stdGaussian_sub_le (show a - ρ + (t - ρ) ≤ a + t by linarith)
    linarith
  linarith

/-! ### Gaussian isoperimetry in every dimension -/

/-- **Corollary A.2.12 of vdV&W (2023), p. 611, in every Euclidean dimension,
unconditionally (no isoperimetric hypothesis)**:
`GaussianIsoperimetricInequality (EuclideanSpace ℝ (Fin n))` for every `n`. The subgraph
inequality over `ℝ` (`gaussianSubgraphIsoperimetricInequality_real`) is tensorized by Gaussian
symmetrization. The book derives the corollary from Proposition A.2.7 instead. -/
theorem gaussianIsoperimetricInequalityEuclidean : GaussianIsoperimetricInequalityEuclidean :=
  gaussianSubgraphIsoperimetricInequality_real.gaussianIsoperimetricInequalityEuclidean

/-- **The Gaussian isoperimetric inequality** (vdV&W (2023), Corollary A.2.12, p. 611): on every
finite-dimensional real inner product space `E`, for every Borel set `A`, every `a` and every
`t > 0`, `γ(A) ≥ Φ(a)` implies `γ(Aᵗ) ≥ Φ(a + t)`, where `γ = N(0, I_E)` and `Aᵗ` is the open
`t`-enlargement of `A`. Proved unconditionally (no isoperimetric hypothesis)
from Bobkov's functional inequality; the book
derives it from Proposition A.2.7. -/
theorem gaussianIsoperimetricInequality (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    GaussianIsoperimetricInequality E :=
  gaussianSubgraphIsoperimetricInequality_real.gaussianIsoperimetricInequality E

section Consequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {L : ℝ≥0}

/-- **Corollary A.2.12, final statement** (vdV&W (2023), p. 611),
unconditionally (no isoperimetric hypothesis): if
`γ(A) ≥ 1/2` then `γ(Aᵗ) ≥ Φ(t)` for every `t > 0`. -/
theorem cdf_le_stdGaussian_real_thickening_of_half_le {A : Set E} (hA : MeasurableSet A)
    (hhalf : 2⁻¹ ≤ (stdGaussian E).real A) {t : ℝ} (ht : 0 < t) :
    Φ t ≤ (stdGaussian E).real (thickening t A) :=
  (gaussianIsoperimetricInequality E).cdf_le_of_half_le hA hhalf ht

/-- **Lemma A.2.2, first inequality** (vdV&W (2023), p. 604),
unconditionally (no isoperimetric hypothesis): for
`F : E → ℝ` `L`-Lipschitz, `X ~ N(0, I_E)` and `m` with `P(F(X) ≤ m) ≥ 1/2`,
`P(F(X) − m ≥ t) ≤ ½ exp(−t²/(2L²))` for `t > 0`. Its hypotheses hold, for example, on `E = ℝ`
for `F(x) = |x|` and a positive median `m` (`exists_median_abs_gaussianReal`). -/
theorem stdGaussian_le_sub_median_le_half_exp (hF : LipschitzWith L F) {m t : ℝ}
    (hm : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m}) (ht : 0 < t) :
    stdGaussian E {x | m + t ≤ F x} ≤ ENNReal.ofReal (2⁻¹ * rexp (-(t ^ 2 / (2 * L ^ 2)))) :=
  measure_le_sub_median_le_half_exp_of_lipschitzWith (gaussianIsoperimetricInequality E) hF hm ht

/-- **Lemma A.2.2, first inequality, two-sided form** (vdV&W (2023), p. 604),
unconditionally (no isoperimetric hypothesis): for a median `m` of `F(X)`,
`P(|F(X) − m| ≥ t) ≤ exp(−t²/(2L²))` for `t > 0`. Its hypotheses hold, for example, on
`E = ℝ` for `F(x) = |x|` and a positive median `m` (`exists_median_abs_gaussianReal`). -/
theorem stdGaussian_le_abs_sub_median_le_exp (hF : LipschitzWith L F) {m t : ℝ}
    (hm₁ : 2⁻¹ ≤ stdGaussian E {x | F x ≤ m}) (hm₂ : 2⁻¹ ≤ stdGaussian E {x | m ≤ F x})
    (ht : 0 < t) :
    stdGaussian E {x | t ≤ |F x - m|} ≤ ENNReal.ofReal (rexp (-(t ^ 2 / (2 * L ^ 2)))) :=
  measure_le_abs_sub_median_le_exp_of_lipschitzWith (gaussianIsoperimetricInequality E) hF hm₁
    hm₂ ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Type*}

/-- **Proposition A.2.1, first inequality** (vdV&W (2023), p. 603),
unconditionally (no isoperimetric hypothesis): for a
Gaussian process on a countable nonempty index set with `Var Xₜ ≤ σ²` and
`‖X‖ = supₜ |Xₜ| < ∞` a.s., and a median `m` of `‖X‖`, `P(|‖X‖ − m| ≥ u) ≤ exp(−u²/(2σ²))` for
`u > 0`. Its hypotheses hold, for example, for the one-point process `X(ω) = ω` under `N(0, 1)`
with the median `m > 0` of `|Z|` (`exists_median_abs_gaussianReal`). -/
theorem measure_le_abs_iSup_abs_sub_median_le_exp_of_isGaussianProcess [Countable T] [Nonempty T]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : ∀ t, Var[X t; P] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |X t ω|)) {m : ℝ}
    (hm₁ : 2⁻¹ ≤ P {ω | (⨆ t, |X t ω|) ≤ m}) (hm₂ : 2⁻¹ ≤ P {ω | m ≤ ⨆ t, |X t ω|}) {u : ℝ}
    (hu : 0 < u) :
    P {ω | u ≤ |(⨆ t, |X t ω|) - m|} ≤ ENNReal.ofReal (rexp (-(u ^ 2 / (2 * σ ^ 2)))) :=
  measure_le_abs_iSup_abs_sub_median_le_exp gaussianIsoperimetricInequalityEuclidean hX hσ hbdd
    hm₁ hm₂ hu

end Consequences

end GaussianIsoperimetry
end EmpiricalProcess
