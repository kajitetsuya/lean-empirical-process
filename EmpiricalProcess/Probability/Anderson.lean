/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Anderson's lemma: the probabilistic core

van der Vaart and Wellner (2023), Lemma 3.12.4 (p. 562): for a subconvex loss `ℓ`, a tight,
zero-mean, Borel measurable Gaussian `G` and a tight, Borel measurable `W` independent of `G`,
`E ℓ(G + W) ≥ E ℓ(G)`; in particular `P(‖G + W‖ ≤ c) ≤ P(‖G‖ ≤ c)`. This file proves the
lemma for a real normed space `B` with its Borel σ-field, with the loss described by explicit
hypotheses on its sublevel sets. It imports only Mathlib. The library's `Prop`
`AndersonLemmaStatement` (stated with `Subconvex`) is discharged from it in
`EmpiricalProcess.Statistics.AndersonRisk`, together with the corollaries of the convolution
theorem that had taken it as a hypothesis.

## Route

The book's proof (p. 563) calls the finite-dimensional case a special case of Anderson's lemma,
without proof, and says the general case follows by approximating `ℓ` from below by cylinder
functions (step (b) of the proof of Theorem 3.12.5). The formal proof follows that outline; both
the finite-dimensional step and the passage to infinite dimensions are carried out as follows.

1. **Midpoint Brunn–Minkowski on `ℝ`** (`volume_add_volume_le_of_midpoint`):
   `λ(A) + λ(B) ≤ 2 λ(C)` when `(a + b)/2 ∈ C` for all `a ∈ A`, `b ∈ B` (nonempty, measurable).
2. **Midpoint Prékopa–Leindler on `ℝ`** (`prekopaLeindler_midpoint`), by the layer-cake formula
   and step 1, then for the standard Gaussian measure on `ℝ` and, by induction on the dimension
   with Tonelli's theorem, on `ℝⁿ` (`prekopaLeindler_midpoint_stdGaussianProd`): if
   `f(x) g(y) ≤ h((x + y)/2)²` then `(∫ f dγ)(∫ g dγ) ≤ (∫ h dγ)²`.
3. **Midpoint log-concavity of centered Gaussian laws on `ℝᵏ`**
   (`measure_mul_le_sq_of_centeredGaussian`): `ν(A) ν(B) ≤ ν(K)²` when `(a + b)/2 ∈ K`. A
   centered Gaussian law is the image of the standard Gaussian measure under a linear map
   (`exists_eq_map_stdGaussianProd`, via Mathlib's `multivariateGaussian` and its covariance
   matrix).
4. **Finite-dimensional Anderson inequality** (`anderson_euclidean`): `ν(K − a) ≤ ν(K)` for a
   centered Gaussian `ν` on `ℝᵏ` and a measurable convex symmetric `K`, from step 3 with
   `A = K − a`, `B = K + a` and the symmetry `ν(K + a) = ν(K − a)`.
5. **Cylinder sets** (`anderson_cylinder`): for a continuous linear `T : B → ℝᵏ`,
   `P(T(G + W) ∈ K) ≤ P(TG ∈ K)`, by independence and Tonelli's theorem in `ℝᵏ × ℝᵏ`.
6. **Approximation** (`exists_cylinder_approx`): by Hahn–Banach separation and compactness, a
   closed convex symmetric `C ⊆ B` lies in a cylinder `T⁻¹K'` whose trace on a given compact
   set lies in the `δ`-thickening of `C`. With the tightness of `G` this gives, for every such
   `C`, a measurable `E ⊆ {G + W ∉ C}` with `P(E) ≥ P(G ∉ C)`
   (`anderson_exists_measurableSet`).
7. **Layer cake** (`anderson_lintegral_le`): applying step 6 to the sublevel sets
   `{ℓ ≤ q}`, `q ∈ ℚ`, yields a measurable minorant of `ℓ(G + W)` whose tail probabilities
   dominate those of `ℓ(G)`.

Step 7 never needs the measurability of `ω ↦ G ω + W ω`, which for nonseparable `B` can fail
when `W` is not tight: the integral `∫⁻ ℓ(G + W)` is a lower integral, bounded below through a
measurable minorant.

## Main declarations

* `stdGaussianProd n`: the standard Gaussian measure `γₙ` on `Fin n → ℝ` (definitionally equal
  to `EmpiricalProcess.BernoulliProcess.stdGaussianPi`; defined here so that this file depends on
  Mathlib only).
* `prekopaLeindler_midpoint_stdGaussianProd`: the midpoint Prékopa–Leindler inequality for `γₙ`.
* `measure_mul_le_sq_of_centeredGaussian`: midpoint log-concavity of centered Gaussian laws on
  `EuclideanSpace ℝ ι`.
* `anderson_euclidean`: Anderson's inequality on `EuclideanSpace ℝ ι`.
* `anderson_lintegral_le`: Lemma 3.12.4 in general form (no tightness of `W` needed), for a loss
  `ℓ ≥ 0` whose sublevel sets are closed, convex and symmetric.
* `measure_add_mem_le_of_centeredGaussian`, `measure_norm_add_le_le_of_centeredGaussian`: the
  set forms, including the book's "in particular" `P(‖G + W‖ ≤ c) ≤ P(‖G‖ ≤ c)`.

## Deviations and conventions

* "Centred Gaussian" is the hypothesis of `AndersonLemmaStatement`: every `b*G` is
  `N(0, σ²)` for some `σ²` (here `μ.map (b ∘ G) = gaussianReal 0 σ`).
* The independent variable `W` need not be tight: `anderson_lintegral_le` drops this
  hypothesis of the book.
* The finite-dimensional inequality is proved through the Gaussian Prékopa–Leindler inequality
  (midpoint form `λ = 1/2` only), not through the theorem on symmetric unimodal densities to which
  the name "Anderson's lemma" usually refers. This route is the library's own.
* The infinite-dimensional step is the library's own: Hahn–Banach separators of finitely many
  points of a compact set (from the tightness of `G`) give the cylinder approximations of the
  sublevel sets, and a measurable minorant replaces the book's approximation of `ℓ` from below.
* The Brunn–Minkowski, Prékopa–Leindler and Gaussian log-concavity statements are standard
  results outside the book; here they are proved, not assumed. The Prékopa–Leindler inequality
  for every `λ ∈ (0, 1)` on finite-dimensional spaces is in
  `EmpiricalProcess.Probability.PrekopaLeindler`; this file keeps its own midpoint forms so that
  it imports only Mathlib.

## Not formalized

Anderson's theorem for general symmetric unimodal (non-Gaussian) densities; the minimax theorem
(Theorem 3.12.5), which needs further steps (Prohorov's theorem in one-point compactifications and
the approximation of step (b), p. 565).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory Matrix
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

/-! ### Brunn–Minkowski and Prékopa–Leindler on the line -/

section Line

/-- **Midpoint Brunn–Minkowski on `ℝ`, compact case.** For nonempty compact `K₁`, `K₂` with
`(a + b)/2 ∈ C` for all `a ∈ K₁`, `b ∈ K₂`: `λ(K₁) + λ(K₂) ≤ 2 λ(C)`. With `a₁ = max K₁`,
`b₀ = min K₂`, the sets `(K₁ + b₀)/2` and `(a₁ + K₂)/2` lie in `C` and meet in at most one
point. -/
theorem volume_add_volume_le_of_midpoint_compact {K₁ K₂ C : Set ℝ} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty)
    (h : ∀ a ∈ K₁, ∀ b ∈ K₂, (a + b) / 2 ∈ C) :
    volume K₁ + volume K₂ ≤ 2 * volume C := by
  set a₁ := sSup K₁
  set b₀ := sInf K₂
  have ha₁ : a₁ ∈ K₁ := hK₁.sSup_mem hne₁
  have hb₀ : b₀ ∈ K₂ := hK₂.sInf_mem hne₂
  set P := (fun z : ℝ => 2 * z - b₀) ⁻¹' K₁
  set Q := (fun z : ℝ => 2 * z - a₁) ⁻¹' K₂
  have hvol : ∀ (c : ℝ) (K : Set ℝ), volume ((fun z : ℝ => 2 * z - c) ⁻¹' K) =
      ENNReal.ofReal 2⁻¹ * volume K := by
    intro c K
    have : (fun z : ℝ => 2 * z - c) ⁻¹' K =
        (fun z : ℝ => 2 * z) ⁻¹' ((fun w => w + -c) ⁻¹' K) := by
      ext z; simp [sub_eq_add_neg]
    rw [this, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have hPC : P ⊆ C := by
    intro z hz
    have := h _ hz _ hb₀
    simpa [show (2 * z - b₀ + b₀) / 2 = z by ring] using this
  have hQC : Q ⊆ C := by
    intro z hz
    have := h _ ha₁ _ hz
    simpa [show (a₁ + (2 * z - a₁)) / 2 = z by ring] using this
  have hPQ : P ∩ Q ⊆ {(a₁ + b₀) / 2} := by
    intro z ⟨hzP, hzQ⟩
    have h1 : 2 * z - b₀ ≤ a₁ := le_csSup hK₁.bddAbove hzP
    have h2 : b₀ ≤ 2 * z - a₁ := csInf_le hK₂.bddBelow hzQ
    simp only [mem_singleton_iff]
    linarith
  have hQm : MeasurableSet Q := hK₂.isClosed.measurableSet.preimage (by fun_prop)
  have hun := measure_union_add_inter P hQm (μ := volume)
  have hint : volume (P ∩ Q) = 0 := measure_mono_null hPQ (by simp)
  rw [hint, add_zero, hvol, hvol] at hun
  have hle : volume (P ∪ Q) ≤ volume C := measure_mono (union_subset hPC hQC)
  rw [hun, ← mul_add] at hle
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal 2⁻¹ = 1 := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp [ENNReal.mul_inv_cancel]
  calc volume K₁ + volume K₂ = 2 * (ENNReal.ofReal 2⁻¹ * (volume K₁ + volume K₂)) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 * volume C := by gcongr

/-- **Midpoint Brunn–Minkowski on `ℝ`.** For nonempty measurable `A`, `B ⊆ ℝ` with
`(a + b)/2 ∈ C` for all `a ∈ A`, `b ∈ B`: `λ(A) + λ(B) ≤ 2 λ(C)` (`C` arbitrary; `λ` is
Lebesgue outer measure). Proved from the compact case by inner regularity. -/
theorem volume_add_volume_le_of_midpoint {A B C : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, (a + b) / 2 ∈ C) :
    volume A + volume B ≤ 2 * volume C := by
  obtain ⟨a, ha⟩ := hneA
  obtain ⟨b, hb⟩ := hneB
  have key : ∀ K₁, K₁ ⊆ A → IsCompact K₁ → ∀ K₂, K₂ ⊆ B → IsCompact K₂ →
      volume K₁ + volume K₂ ≤ 2 * volume C := by
    intro K₁ h₁ c₁ K₂ h₂ c₂
    calc volume K₁ + volume K₂ ≤ volume (insert a K₁) + volume (insert b K₂) := by
          gcongr <;> exact subset_insert _ _
      _ ≤ 2 * volume C := volume_add_volume_le_of_midpoint_compact (c₁.insert a)
          (c₂.insert b) (insert_nonempty _ _) (insert_nonempty _ _) fun x hx y hy =>
            h x (insert_subset ha h₁ hx) y (insert_subset hb h₂ hy)
  have e : ∀ S : Set ℝ, MeasurableSet S →
      volume S = ⨆ K, ⨆ (_ : K ⊆ S ∧ IsCompact K), volume K := by
    intro S hS
    rw [hS.measure_eq_iSup_isCompact volume]
    simp_rw [iSup_and]
  rw [e A hA, e B hB]
  exact ENNReal.biSup_add_biSup_le' ⟨∅, empty_subset _, isCompact_empty⟩
    ⟨∅, empty_subset _, isCompact_empty⟩ fun K₁ h₁ K₂ h₂ => key K₁ h₁.1 h₁.2 K₂ h₂.1 h₂.2

/-- The arithmetic–geometric mean inequality `4XY ≤ (X + Y)²` in `[0, ∞]`. -/
theorem four_mul_mul_le_add_sq_ennreal (X Y : ℝ≥0∞) : 4 * (X * Y) ≤ (X + Y) ^ 2 := by
  rcases eq_or_ne X ⊤ with rfl | hX
  · rcases eq_or_ne Y 0 with rfl | hY
    · simp
    · simp [top_add, hY]
  rcases eq_or_ne Y ⊤ with rfl | hY
  · rcases eq_or_ne X 0 with rfl | hX0
    · simp
    · simp [add_top, hX0]
  lift X to ℝ≥0 using hX
  lift Y to ℝ≥0 using hY
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((X : ℝ) - Y)]

/-- **Midpoint Prékopa–Leindler on `ℝ`, normalized case**: `f, g ≤ 1` with `sup f = sup g = 1`.
For `0 < t < 1`, `{h > t} ⊇ ({f > t} + {g > t})/2`, so by Brunn–Minkowski and the layer-cake
formula `∫f + ∫g ≤ 2∫h`; the arithmetic–geometric mean inequality concludes. -/
theorem prekopaLeindler_midpoint_of_normalized {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) (hfm : Measurable f) (hgm : Measurable g)
    (hhm : Measurable h) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfs : ∀ t < 1, ∃ x, t < f x) (hgs : ∀ t < 1, ∃ x, t < g x)
    (hfgh : ∀ x y, f x * g y ≤ h ((x + y) / 2) ^ 2) :
    (∫⁻ x, ENNReal.ofReal (f x)) * (∫⁻ x, ENNReal.ofReal (g x)) ≤
      (∫⁻ x, ENNReal.ofReal (h x)) ^ 2 := by
  have key : ∀ t ∈ Ioi (0 : ℝ), volume {x | t < f x} + volume {x | t < g x} ≤
      2 * volume {x | t < h x} := by
    intro t ht
    rcases lt_or_ge t 1 with ht1 | ht1
    · refine volume_add_volume_le_of_midpoint (measurableSet_lt measurable_const hfm)
        (measurableSet_lt measurable_const hgm) (hfs t ht1) (hgs t ht1) ?_
      intro x hx y hy
      simp only [mem_ofPred_eq] at hx hy ⊢
      have h1 : t * t < f x * g y := mul_lt_mul'' hx hy (le_of_lt ht) (le_of_lt ht)
      have h2 : t ^ 2 < h ((x + y) / 2) ^ 2 := by nlinarith [hfgh x y]
      exact lt_of_pow_lt_pow_left₀ 2 (hh0 _) h2
    · have ef : {x | t < f x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hf1 x).trans ht1
      have eg : {x | t < g x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hg1 x).trans ht1
      simp [ef, eg]
  have hsum : (∫⁻ x, ENNReal.ofReal (f x)) + (∫⁻ x, ENNReal.ofReal (g x)) ≤
      2 * ∫⁻ x, ENNReal.ofReal (h x) := by
    rw [lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall hf0) hfm.aemeasurable,
      lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall hg0) hgm.aemeasurable,
      lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall hh0) hhm.aemeasurable]
    calc _ ≤ ∫⁻ t in Ioi 0, (volume {x | t < f x} + volume {x | t < g x}) :=
          le_lintegral_add _ _
      _ ≤ ∫⁻ t in Ioi 0, 2 * volume {x | t < h x} := setLIntegral_mono' measurableSet_Ioi key
      _ = _ := lintegral_const_mul' _ _ (by norm_num)
  have h4 := four_mul_mul_le_add_sq_ennreal (∫⁻ x, ENNReal.ofReal (f x))
    (∫⁻ x, ENNReal.ofReal (g x))
  have h5 : (4 : ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal (f x)) * (∫⁻ x, ENNReal.ofReal (g x))) ≤
      4 * (∫⁻ x, ENNReal.ofReal (h x)) ^ 2 := by
    refine h4.trans ?_
    calc _ ≤ (2 * ∫⁻ x, ENNReal.ofReal (h x)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow]; norm_num
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h5

/-- **Midpoint Prékopa–Leindler inequality on `ℝ`**: for nonnegative measurable `f`, `g`, `h`
with `f`, `g` bounded and `f(x) g(y) ≤ h((x + y)/2)²` for all `x`, `y`,
`(∫ f)(∫ g) ≤ (∫ h)²` (Lebesgue integrals in `[0, ∞]`). Reduced to the normalized case by
scaling `f`, `g`, `h` by `sup f`, `sup g` and `√(sup f · sup g)`. -/
theorem prekopaLeindler_midpoint {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hh0 : ∀ x, 0 ≤ h x) (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g))
    (hfgh : ∀ x y, f x * g y ≤ h ((x + y) / 2) ^ 2) :
    (∫⁻ x, ENNReal.ofReal (f x)) * (∫⁻ x, ENNReal.ofReal (g x)) ≤
      (∫⁻ x, ENNReal.ofReal (h x)) ^ 2 := by
  set a := ⨆ x, f x
  set b := ⨆ x, g x
  have hfa : ∀ x, f x ≤ a := fun x => le_ciSup hfb x
  have hgb' : ∀ x, g x ≤ b := fun x => le_ciSup hgb x
  have ha0 : 0 ≤ a := (hf0 0).trans (hfa 0)
  have hb0 : 0 ≤ b := (hg0 0).trans (hgb' 0)
  rcases ha0.eq_or_lt with ha | ha
  · have : ∀ x, ENNReal.ofReal (f x) = 0 := fun x => by
      rw [ENNReal.ofReal_eq_zero]; rw [ha]; exact hfa x
    simp [this]
  rcases hb0.eq_or_lt with hb | hb
  · have : ∀ x, ENNReal.ofReal (g x) = 0 := fun x => by
      rw [ENNReal.ofReal_eq_zero]; rw [hb]; exact hgb' x
    simp [this]
  set c := Real.sqrt (a * b)
  have hc : 0 < c := Real.sqrt_pos.2 (mul_pos ha hb)
  have hc2 : c ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hN := prekopaLeindler_midpoint_of_normalized (f := fun x => f x / a)
    (g := fun x => g x / b) (h := fun x => h x / c) (fun x => div_nonneg (hf0 x) ha.le)
    (fun x => div_nonneg (hg0 x) hb.le) (fun x => div_nonneg (hh0 x) hc.le)
    (hfm.div_const a) (hgm.div_const b) (hhm.div_const c)
    (fun x => (div_le_one ha).2 (hfa x)) (fun x => (div_le_one hb).2 (hgb' x))
    (fun t ht => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show t * a < a by nlinarith)
      exact ⟨x, (lt_div_iff₀ ha).2 hx⟩)
    (fun t ht => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show t * b < b by nlinarith)
      exact ⟨x, (lt_div_iff₀ hb).2 hx⟩)
    (fun x y => by
      rw [div_pow, hc2, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hfgh x y) (mul_pos ha hb).le)
  have scale : ∀ (u : ℝ → ℝ) (r : ℝ), 0 < r → Measurable u →
      ∫⁻ x, ENNReal.ofReal (u x) = ENNReal.ofReal r * ∫⁻ x, ENNReal.ofReal (u x / r) := by
    intro u r hr hu
    rw [← lintegral_const_mul _ (hu.div_const r).ennreal_ofReal]
    congr 1 with x
    rw [← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne']
  rw [scale f a ha hfm, scale g b hb hgm, scale h c hc hhm]
  calc ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (f x / a)) *
        (ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (g x / b))
      = ENNReal.ofReal (a * b) * ((∫⁻ x, ENNReal.ofReal (f x / a)) *
          ∫⁻ x, ENNReal.ofReal (g x / b)) := by
        rw [ENNReal.ofReal_mul ha.le]; ring
    _ ≤ ENNReal.ofReal (a * b) * (∫⁻ x, ENNReal.ofReal (h x / c)) ^ 2 := by gcongr
    _ = _ := by rw [← hc2, ENNReal.ofReal_pow hc.le]; ring

end Line

/-! ### The Gaussian Prékopa–Leindler inequality -/

section GaussianPL

/-- The standard normal density is midpoint log-concave: `φ(x) φ(y) ≤ φ((x + y)/2)²`. -/
theorem gaussianPDFReal_mul_le_midpoint_sq (x y : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 ((x + y) / 2) ^ 2 := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  set c := (√(2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by positivity
  have he : Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) ≤
      Real.exp (-((x + y) / 2) ^ 2 / 2) ^ 2 := by
    rw [← Real.exp_add, sq (Real.exp _), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - y)])
  calc c * Real.exp (-x ^ 2 / 2) * (c * Real.exp (-y ^ 2 / 2))
      = c ^ 2 * (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by ring
    _ ≤ c ^ 2 * Real.exp (-((x + y) / 2) ^ 2 / 2) ^ 2 := by gcongr
    _ = _ := by ring

theorem gaussianPDFReal_zero_one_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ (√(2 * Real.pi))⁻¹ := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ (√(2 * Real.pi))⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

theorem lintegral_ofReal_gaussianReal_zero_one (f : ℝ → ℝ) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂gaussianReal 0 1 =
      ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf.ennreal_ofReal]
  congr 1 with x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]

/-- **Midpoint Prékopa–Leindler for the standard Gaussian measure on `ℝ`**: for measurable
`f, g, h : ℝ → [0, 1]` with `f(x) g(y) ≤ h((x + y)/2)²`,
`(∫ f dγ)(∫ g dγ) ≤ (∫ h dγ)²`. From `prekopaLeindler_midpoint` applied to `φf`, `φg`, `φh`. -/
theorem prekopaLeindler_midpoint_gaussianReal {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hfgh : ∀ x y, f x * g y ≤ h ((x + y) / 2) ^ 2) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂gaussianReal 0 1) *
        (∫⁻ x, ENNReal.ofReal (g x) ∂gaussianReal 0 1) ≤
      (∫⁻ x, ENNReal.ofReal (h x) ∂gaussianReal 0 1) ^ 2 := by
  rw [lintegral_ofReal_gaussianReal_zero_one f hfm, lintegral_ofReal_gaussianReal_zero_one g hgm,
    lintegral_ofReal_gaussianReal_zero_one h hhm]
  have hφ0 := gaussianPDFReal_nonneg (0 : ℝ) 1
  have hφm : Measurable (gaussianPDFReal 0 1) := measurable_gaussianPDFReal 0 1
  have bdd : ∀ u : ℝ → ℝ, (∀ x, 0 ≤ u x) → (∀ x, u x ≤ 1) →
      BddAbove (range fun x => gaussianPDFReal 0 1 x * u x) := by
    intro u hu0 hu1
    refine ⟨(√(2 * Real.pi))⁻¹, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc gaussianPDFReal 0 1 x * u x ≤ gaussianPDFReal 0 1 x * 1 := by
          gcongr; exacts [hφ0 x, hu1 x]
      _ ≤ _ := by rw [mul_one]; exact gaussianPDFReal_zero_one_le x
  refine prekopaLeindler_midpoint (fun x => mul_nonneg (hφ0 x) (hf0 x))
    (fun x => mul_nonneg (hφ0 x) (hg0 x)) (fun x => mul_nonneg (hφ0 x) (hh0 x))
    (hφm.mul hfm) (hφm.mul hgm) (hφm.mul hhm) (bdd f hf0 hf1) (bdd g hg0 hg1) fun x y => ?_
  calc gaussianPDFReal 0 1 x * f x * (gaussianPDFReal 0 1 y * g y)
      = (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y) * (f x * g y) := by ring
    _ ≤ gaussianPDFReal 0 1 ((x + y) / 2) ^ 2 * h ((x + y) / 2) ^ 2 := by
        gcongr
        · exact mul_nonneg (hf0 x) (hg0 y)
        · exact gaussianPDFReal_mul_le_midpoint_sq x y
        · exact hfgh x y
    _ = _ := by ring

/-- The standard Gaussian measure `γₙ` on `Fin n → ℝ`, the product of `n` copies of `N(0, 1)`.
It is definitionally `EmpiricalProcess.BernoulliProcess.stdGaussianProd`; it is redefined here so
that this file imports only Mathlib. -/
noncomputable abbrev stdGaussianProd (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

theorem fin_cons_midpoint {n : ℕ} (s t : ℝ) (x y : Fin n → ℝ) :
    (Fin.cons ((s + t) / 2) ((2 : ℝ)⁻¹ • (x + y)) : Fin (n + 1) → ℝ) =
      (2 : ℝ)⁻¹ • ((Fin.cons s x : Fin (n + 1) → ℝ) + Fin.cons t y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp; ring
  · simp [mul_add]

theorem lintegral_ofReal_le_one_of_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ) (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ 1 := by
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ _, 1 ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_one.2 (hf1 x)
    _ = 1 := by simp

/-- **Midpoint Prékopa–Leindler for the standard Gaussian measure on `ℝⁿ`**: for measurable
`f, g, h : ℝⁿ → [0, 1]` with `f(x) g(y) ≤ h((x + y)/2)²` for all `x`, `y`,
`(∫ f dγₙ)(∫ g dγₙ) ≤ (∫ h dγₙ)²`. By induction on `n`, splitting off the first coordinate
(Tonelli) and applying `prekopaLeindler_midpoint_gaussianReal` to the sections. -/
theorem prekopaLeindler_midpoint_stdGaussianProd (n : ℕ) :
    ∀ {f g h : (Fin n → ℝ) → ℝ}, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    (∀ x, 0 ≤ h x) → (∀ x, f x ≤ 1) → (∀ x, g x ≤ 1) → (∀ x, h x ≤ 1) →
    Measurable f → Measurable g → Measurable h →
    (∀ x y, f x * g y ≤ h ((2 : ℝ)⁻¹ • (x + y)) ^ 2) →
    (∫⁻ x, ENNReal.ofReal (f x) ∂stdGaussianProd n) *
        (∫⁻ x, ENNReal.ofReal (g x) ∂stdGaussianProd n) ≤
      (∫⁻ x, ENNReal.ofReal (h x) ∂stdGaussianProd n) ^ 2 := by
  induction n with
  | zero =>
    intro f g h hf0 hg0 hh0 hf1 hg1 hh1 hfm hgm hhm hfgh
    have hd : stdGaussianProd 0 = Measure.dirac (fun i => Fin.elim0 i) :=
      Measure.pi_of_empty _ _
    rw [hd, lintegral_dirac, lintegral_dirac, lintegral_dirac]
    set x : Fin 0 → ℝ := fun i => Fin.elim0 i
    have := hfgh x x
    rw [Subsingleton.elim ((2 : ℝ)⁻¹ • (x + x)) x] at this
    rw [← ENNReal.ofReal_mul (hf0 x), ← ENNReal.ofReal_pow (hh0 x)]
    exact ENNReal.ofReal_le_ofReal this
  | succ n ih =>
    intro f g h hf0 hg0 hh0 hf1 hg1 hh1 hfm hgm hhm hfgh
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1)
      0).symm
    let S : ((Fin (n + 1) → ℝ) → ℝ) → (Fin n → ℝ) → ℝ := fun u x =>
      (∫⁻ s, ENNReal.ofReal (u (Fin.cons s x)) ∂gaussianReal 0 1).toReal
    have hcons : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) :=
      by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have hS : ∀ u : (Fin (n + 1) → ℝ) → ℝ, Measurable u → (∀ x, u x ≤ 1) →
        Measurable (S u) ∧ (∀ x, 0 ≤ S u x) ∧ (∀ x, S u x ≤ 1) ∧
        (∀ x, ENNReal.ofReal (S u x) =
          ∫⁻ s, ENNReal.ofReal (u (Fin.cons s x)) ∂gaussianReal 0 1) ∧
        ∫⁻ x, ENNReal.ofReal (u x) ∂stdGaussianProd (n + 1) =
          ∫⁻ x, ENNReal.ofReal (S u x) ∂stdGaussianProd n := by
      intro u hu hu1
      have hfin : ∀ x, ∫⁻ s, ENNReal.ofReal (u (Fin.cons s x)) ∂gaussianReal 0 1 ≤ 1 :=
        fun x => lintegral_ofReal_le_one_of_le_one _ _ fun s => hu1 _
      have hm : Measurable fun x : Fin n → ℝ =>
          ∫⁻ s, ENNReal.ofReal (u (Fin.cons s x)) ∂gaussianReal 0 1 :=
        Measurable.lintegral_prod_left' (hu.comp hcons).ennreal_ofReal
      have hofReal : ∀ x, ENNReal.ofReal (S u x) =
          ∫⁻ s, ENNReal.ofReal (u (Fin.cons s x)) ∂gaussianReal 0 1 := fun x =>
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hfin x))
      refine ⟨hm.ennreal_toReal, fun x => ENNReal.toReal_nonneg, fun x => ?_, hofReal, ?_⟩
      · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hfin x)
      · rw [← hmp.lintegral_comp hu.ennreal_ofReal]
        rw [lintegral_prod_symm (f := fun a : ℝ × (Fin n → ℝ) => ENNReal.ofReal
          (u ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm a)))
          ((hu.comp (MeasurableEquiv.measurable _)).ennreal_ofReal.aemeasurable)]
        congr 1 with x
        rw [hofReal]
        congr 1 with s
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨hFm, hF0, hF1, hFe, hFi⟩ := hS f hfm hf1
    obtain ⟨hGm, hG0, hG1, hGe, hGi⟩ := hS g hgm hg1
    obtain ⟨hHm, hH0, hH1, hHe, hHi⟩ := hS h hhm hh1
    rw [hFi, hGi, hHi]
    refine ih hF0 hG0 hH0 hF1 hG1 hH1 hFm hGm hHm fun x y => ?_
    have h1 := prekopaLeindler_midpoint_gaussianReal (f := fun s => f (Fin.cons s x))
      (g := fun t => g (Fin.cons t y)) (h := fun u => h (Fin.cons u ((2 : ℝ)⁻¹ • (x + y))))
      (fun _ => hf0 _) (fun _ => hg0 _) (fun _ => hh0 _) (fun _ => hf1 _) (fun _ => hg1 _)
      (hfm.comp (by fun_prop)) (hgm.comp (by fun_prop)) (hhm.comp (by fun_prop)) fun s t => by
        rw [fin_cons_midpoint]; exact hfgh _ _
    rw [← hFe, ← hGe, ← hHe, ← ENNReal.ofReal_mul (hF0 x), ← ENNReal.ofReal_pow (hH0 _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- **Midpoint log-concavity of the standard Gaussian measure on `ℝⁿ`**: for measurable `A`,
`B`, `K` with `(a + b)/2 ∈ K` whenever `a ∈ A`, `b ∈ B`, `γₙ(A) γₙ(B) ≤ γₙ(K)²`. -/
theorem stdGaussianProd_mul_le_sq {n : ℕ} {A B K : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hK : MeasurableSet K)
    (h : ∀ a ∈ A, ∀ b ∈ B, (2 : ℝ)⁻¹ • (a + b) ∈ K) :
    stdGaussianProd n A * stdGaussianProd n B ≤ stdGaussianProd n K ^ 2 := by
  classical
  have e : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      ∫⁻ x, ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) x) ∂stdGaussianProd n =
        stdGaussianProd n S := by
    intro S hS
    rw [← lintegral_indicator_one hS]
    congr 1 with x
    by_cases hx : x ∈ S <;> simp [hx]
  have i0 : ∀ (S : Set (Fin n → ℝ)) x, 0 ≤ S.indicator (fun _ => (1 : ℝ)) x := fun S x => by
    by_cases hx : x ∈ S <;> simp [hx]
  have i1 : ∀ (S : Set (Fin n → ℝ)) x, S.indicator (fun _ => (1 : ℝ)) x ≤ 1 := fun S x => by
    by_cases hx : x ∈ S <;> simp [hx]
  rw [← e A hA, ← e B hB, ← e K hK]
  refine prekopaLeindler_midpoint_stdGaussianProd n (i0 A) (i0 B) (i0 K) (i1 A) (i1 B) (i1 K)
    (measurable_const.indicator hA) (measurable_const.indicator hB)
    (measurable_const.indicator hK) fun x y => ?_
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (h x hx y hy)]
      norm_num
    · rw [Set.indicator_of_notMem hy, mul_zero]; positivity
  · rw [Set.indicator_of_notMem hx, zero_mul]; positivity

/-- Midpoint log-concavity transfers to images of `γₙ` under maps preserving midpoints (for
instance linear or affine maps). -/
theorem map_stdGaussianProd_mul_le_sq {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (φ : (Fin n → ℝ) → E) (hφ : Measurable φ)
    (hmid : ∀ x y, φ ((2 : ℝ)⁻¹ • (x + y)) = (2 : ℝ)⁻¹ • (φ x + φ y))
    {A B K : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) (hK : MeasurableSet K)
    (h : ∀ a ∈ A, ∀ b ∈ B, (2 : ℝ)⁻¹ • (a + b) ∈ K) :
    (stdGaussianProd n).map φ A * (stdGaussianProd n).map φ B ≤
      (stdGaussianProd n).map φ K ^ 2 := by
  rw [Measure.map_apply hφ hA, Measure.map_apply hφ hB, Measure.map_apply hφ hK]
  exact stdGaussianProd_mul_le_sq (hφ hA) (hφ hB) (hφ hK) fun a ha b hb => by
    show φ _ ∈ K
    rw [hmid]; exact h _ ha _ hb

end GaussianPL

/-! ### Centred Gaussian laws on `ℝᵏ` -/

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariance matrix `(Cov(xᵢ, xⱼ))ᵢⱼ` of a measure on `EuclideanSpace ℝ ι`. -/
noncomputable def gaussianCovMatrix (ν : Measure (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    covarianceBilin ν (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem covarianceBilin_eq_dotProduct_gaussianCovMatrix (ν : Measure (EuclideanSpace ℝ ι))
    (x y : EuclideanSpace ℝ ι) : covarianceBilin ν x y = x ⬝ᵥ gaussianCovMatrix ν *ᵥ y := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x,
    ← (EuclideanSpace.basisFun ι ℝ).sum_repr y]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec, gaussianCovMatrix,
    Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem gaussianCovMatrix_posSemidef (ν : Measure (EuclideanSpace ℝ ι)) :
    (gaussianCovMatrix ν).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x => ?_⟩
  · simp [gaussianCovMatrix, covarianceBilin_comm]
  · have := covarianceBilin_self_nonneg (μ := ν) (WithLp.toLp 2 x)
    rw [covarianceBilin_eq_dotProduct_gaussianCovMatrix] at this
    simpa using this

/-- A centered Gaussian measure on `EuclideanSpace ℝ ι` is the multivariate Gaussian with its
covariance matrix. -/
theorem eq_multivariateGaussian_gaussianCovMatrix (ν : Measure (EuclideanSpace ℝ ι))
    [IsGaussian ν] (h0 : ν[id] = 0) : ν = multivariateGaussian 0 (gaussianCovMatrix ν) := by
  apply IsGaussian.ext
  · rw [h0, integral_id_multivariateGaussian']
  · ext x y
    rw [covarianceBilin_multivariateGaussian (gaussianCovMatrix_posSemidef ν),
      covarianceBilin_eq_dotProduct_gaussianCovMatrix]

/-- A centered Gaussian measure on `EuclideanSpace ℝ ι` is the image of the standard Gaussian
measure `γₙ` under a measurable map preserving midpoints (a linear map). -/
theorem exists_eq_map_stdGaussianProd (ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian ν]
    (h0 : ν[id] = 0) :
    ∃ (n : ℕ) (φ : (Fin n → ℝ) → EuclideanSpace ℝ ι), Measurable φ ∧
      (∀ x y, φ ((2 : ℝ)⁻¹ • (x + y)) = (2 : ℝ)⁻¹ • (φ x + φ y)) ∧
      ν = (stdGaussianProd n).map φ := by
  set S := gaussianCovMatrix ν
  refine ⟨Module.finrank ℝ (EuclideanSpace ℝ ι), fun x => (0 : EuclideanSpace ℝ ι) +
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
      (∑ i, x i • stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι) i), by fun_prop, ?_, ?_⟩
  · intro x y
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, map_add, map_smul, zero_add, smul_add]
  · rw [eq_multivariateGaussian_gaussianCovMatrix ν h0, multivariateGaussian, stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

end Euclidean

section Centered

/-- A measure all of whose one-dimensional projections are centered normal laws is Gaussian. -/
theorem isGaussian_of_centeredGaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
    (hν : ∀ L : StrongDual ℝ E, ∃ σ : ℝ≥0, ν.map L = gaussianReal 0 σ) : IsGaussian ν :=
  isGaussian_of_map_eq_gaussianReal fun L => let ⟨σ, h⟩ := hν L; ⟨0, σ, h⟩

theorem integral_id_eq_zero_of_centeredGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E}
    (hν : ∀ L : StrongDual ℝ E, ∃ σ : ℝ≥0, ν.map L = gaussianReal 0 σ) : ν[id] = 0 := by
  have := isGaussian_of_centeredGaussian hν
  set m := ν[id]
  obtain ⟨σ, hσ⟩ := hν (innerSL ℝ m)
  have h1 : ∫ x, innerSL ℝ m (id x) ∂ν = innerSL ℝ m m :=
    (innerSL ℝ m).integral_comp_comm IsGaussian.integrable_id
  have h2 : ∫ y, y ∂(ν.map (innerSL ℝ m)) = ∫ x, innerSL ℝ m x ∂ν :=
    integral_map (innerSL ℝ m).continuous.aemeasurable aestronglyMeasurable_id
  rw [hσ, integral_id_gaussianReal] at h2
  have : inner ℝ m m = (0 : ℝ) := by
    rw [← innerSL_apply_apply ℝ, ← h1]; exact h2.symm
  exact inner_self_eq_zero.1 this

/-- A centered Gaussian law (in the sense that every projection is `N(0, σ²)`) on a separable
Banach space is symmetric. -/
theorem map_neg_eq_self_of_centeredGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    (hν : ∀ L : StrongDual ℝ E, ∃ σ : ℝ≥0, ν.map L = gaussianReal 0 σ) :
    ν.map (fun x => -x) = ν := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable measurable_neg]
  obtain ⟨σ, hσ⟩ := hν L
  have : (L ∘ fun x => -x) = (fun t => -t) ∘ L := by funext x; simp
  have key : ν.map (L ∘ fun x => -x) = ν.map L := by
    rw [this, ← Measure.map_map measurable_neg L.continuous.measurable, hσ,
      gaussianReal_map_neg, neg_zero]
  rw [key]

/-- **Midpoint log-concavity of centered Gaussian laws on `ℝᵏ`** (the midpoint case of Borell's
log-concavity of Gaussian measures): if every projection of `ν` is `N(0, σ²)` and
`(a + b)/2 ∈ K` whenever `a ∈ A`, `b ∈ B`, then `ν(A) ν(B) ≤ ν(K)²`. -/
theorem measure_mul_le_sq_of_centeredGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure (EuclideanSpace ℝ ι)}
    (hν : ∀ L : StrongDual ℝ (EuclideanSpace ℝ ι), ∃ σ : ℝ≥0, ν.map L = gaussianReal 0 σ)
    {A B K : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hK : MeasurableSet K) (h : ∀ a ∈ A, ∀ b ∈ B, (2 : ℝ)⁻¹ • (a + b) ∈ K) :
    ν A * ν B ≤ ν K ^ 2 := by
  have := isGaussian_of_centeredGaussian hν
  obtain ⟨n, φ, hφ, hmid, hrep⟩ :=
    exists_eq_map_stdGaussianProd ν (integral_id_eq_zero_of_centeredGaussian hν)
  rw [hrep]
  exact map_stdGaussianProd_mul_le_sq φ hφ hmid hA hB hK h

/-- **Anderson's inequality in `ℝᵏ` for centered Gaussian laws** (the finite-dimensional case
of Lemma 3.12.4, which the book's proof on p. 563 states without proof): for a measurable,
convex, symmetric `K` and every `a`, `ν(K − a) ≤ ν(K)`. -/
theorem anderson_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure (EuclideanSpace ℝ ι)}
    (hν : ∀ L : StrongDual ℝ (EuclideanSpace ℝ ι), ∃ σ : ℝ≥0, ν.map L = gaussianReal 0 σ)
    {K : Set (EuclideanSpace ℝ ι)} (hK : MeasurableSet K) (hconv : Convex ℝ K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (a : EuclideanSpace ℝ ι) :
    ν {x | x + a ∈ K} ≤ ν K := by
  have := isGaussian_of_centeredGaussian hν
  set A := {x | x + a ∈ K}
  set B := {x | x + -a ∈ K}
  have hAm : MeasurableSet A := hK.preimage (measurable_id.add_const a)
  have hBm : MeasurableSet B := hK.preimage (measurable_id.add_const (-a))
  have hBA : ν B = ν A := by
    have : B = (fun x => -x) ⁻¹' A := by
      ext x
      simp only [mem_preimage, A, B, mem_ofPred_eq]
      constructor
      · intro h
        have := hsymm _ h
        rwa [show -(x + -a) = -x + a by abel] at this
      · intro h
        have := hsymm _ h
        rwa [show -(-x + a) = x + -a by abel] at this
    rw [this, ← Measure.map_apply measurable_neg hAm, map_neg_eq_self_of_centeredGaussian hν]
  have hmid' : ∀ x ∈ A, ∀ y ∈ B, (2 : ℝ)⁻¹ • (x + y) ∈ K := fun x hx y hy => by
    have := hconv hx hy (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)
    convert this using 1
    module
  have := measure_mul_le_sq_of_centeredGaussian hν hAm hBm hK hmid'
  rw [hBA, ← sq] at this
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 this

end Centered

/-! ### The Banach-space case -/

section Banach

variable {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {G W : Ω → B}

/-- **Anderson's inequality for cylinder sets**: for `G` centered Gaussian (every `b*G` is
`N(0, σ²)`), `W` independent of `G`, a continuous linear `T : B → ℝᵏ` and a measurable convex
symmetric `K ⊆ ℝᵏ`, `P(T(G + W) ∈ K) ≤ P(TG ∈ K)`. -/
theorem anderson_cylinder (hG : Measurable G) (hW : Measurable W) (hind : IndepFun G W μ)
    (hGauss : ∀ b : StrongDual ℝ B, ∃ σ : ℝ≥0, μ.map (fun ω => b (G ω)) = gaussianReal 0 σ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : B →L[ℝ] EuclideanSpace ℝ ι)
    {K : Set (EuclideanSpace ℝ ι)} (hK : MeasurableSet K) (hconv : Convex ℝ K)
    (hsymm : ∀ x ∈ K, -x ∈ K) :
    μ {ω | T (G ω + W ω) ∈ K} ≤ μ {ω | T (G ω) ∈ K} := by
  set X := fun ω => T (G ω)
  set Y := fun ω => T (W ω)
  have hX : Measurable X := T.measurable.comp hG
  have hY : Measurable Y := T.measurable.comp hW
  have hind' : IndepFun X Y μ := hind.comp T.measurable T.measurable
  have hνX : ∀ L : StrongDual ℝ (EuclideanSpace ℝ ι), ∃ σ : ℝ≥0,
      (μ.map X).map L = gaussianReal 0 σ := fun L => by
    obtain ⟨σ, h⟩ := hGauss (L.comp T)
    exact ⟨σ, by rw [Measure.map_map L.measurable hX]; exact h⟩
  have hS : MeasurableSet {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | p.1 + p.2 ∈ K} :=
    hK.preimage (measurable_fst.add measurable_snd)
  have e1 : μ {ω | T (G ω + W ω) ∈ K} =
      (μ.map fun ω => (X ω, Y ω)) {p | p.1 + p.2 ∈ K} := by
    rw [Measure.map_apply (hX.prodMk hY) hS]
    congr 1 with ω
    simp [X, Y, map_add]
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  rw [e1, (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind',
    Measure.prod_apply_symm hS]
  calc ∫⁻ y, (μ.map X) ((fun x => (x, y)) ⁻¹' {p | p.1 + p.2 ∈ K}) ∂(μ.map Y)
      ≤ ∫⁻ _, (μ.map X) K ∂(μ.map Y) :=
        lintegral_mono fun y => anderson_euclidean hνX hK hconv hsymm y
    _ = (μ.map X) K := by simp
    _ = μ {ω | T (G ω) ∈ K} := Measure.map_apply hX hK

omit [MeasurableSpace B] [BorelSpace B] in
/-- **Cylinder approximation of closed convex symmetric sets** (the approximation "by cylinder
functions" of the proof of Lemma 3.12.4, p. 563): for closed, convex, symmetric `C`, compact `K`
and `δ > 0` there are finitely many `b*ᵢ ∈ B*` and a closed convex symmetric `K' ⊆ ℝᵏ` with
`C ⊆ T⁻¹K'` and `K ∩ T⁻¹K' ⊆ C^δ`, where `T = (b*ᵢ)ᵢ` and `C^δ` is the open `δ`-thickening.
The `b*ᵢ` are Hahn–Banach separators of finitely many points of the compact `K \ C^δ` from
`C`. -/
theorem exists_cylinder_approx {C K : Set B} (hC : IsClosed C) (hconv : Convex ℝ C)
    (hsymm : ∀ x ∈ C, -x ∈ C) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset B) (T : B →L[ℝ] EuclideanSpace ℝ s) (K' : Set (EuclideanSpace ℝ s)),
      IsClosed K' ∧ Convex ℝ K' ∧ (∀ z ∈ K', -z ∈ K') ∧ C ⊆ T ⁻¹' K' ∧
      K ∩ T ⁻¹' K' ⊆ Metric.thickening δ C := by
  classical
  set D := K \ Metric.thickening δ C
  have hD : IsCompact D := hK.diff Metric.isOpen_thickening
  have hsep : ∀ x ∈ D, ∃ (f : StrongDual ℝ B) (u : ℝ), (∀ a ∈ C, f a < u) ∧ u < f x :=
    fun x hx => geometric_hahn_banach_closed_point hconv hC
      fun hxC => hx.2 (Metric.self_subset_thickening hδ C hxC)
  choose! F U hFU using hsep
  obtain ⟨t, htD, hcover⟩ := hD.elim_nhds_subcover (fun x => {y | U x < F x y})
    fun x hx => (isOpen_lt continuous_const (F x).continuous).mem_nhds (hFU x hx).2
  set e := EuclideanSpace.equiv t ℝ
  set V : Set (t → ℝ) := {v | ∀ i, |v i| ≤ U i}
  set T : B →L[ℝ] EuclideanSpace ℝ t :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i : t => F i)
  have hT : ∀ y, e (T y) = fun i : t => F (i : B) y := fun y => by simp [T]
  have hVc : IsClosed V := by
    simp only [V, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  have hVv : Convex ℝ V := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * U i + b * U i := by gcongr; exacts [hx i, hy i]
      _ = U i := by rw [← add_mul, hab, one_mul]
  refine ⟨t, T, e ⁻¹' V, hVc.preimage e.continuous, hVv.linear_preimage e.toLinearMap, ?_, ?_,
    ?_⟩
  · intro z hz i
    simpa [map_neg, abs_neg] using hz i
  · intro a ha
    show e (T a) ∈ V
    rw [hT]
    intro i
    have h1 := (hFU i (htD i i.2)).1 a ha
    have h2 := (hFU i (htD i i.2)).1 (-a) (hsymm a ha)
    rw [map_neg] at h2
    exact abs_le.2 ⟨by linarith, h1.le⟩
  · rintro y ⟨hyK, hyT⟩
    by_contra hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.1 (hcover ⟨hyK, hy⟩)
    have : e (T y) ∈ V := hyT
    rw [hT] at this
    have h3 := this ⟨i, hi⟩
    simp only [mem_ofPred_eq] at hiy
    exact absurd ((le_abs_self _).trans h3) (not_le.2 hiy)

/-- **Anderson's lemma for one closed convex symmetric set, measurable form.** For tight,
measurable, centered Gaussian `G`, measurable `W` independent of `G` and closed, convex, symmetric
`C`, there is a measurable `E ⊆ {G + W ∉ C}` with `P(G ∉ C) ≤ P(E)`. (`E` is a countable union of
cylinder events; no measurability of `G + W` is needed.) -/
theorem anderson_exists_measurableSet (hG : Measurable G) (hGt : IsTightMeasureSet {μ.map G})
    (hW : Measurable W) (hind : IndepFun G W μ)
    (hGauss : ∀ b : StrongDual ℝ B, ∃ σ : ℝ≥0, μ.map (fun ω => b (G ω)) = gaussianReal 0 σ)
    {C : Set B} (hC : IsClosed C) (hconv : Convex ℝ C) (hsymm : ∀ x ∈ C, -x ∈ C) :
    ∃ E : Set Ω, MeasurableSet E ∧ E ⊆ {ω | G ω + W ω ∉ C} ∧ μ {ω | G ω ∉ C} ≤ μ E := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hGt
  have hKn : ∀ n : ℕ, ∃ K : Set B, IsCompact K ∧
      (μ.map G) Kᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    obtain ⟨K, hK, h⟩ :=
      hGt (ENNReal.ofReal (1 / ((n : ℝ) + 1))) (ENNReal.ofReal_pos.2 (by positivity))
    exact ⟨K, hK, h _ (mem_singleton _)⟩
  choose K hK hKμ using hKn
  have hap : ∀ n : ℕ, ∃ (s : Finset B) (T : B →L[ℝ] EuclideanSpace ℝ s)
      (K' : Set (EuclideanSpace ℝ s)), IsClosed K' ∧ Convex ℝ K' ∧ (∀ z ∈ K', -z ∈ K') ∧
      C ⊆ T ⁻¹' K' ∧ K n ∩ T ⁻¹' K' ⊆ Metric.thickening (1 / ((n : ℝ) + 1)) C :=
    fun n => exists_cylinder_approx (δ := 1 / ((n : ℝ) + 1)) hC hconv hsymm (hK n)
      (by positivity)
  choose s T K' hK'c hK'v hK's hCT hKT using hap
  have hm : ∀ n, Measurable fun ω => T n (G ω + W ω) := fun n => by
    simp_rw [map_add]
    exact ((T n).measurable.comp hG).add ((T n).measurable.comp hW)
  set E := ⋃ n, {ω | T n (G ω + W ω) ∉ K' n}
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun n => hm n (hK'c n).measurableSet.compl
  refine ⟨E, hEm, ?_, ?_⟩
  · intro ω hω
    obtain ⟨n, hn⟩ := mem_iUnion.1 hω
    exact fun hC' => hn (hCT n hC')
  have hEc : ∀ n : ℕ, μ Eᶜ ≤ (μ.map G) (Metric.thickening (1 / ((n : ℝ) + 1)) C) +
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    calc μ Eᶜ ≤ μ {ω | T n (G ω + W ω) ∈ K' n} := measure_mono fun ω hω => by
          simp only [E, mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq, not_not] at hω
          exact hω n
      _ ≤ μ {ω | T n (G ω) ∈ K' n} :=
          anderson_cylinder hG hW hind hGauss (T n) (hK'c n).measurableSet (hK'v n) (hK's n)
      _ ≤ μ (G ⁻¹' Metric.thickening (1 / ((n : ℝ) + 1)) C ∪ G ⁻¹' (K n)ᶜ) :=
          measure_mono fun ω hω => by
            by_cases h : G ω ∈ K n
            · exact Or.inl (hKT n ⟨h, hω⟩)
            · exact Or.inr h
      _ ≤ μ (G ⁻¹' Metric.thickening (1 / ((n : ℝ) + 1)) C) + μ (G ⁻¹' (K n)ᶜ) :=
          measure_union_le _ _
      _ ≤ _ := by
          rw [← Measure.map_apply hG Metric.isOpen_thickening.measurableSet,
            ← Measure.map_apply hG (hK n).isClosed.measurableSet.compl]
          gcongr
          exact hKμ n
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  have hlim : Tendsto (fun n : ℕ => (μ.map G) (Metric.thickening (1 / ((n : ℝ) + 1)) C) +
      ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 ((μ.map G) C + 0)) := by
    refine Tendsto.add ?_ ?_
    · exact (tendsto_measure_thickening_of_isClosed (μ := μ.map G)
        ⟨1, one_pos, measure_ne_top _ _⟩ hC).comp hδ
    · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim
  have hEcC : μ Eᶜ ≤ μ (G ⁻¹' C) := by
    rw [← Measure.map_apply hG hC.measurableSet]
    exact ge_of_tendsto' hlim hEc
  calc μ {ω | G ω ∉ C} = 1 - μ (G ⁻¹' C) := by
        rw [show {ω | G ω ∉ C} = (G ⁻¹' C)ᶜ from rfl,
          prob_compl_eq_one_sub (hG hC.measurableSet)]
    _ ≤ 1 - μ Eᶜ := tsub_le_tsub_left hEcC 1
    _ = μ E := by
        rw [prob_compl_eq_one_sub hEm, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- **Lemma 3.12.4 (Anderson's lemma), set form** (p. 562): for tight, measurable, centered
Gaussian `G`, measurable `W` independent of `G` and closed, convex, symmetric `C`,
`P(G + W ∈ C) ≤ P(G ∈ C)`. The left side is the outer measure of a possibly non-measurable set.
`W` need not be tight. -/
theorem measure_add_mem_le_of_centeredGaussian (hG : Measurable G)
    (hGt : IsTightMeasureSet {μ.map G}) (hW : Measurable W) (hind : IndepFun G W μ)
    (hGauss : ∀ b : StrongDual ℝ B, ∃ σ : ℝ≥0, μ.map (fun ω => b (G ω)) = gaussianReal 0 σ)
    {C : Set B} (hC : IsClosed C) (hconv : Convex ℝ C) (hsymm : ∀ x ∈ C, -x ∈ C) :
    μ {ω | G ω + W ω ∈ C} ≤ μ {ω | G ω ∈ C} := by
  obtain ⟨E, hEm, hEsub, hEμ⟩ :=
    anderson_exists_measurableSet hG hGt hW hind hGauss hC hconv hsymm
  calc μ {ω | G ω + W ω ∈ C} ≤ μ Eᶜ := measure_mono fun ω hω hωE => hEsub hωE hω
    _ = 1 - μ E := prob_compl_eq_one_sub hEm
    _ ≤ 1 - μ {ω | G ω ∉ C} := tsub_le_tsub_left hEμ 1
    _ = μ {ω | G ω ∈ C} := by
        rw [show {ω | G ω ∉ C} = (G ⁻¹' C)ᶜ from rfl,
          prob_compl_eq_one_sub (hG hC.measurableSet),
          ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
        rfl

/-- The "in particular" of **Lemma 3.12.4** (p. 562): `P(‖G + W‖ ≤ c) ≤ P(‖G‖ ≤ c)`. -/
theorem measure_norm_add_le_le_of_centeredGaussian (hG : Measurable G)
    (hGt : IsTightMeasureSet {μ.map G}) (hW : Measurable W) (hind : IndepFun G W μ)
    (hGauss : ∀ b : StrongDual ℝ B, ∃ σ : ℝ≥0, μ.map (fun ω => b (G ω)) = gaussianReal 0 σ)
    (c : ℝ) : μ {ω | ‖G ω + W ω‖ ≤ c} ≤ μ {ω | ‖G ω‖ ≤ c} := by
  have h := measure_add_mem_le_of_centeredGaussian hG hGt hW hind hGauss
    (C := Metric.closedBall (0 : B) c) Metric.isClosed_closedBall (convex_closedBall 0 c)
    fun x hx => by simpa using hx
  simpa [mem_closedBall_zero_iff] using h

/-- **Lemma 3.12.4 (Anderson's lemma)** (p. 562), in the library's general form: for `ℓ ≥ 0`
whose sublevel sets `{ℓ ≤ c}` are closed, convex and symmetric (the book's subconvex maps), a
tight, measurable Gaussian `G` with every `b*G` centered normal, and a measurable `W` independent
of `G`, `E ℓ(G) ≤ E ℓ(G + W)`, where the right side is the lower integral `∫⁻` of a possibly
non-measurable integrand. The book's hypothesis that `W` is tight is dropped.

The proof bounds `ℓ(G + W)` below by the measurable `Y = sup_{q ∈ ℚ} q 1_{E_q}`, with `E_q`
from `anderson_exists_measurableSet` for `C = {ℓ ≤ q}`, and compares tail probabilities in
the layer-cake formula. -/
theorem anderson_lintegral_le {ℓ : B → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y)
    (hℓ : ∀ c : ℝ, IsClosed {y | ℓ y ≤ c} ∧ Convex ℝ {y | ℓ y ≤ c} ∧
      ∀ y, ℓ y ≤ c → ℓ (-y) ≤ c) (hG : Measurable G)
    (hGt : IsTightMeasureSet {μ.map G})
    (hGauss : ∀ b : StrongDual ℝ B, ∃ σ : ℝ≥0, μ.map (fun ω => b (G ω)) = gaussianReal 0 σ)
    (hW : Measurable W) (hind : IndepFun G W μ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (ℓ (G ω + W ω)) ∂μ := by
  classical
  have hlev : ∀ c : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ E ⊆ {ω | G ω + W ω ∉ {y | ℓ y ≤ c}} ∧
      μ {ω | G ω ∉ {y | ℓ y ≤ c}} ≤ μ E := fun c =>
    anderson_exists_measurableSet hG hGt hW hind hGauss (hℓ c).1 (hℓ c).2.1
      fun y hy => (hℓ c).2.2 y hy
  choose E hEm hEsub hEμ using hlev
  set Y : Ω → ℝ≥0∞ := fun ω => ⨆ q : ℚ, (E q).indicator (fun _ => ENNReal.ofReal q) ω
  have hYm : Measurable Y := Measurable.iSup fun q => measurable_const.indicator (hEm q)
  have hYle : ∀ ω, Y ω ≤ ENNReal.ofReal (ℓ (G ω + W ω)) := fun ω => iSup_le fun q => by
    by_cases hω : ω ∈ E q
    · rw [Set.indicator_of_mem hω]
      have := hEsub q hω
      simp only [mem_ofPred_eq, not_le] at this
      exact ENNReal.ofReal_le_ofReal this.le
    · rw [Set.indicator_of_notMem hω]; exact zero_le
  have hℓm : Measurable ℓ :=
    (lowerSemicontinuous_iff_isClosed_preimage.2 fun c => (hℓ c).1).measurable
  refine le_trans ?_ (lintegral_mono hYle)
  have hXm : Measurable fun ω => ℓ (G ω) := hℓm.comp hG
  have hYfin : ∀ ω, Y ω ≠ ∞ := fun ω => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hYle ω)
  have hYeq : ∫⁻ ω, Y ω ∂μ = ∫⁻ ω, ENNReal.ofReal (Y ω).toReal ∂μ :=
    lintegral_congr fun ω => (ENNReal.ofReal_toReal (hYfin ω)).symm
  rw [hYeq, lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun ω => hℓ0 _)
      hXm.aemeasurable,
    lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun ω => ENNReal.toReal_nonneg)
      hYm.ennreal_toReal.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hU : {ω | t < ℓ (G ω)} =
      ⋃ q : {q : ℚ // t < (q : ℝ)}, {ω | ((q : ℚ) : ℝ) < ℓ (G ω)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact ⟨⟨q, hq1⟩, hq2⟩
    · rintro ⟨q, hq⟩
      exact q.2.trans hq
  have hdir : Directed (· ⊆ ·) fun q : {q : ℚ // t < (q : ℝ)} =>
      {ω | ((q : ℚ) : ℝ) < ℓ (G ω)} := by
    intro q₁ q₂
    refine ⟨⟨min q₁ q₂, by rw [Rat.cast_min]; exact lt_min q₁.2 q₂.2⟩,
      fun ω hω => show (((min (q₁ : ℚ) q₂ : ℚ)) : ℝ) < ℓ (G ω) from
        lt_of_le_of_lt (Rat.cast_le.2 (min_le_left (q₁ : ℚ) q₂)) hω,
      fun ω hω => show (((min (q₁ : ℚ) q₂ : ℚ)) : ℝ) < ℓ (G ω) from
        lt_of_le_of_lt (Rat.cast_le.2 (min_le_right (q₁ : ℚ) q₂)) hω⟩
  rw [hU, hdir.measure_iUnion]
  refine iSup_le fun q => ?_
  calc μ {ω | ((q : ℚ) : ℝ) < ℓ (G ω)} = μ {ω | G ω ∉ {y | ℓ y ≤ (q : ℚ)}} := by
        congr 1; ext ω; simp [not_le]
    _ ≤ μ (E q) := hEμ q
    _ ≤ μ {ω | t < (Y ω).toReal} := measure_mono fun ω hω => by
        have h1 : ENNReal.ofReal (q : ℚ) ≤ Y ω :=
          le_iSup_of_le (q : ℚ) (by rw [Set.indicator_of_mem hω])
        have h2 : ((q : ℚ) : ℝ) ≤ (Y ω).toReal := by
          have := ENNReal.toReal_mono (hYfin ω) h1
          rwa [ENNReal.toReal_ofReal (le_trans (le_of_lt ht) q.2.le)] at this
        exact lt_of_lt_of_le q.2 h2

end Banach

end EmpiricalProcess
