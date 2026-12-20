/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaProposition62

/-!
# The Bernoulli conjecture for the countable index set `ℕ`

Theorem 1.1 (p. 1169) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

for the index set `I = ℕ`, derived from the case of the index sets `Fin n`
(`bernoulliConjecture`, with a constant independent of `n`) by a compactness argument.

## Setting in the paper (pp. 1167–1169)

For a countable index set `I` and `t ∈ ℓ²(I)` the series `X_t = ∑ᵢ tᵢ εᵢ` converges almost
surely, `b(T) = E sup_{t ∈ T} X_t := sup_F E max_{t ∈ F} X_t` over finite `F ⊆ T`, and
likewise `g(T)` with i.i.d. standard Gaussians `gᵢ` in place of the signs `εᵢ`. Theorem 1.1:
for `T ⊆ ℓ²(I)` with `b(T) < ∞` there is a decomposition `T ⊆ T₁ + T₂` with
`sup_{t ∈ T₁} ∑ᵢ |tᵢ| ≤ L b(T)` and `g(T₂) ≤ L b(T)`. A finite `I` is the case `Fin n`
(`BernoulliConjecture`); a countably infinite `I` is in bijection with `ℕ`.

## Encoding

* `T` is a set of real sequences `ℕ → ℝ`; `T₁ + T₂ = {t¹ + t² : tˡ ∈ Tₗ}` is the pointwise
  (Minkowski) sum of sets of sequences, as in the paper (p. 1169).
* `seqTrunc N t = (t₀, …, t_{N−1}) ∈ ℝᴺ`, and `T_{<N}` is the image of `T`.
* `bernoulliBSeq T = sup_N b(T_{<N})` and `gaussianGSeq T = sup_N g(T_{<N})`, with `b`, `g` on
  `ℝᴺ` as in `EmpiricalProcess.Literature.BednorzLatala` (finite-subset convention, values in
  `ℝ≥0∞`). Both are limits as `N → ∞`: `N ↦ b(T_{<N})` and `N ↦ g(T_{<N})` are nondecreasing
  (`bernoulliB_seqTrunc_mono`, `gaussianG_seqTrunc_mono`).
* `lOneSeq t = ∑ᵢ |tᵢ|` in `ℝ≥0∞` (possibly `∞`).

Why the truncated form: for `T ⊆ ℓ²(ℕ)` it agrees with the paper's `b(T)` and `g(T)`. For a
finite `F ⊆ ℓ²(ℕ)` the partial sums `∑_{i < N} tᵢ εᵢ` converge in `L²` to `X_t` for each
`t ∈ F`, so `E max_{t ∈ F} ∑_{i < N} tᵢ εᵢ → E max_{t ∈ F} X_t`. For each fixed `F` the map
`N ↦ E max_{t ∈ F} ∑_{i < N} tᵢ εᵢ` is nondecreasing (Jensen's inequality, display (4) of
[BL14], p. 1175; formally `bernoulliB_image_castLE_le`), so its supremum over `N` equals this
limit, and the two suprema over `F` and `N` commute; the same holds for the Gaussian sums
(`gaussianG_image_castLE_le`). For `b` this identification is formalized, with the infinite
product of sign laws, as `bernoulliBSeq_eq_iSup_seriesSupMean` in
`EmpiricalProcess.Literature.BednorzLatalaSeries`, and for `g` as
`gaussianGSeq_eq_iSup_gaussSeriesSupMean` in
`EmpiricalProcess.Literature.BednorzLatalaGaussianSeries`; the truncated quantities are
the definitions used. They need no convergence of the series and make sense for every set of
real sequences, so `BernoulliConjectureSeq` does not assume `T ⊆ ℓ²(ℕ)`. (A finite `b(T)`
still forces `‖s − t‖₂ ≤ 2 √3 b(T)` for `s, t ∈ T`, by the library bound
`ofReal_lTwoDist_le_bernoulliB` applied to every truncation; this remark is not
formalized.) The sequence form is equivalent to the family of
finite forms with the same constant (`bernoulliConjectureSeq_iff`).

## The limit argument

The paper's proof works directly for countable `I` and gives no reduction to finite index
sets; the reduction here is the following. Let `R = L b(T)`. For each `N`, the finite theorem
applied to `T_{<N}` (with `b(T_{<N}) ≤ b(T)`) gives, for each `t ∈ T`, a point
`aᴺ(t) ∈ ℝᴺ` with `‖aᴺ(t)‖₁ ≤ R` and a set `Aᴺ ∋ t_{<N} − aᴺ(t)` with `g(Aᴺ) ≤ R`. Extended by
zeros, the family `(aᴺ(t))_{t ∈ T}` lies in the compact set `[−R, R]^{T × ℕ}` (Tychonoff); let
`x` be a cluster point of `N ↦ aᴺ` and put `T₁ = {x(t)}`, `T₂ = {t − x(t)}`. Each partial sum
`∑_{i < M} |x(t)ᵢ|` is a limit point of `∑_{i < M} |aᴺ(t)ᵢ| ≤ R`. For `g(T₂_{<M})`, a finite
`F ⊆ T₂_{<M}` involves finitely many coordinates, so some `N ≥ M` has `aᴺ` within `δ` of `x`
on them; then `E max_F ≤ E max_{F'} + M δ` with `F'` in the restriction of `Aᴺ` to the first
`M` coordinates (`finSupMean_gauss_le_add`), and that restriction does not increase `g`
(`gaussianG_image_castLE_le`: the first `M` of `N` Gaussian coordinates are a standard
Gaussian vector, and zeroing the others decreases `E max` by Jensen's inequality, written with
the sign flip of the last `N − M` coordinates).

## Main declarations

* `measurePreserving_comp_castLE`: the first `M` coordinates of an i.i.d. vector of length
  `N ≥ M` are i.i.d.
* `gaussianG_image_castLE_le`, `bernoulliB_image_castLE_le`: restricting to the first `M`
  coordinates does not increase `g` or `b` (for `b`: display (4) of [BL14], p. 1175).
* `finSupMean_gauss_le_add`: the perturbation bound for `E max_{t ∈ F} G_t`.
* `seqTrunc`, `bernoulliBSeq`, `gaussianGSeq`, `lOneSeq`: the sequence setting.
* `bernoulliBSeq_le_lOneSeq`, `bernoulliBSeq_le_of_subset_add`: the easy bounds of [BL14],
  pp. 1168–1169, for sequences.
* `BernoulliConjectureSeq L`: Theorem 1.1 for the index set `ℕ`, as a `Prop`.
* `bernoulliConjectureSeq_of_bernoulliConjecture`: the limit argument;
  `bernoulliConjecture_of_bernoulliConjectureSeq`, `bernoulliConjectureSeq_iff`: the two forms
  are equivalent with the same constant.
* `bernoulliConjectureSeq`: **Theorem 1.1** of [BL14] for the index set `ℕ`, with the explicit
  constant of `bernoulliConjecture`.
* `bernoulliBSeq_pair_pos_lt_top`: non-vacuity (`0 < b(T) < ∞` for `T = {0, e₀}`).

## Deviations from [BL14]

* `b`, `g` are defined through truncations, as explained above, and `T` is an arbitrary set
  of real sequences (the paper: `T ⊆ ℓ²(I)`). For `T ⊆ ℓ²(ℕ)` the definitions agree with the
  paper's; that identification is formalized for `b` (`BednorzLatalaSeries`) and for `g`
  (`BednorzLatalaGaussianSeries`). For `T ⊆ ℓ²(ℕ)` the
  decomposition can be taken inside `ℓ²(ℕ)`: `T₁ ⊆ ℓ¹ ⊆ ℓ²` by the `ℓ¹` bound, and `T₂` may be
  shrunk to `{t − t¹ : t ∈ T}` for a choice of `t¹ ∈ T₁` with `t − t¹ ∈ T₂` (which keeps
  `T ⊆ T₁ + T₂` and does not increase `g`), a subset of `ℓ²(ℕ)`; so the conclusion is the
  paper's, with `T₁, T₂ ⊆ ℓ²`.
* The constant `L` is explicit (that of `bernoulliConjecture`); the paper's is unspecified.

* `BednorzLatalaSeriesNative` and `BednorzLatalaFunctionalNative` give native product-space
  series and finite-subset identities for finite or infinite countable coordinates, using one
  fixed injection into `ℕ`. `BednorzLatalaLaplaceNative` gives concentration for countable
  coefficient families with the stated square-radius and almost-sure boundedness hypotheses.
-/

namespace EmpiricalProcess.BednorzLatala

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal Pointwise

/-! ### Marginals and coordinate restriction for Gaussian vectors -/

/-- Integrating `G ∘ f` against `μ` equals integrating `G` against `ν` when `f` carries `μ`
to `ν` and `G` is measurable. -/
private theorem integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {G : β → ℝ} (hG : Measurable G) :
    ∫ x, G (f x) ∂μ = ∫ y, G y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hG.aestronglyMeasurable]

/-- The first `M` coordinates of an i.i.d. vector of length `N ≥ M` form an i.i.d. vector of
length `M`. -/
theorem measurePreserving_comp_castLE {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {M N : ℕ} (h : M ≤ N) :
    MeasurePreserving (fun (x : Fin N → α) (i : Fin M) ↦ x (Fin.castLE h i))
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  refine ⟨by fun_prop, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Fin N → α) (i : Fin M) ↦ x (Fin.castLE h i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j : Fin N ↦ if hj : (j : ℕ) < M then s ⟨j, hj⟩ else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hx j
      split_ifs with hj
      · exact hx ⟨j, hj⟩
      · trivial
    · intro hx i
      have := hx (Fin.castLE h i)
      simpa [i.isLt] using this
  rw [hpre, Measure.pi_pi]
  set f : ℕ → ℝ≥0∞ := fun j ↦ if hj : j < M then μ (s ⟨j, hj⟩) else 1 with hf
  have h1 : ∀ j : Fin N,
      μ (if hj : (j : ℕ) < M then s ⟨j, hj⟩ else Set.univ) = f j := by
    intro j
    simp only [hf]
    split_ifs <;> simp
  have h2 : ∀ i : Fin M, μ (s i) = f i := by
    intro i
    simp [hf, i.isLt]
  simp_rw [h1, h2]
  rw [Fin.prod_univ_eq_prod_range f N, Fin.prod_univ_eq_prod_range f M]
  refine (Finset.prod_subset (Finset.range_mono h) fun j _ hjM ↦ ?_).symm
  have : ¬ j < M := fun hj ↦ hjM (Finset.mem_range.2 hj)
  simp [hf, this]

variable {n : ℕ}

/-- Jensen's inequality for dropping Gaussian coordinates: zeroing the coordinates of index
`≥ M` does not increase `E max_{t ∈ F} G_t` (Gaussian analogue of display (4) of [BL14],
p. 1175). -/
theorem integral_supLin_restrict_le (F : Finset (Fin n → ℝ)) (hF : F.Nonempty) (M : ℕ) :
    ∫ g, supLin F hF (fun i ↦ if (i : ℕ) < M then g i else 0) ∂(stdGaussianPi n) ≤
      ∫ g, supLin F hF g ∂(stdGaussianPi n) := by
  set e : Fin n → Bool := fun i ↦ decide ((i : ℕ) < M) with he
  set σ : (Fin n → ℝ) → Fin n → ℝ := fun g i ↦ boolSign (e i) * g i with hσ
  have hpt : ∀ g : Fin n → ℝ, supLin F hF (fun i ↦ if (i : ℕ) < M then g i else 0) ≤
      (supLin F hF g + supLin F hF (σ g)) / 2 := by
    intro g
    refine Finset.sup'_le hF _ fun t ht ↦ ?_
    have h1 : ∑ i, t i * g i ≤ supLin F hF g := Finset.le_sup' (s := F) (b := t) (fun t ↦ ∑ i, t i * g i) ht
    have h2 : ∑ i, t i * σ g i ≤ supLin F hF (σ g) :=
      Finset.le_sup' (s := F) (b := t) (fun t ↦ ∑ i, t i * σ g i) ht
    have heq : ∑ i, t i * (if (i : ℕ) < M then g i else 0) =
        (∑ i, t i * g i + ∑ i, t i * σ g i) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hσ, he]
      by_cases hi : (i : ℕ) < M
      · simp [hi]
      · simp [hi]
    rw [heq]
    linarith
  have hint : Integrable (fun g ↦ supLin F hF g) (stdGaussianPi n) :=
    integrable_supLin (Y := fun g ↦ g) integrable_coord hF
  have hintσ : Integrable (fun g ↦ supLin F hF (σ g)) (stdGaussianPi n) := by
    refine integrable_supLin (Y := σ) (fun i ↦ ?_) hF
    have : (fun g : Fin n → ℝ ↦ σ g i) = fun g ↦ boolSign (e i) * g i := rfl
    rw [this]
    exact (integrable_coord i).const_mul _
  have hintL : Integrable (fun g ↦ supLin F hF (fun i ↦ if (i : ℕ) < M then g i else 0))
      (stdGaussianPi n) := by
    refine integrable_supLin
      (Y := fun (g : Fin n → ℝ) (i : Fin n) ↦ if (i : ℕ) < M then g i else 0) (fun i ↦ ?_) hF
    by_cases hi : (i : ℕ) < M
    · simpa [hi] using integrable_coord i
    · simp [hi]
  have hσint : ∫ g, supLin F hF (σ g) ∂(stdGaussianPi n) =
      ∫ g, supLin F hF g ∂(stdGaussianPi n) :=
    integral_comp_of_measurePreserving (measurePreserving_signMul e) (measurable_supLin hF)
  calc ∫ g, supLin F hF (fun i ↦ if (i : ℕ) < M then g i else 0) ∂(stdGaussianPi n)
      ≤ ∫ g, (supLin F hF g + supLin F hF (σ g)) / 2 ∂(stdGaussianPi n) :=
        integral_mono hintL ((hint.add hintσ).div_const 2) hpt
    _ = ∫ g, supLin F hF g ∂(stdGaussianPi n) := by
        rw [integral_div, integral_add hint hintσ, hσint]
        ring

/-- Restricting to the first `M ≤ N` coordinates does not increase `g`:
`g({(tᵢ)_{i < M} : t ∈ A}) ≤ g(A)` for `A ⊆ ℝᴺ`. -/
theorem gaussianG_image_castLE_le {M N : ℕ} (h : M ≤ N) (A : Set (Fin N → ℝ)) :
    gaussianG ((fun t (i : Fin M) ↦ t (Fin.castLE h i)) '' A) ≤ gaussianG A := by
  classical
  refine iSup₂_le fun F hF ↦ ?_
  obtain ⟨F', hF'A, rfl⟩ := Finset.subset_set_image_iff.1 hF
  by_cases hne : F'.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp [finSupMean]
  refine le_trans ?_ (le_iSup₂_of_le (f := fun (G : Finset (Fin N → ℝ))
    (_ : (G : Set (Fin N → ℝ)) ⊆ A) ↦ ENNReal.ofReal (finSupMean (stdGaussianPi N) gaussProc G))
    F' hF'A le_rfl)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold finSupMean
  rw [dite_eq_left_of_eq_true (eq_true (hne.image _)), dite_eq_left_of_eq_true (eq_true hne)]
  simp_rw [Finset.sup'_image]
  set q : (Fin N → ℝ) → Fin M → ℝ := fun x i ↦ x (Fin.castLE h i) with hq
  have hmp : MeasurePreserving q (stdGaussianPi N) (stdGaussianPi M) :=
    measurePreserving_comp_castLE (gaussianReal 0 1) h
  have hrw : ∫ g, F'.sup' hne ((fun t ↦ gaussProc t g) ∘ fun t (i : Fin M) ↦
      t (Fin.castLE h i)) ∂(stdGaussianPi M) =
      ∫ x, supLin F' hne (fun j ↦ if (j : ℕ) < M then x j else 0) ∂(stdGaussianPi N) := by
    have hmeas : Measurable fun g : Fin M → ℝ ↦ F'.sup' hne ((fun t ↦ gaussProc t g) ∘
        fun t (i : Fin M) ↦ t (Fin.castLE h i)) :=
      by
        have : (fun g : Fin M → ℝ ↦ F'.sup' hne ((fun t ↦ gaussProc t g) ∘
            fun t (i : Fin M) ↦ t (Fin.castLE h i))) =
            F'.sup' hne (fun t (g : Fin M → ℝ) ↦ ∑ i, t (Fin.castLE h i) * g i) := by
          funext g; rw [Finset.sup'_apply]; rfl
        rw [this]
        exact Finset.measurable_sup' hne fun t _ ↦ by fun_prop
    rw [← integral_comp_of_measurePreserving hmp hmeas]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [supLin, Function.comp_apply, gaussProc, hq]
    congr 1
    funext t
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Fin.sum_univ_add]
    have hc : ∀ i : Fin M, Fin.castLE h i = Fin.castAdd k i := fun i ↦ Fin.ext rfl
    simp [hc]
  rw [hrw]
  exact integral_supLin_restrict_le F' hne M

/-- A perturbation bound: if every point of `F` is within `δ` in each coordinate of some point
of `G`, then `E max_{t ∈ F} G_t ≤ E max_{t ∈ G} G_t + n δ`. -/
theorem finSupMean_gauss_le_add {F G : Finset (Fin n → ℝ)} (hF : F.Nonempty) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ f ∈ F, ∃ g ∈ G, ∀ i, |f i - g i| ≤ δ) :
    finSupMean (stdGaussianPi n) gaussProc F ≤
      finSupMean (stdGaussianPi n) gaussProc G + n * δ := by
  obtain ⟨f₀, hf₀⟩ := hF
  obtain ⟨g₀, hg₀, -⟩ := h f₀ hf₀
  have hG : G.Nonempty := ⟨g₀, hg₀⟩
  have hF : F.Nonempty := ⟨f₀, hf₀⟩
  unfold finSupMean
  rw [dite_eq_left_of_eq_true (eq_true hF), dite_eq_left_of_eq_true (eq_true hG)]
  have hpt : ∀ x : Fin n → ℝ, supLin F hF x ≤ supLin G hG x + δ * ∑ i, |x i| := by
    intro x
    refine Finset.sup'_le hF _ fun f hf ↦ ?_
    obtain ⟨g, hg, hfg⟩ := h f hf
    have h1 : ∑ i, g i * x i ≤ supLin G hG x := Finset.le_sup' (s := G) (b := g) (fun t ↦ ∑ i, t i * x i) hg
    have h2 : ∑ i, f i * x i ≤ ∑ i, g i * x i + δ * ∑ i, |x i| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have : (f i - g i) * x i ≤ δ * |x i| := by
        calc (f i - g i) * x i ≤ |(f i - g i) * x i| := le_abs_self _
          _ = |f i - g i| * |x i| := abs_mul _ _
          _ ≤ δ * |x i| := by gcongr; exact hfg i
      linarith
    linarith
  have hintF : Integrable (fun x ↦ supLin F hF x) (stdGaussianPi n) :=
    integrable_supLin (Y := fun x ↦ x) integrable_coord hF
  have hintG : Integrable (fun x ↦ supLin G hG x) (stdGaussianPi n) :=
    integrable_supLin (Y := fun x ↦ x) integrable_coord hG
  have hintA : Integrable (fun x : Fin n → ℝ ↦ ∑ i, |x i|) (stdGaussianPi n) :=
    integrable_finsetSum _ fun i _ ↦ (integrable_coord i).abs
  have hA : ∫ x, ∑ i, |x i| ∂(stdGaussianPi n) ≤ n := by
    rw [integral_finsetSum _ fun i _ ↦ (integrable_coord i).abs]
    simp_rw [integral_abs_coord]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : √(2 / π) ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc ∫ x, F.sup' hF (fun t ↦ gaussProc t x) ∂(stdGaussianPi n)
      = ∫ x, supLin F hF x ∂(stdGaussianPi n) := rfl
    _ ≤ ∫ x, supLin G hG x + δ * ∑ i, |x i| ∂(stdGaussianPi n) :=
        integral_mono hintF (hintG.add (hintA.const_mul δ)) hpt
    _ = ∫ x, supLin G hG x ∂(stdGaussianPi n) + δ * ∫ x, ∑ i, |x i| ∂(stdGaussianPi n) := by
        rw [integral_add hintG (hintA.const_mul δ), integral_const_mul]
    _ ≤ ∫ x, G.sup' hG (fun t ↦ gaussProc t x) ∂(stdGaussianPi n) + n * δ := by
        have := mul_le_mul_of_nonneg_left hA hδ
        change ∫ x, supLin G hG x ∂(stdGaussianPi n) + _ ≤
          ∫ x, supLin G hG x ∂(stdGaussianPi n) + _
        linarith


/-! ### Marginals and coordinate restriction for random signs -/

/-- Summing a function of the first `M` signs over all sign vectors of length `M + k` counts
each sign vector of length `M` exactly `2^k` times. -/
theorem sum_comp_castAdd_bool {M : ℕ} (k : ℕ) (f : (Fin M → Bool) → ℝ) :
    ∑ e : Fin (M + k) → Bool, f (fun i ↦ e (Fin.castAdd k i)) = 2 ^ k * ∑ e, f e := by
  let E : (Fin (M + k) → Bool) ≃ (Fin M → Bool) × (Fin k → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  have hE : ∀ a b, (fun i ↦ E.symm (a, b) (Fin.castAdd k i)) = a := by
    intro a b
    funext i
    simp [E]
  simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  push_cast
  rfl

/-- Restricting to the first `M ≤ N` coordinates does not increase `b`:
`b({(tᵢ)_{i < M} : t ∈ A}) ≤ b(A)` for `A ⊆ ℝᴺ` (display (4) of [BL14], p. 1175, combined
with the identification of the first `M` of `N` random signs with `M` random signs). -/
theorem bernoulliB_image_castLE_le {M N : ℕ} (h : M ≤ N) (A : Set (Fin N → ℝ)) :
    bernoulliB ((fun t (i : Fin M) ↦ t (Fin.castLE h i)) '' A) ≤ bernoulliB A := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  set J : Finset (Fin (M + k)) := univ.filter fun i ↦ (i : ℕ) < M with hJ
  refine iSup₂_le fun F hF ↦ ?_
  obtain ⟨F', hF'A, rfl⟩ := Finset.subset_set_image_iff.1 hF
  by_cases hne : F'.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp [finSupMean]
  have hsub : ((F'.image (restrictCoords J) : Finset _) : Set (Fin (M + k) → ℝ)) ⊆
      restrictCoords J '' A := by
    rw [Finset.coe_image]
    exact Set.image_mono hF'A
  refine le_trans ?_ ((le_iSup₂_of_le (f := fun (G : Finset (Fin (M + k) → ℝ))
    (_ : (G : Set (Fin (M + k) → ℝ)) ⊆ restrictCoords J '' A) ↦
      ENNReal.ofReal (finSupMean (rademacherMeasure (M + k)) bernoulliProc G))
    _ hsub le_rfl).trans (bernoulliB_restrictCoords_le J A))
  refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [finSupMean_rad_eq (hne.image _), finSupMean_rad_eq (hne.image _)]
  simp_rw [Finset.sup'_image]
  have hpt : ∀ e : Fin (M + k) → Bool,
      F'.sup' hne ((fun t ↦ bernoulliProc t e) ∘ restrictCoords J) =
        F'.sup' hne ((fun t ↦ bernoulliProc t (fun i ↦ e (Fin.castAdd k i))) ∘
          fun t (i : Fin M) ↦ t (Fin.castLE h i)) := by
    intro e
    congr 1
    funext t
    simp only [Function.comp_apply, bernoulliProc, restrictCoords, hJ, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [Fin.sum_univ_add]
    have hc : ∀ i : Fin M, Fin.castLE h i = Fin.castAdd k i := fun i ↦ Fin.ext rfl
    simp [hc]
  simp_rw [hpt]
  rw [sum_comp_castAdd_bool k (fun e ↦ F'.sup' hne
    ((fun t ↦ bernoulliProc t e) ∘ fun t (i : Fin M) ↦ t (Fin.castLE h i)))]
  rw [pow_add, mul_inv, mul_assoc, ← mul_assoc ((2 : ℝ) ^ k)⁻¹, inv_mul_cancel₀ (by positivity),
    one_mul]

/-! ### Sequences: truncation, `b`, `g` and `‖·‖₁` -/

/-- The first `N` coordinates `(t₀, …, t_{N−1})` of a real sequence `t`. -/
def seqTrunc (N : ℕ) (t : ℕ → ℝ) : Fin N → ℝ := fun i ↦ t i

/-- `b(T)` for a set `T` of real sequences:
`sup_N E sup_{t ∈ T} ∑_{i < N} tᵢ εᵢ`, the inner expectation in the finite-subset convention
of [BL14] (p. 1167). -/
noncomputable def bernoulliBSeq (T : Set (ℕ → ℝ)) : ℝ≥0∞ :=
  ⨆ N, bernoulliB (seqTrunc N '' T)

/-- `g(T)` for a set `T` of real sequences: `sup_N E sup_{t ∈ T} ∑_{i < N} tᵢ gᵢ`. -/
noncomputable def gaussianGSeq (T : Set (ℕ → ℝ)) : ℝ≥0∞ :=
  ⨆ N, gaussianG (seqTrunc N '' T)

/-- `‖t‖₁ = ∑ᵢ |tᵢ|` for a real sequence, in `ℝ≥0∞`. -/
noncomputable def lOneSeq (t : ℕ → ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal |t i|

/-- Truncation is additive. -/
theorem seqTrunc_add (N : ℕ) (s t : ℕ → ℝ) :
    seqTrunc N (s + t) = seqTrunc N s + seqTrunc N t := rfl

/-- `‖t_{<N}‖₁ ≤ ‖t‖₁`. -/
theorem ofReal_lOne_seqTrunc_le (N : ℕ) (t : ℕ → ℝ) :
    ENNReal.ofReal (lOne (seqTrunc N t)) ≤ lOneSeq t := by
  unfold lOne seqTrunc lOneSeq
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _),
    Fin.sum_univ_eq_sum_range (fun i ↦ ENNReal.ofReal |t i|) N]
  exact ENNReal.sum_le_tsum _

/-- `b(T_{<N}) ≤ b(T)`. -/
theorem bernoulliB_seqTrunc_le_bernoulliBSeq (N : ℕ) (T : Set (ℕ → ℝ)) :
    bernoulliB (seqTrunc N '' T) ≤ bernoulliBSeq T :=
  le_iSup (fun N ↦ bernoulliB (seqTrunc N '' T)) N

/-- `g(T_{<N}) ≤ g(T)`. -/
theorem gaussianG_seqTrunc_le_gaussianGSeq (N : ℕ) (T : Set (ℕ → ℝ)) :
    gaussianG (seqTrunc N '' T) ≤ gaussianGSeq T :=
  le_iSup (fun N ↦ gaussianG (seqTrunc N '' T)) N

/-- `N ↦ b(T_{<N})` is nondecreasing, so `bernoulliBSeq T` is a limit as `N → ∞`. -/
theorem bernoulliB_seqTrunc_mono {M N : ℕ} (h : M ≤ N) (T : Set (ℕ → ℝ)) :
    bernoulliB (seqTrunc M '' T) ≤ bernoulliB (seqTrunc N '' T) := by
  have : seqTrunc M '' T =
      (fun t (i : Fin M) ↦ t (Fin.castLE h i)) '' (seqTrunc N '' T) := by
    rw [Set.image_image]; rfl
  rw [this]
  exact bernoulliB_image_castLE_le h _

/-- `N ↦ g(T_{<N})` is nondecreasing, so `gaussianGSeq T` is a limit as `N → ∞`. -/
theorem gaussianG_seqTrunc_mono {M N : ℕ} (h : M ≤ N) (T : Set (ℕ → ℝ)) :
    gaussianG (seqTrunc M '' T) ≤ gaussianG (seqTrunc N '' T) := by
  have : seqTrunc M '' T =
      (fun t (i : Fin M) ↦ t (Fin.castLE h i)) '' (seqTrunc N '' T) := by
    rw [Set.image_image]; rfl
  rw [this]
  exact gaussianG_image_castLE_le h _

/-- `b(T) ≤ sup_{t ∈ T} ‖t‖₁` for sets of sequences ([BL14], p. 1168). -/
theorem bernoulliBSeq_le_lOneSeq (T : Set (ℕ → ℝ)) :
    bernoulliBSeq T ≤ ⨆ t ∈ T, lOneSeq t := by
  refine iSup_le fun N ↦ (bernoulliB_le_lOneSup _).trans (iSup₂_le fun x hx ↦ ?_)
  obtain ⟨t, ht, rfl⟩ := hx
  exact (ofReal_lOne_seqTrunc_le N t).trans (le_iSup₂_of_le t ht le_rfl)

/-- The easy direction of Theorem 1.1 of [BL14] (p. 1169) for sets of sequences: if
`T ⊆ T₁ + T₂` then `b(T) ≤ sup_{t ∈ T₁} ‖t‖₁ + √(π/2) g(T₂)`. -/
theorem bernoulliBSeq_le_of_subset_add {T T₁ T₂ : Set (ℕ → ℝ)} (h : T ⊆ T₁ + T₂) :
    bernoulliBSeq T ≤ (⨆ t ∈ T₁, lOneSeq t) + ENNReal.ofReal √(π / 2) * gaussianGSeq T₂ := by
  refine iSup_le fun N ↦ ?_
  have hN : seqTrunc N '' T ⊆ seqTrunc N '' T₁ + seqTrunc N '' T₂ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := h ht
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine (bernoulliB_le_of_subset_add hN).trans (add_le_add ?_ ?_)
  · refine iSup₂_le fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hx
    exact (ofReal_lOne_seqTrunc_le N t).trans (le_iSup₂_of_le t ht le_rfl)
  · gcongr
    exact gaussianG_seqTrunc_le_gaussianGSeq N T₂

/-! ### Theorem 1.1 for sequences -/

/-- **Theorem 1.1** of [BL14] (p. 1169) for the countable index set `I = ℕ`, with constant
`L`: every set `T` of real sequences with `b(T) < ∞` has a decomposition `T ⊆ T₁ + T₂` with
`‖t‖₁ ≤ L b(T)` on `T₁` and `g(T₂) ≤ L b(T)`; here `b`, `g` and `‖·‖₁` are `bernoulliBSeq`,
`gaussianGSeq` and `lOneSeq`. -/
def BernoulliConjectureSeq (L : ℝ) : Prop :=
  ∀ T : Set (ℕ → ℝ), bernoulliBSeq T < ∞ →
    ∃ T₁ T₂ : Set (ℕ → ℝ), T ⊆ T₁ + T₂ ∧
      (∀ t ∈ T₁, lOneSeq t ≤ ENNReal.ofReal L * bernoulliBSeq T) ∧
      gaussianGSeq T₂ ≤ ENNReal.ofReal L * bernoulliBSeq T

/-- The limit argument: Theorem 1.1 for all index sets `Fin n` with a constant `L` independent
of `n` gives Theorem 1.1 for the index set `ℕ` with the same `L`. -/
theorem bernoulliConjectureSeq_of_bernoulliConjecture {L : ℝ} (hBC : BernoulliConjecture L) :
    BernoulliConjectureSeq L := by
  classical
  intro T hT
  set R := ENNReal.ofReal L * bernoulliBSeq T with hR
  have hRtop : R ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.ne
  set r := R.toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  -- the finite-dimensional decompositions
  have hpt : ∀ N : ℕ, ∃ A : Set (Fin N → ℝ), gaussianG A ≤ R ∧
      ∀ t : T, ∃ a : Fin N → ℝ, lOne a ≤ r ∧ seqTrunc N t - a ∈ A := by
    intro N
    have hbN := bernoulliB_seqTrunc_le_bernoulliBSeq N T
    obtain ⟨A₁, A₂, hcov, h₁, h₂⟩ := hBC N _ (hbN.trans_lt hT)
    have hRN : ENNReal.ofReal L * bernoulliB (seqTrunc N '' T) ≤ R := by
      rw [hR]; gcongr
    refine ⟨A₂, h₂.trans hRN, fun t ↦ ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hcov ⟨t, t.2, rfl⟩
    refine ⟨a, (ENNReal.ofReal_le_iff_le_toReal hRtop).1 ((h₁ a ha).trans hRN), ?_⟩
    rw [← hab]
    simpa using hb
  choose A hA a ha using hpt
  -- the `T₁`-parts, extended by zero to sequences
  set ext : ℕ → T → ℕ → ℝ := fun N t i ↦ if h : i < N then a N t ⟨i, h⟩ else 0 with hext
  have hext_abs : ∀ N t i, |ext N t i| ≤ r := by
    intro N t i
    simp only [hext]
    split_ifs with h
    · refine le_trans ?_ (ha N t).1
      exact Finset.single_le_sum (f := fun j ↦ |a N t j|) (fun j _ ↦ abs_nonneg _)
        (Finset.mem_univ _)
    · simpa using hr0
  have hext_sum : ∀ N t, ∀ M ≤ N, ∑ i ∈ range M, |ext N t i| ≤ r := by
    intro N t M hMN
    calc ∑ i ∈ range M, |ext N t i| ≤ ∑ i ∈ range N, |ext N t i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
            fun _ _ _ ↦ abs_nonneg _
      _ = ∑ i : Fin N, |a N t i| := by
          rw [← Fin.sum_univ_eq_sum_range (fun i ↦ |ext N t i|) N]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [hext, i.isLt]
      _ ≤ r := (ha N t).1
  -- a cluster point of the `T₁`-parts in the product topology (Tychonoff)
  set K : Set (T → ℕ → ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-r) r with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨x, -, hx⟩ := hKc.exists_mapClusterPt (f := atTop) (u := ext)
    (tendsto_principal.2 (Eventually.of_forall fun N ↦
      Set.mem_univ_pi.2 fun t ↦ Set.mem_univ_pi.2 fun i ↦ abs_le.1 (hext_abs N t i)))
  have hclust : ∀ (S : Finset (T × ℕ)) (δ : ℝ), 0 < δ → ∀ M : ℕ,
      ∃ N, M ≤ N ∧ ∀ p ∈ S, |ext N p.1 p.2 - x p.1 p.2| < δ := by
    intro S δ hδ M
    have hnhds : ∀ᶠ y in 𝓝 x, ∀ p ∈ S, |y p.1 p.2 - x p.1 p.2| < δ := by
      rw [eventually_all_finset]
      intro p _
      have hc : Continuous fun y : T → ℕ → ℝ ↦ y p.1 p.2 := by fun_prop
      have := (hc.tendsto x).eventually (Metric.ball_mem_nhds (x p.1 p.2) hδ)
      simpa [Real.dist_eq] using this
    have hfreq := mapClusterPt_iff_frequently.1 hx _ hnhds
    obtain ⟨N, hN, hMN⟩ := (hfreq.and_eventually (eventually_ge_atTop M)).exists
    exact ⟨N, hMN, hN⟩
  refine ⟨Set.range x, Set.range fun t : T ↦ (t : ℕ → ℝ) - x t, ?_, ?_, ?_⟩
  · -- the cover
    intro t ht
    exact ⟨x ⟨t, ht⟩, ⟨_, rfl⟩, (t : ℕ → ℝ) - x ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, add_sub_cancel _ _⟩
  · -- the `ℓ¹` bound on `T₁`
    rintro _ ⟨t, rfl⟩
    refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _),
      ENNReal.ofReal_le_iff_le_toReal hRtop]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / (M + 1) := by positivity
    obtain ⟨N, hMN, hN⟩ := hclust ((range M).image fun i ↦ (t, i)) _ hδ M
    have hi : ∀ i ∈ range M, |x t i| ≤ |ext N t i| + ε / (M + 1) := by
      intro i hi
      have := hN (t, i) (Finset.mem_image_of_mem _ hi)
      have h3 := abs_sub_abs_le_abs_sub (x t i) (ext N t i)
      rw [abs_sub_comm] at this
      linarith
    calc ∑ i ∈ range M, |x t i| ≤ ∑ i ∈ range M, (|ext N t i| + ε / (M + 1)) :=
          Finset.sum_le_sum hi
      _ = ∑ i ∈ range M, |ext N t i| + M * (ε / (M + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ r + ε := by
          have h1 := hext_sum N t M hMN
          have h2 : (M : ℝ) * (ε / (M + 1)) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          linarith
  · -- the Gaussian bound on `T₂`
    refine iSup_le fun M ↦ iSup₂_le fun F hF ↦ ?_
    by_cases hne : F.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp [finSupMean]
    rw [ENNReal.ofReal_le_iff_le_toReal hRtop]
    have hpre : ∀ f ∈ F, ∃ t : T, seqTrunc M ((t : ℕ → ℝ) - x t) = f := by
      intro f hf
      obtain ⟨_, ⟨t, rfl⟩, hft⟩ := hF hf
      exact ⟨t, hft⟩
    choose φ hφ using hpre
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / (M + 1) := by positivity
    set S : Finset (T × ℕ) := (F.attach ×ˢ range M).image
      fun p : {f // f ∈ F} × ℕ ↦ (φ p.1.1 p.1.2, p.2) with hS
    obtain ⟨N, hMN, hN⟩ := hclust S _ hδ M
    set G : Finset (Fin M → ℝ) := F.attach.image fun f ↦ fun i : Fin M ↦
      (φ f.1 f.2 : ℕ → ℝ) i - a N (φ f.1 f.2) (Fin.castLE hMN i) with hG
    have hGsub : (G : Set (Fin M → ℝ)) ⊆
        (fun t (i : Fin M) ↦ t (Fin.castLE hMN i)) '' A N := by
      intro g hg
      rw [hG, Finset.coe_image] at hg
      obtain ⟨f, -, rfl⟩ := hg
      exact ⟨_, (ha N (φ f.1 f.2)).2, rfl⟩
    have hGr : finSupMean (stdGaussianPi M) gaussProc G ≤ r := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hRtop]
      calc ENNReal.ofReal (finSupMean (stdGaussianPi M) gaussProc G)
          ≤ gaussianG ((fun t (i : Fin M) ↦ t (Fin.castLE hMN i)) '' A N) :=
            le_iSup₂_of_le (f := fun (G' : Finset (Fin M → ℝ))
              (_ : (G' : Set (Fin M → ℝ)) ⊆ _) ↦
                ENNReal.ofReal (finSupMean (stdGaussianPi M) gaussProc G')) G hGsub le_rfl
        _ ≤ gaussianG (A N) := gaussianG_image_castLE_le hMN _
        _ ≤ R := hA N
    have hclose : ∀ f ∈ F, ∃ g ∈ G, ∀ i, |f i - g i| ≤ ε / (M + 1) := by
      intro f hf
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach F ⟨f, hf⟩), fun i ↦ ?_⟩
      have hfi : f i = (φ f hf : ℕ → ℝ) i - x (φ f hf) i := by
        exact (congrFun (hφ f hf) i).symm
      have hmem : (φ f hf, (i : ℕ)) ∈ S :=
        Finset.mem_image.2 ⟨(⟨f, hf⟩, i), Finset.mem_product.2
          ⟨Finset.mem_attach _ _, Finset.mem_range.2 i.isLt⟩, rfl⟩
      have hext_i : ext N (φ f hf) i = a N (φ f hf) (Fin.castLE hMN i) := by
        have hiN : (i : ℕ) < N := lt_of_lt_of_le i.isLt hMN
        simp only [hext, hiN, ↓reduceDIte]
        rfl
      have := hN _ hmem
      simp only at this
      rw [hext_i] at this
      rw [hfi]
      calc |(φ f hf : ℕ → ℝ) i - x (φ f hf) i -
            ((φ f hf : ℕ → ℝ) i - a N (φ f hf) (Fin.castLE hMN i))|
          = |a N (φ f hf) (Fin.castLE hMN i) - x (φ f hf) i| := by ring_nf
        _ ≤ ε / (M + 1) := this.le
    have hmain := finSupMean_gauss_le_add hne hδ.le hclose
    have h2 : (M : ℝ) * (ε / (M + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-! ### The finite index sets as a special case -/

/-- The sequence `(t₀, …, t_{n−1}, 0, 0, …)` extending `t ∈ ℝⁿ` by zeros. -/
def seqPad {n : ℕ} (t : Fin n → ℝ) : ℕ → ℝ := fun i ↦ if h : i < n then t ⟨i, h⟩ else 0

/-- Truncating the zero padding of `t ∈ ℝⁿ` at `n` gives back `t`. -/
theorem seqTrunc_seqPad {n : ℕ} (t : Fin n → ℝ) : seqTrunc n (seqPad t) = t := by
  funext i
  simp [seqTrunc, seqPad, i.isLt]

/-- Padding by zeros does not change `b`: every truncation of `{t, 0, 0, …}` has `b` at most
`b(T)`, so `bernoulliBSeq (seqPad '' T) ≤ bernoulliB T`. -/
theorem bernoulliB_seqTrunc_image_seqPad_le {n : ℕ} (N : ℕ) (T : Set (Fin n → ℝ)) :
    bernoulliB (seqTrunc N '' (seqPad '' T)) ≤ bernoulliB T := by
  classical
  rw [Set.image_image]
  rcases le_total N n with h | h
  · have : (fun t ↦ seqTrunc N (seqPad t)) = fun t (i : Fin N) ↦ t (Fin.castLE h i) := by
      funext t i
      have hi : (i : ℕ) < n := lt_of_lt_of_le i.isLt h
      simp [seqTrunc, seqPad, hi]
      rfl
    rw [this]
    exact bernoulliB_image_castLE_le h T
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine iSup₂_le fun F hF ↦ ?_
  obtain ⟨F', hF'T, rfl⟩ := Finset.subset_set_image_iff.1 hF
  by_cases hne : F'.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp [finSupMean]
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (f := fun (G : Finset (Fin n → ℝ))
    (_ : (G : Set (Fin n → ℝ)) ⊆ T) ↦
      ENNReal.ofReal (finSupMean (rademacherMeasure n) bernoulliProc G)) F' hF'T le_rfl)
  congr 1
  rw [finSupMean_rad_eq (hne.image _), finSupMean_rad_eq hne]
  simp_rw [Finset.sup'_image]
  have hpt : ∀ e : Fin (n + k) → Bool,
      F'.sup' hne ((fun t ↦ bernoulliProc t e) ∘ fun t ↦ seqTrunc (n + k) (seqPad t)) =
        F'.sup' hne (fun t ↦ bernoulliProc t (fun i ↦ e (Fin.castAdd k i))) := by
    intro e
    congr 1
    funext t
    simp only [Function.comp_apply, bernoulliProc, seqTrunc, seqPad]
    rw [Fin.sum_univ_add]
    simp
  simp_rw [hpt]
  rw [sum_comp_castAdd_bool k (fun e ↦ F'.sup' hne (fun t ↦ bernoulliProc t e))]
  rw [pow_add, mul_inv, mul_assoc, ← mul_assoc ((2 : ℝ) ^ k)⁻¹, inv_mul_cancel₀ (by positivity),
    one_mul]

/-- `b` of the zero-padded copy of `T ⊆ ℝⁿ` is at most `b(T)`. -/
theorem bernoulliBSeq_image_seqPad_le {n : ℕ} (T : Set (Fin n → ℝ)) :
    bernoulliBSeq (seqPad '' T) ≤ bernoulliB T :=
  iSup_le fun N ↦ bernoulliB_seqTrunc_image_seqPad_le N T

/-- Theorem 1.1 for the index set `ℕ` contains Theorem 1.1 for every index set `Fin n` with
the same constant (embed `ℝⁿ` into the sequences by padding with zeros). -/
theorem bernoulliConjecture_of_bernoulliConjectureSeq {L : ℝ}
    (hBC : BernoulliConjectureSeq L) : BernoulliConjecture L := by
  intro n T hT
  have hb := bernoulliBSeq_image_seqPad_le T
  obtain ⟨T₁, T₂, hcov, h₁, h₂⟩ := hBC (seqPad '' T) (hb.trans_lt hT)
  refine ⟨seqTrunc n '' T₁, seqTrunc n '' T₂, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, b, hb', hab⟩ := hcov ⟨t, ht, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb', rfl⟩, ?_⟩
    show seqTrunc n a + seqTrunc n b = t
    rw [← seqTrunc_add, show a + b = seqPad t from hab, seqTrunc_seqPad]
  · rintro _ ⟨a, ha, rfl⟩
    exact (ofReal_lOne_seqTrunc_le n a).trans ((h₁ a ha).trans (by gcongr))
  · exact (gaussianG_seqTrunc_le_gaussianGSeq n T₂).trans (h₂.trans (by gcongr))

/-- Theorem 1.1 for the index set `ℕ` and Theorem 1.1 for all index sets `Fin n` (with a
constant independent of `n`) are equivalent, with the same constant. -/
theorem bernoulliConjectureSeq_iff {L : ℝ} :
    BernoulliConjectureSeq L ↔ BernoulliConjecture L :=
  ⟨bernoulliConjecture_of_bernoulliConjectureSeq, bernoulliConjectureSeq_of_bernoulliConjecture⟩

/-- **Theorem 1.1** of [BL14] (p. 1169; the Bernoulli conjecture) for the countable index set
`I = ℕ`: every set `T` of real sequences with `b(T) < ∞` has a decomposition `T ⊆ T₁ + T₂`
with `sup_{t ∈ T₁} ‖t‖₁ ≤ L b(T)` and `g(T₂) ≤ L b(T)`, with the explicit constant `L` of
`bernoulliConjecture`. -/
theorem bernoulliConjectureSeq :
    BernoulliConjectureSeq (4 * (37 * ((2 ^ 92 : ℕ) : ℝ) ^ 4 + 8640 * ((2 ^ 92 : ℕ) : ℝ) ^ 2) *
      (5 / 4 * partitionConst)) :=
  bernoulliConjectureSeq_of_bernoulliConjecture bernoulliConjecture

/-! ### Non-vacuity -/

/-- The two-point set `{0, e₀}` (`e₀` the first unit sequence) has `0 < b(T) < ∞`, so the
hypothesis of `bernoulliConjectureSeq` holds with a nondegenerate bound. -/
theorem bernoulliBSeq_pair_pos_lt_top :
    0 < bernoulliBSeq ({0, Pi.single 0 1} : Set (ℕ → ℝ)) ∧
      bernoulliBSeq ({0, Pi.single 0 1} : Set (ℕ → ℝ)) < ∞ := by
  constructor
  · refine lt_of_lt_of_le ?_ (bernoulliB_seqTrunc_le_bernoulliBSeq 1 _)
    have hs : seqTrunc 1 0 ∈ seqTrunc 1 '' ({0, Pi.single 0 1} : Set (ℕ → ℝ)) :=
      ⟨0, by simp, rfl⟩
    have ht : seqTrunc 1 (Pi.single 0 1) ∈
        seqTrunc 1 '' ({0, Pi.single 0 1} : Set (ℕ → ℝ)) := ⟨_, by simp, rfl⟩
    have h := ofReal_lTwoDist_le_bernoulliB hs ht
    have hd : lTwoDist (seqTrunc 1 0) (seqTrunc 1 (Pi.single 0 1)) = 1 := by
      simp [lTwoDist, seqTrunc]
    rw [hd, ENNReal.ofReal_one] at h
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, mul_zero] at h
    exact absurd h (by simp)
  · refine lt_of_le_of_lt (bernoulliBSeq_le_lOneSeq _) ?_
    refine lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) ENNReal.one_lt_top
    rcases ht with rfl | rfl
    · simp [lOneSeq]
    · rw [lOneSeq, tsum_eq_single 0 fun i hi ↦ by simp [hi]]
      simp

end EmpiricalProcess.BednorzLatala
