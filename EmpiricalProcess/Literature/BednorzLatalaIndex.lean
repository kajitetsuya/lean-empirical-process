/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaCountable

/-!
# The Bernoulli conjecture for an arbitrary index set

Theorem 1.1 (p. 1169) of

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203,

for an arbitrary index set `I` (countable, as in the paper, or not), derived from the case of
the index sets `Fin n` (`bernoulliConjecture`, with a constant independent of `n`) by a
compactness argument along the directed set of finite subsets of `I`.

## Setting in the paper (pp. 1167–1169)

For a countable index set `I`, i.i.d. symmetric signs `(εᵢ)_{i ∈ I}` and `t ∈ ℓ²(I)`, the
series `X_t = ∑ᵢ tᵢ εᵢ` converges almost surely; for `T ⊆ ℓ²(I)`,
`b(T) = E sup_{t ∈ T} X_t := sup_F E max_{t ∈ F} X_t` over finite `F ⊆ T` (p. 1167), and
`g(T)` is defined in the same way with i.i.d. standard Gaussians `gᵢ`. Theorem 1.1: for
`T ⊆ ℓ²(I)` with `b(T) < ∞` there is a decomposition `T ⊆ T₁ + T₂` with
`sup_{t ∈ T₁} ∑ᵢ |tᵢ| ≤ L b(T)` and `g(T₂) ≤ L b(T)`.

## Encoding

* `I` is an arbitrary type and `T` is a set of real functions `I → ℝ`; `T₁ + T₂` is the
  pointwise (Minkowski) sum of sets of functions.
* For an injection `ι : Fin n ↪ I`, `restrictAlong ι t = (t_{ι 0}, …, t_{ι (n−1)}) ∈ ℝⁿ`.
* `bernoulliBIndex T = sup_{n, ι} b({restrictAlong ι t : t ∈ T})` and likewise
  `gaussianGIndex T`, with `b`, `g` on `ℝⁿ` as in `EmpiricalProcess.Literature.BednorzLatala`
  (finite-subset convention, values in `ℝ≥0∞`). In words: `b(T)` is the supremum over finite
  sets `J ⊆ I` of coordinates and finite sets `F ⊆ T` of `E max_{t ∈ F} ∑_{i ∈ J} tᵢ εᵢ`. Since
  restricting along an injection does not increase `b` or `g`
  (`bernoulliB_image_comp_le_of_injective`, `gaussianG_image_comp_le_of_injective`), only
  the set `J = ι(Fin n)` matters, not its order, and `b`, `g` are nondecreasing in `J`.
* `lOneIndex t = ∑_{i ∈ I} |tᵢ|` in `ℝ≥0∞` (the supremum of the finite partial sums).

These agree with the earlier encodings: for `I = Fin n` they are `bernoulliB`, `gaussianG`
and `‖·‖₁` (`bernoulliBIndex_eq_bernoulliB`, `gaussianGIndex_eq_gaussianG`,
`lOneIndex_eq_ofReal_lOne`), and for `I = ℕ` they are the truncation forms `bernoulliBSeq`,
`gaussianGSeq` and `lOneSeq` (`bernoulliBIndex_eq_bernoulliBSeq`,
`gaussianGIndex_eq_gaussianGSeq`; `lOneIndex = lOneSeq` by definition).

Why the finite-coordinate form: for countable `I` and `T ⊆ ℓ²(I)` it agrees with the
paper's `b(T)` and `g(T)`. For a finite `F ⊆ ℓ²(I)` and finite sets `J` increasing to `I`,
`∑_{i ∈ J} tᵢ εᵢ → X_t` in `L²` for each `t ∈ F`, so
`E max_{t ∈ F} ∑_{i ∈ J} tᵢ εᵢ → E max_{t ∈ F} X_t`; the left side is nondecreasing in `J`
(display (4) of [BL14], p. 1175), so the limit is the supremum over `J`, and the suprema over
`F` and `J` commute; the same holds for the Gaussian sums. For `I = ℕ` this identification is
formalized in `EmpiricalProcess.Literature.BednorzLatalaSeries`
(`bernoulliBIndex_eq_iSup_seriesSupMean`) and
`EmpiricalProcess.Literature.BednorzLatalaGaussianSeries`
(`gaussianGIndex_eq_iSup_gaussSeriesSupMean`), and for a countably infinite `I`, with the
series summed along any enumeration, in
`EmpiricalProcess.Literature.BednorzLatalaSeriesCountable`. For an uncountable `I` the paper
does not define `b(T)`; the finite-coordinate form is the natural extension (each
`t ∈ ℓ²(I)` has countable support, and a finite `F` involves countably many coordinates).
The definitions need no convergence of series and make sense for every set of real functions,
so the theorem does not assume `T ⊆ ℓ²(I)`.

## The limit argument

Let `R = L b(T)`. For each finite `J ⊆ I`, listed as `ι_J : Fin |J| ↪ I`, the finite theorem
applied to `T_J = {restrictAlong ι_J t : t ∈ T}` (with `b(T_J) ≤ b(T)`) gives, for each
`t ∈ T`, a point `a_J(t) ∈ ℝ^J` with `‖a_J(t)‖₁ ≤ R` and a set `A_J ∋ t_J − a_J(t)` with
`g(A_J) ≤ R`. Extended by zeros, the family `(a_J(t))_{t ∈ T}` lies in the compact set
`[−R, R]^{T × I}` (Tychonoff); let `x` be a cluster point of `J ↦ a_J` along the finite
subsets of `I` ordered by inclusion, and put `T₁ = {x(t)}`, `T₂ = {t − x(t)}`. Each finite
partial sum `∑_{i ∈ K} |x(t)ᵢ|` is a limit point of `∑_{i ∈ K} |a_J(t)ᵢ| ≤ R` (`J ⊇ K`). For
`g` of a coordinate restriction of `T₂` along `ι : Fin M ↪ I`, a finite `F` involves finitely
many points and coordinates, so some `J ⊇ ι(Fin M)` has `a_J` within `δ` of `x` on them; then
`E max_F ≤ E max_{F'} + M δ` (`finSupMean_gauss_le_add`) with `F'` in the restriction of
`A_J` to the coordinates `ι(Fin M)`, which does not increase `g`
(`gaussianG_image_comp_le_of_injective`).

## Main declarations

* `gaussianG_image_comp_perm_le`, `bernoulliB_image_comp_perm_le`: permuting coordinates does
  not change `g`, `b`; `gaussianG_image_comp_le_of_injective`,
  `bernoulliB_image_comp_le_of_injective`: restricting along an injection does not increase
  `g`, `b`.
* `restrictAlong`, `bernoulliBIndex`, `gaussianGIndex`, `lOneIndex`: the setting.
* `bernoulliBIndex_le_lOneIndex`, `bernoulliBIndex_le_of_subset_add`: the easy bounds of
  [BL14], pp. 1168–1169.
* `exists_subset_add_of_bernoulliConjecture`: the limit argument.
* `bernoulliConjecture_index`: **Theorem 1.1** of [BL14] for an arbitrary index set, with the
  explicit constant of `bernoulliConjecture`.
* `BernoulliConjectureIndex L` (index sets in `Type`), `bernoulliConjectureIndex_iff`: the
  arbitrary-index form and the `Fin n` form are equivalent with the same constant;
  `bernoulliConjectureSeq_of_bernoulliConjectureIndex`: it contains the sequence form.
* `bernoulliBIndex_range_single_pos_lt_top`: non-vacuity for an uncountable index set and an
  uncountable `T` (`I = ℝ`, `T = {𝟙_{i} : i ∈ ℝ}`, `0 < b(T) < ∞`).

## Deviations from [BL14]

* `b`, `g` are defined through finite coordinate restrictions, as explained above, and `T` is
  an arbitrary set of real functions on an arbitrary index set (the paper: `I` countable,
  `T ⊆ ℓ²(I)`). For countable `I` and `T ⊆ ℓ²(I)` the definitions agree with the paper's;
  that identification is formalized for countably infinite `I` (`BednorzLatalaSeries`,
  `BednorzLatalaGaussianSeries`, `BednorzLatalaSeriesCountable`), and for finite `I` the
  definitions are the finite-dimensional ones. For `T ⊆ ℓ²(I)` the decomposition
  can be taken inside `ℓ²(I)`: `T₁ ⊆ ℓ¹(I) ⊆ ℓ²(I)` by the `ℓ¹` bound, and `T₂` may be shrunk
  to `{t − t¹ : t ∈ T}` for a choice of `t¹ ∈ T₁` with `t − t¹ ∈ T₂`.
* The paper proves Theorem 1.1 directly for countable `I`; the reduction to finite index sets
  is not in the paper.
* The constant `L` is explicit (that of `bernoulliConjecture`); the paper's is unspecified.
-/

namespace EmpiricalProcess.BednorzLatala

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal Pointwise

/-! ### Reindexing the coordinates -/

/-- Integrating `G ∘ f` against `μ` equals integrating `G` against `ν` when `f` carries `μ`
to `ν` and `G` is measurable. -/
private theorem integral_comp_measurePreserving' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {G : β → ℝ} (hG : Measurable G) :
    ∫ x, G (f x) ∂μ = ∫ y, G y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hG.aestronglyMeasurable]

/-- Permuting the coordinates does not change `g`: `g({t ∘ ρ : t ∈ A}) ≤ g(A)` (the standard
Gaussian vector is exchangeable). -/
theorem gaussianG_image_comp_perm_le {N : ℕ} (ρ : Equiv.Perm (Fin N)) (A : Set (Fin N → ℝ)) :
    gaussianG ((fun t ↦ t ∘ ρ) '' A) ≤ gaussianG A := by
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
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold finSupMean
  rw [dite_eq_left_of_eq_true (eq_true (hne.image _)), dite_eq_left_of_eq_true (eq_true hne)]
  simp_rw [Finset.sup'_image]
  have hmp : MeasurePreserving (fun (g : Fin N → ℝ) (j : Fin N) ↦ g (ρ.symm j))
      (stdGaussianPi N) (stdGaussianPi N) :=
    measurePreserving_arrowCongr' (fun _ : Fin N ↦ gaussianReal 0 1)
      (fun _ ↦ gaussianReal 0 1) ρ (MeasurableEquiv.refl ℝ) fun _ ↦ MeasurePreserving.id _
  calc ∫ g, F'.sup' hne ((fun t ↦ gaussProc t g) ∘ fun t ↦ t ∘ ρ) ∂(stdGaussianPi N)
      = ∫ g, supLin F' hne (fun j ↦ g (ρ.symm j)) ∂(stdGaussianPi N) := by
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        simp only [supLin, Function.comp_apply, gaussProc]
        congr 1
        funext t
        rw [← Equiv.sum_comp ρ (fun j ↦ t j * g (ρ.symm j))]
        simp
    _ = ∫ g, supLin F' hne g ∂(stdGaussianPi N) :=
        integral_comp_measurePreserving' hmp (measurable_supLin hne)
    _ = _ := rfl

/-- Permuting the coordinates does not change `b`: `b({t ∘ ρ : t ∈ A}) ≤ b(A)`. -/
theorem bernoulliB_image_comp_perm_le {N : ℕ} (ρ : Equiv.Perm (Fin N)) (A : Set (Fin N → ℝ)) :
    bernoulliB ((fun t ↦ t ∘ ρ) '' A) ≤ bernoulliB A := by
  classical
  refine iSup₂_le fun F hF ↦ ?_
  obtain ⟨F', hF'A, rfl⟩ := Finset.subset_set_image_iff.1 hF
  by_cases hne : F'.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp [finSupMean]
  refine le_trans ?_ (le_iSup₂_of_le (f := fun (G : Finset (Fin N → ℝ))
    (_ : (G : Set (Fin N → ℝ)) ⊆ A) ↦
      ENNReal.ofReal (finSupMean (rademacherMeasure N) bernoulliProc G)) F' hF'A le_rfl)
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [finSupMean_rad_eq (hne.image _), finSupMean_rad_eq hne]
  simp_rw [Finset.sup'_image]
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr ρ (Equiv.refl Bool)) _ _ fun e ↦ ?_
  congr 1
  funext t
  simp only [Function.comp_apply, bernoulliProc, Equiv.arrowCongr_apply, Equiv.coe_refl, id]
  rw [← Equiv.sum_comp ρ (fun j ↦ t j * boolSign (e (ρ.symm j)))]
  simp

/-- An injection `σ : Fin M → Fin N` is the restriction of a permutation of `Fin N` to the
first `M` coordinates. -/
private theorem exists_perm_castLE_eq {M N : ℕ} {σ : Fin M → Fin N} (hσ : Function.Injective σ) :
    ∃ h : M ≤ N, ∃ ρ : Equiv.Perm (Fin N), ∀ i, ρ (Fin.castLE h i) = σ i := by
  classical
  have h : M ≤ N := by simpa using Fintype.card_le_of_injective σ hσ
  let e₁ : {x : Fin N // (x : ℕ) < M} ≃ Fin M :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun i ↦ ⟨Fin.castLE h i, i.2⟩
      left_inv := fun x ↦ rfl
      right_inv := fun i ↦ rfl }
  let e : {x : Fin N // (x : ℕ) < M} ≃ {x // x ∈ Set.range σ} :=
    e₁.trans (Equiv.ofInjective σ hσ)
  refine ⟨h, e.extendSubtype, fun i ↦ ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ (show ((Fin.castLE h i : Fin N) : ℕ) < M from i.2)]
  rfl

/-- Restricting along an injection does not increase `g`: for injective `σ : Fin M → Fin N`,
`g({t ∘ σ : t ∈ A}) ≤ g(A)`. -/
theorem gaussianG_image_comp_le_of_injective {M N : ℕ} {σ : Fin M → Fin N}
    (hσ : Function.Injective σ) (A : Set (Fin N → ℝ)) :
    gaussianG ((fun t ↦ t ∘ σ) '' A) ≤ gaussianG A := by
  obtain ⟨h, ρ, hρ⟩ := exists_perm_castLE_eq hσ
  have : (fun t ↦ t ∘ σ) '' A =
      (fun t (i : Fin M) ↦ t (Fin.castLE h i)) '' ((fun t ↦ t ∘ ρ) '' A) := by
    rw [Set.image_image]
    congr 1
    funext t i
    simp [hρ]
  rw [this]
  exact (gaussianG_image_castLE_le h _).trans (gaussianG_image_comp_perm_le ρ A)

/-- Restricting along an injection does not increase `b`: for injective `σ : Fin M → Fin N`,
`b({t ∘ σ : t ∈ A}) ≤ b(A)` (display (4) of [BL14], p. 1175, up to a relabelling of the
coordinates). -/
theorem bernoulliB_image_comp_le_of_injective {M N : ℕ} {σ : Fin M → Fin N}
    (hσ : Function.Injective σ) (A : Set (Fin N → ℝ)) :
    bernoulliB ((fun t ↦ t ∘ σ) '' A) ≤ bernoulliB A := by
  obtain ⟨h, ρ, hρ⟩ := exists_perm_castLE_eq hσ
  have : (fun t ↦ t ∘ σ) '' A =
      (fun t (i : Fin M) ↦ t (Fin.castLE h i)) '' ((fun t ↦ t ∘ ρ) '' A) := by
    rw [Set.image_image]
    congr 1
    funext t i
    simp [hρ]
  rw [this]
  exact (bernoulliB_image_castLE_le h _).trans (bernoulliB_image_comp_perm_le ρ A)

/-! ### An arbitrary index set -/

section Index

variable {I : Type*}

/-- The coordinates `(t_{ι 0}, …, t_{ι (n−1)}) ∈ ℝⁿ` of `t : I → ℝ` along an injection
`ι : Fin n ↪ I`. -/
def restrictAlong {n : ℕ} (ι : Fin n ↪ I) (t : I → ℝ) : Fin n → ℝ := fun k ↦ t (ι k)

/-- `b(T)` for a set `T` of real functions on an arbitrary index set `I`: the supremum of
`b` over the finite coordinate restrictions, `sup_{J ⊆ I finite} E sup_{t ∈ T} ∑_{i ∈ J} tᵢ εᵢ`
(the finite sets `J` listed by injections `Fin n ↪ I`; the inner expectation in the
finite-subset convention of [BL14], p. 1167). -/
noncomputable def bernoulliBIndex (T : Set (I → ℝ)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (ι : Fin n ↪ I), bernoulliB (restrictAlong ι '' T)

/-- `g(T)` for a set `T` of real functions on `I`:
`sup_{J ⊆ I finite} E sup_{t ∈ T} ∑_{i ∈ J} tᵢ gᵢ`. -/
noncomputable def gaussianGIndex (T : Set (I → ℝ)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (ι : Fin n ↪ I), gaussianG (restrictAlong ι '' T)

/-- `‖t‖₁ = ∑_{i ∈ I} |tᵢ|` in `ℝ≥0∞` (the supremum of the finite partial sums). -/
noncomputable def lOneIndex (t : I → ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal |t i|

theorem restrictAlong_add {n : ℕ} (ι : Fin n ↪ I) (s t : I → ℝ) :
    restrictAlong ι (s + t) = restrictAlong ι s + restrictAlong ι t := rfl

theorem bernoulliB_le_bernoulliBIndex {n : ℕ} (ι : Fin n ↪ I) (T : Set (I → ℝ)) :
    bernoulliB (restrictAlong ι '' T) ≤ bernoulliBIndex T :=
  le_iSup₂_of_le (f := fun n (ι : Fin n ↪ I) ↦ bernoulliB (restrictAlong ι '' T)) n ι le_rfl

theorem gaussianG_le_gaussianGIndex {n : ℕ} (ι : Fin n ↪ I) (T : Set (I → ℝ)) :
    gaussianG (restrictAlong ι '' T) ≤ gaussianGIndex T :=
  le_iSup₂_of_le (f := fun n (ι : Fin n ↪ I) ↦ gaussianG (restrictAlong ι '' T)) n ι le_rfl

/-- `‖t ∘ ι‖₁ ≤ ‖t‖₁`. -/
theorem ofReal_lOne_restrictAlong_le {n : ℕ} (ι : Fin n ↪ I) (t : I → ℝ) :
    ENNReal.ofReal (lOne (restrictAlong ι t)) ≤ lOneIndex t := by
  classical
  unfold lOne restrictAlong lOneIndex
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _)]
  calc ∑ k : Fin n, ENNReal.ofReal |t (ι k)|
      = ∑ i ∈ univ.map ι, ENNReal.ofReal |t i| :=
        (Finset.sum_map univ ι (fun i ↦ ENNReal.ofReal |t i|)).symm
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- `b(T) ≤ sup_{t ∈ T} ‖t‖₁` ([BL14], p. 1168). -/
theorem bernoulliBIndex_le_lOneIndex (T : Set (I → ℝ)) :
    bernoulliBIndex T ≤ ⨆ t ∈ T, lOneIndex t := by
  refine iSup₂_le fun n ι ↦ (bernoulliB_le_lOneSup _).trans (iSup₂_le fun x hx ↦ ?_)
  obtain ⟨t, ht, rfl⟩ := hx
  exact (ofReal_lOne_restrictAlong_le ι t).trans (le_iSup₂_of_le t ht le_rfl)

/-- The easy direction of Theorem 1.1 of [BL14] (p. 1169) for an arbitrary index set: if
`T ⊆ T₁ + T₂` then `b(T) ≤ sup_{t ∈ T₁} ‖t‖₁ + √(π/2) g(T₂)`. -/
theorem bernoulliBIndex_le_of_subset_add {T T₁ T₂ : Set (I → ℝ)} (h : T ⊆ T₁ + T₂) :
    bernoulliBIndex T ≤
      (⨆ t ∈ T₁, lOneIndex t) + ENNReal.ofReal √(π / 2) * gaussianGIndex T₂ := by
  refine iSup₂_le fun n ι ↦ ?_
  have hN : restrictAlong ι '' T ⊆ restrictAlong ι '' T₁ + restrictAlong ι '' T₂ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := h ht
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine (bernoulliB_le_of_subset_add hN).trans (add_le_add ?_ ?_)
  · refine iSup₂_le fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hx
    exact (ofReal_lOne_restrictAlong_le ι t).trans (le_iSup₂_of_le t ht le_rfl)
  · gcongr
    exact gaussianG_le_gaussianGIndex ι T₂

/-- The enumeration `Fin |J| ↪ I` of a finite set `J ⊆ I`. -/
private noncomputable def finsetFinEmbedding (J : Finset I) : Fin J.card ↪ I :=
  ⟨fun k ↦ (J.equivFin.symm k : I), fun _ _ h ↦ J.equivFin.symm.injective (Subtype.ext h)⟩

/-- The limit argument for an arbitrary index set: Theorem 1.1 for all index sets `Fin n`
with a constant `L` independent of `n` gives Theorem 1.1 for every index set `I`, with the
same `L`. -/
theorem exists_subset_add_of_bernoulliConjecture {L : ℝ} (hBC : BernoulliConjecture L)
    (T : Set (I → ℝ)) (hT : bernoulliBIndex T < ∞) :
    ∃ T₁ T₂ : Set (I → ℝ), T ⊆ T₁ + T₂ ∧
      (∀ t ∈ T₁, lOneIndex t ≤ ENNReal.ofReal L * bernoulliBIndex T) ∧
      gaussianGIndex T₂ ≤ ENNReal.ofReal L * bernoulliBIndex T := by
  classical
  set R := ENNReal.ofReal L * bernoulliBIndex T with hR
  have hRtop : R ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.ne
  set r := R.toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  -- the finite-dimensional decompositions, one for each finite `J ⊆ I`
  have hpt : ∀ J : Finset I, ∃ A : Set (Fin J.card → ℝ), gaussianG A ≤ R ∧
      ∀ t : T, ∃ a : Fin J.card → ℝ, lOne a ≤ r ∧
        restrictAlong (finsetFinEmbedding J) t - a ∈ A := by
    intro J
    have hbJ := bernoulliB_le_bernoulliBIndex (finsetFinEmbedding J) T
    obtain ⟨A₁, A₂, hcov, h₁, h₂⟩ := hBC _ _ (hbJ.trans_lt hT)
    have hRJ : ENNReal.ofReal L * bernoulliB (restrictAlong (finsetFinEmbedding J) '' T) ≤ R := by
      rw [hR]; gcongr
    refine ⟨A₂, h₂.trans hRJ, fun t ↦ ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hcov ⟨t, t.2, rfl⟩
    refine ⟨a, (ENNReal.ofReal_le_iff_le_toReal hRtop).1 ((h₁ a ha).trans hRJ), ?_⟩
    rw [← hab]
    simpa using hb
  choose A hA a ha using hpt
  -- the `T₁`-parts, extended by zero to functions on `I`
  set ext : Finset I → T → I → ℝ :=
    fun J t i ↦ if h : i ∈ J then a J t (J.equivFin ⟨i, h⟩) else 0 with hext
  have hext_abs : ∀ J t i, |ext J t i| ≤ r := by
    intro J t i
    simp only [hext]
    split_ifs with h
    · refine le_trans ?_ (ha J t).1
      exact Finset.single_le_sum (f := fun j ↦ |a J t j|) (fun j _ ↦ abs_nonneg _)
        (Finset.mem_univ _)
    · simpa using hr0
  have hext_sum : ∀ J t, ∀ K ⊆ J, ∑ i ∈ K, |ext J t i| ≤ r := by
    intro J t K hKJ
    calc ∑ i ∈ K, |ext J t i| ≤ ∑ i ∈ J, |ext J t i| :=
          Finset.sum_le_sum_of_subset_of_nonneg hKJ fun _ _ _ ↦ abs_nonneg _
      _ = ∑ i : J, |a J t (J.equivFin i)| := by
          rw [← Finset.sum_coe_sort J]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [hext, i.2]
      _ = ∑ k, |a J t k| := Equiv.sum_comp J.equivFin (fun k ↦ |a J t k|)
      _ ≤ r := (ha J t).1
  -- a cluster point of the `T₁`-parts along the finite subsets of `I` (Tychonoff)
  set K : Set (T → I → ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-r) r with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨x, -, hx⟩ := hKc.exists_mapClusterPt (f := atTop) (u := ext)
    (tendsto_principal.2 (Eventually.of_forall fun J ↦
      Set.mem_univ_pi.2 fun t ↦ Set.mem_univ_pi.2 fun i ↦ abs_le.1 (hext_abs J t i)))
  have hclust : ∀ (S : Finset (T × I)) (δ : ℝ), 0 < δ → ∀ J₀ : Finset I,
      ∃ J, J₀ ⊆ J ∧ ∀ p ∈ S, |ext J p.1 p.2 - x p.1 p.2| < δ := by
    intro S δ hδ J₀
    have hnhds : ∀ᶠ y in 𝓝 x, ∀ p ∈ S, |y p.1 p.2 - x p.1 p.2| < δ := by
      rw [eventually_all_finset]
      intro p _
      have hc : Continuous fun y : T → I → ℝ ↦ y p.1 p.2 := by fun_prop
      have := (hc.tendsto x).eventually (Metric.ball_mem_nhds (x p.1 p.2) hδ)
      simpa [Real.dist_eq] using this
    have hfreq := mapClusterPt_iff_frequently.1 hx _ hnhds
    obtain ⟨J, hJ, hJ₀⟩ := (hfreq.and_eventually (eventually_ge_atTop J₀)).exists
    exact ⟨J, hJ₀, hJ⟩
  refine ⟨Set.range x, Set.range fun t : T ↦ (t : I → ℝ) - x t, ?_, ?_, ?_⟩
  · -- the cover
    intro t ht
    exact ⟨x ⟨t, ht⟩, ⟨_, rfl⟩, (t : I → ℝ) - x ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, add_sub_cancel _ _⟩
  · -- the `ℓ¹` bound on `T₁`
    rintro _ ⟨t, rfl⟩
    refine ENNReal.summable.tsum_le_of_sum_le fun Kf ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _),
      ENNReal.ofReal_le_iff_le_toReal hRtop]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / (Kf.card + 1) := by positivity
    obtain ⟨J, hKJ, hJ⟩ := hclust (Kf.image fun i ↦ (t, i)) _ hδ Kf
    have hi : ∀ i ∈ Kf, |x t i| ≤ |ext J t i| + ε / (Kf.card + 1) := by
      intro i hi
      have := hJ (t, i) (Finset.mem_image_of_mem _ hi)
      have h3 := abs_sub_abs_le_abs_sub (x t i) (ext J t i)
      rw [abs_sub_comm] at this
      linarith
    calc ∑ i ∈ Kf, |x t i| ≤ ∑ i ∈ Kf, (|ext J t i| + ε / (Kf.card + 1)) :=
          Finset.sum_le_sum hi
      _ = ∑ i ∈ Kf, |ext J t i| + Kf.card * (ε / (Kf.card + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ r + ε := by
          have h1 := hext_sum J t Kf hKJ
          have h2 : (Kf.card : ℝ) * (ε / (Kf.card + 1)) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          linarith
  · -- the Gaussian bound on `T₂`
    refine iSup₂_le fun M ι ↦ iSup₂_le fun F hF ↦ ?_
    by_cases hne : F.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp [finSupMean]
    rw [ENNReal.ofReal_le_iff_le_toReal hRtop]
    have hpre : ∀ f ∈ F, ∃ t : T, restrictAlong ι ((t : I → ℝ) - x t) = f := by
      intro f hf
      obtain ⟨_, ⟨t, rfl⟩, hft⟩ := hF hf
      exact ⟨t, hft⟩
    choose φ hφ using hpre
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / (M + 1) := by positivity
    set S : Finset (T × I) := (F.attach ×ˢ (univ : Finset (Fin M))).image
      fun p : {f // f ∈ F} × Fin M ↦ (φ p.1.1 p.1.2, ι p.2) with hS
    obtain ⟨J, hJ₀, hJ⟩ := hclust S _ hδ (univ.map ι)
    have hιJ : ∀ k, ι k ∈ J := fun k ↦ hJ₀ (Finset.mem_map_of_mem ι (Finset.mem_univ k))
    set σ : Fin M → Fin J.card := fun k ↦ J.equivFin ⟨ι k, hιJ k⟩ with hσ
    have hσinj : Function.Injective σ := by
      intro k l hkl
      have := congrArg Subtype.val (J.equivFin.injective hkl)
      exact ι.injective this
    have hσsymm : ∀ k, (J.equivFin.symm (σ k) : I) = ι k := by
      intro k
      simp [hσ]
    set G : Finset (Fin M → ℝ) := F.attach.image fun f ↦ fun k : Fin M ↦
      (φ f.1 f.2 : I → ℝ) (ι k) - a J (φ f.1 f.2) (σ k) with hG
    have hGsub : (G : Set (Fin M → ℝ)) ⊆ (fun t ↦ t ∘ σ) '' A J := by
      intro g hg
      rw [hG, Finset.coe_image] at hg
      obtain ⟨f, -, rfl⟩ := hg
      refine ⟨_, (ha J (φ f.1 f.2)).2, ?_⟩
      funext k
      show (φ f.1 f.2 : I → ℝ) (finsetFinEmbedding J (σ k)) - a J (φ f.1 f.2) (σ k) = _
      rw [show finsetFinEmbedding J (σ k) = ι k from hσsymm k]
    have hGr : finSupMean (stdGaussianPi M) gaussProc G ≤ r := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hRtop]
      calc ENNReal.ofReal (finSupMean (stdGaussianPi M) gaussProc G)
          ≤ gaussianG ((fun t ↦ t ∘ σ) '' A J) :=
            le_iSup₂_of_le (f := fun (G' : Finset (Fin M → ℝ))
              (_ : (G' : Set (Fin M → ℝ)) ⊆ _) ↦
                ENNReal.ofReal (finSupMean (stdGaussianPi M) gaussProc G')) G hGsub le_rfl
        _ ≤ gaussianG (A J) := gaussianG_image_comp_le_of_injective hσinj _
        _ ≤ R := hA J
    have hclose : ∀ f ∈ F, ∃ g ∈ G, ∀ k, |f k - g k| ≤ ε / (M + 1) := by
      intro f hf
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach F ⟨f, hf⟩), fun k ↦ ?_⟩
      have hfk : f k = (φ f hf : I → ℝ) (ι k) - x (φ f hf) (ι k) :=
        (congrFun (hφ f hf) k).symm
      have hmem : (φ f hf, ι k) ∈ S :=
        Finset.mem_image.2 ⟨(⟨f, hf⟩, k), Finset.mem_product.2
          ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩
      have hext_k : ext J (φ f hf) (ι k) = a J (φ f hf) (σ k) := by
        simp only [hext, hιJ k, ↓reduceDIte, hσ]
      have := hJ _ hmem
      simp only at this
      rw [hext_k] at this
      rw [hfk]
      calc |(φ f hf : I → ℝ) (ι k) - x (φ f hf) (ι k) -
            ((φ f hf : I → ℝ) (ι k) - a J (φ f hf) (σ k))|
          = |a J (φ f hf) (σ k) - x (φ f hf) (ι k)| := by ring_nf
        _ ≤ ε / (M + 1) := this.le
    have hmain := finSupMean_gauss_le_add hne hδ.le hclose
    have h2 : (M : ℝ) * (ε / (M + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- **Theorem 1.1** of [BL14] (p. 1169; the Bernoulli conjecture) for an arbitrary index set
`I`, with `b`, `g` and `‖·‖₁` defined through the finite coordinate restrictions: every set
`T` of real functions on `I` with `b(T) < ∞` has a decomposition `T ⊆ T₁ + T₂` with
`sup_{t ∈ T₁} ∑ᵢ |tᵢ| ≤ L b(T)` and `g(T₂) ≤ L b(T)`, with the explicit constant `L` of
`bernoulliConjecture`. -/
theorem bernoulliConjecture_index (T : Set (I → ℝ)) (hT : bernoulliBIndex T < ∞) :
    ∃ T₁ T₂ : Set (I → ℝ), T ⊆ T₁ + T₂ ∧
      (∀ t ∈ T₁, lOneIndex t ≤ ENNReal.ofReal (4 * (37 * ((2 ^ 92 : ℕ) : ℝ) ^ 4 +
        8640 * ((2 ^ 92 : ℕ) : ℝ) ^ 2) * (5 / 4 * partitionConst)) * bernoulliBIndex T) ∧
      gaussianGIndex T₂ ≤ ENNReal.ofReal (4 * (37 * ((2 ^ 92 : ℕ) : ℝ) ^ 4 +
        8640 * ((2 ^ 92 : ℕ) : ℝ) ^ 2) * (5 / 4 * partitionConst)) * bernoulliBIndex T :=
  exists_subset_add_of_bernoulliConjecture bernoulliConjecture T hT

end Index

/-! ### The finite and the sequence settings as special cases -/

/-- For the index set `Fin n`, `bernoulliBIndex` is `bernoulliB`. -/
theorem bernoulliBIndex_eq_bernoulliB {n : ℕ} (T : Set (Fin n → ℝ)) :
    bernoulliBIndex T = bernoulliB T := by
  refine le_antisymm (iSup₂_le fun m ι ↦ ?_) ?_
  · exact bernoulliB_image_comp_le_of_injective ι.injective T
  · have h : restrictAlong (Function.Embedding.refl (Fin n)) '' T = T := by
      have : restrictAlong (Function.Embedding.refl (Fin n)) = id := rfl
      rw [this, Set.image_id]
    have := bernoulliB_le_bernoulliBIndex (Function.Embedding.refl (Fin n)) T
    rwa [h] at this

/-- For the index set `Fin n`, `gaussianGIndex` is `gaussianG`. -/
theorem gaussianGIndex_eq_gaussianG {n : ℕ} (T : Set (Fin n → ℝ)) :
    gaussianGIndex T = gaussianG T := by
  refine le_antisymm (iSup₂_le fun m ι ↦ ?_) ?_
  · exact gaussianG_image_comp_le_of_injective ι.injective T
  · have h : restrictAlong (Function.Embedding.refl (Fin n)) '' T = T := by
      have : restrictAlong (Function.Embedding.refl (Fin n)) = id := rfl
      rw [this, Set.image_id]
    have := gaussianG_le_gaussianGIndex (Function.Embedding.refl (Fin n)) T
    rwa [h] at this

/-- For the index set `Fin n`, `lOneIndex` is `‖·‖₁`. -/
theorem lOneIndex_eq_ofReal_lOne {n : ℕ} (t : Fin n → ℝ) :
    lOneIndex t = ENNReal.ofReal (lOne t) := by
  rw [lOneIndex, tsum_fintype, lOne, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _]

/-- A finite set of coordinates of a sequence lies in a block `{0, …, N − 1}`. -/
private theorem exists_restrictAlong_eq_comp_seqTrunc {m : ℕ} (ι : Fin m ↪ ℕ) :
    ∃ (N : ℕ) (σ : Fin m → Fin N), Function.Injective σ ∧
      ∀ t : ℕ → ℝ, restrictAlong ι t = seqTrunc N t ∘ σ := by
  classical
  refine ⟨univ.sup fun k ↦ ι k + 1, fun k ↦ ⟨ι k, ?_⟩, fun k l h ↦ ι.injective ?_,
    fun t ↦ rfl⟩
  · exact Nat.lt_of_succ_le (Finset.le_sup (f := fun k ↦ ι k + 1) (Finset.mem_univ k))
  · exact congrArg Fin.val h

/-- For the index set `ℕ`, `bernoulliBIndex` is the truncation form `bernoulliBSeq`. -/
theorem bernoulliBIndex_eq_bernoulliBSeq (T : Set (ℕ → ℝ)) :
    bernoulliBIndex T = bernoulliBSeq T := by
  refine le_antisymm (iSup₂_le fun m ι ↦ ?_) (iSup_le fun N ↦ ?_)
  · obtain ⟨N, σ, hσ, hι⟩ := exists_restrictAlong_eq_comp_seqTrunc ι
    have : restrictAlong ι '' T = (fun t ↦ t ∘ σ) '' (seqTrunc N '' T) := by
      rw [Set.image_image]
      exact Set.image_congr fun t _ ↦ hι t
    rw [this]
    exact (bernoulliB_image_comp_le_of_injective hσ _).trans
      (bernoulliB_seqTrunc_le_bernoulliBSeq N T)
  · exact bernoulliB_le_bernoulliBIndex (Fin.valEmbedding : Fin N ↪ ℕ) T

/-- For the index set `ℕ`, `gaussianGIndex` is the truncation form `gaussianGSeq`. -/
theorem gaussianGIndex_eq_gaussianGSeq (T : Set (ℕ → ℝ)) :
    gaussianGIndex T = gaussianGSeq T := by
  refine le_antisymm (iSup₂_le fun m ι ↦ ?_) (iSup_le fun N ↦ ?_)
  · obtain ⟨N, σ, hσ, hι⟩ := exists_restrictAlong_eq_comp_seqTrunc ι
    have : restrictAlong ι '' T = (fun t ↦ t ∘ σ) '' (seqTrunc N '' T) := by
      rw [Set.image_image]
      exact Set.image_congr fun t _ ↦ hι t
    rw [this]
    exact (gaussianG_image_comp_le_of_injective hσ _).trans
      (gaussianG_seqTrunc_le_gaussianGSeq N T)
  · exact gaussianG_le_gaussianGIndex (Fin.valEmbedding : Fin N ↪ ℕ) T

/-- **Theorem 1.1** of [BL14] (p. 1169) for every index set in `Type`, with constant `L`, as
a `Prop`: every `T ⊆ ℝ^I` with `b(T) < ∞` has a decomposition `T ⊆ T₁ + T₂` with
`‖t‖₁ ≤ L b(T)` on `T₁` and `g(T₂) ≤ L b(T)`; here `b`, `g` and `‖·‖₁` are
`bernoulliBIndex`, `gaussianGIndex` and `lOneIndex`. -/
def BernoulliConjectureIndex (L : ℝ) : Prop :=
  ∀ (I : Type) (T : Set (I → ℝ)), bernoulliBIndex T < ∞ →
    ∃ T₁ T₂ : Set (I → ℝ), T ⊆ T₁ + T₂ ∧
      (∀ t ∈ T₁, lOneIndex t ≤ ENNReal.ofReal L * bernoulliBIndex T) ∧
      gaussianGIndex T₂ ≤ ENNReal.ofReal L * bernoulliBIndex T

/-- Theorem 1.1 for all index sets and Theorem 1.1 for the index sets `Fin n` (with a constant
independent of `n`) are equivalent, with the same constant. -/
theorem bernoulliConjectureIndex_iff {L : ℝ} :
    BernoulliConjectureIndex L ↔ BernoulliConjecture L := by
  refine ⟨fun h n T hT ↦ ?_, fun h I T hT ↦ exists_subset_add_of_bernoulliConjecture h T hT⟩
  rw [← bernoulliBIndex_eq_bernoulliB] at hT
  obtain ⟨T₁, T₂, hcov, h₁, h₂⟩ := h (Fin n) T hT
  refine ⟨T₁, T₂, hcov, fun t ht ↦ ?_, ?_⟩
  · rw [← lOneIndex_eq_ofReal_lOne, ← bernoulliBIndex_eq_bernoulliB]
    exact h₁ t ht
  · rw [← gaussianGIndex_eq_gaussianG, ← bernoulliBIndex_eq_bernoulliB]
    exact h₂

/-- The arbitrary-index form contains the sequence form `BernoulliConjectureSeq` with the
same constant (take `I = ℕ`). -/
theorem bernoulliConjectureSeq_of_bernoulliConjectureIndex {L : ℝ}
    (h : BernoulliConjectureIndex L) : BernoulliConjectureSeq L := by
  intro T hT
  rw [← bernoulliBIndex_eq_bernoulliBSeq] at hT
  obtain ⟨T₁, T₂, hcov, h₁, h₂⟩ := h ℕ T hT
  refine ⟨T₁, T₂, hcov, fun t ht ↦ ?_, ?_⟩
  · rw [← bernoulliBIndex_eq_bernoulliBSeq]
    exact h₁ t ht
  · rw [← gaussianGIndex_eq_gaussianGSeq, ← bernoulliBIndex_eq_bernoulliBSeq]
    exact h₂

/-! ### Non-vacuity -/

/-- An uncountable index set and an uncountable `T`: for `I = ℝ` and the unit functions
`T = {𝟙_{i} : i ∈ ℝ}`, `0 < b(T) < ∞`, so `bernoulliConjecture_index` applies with a
nondegenerate bound. -/
theorem bernoulliBIndex_range_single_pos_lt_top :
    0 < bernoulliBIndex (Set.range fun i : ℝ ↦ (Pi.single i 1 : ℝ → ℝ)) ∧
      bernoulliBIndex (Set.range fun i : ℝ ↦ (Pi.single i 1 : ℝ → ℝ)) < ∞ := by
  set T := Set.range fun i : ℝ ↦ (Pi.single i 1 : ℝ → ℝ) with hT
  constructor
  · let ι : Fin 1 ↪ ℝ := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
    refine lt_of_lt_of_le ?_ (bernoulliB_le_bernoulliBIndex ι T)
    have hs : restrictAlong ι (Pi.single 0 1) ∈ restrictAlong ι '' T := ⟨_, ⟨0, rfl⟩, rfl⟩
    have ht : restrictAlong ι (Pi.single 1 1) ∈ restrictAlong ι '' T := ⟨_, ⟨1, rfl⟩, rfl⟩
    have h := ofReal_lTwoDist_le_bernoulliB hs ht
    have hd : lTwoDist (restrictAlong ι (Pi.single 0 1)) (restrictAlong ι (Pi.single 1 1)) =
        1 := by
      have hι : ∀ k, ι k = 0 := fun _ ↦ rfl
      simp [lTwoDist, restrictAlong, hι]
    rw [hd, ENNReal.ofReal_one] at h
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, mul_zero] at h
    exact absurd h (by simp)
  · refine lt_of_le_of_lt (bernoulliBIndex_le_lOneIndex _) ?_
    refine lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) ENNReal.one_lt_top
    obtain ⟨i, rfl⟩ := ht
    rw [lOneIndex, tsum_eq_single i fun j hj ↦ by simp [hj]]
    simp

end EmpiricalProcess.BednorzLatala
