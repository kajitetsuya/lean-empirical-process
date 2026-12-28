/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrapPermutation

/-!
# Multiplier inequalities for exchangeable weights

van der Vaart and Wellner (2023), Lemma 3.7.7 (multiplier inequalities, pp. 499–500).

## Statement

Let `Z₁, …, Zₙ` be stochastic processes indexed by an arbitrary set `T`, let `ξ = (ξ₁, …, ξₙ)` be
an exchangeable random vector independent of the `Zᵢ`, and let `1 ≤ n₀ ≤ n`. Then

  `E_ξ ‖n^{-1/2} ∑ᵢ ξᵢ Zᵢ‖*_T ≤ 2 (n₀ − 1) n⁻¹ ∑ᵢ ‖Zᵢ‖*_T E_ξ maxᵢ |ξᵢ| / √n
      + 2 ‖ξ₁‖_{2,1} max_{n₀ ≤ k ≤ n} E_R ‖k^{-1/2} ∑_{i = n₀}^{k} Z_{Rᵢ}‖*_T`

for arbitrary processes `Zᵢ`, with covers jointly in all variables, where `R` is a uniform
random permutation, and the same with all expectations taken jointly over the `Zᵢ` as well.
For nonnegative `ξᵢ` the constants `2` can be deleted.

## Encoding

* The weights have an exchangeable law `Q` on `ℝⁿ` (`IsExchangeableLaw`). The processes are
  `Z : Ω → Fin n → T → ℝ` on a finite measure space `(Ω, μ)`, independent of the weights through
  the product `μ ⊗ Q`; fixed processes are `Z : Fin n → T → ℝ`. Norms `‖z‖_T = sup_t |z(t)|` are
  taken in `[0, ∞]`, so no boundedness is assumed. Starred expectations are outer integrals
  (`outerLIntegral`); no measurability of `Z` is assumed.
* `‖ξ₁‖_{2,1} = ∫₀^∞ √P(|ξ₁| > t) dt` is `lorentzNorm (Q.map (· i)) 2` (p. 267); by
  exchangeability every coordinate has the same law.
* The sum `∑_{i = n₀}^{k}` over positions `n₀, …, k` (counted from `1`) is written over
  `i : Fin n` with `n₀ − 1 ≤ i < k` (counted from `0`), and `E_R` is the uniform average over
  `Equiv.Perm (Fin n)` (`unifAvg`).

## Main results

* `outerLIntegral_prod_le_sum_layer`, `outerLIntegral_le_sum_layer` and
  `sum_mul_meanLayerMass_parts_le`: the sharp unnormalized form, with the positive and negative
  parts of the weights kept apart.
* `outerLIntegral_exchMultiplier_le`, `outerLIntegral_exchMultiplier_le_of_nonneg`: the second
  inequality of **Lemma 3.7.7** (expectations over the processes and the weights jointly), with
  constants `2`, and `1` for nonnegative weights.
* `outerLIntegral_exchMultiplier_fixed_le`, `outerLIntegral_exchMultiplier_fixed_le_of_nonneg`:
  the first inequality of **Lemma 3.7.7** (fixed processes).

## Proof

The book reduces to nonnegative weights, sorts them, and applies the summation by parts of
Lemma 2.9.1. Here the layer-cake formula is used instead: for nonnegative `w`,
`‖∑ wᵢ Yᵢ‖ ≤ ∫₀^∞ ‖∑_{i : wᵢ > t} Yᵢ‖ dt = ∑_S λ{t > 0 : {i : wᵢ > t} = S} ‖∑_{i ∈ S} Yᵢ‖`,
a finite sum over subsets `S`. By exchangeability the mean mass `q(S)` of a subset depends only
on `#S`, so `∑_S q(S) β(S) = ∑_S q(S) A(#S)` with `A(c) = E_R β(R({0, …, c − 1}))`. Splitting
the first `c` positions into the first `n₀ − 1` and the rest gives
`A(c) ≤ 1{c ≥ 1} C + √c M`, and integrating back over the layers gives
`C maxᵢ |ξᵢ| + (∫₀^∞ √#{i : |ξᵢ| > t} dt) M`, whose mean is at most
`C E maxᵢ |ξᵢ| + √n ‖ξ₁‖_{2,1} M` by Jensen's inequality. The positive and negative parts of the
weights give the factor `2`. For the joint form, the majorant
`∑_S λ_S(ξ) ‖∑_{i ∈ S} Zᵢ‖*` is measurable and its integral factorizes over `μ ⊗ Q`.

## Deviations from the book

* The constants are the book's. The bound is proved through the layer-cake decomposition over
  subsets rather than through order statistics.
* The book's statement takes expectations of measurable covers "with respect to all variables
  jointly". Here the left side is the outer integral over `μ ⊗ Q` (for fixed processes, over
  `Q`), and the right side has the outer integrals `E*‖Zᵢ‖_T` and `E_R E*‖∑ Z_{Rᵢ}‖_T` over `μ`
  for each fixed permutation `R`; this is the book's reading, since `R` is uniform on a finite
  set.
* The first inequality is formalized for fixed processes (`Z : Fin n → T → ℝ`). The book's
  version for random `Zᵢ` with covers jointly in all variables is not stated; it would follow
  from `outerLIntegral_prod_le_sum_layer` applied for each `ω`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Finset
open scoped ENNReal

variable {n : ℕ}

/-! ### Layer masses -/

section Layer

/-- The level set `{i : t < wᵢ}` of a weight vector. -/
noncomputable def levelSet (w : Fin n → ℝ) (t : ℝ) : Finset (Fin n) := univ.filter fun i => t < w i

/-- The layer mass `λ{t > 0 : {i : t < wᵢ} = S}` of a subset `S`. -/
noncomputable def layerMass (w : Fin n → ℝ) (S : Finset (Fin n)) : ℝ≥0∞ :=
  volume.restrict (Ioi (0 : ℝ)) {t | levelSet w t = S}

theorem setOf_levelSet_eq (w : Fin n → ℝ) (S : Finset (Fin n)) :
    {t | levelSet w t = S} = ⋂ i, {t : ℝ | t < w i ↔ i ∈ S} := by
  ext t
  simp only [mem_ofPred_eq, mem_iInter, levelSet, Finset.ext_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem measurableSet_levelSet_eq (w : Fin n → ℝ) (S : Finset (Fin n)) :
    MeasurableSet {t | levelSet w t = S} := by
  rw [setOf_levelSet_eq]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ S
  · have : {t : ℝ | t < w i ↔ i ∈ S} = {t | t < w i} := by ext; simp [hi]
    rw [this]
    exact measurableSet_lt measurable_id measurable_const
  · have : {t : ℝ | t < w i ↔ i ∈ S} = {t | t < w i}ᶜ := by ext; simp [hi]
    rw [this]
    exact (measurableSet_lt measurable_id measurable_const).compl

/-- `w ↦ λ{t > 0 : {i : t < wᵢ} = S}` is measurable. -/
theorem measurable_layerMass (S : Finset (Fin n)) :
    Measurable fun w : Fin n → ℝ => layerMass w S := by
  have hE : MeasurableSet {p : (Fin n → ℝ) × ℝ | ∀ i, (p.2 < p.1 i ↔ i ∈ S)} := by
    have : {p : (Fin n → ℝ) × ℝ | ∀ i, (p.2 < p.1 i ↔ i ∈ S)} =
        ⋂ i, {p : (Fin n → ℝ) × ℝ | p.2 < p.1 i ↔ i ∈ S} := by
      ext p; simp
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ S
    · simpa [hi] using measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst)
    · simpa [hi] using measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  convert measurable_measure_prodMk_left (ν := volume.restrict (Ioi (0 : ℝ))) hE using 2 with w
  simp only [layerMass, setOf_levelSet_eq]
  congr 1
  ext t
  simp

/-- **The layer decomposition**: `∫₀^∞ G({i : t < wᵢ}) dt = ∑_S λ_S(w) G(S)`. -/
theorem lintegral_levelSet_eq_sum (w : Fin n → ℝ) (G : Finset (Fin n) → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, G (levelSet w t) = ∑ S, layerMass w S * G S := by
  have h : ∀ t, G (levelSet w t) = ∑ S, {t | levelSet w t = S}.indicator (fun _ => G S) t := by
    intro t
    rw [Finset.sum_eq_single (levelSet w t)]
    · simp
    · intro S _ hS
      exact indicator_of_notMem (show t ∉ {t | levelSet w t = S} from fun h => hS (Eq.symm h)) _
    · simp
  simp_rw [h]
  rw [lintegral_finsetSum _ fun S _ =>
    measurable_const.indicator (measurableSet_levelSet_eq w S)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [lintegral_indicator_const (measurableSet_levelSet_eq w S), mul_comm, layerMass]

/-- **The pointwise layer-cake bound**: for nonnegative weights `w` and any `Y : Fin n → T → ℝ`,
`‖∑ᵢ wᵢ Yᵢ‖_T ≤ ∑_S λ_S(w) ‖∑_{i ∈ S} Yᵢ‖_T`. -/
theorem iSup_enorm_sum_mul_le_layer {T : Type*} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (Y : Fin n → T → ℝ) :
    (⨆ t, ‖∑ i, w i * Y i t‖ₑ) ≤ ∑ S, layerMass w S * ⨆ t, ‖∑ i ∈ S, Y i t‖ₑ := by
  rw [← lintegral_levelSet_eq_sum w (fun S => ⨆ t, ‖∑ i ∈ S, Y i t‖ₑ)]
  refine iSup_le fun t => ?_
  rw [sum_mul_eq_setIntegral w (fun i => Y i t) hw]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
  refine le_iSup_of_le t (le_of_eq ?_)
  rw [levelSet, Finset.sum_filter]

/-- The positive part `max (ξᵢ) 0` of a weight vector. -/
noncomputable def posWeights (ξ : Fin n → ℝ) : Fin n → ℝ := fun i => max (ξ i) 0

/-- The negative part `max (−ξᵢ) 0` of a weight vector. -/
noncomputable def negWeights (ξ : Fin n → ℝ) : Fin n → ℝ := fun i => max (-ξ i) 0

/-- **The signed pointwise bound**: `‖∑ᵢ ξᵢ Yᵢ‖_T ≤ ∑_S (λ_S(ξ⁺) + λ_S(ξ⁻)) ‖∑_{i ∈ S} Yᵢ‖_T`. -/
theorem iSup_enorm_sum_mul_le_layer_parts {T : Type*} (ξ : Fin n → ℝ) (Y : Fin n → T → ℝ) :
    (⨆ t, ‖∑ i, ξ i * Y i t‖ₑ) ≤ ∑ S, (layerMass (posWeights ξ) S +
      layerMass (negWeights ξ) S) * ⨆ t, ‖∑ i ∈ S, Y i t‖ₑ := by
  have hsplit : ∀ t, ∑ i, ξ i * Y i t =
      ∑ i, posWeights ξ i * Y i t - ∑ i, negWeights ξ i * Y i t := by
    intro t
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [posWeights, negWeights]
    rcases le_total 0 (ξ i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h1 : (⨆ t, ‖∑ i, ξ i * Y i t‖ₑ) ≤ (⨆ t, ‖∑ i, posWeights ξ i * Y i t‖ₑ) +
      ⨆ t, ‖∑ i, negWeights ξ i * Y i t‖ₑ := by
    refine iSup_le fun t => ?_
    rw [hsplit t]
    exact (eNorm_sub_le).trans (add_le_add (le_iSup (fun t => ‖∑ i, posWeights ξ i * Y i t‖ₑ) t)
      (le_iSup (fun t => ‖∑ i, negWeights ξ i * Y i t‖ₑ) t))
  refine h1.trans ?_
  simp_rw [add_mul, Finset.sum_add_distrib]
  exact add_le_add
    (iSup_enorm_sum_mul_le_layer _ (fun i => le_max_right _ _) Y)
    (iSup_enorm_sum_mul_le_layer _ (fun i => le_max_right _ _) Y)

/-- Relabelling the weights relabels the level sets. -/
theorem levelSet_comp_perm (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    levelSet (w ∘ σ) t = (levelSet w t).map σ.symm.toEmbedding := by
  ext i
  simp [levelSet, Finset.mem_map_equiv]

/-- Relabelling the weights relabels the layer masses. -/
theorem layerMass_comp_perm (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    layerMass (w ∘ σ) S = layerMass w (S.map σ.toEmbedding) := by
  have key : ∀ A : Finset (Fin n),
      A.map σ.symm.toEmbedding = S ↔ A = S.map σ.toEmbedding := by
    intro A
    constructor
    · rintro rfl
      ext i
      simp [Finset.mem_map_equiv]
    · rintro rfl
      ext i
      simp [Finset.mem_map_equiv]
  simp only [layerMass, levelSet_comp_perm, key]

end Layer

/-! ### Averaging over relabellings -/

section Average

/-- The first `c` positions `{i : i < c}`. -/
noncomputable def initSeg (n c : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < c

/-- The positions `{i : a ≤ i < c}`. -/
noncomputable def midSeg (n a c : ℕ) : Finset (Fin n) :=
  univ.filter fun i => a ≤ i.val ∧ i.val < c

theorem card_initSeg (c : ℕ) : (initSeg n c).card = min n c := Fin.card_filter_val_lt

/-- **Exchangeability of the layer masses**: if the mass `q` of a subset is invariant under
relabelling, then `∑_S q(S) β(S) = ∑_S q(S) E_R β(R(S))`. -/
theorem sum_mul_eq_sum_mul_unifAvg (q β : Finset (Fin n) → ℝ≥0∞)
    (hq : ∀ (σ : Equiv.Perm (Fin n)) S, q (S.map σ.toEmbedding) = q S) :
    ∑ S, q S * β S =
      ∑ S, q S * unifAvg fun σ : Equiv.Perm (Fin n) => β (S.map σ.toEmbedding) := by
  have hnp : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      ∑ S, q S * β S = ∑ S, q S * β (S.map σ.toEmbedding) := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.finsetCongr σ)]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Equiv.finsetCongr, hq]
  calc ∑ S, q S * β S
      = unifAvg fun σ : Equiv.Perm (Fin n) => ∑ S, q S * β S := (unifAvg_const _).symm
    _ = unifAvg fun σ : Equiv.Perm (Fin n) => ∑ S, q S * β (S.map σ.toEmbedding) := by
        congr 1
        funext σ
        exact h1 σ
    _ = _ := by
        rw [unifAvg_sum]
        simp_rw [unifAvg_const_mul]

/-- The average `E_R β(R(S))` depends only on `#S`. -/
theorem unifAvg_map_perm_eq (β : Finset (Fin n) → ℝ≥0∞) (S : Finset (Fin n)) :
    (unifAvg fun σ : Equiv.Perm (Fin n) => β (S.map σ.toEmbedding)) =
      unifAvg fun σ : Equiv.Perm (Fin n) => β ((initSeg n S.card).map σ.toEmbedding) := by
  classical
  set I := initSeg n S.card with hI
  have hcard : I.card = S.card := by
    rw [hI, card_initSeg]
    exact min_eq_right ((card_le_univ S).trans (by simp))
  let e : {x // x ∈ I} ≃ {x // x ∈ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
  set τ := e.extendSubtype with hτ
  have hIS : I.map τ.toEmbedding = S := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_map, hcard])
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    simp only [Equiv.toEmbedding_apply, hτ, Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).2
  rw [← hIS]
  conv_rhs => rw [← unifAvg_comp_perm (Equiv.mulRight τ)]
  congr 1
  funext σ
  rw [Finset.map_map]
  congr 2

/-- Subadditivity over a finite union: `β(S) ≤ ∑_{i ∈ S} β({i})`. -/
theorem le_sum_singleton_of_subadd {β : Finset (Fin n) → ℝ≥0∞} (hβ0 : β ∅ = 0)
    (hβ : ∀ A B, Disjoint A B → β (A ∪ B) ≤ β A + β B) (S : Finset (Fin n)) :
    β S ≤ ∑ i ∈ S, β {i} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hβ0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_eq]
    exact (hβ _ _ (Finset.disjoint_singleton_left.2 ha)).trans (add_le_add le_rfl ih)

/-- The mean over relabellings of a sum over the positions in `I`:
`E_R ∑_{i ∈ I} β({R i}) = #I n⁻¹ ∑ⱼ β({j})`. -/
theorem unifAvg_sum_singleton (β : Finset (Fin n) → ℝ≥0∞) (I : Finset (Fin n)) :
    (unifAvg fun σ : Equiv.Perm (Fin n) => ∑ i ∈ I, β {σ i}) =
      I.card * ((n : ℝ≥0∞)⁻¹ * ∑ j, β {j}) := by
  rw [unifAvg_sum]
  simp_rw [unifAvg_perm_apply (f := fun j => β {j})]
  simp

/-- **The bound on the relabelled partial sums**: for `β` subadditive with `β ∅ = 0` and
`c ≤ n`, `E_R β(R({0, …, c − 1})) ≤ 1{c ≥ 1} C + √c M` with
`C = (n₀ − 1) n⁻¹ ∑ⱼ β({j})` and
`M = max_{n₀ ≤ k ≤ n} k^{-1/2} E_R β(R({n₀ − 1, …, k − 1}))`. -/
theorem unifAvg_initSeg_le {β : Finset (Fin n) → ℝ≥0∞} (hβ0 : β ∅ = 0)
    (hβ : ∀ A B, Disjoint A B → β (A ∪ B) ≤ β A + β B) (n₀ : ℕ) {c : ℕ} (hc : c ≤ n) :
    (unifAvg fun σ : Equiv.Perm (Fin n) => β ((initSeg n c).map σ.toEmbedding)) ≤
      (if 1 ≤ c then ((n₀ - 1 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * ∑ j, β {j}) else 0) +
        ENNReal.ofReal √(c : ℝ) * ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
          unifAvg fun σ : Equiv.Perm (Fin n) =>
            β ((midSeg n (n₀ - 1) k).map σ.toEmbedding) := by
  set avg := (n : ℝ≥0∞)⁻¹ * ∑ j, β {j} with havg
  have hfirst : ∀ m, m ≤ n₀ - 1 → (unifAvg fun σ : Equiv.Perm (Fin n) =>
      β ((initSeg n m).map σ.toEmbedding)) ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞) * avg := by
    intro m hm
    calc (unifAvg fun σ : Equiv.Perm (Fin n) => β ((initSeg n m).map σ.toEmbedding))
        ≤ unifAvg fun σ : Equiv.Perm (Fin n) => ∑ i ∈ initSeg n m, β {σ i} := by
          refine unifAvg_mono fun σ => ?_
          refine (le_sum_singleton_of_subadd hβ0 hβ _).trans (le_of_eq ?_)
          rw [Finset.sum_map]
          rfl
      _ = (initSeg n m).card * avg := unifAvg_sum_singleton β _
      _ ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞) * avg := by
          refine mul_le_mul_left ?_ _
          rw [card_initSeg]
          exact_mod_cast (min_le_right _ _).trans hm
  rcases Nat.eq_zero_or_pos c with rfl | hc1
  · have : initSeg n 0 = ∅ := by ext i; simp [initSeg]
    simp [this, hβ0, unifAvg]
  rw [ite_eq_left_iff.2 fun h => absurd (show 1 ≤ c from hc1) h]
  by_cases hcn : c ≤ n₀ - 1
  · exact (hfirst c hcn).trans le_self_add
  push Not at hcn
  have hunion : initSeg n c = initSeg n (n₀ - 1) ∪ midSeg n (n₀ - 1) c := by
    ext i
    simp only [initSeg, midSeg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint (initSeg n (n₀ - 1)) (midSeg n (n₀ - 1) c) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [initSeg, midSeg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  set X := unifAvg fun σ : Equiv.Perm (Fin n) => β ((midSeg n (n₀ - 1) c).map σ.toEmbedding)
  have hX : X ≤ ENNReal.ofReal √(c : ℝ) * ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
      unifAvg fun σ : Equiv.Perm (Fin n) => β ((midSeg n (n₀ - 1) k).map σ.toEmbedding) := by
    have hcI : c ∈ Finset.Icc n₀ n := Finset.mem_Icc.2 ⟨by omega, hc⟩
    have hs0 : ENNReal.ofReal √(c : ℝ) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.sqrt_pos.2 (by exact_mod_cast hc1)
    calc X = ENNReal.ofReal √(c : ℝ) * ((ENNReal.ofReal √(c : ℝ))⁻¹ * X) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_right (le_iSup₂_of_le (f := fun k (_ : k ∈ Finset.Icc n₀ n) =>
            (ENNReal.ofReal √(k : ℝ))⁻¹ * unifAvg fun σ : Equiv.Perm (Fin n) =>
              β ((midSeg n (n₀ - 1) k).map σ.toEmbedding)) c hcI le_rfl) _
  calc (unifAvg fun σ : Equiv.Perm (Fin n) => β ((initSeg n c).map σ.toEmbedding))
      ≤ unifAvg fun σ : Equiv.Perm (Fin n) => β ((initSeg n (n₀ - 1)).map σ.toEmbedding) +
          β ((midSeg n (n₀ - 1) c).map σ.toEmbedding) := by
        refine unifAvg_mono fun σ => ?_
        rw [hunion, Finset.map_union]
        exact hβ _ _ ((Finset.disjoint_map _).2 hdisj)
    _ ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞) * avg + X := by
        rw [unifAvg_add]
        exact add_le_add (hfirst _ le_rfl) le_rfl
    _ ≤ _ := add_le_add le_rfl hX

end Average

/-! ### Integrating over exchangeable weights -/

section Integrated

/-- The first-term constant `C = (n₀ − 1) n⁻¹ ∑ⱼ β({j})` of Lemma 3.7.7 (unnormalized). -/
noncomputable def firstTermConst (β : Finset (Fin n) → ℝ≥0∞) (n₀ : ℕ) : ℝ≥0∞ :=
  ((n₀ - 1 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * ∑ j, β {j})

/-- The block maximum `M = max_{n₀ ≤ k ≤ n} k^{-1/2} E_R β(R({n₀ − 1, …, k − 1}))` of
Lemma 3.7.7. -/
noncomputable def blockMax (β : Finset (Fin n) → ℝ≥0∞) (n₀ : ℕ) : ℝ≥0∞ :=
  ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
    unifAvg fun σ : Equiv.Perm (Fin n) => β ((midSeg n (n₀ - 1) k).map σ.toEmbedding)

/-- `E_Q λ_S(ψ(ξ))`, the mean layer mass of `S` for the transformed weights `ψ(ξᵢ)`. -/
noncomputable def meanLayerMass (Q : Measure (Fin n → ℝ)) (ψ : ℝ → ℝ) (S : Finset (Fin n)) :
    ℝ≥0∞ :=
  ∫⁻ ξ, layerMass (fun i => ψ (ξ i)) S ∂Q

/-- Under an exchangeable law the mean layer mass is invariant under relabelling. -/
theorem meanLayerMass_map_perm {Q : Measure (Fin n → ℝ)} (hQ : IsExchangeableLaw Q)
    (ψ : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    meanLayerMass Q ψ (S.map σ.toEmbedding) = meanLayerMass Q ψ S := by
  calc meanLayerMass Q ψ (S.map σ.toEmbedding)
      = ∫⁻ ξ, layerMass (fun i => ψ (ξ i)) S ∂(Q.map (compPermEquiv σ)) := by
        rw [lintegral_map_equiv]
        refine lintegral_congr fun ξ => ?_
        rw [← layerMass_comp_perm]
        rfl
    _ = meanLayerMass Q ψ S := by
        rw [show (Q.map (compPermEquiv σ) : Measure (Fin n → ℝ)) = Q from hQ σ]
        rfl

theorem measurable_comp_coord {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable fun ξ : Fin n → ℝ => fun i => ψ (ξ i) :=
  measurable_pi_iff.2 fun i => hψ.comp (measurable_pi_apply i)

/-- **The integrated layer bound**: for an exchangeable law `Q`, a measurable `ψ` and `β`
subadditive with `β ∅ = 0`,
`∑_S E λ_S(ψ(ξ)) β(S) ≤ C E maxᵢ |ψ(ξᵢ)| + E(∫₀^∞ √#{i : |ψ(ξᵢ)| > t} dt) M`. -/
theorem sum_meanLayerMass_mul_le {Q : Measure (Fin n → ℝ)} (hQ : IsExchangeableLaw Q)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {β : Finset (Fin n) → ℝ≥0∞} (hβ0 : β ∅ = 0)
    (hβ : ∀ A B, Disjoint A B → β (A ∪ B) ≤ β A + β B) (n₀ : ℕ) :
    ∑ S, meanLayerMass Q ψ S * β S ≤
      firstTermConst β n₀ * ∫⁻ ξ, ⨆ i, ‖ψ (ξ i)‖ₑ ∂Q +
        (∫⁻ ξ, layerWeight (fun i => ψ (ξ i)) ∂Q) * blockMax β n₀ := by
  set C := firstTermConst β n₀ with hC
  set M := blockMax β n₀ with hM
  set B : ℕ → ℝ≥0∞ := fun c => (if 1 ≤ c then C else 0) + ENNReal.ofReal √(c : ℝ) * M with hB
  have hBmono : Monotone B := by
    intro a b hab
    refine add_le_add ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (by exact_mod_cast hab))) _)
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  have hφ := measurable_comp_coord (n := n) hψ
  -- exchangeability
  have h1 : ∑ S, meanLayerMass Q ψ S * β S ≤ ∑ S, meanLayerMass Q ψ S * B S.card := by
    rw [sum_mul_eq_sum_mul_unifAvg _ β (fun σ S => meanLayerMass_map_perm hQ ψ σ S)]
    refine Finset.sum_le_sum fun S _ => mul_le_mul_right ?_ _
    rw [unifAvg_map_perm_eq]
    exact unifAvg_initSeg_le hβ0 hβ n₀ ((card_le_univ S).trans (by simp))
  -- back to the layers
  have h2 : ∑ S, meanLayerMass Q ψ S * B S.card =
      ∫⁻ ξ, ∑ S, layerMass (fun i => ψ (ξ i)) S * B S.card ∂Q := by
    have hm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        Measurable fun ξ : Fin n → ℝ => layerMass (fun i => ψ (ξ i)) S * B S.card :=
      fun S _ => ((measurable_layerMass S).comp hφ).mul_const _
    rw [lintegral_finsetSum _ hm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : Measurable fun ξ : Fin n → ℝ => layerMass (fun i => ψ (ξ i)) S :=
      (measurable_layerMass S).comp hφ
    rw [meanLayerMass, lintegral_mul_const _ hS]
  have h3 : ∀ v : Fin n → ℝ, ∑ S, layerMass v S * B S.card ≤
      C * (⨆ i, ‖v i‖ₑ) + layerWeight v * M := by
    intro v
    rw [← lintegral_levelSet_eq_sum v (fun S => B S.card)]
    refine le_trans (lintegral_mono fun t => hBmono (card_filter_lt_le_levelCount v t))
      (lintegral_levelCount_le v C M)
  have hmax : Measurable fun ξ : Fin n → ℝ => ⨆ i, ‖ψ (ξ i)‖ₑ :=
    Measurable.iSup fun i => (hψ.comp (measurable_pi_apply i)).eNorm
  have hlay : Measurable fun ξ : Fin n → ℝ => layerWeight (fun i => ψ (ξ i)) :=
    measurable_layerWeight.comp hφ
  calc ∑ S, meanLayerMass Q ψ S * β S
      ≤ ∫⁻ ξ, ∑ S, layerMass (fun i => ψ (ξ i)) S * B S.card ∂Q := h1.trans h2.le
    _ ≤ ∫⁻ ξ, (C * (⨆ i, ‖ψ (ξ i)‖ₑ) + layerWeight (fun i => ψ (ξ i)) * M) ∂Q :=
        lintegral_mono fun ξ => h3 _
    _ = _ := by
        rw [lintegral_add_left (hmax.const_mul C), lintegral_const_mul _ hmax,
          lintegral_mul_const _ hlay]

/-- The weights `ψ(ξᵢ)` with `|ψ(x)| ≤ |x|` have smaller maxima and layer weights. -/
theorem integrated_bound_mono {Q : Measure (Fin n → ℝ)} {ψ : ℝ → ℝ}
    (hψ : ∀ x, |ψ x| ≤ |x|) (C M : ℝ≥0∞) :
    C * ∫⁻ ξ, ⨆ i, ‖ψ (ξ i)‖ₑ ∂Q + (∫⁻ ξ, layerWeight (fun i => ψ (ξ i)) ∂Q) * M ≤
      C * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q + (∫⁻ ξ, layerWeight ξ ∂Q) * M := by
  refine add_le_add (mul_le_mul_right (lintegral_mono fun ξ => iSup_mono fun i => ?_) _)
    (mul_le_mul_left (lintegral_mono fun ξ => layerWeight_mono fun i => hψ _) _)
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hψ _)

theorem abs_max_zero_le (x : ℝ) : |max x 0| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, abs_zero]; exact abs_nonneg _

theorem abs_max_neg_zero_le (x : ℝ) : |max (-x) 0| ≤ |x| :=
  (abs_max_zero_le (-x)).trans (abs_neg x).le

/-- The positive and negative parts together: for an exchangeable law `Q` and `β` subadditive
with `β ∅ = 0`,
`∑_S β(S) (E λ_S(ξ⁺) + E λ_S(ξ⁻)) ≤ 2 (C E maxᵢ |ξᵢ| + E(∫₀^∞ √#{i : |ξᵢ| > t} dt) M)`. -/
theorem sum_mul_meanLayerMass_parts_le {Q : Measure (Fin n → ℝ)} (hQ : IsExchangeableLaw Q)
    {β : Finset (Fin n) → ℝ≥0∞} (hβ0 : β ∅ = 0)
    (hβ : ∀ A B, Disjoint A B → β (A ∪ B) ≤ β A + β B) (n₀ : ℕ) :
    ∑ S, β S * (meanLayerMass Q (fun x => max x 0) S + meanLayerMass Q (fun x => max (-x) 0) S)
      ≤ (firstTermConst β n₀ * ∫⁻ ξ, ⨆ i, ‖max (ξ i) 0‖ₑ ∂Q +
          (∫⁻ ξ, layerWeight (posWeights ξ) ∂Q) * blockMax β n₀) +
        (firstTermConst β n₀ * ∫⁻ ξ, ⨆ i, ‖max (-ξ i) 0‖ₑ ∂Q +
          (∫⁻ ξ, layerWeight (negWeights ξ) ∂Q) * blockMax β n₀) := by
  simp_rw [mul_add, Finset.sum_add_distrib, mul_comm (β _)]
  exact add_le_add
    (sum_meanLayerMass_mul_le hQ (measurable_id.max measurable_const) hβ0 hβ n₀)
    (sum_meanLayerMass_mul_le hQ (measurable_neg.max measurable_const) hβ0 hβ n₀)

/-- `layerWeight 0 = 0`. -/
theorem layerWeight_zero : layerWeight (fun _ : Fin n => (0 : ℝ)) = 0 := by
  refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_).trans
    (lintegral_zero)
  have : levelCount (fun _ : Fin n => (0 : ℝ)) t = 0 := by
    simp [levelCount, abs_zero, not_lt.2 ht.le]
  simp [this]

/-- **The book's normalization** of the bound: for an exchangeable probability law `Q`, `β`
subadditive with `β ∅ = 0`, and any coordinate `i₀`,
`n^{-1/2} ∑_S β(S) (E λ_S(ξ⁺) + E λ_S(ξ⁻)) ≤
  2 C E maxᵢ |ξᵢ| / √n + 2 ‖ξ_{i₀}‖_{2,1} M`. -/
theorem sum_mul_meanLayerMass_parts_le_lintegral_max {Q : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure Q]
    (hQ : IsExchangeableLaw Q) {β : Finset (Fin n) → ℝ≥0∞} (hβ0 : β ∅ = 0)
    (hβ : ∀ A B, Disjoint A B → β (A ∪ B) ≤ β A + β B) (n₀ : ℕ) (i₀ : Fin n) :
    (ENNReal.ofReal √(n : ℝ))⁻¹ * ∑ S, β S * (meanLayerMass Q (fun x => max x 0) S +
        meanLayerMass Q (fun x => max (-x) 0) S) ≤
      2 * firstTermConst β n₀ * ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q) +
        2 * lorentzNorm (Q.map fun ξ => ξ i₀) 2 * blockMax β n₀ := by
  set C := firstTermConst β n₀
  set M := blockMax β n₀
  set s := ENNReal.ofReal √(n : ℝ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (by exact_mod_cast Fin.pos i₀)
  have hlay : ∫⁻ ξ, layerWeight ξ ∂Q ≤ s * lorentzNorm (Q.map fun ξ => ξ i₀) 2 :=
    lintegral_layerWeight_le_of_map_eq Q measurable_id _ fun i => hQ.map_eval i i₀
  have h1 := sum_mul_meanLayerMass_parts_le hQ hβ0 hβ n₀
  have h2 : (C * ∫⁻ ξ, ⨆ i, ‖max (ξ i) 0‖ₑ ∂Q +
        (∫⁻ ξ, layerWeight (posWeights ξ) ∂Q) * M) +
      (C * ∫⁻ ξ, ⨆ i, ‖max (-ξ i) 0‖ₑ ∂Q +
        (∫⁻ ξ, layerWeight (negWeights ξ) ∂Q) * M) ≤
      2 * (C * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q + (∫⁻ ξ, layerWeight ξ ∂Q) * M) := by
    rw [two_mul]
    exact add_le_add (integrated_bound_mono (ψ := fun x => max x 0) abs_max_zero_le C M)
      (integrated_bound_mono (ψ := fun x => max (-x) 0) abs_max_neg_zero_le C M)
  calc s⁻¹ * ∑ S, β S * (meanLayerMass Q (fun x => max x 0) S +
        meanLayerMass Q (fun x => max (-x) 0) S)
      ≤ s⁻¹ * (2 * (C * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q +
          (s * lorentzNorm (Q.map fun ξ => ξ i₀) 2) * M)) :=
        mul_le_mul_right ((h1.trans h2).trans (mul_le_mul_right
          (add_le_add le_rfl (mul_le_mul_left hlay _)) _)) _
    _ = 2 * C * (s⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q) +
          (s⁻¹ * s) * (2 * lorentzNorm (Q.map fun ξ => ξ i₀) 2 * M) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]

/-- The nonnegative case of `sum_mul_meanLayerMass_parts_le_lintegral_max`, without the factors `2`.
-/
theorem sum_mul_meanLayerMass_parts_le_lintegral_max_of_nonneg {Q : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure Q] (hQ : IsExchangeableLaw Q) (hξ : ∀ᵐ ξ ∂Q, ∀ i, 0 ≤ ξ i)
    {β : Finset (Fin n) → ℝ≥0∞} (hβ0 : β ∅ = 0)
    (hβ : ∀ A B, Disjoint A B → β (A ∪ B) ≤ β A + β B) (n₀ : ℕ) (i₀ : Fin n) :
    (ENNReal.ofReal √(n : ℝ))⁻¹ * ∑ S, β S * (meanLayerMass Q (fun x => max x 0) S +
        meanLayerMass Q (fun x => max (-x) 0) S) ≤
      firstTermConst β n₀ * ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q) +
        lorentzNorm (Q.map fun ξ => ξ i₀) 2 * blockMax β n₀ := by
  set C := firstTermConst β n₀
  set M := blockMax β n₀
  set s := ENNReal.ofReal √(n : ℝ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (by exact_mod_cast Fin.pos i₀)
  have hlay : ∫⁻ ξ, layerWeight ξ ∂Q ≤ s * lorentzNorm (Q.map fun ξ => ξ i₀) 2 :=
    lintegral_layerWeight_le_of_map_eq Q measurable_id _ fun i => hQ.map_eval i i₀
  have hneg0 : ∀ᵐ ξ ∂Q, negWeights ξ = fun _ => 0 := hξ.mono fun ξ h => by
    funext i
    simp [negWeights, h i]
  have hmax0 : ∫⁻ ξ, ⨆ i, ‖max (-ξ i) 0‖ₑ ∂Q = 0 := by
    refine (lintegral_congr_ae (hneg0.mono fun ξ h => ?_)).trans lintegral_zero
    have : ∀ i, max (-ξ i) 0 = 0 := fun i => congrFun h i
    simp [this]
  have hlay0 : ∫⁻ ξ, layerWeight (negWeights ξ) ∂Q = 0 := by
    refine (lintegral_congr_ae (hneg0.mono fun ξ h => ?_)).trans lintegral_zero
    rw [h, layerWeight_zero]
  have h1 := sum_mul_meanLayerMass_parts_le hQ hβ0 hβ n₀
  rw [hmax0, hlay0, mul_zero, zero_mul, add_zero, add_zero] at h1
  have h2 := (h1.trans (integrated_bound_mono (ψ := fun x => max x 0) abs_max_zero_le C M)).trans
    (add_le_add le_rfl (mul_le_mul_left hlay M))
  calc s⁻¹ * ∑ S, β S * (meanLayerMass Q (fun x => max x 0) S +
        meanLayerMass Q (fun x => max (-x) 0) S)
      ≤ s⁻¹ * (C * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q + s * lorentzNorm (Q.map fun ξ => ξ i₀) 2 * M) :=
        mul_le_mul_right h2 _
    _ = C * (s⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q) +
          (s⁻¹ * s) * (lorentzNorm (Q.map fun ξ => ξ i₀) 2 * M) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]

end Integrated

/-! ### Lemma 3.7.7 -/

section Main

variable {Ω T : Type*} [MeasurableSpace Ω]

/-- `E*‖∑_{i ∈ S} Zᵢ‖_T` under `μ`, for processes `Z : Ω → Fin n → T → ℝ`. -/
noncomputable def subsetSupMean (μ : Measure Ω) (Z : Ω → Fin n → T → ℝ) (S : Finset (Fin n)) :
    ℝ≥0∞ :=
  outerLIntegral μ fun ω => ⨆ t, ‖∑ i ∈ S, Z ω i t‖ₑ

theorem subsetSupMean_empty (μ : Measure Ω) (Z : Ω → Fin n → T → ℝ) :
    subsetSupMean μ Z ∅ = 0 := by
  refine le_antisymm ((outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const
    fun ω => ?_).trans (by simp)) zero_le
  simp

theorem subsetSupMean_union_le (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Fin n → T → ℝ)
    {A B : Finset (Fin n)} (h : Disjoint A B) :
    subsetSupMean μ Z (A ∪ B) ≤ subsetSupMean μ Z A + subsetSupMean μ Z B := by
  refine (outerLIntegral_mono fun ω => ?_).trans (outerLIntegral_add_le _ _)
  refine iSup_le fun t => ?_
  rw [Finset.sum_union h]
  exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun t => ‖∑ i ∈ A, Z ω i t‖ₑ) t)
    (le_iSup (fun t => ‖∑ i ∈ B, Z ω i t‖ₑ) t))

theorem measurable_layerMass_pos (S : Finset (Fin n)) :
    Measurable fun ξ : Fin n → ℝ => layerMass (posWeights ξ) S :=
  (measurable_layerMass S).comp (measurable_comp_coord (measurable_id.max measurable_const))

theorem measurable_layerMass_parts (S : Finset (Fin n)) :
    Measurable fun ξ : Fin n → ℝ =>
      layerMass (posWeights ξ) S + layerMass (negWeights ξ) S :=
  ((measurable_layerMass S).comp (measurable_comp_coord (measurable_id.max measurable_const))).add
    ((measurable_layerMass S).comp (measurable_comp_coord (measurable_neg.max measurable_const)))

/-- **The measurable majorant, joint form**: for processes `Z` on `(Ω, μ)` independent of
weights with law `Q`,
`E*_{μ ⊗ Q} ‖∑ᵢ ξᵢ Zᵢ‖_T ≤ ∑_S E*‖∑_{i ∈ S} Zᵢ‖_T (E λ_S(ξ⁺) + E λ_S(ξ⁻))`. -/
theorem outerLIntegral_prod_le_sum_layer (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → Fin n → T → ℝ) (Q : Measure (Fin n → ℝ)) [SFinite Q] :
    outerLIntegral (μ.prod Q) (fun p => ⨆ t, ‖∑ i, p.2 i * Z p.1 i t‖ₑ) ≤
      ∑ S, subsetSupMean μ Z S * (meanLayerMass Q (fun x => max x 0) S +
        meanLayerMass Q (fun x => max (-x) 0) S) := by
  set L : Finset (Fin n) → (Fin n → ℝ) → ℝ≥0∞ :=
    fun S ξ => layerMass (posWeights ξ) S + layerMass (negWeights ξ) S with hL
  set b : Finset (Fin n) → Ω → ℝ≥0∞ := fun S ω => ⨆ t, ‖∑ i ∈ S, Z ω i t‖ₑ with hb
  set U : Ω × (Fin n → ℝ) → ℝ≥0∞ := fun p => ∑ S, measurableCover μ (b S) p.1 * L S p.2
    with hU
  have hUm : Measurable U := Finset.measurable_sum _ fun S _ =>
    ((measurable_measurableCover μ (b S)).comp measurable_fst).mul
      ((measurable_layerMass_parts S).comp measurable_snd)
  have hTU : ∀ p : Ω × (Fin n → ℝ), (⨆ t, ‖∑ i, p.2 i * Z p.1 i t‖ₑ) ≤ U p := by
    intro p
    refine (iSup_enorm_sum_mul_le_layer_parts p.2 (Z p.1)).trans
      (Finset.sum_le_sum fun S _ => ?_)
    rw [mul_comm]
    exact mul_le_mul_left (le_measurableCover μ (b S) p.1) _
  calc outerLIntegral (μ.prod Q) (fun p => ⨆ t, ‖∑ i, p.2 i * Z p.1 i t‖ₑ)
      ≤ ∫⁻ p, U p ∂(μ.prod Q) := outerLIntegral_le_lintegral hUm hTU
    _ = ∑ S, (∫⁻ ω, measurableCover μ (b S) ω ∂μ) * ∫⁻ ξ, L S ξ ∂Q := by
        have hm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
            Measurable fun p : Ω × (Fin n → ℝ) => measurableCover μ (b S) p.1 * L S p.2 :=
          fun S _ => ((measurable_measurableCover μ (b S)).comp measurable_fst).mul
            ((measurable_layerMass_parts S).comp measurable_snd)
        rw [lintegral_finsetSum _ hm]
        exact Finset.sum_congr rfl fun S _ => lintegral_prod_mul
          (measurable_measurableCover μ (b S)).aemeasurable
          (measurable_layerMass_parts S).aemeasurable
    _ = _ := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← outerLIntegral_eq_lintegral_measurableCover]
        show outerLIntegral μ (b S) *
            ∫⁻ ξ, (layerMass (posWeights ξ) S + layerMass (negWeights ξ) S) ∂Q = _
        rw [lintegral_add_left (measurable_layerMass_pos S)]
        rfl

/-- **The measurable majorant, fixed processes**:
`E*_Q ‖∑ᵢ ξᵢ Zᵢ‖_T ≤ ∑_S ‖∑_{i ∈ S} Zᵢ‖_T (E λ_S(ξ⁺) + E λ_S(ξ⁻))`. -/
theorem outerLIntegral_le_sum_layer (Z : Fin n → T → ℝ) (Q : Measure (Fin n → ℝ)) :
    outerLIntegral Q (fun ξ => ⨆ t, ‖∑ i, ξ i * Z i t‖ₑ) ≤
      ∑ S, (⨆ t, ‖∑ i ∈ S, Z i t‖ₑ) * (meanLayerMass Q (fun x => max x 0) S +
        meanLayerMass Q (fun x => max (-x) 0) S) := by
  have hUm : Measurable fun ξ : Fin n → ℝ => ∑ S, (⨆ t, ‖∑ i ∈ S, Z i t‖ₑ) *
      (layerMass (posWeights ξ) S + layerMass (negWeights ξ) S) :=
    Finset.measurable_sum _ fun S _ => (measurable_layerMass_parts S).const_mul _
  refine (outerLIntegral_le_lintegral hUm fun ξ => ?_).trans (le_of_eq ?_)
  · refine (iSup_enorm_sum_mul_le_layer_parts ξ Z).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun S _ => mul_comm _ _
  · rw [lintegral_finsetSum _ fun S _ => (measurable_layerMass_parts S).const_mul _]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [lintegral_const_mul _ (measurable_layerMass_parts S),
      lintegral_add_left (measurable_layerMass_pos S)]
    rfl

/-- `‖n^{-1/2} z‖_T = n^{-1/2} ‖z‖_T` for `n ≥ 1`. -/
theorem iSup_enorm_inv_sqrt_mul {f : T → ℝ} (hn : 0 < n) :
    (⨆ t, ‖(√(n : ℝ))⁻¹ * f t‖ₑ) = (ENNReal.ofReal √(n : ℝ))⁻¹ * ⨆ t, ‖f t‖ₑ := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun t => ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hs),
    ENNReal.ofReal_inv_of_pos hs]

theorem firstTermConst_subsetSupMean (μ : Measure Ω) (Z : Ω → Fin n → T → ℝ) (n₀ : ℕ) :
    firstTermConst (subsetSupMean μ Z) n₀ = ((n₀ - 1 : ℕ) : ℝ≥0∞) *
      ((n : ℝ≥0∞)⁻¹ * ∑ j, outerLIntegral μ fun ω => ⨆ t, ‖Z ω j t‖ₑ) := by
  simp [firstTermConst, subsetSupMean]

theorem blockMax_subsetSupMean (μ : Measure Ω) (Z : Ω → Fin n → T → ℝ) (n₀ : ℕ) :
    blockMax (subsetSupMean μ Z) n₀ = ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
      unifAvg fun R : Equiv.Perm (Fin n) =>
        outerLIntegral μ fun ω => ⨆ t, ‖∑ i ∈ midSeg n (n₀ - 1) k, Z ω (R i) t‖ₑ := by
  simp [blockMax, subsetSupMean, Finset.sum_map]

/-- **Lemma 3.7.7, second inequality** (van der Vaart and Wellner (2023), p. 499): for
processes `Z₁, …, Zₙ` on `(Ω, μ)` indexed by an arbitrary set `T`, an exchangeable weight law
`Q` independent of them (the product `μ ⊗ Q`), any `n₀` and any coordinate `i₀`,
`E*‖n^{-1/2} ∑ᵢ ξᵢ Zᵢ‖_T ≤ 2 (n₀ − 1) n⁻¹ ∑ᵢ E*‖Zᵢ‖_T E maxᵢ |ξᵢ| / √n
  + 2 ‖ξ_{i₀}‖_{2,1} max_{n₀ ≤ k ≤ n} k^{-1/2} E_R E*‖∑_{i = n₀}^{k} Z_{Rᵢ}‖_T`.
The sum `∑_{i = n₀}^{k}` is over the positions `n₀ − 1 ≤ i < k` counted from `0`, and `R` is
uniform on `Equiv.Perm (Fin n)`. The book assumes `1 ≤ n₀ ≤ n`; the bound holds for every `n₀`
(for `n₀ = 0` it is the case `n₀ = 1`, and for `n₀ > n` the maximum is `0`). No measurability of
`Z` is assumed. -/
theorem outerLIntegral_exchMultiplier_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → Fin n → T → ℝ) {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hQ : IsExchangeableLaw Q) (n₀ : ℕ) (i₀ : Fin n) :
    outerLIntegral (μ.prod Q) (fun p => ⨆ t, ‖(√(n : ℝ))⁻¹ * ∑ i, p.2 i * Z p.1 i t‖ₑ) ≤
      2 * (((n₀ - 1 : ℕ) : ℝ≥0∞) *
          ((n : ℝ≥0∞)⁻¹ * ∑ j, outerLIntegral μ fun ω => ⨆ t, ‖Z ω j t‖ₑ)) *
          ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q) +
        2 * lorentzNorm (Q.map fun ξ => ξ i₀) 2 *
          ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
            unifAvg fun R : Equiv.Perm (Fin n) =>
              outerLIntegral μ fun ω => ⨆ t, ‖∑ i ∈ midSeg n (n₀ - 1) k, Z ω (R i) t‖ₑ := by
  rw [← firstTermConst_subsetSupMean, ← blockMax_subsetSupMean]
  simp_rw [iSup_enorm_inv_sqrt_mul (Fin.pos i₀)]
  exact (outerLIntegral_const_mul_le _ _).trans ((mul_le_mul_right
    (outerLIntegral_prod_le_sum_layer μ Z Q) _).trans
    (sum_mul_meanLayerMass_parts_le_lintegral_max hQ (subsetSupMean_empty μ Z)
      (fun _ _ h => subsetSupMean_union_le μ Z h) n₀ i₀))

/-- **Lemma 3.7.7, second inequality, nonnegative weights** (p. 499, last sentence): if
`ξᵢ ≥ 0` almost surely, the constants `2` can be deleted. -/
theorem outerLIntegral_exchMultiplier_le_of_nonneg (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → Fin n → T → ℝ) {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hQ : IsExchangeableLaw Q) (hξ : ∀ᵐ ξ ∂Q, ∀ i, 0 ≤ ξ i) (n₀ : ℕ) (i₀ : Fin n) :
    outerLIntegral (μ.prod Q) (fun p => ⨆ t, ‖(√(n : ℝ))⁻¹ * ∑ i, p.2 i * Z p.1 i t‖ₑ) ≤
      (((n₀ - 1 : ℕ) : ℝ≥0∞) *
          ((n : ℝ≥0∞)⁻¹ * ∑ j, outerLIntegral μ fun ω => ⨆ t, ‖Z ω j t‖ₑ)) *
          ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q) +
        lorentzNorm (Q.map fun ξ => ξ i₀) 2 *
          ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
            unifAvg fun R : Equiv.Perm (Fin n) =>
              outerLIntegral μ fun ω => ⨆ t, ‖∑ i ∈ midSeg n (n₀ - 1) k, Z ω (R i) t‖ₑ := by
  rw [← firstTermConst_subsetSupMean, ← blockMax_subsetSupMean]
  simp_rw [iSup_enorm_inv_sqrt_mul (Fin.pos i₀)]
  exact (outerLIntegral_const_mul_le _ _).trans ((mul_le_mul_right
    (outerLIntegral_prod_le_sum_layer μ Z Q) _).trans
    (sum_mul_meanLayerMass_parts_le_lintegral_max_of_nonneg hQ hξ (subsetSupMean_empty μ Z)
      (fun _ _ h => subsetSupMean_union_le μ Z h) n₀ i₀))

/-- `‖∑_{i ∈ S} Zᵢ‖_T` for fixed processes is subadditive over disjoint unions. -/
theorem iSup_enorm_sum_union_le (Z : Fin n → T → ℝ) {A B : Finset (Fin n)} (h : Disjoint A B) :
    (⨆ t, ‖∑ i ∈ A ∪ B, Z i t‖ₑ) ≤ (⨆ t, ‖∑ i ∈ A, Z i t‖ₑ) + ⨆ t, ‖∑ i ∈ B, Z i t‖ₑ := by
  refine iSup_le fun t => ?_
  rw [Finset.sum_union h]
  exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun t => ‖∑ i ∈ A, Z i t‖ₑ) t)
    (le_iSup (fun t => ‖∑ i ∈ B, Z i t‖ₑ) t))

/-- **Lemma 3.7.7, first inequality** (van der Vaart and Wellner (2023), p. 499): for fixed
processes `Z₁, …, Zₙ` indexed by an arbitrary set `T`, an exchangeable weight law `Q`, any `n₀`
and any coordinate `i₀`,
`E*_ξ ‖n^{-1/2} ∑ᵢ ξᵢ Zᵢ‖_T ≤ 2 (n₀ − 1) n⁻¹ ∑ᵢ ‖Zᵢ‖_T E maxᵢ |ξᵢ| / √n
  + 2 ‖ξ_{i₀}‖_{2,1} max_{n₀ ≤ k ≤ n} k^{-1/2} E_R ‖∑_{i = n₀}^{k} Z_{Rᵢ}‖_T`,
with the conventions of `outerLIntegral_exchMultiplier_le`. -/
theorem outerLIntegral_exchMultiplier_fixed_le (Z : Fin n → T → ℝ) {Q : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure Q] (hQ : IsExchangeableLaw Q) (n₀ : ℕ) (i₀ : Fin n) :
    outerLIntegral Q (fun ξ => ⨆ t, ‖(√(n : ℝ))⁻¹ * ∑ i, ξ i * Z i t‖ₑ) ≤
      2 * (((n₀ - 1 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * ∑ j, ⨆ t, ‖Z j t‖ₑ)) *
          ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q) +
        2 * lorentzNorm (Q.map fun ξ => ξ i₀) 2 *
          ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
            unifAvg fun R : Equiv.Perm (Fin n) =>
              ⨆ t, ‖∑ i ∈ midSeg n (n₀ - 1) k, Z (R i) t‖ₑ := by
  have hC : firstTermConst (fun S => ⨆ t, ‖∑ i ∈ S, Z i t‖ₑ) n₀ =
      ((n₀ - 1 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * ∑ j, ⨆ t, ‖Z j t‖ₑ) := by
    simp [firstTermConst]
  have hM : blockMax (fun S => ⨆ t, ‖∑ i ∈ S, Z i t‖ₑ) n₀ =
      ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
        unifAvg fun R : Equiv.Perm (Fin n) =>
          ⨆ t, ‖∑ i ∈ midSeg n (n₀ - 1) k, Z (R i) t‖ₑ := by
    simp [blockMax, Finset.sum_map]
  rw [← hC, ← hM]
  simp_rw [iSup_enorm_inv_sqrt_mul (Fin.pos i₀)]
  exact (outerLIntegral_const_mul_le _ _).trans ((mul_le_mul_right
    (outerLIntegral_le_sum_layer Z Q) _).trans
    (sum_mul_meanLayerMass_parts_le_lintegral_max hQ (by simp)
      (fun _ _ h => iSup_enorm_sum_union_le Z h) n₀ i₀))

/-- **Lemma 3.7.7, first inequality, nonnegative weights**: if `ξᵢ ≥ 0` almost surely, the
constants `2` can be deleted. -/
theorem outerLIntegral_exchMultiplier_fixed_le_of_nonneg (Z : Fin n → T → ℝ)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q] (hQ : IsExchangeableLaw Q)
    (hξ : ∀ᵐ ξ ∂Q, ∀ i, 0 ≤ ξ i) (n₀ : ℕ) (i₀ : Fin n) :
    outerLIntegral Q (fun ξ => ⨆ t, ‖(√(n : ℝ))⁻¹ * ∑ i, ξ i * Z i t‖ₑ) ≤
      (((n₀ - 1 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * ∑ j, ⨆ t, ‖Z j t‖ₑ)) *
          ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Q) +
        lorentzNorm (Q.map fun ξ => ξ i₀) 2 *
          ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
            unifAvg fun R : Equiv.Perm (Fin n) =>
              ⨆ t, ‖∑ i ∈ midSeg n (n₀ - 1) k, Z (R i) t‖ₑ := by
  have hC : firstTermConst (fun S => ⨆ t, ‖∑ i ∈ S, Z i t‖ₑ) n₀ =
      ((n₀ - 1 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * ∑ j, ⨆ t, ‖Z j t‖ₑ) := by
    simp [firstTermConst]
  have hM : blockMax (fun S => ⨆ t, ‖∑ i ∈ S, Z i t‖ₑ) n₀ =
      ⨆ k ∈ Finset.Icc n₀ n, (ENNReal.ofReal √(k : ℝ))⁻¹ *
        unifAvg fun R : Equiv.Perm (Fin n) =>
          ⨆ t, ‖∑ i ∈ midSeg n (n₀ - 1) k, Z (R i) t‖ₑ := by
    simp [blockMax, Finset.sum_map]
  rw [← hC, ← hM]
  simp_rw [iSup_enorm_inv_sqrt_mul (Fin.pos i₀)]
  exact (outerLIntegral_const_mul_le _ _).trans ((mul_le_mul_right
    (outerLIntegral_le_sum_layer Z Q) _).trans
    (sum_mul_meanLayerMass_parts_le_lintegral_max_of_nonneg hQ hξ (by simp)
      (fun _ _ h => iSup_enorm_sum_union_le Z h) n₀ i₀))

end Main

/-! ### Non-vacuity -/

section Examples

/-- A point mass at a constant weight vector is exchangeable. -/
theorem isExchangeableLaw_dirac_const (a : ℝ) :
    IsExchangeableLaw (Measure.dirac (fun _ : Fin n => a)) := fun σ => by
  show Measure.map (compPermEquiv σ) _ = _
  rw [Measure.map_dirac' (compPermEquiv σ).measurable]
  rfl

/-- Both inequalities apply to i.i.d. Rademacher weights (exchangeable by
`isExchangeableLaw_pi`) and arbitrary processes. -/
example {T : Type*} (Z : Fin 3 → T → ℝ) :=
  outerLIntegral_exchMultiplier_fixed_le Z (isExchangeableLaw_pi radLaw) 2 (0 : Fin 3)

example {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → T → ℝ) :=
  outerLIntegral_exchMultiplier_le μ Z (isExchangeableLaw_pi radLaw) 2 (0 : Fin 3)

/-- The nonnegative forms apply to the constant weights `ξᵢ = 1`, for which the left side is
`E*‖n^{-1/2} ∑ᵢ Zᵢ‖_T`. -/
example {T : Type*} (Z : Fin 3 → T → ℝ) :=
  outerLIntegral_exchMultiplier_fixed_le_of_nonneg Z (isExchangeableLaw_dirac_const 1)
    (by rw [ae_dirac_eq]; exact Filter.eventually_pure.2 fun _ => zero_le_one :
      ∀ᵐ ξ ∂Measure.dirac (fun _ : Fin 3 => (1 : ℝ)), ∀ i, 0 ≤ ξ i) 2 (0 : Fin 3)

example {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → T → ℝ) :=
  outerLIntegral_exchMultiplier_le_of_nonneg μ Z (isExchangeableLaw_dirac_const 1)
    (by rw [ae_dirac_eq]; exact Filter.eventually_pure.2 fun _ => zero_le_one :
      ∀ᵐ ξ ∂Measure.dirac (fun _ : Fin 3 => (1 : ℝ)), ∀ i, 0 ≤ ξ i) 2 (0 : Fin 3)

end Examples

end EmpiricalProcess
