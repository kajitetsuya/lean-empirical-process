/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.OuterCoordinates
import EmpiricalProcess.Probability.HoffmannJorgensen

/-!
# Ottaviani, Lévy and Hoffmann-Jørgensen inequalities in outer-probability form

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §A.1
"Inequalities" (pp. 595–598), for possibly nonmeasurable processes, with outer probabilities
`P*`, as the book states them.

## Setting

As in the book (p. 595), the processes `X_1, X_2, …` take values in an additive group `E` (the
book's `ℓ^∞(T)`-type space of sample paths) with a "norm" `N : E → [0, ∞]` (the book's
`‖x‖ = sup_t |x(t)|` over an arbitrary index set `T`); `IsNormLike N` records the properties
used: `N 0 = 0`, the triangle inequality, `N (-x) = N x` and `N (x + x) = 2 N x`.
`isNormLike_supNorm` shows that `supNorm` on `T → ℝ` satisfies it for every index set `T`, with
no countability. No measurability of `N`, of `E`, or of the processes is assumed. Partial sums
`S_k = X_1 + ⋯ + X_k`, `max_{k ≤ n} ‖S_k‖` and `max_{k ≤ n} ‖X_k‖` are the library's
`partialSum`, `maxSum` and `maxTerm` (`X 0` is unused).

Independence is the book's (p. 595): the underlying space is a product probability space
`∏_c (Ω c, P c)` (`Measure.infinitePi P`, for an arbitrary index type `κ`), and `X_i` depends on
its own coordinates only. Here the coordinates are grouped by a labelling `block : κ → ℕ` and
`X_i` depends only on the coordinates `c` with `block c = i`
(`DependsOn (X i) {c | block c = i}`). The book's case, `X_i` a function of the `i`th coordinate
of `∏_{i ≥ 1} Ω_i`, is `κ = ℕ`, `block = id`; see `ottaviani_outer_coord`. Outer probabilities
are Mathlib's measures of arbitrary sets, which are outer measures.

Symmetry (p. 595) is `IsSignSymmetricUpTo μ X n`: for every set `s ⊆ {1, …, n}` there is a
measure-preserving measurable bijection `ψ` of the underlying space with `X_i ∘ ψ = -X_i` for
`i ∈ s` and `X_i ∘ ψ = X_i` for the other `i ∈ {1, …, n}`; `IsSignSymmetric μ X` (the same for
every finite `s` and every `i`) is a sufficient condition. The book reads symmetry of
nonmeasurable independent processes as "outer probabilities remain the same if one or more
`X_i` are replaced by `-X_i`" and gives as example the case `Ω_i = 𝒳_i × 𝒳_i`,
`X_i(x₁, x₂) = Z_i(x₁) - Z_i(x₂)` (footnote, p. 595); this example satisfies `IsSignSymmetric`
(`isSignSymmetric_sub_swap`). The hypothesis is strictly stronger than the book's reading, which
it implies (`IsSignSymmetric.measure_setOf_eq`); the docstring of `IsSignSymmetric` gives a
counterexample and the reason the literal reading is not used. For measurable processes the
book's symmetry (equality in law) suffices: `levy_maxSum`, `levy_maxTerm` and
`hoffmannJorgensen_symm`. Lévy's inequalities need no independence beyond the symmetry
hypothesis and hold on any finite measure space.

## Main results

* **Proposition A.1.1** (Ottaviani's inequality, p. 595): `ottaviani_outer` (multiplied-out form,
  as proved in the book), `ottaviani_outer_div` (the book's quotient form) and
  `ottaviani_outer_coord` (the book's coordinate setting); for a block `Y_a, …, Y_{a+L-1}` of a
  sequence, `ottaviani_outer_Ico` and `measure_lt_sup_le_two_mul_outer` (the outer form of the
  block inequality used in the proof of Theorem 2.12.1, pp. 317–318).
* **Proposition A.1.2** (Lévy's inequalities, p. 596): `levy_maxSum_outer`, `levy_maxTerm_outer`,
  and the reversed form used in the proof of A.1.4, `levy_reverse_outer`.
* **Proposition A.1.4** (Hoffmann-Jørgensen inequalities, p. 597): `hoffmannJorgensen_outer`
  (general processes) and `hoffmannJorgensen_outer_symm` (symmetric processes), the latter
  through `hoffmannJorgensen_outer_split`, the intermediate inequality of the proof (p. 598)
  `P*(‖S_n‖ > 2λ + η) ≤ P*(max_k ‖X_k‖ > η) + P*(max_k ‖S_k‖ > λ) P*(max_k ‖S_n - S_k‖ > λ)`,
  which needs no symmetry.

## Deviations from the book

* Thresholds `λ, μ, η` range over `[0, ∞]`; the book's positivity is not needed. In the
  quotient form of A.1.1 the hypothesis `max_k P*(‖S_n - S_k‖ > μ) < 1` (left implicit in the
  book) makes the denominator nonzero.
* The proofs follow the book's, with the measurable covers `‖S_j‖*` replaced by measurable
  covers of the events `{‖S_j‖ > c}` that are measurable for the σ-algebra of the coordinates
  on which `S_j` depends (`exists_coordSigma_cover`). This makes precise the book's step
  "`‖S_n - S_k‖*` is independent of `‖S_1‖*, …, ‖S_k‖*`".
* Symmetry is `IsSignSymmetricUpTo` (see above), strictly stronger than the book's reading,
  which it implies (`IsSignSymmetric.measure_setOf_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EmpiricalProcess

/-! ### The norm -/

section Norm

variable {E : Type*} [AddCommGroup E]

/-- The algebraic properties of the book's `‖x‖ = sup_t |x(t)|` (van der Vaart and Wellner
(2023), §A.1, p. 595) used in §A.1, for an `ℝ≥0∞`-valued function `N` on an additive group `E`:
`N 0 = 0`, the triangle inequality, `N (-x) = N x`, and `N (x + x) = 2 N x`. Unlike
`IsSupNormLike`, no measurability is required; this is the setting of nonmeasurable processes
and outer probabilities. -/
structure IsNormLike (N : E → ℝ≥0∞) : Prop where
  map_zero : N 0 = 0
  add_le : ∀ x y, N (x + y) ≤ N x + N y
  neg : ∀ x, N (-x) = N x
  add_self : ∀ x, N (x + x) = 2 * N x

variable {N : E → ℝ≥0∞}

theorem IsSupNormLike.isNormLike [MeasurableSpace E] (hN : IsSupNormLike N) : IsNormLike N :=
  ⟨hN.map_zero, hN.add_le, hN.neg, hN.add_self⟩

theorem IsNormLike.sub_le (hN : IsNormLike N) (x y : E) : N (x - y) ≤ N x + N y := by
  rw [sub_eq_add_neg]
  exact (hN.add_le _ _).trans_eq (by rw [hN.neg])

/-- If `a + a = b + d` and `c < N a`, then `c < N b` or `c < N d`. -/
theorem IsNormLike.lt_or_lt (hN : IsNormLike N) {a b d : E} (h : a + a = b + d) {c : ℝ≥0∞}
    (hc : c < N a) : c < N b ∨ c < N d := by
  by_contra! h'
  have h2 : 2 * N a ≤ 2 * c := by
    rw [← hN.add_self, h, two_mul]
    exact (hN.add_le _ _).trans (add_le_add h'.1 h'.2)
  exact absurd ((ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2)
    (not_le.2 hc)

/-- The supremum norm `sup_t |x t|` over an arbitrary index set `T` (not necessarily countable)
has the properties `IsNormLike` (van der Vaart and Wellner (2023), §A.1, p. 595). -/
theorem isNormLike_supNorm {T : Type*} : IsNormLike (supNorm (T := T)) where
  map_zero := by simp [supNorm]
  add_le x y := iSup_le fun t => (eNorm_add_le _ _).trans
    (add_le_add (le_iSup (fun t => ‖x t‖ₑ) t) (le_iSup (fun t => ‖y t‖ₑ) t))
  neg x := by simp [supNorm]
  add_self x := by
    have h2 : ‖(2 : ℝ)‖ₑ = 2 := by
      rw [Real.eNorm_eq_ofReal (by norm_num)]
      exact ENNReal.ofReal_ofNat 2
    simp only [supNorm, Pi.add_apply, ← two_mul, eNorm_mul, h2, ENNReal.mul_iSup]

end Norm

/-! ### Elementary facts on partial sums and sign flips -/

section Sums

variable {Ω E : Type*} [AddCommGroup E] {N : E → ℝ≥0∞} {X : ℕ → Ω → E}

theorem setOf_lt_maxSum (N : E → ℝ≥0∞) (X : ℕ → Ω → E) (n : ℕ) (c : ℝ≥0∞) :
    {ω | c < maxSum N X n ω} = ⋃ k ∈ Icc 1 n, {ω | c < N (partialSum X k ω)} := by
  ext ω; simp [maxSum, Finset.lt_sup_iff]

omit [AddCommGroup E] in
theorem setOf_lt_maxTerm (N : E → ℝ≥0∞) (X : ℕ → Ω → E) (n : ℕ) (c : ℝ≥0∞) :
    {ω | c < maxTerm N X n ω} = ⋃ k ∈ Icc 1 n, {ω | c < N (X k ω)} := by
  ext ω; simp [maxTerm, Finset.lt_sup_iff]

/-- Summing a sequence with the signs of the coordinates in `s` flipped:
`∑_{i ∈ t} ±y_i = ∑_{i ∈ t \ s} y_i - ∑_{i ∈ t ∩ s} y_i`. -/
theorem sum_ite_neg (t s : Finset ℕ) (y : ℕ → E) :
    ∑ i ∈ t, (if i ∈ s then -y i else y i) = ∑ i ∈ t \ s, y i - ∑ i ∈ t ∩ s, y i := by
  rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_neg_distrib]
  abel

/-- `∑_{i ∈ t} y_i + ∑_{i ∈ t} ±y_i = 2 ∑_{i ∈ t \ s} y_i` (signs flipped on `s`). -/
theorem sum_add_sum_ite_neg (t s : Finset ℕ) (y : ℕ → E) :
    ∑ i ∈ t, y i + ∑ i ∈ t, (if i ∈ s then -y i else y i) =
      ∑ i ∈ t \ s, y i + ∑ i ∈ t \ s, y i := by
  rw [sum_ite_neg, ← sum_inter_add_sum_sdiff t s]
  abel

theorem norm_partialSum_prev_le (hN : IsNormLike N) {C : ℕ → Set Ω} {k : ℕ} {c : ℝ≥0∞}
    {ω : Ω} (hk : 1 ≤ k) (hC : ∀ j, {ω | c < N (partialSum X j ω)} ⊆ C j)
    (hω : ω ∈ firstHit C k) : N (partialSum X (k - 1) ω) ≤ c := by
  rcases eq_or_lt_of_le hk with h | h
  · rw [← h]; simp [partialSum_zero, hN.map_zero]
  · exact not_lt.1 fun hlt => notMem_of_mem_firstHit hω (by omega) (by omega) (hC _ hlt)

end Sums

/-! ### Symmetry -/

section Symm

variable {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]

/-- **Symmetry of possibly nonmeasurable processes** (van der Vaart and Wellner (2023), §A.1,
p. 595): for every finite set `s` of indices there is a measure-preserving measurable bijection
`ψ` of the underlying space with `X_i ∘ ψ = -X_i` for `i ∈ s` and `X_i ∘ ψ = X_i` for `i ∉ s`.
It holds in the book's example (footnote, p. 595), see `isSignSymmetric_sub_swap`.

It is strictly stronger than the book's reading "outer probabilities remain the same if one or
more `X_i` are replaced by `-X_i`", which it implies (`IsSignSymmetric.measure_setOf_eq`: a
measure-preserving measurable bijection preserves outer measures). Counterexample to the
converse: on `{a, b, c}` with probabilities `(1/2, 1/4, 1/4)` (all subsets measurable) let
`X(a) = 1` and `X(b) = X(c) = -1`. Then `X` and `-X` have the same law, but a measure-preserving
bijection must fix `a` (the only point of mass `1/2`), so none turns `X` into `-X`. For
measurable processes the book's symmetry (equality in law, with independence) suffices and the
measurable versions apply: `levy_maxSum`, `levy_maxTerm`, `hoffmannJorgensen_symm`.

The literal reading is not used because the book's proof of Lévy's inequality (p. 596) needs
`P(A_k, ‖T_n‖* > λ) = P(A_k, ‖S_n‖* > λ)` for the first-passage events `A_k`, which are built
from measurable covers and are not events defined through the `X_i` alone. Equality of outer
probabilities of events defined through the `X_i` does not give this: outer measure is not
additive over disjoint nonmeasurable sets, so it cannot be split along the first-passage
decomposition. A measure-preserving bijection transports the measurable covers as well. -/
def IsSignSymmetric (μ : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ s : Finset ℕ, ∃ ψ : Ω ≃ᵐ Ω, MeasurePreserving ψ μ μ ∧
    ∀ i ω, X i (ψ ω) = if i ∈ s then -X i ω else X i ω

/-- **Symmetry of `X_1, …, X_n`**, the hypothesis of the outer Lévy and symmetric
Hoffmann-Jørgensen inequalities: for every `s ⊆ {1, …, n}` there is a measure-preserving
measurable bijection `ψ` with `X_i ∘ ψ = -X_i` for `i ∈ s` and `X_i ∘ ψ = X_i` for the other
`i ∈ {1, …, n}`. Nothing is required of `X_0` or of `X_i`, `i > n` (they may as well be `0`).
`IsSignSymmetric` implies it for every `n` (`IsSignSymmetric.upTo`). Like `IsSignSymmetric`, it
is stronger than the book's reading of symmetry (see `IsSignSymmetric`). -/
def IsSignSymmetricUpTo (μ : Measure Ω) (X : ℕ → Ω → E) (n : ℕ) : Prop :=
  ∀ s : Finset ℕ, s ⊆ Icc 1 n → ∃ ψ : Ω ≃ᵐ Ω, MeasurePreserving ψ μ μ ∧
    ∀ i ∈ Icc 1 n, ∀ ω, X i (ψ ω) = if i ∈ s then -X i ω else X i ω

theorem IsSignSymmetric.upTo {μ : Measure Ω} {X : ℕ → Ω → E} (h : IsSignSymmetric μ X)
    (n : ℕ) : IsSignSymmetricUpTo μ X n := fun s _ => by
  obtain ⟨ψ, hψ, hX⟩ := h s
  exact ⟨ψ, hψ, fun i _ ω => hX i ω⟩

omit [MeasurableSpace Ω] in
/-- Partial sums after a sign flip on `s` of the first `n` processes. -/
theorem partialSum_comp_flip {X : ℕ → Ω → E} {ψ : Ω → Ω} {s : Finset ℕ} {n : ℕ}
    (h : ∀ i ∈ Icc 1 n, ∀ ω, X i (ψ ω) = if i ∈ s then -X i ω else X i ω) (ω : Ω) :
    partialSum X n (ψ ω) = ∑ i ∈ Ioc 0 n, (if i ∈ s then -X i ω else X i ω) :=
  sum_congr rfl fun i hi => h i (mem_Icc.2 ⟨(mem_Ioc.1 hi).1, (mem_Ioc.1 hi).2⟩) ω

/-- `IsSignSymmetric` gives the book's reading of symmetry: the outer probability of any event
defined through the processes is unchanged when the `X_i`, `i ∈ s`, are replaced by `-X_i`. -/
theorem IsSignSymmetric.measure_setOf_eq {μ : Measure Ω} {X : ℕ → Ω → E}
    (h : IsSignSymmetric μ X) (s : Finset ℕ) (p : (ℕ → E) → Prop) :
    μ {ω | p fun i => if i ∈ s then -X i ω else X i ω} = μ {ω | p fun i => X i ω} := by
  obtain ⟨ψ, hψ, hX⟩ := h s
  rw [← hψ.measure_preimage_equiv {ω | p fun i => X i ω}]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hX]

end Symm

/-! ### Lévy's inequalities -/

section Levy

variable {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] {μ : Measure Ω}
  {N : E → ℝ≥0∞} {X : ℕ → Ω → E}

/-- First-passage sets of measurable covers commute, up to null sets, with a measure-preserving
bijection that leaves the underlying sets invariant. -/
theorem preimage_firstHit_ae_eq [IsFiniteMeasure μ] {B : ℕ → Set Ω} {ψ : Ω ≃ᵐ Ω}
    (hψ : MeasurePreserving ψ μ μ) {k : ℕ} (hk : 1 ≤ k) (hB : ∀ j ∈ Icc 1 k, ψ ⁻¹' B j = B j) :
    ψ ⁻¹' firstHit (fun j => toMeasurable μ (B j)) k =ᵐ[μ]
      firstHit (fun j => toMeasurable μ (B j)) k := by
  have hcov : ∀ j ∈ Icc 1 k, ψ ⁻¹' toMeasurable μ (B j) =ᵐ[μ] toMeasurable μ (B j) := by
    intro j hj
    refine cover_ae_eq (B := B j) ?_ (ψ.measurable (measurableSet_toMeasurable _ _)) ?_
      (subset_toMeasurable _ _) (measurableSet_toMeasurable _ _) (measure_toMeasurable _)
    · intro ω hω
      rw [← hB j hj] at hω
      exact subset_toMeasurable μ (B j) hω
    · rw [hψ.measure_preimage_equiv, measure_toMeasurable]
  have hall : ∀ᵐ ω ∂μ, ∀ j ∈ Icc 1 k,
      (ω ∈ ψ ⁻¹' toMeasurable μ (B j) ↔ ω ∈ toMeasurable μ (B j)) :=
    (Filter.eventually_all_finset _).2 fun j hj => Filter.eventuallyEqSet_iff.1 (hcov j hj)
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hall] with ω hω
  simp only [firstHit, Set.preimage_sdiff, Set.preimage_iUnion, Set.mem_sdiff, Set.mem_iUnion,
    exists_prop]
  rw [hω k (mem_Icc.2 ⟨hk, le_rfl⟩)]
  refine and_congr_right' (not_congr (exists_congr fun j => and_congr_right fun hj' => ?_))
  exact hω j (mem_Icc.2 ⟨(mem_Ico.1 hj').1, (mem_Ico.1 hj').2.le⟩)

/-- **The common core of Lévy's inequalities** in outer form (van der Vaart and Wellner (2023),
proof of Proposition A.1.2, p. 596): let `B_1, …, B_n` and `D` be arbitrary sets and, for each
`k`, `ψ_k` a measure-preserving measurable bijection that leaves `B_1, …, B_k` invariant, with
`B_k ⊆ D ∪ ψ_k⁻¹(D)`. Then `μ*(⋃_k B_k) ≤ 2 μ*(D)`. -/
theorem levy_outer_core [IsFiniteMeasure μ] (n : ℕ) (B : ℕ → Set Ω) (D : Set Ω)
    (ψ : ℕ → Ω ≃ᵐ Ω) (hψ : ∀ k, MeasurePreserving (ψ k) μ μ)
    (hBψ : ∀ k ∈ Icc 1 n, ∀ j ∈ Icc 1 k, ψ k ⁻¹' B j = B j)
    (hBD : ∀ k ∈ Icc 1 n, B k ⊆ D ∪ ψ k ⁻¹' D) :
    μ (⋃ k ∈ Icc 1 n, B k) ≤ 2 * μ D := by
  set B' : ℕ → Set Ω := fun j => toMeasurable μ (B j)
  have hB' : ∀ j, MeasurableSet (B' j) := fun j => measurableSet_toMeasurable _ _
  set A := firstHit B'
  set D' := toMeasurable μ D
  have hD' : MeasurableSet D' := measurableSet_toMeasurable _ _
  have hstep : ∀ k ∈ Icc 1 n, μ (A k) ≤ 2 * μ (D' ∩ A k) := by
    intro k hk
    have hA : MeasurableSet (A k) := measurableSet_firstHit fun j _ => hB' j
    have hAψ := preimage_firstHit_ae_eq (hψ k) (B := B) (mem_Icc.1 hk).1 (hBψ k hk)
    have hflip : μ (A k ∩ ψ k ⁻¹' D') = μ (D' ∩ A k) := by
      calc μ (A k ∩ ψ k ⁻¹' D') = μ (ψ k ⁻¹' A k ∩ ψ k ⁻¹' D') :=
            measure_congr (hAψ.symm.inter (Filter.EventuallyEqSet.refl _ _))
        _ = μ (D' ∩ A k) := by
            rw [← Set.preimage_inter, (hψ k).measure_preimage_equiv, Set.inter_comm]
    have hM : MeasurableSet (D' ∪ ψ k ⁻¹' D') := hD'.union ((ψ k).measurable hD')
    have hnull : μ (B' k \ (D' ∪ ψ k ⁻¹' D')) = 0 :=
      measure_toMeasurable_diff_eq_zero hM ((hBD k hk).trans
        (Set.union_subset_union (subset_toMeasurable _ _)
          (Set.preimage_mono (subset_toMeasurable _ _))))
    have hsub : A k ⊆ ((D' ∩ A k) ∪ (A k ∩ ψ k ⁻¹' D')) ∪ (B' k \ (D' ∪ ψ k ⁻¹' D')) := by
      intro ω hω
      by_cases h1 : ω ∈ D'
      · exact Or.inl (Or.inl ⟨h1, hω⟩)
      by_cases h2 : ω ∈ ψ k ⁻¹' D'
      · exact Or.inl (Or.inr ⟨hω, h2⟩)
      exact Or.inr ⟨firstHit_subset _ _ hω, by rintro (h | h); exacts [h1 h, h2 h]⟩
    calc μ (A k) ≤ μ (((D' ∩ A k) ∪ (A k ∩ ψ k ⁻¹' D')) ∪ (B' k \ (D' ∪ ψ k ⁻¹' D'))) :=
          measure_mono hsub
      _ ≤ μ (D' ∩ A k) + μ (A k ∩ ψ k ⁻¹' D') + μ (B' k \ (D' ∪ ψ k ⁻¹' D')) :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = 2 * μ (D' ∩ A k) := by rw [hnull, hflip, add_zero, two_mul]
  calc μ (⋃ k ∈ Icc 1 n, B k) ≤ μ (⋃ k ∈ Icc 1 n, A k) := by
        rw [iUnion_firstHit]
        exact measure_mono (Set.iUnion₂_mono fun j _ => subset_toMeasurable _ _)
    _ = ∑ k ∈ Icc 1 n, μ (A k) :=
        measure_biUnion_finset (pairwiseDisjoint_firstHit B' n)
          fun k _ => measurableSet_firstHit fun j _ => hB' j
    _ ≤ ∑ k ∈ Icc 1 n, 2 * μ (D' ∩ A k) := sum_le_sum hstep
    _ = 2 * μ (D' ∩ ⋃ k ∈ Icc 1 n, B' k) := by
        rw [← mul_sum, sum_measure_inter_firstHit μ hB' hD' n]
    _ ≤ 2 * μ D := by
        rw [← measure_toMeasurable D]
        gcongr
        exact Set.inter_subset_left

variable [IsFiniteMeasure μ]

/-- **Lévy's inequality** (van der Vaart and Wellner (2023), Proposition A.1.2, first inequality,
p. 596) for possibly nonmeasurable symmetric processes, with outer probabilities:
`P*(max_{k ≤ n} ‖S_k‖ > λ) ≤ 2 P*(‖S_n‖ > λ)`. Symmetry is `IsSignSymmetricUpTo` (stronger than
the book's reading, see `IsSignSymmetric`); no further independence and no measurability are
needed, and `λ ∈ [0, ∞]` is arbitrary (the book has `λ > 0`). -/
theorem levy_maxSum_outer (hN : IsNormLike N) {n : ℕ} (hX : IsSignSymmetricUpTo μ X n)
    (lam : ℝ≥0∞) :
    μ {ω | lam < maxSum N X n ω} ≤ 2 * μ {ω | lam < N (partialSum X n ω)} := by
  choose ψ hψ hψX using fun k : ℕ => hX (Ioc k n) fun i hi => by
    simp only [mem_Ioc, mem_Icc] at hi ⊢; omega
  rw [setOf_lt_maxSum]
  refine levy_outer_core n _ _ ψ hψ (fun k hk j hj => ?_) (fun k hk => ?_)
  · have hjk := (mem_Icc.1 hj).2
    have hkn := (mem_Icc.1 hk).2
    have hS : ∀ ω, partialSum X j (ψ k ω) = partialSum X j ω := fun ω => by
      show ∑ i ∈ Ioc 0 j, X i (ψ k ω) = ∑ i ∈ Ioc 0 j, X i ω
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Ioc.1 hi
      rw [hψX k i (mem_Icc.2 ⟨hi'.1, by omega⟩)]
      split_ifs with h
      · exfalso; have := (mem_Ioc.1 h).1; omega
      · rfl
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS]
  · intro ω hω
    have hkn := (mem_Icc.1 hk).2
    have hsum : partialSum X k ω + partialSum X k ω =
        partialSum X n ω + partialSum X n (ψ k ω) := by
      rw [partialSum_comp_flip (hψX k) ω]
      simp only [partialSum, seqSum]
      rw [sum_add_sum_ite_neg]
      have : Ioc 0 n \ Ioc k n = Ioc 0 k := by ext i; simp only [mem_sdiff, mem_Ioc]; omega
      rw [this]
    exact hN.lt_or_lt hsum hω

/-- **Lévy's inequality** (van der Vaart and Wellner (2023), Proposition A.1.2, second
inequality, p. 596) for possibly nonmeasurable symmetric processes, with outer probabilities:
`P*(max_{k ≤ n} ‖X_k‖ > λ) ≤ 2 P*(‖S_n‖ > λ)`. Symmetry is `IsSignSymmetricUpTo` (stronger than
the book's reading, see `IsSignSymmetric`); `λ ∈ [0, ∞]`. -/
theorem levy_maxTerm_outer (hN : IsNormLike N) {n : ℕ} (hX : IsSignSymmetricUpTo μ X n)
    (lam : ℝ≥0∞) :
    μ {ω | lam < maxTerm N X n ω} ≤ 2 * μ {ω | lam < N (partialSum X n ω)} := by
  choose ψ hψ hψX using fun k : ℕ => hX ((Ioc 0 n).erase k) fun i hi => by
    simp only [mem_erase, mem_Ioc, mem_Icc] at hi ⊢; omega
  rw [setOf_lt_maxTerm]
  refine levy_outer_core n _ _ ψ hψ (fun k hk j hj => ?_) (fun k hk => ?_)
  · have hj' : j ∈ Icc 1 n :=
      mem_Icc.2 ⟨(mem_Icc.1 hj).1, (mem_Icc.1 hj).2.trans (mem_Icc.1 hk).2⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hψX k j hj']
    split_ifs <;> simp [hN.neg]
  · intro ω hω
    have hkn := (mem_Icc.1 hk)
    have hsum : X k ω + X k ω = partialSum X n ω + partialSum X n (ψ k ω) := by
      rw [partialSum_comp_flip (hψX k) ω]
      simp only [partialSum, seqSum]
      rw [sum_add_sum_ite_neg]
      have : Ioc 0 n \ (Ioc 0 n).erase k = {k} := by
        ext i; simp only [mem_sdiff, mem_erase, mem_Ioc, mem_singleton]; omega
      rw [this, sum_singleton]
    exact hN.lt_or_lt hsum hω

/-- **Lévy's inequality for reversed partial sums** (used in the proof of van der Vaart and
Wellner (2023), Proposition A.1.4, p. 598: "`S_n - S_k` are the partial sums of
`X_n, …, X_2`"), for possibly nonmeasurable symmetric processes (`IsSignSymmetricUpTo`):
`P*(max_{k ≤ n} ‖S_n - S_k‖ > λ) ≤ 2 P*(‖S_n‖ > λ)`. -/
theorem levy_reverse_outer (hN : IsNormLike N) {n : ℕ} (hX : IsSignSymmetricUpTo μ X n)
    (lam : ℝ≥0∞) :
    μ {ω | lam < (Icc 1 n).sup fun k => N (partialSum X n ω - partialSum X k ω)} ≤
      2 * μ {ω | lam < N (partialSum X n ω)} := by
  choose ψ hψ hψX using fun m : ℕ => hX (Ioc 0 (n - m)) fun i hi => by
    simp only [mem_Ioc, mem_Icc] at hi ⊢; omega
  have hsub : {ω | lam < (Icc 1 n).sup fun k => N (partialSum X n ω - partialSum X k ω)} ⊆
      ⋃ m ∈ Icc 1 n, {ω | lam < N (∑ i ∈ Ioc (n - m) n, X i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.lt_sup_iff] at hω
    obtain ⟨k, hk, hlt⟩ := hω
    have hk' := mem_Icc.1 hk
    rcases eq_or_lt_of_le hk'.2 with rfl | hkn
    · simp [hN.map_zero] at hlt
    refine Set.mem_biUnion (x := n - k) (mem_Icc.2 ⟨by omega, by omega⟩) ?_
    rw [Set.mem_ofPred_eq, show n - (n - k) = k by omega, ← partialSum_sub X hk'.2]
    exact hlt
  refine (measure_mono hsub).trans (levy_outer_core n _ _ ψ hψ (fun m hm j hj => ?_)
    (fun m hm => ?_))
  · have hjm := (mem_Icc.1 hj).2
    have hS : ∀ ω, ∑ i ∈ Ioc (n - j) n, X i (ψ m ω) = ∑ i ∈ Ioc (n - j) n, X i ω := fun ω => by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Ioc.1 hi
      rw [hψX m i (mem_Icc.2 ⟨by omega, hi'.2⟩)]
      split_ifs with h
      · exfalso; have := (mem_Ioc.1 h).2; omega
      · rfl
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS]
  · intro ω hω
    have hsum : (∑ i ∈ Ioc (n - m) n, X i ω) + ∑ i ∈ Ioc (n - m) n, X i ω =
        partialSum X n ω + partialSum X n (ψ m ω) := by
      rw [partialSum_comp_flip (hψX m) ω]
      simp only [partialSum, seqSum]
      rw [sum_add_sum_ite_neg]
      have : Ioc 0 n \ Ioc 0 (n - m) = Ioc (n - m) n := by
        ext i; simp only [mem_sdiff, mem_Ioc]; omega
      rw [this]
    exact hN.lt_or_lt hsum hω

end Levy

/-! ### Coordinate dependence of partial sums -/

section Dep

variable {κ : Type*} {Ω : κ → Type*} {E : Type*} [AddCommGroup E]
  {X : ℕ → ((c : κ) → Ω c) → E} {block : κ → ℕ}

theorem dependsOn_mem_setOf {β : Type*} {s : Set κ} {f : ((c : κ) → Ω c) → β}
    (hf : DependsOn f s) (p : β → Prop) : DependsOn (· ∈ {ω | p (f ω)}) s := fun x y h => by
  show p (f x) = p (f y)
  rw [hf h]

theorem dependsOn_partialSum (hX : ∀ i, DependsOn (X i) {c | block c = i}) {j k : ℕ}
    (hjk : j ≤ k) : DependsOn (partialSum X j) {c | block c ≤ k} := by
  intro x y hxy
  show ∑ i ∈ Ioc 0 j, X i x = ∑ i ∈ Ioc 0 j, X i y
  refine sum_congr rfl fun i hi => hX i fun c hc => hxy c ?_
  have : block c = i := hc
  have := (mem_Ioc.1 hi).2
  show block c ≤ k
  omega

theorem dependsOn_sum_Ioc (hX : ∀ i, DependsOn (X i) {c | block c = i}) (k j : ℕ) :
    DependsOn (fun ω => ∑ i ∈ Ioc k j, X i ω) {c | k < block c} := by
  intro x y hxy
  refine sum_congr rfl fun i hi => hX i fun c hc => hxy c ?_
  have : block c = i := hc
  have := (mem_Ioc.1 hi).1
  show k < block c
  omega

theorem disjoint_block (block : κ → ℕ) (k : ℕ) :
    Disjoint {c | block c ≤ k} {c | k < block c} :=
  Set.disjoint_left.2 fun _ h1 h2 => absurd (show k < _ from h2) (not_lt.2 h1)

end Dep

/-! ### Ottaviani's and Hoffmann-Jørgensen's inequalities -/

section Product

variable {κ : Type*} {Ω : κ → Type*} [∀ c, MeasurableSpace (Ω c)]
  {P : (c : κ) → Measure (Ω c)} [∀ c, IsProbabilityMeasure (P c)]
  {E : Type*} [AddCommGroup E] {N : E → ℝ≥0∞} {X : ℕ → ((c : κ) → Ω c) → E} {block : κ → ℕ}

/-- **Ottaviani's inequality** for possibly nonmeasurable processes (van der Vaart and Wellner
(2023), Proposition A.1.1, p. 595), in the multiplied-out form proved there:
`(1 - max_{k ≤ n} P*(‖S_n - S_k‖ > μ)) P*(max_{k ≤ n} ‖S_k‖ > λ + μ) ≤ P*(‖S_n‖ > λ)`
(the book's `μ` is `eta`). The processes `X_i` are arbitrary maps on the product probability
space `∏_c (Ω c, P c)`, `X_i` depending only on the coordinates `c` with `block c = i`; the
book's setting (`X_i` a function of the `i`th coordinate) is `ottaviani_outer_coord`. Outer
probabilities are measures of arbitrary sets. `λ, μ ∈ [0, ∞]` are arbitrary (the book has
`λ, μ > 0`). -/
theorem ottaviani_outer (hN : IsNormLike N) (hX : ∀ i, DependsOn (X i) {c | block c = i})
    (n : ℕ) (lam eta : ℝ≥0∞) :
    (1 - (Icc 1 n).sup fun k =>
        Measure.infinitePi P {ω | eta < N (partialSum X n ω - partialSum X k ω)}) *
      Measure.infinitePi P {ω | lam + eta < maxSum N X n ω} ≤
      Measure.infinitePi P {ω | lam < N (partialSum X n ω)} := by
  classical
  set μ := Measure.infinitePi P
  set B : ℕ → Set ((c : κ) → Ω c) := fun j => {ω | lam + eta < N (partialSum X j ω)}
  choose B' hBsub hBm hBμ using fun j => exists_coordSigma_cover (P := P) {c | block c ≤ j}
    (B j) (dependsOn_mem_setOf (dependsOn_partialSum hX le_rfl) fun x => lam + eta < N x)
  set C : ℕ → Set ((c : κ) → Ω c) := fun k => {ω | eta < N (∑ i ∈ Ioc k n, X i ω)}
  choose C' hCsub hCm hCμ using fun k => exists_coordSigma_cover (P := P) {c | k < block c}
    (C k) (dependsOn_mem_setOf (dependsOn_sum_Ioc hX k n) fun x => eta < N x)
  have hCeq : ∀ k ≤ n, {ω | eta < N (partialSum X n ω - partialSum X k ω)} = C k :=
    fun k hk => by ext ω; simp only [C, Set.mem_ofPred_eq, partialSum_sub X hk]
  set D := {ω | lam < N (partialSum X n ω)}
  set D' := toMeasurable μ D
  have hD' : MeasurableSet D' := measurableSet_toMeasurable _ _
  set m := (Icc 1 n).sup fun k => μ {ω | eta < N (partialSum X n ω - partialSum X k ω)}
  have hBm' : ∀ j, MeasurableSet (B' j) := fun j => MeasurableSet.of_coordSigma (hBm j)
  have hA : ∀ k, MeasurableSet[coordSigma {c | block c ≤ k}] (firstHit B' k) := fun k =>
    measurableSet_firstHit fun j hj => coordSigma_mono
      (show {c | block c ≤ j} ⊆ {c | block c ≤ k} from fun _ hc => le_trans hc hj) _ (hBm j)
  have hstep : ∀ k ∈ Icc 1 n, (1 - m) * μ (firstHit B' k) ≤ μ (D' ∩ firstHit B' k) := by
    intro k hk
    have hkn := (mem_Icc.1 hk).2
    have hind : μ (firstHit B' k ∩ (C' k)ᶜ) = μ (firstHit B' k) * μ (C' k)ᶜ :=
      (Indep_iff _ _ μ).1 (indep_coordSigma (disjoint_block block k)) _ _ (hA k) (hCm k).compl
    have hm : 1 - m ≤ μ (C' k)ᶜ := by
      rw [prob_compl_eq_one_sub (MeasurableSet.of_coordSigma (hCm k)), hCμ k, ← hCeq k hkn]
      exact tsub_le_tsub_left (le_sup (f := fun k =>
        μ {ω | eta < N (partialSum X n ω - partialSum X k ω)}) hk) 1
    have hBDC : B k ⊆ D' ∪ C' k := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, not_or] at hcon
      have h1 : N (partialSum X n ω) ≤ lam :=
        not_lt.1 fun h => hcon.1 (subset_toMeasurable μ D h)
      have h2 : N (∑ i ∈ Ioc k n, X i ω) ≤ eta := not_lt.1 fun h => hcon.2 (hCsub k h)
      have h3 : N (partialSum X k ω) ≤
          N (partialSum X n ω) + N (partialSum X n ω - partialSum X k ω) := by
        have := hN.sub_le (partialSum X n ω) (partialSum X n ω - partialSum X k ω)
        rwa [sub_sub_cancel] at this
      rw [partialSum_sub X hkn] at h3
      exact absurd hω (not_lt.2 (h3.trans (add_le_add h1 h2)))
    have hnull : μ (B' k \ (D' ∪ C' k)) = 0 :=
      measure_cover_diff_eq_zero (hBsub k) (hBμ k)
        (hD'.union (MeasurableSet.of_coordSigma (hCm k))) hBDC
    calc (1 - m) * μ (firstHit B' k) ≤ μ (C' k)ᶜ * μ (firstHit B' k) := by gcongr
      _ = μ (firstHit B' k ∩ (C' k)ᶜ) := by rw [hind, mul_comm]
      _ ≤ μ ((D' ∩ firstHit B' k) ∪ (B' k \ (D' ∪ C' k))) := by
          refine measure_mono fun ω hω => ?_
          by_cases hD : ω ∈ D'
          · exact Or.inl ⟨hD, hω.1⟩
          · exact Or.inr ⟨firstHit_subset _ _ hω.1, by rintro (h | h); exacts [hD h, hω.2 h]⟩
      _ ≤ μ (D' ∩ firstHit B' k) + μ (B' k \ (D' ∪ C' k)) := measure_union_le _ _
      _ = μ (D' ∩ firstHit B' k) := by rw [hnull, add_zero]
  calc (1 - m) * μ {ω | lam + eta < maxSum N X n ω}
      ≤ (1 - m) * μ (⋃ k ∈ Icc 1 n, firstHit B' k) := by
        refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
        rw [iUnion_firstHit, setOf_lt_maxSum]
        exact Set.iUnion₂_mono fun j _ => hBsub j
    _ = ∑ k ∈ Icc 1 n, (1 - m) * μ (firstHit B' k) := by
        rw [measure_biUnion_finset (pairwiseDisjoint_firstHit B' n)
          (fun k _ => measurableSet_firstHit fun j _ => hBm' j), mul_sum]
    _ ≤ ∑ k ∈ Icc 1 n, μ (D' ∩ firstHit B' k) := sum_le_sum hstep
    _ = μ (D' ∩ ⋃ k ∈ Icc 1 n, B' k) := sum_measure_inter_firstHit μ hBm' hD' n
    _ ≤ μ D' := measure_mono Set.inter_subset_left
    _ = μ D := measure_toMeasurable _

/-- **Ottaviani's inequality** in the quotient form of van der Vaart and Wellner (2023),
Proposition A.1.1, p. 595, for possibly nonmeasurable processes:
`P*(max_{k ≤ n} ‖S_k‖ > λ + μ) ≤ P*(‖S_n‖ > λ) / (1 - max_{k ≤ n} P*(‖S_n - S_k‖ > μ))`.
The hypothesis `max_k P*(‖S_n - S_k‖ > μ) < 1` (the book's `μ` is `eta`) makes the denominator
nonzero; the book leaves it implicit. Setting as in `ottaviani_outer`. -/
theorem ottaviani_outer_div (hN : IsNormLike N) (hX : ∀ i, DependsOn (X i) {c | block c = i})
    (n : ℕ) (lam eta : ℝ≥0∞)
    (hlt : ((Icc 1 n).sup fun k =>
      Measure.infinitePi P {ω | eta < N (partialSum X n ω - partialSum X k ω)}) < 1) :
    Measure.infinitePi P {ω | lam + eta < maxSum N X n ω} ≤
      Measure.infinitePi P {ω | lam < N (partialSum X n ω)} /
        (1 - (Icc 1 n).sup fun k =>
          Measure.infinitePi P {ω | eta < N (partialSum X n ω - partialSum X k ω)}) := by
  have h : 1 - ((Icc 1 n).sup fun k =>
      Measure.infinitePi P {ω | eta < N (partialSum X n ω - partialSum X k ω)}) ≠ 0 :=
    (tsub_pos_iff_lt.2 hlt).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl h) (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top
    tsub_le_self)), mul_comm]
  exact ottaviani_outer hN hX n lam eta

/-- The first-passage step shared by the Hoffmann-Jørgensen inequalities: the events
`{‖S_j‖ > λ}` have measurable covers `B'_j` such that the first-passage sets of the `B'_j` are
measurable in the coordinates of `X_1, …, X_k`, and their total measure is at most
`P*(max_{k ≤ n} ‖S_k‖ > λ)`. -/
theorem exists_firstHit_cover (hX : ∀ i, DependsOn (X i) {c | block c = i}) (n : ℕ)
    (lam : ℝ≥0∞) :
    ∃ B' : ℕ → Set ((c : κ) → Ω c),
      (∀ j, {ω | lam < N (partialSum X j ω)} ⊆ B' j) ∧
      (∀ k, MeasurableSet[coordSigma {c | block c ≤ k}] (firstHit B' k)) ∧
      (∀ j, MeasurableSet (B' j)) ∧
      ∑ k ∈ Icc 1 n, Measure.infinitePi P (firstHit B' k) ≤
        Measure.infinitePi P {ω | lam < maxSum N X n ω} := by
  choose B' hBsub hBm hBμ using fun j => exists_coordSigma_cover (P := P) {c | block c ≤ j}
    {ω | lam < N (partialSum X j ω)}
    (dependsOn_mem_setOf (dependsOn_partialSum hX le_rfl) fun x => lam < N x)
  have hBm' : ∀ j, MeasurableSet (B' j) := fun j => MeasurableSet.of_coordSigma (hBm j)
  refine ⟨B', hBsub, fun k => measurableSet_firstHit fun j hj => coordSigma_mono
    (show {c | block c ≤ j} ⊆ {c | block c ≤ k} from fun _ hc => le_trans hc hj) _ (hBm j), hBm', ?_⟩
  rw [sum_measure_firstHit _ hBm', setOf_lt_maxSum]
  exact measure_biUnion_cover_le _ hBsub hBμ

/-- **Hoffmann-Jørgensen's inequality** for possibly nonmeasurable processes (van der Vaart and
Wellner (2023), Proposition A.1.4, first inequality, p. 597):
`P*(max_{k ≤ n} ‖S_k‖ > 3λ + η) ≤ P*(max_{k ≤ n} ‖S_k‖ > λ)² + P*(max_{k ≤ n} ‖X_k‖ > η)`.
Setting as in `ottaviani_outer`; `λ, η ∈ [0, ∞]` are arbitrary (the book has `λ, η > 0`). -/
theorem hoffmannJorgensen_outer (hN : IsNormLike N)
    (hX : ∀ i, DependsOn (X i) {c | block c = i}) (n : ℕ) (lam eta : ℝ≥0∞) :
    Measure.infinitePi P {ω | 3 * lam + eta < maxSum N X n ω} ≤
      Measure.infinitePi P {ω | lam < maxSum N X n ω} ^ 2 +
        Measure.infinitePi P {ω | eta < maxTerm N X n ω} := by
  classical
  set μ := Measure.infinitePi P
  obtain ⟨B', hBsub, hA, hBm', hsumA⟩ := exists_firstHit_cover (P := P) (N := N) hX n lam
  set F : ℕ → Set ((c : κ) → Ω c) :=
    fun k => {ω | 2 * lam < (Ioc k n).sup fun j => N (∑ i ∈ Ioc k j, X i ω)}
  have hFdep : ∀ k, DependsOn (· ∈ F k) {c | k < block c} := fun k =>
    dependsOn_mem_setOf (f := fun ω => (Ioc k n).sup fun j => N (∑ i ∈ Ioc k j, X i ω))
      (fun x y h => sup_congr rfl fun j _ => congrArg N (dependsOn_sum_Ioc hX k j h))
      (fun x => 2 * lam < x)
  choose F' hFsub hFm hFμ using fun k =>
    exists_coordSigma_cover (P := P) {c | k < block c} (F k) (hFdep k)
  set G := {ω | lam < maxSum N X n ω}
  set E := {ω | 3 * lam + eta < maxSum N X n ω}
  set V := {ω | eta < maxTerm N X n ω}
  set V' := toMeasurable μ V
  have hV' : MeasurableSet V' := measurableSet_toMeasurable _ _
  have hlam : lam ≤ 3 * lam + eta :=
    (le_mul_of_one_le_left zero_le (by norm_num)).trans le_self_add
  have hFG : ∀ k ∈ Icc 1 n, μ (F k) ≤ μ G := by
    intro k hk
    refine measure_mono fun ω hω => ?_
    simp only [F, Set.mem_ofPred_eq, Finset.lt_sup_iff] at hω
    obtain ⟨j, hj, hlt⟩ := hω
    have hjn := mem_Ioc.1 hj
    rw [← partialSum_sub X hjn.1.le] at hlt
    have hsub := hN.sub_le (partialSum X j ω) (partialSum X k ω)
    simp only [G, Set.mem_ofPred_eq, maxSum, Finset.lt_sup_iff]
    by_contra hcon
    push Not at hcon
    have h1 := hcon j (mem_Icc.2 ⟨by have := (mem_Icc.1 hk).1; omega, hjn.2⟩)
    have h2 := hcon k hk
    exact absurd (hsub.trans (add_le_add h1 h2)) (not_le.2 (by rwa [two_mul] at hlt))
  have hpt : ∀ k ∈ Icc 1 n,
      E ∩ firstHit B' k ⊆ (V' ∩ firstHit B' k) ∪ (firstHit B' k ∩ F' k) := by
    rintro k hk ω ⟨hE, hAk⟩
    simp only [E, Set.mem_ofPred_eq, maxSum, Finset.lt_sup_iff] at hE
    obtain ⟨j, hj, hlt⟩ := hE
    have hk1 := (mem_Icc.1 hk).1
    have hprev := norm_partialSum_prev_le hN hk1 hBsub hAk
    have hjk : k ≤ j := by
      by_contra hjk
      push Not at hjk
      exact notMem_of_mem_firstHit hAk (mem_Icc.1 hj).1 hjk (hBsub j (hlam.trans_lt hlt))
    have hsplit : N (partialSum X j ω) ≤ lam + N (X k ω) + N (∑ i ∈ Ioc k j, X i ω) := by
      rw [partialSum_split X hk1 hjk]
      exact (hN.add_le _ _).trans
        (add_le_add ((hN.add_le _ _).trans (add_le_add hprev le_rfl)) le_rfl)
    by_cases hXk : eta < N (X k ω)
    · refine Or.inl ⟨subset_toMeasurable μ V ?_, hAk⟩
      simp only [V, Set.mem_ofPred_eq, maxTerm, Finset.lt_sup_iff]
      exact ⟨k, hk, hXk⟩
    · refine Or.inr ⟨hAk, hFsub k ?_⟩
      have hR : 2 * lam < N (∑ i ∈ Ioc k j, X i ω) := by
        by_contra hR
        push Not at hR hXk
        have h3 : lam + N (X k ω) + N (∑ i ∈ Ioc k j, X i ω) ≤ 3 * lam + eta :=
          calc _ ≤ lam + eta + 2 * lam := add_le_add (add_le_add le_rfl hXk) hR
            _ = 3 * lam + eta := by ring
        exact absurd (hsplit.trans h3) (not_le.2 hlt)
      have hjk' : k < j := by
        rcases eq_or_lt_of_le hjk with rfl | h
        · simp [hN.map_zero] at hR
        · exact h
      simp only [F, Set.mem_ofPred_eq, Finset.lt_sup_iff]
      exact ⟨j, mem_Ioc.2 ⟨hjk', (mem_Icc.1 hj).2⟩, hR⟩
  have hstep : ∀ k ∈ Icc 1 n,
      μ (E ∩ firstHit B' k) ≤ μ (V' ∩ firstHit B' k) + μ (firstHit B' k) * μ G := by
    intro k hk
    have hind : μ (firstHit B' k ∩ F' k) = μ (firstHit B' k) * μ (F' k) :=
      (Indep_iff _ _ μ).1 (indep_coordSigma (disjoint_block block k)) _ _ (hA k) (hFm k)
    calc μ (E ∩ firstHit B' k) ≤ μ ((V' ∩ firstHit B' k) ∪ (firstHit B' k ∩ F' k)) :=
          measure_mono (hpt k hk)
      _ ≤ μ (V' ∩ firstHit B' k) + μ (firstHit B' k ∩ F' k) := measure_union_le _ _
      _ ≤ μ (V' ∩ firstHit B' k) + μ (firstHit B' k) * μ G := by
          rw [hind, hFμ k]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hFG k hk) zero_le)
  have hEA : E ⊆ ⋃ k ∈ Icc 1 n, E ∩ firstHit B' k := by
    intro ω hω
    have hG : ω ∈ ⋃ k ∈ Icc 1 n, B' k := by
      have hω' := hω
      simp only [E, Set.mem_ofPred_eq, maxSum, Finset.lt_sup_iff] at hω'
      obtain ⟨j, hj, hlt⟩ := hω'
      exact Set.mem_biUnion hj (hBsub j (hlam.trans_lt hlt))
    rw [← iUnion_firstHit] at hG
    obtain ⟨k, hk, h⟩ := Set.mem_iUnion₂.1 hG
    exact Set.mem_iUnion₂.2 ⟨k, hk, hω, h⟩
  calc μ E ≤ μ (⋃ k ∈ Icc 1 n, E ∩ firstHit B' k) := measure_mono hEA
    _ ≤ ∑ k ∈ Icc 1 n, μ (E ∩ firstHit B' k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Icc 1 n, (μ (V' ∩ firstHit B' k) + μ (firstHit B' k) * μ G) := sum_le_sum hstep
    _ = μ (V' ∩ ⋃ k ∈ Icc 1 n, B' k) + (∑ k ∈ Icc 1 n, μ (firstHit B' k)) * μ G := by
        rw [sum_add_distrib, sum_measure_inter_firstHit μ hBm' hV', sum_mul]
    _ ≤ μ V + μ G * μ G := by
        exact add_le_add ((measure_mono Set.inter_subset_left).trans (measure_toMeasurable V).le)
          (mul_le_mul_of_nonneg_right hsumA zero_le)
    _ = μ G ^ 2 + μ V := by rw [sq, add_comm]

/-- The intermediate inequality in the proof of the second Hoffmann-Jørgensen inequality (van
der Vaart and Wellner (2023), proof of Proposition A.1.4, p. 598), for possibly nonmeasurable
processes and without symmetry:
`P*(‖S_n‖ > 2λ + η) ≤ P*(max_{k ≤ n} ‖X_k‖ > η) +`
`P*(max_{k ≤ n} ‖S_k‖ > λ) P*(max_{k ≤ n} ‖S_n - S_k‖ > λ)`. Setting as in `ottaviani_outer`. -/
theorem hoffmannJorgensen_outer_split (hN : IsNormLike N)
    (hX : ∀ i, DependsOn (X i) {c | block c = i}) (n : ℕ) (lam eta : ℝ≥0∞) :
    Measure.infinitePi P {ω | 2 * lam + eta < N (partialSum X n ω)} ≤
      Measure.infinitePi P {ω | eta < maxTerm N X n ω} +
        Measure.infinitePi P {ω | lam < maxSum N X n ω} *
          Measure.infinitePi P
            {ω | lam < (Icc 1 n).sup fun k => N (partialSum X n ω - partialSum X k ω)} := by
  classical
  set μ := Measure.infinitePi P
  obtain ⟨B', hBsub, hA, hBm', hsumA⟩ := exists_firstHit_cover (P := P) (N := N) hX n lam
  set F : ℕ → Set ((c : κ) → Ω c) := fun k => {ω | lam < N (∑ i ∈ Ioc k n, X i ω)}
  choose F' hFsub hFm hFμ using fun k => exists_coordSigma_cover (P := P) {c | k < block c}
    (F k) (dependsOn_mem_setOf (dependsOn_sum_Ioc hX k n) fun x => lam < N x)
  set G := {ω | lam < maxSum N X n ω}
  set H := {ω | lam < (Icc 1 n).sup fun k => N (partialSum X n ω - partialSum X k ω)}
  set E := {ω | 2 * lam + eta < N (partialSum X n ω)}
  set V := {ω | eta < maxTerm N X n ω}
  set V' := toMeasurable μ V
  have hV' : MeasurableSet V' := measurableSet_toMeasurable _ _
  have hlam : lam ≤ 2 * lam + eta :=
    (le_mul_of_one_le_left zero_le (by norm_num)).trans le_self_add
  have hFH : ∀ k ∈ Icc 1 n, μ (F k) ≤ μ H := by
    intro k hk
    refine measure_mono fun ω hω => ?_
    simp only [H, Set.mem_ofPred_eq, Finset.lt_sup_iff]
    refine ⟨k, hk, ?_⟩
    rw [partialSum_sub X (mem_Icc.1 hk).2]
    exact hω
  have hpt : ∀ k ∈ Icc 1 n,
      E ∩ firstHit B' k ⊆ (V' ∩ firstHit B' k) ∪ (firstHit B' k ∩ F' k) := by
    rintro k hk ω ⟨hE, hAk⟩
    have hk1 := (mem_Icc.1 hk).1
    have hprev := norm_partialSum_prev_le hN hk1 hBsub hAk
    have hsplit : N (partialSum X n ω) ≤ lam + N (X k ω) + N (∑ i ∈ Ioc k n, X i ω) := by
      rw [partialSum_split X hk1 (mem_Icc.1 hk).2]
      exact (hN.add_le _ _).trans
        (add_le_add ((hN.add_le _ _).trans (add_le_add hprev le_rfl)) le_rfl)
    by_cases hXk : eta < N (X k ω)
    · refine Or.inl ⟨subset_toMeasurable μ V ?_, hAk⟩
      simp only [V, Set.mem_ofPred_eq, maxTerm, Finset.lt_sup_iff]
      exact ⟨k, hk, hXk⟩
    · refine Or.inr ⟨hAk, hFsub k ?_⟩
      by_contra hR
      simp only [F, Set.mem_ofPred_eq, not_lt] at hR
      push Not at hXk
      have h3 : lam + N (X k ω) + N (∑ i ∈ Ioc k n, X i ω) ≤ 2 * lam + eta :=
        calc _ ≤ lam + eta + lam := add_le_add (add_le_add le_rfl hXk) hR
          _ = 2 * lam + eta := by ring
      exact absurd (hsplit.trans h3) (not_le.2 hE)
  have hstep : ∀ k ∈ Icc 1 n,
      μ (E ∩ firstHit B' k) ≤ μ (V' ∩ firstHit B' k) + μ (firstHit B' k) * μ H := by
    intro k hk
    have hind : μ (firstHit B' k ∩ F' k) = μ (firstHit B' k) * μ (F' k) :=
      (Indep_iff _ _ μ).1 (indep_coordSigma (disjoint_block block k)) _ _ (hA k) (hFm k)
    calc μ (E ∩ firstHit B' k) ≤ μ ((V' ∩ firstHit B' k) ∪ (firstHit B' k ∩ F' k)) :=
          measure_mono (hpt k hk)
      _ ≤ μ (V' ∩ firstHit B' k) + μ (firstHit B' k ∩ F' k) := measure_union_le _ _
      _ ≤ μ (V' ∩ firstHit B' k) + μ (firstHit B' k) * μ H := by
          rw [hind, hFμ k]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hFH k hk) zero_le)
  have hEA : E ⊆ ⋃ k ∈ Icc 1 n, E ∩ firstHit B' k := by
    intro ω hω
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h
      · subst h0
        simp [E, partialSum_zero, hN.map_zero] at hω
      · exact h
    have hG : ω ∈ ⋃ k ∈ Icc 1 n, B' k :=
      Set.mem_biUnion (mem_Icc.2 ⟨hn, le_rfl⟩) (hBsub n (hlam.trans_lt hω))
    rw [← iUnion_firstHit] at hG
    obtain ⟨k, hk, h⟩ := Set.mem_iUnion₂.1 hG
    exact Set.mem_iUnion₂.2 ⟨k, hk, hω, h⟩
  calc μ E ≤ μ (⋃ k ∈ Icc 1 n, E ∩ firstHit B' k) := measure_mono hEA
    _ ≤ ∑ k ∈ Icc 1 n, μ (E ∩ firstHit B' k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Icc 1 n, (μ (V' ∩ firstHit B' k) + μ (firstHit B' k) * μ H) := sum_le_sum hstep
    _ = μ (V' ∩ ⋃ k ∈ Icc 1 n, B' k) + (∑ k ∈ Icc 1 n, μ (firstHit B' k)) * μ H := by
        rw [sum_add_distrib, sum_measure_inter_firstHit μ hBm' hV', sum_mul]
    _ ≤ μ V + μ G * μ H := by
        exact add_le_add ((measure_mono Set.inter_subset_left).trans (measure_toMeasurable V).le)
          (mul_le_mul_of_nonneg_right hsumA zero_le)

/-- **Hoffmann-Jørgensen's inequality for symmetric processes** (van der Vaart and Wellner
(2023), Proposition A.1.4, second inequality, p. 597), for possibly nonmeasurable processes:
`P*(‖S_n‖ > 2λ + η) ≤ 4 P*(‖S_n‖ > λ)² + P*(max_{k ≤ n} ‖X_k‖ > η)`. Independence as in
`ottaviani_outer`; symmetry is `IsSignSymmetricUpTo` for the product measure (stronger than the
book's reading, see `IsSignSymmetric`). `λ, η ∈ [0, ∞]`. -/
theorem hoffmannJorgensen_outer_symm (hN : IsNormLike N)
    (hX : ∀ i, DependsOn (X i) {c | block c = i})
    {n : ℕ} (hS : IsSignSymmetricUpTo (Measure.infinitePi P) X n) (lam eta : ℝ≥0∞) :
    Measure.infinitePi P {ω | 2 * lam + eta < N (partialSum X n ω)} ≤
      4 * Measure.infinitePi P {ω | lam < N (partialSum X n ω)} ^ 2 +
        Measure.infinitePi P {ω | eta < maxTerm N X n ω} := by
  calc _ ≤ _ := hoffmannJorgensen_outer_split hN hX n lam eta
    _ ≤ Measure.infinitePi P {ω | eta < maxTerm N X n ω} +
        (2 * Measure.infinitePi P {ω | lam < N (partialSum X n ω)}) *
          (2 * Measure.infinitePi P {ω | lam < N (partialSum X n ω)}) := by
        gcongr
        · exact levy_maxSum_outer hN hS lam
        · exact levy_reverse_outer hN hS lam
    _ = _ := by ring

/-- **Ottaviani's inequality** (van der Vaart and Wellner (2023), Proposition A.1.1, p. 595) in
the book's setting: `X_i = Z_i(ω_i)` for arbitrary (not necessarily measurable) maps
`Z_i : Ω_i → E` of the `i`th coordinate of the product probability space `∏_{i} (Ω_i, P_i)`.
The coordinate `Ω_0` is not used (`X_0` enters no partial sum); for the book's `∏_{i ≥ 1}` take
`Ω_0` to be a one-point space. The norm `N` is any `IsNormLike` function, for example
`supNorm` over an arbitrary index set. -/
theorem ottaviani_outer_coord {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] (hN : IsNormLike N)
    (Z : (i : ℕ) → Ω i → E) (n : ℕ) (lam eta : ℝ≥0∞) :
    (1 - (Icc 1 n).sup fun k => Measure.infinitePi P {ω |
        eta < N (partialSum (fun i ω => Z i (ω i)) n ω -
          partialSum (fun i ω => Z i (ω i)) k ω)}) *
      Measure.infinitePi P {ω | lam + eta < maxSum N (fun i ω => Z i (ω i)) n ω} ≤
      Measure.infinitePi P {ω | lam < N (partialSum (fun i ω => Z i (ω i)) n ω)} :=
  ottaviani_outer (block := id) hN (fun i x y h => by
    show Z i (x i) = Z i (y i)
    rw [h i rfl]) n lam eta

end Product

/-! ### Ottaviani's inequality on a block of a sequence -/

section Block

variable {κ : Type*} {Ω : κ → Type*} [∀ c, MeasurableSpace (Ω c)]
  {P : (c : κ) → Measure (Ω c)} [∀ c, IsProbabilityMeasure (P c)]
  {E : Type*} [AddCommGroup E] {N : E → ℝ≥0∞}

/-- The block `Y_a, …, Y_{a+L-1}` of a `0`-indexed sequence relabelled as `X_1, …, X_L`, with
`X_k = 0` for the other indices. -/
def blockSeq (Y : ℕ → ((c : κ) → Ω c) → E) (a L : ℕ) (k : ℕ) (ω : (c : κ) → Ω c) : E :=
  if 1 ≤ k ∧ k ≤ L then Y (a + k - 1) ω else 0

omit [∀ c, MeasurableSpace (Ω c)] in
theorem partialSum_blockSeq (Y : ℕ → ((c : κ) → Ω c) → E) (a L : ℕ) {k : ℕ} (hk : k ≤ L)
    (ω : (c : κ) → Ω c) : partialSum (blockSeq Y a L) k ω = ∑ i ∈ Ico a (a + k), Y i ω := by
  induction k with
  | zero => simp [partialSum, seqSum]
  | succ k ih =>
    have h1 : partialSum (blockSeq Y a L) (k + 1) ω =
        partialSum (blockSeq Y a L) k ω + blockSeq Y a L (k + 1) ω := by
      simp only [partialSum, seqSum]
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    have h2 : blockSeq Y a L (k + 1) ω = Y (a + k) ω := by
      have hc : 1 ≤ k + 1 ∧ k + 1 ≤ L := ⟨by omega, hk⟩
      simp only [blockSeq, hc, and_self, ↓reduceIte]
      congr 1
    rw [h1, ih (by omega), h2, ← add_assoc, Finset.sum_Ico_succ_top (by omega)]

omit [∀ c, MeasurableSpace (Ω c)] in
theorem dependsOn_blockSeq {Y : ℕ → ((c : κ) → Ω c) → E} {idx : κ → ℕ}
    (hY : ∀ i, DependsOn (Y i) {c | idx c = i}) (a L k : ℕ) :
    DependsOn (blockSeq Y a L k)
      {c | (if a ≤ idx c ∧ idx c < a + L then idx c + 1 - a else 0) = k} := by
  intro x y h
  unfold blockSeq
  split_ifs with hk
  · refine hY _ fun c (hc : idx c = a + k - 1) => h c ?_
    show (if a ≤ idx c ∧ idx c < a + L then idx c + 1 - a else 0) = k
    have hc' : a ≤ idx c ∧ idx c < a + L := ⟨by omega, by omega⟩
    simp only [hc', and_self, ↓reduceIte]
    omega
  · rfl

/-- **Ottaviani's inequality for a block** `Y_a, …, Y_{a+L-1}` of possibly nonmeasurable
processes (van der Vaart and Wellner (2023), Proposition A.1.1, p. 595, through
`ottaviani_outer`), on a product probability space with `Y_i` depending only on the
coordinates `c` with `idx c = i`:
`(1 - max_{1 ≤ k ≤ L} P*(‖∑_{a+k ≤ i < a+L} Yᵢ‖ > μ)) ·`
`P*(max_{1 ≤ k ≤ L} ‖∑_{a ≤ i < a+k} Yᵢ‖ > λ + μ) ≤ P*(‖∑_{a ≤ i < a+L} Yᵢ‖ > λ)`.
This is the outer form of the block inequality used in the proof of Theorem 2.12.1, pp. 317–318;
for the sequential empirical process take the canonical space
`(𝒳^ℕ, P^ℕ)`, `idx = id`, `Y_i(ω) = (f(ω_i) - Pf)_{f ∈ 𝓕}` and `N = supNorm` over an arbitrary
class `𝓕`. -/
theorem ottaviani_outer_Ico (hN : IsNormLike N) {Y : ℕ → ((c : κ) → Ω c) → E} {idx : κ → ℕ}
    (hY : ∀ i, DependsOn (Y i) {c | idx c = i}) (a L : ℕ) (lam eta : ℝ≥0∞) :
    (1 - (Icc 1 L).sup fun k =>
        Measure.infinitePi P {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)}) *
      Measure.infinitePi P
        {ω | lam + eta < (Icc 1 L).sup fun k => N (∑ i ∈ Ico a (a + k), Y i ω)} ≤
      Measure.infinitePi P {ω | lam < N (∑ i ∈ Ico a (a + L), Y i ω)} := by
  have h := ottaviani_outer (P := P) hN (dependsOn_blockSeq hY a L) L lam eta
  have hS : ∀ k ≤ L, ∀ ω, partialSum (blockSeq Y a L) k ω = ∑ i ∈ Ico a (a + k), Y i ω :=
    fun k hk ω => partialSum_blockSeq Y a L hk ω
  have e1 : ((Icc 1 L).sup fun k => Measure.infinitePi P {ω |
      eta < N (partialSum (blockSeq Y a L) L ω - partialSum (blockSeq Y a L) k ω)}) =
      (Icc 1 L).sup fun k =>
        Measure.infinitePi P {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)} := by
    refine Finset.sup_congr rfl fun k hk => ?_
    have hkL := (mem_Icc.1 hk).2
    congr 1
    ext ω
    have hsub : ∑ i ∈ Ico a (a + L), Y i ω - ∑ i ∈ Ico a (a + k), Y i ω =
        ∑ i ∈ Ico (a + k) (a + L), Y i ω := by
      rw [sub_eq_iff_eq_add', Finset.sum_Ico_consecutive _ (Nat.le_add_right a k) (by omega)]
    simp only [Set.mem_ofPred_eq]
    rw [hS k hkL, hS L le_rfl, hsub]
  have e2 : ∀ ω, maxSum N (blockSeq Y a L) L ω =
      (Icc 1 L).sup fun k => N (∑ i ∈ Ico a (a + k), Y i ω) := fun ω =>
    Finset.sup_congr rfl fun k hk => by rw [hS k (mem_Icc.1 hk).2]
  rw [e1] at h
  simp only [e2, hS L le_rfl] at h
  exact h

/-- Ottaviani's inequality for a block of possibly nonmeasurable processes when every term of
the maximum in the denominator is at most `1/2`:
`P*(max_k ‖∑_{a ≤ i < a+k} Yᵢ‖ > λ + μ) ≤ 2 P*(‖∑_{a ≤ i < a+L} Yᵢ‖ > λ)`. Setting as in
`ottaviani_outer_Ico`. -/
theorem measure_lt_sup_le_two_mul_outer (hN : IsNormLike N) {Y : ℕ → ((c : κ) → Ω c) → E}
    {idx : κ → ℕ} (hY : ∀ i, DependsOn (Y i) {c | idx c = i}) (a L : ℕ) (lam eta : ℝ≥0∞)
    (hden : ∀ k ∈ Icc 1 L,
      Measure.infinitePi P {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)} ≤ 2⁻¹) :
    Measure.infinitePi P
        {ω | lam + eta < (Icc 1 L).sup fun k => N (∑ i ∈ Ico a (a + k), Y i ω)} ≤
      2 * Measure.infinitePi P {ω | lam < N (∑ i ∈ Ico a (a + L), Y i ω)} := by
  have h := ottaviani_outer_Ico (P := P) hN hY a L lam eta
  have hm : (2 : ℝ≥0∞)⁻¹ ≤ 1 - (Icc 1 L).sup fun k =>
      Measure.infinitePi P {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)} :=
    calc (2 : ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ _ := tsub_le_tsub_left (Finset.sup_le hden) 1
  set A := Measure.infinitePi P
    {ω | lam + eta < (Icc 1 L).sup fun k => N (∑ i ∈ Ico a (a + k), Y i ω)}
  calc A = 2 * (2⁻¹ * A) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * ((1 - (Icc 1 L).sup fun k => Measure.infinitePi P
          {ω | eta < N (∑ i ∈ Ico (a + k) (a + L), Y i ω)}) * A) := by gcongr
    _ ≤ _ := by gcongr

end Block

end EmpiricalProcess
