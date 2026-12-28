/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSampleBootstrap
import EmpiricalProcess.Statistics.PermutationIndependence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Permutation critical values for the `k`-sample statistic

van der Vaart and Wellner (2023), Problem 3.8.2 (p. 512, last sentence: critical values for a
test based on `‖K‖_𝓕` can be set "both by a permutation and a bootstrap procedure"), with the
permutation empirical process of §3.8.1 (pp. 507–510). As in `EmpiricalProcess.Statistics.KSample`
there are `k + 1` samples (the book's `k`) and the null limit is `∑_{j=1}^{k} 𝔾ⱼ²`.

The samples `X_{j1}, …, X_{j,nⱼ}` (`j = 0, …, k`) are pooled into `z = (z₁, …, z_N)`,
`N = ∑ⱼ nⱼ`, the `j`th sample occupying the `j`th block of positions (`kSampleBlock`). For a
permutation `σ` of `{1, …, N}` the `j`th permuted sample is `(z_{σ i})`, `i` in block `j`, with
empirical measure `ℙ̃ⱼ`; `ℍ_N` is the pooled empirical measure. The permutation statistic is
`K̃ = ∑ⱼ nⱼ (ℙ̃ⱼ − ℍ_N)²` (`kSamplePermProc`, `kSamplePermProc_apply`; at the identity it is
`K`, `kSamplePermProc_one_kSamplePool`). Its conditional law given the pooled sample is the law
of `‖K̃‖_𝓕` for `σ` uniform on the `N!` permutations (`kSamplePermLaw`), and the permutation
critical value is the upper `α`-quantile of that law (`kSamplePermCritVal`).

## Main results

* `sum_kSampleWeight_smul_resampleProcLInf`, `coordVec_kSamplePermProc`: the permutation blocks
  `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` satisfy `∑ⱼ √nⱼ G̃ⱼ = 0`, so `K̃ = ∑ⱼ G̃ⱼ²`. The blocks are dependent;
  their joint conditional law is not a product law.
* `tendsto_charFun_unifLaw_kSamplePermVec`: **a central limit theorem for the dependent
  permutation blocks**. If the block proportions `nⱼ/N` converge to `rⱼ > 0`, an envelope
  `F ≥ 1` of `c₁, …, c_d` has bounded pooled second moments and satisfies the Lindeberg
  condition, and the empirical covariances of `(c_a(zᵢ))_a` converge to `S`, then the joint
  conditional law of `(G̃ⱼ(c_a))_{j,a}` converges to the law of `Π Z`, `Z₀, …, Z_k` i.i.d.
  `N(0, S)` and `Π` the orthogonal projection of `(ℝ^d)^{k+1}` onto the complement of
  `(√rⱼ)ⱼ`. The pairing with `t` is a combinatorial statistic `∑ᵢ c(i, σ i)` whose doubly
  centered array has rank at most `d`; Hoeffding's combinatorial central limit theorem
  (`tendsto_combCharFun_of_lindeberg`) applies.
* `tendsto_dBL_kSamplePermLaw` (deterministic core) and
  `exists_pos_forall_dBL_kSamplePermLaw_lt` (its uniform form): if, in addition, the law of
  every block `G̃ⱼ` converges in `d_BL` to a tight law `νBⱼ` with marginals `N(0, (1 − rⱼ) S c)`
  (the conclusion of Theorems 3.8.1–3.8.2 for the subsample `j`), then the conditional law of
  `‖K̃‖_𝓕` converges in `d_BL` to `ν ∘ ‖·‖⁻¹`, where `ν` is the tight law with the marginals of
  `∑_{j<k} Zⱼ²`, `Zⱼ` i.i.d. `N(0, S c)`: the null limit of `‖K‖_𝓕`
  (`EmpiricalProcess.Statistics.KSample`). The empirical covariances of the pooled data are not
  assumed to converge: along subsequences they are identified from the block limits.
* `condWeakConvOuterProb_kSamplePermLaw`, `ae_tendsto_dBL_kSamplePermLaw`: **conditional weak
  convergence of the permutation statistic** in outer probability and almost surely, for
  arbitrary pooled data on any probability space (the law `H` of the pooled data enters only
  through `S` and the block limits), from the corresponding convergence of the block laws and
  the envelope conditions.

The null hypothesis, with every hypothesis discharged, the critical values and the level of the
test are in `EmpiricalProcess.Statistics.KSamplePermutationNull`.

## Deviations and conditions

* At least two samples (`k ≠ 0`) and convergent block proportions `nⱼ/N → rⱼ > 0` are assumed
  (then `∑ⱼ rⱼ = 1` and every `rⱼ < 1`). The book states no condition on the sample sizes, and the
  limit of `‖K‖_𝓕` itself needs none (`weakConv_kSampleProc`); the permutation limit is the
  same for all `r`, but the proof passes through the block limits `√(1 − rⱼ) 𝔾`, which depend
  on `r`, and the Lindeberg bound uses `rⱼ > 0`. Convergence without convergent proportions, or
  with some `rⱼ = 0`, is not claimed.
* An envelope `F ≥ 1` of `𝓕` with bounded pooled second moments and the Lindeberg condition
  is assumed for the data (deterministic, in outer probability, or almost surely); under the
  null hypothesis it is `F = G + 1` and the conditions follow from the strong law of large
  numbers.
* Probabilities of events in the data are outer probabilities; no measurability of the
  statistic in the data is assumed.

## Related files

* The block hypotheses are discharged under the null hypothesis, for two samples under
  alternatives in `EmpiricalProcess.Statistics.KSampleAlternatives` (which also proves the
  consistency of the test), and for any number of samples with different laws `Pⱼ` in
  `EmpiricalProcess.Statistics.KSampleAlternativesResampling` (limit `√(1 − rⱼ) 𝔾_H`,
  `H = ∑ⱼ rⱼ Pⱼ`).
* The permutation critical values of Problem 3.8.3 are in
  `EmpiricalProcess.Statistics.KSamplePairPermutation`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction RealInnerProductSpace Matrix

namespace EmpiricalProcess

attribute [local instance] isProbabilityMeasure_unifLaw

/-! ### Blocks of positions -/

section Blocks

variable {k : ℕ}

/-- The positions of the `j`th block in the pooled index set `Fin (∑ₗ nₗ)`: the `s`th position
of block `j` is `n₀ + ⋯ + n_{j−1} + s`. -/
def kSampleBlock (n : Fin k → ℕ) (j : Fin k) (s : Fin (n j)) : Fin (∑ l, n l) :=
  finSigmaFinEquiv ⟨j, s⟩

/-- The block containing a position of `Fin (∑ₗ nₗ)`. -/
def kSampleBlockOf (n : Fin k → ℕ) (i : Fin (∑ l, n l)) : Fin k :=
  (finSigmaFinEquiv.symm i).1

@[simp] theorem kSampleBlockOf_kSampleBlock (n : Fin k → ℕ) (j : Fin k) (s : Fin (n j)) :
    kSampleBlockOf n (kSampleBlock n j s) = j := by
  simp [kSampleBlockOf, kSampleBlock]

theorem kSampleBlock_injective (n : Fin k → ℕ) (j : Fin k) :
    Function.Injective (kSampleBlock n j) := by
  intro s s' h
  have h' := finSigmaFinEquiv.injective h
  simpa using h'

/-- A sum over the pooled index set, block by block. -/
theorem sum_eq_sum_kSampleBlock {M : Type*} [AddCommMonoid M] (n : Fin k → ℕ)
    (g : Fin (∑ l, n l) → M) : ∑ i, g i = ∑ j, ∑ s : Fin (n j), g (kSampleBlock n j s) := by
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  rfl

/-- A function of the block, summed over the positions. -/
theorem sum_comp_kSampleBlockOf {M : Type*} [AddCommMonoid M] (n : Fin k → ℕ) (g : Fin k → M) :
    ∑ i, g (kSampleBlockOf n i) = ∑ j, n j • g j := by
  rw [sum_eq_sum_kSampleBlock n]
  simp

end Blocks

/-! ### The permutation statistic -/

section Statistic

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The `k`-sample permutation process.** For pooled data `z : Fin N → 𝒳`, `N = ∑ⱼ nⱼ`, and a
permutation `σ` of `Fin N`, the `j`th permuted sample is `z(σ i)`, `i` in the `j`th block, with
empirical measure `ℙ̃ⱼ`, and `K̃ = ∑ⱼ (G̃ⱼ − uⱼ ∑ₗ uₗ G̃ₗ)²` with `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` and
`uⱼ = √(nⱼ/N)`; it equals `∑ⱼ nⱼ (ℙ̃ⱼ − ℍ_N)²` (`kSamplePermProc_apply`) and `∑ⱼ G̃ⱼ²`
(`kSamplePermProc_eq_sum_mul_self`). -/
noncomputable def kSamplePermProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l))) : LInf 𝓕 :=
  kSampleBootProc hG z n fun j s => σ (kSampleBlock n j s)

/-- **The permutation statistic in the book's form**:
`K̃(f) = ∑ⱼ nⱼ (ℙ̃ⱼ f − ℍ_N f)²`, `ℍ_N` the pooled empirical measure. -/
theorem kSamplePermProc_apply (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l))) (f : 𝓕) :
    kSamplePermProc hG n z σ f = ∑ j, (n j : ℝ) *
      ((n j : ℝ)⁻¹ * ∑ s, (f : 𝒳 → ℝ) (z (σ (kSampleBlock n j s))) -
        ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (z i)) ^ 2 := by
  rw [kSamplePermProc, kSampleBootProc_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 3
  rw [Nat.cast_sum, sum_eq_sum_kSampleBlock n (fun i => (f : 𝒳 → ℝ) (z i))]
  congr 1
  rw [← sum_eq_sum_kSampleBlock n (fun i => (f : 𝒳 → ℝ) (z (σ i))),
    ← sum_eq_sum_kSampleBlock n (fun i => (f : 𝒳 → ℝ) (z i))]
  exact Equiv.sum_comp σ (fun i => (f : 𝒳 → ℝ) (z i))

/-- The law of the `j`th permutation block process `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` for `σ` uniform on the
permutations of `Fin N`. -/
noncomputable def kSampleBlockLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (j : Fin k) : Measure (LInf 𝓕) :=
  unifLaw fun σ : Equiv.Perm (Fin (∑ l, n l)) =>
    resampleProcLInf hG z fun s => σ (kSampleBlock n j s)

/-- **The conditional law of `‖K̃‖_𝓕` given the pooled sample**, for `σ` uniform on the `N!`
permutations of `Fin N`. -/
noncomputable def kSamplePermLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) : Measure ℝ :=
  unifLaw fun σ : Equiv.Perm (Fin (∑ l, n l)) => ‖kSamplePermProc hG n z σ‖

/-- **The permutation critical value** `c̃_α = inf {t : P_σ(‖K̃‖_𝓕 > t) ≤ α}`: the upper
`α`-quantile of `kSamplePermLaw`. -/
noncomputable def kSamplePermCritVal (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (α : ℝ) : ℝ :=
  upperQuantile (kSamplePermLaw hG n z) α

/-- `n (√n)⁻¹ = √n`, also for `n = 0`. -/
private theorem mul_inv_sqrt_self (x : ℝ) : x * (√x)⁻¹ = √x := by
  rw [← div_eq_mul_inv, Real.div_sqrt]

/-- `uⱼ (√nⱼ)⁻¹ A = (√N)⁻¹ A` whenever `A = 0` for `nⱼ = 0`. -/
private theorem kSampleWeight_mul_inv_sqrt {k : ℕ} (n : Fin k → ℕ) (j : Fin k) {A : ℝ}
    (hA : n j = 0 → A = 0) :
    kSampleWeight n j * ((√(n j : ℝ))⁻¹ * A) = (√(∑ l, (n l : ℝ)))⁻¹ * A := by
  rcases Nat.eq_zero_or_pos (n j) with h | h
  · simp [hA h]
  have hs : (0 : ℝ) < √(n j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h)
  rw [kSampleWeight, Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp

/-- **The weighted blocks of a permutation cancel**: `∑ⱼ uⱼ G̃ⱼ = N^{-1/2} ∑ᵢ (δ_{z_{σ i}} − ℍ_N)
= 0`. -/
theorem sum_kSampleWeight_smul_resampleProcLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (n : Fin k → ℕ) (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l))) :
    ∑ j, kSampleWeight n j • resampleProcLInf hG z (fun s => σ (kSampleBlock n j s)) = 0 := by
  refine lp.ext (funext fun f => ?_)
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    resampleProcLInf_apply, FunLike.coe_zero, Pi.zero_apply]
  set g : Fin (∑ l, n l) → ℝ := fun i => (f : 𝒳 → ℝ) (z i) -
    ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i, (f : 𝒳 → ℝ) (z i) with hg
  have hterm : ∀ j, kSampleWeight n j * ((√(n j : ℝ))⁻¹ * ∑ s, g (σ (kSampleBlock n j s))) =
      (√(∑ l, (n l : ℝ)))⁻¹ * ∑ s, g (σ (kSampleBlock n j s)) := fun j =>
    kSampleWeight_mul_inv_sqrt n j fun h => Finset.sum_eq_zero fun s _ => absurd s.2 (by omega)
  have hsum : ∑ i, g i = 0 := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [natCast_mul_inv_mul_sum_fin, sub_self]
  change ∑ j, kSampleWeight n j * ((√(n j : ℝ))⁻¹ * ∑ s, g (σ (kSampleBlock n j s))) = 0
  simp only [hterm, ← Finset.mul_sum]
  rw [← sum_eq_sum_kSampleBlock n (fun i => g (σ i)), Equiv.sum_comp σ g, hsum, mul_zero]

/-- `kSampleQuad u y = kSampleSqSum y` when `∑ₗ uₗ yₗ = 0`. -/
theorem kSampleQuad_eq_kSampleSqSum_of_sum_eq_zero {k d : ℕ} {u : Fin k → ℝ}
    {y : Fin k → EuclideanSpace ℝ (Fin d)} (h : ∀ a, ∑ l, u l * y l a = 0) :
    kSampleQuad u y = kSampleSqSum y := by
  simp only [kSampleQuad, kSampleSqSum, h, mul_zero, sub_zero]

/-- **The marginals of the permutation statistic**: `K̃ = ∑ⱼ G̃ⱼ²` at the points of `c`. -/
theorem coordVec_kSamplePermProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l))) {d : ℕ} (c : Fin d → 𝓕) :
    coordVec c (kSamplePermProc hG n z σ) = kSampleSqSum fun j =>
      coordVec c (resampleProcLInf hG z fun s => σ (kSampleBlock n j s)) := by
  rw [kSamplePermProc, kSampleBootProc, coordVec_kSampleChiSqMap]
  refine kSampleQuad_eq_kSampleSqSum_of_sum_eq_zero fun a => ?_
  have h := congrArg (fun g : LInf 𝓕 => (g : 𝓕 → ℝ) (c a))
    (sum_kSampleWeight_smul_resampleProcLInf hG n z σ)
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_zero, Pi.zero_apply] at h
  simpa [coordVec] using h

end Statistic

/-! ### A combinatorial central limit theorem for the permutation blocks -/

section JointCLT

variable {𝒳 : Type*} {k d : ℕ}

/-- **The vector of block marginals of a permutation**: for functions `c₁, …, c_d` and
`σ` a permutation of `Fin N`, the element `(G̃ⱼ(c_a))_{j,a}` of `ℝ^{k × d}`
(a `PiLp 2` product of Euclidean spaces), `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)`. -/
noncomputable def kSamplePermVec (c : Fin d → 𝒳 → ℝ) (n : Fin k → ℕ) (z : Fin (∑ l, n l) → 𝒳)
    (σ : Equiv.Perm (Fin (∑ l, n l))) : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun a =>
    (√(n j : ℝ))⁻¹ * ∑ s, centeredScores (fun i => c a (z i)) (σ (kSampleBlock n j s))

/-- The coefficient `√N (√nⱼ)⁻¹ tⱼₐ − ∑ₗ uₗ tₗₐ` of the array of the block vector. -/
private noncomputable def permCoef (n : Fin k → ℕ)
    (t : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) (j : Fin k) (a : Fin d) : ℝ :=
  √((∑ l, n l : ℕ) : ℝ) * (√(n j : ℝ))⁻¹ * t j a - ∑ l, kSampleWeight n l * t l a

/-- The doubly centered array of the pairing of the block vector with `t`. -/
private noncomputable def permArr (c : Fin d → 𝒳 → ℝ) (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (t : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)))
    (i m : Fin (∑ l, n l)) : ℝ :=
  ∑ a, permCoef n t (kSampleBlockOf n i) a * centeredScores (fun i => c a (z i)) m

private theorem inner_kSamplePermVec (c : Fin d → 𝒳 → ℝ) (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l)))
    (t : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) (hN : 0 < ∑ l, n l) :
    ⟪kSamplePermVec c n z σ, t⟫ = 1 / √((∑ l, n l : ℕ) : ℝ) * combStat (permArr c n z t) σ := by
  set x : Fin d → Fin (∑ l, n l) → ℝ := fun a => centeredScores (fun i => c a (z i)) with hx
  have hsN : (0 : ℝ) < √((∑ l, n l : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hx0 : ∀ a, ∑ i, x a (σ i) = 0 := fun a => by
    rw [Equiv.sum_comp σ (x a)]
    exact sum_centeredScores _
  have hlhs : ⟪kSamplePermVec c n z σ, t⟫ =
      ∑ j, ∑ s : Fin (n j), ∑ a, (√(n j : ℝ))⁻¹ * t j a * x a (σ (kSampleBlock n j s)) := by
    simp only [kSamplePermVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [hx]
    ring
  have hrhs : combStat (permArr c n z t) σ =
      ∑ j, ∑ s : Fin (n j), ∑ a, √((∑ l, n l : ℕ) : ℝ) * (√(n j : ℝ))⁻¹ * t j a *
        x a (σ (kSampleBlock n j s)) := by
    have e1 : combStat (permArr c n z t) σ = ∑ i, ∑ a, √((∑ l, n l : ℕ) : ℝ) *
        (√(n (kSampleBlockOf n i) : ℝ))⁻¹ * t (kSampleBlockOf n i) a * x a (σ i) -
        ∑ a, (∑ l, kSampleWeight n l * t l a) * ∑ i, x a (σ i) := by
      simp only [combStat, permArr, permCoef, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [e1]
    simp only [hx0, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [sum_eq_sum_kSampleBlock n
      (fun i => ∑ a, √((∑ l, n l : ℕ) : ℝ) * (√(n (kSampleBlockOf n i) : ℝ))⁻¹ *
        t (kSampleBlockOf n i) a * x a (σ i))]
    simp only [kSampleBlockOf_kSampleBlock]
  rw [hlhs, hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  field_simp


/-- The centered scores `c_a(zᵢ) − ℍ_N c_a` of the pooled data. -/
private noncomputable def permScore (c : Fin d → 𝒳 → ℝ) (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (a : Fin d) : Fin (∑ l, n l) → ℝ :=
  centeredScores fun i => c a (z i)

private theorem permArr_eq (c : Fin d → 𝒳 → ℝ) (n : Fin k → ℕ) (z : Fin (∑ l, n l) → 𝒳)
    (t : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) (i p : Fin (∑ l, n l)) :
    permArr c n z t i p = ∑ a, permCoef n t (kSampleBlockOf n i) a * permScore c n z a p := rfl

/-- A truncated square is dominated by the truncated square of a dominating variable. -/
private theorem ite_sq_le_of_abs_le_mul {x y L θ : ℝ} (hL : 0 < L) (hxy : |x| ≤ L * y) :
    (if θ < |x| then x ^ 2 else 0) ≤ L ^ 2 * (if θ / L < |y| then y ^ 2 else 0) := by
  have hy : 0 ≤ y := by
    have := abs_nonneg x
    by_contra h
    push Not at h
    nlinarith
  by_cases h : θ < |x|
  · have h' : θ / L < |y| := by
      rw [abs_of_nonneg hy, div_lt_iff₀ hL]
      linarith [mul_comm L y]
    simp only [h, h', ↓reduceIte]
    have : x ^ 2 ≤ (L * y) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
    nlinarith [this]
  · simp only [h, ↓reduceIte]
    split_ifs <;> positivity

/-- Centred scores are dominated by a multiple of an envelope `F ≥ 1` with `N⁻¹ ∑ F² ≤ B`. -/
private theorem abs_centeredScores_le {N : ℕ} {a F : Fin N → ℝ} (hF1 : ∀ i, 1 ≤ F i)
    (haF : ∀ i, |a i| ≤ F i) {B : ℝ} (hB : (N : ℝ)⁻¹ * ∑ i, F i ^ 2 ≤ B) (i : Fin N) :
    |centeredScores a i| ≤ (1 + B) * F i := by
  have hmean : |scoreMean a| ≤ B := by
    simp only [scoreMean]
    rw [abs_mul, abs_inv, Nat.abs_cast]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    nlinarith [haF i, hF1 i]
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hmean
  simp only [centeredScores]
  calc |a i - scoreMean a| ≤ |a i| + |scoreMean a| := abs_sub _ _
    _ ≤ F i + B := add_le_add (haF i) hmean
    _ ≤ (1 + B) * F i := by nlinarith [hF1 i]

/-- `N uₗ = √N √nₗ` for `N = ∑ⱼ nⱼ > 0`. -/
private theorem natCast_sum_mul_kSampleWeight {n : Fin k → ℕ} (hN : 0 < ∑ l, (n l : ℝ))
    (l : Fin k) : (∑ j, (n j : ℝ)) * kSampleWeight n l = √(∑ j, (n j : ℝ)) * √(n l : ℝ) := by
  have hs : 0 < √(∑ j, (n j : ℝ)) := Real.sqrt_pos.2 hN
  rw [kSampleWeight, Real.sqrt_div (Nat.cast_nonneg _)]
  nth_rewrite 1 [← Real.mul_self_sqrt hN.le]
  field_simp

/-- **A combinatorial central limit theorem for the blocks of a random permutation.** Let pooled
data `z_m` of sizes `N_m = ∑ⱼ n_{mj} → ∞` be split by a uniform random permutation into
blocks of sizes `n_{mj}` with `n_{mj}/N_m → rⱼ > 0`, and let `c₁, …, c_d` be functions with an
envelope `F ≥ 1` such that `N⁻¹ ∑ᵢ F(zᵢ)² ≤ B`, the Lindeberg condition
`N⁻¹ ∑ᵢ F(zᵢ)² 1{F(zᵢ) > ε √N} → 0` holds for every `ε > 0`, and the empirical covariances
`N⁻¹ ∑ᵢ (c_a(zᵢ) − ℍ_N c_a)(c_b(zᵢ) − ℍ_N c_b)` converge to `S_{ab}`. Then the characteristic
function of the block vector `(G̃ⱼ(c_a))_{j,a}`, `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)`, converges at every `t` to
`exp(−½ ∑ⱼ (Πt)ⱼᵀ S (Πt)ⱼ)`, `(Πt)ⱼ = tⱼ − √rⱼ ∑ₗ √rₗ tₗ`: the limit is the law of the
projection `Π Z` of i.i.d. `Zⱼ ∼ N(0, S)` onto the orthogonal complement of `√r`. The blocks
are dependent; the proof applies Hoeffding's combinatorial central limit theorem to the doubly
centered array of the pairing with `t`, whose rank is at most `d`. -/
theorem tendsto_charFun_unifLaw_kSamplePermVec (c : Fin d → 𝒳 → ℝ) {n : ℕ → Fin k → ℕ}
    {z : ∀ m, Fin (∑ l, n m l) → 𝒳} (hN : Tendsto (fun m => ∑ l, n m l) atTop atTop)
    {r : Fin k → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr : ∀ j, Tendsto (fun m => (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop (𝓝 (r j)))
    {F : 𝒳 → ℝ} (hF1 : ∀ x, 1 ≤ F x) (hcF : ∀ a x, |c a x| ≤ F x) {B : ℝ}
    (hB : ∀ m, ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, F (z m i) ^ 2 ≤ B)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
      ∑ i, (if ε * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) then F (z m i) ^ 2 else 0)) atTop
      (𝓝 0))
    {S : Fin d → Fin d → ℝ}
    (hS : ∀ a b, Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i,
      centeredScores (fun i => c a (z m i)) i * centeredScores (fun i => c b (z m i)) i) atTop
      (𝓝 (S a b)))
    (t : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun m => charFun (unifLaw (kSamplePermVec c (n m) (z m))) t) atTop
      (𝓝 (Real.exp (-((∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b) / 2)) : ℂ)) := by
  have hcast : ∀ m, ((∑ l, n m l : ℕ) : ℝ) = ∑ l, (n m l : ℝ) := fun m => Nat.cast_sum _ _
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  have hN2 : ∀ᶠ m in atTop, 2 ≤ ∑ l, n m l := hN.eventually_ge_atTop 2
  have hNpos : ∀ᶠ m in atTop, (0 : ℝ) < ∑ l, (n m l : ℝ) := by
    filter_upwards [hN2] with m hm
    rw [← hcast]
    exact_mod_cast (by omega : 0 < ∑ l, n m l)
  have hS' : ∀ a b, Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
      ∑ i, permScore c (n m) (z m) a i * permScore c (n m) (z m) b i) atTop (𝓝 (S a b)) := hS
  -- the coefficients converge
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : Fin k → Fin d → ℝ,
      β₀ = fun j a => (√(r j))⁻¹ * t j a - ∑ l, √(r l) * t l a := ⟨_, rfl⟩
  have hβ : ∀ j a, Tendsto (fun m => permCoef (n m) t j a) atTop (𝓝 (β₀ j a)) := by
    intro j a
    rw [hβ₀]
    have h1 : Tendsto (fun m => (√((n m j : ℝ) / ∑ l, (n m l : ℝ)))⁻¹) atTop
        (𝓝 (√(r j))⁻¹) :=
      ((Real.continuous_sqrt.tendsto _).comp (hr j)).inv₀
        (Real.sqrt_pos.2 (hr0 j)).ne'
    have h2 : ∀ l, Tendsto (fun m => kSampleWeight (n m) l) atTop (𝓝 (√(r l))) := fun l =>
      (Real.continuous_sqrt.tendsto _).comp (hr l)
    have h3 := (h1.mul_const (t j a)).sub (tendsto_finsetSum Finset.univ fun l _ =>
      (h2 l).mul_const (t l a))
    refine h3.congr' ?_
    filter_upwards [hNpos] with m hm
    simp only [permCoef]
    congr 1
    rw [hcast, Real.sqrt_div (Nat.cast_nonneg _), inv_div, div_eq_mul_inv]
  -- bounds on the coefficients and the scores
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ j, ∑ a, (|β₀ j a| + 1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => by positivity
  have hcoefK : ∀ᶠ m in atTop, ∀ j a, |permCoef (n m) t j a| ≤ K := by
    refine eventually_all.2 fun j => eventually_all.2 fun a => ?_
    filter_upwards [(hβ j a).eventually (Metric.ball_mem_nhds _ one_pos)] with m hm
    rw [Real.dist_eq] at hm
    have h1 : |permCoef (n m) t j a| ≤ |β₀ j a| + 1 := by
      have := abs_sub_abs_le_abs_sub (permCoef (n m) t j a) (β₀ j a)
      linarith
    refine h1.trans ?_
    calc |β₀ j a| + 1 ≤ ∑ a, (|β₀ j a| + 1) :=
          Finset.single_le_sum (f := fun a => |β₀ j a| + 1) (fun _ _ => by positivity)
            (Finset.mem_univ a)
      _ ≤ K := hK ▸ Finset.single_le_sum (f := fun j => ∑ a, (|β₀ j a| + 1))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j)
  have hxF : ∀ m a i, |permScore c (n m) (z m) a i| ≤ (1 + B) * F (z m i) := fun m a i =>
    abs_centeredScores_le (fun i => hF1 (z m i)) (fun i => hcF a (z m i)) (hB m) i
  -- the array
  have hrow : ∀ m i, ∑ p, permArr c (n m) (z m) t i p = 0 := by
    intro m i
    simp only [permArr_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum, permScore, sum_centeredScores, mul_zero]
  have hcol : ∀ᶠ m in atTop, ∀ p, ∑ i, permArr c (n m) (z m) t i p = 0 := by
    filter_upwards [hNpos] with m hm p
    simp only [permArr_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_mul]
    have h0 : ∑ i, permCoef (n m) t (kSampleBlockOf (n m) i) a = 0 := by
      rw [sum_comp_kSampleBlockOf (n m) (fun j => permCoef (n m) t j a)]
      simp only [permCoef, Nat.cast_sum]
      have e1 : ∀ j, n m j • (√(∑ l, (n m l : ℝ)) * (√(n m j : ℝ))⁻¹ * t j a -
          ∑ l, kSampleWeight (n m) l * t l a) = √(∑ l, (n m l : ℝ)) * √(n m j : ℝ) * t j a -
          (n m j : ℝ) * ∑ l, kSampleWeight (n m) l * t l a := fun j => by
        have hs := mul_inv_sqrt_self (n m j : ℝ)
        rw [nsmul_eq_mul]
        linear_combination (√(∑ l, (n m l : ℝ)) * t j a) * hs
      rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.mul_sum]
      simp only [← mul_assoc, natCast_sum_mul_kSampleWeight hm]
      exact sub_self _
    rw [h0, zero_mul]
  -- the variance
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ∑ a, ∑ b, (∑ j, r j * β₀ j a * β₀ j b) * S a b := ⟨_, rfl⟩
  have hvt : Tendsto (fun m => (((∑ l, n m l : ℕ) : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ p, permArr c (n m) (z m) t i p ^ 2) atTop (𝓝 v) := by
    have h1 : ∀ a b, Tendsto (fun m => ∑ j, (n m j : ℝ) / (∑ l, (n m l : ℝ)) *
        permCoef (n m) t j a * permCoef (n m) t j b) atTop
        (𝓝 (∑ j, r j * β₀ j a * β₀ j b)) := fun a b =>
      tendsto_finsetSum _ fun j _ => ((hr j).mul (hβ j a)).mul (hβ j b)
    have h2 : ∀ a b, Tendsto (fun m => (∑ j, (n m j : ℝ) / (∑ l, (n m l : ℝ)) *
        permCoef (n m) t j a * permCoef (n m) t j b) * (((∑ l, n m l : ℕ) : ℝ)⁻¹ *
        ∑ i, permScore c (n m) (z m) a i * permScore c (n m) (z m) b i)) atTop
        (𝓝 ((∑ j, r j * β₀ j a * β₀ j b) * S a b)) := fun a b => (h1 a b).mul (hS' a b)
    have hlim : Tendsto (fun m => ∑ a, ∑ b, (∑ j, (n m j : ℝ) / (∑ l, (n m l : ℝ)) *
        permCoef (n m) t j a * permCoef (n m) t j b) * (((∑ l, n m l : ℕ) : ℝ)⁻¹ *
        ∑ i, permScore c (n m) (z m) a i * permScore c (n m) (z m) b i)) atTop (𝓝 v) := by
      rw [hv]
      exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => h2 a b
    refine hlim.congr' ?_
    filter_upwards [hNpos] with m hm
    have hN0 : ((∑ l, n m l : ℕ) : ℝ) ≠ 0 := by rw [hcast]; exact hm.ne'
    simp only [permArr_eq]
    rw [sum_sum_sum_mul_sq (fun a i => permCoef (n m) t (kSampleBlockOf (n m) i) a)
      (permScore c (n m) (z m)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_comp_kSampleBlockOf (n m) (fun j => permCoef (n m) t j a * permCoef (n m) t j b)]
    simp only [nsmul_eq_mul, ← hcast]
    have e : ∑ j, (n m j : ℝ) / ((∑ l, n m l : ℕ) : ℝ) * permCoef (n m) t j a *
        permCoef (n m) t j b = ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
        ∑ j, (n m j : ℝ) * (permCoef (n m) t j a * permCoef (n m) t j b) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e]
    field_simp
  -- the Lindeberg condition
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = d * K * (1 + B) + 1 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hLdef]; positivity
  have harrL : ∀ᶠ m in atTop, ∀ i p, |permArr c (n m) (z m) t i p| ≤ L * F (z m p) := by
    filter_upwards [hcoefK] with m hm i p
    rw [permArr_eq]
    have hF0 : 0 ≤ F (z m p) := le_trans zero_le_one (hF1 _)
    calc |∑ a, permCoef (n m) t (kSampleBlockOf (n m) i) a * permScore c (n m) (z m) a p|
        ≤ ∑ a, |permCoef (n m) t (kSampleBlockOf (n m) i) a * permScore c (n m) (z m) a p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin d, K * ((1 + B) * F (z m p)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hm _ a) (hxF m a p) (abs_nonneg _) hK0
      _ = d * K * (1 + B) * F (z m p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ L * F (z m p) := by
          rw [hLdef]
          nlinarith
  have hLind : ∀ ε > 0, Tendsto (fun m => (((∑ l, n m l : ℕ) : ℝ) ^ 2)⁻¹ *
      combLindSum (permArr c (n m) (z m) t) (ε * √((∑ l, n m l : ℕ) : ℝ))) atTop (𝓝 0) := by
    intro ε hε
    have hlim := (hL (ε / L) (div_pos hε hL0)).const_mul (L ^ 2)
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun m =>
      mul_nonneg (by positivity) (combLindSum_nonneg _ _)) ?_ hlim
    filter_upwards [harrL, hNpos] with m hm hmpos
    have hN0 : ((∑ l, n m l : ℕ) : ℝ) ≠ 0 := by rw [hcast]; exact hmpos.ne'
    have hpt : ∀ i p, (if ε * √((∑ l, n m l : ℕ) : ℝ) < |permArr c (n m) (z m) t i p| then
        permArr c (n m) (z m) t i p ^ 2 else 0) ≤ L ^ 2 *
        (if ε / L * √((∑ l, n m l : ℕ) : ℝ) < F (z m p) then F (z m p) ^ 2 else 0) := by
      intro i p
      have h := ite_sq_le_of_abs_le_mul (θ := ε * √((∑ l, n m l : ℕ) : ℝ)) hL0 (hm i p)
      rwa [mul_div_right_comm, abs_of_pos (lt_of_lt_of_le zero_lt_one (hF1 _))] at h
    calc (((∑ l, n m l : ℕ) : ℝ) ^ 2)⁻¹ *
          combLindSum (permArr c (n m) (z m) t) (ε * √((∑ l, n m l : ℕ) : ℝ))
        ≤ (((∑ l, n m l : ℕ) : ℝ) ^ 2)⁻¹ * ∑ _i : Fin (∑ l, n m l), ∑ p, L ^ 2 *
          (if ε / L * √((∑ l, n m l : ℕ) : ℝ) < F (z m p) then F (z m p) ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun p _ => hpt i p) (by positivity)
      _ = L ^ 2 * (((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ p,
          (if ε / L * √((∑ l, n m l : ℕ) : ℝ) < F (z m p) then F (z m p) ^ 2 else 0)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          field_simp
  -- the cross term
  have hV : Tendsto (fun m => (((∑ l, n m l : ℕ) : ℝ) ^ 2)⁻¹ *
      (((∑ l, n m l).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (∑ l, n m l)),
        |combCross (permArr c (n m) (z m) t) σ|)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (d * K ^ 2) * (d * ((1 + B) ^ 2 * B)) := ⟨_, rfl⟩
    have hinv : Tendsto (fun m => C * (((∑ l, n m l : ℕ) : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ) - 1) atTop atTop := by
        have := tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (tendsto_natCast_atTop_atTop.comp hN)
        simpa [sub_eq_add_neg] using this
      have := (tendsto_inv_atTop_zero.comp h1).const_mul C
      rw [mul_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun m => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => abs_nonneg _))) ?_ hinv
    filter_upwards [hN2, hcoefK] with m hm hmK
    have h2 : (2 : ℝ) ≤ ((∑ l, n m l : ℕ) : ℝ) := by exact_mod_cast hm
    have hbd := avg_perm_abs_combCross_le_of_lowRank hm
      (fun a i => permCoef (n m) t (kSampleBlockOf (n m) i) a) (permScore c (n m) (z m))
      (fun a => sum_centeredScores _)
    have hA : ∑ a, ∑ i, permCoef (n m) t (kSampleBlockOf (n m) i) a ^ 2 ≤
        d * K ^ 2 * ((∑ l, n m l : ℕ) : ℝ) := by
      calc ∑ a, ∑ i, permCoef (n m) t (kSampleBlockOf (n m) i) a ^ 2
          ≤ ∑ _a : Fin d, ∑ _i : Fin (∑ l, n m l), K ^ 2 := Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun i _ => by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hmK _ a) 2
        _ = d * K ^ 2 * ((∑ l, n m l : ℕ) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hX : ∑ a, ∑ p, permScore c (n m) (z m) a p ^ 2 ≤
        d * ((1 + B) ^ 2 * B) * ((∑ l, n m l : ℕ) : ℝ) := by
      have hBm := hB m
      have hN0 : (0 : ℝ) < ((∑ l, n m l : ℕ) : ℝ) := by linarith
      calc ∑ a, ∑ p, permScore c (n m) (z m) a p ^ 2
          ≤ ∑ _a : Fin d, ∑ p, (1 + B) ^ 2 * F (z m p) ^ 2 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun p _ => by
              rw [← mul_pow, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hxF m a p) 2
        _ = d * ((1 + B) ^ 2 * ∑ p, F (z m p) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
        _ ≤ d * ((1 + B) ^ 2 * (B * ((∑ l, n m l : ℕ) : ℝ))) := by
            gcongr
            rw [inv_mul_le_iff₀ hN0] at hBm
            linarith
        _ = d * ((1 + B) ^ 2 * B) * ((∑ l, n m l : ℕ) : ℝ) := by ring
    have hN1 : (0 : ℝ) < ((∑ l, n m l : ℕ) : ℝ) - 1 := by linarith
    calc (((∑ l, n m l : ℕ) : ℝ) ^ 2)⁻¹ * (((∑ l, n m l).factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (∑ l, n m l)), |combCross (permArr c (n m) (z m) t) σ|)
        ≤ (((∑ l, n m l : ℕ) : ℝ) ^ 2)⁻¹ * ((d * K ^ 2 * ((∑ l, n m l : ℕ) : ℝ)) *
          (d * ((1 + B) ^ 2 * B) * ((∑ l, n m l : ℕ) : ℝ)) /
          (((∑ l, n m l : ℕ) : ℝ) - 1)) := by
          refine mul_le_mul_of_nonneg_left (hbd.trans ?_) (by positivity)
          gcongr
      _ = C * (((∑ l, n m l : ℕ) : ℝ) - 1)⁻¹ := by
          have hN0 : ((∑ l, n m l : ℕ) : ℝ) ≠ 0 := by linarith
          rw [hC]
          field_simp
  -- conclusion
  have hcf := tendsto_combCharFun_of_lindeberg (N := fun m => ∑ l, n m l) hN
    (fun m => permArr c (n m) (z m) t) (Eventually.of_forall hrow) hcol hvt hLind hV 1
  have hQ : ∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
      (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b = v * 1 ^ 2 := by
    have e : ∀ j a, t j a - √(r j) * ∑ l, √(r l) * t l a = √(r j) * β₀ j a := fun j a => by
      have hs : √(r j) ≠ 0 := (Real.sqrt_pos.2 (hr0 j)).ne'
      simp only [hβ₀]
      field_simp
    simp only [e, hv, one_pow, mul_one, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    have hr' := Real.mul_self_sqrt (hr0 j).le
    linear_combination (β₀ j a * β₀ j b * S a b) * hr'
  rw [show -((∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
      (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b) / 2) = -(v * 1 ^ 2 / 2) by
    rw [hQ]]
  refine hcf.congr' ?_
  filter_upwards [hN2] with m hm
  rw [charFun_unifLaw, combCharFun, Fintype.card_perm, Fintype.card_fin]
  apply congrArg (fun z : ℂ => ((∑ l, n m l : ℕ).factorial : ℂ)⁻¹ * z)
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [inner_kSamplePermVec c (n m) (z m) σ t (by omega)]

end JointCLT

/-! ### The deterministic core -/

section Core

/-- `d_BL` convergence of finite uniform laws is weak convergence of the maps under the uniform
law of the index. -/
private theorem weakConv_unifLaw_id_of_tendsto_dBL_aux {B : Type*} [PseudoMetricSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {T : ℕ → Type*} [∀ i, Fintype (T i)]
    [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
    (a : ∀ i, T i → B) {L : Measure B} [IsProbabilityMeasure L]
    (ha : Tendsto (fun i => dBL (unifLaw (a i)) L) atTop (𝓝 0)) :
    WeakConv (fun i => unifLaw (id : T i → T i)) a atTop L := by
  intro f
  have ht := tendsto_of_tendsto_dBL
    (μs := fun i => (⟨unifLaw (a i), inferInstance⟩ : ProbabilityMeasure B))
    (μ := ⟨L, inferInstance⟩) ha
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht) f).congr fun i => ?_
  rw [outerExp_comp_eq_integral_map (measurable_of_finite _) f,
    map_unifLaw _ (measurable_of_finite _)]
  rfl

/-- Weak convergence of real maps under the uniform law of a finite index is `d_BL`
convergence of their uniform laws. -/
private theorem tendsto_dBL_unifLaw_of_weakConv_aux {T : ℕ → Type*} [∀ i, Fintype (T i)]
    [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
    (a : ∀ i, T i → ℝ) {L : Measure ℝ} [IsProbabilityMeasure L]
    (h : WeakConv (fun i => unifLaw (id : T i → T i)) a atTop L) :
    Tendsto (fun i => dBL (unifLaw (a i)) L) atTop (𝓝 0) := by
  let q : ℕ → ProbabilityMeasure ℝ := fun i => ⟨unifLaw (a i), inferInstance⟩
  let q₀ : ProbabilityMeasure ℝ := ⟨L, inferInstance⟩
  have hq : Tendsto q atTop (𝓝 q₀) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    refine (h g).congr fun i => ?_
    rw [outerExp_comp_eq_integral_map (measurable_of_finite _) g,
      map_unifLaw _ (measurable_of_finite _)]
    rfl
  have h2 := tendsto_dBL_of_tendsto hq
  exact h2

/-- The discrete σ-algebra on the permutations of `Fin N`. -/
@[instance_reducible] private def permMeasurableSpace (N : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

attribute [local instance] permMeasurableSpace

private theorem permMeasurableSingletonClass (N : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin N)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] permMeasurableSingletonClass

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {k d : ℕ}

/-- The quadratic form `sᵀ A s`. -/
private theorem dotProduct_mulVec_eq_sum (A : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) :
    s ⬝ᵥ A *ᵥ s = ∑ a, ∑ b, s a * s b * A a b := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The block coordinates of the block vector are the marginals of the block processes. -/
private theorem kSamplePermVec_ofLp (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : Fin k → ℕ)
    (z : Fin (∑ l, n l) → 𝒳) (σ : Equiv.Perm (Fin (∑ l, n l))) (c : Fin d → 𝓕) (j : Fin k) :
    (kSamplePermVec (fun a => (c a : 𝒳 → ℝ)) n z σ).ofLp j =
      coordVec c (resampleProcLInf hG z fun s => σ (kSampleBlock n j s)) := by
  ext a
  simp [kSamplePermVec, coordVec, resampleProcLInf_apply, centeredScores, scoreMean]

/-- The orthogonal projection of `(yⱼ)ⱼ` onto the complement of `√r`, coordinatewise. -/
private noncomputable def permProj (r : Fin k → ℝ) (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    Fin k → EuclideanSpace ℝ (Fin d) :=
  fun j => WithLp.toLp 2 fun a => y j a - √(r j) * ∑ l, √(r l) * y l a

private theorem continuous_permProj (r : Fin k → ℝ) :
    Continuous (permProj (d := d) r) := by
  unfold permProj
  fun_prop

/-- The inner product on `PiLp 2` of Euclidean spaces, in coordinates. -/
private theorem inner_toLp_toLp (u v : Fin k → EuclideanSpace ℝ (Fin d)) :
    ⟪(WithLp.toLp 2 u : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))), WithLp.toLp 2 v⟫ =
      ∑ j, ∑ a, u j a * v j a := by
  simp [PiLp.inner_apply, mul_comm]

/-- The projection is self-adjoint. -/
private theorem inner_toLp_permProj (r : Fin k → ℝ) (y w : Fin k → EuclideanSpace ℝ (Fin d)) :
    ⟪(WithLp.toLp 2 (permProj r y) : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))),
      WithLp.toLp 2 w⟫ =
    ⟪(WithLp.toLp 2 y : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))),
      WithLp.toLp 2 (permProj r w)⟫ := by
  have e1 : ∑ j, ∑ a, √(r j) * (∑ l, √(r l) * y l a) * w j a =
      ∑ a, (∑ l, √(r l) * y l a) * (∑ j, √(r j) * w j a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, ∑ a, y j a * (√(r j) * ∑ l, √(r l) * w l a) =
      ∑ a, (∑ l, √(r l) * y l a) * (∑ j, √(r j) * w j a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc ⟪(WithLp.toLp 2 (permProj r y) : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))),
        WithLp.toLp 2 w⟫
      = ∑ j, ∑ a, (y j a - √(r j) * ∑ l, √(r l) * y l a) * w j a := by
        rw [inner_toLp_toLp]; rfl
    _ = ∑ j, ∑ a, y j a * w j a - ∑ j, ∑ a, √(r j) * (∑ l, √(r l) * y l a) * w j a := by
        simp only [sub_mul, Finset.sum_sub_distrib]
    _ = ∑ j, ∑ a, y j a * w j a - ∑ j, ∑ a, y j a * (√(r j) * ∑ l, √(r l) * w l a) := by
        rw [e1, e2]
    _ = ∑ j, ∑ a, y j a * (w j a - √(r j) * ∑ l, √(r l) * w l a) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
    _ = ⟪(WithLp.toLp 2 y : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))),
          WithLp.toLp 2 (permProj r w)⟫ := by
        rw [inner_toLp_toLp]; rfl

/-- The quadratic form of the projected vector with a single nonzero block. -/
private theorem quad_permProj_single {r : Fin k → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (hr1 : ∑ j, r j = 1) (A : Fin d → Fin d → ℝ) (j : Fin k)
    (s : EuclideanSpace ℝ (Fin d)) :
    ∑ l, ∑ a, ∑ b, ((WithLp.toLp 2 (Pi.single j s) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l a -
        √(r l) * ∑ l', √(r l') * (WithLp.toLp 2 (Pi.single j s) :
          PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l' a) *
      ((WithLp.toLp 2 (Pi.single j s) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l b -
        √(r l) * ∑ l', √(r l') * (WithLp.toLp 2 (Pi.single j s) :
          PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l' b) * A a b =
    (1 - r j) * ∑ a, ∑ b, s a * s b * A a b := by
  classical
  set w : Fin k → ℝ := fun l => (if l = j then 1 else 0) - √(r l) * √(r j) with hw
  have hcoord : ∀ l a, (WithLp.toLp 2 (Pi.single j s) :
      PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l a -
      √(r l) * ∑ l', √(r l') * (WithLp.toLp 2 (Pi.single j s) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l' a = w l * s a := by
    intro l a
    have hsum : ∑ l', √(r l') * (WithLp.toLp 2 (Pi.single j s) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) l' a = √(r j) * s a := by
      rw [Finset.sum_eq_single j (fun l' _ hl' => by simp [hl'])
        (by simp)]
      simp
    rw [hsum]
    by_cases hl : l = j
    · subst hl; simp [hw]; ring
    · simp [hw, hl]; ring
  have hw2 : ∑ l, w l ^ 2 = 1 - r j := by
    have e : ∀ l, w l ^ 2 = (if l = j then 1 - 2 * r j else 0) + r l * r j := by
      intro l
      have hl' := Real.mul_self_sqrt (hr0 l)
      have hj' := Real.mul_self_sqrt (hr0 j)
      by_cases hl : l = j
      · subst hl; simp only [hw, ite_true]; nlinarith
      · simp only [hw, hl, ite_false]; nlinarith
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul, hr1]
    ring
  simp only [hcoord]
  rw [← hw2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring


/-- Pairing with a vector supported on one block. -/
private theorem inner_toLp_single (y : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)))
    (j : Fin k) (s : EuclideanSpace ℝ (Fin d)) :
    ⟪y, (WithLp.toLp 2 (Pi.single j s) : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)))⟫ =
      ⟪y.ofLp j, s⟫ := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single j (fun l _ hl => by simp [hl])
    (by simp)]
  simp

/-- The characteristic function of the projected Gaussian limit. -/
private theorem charFun_map_permProj {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (r : Fin k → ℝ) (t : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))) :
    charFun (((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map (permProj r)).map
      (WithLp.toLp 2)) t =
      (Real.exp (-((∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b) / 2)) : ℂ) := by
  have hm : Measurable (permProj (d := d) r) := (continuous_permProj r).measurable
  have h1 : charFun (((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      (permProj r)).map (WithLp.toLp 2)) t =
      charFun ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map (WithLp.toLp 2))
        (WithLp.toLp 2 (permProj r t.ofLp)) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_map hm.aemeasurable (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with y
    rw [← inner_toLp_permProj r y t.ofLp]
  have hq : ∀ j, charFun (multivariateGaussian 0 S)
      ((WithLp.toLp 2 (permProj r t.ofLp) :
        PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d))).ofLp j) =
      (Real.exp (-((∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b) / 2)) : ℂ) := by
    intro j
    rw [charFun_multivariateGaussian hS, Complex.ofReal_exp]
    congr 1
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, dotProduct_mulVec_eq_sum]
    simp only [permProj, PiLp.toLp_apply]
    push_cast
    ring
  rw [h1, charFun_pi, Finset.prod_congr rfl fun j _ => hq j, ← Complex.ofReal_prod,
    ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, Finset.sum_div]

/-- **The marginals of the permutation statistic converge** to those of `∑_{j<k} Zⱼ²`. -/
private theorem weakConv_coordVec_kSamplePermProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (c : Fin d → 𝓕)
    {r : Fin (k + 1) → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {νB : Fin (k + 1) → Measure (LInf 𝓕)} [∀ j, IsProbabilityMeasure (νB j)]
    (hmB : ∀ j, (νB j).map (coordVec c) = multivariateGaussian 0 ((1 - r j) • S))
    {F : 𝒳 → ℝ} (hF1 : ∀ x, 1 ≤ F x) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {B : ℝ}
    {n : ℕ → Fin (k + 1) → ℕ} {z : ∀ m, Fin (∑ l, n m l) → 𝒳}
    (hN : Tendsto (fun m => ∑ l, n m l) atTop atTop)
    (hr : ∀ j, Tendsto (fun m => (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop (𝓝 (r j)))
    (hB : ∀ m, ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, F (z m i) ^ 2 ≤ B)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
      ∑ i, (if ε * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) then F (z m i) ^ 2 else 0)) atTop
      (𝓝 0))
    (hblock : ∀ j, Tendsto (fun m => dBL (kSampleBlockLaw hG (n m) (z m) j) (νB j)) atTop
      (𝓝 0)) :
    WeakConv (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m σ => coordVec c (kSamplePermProc hG (n m) (z m) σ)) atTop
      ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map kSampleSqSum) := by
  classical
  intro h
  obtain ⟨c', hc'⟩ : ∃ c' : Fin d → 𝒳 → ℝ, c' = fun a => (c a : 𝒳 → ℝ) := ⟨_, rfl⟩
  let Φ : PiLp 2 (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun y => kSampleSqSum fun j => y.ofLp j
  have hΦ : Continuous Φ := continuous_kSampleSqSum.comp (PiLp.continuous_ofLp 2 _)
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  have hrs : ∑ j, r j = 1 := by
    have h1 : Tendsto (fun m => ∑ j, (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop
        (𝓝 (∑ j, r j)) := tendsto_finsetSum _ fun j _ => hr j
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hN.eventually_gt_atTop 0] with m hm
    have : (0 : ℝ) < ∑ l, (n m l : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hm
    rw [← Finset.sum_div, div_self this.ne']
  -- the expectations as integrals against the law of the block vector
  have hE : ∀ m, outerExp (unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun σ => h (coordVec c (kSamplePermProc hG (n m) (z m) σ))) =
      ∫ y, h (Φ y) ∂unifLaw (kSamplePermVec c' (n m) (z m)) := by
    intro m
    rw [outerExp_comp_eq_integral_map (measurable_of_finite _) h,
      map_unifLaw _ (measurable_of_finite _), integral_unifLaw, integral_unifLaw]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Function.comp_apply, id]
    congr 1
    rw [coordVec_kSamplePermProc]
    show _ = kSampleSqSum fun j => (kSamplePermVec c' (n m) (z m) σ).ofLp j
    congr 1
    funext j
    rw [hc', kSamplePermVec_ofLp hG (n m) (z m) σ c j]
  -- the limit law
  set Λ := ((Measure.pi fun _ : Fin (k + 1) => multivariateGaussian 0 S).map
    (permProj r)).map (WithLp.toLp 2) with hΛdef
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin (k + 1) =>
      multivariateGaussian 0 S).map (permProj r)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_permProj r).measurable.aemeasurable).2 inferInstance
  have hΛ : IsProbabilityMeasure Λ :=
    (Measure.isProbabilityMeasure_map_iff
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable).2 inferInstance
  have hlimE : ∫ y, h (Φ y) ∂Λ =
      ∫ x, h x ∂((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map kSampleSqSum) := by
    have hu : ∑ j, √(r j) ^ 2 = 1 := by
      simp only [Real.sq_sqrt (hr0 _).le, hrs]
    rw [← map_kSampleQuad_pi_multivariateGaussian hS hu, hΛdef,
      integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
        (show Continuous fun y => h (Φ y) from h.continuous.comp hΦ).aestronglyMeasurable,
      integral_map (continuous_permProj r).measurable.aemeasurable
        (show Continuous fun y => h (Φ (WithLp.toLp 2 y)) from
          (h.continuous.comp hΦ).comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable,
      integral_map (show Continuous (kSampleQuad (d := d) fun j => √(r j)) from
        by unfold kSampleQuad; fun_prop).measurable.aemeasurable
        h.continuous.aestronglyMeasurable]
    rfl
  -- the empirical covariances are bounded
  obtain ⟨Sh, hSh⟩ : ∃ Sh : ℕ → Fin d → Fin d → ℝ, Sh = fun m a b =>
      ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, centeredScores (fun i => c' a (z m i)) i *
        centeredScores (fun i => c' b (z m i)) i := ⟨_, rfl⟩
  have hR : 0 ≤ (1 + B) ^ 2 * B := by positivity
  have hShb : ∀ m, Sh m ∈ Metric.closedBall (0 : Fin d → Fin d → ℝ) ((1 + B) ^ 2 * B) := by
    intro m
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
    intro a
    rw [pi_norm_le_iff_of_nonneg hR]
    intro b
    rw [Real.norm_eq_abs, hSh]
    have hxa : ∀ e i, |centeredScores (fun i => c' e (z m i)) i| ≤ (1 + B) * F (z m i) :=
      fun e i => abs_centeredScores_le (fun i => hF1 (z m i))
        (fun i => by rw [hc']; exact hF _ (c e).2 _) (hB m) i
    rw [abs_mul, abs_inv, Nat.abs_cast]
    calc ((∑ l, n m l : ℕ) : ℝ)⁻¹ * |∑ i, centeredScores (fun i => c' a (z m i)) i *
          centeredScores (fun i => c' b (z m i)) i|
        ≤ ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, (1 + B) ^ 2 * F (z m i) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
          rw [abs_mul]
          have h1 := hxa a i
          have h2 := hxa b i
          have h3 : 0 ≤ (1 + B) * F (z m i) := le_trans (abs_nonneg _) h1
          nlinarith [abs_nonneg (centeredScores (fun i => c' a (z m i)) i),
            abs_nonneg (centeredScores (fun i => c' b (z m i)) i)]
      _ = (1 + B) ^ 2 * (((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, F (z m i) ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 + B) ^ 2 * B := mul_le_mul_of_nonneg_left (hB m) (by positivity)
  -- pass to subsequences
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨S', -, ψ, hψ, hSψ⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall
    (fun i => hShb (ns i))
  have hθ : Tendsto (fun i => ns (ψ i)) atTop atTop := hns.comp hψ.tendsto_atTop
  have hSθ : ∀ a b, Tendsto (fun i => ((∑ l, n (ns (ψ i)) l : ℕ) : ℝ)⁻¹ *
      ∑ p, centeredScores (fun p => c' a (z (ns (ψ i)) p)) p *
        centeredScores (fun p => c' b (z (ns (ψ i)) p)) p) atTop (𝓝 (S' a b)) := by
    intro a b
    have := ((continuous_apply b).tendsto _).comp (((continuous_apply a).tendsto _).comp hSψ)
    rw [hSh] at this
    exact this
  -- the combinatorial central limit theorem along the subsequence
  have hclt : ∀ t, Tendsto (fun i => charFun (unifLaw (kSamplePermVec c' (n (ns (ψ i)))
      (z (ns (ψ i))))) t) atTop (𝓝 (Real.exp (-((∑ j, ∑ a, ∑ b,
        (t j a - √(r j) * ∑ l, √(r l) * t l a) * (t j b - √(r j) * ∑ l, √(r l) * t l b) *
          S' a b) / 2)) : ℂ)) := fun t =>
    tendsto_charFun_unifLaw_kSamplePermVec c' (n := fun i => n (ns (ψ i)))
      (z := fun i => z (ns (ψ i))) (hN.comp hθ) hr0 (fun j => (hr j).comp hθ) hF1
      (fun a x => by rw [hc']; exact hF _ (c a).2 x) (fun i => hB (ns (ψ i)))
      (fun ε hε => (hL ε hε).comp hθ) hSθ t
  -- identification of the covariance through the block laws
  have hid : ∀ (j : Fin (k + 1)) (s : EuclideanSpace ℝ (Fin d)),
      ∑ a, ∑ b, s a * s b * S' a b = ∑ a, ∑ b, s a * s b * S a b := by
    intro j s
    have hpm : ∀ i, IsProbabilityMeasure (kSampleBlockLaw hG (n (ns (ψ i))) (z (ns (ψ i))) j) :=
      fun i => isProbabilityMeasure_unifLaw _
    have hp := tendsto_of_tendsto_dBL
      (μs := fun i => (⟨kSampleBlockLaw hG (n (ns (ψ i))) (z (ns (ψ i))) j, hpm i⟩ :
        ProbabilityMeasure (LInf 𝓕)))
      (μ := ⟨νB j, inferInstance⟩) ((hblock j).comp hθ)
    have hpc := ((ProbabilityMeasure.continuous_map (continuous_coordVec c)).tendsto _).comp hp
    have hch : Tendsto (fun i => charFun ((kSampleBlockLaw hG (n (ns (ψ i))) (z (ns (ψ i))) j).map
        (coordVec c)) s) atTop (𝓝 (charFun ((νB j).map (coordVec c)) s)) :=
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hpc) s
    rw [hmB j, charFun_multivariateGaussian (hS.smul (by linarith [hr1 j]))] at hch
    have hsame : ∀ i, charFun ((kSampleBlockLaw hG (n (ns (ψ i))) (z (ns (ψ i))) j).map
        (coordVec c)) s = charFun (unifLaw (kSamplePermVec c' (n (ns (ψ i)))
          (z (ns (ψ i))))) (WithLp.toLp 2 (Pi.single j s)) := by
      intro i
      rw [kSampleBlockLaw, map_unifLaw _ (continuous_coordVec c).measurable, charFun_unifLaw,
        charFun_unifLaw]
      apply congrArg (fun z : ℂ => (Fintype.card (Equiv.Perm (Fin (∑ l, n (ns (ψ i)) l))) : ℂ)⁻¹ * z)
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [inner_toLp_single, hc', kSamplePermVec_ofLp hG _ _ σ c j]
      rfl
    have hlimB : Complex.exp (↑⟪s, (0 : EuclideanSpace ℝ (Fin d))⟫ * Complex.I -
        ↑(s.ofLp ⬝ᵥ ((1 - r j) • S) *ᵥ s.ofLp) / 2) =
        (Real.exp (-(((1 - r j) * ∑ a, ∑ b, s a * s b * S a b) / 2)) : ℂ) := by
      rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_exp]
      congr 1
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_eq_sum]
      push_cast
      ring
    rw [hlimB] at hch
    have h2 := hclt (WithLp.toLp 2 (Pi.single j s))
    rw [quad_permProj_single (fun l => (hr0 l).le) hrs S' j s] at h2
    have h3 := tendsto_nhds_unique (hch.congr fun i => hsame i) h2
    have h3' := Real.exp_injective (Complex.ofReal_injective h3)
    have h1r : 0 < 1 - r j := by linarith [hr1 j]
    have h4 : (1 - r j) * ∑ a, ∑ b, s a * s b * S a b =
        (1 - r j) * ∑ a, ∑ b, s a * s b * S' a b := by linarith
    exact (mul_left_cancel₀ h1r.ne' h4).symm
  have hQ : ∀ t : PiLp 2 (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin d)),
      ∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S' a b =
      ∑ j, ∑ a, ∑ b, (t j a - √(r j) * ∑ l, √(r l) * t l a) *
        (t j b - √(r j) * ∑ l, √(r l) * t l b) * S a b := by
    intro t
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hid j (WithLp.toLp 2 fun a => t j a - √(r j) * ∑ l, √(r l) * t l a)
    simpa only [PiLp.toLp_apply] using this
  -- Lévy's continuity theorem
  let pV : ℕ → ProbabilityMeasure (PiLp 2 (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin d))) :=
    fun i => ⟨unifLaw (kSamplePermVec c' (n (ns (ψ i))) (z (ns (ψ i)))),
      isProbabilityMeasure_unifLaw _⟩
  let pΛ : ProbabilityMeasure (PiLp 2 (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin d))) :=
    ⟨Λ, hΛ⟩
  have hlev : Tendsto pV atTop (𝓝 pΛ) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    have e : charFun Λ t = _ := charFun_map_permProj hS r t
    show Tendsto (fun i => charFun (unifLaw (kSamplePermVec c' (n (ns (ψ i)))
      (z (ns (ψ i))))) t) atTop (𝓝 (charFun Λ t))
    rw [e, ← hQ t]
    exact hclt t
  have hint : Tendsto (fun i => ∫ y, h (Φ y) ∂unifLaw (kSamplePermVec c' (n (ns (ψ i)))
      (z (ns (ψ i))))) atTop (𝓝 (∫ y, h (Φ y) ∂Λ)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlev) (h.compContinuous ⟨Φ, hΦ⟩)
  refine ⟨ψ, ?_⟩
  rw [← hlimE]
  exact hint.congr fun i => (hE _).symm

/-- Limits of the block proportions sum to one. -/
private theorem sum_eq_one_of_tendsto_ratio {n : ℕ → Fin (k + 1) → ℕ}
    (hN : Tendsto (fun m => ∑ l, n m l) atTop atTop) {r : Fin (k + 1) → ℝ}
    (hr : ∀ j, Tendsto (fun m => (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop (𝓝 (r j))) :
    ∑ j, r j = 1 := by
  have h1 : Tendsto (fun m => ∑ j, (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop
      (𝓝 (∑ j, r j)) := tendsto_finsetSum _ fun j _ => hr j
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hN.eventually_gt_atTop 0] with m hm
  have : (0 : ℝ) < ∑ l, (n m l : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hm
  rw [← Finset.sum_div, div_self this.ne']

/-- With at least two blocks and positive limits summing to one, every limit is below one. -/
private theorem lt_one_of_sum_eq_one {r : Fin (k + 1) → ℝ} (hk : k ≠ 0) (hr0 : ∀ j, 0 < r j)
    (hrs : ∑ j, r j = 1) (j : Fin (k + 1)) : r j < 1 := by
  have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨l, hl⟩ := exists_ne j
  rw [← hrs, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have := Finset.single_le_sum (f := r) (fun i _ => (hr0 i).le)
    (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  linarith [hr0 l]

/-- **Deterministic core of the permutation test for Problem 3.8.2.** Let pooled data `z_m` of
sizes `N_m = ∑ⱼ n_{mj} → ∞` be given, with `k ≠ 0` and block proportions `n_{mj}/N_m → rⱼ > 0`, an
envelope `F ≥ 1` of `𝓕` with `N⁻¹ ∑ᵢ F(zᵢ)² ≤ B` and the Lindeberg condition
`N⁻¹ ∑ᵢ F(zᵢ)² 1{F(zᵢ) > ε√N} → 0` for every `ε > 0`. Suppose that the law of each permutation
block process `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` converges in `d_BL` to a tight law `νBⱼ` with marginals
`N(0, (1 − rⱼ) S c)` (the conclusion of Theorems 3.8.1–3.8.2 for the subsample `j`, whose limit is
`√(1 − rⱼ) 𝔾`), and let `ν` be a tight law with the marginals of `∑_{j<k} Zⱼ²`, `Zⱼ` i.i.d.
`N(0, S c)`. Then the conditional law of `‖K̃‖_𝓕` converges in `d_BL` to `ν ∘ ‖·‖⁻¹`. -/
theorem tendsto_dBL_kSamplePermLaw [Nonempty 𝓕] (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hk : k ≠ 0) {r : Fin (k + 1) → ℝ} (hr0 : ∀ j, 0 < r j)
    {νB : Fin (k + 1) → Measure (LInf 𝓕)} [∀ j, IsProbabilityMeasure (νB j)]
    (htB : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ νB j K)
    (hmB : ∀ j d (c : Fin d → 𝓕), (νB j).map (coordVec c) =
      multivariateGaussian 0 ((1 - r j) • S d c))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → 𝓕), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum)
    {F : 𝒳 → ℝ} (hF1 : ∀ x, 1 ≤ F x) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {B : ℝ}
    {n : ℕ → Fin (k + 1) → ℕ} {z : ∀ m, Fin (∑ l, n m l) → 𝒳}
    (hN : Tendsto (fun m => ∑ l, n m l) atTop atTop)
    (hr : ∀ j, Tendsto (fun m => (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop (𝓝 (r j)))
    (hB : ∀ m, ((∑ l, n m l : ℕ) : ℝ)⁻¹ * ∑ i, F (z m i) ^ 2 ≤ B)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
      ∑ i, (if ε * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) then F (z m i) ^ 2 else 0)) atTop
      (𝓝 0))
    (hblock : ∀ j, Tendsto (fun m => dBL (kSampleBlockLaw hG (n m) (z m) j) (νB j)) atTop
      (𝓝 0)) :
    Tendsto (fun m => dBL (kSamplePermLaw hG (n m) (z m)) (ν.map (‖·‖))) atTop (𝓝 0) := by
  classical
  have hr1 := lt_one_of_sum_eq_one hk hr0 (sum_eq_one_of_tendsto_ratio hN hr)
  have hW : ∀ j, WeakConv (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m σ => resampleProcLInf hG (z m) fun s => σ (kSampleBlock (n m) j s)) atTop
      (νB j) := fun j =>
    weakConv_unifLaw_id_of_tendsto_dBL_aux (T := fun m => Equiv.Perm (Fin (∑ l, n m l)))
      (fun m σ => resampleProcLInf hG (z m) fun s => σ (kSampleBlock (n m) j s)) (hblock j)
  have hGj : ∀ j, AsymptoticallyTight (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m σ => resampleProcLInf hG (z m) fun s => σ (kSampleBlock (n m) j s)) atTop :=
    fun j => (hW j).asymptoticallyTight_of_isTight (htB j)
  have hw : AsymptoticallyTight (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m _ => kSampleWeight (n m)) atTop :=
    asymptoticallyTight_of_forall_mem_isCompact (isCompact_univ_pi fun _ => isCompact_Icc)
      fun m j _ => kSampleWeight_mem_Icc (n m) j
  have hvec := asymptoticallyTight_pi
    (X := fun j m (σ : Equiv.Perm (Fin (∑ l, n m l))) =>
      resampleProcLInf hG (z m) fun s => σ (kSampleBlock (n m) j s)) hGj
  have hpair := asymptoticallyTight_prod_iff.1 ⟨hw, hvec⟩
  have htight : AsymptoticallyTight
      (fun m => unifLaw (id : Equiv.Perm (Fin (∑ l, n m l)) → _))
      (fun m σ => kSamplePermProc hG (n m) (z m) σ) atTop :=
    hpair.comp_continuous (g := fun p => kSampleChiSqMap p.1 p.2) continuous_kSampleChiSqMap
  obtain ⟨ν', hν', htν', hwν', hint⟩ := exists_weakConv_of_asymptoticallyTight
    (Lm := fun d c => (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map
      kSampleSqSum) htight fun d c => weakConv_coordVec_kSamplePermProc hG (hS d c) c hr0 hr1
        (hmB · d c) hF1 hF hN hr hB hL hblock
  have : IsProbabilityMeasure ν' := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d c => by
    rw [map_coordVec_eq (hint d c), hmν]
  rw [heq] at hwν'
  have hνn : IsProbabilityMeasure (ν.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  exact tendsto_dBL_unifLaw_of_weakConv_aux (T := fun m => Equiv.Perm (Fin (∑ l, n m l)))
    (fun m σ => ‖kSamplePermProc hG (n m) (z m) σ‖) (hwν'.map continuous_norm)

end Core

/-! ### Conditional convergence of the permutation statistic -/

section Conditional

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} [Nonempty 𝓕]
  (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
  {S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
  (hk : k ≠ 0) {r : Fin (k + 1) → ℝ} (hr0 : ∀ j, 0 < r j)
  {νB : Fin (k + 1) → Measure (LInf 𝓕)} [∀ j, IsProbabilityMeasure (νB j)]
  (htB : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
    ENNReal.ofReal (1 - ε) ≤ νB j K)
  (hmB : ∀ j d (c : Fin d → 𝓕), (νB j).map (coordVec c) =
    multivariateGaussian 0 ((1 - r j) • S d c))
  {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
  (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
  (hmν : ∀ d (c : Fin d → 𝓕), ν.map (coordVec c) =
    (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum)
  {F : 𝒳 → ℝ} (hF1 : ∀ x, 1 ≤ F x) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
include hG hS hk hr0 htB hmB htν hmν hF1 hF

/-- **Uniform closeness of the permutation law** (the quantitative form of
`tendsto_dBL_kSamplePermLaw`): for every bound `B` and `ε > 0` there is `δ > 0` such that for
all sizes `n₀, …, n_k` and pooled data `z` with `N = ∑ⱼ nⱼ > δ⁻¹`, `|nⱼ/N − rⱼ| < δ`,
`N⁻¹ ∑ᵢ F(zᵢ)² ≤ B`, `N⁻¹ ∑ᵢ F(zᵢ)² 1{F(zᵢ) > δ√N} < δ` and `d_BL(law of G̃ⱼ, νBⱼ) < δ` for
every block, the conditional law of `‖K̃‖_𝓕` is within `ε` of `ν ∘ ‖·‖⁻¹`. -/
theorem exists_pos_forall_dBL_kSamplePermLaw_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : Fin (k + 1) → ℕ) (z : Fin (∑ l, n l) → 𝒳),
      δ⁻¹ < ((∑ l, n l : ℕ) : ℝ) → (∀ j, |(n j : ℝ) / ∑ l, (n l : ℝ) - r j| < δ) →
      ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i, F (z i) ^ 2 ≤ B →
      ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i,
        (if δ * √((∑ l, n l : ℕ) : ℝ) < F (z i) then F (z i) ^ 2 else 0) < δ →
      (∀ j, dBL (kSampleBlockLaw hG n z j) (νB j) < δ) →
      dBL (kSamplePermLaw hG n z) (ν.map (‖·‖)) < ε := by
  by_contra hcon
  push Not at hcon
  choose n z hNm hrm hBm hLm hbm hεm using
    fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hδ0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hN : Tendsto (fun m => ∑ l, n m l) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) (tendsto_add_atTop_nat 1)
    have h := hNm m
    rw [one_div, inv_inv] at h
    exact_mod_cast h.le
  have hr : ∀ j, Tendsto (fun m => (n m j : ℝ) / ∑ l, (n m l : ℝ)) atTop (𝓝 (r j)) := by
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _) (fun m => (hrm m j).le) hδ0
  have hL : ∀ ε' : ℝ, 0 < ε' → Tendsto (fun m => ((∑ l, n m l : ℕ) : ℝ)⁻¹ *
      ∑ i, (if ε' * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) then F (z m i) ^ 2 else 0)) atTop
      (𝓝 0) := by
    intro ε' hε'
    refine squeeze_zero' (Eventually.of_forall fun m => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)) ?_ hδ0
    filter_upwards [hδ0.eventually (gt_mem_nhds hε')] with m hm
    refine le_trans ?_ (hLm m).le
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    by_cases h : ε' * √((∑ l, n m l : ℕ) : ℝ) < F (z m i)
    · have h' : 1 / ((m : ℝ) + 1) * √((∑ l, n m l : ℕ) : ℝ) < F (z m i) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm.le (Real.sqrt_nonneg _)) h
      simp only [h, h', ↓reduceIte, le_refl]
    · simp only [h, ↓reduceIte]
      split_ifs <;> positivity
  have hblock : ∀ j, Tendsto (fun m => dBL (kSampleBlockLaw hG (n m) (z m) j) (νB j)) atTop
      (𝓝 0) := fun j =>
    squeeze_zero (fun m => dBL_nonneg _ _) (fun m => (hbm m j).le) hδ0
  have h := tendsto_dBL_kSamplePermLaw hG hS hk hr0 htB hmB htν hmν hF1 hF hN hr hBm hL
    hblock
  obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact absurd (hεm m) (not_le.2 hm)

/-- **Conditional weak convergence of the `k`-sample permutation statistic in outer
probability.** Let pooled data `z_α(ω)` with block sizes `n_{α,0}, …, n_{α,k}` be given along any
filter, with `k ≠ 0`, `N_α → ∞` and `n_{αj}/N_α → rⱼ > 0`. Suppose that the envelope `F ≥ 1`
satisfies `P*(N⁻¹ ∑ᵢ F(zᵢ)² > B) → 0` and the Lindeberg condition in outer probability, and that
the conditional law of every permutation block process `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` converges in outer
probability to `νBⱼ` (marginals `N(0, (1 − rⱼ) S c)`; Theorem 3.8.1 for the subsample `j`).
Then the conditional law of `‖K̃‖_𝓕` converges in outer probability to `ν ∘ ‖·‖⁻¹`, the null
limit law of `‖K‖_𝓕`. -/
theorem condWeakConvOuterProb_kSamplePermLaw {B : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {n : ι → Fin (k + 1) → ℕ}
    {z : ∀ i, Ω → Fin (∑ q, n i q) → 𝒳} (hN : Tendsto (fun i => ∑ q, n i q) l atTop)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hB : Tendsto (fun i => μ {ω | B < ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (z i ω p) ^ 2}) l
      (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun i => μ {ω | η ≤
      ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, (if ε * √((∑ q, n i q : ℕ) : ℝ) < F (z i ω p) then
        F (z i ω p) ^ 2 else 0)}) l (𝓝 0))
    (hblock : ∀ j, CondWeakConvOuterProb μ (fun i ω => kSampleBlockLaw hG (n i) (z i ω) j) l
      (νB j)) :
    CondWeakConvOuterProb μ (fun i ω => kSamplePermLaw hG (n i) (z i ω)) l (ν.map (‖·‖)) := by
  simp only [condWeakConvOuterProb_iff] at hblock ⊢
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := exists_pos_forall_dBL_kSamplePermLaw_lt hG hS hk hr0 htB hmB htν hmν
    hF1 hF B hε
  have hsum : Tendsto (fun i => μ {ω | B < ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (z i ω p) ^ 2} +
      μ {ω | δ ≤ ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, (if δ * √((∑ q, n i q : ℕ) : ℝ) <
        F (z i ω p) then F (z i ω p) ^ 2 else 0)} +
      ∑ j, μ {ω | δ / 2 < dBL (kSampleBlockLaw hG (n i) (z i ω) j) (νB j)}) l (𝓝 0) := by
    have h3 := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1)))
      fun j _ => hblock j (δ / 2) (half_pos hδ)
    simpa using (hB.add (hL δ hδ δ hδ)).add h3
  have hNev : ∀ᶠ i in l, δ⁻¹ < ((∑ q, n i q : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN).eventually_gt_atTop _
  have hrev : ∀ᶠ i in l, ∀ j, |(n i j : ℝ) / ∑ q, (n i q : ℝ) - r j| < δ :=
    eventually_all.2 fun j => by
      have := (hr j).eventually (Metric.ball_mem_nhds _ hδ)
      simpa [Real.dist_eq] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hNev, hrev] with i hNi hri
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_iUnion_fintype_le μ _)))
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  push Not at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact lt_asymm hω (hunif _ _ hNi hri h1 h2 fun j => (h3 j).trans_lt (half_lt_self hδ))

/-- **Almost sure conditional convergence of the `k`-sample permutation statistic**: under the
almost sure forms of the hypotheses of `condWeakConvOuterProb_kSamplePermLaw` (eventual bound
`N⁻¹ ∑ᵢ F(zᵢ)² ≤ B`, the Lindeberg condition, and the conclusion of Theorem 3.8.2 for every
block), `d_BL` of the conditional law of `‖K̃‖_𝓕` from `ν ∘ ‖·‖⁻¹` tends to `0` almost
surely. -/
theorem ae_tendsto_dBL_kSamplePermLaw {B : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {n : ι → Fin (k + 1) → ℕ}
    {z : ∀ i, Ω → Fin (∑ q, n i q) → 𝒳} (hN : Tendsto (fun i => ∑ q, n i q) l atTop)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hB : ∀ᵐ ω ∂μ, ∀ᶠ i in l, ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (z i ω p) ^ 2 ≤ B)
    (hL : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → Tendsto (fun i => ((∑ q, n i q : ℕ) : ℝ)⁻¹ *
      ∑ p, (if ε * √((∑ q, n i q : ℕ) : ℝ) < F (z i ω p) then F (z i ω p) ^ 2 else 0)) l
      (𝓝 0))
    (hblock : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (kSampleBlockLaw hG (n i) (z i ω) j) (νB j))
      l (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (kSamplePermLaw hG (n i) (z i ω)) (ν.map (‖·‖))) l
      (𝓝 0) := by
  filter_upwards [hB, hL, ae_all_iff.2 hblock] with ω hBω hLω hbω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := exists_pos_forall_dBL_kSamplePermLaw_lt hG hS hk hr0 htB hmB htν hmν
    hF1 hF B hε
  have hNev : ∀ᶠ i in l, δ⁻¹ < ((∑ q, n i q : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN).eventually_gt_atTop _
  have hrev : ∀ᶠ i in l, ∀ j, |(n i j : ℝ) / ∑ q, (n i q : ℝ) - r j| < δ :=
    eventually_all.2 fun j => by
      have := (hr j).eventually (Metric.ball_mem_nhds _ hδ)
      simpa [Real.dist_eq] using this
  have hbev : ∀ᶠ i in l, ∀ j, dBL (kSampleBlockLaw hG (n i) (z i ω) j) (νB j) < δ :=
    eventually_all.2 fun j => (hbω j).eventually (gt_mem_nhds hδ)
  filter_upwards [hNev, hrev, hBω, (hLω δ hδ).eventually (gt_mem_nhds hδ), hbev] with i h1 h2
    h3 h4 h5
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)]
  exact hunif _ _ h1 h2 h3 h4 h5

end Conditional

/-! ### Critical values and the level of the test -/

section Level

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

instance isProbabilityMeasure_kSamplePermLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (n : Fin k → ℕ) (z : Fin (∑ l, n l) → 𝒳) :
    IsProbabilityMeasure (kSamplePermLaw hG n z) :=
  isProbabilityMeasure_unifLaw _

/-- **The observed statistic is the identity permutation**: with the pooled sample of the
`k` samples, `K̃(id) = K`. -/
theorem kSamplePermProc_one_kSamplePool [MeasurableSpace 𝒳] {P : Measure 𝒳}
    (hB : IsPointwiseCenteredBounded P 𝓕) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) :
    kSamplePermProc hG n (kSamplePool n ω) 1 = kSampleProc hB n ω := by
  refine lp.ext (funext fun f => ?_)
  change kSamplePermProc hG n (kSamplePool n ω) 1 f = kSampleProc hB n ω f
  rw [kSamplePermProc_apply, kSampleProc_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.Perm.coe_one, id, kSampleBlock, kSamplePool_finSigmaFinEquiv]
  congr 3
  rw [sum_eq_sum_kSampleBlock n (fun i => (f : 𝒳 → ℝ) (kSamplePool n ω i)), Nat.cast_sum]
  simp only [kSampleBlock, kSamplePool_finSigmaFinEquiv]

end Level

end EmpiricalProcess
