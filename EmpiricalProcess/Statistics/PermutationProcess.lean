/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TwoSampleBootstrap

/-!
# Hoeffding's comparison and the permutation empirical process

van der Vaart and Wellner (2023), §3.8.1, Theorems 3.8.1 and 3.8.2 (p. 508, proof pp. 508–509;
printed page = PDF page − 16 there) and Proposition A.1.10 (Hoeffding's inequality, p. 600;
printed page = PDF page − 14 there). `Statistics/Permutation.lean` states Theorems 3.8.1–3.8.2
as reductions assuming both the marginal convergence (`hmarg`) and the conditional asymptotic
equicontinuity (`hosc`) of the permutation process. This file proves Hoeffding's comparison of
sampling without and with replacement and, with it, discharges `hosc` by reduction to the
two-sample bootstrap bounds of `Statistics/TwoSampleBootstrap.lean`.

## Main results

* `hoeffding_card_smul_sum_le`: **Hoeffding's comparison inequality** (Proposition A.1.10) for a
  convex `Φ : V → β` on a real vector space with values in `β`, a partially ordered additive
  monoid with an `ℝ≥0`-module structure, in the form
  `N^k ∑_σ Φ(∑_{j<k} x_{σ j}) ≤ N! ∑_J Φ(∑_{j<k} x_{J j})` (`σ` over the permutations of
  `Fin N`, `J` over the maps `Fin k → Fin N`, `k ≤ N`); `hoeffding_avg_le` is the book's form
  (real-valued convex `φ`, `ConvexOn ℝ univ φ`), `hoeffding_unifAvg_le` the form for
  `[0, ∞]`-valued convex functionals used below.
* `permSupMean_le_resampleSupMean`: `E_σ ‖√k(ℙ̃_{k,N} − ℍ_N)‖_𝓗 ≤ E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_𝓗`
  for every class `𝓗` and pooled data (the display after "By Hoeffding's inequality,
  Proposition A.1.10", p. 508), and
  `lintegral_osc_permLawLInf_le_resampleSupMean` for the oscillation term.
* `exists_eventually_measure_lintegral_osc_permLawLInf_le`,
  `ae_limsup_lintegral_osc_permLawLInf_le`: **the hypotheses `hosc` of
  `condWeakConvOuterProb_permLawLInf` and `ae_tendsto_dBL_permLawLInf`, proved.**
* `condWeakConvOuterProb_permLawLInf_of_rad`, `condWeakConvOuterProb_permLawLInf_of_donsker`
  (Theorem 3.8.1) and `ae_tendsto_dBL_permLawLInf_of_rad`, `ae_tendsto_dBL_permLawLInf_of_donsker`
  (Theorem 3.8.2): **the theorems with `hosc` discharged; the marginal convergence `hmarg` is
  a hypothesis here.** It is discharged in `EmpiricalProcess.Statistics.CombinatorialCLT`,
  which states Theorems 3.8.1–3.8.2 with no assumed step (the `_hajek` theorems).

## Proof and relation to the book

The book refers to Hoeffding (1963) and to Marshall and Olkin (1979) for Proposition A.1.10.
The proof here is the library's own and elementary: averaging over the permutations, both
samples are written as `∑ᵢ cᵢ x_{σ i}` with nonnegative integer weights `c` of total `k`
(the multiplicities for sampling with replacement, the indicator of `k` coordinates without);
`c ↦ ∑_σ Φ(∑ᵢ cᵢ x_{σ i})` is convex and permutation invariant, so moving one unit of weight
from a coordinate with `cₐ ≥ 1` to one with `c_b = 0` (a convex combination of `c` and `c`
with `a, b` swapped) does not increase it, and finitely many such moves reach the indicator.

For the process, the book applies Proposition A.1.10 to `E ‖·‖_{𝓕_δ}` and then Poissonization
(Lemma 3.7.6), the unconditional multiplier theorem 2.9.2 with Lemma 2.3.11 (in probability),
resp. its Corollary 2.9.8 (sic; Lemma 2.9.8 / Corollary 2.9.9 in the 2023 numbering) with
Lemma 2.3.11 (almost surely). Here, after Proposition A.1.10, the bound on the two-sample
bootstrap mean `E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_{𝓕_δ}` is taken from `Statistics/TwoSampleBootstrap.lean`
(`exists_eventually_measure_resampleSupMean_append_le`,
`exists_ae_limsup_resampleSupMean_append_le`), which follows the library's finite-sample
multiplier route instead of Poissonization.

## Generalizations and deviations

* Proposition A.1.10 is proved for `Φ` with values in any partially ordered additive monoid
  with an `ℝ≥0`-module structure (in particular
  `ℝ≥0∞`, allowing the value `∞`), with convexity only along segments with `ℝ≥0` weights; no
  continuity is used.
* Subsample size: any `k` with `c (m + n) ≤ k ≤ m + n`, `c > 0`, along any filter (the book:
  `k = m` and `m/N → λ ∈ (0, 1)`; `k = m` satisfies the condition when `λ > 0`). The
  equicontinuity uses no ratio condition `m/N → λ` and no independence between the samples.
* Class conditions and continuity semimetric as for the two-sample bootstrap
  (`Statistics/TwoSampleBootstrap.lean`): pointwise measurability, one envelope
  `G ∈ L₂(P) ∩ L₂(Q)` (the book's Theorem 3.8.1 assumes only the Donsker property under `P` and
  `Q` with `‖P‖_𝓕, ‖Q‖_𝓕 < ∞`; the envelope is the book's own hypothesis of Theorem 3.8.2), and
  `ρ` dominating the uncentred `L₂(P)` and `L₂(Q)` distances (the book: `ρ_H`); the sets `𝓕_δ`
  are pair differences small in both `L₂(P)` and `L₂(Q)` (the book: in `L₂(H)`).
* The limit `ν` enters only through the marginal hypothesis `hmarg` and the uniform
  `ρ`-continuity of its paths (`hνc`, `hnet`), as in the reductions of `Permutation.lean`. In
  `CombinatorialCLT.lean` `hmarg` is replaced by the marginals of `ν` (`hνm`, those of
  `√(1 − κ) 𝔾_H`).

## Not formalized

* (Formalized elsewhere.) **Marginal convergence of the permutation process** (`hmarg`): the
  central limit theorem for two-sample rank statistics (Proposition A.5.3) is proved, in its
  "if" direction for indicator scores (sampling without replacement), in
  `EmpiricalProcess.Statistics.CombinatorialCLT` by a coupling with Bernoulli sampling
  (`tendsto_permCharSum`, `ae_tendsto_dBL_map_coordVec_permLawLInf`). There `hmarg` is
  discharged for `ν` with the marginals of `√(1 − κ) 𝔾_H`, `k/N → κ` (the book: `k = m`,
  `κ = λ ∈ (0, 1)`); see `condWeakConvOuterProb_permLawLInf_of_donsker_hajek` and
  `ae_tendsto_dBL_permLawLInf_of_donsker_hajek`. The "if" direction for general scores is
  `tendsto_rankStdLaw_of_lindeberg` (`Statistics/RankCLTDistributionFunction.lean`); the "only if"
  direction of Proposition A.5.3 is not formalized.
* As in `Permutation.lean`: the asymptotic measurability of the process jointly in data and
  permutation. (The convergence `c̃_{m,n} → c_H` is proved in
  `EmpiricalProcess.Statistics.TwoSampleCriticalValuesNull` under the null hypothesis and in
  `EmpiricalProcess.Statistics.TwoSampleAlternatives` under alternatives.)
-/

namespace EmpiricalProcess

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Hoeffding's comparison of sampling without and with replacement -/

section Hoeffding

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {β : Type*} [AddCommMonoid β]
  [PartialOrder β] [IsOrderedAddMonoid β] [Module ℝ≥0 β] {N : ℕ}

/-- `∑_σ Φ(∑ᵢ cᵢ x_{σ i})` over all permutations `σ` of `Fin N`, for a weight vector `c`
(the library's device for the proof of Hoeffding's comparison). -/
noncomputable def hoeffdingPermSum (x : Fin N → V) (Φ : V → β) (c : Fin N → ℝ) : β :=
  ∑ σ : Equiv.Perm (Fin N), Φ (∑ i, c i • x (σ i))

omit [PartialOrder β] [IsOrderedAddMonoid β] [Module ℝ≥0 β] in
/-- `hoeffdingPermSum` is invariant under permuting the weights. -/
theorem hoeffdingPermSum_comp_perm (x : Fin N → V) (Φ : V → β) (c : Fin N → ℝ)
    (τ : Equiv.Perm (Fin N)) :
    hoeffdingPermSum x Φ (fun i => c (τ i)) = hoeffdingPermSum x Φ c := by
  unfold hoeffdingPermSum
  have h : ∀ σ : Equiv.Perm (Fin N), ∑ i, c (τ i) • x (σ i) = ∑ i, c i • x ((σ * τ⁻¹) i) := by
    intro σ
    rw [← Equiv.sum_comp τ (fun i => c i • x ((σ * τ⁻¹) i))]
    simp
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.mulRight τ⁻¹) (fun σ => Φ (∑ i, c i • x (σ i)))

/-- `hoeffdingPermSum` is convex in the weights when `Φ` is convex. -/
theorem hoeffdingPermSum_convex (x : Fin N → V) {Φ : V → β}
    (hΦ : ∀ a b : V, ∀ t : ℝ≥0, t ≤ 1 →
      Φ ((t : ℝ) • a + ((1 - t : ℝ≥0) : ℝ) • b) ≤ t • Φ a + (1 - t) • Φ b)
    (c d : Fin N → ℝ) {t : ℝ≥0} (ht : t ≤ 1) :
    hoeffdingPermSum x Φ (fun i => (t : ℝ) * c i + ((1 - t : ℝ≥0) : ℝ) * d i) ≤
      t • hoeffdingPermSum x Φ c + (1 - t) • hoeffdingPermSum x Φ d := by
  unfold hoeffdingPermSum
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  convert hΦ _ _ t ht using 2
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]

/-- **One transfer step** (a "Robin Hood" move): moving one unit of weight from a coordinate
`a` with `c a ≥ 1` to a coordinate `b` with `c b = 0` does not increase `hoeffdingPermSum`,
since the new weight vector is the convex combination `((p − 1)/p) c + (1/p) (c ∘ (a b))`,
`p = c a`. -/
theorem hoeffdingPermSum_transfer_le (x : Fin N → V) {Φ : V → β}
    (hΦ : ∀ a b : V, ∀ t : ℝ≥0, t ≤ 1 →
      Φ ((t : ℝ) • a + ((1 - t : ℝ≥0) : ℝ) • b) ≤ t • Φ a + (1 - t) • Φ b)
    (c : Fin N → ℕ) {a b : Fin N} (hab : a ≠ b) (ha : 1 ≤ c a) (hb : c b = 0) :
    hoeffdingPermSum x Φ
        (fun i => ((if i = a then c a - 1 else if i = b then 1 else c i : ℕ) : ℝ)) ≤
      hoeffdingPermSum x Φ (fun i => (c i : ℝ)) := by
  have hp : (1 : ℝ) ≤ c a := by exact_mod_cast ha
  have hp0 : (0 : ℝ) < c a := by linarith
  set t : ℝ≥0 := Real.toNNReal (((c a : ℝ) - 1) / c a) with ht_def
  have htc : (t : ℝ) = ((c a : ℝ) - 1) / c a :=
    Real.coe_toNNReal _ (div_nonneg (by linarith) hp0.le)
  have ht : t ≤ 1 := by
    rw [← NNReal.coe_le_coe, htc, NNReal.coe_one, div_le_one hp0]
    linarith
  have ht1 : ((1 - t : ℝ≥0) : ℝ) = 1 / c a := by
    rw [NNReal.coe_sub ht, NNReal.coe_one, htc]
    field_simp
    ring
  have key : (fun i => ((if i = a then c a - 1 else if i = b then 1 else c i : ℕ) : ℝ)) =
      fun i => (t : ℝ) * (c i : ℝ) + ((1 - t : ℝ≥0) : ℝ) * (c (Equiv.swap a b i) : ℝ) := by
    funext i
    rw [ht1, htc]
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte]
      rw [Equiv.swap_apply_left, hb, Nat.cast_sub ha]
      field_simp
      push_cast
      ring
    · by_cases hib : i = b
      · subst hib
        simp only [hia, ↓reduceIte]
        rw [Equiv.swap_apply_right, hb]
        field_simp
        push_cast
        ring
      · simp only [hia, hib, ↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne hia hib]
        field_simp
        ring
  rw [key]
  refine (hoeffdingPermSum_convex x hΦ _ _ ht).trans ?_
  have hsw := hoeffdingPermSum_comp_perm x Φ (fun i => (c i : ℝ)) (Equiv.swap a b)
  rw [hsw, ← add_smul, add_tsub_cancel_of_le ht, one_smul]

/-- The weight vector of the first `k` coordinates sums to `k`. -/
theorem sum_ite_val_lt_one_zero_eq {k : ℕ} (hk : k ≤ N) :
    ∑ i : Fin N, (if (i : ℕ) < k then 1 else 0 : ℕ) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0) N, Finset.sum_boole]
  have : (Finset.range N).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [this]

/-- **The majorization step of Hoeffding's comparison**: among nonnegative integer weight vectors
with total `k ≤ N`, `hoeffdingPermSum` is smallest at the indicator of the first `k`
coordinates. By induction on the deficit `∑ᵢ (1_{i<k} − cᵢ)⁺`, using
`hoeffdingPermSum_transfer_le` and the permutation invariance. -/
theorem hoeffdingPermSum_ind_le (x : Fin N → V) {Φ : V → β}
    (hΦ : ∀ a b : V, ∀ t : ℝ≥0, t ≤ 1 →
      Φ ((t : ℝ) • a + ((1 - t : ℝ≥0) : ℝ) • b) ≤ t • Φ a + (1 - t) • Φ b)
    {k : ℕ} (hk : k ≤ N) (c : Fin N → ℕ) (hc : ∑ i, c i = k) :
    hoeffdingPermSum x Φ (fun i => ((if (i : ℕ) < k then 1 else 0 : ℕ) : ℝ)) ≤
      hoeffdingPermSum x Φ (fun i => (c i : ℝ)) := by
  set ind : Fin N → ℕ := fun i => if (i : ℕ) < k then 1 else 0 with hind
  have hsum : ∑ i, ind i = k := sum_ite_val_lt_one_zero_eq hk
  have hind1 : ∀ i, ind i ≤ 1 := fun i => by simp only [hind]; split_ifs <;> omega
  suffices H : ∀ M, ∀ c : Fin N → ℕ, ∑ i, c i = k → ∑ i, (ind i - c i) = M →
      hoeffdingPermSum x Φ (fun i => (ind i : ℝ)) ≤ hoeffdingPermSum x Φ (fun i => (c i : ℝ))
    from H _ c hc rfl
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro c hc hM
  by_cases hle : ∀ i, ind i ≤ c i
  · have hEq := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hle i)).1
      (by rw [hc, hsum])
    have : c = ind := funext fun i => (hEq i (Finset.mem_univ _)).symm
    rw [this]
  · push Not at hle
    obtain ⟨b, hb⟩ := hle
    have hb0 : c b = 0 := by have := hind1 b; omega
    have hex : ∃ a, ind a < c a := by
      by_contra h
      push Not at h
      have hEq := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => h i)).1
        (by rw [hc, hsum])
      have := hEq b (Finset.mem_univ _)
      omega
    obtain ⟨a, ha⟩ := hex
    have hab : a ≠ b := by rintro rfl; omega
    set c' : Fin N → ℕ := fun i => if i = a then c a - 1 else if i = b then 1 else c i
      with hc'_def
    have hc' : ∑ i, c' i = k := by
      have e : ∀ i, c' i + (if a = i then 1 else 0) = c i + (if b = i then 1 else 0) := by
        intro i
        simp only [hc'_def]
        by_cases hia : i = a
        · subst hia
          simp only [ite_true, Ne.symm hab, ite_false]
          omega
        · by_cases hib : i = b
          · subst hib
            simp only [hia, Ne.symm hia, ite_true, ite_false, hb0]
          · simp only [hia, hib, Ne.symm hia, Ne.symm hib, ite_false]
      have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => e i)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
      omega
    have hlt : ∑ i, (ind i - c' i) < M := by
      rw [← hM]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨b, Finset.mem_univ _, ?_⟩
      · simp only [hc'_def]
        by_cases hia : i = a
        · subst hia
          simp only [ite_true]
          omega
        · by_cases hib : i = b
          · subst hib
            simp only [hia, ite_false, ite_true]
            omega
          · simp only [hia, hib, ite_false, le_refl]
      · simp only [hc'_def, hab.symm, ite_false, ite_true]
        have := hind1 b
        omega
    exact (ih _ hlt c' hc' rfl).trans (hoeffdingPermSum_transfer_le x hΦ c hab (by omega) hb0)

omit [Module ℝ≥0 β] [PartialOrder β] [IsOrderedAddMonoid β] in
/-- A sample of the first `k` coordinates of a permutation as a weighted sum. -/
theorem sum_castLE_eq_sum_ite_smul (x : Fin N → V) {k : ℕ} (hk : k ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    ∑ j : Fin k, x (σ (Fin.castLE hk j)) =
      ∑ i : Fin N, ((if (i : ℕ) < k then 1 else 0 : ℕ) : ℝ) • x (σ i) := by
  have h1 : ∑ j : Fin k, x (σ (Fin.castLE hk j)) =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hk), x (σ i) := by
    rw [Finset.sum_map]
    rfl
  have h2 : Finset.univ.map (Fin.castLEEmb hk) =
      Finset.univ.filter fun i : Fin N => (i : ℕ) < k := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Fin.castLEEmb_apply]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.2
    · intro h
      exact ⟨⟨i, h⟩, rfl⟩
  rw [h1, h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The multiplicities `#{j : J j = i}` of an index map `J : Fin k → Fin N`. -/
def resampleCount {k : ℕ} (J : Fin k → Fin N) (i : Fin N) : ℕ :=
  ∑ j, if J j = i then 1 else 0

omit [Module ℝ≥0 β] [PartialOrder β] [IsOrderedAddMonoid β] in
/-- A sample with replacement as a sum weighted by the multiplicities. -/
theorem sum_comp_eq_sum_resampleCount_smul (x : Fin N → V) {k : ℕ} (J : Fin k → Fin N)
    (σ : Equiv.Perm (Fin N)) :
    ∑ j, x (σ (J j)) = ∑ i, (resampleCount J i : ℝ) • x (σ i) := by
  simp only [resampleCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_smul, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

/-- The multiplicities of an index map `J : Fin k → Fin N` sum to `k`. -/
theorem sum_resampleCount {k : ℕ} (J : Fin k → Fin N) : ∑ i, resampleCount J i = k := by
  simp only [resampleCount]
  rw [Finset.sum_comm]
  simp

/-- **Hoeffding's comparison inequality** (Proposition A.1.10 of van der Vaart and Wellner
(2023), p. 600; Hoeffding (1963)), in the form of counts: for points
`x₁, …, x_N` of a real vector space `V`, `k ≤ N`, and `Φ : V → β` convex (with values in an
partially ordered additive monoid with an `ℝ≥0`-module structure, e.g. `ℝ` or `ℝ≥0∞`),
`N^k ∑_σ Φ(∑_{j<k} x_{σ j}) ≤ N! ∑_J Φ(∑_{j<k} x_{J j})`, the sums over the permutations `σ`
of `Fin N` and over all maps `J : Fin k → Fin N`: the expectation of `Φ` of the sum of a sample
of size `k` drawn without replacement is at most that of a sample drawn with replacement.

The proof (the library's own; the book refers to Hoeffding (1963) and Marshall and Olkin
(1979)) symmetrizes over the permutations, writes both samples as `∑ᵢ cᵢ x_{σ i}` with
nonnegative integer weights of total `k`, and moves the weights of the with-replacement sample
to the indicator of `k` coordinates by transfers that do not increase the symmetrized sum. -/
theorem hoeffding_card_smul_sum_le (x : Fin N → V) {Φ : V → β}
    (hΦ : ∀ a b : V, ∀ t : ℝ≥0, t ≤ 1 →
      Φ ((t : ℝ) • a + ((1 - t : ℝ≥0) : ℝ) • b) ≤ t • Φ a + (1 - t) • Φ b)
    {k : ℕ} (hk : k ≤ N) :
    Fintype.card (Fin k → Fin N) •
        ∑ σ : Equiv.Perm (Fin N), Φ (∑ j : Fin k, x (σ (Fin.castLE hk j))) ≤
      Fintype.card (Equiv.Perm (Fin N)) • ∑ J : Fin k → Fin N, Φ (∑ j, x (J j)) := by
  have h1 : ∑ σ : Equiv.Perm (Fin N), Φ (∑ j : Fin k, x (σ (Fin.castLE hk j))) =
      hoeffdingPermSum x Φ (fun i => ((if (i : ℕ) < k then 1 else 0 : ℕ) : ℝ)) := by
    unfold hoeffdingPermSum
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [sum_castLE_eq_sum_ite_smul x hk σ]
  have h2 : Fintype.card (Equiv.Perm (Fin N)) • ∑ J : Fin k → Fin N, Φ (∑ j, x (J j)) =
      ∑ J : Fin k → Fin N, hoeffdingPermSum x Φ (fun i => (resampleCount J i : ℝ)) := by
    rw [← Finset.card_univ, ← Finset.sum_const]
    have hre : ∀ σ : Equiv.Perm (Fin N), ∑ J : Fin k → Fin N, Φ (∑ j, x (J j)) =
        ∑ J : Fin k → Fin N, Φ (∑ j, x (σ (J j))) := fun σ =>
      (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin k)) σ)
        (fun J => Φ (∑ j, x (J j)))).symm
    rw [Finset.sum_congr rfl fun σ _ => hre σ, Finset.sum_comm]
    unfold hoeffdingPermSum
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun σ _ => by
      rw [sum_comp_eq_sum_resampleCount_smul]
  rw [h1, h2, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun J _ => hoeffdingPermSum_ind_le x hΦ hk _ (sum_resampleCount J)

/-- **Hoeffding's comparison inequality** (Proposition A.1.10 of van der Vaart and Wellner
(2023), p. 600), the book's form: for `c₁, …, c_N` (here `x`) in a real vector space `V`,
`k ≤ N` and a
convex `φ : V → ℝ`, `E φ(∑_{j<k} Uⱼ) ≤ E φ(∑_{j<k} Vⱼ)` for samples `U` without and `V` with
replacement; here `E` is the uniform average over the permutations `σ` of `Fin N`
(`Uⱼ = c_{σ j}`) and over the maps `J : Fin k → Fin N` (`Vⱼ = c_{J j}`). -/
theorem hoeffding_avg_le (x : Fin N → V) {φ : V → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {k : ℕ}
    (hk : k ≤ N) :
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin N), φ (∑ j : Fin k, x (σ (Fin.castLE hk j))) ≤
      (Fintype.card (Fin k → Fin N) : ℝ)⁻¹ * ∑ J : Fin k → Fin N, φ (∑ j, x (J j)) := by
  have h := hoeffding_card_smul_sum_le (β := ℝ) x (Φ := φ) (fun a b t ht => by
    have := hφ.2 (Set.mem_univ a) (Set.mem_univ b) (NNReal.coe_nonneg t)
      (NNReal.coe_nonneg (1 - t))
      (by rw [NNReal.coe_sub ht, NNReal.coe_one]; ring)
    rw [NNReal.smul_def, NNReal.smul_def]
    exact this) hk
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  have : Nonempty (Fin k → Fin N) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨Fin.elim0⟩
    · exact ⟨fun _ => ⟨0, by omega⟩⟩
  have hP : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by exact_mod_cast Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card (Fin k → Fin N) := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hP hF]
  linarith

/-- **Hoeffding's comparison inequality for `ℝ≥0∞`-valued convex functionals** (the form used
for the permutation empirical process; Proposition A.1.10 of van der Vaart and Wellner (2023),
p. 600, for `φ` with values in `[0, ∞]`, e.g. a supremum of absolute values of linear maps):
`E_σ Φ(∑_{j<k} x_{σ j}) ≤ E_J Φ(∑_{j<k} x_{J j})`, `σ` a uniform permutation of `Fin N`,
`J : Fin k → Fin N` uniform, `k ≤ N`. -/
theorem hoeffding_unifAvg_le (x : Fin N → V) {Φ : V → ℝ≥0∞}
    (hΦ : ∀ a b : V, ∀ t : ℝ≥0, t ≤ 1 → Φ ((t : ℝ) • a + ((1 - t : ℝ≥0) : ℝ) • b) ≤
      (t : ℝ≥0∞) * Φ a + ((1 - t : ℝ≥0) : ℝ≥0∞) * Φ b)
    {k : ℕ} (hk : k ≤ N) :
    unifAvg (fun σ : Equiv.Perm (Fin N) => Φ (∑ j : Fin k, x (σ (Fin.castLE hk j)))) ≤
      unifAvg (fun J : Fin k → Fin N => Φ (∑ j, x (J j))) := by
  have h := hoeffding_card_smul_sum_le (β := ℝ≥0∞) x (Φ := Φ) (fun a b t ht => by
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact hΦ a b t ht) hk
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  have : Nonempty (Fin k → Fin N) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨Fin.elim0⟩
    · exact ⟨fun _ => ⟨0, by omega⟩⟩
  have hP0 : (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) ≠ 0 := by simp
  have hF0 : (Fintype.card (Fin k → Fin N) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hPt : (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hFt : (Fintype.card (Fin k → Fin N) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  unfold unifAvg
  set A := ∑ σ : Equiv.Perm (Fin N), Φ (∑ j : Fin k, x (σ (Fin.castLE hk j)))
  set B := ∑ J : Fin k → Fin N, Φ (∑ j, x (J j))
  set P := (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)
  set F := (Fintype.card (Fin k → Fin N) : ℝ≥0∞)
  calc P⁻¹ * A = P⁻¹ * F⁻¹ * (F * A) := by
        rw [mul_assoc, ← mul_assoc F⁻¹, ENNReal.inv_mul_cancel hF0 hFt, one_mul]
    _ ≤ P⁻¹ * F⁻¹ * (P * B) := by gcongr
    _ = F⁻¹ * B := by
        rw [mul_comm P⁻¹, mul_assoc, ← mul_assoc P⁻¹, ENNReal.inv_mul_cancel hP0 hPt, one_mul]

end Hoeffding

/-! ### The permutation process is dominated by the two-sample bootstrap -/

section PermSup

variable {𝒳 : Type*}

/-- `E_σ ‖k^{-1/2} ∑_{j<k} (δ_{z_{σ j}} − ℍ_N)‖_𝓗` for fixed pooled data `z : Fin N → 𝒳`: the
average over the permutations `σ` of `Fin N` (a sample of size `k ≤ N` drawn without
replacement from `z`) of `sup_{h ∈ 𝓗} |k^{-1/2} ∑_{j<k} (h(z_{σ j}) − ℍ_N h)|`; the analogue of
`resampleSupMean` for the permutation process. -/
noncomputable def permSupMean (𝓗 : Set (𝒳 → ℝ)) {N k : ℕ} (z : Fin N → 𝒳) (hk : k ≤ N) :
    ℝ≥0∞ :=
  unifAvg fun σ : Equiv.Perm (Fin N) => supAbs 𝓗 fun h =>
    (√(k : ℝ))⁻¹ * ∑ j : Fin k, (h (z (σ (Fin.castLE hk j))) - (N : ℝ)⁻¹ * ∑ i, h (z i))

/-- **Hoeffding's comparison for the permutation process** (the display after "By Hoeffding's
inequality, Proposition A.1.10" in the proof of Theorems 3.8.1–3.8.2 of van der Vaart and
Wellner (2023), p. 508): for every class `𝓗` and pooled data `z`,
`E_σ ‖√k(ℙ̃_{k,N} − ℍ_N)‖_𝓗 ≤ E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_𝓗`. No measurability or envelope is
needed: the averages are finite and `‖·‖_𝓗` is taken in `ℝ≥0∞`. -/
theorem permSupMean_le_resampleSupMean (𝓗 : Set (𝒳 → ℝ)) {N k : ℕ} (z : Fin N → 𝒳)
    (hk : k ≤ N) : permSupMean 𝓗 z hk ≤ resampleSupMean 𝓗 z k := by
  set x : Fin N → ((𝒳 → ℝ) → ℝ) := fun l h => h (z l) - (N : ℝ)⁻¹ * ∑ i, h (z i) with hx
  set Φ : ((𝒳 → ℝ) → ℝ) → ℝ≥0∞ := fun v => supAbs 𝓗 fun h => (√(k : ℝ))⁻¹ * v h with hΦ_def
  have hΦ : ∀ a b : (𝒳 → ℝ) → ℝ, ∀ t : ℝ≥0, t ≤ 1 →
      Φ ((t : ℝ) • a + ((1 - t : ℝ≥0) : ℝ) • b) ≤
        (t : ℝ≥0∞) * Φ a + ((1 - t : ℝ≥0) : ℝ≥0∞) * Φ b := by
    intro a b t _
    simp only [hΦ_def]
    have e : (fun h => (√(k : ℝ))⁻¹ * ((t : ℝ) • a + ((1 - t : ℝ≥0) : ℝ) • b) h) =
        fun h => (t : ℝ) * ((√(k : ℝ))⁻¹ * a h) +
          ((1 - t : ℝ≥0) : ℝ) * ((√(k : ℝ))⁻¹ * b h) := by
      funext h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (supAbs_add_le _ _).trans ?_
    rw [supAbs_const_mul (t : ℝ), supAbs_const_mul ((1 - t : ℝ≥0) : ℝ),
      abs_of_nonneg (NNReal.coe_nonneg t), abs_of_nonneg (NNReal.coe_nonneg (1 - t)),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have h := hoeffding_unifAvg_le x hΦ hk
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · unfold permSupMean
    congr 1
    funext σ
    simp only [hΦ_def, hx, Finset.sum_apply]
  · unfold resampleSupMean
    congr 1
    funext J
    simp only [hΦ_def, hx, Finset.sum_apply]

/-- **The oscillation term of the permutation process**: if every pair `s, t ∈ 𝓕` with
`ρ(s, t) < δ` has `s − t ∈ 𝓗`, then given the pooled sample `z` the integral of
`min(2, sup_{ρ(s, t) < δ} |Z s − Z t|)` under the law of `Z = √k(ℙ̃_{k,N} − ℍ_N)` is at most
`E_σ ‖√k(ℙ̃_{k,N} − ℍ_N)‖_𝓗` (as `lintegral_osc_poolBootLawLInf_le`). -/
theorem lintegral_osc_permLawLInf_le {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ρ : 𝓕 → 𝓕 → ℝ} {δ : ℝ} {𝓗 : Set (𝒳 → ℝ)}
    (hρ : ∀ s t : 𝓕, ρ s t < δ → ((s : 𝒳 → ℝ) - t) ∈ 𝓗) {N k : ℕ} (z : Fin N → 𝒳)
    (hk : k ≤ N) :
    ∫⁻ w, ENNReal.ofReal (min 2 (oscSup ρ δ w)) ∂(permLawLInf hG z hk) ≤
      permSupMean 𝓗 z hk := by
  rw [permLawLInf, lintegral_unifLaw, permSupMean, unifAvg]
  refine mul_le_mul_right (Finset.sum_le_sum fun σ _ => ?_) _
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ofReal_oscSup_le fun s t hst => ?_)
  rw [resampleProcLInf_sub hG z _ s t]
  exact le_iSup₂ (f := fun (h : 𝒳 → ℝ) (_ : h ∈ 𝓗) => ENNReal.ofReal
    |(√(k : ℝ))⁻¹ * ∑ j, (h (z (σ (Fin.castLE hk j))) - (N : ℝ)⁻¹ * ∑ i, h (z i))|) _
    (hρ s t hst)

/-- **The oscillation term of the permutation process is dominated by the two-sample bootstrap
mean** (Hoeffding's comparison, `permSupMean_le_resampleSupMean`). -/
theorem lintegral_osc_permLawLInf_le_resampleSupMean {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ρ : 𝓕 → 𝓕 → ℝ} {δ : ℝ} {𝓗 : Set (𝒳 → ℝ)}
    (hρ : ∀ s t : 𝓕, ρ s t < δ → ((s : 𝒳 → ℝ) - t) ∈ 𝓗) {N k : ℕ} (z : Fin N → 𝒳)
    (hk : k ≤ N) :
    ∫⁻ w, ENNReal.ofReal (min 2 (oscSup ρ δ w)) ∂(permLawLInf hG z hk) ≤
      resampleSupMean 𝓗 z k :=
  (lintegral_osc_permLawLInf_le hG hρ z hk).trans (permSupMean_le_resampleSupMean 𝓗 z hk)

end PermSup

/-! ### Conditional asymptotic equicontinuity of the permutation process -/

section Osc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Conditional asymptotic equicontinuity of the permutation process in probability**: the
hypothesis `hosc` of `condWeakConvOuterProb_permLawLInf` (Theorem 3.8.1 of van der Vaart and
Wellner (2023), p. 508), proved. Let `X₀, X₁, …` be i.i.d. with law `P`, `Y₀, Y₁, …` i.i.d. with
law `Q` (no independence between the two sequences is used), `𝓕` pointwise measurable with an
envelope `G ∈ L₂(P) ∩ L₂(Q)` and the Rademacher equicontinuity in mean for `P` and `Q`
(`hradP`, `hradQ`, consequences of the Donsker property). Let `m, n → ∞` along any filter and
let the subsample size satisfy `c (m + n) ≤ k ≤ m + n`, `c > 0` (the book: `k = m`, which
satisfies this when `m/N → λ > 0`). For any `ρ` dominating the `L₂(P)` and `L₂(Q)` distances,
for all `ε, η > 0` there is `δ > 0` with, eventually,
`P*(∫_* min(2, osc_δ) dL(√k(ℙ̃_{k,N} − ℍ_N) | X, Y) > ε) ≤ η`.

The book (p. 508) applies Hoeffding's inequality (Proposition A.1.10) and then Poissonization
and the multiplier theorems; here Hoeffding's inequality
(`lintegral_osc_permLawLInf_le_resampleSupMean`) reduces the claim to the two-sample bootstrap
bound `exists_eventually_measure_resampleSupMean_append_le`. -/
theorem exists_eventually_measure_lintegral_osc_permLawLInf_le (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hradP : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin K => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    (hradQ : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (Y 0)) δ) (fun i : Fin K => Y i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} {m n k : ι → ℕ} (hm : Tendsto m l atTop)
    (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ᶠ i in l,
      μ {ω | ENNReal.ofReal ε < ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i))} ≤
          ENNReal.ofReal η := by
  intro ε hε η hη
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_measure_resampleSupMean_append_le hX hXind hXid hY
    hYind hYid hpm hGP hGQ hG hradP hradQ hm hn hc hkc hε hη
  have hρ : ∀ s t : 𝓕, ρ s t < δ →
      ((s : 𝒳 → ℝ) - t) ∈ pairDiff 𝓕 (μ.map (X 0)) δ ∩ pairDiff 𝓕 (μ.map (Y 0)) δ :=
    fun s t hst => ⟨sub_mem_pairDiff_of_l2Dist_le hpm.1 hGP hG hρP s t hst,
      sub_mem_pairDiff_of_l2Dist_le hpm.1 hGQ hG hρQ s t hst⟩
  refine ⟨δ, hδ, hev.mono fun i hi => (measure_mono fun ω hω => ?_).trans hi⟩
  exact lt_of_lt_of_le hω (lintegral_osc_permLawLInf_le_resampleSupMean hG hρ _ _)

/-- **Conditional asymptotic equicontinuity of the permutation process almost surely**: the
hypothesis `hosc` of `ae_tendsto_dBL_permLawLInf` (Theorem 3.8.2 of van der Vaart and Wellner
(2023), p. 508), proved under the hypotheses of
`exists_eventually_measure_lintegral_osc_permLawLInf_le`, through Hoeffding's inequality and
`exists_ae_limsup_resampleSupMean_append_le` (the book: Hoeffding's inequality, Poissonization
and its Corollary 2.9.8 with Lemma 2.3.11). -/
theorem ae_limsup_lintegral_osc_permLawLInf_le (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hradP : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin K => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    (hradQ : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (Y 0)) δ) (fun i : Fin K => Y i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} {m n k : ι → ℕ} (hm : Tendsto m l atTop)
    (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ δ > 0, limsup (fun i => ∫⁻ z,
      ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i))) l
          ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + 40 * √√(3 * (1 / c + 1)) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  choose δ hδ hae using fun j : ℕ => exists_ae_limsup_resampleSupMean_append_le hX hXind hXid
    hY hYind hYid hpm hGP hGQ hG hradP hradQ hm hn hc hkc
    (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.2 hae] with ω hω ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / B by positivity)
  refine ⟨δ j, hδ j, ?_⟩
  have hρ : ∀ s t : 𝓕, ρ s t < δ j →
      ((s : 𝒳 → ℝ) - t) ∈ pairDiff 𝓕 (μ.map (X 0)) (δ j) ∩ pairDiff 𝓕 (μ.map (Y 0)) (δ j) :=
    fun s t hst => ⟨sub_mem_pairDiff_of_l2Dist_le hpm.1 hGP hG hρP s t hst,
      sub_mem_pairDiff_of_l2Dist_le hpm.1 hGQ hG hρQ s t hst⟩
  refine (limsup_le_limsup (Eventually.of_forall fun i =>
    lintegral_osc_permLawLInf_le_resampleSupMean hG hρ _ _)).trans ((hω j).trans
      (ENNReal.ofReal_le_ofReal ?_))
  rw [← hB]
  have := (lt_div_iff₀ hB0).1 hj
  linarith [mul_comm B (1 / ((j : ℝ) + 1))]

end Osc

/-! ### Theorems 3.8.1–3.8.2 with the equicontinuity discharged -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Theorem 3.8.1 (the permutation empirical process in probability), marginal CLT assumed**
(van der Vaart and Wellner (2023), p. 508): the reduction `condWeakConvOuterProb_permLawLInf`
with its equicontinuity hypothesis discharged
(`exists_eventually_measure_lintegral_osc_permLawLInf_le`, via Hoeffding's inequality,
Proposition A.1.10). The marginal convergence `hmarg` (the book's step via the central limit
theorem for two-sample rank statistics, Proposition A.5.3, with limit `√(1 − λ) 𝔾_H`) remains a
hypothesis here. It is discharged in `EmpiricalProcess.Statistics.CombinatorialCLT`
(`condWeakConvOuterProb_permLawLInf_of_rad_hajek`), for `ν` with the marginals of
`√(1 − κ) 𝔾_H`, `k/N → κ`, by the combinatorial central limit theorem.

Setting: `X₀, X₁, …` i.i.d. `P`, `Y₀, Y₁, …` i.i.d. `Q` (no independence between them is used),
`𝓕` pointwise measurable with an envelope `G ∈ L₂(P) ∩ L₂(Q)` and the Rademacher
equicontinuity in mean for `P` and `Q` (`hradP`, `hradQ`; see `_of_donsker`), `m, n → ∞` along
any filter, subsample size `c (m + n) ≤ k ≤ m + n` (the book: `k = m`, `λ ∈ (0, 1)`), `ρ`
dominating the `L₂(P)` and `L₂(Q)` distances, with finite nets in `D` at every radius, and `ν`
a Borel probability law on `ℓ^∞(𝓕)` with uniformly `ρ`-continuous paths. No ratio condition
`m/N → λ` is used here beyond what `hmarg` requires. The book's condition `‖P‖_𝓕, ‖Q‖_𝓕 < ∞`
is replaced by the envelope; pointwise measurability is added. -/
theorem condWeakConvOuterProb_permLawLInf_of_rad (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hradP : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin K => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    (hradQ : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (Y 0)) δ) (fun i : Fin K => Y i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} {m n k : ι → ℕ} (hm : Tendsto m l atTop)
    (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ {ω | ε < dBL ((permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)).map
          (coordVec φ)) (ν.map (coordVec φ))}) l (𝓝 0)) :
    CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) l ν :=
  condWeakConvOuterProb_permLawLInf hG (N := fun i => m i + n i) hk
    (fun i ω => Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))
    hnet hνc hmarg
    (exists_eventually_measure_lintegral_osc_permLawLInf_le hX hXind hXid hY hYind hYid hpm
      hGP hGQ hG hradP hradQ hm hn hk hc hkc hρP hρQ)

/-- **Theorem 3.8.1 for Donsker classes, marginal CLT assumed** (van der Vaart and Wellner
(2023), p. 508): `condWeakConvOuterProb_permLawLInf_of_rad` with the Rademacher hypotheses
derived from the library's form of the Donsker property of `𝓕` under `P` and under `Q`
(`exists_lintegral_radSupMean_pairDiff_le_of_donsker`). The marginal convergence `hmarg`
(Proposition A.5.3 in the book) is assumed here; it is discharged in
`condWeakConvOuterProb_permLawLInf_of_donsker_hajek` (`Statistics/CombinatorialCLT.lean`). -/
theorem condWeakConvOuterProb_permLawLInf_of_donsker (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} {m n k : ι → ℕ} (hm : Tendsto m l atTop)
    (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ {ω | ε < dBL ((permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)).map
          (coordVec φ)) (ν.map (coordVec φ))}) l (𝓝 0)) :
    CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) l ν :=
  condWeakConvOuterProb_permLawLInf_of_rad hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hXind hXid hpm hGP hG haecP)
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hY hYind hYid hpm hGQ hG haecQ)
    hm hn hk hc hkc hρP hρQ hnet hνc hmarg

/-- **Theorem 3.8.2 (the permutation empirical process almost surely), marginal CLT assumed**
(van der Vaart and Wellner (2023), p. 508, in the library's almost sure form): the reduction
`ae_tendsto_dBL_permLawLInf` with its equicontinuity hypothesis discharged
(`ae_limsup_lintegral_osc_permLawLInf_le`). The almost sure marginal convergence `hmarg`
is a hypothesis here; it is discharged in `ae_tendsto_dBL_permLawLInf_of_rad_hajek`
(`Statistics/CombinatorialCLT.lean`). The envelope `G ∈ L₂(P) ∩ L₂(Q)` is the book's own
hypothesis of Theorem 3.8.2. Other hypotheses as in `condWeakConvOuterProb_permLawLInf_of_rad`. -/
theorem ae_tendsto_dBL_permLawLInf_of_rad (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hradP : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin K => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    (hradQ : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (Y 0)) δ) (fun i : Fin K => Y i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ι : Type*} {l : Filter ι} {m n k : ι → ℕ} (hm : Tendsto m l atTop)
    (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ᵐ ω ∂μ, ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) →
      Tendsto (fun i => dBL ((permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)).map
          (coordVec φ)) (ν.map (coordVec φ))) l (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) ν) l
        (𝓝 0) :=
  ae_tendsto_dBL_permLawLInf hG (N := fun i => m i + n i) hk
    (fun i ω => Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))
    hnet hνc hmarg
    (ae_limsup_lintegral_osc_permLawLInf_le hX hXind hXid hY hYind hYid hpm hGP hGQ hG
      hradP hradQ hm hn hk hc hkc hρP hρQ)

/-- **Theorem 3.8.2 for Donsker classes, marginal CLT assumed** (van der Vaart and Wellner
(2023), p. 508): `ae_tendsto_dBL_permLawLInf_of_rad` with the Rademacher hypotheses derived
from the library's form of the Donsker property under `P` and under `Q`. The marginal
convergence `hmarg` is assumed here; it is discharged in
`ae_tendsto_dBL_permLawLInf_of_donsker_hajek` (`Statistics/CombinatorialCLT.lean`). -/
theorem ae_tendsto_dBL_permLawLInf_of_donsker (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun i : Fin n => Y i ω)|} ≤ η)
    {ι : Type*} {l : Filter ι} {m n k : ι → ℕ} (hm : Tendsto m l atTop)
    (hn : Tendsto n l atTop) (hk : ∀ i, k i ≤ m i + n i) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hmarg : ∀ᵐ ω ∂μ, ∀ d (φ : Fin d → 𝓕), (∀ j, φ j ∈ D) →
      Tendsto (fun i => dBL ((permLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)).map
          (coordVec φ)) (ν.map (coordVec φ))) l (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (hk i)) ν) l
        (𝓝 0) :=
  ae_tendsto_dBL_permLawLInf_of_rad hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hXind hXid hpm hGP hG haecP)
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hY hYind hYid hpm hGQ hG haecQ)
    hm hn hk hc hkc hρP hρQ hnet hνc hmarg

end Main

end EmpiricalProcess
