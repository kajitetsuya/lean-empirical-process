/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.Permutation
import EmpiricalProcess.Bootstrap.Donsker
import EmpiricalProcess.Bootstrap.AlmostSure
import EmpiricalProcess.Symmetrization.MultiplierCLT

/-!
# The two-sample bootstrap: conditional asymptotic equicontinuity

van der Vaart and Wellner (2023), §3.8.2, Theorems 3.8.6 and 3.8.7 (p. 511).
`Statistics/Permutation.lean` proves the finite-dimensional part of these
theorems and states them as reductions with the conditional asymptotic equicontinuity as a
hypothesis `hosc`. This file proves `hosc`, in outer probability and almost surely, and states
the two theorems without it.

## Setting

Two sequences `X₀, X₁, …` (i.i.d., law `P`) and `Y₀, Y₁, …` (i.i.d., law `Q`) on one
probability space, with no independence between them; the pooled sample of sizes `m, n`,
`N = m + n`, is `Fin.append (X₀, …, X_{m−1}) (Y₀, …, Y_{n−1})`. Given the pooled sample, the
two-sample bootstrap draws `k` points from its empirical measure `ℍ_N` (`J : Fin k → Fin N`
uniform); the process is `√k(ℙ̂_{k,N} − ℍ_N)` (`resampleProcLInf`) with conditional law
`poolBootLawLInf`. The book's process is `k = m`.

## Main results

* `resampleSupMean_append_le_weighted`: **a finite-sample maximal inequality for the pooled
  bootstrap, given the data, for any resample size `k`**: `E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_𝓗` is at
  most `2 (3 (1/k + 1/N))^{1/4} (n₀ − 1)` times the envelope averages of the two samples plus
  data-free weighted sums, each of total weight at most `4 (3 (N/k + 1))^{1/4}`, of the subsample
  Rademacher averages of each sample separately. It holds for an arbitrary class and
  arbitrary points; `k = N` and one sample is the setting of `bootSupMean_le_weighted`.
* `exists_eventually_measure_resampleSupMean_append_le` and
  `exists_ae_limsup_resampleSupMean_append_le`: the bootstrap mean `E_J ‖·‖_{𝓕_δ}` is small in
  outer probability, resp. almost surely in limsup, for small `δ`, under the Rademacher
  equicontinuity in mean for `P` and for `Q` (`hradP`, `hradQ`).
* `exists_eventually_measure_lintegral_osc_poolBootLawLInf_le` and
  `ae_limsup_lintegral_osc_poolBootLawLInf_le`: **the hypotheses `hosc` of
  `condWeakConvOuterProb_poolBootLawLInf` and `ae_tendsto_dBL_poolBootLawLInf`, proved.**
* `condWeakConvOuterProb_poolBootLawLInf_of_rad`,
  `condWeakConvOuterProb_poolBootLawLInf_of_donsker`:
  **Theorem 3.8.6** (first clause); `ae_tendsto_dBL_poolBootLawLInf_of_rad`,
  `ae_tendsto_dBL_poolBootLawLInf_of_donsker`: **Theorem 3.8.7** (first clause, in the
  library's almost sure form). The `_of_donsker` versions take the library's form of the
  Donsker property of `𝓕` under `P` and under `Q` (as
  `tendsto_measure_dBL_bootLawLInf_of_donsker`). The `_of_vc` versions
  (`condWeakConvOuterProb_poolBootLawLInf_of_vc`, `ae_tendsto_dBL_poolBootLawLInf_of_vc`) take a
  pointwise measurable VC-subgraph class with a measurable envelope in `L₂(P) ∩ L₂(Q)`.
* General pieces: `resampleSupMean_le_two_mul` (symmetrization given the data for `k` draws
  from `N` points), `unifAvg_supAbs_resampleSignCount_block` (sign flips and exchangeability
  within any block of the pooled sample), `avg_sum_resampleSignCount_pow_four_le` (fourth
  moment `3 (k + k²/N)` of the multipliers), `lintegral_osc_poolBootLawLInf_le`,
  `exists_ae_eventually_iSup_permRadAvg_le` (the almost sure step of
  `exists_ae_limsup_bootSupMean_le`, isolated for one i.i.d. sample).

## Proof and relation to the book

The book proves Theorems 3.8.6–3.8.7 "by the same arguments as used in the proofs of the
permutation theorems" (p. 511): on pp. 508–509 it Poissonizes (Lemma 3.7.6), splits the
multiplier process `∑_{i ≤ N} Ñᵢ δ_{Z_{Ni}}` into the two samples, and applies the unconditional
multiplier theorem 2.9.2 with Lemma 2.3.11 (in probability), resp. the book's
Corollary 2.9.8 (sic; Lemma 2.9.8 / Corollary 2.9.9 in the 2023 numbering)
with Lemma 2.3.11 (almost surely), to each sample. Here the same split is made, but without
Poissonization: given the data, symmetrization writes the bootstrap sum as a multiplier sum
`∑_l W_l δ_{z_l}` with `W_l = ∑_{j : J j = l} eⱼ`; the triangle inequality splits it into the
two samples; within each sample the multipliers are exchangeable, and the Abel-summation bound
of `permSignedSup_le_weighted` (as in Lemmas 2.9.1 and 3.7.7) reduces each sample to its own
subsample Rademacher averages. In probability these integrate, by exchangeability, to the
Rademacher averages of the first `K` observations (`lintegral_permRadAvg_eq_of_le`), which are
small by `hradP`, `hradQ`; almost surely the reverse-martingale argument of
`exists_ae_limsup_bootSupMean_le` (Hewitt–Savage, Corollary 2.9.9) is applied to each sample.

## Generalizations and deviations

* Resample size: any `k ≥ c (m + n)`, `c > 0` (the book: `k = m`). The ratio `m/N → r` enters
  only through the marginals; `r ∈ [0, 1]` (the book: `λ ∈ (0, 1)`). No independence between
  the two samples is used.
* Continuity semimetric: the oscillation is taken for any `ρ` on `𝓕` dominating both the
  uncentred `L₂(P)` and `L₂(Q)` distances (`l2Dist`), e.g. their maximum; the book uses
  `ρ_H`, `H = λP + (1 − λ)Q`. Since `‖·‖_{H,2} ≤ max(‖·‖_{P,2}, ‖·‖_{Q,2})` for every
  `r ∈ [0, 1]`, uniform `ρ_H`-continuity of the paths of the limit (the book's condition)
  implies `hνc` for `ρ` the maximum, for all `r ∈ [0, 1]`; the finite nets `hnet` for this `ρ`
  follow from total boundedness of `𝓕` in `L₂(P)` and in `L₂(Q)`, i.e. from the Donsker
  property under `P` and `Q`. The maximum and the `L₂(H)` distance are equivalent only for
  `r ∈ (0, 1)`.
* Class conditions (the library's own, as in `Bootstrap/Donsker.lean`): pointwise
  measurability (Example 2.3.4, p. 174) and one envelope `G ∈ L₂(P) ∩ L₂(Q)`, in both
  theorems. The book's Theorem 3.8.6 needs only the Donsker property under `P` and `Q` (and
  `‖P‖_𝓕, ‖Q‖_𝓕 < ∞`); an envelope `F` with `P*F² < ∞` and `Q*F² < ∞` is the book's own
  extra hypothesis of Theorem 3.8.7 (p. 511), so for 3.8.7 only pointwise measurability (and
  measurability of the envelope where `_of_vc` needs it) is added. The `_of_rad` versions
  assume the Rademacher equicontinuity in mean for `P` and `Q` instead of the Donsker property.
* Only the first clause (conditional law in `d_BL`) is formalized; the asymptotic measurability
  of the bootstrap process jointly in data and weights is not. The almost sure theorem is in
  the library's weak form: `d_BL → 0` outside a `μ`-null set, without measurability of
  `ω ↦ d_BL(…)` (as `ae_tendsto_dBL_bootLawLInf`).
* The constants (`3 (k + k²/N)`, `2 (3 (1/k + 1/N))^{1/4}`, `4 (3 (N/k + 1))^{1/4}`, `5 ε`,
  `1 + 40 (3 (1/c + 1))^{1/4}`) are the library's own.

## Related

The second-sample process is the case `k = n` of the same theorems. The statistic `D̂_{m,n}`,
the convergence of the critical values `ĉ_{m,n} → c_H` and the bootstrap test are in
`EmpiricalProcess.Statistics.TwoSampleBootstrapTests`.
-/

namespace EmpiricalProcess

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### A maximal inequality for resampling `k` points from `N` -/

section Deterministic

variable {𝒳 : Type*} {𝓗 : Set (𝒳 → ℝ)} {N k : ℕ}

/-- `E_J ‖k^{-1/2} ∑_{j<k} (δ_{z_{J j}} − ℍ_N)‖_𝓗` for fixed pooled data `z : Fin N → 𝒳`: the
average over all index maps `J : Fin k → Fin N` (`k` independent draws from the empirical
measure `ℍ_N` of `z`) of `sup_{h ∈ 𝓗} |k^{-1/2} ∑ⱼ (h(z_{J j}) − ℍ_N h)|`. For `k = N` it is
`bootSupMean`. -/
noncomputable def resampleSupMean (𝓗 : Set (𝒳 → ℝ)) (z : Fin N → 𝒳) (k : ℕ) : ℝ≥0∞ :=
  unifAvg fun J : Fin k → Fin N => supAbs 𝓗 fun h =>
    (√(k : ℝ))⁻¹ * ∑ j, (h (z (J j)) - (N : ℝ)⁻¹ * ∑ i, h (z i))

/-- The marginal law of one coordinate of a uniform map `Fin k → Fin N` is uniform. -/
theorem natCast_mul_sum_apply_resample (j : Fin k) (g : Fin N → ℝ) :
    (N : ℝ) * ∑ J : Fin k → Fin N, g (J j) = Fintype.card (Fin k → Fin N) * ∑ v, g v := by
  have h := card_mul_sum_eq_sum_sum_update j (fun J : Fin k → Fin N => g (J j))
  simp only [Function.update_self, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  exact h

/-- Two distinct coordinates of a uniform map `Fin k → Fin N` coincide with probability `1/N`. -/
theorem natCast_mul_sum_ite_eq_resample {a c : Fin k} (hac : a ≠ c) :
    (N : ℝ) * ∑ J : Fin k → Fin N, (if J a = J c then 1 else 0 : ℝ) =
      Fintype.card (Fin k → Fin N) := by
  have h := card_mul_sum_eq_sum_sum_update a
    (fun J : Fin k → Fin N => (if J a = J c then 1 else 0 : ℝ))
  simp only [Function.update_self, Function.update_of_ne hac.symm, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  exact h

/-- **Symmetrization given the data** (Lemma 2.3.1, p. 172, with `Φ(x) = x`, applied to the
empirical law `ℍ_N`) for `k` draws: `E_J ‖k^{-1/2} ∑ⱼ (δ_{z_{J j}} − ℍ_N)‖_𝓗 ≤
2 k^{-1/2} E_J E_e ‖∑ⱼ eⱼ δ_{z_{J j}}‖_𝓗`. The case `k = N` is `bootSupMean_le_two_mul`. -/
theorem resampleSupMean_le_two_mul (𝓗 : Set (𝒳 → ℝ)) (z : Fin N → 𝒳) (hN : 0 < N) (k : ℕ) :
    resampleSupMean 𝓗 z k ≤ ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin N =>
      unifAvg fun e : Fin k → Bool => supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (z (J j))) := by
  have : Nonempty (Fin k → Fin N) := ⟨fun _ => ⟨0, hN⟩⟩
  set M := Fintype.card (Fin k → Fin N) with hM_def
  have hM : (M : ℝ) ≠ 0 := by
    rw [hM_def]
    exact_mod_cast Fintype.card_ne_zero
  set D : (Fin k → Fin N) → (Fin k → Fin N) → (𝒳 → ℝ) → ℝ :=
    fun I J h => ∑ j, (h (z (I j)) - h (z (J j))) with hD
  set S1 : (Fin k → Fin N) → (Fin k → Bool) → ℝ≥0∞ :=
    fun I e => supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (z (I j)) with hS1
  have hmarg : ∀ (h : 𝒳 → ℝ) (j : Fin k),
      (M : ℝ)⁻¹ * ∑ J : Fin k → Fin N, h (z (J j)) = (N : ℝ)⁻¹ * ∑ i, h (z i) := by
    intro h j
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have := natCast_mul_sum_apply_resample j (fun v => h (z v))
    field_simp
    linarith
  have hcent : ∀ I (h : 𝒳 → ℝ), ∑ j, (h (z (I j)) - (N : ℝ)⁻¹ * ∑ i, h (z i)) =
      (M : ℝ)⁻¹ * ∑ J, D I J h := by
    intro I h
    have hc : ∑ J : Fin k → Fin N, D I J h =
        ∑ j, ∑ J : Fin k → Fin N, (h (z (I j)) - h (z (J j))) := by
      simp only [hD]
      exact Finset.sum_comm
    conv_rhs => rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← hmarg h j, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]
  have hstep : ∀ I, (supAbs 𝓗 fun h =>
      (√(k : ℝ))⁻¹ * ∑ j, (h (z (I j)) - (N : ℝ)⁻¹ * ∑ i, h (z i))) ≤
      ENNReal.ofReal (√(k : ℝ))⁻¹ * unifAvg (fun J => supAbs 𝓗 (D I J)) := by
    intro I
    rw [supAbs_const_mul, abs_of_nonneg (by positivity)]
    gcongr
    simp_rw [hcent I]
    rw [supAbs_const_mul, abs_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos
      (by positivity), ENNReal.ofReal_natCast]
    exact mul_le_mul_right (supAbs_sum_le _ _) _
  have hswap : ∀ e : Fin k → Bool,
      unifAvg (fun I => unifAvg fun J => supAbs 𝓗 (D I J)) ≤ 2 * unifAvg (fun I => S1 I e) := by
    intro e
    let swf : (Fin k → Fin N) × (Fin k → Fin N) → (Fin k → Fin N) × (Fin k → Fin N) :=
      fun p => (fun j => if e j then p.1 j else p.2 j, fun j => if e j then p.2 j else p.1 j)
    have hswf : Function.Involutive swf := by
      rintro ⟨I, J⟩
      ext j <;> by_cases h : e j <;> simp [swf, h]
    let sw : Equiv.Perm ((Fin k → Fin N) × (Fin k → Fin N)) :=
      ⟨swf, swf, hswf.leftInverse, hswf.rightInverse⟩
    rw [← unifAvg_prod (fun p => supAbs 𝓗 (D p.1 p.2)), ← unifAvg_comp_perm sw]
    calc unifAvg (fun p => supAbs 𝓗 (D (sw p).1 (sw p).2))
        ≤ unifAvg (fun p : (Fin k → Fin N) × (Fin k → Fin N) => S1 p.1 e + S1 p.2 e) := by
          refine unifAvg_mono fun p => ?_
          have : D (sw p).1 (sw p).2 = fun h => ∑ j, boolSign (e j) * h (z (p.1 j)) +
              (-1) * ∑ j, boolSign (e j) * h (z (p.2 j)) := by
            funext h
            simp only [hD, sw, swf, Equiv.coe_fn_mk]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : e j <;> simp [hj] <;> ring
          rw [this]
          refine (supAbs_add_le _ _).trans ?_
          rw [supAbs_const_mul]
          simp [hS1]
      _ = 2 * unifAvg (fun I => S1 I e) := by
          rw [unifAvg_add, unifAvg_prod (fun p : (Fin k → Fin N) × (Fin k → Fin N) => S1 p.1 e),
            unifAvg_prod (fun p : (Fin k → Fin N) × (Fin k → Fin N) => S1 p.2 e)]
          simp only [unifAvg_const]
          rw [two_mul]
  unfold resampleSupMean
  calc unifAvg (fun I : Fin k → Fin N => supAbs 𝓗 fun h =>
        (√(k : ℝ))⁻¹ * ∑ j, (h (z (I j)) - (N : ℝ)⁻¹ * ∑ i, h (z i)))
      ≤ unifAvg (fun I => ENNReal.ofReal (√(k : ℝ))⁻¹ * unifAvg (fun J => supAbs 𝓗 (D I J))) :=
        unifAvg_mono hstep
    _ = ENNReal.ofReal (√(k : ℝ))⁻¹ *
          unifAvg (fun e : Fin k → Bool => unifAvg (fun I => unifAvg fun J => supAbs 𝓗 (D I J))) :=
        by rw [unifAvg_const_mul, unifAvg_const]
    _ ≤ ENNReal.ofReal (√(k : ℝ))⁻¹ * unifAvg (fun e => 2 * unifAvg (fun I => S1 I e)) :=
        mul_le_mul_right (unifAvg_mono hswap) _
    _ = _ := by
        rw [unifAvg_const_mul, unifAvg_comm]

/-- The resampling multipliers `Wᵢ(J, e) = ∑_{j : J j = i} eⱼ`, `i < N`, for `k` draws
`J : Fin k → Fin N` and signs `e : Fin k → Bool` (`signCount` is the case `k = N`). -/
noncomputable def resampleSignCount (J : Fin k → Fin N) (e : Fin k → Bool) (i : Fin N) : ℝ :=
  ∑ j, if J j = i then boolSign (e j) else 0

/-- Regrouping: `∑ⱼ eⱼ g(J j) = ∑ᵢ Wᵢ(J, e) g(i)`. -/
theorem sum_boolSign_mul_eq_sum_resampleSignCount (J : Fin k → Fin N) (e : Fin k → Bool)
    (g : Fin N → ℝ) : ∑ j, boolSign (e j) * g (J j) = ∑ i, resampleSignCount J e i * g i := by
  simp only [resampleSignCount, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Relabelling the pooled observations by `π⁻¹` permutes the multipliers by `π`. -/
theorem resampleSignCount_comp (π : Equiv.Perm (Fin N)) (J : Fin k → Fin N) (e : Fin k → Bool)
    (i : Fin N) : resampleSignCount (fun j => π.symm (J j)) e i = resampleSignCount J e (π i) := by
  simp only [resampleSignCount, Equiv.symm_apply_eq]

/-- Flipping the signs `eⱼ` with `J j = l` by `g l` multiplies `W_l` by the sign of `g l`. -/
theorem resampleSignCount_signFlip (J : Fin k → Fin N) (g : Fin N → Bool) (e : Fin k → Bool)
    (l : Fin N) : resampleSignCount J (signFlip (fun j => g (J j)) e) l =
      boolSign (g l) * resampleSignCount J e l := by
  simp only [resampleSignCount, Finset.mul_sum, boolSign_signFlip]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [hj]
    ring
  · simp

/-- **Sign flips and exchangeability within a block** (steps 3–4 of `bootSupMean_le`, for `k`
draws from `N` points and a block of `m` of them). For an injective `ι : Fin m → Fin N` (the
positions of the block in the pooled sample) and arbitrary points `x : Fin m → 𝒳`,
`E_J E_e ‖∑_{i<m} W_{ι i} δ_{xᵢ}‖_𝓗 = E_J E_e E_τ E_{e'} ‖∑_{i<m} |W_{ι i}| e'ᵢ δ_{x_{τ i}}‖_𝓗`:
the signs of the multipliers of the block may be replaced by independent signs, and their
positions shuffled by an independent uniform permutation `τ` of the block, since relabelling
the block by `τ` (extended by the identity off the block) preserves the uniform law of `J`. -/
theorem unifAvg_supAbs_resampleSignCount_block {m : ℕ} (x : Fin m → 𝒳) {ι : Fin m → Fin N}
    (hι : Function.Injective ι) :
    unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
      supAbs 𝓗 fun h => ∑ i, resampleSignCount J e (ι i) * h (x i)) =
    unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
      permSignedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|)) := by
  classical
  set G : (Fin m → ℝ) → ℝ≥0∞ := fun w => supAbs 𝓗 fun h => ∑ i, w i * h (x i) with hG
  -- sign flips
  have hflip : ∀ J : Fin k → Fin N,
      unifAvg (fun e : Fin k → Bool => G fun i => resampleSignCount J e (ι i)) =
        unifAvg (fun e => signedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|) 1) := by
    intro J
    have h1 : ∀ e' : Fin m → Bool,
        unifAvg (fun e : Fin k → Bool => G fun i => resampleSignCount J e (ι i)) =
        unifAvg (fun e => G fun i => boolSign (e' i) * resampleSignCount J e (ι i)) := by
      intro e'
      set g : Fin N → Bool := Function.extend ι e' (fun _ => true) with hg
      rw [← unifAvg_comp_perm (signFlip fun j => g (J j))]
      refine congrArg unifAvg (funext fun e => congrArg G (funext fun i => ?_))
      rw [resampleSignCount_signFlip, hg, hι.extend_apply]
    have h2 : ∀ w : Fin m → ℝ,
        unifAvg (fun e' : Fin m → Bool => G fun i => boolSign (e' i) * w i) =
        unifAvg (fun e' : Fin m → Bool => G fun i => boolSign (e' i) * |w i|) := by
      intro w
      rw [← unifAvg_comp_perm (signFlip fun i => decide (0 ≤ w i))
        (fun e' => G fun i => boolSign (e' i) * |w i|)]
      refine congrArg unifAvg (funext fun e' => congrArg G (funext fun i => ?_))
      rw [boolSign_signFlip, mul_assoc, boolSign_decide_mul_abs]
    have h1' : (fun e' : Fin m → Bool =>
        unifAvg (fun e => G fun i => boolSign (e' i) * resampleSignCount J e (ι i))) =
        fun _ => unifAvg (fun e => G fun i => resampleSignCount J e (ι i)) :=
      funext fun e' => (h1 e').symm
    calc unifAvg (fun e => G fun i => resampleSignCount J e (ι i))
        = unifAvg (fun e' : Fin m → Bool =>
            unifAvg fun e => G fun i => boolSign (e' i) * resampleSignCount J e (ι i)) := by
          rw [h1', unifAvg_const]
      _ = unifAvg (fun e => unifAvg fun e' : Fin m → Bool =>
            G fun i => boolSign (e' i) * resampleSignCount J e (ι i)) := unifAvg_comm _
      _ = unifAvg (fun e => unifAvg fun e' : Fin m → Bool =>
            G fun i => boolSign (e' i) * |resampleSignCount J e (ι i)|) :=
          congrArg unifAvg (funext fun e => h2 _)
      _ = _ := by
          refine congrArg unifAvg (funext fun e => congrArg unifAvg (funext fun e' => ?_))
          refine congrArg (supAbs 𝓗) (funext fun h => Finset.sum_congr rfl fun i _ => ?_)
          simp only [Equiv.Perm.one_apply]
          ring
  -- exchangeability within the block
  have key : ∀ τ : Equiv.Perm (Fin m),
      unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
        signedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|) 1) =
      unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
        signedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|) τ⁻¹) := by
    intro τ
    set π : Equiv.Perm (Fin N) := τ.extendDomain (Equiv.ofInjective ι hι) with hπ
    have hπι : ∀ i, π (ι i) = ι (τ i) := fun i => by
      have := Equiv.Perm.extendDomain_apply_image τ (Equiv.ofInjective ι hι) i
      simpa [hπ] using this
    let A : Equiv.Perm (Fin k → Fin N) :=
      ⟨fun J j => π.symm (J j), fun J j => π (J j),
        fun J => by funext j; exact π.apply_symm_apply (J j),
        fun J => by funext j; exact π.symm_apply_apply (J j)⟩
    rw [← unifAvg_comp_perm A]
    refine congrArg unifAvg (funext fun J => congrArg unifAvg (funext fun e => ?_))
    simp only [A, Equiv.coe_fn_mk, resampleSignCount_comp, hπι]
    rw [← signedSup_comp x (fun i => |resampleSignCount J e (ι i)|) τ τ⁻¹, inv_mul_cancel]
  calc unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
        G fun i => resampleSignCount J e (ι i))
      = unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
          signedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|) 1) :=
        congrArg unifAvg (funext hflip)
    _ = unifAvg (fun τ : Equiv.Perm (Fin m) =>
        unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
          signedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|) 1)) := (unifAvg_const _).symm
    _ = unifAvg (fun τ : Equiv.Perm (Fin m) =>
        unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
          signedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|) τ⁻¹)) :=
        congrArg unifAvg (funext key)
    _ = unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
        unifAvg fun τ : Equiv.Perm (Fin m) =>
          signedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|) τ⁻¹) := by
        rw [unifAvg_comm]
        exact congrArg unifAvg (funext fun J => unifAvg_comm _)
    _ = _ := by
        refine congrArg unifAvg (funext fun J => congrArg unifAvg (funext fun e => ?_))
        exact unifAvg_comp_perm (Equiv.inv _) (fun τ => signedSup 𝓗 x _ τ)

/-- **Fourth moment of the resampling multipliers**: `E_J E_e ∑ᵢ Wᵢ(J, e)⁴ ≤ 3 (k + k²/N)`.
Given `J`, `E_e Wᵢ⁴ ≤ 3 Mᵢ²` with `Mᵢ = #{j : J j = i}`, and
`E_J ∑ᵢ Mᵢ² = ∑_{a, c < k} P(J a = J c) ≤ k + k²/N`. For `k = N` this is
`avg_sum_signCount_pow_four_le` (with `6n` there). -/
theorem avg_sum_resampleSignCount_pow_four_le (hN : 0 < N) :
    (Fintype.card (Fin k → Fin N) : ℝ)⁻¹ * ∑ J : Fin k → Fin N,
      (Fintype.card (Fin k → Bool) : ℝ)⁻¹ * ∑ e : Fin k → Bool,
        ∑ i, resampleSignCount J e i ^ 4 ≤ 3 * ((k : ℝ) + k ^ 2 / N) := by
  set M := (Fintype.card (Fin k → Fin N) : ℝ) with hM_def
  set B := (Fintype.card (Fin k → Bool) : ℝ) with hB_def
  have hB : 0 < B := by
    rw [hB_def]
    exact_mod_cast Fintype.card_pos
  have hM : 0 < M := by
    have : Nonempty (Fin k → Fin N) := ⟨fun _ => ⟨0, hN⟩⟩
    rw [hM_def]
    exact_mod_cast Fintype.card_pos
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hI : ∀ J : Fin k → Fin N, B⁻¹ * ∑ e : Fin k → Bool, ∑ i, resampleSignCount J e i ^ 4 ≤
      3 * ∑ a, ∑ c, (if J a = J c then 1 else 0 : ℝ) := by
    intro J
    have hW : ∀ e i, resampleSignCount J e i =
        ∑ j, (if J j = i then (1 : ℝ) else 0) * boolSign (e j) := by
      intro e i
      simp only [resampleSignCount, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    calc B⁻¹ * ∑ i, ∑ e : Fin k → Bool, resampleSignCount J e i ^ 4
        ≤ B⁻¹ * ∑ i, B * (3 * (∑ j, (if J j = i then (1 : ℝ) else 0) ^ 2) ^ 2) := by
          gcongr with i
          simp_rw [hW]
          exact sum_rademacher_pow_four_le _ fun j => by split_ifs <;> norm_num
      _ = 3 * ∑ i, (∑ j, (if J j = i then (1 : ℝ) else 0)) ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> norm_num
      _ = 3 * ∑ a, ∑ c, (if J a = J c then 1 else 0 : ℝ) := by
          congr 1
          simp_rw [sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true]
          by_cases hac : J a = J c
          · simp [hac]
          · simp [hac, Ne.symm hac]
  have hpair : ∀ a c : Fin k, M⁻¹ * ∑ J : Fin k → Fin N, (if J a = J c then 1 else 0 : ℝ) ≤
      (if a = c then 1 else 0) + (N : ℝ)⁻¹ := by
    intro a c
    by_cases hac : a = c
    · subst hac
      simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← hM_def, inv_mul_cancel₀ hM.ne']
      have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      linarith
    · have h := natCast_mul_sum_ite_eq_resample (N := N) hac
      have hs : ∑ J : Fin k → Fin N, (if J a = J c then 1 else 0 : ℝ) = M / N := by
        rw [eq_div_iff hN', mul_comm]
        exact h
      rw [hs, ite_eq_right hac, zero_add, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hM.ne',
        one_mul]
  calc M⁻¹ * ∑ J : Fin k → Fin N, B⁻¹ * ∑ e : Fin k → Bool, ∑ i, resampleSignCount J e i ^ 4
      ≤ M⁻¹ * ∑ J : Fin k → Fin N, 3 * ∑ a, ∑ c, (if J a = J c then 1 else 0 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ => hI J) (by positivity)
    _ = 3 * ∑ a, ∑ c, M⁻¹ * ∑ J : Fin k → Fin N, (if J a = J c then 1 else 0 : ℝ) := by
        simp only [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun J _ => by ring
    _ ≤ 3 * ∑ a : Fin k, ∑ c : Fin k, ((if a = c then 1 else 0) + (N : ℝ)⁻¹) := by
        gcongr with a _ c _
        exact hpair a c
    _ = 3 * ((k : ℝ) + k ^ 2 / N) := by
        have hc : ∀ a : Fin k, ∑ c : Fin k, ((if a = c then 1 else 0) + (N : ℝ)⁻¹) =
            1 + k / N := by
          intro a
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Jensen's inequality with the fourth moment bound:
`E_J E_e (∑ᵢ Wᵢ⁴)^{1/4} ≤ (3 (k + k²/N))^{1/4}`. -/
theorem unifAvg_sqrt_sqrt_sum_resampleSignCount_le (hN : 0 < N) :
    unifAvg (fun J : Fin k → Fin N => unifAvg fun e : Fin k → Bool =>
      ENNReal.ofReal (√√(∑ i, resampleSignCount J e i ^ 4))) ≤
        ENNReal.ofReal (√√(3 * ((k : ℝ) + k ^ 2 / N))) := by
  have : Nonempty (Fin k → Fin N) := ⟨fun _ => ⟨0, hN⟩⟩
  set Q : (Fin k → Fin N) → (Fin k → Bool) → ℝ := fun J e => ∑ i, resampleSignCount J e i ^ 4
    with hQ
  have hQ0 : ∀ J e, 0 ≤ Q J e := fun J e => Finset.sum_nonneg fun i _ => by positivity
  simp only [unifAvg_ofReal _ (fun e => Real.sqrt_nonneg _)]
  rw [unifAvg_ofReal]
  swap
  · intro J
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => Real.sqrt_nonneg _)
  refine ENNReal.ofReal_le_ofReal ?_
  calc (Fintype.card (Fin k → Fin N) : ℝ)⁻¹ * ∑ J : Fin k → Fin N,
        (Fintype.card (Fin k → Bool) : ℝ)⁻¹ * ∑ e : Fin k → Bool, √√(Q J e)
      ≤ (Fintype.card (Fin k → Fin N) : ℝ)⁻¹ * ∑ J : Fin k → Fin N,
        √√((Fintype.card (Fin k → Bool) : ℝ)⁻¹ * ∑ e : Fin k → Bool, Q J e) := by
        gcongr with J
        exact avg_sqrt_sqrt_le _ (hQ0 J)
    _ ≤ √√((Fintype.card (Fin k → Fin N) : ℝ)⁻¹ * ∑ J : Fin k → Fin N,
        (Fintype.card (Fin k → Bool) : ℝ)⁻¹ * ∑ e : Fin k → Bool, Q J e) :=
        avg_sqrt_sqrt_le _ fun J =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hQ0 J e)
    _ ≤ √√(3 * ((k : ℝ) + k ^ 2 / N)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (avg_sum_resampleSignCount_pow_four_le hN))

/-- The fourth power sum of a block of the multipliers is at most that of all of them. -/
theorem sum_abs_resampleSignCount_pow_four_le {m : ℕ} {ι : Fin m → Fin N}
    (hι : Function.Injective ι) (J : Fin k → Fin N) (e : Fin k → Bool) :
    ∑ i, |resampleSignCount J e (ι i)| ^ 4 ≤ ∑ l, resampleSignCount J e l ^ 4 := by
  have h1 : ∑ i, |resampleSignCount J e (ι i)| ^ 4 =
      ∑ l ∈ Finset.univ.map ⟨ι, hι⟩, resampleSignCount J e l ^ 4 := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => Even.pow_abs ⟨2, rfl⟩ _
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg fun l => by positivity

/-- The constant `2 k^{-1/2} (3 (k + k²/N))^{1/4}` of the resampling inequality (the library's
own; it equals `2 (3 (1/k + 1/N))^{1/4}`, `resampleConst_eq`). -/
noncomputable def resampleConst (k N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * ENNReal.ofReal (√√(3 * ((k : ℝ) + k ^ 2 / N))))

/-- **The data-free weight of the subsample size `K` for a block** `ι : Fin m → Fin N` of the
pooled sample: `2 k^{-1/2} E_{J,e} c_K(|W_{ι(·)}(J, e)|)`, with `c_K` the Abel weight
`abelCoef` (the analogue of `bootWeight`). -/
noncomputable def resampleBlockWeight {m : ℕ} (k : ℕ) (ι : Fin m → Fin N) (K : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin N =>
    unifAvg fun e : Fin k → Bool =>
      ENNReal.ofReal (abelCoef (fun i => |resampleSignCount J e (ι i)|) K))

/-- The block weights of the subsample sizes `n₀ ≤ K ≤ m` sum to at most
`resampleConst k N · 2 m^{1/4}`. -/
theorem sum_resampleBlockWeight_le {m : ℕ} {ι : Fin m → Fin N} (hι : Function.Injective ι)
    (hN : 0 < N) {n₀ : ℕ} (h1 : 1 ≤ n₀) :
    ∑ K ∈ Icc n₀ m, resampleBlockWeight k ι K ≤
      resampleConst k N * ENNReal.ofReal (2 * √√(m : ℝ)) := by
  have hpt : ∀ (J : Fin k → Fin N) (e : Fin k → Bool),
      ∑ K ∈ Icc n₀ m, ENNReal.ofReal (abelCoef (fun i => |resampleSignCount J e (ι i)|) K) ≤
        ENNReal.ofReal (√√(∑ l, resampleSignCount J e l ^ 4)) *
          ENNReal.ofReal (2 * √√(m : ℝ)) := by
    intro J e
    rw [← ENNReal.ofReal_sum_of_nonneg fun K _ => abelCoef_nonneg (fun i => abs_nonneg _) K,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal
      ((sum_abelCoef_le (fun i => abs_nonneg _) h1).trans ?_)
    have h4 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
      (sum_abs_resampleSignCount_pow_four_le hι J e))
    have : 0 ≤ √√(m : ℝ) := Real.sqrt_nonneg _
    nlinarith
  calc ∑ K ∈ Icc n₀ m, resampleBlockWeight k ι K
      = ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin N =>
          unifAvg fun e : Fin k → Bool => ∑ K ∈ Icc n₀ m,
            ENNReal.ofReal (abelCoef (fun i => |resampleSignCount J e (ι i)|) K)) := by
        simp only [resampleBlockWeight, unifAvg_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin N =>
          unifAvg fun e : Fin k → Bool =>
            ENNReal.ofReal (√√(∑ l, resampleSignCount J e l ^ 4)) *
              ENNReal.ofReal (2 * √√(m : ℝ))) :=
        mul_le_mul_right (mul_le_mul_right
          (unifAvg_mono fun J => unifAvg_mono fun e => hpt J e) _) _
    _ = ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin N =>
          unifAvg fun e : Fin k → Bool =>
            ENNReal.ofReal (√√(∑ l, resampleSignCount J e l ^ 4))) *
              ENNReal.ofReal (2 * √√(m : ℝ)) := by
        simp only [unifAvg_mul_const]
        ring
    _ ≤ resampleConst k N * ENNReal.ofReal (2 * √√(m : ℝ)) := by
        unfold resampleConst
        gcongr
        exact unifAvg_sqrt_sqrt_sum_resampleSignCount_le hN

/-- **The bound for one block, weighted form.** For a block `ι : Fin m → Fin N` (injective) of
the pooled sample, points `x : Fin m → 𝒳` and `1 ≤ n₀ ≤ m`,
`2 k^{-1/2} E_J E_e ‖∑_{i<m} W_{ι i} δ_{xᵢ}‖_𝓗 ≤ resampleConst k N · (n₀ − 1) ℙ_m‖δₓ‖_𝓗 +
∑_{n₀ ≤ K ≤ m} w_K R_K(x)`, with `R_K = permRadAvg 𝓗 x K` and `w_K = resampleBlockWeight k ι K`.
It combines `unifAvg_supAbs_resampleSignCount_block` with the deterministic Abel-summation bound
`permSignedSup_le_weighted` (proofs of Lemmas 2.9.1, pp. 267–268, and 3.7.7, p. 499). -/
theorem two_mul_unifAvg_block_le_weighted {m : ℕ} (x : Fin m → 𝒳) {ι : Fin m → Fin N}
    (hι : Function.Injective ι) (hN : 0 < N) {n₀ : ℕ} (h1 : 1 ≤ n₀) (h2 : n₀ ≤ m) :
    ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg (fun J : Fin k → Fin N =>
      unifAvg fun e : Fin k → Bool =>
        supAbs 𝓗 fun h => ∑ i, resampleSignCount J e (ι i) * h (x i))) ≤
      resampleConst k N * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x) +
        ∑ K ∈ Icc n₀ m, resampleBlockWeight k ι K * permRadAvg 𝓗 x K := by
  set E := (n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x with hE
  rw [unifAvg_supAbs_resampleSignCount_block x hι]
  calc ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg (fun J : Fin k → Fin N =>
        unifAvg fun e : Fin k → Bool =>
          permSignedSup 𝓗 x (fun i => |resampleSignCount J e (ι i)|)))
      ≤ ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin N =>
          unifAvg fun e : Fin k → Bool =>
            ENNReal.ofReal (√√(∑ l, resampleSignCount J e l ^ 4)) * E +
            ∑ K ∈ Icc n₀ m, ENNReal.ofReal
              (abelCoef (fun i => |resampleSignCount J e (ι i)|) K) * permRadAvg 𝓗 x K) := by
        refine mul_le_mul_right (mul_le_mul_right
          (unifAvg_mono fun J => unifAvg_mono fun e => ?_) _) _
        refine (permSignedSup_le_weighted (𝓗 := 𝓗) x (fun i => |resampleSignCount J e (ι i)|)
          (fun i => abs_nonneg _) h1 h2).trans (add_le_add ?_ le_rfl)
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
          (sum_abs_resampleSignCount_pow_four_le hι J e))
    _ = ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin N =>
          unifAvg fun e : Fin k → Bool =>
            ENNReal.ofReal (√√(∑ l, resampleSignCount J e l ^ 4))) * E +
        ∑ K ∈ Icc n₀ m, resampleBlockWeight k ι K * permRadAvg 𝓗 x K := by
        simp only [unifAvg_add, unifAvg_sum, unifAvg_mul_const, resampleBlockWeight]
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun K _ => by ring
    _ ≤ resampleConst k N * E + ∑ K ∈ Icc n₀ m, resampleBlockWeight k ι K * permRadAvg 𝓗 x K := by
        unfold resampleConst
        gcongr
        exact unifAvg_sqrt_sqrt_sum_resampleSignCount_le hN

/-- **A finite-sample maximal inequality for the two-sample bootstrap** (an analogue, for the
pooled sample, of Lemma 3.7.7, p. 499, of van der Vaart and Wellner (2023), given the data and
without Poissonization). For points `x : Fin m → 𝒳`, `y : Fin n → 𝒳` with pooled sample
`z = (x, y)`, `N = m + n`, any resample size `k`, an arbitrary class `𝓗` and
`1 ≤ n₀ ≤ min(m, n)`,
`E_J ‖k^{-1/2} ∑_{j<k} (δ_{z_{J j}} − ℍ_N)‖_𝓗 ≤ resampleConst k N · (n₀ − 1)(ℙ_m‖δₓ‖_𝓗 +
ℚ_n‖δ_y‖_𝓗) + ∑_{n₀ ≤ K ≤ m} w_K R_K(x) + ∑_{n₀ ≤ K ≤ n} w'_K R_K(y)`,
where `R_K` are the subsample Rademacher averages of each sample separately (`permRadAvg`) and
the data-free weights `w_K, w'_K` (`resampleBlockWeight`) have sums at most
`resampleConst k N · 2 N^{1/4} = 4 (3 (N/k + 1))^{1/4}` (`sum_resampleBlockWeight_le`,
`resampleConst_mul_le`).

The proof is that of `bootSupMean_le_weighted` with two changes, which are the library's own:
the resample size `k` is arbitrary, and the triangle inequality splits the multiplier process
`∑_l W_l δ_{z_l}` into the two samples before the sign-flip and exchangeability steps, which
are then applied within each sample (`unifAvg_supAbs_resampleSignCount_block`), so that only
subsamples of a single i.i.d. sample appear on the right. -/
theorem resampleSupMean_append_le_weighted {m n : ℕ} (x : Fin m → 𝒳) (y : Fin n → 𝒳)
    {n₀ : ℕ} (h1 : 1 ≤ n₀) (hm : n₀ ≤ m) (hn : n₀ ≤ n) (k : ℕ) :
    resampleSupMean 𝓗 (Fin.append x y) k ≤
      resampleConst k (m + n) * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x) +
        resampleConst k (m + n) * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 y) +
        (∑ K ∈ Icc n₀ m, resampleBlockWeight k (Fin.castAdd n : Fin m → Fin (m + n)) K *
            permRadAvg 𝓗 x K +
          ∑ K ∈ Icc n₀ n, resampleBlockWeight k (Fin.natAdd m : Fin n → Fin (m + n)) K *
            permRadAvg 𝓗 y K) := by
  have hN : 0 < m + n := by omega
  have hsplit : ∀ (J : Fin k → Fin (m + n)) (e : Fin k → Bool),
      (supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (Fin.append x y (J j))) ≤
        (supAbs 𝓗 fun h => ∑ i, resampleSignCount J e (Fin.castAdd n i) * h (x i)) +
        supAbs 𝓗 fun h => ∑ i, resampleSignCount J e (Fin.natAdd m i) * h (y i) := by
    intro J e
    refine le_of_eq_of_le (congrArg (supAbs 𝓗) (funext fun h => ?_)) (supAbs_add_le _ _)
    rw [sum_boolSign_mul_eq_sum_resampleSignCount J e (fun l => h (Fin.append x y l)),
      Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  refine (resampleSupMean_le_two_mul 𝓗 _ hN k).trans ?_
  calc ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg fun J : Fin k → Fin (m + n) =>
        unifAvg fun e : Fin k → Bool =>
          supAbs 𝓗 fun h => ∑ j, boolSign (e j) * h (Fin.append x y (J j)))
      ≤ ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg (fun J : Fin k → Fin (m + n) =>
          unifAvg fun e : Fin k → Bool =>
            supAbs 𝓗 fun h => ∑ i, resampleSignCount J e (Fin.castAdd n i) * h (x i))) +
        ENNReal.ofReal (√(k : ℝ))⁻¹ * (2 * unifAvg (fun J : Fin k → Fin (m + n) =>
          unifAvg fun e : Fin k → Bool =>
            supAbs 𝓗 fun h => ∑ i, resampleSignCount J e (Fin.natAdd m i) * h (y i))) := by
        rw [← mul_add, ← mul_add]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        rw [← unifAvg_add]
        refine unifAvg_mono fun J => ?_
        rw [← unifAvg_add]
        exact unifAvg_mono fun e => hsplit J e
    _ ≤ (resampleConst k (m + n) * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 x) +
          ∑ K ∈ Icc n₀ m, resampleBlockWeight k (Fin.castAdd n : Fin m → Fin (m + n)) K *
            permRadAvg 𝓗 x K) +
        (resampleConst k (m + n) * ((n₀ - 1 : ℝ≥0∞) * envAvg 𝓗 y) +
          ∑ K ∈ Icc n₀ n, resampleBlockWeight k (Fin.natAdd m : Fin n → Fin (m + n)) K *
            permRadAvg 𝓗 y K) :=
        add_le_add (two_mul_unifAvg_block_le_weighted x (Fin.castAdd_injective m n) hN h1 hm)
          (two_mul_unifAvg_block_le_weighted y (Fin.natAdd_injective n m) hN h1 hn)
    _ = _ := by ring

/-- `resampleConst k N = 2 (3 (1/k + 1/N))^{1/4}`. -/
theorem resampleConst_eq (hk : 0 < k) (hN : 0 < N) :
    resampleConst k N = ENNReal.ofReal (2 * √√(3 * (1 / (k : ℝ) + 1 / N))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : (0 : ℝ) ≤ 3 * (1 / (k : ℝ) + 1 / N) := by positivity
  have h3 : 3 * ((k : ℝ) + k ^ 2 / N) = 3 * (1 / (k : ℝ) + 1 / N) * k ^ 2 := by
    field_simp
  have hs : √√(3 * ((k : ℝ) + k ^ 2 / N)) = √√(3 * (1 / (k : ℝ) + 1 / N)) * √(k : ℝ) := by
    rw [h3, Real.sqrt_mul hb, Real.sqrt_sq hk'.le, Real.sqrt_mul (Real.sqrt_nonneg _)]
  unfold resampleConst
  rw [hs, mul_left_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
  field_simp

/-- The total weight: `resampleConst k N · 2 m^{1/4} ≤ 4 (3 (N/k + 1))^{1/4}` for `m ≤ N`. -/
theorem resampleConst_mul_le {m : ℕ} (hk : 0 < k) (hmN : m ≤ N) :
    resampleConst k N * ENNReal.ofReal (2 * √√(m : ℝ)) ≤
      ENNReal.ofReal (4 * √√(3 * ((N : ℝ) / k + 1))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hN : 0 < N := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [resampleConst_eq hk hN, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have heq : 3 * ((N : ℝ) / k + 1) = 3 * (1 / (k : ℝ) + 1 / N) * N := by
    field_simp
  rw [heq, Real.sqrt_mul (x := 3 * (1 / (k : ℝ) + 1 / N)) (by positivity) (N : ℝ),
    Real.sqrt_mul (x := √(3 * (1 / (k : ℝ) + 1 / N))) (Real.sqrt_nonneg _) √(N : ℝ)]
  have hle : √√(m : ℝ) ≤ √√(N : ℝ) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hmN')
  have h0 : 0 ≤ √√(3 * (1 / (k : ℝ) + 1 / N)) := Real.sqrt_nonneg _
  nlinarith

/-- The total block weight under `k ≥ c N`: `∑_{n₀ ≤ K ≤ m} w_K ≤ 4 (3 (1/c + 1))^{1/4}`. -/
theorem sum_resampleBlockWeight_le_of_le {m N k n₀ : ℕ} {ι : Fin m → Fin N}
    (hι : Function.Injective ι) (hmN : m ≤ N) (hN : 0 < N) (hk : 0 < k) (h1 : 1 ≤ n₀) {c : ℝ}
    (hc : 0 < c) (hkc : c * N ≤ k) :
    ∑ K ∈ Finset.Icc n₀ m, resampleBlockWeight k ι K ≤
      ENNReal.ofReal (4 * √√(3 * (1 / c + 1))) := by
  refine (sum_resampleBlockWeight_le hι hN h1).trans ((resampleConst_mul_le hk hmN).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have hNk : (N : ℝ) / k ≤ 1 / c := by
    rw [div_le_div_iff₀ (by exact_mod_cast hk) hc]
    linarith
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith)))
    (by norm_num)

end Deterministic

/-! ### The oscillation term -/

section Osc

variable {𝒳 : Type*}

/-- Linearity of the resampling process: `Z s − Z t` is the resampling sum of `s − t`, for
`Z = resampleProcLInf hG z J` (as `bootProcLInf_sub` for `k = N`). -/
theorem resampleProcLInf_sub {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {N k : ℕ} (z : Fin N → 𝒳) (J : Fin k → Fin N) (s t : 𝓕) :
    resampleProcLInf hG z J s - resampleProcLInf hG z J t =
      (√(k : ℝ))⁻¹ * ∑ j, (((s : 𝒳 → ℝ) - t) (z (J j)) -
        (N : ℝ)⁻¹ * ∑ i, ((s : 𝒳 → ℝ) - t) (z i)) := by
  simp only [resampleProcLInf_apply, Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

/-- **The oscillation term is bounded by the resampling mean of the differences**: if every pair
`s, t ∈ 𝓕` with `ρ(s, t) < δ` has `s − t ∈ 𝓗`, then given the pooled sample `z` the integral
of `min(2, sup_{ρ(s, t) < δ} |Z s − Z t|)` under the law of `Z = √k(ℙ̂_{k,N} − ℍ_N)` is at most
`E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_𝓗`, by linearity of the process (as `lintegral_osc_bootLawLInf_le`). -/
theorem lintegral_osc_poolBootLawLInf_le {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ρ : 𝓕 → 𝓕 → ℝ} {δ : ℝ} {𝓗 : Set (𝒳 → ℝ)}
    (hρ : ∀ s t : 𝓕, ρ s t < δ → ((s : 𝒳 → ℝ) - t) ∈ 𝓗) {N : ℕ} (z : Fin N → 𝒳) (k : ℕ) :
    ∫⁻ w, ENNReal.ofReal (min 2 (oscSup ρ δ w)) ∂(poolBootLawLInf hG z k) ≤
      resampleSupMean 𝓗 z k := by
  rw [poolBootLawLInf, lintegral_unifLaw, resampleSupMean, unifAvg]
  refine mul_le_mul_right (Finset.sum_le_sum fun J _ => ?_) _
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ofReal_oscSup_le fun s t hst => ?_)
  rw [resampleProcLInf_sub hG z J s t]
  exact le_iSup₂ (f := fun (h : 𝒳 → ℝ) (_ : h ∈ 𝓗) => ENNReal.ofReal
    |(√(k : ℝ))⁻¹ * ∑ j, (h (z (J j)) - (N : ℝ)⁻¹ * ∑ i, h (z i))|) _ (hρ s t hst)

/-- Monotonicity of `‖·‖_𝓗` in the class `𝓗`. -/
theorem supAbs_mono_set {𝓗 𝓗' : Set (𝒳 → ℝ)} (h : 𝓗 ⊆ 𝓗') (F : (𝒳 → ℝ) → ℝ) :
    supAbs 𝓗 F ≤ supAbs 𝓗' F :=
  iSup₂_mono' fun g hg => ⟨g, h hg, le_rfl⟩

/-- Monotonicity of `permRadAvg` in the class. -/
theorem permRadAvg_mono_set {𝓗 𝓗' : Set (𝒳 → ℝ)} (h : 𝓗 ⊆ 𝓗') {n : ℕ} (x : Fin n → 𝒳)
    (K : ℕ) : permRadAvg 𝓗 x K ≤ permRadAvg 𝓗' x K := by
  simp only [permRadAvg_eq]
  exact unifAvg_mono fun σ => unifAvg_mono fun e => supAbs_mono_set h _

/-- Monotonicity of `envAvg` in the class. -/
theorem envAvg_mono_set {𝓗 𝓗' : Set (𝒳 → ℝ)} (h : 𝓗 ⊆ 𝓗') {n : ℕ} (x : Fin n → 𝒳) :
    envAvg 𝓗 x ≤ envAvg 𝓗' x := by
  simp only [envAvg_eq]
  exact mul_le_mul_right (Finset.sum_le_sum fun i _ => supAbs_mono_set h _) _

end Osc

section InProbability

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- A difference `s − t` with `ρ(s, t) < δ`, for `ρ` dominating the `L₂(R)` distance, lies in
`pairDiff 𝓕 R δ` (under a measurable class with an envelope in `L₂(R)`). -/
theorem sub_mem_pairDiff_of_l2Dist_le {R : Measure 𝒳} (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hG2 : MemLp G 2 R) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρR : ∀ s t, l2Dist R 𝓕 s t ≤ ρ s t) {δ : ℝ} (s t : 𝓕) (hst : ρ s t < δ) :
    ((s : 𝒳 → ℝ) - t) ∈ pairDiff 𝓕 R δ := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 R := fun f hf =>
    hG2.of_le (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hst' : l2Dist R 𝓕 s t < δ := (hρR s t).trans_lt hst
  refine ⟨s, s.2, t, t.2, ?_, rfl⟩
  rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hst')).2 hst'

/-- `2 (3 (1/k + 1/N))^{1/4} → 0` as `k, N → ∞`. -/
theorem tendsto_resampleConst {ι : Type*} {l : Filter ι} {k N : ι → ℕ}
    (hk : Tendsto k l atTop) (hN : Tendsto N l atTop) :
    Tendsto (fun i => resampleConst (k i) (N i)) l (𝓝 0) := by
  have h0 : Tendsto (fun i => 1 / (k i : ℝ) + 1 / (N i : ℝ)) l (𝓝 0) := by
    have := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk).inv_tendsto_atTop.add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN).inv_tendsto_atTop
    simpa only [one_div, add_zero, Function.comp_def, Pi.inv_apply] using this
  have hcont : Continuous fun t : ℝ => ENNReal.ofReal (2 * √√(3 * t)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_sqrt.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))
  have hlim := (hcont.tendsto 0).comp h0
  simp only [mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0, hN.eventually_gt_atTop 0] with i hi hNi
  exact (resampleConst_eq hi hNi).symm

/-- **Conditional asymptotic equicontinuity of the two-sample bootstrap in mean, in
probability** (the oscillation step of the proof of Theorem 3.8.6 of van der Vaart and Wellner
(2023), p. 511, by the library's route). Let `X₀, X₁, …` be i.i.d. with law `P`, `Y₀, Y₁, …`
i.i.d. with law `Q` (no independence between the two sequences is needed), `𝓕` pointwise
measurable with an envelope `G ∈ L₂(P) ∩ L₂(Q)`, and suppose the Rademacher asymptotic
equicontinuity in mean holds for `P` and for `Q` (`hradP`, `hradQ`; they follow from the
Donsker property, `exists_lintegral_radSupMean_pairDiff_le_of_donsker`). Let `m, n → ∞` along
any filter and `k ≥ c (m + n)`, `c > 0`. Then for all `ε, η > 0` there is `δ > 0` such that
eventually `P*(E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_{𝓕_δ} > ε) ≤ η`, where `𝓕_δ` is the set of differences
`f − g`, `f, g ∈ 𝓕`, with `‖f − g‖_{P,2} < δ` and `‖f − g‖_{Q,2} < δ`.

The proof integrates the finite-sample inequality `resampleSupMean_append_le_weighted`: the
envelope term is `O((1/k + 1/N)^{1/4})`, the weights have bounded total mass because
`k ≥ c N`, and by exchangeability within each sample the subsample Rademacher averages
integrate to those of the first `K` observations of that sample. Markov's inequality finishes.
No ratio `m/N → λ` is needed. The constants are the library's own. -/
theorem exists_eventually_measure_resampleSupMean_append_le (hX : ∀ i, Measurable (X i))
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
    (hn : Tendsto n l atTop) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ i in l, μ {ω | ENNReal.ofReal ε < resampleSupMean
      (pairDiff 𝓕 (μ.map (X 0)) δ ∩ pairDiff 𝓕 (μ.map (Y 0)) δ)
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)} ≤
        ENNReal.ofReal η := by
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  obtain ⟨P, hP⟩ : ∃ P, P = μ.map (X 0) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = μ.map (Y 0) := ⟨_, rfl⟩
  rw [← hP] at hGP hradP ⊢
  rw [← hQ] at hGQ hradQ ⊢
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  -- constants
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = 4 * √√(3 * (1 / c + 1)) := ⟨_, rfl⟩
  have hCw0 : 0 < Cw := by
    rw [hCw]
    have : 0 < 3 * (1 / c + 1) := by positivity
    positivity
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε * η / (8 * Cw) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨δP, hδP, KP, hKP⟩ := hradP ε' hε'0
  obtain ⟨δQ, hδQ, KQ, hKQ⟩ := hradQ ε' hε'0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δP δQ := ⟨_, rfl⟩
  refine ⟨δ, hδ ▸ lt_min hδP hδQ, ?_⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = max KP KQ + 1 := ⟨_, rfl⟩
  obtain ⟨CP, hCP⟩ : ∃ C, C = ∫⁻ z, ENNReal.ofReal (2 * G z) ∂P := ⟨_, rfl⟩
  obtain ⟨CQ, hCQ⟩ : ∃ C, C = ∫⁻ z, ENNReal.ofReal (2 * G z) ∂Q := ⟨_, rfl⟩
  have hCPtop : CP ≠ ⊤ := hCP ▸ ((hGP.integrable one_le_two).const_mul 2).lintegral_lt_top.ne
  have hCQtop : CQ ≠ ⊤ := hCQ ▸ ((hGQ.integrable one_le_two).const_mul 2).lintegral_lt_top.ne
  -- the classes
  have hcP : (pairDiff 𝓖 P δ).Countable := countable_pairDiff h𝓖c δ
  have hcQ : (pairDiff 𝓖 Q δ).Countable := countable_pairDiff h𝓖c δ
  have hmP : ∀ h ∈ pairDiff 𝓖 P δ, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  have hmQ : ∀ h ∈ pairDiff 𝓖 Q δ, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  -- the sizes
  have hkR : Tendsto (fun i => (k i : ℝ)) l atTop := by
    have h1 : Tendsto (fun i => c * (m i : ℝ)) l atTop :=
      (tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hc
    refine tendsto_atTop_mono' l ?_ h1
    filter_upwards [hkc] with i hi
    have : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
    nlinarith
  have hk : Tendsto k l atTop := tendsto_natCast_atTop_iff.1 hkR
  have hN : Tendsto (fun i => m i + n i) l atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right _ _) hm
  have hlimE : Tendsto (fun i => resampleConst (k i) (m i + n i) *
      ((n₀ - 1 : ℝ≥0∞) * (CP + CQ))) l (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := (n₀ - 1 : ℝ≥0∞) * (CP + CQ))
      (tendsto_resampleConst hk hN) (Or.inr (ENNReal.mul_ne_top
        (ENNReal.sub_ne_top (ENNReal.natCast_ne_top n₀))
        (ENNReal.add_ne_top.2 ⟨hCPtop, hCQtop⟩)))
    simpa using this
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [hm.eventually_ge_atTop n₀, hn.eventually_ge_atTop n₀, hkc,
    hk.eventually_gt_atTop 0, hlimE.eventually (Iic_mem_nhds hpos)] with i hmi hni hki hk0 hEi
  -- the per-sample terms
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = resampleConst (k i) (m i + n i) := ⟨_, rfl⟩
  rw [← hrc] at hEi
  obtain ⟨wX, hwX⟩ : ∃ w : ℕ → ℝ≥0∞, w = resampleBlockWeight (k i)
      (Fin.castAdd (n i) : Fin (m i) → Fin (m i + n i)) := ⟨_, rfl⟩
  obtain ⟨wY, hwY⟩ : ∃ w : ℕ → ℝ≥0∞, w = resampleBlockWeight (k i)
      (Fin.natAdd (m i) : Fin (n i) → Fin (m i + n i)) := ⟨_, rfl⟩
  have hwXs : ∑ K ∈ Finset.Icc n₀ (m i), wX K ≤ ENNReal.ofReal Cw := by
    rw [hwX, hCw]
    exact sum_resampleBlockWeight_le_of_le (Fin.castAdd_injective _ _) (Nat.le_add_right _ _)
      (by omega) hk0 (by omega) hc (by push_cast; linarith)
  have hwYs : ∑ K ∈ Finset.Icc n₀ (n i), wY K ≤ ENNReal.ofReal Cw := by
    rw [hwY, hCw]
    exact sum_resampleBlockWeight_le_of_le (Fin.natAdd_injective _ _) (Nat.le_add_left _ _)
      (by omega) hk0 (by omega) hc (by push_cast; linarith)
  obtain ⟨envX, henvX⟩ : ∃ env : Ω → ℝ≥0∞, env = fun ω =>
      (m i : ℝ≥0∞)⁻¹ * ∑ j : Fin (m i), ENNReal.ofReal (2 * G (X j ω)) := ⟨_, rfl⟩
  obtain ⟨envY, henvY⟩ : ∃ env : Ω → ℝ≥0∞, env = fun ω =>
      (n i : ℝ≥0∞)⁻¹ * ∑ j : Fin (n i), ENNReal.ofReal (2 * G (Y j ω)) := ⟨_, rfl⟩
  obtain ⟨RX, hRX⟩ : ∃ R : Ω → ℝ≥0∞, R = fun ω => ∑ K ∈ Finset.Icc n₀ (m i),
      wX K * permRadAvg (pairDiff 𝓖 P δ) (fun j : Fin (m i) => X j ω) K := ⟨_, rfl⟩
  obtain ⟨RY, hRY⟩ : ∃ R : Ω → ℝ≥0∞, R = fun ω => ∑ K ∈ Finset.Icc n₀ (n i),
      wY K * permRadAvg (pairDiff 𝓖 Q δ) (fun j : Fin (n i) => Y j ω) K := ⟨_, rfl⟩
  have hXn : Measurable fun ω (j : Fin (m i)) => X j ω := measurable_pi_iff.2 fun j => hX j
  have hYn : Measurable fun ω (j : Fin (n i)) => Y j ω := measurable_pi_iff.2 fun j => hY j
  have hRXm' : ∀ K, Measurable fun ω =>
      permRadAvg (pairDiff 𝓖 P δ) (fun j : Fin (m i) => X j ω) K :=
    fun K => Measurable.permRadAvg hcP hmP (Y := fun ω (j : Fin (m i)) => X j ω) hXn K
  have hRYm' : ∀ K, Measurable fun ω =>
      permRadAvg (pairDiff 𝓖 Q δ) (fun j : Fin (n i) => Y j ω) K :=
    fun K => Measurable.permRadAvg hcQ hmQ (Y := fun ω (j : Fin (n i)) => Y j ω) hYn K
  have hRXm : Measurable RX := hRX ▸ Finset.measurable_sum _ fun K _ => (hRXm' K).const_mul _
  have hRYm : Measurable RY := hRY ▸ Finset.measurable_sum _ fun K _ => (hRYm' K).const_mul _
  have henvm : ∀ (Z : ℕ → Ω → 𝒳) (R : Measure 𝒳), (∀ j, Measurable (Z j)) →
      (∀ j, IdentDistrib (Z j) (Z 0) μ μ) → R = μ.map (Z 0) → MemLp G 2 R → ∀ M : ℕ,
      AEMeasurable (fun ω => (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, ENNReal.ofReal (2 * G (Z j ω))) μ := by
    intro Z R hZ hZid hR hG2 M
    have hGm : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) R :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hG2.aestronglyMeasurable.aemeasurable.const_mul 2)
    refine (Finset.aemeasurable_fun_sum _ fun j _ => ?_).const_mul _
    have hm' : AEMeasurable (fun z => ENNReal.ofReal (2 * G z)) (μ.map (Z j)) := by
      rw [(hZid j).map_eq, ← hR]; exact hGm
    exact hm'.comp_aemeasurable (hZ j).aemeasurable
  have henvXm : AEMeasurable envX μ := henvX ▸ henvm X P hX hXid hP hGP (m i)
  have henvYm : AEMeasurable envY μ := henvY ▸ henvm Y Q hY hYid hQ hGQ (n i)
  -- the pointwise bound
  have hbound : ∀ ω, resampleSupMean (pairDiff 𝓕 P δ ∩ pairDiff 𝓕 Q δ)
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i) ≤
      rc * ((n₀ - 1 : ℝ≥0∞) * envX ω) + rc * ((n₀ - 1 : ℝ≥0∞) * envY ω) + (RX ω + RY ω) := by
    intro ω
    refine (resampleSupMean_append_le_weighted _ _ (by omega : 1 ≤ n₀) hmi hni (k i)).trans ?_
    rw [← hrc, ← hwX, ← hwY, henvX, henvY, hRX, hRY]
    refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
    · exact mul_le_mul_right (mul_le_mul_right ((envAvg_mono_set Set.inter_subset_left _).trans
        (envAvg_pairDiff_le hG δ _)) _) _
    · exact mul_le_mul_right (mul_le_mul_right ((envAvg_mono_set Set.inter_subset_right _).trans
        (envAvg_pairDiff_le hG δ _)) _) _
    · refine Finset.sum_le_sum fun K _ => mul_le_mul_right ?_ _
      rw [← permRadAvg_pairDiff_eq hGP hFm hG h𝓖F happrox δ]
      exact permRadAvg_mono_set Set.inter_subset_left _ _
    · refine Finset.sum_le_sum fun K _ => mul_le_mul_right ?_ _
      rw [← permRadAvg_pairDiff_eq hGQ hFm hG h𝓖F happrox δ]
      exact permRadAvg_mono_set Set.inter_subset_right _ _
  -- the integral of the bound
  have hRint : ∀ (Z : ℕ → Ω → 𝒳) (R : Measure 𝒳) (δ₀ : ℝ) (K₀ M : ℕ) (w : ℕ → ℝ≥0∞),
      (∀ j, Measurable (Z j)) → iIndepFun Z μ → (∀ j, IdentDistrib (Z j) (Z 0) μ μ) →
      MemLp G 2 R → δ ≤ δ₀ → K₀ < n₀ →
      (∀ K ≥ K₀, ∫⁻ ω, radSupMean (pairDiff 𝓕 R δ₀) (fun j : Fin K => Z j ω) ∂μ ≤
        ENNReal.ofReal ε') →
      ∑ K ∈ Finset.Icc n₀ M, w K ≤ ENNReal.ofReal Cw →
      ∫⁻ ω, ∑ K ∈ Finset.Icc n₀ M,
        w K * permRadAvg (pairDiff 𝓖 R δ) (fun j : Fin M => Z j ω) K ∂μ ≤
          ENNReal.ofReal (ε * η / 8) := by
    intro Z R δ₀ K₀ M w hZ hZind hZid hG2 hδ₀ hK₀ hrad hw
    have hcR : (pairDiff 𝓖 R δ).Countable := countable_pairDiff h𝓖c δ
    have hmR : ∀ h ∈ pairDiff 𝓖 R δ, Measurable h := by
      rintro _ ⟨f, hf, g, hg, _, rfl⟩
      exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
    have hZn : Measurable fun ω (j : Fin M) => Z j ω := measurable_pi_iff.2 fun j => hZ j
    have hm' : ∀ K, Measurable fun ω => permRadAvg (pairDiff 𝓖 R δ) (fun j : Fin M => Z j ω) K :=
      fun K => Measurable.permRadAvg hcR hmR (Y := fun ω (j : Fin M) => Z j ω) hZn K
    rw [lintegral_finsetSum _ fun K _ => (hm' K).const_mul _]
    calc ∑ K ∈ Finset.Icc n₀ M, ∫⁻ ω, w K *
          permRadAvg (pairDiff 𝓖 R δ) (fun j : Fin M => Z j ω) K ∂μ
        ≤ ∑ K ∈ Finset.Icc n₀ M, w K * ENNReal.ofReal ε' := by
          refine Finset.sum_le_sum fun K hK => ?_
          rw [lintegral_const_mul _ (hm' K)]
          refine mul_le_mul_right ?_ _
          have hK' := Finset.mem_Icc.1 hK
          rw [lintegral_permRadAvg_eq_of_le hZ hZind hZid hcR hmR hK'.2]
          calc ∫⁻ ω, radSupMean (pairDiff 𝓖 R δ) (fun j : Fin K => Z j ω) ∂μ
              = ∫⁻ ω, radSupMean (pairDiff 𝓕 R δ) (fun j : Fin K => Z j ω) ∂μ := by
                simp_rw [radSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
            _ ≤ ∫⁻ ω, radSupMean (pairDiff 𝓕 R δ₀) (fun j : Fin K => Z j ω) ∂μ :=
                lintegral_mono fun ω => radSupMean_mono_class (pairDiff_mono hδ₀) _
            _ ≤ _ := hrad K (by omega)
      _ = (∑ K ∈ Finset.Icc n₀ M, w K) * ENNReal.ofReal ε' := (Finset.sum_mul _ _ _).symm
      _ ≤ ENNReal.ofReal Cw * ENNReal.ofReal ε' := mul_le_mul_left hw _
      _ = ENNReal.ofReal (ε * η / 8) := by
          rw [← ENNReal.ofReal_mul hCw0.le, hε']
          congr 1
          field_simp
  have hRXint : ∫⁻ ω, RX ω ∂μ ≤ ENNReal.ofReal (ε * η / 8) := by
    rw [hRX]
    exact hRint X P δP KP (m i) wX hX hXind hXid hGP (hδ ▸ min_le_left _ _) (by omega) hKP hwXs
  have hRYint : ∫⁻ ω, RY ω ∂μ ≤ ENNReal.ofReal (ε * η / 8) := by
    rw [hRY]
    exact hRint Y Q δQ KQ (n i) wY hY hYind hYid hGQ (hδ ▸ min_le_right _ _) (by omega) hKQ hwYs
  have hEX : ∫⁻ ω, envX ω ∂μ = CP := by
    rw [henvX, lintegral_envelope_eq hX hXid (by rw [← hP]; exact hGP) (by omega : 0 < m i),
      ← hP, ← hCP]
  have hEY : ∫⁻ ω, envY ω ∂μ = CQ := by
    rw [henvY, lintegral_envelope_eq hY hYid (by rw [← hQ]; exact hGQ) (by omega : 0 < n i),
      ← hQ, ← hCQ]
  obtain ⟨F, hF⟩ : ∃ F : Ω → ℝ≥0∞, F = fun ω =>
      rc * ((n₀ - 1 : ℝ≥0∞) * envX ω) + rc * ((n₀ - 1 : ℝ≥0∞) * envY ω) + (RX ω + RY ω) :=
    ⟨_, rfl⟩
  have hFm' : AEMeasurable F μ := by
    rw [hF]
    exact ((henvXm.const_mul _).const_mul _).add ((henvYm.const_mul _).const_mul _) |>.add
      (hRXm.add hRYm).aemeasurable
  have hint : ∫⁻ ω, F ω ∂μ ≤ ENNReal.ofReal ε * ENNReal.ofReal η := by
    have h1 : AEMeasurable (fun ω => rc * ((n₀ - 1 : ℝ≥0∞) * envX ω)) μ :=
      (henvXm.const_mul _).const_mul _
    have h2 : AEMeasurable (fun ω => rc * ((n₀ - 1 : ℝ≥0∞) * envY ω)) μ :=
      (henvYm.const_mul _).const_mul _
    have e1 : ∫⁻ ω, F ω ∂μ = ∫⁻ ω, (rc * ((n₀ - 1 : ℝ≥0∞) * envX ω) +
        rc * ((n₀ - 1 : ℝ≥0∞) * envY ω)) ∂μ + ∫⁻ ω, (RX ω + RY ω) ∂μ := by
      rw [hF]
      exact lintegral_add_left' (h1.add h2) _
    have e2 : ∫⁻ ω, (rc * ((n₀ - 1 : ℝ≥0∞) * envX ω) + rc * ((n₀ - 1 : ℝ≥0∞) * envY ω)) ∂μ =
        ∫⁻ ω, rc * ((n₀ - 1 : ℝ≥0∞) * envX ω) ∂μ +
          ∫⁻ ω, rc * ((n₀ - 1 : ℝ≥0∞) * envY ω) ∂μ := lintegral_add_left' h1 _
    have e3 : ∫⁻ ω, (RX ω + RY ω) ∂μ = ∫⁻ ω, RX ω ∂μ + ∫⁻ ω, RY ω ∂μ :=
      lintegral_add_left' hRXm.aemeasurable _
    have e4 : ∫⁻ ω, rc * ((n₀ - 1 : ℝ≥0∞) * envX ω) ∂μ = rc * ((n₀ - 1 : ℝ≥0∞) * CP) := by
      rw [lintegral_const_mul'' _ (henvXm.const_mul _), lintegral_const_mul'' _ henvXm, hEX]
    have e5 : ∫⁻ ω, rc * ((n₀ - 1 : ℝ≥0∞) * envY ω) ∂μ = rc * ((n₀ - 1 : ℝ≥0∞) * CQ) := by
      rw [lintegral_const_mul'' _ (henvYm.const_mul _), lintegral_const_mul'' _ henvYm, hEY]
    rw [e1, e2, e3, e4, e5]
    calc rc * ((n₀ - 1 : ℝ≥0∞) * CP) + rc * ((n₀ - 1 : ℝ≥0∞) * CQ) +
          (∫⁻ ω, RX ω ∂μ + ∫⁻ ω, RY ω ∂μ)
        = rc * ((n₀ - 1 : ℝ≥0∞) * (CP + CQ)) + (∫⁻ ω, RX ω ∂μ + ∫⁻ ω, RY ω ∂μ) := by ring
      _ ≤ ENNReal.ofReal (ε * η / 2) +
          (ENNReal.ofReal (ε * η / 8) + ENNReal.ofReal (ε * η / 8)) :=
          add_le_add hEi (add_le_add hRXint hRYint)
      _ = ENNReal.ofReal (3 * (ε * η) / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_mul hε.le]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hε hη])
  -- Markov's inequality
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hFm' (ENNReal.ofReal ε)
  have hsub : {ω | ENNReal.ofReal ε < resampleSupMean (pairDiff 𝓕 P δ ∩ pairDiff 𝓕 Q δ)
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)} ⊆
      {ω | ENNReal.ofReal ε ≤ F ω} := fun ω hω => by
    rw [hF]
    exact (le_of_lt hω).trans (hbound ω)
  refine (measure_mono hsub).trans ?_
  have h0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 (hmarkov.trans hint)

end InProbability

/-! ### Almost sure equicontinuity -/

section AlmostSure

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Subsample Rademacher averages almost surely** (the reverse martingale step of the proof
of Theorem 3.7.3, pp. 497–498, display (3.7.5), isolated from `exists_ae_limsup_bootSupMean_le`
so that it applies to each sample of a pooled sample). Under the Rademacher equicontinuity
hypothesis `hrad`, for every `ε > 0` there are `δ > 0` and `n₁ ≥ 1` such that almost surely,
for all large `n`, `max_{n₁ ≤ K ≤ n} permRadAvg 𝓕_δ (X₀, …, X_{n−1}) K ≤ 5 ε`, where
`𝓕_δ = pairDiff 𝓕 P δ`, and the envelope term `ℙₙ‖δₓ‖_{𝓕_δ}` is eventually bounded by a
finite constant (strong law of large numbers). The proof is that of
`exists_ae_limsup_bootSupMean_le` (Hewitt–Savage and Corollary 2.9.9, p. 274); the constant `5`
is the library's own.

Implementation note: the proof duplicates, nearly verbatim, the first part of the proof of
`exists_ae_limsup_bootSupMean_le` (`Bootstrap/AlmostSure.lean`). Refactoring that theorem to
use this lemma is deferred (it needs an edit outside this file). -/
theorem exists_ae_eventually_iSup_permRadAvg_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hpm : IsPointwiseMeasurable 𝓕) (hG2 : MemLp G 2 (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hrad : ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      (⨆ K ∈ Finset.Icc n₁ n, permRadAvg (pairDiff 𝓕 (μ.map (X 0)) δ)
        (fun i : Fin n => X i ω) K ≤ ENNReal.ofReal (5 * ε)) ∧
      envAvg (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin n => X i ω) ≤ C := by
  obtain ⟨hFm, 𝓖, h𝓖F, h𝓖c, happrox⟩ := hpm
  obtain ⟨P, hP⟩ : ∃ P, P = μ.map (X 0) := ⟨_, rfl⟩
  have hG1 : Integrable G (μ.map (X 0)) := hG2.integrable one_le_two
  rw [← hP] at hG2 hrad ⊢
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  obtain ⟨δ, hδ, K₀, hK₀⟩ := hrad ε hε
  refine ⟨δ, hδ, ?_⟩
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  have hc : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, _, rfl⟩
    exact (hFm f (h𝓖F hf)).sub (hFm g (h𝓖F hg))
  -- a measurable envelope of `𝓗`
  set Fe : 𝒳 → ℝ≥0∞ := fun y => supAbs 𝓗 fun h => h y with hFe
  have hFem : Measurable Fe := by
    show Measurable fun y => ⨆ h ∈ 𝓗, ENNReal.ofReal |h y|
    exact Measurable.biSup _ hc fun h hh =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hm h hh))
  have hFe_env : ∀ h ∈ 𝓗, ∀ y, ENNReal.ofReal |h y| ≤ Fe y := fun h hh y =>
    le_iSup₂ (f := fun h (_ : h ∈ 𝓗) => ENNReal.ofReal |h y|) h hh
  have hFe_le : ∀ y, Fe y ≤ ENNReal.ofReal |2 * G y| := fun y => iSup₂_le fun h hh => by
    obtain ⟨f, hf, g, hg, _, rfl⟩ := hh
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hG f (h𝓖F hf) y
    have h2 := hG g (h𝓖F hg) y
    calc |(f - g) y| ≤ |f y| + |g y| := abs_sub _ _
      _ ≤ 2 * G y := by linarith
      _ ≤ |2 * G y| := le_abs_self _
  have hFe_ne : ∀ y, Fe y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFe_le y)
  set F : 𝒳 → ℝ := fun y => (Fe y).toReal with hFdef
  have hFm' : Measurable F := hFem.ennreal_toReal
  have hFenv : ∀ h ∈ 𝓗, ∀ y, |h y| ≤ F y := fun h hh y =>
    (ENNReal.ofReal_le_iff_le_toReal (hFe_ne y)).1 (hFe_env h hh y)
  have hofF : ∀ y, ENNReal.ofReal (F y) = Fe y := fun y => ENNReal.ofReal_toReal (hFe_ne y)
  have hFle : ∀ y, F y ≤ |2 * G y| := fun y =>
    ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (hFe_le y)
  have hZint : Integrable (fun ω => F (X 0 ω)) μ :=
    ((hG1.comp_measurable (hX 0)).const_mul 2).abs.mono' (hFm'.comp (hX 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hFle (X 0 ω))
  have hF2 : ∫⁻ ω, ENNReal.ofReal (F (X 0 ω)) ^ 2 ∂μ < ⊤ := by
    have hsq := (hG2.const_mul 2).integrable_sq
    have h1 : ∫⁻ z, ENNReal.ofReal (F z) ^ 2 ∂P < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hsq.lintegral_lt_top
      rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      calc F z ^ 2 ≤ |2 * G z| ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hFle z) 2
        _ = (2 * G z) ^ 2 := sq_abs _
    rw [hP, lintegral_map (f := fun z => ENNReal.ofReal (F z) ^ 2)
      ((ENNReal.measurable_ofReal.comp hFm').pow_const 2) (hX 0)] at h1
    exact h1
  have hEFe : ∀ i, ∫⁻ ω, Fe (X i ω) ∂μ < ⊤ := fun i => by
    have h0 : ∫⁻ ω, Fe (X 0 ω) ∂μ < ⊤ := by
      simpa only [hofF] using hZint.lintegral_lt_top
    exact (((hid i).comp hFem).lintegral_eq).trans_lt h0
  -- the Rademacher averages `U_K` of the first `K` observations
  have hfinU : ∀ (k : ℕ) (y : Fin k → 𝒳), radSup 𝓗 y ≠ ⊤ := fun k y =>
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => hFe_ne _)
      ((radSup_eq_radSupMean 𝓗 y).trans_le (radSupMean_le_sum 𝓗 hFe_env y))
  set U : ℕ → Ω → ℝ≥0∞ := fun K ω => radSup 𝓗 (fun i : Fin K => X i ω) with hU
  have hUm : ∀ K, Measurable (U K) := fun K => measurable_radSup hc hm hX K
  have hEU_ne : ∀ K, ∫⁻ ω, U K ω ∂μ ≠ ⊤ := fun K => by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω =>
      (radSup_eq_radSupMean 𝓗 _).trans_le (radSupMean_le_sum 𝓗 hFe_env _))
    rw [lintegral_finsetSum (f := fun (i : Fin K) ω => Fe (X i ω)) _
      fun i _ => hFem.comp (hX i)]
    exact ENNReal.sum_ne_top.2 fun i _ => (hEFe i).ne
  have hEU_K₀ : ∀ K ≥ K₀, ∫⁻ ω, U K ω ∂μ ≤ ENNReal.ofReal ε := fun K hK => by
    calc ∫⁻ ω, U K ω ∂μ
        = ∫⁻ ω, radSupMean (pairDiff 𝓕 P δ) (fun i : Fin K => X i ω) ∂μ :=
          lintegral_congr fun ω => by
            rw [radSupMean_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
            exact radSup_eq_radSupMean _ _
      _ ≤ _ := hK₀ K hK
  have hM : (⨆ K, ∫⁻ ω, U K ω ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ε + ∑ K ∈ Finset.range K₀, ∫⁻ ω, U K ω ∂μ)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.2 fun K _ => hEU_ne K⟩)
      (iSup_le fun K => ?_)
    by_cases hK : K₀ ≤ K
    · exact (hEU_K₀ K hK).trans le_self_add
    · exact (Finset.single_le_sum (f := fun K => ∫⁻ ω, U K ω ∂μ) (fun _ _ => bot_le)
        (Finset.mem_range.2 (not_le.1 hK))).trans le_add_self
  have hsup : ∫⁻ ω, ⨆ K, U K ω ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_iSup_radSup_le hX hind hid hc hm hFm' hFenv)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hM,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF2.ne)⟩
  -- the tail suprema `V n₀ = sup_{K ≥ n₀} U_K`
  set V : ℕ → Ω → ℝ≥0∞ := fun n₀ ω => ⨆ K ≥ n₀, U K ω with hV
  have hVm : ∀ n₀, Measurable (V n₀) := fun n₀ =>
    Measurable.iSup fun K => Measurable.iSup fun _ => hUm K
  have hVanti : Antitone V := fun a b hab ω =>
    iSup₂_mono' fun K hK => ⟨K, hab.trans hK, le_rfl⟩
  have hV0 : ∫⁻ ω, V 0 ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top hsup
    (lintegral_mono fun ω => iSup₂_le fun K _ => le_iSup (fun K => U K ω) K)
  have hlimsupU : ∫⁻ ω, ⨅ n₀, V n₀ ω ∂μ ≤ 3 * ENNReal.ofReal ε := by
    have hae := ae_limsup_radSup_le hX hind hid hc hm hFm' hFenv hF2
    have hL : limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop ≤ ENNReal.ofReal ε :=
      limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨K₀, hEU_K₀⟩)
    calc ∫⁻ ω, ⨅ n₀, V n₀ ω ∂μ = ∫⁻ ω, limsup (fun K => U K ω) atTop ∂μ :=
          lintegral_congr fun ω => by rw [limsup_eq_iInf_iSup_of_nat]
      _ ≤ ∫⁻ ω, 3 * limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop ∂μ := lintegral_mono_ae hae
      _ = 3 * limsup (fun K => ∫⁻ ω, U K ω ∂μ) atTop := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ 3 * ENNReal.ofReal ε := by gcongr
  have hinf : ⨅ n₀, ∫⁻ ω, V n₀ ω ∂μ < ENNReal.ofReal (4 * ε) := by
    rw [← lintegral_iInf hVm hVanti hV0]
    refine hlimsupU.trans_lt ?_
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨n₀, hn₀⟩ := iInf_lt_iff.1 hinf
  have hVn₁ : ∫⁻ ω, V (n₀ + 1) ω ∂μ ≤ ENNReal.ofReal (4 * ε) :=
    (lintegral_mono (hVanti (Nat.le_succ n₀))).trans hn₀.le
  have hVn₁ne : ∫⁻ ω, V (n₀ + 1) ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVn₁
  -- the real-valued versions for conditional expectations
  set W : Ω → ℝ := fun ω => (V (n₀ + 1) ω).toReal with hW
  have hWint : Integrable W μ :=
    integrable_toReal_of_lintegral_ne_top (hVm (n₀ + 1)).aemeasurable hVn₁ne
  have hVfin : ∀ᵐ ω ∂μ, V (n₀ + 1) ω < ⊤ := ae_lt_top (hVm (n₀ + 1)) hVn₁ne
  have hWmean : ENNReal.ofReal (∫ ω, W ω ∂μ) = ∫⁻ ω, V (n₀ + 1) ω ∂μ := by
    show ENNReal.ofReal (∫ ω, (V (n₀ + 1) ω).toReal ∂μ) = _
    rw [integral_toReal (hVm (n₀ + 1)).aemeasurable hVfin, ENNReal.ofReal_toReal hVn₁ne]
  have huint : ∀ K, Integrable (fun ω => (U K ω).toReal) μ := fun K =>
    integrable_toReal_of_lintegral_ne_top (hUm K).aemeasurable (hEU_ne K)
  have hule : ∀ K, n₀ + 1 ≤ K → (fun ω => (U K ω).toReal) ≤ᵐ[μ] W := fun K hK => by
    filter_upwards [hVfin] with ω hω
    exact ENNReal.toReal_mono hω.ne (le_iSup₂ (f := fun K (_ : K ≥ n₀ + 1) => U K ω) K hK)
  have hφm : ∀ K, Measurable fun y : Fin K → 𝒳 => (radSup 𝓗 y).toReal := fun K => by
    simp only [radSup_eq_radSupMean]
    exact (measurable_radSupMean hc hm K).ennreal_toReal
  -- subsample averages are conditional expectations given the symmetric σ-field
  have hA : ∀ᵐ ω ∂μ, ∀ n K, n₀ + 1 ≤ K → K ≤ n →
      permRadAvg 𝓗 (fun i : Fin n => X i ω) K ≤ ENNReal.ofReal (μ[W | symmSigma X n] ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun K => ?_
    by_cases hK : n₀ + 1 ≤ K ∧ K ≤ n
    · have h12 := (condExp_symmSigma_ae_eq_average hX hind hid hK.2 (hφm K)
        (huint K)).symm.trans_le (condExp_mono (m := symmSigma X n) (huint K) hWint
          (hule K hK.1))
      filter_upwards [h12] with ω h _ _
      rw [permRadAvg_eq_ofReal 𝓗 hK.2 _ fun σ => hfinU _ _]
      exact ENNReal.ofReal_le_ofReal h
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hK
  have hB := tendsto_ae_condExp_symmSigma hX hind hid hWint
  have hC := strong_law_ae_real (fun i ω => F (X i ω)) hZint
    (fun i j hij => (hind.comp (fun _ => F) (fun _ => hFm')).indepFun hij)
    (fun i => (hid i).comp hFm')
  refine ⟨n₀ + 1, by omega, ENNReal.ofReal (∫ ω, F (X 0 ω) ∂μ + 1), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hA, hB, hC] with ω hAω hBω hCω
  have henv : ∀ n, envAvg (pairDiff 𝓕 P δ) (fun i : Fin n => X i ω) =
      ENNReal.ofReal ((∑ i ∈ Finset.range n, F (X i ω)) / n) := fun n => by
    refine Eq.trans ?_ (inv_mul_sum_eq_ofReal (fun i => Fe (X i ω)) (fun i => hFe_ne _) n)
    rw [envAvg_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact supAbs_pairDiff_eq hG2 hFm hG h𝓖F happrox δ (fun _ : Fin 1 => (1 : ℝ))
      (fun _ => X i ω) fun h => by simp
  have hlt : ENNReal.ofReal (∫ ω, W ω ∂μ) < ENNReal.ofReal (5 * ε) := by
    rw [hWmean]
    exact hVn₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  filter_upwards [(ENNReal.tendsto_ofReal hBω).eventually (gt_mem_nhds hlt),
    hCω.eventually (gt_mem_nhds (lt_add_one _))] with n hn hn'
  refine ⟨iSup₂_le fun K hK => ?_, ?_⟩
  · have hK' := Finset.mem_Icc.1 hK
    rw [permRadAvg_pairDiff_eq hG2 hFm hG h𝓖F happrox δ]
    exact (hAω n K hK'.1 hK'.2).trans hn.le
  · rw [henv]
    exact ENNReal.ofReal_le_ofReal hn'.le

end AlmostSure

/-! ### The two-sample bootstrap almost surely -/

section PoolAlmostSure

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Asymptotic equicontinuity of the two-sample bootstrap almost surely** (the oscillation step
of the proof of Theorem 3.8.7 of van der Vaart and Wellner (2023), p. 511, which the book takes
from its Corollary 2.9.8 (sic; Lemma 2.9.8 / Corollary 2.9.9 in the 2023 numbering); here by the
library's route). Under the hypotheses of
`exists_eventually_measure_resampleSupMean_append_le`, for every `ε > 0` there is `δ > 0` such
that almost surely `limsup E_J ‖√k(ℙ̂_{k,N} − ℍ_N)‖_{𝓕_δ} ≤ (1 + 40 (3 (1/c + 1))^{1/4}) ε`
along the filter, `𝓕_δ` as there. The almost sure step is applied to each sample separately
(`exists_ae_eventually_iSup_permRadAvg_le`); the constants are the library's own. -/
theorem exists_ae_limsup_resampleSupMean_append_le (hX : ∀ i, Measurable (X i))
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
    (hn : Tendsto n l atTop) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᵐ ω ∂μ, limsup (fun i => resampleSupMean
      (pairDiff 𝓕 (μ.map (X 0)) δ ∩ pairDiff 𝓕 (μ.map (Y 0)) δ)
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) l ≤
        ENNReal.ofReal ((1 + 40 * √√(3 * (1 / c + 1))) * ε) := by
  obtain ⟨δP, hδP, nP, hnP, CX, hCX, haeX⟩ :=
    exists_ae_eventually_iSup_permRadAvg_le hX hXind hXid hpm hGP hG hradP hε
  obtain ⟨δQ, hδQ, nQ, hnQ, CY, hCY, haeY⟩ :=
    exists_ae_eventually_iSup_permRadAvg_le hY hYind hYid hpm hGQ hG hradQ hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δP δQ := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = max nP nQ := ⟨_, rfl⟩
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = 4 * √√(3 * (1 / c + 1)) := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := by rw [hCw]; positivity
  refine ⟨δ, by rw [hδ]; exact lt_min hδP hδQ, ?_⟩
  have hkR : Tendsto (fun i => (k i : ℝ)) l atTop := by
    have h1 : Tendsto (fun i => c * (m i : ℝ)) l atTop :=
      (tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hc
    refine tendsto_atTop_mono' l ?_ h1
    filter_upwards [hkc] with i hi
    have : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
    nlinarith
  have hk : Tendsto k l atTop := tendsto_natCast_atTop_iff.1 hkR
  have hN : Tendsto (fun i => m i + n i) l atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right _ _) hm
  have hlimE : Tendsto (fun i => resampleConst (k i) (m i + n i) *
      ((n₀ - 1 : ℝ≥0∞) * (CX + CY))) l (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := (n₀ - 1 : ℝ≥0∞) * (CX + CY))
      (tendsto_resampleConst hk hN) (Or.inr (ENNReal.mul_ne_top
        (ENNReal.sub_ne_top (ENNReal.natCast_ne_top n₀)) (ENNReal.add_ne_top.2 ⟨hCX, hCY⟩)))
    simpa using this
  filter_upwards [haeX, haeY] with ω hXω hYω
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hm.eventually hXω, hn.eventually hYω, hm.eventually_ge_atTop n₀,
    hn.eventually_ge_atTop n₀, hkc, hk.eventually_gt_atTop 0,
    hlimE.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hXi hYi hmi hni hki hk0 hEi
  have h1 : 1 ≤ n₀ := by omega
  have hwX := sum_resampleBlockWeight_le_of_le (Fin.castAdd_injective (m i) (n i))
    (Nat.le_add_right _ _) (by omega) hk0 h1 hc (by push_cast; linarith)
  have hwY := sum_resampleBlockWeight_le_of_le (Fin.natAdd_injective (n i) (m i))
    (Nat.le_add_left _ _) (by omega) hk0 h1 hc (by push_cast; linarith)
  rw [← hCw] at hwX hwY
  have hsubP : pairDiff 𝓕 (μ.map (X 0)) δ ∩ pairDiff 𝓕 (μ.map (Y 0)) δ ⊆
      pairDiff 𝓕 (μ.map (X 0)) δP :=
    Set.inter_subset_left.trans (pairDiff_mono (hδ.trans_le (min_le_left _ _)))
  have hsubQ : pairDiff 𝓕 (μ.map (X 0)) δ ∩ pairDiff 𝓕 (μ.map (Y 0)) δ ⊆
      pairDiff 𝓕 (μ.map (Y 0)) δQ :=
    Set.inter_subset_right.trans (pairDiff_mono (hδ.trans_le (min_le_right _ _)))
  calc _ ≤ _ := resampleSupMean_append_le_weighted _ _ h1 hmi hni (k i)
    _ ≤ resampleConst (k i) (m i + n i) * ((n₀ - 1 : ℝ≥0∞) * CX) +
          resampleConst (k i) (m i + n i) * ((n₀ - 1 : ℝ≥0∞) * CY) +
          (ENNReal.ofReal Cw * ENNReal.ofReal (5 * ε) +
            ENNReal.ofReal Cw * ENNReal.ofReal (5 * ε)) := by
        refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
        · exact mul_le_mul_right (mul_le_mul_right
            ((envAvg_mono_set hsubP _).trans hXi.2) _) _
        · exact mul_le_mul_right (mul_le_mul_right
            ((envAvg_mono_set hsubQ _).trans hYi.2) _) _
        · refine (Finset.sum_le_sum fun K hK => mul_le_mul_right
            ((permRadAvg_mono_set hsubP _ _).trans ((le_iSup₂_of_le K ?_ le_rfl).trans hXi.1))
            _).trans ?_
          · have hK' := Finset.mem_Icc.1 hK
            exact Finset.mem_Icc.2 ⟨le_trans ((le_max_left nP nQ).trans_eq hn₀.symm) hK'.1, hK'.2⟩
          · rw [← Finset.sum_mul]
            exact mul_le_mul_left hwX _
        · refine (Finset.sum_le_sum fun K hK => mul_le_mul_right
            ((permRadAvg_mono_set hsubQ _ _).trans ((le_iSup₂_of_le K ?_ le_rfl).trans hYi.1))
            _).trans ?_
          · have hK' := Finset.mem_Icc.1 hK
            exact Finset.mem_Icc.2 ⟨le_trans ((le_max_right nP nQ).trans_eq hn₀.symm) hK'.1, hK'.2⟩
          · rw [← Finset.sum_mul]
            exact mul_le_mul_left hwY _
    _ ≤ ENNReal.ofReal ε + (ENNReal.ofReal Cw * ENNReal.ofReal (5 * ε) +
          ENNReal.ofReal Cw * ENNReal.ofReal (5 * ε)) := by
        refine add_le_add ?_ le_rfl
        rw [← mul_add, ← mul_add]
        exact hEi
    _ = ENNReal.ofReal ((1 + 40 * √√(3 * (1 / c + 1))) * ε) := by
        rw [← ENNReal.ofReal_mul hCw0, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add hε.le (by positivity)]
        congr 1
        rw [hCw]
        ring

/-- **Conditional asymptotic equicontinuity of the two-sample bootstrap almost surely**: the
hypothesis `hosc` of `ae_tendsto_dBL_poolBootLawLInf` (Theorem 3.8.7), proved under the
hypotheses of `exists_eventually_measure_lintegral_osc_poolBootLawLInf_le`. -/
theorem ae_limsup_lintegral_osc_poolBootLawLInf_le (hX : ∀ i, Measurable (X i))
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
    (hn : Tendsto n l atTop) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ δ > 0, limsup (fun i => ∫⁻ z,
      ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(poolBootLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i))) l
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
    lintegral_osc_poolBootLawLInf_le hG hρ _ _)).trans ((hω j).trans
      (ENNReal.ofReal_le_ofReal ?_))
  rw [← hB]
  have := (lt_div_iff₀ hB0).1 hj
  linarith [mul_comm B (1 / ((j : ℝ) + 1))]

end PoolAlmostSure

/-! ### Theorem 3.8.6 -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Conditional asymptotic equicontinuity of the two-sample bootstrap in probability**: the
hypothesis `hosc` of `condWeakConvOuterProb_poolBootLawLInf`, proved (the step of the proof of
Theorem 3.8.6 of van der Vaart and Wellner (2023), p. 511, that the book derives from
Poissonization, Lemma 3.7.6, and the multiplier theorem 2.9.2). Under the hypotheses of
`exists_eventually_measure_resampleSupMean_append_le`, for any `ρ` on `𝓕` dominating both the
`L₂(P)` and the `L₂(Q)` distance (for instance their maximum), for all `ε, η > 0` there is
`δ > 0` with, eventually, `P*(∫_* min(2, osc_δ) dL(√k(ℙ̂_{k,N} − ℍ_N) | X, Y) > ε) ≤ η`. -/
theorem exists_eventually_measure_lintegral_osc_poolBootLawLInf_le (hX : ∀ i, Measurable (X i))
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
    (hn : Tendsto n l atTop) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ᶠ i in l,
      μ {ω | ENNReal.ofReal ε < ∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ δ z)) ∂(poolBootLawLInf hG
        (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i))} ≤
          ENNReal.ofReal η := by
  intro ε hε η hη
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_measure_resampleSupMean_append_le hX hXind hXid hY
    hYind hYid hpm hGP hGQ hG hradP hradQ hm hn hc hkc hε hη
  have hρ : ∀ s t : 𝓕, ρ s t < δ →
      ((s : 𝒳 → ℝ) - t) ∈ pairDiff 𝓕 (μ.map (X 0)) δ ∩ pairDiff 𝓕 (μ.map (Y 0)) δ :=
    fun s t hst => ⟨sub_mem_pairDiff_of_l2Dist_le hpm.1 hGP hG hρP s t hst,
      sub_mem_pairDiff_of_l2Dist_le hpm.1 hGQ hG hρQ s t hst⟩
  refine ⟨δ, hδ, hev.mono fun i hi => (measure_mono fun ω hω => ?_).trans hi⟩
  exact lt_of_lt_of_le hω (lintegral_osc_poolBootLawLInf_le hG hρ _ _)

/-- **Theorem 3.8.6 (the two-sample bootstrap in probability)** (van der Vaart and Wellner
(2023), p. 511, first clause): the reduction `condWeakConvOuterProb_poolBootLawLInf` with its
equicontinuity hypothesis discharged
(`exists_eventually_measure_lintegral_osc_poolBootLawLInf_le`). Let `X₀, X₁, …` be i.i.d. with
law `P` and `Y₀, Y₁, …` i.i.d. with law `Q` on one probability space, `𝓕` pointwise measurable
(Example 2.3.4, p. 174) with an envelope `G ∈ L₂(P) ∩ L₂(Q)` satisfying the Rademacher
equicontinuity in mean for `P` and for `Q` (`hradP`, `hradQ`; consequences of the Donsker
property, see `condWeakConvOuterProb_poolBootLawLInf_of_donsker`), and let `m, n → ∞` along a
countably generated filter with `m/N → r ∈ [0, 1]` and resample size `k ≥ c N`, `c > 0`. Let
`ν` be a Borel law on `ℓ^∞(𝓕)` with the marginals of the `H`-Brownian bridge,
`H = r P + (1 − r) Q` (`hνm`), almost all of whose paths are uniformly `ρ`-continuous, for a
`ρ` dominating the `L₂(P)` and `L₂(Q)` distances with finite nets in `D` at every radius. Then
the conditional law of `√k(ℙ̂_{k,N} − ℍ_N)` given the pooled sample converges to `ν` in outer
probability (`CondWeakConvOuterProb`, §1.13, p. 76).

Relative to the book: `λ = r ∈ [0, 1]` (the book: `λ ∈ (0, 1)`); any resample size
`k ≥ c(m + n)` (the book: `k = m`); no independence between the two samples is used. Pointwise
measurability and an `L₂` envelope are assumed in addition (the book: Donsker for `P` and `Q`,
with outer expectations), and the continuity semimetric `ρ` must dominate the `L₂(P)` and
`L₂(Q)` distances (the book uses `ρ_H`). The second clause of the book's theorem (asymptotic
measurability jointly in data and weights) is not formalized. The proof follows the library's
route (a finite-sample multiplier inequality given the data,
`resampleSupMean_append_le_weighted`), not the book's Poissonization. -/
theorem condWeakConvOuterProb_poolBootLawLInf_of_rad (hX : ∀ i, Measurable (X i))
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
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) l ν :=
  condWeakConvOuterProb_poolBootLawLInf hX hXind hXid hY hYind hYid hG hm hn hr hc hkc
    (D := D) (fun f _ => hpm.1 _ f.2)
    (fun f _ => (memLp_comp_of_envelope (hX 0) hGP (hpm.1 _ f.2) (hG _ f.2)).1)
    (fun f _ => (memLp_comp_of_envelope (hY 0) hGQ (hpm.1 _ f.2) (hG _ f.2)).1) hnet hνc hνm
    (exists_eventually_measure_lintegral_osc_poolBootLawLInf_le hX hXind hXid hY hYind hYid hpm
      hGP hGQ hG hradP hradQ hm hn hc hkc hρP hρQ)

/-- **Theorem 3.8.6 for Donsker classes** (van der Vaart and Wellner (2023), p. 511, first
clause): `condWeakConvOuterProb_poolBootLawLInf_of_rad` with the Rademacher hypotheses derived
from the library's form of the Donsker property of `𝓕` under `P` and under `Q` (asymptotic
`L₂`-equicontinuity of the empirical process in probability, `haecP`, `haecQ`) by
`exists_lintegral_radSupMean_pairDiff_le_of_donsker`. The class hypotheses are the book's
(`𝓕` Donsker for `P` and `Q`) in the library's form, plus pointwise measurability and an
envelope in `L₂(P) ∩ L₂(Q)`; see `condWeakConvOuterProb_poolBootLawLInf_of_rad` for the
generalizations (`λ ∈ [0, 1]`, resample size, dependence between the samples). -/
theorem condWeakConvOuterProb_poolBootLawLInf_of_donsker (hX : ∀ i, Measurable (X i))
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
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) l ν :=
  condWeakConvOuterProb_poolBootLawLInf_of_rad hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hXind hXid hpm hGP hG haecP)
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hY hYind hYid hpm hGQ hG haecQ)
    hm hn hr hc hkc hρP hρQ hnet hνc hνm

/-- **Theorem 3.8.7 (the two-sample bootstrap almost surely)** (van der Vaart and Wellner
(2023), p. 511, first clause, in the library's almost sure form: the set of sample sequences on
which `d_BL` fails to converge is `μ`-null, without measurability of `ω ↦ d_BL(…)`): the
reduction `ae_tendsto_dBL_poolBootLawLInf` with its equicontinuity hypothesis discharged
(`ae_limsup_lintegral_osc_poolBootLawLInf_le`). The hypotheses are those of
`condWeakConvOuterProb_poolBootLawLInf_of_rad`, with the net set `D` countable. The envelope
`G ∈ L₂(P) ∩ L₂(Q)` is the book's own hypothesis of Theorem 3.8.7 (an envelope `F` with
`P*F² < ∞` and `Q*F² < ∞`, p. 511), not a deviation. -/
theorem ae_tendsto_dBL_poolBootLawLInf_of_rad (hX : ∀ i, Measurable (X i))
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
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕} (hD : D.Countable)
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) ν) l
        (𝓝 0) :=
  ae_tendsto_dBL_poolBootLawLInf hX hXind hXid hY hYind hYid hG hm hn hr hc hkc hD
    (fun f _ => hpm.1 _ f.2)
    (fun f _ => (memLp_comp_of_envelope (hX 0) hGP (hpm.1 _ f.2) (hG _ f.2)).1)
    (fun f _ => (memLp_comp_of_envelope (hY 0) hGQ (hpm.1 _ f.2) (hG _ f.2)).1) hnet hνc hνm
    (ae_limsup_lintegral_osc_poolBootLawLInf_le hX hXind hXid hY hYind hYid hpm hGP hGQ hG
      hradP hradQ hm hn hc hkc hρP hρQ)

/-- **Theorem 3.8.7 for Donsker classes** (van der Vaart and Wellner (2023), p. 511, first
clause, in the library's almost sure form): `ae_tendsto_dBL_poolBootLawLInf_of_rad` with the
Rademacher hypotheses derived from the library's form of the Donsker property under `P` and
under `Q` (`exists_lintegral_radSupMean_pairDiff_le_of_donsker`). -/
theorem ae_tendsto_dBL_poolBootLawLInf_of_donsker (hX : ∀ i, Measurable (X i))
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
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕} (hD : D.Countable)
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) ν) l
        (𝓝 0) :=
  ae_tendsto_dBL_poolBootLawLInf_of_rad hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hXind hXid hpm hGP hG haecP)
    (exists_lintegral_radSupMean_pairDiff_le_of_donsker hY hYind hYid hpm hGQ hG haecQ)
    hm hn hr hc hkc hρP hρQ hD hnet hνc hνm

/-- **Theorem 3.8.6 for VC-subgraph classes**: `condWeakConvOuterProb_poolBootLawLInf_of_rad`
with the Rademacher hypotheses discharged by `exists_lintegral_radSupMean_pairDiff_le_of_vc`,
for a pointwise measurable class whose subgraphs form a VC class, with a measurable envelope
`G ∈ L₂(P) ∩ L₂(Q)` (such classes are Donsker under every `P` with `P G² < ∞`, Theorems 2.6.7,
p. 206, and 2.5.2, p. 192). This shows that the hypotheses of the theorem are satisfiable by
the usual examples (e.g. Example 3.8.4, p. 509, with a bounded envelope). -/
theorem condWeakConvOuterProb_poolBootLawLInf_of_vc (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hVC : IsVCClass (subgraph '' 𝓕)) (hGm : Measurable G)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕}
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) l ν :=
  condWeakConvOuterProb_poolBootLawLInf_of_rad hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    (exists_lintegral_radSupMean_pairDiff_le_of_vc hX hXind hXid hpm hVC hGm hG hGP)
    (exists_lintegral_radSupMean_pairDiff_le_of_vc hY hYind hYid hpm hVC hGm hG hGQ)
    hm hn hr hc hkc hρP hρQ hnet hνc hνm

/-- **Theorem 3.8.7 for VC-subgraph classes**: `ae_tendsto_dBL_poolBootLawLInf_of_rad` with the
Rademacher hypotheses discharged by `exists_lintegral_radSupMean_pairDiff_le_of_vc` (see
`condWeakConvOuterProb_poolBootLawLInf_of_vc`). -/
theorem ae_tendsto_dBL_poolBootLawLInf_of_vc (hX : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hY : ∀ i, Measurable (Y i)) (hYind : iIndepFun Y μ)
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpm : IsPointwiseMeasurable 𝓕)
    (hVC : IsVCClass (subgraph '' 𝓕)) (hGm : Measurable G)
    (hGP : MemLp G 2 (μ.map (X 0))) (hGQ : MemLp G 2 (μ.map (Y 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {m n k : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {c : ℝ} (hc : 0 < c)
    (hkc : ∀ᶠ i in l, c * ((m i : ℝ) + n i) ≤ k i) {ρ : 𝓕 → 𝓕 → ℝ}
    (hρP : ∀ s t, l2Dist (μ.map (X 0)) 𝓕 s t ≤ ρ s t)
    (hρQ : ∀ s t, l2Dist (μ.map (Y 0)) 𝓕 s t ≤ ρ s t) {D : Set 𝓕} (hD : D.Countable)
    (hnet : ∀ δ > 0, ∃ d, ∃ φ : Fin d → 𝓕, (∀ j, φ j ∈ D) ∧ ∀ t, ∃ j, ρ t (φ j) < δ)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνc : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, ρ s t < δ → |z s - z t| ≤ ε)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (covMatrix (twoSampleMix r (μ.map (X 0)) (μ.map (Y 0)))
        fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (poolBootLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω)) (k i)) ν) l
        (𝓝 0) :=
  ae_tendsto_dBL_poolBootLawLInf_of_rad hX hXind hXid hY hYind hYid hpm hGP hGQ hG
    (exists_lintegral_radSupMean_pairDiff_le_of_vc hX hXind hXid hpm hVC hGm hG hGP)
    (exists_lintegral_radSupMean_pairDiff_le_of_vc hY hYind hYid hpm hVC hGm hG hGQ)
    hm hn hr hc hkc hρP hρQ hD hnet hνc hνm

end Main

end EmpiricalProcess
