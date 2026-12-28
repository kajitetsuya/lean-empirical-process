/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.PermutationIndependence
import EmpiricalProcess.Bootstrap.Inequality
import EmpiricalProcess.Probability.LindebergFeller
import EmpiricalProcess.Weak.ConditionalWeakConvergence

/-!
# The deficient two-sample bootstrap (Problem 3.8.4 is false as stated)

van der Vaart and Wellner (2023), §3.8, Problem 3.8.4 (p. 512). Let `X₁, …, X_m` and
`Y₁, …, Y_n` be independent samples from `P` and `Q`, with empirical measures `ℙ_m`, `ℚ_n`,
`N = m + n`. The *deficient* two-sample bootstrap resamples the two samples separately: `ℙ̂_m`
and `ℚ̂_n` are the empirical measures of independent samples of sizes `m` and `n` from `ℙ_m`
and from `ℚ_n`, and `D̂_{m,n} = √(mn/N) ‖ℙ̂_m − ℚ̂_n‖_𝓕`. The problem asserts that if `𝓕` is
`P`-Donsker then, under the null hypothesis `P = Q`, `D̂_{m,n}` converges in distribution to
`‖𝔾_P‖_𝓕` conditionally on the original observations (in probability or almost surely).

This is false. Given the data, `ℙ̂_m − ℚ̂_n` is centered at `ℙ_m − ℚ_n`, not at `0`, so `D̂_{m,n}`
is approximately `‖√(n/N) 𝔾₁ − √(m/N) 𝔾₂ + 𝔻_{m,n}‖_𝓕` for independent bridges `𝔾₁`, `𝔾₂` and
the observed two-sample process `𝔻_{m,n} = √(mn/N)(ℙ_m − ℚ_n)`, which is random and does not
vanish. This file gives a formal counterexample for the Donsker class `𝓕 = {f}` (a single
square-integrable function with positive variance, for which `‖·‖_𝓕 = |·|` and `‖𝔾_P‖_𝓕` is
`|N(0, Var_P f)|`), with `m = n = k → ∞`: the conditional laws of `D̂_{k,k}` do not converge in
outer probability, in the bounded Lipschitz distance, to **any** fixed law `L`, in particular
not to the law of `‖𝔾_P‖_𝓕`. Almost sure conditional convergence fails a fortiori
(`not_condWeakConvOuterAS_defBootLaw`).

## Main results

* `defBootStat`, `defBootLaw`: the deficient bootstrap statistic `D̂_{m,n}` for `𝓕 = {f}`, as a
  function of the resampling indices, and its conditional law given the data `xᵢ = f(Xᵢ)`,
  `yⱼ = f(Yⱼ)`.
* `avg_sq_defBootSigned_sub`: the bootstrap second moment
  `E*(D̂^± − 𝔻)² = (n/N) σ̂²_x + (m/N) σ̂²_y`, where `D̂^±` is the signed statistic and
  `𝔻 = √(mn/N)(x̄ − ȳ)` the observed signed statistic (`defBootCentre`).
* `integral_defBootLaw_le`: the conditional Chebyshev bound: if `|𝔻| ≥ M`, the conditional law
  of `D̂_{m,n}` puts mass at most `4 ((n/N) σ̂²_x + (m/N) σ̂²_y)/M²` near zero.
* `not_condWeakConvOuterProb_defBootLaw`: **the counterexample to Problem 3.8.4**;
  `not_condWeakConvOuterAS_defBootLaw`: the almost sure version.
* `not_condWeakConvOuterProb_defBootLaw_example`: the counterexample instantiated for
  `P = (δ₀ + δ₁)/2` and `f = 1_{(1/2, ∞)}`.

## Proof

Let `σ² = Var_P f > 0` and suppose the conditional laws converged to `L`. Choose `M` with
`L[−M/4, M/4] ≥ 3/4` and `M² ≥ 32 σ²`, and a function `h ∈ BL₁` equal to `1` on `[−M/4, M/4]`
and `0` off `(−M/2, M/2)`. On the event `{|𝔻_k| > M, σ̂² ≤ 2σ²}` the Chebyshev bound gives
`∫ h dL̂_k ≤ 1/4 < 3/4 ≤ ∫ h dL`, hence `d_BL(L̂_k, L) ≥ 1/2`. By the central limit theorem
`𝔻_k ⇝ N(0, σ²)` (Problem 3.8.1), so `liminf P(|𝔻_k| > M) ≥ N(0, σ²)(|x| > M) > 0`, while
`P(σ̂² > 2σ²) → 0` by the strong law of large numbers. This contradicts
`P*(d_BL(L̂_k, L) > 1/4) → 0`.

## Relation to the book

* The two samples are realized as the coordinates of i.i.d. pairs `(Xᵢ, Yᵢ)` with law `P × P`
  (independent samples from `P = Q`), with sample sizes `m = n = k`. A counterexample along this
  sequence refutes the assertion for `m, n → ∞`.
* The problem's hint states that `D̂_{m,n}/√(mn/N) → ‖P − Q‖_𝓕` in probability, which is
  consistent with the uncentred resampling used here; a centered variant `ℙ̂_m − ℙ_m − (ℚ̂_n − ℚ_n)`
  would satisfy the null limit but contradict the hint, so no misprint fix reconciles statement and
  hint. Whether the resulting test is consistent (the question of the problem) is not formalized.
* The hint has a misprint (p. 512): "The variables `D̂_{m,n}` defined this way mimic the
  variables `D̂_{m,n}`" should read "mimic the variables `D_{m,n}`", as the comparison that
  follows (`D_{m,n}/√(mn/N)` and `D̂_{m,n}/√(mn/N)` both tend to `‖P − Q‖_𝓕`) shows.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section Algebra

variable {m n : ℕ}

/-- Self-maps of `Fin m` exist (the identity), also for `m = 0`. -/
private theorem nonempty_fin_fun_self (m : ℕ) : Nonempty (Fin m → Fin m) := ⟨id⟩

attribute [local instance] nonempty_fin_fun_self

/-- The signed deficient bootstrap statistic `√(mn/N)(ℙ̂_m f − ℚ̂_n f)` for the resampling indices
`(J, K)`: `ℙ̂_m f = m⁻¹ ∑ₗ x_{J l}`, `ℚ̂_n f = n⁻¹ ∑ₗ y_{K l}`. -/
noncomputable def defBootSigned (x : Fin m → ℝ) (y : Fin n → ℝ)
    (JK : (Fin m → Fin m) × (Fin n → Fin n)) : ℝ :=
  √((m : ℝ) * n / (m + n)) * ((m : ℝ)⁻¹ * ∑ l, x (JK.1 l) - (n : ℝ)⁻¹ * ∑ l, y (JK.2 l))

/-- **The deficient two-sample bootstrap statistic** `D̂_{m,n} = √(mn/N) ‖ℙ̂_m − ℚ̂_n‖_𝓕` for
`𝓕 = {f}`, data `xᵢ = f(Xᵢ)`, `yⱼ = f(Yⱼ)` (Problem 3.8.4, p. 512). -/
noncomputable def defBootStat (x : Fin m → ℝ) (y : Fin n → ℝ)
    (JK : (Fin m → Fin m) × (Fin n → Fin n)) : ℝ :=
  |defBootSigned x y JK|

/-- The conditional law of `D̂_{m,n}` given the data: the two resamples are independent and
uniform on `(Fin m → Fin m) × (Fin n → Fin n)`. -/
noncomputable def defBootLaw (x : Fin m → ℝ) (y : Fin n → ℝ) : Measure ℝ :=
  unifLaw (defBootStat x y)

instance (x : Fin m → ℝ) (y : Fin n → ℝ) : IsProbabilityMeasure (defBootLaw x y) :=
  isProbabilityMeasure_unifLaw _

/-- The observed signed two-sample statistic `𝔻 = √(mn/N)(x̄ − ȳ)`. -/
noncomputable def defBootCentre (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  √((m : ℝ) * n / (m + n)) * ((m : ℝ)⁻¹ * ∑ i, x i - (n : ℝ)⁻¹ * ∑ j, y j)

/-- The conditional variance `(n/N) σ̂²_x + (m/N) σ̂²_y` of the signed statistic. -/
noncomputable def defBootVar (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  (n : ℝ) / (m + n) * ((m : ℝ)⁻¹ * ∑ i, centeredScores x i ^ 2) +
    (m : ℝ) / (m + n) * ((n : ℝ)⁻¹ * ∑ j, centeredScores y j ^ 2)

/-- One coordinate of a uniform index map is uniform: `∑_J u(J l) = (|J|/N) ∑ u`. -/
theorem sum_resampleIndex_apply {k N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (l : Fin k) :
    ∑ J : Fin k → Fin N, u (J l) = (Fintype.card (Fin k → Fin N) : ℝ) / N * ∑ v, u v := by
  have h := card_mul_sum_eq_sum_sum_update l (fun J : Fin k → Fin N => u (J l))
  simp only [Function.update_self, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h ⊢
  field_simp
  linarith

/-- Two distinct coordinates of a uniform index map are independent: for `∑ u = 0` and
`l ≠ l'`, `∑_J u(J l) u(J l') = 0`. -/
theorem sum_resampleIndex_mul_apply_of_ne {k N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} (hu : ∑ v, u v = 0)
    {l l' : Fin k} (hll : l ≠ l') :
    ∑ J : Fin k → Fin N, u (J l) * u (J l') = 0 := by
  have h := card_mul_sum_eq_sum_sum_update l (fun J : Fin k → Fin N => u (J l) * u (J l'))
  simp only [Function.update_self, Function.update_of_ne hll.symm, ← Finset.sum_mul, hu,
    zero_mul, Finset.sum_const_zero] at h
  have hN0 : (Fintype.card (Fin N) : ℝ) ≠ 0 := by simp [hN.ne']
  exact (mul_eq_zero.1 h).resolve_left hN0

/-- **The second moment of a bootstrap sum**: for `∑ u = 0`,
`∑_{J : Fin k → Fin N} (∑ₗ u(J l))² = |J| (k/N) ∑ u²`. -/
theorem sum_resampleIndex_sq_sum_apply {k N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} (hu : ∑ v, u v = 0) :
    ∑ J : Fin k → Fin N, (∑ l, u (J l)) ^ 2 =
      (Fintype.card (Fin k → Fin N) : ℝ) * (k / N) * ∑ v, u v ^ 2 := by
  have hexp : ∀ J : Fin k → Fin N, (∑ l, u (J l)) ^ 2 = ∑ l, ∑ l', u (J l) * u (J l') :=
    fun J => by rw [sq, Finset.sum_mul_sum]
  simp only [hexp]
  rw [Finset.sum_comm]
  have hpair : ∀ l l' : Fin k, ∑ J : Fin k → Fin N, u (J l) * u (J l') =
      if l = l' then (Fintype.card (Fin k → Fin N) : ℝ) / N * ∑ v, u v ^ 2 else 0 := by
    intro l l'
    split_ifs with h
    · subst h
      rw [← sum_resampleIndex_apply hN (fun v => u v ^ 2) l]
      exact Finset.sum_congr rfl fun J _ => (sq _).symm
    · exact sum_resampleIndex_mul_apply_of_ne hN hu h
  have : ∑ J : Fin k → Fin N, ∑ l, ∑ l', u (J l) * u (J l') =
      ∑ l, ∑ l', ∑ J : Fin k → Fin N, u (J l) * u (J l') := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  rw [Finset.sum_comm] at this
  rw [this]
  simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The bootstrap second moment of the deficient statistic**: the signed statistic has
conditional mean `𝔻` and conditional variance `(n/N) σ̂²_x + (m/N) σ̂²_y`:
`|J × K|⁻¹ ∑_{J,K} (D̂^±(J, K) − 𝔻)² = defBootVar x y`. -/
theorem avg_sq_defBootSigned_sub (hm : 0 < m) (hn : 0 < n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (Fintype.card ((Fin m → Fin m) × (Fin n → Fin n)) : ℝ)⁻¹ *
        ∑ JK, (defBootSigned x y JK - defBootCentre x y) ^ 2 = defBootVar x y := by
  set c := √((m : ℝ) * n / (m + n)) with hc
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmn : (0 : ℝ) < m + n := by positivity
  set A : (Fin m → Fin m) → ℝ := fun J => (m : ℝ)⁻¹ * ∑ l, centeredScores x (J l) with hA
  set B : (Fin n → Fin n) → ℝ := fun K => (n : ℝ)⁻¹ * ∑ l, centeredScores y (K l) with hB
  have hpt : ∀ JK : (Fin m → Fin m) × (Fin n → Fin n),
      defBootSigned x y JK - defBootCentre x y = c * (A JK.1 - B JK.2) := by
    intro JK
    simp only [defBootSigned, defBootCentre, hA, hB, centeredScores, scoreMean,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hA0 : ∑ J : Fin m → Fin m, A J = 0 := by
    simp only [hA, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_resampleIndex_apply hm, sum_centeredScores, mul_zero, Finset.sum_const_zero]
  have hA2 : ∑ J : Fin m → Fin m, A J ^ 2 =
      (Fintype.card (Fin m → Fin m) : ℝ) * ((m : ℝ)⁻¹ * ((m : ℝ)⁻¹ *
        ∑ i, centeredScores x i ^ 2)) := by
    simp only [hA, mul_pow, ← Finset.mul_sum]
    rw [sum_resampleIndex_sq_sum_apply hm (sum_centeredScores x)]
    field_simp
  have hB2 : ∑ K : Fin n → Fin n, B K ^ 2 =
      (Fintype.card (Fin n → Fin n) : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ *
        ∑ j, centeredScores y j ^ 2)) := by
    simp only [hB, mul_pow, ← Finset.mul_sum]
    rw [sum_resampleIndex_sq_sum_apply hn (sum_centeredScores y)]
    field_simp
  have hsum : ∑ JK : (Fin m → Fin m) × (Fin n → Fin n), (A JK.1 - B JK.2) ^ 2 =
      (Fintype.card (Fin n → Fin n) : ℝ) * ∑ J, A J ^ 2 +
        (Fintype.card (Fin m → Fin m) : ℝ) * ∑ K, B K ^ 2 := by
    rw [Fintype.sum_prod_type]
    have e : ∀ J : Fin m → Fin m, ∑ K : Fin n → Fin n, (A J - B K) ^ 2 =
        (Fintype.card (Fin n → Fin n) : ℝ) * A J ^ 2 - 2 * A J * ∑ K, B K +
          ∑ K, B K ^ 2 := by
      intro J
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hA0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  simp only [hpt, mul_pow, ← Finset.mul_sum]
  rw [hsum, hA2, hB2, Fintype.card_prod, Nat.cast_mul, hc,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) * n / (m + n))]
  have hJ : (Fintype.card (Fin m → Fin m) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hK : (Fintype.card (Fin n → Fin n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [defBootVar]
  field_simp

/-- **The conditional Chebyshev bound**: let `0 < M ≤ |𝔻|` and let `h ≤ 1` vanish off
`(−M/2, M/2)`. Then `∫ h d(L̂) ≤ 4 ((n/N) σ̂²_x + (m/N) σ̂²_y)/M²` for the conditional law `L̂` of
`D̂_{m,n}`. -/
theorem integral_defBootLaw_le (hm : 0 < m) (hn : 0 < n) (x : Fin m → ℝ) (y : Fin n → ℝ)
    {h : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (h1 : ∀ s, h s ≤ 1) (h0 : ∀ s, M / 2 ≤ |s| → h s = 0)
    (hd : M ≤ |defBootCentre x y|) :
    ∫ s, h s ∂defBootLaw x y ≤ 4 * defBootVar x y / M ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card ((Fin m → Fin m) × (Fin n → Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hpt : ∀ JK, h (defBootStat x y JK) ≤
      4 / M ^ 2 * (defBootSigned x y JK - defBootCentre x y) ^ 2 := by
    intro JK
    by_cases hs : M / 2 ≤ |defBootStat x y JK|
    · rw [h0 _ hs]
      positivity
    · push Not at hs
      have hs' : |defBootSigned x y JK| < M / 2 := by
        simpa [defBootStat, abs_abs] using hs
      have hgap : M / 2 ≤ |defBootSigned x y JK - defBootCentre x y| := by
        have := abs_sub_abs_le_abs_sub (defBootCentre x y) (defBootSigned x y JK)
        rw [abs_sub_comm] at this
        linarith
      have hsq : M ^ 2 / 4 ≤ (defBootSigned x y JK - defBootCentre x y) ^ 2 := by
        have h2 : (M / 2) ^ 2 ≤ |defBootSigned x y JK - defBootCentre x y| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hgap 2
        rw [sq_abs] at h2
        linarith
      have : 1 ≤ 4 / M ^ 2 * (defBootSigned x y JK - defBootCentre x y) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      exact (h1 _).trans this
  rw [defBootLaw, integral_unifLaw, smul_eq_mul]
  calc (Fintype.card ((Fin m → Fin m) × (Fin n → Fin n)) : ℝ)⁻¹ *
        ∑ JK, h (defBootStat x y JK)
      ≤ (Fintype.card ((Fin m → Fin m) × (Fin n → Fin n)) : ℝ)⁻¹ *
        ∑ JK, 4 / M ^ 2 * (defBootSigned x y JK - defBootCentre x y) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun JK _ => hpt JK) (by positivity)
    _ = 4 / M ^ 2 * ((Fintype.card ((Fin m → Fin m) × (Fin n → Fin n)) : ℝ)⁻¹ *
        ∑ JK, (defBootSigned x y JK - defBootCentre x y) ^ 2) := by
        rw [← Finset.mul_sum]; ring
    _ = 4 * defBootVar x y / M ^ 2 := by
        rw [avg_sq_defBootSigned_sub hm hn]; ring

end Algebra

section TestFunction

/-- The test function `h_M(s) = max(min(2 − 4|s|/M, 1), 0)`: equal to `1` on `[−M/4, M/4]`,
to `0` off `(−M/2, M/2)`. -/
noncomputable def defBootBump (M s : ℝ) : ℝ := max (min (2 - 4 * |s| / M) 1) 0

theorem defBootBump_le_one (M s : ℝ) : defBootBump M s ≤ 1 :=
  max_le (min_le_right _ _) zero_le_one

theorem defBootBump_nonneg (M s : ℝ) : 0 ≤ defBootBump M s := le_max_right _ _

theorem defBootBump_eq_zero {M s : ℝ} (hM : 0 < M) (hs : M / 2 ≤ |s|) : defBootBump M s = 0 := by
  have h : 2 - 4 * |s| / M ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hM]
    linarith
  exact max_eq_right ((min_le_left _ _).trans h)

theorem defBootBump_eq_one {M s : ℝ} (hM : 0 < M) (hs : |s| ≤ M / 4) : defBootBump M s = 1 := by
  have h : 1 ≤ 2 - 4 * |s| / M := by
    have : 4 * |s| / M ≤ 1 := by
      rw [div_le_one hM]
      linarith
    linarith
  rw [defBootBump, min_eq_right h, max_eq_left zero_le_one]

/-- For `M ≥ 4`, `h_M ∈ BL₁(ℝ)`. -/
theorem defBootBump_mem_BL1 {M : ℝ} (hM : 4 ≤ M) : defBootBump M ∈ BL1 ℝ := by
  have hM0 : 0 < M := by linarith
  refine ⟨fun s => ?_, ?_⟩
  · rw [abs_of_nonneg (defBootBump_nonneg M s)]
    exact defBootBump_le_one M s
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, defBootBump]
    have h4 : 4 / M ≤ 1 := by rw [div_le_one hM0]; exact hM
    calc |max (min (2 - 4 * |x| / M) 1) 0 - max (min (2 - 4 * |y| / M) 1) 0|
        ≤ |min (2 - 4 * |x| / M) 1 - min (2 - 4 * |y| / M) 1| :=
          abs_max_sub_max_le_abs _ _ _
      _ ≤ max |(2 - 4 * |x| / M) - (2 - 4 * |y| / M)| |(1 : ℝ) - 1| :=
          abs_min_sub_min_le_max _ _ _ _
      _ = 4 / M * |(|y| - |x|)| := by
          rw [sub_self, abs_zero, max_eq_left (abs_nonneg _),
            show (2 - 4 * |x| / M) - (2 - 4 * |y| / M) = 4 / M * (|y| - |x|) by ring, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 4 / M)]
      _ ≤ 1 * |x - y| := by
          have h1 : |(|y| - |x|)| ≤ |x - y| := by
            rw [abs_sub_comm x y]; exact abs_abs_sub_abs_le_abs_sub y x
          have h2 := abs_nonneg (|y| - |x|)
          nlinarith
      _ = |x - y| := one_mul _

/-- `∫ h_M dL ≥ L[−M/4, M/4]`. -/
theorem measureReal_le_integral_defBootBump (L : Measure ℝ) [IsProbabilityMeasure L] {M : ℝ}
    (hM : 4 ≤ M) : L.real {s | |s| ≤ M / 4} ≤ ∫ s, defBootBump M s ∂L := by
  have hM0 : 0 < M := by linarith
  have hmeas : MeasurableSet {s : ℝ | |s| ≤ M / 4} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [← integral_indicator_one hmeas]
  refine integral_mono ((integrable_const 1).indicator hmeas)
    (    (BL1.toBCF (defBootBump_mem_BL1 hM)).integrable L) fun s => ?_
  by_cases hs : s ∈ {s : ℝ | |s| ≤ M / 4}
  · rw [Set.indicator_of_mem hs, defBootBump_eq_one hM0 hs]; rfl
  · rw [Set.indicator_of_notMem hs]; exact defBootBump_nonneg M s

end TestFunction

section Counterexample

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

attribute [local instance] nonempty_fin_fun_self

/-- `√(k k/(k + k)) (k⁻¹ ∑ xᵢ − k⁻¹ ∑ yᵢ) = ∑ᵢ k^{-1/2} (xᵢ − yᵢ)/√2`. -/
theorem defBootCentre_self {k : ℕ} (x y : Fin k → ℝ) :
    defBootCentre x y = ∑ i, (√(k : ℝ))⁻¹ * ((√2)⁻¹ * (x i - y i)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [defBootCentre]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) * k / (k + k) = k / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
  simp only [defBootCentre, e, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hs2 : 0 < √(2 : ℝ) := by positivity
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsq : (k : ℝ) = √(k : ℝ) ^ 2 := (Real.sq_sqrt hk0.le).symm
  set r := √(k : ℝ)
  rw [hsq]
  field_simp

/-- The conditional variance for equal sample sizes:
`defBootVar = ((k⁻¹ ∑ x² − x̄²) + (k⁻¹ ∑ y² − ȳ²))/2`. -/
theorem defBootVar_self {k : ℕ} (hk : 0 < k) (x y : Fin k → ℝ) :
    defBootVar x y = ((k : ℝ)⁻¹ * ∑ i, x i * x i - ((k : ℝ)⁻¹ * ∑ i, x i) ^ 2 +
      ((k : ℝ)⁻¹ * ∑ i, y i * y i - ((k : ℝ)⁻¹ * ∑ i, y i) ^ 2)) / 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx := inv_mul_sum_centeredScores_mul x x
  have hy := inv_mul_sum_centeredScores_mul y y
  simp only [defBootVar, sq]
  rw [hx, hy]
  have e : (k : ℝ) / (k + k) = 1 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
  rw [e]
  ring

/-- **Problem 3.8.4 is false** (van der Vaart and Wellner (2023), p. 512). Let `P` be a
probability measure on `𝒳` and `f ∈ L₂(P)` measurable with positive variance
`P f² − (P f)² > 0`; `𝓕 = {f}` is `P`-Donsker and `‖𝔾_P‖_𝓕 = |N(0, Var_P f)|`. Let the two
samples be the coordinates `Xᵢ = ωᵢ.1`, `Yᵢ = ωᵢ.2` of i.i.d. pairs with law `P × P` (two
independent samples from `P`, the null hypothesis `P = Q`), with sizes `m = n = k`. Then for
**every** probability measure `L` on `ℝ`, the conditional laws of the deficient bootstrap
statistic `D̂_{k,k} = √(k/2) ‖ℙ̂_k − ℚ̂_k‖_𝓕` given the data do not converge to `L` in outer
probability in the bounded Lipschitz distance (`CondWeakConvOuterProb`); in particular not to
the law of `‖𝔾_P‖_𝓕` claimed by the problem (nor almost surely:
`not_condWeakConvOuterAS_defBootLaw`). -/
theorem not_condWeakConvOuterProb_defBootLaw (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 P)
    (hvar : (∫ x, f x ∂P) ^ 2 < ∫ x, f x ^ 2 ∂P) (L : Measure ℝ) [IsProbabilityMeasure L] :
    ¬ CondWeakConvOuterProb (canonLaw (P.prod P))
      (fun (k : ℕ) (ω : ℕ → 𝒳 × 𝒳) => defBootLaw (fun i : Fin k => f (ω i).1)
        (fun i : Fin k => f (ω i).2)) atTop L := by
  intro hconv
  set H : Measure (𝒳 × 𝒳) := P.prod P with hH
  set μ := canonLaw H with hμ
  set a : ℝ := ∫ x, f x ∂P with ha
  set s2 : ℝ := ∫ x, f x ^ 2 ∂P with hs2
  set σ2 : ℝ := s2 - a ^ 2 with hσ2
  have hσ2pos : 0 < σ2 := by rw [hσ2]; linarith
  -- integrability under `H`
  have hP1 : MemLp (fun z : 𝒳 × 𝒳 => f z.1) 2 H :=
    hf2.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
  have hP2 : MemLp (fun z : 𝒳 × 𝒳 => f z.2) 2 H :=
    hf2.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P))
  have hmap : μ.map (canonSample 0) = H := map_canonSample H 0
  -- choice of `M`
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (3 / 4 : ℝ≥0∞) < L {s : ℝ | |s| ≤ R} := by
    have hmono : Monotone fun R : ℕ => {s : ℝ | |s| ≤ R} := fun R R' h s
      (hs : |s| ≤ (R : ℝ)) => (show |s| ≤ (R' : ℝ) from le_trans hs (by exact_mod_cast h))
    have hU : (⋃ R : ℕ, {s : ℝ | |s| ≤ R}) = Set.univ := by
      ext s
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨R, hR⟩ := exists_nat_ge |s|
      exact ⟨R, hR⟩
    have h := tendsto_measure_iUnion_atTop (μ := L) hmono
    rw [hU, measure_univ] at h
    exact (h.eventually (lt_mem_nhds (by
      rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]; norm_num))).exists
  set M : ℝ := 4 * max (max (R : ℝ) 1) √(2 * σ2) with hMdef
  have hM4 : 4 ≤ M := by
    have : 1 ≤ max (max (R : ℝ) 1) √(2 * σ2) := le_max_of_le_left (le_max_right _ _)
    linarith
  have hM0 : 0 < M := by linarith
  have hMR : (R : ℝ) ≤ M / 4 := by
    have : (R : ℝ) ≤ max (max (R : ℝ) 1) √(2 * σ2) := le_max_of_le_left (le_max_left _ _)
    linarith
  have hMσ : 32 * σ2 ≤ M ^ 2 := by
    have h1 : √(2 * σ2) ≤ max (max (R : ℝ) 1) √(2 * σ2) := le_max_right _ _
    have h2 : (√(2 * σ2)) ^ 2 = 2 * σ2 := Real.sq_sqrt (by linarith)
    have h3 : 0 ≤ √(2 * σ2) := Real.sqrt_nonneg _
    nlinarith
  -- the test function and its integral under `L`
  have hBL := defBootBump_mem_BL1 hM4
  have hLint : 3 / 4 ≤ ∫ s, defBootBump M s ∂L := by
    refine le_trans ?_ (measureReal_le_integral_defBootBump L hM4)
    have hsub : {s : ℝ | |s| ≤ R} ⊆ {s : ℝ | |s| ≤ M / 4} := fun s hs => le_trans hs hMR
    have h1 : (3 / 4 : ℝ≥0∞) ≤ L {s : ℝ | |s| ≤ M / 4} := hR.le.trans (measure_mono hsub)
    have h2 : ((3 / 4 : ℝ≥0∞)).toReal ≤ (L {s : ℝ | |s| ≤ M / 4}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) h1
    simpa [Measure.real] using h2
  -- the data, the observed statistic and the conditional variance
  set D : ℕ → (ℕ → 𝒳 × 𝒳) → ℝ := fun k ω =>
    defBootCentre (fun i : Fin k => f (ω i).1) (fun i : Fin k => f (ω i).2) with hD
  set V : ℕ → (ℕ → 𝒳 × 𝒳) → ℝ := fun k ω =>
    defBootVar (fun i : Fin k => f (ω i).1) (fun i : Fin k => f (ω i).2) with hV
  -- on `{|D| > M, V ≤ 2σ²}` the bounded Lipschitz distance is at least `1/2`
  have hevent : ∀ k : ℕ, 0 < k → {ω | M < |D k ω|} ⊆
      {ω | 1 / 4 < dist (dBL (defBootLaw (fun i : Fin k => f (ω i).1)
        (fun i : Fin k => f (ω i).2)) L) 0} ∪ {ω | 2 * σ2 < V k ω} := by
    intro k hk ω hω
    by_cases hVω : 2 * σ2 < V k ω
    · exact Or.inr hVω
    left
    push Not at hVω
    have hcheb := integral_defBootLaw_le hk hk (fun i : Fin k => f (ω i).1)
      (fun i : Fin k => f (ω i).2) hM0 (defBootBump_le_one M)
      (fun s hs => defBootBump_eq_zero hM0 hs)
      (le_of_lt hω)
    have hsmall : ∫ s, defBootBump M s ∂defBootLaw (fun i : Fin k => f (ω i).1)
        (fun i : Fin k => f (ω i).2) ≤ 1 / 4 := by
      refine hcheb.trans ?_
      rw [div_le_iff₀ (by positivity)]
      change 4 * V k ω ≤ 1 / 4 * M ^ 2
      nlinarith
    have hd := abs_integral_sub_le_dBL (μ := defBootLaw (fun i : Fin k => f (ω i).1)
      (fun i : Fin k => f (ω i).2)) (ν := L) hBL
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (dBL_nonneg _ _)]
    have : 1 / 2 ≤ |∫ s, defBootBump M s ∂defBootLaw (fun i : Fin k => f (ω i).1)
        (fun i : Fin k => f (ω i).2) - ∫ s, defBootBump M s ∂L| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    linarith
  -- `P(V > 2σ²) → 0` by the strong law of large numbers
  have hid : ∀ i, IdentDistrib (canonSample i) (canonSample 0) μ μ := identDistrib_canonSample H
  have hind : Pairwise fun i j => IndepFun (canonSample (𝒳 := 𝒳 × 𝒳) i) (canonSample j) μ :=
    fun i j hij => (iIndepFun_canonSample H).indepFun hij
  have hL1 := ae_tendsto_mean_comp (g := fun z : 𝒳 × 𝒳 => f z.1) measurable_canonSample hind hid
    (hf.comp measurable_fst) (by rw [hmap]; exact hP1.integrable one_le_two)
  have hL2 := ae_tendsto_mean_comp (g := fun z : 𝒳 × 𝒳 => f z.1 * f z.1) measurable_canonSample
    hind hid ((hf.comp measurable_fst).mul (hf.comp measurable_fst))
    (by rw [hmap]; exact hP1.integrable_mul hP1)
  have hL3 := ae_tendsto_mean_comp (g := fun z : 𝒳 × 𝒳 => f z.2) measurable_canonSample hind hid
    (hf.comp measurable_snd) (by rw [hmap]; exact hP2.integrable one_le_two)
  have hL4 := ae_tendsto_mean_comp (g := fun z : 𝒳 × 𝒳 => f z.2 * f z.2) measurable_canonSample
    hind hid ((hf.comp measurable_snd).mul (hf.comp measurable_snd))
    (by rw [hmap]; exact hP2.integrable_mul hP2)
  rw [hmap] at hL1 hL2 hL3 hL4
  have hI1 : ∫ z, f z.1 ∂H = a := integral_fst_prod P P f
  have hI3 : ∫ z, f z.2 ∂H = a := integral_snd_prod P P f
  have hI2 : ∫ z, f z.1 * f z.1 ∂H = s2 := by
    rw [integral_fst_prod P P (fun x => f x * f x)]
    simp only [hs2, sq]
  have hI4 : ∫ z, f z.2 * f z.2 ∂H = s2 := by
    rw [integral_snd_prod P P (fun x => f x * f x)]
    simp only [hs2, sq]
  set V' : ℕ → (ℕ → 𝒳 × 𝒳) → ℝ := fun k ω =>
    ((k : ℝ)⁻¹ * ∑ i : Fin k, f (canonSample i ω).1 * f (canonSample i ω).1 -
      ((k : ℝ)⁻¹ * ∑ i : Fin k, f (canonSample i ω).1) ^ 2 +
      ((k : ℝ)⁻¹ * ∑ i : Fin k, f (canonSample i ω).2 * f (canonSample i ω).2 -
        ((k : ℝ)⁻¹ * ∑ i : Fin k, f (canonSample i ω).2) ^ 2)) / 2 with hV'
  have hVV' : ∀ k : ℕ, 0 < k → ∀ ω, V k ω = V' k ω := fun k hk ω =>
    defBootVar_self hk _ _
  have hV'ae : ∀ᵐ ω ∂μ, Tendsto (fun k => V' k ω) atTop (𝓝 σ2) := by
    filter_upwards [hL1, hL2, hL3, hL4] with ω h1 h2 h3 h4
    rw [hI1] at h1; rw [hI2] at h2; rw [hI3] at h3; rw [hI4] at h4
    have := (((h2.sub (h1.pow 2)).add (h4.sub (h3.pow 2))).div_const 2)
    convert this using 2
    rw [hσ2]
    ring
  have hV'm : ∀ k, Measurable (V' k) := by
    intro k
    have hc : ∀ i : Fin k, Measurable fun ω : ℕ → 𝒳 × 𝒳 => f (canonSample i ω).1 :=
      fun i => hf.comp (measurable_fst.comp (measurable_canonSample i))
    have hc' : ∀ i : Fin k, Measurable fun ω : ℕ → 𝒳 × 𝒳 => f (canonSample i ω).2 :=
      fun i => hf.comp (measurable_snd.comp (measurable_canonSample i))
    have m11 : Measurable fun ω : ℕ → 𝒳 × 𝒳 =>
        ∑ i : Fin k, f (canonSample i ω).1 * f (canonSample i ω).1 :=
      Finset.measurable_sum _ fun i _ => (hc i).mul (hc i)
    have m1 : Measurable fun ω : ℕ → 𝒳 × 𝒳 => ∑ i : Fin k, f (canonSample i ω).1 :=
      Finset.measurable_sum _ fun i _ => hc i
    have m22 : Measurable fun ω : ℕ → 𝒳 × 𝒳 =>
        ∑ i : Fin k, f (canonSample i ω).2 * f (canonSample i ω).2 :=
      Finset.measurable_sum _ fun i _ => (hc' i).mul (hc' i)
    have m2 : Measurable fun ω : ℕ → 𝒳 × 𝒳 => ∑ i : Fin k, f (canonSample i ω).2 :=
      Finset.measurable_sum _ fun i _ => hc' i
    exact ((((m11.const_mul _).sub ((m1.const_mul _).pow_const 2)).add
      ((m22.const_mul _).sub ((m2.const_mul _).pow_const 2))).div_const 2)
  have hVlim : Tendsto (fun k => μ {ω | 2 * σ2 < V k ω}) atTop (𝓝 0) := by
    have hTM := tendstoInMeasure_of_tendsto_ae (fun k => (hV'm k).aestronglyMeasurable) hV'ae
    have h := hTM (ENNReal.ofReal σ2) (ENNReal.ofReal_pos.2 hσ2pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun k => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine measure_mono ?_
    intro ω hω
    change 2 * σ2 < V k ω at hω
    show ENNReal.ofReal σ2 ≤ edist (V' k ω) σ2
    rw [hVV' k hk ω] at hω
    rw [edist_dist, Real.dist_eq, abs_of_pos (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- hence `P(|D| > M) → 0`
  have hconv' := hconv (1 / 4) (by norm_num)
  have hDlim : Tendsto (fun k => μ {ω | M < |D k ω|}) atTop (𝓝 0) := by
    have hsum := hconv'.add hVlim
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun k => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (measure_mono (hevent k hk)).trans (measure_union_le _ _)
  -- the central limit theorem for `D` (Problem 3.8.1)
  set W : ℕ → (ℕ → 𝒳 × 𝒳) → ℝ := fun i ω => (√2)⁻¹ * (f (ω i).1 - f (ω i).2) with hW
  have hWm : Measurable fun z : 𝒳 × 𝒳 => (√2)⁻¹ * (f z.1 - f z.2) :=
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).const_mul _
  have hWind : iIndepFun W μ :=
    (iIndepFun_canonSample H).comp (fun _ z => (√2)⁻¹ * (f z.1 - f z.2)) fun _ => hWm
  have hWid : ∀ i, IdentDistrib (W i) (W 0) μ μ := fun i => (hid i).comp hWm
  have hWH : MemLp (fun z : 𝒳 × 𝒳 => (√2)⁻¹ * (f z.1 - f z.2)) 2 H := (hP1.sub hP2).const_mul _
  have hW2 : MemLp (W 0) 2 μ :=
    (memLp_map_measure_iff hWm.aestronglyMeasurable (measurable_canonSample 0).aemeasurable).1
      (by rw [hmap]; exact hWH)
  have hWint : ∀ φ : 𝒳 × 𝒳 → ℝ, Measurable φ → ∫ ω, φ (ω 0) ∂μ = ∫ z, φ z ∂H := by
    intro φ hφ
    rw [← hmap, integral_map (measurable_canonSample 0).aemeasurable hφ.aestronglyMeasurable]
    rfl
  have hW0 : ∫ ω, W 0 ω ∂μ = 0 := by
    rw [hWint _ hWm, integral_const_mul, integral_sub (hP1.integrable one_le_two)
      (hP2.integrable one_le_two), hI1, hI3, sub_self, mul_zero]
  have hWsq : ∫ ω, W 0 ω ^ 2 ∂μ = σ2 := by
    rw [hWint _ (hWm.pow_const 2)]
    have e : ∀ z : 𝒳 × 𝒳, ((√2)⁻¹ * (f z.1 - f z.2)) ^ 2 =
        (f z.1 * f z.1 + f z.2 * f z.2 - 2 * (f z.1 * f z.2)) / 2 := by
      intro z
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    simp only [e]
    have hi11 := hP1.integrable_mul hP1
    have hi22 := hP2.integrable_mul hP2
    have hi12 := (hP1.integrable_mul hP2).const_mul 2
    rw [integral_div, integral_sub (f := fun z : 𝒳 × 𝒳 => f z.1 * f z.1 + f z.2 * f z.2)
      (g := fun z => 2 * (f z.1 * f z.2)) (hi11.add hi22) hi12,
      integral_add (f := fun z : 𝒳 × 𝒳 => f z.1 * f z.1) (g := fun z => f z.2 * f z.2) hi11 hi22,
      integral_const_mul, hI2, hI4]
    have hcross : ∫ z, f z.1 * f z.2 ∂H = a * a := by
      rw [hH, integral_prod_mul f f]
    rw [hcross, hσ2]
    ring
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_of_lindeberg hWind hWid hW2 hW0
  rw [hWsq] at hclt
  set X : ℕ → (ℕ → 𝒳 × 𝒳) → ℝ := fun k ω => ∑ i : Fin k, (√(k : ℝ))⁻¹ * W i ω with hX
  have hXm : ∀ k, Measurable (X k) := fun k =>
    Finset.measurable_sum _ fun i _ => (hWm.comp (measurable_pi_apply (i : ℕ))).const_mul _
  have hDX : ∀ k ω, D k ω = X k ω := fun k ω => defBootCentre_self _ _
  set G : Set ℝ := {s | M < |s|} with hG
  have hGo : IsOpen G := isOpen_lt continuous_const continuous_abs
  have hGm : MeasurableSet G := hGo.measurableSet
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto hGo
  have hlim0 : (atTop.liminf fun k : ℕ =>
      ((⟨(μ).map (X k), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) G) = 0 := by
    refine (Filter.liminf_congr (Eventually.of_forall fun k => ?_)).trans hDlim.liminf_eq
    change (μ.map (X k)) G = μ {ω | M < |D k ω|}
    rw [Measure.map_apply (hXm k) hGm]
    congr 1
    ext ω
    simp only [Set.mem_preimage, hG, Set.mem_ofPred_eq, hDX]
  have hgauss : ((⟨(gaussianReal 0 σ2.toNNReal).map id, inferInstance⟩ : ProbabilityMeasure ℝ) :
      Measure ℝ) G ≠ 0 := by
    change ((gaussianReal 0 σ2.toNNReal).map id) G ≠ 0
    rw [Measure.map_id]
    intro h0
    have hv : σ2.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hσ2pos).ne'
    have hvol := gaussianReal_absolutelyContinuous' 0 hv h0
    have hsub : Set.Ioi M ⊆ G := fun s hs => lt_of_lt_of_le hs (le_abs_self s)
    have := measure_mono (μ := (volume : Measure ℝ)) hsub
    rw [hvol, Real.volume_Ioi] at this
    exact absurd this (by simp)
  exact hgauss (le_antisymm (hport.trans_eq hlim0) zero_le)

/-- **Problem 3.8.4 fails almost surely as well**: under the hypotheses of
`not_condWeakConvOuterProb_defBootLaw`, the conditional laws of `D̂_{k,k}` do not converge to any
`L` outer almost surely (conditional convergence outer almost surely implies it in outer
probability, `CondWeakConvOuterAS.condWeakConvOuterProb`). -/
theorem not_condWeakConvOuterAS_defBootLaw (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 P)
    (hvar : (∫ x, f x ∂P) ^ 2 < ∫ x, f x ^ 2 ∂P) (L : Measure ℝ) [IsProbabilityMeasure L] :
    ¬ CondWeakConvOuterAS (canonLaw (P.prod P))
      (fun (k : ℕ) (ω : ℕ → 𝒳 × 𝒳) => defBootLaw (fun i : Fin k => f (ω i).1)
        (fun i : Fin k => f (ω i).2)) atTop L :=
  fun h => not_condWeakConvOuterProb_defBootLaw P hf hf2 hvar L h.condWeakConvOuterProb

end Counterexample

section Example

/-- The law `(δ₀ + δ₁)/2` on `ℝ`. -/
noncomputable def defBootExampleLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))

instance : IsProbabilityMeasure defBootExampleLaw := by
  refine ⟨?_⟩
  simp only [defBootExampleLaw, _root_.smul_apply, _root_.add_apply, measure_univ,
    smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem integral_defBootExampleLaw (φ : ℝ → ℝ) :
    ∫ x, φ x ∂defBootExampleLaw = (φ 0 + φ 1) / 2 := by
  rw [defBootExampleLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **Non-vacuity of the counterexample to Problem 3.8.4**: for `P = (δ₀ + δ₁)/2` and
`f = 1_{(1/2, ∞)}` (variance `1/4`), the deficient bootstrap conditional laws converge in outer
probability to no law `L`. -/
theorem not_condWeakConvOuterProb_defBootLaw_example (L : Measure ℝ) [IsProbabilityMeasure L] :
    ¬ CondWeakConvOuterProb (canonLaw (defBootExampleLaw.prod defBootExampleLaw))
      (fun (k : ℕ) (ω : ℕ → ℝ × ℝ) =>
        defBootLaw (fun i : Fin k => permIndepExampleIndicator (ω i).1)
        (fun i : Fin k => permIndepExampleIndicator (ω i).2)) atTop L := by
  refine not_condWeakConvOuterProb_defBootLaw defBootExampleLaw measurable_permIndepExampleIndicator
    (MemLp.of_bound measurable_permIndepExampleIndicator.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_permIndepExampleIndicator_le x))
    ?_ L
  simp only [integral_defBootExampleLaw, permIndepExampleIndicator, Set.indicator, Set.mem_Ioi]
  norm_num

end Example

end EmpiricalProcess
