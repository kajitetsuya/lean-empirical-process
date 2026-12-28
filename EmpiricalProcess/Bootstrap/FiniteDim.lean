/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Mixture
import EmpiricalProcess.Weak.FiniteDimCLT
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.StrongLaw

/-!
# Almost sure bootstrap CLT for finite-dimensional means

Let `Y₀, Y₁, …` be i.i.d. random vectors in `ℝᵏ` with `E‖Y₀‖² < ∞`. Given the first `n`
observations, Efron's bootstrap draws `n` indices `I₀, …, I_{n-1}` independently and uniformly from
`{0, …, n-1}` and forms the centered, normalized resampled mean `n^{-1/2} ∑_{j<n} (Y_{I j} − Ȳₙ)`.
Its conditional law converges weakly, for almost every realization of the data, to the centered
Gaussian law with the covariance matrix of `Y₀` (Bickel and Freedman 1981, Ann. Statist. 9,
1196–1217; Singh 1981). In van der Vaart and Wellner (2023) this is the finite-dimensional part of
the almost sure bootstrap central limit theorem, Theorem 3.7.2, p. 494 (the case of a finite class
`F`, for which condition (i) reduces to `P‖f − Pf‖²_F < ∞`); the analogous statement for multiplier
sums is Lemma 2.9.5, pp. 270–271. The bootstrap empirical process is defined in §3.7.1, p. 492.

The proof is by Lévy's continuity theorem. The characteristic function of the bootstrap law
factorizes as `ψₙ(t)ⁿ` with `ψₙ(t) = n⁻¹ ∑_{m<n} exp (i ⟪(Yₘ − Ȳₙ)/√n, t⟫)`; a third-order Taylor
bound reduces `ψₙ(t)ⁿ → exp (-tᵀSt/2)` to the convergence of the empirical first and second
moments (strong law of large numbers) and to `max_{m<n} ‖Yₘ‖ = o(√n)`, which follows from the
convergence of the Cesàro means of `‖Yₘ‖²`. All the almost sure events are fixed before `t` is
chosen, so one null set serves every `t`.

## Main declarations

* `sampleMean y n`: `ȳₙ = n⁻¹ ∑_{i<n} yᵢ`.
* `bootMean y n I`: `n^{-1/2} ∑_{j<n} (y_{I j} − ȳₙ)` for an index vector `I : Fin n → Fin n`.
* `bootMeanLaw y n`: the bootstrap law, `unifLaw (bootMean y n)`.
* `charFun_bootMeanLaw`: the factorization `ψₙ(t)ⁿ`.
* `tendsto_mean_exp_pow`: the deterministic triangular-array limit `ψₙⁿ → exp (-σ²/2)`.
* `tendsto_charFun_bootMeanLaw`: the pathwise statement, from convergence of the first and second
  empirical moments.
* `covMatrix μ X`, `posSemidef_covMatrix`: the covariance matrix of a random vector in `ℝᵏ`.
* `ae_tendsto_bootMeanLaw`: the almost sure bootstrap CLT.

## Implementation notes

For `n = 0` the index type `Fin 0 → Fin 0` has one element and the bootstrap law is `δ₀`; this
does not affect the limit. The data enter only through `Integrable`/`MemLp`, independence and
identical distribution; no measurability of `Y i` beyond that implied by `IdentDistrib` is needed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped RealInnerProductSpace Matrix

section Deterministic

/-- Third-order Taylor bound: `‖e^{ia} − 1 − ia + a²/2‖ ≤ |a|³` for real `|a| ≤ 1`. -/
theorem norm_exp_mul_I_sub_le {a : ℝ} (ha : |a| ≤ 1) :
    ‖exp (a * I) - 1 - a * I + (a : ℂ) ^ 2 / 2‖ ≤ |a| ^ 3 := by
  have hx : ‖(a : ℂ) * I‖ = |a| := by simp
  have h := Complex.exp_bound (x := a * I) (by rw [hx]; exact ha) (n := 3) (by norm_num)
  rw [hx] at h
  have hs : ∑ m ∈ Finset.range 3, ((a : ℂ) * I) ^ m / (m.factorial : ℂ) =
      1 + a * I - (a : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hs] at h
  calc _ = ‖exp (a * I) - (1 + a * I - (a : ℂ) ^ 2 / 2)‖ := by ring_nf
    _ ≤ _ := h
    _ ≤ |a| ^ 3 := by
      norm_num [Nat.factorial]
      nlinarith [pow_nonneg (abs_nonneg a) 3]

/-- **Triangular-array limit for `ψₙⁿ`.** Let `a n m` (`m < n`) be real numbers with
`∑_m a n m = 0`, `∑_m (a n m)² → σ²` and `max_m |a n m| → 0`. Then
`(n⁻¹ ∑_m exp (i a n m))ⁿ → exp (-σ²/2)`. -/
theorem tendsto_mean_exp_pow {a : (n : ℕ) → Fin n → ℝ} {σ2 : ℝ}
    (hsum : ∀ n, ∑ m, a n m = 0)
    (hsq : Tendsto (fun n => ∑ m, a n m ^ 2) atTop (𝓝 σ2))
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ m, |a n m| ≤ δ) :
    Tendsto (fun n : ℕ => ((n : ℂ)⁻¹ * ∑ m, exp (a n m * I)) ^ n) atTop
      (𝓝 (exp (-(σ2 : ℂ) / 2))) := by
  set g : ℕ → ℂ := fun n => (n : ℂ)⁻¹ * ∑ m, (exp (a n m * I) - 1) with hg
  set R : ℕ → ℂ := fun n => ∑ m, (exp (a n m * I) - 1 - a n m * I + (a n m : ℂ) ^ 2 / 2)
    with hR_def
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C := |σ2| + 1 with hC_def
    have hC : 0 < C := by positivity
    have hb : ∀ᶠ n in atTop, ∑ m, a n m ^ 2 < C :=
      hsq.eventually (gt_mem_nhds (by linarith [le_abs_self σ2]))
    set δ := min 1 (ε / (2 * C)) with hδ_def
    have hδ : 0 < δ := by positivity
    filter_upwards [hb, hmax δ hδ] with n hbn hmn
    rw [dist_zero_right]
    calc ‖R n‖ ≤ ∑ m, ‖exp (a n m * I) - 1 - a n m * I + (a n m : ℂ) ^ 2 / 2‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m, δ * a n m ^ 2 := Finset.sum_le_sum fun m _ => by
          have h1 := hmn m
          refine (norm_exp_mul_I_sub_le (h1.trans (min_le_left _ _))).trans ?_
          rw [pow_succ', ← sq_abs (a n m)]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = δ * ∑ m, a n m ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * C := mul_le_mul_of_nonneg_left hbn.le hδ.le
      _ ≤ ε / (2 * C) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ < ε := by field_simp; linarith
  have hng : ∀ n : ℕ, 0 < n → (n : ℂ) * g n = R n - ((∑ m, a n m ^ 2 : ℝ) : ℂ) / 2 := by
    intro n hn
    have hs : ∑ m, (a n m : ℂ) = 0 := by exact_mod_cast hsum n
    simp only [hg, hR_def]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, hs]
    push_cast
    ring
  have hlim : Tendsto (fun n : ℕ => (n : ℂ) * g n) atTop (𝓝 (0 - (σ2 : ℂ) / 2)) := by
    refine (hR.sub (((continuous_ofReal.tendsto _).comp hsq).div_const 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hng n hn).symm
  have := tendsto_one_add_pow_exp_of_tendsto hlim
  rw [zero_sub] at this
  rw [neg_div]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_sub]
  rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne')]
  ring

/-- If the Cesàro means of `b ≥ 0` converge, then `max_{m<n} b m = o(n)`. -/
theorem eventually_forall_lt_le_mul {b : ℕ → ℝ} {L : ℝ} (hb : ∀ n, 0 ≤ b n)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, b i) atTop (𝓝 L)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n in atTop, ∀ m < n, b m ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => b n / (n + 1)) atTop (𝓝 0) := by
    have hA1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), b i)
        atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 h
    have := hA1.sub (h.mul (tendsto_natCast_div_add_atTop (1 : ℝ)))
    rw [mul_one, sub_self] at this
    refine this.congr fun n => ?_
    simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hη))
  have hC := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    ((∑ i ∈ Finset.range N, b i) / η)
  filter_upwards [hC] with n hn m hm
  by_cases hmN : N ≤ m
  · have h2 := hN m hmN
    rw [div_lt_iff₀ (by positivity)] at h2
    have h3 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    nlinarith
  · push Not at hmN
    calc b m ≤ ∑ i ∈ Finset.range N, b i :=
          Finset.single_le_sum (fun i _ => hb i) (Finset.mem_range.2 hmN)
      _ ≤ η * n := by rw [div_le_iff₀ hη] at hn; linarith

end Deterministic

section Bootstrap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sample mean `ȳₙ = n⁻¹ ∑_{i<n} yᵢ`. -/
noncomputable def sampleMean (y : ℕ → E) (n : ℕ) : E := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, y i

/-- The centered, normalized bootstrap mean `n^{-1/2} ∑_{j<n} (y_{I j} − ȳₙ)` for the index vector
`I : Fin n → Fin n` of a resample. -/
noncomputable def bootMean (y : ℕ → E) (n : ℕ) (I : Fin n → Fin n) : E :=
  (√(n : ℝ))⁻¹ • ∑ j, (y (I j) - sampleMean y n)

variable [MeasurableSpace E]

/-- **Efron's bootstrap law** of the centered, normalized resampled mean: the law of
`bootMean y n I` for `I` uniform on `Fin n → Fin n`, i.e. for `n` independent draws from the
empirical distribution of `y₀, …, y_{n-1}`. -/
noncomputable def bootMeanLaw (y : ℕ → E) (n : ℕ) : Measure E := unifLaw (bootMean y n)

instance (y : ℕ → E) (n : ℕ) : IsProbabilityMeasure (bootMeanLaw y n) :=
  haveI : Nonempty (Fin n → Fin n) := ⟨id⟩
  isProbabilityMeasure_unifLaw _

/-- The characteristic function of the bootstrap law factorizes as `ψₙ(t)ⁿ`, with
`ψₙ(t) = n⁻¹ ∑_{m<n} exp (i ⟪(yₘ − ȳₙ)/√n, t⟫)`. -/
theorem charFun_bootMeanLaw [MeasurableSingletonClass E] (y : ℕ → E) (n : ℕ) (t : E) :
    charFun (bootMeanLaw y n) t =
      ((n : ℂ)⁻¹ * ∑ m : Fin n, exp (⟪(√(n : ℝ))⁻¹ • (y m - sampleMean y n), t⟫ * I)) ^ n := by
  rw [bootMeanLaw, charFun_unifLaw]
  have h : ∀ J : Fin n → Fin n, exp (⟪bootMean y n J, t⟫ * I) =
      ∏ j, exp (⟪(√(n : ℝ))⁻¹ • (y (J j) - sampleMean y n), t⟫ * I) := by
    intro J
    rw [bootMean, Finset.smul_sum, sum_inner, ofReal_sum, Finset.sum_mul, exp_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (m : Fin n) =>
    exp (⟪(√(n : ℝ))⁻¹ • (y m - sampleMean y n), t⟫ * I))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    mul_pow, Nat.cast_pow, inv_pow]

omit [MeasurableSpace E] in
/-- `∑_{i<n} yᵢ = n • ȳₙ` (both sides vanish for `n = 0`). -/
theorem sum_range_eq_smul_sampleMean (y : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.range n, y i = (n : ℝ) • sampleMean y n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sampleMean, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

end Bootstrap

section Euclidean

variable {k : ℕ}

/-- The inner product of `ℝᵏ` in coordinates. -/
theorem inner_euclidean_eq_sum (x t : EuclideanSpace ℝ (Fin k)) : ⟪x, t⟫ = ∑ j, x j * t j := by
  simp [PiLp.inner_apply, mul_comm]

/-- `⟪x, t⟫² = ∑_{j,l} t_j t_l x_j x_l`. -/
theorem inner_sq_eq_sum (x t : EuclideanSpace ℝ (Fin k)) :
    ⟪x, t⟫ ^ 2 = ∑ j, ∑ l, t j * t l * (x j * x l) := by
  rw [inner_euclidean_eq_sum, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Pathwise bootstrap CLT.** If the sample means of `y` converge to `m0` and the empirical
second moments `n⁻¹ ∑_{i<n} y i j * y i l` converge to `M j l`, then for every `t` the
characteristic function of the bootstrap law converges to `exp (-σ²(t)/2)` with
`σ²(t) = ∑_{j,l} t_j t_l M_{jl} − ⟪m0, t⟫²`. -/
theorem tendsto_charFun_bootMeanLaw {y : ℕ → EuclideanSpace ℝ (Fin k)}
    {m0 : EuclideanSpace ℝ (Fin k)} {M : Fin k → Fin k → ℝ}
    (h1 : Tendsto (sampleMean y) atTop (𝓝 m0))
    (h2 : ∀ j l, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i j * y i l) atTop
      (𝓝 (M j l)))
    (t : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n => charFun (bootMeanLaw y n) t) atTop
      (𝓝 (exp (-((∑ j, ∑ l, t j * t l * M j l - ⟪m0, t⟫ ^ 2 : ℝ) : ℂ) / 2))) := by
  simp_rw [charFun_bootMeanLaw]
  set a : (n : ℕ) → Fin n → ℝ := fun n m => ⟪(√(n : ℝ))⁻¹ • (y m - sampleMean y n), t⟫
    with ha
  have ha' : ∀ n (m : Fin n),
      a n m = (√(n : ℝ))⁻¹ * (⟪y m, t⟫ - ⟪sampleMean y n, t⟫) := by
    intro n m
    simp only [ha, inner_smul_left, inner_sub_left]
    simp
  refine tendsto_mean_exp_pow (a := a) ?_ ?_ ?_
  · intro n
    simp only [ha, ← sum_inner, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => y i) n, sum_range_eq_smul_sampleMean y n,
      ← Nat.cast_smul_eq_nsmul ℝ, sub_self, smul_zero, inner_zero_left]
  · set u : ℕ → ℝ := fun n => ⟪sampleMean y n, t⟫ with hu_def
    set q : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪y i, t⟫ ^ 2 with hq_def
    have hu : Tendsto u atTop (𝓝 ⟪m0, t⟫) := h1.inner tendsto_const_nhds
    have hq : Tendsto q atTop (𝓝 (∑ j, ∑ l, t j * t l * M j l)) := by
      have : q = fun n : ℕ => ∑ j, ∑ l, t j * t l *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i j * y i l) := by
        funext n
        simp only [q, inner_sq_eq_sum]
        calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j, ∑ l, t j * t l * (y i j * y i l)
            = ∑ i ∈ Finset.range n, ∑ j, ∑ l, (n : ℝ)⁻¹ * (t j * t l * (y i j * y i l)) := by
              simp only [Finset.mul_sum]
          _ = ∑ j, ∑ i ∈ Finset.range n, ∑ l, (n : ℝ)⁻¹ * (t j * t l * (y i j * y i l)) :=
              Finset.sum_comm
          _ = ∑ j, ∑ l, ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (t j * t l * (y i j * y i l)) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := by
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ =>
        (h2 j l).const_mul _
    refine (hq.sub (hu.pow 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hv : ∑ i ∈ Finset.range n, ⟪y i, t⟫ = n * u n := by
      rw [← sum_inner, sum_range_eq_smul_sampleMean y n, inner_smul_left]
      simp [u]
    have h2u : ∑ i ∈ Finset.range n, 2 * ⟪y i, t⟫ * u n =
        2 * u n * ∑ i ∈ Finset.range n, ⟪y i, t⟫ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    symm
    calc ∑ m : Fin n, a n m ^ 2
        = ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (⟪y i, t⟫ - u n) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range (fun i => (n : ℝ)⁻¹ * (⟪y i, t⟫ - u n) ^ 2) n]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [ha', mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ⟪y i, t⟫ ^ 2 -
            2 * u n * ∑ i ∈ Finset.range n, ⟪y i, t⟫ + n * u n ^ 2) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, h2u]
      _ = q n - u n ^ 2 := by
          rw [hv]
          simp only [q]
          field_simp
          ring
  · intro δ hδ
    have hnorm : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖y i‖ ^ 2) atTop
        (𝓝 (∑ j, M j j)) := by
      have : (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖y i‖ ^ 2) = fun n : ℕ =>
          ∑ j, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i j * y i j := by
        funext n
        simp_rw [EuclideanSpace.real_norm_sq_eq]
        simp only [sq, Finset.mul_sum]
        exact Finset.sum_comm
      rw [this]
      exact tendsto_finsetSum _ fun j _ => h2 j j
    set C := ‖t‖ ^ 2 + 1 with hC_def
    have hC : 0 < C := by positivity
    set η := δ ^ 2 / (4 * C) with hη_def
    have hη : 0 < η := by positivity
    have hA := eventually_forall_lt_le_mul (fun n => sq_nonneg ‖y n‖) hnorm hη
    have hB : ∀ᶠ n : ℕ in atTop, ‖sampleMean y n‖ ^ 2 ≤ η * n := by
      have h3 : ∀ᶠ n in atTop, ‖sampleMean y n‖ < ‖m0‖ + 1 :=
        h1.norm.eventually (gt_mem_nhds (lt_add_one _))
      have h4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((‖m0‖ + 1) ^ 2 / η)
      filter_upwards [h3, h4] with n h3 h4
      rw [div_le_iff₀ hη] at h4
      nlinarith [norm_nonneg (sampleMean y n)]
    filter_upwards [hA, hB, eventually_gt_atTop 0] with n hA hB hn m
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h5 : |a n m| ≤ ‖(√(n : ℝ))⁻¹ • (y m - sampleMean y n)‖ * ‖t‖ :=
      abs_real_inner_le_norm _ _
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)] at h5
    have h6 : ‖y m - sampleMean y n‖ ^ 2 ≤ 2 * (‖y m‖ ^ 2 + ‖sampleMean y n‖ ^ 2) := by
      calc ‖y m - sampleMean y n‖ ^ 2 ≤ (‖y m‖ + ‖sampleMean y n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖y m‖ - ‖sampleMean y n‖)]
    have h7 := hA m m.2
    have h8 : a n m ^ 2 ≤ δ ^ 2 := by
      have h9 : a n m ^ 2 ≤ ((√(n : ℝ))⁻¹ * ‖y m - sampleMean y n‖ * ‖t‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h5 2
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn'.le] at h9
      calc a n m ^ 2 ≤ _ := h9
        _ ≤ (n : ℝ)⁻¹ * (2 * (η * n + η * n)) * ‖t‖ ^ 2 := by gcongr; linarith
        _ = δ ^ 2 * (‖t‖ ^ 2 / C) := by rw [hη_def]; field_simp; ring
        _ ≤ δ ^ 2 := mul_le_of_le_one_right (sq_nonneg _)
            ((div_le_one hC).2 (by linarith))
    exact abs_le_of_sq_le_sq h8 hδ.le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The covariance matrix `S j l = cov[X_j, X_l; μ]` of a random vector `X` in `ℝᵏ`. -/
noncomputable def covMatrix (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j l => cov[fun ω => X ω j, fun ω => X ω l; μ]

/-- The covariance matrix of a square-integrable random vector is positive semidefinite (a
special case of `posSemidef_empiricalCovMatrix`). -/
theorem posSemidef_covMatrix [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : MemLp X 2 μ) : (covMatrix μ X).PosSemidef :=
  posSemidef_empiricalCovMatrix (X := fun _ => X) (f := fun j x => x j)
    fun j => h2.eval_piLp j

/-- The quadratic form of the covariance matrix:
`tᵀ S t = ∑_{j,l} t_j t_l E[X_j X_l] − ⟪E X, t⟫²`. -/
theorem dotProduct_covMatrix_mulVec [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : MemLp X 2 μ) (t : EuclideanSpace ℝ (Fin k)) :
    t ⬝ᵥ covMatrix μ X *ᵥ t =
      ∑ j, ∑ l, t j * t l * μ[fun ω => X ω j * X ω l] - ⟪μ[X], t⟫ ^ 2 := by
  have hc : ∀ j, MemLp (fun ω => X ω j) 2 μ := fun j => h2.eval_piLp j
  rw [inner_sq_eq_sum, ← Finset.sum_sub_distrib]
  simp only [dotProduct, Matrix.mulVec, covMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [covariance_eq_sub (hc j) (hc l),
    eval_integral_piLp (fun i => (hc i).integrable one_le_two) j,
    eval_integral_piLp (fun i => (hc i).integrable one_le_two) l]
  simp only [Pi.mul_apply]
  ring

/-- **Almost sure conditional CLT for the bootstrap of finite-dimensional means** (Bickel and
Freedman 1981, Ann. Statist. 9, 1196–1217). Let `Y₀, Y₁, …` be i.i.d. random vectors in `ℝᵏ` with
`E‖Y₀‖² < ∞`. Then for almost every `ω`, the bootstrap law of
`n^{-1/2} ∑_{j<n} (Y_{I j}(ω) − Ȳₙ(ω))`, with `I` uniform on `Fin n → Fin n`, converges weakly to
the centered Gaussian law `N(0, S)`, `S j l = cov[Y₀ j, Y₀ l]`.

This is the finite-dimensional case of van der Vaart and Wellner (2023), Theorem 3.7.2, p. 494,
(i) ⇒ (iii), for the finite class of coordinate maps (any finite class `{f₁, …, f_k}` reduces to it
via `Yᵢ = (f_j(Xᵢ))_j`; this reduction is not formalized). The book states conditional
convergence in the bounded Lipschitz metric of `ℓ^∞(F) = (ℝᵏ, ‖·‖_∞)` (§1.13, p. 76). By
Theorem 1.12.4 (`tendsto_iff_tendsto_dBL`, `ℝᵏ` being separable) this is equivalent to weak
convergence of the conditional laws, and since `‖·‖_∞ ≤ ‖·‖₂` the sup-norm `d_BL` is dominated by
the Euclidean one. The second (measurability) condition in (iii) holds trivially for a finite
class, and `∀ᵐ` is outer almost sure convergence. Mutual independence is assumed, as in the
book's i.i.d. setting, though the strong law used needs only pairwise independence. The
multiplier analogue is Lemma 2.9.5, pp. 270–271. -/
theorem ae_tendsto_bootMeanLaw [IsProbabilityMeasure μ] (Y : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (h2 : MemLp (Y 0) 2 μ) :
    ∀ᵐ ω ∂μ, Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
      (fun n => ⟨bootMeanLaw (fun i => Y i ω) n, inferInstance⟩)
      atTop (𝓝 ⟨multivariateGaussian 0 (covMatrix μ (Y 0)), inferInstance⟩) := by
  have hS := posSemidef_covMatrix h2
  have hc : ∀ j, MemLp (fun ω => Y 0 ω j) 2 μ := fun j => h2.eval_piLp j
  have hA := strong_law_ae Y (h2.integrable one_le_two) (fun i j hij => hind.indepFun hij) hid
  have hB : ∀ j l, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, Y i ω j * Y i ω l) atTop (𝓝 μ[fun ω => Y 0 ω j * Y 0 ω l]) := by
    intro j l
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin k) => x j * x l := by fun_prop
    exact strong_law_ae (fun i ω => Y i ω j * Y i ω l) ((hc j).integrable_mul (hc l))
      (fun i i' hii' => (hind.comp (fun _ x => x j * x l) fun _ => hm).indepFun hii')
      fun i => (hid i).comp hm
  filter_upwards [hA, ae_all_iff.2 fun j => ae_all_iff.2 (hB j)] with ω hω1 hω2
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk]
  rw [charFun_multivariateGaussian hS, inner_zero_right, dotProduct_covMatrix_mulVec h2 t]
  convert tendsto_charFun_bootMeanLaw (y := fun i => Y i ω) hω1
    (fun j l => by simpa only [smul_eq_mul] using hω2 j l) t using 3
  push_cast
  ring

end Euclidean

end EmpiricalProcess
