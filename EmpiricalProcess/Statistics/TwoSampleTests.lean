/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CriticalValues
import EmpiricalProcess.Statistics.Permutation
import EmpiricalProcess.Statistics.TwoSample
import EmpiricalProcess.Donsker.Unions

/-!
# Critical values and consistency of the two-sample and independence tests

van der Vaart and Wellner (2023), §3.8 (pp. 506–510) and §3.9 (p. 514).

## Main results

* `permCritVal_eq_upperQuantile`: the permutation critical value (3.8.3) is the upper
  `α`-quantile of the permutation law of the statistic.
* `ksStat`, `ksStat_eq_iSup`: the two-sample Kolmogorov–Smirnov statistic
  `D_{m,n} = √(mn/N) ‖ℙ_m − ℚ_n‖_𝓕` of a pooled sample, written as
  `(1 − λ_N)^{-1/2} ‖√m(ℙ_m − ℍ_N)‖_𝓕` (p. 509); `permCritVal_ksStat`: its permutation critical
  value is `(1 − λ_N)^{-1/2}` times the upper `α`-quantile of the law of the norm of the
  permutation process `√m(ℙ̃_{m,N} − ℍ_N)` (`permLawLInf`).
* `ae_tendsto_permCritVal_ksStat`, `tendstoOuterProb_permCritVal_ksStat` (p. 509, "`c̃_{m,n} → c_H`
  in probability and almost surely"): if the permutation laws converge conditionally (the
  conclusions of Theorems 3.8.1 and 3.8.2 in `EmpiricalProcess.Statistics.CombinatorialCLT`) and
  the limit of the norm crosses `α` strictly at `c`, then `c̃_{m,n} → (1 − λ)^{-1/2} c`.
* `tendsto_sqrt_mul_div_add_atTop`, `twoSampleProc_add_smul_apply`,
  `tendsto_measure_norm_twoSampleProc_add_smul_le` (p. 507, "`D_{m,n} → ∞` in probability if
  `‖P − Q‖_𝓕 > 0`") and `tendsto_measure_ks_le_critVal` (consistency of the
  Kolmogorov–Smirnov test with any critical values bounded in outer probability, p. 507).
* `ksStat_append_eq_norm`: `D_{m,n}` of the pooled sample is `‖twoSampleProc + √(mn/N)(P − Q)‖`;
  `tendsto_measure_ksStat_le_permCritVal`: consistency of the permutation test.
* `ae_tendsto_permCritVal_ksStat_empty`: a degenerate non-vacuity example for the convergence of
  the permutation critical values (empty class).
* Non-vacuity: `tendsto_measure_ks_le_critVal_monotoneUnitClass` (any `P`, `Q` on `ℝ`, the
  monotone class) and `tendsto_measure_indepStat_le_critVal_of_finite` (finite bounded classes,
  any `H`).
* `indepProc_add_smul_apply`, `tendsto_measure_norm_indepProc_add_smul_le` (p. 514,
  "`Kₙ → ∞` in probability … `‖H − P × Q‖_{𝓕×𝓖} > 0`") and
  `tendsto_measure_indepStat_le_critVal` (consistency of the independence test, p. 516).

## Deviations from the book

* The statistics under alternatives are written as `‖𝕏 + a d‖` with `𝕏` the centered process
  (`twoSampleProc`, `indepProc`) and `d ∈ ℓ^∞` the drift (`P − Q` on `𝓕`, `H − P × Q` on
  `𝓕 × 𝓖`), assumed bounded; `twoSampleProc_add_smul_apply` and `indepProc_add_smul_apply`
  identify `𝕏 + a d` with the book's `√(mn/N)(ℙ_m − ℚ_n)` and `√n(ℍₙ − ℙₙ × ℚₙ)`.
* The limit condition for the critical values is `IsStrictUpperQuantile` (see
  `EmpiricalProcess.Statistics.CriticalValues`); the book's positive density of `‖𝔾_H‖_𝓕` is
  not formalized.
* `ksStat` uses an envelope `G` to place the process in `ℓ^∞(𝓕)`, as the permutation process
  of `EmpiricalProcess.Statistics.Permutation` does.

## Related

The two-sample bootstrap statistic `D̂_{m,n}` (p. 511), its critical values `ĉ_{m,n}` and the
bootstrap test are in `EmpiricalProcess.Statistics.TwoSampleBootstrapTests`.

The consistency of the permutation test (`tendsto_measure_ksStat_le_permCritVal`) takes the
conditional convergence of the permutation laws on the canonical two-sample space as a
hypothesis here; it is discharged (with the `H`-Brownian bridge limit constructed) in
`tendsto_measure_ksStat_le_permCritVal_of_donsker`
(`EmpiricalProcess.Statistics.TwoSampleAlternatives`).

## Not formalized

* The absolute continuity of the norm of a tight Gaussian process. It is not needed: the strict
  crossing of `‖𝔾_H‖_𝓕` is derived from Corollary A.2.10 in
  `EmpiricalProcess.Statistics.GaussianUpperQuantile`, and the permutation theorems are
  instantiated, under the null hypothesis, in
  `EmpiricalProcess.Statistics.TwoSampleCriticalValuesNull` (with a non-degenerate example)
  and under alternatives in `EmpiricalProcess.Statistics.TwoSampleAlternatives`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### The permutation critical value as an upper quantile -/

section PermQuantile

open Classical in
/-- The tail of a uniform law on `ℝ`: `unifLaw f (t, ∞) = #{w : t < f w} / #W`. -/
theorem unifLaw_Ioi {W : Type*} [Fintype W] (f : W → ℝ) (t : ℝ) :
    unifLaw f (Ioi t) = (Fintype.card W : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun w => t < f w).card : ℝ≥0∞) := by
  simp only [unifLaw, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply' _ measurableSet_Ioi, smul_eq_mul, indicator_apply, mem_Ioi,
    Pi.one_apply, Finset.sum_boole]

variable {𝒳 : Type*} {N : ℕ}

open Classical in
/-- **The permutation critical value is an upper quantile** (3.8.3), p. 509: for `α ≥ 0`,
`c̃(z) = upperQuantile (law of T(z ∘ R)) α` with `R` uniform on the permutations. -/
theorem permCritVal_eq_upperQuantile (T : (Fin N → 𝒳) → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (z : Fin N → 𝒳) :
    permCritVal T α z = upperQuantile (unifLaw fun σ : Equiv.Perm (Fin N) => T (z ∘ σ)) α := by
  unfold permCritVal upperQuantile
  congr 1
  ext t
  simp only [mem_ofPred_eq, unifLaw_Ioi]
  set K : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => t < T (z ∘ σ)).card
  set C : ℕ := Fintype.card (Equiv.Perm (Fin N))
  have hC : (C : ℝ≥0∞) ≠ 0 := by simp [C, Fintype.card_ne_zero]
  rw [ENNReal.inv_mul_le_iff hC (ENNReal.natCast_ne_top C), ← ENNReal.ofReal_natCast C,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast K,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hα), mul_comm]

end PermQuantile

/-! ### The Kolmogorov–Smirnov statistic of a pooled sample -/

section KS

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The two-sample Kolmogorov–Smirnov statistic** of a pooled sample
`z = (x₁, …, x_m, y₁, …, y_n)` (§3.8, pp. 506, 509):
`D_{m,n}(z) = (1 − λ_N)^{-1/2} ‖√m(ℙ_m − ℍ_N)‖_𝓕` with `λ_N = m/N`, which equals
`√(mn/N) ‖ℙ_m − ℚ_n‖_𝓕` (`ksStat_eq_iSup`). The envelope `G` places the process in
`ℓ^∞(𝓕)`. -/
noncomputable def ksStat (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (m n : ℕ) (z : Fin (m + n) → 𝒳) :
    ℝ :=
  (√(1 - (m : ℝ) / (m + n)))⁻¹ * ‖resampleProcLInf hG z (Fin.castLE (Nat.le_add_right m n))‖

/-- `D_{m,n}(z) = sup_{f ∈ 𝓕} |√(mn/N)(ℙ_m f − ℚ_n f)|` (p. 506). -/
theorem ksStat_eq_iSup (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (z : Fin (m + n) → 𝒳) :
    ksStat hG m n z = ⨆ f : 𝓕, |√((m : ℝ) * n / (m + n)) *
      ((m : ℝ)⁻¹ * ∑ i : Fin m, (f : 𝒳 → ℝ) (z (Fin.castAdd n i)) -
        (n : ℝ)⁻¹ * ∑ j : Fin n, (f : 𝒳 → ℝ) (z (Fin.natAdd m j)))| := by
  rw [ksStat, lp.norm_eq_ciSup, Real.mul_iSup_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  congr 1
  funext f
  have h := sqrt_mul_permMean_sub_eq hm hn z 1 (f : 𝒳 → ℝ)
  simp only [Equiv.Perm.coe_one, id] at h
  rw [h, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), Real.norm_eq_abs,
    resampleProcLInf_apply]

/-- Permuting the pooled sample permutes the resampling indices. -/
theorem resampleProcLInf_comp_perm (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ}
    (z : Fin N → 𝒳) (σ : Equiv.Perm (Fin N)) (J : Fin k → Fin N) :
    resampleProcLInf hG (z ∘ σ) J = resampleProcLInf hG z (fun j => σ (J j)) := by
  ext f
  simp only [resampleProcLInf_apply, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (f : 𝒳 → ℝ) (z i))]

/-- The statistic at a permuted pooled sample: `D_{m,n}(z ∘ σ) = (1 − λ_N)^{-1/2}
‖√m(ℙ̃_{m,N} − ℍ_N)‖_𝓕` at `σ` (p. 509). -/
theorem ksStat_comp_perm (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (m n : ℕ) (z : Fin (m + n) → 𝒳)
    (σ : Equiv.Perm (Fin (m + n))) :
    ksStat hG m n (z ∘ σ) = (√(1 - (m : ℝ) / (m + n)))⁻¹ *
      ‖resampleProcLInf hG z (fun j : Fin m => σ (Fin.castLE (Nat.le_add_right m n) j))‖ := by
  rw [ksStat, resampleProcLInf_comp_perm]

/-- **The permutation critical value of the Kolmogorov–Smirnov test** (3.8.3), p. 509: for
`α ≥ 0` and `n > 0`, `c̃_{m,n}(z) = (1 − λ_N)^{-1/2} · upperQuantile (L ∘ ‖·‖⁻¹) α`, where `L`
is the law of the permutation process `√m(ℙ̃_{m,N} − ℍ_N)` (`permLawLInf`). -/
theorem permCritVal_ksStat (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα : 0 ≤ α) (z : Fin (m + n) → 𝒳) :
    permCritVal (ksStat hG m n) α z = (√(1 - (m : ℝ) / (m + n)))⁻¹ *
      upperQuantile ((permLawLInf hG z (Nat.le_add_right m n)).map (‖·‖)) α := by
  have hs : 0 < (√(1 - (m : ℝ) / (m + n)))⁻¹ := by
    have : (m : ℝ) / (m + n) < 1 := by
      rw [div_lt_one (by positivity)]; exact lt_add_of_pos_right _ (Nat.cast_pos.2 hn)
    exact inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  rw [permCritVal_eq_upperQuantile _ hα, ← upperQuantile_map_const_mul _ _ hs, permLawLInf,
    map_unifLaw _ continuous_norm.measurable, map_unifLaw _ (measurable_const_mul _)]
  congr 2
  funext σ
  simp only [Function.comp_apply, ksStat_comp_perm]

/-- Deterministic scalars times a sequence converging in outer probability to a constant. -/
theorem tendstoOuterProb_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    {l : Filter ι} {s : ι → ℝ} {s₀ : ℝ} (hs : Tendsto s l (𝓝 s₀)) {q : ι → Ω → ℝ} {c : ℝ}
    (hq : TendstoOuterProb μ q l fun _ => c) :
    TendstoOuterProb μ (fun i ω => s i * q i ω) l fun _ => s₀ * c := by
  intro ε hε
  set a : ℝ := |s₀| + 1
  have ha : 0 < a := by positivity
  have hev1 : ∀ᶠ i in l, |s i| < a := by
    have := (continuous_abs.tendsto s₀).comp hs
    exact this.eventually (gt_mem_nhds (lt_add_one _))
  have hev2 : ∀ᶠ i in l, |s i - s₀| * |c| < ε / 2 := by
    have : Tendsto (fun i => |s i - s₀| * |c|) l (𝓝 0) := by
      have h0 : Tendsto (fun i => s i - s₀) l (𝓝 0) := by
        simpa using hs.sub_const s₀
      simpa using (continuous_abs.tendsto 0 |>.comp h0).mul_const |c|
    exact this.eventually (gt_mem_nhds (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hq (ε / 2 / a) (div_pos (half_pos hε) ha)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hev1, hev2] with i h1 h2
  refine measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  by_contra hle
  push Not at hle
  have hdec : s i * q i ω - s₀ * c = s i * (q i ω - c) + (s i - s₀) * c := by ring
  have hb : |s i| * |q i ω - c| ≤ a * (ε / 2 / a) :=
    mul_le_mul h1.le hle (abs_nonneg _) ha.le
  rw [mul_div_cancel₀ _ ha.ne'] at hb
  have := abs_add_le (s i * (q i ω - c)) ((s i - s₀) * c)
  rw [abs_mul, abs_mul] at this
  rw [hdec] at hω
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → 𝒳}
  {ι : Type*} {l : Filter ι} {m n : ι → ℕ}

/-- The scale `(1 − m/N)^{-1/2} → (1 − r)^{-1/2}` for `r < 1`. -/
theorem tendsto_inv_sqrt_one_sub_div {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr1 : r < 1) :
    Tendsto (fun i => (√(1 - (m i : ℝ) / (m i + n i)))⁻¹) l (𝓝 (√(1 - r))⁻¹) := by
  have h1 : Tendsto (fun i => √(1 - (m i : ℝ) / (m i + n i))) l (𝓝 (√(1 - r))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hr)
  exact h1.inv₀ (Real.sqrt_pos.2 (by linarith)).ne'

/-- **Convergence of the permutation critical values, almost surely** (p. 509): if the
permutation laws of `√m(ℙ̃_{m,N} − ℍ_N)` converge to `ν` in `d_BL` for almost every data
sequence (Theorem 3.8.2; `ae_tendsto_dBL_permLawLInf_of_donsker_hajek` with `k = m`), `n > 0`
eventually, `m/N → r < 1`, and the law of `‖·‖` under `ν` crosses `α` strictly at `c`, then
`c̃_{m,n} → (1 − r)^{-1/2} c` almost surely. In the book's setting `ν` is the law of
`√(1 − λ) 𝔾_H` and `r = λ`, so `c = √(1 − λ) c_H` with `c_H` the upper `α`-quantile of
`‖𝔾_H‖_𝓕`, and the limit is `c_H`.

Non-vacuity: the hypothesis `h` is the conclusion of the permutation theorems, whose hypotheses
are shown satisfiable there; the strict crossing of `‖·‖` under `ν` holds for every tight
centered Gaussian `ν` and `α ∈ (0, 1)` by Corollary A.2.10
(`isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`). A degenerate example is
`ae_tendsto_permCritVal_ksStat_empty` (empty class); a non-degenerate one is
`tendsto_critVal_ratHalfLine`. -/
theorem ae_tendsto_permCritVal_ksStat (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hn : ∀ᶠ i in l, 0 < n i) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    (hr1 : r < 1) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : ∀ᵐ ω ∂μ, Tendsto (fun i => dBL (permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))
        (Nat.le_add_right (m i) (n i))) ν) l (𝓝 0))
    {α c : ℝ} (hα : 0 ≤ α) (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => permCritVal (ksStat hG (m i) (n i)) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        (𝓝 ((√(1 - r))⁻¹ * c)) := by
  filter_upwards [ae_tendsto_dBL_map h (lipschitzWith_one_norm (E := LInf 𝓕))
    continuous_norm.measurable] with ω hω
  have hq := tendsto_upperQuantile_of_tendsto_dBL (α := α) hc hω
  refine ((tendsto_inv_sqrt_one_sub_div hr hr1).mul hq).congr' ?_
  filter_upwards [hn] with i hi
  rw [permCritVal_ksStat hG hi hα]

/-- **Convergence of the permutation critical values in outer probability** (p. 509): the
same as `ae_tendsto_permCritVal_ksStat` from conditional convergence in outer probability
(Theorem 3.8.1; `condWeakConvOuterProb_permLawLInf_of_donsker_hajek` with `k = m`).
Non-vacuity: as for `ae_tendsto_permCritVal_ksStat`; the degenerate example with an empty class
(`permLawLInf = δ₀ = ν`, `δ₀` crossing `α ∈ (0, 1)` strictly at `0`) is
`ae_tendsto_permCritVal_ksStat_empty`. -/
theorem tendstoOuterProb_permCritVal_ksStat (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hn : ∀ᶠ i in l, 0 < n i) {r : ℝ} (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r))
    (hr1 : r < 1) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : CondWeakConvOuterProb μ (fun i ω => permLawLInf hG
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))
        (Nat.le_add_right (m i) (n i))) l ν)
    {α c : ℝ} (hα : 0 ≤ α) (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) :
    TendstoOuterProb μ (fun i ω => permCritVal (ksStat hG (m i) (n i)) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l
        fun _ => (√(1 - r))⁻¹ * c := by
  have hq := (h.map (lipschitzWith_one_norm (E := LInf 𝓕))
    continuous_norm.measurable).tendstoOuterProb_upperQuantile (α := α) hc
  have hsq := tendstoOuterProb_const_mul (tendsto_inv_sqrt_one_sub_div hr hr1) hq
  intro ε hε
  refine (hsq ε hε).congr' ?_
  filter_upwards [hn] with i hi
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [permCritVal_ksStat hG hi hα]

omit [MeasurableSpace Ω] in
/-- On the empty class every law on `ℓ^∞(∅)` is `δ₀`, so `d_BL` between probability measures
vanishes. -/
theorem dBL_eq_zero_of_empty (μ₁ μ₂ : Measure (LInf (∅ : Set (𝒳 → ℝ))))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] : dBL μ₁ μ₂ = 0 := by
  have hsub : ∀ x : LInf (∅ : Set (𝒳 → ℝ)), x = 0 := fun x =>
    lp.ext (funext fun i => absurd i.2 (Set.notMem_empty _))
  refine le_antisymm (Real.iSup_le (fun f => ?_) le_rfl) (dBL_nonneg _ _)
  have hf : f.1 = fun _ => f.1 0 := funext fun x => by rw [hsub x]
  rw [hf, integral_const, integral_const]
  simp

/-- **Degenerate non-vacuity of the convergence of permutation critical values**: for the empty
class, `0 < α < 1`, `n > 0` eventually and `m/N → r < 1`, the hypotheses of
`ae_tendsto_permCritVal_ksStat` hold with `ν = δ₀` (`ν ∘ ‖·‖⁻¹ = δ₀` crosses `α` strictly at
`0`), and `c̃_{m,n} → 0` almost surely. -/
theorem ae_tendsto_permCritVal_ksStat_empty
    (hG : ∀ f ∈ (∅ : Set (𝒳 → ℝ)), ∀ z, |f z| ≤ G z) (hn : ∀ᶠ i in l, 0 < n i) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr1 : r < 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => permCritVal (ksStat hG (m i) (n i)) α
      (Fin.append (fun j : Fin (m i) => X j ω) (fun j : Fin (n i) => Y j ω))) l (𝓝 0) := by
  have hc : IsStrictUpperQuantile
      ((Measure.dirac (0 : LInf (∅ : Set (𝒳 → ℝ)))).map (‖·‖)) α 0 := by
    rw [Measure.map_dirac' continuous_norm.measurable, norm_zero]
    exact isStrictUpperQuantile_dirac_zero hα0 hα1
  have := ae_tendsto_permCritVal_ksStat (μ := μ) (X := X) (Y := Y) hG hn hr hr1
    (ν := Measure.dirac 0) (Eventually.of_forall fun ω => by
      simp only [dBL_eq_zero_of_empty]; exact tendsto_const_nhds) hα0.le hc
  simpa using this

end KS

/-! ### Divergence under alternatives and consistency -/

section TwoSampleDivergence

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {𝓕 : Set (𝒳 → ℝ)}

/-- `√(mn/(m + n)) → ∞` as `m, n → ∞`, along any filter. -/
theorem tendsto_sqrt_mul_div_add_atTop {ι : Type*} {l : Filter ι} {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun i => √((m i : ℝ) * n i / (m i + n i))) l atTop := by
  refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop.2 fun b => ?_)
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * |b| + 1)
  filter_upwards [hm.eventually_ge_atTop k, hn.eventually_ge_atTop k] with i hmi hni
  have hm' : (k : ℝ) ≤ m i := Nat.cast_le.2 hmi
  have hn' : (k : ℝ) ≤ n i := Nat.cast_le.2 hni
  have hb := le_abs_self b
  have hpos : (0 : ℝ) < m i + n i := by linarith [abs_nonneg b]
  rw [le_div_iff₀ hpos]
  nlinarith [abs_nonneg b]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- **The Kolmogorov–Smirnov process under an alternative** (p. 506): if `d ∈ ℓ^∞(𝓕)` is
`f ↦ Pf − Qf`, then `twoSampleProc + √(mn/N) d` at `f` is `√(mn/N)(ℙ_m f − ℚ_n f)`; its norm
is `D_{m,n}`. -/
theorem twoSampleProc_add_smul_apply (hBP : IsPointwiseCenteredBounded P 𝓕)
    (hBQ : IsPointwiseCenteredBounded Q 𝓕) {d : LInf 𝓕}
    (hd : ∀ f : 𝓕, d f = (∫ z, (f : 𝒳 → ℝ) z ∂P) - ∫ z, (f : 𝒳 → ℝ) z ∂Q) (m n : ℕ)
    (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) (f : 𝓕) :
    (twoSampleProc hBP hBQ m n ω + √((m : ℝ) * n / (m + n)) • d) f =
      √((m : ℝ) * n / (m + n)) * ((m : ℝ)⁻¹ * ∑ i : Fin m, (f : 𝒳 → ℝ) (ω.1 i) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, (f : 𝒳 → ℝ) (ω.2 i)) := by
  rw [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    twoSampleProc_apply, hd]
  ring

/-- **`D_{m,n} → ∞` in probability under alternatives** (p. 507): if the two-sample process
converges weakly to a tight law (e.g. `weakConv_twoSampleProc` when `𝓕` is `P`- and
`Q`-Donsker), `m, n → ∞`, and `‖P − Q‖_𝓕 > 0` (`d` as in `twoSampleProc_add_smul_apply`, any
`d` with `‖d‖ > 0` is allowed), then `P*(D_{m,n} ≤ M) → 0` for every `M`. -/
theorem tendsto_measure_norm_twoSampleProc_add_smul_le (hBP : IsPointwiseCenteredBounded P 𝓕)
    (hBQ : IsPointwiseCenteredBounded Q 𝓕) {ι : Type*} {l : Filter ι} {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
      (fun i ω => twoSampleProc hBP hBQ (m i) (n i) ω) l ν)
    {d : LInf 𝓕} (hd : 0 < ‖d‖) (M : ℝ) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ‖twoSampleProc hBP hBQ (m i) (n i) ω +
        √((m i : ℝ) * n i / (m i + n i)) • d‖ ≤ M}) l (𝓝 0) :=
  tendsto_measure_norm_add_smul_le (hw.asymptoticallyTight_of_isTight htν)
    (tendsto_sqrt_mul_div_add_atTop hm hn) hd M

/-- **Consistency of the Kolmogorov–Smirnov test** (p. 507): under the hypotheses of
`tendsto_measure_norm_twoSampleProc_add_smul_le`, for any critical values `ĉ` bounded in outer
probability (e.g. convergent ones: `TendstoOuterProb.boundedInOuterProb`),
`P*(D_{m,n} ≤ ĉ_{m,n}) → 0`. -/
theorem tendsto_measure_ks_le_critVal (hBP : IsPointwiseCenteredBounded P 𝓕)
    (hBQ : IsPointwiseCenteredBounded Q 𝓕) {ι : Type*} {l : Filter ι} {m n : ι → ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
      (fun i ω => twoSampleProc hBP hBQ (m i) (n i) ω) l ν)
    {d : LInf 𝓕} (hd : 0 < ‖d‖) {ĉ : ι → (ℕ → 𝒳) × (ℕ → 𝒳) → ℝ}
    (hĉ : BoundedInOuterProb ((canonLaw P).prod (canonLaw Q)) ĉ l) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ‖twoSampleProc hBP hBQ (m i) (n i) ω +
        √((m i : ℝ) * n i / (m i + n i)) • d‖ ≤ ĉ i ω}) l (𝓝 0) :=
  tendsto_measure_le_of_tendsto_atTop
    (tendsto_measure_norm_twoSampleProc_add_smul_le hBP hBQ hm hn htν hw hd) hĉ

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- **The pooled-sample statistic is the norm of the drifted two-sample process** (p. 506):
for `m, n > 0`, an envelope `G` of `𝓕` and `d = P − Q` on `𝓕`,
`D_{m,n}(x₁, …, x_m, y₁, …, y_n) = ‖twoSampleProc + √(mn/N) d‖_𝓕`. -/
theorem ksStat_append_eq_norm {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hBP : IsPointwiseCenteredBounded P 𝓕) (hBQ : IsPointwiseCenteredBounded Q 𝓕) {d : LInf 𝓕}
    (hd : ∀ f : 𝓕, d f = (∫ z, (f : 𝒳 → ℝ) z ∂P) - ∫ z, (f : 𝒳 → ℝ) z ∂Q) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) :
    ksStat hG m n (Fin.append (fun j : Fin m => ω.1 j) (fun j : Fin n => ω.2 j)) =
      ‖twoSampleProc hBP hBQ m n ω + √((m : ℝ) * n / (m + n)) • d‖ := by
  rw [ksStat_eq_iSup hG hm hn, lp.norm_eq_ciSup]
  congr 1
  funext f
  rw [Real.norm_eq_abs, twoSampleProc_add_smul_apply hBP hBQ hd]
  simp only [Fin.append_left, Fin.append_right]

/-- **Consistency of the permutation Kolmogorov–Smirnov test** (pp. 507, 509–510): on the
canonical two-sample space, if the two-sample process converges weakly to a tight law, `m, n →
∞`, `m/N → r < 1`, `‖P − Q‖_𝓕 > 0`, and the permutation laws converge conditionally in outer
probability to `ν` with `ν ∘ ‖·‖⁻¹` crossing `α ≥ 0` strictly, then
`P*(D_{m,n} ≤ c̃_{m,n}) → 0`. -/
theorem tendsto_measure_ksStat_le_permCritVal {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hBP : IsPointwiseCenteredBounded P 𝓕) (hBQ : IsPointwiseCenteredBounded Q 𝓕) {ι : Type*}
    {l : Filter ι} {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) (hr1 : r < 1)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (htL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hw : WeakConv (fun _ : ι => (canonLaw P).prod (canonLaw Q))
      (fun i ω => twoSampleProc hBP hBQ (m i) (n i) ω) l L)
    {d : LInf 𝓕} (hd : ∀ f : 𝓕, d f = (∫ z, (f : 𝒳 → ℝ) z ∂P) - ∫ z, (f : 𝒳 → ℝ) z ∂Q)
    (hd0 : 0 < ‖d‖) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : CondWeakConvOuterProb ((canonLaw P).prod (canonLaw Q)) (fun i ω => permLawLInf hG
      (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))
        (Nat.le_add_right (m i) (n i))) l ν)
    {α c : ℝ} (hα : 0 ≤ α) (hc : IsStrictUpperQuantile (ν.map (‖·‖)) α c) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ksStat hG (m i) (n i) (Fin.append (fun j : Fin (m i) => ω.1 j)
        (fun j : Fin (n i) => ω.2 j)) ≤ permCritVal (ksStat hG (m i) (n i)) α
          (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))}) l (𝓝 0) := by
  have hcrit : TendstoOuterProb ((canonLaw P).prod (canonLaw Q))
      (fun i ω => permCritVal (ksStat hG (m i) (n i)) α
        (Fin.append (fun j : Fin (m i) => ω.1 j) (fun j : Fin (n i) => ω.2 j))) l
        fun _ => (√(1 - r))⁻¹ * c :=
    tendstoOuterProb_permCritVal_ksStat (μ := (canonLaw P).prod (canonLaw Q))
      (X := fun j (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => ω.1 j)
      (Y := fun j (ω : (ℕ → 𝒳) × (ℕ → 𝒳)) => ω.2 j) (l := l) (m := m) (n := n) (ν := ν)
      hG (hn.eventually_gt_atTop 0) hr hr1 h hα hc
  refine (tendsto_measure_ks_le_critVal hBP hBQ hm hn htL hw hd0
    hcrit.boundedInOuterProb).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with i hmi hni
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [ksStat_append_eq_norm hG hBP hBQ hd hmi hni]

/-- **Non-vacuity of the consistency of the Kolmogorov–Smirnov test** (an analogue of
Example 3.8.4, p. 509): for any laws `P`, `Q` on `ℝ`, the class of monotone functions
`ℝ → [0, 1]`, any `m, n → ∞` with `m/N` convergent, any `d` with `‖d‖ > 0` (e.g. `P − Q` on the
class when `P ≠ Q`) and any critical values bounded in outer probability,
`P*(D_{m,n} ≤ ĉ_{m,n}) → 0`. -/
theorem tendsto_measure_ks_le_critVal_monotoneUnitClass (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ι : Type*} {l : Filter ι} [l.NeBot]
    {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (m i : ℝ) / (m i + n i)) l (𝓝 r)) {d : LInf monotoneUnitClass}
    (hd : 0 < ‖d‖) {ĉ : ι → (ℕ → ℝ) × (ℕ → ℝ) → ℝ}
    (hĉ : BoundedInOuterProb ((canonLaw P).prod (canonLaw Q)) ĉ l) :
    Tendsto (fun i => (canonLaw P).prod (canonLaw Q)
      {ω | ‖twoSampleProc (isPointwiseCenteredBounded_monotoneUnitClass P)
          (isPointwiseCenteredBounded_monotoneUnitClass Q) (m i) (n i) ω +
        √((m i : ℝ) * n i / (m i + n i)) • d‖ ≤ ĉ i ω}) l (𝓝 0) := by
  obtain ⟨ν, hν, htν, hw, -⟩ := weakConv_twoSampleProc_monotoneUnitClass P Q hm hn hr
  exact tendsto_measure_ks_le_critVal _ _ hm hn htν hw hd hĉ

end TwoSampleDivergence

section IndependenceDivergence

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {H : Measure (𝒳 × 𝒴)}
  [IsProbabilityMeasure H] {𝓕 : Set (𝒳 → ℝ)} {𝓖 : Set (𝒴 → ℝ)}

/-- **The independence statistic under an alternative** (p. 514): if `δ ∈ ℓ^∞(𝓕 × 𝓖)` is
`(f, g) ↦ H(f × g) − Pf Qg` (marginal means under `H`), then `ℤₙ + √n δ` at `(f, g)` is
`√n(ℍₙ(f × g) − ℙₙ f ℚₙ g)`; its norm is `Kₙ`. -/
theorem indepProc_add_smul_apply (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) {δ : LInf (𝓕 × 𝓖)}
    (hδ : ∀ p : 𝓕 × 𝓖, δ p = (∫ z, (p.1 : 𝒳 → ℝ) z.1 * (p.2 : 𝒴 → ℝ) z.2 ∂H) -
      (∫ z, (p.1 : 𝒳 → ℝ) z.1 ∂H) * ∫ z, (p.2 : 𝒴 → ℝ) z.2 ∂H) {n : ℕ}
    (y : Fin n → 𝒳 × 𝒴) (p : 𝓕 × 𝓖)
    (hf : Integrable (fun z : 𝒳 × 𝒴 => (p.1 : 𝒳 → ℝ) z.1) H)
    (hg : Integrable (fun z : 𝒳 × 𝒴 => (p.2 : 𝒴 → ℝ) z.2) H)
    (hfg : Integrable (fun z : 𝒳 × 𝒴 => (p.1 : 𝒳 → ℝ) z.1 * (p.2 : 𝒴 → ℝ) z.2) H) :
    (indepProc hBC hBA hBB y + √(n : ℝ) • δ) p = √(n : ℝ) *
      ((n : ℝ)⁻¹ * ∑ i, (p.1 : 𝒳 → ℝ) (y i).1 * (p.2 : 𝒴 → ℝ) (y i).2 -
        ((n : ℝ)⁻¹ * ∑ i, (p.1 : 𝒳 → ℝ) (y i).1) * ((n : ℝ)⁻¹ * ∑ i, (p.2 : 𝒴 → ℝ) (y i).2)) := by
  rw [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    indepProc_apply hBC hBA hBB y p hf hg hfg, hδ]
  ring

/-- **`Kₙ → ∞` in probability under alternatives**, general form: if the independence processes
converge weakly to a tight law and `‖δ‖ > 0`, then `P*(‖ℤₙ + √n δ‖ ≤ M) → 0` for every `M`. -/
theorem tendsto_measure_norm_indepProc_add_smul_le_of_weakConv
    (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) {L : Measure (LInf (𝓕 × 𝓖))}
    [IsProbabilityMeasure L]
    (htL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 × 𝓖)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hW : WeakConv (fun _ : ℕ => canonLaw H)
      (fun n ω => indepProc hBC hBA hBB (fun i : Fin n => canonSample i ω)) atTop L)
    {δ : LInf (𝓕 × 𝓖)} (hδ : 0 < ‖δ‖) (M : ℝ) :
    Tendsto (fun n : ℕ => canonLaw H
      {ω | ‖indepProc hBC hBA hBB (fun i : Fin n => canonSample i ω) + √(n : ℝ) • δ‖ ≤ M})
      atTop (𝓝 0) :=
  tendsto_measure_norm_add_smul_le (hW.asymptoticallyTight_of_isTight htL)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hδ M

/-- **`Kₙ → ∞` in probability under alternatives** (p. 514): under the hypotheses of
`weakConv_indepProc` (Theorem 3.9.1) and `‖H − P × Q‖_{𝓕×𝓖} > 0` (`δ` as in
`indepProc_add_smul_apply`; any `δ` with `‖δ‖ > 0` is allowed), `P*(Kₙ ≤ M) → 0` for every
`M`. -/
theorem tendsto_measure_norm_indepProc_add_smul_le (hC : IsDonsker H (centeredProdClass H 𝓕 𝓖))
    (hA : IsDonsker H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonsker H (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) {δ : LInf (𝓕 × 𝓖)}
    (hδ : 0 < ‖δ‖) (M : ℝ) :
    Tendsto (fun n : ℕ => canonLaw H
      {ω | ‖indepProc hBC hBA hBB (fun i : Fin n => canonSample i ω) + √(n : ℝ) • δ‖ ≤ M})
      atTop (𝓝 0) := by
  obtain ⟨ν, hν, -, -, htW, hW⟩ := weakConv_indepProc hC hA hB hBC hBA hBB
  exact tendsto_measure_norm_indepProc_add_smul_le_of_weakConv hBC hBA hBB htW hW hδ M

/-- **Consistency of the independence test** (pp. 514, 516): under the hypotheses of
`tendsto_measure_norm_indepProc_add_smul_le`, for any critical values bounded in outer
probability (e.g. the bootstrap critical values `ĉₙ`, once they converge),
`P*(Kₙ ≤ ĉₙ) → 0`. -/
theorem tendsto_measure_indepStat_le_critVal (hC : IsDonsker H (centeredProdClass H 𝓕 𝓖))
    (hA : IsDonsker H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hB : IsDonsker H (liftSndClass (𝒳 := 𝒳) 𝓖))
    (hBC : IsPointwiseCenteredBounded H (centeredProdClass H 𝓕 𝓖))
    (hBA : IsPointwiseCenteredBounded H (liftFstClass (𝒴 := 𝒴) 𝓕))
    (hBB : IsPointwiseCenteredBounded H (liftSndClass (𝒳 := 𝒳) 𝓖)) {δ : LInf (𝓕 × 𝓖)}
    (hδ : 0 < ‖δ‖) {ĉ : ℕ → (ℕ → 𝒳 × 𝒴) → ℝ} (hĉ : BoundedInOuterProb (canonLaw H) ĉ atTop) :
    Tendsto (fun n : ℕ => canonLaw H
      {ω | ‖indepProc hBC hBA hBB (fun i : Fin n => canonSample i ω) + √(n : ℝ) • δ‖ ≤ ĉ n ω})
      atTop (𝓝 0) :=
  tendsto_measure_le_of_tendsto_atTop
    (tendsto_measure_norm_indepProc_add_smul_le hC hA hB hBC hBA hBB hδ) hĉ

/-- **Non-vacuity of the consistency of the independence test**: for finite classes of
measurable functions bounded by a constant, not both empty, every law `H` on `𝒳 × 𝒴`, every
`δ` with `‖δ‖ > 0` (e.g. `H − P × Q` on `𝓕 × 𝓖` under an alternative detected by the classes)
and all critical values bounded in outer probability, `P*(‖ℤₙ + √n δ‖ ≤ ĉₙ) → 0`. -/
theorem tendsto_measure_indepStat_le_critVal_of_finite [Nonempty (indepUnionClass 𝓕 𝓖)]
    (hF : 𝓕.Finite) (hG : 𝓖.Finite) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hGm : ∀ g ∈ 𝓖, Measurable g) {C : ℝ} (hFC : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ C)
    (hGC : ∀ g ∈ 𝓖, ∀ y, |g y| ≤ C) {δ : LInf (𝓕 × 𝓖)} (hδ : 0 < ‖δ‖)
    {ĉ : ℕ → (ℕ → 𝒳 × 𝒴) → ℝ} (hĉ : BoundedInOuterProb (canonLaw H) ĉ atTop) :
    Tendsto (fun n : ℕ => canonLaw H
      {ω | ‖indepProc (isPointwiseCenteredBounded_centeredProdClass_of_envelope
            (integrable_const (μ := H) _) (indepUnionClass_bound hFC hGC))
          (isPointwiseCenteredBounded_liftFstClass_of_envelope
            (integrable_const (μ := H) _) (indepUnionClass_bound hFC hGC))
          (isPointwiseCenteredBounded_liftSndClass_of_envelope
            (integrable_const (μ := H) _) (indepUnionClass_bound hFC hGC))
          (fun i : Fin n => canonSample i ω) + √(n : ℝ) • δ‖ ≤ ĉ n ω}) atTop (𝓝 0) := by
  obtain ⟨ν, hν, -, -, htW, hW⟩ := weakConv_indepProc_of_finite (H := H) hF hG hFm hGm hFC hGC
  exact tendsto_measure_le_of_tendsto_atTop
    (tendsto_measure_norm_indepProc_add_smul_le_of_weakConv _ _ _ htW hW hδ) hĉ

end IndependenceDivergence

end EmpiricalProcess
