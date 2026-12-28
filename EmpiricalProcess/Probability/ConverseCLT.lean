/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Group.Convolution
import EmpiricalProcess.Statistics.KacDonskerConverse

/-!
# The converse of the central limit theorem

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.: the
converse of the central limit theorem invoked without proof in the proof of Lemma 2.3.9
(p. 177), and its consequences that the members of Donsker classes (p. 130) and of Kac classes
(§3.6.2, pp. 490–491) are square-integrable.

## Main results

For i.i.d. real `X₀, X₁, …` with `Sₙ = X₀ + ⋯ + X_{n−1}` (no moment or centring assumption, and
no separate measurability assumption: `IdentDistrib` includes a.e.-measurability):

* `memLp_two_of_measure_le`: if `P(|Sₙ| > M √n) ≤ δ` for all large `n`, for one `M` and one
  `δ < 1/2`, then `E X₀² < ∞`. With an explicit bound on the second moment of the
  symmetrization: `lintegral_sq_symmLaw_le_of_measure_le`.
* `memLp_two_of_stochBounded` (stochastic boundedness of `Sₙ/√n`, outer probabilities), and
  `memLp_two_of_stochBounded_partialSum` in the library's `partialSum` convention.
* `integral_eq_zero_of_stochBounded`, `stochBounded_of_memLp_two` and `stochBounded_iff`:
  `Sₙ/√n` is stochastically bounded if and only if `E X₀² < ∞` and `E X₀ = 0`.
* `memLp_two_and_integral_eq_zero_and_map_eq_gaussianReal_of_tendstoInDistribution`: if
  `Sₙ/√n ⇝ Y`, then `E X₀² < ∞`, `E X₀ = 0` and `Y ~ N(0, Var X₀)`.
* `IsDonsker.memLp_two`, `IsKac.memLp_two`: measurable members of `P`-Donsker and `P`-Kac
  classes are in `L₂(P)`.
* Versions of library theorems without the hypothesis `𝓕 ⊆ L₂(P)`, which follows from the
  results above: `IsDonsker.isDonskerL2'`, `isDonsker_iff_isDonskerL2'`,
  `IsDonsker.union'`, `IsDonsker.add'`, `IsDonsker.lpPointwiseClosure'`, `IsKac.isDonsker'`,
  `IsDonsker.isKac'`, `isKac_iff_isDonsker'`.

## Method

The book gives no proof.

Characteristic functions, without truncation or symmetrization of the sample. Let `φ` be the
characteristic function of `ν = 𝓛(X₀)` and `ν ∗ ν(−·)` (`symmLaw`) the law of `X₀ − X₀'`, whose
characteristic function is `|φ|²` (`charFun_symmLaw`). If `P(|Sₙ| > M√n) ≤ δ < 1/2`, then for
`t = √(1 − 2δ)/M`, `Re E e^{itSₙ/√n} ≥ (1 − 2δ)/2` (`half_one_sub_two_mul_le_integral_cos`), and
`E e^{itSₙ/√n} = φ(t/√n)ⁿ`; hence `|φ(t/√n)|^{2n}` is bounded below, so
`n (1 − |φ(t/√n)|²) = n ∫ (1 − cos(tx/√n)) d(ν ∗ ν(−·))` is bounded
(`nat_mul_one_sub_le_neg_log`). Since `1 − cos y ≥ y²/4` for `|y| ≤ 1`, the truncated second
moments of `ν ∗ ν(−·)` are bounded and monotone convergence gives `∫ x² d(ν ∗ ν(−·)) < ∞`
(`lintegral_sq_symmLaw_le_of_charFun`), whence `∫ x² dν < ∞` by Fubini
(`lintegral_sq_ne_top_of_symmLaw`). Mean zero and the Gaussian limit follow from the central
limit theorem (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`) applied to the
now square-integrable variables.

## Deviations

* The book needs only the implication "Donsker ⇒ `𝓕 ⊆ L₂(P)`"; here the converse is proved for
  real i.i.d. sums under the weakest form of stochastic boundedness used (a single `M` and an
  asymptotic tail level `δ < 1/2`; whether `1/2` is optimal is not addressed).
* Members of Donsker and Kac classes are assumed measurable. The theorems with primed names
  keep all other hypotheses of the unprimed library theorems (envelope, pointwise measurability,
  nonemptiness, bounded means).
* The sums use `Finset.range n` (indices `0, …, n − 1`), as in Mathlib's central limit theorem;
  `memLp_two_of_stochBounded_partialSum` bridges to the library's `partialSum` (`X₁ + ⋯ + Xₙ`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

/-! ### Deterministic estimates -/

section Deterministic

/-- `x²/4 ≤ 1 − cos x` for `|x| ≤ 1` (from the Taylor bound `Real.cos_bound`). -/
theorem sq_div_four_le_one_sub_cos {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 / 4 ≤ 1 - Real.cos x := by
  have h := (abs_le.1 (Real.cos_bound hx)).2
  have h2 : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
  have h4 : |x| ^ 4 ≤ x ^ 2 := by
    have : |x| ^ 4 = |x| ^ 2 * |x| ^ 2 := by ring
    rw [this, sq_abs]
    nlinarith [sq_nonneg x, sq_abs x]
  nlinarith

/-- The truncated form: `(s²/4) x² 1{|x| ≤ 1/s} ≤ 1 − cos(s x)` for `s > 0`. -/
theorem sq_mul_indicator_le_one_sub_cos {s : ℝ} (hs : 0 < s) (x : ℝ) :
    s ^ 2 / 4 * {y : ℝ | |y| ≤ s⁻¹}.indicator (fun y => y ^ 2) x ≤ 1 - Real.cos (s * x) := by
  by_cases hx : |x| ≤ s⁻¹
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ s⁻¹} from hx)]
    have hsx : |s * x| ≤ 1 := by
      rw [abs_mul, abs_of_pos hs]
      calc s * |x| ≤ s * s⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hs.ne'
    have := sq_div_four_le_one_sub_cos hsx
    calc s ^ 2 / 4 * x ^ 2 = (s * x) ^ 2 / 4 := by ring
      _ ≤ _ := this
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ s⁻¹} from hx), mul_zero, sub_nonneg]
    exact Real.cos_le_one _

/-- If `0 ≤ a` and `0 < b ≤ aⁿ`, then `n (1 − a) ≤ −log b`. -/
theorem nat_mul_one_sub_le_neg_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {n : ℕ}
    (hab : b ≤ a ^ n) : n * (1 - a) ≤ -Real.log b := by
  have h1 : a ≤ Real.exp (a - 1) := by linarith [Real.add_one_le_exp (a - 1)]
  have h2 : a ^ n ≤ Real.exp (n * (a - 1)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ ha h1 n
  have h3 : Real.log b ≤ n * (a - 1) :=
    (Real.log_le_iff_le_exp hb).2 (hab.trans h2)
  linarith

end Deterministic

/-! ### Characteristic functions on the line -/

section CharFun

/-- The real part of the characteristic function: `Re φ_μ(t) = ∫ cos(t x) dμ(x)`. -/
theorem re_charFun_eq_integral_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x, Real.cos (t * x) ∂μ := by
  rw [charFun_apply_real]
  have hi : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (Eventually.of_forall fun x => by
      rw [show (t : ℂ) * x = ((t * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp)
  have := integral_re hi
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  congr 1
  funext x
  rw [show (t : ℂ) * x = ((t * x : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- The symmetrization `μ ∗ μ(−·)` of a measure on the line: the law of `X − X'` for independent
`X, X'` with law `μ`. -/
noncomputable def symmLaw (μ : Measure ℝ) : Measure ℝ := μ ∗ μ.map Neg.neg

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (symmLaw μ) := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    inferInstance
  unfold symmLaw Measure.conv
  infer_instance

/-- The characteristic function of the symmetrization is `|φ_μ|²`. -/
theorem charFun_symmLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (symmLaw μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    inferInstance
  rw [symmLaw, charFun_conv]
  have hneg : μ.map Neg.neg = μ.map ((-1 : ℝ) * ·) := by
    congr 1; funext x; ring
  rw [hneg, charFun_map_mul, neg_one_mul, charFun_neg, Complex.mul_conj']
  push_cast
  rfl

/-- `∫ cos(t x) d(μ ∗ μ(−·)) = |φ_μ(t)|²`. -/
theorem integral_cos_symmLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ x, Real.cos (t * x) ∂symmLaw μ = ‖charFun μ t‖ ^ 2 := by
  rw [← re_charFun_eq_integral_cos, charFun_symmLaw, Complex.ofReal_re]

end CharFun

/-! ### The law-level core -/

section LawCore

/-- **Second moment of the symmetrization from the characteristic function.** If
`n (1 − |φ_ν(t/√n)|²) ≤ L` for all large `n` and some `t > 0`, then
`∫ x² d(ν ∗ ν(−·)) ≤ 4 L / t²`. -/
theorem lintegral_sq_symmLaw_le_of_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν] {t L : ℝ}
    (ht : 0 < t)
    (hL : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (1 - ‖charFun ν ((√(n : ℝ))⁻¹ * t)‖ ^ 2) ≤ L) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂symmLaw ν ≤ ENNReal.ofReal (4 * L / t ^ 2) := by
  set ρ := symmLaw ν
  have hmeasI : ∀ R : ℝ, Measurable ({y : ℝ | |y| ≤ R}.indicator fun y : ℝ => y ^ 2) := fun R =>
    (measurable_id.pow_const 2).indicator
      (measurableSet_le continuous_abs.measurable measurable_const)
  have htr : ∀ᶠ n : ℕ in atTop, ∫⁻ x, ENNReal.ofReal
      ({y : ℝ | |y| ≤ √(n : ℝ) / t}.indicator (fun y => y ^ 2) x) ∂ρ ≤
        ENNReal.ofReal (4 * L / t ^ 2) := by
    filter_upwards [hL, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    set s := (√(n : ℝ))⁻¹ * t with hs_def
    have hs : 0 < s := mul_pos (inv_pos.2 hsq) ht
    have hsinv : s⁻¹ = √(n : ℝ) / t := by
      rw [hs_def, mul_inv, inv_inv, div_eq_mul_inv]
    set g : ℝ → ℝ := {y : ℝ | |y| ≤ √(n : ℝ) / t}.indicator (fun y => y ^ 2) with hg_def
    have hgm : Measurable g := hmeasI _
    have hg0 : ∀ x, 0 ≤ g x := fun x => Set.indicator_nonneg (fun y _ => sq_nonneg y) x
    have hgb : ∀ x, g x ≤ (√(n : ℝ) / t) ^ 2 := by
      intro x
      by_cases hx : |x| ≤ √(n : ℝ) / t
      · rw [hg_def, Set.indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ √(n : ℝ) / t} from hx),
          ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) hx 2
      · rw [hg_def, Set.indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ √(n : ℝ) / t} from hx)]
        positivity
    have hgi : Integrable g ρ :=
      (integrable_const ((√(n : ℝ) / t) ^ 2)).mono' hgm.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgb x)
    have hcos : Integrable (fun x => Real.cos (s * x)) ρ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have h1 : s ^ 2 / 4 * ∫ x, g x ∂ρ ≤ 1 - ‖charFun ν s‖ ^ 2 := by
      rw [← integral_cos_symmLaw, ← integral_const_mul]
      calc ∫ x, s ^ 2 / 4 * g x ∂ρ ≤ ∫ x, (1 - Real.cos (s * x)) ∂ρ :=
            integral_mono (hgi.const_mul _) ((integrable_const _).sub hcos) fun x => by
              have := sq_mul_indicator_le_one_sub_cos hs x
              rwa [hsinv] at this
        _ = 1 - ∫ x, Real.cos (s * x) ∂ρ := by
            rw [integral_sub (integrable_const _) hcos, integral_const]
            simp
    have hns : (n : ℝ) * s ^ 2 = t ^ 2 := by
      rw [hs_def, mul_pow, inv_pow, Real.sq_sqrt hn0.le, ← mul_assoc, mul_inv_cancel₀ hn0.ne',
        one_mul]
    have h2 : ∫ x, g x ∂ρ ≤ 4 * L / t ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h1 hn0.le
      have h4 : (n : ℝ) * (s ^ 2 / 4 * ∫ x, g x ∂ρ) = t ^ 2 / 4 * ∫ x, g x ∂ρ := by
        rw [← hns]; ring
      nlinarith
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    exact ENNReal.ofReal_le_ofReal h2
  have hmono : Monotone fun (k : ℕ) (x : ℝ) =>
      ENNReal.ofReal ({y : ℝ | |y| ≤ (k : ℝ)}.indicator (fun y => y ^ 2) x) := by
    intro k l hkl x
    refine ENNReal.ofReal_le_ofReal (Set.indicator_le_indicator_of_subset ?_
      (fun y => sq_nonneg y) x)
    intro y (hy : |y| ≤ (k : ℝ))
    exact show |y| ≤ (l : ℝ) from hy.trans (Nat.cast_le.2 hkl)
  have hsup : ∀ x : ℝ, ⨆ k : ℕ, ENNReal.ofReal
      ({y : ℝ | |y| ≤ (k : ℝ)}.indicator (fun y => y ^ 2) x) = ENNReal.ofReal (x ^ 2) := by
    intro x
    refine le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal
      (Set.indicator_le_self' (fun y _ => sq_nonneg y) x)) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    refine le_iSup_of_le k (le_of_eq ?_)
    rw [Set.indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ (k : ℝ)} from hk)]
  calc ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ρ
      = ∫⁻ x, ⨆ k : ℕ, ENNReal.ofReal
          ({y : ℝ | |y| ≤ (k : ℝ)}.indicator (fun y => y ^ 2) x) ∂ρ := by simp_rw [hsup]
    _ = ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal
          ({y : ℝ | |y| ≤ (k : ℝ)}.indicator (fun y => y ^ 2) x) ∂ρ :=
        lintegral_iSup (fun k => ENNReal.measurable_ofReal.comp (hmeasI _)) hmono
    _ ≤ _ := iSup_le fun k => by
        obtain ⟨n, hn, hkn⟩ := (htr.and (eventually_ge_atTop ⌈((k : ℝ) * t) ^ 2⌉₊)).exists
        refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
          (Set.indicator_le_indicator_of_subset ?_ (fun y => sq_nonneg y) x)) hn
        intro y (hy : |y| ≤ (k : ℝ))
        show |y| ≤ √(n : ℝ) / t
        refine hy.trans ?_
        rw [le_div_iff₀ ht]
        refine Real.le_sqrt_of_sq_le ?_
        exact (Nat.le_ceil _).trans (by exact_mod_cast hkn)

/-- If the symmetrization `ν ∗ ν(−·)` has a finite second moment, so has `ν`. -/
theorem lintegral_sq_ne_top_of_symmLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂symmLaw ν ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≠ ⊤ := by
  intro htop
  apply h
  have hinner : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal ((x + y) ^ 2) ∂ν.map Neg.neg = ⊤ := by
    intro x
    rw [lintegral_map (by fun_prop) measurable_neg]
    by_contra hne
    apply htop.not_lt
    have hpt : ∀ y : ℝ, ENNReal.ofReal (y ^ 2) ≤
        2 * ENNReal.ofReal ((x + -y) ^ 2) + 2 * ENNReal.ofReal (x ^ 2) := by
      intro y
      have h := ENNReal.ofReal_le_ofReal (show y ^ 2 ≤ 2 * (x + -y) ^ 2 + 2 * x ^ 2 by
        nlinarith [sq_nonneg (2 * x - y)])
      rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h
    calc ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν
        ≤ ∫⁻ y, (2 * ENNReal.ofReal ((x + -y) ^ 2) + 2 * ENNReal.ofReal (x ^ 2)) ∂ν :=
          lintegral_mono hpt
      _ = 2 * ∫⁻ y, ENNReal.ofReal ((x + -y) ^ 2) ∂ν + 2 * ENNReal.ofReal (x ^ 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
            lintegral_const, measure_univ, mul_one]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top
            (lt_top_iff_ne_top.2 hne), ENNReal.mul_lt_top ENNReal.ofNat_lt_top
            ENNReal.ofReal_lt_top⟩
  rw [symmLaw, Measure.lintegral_conv (by fun_prop)]
  simp_rw [hinner]
  simp

end LawCore

/-! ### The converse of the central limit theorem -/

section Converse

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

/-- The lower bound `Re E e^{itZ} ≥ (1 − 2δ)/2` when `P(|Z| > M) ≤ δ < 1/2` and
`t² M² = 1 − 2δ`, for a real random variable `Z` (the event `{M < |Z|}` need not be
measurable). -/
theorem half_one_sub_two_mul_le_integral_cos {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {M δ t : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (htM : t ^ 2 * M ^ 2 = 1 - 2 * δ)
    (hP : μ.real {ω | M < |Z ω|} ≤ δ) :
    (1 - 2 * δ) / 2 ≤ ∫ ω, Real.cos (t * Z ω) ∂μ := by
  set A := toMeasurable μ {ω | M < |Z ω|}
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA : μ.real A ≤ δ := by
    rwa [measureReal_def, measure_toMeasurable, ← measureReal_def]
  set c₀ : ℝ := 1 - t ^ 2 * M ^ 2 / 2
  have hpt : ∀ ω, c₀ - (1 + c₀) * A.indicator (fun _ => (1 : ℝ)) ω ≤ Real.cos (t * Z ω) := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      linarith [Real.neg_one_le_cos (t * Z ω)]
    · rw [Set.indicator_of_notMem hω, mul_zero, sub_zero]
      have hZM : |Z ω| ≤ M := by
        by_contra h
        exact hω (subset_toMeasurable _ _ (show M < |Z ω| from lt_of_not_ge h))
      have h1 := Real.one_sub_sq_div_two_le_cos (x := t * Z ω)
      have h2 : (t * Z ω) ^ 2 ≤ t ^ 2 * M ^ 2 := by
        rw [mul_pow, ← sq_abs (Z ω)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hZM 2) (sq_nonneg t)
      simp only [c₀]
      linarith
  have hcos : Integrable (fun ω => Real.cos (t * Z ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hlow : Integrable (fun ω => c₀ - (1 + c₀) * A.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const _).sub (((integrable_const (1 : ℝ)).indicator hAm).const_mul _)
  have hint : ∫ ω, (c₀ - (1 + c₀) * A.indicator (fun _ => (1 : ℝ)) ω) ∂μ =
      c₀ - (1 + c₀) * μ.real A := by
    rw [integral_sub (integrable_const _) (((integrable_const (1 : ℝ)).indicator hAm).const_mul _),
      integral_const_mul, integral_indicator_const _ hAm, integral_const]
    simp
  have hc₀ : c₀ = (1 + 2 * δ) / 2 := by simp only [c₀, htM]; ring
  calc (1 - 2 * δ) / 2 ≤ c₀ - (1 + c₀) * μ.real A := by
        rw [hc₀]
        have h1 : 0 ≤ 1 + (1 + 2 * δ) / 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_left hA h1
        nlinarith
    _ = _ := hint.symm
    _ ≤ _ := integral_mono hlow hcos hpt

/-- **The converse of the central limit theorem, with an explicit bound**: for i.i.d. real
`X₀, X₁, …` (no moment or centring assumption, and no separate measurability assumption:
`IdentDistrib` includes a.e.-measurability), if for some `M > 0` and
`δ < 1/2` the normalized sums satisfy `P(|X₀ + ⋯ + X_{n−1}| > M √n) ≤ δ` for all large `n`, then
the symmetrized law `ν ∗ ν(−·)` of `ν = 𝓛(X₀)` (the law of `X₀ − X₀'` for an independent copy
`X₀'`) has second moment at most `4 log(4/(1 − 2δ)²) M² / (1 − 2δ)`. Since that moment is
`2 Var X₀`, this bounds the variance.

The proof is by characteristic functions: `Re E e^{itZₙ} ≥ (1 − 2δ)/2` for `Zₙ = Sₙ/√n` and
`t = √(1 − 2δ)/M` (`half_one_sub_two_mul_le_integral_cos`), so `|φ(t/√n)|^{2n}` stays above
`((1 − 2δ)/2)²`, which bounds `n (1 − |φ(t/√n)|²) = n ∫ (1 − cos(tx/√n)) d(ν ∗ ν(−·))`
(`nat_mul_one_sub_le_neg_log`); `1 − cos y ≥ y²/4` on `|y| ≤ 1` and monotone convergence
conclude (`lintegral_sq_symmLaw_le_of_charFun`). -/
theorem lintegral_sq_symmLaw_le_of_measure_le (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {M δ : ℝ} (hM : 0 < M) (hδ : δ < 1 / 2)
    (hsb : ∀ᶠ n : ℕ in atTop, μ.real {ω | M * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ≤ δ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂symmLaw (μ.map (X 0)) ≤
      ENNReal.ofReal (4 * Real.log (4 / (1 - 2 * δ) ^ 2) * M ^ 2 / (1 - 2 * δ)) := by
  have hδ0 : 0 ≤ δ := by
    obtain ⟨n, hn⟩ := hsb.exists
    exact measureReal_nonneg.trans hn
  have hη : 0 < 1 - 2 * δ := by linarith
  set t := √(1 - 2 * δ) / M with ht_def
  have ht : 0 < t := div_pos (Real.sqrt_pos.2 hη) hM
  have ht2 : t ^ 2 = (1 - 2 * δ) / M ^ 2 := by
    rw [ht_def, div_pow, Real.sq_sqrt hη.le]
  have htM : t ^ 2 * M ^ 2 = 1 - 2 * δ := by
    rw [ht2, div_mul_cancel₀ _ (pow_ne_zero 2 hM.ne')]
  set β := (1 - 2 * δ) / 2 with hβ_def
  have hβ : 0 < β := by positivity
  have hfinal : 4 * (-Real.log (β ^ 2)) / t ^ 2 =
      4 * Real.log (4 / (1 - 2 * δ) ^ 2) * M ^ 2 / (1 - 2 * δ) := by
    rw [ht2, ← Real.log_inv, hβ_def, div_pow, inv_div]
    field_simp
    ring_nf
  rw [← hfinal]
  refine lintegral_sq_symmLaw_le_of_charFun _ ht ?_
  filter_upwards [hsb, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set Z : Ω → ℝ := fun ω => (√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω with hZ_def
  have hZm : AEMeasurable Z μ :=
    (Finset.aemeasurable_fun_sum _ fun k _ => (hident k).aemeasurable_fst).const_mul _
  have hev : μ.real {ω | M < |Z ω|} ≤ δ := by
    refine le_trans (measureReal_mono fun ω (hω : M < |Z ω|) => ?_) hn
    show M * √(n : ℝ) < |∑ k ∈ range n, X k ω|
    rw [hZ_def, abs_mul, abs_of_pos (inv_pos.2 hsq)] at hω
    rwa [lt_inv_mul_iff₀ hsq, mul_comm] at hω
  have hre := half_one_sub_two_mul_le_integral_cos hZm hδ0 hδ htM hev
  have hcf : charFun (μ.map Z) t = charFun (μ.map (X 0)) ((√(n : ℝ))⁻¹ * t) ^ n :=
    charFun_inv_sqrt_mul_sum hindep hident
  have hre' : (charFun (μ.map Z) t).re = ∫ ω, Real.cos (t * Z ω) ∂μ := by
    rw [re_charFun_eq_integral_cos, integral_map hZm (by fun_prop)]
  have hnorm : β ≤ ‖charFun (μ.map (X 0)) ((√(n : ℝ))⁻¹ * t)‖ ^ n := by
    rw [← norm_pow, ← hcf]
    exact (hre.trans_eq hre'.symm).trans (Complex.re_le_norm _)
  refine nat_mul_one_sub_le_neg_log (sq_nonneg _) (pow_pos hβ 2) ?_
  rw [← pow_mul, mul_comm 2 n, pow_mul]
  exact pow_le_pow_left₀ hβ.le hnorm 2

omit [IsProbabilityMeasure μ] in
/-- A real random variable whose law has a finite second moment is in `L₂`. -/
theorem memLp_two_of_lintegral_map_sq_ne_top {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (h : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ.map Y ≠ ⊤) : MemLp Y 2 μ := by
  have hid : MemLp id 2 (μ.map Y) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [id, Real.eNorm_of_nonneg (sq_nonneg _)]
    exact lt_top_iff_ne_top.2 h
  exact (memLp_map_measure_iff aestronglyMeasurable_id hY).1 hid

/-- **The converse of the central limit theorem** (used without proof in van der Vaart and
Wellner (2023), proof of Lemma 2.3.9, p. 177, for i.i.d. processes: marginal convergence to a
Gaussian limit gives `E Z(f) = 0` and `var Z(f) < ∞`): for i.i.d. real `X₀, X₁, …`, if for
some `M` and some `δ < 1/2`, `P(|X₀ + ⋯ + X_{n−1}| > M √n) ≤ δ` for all large `n`, then
`E X₀² < ∞`.

No moment or centring assumption is made, and no separate measurability assumption
(`IdentDistrib` includes a.e.-measurability); stochastic boundedness of `Sₙ/√n` is weakened to
a single `M` with an asymptotic tail bound below `1/2`. The explicit bound on the variance is
`lintegral_sq_symmLaw_le_of_measure_le`. -/
theorem memLp_two_of_measure_le (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {M δ : ℝ} (hδ : δ < 1 / 2)
    (hsb : ∀ᶠ n : ℕ in atTop, μ.real {ω | M * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ≤ δ) :
    MemLp (X 0) 2 μ := by
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsb' : ∀ᶠ n : ℕ in atTop,
      μ.real {ω | M' * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ≤ δ := by
    filter_upwards [hsb] with n hn
    refine le_trans (measureReal_mono fun ω (hω : M' * √(n : ℝ) < _) => ?_) hn
    exact show M * √(n : ℝ) < _ from lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hω
  have hb := lintegral_sq_symmLaw_le_of_measure_le hindep hident hM' hδ hsb'
  have hX0 := (hident 0).aemeasurable_fst
  exact memLp_two_of_lintegral_map_sq_ne_top hX0
    (lintegral_sq_ne_top_of_symmLaw _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb))

/-- **The converse of the central limit theorem, stochastic boundedness form**: for i.i.d. real
`X₀, X₁, …`, if `n^{−1/2}(X₀ + ⋯ + X_{n−1})` is stochastically bounded (for every `ε > 0` there
is `M` with `P(|X₀ + ⋯ + X_{n−1}| > M √n) ≤ ε` for all large `n`; outer probability, so no
measurability is needed), then `E X₀² < ∞`. Only `ε = 1/4` is used
(`memLp_two_of_measure_le`). -/
theorem memLp_two_of_stochBounded (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ≤ ε) :
    MemLp (X 0) 2 μ := by
  obtain ⟨M, hM⟩ := hsb 4⁻¹ (by simp)
  refine memLp_two_of_measure_le hindep hident (M := M) (δ := 1 / 4) (by norm_num) ?_
  filter_upwards [hM] with n hn
  rw [measureReal_def]
  have : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [this] at hn
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hn

omit [IsProbabilityMeasure μ] in
/-- `X₁ + ⋯ + Xₙ = ∑_{k < n} X_{k+1}`. -/
theorem partialSum_eq_sum_range_succ {E : Type*} [AddCommGroup E] (Y : ℕ → Ω → E) (n : ℕ)
    (ω : Ω) : partialSum Y n ω = ∑ k ∈ range n, Y (k + 1) ω := by
  induction n with
  | zero => simp [partialSum, seqSum]
  | succ n ih =>
    rw [partialSum, seqSum, Finset.sum_Ioc_succ_top (Nat.zero_le n), Finset.sum_range_succ,
      ← ih]
    rfl

/-- **The converse of the central limit theorem, in the library's convention**
(`partialSum`, `S_n = X₁ + ⋯ + Xₙ`, `X 0` the reference copy, thresholds in `ℝ≥0`, the form of
the hypothesis of `exists_lintegral_maxSum_le_of_stochBounded` for the norm `‖·‖ₑ` of `ℝ`): for
i.i.d. real `X_i`, if `‖S_n‖/√n` is stochastically bounded, then `E X₀² < ∞`. -/
theorem memLp_two_of_stochBounded_partialSum (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < ‖partialSum X n ω‖ₑ} ≤ ε) :
    MemLp (X 0) 2 μ := by
  set Y : ℕ → Ω → ℝ := fun k => X (k + 1)
  have hY : iIndepFun Y μ := hindep.precomp (add_left_injective 1)
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    (hident (i + 1)).trans (hident 1).symm
  have h1 : MemLp (Y 0) 2 μ := by
    refine memLp_two_of_stochBounded hY hYid fun ε hε => ?_
    obtain ⟨M, hM⟩ := hsb ε hε
    refine ⟨M, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
    have hω' : (M : ℝ) * √(n : ℝ) < |∑ k ∈ range n, Y k ω| := hω
    show (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < ‖partialSum X n ω‖ₑ
    rw [partialSum_eq_sum_range_succ, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul M.coe_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hω'
  exact (hident 1).memLp_iff.1 h1

end Converse

/-! ### Convergence in distribution -/

section Distribution

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Convergence in distribution of real random variables gives stochastic boundedness (the easy
direction of Prohorov's theorem, through the portmanteau theorem for closed sets). -/
theorem exists_eventually_measure_lt_abs_le_of_tendstoInDistribution {Z : ℕ → Ω → ℝ}
    {Y : Ω' → ℝ} (h : TendstoInDistribution Z atTop Y (fun _ => μ) P') {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, μ {ω | M < |Z n ω|} ≤ ε := by
  set L := P'.map Y
  have hL : IsProbabilityMeasure L := inferInstance
  set F : ℕ → Set ℝ := fun k => {x | (k : ℝ) ≤ |x|}
  have hFc : ∀ k, IsClosed (F k) := fun k => isClosed_le continuous_const continuous_abs
  have hanti : Antitone F := fun k l hkl x (hx : (l : ℝ) ≤ |x|) =>
    (show (k : ℝ) ≤ |x| from le_trans (Nat.cast_le.2 hkl) hx)
  have hlim := tendsto_measure_iInter_atTop (μ := L)
    (fun k => (hFc k).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : ⋂ k, F k = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    exact absurd (Set.mem_iInter.1 hx k) (not_le.2 hk)
  rw [h0, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hFc k)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt hls hk)] with n hn
  have hn' : μ.map (Z n) (F k) < ε := hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (hFc k).measurableSet] at hn'
  refine le_trans (measure_mono fun ω (hω : (k : ℝ) < |Z n ω|) => ?_) hn'.le
  exact show (k : ℝ) ≤ |Z n ω| from hω.le

variable {X : ℕ → Ω → ℝ}

/-- Convergence in distribution of `n^{−1/2}(X₀ + ⋯ + X_{n−1})` makes it stochastically bounded,
in the form of the hypothesis of `memLp_two_of_stochBounded`. -/
theorem stochBounded_of_tendstoInDistribution {Y : Ω' → ℝ}
    (h : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω) atTop Y
      (fun _ => μ) P') :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_eventually_measure_lt_abs_le_of_tendstoInDistribution h hε
  refine ⟨M, ?_⟩
  filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  change M * √(n : ℝ) < _ at hω
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  show M < |(√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω|
  rw [abs_mul, abs_of_pos (inv_pos.2 hsq), lt_inv_mul_iff₀ hsq, mul_comm]
  exact hω

/-- **Stochastic boundedness forces mean zero**: for i.i.d. real `Xᵢ`, if
`n^{−1/2}(X₀ + ⋯ + X_{n−1})` is stochastically bounded, then `E X₀ = 0` (and `E X₀² < ∞` by
`memLp_two_of_stochBounded`). The proof compares with the central limit theorem for the centered
sums (`tendstoInDistribution_inv_sqrt_mul_sum_sub`): `√n E X₀` is the difference of two
stochastically bounded sequences, hence bounded. -/
theorem integral_eq_zero_of_stochBounded (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ≤ ε) :
    μ[X 0] = 0 := by
  have h2 := memLp_two_of_stochBounded hindep hident hsb
  have hW := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; μ].toNNReal)) h2 hindep hident
  obtain ⟨K, hK⟩ :=
    exists_eventually_measure_lt_abs_le_of_tendstoInDistribution hW (ε := 4⁻¹) (by simp)
  obtain ⟨M, hM⟩ := hsb 4⁻¹ (by simp)
  set m := μ[X 0]
  by_contra hm
  have hinf : Tendsto (fun n : ℕ => √(n : ℝ) * |m|) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (abs_pos.2 hm)
  obtain ⟨n, hKn, hMn, hn1, hbig⟩ := (hK.and (hM.and ((eventually_ge_atTop 1).and
    (hinf.eventually_gt_atTop (M + K))))).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hcover : (Set.univ : Set Ω) ⊆ {ω | M * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ∪
      {ω | K < |(√(n : ℝ))⁻¹ * (∑ k ∈ range n, X k ω - n * m)|} := by
    intro ω _
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
    have hsn : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    have hdiff : (√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω -
        (√(n : ℝ))⁻¹ * (∑ k ∈ range n, X k ω - n * m) = √(n : ℝ) * m := by
      rw [mul_sub, sub_sub_cancel, ← mul_assoc, hsn]
    have hZ : |(√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω| ≤ M := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hsq), inv_mul_le_iff₀ hsq, mul_comm]
      exact hcon.1
    have habs := abs_sub ((√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω)
      ((√(n : ℝ))⁻¹ * (∑ k ∈ range n, X k ω - n * m))
    rw [hdiff, abs_mul, abs_of_pos hsq] at habs
    linarith [hcon.2]
  have h1 := (measure_mono (μ := μ) hcover).trans (measure_union_le _ _)
  rw [measure_univ] at h1
  have h3 : (1 : ℝ≥0∞) ≤ 4⁻¹ + 4⁻¹ := h1.trans (add_le_add hMn hKn)
  have h4 : (4⁻¹ + 4⁻¹ : ℝ≥0∞) < 1 := by
    rw [← two_mul, ← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp), one_mul]
    norm_num
  exact absurd (h3.trans_lt h4) (lt_irrefl _)

/-- **The central limit theorem gives stochastic boundedness**: for i.i.d. real `Xᵢ` with
`E X₀² < ∞` and `E X₀ = 0`, `n^{−1/2}(X₀ + ⋯ + X_{n−1})` is stochastically bounded. This is the
converse of `memLp_two_of_stochBounded` and `integral_eq_zero_of_stochBounded`
(see `stochBounded_iff`). -/
theorem stochBounded_of_memLp_two (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h2 : MemLp (X 0) 2 μ) (h0 : μ[X 0] = 0) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ≤ ε := by
  have hW := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; μ].toNNReal)) h2 hindep hident
  simp only [h0, mul_zero, sub_zero] at hW
  exact stochBounded_of_tendstoInDistribution hW

/-- **Stochastic boundedness of the normalized sums characterizes finite variance and mean
zero**: for i.i.d. real `X₀, X₁, …`, `n^{−1/2}(X₀ + ⋯ + X_{n−1})` is stochastically bounded if
and only if `E X₀² < ∞` and `E X₀ = 0`. -/
theorem stochBounded_iff (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M * √(n : ℝ) < |∑ k ∈ range n, X k ω|} ≤ ε) ↔
      MemLp (X 0) 2 μ ∧ μ[X 0] = 0 :=
  ⟨fun hsb => ⟨memLp_two_of_stochBounded hindep hident hsb,
    integral_eq_zero_of_stochBounded hindep hident hsb⟩,
    fun h => stochBounded_of_memLp_two hindep hident h.1 h.2⟩

/-- **The converse of the central limit theorem, convergence in distribution**: if
`n^{−1/2}(X₀ + ⋯ + X_{n−1}) ⇝ Y` for i.i.d. real `Xᵢ`, then `E X₀² < ∞`, `E X₀ = 0`, and
`Y ~ N(0, Var X₀)`. The limit is identified by the central limit theorem
(`tendstoInDistribution_inv_sqrt_mul_sum_sub`) and uniqueness of weak limits. -/
theorem memLp_two_and_integral_eq_zero_and_map_eq_gaussianReal_of_tendstoInDistribution
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Y : Ω' → ℝ}
    (h : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω) atTop Y
      (fun _ => μ) P') :
    MemLp (X 0) 2 μ ∧ μ[X 0] = 0 ∧ P'.map Y = gaussianReal 0 Var[X 0; μ].toNNReal := by
  have hsb := stochBounded_of_tendstoInDistribution h
  have h2 := memLp_two_of_stochBounded hindep hident hsb
  have h0 := integral_eq_zero_of_stochBounded hindep hident hsb
  refine ⟨h2, h0, ?_⟩
  have hW := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; μ].toNNReal)) h2 hindep hident
  simp only [h0, mul_zero, sub_zero] at hW
  have h' := tendsto_nhds_unique h.tendsto hW.tendsto
  have := congrArg Subtype.val h'
  simpa using this

end Distribution

/-! ### Non-vacuity -/

section Examples

/-- The canonical i.i.d. standard Gaussian sequence on `(ℝ^ℕ, N(0, 1)^⊗ℕ)` satisfies the
hypothesis of `memLp_two_of_stochBounded` (and hence of `memLp_two_of_measure_le` with
`δ = 1/4`), through `stochBounded_iff`. -/
example : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
    (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      {ω | M * √(n : ℝ) < |∑ k ∈ range n, ω k|} ≤ ε := by
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => ω k)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id
  have hmap : ∀ i, (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map (fun ω => ω i) =
      gaussianReal 0 1 := fun i => Measure.infinitePi_map_eval _ i
  have hid : ∀ i, IdentDistrib (fun (ω : ℕ → ℝ) => ω i) (fun ω => ω 0)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap, hmap]⟩
  refine (stochBounded_iff (X := fun k (ω : ℕ → ℝ) => ω k) hind hid).2 ⟨?_, ?_⟩
  · have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
    rw [← hmap 0] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_pi_apply 0).aemeasurable).1 h
  · have h := integral_map (μ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (measurable_pi_apply 0).aemeasurable (f := id) aestronglyMeasurable_id
    simp only [hmap 0, id, integral_id_gaussianReal] at h
    exact h.symm

end Examples

/-! ### Donsker and Kac classes consist of square-integrable functions -/

section Classes

open Set


variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- If `f(X₀) − c` is in `L₂(P^∞)` for the canonical sample, then `f ∈ L₂(P)`. -/
theorem memLp_two_of_memLp_canonSample_sub {f : 𝒳 → ℝ} (hfm : Measurable f) {c : ℝ}
    (h : MemLp (fun ω : ℕ → 𝒳 => f (canonSample 0 ω) - c) 2 (canonLaw P)) : MemLp f 2 P := by
  have h1 : MemLp (fun ω : ℕ → 𝒳 => f (canonSample 0 ω)) 2 (canonLaw P) := by
    convert h.add (memLp_const c) using 1
    funext ω
    simp
  rw [← map_canonSample P 0]
  exact (memLp_map_measure_iff hfm.aestronglyMeasurable
    (measurable_canonSample 0).aemeasurable).2 h1

/-- **Members of a Donsker class are square-integrable** (van der Vaart and Wellner (2023), proof
of Lemma 2.3.9, p. 177, where for i.i.d. processes marginal convergence to a Gaussian limit gives
`E Z(f) = 0` and `var Z(f) < ∞`): if `𝓕`
is `P`-Donsker (`IsDonsker`, p. 130) and `f ∈ 𝓕` is measurable, then `P f² < ∞`. Weak
convergence of `𝔾ₙ` in `ℓ^∞(𝓕)` makes the coordinate `𝔾ₙ f` stochastically bounded, and
`memLp_two_of_stochBounded` applies to the i.i.d. variables `f(Xᵢ) − Pf`. Tightness of the
limit is not used. -/
theorem IsDonsker.memLp_two (hD : IsDonsker P 𝓕) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    (hfm : Measurable f) : MemLp f 2 P := by
  obtain ⟨hB, ν, hν, -, hw⟩ := hD
  set c := ∫ z, f z ∂P
  set X : ℕ → (ℕ → 𝒳) → ℝ := fun k ω => f (canonSample k ω) - c
  have hXm : ∀ k, Measurable (X k) := fun k => (hfm.comp (measurable_canonSample k)).sub_const _
  have hind : iIndepFun X (canonLaw P) :=
    (iIndepFun_canonSample P).comp (fun _ x => f x - c) fun _ => hfm.sub_const _
  have hid : ∀ k, IdentDistrib (X k) (X 0) (canonLaw P) (canonLaw P) := fun k =>
    (identDistrib_canonSample P k).comp (hfm.sub_const c)
  refine memLp_two_of_memLp_canonSample_sub hfm (c := c)
    (memLp_two_of_stochBounded hind hid fun ε hε => ?_)
  obtain ⟨M, hM⟩ := hw.exists_eventually_measure_lt_enorm_le hε
  refine ⟨M, ?_⟩
  filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  change (M : ℝ) * √(n : ℝ) < |∑ k ∈ range n, X k ω| at hω
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  show (M : ℝ≥0∞) < ‖empProcLInfOf P hB (fun i : Fin n => canonSample i ω)‖ₑ
  have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) ⟨f, hf⟩
  rw [empProcLInfOf_apply, empProc, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.2 hsq)] at hcoord
  have hsum : ∑ i : Fin n, (f (canonSample i ω) - ∫ z, f z ∂P) = ∑ k ∈ range n, X k ω :=
    Fin.sum_univ_eq_sum_range (fun k => f (canonSample k ω) - c) n
  rw [hsum] at hcoord
  have hlt : (M : ℝ) < (√(n : ℝ))⁻¹ * |∑ k ∈ range n, X k ω| := by
    rw [lt_inv_mul_iff₀ hsq, mul_comm]; exact hω
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg M.coe_nonneg).2 (hlt.trans_le hcoord)

/-- **Members of a Kac class are square-integrable** (§3.6.2 of van der Vaart and Wellner
(2023), pp. 490–491; the book does not state it; it follows from "Kac ⇒ Donsker" and the
Donsker case): if `𝓕` is
`P`-Kac (`IsKac`, p. 490) and `f ∈ 𝓕` is measurable, then `P f² < ∞`.
The Kac sums `∑_{i < Nₙ} (f(Xᵢ) − Pf)` are `O_P(√n)`
(`exists_eventually_measure_lt_supNorm_kacSum_le`) and have the law of `Π₁ + ⋯ + Πₙ` for the
i.i.d. Poisson processes `Πᵢ = ∑_{j < Nᵢ} (f(X_{i,j}) − Pf)` with `Nᵢ ~ Po(1)` independent of
the i.i.d. `X_{i,j} ~ P` (`measure_partialSum_poissonProc_eq`), so `E Π₁² < ∞` by the converse
of the central limit theorem (`memLp_two_of_stochBounded_partialSum`); restricting to the event
`{N₁ = 1}`, which has probability `e^{−1}`, gives `E Π₁² ≥ e^{−1} E (f(X) − Pf)²`.
No envelope, pointwise measurability or tightness of the limit is used. -/
theorem IsKac.memLp_two (hK : IsKac P 𝓕) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) (hfm : Measurable f) :
    MemLp f 2 P := by
  obtain ⟨hB, hP, ν, hν, -, hw⟩ := hK
  set c := ∫ z, f z ∂P
  set Z : 𝒳 → ℝ := fun x => f x - c
  have hZ : Measurable Z := hfm.sub_const c
  have h𝓖 : ({f} : Set (𝒳 → ℝ)) ⊆ 𝓕 := singleton_subset_iff.2 hf
  have hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      poissonProcLaw P {ω | (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) <
        ‖partialSum (poissonProc Z) n ω‖ₑ} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_eventually_measure_lt_supNorm_kacSum_le hB hP hw h𝓖 hε
    refine ⟨M, hM.mono fun n hn => ?_⟩
    have heq := measure_partialSum_poissonProc_eq (P := P) hZ (N := fun x : ℝ => ‖x‖ₑ)
      continuous_eNorm.measurable n
      (measurableSet_Ioi (a := (M : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ)))
    simp only [Set.mem_Ioi] at heq
    rw [heq]
    refine le_trans (measure_mono fun p (hp : _ < ‖kacSum Z p‖ₑ) => ?_) hn
    refine lt_of_lt_of_le hp ?_
    show ‖kacSum Z p‖ₑ ≤ ⨆ g : ({f} : Set (𝒳 → ℝ)), ‖kacSum (fun x (g : ({f} : Set (𝒳 → ℝ))) =>
      (g : 𝒳 → ℝ) x - ∫ z, (g : 𝒳 → ℝ) z ∂P) p g‖ₑ
    refine le_of_eq_of_le ?_ (le_iSup _ ⟨f, rfl⟩)
    unfold kacSum
    rw [Finset.sum_apply]
  have h2 := memLp_two_of_stochBounded_partialSum (iIndepFun_poissonProc hZ)
    (fun i => identDistrib_poissonProc hZ i) hsb
  -- `E Π₀² < ∞`, written on `(𝒳^∞, P^∞) × (ℕ, Po(1))`
  have hfin : ∫⁻ ω, ENNReal.ofReal (poissonProc Z 0 ω ^ 2) ∂poissonProcLaw P ≠ ⊤ := by
    have := h2.integrable_sq.2
    rw [HasFiniteIntegral] at this
    simp_rw [Real.eNorm_of_nonneg (sq_nonneg _)] at this
    exact this.ne
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
  replace hfin : ∫⁻ p, ENNReal.ofReal (kacSum Z p ^ 2) ∂(canonLaw P).prod (poissonMeasure 1) ≠
      ⊤ := by
    have h := lintegral_map hm (measurable_poissonProc hZ 0) (μ := poissonProcLaw P)
    rw [map_poissonProc hZ, kacSumLaw, lintegral_map hm (measurable_kacSum hZ)] at h
    rw [h]
    exact hfin
  rw [lintegral_prod (fun p => ENNReal.ofReal (kacSum Z p ^ 2))
    (hm.comp (measurable_kacSum hZ)).aemeasurable] at hfin
  -- restrict the inner integral to `{Y = 1}`
  set q : ℝ≥0∞ := poissonMeasure 1 {1}
  have hq0 : q ≠ 0 := by
    simp only [q, poissonMeasure_singleton]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hpt : ∀ x : ℕ → 𝒳, q * ENNReal.ofReal (Z (x 0) ^ 2) ≤
      ∫⁻ k, ENNReal.ofReal (kacSum Z (x, k) ^ 2) ∂poissonMeasure 1 := by
    intro x
    calc q * ENNReal.ofReal (Z (x 0) ^ 2)
        = ∫⁻ k in {1}, ENNReal.ofReal (kacSum Z (x, k) ^ 2) ∂poissonMeasure 1 := by
          rw [lintegral_singleton, mul_comm]
          simp [kacSum, q]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hZfin : ∫⁻ y, ENNReal.ofReal (Z y ^ 2) ∂P ≠ ⊤ := by
    intro htop
    apply hfin
    refine top_le_iff.1 (le_trans ?_ (lintegral_mono hpt))
    have hmap : ∫⁻ a : ℕ → 𝒳, ENNReal.ofReal (Z (a 0) ^ 2) ∂canonLaw P =
        ∫⁻ y, ENNReal.ofReal (Z y ^ 2) ∂P := by
      conv_rhs => rw [← map_canonSample P 0]
      exact (lintegral_map (hm.comp hZ) (measurable_canonSample 0)).symm
    rw [lintegral_const_mul q (f := fun a : ℕ → 𝒳 => ENNReal.ofReal (Z (a 0) ^ 2))
      ((hm.comp hZ).comp (measurable_canonSample 0)), hmap, htop,
      ENNReal.mul_top hq0]
  have hZ2 : MemLp Z 2 P := by
    rw [memLp_two_iff_integrable_sq hZ.aestronglyMeasurable]
    refine ⟨(hZ.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    exact lt_top_iff_ne_top.2 hZfin
  convert hZ2.add (memLp_const c) using 1
  funext x
  simp [Z]

/-- **Theorem 1.5.7 (necessity) for Donsker classes, without `𝓕 ⊆ L₂(P)`**: the library's
`IsDonsker.isDonskerL2` (van der Vaart and Wellner (2023), Theorem 1.5.7, p. 139, and
Problem 2.1.2, p. 142) with the hypothesis `𝓕 ⊆ L₂(P)` removed; it follows from
`IsDonsker.memLp_two`. Measurable members with bounded means are still assumed. -/
theorem IsDonsker.isDonskerL2' (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) : IsDonskerL2 P 𝓕 :=
  hD.isDonskerL2 hFm (fun f hf => hD.memLp_two hf (hFm f hf)) hM

/-- **Problem 2.1.2** (van der Vaart and Wellner (2023), p. 142) in the library's form
`isDonsker_iff_isDonskerL2`, without the hypothesis `𝓕 ⊆ L₂(P)`: for a nonempty class of
measurable functions with an integrable envelope, `IsDonsker P 𝓕 ↔ IsDonskerL2 P 𝓕`. -/
theorem isDonsker_iff_isDonskerL2' [Nonempty 𝓕] (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonsker P 𝓕 ↔ IsDonskerL2 P 𝓕 :=
  ⟨fun hD => (isDonsker_iff_isDonskerL2 hFm (fun f hf => hD.memLp_two hf (hFm f hf)) hGi hG).1
    hD, fun hL => hL.isDonsker hFm hGi hG⟩

/-- **Unions of two Donsker classes** (van der Vaart and Wellner (2023), Example 2.10.9,
p. 284), the library's `IsDonsker.union` without the hypothesis `𝓕 ∪ 𝓖 ⊆ L₂(P)`. -/
theorem IsDonsker.union' {𝓖 : Set (𝒳 → ℝ)} [Nonempty ↥(𝓕 ∪ 𝓖)] (h𝓕 : IsDonsker P 𝓕)
    (h𝓖 : IsDonsker P 𝓖) (hFm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕 ∪ 𝓖, ∀ z, |f z| ≤ G z) :
    IsDonsker P (𝓕 ∪ 𝓖) :=
  h𝓕.union h𝓖 hFm (fun f hf => hf.elim (fun h => h𝓕.memLp_two h (hFm f hf))
    fun h => h𝓖.memLp_two h (hFm f hf)) hGi hG

/-- **Sums of two Donsker classes** (van der Vaart and Wellner (2023), remark after
Example 2.10.9, p. 284), the library's `IsDonsker.add` without the hypothesis
`𝓕 ∪ 𝓖 ⊆ L₂(P)`. -/
theorem IsDonsker.add' {𝓖 : Set (𝒳 → ℝ)} [Nonempty ↥(𝓕 ∪ 𝓖)] (h𝓕 : IsDonsker P 𝓕)
    (h𝓖 : IsDonsker P 𝓖) (hFm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕 ∪ 𝓖, ∀ z, |f z| ≤ G z) :
    IsDonsker P (image2 (· + ·) 𝓕 𝓖) :=
  h𝓕.add h𝓖 hFm (fun f hf => hf.elim (fun h => h𝓕.memLp_two h (hFm f hf))
    fun h => h𝓖.memLp_two h (hFm f hf)) hGi hG

/-- **Theorem 2.10.2 (ii)** (van der Vaart and Wellner (2023), p. 281), the library's
`IsDonsker.lpPointwiseClosure` without the hypothesis `𝓕 ⊆ L₂(P)`. -/
theorem IsDonsker.lpPointwiseClosure' [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonsker P (EmpiricalProcess.lpPointwiseClosure 2 P 𝓕) :=
  hD.lpPointwiseClosure hFm (fun f hf => hD.memLp_two hf (hFm f hf)) hGi hG

/-- **Theorem 3.6.6, "Kac ⇒ Donsker"** (van der Vaart and Wellner (2023), p. 491), the library's
`IsKac.isDonsker` without the hypothesis `𝓕 ⊆ L₂(P)`, which follows from `IsKac.memLp_two`.
As there, the class is pointwise measurable (Example 2.3.4, p. 174) with an integrable envelope
(the book: a finite envelope and `‖P‖_𝓕 < ∞`, with outer expectations). -/
theorem IsKac.isDonsker' (hK : IsKac P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) : IsDonsker P 𝓕 :=
  hK.isDonsker hpm hGi hG fun f hf => hK.memLp_two hf (hpm.1 f hf)

/-- **Theorem 3.6.6, "Donsker ⇒ Kac"** (van der Vaart and Wellner (2023), p. 491), the library's
`IsDonsker.isKac` without the hypothesis `𝓕 ⊆ L₂(P)`, which follows from
`IsDonsker.memLp_two`. -/
theorem IsDonsker.isKac' (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) : IsKac P 𝓕 :=
  hD.isKac hpm hGi hG fun f hf => hD.memLp_two hf (hpm.1 f hf)

/-- **Theorem 3.6.6 (Kac central limit theorem)** (van der Vaart and Wellner (2023), p. 491),
the library's `isKac_iff_isDonsker` without the hypothesis `𝓕 ⊆ L₂(P)`: a pointwise measurable
class with an integrable envelope is `P`-Kac if and only if it is `P`-Donsker. -/
theorem isKac_iff_isDonsker' (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) : IsKac P 𝓕 ↔ IsDonsker P 𝓕 :=
  ⟨fun hK => hK.isDonsker' hpm hGi hG, fun hD => hD.isKac' hpm hGi hG⟩

end Classes

/-! ### Non-vacuity for the class results -/

section ClassExamples

/-- `IsKac.memLp_two` applies to the half-line indicators under every law `P` on `ℝ`
(through `isKac_realHalfLineClass`). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (t : ℝ) :
    MemLp ((Set.Ici t).indicator fun _ : ℝ => (1 : ℝ)) 2 P :=
  (isKac_realHalfLineClass P).memLp_two ⟨t, rfl⟩ (measurable_const.indicator measurableSet_Ici)

/-- `IsDonsker.memLp_two` applies to the half-line indicators under every law `P` on `ℝ`
(Donsker's theorem for the empirical distribution function, obtained through
`IsKac.isDonsker'`). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (t : ℝ) :
    MemLp ((Set.Ici t).indicator fun _ : ℝ => (1 : ℝ)) 2 P :=
  ((isKac_realHalfLineClass P).isDonsker' isPointwiseMeasurable_realHalfLineClass
    (G := fun _ => 1) (integrable_const 1) (by
      rintro _ ⟨s, rfl⟩ z
      by_cases h : z ∈ Set.Ici s <;> simp [Set.indicator, h])).memLp_two ⟨t, rfl⟩
    (measurable_const.indicator measurableSet_Ici)

/-- `IsKac.isDonsker'` applies to the half-line indicators with no `L₂(P)` hypothesis. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] : IsDonsker P realHalfLineClass :=
  (isKac_realHalfLineClass P).isDonsker' isPointwiseMeasurable_realHalfLineClass
    (G := fun _ => 1) (integrable_const 1) (by
      rintro _ ⟨s, rfl⟩ z
      by_cases h : z ∈ Set.Ici s <;> simp [Set.indicator, h])

end ClassExamples

end EmpiricalProcess
