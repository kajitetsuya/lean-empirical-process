/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.GenericChainingPartitions
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Generic chaining with two metrics

van der Vaart and Wellner (2023), §2.2.5, Theorem 2.2.19 (Maximal inequality, p. 161, proof
pp. 161–163) and the results its proof cites: Problem 2.2.25 (p. 170) and the `L_m` maximal
inequality applied on p. 162.

Theorem 2.2.19: let `X` be a separable process such that, for semimetrics `d₁, d₂` and all
`s, t ∈ T`, `x > 0`, `P(|X_s − X_t| > x d₁(s, t) + √x d₂(s, t)) ≤ 2 e^{−x}`. Then
`E sup_{s,t} |X_s − X_t| ≤ K sup_t ∑ⱼ d₁(t, T¹ⱼ) 4ʲ + K sup_t ∑ⱼ d₂(t, T²ⱼ) 4ʲ` for all
`ψ_p`-admissible sequences `T^p_j`; the suprema may be replaced by `γ₁(T, d₁)` and `γ₂(T, d₂)`;
and `P(sup_{s,t} |X_s − X_t| > K ∑_{p=1,2} (γ_p(T, d_p) + x^{1/p} diam(T, d_p))) ≤ 2 e^{−x}`.

## Main declarations

* `lintegral_biSup_pow_le_card_mul`: `E max_{i ∈ F} Yᵢ^m ≤ |F| max_i E Yᵢ^m` (p. 162; Lemma 2.2.2
  with `ψ(x) = x^m`, where the book notes `K = 1` for `L_p`-norms, p. 146; not used in the
  proof).
* `lintegral_abs_pow_le_of_tail`, `lintegral_abs_pow_le_of_tail'`: Problem 2.2.25, both parts,
  as moment bounds with explicit constants.
* `measure_biSup_sub_proj_gt_le`: the chaining step of the proof (p. 162).
* `lintegral_iSup_sub_le_gammaSeries`, `measure_iSup_sub_gt_le_gammaSeries`: the theorem for
  given partitions (`gammaSeries` is the series whose infimum is `γ_p`).
* `genericChaining_twoMetrics`: **Theorem 2.2.19** with `γ₁ + γ₂`, both the mean and the tail
  bound, `K = 38`.
* `exists_genericChaining_twoMetrics_admissible`: **Theorem 2.2.19**, first display (admissible
  sequences), via Lemma 2.2.17 (`exists_gammaFunctional_le`).

## Implementation notes

* The book assumes metrics; here `d₁, d₂` are pseudo-emetrics (infinite distances make the
  conclusion trivial), two `PseudoEMetricSpace` structures `m₁, m₂` on the same type, passed
  explicitly. Separability is the a.s. comparison with a countable `D`, implied by the book's
  separability with respect to either metric (§2.1); by it the supremum is a.e. equal to an
  a.e.-measurable function, so `∫⁻` is the ordinary expectation; `γ_p` is
  `@gammaFunctional T m_p p`. The partition-level results take arbitrary `EDist` structures (no
  metric axioms are used). The tail hypothesis is stated with `‖·‖ₑ`
  and `ENNReal` distances; the mean is the lower integral `∫⁻ sup_{s,t} ‖X_s − X_t‖ₑ`.
  Separability is as in `genericChaining_psiExp_gammaFunctional`: the supremum over `T` is a.s.
  the supremum over a countable `D`. The tail bound needs no measurability.
* As in the book, the proof takes partitions `T^p_j` (here: those of the definition of `γ_p`,
  at most `e^{2ʲ} − 1` sets), their common refinement (`jointLabel`, at most `e^{2ʲ⁺¹}` sets),
  one chosen point `πⱼ t` per set (`partProj`), and the union bound over the links
  `(π_{j+1} t, πⱼ t)`. The book assumes `T` finite with `T_{k+1} = T`; here the chain from
  `t ∈ F` (`F` finite) ends with the link `(t, π_{j₀+n} t)`, whose contribution
  `|F| 2 e^{−x 2^{j₀+n}}` tends to zero as `n → ∞`.
* Mean: the book integrates the tail bound; here Problem 2.2.25 with `m = 1` is applied, giving
  the constant `28`.
* Tail bound: the book bounds `L_m` norms for `m = 2^{j₀}` (Problem 2.2.25 and the `L_m`
  maximal inequality) and applies Markov's inequality. Here the same two pieces are bounded
  directly by union bounds with `2^{j₀} ≤ max(x, 1)`, `x < 2^{j₀+1}`: the chaining part beyond
  level `j₀` (with `x = 16`) and the `≤ e^{2^{j₀+1}}` links `(π_{j₀} t, t₀)` (with
  `y = x + 2^{j₀+1} + 1`), using `diam(T, d_p) ≤ γ_p`-series. This gives `K = 38` for all
  `x > 0` and avoids `L_m` norms; `lintegral_biSup_pow_le_card_mul` is proved but not used.
* The book attributes the `L_m` maximal inequality to "Lemma 2.2.13 with the `L_m`-norm"; the
  inequality used, `‖max_{i ≤ N} |Yᵢ|‖_m ≤ N^{1/m} max ‖Yᵢ‖_m`, is the case `ψ(x) = x^m` of
  Lemma 2.2.2 and is proved here in moment form.
* Problem 2.2.25: the book's hypothesis is `P(|X| > x γ₁ + √x γ₂) ≲ e^{−m x}` for `x > x₀`;
  here the constant `C` is explicit, only `x > x₀ ∨ 1` is used, and the conclusion is
  `E|X|^m ≤ ((x₀ ∨ 1)^m + C)(γ₁ + γ₂)^m` (`(·)^{1/m} ≤ (x₀ ∨ 1) + (1 ∨ C)`). The second part
  gives `E|X|^m ≤ (1 + C)(b m + √(a m))^m`.
* All constants (`28`, `38`, and `K = 38 max(K₁, K₂)` in the admissible form, with `K_p` from
  `exists_gammaFunctional_le`) are the library's; the book's are unspecified.
* Proposition 2.2.18 (cited from Talagrand (2014), not used in the proof): the lower inequality
  is in `EmpiricalProcess.Maximal.MajorizingMeasureLower` and
  `EmpiricalProcess.Maximal.MajorizingMeasureGeneral`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### The `L_m` maximal inequality and Problem 2.2.25 -/

section Moments

/-- The `L_m` maximal inequality used in the proof of Theorem 2.2.19 (p. 162):
`E max_{i ∈ F} Yᵢ^m ≤ |F| max_{i ∈ F} E Yᵢ^m`, i.e. `‖max_{i ∈ F} Yᵢ‖_m ≤ |F|^{1/m} maxᵢ ‖Yᵢ‖_m`.
The book attributes it to Lemma 2.2.13 "with the `L_m`-norm"; it is the case `ψ(x) = x^m` of
Lemma 2.2.2, `ψ⁻¹(|F|) = |F|^{1/m}`. -/
theorem lintegral_biSup_pow_le_card_mul {ι : Type*} (F : Finset ι) {Y : ι → Ω → ℝ≥0∞}
    (hY : ∀ i, AEMeasurable (Y i) μ) {m : ℕ} (hm : m ≠ 0) :
    ∫⁻ ω, (⨆ i ∈ F, Y i ω) ^ m ∂μ ≤ F.card * ⨆ i ∈ F, ∫⁻ ω, Y i ω ^ m ∂μ := by
  have hpt : ∀ ω, (⨆ i ∈ F, Y i ω) ^ m ≤ ∑ i ∈ F, Y i ω ^ m := by
    intro ω
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp [zero_pow hm]
    obtain ⟨i₀, hi₀, hmax⟩ := F.exists_max_image (fun i => Y i ω) hF
    calc (⨆ i ∈ F, Y i ω) ^ m ≤ Y i₀ ω ^ m := by
          gcongr
          exact iSup₂_le fun i hi => hmax i hi
      _ ≤ ∑ i ∈ F, Y i ω ^ m := Finset.single_le_sum (f := fun i => Y i ω ^ m)
          (fun _ _ => zero_le) hi₀
  calc ∫⁻ ω, (⨆ i ∈ F, Y i ω) ^ m ∂μ ≤ ∫⁻ ω, ∑ i ∈ F, Y i ω ^ m ∂μ := lintegral_mono hpt
    _ = ∑ i ∈ F, ∫⁻ ω, Y i ω ^ m ∂μ := lintegral_finsetSum' _ fun i _ => (hY i).pow_const m
    _ ≤ ∑ _i ∈ F, ⨆ i ∈ F, ∫⁻ ω, Y i ω ^ m ∂μ := Finset.sum_le_sum fun i hi =>
          le_iSup₂ (f := fun i (_ : i ∈ F) => ∫⁻ ω, Y i ω ^ m ∂μ) i hi
    _ = F.card * ⨆ i ∈ F, ∫⁻ ω, Y i ω ^ m ∂μ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  have h1 : 1 ≤ √x := Real.one_le_sqrt.2 hx
  have h2 : √x * √x = x := Real.mul_self_sqrt (by linarith)
  nlinarith

/-- **Problem 2.2.25** (p. 170), first part, for `γ₁ + γ₂ > 0`, as a moment bound: if
`P(|X| > x γ₁ + √x γ₂) ≤ C e^{−m x}` for every `x > x₀ ∨ 1`, then
`E|X|^m ≤ ((x₀ ∨ 1)^m + C) (γ₁ + γ₂)^m`. -/
theorem lintegral_abs_pow_le_of_tail_of_pos [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {γ₁ γ₂ x₀ C : ℝ} (hγ₂ : 0 ≤ γ₂) (hu : 0 < γ₁ + γ₂)
    (hC : 0 ≤ C) {m : ℕ} (hm : 1 ≤ m)
    (htail : ∀ x : ℝ, max x₀ 1 < x →
      μ {ω | x * γ₁ + √x * γ₂ < |X ω|} ≤ ENNReal.ofReal (C * Real.exp (-(m * x)))) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ m) ∂μ ≤
      ENNReal.ofReal ((max x₀ 1 ^ m + C) * (γ₁ + γ₂) ^ m) := by
  set u := γ₁ + γ₂ with hudef
  set a := max x₀ 1 with hadef
  set A := a * u with hAdef
  set b := (m : ℝ) / u with hbdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ha1 : 1 ≤ a := le_max_right _ _
  have hA : 0 ≤ A := by positivity
  have hb : 0 < b := div_pos hm0 hu
  have hq : (-1 : ℝ) < (m : ℝ) - 1 := by linarith
  have hpow : ∀ ω, ENNReal.ofReal (|X ω| ^ m) = ENNReal.ofReal (|X ω| ^ (m : ℝ)) := fun ω => by
    rw [Real.rpow_natCast]
  simp_rw [hpow]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun ω => abs_nonneg (X ω))
    (continuous_abs.measurable.comp_aemeasurable hX) hm0]
  have h2 : ∀ t ∈ Ioi A, μ {ω | t < |X ω|} ≤ ENNReal.ofReal (C * Real.exp (-(b * t))) := by
    intro t ht
    have ht' : A < t := ht
    have hxa : a < t / u := by rw [lt_div_iff₀ hu]; exact ht'
    have hx1 : 1 ≤ t / u := ha1.trans hxa.le
    refine (measure_mono fun ω hω => ?_).trans ((htail (t / u) hxa).trans_eq ?_)
    · have hω' : t < |X ω| := hω
      show t / u * γ₁ + √(t / u) * γ₂ < |X ω|
      have : t / u * γ₁ + √(t / u) * γ₂ ≤ t := by
        calc t / u * γ₁ + √(t / u) * γ₂ ≤ t / u * γ₁ + t / u * γ₂ := by
              gcongr
              exact sqrt_le_self_of_one_le hx1
          _ = t / u * u := by rw [hudef]; ring
          _ = t := div_mul_cancel₀ t hu.ne'
      exact this.trans_lt hω'
    · congr 3
      rw [hbdef]
      field_simp
  have hsplit : ∫⁻ t in Ioi 0, μ {ω | t < |X ω|} * ENNReal.ofReal (t ^ ((m : ℝ) - 1)) ≤
      (∫⁻ t in Ioc 0 A, ENNReal.ofReal (t ^ ((m : ℝ) - 1))) +
      ∫⁻ t in Ioi 0, ENNReal.ofReal (C * Real.exp (-(b * t))) *
        ENNReal.ofReal (t ^ ((m : ℝ) - 1)) := by
    have hU : ∫⁻ t in Ioi 0, μ {ω | t < |X ω|} * ENNReal.ofReal (t ^ ((m : ℝ) - 1)) =
        (∫⁻ t in Ioc 0 A, μ {ω | t < |X ω|} * ENNReal.ofReal (t ^ ((m : ℝ) - 1))) +
        ∫⁻ t in Ioi A, μ {ω | t < |X ω|} * ENNReal.ofReal (t ^ ((m : ℝ) - 1)) := by
      rw [← Ioc_union_Ioi_eq_Ioi hA]
      exact lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi (le_refl A))
    rw [hU]
    gcongr ?_ + ?_
    · refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
      calc μ {ω | t < |X ω|} * ENNReal.ofReal (t ^ ((m : ℝ) - 1))
          ≤ 1 * ENNReal.ofReal (t ^ ((m : ℝ) - 1)) := by gcongr; exact prob_le_one
        _ = _ := one_mul _
    · refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans
        (lintegral_mono_set (Ioi_subset_Ioi hA))
      gcongr
      exact h2 t ht
  have hI1 : ∫⁻ t in Ioc 0 A, ENNReal.ofReal (t ^ ((m : ℝ) - 1)) =
      ENNReal.ofReal (A ^ m / m) := by
    have hint : IntervalIntegrable (fun t : ℝ => t ^ ((m : ℝ) - 1)) volume 0 A :=
      intervalIntegral.intervalIntegrable_rpow' hq
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hA).1 hint)
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun t ht => Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hA, integral_rpow (Or.inl hq)]
    congr 1
    rw [sub_add_cancel, Real.zero_rpow hm0.ne', sub_zero, Real.rpow_natCast]
  have hI2 : ∫⁻ t in Ioi 0, ENNReal.ofReal (C * Real.exp (-(b * t))) *
        ENNReal.ofReal (t ^ ((m : ℝ) - 1)) =
      ENNReal.ofReal (C * (b ^ (-(m : ℝ)) * Real.Gamma m)) := by
    have hint := integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos hb
    have key := integral_rpow_mul_exp_neg_mul_rpow one_pos hq hb
    have heq : ∀ t : ℝ, ENNReal.ofReal (C * Real.exp (-(b * t))) *
        ENNReal.ofReal (t ^ ((m : ℝ) - 1)) =
        ENNReal.ofReal (C * (t ^ ((m : ℝ) - 1) * Real.exp (-b * t ^ (1 : ℝ)))) := by
      intro t
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_one]
      ring_nf
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul C)
      ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun t ht => by
          have : 0 < t := ht
          positivity)),
      integral_const_mul, key]
    congr 2
    rw [sub_add_cancel, div_one, div_one, div_one, mul_one]
  replace hsplit := hsplit.trans (add_le_add hI1.le hI2.le)
  have hG : Real.Gamma m = ((m - 1).factorial : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    rw [Nat.cast_sub hm]
    ring
  have hfac : (m : ℝ) * ((m - 1).factorial : ℝ) ≤ (m : ℝ) ^ m := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
    exact_mod_cast Nat.factorial_le_pow m
  have hbm : b ^ (-(m : ℝ)) = (u / m) ^ m := by
    rw [Real.rpow_neg hb.le, Real.rpow_natCast, hbdef, ← inv_pow, inv_div]
  have hreal : (m : ℝ) * (A ^ m / m + C * (b ^ (-(m : ℝ)) * Real.Gamma m)) ≤
      (a ^ m + C) * u ^ m := by
    rw [hbm, hG, hAdef, mul_pow]
    have hk : (m : ℝ) * ((u / m) ^ m * ((m - 1).factorial : ℝ)) ≤ u ^ m := by
      have hmm : (0 : ℝ) < (m : ℝ) ^ m := by positivity
      calc (m : ℝ) * ((u / m) ^ m * ((m - 1).factorial : ℝ))
          = u ^ m / (m : ℝ) ^ m * ((m : ℝ) * ((m - 1).factorial : ℝ)) := by
            rw [div_pow]; ring
        _ ≤ u ^ m / (m : ℝ) ^ m * (m : ℝ) ^ m := by gcongr
        _ = u ^ m := div_mul_cancel₀ _ hmm.ne'
    have : (m : ℝ) * (a ^ m * u ^ m / m) = a ^ m * u ^ m := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hk hC]
  calc ENNReal.ofReal m * ∫⁻ t in Ioi 0, μ {ω | t < |X ω|} * ENNReal.ofReal (t ^ ((m : ℝ) - 1))
      ≤ ENNReal.ofReal m * (ENNReal.ofReal (A ^ m / m) +
          ENNReal.ofReal (C * (b ^ (-(m : ℝ)) * Real.Gamma m))) := by gcongr
    _ = ENNReal.ofReal ((m : ℝ) * (A ^ m / m + C * (b ^ (-(m : ℝ)) * Real.Gamma m))) := by
        rw [← ENNReal.ofReal_add (by positivity), ← ENNReal.ofReal_mul hm0.le]
        · have : 0 ≤ Real.Gamma m := Real.Gamma_nonneg_of_nonneg hm0.le
          positivity
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **Problem 2.2.25** (p. 170), first part, as a moment bound: if `γ₁, γ₂ ≥ 0` and
`P(|X| > x γ₁ + √x γ₂) ≤ C e^{−m x}` for every `x > x₀ ∨ 1`, then
`E|X|^m ≤ ((x₀ ∨ 1)^m + C) (γ₁ + γ₂)^m`, i.e. `‖X‖_m ≤ ((x₀ ∨ 1)^m + C)^{1/m} (γ₁ + γ₂)`, and
`((x₀ ∨ 1)^m + C)^{1/m} ≤ (x₀ ∨ 1) + (1 ∨ C)`. The book assumes the bound for `x > x₀` with an
unspecified constant; only `x > x₀ ∨ 1` is used. -/
theorem lintegral_abs_pow_le_of_tail [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {γ₁ γ₂ x₀ C : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hC : 0 ≤ C) {m : ℕ}
    (hm : 1 ≤ m)
    (htail : ∀ x : ℝ, max x₀ 1 < x →
      μ {ω | x * γ₁ + √x * γ₂ < |X ω|} ≤ ENNReal.ofReal (C * Real.exp (-(m * x)))) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ m) ∂μ ≤
      ENNReal.ofReal ((max x₀ 1 ^ m + C) * (γ₁ + γ₂) ^ m) := by
  rcases (add_nonneg hγ₁ hγ₂).lt_or_eq with hu | hu
  · exact lintegral_abs_pow_le_of_tail_of_pos hX hγ₂ hu hC hm htail
  have h1 : γ₁ = 0 := by linarith
  have h2 : γ₂ = 0 := by linarith
  rw [← hu, zero_pow (by omega), mul_zero, ENNReal.ofReal_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  set K := max x₀ 1 ^ m + C with hKdef
  have hK : 0 < K := by
    have h1' : (1 : ℝ) ≤ max x₀ 1 ^ m := one_le_pow₀ (le_max_right _ _)
    linarith
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  set δ := min 1 ((ε : ℝ) / K) with hδdef
  have hδ : 0 < δ := lt_min one_pos (div_pos hε' hK)
  have hb := lintegral_abs_pow_le_of_tail_of_pos (γ₁ := δ) (γ₂ := 0) hX le_rfl
    (by linarith) hC hm (fun x hx => by
      refine (measure_mono fun ω hω => ?_).trans (htail x hx)
      have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx.le)
      have hω' : x * δ + √x * 0 < |X ω| := hω
      show x * γ₁ + √x * γ₂ < |X ω|
      rw [h1, h2]
      nlinarith [mul_pos hx0 hδ])
  refine hb.trans ?_
  rw [add_zero]
  calc ENNReal.ofReal (K * δ ^ m) ≤ ENNReal.ofReal (K * δ) := by
        gcongr
        exact pow_le_of_le_one hδ.le (min_le_left _ _) (by omega)
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        calc K * δ ≤ K * ((ε : ℝ) / K) := by gcongr; exact min_le_right _ _
          _ = ε := by field_simp)
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- **Problem 2.2.25** (p. 170), second part: if `a, b ≥ 0` and
`P(|X| > x b + √(x a)) ≤ C e^{−x}` for every `x > 0`, then `E|X|^m ≤ (1 + C) (b m + √(a m))^m`,
i.e. `‖X‖_m ≤ (1 + C)^{1/m} (b m + √(a m))`. -/
theorem lintegral_abs_pow_le_of_tail' [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) {a b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) {m : ℕ}
    (hm : 1 ≤ m)
    (htail : ∀ x : ℝ, 0 < x →
      μ {ω | x * b + √(x * a) < |X ω|} ≤ ENNReal.ofReal (C * Real.exp (-x))) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ m) ∂μ ≤ ENNReal.ofReal ((1 + C) * (b * m + √(a * m)) ^ m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := lintegral_abs_pow_le_of_tail (x₀ := 0) (γ₁ := b * m) (γ₂ := √(a * m)) hX
    (by positivity) (Real.sqrt_nonneg _) hC hm (fun x hx => by
      have hx0 : 0 < x := lt_trans (by norm_num) hx
      have he : x * (b * m) + √x * √(a * m) = (m * x) * b + √((m * x) * a) := by
        rw [← Real.sqrt_mul hx0.le]
        ring_nf
      rw [he]
      exact htail _ (by positivity))
  simpa using h

end Moments

/-! ### Joint partitions and chains -/

section Chains

variable {T : Type*}

/-- The library's labeling of the common refinement of two sequences of partitions: the sets
`T¹_{j,k} ∩ T²_{j,l}` of the proof of Theorem 2.2.19 (p. 161), labeled by `Nat.pair k l`. -/
def jointLabel (c₁ c₂ : ℕ → T → ℕ) : ℕ → T → ℕ := fun j t => Nat.pair (c₁ j t) (c₂ j t)

theorem jointLabel_eq_iff {c₁ c₂ : ℕ → T → ℕ} {j : ℕ} {s t : T} :
    jointLabel c₁ c₂ j s = jointLabel c₁ c₂ j t ↔ c₁ j s = c₁ j t ∧ c₂ j s = c₂ j t :=
  Nat.pair_eq_pair

theorem isNestedLabeling_jointLabel {c₁ c₂ : ℕ → T → ℕ} (h₁ : IsNestedLabeling c₁)
    (h₂ : IsNestedLabeling c₂) : IsNestedLabeling (jointLabel c₁ c₂) := fun j s t h => by
  rw [jointLabel_eq_iff] at h ⊢
  exact ⟨h₁ j s t h.1, h₂ j s t h.2⟩

/-- If both partitions at level `j` have at most `e^{2ʲ} − 1` sets (as in `γ_p`), their common
refinement has at most `e^{2ʲ⁺¹}` sets. -/
theorem encard_range_jointLabel_le {c₁ c₂ : ℕ → T → ℕ}
    (h₁ : ∀ j, ((range (c₁ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (h₂ : ∀ j, ((range (c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (j : ℕ) :
    ((range (jointLabel c₁ c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ (j + 1))) := by
  have hsub : range (jointLabel c₁ c₂ j) ⊆
      (fun q : ℕ × ℕ => Nat.pair q.1 q.2) '' (range (c₁ j) ×ˢ range (c₂ j)) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(c₁ j t, c₂ j t), ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩
  have h := (encard_le_encard hsub).trans (encard_image_le _ _)
  rw [encard_prod] at h
  have he1 : (1 : ℝ) ≤ Real.exp (2 ^ j) := Real.one_le_exp (by positivity)
  have he : (0 : ℝ) ≤ Real.exp (2 ^ j) - 1 := by linarith
  calc ((range (jointLabel c₁ c₂ j)).encard : ℝ≥0∞)
      ≤ (((range (c₁ j)).encard * (range (c₂ j)).encard : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 h
    _ = ((range (c₁ j)).encard : ℝ≥0∞) * (range (c₂ j)).encard := ENat.toENNReal_mul _ _
    _ ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) * ENNReal.ofReal (Real.exp (2 ^ j) - 1) :=
        mul_le_mul' (h₁ j) (h₂ j)
    _ = ENNReal.ofReal ((Real.exp (2 ^ j) - 1) * (Real.exp (2 ^ j) - 1)) :=
        (ENNReal.ofReal_mul he).symm
    _ ≤ ENNReal.ofReal (Real.exp (2 ^ (j + 1))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [pow_succ, mul_two, Real.exp_add]
        nlinarith

/-- The library's projection onto the chosen point of the partitioning set containing `t`
(`πⱼ t` in the proof of Theorem 2.2.19, p. 162). -/
noncomputable def partProj (c : ℕ → T → ℕ) (j : ℕ) (t : T) : T :=
  partRep c j ⟨c j t, mem_range_self t⟩

theorem partProj_label (c : ℕ → T → ℕ) (j : ℕ) (t : T) : c j (partProj c j t) = c j t :=
  partRep_spec c j _

theorem partProj_mem (c : ℕ → T → ℕ) (j : ℕ) (t : T) : partProj c j t ∈ partPoints c j :=
  ⟨_, rfl⟩

theorem partProj_congr {c : ℕ → T → ℕ} {j : ℕ} {s t : T} (h : c j s = c j t) :
    partProj c j s = partProj c j t :=
  congrArg (partRep c j) (Subtype.ext h)

theorem partProj_partProj_succ {c : ℕ → T → ℕ} (hc : IsNestedLabeling c) (j : ℕ) (t : T) :
    partProj c j (partProj c (j + 1) t) = partProj c j t :=
  partProj_congr (hc j _ _ (partProj_label c (j + 1) t))

omit [MeasurableSpace Ω] in
/-- Telescoping along the chain `t, π_{j₀+n} t, …, π_{j₀} t`. -/
theorem enorm_sub_proj_le (X : T → Ω → ℝ) (π : ℕ → T → T) (t : T) (ω : Ω) (j₀ : ℕ) :
    ∀ n : ℕ, ‖X t ω - X (π j₀ t) ω‖ₑ ≤ ‖X t ω - X (π (j₀ + n) t) ω‖ₑ +
      ∑ i ∈ Finset.range n, ‖X (π (j₀ + i + 1) t) ω - X (π (j₀ + i) t) ω‖ₑ
  | 0 => by simp
  | n + 1 => by
    refine (enorm_sub_proj_le X π t ω j₀ n).trans ?_
    rw [Finset.sum_range_succ]
    have h := enorm_sub_le_add (X t ω) (X (π (j₀ + n + 1) t) ω) (X (π (j₀ + n) t) ω)
    calc ‖X t ω - X (π (j₀ + n) t) ω‖ₑ +
          ∑ i ∈ Finset.range n, ‖X (π (j₀ + i + 1) t) ω - X (π (j₀ + i) t) ω‖ₑ
        ≤ (‖X t ω - X (π (j₀ + n + 1) t) ω‖ₑ +
            ‖X (π (j₀ + n + 1) t) ω - X (π (j₀ + n) t) ω‖ₑ) +
          ∑ i ∈ Finset.range n, ‖X (π (j₀ + i + 1) t) ω - X (π (j₀ + i) t) ω‖ₑ := by gcongr
      _ = _ := by rw [← add_assoc]; ring_nf

theorem ofReal_mul_two_pow {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    ENNReal.ofReal (x * 2 ^ j) = ENNReal.ofReal x * ENNReal.ofReal (2 ^ ((j : ℝ) / 1)) := by
  rw [div_one, Real.rpow_natCast, ENNReal.ofReal_mul hx]

theorem ofReal_sqrt_mul_two_pow {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    ENNReal.ofReal √(x * 2 ^ j) = ENNReal.ofReal √x * ENNReal.ofReal (2 ^ ((j : ℝ) / 2)) := by
  rw [Real.sqrt_mul hx, ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow ((2 : ℝ) ^ j),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 3
  ring

theorem edist_le_ediam_of_mem' (e : EDist T) {s : Set T} {u v : T} (hu : u ∈ s) (hv : v ∈ s) :
    @edist T e u v ≤ @Metric.ediam T e s := by
  unfold Metric.ediam
  exact le_iSup₂_of_le u hu (le_iSup₂_of_le v hv le_rfl)

/-- The series `sup_t ∑ⱼ diam(Tⱼ(t), d) 2^{j/p}` whose infimum over partitions is `γ_p(T, d)`
(p. 160), for a distance `d` given as an `EDist` structure (the library's; no metric axioms are
needed). -/
noncomputable def gammaSeries (e : EDist T) (c : ℕ → T → ℕ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ t, ∑' j : ℕ, @Metric.ediam T e (partCell c j t) * ENNReal.ofReal (2 ^ ((j : ℝ) / p))

theorem gammaFunctional_eq_iInf_gammaSeries [m : PseudoEMetricSpace T] (p : ℝ) :
    gammaFunctional T p = ⨅ (c : ℕ → T → ℕ) (_ : IsNestedLabeling c)
      (_ : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)),
      gammaSeries m.toEDist c p := rfl

theorem ediam_univ_le_gammaSeries [Nonempty T] (e : EDist T) {c : ℕ → T → ℕ}
    (h0 : (range (c 0)).encard ≤ 1) (p : ℝ) : @Metric.ediam T e univ ≤ gammaSeries e c p := by
  obtain ⟨t⟩ := ‹Nonempty T›
  have hcell : partCell c 0 t = univ :=
    eq_univ_of_forall fun s => encard_le_one_iff.1 h0 _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
  refine le_iSup_of_le t (le_trans ?_ (ENNReal.le_tsum 0))
  rw [hcell]
  simp

/-- The event `{|X_u − X_v| > y d₁(u, v) + √y d₂(u, v)}` of the tail hypothesis of
Theorem 2.2.19 (the library's name). -/
def mixedEvent (e₁ e₂ : EDist T) (X : T → Ω → ℝ) (u v : T) (y : ℝ) : Set Ω :=
  {ω | ENNReal.ofReal y * @edist T e₁ u v + ENNReal.ofReal √y * @edist T e₂ u v <
    ‖X u ω - X v ω‖ₑ}

theorem two_pow_add_ge (j₀ : ℕ) : ∀ i : ℕ, (2 : ℝ) ^ j₀ + i ≤ 2 ^ (j₀ + i)
  | 0 => by simp
  | i + 1 => by
    have h := two_pow_add_ge j₀ i
    have h1 : (1 : ℝ) ≤ 2 ^ (j₀ + i) := one_le_pow₀ one_le_two
    rw [← add_assoc, pow_succ]
    push_cast
    linarith

theorem sum_two_exp_le {y : ℝ} (hy : 2 ≤ y) (j₀ n : ℕ) :
    ∑ i ∈ Finset.range n, 2 * Real.exp (-(y * 2 ^ (j₀ + i))) ≤ 3 * Real.exp (-(y * 2 ^ j₀)) := by
  set r := Real.exp (-2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr3 : 3 * r ≤ 1 := by
    have h1 := Real.add_one_le_exp 2
    have h2 : r * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 : ℝ)]
  have hr1 : r < 1 := by linarith
  have hterm : ∀ i : ℕ, 2 * Real.exp (-(y * 2 ^ (j₀ + i))) ≤
      2 * Real.exp (-(y * 2 ^ j₀)) * r ^ i := by
    intro i
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    gcongr
    have h := two_pow_add_ge j₀ i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  calc ∑ i ∈ Finset.range n, 2 * Real.exp (-(y * 2 ^ (j₀ + i)))
      ≤ ∑ i ∈ Finset.range n, 2 * Real.exp (-(y * 2 ^ j₀)) * r ^ i :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * Real.exp (-(y * 2 ^ j₀)) * ∑ i ∈ Finset.Ico 0 n, r ^ i := by
        rw [Finset.mul_sum, Finset.range_eq_Ico]
    _ ≤ 2 * Real.exp (-(y * 2 ^ j₀)) * (r ^ 0 / (1 - r)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one hr0 hr1
    _ ≤ 3 * Real.exp (-(y * 2 ^ j₀)) := by
        rw [pow_zero]
        have hpos : 0 < 1 - r := by linarith
        have hE := Real.exp_pos (-(y * 2 ^ j₀))
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith

theorem exp_mul_two_exp_le {x : ℝ} (hx : 8 ≤ x) (k : ℕ) :
    Real.exp (2 ^ (k + 1 + 1)) * (2 * Real.exp (-(x * 2 ^ k))) ≤
      2 * Real.exp (-(x / 2 * 2 ^ k)) := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have h : Real.exp (2 ^ (k + 1 + 1)) * Real.exp (-(x * 2 ^ k)) ≤ Real.exp (-(x / 2 * 2 ^ k)) := by
    rw [← Real.exp_add]
    gcongr
    rw [pow_succ, pow_succ]
    nlinarith
  nlinarith [Real.exp_pos (2 ^ (k + 1 + 1) : ℝ), Real.exp_pos (-(x * 2 ^ k))]

end Chains

/-! ### The chaining argument for a finite set of indices -/

section Core

variable {T : Type*} (e₁ e₂ : EDist T) (X : T → Ω → ℝ) (c₁ c₂ : ℕ → T → ℕ)

theorem measure_biUnion_partPoints_le
    (htail : ∀ s t (y : ℝ), 0 < y → μ (mixedEvent e₁ e₂ X s t y) ≤
      ENNReal.ofReal (2 * Real.exp (-y)))
    (hc₁ : ∀ j, ((range (c₁ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (hc₂ : ∀ j, ((range (c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (j : ℕ) (π' : T → T) {y : ℝ} (hy : 0 < y) :
    μ (⋃ u ∈ partPoints (jointLabel c₁ c₂) j, mixedEvent e₁ e₂ X u (π' u) y) ≤
      ENNReal.ofReal (Real.exp (2 ^ (j + 1))) * ENNReal.ofReal (2 * Real.exp (-y)) := by
  have hcount : (partPoints (jointLabel c₁ c₂) j).Countable := countable_range _
  refine (measure_biUnion_le μ hcount _).trans ?_
  calc ∑' u : partPoints (jointLabel c₁ c₂) j, μ (mixedEvent e₁ e₂ X u (π' u) y)
      ≤ ∑' _u : partPoints (jointLabel c₁ c₂) j, ENNReal.ofReal (2 * Real.exp (-y)) :=
        ENNReal.tsum_le_tsum fun u => htail _ _ _ hy
    _ = ((partPoints (jointLabel c₁ c₂) j).encard : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.exp (-y)) := by rw [ENNReal.tsum_const]; rfl
    _ ≤ _ := by
        gcongr
        rw [encard_partPoints]
        exact encard_range_jointLabel_le hc₁ hc₂ j

/-- The chaining step of the proof of Theorem 2.2.19 (p. 162): for `x ≥ 8`, every `j₀` and
every finite `F ⊆ T`,
`P(max_{t ∈ F} |X_t − X_{π_{j₀} t}| > x Q₁ + √x Q₂) ≤ 3 e^{−x 2^{j₀} / 2}`, where
`Q_p = sup_t ∑ⱼ diam(T^p_j(t), d_p) 2^{j/p}` and `π_j t` is the chosen point of the set of the
common refinement containing `t`. -/
theorem measure_biSup_sub_proj_gt_le
    (htail : ∀ s t (y : ℝ), 0 < y → μ (mixedEvent e₁ e₂ X s t y) ≤
      ENNReal.ofReal (2 * Real.exp (-y)))
    (hn₁ : IsNestedLabeling c₁) (hn₂ : IsNestedLabeling c₂)
    (hc₁ : ∀ j, ((range (c₁ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (hc₂ : ∀ j, ((range (c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (F : Finset T) (j₀ : ℕ) {x : ℝ} (hx : 8 ≤ x) :
    μ {ω | ENNReal.ofReal x * gammaSeries e₁ c₁ 1 + ENNReal.ofReal √x * gammaSeries e₂ c₂ 2 <
        ⨆ t ∈ F, ‖X t ω - X (partProj (jointLabel c₁ c₂) j₀ t) ω‖ₑ} ≤
      ENNReal.ofReal (3 * Real.exp (-(x / 2 * 2 ^ j₀))) := by
  set c := jointLabel c₁ c₂ with hcdef
  set π := partProj c with hπdef
  have hn : IsNestedLabeling c := isNestedLabeling_jointLabel hn₁ hn₂
  set Q₁ := gammaSeries e₁ c₁ 1
  set Q₂ := gammaSeries e₂ c₂ 2
  set E := mixedEvent e₁ e₂ X with hEdef
  have hx0 : 0 < x := by linarith
  set f : T → ℕ → ℝ≥0∞ := fun t j =>
    ENNReal.ofReal x * (@Metric.ediam T e₁ (partCell c₁ j t) * ENNReal.ofReal (2 ^ ((j : ℝ) / 1)))
      + ENNReal.ofReal √x *
        (@Metric.ediam T e₂ (partCell c₂ j t) * ENNReal.ofReal (2 ^ ((j : ℝ) / 2))) with hfdef
  have hf : ∀ t, ∑' j, f t j ≤ ENNReal.ofReal x * Q₁ + ENNReal.ofReal √x * Q₂ := by
    intro t
    simp only [hfdef]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    gcongr
    · exact le_iSup (fun t => ∑' j : ℕ,
        @Metric.ediam T e₁ (partCell c₁ j t) * ENNReal.ofReal (2 ^ ((j : ℝ) / 1))) t
    · exact le_iSup (fun t => ∑' j : ℕ,
        @Metric.ediam T e₂ (partCell c₂ j t) * ENNReal.ofReal (2 ^ ((j : ℝ) / 2))) t
  have hlink : ∀ (ω : Ω) (t : T) (j : ℕ) (u v : T), c j u = c j t → c j v = c j t →
      ω ∉ E u v (x * 2 ^ j) → ‖X u ω - X v ω‖ₑ ≤ f t j := by
    intro ω t j u v hu hv hω
    simp only [hEdef, mixedEvent, mem_ofPred_eq, not_lt] at hω
    have hle := hω
    rw [hcdef, jointLabel_eq_iff] at hu hv
    calc ‖X u ω - X v ω‖ₑ
        ≤ ENNReal.ofReal (x * 2 ^ j) * @edist T e₁ u v +
            ENNReal.ofReal √(x * 2 ^ j) * @edist T e₂ u v := hle
      _ ≤ ENNReal.ofReal (x * 2 ^ j) * @Metric.ediam T e₁ (partCell c₁ j t) +
            ENNReal.ofReal √(x * 2 ^ j) * @Metric.ediam T e₂ (partCell c₂ j t) := by
          gcongr
          · exact edist_le_ediam_of_mem' e₁ hu.1 hv.1
          · exact edist_le_ediam_of_mem' e₂ hu.2 hv.2
      _ = f t j := by
          rw [ofReal_mul_two_pow hx0.le, ofReal_sqrt_mul_two_pow hx0.le, hfdef]
          ring
  have hbound : ∀ n : ℕ,
      μ {ω | ENNReal.ofReal x * Q₁ + ENNReal.ofReal √x * Q₂ < ⨆ t ∈ F, ‖X t ω - X (π j₀ t) ω‖ₑ}
        ≤ ENNReal.ofReal (3 * Real.exp (-(x / 2 * 2 ^ j₀))) +
          F.card * ENNReal.ofReal (2 * Real.exp (-(x * 2 ^ (j₀ + n)))) := by
    intro n
    set B₁ := ⋃ i ∈ Finset.range n, ⋃ u ∈ partPoints c (j₀ + i + 1),
      E u (π (j₀ + i) u) (x * 2 ^ (j₀ + i))
    set B₂ := ⋃ t ∈ F, E t (π (j₀ + n) t) (x * 2 ^ (j₀ + n))
    have hsub : {ω | ENNReal.ofReal x * Q₁ + ENNReal.ofReal √x * Q₂ <
        ⨆ t ∈ F, ‖X t ω - X (π j₀ t) ω‖ₑ} ⊆ B₁ ∪ B₂ := by
      intro ω hω
      by_contra hB
      rw [mem_ofPred_eq] at hω
      refine (not_lt.2 ?_) hω
      refine iSup₂_le fun t ht => (enorm_sub_proj_le X π t ω j₀ n).trans ?_
      calc ‖X t ω - X (π (j₀ + n) t) ω‖ₑ +
            ∑ i ∈ Finset.range n, ‖X (π (j₀ + i + 1) t) ω - X (π (j₀ + i) t) ω‖ₑ
          ≤ f t (j₀ + n) + ∑ i ∈ Finset.range n, f t (j₀ + i) := by
            gcongr with i hi
            · exact hlink ω t (j₀ + n) t (π (j₀ + n) t) rfl (partProj_label c _ t)
                (fun h => hB (Or.inr (mem_iUnion₂.2 ⟨t, ht, h⟩)))
            · have hu := partProj_mem c (j₀ + i + 1) t
              refine hlink ω t (j₀ + i) _ _ (hn _ _ _ (partProj_label c _ t))
                (partProj_label c _ t) ?_
              intro h
              refine hB (Or.inl (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨_, hu, ?_⟩⟩))
              rw [hπdef, partProj_partProj_succ hn]
              exact h
        _ = ∑ i ∈ Finset.range (n + 1), f t (j₀ + i) := by rw [Finset.sum_range_succ, add_comm]
        _ ≤ ∑' i, f t (j₀ + i) := ENNReal.sum_le_tsum _
        _ ≤ ∑' j, f t j := ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective j₀) _
        _ ≤ _ := hf t
    calc μ {ω | ENNReal.ofReal x * Q₁ + ENNReal.ofReal √x * Q₂ <
          ⨆ t ∈ F, ‖X t ω - X (π j₀ t) ω‖ₑ}
        ≤ μ (B₁ ∪ B₂) := measure_mono hsub
      _ ≤ μ B₁ + μ B₂ := measure_union_le _ _
      _ ≤ ∑ i ∈ Finset.range n, μ (⋃ u ∈ partPoints c (j₀ + i + 1),
            E u (π (j₀ + i) u) (x * 2 ^ (j₀ + i))) +
          ∑ t ∈ F, μ (E t (π (j₀ + n) t) (x * 2 ^ (j₀ + n))) :=
          add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
      _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (2 * Real.exp (-(x / 2 * 2 ^ (j₀ + i)))) +
          ∑ _t ∈ F, ENNReal.ofReal (2 * Real.exp (-(x * 2 ^ (j₀ + n)))) := by
          gcongr with i _ t _
          · refine (measure_biUnion_partPoints_le e₁ e₂ X c₁ c₂ htail hc₁ hc₂ (j₀ + i + 1)
              (π (j₀ + i)) (by positivity)).trans ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (exp_mul_two_exp_le hx (j₀ + i))
          · exact htail _ _ _ (by positivity)
      _ ≤ _ := by
          gcongr ?_ + ?_
          · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
            exact ENNReal.ofReal_le_ofReal (sum_two_exp_le (by linarith) j₀ n)
          · rw [Finset.sum_const, nsmul_eq_mul]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (3 * Real.exp (-(x / 2 * 2 ^ j₀))) +
      F.card * ENNReal.ofReal (2 * Real.exp (-(x * 2 ^ (j₀ + n))))) atTop
      (𝓝 (ENNReal.ofReal (3 * Real.exp (-(x / 2 * 2 ^ j₀))) + F.card * ENNReal.ofReal 0)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_)
      (Or.inr (ENNReal.natCast_ne_top _)))
    have h1 : Tendsto (fun n : ℕ => x * 2 ^ (j₀ + n)) atTop atTop :=
      Tendsto.const_mul_atTop hx0 ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (tendsto_atTop_mono (fun n => (le_add_self : n ≤ j₀ + n)) tendsto_id))
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    simpa [Function.comp_def] using h2
  rw [ENNReal.ofReal_zero, mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

theorem partProj_zero_eq {c₁ c₂ : ℕ → T → ℕ} (h₁ : (range (c₁ 0)).encard ≤ 1)
    (h₂ : (range (c₂ 0)).encard ≤ 1) (s t : T) :
    partProj (jointLabel c₁ c₂) 0 s = partProj (jointLabel c₁ c₂) 0 t :=
  partProj_congr (jointLabel_eq_iff.2 ⟨encard_le_one_iff.1 h₁ _ _ ⟨s, rfl⟩ ⟨t, rfl⟩,
    encard_le_one_iff.1 h₂ _ _ ⟨s, rfl⟩ ⟨t, rfl⟩⟩)

omit [MeasurableSpace Ω] in
theorem biSup_enorm_sub_le_two_mul (F : Finset T) (t₀ : T) (ω : Ω) :
    ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ ≤ 2 * ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ := by
  refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
  have hs' := le_iSup₂ (f := fun t (_ : t ∈ F) => ‖X t ω - X t₀ ω‖ₑ) s hs
  have ht' := le_iSup₂ (f := fun t (_ : t ∈ F) => ‖X t ω - X t₀ ω‖ₑ) t ht
  calc ‖X s ω - X t ω‖ₑ ≤ ‖X s ω - X t₀ ω‖ₑ + ‖X t₀ ω - X t ω‖ₑ := enorm_sub_le_add _ _ _
    _ = ‖X s ω - X t₀ ω‖ₑ + ‖X t ω - X t₀ ω‖ₑ := by rw [← enorm_neg (X t₀ ω - X t ω), neg_sub]
    _ ≤ _ := by rw [two_mul]; exact add_le_add hs' ht'

/-- **Theorem 2.2.19**, bound on the mean, for a finite set `F` and partitions:
`E max_{s,t ∈ F} |X_s − X_t| ≤ 28 (Q₁ + Q₂)` (constant `28` is the library's). -/
theorem lintegral_biSup_sub_le_finset [IsProbabilityMeasure μ] (hX : ∀ t, AEMeasurable (X t) μ)
    (htail : ∀ s t (y : ℝ), 0 < y → μ (mixedEvent e₁ e₂ X s t y) ≤
      ENNReal.ofReal (2 * Real.exp (-y)))
    (hn₁ : IsNestedLabeling c₁) (hn₂ : IsNestedLabeling c₂)
    (hc₁ : ∀ j, ((range (c₁ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (hc₂ : ∀ j, ((range (c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (F : Finset T) :
    ∫⁻ ω, ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ ∂μ ≤
      28 * (gammaSeries e₁ c₁ 1 + gammaSeries e₂ c₂ 2) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨t₁, -⟩
  · simp
  set Q₁ := gammaSeries e₁ c₁ 1 with hQ₁
  set Q₂ := gammaSeries e₂ c₂ 2 with hQ₂
  by_cases hQ : Q₁ = ⊤ ∨ Q₂ = ⊤
  · rcases hQ with h | h <;> simp [h]
  push Not at hQ
  set t₀ := partProj (jointLabel c₁ c₂) 0 t₁
  have h01 := encard_le_one_of_le_exp_one_sub_one (by simpa using hc₁ 0)
  have h02 := encard_le_one_of_le_exp_one_sub_one (by simpa using hc₂ 0)
  have hπ0 : ∀ t, partProj (jointLabel c₁ c₂) 0 t = t₀ := fun t => partProj_zero_eq h01 h02 t t₁
  set Z : Ω → ℝ≥0∞ := fun ω => ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ with hZdef
  have hZfin : ∀ ω, Z ω ≠ ⊤ := fun ω =>
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun t _ => enorm_ne_top)
      (iSup₂_le fun t ht => Finset.single_le_sum (f := fun t => ‖X t ω - X t₀ ω‖ₑ)
        (fun _ _ => zero_le) ht)
  have hZm : AEMeasurable Z μ :=
    aemeasurable_biSup_countable (D := (F : Set T)) F.countable_toSet fun t _ =>
      ((hX t).sub (hX t₀)).enorm
  set Zr : Ω → ℝ := fun ω => (Z ω).toReal with hZrdef
  have hZr : ∀ ω, ENNReal.ofReal (|Zr ω| ^ 1) = Z ω := fun ω => by
    rw [pow_one, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hZfin ω)]
  set q₁ := Q₁.toReal
  set q₂ := Q₂.toReal
  have hq₁ : 0 ≤ q₁ := ENNReal.toReal_nonneg
  have hq₂ : 0 ≤ q₂ := ENNReal.toReal_nonneg
  have htailZ : ∀ x : ℝ, max 4 1 < x → μ {ω | x * (2 * q₁) + √x * (√2 * q₂) < |Zr ω|} ≤
      ENNReal.ofReal (3 * Real.exp (-((1 : ℕ) * x))) := by
    intro x hx
    have hx4 : 4 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hA := measure_biSup_sub_proj_gt_le e₁ e₂ X c₁ c₂ htail hn₁ hn₂ hc₁ hc₂ F 0
      (x := 2 * x) (by linarith)
    simp only [hπ0] at hA
    refine (measure_mono fun ω hω => ?_).trans (hA.trans_eq ?_)
    · have hω' : x * (2 * q₁) + √x * (√2 * q₂) < |Zr ω| := hω
      rw [abs_of_nonneg ENNReal.toReal_nonneg] at hω'
      have he : x * (2 * q₁) + √x * (√2 * q₂) = 2 * x * q₁ + √(2 * x) * q₂ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [he] at hω'
      have hlt := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hZfin ω)).2 hω'
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := 2 * x) (by positivity),
        ENNReal.ofReal_mul (p := √(2 * x)) (Real.sqrt_nonneg _),
        ENNReal.ofReal_toReal hQ.1, ENNReal.ofReal_toReal hQ.2] at hlt
      exact hlt
    · congr 2
      simp
  have hP := lintegral_abs_pow_le_of_tail (μ := μ) (X := Zr) hZm.ennreal_toReal
    (by positivity) (by positivity) (by norm_num : (0 : ℝ) ≤ 3) le_rfl htailZ
  simp_rw [hZr] at hP
  have hsq : √2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  calc ∫⁻ ω, ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ ∂μ ≤ ∫⁻ ω, 2 * Z ω ∂μ :=
        lintegral_mono fun ω => biSup_enorm_sub_le_two_mul X F t₀ ω
    _ = 2 * ∫⁻ ω, Z ω ∂μ := lintegral_const_mul' 2 Z (by norm_num)
    _ ≤ 2 * ENNReal.ofReal ((max 4 1 ^ 1 + 3) * (2 * q₁ + √2 * q₂) ^ 1) := by gcongr
    _ ≤ 2 * ENNReal.ofReal (14 * q₁ + 14 * q₂) := by
        gcongr
        rw [pow_one, pow_one, show max (4 : ℝ) 1 = 4 by norm_num]
        nlinarith
    _ = 28 * (Q₁ + Q₂) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal hQ.1, ENNReal.ofReal_toReal hQ.2]
        norm_num
        ring

/-- **Theorem 2.2.19**, tail bound, for a finite set `F` and partitions: for every `x > 0`,
`P(max_{s,t ∈ F} |X_s − X_t| > 38 ((Q₁ + x diam(T, d₁)) + (Q₂ + √x diam(T, d₂)))) ≤ 2 e^{−x}`.
The proof is a direct union bound with `2^{j₀} ≈ x` (the library's route; see the module
docstring). -/
theorem measure_biSup_sub_gt_le_finset
    (htail : ∀ s t (y : ℝ), 0 < y → μ (mixedEvent e₁ e₂ X s t y) ≤
      ENNReal.ofReal (2 * Real.exp (-y)))
    (hn₁ : IsNestedLabeling c₁) (hn₂ : IsNestedLabeling c₂)
    (hc₁ : ∀ j, ((range (c₁ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (hc₂ : ∀ j, ((range (c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (F : Finset T) {x : ℝ} (hx : 0 < x) :
    μ {ω | 38 * ((gammaSeries e₁ c₁ 1 + ENNReal.ofReal x * @Metric.ediam T e₁ univ) +
        (gammaSeries e₂ c₂ 2 + ENNReal.ofReal √x * @Metric.ediam T e₂ univ)) <
        ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ} ≤ ENNReal.ofReal (2 * Real.exp (-x)) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨t₀, -⟩
  · simp
  have : Nonempty T := ⟨t₀⟩
  set c := jointLabel c₁ c₂
  set π := partProj c
  set Q₁ := gammaSeries e₁ c₁ 1
  set Q₂ := gammaSeries e₂ c₂ 2
  set D₁ := @Metric.ediam T e₁ univ
  set D₂ := @Metric.ediam T e₂ univ
  have hD₁ : D₁ ≤ Q₁ :=
    ediam_univ_le_gammaSeries e₁ (encard_le_one_of_le_exp_one_sub_one (by simpa using hc₁ 0)) 1
  have hD₂ : D₂ ≤ Q₂ :=
    ediam_univ_le_gammaSeries e₂ (encard_le_one_of_le_exp_one_sub_one (by simpa using hc₂ 0)) 2
  set j₀ := Nat.log 2 ⌊x⌋₊ with hj₀
  set M : ℝ := 2 ^ j₀ with hMdef
  have hM1 : 1 ≤ M := one_le_pow₀ one_le_two
  have hxM : x < 2 * M := by
    have h := Nat.lt_pow_succ_log_self one_lt_two ⌊x⌋₊
    have h' : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    have h'' : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ 2 ^ (j₀ + 1) := by exact_mod_cast h
    rw [pow_succ] at h''
    linarith
  have hMx : M ≤ x + 1 := by
    rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
    · have : M = 1 := by rw [hMdef, hj₀, h0]; simp
      linarith
    · have h1 := Nat.pow_log_le_self 2 hpos.ne'
      have h2 : M ≤ ⌊x⌋₊ := by rw [hMdef, hj₀]; exact_mod_cast h1
      have h3 := Nat.floor_le hx.le
      linarith
  -- the chaining part, with `x = 16`
  set A := {ω | ENNReal.ofReal 16 * Q₁ + ENNReal.ofReal √16 * Q₂ <
    ⨆ t ∈ F, ‖X t ω - X (π j₀ t) ω‖ₑ}
  have hA : μ A ≤ ENNReal.ofReal (Real.exp (-x)) := by
    refine (measure_biSup_sub_proj_gt_le e₁ e₂ X c₁ c₂ htail hn₁ hn₂ hc₁ hc₂ F j₀
      (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (-(16 / 2 * M)) ≤ Real.exp (-x + -6) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add] at h1
    have h2 : 3 * Real.exp (-6) ≤ 1 := by
      have h3 := Real.add_one_le_exp 6
      have h4 : Real.exp (-6) * Real.exp 6 = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-6 : ℝ)]
    nlinarith [Real.exp_pos (-x)]
  -- the base part
  set y := x + 2 * M + 1 with hydef
  have hy : 0 < y := by linarith
  set B := ⋃ u ∈ partPoints c j₀, mixedEvent e₁ e₂ X u t₀ y
  have hB : μ B ≤ ENNReal.ofReal (Real.exp (-x)) := by
    refine (measure_biUnion_partPoints_le e₁ e₂ X c₁ c₂ htail hc₁ hc₂ j₀ (fun _ => t₀) hy).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (2 ^ (j₀ + 1)) * Real.exp (-y) = Real.exp (-x) * Real.exp (-1) := by
      rw [← Real.exp_add, ← Real.exp_add, pow_succ, ← hMdef, hydef]
      ring_nf
    have h1 := Real.add_one_le_exp 1
    have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h5 : 2 * Real.exp (-1) ≤ 1 := by nlinarith [Real.exp_pos (-1 : ℝ)]
    nlinarith [Real.exp_pos (-x), Real.exp_pos (-1 : ℝ)]
  have h16 : ENNReal.ofReal √16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hy3 : ENNReal.ofReal y ≤ 3 * ENNReal.ofReal x + 3 := by
    calc ENNReal.ofReal y ≤ ENNReal.ofReal (3 * x + 3) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 3 * ENNReal.ofReal x + 3 := by
          rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hsy : ENNReal.ofReal √y ≤ 2 * ENNReal.ofReal √x + 2 := by
    have hsx := Real.sq_sqrt hx.le
    have hs0 := Real.sqrt_nonneg x
    calc ENNReal.ofReal √y ≤ ENNReal.ofReal (2 * √x + 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc √y ≤ √((2 * √x + 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * √x + 2 := Real.sqrt_sq (by positivity)
      _ = 2 * ENNReal.ofReal √x + 2 := by
          rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hsub : {ω | 38 * ((Q₁ + ENNReal.ofReal x * D₁) + (Q₂ + ENNReal.ofReal √x * D₂)) <
      ⨆ s ∈ F, ⨆ t ∈ F, ‖X s ω - X t ω‖ₑ} ⊆ A ∪ B := by
    intro ω hω
    by_contra hAB
    simp only [mem_union, not_or] at hAB
    obtain ⟨hA', hB'⟩ := hAB
    have hA'' : ⨆ t ∈ F, ‖X t ω - X (π j₀ t) ω‖ₑ ≤
        ENNReal.ofReal 16 * Q₁ + ENNReal.ofReal √16 * Q₂ := not_lt.1 hA'
    have hB'' : ∀ u ∈ partPoints c j₀,
        ‖X u ω - X t₀ ω‖ₑ ≤ ENNReal.ofReal y * D₁ + ENNReal.ofReal √y * D₂ := by
      intro u hu
      have h : ‖X u ω - X t₀ ω‖ₑ ≤ ENNReal.ofReal y * @edist T e₁ u t₀ +
          ENNReal.ofReal √y * @edist T e₂ u t₀ := not_lt.1 fun h => hB' (mem_biUnion hu h)
      refine h.trans ?_
      gcongr
      · exact edist_le_ediam_of_mem' e₁ (mem_univ _) (mem_univ _)
      · exact edist_le_ediam_of_mem' e₂ (mem_univ _) (mem_univ _)
    have hZ : ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ ≤
        19 * ((Q₁ + ENNReal.ofReal x * D₁) + (Q₂ + ENNReal.ofReal √x * D₂)) := by
      refine iSup₂_le fun t ht => ?_
      calc ‖X t ω - X t₀ ω‖ₑ ≤ ‖X t ω - X (π j₀ t) ω‖ₑ + ‖X (π j₀ t) ω - X t₀ ω‖ₑ :=
            enorm_sub_le_add _ _ _
        _ ≤ (ENNReal.ofReal 16 * Q₁ + ENNReal.ofReal √16 * Q₂) +
              (ENNReal.ofReal y * D₁ + ENNReal.ofReal √y * D₂) :=
            add_le_add ((le_iSup₂ (f := fun t (_ : t ∈ F) => ‖X t ω - X (π j₀ t) ω‖ₑ) t ht).trans
              hA'') (hB'' _ (partProj_mem c j₀ t))
        _ ≤ (16 * Q₁ + 4 * Q₂) + ((3 * ENNReal.ofReal x + 3) * D₁ +
              (2 * ENNReal.ofReal √x + 2) * D₂) := by
            rw [h16, show ENNReal.ofReal 16 = 16 by norm_num]
            gcongr
        _ = 16 * Q₁ + 4 * Q₂ + 3 * D₁ + 2 * D₂ + 3 * (ENNReal.ofReal x * D₁) +
              2 * (ENNReal.ofReal √x * D₂) := by ring
        _ ≤ 16 * Q₁ + 4 * Q₂ + 3 * Q₁ + 2 * Q₂ + 19 * (ENNReal.ofReal x * D₁) +
              19 * (ENNReal.ofReal √x * D₂) := by
            gcongr <;> norm_num
        _ ≤ 19 * Q₁ + 19 * Q₂ + 19 * (ENNReal.ofReal x * D₁) +
              19 * (ENNReal.ofReal √x * D₂) := by
            have e1 : 16 * Q₁ + 4 * Q₂ + 3 * Q₁ + 2 * Q₂ = 19 * Q₁ + 6 * Q₂ := by ring
            rw [e1]
            gcongr
            norm_num
        _ = _ := by ring
    rw [mem_ofPred_eq] at hω
    refine (not_lt.2 ?_) hω
    refine (biSup_enorm_sub_le_two_mul X F t₀ ω).trans ?_
    calc 2 * ⨆ t ∈ F, ‖X t ω - X t₀ ω‖ₑ ≤
          2 * (19 * ((Q₁ + ENNReal.ofReal x * D₁) + (Q₂ + ENNReal.ofReal √x * D₂))) := by
          gcongr
      _ = _ := by ring
  calc _ ≤ μ (A ∪ B) := measure_mono hsub
    _ ≤ μ A + μ B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-x)) + ENNReal.ofReal (Real.exp (-x)) := add_le_add hA hB
    _ = ENNReal.ofReal (2 * Real.exp (-x)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        ring_nf

end Core

/-! ### Separable processes -/

section Separable

open scoped Classical

variable {T : Type*} (e₁ e₂ : EDist T) (X : T → Ω → ℝ) (c₁ c₂ : ℕ → T → ℕ)

omit [MeasurableSpace Ω] in
theorem biSup_range_le_iSup_finset (f : ℕ → T) (g : T → T → ℝ≥0∞) :
    ⨆ s ∈ range f, ⨆ t ∈ range f, g s t ≤
      ⨆ n, ⨆ s ∈ (Finset.range n).image f, ⨆ t ∈ (Finset.range n).image f, g s t := by
  refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := ht
  refine le_iSup_of_le (max i j + 1) ?_
  have hi : f i ∈ (Finset.range (max i j + 1)).image f :=
    Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
  have hj : f j ∈ (Finset.range (max i j + 1)).image f :=
    Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ (Finset.range (max i j + 1)).image f) =>
    ⨆ t ∈ (Finset.range (max i j + 1)).image f, g s t) (f i) hi
    (le_iSup₂_of_le (f := fun t (_ : t ∈ (Finset.range (max i j + 1)).image f) => g (f i) t)
      (f j) hj le_rfl)

omit [MeasurableSpace Ω] in
theorem monotone_biSup_image_range (f : ℕ → T) (g : T → T → ℝ≥0∞) :
    Monotone fun n => ⨆ s ∈ (Finset.range n).image f, ⨆ t ∈ (Finset.range n).image f, g s t :=
  fun _ _ h => iSup₂_mono' fun s hs => ⟨s, Finset.image_subset_image (Finset.range_mono h) hs,
    iSup₂_mono' fun t ht => ⟨t, Finset.image_subset_image (Finset.range_mono h) ht, le_rfl⟩⟩

/-- **Theorem 2.2.19**, bound on the mean, partition form: for a separable process with the
mixed tail bound and nested partitions with at most `e^{2ʲ} − 1` sets at level `j`,
`E sup_{s,t} |X_s − X_t| ≤ 28 (sup_t ∑ⱼ diam(T¹ⱼ(t), d₁) 2ʲ + sup_t ∑ⱼ diam(T²ⱼ(t), d₂) 2^{j/2})`.
-/
theorem lintegral_iSup_sub_le_gammaSeries [IsProbabilityMeasure μ]
    (hX : ∀ t, AEMeasurable (X t) μ)
    (htail : ∀ s t (y : ℝ), 0 < y → μ (mixedEvent e₁ e₂ X s t y) ≤
      ENNReal.ofReal (2 * Real.exp (-y)))
    (hn₁ : IsNestedLabeling c₁) (hn₂ : IsNestedLabeling c₂)
    (hc₁ : ∀ j, ((range (c₁ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (hc₂ : ∀ j, ((range (c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    {D : Set T} (hD : D.Countable)
    (hsep : (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) :
    ∫⁻ ω, ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ ∂μ ≤ 28 * (gammaSeries e₁ c₁ 1 + gammaSeries e₂ c₂ 2) := by
  refine (lintegral_mono_ae hsep).trans ?_
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp
  obtain ⟨f, rfl⟩ := hD.exists_eq_range hDne
  set G : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ s ∈ (Finset.range n).image f, ⨆ t ∈ (Finset.range n).image f, ‖X s ω - X t ω‖ₑ
  have hGm : ∀ n, AEMeasurable (G n) μ := fun n =>
    aemeasurable_biSup_countable (D := ((Finset.range n).image f : Set T))
      (Finset.countable_toSet _) fun s _ =>
      aemeasurable_biSup_countable (D := ((Finset.range n).image f : Set T))
        (Finset.countable_toSet _) fun t _ => ((hX s).sub (hX t)).enorm
  calc ∫⁻ ω, ⨆ s ∈ range f, ⨆ t ∈ range f, ‖X s ω - X t ω‖ₑ ∂μ ≤ ∫⁻ ω, ⨆ n, G n ω ∂μ :=
        lintegral_mono fun ω => biSup_range_le_iSup_finset f _
    _ = ⨆ n, ∫⁻ ω, G n ω ∂μ := lintegral_iSup' hGm (Eventually.of_forall fun ω =>
          monotone_biSup_image_range f (fun s t => ‖X s ω - X t ω‖ₑ))
    _ ≤ _ := iSup_le fun n =>
          lintegral_biSup_sub_le_finset e₁ e₂ X c₁ c₂ hX htail hn₁ hn₂ hc₁ hc₂ _

/-- **Theorem 2.2.19**, tail bound, partition form: for a separable process with the mixed tail
bound and every `x > 0`,
`P(sup_{s,t} |X_s − X_t| > 38 ((Q₁ + x diam(T, d₁)) + (Q₂ + √x diam(T, d₂)))) ≤ 2 e^{−x}`. -/
theorem measure_iSup_sub_gt_le_gammaSeries
    (htail : ∀ s t (y : ℝ), 0 < y → μ (mixedEvent e₁ e₂ X s t y) ≤
      ENNReal.ofReal (2 * Real.exp (-y)))
    (hn₁ : IsNestedLabeling c₁) (hn₂ : IsNestedLabeling c₂)
    (hc₁ : ∀ j, ((range (c₁ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (hc₂ : ∀ j, ((range (c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    {D : Set T} (hD : D.Countable)
    (hsep : (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) {x : ℝ} (hx : 0 < x) :
    μ {ω | 38 * ((gammaSeries e₁ c₁ 1 + ENNReal.ofReal x * @Metric.ediam T e₁ univ) +
        (gammaSeries e₂ c₂ 2 + ENNReal.ofReal √x * @Metric.ediam T e₂ univ)) <
        ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ} ≤ ENNReal.ofReal (2 * Real.exp (-x)) := by
  set a := 38 * ((gammaSeries e₁ c₁ 1 + ENNReal.ofReal x * @Metric.ediam T e₁ univ) +
    (gammaSeries e₂ c₂ 2 + ENNReal.ofReal √x * @Metric.ediam T e₂ univ))
  refine (measure_mono_ae (s := {ω | a < ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ})
    (t := {ω | a < ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ})
    (hsep.mono fun ω hω h => lt_of_lt_of_le h hω)).trans ?_
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · rw [show {ω | a < ⨆ s ∈ (∅ : Set T), ⨆ t ∈ (∅ : Set T), ‖X s ω - X t ω‖ₑ} = ∅ by
      ext ω; simp, measure_empty]
    exact zero_le
  obtain ⟨f, rfl⟩ := hD.exists_eq_range hDne
  set G : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ s ∈ (Finset.range n).image f, ⨆ t ∈ (Finset.range n).image f, ‖X s ω - X t ω‖ₑ
  have hsub : {ω | a < ⨆ s ∈ range f, ⨆ t ∈ range f, ‖X s ω - X t ω‖ₑ} ⊆
      ⋃ n, {ω | a < G n ω} := fun ω hω =>
    mem_iUnion.2 (lt_iSup_iff.1 (lt_of_lt_of_le hω (biSup_range_le_iSup_finset f _)))
  have hmono : Monotone fun n => {ω | a < G n ω} := fun m n h ω hω =>
    lt_of_lt_of_le hω (monotone_biSup_image_range f (fun s t => ‖X s ω - X t ω‖ₑ) h)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun n =>
    measure_biSup_sub_gt_le_finset e₁ e₂ X c₁ c₂ htail hn₁ hn₂ hc₁ hc₂ _ hx

end Separable

/-! ### Theorem 2.2.19 -/

section Main

variable {T : Type*}

/-- Continuity from below for strict upper level sets: if `P(S > b) ≤ B` for every `b > a`,
then `P(S > a) ≤ B`. -/
theorem measure_lt_le_of_forall_lt {S : Ω → ℝ≥0∞} {a B : ℝ≥0∞}
    (h : ∀ b, a < b → μ {ω | b < S ω} ≤ B) : μ {ω | a < S ω} ≤ B := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  have hsub : {ω | a < S ω} ⊆ ⋃ n : ℕ, {ω | a + (n : ℝ≥0∞)⁻¹ < S ω} := by
    intro ω hω
    obtain ⟨r, hr, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 (show a < S ω from hω)
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (r : ℝ≥0∞)) (by exact_mod_cast hr.ne')
    exact mem_iUnion.2 ⟨n, lt_of_le_of_lt (add_le_add le_rfl hn.le) hlt⟩
  have hmono : Monotone fun n : ℕ => {ω | a + (n : ℝ≥0∞)⁻¹ < S ω} := fun m n hmn ω hω =>
    lt_of_le_of_lt (add_le_add le_rfl (ENNReal.inv_le_inv.2 (Nat.cast_le.2 hmn))) hω
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => h _ (ENNReal.lt_add_right ha ?_)
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)

/-- **Theorem 2.2.19** (Maximal inequality, p. 161), `γ` form. Let `d₁, d₂` be semimetrics on
`T` (pseudo-emetric structures `m₁, m₂`) and `X` a separable process with
`P(|X_s − X_t| > x d₁(s, t) + √x d₂(s, t)) ≤ 2 e^{−x}` for all `s, t` and `x > 0`. Then
`E sup_{s,t} |X_s − X_t| ≤ 38 (γ₁(T, d₁) + γ₂(T, d₂))` and, for every `x > 0`,
`P(sup_{s,t} |X_s − X_t| > 38 ∑_{p=1,2} (γ_p(T, d_p) + x^{1/p} diam(T, d_p))) ≤ 2 e^{−x}`.
The constant `K = 38` is the library's (`28` suffices for the mean). -/
theorem genericChaining_twoMetrics [IsProbabilityMeasure μ] (m₁ m₂ : PseudoEMetricSpace T)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ)
    (htail : ∀ s t (x : ℝ), 0 < x → μ {ω | ENNReal.ofReal x * @edist T m₁.toEDist s t +
      ENNReal.ofReal √x * @edist T m₂.toEDist s t < ‖X s ω - X t ω‖ₑ} ≤
        ENNReal.ofReal (2 * Real.exp (-x)))
    {D : Set T} (hD : D.Countable)
    (hsep : (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) :
    ∫⁻ ω, ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ ∂μ ≤
        38 * (@gammaFunctional T m₁ 1 + @gammaFunctional T m₂ 2) ∧
      ∀ x : ℝ, 0 < x → μ {ω | 38 * ((@gammaFunctional T m₁ 1 +
          ENNReal.ofReal x * @Metric.ediam T m₁.toEDist univ) + (@gammaFunctional T m₂ 2 +
          ENNReal.ofReal √x * @Metric.ediam T m₂.toEDist univ)) <
          ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ} ≤ ENNReal.ofReal (2 * Real.exp (-x)) := by
  have h38 : (38 : ℝ≥0∞) ≠ 0 := by norm_num
  have h38' : (38 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine ⟨?_, fun x hx => ?_⟩
  · rw [@gammaFunctional_eq_iInf_gammaSeries T m₁, @gammaFunctional_eq_iInf_gammaSeries T m₂]
    simp_rw [ENNReal.iInf_add, ENNReal.add_iInf, ENNReal.mul_iInf_of_ne h38 h38']
    simp only [le_iInf_iff]
    intro c₁ hn₁ hc₁ c₂ hn₂ hc₂
    refine (lintegral_iSup_sub_le_gammaSeries m₁.toEDist m₂.toEDist X c₁ c₂ hX htail hn₁ hn₂
      hc₁ hc₂ hD hsep).trans ?_
    exact mul_le_mul_left (by norm_num) _
  · refine measure_lt_le_of_forall_lt fun b hb => ?_
    rw [@gammaFunctional_eq_iInf_gammaSeries T m₁, @gammaFunctional_eq_iInf_gammaSeries T m₂]
      at hb
    simp_rw [ENNReal.iInf_add, ENNReal.add_iInf, ENNReal.mul_iInf_of_ne h38 h38'] at hb
    simp only [iInf_lt_iff] at hb
    obtain ⟨c₁, hn₁, hc₁, c₂, hn₂, hc₂, hlt⟩ := hb
    refine (measure_mono fun ω (hω : b < _) => (hlt.trans hω : _)).trans ?_
    exact measure_iSup_sub_gt_le_gammaSeries m₁.toEDist m₂.toEDist X c₁ c₂ htail hn₁ hn₂ hc₁ hc₂
      hD hsep hx

/-- **Theorem 2.2.19** (Maximal inequality, p. 161), first display: there is a universal
constant `K` such that, under the hypotheses of `genericChaining_twoMetrics`, for all
sequences `T^p_0, T^p_1, …` with `|T^p_0| = 1` and `|T^p_j| ≤ ψ_p(4ʲ)` (`p = 1, 2`),
`E sup_{s,t} |X_s − X_t| ≤ K sup_t ∑ⱼ d₁(t, T¹ⱼ) 4ʲ + K sup_t ∑ⱼ d₂(t, T²ⱼ) 4ʲ`.
As in the book, the proof goes through Lemma 2.2.17 (`exists_gammaFunctional_le`, with
`r = 2` and `r = √2`). -/
theorem exists_genericChaining_twoMetrics_admissible :
    ∃ K : ℝ≥0, ∀ {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (m₁ m₂ : PseudoEMetricSpace T) (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      (∀ s t (x : ℝ), 0 < x → μ {ω | ENNReal.ofReal x * @edist T m₁.toEDist s t +
        ENNReal.ofReal √x * @edist T m₂.toEDist s t < ‖X s ω - X t ω‖ₑ} ≤
          ENNReal.ofReal (2 * Real.exp (-x))) →
      ∀ D : Set T, D.Countable →
      ((fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) →
      ∀ S₁ S₂ : ℕ → Set T, IsAdmissibleSeq (psiExp 1) S₁ → IsAdmissibleSeq (psiExp 2) S₂ →
      ∫⁻ ω, ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ ∂μ ≤
        K * (⨆ t, @chainSum T m₁ S₁ t) + K * ⨆ t, @chainSum T m₂ S₂ t := by
  obtain ⟨K₁, hK₁⟩ := exists_gammaFunctional_le (p := 1) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := exists_gammaFunctional_le (p := 2) (by norm_num)
  refine ⟨38 * max K₁ K₂, fun {Ω T} _ μ _ m₁ m₂ X hX htail D hD hsep S₁ S₂ hS₁ hS₂ => ?_⟩
  have h := (genericChaining_twoMetrics m₁ m₂ X hX htail hD hsep).1
  have h1 := @hK₁ T m₁ S₁ hS₁
  have h2 := @hK₂ T m₂ S₂ hS₂
  have hm1 : (K₁ : ℝ≥0∞) ≤ (max K₁ K₂ : ℝ≥0) := by exact_mod_cast le_max_left K₁ K₂
  have hm2 : (K₂ : ℝ≥0∞) ≤ (max K₁ K₂ : ℝ≥0) := by exact_mod_cast le_max_right K₁ K₂
  calc _ ≤ 38 * (@gammaFunctional T m₁ 1 + @gammaFunctional T m₂ 2) := h
    _ ≤ 38 * ((max K₁ K₂ : ℝ≥0) * (⨆ t, @chainSum T m₁ S₁ t) +
          (max K₁ K₂ : ℝ≥0) * ⨆ t, @chainSum T m₂ S₂ t) :=
        mul_le_mul_right (add_le_add (h1.trans (mul_le_mul_left hm1 _))
          (h2.trans (mul_le_mul_left hm2 _))) 38
    _ = _ := by simp only [ENNReal.coe_mul, ENNReal.coe_ofNat]; ring

end Main

end EmpiricalProcess
