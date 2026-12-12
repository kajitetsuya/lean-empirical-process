/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.MajorizingMeasure
import EmpiricalProcess.Maximal.GenericChainingPartitions

/-!
# Majorizing measures from partitions: the equivalence with `γ_p`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.2.6,
p. 165, states without proof that for the exponential Young functions `ψ_p` the infimum of
the majorizing measure integrals over all probability measures is equivalent to `γ_p(T, d)` up
to multiplicative constants. Here both directions are proved.

For a semimetric space `(T, d)`, a probability measure `μ` on `T` and `D(t, T) = sup_s d(t, s)`,
the majorizing measure integral is `I_μ(t) = ∫₀^{D(t,T)} ψ_p⁻¹(1/μ(B(t, ε))) dε`
(`majorizingIntegral`), with `ψ_p(x) = exp(xᵖ) − 1` and `ψ_p⁻¹(y) = (log(1 + y))^{1/p}`.

## Construction

Given labelings `c j : T → ℕ` encoding partitions `𝒜ⱼ` of `T` with `|𝒜ⱼ| ≤ e^{2ʲ} − 1`, choose
one point `t_A` in every `A ∈ 𝒜ⱼ` and set `μ = ∑ⱼ 2^{-(j+1)} |𝒜ⱼ|⁻¹ ∑_{A ∈ 𝒜ⱼ} δ_{t_A}`
(`partitionMeasure`). If `Δⱼ(t) = diam Aⱼ(t)` for the set `Aⱼ(t) ∋ t` of `𝒜ⱼ`, then
`μ(B(t, ε)) ≥ 2^{-(j+1)} / |𝒜ⱼ|` for `ε ≥ Δⱼ(t)`, so on `Δⱼ₊₁(t) < ε ≤ Δⱼ(t)` the integrand is at
most `(log(1 + 2^{j+2}(e^{2^{j+1}} − 1)))^{1/p} ≤ 4 · 2^{j/p}`
(`log_one_add_two_pow_mul_exp_rpow_le`). Since `𝒜₀ = {T}`, `D(t, T) ≤ Δ₀(t)`, and if
`∑ⱼ Δⱼ(t) 2^{j/p} < ∞` then `Δⱼ(t) → 0`, so these ranges cover
`(0, D(t, T))` and `I_μ(t) ≤ 4 ∑ⱼ Δⱼ(t) 2^{j/p}`.

## Main results

* `partitionMeasure`, `isProbabilityMeasure_partitionMeasure`,
  `partitionMeasureWeight_le_partitionMeasure`, `majorizingIntegral_partitionMeasure_le`.
* `iInf_iSup_majorizingIntegral_le_gammaFunctional`: for `p ≥ 1` and nonempty `T` (any
  σ-algebra), `inf_μ sup_t I_μ(t) ≤ 4 γ_p(T, d)`. For a σ-algebra in which balls are not
  measurable, `μ(B(t, ε))` is the outer measure, so the bound then says less about `μ`.
* `exists_gammaFunctional_le_iInf_majorizingIntegral`: the converse
  `γ_p(T, d) ≤ K inf_μ sup_t I_μ(t)`, from Theorem 2.2.20
  (`IsYoung.exists_admissible_le_majorizingIntegral`) and Lemma 2.2.17
  (`exists_gammaFunctional_le`); `T` carries an opens-measurable σ-algebra.

## Remarks

* The equivalence sentence of p. 165 concerns the integral of Theorem 2.2.20, with
  `ψ_p⁻¹(1/μ(B(t, ε)))`, as here; the integrand `√(log(1/μ(B(t, ε))))` appears on that page only
  in the chaining displays for `E sup |X_s − X_t|`. Since
  `ψ₂⁻¹(1/m) = √(log(1 + 1/m)) ≥ √(log(1/m))`, only the direction
  `inf_μ sup_t ∫ √(log(1/μ(B(t, ε)))) dε ≤ 4 γ₂(T, d)` transfers directly to that integrand. The
  converse for the `√log` integrand (from `ψ₂⁻¹(1/m) ≤ √(log 2) + √(log(1/m))` and a two-ball
  bound on the extra term) is `exists_gammaFunctional_two_le_iInf_sqrtLog` in
  `EmpiricalProcess.Maximal.MajorizingMeasureSqrtLog`.
* The nestedness of the partitions is not used in the construction.
* `T` must be nonempty: on the empty space there is no probability measure, the infimum is `∞`
  while `γ_p = 0`.
* The other claim of p. 165, that a convex combination of uniform measures on `ε`-nets has
  majorizing integral comparable to the entropy integral, is not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

section Construction

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]

/-- The weight `(2^{j+1} |𝒜ⱼ|)⁻¹` given to each set of the `j`-th partition, `|𝒜ⱼ|` the number
of sets (labels of `c j`). -/
noncomputable def partitionMeasureWeight (c : ℕ → T → ℕ) (j : ℕ) : ℝ≥0∞ :=
  (2 ^ (j + 1) * ((range (c j)).encard : ℝ≥0∞))⁻¹

/-- The majorizing measure built from a sequence of partitions: the mixture
`∑ⱼ 2^{-(j+1)} (uniform law on one chosen point of every set of the j-th partition)`. -/
noncomputable def partitionMeasure (c : ℕ → T → ℕ) : Measure T :=
  Measure.sum fun jk : (Σ j, range (c j)) =>
    partitionMeasureWeight c jk.1 • Measure.dirac (partRep c jk.1 jk.2)

/-- Every closed ball around `t` of radius at least `diam Tⱼ(t)` has mass at least the weight of
level `j` (it contains the chosen point of `Tⱼ(t)`). No measurability is needed. -/
theorem partitionMeasureWeight_le_partitionMeasure (c : ℕ → T → ℕ) (j : ℕ) (t : T) {r : ℝ≥0∞}
    (hr : ediam {s | c j s = c j t} ≤ r) :
    partitionMeasureWeight c j ≤ partitionMeasure c (closedEBall t r) := by
  set k : range (c j) := ⟨c j t, t, rfl⟩
  set x := partRep c j k
  have hx : c j x = c j t := partRep_spec c j k
  have hxB : x ∈ closedEBall t r :=
    mem_closedEBall.2 ((edist_le_ediam_of_mem (s := {s | c j s = c j t}) hx rfl).trans hr)
  calc partitionMeasureWeight c j
      = (partitionMeasureWeight c j • Measure.dirac x) (closedEBall t r) := by
        rw [Measure.smul_apply, Measure.dirac_apply_of_mem hxB, smul_eq_mul, mul_one]
    _ ≤ partitionMeasure c (closedEBall t r) :=
        Measure.le_iff'.1 (Measure.le_sum (fun jk : (Σ j, range (c j)) =>
          partitionMeasureWeight c jk.1 • Measure.dirac (partRep c jk.1 jk.2)) ⟨j, k⟩) _

omit [PseudoEMetricSpace T] in
/-- The partition measure is a probability measure when every partition has finitely many
sets. -/
theorem isProbabilityMeasure_partitionMeasure [Nonempty T] {c : ℕ → T → ℕ}
    (hfin : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≠ ⊤) :
    IsProbabilityMeasure (partitionMeasure c) := by
  constructor
  rw [partitionMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [ENNReal.tsum_sigma' (fun jk : (Σ j, range (c j)) => partitionMeasureWeight c jk.1)]
  have hj : ∀ j, ∑' _ : range (c j), partitionMeasureWeight c j = (2⁻¹) ^ j * 2⁻¹ := by
    intro j
    rw [ENNReal.tsum_set_const, partitionMeasureWeight]
    set N : ℝ≥0∞ := ((range (c j)).encard : ℝ≥0∞)
    have hN0 : N ≠ 0 := by simp [N]
    have h2 : (2 : ℝ≥0∞) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2' : (2 : ℝ≥0∞) ^ (j + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.mul_inv (Or.inl h2) (Or.inl h2'), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel hN0 (hfin j), mul_one, pow_succ,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ENNReal.inv_pow]
  simp_rw [hj]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

end Construction

/-- The numerical inequality behind the majorizing measure of a partition sequence:
`(log (1 + 2^{j+2} (e^{2^{j+1}} − 1)))^{1/p} ≤ 4 · 2^{j/p}` for `p ≥ 1`. -/
theorem log_one_add_two_pow_mul_exp_rpow_le {p : ℝ} (hp : 1 ≤ p) (j : ℕ) :
    Real.log (1 + 2 ^ (j + 2) * (Real.exp (2 ^ (j + 1)) - 1)) ^ (1 / p) ≤
      4 * 2 ^ ((j : ℝ) / p) := by
  have hp0 : 0 < p := by linarith
  set E := Real.exp (2 ^ (j + 1))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have h2 : (1 : ℝ) ≤ 2 ^ (j + 2) := one_le_pow₀ (by norm_num)
  have h1 : 1 + 2 ^ (j + 2) * (E - 1) ≤ 2 ^ (j + 2) * E := by nlinarith
  have hpos : 0 < 1 + 2 ^ (j + 2) * (E - 1) := by nlinarith
  have hj2 : ((j : ℝ) + 2) ≤ 2 ^ (j + 1) := by
    have : j + 2 ≤ 2 ^ (j + 1) := Nat.lt_two_pow_self
    exact_mod_cast this
  have hlog : Real.log (1 + 2 ^ (j + 2) * (E - 1)) ≤ 4 * 2 ^ j := by
    calc Real.log (1 + 2 ^ (j + 2) * (E - 1)) ≤ Real.log (2 ^ (j + 2) * E) :=
          Real.log_le_log hpos h1
      _ = (j + 2 : ℕ) * Real.log 2 + 2 ^ (j + 1) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      _ ≤ 4 * 2 ^ j := by
          have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
          have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          push_cast
          have : ((j : ℝ) + 2) * Real.log 2 ≤ (j : ℝ) + 2 := by nlinarith
          rw [pow_succ] at hj2 ⊢
          linarith
  have hlog0 : 0 ≤ Real.log (1 + 2 ^ (j + 2) * (E - 1)) := Real.log_nonneg (by nlinarith)
  calc Real.log (1 + 2 ^ (j + 2) * (E - 1)) ^ (1 / p) ≤ (4 * 2 ^ j : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow hlog0 hlog (by positivity)
    _ = (4 : ℝ) ^ (1 / p) * 2 ^ ((j : ℝ) / p) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        congr 2
        ring
    _ ≤ 4 * 2 ^ ((j : ℝ) / p) := by
        gcongr
        calc (4 : ℝ) ^ (1 / p) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp0]; exact hp)
          _ = 4 := Real.rpow_one 4

section Bound

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]

/-- **The majorizing measure of a partition sequence.** For `p ≥ 1` and labelings `c j` with at
most `e^{2ʲ} − 1` labels, the measure `partitionMeasure c` satisfies, for every `t`,
`∫₀^{D(t,T)} ψ_p⁻¹(1/μ(B(t, ε))) dε ≤ 4 ∑ⱼ diam(Tⱼ(t)) 2^{j/p}`. -/
theorem majorizingIntegral_partitionMeasure_le {p : ℝ} (hp : 1 ≤ p) {c : ℕ → T → ℕ}
    (hcount : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (t : T) :
    majorizingIntegral (psiExp p) (partitionMeasure c) t ≤
      4 * ∑' j : ℕ, ediam {s | c j s = c j t} * ENNReal.ofReal (2 ^ ((j : ℝ) / p)) := by
  classical
  set Δ : ℕ → ℝ≥0∞ := fun j => ediam {s | c j s = c j t} with hΔ
  set v : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (2 ^ ((j : ℝ) / p)) with hv
  by_cases htop : ∑' j, Δ j * v j = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hv1 : ∀ j, 1 ≤ v j := fun j =>
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by norm_num) (by positivity))
  have hΔ0 : Tendsto Δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top htop) (fun _ => zero_le)
      (fun j => le_mul_of_one_le_right' (hv1 j))
  -- the `0`-th partition has one set
  have hc0 : ∀ s, c 0 s = c 0 t := by
    have h := encard_le_one_of_le_exp_one_sub_one (by simpa using hcount 0)
    exact fun s => Set.encard_le_one_iff.1 h _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
  have hD : eccDist t ≤ Δ 0 :=
    iSup_le fun s => edist_le_ediam_of_mem (s := {s | c 0 s = c 0 t}) rfl (hc0 s)
  set S : ℕ → Set ℝ := fun j => {ε | Δ (j + 1) < ENNReal.ofReal ε ∧ ENNReal.ofReal ε ≤ Δ j}
    with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    (measurableSet_lt measurable_const ENNReal.measurable_ofReal).inter
      (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  have hSvol : ∀ j, volume (S j) ≤ Δ j := by
    intro j
    by_cases hj : Δ j = ⊤
    · rw [hj]; exact le_top
    have hsub : S j ⊆ Ioc 0 (Δ j).toReal := by
      rintro ε ⟨h1, h2⟩
      have hε : 0 < ε := ENNReal.ofReal_pos.1 ((zero_le).trans_lt h1)
      exact ⟨hε, (ENNReal.ofReal_le_iff_le_toReal hj).1 h2⟩
    calc volume (S j) ≤ volume (Ioc 0 (Δ j).toReal) := measure_mono hsub
      _ = Δ j := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hj]
  set b : ℕ → ℝ≥0∞ := fun j => 4 * v j with hb
  have hpt : ∀ ε ∈ {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t},
      youngInv (psiExp p) (partitionMeasure c (closedEBall t (ENNReal.ofReal ε)))⁻¹ ≤
        ∑' j, (S j).indicator (fun _ => b j) ε := by
    rintro ε ⟨hε0, hεD⟩
    have hpos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε0
    have hex : ∃ k, Δ k < ENNReal.ofReal ε := (hΔ0.eventually (gt_mem_nhds hpos)).exists
    have hk := Nat.find_spec hex
    have hk0 : Nat.find hex ≠ 0 := by
      intro h
      rw [h] at hk
      exact absurd (hεD.trans_le hD) (not_lt.2 hk.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hj1 : Δ (j + 1) < ENNReal.ofReal ε := by rw [hj] at hk; exact hk
    have hj2 : ENNReal.ofReal ε ≤ Δ j :=
      not_lt.1 (Nat.find_min hex (by rw [hj]; exact Nat.lt_succ_self j))
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [Set.indicator_of_mem (show ε ∈ S j from ⟨hj1, hj2⟩)]
    -- the mass of the ball
    have hw := partitionMeasureWeight_le_partitionMeasure c (j + 1) t hj1.le
    set E : ℝ := Real.exp (2 ^ (j + 1)) - 1 with hE
    have hE0 : 0 ≤ E := by
      have := Real.one_le_exp (show (0 : ℝ) ≤ 2 ^ (j + 1) by positivity)
      linarith
    set m : ℝ≥0∞ := ENNReal.ofReal (2 ^ (j + 2) * E) with hm
    have hinv : (partitionMeasure c (closedEBall t (ENNReal.ofReal ε)))⁻¹ ≤ m := by
      refine (ENNReal.inv_le_inv.2 hw).trans ?_
      rw [partitionMeasureWeight, inv_inv, hm, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      gcongr
      exact hcount (j + 1)
    refine (youngInv_mono _ hinv).trans ?_
    rw [youngInv_psiExp hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    show _ ≤ 4 * ENNReal.ofReal (2 ^ ((j : ℝ) / p))
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (log_one_add_two_pow_mul_exp_rpow_le hp j)
  calc majorizingIntegral (psiExp p) (partitionMeasure c) t
      ≤ ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t},
          ∑' j, (S j).indicator (fun _ => b j) ε :=
        setLIntegral_mono' (measurableSet_setOf_pos_ofReal_lt _) hpt
    _ ≤ ∫⁻ ε, ∑' j, (S j).indicator (fun _ => b j) ε := setLIntegral_le_lintegral _ _
    _ = ∑' j, b j * volume (S j) := by
        rw [lintegral_tsum fun j => (measurable_const.indicator (hSm j)).aemeasurable]
        exact tsum_congr fun j => lintegral_indicator_const (hSm j) (b j)
    _ ≤ ∑' j, b j * Δ j := ENNReal.tsum_le_tsum fun j => by gcongr; exact hSvol j
    _ = 4 * ∑' j, Δ j * v j := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => by rw [hb]; ring

/-- **The infimum of the majorizing measure integrals is at most `4 γ_p`** (van der Vaart and
Wellner (2023), §2.2.6, p. 165, stated there without proof): for `p ≥ 1` and every nonempty
semimetric space `T` with any σ-algebra (if balls are not measurable, `μ(B(t, ε))` is the outer
measure, and the bound says less about `μ`),
`inf_μ sup_t ∫₀^{D(t,T)} ψ_p⁻¹(1/μ(B(t, ε))) dε ≤ 4 γ_p(T, d)`, the infimum over probability
measures. The measure is built from a sequence of partitions (`partitionMeasure`); the
nestedness of the partitions is not used, so the bound holds with `γ_p` replaced by the
same functional over not necessarily nested partitions. -/
theorem iInf_iSup_majorizingIntegral_le_gammaFunctional {p : ℝ} (hp : 1 ≤ p) [Nonempty T] :
    ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t, majorizingIntegral (psiExp p) μ t ≤
      4 * gammaFunctional T p := by
  unfold gammaFunctional
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [ENNReal.mul_iInf_of_ne h4 h4']
  refine le_iInf fun c => ?_
  rw [ENNReal.mul_iInf_of_ne h4 h4']
  refine le_iInf fun _ => ?_
  rw [ENNReal.mul_iInf_of_ne h4 h4']
  refine le_iInf fun hcount => ?_
  have hfin : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≠ ⊤ := fun j =>
    ((hcount j).trans_lt ENNReal.ofReal_lt_top).ne
  refine iInf_le_of_le (partitionMeasure c)
    (iInf_le_of_le (isProbabilityMeasure_partitionMeasure hfin) ?_)
  rw [ENNReal.mul_iSup]
  exact iSup_mono fun t => majorizingIntegral_partitionMeasure_le hp hcount t

end Bound

/-- **Equivalence of `γ_p` and the majorizing measure functional, upper half** (§2.2.6,
p. 165): for `p ≥ 1` there is a constant `K` depending only on `p` such that
`γ_p(T, d) ≤ K inf_μ sup_t ∫₀^{D(t,T)} ψ_p⁻¹(1/μ(B(t, ε))) dε` for every nonempty semimetric
space with an opens-measurable σ-algebra; Theorem 2.2.20
(`IsYoung.exists_admissible_le_majorizingIntegral`) combined with Lemma 2.2.17
(`exists_gammaFunctional_le`). With `iInf_iSup_majorizingIntegral_le_gammaFunctional` the two
functionals are equivalent up to constants. -/
theorem exists_gammaFunctional_le_iInf_majorizingIntegral {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]
      [OpensMeasurableSpace T] [Nonempty T],
      gammaFunctional T p ≤
        K * ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ),
          ⨆ t, majorizingIntegral (psiExp p) μ t := by
  have hψ4 : 1 ≤ psiExp p 4 := by
    rw [psiExp]
    have h1 : (1 : ℝ) ≤ 4 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    have := Real.add_one_le_exp ((4 : ℝ) ^ p)
    linarith
  obtain ⟨K₁, hK₁⟩ := (isYoung_psiExp hp).exists_admissible_le_majorizingIntegral hψ4
  obtain ⟨K₂, hK₂⟩ := exists_gammaFunctional_le (p := p) (by linarith)
  refine ⟨K₂ * K₁ + 1, fun {T} _ _ _ _ => ?_⟩
  have h0 : ((K₂ * K₁ + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0) < K₂ * K₁ + 1 := by positivity
    exact_mod_cast this.ne'
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]
  refine le_iInf fun μ => ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]
  refine le_iInf fun _ => ?_
  obtain ⟨S, hS, -, hsum⟩ := hK₁ μ
  calc gammaFunctional T p ≤ K₂ * ⨆ t, chainSum S t := hK₂ S hS
    _ ≤ K₂ * (K₁ * ⨆ t, majorizingIntegral (psiExp p) μ t) := by
        gcongr
        exact le_self_add.trans hsum
    _ ≤ ((K₂ * K₁ + 1 : ℝ≥0) : ℝ≥0∞) * ⨆ t, majorizingIntegral (psiExp p) μ t := by
        rw [← mul_assoc]
        gcongr
        push_cast
        exact le_self_add

/-- Non-vacuity: `γ_p([0, 1]) < ∞` for `p ≥ 1`, from the equivalence and the bounded majorizing
integrals of Lebesgue measure (`iSup_majorizingIntegral_unitInterval_lt_top`). -/
theorem gammaFunctional_unitInterval_lt_top {p : ℝ} (hp : 1 ≤ p) :
    gammaFunctional unitInterval p < ⊤ := by
  obtain ⟨K, hK⟩ := exists_gammaFunctional_le_iInf_majorizingIntegral hp
  refine hK.trans_lt (lt_of_le_of_lt (mul_le_mul_right
    (iInf₂_le (f := fun (μ : Measure unitInterval) (_ : IsProbabilityMeasure μ) =>
      ⨆ t, majorizingIntegral (psiExp p) μ t) volume inferInstance) _)
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (iSup_majorizingIntegral_unitInterval_lt_top hp)))

/-- Non-vacuity of `iInf_iSup_majorizingIntegral_le_gammaFunctional`: on `[0, 1]` the infimum
of the majorizing integrals is finite, bounded by `4 γ_p([0, 1]) < ∞`. -/
example {p : ℝ} (hp : 1 ≤ p) :
    ⨅ (μ : Measure unitInterval) (_ : IsProbabilityMeasure μ),
      ⨆ t, majorizingIntegral (psiExp p) μ t < ⊤ :=
  (iInf_iSup_majorizingIntegral_le_gammaFunctional hp).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (gammaFunctional_unitInterval_lt_top hp))

end EmpiricalProcess
