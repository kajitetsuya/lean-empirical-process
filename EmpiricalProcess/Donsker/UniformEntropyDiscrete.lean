/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliUniformEntropy
import EmpiricalProcess.Maximal.UniformEntropySquares

/-!
# Uniform entropy over finitely discrete measures

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.: the uniform
entropy condition (2.5.1) (p. 192) takes a supremum over all finitely discrete probability
measures `Q`; the library's `uniformEntropyIntegral` and `uniformEntropyIntegrand` take it over
the empirical measures `ℙₙ` only (samples of every size). This file shows that **the two suprema
coincide exactly**, at the level of packing numbers, of the integrand of (2.5.1) and of the
integral `J` with the supremum of (2.5.1) outside the integral. The book's `J(δ, 𝓕 | F, L₂)` of
p. 330 takes its supremum over all *discrete* probability measures (countable support); it
equals these as well (`countablyDiscreteUniformEntropyIntegral_eq` in
`EmpiricalProcess.Donsker.UniformEntropyCountablyDiscrete`). It also proves the
scale invariance of standardized entropy used in the proof of Theorem 2.10.22 (p. 290:
"expressions of the type `N(ε‖F‖_{cR,r}, 𝓕, L_r(cR))` are constant in `c`").

## Main definitions

* `IsFinitelyDiscrete Q`: `Q = ∑ⱼ wⱼ δ_{xⱼ}` for finitely many points and weights `wⱼ ≥ 0`
  (not necessarily a probability measure).
* `lpUniformEntropyIntegrand r 𝓕 F ε`: `sup_{ℙₙ} ψ₂⁻¹(D(ε ‖F‖_{ℙₙ,r}, 𝓕, L_r(ℙₙ)))`, the
  integrand of (2.5.1) in `L_r` (supremum over empirical measures with `‖F‖_{ℙₙ,r} > 0`).
* `finitelyDiscreteUniformEntropyIntegrand r 𝓕 F ε`: the same supremum over all finitely discrete
  probability measures `Q` with `‖F‖_{Q,r} > 0`, the book's form.
* `finitelyDiscreteUniformEntropyIntegral 𝓕 F δ`: `J(δ, 𝓕 | F, L₂)` (p. 330) with the supremum
  of (2.5.1) (p. 192), over finitely discrete probability measures, outside the integral (the
  book's `J` runs over all discrete probability measures; it has the same value,
  `countablyDiscreteUniformEntropyIntegral_eq_finitelyDiscrete`).

## Main results

* `lpPackingNumber_le_of_le_smul`: if `Q ≤ a Q'` and `Q' ≤ b Q`, then
  `D((ab)^{1/r} ε ‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ D(ε ‖F‖_{Q',r}, 𝓕, L_r(Q'))`.
* `lpPackingNumber_smul_measure`: **scale invariance**, `D(ε‖F‖_{cQ,r}, 𝓕, L_r(cQ)) =
  D(ε‖F‖_{Q,r}, 𝓕, L_r(Q))` for `0 < c < ∞` (p. 290, proof of Theorem 2.10.22); the `L₂`
  case in the `toReal` radius form is `lpPackingNumber_smul_measure_standardized`
  (`EmpiricalProcess.Maximal.UniformEntropySquaresExamples`).
* `exists_empiricalMeasure_le_smul`: **rational approximation**; every nonzero finitely discrete
  `Q` is squeezed, `Q ≤ a ℙₙ` and `ℙₙ ≤ b Q`, between multiples of an empirical measure with
  `ab ≤ κ`, for any `κ > 1`.
* `lpPackingNumber_le_iSup_empiricalMeasure`, `iSup_lpPackingNumber_isFinitelyDiscrete_eq`: the
  supremum of standardized packing numbers over finitely discrete (probability) measures equals
  the supremum over empirical measures, for every `L_r`, radius and class.
* `finitelyDiscreteUniformEntropyIntegrand_eq`,
  `uniformEntropyIntegrand_eq_lpUniformEntropyIntegrand`:
  the integrand of (2.5.1) over finitely discrete measures is the library's.
* `finitelyDiscreteUniformEntropyIntegral_eq`: `J(δ, 𝓕 | F, L₂)` with the supremum over
  finitely discrete probability measures equals the library's `uniformEntropyIntegral`
  (supremum over empirical measures), for a measurable envelope;
  `measureEntropyIntegral_le_uniformEntropyIntegral` at a single finitely discrete measure.
* `discreteUniformEntropyIntegral_eq_uniformEntropyIntegral`: the integral
  `discreteUniformEntropyIntegral` over weighted empirical measures `ℙₙ · w` (used for
  Theorems 2.14.8–2.14.9 in `EmpiricalProcess.Maximal.UniformEntropySquares`) is the library's
  `uniformEntropyIntegral` as well.
* `HasUniformPackingBound.lpPackingNumber_le_of_isFinitelyDiscrete`: uniform packing bounds over
  empirical measures hold over all finitely discrete measures.

## Remarks

* The equalities are exact (no loss of constants in the radius). The supremum of separated sets
  is approached through finite separated sets; each satisfies finitely many strict inequalities,
  which survive a perturbation of the weights by a factor `κ` close to `1`. For the integral `J`
  (supremum outside the integral) one empirical measure must serve all radii at once; the slack
  `κ` is absorbed by the change of variables `u ↦ √κ u` and then `κ ↓ 1`.
* No measurability is needed for the packing-number statements; the envelope is measurable in
  the statements about `J` (to have `‖F‖_{Q,2} < ∞`).
* Packing numbers replace the book's covering numbers, and `ψ₂⁻¹(m) = √log(1 + m)` replaces
  `√log m`, as in `uniformEntropyIntegral`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Finitely discrete measures -/

/-- A measure is **finitely discrete** if it is a finite nonnegative combination of Dirac
masses, `Q = ∑ⱼ wⱼ δ_{xⱼ}` (p. 192: the book's `Q` are, in addition, probability measures). -/
def IsFinitelyDiscrete (Q : Measure 𝒳) : Prop :=
  ∃ (m : ℕ) (x : Fin m → 𝒳) (w : Fin m → ℝ≥0), Q = ∑ j, (w j : ℝ≥0∞) • Measure.dirac (x j)

/-- Empirical measures are finitely discrete. -/
theorem isFinitelyDiscrete_empiricalMeasure {n : ℕ} (y : Fin n → 𝒳) :
    IsFinitelyDiscrete (empiricalMeasure y) := by
  refine ⟨n, y, fun _ => (n : ℝ≥0)⁻¹, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalMeasure_zero]
  rw [empiricalMeasure, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.coe_inv (by exact_mod_cast hn.ne'), ENNReal.coe_natCast]

/-- A density with finite values turns a finitely discrete measure into a finitely discrete
measure: `(∑ⱼ wⱼ δ_{xⱼ}).withDensity L = ∑ⱼ wⱼ L(xⱼ) δ_{xⱼ}` (the measures `Rᵢ = L²_{α,i} Q` of
the proof of Theorem 2.10.22, p. 290). -/
theorem IsFinitelyDiscrete.withDensity {Q : Measure 𝒳} (hQ : IsFinitelyDiscrete Q)
    {L : 𝒳 → ℝ≥0∞} (hL : Measurable L) (hLtop : ∀ x, L x ≠ ⊤) :
    IsFinitelyDiscrete (Q.withDensity L) := by
  obtain ⟨m, x, w, rfl⟩ := hQ
  refine ⟨m, x, fun j => w j * (L (x j)).toNNReal, ?_⟩
  rw [← Measure.sum_fintype, withDensity_sum, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [withDensity_smul_measure, dirac_withDensity' hL, smul_smul, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (hLtop _)]

/-- The `L_r(Q)` norm of a measurable function under a finitely discrete `Q` is finite. -/
theorem IsFinitelyDiscrete.eLpNorm_ne_top {Q : Measure 𝒳} (hQ : IsFinitelyDiscrete Q)
    {F : 𝒳 → ℝ} (hF : Measurable F) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) :
    eLpNorm F r Q ≠ ⊤ := by
  obtain ⟨m, x, w, rfl⟩ := hQ
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr hF.aestronglyMeasurable]
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
  rw [lintegral_finsetSum_measure]
  refine ENNReal.sum_ne_top.2 fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (hF.eNorm.pow_const _), smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg eNorm_ne_top)

/-! ### Comparison of standardized packing numbers -/

/-- The comparison step: if `Q ≤ a Q'` and `Q' ≤ b Q`, a separation
`(ab)^{1/r} c ‖F‖_{Q,r} < ‖h‖_{Q,r}` in `L_r(Q)` gives `c ‖F‖_{Q',r} < ‖h‖_{Q',r}` in
`L_r(Q')`. No measurability is needed. -/
theorem lt_eLpNorm_of_le_smul {r : ℝ≥0∞} {Q Q' : Measure 𝒳} {a b : ℝ≥0∞} (hQ : Q ≤ a • Q')
    (hQ' : Q' ≤ b • Q) {F h : 𝒳 → ℝ} {c : ℝ≥0∞}
    (hlt : (a * b) ^ (1 / r).toReal * (c * eLpNorm F r Q) < eLpNorm h r Q) :
    c * eLpNorm F r Q' < eLpNorm h r Q' := by
  set s := (1 / r).toReal
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  have hhQ : eLpNorm h r Q ≤ a ^ s * eLpNorm h r Q' :=
    (eLpNorm_mono_measure _ hQ).trans (eLpNorm_smul_measure_le a _ r Q')
  have hFQ' : eLpNorm F r Q' ≤ b ^ s * eLpNorm F r Q :=
    (eLpNorm_mono_measure _ hQ').trans (eLpNorm_smul_measure_le b _ r Q)
  refine lt_of_mul_lt_mul_left' (a := a ^ s) ?_
  calc a ^ s * (c * eLpNorm F r Q') ≤ a ^ s * (c * (b ^ s * eLpNorm F r Q)) := by gcongr
    _ = (a * b) ^ s * (c * eLpNorm F r Q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs]; ring
    _ < eLpNorm h r Q := hlt
    _ ≤ a ^ s * eLpNorm h r Q' := hhQ

/-- **Comparison of standardized packing numbers.** If `Q ≤ a Q'` and `Q' ≤ b Q` (any measures,
any `a, b ∈ [0, ∞]`), then for every class `𝓕`, envelope `F` and `c`,
`D((ab)^{1/r} c ‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ D(c ‖F‖_{Q',r}, 𝓕, L_r(Q'))`. -/
theorem lpPackingNumber_le_of_le_smul {r : ℝ≥0∞} {Q Q' : Measure 𝒳} {a b : ℝ≥0∞}
    (hQ : Q ≤ a • Q') (hQ' : Q' ≤ b • Q) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (c : ℝ≥0∞) :
    lpPackingNumber r Q ((a * b) ^ (1 / r).toReal * (c * eLpNorm F r Q)) 𝓕 ≤
      lpPackingNumber r Q' (c * eLpNorm F r Q') 𝓕 :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun hS =>
    ⟨fun _ hf _ hg hfg => lt_eLpNorm_of_le_smul hQ hQ' (hS hf hg hfg), le_rfl⟩

/-- **Scale invariance of standardized entropy** (p. 290, proof of Theorem 2.10.22: expressions
`N(ε‖F‖_{cR,r}, 𝓕, L_r(cR))` are constant in `c`), for packing numbers and every `0 < k < ∞`:
`D(c ‖F‖_{kQ,r}, 𝓕, L_r(kQ)) = D(c ‖F‖_{Q,r}, 𝓕, L_r(Q))`. Any `L_r`; compare
`lpPackingNumber_smul_measure_standardized` (`L₂`, radius `u ‖F‖.toReal`). -/
theorem lpPackingNumber_smul_measure {r : ℝ≥0∞} (Q : Measure 𝒳) {k : ℝ≥0∞} (hk0 : k ≠ 0)
    (hktop : k ≠ ⊤) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (c : ℝ≥0∞) :
    lpPackingNumber r (k • Q) (c * eLpNorm F r (k • Q)) 𝓕 =
      lpPackingNumber r Q (c * eLpNorm F r Q) 𝓕 := by
  have h1 : Q = k⁻¹ • k • Q := by rw [smul_smul, ENNReal.inv_mul_cancel hk0 hktop, one_smul]
  have hk1 : k * k⁻¹ = 1 := ENNReal.mul_inv_cancel hk0 hktop
  have hk2 : k⁻¹ * k = 1 := ENNReal.inv_mul_cancel hk0 hktop
  refine le_antisymm ?_ ?_
  · have := lpPackingNumber_le_of_le_smul (r := r) (a := k) (b := k⁻¹) le_rfl h1.le 𝓕 F c
    rwa [hk1, ENNReal.one_rpow, one_mul] at this
  · have := lpPackingNumber_le_of_le_smul (r := r) (a := k⁻¹) (b := k) h1.le le_rfl 𝓕 F c
    rwa [hk2, ENNReal.one_rpow, one_mul] at this

/-! ### Rational approximation of finitely discrete measures -/

/-- Monotonicity of finite combinations of Dirac masses in the weights. -/
theorem sum_smul_dirac_le_sum_smul_dirac {m : ℕ} (x : Fin m → 𝒳) {c d : Fin m → ℝ≥0∞}
    (h : ∀ j, c j ≤ d j) :
    ∑ j, c j • Measure.dirac (x j) ≤ ∑ j, d j • Measure.dirac (x j) := by
  refine Measure.le_iff'.2 fun s => ?_
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_left (h j) _

/-- The empirical measure of the sample listing each `xⱼ` exactly `kⱼ` times is
`(∑ kⱼ)⁻¹ ∑ⱼ kⱼ δ_{xⱼ}`. -/
theorem exists_empiricalMeasure_eq_sum {m : ℕ} (x : Fin m → 𝒳) (k : Fin m → ℕ) :
    ∃ y : Fin (∑ j, k j) → 𝒳, ((∑ j, k j : ℕ) : ℝ≥0∞) • empiricalMeasure y =
      ∑ j, (k j : ℝ≥0∞) • Measure.dirac (x j) := by
  classical
  have hcard : Fintype.card (Σ j : Fin m, Fin (k j)) = ∑ j, k j := by
    simp [Fintype.card_sigma]
  set e : (Σ j : Fin m, Fin (k j)) ≃ Fin (∑ j, k j) := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => x (e.symm i).1, ?_⟩
  have hsum : ∑ i, Measure.dirac (x (e.symm i).1) =
      ∑ j, (k j : ℝ≥0∞) • Measure.dirac (x j) := by
    rw [Equiv.sum_comp e.symm (fun σ => Measure.dirac (x σ.1)), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rcases Nat.eq_zero_or_pos (∑ j, k j) with h0 | hpos
  · have hk : ∀ j, k j = 0 := fun j => (Finset.sum_eq_zero_iff.1 h0) j (Finset.mem_univ _)
    simp [hk]
  rw [empiricalMeasure, smul_smul, ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne')
    (ENNReal.natCast_ne_top _), one_smul, hsum]

/-- **Rational approximation of a finitely discrete measure.** Every nonzero finitely discrete
measure `Q` is squeezed between multiples of an empirical measure: for every `κ > 1` there are a
sample `y` and constants with `Q ≤ a ℙ_y`, `ℙ_y ≤ b Q` and `ab ≤ κ`. (Round the weights up to
multiples of `1/N` for `N` large.) -/
theorem exists_empiricalMeasure_le_smul {Q : Measure 𝒳} (hQ : IsFinitelyDiscrete Q)
    (hQ0 : Q ≠ 0) {κ : ℝ≥0} (hκ : 1 < κ) :
    ∃ (n : ℕ) (y : Fin n → 𝒳) (a b : ℝ≥0∞), Q ≤ a • empiricalMeasure y ∧
      empiricalMeasure y ≤ b • Q ∧ a * b ≤ κ := by
  obtain ⟨m, x, w, rfl⟩ := hQ
  set N : ℕ := ⌈∑ j, ((κ - 1) * w j)⁻¹⌉₊ + 1 with hNdef
  have hN0 : (N : ℝ≥0) ≠ 0 := by simp [hNdef]
  set k : Fin m → ℕ := fun j => ⌈(N : ℝ≥0) * w j⌉₊ with hkdef
  have hκ1 : κ = 1 + (κ - 1) := (add_tsub_cancel_of_le hκ.le).symm
  -- `N wⱼ ≤ kⱼ ≤ κ N wⱼ`
  have hlow : ∀ j, (N : ℝ≥0) * w j ≤ k j := fun j => Nat.le_ceil _
  have hup : ∀ j, (k j : ℝ≥0) ≤ κ * (N * w j) := by
    intro j
    by_cases hw : w j = 0
    · simp [hkdef, hw]
    have hpos : 0 < (κ - 1) * w j := mul_pos (tsub_pos_of_lt hκ) (pos_iff_ne_zero.2 hw)
    have hNj : ((κ - 1) * w j)⁻¹ ≤ N := by
      calc ((κ - 1) * w j)⁻¹ ≤ ∑ j, ((κ - 1) * w j)⁻¹ :=
            Finset.single_le_sum (f := fun j => ((κ - 1) * w j)⁻¹) (fun _ _ => zero_le)
              (Finset.mem_univ j)
        _ ≤ ⌈∑ j, ((κ - 1) * w j)⁻¹⌉₊ := Nat.le_ceil _
        _ ≤ N := by rw [hNdef]; push_cast; exact le_self_add
    have h1 : 1 ≤ (κ - 1) * (N * w j) := by
      calc (1 : ℝ≥0) = ((κ - 1) * w j)⁻¹ * ((κ - 1) * w j) := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ N * ((κ - 1) * w j) := by gcongr
        _ = (κ - 1) * (N * w j) := by ring
    have hc : (k j : ℝ≥0) < N * w j + 1 := Nat.ceil_lt_add_one (zero_le)
    calc (k j : ℝ≥0) ≤ N * w j + 1 := hc.le
      _ ≤ N * w j + (κ - 1) * (N * w j) := by gcongr
      _ = κ * (N * w j) := by
          conv_rhs => rw [hκ1]
          ring
  -- the total count is positive
  have hK : ∑ j, k j ≠ 0 := by
    intro h0
    apply hQ0
    refine Finset.sum_eq_zero fun j _ => ?_
    have hkj : k j = 0 := (Finset.sum_eq_zero_iff.1 h0) j (Finset.mem_univ _)
    have : (N : ℝ≥0) * w j = 0 := le_antisymm (by simpa [hkj] using hlow j) (zero_le)
    rw [(mul_eq_zero.1 this).resolve_left hN0]
    simp
  obtain ⟨y, hy⟩ := exists_empiricalMeasure_eq_sum x k
  set K : ℝ≥0∞ := ((∑ j, k j : ℕ) : ℝ≥0∞) with hKdef
  have hK0 : K ≠ 0 := by simpa [hKdef] using hK
  have hKtop : K ≠ ⊤ := ENNReal.natCast_ne_top _
  have hNe0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN0
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine ⟨_, y, K / N, κ * N / K, ?_, ?_, ?_⟩
  · -- `Q ≤ N⁻¹ ∑ kⱼ δ = (K/N) ℙ_y`
    have : ∑ j, (w j : ℝ≥0∞) • Measure.dirac (x j) ≤
        ∑ j, ((N : ℝ≥0∞)⁻¹ * k j) • Measure.dirac (x j) := by
      refine sum_smul_dirac_le_sum_smul_dirac x fun j => ?_
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hNe0) (Or.inl hNtop),
        mul_comm]
      exact_mod_cast hlow j
    refine this.trans (le_of_eq ?_)
    rw [ENNReal.div_eq_inv_mul, ← smul_smul, hy, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  · -- `ℙ_y = K⁻¹ ∑ kⱼ δ ≤ K⁻¹ ∑ κ N wⱼ δ = (κ N / K) Q`
    have hyK : empiricalMeasure y = K⁻¹ • ∑ j, (k j : ℝ≥0∞) • Measure.dirac (x j) := by
      rw [← hy, smul_smul, ENNReal.inv_mul_cancel hK0 hKtop, one_smul]
    rw [hyK]
    have : ∑ j, (k j : ℝ≥0∞) • Measure.dirac (x j) ≤
        ∑ j, ((κ : ℝ≥0∞) * N * w j) • Measure.dirac (x j) := by
      refine sum_smul_dirac_le_sum_smul_dirac x fun j => ?_
      have := hup j
      rw [← mul_assoc] at this
      exact_mod_cast this
    calc K⁻¹ • ∑ j, (k j : ℝ≥0∞) • Measure.dirac (x j)
        ≤ K⁻¹ • ∑ j, ((κ : ℝ≥0∞) * N * w j) • Measure.dirac (x j) := by
          refine Measure.le_iff'.2 fun s => ?_
          simp only [Measure.smul_apply, smul_eq_mul]
          gcongr
      _ = (κ * N / K) • ∑ j, (w j : ℝ≥0∞) • Measure.dirac (x j) := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, smul_smul, ENNReal.div_eq_inv_mul]
          ring_nf
  · rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    calc (N : ℝ≥0∞)⁻¹ * K * (K⁻¹ * (κ * N)) = κ * ((N : ℝ≥0∞)⁻¹ * N) * (K * K⁻¹) := by ring
      _ = κ := by rw [ENNReal.inv_mul_cancel hNe0 hNtop, ENNReal.mul_inv_cancel hK0 hKtop,
          mul_one, mul_one]
      _ ≤ κ := le_rfl

/-! ### The suprema over finitely discrete and over empirical measures coincide -/

/-- A domination `Q ≤ a Q'` transfers a nonzero envelope norm from `Q` to `Q'`. -/
theorem eLpNorm_ne_zero_of_le_smul {r : ℝ≥0∞} {Q Q' : Measure 𝒳} {a : ℝ≥0∞} (hQ : Q ≤ a • Q')
    {F : 𝒳 → ℝ} (hF : eLpNorm F r Q ≠ 0) : eLpNorm F r Q' ≠ 0 := by
  intro h0
  have : eLpNorm F r Q ≤ a ^ (1 / r).toReal * eLpNorm F r Q' :=
    (eLpNorm_mono_measure _ hQ).trans (eLpNorm_smul_measure_le a _ r Q')
  rw [h0, mul_zero] at this
  exact hF (le_antisymm this bot_le)

/-- **Finite separated sets transfer to empirical measures.** If `Q` is finitely discrete with
`‖F‖_{Q,r} ≠ 0` and the finite set `S` is separated at radius `c ‖F‖_{Q,r}` in `L_r(Q)`, then
some empirical measure `ℙ_y` has `‖F‖_{ℙ_y,r} ≠ 0` and `S` is separated at radius
`c ‖F‖_{ℙ_y,r}` in `L_r(ℙ_y)`. -/
theorem exists_empiricalMeasure_pairwise_lt {r : ℝ≥0∞} {Q : Measure 𝒳}
    (hQ : IsFinitelyDiscrete Q) {F : 𝒳 → ℝ} (hF : eLpNorm F r Q ≠ 0) {c : ℝ≥0∞}
    {S : Set (𝒳 → ℝ)} (hSfin : S.Finite)
    (hS : S.Pairwise fun f g => c * eLpNorm F r Q < eLpNorm (f - g) r Q) :
    ∃ (n : ℕ) (y : Fin n → 𝒳), eLpNorm F r (empiricalMeasure y) ≠ 0 ∧
      S.Pairwise fun f g => c * eLpNorm F r (empiricalMeasure y) <
        eLpNorm (f - g) r (empiricalMeasure y) := by
  set s := (1 / r).toReal
  set ρ := c * eLpNorm F r Q
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hF (by simp)
  -- a factor `κ > 1` preserving the finitely many strict inequalities
  have hκ : ∃ κ : ℝ≥0, 1 < κ ∧ ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      (κ : ℝ≥0∞) ^ s * ρ < eLpNorm (f - g) r Q := by
    by_cases hρ : ρ = ⊤
    · refine ⟨2, one_lt_two, fun f hf g hg hfg => ?_⟩
      exact absurd (hS hf hg hfg) (by rw [hρ]; exact not_top_lt)
    have ht : Tendsto (fun κ : ℝ≥0 => (κ : ℝ≥0∞) ^ s * ρ) (𝓝 1) (𝓝 ρ) := by
      have h1 : Tendsto (fun κ : ℝ≥0 => (κ : ℝ≥0∞) ^ s) (𝓝 1) (𝓝 1) := by
        have := ((ENNReal.continuous_rpow_const (y := s)).comp
          ENNReal.continuous_coe).tendsto 1
        simpa [Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hρ)
    have hev : ∀ᶠ κ : ℝ≥0 in 𝓝 1, ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        (κ : ℝ≥0∞) ^ s * ρ < eLpNorm (f - g) r Q := by
      refine (eventually_all_finite hSfin).2 fun f hf => (eventually_all_finite hSfin).2
        fun g hg => ?_
      by_cases hfg : f = g
      · exact Eventually.of_forall fun _ h => absurd hfg h
      · exact (ht.eventually (gt_mem_nhds (hS hf hg hfg))).mono fun _ h _ => h
    obtain ⟨κ, hκS, hκ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ≥0)))).exists
    exact ⟨κ, hκ1, hκS⟩
  obtain ⟨κ, hκ1, hκS⟩ := hκ
  obtain ⟨n, y, a, b, hQa, hyb, hab⟩ := exists_empiricalMeasure_le_smul hQ hQ0 hκ1
  have hab' : (a * b) ^ s ≤ (κ : ℝ≥0∞) ^ s := ENNReal.rpow_le_rpow hab ENNReal.toReal_nonneg
  refine ⟨n, y, eLpNorm_ne_zero_of_le_smul hQa hF, fun f hf g hg hfg => ?_⟩
  refine lt_eLpNorm_of_le_smul hQa hyb (lt_of_le_of_lt ?_ (hκS f hf g hg hfg))
  gcongr

/-- A bound on the sizes of all finite subsets bounds the size of a set. -/
theorem encard_le_of_forall_finite_subset {α : Type*} {S : Set α} {X : ℕ∞}
    (h : ∀ T ⊆ S, T.Finite → T.encard ≤ X) : S.encard ≤ X := by
  rcases S.finite_or_infinite with hS | hS
  · exact h S subset_rfl hS
  by_contra hX
  push Not at hX
  have hXtop : X ≠ ⊤ := ne_top_of_lt hX
  obtain ⟨T, hT, hTc⟩ := exists_subset_encard_eq (s := S) (k := X + 1) (by
    rw [hS.encard_eq]; exact le_top)
  have hTfin : T.Finite := by
    rw [← Set.encard_ne_top_iff, hTc]
    exact WithTop.add_ne_top.2 ⟨hXtop, ENat.one_ne_top⟩
  have := h T hT hTfin
  rw [hTc] at this
  exact absurd this (not_le.2 (ENat.lt_add_one_iff hXtop |>.2 le_rfl))

/-- **Finitely discrete measures do not enlarge standardized packing numbers.** For a finitely
discrete `Q` with `‖F‖_{Q,r} ≠ 0`,
`D(c ‖F‖_{Q,r}, 𝓕, L_r(Q)) ≤ sup_{ℙₙ} D(c ‖F‖_{ℙₙ,r}, 𝓕, L_r(ℙₙ))`, the supremum over the
empirical measures with `‖F‖_{ℙₙ,r} ≠ 0`. Any class, envelope, exponent and radius factor. -/
theorem lpPackingNumber_le_iSup_empiricalMeasure {r : ℝ≥0∞} {Q : Measure 𝒳}
    (hQ : IsFinitelyDiscrete Q) {F : 𝒳 → ℝ} (hF : eLpNorm F r Q ≠ 0) (𝓕 : Set (𝒳 → ℝ))
    (c : ℝ≥0∞) :
    lpPackingNumber r Q (c * eLpNorm F r Q) 𝓕 ≤
      ⨆ (n : ℕ) (y : Fin n → 𝒳) (_ : eLpNorm F r (empiricalMeasure y) ≠ 0),
        lpPackingNumber r (empiricalMeasure y) (c * eLpNorm F r (empiricalMeasure y)) 𝓕 := by
  refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  refine encard_le_of_forall_finite_subset fun T hT hTfin => ?_
  obtain ⟨n, y, hy, hTy⟩ := exists_empiricalMeasure_pairwise_lt hQ hF hTfin (hsep.mono hT)
  exact le_iSup_of_le n (le_iSup_of_le y (le_iSup_of_le hy
    (le_iSup₂_of_le T (hT.trans hS) (le_iSup_of_le hTy le_rfl))))

/-- A nonempty sample is needed for a nonzero envelope norm. -/
theorem pos_of_eLpNorm_empiricalMeasure_ne_zero {r : ℝ≥0∞} {F : 𝒳 → ℝ} {n : ℕ}
    {y : Fin n → 𝒳} (hy : eLpNorm F r (empiricalMeasure y) ≠ 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (by rw [empiricalMeasure_zero]; simp) hy
  · exact hn

/-- **Uniform packing numbers over finitely discrete measures** (the book's supremum, p. 192)
equal those over empirical measures (the library's): for every exponent `r`, class `𝓕`,
envelope `F` and radius factor `c`,
`sup_Q D(c ‖F‖_{Q,r}, 𝓕, L_r(Q)) = sup_{ℙₙ} D(c ‖F‖_{ℙₙ,r}, 𝓕, L_r(ℙₙ))`, the left supremum
over finitely discrete probability measures with `‖F‖_{Q,r} ≠ 0`. -/
theorem iSup_lpPackingNumber_isFinitelyDiscrete_eq (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ))
    (F : 𝒳 → ℝ) (c : ℝ≥0∞) :
    (⨆ (Q : Measure 𝒳) (_ : IsFinitelyDiscrete Q) (_ : IsProbabilityMeasure Q)
        (_ : eLpNorm F r Q ≠ 0), lpPackingNumber r Q (c * eLpNorm F r Q) 𝓕) =
      ⨆ (n : ℕ) (y : Fin n → 𝒳) (_ : eLpNorm F r (empiricalMeasure y) ≠ 0),
        lpPackingNumber r (empiricalMeasure y) (c * eLpNorm F r (empiricalMeasure y)) 𝓕 := by
  refine le_antisymm (iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ => iSup_le fun hF =>
    lpPackingNumber_le_iSup_empiricalMeasure hQ hF 𝓕 c) ?_
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have := isProbabilityMeasure_empiricalMeasure y (pos_of_eLpNorm_empiricalMeasure_ne_zero hy)
  exact le_iSup_of_le (empiricalMeasure y) (le_iSup_of_le (isFinitelyDiscrete_empiricalMeasure y)
    (le_iSup_of_le this (le_iSup_of_le hy le_rfl)))

/-- Uniform packing bounds over empirical measures (`HasUniformPackingBound`) hold over all
finitely discrete measures, with the same constants. -/
theorem HasUniformPackingBound.lpPackingNumber_le_of_isFinitelyDiscrete {r : ℝ≥0∞}
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (h : HasUniformPackingBound r 𝓕 F) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ Q : Measure 𝒳, IsFinitelyDiscrete Q → eLpNorm F r Q ≠ 0 →
      lpPackingNumber r Q (ENNReal.ofReal ε * eLpNorm F r Q) 𝓕 ≤ K := by
  obtain ⟨K, hK⟩ := h ε hε
  exact ⟨K, fun Q hQ hF => (lpPackingNumber_le_iSup_empiricalMeasure hQ hF 𝓕 _).trans
    (iSup_le fun n => iSup_le fun y => iSup_le fun hy => hK n y hy)⟩

/-! ### The integrand of the uniform entropy condition -/

/-- The integrand of the uniform entropy condition (2.5.1) (p. 192) in `L_r`, in the library's
packing / `ψ₂⁻¹` form: `ε ↦ sup_{ℙₙ} ψ₂⁻¹(D(ε ‖F‖_{ℙₙ,r}, 𝓕, L_r(ℙₙ)))`, the supremum over
empirical measures of samples of every size with `‖F‖_{ℙₙ,r} ≠ 0`. For `r = 2` and a
measurable envelope it is `uniformEntropyIntegrand`
(`uniformEntropyIntegrand_eq_lpUniformEntropyIntegrand`); by
`finitelyDiscreteUniformEntropyIntegrand_eq` the supremum may equivalently run over all finitely
discrete probability measures, as in the book. -/
noncomputable def lpUniformEntropyIntegrand (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (y : Fin n → 𝒳) (_ : eLpNorm F r (empiricalMeasure y) ≠ 0),
    youngInv (psiExp 2) (lpPackingNumber r (empiricalMeasure y)
      (ENNReal.ofReal ε * eLpNorm F r (empiricalMeasure y)) 𝓕)

/-- The integrand of (2.5.1) in `L_r` with the book's supremum over all finitely discrete
probability measures `Q` with `‖F‖_{Q,r} ≠ 0` (p. 192), in packing / `ψ₂⁻¹` form. -/
noncomputable def finitelyDiscreteUniformEntropyIntegrand (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Measure 𝒳) (_ : IsFinitelyDiscrete Q) (_ : IsProbabilityMeasure Q)
    (_ : eLpNorm F r Q ≠ 0),
    youngInv (psiExp 2) (lpPackingNumber r Q (ENNReal.ofReal ε * eLpNorm F r Q) 𝓕)

/-- `ψ₂⁻¹(m) → ∞` along the integers. -/
theorem iSup_youngInv_psiExp_two_natCast : ⨆ M : ℕ, youngInv (psiExp 2) (M : ℝ≥0∞) = ⊤ := by
  refine iSup_eq_top.2 fun B hB => ?_
  set b := B.toReal
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp ((b + 1) ^ 2))
  refine ⟨M, ?_⟩
  rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top M), ENNReal.toReal_natCast,
    ← ENNReal.ofReal_toReal hB.ne, ← Real.sqrt_eq_rpow]
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hlog : (b + 1) ^ 2 < Real.log (1 + M) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  have hsq : b + 1 < Real.sqrt (Real.log (1 + M)) := by
    rw [Real.lt_sqrt (by linarith)]
    exact hlog
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- **The integrand at a finitely discrete measure** is dominated by the library's integrand:
for a finitely discrete `Q` (not necessarily a probability measure) with `‖F‖_{Q,r} ≠ 0`,
`ψ₂⁻¹(D(ε ‖F‖_{Q,r}, 𝓕, L_r(Q))) ≤ lpUniformEntropyIntegrand r 𝓕 F ε`. -/
theorem youngInv_lpPackingNumber_le_lpUniformEntropyIntegrand {r : ℝ≥0∞} {Q : Measure 𝒳}
    (hQ : IsFinitelyDiscrete Q) {F : 𝒳 → ℝ} (hF : eLpNorm F r Q ≠ 0) (𝓕 : Set (𝒳 → ℝ))
    (ε : ℝ) :
    youngInv (psiExp 2) (lpPackingNumber r Q (ENNReal.ofReal ε * eLpNorm F r Q) 𝓕) ≤
      lpUniformEntropyIntegrand r 𝓕 F ε := by
  set c := ENNReal.ofReal ε
  have key : ∀ T ⊆ 𝓕, T.Finite →
      T.Pairwise (fun f g => c * eLpNorm F r Q < eLpNorm (f - g) r Q) →
      youngInv (psiExp 2) (T.encard : ℝ≥0∞) ≤ lpUniformEntropyIntegrand r 𝓕 F ε := by
    intro T hT hTfin hsep
    obtain ⟨n, y, hy, hTy⟩ := exists_empiricalMeasure_pairwise_lt hQ hF hTfin hsep
    refine le_iSup_of_le n (le_iSup_of_le y (le_iSup_of_le hy (youngInv_mono _ ?_)))
    exact ENat.toENNReal_le.2 (le_iSup₂_of_le T hT (le_iSup_of_le hTy le_rfl))
  set D := lpPackingNumber r Q (c * eLpNorm F r Q) 𝓕 with hD
  by_cases hDtop : D = ⊤
  · rw [hDtop, ENat.toENNReal_top, youngInv_top, ← iSup_youngInv_psiExp_two_natCast]
    refine iSup_le fun M => ?_
    have hM : (M : ℕ∞) < D := by rw [hDtop]; exact ENat.natCast_lt_top M
    obtain ⟨S, hS, hsep, hSM⟩ : ∃ S ⊆ 𝓕, S.Pairwise
        (fun f g => c * eLpNorm F r Q < eLpNorm (f - g) r Q) ∧ (M : ℕ∞) < S.encard := by
      rw [hD, lpPackingNumber] at hM
      simp only [lt_iSup_iff] at hM
      obtain ⟨S, hS, hsep, h⟩ := hM
      exact ⟨S, hS, hsep, h⟩
    obtain ⟨T, hTS, hTc⟩ := exists_subset_encard_eq hSM.le
    have hTfin : T.Finite := by
      rw [← Set.encard_ne_top_iff, hTc]; exact ENat.natCast_ne_top M
    have := key T (hTS.trans hS) hTfin (hsep.mono hTS)
    rwa [hTc, ENat.toENNReal_coe] at this
  · obtain ⟨S, hS, hsep, hcard⟩ := exists_separated_encard_eq_lpPackingNumber hDtop
    have hSfin : S.Finite := Set.encard_ne_top_iff.1 (hcard ▸ hDtop)
    rw [hD, ← hcard]
    exact key S hS hSfin hsep

/-- **The integrand of (2.5.1) over finitely discrete measures is the library's**: for every
`r`, class, envelope and `ε`, `finitelyDiscreteUniformEntropyIntegrand r 𝓕 F ε =
lpUniformEntropyIntegrand r 𝓕 F ε`. -/
theorem finitelyDiscreteUniformEntropyIntegrand_eq (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    (ε : ℝ) :
    finitelyDiscreteUniformEntropyIntegrand r 𝓕 F ε = lpUniformEntropyIntegrand r 𝓕 F ε := by
  refine le_antisymm (iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ => iSup_le fun hF =>
    youngInv_lpPackingNumber_le_lpUniformEntropyIntegrand hQ hF 𝓕 ε) ?_
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have := isProbabilityMeasure_empiricalMeasure y (pos_of_eLpNorm_empiricalMeasure_ne_zero hy)
  exact le_iSup_of_le (empiricalMeasure y) (le_iSup_of_le (isFinitelyDiscrete_empiricalMeasure y)
    (le_iSup_of_le this (le_iSup_of_le hy le_rfl)))

/-- `ofReal (u ‖F‖.toReal) = ofReal u · ‖F‖` for a finite `‖F‖`, in the coercion form used by
`sampleEntropyIntegral`. -/
theorem coe_toNNReal_mul_toReal_eq {t : ℝ≥0∞} (ht : t ≠ ⊤) (u : ℝ) :
    ((u * t.toReal).toNNReal : ℝ≥0∞) = ENNReal.ofReal u * t := by
  change ENNReal.ofReal (u * t.toReal) = _
  rcases le_or_gt 0 u with hu | hu
  · rw [ENNReal.ofReal_mul hu, ENNReal.ofReal_toReal ht]
  · rw [ENNReal.ofReal_of_nonpos hu.le, zero_mul, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hu.le ENNReal.toReal_nonneg)]

/-- For `r = 2` and a measurable envelope, `lpUniformEntropyIntegrand` is the library's
`uniformEntropyIntegrand`. -/
theorem uniformEntropyIntegrand_eq_lpUniformEntropyIntegrand (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ}
    (hF : Measurable F) (u : ℝ) :
    uniformEntropyIntegrand 𝓕 F u = lpUniformEntropyIntegrand 2 𝓕 F u := by
  unfold uniformEntropyIntegrand lpUniformEntropyIntegrand
  refine iSup_congr fun n => iSup_congr fun y => iSup_congr fun _ => ?_
  rw [coe_toNNReal_mul_toReal_eq (eLpNorm_empiricalMeasure_ne_top y hF)]

/-! ### The uniform entropy integral `J` -/

/-- The uniform entropy integral `J(δ, 𝓕 | F, L₂)` (p. 330) with the supremum of (2.5.1)
(p. 192), over all finitely discrete probability measures `Q` with `‖F‖_{Q,2} ≠ 0`, outside the
integral, in the library's packing / `ψ₂⁻¹` form (compare `uniformEntropyIntegral`, empirical
measures only). The book's `J` on p. 330 takes the supremum over all discrete probability
measures; for a measurable envelope it has the same value
(`countablyDiscreteUniformEntropyIntegral_eq_finitelyDiscrete` in
`EmpiricalProcess.Donsker.UniformEntropyCountablyDiscrete`). -/
noncomputable def finitelyDiscreteUniformEntropyIntegral (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    (δ : ℝ) :
    ℝ≥0∞ :=
  ⨆ (Q : Measure 𝒳) (_ : IsFinitelyDiscrete Q) (_ : IsProbabilityMeasure Q)
    (_ : eLpNorm F 2 Q ≠ 0),
    ∫⁻ u in Ioc (0 : ℝ) δ, youngInv (psiExp 2)
      (lpPackingNumber 2 Q ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕)

/-- The entropy integral at a finitely discrete measure `Q` (not necessarily a probability
measure) is at most the library's `J(δ, 𝓕 | F)`, for a measurable envelope with
`‖F‖_{Q,2} ≠ 0`. One empirical measure `ℙ_y` with `Q ≤ a ℙ_y`, `ℙ_y ≤ b Q`, `ab ≤ t²` serves all
radii; the change of variables `u ↦ t u` gives the bound `t J(δ)`, and `t ↓ 1`. -/
theorem measureEntropyIntegral_le_uniformEntropyIntegral {Q : Measure 𝒳}
    (hQ : IsFinitelyDiscrete Q) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : eLpNorm F 2 Q ≠ 0)
    (𝓕 : Set (𝒳 → ℝ)) (δ : ℝ) :
    measureEntropyIntegral 𝓕 F Q δ ≤ uniformEntropyIntegral 𝓕 F δ := by
  unfold measureEntropyIntegral
  have hQtop : eLpNorm F 2 Q ≠ ⊤ := hQ.eLpNorm_ne_top hFm two_ne_zero ENNReal.ofNat_ne_top
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hF (by simp)
  simp_rw [coe_toNNReal_mul_toReal_eq hQtop]
  set g : ℝ → ℝ≥0∞ := fun u =>
    youngInv (psiExp 2) (lpPackingNumber 2 Q (ENNReal.ofReal u * eLpNorm F 2 Q) 𝓕)
  set J := uniformEntropyIntegral 𝓕 F δ
  have hmain : ∀ t : ℝ, 1 < t → ∫⁻ u in Ioc (0 : ℝ) δ, g u ≤ ENNReal.ofReal t * J := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hκ : 1 < (t ^ 2).toNNReal := by
      rw [← Real.toNNReal_one]
      exact (Real.toNNReal_lt_toNNReal_iff (by positivity)).2 (by nlinarith)
    obtain ⟨n, y, a, b, hQa, hyb, hab⟩ := exists_empiricalMeasure_le_smul hQ hQ0 hκ
    have hy : eLpNorm F 2 (empiricalMeasure y) ≠ 0 := eLpNorm_ne_zero_of_le_smul hQa hF
    have hs : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    have habt : (a * b) ^ (1 / (2 : ℝ≥0∞)).toReal ≤ ENNReal.ofReal t := by
      rw [hs]
      calc (a * b) ^ (1 / 2 : ℝ) ≤ (((t ^ 2).toNNReal : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hab (by norm_num)
        _ = ENNReal.ofReal t := by
            change ENNReal.ofReal (t ^ 2) ^ (1 / 2 : ℝ) = _
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← Real.sqrt_eq_rpow, Real.sqrt_sq ht0.le]
    -- pointwise: `g (t u) ≤ ψ₂⁻¹(D(u ‖F‖_y, 𝓕, L₂(ℙ_y)))`
    have hpt : ∀ u : ℝ, 0 ≤ u → g (t * u) ≤ youngInv (psiExp 2) (lpPackingNumber 2
        (empiricalMeasure y) (ENNReal.ofReal u * eLpNorm F 2 (empiricalMeasure y)) 𝓕) := by
      intro u hu
      refine youngInv_mono _ (ENat.toENNReal_le.2 ?_)
      refine le_trans (lpPackingNumber_anti ?_)
        (lpPackingNumber_le_of_le_smul hQa hyb 𝓕 F (ENNReal.ofReal u))
      rw [ENNReal.ofReal_mul ht0.le, mul_assoc]
      gcongr
    by_cases hδ : δ ≤ 0
    · rw [Ioc_eq_empty (not_lt.2 hδ), Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
    push Not at hδ
    calc ∫⁻ u in Ioc (0 : ℝ) δ, g u ≤ ∫⁻ u in Ioc (0 : ℝ) (t * δ), g u :=
          lintegral_mono_set (Ioc_subset_Ioc_right (by nlinarith))
      _ = ENNReal.ofReal t * ∫⁻ u in Ioc (0 : ℝ) δ, g (t * u) :=
          setLIntegral_Ioc_mul_left ht0 δ g
      _ ≤ ENNReal.ofReal t * sampleEntropyIntegral 𝓕 F y δ := by
          gcongr ENNReal.ofReal t * ?_
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
          refine (hpt u hu.1.le).trans (le_of_eq ?_)
          rw [coe_toNNReal_mul_toReal_eq (eLpNorm_empiricalMeasure_ne_top y hFm)]
      _ ≤ ENNReal.ofReal t * J := by
          gcongr
          exact sampleEntropyIntegral_le_uniform 𝓕 F y hy δ
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal t * J) (𝓝[>] 1) (𝓝 J) := by
    have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 1) (𝓝 1) := by
      have := ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝[>] (1 : ℝ)) |>.mono_right
        nhdsWithin_le_nhds)
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hmain t ht)

/-- **`J` over finitely discrete measures equals the library's.** For a measurable envelope,
`J(δ, 𝓕 | F, L₂)` (p. 330) with the supremum of (2.5.1) over finitely discrete probability
measures (`finitelyDiscreteUniformEntropyIntegral`) equals the library's
`uniformEntropyIntegral` (supremum over empirical measures), for every `δ`. The book's `J`
(supremum over all discrete probability measures) has the same value
(`countablyDiscreteUniformEntropyIntegral_eq` in
`EmpiricalProcess.Donsker.UniformEntropyCountablyDiscrete`). -/
theorem finitelyDiscreteUniformEntropyIntegral_eq (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ} (hF : Measurable F)
    (δ : ℝ) : finitelyDiscreteUniformEntropyIntegral 𝓕 F δ = uniformEntropyIntegral 𝓕 F δ := by
  refine le_antisymm (iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ => iSup_le fun hFQ =>
    measureEntropyIntegral_le_uniformEntropyIntegral hQ hF hFQ 𝓕 δ) ?_
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have := isProbabilityMeasure_empiricalMeasure y (pos_of_eLpNorm_empiricalMeasure_ne_zero hy)
  exact le_iSup_of_le (empiricalMeasure y) (le_iSup_of_le (isFinitelyDiscrete_empiricalMeasure y)
    (le_iSup_of_le this (le_iSup_of_le hy le_rfl)))

/-- **The uniform entropy integral over weighted empirical measures equals the library's.** For a
measurable envelope, `discreteUniformEntropyIntegral` (supremum over the measures `ℙₙ · w`,
`EmpiricalProcess.Maximal.UniformEntropySquares`) equals `uniformEntropyIntegral` (supremum over
empirical measures): the measures `ℙₙ · w` are finitely discrete. So Theorems 2.14.8–2.14.9 in
that file hold with the library's `J` and with `J` over finitely discrete measures
(`finitelyDiscreteUniformEntropyIntegral_eq`). -/
theorem discreteUniformEntropyIntegral_eq_uniformEntropyIntegral (𝓕 : Set (𝒳 → ℝ))
    {F : 𝒳 → ℝ} (hF : Measurable F) (δ : ℝ) :
    discreteUniformEntropyIntegral 𝓕 F δ = uniformEntropyIntegral 𝓕 F δ := by
  refine le_antisymm ?_ (uniformEntropyIntegral_le_discrete 𝓕 F δ)
  refine iSup_le fun n => iSup_le fun y => iSup_le fun w => iSup_le fun hw => iSup_le fun hFw =>
    ?_
  exact measureEntropyIntegral_le_uniformEntropyIntegral
    ((isFinitelyDiscrete_empiricalMeasure y).withDensity hw.coe_nnreal_ennreal
      fun _ => ENNReal.coe_ne_top) hF hFw 𝓕 δ

end EmpiricalProcess
