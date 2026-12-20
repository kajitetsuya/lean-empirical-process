/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKDataEvents
import EmpiricalProcess.Literature.CCKEmpiricalBootstrap
import EmpiricalProcess.Literature.CCKGaussianMoments

/-!
# Data events and the unconditional coupling for the empirical bootstrap

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Theorem 2.3 (p. 3637); Lemma 4.2 (p. 3641); proof
  of Theorem 2.3, (22) and (25)–(30), Steps 1–3 (pp. 3644–3646).

## Main results

Notation as in `EmpiricalProcess.Literature.CCKEmpiricalBootstrap`: data `y`, empirical measure
`ℙₙ`, bootstrap draws `y*` from `ℙₙ` (law `efronLaw y`), `𝔾ₙ*` the empirical bootstrap
process, `𝔾ₙᵉ` the multiplier process, `Z* = sup_t (c t + 𝔾ₙ* f_t)`, `ℓ = max(1, log p)`.

1. **The bootstrap modulus given the data** ([CCK16], (30), p. 3645;
   `measureReal_efronModulus_gt_le`): `𝔾ₙ*` is the empirical process of an i.i.d. sample from
   `ℙₙ`, so Bousquet's inequality for `ℙₙ` (the library's
   `CCKConcentration.measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le`) gives, on data
   where the net has `L₂(ℙₙ)` radius at most `b η`,
   `P*(sup_t |𝔾ₙ* f_t − 𝔾ₙ* f_{τ (pr t)}| > 2b Δ*(s)) ≤ e^{−s}`,
   `Δ*(s) = vcModulusDeviation A v η 1 n s`.
2. **The data bounds for bounded classes** (`cube_mean_multiplierNetData_le`,
   `efronTailX_le`, `efronTailY_le`): for `|f_t| ≤ b`, deterministically, (28) gives
   `L = maxⱼ n⁻¹ ∑ᵢ |f_j(yᵢ) − ℙₙ f_j|³ ≤ (2b)³`; the role of (29), which makes `M_X` vanish,
   is played by `M_X ≤ (2b)³` (`= 0` once `T₀ ≥ 2b`); `M_Y`, as in Step 3 of the proof of
   Theorem 2.3, is bounded by the library's Gaussian maximal moments,
   `M_Y ≤ 2 (√6 (2b √(log p) + 2b))⁴ / T₀`.
3. **The empirical bootstrap coupling, unconditional** (`exists_efronSup_coupled`;
   [CCK16], Theorem 2.3, for bounded VC-type classes): on the canonical space carrying the data
   `y ∼ μⁿ`, bootstrap indices `J ∼ Unif({1..n}ⁿ)` (so that `y ∘ J` has law `efronLaw y` given
   `y`) and an independent uniform `U`, there is `W` independent of the data with the law of
   `Z̃ = sup_t (c t + G t)` such that `P(|Z* − W| > r) ≤ E + Hoeffding terms + 2 e^{−s}`, every
   term explicit. The proof chains the comparison (22) given the data
   (`CCKEmpiricalBootstrap.measureReal_efronSup_mem_le`) with the multiplier comparison (15)
   (`CCKBootstrap.measureReal_multiplierSup_fails_le`) and applies the conditional Strassen
   theorem (`CCKConditionalStrassen.exists_conditional_coupling_off`, [CCK16], Lemma 4.2); all
   data events ((17)/(26), the moduli (21) and (30)) are contained in the net-radius event of
   `CCKDataEvents.measureReal_netRadius_gt_le_of_abs_le`.

## Relation to [CCK16]

For bounded classes the events (25), (27)–(29) of [CCK16] hold deterministically (up to the
constants above), and (26) is replaced by the net-radius event; the covariance error of the
multiplier step is controlled by Hoeffding's inequality, as in `CCKBootstrap`. [CCK16] treat
envelopes in `L^q`, where (25)–(29) are genuine events controlled by their Lemmas 6.1–6.5.
The version for envelopes in `L²` (moment form for `L^q`), by truncation at the envelope, is
`CCKEnvelopeBootstrap.exists_efronSup_coupled_of_envelope`.

## Deviations

* Bounded classes `|f_t| ≤ b`, VC type with the constant envelope `b`; countable `T`; standard
  Borel `S`; the net, its `L₂(μ)` radius and the shift are inputs.
* `L ≤ (2b)³` in place of the bound `σ²b + …` of (28); `M_X ≤ (2b)³` in place of `M_X = 0`
  (which [CCK16] derive from (29)); `M_Y` by the fourth Gaussian moment (in [CCK16], Step 3 of
  the proof of Theorem 2.3, by the argument of Step 4 of the proof of Theorem 2.1).
  The rate `δₙ⁽³⁾` of [CCK16] is not derived; the error is explicit in free parameters.
* The bootstrap draws are realized through indices `J`, `y*ᵢ = y_{Jᵢ}`
  (`map_efronIndexLaw_eq_efronLaw`).
-/

namespace EmpiricalProcess
namespace CCKEmpiricalBootstrapCoupling

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  GaussianComparisonMax SupremumGaussianApprox HighDimCLTRate CCKCoupling CCKModuli
  CCKConcentration CCKBootstrap CCKBootstrapModulus CCKEmpiricalBootstrap StrassenCoupling
  CCKConditionalStrassen CCKMultiplierCoupling CCKDataEvents CCKGaussianMoments CCKStein
open scoped ENNReal NNReal Matrix unitInterval

/-! ### The bootstrap modulus given the data -/

section BootstrapModulus

variable {S T : Type*} [MeasurableSpace S] {n p : ℕ}

/-- `𝔾ₙ*` is the empirical process of the coordinates under `ℙₙ^{⊗n}`. -/
lemma centredEmpProc_empiricalMeasure_eq (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (hn : 0 < n) (t : T) (z : Fin n → S) :
    centredEmpProc (Measure.pi fun _ : Fin n => empiricalMeasure y) (fun i z => z i) f t z
      = efronBootProc y f t z := by
  have := isProbabilityMeasure_empiricalMeasure y hn
  unfold centredEmpProc efronBootProc
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_comp_eval (hfm t).aestronglyMeasurable, integral_empiricalMeasure y (hfm t)]

/-- The bootstrap modulus `2 sup_{h ∈ 𝓜} |𝔾ₙ* h|` over the modulus class of the net, where `𝔾ₙ*`
is the empirical process of the bootstrap sample (`CCKConcentration.empNetModulus` for `ℙₙ`). -/
noncomputable def efronModulus (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T)
    (pr : T → Fin p) (z : Fin n → S) : ℝ :=
  2 * empNetModulus (empiricalMeasure y) f τ pr z

/-- The increments of `𝔾ₙ*` along a net are dominated by `efronModulus`. -/
lemma abs_efronBootProc_sub_le (y : Fin n → S) {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {b : ℝ} (hb0 : 0 < b) (hb : ∀ t x, |f t x| ≤ b) {τ : Fin p → T} {pr : T → Fin p}
    (hn : 0 < n) (z : Fin n → S) (t : T) :
    |efronBootProc y f t z - efronBootProc y f (τ (pr t)) z| ≤ efronModulus y f τ pr z := by
  have := isProbabilityMeasure_empiricalMeasure y hn
  have h := abs_centredEmpProc_sub_le_two_mul_empNetModulus_of_abs_le
    (μ := empiricalMeasure y) hfm (F := fun _ => b) hb hb0 (fun _ => (abs_of_pos hb0).le)
    (τ := τ) (pr := pr) hn z t
  rwa [centredEmpProc_empiricalMeasure_eq y hfm hn, centredEmpProc_empiricalMeasure_eq y hfm hn]
    at h

/-- **The bootstrap modulus given the data** ([CCK16], (30), p. 3645, through Bousquet's
inequality for `ℙₙ` in place of Talagrand's inequality, Lemma 6.3): for data `y` (`n ≥ 1`), a
countable class with `|f_t| ≤ b`, `b > 0`, VC type with the constant envelope `b` and constants
`A, v ≥ 0`, and a net with `‖f_t − f_{τ (pr t)}‖_{ℙₙ,2} ≤ b η`, `0 < η ≤ 1`, for every `s ≥ 0`,
`P*(efronModulus > 2b Δ*(s)) ≤ e^{−s}`, `Δ*(s) = vcModulusDeviation A v η 1 n s`. Since the
envelope is constant, its maximum over the sample (the envelope of [CCK16], Step 2) is `b`. -/
theorem measureReal_efronModulus_gt_le (y : Fin n → S) [Countable T] [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ t x, |f t x| ≤ b) {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v)
    (hVC : IsVCType (range f) (fun _ => b) A v) {τ : Fin p → T} {pr : T → Fin p} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y) ≤ ENNReal.ofReal (b * η))
    (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    (efronLaw y).real {z | 2 * (b * vcModulusDeviation A v η 1 n s) < efronModulus y f τ pr z}
      ≤ Real.exp (-s) := by
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hnorm : eLpNorm (fun _ : S => b) 2 (empiricalMeasure y) = ENNReal.ofReal b := by
    rw [eLpNorm_const_two_of_isProbabilityMeasure, Real.eNorm_eq_ofReal hb0.le]
  have h := measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le (μ := empiricalMeasure y)
    hfm measurable_const (F := fun _ => b) hb hb0 (fun _ => (abs_of_pos hb0).le)
    (by rw [hnorm]; exact (ENNReal.ofReal_pos.2 hb0).ne') hA hv hVC hη hη1
    (fun t => by rw [hnorm, ← ENNReal.ofReal_mul hη.le, mul_comm η]; exact hnet t) hn hs
  rw [hnorm, ENNReal.toReal_ofReal hb0.le, div_self hb0.ne'] at h
  unfold efronLaw
  refine le_trans (measureReal_mono fun z hz => ?_) h
  simp only [mem_ofPred_eq, efronModulus] at hz ⊢
  linarith

end BootstrapModulus

/-! ### Deterministic data bounds for bounded classes -/

section DataBounds

variable {S T : Type*} [MeasurableSpace S] {n p : ℕ}

omit [MeasurableSpace S] in
lemma abs_sub_mean_le {f : T → S → ℝ} {b : ℝ} (hb : ∀ t x, |f t x| ≤ b) (hn : 0 < n)
    (y : Fin n → S) (t : T) (z : S) : |f t z - (n : ℝ)⁻¹ * ∑ k, f t (y k)| ≤ 2 * b := by
  have hmean : |(n : ℝ)⁻¹ * ∑ k, f t (y k)| ≤ b := by
    rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by exact_mod_cast hn)]
    calc |∑ k, f t (y k)| ≤ ∑ k, |f t (y k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, b := Finset.sum_le_sum fun k _ => hb _ _
      _ = n * b := by simp
  have := abs_sub (f t z) ((n : ℝ)⁻¹ * ∑ k, f t (y k))
  linarith [hb t z]

omit [MeasurableSpace S] in
/-- **(28) for bounded classes**: `n⁻¹ ∑ᵢ |f_j(yᵢ) − ℙₙ f_j|³ ≤ (2b)³`. -/
lemma cube_mean_multiplierNetData_le {f : T → S → ℝ} {b : ℝ} (hb : ∀ t x, |f t x| ≤ b)
    (hn : 0 < n) (y : Fin n → S) (τ : Fin p → T) (j : Fin p) :
    (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ (2 * b) ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ ∑ _m : Fin n, (2 * b) ^ 3 :=
    Finset.sum_le_sum fun m _ =>
      pow_le_pow_left₀ (abs_nonneg _) (abs_sub_mean_le hb hn y (τ j) (y m)) 3
  rw [inv_mul_le_iff₀ hn']
  simpa using h

omit [MeasurableSpace S] in
lemma norm_centredNetVec_le {f : T → S → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ t x, |f t x| ≤ b)
    (hn : 0 < n) (y : Fin n → S) (τ : Fin p → T) (z : S) :
    ‖centredNetVec y f τ z‖ ≤ 2 * b :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    rw [Real.norm_eq_abs]
    exact abs_sub_mean_le hb hn y (τ j) z

omit [MeasurableSpace S] in
/-- **The tail term `M_X` for bounded classes** (in place of `M_X = 0`, which [CCK16] derive
from (29)): `M_X ≤ (2b)³` (and `M_X = 0` once `T₀ ≥ 2b`). -/
lemma efronTailX_le {f : T → S → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ t x, |f t x| ≤ b)
    (hn : 0 < n) (y : Fin n → S) (τ : Fin p → T) (T₀ : ℝ) :
    efronTailX y f τ T₀ ≤ (2 * b) ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold efronTailX
  rw [inv_mul_le_iff₀ hn']
  have h : ∑ m, {z : Fin p → ℝ | T₀ < ‖z‖}.indicator (fun z => ‖z‖ ^ 3)
      (centredNetVec y f τ (y m)) ≤ ∑ _m : Fin n, (2 * b) ^ 3 :=
    Finset.sum_le_sum fun m _ => Set.indicator_apply_le'
      (fun _ => pow_le_pow_left₀ (norm_nonneg _) (norm_centredNetVec_le hb0 hb hn y τ _) 3)
      (fun _ => by positivity)
  simpa using h

omit [MeasurableSpace S] in
/-- **The Gaussian tail term for bounded classes**: for `|f_t| ≤ b`, `b > 0`, `n, p ≥ 1` and
`T₀ > 0`, `M_Y = E ‖Me‖³ 1{‖Me‖ > T₀} ≤ E ‖Me‖⁴ / T₀ ≤ 2 (√6 (2b √(log p) + 2b))⁴ / T₀`
(the library's Gaussian maximal moments,
`CCKGaussianMoments.integral_norm_rpow_le_of_hasGaussianLaw_log`, with `Var (Me)ⱼ ≤ (2b)²`). -/
lemma efronTailY_le [NeZero p] {f : T → S → ℝ} {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ t x, |f t x| ≤ b) (hn : 0 < n) (y : Fin n → S) (τ : Fin p → T) {T₀ : ℝ}
    (hT₀ : 0 < T₀) :
    efronTailY y f τ T₀ ≤ 2 * (√(4 + 2) * (2 * b * √(Real.log p) + 2 * b)) ^ (4 : ℝ) / T₀ := by
  set M := multiplierMatrix (multiplierNetData y f τ) with hM
  set g : (Fin p → ℝ) → ℝ := {z : Fin p → ℝ | T₀ < ‖z‖}.indicator fun z => ‖z‖ ^ 3 with hg
  have hgm : Measurable g :=
    (measurable_norm.pow_const 3).indicator (measurableSet_lt measurable_const measurable_norm)
  have hYm : Measurable (fun e : Fin n → ℝ => M *ᵥ e) := (continuous_mulVec M).measurable
  have hY : HasGaussianLaw (fun e : Fin n → ℝ => M *ᵥ e) (gaussPi (Fin n)) := by
    have := isGaussian_gaussPi (κ := Fin n)
    have h : HasGaussianLaw (id : (Fin n → ℝ) → (Fin n → ℝ)) (gaussPi (Fin n)) :=
      IsGaussian.hasGaussianLaw_id
    exact h.map (Matrix.mulVecLin M).toContinuousLinearMap
  have h0 : ∀ j, ∫ e, (M *ᵥ e) j ∂gaussPi (Fin n) = 0 := fun j => integral_mulVec_apply_eq_zero M j
  have hvar : ∀ j, Var[fun e => (M *ᵥ e) j; gaussPi (Fin n)] ≤ (2 * b) ^ 2 := by
    intro j
    rw [variance_mulVec_apply]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc ∑ i, M j i ^ 2 ≤ ∑ _i : Fin n, (2 * b) ^ 2 / n := Finset.sum_le_sum fun i _ => by
          simp only [hM, multiplierMatrix]
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_mean_le hb hn y (τ j) (y i)) 2
      _ = (2 * b) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  obtain ⟨hi, hmom⟩ := integral_norm_rpow_le_of_hasGaussianLaw_log hY hYm h0
    (by positivity : (0 : ℝ) < 2 * b) hvar (q := 4) (by norm_num)
  unfold efronTailY efronGaussLaw
  rw [integral_map hYm.aemeasurable hgm.aestronglyMeasurable]
  calc ∫ e, g (M *ᵥ e) ∂gaussPi (Fin n) ≤ ∫ e, ‖M *ᵥ e‖ ^ (4 : ℝ) / T₀ ∂gaussPi (Fin n) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun e => ?_) (hi.div_const T₀)
          (ae_of_all _ fun e => ?_)
        · exact Set.indicator_nonneg (fun _ _ => by positivity) _
        · refine Set.indicator_apply_le' (fun hz => ?_) (fun _ => by positivity)
          have hz' : T₀ < ‖M *ᵥ e‖ := hz
          rw [le_div_iff₀ hT₀, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc ‖M *ᵥ e‖ ^ 3 * T₀ ≤ ‖M *ᵥ e‖ ^ 3 * ‖M *ᵥ e‖ :=
                mul_le_mul_of_nonneg_left hz'.le (by positivity)
            _ = ‖M *ᵥ e‖ ^ 4 := by ring
    _ = (∫ e, ‖M *ᵥ e‖ ^ (4 : ℝ) ∂gaussPi (Fin n)) / T₀ := integral_div _ _
    _ ≤ _ := by gcongr

end DataBounds

/-! ### The empirical bootstrap realized through indices -/

section Indices

variable {S : Type*} [MeasurableSpace S] {n : ℕ}

/-- The law of `n` i.i.d. indices, uniform on `Fin n`: given the data `y`, `y*ᵢ = y_{Jᵢ}` are
i.i.d. draws from `ℙₙ` (`map_efronIndexLaw_eq_efronLaw`). -/
noncomputable def efronIndexLaw (n : ℕ) : Measure (Fin n → Fin n) :=
  Measure.pi fun _ : Fin n => empiricalMeasure (fun i : Fin n => i)

instance [NeZero n] : IsProbabilityMeasure (efronIndexLaw n) := by
  have := isProbabilityMeasure_empiricalMeasure (fun i : Fin n => i)
    (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold efronIndexLaw
  infer_instance

/-- The image of the uniform law on `Fin n` under the data is the empirical measure. -/
lemma map_empiricalMeasure_index (y : Fin n → S) :
    (empiricalMeasure (fun i : Fin n => i)).map y = empiricalMeasure y := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable y) hs]
  simp only [empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ ((measurable_of_countable y) hs), Measure.dirac_apply' _ hs]
  rfl

/-- **The bootstrap draws through indices**: `(y_{J₁}, …, y_{Jₙ})` with `J ∼ efronIndexLaw n`
has law `efronLaw y = ℙₙ^{⊗n}`. -/
lemma map_efronIndexLaw_eq_efronLaw [NeZero n] (y : Fin n → S) :
    (efronIndexLaw n).map (fun J i => y (J i)) = efronLaw y := by
  have := isProbabilityMeasure_empiricalMeasure y (Nat.pos_of_ne_zero (NeZero.ne n))
  have hσ : ∀ _ : Fin n, SigmaFinite ((empiricalMeasure (fun i : Fin n => i)).map y) := by
    intro _
    rw [map_empiricalMeasure_index]
    infer_instance
  unfold efronIndexLaw efronLaw
  rw [Measure.pi_map_pi (f := fun _ => y) (hμ := hσ)
    (fun _ => (measurable_of_countable y).aemeasurable)]
  simp_rw [map_empiricalMeasure_index]

/-- The canonical space of [CCK16], Theorem 2.3: data `y ∼ μⁿ`, bootstrap indices
`J ∼ efronIndexLaw n` and a uniform variable on `[0, 1]`, all independent. -/
noncomputable def efronSpace (μ : Measure S) (n : ℕ) :
    Measure (((Fin n → S) × (Fin n → Fin n)) × I) :=
  ((Measure.pi fun _ : Fin n => μ).prod (efronIndexLaw n)).prod volume

instance (μ : Measure S) [IsProbabilityMeasure μ] [NeZero n] :
    IsProbabilityMeasure (efronSpace μ n) := by
  unfold efronSpace; infer_instance

/-- The supremum `Z* = sup_t (c t + 𝔾ₙ* f_t)` of the empirical bootstrap process, as a function
of the data and the bootstrap indices. -/
noncomputable def efronSupMap {T : Type*} (c : T → ℝ) (f : T → S → ℝ)
    (q : (Fin n → S) × (Fin n → Fin n)) : ℝ :=
  shiftedSup c (fun t => efronBootProc q.1 f t (fun i => q.1 (q.2 i)))

lemma measurable_efronSupMap {T : Type*} [Countable T] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (c : T → ℝ) : Measurable (efronSupMap (n := n) c f) := by
  have hq : ∀ i : Fin n, Measurable fun q : (Fin n → S) × (Fin n → Fin n) => q.1 (q.2 i) :=
    fun i => measurable_from_prod_countable_left fun J => measurable_pi_apply (J i)
  unfold efronSupMap shiftedSup efronBootProc
  refine Measurable.iSup fun t => measurable_const.add (measurable_const.mul ?_)
  exact Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ => ((hfm t).comp (hq i)).sub
    ((measurable_const (a := (n : ℝ)⁻¹)).mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun k _ =>
      (hfm t).comp ((measurable_pi_apply k).comp measurable_fst)))

lemma measurable_efronSup {T : Type*} [Countable T] (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (c : T → ℝ) :
    Measurable fun z => shiftedSup c (fun t => efronBootProc y f t z) := by
  unfold shiftedSup
  exact Measurable.iSup fun t => measurable_const.add (measurable_efronBootProc y hfm t)

end Indices

/-! ### The unconditional coupling for the empirical bootstrap -/

section Coupling

universe w

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Coupling for the supremum of the empirical bootstrap process, bounded VC-type classes,
unconditional** (the library's form of [CCK16], Theorem 2.3, p. 3637, through (22), (15) and
Lemma 4.2; proof pp. 3644–3646). On the canonical space `efronSpace μ n` (data `y ∼ μⁿ`,
bootstrap indices `J`, a uniform `U`, independent), let `Z* = sup_t (c t + 𝔾ₙ* f_t)`
(`efronSupMap`, with `y*ᵢ = y_{Jᵢ}`), for a countable class of measurable functions with
`|f_t| ≤ b`, `b > 0`, VC type with the constant envelope `b` and constants `A, v ≥ 0`. Let the
net `τ` have `L₂(μ)` radius `b η₀` (`0 < η₀ ≤ 1`), `|c t − c (τ (pr t))| ≤ ε`, and `G`, `B`,
`D'`, `r₂`, `ρ₂` as in `CCKMultiplierCoupling.exists_multiplierSup_coupled`. Let `0 < η ≤ b`,
`s ≥ 0` with `b² (η₀² + 4 n^{-1/2} vcModulusDeviation (2A) v η₀ 1 n s) ≤ η²`, and
`x, s', u₁, u₂ ≥ 0`, `δ, δ' > 0`. Write `ℓ = max(1, log p)`, `T₀ = δ√n/(3ℓ)`,
`r_M = K₀ η (√(log (1 + A^v)) + √(v log (b/η)) + 2√v) + x` (multiplier modulus, (21)),
`r_B = 2b vcModulusDeviation A v (η/b) 1 n s'` (bootstrap modulus, (30)). Then there is a
measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)`, and
`P(|Z* − W| > (2ε + r_M + r₂ + δ') + (2ε + r_B + r_M + 4δ))`
`  ≤ C₈ ℓ²/(δ³√n) ((1 + 12√3)(2b)³ + (2b)³ + 2 (√6 (2b √(log p) + 2b))⁴/T₀) + e^{−s'}`
`    + e^{−x²/(2η²)} + (C ℓ (u₁ + 2b u₂)/δ'² + e^{−x²/(2η²)} + ρ₂)`
`    + 2p² exp(−n u₁²/(2b⁴)) + 2p exp(−n u₂²/(2b²)) + 2 e^{−s}`,
`C₈ = steinConst`, `C = gaussCompConst`, `K₀ = subGaussianConst`. The first line is the
comparison (22) given the data (Theorem 3.1), the second the multiplier comparison (15), and
the last the probability of the data events.

Deviations from [CCK16]: bounded classes in place of envelopes in `L^q`; free parameters in
place of the rate `δₙ⁽³⁾`; the data events (25)–(29) hold deterministically for bounded classes
and (26) is replaced by the net-radius event. Non-vacuity: `exists_efronSup_coupled_example`. -/
theorem exists_efronSup_coupled [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {b : ℝ} (hb0 : 0 < b) (hb : ∀ t x, |f t x| ≤ b)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) (fun _ => b) A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * η₀))
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η) (hηb : η ≤ b)
    (hηs : b ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2)
    {x : ℝ} (hx : 0 ≤ x) {s' : ℝ} (hs' : 0 ≤ s') {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω |
          (2 * ε + ((subGaussianConst.{0, w} : ℝ)
              * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (b / η)) + 2 * √v)) + x)
            + r₂ + δ')
          + (2 * ε + 2 * (b * vcModulusDeviation A v (η / b) 1 n s')
            + ((subGaussianConst.{0, w} : ℝ)
              * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (b / η)) + 2 * √v)) + x)
            + 4 * δ)
          < |efronSupMap c f ω.1 - W ω|}
        ≤ steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
              * ((1 + 12 * √3) * (2 * b) ^ 3 + (2 * b) ^ 3
                + 2 * (√(4 + 2) * (2 * b * √(Real.log p) + 2 * b)) ^ (4 : ℝ)
                  / (δ * √(n : ℝ) / (3 * max 1 (Real.log p))))
            + Real.exp (-s') + Real.exp (-(x ^ 2 / (2 * η ^ 2)))
            + (gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ' ^ 2
              + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)
          + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (b ^ 2) ^ 2)))
            + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * b ^ 2)))
            + 2 * Real.exp (-s)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have : Nonempty T := ⟨τ 0⟩
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set P := efronSpace μ n with hP
  set Zf := efronSupMap (n := n) c f with hZf
  have hZfm : Measurable Zf := measurable_efronSupMap hfm c
  set ν := Q.map fun ω' => shiftedSup c (G ω') with hν
  have hνP : IsProbabilityMeasure ν := inferInstance
  set K := sectionKernel (efronIndexLaw n) Zf with hK
  have hKm : IsMarkovKernel K := isMarkovKernel_sectionKernel _ hZfm
  obtain ⟨-, hU, hUlaw, hind, hfst⟩ := randomization_hypotheses (Pn.prod (efronIndexLaw n))
  have hD₀ : Measurable (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) :=
    measurable_fst.fst
  have hV : Measurable (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => Zf ω.1) :=
    hZfm.comp measurable_fst
  have hlawD : P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) = Pn := by
    have : (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_fst, hP, efronSpace, hfst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hκ : P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
      = P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) ⊗ₘ K := by
    have : (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
        = (fun q : (Fin n → S) × (Fin n → Fin n) => (q.1, Zf q)) ∘ Prod.fst := rfl
    rw [hlawD, this, ← Measure.map_map (measurable_fst.prodMk hZfm) measurable_fst, hP,
      efronSpace, hfst, map_prodMk_eq_compProd _ _ hZfm]
  have hindDV : IndepFun (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
      Prod.snd P :=
    hind.comp (measurable_fst.prodMk hZfm) measurable_id
  -- the constants
  set ℓ := max 1 (Real.log p) with hℓ
  set rM := (subGaussianConst.{0, w} : ℝ)
    * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (b / η)) + 2 * √v)) + x with hrM
  set rB := 2 * (b * vcModulusDeviation A v (η / b) 1 n s') with hrB
  set T₀ := δ * √(n : ℝ) / (3 * ℓ) with hT₀
  set Em := gaussCompConst * ℓ * (u₁ + 2 * b * u₂) / δ' ^ 2
    + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂ with hEm
  set Es := steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
    * ((1 + 12 * √3) * (2 * b) ^ 3 + (2 * b) ^ 3
      + 2 * (√(4 + 2) * (2 * b * √(Real.log p) + 2 * b)) ^ (4 : ℝ) / T₀) with hEs
  set E := Es + Real.exp (-s') + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + Em with hE
  set R := (2 * ε + rM + r₂ + δ') + (2 * ε + rB + rM + 4 * δ) with hR
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hT₀0 : 0 < T₀ := by positivity
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hrM0 : 0 ≤ rM := by
    have : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
    positivity
  have hrB0 : 0 ≤ rB := by
    have := vcModulusDeviation_nonneg A v (div_pos hη hb0).le zero_le_one n hs'
    positivity
  have hρ₂0 : 0 ≤ ρ₂ := measureReal_nonneg.trans hρ₂
  have hEm0 : 0 ≤ Em := by
    have := gaussCompConst_nonneg
    have : 0 ≤ gaussCompConst * ℓ * (u₁ + 2 * b * u₂) / δ' ^ 2 := by positivity
    have := Real.exp_nonneg (-(x ^ 2 / (2 * η ^ 2)))
    linarith
  have hEs0 : 0 ≤ Es := by
    have := steinConst_nonneg
    positivity
  have hE0 : 0 ≤ E := by
    have := Real.exp_nonneg (-s')
    have := Real.exp_nonneg (-(x ^ 2 / (2 * η ^ 2)))
    linarith
  have hRm0 : 0 ≤ 2 * ε + rM + r₂ + δ' := by linarith
  have hRe0 : 0 ≤ 2 * ε + rB + rM + 4 * δ := by linarith
  have hR0 : 0 ≤ R := by linarith
  -- the exceptional data
  set F : Set (Fin n → S) := {y | ¬ ∀ A : Set ℝ,
      (efronLaw y).real {z | shiftedSup c (fun t => efronBootProc y f t z) ∈ A}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening R A} + E} with hF
  have hcond : ∀ y ∉ F, StrassenCondition (K y) ((Kernel.const _ ν) y) R E := by
    intro y hy A hA
    simp only [hF, mem_ofPred_eq, not_not] at hy
    have hZy := measurable_efronSup y hfm c
    have hcomp : (fun J => Zf (y, J))
        = (fun z => shiftedSup c (fun t => efronBootProc y f t z)) ∘ (fun J i => y (J i)) :=
      rfl
    rw [Kernel.const_apply, hK, sectionKernel_apply _ hZfm, hcomp,
      ← Measure.map_map hZy (measurable_of_countable _), map_efronIndexLaw_eq_efronLaw,
      map_measureReal_apply hZy hA, hν,
      map_measureReal_apply_of_aemeasurable hZ isClosed_cthickening.measurableSet]
    exact hy A
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_conditional_coupling_off hD₀ hV hU hUlaw hindDV
    hκ hR0 F hE0 hcond
  have hPdef : P = (Pn.prod (efronIndexLaw n)).prod volume := rfl
  refine ⟨W, hW, ?_, ?_⟩
  · rw [hPdef, hlaw, ← hPdef, hlawD, Measure.compProd_const]
  -- the data events
  set Fm : Set (Fin n → S) := {y | ¬ ∀ A : Set ℝ,
      (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ A}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + rM + r₂ + δ') A}
          + gaussCompConst * ℓ * (u₁ + 2 * b * u₂) / δ' ^ 2
          + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂} with hFm
  set N : Set (Fin n → S) := {y | ¬ ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y)
      ≤ ENNReal.ofReal η} with hN
  have hFsub : F ⊆ Fm ∪ N := by
    intro y hy
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hm, hNy⟩ := hcon
    simp only [hFm, hN, mem_ofPred_eq, not_not] at hm hNy
    apply hy
    intro A
    have hnetY : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y)
        ≤ ENNReal.ofReal (b * (η / b)) := by
      rw [mul_div_cancel₀ η hb0.ne']
      exact hNy
    have hρB := measureReal_efronModulus_gt_le y hfm hb0 hb hA hv hVC (div_pos hη hb0)
      ((div_le_one hb0).2 hηb) hnetY hn hs'
    have hρM := measureReal_multiplierModulus_gt_le y hfm hη hNy (Real.rpow_nonneg hA v) hv hηb
      (packing_le_of_isVCType_const hb0 hA hVC hn y) hx
    have h1 := measureReal_efronSup_mem_le y hfm hc (L := (2 * b) ^ 3)
      (cube_mean_multiplierNetData_le hb hn y τ) (D := efronModulus y f τ pr)
      (abs_efronBootProc_sub_le y hfm hb0 hb hn)
      (D' := fun e => ⨆ t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|)
      (fun e t => le_ciSup (bddAbove_multiplierProc_sub y hb τ pr e) t) hrB0 hrM0 hρB hρM hδ A
    have h2 := hm (cthickening (2 * ε + rB + rM + 4 * δ) A)
    have h3 : Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + rM + r₂ + δ')
          (cthickening (2 * ε + rB + rM + 4 * δ) A)}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening R A} :=
      measureReal_mono fun ω' hω' => cthickening_cthickening_subset hRm0 hRe0 A hω'
    have hX := efronTailX_le hb0.le hb hn y τ T₀
    have hY := efronTailY_le hb0 hb hn y τ hT₀0
    have h4 : steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * (2 * b) ^ 3 + efronTailX y f τ T₀ + efronTailY y f τ T₀) ≤ Es := by
      have hcoef : 0 ≤ steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) := by
        have := steinConst_nonneg
        positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hcoef
    linarith
  have hNb := measureReal_netRadius_gt_le_of_abs_le (μ := μ) hfm hb0 hb hA hv hVC hη₀ hη₀1
    hnet hn hs hη.le hηs
  have hFmb := measureReal_multiplierSup_fails_le (μ := μ) (ρ₁ := Real.exp (-(x ^ 2 / (2 * η ^ 2))))
    hfm hb0.le hb hc B hB hGm hGlaw
    (D := fun y e => ⨆ t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|)
    (fun y e t => le_ciSup (bddAbove_multiplierProc_sub y hb τ pr e) t) hD' hrM0 hr₂ hρ₂ hn
    hu₁ hu₂ hδ'
  have hmod := measureReal_multiplierModulus_fails_le Pn hfm (τ := τ) (pr := pr) hη
    (Real.rpow_nonneg hA v) hv hηb
    (fun y u hu hub => packing_le_of_isVCType_const hb0 hA hVC hn y u hu hub) hx
  have hFb : Pn.real F ≤ Pn.real Fm + Pn.real N :=
    (measureReal_mono hFsub).trans (measureReal_union_le _ _)
  rw [← hPdef, hlawD] at hbad
  have hset : {ω : ((Fin n → S) × (Fin n → Fin n)) × I | R < |efronSupMap c f ω.1 - W ω|}
      = {ω | R < dist (Zf ω.1) (W ω)} := by
    ext ω; simp [hZf, Real.dist_eq]
  rw [hset]
  linarith

end Coupling

/-- **Non-vacuity of `exists_efronSup_coupled`**: for any standard Borel `S` and law `μ`, the
hypotheses hold for the one-point index set with the constant function `f = 1` (VC type by
`CCKModuli.exists_isVCType_singleton`), `b = 1`, `c = 0`, `B = 0`, `G = 0`, `η₀ = 1/2`, `η = 1`,
`s = s' = x = u₁ = u₂ = 0`, `δ = δ' = 1`, `p = 1`, once `n` is large enough
(`CCKDataEvents.exists_nat_netRadius_condition`). The example shows that the hypotheses are
consistent; its conclusion is degenerate (`Z* = 0`, and the right side exceeds `1`).
A contentful example (an infinite VC-type class, a nondegenerate Gaussian limit and an
explicit rate, for all large `n`) is
`CCKBootstrapRateExample.exists_efronSup_coupled_rate_example`, through the rate form
`CCKBootstrapRates.exists_efronSup_coupled_rate`. -/
theorem exists_efronSup_coupled_example {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ A v : ℝ, ∃ N : ℕ,
      ∃ W : ((Fin (N + 1) → S) × (Fin (N + 1) → Fin (N + 1))) × I → ℝ, Measurable W ∧
        (efronSpace μ (N + 1)).map (fun ω => (ω.1.1, W ω))
          = (Measure.pi fun _ : Fin (N + 1) => μ).prod
              ((Measure.dirac ()).map fun _ : Unit => shiftedSup (fun _ : Unit => (0 : ℝ))
                (fun _ => 0)) ∧
        (efronSpace μ (N + 1)).real {ω |
            (2 * 0 + ((subGaussianConst.{0, 0} : ℝ)
                * (1 * (√(Real.log (1 + A ^ v)) + √(v * Real.log (1 / 1)) + 2 * √v)) + 0)
              + 0 + 1)
            + (2 * 0 + 2 * (1 * vcModulusDeviation A v (1 / 1) 1 (N + 1) 0)
              + ((subGaussianConst.{0, 0} : ℝ)
                * (1 * (√(Real.log (1 + A ^ v)) + √(v * Real.log (1 / 1)) + 2 * √v)) + 0)
              + 4 * 1)
            < |efronSupMap (fun _ : Unit => (0 : ℝ)) (fun _ _ => (1 : ℝ)) ω.1 - W ω|}
          ≤ steinConst * max 1 (Real.log ((1 : ℕ) : ℝ)) ^ 2
                / (1 ^ 3 * √(((N + 1 : ℕ) : ℝ)))
                * ((1 + 12 * √3) * (2 * 1) ^ 3 + (2 * 1) ^ 3
                  + 2 * (√(4 + 2) * (2 * 1 * √(Real.log ((1 : ℕ) : ℝ)) + 2 * 1)) ^ (4 : ℝ)
                    / (1 * √(((N + 1 : ℕ) : ℝ)) / (3 * max 1 (Real.log ((1 : ℕ) : ℝ)))))
              + Real.exp (-0) + Real.exp (-(0 ^ 2 / (2 * 1 ^ 2)))
              + (gaussCompConst * max 1 (Real.log ((1 : ℕ) : ℝ)) * (0 + 2 * 1 * 0) / 1 ^ 2
                + Real.exp (-(0 ^ 2 / (2 * 1 ^ 2))) + 0)
            + ((((1 : ℕ) : ℝ)) ^ 2
                * (2 * Real.exp (-(((N + 1 : ℕ) : ℝ) * 0 ^ 2) / (2 * (1 ^ 2) ^ 2)))
              + ((1 : ℕ) : ℝ) * (2 * Real.exp (-(((N + 1 : ℕ) : ℝ) * 0 ^ 2) / (2 * 1 ^ 2)))
              + 2 * Real.exp (-0)) := by
  obtain ⟨A, v, hA, hv, hVC⟩ := exists_isVCType_singleton
  have hVC1 : IsVCType (range fun (_ : Unit) (_ : S) => (1 : ℝ)) (fun _ => 1) A v := by
    rw [range_const]
    exact hVC (fun _ : S => (1 : ℝ)) measurable_const fun _ => zero_le_one
  obtain ⟨N, hN⟩ := exists_nat_netRadius_condition A v (η₀ := 1 / 2) (s := 0) (η := 1)
    (by norm_num) le_rfl (by norm_num)
  refine ⟨A, v, N, ?_⟩
  exact exists_efronSup_coupled (n := N + 1) (p := 1) (T := Unit) (Q := Measure.dirac ())
    (κ := Fin 1) (μ := μ) (f := fun _ _ => (1 : ℝ)) (fun _ => measurable_const) one_pos
    (fun _ _ => by simp) hA.le hv.le hVC1 (c := fun _ => 0) (τ := fun _ => ())
    (pr := fun _ => 0) (ε := 0) (fun _ => by simp) 0 (fun j k => by simp)
    (G := fun _ _ => 0) aemeasurable_const
    (by simp only [Matrix.zero_mulVec, Measure.map_const]; simp; rfl) aemeasurable_const
    (D' := fun _ => 0) (fun _ _ => by simp) le_rfl (by simp) (η₀ := 1 / 2) (by norm_num)
    (by norm_num) (fun _ => by simp) le_rfl one_pos le_rfl
    (by simpa using hN (N + 1) (Nat.le_succ N) (Nat.succ_pos N))
    le_rfl le_rfl le_rfl le_rfl one_pos one_pos

end CCKEmpiricalBootstrapCoupling
end EmpiricalProcess
