/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKConditionalStrassen
import EmpiricalProcess.Literature.CCKBootstrapModulus

/-!
# Coupling for the supremum of the multiplier bootstrap process

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Theorem 2.2 (p. 3637), Lemma 4.2 and the proof of
  Theorem 2.2, (15)–(18) (pp. 3641–3642).

## Main results

1. **Conditional law of a function of independent variables** (`sectionKernel`,
   `map_prodMk_eq_compProd`): for `(Y, ξ) ∼ m ⊗ γ` and measurable `h`, the conditional law of
   `h(Y, ξ)` given `Y = y` is the law `γ ∘ h(y, ·)⁻¹` of `h(y, ξ)`, in the sense that
   `(Y, h(Y, ξ)) ∼ m ⊗ κ_h` with `κ_h(y) = γ ∘ h(y, ·)⁻¹`. This identifies the multiplier law
   given the data, used throughout [CCK16] as `P(· | X₁ⁿ)`, with the law under `gaussPi` with the
   data fixed (the form of the library's given-the-data results).
2. **[CCK16], Theorem 2.2, coupling form, bounded classes** (`exists_multiplierSup_coupled`): on
   the canonical space carrying i.i.d. data `y ∼ μⁿ`, independent `N(0, 1)` multipliers `e` and
   an independent uniform `U`, there is a random variable `Z̃ᵉ` independent of the data, with the
   law of `Z̃ = sup_t (c t + G t)` (so `Z̃ᵉ =ᵈ|X₁ⁿ Z̃`, as in [CCK16]), such that
   `P(|Zᵉ − Z̃ᵉ| > 2ε + r₁ + r₂ + δ) ≤ C ℓ (u₁ + 2b u₂)/δ² + ρ₁ + ρ₂`
   `  + 2p² exp(−n u₁²/(2b⁴)) + 2p exp(−n u₂²/(2b²)) + Pⁿ(P_e(D_y > r₁) > ρ₁)`,
   `Zᵉ = sup_t (c t + 𝔾ₙᵉ f_t)`, the last term an outer probability. It combines
   `CCKBootstrap.measureReal_multiplierSup_fails_le`
   (the comparison (15) given the data off an exceptional set of data, the covariance part of the
   data event bounded by Hoeffding's inequality) with the conditional Strassen theorem
   (`CCKConditionalStrassen.exists_conditional_coupling_off`, [CCK16], Lemma 4.2).
3. **Non-vacuity** (`exists_multiplierSup_coupled_example`): the hypotheses hold for the
   one-point index set with `f = 0`, `c = 0` and `G = 0`; then `Zᵉ = 0` and the coupling is
   exact.

## Relation to [CCK16], Theorem 2.2

[CCK16] prove (15) on an event `E` of data with `P(E) ≥ 1 − γ − n⁻¹`, defined by (16)–(18),
and apply Lemma 4.2. Here (15) holds off the exceptional set of
`CCKBootstrap.measureReal_multiplierSup_fails_le`, whose probability is bounded by the
Hoeffding terms for the covariance error of the net and by the probability that the multiplier
modulus given the data is large. The latter term is left as it stands: it is bounded given the
data by `CCKBootstrapModulus.measureReal_multiplierModulus_gt_le` (Dudley and
Borell–Sudakov–Tsirel'son, [CCK16] (21)) on the data where the net has small `L₂(ℙₙ)` radius,
and the probability of the latter data event ([CCK16] (16)–(17), via Lemmas 6.1–6.2) is bounded
for bounded VC-type classes in `CCKDataEvents.measureReal_netRadius_gt_le_of_abs_le`, which
gives the unconditional coupling `CCKDataEvents.exists_multiplierSup_coupled_of_isVCType`.
Envelopes in `L^q` are treated by truncation at the envelope in
`CCKEnvelopeBootstrap.exists_multiplierSup_coupled_of_envelope`. These bounded,
countable, supplied-net free-parameter theorems do not derive `δₙ⁽²⁾` here.
Envelope and sigma-scale rates are in `CCKEnvelopeRates` and `CCKSigmaCoupling`;
native minimal-count source-K and all-positive-n multiplier consumers are in
`CCKMultiplierAdmissibility`.

## Deviations

* Bounded classes `|f_t| ≤ b` (in [CCK16], envelopes in `L^q`), countable `T`, the data space
  `S` standard Borel (in [CCK16], separable metric), the net and the shift as inputs; every
  constant is explicit (up to the library's `gaussCompConst`).
* The coupling is on the canonical product space; `Z̃ᵉ` is a measurable function of the data,
  the multipliers and `U`.
-/

namespace EmpiricalProcess
namespace CCKMultiplierCoupling

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  SupremumGaussianApprox CCKCoupling CCKModuli CCKConcentration CCKBootstrap CCKBootstrapModulus
  StrassenCoupling CCKConditionalStrassen
open scoped ENNReal NNReal Matrix unitInterval

universe w

/-! ### The conditional law of a function of independent variables -/

section Section

variable {Δ E X : Type*} [MeasurableSpace Δ] [MeasurableSpace E] [MeasurableSpace X]

/-- The kernel `y ↦ γ ∘ h(y, ·)⁻¹`, the law of `h(y, ξ)` for `ξ ∼ γ`. -/
noncomputable def sectionKernel (γ : Measure E) [IsProbabilityMeasure γ] (h : Δ × E → X) :
    Kernel Δ X :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const Δ γ).map h

lemma sectionKernel_apply (γ : Measure E) [IsProbabilityMeasure γ] {h : Δ × E → X}
    (hh : Measurable h) (y : Δ) : sectionKernel γ h y = γ.map (fun e => h (y, e)) := by
  rw [sectionKernel, Kernel.map_apply _ hh, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hh measurable_prodMk_left]
  rfl

lemma isMarkovKernel_sectionKernel (γ : Measure E) [IsProbabilityMeasure γ] {h : Δ × E → X}
    (hh : Measurable h) : IsMarkovKernel (sectionKernel γ h) :=
  Kernel.IsMarkovKernel.map _ hh

/-- **The conditional law of `h(Y, ξ)` given `Y`, for independent `Y`, `ξ`.** If
`(Y, ξ) ∼ m ⊗ γ`, then `(Y, h(Y, ξ)) ∼ m ⊗ κ_h` with `κ_h(y) = γ ∘ h(y, ·)⁻¹`
(`sectionKernel`). -/
theorem map_prodMk_eq_compProd (m : Measure Δ) [SFinite m] (γ : Measure E)
    [IsProbabilityMeasure γ] {h : Δ × E → X} (hh : Measurable h) :
    (m.prod γ).map (fun q => (q.1, h q)) = m ⊗ₘ sectionKernel γ h := by
  have := isMarkovKernel_sectionKernel γ hh
  have hm : Measurable (fun q : Δ × E => (q.1, h q)) := measurable_fst.prodMk hh
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun y => ?_
  rw [sectionKernel_apply γ hh, Measure.map_apply (f := fun e => h (y, e))
    (hh.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
  rfl

end Section

/-! ### The multiplier-modulus data event -/

section Modulus

variable {S : Type*} [MeasurableSpace S] {T : Type w} {n p : ℕ}

omit [MeasurableSpace S] in
/-- For a class with `|f_t| ≤ b`, `|𝔾ₙᵉ f_t| ≤ 2b n^{-1/2} ∑ᵢ |eᵢ|`. -/
lemma abs_multiplierProc_le (y : Fin n → S) {f : T → S → ℝ} {b : ℝ}
    (hb : ∀ t x, |f t x| ≤ b) (t : T) (e : Fin n → ℝ) :
    |multiplierProc y f t e| ≤ (√(n : ℝ))⁻¹ * (2 * b * ∑ i, |e i|) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [multiplierProc]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmean : |(n : ℝ)⁻¹ * ∑ k, f t (y k)| ≤ b := by
    rw [abs_mul, abs_inv, abs_of_pos hn', inv_mul_le_iff₀ hn']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |f t (y k)| ≤ ∑ _k : Fin n, b := Finset.sum_le_sum fun k _ => hb _ _
      _ = n * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [multiplierProc, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hterm : ∀ i, |e i * (f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k))| ≤ 2 * b * |e i| := by
    intro i
    rw [abs_mul]
    have h2 : |f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k)| ≤ 2 * b :=
      (abs_sub (f t (y i)) _).trans (by linarith [hb t (y i)])
    calc |e i| * |f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k)| ≤ |e i| * (2 * b) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = 2 * b * |e i| := by ring
  calc |∑ i, e i * (f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k))|
      ≤ ∑ i, |e i * (f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * b * |e i| := Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * b * ∑ i, |e i| := (Finset.mul_sum _ _ _).symm

omit [MeasurableSpace S] in
/-- For a class with `|f_t| ≤ b`, the increments along a net are bounded above in `t`, so
their supremum dominates each of them. -/
lemma bddAbove_multiplierProc_sub (y : Fin n → S) {f : T → S → ℝ} {b : ℝ}
    (hb : ∀ t x, |f t x| ≤ b) (τ : Fin p → T) (pr : T → Fin p) (e : Fin n → ℝ) :
    BddAbove (range fun t => |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|) := by
  refine ⟨2 * ((√(n : ℝ))⁻¹ * (2 * b * ∑ i, |e i|)), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_sub (multiplierProc y f t e) _).trans (by
    linarith [abs_multiplierProc_le y hb t e, abs_multiplierProc_le y hb (τ (pr t)) e])

/-- **The multiplier-modulus data event** ([CCK16], (21), p. 3642, through
`CCKBootstrapModulus.measureReal_multiplierModulus_gt_le`). For a countable class of
measurable functions whose `L₂(ℙₙ)` packing numbers satisfy `D(u) ≤ K (σ/u)^c` for every data
set `y` and `0 < u ≤ σ` (for instance a VC-type class with a constant envelope), a net `τ`
with projection `pr`, `0 < η ≤ σ` and `x ≥ 0`, the data on which
`P_e(sup_t |𝔾ₙᵉ f_t − 𝔾ₙᵉ f_{τ (pr t)}| > K₀ I + x) ≤ exp(−x²/(2η²))` fails,
`I = η (√(log (1 + K)) + √(c log (σ/η)) + 2√c)`, are contained in the data on which the net
has `L₂(ℙₙ)` radius larger than `η`, so their outer probability is at most that of
`{y : ∃ t, ‖f_t − f_{τ (pr t)}‖_{ℙₙ,2} > η}` ([CCK16], (17), in the form of a net radius).
Here `σ` is written `R`.
The probability of the latter event is not bounded here (for bounded VC-type classes see
`CCKDataEvents.measureReal_netRadius_gt_le_of_abs_le`). -/
theorem measureReal_multiplierModulus_fails_le [Countable T] [NeZero p] (ρ : Measure (Fin n → S))
    [IsFiniteMeasure ρ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {τ : Fin p → T}
    {pr : T → Fin p} {η : ℝ}
    (hη : 0 < η) {K c R : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hηR : η ≤ R)
    (hpack : ∀ (y : Fin n → S) (u : ℝ), 0 < u → u ≤ R →
      (lpPackingNumber 2 (empiricalMeasure y) (ENNReal.ofReal u) (range f) : ℝ≥0∞)
        ≤ ENNReal.ofReal (K * (R / u) ^ c))
    {x : ℝ} (hx : 0 ≤ x) :
    ρ.real {y | ¬ (gaussPi (Fin n)).real {e | (subGaussianConst.{0, w} : ℝ)
        * (η * (√(Real.log (1 + K)) + √(c * Real.log (R / η)) + 2 * √c)) + x
        < ⨆ t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|}
          ≤ Real.exp (-(x ^ 2 / (2 * η ^ 2)))}
      ≤ ρ.real {y | ¬ ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y)
          ≤ ENNReal.ofReal η} := by
  refine measureReal_mono fun y hy hnet => hy ?_
  exact measureReal_multiplierModulus_gt_le y hfm hη hnet hK hc hηR (hpack y) hx

end Modulus

/-! ### The multiplier bootstrap coupling for bounded classes -/

section Coupling

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type*} [Countable T]
  {n p : ℕ}

/-- The canonical space of [CCK16], Theorem 2.2: data `y ∼ μⁿ`, multipliers `e ∼ N(0, Iₙ)` and
a uniform variable on `[0, 1]`, all independent. -/
noncomputable def multiplierSpace (μ : Measure S) (n : ℕ) :
    Measure (((Fin n → S) × (Fin n → ℝ)) × I) :=
  ((Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n))).prod volume

instance (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (multiplierSpace μ n) := by
  unfold multiplierSpace; infer_instance

omit [StandardBorelSpace S] in
lemma measurable_multiplierSup {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) (c : T → ℝ) :
    Measurable (fun q : (Fin n → S) × (Fin n → ℝ) =>
      shiftedSup c (fun t => multiplierProc q.1 f t q.2)) := by
  unfold shiftedSup multiplierProc
  refine Measurable.iSup fun t => measurable_const.add (measurable_const.mul ?_)
  refine Finset.measurable_sum Finset.univ
    (f := fun i (q : (Fin n → S) × (Fin n → ℝ)) =>
      q.2 i * (f t (q.1 i) - (n : ℝ)⁻¹ * ∑ k, f t (q.1 k))) fun i _ => ?_
  refine ((measurable_pi_apply i).comp measurable_snd).mul
    (((hfm t).comp ((measurable_pi_apply i).comp measurable_fst)).sub
      (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun k _ =>
        (hfm t).comp ((measurable_pi_apply k).comp measurable_fst))))

variable {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Coupling for the supremum of the multiplier bootstrap process, bounded classes** (the
library's form of [CCK16], Theorem 2.2, p. 3637, through (15) and Lemma 4.2, p. 3641). On the
canonical space `multiplierSpace μ n` (data `y ∼ μⁿ`, multipliers `e ∼ N(0, Iₙ)`, uniform `U`,
independent), let `Zᵉ = sup_t (c t + 𝔾ₙᵉ f_t)` (`𝔾ₙᵉ` the multiplier process of the data,
`CCKBootstrap.multiplierProc`), for a countable class of measurable functions with
`|f_t| ≤ b`. Let the net `τ`, its projection `pr`, the shift `c` with
`|c t − c (τ (pr t))| ≤ ε`, the process `G` on `(Ω', Q)` with net marginal `N(0, BBᵀ)`,
`BBᵀ` the covariance of `(f_{τ j})ⱼ` under `μ`, and the moduli `D`, `D'` be as in
`CCKBootstrap.measureReal_multiplierSup_fails_le`, with `Q(D' > r₂) ≤ ρ₂`, `ρ₁ ≥ 0`. Then for
`δ > 0` and `u₁, u₂ ≥ 0` there is a measurable `W` (`Z̃ᵉ` of [CCK16]) such that `(y, W)` has
law `μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)` (so `W` is independent of the data and
`W =ᵈ|X₁ⁿ Z̃`), and
`P(|Zᵉ − W| > 2ε + r₁ + r₂ + δ) ≤ C ℓ (u₁ + 2b u₂)/δ² + ρ₁ + ρ₂`
`  + 2p² exp(−n u₁²/(2b⁴)) + 2p exp(−n u₂²/(2b²)) + μⁿ(P_e(D_y > r₁) > ρ₁)`,
`C = gaussCompConst`, `ℓ = max(1, log p)`, the last term an outer probability (the set of data
need not be measurable).

Deviations from [CCK16]: bounded classes in place of envelopes in `L^q`; the error is in terms
of the net, the moduli and the free parameters `δ, u₁, u₂` (with `u₁ ≍ b² √(log(p/γ)/n)`,
`u₂ ≍ b √(log(p/γ)/n)` the Hoeffding terms are `≤ γ`); the probability that the multiplier
modulus is large given the data is left as a term (see the module docstring). Non-vacuity:
`exists_multiplierSup_coupled_example`. -/
theorem exists_multiplierSup_coupled [NeZero p] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ t x, |f t x| ≤ b)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D : (Fin n → S) → (Fin n → ℝ) → ℝ}
    (hD : ∀ y e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ D y e)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hρ₁ : 0 ≤ ρ₁)
    (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hn : 0 < n) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε + r₁ + r₂ + δ <
          |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2 + ρ₁ + ρ₂
          + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (b ^ 2) ^ 2)))
            + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * b ^ 2)))
            + (Measure.pi fun _ : Fin n => μ).real
                {y | ¬ (gaussPi (Fin n)).real {e | r₁ < D y e} ≤ ρ₁}) := by
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set P := multiplierSpace μ n with hP
  set Zf : (Fin n → S) × (Fin n → ℝ) → ℝ :=
    fun q => shiftedSup c (fun t => multiplierProc q.1 f t q.2) with hZf
  have hZfm : Measurable Zf := measurable_multiplierSup hfm c
  set ν := Q.map fun ω' => shiftedSup c (G ω') with hν
  have hνP : IsProbabilityMeasure ν := inferInstance
  set K := sectionKernel (gaussPi (Fin n)) Zf with hK
  have hKm : IsMarkovKernel K := isMarkovKernel_sectionKernel _ hZfm
  obtain ⟨-, hU, hUlaw, hind, hfst⟩ := randomization_hypotheses (Pn.prod (gaussPi (Fin n)))
  have hD₀ : Measurable (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => ω.1.1) := measurable_fst.fst
  have hV : Measurable (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => Zf ω.1) :=
    hZfm.comp measurable_fst
  have hlawD : P.map (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => ω.1.1) = Pn := by
    have : (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_fst, hP, multiplierSpace, hfst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hκ : P.map (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => (ω.1.1, Zf ω.1))
      = P.map (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => ω.1.1) ⊗ₘ K := by
    have : (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => (ω.1.1, Zf ω.1))
        = (fun q : (Fin n → S) × (Fin n → ℝ) => (q.1, Zf q)) ∘ Prod.fst := rfl
    rw [hlawD, this, ← Measure.map_map (measurable_fst.prodMk hZfm) measurable_fst, hP,
      multiplierSpace, hfst, map_prodMk_eq_compProd _ _ hZfm]
  have hindDV : IndepFun (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => (ω.1.1, Zf ω.1))
      Prod.snd P :=
    hind.comp (measurable_fst.prodMk hZfm) measurable_id
  set F : Set (Fin n → S) := {y | ¬ ∀ A : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ A}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + δ) A}
            + gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2 + ρ₁ + ρ₂}
    with hF
  have hε₀ : 0 ≤ gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2 + ρ₁ + ρ₂ := by
    have h1 : 0 ≤ ρ₂ := measureReal_nonneg.trans hρ₂
    have h2 : 0 ≤ gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2 := by
      have := gaussCompConst_nonneg
      have : (0 : ℝ) ≤ max 1 (Real.log p) := zero_le_one.trans (le_max_left _ _)
      positivity
    linarith
  have hr : 0 ≤ 2 * ε + r₁ + r₂ + δ := by
    have : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
    linarith
  have hcond : ∀ y ∉ F, StrassenCondition (K y) ((Kernel.const _ ν) y)
      (2 * ε + r₁ + r₂ + δ)
      (gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2 + ρ₁ + ρ₂) := by
    intro y hy A hA
    simp only [hF, mem_ofPred_eq, not_not] at hy
    rw [Kernel.const_apply, hK, sectionKernel_apply _ hZfm,
      map_measureReal_apply (f := fun e => Zf (y, e)) (hZfm.comp measurable_prodMk_left) hA, hν,
      map_measureReal_apply_of_aemeasurable hZ isClosed_cthickening.measurableSet]
    have := hy A
    rw [← add_assoc, ← add_assoc]
    exact this
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_conditional_coupling_off hD₀ hV hU hUlaw hindDV
    hκ hr F hε₀ hcond
  have hPdef : P = (Pn.prod (gaussPi (Fin n))).prod volume := rfl
  refine ⟨W, hW, ?_, ?_⟩
  · rw [hPdef, hlaw, ← hPdef, hlawD, Measure.compProd_const]
  · have hfail := measureReal_multiplierSup_fails_le (μ := μ) (ρ₁ := ρ₁) hfm hb0 hb hc B hB
      hGm hGlaw hD hD' hr₁ hr₂ hρ₂ hn hu₁ hu₂ hδ
    rw [← hPdef, hlawD] at hbad
    have hset : {ω : ((Fin n → S) × (Fin n → ℝ)) × I | 2 * ε + r₁ + r₂ + δ <
        |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        = {ω | 2 * ε + r₁ + r₂ + δ < dist (Zf ω.1) (W ω)} := by
      ext ω; simp [hZf, Real.dist_eq]
    rw [hset]
    linarith

/-- **Non-vacuity of `exists_multiplierSup_coupled`.** The hypotheses hold for the one-point
index set, `f = 0`, `b = 1`, `c = 0`, the net `τ = id` (`p = 1`), `B = 0`, `G = 0` on a
one-point space, zero moduli and `r₁ = r₂ = ρ₁ = ρ₂ = 0`, for any data law `μ`, `n ≥ 1`,
`u₁, u₂ ≥ 0` and `δ > 0`. The example is degenerate (`Zᵉ = Z̃ = 0`, and `W = 0` would do): it
shows only that the hypotheses are consistent, not that the coupling has content. A contentful
example needs a Gaussian process with the covariance of a nonzero class under `μ`; none is
formalized. -/
theorem exists_multiplierSup_coupled_example {n : ℕ} (hn : 0 < n) {u₁ u₂ δ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hδ : 0 < δ) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod
            ((Measure.dirac ()).map fun _ : Unit => shiftedSup (fun _ : Unit => (0 : ℝ))
              (fun _ => 0)) ∧
      (multiplierSpace μ n).real {ω | 2 * 0 + 0 + 0 + δ <
          |shiftedSup (fun _ : Unit => (0 : ℝ))
            (fun t => multiplierProc ω.1.1 (fun _ _ => (0 : ℝ)) t ω.1.2) - W ω|}
        ≤ gaussCompConst * max 1 (Real.log (1 : ℕ)) * (u₁ + 2 * 1 * u₂) / δ ^ 2 + 0 + 0
          + (((1 : ℕ) : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (1 ^ 2) ^ 2)))
            + ((1 : ℕ) : ℝ) * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * 1 ^ 2)))
            + (Measure.pi fun _ : Fin n => μ).real
                {y : Fin n → S | ¬ (gaussPi (Fin n)).real
                  {e | (0 : ℝ) < (fun (_ : Fin n → S) (_ : Fin n → ℝ) => (0 : ℝ)) y e} ≤ 0}) :=
  exists_multiplierSup_coupled (p := 1) (T := Unit) (Q := Measure.dirac ()) (κ := Fin 1)
    (f := fun _ _ => (0 : ℝ)) (fun _ => measurable_const) zero_le_one
    (fun _ _ => by simp) (c := fun _ => 0) (τ := fun _ => ()) (pr := fun _ => 0) (ε := 0)
    (fun _ => by simp) 0 (fun j k => by simp) (G := fun _ _ => 0) aemeasurable_const
    (by simp only [Matrix.zero_mulVec, Measure.map_const]; simp; rfl) aemeasurable_const
    (D := fun _ _ => 0) (fun y e t => by simp) (D' := fun _ => 0) (fun _ _ => by simp)
    le_rfl le_rfl le_rfl (by simp) hn hu₁ hu₂ hδ

end Coupling

/-! ### The coupling with the multiplier modulus discharged -/

section CouplingPacking

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Coupling for the supremum of the multiplier bootstrap process, with the multiplier
modulus bounded given the data** (the library's form of [CCK16], Theorem 2.2, p. 3637, with
Step 2 and (21), p. 3642). `exists_multiplierSup_coupled` with the multiplier modulus
`D_y(e) = sup_t |𝔾ₙᵉ f_t − 𝔾ₙᵉ f_{τ (pr t)}|` controlled by
`measureReal_multiplierModulus_fails_le`: if the `L₂(ℙₙ)` packing numbers of the class satisfy
`D(u) ≤ K (σ/u)^c` for all data and `0 < u ≤ σ` (here `σ` is written `R`), `0 < η ≤ σ` and
`x ≥ 0`, then with `r₁ = K₀ η (√(log (1 + K)) + √(c log (σ/η)) + 2√c) + x`
(`K₀ = subGaussianConst`) there is `W` independent of the data with the law of
`Z̃ = sup_t (c t + G t)` and
`P(|Zᵉ − W| > 2ε + r₁ + r₂ + δ) ≤ C ℓ (u₁ + 2b u₂)/δ² + exp(−x²/(2η²)) + ρ₂`
`  + 2p² exp(−n u₁²/(2b⁴)) + 2p exp(−n u₂²/(2b²)) + μⁿ(∃ t, ‖f_t − f_{τ (pr t)}‖_{ℙₙ,2} > η)`.
The last term is the outer probability of the net-radius data event ([CCK16], (17)), which is
not bounded here (it is bounded by `e^{−s}` for bounded VC-type classes in
`CCKDataEvents.exists_multiplierSup_coupled_of_isVCType`). Non-vacuity: the hypotheses are
those of `exists_multiplierSup_coupled` (see
`exists_multiplierSup_coupled_example`) together with a packing bound, which holds for
VC-type classes with a constant envelope (`CCKModuli.IsVCType`); no separate example is
formalized. -/
theorem exists_multiplierSup_coupled_of_packing [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ t x, |f t x| ≤ b)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η : ℝ} (hη : 0 < η) {K c' R : ℝ} (hK : 0 ≤ K) (hc' : 0 ≤ c') (hηR : η ≤ R)
    (hpack : ∀ (y : Fin n → S) (u : ℝ), 0 < u → u ≤ R →
      (lpPackingNumber 2 (empiricalMeasure y) (ENNReal.ofReal u) (range f) : ℝ≥0∞)
        ≤ ENNReal.ofReal (K * (R / u) ^ c'))
    {x : ℝ} (hx : 0 ≤ x)
    (hn : 0 < n) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε
          + ((subGaussianConst.{0, w} : ℝ)
            * (η * (√(Real.log (1 + K)) + √(c' * Real.log (R / η)) + 2 * √c')) + x)
          + r₂ + δ < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * b * u₂) / δ ^ 2
            + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂
          + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (b ^ 2) ^ 2)))
            + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * b ^ 2)))
            + (Measure.pi fun _ : Fin n => μ).real
                {y | ¬ ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y)
                  ≤ ENNReal.ofReal η}) := by
  set r₁ := (subGaussianConst.{0, w} : ℝ)
    * (η * (√(Real.log (1 + K)) + √(c' * Real.log (R / η)) + 2 * √c')) + x with hr₁def
  have hr₁ : 0 ≤ r₁ := by
    have : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
    positivity
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled (μ := μ) hfm hb0 hb hc B hB hGm
    hGlaw hZ (D := fun y e => ⨆ t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|)
    (fun y e t => le_ciSup (bddAbove_multiplierProc_sub y hb τ pr e) t) hD' hr₁ hr₂
    (Real.exp_pos (-(x ^ 2 / (2 * η ^ 2)))).le hρ₂ hn hu₁ hu₂ hδ
  refine ⟨W, hW, hlaw, hbad.trans ?_⟩
  have hmod := measureReal_multiplierModulus_fails_le (Measure.pi fun _ : Fin n => μ) hfm
    (τ := τ) (pr := pr) hη hK hc' hηR hpack hx
  rw [← hr₁def] at hmod
  linarith

end CouplingPacking

end CCKMultiplierCoupling
end EmpiricalProcess
