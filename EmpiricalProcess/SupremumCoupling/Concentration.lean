/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.Moduli
import EmpiricalProcess.BernoulliProcess.Chaining
import EmpiricalProcess.Probability.BorellTIS
import EmpiricalProcess.Probability.TalagrandForms
import EmpiricalProcess.Bracketing.MaximalEnvelope

/-!
# CCK couplings with concentration of the discretization moduli

Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597.
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.
* van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
  Proposition A.2.1 (Borell's inequality, p. 603) and (2.15.9) (Bousquet's inequality, p. 368),
  in the library's forms.

Locators: [CCK16] Theorem 2.1 (p. 3636), (10) and Steps 1–3 of its proof (pp. 3639–3640),
Lemmas 6.1–6.3 (p. 3649); [CCK14] Corollary 2.2 (p. 1573), Theorem 5.1 (p. 1590).

`EmpiricalProcess.SupremumCoupling.Moduli` bounds the discretization moduli of the CCK coupling
(`SupremumCoupling`) by entropy and enters them through Markov's inequality, so that its probability
terms are of order `E D / r`. This file replaces Markov's inequality by concentration on both
sides, as in [CCK16], Steps 2–3: Borell's inequality for the Gaussian modulus
`D' = sup_t |G t − G (τ (pr t))|` and Bousquet's inequality for the empirical modulus.

## Main results

1. **Gaussian modulus** (`measure_le_netModulus_le_of_isGaussianProcess`,
   `measureReal_netModulus_gt_le_of_isGaussianProcess`): for a Gaussian process on a countable
   index set with `Var(G t − G (τ (pr t))) ≤ σ²`, `Q(D' ≥ m + x) ≤ exp(−2x²/(π²σ²))` for any
   `m ≥ E D'`, and `Q(D' > K I + x) ≤ exp(−2x²/(π²σ²))` with Dudley's bound `K I`;
   `exp_neg_borell_eq` gives the `γ` form.
2. **Gaussian side of the coupling** (`measureReal_shiftedSup_mem_le_of_isGaussianProcess`): the
   Strassen-form inequality of `SupremumCoupling` with the Gaussian term `exp(−2x²/(π²σ²))`.
3. **Empirical modulus** (`empNetModulus`, `integral_empNetModulus_le_of_isVCType`,
   `measureReal_empNetModulus_gt_le_of_isVCType`): for VC-type classes with envelope `≤ 1`,
   `Pⁿ(sup_{h ∈ 𝓜} |𝔾ₙ h| > B + √(2tw) + 2t/(3√n)) ≤ e^{−t}`.
4. **Bounded envelopes by rescaling** (`IsVCType.image_const_mul`, `empNetModulus_const_mul`,
   `measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le`): the same for `|F| ≤ b`.
5. **Couplings for VC-type classes**
   (`measureReal_shiftedSup_mem_le_of_isVCType_of_isGaussianProcess`,
   `exists_shiftedSup_coupled_of_isVCType_of_isGaussianProcess`): envelope `|F| ≤ b`, Gaussian
   `G`, probability terms `e^{−t} + exp(−2x²/(π²σ²))` (`1/n + γ` for `t = log n` and
   `x = π σ √(log (1/γ)/2)`; the assignment is free, and `x = π σ √(log n / 2)`,
   `t = log (1/γ)` gives `n^{-1}` on the Gaussian side and `γ` on the empirical side, as in
   [CCK16], Steps 2–3).
6. **Non-vacuity**: `gaussianReal_abs_tail_le`, `eucGaussProc_netModulus_gt_le` (nontrivial),
   `empNetModulus_const_example` (consistency of the hypotheses only).

## Deviations from [CCK14] and [CCK16]

* **Constants.** Borell's inequality has the Maurey–Pisier exponent `2x²/(π²σ²)` in place of
  `x²/(2σ²)`; Bousquet's inequality replaces [CCK16], Lemma 6.1.
* **Bounded envelopes.** The empirical deviation inequality here needs `|F| ≤ b`. The
  unbounded-envelope inequality of [CCK14], Theorem 5.1 / [CCK16], Lemma 6.1 (`F ∈ L^q`,
  polynomial tail) is not used here; an analogue (truncation at the envelope plus Bousquet's
  inequality) and the corresponding couplings for `F ∈ L^q` are in
  `EmpiricalProcess.SupremumCoupling.UnboundedEnvelope`.
* **Rates.** As in `SupremumCoupling`, the comparison step is the library's third-order Lindeberg
  bound; the `Kₙ`-optimized rate of [CCK16], Theorem 2.1, is not derived here (it is in
  `EmpiricalProcess.SupremumCoupling.Stein`), and the user chooses
  `δ, η, r, β, t, x`.
* **Setting.** `T` countable (in place of pointwise measurability (A1)); the net is an input;
  `G` is a Gaussian process (Mathlib's `IsGaussianProcess`), sub-Gaussian for the metric of `T`,
  with the right net marginal and bounded increments along the net on every path.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox HighDimCLT
  HighDimCLTRate SupremumGaussianApprox StrassenCoupling SupremumCoupling
open scoped ENNReal NNReal

/-! ### Auxiliary facts on suprema -/

section Aux

/-- `ofReal (⨆ᵢ aᵢ) ≤ c` as soon as `ofReal aᵢ ≤ c` for every `i` (nonempty index type). -/
lemma ofReal_iSup_le {ι : Sort*} [Nonempty ι] {a : ι → ℝ} {c : ℝ≥0∞}
    (h : ∀ i, ENNReal.ofReal (a i) ≤ c) : ENNReal.ofReal (⨆ i, a i) ≤ c := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  refine ENNReal.ofReal_le_of_le_toReal (ciSup_le fun i => ?_)
  calc a i ≤ (ENNReal.ofReal (a i)).toReal := le_max_left _ _
    _ ≤ c.toReal := ENNReal.toReal_mono hc (h i)

/-- `ofReal (supₜ |xₜ|) ≤ supₜ ‖xₜ‖ₑ`. -/
lemma ofReal_iSup_abs_le_iSup_enorm {ι : Sort*} [Nonempty ι] (x : ι → ℝ) :
    ENNReal.ofReal (⨆ i, |x i|) ≤ ⨆ i, ‖x i‖ₑ :=
  ofReal_iSup_le fun i => by
    rw [← Real.eNorm_eq_ofReal_abs]; exact le_iSup (fun i => ‖x i‖ₑ) i

/-- A lower-integral bound on `supₜ ‖Xₜ‖ₑ` bounds the integral of `supₜ |Xₜ|` (no
integrability needed: if `supₜ |Xₜ|` is not integrable, its integral is `0`). -/
lemma integral_iSup_abs_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Type*} [Countable T] [Nonempty T] {X : T → Ω → ℝ} (hXm : ∀ t, AEMeasurable (X t) P)
    {m : ℝ} (hm : 0 ≤ m) (h : ∫⁻ ω, ⨆ t, ‖X t ω‖ₑ ∂P ≤ ENNReal.ofReal m) :
    ∫ ω, ⨆ t, |X t ω| ∂P ≤ m := by
  have hmeas : AEMeasurable (fun ω => ⨆ t, |X t ω|) P :=
    AEMeasurable.iSup fun t => continuous_abs.measurable.comp_aemeasurable (hXm t)
  have h0 : 0 ≤ᵐ[P] fun ω => ⨆ t, |X t ω| :=
    ae_of_all _ fun ω => Real.iSup_nonneg fun t => abs_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hm
    ((lintegral_mono fun ω => ofReal_iSup_abs_le_iSup_enorm fun t => X t ω).trans h)

end Aux

/-! ### The Gaussian modulus: Borell's inequality -/

section GaussianModulus

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {T : Type*}

/-- The increments `t ↦ Xₜ − X_{g t}` of a Gaussian process along any map `g : T → T` form a
Gaussian process. -/
lemma isGaussianProcess_sub_comp {X : T → Ω' → ℝ} (hX : IsGaussianProcess X Q) (g : T → T) :
    IsGaussianProcess (fun t ω => X t ω - X (g t) ω) Q := by
  classical
  exact hX.of_isGaussianProcess fun t => ⟨{t, g t},
    { toFun x := x ⟨t, by simp⟩ - x ⟨g t, by simp⟩
      map_add' x y := by simp only [Pi.add_apply]; ring
      map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
    by simp⟩

/-- **Borell's inequality for the discretization modulus of a Gaussian process** ([CCK16],
Step 2 of the proof of Theorem 2.1, pp. 3639–3640, where the Borell–Sudakov–Tsirel'son
inequality is applied to `‖G_P‖_{𝓕_ε}`). Let `G` be a Gaussian process on a countable nonempty
index set `T` and `g : T → T` (for a net, `g = τ ∘ pr`), with `Var(G t − G (g t)) ≤ σ²` for all
`t` and `D' = sup_t |G t − G (g t)|` a.s. finite. If `E D' ≤ m`, then for `u ≥ 0`
`Q(D' ≥ m + u) ≤ exp(−2u²/(π²σ²))`.

Deviations: the Maurey–Pisier constant `2/π²` in place of `1/2` in the exponent
(`EmpiricalProcess.BorellTIS`); a countable index set in place of separability; no centring.

Non-vacuity: `gaussianReal_abs_tail_le` (the modulus `|ω|` of a two-point Gaussian process). -/
theorem measure_le_netModulus_le_of_isGaussianProcess [Countable T] [Nonempty T]
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q) (g : T → T) {σ : ℝ}
    (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (g t); Q] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω' ∂Q, BddAbove (range fun t => |G ω' t - G ω' (g t)|)) {m : ℝ}
    (hm : ∫ ω', ⨆ t, |G ω' t - G ω' (g t)| ∂Q ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    Q {ω' | m + u ≤ ⨆ t, |G ω' t - G ω' (g t)|} ≤
      ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * σ ^ 2)))) := by
  set X : T → Ω' → ℝ := fun t ω' => G ω' t - G ω' (g t) with hXdef
  have hX : IsGaussianProcess X Q := isGaussianProcess_sub_comp hG g
  have hmgf := BorellTIS.lintegral_exp_mul_iSup_abs_sub_le_of_ae_bddAbove hX hσ hbdd
  have hYm : AEMeasurable (fun ω' => (⨆ t, |X t ω'|) - ∫ ω'', ⨆ t, |X t ω''| ∂Q) Q :=
    (AEMeasurable.iSup fun t =>
      continuous_abs.measurable.comp_aemeasurable (hX.aemeasurable t)).sub aemeasurable_const
  have htail := BorellTIS.measure_le_le_of_lintegral_exp_le_sigma hYm hmgf hu
  refine le_trans (measure_mono ?_) htail
  intro ω' hω
  change m + u ≤ ⨆ t, |X t ω'| at hω
  show u ≤ (⨆ t, |X t ω'|) - ∫ ω'', ⨆ t, |X t ω''| ∂Q
  linarith

/-- The deviation `u = π σ √(log (1/γ) / 2)` turns the Borell bound `exp(−2u²/(π²σ²))` into
`γ`, for `σ > 0` and `0 < γ ≤ 1`. -/
lemma exp_neg_borell_eq {σ γ : ℝ} (hσ : 0 < σ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Real.exp (-(2 * (π * σ * √(Real.log (1 / γ) / 2)) ^ 2 / (π ^ 2 * σ ^ 2))) = γ := by
  have hL : 0 ≤ Real.log (1 / γ) / 2 :=
    div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hγ0]; linarith)) zero_le_two
  have h : 2 * (π * σ * √(Real.log (1 / γ) / 2)) ^ 2 / (π ^ 2 * σ ^ 2) = Real.log (1 / γ) := by
    rw [mul_pow, Real.sq_sqrt hL, mul_pow]
    field_simp
  rw [h, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end GaussianModulus

/-! ### The Gaussian modulus: Dudley's bound and Borell's inequality -/

section GaussianDudley

universe u v

/-- **Concentration of the Gaussian discretization modulus** ([CCK16], Step 2 of the proof of
Theorem 2.1, pp. 3639–3640: Dudley's bound on `E ‖G_P‖_{𝓕_ε}` followed by the
Borell–Sudakov–Tsirel'son inequality). Let `G` be a Gaussian process on a countable nonempty
pseudo-extended-metric space `T`, sub-Gaussian for the metric (as a centered Gaussian process is
for its standard-deviation metric), `τ : Fin p → T` with projection `pr` an `η`-net,
`Var(G t − G (τ (pr t))) ≤ σ²`, the increments along the net a.s. bounded, and
`∫₀^η ψ₂⁻¹(D(ε, T)) dε ≤ I`. Then for `x ≥ 0`, with `D' = sup_t |G t − G (τ (pr t))|`,
`Q(D' > K I + x) ≤ exp(−2x²/(π²σ²))`, `K = subGaussianConst`.

Compared with the Markov bound `K I / r` of
`SupremumCoupling.measureReal_netModulus_gt_le_of_isSubGaussianProcess`, the tail beyond the Dudley
level `K I` is Gaussian; with `x = π σ √(log (1/γ)/2)` it is `γ` (`exp_neg_borell_eq`).
Deviations: the constant `2/π²` in place of `1/2` (Maurey–Pisier); `T` countable.

Non-vacuity: `eucGaussProc_netModulus_gt_le` (the canonical Gaussian process on a finite subset
of `ℝⁿ`). -/
theorem measureReal_netModulus_gt_le_of_isGaussianProcess {Ω' : Type u} [MeasurableSpace Ω']
    {Q : Measure Ω'} {T : Type v} [PseudoEMetricSpace T] [Countable T] [Nonempty T]
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q) {p : ℕ} {τ : Fin p → T}
    {pr : T → Fin p} {η : ℝ≥0} (hη : 0 < η) (hnet : ∀ t, edist t (τ (pr t)) ≤ η)
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ᵐ ω' ∂Q, BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|))
    {I : ℝ} (hI0 : 0 ≤ I) (hI : coveringIntegral (psiExp 2) (univ : Set T) η ≤ ENNReal.ofReal I)
    {x : ℝ} (hx : 0 ≤ x) :
    Q.real {ω' | subGaussianConst.{u, v} * I + x < ⨆ t, |G ω' t - G ω' (τ (pr t))|} ≤
      Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
  have := hG.isProbabilityMeasure
  have hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q := fun t => hG.aemeasurable t
  have hE := lintegral_netModulus_le_of_isSubGaussianProcess Q hGm hsg hη hnet
  have hm : ∫ ω', ⨆ t, |G ω' t - G ω' (τ (pr t))| ∂Q ≤ subGaussianConst.{u, v} * I := by
    refine integral_iSup_abs_le_of_lintegral_le (X := fun t ω' => G ω' t - G ω' (τ (pr t)))
      (fun t => (hGm t).sub (hGm _)) (by positivity) (hE.trans ?_)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    gcongr
  have h := measure_le_netModulus_le_of_isGaussianProcess hG (fun t => τ (pr t)) hσ hbdd hm hx
  have hsub : {ω' | subGaussianConst.{u, v} * I + x < ⨆ t, |G ω' t - G ω' (τ (pr t))|} ⊆
      {ω' | subGaussianConst.{u, v} * I + x ≤ ⨆ t, |G ω' t - G ω' (τ (pr t))|} :=
    fun ω' hω => by simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono hsub).trans h)

end GaussianDudley

/-! ### The Gaussian side of the coupling under Borell's inequality -/

section GaussianSide

variable {Ω Ω' S T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n p : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}

/-- **Strassen-form Gaussian approximation of suprema with Borell's inequality on the Gaussian
side** (the library's `SupremumCoupling.measureReal_shiftedSup_mem_le`, [CCK16], (10), p. 3639,
with the Gaussian discretization term of [CCK16], Step 2, pp. 3639–3640). Data and hypotheses
as in `SupremumCoupling.measureReal_shiftedSup_mem_le` (any independent data `ξ`, any index set `T`,
an empirical modulus `D` with `P(D > r₁) ≤ ρ₁`), with the Gaussian modulus
`D' = sup_t |G t − G (τ (pr t))|` handled by Borell's inequality: `T` countable, `G` a Gaussian
process with `Var(G t − G (τ (pr t))) ≤ σ²`, bounded increments along the net on every path,
and `E D' ≤ m`. Then for `x ≥ 0` and every `A ⊆ ℝ`,
`P(Z ∈ A) ≤ Q(Z̃ ∈ A^{2ε + r₁ + (m + x) + 2r + 2β⁻¹ log p}) + K(β, r)/6 · n^{-3/2} M + ρ₁`
`  + exp(−2x²/(π²σ²))`.
The mean bound `m` can come from Dudley's bound
(`measureReal_netModulus_gt_le_of_isGaussianProcess` combines both).

Non-vacuity: no full example is formalized; the Gaussian hypotheses are illustrated by
`eucGaussProc_netModulus_gt_le`, the empirical-process hypotheses by
`SupremumCoupling.radGauss_shiftedSup_mem_le`. -/
theorem measureReal_shiftedSup_mem_le_of_isGaussianProcess [Countable T] [NeZero p]
    {ξ : Fin n → Ω → S} {f : T → S → ℝ} {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hX : ∀ i, Measurable (netEvalVec P ξ f τ i)) {Y : Fin n → Ω → Fin p → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (netEvalVec P ξ f τ i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖netEvalVec P ξ f τ i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, netEvalVec P ξ f τ i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, netEvalVec P ξ f τ i ω j * netEvalVec P ξ f τ i ω k ∂P
      = ∫ ω, Y i ω j * Y i ω k ∂P)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|)) {m : ℝ}
    (hm : ∫ ω', ⨆ t, |G ω' t - G ω' (τ (pr t))| ∂Q ≤ m) {x : ℝ} (hx : 0 ≤ x)
    {D : Ω → ℝ}
    (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    {r₁ ρ₁ : ℝ} (hr₁ : 0 ≤ r₁) (hρ₁ : P.real {ω | r₁ < D ω} ≤ ρ₁)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (A : Set ℝ) :
    P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ∈ A}
      ≤ Q.real {ω' | shiftedSup c (G ω')
          ∈ cthickening (2 * ε + r₁ + (m + x) + (2 * r + 2 * (Real.log p / β))) A}
        + smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ ω, ‖netEvalVec P ξ f τ i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P)) + ρ₁
        + Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
  have := hG.isProbabilityMeasure
  have : Nonempty T := ⟨τ 0⟩
  have hGm' : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hG.aemeasurable (τ j)
  have hD' : ∀ ω' s, |G ω' s - G ω' (τ (pr s))| ≤ ⨆ s, |G ω' s - G ω' (τ (pr s))| :=
    fun ω' s => le_ciSup (hbdd ω') s
  have hm0 : 0 ≤ m := (integral_nonneg fun ω' => Real.iSup_nonneg fun _ => abs_nonneg _).trans hm
  have hρ₂ : Q.real {ω' | m + x < ⨆ s, |G ω' s - G ω' (τ (pr s))|} ≤
      Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
    have h := measure_le_netModulus_le_of_isGaussianProcess hG (fun t => τ (pr t)) hσ
      (ae_of_all _ hbdd) hm hx
    have hsub : {ω' | m + x < ⨆ s, |G ω' s - G ω' (τ (pr s))|} ⊆
        {ω' | m + x ≤ ⨆ s, |G ω' s - G ω' (τ (pr s))|} :=
      fun ω' hω => by simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono hsub).trans h)
  exact measureReal_shiftedSup_mem_le hc hX hY hind hX3 hY3 h1 h2 hGm' hGlaw hD hD' hr₁
    (by linarith) hρ₁ hρ₂ hβ hr A

end GaussianSide

/-! ### The empirical modulus: Bousquet's inequality -/

section EmpiricalModulus

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

/-- The **empirical discretization modulus** of a net: `sup_{h ∈ 𝓜} |𝔾ₙ h|` over the modulus
class `𝓜 = {(f t − f (τ (pr t)))/2}` (`SupremumCoupling.netModulusClass`), where
`𝔾ₙ h = n^{-1/2} ∑ᵢ (h(yᵢ) − μ h)` (`empProc`). Twice it dominates
`sup_t |𝔾ₙ f_t − 𝔾ₙ f_{τ (pr t)}|` (`abs_centeredEmpProc_sub_le_two_mul_empNetModulus`). -/
noncomputable def empNetModulus (μ : Measure S) (f : T → S → ℝ) (τ : Fin p → T)
    (pr : T → Fin p) (y : Fin n → S) : ℝ :=
  ⨆ h : netModulusClass f τ pr, |empProc μ (h : S → ℝ) y|

/-- `|𝔾ₙ h| ≤ √n ‖ℙₙ − μ‖_𝓗` for `h ∈ 𝓗`. -/
lemma ofReal_abs_empProc_le_mul_empiricalSup (hn : 0 < n) {𝓗 : Set (S → ℝ)} {h : S → ℝ}
    (hh : h ∈ 𝓗) (y : Fin n → S) :
    ENNReal.ofReal |empProc μ h y| ≤ ENNReal.ofReal (√(n : ℝ)) * empiricalSup μ 𝓗 n y := by
  have hle : ‖(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ x, h x ∂μ)‖ₑ ≤ empiricalSup μ 𝓗 n y :=
    le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓗) => ‖(n : ℝ)⁻¹ * ∑ i, (g (y i) - ∫ x, g x ∂μ)‖ₑ)
      h hh le_rfl
  have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hninv : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have heq : |empProc μ h y| = √(n : ℝ) * |(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ x, h x ∂μ)| := by
    unfold empProc
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hs), hninv,
      abs_of_pos (mul_pos (inv_pos.2 hs) (inv_pos.2 hs))]
    field_simp
  rw [heq, ENNReal.ofReal_mul hs.le, ← Real.eNorm_eq_ofReal_abs]
  gcongr

/-- `|𝔾ₙ h| ≤ 2 √n` on the modulus class of a class bounded by an envelope `F ≤ 1`. -/
lemma abs_empProc_le_of_mem_netModulusClass [IsProbabilityMeasure μ] {f : T → S → ℝ}
    {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) {τ : Fin p → T}
    {pr : T → Fin p} (hn : 0 < n) {h : S → ℝ} (hh : h ∈ netModulusClass f τ pr)
    (y : Fin n → S) : |empProc μ h y| ≤ 2 * √(n : ℝ) := by
  have hb1 : ∀ g ∈ netModulusClass f τ pr, ∀ x, |g x| ≤ 1 := fun g hg x =>
    (netModulusClass_envelope hfF g hg x).trans ((le_abs_self _).trans (hF1 x))
  have h1 : ENNReal.ofReal |empProc μ h y| ≤ ENNReal.ofReal (√(n : ℝ)) * 2 :=
    (ofReal_abs_empProc_le_mul_empiricalSup (μ := μ) hn hh y).trans
      (by gcongr; exact empiricalSup_le_two hb1 hn y)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

/-- **The increments of `𝔾ₙ` along a net are dominated by the empirical modulus**: on
`(Sⁿ, μⁿ)`, for a class with envelope `|f t| ≤ F ≤ 1`,
`|𝔾ₙ f_t − 𝔾ₙ f_{τ (pr t)}| ≤ 2 sup_{h ∈ 𝓜} |𝔾ₙ h|`. -/
lemma abs_centeredEmpProc_sub_le_two_mul_empNetModulus [IsProbabilityMeasure μ]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x)
    (hF1 : ∀ x, |F x| ≤ 1) {τ : Fin p → T} {pr : T → Fin p} (hn : 0 < n) (y : Fin n → S)
    (t : T) :
    |centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y -
        centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f (τ (pr t)) y| ≤
      2 * empNetModulus μ f τ pr y := by
  set s := τ (pr t)
  set h : S → ℝ := fun x => (f t x - f s x) / 2 with hdef
  have hfb : ∀ t' x, ‖f t' x‖ ≤ 1 := fun t' x => by
    rw [Real.norm_eq_abs]; exact (hfF t' x).trans ((le_abs_self _).trans (hF1 x))
  have hint : ∀ t', Integrable (f t') μ := fun t' =>
    Integrable.of_bound (hfm t').aestronglyMeasurable 1 (ae_of_all _ (hfb t'))
  have hinth : ∫ x, h x ∂μ = ((∫ x, f t x ∂μ) - ∫ x, f s x ∂μ) / 2 := by
    rw [hdef, integral_div, integral_sub (hint t) (hint s)]
  have hG : ∀ t', centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t' y =
      (√(n : ℝ))⁻¹ * ∑ i, (f t' (y i) - ∫ x, f t' x ∂μ) := by
    intro t'
    unfold centeredEmpProc
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_comp_eval (hfm t').aestronglyMeasurable]
  have hsum : ∑ i, (h (y i) - ∫ x, h x ∂μ) = (∑ i, (f t (y i) - ∫ x, f t x ∂μ) -
      ∑ i, (f s (y i) - ∫ x, f s x ∂μ)) / 2 := by
    rw [hinth, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hdef]
    ring
  have hid : centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y -
      centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y =
      2 * empProc μ h y := by
    rw [hG, hG]
    unfold empProc
    rw [hsum]
    ring
  have hmem : h ∈ netModulusClass f τ pr := ⟨t, rfl⟩
  have hbdd : BddAbove (range fun g : netModulusClass f τ pr => |empProc μ (g : S → ℝ) y|) :=
    ⟨2 * √(n : ℝ), by
      rintro _ ⟨g, rfl⟩
      exact abs_empProc_le_of_mem_netModulusClass hfF hF1 hn g.2 y⟩
  rw [hid, abs_mul, abs_two]
  gcongr
  exact le_ciSup hbdd (⟨h, hmem⟩ : netModulusClass f τ pr)

lemma measurable_empNetModulus [Countable T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {τ : Fin p → T} {pr : T → Fin p} :
    Measurable (empNetModulus (n := n) μ f τ pr) := by
  have : Countable (netModulusClass f τ pr) := (countable_range _).to_subtype
  exact Measurable.iSup fun g : netModulusClass f τ pr =>
    continuous_abs.measurable.comp (measurable_empProc (P := μ)
      (netModulusClass_measurable hfm g g.2) n)

/-- **Mean of the empirical modulus for VC-type classes** ([CCK14], Lemma 2.2, first display,
through `SupremumCoupling.lintegral_netModulus_le_of_isVCType`): under its hypotheses (`T` countable
and nonempty, envelope `|f t| ≤ F ≤ 1`, `‖F‖_{μ,2} > 0`, VC-type constants `A, v ≥ 0`,
`‖f t − f (τ (pr t))‖_{μ,2} ≤ δ ‖F‖_{μ,2}`, `0 < δ ≤ 1`, `n ≥ 1`),
`E sup_{h ∈ 𝓜} |𝔾ₙ h| ≤ vcModulusBound A v δ ‖F‖_{μ,2} n`.

Non-vacuity: the hypotheses are those of `measureReal_empNetModulus_gt_le_of_isVCType`, which
`empNetModulus_const_example` satisfies (with a trivial left side). -/
theorem integral_empNetModulus_le_of_isVCType [IsProbabilityMeasure μ] [Countable T]
    [Nonempty T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {τ : Fin p → T} {pr : T → Fin p} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    (hn : 0 < n) :
    ∫ y, empNetModulus μ f τ pr y ∂(Measure.pi fun _ : Fin n => μ) ≤
      vcModulusBound A v δ (eLpNorm F 2 μ).toReal n := by
  have : Nonempty (netModulusClass f τ pr) :=
    ⟨⟨_, ⟨Classical.arbitrary T, rfl⟩⟩⟩
  have h0 : 0 ≤ᵐ[Measure.pi fun _ : Fin n => μ] empNetModulus μ f τ pr :=
    ae_of_all _ fun y => Real.iSup_nonneg fun _ => abs_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae h0
    (measurable_empNetModulus hfm).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal
    (vcModulusBound_nonneg A v hδ.le ENNReal.toReal_nonneg n) ?_
  refine (lintegral_mono fun y => ?_).trans
    (lintegral_netModulus_le_of_isVCType hfm hFm hfF hF1 hF0 hA hv hVC hδ hδ1 hnet hn)
  exact ofReal_iSup_le fun g => ofReal_abs_empProc_le_mul_empiricalSup hn g.2 y

/-- `Var h ≤ (δ ‖F‖/2)²` on the modulus class, from `‖f t − f (τ (pr t))‖₂ ≤ δ ‖F‖₂`. -/
lemma variance_le_of_mem_netModulusClass [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) {τ : Fin p → T} {pr : T → Fin p}
    {δ : ℝ} (hδ : 0 < δ)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    {h : S → ℝ} (hh : h ∈ netModulusClass f τ pr) :
    variance h μ ≤ (δ / 2 * (eLpNorm F 2 μ).toReal) ^ 2 := by
  obtain ⟨t, rfl⟩ := hh
  have hAt := eLpNorm_ne_top_of_abs_le_one (μ := μ) hFm hF1
  have hhm : Measurable fun x => (f t x - f (τ (pr t)) x) / 2 :=
    ((hfm t).sub (hfm _)).div_const 2
  have hb : ∀ x, |(f t x - f (τ (pr t)) x) / 2| ≤ 1 := fun x =>
    (abs_half_sub_le hfF t _ x).trans ((le_abs_self _).trans (hF1 x))
  have hL2 : MemLp (fun x => (f t x - f (τ (pr t)) x) / 2) 2 μ :=
    MemLp.of_bound hhm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hnorm : eLpNorm (fun x => (f t x - f (τ (pr t)) x) / 2) 2 μ ≤
      ENNReal.ofReal (δ / 2 * (eLpNorm F 2 μ).toReal) := by
    have heq : (fun x => (f t x - f (τ (pr t)) x) / 2) =
        (1 / 2 : ℝ) • (f t - f (τ (pr t))) := by
      funext x
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq, eLpNorm_const_smul]
    calc ‖(1 / 2 : ℝ)‖ₑ * eLpNorm (f t - f (τ (pr t))) 2 μ ≤
          ‖(1 / 2 : ℝ)‖ₑ * (ENNReal.ofReal δ * eLpNorm F 2 μ) := by gcongr; exact hnet t
      _ = ENNReal.ofReal (δ / 2 * (eLpNorm F 2 μ).toReal) := by
          rw [Real.eNorm_eq_ofReal (by norm_num), ← mul_assoc,
            ← ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ δ / 2 by positivity), ENNReal.ofReal_toReal hAt]
          congr 2
          ring
  refine (variance_le_expectation_sq hhm.aestronglyMeasurable).trans ?_
  exact integral_sq_le_sq_of_eLpNorm_le μ hL2 (by positivity) hnorm

/-- `|h − μ h| ≤ 2` on the modulus class of a class with envelope `F ≤ 1`. -/
lemma abs_sub_integral_le_of_mem_netModulusClass [IsProbabilityMeasure μ] {f : T → S → ℝ}
    {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) {τ : Fin p → T}
    {pr : T → Fin p} {h : S → ℝ} (hh : h ∈ netModulusClass f τ pr) (x : S) :
    |h x - ∫ z, h z ∂μ| ≤ 2 := by
  have hb : ∀ z, |h z| ≤ 1 := fun z =>
    (netModulusClass_envelope hfF h hh z).trans ((le_abs_self _).trans (hF1 z))
  have hint : |∫ z, h z ∂μ| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := h) (C := 1)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
    simpa using this
  have := abs_sub (h x) (∫ z, h z ∂μ)
  linarith [hb x]

/-- The variance proxy `w = (δ ‖F‖/2)² + 4 n^{-1/2} B` of Bousquet's inequality for the
modulus class, `B = vcModulusBound A v δ ‖F‖_{μ,2} n`. -/
noncomputable def vcModulusVarProxy (A v δ a : ℝ) (n : ℕ) : ℝ :=
  (δ / 2 * a) ^ 2 + 2 * 2 * (√(n : ℝ))⁻¹ * vcModulusBound A v δ a n

/-- The deviation level `B + √(2 t w) + 2t/(3√n)` of Bousquet's inequality for the modulus
class (`B = vcModulusBound`, `w = vcModulusVarProxy`). -/
noncomputable def vcModulusDeviation (A v δ a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  vcModulusBound A v δ a n + (√(2 * t * vcModulusVarProxy A v δ a n) + 2 * t / (3 * √(n : ℝ)))

lemma vcModulusDeviation_nonneg (A v : ℝ) {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ vcModulusDeviation A v δ a n t := by
  unfold vcModulusDeviation
  have := vcModulusBound_nonneg A v hδ ha n
  positivity

/-- **Deviation inequality for the empirical modulus of a VC-type class** (in place of
[CCK16], Lemma 6.1, p. 3649, used in Step 3 of the proof of Theorem 2.1, p. 3640, and of
[CCK14], Theorem 5.1, p. 1590; here Bousquet's inequality in the form of van der Vaart and
Wellner (2023), (2.15.9), p. 368, proved in the library; compare the bounded-envelope Talagrand
inequality of [CCK16], Lemma 6.3, p. 3649): under the hypotheses of
`integral_empNetModulus_le_of_isVCType`, for every `t ≥ 0`,
`Pⁿ(sup_{h ∈ 𝓜} |𝔾ₙ h| > B + √(2 t w) + 2t/(3√n)) ≤ e^{−t}` (`vcModulusDeviation`), with
`B = vcModulusBound A v δ ‖F‖_{μ,2} n ≥ E sup_{h ∈ 𝓜} |𝔾ₙ h|` and
`w = (δ ‖F‖_{μ,2}/2)² + 4 n^{-1/2} B` (`vcModulusVarProxy`).

Relation to [CCK14], Theorem 5.1, and [CCK16], Lemma 6.1: those allow an unbounded envelope
`F ∈ L^q`, with a polynomial tail `t^{-q/2}`; here the envelope is bounded by `1` (by `b` in
`measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le`), and the tail is exponential. With
`t = log n` the probability is `1/n`, the `n^{-1}` term of [CCK16], Theorem 2.1 ([CCK14],
Theorem 2.1 and Corollary 2.2, have `(log n)/n`).

Non-vacuity: `empNetModulus_const_example` (consistency of the hypotheses only; its left side is
`0`). -/
theorem measureReal_empNetModulus_gt_le_of_isVCType [IsProbabilityMeasure μ] [Countable T]
    [Nonempty T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF1 : ∀ x, |F x| ≤ 1) (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {τ : Fin p → T} {pr : T → Fin p} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {y |
        vcModulusDeviation A v δ (eLpNorm F 2 μ).toReal n t < empNetModulus μ f τ pr y} ≤
      Real.exp (-t) := by
  set a := (eLpNorm F 2 μ).toReal with hadef
  set B := vcModulusBound A v δ a n with hBdef
  set w := vcModulusVarProxy A v δ a n with hwdef
  have hAt := eLpNorm_ne_top_of_abs_le_one (μ := μ) hFm hF1
  have ha : 0 < a := ENNReal.toReal_pos hF0 hAt
  have hB0 : 0 ≤ B := vcModulusBound_nonneg A v hδ.le ha.le n
  have hE := integral_empNetModulus_le_of_isVCType hfm hFm hfF hF1 hF0 hA hv hVC hδ hδ1 hnet hn
  have hw : 0 < w := by
    simp only [hwdef, vcModulusVarProxy]
    have : 0 < (δ / 2 * a) ^ 2 := by positivity
    have : 0 ≤ 2 * 2 * (√(n : ℝ))⁻¹ * B := by positivity
    linarith
  have hwn : (δ / 2 * a) ^ 2 + 2 * 2 * (√(n : ℝ))⁻¹ *
      ∫ y, (⨆ h : netModulusClass f τ pr, |empProc μ (h : S → ℝ) y|)
        ∂(Measure.pi fun _ : Fin n => μ) ≤ w := by
    simp only [hwdef, vcModulusVarProxy]
    gcongr
    exact hE
  have hbous := TalagrandForms.measure_iSup_abs_empProc_ge_le_exp_neg (P := μ) (n := n)
    (netModulusClass f τ pr) (countable_range _) (netModulusClass_measurable hfm) two_pos
    (fun h hh x => abs_sub_integral_le_of_mem_netModulusClass hfF hF1 hh x)
    (fun h hh => variance_le_of_mem_netModulusClass hfm hFm hfF hF1 hδ hnet hh) hn hw hwn ht
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _)
    (le_trans (measure_mono ?_) hbous)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  have hE' : ∫ y', empNetModulus μ f τ pr y' ∂(Measure.pi fun _ : Fin n => μ) ≤ B := hE
  unfold empNetModulus at hE' hy
  unfold vcModulusDeviation at hy
  show (∫ y', (⨆ h : netModulusClass f τ pr, |empProc μ (h : S → ℝ) y'|)
      ∂(Measure.pi fun _ : Fin n => μ)) + (√(2 * t * w) + 2 * t / (3 * √(n : ℝ))) ≤
    ⨆ h : netModulusClass f τ pr, |empProc μ (h : S → ℝ) y|
  linarith

end EmpiricalModulus

/-! ### Bounded envelopes by rescaling -/

section Rescaling

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Packing numbers of a rescaled class: `D(|c| ε, c 𝓕, L_r(Q)) ≤ D(ε, 𝓕, L_r(Q))` for
`c ≠ 0`. -/
lemma lpPackingNumber_image_const_mul_le {r : ℝ≥0∞} {Q : Measure 𝒳} {c : ℝ} (hc : c ≠ 0)
    (ε : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) :
    lpPackingNumber r Q (‖c‖ₑ * ε) ((fun g x => c * g x) '' 𝓕) ≤ lpPackingNumber r Q ε 𝓕 := by
  unfold lpPackingNumber
  refine iSup₂_le fun S hS => iSup_le fun hsep => ?_
  set S' := (fun (g : 𝒳 → ℝ) x => c⁻¹ * g x) '' S with hS'
  have hinj : Set.InjOn (fun (g : 𝒳 → ℝ) x => c⁻¹ * g x) S := fun g _ g' _ h => by
    funext x
    have := congrFun h x
    simpa [hc] using this
  have hsub : S' ⊆ 𝓕 := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨f, hf, rfl⟩ := hS hg
    convert hf using 1
    funext x
    field_simp
  have hc0 : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.2 hc
  have hct : ‖c‖ₑ ≠ ⊤ := eNorm_ne_top
  have hsep' : S'.Pairwise fun f g => ε < eLpNorm (f - g) r Q := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ hne
    have hne' : g ≠ g' := fun h => hne (h ▸ rfl)
    have h := hsep hg hg' hne'
    have heq : (fun x => c⁻¹ * g x) - (fun x => c⁻¹ * g' x) = c⁻¹ • (g - g') := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    show ε < eLpNorm ((fun x => c⁻¹ * g x) - (fun x => c⁻¹ * g' x)) r Q
    rw [heq, eLpNorm_const_smul, eNorm_inv hc]
    by_contra hle
    rw [not_lt] at hle
    have : eLpNorm (g - g') r Q ≤ ‖c‖ₑ * ε := by
      calc eLpNorm (g - g') r Q = ‖c‖ₑ * (‖c‖ₑ⁻¹ * eLpNorm (g - g') r Q) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
        _ ≤ ‖c‖ₑ * ε := by gcongr
    exact absurd h (not_lt.2 this)
  calc S.encard = S'.encard := hinj.encard_image.symm
    _ ≤ _ := le_iSup₂_of_le S' hsub
      (le_iSup (fun _ : S'.Pairwise (fun f g => ε < eLpNorm (f - g) r Q) => S'.encard) hsep')

/-- **VC-type classes are invariant under rescaling**: if `𝓕` is VC-type with envelope `F` and
constants `(A, v)`, then `c 𝓕` is VC-type with envelope `c F` and the same constants, `c ≠ 0`.

Non-vacuity: the singleton classes of `SupremumCoupling.exists_isVCType_singleton` satisfy the
hypothesis. -/
theorem _root_.EmpiricalProcess.SupremumCoupling.IsVCType.image_const_mul {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} {A v : ℝ} (h : IsVCType 𝓕 F A v) {c : ℝ} (hc : c ≠ 0) :
    IsVCType ((fun g x => c * g x) '' 𝓕) (fun x => c * F x) A v := by
  intro n y hy ε hε0 hε1
  have hnorm : ∀ Q : Measure 𝒳, eLpNorm (fun x => c * F x) 2 Q = ‖c‖ₑ * eLpNorm F 2 Q :=
    fun Q => by rw [show (fun x => c * F x) = c • F from rfl, eLpNorm_const_smul]
  have hy' : eLpNorm F 2 (empiricalMeasure y) ≠ 0 := by
    rw [hnorm] at hy
    exact right_ne_zero_of_mul hy
  have key : (((ε * (eLpNorm (fun x => c * F x) 2 (empiricalMeasure y)).toReal).toNNReal :
      ℝ≥0∞)) = ‖c‖ₑ * ((ε * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) := by
    change ENNReal.ofReal _ = ‖c‖ₑ * ENNReal.ofReal _
    rw [hnorm, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    ring
  rw [key]
  exact (ENat.toENNReal_le.2 (lpPackingNumber_image_const_mul_le hc _ 𝓕)).trans
    (h n y hy' ε hε0 hε1)

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

omit [MeasurableSpace 𝒳] in
/-- `empNetModulus` as a supremum over the index set. -/
lemma empNetModulus_eq_iSup (μ : Measure S) (f : T → S → ℝ) (τ : Fin p → T) (pr : T → Fin p)
    (y : Fin n → S) :
    empNetModulus μ f τ pr y =
      ⨆ t, |empProc μ (fun x => (f t x - f (τ (pr t)) x) / 2) y| :=
  iSup_range' (fun h : S → ℝ => |empProc μ h y|) _

omit [MeasurableSpace 𝒳] in
/-- `empNetModulus` is absolutely homogeneous in the class. -/
lemma empNetModulus_const_mul (μ : Measure S) (c : ℝ) (f : T → S → ℝ) (τ : Fin p → T)
    (pr : T → Fin p) (y : Fin n → S) :
    empNetModulus μ (fun t x => c * f t x) τ pr y = |c| * empNetModulus μ f τ pr y := by
  rw [empNetModulus_eq_iSup, empNetModulus_eq_iSup, Real.mul_iSup_of_nonneg (abs_nonneg c)]
  congr 1
  funext t
  rw [← abs_mul, ← empProc_const_mul]
  congr 2
  funext x
  ring

omit [MeasurableSpace 𝒳] [MeasurableSpace S] in
lemma centeredEmpProc_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : Fin n → Ω → S) (c : ℝ) (f : T → S → ℝ) (t : T) (ω : Ω) :
    centeredEmpProc P ξ (fun t x => c * f t x) t ω = c * centeredEmpProc P ξ f t ω := by
  unfold centeredEmpProc
  simp only [integral_const_mul, ← mul_sub, ← Finset.mul_sum]
  ring

omit [MeasurableSpace 𝒳] [MeasurableSpace S] in
lemma abs_inv_mul_le {b : ℝ} (hb : 0 < b) {F : S → ℝ} (hFb : ∀ x, |F x| ≤ b) (x : S) :
    |b⁻¹ * F x| ≤ 1 := by
  rw [abs_mul, abs_of_pos (inv_pos.2 hb), inv_mul_le_iff₀ hb, mul_one]
  exact hFb x

omit [MeasurableSpace 𝒳] [MeasurableSpace S] in
lemma abs_inv_mul_le_inv_mul {b : ℝ} (hb : 0 < b) {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (t : T) (x : S) : |b⁻¹ * f t x| ≤ b⁻¹ * F x := by
  rw [abs_mul, abs_of_pos (inv_pos.2 hb)]
  exact mul_le_mul_of_nonneg_left (hfF t x) (inv_pos.2 hb).le

omit [MeasurableSpace 𝒳] in
/-- `abs_centeredEmpProc_sub_le_two_mul_empNetModulus` for an envelope bounded by `b > 0`. -/
lemma abs_centeredEmpProc_sub_le_two_mul_empNetModulus_of_abs_le [IsProbabilityMeasure μ]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x)
    {b : ℝ} (hb : 0 < b) (hFb : ∀ x, |F x| ≤ b) {τ : Fin p → T} {pr : T → Fin p} (hn : 0 < n)
    (y : Fin n → S) (t : T) :
    |centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y -
        centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f (τ (pr t)) y| ≤
      2 * empNetModulus μ f τ pr y := by
  have h := abs_centeredEmpProc_sub_le_two_mul_empNetModulus (μ := μ)
    (f := fun t x => b⁻¹ * f t x) (F := fun x => b⁻¹ * F x) (τ := τ) (pr := pr)
    (fun t => (hfm t).const_mul _) (abs_inv_mul_le_inv_mul hb hfF) (abs_inv_mul_le hb hFb) hn
    y t
  rw [centeredEmpProc_const_mul, centeredEmpProc_const_mul, ← mul_sub, abs_mul,
    empNetModulus_const_mul, abs_of_pos (inv_pos.2 hb)] at h
  have h' : b⁻¹ * |centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f t y -
      centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f (τ (pr t)) y| ≤
      b⁻¹ * (2 * empNetModulus μ f τ pr y) := by linarith
  exact le_of_mul_le_mul_left h' (inv_pos.2 hb)

omit [MeasurableSpace 𝒳] in
/-- **Deviation inequality for the empirical modulus, bounded envelope** (the rescaled form of
`measureReal_empNetModulus_gt_le_of_isVCType`): under its hypotheses with `|F| ≤ 1` replaced
by `|F| ≤ b`, `b > 0`, for every `t ≥ 0`,
`Pⁿ(sup_{h ∈ 𝓜} |𝔾ₙ h| > b · vcModulusDeviation A v δ (‖F‖_{μ,2}/b) n t) ≤ e^{−t}`.
It follows from the case `b = 1` applied to `f/b`, `F/b` (VC-type constants are scale invariant,
`IsVCType.image_const_mul`). No separate example is given (for `b = 1` see
`empNetModulus_const_example`). -/
theorem measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le [IsProbabilityMeasure μ]
    [Countable T] [Nonempty T] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hfF : ∀ t x, |f t x| ≤ F x) {b : ℝ} (hb : 0 < b)
    (hFb : ∀ x, |F x| ≤ b) (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {τ : Fin p → T} {pr : T → Fin p} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {y |
        b * vcModulusDeviation A v δ ((eLpNorm F 2 μ).toReal / b) n t <
          empNetModulus μ f τ pr y} ≤ Real.exp (-t) := by
  have hb0 : b⁻¹ ≠ 0 := inv_ne_zero hb.ne'
  have hnorm : eLpNorm (fun x => b⁻¹ * F x) 2 μ = ‖b⁻¹‖ₑ * eLpNorm F 2 μ := by
    rw [show (fun x => b⁻¹ * F x) = b⁻¹ • F from rfl, eLpNorm_const_smul]
  have hF0' : eLpNorm (fun x => b⁻¹ * F x) 2 μ ≠ 0 := by
    rw [hnorm]
    exact mul_ne_zero (eNorm_ne_zero.2 hb0) hF0
  have hrange : range (fun t x => b⁻¹ * f t x) = (fun g x => b⁻¹ * g x) '' range f :=
    range_comp (fun (g : S → ℝ) x => b⁻¹ * g x) f
  have hVC' : IsVCType (range fun t x => b⁻¹ * f t x) (fun x => b⁻¹ * F x) A v := by
    rw [hrange]
    exact hVC.image_const_mul hb0
  have hnet' : ∀ t, eLpNorm ((fun x => b⁻¹ * f t x) - fun x => b⁻¹ * f (τ (pr t)) x) 2 μ ≤
      ENNReal.ofReal δ * eLpNorm (fun x => b⁻¹ * F x) 2 μ := by
    intro t
    have heq : ((fun x => b⁻¹ * f t x) - fun x => b⁻¹ * f (τ (pr t)) x) =
        b⁻¹ • (f t - f (τ (pr t))) := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, eLpNorm_const_smul, hnorm, mul_left_comm]
    gcongr
    exact hnet t
  have hval : (eLpNorm (fun x => b⁻¹ * F x) 2 μ).toReal = (eLpNorm F 2 μ).toReal / b := by
    rw [hnorm, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hb), div_eq_inv_mul]
  have h := measureReal_empNetModulus_gt_le_of_isVCType (μ := μ) (f := fun t x => b⁻¹ * f t x)
    (F := fun x => b⁻¹ * F x) (τ := τ) (pr := pr) (fun t => (hfm t).const_mul _)
    (hFm.const_mul _) (abs_inv_mul_le_inv_mul hb hfF) (abs_inv_mul_le hb hFb) hF0' hA hv hVC'
    hδ hδ1 hnet' hn ht
  rw [hval] at h
  refine le_trans (measureReal_mono fun y hy => ?_) h
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [empNetModulus_const_mul, abs_of_pos (inv_pos.2 hb)]
  rw [← lt_inv_mul_iff₀ hb] at hy
  exact hy

end Rescaling

/-! ### Couplings with concentration of both moduli -/

section Coupling

universe u v w

variable {S : Type w} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

/-- The entropy-integral bound `η (√(log (1 + K)) + √(c log (κ/η)) + 2 √c)` for an index set
with packing numbers `D(u) ≤ K (κ/u)^c` on `(0, κ]`
(`SupremumCoupling.coveringIntegral_le_of_packingNumber_le`). -/
noncomputable def polyPackingIntegralBound (K c κ η : ℝ) : ℝ :=
  η * (Real.sqrt (Real.log (1 + K)) + Real.sqrt (c * Real.log (κ / η)) + 2 * Real.sqrt c)

/-- The centered net evaluations of a class bounded by `b` are bounded by `2b` in sup norm. -/
lemma norm_netEvalVec_le_two_mul [IsProbabilityMeasure μ] {T : Type*} {f : T → S → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hfb : ∀ t x, |f t x| ≤ b) (τ : Fin p → T) (i : Fin n) (y : Fin n → S) :
    ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ≤ 2 * b := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have hint : ‖∫ y' : Fin n → S, f (τ j) (y' i) ∂(Measure.pi fun _ : Fin n => μ)‖ ≤ b := by
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => μ)
      (f := fun y' : Fin n → S => f (τ j) (y' i)) (C := b)
      (ae_of_all _ fun y' => by rw [Real.norm_eq_abs]; exact hfb _ _)
    simpa using this
  unfold netEvalVec
  rw [Real.norm_eq_abs] at hint ⊢
  have := abs_sub (f (τ j) (y i)) (∫ y' : Fin n → S, f (τ j) (y' i)
    ∂(Measure.pi fun _ : Fin n => μ))
  linarith [hfb (τ j) (y i)]

lemma polyPackingIntegralBound_nonneg (K c κ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ polyPackingIntegralBound K c κ η := by
  unfold polyPackingIntegralBound
  positivity

/-- **Gaussian approximation of the supremum of an empirical process indexed by a VC-type
class, Strassen form, with concentration of both discretization moduli** (the library's
analogue of [CCK14], Corollary 2.2, p. 1573, and of [CCK16], Theorem 2.1, p. 3636, in the
inequality form (10), p. 3639, with the probability terms of [CCK16], Steps 2–3,
pp. 3639–3640).

Setting as in `SupremumCoupling.measureReal_shiftedSup_mem_le_of_isVCType` (with the packing scale
of `T` called `κ`), except that the envelope is bounded by any `b > 0` (not only by `1`), and
`G` is a **Gaussian process** (and sub-Gaussian for the metric `d` of `T`, as a centered
Gaussian process is for its standard-deviation metric) with `Var(G t − G (τ (pr t))) ≤ σ²` and
increments along the net bounded on every path. Then for every `B ⊆ ℝ`, `β, r > 0`, `t, x ≥ 0`, with
`Z = sup_s (c s + 𝔾ₙ s)`, `Z̃ = sup_s (c s + G s)`,
`P(Z ∈ B) ≤ Q(Z̃ ∈ B^{2ε + r₁ + r₂ + 2r + 2β⁻¹ log p}) + K(β, r)/6 · n^{-3/2} M`
`  + e^{−t} + exp(−2x²/(π²σ²))`,
`r₁ = 2b (B₁ + √(2 t w) + 2t/(3√n))` (`2b · vcModulusDeviation` at `‖F‖_{μ,2}/b`),
`B₁ = vcModulusBound`, `w = vcModulusVarProxy`, and `r₂ = K₂ I + x`,
`I = polyPackingIntegralBound K' c' κ η`, `K₂ = subGaussianConst`.

For `G = G_P` (a version of the `μ`-Brownian bridge on `{f t}`) with `d` its standard-deviation
metric, `Var(G t − G (τ (pr t))) = Var_μ(f t − f (τ (pr t))) ≤ ‖f t − f (τ (pr t))‖²_{μ,2}`, so
one may take `σ = δ ‖F‖_{μ,2}`, and the `L²(μ)` net condition implies the net condition for `d`
with `η = δ ‖F‖_{μ,2}`.

Improvement over the Markov form: the probability terms `2B₁/r₁ + K₂ I/r₂` are replaced by
`e^{−t} + exp(−2x²/(π²σ²))`, at the price of the deviations `√(2tw) + 2t/(3√n)` and `x` in the
enlargement. With `t = log n` and `x = π σ √(log (1/γ)/2)` (`exp_neg_borell_eq`) the
probability terms are `1/n + γ`, the order of [CCK16], Theorem 2.1. The assignment is free:
[CCK16] take `n^{-1}` on the Gaussian side (Step 2) and `γ` on the empirical side (Step 3), which
here is `x = π σ √(log n / 2)` and `t = log (1/γ)`.

Relation to [CCK14] and [CCK16]: the empirical tail is Bousquet's inequality (van der Vaart and
Wellner (2023), (2.15.9), p. 368) for the bounded modulus class, in place of [CCK16],
Lemma 6.1, and [CCK14], Theorem 5.1 (for unbounded envelopes `F ∈ L^q` see
`SupremumCoupling.measureReal_shiftedSup_mem_le_of_isVCType_of_moment`); the Gaussian
tail is Borell's inequality with the Maurey–Pisier constant `2/π²` in place of `1/2`; the
comparison step is the library's third-order Lindeberg bound, so no `Kₙ`-optimized rate is
derived here (see `SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_stein`); the envelope is
bounded (`|F| ≤ b`); `T` is countable; the net is an input.

Non-vacuity: the Gaussian and empirical tail bounds are illustrated by
`eucGaussProc_netModulus_gt_le` (nontrivial) and `empNetModulus_const_example` (consistency
only); no full example of this theorem is formalized. -/
theorem measureReal_shiftedSup_mem_le_of_isVCType_of_isGaussianProcess {T : Type v}
    [PseudoEMetricSpace T] [Countable T] {Ω' : Type u} [MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {Q : Measure Ω'} [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) {b : ℝ} (hb : 0 < b) (hFb : ∀ x, |F x| ≤ b)
    (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i y => (netEvalVec (Measure.pi fun _ : Fin n => μ)
      (fun i y => y i) f τ i y, Y i y)) (Measure.pi fun _ : Fin n => μ))
    (hY3 : ∀ i, Integrable (fun y => ‖Y i y‖ ^ 3) (Measure.pi fun _ : Fin n => μ))
    (h1 : ∀ i j, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ))
    (h2 : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
        netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
          ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ))
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|))
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' κ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hηκ : (η : ℝ) ≤ κ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ κ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (κ / u) ^ c'))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (B : Set ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {y | shiftedSup c (fun s =>
        centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y) ∈ B} ≤
      Q.real {ω' | shiftedSup c (G ω')
          ∈ cthickening (2 * ε + 2 * (b * vcModulusDeviation A v δ ((eLpNorm F 2 μ).toReal / b) n t)
            + (subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x)
            + (2 * r + 2 * (Real.log p / β))) B}
        + smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ y, ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ 3
              ∂(Measure.pi fun _ : Fin n => μ)
            + ∫ y, ‖Y i y‖ ^ 3 ∂(Measure.pi fun _ : Fin n => μ)))
        + Real.exp (-t) + Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have : Nonempty T := ⟨τ 0⟩
  have := hG.isProbabilityMeasure
  have hfb : ∀ t x, |f t x| ≤ b := fun t x => (hfF t x).trans ((le_abs_self _).trans (hFb x))
  have hX : ∀ i, Measurable (netEvalVec Pn (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _)
  have hX3 : ∀ i, Integrable (fun y => ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ 3) Pn :=
    fun i => Integrable.of_bound ((hX i).norm.pow_const 3).aestronglyMeasurable
      ((2 * b) ^ 3)
      (ae_of_all _ fun y => by
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_netEvalVec_le_two_mul (μ := μ) hb.le hfb τ i y) 3)
  have hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q := fun t => hG.aemeasurable t
  have hGm' : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hGm (τ j)
  have hD : ∀ y s, |centeredEmpProc Pn (fun i y => y i) f s y -
      centeredEmpProc Pn (fun i y => y i) f (τ (pr s)) y| ≤ 2 * empNetModulus μ f τ pr y :=
    fun y s => abs_centeredEmpProc_sub_le_two_mul_empNetModulus_of_abs_le hfm hfF hb hFb hn y s
  have hD' : ∀ ω' s, |G ω' s - G ω' (τ (pr s))| ≤ ⨆ s, |G ω' s - G ω' (τ (pr s))| :=
    fun ω' s => le_ciSup (hbdd ω') s
  have hρ₁ : Pn.real {y | 2 * (b * vcModulusDeviation A v δ ((eLpNorm F 2 μ).toReal / b) n t) <
      2 * empNetModulus μ f τ pr y} ≤ Real.exp (-t) := by
    refine le_trans (measureReal_mono fun y hy => ?_)
      (measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le hfm hFm hfF hb hFb hF0 hA hv hVC
        hδ hδ1 hnet hn ht)
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith
  have hI0 : 0 ≤ polyPackingIntegralBound K' c' κ η :=
    polyPackingIntegralBound_nonneg K' c' κ η.coe_nonneg
  have hρ₂ := measureReal_netModulus_gt_le_of_isGaussianProcess hG hsg hη hnet' hσ
    (ae_of_all _ hbdd) hI0 (coveringIntegral_le_of_packingNumber_le hK' hc' hη hηκ hpack) hx
  have hr₁ : 0 ≤ 2 * (b * vcModulusDeviation A v δ ((eLpNorm F 2 μ).toReal / b) n t) :=
    mul_nonneg zero_le_two (mul_nonneg hb.le (vcModulusDeviation_nonneg A v hδ.le
      (div_nonneg ENNReal.toReal_nonneg hb.le) n ht))
  have hr₂ : 0 ≤ subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x := by
    positivity
  exact measureReal_shiftedSup_mem_le hc hX hY hind hX3 hY3 h1 h2 hGm' hGlaw hD hD' hr₁ hr₂
    hρ₁ hρ₂ hβ hr B

/-- **Gaussian coupling of the supremum for VC-type classes, with concentration of both
moduli** (the coupling form of `measureReal_shiftedSup_mem_le_of_isVCType_of_isGaussianProcess`;
cf. [CCK14], Corollary 2.2, and [CCK16], Theorem 2.1). Assume, in addition to its hypotheses,
Strassen's theorem on `ℝ` (`hS`, true by Strassen 1965, Theorem 11; see
`StrassenCoupling.StrassenTheorem`), a.e. measurability of `Z̃ = sup_s (c s + G s)`, and a
uniform random variable `U` on `(Sⁿ, μⁿ)` independent of `Z = sup_s (c s + 𝔾ₙ s)` (the
richness assumption of [CCK14], Lemma 4.1). Then there is a measurable `W` with the law of `Z̃`
and `P(|Z − W| > 2ε + r₁ + r₂ + 2r + 2β⁻¹ log p) ≤ K(β, r)/6 · n^{-3/2} M + e^{−t}`
`+ exp(−2x²/(π²σ²))`, with `r₁, r₂` as there. No full example is formalized. -/
theorem exists_shiftedSup_coupled_of_isVCType_of_isGaussianProcess (hS : StrassenTheorem ℝ)
    {T : Type v} [PseudoEMetricSpace T] [Countable T] {Ω' : Type u} [MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {Q : Measure Ω'} [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) {b : ℝ} (hb : 0 < b) (hFb : ∀ x, |F x| ≤ b)
    (hF0 : eLpNorm F 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal δ * eLpNorm F 2 μ)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i y => (netEvalVec (Measure.pi fun _ : Fin n => μ)
      (fun i y => y i) f τ i y, Y i y)) (Measure.pi fun _ : Fin n => μ))
    (hY3 : ∀ i, Integrable (fun y => ‖Y i y‖ ^ 3) (Measure.pi fun _ : Fin n => μ))
    (h1 : ∀ i j, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ))
    (h2 : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
        netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
          ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ))
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|))
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' κ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hηκ : (η : ℝ) ≤ κ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ κ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (κ / u) ^ c'))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : (Fin n → S) → unitInterval} (hU : Measurable U)
    (hUlaw : (Measure.pi fun _ : Fin n => μ).map U = volume)
    (hZU : IndepFun (fun y => shiftedSup c (fun s =>
      centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y)) U
        (Measure.pi fun _ : Fin n => μ)) :
    ∃ W : (Fin n → S) → ℝ, Measurable W ∧
      (Measure.pi fun _ : Fin n => μ).map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      (Measure.pi fun _ : Fin n => μ).real {y |
          2 * ε + 2 * (b * vcModulusDeviation A v δ ((eLpNorm F 2 μ).toReal / b) n t)
            + (subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x)
            + (2 * r + 2 * (Real.log p / β))
          < |shiftedSup c (fun s => centeredEmpProc (Measure.pi fun _ : Fin n => μ)
              (fun i y => y i) f s y) - W y|}
        ≤ smoothCost β r / 6 * ((√(n : ℝ))⁻¹ ^ 3
          * ∑ i, (∫ y, ‖netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y‖ ^ 3
              ∂(Measure.pi fun _ : Fin n => μ)
            + ∫ y, ‖Y i y‖ ^ 3 ∂(Measure.pi fun _ : Fin n => μ)))
        + Real.exp (-t) + Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
  set Pn := Measure.pi fun _ : Fin n => μ
  have : Nonempty T := ⟨τ 0⟩
  have := hG.isProbabilityMeasure
  have hfb : ∀ t x, |f t x| ≤ b := fun t x => (hfF t x).trans ((le_abs_self _).trans (hFb x))
  have hX : ∀ i, Measurable (netEvalVec Pn (fun i y => y i) f τ i) :=
    measurable_netEvalVec (fun i => measurable_pi_apply i) (fun j => hfm _)
  have hX3 : ∀ i, Integrable (fun y => ‖netEvalVec Pn (fun i y => y i) f τ i y‖ ^ 3) Pn :=
    fun i => Integrable.of_bound ((hX i).norm.pow_const 3).aestronglyMeasurable
      ((2 * b) ^ 3)
      (ae_of_all _ fun y => by
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_netEvalVec_le_two_mul (μ := μ) hb.le hfb τ i y) 3)
  have hGm : ∀ t, AEMeasurable (fun ω' => G ω' t) Q := fun t => hG.aemeasurable t
  have hGm' : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hGm (τ j)
  have hD : ∀ y s, |centeredEmpProc Pn (fun i y => y i) f s y -
      centeredEmpProc Pn (fun i y => y i) f (τ (pr s)) y| ≤ 2 * empNetModulus μ f τ pr y :=
    fun y s => abs_centeredEmpProc_sub_le_two_mul_empNetModulus_of_abs_le hfm hfF hb hFb hn y s
  have hD' : ∀ ω' s, |G ω' s - G ω' (τ (pr s))| ≤ ⨆ s, |G ω' s - G ω' (τ (pr s))| :=
    fun ω' s => le_ciSup (hbdd ω') s
  have hρ₁ : Pn.real {y | 2 * (b * vcModulusDeviation A v δ ((eLpNorm F 2 μ).toReal / b) n t) <
      2 * empNetModulus μ f τ pr y} ≤ Real.exp (-t) := by
    refine le_trans (measureReal_mono fun y hy => ?_)
      (measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le hfm hFm hfF hb hFb hF0 hA hv hVC
        hδ hδ1 hnet hn ht)
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith
  have hI0 : 0 ≤ polyPackingIntegralBound K' c' κ η :=
    polyPackingIntegralBound_nonneg K' c' κ η.coe_nonneg
  have hρ₂ := measureReal_netModulus_gt_le_of_isGaussianProcess hG hsg hη hnet' hσ
    (ae_of_all _ hbdd) hI0 (coveringIntegral_le_of_packingNumber_le hK' hc' hη hηκ hpack) hx
  have hr₁ : 0 ≤ 2 * (b * vcModulusDeviation A v δ ((eLpNorm F 2 μ).toReal / b) n t) :=
    mul_nonneg zero_le_two (mul_nonneg hb.le (vcModulusDeviation_nonneg A v hδ.le
      (div_nonneg ENNReal.toReal_nonneg hb.le) n ht))
  have hr₂ : 0 ≤ subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x := by
    positivity
  have hZ : Measurable (fun y => shiftedSup c (fun s =>
      centeredEmpProc Pn (fun i y => y i) f s y)) := by
    unfold shiftedSup centeredEmpProc
    refine Measurable.iSup fun s => measurable_const.add (measurable_const.mul ?_)
    exact Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((hfm s).comp (measurable_pi_apply i)).sub (measurable_const (a := ∫ y, f s (y i) ∂Pn))
  exact exists_shiftedSup_coupled_of_uniform hS hc hX hY hind hX3 hY3 h1 h2 hGm' hGlaw hD hD'
    hr₁ hr₂ hρ₁ hρ₂ hβ hr hZ hZ' hU hUlaw hZU

end Coupling

/-! ### Non-vacuity -/

section Examples

/-- The process `G ω b = 1_{b = true} ω` on `(ℝ, N(0, 1))`, indexed by `Bool`, is Gaussian. -/
lemma isGaussianProcess_boolMul :
    IsGaussianProcess (fun (b : Bool) (ω : ℝ) => (if b then (1 : ℝ) else 0) * ω)
      (gaussianReal 0 1) :=
  (BorellTIS.isGaussianProcess_const_id.comp_right fun _ : Bool => (0 : ℕ)).smul
    fun b => if b then (1 : ℝ) else 0

/-- **Non-vacuity of `measure_le_netModulus_le_of_isGaussianProcess`**: for the process
`G ω b = 1_{b = true} ω` on `(ℝ, N(0, 1))` and the one-point net `{false}`, the modulus is
`D' = |ω|`, every hypothesis holds with `σ = 1`, and the conclusion is the nontrivial Gaussian
tail bound `P(|ω| ≥ m + u) ≤ exp(−2u²/π²)` for every `m ≥ E|ω|` and `u ≥ 0`. -/
theorem gaussianReal_abs_tail_le {m u : ℝ} (hm : ∫ ω, |ω| ∂gaussianReal 0 1 ≤ m)
    (hu : 0 ≤ u) :
    gaussianReal 0 1 {ω | m + u ≤ |ω|} ≤
      ENNReal.ofReal (Real.exp (-(2 * u ^ 2 / (π ^ 2 * 1 ^ 2)))) := by
  have hsup : ∀ ω : ℝ, (⨆ b : Bool, |(if b then (1 : ℝ) else 0) * ω -
      (if false then (1 : ℝ) else 0) * ω|) = |ω| := fun ω => by
    refine le_antisymm (ciSup_le fun b => ?_) ?_
    · cases b <;> simp
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove true ?_
      simp
  have hvar : ∀ b : Bool, Var[fun ω : ℝ => (if b then (1 : ℝ) else 0) * ω -
      (if false then (1 : ℝ) else 0) * ω; gaussianReal 0 1] ≤ 1 ^ 2 := by
    intro b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, sub_self, one_pow]
      exact (variance_zero (gaussianReal 0 1)).le.trans zero_le_one
    · simp [variance_fun_id_gaussianReal]
  have h := measure_le_netModulus_le_of_isGaussianProcess
    (G := fun ω (b : Bool) => (if b then (1 : ℝ) else 0) * ω) isGaussianProcess_boolMul
    (fun _ => false) hvar (ae_of_all _ fun ω => (Set.finite_range _).bddAbove)
    (m := m) (by simp only [hsup]; exact hm) hu
  simpa only [hsup] using h

/-- The standard Gaussian vector `g ~ N(0, Iₙ)` has a Gaussian law. -/
lemma hasGaussianLaw_id_stdGaussianPi (n : ℕ) :
    HasGaussianLaw (fun g : Fin n → ℝ => g) (BernoulliProcess.stdGaussianPi n) :=
  iIndepFun.hasGaussianLaw (P := BernoulliProcess.stdGaussianPi n)
    (X := fun (i : Fin n) (g : Fin n → ℝ) => g i)
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, by
      rw [show BernoulliProcess.stdGaussianPi n = Measure.pi fun _ => gaussianReal 0 1 from rfl,
        (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq]
      infer_instance⟩)
    (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id)

/-- The canonical Gaussian process `G_u = ∑ᵢ uᵢ gᵢ` indexed by a set of Euclidean vectors is a
Gaussian process. -/
lemma isGaussianProcess_eucGaussProc {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsGaussianProcess (BernoulliProcess.eucGaussProc A)
      (BernoulliProcess.stdGaussianPi n) where
  hasGaussianLaw I := by
    have h := (hasGaussianLaw_id_stdGaussianPi n).map (ContinuousLinearMap.pi fun u : I =>
      ∑ i, ((u : A) : EuclideanSpace ℝ (Fin n)) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
    convert h using 1
    funext g
    funext u
    simp [BernoulliProcess.eucGaussProc, Finset.restrict]

/-- `Var(G_s − G_t) = ‖s − t‖²` for the canonical Gaussian process. -/
lemma variance_eucGaussProc_sub {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (s t : A) :
    Var[fun g => BernoulliProcess.eucGaussProc A s g -
      BernoulliProcess.eucGaussProc A t g; BernoulliProcess.stdGaussianPi n] =
      dist s t ^ 2 := by
  set c : Fin n → ℝ := fun i => (s : EuclideanSpace ℝ (Fin n)) i -
    (t : EuclideanSpace ℝ (Fin n)) i with hc
  have hfun : (fun g => BernoulliProcess.eucGaussProc A s g -
      BernoulliProcess.eucGaussProc A t g) =
      ∑ i, fun g : Fin n → ℝ => c i * g i := by
    funext g
    simp only [BernoulliProcess.eucGaussProc, Finset.sum_apply, hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum := variance_sum_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (X := fun i (x : ℝ) => c i * x) fun i => (memLp_id_gaussianReal 2).const_mul (c i)
  rw [hfun, show BernoulliProcess.stdGaussianPi n = Measure.pi fun _ => gaussianReal 0 1 from rfl,
    hsum]
  have hv : ∀ i, Var[fun x : ℝ => c i * x; gaussianReal 0 1] = c i ^ 2 := fun i => by
    rw [variance_const_mul, variance_fun_id_gaussianReal]
    simp
  simp only [hv]
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
    sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [hc, Real.dist_eq, sq_abs]

/-- **Non-vacuity of `measureReal_netModulus_gt_le_of_isGaussianProcess`**: the canonical
Gaussian process `G_a = ∑ᵢ aᵢ gᵢ`, `g ~ N(0, Iₙ)`, on a finite set `A ⊆ ℝⁿ` with a one-point
net `{a₀}`, `‖a − a₀‖ ≤ η` on `A`, satisfies every hypothesis with `σ = η`, giving
`P(sup_{a ∈ A} |G_a − G_{a₀}| > K η √(log (1 + |A|)) + x) ≤ exp(−2x²/(π²η²))`. -/
theorem eucGaussProc_netModulus_gt_le {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) [Fintype A]
    (a₀ : A) {η : ℝ≥0} (hη : 0 < η) (h : ∀ a : A, edist a a₀ ≤ η) {x : ℝ} (hx : 0 ≤ x) :
    (BernoulliProcess.stdGaussianPi n).real {g | subGaussianConst.{0, 0} *
        ((η : ℝ) * Real.sqrt (Real.log (1 + Fintype.card A))) + x <
        ⨆ a : A, |BernoulliProcess.eucGaussProc A a g -
          BernoulliProcess.eucGaussProc A a₀ g|} ≤
      Real.exp (-(2 * x ^ 2 / (π ^ 2 * (η : ℝ) ^ 2))) := by
  have : Nonempty A := ⟨a₀⟩
  have hpack : ∀ u : ℝ, 0 < u → u ≤ η →
      (packingNumber u.toNNReal (univ : Set A) : ℝ≥0∞) ≤
        ENNReal.ofReal ((Fintype.card A : ℝ) * ((η : ℝ) / u) ^ (0 : ℝ)) := by
    intro u _ _
    rw [Real.rpow_zero, mul_one, ENNReal.ofReal_natCast]
    have h1 := packingNumber_le_encard_self (ε := u.toNNReal) (univ : Set A)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h1
    exact_mod_cast h1
  have hI := coveringIntegral_le_of_packingNumber_le (T := A) (Nat.cast_nonneg _) le_rfl hη
    le_rfl hpack
  have hI0 : 0 ≤ (η : ℝ) * (Real.sqrt (Real.log (1 + (Fintype.card A : ℝ))) +
      Real.sqrt (0 * Real.log ((η : ℝ) / η)) + 2 * Real.sqrt 0) := by positivity
  have hvar : ∀ a : A, Var[fun g => BernoulliProcess.eucGaussProc A a g -
      BernoulliProcess.eucGaussProc A a₀ g; BernoulliProcess.stdGaussianPi n] ≤ (η : ℝ) ^ 2 :=
    fun a => by
      rw [variance_eucGaussProc_sub]
      have hd : dist a a₀ ≤ η := by
        have := h a
        rw [edist_dist] at this
        exact (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 this |>.trans (by simp)
      exact pow_le_pow_left₀ dist_nonneg hd 2
  have key := measureReal_netModulus_gt_le_of_isGaussianProcess
    (G := fun g (a : A) => BernoulliProcess.eucGaussProc A a g)
    (isGaussianProcess_eucGaussProc A) (BernoulliProcess.isSubGaussianProcess_eucGaussProc A)
    (τ := fun _ : Fin 1 => a₀) (pr := fun _ => 0) hη h hvar
    (ae_of_all _ fun g => (Set.finite_range _).bddAbove) hI0 hI hx
  simpa using key

/-- **Non-vacuity of the empirical deviation inequality**
(`measureReal_empNetModulus_gt_le_of_isVCType`): on any probability space `(S, μ)`, the class
`{1}` indexed by `T = Unit`, with envelope `F = 1`, the one-point net and `δ = 1`, satisfies
every hypothesis, for VC constants from `SupremumCoupling.exists_isVCType_singleton`. The modulus
class is `{0}`, so the left side is `0`: the example only shows that the hypotheses are
consistent. No example with a nontrivial left side is given. -/
theorem empNetModulus_const_example {S : Type} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ A v : ℝ, 0 < A ∧ 0 < v ∧
      (Measure.pi fun _ : Fin n => μ).real {y |
        vcModulusDeviation A v 1 (eLpNorm (fun _ : S => (1 : ℝ)) 2 μ).toReal n t <
          empNetModulus μ (fun (_ : Unit) (_ : S) => (1 : ℝ)) (fun _ : Fin 1 => ())
            (fun _ => 0) y} ≤ Real.exp (-t) := by
  obtain ⟨A, v, hA, hv, h⟩ := exists_isVCType_singleton
  have hVC : IsVCType (range fun (_ : Unit) (_ : S) => (1 : ℝ)) (fun _ : S => (1 : ℝ)) A v := by
    rw [range_const]
    exact h (fun _ : S => (1 : ℝ)) measurable_const fun _ => zero_le_one
  have hP : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hF0 : eLpNorm (fun _ : S => (1 : ℝ)) 2 μ ≠ 0 := by
    rw [eLpNorm_const _ two_ne_zero hP]
    simp
  have hfF : ∀ (t : Unit) (x : S), |(fun (_ : Unit) (_ : S) => (1 : ℝ)) t x| ≤
      (fun _ : S => (1 : ℝ)) x := by simp
  have hF1 : ∀ x : S, |(fun _ : S => (1 : ℝ)) x| ≤ 1 := by simp
  have hnet : ∀ t : Unit, eLpNorm ((fun (_ : Unit) (_ : S) => (1 : ℝ)) t -
      (fun (_ : Unit) (_ : S) => (1 : ℝ)) ((fun _ : Fin 1 => ()) ((fun _ => 0) t))) 2 μ ≤
      ENNReal.ofReal 1 * eLpNorm (fun _ : S => (1 : ℝ)) 2 μ := by
    intro t
    simp
  exact ⟨A, v, hA, hv, measureReal_empNetModulus_gt_le_of_isVCType (fun _ => measurable_const)
    measurable_const hfF hF1 hF0 hA.le hv.le hVC one_pos le_rfl hnet hn ht⟩

end Examples

end SupremumCoupling
end EmpiricalProcess
