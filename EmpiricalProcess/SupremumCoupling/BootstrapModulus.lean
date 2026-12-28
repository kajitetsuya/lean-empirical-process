/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.Bootstrap
import EmpiricalProcess.Probability.BorellTISSharp
import EmpiricalProcess.Probability.Nazarov

/-!
# Anti-concentration for suprema of Gaussian processes and the multiplier modulus given the data

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.

Locators: [CCK16], Lemma 2.2, p. 3638, and its proof, p. 3647 (through Lemma 4.3, p. 3646);
Theorem 2.2, p. 3637; proof of Theorem 2.2, (19)–(21) and Steps 2–4, pp. 3642–3643.

## Main results

1. **Anti-concentration for suprema of Gaussian processes** ([CCK16], Lemma 2.2):
   `measureReal_shiftedSup_Ioc_le` and `measureReal_abs_shiftedSup_sub_le`. For a Gaussian
   process `G` (any mean) on a countable index set, a shift `c`, a net `τ : Fin p → T` with
   projection `pr`, `|c t − c (τ (pr t))| ≤ ε`, `Var G(τ j) ≥ σ² > 0` on the net,
   `Var(G t − G (τ (pr t))) ≤ δ²`, `E sup_t |G t − G (τ (pr t))| ≤ φ` and `r ≥ 0`,
   `P(s < Z̃ ≤ s + d) ≤ (d + ε + φ + rδ)/σ · (√(2 log p) + 2) + e^{−r²/2}` and
   `P(|Z̃ − x| ≤ ε') ≤ (2ε' + ε + φ + rδ)/σ · (√(2 log p) + 2) + e^{−r²/2}`,
   `Z̃ = sup_t (c t + G t)`. The finite-dimensional input is the library's Nazarov inequality
   (`Nazarov.measureReal_rect_sub_le`, the role of [CCK16], Lemma 4.3), the tail of the modulus is
   the sharp Borell–TIS inequality (`BorellTISSharp.measure_le_iSup_abs_sub_le_sharp`).
2. **The multiplier modulus given the data** ([CCK16], (21) and Step 2 of the proof of
   Theorem 2.2): `measureReal_multiplierModulus_gt_le` (polynomial packing numbers of the class
   in `L₂(ℙₙ)`) and `measureReal_multiplierModulus_gt_le_of_isVCType` (VC-type classes). Given the
   data `y`, the multiplier process `𝔾ₙᵉ f_t = ⟨vₜ, e⟩` is the canonical Gaussian process of the
   centered sample vectors `vₜ` (`multiplierVec`), whose distance is at most the `L₂(ℙₙ)`
   distance (`edist_multiplierVec_le`). If `‖f_t − f_{τ (pr t)}‖_{ℙₙ,2} ≤ η ≤ σ` and
   `D(u, 𝓕, L₂(ℙₙ)) ≤ K (σ/u)^c` on `(0, σ]`, then with
   `I = η (√(log (1 + K)) + √(c log (σ/η)) + 2√c)`,
   `P_e(sup_t |𝔾ₙᵉ f_t − 𝔾ₙᵉ f_{τ (pr t)}| > K₀ I + x) ≤ exp(−x²/(2η²))`, `K₀ = subGaussianConst`
   (Dudley's bound followed by Borell–TIS, given the data). For a VC-type class with envelope `F`,
   `σ = ‖F‖_{ℙₙ,2}`, `K = A^v`, `c = v`.
3. **The Gaussian multiplier bootstrap in Kolmogorov distance, given the data, with every
   probability term explicit up to the library's universal constants `K₀`, `C`**
   (`abs_measureReal_multiplierSup_sub_le_explicit`): item 1 supplies
   the anti-concentration term `η` of `SupremumCoupling.abs_measureReal_multiplierSup_sub_le`, item
   2 the multiplier modulus `ρ₁`, and the sharp Borell–TIS inequality the Gaussian modulus `ρ₂`.
4. **Non-vacuity**: `gaussianReal_Ioc_le_example` (item 1 for one standard normal variable),
   `multiplierModulus_pair_example` (item 2 for the class `{0, id}` and arbitrary data) and
   `multiplierSup_coord_example` (item 3 for coordinate projections).

## Deviations from [CCK16] (the library's own)

* **Lemma 2.2.** A countable index set and sample paths whose increments along the net are a.s.
  bounded, in place of a tight Gaussian random element of `ℓ^∞(T)`; any net `τ` with
  `Var(G t − G (τ (pr t))) ≤ δ²` in place of a minimal `δ`-net for [CCK16]'s metric
  `d(s, t) = (E[(X t − X s)²])^{1/2}` (an `L₂` metric, which for a non-centered process is at
  least the standard-deviation metric used here); `φ` bounds the mean of the modulus along the
  net `sup_t |X t − X (τ (pr t))|`, which is at most [CCK16]'s `φ(δ)` when `τ` is a `δ`-net for
  that `d` (for instance a minimal one, `p = N(T, d, δ)`); the variance lower bound is needed
  only on the net. The bound is sharper than the printed one: the discretization moves
  the supremum to one side only (`M ≤ Z̃ ≤ M + ε + ζ` for the net maximum `M` and the modulus
  `ζ`), so the closed-interval form has `2ε' + φ + rδ` where [CCK16] has `2(ε' + φ + rδ)`. A
  separate shift `c` is allowed (a mean of `G` is allowed as well), with its oscillation `ε`
  along the net; for `c = 0` the printed form follows.
* **Modulus given the data.** The library's net is an input, with radius measured in `L₂(ℙₙ)`
  (data-dependent; [CCK16] pass from `e_P` to `e_{ℙₙ}` on the event (16)–(18), not formalized
  here). The process is not split into `I + II` as in [CCK16]: centring is a contraction of
  `ℝⁿ`, so the canonical-process metric is at most the `L₂(ℙₙ)` metric. The deviation term is
  `exp(−x²/(2η²))` (sharp Borell–TIS). [CCK16] take deviation `σₙ√(2 log n)` with probability
  `2n⁻¹`; at `x = η√(2 log n)` the sharp Borell–TIS bound here gives `n⁻¹`.
* **Notation.** The `η` of [CCK16] (the bias/net parameter of the discretization) is `ε` here;
  here `η` denotes the `L₂(ℙₙ)` radius of the net, or, in `SupremumCoupling`, the anti-concentration
  term.
* **Conditioning.** As in `SupremumCoupling`, probabilities given the data are computed under
  `gaussPi (Fin n)` with the data fixed.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  GaussianComparisonMax SupremumGaussianApprox SupremumCoupling
open scoped ENNReal NNReal Matrix

universe u w

/-! ### Anti-concentration for suprema of Gaussian processes -/

section AntiConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {T : Type*} {p : ℕ}

/-- The net marginal `(G (τ j))ⱼ` of a Gaussian process is a Gaussian vector. -/
lemma hasGaussianLaw_netEval {G : Ω → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (τ : Fin p → T) : HasGaussianLaw (fun ω j => G ω (τ j)) Q := by
  classical
  let L : (↥(Finset.univ : Finset (Fin p)) → ℝ) →L[ℝ] (Fin p → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ⟨j, Finset.mem_univ j⟩
  convert ((hG.comp_right τ).hasGaussianLaw Finset.univ).map L using 1
  funext ω j
  rfl

/-- **Nazarov's inequality for a shifted net maximum** (the role of [CCK16], Lemma 4.3, p. 3646):
if `Var G(τ j) ≥ σ² > 0` for every `j`, then for every `s` and `a ≥ 0`,
`P(s < maxⱼ (c + G)(τ j) ≤ s + a) ≤ (a/σ)(√(2 log p) + 2)`. Non-vacuity: through
`gaussianReal_Ioc_le_example`. -/
theorem measureReal_shiftedNetMax_Ioc_le {G : Ω → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) [NeZero p] (c : T → ℝ) (τ : Fin p → T)
    {σ : ℝ} (hσ : 0 < σ) (hvar : ∀ j, σ ^ 2 ≤ Var[fun ω => G ω (τ j); Q]) (s : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    Q.real {ω | s < shiftedNetMax c (G ω) τ ∧ shiftedNetMax c (G ω) τ ≤ s + a}
      ≤ a / σ * (√(2 * Real.log p) + 2) := by
  have := hG.isProbabilityMeasure
  have hGL := hasGaussianLaw_netEval hG τ
  set V : Ω → Fin p → ℝ := fun ω j => G ω (τ j) with hV
  set μ := Q.map V with hμ
  have : IsGaussian μ := hGL.isGaussian_map
  have hVm : AEMeasurable V Q := hGL.aemeasurable
  set y : Fin p → ℝ := fun j => s - c (τ j) with hy
  have hvar' : ∀ j, σ ^ 2 ≤ Var[fun x => x j; μ] := fun j => by
    rw [hμ, variance_map (measurable_pi_apply j).aemeasurable hVm]
    exact hvar j
  have hN := Nazarov.measureReal_rect_sub_le μ (pow_pos hσ 2) hvar' y ha
  rw [Real.sqrt_sq hσ.le] at hN
  have hmA : MeasurableSet {x : Fin p → ℝ | ∀ j, x j ≤ y j + a} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
  have hmB : MeasurableSet {x : Fin p → ℝ | ∀ j, x j ≤ y j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
  have hBA : {x : Fin p → ℝ | ∀ j, x j ≤ y j} ⊆ {x | ∀ j, x j ≤ y j + a} :=
    fun x hx j => (hx j).trans (by linarith)
  have hsub : {ω | s < shiftedNetMax c (G ω) τ ∧ shiftedNetMax c (G ω) τ ≤ s + a}
      ⊆ V ⁻¹' ({x | ∀ j, x j ≤ y j + a} \ {x | ∀ j, x j ≤ y j}) := by
    rintro ω ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun h => ?_⟩
    · have := (shiftedNetMax_le_iff c (G ω) τ (s + a)).1 h2 j
      simp only [hV, hy]; linarith
    · apply (not_le.2 h1)
      refine (shiftedNetMax_le_iff c (G ω) τ s).2 fun j => ?_
      exact h j
  calc Q.real _ ≤ Q.real (V ⁻¹' ({x | ∀ j, x j ≤ y j + a} \ {x | ∀ j, x j ≤ y j})) :=
        measureReal_mono hsub
    _ = μ.real ({x | ∀ j, x j ≤ y j + a} \ {x | ∀ j, x j ≤ y j}) :=
        (map_measureReal_apply_of_aemeasurable hVm (hmA.diff hmB)).symm
    _ = μ.real {x | ∀ j, x j ≤ y j + a} - μ.real {x | ∀ j, x j ≤ y j} :=
        measureReal_sdiff hBA hmB (measure_ne_top _ _)
    _ ≤ _ := hN

/-- **Sharp Borell–TIS bound for the modulus of a Gaussian process along a net**: if
`Var(G t − G (τ (pr t))) ≤ δ²` with `δ > 0`, the increments along the net are a.s. bounded and
`E sup_t |G t − G (τ (pr t))| ≤ φ`, then `P(sup_t |G t − G (τ (pr t))| > φ + rδ) ≤ e^{−r²/2}`
for `r ≥ 0` ([CCK16], proof of Lemma 2.2, p. 3647). Non-vacuity: through
`multiplierModulus_pair_example`. -/
theorem measureReal_netModulus_gt_le_sharp [Countable T] [Nonempty T] {G : Ω → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (g : T → T) {δ : ℝ} (hδ : 0 < δ)
    (hδvar : ∀ t, Var[fun ω => G ω t - G ω (g t); Q] ≤ δ ^ 2)
    (hbdd : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t - G ω (g t)|)) {φ : ℝ}
    (hφ : ∫ ω, ⨆ t, |G ω t - G ω (g t)| ∂Q ≤ φ) {r : ℝ} (hr : 0 ≤ r) :
    Q.real {ω | φ + r * δ < ⨆ t, |G ω t - G ω (g t)|} ≤ Real.exp (-(r ^ 2 / 2)) := by
  have hX : IsGaussianProcess (fun t ω => G ω t - G ω (g t)) Q := isGaussianProcess_sub_comp hG g
  have hB := BorellTISSharp.measure_le_iSup_abs_sub_le_sharp hX hδvar hbdd
    (mul_nonneg hr hδ.le)
  have he : (r * δ) ^ 2 / (2 * δ ^ 2) = r ^ 2 / 2 := by field_simp
  rw [he] at hB
  have hsub : {ω | φ + r * δ < ⨆ t, |G ω t - G ω (g t)|}
      ⊆ {ω | r * δ ≤ (⨆ t, |G ω t - G ω (g t)|) - ∫ ω', ⨆ t, |G ω' t - G ω' (g t)| ∂Q} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono hsub).trans hB)

/-- **Anti-concentration for the supremum of a Gaussian process, half-open intervals** (the
library's form of [CCK16], Lemma 2.2, p. 3638, proof p. 3647). Let `G` be a Gaussian process
(any mean) on a countable index set `T`, `c` a shift, `τ : Fin p → T` a net with projection
`pr`, `|c t − c (τ (pr t))| ≤ ε`, `Var G(τ j) ≥ σ² > 0` on the net,
`Var(G t − G (τ (pr t))) ≤ δ²` (`δ > 0`), the increments along the net a.s. bounded and
`E sup_t |G t − G (τ (pr t))| ≤ φ`. Then for `Z̃ = sup_t (c t + G t)`, `r ≥ 0`, every `s` and
`d ≥ 0`, `P(s < Z̃ ≤ s + d) ≤ (d + ε + φ + rδ)/σ · (√(2 log p) + 2) + e^{−r²/2}`.

See the module docstring for the comparison with the printed statement. Non-vacuity:
`gaussianReal_Ioc_le_example`. -/
theorem measureReal_shiftedSup_Ioc_le [Countable T] [NeZero p] {G : Ω → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) {c : T → ℝ} {τ : Fin p → T}
    {pr : T → Fin p} {ε : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∀ j, σ ^ 2 ≤ Var[fun ω => G ω (τ j); Q]) {δ : ℝ} (hδ : 0 < δ)
    (hδvar : ∀ t, Var[fun ω => G ω t - G ω (τ (pr t)); Q] ≤ δ ^ 2)
    (hbdd : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t - G ω (τ (pr t))|)) {φ : ℝ}
    (hφ : ∫ ω, ⨆ t, |G ω t - G ω (τ (pr t))| ∂Q ≤ φ) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) {d : ℝ}
    (hd : 0 ≤ d) :
    Q.real {ω | s < shiftedSup c (G ω) ∧ shiftedSup c (G ω) ≤ s + d}
      ≤ (d + ε + φ + r * δ) / σ * (√(2 * Real.log p) + 2) + Real.exp (-(r ^ 2 / 2)) := by
  have := hG.isProbabilityMeasure
  have : Nonempty T := ⟨τ 0⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hφ0 : 0 ≤ φ :=
    (integral_nonneg fun ω => Real.iSup_nonneg fun _ => abs_nonneg _).trans hφ
  set r' := φ + r * δ with hr'
  have hr'0 : 0 ≤ r' := by positivity
  set E₁ := {ω | s - ε - r' < shiftedNetMax c (G ω) τ ∧ shiftedNetMax c (G ω) τ
    ≤ s - ε - r' + (d + ε + φ + r * δ)} with hE₁
  set E₂ := {ω | r' < ⨆ t, |G ω t - G ω (τ (pr t))|} with hE₂
  have hae : {ω | s < shiftedSup c (G ω) ∧ shiftedSup c (G ω) ≤ s + d} ≤ᵐ[Q] (E₁ ∪ E₂ : Set Ω) := by
    filter_upwards [hbdd] with ω hω hmem
    obtain ⟨h1, h2⟩ := hmem
    by_cases hζ : ⨆ t, |G ω t - G ω (τ (pr t))| ≤ r'
    · left
      have hg : ∀ t, |G ω t - G ω (τ (pr t))| ≤ r' := fun t => (le_ciSup hω t).trans hζ
      have hlo := shiftedNetMax_le_shiftedSup hc hg
      have hhi := shiftedSup_le_shiftedNetMax hc hg
      constructor
      · linarith
      · linarith
    · right; exact not_le.1 hζ
  have hN := measureReal_shiftedNetMax_Ioc_le hG c τ hσ hvar (s - ε - r')
    (by positivity : 0 ≤ d + ε + φ + r * δ)
  have hB := measureReal_netModulus_gt_le_sharp hG (fun t => τ (pr t)) hδ hδvar hbdd hφ hr
  have hmono : Q.real {ω | s < shiftedSup c (G ω) ∧ shiftedSup c (G ω) ≤ s + d}
      ≤ Q.real (E₁ ∪ E₂) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
  calc _ ≤ Q.real (E₁ ∪ E₂) := hmono
    _ ≤ Q.real E₁ + Q.real E₂ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hN hB

/-- **Anti-concentration for the supremum of a Gaussian process** ([CCK16], Lemma 2.2, p. 3638,
in the library's form): under the hypotheses of `measureReal_shiftedSup_Ioc_le`, for every `x`
and `ε' ≥ 0`, `P(|Z̃ − x| ≤ ε') ≤ (2ε' + ε + φ + rδ)/σ · (√(2 log p) + 2) + e^{−r²/2}`. With
`c = 0` (`ε = 0`), `τ` a `δ`-net for [CCK16]'s metric `d(s, t) = (E[(X t − X s)²])^{1/2}` and
`φ ≥ φ(δ) = E sup_{d(s,t) ≤ δ} |X t − X s|`, this implies the printed bound
`2(1/σ)(ε' + φ(δ) + rδ)(√(2 log N) + 2) + e^{−r²/2}`. Non-vacuity: the hypotheses are those of
`measureReal_shiftedSup_Ioc_le`, satisfied in `gaussianReal_Ioc_le_example`. -/
theorem measureReal_abs_shiftedSup_sub_le [Countable T] [NeZero p] {G : Ω → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) {c : T → ℝ} {τ : Fin p → T}
    {pr : T → Fin p} {ε : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∀ j, σ ^ 2 ≤ Var[fun ω => G ω (τ j); Q]) {δ : ℝ} (hδ : 0 < δ)
    (hδvar : ∀ t, Var[fun ω => G ω t - G ω (τ (pr t)); Q] ≤ δ ^ 2)
    (hbdd : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t - G ω (τ (pr t))|)) {φ : ℝ}
    (hφ : ∫ ω, ⨆ t, |G ω t - G ω (τ (pr t))| ∂Q ≤ φ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) {ε' : ℝ}
    (hε' : 0 ≤ ε') :
    Q.real {ω | |shiftedSup c (G ω) - x| ≤ ε'}
      ≤ (2 * ε' + ε + φ + r * δ) / σ * (√(2 * Real.log p) + 2) + Real.exp (-(r ^ 2 / 2)) := by
  have := hG.isProbabilityMeasure
  set K := √(2 * Real.log p) + 2 with hK
  have hK0 : 0 < K := by positivity
  refine le_of_forall_pos_le_add fun h hh => ?_
  have hh' : 0 < h * σ / K := by positivity
  have hb := measureReal_shiftedSup_Ioc_le hG hc hσ hvar hδ hδvar hbdd hφ hr
    (x - ε' - h * σ / K) (by positivity : 0 ≤ 2 * ε' + h * σ / K)
  have hsub : {ω | |shiftedSup c (G ω) - x| ≤ ε'}
      ⊆ {ω | x - ε' - h * σ / K < shiftedSup c (G ω) ∧
          shiftedSup c (G ω) ≤ x - ε' - h * σ / K + (2 * ε' + h * σ / K)} := by
    intro ω (hω : |_| ≤ ε')
    obtain ⟨h1, h2⟩ := abs_le.1 hω
    constructor <;> linarith
  have heq : (2 * ε' + h * σ / K + ε + φ + r * δ) / σ * K
      = (2 * ε' + ε + φ + r * δ) / σ * K + h := by
    field_simp; ring
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := hb
    _ = _ := by rw [← hK, heq]; ring

end AntiConcentration

/-! ### The multiplier modulus given the data -/

section MultiplierVec

variable {S : Type*} {T : Type w} {n : ℕ}

/-- The **centered sample vector** `vₜ = (n^{-1/2} (f_t(yᵢ) − ℙₙ f_t))ᵢ ∈ ℝⁿ` of the data
`y₁, …, yₙ`; given the data, the multiplier process is `𝔾ₙᵉ f_t = ⟨vₜ, e⟩`
(`multiplierProc_eq_sum`). -/
noncomputable def multiplierVec (y : Fin n → S) (f : T → S → ℝ) (t : T) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (√(n : ℝ))⁻¹ * (f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k))

lemma multiplierVec_apply (y : Fin n → S) (f : T → S → ℝ) (t : T) (i : Fin n) :
    multiplierVec y f t i = (√(n : ℝ))⁻¹ * (f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k)) := rfl

lemma multiplierProc_eq_sum (y : Fin n → S) (f : T → S → ℝ) (t : T) (e : Fin n → ℝ) :
    multiplierProc y f t e = ∑ i, multiplierVec y f t i * e i := by
  rw [multiplierProc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [multiplierVec_apply]; ring

/-- The index set `T` with the pseudo-metric of the centered sample vectors,
`d(s, t) = ‖v_s − v_t‖`, the standard-deviation metric of the multiplier process given the
data. -/
def MultiplierIndex (_y : Fin n → S) (_f : T → S → ℝ) : Type w := T

noncomputable instance (y : Fin n → S) (f : T → S → ℝ) :
    PseudoEMetricSpace (MultiplierIndex y f) :=
  PseudoEMetricSpace.induced (multiplierVec y f) inferInstance

instance [Countable T] (y : Fin n → S) (f : T → S → ℝ) : Countable (MultiplierIndex y f) :=
  inferInstanceAs (Countable T)

lemma edist_multiplierIndex (y : Fin n → S) (f : T → S → ℝ) (s t : MultiplierIndex y f) :
    edist s t = edist (multiplierVec y f s) (multiplierVec y f t) := rfl

/-- Centring is a contraction: `‖v_s − v_t‖ ≤ ‖(n^{-1/2}(f_s − f_t)(yᵢ))ᵢ‖`. -/
lemma dist_multiplierVec_le [MeasurableSpace S] (y : Fin n → S) (f : T → S → ℝ) (s t : T) :
    dist (multiplierVec y f s) (multiplierVec y f t)
      ≤ dist (evalVec y (f s)) (evalVec y (f t)) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.dist_eq, sq_abs, multiplierVec_apply, evalVec_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set d : Fin n → ℝ := fun i => f s (y i) - f t (y i) with hd
  have hsq : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hmean : (n : ℝ)⁻¹ * ∑ k, f s (y k) - (n : ℝ)⁻¹ * ∑ k, f t (y k)
      = (n : ℝ)⁻¹ * ∑ k, d k := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h1 : ∀ i, ((√(n : ℝ))⁻¹ * (f s (y i) - (n : ℝ)⁻¹ * ∑ k, f s (y k))
      - (√(n : ℝ))⁻¹ * (f t (y i) - (n : ℝ)⁻¹ * ∑ k, f t (y k))) ^ 2
      = (n : ℝ)⁻¹ * ((d i - (n : ℝ)⁻¹ * ∑ k, d k) * (d i - (n : ℝ)⁻¹ * ∑ k, d k)) := by
    intro i
    rw [← hmean, ← hsq]
    simp only [hd]
    ring
  have h2 : ∀ i, ((√(n : ℝ))⁻¹ * f s (y i) - (√(n : ℝ))⁻¹ * f t (y i)) ^ 2
      = (n : ℝ)⁻¹ * (d i * d i) := by
    intro i
    rw [← hsq]
    simp only [hd]
    ring
  simp only [h1, h2, ← Finset.mul_sum]
  rw [inv_mul_sum_sub_mul_sub hn d d]
  nlinarith [sq_nonneg ((n : ℝ)⁻¹ * ∑ k, d k)]

/-- The distance of the centered sample vectors is at most the `L₂(ℙₙ)` distance. -/
lemma edist_multiplierVec_le [MeasurableSpace S] (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (s t : T) :
    edist (multiplierVec y f s) (multiplierVec y f t)
      ≤ eLpNorm (f s - f t) 2 (empiricalMeasure y) := by
  rw [← edist_evalVec y (hfm s) (hfm t), edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_multiplierVec_le y f s t)

/-- `|xᵢ − zᵢ| ≤ ‖x − z‖` in `ℝⁿ`. -/
lemma abs_sub_apply_le_dist {x z : EuclideanSpace ℝ (Fin n)} (i : Fin n) :
    |x i - z i| ≤ dist x z := by
  rw [EuclideanSpace.dist_eq]
  refine Real.abs_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => dist (x j) (z j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa [Real.dist_eq, sq_abs] using this

/-- Increments of the multiplier process: `|𝔾ₙᵉ f_s − 𝔾ₙᵉ f_t| ≤ ‖v_s − v_t‖ ∑ᵢ |eᵢ|`. -/
lemma abs_multiplierProc_sub_le (y : Fin n → S) (f : T → S → ℝ) (s t : T) (e : Fin n → ℝ) :
    |multiplierProc y f s e - multiplierProc y f t e|
      ≤ dist (multiplierVec y f s) (multiplierVec y f t) * ∑ i, |e i| := by
  rw [multiplierProc_eq_sum, multiplierProc_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub_apply_le_dist i) (abs_nonneg _)

/-- The canonical Gaussian process of the vectors `vₜ` is the multiplier process. -/
lemma eucGaussProc_multiplierVec (y : Fin n → S) (f : T → S → ℝ) (t : T) (e : Fin n → ℝ) :
    BernoulliProcess.eucGaussProc (range (multiplierVec y f)) ⟨_, mem_range_self t⟩ e
      = multiplierProc y f t e := by
  rw [multiplierProc_eq_sum]; rfl

/-- Given the data, the multiplier process is a Gaussian process. -/
lemma isGaussianProcess_multiplierProc (y : Fin n → S) (f : T → S → ℝ) :
    IsGaussianProcess (fun (t : MultiplierIndex y f) (e : Fin n → ℝ) => multiplierProc y f t e)
      (gaussPi (Fin n)) := by
  have h := (isGaussianProcess_eucGaussProc (range (multiplierVec y f))).comp_right
    (fun t : T => (⟨multiplierVec y f t, mem_range_self t⟩ : range (multiplierVec y f)))
  have e : (fun (t : MultiplierIndex y f) (e : Fin n → ℝ) => multiplierProc y f t e)
      = BernoulliProcess.eucGaussProc (range (multiplierVec y f))
        ∘ (fun t : T => (⟨multiplierVec y f t, mem_range_self t⟩ : range (multiplierVec y f))) := by
    funext t e
    exact (eucGaussProc_multiplierVec y f t e).symm
  rw [e]
  exact h

/-- Sub-Gaussian tails of the increments of the multiplier process given the data. -/
lemma measure_lt_abs_multiplierProc_sub_le (y : Fin n → S) (f : T → S → ℝ) (s t : T) {x : ℝ}
    (hx : 0 < x) :
    (gaussPi (Fin n)) {e | x < |multiplierProc y f s e - multiplierProc y f t e|}
      ≤ subGaussianTail (edist (multiplierVec y f s) (multiplierVec y f t)) x := by
  have h := BernoulliProcess.isSubGaussianProcess_eucGaussProc (range (multiplierVec y f))
    ⟨_, mem_range_self s⟩ ⟨_, mem_range_self t⟩ x hx
  simp only [eucGaussProc_multiplierVec] at h
  exact h

/-- Given the data, the multiplier process is sub-Gaussian for the metric of
`MultiplierIndex`. -/
lemma isSubGaussianProcess_multiplierProc (y : Fin n → S) (f : T → S → ℝ) :
    IsSubGaussianProcess
      (fun (t : MultiplierIndex y f) (e : Fin n → ℝ) => multiplierProc y f t e)
      (gaussPi (Fin n)) :=
  fun s t _ hx => measure_lt_abs_multiplierProc_sub_le y f s t hx

/-- `Var(𝔾ₙᵉ f_s − 𝔾ₙᵉ f_t) = ‖v_s − v_t‖²` given the data. -/
lemma variance_multiplierProc_sub (y : Fin n → S) (f : T → S → ℝ) (s t : T) :
    Var[fun e => multiplierProc y f s e - multiplierProc y f t e; gaussPi (Fin n)]
      = dist (multiplierVec y f s) (multiplierVec y f t) ^ 2 := by
  have h := variance_eucGaussProc_sub (range (multiplierVec y f))
    ⟨_, mem_range_self s⟩ ⟨_, mem_range_self t⟩
  simp only [eucGaussProc_multiplierVec] at h
  exact h

/-- Packing numbers of `MultiplierIndex` are at most the `L₂(ℙₙ)` packing numbers of the
class. -/
lemma packingNumber_multiplierIndex_le [MeasurableSpace S] (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (ε : ℝ≥0) :
    packingNumber ε (univ : Set (MultiplierIndex y f))
      ≤ lpPackingNumber 2 (empiricalMeasure y) (ε : ℝ≥0∞) (range f) := by
  refine iSup_le fun C => iSup_le fun _ => iSup_le fun hC => ?_
  have hinj : InjOn (fun t : MultiplierIndex y f => f t) C := by
    intro s hs t ht hst
    by_contra hne
    have h1 : (ε : ℝ≥0∞) < edist s t := hC hs ht hne
    have h2 : multiplierVec y f s = multiplierVec y f t := by
      have : f s = f t := hst
      simp only [multiplierVec, this]
    rw [edist_multiplierIndex, h2, edist_self] at h1
    exact not_lt_zero h1
  have hsep : ((fun t : MultiplierIndex y f => f t) '' C).Pairwise
      fun g h => (ε : ℝ≥0∞) < eLpNorm (g - h) 2 (empiricalMeasure y) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
    have hst : s ≠ t := fun h => hne (by rw [h])
    exact (hC hs ht hst).trans_le (edist_multiplierVec_le y hfm s t)
  rw [← hinj.encard_image]
  exact le_iSup_of_le _ (le_iSup_of_le (by rintro _ ⟨t, -, rfl⟩; exact mem_range_self t)
    (le_iSup_of_le hsep le_rfl))

end MultiplierVec

section MultiplierModulus

variable {S : Type*} [MeasurableSpace S] {T : Type w} {n p : ℕ}

/-- **The multiplier modulus given the data** (the library's form of [CCK16], (21), with
Step 2 of the proof of Theorem 2.2, p. 3643: Dudley's maximal inequality and the
Borell–Sudakov–Tsirel'son inequality, given the data). Fix data `y₁, …, yₙ`, a countable class
`f : T → S → ℝ` of measurable functions, a net `τ : Fin p → T` with projection `pr` and
`‖f_t − f_{τ (pr t)}‖_{ℙₙ,2} ≤ η` (`η > 0`), and suppose the `L₂(ℙₙ)` packing numbers of the
class satisfy `D(u) ≤ K (σ/u)^c` for `0 < u ≤ σ`, `σ ≥ η`. Then for `x ≥ 0`, with
`I = η (√(log (1 + K)) + √(c log (σ/η)) + 2√c)` and the multipliers `e ∼ N(0, Iₙ)`,
`P_e(sup_t |𝔾ₙᵉ f_t − 𝔾ₙᵉ f_{τ (pr t)}| > K₀ I + x) ≤ exp(−x²/(2η²))`,
`K₀ = subGaussianConst` (the constant of the library's Dudley bound).

[CCK16] state (21) on the event (16)–(18), with `σₙ² = sup_{𝓕_ε} ℙₙ f²` and deviation
`σₙ √(2 log n)`; here the data are fixed and `η` plays the role of `σₙ`. Non-vacuity:
`multiplierModulus_pair_example`. -/
theorem measureReal_multiplierModulus_gt_le [Countable T] [NeZero p] (y : Fin n → S)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {τ : Fin p → T} {pr : T → Fin p} {η : ℝ}
    (hη : 0 < η)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y) ≤ ENNReal.ofReal η)
    {K c σ : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hησ : η ≤ σ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ σ →
      (lpPackingNumber 2 (empiricalMeasure y) (ENNReal.ofReal u) (range f) : ℝ≥0∞)
        ≤ ENNReal.ofReal (K * (σ / u) ^ c))
    {x : ℝ} (hx : 0 ≤ x) :
    (gaussPi (Fin n)).real {e | (subGaussianConst.{0, w} : ℝ)
        * (η * (√(Real.log (1 + K)) + √(c * Real.log (σ / η)) + 2 * √c)) + x
        < ⨆ t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|}
      ≤ Real.exp (-(x ^ 2 / (2 * η ^ 2))) := by
  set I := η * (√(Real.log (1 + K)) + √(c * Real.log (σ / η)) + 2 * √c) with hI_def
  have hI0 : 0 ≤ I := by positivity
  let Ti := MultiplierIndex y f
  have : Nonempty Ti := ⟨τ 0⟩
  let τ' : Fin p → Ti := τ
  let G : (Fin n → ℝ) → Ti → ℝ := fun e t => multiplierProc y f t e
  have hG : IsGaussianProcess (fun t e => G e t) (gaussPi (Fin n)) :=
    isGaussianProcess_multiplierProc y f
  have hsg : IsSubGaussianProcess (fun t e => G e t) (gaussPi (Fin n)) :=
    isSubGaussianProcess_multiplierProc y f
  have hGm : ∀ t, AEMeasurable (fun e => G e t) (gaussPi (Fin n)) := fun t => hG.aemeasurable t
  have hηn : (0 : ℝ≥0) < η.toNNReal := Real.toNNReal_pos.2 hη
  have hdist : ∀ t : T, dist (multiplierVec y f t) (multiplierVec y f (τ (pr t))) ≤ η := by
    intro t
    have h := (edist_multiplierVec_le y hfm t (τ (pr t))).trans (hnet t)
    rw [edist_dist] at h
    exact (ENNReal.ofReal_le_ofReal_iff hη.le).1 h
  have hnet' : ∀ t : Ti, edist t (τ' (pr t)) ≤ (η.toNNReal : ℝ≥0∞) := by
    intro t
    rw [edist_multiplierIndex, edist_dist, ENNReal.ofReal]
    exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (hdist t))
  have hD : ∀ u : ℝ, 0 < u → u ≤ σ →
      (packingNumber u.toNNReal (univ : Set Ti) : ℝ≥0∞) ≤ ENNReal.ofReal (K * (σ / u) ^ c) :=
    fun u hu hus => (ENat.toENNReal_le.2 (packingNumber_multiplierIndex_le y hfm _)).trans
      (hpack u hu hus)
  have hcov := coveringIntegral_le_of_packingNumber_le (T := Ti) hK hc hηn
    (by rw [Real.coe_toNNReal _ hη.le]; exact hησ) hD
  rw [Real.coe_toNNReal _ hη.le] at hcov
  have hE := lintegral_netModulus_le_of_isSubGaussianProcess (gaussPi (Fin n)) hGm hsg hηn hnet'
  have hm : ∫ e, ⨆ t, |G e t - G e (τ' (pr t))| ∂gaussPi (Fin n)
      ≤ (subGaussianConst.{0, w} : ℝ) * I := by
    refine integral_iSup_abs_le_of_lintegral_le (X := fun t e => G e t - G e (τ' (pr t)))
      (fun t => (hGm t).sub (hGm _)) (by positivity) (hE.trans ?_)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    gcongr
  have hvar : ∀ t : Ti, Var[fun e => G e t - G e (τ' (pr t)); gaussPi (Fin n)] ≤ η ^ 2 :=
    fun t => by
      have h := variance_multiplierProc_sub y f (t : T) (τ (pr t))
      exact (le_of_eq h).trans (pow_le_pow_left₀ dist_nonneg (hdist t) 2)
  have hbdd : ∀ᵐ e ∂gaussPi (Fin n), BddAbove (range fun t => |G e t - G e (τ' (pr t))|) :=
    ae_of_all _ fun e => ⟨η * ∑ i, |e i|, by
      rintro _ ⟨t, rfl⟩
      exact (abs_multiplierProc_sub_le y f t (τ (pr t)) e).trans
        (mul_le_mul_of_nonneg_right (hdist t) (Finset.sum_nonneg fun i _ => abs_nonneg _))⟩
  have hB := measureReal_netModulus_gt_le_sharp hG (fun t => τ' (pr t)) hη hvar hbdd hm
    (r := x / η) (div_nonneg hx hη.le)
  have he1 : x / η * η = x := div_mul_cancel₀ x hη.ne'
  have he2 : (x / η) ^ 2 / 2 = x ^ 2 / (2 * η ^ 2) := by field_simp
  rw [he1, he2] at hB
  exact hB

/-- **The multiplier modulus given the data for VC-type classes** ([CCK16], (21), p. 3642, with
Definition 2.1, p. 3635, in the library's packing form `SupremumCoupling.IsVCType`): under the
hypotheses of `measureReal_multiplierModulus_gt_le`, if the class is contained in a VC-type
class `𝓕` with envelope `F` and constants `A, v ≥ 0`, and `η ≤ ‖F‖_{ℙₙ,2}`, then
`P_e(sup_t |𝔾ₙᵉ f_t − 𝔾ₙᵉ f_{τ (pr t)}| > K₀ η (√(log (1 + A^v)) + √(v log (‖F‖_{ℙₙ,2}/η))`
`  + 2√v) + x) ≤ exp(−x²/(2η²))`, the order `η √(v log (A ‖F‖_{ℙₙ,2}/η))` of [CCK16]'s Dudley
bound. Non-vacuity: VC-subgraph classes are VC-type
(`SupremumCoupling.exists_isVCType_of_vcSubgraph`); no separate example of this corollary is
formalized (the packing form is illustrated by `multiplierModulus_pair_example`). -/
theorem measureReal_multiplierModulus_gt_le_of_isVCType [Countable T] [NeZero p]
    (y : Fin n → S) {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {τ : Fin p → T}
    {pr : T → Fin p} {η : ℝ} (hη : 0 < η)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y) ≤ ENNReal.ofReal η)
    {𝓕 : Set (S → ℝ)} {F : S → ℝ} {A v : ℝ} (hVC : IsVCType 𝓕 F A v) (hsub : range f ⊆ 𝓕)
    (hA : 0 ≤ A) (hv : 0 ≤ v) (hησ : η ≤ (eLpNorm F 2 (empiricalMeasure y)).toReal)
    {x : ℝ} (hx : 0 ≤ x) :
    (gaussPi (Fin n)).real {e | (subGaussianConst.{0, w} : ℝ)
        * (η * (√(Real.log (1 + A ^ v))
          + √(v * Real.log ((eLpNorm F 2 (empiricalMeasure y)).toReal / η)) + 2 * √v)) + x
        < ⨆ t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|}
      ≤ Real.exp (-(x ^ 2 / (2 * η ^ 2))) := by
  set σ := (eLpNorm F 2 (empiricalMeasure y)).toReal with hσ
  have hσ0 : 0 < σ := hη.trans_le hησ
  have hF0 : eLpNorm F 2 (empiricalMeasure y) ≠ 0 := by
    intro h; rw [hσ, h, ENNReal.toReal_zero] at hσ0; exact lt_irrefl _ hσ0
  refine measureReal_multiplierModulus_gt_le y hfm hη hnet (Real.rpow_nonneg hA _) hv hησ
    (fun u hu hus => ?_) hx
  have hε0 : 0 < u / σ := div_pos hu hσ0
  have hε1 : u / σ ≤ 1 := (div_le_one hσ0).2 hus
  have h := hVC n y hF0 (u / σ) hε0 hε1
  rw [← hσ, div_mul_cancel₀ u hσ0.ne'] at h
  refine (ENat.toENNReal_le.2 (lpPackingNumber_mono hsub)).trans (h.trans (le_of_eq ?_))
  congr 1
  rw [show A / (u / σ) = A * (σ / u) by field_simp, Real.mul_rpow hA (by positivity)]

end MultiplierModulus

/-! ### The multiplier bootstrap in Kolmogorov distance with explicit probability terms -/

section Kolmogorov

variable {S : Type*} [MeasurableSpace S] {T : Type w} {n p : ℕ}
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `P(Z ≤ s + d) − P(Z ≤ s) ≤ P(s < Z ≤ s + d)` (no measurability needed). -/
lemma measureReal_le_add_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Z : Ω → ℝ) (s d : ℝ) :
    P.real {ω | Z ω ≤ s + d} - P.real {ω | Z ω ≤ s} ≤ P.real {ω | s < Z ω ∧ Z ω ≤ s + d} := by
  have hsub : {ω | Z ω ≤ s + d} ⊆ {ω | Z ω ≤ s} ∪ {ω | s < Z ω ∧ Z ω ≤ s + d} := by
    intro ω (hω : Z ω ≤ s + d)
    by_cases h : Z ω ≤ s
    · exact Or.inl h
    · exact Or.inr ⟨not_le.1 h, hω⟩
  have := (measureReal_mono hsub).trans (measureReal_union_le (μ := P) _ _)
  linarith

/-- The multiplier modulus is finite: `|𝔾ₙᵉ f_t − 𝔾ₙᵉ f_{τ (pr t)}| ≤ η ∑ᵢ |eᵢ|` when the net
has `L₂(ℙₙ)` radius `η`. -/
lemma abs_multiplierProc_sub_net_le (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {τ : Fin p → T} {pr : T → Fin p} {η : ℝ} (hη : 0 ≤ η)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y) ≤ ENNReal.ofReal η)
    (e : Fin n → ℝ) (t : T) :
    |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ η * ∑ i, |e i| := by
  have h := (edist_multiplierVec_le y hfm t (τ (pr t))).trans (hnet t)
  rw [edist_dist] at h
  exact (abs_multiplierProc_sub_le y f t (τ (pr t)) e).trans (mul_le_mul_of_nonneg_right
    ((ENNReal.ofReal_le_ofReal_iff hη).1 h) (Finset.sum_nonneg fun i _ => abs_nonneg _))

/-- **Gaussian multiplier bootstrap for suprema in Kolmogorov distance, given the data, with
every probability term explicit up to the library's universal constants `K₀`, `C`** (the
library's form of [CCK16], Theorem 2.2, p. 3637, with
Remark 2.3 and Lemma 2.1, p. 3637, and Lemma 2.2, p. 3638). Fix data `y₁, …, yₙ` and a
countable class `f : T → S → ℝ` of measurable functions; a shift `c`, a net `τ : Fin p → T`
with projection `pr`, `|c t − c (τ (pr t))| ≤ ε`; a Gaussian process `G` on `(Ω', Q)` whose net
marginal is `N(0, BBᵀ)`, with `Var G(τ j) ≥ σ² > 0`, `Var(G t − G (τ (pr t))) ≤ η_G²`, bounded
increments along the net on every path and `E sup_t |G t − G (τ (pr t))| ≤ φ`; the covariance
error `Δ ≥ |Σ̂ⱼₖ − (BBᵀ)ⱼₖ|`; the `L₂(ℙₙ)` radius `η` of the net and packing numbers
`D(u, 𝓕, L₂(ℙₙ)) ≤ K (σ_F/u)^a` on `(0, σ_F]`, `η ≤ σ_F`. Then for `r, x, x₂ ≥ 0`, `δ > 0`
and every `s`,
`|P_e(Zᵉ ≤ s) − Q(Z̃ ≤ s)| ≤ (d + ε + φ + r η_G)/σ · (√(2 log p) + 2) + e^{−r²/2}`
`  + C ℓ Δ/δ² + exp(−x²/(2η²)) + exp(−x₂²/(2η_G²))`,
where `d = 2ε + r₁ + r₂ + δ`, `r₁ = K₀ η (√(log (1 + K)) + √(a log (σ_F/η)) + 2√a) + x` (the
multiplier modulus, `measureReal_multiplierModulus_gt_le`), `r₂ = φ + x₂` (the Gaussian
modulus, sharp Borell–TIS), `C = gaussCompConst`, `ℓ = max(1, log p)`, `K₀ = subGaussianConst`.

[CCK16] obtain the corresponding statement on an event of probability `≥ 1 − γ − n⁻¹` for the
data, from the coupling of Theorem 2.2 (through the conditional Strassen theorem, Lemma 4.2)
and Lemma 2.1; here every term is explicit for fixed data, and no Strassen-type theorem is
needed. Non-vacuity: `multiplierSup_coord_example`. -/
theorem abs_measureReal_multiplierSup_sub_le_explicit [Countable T] [NeZero p] (y : Fin n → S)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {c : T → ℝ} {τ : Fin p → T}
    {pr : T → Fin p} {ε : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    {Δ : ℝ}
    (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
      - (B * B.transpose) j k| ≤ Δ)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·)) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∀ j, σ ^ 2 ≤ Var[fun ω' => G ω' (τ j); Q]) {ηG : ℝ} (hηG : 0 < ηG)
    (hGinc : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ ηG ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|)) {φ : ℝ}
    (hφ : ∫ ω', ⨆ t, |G ω' t - G ω' (τ (pr t))| ∂Q ≤ φ) {η : ℝ} (hη : 0 < η)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 (empiricalMeasure y) ≤ ENNReal.ofReal η)
    {K a σF : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hησ : η ≤ σF)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ σF →
      (lpPackingNumber 2 (empiricalMeasure y) (ENNReal.ofReal u) (range f) : ℝ≥0∞)
        ≤ ENNReal.ofReal (K * (σF / u) ^ a))
    {r x x₂ δ : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hx₂ : 0 ≤ x₂) (hδ : 0 < δ) (s : ℝ) :
    |(gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ≤ s}
        - Q.real {ω' | shiftedSup c (G ω') ≤ s}|
      ≤ (2 * ε + ((subGaussianConst.{0, w} : ℝ)
            * (η * (√(Real.log (1 + K)) + √(a * Real.log (σF / η)) + 2 * √a)) + x)
          + (φ + x₂) + δ + ε + φ + r * ηG) / σ * (√(2 * Real.log p) + 2)
        + Real.exp (-(r ^ 2 / 2))
        + gaussCompConst * max 1 (Real.log p) * Δ / δ ^ 2
        + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + Real.exp (-(x₂ ^ 2 / (2 * ηG ^ 2))) := by
  have := hG.isProbabilityMeasure
  have : Nonempty T := ⟨τ 0⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hφ0 : 0 ≤ φ :=
    (integral_nonneg fun ω => Real.iSup_nonneg fun _ => abs_nonneg _).trans hφ
  set r₁ := (subGaussianConst.{0, w} : ℝ)
    * (η * (√(Real.log (1 + K)) + √(a * Real.log (σF / η)) + 2 * √a)) + x with hr₁
  have hr₁0 : 0 ≤ r₁ := by positivity
  set d := 2 * ε + r₁ + (φ + x₂) + δ with hd
  have hd0 : 0 ≤ d := by positivity
  have hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q := (hasGaussianLaw_netEval hG τ).aemeasurable
  have hD : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|
      ≤ ⨆ t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| := fun e t =>
    le_ciSup ⟨η * ∑ i, |e i|, by
      rintro _ ⟨t, rfl⟩; exact abs_multiplierProc_sub_net_le y hfm hη.le hnet e t⟩ t
  have hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ ⨆ t, |G ω' t - G ω' (τ (pr t))| :=
    fun ω' t => le_ciSup (hbdd ω') t
  have hρ₁ := measureReal_multiplierModulus_gt_le y hfm hη hnet hK ha hησ hpack hx
  have hρ₂ := measureReal_netModulus_gt_le_sharp hG (fun t => τ (pr t)) hηG hGinc
    (ae_of_all _ hbdd) hφ (r := x₂ / ηG) (div_nonneg hx₂ hηG.le)
  have he1 : x₂ / ηG * ηG = x₂ := div_mul_cancel₀ x₂ hηG.ne'
  have he2 : (x₂ / ηG) ^ 2 / 2 = x₂ ^ 2 / (2 * ηG ^ 2) := by field_simp
  rw [he1, he2] at hρ₂
  have hac : ∀ s', Q.real {ω' | shiftedSup c (G ω') ≤ s' + d}
      - Q.real {ω' | shiftedSup c (G ω') ≤ s'}
      ≤ (d + ε + φ + r * ηG) / σ * (√(2 * Real.log p) + 2) + Real.exp (-(r ^ 2 / 2)) :=
    fun s' => (measureReal_le_add_sub_le Q (fun ω' => shiftedSup c (G ω')) s' d).trans
      (measureReal_shiftedSup_Ioc_le hG hc hσ hvar hηG hGinc (ae_of_all _ hbdd) hφ hr s' hd0)
  exact abs_measureReal_multiplierSup_sub_le y f hc B hΔ hGm hGlaw hD hD' hr₁0
    (by positivity) hρ₁ hρ₂ hδ hac s

end Kolmogorov

/-! ### Non-vacuity -/

section Examples

/-- The constant process `G_t(ω) = ω` on `(ℝ, N(0, 1))`, indexed by `Unit`, is Gaussian. -/
lemma isGaussianProcess_unit_id :
    IsGaussianProcess (fun (_ : Unit) (ω : ℝ) => ω) (gaussianReal 0 1) where
  hasGaussianLaw I := by
    have h : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id
    convert h.map (ContinuousLinearMap.pi fun (_ : I) => ContinuousLinearMap.id ℝ ℝ) using 1
    funext ω i
    rfl

/-- **Non-vacuity of `measureReal_shiftedSup_Ioc_le`** (anti-concentration, [CCK16],
Lemma 2.2): a single standard normal variable `Z̃ = ω` (`T = Unit`, one-point net, `σ = 1`,
`φ = 0`, every `δ > 0`) satisfies every hypothesis, giving
`P(s < ω ≤ s + d) ≤ 2(d + rδ) + e^{−r²/2}`; with `δ = 1/100`, `r = 3` the right side is
`2d + 0.06 + e^{−4.5}`, below one for small `d`. -/
theorem gaussianReal_Ioc_le_example {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) {d : ℝ}
    (hd : 0 ≤ d) :
    (gaussianReal 0 1).real {ω | s < shiftedSup (fun _ : Unit => (0 : ℝ)) (fun _ => ω) ∧
        shiftedSup (fun _ : Unit => (0 : ℝ)) (fun _ => ω) ≤ s + d}
      ≤ (d + 0 + 0 + r * δ) / 1 * (√(2 * Real.log ((1 : ℕ) : ℝ)) + 2)
        + Real.exp (-(r ^ 2 / 2)) := by
  refine measureReal_shiftedSup_Ioc_le (G := fun ω (_ : Unit) => ω) (τ := fun _ : Fin 1 => ())
    (pr := fun _ => 0) isGaussianProcess_unit_id (fun _ => by simp) one_pos (fun _ => ?_) hδ
    (fun _ => ?_) (ae_of_all _ fun _ => (Set.finite_range _).bddAbove) (by simp) hr s hd
  · simp [variance_fun_id_gaussianReal]
  · simp only [sub_self]
    exact (variance_zero _).le.trans (sq_nonneg δ)

/-- The packing number of a class is at most its cardinality. -/
lemma lpPackingNumber_le_encard {S : Type*} [MeasurableSpace S] (r : ℝ≥0∞) (μ : Measure S)
    (ε : ℝ≥0∞) (𝓕 : Set (S → ℝ)) : lpPackingNumber r μ ε 𝓕 ≤ 𝓕.encard :=
  iSup_le fun _ => iSup_le fun hS => iSup_le fun _ => Set.encard_le_encard hS

/-- **Non-vacuity of `measureReal_multiplierModulus_gt_le`**: for arbitrary real data
`y₁, …, yₙ`, the class `{0, id}` (indexed by `Bool`) with the one-point net `{0}`, any radius
`η > 0` with `‖id‖_{ℙₙ,2} ≤ η` (for instance `η = ‖id‖_{ℙₙ,2} + 1`, which is finite), packing
numbers at most `2` (`K = 2`, `a = 0`, `σ = η`) satisfies every hypothesis, giving
`P_e(sup_t |𝔾ₙᵉ f_t − 𝔾ₙᵉ 0| > K₀ η √(log 3) + x) ≤ exp(−x²/(2η²))`. -/
theorem multiplierModulus_pair_example {n : ℕ} (y : Fin n → ℝ) {η : ℝ} (hη : 0 < η)
    (hid : eLpNorm (fun z : ℝ => z) 2 (empiricalMeasure y) ≤ ENNReal.ofReal η) {x : ℝ}
    (hx : 0 ≤ x) :
    (gaussPi (Fin n)).real {e | (subGaussianConst.{0, 0} : ℝ)
        * (η * (√(Real.log (1 + 2)) + √(0 * Real.log (η / η)) + 2 * √0)) + x
        < ⨆ b : Bool, |multiplierProc y (fun (b : Bool) (z : ℝ) => if b then z else 0) b e
          - multiplierProc y (fun (b : Bool) (z : ℝ) => if b then z else 0) false e|}
      ≤ Real.exp (-(x ^ 2 / (2 * η ^ 2))) := by
  have hfm : ∀ b, Measurable ((fun (b : Bool) (z : ℝ) => if b then z else 0) b) := fun b => by
    cases b
    · exact measurable_const
    · exact measurable_id
  have hnet : ∀ b, eLpNorm ((fun (b : Bool) (z : ℝ) => if b then z else 0) b
      - (fun (b : Bool) (z : ℝ) => if b then z else 0) ((fun _ : Fin 1 => false) ((fun _ => 0) b)))
      2 (empiricalMeasure y) ≤ ENNReal.ofReal η := by
    intro b
    cases b
    · simp
    · convert hid using 2
      funext z
      simp
  have hpack : ∀ u : ℝ, 0 < u → u ≤ η →
      (lpPackingNumber 2 (empiricalMeasure y) (ENNReal.ofReal u)
        (range fun (b : Bool) (z : ℝ) => if b then z else 0) : ℝ≥0∞)
        ≤ ENNReal.ofReal (2 * (η / u) ^ (0 : ℝ)) := by
    intro u _ _
    rw [Real.rpow_zero, mul_one, ENNReal.ofReal_ofNat]
    have h1 : (range fun (b : Bool) (z : ℝ) => if b then z else 0).encard ≤ 2 := by
      rw [← Set.image_univ]
      refine (Set.encard_image_le _ univ).trans ?_
      rw [Set.encard_univ]
      simp
    have h2 := (lpPackingNumber_le_encard 2 (empiricalMeasure y) (ENNReal.ofReal u) _).trans h1
    exact (ENat.toENNReal_le.2 h2).trans (by simp)
  exact measureReal_multiplierModulus_gt_le (T := Bool) (p := 1) (τ := fun _ => false)
    (pr := fun _ => 0) y hfm hη hnet (by norm_num : (0 : ℝ) ≤ 2) le_rfl le_rfl hpack hx

/-- The canonical Gaussian vector `Bη`, as a process indexed by its coordinates, is a Gaussian
process. -/
lemma isGaussianProcess_mulVec {p : ℕ} {κ : Type*} [Fintype κ] (B : Matrix (Fin p) κ ℝ) :
    IsGaussianProcess (fun (j : Fin p) (x : κ → ℝ) => (B *ᵥ x) j) (gaussPi κ) where
  hasGaussianLaw I := by
    have := isGaussian_gaussPi (κ := κ)
    have h : HasGaussianLaw (id : (κ → ℝ) → (κ → ℝ)) (gaussPi κ) :=
      IsGaussian.hasGaussianLaw_id
    convert h.map ((ContinuousLinearMap.pi fun (j : I) =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) (j : Fin p)).comp
        (Matrix.mulVecLin B).toContinuousLinearMap) using 1
    funext ω i
    rfl

/-- **Non-vacuity of `abs_measureReal_multiplierSup_sub_le_explicit`**: the class of coordinate
projections `f_t(z) = z t` on `ℝᵖ` (`T = Fin p`, the net is all of `T`, so `ε = φ = 0` and every
modulus vanishes), arbitrary data `y₁, …, yₙ ∈ ℝᵖ`, and `G = Bη` for any `B` whose rows have
squared norm `≥ σ² > 0`; `Δ` is the sum of the entrywise covariance errors and the packing
numbers are at most `p` (`K = p`, `a = 0`, `σ_F = η = 1`). The bound is
`(K₀ √(log (1 + p)) + x + x₂ + δ + r)/σ · (√(2 log p) + 2) + e^{−r²/2} + C ℓ Δ/δ² + e^{−x²/2}`
`  + e^{−x₂²/2}` (with `η_G = 1`), small when the data covariance is close to `BBᵀ`. -/
theorem multiplierSup_coord_example (n p : ℕ) [NeZero p] (y : Fin n → Fin p → ℝ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix (Fin p) κ ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hB : ∀ j, σ ^ 2 ≤ ∑ k, B j k ^ 2) {r x x₂ δ : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hx₂ : 0 ≤ x₂) (hδ : 0 < δ) (s : ℝ) :
    |(gaussPi (Fin n)).real {e | shiftedSup (fun _ => (0 : ℝ))
          (fun t => multiplierProc y (fun t z => z t) t e) ≤ s}
        - (gaussPi κ).real {w | shiftedSup (fun _ => (0 : ℝ)) (fun t => (B *ᵥ w) t) ≤ s}|
      ≤ (2 * 0 + ((subGaussianConst.{0, 0} : ℝ)
            * (1 * (√(Real.log (1 + p)) + √(0 * Real.log (1 / 1)) + 2 * √0)) + x)
          + (0 + x₂) + δ + 0 + 0 + r * 1) / σ * (√(2 * Real.log p) + 2)
        + Real.exp (-(r ^ 2 / 2))
        + gaussCompConst * max 1 (Real.log p) * (∑ j, ∑ k,
          |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y (fun t z => z t) id i j
            * multiplierNetData y (fun t z => z t) id i k - (B * B.transpose) j k|) / δ ^ 2
        + Real.exp (-(x ^ 2 / (2 * 1 ^ 2))) + Real.exp (-(x₂ ^ 2 / (2 * 1 ^ 2))) := by
  have hpack : ∀ u : ℝ, 0 < u → u ≤ 1 →
      (lpPackingNumber 2 (empiricalMeasure y) (ENNReal.ofReal u)
        (range fun (t : Fin p) (z : Fin p → ℝ) => z t) : ℝ≥0∞)
        ≤ ENNReal.ofReal ((p : ℝ) * (1 / u) ^ (0 : ℝ)) := by
    intro u _ _
    rw [Real.rpow_zero, mul_one, ENNReal.ofReal_natCast]
    have h1 : (range fun (t : Fin p) (z : Fin p → ℝ) => z t).encard ≤ p := by
      rw [← Set.image_univ]
      refine (Set.encard_image_le _ univ).trans ?_
      rw [Set.encard_univ]
      simp
    have h2 := (lpPackingNumber_le_encard 2 (empiricalMeasure y) (ENNReal.ofReal u) _).trans h1
    exact (ENat.toENNReal_le.2 h2).trans (by simp)
  refine abs_measureReal_multiplierSup_sub_le_explicit (Q := gaussPi κ) (T := Fin p) (τ := id)
    (pr := id) (G := fun w t => (B *ᵥ w) t) (ε := 0) (φ := 0) y
    (fun t => measurable_pi_apply t) (fun _ => by simp) B (fun j k => ?_)
    (isGaussianProcess_mulVec B) (by simp) hσ (fun j => ?_) one_pos (fun t => ?_)
    (fun _ => (Set.finite_range _).bddAbove) (by simp) one_pos (fun t => by simp)
    (Nat.cast_nonneg p)
    le_rfl le_rfl hpack hr hx hx₂ hδ s
  · refine (Finset.single_le_sum (f := fun k => |(n : ℝ)⁻¹ * ∑ i,
        multiplierNetData y (fun t z => z t) id i j * multiplierNetData y (fun t z => z t) id i k
        - (B * B.transpose) j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans ?_
    exact Finset.single_le_sum (f := fun j => ∑ k, |(n : ℝ)⁻¹ * ∑ i,
        multiplierNetData y (fun t z => z t) id i j * multiplierNetData y (fun t z => z t) id i k
        - (B * B.transpose) j k|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  · rw [variance_mulVec_apply]; exact hB j
  · simp only [id, sub_self]
    exact (variance_zero _).le.trans (by norm_num)

end Examples

end SupremumCoupling
end EmpiricalProcess
