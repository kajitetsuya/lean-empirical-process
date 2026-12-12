/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKBootstrapModulus
import EmpiricalProcess.Literature.HighDimBootstrap

/-!
# The empirical bootstrap for suprema of empirical processes, given the data

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.

Locators: [CCK16], Theorem 2.3, p. 3637; Theorem 3.1, p. 3638; proof of Theorem 2.3, (22)–(24)
and Steps 1–4, pp. 3644–3646 (Step 3: Theorem 3.1 applied given the data, with
`X̃ᵢ = (f_j(Xᵢ*) − ℙₙ f_j)ⱼ` and `Ỹ = (𝔾ₙᵉ f_j)ⱼ`, p. 3645).

## Main results

Notation: `y₁, …, yₙ` the data, `ℙₙ` their empirical measure, `y* = (y₁*, …, yₙ*)` i.i.d. draws
from `ℙₙ` (law `efronLaw y`), `𝔾ₙ* f = n^{-1/2} ∑ᵢ (f(yᵢ*) − ℙₙ f)` (`efronBootProc`),
`𝔾ₙᵉ f = n^{-1/2} ∑ᵢ eᵢ (f(yᵢ) − ℙₙ f)` the multiplier process (`CCKBootstrap.multiplierProc`),
`Z* = sup_t (c t + 𝔾ₙ* f_t)`, `Zᵉ = sup_t (c t + 𝔾ₙᵉ f_t)`, `ℓ = max(1, log p)`,
`T₀ = δ√n/(3ℓ)`, `xₘ = (f_{τ j}(yₘ) − ℙₙ f_{τ j})ⱼ` the centred net data,
`M = n^{-1/2} (xₘⱼ)ᵀ` (so `MMᵀ = Σ̂`, the empirical covariance of the net),
`M_X = n⁻¹ ∑ₘ ‖xₘ‖³ 1{‖xₘ‖ > T₀}` (`efronTailX`) and `M_Y = E ‖Me‖³ 1{‖Me‖ > T₀}`
(`efronTailY`, sup norms).

1. **Comparison of net maxima given the data** ([CCK16], Theorem 3.1 applied given the data,
   proof of Theorem 2.3, Step 3): `measureReal_efronNetMax_mem_le` and the reverse
   `measureReal_multiplierNetMax_mem_le_efron`: for every closed `C ⊆ ℝ`,
   `P*(maxⱼ (c + 𝔾ₙ*)(τ j) ∈ C) ≤ P_e(maxⱼ (c + 𝔾ₙᵉ)(τ j) ∈ C^{4δ})`
   `  + C₈ ℓ²/(δ³√n) ((1 + 12√3) L + M_X + M_Y)`, `L ≥ maxⱼ n⁻¹ ∑ₘ |xₘⱼ|³`, `C₈ = steinConst`,
   and the same with the two sides exchanged. The proof realizes the bootstrap draws and
   independent `N(0, Σ̂)` copies on one product space (`efronCompMeasure`) and applies the
   library's [CCK16], Theorem 3.1 (`CCKStein.measureReal_vmax_normSum_add_mem_le_gaussian`).
2. **[CCK16], Theorem 2.3 in the form (22), given the data** (`measureReal_efronSup_mem_le`,
   `measureReal_multiplierSup_mem_le_efron`): for every set `A ⊆ ℝ`,
   `P*(Z* ∈ A) ≤ P_e(Zᵉ ∈ A^{2ε + r₁ + r₂ + 4δ}) + C₈ ℓ²/(δ³√n) ((1 + 12√3) L + M_X + M_Y)`
   `  + ρ₁ + ρ₂`, with the moduli of the bootstrap and multiplier processes along the net
   (`P*(D* > r₁) ≤ ρ₁`, `P_e(D > r₂) ≤ ρ₂`), and the reverse inequality.
3. **Empirical bootstrap against the Gaussian supremum in Kolmogorov distance, given the data**
   (`abs_measureReal_efronSup_sub_le`): items 2 and `CCKBootstrap`'s Theorem 2.2 given the
   data, with the anti-concentration term `η` as a hypothesis (dischargeable by
   `CCKBootstrapModulus.measureReal_shiftedSup_Ioc_le`, [CCK16], Lemma 2.2), give
   `|P*(Z* ≤ s) − Q(Z̃ ≤ s)| ≤ η + E* + C ℓ Δ/δ'² + ρ₁ + 2ρ₂ + ρ₃`, with `E*` the Stein error
   of item 2, `C ℓ Δ/δ'²` the Gaussian-comparison error of Theorem 2.2, `ρ₁, ρ₂, ρ₃` the
   bootstrap, multiplier and Gaussian modulus probabilities and `η` the anti-concentration
   term. The bounds are explicit up to the library's universal constants `C`, `C₈`.
4. **Non-vacuity** (`efronSup_coord_example`): item 2 for the class of coordinate projections
   with arbitrary data.

## Relation to [CCK16], Theorem 2.3

[CCK16] prove (22) on an event `E` for the data of probability `≥ 1 − γ − n⁻¹` ((25)–(29)) and
combine it with (15) through the conditional Strassen theorem (Lemma 4.2). Here everything is
given the data: the data-dependent quantities `L`, `M_X`, `M_Y` and the moduli appear
explicitly, so on any event where they are small the bounds hold. For bounded VC-type classes the
data bounds ((28)–(29) deterministically, the bootstrap modulus (30) by Bousquet's inequality
for `ℙₙ` on the net-radius event (26)) and the unconditional coupling through the conditional
Strassen theorem are in `CCKEmpiricalBootstrapCoupling` (`exists_efronSup_coupled`); for
envelopes in `L²` (moment form for `L^q`) the unconditional coupling is
`CCKEnvelopeBootstrap.exists_efronSup_coupled_of_envelope`, with (25)–(29) replaced by a
truncation event (not through Lemmas 6.3–6.5). Here the bootstrap
modulus enters as the hypothesis `P*(D* > r₁) ≤ ρ₁` (for bounded classes it is discharged by
`CCKConcentration.measureReal_empNetModulus_gt_le_of_isVCType_of_abs_le` applied to the law
`ℙₙ`, since `𝔾ₙ*` is the empirical process of an i.i.d. sample from `ℙₙ`:
`CCKEmpiricalBootstrapCoupling.measureReal_efronModulus_gt_le`).

Paper note: in (23)–(24), p. 3644, the net maxima are printed as `max_j (B(f_j) − 𝔾ₙ* f_j)` and
`max_j (B(f_j) − 𝔾ₙᵉ f_j)`; they should read `+`, as in (19), p. 3642. The Lean statements use
`+` (`shiftedNetMax`).

## Deviations (the library's own)

* **Notation.** The `η` of [CCK16] (the bias/net parameter of the discretization) is `ε` here;
  here `η` denotes the anti-concentration term.
* The comparison is the library's [CCK16], Theorem 3.1 (`CCKStein`), with `C₇ = 4`, an explicit
  `C₈`, truncation level `δ√n/(3ℓ)` (in [CCK16], `δ√n/log p`) and `ℓ = max(1, log p)`.
* The shift `c` and the net are inputs; `T` is arbitrary (no countability is needed for item 2);
  every set `A`, not only Borel sets.
* The conditional laws given the data are realized as `efronLaw y` (the law of `n` i.i.d. draws
  from `ℙₙ`) and `gaussPi (Fin n)`; their identification with conditional laws on a joint space
  is not formalized.
-/

namespace EmpiricalProcess
namespace CCKEmpiricalBootstrap

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  GaussianComparisonMax SupremumGaussianApprox HighDimCLTRate CCKCoupling CCKStein CCKBootstrap
  CCKBootstrapModulus HighDimBootstrap
open scoped ENNReal NNReal Matrix

section Definitions

variable {S : Type*} [MeasurableSpace S] {T : Type*} {n p : ℕ}

/-- The law `ℙₙ^{⊗n}` of `n` i.i.d. draws from the empirical measure of the data (Efron's
bootstrap given the data). -/
noncomputable def efronLaw (y : Fin n → S) : Measure (Fin n → S) :=
  Measure.pi fun _ : Fin n => empiricalMeasure y

lemma isProbabilityMeasure_efronLaw [NeZero n] (y : Fin n → S) :
    IsProbabilityMeasure (efronLaw y) := by
  have := isProbabilityMeasure_empiricalMeasure y (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold efronLaw; infer_instance

omit [MeasurableSpace S] in
/-- The **empirical bootstrap process** `𝔾ₙ* f_t = n^{-1/2} ∑ᵢ (f_t(yᵢ*) − ℙₙ f_t)` of the data
`y` at the resample `y*` ([CCK16], p. 3633). -/
noncomputable def efronBootProc (y : Fin n → S) (f : T → S → ℝ) (t : T) (z : Fin n → S) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i, (f t (z i) - (n : ℝ)⁻¹ * ∑ k, f t (y k))

/-- The law `N(0, Σ̂)` of the multiplier net vector `M e` given the data. -/
noncomputable def efronGaussLaw (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) :
    Measure (Fin p → ℝ) :=
  (gaussPi (Fin n)).map fun e => multiplierMatrix (multiplierNetData y f τ) *ᵥ e

instance (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) :
    IsProbabilityMeasure (efronGaussLaw y f τ) := by
  unfold efronGaussLaw; infer_instance

/-- The coupling space of the proof of [CCK16], Theorem 2.3, Step 3: `n` independent pairs
(a bootstrap draw from `ℙₙ`, an independent `N(0, Σ̂)` vector). -/
noncomputable def efronCompMeasure (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) :
    Measure (Fin n → S × (Fin p → ℝ)) :=
  Measure.pi fun _ : Fin n => (empiricalMeasure y).prod (efronGaussLaw y f τ)

omit [MeasurableSpace S] in
/-- The centred net vector of a point: `(f_{τ j}(z) − ℙₙ f_{τ j})ⱼ`. -/
noncomputable def centredNetVec (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) (z : S) :
    Fin p → ℝ :=
  fun j => f (τ j) z - (n : ℝ)⁻¹ * ∑ k, f (τ j) (y k)

/-- The tail term `M_X = n⁻¹ ∑ₘ ‖xₘ‖³ 1{‖xₘ‖ > T₀}` of the centred net data (sup norm). -/
noncomputable def efronTailX (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) (T₀ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ m, {z : Fin p → ℝ | T₀ < ‖z‖}.indicator (fun z => ‖z‖ ^ 3)
    (centredNetVec y f τ (y m))

/-- The tail term `M_Y = E ‖Me‖³ 1{‖Me‖ > T₀}` of `N(0, Σ̂)` (sup norm). -/
noncomputable def efronTailY (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) (T₀ : ℝ) : ℝ :=
  ∫ w, {z : Fin p → ℝ | T₀ < ‖z‖}.indicator (fun z => ‖z‖ ^ 3) w ∂efronGaussLaw y f τ

end Definitions

/-! ### The coupling space -/

section CouplingSpace

variable {S : Type*} [MeasurableSpace S] {T : Type*} {n p : ℕ}

/-- The `i`-th bootstrap draw vector `Xᵢ = (f_{τ j}(yᵢ*) − ℙₙ f_{τ j})ⱼ` on the coupling
space. -/
noncomputable def efronDrawVec (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) (i : Fin n)
    (ω : Fin n → S × (Fin p → ℝ)) : Fin p → ℝ :=
  centredNetVec y f τ (ω i).1

/-- The `i`-th Gaussian vector `Yᵢ ∼ N(0, Σ̂)` on the coupling space. -/
def efronGaussVec {S : Type*} (i : Fin n) (ω : Fin n → S × (Fin p → ℝ)) : Fin p → ℝ := (ω i).2

lemma measurable_centredNetVec (y : Fin n → S) {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (τ : Fin p → T) : Measurable (centredNetVec y f τ) :=
  Measurable.of_eval fun j => (hfm (τ j)).sub_const _

/-- `∫ g ∘ h dμ = ∫ g dν` for a measure-preserving `h`. -/
lemma integral_comp_eq_of_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {h : α → β} (hh : MeasurePreserving h μ ν) {g : β → ℝ}
    (hg : AEStronglyMeasurable g ν) : ∫ a, g (h a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hh.map_eq] at hg ⊢
  exact (integral_map hh.measurable.aemeasurable hg).symm

variable [NeZero n]

lemma isProbabilityMeasure_efronCompMeasure (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) :
    IsProbabilityMeasure (efronCompMeasure y f τ) := by
  have := isProbabilityMeasure_empiricalMeasure y (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold efronCompMeasure; infer_instance

lemma measurePreserving_efronComp_eval (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T)
    (i : Fin n) : MeasurePreserving (fun ω : Fin n → S × (Fin p → ℝ) => ω i)
      (efronCompMeasure y f τ) ((empiricalMeasure y).prod (efronGaussLaw y f τ)) := by
  have := isProbabilityMeasure_empiricalMeasure y (Nat.pos_of_ne_zero (NeZero.ne n))
  exact measurePreserving_eval (fun _ : Fin n => (empiricalMeasure y).prod (efronGaussLaw y f τ)) i

lemma measurePreserving_efronComp_draw (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T)
    (i : Fin n) : MeasurePreserving (fun ω : Fin n → S × (Fin p → ℝ) => (ω i).1)
      (efronCompMeasure y f τ) (empiricalMeasure y) :=
  measurePreserving_fst.comp (measurePreserving_efronComp_eval y f τ i)

lemma measurePreserving_efronComp_gauss (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T)
    (i : Fin n) : MeasurePreserving (fun ω : Fin n → S × (Fin p → ℝ) => (ω i).2)
      (efronCompMeasure y f τ) (efronGaussLaw y f τ) := by
  have := isProbabilityMeasure_empiricalMeasure y (Nat.pos_of_ne_zero (NeZero.ne n))
  exact measurePreserving_snd.comp (measurePreserving_efronComp_eval y f τ i)

/-- The bootstrap draws on the coupling space have the law `efronLaw y`. -/
lemma measurePreserving_efronComp_draws (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) :
    MeasurePreserving (fun (ω : Fin n → S × (Fin p → ℝ)) i => (ω i).1)
      (efronCompMeasure y f τ) (efronLaw y) := by
  have := isProbabilityMeasure_empiricalMeasure y (Nat.pos_of_ne_zero (NeZero.ne n))
  exact measurePreserving_pi _ _ fun _ => measurePreserving_fst

omit [MeasurableSpace S] in
/-- `∑ₘ xₘⱼ = 0` for the centred net data. -/
lemma sum_centredNetVec (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) (j : Fin p) :
    ∑ m, centredNetVec y f τ (y m) j = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [centredNetVec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The hypotheses of [CCK16], Theorem 3.1 on the coupling space: the pairs `(Xᵢ, Yᵢ)` are
independent, `Xᵢ` centred with the covariance `Σ̂` of the net data, `Yᵢ ∼ N(0, Σ̂)`
uncorrelated with `Xᵢ`, and the third moments of `Xᵢ` are those of the data. -/
theorem efronComp_hypotheses (y : Fin n → S) {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (τ : Fin p → T) :
    (∀ i, Measurable (efronDrawVec y f τ i)) ∧
    (∀ i, Measurable (efronGaussVec (S := S) (n := n) (p := p) i)) ∧
    iIndepFun (fun i ω => (efronDrawVec y f τ i ω, efronGaussVec i ω)) (efronCompMeasure y f τ) ∧
    (∀ i, HasGaussianLaw (efronGaussVec (S := S) (n := n) (p := p) i) (efronCompMeasure y f τ)) ∧
    (∀ i, Integrable (fun ω => ‖efronDrawVec y f τ i ω‖ ^ 3) (efronCompMeasure y f τ)) ∧
    (∀ i j, ∫ ω, efronDrawVec y f τ i ω j ∂efronCompMeasure y f τ = 0) ∧
    (∀ i j, ∫ ω, efronGaussVec (S := S) (n := n) (p := p) i ω j ∂efronCompMeasure y f τ = 0) ∧
    (∀ i j k, ∫ ω, efronDrawVec y f τ i ω j * efronGaussVec i ω k ∂efronCompMeasure y f τ = 0) ∧
    (∀ i j k, ∫ ω, efronGaussVec (S := S) (n := n) (p := p) i ω j * efronGaussVec i ω k
      ∂efronCompMeasure y f τ
      = ∫ ω, efronDrawVec y f τ i ω j * efronDrawVec y f τ i ω k ∂efronCompMeasure y f τ) ∧
    (∀ i j k, ∫ ω, efronGaussVec (S := S) (n := n) (p := p) i ω j * efronGaussVec i ω k
      ∂efronCompMeasure y f τ
      = (multiplierMatrix (multiplierNetData y f τ)
        * (multiplierMatrix (multiplierNetData y f τ)).transpose) j k) ∧
    (∀ i j, ∫ ω, |efronDrawVec y f τ i ω j| ^ 3 ∂efronCompMeasure y f τ
      = (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3) := by
  have hE := isProbabilityMeasure_empiricalMeasure y (Nat.pos_of_ne_zero (NeZero.ne n))
  set P := efronCompMeasure y f τ
  set M := multiplierMatrix (multiplierNetData y f τ)
  have hc := measurable_centredNetVec y hfm τ
  have mpD := measurePreserving_efronComp_draw y f τ
  have mpG := measurePreserving_efronComp_gauss y f τ
  have mpE := measurePreserving_efronComp_eval y f τ
  have hdraw : ∀ i {g : S → ℝ}, Measurable g →
      ∫ ω, g (ω i).1 ∂P = (n : ℝ)⁻¹ * ∑ m, g (y m) := fun i g hg => by
    rw [integral_comp_eq_of_measurePreserving (mpD i) hg.aestronglyMeasurable,
      integral_empiricalMeasure y hg]
  have hgauss : ∀ i {g : (Fin p → ℝ) → ℝ}, Continuous g →
      ∫ ω, g (ω i).2 ∂P = ∫ e, g (M *ᵥ e) ∂gaussPi (Fin n) := fun i g hg => by
    rw [integral_comp_eq_of_measurePreserving (mpG i) hg.aestronglyMeasurable, efronGaussLaw,
      integral_map (continuous_mulVec _).aemeasurable hg.aestronglyMeasurable]
  have hMM : ∀ j k, ∫ e, (M *ᵥ e) j * (M *ᵥ e) k ∂gaussPi (Fin n) = (M * M.transpose) j k :=
    fun j k => integral_mulVec_mul_mulVec M j k
  refine ⟨fun i => hc.comp (measurable_fst.comp (measurable_pi_apply i)),
    fun i => measurable_snd.comp (measurable_pi_apply i), ?_, fun i => ?_, fun i => ?_,
    fun i j => ?_, fun i j => ?_, fun i j k => ?_, fun i j k => ?_, fun i j k => ?_,
    fun i j => ?_⟩
  · exact iIndepFun_pi (μ := fun _ : Fin n => (empiricalMeasure y).prod (efronGaussLaw y f τ))
      (X := fun _ (q : S × (Fin p → ℝ)) => (centredNetVec y f τ q.1, q.2))
      fun _ => ((hc.comp measurable_fst).prodMk measurable_snd).aemeasurable
  · refine ⟨(mpG i).measurable.aemeasurable, ?_⟩
    rw [show efronGaussVec (S := S) (n := n) (p := p) i = fun ω => (ω i).2 from rfl, (mpG i).map_eq,
      efronGaussLaw]
    exact isGaussian_map_mulVec M
  · exact (mpD i).integrable_comp_of_integrable (g := fun z => ‖centredNetVec y f τ z‖ ^ 3)
      (integrable_empiricalMeasure y ((hc.norm).pow_const 3))
  · show ∫ ω, centredNetVec y f τ (ω i).1 j ∂P = 0
    rw [hdraw i (g := fun z => centredNetVec y f τ z j) ((measurable_pi_apply j).comp hc),
      sum_centredNetVec, mul_zero]
  · show ∫ ω, (ω i).2 j ∂P = 0
    rw [integral_comp_eq_of_measurePreserving (mpG i) (g := fun w => w j)
      (continuous_apply j).aestronglyMeasurable, efronGaussLaw]
    exact integral_map_mulVec_coord M j
  · show ∫ ω, centredNetVec y f τ (ω i).1 j * (ω i).2 k ∂P = 0
    rw [integral_comp_eq_of_measurePreserving (mpE i)
      (g := fun q : S × (Fin p → ℝ) => centredNetVec y f τ q.1 j * q.2 k)
      ((((measurable_pi_apply j).comp hc).comp measurable_fst).mul
        ((measurable_pi_apply k).comp measurable_snd)).aestronglyMeasurable,
      integral_prod_mul (fun z => centredNetVec y f τ z j) (fun w : Fin p → ℝ => w k),
      efronGaussLaw, integral_map_mulVec_coord M k, mul_zero]
  · show ∫ ω, (ω i).2 j * (ω i).2 k ∂P = ∫ ω, centredNetVec y f τ (ω i).1 j
      * centredNetVec y f τ (ω i).1 k ∂P
    rw [hgauss i (g := fun w => w j * w k) (by fun_prop), hMM,
      hdraw i (g := fun z => centredNetVec y f τ z j * centredNetVec y f τ z k)
        (((measurable_pi_apply j).comp hc).mul ((measurable_pi_apply k).comp hc)),
      multiplierMatrix_mul_transpose]
    rfl
  · show ∫ ω, (ω i).2 j * (ω i).2 k ∂P = _
    rw [hgauss i (g := fun w => w j * w k) (by fun_prop), hMM]
  · show ∫ ω, |centredNetVec y f τ (ω i).1 j| ^ 3 ∂P = _
    rw [hdraw i (g := fun z => |centredNetVec y f τ z j| ^ 3)
      ((continuous_abs.measurable.comp ((measurable_pi_apply j).comp hc)).pow_const 3)]
    rfl

end CouplingSpace

/-! ### Comparison of the net maxima given the data -/

section NetComparison

variable {S : Type*} [MeasurableSpace S] {T : Type*} {n p : ℕ} [NeZero n]

/-- The bootstrap tail moment on the coupling space is the data-level `M_X`. -/
lemma tailMoment_efronDrawVec (y : Fin n → S) {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (τ : Fin p → T) (T₀ : ℝ) :
    tailMoment (efronCompMeasure y f τ) (efronDrawVec y f τ) T₀ = efronTailX y f τ T₀ := by
  have hc := measurable_centredNetVec y hfm τ
  set g : (Fin p → ℝ) → ℝ := {z : Fin p → ℝ | T₀ < ‖z‖}.indicator fun z => ‖z‖ ^ 3 with hg
  have hgm : Measurable g :=
    (measurable_norm.pow_const 3).indicator (measurableSet_lt measurable_const measurable_norm)
  have hterm : ∀ i, ∫ ω in {ω | T₀ < ‖efronDrawVec y f τ i ω‖},
      ‖efronDrawVec y f τ i ω‖ ^ 3 ∂efronCompMeasure y f τ = efronTailX y f τ T₀ := by
    intro i
    have hXm : Measurable (efronDrawVec y f τ i) := hc.comp (measurable_fst.comp
      (measurable_pi_apply i))
    rw [← integral_indicator (measurableSet_lt measurable_const hXm.norm)]
    have e : {ω | T₀ < ‖efronDrawVec y f τ i ω‖}.indicator (fun ω => ‖efronDrawVec y f τ i ω‖ ^ 3)
        = fun ω => g (centredNetVec y f τ (ω i).1) := by
      funext ω
      simp only [hg, Set.indicator_apply, mem_ofPred_eq]
      rfl
    rw [e]
    exact (integral_comp_eq_of_measurePreserving (measurePreserving_efronComp_draw y f τ i)
      (g := g ∘ centredNetVec y f τ) (hgm.comp hc).aestronglyMeasurable).trans
      (integral_empiricalMeasure y (hgm.comp hc))
  unfold tailMoment
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_mul]

/-- The Gaussian tail moment on the coupling space is `M_Y`. -/
lemma tailMoment_efronGaussVec (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T) (T₀ : ℝ) :
    tailMoment (efronCompMeasure y f τ) (efronGaussVec (S := S) (n := n) (p := p)) T₀
      = efronTailY y f τ T₀ := by
  set g : (Fin p → ℝ) → ℝ := {z : Fin p → ℝ | T₀ < ‖z‖}.indicator fun z => ‖z‖ ^ 3 with hg
  have hgm : Measurable g :=
    (measurable_norm.pow_const 3).indicator (measurableSet_lt measurable_const measurable_norm)
  have hterm : ∀ i, ∫ ω in {ω | T₀ < ‖efronGaussVec (S := S) (n := n) (p := p) i ω‖},
      ‖efronGaussVec (S := S) (n := n) (p := p) i ω‖ ^ 3 ∂efronCompMeasure y f τ
      = efronTailY y f τ T₀ := by
    intro i
    have hYm : Measurable (efronGaussVec (S := S) (n := n) (p := p) i) :=
      measurable_snd.comp (measurable_pi_apply i)
    rw [← integral_indicator (measurableSet_lt measurable_const hYm.norm)]
    have e : {ω | T₀ < ‖efronGaussVec (S := S) (n := n) (p := p) i ω‖}.indicator
        (fun ω => ‖efronGaussVec (S := S) (n := n) (p := p) i ω‖ ^ 3) = fun ω => g (ω i).2 := by
      funext ω
      simp only [hg, Set.indicator_apply, mem_ofPred_eq]
      rfl
    rw [e]
    exact integral_comp_eq_of_measurePreserving (measurePreserving_efronComp_gauss y f τ i)
      hgm.aestronglyMeasurable
  unfold tailMoment
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_mul]

omit [NeZero n] in
lemma measurable_efronBootProc (y : Fin n → S) {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (t : T) : Measurable (efronBootProc y f t) :=
  (Finset.measurable_sum _ fun i _ =>
    ((hfm t).comp (measurable_pi_apply i)).sub_const _).const_mul _

omit [NeZero n] in
lemma measurableSet_efronNetMax_mem [NeZero p] (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (c : T → ℝ) (τ : Fin p → T) {C : Set ℝ} (hC : MeasurableSet C) :
    MeasurableSet {z : Fin n → S | shiftedNetMax c (fun t => efronBootProc y f t z) τ ∈ C} := by
  simp only [shiftedNetMax_eq_vmax]
  exact (continuous_vmax.measurable.comp ((Measurable.of_eval fun j =>
    measurable_efronBootProc y hfm (τ j)).add_const _)) hC

omit [MeasurableSpace S] [NeZero n] in
/-- The net values of the bootstrap process at the draws of the coupling space. -/
lemma normSum_efronDrawVec (y : Fin n → S) (f : T → S → ℝ) (τ : Fin p → T)
    (ω : Fin n → S × (Fin p → ℝ)) :
    normSum (efronDrawVec y f τ) ω = fun j => efronBootProc y f (τ j) fun i => (ω i).1 := by
  funext j
  rw [normSum_apply]
  rfl

/-- Probabilities of the bootstrap net maximum, transported from the coupling space. -/
lemma measureReal_efronNetMax_eq [NeZero p] (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (c : T → ℝ) (τ : Fin p → T) {C : Set ℝ} (hC : MeasurableSet C) :
    (efronCompMeasure y f τ).real {ω | vmax (normSum (efronDrawVec y f τ) ω
        + fun j => c (τ j)) ∈ C}
      = (efronLaw y).real {z | shiftedNetMax c (fun t => efronBootProc y f t z) τ ∈ C} := by
  have hset : {ω | vmax (normSum (efronDrawVec y f τ) ω + fun j => c (τ j)) ∈ C}
      = (fun (ω : Fin n → S × (Fin p → ℝ)) i => (ω i).1) ⁻¹'
        {z | shiftedNetMax c (fun t => efronBootProc y f t z) τ ∈ C} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, shiftedNetMax_eq_vmax, normSum_efronDrawVec]
  rw [hset, (measurePreserving_efronComp_draws y f τ).measureReal_preimage
    (measurableSet_efronNetMax_mem y hfm c τ hC).nullMeasurableSet]

/-- Probabilities of the Gaussian net maximum on the coupling space are those of the multiplier
net maximum. -/
lemma measureReal_efronGaussNetMax_eq [NeZero p] (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (c : T → ℝ) (τ : Fin p → T) {C : Set ℝ} (hC : MeasurableSet C) :
    (efronCompMeasure y f τ).real {ω | vmax (normSum (efronGaussVec (S := S) (n := n) (p := p)) ω
        + fun j => c (τ j)) ∈ C}
      = (gaussPi (Fin n)).real
          {e | shiftedNetMax c (fun t => multiplierProc y f t e) τ ∈ C} := by
  have := isProbabilityMeasure_efronCompMeasure y f τ
  obtain ⟨-, hY, hind, hG, -, -, hY1, -, -, hYM, -⟩ := efronComp_hypotheses y hfm τ
  set M := multiplierMatrix (multiplierNetData y f τ)
  have hindY : iIndepFun (efronGaussVec (S := S) (n := n) (p := p)) (efronCompMeasure y f τ) :=
    hind.comp (fun _ q => q.2) fun _ => measurable_snd
  have hB : ∀ j k, (M * M.transpose) j k = (n : ℝ)⁻¹ * ∑ i, ∫ ω,
      efronGaussVec (S := S) (n := n) (p := p) i ω j * efronGaussVec i ω k
        ∂efronCompMeasure y f τ := fun j k => by
    simp only [hYM, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_mul]
  have hmeas : MeasurableSet {w : Fin p → ℝ | vmax (w + fun j => c (τ j)) ∈ C} :=
    (continuous_vmax.measurable.comp (measurable_id.add_const _)) hC
  have h1 := map_measureReal_apply (μ := efronCompMeasure y f τ) (measurable_normSum hY) hmeas
  rw [map_normSum_eq_map_mulVec hY hindY hG hY1 M hB,
    map_measureReal_apply (continuous_mulVec M).measurable hmeas] at h1
  refine h1.symm.trans (congrArg (gaussPi (Fin n)).real ?_)
  ext e
  show vmax (M *ᵥ e + fun j => c (τ j)) ∈ C ↔ shiftedNetMax c _ τ ∈ C
  rw [shiftedNetMax_multiplierProc]

/-- `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ L` on the coupling space when `L` bounds the data-level third moments. -/
lemma efronComp_third_le (y : Fin n → S) {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (τ : Fin p → T) {L : ℝ} (hL : ∀ j, (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ L)
    (j : Fin p) :
    (n : ℝ)⁻¹ * ∑ i, ∫ ω, |efronDrawVec y f τ i ω j| ^ 3 ∂efronCompMeasure y f τ ≤ L := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hX3⟩ := efronComp_hypotheses y hfm τ
  simp only [hX3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_mul]
  exact hL j

/-- **Comparison of the bootstrap and multiplier net maxima, given the data** ([CCK16],
Theorem 3.1, p. 3638, applied given the data as in the proof of Theorem 2.3, Step 3,
pp. 3645–3646). For data `y`, a class of measurable functions, a shift `c`, a net
`τ : Fin p → T`, `L ≥ maxⱼ n⁻¹ ∑ₘ |xₘⱼ|³` (`xₘ` the centred net data), `δ > 0` and every closed
`C ⊆ ℝ`, with `ℓ = max(1, log p)` and `T₀ = δ√n/(3ℓ)`,
`P*(maxⱼ (c + 𝔾ₙ*)(τ j) ∈ C) ≤ P_e(maxⱼ (c + 𝔾ₙᵉ)(τ j) ∈ C^{4δ})`
`  + C₈ ℓ²/(δ³√n) ((1 + 12√3) L + M_X + M_Y)`.
[CCK16]'s Step 3 has `C(bσ²Kₙ²/(δ³n^{1/2}) + b³Kₙ³/(δ³γ^{3/q}n^{3/2−3/q}) + 1/n)` after
bounding `Lₙ`, `M_{n,X}`, `M_{n,Y}` on the event `E`; here these quantities are left explicit.
Non-vacuity: through `efronSup_coord_example`. -/
theorem measureReal_efronNetMax_mem_le [NeZero p] (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (c : T → ℝ) (τ : Fin p → T) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ L) {δ : ℝ} (hδ : 0 < δ)
    {C : Set ℝ} (hC : IsClosed C) :
    (efronLaw y).real {z | shiftedNetMax c (fun t => efronBootProc y f t z) τ ∈ C}
      ≤ (gaussPi (Fin n)).real {e | shiftedNetMax c (fun t => multiplierProc y f t e) τ
          ∈ cthickening (4 * δ) C}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * L + efronTailX y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + efronTailY y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) := by
  have := isProbabilityMeasure_efronCompMeasure y f τ
  obtain ⟨hX, hY, hind, hG, hX3, hX1, hY1, hXY, hYY, -, -⟩ := efronComp_hypotheses y hfm τ
  have key := measureReal_vmax_normSum_add_mem_le_gaussian (Nat.pos_of_ne_zero (NeZero.ne n))
    hX hY hind hG hX3 hX1 hY1 hXY hYY (efronComp_third_le y hfm τ hL) hδ (fun j => c (τ j)) C
  rw [measureReal_efronNetMax_eq y hfm c τ hC.measurableSet,
    measureReal_efronGaussNetMax_eq y hfm c τ isClosed_cthickening.measurableSet,
    tailMoment_efronDrawVec y hfm τ, tailMoment_efronGaussVec y f τ] at key
  exact key

/-- **The reverse comparison** (multiplier net maximum against the bootstrap net maximum, given
the data; [CCK16], Theorem 3.1, p. 3638, with the roles of `X` and `Y` exchanged, which its
proof allows): under the hypotheses of `measureReal_efronNetMax_mem_le`, for every closed `C`,
`P_e(maxⱼ (c + 𝔾ₙᵉ)(τ j) ∈ C) ≤ P*(maxⱼ (c + 𝔾ₙ*)(τ j) ∈ C^{4δ})`
`  + C₈ ℓ²/(δ³√n) ((1 + 12√3) L + M_X + M_Y)`. Non-vacuity: its hypotheses are those of
`measureReal_efronNetMax_mem_le` (see `efronSup_coord_example`). -/
theorem measureReal_multiplierNetMax_mem_le_efron [NeZero p] (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (c : T → ℝ) (τ : Fin p → T) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ L) {δ : ℝ} (hδ : 0 < δ)
    {C : Set ℝ} (hC : IsClosed C) :
    (gaussPi (Fin n)).real {e | shiftedNetMax c (fun t => multiplierProc y f t e) τ ∈ C}
      ≤ (efronLaw y).real {z | shiftedNetMax c (fun t => efronBootProc y f t z) τ
          ∈ cthickening (4 * δ) C}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * L + efronTailX y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + efronTailY y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))) := by
  have := isProbabilityMeasure_efronCompMeasure y f τ
  obtain ⟨hX, hY, hind, hG, hX3, hX1, hY1, hXY, hYY, -, -⟩ := efronComp_hypotheses y hfm τ
  have hL' := efronComp_third_le y hfm τ hL
  have hindswap : iIndepFun (fun i ω => (efronGaussVec (S := S) (n := n) (p := p) i ω,
      efronDrawVec y f τ i ω)) (efronCompMeasure y f τ) :=
    hind.comp (fun _ q => (q.2, q.1)) fun _ => measurable_swap
  have hY3 : ∀ i, Integrable (fun ω => ‖efronGaussVec (S := S) (n := n) (p := p) i ω‖ ^ 3)
      (efronCompMeasure y f τ) := fun i =>
    ((hG i).memLp (p := ((3 : ℕ) : ℝ≥0∞)) (by simp)).integrable_norm_pow (by norm_num)
  have hYX : ∀ i j k, ∫ ω, efronGaussVec (S := S) (n := n) (p := p) i ω j
      * efronDrawVec y f τ i ω k ∂efronCompMeasure y f τ = 0 := fun i j k => by
    simpa only [mul_comm] using hXY i k j
  have hLs : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |efronGaussVec (S := S) (n := n) (p := p) i ω j| ^ 3
      ∂efronCompMeasure y f τ + ∫ ω, |efronDrawVec y f τ i ω j| ^ 3 ∂efronCompMeasure y f τ)
      ≤ (1 + 12 * √3) * L := fun j => by
    have h3 := HighDimCLTRateApplications.thirdMoment_le_of_gaussCopy hX hY hY hG
      (fun i => rfl) hX3 hY1 hYY hL' j
    refine le_trans ?_ h3
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      (inv_nonneg.2 (Nat.cast_nonneg _))
    have : 0 ≤ ∫ ω, |efronGaussVec (S := S) (n := n) (p := p) i ω j| ^ 3
        ∂efronCompMeasure y f τ := integral_nonneg fun ω => by positivity
    linarith
  have key := measureReal_vmax_normSum_add_mem_le_stein_rate (Nat.pos_of_ne_zero (NeZero.ne n))
    hY hX hindswap hY3 hX3 hY1 hX1 hYX (fun i j k => hYY i j k) hLs hδ (fun j => c (τ j)) C
  rw [measureReal_efronGaussNetMax_eq y hfm c τ hC.measurableSet,
    measureReal_efronNetMax_eq y hfm c τ isClosed_cthickening.measurableSet,
    tailMoment_efronDrawVec y hfm τ, tailMoment_efronGaussVec y f τ] at key
  refine key.trans (le_of_eq ?_)
  ring

end NetComparison

/-! ### [CCK16], Theorem 2.3 given the data -/

section Suprema

variable {S : Type*} [MeasurableSpace S] {T : Type*} {n p : ℕ} [NeZero n] [NeZero p]

/-- **[CCK16], Theorem 2.3 in the form (22), given the data** (p. 3637; proof pp. 3644–3646,
(23)–(24) and Steps 1–4). Fix data `y₁, …, yₙ`, a class `f : T → S → ℝ` of measurable
functions, a shift `c`, a net `τ : Fin p → T` with projection `pr`, `|c t − c (τ (pr t))| ≤ ε`,
and `L ≥ maxⱼ n⁻¹ ∑ₘ |xₘⱼ|³`. Let `D*(y*) ≥ sup_t |𝔾ₙ* f_t − 𝔾ₙ* f_{τ (pr t)}|` with
`P*(D* > r₁) ≤ ρ₁` and `D(e) ≥ sup_t |𝔾ₙᵉ f_t − 𝔾ₙᵉ f_{τ (pr t)}|` with `P_e(D > r₂) ≤ ρ₂`
(for VC-type classes, `CCKBootstrapModulus.measureReal_multiplierModulus_gt_le_of_isVCType`
gives `ρ₂`). Then for `δ > 0` and every set `A ⊆ ℝ`, with `ℓ = max(1, log p)`,
`T₀ = δ√n/(3ℓ)`,
`P*(Z* ∈ A) ≤ P_e(Zᵉ ∈ A^{2ε + r₁ + r₂ + 4δ}) + C₈ ℓ²/(δ³√n) ((1 + 12√3) L + M_X + M_Y)`
`  + ρ₁ + ρ₂`.
No measurability of the suprema and no countability of `T` is needed. Non-vacuity:
`efronSup_coord_example`. -/
theorem measureReal_efronSup_mem_le (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ L)
    {D : (Fin n → S) → ℝ}
    (hD : ∀ z t, |efronBootProc y f t z - efronBootProc y f (τ (pr t)) z| ≤ D z)
    {D' : (Fin n → ℝ) → ℝ}
    (hD' : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ D' e)
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hρ₁ : (efronLaw y).real {z | r₁ < D z} ≤ ρ₁)
    (hρ₂ : (gaussPi (Fin n)).real {e | r₂ < D' e} ≤ ρ₂) {δ : ℝ} (hδ : 0 < δ) (A : Set ℝ) :
    (efronLaw y).real {z | shiftedSup c (fun t => efronBootProc y f t z) ∈ A}
      ≤ (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e)
          ∈ cthickening (2 * ε + r₁ + r₂ + 4 * δ) A}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * L + efronTailX y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + efronTailY y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p))))
        + ρ₁ + ρ₂ := by
  have := isProbabilityMeasure_efronLaw y
  exact measureReal_shiftedSup_mem_le_of_shiftedNetMax (P := efronLaw y) (Q := gaussPi (Fin n))
    (U := fun z t => efronBootProc y f t z) (V := fun e t => multiplierProc y f t e) hc
    (by positivity) (fun C hC => measureReal_efronNetMax_mem_le y hfm c τ hL hδ hC) hD hD' hr₁
    hr₂ hρ₁ hρ₂ A

/-- **The reverse inequality of [CCK16], Theorem 2.3, given the data**: under the hypotheses of
`measureReal_efronSup_mem_le`, for every set `A ⊆ ℝ`,
`P_e(Zᵉ ∈ A) ≤ P*(Z* ∈ A^{2ε + r₂ + r₁ + 4δ}) + C₈ ℓ²/(δ³√n) ((1 + 12√3) L + M_X + M_Y)`
`  + ρ₂ + ρ₁`. Non-vacuity: its hypotheses are those of `measureReal_efronSup_mem_le`, satisfied
in `efronSup_coord_example`. -/
theorem measureReal_multiplierSup_mem_le_efron (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ L)
    {D : (Fin n → S) → ℝ}
    (hD : ∀ z t, |efronBootProc y f t z - efronBootProc y f (τ (pr t)) z| ≤ D z)
    {D' : (Fin n → ℝ) → ℝ}
    (hD' : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ D' e)
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hρ₁ : (efronLaw y).real {z | r₁ < D z} ≤ ρ₁)
    (hρ₂ : (gaussPi (Fin n)).real {e | r₂ < D' e} ≤ ρ₂) {δ : ℝ} (hδ : 0 < δ) (A : Set ℝ) :
    (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ A}
      ≤ (efronLaw y).real {z | shiftedSup c (fun t => efronBootProc y f t z)
          ∈ cthickening (2 * ε + r₂ + r₁ + 4 * δ) A}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * L + efronTailX y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + efronTailY y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p))))
        + ρ₂ + ρ₁ := by
  have := isProbabilityMeasure_efronLaw y
  exact measureReal_shiftedSup_mem_le_of_shiftedNetMax (P := gaussPi (Fin n)) (Q := efronLaw y)
    (U := fun e t => multiplierProc y f t e) (V := fun z t => efronBootProc y f t z) hc
    (by positivity) (fun C hC => measureReal_multiplierNetMax_mem_le_efron y hfm c τ hL hδ hC)
    hD' hD hr₂ hr₁ hρ₂ hρ₁ A

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The empirical bootstrap against the Gaussian supremum in Kolmogorov distance, given the
data** ([CCK16], Theorems 2.2–2.3, p. 3637, with Remark 2.3 and Lemma 2.1, p. 3637). Under the
hypotheses of `measureReal_efronSup_mem_le` (bootstrap modulus `r₁`, `ρ₁`; multiplier modulus
`r₂`, `ρ₂`; smoothing `δ`) and of `CCKBootstrap.measureReal_multiplierSup_mem_le` (a process
`G` on `(Ω', Q)` with net marginal `N(0, BBᵀ)`, covariance error `Δ`, Gaussian modulus `r₃`,
`ρ₃`; smoothing `δ'`), let `d = (2ε + r₁ + r₂ + 4δ) + (2ε + r₂ + r₃ + δ')` and suppose
`Q(Z̃ ≤ s + d) − Q(Z̃ ≤ s) ≤ η` for every `s` (for a Gaussian process this is supplied by
`CCKBootstrapModulus.measureReal_shiftedSup_Ioc_le` and
`CCKBootstrapModulus.measureReal_le_add_sub_le`, [CCK16], Lemma 2.2). Then for every `s`,
`|P*(Z* ≤ s) − Q(Z̃ ≤ s)| ≤ η + E* + C ℓ Δ/δ'² + ρ₁ + 2ρ₂ + ρ₃`, where
`E* = C₈ ℓ²/(δ³√n) ((1 + 12√3) L + M_X + M_Y)` and `C = gaussCompConst`.

Non-vacuity: no joint example is formalized; the hypotheses are those of
`measureReal_efronSup_mem_le` (`efronSup_coord_example`), of
`CCKBootstrap.measureReal_multiplierSup_mem_le` (`CCKBootstrap.multiplier_vmax_mem_le_example`)
and of the anti-concentration inequality (`CCKBootstrapModulus.gaussianReal_Ioc_le_example`,
`CCKBootstrapModulus.multiplierSup_coord_example`). -/
theorem abs_measureReal_efronSup_sub_le (y : Fin n → S) {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y f τ m j| ^ 3 ≤ L)
    {D : (Fin n → S) → ℝ}
    (hD : ∀ z t, |efronBootProc y f t z - efronBootProc y f (τ (pr t)) z| ≤ D z)
    {D' : (Fin n → ℝ) → ℝ}
    (hD' : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e| ≤ D' e)
    {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hρ₁ : (efronLaw y).real {z | r₁ < D z} ≤ ρ₁)
    (hρ₂ : (gaussPi (Fin n)).real {e | r₂ < D' e} ≤ ρ₂) {δ : ℝ} (hδ : 0 < δ)
    (B : Matrix (Fin p) κ ℝ) {Δ : ℝ}
    (hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
      - (B * B.transpose) j k| ≤ Δ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    {D'' : Ω' → ℝ} (hD'' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D'' ω')
    {r₃ ρ₃ : ℝ} (hr₃ : 0 ≤ r₃) (hρ₃ : Q.real {ω' | r₃ < D'' ω'} ≤ ρ₃) {δ' : ℝ} (hδ' : 0 < δ')
    {η : ℝ} (hac : ∀ s, Q.real {ω' | shiftedSup c (G ω') ≤ s
        + ((2 * ε + r₁ + r₂ + 4 * δ) + (2 * ε + r₂ + r₃ + δ'))}
      - Q.real {ω' | shiftedSup c (G ω') ≤ s} ≤ η) (s : ℝ) :
    |(efronLaw y).real {z | shiftedSup c (fun t => efronBootProc y f t z) ≤ s}
        - Q.real {ω' | shiftedSup c (G ω') ≤ s}|
      ≤ η + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * L + efronTailX y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + efronTailY y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p))))
        + gaussCompConst * max 1 (Real.log p) * Δ / δ' ^ 2 + ρ₁ + 2 * ρ₂ + ρ₃ := by
  have := isProbabilityMeasure_efronLaw y
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  set d₁ := 2 * ε + r₁ + r₂ + 4 * δ with hd₁
  set d₂ := 2 * ε + r₂ + r₃ + δ' with hd₂
  have hd₁0 : 0 ≤ d₁ := by positivity
  have hd₂0 : 0 ≤ d₂ := by positivity
  set E := steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
    * ((1 + 12 * √3) * L + efronTailX y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
      + efronTailY y f τ (δ * √(n : ℝ) / (3 * max 1 (Real.log p))))
  set E' := gaussCompConst * max 1 (Real.log p) * Δ / δ' ^ 2
  -- upper bound
  have u1 := measureReal_efronSup_mem_le y hfm hc hL hD hD' hr₁ hr₂ hρ₁ hρ₂ hδ (Iic s)
  have u2 : (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e)
      ∈ cthickening d₁ (Iic s)}
      ≤ (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e)
        ∈ Iic (s + d₁)} :=
    measureReal_mono fun e he => cthickening_Iic_subset hd₁0 s he
  have u3 := measureReal_multiplierSup_mem_le y f hc B hΔ hGm hGlaw hD' hD'' hr₂ hr₃ hρ₂ hρ₃
    hδ' (Iic (s + d₁))
  have u4 : Q.real {ω' | shiftedSup c (G ω') ∈ cthickening d₂ (Iic (s + d₁))}
      ≤ Q.real {ω' | shiftedSup c (G ω') ≤ s + (d₁ + d₂)} :=
    measureReal_mono fun ω' hω => by
      have := cthickening_Iic_subset hd₂0 (s + d₁) hω
      show shiftedSup c (G ω') ≤ s + (d₁ + d₂)
      have h' : shiftedSup c (G ω') ≤ s + d₁ + d₂ := this
      linarith
  have u5 := hac s
  -- lower bound
  have l1 := measureReal_gaussianSup_mem_le_multiplier y f hc B hΔ hGm hGlaw hD' hD'' hr₂ hr₃
    hρ₂ hρ₃ hδ' (Iic (s - (d₁ + d₂)))
  have l2 : (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e)
      ∈ cthickening (2 * ε + r₃ + r₂ + δ') (Iic (s - (d₁ + d₂)))}
      ≤ (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e)
        ∈ Iic (s - d₁)} :=
    measureReal_mono fun e he => by
      have := cthickening_Iic_subset (by positivity : 0 ≤ 2 * ε + r₃ + r₂ + δ') _ he
      show shiftedSup c (fun t => multiplierProc y f t e) ≤ s - d₁
      have h' : shiftedSup c (fun t => multiplierProc y f t e)
          ≤ s - (d₁ + d₂) + (2 * ε + r₃ + r₂ + δ') := this
      linarith
  have l3 := measureReal_multiplierSup_mem_le_efron y hfm hc hL hD hD' hr₁ hr₂ hρ₁ hρ₂ hδ
    (Iic (s - d₁))
  have l4 : (efronLaw y).real {z | shiftedSup c (fun t => efronBootProc y f t z)
      ∈ cthickening (2 * ε + r₂ + r₁ + 4 * δ) (Iic (s - d₁))}
      ≤ (efronLaw y).real {z | shiftedSup c (fun t => efronBootProc y f t z) ≤ s} :=
    measureReal_mono fun z hz => by
      have := cthickening_Iic_subset (by positivity : 0 ≤ 2 * ε + r₂ + r₁ + 4 * δ) _ hz
      show shiftedSup c (fun t => efronBootProc y f t z) ≤ s
      have h' : shiftedSup c (fun t => efronBootProc y f t z)
          ≤ s - d₁ + (2 * ε + r₂ + r₁ + 4 * δ) := this
      linarith
  have l5 := hac (s - (d₁ + d₂))
  rw [sub_add_cancel] at l5
  have e1 : {z | shiftedSup c (fun t => efronBootProc y f t z) ∈ Iic s}
      = {z | shiftedSup c (fun t => efronBootProc y f t z) ≤ s} := rfl
  have e2 : {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Iic (s + d₁)}
      = {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Iic (s + d₁)} := rfl
  have e3 : {ω' | shiftedSup c (G ω') ∈ Iic (s - (d₁ + d₂))}
      = {ω' | shiftedSup c (G ω') ≤ s - (d₁ + d₂)} := rfl
  rw [e1] at u1
  rw [e3] at l1
  rw [abs_le]
  constructor <;> linarith

end Suprema

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `measureReal_efronSup_mem_le`** ([CCK16], Theorem 2.3 given the data): the
class of coordinate projections `f_t(z) = z t` on `ℝᵖ` (`T = Fin p`, the net is all of `T`, so
the shift and both moduli vanish), arbitrary data `y₁, …, yₙ ∈ ℝᵖ` (`n ≥ 1`) and
`L = maxⱼ n⁻¹ ∑ₘ |xₘⱼ|³` (as a sum over `j`): for every `δ > 0` and every `A ⊆ ℝ`,
`P*(maxⱼ 𝔾ₙ* f_j ∈ A) ≤ P_e(maxⱼ 𝔾ₙᵉ f_j ∈ A^{4δ}) + C₈ ℓ²/(δ³√n) ((1 + 12√3) L + M_X + M_Y)`.
For fixed bounded data the error tends to `0` as `n → ∞` (not formalized). -/
theorem efronSup_coord_example {n p : ℕ} [NeZero n] [NeZero p] (y : Fin n → Fin p → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (A : Set ℝ) :
    (efronLaw y).real {z | shiftedSup (fun _ => (0 : ℝ))
        (fun t => efronBootProc y (fun t z => z t) t z) ∈ A}
      ≤ (gaussPi (Fin n)).real {e | shiftedSup (fun _ => (0 : ℝ))
          (fun t => multiplierProc y (fun t z => z t) t e) ∈ cthickening (2 * 0 + 0 + 0 + 4 * δ) A}
        + steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3)
              * (∑ j, (n : ℝ)⁻¹ * ∑ m, |multiplierNetData y (fun t z => z t) id m j| ^ 3)
            + efronTailX y (fun t z => z t) id (δ * √(n : ℝ) / (3 * max 1 (Real.log p)))
            + efronTailY y (fun t z => z t) id (δ * √(n : ℝ) / (3 * max 1 (Real.log p))))
        + 0 + 0 := by
  refine measureReal_efronSup_mem_le (T := Fin p) (τ := id) (pr := id) (D := fun _ => 0)
    (D' := fun _ => 0) y (fun t => measurable_pi_apply t) (fun _ => by simp) (fun j => ?_)
    (fun _ _ => by simp) (fun _ _ => by simp) le_rfl le_rfl (by simp) (by simp) hδ A
  exact Finset.single_le_sum (f := fun j => (n : ℝ)⁻¹ * ∑ m,
    |multiplierNetData y (fun t z => z t) id m j| ^ 3)
    (fun _ _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => by positivity)) (Finset.mem_univ j)

end Examples

end CCKEmpiricalBootstrap
end EmpiricalProcess
