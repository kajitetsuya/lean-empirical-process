/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.EnvelopeEfronExact
import EmpiricalProcess.SupremumCoupling.PopulationNet
import EmpiricalProcess.SupremumCoupling.PopulationModulus

/-!
# [CCK16], Theorem 2.3, with the paper's complexity, (11) and `γ = γₙ → 0`

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Theorem 2.3 (p. 3637); Remark 2.1
  (p. 3636); Step 1 and display (11) of the proof of Theorem 2.1 (p. 3639).

## Main results

The setting and notation are those of `SupremumCoupling`: data i.i.d. `μ`, a countable
VC-type class `{f_t}` with envelope `F`, `P|F|^q ≤ b^q`, the moment conditions of [CCK16], (C),
`q ≥ 3`, `Z* = sup_t (c t + 𝔾*ₙ f_t)` the empirical bootstrap supremum, and `δₙ⁽³⁾`
(`SupremumCoupling.efronCouplingRate`).

1. **No condition `etaConst · L ≤ n`** (`exists_efronSup_coupled_efronCouplingRate_of_cube_le`): the
   rate form of Theorem 2.3 under `L³ ≤ n` only, with `10/n` replaced by `(10 + etaConst²)/n`
   (`efronSmallSampleConst`); the probability bound is `C₆ (γ + 1/n) + ρ₂` with `C₆` depending
   only on `q`.
2. **The paper's complexity `Kₙ`** (`exists_efronSup_coupled_vcComplexity`): with `A ≥ e`, `v ≥ 1`,
   `0 < σ ≤ b`, a finite `η`-net of the shift (`m = N_B(η)`), and `(34 Kₙ)³ ≤ n`, a net with
   `L ≤ 34 Kₙ` is constructed (`SupremumCoupling.exists_supremumNet`) and the coupling holds with
   radius `8η + r₂ + C₅ δₙ⁽³⁾(34 Kₙ)`; `δₙ⁽³⁾(34 Kₙ) ≤ 34 δₙ⁽³⁾(Kₙ)` (`efronCouplingRate_mul_le`).
3. **With (11)** (`exists_efronSup_coupled_vcComplexity_gauss`): for a centered Gaussian process `G`
   with `Var(G s − G t) ≤ ‖f s − f t‖²_{μ,2}` and bounded paths, the Gaussian modulus is bounded
   by `SupremumCoupling.measureReal_gaussModulus_gt_vcComplexity_le`, giving
   `P(|Z* − W| > 8η + (5 K₀ + 2) b √(Kₙ/n) + 2 C δₙ⁽³⁾(34 Kₙ))`
   `  ≤ (4 + K(1, q/3)) γ + (10 + etaConst²)/n + 1/n`.
4. **`γ = γₙ → 0`** (`gammaSeq`, `tendsto_efronCouplingRate_gammaSeq`,
   `tendsto_efronSup_coupled_example`): with `γₙ = n^{-1/20}`, in the standard Gaussian example
   with the unbounded envelope `|x|`, `|Z*ₙ − Wₙ| → 0` in probability.
5. **Non-vacuity** (`exists_efronSup_coupled_vcComplexity_example`,
   `exists_efronSup_coupled_vcComplexity_gauss_example`): the class `f_k(x) = x/(k + 1)` under
   standard Gaussian data with `(A, v) = (6, 1)`, `q = 8`, and the Gaussian process `G_k = θ_k ξ`.

## Deviations from [CCK16]

* The net has radii `b n^{-1/2}` (class) and `2η` (shift) and the complexity bound is
  `L ≤ 34 Kₙ`; the theorem is stated under `(34 Kₙ)³ ≤ n` instead of `Kₙ³ ≤ n`, and `C₅` becomes
  `68 efronTailRateConst` after `efronCouplingRate_mul_le`.
* The bound (11) is used with scale `b`, radius `b/√n` and probability `1/n`.
* The Gaussian process is required to have bounded sample paths everywhere (so that its modulus
  along the net is a pointwise bound), and the representation `B g`, `g ∼ N(0, I)`, of its net
  marginal is an input. It holds for every centered Gaussian process whose net covariance equals
  `B Bᵀ`; the index type `κ` of `g` is fixed before the net, and `κ = Fin N` with
  `N ≥ m (3 A √n)^v` always admits such a `B`, since the net size `p` is exported with this bound
  and every covariance matrix of size `p ≤ N` factors as `B Bᵀ` with `B` of size `p × N`.
* The library's VC-type constant `A` refers to packing numbers (`SupremumCoupling.IsVCType`);
  [CCK16]'s covering-number constants `(A, v)` give the library constants `(2A, v)`, so `Kₙ`
  computed with the library's `A` can exceed the paper's by `v log 2`.
* The constants `efronTailRateConst`, `K(1, q/3)` and `subGaussianConst` are explicit expressions
  in the library's constants; their values are not computed.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Filter Topology GaussianComparison GaussianApprox
  SupremumGaussianApprox SupremumCoupling
open scoped ENNReal NNReal Matrix unitInterval

universe u w

/-- The constant `10 + etaConst²` replacing the `10` of the term `10/n`. -/
noncomputable def efronSmallSampleConst : ℝ := 10 + etaConst ^ 2

section SmallSample

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [StandardBorelSpace S] [IsProbabilityMeasure μ] in
/-- A measurable `W` on the bootstrap space, a function of the uniform coordinate only, with
`(y, W) ∼ μⁿ ⊗ ν` for any law `ν` on `ℝ`. -/
lemma exists_efron_indep_of_law [NeZero n] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod ν := by
  obtain ⟨g, hg, hgν⟩ := Measure.exists_measurable_map_eq ν
  refine ⟨fun ω => g ω.2, hg.comp measurable_snd, ?_⟩
  have hfst : ((Measure.pi fun _ : Fin n => μ).prod (efronIndexLaw n)).map Prod.fst
      = Measure.pi fun _ : Fin n => μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h := Measure.map_prod_map ((Measure.pi fun _ : Fin n => μ).prod (efronIndexLaw n))
    (volume : Measure I) measurable_fst hg
  rw [hfst, hgν] at h
  rw [h]
  rfl

lemma one_le_efronSmallSampleConst : 1 ≤ efronSmallSampleConst := by
  unfold efronSmallSampleConst; nlinarith [sq_nonneg etaConst]

/-- If `L³ ≤ n` and `n < etaConst · L` with `L > 0`, then `n < etaConst²`. -/
lemma lt_etaConst_sq_of_cube_le {L : ℝ} {n : ℕ} (hL : 0 < L) (hL3 : L ^ 3 ≤ n)
    (hn : (n : ℝ) < etaConst * L) : (n : ℝ) < etaConst ^ 2 := by
  have he : 1 ≤ etaConst := one_le_etaConst
  have hL2 : L ^ 2 < etaConst := by
    by_contra h
    push Not at h
    have : etaConst * L ≤ L ^ 3 := by nlinarith
    linarith
  have hLe : L < etaConst := by nlinarith
  nlinarith

/-- **[CCK16], Theorem 2.3, in the paper's rate form, under `Kₙ³ ≤ n` only** (p. 3637). The
hypotheses of `SupremumCoupling.exists_efronSup_coupled_efronCouplingRate_exact` without the
condition `etaConst · L ≤ n`: for every `0 < γ ≤ 1` there is a measurable `W` with
`(y, W) ∼ μⁿ ⊗ Law(Z̃)` and
`P(|Z* − W| > 4ε + r₂ + C₅ δₙ⁽³⁾) ≤ (4 + K(1, q/3)) γ + (10 + etaConst²)/n + ρ₂`,
with `L = rateComplexity p n A v` in place of `Kₙ` and `C₅ = 2 efronTailRateConst`. The
condition `etaConst · L ≤ n` is removed by enlarging the constant of the term `n⁻¹`: under
`L³ ≤ n` it can fail only for `n < etaConst²`, where the right side exceeds `1` and any `W`
with the right law (a function of the independent uniform coordinate) works. The probability
bound is of the form `C₆ (γ + n⁻¹) + ρ₂`, `C₆ = max(4 + K(1, q/3), 10 + etaConst²)`, which
depends only on `q`, as in [CCK16]. -/
theorem exists_efronSup_coupled_efronCouplingRate_of_cube_le [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 ≤ sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (hL3 : rateComplexity p n A v ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω | 4 * ε + r₂
          + 2 * efronTailRateConst.{w} * efronCouplingRate b sig (rateComplexity p n A v) γ q n
          < |efronSupMap c f ω.1 - W ω|}
        ≤ (4 + SupremumCoupling.nonnegDevConst 1 (q / 3)) * γ + efronSmallSampleConst / n
          + ρ₂ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hK : 0 ≤ (4 + SupremumCoupling.nonnegDevConst 1 (q / 3)) * γ := by
    have := SupremumCoupling.four_le_nonnegDevConst (η := 1) (s := q / 3) one_pos (by linarith)
    positivity
  have hρ0 : 0 ≤ ρ₂ := le_trans measureReal_nonneg hρ₂
  by_cases hnL : etaConst * rateComplexity p n A v ≤ n
  · obtain ⟨W, hW, hlaw, hbad⟩ :=
      exists_efronSup_coupled_efronCouplingRate_exact hfm hFm hF0 hfF hF2
      hq hb hFq hmq hsig hsigb hf2 hf3 hf4i hf4 hA hv hVC hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hnet
      hnL hL3 hγ hγ1
    refine ⟨W, hW, hlaw, hbad.trans ?_⟩
    have : (10 : ℝ) / n ≤ efronSmallSampleConst / n := by
      unfold efronSmallSampleConst
      gcongr
      nlinarith [sq_nonneg etaConst]
    linarith
  · push Not at hnL
    have := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
    obtain ⟨W, hW, hlaw⟩ := exists_efron_indep_of_law (μ := μ) (n := n)
      (Q.map fun ω' => shiftedSup c (G ω'))
    refine ⟨W, hW, hlaw, ?_⟩
    have hL0 : 0 < rateComplexity p n A v :=
      lt_of_lt_of_le one_pos (one_le_rateComplexity (zero_le_one.trans hA) hv)
    have hsmall := lt_etaConst_sq_of_cube_le hL0 hL3 hnL
    have h1 : 1 ≤ efronSmallSampleConst / n := by
      rw [le_div_iff₀ hn]
      unfold efronSmallSampleConst
      linarith
    have hle : (efronSpace μ n).real {ω | 4 * ε + r₂
          + 2 * efronTailRateConst.{w} * efronCouplingRate b sig (rateComplexity p n A v) γ q n
          < |efronSupMap c f ω.1 - W ω|} ≤ 1 := measureReal_le_one
    linarith

end SmallSample

/-! ### [CCK16], Theorem 2.3, with the complexity `Kₙ` and a constructed net -/

section Kn

/-- `δₙ⁽³⁾` is nondecreasing in the complexity. -/
lemma efronCouplingRate_mono {b sig L L' γ q : ℝ} {n : ℕ} (hb : 0 ≤ b) (hsig : 0 ≤ sig) (hγ : 0 < γ)
    (hL : 0 ≤ L) (hLL : L ≤ L') : efronCouplingRate b sig L γ q n ≤
      efronCouplingRate b sig L' γ q n := by
  have hL' : 0 ≤ L' := hL.trans hLL
  unfold efronCouplingRate
  have hd1 : 0 ≤ γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q) := by positivity
  have hd2 : 0 ≤ γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ) := by positivity
  have hd3 : 0 ≤ γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLL hb) hd1
  · refine div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hd2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLL 2) (by positivity)
  · refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hd3
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL hLL (by norm_num)) (by positivity)

/-- `‖F‖_{μ,2} ≤ b` when `P|F|^q ≤ b^q` for some `q ≥ 2` (probability measure). -/
private lemma toReal_eLpNorm_two_le_of_integral_rpow_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {F : S → ℝ} (hFm : Measurable F) {q b : ℝ} (hq : 2 ≤ q)
    (hb : 0 ≤ b) (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q) :
    (eLpNorm F 2 μ).toReal ≤ b := by
  have hq0 : 0 < q := by linarith
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hq
  have h1 : eLpNorm F 2 μ ≤ eLpNorm F (ENNReal.ofReal q) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le h2q
  have h2 : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hFm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    have hl : ∫⁻ x, ‖F x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, |F x| ^ q ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFq (Eventually.of_forall fun x => by positivity)]
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    rw [hl]
    calc ENNReal.ofReal (∫ x, |F x| ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (b ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmq) (by positivity)
      _ = ENNReal.ofReal b := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
            Real.rpow_rpow_inv hb hq0.ne']
  exact ENNReal.toReal_le_of_le_ofReal hb (h1.trans h2)

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK16], Theorem 2.3, with the paper's complexity `Kₙ`** (p. 3637). Assumptions as in
`exists_efronSup_coupled_efronCouplingRate_of_cube_le` with the paper's `A ≥ e`, `v ≥ 1`,
`0 < σ ≤ b`, a finite `η`-net `σ_c : Fin m → T` of the shift `c` (`m = N_B(η)`), and
`(34 Kₙ)³ ≤ n`, `Kₙ = log m + v (log n ∨ log (A b/σ))` (`vcComplexity`). Then there is a net
`τ : Fin p → T` (`0 < p ≤ m (3 A √n)^v`), with projection `pr`, of the class in `L₂(μ)` at radius
`b n^{-1/2}` and of the shift at radius `2η`, whose library complexity satisfies
`L = rateComplexity p n A v ≤ 34 Kₙ`, such that for every Gaussian vector along the net with
the covariance of the net (`B Bᵀ`, the law of `(G (τ j))_j`) and every bound `(r₂, ρ₂)` on
its modulus along the net, there is a measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)` and
`P(|Z* − W| > 8η + r₂ + C₅ δₙ⁽³⁾(34 Kₙ)) ≤ (4 + K(1, q/3)) γ + (10 + etaConst²)/n + ρ₂`,
`C₅ = 2 efronTailRateConst`. Since `δₙ⁽³⁾(34 Kₙ) ≤ 34 δₙ⁽³⁾(Kₙ)`
(`efronCouplingRate_mul_le`), this is [CCK16]'s bound with `C₅` replaced by `68 efronTailRateConst`,
under `Kₙ³ ≤ n/34³` in place of `Kₙ³ ≤ n`. The Gaussian process and the bound `(r₂, ρ₂)` on its
modulus are inputs here; `exists_efronSup_coupled_vcComplexity_gauss` supplies the bound from (11).
The index type `κ` is fixed before `p`; for `κ = Fin N` with `N ≥ m (3 A √n)^v` every covariance
matrix of the net factors as `B Bᵀ` with `B : Matrix (Fin p) κ ℝ`, so the clause over `B` is not
vacuous. -/
theorem exists_efronSup_coupled_vcComplexity [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (σc : Fin m → T) {η : ℝ} (hσc : ∀ t, ∃ j, |c t - c (σc j)| ≤ η)
    (hKn : (34 * vcComplexity m n A b sig v) ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ (p : ℕ) (τ : Fin p → T) (pr : T → Fin p), 0 < p ∧
      (p : ℝ) ≤ m * (3 * A * √(n : ℝ)) ^ v ∧
      (∀ t, |c t - c (τ (pr t))| ≤ 2 * η) ∧
      (∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹)) ∧
      rateComplexity p n A v ≤ 34 * vcComplexity m n A b sig v ∧
      ∀ (B : Matrix (Fin p) κ ℝ) (G : Ω' → T → ℝ) (D' : Ω' → ℝ) (r₂ ρ₂ : ℝ),
        (∀ j k, (B * B.transpose) j k
          = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ) →
        AEMeasurable (fun ω' j => G ω' (τ j)) Q →
        Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·) →
        AEMeasurable (fun ω' => shiftedSup c (G ω')) Q →
        (∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω') → 0 ≤ r₂ →
        Q.real {ω' | r₂ < D' ω'} ≤ ρ₂ →
        ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
          (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (efronSpace μ n).real {ω | 4 * (2 * η) + r₂
              + 2 * efronTailRateConst.{w} *
                efronCouplingRate b sig (34 * vcComplexity m n A b sig v) γ q n
              < |efronSupMap c f ω.1 - W ω|}
            ≤ (4 + SupremumCoupling.nonnegDevConst 1 (q / 3)) * γ + efronSmallSampleConst / n
              + ρ₂ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hv0 : 0 ≤ v := by linarith
  have hFb := toReal_eLpNorm_two_le_of_integral_rpow_le hFm (by linarith) hb.le hFq hmq
  obtain ⟨p, τ, pr, hp, hpb, hc, hnet⟩ :=
    exists_supremumNet μ hfm hFm hfF hF2 hA1 hv0 hVC hb hFb hn σc hσc
  have hm : 0 < m := by
    obtain ⟨t₀⟩ := ‹Nonempty T›
    exact Fin.pos (hσc t₀).choose
  have hL := rateComplexity_le_vcComplexity hm hn hA hv hsig hsigb hpb
  refine ⟨p, τ, pr, hp, hpb, hc, hnet, hL, ?_⟩
  intro B G D' r₂ ρ₂ hB hGm hGlaw hZ hD' hr₂ hρ₂
  have : NeZero p := ⟨hp.ne'⟩
  have hL0 : 0 ≤ rateComplexity p n A v :=
    le_trans zero_le_one (one_le_rateComplexity (zero_le_one.trans hA1) hv0)
  have hL3 : rateComplexity p n A v ^ 3 ≤ n := (pow_le_pow_left₀ hL0 hL 3).trans hKn
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_efronCouplingRate_of_cube_le hfm hFm hF0 hfF
    hF2 hq hb hFq hmq hsig.le hsigb hf2 hf3 hf4i hf4 hA1 hv0 hVC hc B hB hGm hGlaw hZ hD' hr₂ hρ₂
    hnet hL3 hγ hγ1
  refine ⟨W, hW, hlaw, le_trans (measureReal_mono ?_) hbad⟩
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hmono := efronCouplingRate_mono (q := q) (n := n) hb.le hsig.le hγ hL0 hL
  have := mul_le_mul_of_nonneg_left hmono
    (mul_nonneg zero_le_two efronTailRateConst_nonneg.{w})
  linarith

/-- `δₙ⁽³⁾(c L) ≤ c δₙ⁽³⁾(L)` for `c ≥ 1`. -/
lemma efronCouplingRate_mul_le {b sig L γ q cst : ℝ} {n : ℕ} (hb : 0 ≤ b) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hc : 1 ≤ cst) :
    efronCouplingRate b sig (cst * L) γ q n ≤ cst * efronCouplingRate b sig L γ q n := by
  have hc0 : 0 ≤ cst := by linarith
  unfold efronCouplingRate
  have hd1 : 0 ≤ γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q) := by positivity
  have hd2 : 0 ≤ γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ) := by positivity
  have hd3 : 0 ≤ γ ^ (1 + 1 / q) * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
  · ring
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hd2
    have e : b * sig ^ 2 * (cst * L) ^ 2 = cst ^ 2 * (b * sig ^ 2 * L ^ 2) := by ring
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (cst ^ 2) ^ (3⁻¹ : ℝ) ≤ (cst ^ 3) ^ (3⁻¹ : ℝ) :=
          Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hc (by norm_num)) (by norm_num)
      _ = cst := by
          have := Real.pow_rpow_inv_natCast hc0 (n := 3) (by norm_num)
          simpa using this
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hd3
    have e : b * sig * (cst * L) ^ (3 / 2 : ℝ)
        = cst ^ (3 / 2 : ℝ) * (b * sig * L ^ (3 / 2 : ℝ)) := by
      rw [Real.mul_rpow hc0 hL]; ring
    rw [e, Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc √(cst ^ (3 / 2 : ℝ)) ≤ √(cst ^ (2 : ℝ)) :=
          Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_le hc (by norm_num))
      _ = cst := by rw [Real.rpow_two, Real.sqrt_sq hc0]

end Kn

section KnGauss

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type u} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK16], Theorem 2.3, with `Kₙ` and the Gaussian modulus (11)** (p. 3637, proof
p. 3639). Assumptions as in `exists_efronSup_coupled_vcComplexity`, and in addition a centered
Gaussian process `G` on `T` with `Var(G s − G t) ≤ ‖f s − f t‖²_{μ,2}` (for instance the
`μ`-Brownian bridge), bounded sample paths, and `sup_t (c t + G t)` a.e.-measurable. Then there
are a net `τ` with projection `pr` (shift oscillation `≤ 2η`, `L₂(μ)` radius `b/√n`,
`L ≤ 34 Kₙ`) such that whenever the net marginal of `G` is `B g`, `g ∼ N(0, I)`, with
`B Bᵀ` the covariance of the net, there is `W` with the law of `sup_t (c t + G t)`, independent of
the data, and
`P(|Z* − W| > 8η + (5 K₀ + 2) b √(Kₙ/n) + 2 C δₙ⁽³⁾(34 Kₙ)) ≤ (4 + K(1, q/3)) γ`
`  + (10 + etaConst²)/n + 1/n`,
`K₀ = subGaussianConst`, `C = efronTailRateConst`. The Gaussian term is controlled by
`SupremumCoupling.measureReal_gaussModulus_gt_vcComplexity_le` (the library's form of (11)).
The hypothesis on `B` holds for every centered Gaussian process whose net covariance is `B Bᵀ`;
as in `exists_efronSup_coupled_vcComplexity`, `κ = Fin N` with `N ≥ m (3 A √n)^v` (the exported
bound on `p`) always admits such a `B`. Since `Kₙ ≥ 1` and `γ ≤ 1`, `b √(Kₙ/n)` is at most the first
term `b Kₙ/(γ^{1+1/q} n^{1/2−1/q})` of `δₙ⁽³⁾(Kₙ)`, so the Gaussian term is of the order of
`δₙ⁽³⁾`. -/
theorem exists_efronSup_coupled_vcComplexity_gauss [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (σc : Fin m → T) {η : ℝ} (hσc : ∀ t, ∃ j, |c t - c (σc j)| ≤ η)
    (hKn : (34 * vcComplexity m n A b sig v) ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGvar : ∀ s t, Var[fun ω' => G ω' s - G ω' t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ)
    (hGbdd : ∀ ω', BddAbove (range fun t => |G ω' t|))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q) :
    ∃ (p : ℕ) (τ : Fin p → T) (pr : T → Fin p), 0 < p ∧
      (p : ℝ) ≤ m * (3 * A * √(n : ℝ)) ^ v ∧
      (∀ t, |c t - c (τ (pr t))| ≤ 2 * η) ∧
      (∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹)) ∧
      rateComplexity p n A v ≤ 34 * vcComplexity m n A b sig v ∧
      ∀ B : Matrix (Fin p) κ ℝ,
        (∀ j k, (B * B.transpose) j k
          = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ) →
        Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·) →
        ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
          (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (efronSpace μ n).real {ω | 4 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (b * (√(n : ℝ))⁻¹)
                * √(vcComplexity m n A b sig v)
              + 2 * efronTailRateConst.{w} *
                efronCouplingRate b sig (34 * vcComplexity m n A b sig v) γ q n
              < |efronSupMap c f ω.1 - W ω|}
            ≤ (4 + SupremumCoupling.nonnegDevConst 1 (q / 3)) * γ + efronSmallSampleConst / n
              + (n : ℝ)⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨p, τ, pr, hp, hpb, hc, hnet, hL, hcoup⟩ := exists_efronSup_coupled_vcComplexity (Q := Q)
    (κ := κ) hfm hFm hF0 hfF hF2 hq hb hFq hmq hsig hsigb hf2 hf3 hf4i hf4 hA hv hVC σc hσc
    hKn hγ hγ1
  refine ⟨p, τ, pr, hp, hpb, hc, hnet, hL, fun B hB hGlaw => ?_⟩
  have : NeZero p := ⟨hp.ne'⟩
  have hFb := toReal_eLpNorm_two_le_of_integral_rpow_le hFm (by linarith) hb.le hFq hmq
  have h11 := SupremumCoupling.measureReal_gaussModulus_gt_vcComplexity_le μ hfm hFm hfF hF2 hVC
    hA hv hG hG0 hGvar hsig hsigb hFb hn hnet m
  have hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))|
      ≤ ⨆ t, |G ω' t - G ω' (τ (pr t))| := by
    intro ω' t
    obtain ⟨M, hM⟩ := hGbdd ω'
    refine le_ciSup (f := fun t => |G ω' t - G ω' (τ (pr t))|) ⟨M + M, ?_⟩ t
    rintro _ ⟨s, rfl⟩
    have h1 : |G ω' s| ≤ M := hM ⟨s, rfl⟩
    have h2 : |G ω' (τ (pr s))| ≤ M := hM ⟨τ (pr s), rfl⟩
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q :=
    AEMeasurable.of_eval fun j => hG.aemeasurable (τ j)
  obtain ⟨W, hW, hlaw, hbad⟩ := hcoup B G (fun ω' => ⨆ t, |G ω' t - G ω' (τ (pr t))|)
    ((5 * (subGaussianConst.{u, w} : ℝ) + 2) * (b * (√(n : ℝ))⁻¹)
      * √(vcComplexity m n A b sig v)) (n : ℝ)⁻¹ hB hGm hGlaw hZ hD' (by positivity) h11
  exact ⟨W, hW, hlaw, hbad⟩

end KnGauss

/-! ### Convergence in probability with `γ = γₙ → 0` in the example -/

section ExampleSeq

open SupremumCoupling

/-- `(737 + 6 log n)/n^a → 0` for every `a > 0`. -/
private lemma tendsto_log_div_rpow_nat' {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (737 + 6 * Real.log n) / (n : ℝ) ^ a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-a)) atTop (𝓝 0) := tendsto_rpow_neg_atTop ha
  have h3 : Tendsto (fun x : ℝ => (737 + 6 * Real.log x) / x ^ a) atTop (𝓝 0) := by
    have h := (h2.const_mul 737).add (h1.const_mul 6)
    rw [mul_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le]
    field_simp
  exact h3.comp tendsto_natCast_atTop_atTop

/-- `Lₙ/n^a → 0` for `Lₙ = rateComplexity ⌈√n⌉ n 6 1` and every `a > 0`. -/
private lemma tendsto_rateComplexity_example_div_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 / (n : ℝ) ^ a) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_log_div_rpow_nat' ha) ?_ ?_
  · filter_upwards with n
    have := one_le_rateComplexity (p := ⌈√(n : ℝ)⌉₊) (n := n) (by norm_num : (0 : ℝ) ≤ 6)
      (zero_le_one : (0 : ℝ) ≤ 1)
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (rateComplexity_example_le hn)
      (Real.rpow_pos_of_pos hn' a).le

/-- For every large `n`, `n > 0` and `Lₙ³ ≤ n`, `Lₙ = rateComplexity ⌈√n⌉ n 6 1`. -/
private lemma exists_nat_rateComplexity_cube_le :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n ∧ rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 ^ 3 ≤ n := by
  have h := (tendsto_order.1 (tendsto_rateComplexity_example_div_rpow (a := 1 / 3)
    (by norm_num))).2 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h3, hn0⟩ := hN n hn
  refine ⟨hn0, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
  rw [div_lt_one hpos] at h3
  have hL0 : 0 ≤ rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 := le_trans zero_le_one
    (one_le_rateComplexity (by norm_num : (0 : ℝ) ≤ 6) zero_le_one)
  calc rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1 ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hL0 h3.le 3
    _ = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num

/-- `δₙ⁽³⁾` with `σ = 1`, `q = 8` and `L ≥ 1`, `0 < γ ≤ 1`, `n ≥ 1`, is at most
`(b + b^{1/3} + √b) L/(γ^{9/8} n^{1/6})`. -/
lemma efronCouplingRate_one_eight_le {b L γ : ℝ} {n : ℕ} (hb : 0 ≤ b) (hL : 1 ≤ L) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hn : 0 < n) :
    efronCouplingRate b 1 L γ 8 n
      ≤ (b + b ^ (3⁻¹ : ℝ) + √b) * L / (γ ^ (1 + 1 / 8 : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := by linarith
  set g := γ ^ (1 + 1 / 8 : ℝ) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hγ _
  have hg3 : g ≤ γ ^ (3⁻¹ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
  have hD0 : 0 < g * (n : ℝ) ^ (6⁻¹ : ℝ) := by positivity
  have hn38 : (n : ℝ) ^ (6⁻¹ : ℝ) ≤ (n : ℝ) ^ (1 / 2 - 1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hn14 : (n : ℝ) ^ (6⁻¹ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  unfold efronCouplingRate
  rw [← hg]
  have t1 : b * L / (g * (n : ℝ) ^ (1 / 2 - 1 / 8 : ℝ))
      ≤ b * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) hD0 (mul_le_mul_of_nonneg_left hn38 hg0.le)
  have t2 : (b * 1 ^ 2 * L ^ 2) ^ (3⁻¹ : ℝ) / (γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ))
      ≤ b ^ (3⁻¹ : ℝ) * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ)) := by
    have h1 : (b * 1 ^ 2 * L ^ 2) ^ (3⁻¹ : ℝ) ≤ b ^ (3⁻¹ : ℝ) * L := by
      have hle : b * 1 ^ 2 * L ^ 2 ≤ b * L ^ 3 := by
        have : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
        nlinarith
      refine (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans (le_of_eq ?_)
      rw [Real.mul_rpow hb (by positivity)]
      congr 1
      have := Real.pow_rpow_inv_natCast hL0 (n := 3) (by norm_num)
      simpa using this
    calc (b * 1 ^ 2 * L ^ 2) ^ (3⁻¹ : ℝ) / (γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ))
        ≤ b ^ (3⁻¹ : ℝ) * L / (γ ^ (3⁻¹ : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ b ^ (3⁻¹ : ℝ) * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hD0
            (mul_le_mul_of_nonneg_right hg3 (by positivity))
  have t3 : √(b * 1 * L ^ (3 / 2 : ℝ)) / (g * (n : ℝ) ^ (1 / 4 : ℝ))
      ≤ √b * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ)) := by
    have h1 : √(b * 1 * L ^ (3 / 2 : ℝ)) ≤ √b * L := by
      have hle : L ^ (3 / 2 : ℝ) ≤ L ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      rw [Real.rpow_two] at hle
      calc √(b * 1 * L ^ (3 / 2 : ℝ)) ≤ √(b * L ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = √b * L := by rw [Real.sqrt_mul hb, Real.sqrt_sq hL0]
    calc √(b * 1 * L ^ (3 / 2 : ℝ)) / (g * (n : ℝ) ^ (1 / 4 : ℝ))
        ≤ √b * L / (g * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ √b * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hD0
            (mul_le_mul_of_nonneg_left hn14 hg0.le)
  have e : (b + b ^ (3⁻¹ : ℝ) + √b) * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ))
      = b * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ)) + b ^ (3⁻¹ : ℝ) * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ))
        + √b * L / (g * (n : ℝ) ^ (6⁻¹ : ℝ)) := by ring
  rw [e]
  norm_num only at t1 t2 t3 ⊢
  linarith

/-- The sequence `γₙ = n^{-1/20}`. -/
noncomputable def gammaSeq (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 20 : ℝ))

lemma gammaSeq_pos {n : ℕ} (hn : 0 < n) : 0 < gammaSeq n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

lemma gammaSeq_le_one {n : ℕ} (hn : 0 < n) : gammaSeq n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

lemma tendsto_gammaSeq : Tendsto gammaSeq atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop

/-- `δₙ⁽³⁾ → 0` along `γ = γₙ = n^{-1/20}` in the example. -/
lemma tendsto_efronCouplingRate_gammaSeq :
    Tendsto (fun n : ℕ => efronCouplingRate gaussRateBound 1 (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1)
      (gammaSeq n) 8 n) atTop (𝓝 0) := by
  set b := gaussRateBound
  have hb : 0 ≤ b := le_trans zero_le_two two_le_gaussRateBound
  set C := b + b ^ (3⁻¹ : ℝ) + √b
  have hlim : Tendsto (fun n : ℕ => C * (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1
      / (n : ℝ) ^ (53 / 480 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rateComplexity_example_div_rpow
      (by norm_num : (0 : ℝ) < 53 / 480)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL := one_le_rateComplexity (p := ⌈√(n : ℝ)⌉₊) (n := n) (by norm_num : (0 : ℝ) ≤ 6)
      (zero_le_one : (0 : ℝ) ≤ 1)
    have := gammaSeq_pos hn
    unfold efronCouplingRate
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL := one_le_rateComplexity (p := ⌈√(n : ℝ)⌉₊) (n := n) (by norm_num : (0 : ℝ) ≤ 6)
      (zero_le_one : (0 : ℝ) ≤ 1)
    refine (efronCouplingRate_one_eight_le hb hL (gammaSeq_pos hn) (gammaSeq_le_one hn) hn).trans
      (le_of_eq ?_)
    have hden : gammaSeq n ^ (1 + 1 / 8 : ℝ) * (n : ℝ) ^ (6⁻¹ : ℝ)
        = (n : ℝ) ^ (53 / 480 : ℝ) := by
      unfold gammaSeq
      rw [← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
      norm_num
    rw [hden]
    ring

private lemma memLp_id_two_gauss' : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)

private lemma integrable_abs_rpow_eight_gauss' :
    Integrable (fun x : ℝ => |(|x|)| ^ (8 : ℝ)) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 8 (by norm_num)).integrable_norm_rpow'
  simpa [Real.norm_eq_abs] using h

/-- **Convergence in probability of the empirical bootstrap coupling, `γ = γₙ → 0`**
(the device of [CCK16], Remark 2.1, p. 3636, where `γ = γₙ → 0` slowly is taken in
Theorem 2.1; here it is applied to Theorem 2.3). In the
example of `SupremumCoupling.exists_efronSup_coupled_efronCouplingRate_exact_example` (standard
Gaussian data, the infinite class `f_k(x) = x/(k + 1)` with the unbounded envelope `|x|`,
`q = 8`, `σ = 1 < 2 ≤ b`, target law that of `max(ξ, 0)`, `ξ ∼ N(0, 1)`), there are measurable
`Wₙ` with `(y, Wₙ) ∼ μⁿ ⊗ Law(max(ξ, 0))` (independent of the data) such that
`|Z*ₙ − Wₙ| → 0` in probability: `P(|Z*ₙ − Wₙ| > ε') → 0` for every `ε' > 0`, with
`Z*ₙ = sup_k 𝔾*ₙ f_k`. The proof applies `exists_efronSup_coupled_efronCouplingRate_of_cube_le`
with `γₙ = n^{-1/20}`: the radius `n^{-1/4} + C₅ δₙ⁽³⁾` is at most a constant times
`Lₙ n^{-53/480}` and the probability bound is `(4 + K) γₙ + C/n + n^{-1/2}`. -/
theorem tendsto_efronSup_coupled_example :
    ∃ W : (n : ℕ) → ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ,
      (∀ n, 0 < n → Measurable (W n) ∧
        (efronSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W n ω))
          = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
              ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0)) ∧
      ∀ ε' : ℝ, 0 < ε' → Tendsto (fun n => (efronSpace (gaussianReal 0 1) n).real
        {ω | ε' < |efronSupMap (fun _ : ℕ => (0 : ℝ)) gaussRateClass ω.1 - W n ω|})
        atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_rateComplexity_cube_le
  set K := 4 + SupremumCoupling.nonnegDevConst 1 (8 / 3)
  set rad : ℕ → ℝ := fun n => (√(√(n : ℝ)))⁻¹ + 2 * efronTailRateConst.{0}
    * efronCouplingRate gaussRateBound 1 (rateComplexity ⌈√(n : ℝ)⌉₊ n 6 1) (gammaSeq n) 8 n
  set pb : ℕ → ℝ := fun n => K * gammaSeq n + efronSmallSampleConst / n + (√(n : ℝ))⁻¹
  have key : ∀ n : ℕ, ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ,
      (0 < n → Measurable W ∧
        (efronSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W ω))
          = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
              ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0)) ∧
      (N ≤ n → (efronSpace (gaussianReal 0 1) n).real
        {ω | rad n < |efronSupMap (fun _ : ℕ => (0 : ℝ)) gaussRateClass ω.1 - W ω|}
          ≤ pb n) := by
    intro n
    by_cases hNn : N ≤ n
    · obtain ⟨hn, hL3⟩ := hN n hNn
      have : NeZero ⌈√(n : ℝ)⌉₊ := ⟨(ceil_sqrt_pos hn).ne'⟩
      have : NeZero n := ⟨hn.ne'⟩
      have hb : 1 ≤ gaussRateBound := one_le_two.trans two_le_gaussRateBound
      have hL2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) := memLp_id_two_gauss'.abs
      have hmq : ∫ x, |(|x|)| ^ (8 : ℝ) ∂gaussianReal 0 1 ≤ gaussRateBound ^ (8 : ℝ) :=
        integral_abs_rpow_eight_le_gaussRateBound.trans
          (Real.self_le_rpow_of_one_le hb (by norm_num))
      obtain ⟨W, hW, hlaw, hbad⟩ := exists_efronSup_coupled_efronCouplingRate_of_cube_le
        (μ := gaussianReal 0 1) (Q := gaussPi (Fin 1)) (κ := Fin 1) (p := ⌈√(n : ℝ)⌉₊)
        (f := gaussRateClass) measurable_gaussRateClass (F := fun x => |x|)
        continuous_abs.measurable (fun x => abs_nonneg x) abs_gaussRateClass_le hL2
        (q := 8) (by norm_num) (by linarith : (0 : ℝ) < gaussRateBound)
        integrable_abs_rpow_eight_gauss' hmq zero_le_one hb
        (fun k => (gaussRateClass_moments_three k).1)
        (fun k => (gaussRateClass_moments_three k).2.1)
        (fun k => (gaussRateClass_moments_three k).2.2.1)
        (fun k => (gaussRateClass_moments_three k).2.2.2)
        (by norm_num : (1 : ℝ) ≤ 6) zero_le_one isVCType_gaussRateClass (c := fun _ => 0)
        (τ := rateNet _) (pr := rateProj _) (ε := 0) (fun _ => by simp) (rateMatrix _)
        (rateMatrix_mul_transpose_gauss _) (G := rateGaussProc)
        (measurable_rateGaussProc_net _).aemeasurable (map_rateGaussProc _)
        measurable_rateGaussSup.aemeasurable (D' := fun ω' => (√(n : ℝ))⁻¹ * |ω' 0|)
        (rateGaussProc_modulus hn) (r₂ := (√(√(n : ℝ)))⁻¹) (by positivity) (rateGauss_tail hn)
        (gaussRateClass_net hn) hL3 (gammaSeq_pos hn) (gammaSeq_le_one hn)
      refine ⟨W, fun _ => ⟨hW, by rw [hlaw, map_rateGaussSup]⟩, fun _ => ?_⟩
      simpa only [mul_zero, zero_add] using hbad
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨fun _ => 0, fun h => absurd h (lt_irrefl 0), fun h => absurd h hNn⟩
      · have : NeZero n := ⟨hn.ne'⟩
        have : IsProbabilityMeasure ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0) :=
          (Measure.isProbabilityMeasure_map_iff
            ((measurable_pi_apply 0).max measurable_const).aemeasurable).2 inferInstance
        obtain ⟨W, hW, hlaw⟩ := exists_efron_indep_of_law (μ := gaussianReal 0 1) (n := n)
          ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0)
        exact ⟨W, fun _ => ⟨hW, hlaw⟩, fun h => absurd h hNn⟩
  choose W hWlaw hWbad using key
  refine ⟨W, hWlaw, fun ε' hε' => ?_⟩
  have hrad : Tendsto rad atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (√(√(n : ℝ)))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
    have h := hinv.add (tendsto_efronCouplingRate_gammaSeq.const_mul (2 * efronTailRateConst.{0}))
    simpa only [mul_zero, add_zero] using h
  have hpb : Tendsto pb atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => efronSmallSampleConst / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h := ((tendsto_gammaSeq.const_mul K).add h1).add h2
    simpa only [mul_zero, add_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpb
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop N, (tendsto_order.1 hrad).2 ε' hε'] with n hNn hr
  have : NeZero n := ⟨(hN n hNn).1.ne'⟩
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hWbad n hNn)
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  exact lt_trans hr hω

private lemma integral_gaussRateClass_mul' (j k : ℕ) :
    ∫ x, gaussRateClass j x * gaussRateClass k x ∂gaussianReal 0 1 = rateCoef j * rateCoef k := by
  have : (fun x => gaussRateClass j x * gaussRateClass k x)
      = fun x => (rateCoef j * rateCoef k) * x ^ 2 := by
    funext x; unfold gaussRateClass; ring
  rw [this, integral_const_mul, SupremumCoupling.integral_sq_gaussianReal_zero_one, mul_one]

private lemma integral_gaussRateClass' (k : ℕ) :
    ∫ x, gaussRateClass k x ∂gaussianReal 0 1 = 0 := by
  unfold gaussRateClass
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

/-- `‖f_s − f_t‖_{N(0,1),2} = |θ_s − θ_t|` for the class `f_k(x) = θ_k x`. -/
private lemma eLpNorm_gaussRateClass_sub (s t : ℕ) :
    eLpNorm (gaussRateClass s - gaussRateClass t) 2 (gaussianReal 0 1)
      = ENNReal.ofReal |rateCoef s - rateCoef t| := by
  have he : gaussRateClass s - gaussRateClass t = fun x => (rateCoef s - rateCoef t) * x := by
    funext x; simp only [Pi.sub_apply, gaussRateClass]; ring
  rw [he, eLpNorm_two_eq_ofReal_sqrt (memLp_id_two_gauss'.const_mul _)]
  have : (fun x : ℝ => ((rateCoef s - rateCoef t) * x) ^ 2)
      = fun x => (rateCoef s - rateCoef t) ^ 2 * x ^ 2 := by funext x; ring
  rw [this, integral_const_mul, SupremumCoupling.integral_sq_gaussianReal_zero_one, mul_one,
    Real.sqrt_sq_eq_abs]

/-- For every large `n`, `n > 0` and `(34 Kₙ)³ ≤ n`, `Kₙ = vcComplexity 1 n 6 b 1 1`. -/
private lemma exists_nat_vcComplexity_cube_le :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n ∧ (34 * vcComplexity 1 n 6 gaussRateBound 1 1) ^ 3 ≤ n := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h1 := (tendsto_order.1 hlog).2 (1 / 34) (by norm_num)
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log (6 * gaussRateBound / 1) ≤ Real.log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.and h2).and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨h3, h4⟩, hn0⟩ := hN n hn
  refine ⟨hn0, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hK : vcComplexity 1 n 6 gaussRateBound 1 1 = Real.log n := by
    unfold vcComplexity
    rw [Nat.cast_one, Real.log_one, zero_add, one_mul, max_eq_left h4]
  have hpos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
  rw [div_lt_iff₀ hpos] at h3
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [hK]
  calc (34 * Real.log n) ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num

/-- **Non-vacuity of `exists_efronSup_coupled_vcComplexity`, with an unbounded envelope.** Standard
Gaussian data; the infinite class `f_k(x) = x/(k + 1)` with envelope `|x|`, VC type with
constants `(A, v) = (6, 1)` (`A ≥ e`, `v ≥ 1`); `q = 8`, `σ = 1 < 2 ≤ b = gaussRateBound`;
the shift `c = 0` with the one-point net (`m = 1`, `η = 0`), so `Kₙ = max(log n, log (6b))`.
For every `0 < γ ≤ 1` and every large `n` the theorem provides a net `τ` with
`L ≤ 34 Kₙ`; the Gaussian process `G_k = θ_k ξ`, `ξ ∼ N(0, 1)`, has the law of the net
(with `B = (θ_{τ j})_j`), its modulus along the net is at most `b n^{-1/2} |ξ|` (from the net
radius), and `P(b n^{-1/2} |ξ| > b n^{-1/4}) ≤ n^{-1/2}`. Hence there is `W ∼ max(ξ, 0)`,
independent of the data, with
`P(|Z* − W| > b n^{-1/4} + C₅ δₙ⁽³⁾(34 Kₙ)) ≤ (4 + K(1, 8/3)) γ + (10 + etaConst²)/n + n^{-1/2}`. -/
theorem exists_efronSup_coupled_vcComplexity_example {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ (p : ℕ) (_ : Fin p → ℕ) (_ : ℕ → Fin p), 0 < p ∧
      rateComplexity p n 6 1 ≤ 34 * vcComplexity 1 n 6 gaussRateBound 1 1 ∧
      ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
        (efronSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W ω))
          = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
              ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0) ∧
        (efronSpace (gaussianReal 0 1) n).real {ω | gaussRateBound * (√(√(n : ℝ)))⁻¹
            + 2 * efronTailRateConst.{0} * efronCouplingRate gaussRateBound 1
                (34 * vcComplexity 1 n 6 gaussRateBound 1 1) γ 8 n
            < |efronSupMap (fun _ : ℕ => (0 : ℝ)) gaussRateClass ω.1 - W ω|}
          ≤ (4 + SupremumCoupling.nonnegDevConst 1 (8 / 3)) * γ + efronSmallSampleConst / n
            + (√(n : ℝ))⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_vcComplexity_cube_le
  refine ⟨N, fun n hNn => ?_⟩
  obtain ⟨hn, hKn⟩ := hN n hNn
  have : NeZero n := ⟨hn.ne'⟩
  set b := gaussRateBound with hbdef
  have hb1 : 1 ≤ b := one_le_two.trans two_le_gaussRateBound
  have hb : 0 < b := by linarith
  have hL2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) := memLp_id_two_gauss'.abs
  have hmq : ∫ x, |(|x|)| ^ (8 : ℝ) ∂gaussianReal 0 1 ≤ b ^ (8 : ℝ) :=
    integral_abs_rpow_eight_le_gaussRateBound.trans
      (Real.self_le_rpow_of_one_le hb1 (by norm_num))
  have hA : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  obtain ⟨p, τ, pr, hp, -, -, hnet, hL, hcoup⟩ := exists_efronSup_coupled_vcComplexity
    (μ := gaussianReal 0 1) (Q := gaussPi (Fin 1)) (κ := Fin 1) (n := n)
    (f := gaussRateClass) measurable_gaussRateClass (F := fun x => |x|)
    continuous_abs.measurable (fun x => abs_nonneg x) abs_gaussRateClass_le hL2
    (q := 8) (by norm_num) hb integrable_abs_rpow_eight_gauss' hmq one_pos hb1
    (fun k => (gaussRateClass_moments_three k).1)
    (fun k => (gaussRateClass_moments_three k).2.1)
    (fun k => (gaussRateClass_moments_three k).2.2.1)
    (fun k => (gaussRateClass_moments_three k).2.2.2)
    hA le_rfl isVCType_gaussRateClass (c := fun _ => 0) (fun _ : Fin 1 => 0) (η := 0)
    (fun _ => ⟨0, by simp⟩) hKn hγ hγ1
  refine ⟨p, τ, pr, hp, hL, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hcoef : ∀ t, |rateCoef t - rateCoef (τ (pr t))| ≤ b * (√(n : ℝ))⁻¹ := by
    intro t
    have h := hnet t
    rw [eLpNorm_gaussRateClass_sub] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  obtain ⟨W, hW, hlaw, hbad⟩ := hcoup (Matrix.of fun j (_ : Fin 1) => rateCoef (τ j))
    rateGaussProc (fun ω' => b * ((√(n : ℝ))⁻¹ * |ω' 0|)) (b * (√(√(n : ℝ)))⁻¹) (√(n : ℝ))⁻¹
    (fun j k => by
      rw [integral_gaussRateClass_mul', integral_gaussRateClass', integral_gaussRateClass']
      simp [Matrix.mul_apply])
    (measurable_pi_iff.2 fun _ => measurable_const.mul (measurable_pi_apply 0)).aemeasurable
    (by
      congr 1
      funext ω' j
      simp [rateGaussProc, Matrix.mulVec, dotProduct, mul_comm])
    measurable_rateGaussSup.aemeasurable
    (fun ω' t => by
      unfold rateGaussProc
      rw [← sub_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcoef t) (abs_nonneg _))
    (by positivity)
    (by
      have hset : {ω' : Fin 1 → ℝ | b * (√(√(n : ℝ)))⁻¹ < b * ((√(n : ℝ))⁻¹ * |ω' 0|)}
          = {ω' | (√(√(n : ℝ)))⁻¹ < (√(n : ℝ))⁻¹ * |ω' 0|} := by
        ext ω'; simp only [mem_ofPred_eq]; exact mul_lt_mul_iff_right₀ hb
      rw [hset]
      exact rateGauss_tail hn)
  refine ⟨W, hW, by rw [hlaw, map_rateGaussSup], ?_⟩
  simpa only [mul_zero, zero_add] using hbad

/-- The process `G_k(ξ) = θ_k ξ`, `ξ ∼ N(0, 1)`, is a Gaussian process. -/
private lemma isGaussianProcess_rateGaussProc' :
    IsGaussianProcess (fun k ω' => rateGaussProc ω' k) (gaussPi (Fin 1)) where
  hasGaussianLaw J := by
    have h := (SupremumCoupling.hasGaussianLaw_id_stdGaussianPi 1).map
      (ContinuousLinearMap.pi fun u : J =>
        rateCoef u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
    convert h using 1
    · funext g u
      simp [rateGaussProc, Finset.restrict]
    · rfl

private lemma integral_rateGaussProc' (k : ℕ) :
    ∫ ω', rateGaussProc ω' k ∂gaussPi (Fin 1) = 0 := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  unfold rateGaussProc
  rw [integral_const_mul]
  have : ∫ ω' : Fin 1 → ℝ, ω' 0 ∂gaussPi (Fin 1) = ∫ x, x ∂gaussianReal 0 1 := by
    have h := integral_map (μ := gaussPi (Fin 1)) (φ := Function.eval (0 : Fin 1))
      (f := fun x : ℝ => x) (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id
    rw [hmp.map_eq] at h
    exact h.symm
  rw [this, integral_id_gaussianReal, mul_zero]

private lemma variance_rateGaussProc_sub_le' (s t : ℕ) :
    Var[fun ω' => rateGaussProc ω' s - rateGaussProc ω' t; gaussPi (Fin 1)]
      ≤ ∫ x, (gaussRateClass s x - gaussRateClass t x) ^ 2 ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  refine (variance_le_expectation_sq (by
    unfold rateGaussProc; fun_prop)).trans (le_of_eq ?_)
  have h := integral_map (μ := gaussPi (Fin 1)) (φ := Function.eval (0 : Fin 1))
    (f := fun x => (gaussRateClass s x - gaussRateClass t x) ^ 2)
    (measurable_pi_apply 0).aemeasurable (by unfold gaussRateClass; fun_prop)
  rw [hmp.map_eq] at h
  rw [h]
  rfl

/-- **Non-vacuity of `exists_efronSup_coupled_vcComplexity_gauss`.** The setting of
`exists_efronSup_coupled_vcComplexity_example`: standard Gaussian data, the class
`f_k(x) = x/(k + 1)` with envelope `|x|`, VC type with `(A, v) = (6, 1)`, `q = 8`,
`σ = 1 ≤ b = gaussRateBound`, the shift `c = 0` with the one-point net, and the Gaussian process
`G_k = θ_k ξ`, `ξ ∼ N(0, 1)`, which is centered with `Var(G_s − G_t) = ‖f_s − f_t‖²` and bounded
paths. For every `0 < γ ≤ 1` and every large `n`, there is `W ∼ max(ξ, 0)`, independent of the data,
with `P(|Z* − W| > (5 K₀ + 2) b √(Kₙ/n) + 2 C δₙ⁽³⁾(34 Kₙ)) ≤ (4 + K(1, 8/3)) γ`
`  + (10 + etaConst²)/n + 1/n`. -/
theorem exists_efronSup_coupled_vcComplexity_gauss_example {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
        (efronSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W ω))
          = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
              ((gaussPi (Fin 1)).map fun ω' => max (ω' 0) 0) ∧
        (efronSpace (gaussianReal 0 1) n).real {ω |
            (5 * (subGaussianConst.{0, 0} : ℝ) + 2) * (gaussRateBound * (√(n : ℝ))⁻¹)
              * √(vcComplexity 1 n 6 gaussRateBound 1 1)
            + 2 * efronTailRateConst.{0} * efronCouplingRate gaussRateBound 1
                (34 * vcComplexity 1 n 6 gaussRateBound 1 1) γ 8 n
            < |efronSupMap (fun _ : ℕ => (0 : ℝ)) gaussRateClass ω.1 - W ω|}
          ≤ (4 + SupremumCoupling.nonnegDevConst 1 (8 / 3)) * γ + efronSmallSampleConst / n
            + (n : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_vcComplexity_cube_le
  refine ⟨N, fun n hNn => ?_⟩
  obtain ⟨hn, hKn⟩ := hN n hNn
  have : NeZero n := ⟨hn.ne'⟩
  set b := gaussRateBound with hbdef
  have hb1 : 1 ≤ b := one_le_two.trans two_le_gaussRateBound
  have hb : 0 < b := by linarith
  have hL2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) := memLp_id_two_gauss'.abs
  have hmq : ∫ x, |(|x|)| ^ (8 : ℝ) ∂gaussianReal 0 1 ≤ b ^ (8 : ℝ) :=
    integral_abs_rpow_eight_le_gaussRateBound.trans
      (Real.self_le_rpow_of_one_le hb1 (by norm_num))
  have hA : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  obtain ⟨p, τ, pr, hp, -, -, -, -, hcoup⟩ := exists_efronSup_coupled_vcComplexity_gauss
    (μ := gaussianReal 0 1) (Q := gaussPi (Fin 1)) (κ := Fin 1) (n := n)
    (f := gaussRateClass) measurable_gaussRateClass (F := fun x => |x|)
    continuous_abs.measurable (fun x => abs_nonneg x) abs_gaussRateClass_le hL2
    (q := 8) (by norm_num) hb integrable_abs_rpow_eight_gauss' hmq one_pos hb1
    (fun k => (gaussRateClass_moments_three k).1)
    (fun k => (gaussRateClass_moments_three k).2.1)
    (fun k => (gaussRateClass_moments_three k).2.2.1)
    (fun k => (gaussRateClass_moments_three k).2.2.2)
    hA le_rfl isVCType_gaussRateClass (c := fun _ => 0) (fun _ : Fin 1 => 0) (η := 0)
    (fun _ => ⟨0, by simp⟩) hKn hγ hγ1 (G := rateGaussProc) isGaussianProcess_rateGaussProc'
    integral_rateGaussProc' variance_rateGaussProc_sub_le'
    (fun ω' => ⟨|ω' 0|, by
      rintro _ ⟨k, rfl⟩
      show |rateCoef k * ω' 0| ≤ |ω' 0|
      rw [abs_mul, abs_of_pos (rateCoef_pos k)]
      exact mul_le_of_le_one_left (abs_nonneg _) (rateCoef_le_one k)⟩)
    measurable_rateGaussSup.aemeasurable
  obtain ⟨W, hW, hlaw, hbad⟩ := hcoup (Matrix.of fun j (_ : Fin 1) => rateCoef (τ j))
    (fun j k => by
      rw [integral_gaussRateClass_mul', integral_gaussRateClass', integral_gaussRateClass']
      simp [Matrix.mul_apply])
    (by
      congr 1
      funext ω' j
      simp [rateGaussProc, Matrix.mulVec, dotProduct, mul_comm])
  refine ⟨W, hW, by rw [hlaw, map_rateGaussSup], ?_⟩
  simpa only [mul_zero, zero_add] using hbad

end ExampleSeq

end SupremumCoupling
end EmpiricalProcess
