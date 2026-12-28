/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.Stein
import EmpiricalProcess.GaussianApproximation.CLTGaussian

/-!
# Moments of the maximum of a Gaussian vector and the Gaussian coupling without `m_Y`

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.

Locators: [CCK16], assumption (C), p. 3635; Theorem 2.1 and (7), p. 3636; proof of Theorem 2.1,
Step 4, pp. 3640–3641 (the bound on `M_{n,Y}(δ)` from the `ψ₁` maximal inequality under
`Kₙ³ ≤ n`).

`SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_stein` (the library's form of [CCK16],
Theorem 2.1, with the `Kₙ`-optimized rate) takes the `q`-th moment of the sup norm of the
Gaussian comparison vectors, `E‖Yᵢ‖^q ≤ m_Y`, as a hypothesis. This file proves such a bound and
removes the hypothesis.

## Main results

1. **Moments of the maximum of sub-Gaussian coordinates** (`integral_norm_rpow_le_of_subgaussian`):
   if the coordinates of `Z ∈ ℝᵖ` (`p ≥ 1`) have sub-Gaussian moment generating functions with
   parameters `≤ σ²` (no independence among the coordinates), then for every real `q > 0` and
   every `L ≥ max(log(2p), q/2)`, `‖Z‖^q` is integrable and `E maxⱼ |Zⱼ|^q ≤ 2 (σ √(2L))^q`.
2. **Gaussian vectors** (`integral_norm_rpow_le_of_hasGaussianLaw`,
   `integral_norm_rpow_le_of_hasGaussianLaw_log`): for a centered Gaussian `Y ∈ ℝᵖ` with
   `Var Yⱼ ≤ σ²`, `E maxⱼ |Yⱼ|^q ≤ 2 (q + 2)^{q/2} (σ √(log p) + σ)^q`, i.e.
   `E‖Y‖^q ≤ C_q (σ √(log p) + σ)^q` with `C_q = 2 (q + 2)^{q/2}`, for every `p ≥ 1`.
3. **Variances of the comparison vectors** (`variance_coord_le_of_integral_sq_le`): if the
   `Yᵢ` have mean zero and the covariances of the centered net evaluations `Xᵢ` of a class with
   `P f_t² ≤ σ²`, then `Var Yᵢⱼ ≤ σ²`.
4. **[CCK16], Theorem 2.1, without the moment hypothesis on `Y`**
   (`exists_shiftedSup_coupled_of_isVCType_gaussian`): the coupling of
   `SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_stein` with `m_Y` replaced by
   `2 (q + 2)^{q/2} (σ_f √(log p) + σ_f)^q`, where `σ_f² ≥ sup_t P f_t²` ([CCK16]'s `σ²` of (C)).
   The remaining hypothesis `StrassenTheorem ℝ` is proved (`StrassenProof.strassenTheorem_real`);
   the theorem without it is in `EmpiricalProcess.Coupling.StrassenCorollaries`.

## Rate

With `m = 2^{q+1} m_q + 2 (q+2)^{q/2} σ_f^q (√(log p) + 1)^q` the second term of the smoothing
scale `δₙ` is of order
`(ℓ^{q−1} m/γ)^{1/q} n^{-1/2+1/q} ≍ ℓ^{1−1/q} (m_q^{1/q} + σ_f √ℓ) γ^{-1/q} n^{-1/2+1/q}`,
`ℓ = max(1, log p)`. Under [CCK16]'s (C) (`‖F‖_{P,q} ≤ b`, `σ ≤ b`) and `ℓ ≲ Kₙ` this is at most
`b ℓ^{3/2−1/q} γ^{-1/q} n^{-1/2+1/q}`: a factor `ℓ^{1/2−1/q}` above the term
`b Kₙ γ^{-1/q} n^{-1/2+1/q}` of [CCK16], (7), unless `σ_f √ℓ ≲ m_q^{1/q}`. [CCK16] avoid the
factor by bounding the truncated tail `M_{n,Y}(δ)` directly (Step 4, via the `ψ₁` maximal
inequality and `Kₙ³ ≤ n`), not through the untruncated moment `E‖Yᵢ‖^q`. The APIs in this
module retain the untruncated-moment loss. `SupremumCoupling` gives the ordinary
`ordinaryCouplingRate` probability comparison and coupling using exponential Gaussian tails under
`Kₙ³ ≤ n`. The first term `(m₃ ℓ²/γ)^{1/3} n^{-1/6}` in the APIs here is unaffected.

## Deviations (the library's own)

* The moment bound is proved from the union bound on the moment generating function and the
  pointwise inequality `x^q ≤ T^q + T^q exp(λ(x − T))` for `λT ≥ q` (`rpow_le_add_mul_exp`); it
  needs neither Borell–TIS nor the bound `E maxⱼ |Yⱼ| ≤ σ √(2 log(2p))`, and it holds for
  sub-Gaussian (not only Gaussian) coordinates, with explicit constants, every real `q > 0` and
  every `p ≥ 1`.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Metric HighDimCLTGaussian
open scoped ENNReal NNReal

/-! ### Moments of the maximum of sub-Gaussian coordinates -/

section Moments

/-- Pointwise: for `x ≥ 0`, `T > 0`, `q > 0` and `λ T ≥ q`, `x^q ≤ T^q + T^q exp(λ (x − T))`. -/
lemma rpow_le_add_mul_exp {x T lam q : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hq : 0 < q)
    (hl : q ≤ lam * T) : x ^ q ≤ T ^ q + T ^ q * rexp (lam * (x - T)) := by
  have hTq : 0 ≤ T ^ q := Real.rpow_nonneg hT.le q
  rcases le_total x T with h | h
  · have : x ^ q ≤ T ^ q := Real.rpow_le_rpow hx h hq.le
    have : 0 ≤ T ^ q * rexp (lam * (x - T)) := by positivity
    linarith
  · have h1 : x / T ≤ rexp (x / T - 1) := by
      have := Real.add_one_le_exp (x / T - 1); linarith
    have h2 : (x / T) ^ q ≤ rexp (x / T - 1) ^ q :=
      Real.rpow_le_rpow (by positivity) h1 hq.le
    rw [← Real.exp_mul] at h2
    have h3 : (x / T - 1) * q ≤ lam * (x - T) := by
      have hxT : 0 ≤ x - T := by linarith
      have e : (x / T - 1) * q = q / T * (x - T) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).2 hl) hxT
    have h4 := h2.trans (Real.exp_le_exp.2 h3)
    have e : x ^ q = T ^ q * (x / T) ^ q := by
      rw [Real.div_rpow hx hT.le]; field_simp
    rw [e]
    have : 0 ≤ T ^ q * rexp (lam * (x - T)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hTq]

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **`q`-th moment of the maximum of sub-Gaussian coordinates.** Let `Z` be a random vector in
`ℝᵖ` (`p ≥ 1`) whose coordinates have sub-Gaussian moment generating functions
`E exp(t Zⱼ) ≤ exp(cⱼ t²/2)` (Mathlib's `HasSubgaussianMGF`) with `cⱼ ≤ σ²`, `σ > 0`. Then for
every real `q > 0` and every `L ≥ max(log(2p), q/2)`, `maxⱼ |Zⱼ|^q` is integrable and
`E maxⱼ |Zⱼ|^q ≤ 2 (σ √(2L))^q`. No independence among the coordinates is assumed. (The
library's own; the proof is `rpow_le_add_mul_exp` with `T = σ √(2L)`, `λ = 2L/T`, and the union
bound `exp(λ‖z‖) ≤ ∑ⱼ (exp(λ zⱼ) + exp(−λ zⱼ))`.)
`σ > 0` is required (the proof divides by `σ`); any positive upper bound on the standard
deviations may be used. -/
theorem integral_norm_rpow_le_of_subgaussian [NeZero p] {Z : Ω → Fin p → ℝ}
    (hZ : Measurable Z) {c : Fin p → ℝ≥0} (hsub : ∀ j, HasSubgaussianMGF (fun ω => Z ω j) (c j) P)
    {σ : ℝ} (hσ : 0 < σ) (hc : ∀ j, (c j : ℝ) ≤ σ ^ 2) {q : ℝ} (hq : 0 < q) {L : ℝ}
    (hL1 : Real.log (2 * p) ≤ L) (hL2 : q / 2 ≤ L) :
    Integrable (fun ω => ‖Z ω‖ ^ q) P ∧ ∫ ω, ‖Z ω‖ ^ q ∂P ≤ 2 * (σ * √(2 * L)) ^ q := by
  have hL0 : 0 < L := by linarith
  set T := σ * √(2 * L) with hT_def
  have hT : 0 < T := mul_pos hσ (Real.sqrt_pos.2 (by linarith))
  have hT2 : T ^ 2 = σ ^ 2 * (2 * L) := by
    rw [hT_def, mul_pow, Real.sq_sqrt (by linarith)]
  set lam := 2 * L / T with hlam_def
  have hlam : 0 ≤ lam := by positivity
  have hlT : lam * T = 2 * L := by rw [hlam_def]; field_simp
  have hlam2 : σ ^ 2 * lam ^ 2 / 2 = L := by
    rw [hlam_def, div_pow, hT2]; field_simp
  have hTq : 0 ≤ T ^ q := Real.rpow_nonneg hT.le q
  set G : Ω → ℝ := fun ω => T ^ q + T ^ q * rexp (-(lam * T))
    * ∑ j, (rexp (lam * Z ω j) + rexp (-lam * Z ω j)) with hG
  have hpt : ∀ ω, ‖Z ω‖ ^ q ≤ G ω := by
    intro ω
    refine (rpow_le_add_mul_exp (norm_nonneg _) hT hq (by rw [hlT]; linarith)).trans ?_
    simp only [G]
    have he : rexp (lam * (‖Z ω‖ - T)) = rexp (-(lam * T)) * rexp (lam * ‖Z ω‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [he, ← mul_assoc]
    have := exp_mul_norm_le_sum hlam (Z ω)
    have : 0 ≤ T ^ q * rexp (-(lam * T)) := by positivity
    nlinarith
  have hint : ∀ j, Integrable (fun ω => rexp (lam * Z ω j) + rexp (-lam * Z ω j)) P :=
    fun j => ((hsub j).integrable_exp_mul lam).add ((hsub j).integrable_exp_mul (-lam))
  have hGi : Integrable G P :=
    (integrable_const (T ^ q)).add ((integrable_finsetSum Finset.univ fun j _ => hint j).const_mul
      (T ^ q * rexp (-(lam * T))))
  have hm : AEStronglyMeasurable (fun ω => ‖Z ω‖ ^ q) P :=
    (hZ.norm.pow_const q).aestronglyMeasurable
  have hZi : Integrable (fun ω => ‖Z ω‖ ^ q) P :=
    hGi.mono' hm (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]; exact hpt ω)
  refine ⟨hZi, ?_⟩
  have hmgf : ∀ j, ∫ ω, (rexp (lam * Z ω j) + rexp (-lam * Z ω j)) ∂P ≤ 2 * rexp L := by
    intro j
    rw [integral_add ((hsub j).integrable_exp_mul lam) ((hsub j).integrable_exp_mul (-lam))]
    have h1 := (hsub j).mgf_le lam
    have h2 := (hsub j).mgf_le (-lam)
    simp only [mgf] at h1 h2
    have hcl : ∀ t : ℝ, t ^ 2 = lam ^ 2 → rexp ((c j : ℝ) * t ^ 2 / 2) ≤ rexp L := by
      intro t ht
      rw [ht, ← hlam2]
      exact Real.exp_le_exp.2 (by
        have := hc j; have : 0 ≤ lam ^ 2 := sq_nonneg _; nlinarith)
    have := hcl lam rfl
    have := hcl (-lam) (by ring)
    linarith
  have hGint : ∫ ω, G ω ∂P ≤ 2 * T ^ q := by
    simp only [G]
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ => hint j).const_mul _),
      integral_const_mul, integral_finsetSum _ fun j _ => hint j, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hsum : ∑ j, ∫ ω, (rexp (lam * Z ω j) + rexp (-lam * Z ω j)) ∂P ≤ p * (2 * rexp L) := by
      calc _ ≤ ∑ _j : Fin p, 2 * rexp L := Finset.sum_le_sum fun j _ => hmgf j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp2 : (2 * p : ℝ) ≤ rexp L := by
      have hp : (0 : ℝ) < 2 * p := by
        have : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
        linarith
      calc (2 * p : ℝ) = rexp (Real.log (2 * p)) := (Real.exp_log hp).symm
        _ ≤ rexp L := Real.exp_le_exp.2 hL1
    have hkey : rexp (-(lam * T)) * (p * (2 * rexp L)) ≤ 1 := by
      rw [hlT]
      have e : rexp (-(2 * L)) * (p * (2 * rexp L)) = (2 * p) * rexp (-L) := by
        rw [show -(2 * L) = -L + -L by ring, Real.exp_add]
        have : rexp (-L) * rexp L = 1 := by rw [← Real.exp_add]; simp
        linear_combination (2 * p * rexp (-L)) * this
      rw [e]
      have : (2 * p : ℝ) * rexp (-L) ≤ rexp L * rexp (-L) :=
        mul_le_mul_of_nonneg_right hp2 (by positivity)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ T ^ q * rexp (-(lam * T)))
    nlinarith [mul_le_mul_of_nonneg_left hkey hTq]
  exact (integral_mono hZi hGi hpt).trans hGint

/-- **`q`-th moment of the maximum of a centered Gaussian vector.** If `Y` is Gaussian in `ℝᵖ`
(`p ≥ 1`) with `E Yⱼ = 0` and `Var Yⱼ ≤ σ²`, `σ > 0`, then for every real `q > 0` and
`L ≥ max(log(2p), q/2)`, `‖Y‖^q` is integrable and `E maxⱼ |Yⱼ|^q ≤ 2 (σ √(2L))^q`.
`σ > 0` is required (the proof divides by `σ`); any positive upper bound on the standard
deviations may be used. -/
theorem integral_norm_rpow_le_of_hasGaussianLaw [NeZero p] {Y : Ω → Fin p → ℝ}
    (hY : HasGaussianLaw Y P) (hYm : Measurable Y) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) {σ : ℝ}
    (hσ : 0 < σ) (hvar : ∀ j, Var[fun ω => Y ω j; P] ≤ σ ^ 2) {q : ℝ} (hq : 0 < q) {L : ℝ}
    (hL1 : Real.log (2 * p) ≤ L) (hL2 : q / 2 ≤ L) :
    Integrable (fun ω => ‖Y ω‖ ^ q) P ∧ ∫ ω, ‖Y ω‖ ^ q ∂P ≤ 2 * (σ * √(2 * L)) ^ q := by
  have hYj : ∀ j, HasGaussianLaw (fun ω => Y ω j) P := fun j =>
    hY.map_fun (ContinuousLinearMap.proj j)
  refine integral_norm_rpow_le_of_subgaussian hYm
    (fun j => hasSubgaussianMGF_of_hasGaussianLaw (hYj j) (h0 j)) hσ (fun j => ?_) hq hL1 hL2
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  exact hvar j

omit [MeasurableSpace Ω] in
/-- `√(2 (log(2p) + q/2)) ≤ √(q + 2) (√(log p) + 1)` for `p ≥ 1`, `q > 0`. -/
lemma sqrt_two_mul_log_add_le [NeZero p] {q : ℝ} (hq : 0 < q) :
    √(2 * (Real.log (2 * p) + q / 2)) ≤ √(q + 2) * (√(Real.log p) + 1) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hl2 := Real.log_two_lt_d9
  have hlog2p : Real.log (2 * p) = Real.log 2 + Real.log p :=
    Real.log_mul (by norm_num) (by linarith)
  have hs : 0 ≤ √(Real.log p) := Real.sqrt_nonneg _
  have hs2 : √(Real.log p) ^ 2 = Real.log p := Real.sq_sqrt hlp
  have hq2 : √(q + 2) ^ 2 = q + 2 := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ √(q + 2) := Real.sqrt_nonneg _
  rw [Real.sqrt_le_left (by positivity)]
  rw [mul_pow, hq2, add_sq, hs2, hlog2p]
  have : 0 ≤ (q + 2) * (2 * √(Real.log p) * 1) := by positivity
  nlinarith

/-- **`E‖Y‖^q ≤ C_q (σ √(log p) + σ)^q` for centered Gaussian vectors** (the bound that replaces
the moment hypothesis `m_Y` of `SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_stein`;
[CCK16] use instead the `ψ₁` maximal inequality for the truncated tail, proof of Theorem 2.1, Step
4, pp. 3640–3641). For `Y` centered Gaussian in `ℝᵖ` (`p ≥ 1`) with `Var Yⱼ ≤ σ²`, `σ > 0`, and real
`q > 0`: `E maxⱼ |Yⱼ|^q ≤ 2 (√(q + 2) (σ √(log p) + σ))^q`, i.e. `C_q = 2 (q + 2)^{q/2}`.
`σ > 0` is required (the proof divides by `σ`); any positive upper bound on the standard
deviations may be used. -/
theorem integral_norm_rpow_le_of_hasGaussianLaw_log [NeZero p] {Y : Ω → Fin p → ℝ}
    (hY : HasGaussianLaw Y P) (hYm : Measurable Y) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) {σ : ℝ}
    (hσ : 0 < σ) (hvar : ∀ j, Var[fun ω => Y ω j; P] ≤ σ ^ 2) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω => ‖Y ω‖ ^ q) P ∧
      ∫ ω, ‖Y ω‖ ^ q ∂P ≤ 2 * (√(q + 2) * (σ * √(Real.log p) + σ)) ^ q := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hl : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by linarith)
  obtain ⟨hi, hb⟩ := integral_norm_rpow_le_of_hasGaussianLaw hY hYm h0 hσ hvar hq
    (L := Real.log (2 * p) + q / 2) (by linarith) (by linarith)
  refine ⟨hi, hb.trans ?_⟩
  have h := sqrt_two_mul_log_add_le (p := p) hq
  have : σ * √(2 * (Real.log (2 * p) + q / 2)) ≤ √(q + 2) * (σ * √(Real.log p) + σ) := by
    calc σ * √(2 * (Real.log (2 * p) + q / 2)) ≤ σ * (√(q + 2) * (√(Real.log p) + 1)) :=
          mul_le_mul_of_nonneg_left h hσ.le
      _ = _ := by ring
  gcongr

end Moments

/-! ### Variances of the Gaussian comparison vectors -/

section Variance

open SupremumGaussianApprox

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n p : ℕ}
  {T : Type*}

/-- **Variances of the Gaussian comparison vectors.** If `P f_t² ≤ σ²` for every `t` and the
`Yᵢ` have mean zero and the second moments of the centered net evaluations `Xᵢ` of
`netEvalVec` (i.i.d. data on the canonical product space), then `Var Yᵢⱼ ≤ σ²`. (In [CCK16],
(C), `σ² ≥ sup_f P f²`, p. 3635.) -/
lemma variance_coord_le_of_integral_sq_le {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {σ : ℝ} (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σ ^ 2) (τ : Fin p → T)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hY1 : ∀ i j, ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ) = 0)
    (hYY : ∀ i j k, ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
          netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
            ∂(Measure.pi fun _ : Fin n => μ)) (i : Fin n) (j : Fin p) :
    Var[fun y => Y i y j; Measure.pi fun _ : Fin n => μ] ≤ σ ^ 2 := by
  set Pn := Measure.pi fun _ : Fin n => μ
  set g := f (τ j) with hg
  have hgi : AEMeasurable (fun y : Fin n → S => g (y i)) Pn :=
    ((hfm _).comp (measurable_pi_apply i)).aemeasurable
  have hYj : AEMeasurable (fun y => Y i y j) Pn :=
    ((measurable_pi_apply j).comp (hY i)).aemeasurable
  rw [variance_eq_integral hYj]
  have e1 : ∫ y, (Y i y j - Pn[fun y => Y i y j]) ^ 2 ∂Pn = ∫ y, Y i y j * Y i y j ∂Pn := by
    have h0 : ∫ x, (fun y => Y i y j) x ∂Pn = 0 := hY1 i j
    rw [h0]
    congr 1; funext y; ring
  rw [e1, hYY i j j]
  have e2 : ∫ y, netEvalVec Pn (fun i y => y i) f τ i y j *
      netEvalVec Pn (fun i y => y i) f τ i y j ∂Pn = Var[fun y => g (y i); Pn] := by
    rw [variance_eq_integral hgi]
    congr 1; funext y
    simp only [netEvalVec, g]; ring
  rw [e2]
  refine (variance_le_expectation_sq hgi.aestronglyMeasurable).trans ?_
  have e3 : Pn[(fun y : Fin n → S => g (y i)) ^ 2] = ∫ x, g x ^ 2 ∂μ := by
    simp only [Pi.pow_apply]
    exact integral_comp_eval (μ := fun _ : Fin n => μ) (f := fun x => g x ^ 2) (i := i)
      ((hfm _).pow_const 2).aestronglyMeasurable
  rw [e3]
  exact hf2 _

end Variance

/-! ### Non-vacuity of the moment bound -/

section Example

open GaussianComparison GaussianComparisonMax

/-- **Non-vacuity of `integral_norm_rpow_le_of_hasGaussianLaw_log`**: for a standard Gaussian
vector in `ℝᵖ` (`p ≥ 1`) and every real `q > 0`,
`E maxⱼ |ξⱼ|^q ≤ 2 (√(q + 2) (√(log p) + 1))^q`. -/
theorem integral_norm_rpow_gaussPi_le (p : ℕ) [NeZero p] {q : ℝ} (hq : 0 < q) :
    ∫ x, ‖x‖ ^ q ∂gaussPi (Fin p) ≤ 2 * (√(q + 2) * (1 * √(Real.log p) + 1)) ^ q := by
  have hG : HasGaussianLaw (fun x : Fin p → ℝ => x) (gaussPi (Fin p)) := by
    have := isGaussian_gaussPi (κ := Fin p)
    exact ⟨aemeasurable_id, by simpa using this⟩
  have h0 : ∀ j, ∫ x, (fun x : Fin p → ℝ => x) x j ∂gaussPi (Fin p) = 0 := fun j => by
    have := integral_map_mulVec_coord (1 : Matrix (Fin p) (Fin p) ℝ) j
    simpa [Matrix.one_mulVec] using this
  have hv : ∀ j, Var[fun x : Fin p → ℝ => (fun x : Fin p → ℝ => x) x j; gaussPi (Fin p)]
      ≤ 1 ^ 2 := fun j => by
    have := variance_mulVec_apply (1 : Matrix (Fin p) (Fin p) ℝ) j
    simp only [Matrix.one_mulVec] at this
    rw [this, Finset.sum_eq_single j (fun k _ hk => by simp [Matrix.one_apply_ne' hk])
      (by simp)]
    simp
  exact (integral_norm_rpow_le_of_hasGaussianLaw_log hG measurable_id h0 one_pos hv hq).2

end Example

/-! ### [CCK16], Theorem 2.1 without the moment hypothesis on the comparison vectors -/

section VCRate

open SupremumGaussianApprox StrassenCoupling SupremumCoupling HighDimCLTRate

universe u v w

variable {S : Type w} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

/-- **Gaussian coupling of the supremum for VC-type classes, `Kₙ`-optimized rate, with the
Gaussian moment bound discharged** (the library's analogue of [CCK16], Theorem 2.1, p. 3636).

Hypotheses as in `SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_stein` (i.i.d. data on the
canonical product space, a countable VC-type class with envelope `F ∈ L^q`, `q ≥ 3`,
`P|f_t|³ ≤ m₃`, `P|F|^q ≤ m_q`, the net and its conditions, Gaussian comparison vectors `Yᵢ`
with the covariances of the centered net evaluations, a centered Gaussian process `G` with the
moduli hypotheses, Strassen's theorem on `ℝ` as the true hypothesis `hS` (Strassen (1965),
Theorem 11), a uniform `U` independent of `Z`), except that the moment hypothesis
`E‖Yᵢ‖^q ≤ m_Y` is replaced by `P f_t² ≤ σ_f²` for all `t` ([CCK16]'s `σ²` in (C), p. 3635),
`σ_f > 0`. Then there is a measurable `W` with the law of `Z̃ = sup_s (c s + G s)` and
`P(|Z − W| > 2ε + r₁ + r₂ + 4δₙ) ≤ 2 C γ + (e^{−t} + γ) + exp(−2x²/(π²σ²))`,
`C = steinConst`, with `r₁`, `r₂` as there and `δₙ = steinDelta ℓ L m γ q n`, `ℓ = max(1, log p)`,
`L = 8 (1 + 12√3) m₃`, `m = 2^{q+1} m_q + 2 (√(q + 2) (σ_f √(log p) + σ_f))^q`.

Rate: `4δₙ ≍ (m₃ ℓ²/γ)^{1/3} n^{-1/6} + ℓ^{1−1/q} (m_q^{1/q} + σ_f √ℓ) γ^{-1/q} n^{-1/2+1/q}`;
compared with [CCK16], (7), the second term carries the extra factor `ℓ^{1/2−1/q}` unless
`σ_f √ℓ ≲ m_q^{1/q}` (see the module docstring). Deviations from [CCK16] are those of
`SupremumCoupling.exists_shiftedSup_coupled_of_isVCType_stein` except that no moment hypothesis on
the `Yᵢ` remains. No full example is formalized (see `integral_norm_rpow_gaussPi_le` for the moment
step and `SupremumCoupling.radGaussCopy_vmax_mem_le_gaussian` for the comparison step). -/
theorem exists_shiftedSup_coupled_of_isVCType_gaussian (hS : StrassenTheorem ℝ)
    {T : Type v} [PseudoEMetricSpace T] [Countable T] {Ω' : Type u} [MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {Q : Measure Ω'} [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hF3 : MemLp F 3 μ) (hfF : ∀ t x, |f t x| ≤ F x) {m₃ : ℝ} (hm₃0 : 0 < m₃)
    (hm₃ : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ m₃) {σf : ℝ} (hσf : 0 < σf)
    (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σf ^ 2) {q : ℝ} (hq : 3 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) {γ : ℝ} (hγ : 0 < γ)
    (hF0 : eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (envelopeTrunc F (momentLevel n mq γ q) (f t) -
        envelopeTrunc F (momentLevel n mq γ q) (f (τ (pr t)))) 2 μ ≤
      ENNReal.ofReal δ * eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i y => (netEvalVec (Measure.pi fun _ : Fin n => μ)
      (fun i y => y i) f τ i y, Y i y)) (Measure.pi fun _ : Fin n => μ))
    (hGY : ∀ i, HasGaussianLaw (Y i) (Measure.pi fun _ : Fin n => μ))
    (hY1 : ∀ i j, ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ) = 0)
    (hXY : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        * Y i y k ∂(Measure.pi fun _ : Fin n => μ) = 0)
    (hYY : ∀ i j k, ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
          netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
            ∂(Measure.pi fun _ : Fin n => μ))
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|))
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' κ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hηκ : (η : ℝ) ≤ κ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ κ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (κ / u) ^ c'))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : (Fin n → S) → unitInterval} (hU : Measurable U)
    (hUlaw : (Measure.pi fun _ : Fin n => μ).map U = volume)
    (hZU : IndepFun (fun y => shiftedSup c (fun s =>
      centeredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y)) U
        (Measure.pi fun _ : Fin n => μ)) :
    ∃ W : (Fin n → S) → ℝ, Measurable W ∧
      (Measure.pi fun _ : Fin n => μ).map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      (Measure.pi fun _ : Fin n => μ).real {y |
          2 * ε + 2 * (momentLevel n mq γ q * vcModulusDeviation A v δ
              ((eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ).toReal /
                momentLevel n mq γ q) n t + γ * (momentLevel n mq γ q / √(n : ℝ)))
            + (subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x)
            + 4 * steinDelta (max 1 (Real.log p)) (8 * (1 + 12 * √3) * m₃)
                (2 ^ (q + 1) * mq + 2 * (√(q + 2) * (σf * √(Real.log p) + σf)) ^ q) γ q n
          < |shiftedSup c (fun s => centeredEmpProc (Measure.pi fun _ : Fin n => μ)
              (fun i y => y i) f s y) - W y|}
        ≤ 2 * steinConst * γ + (Real.exp (-t) + γ)
          + Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) := by
  have hq0 : 0 < q := by linarith
  have hmom : ∀ i, Integrable (fun y => ‖Y i y‖ ^ q) (Measure.pi fun _ : Fin n => μ) ∧
      ∫ y, ‖Y i y‖ ^ q ∂(Measure.pi fun _ : Fin n => μ)
        ≤ 2 * (√(q + 2) * (σf * √(Real.log p) + σf)) ^ q := fun i =>
    integral_norm_rpow_le_of_hasGaussianLaw_log (hGY i) (hY i) (hY1 i) hσf
      (variance_coord_le_of_integral_sq_le hfm hf2 τ hY hY1 hYY i) hq0
  have hmY0 : 0 ≤ 2 * (√(q + 2) * (σf * √(Real.log p) + σf)) ^ q := by
    have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    positivity
  exact exists_shiftedSup_coupled_of_isVCType_stein hS hn hfm hFm hF3 hfF hm₃0 hm₃ hq hFq hmq0
    hmq hγ hF0 hA hv hVC hc hδ hδ1 hnet hY hind hGY hY1 hXY hYY (fun i => (hmom i).1) hmY0
    (fun i => (hmom i).2) hG hGlaw hsg hσ hbdd hη hnet' hK' hc' hηκ hpack ht hx hZ' hU hUlaw hZU

end VCRate

end SupremumCoupling
end EmpiricalProcess
