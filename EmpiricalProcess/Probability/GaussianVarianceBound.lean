/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianExpSquare

/-!
# Bounded variances of a.s. bounded Gaussian processes

van der Vaart and Wellner (2023), Proposition A.2.3 (p. 605): for a Gaussian process `X` with
`‖X‖` finite almost surely, `σ²(X) = supₜ Var Xₜ < ∞`. The book refers to the proof of
Proposition A.2.1 (p. 603), `σ(X) ≤ M(X)/Φ⁻¹(3/4)` for a median `M(X)` of `‖X‖`. Here:
choose `M` with `P(‖X‖ ≤ M) > 1/2`; then `P(|Xₜ| ≤ M) > 1/2` for every `t`, while a normal
law `N(m, v)` gives `[−M, M]` mass at most `2M/√(2πv)`, so `v < 8M²/π`.

## Main declarations

* `gaussianReal_Icc_le`: `N(m, v)[−M, M] ≤ 2M/√(2πv)`.
* `bddAbove_variance_of_ae_bddAbove`: **Proposition A.2.3, first assertion**, `σ²(X) < ∞`, for
  a Gaussian process with a.s. bounded paths (any index set, not necessarily centered).
* `lintegral_exp_mul_sq_iSup_abs_lt_top_iff_of_ae_bddAbove`: **Proposition A.2.3** without the
  variance hypothesis of `lintegral_exp_mul_sq_iSup_abs_lt_top_iff`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal

/-- A normal law `N(m, v)`, `v ≠ 0`, gives `[−M, M]` mass at most `2M/√(2πv)`. -/
theorem gaussianReal_Icc_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (M : ℝ) :
    gaussianReal m v (Icc (-M) M) ≤ ENNReal.ofReal (2 * M / √(2 * π * v)) := by
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  have hs : 0 < √(2 * π * v) := sqrt_pos.2 (by positivity)
  rw [gaussianReal_apply m hv]
  calc ∫⁻ x in Icc (-M) M, gaussianPDF m v x
      ≤ ∫⁻ _ in Icc (-M) M, ENNReal.ofReal (√(2 * π * v))⁻¹ :=
        setLIntegral_mono' measurableSet_Icc fun x _ => by
          rw [gaussianPDF, gaussianPDFReal_def]
          refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (inv_nonneg.2 hs.le) ?_)
          rw [exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    _ = ENNReal.ofReal (2 * M / √(2 * π * v)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
        congr 1
        field_simp
        ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Type*} [Countable T]

omit [Countable T] in
/-- **Proposition A.2.3, first assertion** (vdV&W (2023), p. 605): a Gaussian process whose
paths are a.s. bounded has bounded variances, `σ²(X) < ∞`. The process need not be centered,
and the index set may be arbitrary (`‖X‖` is the pointwise supremum, which a.s. bounded paths
make finite). -/
theorem bddAbove_variance_of_ae_bddAbove {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |Z t ω|)) :
    BddAbove (range fun t => Var[Z t; P]) := by
  have := hZ.isProbabilityMeasure
  set S : Ω → ℝ := fun ω => ⨆ t, |Z t ω| with hSdef
  have hU : (⋃ n : ℕ, {ω | S ω ≤ n}) = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.2 (exists_nat_ge (S ω))
  have hmono : Monotone fun n : ℕ => {ω | S ω ≤ n} :=
    fun a b hab ω (hω : S ω ≤ a) => le_trans hω (by exact_mod_cast hab)
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU, measure_univ] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
  set M : ℝ := (n : ℝ) with hMdef
  have hM : 0 ≤ M := Nat.cast_nonneg n
  refine ⟨8 * M ^ 2 / π, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_contra hlt
  push Not at hlt
  have hv : 0 < Var[Z t; P] := lt_of_le_of_lt (by positivity) hlt
  have hX := hZ.hasGaussianLaw_eval t
  have hv0 : Var[Z t; P].toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have hv' : ((Var[Z t; P].toNNReal : ℝ≥0) : ℝ) = Var[Z t; P] := Real.coe_toNNReal _ hv.le
  have h1 : P {ω | S ω ≤ M} ≤ P (Z t ⁻¹' Icc (-M) M) := by
    refine measure_mono_ae (hbdd.mono fun ω hb hω => ?_)
    have hle : |Z t ω| ≤ M := (le_ciSup hb t).trans hω
    exact abs_le.1 hle
  have h2 : P (Z t ⁻¹' Icc (-M) M) = gaussianReal P[Z t] Var[Z t; P].toNNReal (Icc (-M) M) := by
    rw [← hX.map_eq_gaussianReal, Measure.map_apply_of_aemeasurable hX.aemeasurable
      measurableSet_Icc]
  have h3 := gaussianReal_Icc_le P[Z t] hv0 M
  rw [hv'] at h3
  have h4 : (1 / 2 : ℝ≥0∞) < ENNReal.ofReal (2 * M / √(2 * π * Var[Z t; P])) :=
    hn.trans_le (h1.trans (h2.le.trans h3))
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp] at h4
  have h5 := (ENNReal.ofReal_lt_ofReal_iff'.1 h4).1
  have hs : 0 < √(2 * π * Var[Z t; P]) := sqrt_pos.2 (by positivity)
  rw [lt_div_iff₀ hs] at h5
  have h6 : √(2 * π * Var[Z t; P]) ^ 2 = 2 * π * Var[Z t; P] := sq_sqrt (by positivity)
  have h7 : 2 * π * Var[Z t; P] < 16 * M ^ 2 := by nlinarith
  rw [div_lt_iff₀ pi_pos] at hlt
  nlinarith [pi_pos]

/-- **Proposition A.2.3** (vdV&W (2023), p. 605), under the book's hypotheses (no assumption on
the variances): for a centered Gaussian process on a countable nonempty index set with a.s.
bounded paths, `σ²(X) < ∞` (`bddAbove_variance_of_ae_bddAbove`) and `E exp(β ‖X‖²) < ∞`
if and only if `2 β σ²(X) < 1`. -/
theorem lintegral_exp_mul_sq_iSup_abs_lt_top_iff_of_ae_bddAbove [Nonempty T] {Z : T → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (hcent : ∀ t, P[Z t] = 0)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t => |Z t ω|)) (β : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (exp (β * (⨆ t, |Z t ω|) ^ 2)) ∂P < ∞ ↔
      2 * β * (⨆ t, Var[Z t; P]) < 1 :=
  lintegral_exp_mul_sq_iSup_abs_lt_top_iff hZ hcent (bddAbove_variance_of_ae_bddAbove hZ hbdd)
    hbdd β

end EmpiricalProcess
