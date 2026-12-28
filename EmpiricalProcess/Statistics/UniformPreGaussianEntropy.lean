/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SudakovEntropy
import EmpiricalProcess.Donsker.UniformEmpirical
import EmpiricalProcess.Statistics.KacProcessCovariance

/-!
# Uniform pre-Gaussianity implies uniform total boundedness (Theorem 2.8.2, last assertion)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8.2,
Theorem 2.8.2 (p. 260), the "Furthermore" clause: *uniform pre-Gaussianity implies uniform total
boundedness of `𝓕`*. The book's proof (p. 260) applies Sudakov's minorization inequality A.2.6
to each `𝔾_P`, giving `ε √(log N(ε, 𝓕, ρ_P)) ≤ 3 E ‖𝔾_P‖_𝓕` for every `ε > 0` and `P`, so that
the bound `sup_P E ‖𝔾_P‖_𝓕 < ∞` (the first half of uniform pre-Gaussianity, p. 260) bounds the
covering numbers uniformly in `P`.

## Setting

The index set is an arbitrary type `T` (for the book, `T = 𝓕`), and the laws form an arbitrary
family indexed by `i : ι` (the book's `P ∈ 𝒫`). For each `i`, `ν i` is a Borel law on `ℓ^∞(T)`
whose finite-dimensional marginals are centered Gaussian with covariance kernel `Γ i` (for the
book, the law of the `P`-Brownian bridge, `Γ_P(f, g) = P f g − P f P g`), and `T` carries a
pseudometric `d i` dominated by the intrinsic standard-deviation semimetric,
`d_i(s, t)² ≤ Γ_i(s, s) − 2 Γ_i(s, t) + Γ_i(t, t)`. With equality, `d_i` is the book's
`ρ_P(f, g) = σ_P(f − g)` (p. 259). The pseudometrics vary with `i`; they are given as a family of
`PseudoMetricSpace T` structures, and covering and packing numbers are Mathlib's
`Metric.coveringNumber` and `Metric.packingNumber` for the structure `d i`.

## Main results

* `exists_packingNumber_le_of_uniformPreGaussian`: **Theorem 2.8.2, last assertion.** If
  `sup_i ∫ ‖z‖ dν_i < ∞`, then for every `ε > 0` there is `N` with
  `N(ε, T, d_i) ≤ D(ε, T, d_i) ≤ N` for every `i`; explicitly
  `N = ⌊exp(((2C B + b ε)/ε)²)⌋` with `B` the bound on `∫ ‖z‖ dν_i` and the library's Sudakov
  constants `C = √2/(1 − e⁻¹)`, `b = √(log 16)`.
* Non-vacuity: `exists_packingNumber_le_of_uniformPreGaussian_example`, for an infinite index
  set `T = ℕ`: the Gaussian lines `t ↦ v ξ a(t)` with `ξ ∼ N(0, 1)`, `a(t) = 1/(t + 1)` and
  scales `v ∈ [1, 2]`, with the pseudometric `d(s, t) = |a(s) − a(t)|` (all hypotheses
  discharged, `B = 4`). The space `(ℕ, d)` is infinite and its packing numbers are unbounded as
  `ε ↓ 0` (not formalized), so the uniform bound has content.

## Deviations

* Uniform pre-Gaussianity enters only through `sup_i E ‖𝔾_i‖_T < ∞`; the second requirement
  of the book's definition (uniform continuity of the sample paths) is not needed.
* Sudakov's inequality is the library's form (`SudakovEntropy.packingNumber_le_of_gaussian`):
  constants `√2/(1 − e⁻¹)` and an additive `√(log 16) ε` instead of the book's `3` and `0`, and
  the functional `E sup_{s,t} |𝔾ₛ − 𝔾ₜ| ≤ 2 E ‖𝔾‖_T`. The finiteness conclusion is unaffected.
* Packing numbers bound covering numbers (`Metric.coveringNumber_le_packingNumber`); Mathlib's
  covering numbers use closed balls with centres in the set (the book: open balls with arbitrary
  centres), which does not affect total boundedness.
* Theorem 2.8.2 is stated under the standing assumption of §2.8.2 (p. 260, "Throughout this
  section") that the envelope of `𝓕` is square integrable uniformly in `P`. The theorem here
  does not use it, nor any envelope or underlying law: only the Gaussian laws `ν i` enter.
-/

namespace EmpiricalProcess
namespace UniformPreGaussianEntropy

open MeasureTheory ProbabilityTheory Set Filter Metric LipschitzDonsker SudakovEntropy
open scoped ENNReal NNReal Matrix

/-- `E sup_{s,t ∈ A} |z s − z t| ≤ 2 E ‖z‖`, as real numbers, when `∫ ‖z‖ dν ≤ B < ∞`. -/
private theorem gaussIncrSup_le_two_mul {T : Type*} {ν : Measure (LInf T)} {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (hint : ∫⁻ z, ‖z‖ₑ ∂ν ≤ B) (A : Set T) :
    gaussIncrSup ν A ≤ 2 * B.toReal := by
  unfold gaussIncrSup
  have h2B : 2 * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB
  calc (∫⁻ z, ⨆ s ∈ A, ⨆ t ∈ A, ‖z s - z t‖ₑ ∂ν).toReal ≤ (2 * B).toReal := by
        refine ENNReal.toReal_mono h2B ?_
        calc ∫⁻ z, ⨆ s ∈ A, ⨆ t ∈ A, ‖z s - z t‖ₑ ∂ν ≤ ∫⁻ z, 2 * ‖z‖ₑ ∂ν :=
              lintegral_mono fun z =>
                iSup₂_le fun s _ => iSup₂_le fun t _ => enorm_apply_sub_le z s t
          _ = 2 * ∫⁻ z, ‖z‖ₑ ∂ν := lintegral_const_mul' _ _ (by norm_num)
          _ ≤ 2 * B := mul_le_mul_right hint 2
    _ = 2 * B.toReal := by rw [ENNReal.toReal_mul]; rfl

/-- **Theorem 2.8.2, last assertion: uniform pre-Gaussianity implies uniform total
boundedness** (van der Vaart and Wellner 2023, p. 260; proof p. 260, by Sudakov's inequality
A.2.6). Let `ν i` be Borel laws on `ℓ^∞(T)` with centered Gaussian marginals of covariance kernel
`Γ i`, let `d i` be pseudometrics on `T` dominated by the intrinsic semimetrics
(`d_i(s, t)² ≤ Γ_i(s, s) − 2 Γ_i(s, t) + Γ_i(t, t)`), and assume `∫ ‖z‖ dν_i ≤ B < ∞` for every
`i` (the bound `sup_P E ‖𝔾_P‖_𝓕 < ∞` of uniform pre-Gaussianity). Then for every `ε > 0` there
is `N` such that the `ε`-packing numbers, hence the `ε`-covering numbers, of `(T, d_i)` are at
most `N` for every `i`: `sup_i N(ε, T, d_i) < ∞`. With `T = 𝓕`, `d_i = ρ_P` and `ν_i` the law
of the `P`-Brownian bridge, this is the book's `sup_P N(ε, 𝓕, ρ_P) < ∞`. -/
theorem exists_packingNumber_le_of_uniformPreGaussian {T ι : Type*}
    (d : ι → PseudoMetricSpace T) (ν : ι → Measure (LInf T)) (Γ : ι → T → T → ℝ)
    (hν : ∀ i k (c : Fin k → T), (ν i).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun a b => Γ i (c a) (c b)))
    (hpsd : ∀ i k (c : Fin k → T), (Matrix.of fun a b => Γ i (c a) (c b)).PosSemidef)
    (hdist : ∀ i, letI := d i; ∀ s t : T, dist s t ^ 2 ≤ Γ i s s - 2 * Γ i s t + Γ i t t)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hint : ∀ i, ∫⁻ z, ‖z‖ₑ ∂ν i ≤ B) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i, letI := d i;
      packingNumber ε (univ : Set T) ≤ N ∧ coveringNumber ε (univ : Set T) ≤ N := by
  set C : ℝ := √2 / (1 - Real.exp (-1)) with hC
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  have hC0 : 0 ≤ C := by positivity
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  refine ⟨⌊Real.exp (((C * (2 * B.toReal) + √(Real.log 16) * ε) / ε) ^ 2)⌋₊, fun i => ?_⟩
  let _ := d i
  have hfin : ∫⁻ z, ‖z‖ₑ ∂ν i ≠ ⊤ := ne_top_of_le_ne_top hB (hint i)
  have hD := packingNumber_le_of_gaussian (hν i) (hpsd i) (hdist i) hfin univ hε
  have hΦ := gaussIncrSup_le_two_mul hB (hint i) univ
  have hΦ0 : 0 ≤ gaussIncrSup (ν i) univ := ENNReal.toReal_nonneg
  have hmono : ⌊Real.exp (((C * gaussIncrSup (ν i) univ + √(Real.log 16) * ε) / ε) ^ 2)⌋₊ ≤
      ⌊Real.exp (((C * (2 * B.toReal) + √(Real.log 16) * ε) / ε) ^ 2)⌋₊ := by
    refine Nat.floor_le_floor (Real.exp_le_exp.2 (pow_le_pow_left₀ (by positivity) ?_ 2))
    gcongr
  have hP : packingNumber ε (univ : Set T) ≤
      (⌊Real.exp (((C * (2 * B.toReal) + √(Real.log 16) * ε) / ε) ^ 2)⌋₊ : ℕ∞) :=
    hD.trans (Nat.cast_le.2 hmono)
  exact ⟨hP, (coveringNumber_le_packingNumber ε univ).trans hP⟩

/-! ### Non-vacuity -/

/-- The sequence `a(t) = 1/(t + 1)` in `ℓ^∞(ℕ)` (for the non-vacuity example). -/
noncomputable def harmonicLInf : LInf ℕ :=
  ⟨fun t => 1 / ((t : ℝ) + 1), memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨t, rfl⟩
    show ‖(1 : ℝ) / ((t : ℝ) + 1)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
    linarith [t.cast_nonneg (α := ℝ)]⟩⟩

private theorem harmonicLInf_apply (t : ℕ) : harmonicLInf t = 1 / ((t : ℝ) + 1) := rfl

private theorem norm_harmonicLInf_le : ‖harmonicLInf‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun t => ?_
  rw [harmonicLInf_apply, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_le_one (by positivity)]
  linarith [t.cast_nonneg (α := ℝ)]

/-- The law of the Gaussian line `ξ b` in `ℓ^∞(ℕ)`, `ξ ∼ N(0, 1)`. -/
noncomputable def gaussianLineLaw (b : LInf ℕ) : Measure (LInf ℕ) :=
  (gaussianReal 0 1).map fun r : ℝ => r • b

/-- The covariance kernel `(s, t) ↦ b(s) b(t)` of `gaussianLineLaw b`. -/
def gaussianLineCov (b : LInf ℕ) (s t : ℕ) : ℝ := b s * b t

private theorem measurable_smul_line (b : LInf ℕ) : Measurable fun r : ℝ => r • b :=
  (continuous_id.smul continuous_const).measurable

/-- **Non-vacuity of `exists_packingNumber_le_of_uniformPreGaussian` with an infinite index
set.** On `T = ℕ` let `a(t) = 1/(t + 1)`, and for scales `v ∈ [1, 2]` let `ν_v` be the law of
`t ↦ v ξ a(t)` with `ξ ∼ N(0, 1)`, a centered Gaussian law on `ℓ^∞(ℕ)` with covariance
`Γ_v(s, t) = v² a(s) a(t)`. The fixed pseudometric `d(s, t) = |a(s) − a(t)|` satisfies
`d² ≤ v² (a(s) − a(t))² = Γ_v(s, s) − 2 Γ_v(s, t) + Γ_v(t, t)`, and
`E ‖v ξ a‖ ≤ 2 E |ξ| ≤ 4`. Hence the `ε`-packing and covering numbers of `(ℕ, d)` are bounded
uniformly in `v`. The statement records the model: (i) the marginals of `ν_v` are
`N(0, (Γ_v(cₐ, c_b)))`, (ii) `d² ≤ Γ_v(s, s) − 2 Γ_v(s, t) + Γ_v(t, t)`, (iii)
`∫ ‖z‖ dν_v ≤ 4`, and (iv) the uniform packing and covering bound that
`exists_packingNumber_le_of_uniformPreGaussian` derives from (i)–(iii). -/
theorem exists_packingNumber_le_of_uniformPreGaussian_example {ε : ℝ≥0} (hε : 0 < ε) :
    (∀ v : {v : ℝ // 1 ≤ v ∧ v ≤ 2}, ∀ k (c : Fin k → ℕ),
      (gaussianLineLaw (v.1 • harmonicLInf)).map (coordVec c) =
        multivariateGaussian 0
          (Matrix.of fun a b => gaussianLineCov (v.1 • harmonicLInf) (c a) (c b))) ∧
    (∀ v : {v : ℝ // 1 ≤ v ∧ v ≤ 2}, ∀ s t : ℕ, |harmonicLInf s - harmonicLInf t| ^ 2 ≤
      gaussianLineCov (v.1 • harmonicLInf) s s - 2 * gaussianLineCov (v.1 • harmonicLInf) s t +
        gaussianLineCov (v.1 • harmonicLInf) t t) ∧
    (∀ v : {v : ℝ // 1 ≤ v ∧ v ≤ 2}, ∫⁻ z, ‖z‖ₑ ∂gaussianLineLaw (v.1 • harmonicLInf) ≤ 4) ∧
    ∃ N : ℕ, ∀ _v : {v : ℝ // 1 ≤ v ∧ v ≤ 2},
      @packingNumber ℕ (PseudoMetricSpace.induced (fun t : ℕ => (1 : ℝ) / ((t : ℝ) + 1))
          inferInstance).toPseudoEMetricSpace ε univ ≤ N ∧
      @coveringNumber ℕ (PseudoMetricSpace.induced (fun t : ℕ => (1 : ℝ) / ((t : ℝ) + 1))
          inferInstance).toPseudoEMetricSpace ε univ ≤ N := by
  set d : PseudoMetricSpace ℕ :=
    PseudoMetricSpace.induced (fun t : ℕ => (1 : ℝ) / ((t : ℝ) + 1)) inferInstance with hd
  set ι := {v : ℝ // 1 ≤ v ∧ v ≤ 2}
  set ν : ι → Measure (LInf ℕ) := fun v => gaussianLineLaw (v.1 • harmonicLInf)
  set Γ : ι → ℕ → ℕ → ℝ := fun v => gaussianLineCov (v.1 • harmonicLInf)
  have h1 : ∀ v k (c : Fin k → ℕ), (ν v).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun a b => Γ v (c a) (c b)) := by
    intro v k c
    set b : LInf ℕ := v.1 • harmonicLInf
    show Measure.map (coordVec c) ((gaussianReal 0 1).map fun r : ℝ => r • b) =
      multivariateGaussian 0 (Matrix.of fun a l => b (c a) * b (c l))
    rw [Measure.map_map (continuous_coordVec c).measurable (measurable_smul_line b)]
    have hfun : (coordVec c ∘ fun r : ℝ => r • b) = fun r : ℝ => r • coordVec c b := by
      funext r
      ext j
      simp [coordVec]
    rw [hfun, gaussianReal_map_smul_eq_multivariateGaussian]
    rfl
  have h2 : ∀ v k (c : Fin k → ℕ), (Matrix.of fun a b => Γ v (c a) (c b)).PosSemidef := by
    intro v k c
    have h := Matrix.posSemidef_vecMulVec_self_star (fun j => (v.1 • harmonicLInf) (c j))
    convert h using 1
    ext j l
    simp only [Matrix.of_apply, Matrix.vecMulVec_apply, star_trivial]
    rfl
  have h3' : ∀ v, ∀ s t : ℕ,
      |harmonicLInf s - harmonicLInf t| ^ 2 ≤ Γ v s s - 2 * Γ v s t + Γ v t t := by
    intro v s t
    rw [sq_abs]
    have hv : 1 ≤ v.1 ^ 2 := by nlinarith [v.2.1]
    have hsm : ∀ u, (v.1 • harmonicLInf) u = v.1 * harmonicLInf u := fun u => rfl
    show _ ≤ (v.1 • harmonicLInf) s * (v.1 • harmonicLInf) s -
      2 * ((v.1 • harmonicLInf) s * (v.1 • harmonicLInf) t) +
      (v.1 • harmonicLInf) t * (v.1 • harmonicLInf) t
    simp only [hsm]
    nlinarith [sq_nonneg (harmonicLInf s - harmonicLInf t)]
  have h4 : ∀ v, ∫⁻ z, ‖z‖ₑ ∂ν v ≤ 4 := by
    intro v
    set b : LInf ℕ := v.1 • harmonicLInf
    have hb : ‖b‖ ≤ 2 := by
      calc ‖b‖ = |v.1| * ‖harmonicLInf‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 2 * 1 := by
            rw [abs_of_pos (by linarith [v.2.1])]
            exact mul_le_mul v.2.2 norm_harmonicLInf_le (norm_nonneg _) (by norm_num)
        _ = 2 := mul_one 2
    have hmem : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := hmem.integrable_sq
    have hsq : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 1 = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun x => sq_nonneg x)]
      have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
      have hmean : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
      rw [variance_eq_integral measurable_id.aemeasurable] at hvar
      simp only [id, hmean, sub_zero] at hvar
      rw [hvar]
      simp
    calc ∫⁻ z, ‖z‖ₑ ∂gaussianLineLaw b
        = ∫⁻ r, ‖r • b‖ₑ ∂gaussianReal 0 1 :=
          lintegral_map measurable_eNorm (measurable_smul_line b)
      _ ≤ ∫⁻ r, (2 + 2 * ENNReal.ofReal (r ^ 2)) ∂gaussianReal 0 1 := by
          refine lintegral_mono fun r => ?_
          rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num)
            (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : |r| * ‖b‖ ≤ |r| * 2 := mul_le_mul_of_nonneg_left hb (abs_nonneg r)
          nlinarith [sq_abs r, abs_nonneg r]
      _ = 2 + 2 * ∫⁻ r, ENNReal.ofReal (r ^ 2) ∂gaussianReal 0 1 := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ (by norm_num)]
      _ = 4 := by rw [hsq]; norm_num
  have h3 : ∀ v, ∀ s t : ℕ,
      @dist ℕ d.toDist s t ^ 2 ≤ Γ v s s - 2 * Γ v s t + Γ v t t := by
    intro v s t
    have hdst : @dist ℕ d.toDist s t = |harmonicLInf s - harmonicLInf t| := by
      show dist ((1 : ℝ) / ((s : ℝ) + 1)) ((1 : ℝ) / ((t : ℝ) + 1)) = _
      exact Real.dist_eq _ _
    rw [hdst]
    exact h3' v s t
  exact ⟨h1, h3', h4, exists_packingNumber_le_of_uniformPreGaussian (fun _ => d) ν Γ h1 h2 h3
    (by norm_num) h4 hε⟩

end UniformPreGaussianEntropy
end EmpiricalProcess
