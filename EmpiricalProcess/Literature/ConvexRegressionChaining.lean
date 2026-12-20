/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegressionRisk
import EmpiricalProcess.Literature.ConvexRegressionEntropy

/-!
# Kur, Gao, Guntuboyina and Sen (2024): Dudley chaining for the localized Gaussian supremum

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The paper bounds
`G_{f₀}(t, 𝓕) = E sup {⟨ξ, g − f₀⟩ₙ : g ∈ 𝓕, ℓ_{Pₙ}(g, f₀) ≤ t}` from above (Lemma 4.2,
p. 2804; Lemmas 4.7 and 4.8, p. 2807) by entropy bounds fed into Dudley's entropy bound. This
file proves that step in the fixed-design Gaussian model `Yᵢ = f₀(xᵢ) + ξᵢ`,
`ξ ~ N(0, σ² I)`, for an arbitrary class and design, and combines it with the entropy of
bounded Lipschitz convex functions (`Literature/ConvexRegressionEntropy.lean`) and the risk
bound `fixedDesignRisk_le_of_le_mul_add` (`Literature/ConvexRegressionRisk.lean`) into an
unconditional rate for the least squares estimator over `C^B_L(Ω)`.

## Main results

* `integral_finsetSup_le_of_subgaussian`: `E maxⱼ Zⱼ⁺ ≤ s (√(2(log |J| + 1)) + 1)` for
  finitely many sub-Gaussian `Zⱼ` with variance proxies at most `s²` (no independence).
* `hasSubgaussianMGF_empInner`, `integral_noiseNorm_le`: `⟨ξ, h⟩ₙ` has variance proxy
  `σ² n⁻¹ ‖h‖ₙ²`, and `E ‖ξ‖ₙ ≤ σ`.
* `expectedLocalSup_le_chaining`: **Dudley's chaining bound** for `G_{f₀}(t, F)` from finitely
  many `ℓ_{Pₙ}`-nets at dyadic scales, for any class `F ∋ f₀` and any design.
* `fixedDesignRisk_boundedLipschitzConvexClass_le`,
  `fixedDesignRisk_boundedLipschitzConvexClass_le_rate`: for `d ≥ 5`, a compact
  `Ω ⊆ B(0, R) ⊆ ℝ^d`, any design in `Ω` and any least squares selection over `C^B_L(Ω)`,
  `E ℓ²_{Pₙ}(f̂, f₀) ≤ C_d σ D n^{−2/d} √(log n) + (terms of order σD/√n and σ² log n / n)`
  with explicit constants, `D = 2(1 + L)(R + B)`.

## Relation to the paper

* The rate is a fixed-design analogue (loss `ℓ_{Pₙ}`, arbitrary design in `Ω`) of the `d ≥ 5`
  entry `r_{n,d} = n^{−2/d}` of Table 4, first row (p. 2794; random design, uniform `P`, any
  convex body; attributed by the paper to Balázs, György and Szepesvári (2015) and derived from
  the general bound (7) of Birgé and Massart (1993) and van de Geer (2000)), for the estimator
  over `C^B_L(Ω)`, with an extra factor `√(log n)`. Theorem 3.1, display (19) (p. 2800), is a
  worst-case lower bound over `C^B_L(Ω)` (`B ≥ L`) in random design:
  `n^{−2/d} (log n)^{−4(d+1)/d}`.
* The paper's fixed-design Theorems 3.3–3.6 concern the *unrestricted* estimator over `C(Ω)`
  on a grid design, and need the discrete metric entropy of Theorem 4.11 (bounds (46), (48)),
  the bracketing bound of Theorem 4.5 and the entropy lower bounds of Lemmas 4.6 and 4.10. These
  are proved at most conditionally (Theorem 4.11 only on a user-chosen interior core `⋃ S_i`,
  strictly inside the paper's `Ω₀` in general, in `ConvexRegressionDiscrete.lean`), so
  Theorems 3.3–3.6 remain conditional
  (`ConvexRegression.fixedDesignRisk_le_of_le_mul_add`,
  `ConvexRegression.ofReal_le_fixedDesignRisk_of_linear`). Lemma 4.10 and the lower bound (50)
  are proved in `ConvexRegressionLowerBound.lean`.

## Deviations

* The entropy bound carries an extra logarithm (`exists_supNet_boundedLipschitzConvexClass`),
  which becomes the factor `√(log n)` in the rate. Only the regime `d ≥ 5` is turned into a
  closed-form rate; for `d ≤ 4` the chaining bound applies as it stands, but the rate
  arithmetic is not carried out.
* Constants are explicit and the library's (Gaussian maxima through `√(2(log m + 1)) + 1`).
* As in `Literature/ConvexRegressionRisk.lean`, the risk is the lower Lebesgue integral, so the
  least squares selection need not be measurable; for a non-measurable selection this bounds only
  the lower (inner) expectation, which can be smaller than the outer expectation, and for a
  measurable selection it is the usual risk. Least squares selections over `C^B_L(Ω)` exist
  for convex `Ω` containing the design and `B, L ≥ 0`
  (`Literature/ConvexRegressionExistence.lean`), and jointly measurable ones, for every design,
  exist for compact convex `Ω` and `B, L ≥ 0`
  (`Literature/ConvexRegressionMeasurableSelection.lean`).
-/

namespace EmpiricalProcess.ConvexRegression

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

/-! ### Gaussian maxima -/

section GaussianMax

/-- The Gaussian maximal factor `√(2(log m + 1)) + 1`: the expected maximum of the positive
parts of `m` sub-Gaussian variables with variance proxy `s²` is at most `s` times this. -/
noncomputable def gaussMaxFactor (m : ℕ) : ℝ := √(2 * (Real.log m + 1)) + 1

theorem gaussMaxFactor_mono {m m' : ℕ} (h : m ≤ m') : gaussMaxFactor m ≤ gaussMaxFactor m' := by
  have hlog : Real.log m ≤ Real.log m' := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
  exact add_le_add_left (Real.sqrt_le_sqrt (by linarith)) 1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_finsetSup_toNNReal {ι : Type*} (J : Finset ι) {Z : ι → Ω → ℝ}
    (hZm : ∀ j ∈ J, Measurable (Z j)) :
    Measurable fun ω => J.sup fun j => (Z j ω).toNNReal := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (measurable_real_toNNReal.comp (hZm a (Finset.mem_insert_self a s))).sup
      (ih fun j hj => hZm j (Finset.mem_insert_of_mem hj))

/-- **Expected maximum of finitely many sub-Gaussian variables.** If `Z_j`, `j ∈ J`, are
measurable with sub-Gaussian moment generating functions `E e^{λ Z_j} ≤ e^{c_j λ²/2}`,
`c_j ≤ s²`, then `maxⱼ Z_j⁺` is integrable and `E maxⱼ Z_j⁺ ≤ s (√(2(log |J| + 1)) + 1)`. No
independence is needed. (The standard bound `E max Z_j ≤ s √(2 log |J|)`, in the library's own
form valid for every `|J|`.) -/
theorem integral_finsetSup_le_of_subgaussian [IsProbabilityMeasure P] {ι : Type*}
    (J : Finset ι) {Z : ι → Ω → ℝ} (hZm : ∀ j ∈ J, Measurable (Z j)) {c : ι → ℝ≥0}
    (hsub : ∀ j ∈ J, HasSubgaussianMGF (Z j) (c j) P) {s : ℝ} (hs : 0 < s)
    (hc : ∀ j ∈ J, (c j : ℝ) ≤ s ^ 2) :
    Integrable (fun ω => ((J.sup fun j => (Z j ω).toNNReal : ℝ≥0) : ℝ)) P ∧
      ∫ ω, ((J.sup fun j => (Z j ω).toNNReal : ℝ≥0) : ℝ) ∂P ≤ s * gaussMaxFactor J.card := by
  set M : Ω → ℝ := fun ω => ((J.sup fun j => (Z j ω).toNNReal : ℝ≥0) : ℝ) with hM
  have hMm : Measurable M := measurable_coe_nnreal_real.comp (measurable_finsetSup_toNNReal J hZm)
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => NNReal.coe_nonneg _
  have hMle : ∀ ω, ∀ X : ℝ, 0 ≤ X → (∀ j ∈ J, Z j ω ≤ X) → M ω ≤ X := by
    intro ω X hX h
    rw [hM, ← Real.coe_toNNReal X hX, NNReal.coe_le_coe]
    exact Finset.sup_le fun j hj => Real.toNNReal_le_toNNReal (h j hj)
  have hint : Integrable M P := by
    refine (integrable_finsetSum J fun j hj => (hsub j hj).integrable.abs).mono'
      hMm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM0 ω)]
    refine hMle ω _ (Finset.sum_nonneg fun j _ => abs_nonneg _) fun j hj => ?_
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Z j ω|)
      (fun j _ => abs_nonneg _) hj)
  refine ⟨hint, ?_⟩
  rcases Nat.eq_zero_or_pos J.card with h0 | hpos
  · have hJ : J = ∅ := Finset.card_eq_zero.1 h0
    have : M = fun _ => 0 := funext fun ω => by simp [hM, hJ]
    rw [this, integral_zero]
    unfold gaussMaxFactor
    positivity
  set N : ℝ := (J.card : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast hpos
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  set T := s * √(2 * (Real.log N + 1)) with hT
  have hsq1 : 1 ≤ √(2 * (Real.log N + 1)) := Real.one_le_sqrt.2 (by linarith)
  have hTs : s ≤ T := by rw [hT]; nlinarith
  have hT0 : 0 < T := hs.trans_le hTs
  set lam := T / s ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set G : Ω → ℝ := fun ω =>
    T + lam⁻¹ * (Real.exp (-(lam * T)) * ∑ j ∈ J, Real.exp (lam * Z j ω)) with hG
  have hexp : ∀ j ∈ J, Integrable (fun ω => Real.exp (lam * Z j ω)) P :=
    fun j hj => (hsub j hj).integrable_exp_mul lam
  have hGi : Integrable G P :=
    (integrable_const _).add (((integrable_finsetSum J hexp).const_mul _).const_mul _)
  have hpt : ∀ ω, M ω ≤ G ω := by
    intro ω
    refine hMle ω _ (by positivity) fun j hj => ?_
    have h1 : lam * (Z j ω - T) ≤ Real.exp (lam * (Z j ω - T)) := by
      linarith [Real.add_one_le_exp (lam * (Z j ω - T))]
    have h2 : Real.exp (lam * (Z j ω - T)) = Real.exp (-(lam * T)) * Real.exp (lam * Z j ω) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (lam * Z j ω) ≤ ∑ j ∈ J, Real.exp (lam * Z j ω) :=
      Finset.single_le_sum (f := fun j => Real.exp (lam * Z j ω)) (fun _ _ => by positivity) hj
    have h4 : Z j ω - T ≤ lam⁻¹ * Real.exp (lam * (Z j ω - T)) := by
      rw [le_inv_mul_iff₀ hlam0]; exact h1
    simp only [hG]
    rw [h2] at h4
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity :
      (0 : ℝ) ≤ lam⁻¹ * Real.exp (-(lam * T)))]
  have hmgf : ∀ j ∈ J, ∫ ω, Real.exp (lam * Z j ω) ∂P ≤ Real.exp (s ^ 2 * lam ^ 2 / 2) := by
    intro j hj
    refine ((hsub j hj).mgf_le lam).trans (Real.exp_le_exp.2 ?_)
    have := hc j hj
    gcongr
  have hGint : ∫ ω, G ω ∂P ≤ T + lam⁻¹ * (Real.exp (-(lam * T)) *
      (N * Real.exp (s ^ 2 * lam ^ 2 / 2))) := by
    simp only [hG]
    rw [integral_add (integrable_const _) (((integrable_finsetSum J hexp).const_mul _).const_mul _),
      integral_const, integral_const_mul, integral_const_mul, integral_finsetSum J hexp]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    gcongr
    calc ∑ j ∈ J, ∫ ω, Real.exp (lam * Z j ω) ∂P ≤ ∑ _j ∈ J, Real.exp (s ^ 2 * lam ^ 2 / 2) :=
          Finset.sum_le_sum hmgf
      _ = N * Real.exp (s ^ 2 * lam ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hkey : Real.exp (-(lam * T)) * (N * Real.exp (s ^ 2 * lam ^ 2 / 2)) ≤ 1 := by
    have e : -(lam * T) + s ^ 2 * lam ^ 2 / 2 = -(Real.log N + 1) := by
      have hT2 : T ^ 2 = s ^ 2 * (2 * (Real.log N + 1)) := by
        rw [hT, mul_pow, Real.sq_sqrt (by linarith)]
      rw [hlam]
      field_simp
      nlinarith [hT2]
    have : Real.exp (-(lam * T)) * (N * Real.exp (s ^ 2 * lam ^ 2 / 2)) =
        N * Real.exp (-(Real.log N + 1)) := by
      rw [← e, Real.exp_add]; ring
    rw [this, Real.exp_neg, Real.exp_add, Real.exp_log (by linarith)]
    have : (0 : ℝ) < N * Real.exp 1 := by positivity
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    exact inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlamT : lam⁻¹ ≤ s := by
    rw [hlam, inv_div, div_le_iff₀ hT0]
    nlinarith
  calc ∫ ω, M ω ∂P ≤ ∫ ω, G ω ∂P := integral_mono hint hGi hpt
    _ ≤ T + lam⁻¹ * (Real.exp (-(lam * T)) * (N * Real.exp (s ^ 2 * lam ^ 2 / 2))) := hGint
    _ ≤ T + s * 1 := by gcongr
    _ = s * gaussMaxFactor J.card := by rw [gaussMaxFactor, hT, ← hN]; ring

end GaussianMax

/-! ### The Gaussian process `⟨ξ, h⟩ₙ` -/

section Process

variable {𝒳 : Type*} {n : ℕ}

theorem hasSubgaussianMGF_gaussianReal_id (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) :=
  ⟨fun t => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
    fun t => by rw [mgf_id_gaussianReal]; simp⟩

/-- The coordinates of `ξ ~ N(0, σ² I)` are sub-Gaussian with variance proxy `σ²`. -/
theorem hasSubgaussianMGF_noiseLaw_apply (σ : ℝ) (i : Fin n) :
    HasSubgaussianMGF (fun ξ : Fin n → ℝ => ξ i) (σ ^ 2).toNNReal (noiseLaw n σ) := by
  have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal) i
  rw [← HasSubgaussianMGF.id_map_iff (measurable_pi_apply i).aemeasurable]
  unfold noiseLaw
  rw [h.map_eq]
  exact hasSubgaussianMGF_gaussianReal_id _

/-- **The empirical process is sub-Gaussian**: for any `h`, `⟨ξ, h⟩ₙ = n⁻¹ ∑ ξᵢ h(xᵢ)` with
`ξ ~ N(0, σ² I)` has variance proxy `σ² n⁻¹ ‖h‖ₙ²`, `‖h‖ₙ² = n⁻¹ ∑ h(xᵢ)²`. -/
theorem hasSubgaussianMGF_empInner (x : Fin n → 𝒳) (h : 𝒳 → ℝ) (σ : ℝ) :
    HasSubgaussianMGF (fun ξ => empInner x ξ h)
      (σ ^ 2 * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i, h (x i) ^ 2))).toNNReal (noiseLaw n σ) := by
  set r : Fin n → ℝ := fun i => (n : ℝ)⁻¹ * h (x i)
  have hind : iIndepFun (fun i (ξ : Fin n → ℝ) => r i * ξ i) (noiseLaw n σ) :=
    iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)
      (X := fun i (y : ℝ) => r i * y) fun i => (measurable_const_mul (r i)).aemeasurable
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ)
    fun i _ => (hasSubgaussianMGF_noiseLaw_apply σ i).const_mul (r i)
  have hfun : (fun ξ => empInner x ξ h) = fun ξ : Fin n → ℝ => ∑ i ∈ Finset.univ, r i * ξ i := by
    funext ξ
    simp only [empInner, Finset.mul_sum, r]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  convert hsum using 1
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = r i ^ 2 * ((σ ^ 2).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  simp only [r]
  ring

theorem continuous_empInner (x : Fin n → 𝒳) (h : 𝒳 → ℝ) :
    Continuous fun ξ : Fin n → ℝ => empInner x ξ h :=
  continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).mul continuous_const)

theorem empInner_sub (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (a b : 𝒳 → ℝ) :
    empInner x ξ (fun z => a z - b z) = empInner x ξ a - empInner x ξ b := by
  simp only [empInner, mul_sub, Finset.sum_sub_distrib]

theorem empNorm_comm (x : Fin n → 𝒳) (a b : 𝒳 → ℝ) : empNorm x a b = empNorm x b a := by
  unfold empNorm empSq
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The triangle inequality for `ℓ_{Pₙ}`. -/
theorem empNorm_le_add (x : Fin n → 𝒳) (a b c : 𝒳 → ℝ) :
    empNorm x a c ≤ empNorm x a b + empNorm x b c := by
  rw [empNorm_eq_norm_diffVec, empNorm_eq_norm_diffVec, empNorm_eq_norm_diffVec, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have : diffVec x a c = diffVec x a b + diffVec x b c := by
    ext i
    simp [diffVec]
  rw [this]
  exact norm_add_le _ _

/-- A uniform bound on the design points bounds `ℓ_{Pₙ}`. -/
theorem empNorm_le_of_forall_abs_le {x : Fin n → 𝒳} {a b : 𝒳 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, |a (x i) - b (x i)| ≤ δ) : empNorm x a b ≤ δ := by
  rw [empNorm, ← Real.sqrt_sq hδ]
  refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ i, (a (x i) - b (x i)) ^ 2 ≤ n * δ ^ 2 := by
    calc ∑ i, (a (x i) - b (x i)) ^ 2 ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = n * δ ^ 2 := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empSq]; positivity
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc empSq x a b ≤ (n : ℝ)⁻¹ * (n * δ ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = δ ^ 2 := by rw [inv_mul_cancel_left₀ hn'.ne']

/-- `E ξᵢ² = σ²` for `ξ ~ N(0, σ² I)`. -/
theorem integral_sq_noiseLaw (σ : ℝ) (i : Fin n) :
    ∫ ξ, ξ i ^ 2 ∂noiseLaw n σ = σ ^ 2 := by
  rw [integral_noiseLaw (f := fun ξ : Fin n → ℝ => ξ i ^ 2) ((continuous_apply i).pow 2)]
  simp only [mul_pow]
  rw [integral_const_mul]
  have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have key : ∫ y, y ^ 2 ∂gaussianReal 0 1 = ∫ a, a i ^ 2 ∂GaussianComparison.gaussPi (Fin n) := by
    rw [← h.map_eq, integral_map h.measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable]
  rw [← key]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (X := fun x : ℝ => x) aemeasurable_id' (by
    simp)] at hv
  rw [hv]
  simp

private lemma noise_sq_integral_le (σ : ℝ) :
    Integrable (fun ξ : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, ξ i ^ 2) (noiseLaw n σ) ∧
    (∫ ξ, (n : ℝ)⁻¹ * ∑ i, ξ i ^ 2 ∂noiseLaw n σ) ≤ σ ^ 2 := by
  have hsq : ∀ i, Integrable (fun ξ : Fin n → ℝ => ξ i ^ 2) (noiseLaw n σ) := fun i =>
    ((hasSubgaussianMGF_noiseLaw_apply σ i).memLp 2).integrable_sq
  have hQ : Integrable (fun ξ : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, ξ i ^ 2) (noiseLaw n σ) :=
    (integrable_finsetSum Finset.univ fun i _ => hsq i).const_mul (n : ℝ)⁻¹
  have hint : ∫ ξ, (n : ℝ)⁻¹ * ∑ i, ξ i ^ 2 ∂noiseLaw n σ ≤ σ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hsq i]
    simp only [integral_sq_noiseLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    · rw [inv_mul_cancel_left₀ (Nat.cast_pos.2 hn).ne']
  exact ⟨hQ, hint⟩

private lemma integral_sqrt_le_of_integral_le_sq {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] (f : A → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hf : ∀ x, 0 ≤ f x) (hs : Integrable (fun x => √(f x)) μ)
    (hQ : Integrable f μ) (hint : ∫ x, f x ∂μ ≤ σ ^ 2) : ∫ x, √(f x) ∂μ ≤ σ := by
  have hpt : ∀ x, √(f x) ≤ (f x + σ ^ 2) / (2 * σ) := by
    intro x
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (hf x), sq_nonneg (√(f x) - σ)]
  calc
    _ ≤ ∫ x, (f x + σ ^ 2) / (2 * σ) ∂μ :=
      integral_mono hs ((hQ.add (integrable_const (σ ^ 2))).div_const (2 * σ)) hpt
    _ = ((∫ x, f x ∂μ) + σ ^ 2) / (2 * σ) := by
      rw [integral_div, integral_add hQ (integrable_const _), integral_const]
      simp
    _ ≤ (σ ^ 2 + σ ^ 2) / (2 * σ) := by gcongr
    _ = σ := by field_simp; ring

/-- `E ‖ξ‖ₙ ≤ σ` for `ξ ~ N(0, σ² I)`, `σ > 0` (Jensen's inequality, through
`√a ≤ (a + σ²)/(2σ)`). -/
theorem integral_noiseNorm_le {σ : ℝ} (hσ : 0 < σ) :
    ∫ ξ, noiseNorm ξ ∂noiseLaw n σ ≤ σ := by
  obtain ⟨hQ, hint⟩ := noise_sq_integral_le (n := n) σ
  exact integral_sqrt_le_of_integral_le_sq (μ := noiseLaw n σ)
    (fun ξ => (n : ℝ)⁻¹ * ∑ i, ξ i ^ 2) hσ (fun _ => by positivity)
    integrable_noiseNorm hQ hint

end Process

/-! ### Dudley chaining over `ℓ_{Pₙ}`-nets -/

section Chaining

variable {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ : 𝒳 → ℝ} {σ : ℝ}

/-- The positive part of the maximum of `⟨ξ, a − b⟩ₙ` over a finite set `J` of pairs `(a, b)`. -/
noncomputable def pairMax (x : Fin n → 𝒳) (J : Finset ((𝒳 → ℝ) × (𝒳 → ℝ))) (ξ : Fin n → ℝ) :
    ℝ :=
  ((J.sup fun p => (empInner x ξ (fun z => p.1 z - p.2 z)).toNNReal : ℝ≥0) : ℝ)

theorem le_pairMax {J : Finset ((𝒳 → ℝ) × (𝒳 → ℝ))} {p : (𝒳 → ℝ) × (𝒳 → ℝ)} (hp : p ∈ J)
    (ξ : Fin n → ℝ) : empInner x ξ (fun z => p.1 z - p.2 z) ≤ pairMax x J ξ :=
  by
    have h := Finset.le_sup (s := J) (b := p)
      (f := fun q : (𝒳 → ℝ) × (𝒳 → ℝ) => (empInner x ξ (fun z => q.1 z - q.2 z)).toNNReal) hp
    exact (Real.le_coe_toNNReal (empInner x ξ (fun z => p.1 z - p.2 z))).trans
      (NNReal.coe_le_coe.2 h)

/-- **Gaussian maximal inequality for the empirical process**: if every pair in `J` is within
`ℓ_{Pₙ}`-distance `ρ > 0`, then `E max_{(a,b) ∈ J} ⟨ξ, a − b⟩ₙ⁺ ≤ σρ/√n · (√(2(log |J| + 1)) + 1)`
for `ξ ~ N(0, σ² I)`. -/
theorem integral_pairMax_le (hσ : 0 < σ) (hn : 0 < n) (J : Finset ((𝒳 → ℝ) × (𝒳 → ℝ)))
    {ρ : ℝ} (hρ : 0 < ρ) (hJ : ∀ p ∈ J, empNorm x p.1 p.2 ≤ ρ) :
    Integrable (pairMax x J) (noiseLaw n σ) ∧
      ∫ ξ, pairMax x J ξ ∂noiseLaw n σ ≤ σ * ρ / √n * gaussMaxFactor J.card := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine integral_finsetSup_le_of_subgaussian J
    (fun p _ => (continuous_empInner x _).measurable)
    (fun p _ => hasSubgaussianMGF_empInner x (fun z => p.1 z - p.2 z) σ) (by positivity)
    fun p hp => ?_
  rw [Real.coe_toNNReal _ (by positivity), div_pow, mul_pow, Real.sq_sqrt hn'.le]
  have h1 : empSq x p.1 p.2 ≤ ρ ^ 2 := by
    rw [← sq_empNorm]; exact pow_le_pow_left₀ (empNorm_nonneg _ _ _) (hJ p hp) 2
  have h2 : (n : ℝ)⁻¹ * ∑ i, (p.1 (x i) - p.2 (x i)) ^ 2 = empSq x p.1 p.2 := rfl
  rw [h2, le_div_iff₀ hn']
  have : σ ^ 2 * ((n : ℝ)⁻¹ * empSq x p.1 p.2) * n = σ ^ 2 * empSq x p.1 p.2 := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg σ)

/-- **Dudley's chaining bound for the localized Gaussian supremum** (the device behind
Lemmas 4.2, 4.7 and 4.8 of Kur, Gao, Guntuboyina and Sen (2024), pp. 2804–2807, which apply
Dudley's entropy bound to the entropy bounds of Sections 4.3.1 and 4.4; cf. van der Vaart and
Wellner (2023), Corollary 2.2.9). Let `f₀ ∈ F`, `σ > 0`, `n > 0`, `t ≥ 0`, `ε > 0`, `K ∈ ℕ`, and let
`S₀, …, S_K` be finite sets of functions such that every `g ∈ F` with `ℓ_{Pₙ}(g, f₀) ≤ t` is
within `ℓ_{Pₙ}`-distance `ε 2^{−k}` of some member of `S_k`. Then, with
`Λ(m) = √(2(log m + 1)) + 1`,
`G_{f₀}(t, F) ≤ σ/√n ((t + ε) Λ(|S₀|) + ∑_{k<K} 3ε 2^{−(k+1)} Λ(|S_{k+1}| |S_k|)) + σ ε 2^{−K}`.

The chain `g ↦ π₀g, π₁g, …, π_K g` telescopes `⟨ξ, g − f₀⟩ₙ`; each link is bounded by a
Gaussian maximum over a finite set of pairs, and the last remainder by `‖ξ‖ₙ ε 2^{−K}`
(`E ‖ξ‖ₙ ≤ σ`). The nets need not lie in `F`, and no measurability of `F` is needed. -/
theorem expectedLocalSup_le_chaining (h₀ : f₀ ∈ F) (hσ : 0 < σ) (hn : 0 < n) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (K : ℕ) (S : ℕ → Finset (𝒳 → ℝ))
    (hnet : ∀ k ≤ K, ∀ g ∈ F, empNorm x g f₀ ≤ t → ∃ c ∈ S k, empNorm x g c ≤ ε / 2 ^ k) :
    expectedLocalSup F x f₀ σ t ≤
      σ / √n * ((t + ε) * gaussMaxFactor (S 0).card +
        ∑ k ∈ Finset.range K, 3 * ε / 2 ^ (k + 1) *
          gaussMaxFactor ((S (k + 1)).card * (S k).card)) + σ * (ε / 2 ^ K) := by
  classical
  set J₀ := ((S 0) ×ˢ {f₀}).filter fun p => empNorm x p.1 p.2 ≤ t + ε
  set J : ℕ → Finset ((𝒳 → ℝ) × (𝒳 → ℝ)) := fun k =>
    ((S (k + 1)) ×ˢ (S k)).filter fun p => empNorm x p.1 p.2 ≤ 3 * ε / 2 ^ (k + 1)
  have hρ : ∀ k : ℕ, 0 < 3 * ε / 2 ^ (k + 1) := fun k => by positivity
  have hI₀ := integral_pairMax_le hσ hn J₀ (by positivity : 0 < t + ε)
    fun p hp => (Finset.mem_filter.1 hp).2
  have hI : ∀ k, Integrable (pairMax x (J k)) (noiseLaw n σ) ∧
      ∫ ξ, pairMax x (J k) ξ ∂noiseLaw n σ ≤
        σ * (3 * ε / 2 ^ (k + 1)) / √n * gaussMaxFactor (J k).card := fun k =>
    integral_pairMax_le hσ hn (J k) (hρ k) fun p hp => (Finset.mem_filter.1 hp).2
  -- the pointwise chaining bound
  have hpt : ∀ ξ, localSupReal F x f₀ ξ t ≤ pairMax x J₀ ξ +
      ∑ k ∈ Finset.range K, pairMax x (J k) ξ + ε / 2 ^ K * noiseNorm ξ := by
    intro ξ
    refine localSupReal_le h₀ ht fun g hg hgt => ?_
    have hc : ∀ k, ∃ c : 𝒳 → ℝ, k ≤ K → c ∈ S k ∧ empNorm x g c ≤ ε / 2 ^ k := fun k => by
      by_cases hk : k ≤ K
      · obtain ⟨c, hc, hcd⟩ := hnet k hk g hg hgt
        exact ⟨c, fun _ => ⟨hc, hcd⟩⟩
      · exact ⟨f₀, fun h => absurd h hk⟩
    choose c hc using hc
    have hdec : empInner x ξ (fun z => g z - f₀ z) =
        empInner x ξ (fun z => c 0 z - f₀ z) +
          ∑ k ∈ Finset.range K, empInner x ξ (fun z => c (k + 1) z - c k z) +
          empInner x ξ (fun z => g z - c K z) := by
      simp only [empInner_sub]
      rw [Finset.sum_range_sub (fun k => empInner x ξ (c k))]
      ring
    rw [hdec]
    refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)) ?_
    · refine le_pairMax (p := (c 0, f₀)) (Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(hc 0 (Nat.zero_le K)).1, Finset.mem_singleton_self f₀⟩, ?_⟩) ξ
      calc empNorm x (c 0) f₀ ≤ empNorm x (c 0) g + empNorm x g f₀ := empNorm_le_add x _ _ _
        _ ≤ ε / 2 ^ 0 + t := by
            rw [empNorm_comm]; exact add_le_add (hc 0 (Nat.zero_le K)).2 hgt
        _ = t + ε := by rw [pow_zero, div_one, add_comm]
    · have hk' : k + 1 ≤ K := Finset.mem_range.1 hk
      refine le_pairMax (p := (c (k + 1), c k)) (Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(hc (k + 1) hk').1, (hc k (by omega)).1⟩, ?_⟩) ξ
      calc empNorm x (c (k + 1)) (c k) ≤ empNorm x (c (k + 1)) g + empNorm x g (c k) :=
            empNorm_le_add x _ _ _
        _ ≤ ε / 2 ^ (k + 1) + ε / 2 ^ k := by
            rw [empNorm_comm]; exact add_le_add (hc (k + 1) hk').2 (hc k (by omega)).2
        _ = 3 * ε / 2 ^ (k + 1) := by rw [pow_succ]; field_simp; ring
    · calc empInner x ξ (fun z => g z - c K z) ≤ noiseNorm ξ * empNorm x g (c K) :=
            empInner_le_noiseNorm_mul x ξ g (c K)
        _ ≤ noiseNorm ξ * (ε / 2 ^ K) :=
            mul_le_mul_of_nonneg_left (hc K le_rfl).2 (noiseNorm_nonneg ξ)
        _ = ε / 2 ^ K * noiseNorm ξ := mul_comm _ _
  have hsumI : Integrable (fun ξ => ∑ k ∈ Finset.range K, pairMax x (J k) ξ) (noiseLaw n σ) :=
    integrable_finsetSum _ fun k _ => (hI k).1
  have hcard₀ : J₀.card ≤ (S 0).card := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_singleton, mul_one]
  have hcard : ∀ k, (J k).card ≤ (S (k + 1)).card * (S k).card := fun k => by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product]
  have hs0 : 0 ≤ σ / √n := by positivity
  calc expectedLocalSup F x f₀ σ t
      ≤ ∫ ξ, (pairMax x J₀ ξ + ∑ k ∈ Finset.range K, pairMax x (J k) ξ +
          ε / 2 ^ K * noiseNorm ξ) ∂noiseLaw n σ :=
        integral_mono (integrable_localSupReal h₀ ht)
          ((hI₀.1.add hsumI).add (integrable_noiseNorm.const_mul _)) hpt
    _ = ∫ ξ, pairMax x J₀ ξ ∂noiseLaw n σ +
          ∑ k ∈ Finset.range K, ∫ ξ, pairMax x (J k) ξ ∂noiseLaw n σ +
          ε / 2 ^ K * ∫ ξ, noiseNorm ξ ∂noiseLaw n σ := by
        have hA : Integrable (fun ξ => pairMax x J₀ ξ +
            ∑ k ∈ Finset.range K, pairMax x (J k) ξ) (noiseLaw n σ) := hI₀.1.add hsumI
        have hB : Integrable (fun ξ => ε / 2 ^ K * noiseNorm ξ) (noiseLaw n σ) :=
          integrable_noiseNorm.const_mul _
        rw [integral_add hA hB, integral_add hI₀.1 hsumI,
          integral_finsetSum _ fun k _ => (hI k).1, integral_const_mul]
    _ ≤ σ / √n * ((t + ε) * gaussMaxFactor (S 0).card) +
          ∑ k ∈ Finset.range K, σ / √n * (3 * ε / 2 ^ (k + 1) *
            gaussMaxFactor ((S (k + 1)).card * (S k).card)) + ε / 2 ^ K * σ := by
        refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_))
          (mul_le_mul_of_nonneg_left (integral_noiseNorm_le hσ) (by positivity))
        · refine hI₀.2.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (gaussMaxFactor_mono hcard₀) (by positivity)) hs0))
        · refine (hI k).2.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (gaussMaxFactor_mono (hcard k)) (hρ k).le) hs0))
    _ = _ := by rw [← Finset.mul_sum, mul_add]; ring

end Chaining

/-! ### Factor and entropy arithmetic -/

section Arith

theorem gaussMaxFactor_le_of_log_le {m : ℕ} {h : ℝ} (h1 : 1 ≤ h) (hm : Real.log m ≤ h) :
    gaussMaxFactor m ≤ 3 * √h := by
  unfold gaussMaxFactor
  have hs : √(2 * (Real.log m + 1)) ≤ 2 * √h := by
    rw [show 2 * √h = √(2 ^ 2 * h) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1' : 1 ≤ √h := Real.one_le_sqrt.2 h1
  linarith

private theorem log_natCast_mul_le (m m' : ℕ) :
    Real.log ((m * m' : ℕ) : ℝ) ≤ Real.log m + Real.log m' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.log_natCast_nonneg]
  rcases Nat.eq_zero_or_pos m' with rfl | hm'
  · simp [Real.log_natCast_nonneg]
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

private theorem sqrt_pow_eq (b : ℝ) (hb : 0 ≤ b) (j : ℕ) : √(b ^ j) = √b ^ j := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg b) j), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt hb]

variable {d : ℕ}

/-- The constant `3(d + 1)² (6√(d + 1))^d` of `exists_supNet_boundedLipschitzConvexClass`. -/
noncomputable def lipEntropyConst (d : ℕ) : ℝ := 3 * (d + 1) ^ 2 * (6 * √(d + 1)) ^ d

/-- The growth ratio `2^{d/4}/2` of the chaining sum for `C^B_L(Ω)`; it exceeds `1` exactly
when `d > 4`. -/
noncomputable def chainRatio (d : ℕ) : ℝ := √(√2 ^ d) / 2

theorem one_le_lipEntropyConst (d : ℕ) : 1 ≤ lipEntropyConst d := by
  unfold lipEntropyConst
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (1 : ℝ) ≤ (d + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hs : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
  have h2 : (1 : ℝ) ≤ (6 * √((d : ℝ) + 1)) ^ d := one_le_pow₀ (by linarith)
  nlinarith

private theorem sq_sqrt_sqrt_two_pow (d : ℕ) : √(√2 ^ d) ^ 2 = √2 ^ d :=
  Real.sq_sqrt (pow_nonneg (Real.sqrt_nonneg 2) d)

private theorem sqrt_sqrt_two_pow_pow_four (d : ℕ) : √(√2 ^ d) ^ 4 = 2 ^ d := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt_sqrt_two_pow, ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (by norm_num)]

theorem one_lt_chainRatio (hd : 5 ≤ d) : 1 < chainRatio d := by
  unfold chainRatio
  have ha0 : 0 ≤ √(√2 ^ d) := Real.sqrt_nonneg _
  by_contra h
  push Not at h
  have h2 : √(√2 ^ d) ≤ 2 := by linarith
  have h4 := pow_le_pow_left₀ ha0 h2 4
  rw [sqrt_sqrt_two_pow_pow_four] at h4
  have h5 : (2 : ℝ) ^ 5 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  norm_num at h4 h5
  linarith

/-- `√(2^k)^d = (2^{d/4})^{2k}`. -/
private theorem sqrt_two_pow_pow_eq (d k : ℕ) : √((2 : ℝ) ^ k) ^ d = √(√2 ^ d) ^ (2 * k) := by
  rw [sqrt_pow_eq 2 (by norm_num), pow_mul, sq_sqrt_sqrt_two_pow, ← pow_mul, ← pow_mul,
    mul_comm]

end Arith

/-! ### The rate of the least squares estimator over `C^B_L(Ω)` for `d ≥ 5` -/

section Rate

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {R B L : ℝ} {n : ℕ}
  {x : Fin n → EuclideanSpace ℝ (Fin d)}

/-- **Empirical nets of `C^B_L(Ω)` at dyadic scales**: for a design in `Ω` and
`D = 2(1 + L)(R + B) > 0`, the class has an `ℓ_{Pₙ}`-net at scale `D 2^{−k}` with
`log #S ≤ A_d (2^{d/4})^{2k} log(10√(d + 1) 2^k)`, `A_d = lipEntropyConst d`
(`exists_supNet_boundedLipschitzConvexClass`). -/
theorem exists_empNet_boundedLipschitzConvexClass (hΩ : IsCompact Ω)
    (hΩR : Ω ⊆ Metric.closedBall 0 R) (hL : 0 ≤ L) (hD : 0 < 2 * (1 + L) * (R + B))
    (hx : ∀ i, x i ∈ Ω) (k : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ g ∈ boundedLipschitzConvexClass Ω B L, ∃ c ∈ S,
        empNorm x g c ≤ 2 * (1 + L) * (R + B) / 2 ^ k) ∧
      Real.log S.card ≤ lipEntropyConst d * √(√2 ^ d) ^ (2 * k) *
        Real.log (10 * √(d + 1) * 2 ^ k) := by
  set D := 2 * (1 + L) * (R + B) with hDdef
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hδ : 0 < D / 2 ^ k := by positivity
  have hδD : D / 2 ^ k ≤ D := div_le_self hD.le h2k
  obtain ⟨S, -, hnet, hcard⟩ := exists_supNet_boundedLipschitzConvexClass hΩ hΩR hL hδ hδD
  refine ⟨S, fun g hg => ?_, ?_⟩
  · obtain ⟨c, hc, hgc⟩ := hnet g hg
    exact ⟨c, hc, empNorm_le_of_forall_abs_le hδ.le fun i => hgc (x i) (hx i)⟩
  · have e1 : D / (D / 2 ^ k) = 2 ^ k := by field_simp
    have e2 : 10 * √((d : ℝ) + 1) * D / (D / 2 ^ k) = 10 * √((d : ℝ) + 1) * 2 ^ k := by
      field_simp
    rw [e1, e2, sqrt_two_pow_pow_eq] at hcard
    exact hcard.trans_eq (by rw [lipEntropyConst])

/-- **The rate of the least squares estimator over `C^B_L(Ω)` in dimension `d ≥ 5`**,
unconditionally, for every design in `Ω`: a fixed-design analogue (loss `ℓ_{Pₙ}`, arbitrary
design in `Ω`) of the `d ≥ 5` entry `r_{n,d} = n^{−2/d}` of Table 4, first row, of Kur, Gao,
Guntuboyina and Sen (2024), p. 2794 (random design, uniform `P`; attributed by the paper to
Balázs, György and Szepesvári (2015)); Theorem 3.1, display (19), p. 2800, is the matching
worst-case lower bound over `C^B_L(Ω)` (`B ≥ L`) in random design. Let `Ω ⊆ B(0, R) ⊆ ℝ^d` be
compact, `L ≥ 0`, `D = 2(1 + L)(R + B) > 0`,
`x₁, …, xₙ ∈ Ω`, `σ > 0`, `f₀ ∈ C^B_L(Ω)` and `f̂` any least squares selection over
`C^B_L(Ω)`. For every `K ∈ ℕ` with `2^{dK} ≤ n²`, with `A = lipEntropyConst d`,
`ℓ = log(10√(d + 1) 2^K)` and `r = chainRatio d = 2^{d/4}/2 > 1`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 288 A ℓ σ²/n + 24 √(Aℓ) D σ/√n + 8 (9 √(2Aℓ) r/(r − 1) + 1) D σ 2^{−K}
  + 16 π² σ²/n`.
With `K = ⌊log₂(n²)/d⌋` (`fixedDesignRisk_boundedLipschitzConvexClass_le_rate`),
`2^{−K} < 2 n^{−2/d}` and `ℓ ≲ log n`, so the risk is `O(σ D n^{−2/d} √(log n))` for fixed `σ`,
`D` and `d ≥ 5`: the rate `n^{−2/d}` of the paper's random-design worst-case lower bound
(Theorem 3.1, (19)), up to logarithms.

Proof: Dudley chaining (`expectedLocalSup_le_chaining`) over the nets
`exists_empNet_boundedLipschitzConvexClass` at scales `D 2^{−k}`, `k ≤ K`, gives
`G_{f₀}(t) ≤ K₁(t + D) + K₂` (the shape of Lemma 4.7, display (45), for `d ≥ 5`), and
`fixedDesignRisk_le_of_le_mul_add` turns it into the risk bound. Deviations: the entropy bound
carries an extra logarithm (`exists_supNet_boundedLipschitzConvexClass`), so the rate has the
factor `√(log n)`; the constants are explicit and the library's; the risk is the lower integral
(`fixedDesignRisk`), so the selection `f̂` need not be measurable; for a non-measurable
selection this bounds only the lower (inner) expectation, which can be smaller than the outer
expectation, and for a measurable selection it is the usual risk. -/
theorem fixedDesignRisk_boundedLipschitzConvexClass_le (hd : 5 ≤ d) (hΩ : IsCompact Ω)
    (hΩR : Ω ⊆ Metric.closedBall 0 R) (hL : 0 ≤ L) (hRB : 0 < R + B) (hn : 0 < n)
    (hx : ∀ i, x i ∈ Ω) {σ : ℝ} (hσ : 0 < σ) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : f₀ ∈ boundedLipschitzConvexClass Ω B L)
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (boundedLipschitzConvexClass Ω B L) x Y (est Y)) {K : ℕ}
    (hK : 2 ^ (d * K) ≤ n ^ 2) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (288 * lipEntropyConst d * Real.log (10 * √(d + 1) * 2 ^ K) * σ ^ 2 / n +
        24 * √(lipEntropyConst d * Real.log (10 * √(d + 1) * 2 ^ K)) *
          (2 * (1 + L) * (R + B)) * σ / √n +
        8 * (9 * √(2 * (lipEntropyConst d * Real.log (10 * √(d + 1) * 2 ^ K))) *
          (chainRatio d / (chainRatio d - 1)) + 1) * (2 * (1 + L) * (R + B)) * σ / 2 ^ K +
        16 * π ^ 2 * σ ^ 2 / n) := by
  set A := lipEntropyConst d with hAdef
  set ℓ := Real.log (10 * √((d : ℝ) + 1) * 2 ^ K) with hℓdef
  set D := 2 * (1 + L) * (R + B) with hDdef
  set a := √(√2 ^ d) with hadef
  set r := chainRatio d with hrdef
  have hD : 0 < D := mul_pos (mul_pos two_pos (by linarith)) hRB
  have hA1 : 1 ≤ A := one_le_lipEntropyConst d
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlogE : ∀ j : ℕ, 1 ≤ Real.log (10 * √((d : ℝ) + 1) * 2 ^ j) := by
    intro j
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h3 := Real.exp_one_lt_d9
    nlinarith
  have hℓ1 : 1 ≤ ℓ := hlogE K
  have ha2 : 2 < a := by
    have := one_lt_chainRatio hd
    rw [chainRatio] at this
    linarith
  have ha1 : 1 ≤ a := by linarith
  have hr : r = a / 2 := rfl
  have hr1 : 1 < r := one_lt_chainRatio hd
  -- the nets and their entropy
  have hnets := fun k => exists_empNet_boundedLipschitzConvexClass (B := B) hΩ hΩR hL hD hx k
  choose S hSnet hScard using hnets
  have hlogS : ∀ k ≤ K, Real.log (S k).card ≤ A * a ^ (2 * k) * ℓ := by
    intro k hk
    refine (hScard k).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
      (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  -- the Gaussian factors
  have hΛ₀ : gaussMaxFactor (S 0).card ≤ 3 * √(A * ℓ) :=
    gaussMaxFactor_le_of_log_le (by nlinarith) (by simpa using hlogS 0 (Nat.zero_le K))
  have hΛ : ∀ k ∈ Finset.range K, gaussMaxFactor ((S (k + 1)).card * (S k).card) ≤
      3 * √(2 * (A * ℓ)) * a ^ (k + 1) := by
    intro k hk
    have hk' : k + 1 ≤ K := Finset.mem_range.1 hk
    have hH : 1 ≤ A * a ^ (2 * (k + 1)) * ℓ := by
      have : 1 ≤ a ^ (2 * (k + 1)) := one_le_pow₀ ha1
      nlinarith [mul_le_mul hA1 this zero_le_one (by linarith)]
    have h1 := hlogS (k + 1) hk'
    have h2 : Real.log (S k).card ≤ A * a ^ (2 * (k + 1)) * ℓ := by
      refine (hlogS k (by omega)).trans ?_
      gcongr
      all_goals omega
    have h3 := gaussMaxFactor_le_of_log_le (m := (S (k + 1)).card * (S k).card)
      (h := 2 * (A * a ^ (2 * (k + 1)) * ℓ)) (by linarith)
      ((log_natCast_mul_le _ _).trans (by linarith))
    refine h3.trans_eq ?_
    rw [show 2 * (A * a ^ (2 * (k + 1)) * ℓ) = 2 * (A * ℓ) * (a ^ (k + 1)) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  -- the chaining sum
  have haK : a ^ K ≤ √(n : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by positivity) hsn.le (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, mul_comm, pow_mul, sqrt_sqrt_two_pow_pow_four,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hn'.le, ← pow_mul]
    exact_mod_cast hK
  have hgeom : ∑ k ∈ Finset.range K, r ^ (k + 1) ≤ r * r ^ K / (r - 1) := by
    have e : ∑ k ∈ Finset.range K, r ^ (k + 1) = r * ((r ^ K - 1) / (r - 1)) := by
      rw [← geom_sum_eq hr1.ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, mul_div_assoc']
    gcongr
    all_goals linarith
  have hrK : r ^ K / √(n : ℝ) ≤ 1 / 2 ^ K := by
    rw [hr, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
  have hsum : ∑ k ∈ Finset.range K, 3 * D / 2 ^ (k + 1) *
      gaussMaxFactor ((S (k + 1)).card * (S k).card) ≤
        9 * D * √(2 * (A * ℓ)) * (r * r ^ K / (r - 1)) := by
    calc ∑ k ∈ Finset.range K, 3 * D / 2 ^ (k + 1) *
          gaussMaxFactor ((S (k + 1)).card * (S k).card)
        ≤ ∑ k ∈ Finset.range K, 9 * D * √(2 * (A * ℓ)) * r ^ (k + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          refine (mul_le_mul_of_nonneg_left (hΛ k hk) (by positivity)).trans_eq ?_
          rw [hr, div_pow]
          field_simp
          ring
      _ = 9 * D * √(2 * (A * ℓ)) * ∑ k ∈ Finset.range K, r ^ (k + 1) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (by positivity)
  -- the bound `G(t) ≤ K₁ (t + D) + K₂`
  set K₁ := 3 * σ * √(A * ℓ) / √(n : ℝ) with hK₁
  set K₂ := (9 * √(2 * (A * ℓ)) * (r / (r - 1)) + 1) * D * σ / 2 ^ K with hK₂
  have hK₁0 : 0 < K₁ := by
    have : 0 < √(A * ℓ) := Real.sqrt_pos.2 (by nlinarith)
    positivity
  have hK₂0 : 0 ≤ K₂ := by
    have : 0 < r - 1 := by linarith
    positivity
  have hG : ∀ t, 0 < t → expectedLocalSup (boundedLipschitzConvexClass Ω B L) x f₀ σ t ≤
      K₁ * (t + (D + K₂ / K₁)) := by
    intro t ht
    have hch := expectedLocalSup_le_chaining hf₀ hσ hn ht.le hD K S
      fun k _ g hg _ => hSnet k g hg
    refine hch.trans ?_
    have hr0 : 0 < r - 1 := by linarith
    have e : K₁ * (t + (D + K₂ / K₁)) = K₁ * (t + D) + K₂ := by field_simp; ring
    rw [e]
    have hb1 : σ / √(n : ℝ) * ((t + D) * gaussMaxFactor (S 0).card) ≤ K₁ * (t + D) := by
      rw [hK₁]
      have := mul_le_mul_of_nonneg_left hΛ₀ (by positivity : 0 ≤ σ / √(n : ℝ) * (t + D))
      calc _ = σ / √(n : ℝ) * (t + D) * gaussMaxFactor (S 0).card := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have hb2 : σ / √(n : ℝ) * ∑ k ∈ Finset.range K, 3 * D / 2 ^ (k + 1) *
        gaussMaxFactor ((S (k + 1)).card * (S k).card) + σ * (D / 2 ^ K) ≤ K₂ := by
      have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ σ / √(n : ℝ))
      have h2 : σ / √(n : ℝ) * (9 * D * √(2 * (A * ℓ)) * (r * r ^ K / (r - 1))) =
          9 * D * √(2 * (A * ℓ)) * σ * (r / (r - 1)) * (r ^ K / √(n : ℝ)) := by
        field_simp
      have h3 : 9 * D * √(2 * (A * ℓ)) * σ * (r / (r - 1)) * (r ^ K / √(n : ℝ)) ≤
          9 * D * √(2 * (A * ℓ)) * σ * (r / (r - 1)) * (1 / 2 ^ K) :=
        mul_le_mul_of_nonneg_left hrK (by positivity)
      have h4 : 9 * D * √(2 * (A * ℓ)) * σ * (r / (r - 1)) * (1 / 2 ^ K) + σ * (D / 2 ^ K) =
          K₂ := by
        rw [hK₂]; field_simp
      linarith
    nlinarith [hb1, hb2]
  have hrisk := fixedDesignRisk_le_of_le_mul_add
    ((convex_boundedLipschitzConvexClass Ω B L).starConvex hf₀) hlse hσ hn hK₁0.le
    (by positivity : 0 ≤ D + K₂ / K₁) hG
  refine hrisk.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `(4K₁ + 2√(K₁ L'))² ≤ 32 K₁² + 8 K₁ L'`
  set L' := D + K₂ / K₁ with hL'
  have hKL : 0 ≤ K₁ * L' := by positivity
  have hsq : √(K₁ * L') ^ 2 = K₁ * L' := Real.sq_sqrt hKL
  have h1 : (4 * K₁ + 2 * √(K₁ * L')) ^ 2 ≤ 32 * K₁ ^ 2 + 8 * (K₁ * L') := by
    nlinarith [sq_nonneg (4 * K₁ - 2 * √(K₁ * L'))]
  have h2 : 32 * K₁ ^ 2 = 288 * A * ℓ * σ ^ 2 / n := by
    rw [hK₁, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn'.le]
    ring
  have h3 : 8 * (K₁ * L') = 24 * √(A * ℓ) * D * σ / √(n : ℝ) +
      8 * (9 * √(2 * (A * ℓ)) * (r / (r - 1)) + 1) * D * σ / 2 ^ K := by
    rw [hL', mul_add, mul_div_cancel₀ _ hK₁0.ne', hK₁, hK₂]
    ring
  linarith

/-- **The `n^{−2/d}` rate of the least squares estimator over `C^B_L(Ω)`, `d ≥ 5`**
(`fixedDesignRisk_boundedLipschitzConvexClass_le` with `K = ⌊log₂(n²)⌋ / d`). Under the
hypotheses there, with `A = lipEntropyConst d`, `ℓ = log(10√(d + 1)) + (2/d) log n`,
`r = chainRatio d` and `D = 2(1 + L)(R + B)`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 288 A ℓ σ²/n + 24 √(Aℓ) D σ/√n
  + 16 (9 √(2Aℓ) r/(r − 1) + 1) D σ n^{−2/d} + 16 π² σ²/n`.
For fixed `d ≥ 5`, `D` and `σ` the right side is `O(n^{−2/d} √(log n))`, since
`1/2 > 2/d`. This is the rate `n^{−2/d}` (up to logarithms) of the worst-case lower bound over
`C^B_L(Ω)` (`B ≥ L`) of Theorem 3.1, display (19), of Kur, Gao, Guntuboyina and Sen (2024),
p. 2800, which is stated in random design; the `n^{−4/(d+4)}` minimax rate (Table 2, p. 2793)
is faster. -/
theorem fixedDesignRisk_boundedLipschitzConvexClass_le_rate (hd : 5 ≤ d) (hΩ : IsCompact Ω)
    (hΩR : Ω ⊆ Metric.closedBall 0 R) (hL : 0 ≤ L) (hRB : 0 < R + B) (hn : 0 < n)
    (hx : ∀ i, x i ∈ Ω) {σ : ℝ} (hσ : 0 < σ) {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀ : f₀ ∈ boundedLipschitzConvexClass Ω B L)
    {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlse : ∀ Y, IsLSE (boundedLipschitzConvexClass Ω B L) x Y (est Y)) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (288 * lipEntropyConst d * (Real.log (10 * √(d + 1)) + 2 / d * Real.log n) * σ ^ 2 / n +
        24 * √(lipEntropyConst d * (Real.log (10 * √(d + 1)) + 2 / d * Real.log n)) *
          (2 * (1 + L) * (R + B)) * σ / √n +
        16 * (9 * √(2 * (lipEntropyConst d *
          (Real.log (10 * √(d + 1)) + 2 / d * Real.log n))) *
          (chainRatio d / (chainRatio d - 1)) + 1) * (2 * (1 + L) * (R + B)) * σ *
          (n : ℝ) ^ (-(2 / d : ℝ)) +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set K := Nat.log 2 (n ^ 2) / d with hKdef
  have hn2 : n ^ 2 ≠ 0 := by positivity
  have hK : 2 ^ (d * K) ≤ n ^ 2 :=
    (Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self 2 hn2)
  have hK' : n ^ 2 < 2 ^ (d * (K + 1)) := by
    refine (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.pow_le_pow_right two_pos ?_)
    have := Nat.lt_mul_div_succ (Nat.log 2 (n ^ 2)) hd0
    rw [← hKdef] at this
    omega
  -- the two scale bounds, in real form
  have hrt : ∀ m : ℕ, ((2 : ℝ) ^ m) = (((2 : ℝ) ^ m) ^ d) ^ ((d : ℝ)⁻¹) := fun m =>
    (Real.pow_rpow_inv_natCast (by positivity) hd0.ne').symm
  have hnrt : (n : ℝ) ^ ((2 : ℝ) / d) = ((n : ℝ) ^ 2) ^ ((d : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    norm_num [div_eq_mul_inv]
  have hKr : (2 : ℝ) ^ K ≤ (n : ℝ) ^ ((2 : ℝ) / d) := by
    rw [hrt K, hnrt]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [← pow_mul, mul_comm]
    exact_mod_cast hK
  have hKr' : (n : ℝ) ^ ((2 : ℝ) / d) < (2 : ℝ) ^ (K + 1) := by
    rw [hrt (K + 1), hnrt]
    refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
    rw [← pow_mul, mul_comm]
    exact_mod_cast hK'
  have hnpos : 0 < (n : ℝ) ^ ((2 : ℝ) / d) := by positivity
  have hscale : 1 / (2 : ℝ) ^ K ≤ 2 * (n : ℝ) ^ (-(2 / d : ℝ)) := by
    rw [Real.rpow_neg hn'.le]
    have e : 1 / (2 : ℝ) ^ K = 2 / 2 ^ (K + 1) := by rw [pow_succ]; field_simp
    rw [e, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hnpos hKr'.le
  set ℓ := Real.log (10 * √((d : ℝ) + 1)) + 2 / d * Real.log n with hℓdef
  have hℓ : Real.log (10 * √((d : ℝ) + 1) * 2 ^ K) ≤ ℓ := by
    have hs : 0 < 10 * √((d : ℝ) + 1) := by positivity
    rw [Real.log_mul hs.ne' (by positivity), hℓdef]
    refine add_le_add le_rfl ((Real.log_le_log (by positivity) hKr).trans_eq ?_)
    rw [Real.log_rpow hn']
  have hℓ0 : 0 ≤ Real.log (10 * √((d : ℝ) + 1) * 2 ^ K) := by
    refine Real.log_nonneg ?_
    have h1 : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    nlinarith
  have hA0 : 0 ≤ lipEntropyConst d := (zero_le_one).trans (one_le_lipEntropyConst d)
  have hr1 : 0 < chainRatio d - 1 := by linarith [one_lt_chainRatio hd]
  have hD : 0 < 2 * (1 + L) * (R + B) := mul_pos (mul_pos two_pos (by linarith)) hRB
  refine (fixedDesignRisk_boundedLipschitzConvexClass_le hd hΩ hΩR hL hRB hn hx hσ hf₀ hlse
    hK).trans (ENNReal.ofReal_le_ofReal ?_)
  set ℓK := Real.log (10 * √((d : ℝ) + 1) * 2 ^ K)
  set D := 2 * (1 + L) * (R + B)
  set ρ := chainRatio d / (chainRatio d - 1)
  have hρ : 0 ≤ ρ := div_nonneg (by linarith) hr1.le
  have t1 : 288 * lipEntropyConst d * ℓK * σ ^ 2 / n ≤
      288 * lipEntropyConst d * ℓ * σ ^ 2 / n := by gcongr
  have t2 : 24 * √(lipEntropyConst d * ℓK) * D * σ / √n ≤
      24 * √(lipEntropyConst d * ℓ) * D * σ / √n := by gcongr
  have t3 : 8 * (9 * √(2 * (lipEntropyConst d * ℓK)) * ρ + 1) * D * σ / 2 ^ K ≤
      16 * (9 * √(2 * (lipEntropyConst d * ℓ)) * ρ + 1) * D * σ * (n : ℝ) ^ (-(2 / d : ℝ)) := by
    have hm : 9 * √(2 * (lipEntropyConst d * ℓK)) * ρ + 1 ≤
        9 * √(2 * (lipEntropyConst d * ℓ)) * ρ + 1 := by gcongr
    have hpos : 0 ≤ 9 * √(2 * (lipEntropyConst d * ℓK)) * ρ + 1 := by positivity
    calc 8 * (9 * √(2 * (lipEntropyConst d * ℓK)) * ρ + 1) * D * σ / 2 ^ K
        = 8 * (9 * √(2 * (lipEntropyConst d * ℓK)) * ρ + 1) * D * σ * (1 / 2 ^ K) := by ring
      _ ≤ 8 * (9 * √(2 * (lipEntropyConst d * ℓ)) * ρ + 1) * D * σ *
          (2 * (n : ℝ) ^ (-(2 / d : ℝ))) := by gcongr
      _ = _ := by ring
  linarith

end Rate

/-! ### Non-vacuity -/

section Examples

/-- With all `n > 0` design points at the centre of the unit ball, the constant clipped mean
`max (−1) (min 1 Ȳ)`, `Ȳ = n⁻¹ ∑ Yᵢ`, is a least squares estimator over `C^1_1(B(0, 1))`. -/
theorem isLSE_clip_boundedLipschitzConvexClass {d n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ) :
    IsLSE (boundedLipschitzConvexClass (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) 1 1)
      (fun _ => 0) Y (fun _ => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i, Y i))) := by
  set m := (n : ℝ)⁻¹ * ∑ i, Y i with hm
  set c := max (-1) (min 1 m) with hc
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc1 : |c| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hconv := convexOn_const (𝕜 := ℝ) c (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  refine ⟨⟨⟨hconv, fun _ _ => hc1⟩, hconv, fun _ _ _ _ => by simp⟩, fun g hg => ?_⟩
  set v := g 0
  have hg0 := abs_le.1 (hg.1.2 0 (Metric.mem_closedBall_self zero_le_one))
  have key : 0 ≤ (m - c) * (c - v) := by
    rcases le_total m (-1) with h | h
    · have : c = -1 := by rw [hc, min_eq_right (by linarith), max_eq_left h]
      rw [this]; nlinarith
    rcases le_total m 1 with h' | h'
    · have : c = m := by rw [hc, min_eq_right h', max_eq_right h]
      rw [this]; simp
    · have : c = 1 := by rw [hc, min_eq_left h', max_eq_right (by norm_num)]
      rw [this]; nlinarith
  have hexp : ∀ a : ℝ, ∑ i, (Y i - a) ^ 2 = ∑ i, Y i ^ 2 - 2 * a * ∑ i, Y i + n * a ^ 2 := by
    intro a
    rw [Finset.sum_congr rfl (fun i _ => (by ring : (Y i - a) ^ 2 = Y i ^ 2 - 2 * a * Y i + a ^ 2)),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS : ∑ i, Y i = n * m := by rw [hm, mul_inv_cancel_left₀ hn'.ne']
  show ∑ i, (Y i - c) ^ 2 ≤ ∑ i, (Y i - v) ^ 2
  rw [hexp, hexp]
  have e : (∑ i, Y i ^ 2 - 2 * v * ∑ i, Y i + n * v ^ 2) -
      (∑ i, Y i ^ 2 - 2 * c * ∑ i, Y i + n * c ^ 2) =
        n * ((c - v) ^ 2 + 2 * ((m - c) * (c - v))) := by rw [hS]; ring
  have : 0 ≤ (n : ℝ) * ((c - v) ^ 2 + 2 * ((m - c) * (c - v))) := by positivity
  linarith

/-- **Non-vacuity of `fixedDesignRisk_boundedLipschitzConvexClass_le_rate`** (and hence of
`fixedDesignRisk_boundedLipschitzConvexClass_le` and `expectedLocalSup_le_chaining`): in `ℝ⁵`,
on the unit ball, with `B = L = 1`, any number `n > 0` of design points (all at the centre),
`σ = 1`, `f₀ = 0` and the clipped-mean least squares estimator, all hypotheses hold and the
risk is finite. For `n = 2^{10}` the rate theorem uses `K = ⌊log₂ n²⌋ / 5 = 4` chaining
levels. -/
example {n : ℕ} (hn : 0 < n) : fixedDesignRisk (fun _ : Fin n => (0 : EuclideanSpace ℝ (Fin 5)))
    1 (fun Y _ => max (-1) (min 1 ((n : ℝ)⁻¹ * ∑ i, Y i))) 0 < ⊤ :=
  lt_of_le_of_lt (fixedDesignRisk_boundedLipschitzConvexClass_le_rate (R := 1) (B := 1) (L := 1)
    le_rfl (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1) subset_rfl zero_le_one
    (by norm_num) hn (fun _ => Metric.mem_closedBall_self zero_le_one) one_pos
    (zero_mem_boundedLipschitzConvexClass (convex_closedBall _ _) zero_le_one zero_le_one)
    (fun Y => isLSE_clip_boundedLipschitzConvexClass hn Y)) ENNReal.ofReal_lt_top

/-- The number of chaining levels in the rate theorem for `d = 5`, `n = 2^{10}` is `4`. -/
example : Nat.log 2 ((2 ^ 10) ^ 2) / 5 = 4 := by
  rw [← pow_mul, Nat.log_pow (by norm_num)]

end Examples

end EmpiricalProcess.ConvexRegression
