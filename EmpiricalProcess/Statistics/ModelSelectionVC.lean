/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ModelSelectionPenalties
import EmpiricalProcess.Maximal.UniformEntropy
import EmpiricalProcess.Entropy.Haussler

/-!
# Structural risk minimization with VC penalties for classes of functions

van der Vaart and Wellner (2023), §3.5.2, Example 3.5.13 (printed p. 484) for VC-subgraph
classes of functions.

## Main results

* `uniformEntropyIntegral_le_of_vcSubgraph_explicit`: the uniform entropy integral of a class
  whose subgraphs shatter no set of more than `V` points, with an explicit bound
  `J(θ, 𝓕 | F) ≤ √(log(1 + 2(32e)^V) + 4V) θ + 2√(2V) √θ`, from Theorem 2.6.7 with the
  explicit constant of the book's proof (`lpPackingNumber_le_of_vcSubgraph_haussler`);
  `uniformEntropyIntegral_two_le_of_vcSubgraph`: `J(2, 𝓕 | F) ≤ 10 √(V + 1)`.
* `lintegral_empiricalSup_le_vcSubgraph`: the bound of Example 3.5.13,
  `E ‖𝔾ₙ‖_𝓕 ≤ c √(V + 1) ‖F‖_{P,2}` for every countable VC-subgraph class with a measurable
  envelope, with the universal constant `c = vcMeanConst = 2(1 + 10 K)`, `K` the library's
  universal constant of Theorem 2.14.1 (`rademacherConst`).
* `negContrastSupMean_le_vcSubgraph`: `E* sup_{Θₖ} 𝔾ₙ(−m_θ) ≤ c √(V + 1) B` for contrasts
  `|m_θ| ≤ B` whose subgraphs shatter no set of more than `V` points.
* `structural_risk_minimization_vcSubgraph`: **Example 3.5.13** with **Theorem 3.5.11**: the
  deterministic penalty `J(k) = c √((Vₖ + 1)/n) B + B √(2xₖ/n)` (`vcSubgraphPenalty`) is valid
  (with `C = 0`), and `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + J(k) + E ε + √(2π) B/√n`.
* `sqrt_mul_bookVCPenalty_lt`: the penalty as printed, `c √(Vₖ/n) B + B √(xₖ/(2n))`, does not
  satisfy the condition of Theorem 3.5.11 with `C = 0` once `xₖ > 2c²Vₖ`, whatever the constant
  `c`.
* Non-vacuity: a threshold model with an exact minimizer.

## Relation to the book

* **Dimension.** The book writes `√V(𝓕)` with `V(𝓕)` the VC-dimension (the size of the largest
  shattered set, p. 200). For `V(𝓕) = 0` the class has at most one function, and
  `E ‖𝔾ₙ‖_{{f}} = E |𝔾ₙ f| > 0` for every `f` that is not `P`-a.s. constant, so the bound
  `E* ‖𝔾ₙ‖_𝓕 ≤ c √V(𝓕) ‖F‖_{P,2}` fails at `V = 0`; here `√(V + 1)` replaces `√V`. For `V ≥ 1`
  the two forms agree up to the factor `√2` in the constant.
* **The second term of the penalty (book error).** The condition of Theorem 3.5.11 with `C = 0`
  (p. 484) is `√n J(k) ≥ E* sup_{Θₖ} 𝔾ₙ(−m_θ) + B√(2xₖ)`, so the second term of the penalty must
  be at least `B √(2xₖ/n)`. The book prints `B √(xₖ/(2n))`, smaller by the factor `2`; then the
  condition fails whenever `xₖ > 2c²Vₖ` (`sqrt_mul_bookVCPenalty_lt`), which happens for all but
  finitely many models when the dimensions `Vₖ` are bounded and there are infinitely many models
  (since `∑ e^{−xₖ} ≤ 1` forces `xₖ → ∞`). For indicators shifted by `1/2` (`B = 1/2`) the printed
  `√(xₖ/(2n))` of the next display is `B √(2xₖ/n)`, consistent with the corrected form.
* **The constant.** The book does not determine `c`. Here `c = 2(1 + 10 K)` with `K` the
  library's universal constant in Theorem 2.14.1, which is not computed. The models are
  countable and the contrasts measurable (the book: `P`-measurable classes).
-/

namespace EmpiricalProcess.ModelSelectionVC

open MeasureTheory Set Real
open EmpiricalProcess.ModelSelection EmpiricalProcess.ModelSelectionPenalties
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### An explicit uniform entropy bound for VC-subgraph classes -/

/-- **Theorem 2.6.7 and the uniform entropy integral** (van der Vaart and Wellner 2023, pp. 206
and 330), with explicit constants: for a class `𝓕` of measurable functions whose subgraphs
shatter no set of more than `V` points, with a measurable envelope `F ≥ 0`, the library's
uniform entropy integral satisfies
`J(θ, 𝓕 | F) ≤ √(log(1 + 2(32e)^V) + 4V) θ + 2 √(2V) √θ` for every `θ ≥ 0`. The packing
numbers are bounded by `2(8e)^V (2/ε)^{2V} = 2(32e)^V (1/ε)^{2V}`
(`lpPackingNumber_le_of_vcSubgraph_haussler` with `r = 2`). -/
theorem uniformEntropyIntegral_le_of_vcSubgraph_explicit (V : ℕ) {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) (θ : ℝ≥0) :
    uniformEntropyIntegral 𝓕 F θ ≤
      ENNReal.ofReal (√(Real.log (1 + 2 * (32 * exp 1) ^ V) + 4 * V) * θ +
        2 * √(2 * V) * √θ) := by
  set K : ℝ := 2 * (32 * exp 1) ^ V with hKdef
  have hK0 : 0 ≤ K := by positivity
  set c : ℝ := 2 * V with hcdef
  have hc : 0 ≤ c := by positivity
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hint : Integrable (fun x => F x ^ (2 : ℝ)) Q :=
    integrable_empiricalMeasure y (hF.pow_const _)
  have hmem : MemLp F 2 Q := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
    (by simpa [Real.rpow_two] using hint)
  have hceq : eLpNorm F 2 Q = ENNReal.ofReal ((∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) := by
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hF0 _), one_div]
  have hI0 : 0 ≤ ∫ x, F x ^ (2 : ℝ) ∂Q :=
    integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have hIpos : 0 < ∫ x, F x ^ (2 : ℝ) ∂Q := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hy
      rw [hceq, ← h, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
  have hctr : (eLpNorm F 2 Q).toReal = (∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
    rw [hceq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  set D : ℝ → ℝ≥0∞ := fun u => (lpPackingNumber 2 Q
    ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞)
  have hanti : ∀ u v : ℝ, 0 < u → u ≤ v → D v ≤ D u := by
    intro u v _ huv
    refine ENat.toENNReal_le.2 (iSup₂_mono fun S _ => iSup_mono' fun hS => ⟨?_, le_rfl⟩)
    refine Set.Pairwise.mono' (fun f g hfg => lt_of_le_of_lt ?_ hfg) hS
    exact_mod_cast Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right huv ENNReal.toReal_nonneg)
  have hD : ∀ u : ℝ, 0 < u → u < 1 → D u ≤ ENNReal.ofReal (K * (1 / u) ^ c) := by
    intro u hu0 hu1
    have h := lpPackingNumber_le_of_vcSubgraph_haussler Q 𝓕 F hF hF0 h𝓕m h𝓕F hV
      (r := 2) one_le_two hint hIpos hu0 hu1
    have hconst : 2 * (8 * exp 1) ^ V * (2 / u) ^ ((2 : ℝ) * V) = K * (1 / u) ^ c := by
      rw [hKdef, hcdef, show (2 : ℝ) / u = 2 * (1 / u) by ring,
        Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
      rw [show (32 * exp 1) ^ V = (8 * exp 1) ^ V * ((2 : ℝ) ^ (2 : ℝ)) ^ V by
        rw [← mul_pow]; congr 1; norm_num; ring]
      ring
    rw [hconst] at h
    simp only [ENNReal.ofReal_ofNat] at h
    simp only [D, hctr]
    convert h using 4
    norm_cast
  exact setLIntegral_youngInv_psiExp_two_le hanti hK0 hc hD θ |>.trans (by
    rw [show c * 1 = 2 * V by ring, show Real.log (1 + K) + 2 * c =
      Real.log (1 + 2 * (32 * exp 1) ^ V) + 4 * V by ring])

/-- `J(2, 𝓕 | F) ≤ 10 √(V + 1)` for a class whose subgraphs shatter no set of more than `V`
points, with a measurable envelope `F ≥ 0` (`uniformEntropyIntegral_le_of_vcSubgraph_explicit`
at `θ = 2`). -/
theorem uniformEntropyIntegral_two_le_of_vcSubgraph (V : ℕ) {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) :
    uniformEntropyIntegral 𝓕 F 2 ≤ ENNReal.ofReal (10 * √((V : ℝ) + 1)) := by
  have h := uniformEntropyIntegral_le_of_vcSubgraph_explicit V hF hF0 h𝓕m h𝓕F hV 2
  refine (le_of_eq_of_le (by norm_num) h).trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
  -- `log(1 + 2(32e)^V) ≤ 2 + 4.5 V`
  have hlog2 : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog32e : Real.log (32 * exp 1) ≤ 4.5 := by
    rw [Real.log_mul (by norm_num) (exp_pos 1).ne', Real.log_exp,
      show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast; linarith
  have ha : 1 ≤ (32 * exp 1) ^ V :=
    one_le_pow₀ (by linarith [add_one_le_exp (1 : ℝ)])
  have hlogK : Real.log (1 + 2 * (32 * exp 1) ^ V) ≤ 2 + 4.5 * V := by
    calc Real.log (1 + 2 * (32 * exp 1) ^ V) ≤ Real.log (3 * (32 * exp 1) ^ V) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3 + V * Real.log (32 * exp 1) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 2 + 4.5 * V := by
          have h3 : Real.log 3 ≤ 2 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
          nlinarith
  have hs1 : √(Real.log (1 + 2 * (32 * exp 1) ^ V) + 4 * V) ≤ 3 * √((V : ℝ) + 1) := by
    rw [show (3 : ℝ) * √((V : ℝ) + 1) = √(9 * ((V : ℝ) + 1)) by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : 2 * √(2 * (V : ℝ)) * √2 ≤ 4 * √((V : ℝ) + 1) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity), show 2 * (V : ℝ) * 2 = 2 ^ 2 * V by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have : √(V : ℝ) ≤ √((V : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  nlinarith [Real.sqrt_nonneg ((V : ℝ) + 1)]

/-! ### The mean of the empirical process over a VC-subgraph class -/

/-- The universal constant `c = 2(1 + 10 K)` of Example 3.5.13 (p. 484), with `K` the library's
universal constant of Theorem 2.14.1 (`rademacherConst`); its value is not computed. -/
noncomputable def vcMeanConst : ℝ := 2 * (1 + 10 * (rademacherConst : ℝ))

theorem vcMeanConst_nonneg : 0 ≤ vcMeanConst := by
  unfold vcMeanConst; positivity

/-- **Example 3.5.13** (p. 484), the bound on the mean: for every probability `P`, every
countable class `𝓕` of measurable functions whose subgraphs shatter no set of more than `V`
points, with a measurable envelope `F ≥ 0`, and every `n ≥ 1`,
`E ‖𝔾ₙ‖_𝓕 ≤ c √(V + 1) ‖F‖_{P,2}` with the universal constant `c = vcMeanConst`
(Theorem 2.14.1 with Theorem 2.6.7). The book writes `c √V(𝓕)`, which fails for `V = 0` (see the
module docstring). -/
theorem lintegral_empiricalSup_le_vcSubgraph (P : Measure 𝒳) [IsProbabilityMeasure P] (V : ℕ)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (h𝓕c : 𝓕.Countable) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal (vcMeanConst * √((V : ℝ) + 1)) * eLpNorm F 2 P := by
  refine (lintegral_empiricalSup_le_uniformEntropy P h𝓕c h𝓕m hF h𝓕F hn).trans ?_
  gcongr
  have hJ := uniformEntropyIntegral_two_le_of_vcSubgraph V hF hF0 h𝓕m h𝓕F hV
  have hs1 : (1 : ℝ) ≤ √((V : ℝ) + 1) := by
    exact Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) V])
  have hK : (0 : ℝ) ≤ rademacherConst := NNReal.coe_nonneg _
  calc 2 * (1 + (rademacherConst : ℝ≥0∞) * uniformEntropyIntegral 𝓕 F 2)
      ≤ 2 * (1 + (rademacherConst : ℝ≥0∞) * ENNReal.ofReal (10 * √((V : ℝ) + 1))) := by
        gcongr
    _ = ENNReal.ofReal (2 * (1 + rademacherConst * (10 * √((V : ℝ) + 1)))) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal (vcMeanConst * √((V : ℝ) + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold vcMeanConst
        nlinarith

/-- `‖B‖_{P,2} = B` for a constant `B ≥ 0` under a probability measure `P` (the `L₂` norm of
the constant envelope of a class bounded by `B`). -/
theorem eLpNorm_two_const_of_nonneg (P : Measure 𝒳) [IsProbabilityMeasure P] {B : ℝ} (hB : 0 ≤ B) :
    eLpNorm (fun _ : 𝒳 => B) 2 P = ENNReal.ofReal B := by
  rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
    ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal hB]

/-- **Example 3.5.13** (p. 484), the mean of the supremum of the empirical process over a model:
for a countable model `S` with measurable contrasts `|m_θ| ≤ B` whose subgraphs shatter no set
of more than `V` points, `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ) ≤ c √(V + 1) B`, `c = vcMeanConst`. -/
theorem negContrastSupMean_le_vcSubgraph {Θ : Type*} (P : Measure 𝒳) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {S : Set Θ} (hSc : S.Countable) {m : Θ → 𝒳 → ℝ}
    (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ} (hB : 0 ≤ B) (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B)
    (V : ℕ) (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' (m '' S)) s → s.card ≤ V) :
    negContrastSupMean P n S m ≤ vcMeanConst * √((V : ℝ) + 1) * B := by
  have h𝓕m : ∀ f ∈ m '' S, Measurable f := by rintro _ ⟨θ, hθ, rfl⟩; exact hm θ hθ
  have h𝓕B : ∀ f ∈ m '' S, ∀ z, |f z| ≤ B := by rintro _ ⟨θ, hθ, rfl⟩; exact hmB θ hθ
  refine negContrastSupMean_le_of_shift hB hmB (hSc.image m) h𝓕m hB h𝓕B
    (fun θ hθ => ⟨m θ, ⟨θ, hθ, rfl⟩, 0, by simp⟩)
    (by have := vcMeanConst_nonneg; positivity) ?_
  have h := lintegral_empiricalSup_le_vcSubgraph P V (hSc.image m) h𝓕m measurable_const
    (fun _ => hB) h𝓕B hV hn
  refine h.trans (le_of_eq ?_)
  rw [eLpNorm_two_const_of_nonneg P hB, ← ENNReal.ofReal_mul
    (by have := vcMeanConst_nonneg; positivity)]

/-! ### Example 3.5.13: the VC penalty -/

/-- `√n √(a/n) = √a` for `n ≥ 1`. -/
theorem sqrt_mul_sqrt_div {n : ℕ} (hn : 0 < n) (a : ℝ) :
    √(n : ℝ) * √(a / n) = √a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_mul hn'.le, mul_div_cancel₀ _ hn'.ne']

/-- The VC penalty of Example 3.5.13 (p. 484) in the corrected form:
`J = c √((V + 1)/n) B + B √(2x/n)`, `c = vcMeanConst`. -/
noncomputable def vcSubgraphPenalty (n V : ℕ) (B x : ℝ) : ℝ :=
  vcMeanConst * √(((V : ℝ) + 1) / n) * B + B * √(2 * x / n)

/-- **Example 3.5.13** with **Theorem 3.5.11** (pp. 483–484), for VC-subgraph classes of
functions. Let `θ̂` be a penalized selector (slack `ε`, measurable and integrable) for `ℙₙ m_θ`
over countably many countable models `Θₖ`, with measurable contrasts `|m_θ| ≤ B` (`B > 0`)
on the models, `∑ₖ e^{−xₖ} ≤ 1`, the subgraphs of `𝓜ₖ = {m_θ : θ ∈ Θₖ}` shattering no set of
more than `Vₖ` points, and the deterministic penalty
`J(k) = c √((Vₖ + 1)/n) B + B √(2xₖ/n)` (`vcSubgraphPenalty`, `c = vcMeanConst`). Then for every
`θ₀`, `k` and `θ ∈ Θₖ`, `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + J(k) + E ε + √(2π) B/√n`.
The book's penalty is `c √(Vₖ/n) B + B √(xₖ/(2n))`; see the module docstring for both
changes. -/
theorem structural_risk_minimization_vcSubgraph {Θ K : Type*} [Countable K] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) {B : ℝ} (hB : 0 < B)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B) (V : K → ℕ)
    (hV : ∀ k, ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' (m '' Θk k)) s → s.card ≤ V k)
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i))
      (fun k => vcSubgraphPenalty n (V k) B (x k)) (ε y) (kh y) (θh y))
    (hεm : Measurable ε) (hεi : Integrable ε (Measure.pi fun _ : Fin n => P))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp (Measure.pi fun _ : Fin n => P) (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m θ₀ z ∂P) ≤
      ∫ z, m θ z ∂P - ∫ z, m θ₀ z ∂P + vcSubgraphPenalty n (V k) B (x k) +
        ∫ y, ε y ∂(Measure.pi fun _ : Fin n => P) + √(2 * π) * B / √n := by
  refine structural_risk_minimization_deterministic P hn Θk hΘc m hm hB hmB hx
    (fun k => vcSubgraphPenalty n (V k) B (x k)) (fun k => ?_) ε kh θh hsel hεm hεi hθ θ₀
  have hx0 := nonneg_of_tsum_exp_neg_le_one hx k
  have h1 := negContrastSupMean_le_vcSubgraph P hn (hΘc k) (hm k) hB.le (hmB k) (V k) (hV k)
  have h2 : √(n : ℝ) * vcSubgraphPenalty n (V k) B (x k) =
      vcMeanConst * √((V k : ℝ) + 1) * B + B * √(2 * x k) := by
    rw [vcSubgraphPenalty, mul_add, ← sqrt_mul_sqrt_div hn ((V k : ℝ) + 1),
      ← sqrt_mul_sqrt_div hn (2 * x k)]
    ring
  rw [h2]
  linarith

/-! ### The penalty as printed -/

/-- The mean `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ)` is nonnegative for a nonempty model with bounded
measurable contrasts: the supremum dominates `𝔾ₙ(−m_θ₀)`, which has mean zero. -/
theorem negContrastSupMean_nonneg {Θ : Type*} (P : Measure 𝒳) [IsProbabilityMeasure P]
    {n : ℕ} {S : Set Θ} {θ₀ : Θ} (hθ₀ : θ₀ ∈ S) {m : Θ → 𝒳 → ℝ}
    (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ} (hB : 0 ≤ B) (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B) :
    0 ≤ negContrastSupMean P n S m := by
  have hTB : ∀ y, ∀ g : ((fun θ x => -m θ x) '' S), |empProc P (g : 𝒳 → ℝ) y| ≤ √n * (2 * B) :=
    fun y g => by
      obtain ⟨g, θ, hθ, rfl⟩ := g
      refine (abs_empProc_le_sqrt_mul _ y).trans (mul_le_mul_of_nonneg_left ?_
        (Real.sqrt_nonneg _))
      rw [toReal_enorm, Real.norm_eq_abs]
      exact abs_mean_sub_integral_le (fun z => by rw [abs_neg]; exact hmB θ hθ z) hB y
  have hbdd : ∀ y, BddAbove (range fun g : ((fun θ x => -m θ x) '' S) =>
      empProc P (g : 𝒳 → ℝ) y) := fun y =>
    ⟨√n * (2 * B), by rintro _ ⟨g, rfl⟩; exact (le_abs_self _).trans (hTB y g)⟩
  set g₀ : ((fun θ x => -m θ x) '' S) := ⟨fun x => -m θ₀ x, θ₀, hθ₀, rfl⟩
  set T : (Fin n → 𝒳) → ℝ := fun y => ⨆ g : ((fun θ x => -m θ x) '' S), empProc P (g : 𝒳 → ℝ) y
    with hT
  have : Nonempty ((fun θ x => -m θ x) '' S) := ⟨g₀⟩
  have hTb : IsBoundedMap T := by
    refine ⟨√n * (2 * B), fun y => ?_⟩
    refine abs_le.2 ⟨?_, ciSup_le fun g => (le_abs_self _).trans (hTB y g)⟩
    exact (neg_le_of_abs_le (hTB y g₀)).trans (le_ciSup (hbdd y) g₀)
  have hSb : IsBoundedMap fun y => empProc P (fun x => -m θ₀ x) y :=
    ⟨√n * (2 * B), fun y => hTB y g₀⟩
  have hmi : Integrable (fun x => -m θ₀ x) P :=
    ((integrable_const B).mono' (hm θ₀ hθ₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simpa [Real.norm_eq_abs] using hmB θ₀ hθ₀ z)).neg
  have h0 : outerExp (Measure.pi fun _ : Fin n => P)
      (fun y => empProc P (fun x => -m θ₀ x) y) = 0 := by
    rw [outerExp_eq_integral hSb (measurable_empProc_sample (hm θ₀ hθ₀).neg),
      integral_empProc hmi]
  rw [← h0]
  exact outerExp_mono hSb hTb fun y => le_ciSup (hbdd y) g₀

/-- **The penalty of Example 3.5.13 as printed fails the condition of Theorem 3.5.11.** For a
nonempty model with measurable contrasts `|m_θ| ≤ B`, `B > 0`, any `c ≥ 0` and `V ≥ 0`, and
`x > 2c²V`, the printed penalty `J = c √(V/n) B + B √(x/(2n))` satisfies
`√n J < E* sup_{θ ∈ S} 𝔾ₙ(−m_θ) + B √(2x)`: the deterministic condition (`C = 0`) of
Theorem 3.5.11 (p. 484) fails, whatever the universal constant `c`. -/
theorem sqrt_mul_bookVCPenalty_lt {Θ : Type*} (P : Measure 𝒳) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {S : Set Θ} {θ₀ : Θ} (hθ₀ : θ₀ ∈ S) {m : Θ → 𝒳 → ℝ}
    (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ} (hB : 0 < B) (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B)
    {c V x : ℝ} (hc : 0 ≤ c) (hV : 0 ≤ V) (hx : 2 * c ^ 2 * V < x) :
    √(n : ℝ) * (c * √(V / n) * B + B * √(x / (2 * n))) <
      negContrastSupMean P n S m + B * √(2 * x) := by
  have h0 := negContrastSupMean_nonneg P (n := n) hθ₀ hm hB.le hmB
  have hx0 : 0 ≤ x := by nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : √(n : ℝ) * (c * √(V / n) * B + B * √(x / (2 * n))) =
      c * √V * B + B * √(x / 2) := by
    rw [mul_add, show x / (2 * n) = (x / 2) / n by ring,
      ← sqrt_mul_sqrt_div hn (x / 2),
      ← sqrt_mul_sqrt_div hn V]
    ring
  have h2 : c * √V < √(x / 2) := by
    rw [show c = √(c ^ 2) by rw [Real.sqrt_sq hc], ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h3 : √(2 * x) = 2 * √(x / 2) := by
    rw [show 2 * x = 2 ^ 2 * (x / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h1, h3]
  nlinarith

/-! ### Non-vacuity -/

/-- The shifted indicators of the half-lines `(−∞, θ]` are pointwise nondecreasing in `θ`, so
their subgraphs form a chain and shatter at most one point. -/
theorem card_le_one_of_shatters_subgraph_Iic (S : Set ℝ) (s : Finset (ℝ × ℝ))
    (h : Shatters (subgraph '' ((fun θ z => (Iic θ).indicator (1 : ℝ → ℝ) z - 1 / 2) '' S)) s) :
    s.card ≤ 1 := by
  refine card_le_one_of_isChain ?_ h
  have hmono : ∀ a b : ℝ, a ≤ b → ∀ z, (Iic a).indicator (1 : ℝ → ℝ) z - 1 / 2 ≤
      (Iic b).indicator (1 : ℝ → ℝ) z - 1 / 2 := fun a b hab z => by
    have := Set.indicator_le_indicator_of_subset (Iic_subset_Iic.2 hab)
      (fun _ => zero_le_one) (f := (1 : ℝ → ℝ)) z
    linarith
  rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _ ⟨_, ⟨b, -, rfl⟩, rfl⟩ -
  rcases le_total a b with hab | hab
  · exact Or.inl fun p hp => lt_of_lt_of_le hp (hmono a b hab p.1)
  · exact Or.inr fun p hp => lt_of_lt_of_le hp (hmono b a hab p.1)

/-- Non-vacuity of `structural_risk_minimization_vcSubgraph`: under any law `P` on `ℝ` and for
every `n ≥ 1`, the threshold classifier choosing between `θ = 0` and `θ = 1` by minimizing
`ℙₙ(1_{(−∞, θ]} − 1/2)` (one model, `V = 1`, `x = 0`, `B = 1/2`) satisfies
`E* P(m_θ̂ − m_0) ≤ J + √(2π)/(2√n)` with `J = c √(2/n)/2`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    let m : ℝ → ℝ → ℝ := fun θ z => (Iic θ).indicator 1 z - 1 / 2
    let θh : (Fin n → ℝ) → ℝ := fun y =>
      if (n : ℝ)⁻¹ * ∑ i, m 0 (y i) ≤ (n : ℝ)⁻¹ * ∑ i, m 1 (y i) then 0 else 1
    outerExp (Measure.pi fun _ : Fin n => P)
        (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m 0 z ∂P) ≤
      vcSubgraphPenalty n 1 (1 / 2) 0 + √(2 * π) * (1 / 2) / √n := by
  intro m θh
  have hmB : ∀ θ z, |m θ z| ≤ 1 / 2 := fun θ z => by
    by_cases h : z ∈ Iic θ <;> norm_num [m, h, abs_of_nonneg, abs_of_nonpos]
  have h := structural_risk_minimization_vcSubgraph (K := Unit) (Θ := ℝ) P hn
    (fun _ => {0, 1}) (fun _ => (countable_singleton 1).insert 0) m
    (fun _ θ _ => (measurable_const.indicator measurableSet_Iic).sub measurable_const)
    (by norm_num) (fun _ θ _ z => hmB θ z) (fun _ => 1)
    (fun _ s hs => card_le_one_of_shatters_subgraph_Iic _ s hs)
    (x := fun _ => 0) (by simp) (fun _ => 0) (fun _ => ()) θh (fun y => ?_) measurable_const
    (integrable_const _) (k := ()) (θ := 0) (by simp) 0
  · simpa using h
  refine ⟨?_, fun _ θ hθ => ?_⟩
  · simp only [θh]; split_ifs <;> simp
  · simp only [mem_insert_iff, mem_singleton_iff] at hθ
    simp only [θh, add_zero]
    split_ifs with hle
    · rcases hθ with rfl | rfl
      · exact le_rfl
      · simpa [m] using hle
    · rcases hθ with rfl | rfl
      · have := le_of_lt (not_le.1 hle); simpa [m] using this
      · exact le_rfl

end EmpiricalProcess.ModelSelectionVC
