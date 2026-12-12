/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapCRA
import EmpiricalProcess.Literature.CubeRootIndexCriterion

/-!
# Cattaneo, Jansson and Nagasawa (2020), Sections 4.1–4.3: weighted single-index classes

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Sections 4.1–4.3 (pp. 2211–2213), and its
Supplemental Material, Sections A.2–A.4 (pp. 14–24).

The three maximum score criteria of Sections 4.1–4.3 are weighted single-index indicators

`m(z, θ) = w(z) 1(x₁(z) + ⟪x₂(z), θ⟫ ≥ 0)` (`indexCrit`),

with `w = 2y − 1` (Section 4.1), `w = y = Y₂ − Y₁ ∈ {−1, 0, 1}` (Section 4.2) and
`w = y Kₙ(w)` (Section 4.3). This file proves the parts of Condition CRA (p. 2209) that do not
involve the law of the data, for a general data space `Z`, measurable `x₁ : Z → ℝ`,
`x₂ : Z → E` (`E` a finite-dimensional real inner product space, the paper: `ℝᵈ`) and any
bounded measurable weight `w`, by reduction to the maximum score classes of
`EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit` through the point
`indexPt z = (true, x₁(z), x₂(z))`.

## The tilted criterion

As for maximum score, the classes `{m(·, θ)}` are not pointwise separable for `d ≥ 1`. The
criterion is modified on the ties `{x₁ + ⟪x₂, θ⟫ = 0}` by the lexicographic tie-breaking of
`msTiltInd`: `m̃(z, θ) = w(z) 1̃_θ(indexPt z)` (`indexTiltCrit`). It equals `m` off the ties
(`indexTiltCrit_eq_indexCrit`).

## Main declarations

* `indexPt`, `indexTiltCrit`, `indexEnv` (the envelope `|w| d̄^δ` of the increments).
* `abs_indexTiltCrit_sub_le_indexEnv`: the envelope bound.
* `exists_uniformEntropyIntegral_indexTilt_le`: a uniform entropy bound
  `J(x, 𝓕 | |w|) ≤ a x⁺ + b √x⁺`, `J(x, 𝒟^δ | |w| d̄^δ) ≤ a x⁺ + b √x⁺`, with `a, b` not
  depending on `w` (VC-dimension `dim E + 2`; van der Vaart and Wellner (2023), Theorem 2.6.7,
  p. 206).
* `exists_pollard_indexTilt`, `exists_pollard_indexTilt_boot`: Pollard's maximal inequality
  (Pollard (1989), *Asymptotics via empirical processes*, Statist. Sci. 4, 341–354,
  Theorem 4.2, in the forms used in the Supplemental Material, pp. 1, 4–5, 7–11) for the sample
  and for the bootstrap sample, with a constant not depending on the weight or the law, proved
  from the library's Theorem 2.14.1 (p. 330).
* `cubeRootClass_indexTilt_eq`, `exists_countable_approx_cubeRootClass_indexTilt`: pointwise
  separability of the localized classes on closed balls.
* `abs_sampleMean_indexTilt_sub_le`, `abs_sampleMean_indexTilt_boot_sub_le`,
  `abs_reshape_indexTilt_sub_le`: outside the null event of ties the sample (and bootstrap)
  criteria for `m̃` and `m` differ by at most `W dim E / n` (`W dim E (K + 1)/n` for a
  resampling with multiplicities at most `K`).
* `measure_pi_indexPt_msManyTies`, `measure_indexPt_msManyTies`: ties in i.i.d. samples are
  null when the regressors have null ties.
* `tendsto_near_of_close`, `tendsto_near_indexTilt_iff_indexCrit`,
  `tendsto_near_indexTilt_iff_indexCrit_iid`, `tendsto_near_reshape_indexTilt_iff_indexCrit`:
  near maximizers of the paper's criteria and of the tilted ones coincide (`rₙ = n^{1/3}`).

## Non-vacuity

These results are used, with every hypothesis discharged, in the panel maximum score example
`EmpiricalProcess.Literature.CubeRootPanelMaxScoreExample`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {Z : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ### The criteria -/

section Criterion

/-- The point `(true, x₁(z), x₂(z))` at which the maximum score indicators are evaluated. -/
def indexPt (x1 : Z → ℝ) (x2 : Z → E) (z : Z) : Bool × ℝ × E := (true, x1 z, x2 z)

/-- The tilted weighted criterion `m̃(z, θ) = w(z) 1̃_θ(x₁(z), x₂(z))`. -/
noncomputable def indexTiltCrit (w x1 : Z → ℝ) (x2 : Z → E) (θ0 θ : E) (z : Z) : ℝ :=
  w z * msTiltInd θ0 θ (indexPt x1 x2 z)

/-- The envelope `|w(z)| 1(|x₁ + ⟪x₂, θ₀⟫| ≤ ‖x₂‖δ)` of the increments of `m̃`. -/
noncomputable def indexEnv (w x1 : Z → ℝ) (x2 : Z → E) (θ0 : E) (δ : ℝ) (z : Z) : ℝ :=
  |w z| * msEnv θ0 δ (indexPt x1 x2 z)

omit [FiniteDimensional ℝ E] in
theorem msIndex_indexPt (x1 : Z → ℝ) (x2 : Z → E) (θ : E) (z : Z) :
    msIndex θ (indexPt x1 x2 z) = x1 z + ⟪x2 z, θ⟫ := rfl

omit [FiniteDimensional ℝ E] in
theorem indexCrit_eq_mul_msCritVec (w x1 : Z → ℝ) (x2 : Z → E) (θ : E) (z : Z) :
    indexCrit w x1 x2 θ z = w z * msCritVec θ (indexPt x1 x2 z) := by
  rw [indexCrit, msCritVec]
  simp only [indexPt, boolSign, ite_true, one_mul]
  rfl

theorem indexTiltCrit_eq_mul_msTiltCrit (w x1 : Z → ℝ) (x2 : Z → E) (θ0 θ : E) (z : Z) :
    indexTiltCrit w x1 x2 θ0 θ z = w z * msTiltCrit θ0 θ (indexPt x1 x2 z) := by
  simp [indexTiltCrit, msTiltCrit, indexPt, boolSign]

/-- Off the ties the two weighted criteria agree. -/
theorem indexTiltCrit_eq_indexCrit {w x1 : Z → ℝ} {x2 : Z → E} {θ0 θ : E} {z : Z}
    (h : x1 z + ⟪x2 z, θ⟫ ≠ 0) : indexTiltCrit w x1 x2 θ0 θ z = indexCrit w x1 x2 θ z := by
  rw [indexTiltCrit_eq_mul_msTiltCrit, indexCrit_eq_mul_msCritVec,
    msTiltCrit_eq_msCritVec (show msIndex θ (indexPt x1 x2 z) ≠ 0 from h)]

theorem abs_indexTiltCrit_le (w x1 : Z → ℝ) (x2 : Z → E) (θ0 θ : E) (z : Z) :
    |indexTiltCrit w x1 x2 θ0 θ z| ≤ |w z| := by
  rw [indexTiltCrit_eq_mul_msTiltCrit, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_msTiltCrit_le_one _ _ _)

omit [FiniteDimensional ℝ E] in
theorem abs_indexCrit_le (w x1 : Z → ℝ) (x2 : Z → E) (θ : E) (z : Z) :
    |indexCrit w x1 x2 θ z| ≤ |w z| := by
  rw [indexCrit_eq_mul_msCritVec, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_msCritVec_le_one _ _)

omit [FiniteDimensional ℝ E] in
theorem indexEnv_nonneg (w x1 : Z → ℝ) (x2 : Z → E) (θ0 : E) (δ : ℝ) (z : Z) :
    0 ≤ indexEnv w x1 x2 θ0 δ z :=
  mul_nonneg (abs_nonneg _) (msEnv_nonneg _ _ _)

omit [FiniteDimensional ℝ E] in
theorem indexEnv_le (w x1 : Z → ℝ) (x2 : Z → E) (θ0 : E) (δ : ℝ) (z : Z) :
    indexEnv w x1 x2 θ0 δ z ≤ |w z| :=
  mul_le_of_le_one_right (abs_nonneg _) (msEnv_le_one _ _ _)

/-- **The envelope bounds the increments**: `|m̃(z, θ) − m̃(z, θ')| ≤ |w(z)| d̄^δ(z)` with the
envelope centred at `θ'`, for `‖θ − θ'‖ ≤ δ`. -/
theorem abs_indexTiltCrit_sub_le_indexEnv (w x1 : Z → ℝ) (x2 : Z → E) (θ0 : E) {θ θ' : E}
    {δ : ℝ} (h : ‖θ - θ'‖ ≤ δ) (z : Z) :
    |indexTiltCrit w x1 x2 θ0 θ z - indexTiltCrit w x1 x2 θ0 θ' z| ≤
      indexEnv w x1 x2 θ' δ z := by
  rw [indexTiltCrit_eq_mul_msTiltCrit, indexTiltCrit_eq_mul_msTiltCrit, ← mul_sub, abs_mul,
    indexEnv]
  exact mul_le_mul_of_nonneg_left (abs_msTiltCrit_sub_le_msEnv θ0 h _) (abs_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem indexEnv_sq_le (w x1 : Z → ℝ) (x2 : Z → E) (θ0 : E) (δ : ℝ) {W : ℝ}
    (hW : ∀ z, |w z| ≤ W) (z : Z) :
    indexEnv w x1 x2 θ0 δ z ^ 2 ≤ W ^ 2 * msEnv θ0 δ (indexPt x1 x2 z) := by
  have h0 : 0 ≤ msEnv θ0 δ (indexPt x1 x2 z) := msEnv_nonneg _ _ _
  have h1 : msEnv θ0 δ (indexPt x1 x2 z) ≤ 1 := msEnv_le_one _ _ _
  rw [indexEnv, mul_pow, sq_abs]
  have hw : w z ^ 2 ≤ W ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW z) 2
  nlinarith [sq_nonneg (w z), mul_le_mul_of_nonneg_left h1 h0]

end Criterion

/-! ### Measurability -/

section Measurability

variable [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_indexPt {x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1)
    (hx2 : Measurable x2) : Measurable (indexPt x1 x2) :=
  measurable_const.prodMk (hx1.prodMk hx2)

theorem measurable_indexTiltCrit {w x1 : Z → ℝ} {x2 : Z → E} (hw : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (θ0 θ : E) :
    Measurable (indexTiltCrit w x1 x2 θ0 θ) :=
  hw.mul ((measurable_msTiltInd θ0 θ).comp (measurable_indexPt hx1 hx2))

omit [FiniteDimensional ℝ E] in
theorem measurable_indexCrit {w x1 : Z → ℝ} {x2 : Z → E} (hw : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (θ : E) :
    Measurable (indexCrit w x1 x2 θ) := by
  have : indexCrit w x1 x2 θ = fun z => w z * msCritVec θ (indexPt x1 x2 z) :=
    funext (indexCrit_eq_mul_msCritVec w x1 x2 θ)
  rw [this]
  exact hw.mul ((measurable_msCritVec θ).comp (measurable_indexPt hx1 hx2))

omit [FiniteDimensional ℝ E] in
theorem measurable_indexEnv {w x1 : Z → ℝ} {x2 : Z → E} (hw : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (θ0 : E) (δ : ℝ) :
    Measurable (indexEnv w x1 x2 θ0 δ) :=
  (continuous_abs.measurable.comp hw).mul
    ((measurable_msEnv θ0 δ).comp (measurable_indexPt hx1 hx2))

end Measurability

/-! ### Uniform entropy -/

section Entropy

variable [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E]

noncomputable instance (x1 : Z → ℝ) (x2 : Z → E) (θ0 θ : E) :
    DecidablePred (· ∈ indexPt x1 x2 ⁻¹' msTiltSet θ0 θ) := fun z =>
  inferInstanceAs (Decidable (msTiltInd θ0 θ (indexPt x1 x2 z) = 1))

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] in
/-- The weighted criteria as switches between `w` and `0` on preimages of the tilted sets. -/
theorem range_indexTiltCrit_eq (w x1 : Z → ℝ) (x2 : Z → E) (θ0 : E) :
    range (indexTiltCrit w x1 x2 θ0) = range fun θ z =>
      if z ∈ indexPt x1 x2 ⁻¹' msTiltSet θ0 θ then w z else (0 : ℝ) := by
  congr 1
  funext θ z
  simp only [indexTiltCrit, mem_preimage, msTiltSet, mem_ofPred_eq]
  rcases msTiltInd_eq_zero_or_one θ0 θ (indexPt x1 x2 z) with h | h <;> simp [h]

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] in
/-- The increments as switches on preimages of the tilted sets. -/
theorem incrClass_indexTiltCrit_subset (w x1 : Z → ℝ) (x2 : Z → E) (Θ : Set E) (θ0 : E)
    (δ : ℝ) :
    incrClass Θ θ0 (indexTiltCrit w x1 x2 θ0) δ ⊆ range fun θ z =>
      if z ∈ indexPt x1 x2 ⁻¹' msTiltSet θ0 θ then w z - indexTiltCrit w x1 x2 θ0 θ0 z
        else 0 - indexTiltCrit w x1 x2 θ0 θ0 z := by
  rintro _ ⟨θ, -, rfl⟩
  refine ⟨θ, funext fun z => ?_⟩
  simp only [indexTiltCrit, mem_preimage, msTiltSet, mem_ofPred_eq]
  rcases msTiltInd_eq_zero_or_one θ0 θ (indexPt x1 x2 z) with h | h <;> simp [h]

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] in
/-- The preimages of the tilted sets form a VC-class of dimension at most `dim E + 2`. -/
theorem vcDim_preimage_msTiltSet_le (x1 : Z → ℝ) (x2 : Z → E) (θ0 : E) :
    vcDim (range fun θ => indexPt x1 x2 ⁻¹' msTiltSet θ0 θ) ≤
      (Module.finrank ℝ E + 2 : ℕ) := by
  have h : (range fun θ => indexPt x1 x2 ⁻¹' msTiltSet θ0 θ) =
      Set.preimage (indexPt x1 x2) '' range (msTiltSet θ0) := by
    ext A; simp
  rw [h]
  exact (vcDim_preimage_le _).trans (vcDim_msTiltSet_le θ0)

/-- **Uniform entropy of the weighted tilted classes** (Condition CRA (i) and (iii),
manageability): there are `a, b ≥ 0` such that for every measurable weight `w`,
`J(x, 𝓕 | |w|) ≤ a x⁺ + b √x⁺` for every `𝓕 ⊆ {m̃(·, θ)}` and
`J(x, 𝒟^δ | |w| d̄^δ) ≤ a x⁺ + b √x⁺` for every `Θ`, `δ`, by the VC bound
`uniformEntropyIntegral_le_of_vcSubgraph` (van der Vaart and Wellner (2023), Theorem 2.6.7,
p. 206). -/
theorem exists_uniformEntropyIntegral_indexTilt_le {x1 : Z → ℝ} {x2 : Z → E}
    (hx1 : Measurable x1) (hx2 : Measurable x2) (θ0 : E) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ w : Z → ℝ, Measurable w →
      (∀ 𝓕 ⊆ range (indexTiltCrit w x1 x2 θ0), ∀ x : ℝ,
        uniformEntropyIntegral 𝓕 (fun z => |w z|) x ≤
          ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0))) ∧
      ∀ (Θ : Set E) (δ x : ℝ), uniformEntropyIntegral (incrClass Θ θ0 (indexTiltCrit w x1 x2 θ0) δ)
        (indexEnv w x1 x2 θ0 δ) x ≤ ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)) := by
  classical
  obtain ⟨a, b, ha, hb, h⟩ :=
    uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := Z) (Module.finrank ℝ E + 2)
  have hV : ∀ (c d : Z → ℝ) (s : Finset (Z × ℝ)),
      Shatters (subgraph '' range fun θ z =>
        if z ∈ indexPt x1 x2 ⁻¹' msTiltSet θ0 θ then c z else d z) s →
        s.card ≤ Module.finrank ℝ E + 2 := by
    intro c d s hs
    have := (card_le_of_shatters_subgraph_ite (fun θ => indexPt x1 x2 ⁻¹' msTiltSet θ0 θ) c d
      hs).trans (vcDim_preimage_msTiltSet_le x1 x2 θ0)
    exact_mod_cast this
  refine ⟨a, b, ha, hb, fun w hw => ⟨fun 𝓕 h𝓕 x => ?_, fun Θ δ x => ?_⟩⟩
  · have hbound := h (𝓕 := 𝓕) (F := fun z => |w z|) (continuous_abs.measurable.comp hw)
      (fun _ => abs_nonneg _)
      (fun f hf => by
        obtain ⟨θ, rfl⟩ := h𝓕 hf; exact measurable_indexTiltCrit hw hx1 hx2 θ0 θ)
      (fun f hf z => by obtain ⟨θ, rfl⟩ := h𝓕 hf; exact abs_indexTiltCrit_le w x1 x2 θ0 θ z)
      (fun s hs => hV w (fun _ => 0) s (hs.mono_left (image_mono (h𝓕.trans
        (range_indexTiltCrit_eq w x1 x2 θ0).le)))) x.toNNReal
    rw [Real.coe_toNNReal'] at hbound
    exact (uniformEntropyIntegral_mono _ _ (le_max_left x 0)).trans hbound
  · have hbound := h (𝓕 := incrClass Θ θ0 (indexTiltCrit w x1 x2 θ0) δ)
      (F := indexEnv w x1 x2 θ0 δ) (measurable_indexEnv hw hx1 hx2 θ0 δ)
      (indexEnv_nonneg w x1 x2 θ0 δ)
      (by
        rintro _ ⟨θ, -, rfl⟩
        exact (measurable_indexTiltCrit hw hx1 hx2 θ0 θ).sub
          (measurable_indexTiltCrit hw hx1 hx2 θ0 θ0))
      (by
        rintro _ ⟨θ, hθ, rfl⟩ z
        exact abs_indexTiltCrit_sub_le_indexEnv w x1 x2 θ0 hθ.2 z)
      (fun s hs => hV _ _ s (hs.mono_left (image_mono
        (incrClass_indexTiltCrit_subset w x1 x2 Θ θ0 δ))))
      x.toNNReal
    rw [Real.coe_toNNReal'] at hbound
    exact (uniformEntropyIntegral_mono _ _ (le_max_left x 0)).trans hbound

end Entropy
/-! ### Pollard's maximal inequality -/

section Pollard

variable [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] in
/-- Conversion of the bound of Theorem 2.14.1 to the form `C √(I / n)`. -/
private theorem inv_ofReal_sqrt_mul_le_of_le_w {n : ℕ} (hn : 0 < n) {A : ℝ≥0∞} {C : ℝ}
    (hA : A ≤ ENNReal.ofReal C) (hC : 0 ≤ C) {I : ℝ} (hI : 0 ≤ I) :
    (ENNReal.ofReal (Real.sqrt n))⁻¹ * (A * ENNReal.ofReal (Real.sqrt I)) ≤
      ENNReal.ofReal (C * Real.sqrt (I / n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [← ENNReal.ofReal_inv_of_pos hs]
  calc ENNReal.ofReal (Real.sqrt n)⁻¹ * (A * ENNReal.ofReal (Real.sqrt I))
      ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt I)) := by
        gcongr
    _ = ENNReal.ofReal ((Real.sqrt n)⁻¹ * (C * Real.sqrt I)) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    _ = ENNReal.ofReal (C * Real.sqrt (I / n)) := by
        rw [Real.sqrt_div hI]; ring_nf

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] in
/-- Countable approximation of the weighted tilted criteria on a convex set containing a ball
around `θ₀`, from `exists_countable_approx_msTilt`. -/
theorem exists_countable_approx_indexTilt (w x1 : Z → ℝ) (x2 : Z → E) (θ0 : E) {C : Set E}
    (hC : Convex ℝ C) {η : ℝ} (hη : 0 < η) (hball : ball θ0 η ⊆ C) :
    ∃ S ⊆ C, S.Countable ∧ ∀ θ ∈ C, ∃ u : ℕ → E, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => indexTiltCrit w x1 x2 θ0 (u k) z) atTop
        (𝓝 (indexTiltCrit w x1 x2 θ0 θ z)) := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_msTilt θ0 hC hη hball isOpen_univ
  refine ⟨S, hSU.trans inter_subset_left, hSc, fun θ hθ => ?_⟩
  obtain ⟨u, huS, -, hu⟩ := hS θ ⟨hθ, mem_univ θ⟩
  refine ⟨u, huS, fun z => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hu (indexPt x1 x2 z)] with k hk
  rw [indexTiltCrit, indexTiltCrit, hk]

/-- **Pollard's maximal inequality for the weighted tilted classes** (Pollard (1989),
*Asymptotics via empirical processes*, Statist. Sci. 4, Theorem 4.2, in the two forms used in
the Supplemental Material, pp. 1, 4–5): there is a constant `C ≥ 0` such that for every law `P`
of `z`, every bounded measurable weight `w` and every `n ≥ 1`,
* `E* sup_{θ ∈ Θ} |ℙₙ m̃(θ) − P m̃(θ)| ≤ C √(P w² / n)` for every convex `Θ` containing a ball
  around `θ₀` (envelope `|w|`);
* `E* sup_{‖θ − θ₀‖ < δ} |(ℙₙ − P)(m̃(θ) − m̃(θ₀))| ≤ C √(P(|w| d̄^δ)² / n)` for all `δ > 0`.
The constant depends neither on `P` nor on `w`. Proof: the library's Theorem 2.14.1 (van der
Vaart and Wellner (2023), p. 330) for pointwise separable families
(`outerLIntegral_iSup_le_uniformEntropy_of_approx`), with the separability of
`exists_countable_approx_indexTilt` and the uniform entropy bound
`exists_uniformEntropyIntegral_indexTilt_le`. -/
theorem exists_pollard_indexTilt {x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1)
    (hx2 : Measurable x2) (θ0 : E) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Measure Z) [IsProbabilityMeasure P] (w : Z → ℝ), Measurable w →
      ∀ {W : ℝ}, (∀ z, |w z| ≤ W) → ∀ {n : ℕ}, 0 < n →
      (∀ Θ : Set E, Convex ℝ Θ → ∀ η : ℝ, 0 < η → ball θ0 η ⊆ Θ →
        outerLIntegral (Measure.pi fun _ : Fin n => P)
          (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i) -
            ∫ z, indexTiltCrit w x1 x2 θ0 θ z ∂P|) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, w z ^ 2 ∂P) / n))) ∧
      (∀ δ : ℝ, 0 < δ → outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => MEstimators.locSup
          (fun θ => (n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i) -
            ∫ z, indexTiltCrit w x1 x2 θ0 θ z ∂P)
          (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P) / n))) := by
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_indexTilt_le hx1 hx2 θ0
  set κ : ℝ := a * max 2 0 + b * Real.sqrt (max 2 0)
  have hκ : 0 ≤ κ := by positivity
  refine ⟨2 * (1 + (rademacherConst : ℝ) * κ), by positivity, fun P _ w hw W hW n hn =>
    ⟨fun Θ hΘ η hη hball => ?_, fun δ hδ => ?_⟩⟩
  · obtain ⟨hJ1, -⟩ := hJ w hw
    have hm := measurable_indexTiltCrit hw hx1 hx2 θ0
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_indexTilt w x1 x2 θ0 hΘ hη hball
    have hwm : Measurable fun z => |w z| := continuous_abs.measurable.comp hw
    refine (outerLIntegral_iSup_le_uniformEntropy_of_approx P (fun θ _ => hm θ)
      hSU hSc hS hwm (fun θ _ z => abs_indexTiltCrit_le w x1 x2 θ0 θ z) hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P hwm (B := W)
      (fun z => by rw [abs_abs]; exact hW z)]
    simp only [sq_abs]
    exact inv_ofReal_sqrt_mul_le_of_le_w hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      (hJ1 _ (image_subset_range _ _) 2)) (by positivity)
      (integral_nonneg fun z => sq_nonneg _)
  · obtain ⟨-, hJ2⟩ := hJ w hw
    have hm := measurable_indexTiltCrit hw hx1 hx2 θ0
    set U : Set E := {θ | ‖θ - θ0‖ < δ}
    have hUb : U = ball θ0 δ := by ext θ; simp [U, dist_eq_norm]
    set g : E → Z → ℝ := fun θ z => indexTiltCrit w x1 x2 θ0 θ z -
      indexTiltCrit w x1 x2 θ0 θ0 z
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_indexTilt w x1 x2 θ0
      (convex_ball θ0 δ) hδ subset_rfl
    have hS' : ∀ θ ∈ U, ∃ u : ℕ → E, (∀ k, u k ∈ S) ∧
        ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g θ z)) := by
      intro θ hθ
      obtain ⟨u, huS, hu⟩ := hS θ (hUb ▸ hθ)
      exact ⟨u, huS, fun z => (hu z).sub_const _⟩
    have hgF : ∀ θ ∈ U, ∀ z, |g θ z| ≤ indexEnv w x1 x2 θ0 δ z := fun θ hθ z =>
      abs_indexTiltCrit_sub_le_indexEnv w x1 x2 θ0 (le_of_lt hθ) z
    have hle : ∀ x : Fin n → Z, MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i) -
          ∫ z, indexTiltCrit w x1 x2 θ0 θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ ≤
        ⨆ θ ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, g θ (x i) - ∫ z, g θ z ∂P| := by
      intro x
      refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ (show θ ∈ U from hθ) (le_of_eq ?_)
      have hi : ∀ θ', Integrable (indexTiltCrit w x1 x2 θ0 θ') P := fun θ' =>
        Integrable.of_bound (hm θ').aestronglyMeasurable W
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs]; exact (abs_indexTiltCrit_le w x1 x2 θ0 θ' z).trans (hW z))
      simp only [g]
      rw [integral_sub (hi θ) (hi θ0), Finset.sum_sub_distrib]
      ring_nf
    refine (outerLIntegral_mono hle).trans ?_
    refine (outerLIntegral_iSup_le_uniformEntropy_of_approx P
      (fun θ _ => (hm θ).sub (hm θ0)) (by rw [hUb]; exact hSU) hSc hS'
      (measurable_indexEnv hw hx1 hx2 θ0 δ) hgF hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P (measurable_indexEnv hw hx1 hx2 θ0 δ)
      (B := W) (fun z => by
        rw [abs_of_nonneg (indexEnv_nonneg w x1 x2 θ0 δ z)]
        exact (indexEnv_le w x1 x2 θ0 δ z).trans (hW z))]
    have hsub : g '' S ⊆ incrClass univ θ0 (indexTiltCrit w x1 x2 θ0) δ := by
      rintro _ ⟨θ, hθ, rfl⟩
      have : θ ∈ ball θ0 δ := hSU hθ
      rw [mem_ball, dist_eq_norm] at this
      exact ⟨θ, ⟨mem_univ θ, this.le⟩, rfl⟩
    exact inv_ofReal_sqrt_mul_le_of_le_w hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      ((uniformEntropyIntegral_mono_set hsub _ _).trans (hJ2 univ δ 2))) (by positivity)
      (integral_nonneg fun z => sq_nonneg _)

/-- **Pollard's maximal inequality for the bootstrap empirical process of the weighted tilted
classes** (Pollard (1989), Theorem 4.2, applied conditionally on the data, in the two forms used
in the proof of Theorem 1, online appendix, pp. 7–11): there is a constant `C ≥ 0` such that for
every law `P`, every bounded measurable weight `w` and every `n ≥ 1`, on `Pⁿ ⊗` (Efron's
resampling measure), with `ℙ*ₙ` the empirical measure of the bootstrap sample,
* `E* sup_{θ ∈ Θ} |ℙ*ₙ m̃(θ) − ℙₙ m̃(θ)| ≤ C √(P w² / n)` for every convex `Θ` containing a
  ball around `θ₀`;
* `E* sup_{‖θ − θ₀‖ < δ} |(ℙ*ₙ − ℙₙ)(m̃(θ) − m̃(θ₀))| ≤ C √(P(|w| d̄^δ)² / n)` for `δ > 0`.
Proof: `outerLIntegral_iSup_boot_le_uniformEntropy_of_approx` (Theorem 2.14.1 of van der Vaart
and Wellner (2023), p. 330, applied conditionally, with Jensen's inequality). -/
theorem exists_pollard_indexTilt_boot {x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1)
    (hx2 : Measurable x2) (θ0 : E) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Measure Z) [IsProbabilityMeasure P] (w : Z → ℝ), Measurable w →
      ∀ {W : ℝ}, (∀ z, |w z| ≤ W) → ∀ {n : ℕ}, 0 < n →
      (∀ Θ : Set E, Convex ℝ Θ → ∀ η : ℝ, 0 < η → ball θ0 η ⊆ Θ →
        outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
          (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
            |sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun j => p.1 (p.2 j)) θ -
              sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) p.1 θ|) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, w z ^ 2 ∂P) / n))) ∧
      (∀ δ : ℝ, 0 < δ → outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z)
              (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) p.1 θ)
          (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, indexEnv w x1 x2 θ0 δ z ^ 2 ∂P) / n))) := by
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_indexTilt_le hx1 hx2 θ0
  set κ : ℝ := a * max 2 0 + b * Real.sqrt (max 2 0)
  have hκ : 0 ≤ κ := by positivity
  refine ⟨2 * (1 + (rademacherConst : ℝ) * κ), by positivity, fun P _ w hw W hW n hn =>
    ⟨fun Θ hΘ η hη hball => ?_, fun δ hδ => ?_⟩⟩
  · obtain ⟨hJ1, -⟩ := hJ w hw
    have hm := measurable_indexTiltCrit hw hx1 hx2 θ0
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_indexTilt w x1 x2 θ0 hΘ hη hball
    have hwm : Measurable fun z => |w z| := continuous_abs.measurable.comp hw
    refine (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P (fun θ _ => hm θ)
      hSU hSc hS hwm (fun θ _ z => abs_indexTiltCrit_le w x1 x2 θ0 θ z) hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P hwm (B := W)
      (fun z => by rw [abs_abs]; exact hW z)]
    simp only [sq_abs]
    exact inv_ofReal_sqrt_mul_le_of_le_w hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      (hJ1 _ (image_subset_range _ _) 2)) (by positivity)
      (integral_nonneg fun z => sq_nonneg _)
  · obtain ⟨-, hJ2⟩ := hJ w hw
    have hm := measurable_indexTiltCrit hw hx1 hx2 θ0
    set U : Set E := {θ | ‖θ - θ0‖ < δ}
    have hUb : U = ball θ0 δ := by ext θ; simp [U, dist_eq_norm]
    set g : E → Z → ℝ := fun θ z => indexTiltCrit w x1 x2 θ0 θ z -
      indexTiltCrit w x1 x2 θ0 θ0 z
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_indexTilt w x1 x2 θ0
      (convex_ball θ0 δ) hδ subset_rfl
    have hS' : ∀ θ ∈ U, ∃ u : ℕ → E, (∀ k, u k ∈ S) ∧
        ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g θ z)) := by
      intro θ hθ
      obtain ⟨u, huS, hu⟩ := hS θ (hUb ▸ hθ)
      exact ⟨u, huS, fun z => (hu z).sub_const _⟩
    have hgF : ∀ θ ∈ U, ∀ z, |g θ z| ≤ indexEnv w x1 x2 θ0 δ z := fun θ hθ z =>
      abs_indexTiltCrit_sub_le_indexEnv w x1 x2 θ0 (le_of_lt hθ) z
    have hle : ∀ p : (Fin n → Z) × (Fin n → Fin n), MEstimators.locSup
        (fun θ => sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z)
            (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) p.1 θ)
        (fun θ => ‖θ - θ0‖) θ0 δ ≤
        ⨆ θ ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, g θ (p.1 (p.2 j)) -
          (n : ℝ)⁻¹ * ∑ i, g θ (p.1 i)| := by
      intro p
      refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ (show θ ∈ U from hθ) (le_of_eq ?_)
      simp only [g, sampleMean, Finset.sum_sub_distrib]
      ring_nf
    refine (outerLIntegral_mono hle).trans ?_
    refine (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P
      (fun θ _ => (hm θ).sub (hm θ0)) (by rw [hUb]; exact hSU) hSc hS'
      (measurable_indexEnv hw hx1 hx2 θ0 δ) hgF hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P (measurable_indexEnv hw hx1 hx2 θ0 δ)
      (B := W) (fun z => by
        rw [abs_of_nonneg (indexEnv_nonneg w x1 x2 θ0 δ z)]
        exact (indexEnv_le w x1 x2 θ0 δ z).trans (hW z))]
    have hsub : g '' S ⊆ incrClass univ θ0 (indexTiltCrit w x1 x2 θ0) δ := by
      rintro _ ⟨θ, hθ, rfl⟩
      have : θ ∈ ball θ0 δ := hSU hθ
      rw [mem_ball, dist_eq_norm] at this
      exact ⟨θ, ⟨mem_univ θ, this.le⟩, rfl⟩
    exact inv_ofReal_sqrt_mul_le_of_le_w hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      ((uniformEntropyIntegral_mono_set hsub _ _).trans (hJ2 univ δ 2))) (by positivity)
      (integral_nonneg fun z => sq_nonneg _)

end Pollard

/-! ### Separability of the localized classes -/

section LocalizedSeparability

/-- The localized class of the weighted tilted criterion is the weight times the localized
class of the maximum score tilted criterion at `indexPt z`. -/
theorem cubeRootClass_indexTilt_eq (w x1 : Z → ℝ) (x2 : Z → E) (Θ : Set E) (r : ℕ → ℝ)
    (θ0 : E) (K : Set E) (n : ℕ) (s : K) (z : Z) :
    cubeRootClass Θ r θ0 (fun _ => indexTiltCrit w x1 x2 θ0) K n s z =
      w z * cubeRootClass Θ r θ0 (fun _ => msTiltCrit θ0) K n s (indexPt x1 x2 z) := by
  rw [cubeRootClass_msTilt_apply]
  change (Real.sqrt n)⁻¹ * Θ.indicator (fun θ => r n ^ 2 * (indexTiltCrit w x1 x2 θ0 θ z -
    indexTiltCrit w x1 x2 θ0 θ0 z)) (θ0 + (r n)⁻¹ • (s : E)) = _
  by_cases h : θ0 + (r n)⁻¹ • (s : E) ∈ Θ
  · rw [indicator_of_mem h, indicator_of_mem h, indexTiltCrit_eq_mul_msTiltCrit,
      indexTiltCrit_eq_mul_msTiltCrit]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h]; ring

/-- **Countable approximation of the localized weighted classes on balls**: for a closed convex
`Θ` containing a ball around `θ₀` and `K = {‖s‖ ≤ R}`, there is a countable `S ⊆ K` such that
every `s ∈ K` is the limit of some `vⱼ ∈ S` along which the localized class functions are
eventually equal at every point (from `exists_countable_approx_cubeRootClass_msTilt`). -/
theorem exists_countable_approx_cubeRootClass_indexTilt (w x1 : Z → ℝ) (x2 : Z → E) (θ0 : E)
    {Θ : Set E} (hΘ : Convex ℝ Θ) (hΘc : IsClosed Θ) {η : ℝ} (hη : 0 < η)
    (hball : ball θ0 η ⊆ Θ) (r : ℕ → ℝ) {R : ℝ} (hR : 0 < R) (n : ℕ) (hr : 0 ≤ r n) :
    ∃ S : Set (closedBall (0 : E) R), S.Countable ∧ ∀ s : closedBall (0 : E) R,
      ∃ v : ℕ → closedBall (0 : E) R, (∀ j, v j ∈ S) ∧ Tendsto v atTop (𝓝 s) ∧
        ∀ z, ∀ᶠ j in atTop,
          cubeRootClass Θ r θ0 (fun _ => indexTiltCrit w x1 x2 θ0) (closedBall 0 R) n (v j) z =
            cubeRootClass Θ r θ0 (fun _ => indexTiltCrit w x1 x2 θ0) (closedBall 0 R) n s z := by
  obtain ⟨S, hSc, hS⟩ :=
    exists_countable_approx_cubeRootClass_msTilt θ0 hΘ hΘc hη hball r hR n hr
  refine ⟨S, hSc, fun s => ?_⟩
  obtain ⟨v, hvS, hv, hvz⟩ := hS s
  refine ⟨v, hvS, hv, fun z => ?_⟩
  filter_upwards [hvz (indexPt x1 x2 z)] with j hj
  rw [cubeRootClass_indexTilt_eq, cubeRootClass_indexTilt_eq, hj]

end LocalizedSeparability

/-! ### Ties -/

section Ties

/-- **The tilted and the closed weighted criteria differ only at ties**:
`|m̃(z, θ) − m(z, θ)| ≤ |w(z)| 1(x₁ + ⟪x₂, θ⟫ = 0)`. -/
theorem abs_indexTiltCrit_sub_indexCrit_le (w x1 : Z → ℝ) (x2 : Z → E) (θ0 θ : E) (z : Z) :
    |indexTiltCrit w x1 x2 θ0 θ z - indexCrit w x1 x2 θ z| ≤
      |w z| * if x1 z + ⟪x2 z, θ⟫ = 0 then 1 else 0 := by
  by_cases h : x1 z + ⟪x2 z, θ⟫ = 0
  · rw [ite_eq_left h, mul_one, indexTiltCrit_eq_mul_msTiltCrit, indexCrit_eq_mul_msCritVec,
      ← mul_sub, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have hidx : msIndex θ (true, x1 z, x2 z) = 0 := h
    rcases msTiltInd_eq_zero_or_one θ0 θ (true, x1 z, x2 z) with h' | h' <;>
      simp [msTiltCrit, msCritVec, h', hidx, indexPt, boolSign]
  · rw [indexTiltCrit_eq_indexCrit h, sub_self, abs_zero]; positivity

/-- **The weighted sample criteria are close outside `msManyTies`**: if `|w| ≤ W` and the
points `indexPt zᵢ` are not in `msManyTies n`, then
`|n⁻¹∑ᵢ m̃(zᵢ, θ) − n⁻¹∑ᵢ m(zᵢ, θ)| ≤ W dim E / n` for every `θ`. -/
theorem abs_sampleMean_indexTilt_sub_le {w x1 : Z → ℝ} {x2 : Z → E} {W : ℝ}
    (hW : ∀ z, |w z| ≤ W) {n : ℕ} {x : Fin n → Z}
    (hx : (fun i => indexPt x1 x2 (x i)) ∉ msManyTies n) (θ0 θ : E) :
    |(n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i) -
        (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i)| ≤ W * Module.finrank ℝ E / n := by
  classical
  have hcard : (Finset.univ.filter fun i => x1 (x i) + ⟪x2 (x i), θ⟫ = 0).card ≤
      Module.finrank ℝ E := by
    by_contra h
    have e : (Finset.univ.filter fun i => msIndex θ (indexPt x1 x2 (x i)) = 0) =
        Finset.univ.filter fun i => x1 (x i) + ⟪x2 (x i), θ⟫ = 0 := by
      exact Finset.filter_congr fun i _ => Iff.rfl
    refine hx ⟨θ, ?_⟩
    change Module.finrank ℝ E + 1 ≤
      (Finset.univ.filter fun i => msIndex θ (indexPt x1 x2 (x i)) = 0).card
    rw [e]; omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW (x ⟨0, hn⟩))
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |indexTiltCrit w x1 x2 θ0 θ (x i) - indexCrit w x1 x2 θ (x i)|
      ≤ ∑ i, W * (if x1 (x i) + ⟪x2 (x i), θ⟫ = 0 then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ => (abs_indexTiltCrit_sub_indexCrit_le w x1 x2 θ0 θ
          (x i)).trans (mul_le_mul_of_nonneg_right (hW _) (by split_ifs <;> norm_num))
    _ = W * ((Finset.univ.filter fun i => x1 (x i) + ⟪x2 (x i), θ⟫ = 0).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ W * Module.finrank ℝ E := by gcongr

/-- **The weighted bootstrap criteria are close outside `msManyTies`**: if `|w| ≤ W`, no `θ` is a
tie for more than `dim E` data points and every index is drawn at most `K` times by the
resampling `v`, then `|n⁻¹∑ⱼ m̃(z_{v_j}, θ) − n⁻¹∑ⱼ m(z_{v_j}, θ)| ≤ W dim E · K / n`. -/
theorem abs_sampleMean_indexTilt_boot_sub_le {w x1 : Z → ℝ} {x2 : Z → E} {W : ℝ}
    (hW : ∀ z, |w z| ≤ W) {n : ℕ} {x : Fin n → Z}
    (hx : (fun i => indexPt x1 x2 (x i)) ∉ msManyTies n) (v : Fin n → Fin n) {K : ℝ}
    (hK : ∀ i, (bootCount v i : ℝ) ≤ K) (θ0 θ : E) :
    |(n : ℝ)⁻¹ * ∑ j, indexTiltCrit w x1 x2 θ0 θ (x (v j)) -
        (n : ℝ)⁻¹ * ∑ j, indexCrit w x1 x2 θ (x (v j))| ≤ W * Module.finrank ℝ E * K / n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW (x ⟨0, hn⟩))
  set T := Finset.univ.filter fun i => x1 (x i) + ⟪x2 (x i), θ⟫ = 0 with hT
  have hcard : T.card ≤ Module.finrank ℝ E := by
    by_contra h
    have e : (Finset.univ.filter fun i => msIndex θ (indexPt x1 x2 (x i)) = 0) = T := by
      rw [hT]; exact Finset.filter_congr fun i _ => Iff.rfl
    refine hx ⟨θ, ?_⟩
    change Module.finrank ℝ E + 1 ≤
      (Finset.univ.filter fun i => msIndex θ (indexPt x1 x2 (x i)) = 0).card
    rw [e]; omega
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |indexTiltCrit w x1 x2 θ0 θ (x (v j)) - indexCrit w x1 x2 θ (x (v j))|
      ≤ ∑ j, W * (if v j ∈ T then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ => (abs_indexTiltCrit_sub_indexCrit_le w x1 x2 θ0 θ
          (x (v j))).trans (mul_le_mul (hW _) (le_of_eq ?_) (by split_ifs <;> norm_num) hW0)
        simp [hT]
    _ = W * ∑ j, ∑ i ∈ T, (if v j = i then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        rw [Finset.sum_ite_eq]
    _ = W * ∑ i ∈ T, (bootCount v i : ℝ) := by
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [Finset.sum_boole]
        rfl
    _ ≤ W * ∑ _i ∈ T, K := by gcongr with i; exact hK i
    _ = W * (T.card * K) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ W * (Module.finrank ℝ E * K) := by
        have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK ⟨0, hn⟩)
        gcongr
    _ = W * Module.finrank ℝ E * K := by ring

/-- **The reshaped weighted bootstrap criteria are close outside `msManyTies`**: for the same
`θ̂` and `H̃` they differ by at most `W dim E (K + 1)/n`. -/
theorem abs_reshape_indexTilt_sub_le {w x1 : Z → ℝ} {x2 : Z → E} {W : ℝ}
    (hW : ∀ z, |w z| ≤ W) {n : ℕ} {x : Fin n → Z}
    (hx : (fun i => indexPt x1 x2 (x i)) ∉ msManyTies n) (v : Fin n → Fin n) {K : ℝ}
    (hK : ∀ i, (bootCount v i : ℝ) ≤ K) (θ0 θh : E) (H : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) :
    |reshape (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun j => x (v j)))
        (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) x) θh H θ -
      reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun j => x (v j)))
        (sampleMean (fun z θ => indexCrit w x1 x2 θ z) x) θh H θ| ≤
      W * Module.finrank ℝ E * (K + 1) / n := by
  have e : reshape (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun j => x (v j)))
        (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) x) θh H θ -
      reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun j => x (v j)))
        (sampleMean (fun z θ => indexCrit w x1 x2 θ z) x) θh H θ =
      ((n : ℝ)⁻¹ * ∑ j, indexTiltCrit w x1 x2 θ0 θ (x (v j)) -
          (n : ℝ)⁻¹ * ∑ j, indexCrit w x1 x2 θ (x (v j))) -
        ((n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i) -
          (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i)) := by
    unfold reshape sampleMean
    ring
  rw [e]
  have h1 := abs_sampleMean_indexTilt_boot_sub_le hW hx v hK θ0 θ
  have h2 := abs_sampleMean_indexTilt_sub_le hW hx θ0 θ
  calc _ ≤ |(n : ℝ)⁻¹ * ∑ j, indexTiltCrit w x1 x2 θ0 θ (x (v j)) -
          (n : ℝ)⁻¹ * ∑ j, indexCrit w x1 x2 θ (x (v j))| +
        |(n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i) -
          (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i)| := abs_sub _ _
    _ ≤ W * Module.finrank ℝ E * K / n + W * Module.finrank ℝ E / n := add_le_add h1 h2
    _ = W * Module.finrank ℝ E * (K + 1) / n := by ring

variable [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E]

/-- **Ties in an i.i.d. sample are null**: if the regressors `(x₁, x₂)` have null ties under
`P`, then `Pⁿ((indexPt zᵢ)ᵢ ∈ msManyTies n) = 0`. -/
theorem measure_pi_indexPt_msManyTies {P : Measure Z} [IsProbabilityMeasure P] {x1 : Z → ℝ}
    {x2 : Z → E} (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0) (n : ℕ) :
    Measure.pi (fun _ : Fin n => P) {x | (fun i => indexPt x1 x2 (x i)) ∈ msManyTies n} =
      0 := by
  have hpm := measurable_indexPt hx1 hx2
  have hm : Measurable fun (x : Fin n → Z) (i : Fin n) => indexPt x1 x2 (x i) :=
    measurable_pi_iff.2 fun i => hpm.comp (measurable_pi_apply i)
  have hmap : (Measure.pi fun _ : Fin n => P).map (fun x i => indexPt x1 x2 (x i)) =
      Measure.pi fun _ : Fin n => P.map (indexPt x1 x2) :=
    Measure.pi_map_pi (fun _ => hpm.aemeasurable)
  have hnullQ : ∀ θ : E, P.map (indexPt x1 x2) {z | msIndex θ z = 0} = 0 := fun θ => by
    rw [Measure.map_apply hpm (measurableSet_eq_fun (measurable_msIndex θ) measurable_const)]
    exact hnull θ
  refine le_antisymm ?_ zero_le
  calc Measure.pi (fun _ : Fin n => P) {x | (fun i => indexPt x1 x2 (x i)) ∈ msManyTies n}
      ≤ ((Measure.pi fun _ : Fin n => P).map (fun x i => indexPt x1 x2 (x i)))
          (msManyTies n) := Measure.le_map_apply hm.aemeasurable _
    _ = 0 := by rw [hmap, measure_msManyTies hnullQ n]

end Ties
/-! ### Near maximizers: from the paper's criteria to the tilted ones -/

section NearMax

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Near maximization transfers between uniformly close criteria**: if for every `ε > 0`
there are events `Bₙ` with `μₙ(Bₙ) → 0` off which `sup_θ |Fₙ − Gₙ| ≤ ε rₙ⁻²` eventually, then
near maximizers of `Fₙ` (up to `o_P(rₙ⁻²)`) are near maximizers of `Gₙ`. -/
theorem tendsto_near_of_close {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {Θ : Set E} {F G : ∀ n, Ω n → E → ℝ} {θh : ∀ n, Ω n → E}
    {r : ℕ → ℝ}
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ B : ∀ n, Set (Ω n),
      Tendsto (fun n => μ n (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ ω ∉ B n, ∀ θ, |F n ω θ - G n ω θ| ≤ ε / r n ^ 2)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      F n ω (θh n ω) + ε / r n ^ 2 < F n ω θ}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      G n ω (θh n ω) + ε / r n ^ 2 < G n ω θ}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨B, hB, hFG⟩ := hclose (ε / 4) (by linarith)
  have hlim := (hnear (ε / 2) (by linarith)).add hB
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hFG] with n hn
  refine (measure_mono (t := {ω | ∃ θ ∈ Θ, F n ω (θh n ω) + ε / 2 / r n ^ 2 < F n ω θ} ∪ B n)
    ?_).trans (measure_union_le _ _)
  rintro ω ⟨θ, hθ, hlt⟩
  by_cases hω : ω ∈ B n
  · exact Or.inr hω
  · left
    refine ⟨θ, hθ, ?_⟩
    have h1 := abs_le.1 (hn ω hω (θh n ω))
    have h2 := abs_le.1 (hn ω hω θ)
    have h4 : ε / r n ^ 2 = ε / 2 / r n ^ 2 + ε / 4 / r n ^ 2 + ε / 4 / r n ^ 2 := by ring
    linarith

/-- `k/n ≤ ε/(n^{1/3})²` for all large `n`. -/
private theorem eventually_div_le_div_rpow_sq (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, k / (n : ℝ) ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (|k| / ε + 1), eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hεr : |k| ≤ ε * r := by
    have : |k| / ε ≤ r := by linarith
    exact (div_le_iff₀ hε).1 this |>.trans_eq (mul_comm _ _)
  rw [← hr3, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : k ≤ |k| := le_abs_self k
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hεr), sq_nonneg r, abs_nonneg k]

/-- `k (c n^{1/3} + 1)/n ≤ ε/(n^{1/3})²` for all large `n`, `c = ε/(2(k + 1))`, `k ≥ 0`. -/
private theorem eventually_boot_div_le_div_rpow_sq {k : ℝ} (hk : 0 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, k * (ε / (2 * (k + 1)) * (n : ℝ) ^ (1 / 3 : ℝ) + 1) / n ≤
      ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (2 * k / ε + 1), eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  set c := ε / (2 * (k + 1)) with hcdef
  have hk1 : 0 < k + 1 := by linarith
  have hc : k * c ≤ ε / 2 := by
    rw [hcdef, show k * (ε / (2 * (k + 1))) = ε / 2 * (k / (k + 1)) by field_simp]
    have : k / (k + 1) ≤ 1 := (div_le_one hk1).2 (by linarith)
    nlinarith
  have h2k : k ≤ ε / 2 * r := by
    have h1 : 2 * k / ε ≤ r := by linarith
    have h2 := (div_le_iff₀ hε).1 h1
    linarith
  have hnum : k * (c * r + 1) ≤ ε * r := by nlinarith
  rw [← hr3]
  calc k * (c * r + 1) / r ^ 3 ≤ ε * r / r ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = ε / r ^ 2 := by field_simp

variable [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E]

/-- **Near maximizers of the paper's weighted criterion and of the tilted one coincide** for
i.i.d. samples on the canonical space `Pⁿ`, `rₙ = n^{1/3}`, if `|w| ≤ W` and the regressors
have null ties: the two sample criteria differ by at most `W dim E / n` outside a null event
(`abs_sampleMean_indexTilt_sub_le`, `measure_pi_indexPt_msManyTies`). Both directions. -/
theorem tendsto_near_indexTilt_iff_indexCrit {P : Measure Z} [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1) (hx2 : Measurable x2) {W : ℝ}
    (hW : ∀ z, |w z| ≤ W) (hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0) (θ0 : E)
    {Θ : Set E} {θhat : ∀ n, (Fin n → Z) → E} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i)}) atTop (𝓝 0)) ↔
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 (θhat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i)})
      atTop (𝓝 0)) := by
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ B : ∀ n, Set (Fin n → Z),
      Tendsto (fun n => Measure.pi (fun _ : Fin n => P) (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x ∉ B n, ∀ θ, |(n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i) -
        (n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i)| ≤
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    intro ε hε
    refine ⟨fun n => {x | (fun i => indexPt x1 x2 (x i)) ∈ msManyTies n}, ?_, ?_⟩
    · simp only [measure_pi_indexPt_msManyTies hx1 hx2 hnull]
      exact tendsto_const_nhds
    · filter_upwards [eventually_div_le_div_rpow_sq (W * Module.finrank ℝ E) hε] with n hn
        x hx θ
      rw [abs_sub_comm]
      exact (abs_sampleMean_indexTilt_sub_le hW hx θ0 θ).trans hn
  constructor
  · exact tendsto_near_of_close (μ := fun n => Measure.pi fun _ : Fin n => P)
      (F := fun n x θ => (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i))
      (G := fun n x θ => (n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i)) (θh := θhat)
      (r := fun n => (n : ℝ) ^ (1 / 3 : ℝ)) hclose
  · refine tendsto_near_of_close (μ := fun n => Measure.pi fun _ : Fin n => P)
      (G := fun n x θ => (n : ℝ)⁻¹ * ∑ i, indexCrit w x1 x2 θ (x i))
      (F := fun n x θ => (n : ℝ)⁻¹ * ∑ i, indexTiltCrit w x1 x2 θ0 θ (x i)) (θh := θhat)
      (r := fun n => (n : ℝ) ^ (1 / 3 : ℝ)) fun ε hε => ?_
    obtain ⟨B, hB, hn⟩ := hclose ε hε
    exact ⟨B, hB, hn.mono fun n hn x hx θ => by rw [abs_sub_comm]; exact hn x hx θ⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Ties in an i.i.d. sample on a general probability space are null. -/
theorem measure_indexPt_msManyTies {P : Measure Z} [IsProbabilityMeasure P] {x1 : Z → ℝ}
    {x2 : Z → E} (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0) {X : ℕ → Ω → Z}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P) (n : ℕ) :
    μ {ω | (fun i : Fin n => indexPt x1 x2 (X i ω)) ∈ msManyTies n} = 0 := by
  have hXm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  refine le_antisymm ?_ zero_le
  calc μ {ω | (fun i : Fin n => indexPt x1 x2 (X i ω)) ∈ msManyTies n} =
        μ ((fun ω (i : Fin n) => X i ω) ⁻¹'
          {x | (fun i => indexPt x1 x2 (x i)) ∈ msManyTies n}) := rfl
    _ ≤ (μ.map fun ω (i : Fin n) => X i ω)
          {x | (fun i => indexPt x1 x2 (x i)) ∈ msManyTies n} :=
        Measure.le_map_apply hXm.aemeasurable _
    _ = 0 := by rw [hlawn n, measure_pi_indexPt_msManyTies hx1 hx2 hnull n]

/-- **Near maximizers of the paper's weighted sample criterion and of the tilted one coincide**
on a general probability space with i.i.d. data, `rₙ = n^{1/3}` (both directions). -/
theorem tendsto_near_indexTilt_iff_indexCrit_iid {P : Measure Z} [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1) (hx2 : Measurable x2) {W : ℝ}
    (hW : ∀ z, |w z| ≤ W) (hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0) (θ0 : E)
    {Θ : Set E} {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 θ (X i ω)})
      atTop (𝓝 0)) ↔
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit w x1 x2 θ0 (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit w x1 x2 θ0 θ (X i ω)}) atTop (𝓝 0)) := by
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ → Set Ω,
      Tendsto (fun n => μ (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ ω ∉ B n, ∀ θ, |(n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 θ (X i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit w x1 x2 θ0 θ (X i ω)| ≤
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    intro ε hε
    refine ⟨fun n => {ω | (fun i : Fin n => indexPt x1 x2 (X i ω)) ∈ msManyTies n}, ?_, ?_⟩
    · simp only [measure_indexPt_msManyTies hx1 hx2 hnull hX hlawn]
      exact tendsto_const_nhds
    · filter_upwards [eventually_div_le_div_rpow_sq (W * Module.finrank ℝ E) hε] with n hn
        ω hω θ
      rw [abs_sub_comm]
      exact (abs_sampleMean_indexTilt_sub_le (x := fun i => X i ω) hW hω θ0 θ).trans hn
  constructor
  · exact tendsto_near_of_close (Ω := fun _ => Ω) (μ := fun _ => μ)
      (F := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 θ (X i ω))
      (G := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit w x1 x2 θ0 θ (X i ω))
      (θh := θhat) (r := fun n => (n : ℝ) ^ (1 / 3 : ℝ)) hclose
  · refine tendsto_near_of_close (Ω := fun _ => Ω) (μ := fun _ => μ)
      (G := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, indexCrit w x1 x2 θ (X i ω))
      (F := fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, indexTiltCrit w x1 x2 θ0 θ (X i ω))
      (θh := θhat) (r := fun n => (n : ℝ) ^ (1 / 3 : ℝ)) fun ε hε => ?_
    obtain ⟨B, hB, hn⟩ := hclose ε hε
    exact ⟨B, hB, hn.mono fun n hn x hx θ => by rw [abs_sub_comm]; exact hn x hx θ⟩

/-- **Near maximizers of the paper's reshaped weighted bootstrap criterion and of the tilted one
coincide**: for i.i.d. data on `(Ω, μ)` with `|w| ≤ W` and null ties, Efron's resampling and any
`θ̂ₙ`, `H̃ₙ`, up to `o_P(rₙ⁻²)`, `rₙ = n^{1/3}` (both directions). Outside the null event of
ties the reshaped criteria differ by at most `W dim E (K + 1)/n`, `K` the largest multiplicity
of the resampling (`abs_reshape_indexTilt_sub_le`), and `P(K ≥ c n^{1/3}) → 0` for every
`c > 0` (`tendsto_efronMeasure_exists_le_bootCount`). -/
theorem tendsto_near_reshape_indexTilt_iff_indexCrit [IsProbabilityMeasure μ]
    {P : Measure Z} [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1) (hx2 : Measurable x2) {W : ℝ}
    (hW : ∀ z, |w z| ≤ W) (hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0) (θ0 : E)
    {Θ : Set E} {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ}
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) ↔
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0)) := by
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ B : ∀ n, Set (Ω × (Fin n → Fin n)),
      Tendsto (fun n => (μ.prod (efronMeasure n)) (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ p ∉ B n, ∀ θ,
        |reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun j => X (p.2 j) p.1))
            (sampleMean (fun z θ => indexCrit w x1 x2 θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (Ht n p.1) θ -
          reshape (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun j => X (p.2 j) p.1))
            (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (Ht n p.1) θ| ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    intro ε hε
    obtain ⟨z0⟩ : Nonempty Z := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := P)
      rw [univ_eq_empty_iff.2 h, measure_empty] at this
      exact zero_ne_one this
    have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW z0)
    set k : ℝ := W * Module.finrank ℝ E with hkdef
    have hk : 0 ≤ k := by positivity
    set c : ℝ := ε / (2 * (k + 1)) with hcdef
    have hc : 0 < c := by positivity
    refine ⟨fun n => {ω | (fun i : Fin n => indexPt x1 x2 (X i ω)) ∈ msManyTies n} ×ˢ univ ∪
      univ ×ˢ {v : Fin n → Fin n | ∃ i, c * (n : ℝ) ^ (1 / 3 : ℝ) ≤ bootCount v i}, ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_efronMeasure_exists_le_bootCount hc) (fun n => zero_le) fun n => ?_
      refine (measure_union_le _ _).trans (le_of_eq ?_)
      rw [Measure.prod_prod, Measure.prod_prod, measure_indexPt_msManyTies hx1 hx2 hnull hX hlawn,
        zero_mul, zero_add, measure_univ, one_mul]
    · filter_upwards [eventually_boot_div_le_div_rpow_sq hk hε] with n hn p hp θ
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, mem_ofPred_eq,
        not_exists, not_le] at hp
      have hK : ∀ i, (bootCount p.2 i : ℝ) ≤ c * (n : ℝ) ^ (1 / 3 : ℝ) := fun i => (hp.2 i).le
      rw [abs_sub_comm]
      refine (abs_reshape_indexTilt_sub_le (x := fun i => X i p.1) hW hp.1 p.2 hK θ0
        (θhat n p.1) (Ht n p.1) θ).trans ?_
      rw [← hkdef, mul_assoc] at *
      exact hn
  constructor
  · exact tendsto_near_of_close (μ := fun n => μ.prod (efronMeasure n))
      (F := fun n p θ => reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z)
        (fun j => X (p.2 j) p.1)) (sampleMean (fun z θ => indexCrit w x1 x2 θ z)
          (fun i : Fin n => X i p.1)) (θhat n p.1) (Ht n p.1) θ)
      (G := fun n p θ => reshape (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z)
        (fun j => X (p.2 j) p.1)) (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z)
          (fun i : Fin n => X i p.1)) (θhat n p.1) (Ht n p.1) θ)
      (θh := fun n p => θt n p.1 p.2) (r := fun n => (n : ℝ) ^ (1 / 3 : ℝ)) hclose
  · refine tendsto_near_of_close (μ := fun n => μ.prod (efronMeasure n))
      (G := fun n p θ => reshape (sampleMean (fun z θ => indexCrit w x1 x2 θ z)
        (fun j => X (p.2 j) p.1)) (sampleMean (fun z θ => indexCrit w x1 x2 θ z)
          (fun i : Fin n => X i p.1)) (θhat n p.1) (Ht n p.1) θ)
      (F := fun n p θ => reshape (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z)
        (fun j => X (p.2 j) p.1)) (sampleMean (fun z θ => indexTiltCrit w x1 x2 θ0 θ z)
          (fun i : Fin n => X i p.1)) (θhat n p.1) (Ht n p.1) θ)
      (θh := fun n p => θt n p.1 p.2) (r := fun n => (n : ℝ) ^ (1 / 3 : ℝ)) fun ε hε => ?_
    obtain ⟨B, hB, hn⟩ := hclose ε hε
    exact ⟨B, hB, hn.mono fun n hn x hx θ => by rw [abs_sub_comm]; exact hn x hx θ⟩

end NearMax

end CubeRoot

end EmpiricalProcess
