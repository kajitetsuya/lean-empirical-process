/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TwoSample
import EmpiricalProcess.Statistics.CriticalValues
import Mathlib.Probability.StrongLaw

/-!
# The completely tucked Brownian sheet and the bootstrap independence process

van der Vaart and Wellner (2023), §3.9, pp. 514–516.

## Main results

* `integral_indicator_sub_mul_indicator_sub`, `integral_centeredProd_cells` (**Example 3.9.2**,
  p. 514, for arbitrary marginals on `ℝ`): for the cells `f_s = 1_{(−∞, s]}`, `g_t = 1_{(−∞, t]}`
  and `H = P × Q`, the covariance of the limit independence process is
  `(F(s₁ ∧ s₂) − F(s₁)F(s₂))(G(t₁ ∧ t₂) − G(t₁)G(t₂))` with `F`, `G` the distribution
  functions; `integral_centeredProd_cells_unit` gives the book's
  `(s₁ ∧ s₂ − s₁s₂)(t₁ ∧ t₂ − t₁t₂)` for the uniform law on the unit square, and
  `integral_centeredProd_cells_unit_boundary` the vanishing of the variance on the boundary
  ("completely tucked").
* `bootIndep_algebra` (the first display in the proof of **Theorem 3.9.3**, p. 515): the bootstrap
  independence process `√n(Ĥₙ − P̂ₙ × Q̂ₙ)(f × g)` in terms of `Ĝₙ = √n(Ĥₙ − ℙₙ × ℚₙ)`.
* `ae_tendsto_mean_sq_mul_mean_sq` and `ae_tendsto_lindeberg_prodEmp` (the almost sure
  conditions in the proof of **Theorem 3.9.3**, pp. 515–516): for envelopes `F`, `G` with
  `HF², HG² < ∞` and i.i.d. `(Xᵢ, Yᵢ) ∼ H`, almost surely
  `(ℙₙ × ℚₙ)(F × G)² = ℙₙF² ℚₙG² → HF² HG²` and, for every `ε > 0`,
  `(ℙₙ × ℚₙ)(F × G)² 1{|F × G| > ε√n} → 0`. `ae_tendsto_lindeberg_prodEmp_canon`: the
  canonical i.i.d. sequence from any `H` satisfies the hypotheses (non-vacuity).

## Deviations from the book

* Example 3.9.2 is stated for the covariance of the centered products under `H = P × Q`
  (`integral_centeredProd_mul_centeredProd_prod`), not for the law of the limit process; the
  identification of the limit as a Gaussian process on the unit square is not formalized.
* The almost sure conditions need only pairwise independence of the pairs `(Xᵢ, Yᵢ)` (Etemadi's
  strong law), measurability of `F`, `G`, and `HF², HG² < ∞`; the dependence between `Xᵢ` and
  `Yᵢ` is arbitrary, as in the book.

## Not formalized

* **Theorem 3.9.3** itself is in `EmpiricalProcess.Statistics.IndependenceBootstrapCLT`
  (`ae_weakConv_indepBoot`, for `Ĝₙ`), from the library's Theorem 2.8.9, the conditions above,
  and the uniform convergence of the semimetrics proved there under Glivenko–Cantelli
  hypotheses on the classes of products `{f_s f_t}`, `{g_s g_t}` (and on `{f_t}`, `{g_t}` for
  the convergence of the covariances). The continuous-mapping step
  from `Ĝₙ` to `Ẑₙ` (the algebra `bootIndep_algebra` together with the negligibility of the
  product term) is in `EmpiricalProcess.Statistics.IndependenceBootstrapZ`
  (`ae_weakConv_indepBootZ`), with the bootstrap critical values and the bootstrap test.
* The conditional weak convergence of the whole permutation independence process `Z̃ₙ`
  (pp. 516–517) in `ℓ^∞(𝓕 × 𝓖)`. Its finite-dimensional limits (Problem 3.9.1) are
  `ae_tendsto_dBL_permIndepLaw` in `EmpiricalProcess.Statistics.PermutationIndependence`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Example 3.9.2: the completely tucked Brownian sheet -/

section TuckedSheet

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- The covariance of two cell indicators: for `f_s = 1_{(−∞, s]}`,
`∫ (f_{s₁} − Pf_{s₁})(f_{s₂} − Pf_{s₂}) dP = F(s₁ ∧ s₂) − F(s₁)F(s₂)`, `F(s) = P(−∞, s]`. -/
theorem integral_indicator_sub_mul_indicator_sub (s₁ s₂ : ℝ) :
    ∫ x, ((Iic s₁).indicator (fun _ => (1 : ℝ)) x - ∫ x, (Iic s₁).indicator (fun _ => 1) x ∂P) *
        ((Iic s₂).indicator (fun _ => (1 : ℝ)) x -
          ∫ x, (Iic s₂).indicator (fun _ => 1) x ∂P) ∂P =
      P.real (Iic (min s₁ s₂)) - P.real (Iic s₁) * P.real (Iic s₂) := by
  have hI : ∀ s : ℝ, ∫ x, (Iic s).indicator (fun _ => (1 : ℝ)) x ∂P = P.real (Iic s) := by
    intro s
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
  simp only [hI]
  set a := P.real (Iic s₁)
  set b := P.real (Iic s₂)
  have hpt : ∀ x, ((Iic s₁).indicator (fun _ => (1 : ℝ)) x - a) *
      ((Iic s₂).indicator (fun _ => (1 : ℝ)) x - b) =
      ((Iic (min s₁ s₂)).indicator (fun _ => (1 : ℝ)) x -
        b * (Iic s₁).indicator (fun _ => (1 : ℝ)) x) -
        (a * (Iic s₂).indicator (fun _ => (1 : ℝ)) x - a * b) := by
    intro x
    by_cases h1 : x ≤ s₁ <;> by_cases h2 : x ≤ s₂ <;>
      simp [h1, h2] <;> ring
  have i1 := (integrable_const (1 : ℝ) (μ := P)).indicator (measurableSet_Iic (a := s₁))
  have i2 := (integrable_const (1 : ℝ) (μ := P)).indicator (measurableSet_Iic (a := s₂))
  have i3 := (integrable_const (1 : ℝ) (μ := P)).indicator
    (measurableSet_Iic (a := min s₁ s₂))
  simp_rw [hpt]
  rw [integral_sub, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const]
  · simp only [hI, probReal_univ, smul_eq_mul, one_mul, a, b]
    ring
  · exact i2.const_mul a
  · exact integrable_const _
  · exact i3
  · exact i1.const_mul b
  · exact i3.sub (i1.const_mul b)
  · exact (i2.const_mul a).sub (integrable_const _)

variable (Q : Measure ℝ) [IsProbabilityMeasure Q]

/-- **Example 3.9.2** (p. 514), general marginals: under `H = P × Q`, the covariance of the
limit independence process at the cells `(s₁, t₁)`, `(s₂, t₂)` is
`(F(s₁ ∧ s₂) − F(s₁)F(s₂))(G(t₁ ∧ t₂) − G(t₁)G(t₂))`, with `F`, `G` the distribution functions
of `P`, `Q`. This is the covariance of `Z(F(s), G(t))` for the completely tucked Brownian sheet
`Z` (the book's representation on p. 514). -/
theorem integral_centeredProd_cells (s₁ s₂ t₁ t₂ : ℝ) :
    ∫ z, centeredProd (P.prod Q) ((Iic s₁).indicator fun _ => 1) ((Iic t₁).indicator fun _ => 1) z *
        centeredProd (P.prod Q) ((Iic s₂).indicator fun _ => 1)
          ((Iic t₂).indicator fun _ => 1) z ∂P.prod Q =
      (P.real (Iic (min s₁ s₂)) - P.real (Iic s₁) * P.real (Iic s₂)) *
        (Q.real (Iic (min t₁ t₂)) - Q.real (Iic t₁) * Q.real (Iic t₂)) := by
  rw [integral_centeredProd_mul_centeredProd_prod, integral_indicator_sub_mul_indicator_sub,
    integral_indicator_sub_mul_indicator_sub]

attribute [local instance] isProbabilityMeasure_volume_restrict_Icc_zero_one

/-- The distribution function of the uniform law on `[0, 1]`: `U(−∞, s] = s` for
`s ∈ [0, 1]`. -/
theorem volume_restrict_Icc_real_Iic {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic s) = s := by
  have e : Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 s := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs.2⟩⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, e, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal hs.1]

/-- **Example 3.9.2** (p. 514): for the uniform law on the unit square and the cells
`[0, s] × [0, t]`, the covariance of the limit independence process is
`(s₁ ∧ s₂ − s₁s₂)(t₁ ∧ t₂ − t₁t₂)`, the covariance of the completely tucked Brownian sheet. -/
theorem integral_centeredProd_cells_unit {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    ∫ z, centeredProd ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
        ((Iic s₁).indicator fun _ => 1) ((Iic t₁).indicator fun _ => 1) z *
      centeredProd ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
        ((Iic s₂).indicator fun _ => 1) ((Iic t₂).indicator fun _ => 1) z
        ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) =
      (min s₁ s₂ - s₁ * s₂) * (min t₁ t₂ - t₁ * t₂) := by
  have hmin : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → min a b ∈ Icc (0 : ℝ) 1 :=
    fun ha hb => ⟨le_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩
  rw [integral_centeredProd_cells, volume_restrict_Icc_real_Iic hs₁,
    volume_restrict_Icc_real_Iic hs₂, volume_restrict_Icc_real_Iic (hmin hs₁ hs₂),
    volume_restrict_Icc_real_Iic ht₁, volume_restrict_Icc_real_Iic ht₂,
    volume_restrict_Icc_real_Iic (hmin ht₁ ht₂)]

/-- **"Completely tucked"** (p. 514): the variance of the limit process at a cell `(s, t)` on the
boundary of the unit square (`s ∈ {0, 1}` or `t ∈ {0, 1}`) is zero. -/
theorem integral_centeredProd_cells_unit_boundary {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hb : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
    ∫ z, centeredProd ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
        ((Iic s).indicator fun _ => 1) ((Iic t).indicator fun _ => 1) z *
      centeredProd ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
        ((Iic s).indicator fun _ => 1) ((Iic t).indicator fun _ => 1) z
        ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  rw [integral_centeredProd_cells_unit hs hs ht ht, min_self, min_self]
  rcases hb with rfl | rfl | rfl | rfl <;> ring

end TuckedSheet

/-! ### Theorem 3.9.3: the bootstrap independence process -/

section BootstrapIndependence

/-- **The decomposition of the bootstrap independence process** (proof of Theorem 3.9.3,
p. 515). With `p = P̂ₙf`, `q = Q̂ₙg`, `h = Ĥₙ(f × g)` for the bootstrap sample and
`A = ℙₙf`, `B = ℚₙg` (so `(ℙₙ × ℚₙ)(f × g) = AB`):
`√n(h − pq) = √n(h − AB) − √n(p − A) B − A √n(q − B) − n^{-1/2} √n(p − A) √n(q − B)`,
i.e. `Ẑₙ(f, g) = Ĝₙ(f × g) − Ĝₙ(f × 1) ℚₙg − ℙₙf Ĝₙ(1 × g) − n^{-1/2} Ĝₙ(f × 1) Ĝₙ(1 × g)`. -/
theorem bootIndep_algebra {n : ℝ} (hn : 0 < n) (h p q A B : ℝ) :
    √n * (h - p * q) = √n * (h - A * B) - √n * (p - A) * B - A * (√n * (q - B)) -
      (√n)⁻¹ * ((√n * (p - A)) * (√n * (q - B))) := by
  have hs : √n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {Z : ℕ → Ω → 𝒳 × 𝒴}

/-- The strong law for a function of pairwise independent, identically distributed pairs, as an
average over `Fin n`. -/
theorem ae_tendsto_mean_comp (hZ : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {g : 𝒳 × 𝒴 → ℝ} (hgm : Measurable g) (hg : Integrable g (μ.map (Z 0))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, g (Z i ω)) atTop
      (𝓝 (∫ z, g z ∂(μ.map (Z 0)))) := by
  have hY0 : Integrable (g ∘ Z 0) μ :=
    (integrable_map_measure hgm.aestronglyMeasurable (hZ 0).aemeasurable).1 hg
  have hindY : Pairwise fun i j => IndepFun (g ∘ Z i) (g ∘ Z j) μ := fun i j hij =>
    (hind hij).comp hgm hgm
  have hidY : ∀ i, IdentDistrib (g ∘ Z i) (g ∘ Z 0) μ μ := fun i => (hid i).comp hgm
  filter_upwards [strong_law_ae (fun i => g ∘ Z i) hY0 hindY hidY] with ω hω
  have hE : μ[g ∘ Z 0] = ∫ z, g z ∂(μ.map (Z 0)) :=
    (integral_map (hZ 0).aemeasurable hgm.aestronglyMeasurable).symm
  rw [hE] at hω
  refine hω.congr fun n => ?_
  rw [smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i => g (Z i ω))]
  rfl

/-- **The envelope condition of Theorem 3.9.3** (p. 515, first line of the display): for
`F`, `G` with `HF², HG² < ∞`, almost surely
`(ℙₙ × ℚₙ)(F × G)² = n⁻² ∑ᵢ ∑ⱼ F(Xᵢ)² G(Yⱼ)² → HF² · HG²`; in particular it is `O(1)`. -/
theorem ae_tendsto_mean_sq_mul_mean_sq (hZ : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {F : 𝒳 → ℝ} {G : 𝒴 → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) (μ.map (Z 0)))
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) (μ.map (Z 0))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, F (Z i ω).1 ^ 2 * G (Z j ω).2 ^ 2) atTop
      (𝓝 ((∫ z, F z.1 ^ 2 ∂(μ.map (Z 0))) * ∫ z, G z.2 ^ 2 ∂(μ.map (Z 0)))) := by
  filter_upwards [ae_tendsto_mean_comp hZ hind hid ((hF.comp measurable_fst).pow_const 2) hF2,
    ae_tendsto_mean_comp hZ hind hid ((hG.comp measurable_snd).pow_const 2) hG2] with ω h1 h2
  refine (h1.mul h2).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← Finset.sum_mul_sum]
  ring

/-- **The Lindeberg condition of Theorem 3.9.3** (p. 516): for `F`, `G` with `HF², HG² < ∞`,
almost surely, for every `ε > 0`,
`(ℙₙ × ℚₙ)(F × G)² 1{|F × G| > ε√n} = n⁻² ∑ᵢ ∑ⱼ F(Xᵢ)²G(Yⱼ)² 1{|F(Xᵢ)G(Yⱼ)| > ε√n} → 0`.
The proof is the book's: for `M² ≤ ε√n` the double sum is at most
`ℙₙF²1{|F| > M} ℚₙG² + ℙₙF² ℚₙG²1{|G| > M}`, which converges almost surely to a limit that is
small for large `M`. -/
theorem ae_tendsto_lindeberg_prodEmp (hZ : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {F : 𝒳 → ℝ} {G : 𝒴 → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) (μ.map (Z 0)))
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) (μ.map (Z 0))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, (if ε * √(n : ℝ) < |F (Z i ω).1 * G (Z j ω).2| then
        F (Z i ω).1 ^ 2 * G (Z j ω).2 ^ 2 else 0)) atTop (𝓝 0) := by
  set H := μ.map (Z 0)
  -- truncated squares
  set a : ℕ → 𝒳 × 𝒴 → ℝ := fun M z => if (M : ℝ) < |F z.1| then F z.1 ^ 2 else 0
  set b : ℕ → 𝒳 × 𝒴 → ℝ := fun M z => if (M : ℝ) < |G z.2| then G z.2 ^ 2 else 0
  have hFm : Measurable fun z : 𝒳 × 𝒴 => F z.1 := hF.comp measurable_fst
  have hGm : Measurable fun z : 𝒳 × 𝒴 => G z.2 := hG.comp measurable_snd
  have ham : ∀ M, Measurable (a M) := fun M =>
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hFm))
      (hFm.pow_const 2) measurable_const
  have hbm : ∀ M, Measurable (b M) := fun M =>
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hGm))
      (hGm.pow_const 2) measurable_const
  have ha_le : ∀ M z, 0 ≤ a M z ∧ a M z ≤ F z.1 ^ 2 := fun M z => by
    simp only [a]; split_ifs <;> exact ⟨by positivity, by first | exact le_rfl | positivity⟩
  have hb_le : ∀ M z, 0 ≤ b M z ∧ b M z ≤ G z.2 ^ 2 := fun M z => by
    simp only [b]; split_ifs <;> exact ⟨by positivity, by first | exact le_rfl | positivity⟩
  have haint : ∀ M, Integrable (a M) H := fun M =>
    hF2.mono' (ham M).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha_le M z).1]; exact (ha_le M z).2)
  have hbint : ∀ M, Integrable (b M) H := fun M =>
    hG2.mono' (hbm M).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb_le M z).1]; exact (hb_le M z).2)
  -- the tails vanish as `M → ∞` (dominated convergence)
  have hlimA : Tendsto (fun M : ℕ => ∫ z, a M z ∂H) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun z => F z.1 ^ 2)
      (fun M => (ham M).aestronglyMeasurable) hF2 (fun M => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha_le M z).1]; exact (ha_le M z).2)
      (Eventually.of_forall fun z => (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
        filter_upwards [eventually_ge_atTop ⌈|F z.1|⌉₊] with M hM
        have : |F z.1| ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.2 hM)
        simp [a, not_lt.2 this]))
    simpa using this
  have hlimB : Tendsto (fun M : ℕ => ∫ z, b M z ∂H) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun z => G z.2 ^ 2)
      (fun M => (hbm M).aestronglyMeasurable) hG2 (fun M => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb_le M z).1]; exact (hb_le M z).2)
      (Eventually.of_forall fun z => (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
        filter_upwards [eventually_ge_atTop ⌈|G z.2|⌉₊] with M hM
        have : |G z.2| ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.2 hM)
        simp [b, not_lt.2 this]))
    simpa using this
  -- almost sure convergence of all the averages
  have hA := ae_tendsto_mean_comp hZ hind hid (hFm.pow_const 2) hF2
  have hB := ae_tendsto_mean_comp hZ hind hid (hGm.pow_const 2) hG2
  have hAM := ae_all_iff.2 fun M => ae_tendsto_mean_comp hZ hind hid (ham M) (haint M)
  have hBM := ae_all_iff.2 fun M => ae_tendsto_mean_comp hZ hind hid (hbm M) (hbint M)
  filter_upwards [hA, hB, hAM, hBM] with ω hA hB hAM hBM ε hε
  set PF := ∫ z, F z.1 ^ 2 ∂H
  set QG := ∫ z, G z.2 ^ 2 ∂H
  rw [Metric.tendsto_nhds]
  intro η hη
  -- choose `M` with a small limit bound
  have hlimM : Tendsto (fun M : ℕ => (∫ z, a M z ∂H) * QG + PF * ∫ z, b M z ∂H) atTop
      (𝓝 0) := by
    simpa using (hlimA.mul_const QG).add (hlimB.const_mul PF)
  obtain ⟨M, hM⟩ := (hlimM.eventually (gt_mem_nhds (half_pos hη))).exists
  have hU : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * ∑ i : Fin n, a M (Z i ω)) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, G (Z i ω).2 ^ 2) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n, F (Z i ω).1 ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, b M (Z i ω)))
      atTop (𝓝 ((∫ z, a M z ∂H) * QG + PF * ∫ z, b M z ∂H)) :=
    ((hAM M).mul hB).add (hA.mul (hBM M))
  have hn : ∀ᶠ n : ℕ in atTop, (M : ℝ) ^ 2 ≤ ε * √(n : ℝ) := by
    have : Tendsto (fun n : ℕ => ε * √(n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
    exact this.eventually (eventually_ge_atTop _)
  filter_upwards [hU.eventually (gt_mem_nhds (show _ < η by linarith)), hn] with n hUn hMn
  -- the pointwise bound
  have hterm : ∀ x y : ℝ, (if ε * √(n : ℝ) < |x * y| then x ^ 2 * y ^ 2 else 0) ≤
      (if (M : ℝ) < |x| then x ^ 2 else 0) * y ^ 2 +
        x ^ 2 * (if (M : ℝ) < |y| then y ^ 2 else 0) := by
    intro x y
    have h0 : ∀ (c : Prop) [Decidable c] (u : ℝ), 0 ≤ u → 0 ≤ (if c then u else 0) :=
      fun c _ u hu => by split_ifs <;> positivity
    split_ifs with h1 h2 h3 h3
    · nlinarith [sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg x, sq_nonneg y]
    · exfalso
      have hx : |x| ≤ M := not_lt.1 h2
      have hy : |y| ≤ M := not_lt.1 h3
      rw [abs_mul] at h1
      nlinarith [abs_nonneg x, abs_nonneg y]
    · positivity
    · positivity
    · positivity
    · positivity
  have hnonneg : 0 ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
      (if ε * √(n : ℝ) < |F (Z i ω).1 * G (Z j ω).2| then
        F (Z i ω).1 ^ 2 * G (Z j ω).2 ^ 2 else 0) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
      fun j _ => ?_)
    split_ifs <;> positivity
  have hle : ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
      (if ε * √(n : ℝ) < |F (Z i ω).1 * G (Z j ω).2| then
        F (Z i ω).1 ^ 2 * G (Z j ω).2 ^ 2 else 0) ≤
      ((n : ℝ)⁻¹ * ∑ i : Fin n, a M (Z i ω)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, G (Z i ω).2 ^ 2) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n, F (Z i ω).1 ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, b M (Z i ω)) := by
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        (if ε * √(n : ℝ) < |F (Z i ω).1 * G (Z j ω).2| then
          F (Z i ω).1 ^ 2 * G (Z j ω).2 ^ 2 else 0) ≤
        (∑ i : Fin n, a M (Z i ω)) * (∑ j : Fin n, G (Z j ω).2 ^ 2) +
          (∑ i : Fin n, F (Z i ω).1 ^ 2) * (∑ j : Fin n, b M (Z j ω)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hterm _ _
    have e : ((n : ℝ)⁻¹ * ∑ i : Fin n, a M (Z i ω)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, G (Z i ω).2 ^ 2) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, F (Z i ω).1 ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, b M (Z i ω)) =
        ((n : ℝ) ^ 2)⁻¹ * ((∑ i : Fin n, a M (Z i ω)) * (∑ j : Fin n, G (Z j ω).2 ^ 2) +
          (∑ i : Fin n, F (Z i ω).1 ^ 2) * (∑ j : Fin n, b M (Z j ω))) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- **Non-vacuity of `ae_tendsto_lindeberg_prodEmp`**: for any
law `H` on `𝒳 × 𝒴` (dependence allowed) and measurable `F`, `G` with `HF², HG² < ∞`, the
canonical i.i.d. sequence of pairs satisfies the Lindeberg condition of Theorem 3.9.3. -/
theorem ae_tendsto_lindeberg_prodEmp_canon (H : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure H]
    {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) H)
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) H) :
    ∀ᵐ ω ∂canonLaw H, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n,
        (if ε * √(n : ℝ) < |F (canonSample i ω).1 * G (canonSample j ω).2| then
          F (canonSample i ω).1 ^ 2 * G (canonSample j ω).2 ^ 2 else 0)) atTop (𝓝 0) := by
  have hmap : (canonLaw H).map (canonSample 0) = H := map_canonSample H 0
  exact ae_tendsto_lindeberg_prodEmp measurable_canonSample
    (fun i j hij => (iIndepFun_canonSample H).indepFun hij) (identDistrib_canonSample H) hF hG
    (by rw [hmap]; exact hF2) (by rw [hmap]; exact hG2)

/-- **Non-vacuity of `ae_tendsto_mean_sq_mul_mean_sq`**: for any law `H` on `𝒳 × 𝒴` and
measurable `F`, `G` with `HF², HG² < ∞`, the canonical i.i.d. sequence of pairs satisfies the
envelope condition of Theorem 3.9.3. -/
theorem ae_tendsto_mean_sq_mul_mean_sq_canon (H : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure H]
    {F : 𝒳 → ℝ} {G : 𝒴 → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hF2 : Integrable (fun z : 𝒳 × 𝒴 => F z.1 ^ 2) H)
    (hG2 : Integrable (fun z : 𝒳 × 𝒴 => G z.2 ^ 2) H) :
    ∀ᵐ ω ∂canonLaw H, Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, F (canonSample i ω).1 ^ 2 * G (canonSample j ω).2 ^ 2) atTop
      (𝓝 ((∫ z, F z.1 ^ 2 ∂H) * ∫ z, G z.2 ^ 2 ∂H)) := by
  have hmap : (canonLaw H).map (canonSample 0) = H := map_canonSample H 0
  have := ae_tendsto_mean_sq_mul_mean_sq measurable_canonSample
    (fun i j hij => (iIndepFun_canonSample H).indepFun hij) (identDistrib_canonSample H) hF hG
    (by rw [hmap]; exact hF2) (by rw [hmap]; exact hG2)
  rwa [hmap] at this

end BootstrapIndependence

end EmpiricalProcess
