/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.GenericChaining

/-!
# Generic chaining for the modulus of continuity

van der Vaart and Wellner (2023), §2.2.5, Theorem 2.2.16 (p. 158, proof pp. 158–159), with
Problem 2.2.27 (p. 170), which the proof invokes as "an extension of Lemma 2.2.2".

For Young functions `φ`, `ψ` with `φ(y / x) ≤ ψ(y) / ψ(x)` for `y ≥ c x`, `x ≥ 1`, a separable
process with `‖X_s − X_t‖_ψ ≤ C d(s, t)`, a `ψ`-admissible sequence `T₀, T₁, …` and `j₀ ≥ 0`,
Theorem 2.2.16 bounds `‖sup_{d(s,t) < δ} |X_s − X_t|‖_φ` by
`K C (sup_t ∑_{j ≥ j₀} d(t, Tⱼ) 4ʲ + ∑_{j ≥ j₀} ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ`
`+ δ ψ⁻¹(|T_{j₀}|²))`. The book states the exponential case for `ψ = ψ_p` and the `φ`-norm of
any compatible `φ`, with the second series omitted; it is formalized here with `φ = ψ = ψ_p`, a
`ψ_p`-norm bound, which implies the book's form through `‖·‖_φ ≲ ‖·‖_ψ` (a step not formalized
here).

## Main declarations

* `IsYoung.exists_finiteMax_chainingCompatible`: Problem 2.2.27 (an exercise in the book, proved
  here): `‖max_{i ≤ m} |Xᵢ|‖_φ ≤ K ψ⁻¹(m) max_i ‖Xᵢ‖_ψ`.
* `chainSumFrom`, `chainAvgFrom`: the tails from `j₀` of the two series of Theorem 2.2.14.
* `IsYoung.exists_genericChaining_modulus`: Theorem 2.2.16, general `φ`, `ψ`.
* `exists_genericChaining_modulus_psiExp`: Theorem 2.2.16, exponential case `φ = ψ = ψ_p`.
* `orliczNormENN_iSup_lt_sub_le_finset`, `orliczNormENN_iSup_lt_sub_le_finset_psiExp`: the two
  cases for a finite index set, with explicit constants.

## Implementation notes

* The strict inequality `d(s, t) < δ` is the book's (p. 158). Separability and `C` as a factor
  of the bound are as in the library's Theorem 2.2.4 (`IsYoung.exists_maximalInequality`).
* The chains of Theorem 2.2.14 are cut at level `j₀` by replacing the projections below `j₀` with
  the identity (`exists_truncProj`, `truncChain_hyps`). The resulting chains end at points of
  `T_{j₀}` that depend on the starting point, so the core estimate of Theorem 2.2.14
  (`orliczNormENN_iSup_chain_le`, which has a common end point) is restated for variable end
  points (`orliczNormENN_iSup_chain_le_of_ends`, repeating its proof), and likewise the union
  bound of the exponential case (`measure_iSup_chain_gt_le_of_ends`).
* As in the library's Theorem 2.2.14, the book's reduction to `T = Tₖ₊₁` is replaced by chains of
  depth `k` ending in the finite index set. In the general case `k → ∞`; in the exponential case
  the end points move with `k`, so one depth `k`, depending only on the number of points and `j₀`,
  is chosen to make the last link cost at most `e^{-x^p}` in the union bound
  (`exists_card_div_psiExp_le`).
* Constants (the library's own): `K = (1 + φ(c)) (1 + ψ(1))` in Problem 2.2.27;
  `40 + 40 c κ_φ + K₂` in the general case (`κ_φ` a bound for the `φ`-norm of constants, `K₂` the
  constant of Problem 2.2.27); `360 + K₀` in the exponential case (`K₀` the constant of
  Lemma 2.2.2 for `ψ_p`).
* Not formalized: Lemma 2.2.17 and the remarks on `ψ`-admissible partitions (p. 159).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ψ φ : ℝ → ℝ}

/-! ### Problem 2.2.27: the finite maximum for a pair `φ`, `ψ` -/

theorem youngExt_ofReal (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    youngExt ψ (ENNReal.ofReal r) = ENNReal.ofReal (ψ r) := by
  rw [youngExt_of_ne_top _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- The pointwise inequality of Problem 2.2.27 (p. 170): for `x ≥ 1` with `ψ(x) > 0` and every
`y ∈ [0, ∞]`, `φ(y / x) ≤ ψ(y) / ψ(x) + φ(c)`. On `{y ≥ c x}` this is the assumption of
Theorem 2.2.14; on `{y < c x}`, `φ(y / x) ≤ φ(c)`. -/
theorem ChainingCompatible.youngExt_div_le_add {c : ℝ≥0} (h : ChainingCompatible φ ψ c)
    (hφ : IsYoung φ) (hψ : IsYoung ψ) {x : ℝ} (hx : 1 ≤ x) (hψx : 0 < ψ x) (Y : ℝ≥0∞) :
    youngExt φ (Y / ENNReal.ofReal x) ≤
      youngExt ψ Y / ENNReal.ofReal (ψ x) + ENNReal.ofReal (φ c) := by
  have hx0 : 0 < x := by linarith
  by_cases hY : Y = ⊤
  · subst hY
    simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, youngExt_top]
    simp
  set y : ℝ := Y.toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hYy : Y = ENNReal.ofReal y := (ENNReal.ofReal_toReal hY).symm
  have hφc : 0 ≤ φ c := hφ.nonneg c.coe_nonneg
  have hq : 0 ≤ ψ y / ψ x := div_nonneg (hψ.nonneg hy0) hψx.le
  rw [hYy, ← ENNReal.ofReal_div_of_pos hx0, youngExt_ofReal _ (div_nonneg hy0 hx0.le),
    youngExt_ofReal _ hy0, ← ENNReal.ofReal_div_of_pos hψx, ← ENNReal.ofReal_add hq hφc]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hcy : (c : ℝ) * x ≤ y
  · linarith [h x y hx hcy]
  · have : y / x ≤ c := by
      rw [div_le_iff₀ hx0]
      linarith
    linarith [hφ.mono (div_nonneg hy0 hx0.le) this]

/-- The core estimate of Problem 2.2.27 for one admissible `C` and one `x`: if `x ≥ 1`,
`ψ(x) ≥ m > 0` for the number `m` of variables and `C` lies strictly above their `ψ`-norms, then
`‖max Yᵢ‖_φ ≤ (1 + φ(c)) x C`. -/
theorem ChainingCompatible.orliczNormENN_finsetSup_le [IsProbabilityMeasure μ] {c : ℝ≥0}
    (h : ChainingCompatible φ ψ c) (hφ : IsYoung φ) (hψ : IsYoung ψ) {x : ℝ} (hx : 1 ≤ x)
    (hψx : 0 < ψ x) {ι : Type*} (I : Finset ι) (Y : ι → Ω → ℝ≥0∞)
    (hY : ∀ i ∈ I, AEMeasurable (Y i) μ) (hm : (I.card : ℝ) ≤ ψ x) {C : ℝ≥0}
    (hC : (I.sup fun i => orliczNormENN ψ (Y i) μ) < C) :
    orliczNormENN φ (fun ω => I.sup fun i => Y i ω) μ ≤
      (C : ℝ≥0∞) * ENNReal.ofReal ((1 + φ c) * x) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sup_empty, bot_eq_zero]
    rw [hφ.orliczNormENN_zero]
    exact zero_le
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
  have hφc : 0 ≤ φ c := hφ.nonneg c.coe_nonneg
  have hx0 : 0 < x := by linarith
  set a : ℝ := 1 + φ c with ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set E : ℝ≥0 := C * (a * x).toNNReal with hE
  have hE0 : 0 < E := mul_pos hC0 (Real.toNNReal_pos.2 (mul_pos ha0 hx0))
  have hEc : (E : ℝ≥0∞) = (C : ℝ≥0∞) * ENNReal.ofReal (a * x) := by
    rw [hE, ENNReal.coe_mul]
    rfl
  rw [← hEc]
  refine orliczNormENN_le hE0 ?_
  set A : ℝ≥0∞ := ENNReal.ofReal a with hA
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.2 ha0).ne'
  have hAt : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hA1 : A⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 ha1)
  set P : ℝ≥0∞ := ENNReal.ofReal (ψ x) with hP
  have hC0' : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC0.ne'
  have hX0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx0).ne'
  -- pointwise
  have hpt : ∀ ω, youngExt φ ((I.sup fun i => Y i ω) / E) ≤
      A⁻¹ * ((∑ i ∈ I, youngExt ψ (Y i ω / C)) / P + ENNReal.ofReal (φ c)) := by
    intro ω
    obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup I hne fun i => Y i ω
    rw [hsup, hEc]
    have hsplit : Y i₀ ω / ((C : ℝ≥0∞) * ENNReal.ofReal (a * x)) =
        A⁻¹ * (Y i₀ ω / C / ENNReal.ofReal x) := by
      rw [ENNReal.ofReal_mul ha0.le, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hC0') (Or.inl ENNReal.coe_ne_top),
        ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt)]
      ring
    rw [hsplit]
    refine (hφ.youngExt_mul_le hA1 _).trans ?_
    gcongr
    have hc1 : (1 : ℝ) ≤ I.card := by exact_mod_cast Finset.card_pos.2 hne
    refine (h.youngExt_div_le_add hφ hψ hx (by linarith) _).trans ?_
    gcongr
    exact Finset.single_le_sum (f := fun i => youngExt ψ (Y i ω / C)) (fun _ _ => zero_le) hi₀
  have hint : ∀ i ∈ I, ∫⁻ ω, youngExt ψ (Y i ω / C) ∂μ ≤ 1 := fun i hi =>
    hψ.lintegral_le_one_of_lt (lt_of_le_of_lt (Finset.le_sup (f := fun i => orliczNormENN ψ (Y i) μ)
      hi) hC)
  have hcardP : (I.card : ℝ≥0∞) / P ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, hP, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hm
  have hAeq : A = 1 + ENNReal.ofReal (φ c) := by
    rw [hA, ha, ENNReal.ofReal_add zero_le_one hφc, ENNReal.ofReal_one]
  calc ∫⁻ ω, youngExt φ ((I.sup fun i => Y i ω) / E) ∂μ
      ≤ ∫⁻ ω, A⁻¹ * ((∑ i ∈ I, youngExt ψ (Y i ω / C)) / P + ENNReal.ofReal (φ c)) ∂μ :=
        lintegral_mono hpt
    _ = A⁻¹ * ((∑ i ∈ I, ∫⁻ ω, youngExt ψ (Y i ω / C) ∂μ) / P + ENNReal.ofReal (φ c)) := by
        have hfm : ∀ i ∈ I, AEMeasurable (fun ω => youngExt ψ (Y i ω / C)) μ := fun i hi =>
          hψ.measurable_youngExt.comp_aemeasurable ((hY i hi).div_const _)
        have h1 : ∀ ω, A⁻¹ * ((∑ i ∈ I, youngExt ψ (Y i ω / C)) / P + ENNReal.ofReal (φ c)) =
            A⁻¹ * P⁻¹ * (∑ i ∈ I, youngExt ψ (Y i ω / C)) + A⁻¹ * ENNReal.ofReal (φ c) := by
          intro ω
          rw [div_eq_mul_inv]
          ring
        simp_rw [h1]
        have hPt : P⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hψx).ne'
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hA0) hPt),
          lintegral_finsetSum' I hfm, lintegral_const, measure_univ, mul_one, div_eq_mul_inv]
        ring
    _ ≤ A⁻¹ * ((∑ _i ∈ I, (1 : ℝ≥0∞)) / P + ENNReal.ofReal (φ c)) := by
        gcongr with i hi
        exact hint i hi
    _ ≤ A⁻¹ * (1 + ENNReal.ofReal (φ c)) := by
        gcongr
        simpa using hcardP
    _ = 1 := by rw [← hAeq, ENNReal.inv_mul_cancel hA0 hAt]

/-- **Problem 2.2.27** (p. 170), proved here (the book leaves it as an exercise, with the hint
"adapt the proof of Lemma 2.2.2"). Let `φ` and `ψ` be Young functions with
`φ(y / x) ≤ ψ(y) / ψ(x)` for every `y ≥ c x` and `x ≥ 1`. Then there is a constant `K`, depending
only on `φ`, `ψ` and `c`, such that `‖max_{i ≤ m} Yᵢ‖_φ ≤ K ψ⁻¹(m) max_i ‖Yᵢ‖_ψ` for any `m`
random variables under any probability measure.

Stated for a finite index set `I` of `[0, ∞]`-valued, a.e.-measurable variables (the book's
`|Xᵢ|`). The library's constant is `K = (1 + φ(c)) (1 + ψ(1))`. Proof: for `x ≥ 1` with
`ψ(x) ≥ m` and `C > max ‖Yᵢ‖_ψ`, `ChainingCompatible.youngExt_div_le_add` and convexity give
`E φ(max Yᵢ / ((1 + φ(c)) x C)) ≤ (m / ψ(x) + φ(c)) / (1 + φ(c)) ≤ 1`; then `x` is taken
`(1 + ψ(1))` times a number just above `ψ⁻¹(m)`, which is at least `1 / (1 + ψ(1))`. -/
theorem IsYoung.exists_finiteMax_chainingCompatible (hφ : IsYoung φ) (hψ : IsYoung ψ)
    {c : ℝ≥0} (hc : ChainingCompatible φ ψ c) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {ι : Type*} (I : Finset ι) (Y : ι → Ω → ℝ≥0∞), (∀ i ∈ I, AEMeasurable (Y i) μ) →
      orliczNormENN φ (fun ω => I.sup fun i => Y i ω) μ ≤
        K * youngInv ψ I.card * I.sup fun i => orliczNormENN ψ (Y i) μ := by
  have hψ1 : 0 ≤ ψ 1 := hψ.nonneg zero_le_one
  have hφc : 0 ≤ φ c := hφ.nonneg c.coe_nonneg
  set L : ℝ := ψ 1 + 1 with hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  set δ : ℝ := 1 / L with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hL0]; exact hL1
  have hψδ : ψ δ ≤ 1 := by
    have := hψ.le_mul_self hδ0.le hδ1 zero_le_one
    rw [mul_one] at this
    refine this.trans ?_
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_one hL0]
    linarith
  set a : ℝ := 1 + φ c with ha
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < a * L := mul_pos ha0 hL0
  set K : ℝ≥0 := (a * L).toNNReal with hK
  have hK' : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 hK0).ne'
  refine ⟨K, fun {Ω} _ μ _ {ι} I Y hY => ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sup_empty, bot_eq_zero]
    rw [hφ.orliczNormENN_zero]
    exact zero_le
  have hm1 : 1 ≤ I.card := Finset.card_pos.2 hne
  set v : ℝ≥0∞ := youngInv ψ I.card with hv
  have hvδ : ENNReal.ofReal δ ≤ v := by
    refine le_youngInv ?_
    rw [youngExt_coe, Real.coe_toNNReal _ hδ0.le]
    calc ENNReal.ofReal (ψ δ) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hψδ
      _ = 1 := ENNReal.ofReal_one
      _ ≤ I.card := by exact_mod_cast hm1
  have hv0 : v ≠ 0 := (lt_of_le_of_lt zero_le
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ0) hvδ)).ne'
  have hvtop : v ≠ ⊤ := (hψ.youngInv_lt_top (ENNReal.natCast_ne_top _)).ne
  have hgt : ∀ x : ℝ≥0, v < x → (I.card : ℝ) < ψ x := by
    intro x hx
    refine lt_of_not_ge fun h => ?_
    have : youngExt ψ x ≤ I.card := by
      rw [youngExt_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h
    exact absurd (le_youngInv this) (not_le.2 hx)
  -- the estimate for one `x > ψ⁻¹(m)` and one `C > max ‖Yᵢ‖_ψ`
  have hmain : ∀ x : ℝ≥0, v < x → ∀ C : ℝ≥0, (I.sup fun i => orliczNormENN ψ (Y i) μ) < C →
      orliczNormENN φ (fun ω => I.sup fun i => Y i ω) μ ≤ (K : ℝ≥0∞) * x * C := by
    intro x hx C hC
    have hδx : δ ≤ x := by
      have : ENNReal.ofReal δ < ENNReal.ofReal x := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact lt_of_le_of_lt hvδ hx
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ0.le).1 this).le
    have hx0 : (0 : ℝ) ≤ x := x.coe_nonneg
    have hLx : 1 ≤ L * x := by
      calc (1 : ℝ) = L * δ := by rw [hδ]; field_simp
        _ ≤ L * x := by gcongr
    have hψx := hgt x hx
    have hψLx : ψ x ≤ ψ (L * x) := hψ.mono hx0 (le_mul_of_one_le_left hx0 hL1)
    have hm' : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    refine (hc.orliczNormENN_finsetSup_le hφ hψ hLx (by linarith) I Y hY (by linarith)
      hC).trans (le_of_eq ?_)
    rw [show a * (L * x) = (a * L) * x by ring, ENNReal.ofReal_mul hK0.le,
      ENNReal.ofReal_coe_nnreal, mul_comm]
    rfl
  refine ENNReal.le_mul_of_forall_lt (Or.inl (mul_ne_zero hK' hv0))
    (Or.inl (ENNReal.mul_ne_top ENNReal.coe_ne_top hvtop)) fun A hA B hB => ?_
  by_cases hBt : B = ⊤
  · rw [hBt, ENNReal.mul_top (ne_of_gt (lt_of_le_of_lt zero_le hA))]
    exact le_top
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.top_mul (ne_of_gt (lt_of_le_of_lt zero_le hB))]
    exact le_top
  lift B to ℝ≥0 using hBt
  have hvA : v < A / K := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hK') (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact hA
  obtain ⟨x, hx1, hx2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hvA
  have hKx : (K : ℝ≥0∞) * x ≤ A := (ENNReal.mul_lt_of_lt_div' hx2).le
  calc orliczNormENN φ (fun ω => I.sup fun i => Y i ω) μ ≤ (K : ℝ≥0∞) * x * B :=
        hmain x hx1 B hB
    _ ≤ A * B := by gcongr

/-! ### Chains with variable end points -/

section Core

variable {T : Type*} [PseudoEMetricSpace T]

/-- The core of the proof of Theorem 2.2.14 for general `ψ` (pp. 155–156), for chains with
variable end points, as needed in the proof of Theorem 2.2.16 (p. 158), where the chains stop at
the level `j₀` instead of at the single point of `T₀`. For a finite set `F`, each `t ∈ F` is linked
by a chain `p t (k + 1) = t, …, p t 0` with links `p t j = π j (p t (j + 1))`, the point
`p t (j + 1)` lying in the finite set `Lev j`. With `Λ` a bound for the weighted chain lengths
`∑ⱼ C d(tⱼ₊₁, tⱼ) 4ʲ⁺¹` and `κ` a constant for the `φ`-norm of constants,
`‖max_{t ∈ F} |X_t − X_{p t 0}|‖_φ ≤ Λ + Ã + κ c Λ`, with
`Ã = ∑_{j ≤ k} ψ(4ʲ⁺¹)⁻¹ ∑_{u ∈ Lev j} C d(u, πⱼ u) 4ʲ⁺¹`.

This generalizes `orliczNormENN_iSup_chain_le` (the case of a common end point `p t 0 = t₀`),
which cannot be applied directly because its telescoping ends at one point; the proof repeats that
proof, with the telescoping sum ending at `p t 0`. -/
theorem orliczNormENN_iSup_chain_le_of_ends (hφ : IsYoung φ) (hψ : IsYoung ψ) {c : ℝ≥0}
    (hc : ChainingCompatible φ ψ c) {κ : ℝ≥0}
    (hκ : ∀ a : ℝ≥0∞, orliczNormENN φ (fun _ => a) μ ≤ κ * a)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hE : ∀ s t, ∫⁻ ω, youngExt ψ (‖X s ω - X t ω‖ₑ / (C * edist s t)) ∂μ ≤ 1)
    (π : ℕ → T → T) (p : T → ℕ → T) (k : ℕ) (F : Finset T) (Lev : ℕ → Finset T)
    (hpk : ∀ t ∈ F, p t (k + 1) = t)
    (hpl : ∀ t ∈ F, ∀ j ≤ k, p t j = π j (p t (j + 1)))
    (hpL : ∀ t ∈ F, ∀ j ≤ k, p t (j + 1) ∈ Lev j) {Λ : ℝ≥0∞}
    (hΛ : ∀ t ∈ F, ∑ j ∈ Finset.range (k + 1),
      C * edist (p t (j + 1)) (p t j) * 4 ^ (j + 1) ≤ Λ) :
    orliczNormENN φ (fun ω => ⨆ t ∈ F, ‖X t ω - X (p t 0) ω‖ₑ) μ ≤
      (Λ + ∑ j ∈ Finset.range (k + 1), (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
        ∑ u ∈ Lev j, C * edist u (π j u) * 4 ^ (j + 1)) + κ * (c * Λ) := by
  classical
  set Y : ℕ → T → Ω → ℝ≥0∞ := fun j u ω => ‖X u ω - X (π j u) ω‖ₑ with hYdef
  set m : ℕ → T → ℝ≥0∞ := fun j u => C * edist u (π j u) with hm
  set w : ℕ → T → ℝ≥0∞ := fun j u => m j u * 4 ^ (j + 1) with hw
  set Z : ℕ → T → Ω → ℝ≥0∞ := fun j u ω =>
    if (c : ℝ≥0∞) * w j u < Y j u ω then Y j u ω else 0 with hZ
  set ψi : ℕ → ℝ≥0∞ := fun j => (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ with hψi
  set At : ℝ≥0∞ := ∑ j ∈ Finset.range (k + 1), ψi j * ∑ u ∈ Lev j, w j u with hAt
  set B : ℝ≥0∞ := Λ + At with hB
  set V : Ω → ℝ≥0∞ := fun ω => ⨆ t ∈ F, ∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω
    with hV
  -- measurability
  have hYm : ∀ j u, AEMeasurable (Y j u) μ := fun j u => ((hX u).sub (hX _)).enorm
  have hZm : ∀ j u, AEMeasurable (Z j u) μ := by
    intro j u
    have : Measurable fun y : ℝ≥0∞ => if (c : ℝ≥0∞) * w j u < y then y else 0 :=
      Measurable.ite measurableSet_Ioi measurable_id measurable_const
    exact this.comp_aemeasurable (hYm j u)
  have hVm : AEMeasurable V μ :=
    aemeasurable_biSup_countable (D := (F : Set T)) F.countable_toSet fun t _ =>
      Finset.aemeasurable_fun_sum _ fun j _ => hZm _ _
  -- the weights along a chain
  have hwt : ∀ t ∈ F, ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) ≤ Λ := by
    intro t ht
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (hΛ t ht)
    have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
    simp only [hw, hm]
    rw [← hpl t ht j hjk]
  -- the pointwise decomposition
  have hdec : ∀ ω, (⨆ t ∈ F, ‖X t ω - X (p t 0) ω‖ₑ) ≤ V ω + (c : ℝ≥0∞) * Λ := by
    intro ω
    refine iSup₂_le fun t ht => ?_
    have htel : ∀ n ≤ k + 1, ‖X (p t n) ω - X (p t 0) ω‖ₑ ≤
        ∑ j ∈ Finset.range n, Y j (p t (j + 1)) ω := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ]
        have hlink : Y n (p t (n + 1)) ω = ‖X (p t (n + 1)) ω - X (p t n) ω‖ₑ := by
          simp only [hYdef]
          rw [← hpl t ht n (by omega)]
        calc ‖X (p t (n + 1)) ω - X (p t 0) ω‖ₑ
            ≤ ‖X (p t (n + 1)) ω - X (p t n) ω‖ₑ + ‖X (p t n) ω - X (p t 0) ω‖ₑ :=
              enorm_sub_le_add _ _ _
          _ ≤ Y n (p t (n + 1)) ω + ∑ j ∈ Finset.range n, Y j (p t (j + 1)) ω := by
              rw [hlink]; gcongr; exact ih (by omega)
          _ = _ := add_comm _ _
    have h1 := htel (k + 1) le_rfl
    rw [hpk t ht] at h1
    have hYZ : ∀ j u, Y j u ω ≤ Z j u ω + c * w j u := by
      intro j u
      simp only [hZ]
      split_ifs with h
      · exact le_self_add
      · exact (not_lt.1 h).trans le_add_self
    calc ‖X t ω - X (p t 0) ω‖ₑ ≤ ∑ j ∈ Finset.range (k + 1), Y j (p t (j + 1)) ω := h1
      _ ≤ ∑ j ∈ Finset.range (k + 1), (Z j (p t (j + 1)) ω + c * w j (p t (j + 1))) :=
          Finset.sum_le_sum fun j _ => hYZ _ _
      _ = ∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω +
            c * ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ V ω + c * Λ := by
          gcongr
          · exact le_iSup₂_of_le (f := fun t (_ : t ∈ F) =>
              ∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω) t ht le_rfl
          · exact hwt t ht
  -- the good event: links of length zero carry no increment
  have hgood : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range (k + 1), ∀ u ∈ Lev j, m j u = 0 → Y j u ω = 0 := by
    rw [eventually_all_finset]
    intro j _
    rw [eventually_all_finset]
    intro u _
    by_cases h0 : m j u = 0
    · have hE' := hE u (π j u)
      have h0' : (C : ℝ≥0∞) * edist u (π j u) = 0 := h0
      rw [h0'] at hE'
      have := hψ.ae_eq_zero_of_lintegral_div_zero (hYm j u) hE'
      filter_upwards [this] with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun ω h => absurd h h0
  -- the dominating variable
  set R : Ω → ℝ≥0∞ := fun ω => ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j,
    w j u / B * (ψi j * youngExt ψ (Y j u ω / m j u)) with hR
  have hRint : ∫⁻ ω, R ω ∂μ ≤ 1 := by
    have hfm : ∀ j u, AEMeasurable (fun ω => youngExt ψ (Y j u ω / m j u)) μ := fun j u =>
      hψ.measurable_youngExt.comp_aemeasurable ((hYm j u).div_const _)
    calc ∫⁻ ω, R ω ∂μ = ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j,
          w j u / B * (ψi j * ∫⁻ ω, youngExt ψ (Y j u ω / m j u) ∂μ) := by
          rw [lintegral_finsetSum' _ fun j _ =>
            Finset.aemeasurable_fun_sum _ fun u _ => ((hfm j u).const_mul _).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum' _ fun u _ => ((hfm j u).const_mul _).const_mul _]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [lintegral_const_mul'' _ ((hfm j u).const_mul _), lintegral_const_mul'' _ (hfm j u)]
      _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j, w j u / B * (ψi j * 1) := by
          gcongr with j _ u _
          exact hE u (π j u)
      _ = At / B := by
          rw [hAt, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [div_eq_mul_inv]
          ring
      _ ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  -- Jensen's inequality along each chain
  have hpt : ∀ᵐ ω ∂μ, youngExt φ (V ω / B) ≤ R ω := by
    filter_upwards [hgood] with ω hω
    by_cases hBt : B = ⊤
    · rw [hBt, ENNReal.div_top, hφ.youngExt_zero]
      exact zero_le
    have hVB : V ω / B = ⨆ t ∈ F, (∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω) / B := by
      simp only [hV, ENNReal.iSup_div]
    rw [hVB, hφ.youngExt_iSup]
    refine iSup_le fun t => ?_
    rw [hφ.youngExt_iSup]
    refine iSup_le fun ht => ?_
    have hwB : ∀ j ∈ Finset.range (k + 1), w j (p t (j + 1)) ≤ B := fun j hj =>
      (Finset.single_le_sum (f := fun j => w j (p t (j + 1))) (fun _ _ => zero_le) hj).trans
        ((hwt t ht).trans le_self_add)
    have hwtop : ∀ j ∈ Finset.range (k + 1), w j (p t (j + 1)) ≠ ⊤ := fun j hj =>
      ne_top_of_le_ne_top hBt (hwB j hj)
    have hsum1 : ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) / B ≤ 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (hwt t ht).trans le_self_add)
    have hrepr : (∑ j ∈ Finset.range (k + 1), Z j (p t (j + 1)) ω) / B =
        ∑ j ∈ Finset.range (k + 1),
          w j (p t (j + 1)) / B * (Z j (p t (j + 1)) ω / w j (p t (j + 1))) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hw0 : w j (p t (j + 1)) = 0
      · have hm0 : m j (p t (j + 1)) = 0 := by
          have : m j (p t (j + 1)) * 4 ^ (j + 1) = 0 := hw0
          simpa using this
        have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
        have hY0 := hω j hj _ (hpL t ht j hjk) hm0
        have hZ0 : Z j (p t (j + 1)) ω = 0 := by simp [hZ, hY0]
        rw [hZ0, hw0]
        simp
      · rw [div_eq_mul_inv (w j _), div_eq_mul_inv (Z j _ ω),
          show w j (p t (j + 1)) * B⁻¹ * (Z j (p t (j + 1)) ω * (w j (p t (j + 1)))⁻¹) =
            Z j (p t (j + 1)) ω * B⁻¹ * (w j (p t (j + 1)) * (w j (p t (j + 1)))⁻¹) by ring,
          ENNReal.mul_inv_cancel hw0 (hwtop j hj), mul_one]
    rw [hrepr]
    refine (hφ.youngExt_sum_le _ _ hsum1).trans ?_
    calc ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) / B *
          youngExt φ (Z j (p t (j + 1)) ω / w j (p t (j + 1)))
        ≤ ∑ j ∈ Finset.range (k + 1), w j (p t (j + 1)) / B *
          (ψi j * youngExt ψ (Y j (p t (j + 1)) ω / m j (p t (j + 1)))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          by_cases hw0 : w j (p t (j + 1)) = 0
          · simp [hw0]
          · gcongr
            have hm0 : m j (p t (j + 1)) ≠ 0 := fun h => hw0 (by simp [hw, h])
            have hmt : m j (p t (j + 1)) ≠ ⊤ := fun h => hwtop j hj (by simp [hw, h])
            exact hc.youngExt_le hψ hφ hm0 hmt enorm_ne_top j
      _ ≤ R ω := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
          exact Finset.single_le_sum
            (f := fun u => w j u / B * (ψi j * youngExt ψ (Y j u ω / m j u)))
            (fun _ _ => zero_le) (hpL t ht j hjk)
  -- conclusion
  have hVn : orliczNormENN φ V μ ≤ B :=
    hφ.orliczNormENN_le_of_lintegral hVm ((lintegral_mono_ae hpt).trans hRint)
  calc orliczNormENN φ (fun ω => ⨆ t ∈ F, ‖X t ω - X (p t 0) ω‖ₑ) μ
      ≤ orliczNormENN φ (fun ω => V ω + (c : ℝ≥0∞) * Λ) μ := hφ.orliczNormENN_mono hdec
    _ ≤ orliczNormENN φ V μ + orliczNormENN φ (fun _ => (c : ℝ≥0∞) * Λ) μ :=
        hφ.orliczNormENN_add_le hVm
    _ ≤ B + κ * (c * Λ) := add_le_add hVn (hκ _)

end Core

/-! ### The tail series and truncated chains -/

section Defs

variable {T : Type*} [PseudoEMetricSpace T]

/-- The tail `∑_{j ≥ j₀} d(t, Tⱼ) 4ʲ` of the first series in the bound of Theorem 2.2.16
(p. 158). -/
noncomputable def chainSumFrom (j₀ : ℕ) (S : ℕ → Set T) (t : T) : ℝ≥0∞ :=
  ∑' j, infEDist t (S (j₀ + j)) * 4 ^ (j₀ + j)

/-- The tail `∑_{j ≥ j₀} ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ` of the second series in the bound
of Theorem 2.2.16 (p. 158). -/
noncomputable def chainAvgFrom (ψ : ℝ → ℝ) (j₀ : ℕ) (S : ℕ → Set T) : ℝ≥0∞ :=
  ∑' j, (ENNReal.ofReal (ψ (4 ^ (j₀ + j + 1))))⁻¹ *
    ∑' u : S (j₀ + j + 1), infEDist (u : T) (S (j₀ + j)) * 4 ^ (j₀ + j)

theorem chainSumFrom_zero (S : ℕ → Set T) (t : T) : chainSumFrom 0 S t = chainSum S t := by
  simp [chainSumFrom, chainSum]

theorem chainAvgFrom_zero (S : ℕ → Set T) : chainAvgFrom ψ 0 S = chainAvg ψ S := by
  unfold chainAvgFrom chainAvg
  refine tsum_congr fun j => ?_
  rw [zero_add]

end Defs

/-- A sum over `range n` of a sequence vanishing below `j₀ ≤ n` starts at `j₀`. -/
theorem sum_range_eq_of_eq_zero {f : ℕ → ℝ≥0∞} {j₀ n : ℕ} (hn : j₀ ≤ n)
    (h0 : ∀ j < j₀, f j = 0) :
    ∑ j ∈ Finset.range n, f j = ∑ i ∈ Finset.range (n - j₀), f (j₀ + i) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive f (Nat.zero_le j₀) hn,
    Finset.sum_Ico_eq_sum_range f j₀ n,
    Finset.sum_eq_zero (fun j hj => h0 j (Finset.mem_Ico.1 hj).2), zero_add]

/-- If the projections below level `j₀` are the identity, chains of depth `k ≥ j₀` are constant
below `j₀`. -/
theorem chainPt_eq_of_le {T : Type*} {π : ℕ → T → T} {j₀ k : ℕ} (hk : j₀ ≤ k)
    (hid : ∀ j < j₀, ∀ u, π j u = u) (t : T) {j : ℕ} (hj : j ≤ j₀) :
    chainPt π k t j = chainPt π k t j₀ := by
  obtain ⟨n, rfl⟩ : ∃ n, j₀ = j + n := ⟨j₀ - j, by omega⟩
  clear hj
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := ih (j := j + 1) (by omega) (fun i hi => hid i (by omega))
    rw [chainPt_succ π t (by omega : j ≤ k), hid j (by omega), h,
      show j + 1 + n = j + (n + 1) by omega]

/-! ### Theorem 2.2.16 -/

section Modulus

variable {T : Type*} [PseudoEMetricSpace T]

/-- The library's projections for chains cut at level `j₀`: closest points `πⱼ u ∈ Tⱼ` for
`j ≥ j₀`, and the identity below `j₀`. -/
theorem exists_truncProj {S : ℕ → Set T} (hfin : ∀ j, (S j).Finite) (hne : ∀ j, (S j).Nonempty)
    (j₀ : ℕ) : ∃ π : ℕ → T → T, (∀ j < j₀, ∀ u, π j u = u) ∧ (∀ j, j₀ ≤ j → ∀ u, π j u ∈ S j) ∧
      (∀ j, j₀ ≤ j → ∀ u, edist u (π j u) = infEDist u (S j)) := by
  classical
  have hex : ∀ j u, ∃ y ∈ S j, infEDist u (S j) = edist u y := fun j u =>
    (hfin j).isCompact.exists_infEDist_eq_edist (hne j) u
  choose π₀ hπS hπd using hex
  refine ⟨fun j => if j < j₀ then id else π₀ j, fun j hj u => by simp [hj],
    fun j hj u => ?_, fun j hj u => ?_⟩
  · simp only [not_lt.2 hj, ↓reduceIte]
    exact hπS j u
  · simp only [not_lt.2 hj, ↓reduceIte]
    exact (hπd j u).symm

/-- The chain hypotheses of `orliczNormENN_iSup_chain_le_of_ends` for the chains of depth
`k ≥ j₀` cut at level `j₀`: the end points lie in `T_{j₀}`, the links lie in `T_{j₀}` (below
`j₀`, where they have length zero), `Tⱼ₊₁` (`j₀ ≤ j < k`) and `F` (`j = k`), and the weighted
chain lengths are at most `10 C sup_t ∑_{j ≥ j₀} d(t, Tⱼ) 4ʲ`. -/
theorem truncChain_hyps {S : ℕ → Set T} (hfin : ∀ j, (S j).Finite) {j₀ k : ℕ} (hjk : j₀ ≤ k)
    {π : ℕ → T → T} (hπid : ∀ j < j₀, ∀ u, π j u = u) (hπS : ∀ j, j₀ ≤ j → ∀ u, π j u ∈ S j)
    (hπd : ∀ j, j₀ ≤ j → ∀ u, edist u (π j u) = infEDist u (S j)) (C : ℝ≥0) (F : Finset T) :
    (∀ t, chainPt π k t 0 ∈ S j₀) ∧
    (∀ t ∈ F, ∀ j ≤ k, chainPt π k t (j + 1) ∈
      (if j < j₀ then (hfin j₀).toFinset else if j < k then (hfin (j + 1)).toFinset else F)) ∧
    (∀ t ∈ F, ∑ j ∈ Finset.range (k + 1),
      C * edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1) ≤
        C * (10 * ⨆ t, chainSumFrom j₀ S t)) := by
  classical
  set S' : ℕ → Set T := fun j => if j < j₀ then univ else S j with hS'
  have hS'hi : ∀ j, j₀ ≤ j → S' j = S j := fun j hj => by simp [hS', not_lt.2 hj]
  have hS'lo : ∀ j < j₀, ∀ u, infEDist u (S' j) = 0 := fun j hj u => by
    simp only [hS', hj, ↓reduceIte]
    exact infEDist_zero_of_mem (mem_univ u)
  have hπ : ∀ j u, edist u (π j u) = infEDist u (S' j) := by
    intro j u
    by_cases hj : j < j₀
    · rw [hπid j hj, edist_self, hS'lo j hj]
    · rw [hS'hi j (not_lt.1 hj)]
      exact hπd j (not_lt.1 hj) u
  have hmemj : ∀ t j, j₀ ≤ j → j ≤ k → chainPt π k t j ∈ S j := by
    intro t j h1 h2
    rw [chainPt_succ π t h2]
    exact hπS j h1 _
  refine ⟨fun t => ?_, fun t ht j hj => ?_, fun t _ => ?_⟩
  · rw [chainPt_eq_of_le hjk hπid t (Nat.zero_le _)]
    exact hmemj t j₀ le_rfl hjk
  · by_cases h1 : j < j₀
    · simp only [h1, ↓reduceIte]
      rw [chainPt_eq_of_le hjk hπid t (by omega : j + 1 ≤ j₀)]
      exact (hfin j₀).mem_toFinset.2 (hmemj t j₀ le_rfl hjk)
    · rcases lt_or_eq_of_le hj with hjk' | rfl
      · simp only [h1, hjk', ↓reduceIte]
        exact (hfin (j + 1)).mem_toFinset.2 (hmemj t (j + 1) (by omega) (by omega))
      · simp only [h1, lt_irrefl, ↓reduceIte]
        rw [chainPt_top]
        exact ht
  · have hsum : ∑ j ∈ Finset.range (k + 1), infEDist t (S' j) * 4 ^ j ≤ chainSumFrom j₀ S t := by
      rw [sum_range_eq_of_eq_zero (f := fun j => infEDist t (S' j) * 4 ^ j) (j₀ := j₀)
        (n := k + 1) (by omega) fun j hj => by simp only [hS'lo j hj, zero_mul]]
      unfold chainSumFrom
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (ENNReal.sum_le_tsum _)
      rw [hS'hi _ (Nat.le_add_right _ _)]
    calc ∑ j ∈ Finset.range (k + 1),
          C * edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1)
        = C * ∑ j ∈ Finset.range (k + 1),
            edist (chainPt π k t (j + 1)) (chainPt π k t j) * 4 ^ (j + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ C * (10 * ∑ j ∈ Finset.range (k + 1), infEDist t (S' j) * 4 ^ j) := by
          gcongr
          exact sum_edist_chainPt_le hπ k t
      _ ≤ C * (10 * ⨆ t, chainSumFrom j₀ S t) := by
          gcongr
          exact hsum.trans (le_iSup (fun t => chainSumFrom j₀ S t) t)

/-- The last step of the proof of Theorem 2.2.16 (p. 159). Let `b` map the finite set `F` into a
finite set `A` (the end points `t_{j₀}` of the chains, in `T_{j₀}`). Selecting, for each pair of
end points, one pair `(s, t)` with `d(s, t) < δ`,
`max_{d(s,t) < δ} |X_s − X_t| ≤ 4 max_{t ∈ F} |X_t − X_{b t}| + max_{selected} |X_s − X_t|`,
and the last maximum, of at most `|A|²` variables of `ψ`-norm at most `C δ`, is bounded by the
finite-maximum inequality `hK₂` (Problem 2.2.27, or Lemma 2.2.2 when `φ = ψ`). Applying the
book's inequality `|X_{t_{j₀}} − X_{s_{j₀}}| ≤ |X_{t_{k+1}} − X_{s_{k+1}}| + |(X_{t_{k+1}} −
X_{t_{j₀}}) − (X_{s_{k+1}} − X_{s_{j₀}})|` to both the pair and its selected representative gives
the library's factor `4`; the book states only `≲`. -/
theorem orliczNormENN_iSup_lt_sub_le_of_ends (hφ : IsYoung φ) {K₂ : ℝ≥0}
    (hK₂ : ∀ (I : Finset (T × T)) (Y : T × T → Ω → ℝ≥0∞), (∀ i ∈ I, AEMeasurable (Y i) μ) →
      orliczNormENN φ (fun ω => I.sup fun i => Y i ω) μ ≤
        K₂ * youngInv ψ I.card * I.sup fun i => orliczNormENN ψ (Y i) μ)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hinc : ∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    (F : Finset T) (δ : ℝ≥0∞) (b : T → T) (A : Finset T) (hbA : ∀ t ∈ F, b t ∈ A) :
    orliczNormENN φ (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
      4 * orliczNormENN φ (fun ω => ⨆ t ∈ F, ‖X t ω - X (b t) ω‖ₑ) μ +
        K₂ * youngInv ψ ((A.card : ℝ≥0∞) ^ 2) * (C * δ) := by
  classical
  set W : Ω → ℝ≥0∞ := fun ω => ⨆ t ∈ F, ‖X t ω - X (b t) ω‖ₑ with hW
  set G₀ : Finset (T × T) := (F ×ˢ F).filter fun q => edist q.1 q.2 < δ with hG₀
  set key : T × T → T × T := fun q => (b q.1, b q.2) with hkey
  set P : Finset (T × T) := G₀.image key with hP
  set rep : T × T → T × T := fun q' =>
    if h : ∃ q ∈ G₀, key q = q' then h.choose else q' with hrep
  have hrep' : ∀ q' ∈ P, rep q' ∈ G₀ ∧ key (rep q') = q' := by
    intro q' hq'
    have h : ∃ q ∈ G₀, key q = q' := Finset.mem_image.1 hq'
    have he : rep q' = h.choose := by
      simp only [hrep]
      split_ifs
      rfl
    rw [he]
    exact h.choose_spec
  set M : Ω → ℝ≥0∞ := fun ω => P.sup fun q' => ‖X (rep q').1 ω - X (rep q').2 ω‖ₑ with hM
  have hMb : orliczNormENN φ M μ ≤ K₂ * youngInv ψ ((A.card : ℝ≥0∞) ^ 2) * (C * δ) := by
    refine (hK₂ P (fun q' ω => ‖X (rep q').1 ω - X (rep q').2 ω‖ₑ)
      (fun q' _ => ((hX _).sub (hX _)).enorm)).trans ?_
    refine mul_le_mul' (mul_le_mul' le_rfl (youngInv_mono ψ ?_)) ?_
    · have hsub : P ⊆ A ×ˢ A := by
        intro q' hq'
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
        have hqF := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
        exact Finset.mem_product.2 ⟨hbA _ hqF.1, hbA _ hqF.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product] at hcard
      rw [sq]
      exact_mod_cast hcard
    · refine Finset.sup_le fun q' hq' => ?_
      have hlt : edist (rep q').1 (rep q').2 < δ :=
        (Finset.mem_filter.1 (hrep' q' hq').1).2
      exact (hinc _ _).trans (by gcongr)
  have hdec : ∀ ω, (⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤
      ((4 : ℝ≥0) : ℝ≥0∞) * W ω + M ω := by
    intro ω
    have hWle : ∀ u ∈ F, ‖X u ω - X (b u) ω‖ₑ ≤ W ω := fun u hu =>
      le_iSup₂_of_le (f := fun t (_ : t ∈ F) => ‖X t ω - X (b t) ω‖ₑ) u hu le_rfl
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => iSup_le fun hst => ?_
    have hq : (s, t) ∈ G₀ := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, ht⟩, hst⟩
    have hq' : key (s, t) ∈ P := Finset.mem_image_of_mem key hq
    obtain ⟨hrG, hrk⟩ := hrep' _ hq'
    set r := rep (key (s, t)) with hr
    have hr1 : b r.1 = b s := congrArg Prod.fst hrk
    have hr2 : b r.2 = b t := congrArg Prod.snd hrk
    have hrF := Finset.mem_product.1 (Finset.mem_filter.1 hrG).1
    have hMle : ‖X r.1 ω - X r.2 ω‖ₑ ≤ M ω :=
      Finset.le_sup (f := fun q' => ‖X (rep q').1 ω - X (rep q').2 ω‖ₑ) hq'
    have hmid : ‖X (b s) ω - X (b t) ω‖ₑ ≤ W ω + (M ω + W ω) := by
      rw [← hr1, ← hr2]
      calc ‖X (b r.1) ω - X (b r.2) ω‖ₑ
          ≤ ‖X (b r.1) ω - X r.1 ω‖ₑ + ‖X r.1 ω - X (b r.2) ω‖ₑ := enorm_sub_le_add _ _ _
        _ ≤ ‖X (b r.1) ω - X r.1 ω‖ₑ + (‖X r.1 ω - X r.2 ω‖ₑ + ‖X r.2 ω - X (b r.2) ω‖ₑ) := by
            gcongr
            exact enorm_sub_le_add _ _ _
        _ ≤ W ω + (M ω + W ω) := by
            gcongr
            · rw [enorm_sub_comm']
              exact hWle _ hrF.1
            · exact hWle _ hrF.2
    calc ‖X s ω - X t ω‖ₑ ≤ ‖X s ω - X (b s) ω‖ₑ + ‖X (b s) ω - X t ω‖ₑ :=
          enorm_sub_le_add _ _ _
      _ ≤ ‖X s ω - X (b s) ω‖ₑ + (‖X (b s) ω - X (b t) ω‖ₑ + ‖X (b t) ω - X t ω‖ₑ) := by
          gcongr
          exact enorm_sub_le_add _ _ _
      _ ≤ W ω + ((W ω + (M ω + W ω)) + W ω) := by
          gcongr
          · exact hWle s hs
          · rw [enorm_sub_comm']
            exact hWle t ht
      _ = ((4 : ℝ≥0) : ℝ≥0∞) * W ω + M ω := by push_cast; ring
  have hWm : AEMeasurable W μ :=
    aemeasurable_biSup_countable (D := (F : Set T)) F.countable_toSet fun t _ =>
      ((hX t).sub (hX _)).enorm
  calc orliczNormENN φ (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ
      ≤ orliczNormENN φ (fun ω => ((4 : ℝ≥0) : ℝ≥0∞) * W ω + M ω) μ :=
        hφ.orliczNormENN_mono hdec
    _ ≤ orliczNormENN φ (fun ω => ((4 : ℝ≥0) : ℝ≥0∞) * W ω) μ + orliczNormENN φ M μ :=
        hφ.orliczNormENN_add_le (hWm.const_mul _)
    _ ≤ 4 * orliczNormENN φ W μ + K₂ * youngInv ψ ((A.card : ℝ≥0∞) ^ 2) * (C * δ) :=
        add_le_add ((hφ.orliczNormENN_const_mul_le 4).trans (by norm_num)) hMb

omit [PseudoEMetricSpace T] in
/-- `ψ⁻¹(|S|²)` computed from the `Finset` of a finite set. -/
theorem youngInv_toFinset_card_sq {S : Set T} (hS : S.Finite) :
    youngInv ψ ((hS.toFinset.card : ℝ≥0∞) ^ 2) = youngInv ψ (S.encard ^ 2) := by
  rw [hS.encard_eq_coe_toFinset_card]
  simp

/-- **Theorem 2.2.16** (general `ψ`) for a finite set `F` of indices, with explicit constants:
`‖max_{s,t ∈ F, d(s,t) < δ} |X_s − X_t|‖_φ`
`≤ 4 (10 C Γ + 4 C G + 10 κ c C Γ) + K₂ ψ⁻¹(|T_{j₀}|²) C δ`, where
`Γ = sup_t ∑_{j ≥ j₀} d(t, Tⱼ) 4ʲ`, `G = ∑_{j ≥ j₀} ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ`, `κ` bounds
the `φ`-norm of constants, and `K₂` is a constant of Problem 2.2.27.

The proof is the book's (pp. 158–159). The chains of Theorem 2.2.14 are cut at level `j₀`
(the projections below `j₀` are replaced by the identity), `max_t |X_t − X_{t_{j₀}}|` is bounded
by `orliczNormENN_iSup_chain_le_of_ends`, and the pairs of end points are handled by
`orliczNormENN_iSup_lt_sub_le_of_ends`. As in `orliczNormENN_iSup_sub_le_finset`, the book's
reduction to `T = Tₖ₊₁` is replaced by chains of depth `k` ending in `F`, and `k → ∞`. -/
theorem orliczNormENN_iSup_lt_sub_le_finset (hφ : IsYoung φ) (hψ : IsYoung ψ) {c : ℝ≥0}
    (hc : ChainingCompatible φ ψ c) {κ : ℝ≥0}
    (hκ : ∀ a : ℝ≥0∞, orliczNormENN φ (fun _ => a) μ ≤ κ * a) {K₂ : ℝ≥0}
    (hK₂ : ∀ (I : Finset (T × T)) (Y : T × T → Ω → ℝ≥0∞), (∀ i ∈ I, AEMeasurable (Y i) μ) →
      orliczNormENN φ (fun ω => I.sup fun i => Y i ω) μ ≤
        K₂ * youngInv ψ I.card * I.sup fun i => orliczNormENN ψ (Y i) μ)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hinc : ∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    {S : ℕ → Set T} (hS : IsAdmissibleSeq ψ S) (hne : ∀ j, (S j).Nonempty) (j₀ : ℕ)
    (F : Finset T) (δ : ℝ≥0∞) :
    orliczNormENN φ (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
      4 * (C * (10 * ⨆ t, chainSumFrom j₀ S t) + 4 * C * chainAvgFrom ψ j₀ S +
        κ * (c * (C * (10 * ⨆ t, chainSumFrom j₀ S t)))) +
      K₂ * youngInv ψ ((S j₀).encard ^ 2) * (C * δ) := by
  classical
  set Γ : ℝ≥0∞ := ⨆ t, chainSumFrom j₀ S t with hΓ
  set G : ℝ≥0∞ := chainAvgFrom ψ j₀ S with hG
  set Q : ℝ≥0∞ := C * (10 * Γ) + 4 * C * G + κ * (c * (C * (10 * Γ))) with hQ
  set R : ℝ≥0∞ := K₂ * youngInv ψ ((S j₀).encard ^ 2) * (C * δ) with hR
  set L : Ω → ℝ≥0∞ := fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ
    with hL
  have hfin := hS.finite
  have hE := hψ.lintegral_youngExt_sub_le_one hX hinc
  obtain ⟨π, hπid, hπS, hπd⟩ := exists_truncProj hfin hne j₀
  have hterm : ∀ j, j₀ ≤ j → ∀ A : Finset T,
      ∑ u ∈ A, (C : ℝ≥0∞) * edist u (π j u) * 4 ^ (j + 1) =
        4 * C * ∑ u ∈ A, infEDist u (S j) * 4 ^ j := by
    intro j hj A
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hπd j hj, pow_succ]
    ring
  set ε : ℕ → ℝ≥0∞ := fun k =>
    (ENNReal.ofReal (ψ (4 ^ (k + 1))))⁻¹ * ∑ u ∈ F, infEDist u (S k) * 4 ^ k with hε
  -- the bound at depth `k ≥ j₀`
  have hk : ∀ k, j₀ ≤ k → orliczNormENN φ L μ ≤ 4 * (Q + 4 * C * ε k) + R := by
    intro k hjk
    obtain ⟨hbS, hLev0, hΛ⟩ := truncChain_hyps hfin hjk hπid hπS hπd C F
    set Lev : ℕ → Finset T := fun j =>
      if j < j₀ then (hfin j₀).toFinset else if j < k then (hfin (j + 1)).toFinset else F
      with hLev
    have hcore := orliczNormENN_iSup_chain_le_of_ends hφ hψ hc hκ X hX C hE π
      (fun t => chainPt π k t) k F Lev (fun t _ => chainPt_top π k t)
      (fun t _ j hj => chainPt_succ π t hj) hLev0 hΛ
    -- the second series at depth `k`
    have hAt : ∑ j ∈ Finset.range (k + 1), (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
        ∑ u ∈ Lev j, C * edist u (π j u) * 4 ^ (j + 1) ≤ 4 * C * G + 4 * C * ε k := by
      rw [Finset.sum_range_succ]
      refine add_le_add ?_ (le_of_eq ?_)
      · have hz : ∀ j < j₀, (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
            ∑ u ∈ Lev j, (C : ℝ≥0∞) * edist u (π j u) * 4 ^ (j + 1) = 0 := by
          intro j hj
          simp [hπid j hj]
        rw [sum_range_eq_of_eq_zero hjk hz]
        calc ∑ i ∈ Finset.range (k - j₀), (ENNReal.ofReal (ψ (4 ^ (j₀ + i + 1))))⁻¹ *
              ∑ u ∈ Lev (j₀ + i), (C : ℝ≥0∞) * edist u (π (j₀ + i) u) * 4 ^ (j₀ + i + 1)
            = 4 * C * ∑ i ∈ Finset.range (k - j₀), (ENNReal.ofReal (ψ (4 ^ (j₀ + i + 1))))⁻¹ *
                ∑ u ∈ (hfin (j₀ + i + 1)).toFinset, infEDist u (S (j₀ + i)) * 4 ^ (j₀ + i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : j₀ + i < k := by have := Finset.mem_range.1 hi; omega
              have hi0 : ¬ (j₀ + i < j₀) := by omega
              simp only [hLev, hi0, hi', ↓reduceIte]
              rw [hterm _ (Nat.le_add_right _ _)]
              ring
          _ ≤ 4 * C * G := by
              gcongr
              rw [hG]
              unfold chainAvgFrom
              refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (k - j₀)))
              gcongr with i _
              exact sum_toFinset_le_tsum_subtype (hfin (j₀ + i + 1)) _
      · have hk0 : ¬ (k < j₀) := by omega
        simp only [hLev, hk0, lt_irrefl, ↓reduceIte, hε]
        rw [hterm k hjk]
        ring
    have hWb : orliczNormENN φ (fun ω => ⨆ t ∈ F, ‖X t ω - X (chainPt π k t 0) ω‖ₑ) μ ≤
        Q + 4 * C * ε k := by
      refine hcore.trans ?_
      calc C * (10 * Γ) + ∑ j ∈ Finset.range (k + 1), (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
            ∑ u ∈ Lev j, C * edist u (π j u) * 4 ^ (j + 1) + κ * (c * (C * (10 * Γ)))
          ≤ C * (10 * Γ) + (4 * C * G + 4 * C * ε k) + κ * (c * (C * (10 * Γ))) := by gcongr
        _ = Q + 4 * C * ε k := by rw [hQ]; ring
    have hpair := orliczNormENN_iSup_lt_sub_le_of_ends hφ hK₂ X hX C hinc F δ
      (fun t => chainPt π k t 0) (hfin j₀).toFinset
      (fun t _ => (hfin j₀).mem_toFinset.2 (hbS t))
    rw [youngInv_toFinset_card_sq (hfin j₀)] at hpair
    exact hpair.trans (add_le_add (by gcongr) le_rfl)
  -- let the depth tend to infinity
  rcases eq_or_ne (C : ℝ≥0∞) 0 with hC0 | hC0
  · have := hk j₀ le_rfl
    rwa [hC0, mul_zero, zero_mul, add_zero] at this
  by_cases hΓt : Γ = ⊤
  · have : Q = ⊤ := by
      rw [hQ, hΓt]
      simp [ENNReal.mul_top, hC0]
    rw [this]
    simp
  have hlim0 : ∀ u, Tendsto (fun k => infEDist u (S k) * 4 ^ k) atTop (𝓝 0) := by
    intro u
    have h1 : Tendsto (fun j => infEDist u (S (j₀ + j)) * 4 ^ (j₀ + j)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top
        (ne_top_of_le_ne_top hΓt (le_iSup (fun t => chainSumFrom j₀ S t) u))
    exact (tendsto_add_atTop_iff_nat j₀).1 (h1.congr fun n => by rw [add_comm j₀ n])
  have hsum0 : Tendsto (fun k => ∑ u ∈ F, infEDist u (S k) * 4 ^ k) atTop (𝓝 0) := by
    have := tendsto_finsetSum F fun u _ => hlim0 u
    simpa using this
  have hev : ∀ᶠ k in atTop, (ENNReal.ofReal (ψ (4 ^ (k + 1))))⁻¹ ≤ 1 := by
    have h4 : Tendsto (fun k : ℕ => (4 : ℝ) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
        (tendsto_add_atTop_nat 1)
    filter_upwards [(hψ.tendsto_atTop.comp h4).eventually_ge_atTop 1] with k hk
    rw [ENNReal.inv_le_one]
    exact ENNReal.one_le_ofReal.2 hk
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev] with k hk
    simp only [hε]
    calc (ENNReal.ofReal (ψ (4 ^ (k + 1))))⁻¹ * ∑ u ∈ F, infEDist u (S k) * 4 ^ k
        ≤ 1 * ∑ u ∈ F, infEDist u (S k) * 4 ^ k := by gcongr
      _ = _ := one_mul _
  have hlim : Tendsto (fun k => 4 * (Q + 4 * C * ε k) + R) atTop
      (𝓝 (4 * (Q + 4 * C * 0) + R)) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hε0
      (Or.inr (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top))))
      (Or.inr (by norm_num))).add tendsto_const_nhds
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨j₀, hk⟩)

/-- From finite to countable index sets by monotone convergence, for the modulus: a bound for
`‖max_{s,t ∈ F, d(s,t) < δ} |X_s − X_t|‖_φ` uniform in finite `F ⊆ T` holds for the supremum
over a countable `D ⊆ T`. -/
theorem IsYoung.orliczNormENN_iSup_lt_sub_le_countable (hφ : IsYoung φ)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) {δ : ℝ≥0∞} {B : ℝ≥0∞}
    (hB : ∀ F : Finset T, orliczNormENN φ
      (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤ B)
    {D : Set T} (hD : D.Countable) :
    orliczNormENN φ (fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
      B := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp [hφ.orliczNormENN_zero]
  obtain ⟨f, rfl⟩ := hD.exists_eq_range hDne
  set F : ℕ → Finset T := fun n => (Finset.range n).image f with hF
  set G : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ s ∈ F n, ⨆ t ∈ F n, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ with hG
  have hFmono : Monotone F := fun m n h => Finset.image_subset_image (Finset.range_mono h)
  have hGmono : ∀ ω, Monotone fun n => G n ω := fun ω m n h =>
    iSup₂_mono' fun s hs => ⟨s, hFmono h hs, iSup₂_mono' fun t ht => ⟨t, hFmono h ht, le_rfl⟩⟩
  have hGm : ∀ n, AEMeasurable (G n) μ := fun n =>
    aemeasurable_biSup_countable (D := (F n : Set T)) (F n).countable_toSet fun s _ =>
      aemeasurable_biSup_countable (D := (F n : Set T)) (F n).countable_toSet fun t _ =>
        aemeasurable_iSup_prop ((hX s).sub (hX t)).enorm
  have hle : ∀ ω, (⨆ s ∈ range f, ⨆ t ∈ range f, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ)
      ≤ ⨆ n, G n ω := by
    intro ω
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => iSup_le fun hst => ?_
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨j, rfl⟩ := ht
    refine le_iSup_of_le (max i j + 1) ?_
    have hi : f i ∈ F (max i j + 1) := Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
    have hj : f j ∈ F (max i j + 1) := Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
    exact le_iSup₂_of_le (f i) hi (le_iSup₂_of_le (f j) hj (le_iSup_of_le hst le_rfl))
  calc orliczNormENN φ
        (fun ω => ⨆ s ∈ range f, ⨆ t ∈ range f, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ
      ≤ orliczNormENN φ (fun ω => ⨆ n, G n ω) μ := hφ.orliczNormENN_mono hle
    _ ≤ ⨆ n, orliczNormENN φ (G n) μ := hφ.orliczNormENN_iSup_le hGm hGmono
    _ ≤ B := iSup_le fun n => hB (F n)

/-- **Theorem 2.2.16** (maximal inequality for the modulus, p. 158), general form. Let `φ` and
`ψ` be Young functions with `φ(y / x) ≤ ψ(y) / ψ(x)` for every `y ≥ c x` and `x ≥ 1`. There is a
constant `K`, depending only on `φ`, `ψ` and `c`, such that for every separable process
`{X_t : t ∈ T}` on a semimetric space with `‖X_s − X_t‖_ψ ≤ C d(s, t)`, every sequence
`T₀, T₁, …` of nonempty subsets of `T` with `|T₀| = 1` and `|Tⱼ| ≤ ψ(4ʲ)` for `j ≥ 1`, every
`j₀ ≥ 0` and every `δ`,
`‖sup_{d(s,t) < δ} |X_s − X_t|‖_φ ≤ K C (sup_t ∑_{j ≥ j₀} d(t, Tⱼ) 4ʲ`
`+ ∑_{j ≥ j₀} ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ + δ ψ⁻¹(|T_{j₀}|²))`.

Separability is as in Theorem 2.2.4 (footnote on p. 147), for the given `δ`: the supremum of the
increments over pairs at distance `< δ` is almost surely the supremum over a countable set `D`.
The book's constant depends on `φ, ψ, c` and `C`; here `C` enters as a factor. The book assumes
`δ > 0`, which is not needed. The exponential special case (the second series omitted for
`ψ = ψ_p`) is `exists_genericChaining_modulus_psiExp`. The last step of the book's proof uses
Problem 2.2.27, proved here as `IsYoung.exists_finiteMax_chainingCompatible`. -/
theorem IsYoung.exists_genericChaining_modulus (hφ : IsYoung φ) (hψ : IsYoung ψ) {c : ℝ≥0}
    (hc : ChainingCompatible φ ψ c) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable → ∀ δ : ℝ≥0∞,
      ((fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ S : ℕ → Set T, IsAdmissibleSeq ψ S → (∀ j, (S j).Nonempty) → ∀ j₀ : ℕ,
      orliczNormENN φ (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * ((⨆ t, chainSumFrom j₀ S t) + chainAvgFrom ψ j₀ S +
          δ * youngInv ψ ((S j₀).encard ^ 2)) := by
  obtain ⟨κ, hκ⟩ := hφ.exists_orliczNormENN_const_le
  obtain ⟨K₂, hK₂⟩ := hφ.exists_finiteMax_chainingCompatible hψ hc
  refine ⟨40 + 40 * c * κ + K₂,
    fun {Ω} _ μ _ {T} _ X hX C hinc D hD δ hsep S hS hne j₀ => ?_⟩
  refine (hφ.orliczNormENN_mono_ae hsep).trans ?_
  refine (hφ.orliczNormENN_iSup_lt_sub_le_countable X hX (fun F =>
    orliczNormENN_iSup_lt_sub_le_finset hφ hψ hc (hκ μ) (fun I Y hY => hK₂ μ I Y hY) X hX C
      hinc hS hne j₀ F δ) hD).trans ?_
  set Γ := ⨆ t, chainSumFrom j₀ S t
  set G := chainAvgFrom ψ j₀ S
  set V := youngInv ψ ((S j₀).encard ^ 2)
  push_cast
  calc 4 * (C * (10 * Γ) + 4 * C * G + κ * (c * (C * (10 * Γ)))) + K₂ * V * (C * δ)
      = C * ((40 + 40 * c * κ) * Γ + 16 * G + K₂ * (δ * V)) := by ring
    _ ≤ C * ((40 + 40 * c * κ + K₂) * Γ + (40 + 40 * c * κ + K₂) * G +
          (40 + 40 * c * κ + K₂) * (δ * V)) := by
        have h1 : (40 + 40 * c * κ : ℝ≥0∞) ≤ 40 + 40 * c * κ + K₂ := le_self_add
        have h2 : (16 : ℝ≥0∞) ≤ 40 + 40 * c * κ + K₂ := le_add_right (le_add_right (by norm_num))
        have h3 : (K₂ : ℝ≥0∞) ≤ 40 + 40 * c * κ + K₂ := le_add_self
        exact mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' h1 le_rfl)
          (mul_le_mul' h2 le_rfl)) (mul_le_mul' h3 le_rfl))
    _ = _ := by ring

/-! ### Theorem 2.2.16, exponential case -/

/-- The union bound of the exponential case of Theorem 2.2.14 (p. 155) for chains with variable
end points: `P(max_{t ∈ F} |X_t − X_{p t 0}| > x Λ)` is at most the sum over the links
`u ∈ Lev j` of `P(|Xᵤ − X_{πⱼ u}| > C d(u, πⱼ u) x 4ʲ⁺¹)`. -/
theorem measure_iSup_chain_gt_le_of_ends (X : T → Ω → ℝ) (C : ℝ≥0)
    (π : ℕ → T → T) (p : T → ℕ → T) (k : ℕ) (F : Finset T) (Lev : ℕ → Finset T)
    (hpk : ∀ t ∈ F, p t (k + 1) = t) (hpl : ∀ t ∈ F, ∀ j ≤ k, p t j = π j (p t (j + 1)))
    (hpL : ∀ t ∈ F, ∀ j ≤ k, p t (j + 1) ∈ Lev j) {Λ : ℝ≥0∞}
    (hΛ : ∀ t ∈ F, ∑ j ∈ Finset.range (k + 1),
      C * edist (p t (j + 1)) (p t j) * 4 ^ (j + 1) ≤ Λ) {x : ℝ} (hx : 0 < x) :
    μ {ω | ENNReal.ofReal x * Λ < ⨆ t ∈ F, ‖X t ω - X (p t 0) ω‖ₑ} ≤
      ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j, μ {ω | (C : ℝ≥0∞) * edist u (π j u) *
        ENNReal.ofReal (x * 4 ^ (j + 1)) < ‖X u ω - X (π j u) ω‖ₑ} := by
  classical
  set Ev : ℕ → T → Set Ω := fun j u => {ω | (C : ℝ≥0∞) * edist u (π j u) *
    ENNReal.ofReal (x * 4 ^ (j + 1)) < ‖X u ω - X (π j u) ω‖ₑ} with hEv
  have hsub : {ω | ENNReal.ofReal x * Λ < ⨆ t ∈ F, ‖X t ω - X (p t 0) ω‖ₑ} ⊆
      ⋃ j ∈ Finset.range (k + 1), ⋃ u ∈ Lev j, Ev j u := by
    intro ω hω
    by_contra hno
    simp only [mem_iUnion, not_exists] at hno
    simp only [mem_ofPred_eq] at hω
    refine (not_lt.2 ?_) hω
    refine iSup₂_le fun t ht => ?_
    have htel := enorm_sub_le_sum_chain X π (p t) k (hpl t ht) ω
    rw [hpk t ht] at htel
    refine htel.trans ?_
    calc ∑ j ∈ Finset.range (k + 1), ‖X (p t (j + 1)) ω - X (π j (p t (j + 1))) ω‖ₑ
        ≤ ∑ j ∈ Finset.range (k + 1),
            ENNReal.ofReal x * (C * edist (p t (j + 1)) (p t j) * 4 ^ (j + 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
          have h1 := hno j hj (p t (j + 1)) (hpL t ht j hjk)
          simp only [hEv, mem_ofPred_eq, not_lt] at h1
          rw [hpl t ht j hjk]
          refine h1.trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul hx.le, ← four_pow_eq_ofReal]
          ring
      _ = ENNReal.ofReal x *
            ∑ j ∈ Finset.range (k + 1), C * edist (p t (j + 1)) (p t j) * 4 ^ (j + 1) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal x * Λ := by gcongr; exact hΛ t ht
  calc μ {ω | ENNReal.ofReal x * Λ < ⨆ t ∈ F, ‖X t ω - X (p t 0) ω‖ₑ}
      ≤ μ (⋃ j ∈ Finset.range (k + 1), ⋃ u ∈ Lev j, Ev j u) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range (k + 1), μ (⋃ u ∈ Lev j, Ev j u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ u ∈ Lev j, μ (Ev j u) :=
        Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _

/-- From a tail bound to the `ψ_p`-norm (the last part of the exponential case of the proof of
Theorem 2.2.14, p. 156, via Lemma 2.2.1): if `P(W > x r) ≤ 3 e^{-x^p}` for every `r ≥ Λ` and every
`x > 0` with `x^p ≥ 2`, then `‖W‖_{ψ_p} ≤ 9 Λ`. (The library's constants: the book uses `2` in
place of `3`.) -/
theorem orliczNormENN_psiExp_le_of_tail_three [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p)
    {W : Ω → ℝ≥0∞} (hWm : AEMeasurable W μ) (hWt : ∀ ω, W ω ≠ ⊤) {Λ : ℝ≥0∞}
    (htail : ∀ r : ℝ≥0∞, Λ ≤ r → ∀ x : ℝ, 0 < x → 2 ≤ x ^ p →
      μ {ω | ENNReal.ofReal x * r < W ω} ≤ ENNReal.ofReal (3 * Real.exp (-(x ^ p)))) :
    orliczNormENN (psiExp p) W μ ≤ 9 * Λ := by
  have hψ := isYoung_psiExp hp
  refine ENNReal_le_of_forall_coe_gt fun r' hr' => ?_
  set r : ℝ≥0 := r' / 9 with hr
  have hΛr : Λ < r := by
    rw [hr, ENNReal.coe_div (by norm_num), ENNReal.lt_div_iff_mul_lt (by norm_num)
      (by norm_num), mul_comm]
    exact_mod_cast hr'
  have hr0 : (r : ℝ≥0∞) ≠ 0 := (lt_of_le_of_lt zero_le hΛr).ne'
  set Z : Ω → ℝ := fun ω => (W ω / r).toReal with hZ
  have hZm : AEMeasurable Z μ := (hWm.div_const _).ennreal_toReal
  have hZtail : ∀ x : ℝ, 0 < x → μ {ω | x < |Z ω|} ≤
      ENNReal.ofReal (Real.exp 2 * Real.exp (-1 * x ^ p)) := by
    intro x hx
    have hsub : {ω | x < |Z ω|} ⊆ {ω | ENNReal.ofReal x * r < W ω} := by
      intro ω hω
      simp only [mem_ofPred_eq, hZ, abs_of_nonneg ENNReal.toReal_nonneg] at hω ⊢
      have h1 : ENNReal.ofReal x < W ω / r :=
        (ENNReal.ofReal_lt_iff_lt_toReal hx.le (ENNReal.div_ne_top (hWt ω) hr0)).2 hω
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl hr0) (Or.inl ENNReal.coe_ne_top)).1 h1
    refine (measure_mono hsub).trans ?_
    by_cases hxp : 2 ≤ x ^ p
    · refine (htail r hΛr.le x hx hxp).trans (ENNReal.ofReal_le_ofReal ?_)
      have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [neg_one_mul]
      gcongr
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
  have hZn := orliczNorm_psiExp_le_of_tail hp (Real.exp_pos 2).le one_pos hZm hZtail
  have hWZ : ∀ ω, W ω = r * ‖Z ω‖ₑ := by
    intro ω
    rw [hZ, Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top (hWt ω) hr0),
      ENNReal.mul_div_cancel hr0 ENNReal.coe_ne_top]
  calc orliczNormENN (psiExp p) W μ = orliczNormENN (psiExp p) (fun ω => r * ‖Z ω‖ₑ) μ := by
        congr 1
        exact funext hWZ
    _ ≤ r * orliczNorm (psiExp p) Z μ := hψ.orliczNormENN_const_mul_le r
    _ ≤ r * 9 := by
        gcongr
        refine hZn.trans ?_
        rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num]
        exact ENNReal.ofReal_le_ofReal (one_add_exp_two_rpow_le hp)
    _ = r' := by
        rw [hr, ENNReal.coe_div (by norm_num)]
        exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

/-- For `n` points and depth `k` large enough (depending on `n` and `j₀` only), the last link of the
chains costs at most `e^{-x^p}` in the union bound: `n / ψ_p(x 4ᵏ⁺¹) ≤ e^{-x^p}` for every
`x > 0` with `x^p ≥ 2`. This replaces the limit `k → ∞` of the general case. -/
theorem exists_card_div_psiExp_le {p : ℝ} (hp : 1 ≤ p) (n j₀ : ℕ) :
    ∃ k, j₀ ≤ k ∧ ∀ x : ℝ, 0 < x → 2 ≤ x ^ p →
      (n : ℝ≥0∞) * (ENNReal.ofReal (psiExp p (x * 4 ^ (k + 1))))⁻¹ ≤
        ENNReal.ofReal (Real.exp (-(x ^ p))) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((n : ℝ) + 2) (by norm_num : (1 : ℝ) < 4)
  refine ⟨max j₀ m, le_max_left _ _, fun x hx hxp => ?_⟩
  set q : ℝ := (4 : ℝ) ^ (max j₀ m + 1) with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hqn : (n : ℝ) + 2 ≤ q :=
    hm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  set a : ℝ := q ^ p with ha
  have hqa : q ≤ a := Real.self_le_rpow_of_one_le hq1 hp
  set y : ℝ := x ^ p with hy
  have hxq : (x * q) ^ p = y * a := Real.mul_rpow hx.le (by linarith)
  have hy0 : 0 < Real.exp y := Real.exp_pos y
  have hy1 : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
  -- `n e^y + 1 ≤ e^{y a}`
  have hkey : (n : ℝ) * Real.exp y + 1 ≤ Real.exp (y * a) := by
    have h1 : Real.exp (y * a) = Real.exp y * Real.exp (y * (a - 1)) := by
      rw [← Real.exp_add]
      ring_nf
    have h2 : y * (a - 1) + 1 ≤ Real.exp (y * (a - 1)) := Real.add_one_le_exp _
    have h3 : 2 * ((n : ℝ) + 1) ≤ y * (a - 1) := by nlinarith
    rw [h1]
    nlinarith
  have hD : 0 < psiExp p (x * q) := by
    rw [psiExp, hxq, sub_pos, Real.one_lt_exp_iff]
    exact mul_pos (by linarith) (by linarith)
  rw [← ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hD]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hD, psiExp, hxq, Real.exp_neg]
  rw [inv_mul_eq_div, le_div_iff₀ hy0]
  nlinarith

/-- **Theorem 2.2.16**, exponential case, for a finite set `F` of indices: for `ψ = ψ_p`,
`p ≥ 1`, and `K₂` a constant of Lemma 2.2.2 for `ψ_p`,
`‖max_{s,t ∈ F, d(s,t) < δ} |X_s − X_t|‖_{ψ_p} ≤ 4 · 9 · 10 C Γ + K₂ ψ_p⁻¹(|T_{j₀}|²) C δ`,
with `Γ = sup_t ∑_{j ≥ j₀} d(t, Tⱼ) 4ʲ`.

The chains are cut at level `j₀` as in the general case, and the bound for
`max_t |X_t − X_{t_{j₀}}|` is the union bound of the exponential case of Theorem 2.2.14 at one
depth `k` chosen by `exists_card_div_psiExp_le` (the chains, and hence their end points, depend
on `k`, so the limit `k → ∞` of `orliczNormENN_iSup_sub_le_finset_psiExp` is not available). -/
theorem orliczNormENN_iSup_lt_sub_le_finset_psiExp [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 1 ≤ p) {K₂ : ℝ≥0} (hK₂ : FiniteMaxBound (psiExp p) K₂ μ)
    (X : T → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) μ) (C : ℝ≥0)
    (hinc : ∀ s t, orliczNorm (psiExp p) (fun ω => X s ω - X t ω) μ ≤ C * edist s t)
    {S : ℕ → Set T} (hS : IsAdmissibleSeq (psiExp p) S) (hne : ∀ j, (S j).Nonempty) (j₀ : ℕ)
    (F : Finset T) (δ : ℝ≥0∞) :
    orliczNormENN (psiExp p)
        (fun ω => ⨆ s ∈ F, ⨆ t ∈ F, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) μ ≤
      4 * (9 * (C * (10 * ⨆ t, chainSumFrom j₀ S t))) +
        K₂ * youngInv (psiExp p) ((S j₀).encard ^ 2) * (C * δ) := by
  classical
  have hψ := isYoung_psiExp hp
  have hfin := hS.finite
  have hE := hψ.lintegral_youngExt_sub_le_one hX hinc
  set Λ : ℝ≥0∞ := C * (10 * ⨆ t, chainSumFrom j₀ S t) with hΛdef
  obtain ⟨π, hπid, hπS, hπd⟩ := exists_truncProj hfin hne j₀
  obtain ⟨k, hjk, hkF⟩ := exists_card_div_psiExp_le hp F.card j₀
  obtain ⟨hbS, hLev0, hΛ⟩ := truncChain_hyps hfin hjk hπid hπS hπd C F
  set Lev : ℕ → Finset T := fun j =>
    if j < j₀ then (hfin j₀).toFinset else if j < k then (hfin (j + 1)).toFinset else F
    with hLev
  set W : Ω → ℝ≥0∞ := fun ω => ⨆ t ∈ F, ‖X t ω - X (chainPt π k t 0) ω‖ₑ with hW
  have hWm : AEMeasurable W μ :=
    aemeasurable_biSup_countable (D := (F : Set T)) F.countable_toSet fun t _ =>
      ((hX t).sub (hX _)).enorm
  have hWt : ∀ ω, W ω ≠ ⊤ := by
    intro ω
    refine ne_top_of_le_ne_top (b := ∑ t ∈ F, ‖X t ω - X (chainPt π k t 0) ω‖ₑ)
      (ENNReal.sum_ne_top.2 fun t _ => enorm_ne_top) (iSup₂_le fun t ht => ?_)
    exact Finset.single_le_sum (f := fun t => ‖X t ω - X (chainPt π k t 0) ω‖ₑ)
      (fun _ _ => zero_le) ht
  -- one link
  have hlink : ∀ x : ℝ, 0 < x → ∀ j u, μ {ω | (C : ℝ≥0∞) * edist u (π j u) *
      ENNReal.ofReal (x * 4 ^ (j + 1)) < ‖X u ω - X (π j u) ω‖ₑ} ≤
        if j < j₀ then 0 else (ENNReal.ofReal (psiExp p (x * 4 ^ (j + 1))))⁻¹ := by
    intro x hx j u
    split_ifs with hj
    · rw [hπid j hj u]
      simp
    · exact hψ.measure_mul_lt_le ((hX u).sub (hX _)).enorm (hE u (π j u)) (by positivity)
  -- the tail bound
  have htail : ∀ r : ℝ≥0∞, Λ ≤ r → ∀ x : ℝ, 0 < x → 2 ≤ x ^ p →
      μ {ω | ENNReal.ofReal x * r < W ω} ≤ ENNReal.ofReal (3 * Real.exp (-(x ^ p))) := by
    intro r hr x hx hxp
    refine (measure_iSup_chain_gt_le_of_ends X C π (fun t => chainPt π k t) k F Lev
      (fun t _ => chainPt_top π k t) (fun t _ j hj => chainPt_succ π t hj) hLev0
      (fun t ht => (hΛ t ht).trans hr) hx).trans ?_
    rw [Finset.sum_range_succ]
    have hsplit : ENNReal.ofReal (3 * Real.exp (-(x ^ p))) =
        ENNReal.ofReal (2 * Real.exp (-(x ^ p))) + ENNReal.ofReal (Real.exp (-(x ^ p))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    rw [hsplit]
    refine add_le_add ?_ ?_
    · calc ∑ j ∈ Finset.range k, ∑ u ∈ Lev j, μ {ω | (C : ℝ≥0∞) * edist u (π j u) *
            ENNReal.ofReal (x * 4 ^ (j + 1)) < ‖X u ω - X (π j u) ω‖ₑ}
          ≤ ∑ j ∈ Finset.range k, ENNReal.ofReal
              (psiExp p (4 ^ (j + 1)) / psiExp p (x * 4 ^ (j + 1))) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjk' : j < k := Finset.mem_range.1 hj
            refine (Finset.sum_le_sum fun u _ => hlink x hx j u).trans ?_
            split_ifs with h0
            · simp
            · simp only [hLev, h0, hjk', ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
              have hpos : 0 < psiExp p (x * 4 ^ (j + 1)) := by
                rw [psiExp, sub_pos, Real.one_lt_exp_iff]
                exact Real.rpow_pos_of_pos (by positivity) _
              rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
              gcongr
              have hc := hS.2 (j + 1) (by omega)
              rw [(hfin (j + 1)).encard_eq_coe_toFinset_card] at hc
              exact_mod_cast hc
        _ = ENNReal.ofReal (∑ j ∈ Finset.range k,
              psiExp p (4 ^ (j + 1)) / psiExp p (x * 4 ^ (j + 1))) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg
              (psiExp_nonneg (by positivity)) (psiExp_nonneg (by positivity))]
        _ ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ p))) :=
            ENNReal.ofReal_le_ofReal (sum_psiExp_div_psiExp_le hp hx.le hxp k)
    · have hk0 : ¬ (k < j₀) := by omega
      refine (Finset.sum_le_sum fun u _ => hlink x hx k u).trans ?_
      simp only [hLev, hk0, lt_irrefl, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      exact hkF x hx hxp
  have hWn : orliczNormENN (psiExp p) W μ ≤ 9 * Λ :=
    orliczNormENN_psiExp_le_of_tail_three hp hWm hWt htail
  have hpair := orliczNormENN_iSup_lt_sub_le_of_ends hψ (fun I Y hY => hK₂.le_indexed I Y hY)
    X hX C hinc F δ (fun t => chainPt π k t 0) (hfin j₀).toFinset
    (fun t _ => (hfin j₀).mem_toFinset.2 (hbS t))
  rw [youngInv_toFinset_card_sq (hfin j₀)] at hpair
  exact hpair.trans (add_le_add (by gcongr) le_rfl)

/-- **Theorem 2.2.16** (p. 158), exponential case. For `ψ = ψ_p`, `p ≥ 1`, there is a constant
`K`, depending only on `p`, such that for every separable process `{X_t : t ∈ T}` with
`‖X_s − X_t‖_{ψ_p} ≤ C d(s, t)`, every sequence `T₀, T₁, …` of nonempty subsets of `T` with
`|T₀| = 1` and `|Tⱼ| ≤ ψ_p(4ʲ)` for `j ≥ 1`, every `j₀ ≥ 0` and every `δ`,
`‖sup_{d(s,t) < δ} |X_s − X_t|‖_{ψ_p} ≤ K C (sup_t ∑_{j ≥ j₀} d(t, Tⱼ) 4ʲ + δ ψ_p⁻¹(|T_{j₀}|²))`:
the second series of the general bound is omitted. The book states this case for the `φ`-norm
of any `φ` compatible with `ψ_p`; the `φ = ψ_p` form here implies it through `‖·‖_φ ≲ ‖·‖_ψ`
(not formalized). Separability is as in
`IsYoung.exists_genericChaining_modulus`. The library's constant is `360 + K₀`, with `K₀` the
constant of Lemma 2.2.2 for `ψ_p` (which the book's "extension of Lemma 2.2.2" reduces to when
`φ = ψ`). -/
theorem exists_genericChaining_modulus_psiExp {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm (psiExp p) (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable → ∀ δ : ℝ≥0∞,
      ((fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ S : ℕ → Set T, IsAdmissibleSeq (psiExp p) S → (∀ j, (S j).Nonempty) → ∀ j₀ : ℕ,
      orliczNormENN (psiExp p) (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ)
        μ ≤ K * C * ((⨆ t, chainSumFrom j₀ S t) +
          δ * youngInv (psiExp p) ((S j₀).encard ^ 2)) := by
  have hψ := isYoung_psiExp hp
  obtain ⟨K₀, hK₀⟩ := hψ.exists_finiteMaxBound (growthCondition_psiExp hp)
  refine ⟨360 + K₀, fun {Ω} _ μ _ {T} _ X hX C hinc D hD δ hsep S hS hne j₀ => ?_⟩
  refine (hψ.orliczNormENN_mono_ae hsep).trans ?_
  refine (hψ.orliczNormENN_iSup_lt_sub_le_countable X hX (fun F =>
    orliczNormENN_iSup_lt_sub_le_finset_psiExp hp (hK₀ μ) X hX C hinc hS hne j₀ F δ)
      hD).trans ?_
  set Γ := ⨆ t, chainSumFrom j₀ S t
  set V := youngInv (psiExp p) ((S j₀).encard ^ 2)
  push_cast
  calc 4 * (9 * (C * (10 * Γ))) + K₀ * V * (C * δ) = C * (360 * Γ + K₀ * (δ * V)) := by ring
    _ ≤ C * ((360 + K₀) * Γ + (360 + K₀) * (δ * V)) := by
        have h1 : (360 : ℝ≥0∞) ≤ 360 + K₀ := le_self_add
        have h2 : (K₀ : ℝ≥0∞) ≤ 360 + K₀ := le_add_self
        exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' h1 le_rfl) (mul_le_mul' h2 le_rfl))
    _ = _ := by ring

end Modulus

end EmpiricalProcess
