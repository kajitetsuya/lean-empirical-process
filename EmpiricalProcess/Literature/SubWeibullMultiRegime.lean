/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullMaximal

/-!
# Multiple-regime GBO norms and the expected maximum

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

## Section A.1 (p. 1428): tail behaviours with several regimes

For `α = (α₁, …, α_k)` and `L = (L₁, …, L_k)` with `αⱼ > 0`, `Lⱼ ≥ 0`, the paper defines the
function `Ψ_{α,L}` through its inverse
`Ψ_{α,L}⁻¹(t) = ∑ⱼ Lⱼ (log (1 + t)) ^ (1 / αⱼ)`, and the companion `φ_{α,L}` through
`φ_{α,L}⁻¹(t) = maxⱼ Lⱼ (log (1 + t)) ^ (1 / αⱼ)`; the extended GBO norm is the Orlicz
functional of `Ψ_{α,L}` (Definition 2.1). It states
`‖X‖_{Ψ_{α,L}} ≤ ‖X‖_{φ_{α,L}} ≤ k ‖X‖_{Ψ_{α,L}}` and that the GBO norm `‖·‖_{Ψ_{α,L}}` of
Definition 2.3 is the case `k = 2`.

Here, for a scale function `h` (`h(u) = Ψ⁻¹(e^u - 1)`), `Ψ_h(x) = exp (G_h(x)) - 1` with
`G_h(x) = sup {u ≥ 0 : h(u) ≤ x}` (`psiOfScale`); `psiMultiGBO α L` and `phiMultiGBO α L` are the
cases `h(u) = ∑ⱼ Lⱼ u ^ (1 / αⱼ)` and `h(u) = maxⱼ Lⱼ u ^ (1 / αⱼ)`.

* `psiMultiGBO_two`: the GBO function `Ψ_{α,L}` is `psiMultiGBO` with exponents `(2, α)` and
  weights `(1, L)`.
* `orliczNorm_psiMultiGBO_le_phi`, `orliczNorm_phiMultiGBO_le_card_mul`: the two comparisons,
  when some `Lⱼ > 0`.
* `meas_ge_le_of_orliczNorm_psiMultiGBO_lt`: the tail bound of Proposition A.3 for the extended
  norm, `P(|X| ≥ η ∑ⱼ Lⱼ t ^ (1 / αⱼ)) ≤ 2 e^{-t}` for `η > ‖X‖_{Ψ_{α,L}}`.

The paper also asserts that all properties of Appendix A hold for the extended norm, with proofs
omitted; apart from the tail bound, those are not formalized here.

## Remark A.1 (p. 1428): the expected maximum

* `lintegral_iSup_abs_le_of_orliczNorm_psiGBO_le`: for `N ≥ 2` variables with
  `‖X_j‖_{Ψ_{α,L}} ≤ Δ`, `E maxⱼ |X_j| ≤ C_α Δ (√(log N) + L (log N) ^ (1 / α))` with the explicit
  `C_α = gboExpectedMaxConst α`.

## Implementation notes

* The paper writes that the GBO norm corresponds to `α = (1/2, α)` and `L = (1, L)`. Since the
  exponent of `log (1 + t)` in the `j`-th term is `1 / αⱼ`, the term `√(log (1 + t))` needs
  `α₁ = 2`: the correspondence is `α = (2, α)`, as in `psiMultiGBO_two`.
* Remark A.1 is false for `N = 1`: the right side vanishes (`log 1 = 0`) while
  `E|X₁|` need not. The statement here assumes `N ≥ 2` (as `log N ≥ log 2` is what absorbs the
  constants).
* The comparisons need some `Lⱼ > 0` (otherwise `Ψ⁻¹ ≡ 0` and the supremum defining `G_h` is
  over an unbounded set).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

/-! ### Orlicz functions from scale functions -/

section Scale

/-- `G_h(x) = sup {u ≥ 0 : h(u) ≤ x}`, the generalized inverse of the scale function `h`
(`0` when the set is empty or unbounded). -/
noncomputable def scaleInvLog (h : ℝ → ℝ) (x : ℝ) : ℝ := sSup {u : ℝ | 0 ≤ u ∧ h u ≤ x}

/-- `Ψ_h(x) = exp (G_h(x)) - 1`, the Orlicz function whose inverse is `t ↦ h(log (1 + t))`. -/
noncomputable def psiOfScale (h : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (scaleInvLog h x) - 1

variable {h h₁ h₂ : ℝ → ℝ}

theorem scaleInvLog_nonneg (h : ℝ → ℝ) (x : ℝ) : 0 ≤ scaleInvLog h x :=
  Real.sSup_nonneg fun _ hu => hu.1

theorem psiOfScale_nonneg (h : ℝ → ℝ) (x : ℝ) : 0 ≤ psiOfScale h x := by
  unfold psiOfScale
  linarith [Real.one_le_exp (scaleInvLog_nonneg h x)]

/-- Comparison of generalized inverses: if `h₁(u) ≤ x` implies `h₂(u) ≤ y` for `u ≥ 0`, then
`G_{h₁}(x) ≤ G_{h₂}(y)`, provided the set defining `G_{h₂}(y)` is bounded above. -/
theorem scaleInvLog_le_of_imp {x y : ℝ} (hbdd : BddAbove {u : ℝ | 0 ≤ u ∧ h₂ u ≤ y})
    (himp : ∀ u, 0 ≤ u → h₁ u ≤ x → h₂ u ≤ y) : scaleInvLog h₁ x ≤ scaleInvLog h₂ y := by
  rcases Set.eq_empty_or_nonempty {u : ℝ | 0 ≤ u ∧ h₁ u ≤ x} with he | hne
  · unfold scaleInvLog
    rw [he, Real.sSup_empty]
    exact scaleInvLog_nonneg h₂ y
  · exact csSup_le_csSup hbdd hne fun u hu => ⟨hu.1, himp u hu.1 hu.2⟩

theorem le_scaleInvLog {u x : ℝ} (hbdd : BddAbove {u : ℝ | 0 ≤ u ∧ h u ≤ x}) (hu : 0 ≤ u)
    (hux : h u ≤ x) : u ≤ scaleInvLog h x :=
  le_csSup hbdd ⟨hu, hux⟩

/-- If `h(u) ≥ c u ^ (1 / β)` on `[0, ∞)` with `c, β > 0`, the sets defining `G_h` are bounded. -/
theorem bddAbove_scaleInvLogSet {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hh : ∀ u, 0 ≤ u → c * u ^ (1 / β) ≤ h u) (x : ℝ) :
    BddAbove {u : ℝ | 0 ≤ u ∧ h u ≤ x} := by
  refine ⟨(max (x / c) 0) ^ β, fun u ⟨hu, hux⟩ => ?_⟩
  have h1 : u ^ (1 / β) ≤ max (x / c) 0 := by
    refine le_max_of_le_left ?_
    rw [le_div_iff₀ hc, mul_comm]
    exact (hh u hu).trans hux
  calc u = (u ^ (1 / β)) ^ β := by
        rw [← Real.rpow_mul hu, one_div_mul_cancel hβ.ne', Real.rpow_one]
    _ ≤ (max (x / c) 0) ^ β := Real.rpow_le_rpow (by positivity) h1 hβ.le

theorem monotone_psiOfScale (hbdd : ∀ x, BddAbove {u : ℝ | 0 ≤ u ∧ h u ≤ x}) :
    Monotone (psiOfScale h) := fun x y hxy => by
  unfold psiOfScale
  gcongr
  exact scaleInvLog_le_of_imp (hbdd y) fun _ _ hux => hux.trans hxy

theorem monotone_youngExt_psiOfScale (hbdd : ∀ x, BddAbove {u : ℝ | 0 ≤ u ∧ h u ≤ x}) :
    Monotone (youngExt (psiOfScale h)) := by
  intro y z hyz
  by_cases hz : z = ⊤
  · simp [hz]
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top hz hyz
  rw [youngExt_of_ne_top _ hy, youngExt_of_ne_top _ hz]
  exact ENNReal.ofReal_le_ofReal (monotone_psiOfScale hbdd (ENNReal.toReal_mono hz hyz))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Every constant above `‖X‖_{Ψ_h}` is admissible. -/
theorem lintegral_psiOfScale_le_one (hbdd : ∀ x, BddAbove {u : ℝ | 0 ≤ u ∧ h u ≤ x})
    {C : ℝ≥0} (hC : orliczNorm (psiOfScale h) X μ < C) :
    ∫⁻ ω, ENNReal.ofReal (psiOfScale h (|X ω| / C)) ∂μ ≤ 1 := by
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
  simp only [orliczNorm, orliczNormENN, iInf_lt_iff] at hC
  obtain ⟨C', hC'0, hC'1, hlt⟩ := hC
  refine le_trans (lintegral_mono fun ω => ?_) hC'1
  rw [← youngExt_enorm_div _ _ hC0]
  exact monotone_youngExt_psiOfScale hbdd (ENNReal.div_le_div_left (by exact_mod_cast hlt.le) _)

/-- The tail bound of **Proposition A.3** (p. 1427) for a general scale function, with an
admissible constant `η > ‖X‖_{Ψ_h}`: `P(|X| ≥ η h(t)) ≤ 2 e^{-t}` for `t ≥ 0`. -/
theorem meas_ge_le_of_orliczNorm_psiOfScale_lt [IsProbabilityMeasure μ]
    (hbdd : ∀ x, BddAbove {u : ℝ | 0 ≤ u ∧ h u ≤ x}) (hX : AEMeasurable X μ) {η : ℝ}
    (hη : orliczNorm (psiOfScale h) X μ < ENNReal.ofReal η) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | η * h t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hη)
  have hadm := lintegral_psiOfScale_le_one hbdd (C := η.toNNReal) hη
  simp only [Real.coe_toNNReal _ hη0.le] at hadm
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (psiOfScale h (|X ω| / η))
  have hf : AEMeasurable f μ :=
    (ENNReal.measurable_ofReal.comp (monotone_psiOfScale hbdd).measurable).comp_aemeasurable
      (by fun_prop)
  have hsub : {ω | η * h t ≤ |X ω|} ⊆ {ω | ENNReal.ofReal (Real.exp t) ≤ f ω + 1} := by
    intro ω hω
    have hω' : h t ≤ |X ω| / η := by
      rw [le_div_iff₀ hη0, mul_comm]
      exact hω
    have h1 := le_scaleInvLog (hbdd _) ht hω'
    change ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (psiOfScale h (|X ω| / η)) + 1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiOfScale_nonneg _ _) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold psiOfScale
    linarith [Real.exp_le_exp.2 h1]
  have hexp : ENNReal.ofReal (Real.exp t) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos t)).ne'
  have hmarkov : μ {ω | ENNReal.ofReal (Real.exp t) ≤ f ω + 1} * ENNReal.ofReal (Real.exp t) ≤
      2 := by
    rw [mul_comm]
    calc ENNReal.ofReal (Real.exp t) * μ {ω | ENNReal.ofReal (Real.exp t) ≤ f ω + 1}
        ≤ ∫⁻ ω, (f ω + 1) ∂μ := mul_meas_ge_le_lintegral₀ (hf.add aemeasurable_const) _
      _ = ∫⁻ ω, f ω ∂μ + 1 := by
          rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  calc μ {ω | η * h t ≤ |X ω|}
      ≤ μ {ω | ENNReal.ofReal (Real.exp t) ≤ f ω + 1} := measure_mono hsub
    _ ≤ 2 / ENNReal.ofReal (Real.exp t) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hexp) (Or.inl ENNReal.ofReal_ne_top)).2 hmarkov
    _ = ENNReal.ofReal (2 * Real.exp (-t)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos t),
          ENNReal.ofReal_ofNat]

end Scale

/-! ### Section A.1: several regimes -/

section MultiRegime

variable {k : ℕ}

/-- The multiple-regime scale `h(u) = ∑ⱼ Lⱼ u ^ (1 / αⱼ)`, so that
`Ψ_{α,L}⁻¹(t) = h(log (1 + t))` (Section A.1, p. 1428). -/
noncomputable def multiGBOScale (α L : Fin k → ℝ) (u : ℝ) : ℝ := ∑ j, L j * u ^ (1 / α j)

/-- The companion scale `h(u) = maxⱼ Lⱼ u ^ (1 / αⱼ)` of `φ_{α,L}` (Section A.1, p. 1428). -/
noncomputable def multiGBOMaxScale (α L : Fin k → ℝ) (u : ℝ) : ℝ := ⨆ j, L j * u ^ (1 / α j)

/-- The extended GBO function `Ψ_{α,L}` of Section A.1 (p. 1428). -/
noncomputable def psiMultiGBO (α L : Fin k → ℝ) : ℝ → ℝ := psiOfScale (multiGBOScale α L)

/-- The function `φ_{α,L}` of Section A.1 (p. 1428). -/
noncomputable def phiMultiGBO (α L : Fin k → ℝ) : ℝ → ℝ := psiOfScale (multiGBOMaxScale α L)

/-- The GBO function of Definition 2.3 is the two-regime function with exponents `(2, α)` and
weights `(1, L)` (the paper writes `(1/2, α)`; see the module notes). -/
theorem psiMultiGBO_two (α L : ℝ) : psiMultiGBO ![2, α] ![1, L] = psiGBO α L := by
  have hs : multiGBOScale ![2, α] ![1, L] = gboScale α L := by
    funext u
    simp [multiGBOScale, gboScale, Fin.sum_univ_two, Real.sqrt_eq_rpow]
  funext x
  rw [psiMultiGBO, psiOfScale, scaleInvLog, hs, psiGBO, gboLog]

variable {α L : Fin k → ℝ}

theorem multiGBOMaxScale_le_multiGBOScale (hL : ∀ j, 0 ≤ L j) {j₀ : Fin k} {u : ℝ}
    (hu : 0 ≤ u) : multiGBOMaxScale α L u ≤ multiGBOScale α L u := by
  have : Nonempty (Fin k) := ⟨j₀⟩
  exact ciSup_le fun j => Finset.single_le_sum (f := fun j => L j * u ^ (1 / α j))
    (fun i _ => mul_nonneg (hL i) (Real.rpow_nonneg hu _)) (Finset.mem_univ j)

theorem multiGBOScale_le_card_mul (u : ℝ) :
    multiGBOScale α L u ≤ k * multiGBOMaxScale α L u := by
  unfold multiGBOScale multiGBOMaxScale
  calc ∑ j, L j * u ^ (1 / α j) ≤ ∑ _j : Fin k, ⨆ i, L i * u ^ (1 / α i) :=
        Finset.sum_le_sum fun j _ =>
          le_ciSup (f := fun i => L i * u ^ (1 / α i)) (Finite.bddAbove_range _) j
    _ = _ := by simp

theorem le_multiGBOMaxScale (j : Fin k) (u : ℝ) :
    L j * u ^ (1 / α j) ≤ multiGBOMaxScale α L u :=
  le_ciSup (f := fun i => L i * u ^ (1 / α i)) (Finite.bddAbove_range _) j

theorem bddAbove_multiGBOMaxScaleSet (hα : ∀ j, 0 < α j) {j₀ : Fin k} (hj₀ : 0 < L j₀)
    (x : ℝ) : BddAbove {u : ℝ | 0 ≤ u ∧ multiGBOMaxScale α L u ≤ x} :=
  bddAbove_scaleInvLogSet hj₀ (hα j₀) (fun u _ => le_multiGBOMaxScale j₀ u) x

theorem bddAbove_multiGBOScaleSet (hα : ∀ j, 0 < α j) (hL : ∀ j, 0 ≤ L j) {j₀ : Fin k}
    (hj₀ : 0 < L j₀) (x : ℝ) : BddAbove {u : ℝ | 0 ≤ u ∧ multiGBOScale α L u ≤ x} :=
  bddAbove_scaleInvLogSet hj₀ (hα j₀) (fun u hu => (le_multiGBOMaxScale j₀ u).trans
    (multiGBOMaxScale_le_multiGBOScale (j₀ := j₀) hL hu)) x

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Section A.1** (p. 1428), first comparison: `‖X‖_{Ψ_{α,L}} ≤ ‖X‖_{φ_{α,L}}`, for
`αⱼ > 0`, `Lⱼ ≥ 0` and some `Lⱼ > 0`. -/
theorem orliczNorm_psiMultiGBO_le_phi (hα : ∀ j, 0 < α j) (hL : ∀ j, 0 ≤ L j) {j₀ : Fin k}
    (hj₀ : 0 < L j₀) (X : Ω → ℝ) :
    orliczNorm (psiMultiGBO α L) X μ ≤ orliczNorm (phiMultiGBO α L) X μ := by
  refine orliczNormENN_le_of_forall_le (fun x _ => ?_) _
  unfold psiMultiGBO phiMultiGBO psiOfScale
  gcongr
  exact scaleInvLog_le_of_imp (bddAbove_multiGBOMaxScaleSet hα hj₀ x) fun u hu hux =>
    (multiGBOMaxScale_le_multiGBOScale (j₀ := j₀) hL hu).trans hux

/-- **Section A.1** (p. 1428), second comparison: `‖X‖_{φ_{α,L}} ≤ k ‖X‖_{Ψ_{α,L}}`, for
`αⱼ > 0`, `Lⱼ ≥ 0` and some `Lⱼ > 0`. -/
theorem orliczNorm_phiMultiGBO_le_card_mul (hα : ∀ j, 0 < α j) (hL : ∀ j, 0 ≤ L j)
    {j₀ : Fin k} (hj₀ : 0 < L j₀) (X : Ω → ℝ) :
    orliczNorm (phiMultiGBO α L) X μ ≤ k * orliczNorm (psiMultiGBO α L) X μ := by
  have hk : 0 < k := Fin.pos j₀
  have hk' : (0 : ℝ≥0) < k := by exact_mod_cast hk
  have h := orliczNormENN_le_mul (μ := μ) (ψ₁ := phiMultiGBO α L) (ψ₂ := psiMultiGBO α L) hk'
    (fun x _ => ?_) (fun ω => ‖X ω‖ₑ)
  · simpa [orliczNorm] using h
  unfold psiMultiGBO phiMultiGBO psiOfScale
  gcongr
  refine scaleInvLog_le_of_imp (bddAbove_multiGBOScaleSet hα hL hj₀ x) fun u _ hux => ?_
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  calc multiGBOScale α L u ≤ k * multiGBOMaxScale α L u := multiGBOScale_le_card_mul u
    _ ≤ k * (x / (k : ℝ≥0)) := by gcongr
    _ = x := by
        rw [NNReal.coe_natCast]
        field_simp

/-- **Section A.1** (p. 1428) with **Proposition A.3** (p. 1427): the tail bound for the
extended GBO norm. For `αⱼ > 0`, `Lⱼ ≥ 0`, some `Lⱼ > 0`, and `η > ‖X‖_{Ψ_{α,L}}`,
`P(|X| ≥ η ∑ⱼ Lⱼ t ^ (1 / αⱼ)) ≤ 2 e^{-t}` for `t ≥ 0`. -/
theorem meas_ge_le_of_orliczNorm_psiMultiGBO_lt [IsProbabilityMeasure μ] (hα : ∀ j, 0 < α j)
    (hL : ∀ j, 0 ≤ L j) {j₀ : Fin k} (hj₀ : 0 < L j₀) {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {η : ℝ} (hη : orliczNorm (psiMultiGBO α L) X μ < ENNReal.ofReal η) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | η * ∑ j, L j * t ^ (1 / α j) ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) :=
  meas_ge_le_of_orliczNorm_psiOfScale_lt (bddAbove_multiGBOScaleSet hα hL hj₀) hX hη ht

end MultiRegime

/-! ### Remark A.1: the expected maximum -/

section RemarkA1

/-- The constant of Remark A.1 produced by Propositions A.6 and A.4:
`2 max {√3, 3 ^ (1 / α)} M(α) max {1 / √(log 2), c_α / (log 2) ^ (1 / α)}` with
`M(α) = max {1, 2 ^ ((1 - α) / α)}` and `c_α = max {1, α ^ (-1 / α)}`. -/
noncomputable def gboExpectedMaxConst (α : ℝ) : ℝ :=
  2 * max √3 (3 ^ (1 / α)) * gboSplitConst α *
    max (1 / √(Real.log 2)) (max 1 ((1 / α) ^ (1 / α)) / Real.log 2 ^ (1 / α))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α L : ℝ}

/-- **Remark A.1** (p. 1428): for `N ≥ 2` possibly dependent variables with
`‖X_j‖_{Ψ_{α,L}} ≤ Δ`, `E maxⱼ |X_j| ≤ C_α Δ (√(log N) + L (log N) ^ (1 / α))`, with
`C_α = gboExpectedMaxConst α`. The paper states this for every `N` without a constant; it is
false for `N = 1` (see the module notes). The proof is Proposition A.6
(`orliczNorm_psiGBO_iSup_abs_le`, which bounds `‖maxⱼ |X_j|‖_{Ψ_{α,M(α)L}}` by
`max {√3, 3 ^ (1 / α)} Δ (1 + h(log N) / h(log 2))`,
`h(u) = √u + M(α) L u ^ (1 / α)`, in place of the printed `Ψ_{α,K(α)L}` bound) followed by
Proposition A.4 at `p = 1`. -/
theorem lintegral_iSup_abs_le_of_orliczNorm_psiGBO_le [IsProbabilityMeasure μ] (hα : 0 < α)
    (hL : 0 ≤ L) {ι : Type*} [Fintype ι] (hN : 2 ≤ Fintype.card ι) {X : ι → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) μ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hnorm : ∀ j, orliczNorm (psiGBO α L) (X j) μ ≤ ENNReal.ofReal Δ) :
    ∫⁻ ω, ENNReal.ofReal (⨆ j, |X j ω|) ∂μ ≤
      ENNReal.ofReal (gboExpectedMaxConst α * Δ *
        (√(Real.log (Fintype.card ι)) + L * Real.log (Fintype.card ι) ^ (1 / α))) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set M := gboSplitConst α with hMdef
  have hM : 1 ≤ M := one_le_gboSplitConst α
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  set h := gboScale α (M * L) with hhdef
  have hML : 0 ≤ M * L := mul_nonneg (by linarith) hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log two_pos hN2
  have hh2 : 0 < h (Real.log 2) := by
    have := gboScale_strictMono hα hML le_rfl hlog2
    rwa [gboScale_zero hα] at this
  have hhN : h (Real.log 2) ≤ h (Real.log N) := gboScale_mono hα hML hlog2.le hlogN
  set κ := max √3 (3 ^ (1 / α)) with hκ
  have hκ0 : 0 < κ := lt_max_of_lt_left (by positivity)
  set δ := κ * Δ * (1 + h (Real.log N) / h (Real.log 2)) with hδ
  have hhN0 : 0 ≤ h (Real.log N) := hh2.le.trans hhN
  have hδ0 : 0 ≤ δ := mul_nonneg (mul_nonneg hκ0.le hΔ.le) (by positivity)
  have hmax : AEMeasurable (fun ω => ⨆ j, |X j ω|) μ := AEMeasurable.iSup fun j =>
    continuous_abs.measurable.comp_aemeasurable (hX j)
  have hnormmax := orliczNorm_psiGBO_iSup_abs_le hα hL hX hΔ hnorm
  have hm := moment_le_of_orliczNorm_psiGBO_le hα hML hmax hδ0 hnormmax le_rfl
  have hnn : ∀ ω, 0 ≤ ⨆ j, |X j ω| := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  simp only [div_one, ENNReal.rpow_one, Real.rpow_one, Real.sqrt_one, Real.one_rpow,
    mul_one] at hm
  have hpt : ∀ ω, ENNReal.ofReal (|(⨆ j, |X j ω|)|) = ENNReal.ofReal (⨆ j, |X j ω|) := fun ω => by
    rw [abs_of_nonneg (hnn ω)]
  rw [lintegral_congr hpt] at hm
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real inequality
  set c := max 1 ((1 / α) ^ (1 / α)) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  set R := max (1 / √(Real.log 2)) (c / Real.log 2 ^ (1 / α)) with hR
  have hsq2 : 0 < √(Real.log 2) := Real.sqrt_pos.2 hlog2
  have hl2α : 0 < Real.log 2 ^ (1 / α) := by positivity
  have hRh : 1 + M * L * c ≤ R * h (Real.log 2) := by
    have e1 : (1 : ℝ) = 1 / √(Real.log 2) * √(Real.log 2) := by field_simp
    have e2 : M * L * c = c / Real.log 2 ^ (1 / α) * (M * L * Real.log 2 ^ (1 / α)) := by
      field_simp
    rw [hhdef, gboScale, mul_add]
    calc 1 + M * L * c = 1 / √(Real.log 2) * √(Real.log 2) +
          c / Real.log 2 ^ (1 / α) * (M * L * Real.log 2 ^ (1 / α)) := by rw [← e1, ← e2]
      _ ≤ R * √(Real.log 2) + R * (M * L * Real.log 2 ^ (1 / α)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
  have hhNM : h (Real.log N) ≤ M * (√(Real.log N) + L * Real.log N ^ (1 / α)) := by
    rw [hhdef, gboScale]
    have : √(Real.log N) ≤ M * √(Real.log N) := le_mul_of_one_le_left (Real.sqrt_nonneg _) hM
    nlinarith
  have hfrac : 1 + h (Real.log N) / h (Real.log 2) ≤ 2 * (h (Real.log N) / h (Real.log 2)) := by
    have : 1 ≤ h (Real.log N) / h (Real.log 2) := (one_le_div hh2).2 hhN
    linarith
  have hR0 : 0 ≤ R := le_max_of_le_left (by positivity)
  calc δ * (1 + M * L * c)
      ≤ κ * Δ * (2 * (h (Real.log N) / h (Real.log 2))) * (1 + M * L * c) := by
        rw [hδ]
        gcongr
    _ ≤ κ * Δ * (2 * (h (Real.log N) / h (Real.log 2))) * (R * h (Real.log 2)) := by
        gcongr
    _ = 2 * κ * R * Δ * h (Real.log N) := by
        field_simp
    _ ≤ 2 * κ * R * Δ * (M * (√(Real.log N) + L * Real.log N ^ (1 / α))) := by gcongr
    _ = _ := by
        rw [gboExpectedMaxConst]
        ring

end RemarkA1

/-! ### Non-vacuity -/

/-- The comparisons of Section A.1 with two regimes (`k = 2`, `α = (1, 2)`, `L = (1, 1)`) for the
nondegenerate variable `X = 1`: `‖1‖_{Ψ} ≤ ‖1‖_{φ} ≤ 2 ‖1‖_{Ψ}`. -/
example :
    orliczNorm (psiMultiGBO ![(1 : ℝ), 2] ![1, 1]) (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) ≤
      orliczNorm (phiMultiGBO ![(1 : ℝ), 2] ![1, 1]) (fun _ : Unit => (1 : ℝ))
        (Measure.dirac ()) ∧
    orliczNorm (phiMultiGBO ![(1 : ℝ), 2] ![1, 1]) (fun _ : Unit => (1 : ℝ))
        (Measure.dirac ()) ≤
      (2 : ℕ) * orliczNorm (psiMultiGBO ![(1 : ℝ), 2] ![1, 1]) (fun _ : Unit => (1 : ℝ))
        (Measure.dirac ()) := by
  have hα : ∀ j : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) j := fun j => by
    fin_cases j <;> norm_num
  have hL : ∀ j : Fin 2, 0 ≤ (![(1 : ℝ), 1] : Fin 2 → ℝ) j := fun j => by
    fin_cases j <;> norm_num
  exact ⟨orliczNorm_psiMultiGBO_le_phi hα hL (j₀ := 0) (by norm_num) _,
    orliczNorm_phiMultiGBO_le_card_mul hα hL (j₀ := 0) (by norm_num) _⟩

/-- Remark A.1 applies to two copies of the constant `1` (`N = 2`, `L = 0`, `α = 2`), whose
`Ψ_{2,0}` norms are at most `2 e` (Proposition C.1). -/
example : ∫⁻ ω, ENNReal.ofReal (⨆ j : Fin 2, |(fun _ _ => (1 : ℝ)) j ω|) ∂(Measure.dirac ()) ≤
    ENNReal.ofReal (gboExpectedMaxConst 2 * (2 * Real.exp 1 * 1) *
      (√(Real.log (Fintype.card (Fin 2))) +
        0 * Real.log (Fintype.card (Fin 2)) ^ (1 / (2 : ℝ)))) := by
  refine lintegral_iSup_abs_le_of_orliczNorm_psiGBO_le (μ := Measure.dirac ()) two_pos le_rfl
    (by simp) (fun _ => aemeasurable_const) (by positivity) fun _ => ?_
  have h := orliczNorm_psiGBO_le_of_moment (μ := Measure.dirac ()) (X := fun _ : Unit => (1 : ℝ))
    (α := 2) two_pos one_pos le_rfl aemeasurable_const fun p hp => by
      rw [lintegral_dirac]
      simp only [abs_one, Real.one_rpow, ENNReal.ofReal_one, ENNReal.one_rpow]
      refine ENNReal.one_le_ofReal.2 ?_
      have h1 : 1 ≤ √p := Real.one_le_sqrt.2 hp
      have h2 : 0 ≤ 0 * p ^ (1 / (2 : ℝ)) := by simp
      linarith
  simpa using h

end EmpiricalProcess
