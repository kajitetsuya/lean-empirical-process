/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KaplanMeierLimit

/-!
# Kaplan–Meier under independent censoring: the survival function

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Example 3.10.20 (Nelson–Aalen, pp. 529–530), the identity `1 − F = φ(−Λ)` of §3.10.5.5
(p. 539) and Example 3.10.33 (Kaplan–Meier, p. 540). The limit theorems of
`Statistics/DeltaMethodExamplesCLT.lean` and `Statistics/KaplanMeierLimit.lean` hold for any law
`P` of the observation `(Z, Δ)` and are centered at `φ(−Λ)`, `Λ` the Nelson–Aalen map of the
population pair `(H^{uc}, H̄)`. Here `P` is specialized to the independent censoring model, `Λ` is
identified with the cumulative hazard of the event-time law, and `φ(−Λ)` with its survival
function, so that the Kaplan–Meier limit theorem is restated with centring `1 − F` and the
Greenwood covariance written in terms of `F` and `G`.

## Setting and notation

`T ∼ F` and `C ∼ G` are independent real random variables with arbitrary laws on `ℝ` (atoms
allowed). The observation is `(Z, Δ) = (T ∧ C, 1{T ≤ C})` (`censObs`); **tie convention**: if
`T = C` the observation counts as uncensored. Its law is `censLaw F G`, the image of `F ⊗ G`
(`map_censObs_of_indepFun`: this is the law of `censObs (T, C)` for independent random variables).
`F(x) = cdf F x`, `F(x−) = leftLim (cdf F) x = F(−∞, x)`, `1 − F(x−) = F[x, ∞)`. `H̄(s) = P(Z ≥ s)`,
`H^{uc}(t) = P(Z ≤ t, Δ = 1)`, `ν_τ` is the Stieltjes measure of `H^{uc}(· ∧ τ)`
(`censUncMeasure`), and `Λ_F(t ∧ τ) = ∫_{(−∞, t ∧ τ]} dF(s)/(1 − F(s−))` is the cumulative hazard
of `F` stopped at `τ` (`stoppedHazard`). Throughout, `τ` satisfies `H̄(τ) > 0`, equivalently
`F[τ, ∞) > 0` and `G[τ, ∞) > 0` (`pos_of_censLaw_pos`, `censLaw_pos`).

## Main declarations

* The population pair: `censLaw_real_censRiskSet`, `censLaw_real_censRiskSet_eq_leftLim`
  (`H̄(s) = (1 − F(s−))(1 − G(s−))`); `censLaw_prod_true`, `censLaw_real_prod_true`,
  `censSubdist_censLaw` (`P(Z ∈ E, Δ = 1) = ∫_E (1 − G(s−)) dF(s)`, i.e.
  `dH^{uc} = (1 − G(s−)) dF`); `censUncMeasure_censLaw` (`ν_τ = 1_{(−∞, τ]} (1 − G_−) · F`),
  `censUncMeasure_censLaw_real_singleton`, `setIntegral_censUncMeasure_censLaw`.
* **The hazard**: `nelsonAalenMap_censPair_censLaw`: the Nelson–Aalen map of the population pair
  stopped at `τ` is `Λ_F(· ∧ τ)` (`∫ dH^{uc}/H̄ = ∫ dF/(1 − F_−)`); `naJump_censLaw`
  (`ΔΛ(u) = F{u}/F[u, ∞)` for `u ≤ τ`).
* **The survival function**: `kaplanMeierMap_censPair_censLaw_apply`,
  `kaplanMeierMap_censPair_censLaw`: `φ(−Λ)(t) = 1 − F(t ∧ τ)`, so `φ(−Λ) = 1 − F` on
  `(−∞, τ]`. This combines the hazard identification with the general product-integral identity
  `∏(1 − dΛ_F) = 1 − F`, valid for every law on `ℝ` with atoms, `prodInt_neg_stoppedHazard` and
  `prodInt_neg_stoppedHazard_of_le` (`Statistics/ProductLimit.lean`, under `F(τ−) < 1`), whose
  integrand is rewritten here as a Lebesgue integral, `stoppedHazard_apply`.
* **The Greenwood integral**: `greenwoodInt_censLaw`:
  `∫_{(−∞, t]} dν_τ/((1 − ΔΛ) H̄²) = ∫_{(−∞, t ∧ τ]} dF/((1 − F)(1 − F_−)(1 − G_−))`; this is the
  book's `∫_{[0, s ∧ t]} dΛ/((1 − ΔΛ) H̄)` (p. 540) in terms of `F` and `G`.
* **The limit theorem**: `weakConv_kaplanMeier_censLaw_marginals`: for i.i.d. observations from
  `censLaw F G`, `√n(Ŝ_n − (1 − F(· ∧ τ))) ⇝ φ'_{−Λ_F}(−Λ'(Z))` in `ℓ^∞(ℝ)`, with Gaussian
  finite-dimensional laws of covariance
  `(1 − F(s ∧ τ))(1 − F(t ∧ τ)) ∫_{(−∞, s ∧ t ∧ τ]} dF/((1 − F)(1 − F_−)(1 − G_−))`.
* Tools: `leftLim_cdf_eq_measureReal_Iio`, `one_sub_leftLim_cdf`, `one_sub_cdf`,
  `measureReal_Ici_eq_add`, `antitone_measureReal_Ici`, `measurable_measureReal_Ici`.
* Non-vacuity: `T ∼ (δ₀ + δ₁)/2`, `C ≡ 1`, `τ = 1` (an atom of `F` at `τ` and a tie `T = C = 1`
  with positive probability): `kaplanMeierMap_censLaw_twoPoint_zero` (`S(0) = 1/2`);
  `kaplanMeierMap_censLaw_twoPoint_one` (`S(1) = 1 − F(1) = 0`, a value fixed by the tie
  convention: with `Δ = 1{T < C}` the tie at `1` is censored and the value at `1` is `1/2`,
  `kaplanMeierMap_censLawStrict_twoPoint_one` and `kaplanMeierMap_twoPoint_strict_ne` in
  `Statistics/KaplanMeierFG.lean`); `naJump_censLaw_twoPoint_one` (`ΔΛ(1) = 1`, so
  the Greenwood weight `1/(1 − ΔΛ(1))` is `0` by the convention `1/0 = 0`); and
  `weakConv_kaplanMeier_censLaw_marginal_twoPoint` (the limit at `0` is `N(0, 1/4)`).

## Method

`H̄` and `H^{uc}` are computed from the product measure by sections (`Measure.prod_apply`), which
gives `ν_τ` as a measure with density `G[x, ∞) 1{x ≤ τ}` with respect to `F`. The Nelson–Aalen
integrand `1/H̄ = 1/(F[x, ∞) G[x, ∞))` then cancels the density, and the result is the stopped
hazard of `F`; `φ(−Λ_F) = 1 − F` is the product-integral identity, proved there through
the uniqueness of solutions of the Volterra equation. The Greenwood integrand is simplified in the
same way, using `1 − ΔΛ(u) = F(u, ∞)/F[u, ∞)`. The limit theorem is
`weakConv_kaplanMeier_censored_marginals` rewritten with these identities.

## Deviations from the book and generality

* `F` and `G` are arbitrary laws on `ℝ` (the book: distributions on `[0, ∞)`); atoms of `F`
  and `G`, common atoms and ties are allowed. The condition is `H̄(τ) > 0`
  (the book: `H(τ) < 1`), which allows an atom of `F` at `τ` with `F(τ) = 1`.
* The tie convention `Δ = 1{T ≤ C}` is the one under which `dH^{uc} = (1 − G_−) dF` and
  `Λ = Λ_F`. Under the convention `1{T < C}`, `dH^{uc} = G(s, ∞) dF`, which differs at common
  atoms of `F` and `G`; it is treated in `Statistics/KaplanMeierFG.lean` (`censLawStrict`,
  `kaplanMeierMap_censPair_censLawStrict`, `censLawStrict_eq_censLaw`,
  `kaplanMeierMap_twoPoint_strict_ne`).
* All functions live on `ℝ` and are stopped at `τ`, as in `Statistics/DeltaMethodExamplesCLT.lean`;
  the book's `[0, τ]` corresponds to `t ≤ τ`.
* The covariance uses the convention `1/0 = 0`: where `F(u) = 1` the Greenwood integrand
  vanishes, as does the weight `1/(1 − ΔΛ)` of `greenwoodInt`. This does not affect the
  covariance: the integration range is `u ≤ τ`, where `F(u) = 1` together with `F[τ, ∞) > 0`
  forces `u = τ`; the range `(−∞, s ∧ t ∧ τ]` contains `τ` only if `s, t ≥ τ`, and then both
  prefactors `1 − F(s ∧ τ) = 1 − F(t ∧ τ) = 1 − F(τ)` vanish.

## Open items

* The identification of the Kaplan–Meier limit as a process (`S(t) ∫ (1 − ΔΛ)⁻¹ dZ`) beyond its
  finite-dimensional laws, as recorded in `Statistics/KaplanMeierLimit.lean`.
* The derivative `−Λ'(h)` in the limit, for a general direction `h`, is not written in terms of
  `F` and `G`; it is still expressed through the population pair `(H^{uc}, H̄)` of
  `censLaw F G`. Only its value at the empirical pair (the influence function) is written in `F`
  and `G`, in `Statistics/KaplanMeierFG.lean` (`kmInfl_censLaw`,
  `prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair_censLaw`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped ENNReal

/-! ### Distribution functions and the hazard of a law on `ℝ` -/

section Cdf

variable (F : Measure ℝ) [IsProbabilityMeasure F]

/-- `F(x−) = F(−∞, x)`. -/
theorem leftLim_cdf_eq_measureReal_Iio (x : ℝ) : leftLim (cdf F) x = F.real (Iio x) := by
  have h := (cdf F).measure_Iio (tendsto_cdf_atBot F) x
  rw [measure_cdf, sub_zero] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal]
  exact (cdf_nonneg F (x - 1)).trans ((cdf F).mono.le_leftLim (by linarith))

/-- `1 − F(x−) = F[x, ∞)`. -/
theorem one_sub_leftLim_cdf (x : ℝ) : 1 - leftLim (cdf F) x = F.real (Ici x) := by
  rw [leftLim_cdf_eq_measureReal_Iio, ← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio]

/-- `1 − F(x) = F(x, ∞)`. -/
theorem one_sub_cdf (x : ℝ) : 1 - cdf F x = F.real (Ioi x) := by
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]

/-- `F[x, ∞) = F{x} + F(x, ∞)`. -/
theorem measureReal_Ici_eq_add (x : ℝ) : F.real (Ici x) = F.real {x} + F.real (Ioi x) := by
  rw [← Icc_union_Ioi_eq_Ici (le_refl x), Icc_self,
    measureReal_union (Set.disjoint_singleton_left.2 (show x ∉ Ioi x from lt_irrefl x))
    measurableSet_Ioi]

omit [IsProbabilityMeasure F] in
theorem antitone_measureReal_Ici [IsFiniteMeasure F] : Antitone fun x => F.real (Ici x) :=
  fun _ _ hab => measureReal_mono (Ici_subset_Ici.2 hab)

omit [IsProbabilityMeasure F] in
theorem measurable_measureReal_Ici [IsFiniteMeasure F] : Measurable fun x => F.real (Ici x) :=
  (antitone_measureReal_Ici F).measurable

variable {F} {τ : ℝ}

/-- **The stopped cumulative hazard as a Lebesgue integral**: if `F[τ, ∞) > 0`, then
`Λ_τ(t) = ∫_{(−∞, t ∧ τ]} dF(s) / F[s, ∞)`, i.e. `∫_{(−∞, t ∧ τ]} dF(s) / (1 − F(s−))`. -/
theorem stoppedHazard_apply (hF : 0 < F.real (Ici τ)) (t : ℝ) :
    stoppedHazard F τ t = ∫ s in Iic (min t τ), (F.real (Ici s))⁻¹ ∂F := by
  have he : ∀ u, stieltjesInt (Iic (min u τ)) (fun s => (1 - leftLim (cdf F) s)⁻¹) (cdf F) =
      ∫ s in Iic (min u τ), (F.real (Ici s))⁻¹ ∂F := fun u => by
    rw [stieltjesInt_cdf F measurableSet_Iic]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ => by rw [one_sub_leftLim_cdf]
  have hb : ∀ u, |stieltjesInt (Iic (min u τ)) (fun s => (1 - leftLim (cdf F) s)⁻¹) (cdf F)|
      ≤ (F.real (Ici τ))⁻¹ * 1 := fun u => by
    rw [he u, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun s hs => ?_).trans
      (mul_le_mul_of_nonneg_left measureReal_le_one (inv_nonneg.2 hF.le))
    have hs' : s ≤ τ := (mem_Iic.1 hs).trans (min_le_right _ _)
    have hpos : 0 < F.real (Ici s) := hF.trans_le (antitone_measureReal_Ici F hs')
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    exact inv_anti₀ hF (antitone_measureReal_Ici F hs')
  rw [stoppedHazard, linfOfFun_apply hb t, he t]

end Cdf

/-! ### The independent censoring model -/

section Model

/-- **The observation map of right censoring**: `(t, c) ↦ (t ∧ c, 1{t ≤ c})`. Tie convention: an
event time equal to the censoring time is observed as uncensored (`Δ = 1{T ≤ C}`). -/
noncomputable def censObs (p : ℝ × ℝ) : ℝ × Bool := (min p.1 p.2, decide (p.1 ≤ p.2))

theorem measurable_censObs : Measurable censObs := by
  refine (measurable_fst.min measurable_snd).prodMk (measurable_to_countable' fun b => ?_)
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  cases b
  · convert hs.compl using 1
    ext p; simp
  · convert hs using 1
    ext p; simp

/-- **The law of the observation `(Z, Δ) = (T ∧ C, 1{T ≤ C})`** for independent `T ∼ F` and
`C ∼ G`. -/
noncomputable def censLaw (F G : Measure ℝ) : Measure (ℝ × Bool) := (F.prod G).map censObs

variable (F G : Measure ℝ)

instance [IsProbabilityMeasure F] [IsProbabilityMeasure G] : IsProbabilityMeasure (censLaw F G) :=
  by unfold censLaw; infer_instance

/-- For independent random variables `T`, `C` with laws `F`, `G`, the observation
`(T ∧ C, 1{T ≤ C})` has law `censLaw F G`. -/
theorem map_censObs_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T C : Ω → ℝ} (hT : Measurable T) (hC : Measurable C)
    (hind : T ⟂ᵢ[μ] C) :
    μ.map (fun ω => censObs (T ω, C ω)) = censLaw (μ.map T) (μ.map C) := by
  rw [censLaw, ← (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hC.aemeasurable).1 hind,
    Measure.map_map measurable_censObs (hT.prodMk hC)]
  rfl

theorem censObs_preimage_censRiskSet (s : ℝ) :
    censObs ⁻¹' censRiskSet s = Ici s ×ˢ Ici s := by
  ext p
  simp only [censObs, censRiskSet, mem_preimage, mem_prod, mem_Ici, mem_univ, and_true,
    le_min_iff]

/-- **The at-risk function under independent censoring**: `P(Z ≥ s) = F[s, ∞) G[s, ∞)`. -/
theorem censLaw_censRiskSet [SFinite F] [SFinite G] (s : ℝ) :
    censLaw F G (censRiskSet s) = F (Ici s) * G (Ici s) := by
  rw [censLaw, Measure.map_apply measurable_censObs (measurableSet_censRiskSet s),
    censObs_preimage_censRiskSet, Measure.prod_prod]

theorem censLaw_real_censRiskSet [SFinite F] [SFinite G] (s : ℝ) :
    (censLaw F G).real (censRiskSet s) = F.real (Ici s) * G.real (Ici s) := by
  simp only [measureReal_def, censLaw_censRiskSet, ENNReal.toReal_mul]

/-- `H̄(s) = (1 − F(s−)) (1 − G(s−))`. -/
theorem censLaw_real_censRiskSet_eq_leftLim [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] (s : ℝ) :
    (censLaw F G).real (censRiskSet s) = (1 - leftLim (cdf F) s) * (1 - leftLim (cdf G) s) := by
  rw [censLaw_real_censRiskSet, one_sub_leftLim_cdf, one_sub_leftLim_cdf]

theorem censObs_preimage_prod_true (E : Set ℝ) :
    censObs ⁻¹' (E ×ˢ {true}) = {p : ℝ × ℝ | p.1 ∈ E ∧ p.1 ≤ p.2} := by
  ext p
  by_cases h : p.1 ≤ p.2 <;> simp [censObs, h]

/-- **The uncensored subdistribution under independent censoring**:
`P(Z ∈ E, Δ = 1) = ∫_E G[x, ∞) dF(x)`, i.e. `dH^{uc} = (1 − G(s−)) dF`. -/
theorem censLaw_prod_true [SFinite F] [SFinite G] {E : Set ℝ} (hE : MeasurableSet E) :
    censLaw F G (E ×ˢ {true}) = ∫⁻ x in E, G (Ici x) ∂F := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ E ∧ p.1 ≤ p.2} :=
    (measurable_fst hE).inter (measurableSet_le measurable_fst measurable_snd)
  rw [censLaw, Measure.map_apply measurable_censObs (hE.prod (measurableSet_singleton true)),
    censObs_preimage_prod_true, Measure.prod_apply hS, ← lintegral_indicator hE]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
    congr 1
    ext c
    simp [hx]
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ E ∧ p.1 ≤ p.2} = ∅ := by
      ext c; simp [hx]
    rw [this, measure_empty]

theorem censLaw_real_prod_true [SFinite F] [IsFiniteMeasure G] {E : Set ℝ} (hE : MeasurableSet E) :
    (censLaw F G).real (E ×ˢ {true}) = ∫ x in E, G.real (Ici x) ∂F := by
  rw [measureReal_def, censLaw_prod_true F G hE,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg)
      (measurable_measureReal_Ici G).aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun x => (ofReal_measureReal).symm

/-- `H^{uc}(t) = P(Z ≤ t, Δ = 1) = ∫_{(−∞, t]} (1 − G(s−)) dF(s)`. -/
theorem censSubdist_censLaw [IsProbabilityMeasure F] [IsProbabilityMeasure G] (t : ℝ) :
    censSubdist (censLaw F G) t = ∫ x in Iic t, G.real (Ici x) ∂F := by
  rw [coe_censSubdist]
  exact censLaw_real_prod_true F G measurableSet_Iic

/-- **The Stieltjes measure of the stopped uncensored subdistribution**:
`ν_τ = 1_{(−∞, τ]} G[·, ∞) · F`. -/
theorem censUncMeasure_censLaw [SFinite F] [IsFiniteMeasure G] (τ : ℝ) :
    censUncMeasure (censLaw F G) τ =
      (F.restrict (Iic τ)).withDensity fun x => ENNReal.ofReal (G.real (Ici x)) := by
  ext E hE
  rw [censUncMeasure, Measure.map_apply measurable_fst hE,
    Measure.restrict_apply (measurable_fst hE), withDensity_apply _ hE,
    Measure.restrict_restrict hE]
  have e : Prod.fst ⁻¹' E ∩ censUncSet τ = (E ∩ Iic τ) ×ˢ {true} := by
    ext x; simp [censUncSet, and_assoc]
  rw [e, censLaw_prod_true F G (hE.inter measurableSet_Iic)]
  exact setLIntegral_congr_fun (hE.inter measurableSet_Iic) fun x _ => (ofReal_measureReal).symm

/-- The atoms of `ν_τ` under independent censoring: `ν_τ{u} = F{u} G[u, ∞)` for `u ≤ τ`. -/
theorem censUncMeasure_censLaw_real_singleton [SFinite F] [IsFiniteMeasure G] {τ u : ℝ}
    (hu : u ≤ τ) :
    (censUncMeasure (censLaw F G) τ).real {u} = F.real {u} * G.real (Ici u) := by
  rw [censUncMeasure_real_singleton]
  have e : Prod.fst ⁻¹' {u} ∩ censUncSet τ = ({u} ∩ Iic τ) ×ˢ {true} := by
    ext x; simp [censUncSet, and_assoc]
  rw [e, censLaw_real_prod_true F G ((measurableSet_singleton u).inter measurableSet_Iic),
    inter_eq_left.2 (singleton_subset_iff.2 (mem_Iic.2 hu)), integral_singleton, smul_eq_mul]

variable {F G}

theorem pos_of_censLaw_pos [SFinite F] [SFinite G] {τ : ℝ}
    (hτ : 0 < (censLaw F G).real (censRiskSet τ)) :
    0 < F.real (Ici τ) ∧ 0 < G.real (Ici τ) := by
  rw [censLaw_real_censRiskSet] at hτ
  refine ⟨measureReal_nonneg.lt_of_ne fun h => ?_, measureReal_nonneg.lt_of_ne fun h => ?_⟩
  · rw [← h, zero_mul] at hτ; exact lt_irrefl _ hτ
  · rw [← h, mul_zero] at hτ; exact lt_irrefl _ hτ

theorem censLaw_pos [SFinite F] [SFinite G] {τ : ℝ} (hF : 0 < F.real (Ici τ))
    (hG : 0 < G.real (Ici τ)) :
    0 < (censLaw F G).real (censRiskSet τ) := by
  rw [censLaw_real_censRiskSet]; exact mul_pos hF hG

end Model

/-! ### Identification of the hazard and of the survival function -/

section Identification

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {τ : ℝ}

theorem measurable_ofReal_measureReal_Ici (G : Measure ℝ) [IsFiniteMeasure G] :
    Measurable fun x => ENNReal.ofReal (G.real (Ici x)) :=
  (measurable_measureReal_Ici G).ennreal_ofReal

/-- Integrals against `ν_τ` under independent censoring:
`∫_{(−∞, t]} f dν_τ = ∫_{(−∞, t ∧ τ]} G[u, ∞) f(u) dF(u)`. -/
theorem setIntegral_censUncMeasure_censLaw (t : ℝ) (f : ℝ → ℝ) :
    ∫ u in Iic t, f u ∂censUncMeasure (censLaw F G) τ =
      ∫ u in Iic (min t τ), G.real (Ici u) * f u ∂F := by
  rw [censUncMeasure_censLaw, setIntegral_withDensity_eq_setIntegral_toReal_smul' _
      (measurable_ofReal_measureReal_Ici G) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ => ?_
  rw [ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul]

/-- **The cumulative hazard under independent censoring is the hazard of `F`**: if
`H̄(τ) = P(Z ≥ τ) > 0`, the Nelson–Aalen map of the population pair `(H^{uc}, H̄)` stopped at `τ`
is the cumulative hazard of `F` stopped at `τ`,
`Λ(t) = ∫_{(−∞, t ∧ τ]} dH^{uc} / H̄ = ∫_{(−∞, t ∧ τ]} dF(s) / (1 − F(s−)) = Λ_F(t ∧ τ)`. -/
theorem nelsonAalenMap_censPair_censLaw (hτ : 0 < (censLaw F G).real (censRiskSet τ)) :
    nelsonAalenMap (censPair (censLaw F G) τ) = stoppedHazard F τ := by
  obtain ⟨hF, hG⟩ := pos_of_censLaw_pos hτ
  refine lp.ext (funext fun t => ?_)
  have e1 : ⇑(censPair (censLaw F G) τ).1 =
      fun u => 1 * (censUncMeasure (censLaw F G) τ).real (Iic u) :=
    funext fun u => by rw [one_mul]; exact censPair_fst_apply _ τ u
  rw [stoppedHazard_apply hF t,
    coe_nelsonAalenMap_of_inv (p := censPair (censLaw F G) τ) hτ censPair_hB]
  dsimp only
  rw [e1, stieltjesInt_measureReal_Iic _ 1 measurableSet_Iic, one_mul,
    setIntegral_censUncMeasure_censLaw]
  refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
  have hxτ : x ≤ τ := (mem_Iic.1 hx).trans (min_le_right _ _)
  have hFx : 0 < F.real (Ici x) := hF.trans_le (antitone_measureReal_Ici F hxτ)
  have hGx : 0 < G.real (Ici x) := hG.trans_le (antitone_measureReal_Ici G hxτ)
  rw [censPair_snd_apply, min_eq_left hxτ, censLaw_real_censRiskSet]
  field_simp

/-- **The Kaplan–Meier functional at the population pair is the survival function**
(van der Vaart and Wellner (2023), p. 539, `1 − F = φ(−Λ)`, under independent censoring): if
`H̄(τ) > 0`, then `φ(−Λ)(t) = 1 − F(t ∧ τ)` for all `t`, in particular `1 − F(t)` for `t ≤ τ`. -/
theorem kaplanMeierMap_censPair_censLaw_apply (hτ : 0 < (censLaw F G).real (censRiskSet τ))
    (t : ℝ) : kaplanMeierMap (censPair (censLaw F G) τ) t = 1 - cdf F (min t τ) := by
  have hF := (pos_of_censLaw_pos hτ).1
  rw [kaplanMeierMap, nelsonAalenMap_censPair_censLaw hτ]
  exact prodInt_neg_stoppedHazard F τ (by linarith [one_sub_leftLim_cdf F τ]) t

theorem kaplanMeierMap_censPair_censLaw (hτ : 0 < (censLaw F G).real (censRiskSet τ)) :
    kaplanMeierMap (censPair (censLaw F G) τ) = linfOfFun fun t => 1 - cdf F (min t τ) := by
  have hb : ∀ u, |1 - cdf F (min u τ)| ≤ 1 := fun u => by
    rw [abs_le]; constructor <;> linarith [cdf_nonneg F (min u τ), cdf_le_one F (min u τ)]
  refine lp.ext (funext fun t => ?_)
  rw [kaplanMeierMap_censPair_censLaw_apply hτ, linfOfFun_apply hb]

/-- The hazard jumps under independent censoring: `ΔΛ(u) = F{u} / F[u, ∞)` for `u ≤ τ`. -/
theorem naJump_censLaw (hτ : 0 < (censLaw F G).real (censRiskSet τ)) {u : ℝ} (hu : u ≤ τ) :
    naJump (censLaw F G) τ u = F.real {u} / F.real (Ici u) := by
  have hGu : 0 < G.real (Ici u) :=
    (pos_of_censLaw_pos hτ).2.trans_le (antitone_measureReal_Ici G hu)
  rw [naJump, censUncMeasure_censLaw_real_singleton F G hu, censPair_snd_apply, min_eq_left hu,
    censLaw_real_censRiskSet, mul_div_mul_right _ _ hGu.ne']

/-- **The Greenwood integral under independent censoring** (p. 540):
`∫_{(−∞, t]} dν_τ / ((1 − ΔΛ) H̄²) = ∫_{(−∞, t ∧ τ]} dF(u) / ((1 − F(u)) (1 − F(u−)) (1 − G(u−)))`,
with `1/0 = 0` (both integrands vanish where `F(u) = 1`). -/
theorem greenwoodInt_censLaw (hτ : 0 < (censLaw F G).real (censRiskSet τ)) (t : ℝ) :
    greenwoodInt (censLaw F G) τ t =
      ∫ u in Iic (min t τ), (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F := by
  obtain ⟨hF, hG⟩ := pos_of_censLaw_pos hτ
  rw [greenwoodInt, setIntegral_censUncMeasure_censLaw]
  refine setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
  have huτ : u ≤ τ := (mem_Iic.1 hu).trans (min_le_right _ _)
  have hFu : 0 < F.real (Ici u) := hF.trans_le (antitone_measureReal_Ici F huτ)
  have hGu : 0 < G.real (Ici u) := hG.trans_le (antitone_measureReal_Ici G huτ)
  rw [naJump_censLaw hτ huτ, censPair_snd_apply, min_eq_left huτ, censLaw_real_censRiskSet]
  have hI := measureReal_Ici_eq_add F u
  have h1 : 1 - F.real {u} / F.real (Ici u) = F.real (Ioi u) / F.real (Ici u) := by
    rw [hI] at hFu ⊢
    field_simp
    ring
  rw [h1]
  by_cases hb : F.real (Ioi u) = 0
  · simp [hb]
  · field_simp

end Identification

/-! ### The Kaplan–Meier limit theorem under independent censoring -/

section Limit

/-- **Example 3.10.33 (Kaplan–Meier) under independent censoring** (pp. 539–540): for i.i.d.
observations `(Z_i, Δ_i) = (T_i ∧ C_i, 1{T_i ≤ C_i})` with `T_i ∼ F` and `C_i ∼ G` independent
(arbitrary laws on `ℝ`, atoms and ties allowed), and `τ` with `F[τ, ∞) > 0` and `G[τ, ∞) > 0`,
the Kaplan–Meier estimator `Ŝ_n = φ(−Λ̂_n)` of the pair stopped at `τ` satisfies
`√n(Ŝ_n − (1 − F(· ∧ τ))) ⇝ φ'_{−Λ_F}(−Λ'(Z))` in `ℓ^∞(ℝ)`, `Z ∼ L` the limit of the input,
`Λ_F` the cumulative hazard of `F` stopped at `τ`; the finite-dimensional laws of the limit are
centered normal with the Greenwood covariance
`(1 − F(s ∧ τ)) (1 − F(t ∧ τ)) ∫_{(−∞, s ∧ t ∧ τ]} dF / ((1 − F) (1 − F_−) (1 − G_−))`
(with `1/0 = 0`). -/
theorem weakConv_kaplanMeier_censLaw_marginals [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (F G : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] {τ : ℝ} (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw F G))
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair (censLaw F G) τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw F G))
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - linfOfFun fun t => 1 - cdf F (min t τ))) atTop
        (L.map fun h => prodIntDeriv (-stoppedHazard F τ)
          (-nelsonAalenDeriv true (censPair (censLaw F G) τ).1 (censPair (censLaw F G) τ).2 h)) ∧
      ∀ k (t : Fin k → ℝ),
        (L.map fun h => prodIntDeriv (-stoppedHazard F τ)
          (-nelsonAalenDeriv true (censPair (censLaw F G) τ).1 (censPair (censLaw F G) τ).2
            h)).map (coordVec t) =
          multivariateGaussian 0 (Matrix.of fun j l =>
            (1 - cdf F (min (t j) τ)) * (1 - cdf F (min (t l) τ)) *
              ∫ u in Iic (min (min (t j) (t l)) τ),
                (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F) := by
  have hτ := censLaw_pos hF hG
  obtain ⟨L, hL, hconv, hKM, hmarg⟩ := weakConv_kaplanMeier_censored_marginals (censLaw F G) hτ
  rw [kaplanMeierMap_censPair_censLaw hτ, nelsonAalenMap_censPair_censLaw hτ] at hKM
  rw [nelsonAalenMap_censPair_censLaw hτ] at hmarg
  refine ⟨L, hL, hconv, hKM, fun k t => ?_⟩
  rw [hmarg k t]
  congr 1
  ext j l
  simp only [Matrix.of_apply]
  rw [kaplanMeierMap_censPair_censLaw_apply hτ, kaplanMeierMap_censPair_censLaw_apply hτ,
    greenwoodInt_censLaw hτ]

end Limit

/-! ### Non-vacuity -/

section NonVacuity

/-- `(δ₀ + δ₁)/2` is a probability measure. -/
theorem isProbabilityMeasure_twoPointLaw_half : IsProbabilityMeasure (twoPointLaw (1 / 2) 0 1) :=
  isProbabilityMeasure_twoPointLaw (by norm_num) (by norm_num) 0 1

attribute [local instance] isProbabilityMeasure_twoPointLaw_half

private theorem twoPointLaw_half_real {s : Set ℝ} (hs : MeasurableSet s) :
    (twoPointLaw (1 / 2) 0 1).real s = 1 / 2 * s.indicator 1 0 + 1 / 2 * s.indicator 1 1 := by
  rw [measureReal_twoPointLaw (by norm_num) (by norm_num) 0 1 hs]
  norm_num

private theorem dirac_one_real_Ici {u : ℝ} (hu : u ≤ 1) :
    (Measure.dirac (1 : ℝ)).real (Ici u) = 1 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici, indicator_of_mem (mem_Ici.2 hu)]
  rfl

/-- **Non-vacuity, survival identification with atoms and ties**: `T ∼ (δ₀ + δ₁)/2`,
`C ≡ 1` (so `T = C = 1` is a tie, observed uncensored), `τ = 1`: the Kaplan–Meier functional at
`0` is `1 − F(0) = 1/2`. -/
theorem kaplanMeierMap_censLaw_twoPoint_zero :
    kaplanMeierMap (censPair (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1) 0 =
      1 / 2 := by
  have hτ : 0 < (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)).real (censRiskSet 1) := by
    refine censLaw_pos ?_ (by rw [dirac_one_real_Ici le_rfl]; norm_num)
    rw [twoPointLaw_half_real measurableSet_Ici]
    norm_num [indicator]
  rw [kaplanMeierMap_censPair_censLaw_apply hτ, min_eq_left zero_le_one, cdf_eq_real,
    twoPointLaw_half_real measurableSet_Iic]
  norm_num [indicator]

private theorem censLaw_twoPoint_pos :
    0 < (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)).real (censRiskSet 1) := by
  refine censLaw_pos ?_ (by rw [dirac_one_real_Ici le_rfl]; norm_num)
  rw [twoPointLaw_half_real measurableSet_Ici]
  norm_num [indicator]

/-- **Non-vacuity, the tie at `τ`**: for `T ∼ (δ₀ + δ₁)/2`, `C ≡ 1`, `τ = 1`, the Kaplan–Meier
functional at `1` is `1 − F(1) = 0`. The tie `T = C = 1` (probability `1/2`) is observed as
uncensored. Under the convention `Δ = 1{T < C}` it is censored and the value is `1/2`
(`kaplanMeierMap_censLawStrict_twoPoint_one`, `kaplanMeierMap_twoPoint_strict_ne` in
`Statistics/KaplanMeierFG.lean`). -/
theorem kaplanMeierMap_censLaw_twoPoint_one :
    kaplanMeierMap (censPair (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1) 1 = 0 := by
  rw [kaplanMeierMap_censPair_censLaw_apply censLaw_twoPoint_pos, min_self, cdf_eq_real,
    twoPointLaw_half_real measurableSet_Iic]
  norm_num [indicator]

/-- **Non-vacuity, the atom of `F` at `τ`**: for `T ∼ (δ₀ + δ₁)/2`, `C ≡ 1`, `τ = 1`, the hazard
jump at `1` is `ΔΛ(1) = F{1}/F[1, ∞) = 1`, so the Greenwood weight `1/(1 − ΔΛ(1))` is `0`. -/
theorem naJump_censLaw_twoPoint_one :
    naJump (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1 1 = 1 := by
  rw [naJump_censLaw censLaw_twoPoint_pos le_rfl,
    twoPointLaw_half_real (measurableSet_singleton 1), twoPointLaw_half_real measurableSet_Ici]
  norm_num [indicator]

/-- **Non-vacuity of `weakConv_kaplanMeier_censLaw_marginals`**: for `T ∼ (δ₀ + δ₁)/2`, `C ≡ 1`,
`τ = 1`, the Kaplan–Meier limit at `0` is `N(0, 1/4)`: `S(0)² = 1/4` and the Greenwood integral
`∫_{(−∞, 0]} dF / ((1 − F) (1 − F_−) (1 − G_−)) = (1/2) / ((1/2) · 1 · 1) = 1`. -/
theorem weakConv_kaplanMeier_censLaw_marginal_twoPoint [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)))
        (fun n ω => Real.sqrt n • (kaplanMeierMap (censEmpPair 1 n ω) -
          linfOfFun fun t => 1 - cdf (twoPointLaw (1 / 2) 0 1) (min t 1))) atTop
        (L.map fun h => prodIntDeriv (-stoppedHazard (twoPointLaw (1 / 2) 0 1) 1)
          (-nelsonAalenDeriv true
            (censPair (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1).1
            (censPair (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1).2 h)) ∧
      (L.map fun h => prodIntDeriv (-stoppedHazard (twoPointLaw (1 / 2) 0 1) 1)
          (-nelsonAalenDeriv true
            (censPair (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1).1
            (censPair (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1).2 h)).map
        (coordVec fun _ : Fin 1 => (0 : ℝ)) =
        multivariateGaussian 0 (Matrix.of fun _ _ => 1 / 4) := by
  have hF : 0 < (twoPointLaw (1 / 2) 0 1).real (Ici 1) := by
    rw [twoPointLaw_half_real measurableSet_Ici]
    norm_num [indicator]
  obtain ⟨L, hL, -, hKM, hmarg⟩ := weakConv_kaplanMeier_censLaw_marginals
    (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1) hF (by rw [dirac_one_real_Ici le_rfl]; norm_num)
  refine ⟨L, hL, hKM, ?_⟩
  rw [hmarg 1 fun _ => 0]
  congr 1
  ext j l
  rw [Matrix.of_apply, Matrix.of_apply, min_self, min_eq_left zero_le_one, cdf_eq_real,
    twoPointLaw_half_real measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    integral_twoPointLaw (by norm_num) (by norm_num)]
  have h0 : (Iic (0 : ℝ)).indicator (fun u => ((twoPointLaw (1 / 2) 0 1).real (Ioi u) *
      (twoPointLaw (1 / 2) 0 1).real (Ici u) * (Measure.dirac (1 : ℝ)).real (Ici u))⁻¹) 0 = 2 := by
    rw [indicator_of_mem (mem_Iic.2 le_rfl), twoPointLaw_half_real measurableSet_Ioi,
      twoPointLaw_half_real measurableSet_Ici, dirac_one_real_Ici zero_le_one]
    norm_num [indicator]
  have h1 : (Iic (0 : ℝ)).indicator (fun u => ((twoPointLaw (1 / 2) 0 1).real (Ioi u) *
      (twoPointLaw (1 / 2) 0 1).real (Ici u) * (Measure.dirac (1 : ℝ)).real (Ici u))⁻¹) 1 = 0 :=
    indicator_of_notMem (by norm_num) _
  rw [h0, h1]
  norm_num [indicator]

end NonVacuity

end EmpiricalProcess
