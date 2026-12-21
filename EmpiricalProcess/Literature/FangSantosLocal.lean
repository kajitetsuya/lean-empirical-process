/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosBootstrap
import EmpiricalProcess.Statistics.QuantileMap
import EmpiricalProcess.Statistics.TwoSample

/-!
# Fang and Santos (2019): local analysis

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Section 3.4 "Local analysis" (pp. 393–397: Assumption 5, p. 393;
Lemma 3.1, p. 394; Theorem 3.3, pp. 394–395; Corollary 3.2 and Remark 3.6, p. 396; Example 2.1
(cont.), pp. 396–397) and Corollary 3.1 (p. 388); Supplementary Appendix, Section S.1
(Assumption S.1, pp. 1–2; Lemma S.1.1, p. 2; Theorem S.1.1 and Corollary S.1.1, p. 3; proofs
pp. 3–6), the proof of Corollary 3.1 (p. 9), and "Proofs of Lemma 3.1, Theorem 3.3, and
Corollary 3.2" (p. 10, reducing them to Section S.1). Definitions, the delta method and the
bootstrap results of Sections 2–3.3 are in `Literature/FangSantos.lean` and
`Literature/FangSantosBootstrap.lean`.

## The local model

The paper lets the data `{X_i}` be i.i.d. with law `P_{λ/√n}` along a quadratic-mean
differentiable path (display (29)), or, in Section S.1, dependent with local laws `P^n_{n,λ}`
contiguous to a fixed `P^n_{n,0}`. Here the data live on probability spaces `Ω_n` with **local
laws** `μ_n` (the paper's `P^n_{λ/√n}`), which are arbitrary: no i.i.d. structure, path, score
or contiguity is used. `θ_n` is the deterministic local parameter `θ(P_{λ/√n})`, `θ̂_n(ω)` the
estimator, `r_n → ∞` the rate (the paper's `√n` in Section 3.4 is not needed), and
Assumption 5 is: `r_n(θ_n − θ₀) → θ' ∈ D₀` (5 (i)); `θ̂_n ∈ D_φ`,
`r_n(θ̂_n − θ_n) ⇝ G₀ ∼ L` under `μ_n` (5 (ii)); `L` concentrated on compacts inside `D₀`
(5 (iii), in the form used throughout the library). Probabilities are outer probabilities.

The bootstrap is the general-weight model of `Literature/FangSantosBootstrap.lean`: weights on a
measurable space `W_n` with law `ξ_n`, bootstrap draws `G*_n(ω, w)` (the paper's
`r_n(θ̂*_n − θ̂_n)`), a derivative estimator `φ̂'_n(ω, ·)`, and the conditional law of
`φ̂'_n(r_n(θ̂*_n − θ̂_n))` given the data `ω` is the push-forward
`ξ_n ∘ (w ↦ φ̂'_n(ω, G*_n(ω, w)))⁻¹`. The critical value `ĉ_{1−α}` (p. 394) is its
`1 − α` quantile, written `genInv F (1 − α) = inf {x : F(x) ≥ 1 − α}` (`genInv`, from
`Statistics/QuantileMap.lean`) with `F(x) = ν((−∞, x])` for the conditional law `ν`.

## Main declarations

* `HadamardDirDiff.weakConv_local` — **Lemma 3.1** (display (30); Lemma S.1.1):
  `r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(G₀ + θ') − φ'(θ')`; `HadamardDirDiff.weakConv_local_center` is the
  form centred at `θ₀` ((S.16)), and `HadamardDirDiff.tendsto_smul_sub_local` is (S.6) = (S.15).
* `HadamardDirDiff.rejection_local` — **Theorem 3.3**, display (32): with `φ(θ₀) = 0` and the cdf
  of `φ'(G₀)` strictly increasing through `1 − α` at `c`,
  `liminf P*(r_n φ(θ̂_n) > ĉ_n) ≥ P(φ'(G₀ + θ') > c)` and
  `limsup P*(r_n φ(θ̂_n) > ĉ_n) ≤ P(φ'(G₀ + θ') ≥ c)`.
  `HadamardDirDiff.tendsto_rejection_local` is part (i) (and Remark 3.6, display (35));
  `HadamardDirDiff.tendsto_rejection_local_zero` is part (ii) (limit `α` at `λ = 0`).
* `HadamardDirDiff.limsup_rejection_local_le` — **Corollary 3.2** (local size control for a
  convex derivative), without Gaussianity.
* `isGaussian_map_of_isLinearOn`, `HadamardDirDiff.not_standardBootstrap_of_not_isGaussian` —
  **Corollary 3.1** (a non-Gaussian limit signals failure of the standard bootstrap), with the
  Gaussian step of Theorem 3.1 as the hypothesis `hGauss`, as in
  `HadamardDirDiff.standardBootstrap_iff_hadamardDiff`. The form without `hGauss` is
  `HadamardDirDiff.not_standardBootstrap_of_not_isGaussian_of_isGaussian` in
  `Literature/FangSantosCameronMartin.lean`.
* Tools: `WeakConv.measure_Ioi_le_liminf_measure_lt`, `WeakConv.limsup_measure_lt_le_measure_Ici`,
  `WeakConv.tendsto_measure_lt` (rejection probabilities for any `T_n ⇝ M` and any critical
  values `ĉ_n → c` in outer probability, the step (S.17));
  `tendsto_measure_abs_genInv_sub` (consistency of bootstrap quantiles, (S.13)), through
  `measureReal_le_measureReal_thickening_add_dBL` and `abs_genInv_measureReal_Iic_sub_le`;
  `measure_Ioi_eq_ofReal_one_sub` (the final equality of (S.18));
  `exists_isCompact_map_add_compl_le`, `measure_compl_eq_zero_of_isCompact_subset`.
* Examples (Example 2.1, `φ(θ) = max{θ, 0}` at `θ₀ = 0`): `weakConv_local_max_zero`
  (display (36)), `limsup_rejection_local_le_max_zero` (Corollary 3.2 for this `φ`), and the
  non-vacuity witnesses `limsup_rejection_max_zero_gaussian_example` (Corollary 3.2 with
  `G₀ ∼ N(0, 1)` and a null drift `λ = −1`, every hypothesis discharged) and
  `tendsto_rejection_max_zero_gaussian_example` (Theorem 3.3 (ii)).

## Deviations

* **Contiguity.** Assumption 5 (ii) is stated by the paper under the local laws. Assumptions 3
  and 4 are used under the local laws only implicitly (the proof of (S.12)–(S.13) applies
  Theorem 3.2 under the local laws); here they are explicit hypotheses under `μ_n`. The paper
  uses contiguity (Assumption S.1 (iv)) for the expansion (S.7)–(S.8) and for (S.10),
  "`G₀ + θ'` lies in `D₀`". Here the delta method is applied directly under `μ_n`, and (S.10) is
  the hypothesis `hcptθ` (the law of `G₀ + θ'` is concentrated on compacts inside `D₀`). When
  `D₀` is a subspace, `hcptθ` follows from Assumption 5 (iii) and `θ' ∈ D₀`
  (`exists_isCompact_map_add_compl_le`), so Lemma 3.1 then holds without any contiguity.
* **Quantile condition.** "The cdf `F` of `φ'(G₀)` is continuous and increasing at its `1 − α`
  quantile `c`" is split: the bounds of Theorem 3.3 and its part (i) use only
  `F(c − ε) < 1 − α < F(c + ε)` for all `ε > 0` (`hq`); continuity `P(φ'(G₀) = c) = 0` (`hcont`)
  is assumed only for part (ii) and Corollary 3.2. The paper's (32) has `limsup` on the left;
  the `liminf` bound proved here is stronger, as in (S.17).
* **Corollary 3.2 without Gaussianity.** The paper assumes `G₀` Gaussian to get, from Theorem
  11.1 of Davydov et al. (1998), continuity of the cdf of `φ'(G₀ + θ')` at `c`. The proof here
  bounds the limsup by `P(φ'(G₀ + θ') ≥ c) ≤ P(φ'(G₀) ≥ c) = α` (convexity, homogeneity and
  footnote 10), which needs continuity only of the cdf of `φ'(G₀)` at `c`. The equality claimed in
  (S.4) is not asserted. Convexity is `ConvexOn ℝ D₀ φ'` (so `D₀` convex), and positive
  homogeneity enters as `φ'(2h) = 2φ'(h)` on `D₀`, as in `ConvexOn.add_le_of_two_smul`.
* **Derivative.** As elsewhere, `φ'` is a total map continuous on `D` (Remark 2.1).
* Gaussianity is used only in Corollary 3.1, through Mathlib's `IsGaussian` (every continuous
  linear functional has a normal law).

## Not formalized in this file

* **The Gaussian (Cameron–Martin) step of Theorem 3.1** (Supplementary Appendix pp. 7–9,
  displays (S.33)–(S.40)) is the hypothesis `hGauss` of Corollary 3.1 here. It is proved in
  `Literature/FangSantosCameronMartin.lean` (`isLinearOn_of_map_translate_eq`: the
  Cameron–Martin formula (S.35) for the shifts `E[ℓ(G₀ − m)(G₀ − m)]`, `m = E G₀`, `ℓ ∈ D*`,
  (S.36)–(S.40), and the density of these shifts in the support, for which the paper cites
  Davydov et al. (1998), Proposition 7.4 (ii)), for a separable Banach space `D`, with no
  literature hypothesis and Lemma S.3.7 replaced by hypotheses.
* This file does not use the quadratic-mean-differentiable path (29). Given the joint weak
  convergence of `(r_n(θ̂_n − θ₀), dQₙ/dPₙ)` under the null laws,
  `Literature/FangSantosContiguity.lean` derives Assumption 5 (ii) (from contiguity and the
  regularity identity `hreg` for Le Cam's law; in the centred Gaussian case regularity then
  rests on the covariance condition `hcov`), a tight form of (S.10), and Assumptions 3 (ii) and
  4 under the local laws, and restates Lemma 3.1, Theorem 3.3 and Corollary 3.2 with hypotheses
  under the null laws only. `Literature/FangSantosQMD.lean` derives contiguity (Assumption
  S.1 (iv); Supplementary Appendix p. 10) and that joint weak convergence from (29), given the
  joint weak convergence of the statistic and the score sum `𝔾ₙ g` under the null; that joint
  central limit theorem in `D × ℝ` remains a hypothesis for a general estimator.
* Example 2.2 (cont.): the analytic derivative estimator (28) of p. 392 is in
  `Literature/FangSantosDerivEstimator.lean`; the critical values `c⋆` for non-convex
  derivatives (pp. 396–397) are in `Literature/FangSantosCritical.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal

section LocalLimit

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace E] [BorelSpace E] in
/-- Display (S.6) = (S.15) of Fang and Santos (2019) (Supplementary Appendix pp. 3–4): along a
deterministic local sequence `θ_n ∈ D_φ` with `r_n(θ_n − θ₀) → θ' ∈ D₀`,
`r_n(φ(θ_n) − φ(θ₀)) → φ'(θ')`. -/
theorem HadamardDirDiff.tendsto_smul_sub_local (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ)
    {θ' : D} (hθ' : θ' ∈ D₀) (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ')) :
    Tendsto (fun n => r n • (φ (θs n) - φ θ₀)) atTop (𝓝 (φ' θ')) := by
  have hpos := hr.eventually_gt_atTop 0
  have hrep : ∀ᶠ n in atTop, θ₀ + (r n)⁻¹ • (r n • (θs n - θ₀)) = θs n :=
    hpos.mono fun n hn => by rw [inv_smul_smul₀ hn.ne', add_sub_cancel]
  have key := hφ.tendsto_of_eventually (t := fun n => (r n)⁻¹) hθ'
    (hpos.mono fun n hn => inv_pos.2 hn) (tendsto_inv_atTop_zero.comp hr) hlim
    ((hrep.and hθs).mono fun n hn => by rw [hn.1]; exact hn.2)
  refine key.congr' ?_
  filter_upwards [hrep] with n hn
  rw [hn, inv_inv]

omit [NormedSpace ℝ D] in
/-- Assumption 2 (ii) for the shifted limit `G₀ + θ'` from Assumption 2 (ii) for `G₀`, when `D₀`
is stable under translation by `θ'` (e.g. `D₀` a subspace containing `θ'`). -/
theorem exists_isCompact_map_add_compl_le {L : Measure D} {θ' : D}
    (hadd : ∀ x ∈ D₀, x + θ' ∈ D₀)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨K, hK, hKD, hLK⟩ := hcpt η hη
  have hK' : IsCompact ((fun h => h + θ') '' K) := hK.image (continuous_add_const θ')
  refine ⟨_, hK', fun _ ⟨x, hx, hxe⟩ => hxe ▸ hadd x (hKD hx), ?_⟩
  rw [Measure.map_apply (measurable_add_const θ') hK'.isClosed.measurableSet.compl]
  exact (measure_mono (s := (fun h => h + θ') ⁻¹' ((fun h => h + θ') '' K)ᶜ) (t := Kᶜ)
    fun x hx hxK => hx (mem_image_of_mem _ hxK)).trans hLK

/-- **Lemma 3.1, centred at `θ₀`** (the step (S.9)–(S.10), (S.16) of Fang and Santos (2019),
Supplementary Appendix pp. 3–4): under a local sequence of data laws `μ_n` (the paper's
`P^n_{λ/√n}`), if `r_n(θ̂_n − θ_n) ⇝ G₀ ∼ L` (Assumption 5 (ii)) and the deterministic local
parameters satisfy `r_n(θ_n − θ₀) → θ' ∈ D₀` (Assumption 5 (i)), then
`r_n(φ(θ̂_n) − φ(θ₀)) ⇝ φ'(G₀ + θ')`. The hypothesis `hcpt` (the law of `G₀ + θ'` is concentrated
on compacts inside `D₀`) replaces the paper's (S.10), which it derives from contiguity of the
local laws (Assumption S.1 (iv)); `exists_isCompact_map_add_compl_le` supplies it when
`D₀ + θ' ⊆ D₀`. -/
theorem HadamardDirDiff.weakConv_local_center (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    {θ' : D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv μ (fun n ω => r n • (φ (θh n ω) - φ θ₀)) atTop
      (L.map fun h => φ' (h + θ')) := by
  have := WeakConv.isProbabilityMeasure hconv
  have h1 := weakConv_add_const hconv (Y := fun n _ => r n • (θs n - θ₀)) (c := θ')
    (tendsto_measure_dist_const_lt μ hlim)
  have e : (fun n (ω : Ω n) => r n • (θh n ω - θ₀)) =
      fun n ω => r n • (θh n ω - θs n) + r n • (θs n - θ₀) := by
    funext n ω; rw [← smul_add, sub_add_sub_cancel]
  rw [← e] at h1
  have h2 := hφ.weakConv_map hφ' hr hθh h1 hcpt
  rwa [Measure.map_map hφ'.measurable (measurable_add_const θ')] at h2

/-- **Lemma 3.1** (Fang and Santos (2019), p. 394; Lemma S.1.1, Supplementary Appendix p. 2,
proof pp. 3–4): under local data laws `μ_n` (the paper's `P^n_{λ/√n}`), if `r_n(θ̂_n − θ_n) ⇝ G₀`
(Assumption 5 (ii)), `θ_n ∈ D_φ` and `r_n(θ_n − θ₀) → θ' ∈ D₀` (Assumption 5 (i)), then
`r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(G₀ + θ') − φ'(θ')` (display (30)).

The library's model: `μ_n` is the law of the data under the local alternative, on an arbitrary
`Ω_n`; no i.i.d. structure, path, score or contiguity is used, which covers the paper's
Assumption S.1 (dependent data) as well. Instead of contiguity (used by the paper only for
(S.7)–(S.8) and (S.10)), the proof uses the delta method directly under `μ_n`, and asks
(`hcpt`) that the law of `G₀ + θ'` be concentrated on compacts inside `D₀`; see
`HadamardDirDiff.weakConv_local_center`. Assumption 1 is used with `φ'` continuous on `D`. -/
theorem HadamardDirDiff.weakConv_local (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv μ (fun n ω => r n • (φ (θh n ω) - φ (θs n))) atTop
      (L.map fun h => φ' (h + θ') - φ' θ') := by
  have := WeakConv.isProbabilityMeasure hconv
  have h1 := hφ.weakConv_local_center hφ' hr hlim hθh hconv hcpt
  have h2 := weakConv_add_const h1 (Y := fun n _ => -(r n • (φ (θs n) - φ θ₀)))
    (c := -φ' θ') (tendsto_measure_dist_const_lt μ
      (hφ.tendsto_smul_sub_local hr hθs hθ' hlim).neg)
  have e : (fun n (ω : Ω n) => r n • (φ (θh n ω) - φ (θs n))) =
      fun n ω => r n • (φ (θh n ω) - φ θ₀) + -(r n • (φ (θs n) - φ θ₀)) := by
    funext n ω; rw [← smul_neg, ← smul_add, neg_sub, sub_add_sub_cancel]
  rw [e]
  have hm : Measurable fun h => φ' (h + θ') := hφ'.measurable.comp (measurable_add_const θ')
  rwa [Measure.map_map (g := fun x => x + -φ' θ') (f := fun h => φ' (h + θ'))
      (measurable_add_const _) hm,
    show ((fun x => x + -φ' θ') ∘ fun h => φ' (h + θ')) = fun h => φ' (h + θ') - φ' θ' from
      funext fun h => (sub_eq_add_neg _ _).symm] at h2

end LocalLimit

section Rejection

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- `Ioi c` is the increasing union of `Ioi (c + 1/(m+1))`, so `M(Ioi (c + 1/(m+1))) → M(Ioi c)`. -/
theorem tendsto_measure_Ioi_add_inv (M : Measure ℝ) (c : ℝ) :
    Tendsto (fun m : ℕ => M (Ioi (c + 1 / ((m : ℝ) + 1)))) atTop (𝓝 (M (Ioi c))) := by
  have hmono : Monotone fun m : ℕ => Ioi (c + 1 / ((m : ℝ) + 1)) := by
    intro m k hmk x hx
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmk
    exact lt_of_le_of_lt (add_le_add_right this c) (show c + 1 / ((m : ℝ) + 1) < x from hx)
  have hU : (⋃ m : ℕ, Ioi (c + 1 / ((m : ℝ) + 1))) = Ioi c := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨m, hm⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨m, by linarith⟩
  have := tendsto_measure_iUnion_atTop (μ := M) hmono
  rwa [hU] at this

/-- `Ici c` is the decreasing intersection of `Ici (c − 1/(m+1))`, so for a finite measure
`M(Ici (c − 1/(m+1))) → M(Ici c)`. -/
theorem tendsto_measure_Ici_sub_inv (M : Measure ℝ) [IsFiniteMeasure M] (c : ℝ) :
    Tendsto (fun m : ℕ => M (Ici (c - 1 / ((m : ℝ) + 1)))) atTop (𝓝 (M (Ici c))) := by
  have hanti : Antitone fun m : ℕ => Ici (c - 1 / ((m : ℝ) + 1)) := by
    intro m k hmk x hx
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmk
    exact le_trans (by linarith) (show c - 1 / ((k : ℝ) + 1) ≤ x from hx)
  have hI : (⋂ m : ℕ, Ici (c - 1 / ((m : ℝ) + 1))) = Ici c := by
    ext x
    simp only [mem_iInter, mem_Ici]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := hx m
      linarith
    · intro hx m
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
  have := tendsto_measure_iInter_atTop (μ := M)
    (fun m => measurableSet_Ici.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rwa [hI] at this

/-- **Rejection probabilities with a consistent critical value, lower bound** (the step (S.17) of
Fang and Santos (2019), Supplementary Appendix p. 5, through the portmanteau theorem for open
sets and Slutsky's lemma): if the real statistics `T_n ⇝ M` and the critical values `ĉ_n → c` in
outer probability, then `liminf P*(T_n > ĉ_n) ≥ M((c, ∞))`. No measurability is needed. -/
theorem WeakConv.measure_Ioi_le_liminf_measure_lt {T : ∀ n, Ω n → ℝ} {M : Measure ℝ}
    [IsProbabilityMeasure M] (hT : WeakConv μ T atTop M) {ch : ∀ n, Ω n → ℝ} {c : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |ch n ω - c|}) atTop (𝓝 0)) :
    M (Ioi c) ≤ liminf (fun n => μ n {ω | ch n ω < T n ω}) atTop := by
  have key : ∀ m : ℕ, M (Ioi (c + 1 / ((m : ℝ) + 1))) ≤
      liminf (fun n => μ n {ω | ch n ω < T n ω}) atTop := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1) with hεdef
    have hε : 0 < ε := Nat.one_div_pos_of_nat
    refine (hT.le_liminf_one_sub_measure_of_isOpen (isOpen_Ioi (a := c + ε))).trans ?_
    rw [← ENNReal.liminf_add_of_right_tendsto_zero (hc ε hε)
      (fun n => μ n {ω | ch n ω < T n ω})]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    rw [Pi.add_apply, tsub_le_iff_right]
    have hcov : (univ : Set (Ω n)) ⊆ ({ω | ch n ω < T n ω} ∪ {ω | ε < |ch n ω - c|}) ∪
        {ω | T n ω ∉ Ioi (c + ε)} := by
      intro ω _
      by_cases h1 : T n ω ∈ Ioi (c + ε)
      · by_cases h2 : ε < |ch n ω - c|
        · exact Or.inl (Or.inr h2)
        · refine Or.inl (Or.inl ?_)
          have h1' : c + ε < T n ω := h1
          have := (abs_le.1 (not_lt.1 h2)).2
          show ch n ω < T n ω
          linarith
      · exact Or.inr h1
    calc (1 : ℝ≥0∞) = μ n univ := measure_univ.symm
      _ ≤ μ n (({ω | ch n ω < T n ω} ∪ {ω | ε < |ch n ω - c|}) ∪
          {ω | T n ω ∉ Ioi (c + ε)}) := measure_mono hcov
      _ ≤ μ n {ω | ch n ω < T n ω} + μ n {ω | ε < |ch n ω - c|} +
          μ n {ω | T n ω ∉ Ioi (c + ε)} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
  exact le_of_tendsto' (tendsto_measure_Ioi_add_inv M c) key

/-- **Rejection probabilities with a consistent critical value, upper bound** (the equality case
of (S.17) of Fang and Santos (2019), Supplementary Appendix p. 5, through the portmanteau
theorem for closed sets): if `T_n ⇝ M` and `ĉ_n → c` in outer probability, then
`limsup P*(T_n > ĉ_n) ≤ M([c, ∞))`. -/
theorem WeakConv.limsup_measure_lt_le_measure_Ici {T : ∀ n, Ω n → ℝ} {M : Measure ℝ}
    [IsProbabilityMeasure M] (hT : WeakConv μ T atTop M) {ch : ∀ n, Ω n → ℝ} {c : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |ch n ω - c|}) atTop (𝓝 0)) :
    limsup (fun n => μ n {ω | ch n ω < T n ω}) atTop ≤ M (Ici c) := by
  have key : ∀ m : ℕ, limsup (fun n => μ n {ω | ch n ω < T n ω}) atTop ≤
      M (Ici (c - 1 / ((m : ℝ) + 1))) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1) with hεdef
    have hε : 0 < ε := Nat.one_div_pos_of_nat
    refine le_trans ?_ (hT.limsup_measure_le_of_isClosed (isClosed_Ici (a := c - ε)))
    rw [← ENNReal.limsup_add_of_right_tendsto_zero (hc ε hε)
      (fun n => μ n {ω | T n ω ∈ Ici (c - ε)})]
    refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    rw [Pi.add_apply]
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    change ch n ω < T n ω at hω
    by_cases h2 : ε < |ch n ω - c|
    · exact Or.inr h2
    · refine Or.inl ?_
      have := (abs_le.1 (not_lt.1 h2)).1
      show c - ε ≤ T n ω
      linarith
  exact ge_of_tendsto' (tendsto_measure_Ici_sub_inv M c) key

/-- The two bounds coincide when `c` is a continuity point of the limit cdf (`M{c} = 0`), so
`P*(T_n > ĉ_n) → M((c, ∞))`. -/
theorem WeakConv.tendsto_measure_lt {T : ∀ n, Ω n → ℝ} {M : Measure ℝ} [IsProbabilityMeasure M]
    (hT : WeakConv μ T atTop M) {ch : ∀ n, Ω n → ℝ} {c : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |ch n ω - c|}) atTop (𝓝 0))
    (hMc : M {c} = 0) :
    Tendsto (fun n => μ n {ω | ch n ω < T n ω}) atTop (𝓝 (M (Ioi c))) := by
  have hIci : M (Ici c) = M (Ioi c) :=
    measure_congr (Ioi_ae_eq_Ici' hMc).symm
  exact tendsto_of_le_liminf_of_limsup_le (hT.measure_Ioi_le_liminf_measure_lt hc)
    (hIci ▸ hT.limsup_measure_lt_le_measure_Ici hc)

end Rejection

section Quantile

/-- A bounded-Lipschitz bound on probabilities of closed sets: for probability measures `ν, M` on
a metric space, a closed `F` and `0 < t ≤ 1`, `ν(F) ≤ M(F^t) + d_BL(ν, M)/t`, with `F^t` the open
`t`-enlargement. (Test function `y ↦ max(t − d(y, F), 0)`, which lies in `BL₁`.) -/
theorem measureReal_le_measureReal_thickening_add_dBL {B : Type*} [PseudoMetricSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] (ν M : Measure B) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure M] {F : Set B} (hF : IsClosed F) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ν.real F ≤ M.real (thickening t F) + dBL ν M / t := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [thickening_empty, measureReal_empty, zero_add]
    exact div_nonneg (dBL_nonneg _ _) ht0.le
  set f : B → ℝ := fun y => max (t - infDist y F) 0 with hfdef
  have hf0 : ∀ y, 0 ≤ f y := fun y => le_max_right _ _
  have hft : ∀ y, f y ≤ t := fun y => max_le (by linarith [infDist_nonneg (x := y) (s := F)])
    ht0.le
  have hfBL : f ∈ BL1 B := by
    refine ⟨fun y => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [abs_of_nonneg (hf0 y)]; exact (hft y).trans ht1
    · rw [Real.dist_eq]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have := (lipschitz_infDist_pt F).dist_le_mul x y
      rw [Real.dist_eq] at this
      simp only [NNReal.coe_one, one_mul] at this ⊢
      rw [show t - infDist x F - (t - infDist y F) = -(infDist x F - infDist y F) by ring,
        abs_neg]
      exact this
  have hfi : ∀ ρ : Measure B, [IsProbabilityMeasure ρ] → Integrable f ρ := fun ρ _ =>
    (BL1.toBCF hfBL).integrable ρ
  have h1 : t * ν.real F ≤ ∫ y, f y ∂ν := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const t hF.measurableSet]
    refine integral_mono ((integrable_const t).indicator hF.measurableSet) (hfi ν) fun y => ?_
    by_cases hy : y ∈ F
    · rw [indicator_of_mem hy, hfdef]
      simp only [infDist_zero_of_mem hy, sub_zero]
      exact le_max_left _ _
    · rw [indicator_of_notMem hy]; exact hf0 y
  have h2 : ∫ y, f y ∂M ≤ t * M.real (thickening t F) := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const t isOpen_thickening.measurableSet]
    refine integral_mono (hfi M) ((integrable_const t).indicator
      isOpen_thickening.measurableSet) fun y => ?_
    by_cases hy : y ∈ thickening t F
    · rw [indicator_of_mem hy]; exact hft y
    · rw [indicator_of_notMem hy]
      rw [mem_thickening_iff_infDist_lt hne, not_lt] at hy
      exact (max_eq_right (by linarith)).le
  have h3 := (abs_le.1 (abs_integral_sub_le_dBL (μ := ν) (ν := M) hfBL)).2
  have key : t * ν.real F ≤ t * (M.real (thickening t F) + dBL ν M / t) := by
    rw [mul_add, mul_div_cancel₀ _ ht0.ne']
    linarith
  exact le_of_mul_le_mul_left key ht0

/-- **Consistency of the quantile, deterministic core** (the step (S.13) of Fang and Santos (2019),
Supplementary Appendix p. 4): every probability `ν` on `ℝ` with
`d_BL(ν, M) < min(ε/2, 1) · min(p − F(c − ε/2), F(c + ε/2) − p)`, `F` the cdf of `M`, has its
`p`-quantile `genInv F_ν p` within `ε` of `c`. (The bound is positive exactly when
`F(c − ε/2) < p < F(c + ε/2)`.) -/
theorem abs_genInv_measureReal_Iic_sub_le {ν M : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure M] {p c ε : ℝ} (hε : 0 < ε)
    (hd : dBL ν M < min (ε / 2) 1 *
      min (p - M.real (Iic (c - ε / 2))) (M.real (Iic (c + ε / 2)) - p)) :
    |genInv (fun x => ν.real (Iic x)) p - c| ≤ ε := by
  set t : ℝ := min (ε / 2) 1 with htdef
  have ht0 : 0 < t := lt_min (by positivity) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t ≤ ε / 2 := min_le_left _ _
  set g : ℝ := min (p - M.real (Iic (c - ε / 2))) (M.real (Iic (c + ε / 2)) - p) with hgdef
  have hdt : dBL ν M / t < g := by rw [div_lt_iff₀ ht0]; linarith
  have hg1 : g ≤ p - M.real (Iic (c - ε / 2)) := min_le_left _ _
  have hg2 : g ≤ M.real (Iic (c + ε / 2)) - p := min_le_right _ _
  -- below `c − ε` the cdf of `ν` is below `p`
  have hbelow : ∀ x, x < c - ε → ν.real (Iic x) < p := by
    intro x hx
    have h := measureReal_le_measureReal_thickening_add_dBL ν M (isClosed_Iic (a := x)) ht0 ht1
    have hsub : thickening t (Iic x) ⊆ Iic (c - ε / 2) := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hy
      rw [Real.dist_eq] at hyz
      have := (abs_lt.1 hyz).2
      show y ≤ c - ε / 2
      linarith [show z ≤ x from hz]
    have := measureReal_mono (μ := M) hsub
    linarith
  -- at `c + ε` the cdf of `ν` is at least `p`
  have habove : p ≤ ν.real (Iic (c + ε)) := by
    have h := measureReal_le_measureReal_thickening_add_dBL M ν
      (isClosed_Iic (a := c + ε / 2)) ht0 ht1
    rw [dBL_comm] at h
    have hsub : thickening t (Iic (c + ε / 2)) ⊆ Iic (c + ε) := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hy
      rw [Real.dist_eq] at hyz
      have := (abs_lt.1 hyz).2
      show y ≤ c + ε
      linarith [show z ≤ c + ε / 2 from hz]
    have := measureReal_mono (μ := ν) hsub
    linarith
  have hle := genInv_le (genInv_bddBelow_of_lt hbelow) habove
  have hge := le_genInv ⟨_, habove⟩ hbelow
  rw [abs_le]
  constructor <;> linarith

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Consistency of bootstrap quantiles** (the first half of the proof of Theorem S.1.1 of Fang
and Santos (2019), Supplementary Appendix p. 4, display (S.13)): if the conditional laws
`ν_n(ω)` are consistent for `M` in the bounded Lipschitz distance in outer probability, and the
cdf `F` of `M` is strictly increasing through the level `p` at `c` (`F(c − ε) < p < F(c + ε)`
for every `ε > 0`, i.e. `c` is the unique `p`-quantile of `M`), then the `p`-quantiles
`ĉ_n = genInv F_{ν_n} p` converge to `c` in outer probability.

Generality. Continuity of `F` at `c` (assumed in the paper) is not needed, and the conditional
laws are arbitrary probability measures (for all large `n` and all data points). The paper's
proof passes through convergence of the bootstrap cdf at continuity points (Lemma 10.11 of
Kosorok (2008)); here the quantile is controlled directly through `d_BL`
(`abs_genInv_measureReal_Iic_sub_le`). -/
theorem tendsto_measure_abs_genInv_sub {ν : ∀ n, Ω n → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∀ ω, IsProbabilityMeasure (ν n ω)) {M : Measure ℝ}
    [IsProbabilityMeasure M] {p c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → M.real (Iic (c - ε)) < p ∧ p < M.real (Iic (c + ε)))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (ν n ω) M}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω |
      ε < |genInv (fun x => (ν n ω).real (Iic x)) p - c|}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨hlo, hhi⟩ := hq (ε / 2 / 2) (by positivity)
  set δ : ℝ := min (ε / 2 / 2) 1 * min (p - M.real (Iic (c - ε / 2 / 2)))
    (M.real (Iic (c + ε / 2 / 2)) - p) with hδdef
  have hδ : 0 < δ := mul_pos (lt_min (by positivity) one_pos)
    (lt_min (by linarith) (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hboot (δ / 2)
    (by positivity)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hν] with n hn
  refine measure_mono fun ω hω => ?_
  have := hn ω
  by_contra hcon
  have hle := abs_genInv_measureReal_Iic_sub_le (ν := ν n ω) (M := M) (p := p) (c := c)
    (ε := ε / 2) (by positivity) (by
      have : dBL (ν n ω) M ≤ δ / 2 := not_lt.1 hcon
      linarith)
  have : ε < |genInv (fun x => (ν n ω).real (Iic x)) p - c| := hω
  linarith

end Quantile

/-- A law concentrated on compacts inside `D₀` gives `D₀ᶜ` (outer) measure zero. -/
theorem measure_compl_eq_zero_of_isCompact_subset {D : Type*} [TopologicalSpace D]
    [MeasurableSpace D] {L : Measure D} {D₀ : Set D}
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    L D₀ᶜ = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨K, -, hKD, hLK⟩ := hcpt ε hε
  rw [zero_add]
  calc L D₀ᶜ ≤ L Kᶜ := measure_mono (compl_subset_compl.2 hKD)
    _ ≤ ENNReal.ofReal ε := hLK
    _ = ε := ENNReal.ofReal_coe_nnreal

section Theorem33

/-- If the cdf `F` of a probability measure `M` on `ℝ` satisfies `F(c − ε) < p < F(c + ε)` for
every `ε > 0` and is continuous at `c` (`M{c} = 0`), then `F(c) = p`, i.e.
`M((c, ∞)) = 1 − p`. (The final equality in (S.18) of Fang and Santos (2019), Supplementary
Appendix p. 5, "by definition of `c_{1−α}`".) -/
theorem measure_Ioi_eq_ofReal_one_sub {M : Measure ℝ} [IsProbabilityMeasure M] {p c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → M.real (Iic (c - ε)) < p ∧ p < M.real (Iic (c + ε)))
    (hMc : M {c} = 0) : M (Ioi c) = ENNReal.ofReal (1 - p) := by
  have hp : 0 ≤ p := measureReal_nonneg.trans (hq 1 one_pos).1.le
  have hone : (1 : ℝ≥0∞) - ENNReal.ofReal p = ENNReal.ofReal (1 - p) := by
    rw [ENNReal.ofReal_sub _ hp, ENNReal.ofReal_one]
  have hIci : M (Ici c) = M (Ioi c) :=
    measure_congr (Ioi_ae_eq_Ici' hMc).symm
  refine le_antisymm (le_of_tendsto' (tendsto_measure_Ioi_add_inv M c) fun m => ?_)
    (hIci ▸ ge_of_tendsto' (tendsto_measure_Ici_sub_inv M c) fun m => ?_)
  · have h := (hq (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat).2
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← hone]
    refine tsub_le_tsub_left ?_ 1
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h.le
  · have h := (hq (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat).1
    rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, ← hone]
    refine tsub_le_tsub_left ?_ 1
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono Iio_subset_Iic_self).trans h.le)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → ℝ}

/-- **Theorem 3.3** (Fang and Santos (2019), pp. 394–395, display (32); Theorem S.1.1,
Supplementary Appendix p. 3, proof pp. 4–5), in the library's model. Test of
`H₀ : φ(θ(P)) ≤ 0` by `r_n φ(θ̂_n)` with the critical value
`ĉ_{1−α} = inf {c : P(φ̂'_n(r_n(θ̂*_n − θ̂_n)) ≤ c | data) ≥ 1 − α}` (p. 394), here
`ĉ_n(ω) = genInv F̂_{n,ω} (1 − α)` with `F̂_{n,ω}` the cdf of the conditional law
`ξ_n ∘ (w ↦ φ̂'_n(ω, G*_n(ω, w)))⁻¹` of the derivative bootstrap. Under local data laws `μ_n`
(the paper's `P^n_{λ/√n}`):

* Assumption 1: `φ` Hadamard directionally differentiable at `θ₀` tangentially to `D₀`, `φ'`
  continuous on `D`, and `φ(θ₀) = 0`;
* Assumption 5: `r_n(θ_n − θ₀) → θ'` (here `θ_n ∈ D_φ` and `θ' ∈ D₀` are not needed), `θ̂_n ∈ D_φ`,
  `r_n(θ̂_n − θ_n) ⇝ G₀ ∼ L` under `μ_n`, `L` concentrated on compacts inside `D₀` (`hcpt`), and
  the law of `G₀ + θ'` too (`hcptθ`, see `HadamardDirDiff.weakConv_local_center`);
* Assumption 3 (ii) under `μ_n`: `P*(d_BL(ξ_n ∘ G*_n(ω, ·)⁻¹, L) > ε) → 0`, with the
  measurability in the weights of `tendsto_measure_dBL_derivBootstrap_weights`;
* Assumption 4 under `μ_n` (`hA4`);
* the cdf `F` of `φ'(G₀)` satisfies `F(c − ε) < 1 − α < F(c + ε)` for every `ε > 0`
  ("increasing at its `1 − α` quantile `c`").

Then `liminf P*(r_n φ(θ̂_n) > ĉ_n) ≥ P(φ'(G₀ + θ') > c)` (which implies (32), stated there with
`limsup`) and `limsup P*(r_n φ(θ̂_n) > ĉ_n) ≤ P(φ'(G₀ + θ') ≥ c)`.

Generality and deviations. Continuity of `F` at `c` is not needed for these bounds (it enters
only in part (ii), `HadamardDirDiff.tendsto_rejection_local_zero`). The bootstrap may use any
weights (`_weights` model of `Literature/FangSantosBootstrap.lean`), `φ̂'_n` and `G*_n` are
arbitrary maps, and the data need not be i.i.d.: the local laws `μ_n` are arbitrary. The paper
uses Assumptions 3 and 4 under the local laws implicitly (the proof of (S.12)–(S.13) applies
Theorem 3.2 under the local laws); here they are explicit hypotheses under `μ_n`, contiguity
is not used, and probabilities are outer probabilities. -/
theorem HadamardDirDiff.rejection_local (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} {θ' : D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hcptθ : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent μ φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε))) :
    (L.map fun h => φ' (h + θ')) (Ioi c) ≤ liminf (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ∧
    limsup (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ≤ (L.map fun h => φ' (h + θ')) (Ici c) := by
  have := WeakConv.isProbabilityMeasure hconv
  have hT := hφ.weakConv_local_center hφ' hr hlim hθh hconv hcptθ
  have e : (fun n (ω : Ω n) => r n • (φ (θh n ω) - φ θ₀)) = fun n ω => r n * φ (θh n ω) := by
    funext n ω; rw [hφ0, sub_zero, smul_eq_mul]
  rw [e] at hT
  have hb := tendsto_measure_dBL_derivBootstrap_weights hφ' hGm hφm hcpt hboot hA4
  have hc := tendsto_measure_abs_genInv_sub (μ := μ)
    (ν := fun n ω => (ξ n).map fun w => φh n ω (Gs n ω w))
    (Eventually.of_forall fun n ω => inferInstance) hq hb
  exact ⟨hT.measure_Ioi_le_liminf_measure_lt hc, hT.limsup_measure_lt_le_measure_Ici hc⟩

/-- **Theorem 3.3 (i)** (Fang and Santos (2019), p. 395; Remark 3.6, p. 396, display (35)): if
moreover `c` is a continuity point of the cdf of `φ'(G₀ + θ')`, the rejection probability converges:
`P*(r_n φ(θ̂_n) > ĉ_n) → P(φ'(G₀ + θ') > c)`. Hypotheses as in
`HadamardDirDiff.rejection_local`. -/
theorem HadamardDirDiff.tendsto_rejection_local (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} {θ' : D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hcptθ : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent μ φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε)))
    (hcont : (L.map fun h => φ' (h + θ')) {c} = 0) :
    Tendsto (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop (𝓝 ((L.map fun h => φ' (h + θ')) (Ioi c))) := by
  have := WeakConv.isProbabilityMeasure hconv
  obtain ⟨h1, h2⟩ := hφ.rejection_local hφ' hφ0 hr hlim hθh hconv hcpt hcptθ hGm hφm hboot
    hA4 hq
  have hIci : (L.map fun h => φ' (h + θ')) (Ici c) = (L.map fun h => φ' (h + θ')) (Ioi c) :=
    measure_congr (Ioi_ae_eq_Ici' hcont).symm
  exact tendsto_of_le_liminf_of_limsup_le h1 (hIci ▸ h2)

/-- **Theorem 3.3 (ii)** (Fang and Santos (2019), p. 395; (S.18), Supplementary Appendix p. 5):
at `λ = 0`, i.e. when `r_n(θ_n − θ₀) → 0`, and if the cdf of `φ'(G₀)` is continuous at `c`, the
rejection probability tends to `α`. Hypotheses otherwise as in
`HadamardDirDiff.rejection_local`, with `θ' = 0`. -/
theorem HadamardDirDiff.tendsto_rejection_local_zero (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 0))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent μ φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε)))
    (hcont : (L.map φ') {c} = 0) :
    Tendsto (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have := WeakConv.isProbabilityMeasure hconv
  have e : (L.map fun h => φ' (h + 0)) = L.map φ' := by simp only [add_zero]
  have hcptθ : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + (0 : D)) Kᶜ ≤ ENNReal.ofReal η := by
    simpa only [add_zero, Measure.map_id'] using hcpt
  have h := hφ.tendsto_rejection_local hφ' hφ0 hr hlim hθh hconv hcpt hcptθ hGm hφm hboot hA4
    hq (by rw [e]; exact hcont)
  rwa [e, measure_Ioi_eq_ofReal_one_sub hq hcont, sub_sub_cancel] at h

/-- **Corollary 3.2** (Fang and Santos (2019), p. 396; Corollary S.1.1, Supplementary Appendix
p. 3, proof pp. 5–6): local size control under convexity. If, in addition to the hypotheses of
`HadamardDirDiff.rejection_local`, `D₀` is convex, `φ'` is convex on `D₀` and homogeneous
(`φ'(2h) = 2φ'(h)` on `D₀`), the cdf of `φ'(G₀)` is continuous at `c`, and the local parameters
satisfy the null, `φ(θ_n) ≤ 0` with `θ_n ∈ D_φ` for all large `n`, then
`limsup P*(r_n φ(θ̂_n) > ĉ_n) ≤ α`.

Generality. Gaussianity of `G₀` is **not** needed. The paper uses it (with Theorem 11.1 of
Davydov et al. (1998)) to show that the cdf of `φ'(G₀ + θ')` is continuous at `c`, and then
bounds `P(φ'(G₀ + θ') > c)`. Here the upper bound `P(φ'(G₀ + θ') ≥ c)` of
`HadamardDirDiff.rejection_local` is compared directly with `P(φ'(G₀) ≥ c) = α`, through the
least-favourability argument (S.21)–(S.23) (`ConvexOn.measure_le_add_le`, and footnote 10
through `HadamardDirDiff.tendsto_smul_sub_local`); continuity is needed only at `c` for `φ'(G₀)`,
as in
Theorem 3.3. The equality in (S.4) is not asserted; it holds when `c` is also a continuity point
of the cdf of `φ'(G₀ + θ')` (`HadamardDirDiff.tendsto_rejection_local`). The hypothesis `hhom`
concerns `2h`, which for the derivative is meaningful when `D₀` is closed under doubling;
`HadamardDirDiff.limsup_rejection_local_le_of_cone` derives it from `2D₀ ⊆ D₀` and the domain
condition of `HadamardDirDiff.map_smul_of_pos`. -/
theorem HadamardDirDiff.limsup_rejection_local_le (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) (hnull : ∀ᶠ n in atTop, φ (θs n) ≤ 0)
    {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hcptθ : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent μ φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε)))
    (hcont : (L.map φ') {c} = 0) (hcvx : ConvexOn ℝ D₀ φ')
    (hhom : ∀ x ∈ D₀, φ' ((2 : ℝ) • x) = 2 * φ' x) :
    limsup (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ≤ ENNReal.ofReal α := by
  have := WeakConv.isProbabilityMeasure hconv
  have h2 := (hφ.rejection_local hφ' hφ0 hr hlim hθh hconv hcpt hcptθ hGm hφm hboot hA4
    hq).2
  refine h2.trans ?_
  -- footnote 10: `φ'(θ') = lim r_n(φ(θ_n) − φ(θ₀)) ≤ 0`
  have hθ'0 : φ' θ' ≤ 0 := by
    refine le_of_tendsto (hφ.tendsto_smul_sub_local hr hθs hθ' hlim) ?_
    filter_upwards [hnull, hr.eventually_gt_atTop 0] with n hn hrn
    rw [hφ0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hrn.le hn
  have hm : Measurable fun h => φ' (h + θ') := hφ'.measurable.comp (measurable_add_const θ')
  have hIci : (L.map φ') (Ici c) = (L.map φ') (Ioi c) :=
    measure_congr (Ioi_ae_eq_Ici' hcont).symm
  calc (L.map fun h => φ' (h + θ')) (Ici c) = L {h | c ≤ φ' (h + θ')} := by
        rw [Measure.map_apply hm measurableSet_Ici]; rfl
    _ ≤ L {h | c ≤ φ' h} := ConvexOn.measure_le_add_le hcvx hhom hθ' hθ'0
        (measure_compl_eq_zero_of_isCompact_subset hcpt) c
    _ = (L.map φ') (Ici c) := by
        rw [Measure.map_apply hφ'.measurable measurableSet_Ici]; rfl
    _ = ENNReal.ofReal α := by rw [hIci, measure_Ioi_eq_ofReal_one_sub hq hcont, sub_sub_cancel]

/-- **Corollary 3.2** (Fang and Santos (2019), p. 396), with homogeneity derived: as
`HadamardDirDiff.limsup_rejection_local_le`, with `hhom` replaced by `D₀` closed under doubling
(`2D₀ ⊆ D₀`, e.g. `D₀` a convex cone) and the domain condition `θ₀ + t h ∈ D_φ` for small
`t > 0` and `h ∈ D₀` of `HadamardDirDiff.map_smul_of_pos` (e.g. `D_φ = D`). -/
theorem HadamardDirDiff.limsup_rejection_local_le_of_cone (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') (hφ0 : φ θ₀ = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → D} (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) (hnull : ∀ᶠ n in atTop, φ (θs n) ≤ 0)
    {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hcptθ : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D} {φh : ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent μ φh φ' D₀) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map φ').real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map φ').real (Iic (c + ε)))
    (hcont : (L.map φ') {c} = 0) (hcvx : ConvexOn ℝ D₀ φ')
    (hcone : ∀ x ∈ D₀, (2 : ℝ) • x ∈ D₀)
    (hdomD : ∀ x ∈ D₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), θ₀ + t • x ∈ Dφ) :
    limsup (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * φ (θh n ω)}) atTop ≤ ENNReal.ofReal α :=
  hφ.limsup_rejection_local_le hφ' hφ0 hr hθs hnull hθ' hlim hθh hconv hcpt hcptθ hGm hφm
    hboot hA4 hq hcont hcvx fun x hx => by
      have := hφ.map_smul_of_pos two_pos hx (hcone x hx) (hdomD x hx)
      rwa [smul_eq_mul] at this

end Theorem33

section Corollary31

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian images under maps linear on a subspace** (the step "Lemma 2.2.2 in Bogachev
(1998)" in the proof of Corollary 3.1 of Fang and Santos (2019), Supplementary Appendix p. 9):
if `L` is Gaussian (Mathlib's `IsGaussian`), concentrated on a subspace `D₀`, and `φ'` is
continuous on `D` and linear on `D₀`, then `L ∘ φ'⁻¹` is Gaussian. Generalizes
`isGaussian_map_derivative` (a continuous linear map on all of `D`). Proof: for `e ∈ E*`,
`e ∘ φ'` is a continuous linear functional on `D₀`; a Hahn–Banach extension `ℓ ∈ D*` agrees
with it `L`-a.e., and `L ∘ ℓ⁻¹` is normal. -/
theorem isGaussian_map_of_isLinearOn (L : Measure D) [IsGaussian L] {D₀ : Submodule ℝ D}
    {φ' : D → E} (hφ' : Continuous φ') (hlin : IsLinearOn φ' D₀) (hL : L (D₀ : Set D)ᶜ = 0) :
    IsGaussian (L.map φ') := by
  refine isGaussian_of_map_eq_gaussianReal fun e => ?_
  let g : D₀ →L[ℝ] ℝ :=
    { toFun := fun x => e (φ' x)
      map_add' := fun x y => by
        simp only [Submodule.coe_add, hlin.1 x x.2 y y.2, map_add]
      map_smul' := fun c x => by
        simp only [Submodule.coe_smul, hlin.2 c x x.2, map_smul, smul_eq_mul, RingHom.id_apply]
      cont := e.continuous.comp (hφ'.comp continuous_subtypeVal) }
  obtain ⟨ℓ, hℓ, -⟩ := exists_extension_norm_eq D₀ g
  refine ⟨L[ℓ], Var[ℓ; L].toNNReal, ?_⟩
  rw [Measure.map_map e.continuous.measurable hφ'.measurable]
  have heq : L.map (e ∘ φ') = L.map ℓ := by
    refine Measure.map_congr (measure_mono_null ?_ hL)
    intro x hx hD
    exact hx (hℓ ⟨x, hD⟩).symm
  rw [heq]
  exact IsGaussian.map_eq_gaussianReal ℓ

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Corollary 3.1** (Fang and Santos (2019), p. 388; proof in the Supplementary Appendix p. 9),
with the Gaussian step of Theorem 3.1 as the explicit hypothesis `hGauss` (as in
`HadamardDirDiff.standardBootstrap_iff_hadamardDiff`): if `G₀ ∼ L` is Gaussian and the limit
law `L ∘ φ'⁻¹` of `r_n(φ(θ̂_n) − φ(θ₀))` is not Gaussian, then the standard bootstrap is
inconsistent. Proof: consistency would force `φ'` linear on `D₀`
(`HadamardDirDiff.standardBootstrap_iff_hadamardDiff`), and then `L ∘ φ'⁻¹` is Gaussian
(`isGaussian_map_of_isLinearOn`). Model: uniform bootstrap weights, as in Theorem 3.1. -/
theorem HadamardDirDiff.not_standardBootstrap_of_not_isGaussian {φ : D → E} {Dφ : Set D}
    {P : D} {D₀ : Submodule ℝ D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → Type*}
    [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {Pn : ∀ n, Ω n → D}
    {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ) (hPh : ∀ n ω w, Ph n ω w ∈ Dφ)
    {L : Measure D} [IsGaussian L]
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hGauss : (∀ a ∈ D₀, (∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) →
      L.map (fun h => φ' (h + a) - φ' a) = L.map φ') → IsLinearOn φ' D₀)
    (hnot : ¬ IsGaussian (L.map φ')) :
    ¬ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  fun hstd => hnot (isGaussian_map_of_isLinearOn L hφ'
    ((hφ.standardBootstrap_iff_hadamardDiff hφ' hr hPn hPh hconv hcpt hboot hGauss).2
      hstd).isLinearOn (measure_compl_eq_zero_of_isCompact_subset hcpt))

end Corollary31

section Examples

/-- **Example 2.1 (cont.), display (36)** (Fang and Santos (2019), p. 396), in general form: for
`φ(θ) = max{θ, 0}` at `θ₀ = 0`, if `r_n(θ̂_n − θ_n) ⇝ L` and `r_n θ_n → λ`, then
`r_n(max{θ̂_n, 0} − max{θ_n, 0}) ⇝ max{G₀ + λ, 0} − max{λ, 0}`, `G₀ ∼ L` (the case
`θ(P_{λ/√n}) = λ/√n`, `r_n = √n` of the paper; any rate, any local laws). -/
theorem weakConv_local_max_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θs : ℕ → ℝ} {lam : ℝ}
    (hlim : Tendsto (fun n => r n * θs n) atTop (𝓝 lam)) {θh : ∀ n, Ω n → ℝ} {L : Measure ℝ}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L) :
    WeakConv μ (fun n ω => r n • (max (θh n ω) 0 - max (θs n) 0)) atTop
      (L.map fun h => max (h + lam) 0 - max lam 0) := by
  have := WeakConv.isProbabilityMeasure hconv
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  exact hφ.weakConv_local (φ := fun θ : ℝ => max θ 0) (continuous_id.max continuous_const) hr
    (Eventually.of_forall fun _ => trivial) trivial (by simpa only [sub_zero, smul_eq_mul])
    (fun _ _ => trivial) hconv fun η hη =>
      (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun K hK =>
        ⟨hK.1, subset_univ K, hK.2⟩

/-- **Example 2.1 (cont.) and Corollary 3.2** (Fang and Santos (2019), pp. 396–397): for
`φ(θ) = max{θ, 0}` at `θ₀ = 0` (so `φ'(h) = max{h, 0}`, convex and homogeneous), the test that
rejects `H₀ : max{θ, 0} ≤ 0` when `r_n max{θ̂_n, 0}` exceeds the `1 − α` quantile of the
derivative bootstrap controls size locally: along any null sequence (`θ_n ≤ 0` for large `n`) with
`r_n θ_n → λ`, `limsup P*(rejection) ≤ α`, provided the bootstrap and the derivative estimator
are consistent and the cdf of `max{G₀, 0}` is continuous and increasing at `c`. (The paper's
footnote 11: for Gaussian `G₀` this holds iff `α < 1/2` and `Var(G₀) > 0`.) No Gaussianity is
used. -/
theorem limsup_rejection_local_le_max_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θs : ℕ → ℝ} (hnull : ∀ᶠ n in atTop, θs n ≤ 0) {lam : ℝ}
    (hlim : Tendsto (fun n => r n * θs n) atTop (𝓝 lam)) {θh : ∀ n, Ω n → ℝ} {L : Measure ℝ}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → ℝ} {φh : ∀ n, Ω n → ℝ → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => φh n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : DerivEstConsistent μ φh (fun h => max h 0) univ) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε → (L.map fun h => max h 0).real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map fun h => max h 0).real (Iic (c + ε)))
    (hcont : (L.map fun h => max h 0) {c} = 0) :
    limsup (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w => φh n ω (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * max (θh n ω) 0}) atTop ≤ ENNReal.ofReal α := by
  have := WeakConv.isProbabilityMeasure hconv
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hcvx : ConvexOn ℝ univ fun h : ℝ => max h 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hhom : ∀ x ∈ (univ : Set ℝ), max ((2 : ℝ) • x) 0 = 2 * max x 0 := by
    intro x _
    rw [smul_eq_mul]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  exact hφ.limsup_rejection_local_le (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) (by simp) hr (Eventually.of_forall fun _ => trivial)
    (hnull.mono fun n hn => max_le hn le_rfl) trivial (by simpa only [sub_zero, smul_eq_mul])
    (fun _ _ => trivial) hconv
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun K hK =>
      ⟨hK.1, subset_univ K, hK.2⟩)
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun K hK =>
      ⟨hK.1, subset_univ K, hK.2⟩)
    hGm hφm hboot hA4 hq hcont hcvx hhom

/-- A probability law `L` on a Borel space is the weak limit of the identity map under the
constant sequence `μ_n = L`. -/
theorem weakConv_id_of_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (L : Measure X) [IsProbabilityMeasure L] :
    WeakConv (Ω := fun _ : ℕ => X) (fun _ => L) (fun _ ω => ω) atTop L := fun f =>
  tendsto_const_nhds.congr fun _ =>
    (outerExp_eq_integral (isBoundedMap_comp f id) f.continuous.measurable).symm

/-- The cdf of `N(0, 1)` is strictly increasing. -/
theorem measureReal_gaussianReal_Iic_lt {a b : ℝ} (hab : a < b) :
    (gaussianReal 0 1).real (Iic a) < (gaussianReal 0 1).real (Iic b) := by
  have hpos : 0 < gaussianReal 0 1 (Ioc a b) := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  rw [← Iic_union_Ioc_eq_Iic hab.le, measureReal_union (Iic_disjoint_Ioc le_rfl)
    measurableSet_Ioc]
  have : 0 < (gaussianReal 0 1).real (Ioc a b) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  linarith

/-- The preimage of `(−∞, x]` under `h ↦ max{h, 0}`. -/
theorem preimage_max_zero_Iic {x : ℝ} :
    (fun h : ℝ => max h 0) ⁻¹' Iic x = if 0 ≤ x then Iic x else ∅ := by
  ext h
  split_ifs with hx
  · simp [hx]
  · simp only [mem_preimage, mem_Iic, max_le_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun _ => hx

/-- For `G₀ ∼ N(0, 1)` and `c > 0`, the cdf of `max{G₀, 0}` is strictly increasing through
`Φ(c)` at `c`: the quantile hypothesis of Theorem 3.3 with `1 − α = Φ(c)`. -/
theorem measureReal_map_max_zero_gaussianReal_Iic {c α : ℝ} (hc : 0 < c)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic c)) :
    ∀ ε : ℝ, 0 < ε → ((gaussianReal 0 1).map fun h => max h 0).real (Iic (c - ε)) < 1 - α ∧
      1 - α < ((gaussianReal 0 1).map fun h => max h 0).real (Iic (c + ε)) := by
  have hm : Measurable fun h : ℝ => max h 0 := by fun_prop
  have hFc : ∀ x, 0 ≤ x → ((gaussianReal 0 1).map fun h => max h 0).real (Iic x) =
      (gaussianReal 0 1).real (Iic x) := by
    intro x hx
    rw [map_measureReal_apply hm measurableSet_Iic, preimage_max_zero_Iic, ite_eq_left hx]
  intro ε hε
  refine ⟨?_, ?_⟩
  · rw [hα]
    by_cases h0 : 0 ≤ c - ε
    · rw [hFc _ h0]; exact measureReal_gaussianReal_Iic_lt (by linarith)
    · rw [map_measureReal_apply hm measurableSet_Iic, preimage_max_zero_Iic, ite_eq_right h0,
        measureReal_empty]
      exact (measureReal_nonneg (μ := gaussianReal 0 1) (s := Iic (c - 1))).trans_lt
        (measureReal_gaussianReal_Iic_lt (by linarith))
  · rw [hα, hFc _ (by linarith)]; exact measureReal_gaussianReal_Iic_lt (by linarith)

/-- For `G₀ ∼ N(0, 1)` and `c > 0`, `P(max{G₀, 0} = c) = 0`. -/
theorem map_max_zero_gaussianReal_singleton {c : ℝ} (hc : 0 < c) :
    ((gaussianReal 0 1).map fun h => max h 0) {c} = 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  have : (fun h : ℝ => max h 0) ⁻¹' {c} = {c} := by
    ext h
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hh
      rcases le_total h 0 with h' | h'
      · rw [max_eq_right h'] at hh; linarith
      · rwa [max_eq_left h'] at hh
    · rintro rfl; exact max_eq_left hc.le
  rw [this]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

/-- The concrete bootstrap of the examples is exactly consistent: the bootstrap law of
`G*_n(ω, w) = w`, `w ∼ L`, is `L`. -/
theorem tendsto_measure_dBL_map_id_self {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (L : Measure X) [IsProbabilityMeasure L] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {_ω | ε < dBL (L.map fun w : X => w) L}) atTop (𝓝 0) := by
  have h0 : dBL (L.map fun w : X => w) L = 0 := by
    rw [Measure.map_id']; exact (dBL_eq_zero_iff L L).2 rfl
  simp only [h0, not_lt.2 hε.le, ofPred_false, measure_empty, tendsto_const_nhds]

/-- The derivative estimator `φ̂'_n = φ'` satisfies Assumption 4. -/
theorem derivEstConsistent_self {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) (φ' : D → E)
    (D₀ : Set D) : DerivEstConsistent μ (fun _ _ => φ') φ' D₀ := by
  intro K _ _ ε hε η hη
  refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
  simp only [dist_self, not_lt.2 hε.le, and_false, exists_false, ofPred_false,
    measure_empty, zero_le]

/-- **Non-vacuity of Corollary 3.2** (Fang and Santos (2019), Example 2.1 (cont.),
pp. 396–397), a fully concrete instance of `limsup_rejection_local_le_max_zero`: data
`ω ∼ N(0, 1)` (the same law for every `n`), rate `r_n = n + 1`, null local parameters
`θ_n = −1/(n + 1)` (so `λ = −1`), estimator `θ̂_n = θ_n + ω/(n + 1)`, bootstrap draws
`G*_n(ω, w) = w` with `w ∼ N(0, 1)`, derivative estimator `φ̂'_n(h) = max{h, 0}`, and `c > 0`
with `1 − α = Φ(c)`. Every hypothesis of Corollary 3.2 (and so of Theorem 3.3) is discharged;
the conclusion is `limsup P(rejection) ≤ α`. -/
theorem limsup_rejection_max_zero_gaussian_example {c α : ℝ} (hc : 0 < c)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic c)) :
    limsup (fun n : ℕ => gaussianReal 0 1 {ω : ℝ |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        ((n : ℝ) + 1) * max (-1 / ((n : ℝ) + 1) + ω / ((n : ℝ) + 1)) 0}) atTop ≤
      ENNReal.ofReal α := by
  set L : Measure ℝ := gaussianReal 0 1 with hLdef
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hconv : WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => L) (fun n ω =>
      ((n : ℝ) + 1) • ((-1 / ((n : ℝ) + 1) + ω / ((n : ℝ) + 1)) - -1 / ((n : ℝ) + 1)))
      atTop L := by
    have e : (fun (n : ℕ) (ω : ℝ) =>
        ((n : ℝ) + 1) • ((-1 / ((n : ℝ) + 1) + ω / ((n : ℝ) + 1)) - -1 / ((n : ℝ) + 1))) =
        fun _ ω => ω := by
      funext n ω; rw [smul_eq_mul]; field_simp; ring
    rw [e]; exact weakConv_id_of_eq L
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (-1 / ((n : ℝ) + 1))) atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr fun n => by field_simp
  exact limsup_rejection_local_le_max_zero (Ω := fun _ : ℕ => ℝ) (μ := fun _ => L) hr
    (θs := fun n => -1 / ((n : ℝ) + 1))
    (Eventually.of_forall fun n => div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    hlim hconv
    (W := fun _ => ℝ) (ξ := fun _ => L) (Gs := fun _ _ w => w) (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (tendsto_measure_dBL_map_id_self L _) (derivEstConsistent_self _ _ _)
    (measureReal_map_max_zero_gaussianReal_Iic hc hα) (map_max_zero_gaussianReal_singleton hc)

/-- **Non-vacuity of Theorem 3.3 (ii)** (Fang and Santos (2019), p. 395): at `λ = 0`
(`θ_n = θ₀ = 0`), with the concrete data of `limsup_rejection_max_zero_gaussian_example`
(`ω ∼ N(0, 1)`, `θ̂_n = ω/(n + 1)`, bootstrap `w ∼ N(0, 1)`, `φ̂'_n(h) = max{h, 0}`, `c > 0`,
`1 − α = Φ(c)`), the rejection probability of the test `r_n max{θ̂_n, 0} > ĉ_n` tends to `α`. -/
theorem tendsto_rejection_max_zero_gaussian_example {c α : ℝ} (hc : 0 < c)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic c)) :
    Tendsto (fun n : ℕ => gaussianReal 0 1 {ω : ℝ |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        ((n : ℝ) + 1) * max (ω / ((n : ℝ) + 1)) 0}) atTop (𝓝 (ENNReal.ofReal α)) := by
  set L : Measure ℝ := gaussianReal 0 1 with hLdef
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hconv : WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => L) (fun n ω =>
      ((n : ℝ) + 1) • (ω / ((n : ℝ) + 1) - 0)) atTop L := by
    have e : (fun (n : ℕ) (ω : ℝ) => ((n : ℝ) + 1) • (ω / ((n : ℝ) + 1) - 0)) =
        fun _ ω => ω := by
      funext n ω; rw [smul_eq_mul, sub_zero]; field_simp
    rw [e]; exact weakConv_id_of_eq L
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  exact hφ.tendsto_rejection_local_zero (Ω := fun _ : ℕ => ℝ) (μ := fun _ => L)
    (φ := fun θ : ℝ => max θ 0) (continuous_id.max continuous_const) (by simp) hr
    (θs := fun _ => 0) (by simp) (fun _ _ => trivial) hconv
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun K hK =>
      ⟨hK.1, subset_univ K, hK.2⟩)
    (W := fun _ => ℝ) (ξ := fun _ => L) (Gs := fun _ _ w => w) (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (tendsto_measure_dBL_map_id_self L _) (derivEstConsistent_self _ _ _)
    (measureReal_map_max_zero_gaussianReal_Iic hc hα) (map_max_zero_gaussianReal_singleton hc)

/-- **Non-vacuity of Theorem 3.3 (i) on the alternative side** (Fang and Santos (2019),
p. 395, Remark 3.6, p. 396, display (35); Example 2.1 (cont.)): with the concrete data of
`limsup_rejection_max_zero_gaussian_example` but local parameters `θ_n = 1/(n + 1)` on the
alternative (`λ = 1`, `θ' = 1 ≠ 0`), the rejection probability converges to the local power
`P(max{G₀ + 1, 0} > c)`, `G₀ ∼ N(0, 1)`. -/
theorem tendsto_rejection_max_zero_gaussian_alternative_example {c α : ℝ} (hc : 0 < c)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic c)) :
    Tendsto (fun n : ℕ => gaussianReal 0 1 {ω : ℝ |
      genInv (fun x => ((gaussianReal 0 1).map fun w : ℝ => max w 0).real (Iic x)) (1 - α) <
        ((n : ℝ) + 1) * max (1 / ((n : ℝ) + 1) + ω / ((n : ℝ) + 1)) 0}) atTop
      (𝓝 (((gaussianReal 0 1).map fun h : ℝ => max (h + 1) 0) (Ioi c))) := by
  set L : Measure ℝ := gaussianReal 0 1 with hLdef
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hconv : WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => L) (fun n ω =>
      ((n : ℝ) + 1) • ((1 / ((n : ℝ) + 1) + ω / ((n : ℝ) + 1)) - 1 / ((n : ℝ) + 1)))
      atTop L := by
    have e : (fun (n : ℕ) (ω : ℝ) =>
        ((n : ℝ) + 1) • ((1 / ((n : ℝ) + 1) + ω / ((n : ℝ) + 1)) - 1 / ((n : ℝ) + 1))) =
        fun _ ω => ω := by
      funext n ω; rw [smul_eq_mul]; field_simp; ring
    rw [e]; exact weakConv_id_of_eq L
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (1 / ((n : ℝ) + 1) - 0)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => by rw [sub_zero, smul_eq_mul]; field_simp
  have hcont : (L.map fun h : ℝ => max (h + 1) 0) {c} = 0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
    have : (fun h : ℝ => max (h + 1) 0) ⁻¹' {c} = {c - 1} := by
      ext h
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hh
        rcases le_total (h + 1) 0 with h' | h'
        · rw [max_eq_right h'] at hh; linarith
        · rw [max_eq_left h'] at hh; linarith
      · rintro rfl; rw [max_eq_left (by linarith)]; ring
    rw [this]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  exact hφ.tendsto_rejection_local (Ω := fun _ : ℕ => ℝ) (μ := fun _ => L)
    (φ := fun θ : ℝ => max θ 0) (continuous_id.max continuous_const) (by simp) hr
    (θs := fun n => 1 / ((n : ℝ) + 1)) hlim (fun _ _ => trivial) hconv
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun K hK =>
      ⟨hK.1, subset_univ K, hK.2⟩)
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun K hK =>
      ⟨hK.1, subset_univ K, hK.2⟩)
    (W := fun _ => ℝ) (ξ := fun _ => L) (Gs := fun _ _ w => w) (φh := fun _ _ h => max h 0)
    (Eventually.of_forall fun _ _ => measurable_id.aemeasurable)
    (Eventually.of_forall fun _ _ => (by fun_prop : Measurable fun h : ℝ => max h 0).aemeasurable)
    (tendsto_measure_dBL_map_id_self L _) (derivEstConsistent_self _ _ _)
    (measureReal_map_max_zero_gaussianReal_Iic hc hα) hcont

/-- `N(0, 1)` charges every set of positive Lebesgue measure. -/
theorem gaussianReal_pos_of_volume_ne_zero {s : Set ℝ} (hs : volume s ≠ 0) :
    0 < gaussianReal 0 1 s :=
  pos_iff_ne_zero.2 fun h0 => hs (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)

/-- The law of `max{G, 0}`, `G ∼ N(0, 1)`, is not Gaussian: it has an atom at `0` and also
charges `(0, ∞)`. -/
theorem not_isGaussian_map_max_zero_gaussianReal :
    ¬ IsGaussian ((gaussianReal 0 1).map fun h : ℝ => max h 0) := by
  intro hG
  have hm : Measurable fun h : ℝ => max h 0 := by fun_prop
  have h0 : ((gaussianReal 0 1).map fun h : ℝ => max h 0) {0} ≠ 0 := by
    rw [Measure.map_apply hm (measurableSet_singleton 0)]
    have : (fun h : ℝ => max h 0) ⁻¹' {0} = Iic 0 := by
      ext h; simp
    rw [this]
    exact (gaussianReal_pos_of_volume_ne_zero (by simp [Real.volume_Iic])).ne'
  have hpos : ((gaussianReal 0 1).map fun h : ℝ => max h 0) (Ioi 0) ≠ 0 := by
    rw [Measure.map_apply hm measurableSet_Ioi]
    have : (fun h : ℝ => max h 0) ⁻¹' Ioi 0 = Ioi 0 := by
      ext h; simp [lt_max_iff]
    rw [this]
    exact (gaussianReal_pos_of_volume_ne_zero (by simp [Real.volume_Ioi])).ne'
  rw [IsGaussian.eq_gaussianReal _ hG] at h0 hpos
  set m := ((gaussianReal 0 1).map fun h : ℝ => max h 0)[id]
  set v := (Var[id; (gaussianReal 0 1).map fun h : ℝ => max h 0]).toNNReal
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var] at h0 hpos
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)] at h0
    rw [Measure.dirac_apply' _ measurableSet_Ioi] at hpos
    by_cases hm0 : m = 0
    · rw [hm0, indicator_of_notMem (by simp)] at hpos; exact hpos rfl
    · rw [indicator_of_notMem (by simpa using hm0)] at h0; exact h0 rfl
  · have := nullSingletonClass_gaussianReal (μ := m) hv
    exact h0 (measure_singleton 0)

/-- **Non-vacuity of Corollary 3.1** (Fang and Santos (2019), p. 388; Example 2.1 (cont.)):
for `φ(θ) = max{θ, 0}` at `θ₀ = 0`, `D₀ = ℝ` and `G₀ ∼ N(0, 1)`, every hypothesis of
`HadamardDirDiff.not_standardBootstrap_of_not_isGaussian` beyond the data is discharged: the
Gaussian step `hGauss` holds (its premise fails at `a = 1`, `map_translate_maxZero_ne`) and the
limit law of `max{G₀, 0}` is not Gaussian. Hence the standard bootstrap is inconsistent,
in the library's uniform bootstrap model with a consistent bootstrap of `θ̂_n`. -/
theorem not_standardBootstrap_max_zero_gaussianReal {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {Pn : ∀ n, Ω n → ℝ} {Ph : ∀ n, Ω n → W n → ℝ}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - 0)) atTop (gaussianReal 0 1))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) (gaussianReal 0 1)}) atTop (𝓝 0)) :
    ¬ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (unifLaw fun w =>
      r n • (max (Ph n ω w) 0 - max (Pn n ω) 0))
        ((gaussianReal 0 1).map fun h => max h 0)}) atTop (𝓝 0) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hφ' : HadamardDirDiff (fun θ : ℝ => max θ 0) univ 0 ((⊤ : Submodule ℝ ℝ) : Set ℝ)
      (fun h => max h 0) := by rw [Submodule.top_coe]; exact hφ
  have hball : ∀ ρ : ℝ, 0 < ρ → 0 < gaussianReal 0 1 (ball 1 ρ) := fun ρ hρ => by
    refine gaussianReal_pos_of_volume_ne_zero ?_
    rw [Real.ball_eq_Ioo, Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hneg : 0 < gaussianReal 0 1 (Iio 0) :=
    gaussianReal_pos_of_volume_ne_zero (by simp [Real.volume_Iio])
  exact hφ'.not_standardBootstrap_of_not_isGaussian (continuous_id.max continuous_const) hr
    (fun _ _ => trivial) (fun _ _ _ => trivial) hconv
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun K hK =>
      ⟨hK.1, fun _ _ => Submodule.mem_top, hK.2⟩) hboot
    (fun h => absurd (h 1 Submodule.mem_top (hball)) (map_translate_maxZero_ne hneg one_pos))
    not_isGaussian_map_max_zero_gaussianReal

end Examples

end EmpiricalProcess
