/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapA11

/-!
# Cattaneo, Jansson and Nagasawa (2020): display (10) with measurability on closed balls

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), and its
Supplemental Material (online appendix; Lemmas A.9–A.10 on pp. 8–11). Condition CRA is stated on
p. 2209.

`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`
(`EmpiricalProcess.Literature.CubeRootBootstrapA11`) proves display (10) from Condition CRA with
the separability and measurability hypotheses of Lemma A.5 (`hsep`, `hmeas`) required for every
compact set `K` of local parameters. Its proof uses them only for closed balls
`{‖s‖ ≤ R}`: the bootstrap process centred at `θ̂ₙ` on `K` is an increment of the bootstrap
process centred at `θ₀` on a ball containing `K` and the rescaled estimation error, and the bound
`sup_{‖v‖ ≤ R}|Ĝₙ(v) + Qₙ(v)| = o_P(√n)` concerns balls. This file restates the chain with
`hsep` and `hmeas` required for the balls `{‖s‖ ≤ R}`, `R > 0`, only.

This matters for criteria whose localized classes are pointwise separable on balls but not on
every compact set, such as the tie-broken maximum score criterion of
`EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit`, where the approximating parameters
approach each point from the direction of `θ₀`.

## Main declarations

* `condWeakConvOuterProb_bootLocProc_of_CRA_closedBall`: Lemmas A.9–A.10 in the conditional
  form, as `condWeakConvOuterProb_bootLocProc_of_CRA`.
* `tendsto_measure_abs_localize_sampleMean_gt_of_CRA_closedBall`: as
  `tendsto_measure_abs_localize_sampleMean_gt_of_CRA`.
* `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_closedBall`: as
  `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid`.
* `condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_closedBall`:
  **Theorem 1, display (10)**, as
  `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`.

The proofs are those of the cited theorems, with the compact sets on which `hsep` and `hmeas`
are used replaced by closed balls of radius at least one.

## Non-vacuity

`condWeakConvOuterProb_msVecBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap`) applies the last theorem to the
maximum score estimator with `d ≥ 1`, whose localized classes satisfy the hypotheses on balls
(`exists_countable_approx_cubeRootClass_msTilt`).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### Lemmas A.9–A.10 with measurability on closed balls -/

section Hconv

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemmas A.9–A.10 (online appendix, pp. 8–11), conditional form, with the measurability
hypotheses on closed balls**: as `condWeakConvOuterProb_bootLocProc_of_CRA`, the conditional
law given the data of the bootstrap process `s ↦ G̃*ₙ(s)` (`bootLocProc`) on a compact `K`
converges in outer probability, in `ℓ^∞(K)`, to the law of `G₀` on `K`, but with `hsep` and
`hmeas` required only for `{‖s‖ ≤ R}`, `R > 0`. The proof is that of
`condWeakConvOuterProb_bootLocProc_of_CRA`: on `{rₙ‖θ̂ₙ − θ₀‖ ≤ k}` the process on `K` is the
increment map of the bootstrap process at `θ₀` on the ball `{‖s‖ ≤ R + k}`, `R ≥ 1` a bound for
`K`.

Non-vacuity: through `condWeakConvOuterProb_msVecBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap`), which applies the display (10)
theorem of this file to the maximum score criterion with `d ≥ 1`. -/
theorem condWeakConvOuterProb_bootLocProc_of_CRA_closedBall (P : Measure 𝒳) [IsProbabilityMeasure P]
    [ProperSpace E] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    (hsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m (closedBall 0 R) n s z)))
    (hmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 m (closedBall 0 R)) n) δ) (x, e))
    (hGQ : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ v : E, ‖v‖ ≤ R ∧
      ε * √(n : ℝ) < |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|}) atTop (𝓝 0))
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    (hstat : ∀ K K' : Set E, IsCompact K → IsCompact K' → ∀ u (hu : u ∈ K')
      (hK : ∀ s ∈ K, u + s ∈ K'), (P'.map (G0K K')).map (CubeRoot.shiftIncr hu hK) = P'.map (G0K K))
    {K : Set E} (hK : IsCompact K) :
    CondWeakConvOuterProb μ (fun n ω => (efronMeasure n).map fun w =>
      toLInf fun s : K => bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s)
      atTop (P'.map (G0K K)) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  rw [condWeakConvOuterProb_iff]
  intro ε hε
  refine tendsto_zero_of_forall_le_ofReal_add fun ρ hρ => ?_
  obtain ⟨K₀, hK₀⟩ := hrate ρ hρ
  set k := max K₀ 0 with hk
  have hk0 : 0 ≤ k := le_max_right _ _
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R := max R₀ 1 with hRdef
  have hR1 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR0 : 0 ≤ R := hR1.le
  have hKR : ∀ s ∈ K, ‖s‖ ≤ R := fun s hs => (hR₀ s hs).trans (le_max_left _ _)
  set K' : Set E := closedBall 0 (R + k) with hK'def
  have hK'c : IsCompact K' := isCompact_closedBall _ _
  have h0K' : (0 : E) ∈ K' := mem_closedBall_self (by positivity)
  have hK'R : ∀ s ∈ K', ‖s‖ ≤ R + k := fun s hs => by
    rw [hK'def, mem_closedBall, dist_zero_right] at hs; exact hs
  have hA10 := condWeakConvOuterProb_efronProc_cubeRootClass P hX hlawn hη hint hr hrq hq hm hmint
    hdm hd hd2 hmom hJ0 hent htail hlip hcov hQ hK'c h0K'
    (hsep (R + k) (by linarith)) (hmeas (R + k) (by linarith)) hGQ
    (hG0Ktight K' hK'c) (hG0Kmarg K' hK'c)
  rw [condWeakConvOuterProb_iff] at hA10
  refine ⟨fun n => μ {ω | ε / 2 < dBL ((efronMeasure n).map
      (efronProc (cubeRootClass Θ r θ0 m K' n) fun i : Fin n => X i ω)) (P'.map (G0K K'))},
    hA10 (ε / 2) (half_pos hε), ?_⟩
  have hRη : ∀ᶠ n in atTop, (R + k) / r n < η :=
    (tendsto_const_nhds.div_atTop hr).eventually (gt_mem_nhds hη)
  filter_upwards [hK₀, eventually_ne_atTop 0, hr.eventually_gt_atTop 0, hRη] with n hKn hn hrn hRn
  have hfF := abs_cubeRootClass_le (r := r) (m := m) (K := K') hθ0 hd (by positivity) hK'R n
  have hsub : {ω | ε < dBL ((efronMeasure n).map fun w => toLInf fun s : K =>
      bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s) (P'.map (G0K K))} ⊆
      {ω | K₀ < |r n * ‖θhat n ω - θ0‖|} ∪ {ω | ε / 2 < dBL ((efronMeasure n).map
        (efronProc (cubeRootClass Θ r θ0 m K' n) fun i : Fin n => X i ω)) (P'.map (G0K K'))} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hω
    obtain ⟨hG, h2⟩ := hcon
    set θh := θhat n ω with hθh
    set u := r n • (θh - θ0) with hu_def
    have hθk : r n * ‖θh - θ0‖ ≤ k := (le_abs_self _).trans (hG.trans (le_max_left _ _))
    have hun : ‖u‖ ≤ k := by
      rw [hu_def, norm_smul, Real.norm_eq_abs, abs_of_pos hrn]; exact hθk
    have hu : u ∈ K' := by
      rw [hK'def, mem_closedBall, dist_zero_right]; linarith
    have hus : ∀ s ∈ K, u + s ∈ K' := fun s hs => by
      rw [hK'def, mem_closedBall, dist_zero_right]
      linarith [norm_add_le u s, hKR s hs]
    have hmemΘ : ∀ v : E, ‖v‖ ≤ R → θh + (r n)⁻¹ • v ∈ Θ := by
      intro v hv
      refine hint ?_
      rw [mem_ball, dist_eq_norm]
      calc ‖θh + (r n)⁻¹ • v - θ0‖ = ‖(θh - θ0) + (r n)⁻¹ • v‖ := by congr 1; abel
        _ ≤ ‖θh - θ0‖ + ‖(r n)⁻¹ • v‖ := norm_add_le _ _
        _ = ‖θh - θ0‖ + ‖v‖ / r n := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrn, inv_mul_eq_div]
        _ ≤ k / r n + R / r n := by
            gcongr
            rw [le_div_iff₀ hrn, mul_comm]; exact hθk
        _ = (R + k) / r n := by ring
        _ < η := hRn
    have hθhΘ : θh ∈ Θ := by simpa using hmemΘ 0 (by simpa using hR0)
    set x : Fin n → 𝒳 := fun i => X i ω with hx
    set Φ := CubeRoot.shiftIncr hu hus with hΦ
    have hfun : (fun w => toLInf fun s : K => bootLocProc Θ (r n) θh (m n) x w s) =
        fun w => Φ (efronProc (cubeRootClass Θ r θ0 m K' n) x w) := by
      funext w
      rw [← CubeRoot.toLInf_coe (Φ _)]
      congr 1
      funext s
      rw [hΦ, CubeRoot.shiftIncr_apply]
      exact bootLocProc_eq_efronProc_sub hn hrn.ne' hfF hθhΘ (hmemΘ s (hKR s s.2)) hu
        (hus s s.2) x w
    have hΦm : Measurable Φ := (CubeRoot.lipschitzWith_shiftIncr hu hus).continuous.measurable
    have hmap : (efronMeasure n).map (fun w => Φ (efronProc (cubeRootClass Θ r θ0 m K' n) x w))
        = ((efronMeasure n).map (efronProc (cubeRootClass Θ r θ0 m K' n) x)).map Φ := by
      rw [Measure.map_map hΦm (measurable_of_finite _)]
      rfl
    have hL : P'.map (G0K K) = (P'.map (G0K K')).map Φ := (hstat K K' hK hK'c u hu hus).symm
    have hle := dBL_map_le_of_lipschitzWith
      (μ := (efronMeasure n).map (efronProc (cubeRootClass Θ r θ0 m K' n) x))
      (ν := P'.map (G0K K')) (CubeRoot.lipschitzWith_shiftIncr hu hus) hΦm
    have h2' : dBL ((efronMeasure n).map (efronProc (cubeRootClass Θ r θ0 m K' n) x))
        (P'.map (G0K K')) ≤ ε / 2 := h2
    rw [show ((2 : ℝ≥0) : ℝ) = 2 by norm_num, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)] at hle
    have : dBL ((efronMeasure n).map fun w => toLInf fun s : K =>
        bootLocProc Θ (r n) θh (m n) x w s) (P'.map (G0K K)) ≤ ε := by
      rw [hfun, hmap, hL]
      linarith
    exact absurd hω (not_lt.2 this)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ρ + _ := by gcongr

end Hconv

/-! ### `Ĝₙ + Qₙ = o_P(√n)` on balls -/

section GQ

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `uₙ/√n → 0` when `uₙ` is eventually bounded. -/
private theorem tendsto_div_sqrt_of_eventually_abs_le' {u : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ n in atTop, |u n| ≤ B) : Tendsto (fun n => u n / Real.sqrt n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := B)).div_atTop hs)
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)

/-- **`sup_{‖v‖ ≤ R}|Ĝₙ(v) + Qₙ(v)| = o_P(√n)` with the measurability hypotheses on closed
balls**: as `tendsto_measure_abs_localize_sampleMean_gt_of_CRA` (from Lemmas A.4–A.5 and the
boundedness of `Qₙ` on balls), with `hsep` and `hmeas` required only for `{‖s‖ ≤ R}`, `R > 0`.
The proof applies Lemmas A.4–A.5 on the ball `{‖s‖ ≤ max R 1}`.

Non-vacuity: through `condWeakConvOuterProb_msVecBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap`). -/
theorem tendsto_measure_abs_localize_sampleMean_gt_of_CRA_closedBall (P : Measure 𝒳)
    [IsProbabilityMeasure P] [ProperSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQbdd : ∀ R : ℝ, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : E, ‖s‖ ≤ R →
      |localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s| ≤ B)
    (hsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m (closedBall 0 R) n s z)))
    (hmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 m (closedBall 0 R)) n) δ) (x, e))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    (R ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ∃ v : E, ‖v‖ ≤ R ∧
      ε * √(n : ℝ) < |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|}) atTop (𝓝 0) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K : Set E := closedBall 0 (max R 1) with hKdef
  have hK : IsCompact K := isCompact_closedBall 0 (max R 1)
  have hKR : ∀ s ∈ K, ‖s‖ ≤ max R 1 := fun s hs => mem_closedBall_zero_iff.1 hs
  set GK : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => toLInf fun s : K => localize Θ (r n) θ0
    ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s with hGKdef
  have hGK : ∀ n x (s : K), GK n x s = localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s := fun n x s =>
    toLInf_apply (bddAbove_localize_empirical P hθ0 hmint hd hd2 (r n) hKR x) s
  have hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0) := fun s => by
    obtain ⟨B, hB⟩ := hQbdd ‖s‖
    exact tendsto_div_sqrt_of_eventually_abs_le' (hB.mono fun n hn => hn s le_rfl)
  have hW := weakConv_localize_of_CRA P hη hint hr hrq hq hm hmint hdm hd hd2 hmom hJ0 hent htail
    hlip hcov hQ hK (hsep (max R 1) hR1)
    (hmeas (max R 1) hR1) hGK (hG0Km K hK) (hG0Ktight K hK) (hG0Kmarg K hK)
  obtain ⟨BQ, hBQ⟩ := hQbdd R
  refine tendsto_zero_of_forall_le_ofReal_add fun ρ hρ => ⟨0, tendsto_const_nhds, ?_⟩
  obtain ⟨C, hC, hLC⟩ := hG0Ktight K hK (ρ / 2) (half_pos hρ)
  obtain ⟨B0, hB0⟩ := hC.isBounded.exists_norm_le
  set F : Set (LInf K) := {z | B0 + 1 ≤ ‖z‖} with hFdef
  have hF : IsClosed F := isClosed_le continuous_const continuous_norm
  have hLF : P'.map (G0K K) F ≤ ENNReal.ofReal (ρ / 2) := by
    have hFC : F ⊆ Cᶜ := fun z hz hzC => by
      have h1 := hB0 z hzC
      simp only [hFdef, mem_ofPred_eq] at hz
      linarith
    exact (measure_mono hFC).trans
      (measure_compl_le_of_ofReal_one_sub_le hC.isClosed.measurableSet hLC)
  have hlim := hW.limsup_measure_le_of_isClosed hF
  have hev : ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n => P) {x | GK n x ∈ F} <
      ENNReal.ofReal ρ :=
    eventually_lt_of_limsup_lt (hlim.trans_lt (hLF.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ))))
  have hsq : Tendsto (fun n : ℕ => ε * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  filter_upwards [hev, hBQ, hsq.eventually_gt_atTop (B0 + 1 + BQ)] with n hn hBn hεn
  simp only [Pi.zero_apply, add_zero]
  refine le_trans ?_ hn.le
  have hXm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hincl : {ω | ∃ v : E, ‖v‖ ≤ R ∧ ε * √(n : ℝ) < |localize Θ (r n) θ0
      (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|} ⊆
      (fun ω (i : Fin n) => X i ω) ⁻¹' {x | GK n x ∈ F} := by
    rintro ω ⟨v, hv, hlt⟩
    have hvK : v ∈ K := mem_closedBall_zero_iff.2 (hv.trans (le_max_left _ _))
    set x : Fin n → 𝒳 := fun i => X i ω with hx
    have hsplit : localize Θ (r n) θ0 (sampleMean (fun z θ => m n θ z) x) v =
        GK n x ⟨v, hvK⟩ + localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) v := by
      rw [hGK, ← localize_add]
      congr 1
      funext θ
      simp [sampleMean]
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (GK n x) ⟨v, hvK⟩
    have h2 := hBn v hv
    rw [hsplit] at hlt
    have h3 := abs_add_le (GK n x ⟨v, hvK⟩) (localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) v)
    rw [Real.norm_eq_abs] at h1
    show B0 + 1 ≤ ‖GK n x‖
    linarith
  calc _ ≤ μ ((fun ω (i : Fin n) => X i ω) ⁻¹' {x | GK n x ∈ F}) := measure_mono hincl
    _ ≤ (μ.map fun ω (i : Fin n) => X i ω) {x | GK n x ∈ F} :=
        Measure.le_map_apply hXm.aemeasurable _
    _ = _ := by rw [hlawn n]

end GQ

/-! ### Display (10) with measurability on closed balls -/

section Display10

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Theorem 1, display (10)** (p. 2210) **for the nonparametric bootstrap, assuming
stationary increments of `G₀`, with the measurability hypotheses on closed balls**: as
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid`,
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½ s′Hs}`, with `hsep` and `hmeas` required only for
`{‖s‖ ≤ R}`, `R > 0`. The proof is that of
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid`, with
`condWeakConvOuterProb_bootLocProc_of_CRA_closedBall` for Lemmas A.9–A.10.

Non-vacuity: through `condWeakConvOuterProb_msVecBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap`). -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_closedBall (P : Measure 𝒳)
    [IsProbabilityMeasure P] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmomA : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ}
    (hcov : ∀ s t : E, Tendsto (fun n => r n * q n * ∫ z, (m n (θ0 + (r n)⁻¹ • s) z -
      m n θ0 z) * (m n (θ0 + (r n)⁻¹ • t) z - m n θ0 z) ∂P) atTop (𝓝 (C0 s t)))
    (hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0))
    (hsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m (closedBall 0 R) n s z)))
    (hmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 m (closedBall 0 R)) n) δ) (x, e))
    (hGQ : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ v : E, ‖v‖ ≤ R ∧
      ε * √(n : ℝ) < |localize Θ (r n) θ0
        (sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω) v|}) atTop (𝓝 0))
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {K0 A0 C A' : ℝ} {e0 : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A' * δ)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    (hstat : ∀ K K' : Set E, IsCompact K → IsCompact K' → ∀ u (hu : u ∈ K')
      (hK : ∀ s ∈ K, u + s ∈ K'), (P'.map (G0K K')).map (CubeRoot.shiftIncr hu hK) = P'.map (G0K K))
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P', UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w => r n • (θt n ω w - θhat n ω)) atTop
      (P'.map sl) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  refine condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA (W := fun n => Fin n → Fin n)
    (ν := efronMeasure) hη hint hη hr hrq hq hθhatm hθhat hθhatΘ hrate hH hκ hcoer
    (Mhat := fun n ω => sampleMean (fun z θ => m n θ z) fun i : Fin n => X i ω)
    (Mstar := fun n ω w => sampleMean (fun z θ => m n θ z) fun j => X (w j) ω)
    hmax0 hmom0 hmax hmom
    (GK := fun K n ω w => toLInf fun s : K =>
      bootLocProc Θ (r n) (θhat n ω) (m n) (fun i : Fin n => X i ω) w s)
    (fun K hK n ω w s => ?_) (fun K _ n ω => measurable_of_finite _) hG0K hG0Km
    (fun K hK => condWeakConvOuterProb_bootLocProc_of_CRA_closedBall P hX
      hlawn hη hint hr hrq hq hm hmint
      hdm hd hd2 hmomA hJ0 hent htail hlip hcov hQ hsep hmeas hGQ hrate hG0Ktight hG0Kmarg hstat
      hK) hθtm hθtΘ hnear hslm hpath hltight
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  exact toLInf_apply (bddAbove_bootLocProc hd (hθhatΘ n ω) hR _ w) s

/-- **Theorem 1, display (10)** (p. 2210) **for the nonparametric bootstrap from Condition CRA,
with the measurability hypotheses on closed balls**: for i.i.d. data `X i ∼ P`,
`M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(Xᵢ, θ)`, Efron's resampling `w ∼ efronMeasure n` and
`M̂*ₙ(θ) = n⁻¹∑ⱼ mₙ(X_{w j}, θ)`, `rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½ s′Hs}`, `H` the limit
of `H̃ₙ`, conditionally on the data in outer probability.

The hypotheses are those of
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_of_locallyUniformCovariance`, except
that the separability and measurability conditions of Lemma A.5 (`hsep`, `hmeas`) are required
only for the localized classes on the balls `{‖s‖ ≤ R}`, `R > 0`, instead of every compact set:
Condition CRA (ii)–(v) with the covariance display of CRA (iv) locally uniform in `θ`
(`LocallyUniformCovariance`); Pollard's maximal inequality for the bootstrap process (`hmax0`,
`hmax`; D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4 (1989), 341–354,
Theorem 4.2, in the form used in the online appendix); the consistency `hθhat` (Lemma A.1),
the rate `hrate` (Lemma A.3) and `H̃ₙ →_P H` with `2κ‖h‖² ≤ H(h, h)`; near maximization of the
reshaped bootstrap criterion (`hnear`); the measurability conditions `hθhatm`, `hθtm`; and on
the limit `G₀`: tight laws on compacta with centred Gaussian marginals of covariance `C₀` and
the argmax conditions `hpath`, `hltight`. The paper takes `H = H₀ = −∂²M₀(θ₀)`.

Non-vacuity: `condWeakConvOuterProb_msVecBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap`) applies this theorem to the
maximum score estimator with `d ≥ 1`, and `condWeakConvOuterProb_msVecExample_bootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrapExample`) discharges every hypothesis
for a concrete law with `d = 2`. -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_locallyUniformCovariance_closedBall
    (P : Measure 𝒳) [IsProbabilityMeasure P] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    (hmint : ∀ n, ∀ θ ∈ Θ, Integrable (m n θ) P)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd2 : ∀ n δ, MemLp (dbar n δ) 2 P)
    {A : ℝ} (hmomA : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * ∫ z, dbar n δ z ^ 2 ∂P ≤ A * δ)
    {J0 : ℝ → ℝ≥0∞} (hJ0 : Tendsto J0 (𝓝[>] 0) (𝓝 0))
    (hent : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → ∀ x,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) δ) (dbar n δ) x ≤ J0 x)
    (htail : ∀ R, 0 < R → ∀ ε, 0 < ε → ∃ C, ∀ᶠ n in atTop,
      q n * (∫ z, {z | C < q n * dbar n (R / r n) z}.indicator
        (fun z => dbar n (R / r n) z ^ 2) z ∂P) / (R / r n) ≤ ε)
    (hlip : ∀ R, 0 < R → ∃ L, ∀ᶠ n in atTop, ∀ θ θ', ‖θ - θ0‖ ≤ R / r n →
      ‖θ' - θ0‖ ≤ R / r n → ∫ z, |m n θ z - m n θ' z| ∂P ≤ L * ‖θ - θ'‖)
    {C0 : E → E → ℝ} (hcovU : LocallyUniformCovariance P Θ θ0 r q m C0)
    (hsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (cubeRootClass Θ r θ0 m (closedBall 0 R) n s z)))
    (hmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 m (closedBall 0 R)) n) δ) (x, e))
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {K0 A0 C A' : ℝ} {e0 : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (μ.prod (efronMeasure n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
        |sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ.prod (efronMeasure n)) (fun p => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1) θ -
          sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1) θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A' * δ)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P')
    (hG0Ktight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map (G0K K) C)
    (hG0Kmarg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (G0K K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => C0 (c j) (c l)))
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / r n ^ 2 <
        reshape (sampleMean (fun z θ => m n θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => m n θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P', UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w => r n • (θt n ω w - θhat n ω)) atTop
      (P'.map sl) := by
  have hθ0 : θ0 ∈ Θ := hint (mem_ball_self hη)
  have hcov := tendsto_cov_of_locallyUniformCovariance hcovU hr hθ0
  have hQbdd := exists_eventually_abs_localize_le_of_CRA hη hint hr hDM hD2M hD2unif hD2cont hD1
  have hQ : ∀ s : E, Tendsto (fun n => localize Θ (r n) θ0 (fun θ => ∫ z, m n θ z ∂P) s /
      Real.sqrt n) atTop (𝓝 0) := fun s => by
    obtain ⟨B, hB⟩ := hQbdd ‖s‖
    exact tendsto_div_sqrt_of_eventually_abs_le' (hB.mono fun n hn => hn s le_rfl)
  have hpsd := posSemidef_of_CRA P hη hint hr hrq hm hmint hd hd2 hcov hQ
  have hshift := covariance_shift_eq_of_locallyUniformCovariance P hη hint hr hm hd hd2 hcovU
  exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid_closedBall P hX
    hlawn hη hint hr hrq hq hm
    hmint hdm hd hd2 hmomA hJ0 hent htail hlip hcov hQ hsep hmeas
    (fun R ε hε => tendsto_measure_abs_localize_sampleMean_gt_of_CRA_closedBall P hX
      hlawn hη hint hr hrq hq
      hm hmint hdm hd hd2 hmomA hJ0 hent htail hlip hcov hQbdd hsep hmeas hG0Km hG0Ktight
      hG0Kmarg R ε hε)
    hθhatm hθhat hθhatΘ hrate hH hκ hcoer hmax0 hmom0 hmax hmom hG0K hG0Km hG0Ktight hG0Kmarg
    (fun K K' hK hK' u hu hKu => map_shiftIncr_eq_of_covariance hu hKu hpsd
      (fun s _ t _ => hshift u s t) (hG0Ktight K' hK') (hG0Kmarg K' hK') (hG0Ktight K hK)
      (hG0Kmarg K hK))
    hθtm hθtΘ hnear hslm hpath hltight

end Display10

end CubeRoot

end EmpiricalProcess
