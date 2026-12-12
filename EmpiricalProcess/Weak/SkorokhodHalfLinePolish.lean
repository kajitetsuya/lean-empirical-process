/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLineMeasurable

/-!
# `D[0, ∞)` is completely metrizable and Polish

van der Vaart and Wellner (2023), §1.14.2 (pp. 93–95) and Problem 1.14.24 (p. 112): the
Skorokhod space `D[0, ∞)` with the metric `d∞` is completely metrizable for complete values and
Polish for complete separable values.

## Main declarations

* `halfLineTaper m`: the tapering function of p. 93, equal to `1` on `[0, m − 2]`, to `0` on
  `[m − 1, ∞)` and linear in between; `skorokhodEDist_smul_le`: multiplying two paths by a
  `1`-Lipschitz function with values in `[−1, 1]` multiplies their Skorokhod distance by at most
  `1 + ‖y‖_∞` (the bound `d_T(x g_T, y g_T) ≤ d_T(x, y)(1 + ‖x‖_T)` in the proof of
  Theorem 1.14.13, p. 94).
* `SkorokhodHalfLine.taperRestrict m`: the map `z ↦ (z g_m)|[0, m]` from `D[0, ∞)` into
  `D[0, m]`, for values in a real normed space; `continuous_taperRestrict`: it is continuous.
* `SkorokhodHalfLine.isClosedEmbedding_taperRestrictAll`: `z ↦ ((z g_m)|[0, m])_{m ∈ ℕ}` is a
  closed embedding of `D[0, ∞)` into the countable product `∏_m D[0, m]` (Lemma 1.14.12,
  (i) ⇔ (iv), p. 93, in the form of an embedding with closed range; the range is the set
  `taperCompatible` of compatible families); `isCompletelyMetrizableSpace_of_normed`: hence
  `D[0, ∞)` is completely metrizable for values in a real Banach space.
* `SkorokhodHalfLine.isometry_map`, `SkorokhodHalfLine.isClosedEmbedding_map`: an isometry
  `E → F` induces an isometry `D([0, ∞), E) → D([0, ∞), F)`, with closed range when `E` is
  complete;
  `isometry_distEmbedding`: every metric space embeds isometrically in the Banach space
  `E →ᵇ ℝ` (`e ↦ d(e, ·) − d(e₀, ·)`).
* `SkorokhodHalfLine.isCompletelyMetrizableSpace`: **Problem 1.14.24** (completeness part):
  `D[0, ∞)` admits a complete metric generating the topology of `d∞`, for complete `E`;
  `SkorokhodHalfLine.polishSpace`: `D[0, ∞)` is Polish for complete separable `E`.
* Non-vacuity: `D[0, ∞)` with real values is Polish, and its tapered restrictions form a closed
  embedding.

## Conventions and deviations

* The values lie in a complete metric space `E` (the book: `ℝ`), separable for the Polish
  property. Problem 1.14.24 states that `D[0, ∞)` is Polish; the complete metric is obtained
  here abstractly, from the closed embedding into the completely metrizable space
  `∏_m D([0, m], E →ᵇ ℝ)`, not as an explicit modification of `d∞` (the metric `d∞` itself is
  not complete, as for `D[0, 1]`; this is not formalized).
* The taper `g_m` here vanishes on `[m − 1, ∞)` and equals `1` on `[0, m − 2]` (the book's `g_T`
  vanishes on `[T, ∞)` and equals `1` on `[0, T − 1]`); with this choice the tapered paths are
  constant near the endpoint `m`, so that the restriction to `[0, m]` is continuous without
  further estimates.
* The book reduces to `D[0, T]` through Lemma 1.14.12 (iv) for real values. For values in a
  metric space the tapering needs a linear structure: the values are first embedded
  isometrically in a Banach space.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### The tapering function -/

section Taper

/-- **The tapering function** (p. 93, with the cut moved one unit to the left): `1` on
`(−∞, m − 2]`, `0` on `[m − 1, ∞)`, linear in between. -/
noncomputable def halfLineTaper (m t : ℝ) : ℝ := max 0 (min 1 (m - 1 - t))

theorem halfLineTaper_nonneg (m t : ℝ) : 0 ≤ halfLineTaper m t := le_max_left _ _

theorem halfLineTaper_le_one (m t : ℝ) : halfLineTaper m t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem abs_halfLineTaper_le_one (m t : ℝ) : |halfLineTaper m t| ≤ 1 := by
  rw [abs_of_nonneg (halfLineTaper_nonneg m t)]; exact halfLineTaper_le_one m t

theorem halfLineTaper_of_le {m t : ℝ} (h : t ≤ m - 2) : halfLineTaper m t = 1 := by
  unfold halfLineTaper
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem halfLineTaper_of_ge {m t : ℝ} (h : m - 1 ≤ t) : halfLineTaper m t = 0 := by
  unfold halfLineTaper
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem lipschitzWith_halfLineTaper (m : ℝ) : LipschitzWith 1 (halfLineTaper m) := by
  have h : LipschitzWith 1 fun t : ℝ => m - 1 - t :=
    LipschitzWith.of_dist_le_mul fun s t => by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [show m - 1 - s - (m - 1 - t) = -(s - t) by ring, abs_neg]
  exact (h.const_min 1).const_max 0

theorem continuous_halfLineTaper (m : ℝ) : Continuous (halfLineTaper m) :=
  (lipschitzWith_halfLineTaper m).continuous

/-- Tapers are nested: `g_m g_{m'} = g_m` for `m + 1 ≤ m'`. -/
theorem halfLineTaper_mul_of_add_one_le {m m' : ℝ} (h : m + 1 ≤ m') (t : ℝ) :
    halfLineTaper m t * halfLineTaper m' t = halfLineTaper m t := by
  rcases le_or_gt t (m' - 2) with ht | ht
  · rw [halfLineTaper_of_le ht, mul_one]
  · rw [halfLineTaper_of_ge (by linarith), zero_mul]

end Taper

/-! ### Multiplication by a Lipschitz function -/

section Smul

variable {T B : Type*} [LinearOrder T] [PseudoMetricSpace T] [SeminormedAddCommGroup B]
  [NormedSpace ℝ B]

/-- **Multiplication by a Lipschitz function** (the bound in the proof of Theorem 1.14.13,
p. 94): if `g` is `1`-Lipschitz with `|g| ≤ 1` and `‖y‖ ≤ C`, then
`d(g x, g y) ≤ (1 + C) d(x, y)` for the Skorokhod distance on any time set. -/
theorem skorokhodEDist_smul_le {g : T → ℝ} (hg : LipschitzWith 1 g) (hg1 : ∀ t, |g t| ≤ 1)
    {x y : T → B} {C : ℝ≥0} (hy : ∀ t, ‖y t‖ ≤ C) :
    skorokhodEDist (fun t => g t • x t) (fun t => g t • y t) ≤
      (1 + (C : ℝ≥0∞)) * skorokhodEDist x y := by
  unfold skorokhodEDist
  rw [ENNReal.mul_iInf_of_ne (by simp) (by simp)]
  refine iInf_mono fun φ => ?_
  set a := timeChangeEDist φ
  set b := ⨆ t, edist (x (φ t)) (y t)
  have hpt : ∀ t, edist (g (φ t) • x (φ t)) (g t • y t) ≤ b + C * a := by
    intro t
    have hreal : dist (g (φ t) • x (φ t)) (g t • y t) ≤
        dist (x (φ t)) (y t) + C * dist (φ t) t := by
      rw [dist_eq_norm, dist_eq_norm]
      have : g (φ t) • x (φ t) - g t • y t =
          g (φ t) • (x (φ t) - y t) + (g (φ t) - g t) • y t := by
        rw [smul_sub, sub_smul]; abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hg1 _))
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        refine mul_le_mul (hy t) ?_ (abs_nonneg _) C.2
        have := hg.dist_le_mul (φ t) t
        rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
    calc edist (g (φ t) • x (φ t)) (g t • y t)
        = ENNReal.ofReal (dist (g (φ t) • x (φ t)) (g t • y t)) := edist_dist _ _
      _ ≤ ENNReal.ofReal (dist (x (φ t)) (y t) + C * dist (φ t) t) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ edist (x (φ t)) (y t) + C * edist (φ t) t := by
          rw [ENNReal.ofReal_add dist_nonneg (by positivity),
            ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal, ← edist_dist,
            ← edist_dist]
      _ ≤ b + C * a := by
          gcongr
          · exact le_iSup (fun s => edist (x (φ s)) (y s)) t
          · exact le_iSup (fun s => edist (φ s) s) t
  refine max_le ?_ (iSup_le fun t => (hpt t).trans ?_)
  · calc a = 1 * a := (one_mul a).symm
      _ ≤ (1 + C) * max a b := by
          gcongr
          · exact le_self_add
          · exact le_max_left _ _
  · calc b + C * a ≤ max a b + C * max a b := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ = (1 + C) * max a b := by rw [add_mul, one_mul]

end Smul

/-! ### Local facts on cadlag paths -/

section Local

variable {T E : Type*} [LinearOrder T] [TopologicalSpace T] [TopologicalSpace E]

/-- Being cadlag is a local property: a function that agrees near every point with some cadlag
function is cadlag. -/
theorem isCadlag_of_forall_eventuallyEq {z : T → E}
    (h : ∀ t, ∃ w : T → E, IsCadlag w ∧ z =ᶠ[𝓝 t] w) : IsCadlag z where
  isRightContinuous t := by
    obtain ⟨w, hw, hzw⟩ := h t
    exact (hw.isRightContinuous t).congr_of_eventuallyEq
      (hzw.filter_mono nhdsWithin_le_nhds) hzw.eq_of_nhds
  tendsto_nhdsLT t := by
    obtain ⟨w, hw, hzw⟩ := h t
    obtain ⟨c, hc⟩ := hw.tendsto_nhdsLT t
    exact ⟨c, hc.congr' (hzw.filter_mono nhdsWithin_le_nhds).symm⟩

end Local

/-- A cadlag path on `[0, ∞)` is continuous at `0`. -/
theorem IsCadlag.continuousAt_zero_nnreal {E : Type*} [TopologicalSpace E] {z : ℝ≥0 → E}
    (hz : IsCadlag z) : ContinuousAt z 0 := by
  have := continuousWithinAt_Ioi_iff_Ici.1 (hz.isRightContinuous 0)
  rwa [show Ici (0 : ℝ≥0) = univ from eq_univ_of_forall fun _ => mem_Ici.2 zero_le,
    continuousWithinAt_univ] at this

/-- Every cadlag path on `[0, ∞)` is continuous at some point of `[m − 1, m]` (for `m ≥ 0`). -/
theorem IsCadlag.exists_continuousAt_mem_Icc {E : Type*} [MetricSpace E] {z : ℝ≥0 → E}
    (hz : IsCadlag z) {m : ℝ} (hm : 0 ≤ m) :
    ∃ T : ℝ, 0 ≤ T ∧ m - 1 ≤ T ∧ T ≤ m ∧ ContinuousAt z (Real.toNNReal T) := by
  rcases le_or_gt m 1 with h1 | h1
  · exact ⟨0, le_rfl, by linarith, hm, by simpa using IsCadlag.continuousAt_zero_nnreal hz⟩
  · obtain ⟨r, hr, hrN⟩ := exists_mem_Ioo_notMem_of_countable
      (IsCadlag.countable_setOf_not_continuousAt hz)
      (s := Real.toNNReal (m - 1)) (u := Real.toNNReal m)
      ((Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (by linarith))
    have h1' : ((Real.toNNReal (m - 1) : ℝ≥0) : ℝ) = m - 1 := Real.coe_toNNReal _ (by linarith)
    have h2' : ((Real.toNNReal m : ℝ≥0) : ℝ) = m := Real.coe_toNNReal _ hm
    refine ⟨r, r.2, ?_, ?_, ?_⟩
    · have := NNReal.coe_lt_coe.2 hr.1; rw [h1'] at this; exact this.le
    · have := NNReal.coe_lt_coe.2 hr.2; rw [h2'] at this; exact this.le
    · rw [Real.toNNReal_coe]; exact not_not.1 hrN

/-! ### Tapered restrictions -/

section Tapered

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The tapered path `t ↦ g_m(t) z(t)`. -/
noncomputable def taperPath (m : ℝ) (z : ℝ≥0 → B) (t : ℝ≥0) : B := halfLineTaper m t • z t

theorem isCadlag_taperPath (m : ℝ) {z : ℝ≥0 → B} (hz : IsCadlag z) :
    IsCadlag (taperPath m z) :=
  ((continuous_halfLineTaper m).comp NNReal.continuous_coe).isCadlag.continuous_comp₂ hz
    (by exact continuous_smul)

theorem continuousAt_taperPath (m : ℝ) {z : ℝ≥0 → B} {t : ℝ≥0} (hz : ContinuousAt z t) :
    ContinuousAt (taperPath m z) t :=
  ((continuous_halfLineTaper m).comp NNReal.continuous_coe).continuousAt.smul hz

theorem restrictIcc_taperPath (m : ℝ) (z : ℝ≥0 → B) (u : ℝ) :
    restrictIcc (taperPath m z) u =
      fun t : Icc (0 : ℝ) u => halfLineTaper m (t : ℝ) • restrictIcc z u t := rfl

theorem restrictIcc_taperPath_of_le {m u : ℝ} (hu : u ≤ m - 2) (z : ℝ≥0 → B) :
    restrictIcc (taperPath m z) u = restrictIcc z u := by
  funext t
  show halfLineTaper m (t : ℝ) • restrictIcc z u t = _
  rw [halfLineTaper_of_le (t.2.2.trans hu), one_smul]

/-- **Tapering is continuous on `D[0, u]`**: `d_u((x g_m)|[0, u], (y g_m)|[0, u]) ≤
(1 + C) d_u(x|[0, u], y|[0, u])` when `‖y‖ ≤ C` on `[0, u]`. -/
theorem skorokhodEDist_restrictIcc_taperPath_le (m u : ℝ) (x y : ℝ≥0 → B) {C : ℝ≥0}
    (hy : ∀ t, ‖restrictIcc y u t‖ ≤ C) :
    skorokhodEDist (restrictIcc (taperPath m x) u) (restrictIcc (taperPath m y) u) ≤
      (1 + (C : ℝ≥0∞)) * skorokhodEDist (restrictIcc x u) (restrictIcc y u) := by
  rw [restrictIcc_taperPath, restrictIcc_taperPath]
  have hL : LipschitzWith 1 fun t : Icc (0 : ℝ) u => halfLineTaper m t := by
    have := (lipschitzWith_halfLineTaper m).comp (LipschitzWith.subtype_val (Icc (0 : ℝ) u))
    rw [one_mul] at this
    exact this
  exact skorokhodEDist_smul_le hL (fun t => abs_halfLineTaper_le_one m t) hy

omit [NormedSpace ℝ B] in
/-- A cadlag path is bounded on `[0, u]`. -/
theorem exists_forall_norm_restrictIcc_le {z : ℝ≥0 → B} (hz : IsCadlag z) (u : ℝ) :
    ∃ C : ℝ≥0, ∀ t, ‖restrictIcc z u t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (IsCadlag.isBounded_range (isCadlag_restrictIcc hz u))
  exact ⟨C.toNNReal, fun t => (hC _ (mem_range_self t)).trans (Real.le_coe_toNNReal C)⟩

namespace SkorokhodHalfLine

/-- The tapered path `z g_m` as an element of `D[0, ∞)`. -/
noncomputable def taper (m : ℝ) (z : SkorokhodHalfLine B) : SkorokhodHalfLine B :=
  SkorokhodHalfLine.mk (taperPath m z) (isCadlag_taperPath m z.isCadlag)

/-- **The tapered restriction** `z ↦ (z g_m)|[0, m]`, from `D[0, ∞)` into `D[0, m]` (p. 93). -/
noncomputable def taperRestrict (m : ℕ) (z : SkorokhodHalfLine B) :
    SkorokhodSpace (Icc (0 : ℝ) m) B :=
  SkorokhodHalfLine.restrict m (taper m z)

theorem taperRestrict_apply (m : ℕ) (z : SkorokhodHalfLine B) (t : Icc (0 : ℝ) m) :
    taperRestrict m z t = halfLineTaper m t • z ⟨t, t.2.1⟩ := rfl

/-- **The tapered restriction is continuous** (the continuity of `z ↦ (z g_T)|[0, T]` used in
the proof of Theorem 1.14.13, p. 94). If `zα → z` in `D[0, ∞)`, take a continuity point
`T ∈ [m − 1, m]` of `z`: the restrictions converge in `D[0, T]` (Lemma 1.14.12), tapering is
Lipschitz there, and the tapered paths vanish after `T`, so the distance on `[0, m]` is at most
the distance on `[0, T]`. -/
theorem continuous_taperRestrict (m : ℕ) : Continuous (taperRestrict (B := B) m) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨T, hT0, hTm1, hTm, hc⟩ := IsCadlag.exists_continuousAt_mem_Icc z.isCadlag
    (Nat.cast_nonneg m)
  obtain ⟨C, hC⟩ := exists_forall_norm_restrictIcc_le z.isCadlag T
  have hlim := tendsto_skorokhodEDist_restrictIcc_of_tendsto (tendsto_id (x := 𝓝 z)) hT0 hc
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have hzero : ∀ (w : SkorokhodHalfLine B) (t : ℝ≥0), T ≤ t →
      taperPath (m : ℝ) w t = taperPath (m : ℝ) w (Real.toNNReal T) := by
    intro w t ht
    have hT' : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT0
    simp only [taperPath]
    rw [halfLineTaper_of_ge (by linarith), halfLineTaper_of_ge (by rw [hT']; linarith),
      zero_smul, zero_smul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (by simp : 1 + (C : ℝ≥0∞) ≠ ⊤)))
    (fun _ => zero_le) fun w => ?_
  change skorokhodEDist (restrictIcc (taperPath m w) m) (restrictIcc (taperPath m z) m) ≤ _
  exact (skorokhodEDist_restrictIcc_le_of_const hT0 hTm (hzero w) (hzero z)).trans
    (skorokhodEDist_restrictIcc_taperPath_le m T w z hC)

end SkorokhodHalfLine

end Tapered

/-! ### The closed embedding into `∏_m D[0, m]` -/

section Embedding

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

namespace SkorokhodHalfLine

/-- The tapered restrictions `z ↦ ((z g_m)|[0, m])_{m ∈ ℕ}`. -/
noncomputable def taperRestrictAll (z : SkorokhodHalfLine B) :
    ∀ m : ℕ, SkorokhodSpace (Icc (0 : ℝ) m) B :=
  fun m => taperRestrict m z

theorem continuous_taperRestrictAll : Continuous (taperRestrictAll (B := B)) :=
  continuous_pi fun m => continuous_taperRestrict m

/-- **The tapered restrictions determine the topology** (Lemma 1.14.12, (iv) ⇒ (ii) ⇒ (i),
p. 93): `zα → z` in `D[0, ∞)` whenever `(zα g_m)|[0, m] → (z g_m)|[0, m]` in `D[0, m]` for every
`m`. For a continuity point `T > 0` of `z` and `m > T + 2`, the tapered paths agree with the
paths on `[0, T]`, and the restriction from `[0, m]` to `[0, T]` is continuous at `z g_m`. -/
theorem isInducing_taperRestrictAll : IsInducing (taperRestrictAll (B := B)) := by
  refine isInducing_iff_nhds.2 fun z => le_antisymm
    (continuous_taperRestrictAll.tendsto z).le_comap ?_
  refine tendsto_id'.1 (tendsto_of_tendsto_skorokhodEDist_restrictIcc
    (l := comap taperRestrictAll (𝓝 (taperRestrictAll z))) fun T hT hc => ?_)
  set m : ℕ := ⌈T⌉₊ + 3 with hm
  have hTm : T + 2 < m := by
    rw [hm]; push_cast; linarith [Nat.le_ceil T]
  have hlim : Tendsto (fun w => taperRestrict m w)
      (comap taperRestrictAll (𝓝 (taperRestrictAll z))) (𝓝 (taperRestrict m z)) :=
    ((continuous_apply m).tendsto (taperRestrictAll z)).comp
      (tendsto_comap (f := taperRestrictAll) (x := 𝓝 (taperRestrictAll z)))
  rw [tendsto_iff_edist_tendsto_0] at hlim
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδT⟩ := exists_pos_forall_skorokhodEDist_restrictIcc_lt hT.le
    (continuousAt_taperPath (m : ℝ) hc) hε
  filter_upwards [(tendsto_order.1 hlim).2 δ hδ] with w hw
  have := hδT m (by linarith) (taperPath m w) hw
  rw [restrictIcc_taperPath_of_le (by linarith), restrictIcc_taperPath_of_le (by linarith)]
    at this
  exact this.le

theorem injective_taperRestrictAll : Injective (taperRestrictAll (B := B)) :=
  isInducing_taperRestrictAll.injective

/-- The compatibility map `D[0, m + 1] → D[0, m]`, `w ↦ (w g_m)|[0, m]` (through the stopped
path). -/
noncomputable def taperStep (m : ℕ) (w : SkorokhodSpace (Icc (0 : ℝ) (m + 1 : ℕ)) B) :
    SkorokhodSpace (Icc (0 : ℝ) m) B :=
  taperRestrict m (extendConst ((m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) w)

theorem continuous_taperStep (m : ℕ) : Continuous (taperStep (B := B) m) :=
  (continuous_taperRestrict m).comp (continuous_extendConst _)

theorem taperStep_apply (m : ℕ) (w : SkorokhodSpace (Icc (0 : ℝ) (m + 1 : ℕ)) B)
    (t : Icc (0 : ℝ) m) :
    taperStep m w t = halfLineTaper m t •
      w ⟨t, t.2.1, t.2.2.trans (by push_cast; linarith)⟩ := by
  change halfLineTaper m t • w (projIcc 0 ((m + 1 : ℕ) : ℝ) _ ((⟨t, t.2.1⟩ : ℝ≥0) : ℝ)) = _
  rw [projIcc_of_mem _ ⟨t.2.1, t.2.2.trans (by push_cast; linarith)⟩]

/-- The compatible families: `y_m = (y_{m+1} g_m)|[0, m]` for every `m`. -/
def taperCompatible : Set (∀ m : ℕ, SkorokhodSpace (Icc (0 : ℝ) m) B) :=
  {y | ∀ m, y m = taperStep m (y (m + 1))}

theorem isClosed_taperCompatible : IsClosed (taperCompatible (B := B)) := by
  simp only [taperCompatible, ofPred_forall]
  exact isClosed_iInter fun m => isClosed_eq (continuous_apply m)
    ((continuous_taperStep m).comp (continuous_apply (m + 1)))

theorem range_taperRestrictAll_subset : range (taperRestrictAll (B := B)) ⊆ taperCompatible := by
  rintro _ ⟨z, rfl⟩ m
  ext t
  rw [taperStep_apply]
  change halfLineTaper m t • z ⟨t, t.2.1⟩ =
    halfLineTaper m t • (halfLineTaper ((m + 1 : ℕ) : ℝ) t • z ⟨t, t.2.1⟩)
  rw [smul_smul, halfLineTaper_mul_of_add_one_le (by push_cast; linarith)]

/-- In a compatible family, `y_m = (y_{m'} g_m)|[0, m]` for `m < m'`. -/
theorem apply_eq_of_mem_taperCompatible {y : ∀ m : ℕ, SkorokhodSpace (Icc (0 : ℝ) m) B}
    (hy : y ∈ taperCompatible) (m k : ℕ) (t : Icc (0 : ℝ) m) :
    y m t = halfLineTaper m t •
      y (m + k + 1) ⟨t, t.2.1, t.2.2.trans (by push_cast; linarith)⟩ := by
  induction k with
  | zero =>
    rw [hy m, taperStep_apply]
  | succ k ih =>
    rw [ih, hy (m + k + 1), taperStep_apply, smul_smul,
      halfLineTaper_mul_of_add_one_le (by push_cast; linarith)]
    rfl

/-- The values of a compatible family agree wherever the tapers equal `1`. -/
theorem apply_eq_apply_of_mem_taperCompatible {y : ∀ m : ℕ, SkorokhodSpace (Icc (0 : ℝ) m) B}
    (hy : y ∈ taperCompatible) {t : ℝ} (ht : 0 ≤ t) {M M' : ℕ} (hM : t ≤ M - 2)
    (hM' : t ≤ M' - 2) :
    y M ⟨t, ht, by linarith⟩ = y M' ⟨t, ht, by linarith⟩ := by
  rcases lt_trichotomy M M' with h | rfl | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [apply_eq_of_mem_taperCompatible hy M k, halfLineTaper_of_le hM, one_smul]
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [apply_eq_of_mem_taperCompatible hy M' k, halfLineTaper_of_le hM', one_smul]

theorem taperCompatible_subset_range : taperCompatible ⊆ range (taperRestrictAll (B := B)) := by
  intro y hy
  set N : ℝ≥0 → ℕ := fun t => ⌈(t : ℝ)⌉₊ + 2 with hNdef
  have hN : ∀ t : ℝ≥0, (t : ℝ) ≤ (N t : ℝ) - 2 := fun t => by
    simp only [hNdef]; push_cast; linarith [Nat.le_ceil (t : ℝ)]
  set z : ℝ≥0 → B := fun t => y (N t) ⟨t, t.2, by linarith [hN t]⟩ with hzdef
  have hz : ∀ (t : ℝ≥0) (M : ℕ) (hM : (t : ℝ) ≤ M - 2), z t = y M ⟨t, t.2, by linarith⟩ :=
    fun t M hM => apply_eq_apply_of_mem_taperCompatible hy t.2 (hN t) hM
  have hcad : IsCadlag z := by
    refine isCadlag_of_forall_eventuallyEq fun t₀ => ?_
    set M : ℕ := N t₀ + 1
    refine ⟨extendConst M (Nat.cast_nonneg M) (y M), (extendConst _ _ _).isCadlag, ?_⟩
    have hnhds : {t : ℝ≥0 | (t : ℝ) < t₀ + 1} ∈ 𝓝 t₀ :=
      (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds (by simp)
    filter_upwards [hnhds] with t ht
    have htM : (t : ℝ) ≤ M - 2 := by
      have := hN t₀; simp only [M]; push_cast; linarith
    rw [hz t M htM]
    exact congrArg (y M)
      (projIcc_of_mem _ ⟨t.2, le_trans htM (sub_le_self _ (by norm_num))⟩).symm
  refine ⟨SkorokhodHalfLine.mk z hcad, funext fun m => ?_⟩
  ext t
  change halfLineTaper m t • z ⟨t, t.2.1⟩ = y m t
  rw [apply_eq_of_mem_taperCompatible hy m (N ⟨t, t.2.1⟩)]
  congr 1
  refine (hz ⟨t, t.2.1⟩ _ ?_)
  have := hN ⟨t, t.2.1⟩
  push_cast at this ⊢
  linarith

theorem range_taperRestrictAll : range (taperRestrictAll (B := B)) = taperCompatible :=
  range_taperRestrictAll_subset.antisymm taperCompatible_subset_range

/-- **`D[0, ∞)` is a closed subspace of `∏_m D[0, m]`** through the tapered restrictions
`z ↦ ((z g_m)|[0, m])_m` (Lemma 1.14.12, (i) ⇔ (iv), p. 93, with the range identified as the
compatible families). -/
theorem isClosedEmbedding_taperRestrictAll : IsClosedEmbedding (taperRestrictAll (B := B)) :=
  ⟨⟨isInducing_taperRestrictAll, injective_taperRestrictAll⟩,
    (range_taperRestrictAll (B := B)).symm ▸ isClosed_taperCompatible⟩

/-- **`D[0, ∞)` is completely metrizable** for values in a real Banach space. -/
theorem isCompletelyMetrizableSpace_of_normed [CompleteSpace B] :
    IsCompletelyMetrizableSpace (SkorokhodHalfLine B) := by
  have : ∀ m : ℕ, IsCompletelyMetrizableSpace (SkorokhodSpace (Icc (0 : ℝ) m) B) :=
    fun m => isCompletelyMetrizableSpace_skorokhodSpace_Icc (E := B)
  exact (isClosedEmbedding_taperRestrictAll (B := B)).IsCompletelyMetrizableSpace

end SkorokhodHalfLine

end Embedding

/-! ### Values in a metric space -/

section Metric

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

/-- **The isometric embedding of a metric space in `E →ᵇ ℝ`**, `e ↦ d(e, ·) − d(e₀, ·)`. -/
noncomputable def distEmbedding (e₀ : E) (e : E) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => dist e x - dist e₀ x)
    ((continuous_const.dist continuous_id).sub (continuous_const.dist continuous_id))
    (dist e e₀) fun x => by
      rw [Real.norm_eq_abs]; exact abs_dist_sub_le e e₀ x

theorem distEmbedding_apply (e₀ e x : E) : distEmbedding e₀ e x = dist e x - dist e₀ x := rfl

theorem isometry_distEmbedding (e₀ : E) : Isometry (distEmbedding e₀) := by
  refine Isometry.of_dist_eq fun e e' => le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x => ?_
    rw [distEmbedding_apply, distEmbedding_apply, Real.dist_eq,
      show dist e x - dist e₀ x - (dist e' x - dist e₀ x) = dist e x - dist e' x by ring]
    exact abs_dist_sub_le e e' x
  · refine le_trans (le_of_eq ?_) (BoundedContinuousFunction.dist_coe_le_dist e')
    rw [distEmbedding_apply, distEmbedding_apply, Real.dist_eq, dist_self,
      show dist e e' - dist e₀ e' - (0 - dist e₀ e') = dist e e' by ring, abs_of_nonneg dist_nonneg]

namespace SkorokhodHalfLine

/-- The path `f ∘ z` for a continuous map `f`. -/
def map (f : E → F) (hf : Continuous f) (z : SkorokhodHalfLine E) : SkorokhodHalfLine F :=
  SkorokhodHalfLine.mk (f ∘ z) (z.isCadlag.continuous_comp hf)

/-- **An isometry of the values induces an isometry of `D[0, ∞)`.** -/
theorem isometry_map {f : E → F} (hf : Isometry f) : Isometry (map f hf.continuous) := by
  intro z w
  rw [edist_eq, edist_eq]
  simp only [map, coe_mk, skorokhodHalfLineEDist, skorokhodHalfLineIntegrand, skorokhodEDist,
    restrictIcc, Function.comp_apply, hf.edist_eq]

/-- A point of the closure of a set `A ⊆ D[0, ∞)` takes values in the closure of the values of
the paths of `A`. -/
theorem apply_mem_closure_of_mem_closure {A : Set (SkorokhodHalfLine E)} {y : SkorokhodHalfLine E}
    (hy : y ∈ closure A) (t : ℝ≥0) : y t ∈ closure (⋃ z ∈ A, range (z : ℝ≥0 → E)) := by
  obtain ⟨T, hT, hTN⟩ := exists_mem_Ioo_notMem_of_countable
    (IsCadlag.countable_setOf_not_continuousAt y.isCadlag) (lt_add_one t)
  have hc : ContinuousAt y (Real.toNNReal T) := by rw [Real.toNNReal_coe]; exact not_not.1 hTN
  have hl := tendsto_skorokhodEDist_restrictIcc_of_tendsto
    (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[A] y ≤ 𝓝 y)) T.2 hc
  have : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  refine EMetric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨w, hwε, hwA⟩ := ((tendsto_order.1 hl).2 ε hε |>.and self_mem_nhdsWithin).exists
  obtain ⟨φ, -, hφ⟩ := exists_of_skorokhodEDist_lt hwε
  set s : Icc (0 : ℝ) T := ⟨t, t.2, NNReal.coe_le_coe.2 hT.1.le⟩
  refine ⟨_, mem_biUnion hwA (mem_range_self ((iccToNNReal T) (φ s))), ?_⟩
  rw [edist_comm]
  exact hφ s

/-- **An isometry from a complete space induces a closed embedding of `D[0, ∞)`.** -/
theorem isClosedEmbedding_map [CompleteSpace E] {f : E → F} (hf : Isometry f) :
    IsClosedEmbedding (map f hf.continuous) := by
  refine ⟨(isometry_map hf).isEmbedding, isClosed_of_closure_subset fun y hy => ?_⟩
  have hval : ∀ t, y t ∈ range f := by
    intro t
    have := apply_mem_closure_of_mem_closure hy t
    have hsub : (⋃ z ∈ range (map f hf.continuous), range (z : ℝ≥0 → F)) ⊆ range f := by
      intro x hx
      simp only [mem_iUnion, mem_range] at hx
      obtain ⟨_, ⟨z, rfl⟩, s, rfl⟩ := hx
      exact mem_range_self _
    exact hf.isClosedEmbedding.isClosed_range.closure_subset_iff.2 hsub this
  choose g hg using hval
  have hcad : IsCadlag g := by
    have hemb := hf.isEmbedding
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [ContinuousWithinAt, hemb.tendsto_nhds_iff]
      have : f ∘ g = y := funext hg
      rw [this, hg]
      exact y.isCadlag.isRightContinuous t
    · rcases eq_or_neBot (𝓝[<] t) with h | h
      · exact ⟨g t, by rw [h]; exact tendsto_bot⟩
      · obtain ⟨c, hc⟩ := y.isCadlag.tendsto_nhdsLT t
        obtain ⟨c', rfl⟩ : c ∈ range f := hf.isClosedEmbedding.isClosed_range.mem_of_tendsto hc
          (Eventually.of_forall fun s => ⟨g s, hg s⟩)
        refine ⟨c', ?_⟩
        rw [hemb.tendsto_nhds_iff]
        have : f ∘ g = y := funext hg
        rwa [this]
  exact ⟨SkorokhodHalfLine.mk g hcad, SkorokhodHalfLine.ext fun t => hg t⟩

/-- **Problem 1.14.24, completeness part** (p. 112): `D[0, ∞)` is completely metrizable for
values in a complete metric space `E` (the book: `ℝ`), that is, some complete metric generates
the topology of `d∞`. The proof embeds `E` isometrically in the Banach space `E →ᵇ ℝ` and
`D([0, ∞), E →ᵇ ℝ)` as a closed subspace of `∏_m D[0, m]` through the tapered restrictions. -/
instance isCompletelyMetrizableSpace [CompleteSpace E] :
    IsCompletelyMetrizableSpace (SkorokhodHalfLine E) := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · have : IsEmpty (SkorokhodHalfLine E) := ⟨fun z => isEmptyElim (z 0)⟩
    have : CompleteSpace (SkorokhodHalfLine E) :=
      Metric.complete_of_cauchySeq_tendsto fun u _ => isEmptyElim (u 0)
    infer_instance
  · have := isCompletelyMetrizableSpace_of_normed (B := E →ᵇ ℝ)
    exact (isClosedEmbedding_map (isometry_distEmbedding e₀)).IsCompletelyMetrizableSpace

/-- **Problem 1.14.24** (p. 112): `D[0, ∞)` is Polish for values in a complete separable metric
space (the book: `ℝ`). -/
instance polishSpace [CompleteSpace E] [SeparableSpace E] : PolishSpace (SkorokhodHalfLine E) :=
  inferInstance

end SkorokhodHalfLine

end Metric

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `SkorokhodHalfLine.polishSpace`**: the real `D[0, ∞)` is Polish. -/
example : PolishSpace (SkorokhodHalfLine ℝ) := inferInstance

/-- **Non-vacuity of `SkorokhodHalfLine.isClosedEmbedding_taperRestrictAll`** for real values. -/
example : IsClosedEmbedding (SkorokhodHalfLine.taperRestrictAll (B := ℝ)) :=
  SkorokhodHalfLine.isClosedEmbedding_taperRestrictAll

/-- **Non-vacuity of `SkorokhodHalfLine.isCompletelyMetrizableSpace`** for a complete,
non-separable space of values. -/
example : IsCompletelyMetrizableSpace (SkorokhodHalfLine (ℕ →ᵇ ℝ)) := inferInstance

end Examples

end EmpiricalProcess
