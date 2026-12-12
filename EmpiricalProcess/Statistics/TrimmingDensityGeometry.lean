/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.TrimmedMean
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.NhdsSet

/-!
# Primitive geometry for projected-density trimming

For the geometric trimmed region of van der Vaart and Wellner (2023),
printed pp. 540–541, a positive interior ball and uniqueness of the supporting
normal imply that the normal map covers the unit sphere. Equal normal fibers
have the same supporting level. These are geometric consequences of the
primitive source conditions, preceding the density-to-slope argument.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

variable {μ : Measure E} [IsProbabilityMeasure μ] {α ε : ℝ} {V : 𝕊 → 𝕊}

private theorem primitive_trimNormal_eq (hα : 0 < α) (hε : 0 < ε)
    (hball : closedBall (0 : E) ε ⊆ trimRegion α (halfSpaceProb μ))
    (hregular : ∀ u v : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
      ⟪(v : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(v : E), (u : E)⟫) → v = V u)
    (u : 𝕊) : trimNormal α (halfSpaceProb μ) u = V u := by
  have h0 : (0 : E) ∈ trimRegion α (halfSpaceProb μ) :=
    hball (mem_closedBall_self hε.le)
  exact hregular u _ fun x hx =>
    inner_le_of_trimNormal (isClosed_halfSpaceProb_superlevel _) h0
      (exists_trimRadius_ne hα u) hx

/-- The source's primitive regularity identifies the actual supporting
inequality (Lemma 3.10.34, pp. 540–541). The proof uses the corrected normal
and the positive interior ball, before any density or slope assumption. -/
theorem trimming_normal_supports (hα : 0 < α) (hε : 0 < ε)
    (hball : closedBall (0 : E) ε ⊆ trimRegion α (halfSpaceProb μ))
    (hregular : ∀ u v : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
      ⟪(v : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(v : E), (u : E)⟫) → v = V u)
    (u : 𝕊) {x : E} (hx : x ∈ trimRegion α (halfSpaceProb μ)) :
    ⟪(V u : E), x⟫ ≤ trimLevel (trimRadius α (halfSpaceProb μ)) V u := by
  have h0 : (0 : E) ∈ trimRegion α (halfSpaceProb μ) :=
    hball (mem_closedBall_self hε.le)
  have hs := inner_le_of_trimNormal (isClosed_halfSpaceProb_superlevel _) h0
    (exists_trimRadius_ne hα u) hx
  rw [primitive_trimNormal_eq hα hε hball hregular u] at hs
  exact hs

omit [BorelSpace E] in
/-- Every unit vector occurs as a supporting normal under the primitive
interior and regularity conditions of Lemma 3.10.34 (pp. 540–541). A compact
maximizer supplies its radial boundary point; no density/slope input is used. -/
theorem surjective_trimming_normal (hα : 0 < α) (hε : 0 < ε)
    (hball : closedBall (0 : E) ε ⊆ trimRegion α (halfSpaceProb μ))
    (hregular : ∀ u v : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
      ⟪(v : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(v : E), (u : E)⟫) → v = V u) :
    Function.Surjective V := by
  intro v
  let K := trimRegion α (halfSpaceProb μ)
  let R := trimRadius α (halfSpaceProb μ)
  have h0 : (0 : E) ∈ K := hball (mem_closedBall_self hε.le)
  have hK : IsCompact K := isCompact_trimRegion hα
  have hcont : Continuous (fun x : E => ⟪(v : E), x⟫) :=
    continuous_const.inner continuous_id
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨0, h0⟩ hcont.continuousOn
  have hεv : ε • (v : E) ∈ K := hball (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_coe_sphere, mul_one,
      Real.norm_eq_abs, abs_of_pos hε])
  have hbig : ε ≤ ⟪(v : E), x⟫ := by
    have h := isMaxOn_iff.1 hmax (ε • (v : E)) hεv
    simpa only [real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_coe_sphere, one_pow, mul_one] using h
  have hx0 : x ≠ 0 := by
    intro he
    rw [he, inner_zero_right] at hbig
    linarith
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  let u : 𝕊 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hxn]⟩
  have hxu : ‖x‖ • (u : E) = x := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hxn, one_smul]
  have hxe : ⟪(v : E), x⟫ = ‖x‖ * ⟪(v : E), (u : E)⟫ := by
    calc
      _ = ⟪(v : E), ‖x‖ • (u : E)⟫ := congrArg (fun y => ⟪(v : E), y⟫) hxu.symm
      _ = _ := real_inner_smul_right _ _ _
  have hvu : 0 < ⟪(v : E), (u : E)⟫ := by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [hxe] at hbig
    nlinarith
  have hne := exists_trimRadius_ne (μ := μ) hα u
  have hnormR : ‖x‖ ≤ R u :=
    (smul_mem_trimRegion_iff h0 hne (norm_nonneg x)).1 (by rw [hxu]; exact hx)
  have hRmem : R u • (u : E) ∈ K := trimRadius_smul_mem h0 hne
  have hRle : R u ≤ ‖x‖ := by
    have h := isMaxOn_iff.1 hmax (R u • (u : E)) hRmem
    rw [real_inner_smul_right, hxe] at h
    by_contra hnot
    have hp : 0 < (R u - ‖x‖) * ⟪(v : E), (u : E)⟫ :=
      mul_pos (sub_pos.2 (lt_of_not_ge hnot)) hvu
    nlinarith
  have hReq : R u = ‖x‖ := le_antisymm hRle hnormR
  refine ⟨u, (hregular u v ?_).symm⟩
  intro y hy
  calc
    ⟪(v : E), y⟫ ≤ ⟪(v : E), x⟫ := isMaxOn_iff.1 hmax y hy
    _ = R u * ⟪(v : E), (u : E)⟫ := by rw [hxe, hReq]

/-- Equal supporting normals have the same actual supporting level in
Lemma 3.10.34 (pp. 540–541). This is the fiber condition used to descend
the source's pullback density continuity through the normal map. -/
theorem trimLevel_eq_of_normal_eq (hα : 0 < α) (hε : 0 < ε)
    (hball : closedBall (0 : E) ε ⊆ trimRegion α (halfSpaceProb μ))
    (hregular : ∀ u v : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
      ⟪(v : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(v : E), (u : E)⟫) → v = V u)
    {u v : 𝕊} (huv : V u = V v) :
    trimLevel (trimRadius α (halfSpaceProb μ)) V u =
      trimLevel (trimRadius α (halfSpaceProb μ)) V v := by
  have h0 : (0 : E) ∈ trimRegion α (halfSpaceProb μ) :=
    hball (mem_closedBall_self hε.le)
  have hu := trimRadius_smul_mem h0 (exists_trimRadius_ne hα u)
  have hv := trimRadius_smul_mem h0 (exists_trimRadius_ne hα v)
  have h₁ := trimming_normal_supports hα hε hball hregular u hv
  have h₂ := trimming_normal_supports hα hε hball hregular v hu
  dsimp only [trimLevel] at h₁ h₂ ⊢
  rw [real_inner_smul_right, huv] at h₁
  rw [real_inner_smul_right] at h₂
  rw [huv]
  exact le_antisymm h₂ h₁

private theorem continuousAt_descend_compact_level
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {f : S → S} (hf : Continuous f) (hs : Function.Surjective f)
    {ell : S → ℝ} (hlevel : ∀ u v, f u = f v → ell u = ell v)
    {p : S × ℝ → ℝ}
    (hp : ∀ u, ContinuousAt (fun q : S × ℝ => p (f q.1, q.2)) (u, ell u)) (u₀ : S) :
    ContinuousAt p (f u₀, ell u₀) := by
  let F : S × ℝ → S × ℝ := fun q => (f q.1, q.2)
  let y : S × ℝ := (f u₀, ell u₀)
  have hFproper : IsProperMap F :=
    hf.isProperMap.prodMap (isProperMap_id : IsProperMap (id : ℝ → ℝ))
  have hFcont : Continuous F := hFproper.continuous
  have hFsurj : Function.Surjective F := by
    rintro ⟨v, z⟩
    obtain ⟨u, hu⟩ := hs v
    exact ⟨(u, z), Prod.ext hu rfl⟩
  have hd : Tendsto (p ∘ F) (Filter.comap F (𝓝 y)) (𝓝 (p y)) := by
    rw [hFproper.isClosedMap.comap_nhds_eq hFcont y, tendsto_iff_comap]
    refine nhdsSet_le.2 ?_
    rintro ⟨u, z⟩ hq
    have he : F (u, z) = y := hq
    have hu : f u = f u₀ := congrArg Prod.fst he
    have hz : z = ell u₀ := congrArg Prod.snd he
    have hl : ell u = ell u₀ := hlevel u u₀ hu
    have heq : (u, z) = (u, ell u) := Prod.ext rfl (hz.trans hl.symm)
    rw [heq]
    have hlim := hp u
    change Tendsto (p ∘ F) (𝓝 (u, ell u)) (𝓝 (p (F (u, ell u)))) at hlim
    have himage : F (u, ell u) = y := Prod.ext hu hl
    rw [himage] at hlim
    exact hlim.le_comap
  have ht := tendsto_map'_iff.2 hd
  rw [Filter.map_comap_of_surjective hFsurj] at ht
  exact ht

/-- The source's pullback density continuity at every supporting graph point
descends to actual density continuity in the normal and level (p. 541).
Compact proper-map descent uses ALL points of each normal fiber; joint
continuity in the normal is a conclusion, not an additional assumption. -/
theorem continuousAt_density_of_trimming_pullback (hα : 0 < α) (hε : 0 < ε)
    (hball : closedBall (0 : E) ε ⊆ trimRegion α (halfSpaceProb μ))
    (hregular : ∀ u v : 𝕊, (∀ x ∈ trimRegion α (halfSpaceProb μ),
      ⟪(v : E), x⟫ ≤ trimRadius α (halfSpaceProb μ) u * ⟪(v : E), (u : E)⟫) → v = V u)
    (hV : Continuous V) {p : 𝕊 × ℝ → ℝ}
    (hp : ∀ u, ContinuousAt (fun q : 𝕊 × ℝ => p (V q.1, q.2))
      (u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)) (u : 𝕊) :
    ContinuousAt p (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u) :=
  continuousAt_descend_compact_level hV (surjective_trimming_normal hα hε hball hregular)
    (fun _v _w hvw => trimLevel_eq_of_normal_eq hα hε hball hregular hvw) hp u

end EmpiricalProcess
