/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuasiHadamardBootstrap

/-!
# Calculus rules for quasi-Hadamard differentiability

Sum, scalar-multiple, product and chain rules for the three quasi-Hadamard notions of
`Statistics/QuasiHadamard.lean` (`QuasiHadamardDirDiff`, `QuasiHadamardTwoSidedDiff`,
`QuasiHadamardDiff`), quasi-Lipschitz continuity, and the strictness of
`QuasiHadamardDiff ⇒ QuasiHadamardTwoSidedDiff`. Encodings as in `Statistics/QuasiHadamard.lean`:
the normed subspace `V₀` of the vector space `V` is a normed space `E₀` with a linear map
`ι : E₀ → V`, and the derivative is a total map `E₀ → F` that matters only on the tangent set.

Sources: E. Beutner and H. Zähle, *A modified functional delta method and its application to the
estimation of risk functionals*, J. Multivariate Anal. 101 (2010), 2452–2463 (BZ10), and
V. Krätschmer, A. Schied and H. Zähle, *Quasi-Hadamard differentiability of general risk
functionals and its application*, Statistics & Risk Modeling 32 (2015), 25–47 (KSZ15).

## Main declarations

* **Pairing.** `QuasiHadamardDirDiff.prodMk` (and the `TwoSided`, `Diff` versions): if `φ₁`, `φ₂`
  are quasi-Hadamard differentiable at `θ` along the same `ι`, `C₀`, then
  `v ↦ (φ₁ v, φ₂ v)` is, on `V_{φ₁} ∩ V_{φ₂}`, with derivative `h ↦ (φ₁' h, φ₂' h)`.
* **Chain rule with a Fréchet differentiable outer map.**
  `QuasiHadamardDirDiff.comp_hasFDerivWithinAt` (and the `TwoSided`, `Diff` versions): if `φ`
  maps `V_φ` into `F_ψ` and `ψ : F → G` has Fréchet derivative `ψ'` at `φ(θ)` within `F_ψ`,
  then `ψ ∘ φ` has derivative `ψ' ∘ φ'`. The chain rules `QuasiHadamardDirDiff.comp` and
  `QuasiHadamardDiff.comp` of `Statistics/QuasiHadamard.lean` (outer map Hadamard
  (directionally) differentiable tangentially to `φ'(C₀)`; the directional one is KSZ15,
  Lemma A.2, p. 43, with a possibly nonlinear outer derivative) already cover the `Dir` and
  `Diff` cases up to the step "Fréchet within `F_ψ` ⇒ Hadamard", so those two versions are
  near-duplicates kept for convenience (no tangent set for `ψ` to check). Only the two-sided
  version `QuasiHadamardTwoSidedDiff.comp_hasFDerivWithinAt` is new; it is what the sum,
  scalar and product rules below use in the two-sided case.
* **Sum and scalar multiples** (BZ10, Remark 2.4, pp. 2455–2456: a linear combination
  `∑ wᵢ ρ_{gᵢ}` of quasi-Hadamard differentiable distortion functionals has derivative
  `∑ wᵢ ρ̇_{gᵢ}`): `QuasiHadamardDirDiff.add`, `QuasiHadamardDirDiff.const_smul`,
  `QuasiHadamardDirDiff.sum` (finite linear combinations, domain `⋂ V_{φᵢ}`), with `TwoSided`
  and `Diff` versions; `quasiHadamardDiff_const` for constant maps.
* **Products** (the library's): `QuasiHadamardDirDiff.bilinear` for `v ↦ B(φ₁ v)(φ₂ v)` with a
  continuous bilinear `B`, derivative `h ↦ B(φ₁ θ)(φ₂' h) + B(φ₁' h)(φ₂ θ)`;
  `QuasiHadamardDirDiff.smul` for `v ↦ ψ(v) • φ(v)` with `ψ` real-valued, and `TwoSided`, `Diff`
  versions.
* **Quasi-Lipschitz continuity** (KSZ15, Definition A.3, p. 43): `QuasiLipschitzAt`.
  `quasiLipschitzAt_iff` is KSZ15, Lemma A.4 (pp. 43–44);
  `quasiLipschitzAt_iff_quasiHadamardDirDiff` is the remark after it (p. 44): quasi-Lipschitz
  continuity is quasi-Hadamard directional differentiability tangentially to `{0}` with
  derivative `0`; `QuasiHadamardDirDiff.quasiLipschitzAt` is KSZ15, Lemma A.5 (p. 44).
* **Strictness.** `quasiHadamardTwoSidedDiff_median` and `not_quasiHadamardDiff_median`: on
  `ℝ × ℝ`, `(x, y) ↦ median(x, y, 0)` is quasi-Hadamard differentiable at `0` in the two-sided
  sense of BZ10, Definition 2.1 (with `ι = id`), but has no linear quasi-Hadamard derivative. With
  `not_quasiHadamardTwoSidedDiff_max_meanOfCDF` (`Statistics/QuasiHadamardBootstrap.lean`) both
  implications `QuasiHadamardDiff ⇒ QuasiHadamardTwoSidedDiff ⇒ QuasiHadamardDirDiff` are strict.
  `quasiHadamardDirDiff_and_not_twoSided_max_meanOfCDF_dirac` instantiates the second example at
  the point mass at `0` (`meanOfCDF_dirac_zero`) with the weight `(1 + |t|)^{−2}`.

## Deviations

* KSZ15, Definition A.3, takes sequences `u_n ∈ V₀ ∖ {0}`; here `u_n ∈ E₀` is arbitrary (for
  `u_n = 0` both sides of the bound vanish), and `‖u_n‖ → 0` is in the norm of `E₀`.
* KSZ15, Lemma A.2, asks `φ(V_φ) ⊆ V_ψ` and Hadamard differentiability of the outer map
  tangentially to a set containing `φ'(C₀)`; that statement is `QuasiHadamardDirDiff.comp`. The
  Fréchet chain rule here is the library's.
-/

namespace EmpiricalProcess

open Filter Topology Set Asymptotics

section Calculus

variable {V E₀ F F₁ F₂ G : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {θ : V} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀}

/-- **Pairing** (directional): `v ↦ (φ₁ v, φ₂ v)` on `V_{φ₁} ∩ V_{φ₂}` with derivative
`h ↦ (φ₁' h, φ₂' h)`. -/
theorem QuasiHadamardDirDiff.prodMk {φ₁ : V → F₁} {φ₂ : V → F₂} {V₁ V₂ : Set V}
    {φ₁' : E₀ → F₁} {φ₂' : E₀ → F₂} (h₁ : QuasiHadamardDirDiff φ₁ V₁ θ ι C₀ φ₁')
    (h₂ : QuasiHadamardDirDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardDirDiff (fun v => (φ₁ v, φ₂ v)) (V₁ ∩ V₂) θ ι C₀ (fun h => (φ₁' h, φ₂' h)) :=
  ⟨h₁.continuousOn.prodMk h₂.continuousOn, fun t h h₀ h₀C ht ht0 hh hdom =>
    (h₁.tendsto t h h₀ h₀C ht ht0 hh fun n => (hdom n).1).prodMk_nhds
      (h₂.tendsto t h h₀ h₀C ht ht0 hh fun n => (hdom n).2)⟩

/-- **Pairing** (two-sided, BZ10, Definition 2.1). -/
theorem QuasiHadamardTwoSidedDiff.prodMk {φ₁ : V → F₁} {φ₂ : V → F₂} {V₁ V₂ : Set V}
    {φ₁' : E₀ → F₁} {φ₂' : E₀ → F₂} (h₁ : QuasiHadamardTwoSidedDiff φ₁ V₁ θ ι C₀ φ₁')
    (h₂ : QuasiHadamardTwoSidedDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardTwoSidedDiff (fun v => (φ₁ v, φ₂ v)) (V₁ ∩ V₂) θ ι C₀
      (fun h => (φ₁' h, φ₂' h)) :=
  ⟨h₁.continuousOn.prodMk h₂.continuousOn, fun t h h₀ h₀C ht ht0 hh hdom =>
    (h₁.tendsto t h h₀ h₀C ht ht0 hh fun n => (hdom n).1).prodMk_nhds
      (h₂.tendsto t h h₀ h₀C ht ht0 hh fun n => (hdom n).2)⟩

/-- **Pairing** (linear derivative). -/
theorem QuasiHadamardDiff.prodMk {φ₁ : V → F₁} {φ₂ : V → F₂} {V₁ V₂ : Set V}
    {φ₁' : E₀ → F₁} {φ₂' : E₀ → F₂} (h₁ : QuasiHadamardDiff φ₁ V₁ θ ι C₀ φ₁')
    (h₂ : QuasiHadamardDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardDiff (fun v => (φ₁ v, φ₂ v)) (V₁ ∩ V₂) θ ι C₀ (fun h => (φ₁' h, φ₂' h)) :=
  (quasiHadamardTwoSidedDiff_and_isLinearOn_iff).1
    ⟨h₁.quasiHadamardTwoSidedDiff.prodMk h₂.quasiHadamardTwoSidedDiff,
      fun x hx y hy => by
        simp only [h₁.isLinearOn.1 x hx y hy, h₂.isLinearOn.1 x hx y hy, Prod.mk_add_mk],
      fun c x hx => by simp only [h₁.isLinearOn.2 c x hx, h₂.isLinearOn.2 c x hx, Prod.smul_mk]⟩

/-- The sequential core of the Fréchet chain rule: if `t_n → 0`, `t_n ≠ 0`, and the quotients
`t_n⁻¹ (y_n − y)` converge to `L` with `y_n ∈ F_ψ`, then
`t_n⁻¹ (ψ(y_n) − ψ(y)) → ψ'(L)` for `ψ` Fréchet differentiable at `y` within `F_ψ`. -/
theorem tendsto_quot_comp_of_hasFDerivWithinAt {ψ : F → G} {ψ' : F →L[ℝ] G} {Fψ : Set F}
    {y : F} (hψ : HasFDerivWithinAt ψ ψ' Fψ y) {t : ℕ → ℝ} (ht : ∀ n, t n ≠ 0)
    (ht0 : Tendsto t atTop (𝓝 0)) {yn : ℕ → F} (hyn : ∀ n, yn n ∈ Fψ) {L : F}
    (hL : Tendsto (fun n => (t n)⁻¹ • (yn n - y)) atTop (𝓝 L)) :
    Tendsto (fun n => (t n)⁻¹ • (ψ (yn n) - ψ y)) atTop (𝓝 (ψ' L)) := by
  have hd : Tendsto (fun n => yn n - y) atTop (𝓝 0) := by
    have := ht0.smul hL
    rw [zero_smul] at this
    exact this.congr fun n => by rw [smul_smul, mul_inv_cancel₀ (ht n), one_smul]
  have := hψ.lim hd (Eventually.of_forall fun n => by simpa using hyn n) hL
  simpa only [add_sub_cancel] using this

/-- **Chain rule with a Fréchet differentiable outer map** (directional; the library's): if `φ`
maps `V_φ` into `F_ψ` and `ψ` has Fréchet derivative `ψ'` at `φ(θ)` within `F_ψ`, then `ψ ∘ φ` is
quasi-Hadamard directionally differentiable with derivative `ψ' ∘ φ'`. -/
theorem QuasiHadamardDirDiff.comp_hasFDerivWithinAt {φ : V → F} {Vφ : Set V} {φ' : E₀ → F}
    {ψ : F → G} {ψ' : F →L[ℝ] G} {Fψ : Set F} (hψ : HasFDerivWithinAt ψ ψ' Fψ (φ θ))
    (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') (hmaps : MapsTo φ Vφ Fψ) :
    QuasiHadamardDirDiff (ψ ∘ φ) Vφ θ ι C₀ (ψ' ∘ φ') :=
  ⟨ψ'.continuous.comp_continuousOn hφ.continuousOn, fun t h h₀ h₀C ht ht0 hh hdom =>
    tendsto_quot_comp_of_hasFDerivWithinAt hψ (fun n => (ht n).ne') ht0
      (fun n => hmaps (hdom n)) (hφ.tendsto t h h₀ h₀C ht ht0 hh hdom)⟩

/-- **Chain rule with a Fréchet differentiable outer map** (two-sided). -/
theorem QuasiHadamardTwoSidedDiff.comp_hasFDerivWithinAt {φ : V → F} {Vφ : Set V}
    {φ' : E₀ → F} {ψ : F → G} {ψ' : F →L[ℝ] G} {Fψ : Set F}
    (hψ : HasFDerivWithinAt ψ ψ' Fψ (φ θ)) (hφ : QuasiHadamardTwoSidedDiff φ Vφ θ ι C₀ φ')
    (hmaps : MapsTo φ Vφ Fψ) : QuasiHadamardTwoSidedDiff (ψ ∘ φ) Vφ θ ι C₀ (ψ' ∘ φ') :=
  ⟨ψ'.continuous.comp_continuousOn hφ.continuousOn, fun t h h₀ h₀C ht ht0 hh hdom =>
    tendsto_quot_comp_of_hasFDerivWithinAt hψ ht ht0 (fun n => hmaps (hdom n))
      (hφ.tendsto t h h₀ h₀C ht ht0 hh hdom)⟩

/-- **Chain rule with a Fréchet differentiable outer map** (linear derivative). -/
theorem QuasiHadamardDiff.comp_hasFDerivWithinAt {φ : V → F} {Vφ : Set V} {φ' : E₀ → F}
    {ψ : F → G} {ψ' : F →L[ℝ] G} {Fψ : Set F} (hψ : HasFDerivWithinAt ψ ψ' Fψ (φ θ))
    (hφ : QuasiHadamardDiff φ Vφ θ ι C₀ φ') (hmaps : MapsTo φ Vφ Fψ) :
    QuasiHadamardDiff (ψ ∘ φ) Vφ θ ι C₀ (ψ' ∘ φ') :=
  (quasiHadamardTwoSidedDiff_and_isLinearOn_iff).1
    ⟨hφ.quasiHadamardTwoSidedDiff.comp_hasFDerivWithinAt hψ hmaps,
      fun x hx y hy => by simp only [Function.comp_apply, hφ.isLinearOn.1 x hx y hy, map_add],
      fun c x hx => by simp only [Function.comp_apply, hφ.isLinearOn.2 c x hx, map_smul]⟩

/-- Constant maps are quasi-Hadamard differentiable, with derivative `0`, for every domain. -/
theorem quasiHadamardDiff_const (c : F) (Vφ : Set V) :
    QuasiHadamardDiff (fun _ : V => c) Vφ θ ι C₀ (0 : E₀ → F) :=
  ⟨continuousOn_const, ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩,
    fun _ _ _ _ _ _ _ _ => by simp⟩

/-- `QuasiHadamardDirDiff` for constant maps. -/
theorem quasiHadamardDirDiff_const (c : F) (Vφ : Set V) :
    QuasiHadamardDirDiff (fun _ : V => c) Vφ θ ι C₀ (0 : E₀ → F) :=
  (quasiHadamardDiff_const c Vφ).quasiHadamardDirDiff

/-- `QuasiHadamardTwoSidedDiff` for constant maps. -/
theorem quasiHadamardTwoSidedDiff_const (c : F) (Vφ : Set V) :
    QuasiHadamardTwoSidedDiff (fun _ : V => c) Vφ θ ι C₀ (0 : E₀ → F) :=
  (quasiHadamardDiff_const c Vφ).quasiHadamardTwoSidedDiff

/-- The addition map `F × F → F` as a continuous linear map has itself as Fréchet derivative. -/
private theorem hasFDerivWithinAt_add_fst_snd (s : Set (F × F)) (p : F × F) :
    HasFDerivWithinAt (fun q : F × F => q.1 + q.2)
      (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F) s p :=
  (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).hasFDerivWithinAt

/-- **Sum rule** (directional; BZ10, Remark 2.4, pp. 2455–2456, for two summands). -/
theorem QuasiHadamardDirDiff.add {φ₁ φ₂ : V → F} {V₁ V₂ : Set V} {φ₁' φ₂' : E₀ → F}
    (h₁ : QuasiHadamardDirDiff φ₁ V₁ θ ι C₀ φ₁') (h₂ : QuasiHadamardDirDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardDirDiff (φ₁ + φ₂) (V₁ ∩ V₂) θ ι C₀ (φ₁' + φ₂') := by
  have := (h₁.prodMk h₂).comp_hasFDerivWithinAt (hasFDerivWithinAt_add_fst_snd univ _)
    (mapsTo_univ _ _)
  convert this using 1 <;> funext x <;> simp

/-- **Sum rule** (two-sided). -/
theorem QuasiHadamardTwoSidedDiff.add {φ₁ φ₂ : V → F} {V₁ V₂ : Set V} {φ₁' φ₂' : E₀ → F}
    (h₁ : QuasiHadamardTwoSidedDiff φ₁ V₁ θ ι C₀ φ₁')
    (h₂ : QuasiHadamardTwoSidedDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardTwoSidedDiff (φ₁ + φ₂) (V₁ ∩ V₂) θ ι C₀ (φ₁' + φ₂') := by
  have := (h₁.prodMk h₂).comp_hasFDerivWithinAt (hasFDerivWithinAt_add_fst_snd univ _)
    (mapsTo_univ _ _)
  convert this using 1 <;> funext x <;> simp

/-- **Sum rule** (linear derivative). -/
theorem QuasiHadamardDiff.add {φ₁ φ₂ : V → F} {V₁ V₂ : Set V} {φ₁' φ₂' : E₀ → F}
    (h₁ : QuasiHadamardDiff φ₁ V₁ θ ι C₀ φ₁') (h₂ : QuasiHadamardDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardDiff (φ₁ + φ₂) (V₁ ∩ V₂) θ ι C₀ (φ₁' + φ₂') := by
  have := (h₁.prodMk h₂).comp_hasFDerivWithinAt (hasFDerivWithinAt_add_fst_snd univ _)
    (mapsTo_univ _ _)
  convert this using 1 <;> funext x <;> simp

/-- **Scalar multiples** (directional): `c • φ` has derivative `c • φ'`. -/
theorem QuasiHadamardDirDiff.const_smul {φ : V → F} {Vφ : Set V} {φ' : E₀ → F}
    (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') (c : ℝ) :
    QuasiHadamardDirDiff (c • φ) Vφ θ ι C₀ (c • φ') :=
  hφ.comp_hasFDerivWithinAt (c • ContinuousLinearMap.id ℝ F).hasFDerivWithinAt (mapsTo_univ _ _)

/-- **Scalar multiples** (two-sided). -/
theorem QuasiHadamardTwoSidedDiff.const_smul {φ : V → F} {Vφ : Set V} {φ' : E₀ → F}
    (hφ : QuasiHadamardTwoSidedDiff φ Vφ θ ι C₀ φ') (c : ℝ) :
    QuasiHadamardTwoSidedDiff (c • φ) Vφ θ ι C₀ (c • φ') :=
  hφ.comp_hasFDerivWithinAt (c • ContinuousLinearMap.id ℝ F).hasFDerivWithinAt (mapsTo_univ _ _)

/-- **Scalar multiples** (linear derivative). -/
theorem QuasiHadamardDiff.const_smul {φ : V → F} {Vφ : Set V} {φ' : E₀ → F}
    (hφ : QuasiHadamardDiff φ Vφ θ ι C₀ φ') (c : ℝ) :
    QuasiHadamardDiff (c • φ) Vφ θ ι C₀ (c • φ') :=
  hφ.comp_hasFDerivWithinAt (c • ContinuousLinearMap.id ℝ F).hasFDerivWithinAt (mapsTo_univ _ _)

/-- **Finite linear combinations** (directional; BZ10, Remark 2.4, pp. 2455–2456): if each `φᵢ`,
`i ∈ s`, is quasi-Hadamard directionally differentiable with derivative `φᵢ'` on `Vᵢ`, then
`∑ᵢ cᵢ φᵢ` is, on `⋂_{i ∈ s} Vᵢ`, with derivative `∑ᵢ cᵢ φᵢ'`. -/
theorem QuasiHadamardDirDiff.sum {ι' : Type*} (s : Finset ι') {φ : ι' → V → F}
    {Vi : ι' → Set V} {φ' : ι' → E₀ → F} (c : ι' → ℝ)
    (hφ : ∀ i ∈ s, QuasiHadamardDirDiff (φ i) (Vi i) θ ι C₀ (φ' i)) :
    QuasiHadamardDirDiff (∑ i ∈ s, c i • φ i) (⋂ i ∈ s, Vi i) θ ι C₀
      (∑ i ∈ s, c i • φ' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    convert quasiHadamardDirDiff_const (θ := θ) (ι := ι) (C₀ := C₀) (0 : F) univ using 1
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.set_biInter_insert]
    exact ((hφ j (Finset.mem_insert_self j s)).const_smul (c j)).add
      (ih fun i hi => hφ i (Finset.mem_insert_of_mem hi))

/-- **Finite linear combinations** (two-sided). -/
theorem QuasiHadamardTwoSidedDiff.sum {ι' : Type*} (s : Finset ι') {φ : ι' → V → F}
    {Vi : ι' → Set V} {φ' : ι' → E₀ → F} (c : ι' → ℝ)
    (hφ : ∀ i ∈ s, QuasiHadamardTwoSidedDiff (φ i) (Vi i) θ ι C₀ (φ' i)) :
    QuasiHadamardTwoSidedDiff (∑ i ∈ s, c i • φ i) (⋂ i ∈ s, Vi i) θ ι C₀
      (∑ i ∈ s, c i • φ' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    convert quasiHadamardTwoSidedDiff_const (θ := θ) (ι := ι) (C₀ := C₀) (0 : F) univ using 1
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.set_biInter_insert]
    exact ((hφ j (Finset.mem_insert_self j s)).const_smul (c j)).add
      (ih fun i hi => hφ i (Finset.mem_insert_of_mem hi))

/-- **Finite linear combinations** (linear derivative). -/
theorem QuasiHadamardDiff.sum {ι' : Type*} (s : Finset ι') {φ : ι' → V → F}
    {Vi : ι' → Set V} {φ' : ι' → E₀ → F} (c : ι' → ℝ)
    (hφ : ∀ i ∈ s, QuasiHadamardDiff (φ i) (Vi i) θ ι C₀ (φ' i)) :
    QuasiHadamardDiff (∑ i ∈ s, c i • φ i) (⋂ i ∈ s, Vi i) θ ι C₀
      (∑ i ∈ s, c i • φ' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    convert quasiHadamardDiff_const (θ := θ) (ι := ι) (C₀ := C₀) (0 : F) univ using 1
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.set_biInter_insert]
    exact ((hφ j (Finset.mem_insert_self j s)).const_smul (c j)).add
      (ih fun i hi => hφ i (Finset.mem_insert_of_mem hi))

/-- The Fréchet derivative of a continuous bilinear map `(a, b) ↦ B a b` at `p`:
`q ↦ B p.1 q.2 + B q.1 p.2`. -/
private theorem hasFDerivWithinAt_bilinear (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (s : Set (F₁ × F₂))
    (p : F₁ × F₂) :
    HasFDerivWithinAt (fun q : F₁ × F₂ => B q.1 q.2) (B.isBoundedBilinearMap.deriv p) s p :=
  (B.isBoundedBilinearMap.hasFDerivAt p).hasFDerivWithinAt

/-- **Product rule** for a continuous bilinear map (directional; the library's): `v ↦ B(φ₁ v)(φ₂ v)`
on `V_{φ₁} ∩ V_{φ₂}`, with derivative `h ↦ B(φ₁ θ)(φ₂' h) + B(φ₁' h)(φ₂ θ)`. -/
theorem QuasiHadamardDirDiff.bilinear (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {φ₁ : V → F₁} {φ₂ : V → F₂}
    {V₁ V₂ : Set V} {φ₁' : E₀ → F₁} {φ₂' : E₀ → F₂}
    (h₁ : QuasiHadamardDirDiff φ₁ V₁ θ ι C₀ φ₁') (h₂ : QuasiHadamardDirDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardDirDiff (fun v => B (φ₁ v) (φ₂ v)) (V₁ ∩ V₂) θ ι C₀
      (fun h => B (φ₁ θ) (φ₂' h) + B (φ₁' h) (φ₂ θ)) :=
  (h₁.prodMk h₂).comp_hasFDerivWithinAt (hasFDerivWithinAt_bilinear B univ _) (mapsTo_univ _ _)

/-- **Product rule** for a continuous bilinear map (two-sided). -/
theorem QuasiHadamardTwoSidedDiff.bilinear (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {φ₁ : V → F₁}
    {φ₂ : V → F₂} {V₁ V₂ : Set V} {φ₁' : E₀ → F₁} {φ₂' : E₀ → F₂}
    (h₁ : QuasiHadamardTwoSidedDiff φ₁ V₁ θ ι C₀ φ₁')
    (h₂ : QuasiHadamardTwoSidedDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardTwoSidedDiff (fun v => B (φ₁ v) (φ₂ v)) (V₁ ∩ V₂) θ ι C₀
      (fun h => B (φ₁ θ) (φ₂' h) + B (φ₁' h) (φ₂ θ)) :=
  (h₁.prodMk h₂).comp_hasFDerivWithinAt (hasFDerivWithinAt_bilinear B univ _) (mapsTo_univ _ _)

/-- **Product rule** for a continuous bilinear map (linear derivative). -/
theorem QuasiHadamardDiff.bilinear (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {φ₁ : V → F₁} {φ₂ : V → F₂}
    {V₁ V₂ : Set V} {φ₁' : E₀ → F₁} {φ₂' : E₀ → F₂}
    (h₁ : QuasiHadamardDiff φ₁ V₁ θ ι C₀ φ₁') (h₂ : QuasiHadamardDiff φ₂ V₂ θ ι C₀ φ₂') :
    QuasiHadamardDiff (fun v => B (φ₁ v) (φ₂ v)) (V₁ ∩ V₂) θ ι C₀
      (fun h => B (φ₁ θ) (φ₂' h) + B (φ₁' h) (φ₂ θ)) :=
  (h₁.prodMk h₂).comp_hasFDerivWithinAt (hasFDerivWithinAt_bilinear B univ _) (mapsTo_univ _ _)

/-- **Product with a real-valued map** (directional): `v ↦ ψ(v) • φ(v)` with derivative
`h ↦ ψ(θ) • φ'(h) + ψ'(h) • φ(θ)`. -/
theorem QuasiHadamardDirDiff.smul {ψ : V → ℝ} {φ : V → F} {Vψ Vφ : Set V} {ψ' : E₀ → ℝ}
    {φ' : E₀ → F} (hψ : QuasiHadamardDirDiff ψ Vψ θ ι C₀ ψ')
    (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') :
    QuasiHadamardDirDiff (fun v => ψ v • φ v) (Vψ ∩ Vφ) θ ι C₀
      (fun h => ψ θ • φ' h + ψ' h • φ θ) :=
  hψ.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hφ

/-- **Product with a real-valued map** (two-sided). -/
theorem QuasiHadamardTwoSidedDiff.smul {ψ : V → ℝ} {φ : V → F} {Vψ Vφ : Set V}
    {ψ' : E₀ → ℝ} {φ' : E₀ → F} (hψ : QuasiHadamardTwoSidedDiff ψ Vψ θ ι C₀ ψ')
    (hφ : QuasiHadamardTwoSidedDiff φ Vφ θ ι C₀ φ') :
    QuasiHadamardTwoSidedDiff (fun v => ψ v • φ v) (Vψ ∩ Vφ) θ ι C₀
      (fun h => ψ θ • φ' h + ψ' h • φ θ) :=
  hψ.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hφ

/-- **Product with a real-valued map** (linear derivative). -/
theorem QuasiHadamardDiff.smul {ψ : V → ℝ} {φ : V → F} {Vψ Vφ : Set V} {ψ' : E₀ → ℝ}
    {φ' : E₀ → F} (hψ : QuasiHadamardDiff ψ Vψ θ ι C₀ ψ')
    (hφ : QuasiHadamardDiff φ Vφ θ ι C₀ φ') :
    QuasiHadamardDiff (fun v => ψ v • φ v) (Vψ ∩ Vφ) θ ι C₀
      (fun h => ψ θ • φ' h + ψ' h • φ θ) :=
  hψ.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hφ

end Calculus

section QuasiLipschitz

variable {V E₀ F : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : V → F} {Vφ : Set V} {θ : V} {ι : E₀ →ₗ[ℝ] V}

/-- **Quasi-Lipschitz continuity** (Krätschmer, Schied and Zähle (2015), Definition A.3, p. 43):
`φ` is quasi-Lipschitz continuous at `θ` along `V₀` (encoded by `ι : E₀ → V`) if
`‖φ(θ + ι(u_n)) − φ(θ)‖ = O(‖u_n‖)` for every sequence `u_n → 0` in `E₀` with
`θ + ι(u_n) ∈ V_φ`. KSZ15 take `u_n ≠ 0`; for `u_n = 0` both sides vanish. KSZ15 also assume
`θ ∈ V_f`; that assumption is dropped (it is used neither here nor in
`quasiLipschitzAt_iff`). -/
def QuasiLipschitzAt (φ : V → F) (Vφ : Set V) (θ : V) (ι : E₀ →ₗ[ℝ] V) : Prop :=
  ∀ u : ℕ → E₀, (∀ n, θ + ι (u n) ∈ Vφ) → Tendsto u atTop (𝓝 0) →
    (fun n => φ (θ + ι (u n)) - φ θ) =O[atTop] fun n => ‖u n‖

/-- **Krätschmer, Schied and Zähle (2015), Lemma A.4** (pp. 43–44): quasi-Lipschitz continuity
at `θ` along `V₀` is equivalent to `‖φ(θ + t_n ι(v_n)) − φ(θ)‖ = o(t_n)` for all `t_n > 0`,
`t_n → 0`, and `v_n → 0` in `E₀` with `θ + t_n ι(v_n) ∈ V_φ`. The proof of the converse follows
KSZ15: along a sequence violating the `O`-bound, first `t_n = ‖u_n‖^{1/2}` shows
`φ(θ + ι(u_n)) → φ(θ)`, then `t_n = ‖φ(θ + ι(u_n)) − φ(θ)‖` gives a quotient of norm `1`. -/
theorem quasiLipschitzAt_iff :
    QuasiLipschitzAt φ Vφ θ ι ↔ ∀ (t : ℕ → ℝ) (v : ℕ → E₀), (∀ n, 0 < t n) →
      Tendsto t atTop (𝓝 0) → Tendsto v atTop (𝓝 0) → (∀ n, θ + t n • ι (v n) ∈ Vφ) →
      Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • ι (v n)) - φ θ)) atTop (𝓝 0) := by
  constructor
  · intro hL t v ht ht0 hv hdom
    have hu : Tendsto (fun n => t n • v n) atTop (𝓝 0) := by
      simpa using ht0.smul hv
    obtain ⟨c, hc⟩ := isBigO_iff.1
      (hL (fun n => t n • v n) (fun n => by simpa [map_smul] using hdom n) hu)
    have hb : Tendsto (fun n => c * ‖v n‖) atTop (𝓝 0) := by
      simpa using (hv.norm).const_mul c
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hc] with n hn
    rw [map_smul, norm_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (ht n)] at hn
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (ht n)]
    calc (t n)⁻¹ * ‖φ (θ + t n • ι (v n)) - φ θ‖ ≤ (t n)⁻¹ * (c * (t n * ‖v n‖)) :=
          mul_le_mul_of_nonneg_left hn (inv_nonneg.2 (ht n).le)
      _ = c * ‖v n‖ := by field_simp [(ht n).ne']
  · intro hT u hdom hu
    by_contra hnot
    rw [isBigO_iff] at hnot
    push Not at hnot
    -- for each `k`, an index `N k ≥ k` with `(k + 1) ‖u_{N k}‖ < ‖f_{N k}‖`
    have hex : ∀ k : ℕ, ∃ n, k ≤ n ∧
        ((k : ℝ) + 1) * ‖u n‖ < ‖φ (θ + ι (u n)) - φ θ‖ := by
      intro k
      obtain ⟨n, hn, h⟩ := ((hnot ((k : ℝ) + 1)).and_eventually (eventually_ge_atTop k)).exists
      exact ⟨n, h, by simpa [norm_norm] using hn⟩
    choose N hNk hN using hex
    have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hNk tendsto_id
    set u' : ℕ → E₀ := fun k => u (N k) with hu'
    set f' : ℕ → F := fun k => φ (θ + ι (u' k)) - φ θ with hf'
    have hu'0 : Tendsto u' atTop (𝓝 0) := hu.comp hNt
    have hf'pos : ∀ k, 0 < ‖f' k‖ := fun k =>
      lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hN k)
    have hu'pos : ∀ k, 0 < ‖u' k‖ := by
      intro k
      refine norm_pos_iff.2 fun h0 => (hf'pos k).ne' ?_
      simp only [hf', h0, map_zero, add_zero, sub_self, norm_zero]
    have hdom' : ∀ k (s : ℝ), s ≠ 0 → θ + s • ι (s⁻¹ • u' k) ∈ Vφ := by
      intro k s hs
      rw [map_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
      exact hdom (N k)
    have hquot : ∀ k (s : ℝ), s ≠ 0 →
        φ (θ + s • ι (s⁻¹ • u' k)) - φ θ = f' k := by
      intro k s hs
      rw [map_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
    -- Step 1: `f'_k → 0`, through `t_k = ‖u'_k‖^{1/2}`
    set s : ℕ → ℝ := fun k => Real.sqrt ‖u' k‖ with hs
    have hspos : ∀ k, 0 < s k := fun k => Real.sqrt_pos.2 (hu'pos k)
    have hs0 : Tendsto s atTop (𝓝 0) := by
      have hn : Tendsto (fun k => ‖u' k‖) atTop (𝓝 0) := by simpa using hu'0.norm
      have := (Real.continuous_sqrt.tendsto 0).comp hn
      rw [Real.sqrt_zero] at this
      exact this
    have hv1 : Tendsto (fun k => (s k)⁻¹ • u' k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => le_of_eq ?_) hs0
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hspos k)]
      have : s k * s k = ‖u' k‖ := Real.mul_self_sqrt (norm_nonneg (u' k))
      rw [← this, ← mul_assoc, inv_mul_cancel₀ (hspos k).ne', one_mul]
    have h1 := hT s (fun k => (s k)⁻¹ • u' k) hspos hs0 hv1
      (fun k => hdom' k (s k) (hspos k).ne')
    simp only [fun k => hquot k (s k) (hspos k).ne'] at h1
    have hf'0 : Tendsto f' atTop (𝓝 0) := by
      have := hs0.smul h1
      rw [zero_smul] at this
      exact this.congr fun k => by
        rw [smul_smul, mul_inv_cancel₀ (hspos k).ne', one_smul]
    -- Step 2: `t_k = ‖f'_k‖` gives quotients of norm `1`
    have hτ0 : Tendsto (fun k => ‖f' k‖) atTop (𝓝 0) := by simpa using hf'0.norm
    have hv2 : Tendsto (fun k => ‖f' k‖⁻¹ • u' k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hf'pos k)]
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [mul_one_div, le_div_iff₀ hk]
      linarith [hN k]
    have h2 := hT (fun k => ‖f' k‖) (fun k => ‖f' k‖⁻¹ • u' k) hf'pos hτ0 hv2
      (fun k => hdom' k _ (hf'pos k).ne')
    simp only [fun k => hquot k _ (hf'pos k).ne'] at h2
    have h3 := h2.norm
    rw [norm_zero] at h3
    have h4 : (fun k => ‖‖f' k‖⁻¹ • f' k‖) = fun _ => (1 : ℝ) := by
      funext k
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hf'pos k).ne']
    rw [h4] at h3
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

/-- **Quasi-Lipschitz continuity is quasi-Hadamard differentiability tangentially to `{0}`**
with derivative `0` (Krätschmer, Schied and Zähle (2015), remark after Lemma A.4, p. 44). -/
theorem quasiLipschitzAt_iff_quasiHadamardDirDiff :
    QuasiLipschitzAt φ Vφ θ ι ↔ QuasiHadamardDirDiff φ Vφ θ ι {0} (0 : E₀ → F) := by
  rw [quasiLipschitzAt_iff]
  constructor
  · intro hT
    refine ⟨continuousOn_const, fun t h h₀ h₀C ht ht0 hh hdom => ?_⟩
    rw [mem_singleton_iff] at h₀C
    subst h₀C
    simpa using hT t h ht ht0 hh hdom
  · intro hφ t v ht ht0 hv hdom
    simpa using hφ.tendsto t v 0 rfl ht ht0 hv hdom

/-- **Krätschmer, Schied and Zähle (2015), Lemma A.5** (p. 44): a quasi-Hadamard directional
derivative tangentially to a set `C₀ ∋ 0` with `φ'(0) = 0` makes `φ` quasi-Lipschitz continuous
at `θ` along `V₀`. -/
theorem QuasiHadamardDirDiff.quasiLipschitzAt {C₀ : Set E₀} {φ' : E₀ → F}
    (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') (h0 : (0 : E₀) ∈ C₀) (hφ0 : φ' 0 = 0) :
    QuasiLipschitzAt φ Vφ θ ι :=
  quasiLipschitzAt_iff_quasiHadamardDirDiff.2
    ⟨continuousOn_const, fun t h h₀ h₀C ht ht0 hh hdom => by
      rw [mem_singleton_iff] at h₀C
      subst h₀C
      simpa [hφ0] using hφ.tendsto t h 0 h0 ht ht0 hh hdom⟩

/-- Lemma A.5 of Krätschmer, Schied and Zähle (2015) with `φ'(0) = 0` replaced by `θ ∈ V_φ`
(which forces `φ'(0) = 0`, `QuasiHadamardDirDiff.map_zero`). -/
theorem QuasiHadamardDirDiff.quasiLipschitzAt_of_mem {C₀ : Set E₀} {φ' : E₀ → F}
    (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') (h0 : (0 : E₀) ∈ C₀) (hθ : θ ∈ Vφ) :
    QuasiLipschitzAt φ Vφ θ ι :=
  hφ.quasiLipschitzAt h0 (hφ.map_zero h0 hθ)

end QuasiLipschitz

section Strictness

/-- The median of `(x, y, 0)`, written as `x + y − max(x, y, 0) − min(x, y, 0)`. It is
continuous, odd and positively homogeneous, but not linear. (The library's example.) -/
noncomputable def medianZero (p : ℝ × ℝ) : ℝ :=
  p.1 + p.2 - max (max p.1 p.2) 0 - min (min p.1 p.2) 0

theorem continuous_medianZero : Continuous medianZero :=
  (((continuous_fst.add continuous_snd).sub ((continuous_fst.max continuous_snd).max
    continuous_const)).sub ((continuous_fst.min continuous_snd).min continuous_const))

/-- `medianZero` is homogeneous of degree one for every real factor. -/
theorem medianZero_smul (t : ℝ) (p : ℝ × ℝ) : medianZero (t • p) = t * medianZero p := by
  have hpos : ∀ c : ℝ, 0 ≤ c → ∀ q : ℝ × ℝ, medianZero (c • q) = c * medianZero q := by
    intro c hc q
    simp only [medianZero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have e1 : max (max (c * q.1) (c * q.2)) 0 = c * max (max q.1 q.2) 0 := by
      rw [← mul_max_of_nonneg _ _ hc, ← mul_zero c, ← mul_max_of_nonneg _ _ hc, mul_zero]
    have e2 : min (min (c * q.1) (c * q.2)) 0 = c * min (min q.1 q.2) 0 := by
      rw [← mul_min_of_nonneg _ _ hc, ← mul_zero c, ← mul_min_of_nonneg _ _ hc, mul_zero]
    rw [e1, e2]
    ring
  have hneg : ∀ q : ℝ × ℝ, medianZero (-q) = -medianZero q := by
    intro q
    have h1 : ∀ a : ℝ, max (-a) 0 = -min a 0 := fun a => by simpa using max_neg_neg a 0
    have h2 : ∀ a : ℝ, min (-a) 0 = -max a 0 := fun a => by simpa using min_neg_neg a 0
    simp only [medianZero, Prod.fst_neg, Prod.snd_neg, max_neg_neg, min_neg_neg, h1, h2]
    ring
  rcases le_total 0 t with ht | ht
  · exact hpos t ht p
  · have : t • p = -((-t) • p) := by rw [neg_smul, neg_neg]
    rw [this, hneg, hpos (-t) (neg_nonneg.2 ht)]
    ring

theorem medianZero_zero : medianZero 0 = 0 := by simp [medianZero]

/-- **A two-sided quasi-Hadamard derivative that is not linear**: `medianZero` is
quasi-Hadamard differentiable at `0` in the two-sided sense of Beutner and Zähle (2010),
Definition 2.1 (p. 2454), with `V = V₀ = ℝ × ℝ` (`ι = id`), domain and tangent set `ℝ × ℝ`,
and derivative `medianZero` itself. -/
theorem quasiHadamardTwoSidedDiff_median :
    QuasiHadamardTwoSidedDiff medianZero univ 0 LinearMap.id univ medianZero := by
  refine ⟨continuous_medianZero.continuousOn, fun t h h₀ _ ht _ hh _ => ?_⟩
  have e : ∀ n, (t n)⁻¹ • (medianZero (0 + t n • (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (h n)) -
      medianZero 0) =
      medianZero (h n) := by
    intro n
    rw [LinearMap.id_apply, zero_add, medianZero_smul, medianZero_zero, sub_zero, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (ht n), one_mul]
  simp only [e]
  exact (continuous_medianZero.tendsto h₀).comp hh

/-- **Strictness of `QuasiHadamardDiff ⇒ QuasiHadamardTwoSidedDiff`**: `medianZero` has no
linear quasi-Hadamard derivative at `0` (with `ι = id`, domain and tangent set `ℝ × ℝ`): any
derivative must equal `medianZero` (constant directions), which is not additive. -/
theorem not_quasiHadamardDiff_median (φ' : ℝ × ℝ → ℝ) :
    ¬ QuasiHadamardDiff medianZero univ 0 LinearMap.id univ φ' := by
  intro hφ
  have hval : ∀ h, φ' h = medianZero h := by
    intro h
    have hT := hφ.tendsto (fun n => 1 / ((n : ℝ) + 1)) (fun _ => h) h (mem_univ _)
      (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
      (fun _ => mem_univ _)
    refine tendsto_nhds_unique hT (tendsto_const_nhds.congr fun n => ?_)
    have hn : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    rw [LinearMap.id_apply, zero_add, medianZero_smul, medianZero_zero, sub_zero, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hadd := hφ.isLinearOn.1 (1, 0) (mem_univ _) (0, 1) (mem_univ _)
  rw [hval, hval, hval] at hadd
  norm_num [medianZero] at hadd

end Strictness

section MeanWitness

open MeasureTheory
open scoped BoundedContinuousFunction

/-- The distribution function of the point mass at `0`, `1_{[0,∞)}`: symmetric, with mean `0`. -/
theorem meanOfCDF_dirac_zero :
    meanOfCDF ((Ici (0 : ℝ)).indicator fun _ => (1 : ℝ)) = 0 := by
  simp [meanOfCDF]

theorem integrable_meanOfCDF_dirac_zero :
    Integrable (fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t -
      (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t) := by
  simp

/-- **Strictness of `QuasiHadamardTwoSidedDiff ⇒ QuasiHadamardDirDiff`, instantiated**: at the
point mass at `0` and with the polynomial weight `(1 + |t|)^{−2}` (`∫ w > 0`), the positive part
of the mean is quasi-Hadamard directionally differentiable
(`quasiHadamardDirDiff_max_meanOfCDF`) but has no two-sided quasi-Hadamard derivative
(`not_quasiHadamardTwoSidedDiff_max_meanOfCDF`). With `quasiHadamardTwoSidedDiff_median` and
`not_quasiHadamardDiff_median` this exhibits both strict implications. -/
theorem quasiHadamardDirDiff_and_not_twoSided_max_meanOfCDF_dirac :
    QuasiHadamardDirDiff (fun G => max (meanOfCDF G) 0) univ
        ((Ici (0 : ℝ)).indicator fun _ => (1 : ℝ))
        (weightedEmbed fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) univ
        (fun g => max (-weightedIntegral (integrable_polyWeight (by norm_num : (1 : ℝ) < 2)) g)
          0) ∧
      ∀ φ' : (ℝ →ᵇ ℝ) → ℝ, ¬ QuasiHadamardTwoSidedDiff (fun G => max (meanOfCDF G) 0) univ
        ((Ici (0 : ℝ)).indicator fun _ => (1 : ℝ))
        (weightedEmbed fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) univ φ' :=
  ⟨quasiHadamardDirDiff_max_meanOfCDF _ integrable_meanOfCDF_dirac_zero meanOfCDF_dirac_zero,
    fun φ' => not_quasiHadamardTwoSidedDiff_max_meanOfCDF
      (integrable_polyWeight (by norm_num : (1 : ℝ) < 2))
      (integral_polyWeight_pos (by norm_num : (1 : ℝ) < 2)).ne'
      integrable_meanOfCDF_dirac_zero meanOfCDF_dirac_zero φ'⟩

end MeanWitness

end EmpiricalProcess
