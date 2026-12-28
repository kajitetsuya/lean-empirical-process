/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethod
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.WeakConvergence

/-!
# Quasi-Hadamard differentiability and the modified delta method

E. Beutner and H. Zähle, *A modified functional delta method and its application to the
estimation of risk functionals*, J. Multivariate Anal. 101 (2010), 2452–2463 (cited as BZ10), and
*Functional delta-method for the bootstrap of quasi-Hadamard differentiable functionals*,
Electron. J. Stat. 10 (2016), 1181–1222 (cited as BZ16).

## Setting and encoding

`V` is a real vector space without any norm, `φ : V_φ ⊆ V → F` with `F` a real normed space.
BZ10, Definition 2.1 (p. 2454), takes a subspace `V₀ ⊆ V` carrying its own norm `‖·‖_{V₀}`
(which need not extend to a norm on `V`) and a tangent set `C₀ ⊆ V₀`. The library encodes the
normed subspace as a real normed space `E₀` together with a linear map `ι : E₀ →ₗ[ℝ] V` (the
inclusion); injectivity of `ι` is never used and is not assumed, so `E₀` may also be a space of
"parameters" of perturbations. The tangent set `C₀` is a subset of `E₀`, and the derivative is a
total map `φ' : E₀ → F` whose values off `C₀` are irrelevant to the definition. As in
`DirectionalDelta/Basic.lean`, `φ` is a total map with domain `Vφ`, values off `Vφ` are unused,
and membership `θ ∈ Vφ` is not part of the definition. Unlike classical Hadamard
differentiability, `θ` need not lie in `ι(E₀)` (BZ10, p. 2454: "it is not required that
`θ ∈ V₀`"); in the application `θ` is a distribution function and `E₀` a space of increments.

This encoding makes the basic reduction, a change of variables `v = θ + ι x`, immediate:
`quasiHadamardDirDiff_iff_hadamardDirDiff` — `φ` is quasi-Hadamard directionally differentiable
at `θ` along `ι` iff the pulled-back map `x ↦ φ(θ + ι x)` on the normed space `E₀` is Hadamard
directionally differentiable at `0` (in the sense of `HadamardDirDiff`). All results below are
transported along this equivalence from `DirectionalDelta/Basic.lean` and
`Statistics/DeltaMethod.lean`.

## Directional versus differentiable

* `QuasiHadamardDirDiff` — the definition of BZ16, Definition C.3 (p. 1214): increments
  `ε_n ∈ (0, ∞)`, `ε_n → 0`, and a derivative that is only required to be continuous on `C₀`. In
  the library's naming this is the *directional* notion.
* `QuasiHadamardDiff` — the library's two-sided linear notion: `t_n ≠ 0`, and the derivative is
  continuous and linear on `C₀` (`IsLinearOn`), mirroring `HadamardDiff`.
* `QuasiHadamardTwoSidedDiff` — BZ10, Definition 2.1 (p. 2454): two-sided increments
  `h_n ∈ ℝ \ {0}` and a derivative that is only required to be continuous on `C₀`. For every
  tangent set, `QuasiHadamardDiff ⇒ QuasiHadamardTwoSidedDiff ⇒ QuasiHadamardDirDiff`
  (`QuasiHadamardDiff.quasiHadamardTwoSidedDiff`,
  `QuasiHadamardTwoSidedDiff.quasiHadamardDirDiff`), and `QuasiHadamardDiff` is
  `QuasiHadamardTwoSidedDiff` with a linear derivative
  (`quasiHadamardTwoSidedDiff_and_isLinearOn_iff`). The second implication is strict
  (`not_quasiHadamardTwoSidedDiff_max_meanOfCDF` in `Statistics/QuasiHadamardBootstrap.lean`),
  and so is the first (`not_quasiHadamardDiff_median` in
  `Statistics/QuasiHadamardCalculus.lean`: a two-sided derivative that is not linear).
  BZ16, Theorem 3.1 (d), asks for a linear extension of the derivative for the bootstrap.

## Main declarations

* `quasiHadamardDirDiff_iff_hadamardDirDiff`, `quasiHadamardDiff_iff_hadamardDiff`,
  `quasiHadamardTwoSidedDiff_iff_pullback` — the change of variables to the pull-back.
* `quasiHadamardDirDiff_id_iff`, `quasiHadamardDiff_id_iff` — BZ10, p. 2454: if `‖·‖_{V₀}` is a
  norm on all of `V` (here: `V` normed, `ι = id`) the notions coincide with `HadamardDirDiff`,
  `HadamardDiff`. More generally `HadamardDirDiff.quasiHadamardDirDiff` and
  `HadamardDiff.quasiHadamardDiff`: Hadamard differentiability for a norm on `V` that is weaker than
  `‖·‖_{V₀}` (`ι` continuous) implies quasi-Hadamard differentiability.
* `QuasiHadamardDirDiff.mono`, `QuasiHadamardDiff.mono`, `QuasiHadamardDiff.quasiHadamardDirDiff`,
  `quasiHadamardDirDiff_and_isLinearOn_iff`, `QuasiHadamardDirDiff.map_zero`,
  `QuasiHadamardDirDiff.map_smul_of_pos`, the chain rules `QuasiHadamardDirDiff.comp` and
  `QuasiHadamardDiff.comp` (outer map Hadamard differentiable on the normed target), and
  `QuasiHadamardDirDiff.precomp` (strengthening the norm on `V₀`). Sum, scalar-multiple,
  product and Fréchet chain rules, quasi-Lipschitz continuity and the strictness examples are in
  `Statistics/QuasiHadamardCalculus.lean`.
* `QuasiHadamardDirDiff.deltaMethod` (`QuasiHadamardDirDiff.tendsto_measure_remainder`,
  `QuasiHadamardDirDiff.weakConv_map`) — the modified functional delta method (BZ10,
  Theorem 4.1, pp. 2460–2461; BZ16, Theorem C.4, p. 1215), for the directional notion, with
  remainder in outer probability (Theorem C.4 (ii)), in the compact-support form;
  `QuasiHadamardDirDiff.deltaMethod_sub` in the form `r_n(T_n − θ) = ι(Z_n)`;
  `QuasiHadamardDirDiff.deltaMethod'` with a separable limit through the extended continuous
  mapping theorem (the route of BZ16, Theorem C.4).

The bootstrap delta method (BZ16, Theorem 3.1) and the examples are in
`Statistics/QuasiHadamardBootstrap.lean`.

## Deviations

* Weak convergence is Hoffmann-Jørgensen convergence (`WeakConv`, with outer expectations), not
  the open-ball σ-algebra convergence "in distribution°" of BZ16 (Appendices A–B) or the
  measurable setting of BZ10, Theorem 4.1. Accordingly the measurability parts of BZ10,
  Theorem 4.1 (ii)–(iii), and of BZ16, Theorem C.4 (b)–(c), (f)–(g), are dropped. The two modes of
  convergence agree for separable limits and measurable maps; that comparison is not formalized.
* BZ use the rate `√n` (BZ10) or `a_n > 0`, `a_n → ∞` (BZ16). Here only `r_n → ∞` is assumed,
  and the conditions `T_n ∈ V_φ`, `r_n(T_n − θ) = ι(Z_n)` are required only for all large `n`.
* "`ξ` takes values in a separable `E₀`" (BZ16, Theorem C.4 (b)) is used either as "the limit law
  is concentrated on compacts inside `C₀`" (the compact route), or exactly as a separable Borel
  limit with values in `C₀` (`QuasiHadamardDirDiff.deltaMethod'`, through the extended continuous
  mapping theorem). In the separable route the weak-convergence assertion needs only the
  continuity on `C₀` that is part of the definition (BZ16, Theorem C.4 (i)); the remainder
  assertion, and both assertions of the compact route, need `φ'` continuous at every point of
  `C₀` as a map on `E₀` (BZ16, Theorem C.4 (f): an extension continuous at every point of their
  tangent set).
* The sequences `t_n → 0` are not required to be monotone (as in `HadamardDirDiff`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open TopologicalSpace (IsSeparable)
open scoped ENNReal BoundedContinuousFunction

section Definitions

variable {V E₀ F : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Quasi-Hadamard (directional) differentiability** (Beutner and Zähle (2016), Definition C.3,
p. 1214; introduced in Beutner and Zähle (2010), Definition 2.1, p. 2454). `φ : V_φ ⊆ V → F` is
quasi-Hadamard directionally differentiable at `θ` tangentially to `C₀⟨V₀⟩`, where the normed
subspace `V₀` is encoded as the normed space `E₀` with the linear map `ι : E₀ → V`, with
derivative `φ'` if `φ'` is continuous on `C₀` and
`(φ(θ + t_n ι(h_n)) − φ(θ))/t_n → φ'(h)` in `F` for all `t_n > 0` with `t_n → 0`, and all
`h_n → h ∈ C₀` in the norm of `E₀` with `θ + t_n ι(h_n) ∈ V_φ`. The positivity of `t_n` is that of
BZ16 (`ε_n ∈ (0, ∞)`); BZ10 take `h_n ∈ ℝ \ {0}`, which is `QuasiHadamardTwoSidedDiff`. -/
structure QuasiHadamardDirDiff (φ : V → F) (Vφ : Set V) (θ : V) (ι : E₀ →ₗ[ℝ] V) (C₀ : Set E₀)
    (φ' : E₀ → F) : Prop where
  continuousOn : ContinuousOn φ' C₀
  tendsto : ∀ (t : ℕ → ℝ) (h : ℕ → E₀) (h₀ : E₀), h₀ ∈ C₀ → (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ n, θ + t n • ι (h n) ∈ Vφ) →
    Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • ι (h n)) - φ θ)) atTop (𝓝 (φ' h₀))

/-- **Quasi-Hadamard differentiability** with a linear derivative (the library's two-sided
notion, mirroring `HadamardDiff`): `φ'` is continuous and linear on `C₀` and
`(φ(θ + t_n ι(h_n)) − φ(θ))/t_n → φ'(h)` for all `t_n → 0` with `t_n ≠ 0` and all `h_n → h ∈ C₀`
in `E₀` with `θ + t_n ι(h_n) ∈ V_φ`. Beutner and Zähle (2016), Theorem 3.1 (c)–(d), p. 1188, ask
for a quasi-Hadamard derivative with a linear extension; Beutner and Zähle (2010), Definition 2.1
(p. 2454), use two-sided increments `h_n ∈ ℝ \ {0}`. -/
structure QuasiHadamardDiff (φ : V → F) (Vφ : Set V) (θ : V) (ι : E₀ →ₗ[ℝ] V) (C₀ : Set E₀)
    (φ' : E₀ → F) : Prop where
  continuousOn : ContinuousOn φ' C₀
  isLinearOn : IsLinearOn φ' C₀
  tendsto : ∀ (t : ℕ → ℝ) (h : ℕ → E₀) (h₀ : E₀), h₀ ∈ C₀ → (∀ n, t n ≠ 0) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ n, θ + t n • ι (h n) ∈ Vφ) →
    Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • ι (h n)) - φ θ)) atTop (𝓝 (φ' h₀))

/-- **Quasi-Hadamard differentiability in the sense of Beutner and Zähle (2010)**,
Definition 2.1 (p. 2454): `φ'` is continuous on `C₀` and
`(φ(θ + h_n ι(v_n)) − φ(θ))/h_n → φ'(v)` for all `h_n ∈ ℝ \ {0}` with `h_n → 0` and all
`v_n → v ∈ C₀` in `E₀` with `θ + h_n ι(v_n) ∈ V_φ`. The increments are two-sided, but the
derivative need not be linear. -/
structure QuasiHadamardTwoSidedDiff (φ : V → F) (Vφ : Set V) (θ : V) (ι : E₀ →ₗ[ℝ] V)
    (C₀ : Set E₀) (φ' : E₀ → F) : Prop where
  continuousOn : ContinuousOn φ' C₀
  tendsto : ∀ (t : ℕ → ℝ) (h : ℕ → E₀) (h₀ : E₀), h₀ ∈ C₀ → (∀ n, t n ≠ 0) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ n, θ + t n • ι (h n) ∈ Vφ) →
    Tendsto (fun n => (t n)⁻¹ • (φ (θ + t n • ι (h n)) - φ θ)) atTop (𝓝 (φ' h₀))

variable {φ : V → F} {Vφ : Set V} {θ : V} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀} {φ' : E₀ → F}

/-- `QuasiHadamardDiff` implies `QuasiHadamardTwoSidedDiff` (forget linearity). -/
theorem QuasiHadamardDiff.quasiHadamardTwoSidedDiff (hφ : QuasiHadamardDiff φ Vφ θ ι C₀ φ') :
    QuasiHadamardTwoSidedDiff φ Vφ θ ι C₀ φ' :=
  ⟨hφ.continuousOn, hφ.tendsto⟩

/-- `QuasiHadamardTwoSidedDiff` implies `QuasiHadamardDirDiff` (restrict to `t_n > 0`). -/
theorem QuasiHadamardTwoSidedDiff.quasiHadamardDirDiff
    (hφ : QuasiHadamardTwoSidedDiff φ Vφ θ ι C₀ φ') : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ' :=
  ⟨hφ.continuousOn, fun t h h₀ h₀C ht => hφ.tendsto t h h₀ h₀C fun n => (ht n).ne'⟩

/-- `QuasiHadamardDiff` is `QuasiHadamardTwoSidedDiff` with a derivative linear on `C₀`. -/
theorem quasiHadamardTwoSidedDiff_and_isLinearOn_iff :
    (QuasiHadamardTwoSidedDiff φ Vφ θ ι C₀ φ' ∧ IsLinearOn φ' C₀) ↔
      QuasiHadamardDiff φ Vφ θ ι C₀ φ' :=
  ⟨fun ⟨h, hl⟩ => ⟨h.continuousOn, hl, h.tendsto⟩,
    fun h => ⟨h.quasiHadamardTwoSidedDiff, h.isLinearOn⟩⟩

/-- `θ + ι(0) = θ`. -/
theorem quasiHadamard_add_map_zero (θ : V) (ι : E₀ →ₗ[ℝ] V) : θ + ι 0 = θ := by
  rw [ι.map_zero, add_zero]

/-- The pull-back identity `θ + ι(0 + t x) = θ + t ι(x)`. -/
theorem quasiHadamard_add_map_zero_add_smul (θ : V) (ι : E₀ →ₗ[ℝ] V) (t : ℝ) (x : E₀) :
    θ + ι (0 + t • x) = θ + t • ι x := by
  rw [zero_add, map_smul]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The pull-back `x ↦ φ(θ + ι x)` takes the value `φ(θ)` at `0`. -/
theorem quasiHadamard_pullback_zero (φ : V → F) (θ : V) (ι : E₀ →ₗ[ℝ] V) :
    (fun x => φ (θ + ι x)) 0 = φ θ := by
  show φ (θ + ι 0) = φ θ
  rw [ι.map_zero, add_zero]

/-- **Reduction to Hadamard directional differentiability.** `φ` is quasi-Hadamard
directionally differentiable at `θ` tangentially to `C₀⟨V₀⟩` (with `V₀` encoded by `ι : E₀ → V`)
iff the pull-back `x ↦ φ(θ + ι x)`, defined on `{x | θ + ι x ∈ V_φ}` in the normed space `E₀`,
is Hadamard directionally differentiable at `0` tangentially to `C₀`, with the same derivative.
(The library's observation; it underlies all results of this file.) -/
theorem quasiHadamardDirDiff_iff_hadamardDirDiff :
    QuasiHadamardDirDiff φ Vφ θ ι C₀ φ' ↔
      HadamardDirDiff (fun x => φ (θ + ι x)) {x | θ + ι x ∈ Vφ} 0 C₀ φ' := by
  have e := quasiHadamard_add_map_zero_add_smul θ ι
  constructor
  · rintro ⟨hc, ht⟩
    refine ⟨hc, fun t h h₀ h₀C htp ht0 hh hdom => ?_⟩
    simp only [mem_ofPred_eq, e] at hdom
    simpa only [e, map_zero, add_zero] using ht t h h₀ h₀C htp ht0 hh hdom
  · rintro ⟨hc, ht⟩
    refine ⟨hc, fun t h h₀ h₀C htp ht0 hh hdom => ?_⟩
    have := ht t h h₀ h₀C htp ht0 hh (fun n => by simp only [mem_ofPred_eq, e]; exact hdom n)
    simpa only [e, map_zero, add_zero] using this

/-- **Reduction to Hadamard differentiability** (two-sided, linear derivative), as in
`quasiHadamardDirDiff_iff_hadamardDirDiff`. -/
theorem quasiHadamardDiff_iff_hadamardDiff :
    QuasiHadamardDiff φ Vφ θ ι C₀ φ' ↔
      HadamardDiff (fun x => φ (θ + ι x)) {x | θ + ι x ∈ Vφ} 0 C₀ φ' := by
  have e := quasiHadamard_add_map_zero_add_smul θ ι
  constructor
  · rintro ⟨hc, hl, ht⟩
    refine ⟨hc, hl, fun t h h₀ h₀C htp ht0 hh hdom => ?_⟩
    simp only [mem_ofPred_eq, e] at hdom
    simpa only [e, map_zero, add_zero] using ht t h h₀ h₀C htp ht0 hh hdom
  · rintro ⟨hc, hl, ht⟩
    refine ⟨hc, hl, fun t h h₀ h₀C htp ht0 hh hdom => ?_⟩
    have := ht t h h₀ h₀C htp ht0 hh (fun n => by simp only [mem_ofPred_eq, e]; exact hdom n)
    simpa only [e, map_zero, add_zero] using this

/-- **Change of variables** for `QuasiHadamardTwoSidedDiff`: the condition along `ι` at `θ` is
the same condition for the pull-back `x ↦ φ(θ + ι x)` on `E₀` at `0` along the identity. -/
theorem quasiHadamardTwoSidedDiff_iff_pullback :
    QuasiHadamardTwoSidedDiff φ Vφ θ ι C₀ φ' ↔
      QuasiHadamardTwoSidedDiff (fun x => φ (θ + ι x)) {x | θ + ι x ∈ Vφ} 0
        (LinearMap.id : E₀ →ₗ[ℝ] E₀) C₀ φ' := by
  have e : ∀ (t : ℝ) (x : E₀), θ + ι (0 + t • (LinearMap.id : E₀ →ₗ[ℝ] E₀) x) = θ + t • ι x :=
    fun t x => by
      rw [LinearMap.id_apply, zero_add, map_smul]
  constructor
  · rintro ⟨hc, ht⟩
    refine ⟨hc, fun t h h₀ h₀C htp ht0 hh hdom => ?_⟩
    simp only [mem_ofPred_eq, e] at hdom
    simpa only [e, quasiHadamard_add_map_zero] using ht t h h₀ h₀C htp ht0 hh hdom
  · rintro ⟨hc, ht⟩
    refine ⟨hc, fun t h h₀ h₀C htp ht0 hh hdom => ?_⟩
    have := ht t h h₀ h₀C htp ht0 hh (fun n => by simp only [mem_ofPred_eq, e]; exact hdom n)
    simpa only [e, quasiHadamard_add_map_zero] using this

/-- `QuasiHadamardDirDiff` is antitone in the tangent set. -/
theorem QuasiHadamardDirDiff.mono {C₁ : Set E₀} (hC : C₁ ⊆ C₀)
    (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') : QuasiHadamardDirDiff φ Vφ θ ι C₁ φ' :=
  ⟨hφ.continuousOn.mono hC, fun t h h₀ h₀C => hφ.tendsto t h h₀ (hC h₀C)⟩

/-- `QuasiHadamardDiff` is antitone in the tangent set, for tangent sets on which the derivative
stays linear (e.g. a subspace `C₁` of the subspace `C₀`; `IsLinearOn` is not antitone for general
sets, so linearity on `C₁` is a hypothesis). -/
theorem QuasiHadamardDiff.mono {C₁ : Set E₀} (hC : C₁ ⊆ C₀) (hl : IsLinearOn φ' C₁)
    (hφ : QuasiHadamardDiff φ Vφ θ ι C₀ φ') : QuasiHadamardDiff φ Vφ θ ι C₁ φ' :=
  ⟨hφ.continuousOn.mono hC, hl, fun t h h₀ h₀C => hφ.tendsto t h h₀ (hC h₀C)⟩

/-- Quasi-Hadamard differentiability (two-sided, linear derivative) implies quasi-Hadamard
directional differentiability with the same derivative. -/
theorem QuasiHadamardDiff.quasiHadamardDirDiff (hφ : QuasiHadamardDiff φ Vφ θ ι C₀ φ') :
    QuasiHadamardDirDiff φ Vφ θ ι C₀ φ' :=
  ⟨hφ.continuousOn, fun t h h₀ h₀C ht ht0 hh hdom =>
    hφ.tendsto t h h₀ h₀C (fun n => (ht n).ne') ht0 hh hdom⟩

/-- **Directional plus linear is two-sided** (the analogue of Fang and Santos (2019),
Proposition 2.1, p. 383): for a tangent subspace `C₀`, quasi-Hadamard directional
differentiability with a linear derivative is equivalent to `QuasiHadamardDiff`. -/
theorem quasiHadamardDirDiff_and_isLinearOn_iff (C₀ : Submodule ℝ E₀) :
    (QuasiHadamardDirDiff φ Vφ θ ι C₀ φ' ∧ IsLinearOn φ' C₀) ↔
      QuasiHadamardDiff φ Vφ θ ι C₀ φ' := by
  rw [quasiHadamardDirDiff_iff_hadamardDirDiff, quasiHadamardDiff_iff_hadamardDiff]
  exact hadamardDirDiff_and_isLinearOn_iff C₀

/-- `φ'(0) = 0` when `0 ∈ C₀` and `θ ∈ V_φ`. -/
theorem QuasiHadamardDirDiff.map_zero (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ')
    (h0 : (0 : E₀) ∈ C₀) (hθ : θ ∈ Vφ) : φ' 0 = 0 :=
  (quasiHadamardDirDiff_iff_hadamardDirDiff.1 hφ).map_zero h0 (by simpa using hθ)

/-- **Positive homogeneity** of the quasi-Hadamard directional derivative: `φ'(c x) = c φ'(x)`
for `c > 0` and `x, c x ∈ C₀`, provided `θ + t ι(x) ∈ V_φ` for all small `t > 0` (the domain
condition is the library's, as for `HadamardDirDiff.map_smul_of_pos`). -/
theorem QuasiHadamardDirDiff.map_smul_of_pos (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') {c : ℝ}
    (hc : 0 < c) {x : E₀} (hx : x ∈ C₀) (hcx : c • x ∈ C₀)
    (hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), θ + t • ι x ∈ Vφ) : φ' (c • x) = c • φ' x :=
  (quasiHadamardDirDiff_iff_hadamardDirDiff.1 hφ).map_smul_of_pos hc hx hcx
    (hdom.mono fun t ht => by
      simpa only [mem_ofPred_eq, quasiHadamard_add_map_zero_add_smul] using ht)

/-- **Strengthening the norm on `V₀`** (the library's observation): if `κ : E₁ → E₀` is a
continuous linear map (e.g. the inclusion of a subspace with a stronger norm), quasi-Hadamard
directional differentiability along `ι` tangentially to `C₀` implies it along `ι ∘ κ` tangentially
to `κ⁻¹(C₀)`, with derivative `φ' ∘ κ`. -/
theorem QuasiHadamardDirDiff.precomp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (κ : E₁ →L[ℝ] E₀) (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') :
    QuasiHadamardDirDiff φ Vφ θ (ι ∘ₗ (κ : E₁ →ₗ[ℝ] E₀)) (κ ⁻¹' C₀) (φ' ∘ κ) :=
  ⟨hφ.continuousOn.comp κ.continuous.continuousOn (mapsTo_preimage _ _),
    fun t h h₀ h₀C ht ht0 hh hdom =>
      hφ.tendsto t (fun n => κ (h n)) (κ h₀) h₀C ht ht0 ((κ.continuous.tendsto h₀).comp hh)
        hdom⟩

/-- The two-sided analogue of `QuasiHadamardDirDiff.precomp`, for a tangent set on which
`φ' ∘ κ` is linear (e.g. `κ⁻¹(C₀)` for a subspace `C₀`). -/
theorem QuasiHadamardDiff.precomp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (κ : E₁ →L[ℝ] E₀) (hφ : QuasiHadamardDiff φ Vφ θ ι C₀ φ') :
    QuasiHadamardDiff φ Vφ θ (ι ∘ₗ (κ : E₁ →ₗ[ℝ] E₀)) (κ ⁻¹' C₀) (φ' ∘ κ) :=
  ⟨hφ.continuousOn.comp κ.continuous.continuousOn (mapsTo_preimage _ _),
    ⟨fun x hx y hy => by
      simp only [Function.comp_apply, map_add]; exact hφ.isLinearOn.1 _ hx _ hy,
     fun c x hx => by
      simp only [Function.comp_apply, map_smul]; exact hφ.isLinearOn.2 c _ hx⟩,
    fun t h h₀ h₀C ht ht0 hh hdom =>
      hφ.tendsto t (fun n => κ (h n)) (κ h₀) h₀C ht ht0 ((κ.continuous.tendsto h₀).comp hh)
        hdom⟩

/-- **Chain rule** (the analogue of van der Vaart and Wellner (2023), Lemma 3.10.3, p. 519): if
`φ` maps `V_φ` into `F_ψ` and is quasi-Hadamard directionally differentiable at `θ` tangentially
to `C₀⟨V₀⟩`, and `ψ : F_ψ ⊆ F → G` is Hadamard directionally differentiable at `φ(θ)`
tangentially to `φ'(C₀)` (the target `F` is normed), then `ψ ∘ φ` is quasi-Hadamard directionally
differentiable at `θ` tangentially to `C₀⟨V₀⟩` with derivative `ψ' ∘ φ'`. -/
theorem QuasiHadamardDirDiff.comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : F → G} {Fψ : Set F} {ψ' : F → G} (hψ : HadamardDirDiff ψ Fψ (φ θ) (φ' '' C₀) ψ')
    (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ') (hmaps : MapsTo φ Vφ Fψ) :
    QuasiHadamardDirDiff (ψ ∘ φ) Vφ θ ι C₀ (ψ' ∘ φ') := by
  rw [quasiHadamardDirDiff_iff_hadamardDirDiff] at hφ ⊢
  have hψ' : HadamardDirDiff ψ Fψ ((fun x => φ (θ + ι x)) 0) (φ' '' C₀) ψ' := by
    rwa [quasiHadamard_pullback_zero]
  exact hψ'.comp hφ fun x hx => hmaps hx

/-- **Chain rule** for `QuasiHadamardDiff`, with `ψ` Hadamard differentiable at `φ(θ)`
tangentially to `φ'(C₀)`. -/
theorem QuasiHadamardDiff.comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : F → G} {Fψ : Set F} {ψ' : F → G} (hψ : HadamardDiff ψ Fψ (φ θ) (φ' '' C₀) ψ')
    (hφ : QuasiHadamardDiff φ Vφ θ ι C₀ φ') (hmaps : MapsTo φ Vφ Fψ) :
    QuasiHadamardDiff (ψ ∘ φ) Vφ θ ι C₀ (ψ' ∘ φ') := by
  rw [quasiHadamardDiff_iff_hadamardDiff] at hφ ⊢
  have hψ' : HadamardDiff ψ Fψ ((fun x => φ (θ + ι x)) 0) (φ' '' C₀) ψ' := by
    rwa [quasiHadamard_pullback_zero]
  exact hψ'.comp hφ fun x hx => hmaps hx

end Definitions

section Classical

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ : D → F} {Dφ : Set D} {θ : D} {D₀ : Set D} {φ' : D → F}

/-- **The classical case** (Beutner and Zähle (2010), p. 2454: "if `‖·‖_{V₀}` provides a norm on
all of `V` and if `C₀ = V₀`, then the two notions coincide"): with `V` normed and `ι = id`,
quasi-Hadamard directional differentiability is Hadamard directional differentiability. The
library's statement allows any tangent set `D₀`. -/
theorem quasiHadamardDirDiff_id_iff :
    QuasiHadamardDirDiff φ Dφ θ LinearMap.id D₀ φ' ↔ HadamardDirDiff φ Dφ θ D₀ φ' := by
  exact ⟨fun ⟨hc, ht⟩ => ⟨hc, ht⟩, fun ⟨hc, ht⟩ => ⟨hc, ht⟩⟩

/-- **The classical case**, two-sided linear version: `QuasiHadamardDiff` with `ι = id` is
`HadamardDiff`. -/
theorem quasiHadamardDiff_id_iff :
    QuasiHadamardDiff φ Dφ θ LinearMap.id D₀ φ' ↔ HadamardDiff φ Dφ θ D₀ φ' := by
  exact ⟨fun ⟨hc, hl, ht⟩ => ⟨hc, hl, ht⟩, fun ⟨hc, hl, ht⟩ => ⟨hc, hl, ht⟩⟩

/-- **Hadamard for a weaker norm implies quasi-Hadamard** (the library's observation, the point of
Beutner and Zähle (2010), §2): if `ι : E₀ → D` is a continuous linear map from a normed space
(the norm of `E₀` is stronger than that of `D` on the range of `ι`) and `φ` is Hadamard
directionally differentiable at `θ` tangentially to `ι(C₀)` with derivative `φ'`, then `φ` is
quasi-Hadamard directionally differentiable at `θ` tangentially to `C₀⟨E₀⟩` with derivative
`φ' ∘ ι`. The converse fails: on `D = (ℝ →ᵇ ℝ, ‖·‖_∞)`, the mean along bounded continuous
perturbations is quasi-Hadamard differentiable at `0` along the multiplication `g ↦ w g` by an
integrable weight (`quasiHadamardDiff_meanOfCDF_bcf`) but not Hadamard directionally
differentiable at `0` even tangentially to `{0}` (`not_hadamardDirDiff_meanOfCDF_bcf`), both in
`Statistics/QuasiHadamardBootstrap.lean`. -/
theorem HadamardDirDiff.quasiHadamardDirDiff {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (ι : E₀ →L[ℝ] D) {C₀ : Set E₀} (hφ : HadamardDirDiff φ Dφ θ (ι '' C₀) φ') :
    QuasiHadamardDirDiff φ Dφ θ (ι : E₀ →ₗ[ℝ] D) C₀ (φ' ∘ ι) :=
  ⟨hφ.continuousOn.comp ι.continuous.continuousOn (mapsTo_image _ _),
    fun t h h₀ h₀C ht ht0 hh hdom =>
      hφ.tendsto t (fun n => ι (h n)) (ι h₀) (mem_image_of_mem _ h₀C) ht ht0
        ((ι.continuous.tendsto h₀).comp hh) hdom⟩

/-- **Hadamard for a weaker norm implies quasi-Hadamard**, two-sided linear version. -/
theorem HadamardDiff.quasiHadamardDiff {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (ι : E₀ →L[ℝ] D) {C₀ : Set E₀} (hφ : HadamardDiff φ Dφ θ (ι '' C₀) φ') :
    QuasiHadamardDiff φ Dφ θ (ι : E₀ →ₗ[ℝ] D) C₀ (φ' ∘ ι) :=
  ⟨hφ.continuousOn.comp ι.continuous.continuousOn (mapsTo_image _ _),
    ⟨fun x hx y hy => by
      simp only [Function.comp_apply, map_add]
      exact hφ.isLinearOn.1 _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy),
     fun c x hx => by
      simp only [Function.comp_apply, map_smul]
      exact hφ.isLinearOn.2 c _ (mem_image_of_mem _ hx)⟩,
    fun t h h₀ h₀C ht ht0 hh hdom =>
      hφ.tendsto t (fun n => ι (h n)) (ι h₀) (mem_image_of_mem _ h₀C) ht ht0
        ((ι.continuous.tendsto h₀).comp hh) hdom⟩

end Classical

section DeltaMethod

variable {V E₀ F : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  {φ : V → F} {Vφ : Set V} {θ : V} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀} {φ' : E₀ → F}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

omit [NormedSpace ℝ E₀] [BorelSpace E₀] [∀ n, IsProbabilityMeasure (μ n)] in
/-- `WeakConv` depends only on the tail of the sequence of maps. -/
theorem WeakConv.congr_of_eventually_eq {X Y : ∀ n, Ω n → E₀} {L : Measure E₀}
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) (hX : WeakConv μ X atTop L) :
    WeakConv μ Y atTop L :=
  fun f => (hX f).congr' (h.mono fun n hn => by simp only [hn])

omit [NormedSpace ℝ E₀] [BorelSpace E₀] [∀ n, IsProbabilityMeasure (μ n)] in
/-- `WeakConv` is invariant under shifting the index by `N`. -/
theorem weakConv_shift_iff (N : ℕ) {X : ∀ n, Ω n → E₀} {L : Measure E₀} :
    WeakConv (Ω := fun n => Ω (n + N)) (fun n => μ (n + N)) (fun n => X (n + N)) atTop L ↔
      WeakConv μ X atTop L :=
  forall_congr' fun f =>
    tendsto_add_atTop_iff_nat (f := fun n => outerExp (μ n) fun ω => f (X n ω)) N

omit [NormedSpace ℝ E₀] [BorelSpace E₀] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- If `φ'` is continuous at every point of `C₀` and `L` is concentrated on compacts inside
`C₀`, then `φ'` is continuous at `L`-almost every point. -/
theorem ae_continuousAt_of_compact_concentrated {L : Measure E₀}
    (hφ'C : ∀ x ∈ C₀, ContinuousAt φ' x)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    ∀ᵐ x ∂L, ContinuousAt φ' x := by
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨K, -, hKC, hLK⟩ := hcpt ε (by exact_mod_cast hε)
  rw [zero_add]
  calc L {x | ¬ContinuousAt φ' x} ≤ L Kᶜ :=
        measure_mono fun x hx hxK => hx (hφ'C x (hKC hxK))
    _ ≤ ENNReal.ofReal ε := hLK
    _ = ε := ENNReal.ofReal_coe_nnreal

omit [MeasurableSpace F] [BorelSpace F] in
/-- **The remainder of the modified functional delta method** (Beutner and Zähle (2016),
Theorem C.4 (ii), p. 1215), for the *directional* notion, in the compact-support form. If `φ` is
quasi-Hadamard directionally differentiable at `θ` tangentially to `C₀⟨V₀⟩` with `φ'` continuous at
every point of `C₀` (as a map on `E₀`), `r_n → ∞`, eventually `θ + r_n⁻¹ ι(Z_n) ∈ V_φ`,
`Z_n ⇝ L` in `E₀` (Hoffmann-Jørgensen) and `L` is concentrated on compacts inside `C₀`, then
`r_n(φ(θ + r_n⁻¹ ι(Z_n)) − φ(θ)) − φ'(Z_n) → 0` in outer probability. Proof: the compactness
step `exists_eventually_dist_lt_of_seq` for the pull-back and the portmanteau bound, as in
`HadamardDirDiff.tendsto_measure_remainder` (Fang and Santos (2019), Theorem 2.1 (10)). -/
theorem QuasiHadamardDirDiff.tendsto_measure_remainder (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ')
    (hφ'C : ∀ x ∈ C₀, ContinuousAt φ' x) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Z : ∀ n, Ω n → E₀} (hdom : ∀ᶠ n in atTop, ∀ ω, θ + (r n)⁻¹ • ι (Z n ω) ∈ Vφ)
    {L : Measure E₀} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε <
      ‖r n • (φ (θ + (r n)⁻¹ • ι (Z n ω)) - φ θ) - φ' (Z n ω)‖}) atTop (𝓝 0) := by
  have := WeakConv.isProbabilityMeasure hconv
  have hψ := quasiHadamardDirDiff_iff_hadamardDirDiff.1 hφ
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ∞ with rfl | hne
  · exact Eventually.of_forall fun _ => le_top
  set p := η.toReal / 2 with hp_def
  have hp : 0 < p := half_pos (ENNReal.toReal_pos hη.ne' hne)
  have hpη : ENNReal.ofReal (2 * p) = η := by
    rw [hp_def, mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hne]
  obtain ⟨K, hK, hKC, hLK⟩ := hcpt p hp
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_dist_lt_of_seq
    (S := fun m => {x | θ + (r m)⁻¹ • ι x ∈ Vφ})
    (F := fun m x => r m • (φ (θ + (r m)⁻¹ • ι x) - φ θ)) (G := φ') hK
    (fun k hk => hφ'C k (hKC hk))
    (fun n x k hk hn hx hS => by
      have := hψ.tendsto_rescaled hr hn (hKC hk) hx
        (fun j => by simpa only [mem_ofPred_eq, zero_add, map_smul] using hS j)
      simpa only [zero_add, map_smul, quasiHadamard_add_map_zero] using this) hε
  filter_upwards [hev, eventually_measure_not_mem_thickening_lt hconv hp hδ hLK, hdom]
    with n hn hprob hdn
  rw [← hpη]
  refine (measure_mono fun ω hω => ?_).trans hprob.le
  change ε < ‖_‖ at hω
  show _ ∉ _
  intro hZ
  have := hn _ (hdn ω) hZ
  rw [dist_eq_norm] at this
  exact (lt_asymm this hω).elim

/-- **The modified functional delta method, weak convergence** (Beutner and Zähle (2010),
Theorem 4.1, (23), p. 2461; Beutner and Zähle (2016), Theorem C.4 (i), p. 1215), compact-support
form, under the hypotheses of `QuasiHadamardDirDiff.tendsto_measure_remainder`:
`r_n(φ(θ + r_n⁻¹ ι(Z_n)) − φ(θ)) ⇝ L ∘ φ'⁻¹`. Proof: `φ'(Z_n) ⇝ L ∘ φ'⁻¹` by the continuous
mapping theorem (`WeakConv.map_of_ae_continuousAt''`, van der Vaart and Wellner (2023),
Theorem 1.3.6), and the remainder tends to `0` in outer probability (Lemma 1.10.2 (i),
`WeakConv.of_distTendstoOuterProb`). -/
theorem QuasiHadamardDirDiff.weakConv_map (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ')
    (hφ'C : ∀ x ∈ C₀, ContinuousAt φ' x) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Z : ∀ n, Ω n → E₀} (hdom : ∀ᶠ n in atTop, ∀ ω, θ + (r n)⁻¹ • ι (Z n ω) ∈ Vφ)
    {L : Measure E₀} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    WeakConv μ (fun n ω => r n • (φ (θ + (r n)⁻¹ • ι (Z n ω)) - φ θ)) atTop (L.map φ') := by
  have := WeakConv.isProbabilityMeasure hconv
  have hmap := hconv.map_of_ae_continuousAt'' (ae_continuousAt_of_compact_concentrated hφ'C hcpt)
  refine hmap.of_distTendstoOuterProb fun ε hε => ?_
  refine (hφ.tendsto_measure_remainder hφ'C hr hdom hconv hcpt hε).congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [dist_comm, dist_eq_norm]

/-- **The modified functional delta method** (Beutner and Zähle (2010), Theorem 4.1,
pp. 2460–2461; Beutner and Zähle (2016), Theorem C.4, p. 1215), for the *directional* notion,
written for the normalized increments `Z_n` (`T_n = θ + r_n⁻¹ ι(Z_n)`, the form used in the proof
of BZ10, display (24)). If `φ` is quasi-Hadamard directionally differentiable at `θ` tangentially
to `C₀⟨V₀⟩` with `φ'` continuous at every point of `C₀`, `r_n → ∞`, eventually
`θ + r_n⁻¹ ι(Z_n) ∈ V_φ`, `Z_n ⇝ L` in `(E₀, ‖·‖_{V₀})` (Hoffmann-Jørgensen), and `L` is
concentrated on compacts inside `C₀`, then (BZ16, Theorem C.4 (ii))
`r_n(φ(θ + r_n⁻¹ ι(Z_n)) − φ(θ)) − φ'(Z_n) → 0` in outer probability, and (BZ10, (23); BZ16,
Theorem C.4 (i)) `r_n(φ(θ + r_n⁻¹ ι(Z_n)) − φ(θ)) ⇝ L ∘ φ'⁻¹`.

Deviations (see the module docstring): Hoffmann-Jørgensen convergence in place of convergence in
distribution for the open-ball σ-algebra, so that no measurability hypothesis is needed; a limit
concentrated on compacts in `C₀` in place of a separable `C₀` (for the separable form see
`QuasiHadamardDirDiff.deltaMethod'`); only `r_n → ∞`; linearity of the derivative is not needed
(BZ16, Theorem C.4, asks only for a continuous derivative). -/
theorem QuasiHadamardDirDiff.deltaMethod (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ')
    (hφ'C : ∀ x ∈ C₀, ContinuousAt φ' x) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Z : ∀ n, Ω n → E₀} (hdom : ∀ᶠ n in atTop, ∀ ω, θ + (r n)⁻¹ • ι (Z n ω) ∈ Vφ)
    {L : Measure E₀} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (φ (θ + (r n)⁻¹ • ι (Z n ω)) - φ θ) - φ' (Z n ω)‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (φ (θ + (r n)⁻¹ • ι (Z n ω)) - φ θ)) atTop (L.map φ') :=
  ⟨fun _ hε => hφ.tendsto_measure_remainder hφ'C hr hdom hconv hcpt hε,
    hφ.weakConv_map hφ'C hr hdom hconv hcpt⟩

/-- **The modified functional delta method** for estimators `T_n` with, for all large `n`,
`T_n ∈ V_φ` and `r_n(T_n − θ) = ι(Z_n)` (BZ10, Theorem 4.1 (i)–(ii): `T_n − θ` takes values in
`V₀`), and `r_n → ∞`: `r_n(φ(T_n) − φ(θ)) − φ'(Z_n) → 0` in outer probability and
`r_n(φ(T_n) − φ(θ)) ⇝ L ∘ φ'⁻¹`. See `QuasiHadamardDirDiff.deltaMethod` for the hypotheses and
deviations; BZ's positivity `a_n > 0` is not needed. -/
theorem QuasiHadamardDirDiff.deltaMethod_sub (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ')
    (hφ'C : ∀ x ∈ C₀, ContinuousAt φ' x) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {T : ∀ n, Ω n → V} (hT : ∀ᶠ n in atTop, ∀ ω, T n ω ∈ Vφ) {Z : ∀ n, Ω n → E₀}
    (hZ : ∀ᶠ n in atTop, ∀ ω, ι (Z n ω) = r n • (T n ω - θ)) {L : Measure E₀}
    (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ C₀ ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (φ (T n ω) - φ θ) - φ' (Z n ω)‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (φ (T n ω) - φ θ)) atTop (L.map φ') := by
  have hrep : ∀ᶠ n in atTop, ∀ ω, θ + (r n)⁻¹ • ι (Z n ω) = T n ω := by
    filter_upwards [hZ, hr.eventually_gt_atTop 0] with n hn hrn ω
    rw [hn, inv_smul_smul₀ hrn.ne', add_sub_cancel]
  have hdom : ∀ᶠ n in atTop, ∀ ω, θ + (r n)⁻¹ • ι (Z n ω) ∈ Vφ := by
    filter_upwards [hrep, hT] with n h1 h2 ω
    rw [h1]; exact h2 ω
  obtain ⟨h1, h2⟩ := hφ.deltaMethod hφ'C hr hdom hconv hcpt
  refine ⟨fun ε hε => (h1 ε hε).congr' ?_, h2.congr_of_eventually_eq ?_⟩
  · filter_upwards [hrep] with n hn
    simp only [hn]
  · filter_upwards [hrep] with n hn ω
    rw [hn ω]

/-- **The modified functional delta method with a separable limit** (Beutner and Zähle (2010),
Theorem 4.1, pp. 2460–2461; Beutner and Zähle (2016), Theorem C.4 (i)–(ii), p. 1215), through the
extended continuous mapping theorem (`weakConv_extended`, van der Vaart and Wellner (2023),
Theorem 1.11.1), as in BZ16's proof of Theorem C.4. Hypotheses: `φ` quasi-Hadamard directionally
differentiable at `θ` tangentially to `C₀⟨V₀⟩` (the derivative is only continuous on `C₀`),
`r_n → ∞`, for all large `n` `T_n ∈ V_φ` and `r_n(T_n − θ) = ι(Z_n)`, and `Z_n ⇝ X` in `E₀` with
`X` Borel measurable, separable (BZ: `C₀` separable) and with values in `C₀`. Conclusions:
`r_n(φ(T_n) − φ(θ)) ⇝ φ'(X)` and, if `φ'` is continuous at every point of `C₀` as a map on `E₀`
(BZ16, Theorem C.4 (f)), the remainder `r_n(φ(T_n) − φ(θ)) − φ'(Z_n)` tends to `0` in outer
probability. The index is shifted past the finitely many `n` where the conditions may fail. -/
theorem QuasiHadamardDirDiff.deltaMethod' (hφ : QuasiHadamardDirDiff φ Vφ θ ι C₀ φ')
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {T : ∀ n, Ω n → V} (hT : ∀ᶠ n in atTop, ∀ ω, T n ω ∈ Vφ) {Z : ∀ n, Ω n → E₀}
    (hZ : ∀ᶠ n in atTop, ∀ ω, ι (Z n ω) = r n • (T n ω - θ)) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → E₀} (hX₀ : Measurable X₀)
    (hX₀C : ∀ ω, X₀ ω ∈ C₀) (hsep : ∃ S : Set E₀, IsSeparable S ∧ μ₀ (X₀ ⁻¹' Sᶜ) = 0)
    (hconv : WeakConv μ Z atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (φ (T n ω) - φ θ)) atTop (μ₀.map fun ω => φ' (X₀ ω)) ∧
    ((∀ x ∈ C₀, ContinuousAt φ' x) → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (φ (T n ω) - φ θ) - φ' (Z n ω)‖}) atTop (𝓝 0)) := by
  have hψ := quasiHadamardDirDiff_iff_hadamardDirDiff.1 hφ
  have hrep : ∀ᶠ n in atTop, ∀ ω, θ + (r n)⁻¹ • ι (Z n ω) = T n ω := by
    filter_upwards [hZ, hr.eventually_gt_atTop 0] with n hn hrn ω
    rw [hn, inv_smul_smul₀ hrn.ne', add_sub_cancel]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrep.and hT)
  have hseq : ExtendedContinuity (fun n => {x | θ + (r (n + N))⁻¹ • ι x ∈ Vφ}) C₀
      (fun n x => r (n + N) • (φ (θ + (r (n + N))⁻¹ • ι x) - φ θ)) φ' :=
    fun x x₀ hx hx₀ hlim => by
      have := hψ.tendsto_rescaled hr (n := fun j => j + N) (tendsto_add_atTop_nat N) hx₀ hlim
        (fun j => by simpa only [mem_ofPred_eq, zero_add, map_smul] using hx j)
      simpa only [zero_add, map_smul, quasiHadamard_add_map_zero] using this
  have hXn : ∀ n (ω : Ω (n + N)), Z (n + N) ω ∈ {x | θ + (r (n + N))⁻¹ • ι x ∈ Vφ} :=
    fun n ω => by
      show _ ∈ Vφ
      rw [(hN (n + N) (by omega)).1 ω]
      exact (hN (n + N) (by omega)).2 ω
  have hconvN := (weakConv_shift_iff N).2 hconv
  have hT' : ∀ n (ω : Ω (n + N)), θ + (r (n + N))⁻¹ • ι (Z (n + N) ω) = T (n + N) ω :=
    fun n ω => (hN (n + N) (by omega)).1 ω
  refine ⟨?_, fun hφ'C ε hε => ?_⟩
  · have := weakConv_extended (Ω := fun n => Ω (n + N)) (Xn := fun n => Z (n + N)) hseq hXn hX₀
      hX₀C hsep hconvN
    refine (weakConv_shift_iff N).1 ?_
    simpa only [hT'] using this
  · have hseq' : ExtendedContinuity (fun n => {x | θ + (r (n + N))⁻¹ • ι x ∈ Vφ}) C₀
        (fun n x => r (n + N) • (φ (θ + (r (n + N))⁻¹ • ι x) - φ θ) - φ' x)
        (fun _ => (0 : F)) := fun x x₀ hx hx₀ hlim => by
      simpa using (hseq x x₀ hx hx₀ hlim).sub ((hφ'C x₀ hx₀).tendsto.comp hlim)
    have := weakConv_extended (Ω := fun n => Ω (n + N)) (Xn := fun n => Z (n + N)) hseq' hXn
      hX₀ hX₀C hsep hconvN
    simp only [Measure.map_const, measure_univ, one_smul] at this
    have h := tendsto_measure_of_weakConv_dirac_zero this hε
    refine (tendsto_add_atTop_iff_nat N).1 (h.congr fun n => ?_)
    simp only [hT']

end DeltaMethod

end EmpiricalProcess
