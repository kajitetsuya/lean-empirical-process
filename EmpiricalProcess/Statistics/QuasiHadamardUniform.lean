/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuasiHadamardBootstrap
import EmpiricalProcess.Statistics.DeltaMethodUniform

/-!
# Uniform quasi-Hadamard differentiability and the almost sure bootstrap

E. Beutner and H. Zähle, *Bootstrapping Average Value at Risk of single and collective risks*,
Risks 6 (2018), 96 (BZ18), Appendix B.1: Definition A1 (pp. 20–21), Theorem A3 (p. 22) and
Theorem A4 (pp. 22–23); and *Functional delta-method for the bootstrap of
quasi-Hadamard differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16).
Encodings as in `Statistics/QuasiHadamard.lean`: `V` is a real vector space without a norm, the
normed subspace `V₀ ⊆ V` is a normed space `E₀` with a linear map `ι : E₀ → V`, maps are total
with a domain `V_φ`, and the target `F` is a normed space. Weak convergence is
Hoffmann-Jørgensen convergence (`WeakConv`) for Borel σ-fields, where BZ18 use convergence for
the open-ball σ-field (`⇝°`); see "Deviations". The main tool is the extended continuous mapping
theorem of van der Vaart and Wellner (2023), Theorem 1.11.1 (i) (`weakConv_extended`), and the
bounded Lipschitz distance is that of §1.12 (`dBL`).

## Main declarations

* `UniformQuasiHadamardDirDiff` — BZ18, Definition A1 (i): uniform quasi-Hadamard
  differentiability with respect to a set `S` of sequences, with increments `t_n > 0` and a
  derivative continuous on the tangent set `C₀` (not necessarily linear).
  `UniformQuasiHadamardDiff` is the library's two-sided notion with a linear derivative
  (`UniformQuasiHadamardDiff.uniformQuasiHadamardDirDiff`), mirroring `QuasiHadamardDiff`.
* `quasiSeqsAt` — the sequences of Definition A1 (ii) ("at `θ`");
  `uniformQuasiHadamardDirDiff_const_iff` — Definition A1 (iii) is `QuasiHadamardDirDiff`;
  `UniformQuasiHadamardDirDiff.mono`, `UniformQuasiHadamardDirDiff.quasiHadamardDirDiff`.
* `uniformQuasiHadamardDirDiff_quasiSeqsAt_iff` — reduction of Definition A1 (ii) to the uniform
  Hadamard condition (3.10.12) of van der Vaart and Wellner (2023) (`UniformHadamardDirDiff`) for
  the pull-back `x ↦ φ(θ + ι x)`, so that the sufficient conditions of
  `Statistics/DeltaMethodUniform.lean` (Lemma 3.10.7) apply.
* `uniformQuasiHadamardDiff_of_add_smul` (maps affine along `V₀`) and
  `uniformQuasiHadamardDiff_meanOfCDF` (the mean, with respect to all finite-mean sequences).
* `UniformQuasiHadamardDirDiff.extendedContinuity` — the hypothesis of Theorem 1.11.1 for the
  rescaled increments along a sequence of `S`.
* `UniformQuasiHadamardDirDiff.deltaMethod_movingCenter` — BZ18, Theorem A3.
* `UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae` — BZ18, Theorem A4 (the delta method
  for the almost sure bootstrap), conclusion (A11), in Hoffmann-Jørgensen form, for general weight
  laws; `UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae_dBL` in the bounded Lipschitz form
  (A7), for measurable bootstrap maps;
  `UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae_unifLaw` for uniform weights on finite
  sets (Efron's bootstrap). Tools: `supBL1_eq_dBL_map`, `weakConv_iff_tendsto_dBL_map`,
  `measurable_comp_of_continuousOn`, `exists_isSeparable_map_compl_eq_zero`.
* Non-vacuity examples for every delta-method theorem (the mean, a map on `ℝ → ℝ`, along an
  integrable weight, with a one-point bootstrap and a constant centre), a moving-centre example
  (the square map along `θ_n = 1 + 1/(n + 1) ∈ quasiSeqsAt`), and the reduction (the square map,
  through Lemma 3.10.7). These examples are deliberately small; the substantive instance, with a
  random centre `𝔽ₙ` and Efron's bootstrap, is `avar_empiricalCDF_bootstrap_ae_unitUniform` in
  `Literature/DistortionBootstrapAS.lean`.

The application to the empirical distribution function (distortion risk measures and AVaR,
BZ18, Theorem 1, conclusion (5)) is `Literature/DistortionBootstrapAS.lean`.

## Deviations and generality

* **Target.** BZ18 allow `H : V_H → Ṽ` with differences in a normed subspace `Ẽ ⊆ Ṽ` (the
  "trace"); here the target `F` is itself normed (Definition A1 (v), `Ẽ = Ṽ`).
* **Mode of convergence.** BZ18's (A7) and (A9)–(A11) are convergence `⇝°` for the open-ball
  σ-field. Here hypotheses and conclusions are Hoffmann-Jørgensen convergence (`WeakConv`, outer
  expectations) or, in the `d_BL` form, `d_BL` of laws for the Borel σ-field. Hoffmann-Jørgensen
  convergence implies `⇝°` (BZ16, p. 1195), so the hypotheses here are at least as strong as
  BZ18's: the theorems are parallel versions in the Hoffmann-Jørgensen framework, not strict
  generalizations. In the `d_BL` form the section measurability `hmeas` (Borel measurability of
  `w ↦ Z_n(ω, w)` and `w ↦ φ(T_n(ω, w))` for each `ω`) and BZ18's joint measurability for the
  open-ball σ-fields are incomparable; `hmeas` holds for finite weight sets.
* **Measurability and condition (d).** Within the Hoffmann-Jørgensen formulation
  (`conditionalDeltaMethod_ae`), BZ18's measurability conditions (a) (second part), (b) and (f),
  and the measurable extension (d) of the derivative, continuous at every point of the tangent
  space, are not needed: for almost every data point the conclusion is the extended continuous
  mapping theorem applied to the conditional laws, and continuity of `φ'` on `C₀` (part of
  Definition A1) suffices.
* **The set `S`.** As in BZ18, Theorem A4, no condition is imposed on `S`. (The proof uses no
  closure property of `S`, e.g. under subsequences: the extended continuous mapping theorem works
  with whole sequences and the limit set `D∞`, `ExtendedContinuity`.) BZ18 take `S` to consist of
  sequences in `V_H`, and Definition A1 (ii) asks `θ ∈ V_H`; `UniformQuasiHadamardDirDiff`
  requires neither (`quasiSeqsAt` keeps `θ_n ∈ V_φ`, but not `θ ∈ V_φ`), which is harmless since
  only the points `θ_n + t_n ι(h_n) ∈ V_φ` are evaluated.
* **Limit.** BZ18: `ξ` takes values in a separable subspace `E₀` (their notation) of the open-ball
  σ-field. Here `X₀` is Borel measurable, takes values in the tangent set `C₀` (any subset of
  `E₀`, not necessarily a subspace) and is separable (`X₀ ∈ s` outside an outer-null set, `s`
  separable).
* **Bootstrap model.** Data `ω ∈ (Ω, μ)` and weights `w ∈ W_n` with laws `ξ_n` that may depend
  on `n` (BZ18: one product space `(Ω × Ω', P ⊗ P')`). Only `T_n(ω, w) ∈ V_φ` is required, not
  `C_n(ω) ∈ V_φ`. "Almost surely" is `∀ᵐ`. Rates: `r_n > 0` for every `n` and `r_n → ∞`, as BZ18's
  `a_n`.
* **Mean.** `uniformQuasiHadamardDiff_meanOfCDF` holds with respect to every sequence with finite
  mean, without convergence, because the mean is affine.

## Not formalized

* BZ16, Corollary 4.2 (ii) at `𝔽ₙ`: the almost sure bootstrap hypothesis (f) with (non-uniform)
  quasi-Hadamard differentiability and a conclusion in outer probability. BZ16, Theorem 3.1 (ii),
  in general form is `QuasiHadamardDirDiff.conditionalDeltaMethod_of_additive_weights_ae`
  (`Statistics/QuasiHadamardBootstrapAE.lean`), under the joint measurability `hdist` of (f)
  (measurable distances to the points of a set with finite nets carrying the limit) and Borel
  a.e.-measurable sections; it needs no measurability of `ω ↦ d_BL(…)` (BZ16, p. 1189, note that
  it is unclear whether (f) implies (f′)). Corollary 4.2 (ii) at `𝔽ₙ` is not formalized, because
  `hdist` is not verified in `B_m(ℝ)`. Under uniform quasi-Hadamard differentiability the
  conclusion here is almost sure.
* BZ18, Definition A1 and Theorem A4 with a trace `Ẽ ≠ Ṽ`. (The measurability assertion
  "`H_S(ξ)` is measurable for the open-ball σ-field" is formalized in the stronger Borel form,
  `measurable_comp_of_continuousOn`.)
* BZ18, Example A2 (centring `C_n` different from `T_n`) is covered by the abstract theorems
  (`C_n` is arbitrary) but not instantiated.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open TopologicalSpace (IsSeparable)
open scoped BoundedContinuousFunction

section Definitions

variable {V E₀ F : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Uniform quasi-Hadamard (directional) differentiability with respect to a set `S` of
sequences** (Beutner and Zähle (2018), Definition A1 (i), p. 20). `φ : V_φ ⊆ V → F` is uniformly
quasi-Hadamard differentiable with respect to `S` tangentially to `C₀⟨V₀⟩` (the normed subspace
`V₀` encoded as `ι : E₀ → V`, as in `QuasiHadamardDirDiff`) with derivative `φ'` if `φ'` is
continuous on `C₀` and `(φ(θ_n + t_n ι(h_n)) − φ(θ_n))/t_n → φ'(h)` for every `(θ_n) ∈ S`, all
`t_n > 0` with `t_n → 0`, and all `h_n → h ∈ C₀` in `E₀` with `θ_n + t_n ι(h_n) ∈ V_φ`. The
target `F` is normed (BZ18's trace `Ẽ` equal to the target space `Ṽ`, Definition A1 (v)). BZ18
take `S` to consist of sequences in `V_φ`; this is not required here (only the points
`θ_n + t_n ι(h_n) ∈ V_φ` are used). -/
structure UniformQuasiHadamardDirDiff (φ : V → F) (Vφ : Set V) (S : Set (ℕ → V))
    (ι : E₀ →ₗ[ℝ] V) (C₀ : Set E₀) (φ' : E₀ → F) : Prop where
  continuousOn : ContinuousOn φ' C₀
  tendsto : ∀ θs ∈ S, ∀ (t : ℕ → ℝ) (h : ℕ → E₀) (h₀ : E₀), h₀ ∈ C₀ → (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ n, θs n + t n • ι (h n) ∈ Vφ) →
    Tendsto (fun n => (t n)⁻¹ • (φ (θs n + t n • ι (h n)) - φ (θs n))) atTop (𝓝 (φ' h₀))

/-- **Uniform quasi-Hadamard differentiability with a linear derivative** (the library's
two-sided linear notion, mirroring `QuasiHadamardDiff`): `φ'` is continuous and linear on `C₀`
and the difference quotients of `UniformQuasiHadamardDirDiff` converge along all `t_n → 0` with
`t_n ≠ 0`. -/
structure UniformQuasiHadamardDiff (φ : V → F) (Vφ : Set V) (S : Set (ℕ → V))
    (ι : E₀ →ₗ[ℝ] V) (C₀ : Set E₀) (φ' : E₀ → F) : Prop where
  continuousOn : ContinuousOn φ' C₀
  isLinearOn : IsLinearOn φ' C₀
  tendsto : ∀ θs ∈ S, ∀ (t : ℕ → ℝ) (h : ℕ → E₀) (h₀ : E₀), h₀ ∈ C₀ → (∀ n, t n ≠ 0) →
    Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ n, θs n + t n • ι (h n) ∈ Vφ) →
    Tendsto (fun n => (t n)⁻¹ • (φ (θs n + t n • ι (h n)) - φ (θs n))) atTop (𝓝 (φ' h₀))

/-- The sequences of Beutner and Zähle (2018), Definition A1 (ii), p. 21: `θ_n ∈ V_φ` with
`θ_n − θ ∈ V₀` and `‖θ_n − θ‖_{V₀} → 0`, encoded as `θ_n = θ + ι(y_n)` with `y_n → 0` in `E₀`.
Uniform quasi-Hadamard differentiability with respect to this set is "at `θ`". BZ18 also ask
`θ ∈ V_φ`; this is not required here. -/
def quasiSeqsAt (Vφ : Set V) (θ : V) (ι : E₀ →ₗ[ℝ] V) : Set (ℕ → V) :=
  {θs | (∀ n, θs n ∈ Vφ) ∧ ∃ y : ℕ → E₀, (∀ n, θs n = θ + ι (y n)) ∧ Tendsto y atTop (𝓝 0)}

variable {φ : V → F} {Vφ : Set V} {S : Set (ℕ → V)} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀}
  {φ' : E₀ → F} {θ : V}

/-- The linear notion implies the directional one (restrict to `t_n > 0`). -/
theorem UniformQuasiHadamardDiff.uniformQuasiHadamardDirDiff
    (hU : UniformQuasiHadamardDiff φ Vφ S ι C₀ φ') : UniformQuasiHadamardDirDiff φ Vφ S ι C₀ φ' :=
  ⟨hU.continuousOn, fun θs hθ t h h₀ h₀C ht => hU.tendsto θs hθ t h h₀ h₀C fun n => (ht n).ne'⟩

/-- Uniform quasi-Hadamard differentiability is antitone in the set of sequences and in the
tangent set (BZ18, p. 21: "the smaller the family `S` the weaker the condition"). -/
theorem UniformQuasiHadamardDirDiff.mono {S₁ : Set (ℕ → V)} {C₁ : Set E₀} (hS : S₁ ⊆ S)
    (hC : C₁ ⊆ C₀) (hU : UniformQuasiHadamardDirDiff φ Vφ S ι C₀ φ') :
    UniformQuasiHadamardDirDiff φ Vφ S₁ ι C₁ φ' :=
  ⟨hU.continuousOn.mono hC, fun θs hθ t h h₀ h₀C => hU.tendsto θs (hS hθ) t h h₀ (hC h₀C)⟩

/-- **Definition A1 (iii)** (BZ18, p. 21): with respect to the single constant sequence `θ`,
uniform quasi-Hadamard differentiability is quasi-Hadamard differentiability at `θ`
(`QuasiHadamardDirDiff`, BZ16, Definition C.3). -/
theorem uniformQuasiHadamardDirDiff_const_iff :
    UniformQuasiHadamardDirDiff φ Vφ {fun _ => θ} ι C₀ φ' ↔ QuasiHadamardDirDiff φ Vφ θ ι C₀ φ' :=
  ⟨fun hU => ⟨hU.continuousOn, hU.tendsto _ rfl⟩, fun hφ => ⟨hφ.continuousOn, by
    rintro _ rfl
    exact hφ.tendsto⟩⟩

/-- If the constant sequence `θ` belongs to `S`, uniform quasi-Hadamard differentiability with
respect to `S` implies quasi-Hadamard differentiability at `θ`. -/
theorem UniformQuasiHadamardDirDiff.quasiHadamardDirDiff
    (hU : UniformQuasiHadamardDirDiff φ Vφ S ι C₀ φ') (hθ : (fun _ => θ) ∈ S) :
    QuasiHadamardDirDiff φ Vφ θ ι C₀ φ' :=
  uniformQuasiHadamardDirDiff_const_iff.1 (hU.mono (singleton_subset_iff.2 hθ) subset_rfl)

/-- **Reduction to uniform Hadamard differentiability** (the library's observation, the uniform
analogue of `quasiHadamardDirDiff_iff_hadamardDirDiff`): `φ` is uniformly quasi-Hadamard
differentiable at `θ` (with respect to `quasiSeqsAt V_φ θ ι`, BZ18, Definition A1 (ii)) iff `φ'`
is continuous on `C₀` and the pull-back `x ↦ φ(θ + ι x)` on `{x | θ + ι x ∈ V_φ}` satisfies the
uniform Hadamard condition (3.10.12) of van der Vaart and Wellner (2023) at `0` tangentially to
`C₀` (`UniformHadamardDirDiff`). In particular every sufficient condition for (3.10.12)
(`uniformHadamardDirDiff_of_dirDeriv`, Lemma 3.10.7) transfers. -/
theorem uniformQuasiHadamardDirDiff_quasiSeqsAt_iff :
    UniformQuasiHadamardDirDiff φ Vφ (quasiSeqsAt Vφ θ ι) ι C₀ φ' ↔
      ContinuousOn φ' C₀ ∧
        UniformHadamardDirDiff (fun x => φ (θ + ι x)) {x | θ + ι x ∈ Vφ} 0 C₀ φ' := by
  constructor
  · intro hU
    refine ⟨hU.continuousOn, fun t Q h h₀ h₀C ht ht0 hQ hh hQD hQtD => ?_⟩
    have hmem : (fun n => θ + ι (Q n)) ∈ quasiSeqsAt Vφ θ ι :=
      ⟨fun n => hQD n, Q, fun n => rfl, hQ⟩
    have := hU.tendsto _ hmem t h h₀ h₀C ht ht0 hh fun n => by
      have := hQtD n
      simp only [mem_ofPred_eq, map_add, map_smul] at this
      rwa [← add_assoc] at this
    refine this.congr fun n => ?_
    simp only [map_add, map_smul, add_assoc]
  · rintro ⟨hc, hU⟩
    refine ⟨hc, fun θs ⟨hθV, y, hy, hy0⟩ t h h₀ h₀C ht ht0 hh hdom => ?_⟩
    have := hU t y h h₀ h₀C ht ht0 hy0 hh (fun n => by
      show θ + ι (y n) ∈ Vφ
      rw [← hy n]; exact hθV n) (fun n => by
      show θ + ι (y n + t n • h n) ∈ Vφ
      rw [map_add, map_smul, ← add_assoc, ← hy n]; exact hdom n)
    refine this.congr fun n => ?_
    simp only [map_add, map_smul, ← add_assoc, ← hy n]

/-- **Maps that are affine along `V₀` at every point of the sequences in `S`** (the uniform
analogue of `quasiHadamardDiff_of_add_smul`): if `φ(θ_n + t ι(x)) − φ(θ_n) = t A(x)` whenever
`(θ_n) ∈ S` and `θ_n + t ι(x) ∈ V_φ`, for a continuous linear `A : E₀ → F`, then `φ` is uniformly
quasi-Hadamard differentiable with respect to `S`, tangentially to every `C₀`, with
derivative `A`. -/
theorem uniformQuasiHadamardDiff_of_add_smul (C₀ : Set E₀) (A : E₀ →L[ℝ] F)
    (hA : ∀ θs ∈ S, ∀ (n : ℕ) (t : ℝ) (x : E₀), θs n + t • ι x ∈ Vφ →
      φ (θs n + t • ι x) - φ (θs n) = t • A x) :
    UniformQuasiHadamardDiff φ Vφ S ι C₀ A where
  continuousOn := A.continuous.continuousOn
  isLinearOn := ⟨fun x _ y _ => map_add A x y, fun c x _ => map_smul A c x⟩
  tendsto := by
    intro θs hθ t h h₀ _ ht _ hh hdom
    refine ((A.continuous.tendsto h₀).comp hh).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [hA θs hθ n _ _ (hdom n), smul_smul, inv_mul_cancel₀ (ht n), one_smul]

/-- The hypothesis of the extended continuous mapping theorem (`ExtendedContinuity`, van der
Vaart and Wellner (2023), Theorem 1.11.1) for the rescaled increments along a sequence
`(θ_n) ∈ S`: with `D_n = {x | θ_n + r_n⁻¹ ι(x) ∈ V_φ}` and
`g_n(x) = r_n(φ(θ_n + r_n⁻¹ ι(x)) − φ(θ_n))`, `g_n(x_n) → φ'(x)` whenever `x_n ∈ D_n`,
`x_n → x ∈ C₀`. -/
theorem UniformQuasiHadamardDirDiff.extendedContinuity
    (hU : UniformQuasiHadamardDirDiff φ Vφ S ι C₀ φ') {θs : ℕ → V} (hθ : θs ∈ S) {r : ℕ → ℝ}
    (hr0 : ∀ n, 0 < r n) (hr : Tendsto r atTop atTop) :
    ExtendedContinuity (fun n => {x | θs n + (r n)⁻¹ • ι x ∈ Vφ}) C₀
      (fun n x => r n • (φ (θs n + (r n)⁻¹ • ι x) - φ (θs n))) φ' := by
  intro x x₀ hx hx₀ hlim
  have := hU.tendsto θs hθ (fun n => (r n)⁻¹) x x₀ hx₀ (fun n => inv_pos.2 (hr0 n))
    (tendsto_inv_atTop_zero.comp hr) hlim hx
  simpa only [inv_inv] using this

end Definitions

section BLTools

variable {ι' : Type*} {Ω : ι' → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
  [OpensMeasurableSpace D]

/-- For measurable maps, `sup_{f ∈ BL₁} |E* f(X_i) − ∫ f dL|` is the bounded Lipschitz distance
of the law of `X_i` from `L`. -/
theorem supBL1_eq_dBL_map {X : ∀ i, Ω i → D} (hX : ∀ i, Measurable (X i)) (L : Measure D)
    (i : ι') : supBL1 μ X L i = dBL ((μ i).map (X i)) L := by
  unfold supBL1 dBL
  congr 1
  funext f
  rw [outerExp_eq_integral (μ := μ i) (T := fun ω => (f : D → ℝ) (X i ω))
      ⟨1, fun ω => f.2.1 _⟩ ((BL1.toBCF f.2).continuous.measurable.comp (hX i)),
    integral_map (hX i).aemeasurable f.2.2.continuous.aestronglyMeasurable]

/-- **Weak convergence of measurable maps to a separable limit is `d_BL` convergence of their
laws** (from `weakConv_iff_tendsto_supBL1`, van der Vaart and Wellner (2023), §1.12). -/
theorem weakConv_iff_tendsto_dBL_map {l : Filter ι'} {X : ∀ i, Ω i → D}
    (hX : ∀ i, Measurable (X i)) {L : Measure D} [IsProbabilityMeasure L] {s : Set D}
    (hs : IsSeparable s) (hLs : L sᶜ = 0) :
    WeakConv μ X l L ↔ Tendsto (fun i => dBL ((μ i).map (X i)) L) l (𝓝 0) := by
  rw [weakConv_iff_tendsto_supBL1 hs hLs,
    show supBL1 μ X L = fun i => dBL ((μ i).map (X i)) L from funext (supBL1_eq_dBL_map hX L)]

end BLTools

section DeltaMethod

variable {V E₀ F : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [MeasurableSpace E₀] [OpensMeasurableSpace E₀] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  {φ : V → F} {Vφ : Set V} {S : Set (ℕ → V)} {ι : E₀ →ₗ[ℝ] V} {C₀ : Set E₀} {φ' : E₀ → F}

/-- **Theorem A3** of Beutner and Zähle (2018) (p. 22), the delta method at a moving centre: if
`φ` is uniformly quasi-Hadamard differentiable with respect to `S` tangentially to `C₀⟨V₀⟩`,
`(θ_n) ∈ S`, `r_n > 0`, `r_n → ∞`, `T_n ∈ V_φ`, `r_n(T_n − θ_n) = ι(Z_n)` and `Z_n ⇝ X₀` in `E₀`
with `X₀` Borel measurable, separable and with values in `C₀`, then
`r_n(φ(T_n) − φ(θ_n)) ⇝ φ'(X₀)`. Proof: the extended continuous mapping theorem
(`weakConv_extended`, van der Vaart and Wellner (2023), Theorem 1.11.1 (i)) with
`UniformQuasiHadamardDirDiff.extendedContinuity`. -/
theorem UniformQuasiHadamardDirDiff.deltaMethod_movingCenter
    (hU : UniformQuasiHadamardDirDiff φ Vφ S ι C₀ φ') {θs : ℕ → V} (hθ : θs ∈ S) {r : ℕ → ℝ}
    (hr0 : ∀ n, 0 < r n) (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {T : ∀ n, Ω n → V} (hT : ∀ n ω, T n ω ∈ Vφ) {Z : ∀ n, Ω n → E₀}
    (hZ : ∀ n ω, ι (Z n ω) = r n • (T n ω - θs n)) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → E₀} (hX₀ : Measurable X₀)
    (hX₀C : ∀ ω, X₀ ω ∈ C₀) (hsep : ∃ s : Set E₀, IsSeparable s ∧ μ₀ (X₀ ⁻¹' sᶜ) = 0)
    (hconv : WeakConv μ Z atTop (μ₀.map X₀)) :
    WeakConv μ (fun n ω => r n • (φ (T n ω) - φ (θs n))) atTop
      (μ₀.map fun ω => φ' (X₀ ω)) := by
  have hrep : ∀ n ω, θs n + (r n)⁻¹ • ι (Z n ω) = T n ω := fun n ω => by
    rw [hZ, inv_smul_smul₀ (hr0 n).ne', add_sub_cancel]
  have := weakConv_extended (hU.extendedContinuity hθ hr0 hr) (Xn := Z)
    (fun n ω => show θs n + (r n)⁻¹ • ι (Z n ω) ∈ Vφ by rw [hrep]; exact hT n ω) hX₀ hX₀C
    hsep hconv
  simpa only [hrep] using this

/-- **The delta method for the almost sure bootstrap** (Beutner and Zähle (2018), Theorem A4,
pp. 22–23), in the Hoffmann-Jørgensen form. Data `ω` on `(Ω, μ)`, bootstrap weights
`w` on measurable spaces `W_n` with laws `ξ_n`, centring `C_n(ω) ∈ V`, bootstrap statistic
`T_n(ω, w) ∈ V`, `r_n > 0`, `r_n → ∞`, and `Z_n(ω, w) ∈ E₀` with `ι(Z_n) = r_n(T_n − C_n)`.
If `φ` is uniformly quasi-Hadamard differentiable with respect to `S` tangentially to `C₀⟨V₀⟩`
(`UniformQuasiHadamardDirDiff`, BZ18, Definition A1 (i)), and for almost every `ω`:
`(C_n(ω))_n ∈ S` (BZ18, (e)), `T_n(ω, w) ∈ V_φ` for all `n`, `w`, the representation holds, and
`Z_n(ω, ·) ⇝ X₀` under `ξ_n` (BZ18, (A10)), with `X₀` Borel measurable, separable and with values
in `C₀`, then for almost every `ω`, `r_n(φ(T_n(ω, ·)) − φ(C_n(ω))) ⇝ φ'(X₀)` under `ξ_n`
(BZ18, (A11)). For each `ω` this is `UniformQuasiHadamardDirDiff.deltaMethod_movingCenter`.
See the module docstring for the deviations (no measurability conditions; no condition (d)). -/
theorem UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae
    (hU : UniformQuasiHadamardDirDiff φ Vφ S ι C₀ φ') {r : ℕ → ℝ} (hr0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop atTop) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {C : ℕ → Ω → V} {T : ∀ n, Ω → W n → V}
    {Z : ∀ n, Ω → W n → E₀} (hS : ∀ᵐ ω ∂μ, (fun n => C n ω) ∈ S)
    (hT : ∀ᵐ ω ∂μ, ∀ n w, T n ω w ∈ Vφ)
    (hZ : ∀ᵐ ω ∂μ, ∀ n w, ι (Z n ω w) = r n • (T n ω w - C n ω)) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → E₀}
    (hX₀ : Measurable X₀) (hX₀C : ∀ ω, X₀ ω ∈ C₀)
    (hsep : ∃ s : Set E₀, IsSeparable s ∧ μ₀ (X₀ ⁻¹' sᶜ) = 0)
    (hboot : ∀ᵐ ω ∂μ, WeakConv ξ (fun n w => Z n ω w) atTop (μ₀.map X₀)) :
    ∀ᵐ ω ∂μ, WeakConv ξ (fun n w => r n • (φ (T n ω w) - φ (C n ω))) atTop
      (μ₀.map fun x => φ' (X₀ x)) := by
  filter_upwards [hS, hT, hZ, hboot] with ω h1 h2 h3 h4
  exact hU.deltaMethod_movingCenter h1 hr0 hr (μ := ξ) (T := fun n w => T n ω w) h2 h3 hX₀
    hX₀C hsep h4

omit [NormedSpace ℝ E₀] [NormedSpace ℝ F] in
/-- A map continuous on `C₀`, composed with a measurable `X₀` taking values in `C₀`, is
measurable. -/
theorem measurable_comp_of_continuousOn {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (hφ' : ContinuousOn φ' C₀) {X₀ : Ω₀ → E₀} (hX₀ : Measurable X₀) (hX₀C : ∀ ω, X₀ ω ∈ C₀) :
    Measurable fun ω => φ' (X₀ ω) :=
  hφ'.domRestrict.measurable.comp (hX₀.subtype_mk (h := hX₀C))

omit [NormedSpace ℝ E₀] [NormedSpace ℝ F] in
/-- The law of `X₀` and its image under `φ'` are concentrated on separable sets. -/
theorem exists_isSeparable_map_compl_eq_zero (hφ' : ContinuousOn φ' C₀) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} {X₀ : Ω₀ → E₀} (hX₀ : Measurable X₀)
    (hX₀C : ∀ ω, X₀ ω ∈ C₀) {s : Set E₀} (hs : IsSeparable s) (hs0 : μ₀ (X₀ ⁻¹' sᶜ) = 0) :
    (μ₀.map X₀) (closure s)ᶜ = 0 ∧
      ∃ s' : Set F, IsSeparable s' ∧ (μ₀.map fun ω => φ' (X₀ ω)) s'ᶜ = 0 := by
  refine ⟨?_, closure (φ' '' (s ∩ C₀)), ((hφ'.mono inter_subset_right).isSeparable_image
    (hs.mono inter_subset_left)).closure, ?_⟩
  · rw [Measure.map_apply hX₀ isClosed_closure.measurableSet.compl]
    exact measure_mono_null (preimage_mono (compl_subset_compl.2 subset_closure)) hs0
  · rw [Measure.map_apply (measurable_comp_of_continuousOn hφ' hX₀ hX₀C)
      isClosed_closure.measurableSet.compl]
    refine measure_mono_null (fun ω (hω : φ' (X₀ ω) ∈ (closure (φ' '' (s ∩ C₀)))ᶜ)
      (hωs : X₀ ω ∈ s) => hω ?_) hs0
    exact subset_closure ⟨X₀ ω, ⟨hωs, hX₀C ω⟩, rfl⟩

/-- **The delta method for the almost sure bootstrap** (BZ18, Theorem A4) in the bounded
Lipschitz form (A7) of the paper: under the hypotheses of
`UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae`, with the bootstrap hypothesis
`d_BL(ξ_n ∘ Z_n(ω, ·)⁻¹, law X₀) → 0` almost surely, and for almost every `ω` the maps
`w ↦ Z_n(ω, w)` and `w ↦ φ(T_n(ω, w))` measurable (BZ18, (a), (b), for the Borel σ-fields), the
conclusion is `d_BL(ξ_n ∘ (r_n(φ(T_n(ω, ·)) − φ(C_n(ω))))⁻¹, law φ'(X₀)) → 0` almost surely. -/
theorem UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae_dBL
    (hU : UniformQuasiHadamardDirDiff φ Vφ S ι C₀ φ') {r : ℕ → ℝ} (hr0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop atTop) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {C : ℕ → Ω → V} {T : ∀ n, Ω → W n → V}
    {Z : ∀ n, Ω → W n → E₀} (hS : ∀ᵐ ω ∂μ, (fun n => C n ω) ∈ S)
    (hT : ∀ᵐ ω ∂μ, ∀ n w, T n ω w ∈ Vφ)
    (hZ : ∀ᵐ ω ∂μ, ∀ n w, ι (Z n ω w) = r n • (T n ω w - C n ω))
    (hmeas : ∀ᵐ ω ∂μ, ∀ n, Measurable (Z n ω) ∧ Measurable fun w => φ (T n ω w))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → E₀} (hX₀ : Measurable X₀) (hX₀C : ∀ ω, X₀ ω ∈ C₀)
    (hsep : ∃ s : Set E₀, IsSeparable s ∧ μ₀ (X₀ ⁻¹' sᶜ) = 0)
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map (Z n ω)) (μ₀.map X₀)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (φ (T n ω w) - φ (C n ω)))
      (μ₀.map fun x => φ' (X₀ x))) atTop (𝓝 0) := by
  obtain ⟨s, hs, hs0⟩ := hsep
  obtain ⟨hL, s', hs', hL'⟩ :=
    exists_isSeparable_map_compl_eq_zero hU.continuousOn hX₀ hX₀C hs hs0
  have hboot' : ∀ᵐ ω ∂μ, WeakConv ξ (fun n w => Z n ω w) atTop (μ₀.map X₀) := by
    filter_upwards [hboot, hmeas] with ω h1 h2
    exact (weakConv_iff_tendsto_dBL_map (fun n => (h2 n).1) hs.closure hL).2 h1
  filter_upwards [hU.conditionalDeltaMethod_ae hr0 hr hS hT hZ hX₀ hX₀C ⟨s, hs, hs0⟩ hboot',
    hmeas] with ω h1 h2
  refine (weakConv_iff_tendsto_dBL_map (fun n => ?_) hs' hL').1 h1
  exact (show Continuous fun y : F => r n • (y - φ (C n ω)) by fun_prop).measurable.comp
    (h2 n).2

/-- **The delta method for the almost sure bootstrap with uniform weights on finite sets**
(BZ18, Theorem A4, in the library's bootstrap model of `HadamardDiff.conditionalDeltaMethod`:
the conditional law given `ω` is the uniform law over a finite nonempty `W_n`, e.g. Efron's index
vectors). The case `ξ_n = unifLaw id` (all maps measurable for the discrete σ-field) of
`UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae_dBL`. -/
theorem UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae_unifLaw
    (hU : UniformQuasiHadamardDirDiff φ Vφ S ι C₀ φ') {r : ℕ → ℝ} (hr0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop atTop) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] {C : ℕ → Ω → V}
    {T : ∀ n, Ω → W n → V} {Z : ∀ n, Ω → W n → E₀} (hS : ∀ᵐ ω ∂μ, (fun n => C n ω) ∈ S)
    (hT : ∀ᵐ ω ∂μ, ∀ n w, T n ω w ∈ Vφ)
    (hZ : ∀ᵐ ω ∂μ, ∀ n w, ι (Z n ω w) = r n • (T n ω w - C n ω))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X₀ : Ω₀ → E₀} (hX₀ : Measurable X₀) (hX₀C : ∀ ω, X₀ ω ∈ C₀)
    (hsep : ∃ s : Set E₀, IsSeparable s ∧ μ₀ (X₀ ⁻¹' sᶜ) = 0)
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (unifLaw fun w => Z n ω w) (μ₀.map X₀)) atTop
      (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (unifLaw fun w => r n • (φ (T n ω w) - φ (C n ω)))
      (μ₀.map fun x => φ' (X₀ x))) atTop (𝓝 0) := by
  let _ : ∀ n, MeasurableSpace (W n) := fun _ => ⊤
  have : ∀ n, IsProbabilityMeasure (unifLaw (id : W n → W n)) := fun n =>
    isProbabilityMeasure_unifLaw id
  have e1 : ∀ n ω, unifLaw (fun w => Z n ω w) = (unifLaw (id : W n → W n)).map (Z n ω) :=
    fun n ω => unifLaw_eq_map_top _
  have e2 : ∀ n ω, unifLaw (fun w => r n • (φ (T n ω w) - φ (C n ω))) =
      (unifLaw (id : W n → W n)).map fun w => r n • (φ (T n ω w) - φ (C n ω)) :=
    fun n ω => unifLaw_eq_map_top _
  simp only [e1] at hboot
  simp only [e2]
  exact hU.conditionalDeltaMethod_ae_dBL hr0 hr (ξ := fun n => unifLaw (id : W n → W n)) hS hT
    hZ (Eventually.of_forall fun _ _ => ⟨measurable_from_top, measurable_from_top⟩) hX₀ hX₀C
    hsep hboot

end DeltaMethod

section Mean

/-- **The mean is uniformly quasi-Hadamard differentiable** with respect to every sequence of
functions with finite mean (the library's uniform form of `quasiHadamardDiff_meanOfCDF`, the case
`g = id` of Beutner and Zähle (2010), Theorem 2.2): for an integrable weight `w`, `meanOfCDF` is
uniformly quasi-Hadamard differentiable with respect to the set of all sequences `(θ_n)` with
`1_{[0,∞)} − θ_n` integrable, tangentially to `C_w⟨C_w⟩` (`weightedEmbed w`, every tangent set),
domain all of `ℝ → ℝ`, with derivative `g ↦ −∫ w g`. Unlike BZ18, Definition A1 (ii), the
sequences need not converge. -/
theorem uniformQuasiHadamardDiff_meanOfCDF {w : ℝ → ℝ} (hw : Integrable w)
    (C₀ : Set (ℝ →ᵇ ℝ)) :
    UniformQuasiHadamardDiff meanOfCDF univ
      {θs | ∀ n, Integrable fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - θs n t}
      (weightedEmbed w) C₀ ⇑(-weightedIntegral hw) := by
  refine uniformQuasiHadamardDiff_of_add_smul C₀ _ fun θs hθ n t g _ => ?_
  rw [meanOfCDF_add (hθ n) (v := t • weightedEmbed w g) ((integrable_weightedEmbed hw g).smul t)]
  simp only [Pi.smul_apply, neg_apply, weightedIntegral_apply, smul_eq_mul]
  rw [integral_const_mul]
  ring

end Mean

/-! ### Non-vacuity examples -/

section Examples

/-- The increments `x v` along the integrable weight `v(t) = (1 + |t|)^{−2}`. -/
private noncomputable def exV : ℝ →ₗ[ℝ] (ℝ → ℝ) :=
  LinearMap.smulRight LinearMap.id fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))

/-- The derivative `x ↦ −x ∫ v` of the mean along `exV`. -/
private noncomputable def exA : ℝ →L[ℝ] ℝ :=
  (-∫ t : ℝ, (1 + ‖t‖) ^ (-(2 : ℝ))) • ContinuousLinearMap.id ℝ ℝ

/-- The distribution function of the point mass at `0`. -/
private noncomputable def exF : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun _ => (1 : ℝ)

/-- The finite-mean sequences. -/
private def exS : Set (ℕ → ℝ → ℝ) :=
  {θs | ∀ n, Integrable fun t => (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t - θs n t}

/-- The mean along `exV` is uniformly quasi-Hadamard differentiable with respect to `exS`. -/
private theorem exU : UniformQuasiHadamardDirDiff meanOfCDF univ exS exV univ exA := by
  refine (uniformQuasiHadamardDiff_of_add_smul univ exA fun θs hθ n t x _ => ?_)
    |>.uniformQuasiHadamardDirDiff
  have hv := integrable_polyWeight (lam := 2) one_lt_two
  rw [meanOfCDF_add (hθ n) (v := t • exV x) (by
    simp only [exV, LinearMap.smulRight_apply, LinearMap.id_apply]
    exact (hv.smul x).smul t)]
  simp only [exV, exA, LinearMap.smulRight_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul, smul_apply, ContinuousLinearMap.id_apply]
  rw [integral_const_mul, integral_const_mul]
  ring

private theorem exF_mem : (fun _ : ℕ => exF) ∈ exS := fun _ => by
  simp only [exF, sub_self]
  exact integrable_zero _ _ _

private theorem exZ (n : ℕ) :
    exV 1 = ((n : ℝ) + 1) • (exF + ((n : ℝ) + 1)⁻¹ • exV 1 - exF) := by
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

private theorem exr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private theorem exSep : ∃ s : Set ℝ, IsSeparable s ∧
    Measure.dirac () ((fun _ : Unit => (1 : ℝ)) ⁻¹' sᶜ) = 0 :=
  ⟨{1}, (countable_singleton 1).isSeparable, by simp⟩

private theorem exWeakConv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] :
    WeakConv μ (fun _ _ => (1 : ℝ)) atTop ((Measure.dirac ()).map fun _ : Unit => (1 : ℝ)) := by
  intro f
  rw [Measure.map_const, measure_univ, one_smul, integral_dirac]
  simp only [outerExp_const]
  exact tendsto_const_nhds

private theorem exDBL : dBL ((Measure.dirac ()).map fun _ : Unit => (1 : ℝ))
    ((Measure.dirac ()).map fun _ : Unit => (1 : ℝ)) = 0 := by
  simp [dBL, Real.iSup_const_zero]

/-- Non-vacuity of `UniformQuasiHadamardDirDiff.deltaMethod_movingCenter` (BZ18, Theorem A3):
the mean (a map on `ℝ → ℝ`, which carries no norm) along `x ↦ x v`, at the constant centre `F`
(the distribution function of `δ₀`), with `T_n = F + (n + 1)⁻¹ v`, so that `Z_n = 1`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => ((n : ℝ) + 1) • (meanOfCDF (exF + ((n : ℝ) + 1)⁻¹ • exV 1) -
      meanOfCDF exF)) atTop ((Measure.dirac ()).map fun _ : Unit => exA 1) :=
  exU.deltaMethod_movingCenter exF_mem (fun n => by positivity) exr
    (T := fun n _ => exF + ((n : ℝ) + 1)⁻¹ • exV 1) (fun _ _ => mem_univ _)
    (Z := fun _ _ => 1) (fun n _ => exZ n) measurable_const (fun _ => mem_univ _) exSep
    exWeakConv

/-- Non-vacuity of `UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae` (BZ18, Theorem A4):
the mean along `x ↦ x v`, centring `C_n = F` (the distribution function of `δ₀`), the one-point
bootstrap `T_n = F + (n + 1)⁻¹ v` (so `Z_n = 1`), and the limit `δ₁`. -/
example : ∀ᵐ _ω ∂(Measure.dirac ()), WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => ((n : ℝ) + 1) • (meanOfCDF (exF + ((n : ℝ) + 1)⁻¹ • exV 1) -
      meanOfCDF exF)) atTop ((Measure.dirac ()).map fun _ : Unit => exA 1) :=
  exU.conditionalDeltaMethod_ae (fun n => by positivity) exr (μ := Measure.dirac ())
    (ξ := fun _ => Measure.dirac ()) (C := fun _ _ => exF)
    (T := fun n _ _ => exF + ((n : ℝ) + 1)⁻¹ • exV 1) (Z := fun _ _ _ => 1)
    (Eventually.of_forall fun _ => exF_mem) (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ n _ => exZ n) measurable_const (fun _ => mem_univ _) exSep
    (Eventually.of_forall fun _ => exWeakConv)

/-- Non-vacuity of `UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae_dBL`, with the same
data as the previous example. -/
example : ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun n : ℕ => dBL ((Measure.dirac ()).map
    fun _ : Unit => ((n : ℝ) + 1) • (meanOfCDF (exF + ((n : ℝ) + 1)⁻¹ • exV 1) -
      meanOfCDF exF)) ((Measure.dirac ()).map fun _ : Unit => exA 1)) atTop (𝓝 0) :=
  exU.conditionalDeltaMethod_ae_dBL (fun n => by positivity) exr (μ := Measure.dirac ())
    (ξ := fun _ => Measure.dirac ()) (C := fun _ _ => exF)
    (T := fun n _ _ => exF + ((n : ℝ) + 1)⁻¹ • exV 1) (Z := fun _ _ _ => 1)
    (Eventually.of_forall fun _ => exF_mem) (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ n _ => exZ n)
    (Eventually.of_forall fun _ _ => ⟨measurable_const, measurable_const⟩) measurable_const
    (fun _ => mem_univ _) exSep
    (Eventually.of_forall fun _ => by simp only [exDBL]; exact tendsto_const_nhds)

/-- Non-vacuity of `UniformQuasiHadamardDirDiff.conditionalDeltaMethod_ae_unifLaw`, with the
same data and the one-point weight set `W_n = Unit`. -/
example : ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun n : ℕ => dBL (unifLaw
    fun _ : Unit => ((n : ℝ) + 1) • (meanOfCDF (exF + ((n : ℝ) + 1)⁻¹ • exV 1) -
      meanOfCDF exF)) ((Measure.dirac ()).map fun _ : Unit => exA 1)) atTop (𝓝 0) := by
  have e : unifLaw (fun _ : Unit => (1 : ℝ)) =
      (Measure.dirac ()).map fun _ : Unit => (1 : ℝ) := by
    rw [Measure.map_const, measure_univ, one_smul]
    simp [unifLaw]
  exact exU.conditionalDeltaMethod_ae_unifLaw (fun n => by positivity) exr
    (μ := Measure.dirac ()) (W := fun _ => Unit) (C := fun _ _ => exF)
    (T := fun n _ _ => exF + ((n : ℝ) + 1)⁻¹ • exV 1) (Z := fun _ _ _ => 1)
    (Eventually.of_forall fun _ => exF_mem) (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ n _ => exZ n) measurable_const (fun _ => mem_univ _) exSep
    (Eventually.of_forall fun _ => by simp only [e, exDBL]; exact tendsto_const_nhds)

/-- Non-vacuity of `uniformQuasiHadamardDirDiff_quasiSeqsAt_iff` (BZ18, Definition A1 (ii)),
through van der Vaart and Wellner (2023), Lemma 3.10.7 (`uniformHadamardDirDiff_of_dirDeriv`):
the square map on `ℝ` (`ι = id`) is uniformly quasi-Hadamard differentiable at `1`. -/
private theorem exSq : UniformQuasiHadamardDirDiff (fun x : ℝ => x ^ 2) univ
    (quasiSeqsAt univ 1 LinearMap.id) LinearMap.id univ (fun h => 2 * (1 + 0) * h) := by
  refine uniformQuasiHadamardDirDiff_quasiSeqsAt_iff.2
    ⟨(by fun_prop : Continuous fun h : ℝ => 2 * (1 + 0) * h).continuousOn, ?_⟩
  have hD : {x : ℝ | 1 + (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x ∈ (univ : Set ℝ)} = univ := by simp
  rw [hD]
  refine uniformHadamardDirDiff_of_dirDeriv (ψ := fun ϑ h => 2 * (1 + ϑ) * h) convex_univ
    one_pos (fun ϑ _ k τ _ _ => ?_) (fun h _ => ?_)
  · have h1 : HasDerivAt (fun s : ℝ => 1 + (ϑ + s * k)) k 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const k).const_add ϑ).const_add 1
    have := h1.pow 2
    simp only [LinearMap.id_apply, smul_eq_mul]
    convert this.hasDerivWithinAt using 1
    simp
  · exact ((show Continuous fun p : ℝ × ℝ => 2 * (1 + p.1) * p.2 by
      fun_prop).tendsto _).mono_left nhdsWithin_le_nhds

/-- Non-vacuity of `UniformQuasiHadamardDirDiff.deltaMethod_movingCenter` with a non-constant
centre: the square map at the centres `θ_n = 1 + 1/(n + 1)` (a sequence of `quasiSeqsAt univ 1`,
`exSq`), `T_n = θ_n + 1/(n + 1)`, so that `Z_n = 1` and the limit is `δ_{φ'(1)} = δ₂`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => ((n : ℝ) + 1) • ((1 + ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ • (1 : ℝ)) ^ 2 -
      (1 + ((n : ℝ) + 1)⁻¹) ^ 2)) atTop
    ((Measure.dirac ()).map fun _ : Unit => 2 * (1 + 0) * (1 : ℝ)) := by
  have hθ : (fun n : ℕ => 1 + ((n : ℝ) + 1)⁻¹) ∈ quasiSeqsAt univ (1 : ℝ) LinearMap.id :=
    ⟨fun _ => mem_univ _, fun n => ((n : ℝ) + 1)⁻¹, fun _ => rfl,
      tendsto_inv_atTop_zero.comp exr⟩
  exact exSq.deltaMethod_movingCenter hθ (fun n => by positivity) exr
    (T := fun n _ => 1 + ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ • (1 : ℝ)) (fun _ _ => mem_univ _)
    (Z := fun _ _ => 1) (fun n _ => by
      rw [LinearMap.id_apply, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (by positivity),
        one_smul])
    measurable_const (fun _ => mem_univ _) exSep exWeakConv

end Examples

end EmpiricalProcess
