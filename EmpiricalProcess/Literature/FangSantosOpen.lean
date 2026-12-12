/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosCameronMartin
import EmpiricalProcess.Literature.FangSantosIntervalRegression
import EmpiricalProcess.Literature.FangSantosQMD
import EmpiricalProcess.Weak.FiniteDimCLT

/-!
# Fang and Santos (2019): non-separable Theorem 3.1, Example 2.2, asymptotically linear (29)

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Theorem 3.1 and Corollary 3.1 (p. 388; Supplementary Appendix pp. 7–9),
Example 2.2 (cont.) (p. 385, display (16); p. 392, the bootstrap consequence of (27)), and
Section 3.4 (the path (29) and Assumption 5 (ii), p. 393).

## Main results

* **Theorem 3.1 in any Banach space.** The library's Gaussian step
  (`isLinearOn_of_map_translate_eq`) needs a separable `D`, which excludes `ℓ^∞(T)`, the space of
  Example 2.2. Here the support `D₀` of a Gaussian `G₀` concentrated on compacts is shown to be
  separable (`isSeparable_of_isCompact_subset_compl_le`), the restriction of `L` to a closed
  subspace of full measure is Gaussian (`isGaussian_comap_subtype`, by the Hahn–Banach
  theorem), and the Gaussian step is run in `D₀`
  (`isLinearOn_of_map_translate_eq_of_isSeparable`). This gives Theorem 3.1
  (`HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian_of_completeSpace`) and
  Corollary 3.1 (`HadamardDirDiff.not_standardBootstrap_of_not_isGaussian_of_completeSpace`) for
  any Banach space `D`, as in the paper.
* **Display (16).** `intervalRegression_deltaMethod`: Theorem 2.1 for the interval outcome
  regression, `r_n(ψ̂_n(b̂_n) − ψ₀(b₀)) ⇝ φ'(G₀)` with `φ'` the derivative (15)
  (`intervalRegFullDeriv`, continuous on all of `ℝ^{d_z} × ℓ^∞(B)`).
* **The bootstrap consequence of (27), corrected.**
  `intervalRegression_standardBootstrap_iff_support`: for a Gaussian `G₀` in
  `ℝ^{d_z} × ℓ^∞(B)` with support `D₀`, the standard bootstrap is consistent iff for every `v` in
  the projection `V` of `D₀` onto `ℝ^{d_z}`, `v'Z = 0` almost surely on `{b₀'Z = 0, Y_u ≠ Y_l}`
  (the exact condition). `intervalRegression_standardBootstrap_iff` is the case `V = ℝ^{d_z}`,
  where the condition reads "a.s. `b₀'Z = 0` implies `Z = 0` or `Y_u = Y_l`".
* **Assumption 5 (ii) from (29) for asymptotically linear estimators in `ℝ^k`.**
  `weakConv_pi_empProcVec` (the multivariate central limit theorem on `(𝒳ⁿ, Pⁿ)`),
  `weakConv_prod_empProc_of_asymptoticallyLinear` (the joint convergence `hjoint` of
  `weakConv_local_of_qmdPath`), and `weakConv_local_of_qmdPath_of_asymptoticallyLinear`:
  contiguity of `P_{λ/√n}ⁿ` and `√n(θ̂_n − θ_n) ⇝ N_k(0, cov_P(ψ))` under the local laws, from
  (29), asymptotic linearity and the pathwise-derivative condition `λ cov_P[ψ_j, g] = θ'_j`.
* Non-vacuity: `not_forall_map_translate_eq_max_fst` (Gaussian step in the non-separable
  `ℝ × ℓ^∞(T)`, `G₀ ∼ N(0, 1) ∘ (x ↦ (x, 0))⁻¹`), `not_standardBootstrap_intervalRegression_kink`
  and `standardBootstrap_intervalRegression_atom` (both directions of the corrected equivalence;
  the data hypotheses `hconv`, `hboot` remain, as in the library's other bootstrap examples),
  `standardBootstrap_intervalRegression_binary` (the paper's own model with a binary
  regressor and its limit law `G₀`, refuting the "only if" direction of the claim of p. 392),
  `weakConv_intervalRegression_example` (display (16) with every hypothesis discharged) and
  `weakConv_local_finMeanVec` (the sample mean in the normal location model).

## Paper findings

* The bootstrap claim of p. 392 ("consistent iff (27)", repeated in the Supplementary Appendix,
  §S.4.2, display (S.143)) is false in its "only if" direction (the "if" direction, consistency
  under (27), holds); the paper states no condition on the support of `G₀`.
  Since Theorem 3.1 concerns differentiability tangentially to the support, and the
  non-linear part of `φ'` is the seminorm `h_b ↦ ½ E[|h_b'Z|(Y_u − Y_l)1{b₀'Z = 0}]`, the exact
  condition is: for every `v` in the projection `V` of the support onto `ℝ^{d_z}`, `v'Z = 0` a.s.
  on `{b₀'Z = 0, Y_u ≠ Y_l}`. When the support projects onto all of `ℝ^{d_z}` (a sufficient,
  not necessary, condition, e.g. `G_b` non-degenerate) this is "a.s. `b₀'Z = 0` implies `Z = 0`
  or `Y_u = Y_l`", weaker than (27) (`standardBootstrap_intervalRegression_atom`). In the
  paper's own model the "only if" direction fails: `Z = (1, X)`, `X` Bernoulli(`q`),
  `Y_l = 0`, `Y_u = 1`, `p = (1, 0)`, `b̂_n = (∑ ZᵢZᵢ'/n)⁻¹ p`; then `b₀ = (1, −1)/(1 − q)`,
  `b₀'Z = 0` iff `X = 1`, and `G₀` is Gaussian on the line spanned by
  `((1, −1)/(1 − q)², h_ψ)`, `h_ψ(b) = max{b₁ + b₂, 0} − max{b₁, 0}` (since
  `ψ̂_n(b) − ψ₀(b) = (X̄_n − q) h_ψ(b)`), so `G_b'Z = 0` on `{X = 1}`; `φ'` is linear on the
  support and the standard
  bootstrap is consistent although (27) fails (as does "`Z = 0` or `Y_u = Y_l`" when
  `Y_u > Y_l` on `{X = 1}`) (`standardBootstrap_intervalRegression_binary`, `q = 1/2`).

## Literature inputs

None: no literature result enters as a hypothesis.

## Deviations

* In Example 2.2, `b̂_n ∈ B` (and `b̂*_n ∈ B` for the bootstrap draws) is assumed for every `n`
  and sample point; the paper has it with probability tending to one. The weak convergence of
  `r_n(θ̂_n − θ₀)` in `ℝ^{d_z} × ℓ^∞(B)` (p. 385, proved in the paper's Supplementary Appendix
  under moment conditions) is a hypothesis of `intervalRegression_deltaMethod` and of the
  bootstrap theorem, as in Theorem 2.1. The `σ`-algebra on `F × ℓ^∞(B)` is an instance
  argument assumed Borel (as in the library's other product examples); for second-countable `F`
  it is the product of the Borel `σ`-algebras.
* The asymptotically linear results take `r_n = √n` and `D = ℝ^k` (`EuclideanSpace ℝ (Fin k)`).

## Not formalized

* `hjoint` for estimators valued in an infinite-dimensional `D` is not treated here; it is
  derived for weakly asymptotically linear estimators in any Banach space in
  `Literature/FangSantosJointLimit.lean` (`weakConv_prod_empProc_of_forall_dual`).

## Related files

* The analytic derivative estimator (28) and Assumption 4 for it are in
  `Literature/FangSantosDerivEstimator.lean`; the critical values `c⋆` of p. 397 are in
  `Literature/FangSantosCritical.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open TopologicalSpace (IsSeparable)
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem
  mem_evalContSubmodule_linfEval_iff)
open scoped ENNReal NNReal

section Subspace

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D]

omit [NormedSpace ℝ D] [BorelSpace D] in
/-- A set that is concentrated on compacts for `L` and lies in the support of `L` is separable:
every point of `D₀` is in the closure of the `σ`-compact set `⋃ₘ Kₘ` carrying `L`. (The
separability part of Fang and Santos (2019), Supplementary Appendix, Lemma S.3.7, which is stated
there for Gaussian `G₀`; Gaussianity is not needed.) -/
theorem isSeparable_of_isCompact_subset_compl_le {L : Measure D} {D₀ : Set D}
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) : IsSeparable D₀ := by
  choose K hK _ hLK using fun m : ℕ => hcpt (1 / ((m : ℝ) + 1)) (by positivity)
  have hA : IsSeparable (⋃ m, K m) := IsSeparable.iUnion fun m => (hK m).isSeparable
  have hLA : L (⋃ m, K m)ᶜ = 0 := by
    have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_antisymm (ge_of_tendsto' ht fun m =>
      (measure_mono (compl_subset_compl.2 (subset_iUnion K m))).trans (hLK m)) bot_le
  refine hA.closure.mono fun a ha => ?_
  by_contra hna
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl a hna
  have h0 : L (ball a ρ) = 0 :=
    measure_mono_null (hball.trans (compl_subset_compl.2 subset_closure)) hLA
  exact (hsupp a ha ρ hρ).ne' h0

/-- The law on a closed subspace `S` of full measure, as a measure on the subtype: its push-forward
by the inclusion is `L`. -/
theorem map_comap_subtype_val_eq {L : Measure D} {S : Submodule ℝ D} (hS : IsClosed (S : Set D))
    (hL : L (S : Set D)ᶜ = 0) : (L.comap (Subtype.val : S → D)).map Subtype.val = L := by
  have hme : MeasurableEmbedding (Subtype.val : S → D) :=
    MeasurableEmbedding.subtype_coe hS.measurableSet
  rw [hme.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem
    ((ae_iff.2 hL : ∀ᵐ x ∂L, x ∈ (S : Set D)).mono fun x hx => ⟨⟨x, hx⟩, rfl⟩)

/-- **Restriction of a Gaussian law to a closed subspace of full measure.** If `L` is Gaussian on
`D` and `L(Sᶜ) = 0` for a closed subspace `S`, then `L`, viewed as a measure on `S`, is Gaussian:
a continuous functional on `S` extends to `D` (Hahn–Banach), and its law under `L` is Gaussian. -/
theorem isGaussian_comap_subtype {L : Measure D} [IsGaussian L] {S : Submodule ℝ D}
    (hS : IsClosed (S : Set D)) (hL : L (S : Set D)ᶜ = 0) :
    IsGaussian (L.comap (Subtype.val : S → D)) := by
  have hme : MeasurableEmbedding (Subtype.val : S → D) :=
    MeasurableEmbedding.subtype_coe hS.measurableSet
  have hmap := map_comap_subtype_val_eq hS hL
  refine ⟨fun ℓ => ?_⟩
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq S ℓ
  have hcomp : (ℓ : S → ℝ) = (g : D → ℝ) ∘ Subtype.val := funext fun x => (hg x).symm
  have h1 : (L.comap (Subtype.val : S → D)).map ℓ = L.map g := by
    rw [hcomp, ← Measure.map_map g.continuous.measurable hme.measurable]
    exact congrArg (Measure.map g) hmap
  have h2 : (L.comap (Subtype.val : S → D))[ℓ] = L[g] := by
    rw [hcomp]
    exact (integral_map hme.measurable.aemeasurable g.continuous.aestronglyMeasurable).symm.trans
      (congrArg (fun ν => ∫ x, g x ∂ν) hmap)
  have h3 : Var[ℓ; L.comap (Subtype.val : S → D)] = Var[g; L] := by
    rw [hcomp]
    exact (variance_map g.continuous.aemeasurable hme.measurable.aemeasurable).symm.trans
      (congrArg (fun ν => Var[g; ν]) hmap)
  rw [h1, h2, h3]
  exact IsGaussian.map_eq_gaussianReal g

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian step of Theorem 3.1 in a non-separable space** (Fang and Santos (2019),
p. 388; Supplementary Appendix pp. 7–9). As `isLinearOn_of_map_translate_eq`, but for any
Banach space `D` (for example `ℓ^∞(T)`), with separability required of the closed subspace
`D₀` only: `G₀ ∼ L` Gaussian on `D`, `D₀` a closed separable subspace with `L(D₀ᶜ) = 0` contained
in the support of `L`, `φ' : D → E` continuous and positively homogeneous on `D₀`. If
`φ'(G₀ + a) − φ'(a) ∼ φ'(G₀)` for every `a ∈ D₀` in the support (display (S.31)), then `φ'` is
linear on `D₀`. The proof passes to the separable Banach space `D₀`
(`isGaussian_comap_subtype`). -/
theorem isLinearOn_of_map_translate_eq_of_isSeparable [CompleteSpace D] {L : Measure D}
    [IsGaussian L] {D₀ : Submodule ℝ D} (hD₀ : IsClosed (D₀ : Set D))
    (hsep : IsSeparable (D₀ : Set D)) (hL : L (D₀ : Set D)ᶜ = 0)
    (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) {φ' : D → E}
    (hφ' : Continuous φ') (hhom : ∀ x ∈ D₀, ∀ r : ℝ, 0 < r → φ' (r • x) = r • φ' x) :
    (∀ a ∈ D₀, (∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) →
      L.map (fun h => φ' (h + a) - φ' a) = L.map φ') → IsLinearOn φ' D₀ := by
  intro hpre
  have : CompleteSpace D₀ := hD₀.completeSpace_coe
  have : TopologicalSpace.SeparableSpace D₀ := hsep.separableSpace
  have hme : MeasurableEmbedding (Subtype.val : D₀ → D) :=
    MeasurableEmbedding.subtype_coe hD₀.measurableSet
  have hmap := map_comap_subtype_val_eq hD₀ hL
  have : IsGaussian (L.comap (Subtype.val : D₀ → D)) := isGaussian_comap_subtype hD₀ hL
  have hball : ∀ (a : D₀) (ρ : ℝ),
      L.comap (Subtype.val : D₀ → D) (ball a ρ) = L (ball (a : D) ρ) := by
    intro a ρ
    rw [hme.comap_apply]
    have : (Subtype.val : D₀ → D) '' ball a ρ = (D₀ : Set D) ∩ ball (a : D) ρ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hx, hd⟩
        exact ⟨⟨x, hx⟩, hd, rfl⟩
    rw [this, inter_comm, measure_inter_conull hL]
  have hlin := isLinearOn_of_map_translate_eq (L := L.comap (Subtype.val : D₀ → D)) (D₀ := ⊤)
    (by simp) (by simp)
    (fun a _ ρ hρ => by rw [hball]; exact hsupp a a.2 ρ hρ) (φ' := fun x => φ' x)
    (hφ'.comp continuous_subtype_val) (fun x _ r hr => hhom x x.2 r hr) (fun a _ _ => ?_)
  · exact ⟨fun x hx y hy => hlin.1 ⟨x, hx⟩ trivial ⟨y, hy⟩ trivial,
      fun c x hx => hlin.2 c ⟨x, hx⟩ trivial⟩
  · have h := hpre a a.2 (hsupp a a.2)
    rw [← hmap, Measure.map_map (by fun_prop) hme.measurable,
      Measure.map_map hφ'.measurable hme.measurable] at h
    exact h

end Subspace

section Theorem31

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [CompleteSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Theorem 3.1** (Fang and Santos (2019), p. 388; proof in the Supplementary Appendix
pp. 7–9) for a Gaussian limit in **any Banach space** `D`, for example `ℓ^∞(T)`. As
`HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian`, without separability of `D`:
the support `D₀` of `G₀` is separable because `L` is concentrated on compacts in `D₀` (`hcpt`)
and `D₀` lies in the support (`hsupp`) (`isSeparable_of_isCompact_subset_compl_le`), and the
Gaussian step is carried out in `D₀` (`isLinearOn_of_map_translate_eq_of_isSeparable`). In the
library's uniform bootstrap model, the standard bootstrap is consistent iff `φ` is Hadamard
differentiable at `P` tangentially to `D₀`. Relative to the paper: `D₀` is closed (`hD₀`) and in
the support (`hsupp`), so that with `hcpt` it is the support; the domain condition `hdom` gives
the positive homogeneity used in (S.36); `φ'` is continuous on `D` (Remark 2.1). No literature
result enters as a hypothesis. -/
theorem HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian_of_completeSpace
    {φ : D → E} {Dφ : Set D} {P : D} {D₀ : Submodule ℝ D} {φ' : D → E}
    (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hdom : ∀ x ∈ D₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), P + t • x ∈ Dφ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) {L : Measure D} [IsGaussian L]
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hD₀ : IsClosed (D₀ : Set D)) (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ)) :
    HadamardDiff φ Dφ P D₀ φ' ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.standardBootstrap_iff_hadamardDiff hφ' hr hPn hPh hconv hcpt hboot
    (isLinearOn_of_map_translate_eq_of_isSeparable hD₀
      (isSeparable_of_isCompact_subset_compl_le hcpt hsupp)
      (measure_compl_eq_zero_of_isCompact_subset hcpt) hsupp hφ'
      fun x hx c hc => hφ.map_smul_of_pos hc hx (D₀.smul_mem c hx) (hdom x hx))

/-- **Corollary 3.1** (Fang and Santos (2019), p. 388) for a Gaussian `G₀` in any Banach space:
under the hypotheses of
`HadamardDirDiff.standardBootstrap_iff_hadamardDiff_of_isGaussian_of_completeSpace`, if the
limit law `L ∘ φ'⁻¹` of `r_n(φ(θ̂_n) − φ(θ₀))` is not Gaussian, the standard bootstrap is
inconsistent. -/
theorem HadamardDirDiff.not_standardBootstrap_of_not_isGaussian_of_completeSpace {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Submodule ℝ D} {φ' : D → E}
    (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hdom : ∀ x ∈ D₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), P + t • x ∈ Dφ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) {L : Measure D} [IsGaussian L]
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hD₀ : IsClosed (D₀ : Set D)) (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ))
    (hnot : ¬ IsGaussian (L.map φ')) :
    ¬ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (L.map φ')}) atTop (𝓝 0) :=
  hφ.not_standardBootstrap_of_not_isGaussian hφ' hr hPn hPh hconv hcpt hboot
    (isLinearOn_of_map_translate_eq_of_isSeparable hD₀
      (isSeparable_of_isCompact_subset_compl_le hcpt hsupp)
      (measure_compl_eq_zero_of_isCompact_subset hcpt) hsupp hφ'
      fun x hx c hc => hφ.map_smul_of_pos hc hx (D₀.smul_mem c hx) (hdom x hx)) hnot

end Theorem31

section IntervalRegression

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {P : Measure Ω} {Z : Ω → F} {Yl Yu : Ω → ℝ}

/-- The derivative (15) of Fang and Santos (2019), p. 385, of `φ(b, ψ) = ψ(b)` at
`θ₀ = (b₀, ψ₀)`, as a map on `F × ℓ^∞(B)`:
`h ↦ h_ψ(b₀) + E[h_b'Z Y_l + maxZeroDeriv(b₀'Z)(h_b'Z)(Y_u − Y_l)]`. -/
noncomputable def intervalRegFullDeriv (P : Measure Ω) (Z : Ω → F) (Yl Yu : Ω → ℝ) (B : Set F)
    (b₀ : F) (h : F × LInf B) : ℝ :=
  linfEval ℝ B b₀ h.2 + intervalRegDeriv P Z Yl Yu b₀ h.1

/-- `φ(θ₀) = ψ₀(b₀)`. -/
theorem linfEval_intervalRegCritLInf {B : Set F}
    (hB : Bornology.IsBounded B) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P) {b₀ : F}
    (hb₀ : b₀ ∈ B) :
    linfEval ℝ B b₀ (intervalRegCritLInf P Z Yl Yu B hB hw) = intervalRegCrit P Z Yl Yu b₀ := by
  rw [linfEval_apply_of_mem hb₀]
  rfl

omit [MeasurableSpace Ω] in
/-- Pointwise additivity of the integrand of (15) at a sample point where `b₀'Z = 0` and
`Y_u ≠ Y_l` force `x'Z = y'Z = 0`. -/
theorem intervalRegDerivIntegrand_add_of {b₀ x y : F} {ω : Ω}
    (hx : inner ℝ b₀ (Z ω) = 0 → Yu ω ≠ Yl ω → inner ℝ x (Z ω) = 0)
    (hy : inner ℝ b₀ (Z ω) = 0 → Yu ω ≠ Yl ω → inner ℝ y (Z ω) = 0) :
    intervalRegDerivIntegrand Z Yl Yu b₀ (x + y) ω =
      intervalRegDerivIntegrand Z Yl Yu b₀ x ω + intervalRegDerivIntegrand Z Yl Yu b₀ y ω := by
  unfold intervalRegDerivIntegrand
  simp only [inner_add_left]
  by_cases hc : inner ℝ b₀ (Z ω) = 0
  · by_cases hY : Yu ω = Yl ω
    · simp only [hY, sub_self, mul_zero, add_zero]
      ring
    · simp [hc, hx hc hY, hy hc hY, maxZeroDeriv]
  · unfold maxZeroDeriv
    simp only [hc, ite_false]
    split_ifs <;> ring

omit [MeasurableSpace Ω] in
/-- Pointwise homogeneity of the integrand of (15) at a sample point where `b₀'Z = 0` and
`Y_u ≠ Y_l` force `x'Z = 0`. -/
theorem intervalRegDerivIntegrand_smul_of {b₀ x : F} {ω : Ω} (c : ℝ)
    (hx : inner ℝ b₀ (Z ω) = 0 → Yu ω ≠ Yl ω → inner ℝ x (Z ω) = 0) :
    intervalRegDerivIntegrand Z Yl Yu b₀ (c • x) ω =
      c * intervalRegDerivIntegrand Z Yl Yu b₀ x ω := by
  unfold intervalRegDerivIntegrand
  simp only [real_inner_smul_left]
  by_cases hc : inner ℝ b₀ (Z ω) = 0
  · by_cases hY : Yu ω = Yl ω
    · simp only [hY, sub_self, mul_zero, add_zero]
      ring
    · simp [hc, hx hc hY, maxZeroDeriv]
  · unfold maxZeroDeriv
    simp only [hc, ite_false]
    split_ifs <;> ring

variable (hZ : AEStronglyMeasurable Z P) (hYl : AEStronglyMeasurable Yl P)
  (hYu : AEStronglyMeasurable Yu P) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P)
include hZ hYl hYu hw

/-- The derivative (15) is continuous on all of `F × ℓ^∞(B)`, so no continuous extension
(Remark 2.1 of Fang and Santos (2019)) is needed in Example 2.2. -/
theorem continuous_intervalRegFullDeriv (B : Set F) (b₀ : F) :
    Continuous (intervalRegFullDeriv P Z Yl Yu B b₀) :=
  ((linfEval ℝ B b₀).continuous.comp continuous_snd).add
    ((continuousOn_univ.1 (hadamardDirDiff_intervalRegCrit hZ hYl hYu hw b₀).continuousOn).comp
      continuous_fst)

variable {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Example 2.2 (cont.), display (16)** (Fang and Santos (2019), p. 385): Theorem 2.1 for the
interval outcome regression. Let `B ⊆ F` be bounded, `b₀ ∈ B`, `θ₀ = (b₀, ψ₀)` with `ψ₀` the
criterion (7) on `B`, and `θ̂_n = (b̂_n, ψ̂_n)` estimators with `b̂_n ∈ B`. If
`r_n(θ̂_n − θ₀) ⇝ G₀ = (G_b, G_ψ) ∼ L` in `F × ℓ^∞(B)` (with the Borel `σ`-algebra), `L` tight
and concentrated on a closed subset of `F × {h_ψ continuous at b₀}` (the paper's
`ℝ^{d_z} × C(B)`), then `r_n(ψ̂_n(b̂_n) − ψ₀(b₀)) − φ'(r_n(θ̂_n − θ₀)) → 0` in outer probability
and `r_n(ψ̂_n(b̂_n) − ψ₀(b₀)) ⇝ φ'(G₀)`, where `φ'(G₀)` is
`G_ψ(b₀) + E[G_b'Z(Y_l + (Y_u − Y_l)1{b₀'Z > 0})] + E[max{G_b'Z, 0}(Y_u − Y_l)1{b₀'Z = 0}]`,
the limit (16) (`maxZeroDeriv_eq_indicator`). Deviations: the weak convergence of
`r_n(θ̂_n − θ₀)` (stated in the paper under unspecified moment conditions, with a proof in its
Supplementary Appendix) is a hypothesis; `b̂_n ∈ B` is assumed for every `n` and sample point
(the paper has it with probability tending to one); any rate `r_n → ∞` and any data model are
allowed, and `F` is any real inner product space. -/
theorem intervalRegression_deltaMethod {B : Set F} [MeasurableSpace (F × LInf B)]
    [BorelSpace (F × LInf B)] (hB : Bornology.IsBounded B) {b₀ : F} (hb₀ : b₀ ∈ B)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θh : ∀ n, Ωn n → F × LInf B}
    (hθ : ∀ n ω, (θh n ω).1 ∈ B) {L : Measure (F × LInf B)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (F × LInf B), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hsupp : ∃ S : Set (F × LInf B), IsClosed S ∧
      S ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L Sᶜ = 0) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (linfEval ℝ B (θh n ω).1 (θh n ω).2 - intervalRegCrit P Z Yl Yu b₀) -
        intervalRegFullDeriv P Z Yl Yu B b₀
          (r n • (θh n ω - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (linfEval ℝ B (θh n ω).1 (θh n ω).2 -
      intervalRegCrit P Z Yl Yu b₀)) atTop (L.map (intervalRegFullDeriv P Z Yl Yu B b₀)) := by
  have hdd := hadamardDirDiff_intervalRegression hZ hYl hYu hw hB hb₀
  have h := hdd.deltaMethod (continuous_intervalRegFullDeriv hZ hYl hYu hw B b₀) hr
    (θh := θh) (fun n ω => hθ n ω) hconv hLt hsupp
  simp only [linfEval_intervalRegCritLInf hB hw hb₀] at h
  exact h

/-- **Example 2.2 (cont.), the bootstrap consequence of (27), corrected** (Fang and Santos
(2019), p. 392): for the interval outcome regression in `D = F × ℓ^∞(B)` (non-separable), with
`F` finite-dimensional, `b₀` interior to a bounded `B` and `Y_l ≤ Y_u` almost surely, let
`G₀ ∼ L` be Gaussian with support a closed subspace `D₀ ⊆ F × {h_ψ continuous at b₀}` whose
projection onto `F` is all of `F` (`hfst`). In the library's uniform bootstrap model, the
standard bootstrap `r_n(φ(θ̂*_n) − φ(θ̂_n))` is consistent for the law of `φ'(G₀)` iff almost
surely `b₀'Z = 0` implies `Z = 0` or `Y_u = Y_l`.

**Paper finding.** The paper (p. 392; (S.143)) states that the standard bootstrap is
consistent iff (27), `P(b₀'Z = 0) = 0`. The condition above is weaker than (27) in general
(`intervalRegression_example_atom`). The projection condition `hfst` is sufficient, not
necessary: Theorem 3.1 concerns the support of `G₀`, and the exact condition, for any support,
is that `v'Z = 0` a.s. on `{b₀'Z = 0, Y_u ≠ Y_l}` for every `v` in the projection of the support
onto `F` (`intervalRegression_standardBootstrap_iff_support`); the paper's own binary-regressor
model violates both (27) and the condition above while the bootstrap is consistent
(`standardBootstrap_intervalRegression_binary`). This theorem is the case in which the support
projects onto all of `F`. The bootstrap draws are required to have
`b̂*_n ∈ B` for every `n`, sample point and draw (the paper: with probability tending to one).
No literature result enters as a hypothesis. -/
theorem intervalRegression_standardBootstrap_iff [FiniteDimensional ℝ F] {B : Set F}
    [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)] (hB : Bornology.IsBounded B)
    {b₀ : F} (hb₀ : b₀ ∈ interior B) (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, Nonempty (W n)] {Pn : ∀ n, Ωn n → F × LInf B} {Ph : ∀ n, Ωn n → W n → F × LInf B}
    (hPn : ∀ n ω, (Pn n ω).1 ∈ B) (hPh : ∀ n ω w, (Ph n ω w).1 ∈ B)
    {L : Measure (F × LInf B)} [IsGaussian L]
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop L)
    {D₀ : Submodule ℝ (F × LInf B)} (hD₀ : IsClosed (D₀ : Set (F × LInf B)))
    (hD₀le : D₀ ≤ (⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀))
    (hfst : ∀ x : F, ∃ y : LInf B, (x, y) ∈ D₀)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set (F × LInf B)) ∧
      L Kᶜ ≤ ENNReal.ofReal η)
    (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (unifLaw fun w =>
      r n • (linfEval ℝ B (Ph n ω w).1 (Ph n ω w).2 - linfEval ℝ B (Pn n ω).1 (Pn n ω).2))
        (L.map (intervalRegFullDeriv P Z Yl Yu B b₀))}) atTop (𝓝 0)) ↔
    ∀ᵐ ω ∂P, inner ℝ b₀ (Z ω) = 0 → Z ω = 0 ∨ Yu ω = Yl ω := by
  set θ₀ : F × LInf B := (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)
  have hdd : HadamardDirDiff (fun θ : F × LInf B => linfEval ℝ B θ.1 θ.2) {θ | θ.1 ∈ B} θ₀
      (D₀ : Set (F × LInf B)) (intervalRegFullDeriv P Z Yl Yu B b₀) :=
    (hadamardDirDiff_intervalRegression hZ hYl hYu hw hB (interior_subset hb₀)).mono
      (SetLike.coe_subset_coe.2 hD₀le)
  have hdom : ∀ x ∈ D₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), θ₀ + t • x ∈ {θ : F × LInf B | θ.1 ∈ B} := by
    intro x _
    have hc : Tendsto (fun t : ℝ => b₀ + t • x.1) (𝓝[>] 0) (𝓝 b₀) := by
      have : Tendsto (fun t : ℝ => b₀ + t • x.1) (𝓝 0) (𝓝 (b₀ + (0 : ℝ) • x.1)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const x.1)
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (hc.eventually (isOpen_interior.mem_nhds hb₀)).mono fun t ht =>
      show b₀ + t • x.1 ∈ B from interior_subset ht
  rw [← hdd.standardBootstrap_iff_hadamardDiff_of_isGaussian_of_completeSpace
    (continuous_intervalRegFullDeriv hZ hYl hYu hw B b₀) hdom hr hPn hPh hconv hcpt hboot hD₀
    hsupp]
  constructor
  · intro hd
    have hlin := hd.isLinearOn
    refine ae_of_isLinearOn_intervalRegDeriv hZ hYl hYu hw hle ⟨fun x _ y _ => ?_,
      fun c x _ => ?_⟩
    · obtain ⟨u, hu⟩ := hfst x
      obtain ⟨v, hv⟩ := hfst y
      have := hlin.1 _ hu _ hv
      simp only [intervalRegFullDeriv, Prod.mk_add_mk, map_add] at this
      linarith
    · obtain ⟨u, hu⟩ := hfst x
      have := hlin.2 c _ hu
      simp only [intervalRegFullDeriv, Prod.smul_mk, map_smul, smul_eq_mul] at this ⊢
      linear_combination this
  · intro hcond
    have hL := isLinearOn_intervalRegDeriv hZ hYl hYu hw hcond
    refine (hadamardDirDiff_and_isLinearOn_iff D₀).1 ⟨hdd, fun x _ y _ => ?_, fun c x _ => ?_⟩
    · simp only [intervalRegFullDeriv, Prod.fst_add, Prod.snd_add, map_add,
        hL.1 x.1 trivial y.1 trivial]
      ring
    · simp only [intervalRegFullDeriv, Prod.smul_fst, Prod.smul_snd, map_smul,
        hL.2 c x.1 trivial, smul_eq_mul]
      ring

/-- **Example 2.2 (cont.), the bootstrap consequence of (27), exact form** (Fang and Santos
(2019), p. 392; Supplementary Appendix, display (S.143)): for the interval outcome regression in
`D = F × ℓ^∞(B)` (`F` any real Hilbert space), with `b₀` interior to a bounded `B` and
`Y_l ≤ Y_u` almost surely, let `G₀ ∼ L` be Gaussian with support a closed subspace
`D₀ ⊆ F × {h_ψ continuous at b₀}`. In the library's uniform bootstrap model, the standard
bootstrap `r_n(φ(θ̂*_n) − φ(θ̂_n))` is consistent for the law of `φ'(G₀)` iff for every `x` in
the support, almost surely `b₀'Z = 0` and `Y_u ≠ Y_l` imply `x_b'Z = 0`; that is, for every `v`
in the projection `V` of the support onto `F`, `v'Z = 0` a.s. on `{b₀'Z = 0, Y_u ≠ Y_l}`. The
reason: the non-linear part of `φ'` is the seminorm `h_b ↦ ½ E[|h_b'Z|(Y_u − Y_l)1{b₀'Z = 0}]`,
so `φ'` is linear on the support iff this seminorm vanishes on `V`.

**Paper finding.** The paper (p. 392, and (S.143)) states that the standard bootstrap is
consistent iff (27), `P(b₀'Z = 0) = 0`, with no condition on the support of `G₀`. The exact
condition above is weaker in two ways: atoms with `Z = 0` or `Y_u = Y_l` do not matter
(`standardBootstrap_intervalRegression_atom`), and only directions in `V` matter. In the paper's
own model this refutes the "only if" direction of the claim (the "if" direction, under (27),
holds): `Z = (1, X)`, `X` Bernoulli(`q`), `Y_l = 0`, `Y_u = 1`, `p = (1, 0)`,
`b̂_n = (∑ ZᵢZᵢ'/n)⁻¹ p`; then `b₀ = (1, −1)/(1 − q)`, `b₀'Z = 0` iff `X = 1`, and the limit
`G₀` lies on a line whose `b`-component is `span(1, −1)`, so `G_b'Z = 0` on `{X = 1}`; `φ'` is
linear on the support and the standard
bootstrap is consistent although (27) fails (and so does "`Z = 0` or `Y_u = Y_l`" when
`Y_u > Y_l` on `{X = 1}`); see `standardBootstrap_intervalRegression_binary`.
`intervalRegression_standardBootstrap_iff` is the case in which `V` is all of `F`. The
bootstrap draws are required to have `b̂*_n ∈ B` for every `n`, sample point and draw (the
paper: with probability tending to one). No literature result enters as a hypothesis. -/
theorem intervalRegression_standardBootstrap_iff_support [CompleteSpace F] {B : Set F}
    [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)] (hB : Bornology.IsBounded B)
    {b₀ : F} (hb₀ : b₀ ∈ interior B) (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, Nonempty (W n)] {Pn : ∀ n, Ωn n → F × LInf B} {Ph : ∀ n, Ωn n → W n → F × LInf B}
    (hPn : ∀ n ω, (Pn n ω).1 ∈ B) (hPh : ∀ n ω w, (Ph n ω w).1 ∈ B)
    {L : Measure (F × LInf B)} [IsGaussian L]
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop L)
    {D₀ : Submodule ℝ (F × LInf B)} (hD₀ : IsClosed (D₀ : Set (F × LInf B)))
    (hD₀le : D₀ ≤ (⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀))
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set (F × LInf B)) ∧
      L Kᶜ ≤ ENNReal.ofReal η)
    (hsupp : ∀ a ∈ D₀, ∀ ρ : ℝ, 0 < ρ → 0 < L (ball a ρ))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (unifLaw fun w =>
      r n • (linfEval ℝ B (Ph n ω w).1 (Ph n ω w).2 - linfEval ℝ B (Pn n ω).1 (Pn n ω).2))
        (L.map (intervalRegFullDeriv P Z Yl Yu B b₀))}) atTop (𝓝 0)) ↔
    ∀ x ∈ D₀, ∀ᵐ ω ∂P, inner ℝ b₀ (Z ω) = 0 → Yu ω ≠ Yl ω → inner ℝ x.1 (Z ω) = 0 := by
  set θ₀ : F × LInf B := (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)
  have hdd : HadamardDirDiff (fun θ : F × LInf B => linfEval ℝ B θ.1 θ.2) {θ | θ.1 ∈ B} θ₀
      (D₀ : Set (F × LInf B)) (intervalRegFullDeriv P Z Yl Yu B b₀) :=
    (hadamardDirDiff_intervalRegression hZ hYl hYu hw hB (interior_subset hb₀)).mono
      (SetLike.coe_subset_coe.2 hD₀le)
  have hdom : ∀ x ∈ D₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), θ₀ + t • x ∈ {θ : F × LInf B | θ.1 ∈ B} := by
    intro x _
    have hc : Tendsto (fun t : ℝ => b₀ + t • x.1) (𝓝[>] 0) (𝓝 b₀) := by
      have : Tendsto (fun t : ℝ => b₀ + t • x.1) (𝓝 0) (𝓝 (b₀ + (0 : ℝ) • x.1)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const x.1)
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (hc.eventually (isOpen_interior.mem_nhds hb₀)).mono fun t ht =>
      show b₀ + t • x.1 ∈ B from interior_subset ht
  rw [← hdd.standardBootstrap_iff_hadamardDiff_of_isGaussian_of_completeSpace
    (continuous_intervalRegFullDeriv hZ hYl hYu hw B b₀) hdom hr hPn hPh hconv hcpt hboot hD₀
    hsupp]
  have hint := integrable_intervalRegDerivIntegrand hZ hYl hYu hw b₀
  constructor
  · intro hd x hx
    have h1 := hd.isLinearOn.1 x hx (-x) (D₀.neg_mem hx)
    have hd0 : intervalRegDeriv P Z Yl Yu b₀ 0 = 0 := by
      simp [intervalRegDeriv, intervalRegDerivIntegrand, maxZeroDeriv]
    simp only [intervalRegFullDeriv, add_neg_cancel, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg,
      Prod.snd_neg, map_zero, map_neg, hd0] at h1
    have hsum : intervalRegDeriv P Z Yl Yu b₀ x.1 + intervalRegDeriv P Z Yl Yu b₀ (-x.1) = 0 := by
      linarith
    unfold intervalRegDeriv at hsum
    rw [← integral_add (hint x.1) (hint (-x.1))] at hsum
    have hpt : ∀ ω, intervalRegDerivIntegrand Z Yl Yu b₀ x.1 ω +
        intervalRegDerivIntegrand Z Yl Yu b₀ (-x.1) ω =
          (if inner ℝ b₀ (Z ω) = 0 then |inner ℝ x.1 (Z ω)| else 0) * (Yu ω - Yl ω) := by
      intro ω
      unfold intervalRegDerivIntegrand
      rw [← maxZeroDeriv_add_neg, inner_neg_left]
      ring
    simp only [hpt] at hsum
    have hnn : 0 ≤ᵐ[P] fun ω =>
        (if inner ℝ b₀ (Z ω) = 0 then |inner ℝ x.1 (Z ω)| else 0) * (Yu ω - Yl ω) := by
      filter_upwards [hle] with ω hω
      refine mul_nonneg ?_ (sub_nonneg.2 hω)
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    have hi : Integrable (fun ω =>
        (if inner ℝ b₀ (Z ω) = 0 then |inner ℝ x.1 (Z ω)| else 0) * (Yu ω - Yl ω)) P :=
      ((hint x.1).add (hint (-x.1))).congr (Eventually.of_forall hpt)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hi).1 hsum] with ω hω hc hY
    have hω' : |inner ℝ x.1 (Z ω)| * (Yu ω - Yl ω) = 0 := by simpa [hc] using hω
    rcases mul_eq_zero.1 hω' with h | h
    · exact abs_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hY
  · intro hcond
    refine (hadamardDirDiff_and_isLinearOn_iff D₀).1 ⟨hdd, fun x hx y hy => ?_, fun c x hx => ?_⟩
    · have hd : intervalRegDeriv P Z Yl Yu b₀ (x.1 + y.1) =
          intervalRegDeriv P Z Yl Yu b₀ x.1 + intervalRegDeriv P Z Yl Yu b₀ y.1 := by
        unfold intervalRegDeriv
        rw [← integral_add (hint x.1) (hint y.1)]
        exact integral_congr_ae ((hcond x hx).and (hcond y hy) |>.mono fun ω hω =>
          intervalRegDerivIntegrand_add_of hω.1 hω.2)
      simp only [intervalRegFullDeriv, Prod.fst_add, Prod.snd_add, map_add, hd]
      ring
    · have hd : intervalRegDeriv P Z Yl Yu b₀ (c • x.1) =
          c * intervalRegDeriv P Z Yl Yu b₀ x.1 := by
        unfold intervalRegDeriv
        rw [← integral_const_mul]
        exact integral_congr_ae ((hcond x hx).mono fun ω hω =>
          intervalRegDerivIntegrand_smul_of c hω)
      simp only [intervalRegFullDeriv, Prod.smul_fst, Prod.smul_snd, map_smul, hd, smul_eq_mul]
      ring

end IntervalRegression

section Examples

/-- The continuous linear map `x ↦ x • (1, 0) = (x, 0)` from `ℝ` to `ℝ × ℓ^∞(T)`. -/
noncomputable def fstLineMap (T : Type*) : ℝ →L[ℝ] ℝ × LInf T :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ((1, 0) : ℝ × LInf T)

theorem fstLineMap_apply {T : Type*} (x : ℝ) : fstLineMap T x = (x, 0) := by
  simp [fstLineMap]

theorem norm_fstLineMap_sub {T : Type*} (x c : ℝ) :
    ‖fstLineMap T x - fstLineMap T c‖ = |x - c| := by
  simp [fstLineMap_apply, Prod.norm_def]

/-- The line `ℝ (1, 0)` in `ℝ × ℓ^∞(T)`. -/
noncomputable def fstLineSubmodule (T : Type*) : Submodule ℝ (ℝ × LInf T) :=
  ℝ ∙ ((1, 0) : ℝ × LInf T)

theorem mem_fstLineSubmodule {T : Type*} {a : ℝ × LInf T} :
    a ∈ fstLineSubmodule T ↔ ∃ c : ℝ, fstLineMap T c = a := by
  simp [fstLineSubmodule, Submodule.mem_span_singleton, fstLineMap]

theorem isClosed_fstLineSubmodule (T : Type*) :
    IsClosed (fstLineSubmodule T : Set (ℝ × LInf T)) := by
  unfold fstLineSubmodule
  exact Submodule.closed_of_finiteDimensional _

/-- The line lies in `ℝ × {h_ψ continuous at b₀}`, and projects onto `ℝ`. -/
theorem fstLineSubmodule_le {B : Set ℝ} (b₀ : ℝ) :
    fstLineSubmodule B ≤ (⊤ : Submodule ℝ ℝ).prod (evalContSubmodule (linfEval ℝ B) B b₀) :=
  Submodule.span_le.2 (singleton_subset_iff.2
    (Submodule.mem_prod.2 ⟨Submodule.mem_top, zero_mem _⟩))

theorem exists_mem_fstLineSubmodule {T : Type*} (x : ℝ) :
    ∃ y : LInf T, (x, y) ∈ fstLineSubmodule T :=
  ⟨0, mem_fstLineSubmodule.2 ⟨x, fstLineMap_apply x⟩⟩

variable {T : Type*} [MeasurableSpace (ℝ × LInf T)] [BorelSpace (ℝ × LInf T)]

/-- The law `N(0, 1) ∘ (x ↦ (x, 0))⁻¹` is concentrated on compacts inside the line. -/
theorem exists_isCompact_map_fstLineMap (η : ℝ) (hη : 0 < η) :
    ∃ K, IsCompact K ∧ K ⊆ (fstLineSubmodule T : Set (ℝ × LInf T)) ∧
      ((gaussianReal 0 1).map (fstLineMap T)) Kᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hLK⟩ := exists_isCompact_measure_compl_le_ofReal (gaussianReal 0 1) η hη
  have hK' : IsCompact (fstLineMap T '' K) := hK.image (fstLineMap T).continuous
  refine ⟨fstLineMap T '' K, hK', ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact mem_fstLineSubmodule.2 ⟨x, rfl⟩
  · rw [Measure.map_apply (fstLineMap T).continuous.measurable hK'.isClosed.measurableSet.compl]
    refine (measure_mono ?_).trans hLK
    intro x hx hxK
    exact hx ⟨x, hxK, rfl⟩

/-- Every point of the line is in the support of `N(0, 1) ∘ (x ↦ (x, 0))⁻¹`. -/
theorem map_fstLineMap_ball_pos {a : ℝ × LInf T} (ha : a ∈ fstLineSubmodule T) {ρ : ℝ}
    (hρ : 0 < ρ) : 0 < ((gaussianReal 0 1).map (fstLineMap T)) (ball a ρ) := by
  obtain ⟨c, rfl⟩ := mem_fstLineSubmodule.1 ha
  rw [Measure.map_apply (fstLineMap T).continuous.measurable measurableSet_ball]
  refine (gaussianReal_ball_pos c hρ).trans_le (measure_mono fun x hx => ?_)
  rw [mem_ball, Real.dist_eq] at hx
  rw [mem_preimage, mem_ball, dist_eq_norm, norm_fstLineMap_sub]
  exact hx

/-- **Non-vacuity of `isLinearOn_of_map_translate_eq_of_isSeparable`** in a non-separable space:
on `D = ℝ × ℓ^∞(T)` (non-separable for infinite `T`), with `G₀ ∼ N(0, 1) ∘ (x ↦ (x, 0))⁻¹`
(Gaussian, support the line `D₀ = ℝ (1, 0)`), every hypothesis is discharged (separability of
`D₀` by `isSeparable_of_isCompact_subset_compl_le`), and for the non-linear, continuous,
positively homogeneous `φ'(h) = max{h₁, 0}` the theorem shows that (S.31) fails at some `a`. -/
theorem not_forall_map_translate_eq_max_fst :
    ¬ ∀ a ∈ fstLineSubmodule T,
      (∀ ρ : ℝ, 0 < ρ → 0 < ((gaussianReal 0 1).map (fstLineMap T)) (ball a ρ)) →
      ((gaussianReal 0 1).map (fstLineMap T)).map
          (fun h : ℝ × LInf T => max (h + a).1 0 - max a.1 0) =
        ((gaussianReal 0 1).map (fstLineMap T)).map fun h => max h.1 0 := by
  intro h
  have hcpt := exists_isCompact_map_fstLineMap (T := T)
  have hlin := isLinearOn_of_map_translate_eq_of_isSeparable
    (L := (gaussianReal 0 1).map (fstLineMap T)) (isClosed_fstLineSubmodule T)
    (isSeparable_of_isCompact_subset_compl_le hcpt fun a ha ρ hρ => map_fstLineMap_ball_pos ha hρ)
    (measure_compl_eq_zero_of_isCompact_subset hcpt)
    (fun a ha ρ hρ => map_fstLineMap_ball_pos ha hρ) (φ' := fun h : ℝ × LInf T => max h.1 0)
    (continuous_fst.max continuous_const)
    (fun x _ r hr => by
      simp only [Prod.smul_fst, smul_eq_mul]
      rw [mul_max_of_nonneg _ _ hr.le, mul_zero]) h
  have := hlin.2 (-1) (fstLineMap T 1) (mem_fstLineSubmodule.2 ⟨1, rfl⟩)
  simp [fstLineMap_apply] at this

variable {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
  [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} {W : ℕ → Type*} [∀ n, Fintype (W n)]
  [∀ n, Nonempty (W n)]

/-- **Non-vacuity of `intervalRegression_standardBootstrap_iff`, inconsistent case**: the
one-point design `Z = 1`, `Y_l = 0`, `Y_u = 1`, `b₀ = 0`, `B = [−1, 1]` (so `b₀'Z = 0` with
`Z ≠ 0` and `Y_u ≠ Y_l`), with `G₀ ∼ N(0, 1) ∘ (x ↦ (x, 0))⁻¹` in the non-separable
`ℝ × ℓ^∞([−1, 1])`. Every hypothesis on the model, on `L` and on `D₀` is discharged; the data
hypotheses `hconv`, `hboot`, `hPn`, `hPh` remain (as in `not_standardBootstrap_max_zero`).
Conclusion: the standard bootstrap is inconsistent. -/
theorem not_standardBootstrap_intervalRegression_kink
    [MeasurableSpace (ℝ × LInf (Icc (-1 : ℝ) 1))] [BorelSpace (ℝ × LInf (Icc (-1 : ℝ) 1))]
    (hr : Tendsto r atTop atTop) {Pn : ∀ n, Ωn n → ℝ × LInf (Icc (-1 : ℝ) 1)}
    {Ph : ∀ n, Ωn n → W n → ℝ × LInf (Icc (-1 : ℝ) 1)}
    (hPn : ∀ n ω, (Pn n ω).1 ∈ Icc (-1 : ℝ) 1) (hPh : ∀ n ω w, (Ph n ω w).1 ∈ Icc (-1 : ℝ) 1)
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - ((0 : ℝ),
      intervalRegCritLInf (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
        (Icc (-1) 1) (Metric.isBounded_Icc _ _) (integrable_const _)))) atTop
      ((gaussianReal 0 1).map (fstLineMap (Icc (-1 : ℝ) 1))))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω))
        ((gaussianReal 0 1).map (fstLineMap (Icc (-1 : ℝ) 1)))}) atTop (𝓝 0)) :
    ¬ ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (unifLaw fun w =>
      r n • (linfEval ℝ (Icc (-1 : ℝ) 1) (Ph n ω w).1 (Ph n ω w).2 -
        linfEval ℝ (Icc (-1 : ℝ) 1) (Pn n ω).1 (Pn n ω).2))
        (((gaussianReal 0 1).map (fstLineMap (Icc (-1 : ℝ) 1))).map
          (intervalRegFullDeriv (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) (fun _ => 0)
            (fun _ => 1) (Icc (-1) 1) 0))}) atTop (𝓝 0) := by
  rw [intervalRegression_standardBootstrap_iff aestronglyMeasurable_const
    aestronglyMeasurable_const aestronglyMeasurable_const (integrable_const _)
    (Metric.isBounded_Icc _ _) (by rw [interior_Icc]; constructor <;> norm_num)
    (Eventually.of_forall fun _ => zero_le_one) hr hPn hPh hconv
    (isClosed_fstLineSubmodule _) (fstLineSubmodule_le 0) exists_mem_fstLineSubmodule
    exists_isCompact_map_fstLineMap (fun a ha ρ hρ => map_fstLineMap_ball_pos ha hρ) hboot]
  simp

/-- **Non-vacuity of `intervalRegression_standardBootstrap_iff`, consistent case** (the witness
for the correction of (27)): `Z` equal to `0` or `1` with probability `1/2` each, `b₀ = 1`,
`Y_l = 0 < 1 = Y_u`, `B = [−2, 2]`. Here `P(b₀'Z = 0) = 1/2 > 0`, so the paper's condition (27)
fails (`intervalRegression_example_atom`), yet the theorem gives consistency of the standard
bootstrap, since `Z = 0` on `{b₀'Z = 0}`. As in the inconsistent case, only the data hypotheses
remain. -/
theorem standardBootstrap_intervalRegression_atom
    [MeasurableSpace (ℝ × LInf (Icc (-2 : ℝ) 2))] [BorelSpace (ℝ × LInf (Icc (-2 : ℝ) 2))]
    (hr : Tendsto r atTop atTop) {Pn : ∀ n, Ωn n → ℝ × LInf (Icc (-2 : ℝ) 2)}
    {Ph : ∀ n, Ωn n → W n → ℝ × LInf (Icc (-2 : ℝ) 2)}
    (hPn : ∀ n ω, (Pn n ω).1 ∈ Icc (-2 : ℝ) 2) (hPh : ∀ n ω w, (Ph n ω w).1 ∈ Icc (-2 : ℝ) 2)
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - ((1 : ℝ),
      intervalRegCritLInf ((2 : ℝ≥0)⁻¹ • Measure.count) (fun ω : Fin 2 => ((ω : ℕ) : ℝ))
        (fun _ => 0) (fun _ => 1) (Icc (-2) 2) (Metric.isBounded_Icc _ _)
        Integrable.of_finite))) atTop ((gaussianReal 0 1).map (fstLineMap (Icc (-2 : ℝ) 2))))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω))
        ((gaussianReal 0 1).map (fstLineMap (Icc (-2 : ℝ) 2)))}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (unifLaw fun w =>
      r n • (linfEval ℝ (Icc (-2 : ℝ) 2) (Ph n ω w).1 (Ph n ω w).2 -
        linfEval ℝ (Icc (-2 : ℝ) 2) (Pn n ω).1 (Pn n ω).2))
        (((gaussianReal 0 1).map (fstLineMap (Icc (-2 : ℝ) 2))).map
          (intervalRegFullDeriv ((2 : ℝ≥0)⁻¹ • Measure.count) (fun ω : Fin 2 => ((ω : ℕ) : ℝ))
            (fun _ => 0) (fun _ => 1) (Icc (-2) 2) 1))}) atTop (𝓝 0) :=
  (intervalRegression_standardBootstrap_iff (Measurable.of_discrete).aestronglyMeasurable
    aestronglyMeasurable_const aestronglyMeasurable_const Integrable.of_finite
    (Metric.isBounded_Icc _ _) (by rw [interior_Icc]; constructor <;> norm_num)
    (Eventually.of_forall fun _ => zero_le_one) hr hPn hPh hconv
    (isClosed_fstLineSubmodule _) (fstLineSubmodule_le 1) exists_mem_fstLineSubmodule
    exists_isCompact_map_fstLineMap (fun a ha ρ hρ => map_fstLineMap_ball_pos ha hρ) hboot).2
    (Eventually.of_forall fun ω h => Or.inl (by simpa using h))

/-- A fixed measurable map converges weakly to its own law (constant sequence). -/
theorem weakConv_const_map {Ω' D : Type*} [MeasurableSpace Ω'] [TopologicalSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : Ω' → D} (hX : Measurable X) :
    WeakConv (fun _ : ℕ => ν) (fun _ => X) atTop (ν.map X) := by
  intro f
  refine tendsto_const_nhds.congr fun n => ?_
  rw [outerExp_eq_integral (isBoundedMap_comp f X) (f.continuous.measurable.comp hX),
    integral_map hX.aemeasurable f.continuous.aestronglyMeasurable]

/-- **Non-vacuity of `intervalRegression_deltaMethod`** (display (16)): the one-point design
`Z = 1`, `Y_l = 0`, `Y_u = 1`, `b₀ = 0`, `B = [−1, 1]`, with data `x ∼ N(0, 1)` for every `n`,
`r_n = n + 1` and `θ̂_n = θ₀ + r_n⁻¹ (c(x), 0)`, `c(x) = max{−1, min{x, 1}}`. Every hypothesis
is discharged, and `r_n(φ(θ̂_n) − φ(θ₀))` converges weakly to the law of `φ'(c(x), 0)`, here
`max{c(x), 0}` (a non-degenerate law with an atom at `0`). -/
theorem weakConv_intervalRegression_example
    [MeasurableSpace (ℝ × LInf (Icc (-1 : ℝ) 1))] [BorelSpace (ℝ × LInf (Icc (-1 : ℝ) 1))] :
    let θ₀ : ℝ × LInf (Icc (-1 : ℝ) 1) := ((0 : ℝ), intervalRegCritLInf (Measure.dirac ())
      (fun _ : Unit => (1 : ℝ)) (fun _ => 0) (fun _ => 1) (Icc (-1) 1)
      (Metric.isBounded_Icc _ _) (integrable_const _))
    let X : ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun x => fstLineMap _ (max (-1) (min x 1))
    let θh : ℕ → ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun n x => θ₀ + ((n : ℝ) + 1)⁻¹ • X x
    WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) • (linfEval ℝ (Icc (-1 : ℝ) 1) (θh n x).1 (θh n x).2 -
        intervalRegCrit (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
          0)) atTop
      (((gaussianReal 0 1).map X).map
        (intervalRegFullDeriv (Measure.dirac ()) (fun _ : Unit => (1 : ℝ)) (fun _ => 0)
          (fun _ => 1) (Icc (-1) 1) 0)) := by
  intro θ₀ X θh
  have hXc : Continuous X :=
    (fstLineMap _).continuous.comp (continuous_const.max (continuous_id.min continuous_const))
  have hclamp : ∀ x : ℝ, max (-1) (min x 1) ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hXK : ∀ x, X x ∈ fstLineMap (Icc (-1 : ℝ) 1) '' Icc (-1) 1 := fun x =>
    ⟨_, hclamp x, rfl⟩
  have hXS : ∀ x, X x ∈ (fstLineSubmodule (Icc (-1 : ℝ) 1) : Set _) := fun x =>
    mem_fstLineSubmodule.2 ⟨_, rfl⟩
  have hconv : WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) • ((θ₀ + ((n : ℝ) + 1)⁻¹ • X x) - θ₀)) atTop
      ((gaussianReal 0 1).map X) := by
    have : (fun (n : ℕ) (x : ℝ) => ((n : ℝ) + 1) • ((θ₀ + ((n : ℝ) + 1)⁻¹ • X x) - θ₀)) =
        fun _ => X := by
      funext n x
      rw [add_sub_cancel_left, smul_inv_smul₀ (by positivity)]
    rw [this]
    exact weakConv_const_map hXc.measurable
  have hK : IsCompact (fstLineMap (Icc (-1 : ℝ) 1) '' Icc (-1) 1) :=
    isCompact_Icc.image (fstLineMap _).continuous
  have h := intervalRegression_deltaMethod (P := Measure.dirac ()) (Z := fun _ : Unit => (1 : ℝ))
    (Yl := fun _ => 0) (Yu := fun _ => 1) aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (integrable_const _) (Metric.isBounded_Icc _ _)
    (b₀ := 0) (by norm_num) (r := fun n : ℕ => (n : ℝ) + 1)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (θh := θh) (fun n x => ?_) hconv
    (fun ε _ => ⟨_, hK, ?_⟩)
    ⟨_, isClosed_fstLineSubmodule _, SetLike.coe_subset_coe.2 (fstLineSubmodule_le 0), ?_⟩
  · exact h.2
  · have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg' (α := ℝ)])
    have h0 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨h1, h2⟩ := hclamp x
    simp only [θh, θ₀, X, Prod.fst_add, Prod.smul_fst, fstLineMap_apply, smul_eq_mul, zero_add]
    constructor <;> nlinarith
  · rw [Measure.map_apply hXc.measurable hK.isClosed.measurableSet,
      preimage_eq_univ_iff.2 (range_subset_iff.2 hXK), measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · rw [Measure.map_apply hXc.measurable (isClosed_fstLineSubmodule _).measurableSet.compl,
      preimage_compl, preimage_eq_univ_iff.2 (range_subset_iff.2 hXS), compl_univ, measure_empty]

end Examples

section LineLaw

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]

open ContinuousLinearMap (toSpanSingleton toSpanSingleton_apply)

/-- `N(0, 1) ∘ (x ↦ x • v)⁻¹` (`toSpanSingleton ℝ v`) is concentrated on compacts inside the
line `ℝ v`. -/
theorem exists_isCompact_map_toSpanSingleton (v : D) (η : ℝ) (hη : 0 < η) :
    ∃ K, IsCompact K ∧ K ⊆ ((ℝ ∙ v : Submodule ℝ D) : Set D) ∧
      ((gaussianReal 0 1).map (toSpanSingleton ℝ v)) Kᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hLK⟩ := exists_isCompact_measure_compl_le_ofReal (gaussianReal 0 1) η hη
  have hK' : IsCompact (toSpanSingleton ℝ v '' K) := hK.image (toSpanSingleton ℝ v).continuous
  refine ⟨toSpanSingleton ℝ v '' K, hK', ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨x, (toSpanSingleton_apply ℝ v x).symm⟩
  · rw [Measure.map_apply (toSpanSingleton ℝ v).continuous.measurable
      hK'.isClosed.measurableSet.compl]
    refine (measure_mono ?_).trans hLK
    intro x hx hxK
    exact hx ⟨x, hxK, rfl⟩

/-- For `v ≠ 0`, every point of `ℝ v` is in the support of `N(0, 1) ∘ (x ↦ x • v)⁻¹`. -/
theorem map_toSpanSingleton_ball_pos {v : D} (hv : v ≠ 0) {a : D}
    (ha : a ∈ (ℝ ∙ v : Submodule ℝ D)) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ((gaussianReal 0 1).map (toSpanSingleton ℝ v)) (ball a ρ) := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [Measure.map_apply (toSpanSingleton ℝ v).continuous.measurable measurableSet_ball]
  refine (gaussianReal_ball_pos c (div_pos hρ hnv)).trans_le (measure_mono fun x hx => ?_)
  rw [mem_ball, Real.dist_eq, lt_div_iff₀ hnv] at hx
  rw [mem_preimage, mem_ball, dist_eq_norm, toSpanSingleton_apply, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  exact hx

omit [MeasurableSpace D] [BorelSpace D] in
theorem isClosed_span_singleton (v : D) : IsClosed ((ℝ ∙ v : Submodule ℝ D) : Set D) :=
  Submodule.closed_of_finiteDimensional _

end LineLaw

section BinaryExample

open ContinuousLinearMap (toSpanSingleton)

/-- The direction `h_ψ(b)/2 = (max{b₁ + b₂, 0} − max{b₁, 0})/2` of `G_ψ` in the binary-regressor
model (`Z = (1, X)`, `Y_l = 0`, `Y_u = 1`, `X` Bernoulli(`1/2`)): there
`ψ̂_n(b) − ψ₀(b) = (X̄_n − 1/2) h_ψ(b)`, as an element of `ℓ^∞(B)`, `B` the closed ball of
radius `4`. -/
noncomputable def binaryCritDir : LInf (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) :=
  ⟨fun b => (max ((b : EuclideanSpace ℝ (Fin 2)) 0 + (b : EuclideanSpace ℝ (Fin 2)) 1) 0 -
      max ((b : EuclideanSpace ℝ (Fin 2)) 0) 0) / 2, by
    refine memℓp_infty_iff.2 ⟨2, ?_⟩
    rintro _ ⟨b, rfl⟩
    have hb : ‖(b : EuclideanSpace ℝ (Fin 2))‖ ≤ 4 := mem_closedBall_zero_iff.1 b.2
    have h1 := PiLp.norm_apply_le (b : EuclideanSpace ℝ (Fin 2)) 1
    have h2 := abs_max_sub_max_le_abs ((b : EuclideanSpace ℝ (Fin 2)) 0 +
      (b : EuclideanSpace ℝ (Fin 2)) 1) ((b : EuclideanSpace ℝ (Fin 2)) 0) 0
    rw [add_sub_cancel_left] at h2
    beta_reduce
    rw [Real.norm_eq_abs] at h1 ⊢
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith⟩

theorem binaryCritDir_mem_evalCont :
    binaryCritDir ∈ evalContSubmodule (linfEval ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4))
      (closedBall 0 4) !₂[2, -2] := by
  have hmem : (!₂[2, -2] : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 4 := by
    refine mem_closedBall.2 (le_of_lt ?_)
    rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  rw [mem_evalContSubmodule_linfEval_iff hmem]
  have hc : Continuous fun b : EuclideanSpace ℝ (Fin 2) => (max (b 0 + b 1) 0 - max (b 0) 0) / 2 :=
    by fun_prop
  exact (hc.comp continuous_subtype_val).continuousAt

variable {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
  [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} {W : ℕ → Type*} [∀ n, Fintype (W n)]
  [∀ n, Nonempty (W n)]

/-- **Witness refuting the "only if" direction of the bootstrap claim of p. 392 (and (S.143))**
in the paper's own model: `Z = (1, X)` with `X` uniform on `{0, 1}` (Bernoulli(`1/2`)),
`Y_l = 0 < 1 = Y_u`, `b₀ = (E[ZZ'])⁻¹(1, 0) = (2, −2)`, `B` the closed ball of radius `4`
(compact, as in the paper, with `b₀` interior). For `b̂_n = (∑ ZᵢZᵢ'/n)⁻¹(1, 0)` and the
criterion estimator `ψ̂_n`, `√n(θ̂_n − θ₀) = √n(X̄_n − 1/2)(4(1, −1), h_ψ) + o_P(1)`, so the
limit `G₀` is `N(0, 1)` along `v = (2(1, −1), h_ψ/2)` (`binaryCritDir`), the law `L` used here:
its support is the line `ℝ v`. Then `P(b₀'Z = 0) = P(X = 1) = 1/2 > 0`, so (27) fails, and the
condition "`Z = 0` or `Y_u = Y_l` on `{b₀'Z = 0}`" fails too; yet the standard bootstrap is
consistent (`intervalRegression_standardBootstrap_iff_support`), since `G_b'Z = 0` on
`{X = 1}`. The "if" direction of the paper's claim (consistency under (27)) holds.

The data hypotheses `hconv`, `hboot`, `hPn`, `hPh` remain, as in the other bootstrap examples;
they are jointly satisfiable, for example by estimators and bootstrap draws truncated to `B`.
`hPn`, `hPh` are the library-wide deviation "`b̂_n ∈ B` always" (the paper: with probability
tending to one), so the paper's untruncated `b̂_n = (1, −1)/(1 − X̄_n)` must be truncated. -/
theorem standardBootstrap_intervalRegression_binary
    [MeasurableSpace (EuclideanSpace ℝ (Fin 2) ×
      LInf (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4))]
    [BorelSpace (EuclideanSpace ℝ (Fin 2) × LInf (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4))]
    (hr : Tendsto r atTop atTop)
    {Pn : ∀ n, Ωn n →
      EuclideanSpace ℝ (Fin 2) × LInf (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)}
    {Ph : ∀ n, Ωn n → W n →
      EuclideanSpace ℝ (Fin 2) × LInf (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)}
    (hPn : ∀ n ω, (Pn n ω).1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
    (hPh : ∀ n ω w, (Ph n ω w).1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4)
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - (!₂[2, -2],
      intervalRegCritLInf ((2 : ℝ≥0)⁻¹ • Measure.count) (fun ω : Fin 2 => !₂[1, ((ω : ℕ) : ℝ)])
        (fun _ => 0) (fun _ => 1) (closedBall 0 4) isBounded_closedBall Integrable.of_finite)))
      atTop ((gaussianReal 0 1).map (toSpanSingleton ℝ (!₂[2, -2], binaryCritDir))))
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL (unifLaw fun w => r n • (Ph n ω w - Pn n ω))
        ((gaussianReal 0 1).map (toSpanSingleton ℝ (!₂[2, -2], binaryCritDir)))})
      atTop (𝓝 0)) :
    0 < ((2 : ℝ≥0)⁻¹ • Measure.count : Measure (Fin 2))
        {ω : Fin 2 | inner ℝ (!₂[2, -2] : EuclideanSpace ℝ (Fin 2)) !₂[1, ((ω : ℕ) : ℝ)] = 0} ∧
    ¬ (∀ᵐ (ω : Fin 2) ∂((2 : ℝ≥0)⁻¹ • Measure.count : Measure (Fin 2)),
        inner ℝ (!₂[2, -2] : EuclideanSpace ℝ (Fin 2)) !₂[1, ((ω : ℕ) : ℝ)] = 0 →
          (!₂[1, ((ω : ℕ) : ℝ)] : EuclideanSpace ℝ (Fin 2)) = 0 ∨ (1 : ℝ) = 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < dBL (unifLaw fun w =>
      r n • (linfEval ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) (Ph n ω w).1 (Ph n ω w).2 -
        linfEval ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) (Pn n ω).1 (Pn n ω).2))
        (((gaussianReal 0 1).map (toSpanSingleton ℝ (!₂[2, -2], binaryCritDir))).map
          (intervalRegFullDeriv ((2 : ℝ≥0)⁻¹ • Measure.count)
            (fun ω : Fin 2 => !₂[1, ((ω : ℕ) : ℝ)]) (fun _ => 0) (fun _ => 1) (closedBall 0 4)
            !₂[2, -2]))}) atTop (𝓝 0) := by
  set v : EuclideanSpace ℝ (Fin 2) × LInf (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) :=
    (!₂[2, -2], binaryCritDir) with hvdef
  have hv : v ≠ 0 := by
    intro h
    have := congrArg (fun p => p.1 0) h
    simp [hvdef] at this
  have hone : (1 : Fin 2) ∈ {ω : Fin 2 |
      inner ℝ (!₂[2, -2] : EuclideanSpace ℝ (Fin 2)) !₂[1, ((ω : ℕ) : ℝ)] = 0} := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hpos : ∀ s : Set (Fin 2), (1 : Fin 2) ∈ s →
      0 < ((2 : ℝ≥0)⁻¹ • Measure.count : Measure (Fin 2)) s := fun s hs =>
    lt_of_lt_of_le (by simp [Measure.smul_apply]) (measure_mono (singleton_subset_iff.2 hs))
  refine ⟨hpos _ hone, fun h => ?_, ?_⟩
  · rw [ae_iff] at h
    refine (hpos _ ?_).ne' h
    simp only [mem_ofPred_eq, not_imp, not_or]
    refine ⟨by simpa using hone, fun h0 => ?_, by norm_num⟩
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h0
    simp at this
  · have hb₀ : (!₂[2, -2] : EuclideanSpace ℝ (Fin 2)) ∈
        interior (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) := by
      rw [interior_closedBall _ (by norm_num), mem_ball, dist_zero_right,
        EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
      simp [Fin.sum_univ_two]
      norm_num
    refine (intervalRegression_standardBootstrap_iff_support
      (Measurable.of_discrete).aestronglyMeasurable aestronglyMeasurable_const
      aestronglyMeasurable_const Integrable.of_finite isBounded_closedBall hb₀
      (Eventually.of_forall fun _ => zero_le_one) hr hPn hPh hconv (isClosed_span_singleton v)
      (Submodule.span_le.2 (singleton_subset_iff.2
        (Submodule.mem_prod.2 ⟨Submodule.mem_top, binaryCritDir_mem_evalCont⟩)))
      (exists_isCompact_map_toSpanSingleton v)
      (fun a ha ρ hρ => map_toSpanSingleton_ball_pos hv ha hρ) hboot).2
      fun x hx => Eventually.of_forall fun ω hb _ => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    fin_cases ω
    · simp [PiLp.inner_apply, Fin.sum_univ_two] at hb
    · simp [hvdef, PiLp.inner_apply, Fin.sum_univ_two]

end BinaryExample

section AsymptoticallyLinear

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- The covariance matrix `(cov_P[f_j, f_l])_{j, l}` of a finite family of real functions. -/
noncomputable def covMatrixOf (P : Measure 𝒳) {ι : Type*} (f : ι → 𝒳 → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j l => cov[f j, f l; P]

/-- The covariance matrix of `(f_j(X₀))_j` on the canonical sample space is that under `P`. -/
theorem empiricalCovMatrix_canonSample {k : ℕ} {f : Fin k → 𝒳 → ℝ}
    (hf : ∀ j, Measurable (f j)) :
    empiricalCovMatrix (canonLaw P) canonSample f = covMatrixOf P f := by
  ext j l
  simp only [empiricalCovMatrix, covMatrixOf, Matrix.of_apply]
  have := covariance_map (μ := canonLaw P) (Z := canonSample 0) (hf j).aestronglyMeasurable
    (hf l).aestronglyMeasurable (measurable_canonSample 0).aemeasurable
  rw [map_canonSample] at this
  exact this.symm

/-- The covariance matrix of square-integrable functions is positive semidefinite. -/
theorem posSemidef_covMatrixOf {k : ℕ} {f : Fin k → 𝒳 → ℝ} (hf : ∀ j, Measurable (f j))
    (h2 : ∀ j, MemLp (f j) 2 P) : (covMatrixOf P f).PosSemidef := by
  rw [← empiricalCovMatrix_canonSample hf]
  exact posSemidef_empiricalCovMatrix fun j => memLp_comp_canonSample_zero (h2 j)

/-- **The multivariate central limit theorem on `(𝒳ⁿ, Pⁿ)`**: for measurable `f_j ∈ L₂(P)`,
`(𝔾ₙ f_j)_{j < k} ⇝ N_k(0, (cov_P[f_j, f_l]))` (`weakConv_empiricalVec` on `(𝒳^∞, P^∞)`,
transferred to `𝒳ⁿ` by `weakConv_canonLaw_seqTake_iff`). -/
theorem weakConv_pi_empProcVec {k : ℕ} {f : Fin k → 𝒳 → ℝ} (hf : ∀ j, Measurable (f j))
    (h2 : ∀ j, MemLp (f j) 2 P) :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun _ y => WithLp.toLp 2 fun j => empProc P (f j) y) atTop
      (multivariateGaussian 0 (covMatrixOf P f)) := by
  have hw := weakConv_empiricalVec (μ := canonLaw P) (X := canonSample) (f := f)
    measurable_canonSample hf (fun j => memLp_comp_canonSample_zero (h2 j))
    (iIndepFun_canonSample P) (identDistrib_canonSample P)
  rw [empiricalCovMatrix_canonSample hf] at hw
  refine (weakConv_canonLaw_seqTake_iff P
    (X := fun _ y => WithLp.toLp 2 fun j => empProc P (f j) y)).1 ?_
  have heq : ∀ (n : ℕ) (ω : ℕ → 𝒳), (WithLp.toLp 2 fun j => empProc P (f j) (seqTake n ω)) =
      empiricalVec (canonLaw P) canonSample f n ω := by
    intro n ω
    simp only [empiricalVec]
    congr 1
    funext j
    have hint : (canonLaw P)[f j ∘ canonSample 0] = ∫ y, f j y ∂P := by
      have := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
        (hf j).aestronglyMeasurable
      rw [map_canonSample] at this
      exact this.symm
    rw [hint, empProc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [seqTake, canonSample]
    rw [Fin.sum_univ_eq_sum_range (fun i => f j (ω i)) n]
  simp only [heq]
  exact hw

/-- The continuous linear map `v ↦ ((v_j)_{j < k}, v_k)` from `ℝ^{k+1}` to `ℝ^k × ℝ`. -/
noncomputable def splitLastCLM (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.toLp 2 fun j => v (Fin.castSucc j), v (Fin.last k))
      map_add' := fun v w => by ext <;> simp
      map_smul' := fun c v => by ext <;> simp }

theorem splitLastCLM_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 1))) :
    splitLastCLM k v = (WithLp.toLp 2 fun j => v (Fin.castSucc j), v (Fin.last k)) := rfl

/-- **The joint central limit theorem `hjoint` for an asymptotically linear estimator in
`ℝ^k`**: if `r_n(θ̂_n − θ₀) = (𝔾ₙ ψ_j)_{j < k} + o_{P*}(1)` under `Pⁿ` with measurable
`ψ_j ∈ L₂(P)`, and `g ∈ L₂(P)` is measurable, then `(r_n(θ̂_n − θ₀), 𝔾ₙ g) ⇝ (G₀, Z)`, the
centred Gaussian vector with covariance that of `(ψ, g)` under `P` (written as the image of
`N_{k+1}(0, cov_P(ψ₀, …, ψ_{k−1}, g))` under `splitLastCLM`). This is the hypothesis `hjoint`
of `weakConv_local_of_qmdPath` (Fang and Santos (2019), Section 3.4) for such estimators. The
proof is the multivariate central limit theorem (`weakConv_pi_empProcVec`) and Slutsky's lemma
(`WeakConv.of_distTendstoOuterProb`). -/
theorem weakConv_prod_empProc_of_asymptoticallyLinear {k : ℕ} {ψ : Fin k → 𝒳 → ℝ}
    {g : 𝒳 → ℝ} (hψ : ∀ j, Measurable (ψ j)) (hψ2 : ∀ j, MemLp (ψ j) 2 P) (hgm : Measurable g)
    (hg2 : MemLp g 2 P) {r : ℕ → ℝ} {θ₀ : EuclideanSpace ℝ (Fin k)}
    {θh : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin k)}
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y | ε <
      ‖r n • (θh n y - θ₀) - WithLp.toLp 2 fun j => empProc P (ψ j) y‖}) atTop (𝓝 0)) :
    WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n y => (r n • (θh n y - θ₀), empProc P g y)) atTop
      ((multivariateGaussian 0 (covMatrixOf P (Fin.snoc ψ g))).map (splitLastCLM k)) := by
  have hf : ∀ i, Measurable ((Fin.snoc ψ g : Fin (k + 1) → 𝒳 → ℝ) i) := fun i =>
    Fin.lastCases (by simpa using hgm) (fun j => by simpa using hψ j) i
  have hf2 : ∀ i, MemLp ((Fin.snoc ψ g : Fin (k + 1) → 𝒳 → ℝ) i) 2 P := fun i =>
    Fin.lastCases (by simpa using hg2) (fun j => by simpa using hψ2 j) i
  have hw := (weakConv_pi_empProcVec hf hf2).map (splitLastCLM k).continuous
  refine hw.of_distTendstoOuterProb fun ε hε => (hlin ε hε).congr fun n => ?_
  congr 1
  ext y
  simp only [mem_ofPred_eq, splitLastCLM_apply, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, norm_sub_rev]

/-- **Contiguity and Assumption 5 (ii) of Fang and Santos (2019) along the path (29), for an
asymptotically linear estimator in `ℝ^k`** (Section 3.4, p. 393; Supplementary Appendix,
p. 10). Let `t ↦ Pₜ` be differentiable in quadratic mean at `0` with measurable score `g`
(square integrable by (29), `DifferentiableInQuadraticMeanPath.memLp_two`) and `P₀ = P`; let
`θ̂_n` satisfy `√n(θ̂_n − θ₀) = (𝔾ₙ ψ_j)_j + o_{P*}(1)` under `Pⁿ` (measurable
`ψ_j ∈ L₂(P)`); and let `θ_n` satisfy `√n(θ_n − θ₀) → θ'` with `λ cov_P[ψ_j, g] = θ'_j`
(`hreg`), where `λ` is the local parameter (the Lean variable `c`). Since the score is centred,
`cov_P[ψ_j, g] = E_P[ψ_j g]`. `hreg` is the standard regularity (pathwise derivative) condition,
not a display of the paper; given asymptotic linearity and the joint limit it is also necessary
for Assumption 5 (ii) with this `G₀` (Le Cam's third lemma). Then the local laws `P_{λ/√n}ⁿ` are
contiguous with respect to `Pⁿ`, and under them `√n(θ̂_n − θ_n) ⇝ N_k(0, cov_P(ψ))` (written
as the first `k` coordinates of `N_{k+1}(0, cov_P(ψ, g))`). Every hypothesis of
`weakConv_local_of_qmdPath` (`hjoint`, the Gaussianity, centring and covariance conditions on
the joint limit) is derived here; no literature result enters as a hypothesis. -/
theorem weakConv_local_of_qmdPath_of_asymptoticallyLinear {Pt : ℝ → Measure 𝒳}
    [∀ t, IsProbabilityMeasure (Pt t)] {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hpath : DifferentiableInQuadraticMeanPath P Pt g) (hP0 : Pt 0 = P)
    (c : ℝ) {k : ℕ} {ψ : Fin k → 𝒳 → ℝ} (hψ : ∀ j, Measurable (ψ j))
    (hψ2 : ∀ j, MemLp (ψ j) 2 P) {θ₀ θ' : EuclideanSpace ℝ (Fin k)}
    {θs : ℕ → EuclideanSpace ℝ (Fin k)}
    (hlim : Tendsto (fun n : ℕ => Real.sqrt n • (θs n - θ₀)) atTop (𝓝 θ'))
    (hreg : ∀ j, c * cov[ψ j, g; P] = θ' j)
    {θh : ∀ n, (Fin n → 𝒳) → EuclideanSpace ℝ (Fin k)}
    (hlin : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {y | ε <
      ‖Real.sqrt n • (θh n y - θ₀) - WithLp.toLp 2 fun j => empProc P (ψ j) y‖}) atTop
      (𝓝 0)) :
    Contiguous (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Pt (c / Real.sqrt n))
        (fun n y => Real.sqrt n • (θh n y - θs n)) atTop
        ((multivariateGaussian 0 (covMatrixOf P (Fin.snoc ψ g))).map
          fun v => WithLp.toLp 2 fun j => v (Fin.castSucc j)) := by
  have hg2 := hpath.memLp_two hgm
  have hf : ∀ i, Measurable ((Fin.snoc ψ g : Fin (k + 1) → 𝒳 → ℝ) i) := fun i =>
    Fin.lastCases (by simpa using hgm) (fun j => by simpa using hψ j) i
  have hf2 : ∀ i, MemLp ((Fin.snoc ψ g : Fin (k + 1) → 𝒳 → ℝ) i) 2 P := fun i =>
    Fin.lastCases (by simpa using hg2) (fun j => by simpa using hψ2 j) i
  have hS := posSemidef_covMatrixOf hf hf2
  set S := covMatrixOf P (Fin.snoc ψ g : Fin (k + 1) → 𝒳 → ℝ) with hSdef
  set M := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (k + 1))) S with hMdef
  have hj := weakConv_prod_empProc_of_asymptoticallyLinear hψ hψ2 hgm hg2 hlin
  have hcoord : ∀ i : Fin (k + 1), MemLp (fun v : EuclideanSpace ℝ (Fin (k + 1)) => v i) 2 M :=
    fun i => IsGaussian.memLp_dual M (EuclideanSpace.proj i) 2 (by simp)
  have hcent : ∀ ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin k) × ℝ),
      ∫ p, ℓ p ∂(M.map (splitLastCLM k)) = 0 := by
    intro ℓ
    rw [integral_map (splitLastCLM k).continuous.aemeasurable ℓ.continuous.aestronglyMeasurable]
    have := ContinuousLinearMap.integral_comp_comm (ℓ.comp (splitLastCLM k))
      (IsGaussian.integrable_id (μ := M))
    simp only [ContinuousLinearMap.comp_apply, id_eq] at this
    rw [this, hMdef, integral_id_multivariateGaussian, map_zero, map_zero]
  have hexp : ∀ (b : StrongDual ℝ (EuclideanSpace ℝ (Fin k))) (x : EuclideanSpace ℝ (Fin k)),
      b x = ∑ j, b (EuclideanSpace.single j 1) * x j := by
    intro b x
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr x]
    simp [map_sum, map_smul, mul_comm]
  have hcov : ∀ b : StrongDual ℝ (EuclideanSpace ℝ (Fin k)),
      c * cov[fun p => b p.1, Prod.snd; M.map (splitLastCLM k)] = b θ' := by
    intro b
    rw [covariance_map (by fun_prop) (by fun_prop) (splitLastCLM k).continuous.aemeasurable]
    have h1 : (fun p : EuclideanSpace ℝ (Fin k) × ℝ => b p.1) ∘ splitLastCLM k =
        fun v => ∑ j, b (EuclideanSpace.single j 1) * v (Fin.castSucc j) := by
      funext v
      simp only [Function.comp_apply, splitLastCLM_apply]
      rw [hexp b]
    have h2 : Prod.snd ∘ splitLastCLM k = fun v => v (Fin.last k) := rfl
    rw [h1, h2, covariance_fun_sum_left (fun j => (hcoord _).const_mul _) (hcoord _)]
    simp_rw [covariance_const_mul_left, hMdef, covariance_eval_multivariateGaussian hS, hSdef,
      covMatrixOf, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hexp b θ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hreg j]
    ring
  have h := weakConv_local_of_qmdPath hgm hpath hP0 c hlim (M.map (splitLastCLM k)) hcent hcov hj
  rw [Measure.map_map measurable_fst (splitLastCLM k).continuous.measurable] at h
  exact h

end AsymptoticallyLinear

section AsymptoticallyLinearExample

/-- The sample mean as an element of `ℝ¹`. -/
noncomputable def finMeanVec {n : ℕ} (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => finMean y

/-- **Non-vacuity of `weakConv_local_of_qmdPath_of_asymptoticallyLinear`**: the normal location
model `P_t = N(t, 1)` (score `g(x) = x`), the sample mean in `ℝ¹` (`ψ = id`, remainder `0`),
`θ_n = λ/√n`, `θ' = λ`. The local laws are contiguous and `√n(ȳ − λ/√n) ⇝ N(0, 1)` (as the
first coordinate of `N₂(0, cov(ψ, g))`). -/
theorem weakConv_local_finMeanVec (c : ℝ) :
    Contiguous (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
        (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n))
        (fun n y => Real.sqrt n • (finMeanVec y - WithLp.toLp 2 fun _ => c / Real.sqrt n))
        atTop
        ((multivariateGaussian 0 (covMatrixOf (gaussianReal 0 1)
          (Fin.snoc (fun _ : Fin 1 => (id : ℝ → ℝ)) id))).map
          fun v => WithLp.toLp 2 fun j => v (Fin.castSucc j)) := by
  have hid2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have hvar : cov[(id : ℝ → ℝ), id; gaussianReal 0 1] = 1 := by
    rw [covariance_self aemeasurable_id, variance_id_gaussianReal]
    simp
  refine weakConv_local_of_qmdPath_of_asymptoticallyLinear (θ₀ := 0)
    (θ' := WithLp.toLp 2 fun _ => c) measurable_id differentiableInQuadraticMeanPath_gaussShift
    gaussShift_zero c (fun _ => measurable_id) (fun _ => hid2) ?_ ?_ ?_
  · have := tendsto_sqrt_smul_div_sqrt c
    refine (tendsto_const_nhds (x := (WithLp.toLp 2 fun _ => c : EuclideanSpace ℝ (Fin 1)))).congr'
      ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    ext j
    simp only [sub_zero, PiLp.smul_apply, smul_eq_mul]
    field_simp
  · intro j
    simp [hvar]
  · intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := Measure.pi fun _ : Fin n =>
      gaussianReal 0 1))
    have h0 : Real.sqrt n • (finMeanVec y - 0) -
        (WithLp.toLp 2 fun _ => empProc (gaussianReal 0 1) id y) = 0 := by
      ext j
      simp only [finMeanVec, sub_zero, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply]
      have := sqrt_smul_finMean n y
      rw [sub_zero] at this
      rw [← this]
      simp
    simp only [mem_ofPred_eq, h0, norm_zero] at hy
    exact absurd hy (not_lt.2 hε.le)

end AsymptoticallyLinearExample

end EmpiricalProcess
