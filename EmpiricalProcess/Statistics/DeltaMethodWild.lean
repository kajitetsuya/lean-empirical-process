/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethod
import EmpiricalProcess.Bootstrap.Exchangeable

/-!
# The conditional delta method for the wild and multiplier bootstraps

Instances of the general-weight conditional delta method
`HadamardDirDiff.standardBootstrap_of_additive_weights` (van der Vaart and Wellner (2023),
Theorem 3.10.11, p. 524, in the setting of §3.10.3, p. 523, where `P̂_n = P̂_n(X_n, M_n)` for
arbitrary weights `M_n`) for bootstraps with continuously distributed weights, which the
uniform-weight model of `Bootstrap/InProbability.lean` does not cover.

## Main declarations

* `HadamardDirDiff.standardBootstrap_of_additive_wild`, `HadamardDiff.conditionalDeltaMethod_wild`,
  `HadamardDiff.conditionalDeltaMethod_wild_of_forall`: the **wild (weighted) bootstrap**
  `P_n + n^{-1/2} Ĝ_n`, `Ĝ_n = n^{-1/2} ∑ (W_i − W̄) δ_{X_i}` with weights `W_1, …, W_n` i.i.d.
  with law `R` (§3.7.2, p. 500, Example 3.7.12, p. 501): the conditional law of `Ĝ_n` is
  `wildCondLaw`, whose consistency is `tendsto_measure_dBL_wildCondLaw` (Theorem 3.7.13).
  Relation to the book: the book's weighted bootstrap empirical measure is
  `P̂_n = n⁻¹ ∑ W_i δ_{X_i}`, with `Ĝ_n = √n(P̂_n − W̄ P_n)`; so for `P_n = ℙ_n` the bootstrap
  version formalized here, `P_n + n^{-1/2} Ĝ_n`, equals the book's `P̂_n − (W̄ − 1) P_n`, and the
  two coincide when `W̄ = 1` (e.g. multinomial weights). `tendsto_measure_dBL_wildCondLaw` asks
  for mean-zero weights; this costs nothing, since `W_i − W̄` is invariant under a common shift of
  the weights (`wildCondLaw_map_sub`, `tendsto_measure_dBL_wildCondLaw_of_mean`). Gaussian weights
  give the Gaussian multiplier bootstrap; for the Bayesian bootstrap the exponential weight law
  must first be shifted to mean zero (through `tendsto_measure_dBL_wildCondLaw_of_mean`), and the
  wild form does not perform the Bayesian normalization `W_i / W̄`; the normalized Bayesian
  bootstrap is in `Statistics/BayesianBootstrap.lean`.
* `HadamardDirDiff.standardBootstrap_of_additive_mult`: the **multiplier process**
  `P̂_n = P_n + n^{-1/2} 𝔾'_n`, `𝔾'_n = n^{-1/2} ∑ w_i (δ_{X_i} − P₀)` with i.i.d. multipliers
  of law `Q` and `P₀` the law of the data (§2.9, p. 271), whose conditional law `multCondLaw` is
  consistent by `tendsto_measure_dBL_multCondLaw` (Theorem 2.9.6). The centring at the unknown
  `P₀` makes this infeasible as a bootstrap; it is a device for proofs, included because
  Theorem 2.9.6 is the multiplier central limit theorem behind the feasible versions.

In both, the weight space is `W_n = ℝⁿ` (`Fin n → ℝ`) with the product law, the bootstrap
process is continuous (linear) in the weights for fixed data, and the only measurability
hypothesis is that `w ↦ φ(P̂_n(ω, w))` is a.e. measurable for each data point `ω` (automatic for
a Borel measurable `φ`). The bootstrap consistency of `P_n` is a hypothesis, stated exactly as
the conclusion of the consistency theorem it is meant to be supplied by.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] in
/-- **The conditional delta method for the wild bootstrap** (van der Vaart and Wellner (2023),
Theorem 3.10.11, p. 524, for the weighted bootstrap of §3.7.2, p. 500, with i.i.d. weights,
Example 3.7.12, p. 501), for an additive directional derivative. For data `X₀, X₁, …` on
`(Ω, μ)`, an estimator `P_n ∈ ℓ^∞(𝓕)` and the bootstrap version `P̂_n = P_n + n^{-1/2} Ĝ_n` with
`Ĝ_n(w) = n^{-1/2} ∑ (w_i − w̄) δ_{X_i}` (`multProcLInf` at the centered weights) and weights
`w ∈ ℝⁿ` with the product law `Rⁿ`: if `φ` is Hadamard directionally differentiable at `P`
tangentially to `D₀`, with a derivative continuous on all of `ℓ^∞(𝓕)` and additive on `D₀`,
where `D₀ + D₀ ⊆ D₀`, for all large `n` `P_n ∈ D_φ`, `P̂_n ∈ D_φ` for `Rⁿ`-almost every weight
vector and `w ↦ φ(P̂_n(ω, w))` is a.e. measurable for every `ω`, `√n(P_n − P) ⇝ ν` with `ν`
concentrated on compacts inside `D₀`, and the wild bootstrap is consistent in probability,
`P*(d_BL(wildCondLaw hG R (X₀, …, X_{n−1}), ν) > ε) → 0` (the conclusion of
`tendsto_measure_dBL_wildCondLaw`, Theorem 3.7.13), then
`P*(d_BL(Rⁿ ∘ (√n(φ(P̂_n) − φ(P_n)))⁻¹, ν ∘ φ'⁻¹) > ε) → 0`. The instance `W_n = (Fin n → ℝ)`,
`ξ_n = Rⁿ` of `HadamardDirDiff.standardBootstrap_of_additive_weights`.

Relation to the book's weighted bootstrap (§3.7.2, p. 500): there `P̂_n = n⁻¹ ∑ W_i δ_{X_i}` and
`Ĝ_n = √n(P̂_n − W̄ P_n)`, so for `P_n = ℙ_n` the version `P_n + n^{-1/2} Ĝ_n` used here is the
book's `P̂_n − (W̄ − 1) P_n`; they coincide when `W̄ = 1`. The consistency hypothesis is supplied
by `tendsto_measure_dBL_wildCondLaw` for mean-zero weights, or by
`tendsto_measure_dBL_wildCondLaw_of_mean` for a weight law with mean `m` (the wild process is
invariant under a common shift of the weights, so nothing is lost). -/
theorem HadamardDirDiff.standardBootstrap_of_additive_wild (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (R : Measure ℝ) [IsProbabilityMeasure R] {φ : LInf 𝓕 → E} {Dφ : Set (LInf 𝓕)}
    {P : LInf 𝓕} {D₀ : Set (LInf 𝓕)} {φ' : LInf 𝓕 → E}
    (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {Pn : ℕ → Ω → LInf 𝓕}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂(Measure.pi fun _ : Fin n => R), Pn n ω +
      (√(n : ℝ))⁻¹ • multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω)) ∈ Dφ)
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w : Fin n → ℝ => φ (Pn n ω +
      (√(n : ℝ))⁻¹ • multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω))))
      (Measure.pi fun _ : Fin n => R))
    {ν : Measure (LInf 𝓕)}
    (hconv : WeakConv (fun _ : ℕ => μ) (fun n ω => √(n : ℝ) • (Pn n ω - P)) atTop ν)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ ν Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (wildCondLaw hG R
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < dBL ((Measure.pi fun _ : Fin n => R).map
      fun w => √(n : ℝ) • (φ (Pn n ω + (√(n : ℝ))⁻¹ •
        multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω))) - φ (Pn n ω)))
      (ν.map φ')}) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine hφ.standardBootstrap_of_additive_weights hφ' hadd hlin hr (Ω := fun _ => Ω)
    (μ := fun _ => μ) (W := fun n => Fin n → ℝ) (ξ := fun n => Measure.pi fun _ : Fin n => R)
    (Pn := Pn) (Ph := fun n ω w => Pn n ω + (√(n : ℝ))⁻¹ •
      multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω)))
    hPn hPh (Eventually.of_forall fun n ω => ?_) hφm hconv hcpt fun ε hε => (hboot ε hε).congr' ?_
  · have h1 := continuous_wildProc hG (fun i : Fin n => X i ω)
    exact (show Continuous fun w : Fin n → ℝ => Pn n ω + (√(n : ℝ))⁻¹ •
        multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω)) by
      fun_prop).measurable.aemeasurable
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    congr 1
    ext ω
    simp only [mem_ofPred_eq, add_sub_cancel_left, smul_inv_smul₀ hs]
    rfl

omit [MeasurableSpace 𝒳] in
/-- **Theorem 3.10.11 for the wild bootstrap** (pp. 523–524; §3.7.2, Example 3.7.12): the case of
a subspace `D₀` and a continuous linear derivative of
`HadamardDirDiff.standardBootstrap_of_additive_wild`, with its eventual and almost-everywhere
domain and measurability hypotheses; the form with these for every `n` and every weight vector
is `HadamardDiff.conditionalDeltaMethod_wild_of_forall`. -/
theorem HadamardDiff.conditionalDeltaMethod_wild (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (R : Measure ℝ) [IsProbabilityMeasure R] {φ : LInf 𝓕 → E} {Dφ : Set (LInf 𝓕)}
    {P : LInf 𝓕} {D₀ : Submodule ℝ (LInf 𝓕)} {φ' : LInf 𝓕 →L[ℝ] E}
    (hφ : HadamardDiff φ Dφ P D₀ φ') {Pn : ℕ → Ω → LInf 𝓕}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂(Measure.pi fun _ : Fin n => R), Pn n ω +
      (√(n : ℝ))⁻¹ • multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω)) ∈ Dφ)
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w : Fin n → ℝ => φ (Pn n ω +
      (√(n : ℝ))⁻¹ • multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω))))
      (Measure.pi fun _ : Fin n => R))
    {ν : Measure (LInf 𝓕)}
    (hconv : WeakConv (fun _ : ℕ => μ) (fun n ω => √(n : ℝ) • (Pn n ω - P)) atTop ν)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set (LInf 𝓕)) ∧
      ν Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (wildCondLaw hG R
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < dBL ((Measure.pi fun _ : Fin n => R).map
      fun w => √(n : ℝ) • (φ (Pn n ω + (√(n : ℝ))⁻¹ •
        multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω))) - φ (Pn n ω)))
      (ν.map φ')}) atTop (𝓝 0) :=
  hφ.hadamardDirDiff.standardBootstrap_of_additive_wild hG R φ'.continuous
    (fun _ hx _ hy => D₀.add_mem hx hy) (fun x _ y _ => map_add φ' x y) hPn hPh hφm hconv hcpt
    hboot

omit [MeasurableSpace 𝒳] in
/-- **Theorem 3.10.11 for the wild bootstrap** (pp. 523–524; §3.7.2, Example 3.7.12) in the book's
form: `P_n` and every bootstrap draw in `D_φ` for every `n`, measurability for every `n`. The
case of `HadamardDiff.conditionalDeltaMethod_wild`. -/
theorem HadamardDiff.conditionalDeltaMethod_wild_of_forall (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (R : Measure ℝ) [IsProbabilityMeasure R] {φ : LInf 𝓕 → E} {Dφ : Set (LInf 𝓕)}
    {P : LInf 𝓕} {D₀ : Submodule ℝ (LInf 𝓕)} {φ' : LInf 𝓕 →L[ℝ] E}
    (hφ : HadamardDiff φ Dφ P D₀ φ') {Pn : ℕ → Ω → LInf 𝓕} (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hPh : ∀ n ω (w : Fin n → ℝ), Pn n ω +
      (√(n : ℝ))⁻¹ • multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω)) ∈ Dφ)
    (hφm : ∀ n ω, AEMeasurable (fun w : Fin n → ℝ => φ (Pn n ω +
      (√(n : ℝ))⁻¹ • multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω))))
      (Measure.pi fun _ : Fin n => R))
    {ν : Measure (LInf 𝓕)}
    (hconv : WeakConv (fun _ : ℕ => μ) (fun n ω => √(n : ℝ) • (Pn n ω - P)) atTop ν)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set (LInf 𝓕)) ∧
      ν Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (wildCondLaw hG R
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < dBL ((Measure.pi fun _ : Fin n => R).map
      fun w => √(n : ℝ) • (φ (Pn n ω + (√(n : ℝ))⁻¹ •
        multProcLInf hG (fun i => (w i - (n : ℝ)⁻¹ * ∑ j, w j, X i ω))) - φ (Pn n ω)))
      (ν.map φ')}) atTop (𝓝 0) :=
  hφ.conditionalDeltaMethod_wild hG R (Eventually.of_forall hPn)
    (Eventually.of_forall fun n ω => Eventually.of_forall (hPh n ω))
    (Eventually.of_forall hφm) hconv hcpt hboot

/-- **The conditional delta method for the multiplier process** (van der Vaart and Wellner
(2023), Theorem 3.10.11, p. 524, with the multiplier process of §2.9, p. 271), for an additive
directional derivative: as `HadamardDirDiff.standardBootstrap_of_additive_wild`, with
`P̂_n = P_n + n^{-1/2} 𝔾'_n`, `𝔾'_n(w) = n^{-1/2} ∑ w_i (δ_{X_i} − P₀)` (`multProcCenteredLInf`)
and multipliers `w ∈ ℝⁿ` with the product law `Qⁿ`, and the bootstrap consistency
`P*(d_BL(multCondLaw P₀ hGi hG Q (X₀, …, X_{n−1}), ν) > ε) → 0` (the conclusion of
`tendsto_measure_dBL_multCondLaw`, Theorem 2.9.6). The instance `W_n = (Fin n → ℝ)`,
`ξ_n = Qⁿ` of `HadamardDirDiff.standardBootstrap_of_additive_weights`.

Notation: `P₀ : Measure 𝒳` is the law of the data, while `P : ℓ^∞(𝓕)` is the point at which `φ`
is differentiated (the centre of `√n(P_n − P)`); for `P_n = ℙ_n`, `P` is `P₀` viewed in
`ℓ^∞(𝓕)`, but no relation between them is assumed. Feasibility: the multiplier process is
centered at the unknown `P₀`, so `P̂_n` cannot be computed from the data and this is not a
feasible bootstrap; it is a proof device. Here `P₀` enters only through `P̂_n` and the
consistency hypothesis `hboot`. -/
theorem HadamardDirDiff.standardBootstrap_of_additive_mult {P₀ : Measure 𝒳}
    (hGi : Integrable G P₀) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] {φ : LInf 𝓕 → E} {Dφ : Set (LInf 𝓕)}
    {P : LInf 𝓕} {D₀ : Set (LInf 𝓕)} {φ' : LInf 𝓕 → E}
    (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {Pn : ℕ → Ω → LInf 𝓕}
    (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω, ∀ᵐ w ∂(Measure.pi fun _ : Fin n => Q), Pn n ω +
      (√(n : ℝ))⁻¹ • multProcCenteredLInf P₀ hGi hG (fun i => (w i, X i ω)) ∈ Dφ)
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w : Fin n → ℝ => φ (Pn n ω +
      (√(n : ℝ))⁻¹ • multProcCenteredLInf P₀ hGi hG (fun i => (w i, X i ω))))
      (Measure.pi fun _ : Fin n => Q))
    {ν : Measure (LInf 𝓕)}
    (hconv : WeakConv (fun _ : ℕ => μ) (fun n ω => √(n : ℝ) • (Pn n ω - P)) atTop ν)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ ν Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (multCondLaw P₀ hGi hG Q
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < dBL ((Measure.pi fun _ : Fin n => Q).map
      fun w => √(n : ℝ) • (φ (Pn n ω + (√(n : ℝ))⁻¹ •
        multProcCenteredLInf P₀ hGi hG (fun i => (w i, X i ω))) - φ (Pn n ω)))
      (ν.map φ')}) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine hφ.standardBootstrap_of_additive_weights hφ' hadd hlin hr (Ω := fun _ => Ω)
    (μ := fun _ => μ) (W := fun n => Fin n → ℝ) (ξ := fun n => Measure.pi fun _ : Fin n => Q)
    (Pn := Pn) (Ph := fun n ω w => Pn n ω + (√(n : ℝ))⁻¹ •
      multProcCenteredLInf P₀ hGi hG (fun i => (w i, X i ω)))
    hPn hPh (Eventually.of_forall fun n ω => ?_) hφm hconv hcpt fun ε hε => (hboot ε hε).congr' ?_
  · have h1 := continuous_multProcCenteredLInf_weights hGi hG (fun i : Fin n => X i ω)
    exact (show Continuous fun w : Fin n → ℝ => Pn n ω + (√(n : ℝ))⁻¹ •
        multProcCenteredLInf P₀ hGi hG (fun i => (w i, X i ω)) by
      fun_prop).measurable.aemeasurable
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    congr 1
    ext ω
    simp only [mem_ofPred_eq, add_sub_cancel_left, smul_inv_smul₀ hs]
    rfl

end EmpiricalProcess
