/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaLimitCovariance

/-!
# The limit of the empirical copula process in the probability-integral-transform scale

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.4, Example 3.10.31 (p. 538): the limit of `√n(ℂ_n − C)` "can also be represented as
`𝔾_C ψ_{u,v}`" with `ψ_{u,v}(x, y) = 1{x ≤ u, y ≤ v} − Ċ₁(u, v) 1{x ≤ u} − Ċ₂(u, v) 1{y ≤ v}`,
where `𝔾_C` is the Brownian bridge of the law `C` of the probability integral transforms
`(F(X), G(Y))`. `Statistics/CopulaLimitCovariance.lean` identifies the limit in the original
scale, as `𝔾_P ψ_u` with quantile thresholds (`copulaPsi`). This file transfers it to the
book's scale: when the marginals are atomless, `ψ_u(X) = ψ^C_u(F_1(X_1), …, F_d(X_d))` almost
surely, so the two index functions have the same covariances under `P` and under the law of
the transforms. For `d = 2` and the independence copula this gives the "completely tucked"
Brownian sheet with covariance `(s ∧ u − su)(t ∧ v − tv)` for every such `P`, not only the
uniform law on `[0, 1]²`.

## Main declarations

* `copulaPIT`: the probability integral transform `x ↦ (F_1(x_1), …, F_d(x_d))`, with
  `F_i(t) = P(u_i ≤ t)` (`erealMargCdf P i` at the real point `t`).
* `copulaPsiPIT`: the book's `ψ_u(w) = 1{w ≤ u} − Σ_i Ċ_i(u) 1{w_i ≤ u_i}`.
* `coord_le_ae_eq_erealMargCdf_le`, `coord_le_ordQuantile_ae_eq`: for an atomless marginal,
  `{x_i ≤ t} = {F_i(x_i) ≤ F_i(t)}` and `{x_i ≤ F_i⁻¹(u)} = {F_i(x_i) ≤ u}` up to `P`-null sets.
* `copulaPsi_ae_eq_copulaPsiPIT`: `ψ_u = ψ^C_u ∘ F` `P`-almost everywhere.
* `covariance_copulaPsi_eq_copulaPsiPIT`:
  `cov_P(ψ_u, ψ_v) = cov_C(ψ^C_u, ψ^C_v)` with `C` the image of `P` under `F` (`copulaPIT`).
* `weakConv_empiricalCopulaPi_gaussian_pit`: Example 3.10.31 in dimension `d` with the limit
  marginals written as those of `𝔾_C ψ^C_u`.
* `copulaPsi_unifCubePi`, `covariance_copulaPsi_two_of_map_copulaPIT`,
  `weakConv_empiricalCopulaPi_two_gaussian_of_map_copulaPIT`: the completely tucked Brownian
  sheet (p. 538) for every `P` on `ℝ²` with atomless marginals whose transform law is uniform on
  `[0, 1]²` (independence copula); `real_Iic_of_map_copulaPIT` derives the product form of
  `H` from that hypothesis.

## Deviations

* The transform uses the marginal distribution functions of `P` on real points,
  `F_i(t) = erealMargCdf P i t = P(u_i ≤ t)`; the law `C` of the book is `P.map (copulaPIT P)`.
  That this law has distribution function `C` (and uniform marginals) is not restated here.
* The independence copula is expressed by the hypothesis `P.map (copulaPIT P) = unifCubePi`
  (the transforms are independent uniforms) together with atomless marginals; the
  representation `H(x) = F_1(x_1) F_2(x_2)` needed by `weakConv_empiricalCopulaPi_gaussian` is
  derived from it.
* The book's second route on p. 538 (the empirical pseudo-copula of the transformed sample
  equals `ℂ_n`) is not formalized here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal BoundedContinuousFunction Matrix

section PIT

variable {ι : Type*} [Fintype ι]

/-- **The probability integral transform** `x ↦ (F_1(x_1), …, F_d(x_d))` with the marginal
distribution functions `F_i(t) = P(u_i ≤ t)` of `P`. -/
noncomputable def copulaPIT (P : Measure (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  fun i => erealMargCdf P i (x i)

/-- **The index function of Example 3.10.31 in the transform scale** (p. 538):
`ψ_u(w) = 1{w ≤ u} − Σ_i Ċ_i(u) 1{w_i ≤ u_i}` for `u ∈ (0, 1)^ι`. -/
noncomputable def copulaPsiPIT (Cd : ι → (ι → ℝ) → ℝ) (z : ι → Ioo (0 : ℝ) 1)
    (w : ι → ℝ) : ℝ :=
  (Iic fun i => (z i : ℝ)).indicator 1 w -
    ∑ i, Cd i (fun j => (z j : ℝ)) * {y : ι → ℝ | y i ≤ z i}.indicator 1 w

omit [Fintype ι] in
private theorem covariance_congr_ae_pit {X X' Y Y' : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') : cov[X, Y; μ] = cov[X', Y'; μ] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

omit [Fintype ι] in
private theorem monotone_erealMargCdf' (P : Measure (ι → ℝ)) [IsFiniteMeasure P] (i : ι) :
    Monotone (erealMargCdf P i) := fun _ _ h =>
  measureReal_mono fun _ hu => le_trans hu h

omit [Fintype ι] in
private theorem measurableSet_coord_le' (i : ι) (a : EReal) :
    MeasurableSet {u : ι → ℝ | (u i : EReal) ≤ a} :=
  measurableSet_le (measurable_coe_real_ereal.comp (measurable_pi_apply i)) measurable_const

omit [Fintype ι] in
theorem measurable_copulaPIT (P : Measure (ι → ℝ)) [IsFiniteMeasure P] :
    Measurable (copulaPIT P) := by
  refine measurable_pi_iff.2 fun i => ?_
  have hm : Monotone fun t : ℝ => erealMargCdf P i (t : EReal) := fun _ _ h =>
    monotone_erealMargCdf' P i (EReal.coe_le_coe_iff.2 h)
  exact hm.measurable.comp (measurable_pi_apply i)

theorem measurable_copulaPsiPIT (Cd : ι → (ι → ℝ) → ℝ) (z : ι → Ioo (0 : ℝ) 1) :
    Measurable (copulaPsiPIT Cd z) :=
  (measurable_one.indicator measurableSet_Iic).sub
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      (measurable_one.indicator (measurableSet_le (measurable_pi_apply i) measurable_const)))

omit [Fintype ι] in
/-- **The transform preserves the events `{x_i ≤ t}`**: if the `i`-th marginal of `P` has no
atoms, `{x_i ≤ t} = {F_i(x_i) ≤ F_i(t)}` up to a `P`-null set, for every `t ∈ ℝ̄`. -/
theorem coord_le_ae_eq_erealMargCdf_le (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] (i : ι)
    (hatom : ∀ t : ℝ, P {u | u i = t} = 0) (t : EReal) :
    {x : ι → ℝ | (x i : EReal) ≤ t} =ᵐ[P]
      {x : ι → ℝ | erealMargCdf P i (x i) ≤ erealMargCdf P i t} := by
  have hF := continuous_erealMargCdf P i hatom
  set S : Set EReal := {r | erealMargCdf P i r ≤ erealMargCdf P i t} with hS
  have hSc : IsClosed S := isClosed_le hF continuous_const
  have hs : sSup S ∈ S := hSc.sSup_mem ⟨t, le_refl (erealMargCdf P i t)⟩
  refine ae_eq_of_subset_of_measure_ge (fun x hx => monotone_erealMargCdf' P i hx) ?_
    (measurableSet_coord_le' i t).nullMeasurableSet (measure_ne_top _ _)
  calc P {x : ι → ℝ | erealMargCdf P i (x i) ≤ erealMargCdf P i t}
      ≤ P {x : ι → ℝ | (x i : EReal) ≤ sSup S} :=
        measure_mono fun x hx => le_sSup (show ((x i : ℝ) : EReal) ∈ S from hx)
    _ = ENNReal.ofReal (erealMargCdf P i (sSup S)) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (erealMargCdf P i t) := ENNReal.ofReal_le_ofReal hs
    _ = P {x : ι → ℝ | (x i : EReal) ≤ t} := ofReal_measureReal

omit [Fintype ι] in
/-- At the quantile `F_i⁻¹(u)` of an atomless marginal, `{x_i ≤ F_i⁻¹(u)} = {F_i(x_i) ≤ u}` up
to a `P`-null set, for `u ∈ (0, 1)`. -/
theorem coord_le_ordQuantile_ae_eq (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] (i : ι)
    (hatom : ∀ t : ℝ, P {u | u i = t} = 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    {x : ι → ℝ | (x i : EReal) ≤ ordQuantile (erealMargCdf P i) u} =ᵐ[P]
      {x : ι → ℝ | erealMargCdf P i (x i) ≤ u} := by
  have hq : erealMargCdf P i (ordQuantile (erealMargCdf P i) u) = u :=
    apply_ordQuantile_eq (continuous_erealMargCdf P i hatom) (by simp [hu.1.le])
      (by simp [hu.2.le])
  have h := coord_le_ae_eq_erealMargCdf_le P i hatom (ordQuantile (erealMargCdf P i) u)
  rwa [hq] at h

/-- **`ψ_u = ψ^C_u ∘ F` almost surely** (Example 3.10.31, p. 538): if the marginals of `P` are
atomless, the original-scale index function `copulaPsi` equals the transform-scale one
`copulaPsiPIT` composed with the probability integral transform, `P`-almost everywhere. -/
theorem copulaPsi_ae_eq_copulaPsiPIT (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ i (t : ℝ), P {u | u i = t} = 0) (Cd : ι → (ι → ℝ) → ℝ)
    (z : ι → Ioo (0 : ℝ) 1) :
    copulaPsi P Cd z =ᵐ[P] copulaPsiPIT Cd z ∘ copulaPIT P := by
  have h : ∀ᵐ x ∂P, ∀ i, ((x i : EReal) ≤ ordQuantile (erealMargCdf P i) (z i) ↔
      erealMargCdf P i (x i) ≤ z i) :=
    ae_all_iff.2 fun i => eventuallyEqSet_iff.1 (coord_le_ordQuantile_ae_eq P i (hatom i) (z i).2)
  filter_upwards [h] with x hx
  have h1 : x ∈ erealOrthant (fun i => ordQuantile (erealMargCdf P i) (z i)) ↔
      copulaPIT P x ∈ Iic fun i => (z i : ℝ) := by
    simp only [erealOrthant, mem_ofPred_eq, mem_Iic, Pi.le_def, copulaPIT]
    exact forall_congr' hx
  have e1 : (erealOrthant fun i => ordQuantile (erealMargCdf P i) (z i)).indicator
      (1 : (ι → ℝ) → ℝ) x = (Iic fun i => (z i : ℝ)).indicator 1 (copulaPIT P x) := by
    by_cases hm : x ∈ erealOrthant fun i => ordQuantile (erealMargCdf P i) (z i)
    · rw [indicator_of_mem hm, indicator_of_mem (h1.1 hm), Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem hm, indicator_of_notMem fun h => hm (h1.2 h)]
  have e2 : ∀ i, {y : ι → ℝ | (y i : EReal) ≤ ordQuantile (erealMargCdf P i) (z i)}.indicator
      (1 : (ι → ℝ) → ℝ) x = {y : ι → ℝ | y i ≤ z i}.indicator 1 (copulaPIT P x) := by
    intro i
    by_cases hm : (x i : EReal) ≤ ordQuantile (erealMargCdf P i) (z i)
    · rw [indicator_of_mem (show x ∈ {y : ι → ℝ | (y i : EReal) ≤ _} from hm),
        indicator_of_mem (show copulaPIT P x ∈ {y : ι → ℝ | y i ≤ z i} from (hx i).1 hm),
        Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem (show x ∉ {y : ι → ℝ | (y i : EReal) ≤ _} from hm),
        indicator_of_notMem (show copulaPIT P x ∉ {y : ι → ℝ | y i ≤ z i} from
          fun h => hm ((hx i).2 h))]
  simp only [Function.comp_apply, copulaPsi, copulaPsiPIT, e1, e2]

/-- **The covariance in the transform scale** (Example 3.10.31, p. 538): for atomless
marginals, `cov_P(ψ_u, ψ_v) = cov_C(ψ^C_u, ψ^C_v)` with `C` the law of the transforms. -/
theorem covariance_copulaPsi_eq_copulaPsiPIT (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ i (t : ℝ), P {u | u i = t} = 0) (Cd : ι → (ι → ℝ) → ℝ)
    (a b : ι → Ioo (0 : ℝ) 1) :
    cov[copulaPsi P Cd a, copulaPsi P Cd b; P] =
      cov[copulaPsiPIT Cd a, copulaPsiPIT Cd b; P.map (copulaPIT P)] := by
  rw [covariance_map (measurable_copulaPsiPIT Cd a).aestronglyMeasurable
    (measurable_copulaPsiPIT Cd b).aestronglyMeasurable (measurable_copulaPIT P).aemeasurable]
  exact covariance_congr_ae_pit (copulaPsi_ae_eq_copulaPsiPIT P hatom Cd a)
    (copulaPsi_ae_eq_copulaPsiPIT P hatom Cd b)

variable {C : (ι → ℝ) → ℝ} {Cd : ι → (ι → ℝ) → ℝ} {M : ℝ}

/-- **Example 3.10.31 in dimension `d`, limit `𝔾_C ψ_u`** (vdV&W (2023), p. 538): under the
hypotheses of `weakConv_empiricalCopulaPi_gaussian`, `√n(ℂ_n − C) ⇝ 𝔾` in `ℓ^∞((0, 1)^ι)` for
a tight law `𝔾` whose finite-dimensional marginals at `u_1, …, u_m` are centered normal with
covariance `cov(ψ_{u_j}, ψ_{u_l})` under the law `P.map (copulaPIT P)` of the probability
integral transforms (the book's `C` as a law; the variable `C` here is its distribution
function) and `ψ_u(w) = 1{w ≤ u} − Σ_i Ċ_i(u) 1{w_i ≤ u_i}` (`copulaPsiPIT`). -/
theorem weakConv_empiricalCopulaPi_gaussian_pit [DecidableEq ι] (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P]
    (hatom : ∀ i (t : ℝ), P {u | u i = t} = 0)
    (hHC : ∀ x : ι → ℝ, P.real (Iic x) = C fun i => P.real {u | u i ≤ x i})
    (hC : ContinuousOn C (piUnitCube ι))
    (hd : ∀ j, ∀ w ∈ piUnitCube ι, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => C (update w j s)) (Cd j (update w j s)) s)
    (hc : ∀ j, ContinuousOn (Cd j) {w | w ∈ piUnitCube ι ∧ w j ∈ Ioo (0 : ℝ) 1})
    (hM : ∀ j, ∀ w ∈ piUnitCube ι, w j ∈ Ioo (0 : ℝ) 1 → |Cd j w| ≤ M) :
    (∀ z : ι → Ioo (0 : ℝ) 1,
      copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi P) z = C fun i => (z i : ℝ)) ∧
    ∃ G : Measure (LInf (ι → Ioo (0 : ℝ) 1)), IsProbabilityMeasure G ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf (ι → Ioo (0 : ℝ) 1)), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ G K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi (empiricalMeasureOr P n ω)) -
            copulaMapPi (X := fun _ : ι => EReal) (erealCdfPi P))) atTop G ∧
      ∀ m (z : Fin m → ι → Ioo (0 : ℝ) 1), G.map (coordVec z) =
        multivariateGaussian 0 (Matrix.of fun j l =>
          cov[copulaPsiPIT Cd (z j), copulaPsiPIT Cd (z l); P.map (copulaPIT P)]) := by
  obtain ⟨h1, G, hG, htight, hconv, hmarg⟩ :=
    weakConv_empiricalCopulaPi_gaussian P hatom hHC hC hd hc hM
  refine ⟨h1, G, hG, htight, hconv, fun m z => ?_⟩
  rw [hmarg m z]
  simp only [covariance_copulaPsi_eq_copulaPsiPIT P hatom]

/-- For the uniform law on `[0, 1]^ι` the original-scale and transform-scale index functions
coincide (the marginal quantiles are the identity on `(0, 1)`). -/
theorem copulaPsi_unifCubePi (Cd : ι → (ι → ℝ) → ℝ) (z : ι → Ioo (0 : ℝ) 1) :
    copulaPsi (unifCubePi ι) Cd z = copulaPsiPIT Cd z := by
  have hq : ∀ i, ordQuantile (erealMargCdf (unifCubePi ι) i) (z i) = ((z i : ℝ) : EReal) :=
    fun i => ordQuantile_erealMargCdf_unifCubePi i (z i).2.1 (z i).2.2
  funext x
  simp only [copulaPsi, copulaPsiPIT, hq, erealOrthant_coe, EReal.coe_le_coe_iff]

omit [Fintype ι] in
private theorem unifCubePi_real_coord_le [Fintype ι] (i : ι) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) : (unifCubePi ι).real {u | u i ≤ w} = w := by
  classical
  have h := Measure.pi_map_eval (μ := fun _ : ι => unifUnitIcc) i
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h
  have hs : {u : ι → ℝ | u i ≤ w} = (fun u : ι → ℝ => u i) ⁻¹' Iic w := rfl
  rw [hs, measureReal_def, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic, h,
    ← measureReal_def, ← cdf_eq_real, cdf_unifUnitIcc hw]

/-- If the transforms are independent uniforms and the marginals are atomless, `P` has the
independence copula: `H(x) = ∏_i F_i(x_i)`. -/
theorem real_Iic_of_map_copulaPIT (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ i (t : ℝ), P {u | u i = t} = 0) (hP : P.map (copulaPIT P) = unifCubePi ι)
    (x : ι → ℝ) : P.real (Iic x) = ∏ i, P.real {u | u i ≤ x i} := by
  classical
  have hae : Iic x =ᵐ[P] copulaPIT P ⁻¹' Iic (copulaPIT P x) := by
    refine eventuallyEqSet_iff.2 ?_
    have h := ae_all_iff.2 fun i =>
      eventuallyEqSet_iff.1 (coord_le_ae_eq_erealMargCdf_le P i (hatom i) (x i : EReal))
    filter_upwards [h] with y hy
    simp only [mem_Iic, mem_preimage, Pi.le_def, copulaPIT]
    exact forall_congr' fun i => EReal.coe_le_coe_iff.symm.trans (hy i)
  rw [measureReal_congr hae, ← map_measureReal_apply (measurable_copulaPIT P) measurableSet_Iic,
    hP, unifCubePi_Iic]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unifCubePi_real_coord_le i
    (show copulaPIT P x i ∈ Icc (0 : ℝ) 1 from erealMargCdf_mem_Icc P i _)]
  simp [copulaPIT, erealMargCdf]

end PIT

/-! ### The independence copula: the completely tucked Brownian sheet for general `P` -/

section TuckedSheet

/-- **The covariance of the completely tucked Brownian sheet** (Example 3.10.31, p. 538) for
any law `P` on `ℝ²` with atomless marginals and the independence copula (the transforms
`(F_1(X_1), F_2(X_2))` are uniform on `[0, 1]²`):
`cov_P(ψ_{(s, t)}, ψ_{(u, v)}) = (s ∧ u − su)(t ∧ v − tv)`. -/
theorem covariance_copulaPsi_two_of_map_copulaPIT (P : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure P] (hatom : ∀ i (t : ℝ), P {u | u i = t} = 0)
    (hP : P.map (copulaPIT P) = unifCubePi (Fin 2)) (a b : Fin 2 → Ioo (0 : ℝ) 1) :
    cov[copulaPsi P (fun i w => ∏ j ∈ Finset.univ \ {i}, w j) a,
      copulaPsi P (fun i w => ∏ j ∈ Finset.univ \ {i}, w j) b; P] =
      (min (a 0 : ℝ) (b 0) - a 0 * b 0) * (min (a 1 : ℝ) (b 1) - a 1 * b 1) := by
  rw [covariance_copulaPsi_eq_copulaPsiPIT P hatom, hP, ← copulaPsi_unifCubePi,
    ← copulaPsi_unifCubePi]
  exact covariance_copulaPsi_unifCubePi_two a b

private theorem hasDerivAt_prod_update_pit (i : Fin 2) (w : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∏ j, update w i s j) (∏ j ∈ Finset.univ \ {i}, update w i s j) s := by
  have e1 : (fun s => ∏ j, update w i s j) = fun s => s * ∏ j ∈ Finset.univ \ {i}, w j := by
    funext s
    exact Finset.prod_update_of_mem (Finset.mem_univ i) w s
  have e2 : ∏ j ∈ Finset.univ \ {i}, update w i s j = ∏ j ∈ Finset.univ \ {i}, w j :=
    Finset.prod_update_of_notMem (by simp) w s
  rw [e1, e2]
  simpa using (hasDerivAt_id s).mul_const (∏ j ∈ Finset.univ \ {i}, w j)

/-- **The completely tucked Brownian sheet for any law with the independence copula**
(Example 3.10.31, p. 538): if `P` on `ℝ²` has atomless marginals and its transforms
`(F_1(X_1), F_2(X_2))` are uniform on `[0, 1]²`, then `φ(H) = C` with `C(s, t) = st` on
`(0, 1)²`, and `√n(ℂ_n − C) ⇝ 𝔾` in `ℓ^∞((0, 1)²)` for a tight law whose finite-dimensional
marginals are centered normal with `cov(𝔾(s, t), 𝔾(u, v)) = (s ∧ u − su)(t ∧ v − tv)`. -/
theorem weakConv_empiricalCopulaPi_two_gaussian_of_map_copulaPIT (P : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure P] (hatom : ∀ i (t : ℝ), P {u | u i = t} = 0)
    (hP : P.map (copulaPIT P) = unifCubePi (Fin 2)) :
    (∀ z : Fin 2 → Ioo (0 : ℝ) 1,
      copulaMapPi (X := fun _ : Fin 2 => EReal) (erealCdfPi P) z = ∏ i, (z i : ℝ)) ∧
    ∃ G : Measure (LInf (Fin 2 → Ioo (0 : ℝ) 1)), IsProbabilityMeasure G ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf (Fin 2 → Ioo (0 : ℝ) 1)), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ G K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (copulaMapPi (X := fun _ : Fin 2 => EReal) (erealCdfPi (empiricalMeasureOr P n ω)) -
            copulaMapPi (X := fun _ : Fin 2 => EReal) (erealCdfPi P))) atTop G ∧
      ∀ m (z : Fin m → Fin 2 → Ioo (0 : ℝ) 1), G.map (coordVec z) =
        multivariateGaussian 0 (Matrix.of fun j l =>
          (min (z j 0 : ℝ) (z l 0) - z j 0 * z l 0) *
            (min (z j 1 : ℝ) (z l 1) - z j 1 * z l 1)) := by
  have hb : ∀ i, ∀ w ∈ piUnitCube (Fin 2), w i ∈ Ioo (0 : ℝ) 1 →
      |∏ j ∈ Finset.univ \ {i}, w j| ≤ 1 := fun i w hw _ => by
    have hw' := mem_piUnitCube.1 hw
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (hw' j).1)]
    exact Finset.prod_le_one₀ (fun j _ => (hw' j).1) fun j _ => (hw' j).2
  obtain ⟨h1, G, hG, htight, hconv, hmarg⟩ :=
    weakConv_empiricalCopulaPi_gaussian (C := fun w => ∏ j, w j) (M := 1) P hatom
      (real_Iic_of_map_copulaPIT P hatom hP)
      (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn
      (fun i w _ s _ => hasDerivAt_prod_update_pit i w s)
      (fun _ => (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn) hb
  refine ⟨h1, G, hG, htight, hconv, fun m z => ?_⟩
  rw [hmarg m z]
  simp only [covariance_copulaPsi_two_of_map_copulaPIT P hatom hP]

end TuckedSheet

end EmpiricalProcess
