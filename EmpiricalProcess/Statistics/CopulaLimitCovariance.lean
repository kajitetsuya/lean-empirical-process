/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaMapPiEmpirical
import EmpiricalProcess.Statistics.IndependenceBootstrapZ

/-!
# The limit of the empirical copula process as `𝔾_P ψ_u` (Example 3.10.31)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.4, Example 3.10.31 (p. 538): for `d = 2` the limit of `√n(ℂ_n − C)` is `𝔾_C(ψ_{u,v})`,
the `C`-Brownian bridge indexed by
`ψ_{u,v}(x, y) = 1{x ≤ u, y ≤ v} − Ċ₁(u, v) 1{x ≤ u} − Ċ₂(u, v) 1{y ≤ v}` (after the
probability integral transform); for the independence copula it is the "completely tucked"
Brownian sheet, with covariance `(s ∧ u − su)(t ∧ v − tv)`. This file works in the original
scale: `𝔾_P(ψ_u)` with `ψ_u(x) = 1{x ≤ F⁻¹(u)} − Σ_i Ċ_i(u) 1{x_i ≤ F_i⁻¹(u_i)}`,
`u ∈ (0, 1)^ι`.

`weakConv_empiricalCopulaPi` (`Statistics/CopulaMapPiEmpirical.lean`) gives the limit as the
image `L ∘ φ'_H⁻¹` of the limit `L` of `√n(ℍ_n − H)` under the derivative `copulaDerivPi`. This
file identifies that image through its finite-dimensional marginals: centered normal with
covariance `cov_P(ψ_{u_j}, ψ_{u_l})`.

## Main declarations

* `copulaPsi`: the function `ψ_u` (quantiles `F_i⁻¹ = ordQuantile (erealMargCdf P i)` on `ℝ̄`).
* `map_coordVec_copulaDerivPi_lInfPrecomp`: for any law `ν` on `ℓ^∞` of the orthant indicators
  with the Brownian-bridge marginals, the marginals of `ν ∘ Ψ⁻¹ ∘ φ'_H⁻¹` are
  `N(0, (cov_P(ψ_{u_j}, ψ_{u_l}))_{jl})`.
* `weakConv_empiricalCopulaPi_gaussian`: **Example 3.10.31 in dimension `d`, with the limit
  identified**: `√n(ℂ_n − C) ⇝ 𝔾_P ψ`, a tight law with these Gaussian marginals.
* `covariance_copulaPsi_unifCubePi_two` and `weakConv_empiricalCopulaPi_unifCubePi_two_gaussian`:
  for the uniform law on `[0, 1]²` (independence copula `C(s, t) = st`) the covariance is
  `(s ∧ u − su)(t ∧ v − tv)` (p. 538); `ordQuantile_erealMargCdf_unifCubePi` (the uniform
  marginal quantile at `u ∈ (0, 1)` is `u`).

## Deviations

* The book states the limit for `d = 2`; here the dimension is any finite index type `ι`, under
  the hypotheses of `weakConv_empiricalCopulaPi` (whose deviations from the book, such as the
  bound `|Ċ_i| ≤ M` and continuity of `C` on the closed cube, carry over).
* "The limit is `𝔾_P ψ_u`" is stated as: the limit law is tight and its finite-dimensional
  marginals are centered normal with covariance `cov_P(ψ_{u_j}, ψ_{u_l})`; that a tight Borel law
  on `ℓ^∞` is determined by these marginals, and that this limit is the one of
  `weakConv_empiricalCopulaPi` (uniqueness of weak limits), are not restated here. The quantiles
  are those on `ℝ̄` (`ordQuantile (erealMargCdf P i)`), as in `copulaDerivPi`.
* The book's `ψ_{u,v}` is in the probability-integral-transform scale under `𝔾_C`; the
  original-scale `ψ_u` under `𝔾_P` used here has the same covariance when the marginals are
  atomless (`ψ_u(X) = ψ_{u,v}(F(X))` almost surely). This identity is not formalized.
* The tucked-sheet covariance is proved for `P` uniform on `[0, 1]²`; for other laws with the
  independence copula it would follow from the identity above.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal BoundedContinuousFunction Matrix

section CopulaPsi

variable {ι : Type*} [Fintype ι]

/-- **The index function of the limit** of the empirical copula process (Example 3.10.31,
p. 538): `ψ_u(x) = 1{x ≤ F⁻¹(u)} − Σ_i Ċ_i(u) 1{x_i ≤ F_i⁻¹(u_i)}` for `u ∈ (0, 1)^ι`, with the
left-continuous marginal quantiles `F_i⁻¹` on `ℝ̄` (`ordQuantile (erealMargCdf P i)`). -/
noncomputable def copulaPsi (P : Measure (ι → ℝ)) (Cd : ι → (ι → ℝ) → ℝ)
    (z : ι → Ioo (0 : ℝ) 1) (x : ι → ℝ) : ℝ :=
  (erealOrthant fun i => ordQuantile (erealMargCdf P i) (z i)).indicator 1 x -
    ∑ i, Cd i (fun j => (z j : ℝ)) *
      {y : ι → ℝ | (y i : EReal) ≤ ordQuantile (erealMargCdf P i) (z i)}.indicator 1 x

variable [DecidableEq ι]

/-- The orthant thresholds of `ψ_u`: `F⁻¹(u)` and `(⊤, …, F_i⁻¹(u_i), …, ⊤)`. -/
private noncomputable def psiThr (P : Measure (ι → ℝ)) (z : ι → Ioo (0 : ℝ) 1) :
    Option ι → ι → EReal :=
  fun o => o.elim (fun i => ordQuantile (erealMargCdf P i) (z i))
    fun i => update ⊤ i (ordQuantile (erealMargCdf P i) (z i))

/-- The coefficients of `ψ_u`: `1` and `−Ċ_i(u)`. -/
private noncomputable def psiCoef (Cd : ι → (ι → ℝ) → ℝ) (z : ι → Ioo (0 : ℝ) 1) :
    Option ι → ℝ :=
  fun o => o.elim 1 fun i => -Cd i fun j => (z j : ℝ)

private theorem sum_psiCoef (P : Measure (ι → ℝ)) (Cd : ι → (ι → ℝ) → ℝ)
    (z : ι → Ioo (0 : ℝ) 1) (G : (ι → EReal) → ℝ) :
    ∑ o, psiCoef Cd z o * G (psiThr P z o) =
      G (fun i => ordQuantile (erealMargCdf P i) (z i)) -
        ∑ i, Cd i (fun j => (z j : ℝ)) *
          G (update ⊤ i (ordQuantile (erealMargCdf P i) (z i))) := by
  simp [Fintype.sum_option, psiCoef, psiThr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem copulaPsi_eq_sum (P : Measure (ι → ℝ)) (Cd : ι → (ι → ℝ) → ℝ)
    (z : ι → Ioo (0 : ℝ) 1) (x : ι → ℝ) :
    copulaPsi P Cd z x =
      ∑ o, psiCoef Cd z o * (erealOrthant (psiThr P z o)).indicator 1 x := by
  rw [sum_psiCoef P Cd z fun s => (erealOrthant s).indicator 1 x, copulaPsi]
  simp only [erealOrthant_update_top]

/-- The orthant indicators entering `ψ_{u_1}, …, ψ_{u_m}`, indexed by `Fin k`. -/
private noncomputable def psiIdx (P : Measure (ι → ℝ)) {m : ℕ} (z : Fin m → ι → Ioo (0 : ℝ) 1)
    (r : Fin (Fintype.card (Fin m × Option ι))) : erealOrthantClass ι :=
  erealOrthantFn (psiThr P (z ((Fintype.equivFin _).symm r).1) ((Fintype.equivFin _).symm r).2)

/-- The coefficient matrix of `ψ_{u_1}, …, ψ_{u_m}` on the indicators `psiIdx`. -/
private noncomputable def psiMat (Cd : ι → (ι → ℝ) → ℝ) {m : ℕ}
    (z : Fin m → ι → Ioo (0 : ℝ) 1) :
    Matrix (Fin m) (Fin (Fintype.card (Fin m × Option ι))) ℝ :=
  Matrix.of fun j r => if ((Fintype.equivFin _).symm r).1 = j then
    psiCoef Cd (z j) ((Fintype.equivFin _).symm r).2 else 0

private theorem sum_psiMat (P : Measure (ι → ℝ)) (Cd : ι → (ι → ℝ) → ℝ) {m : ℕ}
    (z : Fin m → ι → Ioo (0 : ℝ) 1) (G : erealOrthantClass ι → ℝ) (j : Fin m) :
    ∑ r, psiMat Cd z j r * G (psiIdx P z r) =
      ∑ o, psiCoef Cd (z j) o * G (erealOrthantFn (psiThr P (z j) o)) := by
  rw [← (Fintype.equivFin (Fin m × Option ι)).sum_comp]
  simp only [psiMat, psiIdx, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · simp

omit [DecidableEq ι] in
private theorem memLp_two_of_mem_erealOrthantClass (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {f : (ι → ℝ) → ℝ} (hf : f ∈ erealOrthantClass ι) :
    MemLp f 2 P :=
  MemLp.of_bound (measurable_and_abs_le_one_of_mem_erealOrthantClass hf).1.aestronglyMeasurable
    1 (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      exact (measurable_and_abs_le_one_of_mem_erealOrthantClass hf).2 u)

/-- **The marginals of the limit of the empirical copula process** (Example 3.10.31, p. 538, in
dimension `d`): if `ν` is a law on `ℓ^∞` of the orthant indicators with the `P`-Brownian-bridge
marginals (as the limit in `weakConv_erealCdfPi_empirical`), then the image of `ν` under
`Ψ = lInfPrecomp erealOrthantFn` and the derivative `φ'_H = copulaDerivPi` has, at
`u_1, …, u_m ∈ (0, 1)^ι`, the marginal `N(0, (cov_P(ψ_{u_j}, ψ_{u_l}))_{jl})`. -/
theorem map_coordVec_copulaDerivPi_lInfPrecomp (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {Cd : ι → (ι → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ j, ∀ w ∈ piUnitCube ι, w j ∈ Ioo (0 : ℝ) 1 → |Cd j w| ≤ M)
    {ν : Measure (LInf (erealOrthantClass ι))} [IsProbabilityMeasure ν]
    (hν : ∀ k (φ : Fin k → erealOrthantClass ι) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ w, g (coordVec φ w) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : (ι → ℝ) → ℝ))))
    {m : ℕ} (z : Fin m → ι → Ioo (0 : ℝ) 1) :
    ((ν.map (lInfPrecomp erealOrthantFn)).map
        (copulaDerivPi (X := fun _ : ι => EReal) (erealMargCdf P) Cd)).map (coordVec z) =
      multivariateGaussian 0
        (Matrix.of fun j l => cov[copulaPsi P Cd (z j), copulaPsi P Cd (z l); P]) := by
  have h2 : ∀ f ∈ erealOrthantClass ι, MemLp f 2 P := fun f hf =>
    memLp_two_of_mem_erealOrthantClass P hf
  have hS := posSemidef_empiricalCovMatrix_canon h2 (psiIdx P z)
  have hνφ : ν.map (coordVec (psiIdx P z)) = multivariateGaussian 0
      (empiricalCovMatrix (canonLaw P) canonSample
        fun r => (psiIdx P z r : (ι → ℝ) → ℝ)) := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec _).aemeasurable g.continuous.aestronglyMeasurable]
    exact hν _ _ g
  have hD := continuous_copulaDerivPi (X := fun _ : ι => EReal) (F := erealMargCdf P) hM
  have hA : Continuous fun v : EuclideanSpace ℝ (Fin (Fintype.card (Fin m × Option ι))) =>
      (WithLp.toLp 2 (psiMat Cd z *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin m)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
  have hcomp : (coordVec z ∘ copulaDerivPi (X := fun _ : ι => EReal) (erealMargCdf P) Cd) ∘
      lInfPrecomp erealOrthantFn = (fun v => (WithLp.toLp 2 (psiMat Cd z *ᵥ v.ofLp) :
        EuclideanSpace ℝ (Fin m))) ∘ coordVec (psiIdx P z) := by
    funext w
    simp only [Function.comp_apply, coordVec, WithLp.ofLp_toLp]
    congr 1
    funext j
    rw [copulaDerivPi_apply hM]
    simp only [lInfPrecomp_apply, Matrix.mulVec, dotProduct]
    rw [sum_psiMat P Cd z (⇑w) j]
    exact (sum_psiCoef P Cd (z j) fun s => w (erealOrthantFn s)).symm
  rw [Measure.map_map (continuous_coordVec z).measurable hD.measurable,
    Measure.map_map ((continuous_coordVec z).comp hD).measurable
      (continuous_lInfPrecomp _).measurable, hcomp,
    ← Measure.map_map hA.measurable (continuous_coordVec _).measurable, hνφ,
    map_multivariateGaussian_mulVec hS]
  congr 1
  ext j l
  have hcov : ∀ r s, cov[(psiIdx P z r : (ι → ℝ) → ℝ) ∘ canonSample 0,
      (psiIdx P z s : (ι → ℝ) → ℝ) ∘ canonSample 0; canonLaw P] =
      cov[(psiIdx P z r : (ι → ℝ) → ℝ), (psiIdx P z s : (ι → ℝ) → ℝ); P] := by
    intro r s
    have := covariance_map (μ := canonLaw P) (Z := canonSample 0)
      (measurable_and_abs_le_one_of_mem_erealOrthantClass (psiIdx P z r).2).1.aestronglyMeasurable
      (measurable_and_abs_le_one_of_mem_erealOrthantClass (psiIdx P z s).2).1.aestronglyMeasurable
      (measurable_canonSample 0).aemeasurable
    rw [map_canonSample] at this
    exact this.symm
  have hψ : ∀ j, copulaPsi P Cd (z j) =
      fun x => ∑ r, psiMat Cd z j r * (psiIdx P z r : (ι → ℝ) → ℝ) x := by
    intro j
    funext x
    exact (copulaPsi_eq_sum P Cd (z j) x).trans
      (sum_psiMat P Cd z (fun f => (f : (ι → ℝ) → ℝ) x) j).symm
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, empiricalCovMatrix,
    hcov]
  rw [hψ, hψ, covariance_fun_sum_fun_sum
    (X := fun r x => psiMat Cd z j r * (psiIdx P z r : (ι → ℝ) → ℝ) x)
    (Y := fun s x => psiMat Cd z l s * (psiIdx P z s : (ι → ℝ) → ℝ) x)
    (fun r => (h2 _ (psiIdx P z r).2).const_mul _)
    (fun s => (h2 _ (psiIdx P z s).2).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

variable {C : (ι → ℝ) → ℝ} {Cd : ι → (ι → ℝ) → ℝ} {M : ℝ}

/-- **Example 3.10.31 in dimension `d`, with the limit identified as `𝔾_P ψ_u`** (vdV&W (2023),
p. 538, with Problem 3.10.17, p. 548): under the hypotheses of `weakConv_empiricalCopulaPi`,
`φ(H) = C` on `(0, 1)^ι` and `√n(ℂ_n − C) ⇝ 𝔾` in `ℓ^∞((0, 1)^ι)` for a tight law `𝔾` whose
finite-dimensional marginals at `u_1, …, u_m` are `N(0, (cov_P(ψ_{u_j}, ψ_{u_l}))_{jl})`, with
`ψ_u(x) = 1{x ≤ F⁻¹(u)} − Σ_i Ċ_i(u) 1{x_i ≤ F_i⁻¹(u_i)}` (`copulaPsi`). -/
theorem weakConv_empiricalCopulaPi_gaussian (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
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
        multivariateGaussian 0
          (Matrix.of fun j l => cov[copulaPsi P Cd (z j), copulaPsi P Cd (z l); P]) := by
  have hFc : ∀ i, Continuous (erealMargCdf P i) := fun i => continuous_erealMargCdf P i (hatom i)
  have hHC' : ∀ x : ι → EReal, erealCdfPi P x = C fun i => erealMargCdf P i (x i) :=
    erealCdfPi_eq_comp_of_Iic P hC hHC
  obtain ⟨L, ⟨ν, hν, hmarg, rfl⟩, hL, htight, hpath, hconv⟩ :=
    weakConv_erealCdfPi_empirical P hatom
  have hr : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hD := continuous_copulaDerivPi (X := fun _ : ι => EReal) (F := erealMargCdf P) hM
  refine ⟨copulaMapPi_apply_eq_copula (erealCdfPi_update_top P) hFc
    (erealCdfPi_mem_copulaDomainPi P) hHC', _,
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 hL,
    isTight_map_of_continuous htight hD,
    (weakConv_copulaMapPi (erealCdfPi_update_top P) hFc (erealMargCdf_mem_Icc P)
      (erealCdfPi_mem_copulaDomainPi P) hHC' hC hd hc hM hr
      (fun n ω => erealCdfPi_mem_copulaDomainPi _) hconv htight hpath).2,
    fun m z => map_coordVec_copulaDerivPi_lInfPrecomp P hM hmarg z⟩

end CopulaPsi

/-! ### The independence copula in dimension two: the completely tucked Brownian sheet -/

section UnifSquare

variable {ι : Type*} [Fintype ι]

private theorem erealMargCdf_unifCubePi_coe (i : ι) (t : ℝ) :
    erealMargCdf (unifCubePi ι) i (t : EReal) = unifUnitIcc.real (Iic t) := by
  classical
  have h := Measure.pi_map_eval (μ := fun _ : ι => unifUnitIcc) i
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h
  have hs : {u : ι → ℝ | (u i : EReal) ≤ (t : EReal)} = (fun u : ι → ℝ => u i) ⁻¹' Iic t := by
    ext u
    simp
  rw [erealMargCdf, hs, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
  exact congrArg (fun m : Measure ℝ => (m (Iic t)).toReal) h

private theorem le_real_Iic_unifUnitIcc_iff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ) :
    u ≤ unifUnitIcc.real (Iic t) ↔ u ≤ t := by
  rw [← cdf_eq_real]
  constructor
  · intro h
    by_contra ht
    rcases le_or_gt 0 t with h0 | h0
    · rw [cdf_unifUnitIcc ⟨h0, by linarith⟩] at h
      linarith
    · have h' := (cdf unifUnitIcc).mono h0.le
      rw [cdf_unifUnitIcc ⟨le_rfl, zero_le_one⟩] at h'
      linarith
  · intro h
    rcases le_or_gt t 1 with h1 | h1
    · rw [cdf_unifUnitIcc ⟨by linarith, h1⟩]
      exact h
    · have h' := (cdf unifUnitIcc).mono h1.le
      rw [cdf_unifUnitIcc ⟨zero_le_one, le_rfl⟩] at h'
      linarith

/-- The marginal quantiles of the uniform law on the cube are the identity on `(0, 1)`. -/
theorem ordQuantile_erealMargCdf_unifCubePi (i : ι) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ordQuantile (erealMargCdf (unifCubePi ι) i) u = (u : EReal) := by
  have hlevel : {t : EReal | u ≤ erealMargCdf (unifCubePi ι) i t} = Ici (u : EReal) := by
    ext t
    induction t using EReal.rec with
    | bot => simp [erealMargCdf_bot, not_le.mpr hu0]
    | top => simp [erealMargCdf_top, hu1.le]
    | coe t =>
      simp only [mem_ofPred_eq, mem_Ici, EReal.coe_le_coe_iff, erealMargCdf_unifCubePi_coe]
      exact le_real_Iic_unifUnitIcc_iff hu0 hu1 t
  change sInf {t : EReal | u ≤ erealMargCdf (unifCubePi ι) i t} = (u : EReal)
  rw [hlevel, csInf_Ici]

/-- The centered indicator `1{y ≤ s} − s`. -/
private noncomputable def unifPsiFactor (s y : ℝ) : ℝ := (Iic s).indicator 1 y - s

private theorem measurable_unifPsiFactor (s : ℝ) : Measurable (unifPsiFactor s) :=
  (measurable_one.indicator measurableSet_Iic).sub_const s

private theorem abs_unifPsiFactor_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    |unifPsiFactor s y| ≤ 1 := by
  unfold unifPsiFactor
  by_cases hy : y ≤ s
  · rw [indicator_of_mem (mem_Iic.2 hy)]
    rw [abs_le]
    constructor <;> simp <;> linarith [hs.1, hs.2]
  · rw [indicator_of_notMem (fun h => hy (mem_Iic.1 h))]
    rw [abs_le]
    constructor <;> simp <;> linarith [hs.1, hs.2]

private theorem integrable_indicator_Iic_unif (c : ℝ) :
    Integrable ((Iic c).indicator (1 : ℝ → ℝ)) unifUnitIcc :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Iic

private theorem integral_unifPsiFactor {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ y, unifPsiFactor s y ∂unifUnitIcc = 0 := by
  unfold unifPsiFactor
  rw [integral_sub (integrable_indicator_Iic_unif s) (integrable_const s),
    integral_indicator_one measurableSet_Iic, integral_const, ← cdf_eq_real, cdf_unifUnitIcc hs]
  simp

private theorem integral_unifPsiFactor_mul {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ y, unifPsiFactor s y * unifPsiFactor u y ∂unifUnitIcc = min s u - s * u := by
  have hpt : ∀ y, unifPsiFactor s y * unifPsiFactor u y =
      (Iic (min s u)).indicator 1 y -
        (u * (Iic s).indicator 1 y + s * (Iic u).indicator 1 y) + s * u := by
    intro y
    simp only [unifPsiFactor, indicator_apply, mem_Iic, le_min_iff, Pi.one_apply]
    by_cases h1 : y ≤ s <;> by_cases h2 : y ≤ u <;> simp [h1, h2] <;> ring
  simp_rw [hpt]
  have hI := integrable_indicator_Iic_unif
  have i1 : Integrable (fun y => u * (Iic s).indicator (1 : ℝ → ℝ) y) unifUnitIcc :=
    (hI s).const_mul u
  have i2 : Integrable (fun y => s * (Iic u).indicator (1 : ℝ → ℝ) y) unifUnitIcc :=
    (hI u).const_mul s
  have i12 : Integrable (fun y => u * (Iic s).indicator (1 : ℝ → ℝ) y +
      s * (Iic u).indicator (1 : ℝ → ℝ) y) unifUnitIcc := i1.add i2
  have i3 : Integrable (fun y => (Iic (min s u)).indicator (1 : ℝ → ℝ) y -
      (u * (Iic s).indicator (1 : ℝ → ℝ) y + s * (Iic u).indicator (1 : ℝ → ℝ) y))
      unifUnitIcc := (hI _).sub i12
  rw [integral_add i3 (integrable_const _), integral_sub (hI _) i12, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Iic,
    integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Iic,
    integral_const, ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real, cdf_unifUnitIcc hs,
    cdf_unifUnitIcc hu, cdf_unifUnitIcc ⟨le_min hs.1 hu.1, (min_le_left _ _).trans hs.2⟩]
  simp
  ring

/-- `ψ_u` for the uniform law on `[0, 1]²` (independence copula, `Ċ_1(s, t) = t`,
`Ċ_2(s, t) = s`): `ψ_{(s, t)}(x) = (1{x_1 ≤ s} − s)(1{x_2 ≤ t} − t) − st`. -/
private theorem copulaPsi_unifCubePi_two (z : Fin 2 → Ioo (0 : ℝ) 1) (x : Fin 2 → ℝ) :
    copulaPsi (unifCubePi (Fin 2)) (fun i w => ∏ j ∈ Finset.univ \ {i}, w j) z x =
      unifPsiFactor (z 0) (x 0) * unifPsiFactor (z 1) (x 1) - (z 0 : ℝ) * z 1 := by
  have hq : ∀ i, ordQuantile (erealMargCdf (unifCubePi (Fin 2)) i) (z i) =
      ((z i : ℝ) : EReal) := fun i =>
    ordQuantile_erealMargCdf_unifCubePi i (z i).2.1 (z i).2.2
  have h0 : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by decide
  have h1 : (Finset.univ \ {1} : Finset (Fin 2)) = {0} := by decide
  simp only [copulaPsi, hq, erealOrthant_coe, Fin.sum_univ_two, unifPsiFactor,
    EReal.coe_le_coe_iff, h0, h1, Finset.prod_singleton]
  by_cases ha : x 0 ≤ z 0 <;> by_cases hb : x 1 ≤ z 1 <;>
    simp [Pi.le_def, Fin.forall_fin_two, ha, hb] <;> ring

private theorem integrable_unifPsiProd (z : Fin 2 → Ioo (0 : ℝ) 1) :
    Integrable (fun x : Fin 2 → ℝ => ∏ i, unifPsiFactor (z i) (x i)) (unifCubePi (Fin 2)) := by
  refine Integrable.of_bound (Finset.measurable_prod _ fun i _ =>
    (measurable_unifPsiFactor _).comp (measurable_pi_apply i)).aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
    fun i _ => abs_unifPsiFactor_le (Ioo_subset_Icc_self (z i).2) _

/-- **The covariance of the completely tucked Brownian sheet** (Example 3.10.31, p. 538): for the
uniform law on `[0, 1]²` (independence copula `C(s, t) = st`, `Ċ_1(s, t) = t`, `Ċ_2(s, t) = s`),
`cov(ψ_{(s, t)}, ψ_{(u, v)}) = (s ∧ u − su)(t ∧ v − tv)`. -/
theorem covariance_copulaPsi_unifCubePi_two (a b : Fin 2 → Ioo (0 : ℝ) 1) :
    cov[copulaPsi (unifCubePi (Fin 2)) (fun i w => ∏ j ∈ Finset.univ \ {i}, w j) a,
      copulaPsi (unifCubePi (Fin 2)) (fun i w => ∏ j ∈ Finset.univ \ {i}, w j) b;
      unifCubePi (Fin 2)] =
      (min (a 0 : ℝ) (b 0) - a 0 * b 0) * (min (a 1 : ℝ) (b 1) - a 1 * b 1) := by
  have hψ : ∀ z : Fin 2 → Ioo (0 : ℝ) 1,
      copulaPsi (unifCubePi (Fin 2)) (fun i w => ∏ j ∈ Finset.univ \ {i}, w j) z =
        fun x => (∏ i, unifPsiFactor (z i) (x i)) - (z 0 : ℝ) * z 1 := by
    intro z
    funext x
    rw [copulaPsi_unifCubePi_two, Fin.prod_univ_two]
  have hmean : ∀ z : Fin 2 → Ioo (0 : ℝ) 1,
      ∫ x, ∏ i, unifPsiFactor (z i) (x i) ∂unifCubePi (Fin 2) = 0 := by
    intro z
    rw [integral_fintype_prod_eq_prod (fun i y => unifPsiFactor (z i) y), Fin.prod_univ_two,
      integral_unifPsiFactor (Ioo_subset_Icc_self (z 0).2), zero_mul]
  rw [hψ, hψ, covariance_sub_const_left (integrable_unifPsiProd a),
    covariance_sub_const_right (integrable_unifPsiProd b), covariance, hmean, hmean]
  simp only [sub_zero, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (fun i y => unifPsiFactor (a i) y * unifPsiFactor (b i) y), Fin.prod_univ_two,
    integral_unifPsiFactor_mul (Ioo_subset_Icc_self (a 0).2) (Ioo_subset_Icc_self (b 0).2),
    integral_unifPsiFactor_mul (Ioo_subset_Icc_self (a 1).2) (Ioo_subset_Icc_self (b 1).2)]

omit [Fintype ι] in
private theorem hasDerivAt_prod_update' [Fintype ι] [DecidableEq ι] (i : ι) (w : ι → ℝ)
    (s : ℝ) :
    HasDerivAt (fun s => ∏ j, update w i s j) (∏ j ∈ Finset.univ \ {i}, update w i s j) s := by
  have e1 : (fun s => ∏ j, update w i s j) = fun s => s * ∏ j ∈ Finset.univ \ {i}, w j := by
    funext s
    exact Finset.prod_update_of_mem (Finset.mem_univ i) w s
  have e2 : ∏ j ∈ Finset.univ \ {i}, update w i s j = ∏ j ∈ Finset.univ \ {i}, w j :=
    Finset.prod_update_of_notMem (by simp) w s
  rw [e1, e2]
  simpa using (hasDerivAt_id s).mul_const (∏ j ∈ Finset.univ \ {i}, w j)

/-- **The completely tucked Brownian sheet** (Example 3.10.31, p. 538): for i.i.d. observations
uniform on `[0, 1]²` (independence copula), `√n(ℂ_n − C) ⇝ 𝔾` in `ℓ^∞((0, 1)²)` for a tight law
whose finite-dimensional marginals are centered normal with
`cov(𝔾(s, t), 𝔾(u, v)) = (s ∧ u − su)(t ∧ v − tv)`. -/
theorem weakConv_empiricalCopulaPi_unifCubePi_two_gaussian :
    ∃ G : Measure (LInf (Fin 2 → Ioo (0 : ℝ) 1)), IsProbabilityMeasure G ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf (Fin 2 → Ioo (0 : ℝ) 1)), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ G K) ∧
      WeakConv (fun _ : ℕ => canonLaw (unifCubePi (Fin 2)))
        (fun n ω => Real.sqrt n •
          (copulaMapPi (X := fun _ : Fin 2 => EReal)
              (erealCdfPi (empiricalMeasureOr (unifCubePi (Fin 2)) n ω)) -
            copulaMapPi (X := fun _ : Fin 2 => EReal) (erealCdfPi (unifCubePi (Fin 2)))))
        atTop G ∧
      ∀ m (z : Fin m → Fin 2 → Ioo (0 : ℝ) 1), G.map (coordVec z) =
        multivariateGaussian 0 (Matrix.of fun j l =>
          (min (z j 0 : ℝ) (z l 0) - z j 0 * z l 0) *
            (min (z j 1 : ℝ) (z l 1) - z j 1 * z l 1)) := by
  have hb : ∀ i, ∀ w ∈ piUnitCube (Fin 2), w i ∈ Ioo (0 : ℝ) 1 →
      |∏ j ∈ Finset.univ \ {i}, w j| ≤ 1 := fun i w hw _ => by
    have hw' := mem_piUnitCube.1 hw
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (hw' j).1)]
    exact Finset.prod_le_one₀ (fun j _ => (hw' j).1) fun j _ => (hw' j).2
  obtain ⟨-, G, hG, htight, hconv, hmarg⟩ :=
    weakConv_empiricalCopulaPi_gaussian (C := fun w => ∏ j, w j) (M := 1)
      (unifCubePi (Fin 2)) unifCubePi_coord_eq unifCubePi_Iic
      (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn
      (fun i w _ s _ => hasDerivAt_prod_update' i w s)
      (fun _ => (continuous_finsetProd _ fun j _ => continuous_apply j).continuousOn) hb
  refine ⟨G, hG, htight, hconv, fun m z => ?_⟩
  rw [hmarg m z]
  simp only [covariance_copulaPsi_unifCubePi_two]

end UnifSquare

end EmpiricalProcess
