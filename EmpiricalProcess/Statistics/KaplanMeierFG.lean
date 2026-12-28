/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KaplanMeierSurvival
import EmpiricalProcess.Statistics.DeltaMethodExamplesStopped

/-!
# Kaplan–Meier in terms of `F` and `G`, the strict tie convention, and a trimming variance

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Example 3.10.20 (the censoring scheme, p. 529), Example 3.10.33 (Kaplan–Meier, p. 540) and the
trimmed mean of p. 543, continuing
`Statistics/KaplanMeierSurvival.lean`, `Statistics/DeltaMethodExamplesCovKM.lean`,
`Statistics/KaplanMeierLimit.lean` and `Statistics/DeltaMethodExamplesStopped.lean`.

## Setting and notation

`T ∼ F` and `C ∼ G` are independent real random variables with arbitrary laws on `ℝ` (atoms
allowed). `F(x) = cdf F x`, `1 − F(x) = F(x, ∞)`, `1 − F(x−) = F[x, ∞)`, and likewise for `G`.
`censLaw F G` is the law of `(Z, Δ) = (T ∧ C, 1{T ≤ C})` (`Statistics/KaplanMeierSurvival.lean`),
`H̄(s) = P(Z ≥ s)`, `ν_τ` is the Stieltjes measure of `H^{uc}(· ∧ τ)`, `Λ` is the Nelson–Aalen map
of the population pair stopped at `τ`, `ΔΛ` its jumps and `S = φ(−Λ)`. Throughout,
`F[τ, ∞) > 0` and `G[τ, ∞) > 0`, i.e. `H̄(τ) > 0`.

## Main declarations

* **The Kaplan–Meier influence function in `F` and `G`.** `kmInflFG F G τ t`:
  `κ_t(z, δ) = −(1 − F(t ∧ τ)) [δ 1{z ≤ t ∧ τ} / ((1 − F(z))(1 − G(z−)))
    − ∫_{(−∞, z ∧ t ∧ τ]} dF(u) / ((1 − F(u))(1 − F(u−))(1 − G(u−)))]`
  (with `1/0 = 0`). The atom weights are those of `kmInfl`/`kmWeight`
  (`Statistics/DeltaMethodExamplesCovKM.lean`): the jump term carries
  `1/((1 − ΔΛ(z)) H̄(z)) = 1/(F(z, ∞) G[z, ∞))`, so it has `1 − F(z)`, not `1 − F(z−)`.
  `kmWeight_censLaw` (`1/(1 − ΔΛ(u)) = F[u, ∞)/F(u, ∞)` for `u ≤ τ`),
  `naInflW_kmWeight_jump_censLaw`, `naInflW_kmWeight_comp_censLaw` and **`kmInfl_censLaw`**:
  `kmInfl (censLaw F G) τ t = kmInflFG F G τ t` pointwise. Consequences:
  `prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair_censLaw` (the derivative of the Kaplan–Meier
  map at the population pair, `φ'_{−Λ_F}(−Λ')`, applied to the empirical pair is
  `n⁻¹ Σ_i κ_t(Z_i, Δ_i)` with `κ_t` in `F`, `G` form), `integral_kmInflFG`, `memLp_kmInflFG`,
  `covariance_kmInflFG` (`cov(κ_s, κ_t) = (1 − F(s ∧ τ))(1 − F(t ∧ τ))
    ∫_{(−∞, s ∧ t ∧ τ]} dF/((1 − F)(1 − F_−)(1 − G_−))`),
  and **`weakConv_kaplanMeier_censLaw_marginals_kmInflFG`**: the finite-dimensional laws of the
  Kaplan–Meier limit are `N(0, (cov(κ_{t_j}, κ_{t_l}))_{jl})`.
* **The strict tie convention.** `censObsStrict` (`(t, c) ↦ (t ∧ c, 1{t < c})`), its law
  `censLawStrict F G`, `map_censObsStrict_of_indepFun`; the risk set is unchanged,
  `censLawStrict_real_censRiskSet` (`H̄(s) = F[s, ∞) G[s, ∞)`), while the uncensored
  subdistribution becomes `censLawStrict_prod_true`, `censLawStrict_real_prod_true`,
  `censSubdist_censLawStrict` (`dH^{uc} = G(s, ∞) dF(s) = (1 − G(s)) dF(s)`),
  `censUncMeasure_censLawStrict`, `setIntegral_censUncMeasure_censLawStrict`. **What the
  Kaplan–Meier map identifies**: `censStrictHazard F G τ`
  (`Λ*(t) = ∫_{(−∞, t ∧ τ]} G(s, ∞) dF(s) / (F[s, ∞) G[s, ∞))
    = ∫_{(−∞, t ∧ τ]} (1 − G{s}/G[s, ∞)) dF(s)/F[s, ∞)`, `censStrictHazard_apply_eq_hazard`;
  this is `∫ (1 − ΔΛ_G) dΛ_F`), `nelsonAalenMap_censPair_censLawStrict`
  (`Λ = Λ*`) and `kaplanMeierMap_censPair_censLawStrict` (`φ(−Λ) = φ(−Λ*)`). `Λ*` differs from
  the hazard `Λ_F` exactly by the factor `1 − ΔΛ_G` at common atoms.
* **Agreement without ties.** `censTieProb` (`P(T = C) = (F ⊗ G){t = c} = ∫ G{x} dF(x)`),
  `censTieProb_eq_zero_of_noCommonAtoms`, `censLawStrict_eq_censLaw` (if `P(T = C) = 0` the two
  conventions give the same law of `(Z, Δ)`), `censStrictHazard_eq_stoppedHazard` and
  `kaplanMeierMap_censPair_censLawStrict_apply` (`φ(−Λ*)(t) = 1 − F(t ∧ τ)`), in particular when
  `F` and `G` have no common atoms.
* **A concrete difference.** For `T ∼ (δ₀ + δ₁)/2`, `C ≡ 1`, `τ = 1`:
  `censLawStrict_twoPoint` (the strict law equals `censLaw` of `T' ∼ (δ₀ + δ₂)/2`, `C ≡ 1`),
  `kaplanMeierMap_censLawStrict_twoPoint_one` (`φ(−Λ*)(1) = 1/2`), against
  `kaplanMeierMap_censLaw_twoPoint_one` (`φ(−Λ)(1) = 1 − F(1) = 0`) under `Δ = 1{T ≤ C}`,
  summarized in `kaplanMeierMap_twoPoint_strict_ne`.
* **The trimming example variance.** For the uniform law on `[−1/2, 1/2]` with `α = 1/4`:
  `trimExample_trimMeanInfl_eq_indicator`, `integral_trimExample_trimMeanInfl` and
  **`variance_trimExample_trimMeanInfl`**: `var IF(X) = 1/8`, the asymptotic variance of the
  midpoint of the two quartiles (`IF = −1/2, 0, 1/2` with probabilities `1/4, 1/2, 1/4`).

## Method

Under `censLaw F G`, `H̄(u) = F[u, ∞) G[u, ∞)`, `dν_τ = 1_{(−∞, τ]} G[·, ∞) dF` and
`1 − ΔΛ(u) = F(u, ∞)/F[u, ∞)` (`Statistics/KaplanMeierSurvival.lean`); substituting these into
the weighted Nelson–Aalen influence function with weight `1/(1 − ΔΛ)` cancels `G[u, ∞)` once in
the compensator and gives the formula, with the case `F(u, ∞) = 0` (possible only at `u = τ`)
handled by `1/0 = 0` on both sides. The covariance and the limit theorem then follow from
`covariance_kmInfl`, `greenwoodInt_censLaw` and `weakConv_kaplanMeier_censLaw_marginals`. Under
the strict convention the computations of `Statistics/KaplanMeierSurvival.lean` go through with
the section `{c : t < c} = (t, ∞)` in place of `[t, ∞)`. The two observation maps agree off the
diagonal `{t = c}`, which gives the agreement theorem; the atoms of `G` are countable, which gives
the no-common-atoms corollary. The concrete example rests on the observation that, with `C ≡ 1`,
the strict convention turns the tie at `1` into a censoring, which is what `T' = 2` produces under
the usual convention.

## Deviations from the book and generality

* As in `Statistics/KaplanMeierSurvival.lean`, `F` and `G` are arbitrary laws on `ℝ` (the book:
  on `[0, ∞)`), and only `H̄(τ) > 0` is assumed (the book: `H(τ) < 1`, p. 530, used in
  Example 3.10.33). The
  book does not write the influence function of Example 3.10.33 in terms of `F` and `G`; the
  formula here is the standard one with the atom weights `1 − ΔΛ` made explicit.
* The book uses `Δ = 1{T ≤ C}` (Example 3.10.20, p. 529) and does not discuss the strict
  convention; it is included here to record exactly where the identification `φ(−Λ) = 1 − F`
  uses the tie convention.
* The trimming variance is computed for the uniform example of
  `Statistics/DeltaMethodExamplesStopped.lean`, which is not in the book. The book (p. 543) gives
  the limit covariance of the trimming map `R_{ℙ_n}`; it gives no variance for the trimmed mean
  `T(P)`.

## Open items

* The strict-convention limit `φ(−Λ*)` is identified as a product integral of `Λ*` but not as the
  survival function of an explicit law when `F` and `G` share atoms.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped ENNReal

/-! ### The Kaplan–Meier influence function in terms of `F` and `G` -/

section InfluenceFG

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {τ : ℝ}

/-- **The Kaplan–Meier influence function under independent censoring, in terms of `F` and `G`**:
`κ_t(z, δ) = −(1 − F(t ∧ τ)) [δ 1{z ≤ t ∧ τ} / ((1 − F(z))(1 − G(z−)))
  − ∫_{(−∞, z ∧ t ∧ τ]} dF(u) / ((1 − F(u))(1 − F(u−))(1 − G(u−)))]`, with `1/0 = 0`. -/
noncomputable def kmInflFG (F G : Measure ℝ) (τ t : ℝ) (x : ℝ × Bool) : ℝ :=
  -(1 - cdf F (min t τ)) *
    ((if x.2 = true ∧ x.1 ≤ min t τ then (F.real (Ioi x.1) * G.real (Ici x.1))⁻¹ else 0) -
      ∫ u in Iic (min (min x.1 t) τ), (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F)

/-- The Kaplan–Meier weight under independent censoring: `1/(1 − ΔΛ(u)) = F[u, ∞)/F(u, ∞)` for
`u ≤ τ` (both sides `0` if `F(u, ∞) = 0`). -/
theorem kmWeight_censLaw (hτ : 0 < (censLaw F G).real (censRiskSet τ)) {u : ℝ} (hu : u ≤ τ) :
    kmWeight (censLaw F G) τ u = F.real (Ici u) / F.real (Ioi u) := by
  have hFu : 0 < F.real (Ici u) :=
    (pos_of_censLaw_pos hτ).1.trans_le (antitone_measureReal_Ici F hu)
  have hI := measureReal_Ici_eq_add F u
  have h1 : 1 - F.real {u} / F.real (Ici u) = F.real (Ioi u) / F.real (Ici u) := by
    rw [hI] at hFu ⊢
    field_simp
    ring
  rw [kmWeight, naJump_censLaw hτ hu, h1, inv_div]

/-- The jump term: `w(z)/H̄(z) = 1/((1 − F(z))(1 − G(z−)))` for `z ≤ τ`. -/
theorem naInflW_kmWeight_jump_censLaw (hτ : 0 < (censLaw F G).real (censRiskSet τ)) {z : ℝ}
    (hz : z ≤ τ) :
    kmWeight (censLaw F G) τ z * ((censPair (censLaw F G) τ).2 z)⁻¹ =
      (F.real (Ioi z) * G.real (Ici z))⁻¹ := by
  obtain ⟨hF, hG⟩ := pos_of_censLaw_pos hτ
  have hFz : 0 < F.real (Ici z) := hF.trans_le (antitone_measureReal_Ici F hz)
  have hGz : 0 < G.real (Ici z) := hG.trans_le (antitone_measureReal_Ici G hz)
  rw [kmWeight_censLaw hτ hz, censPair_snd_apply, min_eq_left hz, censLaw_real_censRiskSet]
  by_cases hb : F.real (Ioi z) = 0
  · simp [hb]
  · field_simp

/-- The compensator term:
`∫_{(−∞, t]} 1{u ∧ τ ≤ z} w(u)/H̄(u ∧ τ)² dν_τ(u)
  = ∫_{(−∞, z ∧ t ∧ τ]} dF(u) / ((1 − F(u))(1 − F(u−))(1 − G(u−)))`. -/
theorem naInflW_kmWeight_comp_censLaw (hτ : 0 < (censLaw F G).real (censRiskSet τ))
    (t z : ℝ) :
    ∫ u in Iic t, (if min u τ ≤ z then (1 : ℝ) else 0) *
        (kmWeight (censLaw F G) τ u * (((censPair (censLaw F G) τ).2 u) ^ 2)⁻¹)
        ∂censUncMeasure (censLaw F G) τ =
      ∫ u in Iic (min (min z t) τ), (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F := by
  obtain ⟨hF, hG⟩ := pos_of_censLaw_pos hτ
  rw [setIntegral_censUncMeasure_censLaw]
  have e : Iic (min (min z t) τ) = Iic (min t τ) ∩ Iic z := by
    ext u
    simp only [mem_Iic, mem_inter_iff, le_min_iff]
    tauto
  rw [e, ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
  have huτ : u ≤ τ := (mem_Iic.1 hu).trans (min_le_right _ _)
  have hFu : 0 < F.real (Ici u) := hF.trans_le (antitone_measureReal_Ici F huτ)
  have hGu : 0 < G.real (Ici u) := hG.trans_le (antitone_measureReal_Ici G huτ)
  rw [min_eq_left huτ, kmWeight_censLaw hτ huτ, censPair_snd_apply, min_eq_left huτ,
    censLaw_real_censRiskSet]
  by_cases hz : u ≤ z
  · simp only [hz, ↓reduceIte]
    rw [indicator_of_mem (mem_Iic.2 hz)]
    by_cases hb : F.real (Ioi u) = 0
    · simp [hb]
    · field_simp
  · simp only [hz, ↓reduceIte]
    rw [indicator_of_notMem (fun h => hz (mem_Iic.1 h))]
    simp

/-- **The Kaplan–Meier influence function in terms of `F` and `G`**: under independent censoring
with `H̄(τ) > 0`, `kmInfl (censLaw F G) τ t = kmInflFG F G τ t`, i.e.
`κ_t(z, δ) = −(1 − F(t ∧ τ)) [δ 1{z ≤ t ∧ τ} / ((1 − F(z))(1 − G(z−)))
  − ∫_{(−∞, z ∧ t ∧ τ]} dF / ((1 − F)(1 − F_−)(1 − G_−))]`. -/
theorem kmInfl_censLaw (hτ : 0 < (censLaw F G).real (censRiskSet τ)) (t : ℝ) (x : ℝ × Bool) :
    kmInfl (censLaw F G) τ t x = kmInflFG F G τ t x := by
  simp only [kmInfl, naInflW, kmInflFG]
  rw [kaplanMeierMap_censPair_censLaw_apply hτ, naInflW_kmWeight_comp_censLaw hτ]
  congr 2
  split_ifs with h
  · exact naInflW_kmWeight_jump_censLaw hτ (h.2.trans (min_le_right _ _))
  · rfl

theorem kmInfl_censLaw_eq (hτ : 0 < (censLaw F G).real (censRiskSet τ)) (t : ℝ) :
    kmInfl (censLaw F G) τ t = kmInflFG F G τ t :=
  funext (kmInfl_censLaw hτ t)

/-- **The Kaplan–Meier derivative at the population pair, applied to the empirical pair, in `F`
and `G` form**: `φ'_{−Λ_F}(−Λ'(H_n^{uc}, H̄_n))(t) = n⁻¹ Σ_i κ_t(Z_i, Δ_i)` with `κ_t = kmInflFG`,
provided `F(τ, ∞) > 0` or the empirical pair has `H̄_n(τ) = ΔH_n^{uc}(τ)` (which holds almost
surely, `ae_censEmpPair_snd_eq_jump`). -/
theorem prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair_censLaw
    (hτ : 0 < (censLaw F G).real (censRiskSet τ)) (n : ℕ) (ω : ℕ → ℝ × Bool)
    (hJ : F.real (Ioi τ) = 0 → (censEmpPair τ n ω).2 τ =
      rightLim (⇑(censEmpPair τ n ω).1) τ - leftLim (⇑(censEmpPair τ n ω).1) τ) (t : ℝ) :
    prodIntDeriv (-stoppedHazard F τ)
        (-nelsonAalenDeriv true (censPair (censLaw F G) τ).1 (censPair (censLaw F G) τ).2
          (censEmpPair τ n ω)) t =
      (n : ℝ)⁻¹ * ∑ i : Fin n, kmInflFG F G τ t (ω i) := by
  have hFτ : 0 < F.real (Ici τ) := (pos_of_censLaw_pos hτ).1
  have hJ' : naJump (censLaw F G) τ τ = 1 → (censEmpPair τ n ω).2 τ =
      rightLim (⇑(censEmpPair τ n ω).1) τ - leftLim (⇑(censEmpPair τ n ω).1) τ := fun h1 => by
    refine hJ ?_
    rw [naJump_censLaw hτ le_rfl, div_eq_one_iff_eq hFτ.ne'] at h1
    have hI := measureReal_Ici_eq_add F τ
    linarith
  rw [← nelsonAalenMap_censPair_censLaw hτ,
    prodIntDeriv_neg_nelsonAalenDeriv_censEmpPair hτ n ω hJ' t]
  simp only [kmInfl_censLaw hτ]

/-- The influence functions in `F`, `G` form are centered. -/
theorem integral_kmInflFG (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) (t : ℝ) :
    ∫ x, kmInflFG F G τ t x ∂censLaw F G = 0 := by
  have hτ := censLaw_pos hF hG
  rw [← kmInfl_censLaw_eq hτ, integral_kmInfl hτ]

theorem memLp_kmInflFG (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) (t : ℝ) :
    MemLp (kmInflFG F G τ t) 2 (censLaw F G) := by
  have hτ := censLaw_pos hF hG
  rw [← kmInfl_censLaw_eq hτ]
  exact memLp_kmInfl hτ t

/-- **The Greenwood covariance of the influence functions in `F`, `G` form**:
`cov(κ_s, κ_t) = (1 − F(s ∧ τ))(1 − F(t ∧ τ)) ∫_{(−∞, s ∧ t ∧ τ]} dF/((1 − F)(1 − F_−)(1 − G_−))`
(with `1/0 = 0`). -/
theorem covariance_kmInflFG (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) (s t : ℝ) :
    cov[kmInflFG F G τ s, kmInflFG F G τ t; censLaw F G] =
      (1 - cdf F (min s τ)) * (1 - cdf F (min t τ)) *
        ∫ u in Iic (min (min s t) τ), (F.real (Ioi u) * F.real (Ici u) * G.real (Ici u))⁻¹ ∂F := by
  have hτ := censLaw_pos hF hG
  rw [← kmInfl_censLaw_eq hτ, ← kmInfl_censLaw_eq hτ, covariance_kmInfl hτ,
    kaplanMeierMap_censPair_censLaw_apply hτ, kaplanMeierMap_censPair_censLaw_apply hτ,
    greenwoodInt_censLaw hτ]

end InfluenceFG

/-- **Example 3.10.33 under independent censoring, the limit law through the influence function
in `F`, `G` form**: for i.i.d. observations from `censLaw F G` with `F[τ, ∞) > 0` and
`G[τ, ∞) > 0`, there is a probability measure `L`, the weak limit of `√n(ℍ_n − ℍ)` for the
pair `ℍ = (H^{uc}, H̄)` stopped at `τ`, such that `√n(Ŝ_n − (1 − F(· ∧ τ)))` converges weakly in
`ℓ^∞(ℝ)` to the image of `L` under `h ↦ φ'_{−Λ_F}(−Λ'(h))`, whose finite-dimensional laws are
`N(0, (cov(κ_{t_j}, κ_{t_l}))_{jl})` for `κ_t = kmInflFG F G τ t`; by `covariance_kmInflFG`
these covariances are the Greenwood covariances in `F`, `G` form. -/
theorem weakConv_kaplanMeier_censLaw_marginals_kmInflFG [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (F G : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] {τ : ℝ} (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw F G))
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair (censLaw F G) τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw (censLaw F G))
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - linfOfFun fun t => 1 - cdf F (min t τ))) atTop
        (L.map fun h => prodIntDeriv (-stoppedHazard F τ)
          (-nelsonAalenDeriv true (censPair (censLaw F G) τ).1 (censPair (censLaw F G) τ).2 h)) ∧
      ∀ k (t : Fin k → ℝ),
        (L.map fun h => prodIntDeriv (-stoppedHazard F τ)
          (-nelsonAalenDeriv true (censPair (censLaw F G) τ).1 (censPair (censLaw F G) τ).2
            h)).map (coordVec t) =
          multivariateGaussian 0 (Matrix.of fun j l =>
            cov[kmInflFG F G τ (t j), kmInflFG F G τ (t l); censLaw F G]) := by
  obtain ⟨L, hL, hconv, hKM, hmarg⟩ := weakConv_kaplanMeier_censLaw_marginals F G hF hG
  refine ⟨L, hL, hconv, hKM, fun k t => ?_⟩
  rw [hmarg k t]
  congr 1
  ext j l
  rw [Matrix.of_apply, Matrix.of_apply, covariance_kmInflFG hF hG]

/-! ### The strict tie convention `Δ = 1{T < C}` -/

section Strict

/-- **The observation map with the strict tie convention**: `(t, c) ↦ (t ∧ c, 1{t < c})`; an
event time equal to the censoring time is observed as censored. -/
noncomputable def censObsStrict (p : ℝ × ℝ) : ℝ × Bool := (min p.1 p.2, decide (p.1 < p.2))

theorem measurable_censObsStrict : Measurable censObsStrict := by
  refine (measurable_fst.min measurable_snd).prodMk (measurable_to_countable' fun b => ?_)
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  cases b
  · convert hs.compl using 1
    ext p; simp
  · convert hs using 1
    ext p; simp

/-- **The law of `(Z, Δ) = (T ∧ C, 1{T < C})`** for independent `T ∼ F` and `C ∼ G`. -/
noncomputable def censLawStrict (F G : Measure ℝ) : Measure (ℝ × Bool) :=
  (F.prod G).map censObsStrict

variable (F G : Measure ℝ)

instance [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    IsProbabilityMeasure (censLawStrict F G) := by
  unfold censLawStrict; infer_instance

/-- For independent `T`, `C` with laws `F`, `G`, `(T ∧ C, 1{T < C})` has law `censLawStrict F G`. -/
theorem map_censObsStrict_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T C : Ω → ℝ} (hT : Measurable T) (hC : Measurable C)
    (hind : T ⟂ᵢ[μ] C) :
    μ.map (fun ω => censObsStrict (T ω, C ω)) = censLawStrict (μ.map T) (μ.map C) := by
  rw [censLawStrict,
    ← (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hC.aemeasurable).1 hind,
    Measure.map_map measurable_censObsStrict (hT.prodMk hC)]
  rfl

theorem censObsStrict_preimage_censRiskSet (s : ℝ) :
    censObsStrict ⁻¹' censRiskSet s = Ici s ×ˢ Ici s := by
  ext p
  simp only [censObsStrict, censRiskSet, mem_preimage, mem_prod, mem_Ici, mem_univ, and_true,
    le_min_iff]

/-- The at-risk function is the same under both conventions: `P(Z ≥ s) = F[s, ∞) G[s, ∞)`. -/
theorem censLawStrict_censRiskSet [SFinite F] [SFinite G] (s : ℝ) :
    censLawStrict F G (censRiskSet s) = F (Ici s) * G (Ici s) := by
  rw [censLawStrict, Measure.map_apply measurable_censObsStrict (measurableSet_censRiskSet s),
    censObsStrict_preimage_censRiskSet, Measure.prod_prod]

theorem censLawStrict_real_censRiskSet [SFinite F] [SFinite G] (s : ℝ) :
    (censLawStrict F G).real (censRiskSet s) = F.real (Ici s) * G.real (Ici s) := by
  simp only [measureReal_def, censLawStrict_censRiskSet, ENNReal.toReal_mul]

theorem censObsStrict_preimage_prod_true (E : Set ℝ) :
    censObsStrict ⁻¹' (E ×ˢ {true}) = {p : ℝ × ℝ | p.1 ∈ E ∧ p.1 < p.2} := by
  ext p
  by_cases h : p.1 < p.2
  · simp [censObsStrict, h, min_eq_left h.le]
  · simp [censObsStrict, h]

/-- **The uncensored subdistribution under the strict convention**:
`P(Z ∈ E, Δ = 1) = ∫_E G(x, ∞) dF(x)`, i.e. `dH^{uc} = (1 − G(s)) dF`. -/
theorem censLawStrict_prod_true [SFinite F] [SFinite G] {E : Set ℝ} (hE : MeasurableSet E) :
    censLawStrict F G (E ×ˢ {true}) = ∫⁻ x in E, G (Ioi x) ∂F := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ E ∧ p.1 < p.2} :=
    (measurable_fst hE).inter (measurableSet_lt measurable_fst measurable_snd)
  rw [censLawStrict,
    Measure.map_apply measurable_censObsStrict (hE.prod (measurableSet_singleton true)),
    censObsStrict_preimage_prod_true, Measure.prod_apply hS, ← lintegral_indicator hE]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
    congr 1
    ext c
    simp [hx]
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ E ∧ p.1 < p.2} = ∅ := by
      ext c; simp [hx]
    rw [this, measure_empty]

theorem measurable_measureReal_Ioi (G : Measure ℝ) [IsFiniteMeasure G] :
    Measurable fun x => G.real (Ioi x) :=
  (show Antitone fun x => G.real (Ioi x) from
    fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)).measurable

theorem censLawStrict_real_prod_true [SFinite F] [IsFiniteMeasure G] {E : Set ℝ}
    (hE : MeasurableSet E) :
    (censLawStrict F G).real (E ×ˢ {true}) = ∫ x in E, G.real (Ioi x) ∂F := by
  rw [measureReal_def, censLawStrict_prod_true F G hE,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg)
      (measurable_measureReal_Ioi G).aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun x => (ofReal_measureReal).symm

/-- `H^{uc}(t) = P(Z ≤ t, Δ = 1) = ∫_{(−∞, t]} (1 − G(s)) dF(s)` under the strict convention. -/
theorem censSubdist_censLawStrict [IsProbabilityMeasure F] [IsProbabilityMeasure G] (t : ℝ) :
    censSubdist (censLawStrict F G) t = ∫ x in Iic t, G.real (Ioi x) ∂F := by
  rw [coe_censSubdist]
  exact censLawStrict_real_prod_true F G measurableSet_Iic

/-- `ν_τ = 1_{(−∞, τ]} G(·, ∞) · F` under the strict convention. -/
theorem censUncMeasure_censLawStrict [SFinite F] [IsFiniteMeasure G] (τ : ℝ) :
    censUncMeasure (censLawStrict F G) τ =
      (F.restrict (Iic τ)).withDensity fun x => ENNReal.ofReal (G.real (Ioi x)) := by
  ext E hE
  rw [censUncMeasure, Measure.map_apply measurable_fst hE,
    Measure.restrict_apply (measurable_fst hE), withDensity_apply _ hE,
    Measure.restrict_restrict hE]
  have e : Prod.fst ⁻¹' E ∩ censUncSet τ = (E ∩ Iic τ) ×ˢ {true} := by
    ext x; simp [censUncSet, and_assoc]
  rw [e, censLawStrict_prod_true F G (hE.inter measurableSet_Iic)]
  exact setLIntegral_congr_fun (hE.inter measurableSet_Iic) fun x _ => (ofReal_measureReal).symm

variable {F G}

theorem setIntegral_censUncMeasure_censLawStrict [SFinite F] [IsFiniteMeasure G] {τ : ℝ}
    (t : ℝ) (f : ℝ → ℝ) :
    ∫ u in Iic t, f u ∂censUncMeasure (censLawStrict F G) τ =
      ∫ u in Iic (min t τ), G.real (Ioi u) * f u ∂F := by
  rw [censUncMeasure_censLawStrict, setIntegral_withDensity_eq_setIntegral_toReal_smul' _
      (measurable_measureReal_Ioi G).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ => ?_
  rw [ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul]

variable [IsProbabilityMeasure F] [IsProbabilityMeasure G] {τ : ℝ}

theorem censLawStrict_pos (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) :
    0 < (censLawStrict F G).real (censRiskSet τ) := by
  rw [censLawStrict_real_censRiskSet]; exact mul_pos hF hG

theorem pos_of_censLawStrict_pos (hτ : 0 < (censLawStrict F G).real (censRiskSet τ)) :
    0 < F.real (Ici τ) ∧ 0 < G.real (Ici τ) := by
  rw [censLawStrict_real_censRiskSet, ← censLaw_real_censRiskSet] at hτ
  exact pos_of_censLaw_pos hτ

private theorem abs_censStrictHazard_integrand_le (hF : 0 < F.real (Ici τ))
    (hG : 0 < G.real (Ici τ)) {s : ℝ} (hs : s ≤ τ) :
    |G.real (Ioi s) * (F.real (Ici s) * G.real (Ici s))⁻¹| ≤ (F.real (Ici τ))⁻¹ := by
  have hFs : 0 < F.real (Ici s) := hF.trans_le (antitone_measureReal_Ici F hs)
  have hGs : 0 < G.real (Ici s) := hG.trans_le (antitone_measureReal_Ici G hs)
  have hle : G.real (Ioi s) ≤ G.real (Ici s) := measureReal_mono Ioi_subset_Ici_self
  rw [abs_of_nonneg (mul_nonneg measureReal_nonneg (inv_nonneg.2 (by positivity))),
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ (F.real (Ici τ))⁻¹ * F.real (Ici s) := by
    rw [inv_mul_eq_div, one_le_div hF]; exact antitone_measureReal_Ici F hs
  nlinarith

/-- **The cumulative hazard identified under the strict convention**:
`Λ*(t) = ∫_{(−∞, t ∧ τ]} G(s, ∞) dF(s) / (F[s, ∞) G[s, ∞))`, i.e.
`∫_{(−∞, t ∧ τ]} (1 − G{s}/G[s, ∞)) dF(s)/F[s, ∞) = ∫ (1 − ΔΛ_G) dΛ_F`
(`censStrictHazard_apply_eq_hazard`): the hazard of `F` with its jumps at atoms of `G` reduced
by the factor `1 − ΔΛ_G`. -/
noncomputable def censStrictHazard (F G : Measure ℝ) (τ : ℝ) : LInf ℝ :=
  linfOfFun fun t =>
    ∫ s in Iic (min t τ), G.real (Ioi s) * (F.real (Ici s) * G.real (Ici s))⁻¹ ∂F

theorem censStrictHazard_apply (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ)) (t : ℝ) :
    censStrictHazard F G τ t =
      ∫ s in Iic (min t τ), G.real (Ioi s) * (F.real (Ici s) * G.real (Ici s))⁻¹ ∂F := by
  have hb : ∀ u, |∫ s in Iic (min u τ), G.real (Ioi s) * (F.real (Ici s) * G.real (Ici s))⁻¹ ∂F|
      ≤ (F.real (Ici τ))⁻¹ * 1 := fun u => by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun s hs => ?_).trans
      (mul_le_mul_of_nonneg_left measureReal_le_one (inv_nonneg.2 hF.le))
    rw [Real.norm_eq_abs]
    exact abs_censStrictHazard_integrand_le hF hG ((mem_Iic.1 hs).trans (min_le_right _ _))
  exact linfOfFun_apply hb t

/-- **The strict hazard as a modified hazard of `F`**: for `H̄(τ) > 0`,
`Λ*(t) = ∫_{(−∞, t ∧ τ]} (1 − G{s}/G[s, ∞)) dF(s)/F[s, ∞)`, i.e. `∫ (1 − ΔΛ_G) dΛ_F` with
`ΔΛ_G(s) = G{s}/G[s, ∞)` and `dΛ_F = dF/F[·, ∞)` (`stoppedHazard_apply`). -/
theorem censStrictHazard_apply_eq_hazard (hF : 0 < F.real (Ici τ)) (hG : 0 < G.real (Ici τ))
    (t : ℝ) :
    censStrictHazard F G τ t =
      ∫ s in Iic (min t τ), (1 - G.real {s} / G.real (Ici s)) * (F.real (Ici s))⁻¹ ∂F := by
  rw [censStrictHazard_apply hF hG t]
  refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
  have hsτ : s ≤ τ := (mem_Iic.1 hs).trans (min_le_right _ _)
  have hFs : 0 < F.real (Ici s) := hF.trans_le (antitone_measureReal_Ici F hsτ)
  have hGs : 0 < G.real (Ici s) := hG.trans_le (antitone_measureReal_Ici G hsτ)
  have hI := measureReal_Ici_eq_add G s
  rw [hI] at hGs ⊢
  field_simp
  ring

/-- **The Nelson–Aalen map under the strict convention**: if `H̄(τ) > 0`, the Nelson–Aalen map of
the population pair of `censLawStrict F G` stopped at `τ` is `Λ* = censStrictHazard F G τ`. -/
theorem nelsonAalenMap_censPair_censLawStrict
    (hτ : 0 < (censLawStrict F G).real (censRiskSet τ)) :
    nelsonAalenMap (censPair (censLawStrict F G) τ) = censStrictHazard F G τ := by
  obtain ⟨hF, hG⟩ := pos_of_censLawStrict_pos hτ
  refine lp.ext (funext fun t => ?_)
  have e1 : ⇑(censPair (censLawStrict F G) τ).1 =
      fun u => 1 * (censUncMeasure (censLawStrict F G) τ).real (Iic u) :=
    funext fun u => by rw [one_mul]; exact censPair_fst_apply _ τ u
  rw [censStrictHazard_apply hF hG t,
    coe_nelsonAalenMap_of_inv (p := censPair (censLawStrict F G) τ) hτ censPair_hB]
  dsimp only
  rw [e1, stieltjesInt_measureReal_Iic _ 1 measurableSet_Iic, one_mul,
    setIntegral_censUncMeasure_censLawStrict]
  refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
  have hxτ : x ≤ τ := (mem_Iic.1 hx).trans (min_le_right _ _)
  rw [censPair_snd_apply, min_eq_left hxτ, censLawStrict_real_censRiskSet]

/-- **What the Kaplan–Meier map identifies under the strict convention**: `φ(−Λ*)`, the product
integral of minus the hazard `Λ* = ∫ (1 − ΔΛ_G) dΛ_F` stopped at `τ`. -/
theorem kaplanMeierMap_censPair_censLawStrict
    (hτ : 0 < (censLawStrict F G).real (censRiskSet τ)) :
    kaplanMeierMap (censPair (censLawStrict F G) τ) = prodInt (-censStrictHazard F G τ) := by
  rw [kaplanMeierMap, nelsonAalenMap_censPair_censLawStrict hτ]

end Strict

/-! ### Agreement of the two conventions without ties -/

section Agreement

variable {F G : Measure ℝ}

/-- The two observation maps agree off the diagonal `{t = c}`. -/
theorem censObsStrict_eq_censObs {p : ℝ × ℝ} (h : p.1 ≠ p.2) : censObsStrict p = censObs p := by
  simp only [censObsStrict, censObs, Prod.mk.injEq, true_and]
  by_cases hp : p.1 < p.2
  · simp [hp, hp.le]
  · simp [hp, lt_of_le_of_ne' (not_lt.1 hp) h |>.not_ge]

/-- **The tie probability** `P(T = C) = (F ⊗ G){t = c}`. -/
noncomputable def censTieProb (F G : Measure ℝ) : ℝ≥0∞ := (F.prod G) {p : ℝ × ℝ | p.1 = p.2}

theorem measurableSet_diag_real : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
  measurableSet_eq_fun measurable_fst measurable_snd

/-- `P(T = C) = ∫ G{x} dF(x)`. -/
theorem censTieProb_eq_lintegral [SFinite G] : censTieProb F G = ∫⁻ x, G {x} ∂F := by
  rw [censTieProb, Measure.prod_apply measurableSet_diag_real]
  refine lintegral_congr fun x => ?_
  congr 1
  ext y
  simp [eq_comm]

/-- **No common atoms implies no ties**: if `F{x} = 0` or `G{x} = 0` for every `x`, then
`P(T = C) = 0` (the atoms of `G` are countable). -/
theorem censTieProb_eq_zero_of_noCommonAtoms [SFinite G]
    (h : ∀ x, F {x} = 0 ∨ G {x} = 0) : censTieProb F G = 0 := by
  rw [censTieProb_eq_lintegral]
  have hc : {x : ℝ | 0 < G {x}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun x => measurableSet_singleton x)
      (fun x y hxy => disjoint_singleton.2 hxy)
  have hA : F {x : ℝ | 0 < G {x}} = 0 := by
    rw [← biUnion_of_singleton {x : ℝ | 0 < G {x}}, measure_biUnion_null_iff hc]
    intro x hx
    exact (h x).resolve_right (ne_of_gt hx)
  have hae : ∀ᵐ x ∂F, G {x} = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA] with x hx
    exact nonpos_iff_eq_zero.1 (not_lt.1 hx)
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- **The two conventions give the same law when ties have probability zero**: if
`P(T = C) = 0`, then `censLawStrict F G = censLaw F G`. -/
theorem censLawStrict_eq_censLaw (h : censTieProb F G = 0) : censLawStrict F G = censLaw F G := by
  refine Measure.map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with p hp
  exact censObsStrict_eq_censObs hp

variable [IsProbabilityMeasure F] [IsProbabilityMeasure G] {τ : ℝ}

/-- Without ties the strict hazard is the hazard of `F`. -/
theorem censStrictHazard_eq_stoppedHazard (h : censTieProb F G = 0) (hF : 0 < F.real (Ici τ))
    (hG : 0 < G.real (Ici τ)) : censStrictHazard F G τ = stoppedHazard F τ := by
  have hτ := censLawStrict_pos hF hG
  rw [← nelsonAalenMap_censPair_censLawStrict hτ, censLawStrict_eq_censLaw h,
    nelsonAalenMap_censPair_censLaw (censLaw_pos hF hG)]

/-- **Without ties the strict convention identifies the survival function**: if `P(T = C) = 0`
(e.g. `F` and `G` have no common atoms, `censTieProb_eq_zero_of_noCommonAtoms`) and `H̄(τ) > 0`,
then `φ(−Λ*)(t) = 1 − F(t ∧ τ)`. -/
theorem kaplanMeierMap_censPair_censLawStrict_apply (h : censTieProb F G = 0)
    (hτ : 0 < (censLawStrict F G).real (censRiskSet τ)) (t : ℝ) :
    kaplanMeierMap (censPair (censLawStrict F G) τ) t = 1 - cdf F (min t τ) := by
  rw [censLawStrict_eq_censLaw h] at hτ ⊢
  exact kaplanMeierMap_censPair_censLaw_apply hτ t

end Agreement

/-! ### The two conventions differ at a common atom -/

section StrictExample

theorem isProbabilityMeasure_twoPointLaw_half_zero_one :
    IsProbabilityMeasure (twoPointLaw (1 / 2) 0 1) :=
  isProbabilityMeasure_twoPointLaw (by norm_num) (by norm_num) 0 1

theorem isProbabilityMeasure_twoPointLaw_half_zero_two :
    IsProbabilityMeasure (twoPointLaw (1 / 2) 0 2) :=
  isProbabilityMeasure_twoPointLaw (by norm_num) (by norm_num) 0 2

attribute [local instance] isProbabilityMeasure_twoPointLaw_half_zero_one
  isProbabilityMeasure_twoPointLaw_half_zero_two

/-- **The strict law of the tie example**: for `T ∼ (δ₀ + δ₁)/2` and `C ≡ 1`, the strict
observation `(T ∧ C, 1{T < C})` has the law of the usual observation for `T' ∼ (δ₀ + δ₂)/2` and
`C ≡ 1`: both are `(δ_{(0, 1)} + δ_{(1, 0)})/2`. -/
theorem censLawStrict_twoPoint :
    censLawStrict (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1) =
      censLaw (twoPointLaw (1 / 2) 0 2) (Measure.dirac 1) := by
  have hm : Measurable fun x : ℝ => (x, (1 : ℝ)) := measurable_id.prodMk measurable_const
  rw [censLawStrict, censLaw, Measure.prod_dirac, Measure.prod_dirac,
    Measure.map_map measurable_censObsStrict hm, Measure.map_map measurable_censObs hm]
  simp only [twoPointLaw]
  rw [Measure.map_add _ _ (measurable_censObsStrict.comp hm),
    Measure.map_add _ _ (measurable_censObs.comp hm), Measure.map_smul, Measure.map_smul,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac' (measurable_censObsStrict.comp hm),
    Measure.map_dirac' (measurable_censObsStrict.comp hm),
    Measure.map_dirac' (measurable_censObs.comp hm),
    Measure.map_dirac' (measurable_censObs.comp hm)]
  · norm_num [censObsStrict, censObs]
  all_goals first
    | exact (measurable_censObs.comp hm).aemeasurable
    | exact (measurable_censObsStrict.comp hm).aemeasurable

private theorem dirac_one_real_Ici' {u : ℝ} (hu : u ≤ 1) :
    (Measure.dirac (1 : ℝ)).real (Ici u) = 1 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici, indicator_of_mem (mem_Ici.2 hu)]
  rfl

/-- **The strict convention changes the Kaplan–Meier functional at a common atom**: for
`T ∼ (δ₀ + δ₁)/2`, `C ≡ 1`, `τ = 1`, the Kaplan–Meier map of the strict population pair at `1`
is `1/2`, not `1 − F(1) = 0` (`kaplanMeierMap_censLaw_twoPoint_one`). -/
theorem kaplanMeierMap_censLawStrict_twoPoint_one :
    kaplanMeierMap (censPair (censLawStrict (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1) 1 =
      1 / 2 := by
  have hF : 0 < (twoPointLaw (1 / 2) 0 2).real (Ici 1) := by
    rw [measureReal_twoPointLaw (by norm_num) (by norm_num) 0 2 measurableSet_Ici]
    norm_num [indicator]
  have hτ := censLaw_pos hF (by rw [dirac_one_real_Ici' le_rfl]; norm_num)
  rw [censLawStrict_twoPoint, kaplanMeierMap_censPair_censLaw_apply hτ, min_self, cdf_eq_real,
    measureReal_twoPointLaw (by norm_num) (by norm_num) 0 2 measurableSet_Iic]
  norm_num [indicator]

/-- The two conventions give different Kaplan–Meier functionals at the population pair when `F`
and `G` share an atom. -/
theorem kaplanMeierMap_twoPoint_strict_ne :
    kaplanMeierMap (censPair (censLawStrict (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1) 1 ≠
      kaplanMeierMap (censPair (censLaw (twoPointLaw (1 / 2) 0 1) (Measure.dirac 1)) 1) 1 := by
  rw [kaplanMeierMap_censLawStrict_twoPoint_one, kaplanMeierMap_censLaw_twoPoint_one]
  norm_num

end StrictExample

/-! ### The variance of the trimmed-mean influence function in the example -/

section TrimExampleVariance

private theorem trimExample_real_inter {s : Set ℝ} (hs : MeasurableSet s) :
    trimExampleMeasure.real s = volume.real (s ∩ Icc (-1 / 2) (1 / 2)) := by
  rw [trimExampleMeasure, measureReal_restrict_apply hs]

/-- The influence function of the example as a combination of indicators:
`IF = (1/2) 1_{[−1/4, ∞)} − (1/2) 1_{(−∞, 1/4]}`. -/
theorem trimExample_trimMeanInfl_eq_indicator :
    trimMeanInfl volume trimExampleMeasure (1 / 4) id (fun _ _ => 1) =
      fun x => (Ici (-(1 / 4) : ℝ)).indicator (fun _ => (1 / 2 : ℝ)) x -
        (Iic (1 / 4 : ℝ)).indicator (fun _ => (1 / 2 : ℝ)) x := by
  funext x
  rw [trimExample_trimMeanInfl]
  simp only [indicator, mem_Ici, mem_Iic]
  split_ifs <;> norm_num

/-- `P IF = (1/2)(3/4) − (1/2)(3/4) = 0` in the example. -/
theorem integral_trimExample_trimMeanInfl :
    ∫ x, trimMeanInfl volume trimExampleMeasure (1 / 4) id (fun _ _ => 1) x
      ∂trimExampleMeasure = 0 := by
  rw [trimExample_trimMeanInfl_eq_indicator,
    integral_sub ((integrable_const _).indicator measurableSet_Ici)
      ((integrable_const _).indicator measurableSet_Iic),
    integral_indicator_const _ measurableSet_Ici, integral_indicator_const _ measurableSet_Iic,
    trimExample_real_inter measurableSet_Ici, trimExample_real_inter measurableSet_Iic]
  have e1 : Ici (-(1 / 4) : ℝ) ∩ Icc (-1 / 2) (1 / 2) = Icc (-(1 / 4)) (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith, h2⟩⟩
  have e2 : Iic (1 / 4 : ℝ) ∩ Icc (-1 / 2) (1 / 2) = Icc (-1 / 2) (1 / 4) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, by linarith⟩⟩
  rw [e1, e2, Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- **The variance of the trimmed-mean influence function in the example**: for the uniform law
on `[−1/2, 1/2]` with `α = 1/4`, `var IF(X) = 1/8`. The influence function takes the values
`−1/2`, `0`, `1/2` on `[−1/2, −1/4)`, `[−1/4, 1/4]`, `(1/4, 1/2]`, so
`var IF(X) = 2 · (1/4) · (1/4) = 1/8`, the asymptotic variance of the midpoint of the two
quartiles. -/
theorem variance_trimExample_trimMeanInfl :
    Var[trimMeanInfl volume trimExampleMeasure (1 / 4) id (fun _ _ => 1); trimExampleMeasure] =
      1 / 8 := by
  have hm : AEMeasurable (trimMeanInfl volume trimExampleMeasure (1 / 4) id (fun _ _ => 1))
      trimExampleMeasure := by
    rw [trimExample_trimMeanInfl_eq_indicator]
    exact ((measurable_const.indicator measurableSet_Ici).sub
      (measurable_const.indicator measurableSet_Iic)).aemeasurable
  rw [variance_of_integral_eq_zero hm integral_trimExample_trimMeanInfl]
  have hsq : ∀ x, (trimMeanInfl volume trimExampleMeasure (1 / 4) id (fun _ _ => 1) x) ^ 2 =
      (Iio (-(1 / 4) : ℝ)).indicator (fun _ => (1 / 4 : ℝ)) x +
        (Ioi (1 / 4 : ℝ)).indicator (fun _ => (1 / 4 : ℝ)) x := fun x => by
    rw [trimExample_trimMeanInfl]
    simp only [indicator, mem_Iio, mem_Ioi]
    split_ifs <;> first | (exfalso; linarith) | norm_num
  simp_rw [hsq]
  rw [integral_add ((integrable_const _).indicator measurableSet_Iio)
      ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator_const _ measurableSet_Iio, integral_indicator_const _ measurableSet_Ioi,
    trimExample_real_inter measurableSet_Iio, trimExample_real_inter measurableSet_Ioi]
  have e1 : Iio (-(1 / 4) : ℝ) ∩ Icc (-1 / 2) (1 / 2) = Ico (-1 / 2) (-(1 / 4)) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, by linarith⟩⟩
  have e2 : Ioi (1 / 4 : ℝ) ∩ Icc (-1 / 2) (1 / 2) = Ioc (1 / 4) (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith, h2⟩⟩
  rw [e1, e2, Real.volume_real_Ico_of_le (by norm_num), Real.volume_real_Ioc_of_le (by norm_num)]
  norm_num

end TrimExampleVariance

end EmpiricalProcess
