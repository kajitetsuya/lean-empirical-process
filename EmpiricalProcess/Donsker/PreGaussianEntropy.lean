/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SudakovEntropy
import EmpiricalProcess.Donsker.PreGaussianDonsker
import EmpiricalProcess.Donsker.LipschitzTheorem
import EmpiricalProcess.Symmetrization.DonskerEnvelopeTail
import EmpiricalProcess.Donsker.UniformEntropyPermanence

/-!
# Lemma 2.10.17 for pre-Gaussian classes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.3,
**Lemma 2.10.17** (p. 286, proof p. 287): "If `𝓕` is pre-Gaussian, then
`ε² log N(ε, 𝓕, ρ_P) → 0` as `ε → 0`. If, in addition, `‖P‖_𝓕 < ∞`, then also
`ε² log N(ε, 𝓕, L₂(P)) → 0`."

This file proves both assertions for the library's pre-Gaussian classes (`IsPreGaussian`, a tight
Borel law on `ℓ^∞(𝓕)` with the Brownian-bridge marginals), with nets inside `𝓕`:

* `IsPreGaussian.hasSmallL2Entropy`: **second assertion**: if `𝓕 ⊆ L₂(P)` is pre-Gaussian and
  `sup_{f ∈ 𝓕} |P f| < ∞`, then `HasSmallL2Entropy P 𝓕`: for every `ε > 0` and all small
  `δ > 0` there is a finite `δ`-net `N ⊆ 𝓕` for `L₂(P)` with `δ √(log #N) ≤ ε`.
* `IsPreGaussian.exists_centered_net`: **first assertion** in the same form for `ρ_P`.

The library also proves the second assertion for countable Donsker classes
(`IsDonsker.hasSmallL2Entropy`) and, abstractly, for Gaussian laws on `ℓ^∞` with an
integrability hypothesis (`SudakovEntropy.tendsto_sq_mul_log_packingNumber_of_gaussian_add`).
Here the hypotheses of the abstract form are derived from pre-Gaussianity: almost all paths are
uniformly `ρ_P`-continuous (Example 1.5.10, `HasGaussianIncrements.totallyBoundedLpPaths`), the
law has a finite first moment of the norm (Proposition A.2.3 for tight Gaussian laws,
`lintegral_enorm_sq_ne_top_of_isGaussian`), and
`‖f − g‖²_{P,2} = ρ_P(f, g)² + (P f − P g)²` (`eLpNorm_sub_toReal_sq_eq`). No countability,
measurability or Donsker property is assumed.

## Deviations from the book

* Entropy in the form `HasSmallL2Entropy` (finite nets inside `𝓕` with strict inequality) instead
  of `ε² log N(ε) → 0` for covering numbers with arbitrary centres; the two are equivalent up to
  a factor `2` in the radius.
* The book takes `𝓕 ⊆ L₂(P)` for granted (pre-Gaussianity needs the covariances); here it is the
  hypothesis `hf2`.
* The book's proof applies the first assertion to the Brownian motion `𝔾 + ξ P`; here the shift
  is handled by the covering argument of `SudakovEntropy.exists_packingNumber_le_of_le_add`.

## Non-vacuity

`hasSmallL2Entropy_of_isDonsker_preGaussian_example`: the half-line indicators
`{1_{(−∞, q]} : q ∈ ℚ}` under any law on `ℝ` (a Donsker class, hence pre-Gaussian by
`IsDonsker.isPreGaussian`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology
open LipschitzTheorem

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `ρ_P(f, g)² = Var_P(f − g)`. -/
theorem centeredL2Dist_toReal_sq_eq_variance {f g : 𝒳 → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) :
    (centeredL2Dist P f g).toReal ^ 2 = Var[fun x => f x - g x; P] := by
  have hh : MemLp (f - g) 2 P := hf.sub hg
  have hc : MemLp (f - g - fun _ => ∫ x, f x ∂P - ∫ x, g x ∂P) 2 P := hh.sub (memLp_const _)
  rw [centeredL2Dist, eLpNorm_two_toReal_eq_sqrt hc, Real.sq_sqrt
    (integral_nonneg fun _ => sq_nonneg _),
    variance_eq_integral (μ := P) (X := fun x => f x - g x) (hf.sub hg).aemeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]
  rw [integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)]

/-- **Pythagoras in `L₂(P)`**: `‖f − g‖²_{P,2} = ρ_P(f, g)² + (P f − P g)²`. -/
theorem eLpNorm_sub_toReal_sq_eq {f g : 𝒳 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (eLpNorm (f - g) 2 P).toReal ^ 2 =
      (centeredL2Dist P f g).toReal ^ 2 + (∫ x, f x ∂P - ∫ x, g x ∂P) ^ 2 := by
  have hh : MemLp (f - g) 2 P := hf.sub hg
  rw [centeredL2Dist_toReal_sq_eq_variance hf hg, eLpNorm_two_toReal_eq_sqrt hh,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    variance_eq_sub (X := fun x => f x - g x) (hf.sub hg)]
  have h1 : ∫ x, f x - g x ∂P = ∫ x, f x ∂P - ∫ x, g x ∂P :=
    integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [h1]
  ring

/-- The covariance form of `ρ_P`: `ρ_P(f, g)² = cov(f, f) − 2 cov(f, g) + cov(g, g)`. -/
theorem centeredL2Dist_toReal_sq_eq_covariance {f g : 𝒳 → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) :
    (centeredL2Dist P f g).toReal ^ 2 = cov[f, f; P] - 2 * cov[f, g; P] + cov[g, g; P] := by
  rw [centeredL2Dist_toReal_sq_eq_variance hf hg, variance_fun_sub hf hg,
    ← covariance_self hf.aemeasurable, ← covariance_self hg.aemeasurable]

/-! ### The packing bound for a Brownian bridge indexed by a semimetric space -/

section Bridge

variable {T : Type*} [PseudoMetricSpace T] {F : T → 𝒳 → ℝ}

/-- **Lemma 2.10.17, first assertion, for a tight Brownian bridge** (packing form): let `ν` be a
tight Borel law on `ℓ^∞(T)` whose marginals are those of the `P`-Brownian bridge on
`(F t)_{t ∈ T}`, and let the pseudometric of `T` be `ρ_P(F s, F t)`. Then for every `A ⊆ T` and
`η > 0`, `D(ε, A) ≤ exp((η/ε)²)` for all small `ε > 0`. The hypotheses of
`LipschitzDonsker.exists_packingNumber_le_of_gaussian` are derived: uniformly continuous paths
by Example 1.5.10 and `∫ ‖z‖ dν < ∞` by Proposition A.2.3 for tight Gaussian laws. -/
theorem exists_packingNumber_le_of_tight_bridge (hF2 : ∀ t, MemLp (F t) 2 P)
    (hσ : ∀ s t, dist s t = (centeredL2Dist P (F s) (F t)).toReal) {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmarg : ∀ k (c : Fin k → T), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[F (c j), F (c l); P]))
    (A : Set T) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < ε₀ →
      packingNumber ε A ≤ ⌊Real.exp ((η / ε) ^ 2)⌋₊ := by
  have hc := isCenteredGaussianProcess_of_bridge hF2 hmarg
  have hinc : HasGaussianIncrements ν := fun s t =>
    ⟨_, _, (hc.isGaussianProcess.hasGaussianLaw_fun_sub (s := s) (t := t)).map_eq_gaussianReal⟩
  obtain ⟨-, hucE⟩ := hinc.totallyBoundedLpPaths htight two_pos
  simp only [lpSemimetric_two_eq_centeredL2Dist hF2 hmarg] at hucE
  have huc : ∀ᵐ z ∂ν, UniformContinuous fun t : T => z t := by
    filter_upwards [hucE] with z hz
    refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hzδ⟩ := hz ε hε
    have hδ1 : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hδ0 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' hδ1
    refine ⟨(min δ 1).toReal, hδ0, fun {s t} hst => ?_⟩
    rw [Real.dist_eq]
    refine hzδ s t ?_
    rw [hσ] at hst
    calc centeredL2Dist P (F s) (F t) = ENNReal.ofReal (centeredL2Dist P (F s) (F t)).toReal :=
          (ENNReal.ofReal_toReal (centeredL2Dist_ne_top (hF2 s) (hF2 t))).symm
      _ < ENNReal.ofReal (min δ 1).toReal := (ENNReal.ofReal_lt_ofReal_iff hδ0).2 hst
      _ = min δ 1 := ENNReal.ofReal_toReal hδ1
      _ ≤ δ := min_le_left _ _
  have hint2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤ :=
    lintegral_enorm_sq_ne_top_of_isGaussian htight
      (fun k c => by rw [hmarg k c]; infer_instance)
      (fun k c => by rw [hmarg k c, integral_id_multivariateGaussian])
  have hint : ∫⁻ z, ‖z‖ₑ ∂ν ≠ ∞ := by
    have hle : ∀ z : LInf T, ‖z‖ₑ ≤ 1 + ‖z‖ₑ ^ 2 := fun z => by
      rcases le_total ‖z‖ₑ 1 with h1 | h1
      · exact h1.trans le_self_add
      · calc ‖z‖ₑ = ‖z‖ₑ * 1 := (mul_one _).symm
          _ ≤ ‖z‖ₑ * ‖z‖ₑ := by gcongr
          _ = ‖z‖ₑ ^ 2 := (sq _).symm
          _ ≤ 1 + ‖z‖ₑ ^ 2 := le_add_self
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_add_left' measurable_const.aemeasurable, lintegral_const, measure_univ,
      mul_one]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hint2⟩
  have hdist : ∀ s t : T, dist s t ^ 2 ≤
      cov[F s, F s; P] - 2 * cov[F s, F t; P] + cov[F t, F t; P] := fun s t =>
    (by rw [hσ, centeredL2Dist_toReal_sq_eq_covariance (hF2 s) (hF2 t)])
  exact LipschitzDonsker.exists_packingNumber_le_of_gaussian
    (Γ := fun s t : T => cov[F s, F t; P]) hmarg
    (fun k c => posSemidef_of_covariance hF2 c) hdist hint huc hη

end Bridge

/-! ### Conversion to finite nets -/

/-- A packing bound gives a finite net: if `D(r, A) ≤ K`, a maximal `r`-separated subset of `A`
has at most `K` points and every point of `A` is within `r` of it. -/
theorem exists_finset_net_of_packingNumber_le {T : Type*} [PseudoMetricSpace T]
    {A : Set T} {r : ℝ≥0} {K : ℕ} (hK : packingNumber r A ≤ K) :
    ∃ S : Finset T, (S : Set T) ⊆ A ∧ S.card ≤ K ∧ ∀ x ∈ A, ∃ y ∈ S, dist x y ≤ r := by
  have hfin : packingNumber r A ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) hK
  have hS := encard_maximalSeparatedSet hfin
  have hSfin : (maximalSeparatedSet r A).Finite :=
    Set.encard_ne_top_iff.1 (hS ▸ hfin)
  refine ⟨hSfin.toFinset, by simpa using maximalSeparatedSet_subset, ?_, fun x hx => ?_⟩
  · have : (hSfin.toFinset.card : ℕ∞) ≤ K := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card, hS]; exact hK
    exact_mod_cast this
  · obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hfin hx
    refine ⟨y, hSfin.mem_toFinset.2 hy, ?_⟩
    have : edist x y ≤ r := hxy
    rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at this
    exact this

/-- `δ √(log n) ≤ ε` from `n ≤ ⌊exp((ε/δ)²)⌋`. -/
theorem mul_sqrt_log_le_of_le_floor_exp {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) {n : ℕ}
    (hn : n ≤ ⌊Real.exp ((ε / δ) ^ 2)⌋₊) : δ * √(Real.log n) ≤ ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [hε]
  have hle : (n : ℝ) ≤ Real.exp ((ε / δ) ^ 2) :=
    (Nat.cast_le.2 hn).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlog : Real.log n ≤ (ε / δ) ^ 2 := by
    rw [← Real.log_exp ((ε / δ) ^ 2)]
    exact Real.log_le_log (by exact_mod_cast hpos) hle
  calc δ * √(Real.log n) ≤ δ * √((ε / δ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) hδ.le
    _ = ε := by rw [Real.sqrt_sq (div_nonneg hε hδ.le), mul_div_cancel₀ _ hδ.ne']

/-! ### Pre-Gaussian classes -/

section PreGaussian

/-- A class `𝓕` as an index set: a type synonym of the subtype `↥𝓕` (which carries the product
uniformity of `𝒳 → ℝ`), to be equipped with the semimetric `ρ_P`. -/
def ClassIndex (𝓕 : Set (𝒳 → ℝ)) : Type _ := 𝓕

/-- The function indexed by a point of `ClassIndex 𝓕`. -/
def ClassIndex.fn {𝓕 : Set (𝒳 → ℝ)} (f : ClassIndex 𝓕) : 𝒳 → ℝ :=
  Subtype.val (p := (· ∈ 𝓕)) f

omit [MeasurableSpace 𝒳] in
theorem ClassIndex.fn_mem {𝓕 : Set (𝒳 → ℝ)} (f : ClassIndex 𝓕) : f.fn ∈ 𝓕 :=
  Subtype.prop (p := (· ∈ 𝓕)) f

/-- The point of `ClassIndex 𝓕` given by a member of `𝓕`. -/
def ClassIndex.mk {𝓕 : Set (𝒳 → ℝ)} (f : 𝒳 → ℝ) (hf : f ∈ 𝓕) : ClassIndex 𝓕 :=
  (⟨f, hf⟩ : 𝓕)

omit [MeasurableSpace 𝒳] in
@[simp]
theorem ClassIndex.fn_mk {𝓕 : Set (𝒳 → ℝ)} (f : 𝒳 → ℝ) (hf : f ∈ 𝓕) :
    (ClassIndex.mk f hf).fn = f := rfl

variable {𝓕 : Set (𝒳 → ℝ)}

/-- The `ρ_P` semimetric on `ClassIndex 𝓕`, through the centered embedding into `L₂(P)`. -/
noncomputable abbrev centeredPseudoMetric (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) :
    PseudoMetricSpace (ClassIndex 𝓕) :=
  PseudoMetricSpace.induced (fun f : ClassIndex 𝓕 =>
    ((hf2 f.fn f.fn_mem).sub (memLp_const (∫ x, f.fn x ∂P))).toLp _) inferInstance

theorem centeredPseudoMetric_dist (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (s t : ClassIndex 𝓕) :
    (centeredPseudoMetric hf2).dist s t = (centeredL2Dist P s.fn t.fn).toReal := by
  change dist (((hf2 s.fn s.fn_mem).sub (memLp_const (∫ x, s.fn x ∂P))).toLp _)
    (((hf2 t.fn t.fn_mem).sub (memLp_const (∫ x, t.fn x ∂P))).toLp _) = _
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, centeredL2Dist]
  congr 2
  funext x
  simp only [Pi.sub_apply]
  ring

/-- **Lemma 2.10.17, first assertion** (van der Vaart and Wellner (2023), p. 286), for
pre-Gaussian classes: if `𝓕 ⊆ L₂(P)` is pre-Gaussian, then for every `ε > 0` and all small
`δ > 0` there is a finite `N ⊆ 𝓕` with `ρ_P(f, N) < δ` for every `f ∈ 𝓕` and
`δ √(log #N) ≤ ε` (that is, `δ² log N(δ, 𝓕, ρ_P) → 0`, nets inside `𝓕`). -/
theorem IsPreGaussian.exists_centered_net (h : IsPreGaussian P 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ N : Finset (𝒳 → ℝ), (N : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        (∀ f ∈ 𝓕, ∃ g ∈ N, centeredL2Dist P f g < ENNReal.ofReal δ) ∧
        δ * √(Real.log N.card) ≤ ε := by
  classical
  obtain ⟨ν, hν, htight, hmarg⟩ := h
  let ν' : Measure (LInf (ClassIndex 𝓕)) := ν
  have : IsProbabilityMeasure ν' := hν
  let _ := centeredPseudoMetric hf2
  obtain ⟨ε₀, hε₀, hb⟩ := exists_packingNumber_le_of_tight_bridge (T := ClassIndex 𝓕)
    (F := ClassIndex.fn) (fun t => hf2 _ t.fn_mem) (centeredPseudoMetric_dist hf2) (ν := ν')
    htight (fun k c => hmarg k c) univ (η := ε / 2) (by positivity)
  refine ⟨2 * ε₀, by positivity, fun δ hδ hδ₀ => ?_⟩
  set r : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hr : (r : ℝ) = δ / 2 := rfl
  obtain ⟨S, -, hScard, hS⟩ := exists_finset_net_of_packingNumber_le
    (hb r (by rw [← NNReal.coe_pos, hr]; positivity) (by rw [hr]; linarith))
  refine ⟨S.image ClassIndex.fn, ?_, fun f hf => ?_, ?_⟩
  · intro g hg
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    exact x.fn_mem
  · obtain ⟨y, hy, hxy⟩ := hS (ClassIndex.mk f hf) (mem_univ _)
    refine ⟨y.fn, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [centeredPseudoMetric_dist, hr, ClassIndex.fn_mk] at hxy
    rw [← ENNReal.ofReal_toReal (centeredL2Dist_ne_top (hf2 f hf) (hf2 _ y.fn_mem))]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (lt_of_le_of_lt hxy (by linarith))
  · refine mul_sqrt_log_le_of_le_floor_exp hδ hε.le
      (Finset.card_image_le.trans (hScard.trans ?_))
    rw [hr, show ε / 2 / (δ / 2) = ε / δ by field_simp]

/-- **Lemma 2.10.17, second assertion** (van der Vaart and Wellner (2023), p. 286), for
pre-Gaussian classes: if `𝓕 ⊆ L₂(P)` is pre-Gaussian (`IsPreGaussian`, §2.1.2, p. 138) and
`sup_{f ∈ 𝓕} |P f| ≤ M`, then `𝓕` has small `L₂(P)` entropy (`HasSmallL2Entropy`:
`δ² log N(δ, 𝓕, L₂(P)) → 0` with nets inside `𝓕`). No countability, measurability, envelope or
Donsker property is assumed; for countable Donsker classes the assertion is also
`IsDonsker.hasSmallL2Entropy`. -/
theorem IsPreGaussian.hasSmallL2Entropy (h : IsPreGaussian P 𝓕)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    HasSmallL2Entropy P 𝓕 := by
  classical
  obtain ⟨ν, hν, htight, hmarg⟩ := h
  let ν' : Measure (LInf (ClassIndex 𝓕)) := ν
  have : IsProbabilityMeasure ν' := hν
  let _ := centeredPseudoMetric hf2
  -- the index set with the `L₂(P)` semimetric: the image of `𝓕` in `L₂(P)`
  set v : ClassIndex 𝓕 → Lp ℝ 2 P := fun f => (hf2 f.fn f.fn_mem).toLp _ with hvdef
  have hv : ∀ s t : ClassIndex 𝓕, dist (v s) (v t) = (eLpNorm (s.fn - t.fn) 2 P).toReal :=
    fun s t => by rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  let e : range v → ClassIndex 𝓕 := fun x => x.2.choose
  have he : ∀ x : range v, v (e x) = x := fun x => x.2.choose_spec
  let m : range v → ℝ := fun x => ∫ y, (e x).fn y ∂P
  have hd : ∀ s t : range v, dist s t ^ 2 ≤ dist (e s) (e t) ^ 2 + (m s - m t) ^ 2 := by
    intro s t
    rw [Subtype.dist_eq, ← he s, ← he t, hv, centeredPseudoMetric_dist,
      eLpNorm_sub_toReal_sq_eq (hf2 _ (e s).fn_mem) (hf2 _ (e t).fn_mem)]
  intro ε hε
  obtain ⟨ε₀, hε₀, hb⟩ := SudakovEntropy.exists_packingNumber_le_of_le_add e m
    (A := univ) (fun t _ => hM _ (e t).fn_mem) hd
    (fun η hη => exists_packingNumber_le_of_tight_bridge (T := ClassIndex 𝓕)
      (F := ClassIndex.fn) (fun t => hf2 _ t.fn_mem) (centeredPseudoMetric_dist hf2) (ν := ν')
      htight (fun k c => hmarg k c) _ hη) (η := ε / 2) (by positivity)
  refine ⟨2 * ε₀, by positivity, fun δ hδ hδ₀ => ?_⟩
  set r : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hr : (r : ℝ) = δ / 2 := rfl
  obtain ⟨S, -, hScard, hS⟩ := exists_finset_net_of_packingNumber_le
    (hb r (by rw [← NNReal.coe_pos, hr]; positivity) (by rw [hr]; linarith))
  refine ⟨S.image fun x => (e x).fn, ?_, fun f hf => ?_, ?_⟩
  · intro g hg
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    exact (e x).fn_mem
  · obtain ⟨y, hy, hxy⟩ := hS ⟨v (ClassIndex.mk f hf), mem_range_self _⟩ (mem_univ _)
    refine ⟨(e y).fn, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [Subtype.dist_eq, ← he y, hv, hr, ClassIndex.fn_mk] at hxy
    rw [← ENNReal.ofReal_toReal ((hf2 f hf).sub (hf2 _ (e y).fn_mem)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (lt_of_le_of_lt hxy (by linarith))
  · refine mul_sqrt_log_le_of_le_floor_exp hδ hε.le
      (Finset.card_image_le.trans (hScard.trans ?_))
    rw [hr, show ε / 2 / (δ / 2) = ε / δ by field_simp]

end PreGaussian

/-! ### Non-vacuity -/

/-- **Non-vacuity of `IsPreGaussian.hasSmallL2Entropy`**: the half-line indicators
`{1_{(−∞, q]} : q ∈ ℚ}` under any law on `ℝ` form a Donsker class, hence a pre-Gaussian class
(`IsDonsker.isPreGaussian`), with means in `[0, 1]`. -/
theorem hasSmallL2Entropy_of_isDonsker_preGaussian_example (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    HasSmallL2Entropy P (range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)) := by
  set 𝓕 : Set (ℝ → ℝ) := range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨q, rfl⟩; exact measurable_const.indicator measurableSet_Iic
  have hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ (fun _ => (1 : ℝ)) z := by
    rintro _ ⟨q, rfl⟩ z
    by_cases hz : z ∈ Iic (q : ℝ) <;> simp [hz]
  have hchain : IsChain (· ⊆ ·) (subgraph '' 𝓕) := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ _ ⟨_, ⟨q', rfl⟩, rfl⟩ -
    rcases le_total q q' with h | h
    · exact Or.inl fun p hp => lt_of_lt_of_le hp (monotone_ratIndicatorIic h p.1)
    · exact Or.inr fun p hp => lt_of_lt_of_le hp (monotone_ratIndicatorIic h p.1)
  have : Nonempty 𝓕 := ⟨⟨_, mem_range_self 0⟩⟩
  have hsep : IsPointwiseSeparable P 𝓕 𝓕 :=
    isPointwiseSeparable_of_forall subset_rfl (countable_range _) fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩
  have hD : IsDonsker P 𝓕 :=
    isDonsker_of_vc (isVCClass_of_isChain hchain) hm measurable_const hb (memLp_const 1) hsep
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    (memLp_const (1 : ℝ)).of_le (hm f hf).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one]; exact hb f hf z)
  exact (hD.isPreGaussian hm hf2).hasSmallL2Entropy hf2 (M := 1) fun f hf =>
    (abs_integral_le_integral_of_envelope (integrable_const (1 : ℝ)) hb hf).trans (by simp)

end EmpiricalProcess
