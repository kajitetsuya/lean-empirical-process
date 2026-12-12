/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialDonsker
import EmpiricalProcess.Donsker.PreGaussianEntropy
import EmpiricalProcess.Statistics.RandomSampleSizeKieferMullerLaw
import EmpiricalProcess.Weak.GaussianLimit

/-!
# The Kiefer–Müller limit has a version with uniformly continuous paths

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12.1
(p. 317). The limit `ℤ` of the sequential empirical process
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` in `ℓ^∞([0, 1] × 𝓕)` is the Kiefer–Müller
process, with mean zero and covariance `(s ∧ t)(Pfg − PfPg)`. The book states that tightness and
measurability of `ℤ` are equivalent to the existence of a version with all sample paths uniformly
bounded and uniformly continuous for the intrinsic semimetric `ρ₂`, whose square is
`E(ℤ(s, f) − ℤ(t, g))² = |s − t| (σ²(f) 1{s > t} + σ²(g) 1{s ≤ t}) + (s ∧ t) ρ_P²(f − g)`,
with `σ²(f) = Var_P f` and `ρ_P(f − g) = sd_P(f − g)`, and that this semimetric is "up to a
constant bounded by the natural semimetric `|s − t| + ρ_P(f − g)`" when `𝓕` is bounded for `ρ_P`.

## Main results

* `kieferMuller_increment_eq`, `IsKieferMullerLaw.incMoment_two_eq`,
  `IsKieferMullerLaw.lpSemimetric_two_toReal`: the book's formula for `ρ₂` (`lpSemimetric ν 2`,
  p. 37) under any Kiefer–Müller law on `[0, M] × 𝓕` (`IsKieferMullerLaw`).
* `IsKieferMullerLaw.ae_isUniformContinuousFor_lpSemimetric`,
  `IsKieferMullerLaw.ae_isUniformContinuousFor_seqNaturalDist`,
  `IsKieferMullerLaw.totallyBounded_seqNaturalDist`: almost all paths are uniformly continuous
  for `ρ₂` and for the natural semimetric `seqNaturalDist`, and `[0, M] × 𝓕` is totally bounded
  for the latter (for `ρ₂` this is `TotallyBoundedLpPaths`, Example 1.5.10).
* `IsKieferMullerLaw.exists_uniformContinuous_version`: **the version of p. 317**: a measurable
  `Y : ℓ^∞ → ℓ^∞` with `Y = id` almost surely such that every path `Y z` is bounded and uniformly
  continuous for both semimetrics; `(p, z) ↦ Y z p` is a centred Gaussian process with the
  Kiefer–Müller covariance.
* `IsDonsker.exists_weakConv_seqEmpProcLInfOf_uniformContinuousVersion`: **Theorem 2.12.1 with the
  limit described as on p. 317**, for every nonempty `P`-Donsker class of measurable functions.
* `IsKieferMullerLaw.lpSemimetric_two_toReal_sq_le`: the correct comparison,
  `ρ₂² ≤ S |s − t| + M ρ_P²(f − g)` for `S ≥ sup_f σ²(f)`; and
  `IsKieferMullerLaw.lpSemimetric_two_toReal_sq_le_mul_seqNaturalDist`: the book's comparison
  for the square; `IsKieferMullerLaw.not_exists_lpSemimetric_le_mul_seqNaturalDist`: read
  literally for `ρ₂` it fails (see below).
* Supporting: `IsUniformContinuousFor`, `isClosed_setOf_isUniformContinuousFor` (the uniformly
  continuous paths form a closed set in `ℓ^∞(T)`), `exists_version_isUniformContinuousFor`
  (a version with uniformly continuous paths from almost sure uniform continuity, for countably
  many semimetrics), `isKieferMullerLaw_of_integral_eq`.
* Non-vacuity: `exists_isKieferMullerLaw_not_lpSemimetric_le_halfStepClass`. The half-value steps
  `x ↦ (1 + sign(x − μ))/2` form a Donsker class under `N(0, 1)` that is not pointwise separable
  (`not_isPointwiseSeparable_halfStepClass`);
  the main theorem applies, and the limit is not degenerate (`variance_halfStep_gaussianReal_pos`:
  the variance of `ℤ(1, halfStep 0)` is positive).

## The comparison of the semimetrics (p. 317)

The book says that `ρ₂` "is up to a constant bounded (on `[0, 1] × 𝓕`) by the natural semimetric
`|s − t| + ρ_P(f − g)` if `𝓕` is bounded for `ρ_P`". Read as a bound on the displayed square
the sentence is true: `ρ₂² ≤ C (|s − t| + ρ_P(f − g))` for `𝓕` bounded for `ρ_P`, and the
boundedness is exactly what this needs, through `ρ_P² ≤ (diam) ρ_P`
(`IsKieferMullerLaw.lpSemimetric_two_toReal_sq_le_mul_seqNaturalDist`; more precisely
`ρ₂² ≤ (sup_f σ²(f)) |s − t| + ρ_P²(f − g)`, `IsKieferMullerLaw.lpSemimetric_two_toReal_sq_le`,
so `ρ₂ ≤ C (|s − t|^{1/2} + ρ_P(f − g))`). Read literally for `ρ₂` it is false whenever some
`f ∈ 𝓕` has `σ²(f) > 0`: for `p = (r, f)` and `q = (0, f)`, `ρ₂(p, q) = √(r σ²(f))` while the
natural distance is `r` (`IsKieferMullerLaw.not_exists_lpSemimetric_le_mul_seqNaturalDist`, with
an instance for the half-value steps under `N(0, 1)`). It is a misstatement (a missing square, or
a missing `^{1/2}` on `|s − t|`), not a false mathematical claim, and has no effect downstream:
`ρ₂` is small when the natural distance is small, so uniform `ρ₂`-continuity implies uniform
continuity for the natural semimetric, which is how it is used here.

## Deviations from the book

* The book speaks of a version of the process; here the limit is a tight Borel law `ν` on
  `ℓ^∞([0, M] × 𝓕)` with the Kiefer–Müller marginals, and the version is the process
  `(p, z) ↦ Y z p` on `(ℓ^∞, ν)`, with `Y` equal to the identity on the closed set of uniformly
  continuous paths and to `0` off it. Its paths are uniformly continuous for both semimetrics at
  once.
* The book's equivalence of tightness with the existence of such a version is used only in the
  direction "tight ⇒ version"; the converse for Gaussian laws is
  `HasGaussianIncrements.isTight_iff` (Example 1.5.10).
* The results for a general Kiefer–Müller law are on `[0, M] × 𝓕` for any real `M`; total
  boundedness and continuity for the natural semimetric assume `M > 0` (for `M = 0` the class
  need not be totally bounded for `ρ_P`). The members of `𝓕` are assumed in `L₂(P)`, as in the
  book. Total boundedness of `𝓕` for `ρ_P` and `sup_f σ²(f) < ∞` are derived from the law
  (through the Brownian bridge `M^{-1/2} ℤ(M, ·)`), not assumed.

## Related

* The book's remark (p. 317) that, by the addendum of Theorem 1.5.7, asymptotic equicontinuity
  of `ℤₙ` for `ρ₂` is equivalent to asymptotic equicontinuity for the natural semimetric when
  `[0, 1] × 𝓕` is totally bounded for the latter is
  `asymptoticallyEquicontinuousFor_seqIntrinsicDist_iff` in
  `EmpiricalProcess.Statistics.SequentialEquicontinuity`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- The Kiefer–Müller covariance in covariance form: `(s ∧ t) cov_P(f, g)`. -/
theorem kieferMullerCov_eq_mul_covariance (s t : ℝ) (f g : 𝒳 → ℝ) :
    kieferMullerCov P s t f g = min s t * cov[f, g; P] := by
  simp only [kieferMullerCov, covariance]

variable [IsProbabilityMeasure P]

/-- **The intrinsic semimetric of the Kiefer–Müller process** (p. 317): for `f, g ∈ L₂(P)`,
`Var(ℤ(s, f) − ℤ(t, g)) = |s − t| (σ²(f) 1{s > t} + σ²(g) 1{s ≤ t}) + (s ∧ t) ρ_P²(f − g)`, an
identity of covariances valid for all real `s, t`. -/
theorem kieferMuller_increment_eq {f g : 𝒳 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (s t : ℝ) :
    kieferMullerCov P s s f f - 2 * kieferMullerCov P s t f g + kieferMullerCov P t t g g =
      |s - t| * (if t < s then Var[f; P] else Var[g; P]) +
        min s t * (centredL2Dist P f g).toReal ^ 2 := by
  rw [centredL2Dist_toReal_sq_eq_covariance hf hg, kieferMullerCov_eq_mul_covariance,
    kieferMullerCov_eq_mul_covariance, kieferMullerCov_eq_mul_covariance, min_self, min_self,
    covariance_self hf.aemeasurable, covariance_self hg.aemeasurable]
  split_ifs with h
  · rw [abs_of_pos (sub_pos.2 h), min_eq_right h.le]
    ring
  · rw [not_lt] at h
    rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left h]
    ring

variable {𝓕 : Set (𝒳 → ℝ)} {M : ℝ} {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))}

/-- Under a Kiefer–Müller law, `E(z(p) − z(q))²` is the variance of the increment computed from
the covariance `(s ∧ t)(Pfg − PfPg)`. -/
theorem IsKieferMullerLaw.incMoment_two_eq (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (p q : Set.Icc (0 : ℝ) M × 𝓕) :
    incMoment K 2 p q = ENNReal.ofReal (kieferMullerCov P p.1 p.1 p.2 p.2 -
      2 * kieferMullerCov P p.1 q.1 p.2 q.2 + kieferMullerCov P q.1 q.1 q.2 q.2) := by
  have hc := h.isCenteredGaussianProcess hf2
  have := hc.isGaussianProcess.isProbabilityMeasure
  have hG : HasGaussianLaw (fun z : LInf (Set.Icc (0 : ℝ) M × 𝓕) => z p - z q) K :=
    hc.isGaussianProcess.hasGaussianLaw_fun_sub
  have hs := (hc.isGaussianProcess.hasGaussianLaw_eval p).memLp_two
  have ht := (hc.isGaussianProcess.hasGaussianLaw_eval q).memLp_two
  have h0 : ∫ z, (z p - z q) ∂K = 0 := by
    have h1 := hc.integral_eq_zero p
    have h2 := hc.integral_eq_zero q
    simp only at h1 h2
    rw [integral_sub (hs.integrable one_le_two) (ht.integrable one_le_two), h1, h2, sub_zero]
  have e1 : incMoment K 2 p q =
      evariance (fun z : LInf (Set.Icc (0 : ℝ) M × 𝓕) => z p - z q) K := by
    rw [incMoment, evariance, h0]
    simp only [sub_zero, ENNReal.rpow_two]
  have hss := hc.covariance_eq p p
  have hpq := hc.covariance_eq p q
  have hqq := hc.covariance_eq q q
  simp only at hss hpq hqq
  rw [e1, ← hG.memLp_two.ofReal_variance_eq, variance_fun_sub hs ht,
    ← covariance_self hs.aemeasurable, ← covariance_self ht.aemeasurable, hss, hpq, hqq]

/-- `z : T → ℝ` is uniformly continuous for `d : T → T → ℝ`: for every `ε > 0` some `δ > 0` has
`|z s − z t| < ε` whenever `d s t < δ`. -/
def IsUniformContinuousFor {T : Type*} (d : T → T → ℝ) (z : T → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, d s t < δ → |z s - z t| < ε

/-- The paths that are uniformly continuous for `d` form a closed subset of `ℓ^∞(T)`, for any
`d : T → T → ℝ`. -/
theorem isClosed_setOf_isUniformContinuousFor {T : Type*} (d : T → T → ℝ) :
    IsClosed {z : LInf T | IsUniformContinuousFor d z} := by
  refine isClosed_of_closure_subset fun z hz ε hε => ?_
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hwδ⟩ := hw (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s t hst => ?_⟩
  have h1 : ∀ u, |z u - w u| < ε / 3 := fun u => by
    have := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) u
    rw [dist_eq_norm] at hzw
    simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt hzw
  have h2 := hwδ s t hst
  have h3 := h1 s
  have h4 := h1 t
  calc |z s - z t| = |(z s - w s) + (w s - w t) - (z t - w t)| := by ring_nf
    _ ≤ |z s - w s| + |w s - w t| + |z t - w t| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- **A version with uniformly continuous paths**: if, for countably many functions `dᵢ`, almost
all paths of a law `ν` on `ℓ^∞(T)` are uniformly `dᵢ`-continuous for every `i`, then there is a
measurable `Y : ℓ^∞(T) → ℓ^∞(T)`, equal to the identity `ν`-almost surely (so `ν ∘ Y⁻¹ = ν`),
all of whose values are uniformly `dᵢ`-continuous for every `i`. -/
theorem exists_version_isUniformContinuousFor {T ι : Type*} [Countable ι] (ν : Measure (LInf T))
    (d : ι → T → T → ℝ) (hae : ∀ i, ∀ᵐ (z : LInf T) ∂ν, IsUniformContinuousFor (d i) z) :
    ∃ Y : LInf T → LInf T, Measurable Y ∧ (∀ z i, IsUniformContinuousFor (d i) (Y z)) ∧
      (∀ᵐ z ∂ν, Y z = z) ∧ ν.map Y = ν := by
  classical
  set U : Set (LInf T) := ⋂ i, {z | IsUniformContinuousFor (d i) z} with hUdef
  have hU : IsClosed U := isClosed_iInter fun i => isClosed_setOf_isUniformContinuousFor (d i)
  have h0 : (0 : LInf T) ∈ U := by
    refine mem_iInter.2 fun i ε hε => ⟨1, one_pos, fun s t _ => ?_⟩
    simpa using hε
  set Y : LInf T → LInf T := U.piecewise id (fun _ => 0) with hYdef
  have hYm : Measurable Y := measurable_id.piecewise hU.measurableSet measurable_const
  have hYU : ∀ z, Y z ∈ U := fun z => by
    by_cases hz : z ∈ U
    · simpa [hYdef, Set.piecewise_eq_of_mem _ _ _ hz] using hz
    · simpa [hYdef, Set.piecewise_eq_of_notMem _ _ _ hz] using h0
  have hae' : ∀ᵐ z ∂ν, Y z = z := by
    filter_upwards [ae_all_iff.2 hae] with z hz
    have : z ∈ U := mem_iInter.2 hz
    simp [hYdef, Set.piecewise_eq_of_mem _ _ _ this]
  refine ⟨Y, hYm, fun z i => mem_iInter.1 (hYU z) i, hae', ?_⟩
  rw [Measure.map_congr hae', Measure.map_id']

/-- A finite `ρ_P`-net of `𝓕` at radius `1` bounds the variances: `sup_{f ∈ 𝓕} σ²(f) < ∞`. -/
theorem exists_variance_le_of_net (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {A : Set 𝓕} (hA : A.Finite)
    (hcov : ∀ f : 𝓕, ∃ a ∈ A, centredL2Dist P f a < 1) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ f ∈ 𝓕, Var[f; P] ≤ S := by
  set B : ℝ := 1 + ∑ a ∈ hA.toFinset, (centredL2Dist P 0 (a : 𝒳 → ℝ)).toReal with hBdef
  have hB0 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  refine ⟨B ^ 2, by positivity, fun f hf => ?_⟩
  have h0 : MemLp (0 : 𝒳 → ℝ) 2 P := MemLp.zero
  have hvar : Var[f; P] = (centredL2Dist P f 0).toReal ^ 2 := by
    rw [centredL2Dist_toReal_sq_eq_variance (hf2 f hf) h0]
    simp
  obtain ⟨a, ha, hfa⟩ := hcov ⟨f, hf⟩
  have ha2 := hf2 _ a.2
  have htri := centredL2Dist_triangle (P := P) f (a : 𝒳 → ℝ) 0
  have hfin1 := centredL2Dist_ne_top (P := P) (hf2 f hf) ha2
  have hfin2 := centredL2Dist_ne_top (P := P) h0 ha2
  have hle : (centredL2Dist P f 0).toReal ≤ 1 + (centredL2Dist P 0 (a : 𝒳 → ℝ)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) htri
    rw [ENNReal.toReal_add hfin1 hfin2] at this
    have h1 : (centredL2Dist P f (a : 𝒳 → ℝ)).toReal < 1 :=
      ENNReal.toReal_lt_of_lt_ofReal (by simpa using hfa)
    linarith
  have hsum : (centredL2Dist P 0 (a : 𝒳 → ℝ)).toReal ≤
      ∑ a ∈ hA.toFinset, (centredL2Dist P 0 (a : 𝒳 → ℝ)).toReal :=
    Finset.single_le_sum (f := fun a : 𝓕 => (centredL2Dist P 0 (a : 𝒳 → ℝ)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (hA.mem_toFinset.2 ha)
  rw [hvar]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith) 2

/-- `𝓕` is totally bounded for `ρ_P` under a Kiefer–Müller law on `[0, M] × 𝓕`, `M > 0`:
`M^{-1/2} ℤ(M, ·)` is a tight Brownian bridge (`IsKieferMullerLaw.map_timeSliceLInf`) and
Example 1.5.10 applies. -/
theorem IsKieferMullerLaw.exists_finite_centredL2Dist_lt (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (hM : 0 < M) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set 𝓕, A.Finite ∧ ∀ f : 𝓕, ∃ a ∈ A,
      centredL2Dist P f a < ε := by
  obtain ⟨hp, ht, hm⟩ := h.map_timeSliceLInf hf2 ⟨M, hM.le, le_rfl⟩ hM
  have hF2 : ∀ f : 𝓕, MemLp (f : 𝒳 → ℝ) 2 P := fun f => hf2 _ f.2
  have hc := isCenteredGaussianProcess_of_bridge (F := fun f : 𝓕 => (f : 𝒳 → ℝ)) hF2 hm
  have hinc : HasGaussianIncrements (K.map (timeSliceLInf ⟨M, hM.le, le_rfl⟩)) := fun s t =>
    ⟨_, _, (hc.isGaussianProcess.hasGaussianLaw_fun_sub (s := s) (t := t)).map_eq_gaussianReal⟩
  obtain ⟨hnet, -⟩ := hinc.totallyBoundedLpPaths ht two_pos
  simp only [lpSemimetric_two_eq_centredL2Dist hF2 hm] at hnet
  exact hnet

/-- The natural semimetric `|s − t| + ρ_P(f − g)` on `[0, M] × 𝓕` (p. 317), with
`ρ_P(f − g) = sd_P(f − g)` (`centredL2Dist`). -/
noncomputable def seqNaturalDist (P : Measure 𝒳) {M : ℝ} {𝓕 : Set (𝒳 → ℝ)}
    (p q : Set.Icc (0 : ℝ) M × 𝓕) : ℝ :=
  |(p.1 : ℝ) - q.1| + (centredL2Dist P p.2 q.2).toReal

/-- `ρ₂² ≤ S |s − t| + M ρ_P²(f − g)` on `[0, M] × 𝓕` if `σ²(f) ≤ S` on `𝓕`, in terms of
`E(z(p) − z(q))²`. -/
theorem IsKieferMullerLaw.incMoment_two_le (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) {S : ℝ} (hS : ∀ f ∈ 𝓕, Var[f; P] ≤ S)
    (p q : Set.Icc (0 : ℝ) M × 𝓕) :
    incMoment K 2 p q ≤ ENNReal.ofReal (S * |(p.1 : ℝ) - q.1| +
      M * (centredL2Dist P p.2 q.2).toReal ^ 2) := by
  rw [h.incMoment_two_eq hf2, kieferMuller_increment_eq (hf2 _ p.2.2) (hf2 _ q.2.2)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv : (if (q.1 : ℝ) < p.1 then Var[(p.2 : 𝒳 → ℝ); P] else Var[(q.2 : 𝒳 → ℝ); P]) ≤ S := by
    split_ifs
    · exact hS _ p.2.2
    · exact hS _ q.2.2
  have hm : min (p.1 : ℝ) q.1 ≤ M := (min_le_left _ _).trans p.1.2.2
  have hρ : 0 ≤ (centredL2Dist P p.2 q.2).toReal ^ 2 := sq_nonneg _
  rw [mul_comm S]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hm hρ)

/-- **Almost all paths of a Kiefer–Müller law are uniformly continuous for the natural
semimetric** `|s − t| + ρ_P(f − g)` (p. 317), for `M > 0` and `𝓕 ⊆ L₂(P)`. -/
theorem IsKieferMullerLaw.ae_isUniformContinuousFor_seqNaturalDist
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (h : IsKieferMullerLaw P M K) (hM : 0 < M) :
    ∀ᵐ (z : LInf (Set.Icc (0 : ℝ) M × 𝓕)) ∂K, IsUniformContinuousFor (seqNaturalDist P) z := by
  have := h.1
  have hc := h.isCenteredGaussianProcess hf2
  have hinc : HasGaussianIncrements K := fun s t =>
    ⟨_, _, (hc.isGaussianProcess.hasGaussianLaw_fun_sub (s := s) (t := t)).map_eq_gaussianReal⟩
  obtain ⟨-, huc⟩ := hinc.totallyBoundedLpPaths h.2.1 two_pos
  obtain ⟨A, hA, hcov⟩ := h.exists_finite_centredL2Dist_lt hf2 hM 1 one_pos
  obtain ⟨S, hS0, hS⟩ := exists_variance_le_of_net hf2 hA hcov
  filter_upwards [huc] with z hz ε hε
  obtain ⟨δ, hδ, hzδ⟩ := hz ε hε
  have hδ1 : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set d : ℝ := (min δ 1).toReal ^ 2 with hd
  have hd0 : 0 < d := pow_pos (ENNReal.toReal_pos (lt_min hδ one_pos).ne' hδ1) 2
  set η : ℝ := min 1 (d / (S + M + 1)) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη0, fun p q hpq => hzδ p q ?_⟩
  rw [lpSemimetric_lt_iff, show max (2 : ℝ) 1 = 2 by norm_num]
  simp only [seqNaturalDist] at hpq
  have hρ0 := ENNReal.toReal_nonneg (a := centredL2Dist P p.2 q.2)
  have hst : |(p.1 : ℝ) - q.1| < η := by linarith
  have hρ : (centredL2Dist P p.2 q.2).toReal < η := by linarith [abs_nonneg ((p.1 : ℝ) - q.1)]
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ d / (S + M + 1) := min_le_right _ _
  have key : S * |(p.1 : ℝ) - q.1| + M * (centredL2Dist P p.2 q.2).toReal ^ 2 < d := by
    have h1 : S * |(p.1 : ℝ) - q.1| ≤ S * η := mul_le_mul_of_nonneg_left hst.le hS0
    have h2 : (centredL2Dist P p.2 q.2).toReal ^ 2 ≤ η := by nlinarith
    have h3 : M * (centredL2Dist P p.2 q.2).toReal ^ 2 ≤ M * η :=
      mul_le_mul_of_nonneg_left h2 hM.le
    have h4 : (S + M) * η ≤ (S + M) * (d / (S + M + 1)) :=
      mul_le_mul_of_nonneg_left hη2 (by positivity)
    have h5 : (S + M) * (d / (S + M + 1)) < d := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  calc incMoment K 2 p q ≤ ENNReal.ofReal (S * |(p.1 : ℝ) - q.1| +
        M * (centredL2Dist P p.2 q.2).toReal ^ 2) := h.incMoment_two_le hf2 hS p q
    _ < ENNReal.ofReal d := (ENNReal.ofReal_lt_ofReal_iff hd0).2 key
    _ = min δ 1 ^ (2 : ℝ) := by
        rw [ENNReal.rpow_two, hd, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hδ1]
    _ ≤ δ ^ (2 : ℝ) := ENNReal.rpow_le_rpow (min_le_left _ _) (by norm_num)

/-- `[0, M] × 𝓕` is totally bounded for the natural semimetric under a Kiefer–Müller law,
`M > 0` (p. 317). -/
theorem IsKieferMullerLaw.totallyBounded_seqNaturalDist (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (hM : 0 < M) :
    ∀ ε : ℝ, 0 < ε → ∃ A : Set (Set.Icc (0 : ℝ) M × 𝓕), A.Finite ∧
      ∀ p, ∃ a ∈ A, seqNaturalDist P p a < ε := by
  intro ε hε
  obtain ⟨B, hB, hBcov⟩ :=
    h.exists_finite_centredL2Dist_lt hf2 hM (ENNReal.ofReal (ε / 2)) (by positivity)
  have : CompactSpace (Set.Icc (0 : ℝ) M) := isCompact_iff_compactSpace.1 isCompact_Icc
  obtain ⟨t, -, ht, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ (X := Set.Icc (0 : ℝ) M)).totallyBounded (ε / 2) (by positivity)
  refine ⟨t ×ˢ B, ht.prod hB, fun p => ?_⟩
  obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 (hcov (mem_univ p.1))
  obtain ⟨g, hg, hpg⟩ := hBcov p.2
  refine ⟨(s, g), ⟨hs, hg⟩, ?_⟩
  have h1 : |(p.1 : ℝ) - s| < ε / 2 := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hps
    exact hps
  have h2 : (centredL2Dist P p.2 g).toReal < ε / 2 := ENNReal.toReal_lt_of_lt_ofReal hpg
  simp only [seqNaturalDist]
  linarith

/-- **The intrinsic semimetric `ρ₂` of p. 317** under a Kiefer–Müller law:
`ρ₂((s, f), (t, g)) = (|s − t| (σ²(f) 1{s > t} + σ²(g) 1{s ≤ t}) + (s ∧ t) ρ_P²(f − g))^{1/2}`.
-/
theorem IsKieferMullerLaw.lpSemimetric_two_toReal (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (p q : Set.Icc (0 : ℝ) M × 𝓕) :
    (lpSemimetric K 2 p q).toReal = √(|(p.1 : ℝ) - q.1| *
      (if (q.1 : ℝ) < p.1 then Var[(p.2 : 𝒳 → ℝ); P] else Var[(q.2 : 𝒳 → ℝ); P]) +
        min (p.1 : ℝ) q.1 * (centredL2Dist P p.2 q.2).toReal ^ 2) := by
  have hV : 0 ≤ (if (q.1 : ℝ) < p.1 then Var[(p.2 : 𝒳 → ℝ); P] else
      Var[(q.2 : 𝒳 → ℝ); P]) := by
    split_ifs <;> exact variance_nonneg _ _
  have hm : 0 ≤ min (p.1 : ℝ) q.1 := le_min p.1.2.1 q.1.2.1
  have hnn : 0 ≤ |(p.1 : ℝ) - q.1| *
      (if (q.1 : ℝ) < p.1 then Var[(p.2 : 𝒳 → ℝ); P] else Var[(q.2 : 𝒳 → ℝ); P]) +
        min (p.1 : ℝ) q.1 * (centredL2Dist P p.2 q.2).toReal ^ 2 := by positivity
  rw [lpSemimetric, h.incMoment_two_eq hf2,
    kieferMuller_increment_eq (hf2 _ p.2.2) (hf2 _ q.2.2), ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hnn, Real.sqrt_eq_rpow]
  norm_num

/-- `ρ₂` is finite under a Kiefer–Müller law. -/
theorem IsKieferMullerLaw.lpSemimetric_ne_top (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (p q : Set.Icc (0 : ℝ) M × 𝓕) :
    lpSemimetric K 2 p q ≠ ∞ := by
  rw [lpSemimetric, h.incMoment_two_eq hf2]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-- **The comparison of `ρ₂` with the natural semimetric** (corrected form of p. 317): if
`σ²(f) ≤ S` on `𝓕`, then `ρ₂² ≤ S |s − t| + M ρ_P²(f − g)` on `[0, M] × 𝓕`. -/
theorem IsKieferMullerLaw.lpSemimetric_two_toReal_sq_le (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) {S : ℝ} (hS : ∀ f ∈ 𝓕, Var[f; P] ≤ S)
    (p q : Set.Icc (0 : ℝ) M × 𝓕) :
    (lpSemimetric K 2 p q).toReal ^ 2 ≤
      S * |(p.1 : ℝ) - q.1| + M * (centredL2Dist P p.2 q.2).toReal ^ 2 := by
  have hS0 : 0 ≤ S := (variance_nonneg _ _).trans (hS _ p.2.2)
  have hM0 : 0 ≤ M := p.1.2.1.trans p.1.2.2
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.incMoment_two_le hf2 hS p q)
  rw [ENNReal.toReal_ofReal (by positivity)] at hle
  have hfin : incMoment K 2 p q ≠ ∞ := by
    rw [h.incMoment_two_eq hf2]
    exact ENNReal.ofReal_ne_top
  have heq : (lpSemimetric K 2 p q).toReal ^ 2 = (incMoment K 2 p q).toReal := by
    rw [lpSemimetric, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul
      ENNReal.toReal_nonneg]
    norm_num
  rw [heq]
  exact hle

/-- **The comparison of p. 317 for the square of `ρ₂`**: if `σ²(f) ≤ S` on `𝓕` and `𝓕` is
bounded for `ρ_P` (`ρ_P(f − g) ≤ D` on `𝓕`), then
`ρ₂² ≤ max(S, M D) (|s − t| + ρ_P(f − g))` on `[0, M] × 𝓕`. This is the book's sentence read as a
bound on the displayed square; the boundedness of `𝓕` for `ρ_P` is what it needs. -/
theorem IsKieferMullerLaw.lpSemimetric_two_toReal_sq_le_mul_seqNaturalDist
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (h : IsKieferMullerLaw P M K) {S D : ℝ}
    (hS : ∀ f ∈ 𝓕, Var[f; P] ≤ S)
    (hD : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, (centredL2Dist P f g).toReal ≤ D)
    (p q : Set.Icc (0 : ℝ) M × 𝓕) :
    (lpSemimetric K 2 p q).toReal ^ 2 ≤ max S (M * D) * seqNaturalDist P p q := by
  have hS0 : 0 ≤ S := (variance_nonneg _ _).trans (hS _ p.2.2)
  have hM0 : 0 ≤ M := p.1.2.1.trans p.1.2.2
  have h1 := h.lpSemimetric_two_toReal_sq_le hf2 hS p q
  have hρ0 := ENNReal.toReal_nonneg (a := centredL2Dist P p.2 q.2)
  have hρD := hD _ p.2.2 _ q.2.2
  have h2 : M * (centredL2Dist P p.2 q.2).toReal ^ 2 ≤
      (M * D) * (centredL2Dist P p.2 q.2).toReal := by
    rw [sq, ← mul_assoc, mul_assoc M D]
    rw [mul_assoc M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρD hρ0) hM0
  have h3 : S * |(p.1 : ℝ) - q.1| ≤ max S (M * D) * |(p.1 : ℝ) - q.1| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h4 : (M * D) * (centredL2Dist P p.2 q.2).toReal ≤
      max S (M * D) * (centredL2Dist P p.2 q.2).toReal :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0
  simp only [seqNaturalDist]
  linarith

/-- **The sentence of p. 317, read literally for `ρ₂`, is false**: if `M > 0` and some `f ∈ 𝓕`
has `σ²(f) > 0`, no constant `C` gives `ρ₂ ≤ C (|s − t| + ρ_P(f − g))` on `[0, M] × 𝓕`, since
`ρ₂((r, f), (0, f)) = √(r σ²(f))` while the natural distance is `r`. This is a misstatement (a
missing square on `ρ₂`, or a missing `^{1/2}` on `|s − t|`) with no effect downstream; the squared
form holds (`IsKieferMullerLaw.lpSemimetric_two_toReal_sq_le_mul_seqNaturalDist`). -/
theorem IsKieferMullerLaw.not_exists_lpSemimetric_le_mul_seqNaturalDist
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (h : IsKieferMullerLaw P M K) (hM : 0 < M) {f : 𝒳 → ℝ}
    (hf : f ∈ 𝓕) (hv : 0 < Var[f; P]) :
    ¬ ∃ C : ℝ, ∀ p q, (lpSemimetric K 2 p q).toReal ≤ C * seqNaturalDist P p q := by
  rintro ⟨C, hC⟩
  set v := Var[f; P] with hvdef
  set r : ℝ := min M (v / (2 * (C ^ 2 + 1))) with hr
  have hr0 : 0 < r := lt_min hM (by positivity)
  have hrM : r ≤ M := min_le_left _ _
  have hrv : r ≤ v / (2 * (C ^ 2 + 1)) := min_le_right _ _
  have hself : centredL2Dist P f f = 0 := by simp [centredL2Dist]
  have h1 := hC (⟨r, hr0.le, hrM⟩, ⟨f, hf⟩) (⟨0, le_rfl, hM.le⟩, ⟨f, hf⟩)
  rw [h.lpSemimetric_two_toReal hf2] at h1
  simp only [seqNaturalDist, hself, sub_zero, abs_of_pos hr0, hr0, ↓reduceIte, min_eq_right hr0.le,
    zero_mul, add_zero, ENNReal.toReal_zero] at h1
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (by positivity)] at h2
  have h3 : v ≤ C ^ 2 * r := by
    have h4 : r * v ≤ r * (C ^ 2 * r) := by nlinarith
    exact le_of_mul_le_mul_left h4 hr0
  have h5 : C ^ 2 * (v / (2 * (C ^ 2 + 1))) < v := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have h6 : C ^ 2 * r ≤ C ^ 2 * (v / (2 * (C ^ 2 + 1))) :=
    mul_le_mul_of_nonneg_left hrv (sq_nonneg _)
  linarith

/-- Almost all paths of a Kiefer–Müller law are uniformly continuous for the real-valued
intrinsic semimetric `ρ₂` (Lemma 1.5.9 for the tight law). -/
theorem IsKieferMullerLaw.ae_isUniformContinuousFor_lpSemimetric (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) :
    ∀ᵐ (z : LInf (Set.Icc (0 : ℝ) M × 𝓕)) ∂K,
      IsUniformContinuousFor (fun p q => (lpSemimetric K 2 p q).toReal) z := by
  have := h.1
  filter_upwards [ae_uniformContinuous_lpSemimetric h.2.1 2] with z hz ε hε
  obtain ⟨δ, hδ, hzδ⟩ := hz ε hε
  have hδ1 : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min δ 1).toReal, ENNReal.toReal_pos (lt_min hδ one_pos).ne' hδ1,
    fun p q hpq => hzδ p q ?_⟩
  exact ((ENNReal.toReal_lt_toReal (h.lpSemimetric_ne_top hf2 p q) hδ1).1 hpq).trans_le
    (min_le_left _ _)

/-- **The version of the Kiefer–Müller process with uniformly continuous paths** (p. 317): for a
Kiefer–Müller law `K` on `ℓ^∞([0, M] × 𝓕)`, `M > 0`, `𝓕 ⊆ L₂(P)`, there is a measurable
`Y : ℓ^∞ → ℓ^∞` with `Y = id` `K`-almost surely and `K ∘ Y⁻¹ = K`, such that every path `Y z` is
bounded and uniformly continuous both for the natural semimetric `|s − t| + ρ_P(f − g)` and for
the intrinsic semimetric `ρ₂`; the process `(p, z) ↦ Y z p` on `(ℓ^∞, K)` is a centred Gaussian
process with covariance `(s ∧ t)(Pfg − PfPg)`. -/
theorem IsKieferMullerLaw.exists_uniformContinuous_version (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (hM : 0 < M) :
    ∃ Y : LInf (Set.Icc (0 : ℝ) M × 𝓕) → LInf (Set.Icc (0 : ℝ) M × 𝓕), Measurable Y ∧
      (∀ z, IsUniformContinuousFor (seqNaturalDist P) (Y z)) ∧
      (∀ z, IsUniformContinuousFor (fun p q => (lpSemimetric K 2 p q).toReal) (Y z)) ∧
      (∀ᵐ z ∂K, Y z = z) ∧ K.map Y = K ∧
      IsCenteredGaussianProcess (fun p (z : LInf (Set.Icc (0 : ℝ) M × 𝓕)) => Y z p)
        (fun p q => kieferMullerCov P p.1 q.1 p.2 q.2) K := by
  obtain ⟨Y, hYm, hYuc, hYae, hYmap⟩ := exists_version_isUniformContinuousFor K
    (fun b : Bool => if b then seqNaturalDist P else fun p q => (lpSemimetric K 2 p q).toReal)
    (fun b => by
      cases b
      · simpa using h.ae_isUniformContinuousFor_lpSemimetric hf2
      · simpa using h.ae_isUniformContinuousFor_seqNaturalDist hf2 hM)
  refine ⟨Y, hYm, fun z => by simpa using hYuc z true, fun z => by simpa using hYuc z false,
    hYae, hYmap, (h.isCenteredGaussianProcess hf2).congr fun p => ?_⟩
  filter_upwards [hYae] with z hz
  rw [hz]

omit [IsProbabilityMeasure P] in
/-- A tight Borel law on `ℓ^∞([0, 1] × 𝓕)` whose marginals integrate bounded continuous
functions as the centred Gaussian laws with the Kiefer–Müller covariance is a Kiefer–Müller law
(the form of the limit in `IsDonsker.exists_weakConv_seqEmpProcLInfOf`). -/
theorem isKieferMullerLaw_of_integral_eq {𝓕 : Set (𝒳 → ℝ)}
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} (hν : IsProbabilityMeasure ν)
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ ν C)
    (hm : ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) (b : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ z, b (coordVec c z) ∂ν = ∫ v, b v ∂(multivariateGaussian 0
        (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2))) :
    IsKieferMullerLaw P 1 ν := by
  refine ⟨hν, hνt, fun k c => ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map (continuous_coordVec c).measurable.aemeasurable
    g.continuous.aestronglyMeasurable]
  exact hm k c g

/-- **Theorem 2.12.1 with the description of the limit of p. 317**: for a nonempty `P`-Donsker
class of measurable functions (no further hypothesis), `ℤₙ` converges weakly in
`ℓ^∞([0, 1] × 𝓕)` to the Kiefer–Müller law `ν`; `[0, 1] × 𝓕` is totally bounded for `ρ₂`
(`TotallyBoundedLpPaths ν 2`, with almost all paths uniformly `ρ₂`-continuous) and for the
natural semimetric; and there is a version `Y` of the coordinate process all of whose paths are
bounded and uniformly continuous for both semimetrics. -/
theorem IsDonsker.exists_weakConv_seqEmpProcLInfOf_uniformContinuousVersion {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsKieferMullerLaw P 1 ν ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P hD.1 n (fun i => canonSample i ω)) atTop ν ∧
      TotallyBoundedLpPaths ν 2 ∧
      (∀ ε : ℝ, 0 < ε → ∃ A : Set (Set.Icc (0 : ℝ) 1 × 𝓕), A.Finite ∧
        ∀ p, ∃ a ∈ A, seqNaturalDist P p a < ε) ∧
      ∃ Y : LInf (Set.Icc (0 : ℝ) 1 × 𝓕) → LInf (Set.Icc (0 : ℝ) 1 × 𝓕), Measurable Y ∧
        (∀ z, IsUniformContinuousFor (seqNaturalDist P) (Y z)) ∧
        (∀ z, IsUniformContinuousFor (fun p q => (lpSemimetric ν 2 p q).toReal) (Y z)) ∧
        (∀ᵐ z ∂ν, Y z = z) ∧ ν.map Y = ν ∧
        IsCenteredGaussianProcess (fun p (z : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)) => Y z p)
          (fun p q => kieferMullerCov P p.1 q.1 p.2 q.2) ν := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  obtain ⟨ν, hν, hνt, hw, hm⟩ := hD.exists_weakConv_seqEmpProcLInfOf hFm hD.1
  have hKM := isKieferMullerLaw_of_integral_eq hν hνt hm
  have hc := hKM.isCenteredGaussianProcess hf2
  have hinc : HasGaussianIncrements ν := fun s t =>
    ⟨_, _, (hc.isGaussianProcess.hasGaussianLaw_fun_sub (s := s) (t := t)).map_eq_gaussianReal⟩
  exact ⟨ν, hKM, hw, hinc.totallyBoundedLpPaths hνt two_pos,
    hKM.totallyBounded_seqNaturalDist hf2 one_pos,
    hKM.exists_uniformContinuous_version hf2 one_pos⟩

/-- The half-value step at `0` has positive variance under `N(0, 1)`. -/
theorem variance_halfStep_gaussianReal_pos : 0 < Var[halfStep 0; gaussianReal 0 1] := by
  have h := kieferMullerCov_halfStep_pos (gaussianReal 0 1) one_pos (μ := 0)
    (fun h => by simpa [Real.volume_Iio] using gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
    (fun h => by simpa [Real.volume_Ioi] using gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
  rwa [kieferMullerCov_eq_mul_covariance, min_self, one_mul,
    covariance_self (measurable_halfStep 0).aemeasurable] at h

/-- **Non-vacuity**, and an instance of the failure of the comparison of p. 317: for the
half-value steps under `N(0, 1)` (a Donsker class that is not pointwise separable,
`not_isPointwiseSeparable_halfStepClass`) the sequential
empirical process converges to the Kiefer–Müller law `ν`, to which
`IsDonsker.exists_weakConv_seqEmpProcLInfOf_uniformContinuousVersion` applies, and no constant
`C` gives `ρ₂ ≤ C (|s − t| + ρ_P(f − g))`. -/
theorem exists_isKieferMullerLaw_not_lpSemimetric_le_halfStepClass :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × halfStepClass)),
      IsKieferMullerLaw (gaussianReal 0 1) 1 ν ∧
      WeakConv (fun _ : ℕ => canonLaw (gaussianReal 0 1))
        (fun n ω => seqEmpProcLInfOf (gaussianReal 0 1) (isDonsker_halfStepClass _).1 n
          (fun i => canonSample i ω)) atTop ν ∧
      ¬ ∃ C : ℝ, ∀ p q, (lpSemimetric ν 2 p q).toReal ≤
        C * seqNaturalDist (gaussianReal 0 1) p q := by
  have : Nonempty halfStepClass := ⟨⟨halfStep 0, 0, rfl⟩⟩
  have hFm : ∀ f ∈ halfStepClass, Measurable f := by
    rintro _ ⟨μ, rfl⟩
    exact measurable_halfStep μ
  have hD := isDonsker_halfStepClass (gaussianReal 0 1)
  obtain ⟨ν, hKM, hw, -⟩ := hD.exists_weakConv_seqEmpProcLInfOf_uniformContinuousVersion hFm
  exact ⟨ν, hKM, hw, hKM.not_exists_lpSemimetric_le_mul_seqNaturalDist
    (fun f hf => hD.memLp_two hf (hFm f hf)) one_pos ⟨0, rfl⟩
    variance_halfStep_gaussianReal_pos⟩

end EmpiricalProcess
