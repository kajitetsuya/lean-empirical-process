/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSampleAlternativesResampling

/-!
# Critical values of the `K`-sample tests under fixed alternatives

van der Vaart and Wellner (2023), §3.8: p. 509 (`c̃_{m,n} → c_H`, the upper `α`-quantile of
the norm of the limit under the pooled law `H`) and p. 511 (`ĉ_{m,n} → c_H`), stated in the book
for two samples, extended to the test of Problem 3.8.2 (p. 512) based on `‖K‖_𝓕` for `k + 1`
independent samples with different laws `P₀, …, P_k`.

Let `nⱼ/N → rⱼ > 0` and `H = ∑ⱼ rⱼ Pⱼ` (`kSampleMix`). Under a fixed alternative the statistic
`‖K‖_𝓕` diverges, but the bootstrap and permutation critical values converge to the upper
`α`-quantile `c_α` of `‖∑_{j=1}^{k} 𝔾_{H,j}²‖_𝓕` for i.i.d. `H`-Brownian bridges `𝔾_{H,j}`.

## Main results

* `exists_kSampleSqSum_limit_of_isTight`: from a tight law with centred normal marginals
  `N(0, S c)`, a tight law with the marginals of `∑_{j<k} Zⱼ²`, `Zⱼ` i.i.d. `N(0, S c)`.
* `isStrictUpperQuantile_map_norm_of_kSampleSqSum`: **the norm of `∑_{j<k} 𝔾ⱼ²` crosses every
  `α ∈ (0, 1)` strictly at its upper `α`-quantile**, for any tight centred Gaussian `𝔾`. The
  proof writes `‖∑ⱼ 𝔾ⱼ²‖_T = ‖𝕃‖²_{T×B}` for the centred Gaussian process
  `𝕃(t, v) = ∑ⱼ vⱼ 𝔾ⱼ(t)` indexed by `T` times the closed unit ball `B` of `ℝ^k`, and applies
  Corollary A.2.10 (p. 610) to `𝕃`. This discharges the crossing hypothesis of the library's
  critical-value theorems for `‖K‖_𝓕`. The absence of an atom at a positive point is
  `measure_singleton_map_norm_of_kSampleSqSum` (`EmpiricalProcess.Statistics.KSampleExactLevel`).
* `upperQuantile_map_norm_pos_of_kSampleSqSum`: the upper `α`-quantile is positive when
  `k ≥ 1` and `𝔾` has a coordinate of nonzero variance.
* `tendsto_measure_kSamplePool_moments_pi`: the data conditions of the permutation theorem
  (bounded pooled second moment and the Lindeberg condition of an envelope) for samples with
  different laws.
* `exists_tendstoOuterProb_kSampleBootCritVal_of_donsker`,
  `exists_tendstoOuterProb_kSamplePermCritVal_of_donsker`: **convergence of the bootstrap and
  permutation critical values under fixed alternatives**, with every hypothesis discharged from
  the Donsker properties under every `Pⱼ`, pointwise measurability, an envelope in every
  `L₂(Pⱼ)` (measurable for the permutation version) and `nⱼ/N → rⱼ > 0`: the conditional laws of
  `‖K̂‖_𝓕` and `‖K̃‖_𝓕` converge in outer probability to the law of `‖∑_{j=1}^{k} 𝔾_{H,j}²‖_𝓕`,
  and `ĉ_α, c̃_α → c_α` in outer probability for every `α ∈ (0, 1)`.
* `tendstoOuterProb_kSampleCritVal_shiftedTwoPoint_three`: non-vacuity with three samples from
  three different two-point laws and the class of rational half-line indicators, with a
  non-degenerate limit (`c_α > 0`).

## Relation to the book

* The book treats two samples and obtains `c̃_{m,n} → c_H` from the positive density of
  `‖𝔾_H‖_𝓕` (Beran and Millar (1986)); here the strict crossing follows from Corollary A.2.10,
  for any number of samples. For two samples the limit is the law of `‖𝔾_H‖²_𝓕`
  (`map_norm_eq_map_sq_of_kSample_one`).
* The book's Donsker hypotheses are replaced by the library's `L₂` Donsker conditions
  (`IsDonskerL2`) under every `Pⱼ` with pointwise measurability and an envelope in every
  `L₂(Pⱼ)`; the `H`-Donsker property is not used.
* Probabilities of events in the data are outer probabilities; no measurability of the critical
  values is assumed.

## Not formalized

* Almost sure convergence of the permutation critical values under alternatives; for the
  bootstrap critical values see `EmpiricalProcess.Statistics.KSampleResamplingAS`.
* Some `rⱼ = 0`: the bootstrap of the `j`th block uses the resample size `nⱼ`, which must be at
  least a fixed fraction of `N`, and the permutation theorem assumes every `rⱼ > 0`.
* Power under contiguous alternatives.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace EmpiricalProcess

/-! ### The law of `∑_{j<k} 𝔾ⱼ²` from the law of `𝔾` -/

section SqSum

variable {T : Type*} [Nonempty T]

private lemma continuous_restrict_first {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] (f : A → B → C)
    (hf : Continuous fun p : A × B => f p.1 p.2) (a : A) : Continuous (f a) := by
  exact hf.comp (show Continuous (fun x : B => (a, x)) from continuous_const.prodMk continuous_id)

/-- **The law of `∑_{j<k} 𝔾ⱼ²` for i.i.d. copies of a tight Gaussian law**: if `ν_P` is a tight
Borel law on `ℓ^∞(T)` with centred Gaussian marginals `N(0, S c)`, then for every `k` there is a
tight Borel law on `ℓ^∞(T)` whose marginal at `c = (t₁, …, t_d)` is the law of `∑_{j<k} Zⱼ²`
(squares coordinatewise) for i.i.d. `Zⱼ ∼ N(0, S c)`. It is unique
(`measure_eq_of_map_coordVec_eq_of_isTight`). -/
theorem exists_kSampleSqSum_limit_of_isTight {νP : Measure (LInf T)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → T) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hmP : ∀ d (c : Fin d → T), νP.map (coordVec c) = multivariateGaussian 0 (S d c)) (k : ℕ) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ∀ d (c : Fin d → T), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum := by
  set u₀ : Fin (k + 1) → ℝ := Pi.single 0 1 with hu₀
  have hsum : ∑ j, u₀ j ^ 2 = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1)) (fun j _ hj => by simp [hu₀, hj]) (by simp)]
    simp [hu₀]
  have hid : WeakConv (fun _ : ℕ => νP) (fun _ x => x) atTop νP := fun f => by
    have e : outerExp νP (fun x => f x) = ∫ x, f x ∂νP := by
      simpa using outerExp_comp_eq_integral_map (μ' := νP) measurable_id f
    exact (tendsto_const_nhds (x := ∫ x, f x ∂νP)).congr fun _ => e.symm
  have hAT : AsymptoticallyTight (fun _ : ℕ => νP) (fun _ x => x) atTop :=
    hid.asymptoticallyTight_of_isTight htP
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure (Fin (k + 1) → LInf T),
      μ = fun _ => Measure.pi fun _ : Fin (k + 1) => νP := ⟨_, rfl⟩
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by rw [hμ]; infer_instance
  have hATj : ∀ j : Fin (k + 1), AsymptoticallyTight μ (fun _ ω => ω j) atTop := fun j => by
    rw [hμ]
    exact AsymptoticallyTight.comp_eval_pi (fun _ : Fin (k + 1) => νP) j
      (X := fun (_ : ℕ) (x : LInf T) => x) hAT
  have hvec : AsymptoticallyTight μ (fun _ ω (j : Fin (k + 1)) => ω j) atTop :=
    asymptoticallyTight_pi (X := fun j _ (ω : Fin (k + 1) → LInf T) => ω j) hATj
  have htight : AsymptoticallyTight μ (fun _ ω => kSampleChiSqMap u₀ ω) atTop :=
    hvec.comp_continuous (g := fun g => kSampleChiSqMap u₀ g)
      (continuous_restrict_first (fun u (z : Fin (k + 1) → LInf T) => kSampleChiSqMap u z)
        continuous_kSampleChiSqMap u₀)
  have hmarg : ∀ d (c : Fin d → T),
      WeakConv μ (fun _ ω => coordVec c (kSampleChiSqMap u₀ ω)) atTop
      ((Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum) := by
    intro d c
    have hY : ∀ _ : Fin (k + 1), WeakConv (fun _ : ℕ => νP) (fun _ x => coordVec c x) atTop
        (multivariateGaussian 0 (S d c)) := fun _ => by
      rw [← hmP]
      exact hid.map (continuous_coordVec c)
    have hcore := weakConv_pi_map_of_tendsto (fun _ : Fin (k + 1) => νP)
      (fun _ _ => (continuous_coordVec c).measurable) hY (tendsto_const_nhds (x := u₀))
      (Φ := fun p => kSampleQuad p.1 p.2) continuous_kSampleQuad
    rw [map_kSampleQuad_pi_multivariateGaussian (hS d c) hsum] at hcore
    rw [hμ]
    refine fun f => (hcore f).congr fun i => ?_
    simp only [coordVec_kSampleChiSqMap]
  obtain ⟨ν, hν, htν, -, hint⟩ := exists_weakConv_of_asymptoticallyTight
    (Lm := fun d c => (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map
      kSampleSqSum) htight hmarg
  exact ⟨ν, hν, htν, fun d c => map_coordVec_eq (hint d c)⟩

end SqSum

/-! ### The pairwise limit from the law of one bridge -/

section PairLimit

variable {I : Type*} {k : ℕ}

/-- **The pairwise limit law from a tight Gaussian law**: if `ν_P` is a tight Borel law on
`ℓ^∞(I)` with centred normal marginals `N(0, S c)`, then for every weight vector `u` there is a
tight Borel law on `ℓ^∞(Fin k × Fin k × I)` whose marginal at `(iₐ, jₐ, tₐ)ₐ` is the law of
`(u(jₐ) Z_{iₐ}(a) − u(iₐ) Z_{jₐ}(a))ₐ` for i.i.d. `Zⱼ ∼ N(0, S (tₐ)ₐ)` (the law of
`kSamplePairMap u` of `k` i.i.d. copies of `𝔾 ∼ ν_P`). -/
theorem exists_kSamplePairMap_limit_of_isTight [NeZero k] [Nonempty I]
    {νP : Measure (LInf I)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf I), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → I) → Matrix (Fin d) (Fin d) ℝ}
    (hmP : ∀ d (c : Fin d → I), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    (u : Fin k → ℝ) :
    ∃ ν : Measure (LInf (Fin k × Fin k × I)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Fin k × Fin k × I)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ∀ d (c : Fin d → Fin k × Fin k × I), ν.map (coordVec c) =
        (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
          (kSamplePairVec u (fun a => (c a).1) (fun a => (c a).2.1)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure (Fin k → LInf I),
      μ = fun _ => Measure.pi fun _ : Fin k => νP := ⟨_, rfl⟩
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by rw [hμ]; infer_instance
  have hid : WeakConv (fun _ : ℕ => νP) (fun _ x => x) atTop νP := fun f => by
    have e : outerExp νP (fun x => f x) = ∫ x, f x ∂νP := by
      simpa using outerExp_comp_eq_integral_map (μ' := νP) measurable_id f
    exact (tendsto_const_nhds (x := ∫ x, f x ∂νP)).congr fun _ => e.symm
  have hAT : AsymptoticallyTight (fun _ : ℕ => νP) (fun _ x => x) atTop :=
    hid.asymptoticallyTight_of_isTight htP
  have hATj : ∀ j : Fin k, AsymptoticallyTight μ (fun _ ω => ω j) atTop := fun j => by
    rw [hμ]
    exact AsymptoticallyTight.comp_eval_pi (fun _ : Fin k => νP) j
      (X := fun (_ : ℕ) (x : LInf I) => x) hAT
  have hvec : AsymptoticallyTight μ (fun _ ω (j : Fin k) => ω j) atTop :=
    asymptoticallyTight_pi (X := fun j _ (ω : Fin k → LInf I) => ω j) hATj
  have hY : AsymptoticallyTight μ (fun _ ω => kSamplePairMap u ω) atTop :=
    hvec.comp_continuous (g := fun g => kSamplePairMap u g)
      (continuous_restrict_first (fun u (z : Fin k → LInf I) => kSamplePairMap u z)
        continuous_kSamplePairMap u)
  have hmY : ∀ d (c : Fin d → Fin k × Fin k × I),
      WeakConv μ (fun _ ω => coordVec c (kSamplePairMap u ω)) atTop
        ((Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d fun a => (c a).2.2)).map
          (kSamplePairVec u (fun a => (c a).1) (fun a => (c a).2.1))) := by
    intro d c
    have hYc : ∀ _ : Fin k, WeakConv (fun _ : ℕ => νP)
        (fun _ x => coordVec (fun a => (c a).2.2) x) atTop
        (multivariateGaussian 0 (S d fun a => (c a).2.2)) := fun _ => by
      rw [← hmP]
      exact hid.map (continuous_coordVec _)
    have hcore := weakConv_pi_map_of_tendsto (fun _ : Fin k => νP)
      (fun _ _ => (continuous_coordVec (fun a => (c a).2.2)).measurable) hYc
      (tendsto_const_nhds (x := (0 : ℝ)))
      (Φ := fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin d)) =>
        kSamplePairVec u (fun a => (c a).1) (fun a => (c a).2.1) p.2)
      ((continuous_restrict_first
        (fun w (z : Fin k → EuclideanSpace ℝ (Fin d)) =>
          kSamplePairVec w (fun a => (c a).1) (fun a => (c a).2.1) z)
        (continuous_kSamplePairVec _ _) u).comp continuous_snd)
    rw [hμ]
    refine fun f => (hcore f).congr fun i => ?_
    simp only [coordVec_kSamplePairMap]
  obtain ⟨ν, hν, htν, -, hint⟩ :=
    exists_weakConv_of_asymptoticallyTight (T := Fin k × Fin k × I) _ hY hmY
  exact ⟨ν, hν, htν, fun d c => map_coordVec_eq (hint d c)⟩

end PairLimit

/-! ### The strict crossing for the norm of `∑_{j<k} 𝔾ⱼ²` -/

section Crossing

variable {T : Type*} {k d : ℕ}

/-- The linear image `a ↦ ∑ⱼ Cⱼ(a) yⱼ(a)` of `k` i.i.d. `N(0, S)` vectors in `ℝ^d` is centred
normal. Proved through characteristic functions. -/
private theorem map_sum_diag_pi_multivariateGaussian {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (C : Fin k → Fin d → ℝ) :
    (Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      (fun y : Fin k → EuclideanSpace ℝ (Fin d) =>
        (WithLp.toLp 2 fun a => ∑ j, C j a * y j a : EuclideanSpace ℝ (Fin d))) =
      multivariateGaussian 0
        (∑ j, Matrix.diagonal (C j) * S * Matrix.diagonal (C j)) := by
  have hpsd : (∑ j, Matrix.diagonal (C j) * S * Matrix.diagonal (C j)).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => by
      simpa [Matrix.diagonal_conjTranspose] using
        hS.mul_mul_conjTranspose_same (Matrix.diagonal (C j))
  have hc : Continuous fun y : Fin k → EuclideanSpace ℝ (Fin d) =>
      (WithLp.toLp 2 fun a => ∑ j, C j a * y j a : EuclideanSpace ℝ (Fin d)) := by fun_prop
  refine Measure.ext_of_charFun (funext fun t => ?_)
  set D : Fin k → Matrix (Fin d) (Fin d) ℝ := fun j => Matrix.diagonal (C j) with hD
  set w : PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 fun j => WithLp.toLp 2 (D j *ᵥ t.ofLp) with hw
  have h1 : charFun ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map
      (fun y : Fin k → EuclideanSpace ℝ (Fin d) =>
        (WithLp.toLp 2 fun a => ∑ j, C j a * y j a : EuclideanSpace ℝ (Fin d)))) t =
      charFun ((Measure.pi fun _ : Fin k => multivariateGaussian 0 S).map (WithLp.toLp 2)) w := by
    rw [charFun_apply, charFun_apply, integral_map hc.aemeasurable (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    congr 3
    simp only [PiLp.inner_apply, hw, hD, Matrix.mulVec_diagonal, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h1, charFun_pi, charFun_multivariateGaussian hpsd]
  simp only [charFun_multivariateGaussian hS, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]
  congr 3
  symm
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  funext a
  simp [hw, hD, Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, mul_comm]

/-- The closed unit ball of `ℝ^k`, as an index set. -/
private abbrev KSampleUnitBall (k : ℕ) := {v : EuclideanSpace ℝ (Fin k) // ‖v‖ ≤ 1}

private theorem abs_sum_mul_le_of_ball (g : Fin k → LInf T) (p : T × KSampleUnitBall k) :
    |∑ j, (p.2 : EuclideanSpace ℝ (Fin k)) j * g j p.1| ≤ ∑ j, ‖g j‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have h1 : |(p.2 : EuclideanSpace ℝ (Fin k)) j| ≤ 1 := by
    have := PiLp.norm_apply_le (p.2 : EuclideanSpace ℝ (Fin k)) j
    rw [Real.norm_eq_abs] at this
    exact this.trans p.2.2
  have h2 : |g j p.1| ≤ ‖g j‖ := by
    simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (g j) p.1
  calc |(p.2 : EuclideanSpace ℝ (Fin k)) j| * |g j p.1| ≤ 1 * ‖g j‖ :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = ‖g j‖ := one_mul _

/-- The map `(gⱼ)ⱼ ↦ ((t, v) ↦ ∑ⱼ vⱼ gⱼ(t))` from `ℓ^∞(T)^k` to `ℓ^∞(T × B)`, `B` the closed
unit ball of `ℝ^k`. -/
private noncomputable def ballLin (g : Fin k → LInf T) : LInf (T × KSampleUnitBall k) :=
  ⟨fun p => ∑ j, (p.2 : EuclideanSpace ℝ (Fin k)) j * g j p.1,
    memℓp_infty_iff.2 ⟨∑ j, ‖g j‖, by
      rintro _ ⟨p, rfl⟩
      exact (Real.norm_eq_abs _).trans_le (abs_sum_mul_le_of_ball g p)⟩⟩

private theorem ballLin_apply (g : Fin k → LInf T) (p : T × KSampleUnitBall k) :
    ballLin g p = ∑ j, (p.2 : EuclideanSpace ℝ (Fin k)) j * g j p.1 := rfl

private theorem continuous_ballLin : Continuous (ballLin (T := T) (k := k)) := by
  refine (LipschitzWith.of_dist_le_mul (K := (k : NNReal)) fun g h => ?_).continuous
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun p => ?_
  have e : (ballLin g - ballLin h) p = ∑ j, (p.2 : EuclideanSpace ℝ (Fin k)) j * (g - h) j p.1 := by
    simp only [lp.coeFn_sub, Pi.sub_apply, ballLin_apply, ← Finset.sum_sub_distrib, mul_sub]
  rw [e, Real.norm_eq_abs]
  refine (abs_sum_mul_le_of_ball (g - h) p).trans ?_
  calc ∑ j, ‖(g - h) j‖ ≤ ∑ _j : Fin k, dist g h := Finset.sum_le_sum fun j _ => by
        rw [Pi.sub_apply, ← dist_eq_norm]; exact dist_le_pi_dist g h j
    _ = (k : NNReal) * dist g h := by simp

/-- `‖(t, v) ↦ ∑ⱼ vⱼ gⱼ(t)‖² = ‖∑ⱼ gⱼ²‖` (Cauchy–Schwarz, with equality at `v ∥ (gⱼ(t))ⱼ`). -/
private theorem norm_ballLin_sq (g : Fin k → LInf T) :
    ‖ballLin g‖ ^ 2 = ‖∑ j, g j * g j‖ := by
  have hsum : ∀ t, (∑ j, g j * g j) t = ∑ j, g j t ^ 2 := fun t => by
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.infty_coeFn_mul, Pi.mul_apply, sq]
  set x : T → EuclideanSpace ℝ (Fin k) := fun t => WithLp.toLp 2 fun j => g j t with hx
  have hxn : ∀ t, ‖x t‖ ^ 2 = ∑ j, g j t ^ 2 := fun t => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    simp [hx]
  have hinner : ∀ (t : T) (v : EuclideanSpace ℝ (Fin k)),
      ∑ j, v j * g j t = inner ℝ v (x t) := fun t v => by
    simp [hx, PiLp.inner_apply, mul_comm]
  have hup : ‖ballLin g‖ ≤ √‖∑ j, g j * g j‖ := by
    refine lp.norm_le_of_forall_le (Real.sqrt_nonneg _) fun p => ?_
    rw [Real.norm_eq_abs, ballLin_apply, hinner]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(p.2 : EuclideanSpace ℝ (Fin k))‖ * ‖x p.1‖ ≤ 1 * ‖x p.1‖ :=
          mul_le_mul_of_nonneg_right p.2.2 (norm_nonneg _)
      _ = √(‖x p.1‖ ^ 2) := by rw [one_mul, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ √‖∑ j, g j * g j‖ := Real.sqrt_le_sqrt (by
          rw [hxn, ← hsum]
          exact (le_abs_self _).trans (by
            simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (∑ j, g j * g j) p.1))
  have hlow : ‖∑ j, g j * g j‖ ≤ ‖ballLin g‖ ^ 2 := by
    refine lp.norm_le_of_forall_le (sq_nonneg _) fun t => ?_
    rw [Real.norm_eq_abs, hsum, abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _),
      ← hxn]
    rcases eq_or_ne (x t) 0 with h0 | h0
    · rw [h0, norm_zero, sq, zero_mul]; positivity
    · have hpos : 0 < ‖x t‖ := norm_pos_iff.2 h0
      set v : EuclideanSpace ℝ (Fin k) := ‖x t‖⁻¹ • x t with hv
      have hvn : ‖v‖ ≤ 1 := by
        rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hval : ballLin g (t, ⟨v, hvn⟩) = ‖x t‖ := by
        rw [ballLin_apply, hinner]
        show inner ℝ v (x t) = ‖x t‖
        rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp
      have : ‖x t‖ ≤ ‖ballLin g‖ := by
        rw [← hval]
        exact (le_abs_self _).trans (by
          simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (ballLin g) (t, ⟨v, hvn⟩))
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
  refine le_antisymm ?_ hlow
  calc ‖ballLin g‖ ^ 2 ≤ (√‖∑ j, g j * g j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hup 2
    _ = ‖∑ j, g j * g j‖ := Real.sq_sqrt (norm_nonneg _)

/-- The law `ν` of `∑_{j<k} 𝔾ⱼ²` has `‖·‖`-law equal to the law of `‖𝕃‖²` for a tight
centred Gaussian law of `𝕃(t, v) = ∑ⱼ vⱼ 𝔾ⱼ(t)` on `ℓ^∞(T × B)`. -/
private theorem exists_ballLin_limit [Nonempty T]
    {νP : Measure (LInf T)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → T) → Matrix (Fin d) (Fin d) ℝ}
    (hmP : ∀ d (c : Fin d → T), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → T), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum) :
    ∃ ν₃ : Measure (LInf (T × KSampleUnitBall k)), IsProbabilityMeasure ν₃ ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (T × KSampleUnitBall k)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν₃ K) ∧
      (∀ d (c : Fin d → T × KSampleUnitBall k), ν₃.map (coordVec c) =
        (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d (Prod.fst ∘ c))).map
          fun y => (WithLp.toLp 2 fun a => ∑ j, ((c a).2 : EuclideanSpace ℝ (Fin k)) j * y j a :
            EuclideanSpace ℝ (Fin d))) ∧
      ν.map (‖·‖) = (ν₃.map (‖·‖)).map (fun x => x ^ 2) := by
  have : Nonempty (KSampleUnitBall k) := ⟨⟨0, by simp⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure (Fin k → LInf T),
      μ = fun _ => Measure.pi fun _ : Fin k => νP := ⟨_, rfl⟩
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by rw [hμ]; infer_instance
  have hid : WeakConv (fun _ : ℕ => νP) (fun _ x => x) atTop νP := fun f => by
    have e : outerExp νP (fun x => f x) = ∫ x, f x ∂νP := by
      simpa using outerExp_comp_eq_integral_map (μ' := νP) measurable_id f
    exact (tendsto_const_nhds (x := ∫ x, f x ∂νP)).congr fun _ => e.symm
  have hAT : AsymptoticallyTight (fun _ : ℕ => νP) (fun _ x => x) atTop :=
    hid.asymptoticallyTight_of_isTight htP
  have hATj : ∀ j : Fin k, AsymptoticallyTight μ (fun _ ω => ω j) atTop := fun j => by
    rw [hμ]
    exact AsymptoticallyTight.comp_eval_pi (fun _ : Fin k => νP) j
      (X := fun (_ : ℕ) (x : LInf T) => x) hAT
  have hvec : AsymptoticallyTight μ (fun _ ω (j : Fin k) => ω j) atTop :=
    asymptoticallyTight_pi (X := fun j _ (ω : Fin k → LInf T) => ω j) hATj
  have hsqc : Continuous fun g : Fin k → LInf T => ∑ j, g j * g j :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).mul (continuous_apply j)
  have hX : AsymptoticallyTight μ (fun _ ω => ∑ j, ω j * ω j) atTop :=
    hvec.comp_continuous (g := fun g => ∑ j, g j * g j) hsqc
  have hY : AsymptoticallyTight μ (fun _ ω => ballLin ω) atTop :=
    hvec.comp_continuous (g := fun g => ballLin g) continuous_ballLin
  have hYc : ∀ d (c : Fin d → T), ∀ _ : Fin k, WeakConv (fun _ : ℕ => νP)
      (fun _ x => coordVec c x) atTop (multivariateGaussian 0 (S d c)) := fun d c _ => by
    rw [← hmP]
    exact hid.map (continuous_coordVec c)
  have hmX : ∀ d (c : Fin d → T), WeakConv μ (fun _ ω => coordVec c (∑ j, ω j * ω j)) atTop
      ((Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum) := by
    intro d c
    have hcore := weakConv_pi_map_of_tendsto (fun _ : Fin k => νP)
      (fun _ _ => (continuous_coordVec c).measurable) (hYc d c)
      (tendsto_const_nhds (x := (0 : ℝ)))
      (Φ := fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin d)) => kSampleSqSum p.2)
      (continuous_kSampleSqSum.comp continuous_snd)
    rw [hμ]
    refine fun f => (hcore f).congr fun i => ?_
    congr 2
    funext ω
    congr 1
    ext a
    simp [coordVec, kSampleSqSum, lp.infty_coeFn_mul, sq]
  set Lm : ∀ d, (Fin d → T × KSampleUnitBall k) → Measure (EuclideanSpace ℝ (Fin d)) := fun d c =>
    (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d (Prod.fst ∘ c))).map
      fun y => (WithLp.toLp 2 fun a => ∑ j, ((c a).2 : EuclideanSpace ℝ (Fin k)) j * y j a :
        EuclideanSpace ℝ (Fin d)) with hLm
  have hmY : ∀ d (c : Fin d → T × KSampleUnitBall k),
      WeakConv μ (fun _ ω => coordVec c (ballLin ω)) atTop (Lm d c) := by
    intro d c
    have hcore := weakConv_pi_map_of_tendsto (fun _ : Fin k => νP)
      (fun _ _ => (continuous_coordVec (Prod.fst ∘ c)).measurable) (hYc d (Prod.fst ∘ c))
      (tendsto_const_nhds (x := (0 : ℝ)))
      (Φ := fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin d)) =>
        (WithLp.toLp 2 fun a => ∑ j, ((c a).2 : EuclideanSpace ℝ (Fin k)) j * p.2 j a :
          EuclideanSpace ℝ (Fin d))) (by fun_prop)
    rw [hμ]
    exact fun f => (hcore f).congr fun i => rfl
  obtain ⟨ν₂, hν₂, htν₂, hwν₂, hint₂⟩ := exists_weakConv_of_asymptoticallyTight
    (Lm := fun d c => (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map
      kSampleSqSum) hX hmX
  obtain ⟨ν₃, hν₃, htν₃, hwν₃, hint₃⟩ := exists_weakConv_of_asymptoticallyTight
    (Lm := Lm) hY hmY
  have := hν₂
  have := hν₃
  have heq : ν = ν₂ := measure_eq_of_map_coordVec_eq_of_isTight htν htν₂ fun d c => by
    rw [hmν, map_coordVec_eq (hint₂ d c)]
  have hpn : IsProbabilityMeasure (ν₂.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  have hpn3 : IsProbabilityMeasure (ν₃.map fun z => ‖z‖ ^ 2) :=
    (Measure.isProbabilityMeasure_map_iff
      ((continuous_pow 2).comp continuous_norm).measurable.aemeasurable).2 inferInstance
  have hL : ν.map (‖·‖) = (ν₃.map (‖·‖)).map (fun x => x ^ 2) := by
    rw [heq, Measure.map_map (continuous_pow 2).measurable continuous_norm.measurable]
    have h1 := hwν₂.map continuous_norm
    have h2 := hwν₃.map ((continuous_pow 2).comp continuous_norm)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    refine tendsto_nhds_unique (h1 f) ((h2 f).congr fun i => ?_)
    congr 1
    funext ω
    simp only [Function.comp_apply, norm_ballLin_sq]
  exact ⟨ν₃, hν₃, htν₃, fun d c => map_coordVec_eq (hint₃ d c), hL⟩

/-- **Strict crossing for the norm of `∑_{j<k} 𝔾ⱼ²`** (Corollary A.2.10, p. 610, through a
Gaussian process on a larger index set). Let `ν_P` be a tight Borel law on `ℓ^∞(T)` with
centred normal marginals `N(0, S c)`, and let `ν` be a tight Borel law on `ℓ^∞(T)` whose
marginal at `c` is the law of `∑_{j<k} Zⱼ²` for i.i.d. `Zⱼ ∼ N(0, S c)` (the law of
`∑_{j<k} 𝔾ⱼ²` for i.i.d. `𝔾ⱼ ∼ ν_P`). Then for every `α ∈ (0, 1)` the law of `‖·‖` under `ν`
crosses `α` strictly at its upper `α`-quantile. The proof writes
`‖∑ⱼ 𝔾ⱼ²‖_T = ‖𝕃‖²_{T×B}` with the centred Gaussian process `𝕃(t, v) = ∑ⱼ vⱼ 𝔾ⱼ(t)` indexed by
`T` times the unit ball `B` of `ℝ^k`. -/
theorem isStrictUpperQuantile_map_norm_of_kSampleSqSum [Nonempty T]
    {νP : Measure (LInf T)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → T) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hmP : ∀ d (c : Fin d → T), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → T), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) := by
  obtain ⟨ν₃, hν₃, htν₃, hint₃, hL⟩ := exists_ballLin_limit htP hmP htν hmν
  have := hν₃
  have hmarg3 : ∀ d (c : Fin d → T × KSampleUnitBall k), ∃ S' : Matrix (Fin d) (Fin d) ℝ,
      ν₃.map (coordVec c) = multivariateGaussian 0 S' := fun d c =>
    ⟨_, (hint₃ d c).trans
      (map_sum_diag_pi_multivariateGaussian (hS d _) _)⟩
  by_cases hne : ν₃ = Measure.dirac 0
  · have h := isStrictUpperQuantile_dirac_zero hα0 hα1
    rw [hL, hne, Measure.map_dirac' continuous_norm.measurable,
      Measure.map_dirac' (continuous_pow 2).measurable]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [h.upperQuantile_eq]
    exact h
  · have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν₃ hmarg3 hα0 hα1
    have hpos := upperQuantile_map_norm_pos_of_isTight htν₃ hmarg3 hne hα0 hα1
    have hIio : ν₃.map (‖·‖) (Iio 0) = 0 := by
      rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio]
      convert measure_empty (μ := ν₃)
      ext z
      simp
    have h := hc.map_sq hIio hpos
    rw [hL, h.upperQuantile_eq]
    exact h

/-- A centred normal law with a nonzero diagonal entry of its covariance is not `δ₀`. -/
private theorem multivariateGaussian_ne_dirac_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {a : Fin d} (ha : S a a ≠ 0) :
    multivariateGaussian 0 S ≠ Measure.dirac 0 := by
  intro h
  set t : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single a 1 with ht
  have h2 := congrArg (fun m => charFun m t) h
  simp only [charFun_dirac, charFun_multivariateGaussian hS] at h2
  have hq : t ⬝ᵥ S *ᵥ t = S a a := by
    simp [ht, EuclideanSpace.single, Matrix.mulVec, dotProduct]
  simp [hq] at h2
  have h3 : ((Real.exp (-(S a a) / 2) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_exp]; push_cast; rw [neg_div]; exact h2
  have h4 : Real.exp (-(S a a) / 2) = 1 := by exact_mod_cast h3
  have h5 := Real.exp_eq_one_iff _ |>.1 h4
  exact ha (by linarith)

/-- **Non-degeneracy of the critical value for `‖∑_{j<k} 𝔾ⱼ²‖`**: under the hypotheses of
`isStrictUpperQuantile_map_norm_of_kSampleSqSum`, if `k ≥ 1` and `Var 𝔾(t) = S t t ≠ 0` for
some `t ∈ T`, then the upper `α`-quantile of the law of `‖·‖` under `ν` is positive for every
`α ∈ (0, 1)`. -/
theorem upperQuantile_map_norm_pos_of_kSampleSqSum [Nonempty T] [NeZero k]
    {νP : Measure (LInf T)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → T) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hmP : ∀ d (c : Fin d → T), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → T), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum)
    {t : T} (ht : S 1 (fun _ => t) 0 0 ≠ 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < upperQuantile (ν.map (‖·‖)) α := by
  obtain ⟨ν₃, hν₃, htν₃, hint₃, hL⟩ := exists_ballLin_limit htP hmP htν hmν
  have := hν₃
  have hmarg3 : ∀ d (c : Fin d → T × KSampleUnitBall k), ∃ S' : Matrix (Fin d) (Fin d) ℝ,
      ν₃.map (coordVec c) = multivariateGaussian 0 S' := fun d c =>
    ⟨_, (hint₃ d c).trans (map_sum_diag_pi_multivariateGaussian (hS d _) _)⟩
  have hne : ν₃ ≠ Measure.dirac 0 := by
    intro h
    set e : KSampleUnitBall k := ⟨EuclideanSpace.single 0 1, by simp⟩ with he
    set c : Fin 1 → T × KSampleUnitBall k := fun _ => (t, e) with hc
    have h1 := hint₃ 1 c
    rw [map_sum_diag_pi_multivariateGaussian (hS 1 _), h,
      Measure.map_dirac' (continuous_coordVec c).measurable] at h1
    have hc0 : coordVec c (0 : LInf (T × KSampleUnitBall k)) = 0 := by
      ext i; simp [coordVec]
    rw [hc0] at h1
    have hfst : (Prod.fst ∘ c) = fun _ => t := rfl
    refine multivariateGaussian_ne_dirac_zero (a := 0) ?_ ?_ h1.symm
    · exact Matrix.posSemidef_sum _ fun j _ => by
        simpa [Matrix.diagonal_conjTranspose] using
          (hS 1 (Prod.fst ∘ c)).mul_mul_conjTranspose_same (Matrix.diagonal _)
    · rw [hfst]
      simpa [Matrix.sum_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hc, he,
        PiLp.single_apply] using ht
  have hc := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν₃ hmarg3 hα0 hα1
  have hpos := upperQuantile_map_norm_pos_of_isTight htν₃ hmarg3 hne hα0 hα1
  have hIio : ν₃.map (‖·‖) (Iio 0) = 0 := by
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio]
    convert measure_empty (μ := ν₃)
    ext z
    simp
  rw [hL, (hc.map_sq hIio hpos).upperQuantile_eq]
  positivity

end Crossing

/-! ### The data conditions of the permutation theorem under alternatives -/

section Data

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The strong law of large numbers for `F²` along one canonical i.i.d. sequence. -/
private theorem ae_tendsto_canon_mean_sq_alt (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) :
    ∀ᵐ x ∂canonLaw P, Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ s : Fin m, F (x s) ^ 2) atTop
      (𝓝 (∫ y, F y ^ 2 ∂P)) := by
  let Z : ℕ → (ℕ → 𝒳) → 𝒳 × 𝒳 := fun i x => (x i, x i)
  have hd : Measurable fun y : 𝒳 => (y, y) := measurable_id.prodMk measurable_id
  have hZ : ∀ i, Measurable (Z i) := fun i => hd.comp (measurable_canonSample i)
  have hind : Pairwise fun i j => IndepFun (Z i) (Z j) (canonLaw P) := fun i j hij =>
    ((iIndepFun_canonSample P).indepFun hij).comp hd hd
  have hid : ∀ i, IdentDistrib (Z i) (Z 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P i).comp hd
  have hmap : (canonLaw P).map (Z 0) = P.map fun y => (y, y) := by
    rw [show Z 0 = (fun y => (y, y)) ∘ canonSample 0 from rfl,
      ← Measure.map_map hd (measurable_canonSample 0), map_canonSample]
  have hint : Integrable (fun w : 𝒳 × 𝒳 => F w.1 ^ 2) ((canonLaw P).map (Z 0)) := by
    rw [hmap]
    exact (integrable_map_measure ((hFm.comp measurable_fst).pow_const 2).aestronglyMeasurable
      hd.aemeasurable).2 hF2.integrable_sq
  have h := ae_tendsto_mean_comp hZ hind hid ((hFm.comp measurable_fst).pow_const 2) hint
  rw [hmap, integral_map hd.aemeasurable
    ((hFm.comp measurable_fst).pow_const 2).aestronglyMeasurable] at h
  exact h

/-- The Lindeberg condition for `F²` along one canonical i.i.d. sequence, for every `ε > 0`. -/
private theorem ae_tendsto_canon_lindeberg_alt (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) (hF0 : ∀ y, 0 ≤ F y) :
    ∀ᵐ x ∂canonLaw P, ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ => (m : ℝ)⁻¹ *
      ∑ s : Fin m, (if ε * √(m : ℝ) < F (x s) then F (x s) ^ 2 else 0)) atTop (𝓝 0) := by
  let Z : ℕ → (ℕ → 𝒳) → 𝒳 × 𝒳 := fun i x => (x i, x i)
  have hd : Measurable fun y : 𝒳 => (y, y) := measurable_id.prodMk measurable_id
  have hZ : ∀ i, Measurable (Z i) := fun i => hd.comp (measurable_canonSample i)
  have hind : Pairwise fun i j => IndepFun (Z i) (Z j) (canonLaw P) := fun i j hij =>
    ((iIndepFun_canonSample P).indepFun hij).comp hd hd
  have hid : ∀ i, IdentDistrib (Z i) (Z 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P i).comp hd
  have hmap : (canonLaw P).map (Z 0) = P.map fun y => (y, y) := by
    rw [show Z 0 = (fun y => (y, y)) ∘ canonSample 0 from rfl,
      ← Measure.map_map hd (measurable_canonSample 0), map_canonSample]
  have hF2' : Integrable (fun w : 𝒳 × 𝒳 => F w.1 ^ 2) ((canonLaw P).map (Z 0)) := by
    rw [hmap]
    exact (integrable_map_measure ((hFm.comp measurable_fst).pow_const 2).aestronglyMeasurable
      hd.aemeasurable).2 hF2.integrable_sq
  have hG2' : Integrable (fun w : 𝒳 × 𝒳 => (fun _ : 𝒳 => (1 : ℝ)) w.2 ^ 2)
      ((canonLaw P).map (Z 0)) := by
    simp only [one_pow]
    exact integrable_const 1
  filter_upwards [ae_tendsto_lindeberg_prodEmp hZ hind hid hFm measurable_const hF2' hG2']
    with x hx ε hε
  refine (hx ε hε).congr fun m => ?_
  simp only [mul_one, one_pow, abs_of_nonneg (hF0 _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Finset.mul_sum]
  field_simp
  rfl

/-- Almost sure convergence of measurable maps along `ℕ`, composed with sizes `m_α → ∞`, gives
convergence in probability along any filter. -/
private theorem tendsto_measure_le_abs_sub_of_ae_alt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} (hY : ∀ m, Measurable (Y m)) {y : ℝ}
    (h : ∀ᵐ ω ∂μ, Tendsto (fun m => Y m ω) atTop (𝓝 y)) {ι : Type*} {l : Filter ι}
    {m : ι → ℕ} (hm : Tendsto m l atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i => μ {ω | η ≤ |Y (m i) ω - y|}) l (𝓝 0) := by
  have h1 := tendstoInMeasure_of_tendsto_ae (g := fun _ => y)
    (fun m => (hY m).aestronglyMeasurable) h
  have h2 := (h1 (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).comp hm
  refine h2.congr fun i => ?_
  simp only [Function.comp_apply, edist_dist, Real.dist_eq]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)

variable {k : ℕ}

omit [MeasurableSpace 𝒳] in
/-- The pooled mean of `F²` is the weighted average of the sample means. -/
private theorem pooled_mean_sq_eq_alt (F : 𝒳 → ℝ) (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) :
    ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i, F (kSamplePool n ω i) ^ 2 =
      ((∑ l, n l : ℕ) : ℝ)⁻¹ *
        ∑ j, (n j : ℝ) * ((n j : ℝ)⁻¹ * ∑ s : Fin (n j), F (ω j s) ^ 2) := by
  congr 1
  rw [sum_eq_sum_kSampleBlock n (fun i => F (kSamplePool n ω i) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_mul_inv_mul_sum_fin]
  simp only [kSampleBlock, kSamplePool_finSigmaFinEquiv]

omit [MeasurableSpace 𝒳] in
/-- The pooled Lindeberg sum is dominated by the sum of the sample Lindeberg sums. -/
private theorem pooled_lindeberg_le_alt {F : 𝒳 → ℝ} (n : Fin k → ℕ)
    (ω : Fin k → ℕ → 𝒳) {ε : ℝ} (hε : 0 ≤ ε) :
    ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i, (if ε * √((∑ l, n l : ℕ) : ℝ) < F (kSamplePool n ω i) then
      F (kSamplePool n ω i) ^ 2 else 0) ≤
    ∑ j, (n j : ℝ)⁻¹ * ∑ s : Fin (n j), (if ε * √(n j : ℝ) < F (ω j s) then
      F (ω j s) ^ 2 else 0) := by
  rw [sum_eq_sum_kSampleBlock n, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [kSampleBlock, kSamplePool_finSigmaFinEquiv]
  have hle : (n j : ℝ) ≤ ((∑ l, n l : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (fun l _ => Nat.zero_le (n l)) (Finset.mem_univ j)
  have hX : ∀ s : Fin (n j), (if ε * √((∑ l, n l : ℕ) : ℝ) < F (ω j s) then F (ω j s) ^ 2
      else 0) ≤ (if ε * √(n j : ℝ) < F (ω j s) then F (ω j s) ^ 2 else 0) := by
    intro s
    by_cases h : ε * √((∑ l, n l : ℕ) : ℝ) < F (ω j s)
    · have h' : ε * √(n j : ℝ) < F (ω j s) := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hε) h
      simp only [h, h', ↓reduceIte, le_refl]
    · simp only [h, ↓reduceIte]
      split_ifs <;> positivity
  have hX0 : 0 ≤ ∑ s : Fin (n j), (if ε * √(n j : ℝ) < F (ω j s) then F (ω j s) ^ 2 else 0) :=
    Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
  rcases Nat.eq_zero_or_pos (n j) with h0 | hpos
  · have : ∀ s : Fin (n j), False := fun s => absurd s.2 (by omega)
    simp [Finset.univ_eq_empty_iff.2 ⟨this⟩]
  calc ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ s : Fin (n j), (if ε * √((∑ l, n l : ℕ) : ℝ) < F (ω j s)
        then F (ω j s) ^ 2 else 0)
      ≤ ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ s : Fin (n j), (if ε * √(n j : ℝ) < F (ω j s) then
        F (ω j s) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hX s) (by positivity)
    _ ≤ (n j : ℝ)⁻¹ * ∑ s : Fin (n j), (if ε * √(n j : ℝ) < F (ω j s) then
        F (ω j s) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by exact_mod_cast hpos) hle) hX0

/-- **The data conditions of `condWeakConvOuterProb_kSamplePermLaw` for samples with different
laws**: for `k` independent i.i.d. samples with laws `Pⱼ` and a measurable `F ≥ 0` in every
`L₂(Pⱼ)`, the pooled mean of `F²` exceeds `∑ⱼ PⱼF² + 1` and the pooled Lindeberg sums exceed
`η` with probability tending to `0`, along any filter with every `nⱼ → ∞`. -/
theorem tendsto_measure_kSamplePool_moments_pi [NeZero k] {P : Fin k → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF2 : ∀ j, MemLp F 2 (P j)) (hF0 : ∀ y, 0 ≤ F y) {ι : Type*}
    {l : Filter ι} {n : ι → Fin k → ℕ} (hn : ∀ j, Tendsto (fun i => n i j) l atTop) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q)) {ω |
      ∑ j, ∫ y, F y ^ 2 ∂P j + 1 <
        ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (kSamplePool (n i) ω p) ^ 2}) l (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun i =>
      (Measure.pi fun q => canonLaw (P q)) {ω | η ≤ ((∑ q, n i q : ℕ) : ℝ)⁻¹ *
        ∑ p, (if ε * √((∑ q, n i q : ℕ) : ℝ) < F (kSamplePool (n i) ω p) then
          F (kSamplePool (n i) ω p) ^ 2 else 0)}) l (𝓝 0) := by
  set μ := Measure.pi fun q => canonLaw (P q) with hμ
  set M := ∑ j, ∫ y, F y ^ 2 ∂P j with hM
  have hMj : ∀ j, ∫ y, F y ^ 2 ∂P j ≤ M := fun j =>
    Finset.single_le_sum (f := fun j => ∫ y, F y ^ 2 ∂P j)
      (fun j _ => integral_nonneg fun y => sq_nonneg (F y)) (Finset.mem_univ j)
  have hev : ∀ j, ∀ {p : (ℕ → 𝒳) → Prop}, (∀ᵐ x ∂canonLaw (P j), p x) →
      ∀ᵐ ω ∂μ, p (ω j) := by
    intro j p hp
    refine ae_of_ae_map (measurable_pi_apply j).aemeasurable ?_
    rw [(measurePreserving_eval (fun q => canonLaw (P q)) j).map_eq]
    exact hp
  have hA : ∀ m : ℕ, Measurable fun x : ℕ → 𝒳 => (m : ℝ)⁻¹ * ∑ s : Fin m, F (x s) ^ 2 := by
    intro m
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun s _ => ?_) _
    exact (hFm.comp (measurable_pi_apply (s : ℕ))).pow_const 2
  have hW : ∀ ε : ℝ, ∀ m : ℕ, Measurable fun x : ℕ → 𝒳 => (m : ℝ)⁻¹ *
      ∑ s : Fin m, (if ε * √(m : ℝ) < F (x s) then F (x s) ^ 2 else 0) := by
    intro ε m
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun s _ => ?_) _
    exact Measurable.ite
      (measurableSet_lt measurable_const (hFm.comp (measurable_pi_apply (s : ℕ))))
      ((hFm.comp (measurable_pi_apply (s : ℕ))).pow_const 2) measurable_const
  have hpos : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  constructor
  · have hj : ∀ j, Tendsto (fun i => μ {ω | 1 ≤ |(n i j : ℝ)⁻¹ *
        ∑ s : Fin (n i j), F (ω j s) ^ 2 - ∫ y, F y ^ 2 ∂P j|}) l (𝓝 0) := fun j =>
      tendsto_measure_le_abs_sub_of_ae_alt (μ := μ)
        (Y := fun m ω => (m : ℝ)⁻¹ * ∑ s : Fin m, F (ω j s) ^ 2)
        (fun m => (hA m).comp (measurable_pi_apply j))
        (hev j (ae_tendsto_canon_mean_sq_alt (P j) hFm (hF2 j))) (hn j) one_pos
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hj j
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hpos] with i hi
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    have hN0 : (0 : ℝ) < ((∑ q, n i q : ℕ) : ℝ) := by exact_mod_cast hi
    rw [pooled_mean_sq_eq_alt F (n i) ω] at hω
    have hle : ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ j, (n i j : ℝ) *
        ((n i j : ℝ)⁻¹ * ∑ s : Fin (n i j), F (ω j s) ^ 2) ≤ M + 1 := by
      rw [inv_mul_le_iff₀ hN0]
      calc ∑ j, (n i j : ℝ) * ((n i j : ℝ)⁻¹ * ∑ s : Fin (n i j), F (ω j s) ^ 2)
          ≤ ∑ j, (n i j : ℝ) * (M + 1) := Finset.sum_le_sum fun j _ => by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have := hc j
            have := le_abs_self ((n i j : ℝ)⁻¹ * ∑ s : Fin (n i j), F (ω j s) ^ 2 -
              ∫ y, F y ^ 2 ∂P j)
            have := hMj j
            linarith
        _ = ((∑ q, n i q : ℕ) : ℝ) * (M + 1) := by rw [← Finset.sum_mul, Nat.cast_sum]
    linarith
  · intro ε hε η hη
    have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_neZero k
    have hη' : 0 < η / k := div_pos hη hk0
    have hj : ∀ j, Tendsto (fun i => μ {ω | η / k ≤ |(n i j : ℝ)⁻¹ *
        ∑ s : Fin (n i j), (if ε * √(n i j : ℝ) < F (ω j s) then F (ω j s) ^ 2 else 0) - 0|})
        l (𝓝 0) := fun j =>
      tendsto_measure_le_abs_sub_of_ae_alt (μ := μ)
        (Y := fun m ω => (m : ℝ)⁻¹ *
          ∑ s : Fin m, (if ε * √(m : ℝ) < F (ω j s) then F (ω j s) ^ 2 else 0))
        (fun m => (hW ε m).comp (measurable_pi_apply j))
        (by filter_upwards [hev j (ae_tendsto_canon_lindeberg_alt (P j) hFm (hF2 j) hF0)]
              with ω hω
            exact hω ε hε) (hn j) hη'
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hj j
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun i => ?_)
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    have h1 := pooled_lindeberg_le_alt (F := F) (n i) ω hε.le
    have h2 : ∑ j, (n i j : ℝ)⁻¹ * ∑ s : Fin (n i j), (if ε * √(n i j : ℝ) < F (ω j s) then
        F (ω j s) ^ 2 else 0) < ∑ _j : Fin k, η / k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => by
        have := hc j
        rw [sub_zero] at this
        exact lt_of_le_of_lt (le_abs_self _) this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (k : ℝ) * (η / k) = η := by field_simp
    linarith

end Data

/-! ### The critical values under fixed alternatives -/

section Alternatives

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {K : ℕ}

/-- The `j`th sample of `((𝒳^∞)^K, ⊗ⱼ Pⱼ^∞)` is an i.i.d. sequence. -/
private theorem iIndepFun_eval_pi_canonLaw_alt (P : Fin K → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) :
    iIndepFun (fun t (ω : Fin K → ℕ → 𝒳) => ω j t) (Measure.pi fun q => canonLaw (P q)) := by
  have hmp := measurePreserving_eval (fun q => canonLaw (P q)) j
  have e : ∀ A : Set (ℕ → 𝒳), MeasurableSet A →
      (Measure.pi fun q => canonLaw (P q)) (Function.eval j ⁻¹' A) = canonLaw (P j) A :=
    fun A hA => hmp.measure_preimage hA.nullMeasurableSet
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have h := (iIndepFun_canonSample (P j)).measure_inter_preimage_eq_mul S hs
  have hI : MeasurableSet (⋂ t ∈ S, canonSample t ⁻¹' sets t) :=
    Finset.measurableSet_biInter S fun t ht => measurable_canonSample t (hs t ht)
  rw [show (⋂ t ∈ S, (fun ω : Fin K → ℕ → 𝒳 => ω j t) ⁻¹' sets t) =
      Function.eval j ⁻¹' (⋂ t ∈ S, canonSample t ⁻¹' sets t) by ext; simp [canonSample],
    e _ hI, h]
  exact Finset.prod_congr rfl fun t ht => (e _ (measurable_canonSample t (hs t ht))).symm

/-- The coordinates of the `j`th sample have law `Pⱼ`. -/
private theorem map_eval_pi_canonLaw_alt (P : Fin K → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) (t : ℕ) :
    (Measure.pi fun q => canonLaw (P q)).map (fun ω : Fin K → ℕ → 𝒳 => ω j t) = P j := by
  rw [show (fun ω : Fin K → ℕ → 𝒳 => ω j t) = canonSample t ∘ Function.eval j from rfl,
    ← Measure.map_map (measurable_canonSample t) (measurable_pi_apply j),
    (measurePreserving_eval (fun q => canonLaw (P q)) j).map_eq, map_canonSample]

/-- Events in the `j`th sample: outer probabilities are at most those under `Pⱼ^∞`. -/
private theorem measure_eval_preimage_le_alt (P : Fin K → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin K) (A : Set (ℕ → 𝒳)) :
    (Measure.pi fun q => canonLaw (P q)) ((fun ω : Fin K → ℕ → 𝒳 => ω j) ⁻¹' A) ≤
      canonLaw (P j) A := by
  have hmp := measurePreserving_eval (fun q => canonLaw (P q)) j
  calc (Measure.pi fun q => canonLaw (P q)) ((fun ω : Fin K → ℕ → 𝒳 => ω j) ⁻¹' A)
      ≤ (Measure.pi fun q => canonLaw (P q))
          (Function.eval j ⁻¹' toMeasurable (canonLaw (P j)) A) :=
        measure_mono fun ω hω => subset_toMeasurable _ _ hω
    _ = canonLaw (P j) (toMeasurable (canonLaw (P j)) A) :=
        hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = canonLaw (P j) A := measure_toMeasurable A

/-- **The resampling limits for `K` samples with different laws, with their marginals**: the
one-sample bootstrap processes of the pooled sample with resample sizes `nⱼ` converge
conditionally to the tight `H`-Brownian bridge (marginals `N(0, Cov_H)`), and the `j`th
permutation block to `√(1 − rⱼ)` times it. -/
private theorem kSample_resampling_limits_alt [NeZero K] [Nonempty 𝓕]
    {P : Fin K → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin K → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin K → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    (∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)) ∧
      ∀ j, CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l ν) ∧
    ∀ j, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        ((1 - r j) • covMatrix (kSampleMix r P) fun x =>
          WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)) ∧
      CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l ν := by
  set μ := Measure.pi fun q => canonLaw (P q) with hμ
  let X : Fin K → ℕ → (Fin K → ℕ → 𝒳) → 𝒳 := fun j t ω => ω j t
  have hX : ∀ j t, Measurable (X j t) := fun j t =>
    (measurable_pi_apply t).comp (measurable_pi_apply j)
  have hXind : ∀ j, iIndepFun (X j) μ := fun j => iIndepFun_eval_pi_canonLaw_alt P j
  have hPX : ∀ j t, μ.map (X j t) = P j := fun j t => map_eval_pi_canonLaw_alt P j t
  have hXid : ∀ j t, IdentDistrib (X j t) (X j 0) μ μ := fun j t =>
    ⟨(hX j t).aemeasurable, (hX j 0).aemeasurable, by rw [hPX, hPX]⟩
  have hGP' : ∀ j, MemLp G 2 (μ.map (X j 0)) := fun j => by rw [hPX]; exact hGP j
  have hnet : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal ε := fun j => by
    rw [hPX]; exact (hD j).2.1
  have haec : ∀ j, ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m in atTop, μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
        eLpNorm (f - g) 2 (μ.map (X j 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X j 0)) (f - g) (fun t : Fin m => X j t ω)|} ≤ η := by
    intro j x hx η hη
    rw [hPX]
    obtain ⟨δ, hδ, h⟩ := (hD j).2.2 x hx η hη
    exact ⟨δ, hδ, h.mono fun m hm => (measure_eval_preimage_le_alt P j {y | ∃ f ∈ 𝓕,
      ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (P j) < ENNReal.ofReal δ ∧
        x < |empProc (P j) (f - g) (fun t : Fin m => canonSample t y)|}).trans hm⟩
  have hN : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  have hkc : ∀ j, ∀ᶠ i in l, r j / 2 * ∑ q, (n i q : ℝ) ≤ n i j := fun j => by
    filter_upwards [(hr j).eventually (lt_mem_nhds (half_lt_self (hr0 j))), hN] with i hi hNi
    have hpos : (0 : ℝ) < ∑ q, (n i q : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hNi
    exact ((lt_div_iff₀ hpos).1 hi).le
  have hkN : ∀ j i, n i j ≤ ∑ q, n i q := fun j i =>
    Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ j)
  have hPfun : (fun j => μ.map (X j 0)) = P := funext fun j => hPX j 0
  obtain ⟨ν, hνp, htν, hνm, hconv⟩ := exists_poolBootLawLInf_kSamplePool_limit_of_donsker hX
    hXind hXid hpm hGP' hG hnet haec hn hr
  rw [hPfun] at hνm
  refine ⟨⟨ν, hνp, htν, hνm, fun j => hconv (fun i => n i j) (r j / 2) (half_pos (hr0 j))
    (hkc j)⟩, fun j => ?_⟩
  obtain ⟨ν, hνp, htν, hνm, h⟩ := exists_permLawLInf_kSamplePool_limit_of_donsker hX hXind hXid
    hpm hGP' hG hnet haec (k := fun i => n i j) (hkN j) hn hr (half_pos (hr0 j)) (hkc j)
    (hr j)
  rw [hPfun] at hνm
  refine ⟨ν, hνp, htν, hνm, ?_⟩
  have e : (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) =
      fun i ω => permLawLInf hG (kSamplePool (n i) fun q s => X q s ω) (hkN j i) := by
    funext i ω
    exact kSampleBlockLaw_eq_permLawLInf hG (n i) _ j (hkN j i)
  rw [e]
  exact h

/-- **Convergence of the bootstrap critical values of the `(k + 1)`-sample test under fixed
alternatives** (the extension of p. 511 to `k + 1` samples). On `((𝒳^∞)^{k+1}, ⊗ⱼ Pⱼ^∞)` let
`𝓕` be nonempty, pointwise measurable and `Pⱼ`-Donsker (`IsDonskerL2`) for every `j`, with an
envelope `G ∈ L₂(Pⱼ)` for every `j`, and let every `nⱼ → ∞` with `nⱼ/N → rⱼ > 0` along a
countably generated filter. Let `H = ∑ⱼ rⱼ Pⱼ`. Then there is a tight Borel law `ν` on
`ℓ^∞(𝓕)` whose marginal at `(f₁, …, f_d)` is the law of `∑_{j<k} Zⱼ²` for i.i.d.
`Zⱼ ∼ N(0, (Cov_H(f_a, f_b))_{a,b})` (the law of `∑_{j=1}^{k} 𝔾_{H,j}²` for i.i.d.
`H`-Brownian bridges), such that the conditional law of the bootstrap statistic `‖K̂‖_𝓕`
converges in outer probability to `ν ∘ ‖·‖⁻¹`, and for every `α ∈ (0, 1)` the law
`ν ∘ ‖·‖⁻¹` crosses `α` strictly at its upper `α`-quantile `c_α` and the bootstrap critical
value `ĉ_α` converges in outer probability to `c_α`. -/
theorem exists_tendstoOuterProb_kSampleBootCritVal_of_donsker [Nonempty 𝓕] {k : ℕ}
    {P : Fin (k + 1) → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin (k + 1) → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = (Measure.pi fun _ : Fin k =>
        multivariateGaussian 0 (covMatrix (kSampleMix r P) fun x =>
          WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)).map kSampleSqSum) ∧
      CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => kSampleBootLaw hG (kSamplePool (n i) ω) (n i)) l (ν.map (‖·‖)) ∧
      ∀ α : ℝ, 0 < α → α < 1 →
        IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
        TendstoOuterProb (Measure.pi fun q => canonLaw (P q))
          (fun i ω => kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α) l
          fun _ => upperQuantile (ν.map (‖·‖)) α := by
  obtain ⟨-, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 P
  set S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ := fun d φ =>
    covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x with hSdef
  have hS : ∀ d (φ : Fin d → 𝓕), (S d φ).PosSemidef := fun d φ =>
    posSemidef_covMatrix (MemLp.of_eval_piLp fun a =>
      memLp_kSampleMix fun j => memLp_two_of_envelope hpm (hGP j) hG (φ a).2)
  obtain ⟨⟨νP, hνP, htP, hmP, hboot⟩, -⟩ :=
    kSample_resampling_limits_alt hD hpm hGP hG hn hr hr0
  have := hνP
  obtain ⟨ν, hν, htν, hmν⟩ := exists_kSampleSqSum_limit_of_isTight htP (S := S) hS hmP k
  have := hν
  have hN : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  refine ⟨ν, hν, htν, hmν, condWeakConvOuterProb_kSampleBootLaw hG htP hS hmP htν hmν
    (N := fun i => ∑ q, n i q) (z := fun i ω => kSamplePool (n i) ω) hN hN hboot,
    fun α hα0 hα1 => ?_⟩
  have hc := isStrictUpperQuantile_map_norm_of_kSampleSqSum htP hS hmP htν hmν hα0 hα1
  exact ⟨hc, tendstoOuterProb_kSampleBootCritVal hG htP hS hmP htν hmν
    (N := fun i => ∑ q, n i q) (z := fun i ω => kSamplePool (n i) ω) hN hN hboot hc⟩

/-- **Convergence of the permutation critical values of the `(k + 1)`-sample test under fixed
alternatives** (the extension of p. 509 to `k + 1 ≥ 2` samples). Under the hypotheses
of `exists_tendstoOuterProb_kSampleBootCritVal_of_donsker`, with `k ≠ 0` and a measurable
envelope `G`, the tight law `ν` there (the law of `∑_{j=1}^{k} 𝔾_{H,j}²`, `H = ∑ⱼ rⱼ Pⱼ`) is also
the limit of the permutation statistic: the conditional law of `‖K̃‖_𝓕` converges in outer
probability to `ν ∘ ‖·‖⁻¹`, and for every `α ∈ (0, 1)` the permutation critical value `c̃_α`
converges in outer probability to the upper `α`-quantile `c_α` of `ν ∘ ‖·‖⁻¹`, at which this
law crosses `α` strictly. -/
theorem exists_tendstoOuterProb_kSamplePermCritVal_of_donsker [Nonempty 𝓕] {k : ℕ}
    (hk : k ≠ 0) {P : Fin (k + 1) → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    (hD : ∀ j, IsDonskerL2 (P j) 𝓕) (hpm : IsPointwiseMeasurable 𝓕) (hGm : Measurable G)
    (hGP : ∀ j, MemLp G 2 (P j)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin (k + 1) → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    (hr0 : ∀ j, 0 < r j) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf 𝓕), IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = (Measure.pi fun _ : Fin k =>
        multivariateGaussian 0 (covMatrix (kSampleMix r P) fun x =>
          WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)).map kSampleSqSum) ∧
      CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => kSamplePermLaw hG (n i) (kSamplePool (n i) ω)) l (ν.map (‖·‖)) ∧
      ∀ α : ℝ, 0 < α → α < 1 →
        IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
        TendstoOuterProb (Measure.pi fun q => canonLaw (P q))
          (fun i ω => kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α) l
          fun _ => upperQuantile (ν.map (‖·‖)) α := by
  obtain ⟨-, hr1⟩ := nonneg_and_sum_eq_one_of_tendsto_div_sum (hn 0) hr
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 P
  set S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ := fun d φ =>
    covMatrix (kSampleMix r P) fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x with hSdef
  have hS : ∀ d (φ : Fin d → 𝓕), (S d φ).PosSemidef := fun d φ =>
    posSemidef_covMatrix (MemLp.of_eval_piLp fun a =>
      memLp_kSampleMix fun j => memLp_two_of_envelope hpm (hGP j) hG (φ a).2)
  obtain ⟨⟨νP, hνP, htP, hmP, -⟩, hblock⟩ :=
    kSample_resampling_limits_alt hD hpm hGP hG hn hr hr0
  have := hνP
  choose νB hνB htB hmB hcB using hblock
  have : ∀ j, IsProbabilityMeasure (νB j) := hνB
  obtain ⟨ν, hν, htν, hmν⟩ := exists_kSampleSqSum_limit_of_isTight htP (S := S) hS hmP k
  have := hν
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    obtain ⟨⟨f, hf⟩⟩ := (inferInstance : Nonempty 𝓕)
    exact le_trans (abs_nonneg _) (hG f hf x)
  obtain ⟨hBd, hLd⟩ := tendsto_measure_kSamplePool_moments_pi (hGm.add_const 1)
    (fun j => (hGP j).add (memLp_const 1)) (fun y => by linarith [hG0 y]) hn
  have hNt : Tendsto (fun i => ∑ q, n i q) l atTop := tendsto_atTop_mono
    (fun i => Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0)) (hn 0)
  have hcond := condWeakConvOuterProb_kSamplePermLaw hG hS hk hr0 htB
    (fun j d φ => hmB j d φ) htν hmν (F := fun x => G x + 1) (fun x => by linarith [hG0 x])
    (fun f hf x => by linarith [hG f hf x]) hNt hr hBd hLd hcB
  have hνn : IsProbabilityMeasure (ν.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  refine ⟨ν, hν, htν, hmν, hcond, fun α hα0 hα1 => ?_⟩
  have hc := isStrictUpperQuantile_map_norm_of_kSampleSqSum htP hS hmP htν hmν hα0 hα1
  exact ⟨hc, CondWeakConvOuterProb.tendstoOuterProb_upperQuantile hc hcond⟩

end Alternatives

/-! ### Non-vacuity: three samples from three different laws -/

section Examples

/-- The facts about the class of rational half-line indicators used below. -/
private theorem ratHalfLineClass_facts_crit :
    Nonempty ratHalfLineClass ∧ IsPointwiseMeasurable ratHalfLineClass ∧
      (∀ (R : Measure ℝ) [IsProbabilityMeasure R], IsDonskerL2 R ratHalfLineClass) := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  exact ⟨⟨⟨_, mem_range_self (0 : ℚ)⟩⟩, ⟨hmeas, ratHalfLineClass, subset_rfl,
    countable_range _, fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    fun R _ => isDonskerL2_of_l2Bracketing hmeas (ne_top_of_le_ne_top
      l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset))⟩

/-- **Non-vacuity of the convergence of the critical values under alternatives, with three
samples from three different laws.** Three samples of equal sizes `i` from
`P₀ = ½(δ₀ + δ₁)`, `P₁ = ½(δ₁ + δ₂)`, `P₂ = ½(δ₂ + δ₃)`, the class of rational half-line
indicators (envelope `1`) and `α ∈ (0, 1)`: there is a tight law `ν` with the marginals of
`𝔾_{H,1}² + 𝔾_{H,2}²`, `H = ⅓(P₀ + P₁ + P₂)`, whose norm crosses `α` strictly at its upper
`α`-quantile `c_α`; the limit is non-degenerate, `c_α > 0` (`Var_H 1{x ≥ 2} = 1/4`); and both
the bootstrap and the permutation critical values of the three-sample test converge to `c_α`
in outer probability. -/
theorem tendstoOuterProb_kSampleCritVal_shiftedTwoPoint_three {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf ratHalfLineClass), IsCompact C ∧
        ENNReal.ofReal (1 - ε) ≤ ν C) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) =
        (Measure.pi fun _ : Fin 2 => multivariateGaussian 0
          (covMatrix (kSampleMix (fun _ : Fin 3 => (1 / 3 : ℝ)) shiftedTwoPointLaw) fun x =>
            WithLp.toLp 2 fun a => (φ a : ℝ → ℝ) x)).map kSampleSqSum) ∧
      IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      TendstoOuterProb (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
        (fun i ω => kSampleBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun _ : Fin 3 => i) ω) (fun _ : Fin 3 => i) α) atTop
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      TendstoOuterProb (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
        (fun i ω => kSamplePermCritVal ratHalfLineClass_le_one (fun _ : Fin 3 => i)
          (kSamplePool (fun _ : Fin 3 => i) ω) α) atTop
        (fun _ => upperQuantile (ν.map (‖·‖)) α) := by
  obtain ⟨hne, hpm, hD⟩ := ratHalfLineClass_facts_crit
  have hn : ∀ j : Fin 3, Tendsto (fun i : ℕ => (fun _ : Fin 3 => i) j) atTop atTop :=
    fun _ => tendsto_id
  have hr : ∀ j : Fin 3, Tendsto (fun i : ℕ => (((fun _ : Fin 3 => i) j : ℕ) : ℝ) /
      ∑ q : Fin 3, (((fun _ : Fin 3 => i) q : ℕ) : ℝ)) atTop
      (𝓝 ((fun _ : Fin 3 => (1 / 3 : ℝ)) j)) := by
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have : (0 : ℝ) < i := by exact_mod_cast hi
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  have hr0 : ∀ j : Fin 3, (0 : ℝ) < (fun _ : Fin 3 => (1 / 3 : ℝ)) j := fun _ => by norm_num
  have hGP : ∀ j : Fin 3, MemLp (fun _ : ℝ => (1 : ℝ)) 2 (shiftedTwoPointLaw j) :=
    fun _ => memLp_const 1
  obtain ⟨ν, hν, htν, hmν, -, hboot⟩ :=
    exists_tendstoOuterProb_kSampleBootCritVal_of_donsker (k := 2) (fun j => hD _) hpm hGP
      ratHalfLineClass_le_one hn hr hr0
  obtain ⟨ν', hν', htν', hmν', -, hperm⟩ :=
    exists_tendstoOuterProb_kSamplePermCritVal_of_donsker (k := 2) two_ne_zero
      (fun j => hD _) hpm measurable_const hGP ratHalfLineClass_le_one hn hr hr0
  have := hν
  have := hν'
  have heq : ν' = ν := measure_eq_of_map_coordVec_eq_of_isTight htν' htν fun d φ => by
    rw [hmν, hmν']
  rw [heq] at hperm
  obtain ⟨hc, hb⟩ := hboot α hα0 hα1
  have := hne
  have hr1 : ∑ j : Fin 3, (fun _ : Fin 3 => (1 / 3 : ℝ)) j = 1 := by norm_num
  have := isProbabilityMeasure_kSampleMix (fun j => (hr0 j).le) hr1 shiftedTwoPointLaw
  obtain ⟨⟨νP, hνP, htP, hmP, -⟩, -⟩ := kSample_resampling_limits_alt (fun j => hD _) hpm hGP
    ratHalfLineClass_le_one hn hr hr0
  have := hνP
  set H := kSampleMix (fun _ : Fin 3 => (1 / 3 : ℝ)) shiftedTwoPointLaw with hH
  have hS : ∀ d (φ : Fin d → ratHalfLineClass),
      (covMatrix H fun x => WithLp.toLp 2 fun a => (φ a : ℝ → ℝ) x).PosSemidef :=
    fun d φ => posSemidef_covMatrix (MemLp.of_eval_piLp fun a =>
      memLp_kSampleMix fun j => memLp_two_of_envelope hpm (hGP j) ratHalfLineClass_le_one
        (φ a).2)
  set t : ratHalfLineClass := ⟨(Ici ((2 : ℚ) : ℝ)).indicator fun _ => 1, ⟨2, rfl⟩⟩ with htdef
  have hf2 : ∀ j, MemLp (t : ℝ → ℝ) 2 (shiftedTwoPointLaw j) := fun j =>
    memLp_two_of_envelope hpm (hGP j) ratHalfLineClass_le_one t.2
  have hfi : ∀ j, Integrable (t : ℝ → ℝ) (shiftedTwoPointLaw j) := fun j =>
    (hf2 j).integrable one_le_two
  have hff : (t : ℝ → ℝ) * (t : ℝ → ℝ) = (t : ℝ → ℝ) := by
    funext x
    simp only [htdef, Pi.mul_apply, indicator_apply]
    split_ifs <;> norm_num
  have hI : ∫ x, (t : ℝ → ℝ) x ∂H = 1 / 2 := by
    rw [hH, integral_kSampleMix (fun j => (hr0 j).le) hfi, Fin.sum_univ_three]
    simp only [smul_eq_mul, htdef, integral_indicator_Ici_shiftedTwoPointLaw]
    norm_num [indicator_apply]
  have hvar : covMatrix H (fun x => WithLp.toLp 2 fun a : Fin 1 =>
      ((fun _ : Fin 1 => t) a : ℝ → ℝ) x) 0 0 = 1 / 4 := by
    simp only [covMatrix, Matrix.of_apply]
    rw [covariance_eq_sub (memLp_kSampleMix hf2) (memLp_kSampleMix hf2), hff, hI]
    norm_num
  have hpos := upperQuantile_map_norm_pos_of_kSampleSqSum htP
    (S := fun d φ => covMatrix H fun x => WithLp.toLp 2 fun a => (φ a : ℝ → ℝ) x) hS hmP htν
    hmν (t := t) (by rw [hvar]; norm_num) hα0 hα1
  exact ⟨ν, hν, htν, hmν, hc, hpos, hb, (hperm α hα0 hα1).2⟩

end Examples

end EmpiricalProcess
