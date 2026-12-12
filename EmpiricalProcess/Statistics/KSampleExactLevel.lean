/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSampleAlternativesCriticalValues

/-!
# Exact asymptotic level of the bootstrap and permutation `k`-sample tests

van der Vaart and Wellner (2023), Problem 3.8.2 (p. 512): for `k + 1` independent i.i.d.
samples from `P` (the book's `k` samples are `k + 1` here, so its limit `∑_{j=1}^{k−1} 𝔾ⱼ²` is
`∑_{j=1}^{k} 𝔾ⱼ²` here), the statistic `K = ∑ⱼ nⱼ(ℙ_{j,nⱼ} − ℍ_N)²` converges under the null
hypothesis to `∑_{j=1}^{k} 𝔾ⱼ²` for i.i.d. `P`-Brownian bridges `𝔾ⱼ`, and "critical values for
a test based on `‖K‖_𝓕` can be set both by a permutation and a bootstrap procedure".

For the critical values to have the asymptotic level `α` exactly, the law `L` of
`‖∑_{j<k} 𝔾ⱼ²‖_𝓕` must cross `α` strictly at its upper `α`-quantile `c_α` and have no atom at
`c_α`. The strict crossing holds for every `k`
(`isStrictUpperQuantile_map_norm_of_kSampleSqSum`). This file proves the absence of atoms on
`(0, ∞)` and derives the exact level of both tests for every number of samples.

## Main results

* `measure_singleton_map_norm_of_kSampleSqSum`: **the law of `‖∑_{j<k} 𝔾ⱼ²‖_T` has no atom
  in `(0, ∞)`**, for any tight centred Gaussian `𝔾` on `ℓ^∞(T)`, `T` nonempty. As for the
  strict crossing, `‖∑ⱼ 𝔾ⱼ²‖_T = ‖𝕃‖²_{T×B}` with the centred Gaussian process
  `𝕃(t, v) = ∑ⱼ vⱼ 𝔾ⱼ(t)` indexed by `T` times the closed unit ball `B` of `ℝ^k`; the norm
  of a tight centred Gaussian law other than `δ₀` has no atoms (Corollary A.2.10, p. 610,
  and its proof).
* `kSampleBootTest_level_of_l2Bracketing`, `kSamplePermTest_level_of_l2Bracketing`: **the
  bootstrap and permutation `k`-sample tests have asymptotic level exactly `α`** for every
  `k ≥ 1` (at least two samples) and every `α ∈ (0, 1)`, when some `f ∈ 𝓕` has positive
  variance under `P`: `c_α > 0`, `L` crosses `α` strictly at `c_α` without an atom there, the
  critical values converge to `c_α` in outer probability, and `P*(‖K‖_𝓕 > ĉ_α) → α`.
* `kSampleBootTest_level_ratHalfLine`, `kSamplePermTest_level_ratHalfLine`: non-vacuity with
  three samples of sizes `(j + 1)(i + 1)` from any law on `ℝ` with a half-line indicator of
  positive variance, and the class of rational half-line indicators;
  `kSampleBootTest_level_twoPoint`, `kSamplePermTest_level_twoPoint`: the bootstrap and the
  permutation tests for the two-point law `½(δ₀ + δ₁)`.

## Relation to the book

* The book gives no argument for the critical values of Problem 3.8.2. For two samples it
  appeals to the positive density of `‖𝔾_H‖_𝓕` (p. 509, citing Beran and Millar (1986),
  Proposition 2); here the
  strict crossing and the absence of atoms come from Corollary A.2.10 for the Gaussian process
  `𝕃`.
* The class and size conditions are those of `kSampleBootTest_of_l2Bracketing` and
  `kSamplePermTest_of_l2Bracketing`: pointwise measurability, an envelope in `L₂(P)` (measurable
  for the permutation test), a finite `L₂(P)` bracketing integral, and sizes `nⱼ → ∞` with
  `nⱼ ≥ c N` (bootstrap), resp. `nⱼ/N → rⱼ > 0` (permutation), along a countably generated
  filter.
* The positive variance of one `f ∈ 𝓕` excludes the degenerate limit `L = δ₀`, for which the
  upper `α`-quantile is `0` and is an atom.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace EmpiricalProcess

/-! ### No atoms for the norm of `∑_{j<k} 𝔾ⱼ²` -/

section NoAtom

variable {T : Type*} {k d : ℕ}

/-- The linear image `a ↦ ∑ⱼ Cⱼ(a) yⱼ(a)` of `k` i.i.d. `N(0, S)` vectors in `ℝ^d` is centred
normal. Proved through characteristic functions. -/
private theorem map_sum_diag_pi_gaussian_noAtom {S : Matrix (Fin d) (Fin d) ℝ}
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
private abbrev NoAtomBall (k : ℕ) := {v : EuclideanSpace ℝ (Fin k) // ‖v‖ ≤ 1}

private theorem abs_sum_mul_le_noAtomBall (g : Fin k → LInf T) (p : T × NoAtomBall k) :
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

/-- The map `(gⱼ)ⱼ ↦ ((t, v) ↦ ∑ⱼ vⱼ gⱼ(t))` from `ℓ^∞(T)^k` to `ℓ^∞(T × B)`. -/
private noncomputable def noAtomBallLin (g : Fin k → LInf T) : LInf (T × NoAtomBall k) :=
  ⟨fun p => ∑ j, (p.2 : EuclideanSpace ℝ (Fin k)) j * g j p.1,
    memℓp_infty_iff.2 ⟨∑ j, ‖g j‖, by
      rintro _ ⟨p, rfl⟩
      exact (Real.norm_eq_abs _).trans_le (abs_sum_mul_le_noAtomBall g p)⟩⟩

private theorem noAtomBallLin_apply (g : Fin k → LInf T) (p : T × NoAtomBall k) :
    noAtomBallLin g p = ∑ j, (p.2 : EuclideanSpace ℝ (Fin k)) j * g j p.1 := rfl

private theorem continuous_noAtomBallLin : Continuous (noAtomBallLin (T := T) (k := k)) := by
  refine (LipschitzWith.of_dist_le_mul (K := (k : NNReal)) fun g h => ?_).continuous
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun p => ?_
  have e : (noAtomBallLin g - noAtomBallLin h) p =
      ∑ j, (p.2 : EuclideanSpace ℝ (Fin k)) j * (g - h) j p.1 := by
    simp only [lp.coeFn_sub, Pi.sub_apply, noAtomBallLin_apply, ← Finset.sum_sub_distrib,
      mul_sub]
  rw [e, Real.norm_eq_abs]
  refine (abs_sum_mul_le_noAtomBall (g - h) p).trans ?_
  calc ∑ j, ‖(g - h) j‖ ≤ ∑ _j : Fin k, dist g h := Finset.sum_le_sum fun j _ => by
        rw [Pi.sub_apply, ← dist_eq_norm]; exact dist_le_pi_dist g h j
    _ = (k : NNReal) * dist g h := by simp

/-- `‖(t, v) ↦ ∑ⱼ vⱼ gⱼ(t)‖² = ‖∑ⱼ gⱼ²‖` (Cauchy–Schwarz, with equality at `v ∥ (gⱼ(t))ⱼ`). -/
private theorem norm_noAtomBallLin_sq (g : Fin k → LInf T) :
    ‖noAtomBallLin g‖ ^ 2 = ‖∑ j, g j * g j‖ := by
  have hsum : ∀ t, (∑ j, g j * g j) t = ∑ j, g j t ^ 2 := fun t => by
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.infty_coeFn_mul, Pi.mul_apply, sq]
  set x : T → EuclideanSpace ℝ (Fin k) := fun t => WithLp.toLp 2 fun j => g j t with hx
  have hxn : ∀ t, ‖x t‖ ^ 2 = ∑ j, g j t ^ 2 := fun t => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    simp [hx]
  have hinner : ∀ (t : T) (v : EuclideanSpace ℝ (Fin k)),
      ∑ j, v j * g j t = inner ℝ v (x t) := fun t v => by
    simp [hx, PiLp.inner_apply, mul_comm]
  have hup : ‖noAtomBallLin g‖ ≤ √‖∑ j, g j * g j‖ := by
    refine lp.norm_le_of_forall_le (Real.sqrt_nonneg _) fun p => ?_
    rw [Real.norm_eq_abs, noAtomBallLin_apply, hinner]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(p.2 : EuclideanSpace ℝ (Fin k))‖ * ‖x p.1‖ ≤ 1 * ‖x p.1‖ :=
          mul_le_mul_of_nonneg_right p.2.2 (norm_nonneg _)
      _ = √(‖x p.1‖ ^ 2) := by rw [one_mul, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ √‖∑ j, g j * g j‖ := Real.sqrt_le_sqrt (by
          rw [hxn, ← hsum]
          exact (le_abs_self _).trans (by
            simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (∑ j, g j * g j) p.1))
  have hlow : ‖∑ j, g j * g j‖ ≤ ‖noAtomBallLin g‖ ^ 2 := by
    refine lp.norm_le_of_forall_le (sq_nonneg _) fun t => ?_
    rw [Real.norm_eq_abs, hsum, abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _),
      ← hxn]
    rcases eq_or_ne (x t) 0 with h0 | h0
    · rw [h0, norm_zero, sq, zero_mul]; positivity
    · have hpos : 0 < ‖x t‖ := norm_pos_iff.2 h0
      set v : EuclideanSpace ℝ (Fin k) := ‖x t‖⁻¹ • x t with hv
      have hvn : ‖v‖ ≤ 1 := by
        rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hval : noAtomBallLin g (t, ⟨v, hvn⟩) = ‖x t‖ := by
        rw [noAtomBallLin_apply, hinner]
        show inner ℝ v (x t) = ‖x t‖
        rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp
      have : ‖x t‖ ≤ ‖noAtomBallLin g‖ := by
        rw [← hval]
        exact (le_abs_self _).trans (by
          simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (noAtomBallLin g)
            (t, ⟨v, hvn⟩))
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
  refine le_antisymm ?_ hlow
  calc ‖noAtomBallLin g‖ ^ 2 ≤ (√‖∑ j, g j * g j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hup 2
    _ = ‖∑ j, g j * g j‖ := Real.sq_sqrt (norm_nonneg _)

/-- The law of `‖∑_{j<k} 𝔾ⱼ²‖` is the law of `‖𝕃‖²` for a tight law on `ℓ^∞(T × B)` with
centred normal marginals (the law of `𝕃(t, v) = ∑ⱼ vⱼ 𝔾ⱼ(t)`). -/
private theorem exists_noAtomBallLin_limit [Nonempty T]
    {νP : Measure (LInf T)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → T) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hmP : ∀ d (c : Fin d → T), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → T), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum) :
    ∃ ν₃ : Measure (LInf (T × NoAtomBall k)), IsProbabilityMeasure ν₃ ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (T × NoAtomBall k)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν₃ K) ∧
      (∀ d (c : Fin d → T × NoAtomBall k), ∃ S' : Matrix (Fin d) (Fin d) ℝ,
        ν₃.map (coordVec c) = multivariateGaussian 0 S') ∧
      ν.map (‖·‖) = (ν₃.map (‖·‖)).map (fun x => x ^ 2) := by
  have : Nonempty (NoAtomBall k) := ⟨⟨0, by simp⟩⟩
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
  have hY : AsymptoticallyTight μ (fun _ ω => noAtomBallLin ω) atTop :=
    hvec.comp_continuous (g := fun g => noAtomBallLin g) continuous_noAtomBallLin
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
    exact (Finset.sum_apply (c a) Finset.univ
      (fun i => (⇑(ω i) * ⇑(ω i) : T → ℝ))).symm
  set Lm : ∀ d, (Fin d → T × NoAtomBall k) → Measure (EuclideanSpace ℝ (Fin d)) := fun d c =>
    (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d (Prod.fst ∘ c))).map
      fun y => (WithLp.toLp 2 fun a => ∑ j, ((c a).2 : EuclideanSpace ℝ (Fin k)) j * y j a :
        EuclideanSpace ℝ (Fin d)) with hLm
  have hmY : ∀ d (c : Fin d → T × NoAtomBall k),
      WeakConv μ (fun _ ω => coordVec c (noAtomBallLin ω)) atTop (Lm d c) := by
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
  have hL : ν.map (‖·‖) = (ν₃.map (‖·‖)).map (fun x => x ^ 2) := by
    rw [heq, Measure.map_map (continuous_pow 2).measurable continuous_norm.measurable]
    have h1 := hwν₂.map continuous_norm
    have h2 := hwν₃.map ((continuous_pow 2).comp continuous_norm)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    refine tendsto_nhds_unique (h1 f) ((h2 f).congr fun i => ?_)
    congr 1
    funext ω
    simp only [Function.comp_apply, norm_noAtomBallLin_sq]
  refine ⟨ν₃, hν₃, htν₃, fun d c => ⟨_, (map_coordVec_eq (hint₃ d c)).trans
    (map_sum_diag_pi_gaussian_noAtom (hS d _) _)⟩, hL⟩

/-- **No atoms in `(0, ∞)` for the norm of `∑_{j<k} 𝔾ⱼ²`** (Corollary A.2.10, p. 610, and its
proof, through a Gaussian process on a larger index set). Let `ν_P` be a tight Borel law on
`ℓ^∞(T)` with centred normal marginals `N(0, S c)`, and let `ν` be a tight Borel law on
`ℓ^∞(T)` whose marginal at `c` is the law of `∑_{j<k} Zⱼ²` for i.i.d. `Zⱼ ∼ N(0, S c)` (the
law of `∑_{j<k} 𝔾ⱼ²` for i.i.d. `𝔾ⱼ ∼ ν_P`). Then the law of `‖·‖` under `ν` gives no mass
to any `c > 0`. -/
theorem measure_singleton_map_norm_of_kSampleSqSum [Nonempty T]
    {νP : Measure (LInf T)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → T) → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ d c, (S d c).PosSemidef)
    (hmP : ∀ d (c : Fin d → T), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ν : Measure (LInf T)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → T), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin k => multivariateGaussian 0 (S d c)).map kSampleSqSum)
    {c : ℝ} (hc : 0 < c) : ν.map (‖·‖) {c} = 0 := by
  obtain ⟨ν₃, hν₃, htν₃, hmarg3, hL⟩ := exists_noAtomBallLin_limit htP hS hmP htν hmν
  have := hν₃
  have hsq : c = (√c) ^ 2 := (Real.sq_sqrt hc.le).symm
  have hIio : ν₃.map (‖·‖) (Iio 0) = 0 := by
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio]
    convert measure_empty (μ := ν₃)
    ext z
    simp
  rw [hL, hsq]
  by_cases hne : ν₃ = Measure.dirac 0
  · refine measure_singleton_map_sq_eq_zero hIio (Real.sqrt_pos.2 hc) ?_
    rw [hne, Measure.map_dirac' continuous_norm.measurable, norm_zero,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [(Real.sqrt_pos.2 hc).ne]
  · exact measure_singleton_map_sq_eq_zero hIio (Real.sqrt_pos.2 hc)
      (measure_singleton_map_norm_eq_zero_of_isTight htν₃ hmarg3 hne _)

end NoAtom

/-! ### Exact level of the `k`-sample tests -/

section Level

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The covariance-matrix entry of one function is its variance. -/
private theorem covMatrix_single_ne_zero {P : Measure 𝒳} {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    (hfm : AEMeasurable f P) (hv : 0 < variance f P) :
    (covMatrix P fun x => WithLp.toLp 2 fun j : Fin 1 =>
      (((fun _ => (⟨f, hf⟩ : 𝓕)) j : 𝓕) : 𝒳 → ℝ) x) 0 0 ≠ 0 := by
  simp only [covMatrix, Matrix.of_apply]
  rw [show (fun ω : 𝒳 => (WithLp.toLp 2 (fun _ : Fin 1 => f ω) : EuclideanSpace ℝ (Fin 1)) 0) =
    f from rfl, covariance_self hfm]
  exact hv.ne'

/-- The `P`-Brownian bridge law of a class with a finite bracketing integral, with its
marginals written as covariance matrices under `P`. -/
private theorem exists_bridge_level [Nonempty 𝓕] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) :
    ∃ νP : Measure (LInf 𝓕), IsProbabilityMeasure νP ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K) ∧
      (∀ d (φ : Fin d → 𝓕), (covMatrix P fun x =>
        WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x).PosSemidef) ∧
      ∀ d (φ : Fin d → 𝓕), νP.map (coordVec φ) = multivariateGaussian 0
        (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x) := by
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  obtain ⟨νP, hνP, htP, -, hint⟩ :=
    (isDonskerL2_of_l2Bracketing hFm hJ).exists_weakConv hFm (hGP.integrable one_le_two) hG
  refine ⟨νP, hνP, htP, fun d φ => ?_, fun d φ => ?_⟩
  · have h := posSemidef_covMatrix_of_envelope (μ := canonLaw P) (X := canonSample)
      (measurable_canonSample 0) hpm (by rw [map_canonSample]; exact hGP) hG φ
    rwa [map_canonSample] at h
  · rw [map_coordVec_eq (hint d φ), empiricalCovMatrix_eq_covMatrix_map
      (measurable_canonSample 0) fun j => hFm _ (φ j).2, map_canonSample]

/-- **The bootstrap `k`-sample test has asymptotic level exactly `α`** (Problem 3.8.2, p. 512,
last sentence, with the bootstrap of §3.8.2). Let `𝓕` be pointwise measurable with an envelope
`G ∈ L₂(P)` and a finite `L₂(P)` bracketing integral, let some `f ∈ 𝓕` have positive variance
under `P`, and let `k + 1 ≥ 2` independent i.i.d. samples from `P` have sizes `nⱼ → ∞` with
`nⱼ ≥ c ∑ₗ nₗ` eventually (`c > 0`), along a countably generated filter. Let `ν` be the tight
law on `ℓ^∞(𝓕)` with the marginals of `∑_{j<k} 𝔾ⱼ²` (i.i.d. `P`-Brownian bridges; `ν` is unique
by `measure_eq_of_map_coordVec_eq_of_isTight`), `L = ν ∘ ‖·‖⁻¹` the null limit of `‖K‖_𝓕`, and
`c_α` its upper `α`-quantile, `α ∈ (0, 1)`. Then `c_α > 0`, `L` crosses `α` strictly at `c_α`
without an atom there, the bootstrap critical value `ĉ_α` converges to `c_α` in outer
probability, and `P*(‖K‖_𝓕 > ĉ_α) → α`. -/
theorem kSampleBootTest_level_of_l2Bracketing [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCentredBounded P 𝓕) {k : ℕ} (hk : k ≠ 0) {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    (hv : 0 < variance f P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = (Measure.pi fun _ : Fin k =>
        multivariateGaussian 0 (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)).map
          kSampleSqSum) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => ‖kSampleProc hB (n i) ω‖) l (ν.map (‖·‖)) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      ν.map (‖·‖) {upperQuantile (ν.map (‖·‖)) α} = 0 ∧
      TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        {ω | kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α < ‖kSampleProc hB (n i) ω‖})
        l (𝓝 (ENNReal.ofReal α)) := by
  have : NeZero k := ⟨hk⟩
  obtain ⟨ν, hν, htν, hmν, hwN, -, hall⟩ :=
    kSampleBootTest_of_l2Bracketing hpm hGP hG hJ hB hn hc hnc
  have : IsProbabilityMeasure ν := hν
  obtain ⟨νP, hνP, htP, hS, hmP⟩ := exists_bridge_level hpm hGP hG hJ
  have : IsProbabilityMeasure νP := hνP
  have hcr := isStrictUpperQuantile_map_norm_of_kSampleSqSum htP hS hmP htν hmν hα0 hα1
  have hpos := upperQuantile_map_norm_pos_of_kSampleSqSum htP hS hmP htν hmν
    (t := ⟨f, hf⟩) (covMatrix_single_ne_zero hf (hpm.1 f hf).aemeasurable hv) hα0 hα1
  have hatom := measure_singleton_map_norm_of_kSampleSqSum htP hS hmP htν hmν hpos
  exact ⟨ν, hν, htν, hmν, hwN, hpos, hcr, hatom, hall α _ hcr hatom⟩

/-- **The permutation `k`-sample test has asymptotic level exactly `α`** (Problem 3.8.2,
p. 512, last sentence, with §3.8.1). Let `𝓕` be pointwise measurable with a measurable
envelope `G ∈ L₂(P)` and a finite `L₂(P)` bracketing integral, let some `f ∈ 𝓕` have positive
variance under `P`, and let `k + 1 ≥ 2` independent i.i.d. samples from `P` have sizes
`nⱼ → ∞` with `nⱼ/N → rⱼ > 0`, along a countably generated filter. With `ν`, `L` and `c_α` as
in `kSampleBootTest_level_of_l2Bracketing`: `c_α > 0`, `L` crosses `α` strictly at `c_α`
without an atom there, the permutation critical value `c̃_α` converges to `c_α` in outer
probability, and `P*(‖K‖_𝓕 > c̃_α) → α`. -/
theorem kSamplePermTest_level_of_l2Bracketing [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGm : Measurable G)
    (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCentredBounded P 𝓕) {k : ℕ} (hk : k ≠ 0) {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin (k + 1) → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) (hv : 0 < variance f P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = (Measure.pi fun _ : Fin k =>
        multivariateGaussian 0 (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)).map
          kSampleSqSum) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => ‖kSampleProc hB (n i) ω‖) l (ν.map (‖·‖)) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (ν.map (‖·‖)) α) ∧
      ν.map (‖·‖) {upperQuantile (ν.map (‖·‖)) α} = 0 ∧
      TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α) l
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        {ω | kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α < ‖kSampleProc hB (n i) ω‖})
        l (𝓝 (ENNReal.ofReal α)) := by
  have : NeZero k := ⟨hk⟩
  obtain ⟨ν, hν, htν, hmν, hwN, -, hall⟩ :=
    kSamplePermTest_of_l2Bracketing hpm hGm hGP hG hJ hB hn hk hr0 hr
  have : IsProbabilityMeasure ν := hν
  obtain ⟨νP, hνP, htP, hS, hmP⟩ := exists_bridge_level hpm hGP hG hJ
  have : IsProbabilityMeasure νP := hνP
  have hcr := isStrictUpperQuantile_map_norm_of_kSampleSqSum htP hS hmP htν hmν hα0 hα1
  have hpos := upperQuantile_map_norm_pos_of_kSampleSqSum htP hS hmP htν hmν
    (t := ⟨f, hf⟩) (covMatrix_single_ne_zero hf (hpm.1 f hf).aemeasurable hv) hα0 hα1
  have hatom := measure_singleton_map_norm_of_kSampleSqSum htP hS hmP htν hmν hpos
  exact ⟨ν, hν, htν, hmν, hwN, hpos, hcr, hatom, hall α _ hcr hatom⟩

end Level

/-! ### Non-vacuity -/

section Examples

/-- The class of rational half-line indicators: pointwise measurable, with a finite `L₂(P)`
bracketing integral for every law `P` on `ℝ`. -/
private theorem ratHalfLineClass_facts_level (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseMeasurable ratHalfLineClass ∧ l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  exact ⟨⟨hmeas, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)⟩

private theorem tendsto_threeSizes (j : Fin 3) :
    Tendsto (fun i : ℕ => ((j : ℕ) + 1) * (i + 1)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (tendsto_add_atTop_nat 1)

private theorem sum_threeSizes (i : ℕ) :
    ∑ q : Fin 3, ((((q : ℕ) + 1) * (i + 1) : ℕ) : ℝ) = 6 * ((i : ℝ) + 1) := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring

/-- The sizes `nⱼ = (j + 1)(i + 1)`, `j < 3`, satisfy `nⱼ ≥ N/6`. -/
private theorem threeSizes_ge (i : ℕ) (j : Fin 3) :
    1 / 6 * ∑ q : Fin 3, ((((q : ℕ) + 1) * (i + 1) : ℕ) : ℝ) ≤ (((j : ℕ) + 1) * (i + 1) : ℕ) := by
  rw [sum_threeSizes]
  push_cast
  have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The proportions of the sizes `nⱼ = (j + 1)(i + 1)`, `j < 3`, are `(j + 1)/6`. -/
private theorem tendsto_threeSizes_ratio (j : Fin 3) :
    Tendsto (fun i : ℕ => (((((j : ℕ) + 1) * (i + 1) : ℕ) : ℝ)) /
      ∑ q : Fin 3, ((((q : ℕ) + 1) * (i + 1) : ℕ) : ℝ)) atTop (𝓝 (((j : ℝ) + 1) / 6)) := by
  refine tendsto_const_nhds.congr fun i => ?_
  have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [sum_threeSizes]
  push_cast
  field_simp

/-- **Non-vacuity of `kSampleBootTest_level_of_l2Bracketing` with three samples**: samples of
sizes `(j + 1)(i + 1)`, `j = 0, 1, 2`, from a law `P` on `ℝ` under which some half-line
indicator `1{x ≥ q}` has positive variance (e.g. `variance_indicator_Ici_one_twoPoint_pos`),
the class of rational half-line indicators, and `α ∈ (0, 1)`: the null limit `L` of `‖K‖_𝓕` is
the law of `‖𝔾₁² + 𝔾₂²‖_𝓕`, its upper `α`-quantile `c_α` is positive and not an atom, the
bootstrap critical value converges to `c_α` in outer probability, and the test has asymptotic
level exactly `α`. -/
theorem kSampleBootTest_level_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] {q : ℚ}
    (hq : 0 < variance ((Ici (q : ℝ)).indicator fun _ => (1 : ℝ)) P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) = (Measure.pi fun _ : Fin 2 =>
        multivariateGaussian 0 (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)).map
          kSampleSqSum) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      ν.map (‖·‖) {upperQuantile (ν.map (‖·‖)) α} = 0 ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSampleBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) α) atTop
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 3 => canonLaw P)
        {ω | kSampleBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) α <
            ‖kSampleProc (isPointwiseCentredBounded_ratHalfLineClass P)
              (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω‖})
        atTop (𝓝 (ENNReal.ofReal α)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts_level P
  obtain ⟨ν, hν, htν, hmν, -, hpos, -, hatom, hch, hlev⟩ :=
    kSampleBootTest_level_of_l2Bracketing (k := 2) hpm (memLp_const 1) ratHalfLineClass_le_one
      hJ (isPointwiseCentredBounded_ratHalfLineClass P) two_ne_zero tendsto_threeSizes
      (c := 1 / 6) (by norm_num) (fun j => Eventually.of_forall fun i => threeSizes_ge i j)
      (mem_range_self q) hq hα0 hα1
  exact ⟨ν, hν, htν, hmν, hpos, hatom, hch, hlev⟩

/-- **Non-vacuity of `kSamplePermTest_level_of_l2Bracketing` with three samples**: the setting
of `kSampleBootTest_level_ratHalfLine` (proportions `1/6, 1/3, 1/2`) with the permutation
critical value: it converges to the upper `α`-quantile `c_α > 0` of the law of
`‖𝔾₁² + 𝔾₂²‖_𝓕`, which is not an atom, and the test has asymptotic level exactly `α`. -/
theorem kSamplePermTest_level_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] {q : ℚ}
    (hq : 0 < variance ((Ici (q : ℝ)).indicator fun _ => (1 : ℝ)) P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) = (Measure.pi fun _ : Fin 2 =>
        multivariateGaussian 0 (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)).map
          kSampleSqSum) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      ν.map (‖·‖) {upperQuantile (ν.map (‖·‖)) α} = 0 ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePermCritVal ratHalfLineClass_le_one
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω) α) atTop
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 3 => canonLaw P)
        {ω | kSamplePermCritVal ratHalfLineClass_le_one
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω) α <
            ‖kSampleProc (isPointwiseCentredBounded_ratHalfLineClass P)
              (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω‖})
        atTop (𝓝 (ENNReal.ofReal α)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts_level P
  obtain ⟨ν, hν, htν, hmν, -, hpos, -, hatom, hct, hlev⟩ :=
    kSamplePermTest_level_of_l2Bracketing (k := 2) hpm measurable_const (memLp_const 1)
      ratHalfLineClass_le_one hJ (isPointwiseCentredBounded_ratHalfLineClass P) two_ne_zero
      tendsto_threeSizes (fun j => by positivity) tendsto_threeSizes_ratio
      (mem_range_self q) hq hα0 hα1
  exact ⟨ν, hν, htν, hmν, hpos, hatom, hct, hlev⟩

/-- **A fully concrete instance**: three samples of sizes `(j + 1)(i + 1)` from the two-point
law `½(δ₀ + δ₁)`, the class of rational half-line indicators, and `α ∈ (0, 1)`: the bootstrap
`3`-sample test has asymptotic level exactly `α`, with a positive critical-value limit that is
not an atom of the null limit (the indicator of `[1, ∞)` has positive variance,
`variance_indicator_Ici_one_twoPoint_pos`). -/
theorem kSampleBootTest_level_twoPoint {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) = (Measure.pi fun _ : Fin 2 =>
        multivariateGaussian 0 (covMatrix ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) +
          Measure.dirac 1)) fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)).map
          kSampleSqSum) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      ν.map (‖·‖) {upperQuantile (ν.map (‖·‖)) α} = 0 ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 3 =>
          canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
        (fun i ω => kSampleBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) α) atTop
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 3 =>
          canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
        {ω | kSampleBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) α <
            ‖kSampleProc (isPointwiseCentredBounded_ratHalfLineClass
              ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
              (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω‖})
        atTop (𝓝 (ENNReal.ofReal α)) :=
  kSampleBootTest_level_ratHalfLine _ variance_indicator_Ici_one_twoPoint_pos hα0 hα1


/-- **A fully concrete instance**: three samples of sizes `(j + 1)(i + 1)` from the two-point
law `½(δ₀ + δ₁)`, the class of rational half-line indicators, and `α ∈ (0, 1)`: the permutation
`3`-sample test has asymptotic level exactly `α`, with a positive critical-value limit that is
not an atom of the null limit (the indicator of `[1, ∞)` has positive variance,
`variance_indicator_Ici_one_twoPoint_pos`). -/
theorem kSamplePermTest_level_twoPoint {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) = (Measure.pi fun _ : Fin 2 =>
        multivariateGaussian 0 (covMatrix ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) +
          Measure.dirac 1)) fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)).map
          kSampleSqSum) ∧
      0 < upperQuantile (ν.map (‖·‖)) α ∧
      ν.map (‖·‖) {upperQuantile (ν.map (‖·‖)) α} = 0 ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 3 =>
          canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
        (fun i ω => kSamplePermCritVal ratHalfLineClass_le_one
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω) α) atTop
        (fun _ => upperQuantile (ν.map (‖·‖)) α) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 3 =>
          canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
        {ω | kSamplePermCritVal ratHalfLineClass_le_one
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω) α <
            ‖kSampleProc (isPointwiseCentredBounded_ratHalfLineClass
              ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
              (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω‖})
        atTop (𝓝 (ENNReal.ofReal α)) :=
  kSamplePermTest_level_ratHalfLine _ variance_indicator_Ici_one_twoPoint_pos hα0 hα1

end Examples

end EmpiricalProcess
