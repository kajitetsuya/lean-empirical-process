/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.RandomProjectionGram
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Random projections onto `p` directions: the coordinates `(ZᵗZ)^{−1/2} Zᵗ x`

van der Vaart and Wellner (2023), Example 1.13.5 (random projection, p. 80). For a matrix `Z`
with columns `z₁, …, z_p` in a finite-dimensional inner product space `F` (the book: an
`n × p` matrix, `F = ℝⁿ`), the orthogonal projection of `x ∈ F` onto the column space of `Z`
has coordinates `(ZᵗZ)^{−1/2} Zᵗ x` relative to the orthonormal columns of `Z (ZᵗZ)^{−1/2}`.
This file defines these coordinates, with `(ZᵗZ)^{−1/2}` the inverse of the positive
semidefinite square root of the Gram matrix `ZᵗZ` given by the continuous functional calculus,
proves that they are measurable in `(Z, x)`, and gives the deterministic estimate behind the
book's step "by Slutsky's lemma": if `d⁻¹ ZᵗZ` is close to `I_p`, the coordinates are close to
`d^{−1/2} Zᵗ x`, in both relative directions.

## Main declarations

* `entryDistOne M = ∑ᵢⱼ |Mᵢⱼ − δᵢⱼ|`: the entrywise distance of a matrix from the identity.
* `norm_toEuclideanLin_sub_le_of_mul_self`: for `T` positive semidefinite with `T² = M`,
  `‖(T − I) v‖ ≤ ‖(M − I) v‖` (no continuity of the square root is needed).
* `innerVec z x = Zᵗ x`, `gramInvSqrt z = (ZᵗZ)^{−1/2}`, `projCoordVec z x = (ZᵗZ)^{−1/2} Zᵗ x`.
* `gramInvSqrt_mul_gram_mul_gramInvSqrt`: the columns of `Z (ZᵗZ)^{−1/2}` are orthonormal when
  `ZᵗZ` is invertible.
* `norm_projCoordVec_sub_le`: with `K` the entrywise distance of `d⁻¹ ZᵗZ` from `I_p`,
  `‖d^{−1/2} Zᵗ x − Y‖ ≤ K ‖Y‖` and `(1 − K) ‖Y − d^{−1/2} Zᵗ x‖ ≤ K ‖d^{−1/2} Zᵗ x‖` for
  `Y = (ZᵗZ)^{−1/2} Zᵗ x`, whenever `K < 1`.
* `measurable_projCoordVec`: joint measurability of the coordinates.
* `tendsto_measure_entryDistOne_gram`: `dₙ⁻¹ ZₙᵗZₙ → I_p` in probability, in the entrywise
  distance, for independent standard Gaussian columns and `dₙ = dim Eₙ → ∞`.

## Conventions

When `ZᵗZ` is singular (an event of probability zero for Gaussian columns with `p ≤ dim F`),
`(ZᵗZ)^{−1/2}` is Mathlib's inverse of a singular matrix, the zero matrix; the estimates above
only use the event where `d⁻¹ ZᵗZ` is within entrywise distance `< 1` of `I_p`, on which `ZᵗZ` is
invertible.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set WithLp Matrix
open scoped MatrixOrder RealInnerProductSpace ENNReal

section Bounds

variable {p : ℕ}

theorem toEuclideanLin_apply_eq_toLp (A : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : toEuclideanLin A v = toLp 2 (A *ᵥ ofLp v) := rfl

theorem inner_toEuclideanLin_self (A : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ⟪toEuclideanLin A v, v⟫ = ofLp v ⬝ᵥ (A *ᵥ ofLp v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLpLin, toLin'_apply, star_trivial]

/-- The entrywise bound `‖A v‖ ≤ (∑ᵢⱼ |Aᵢⱼ|) ‖v‖`. -/
theorem norm_toEuclideanLin_le (A : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖toEuclideanLin A v‖ ≤ (∑ i, ∑ j, |A i j|) * ‖v‖ := by
  have hrow : ∀ i, |(A *ᵥ ofLp v) i| ≤ (∑ j, |A i j|) * ‖v‖ := fun i => by
    rw [mulVec, dotProduct, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := PiLp.norm_apply_le v j
    simpa [Real.norm_eq_abs] using this
  have hnn : ∀ i, 0 ≤ (∑ j, |A i j|) * ‖v‖ := fun i => by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, (toEuclideanLin A v) i ^ 2 ≤ ∑ i, ((∑ j, |A i j|) * ‖v‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2
    _ ≤ (∑ i, (∑ j, |A i j|) * ‖v‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hnn i
    _ = ((∑ i, ∑ j, |A i j|) * ‖v‖) ^ 2 := by rw [Finset.sum_mul]

/-- **The square root is closer to the identity than its square**: if `T` is positive
semidefinite and `T² = M`, then `‖(T − I) v‖ ≤ ‖(M − I) v‖` for every `v`. Indeed
`(T + I)(T − I) = M − I` and `‖(T + I) w‖ ≥ ‖w‖` since `⟨T w, w⟩ ≥ 0`. -/
theorem norm_toEuclideanLin_sub_le_of_mul_self {T M : Matrix (Fin p) (Fin p) ℝ}
    (hT : T.PosSemidef) (hTM : T * T = M) (v : EuclideanSpace ℝ (Fin p)) :
    ‖toEuclideanLin T v - v‖ ≤ ‖toEuclideanLin M v - v‖ := by
  set w := toEuclideanLin T v - v with hw
  have hTw : 0 ≤ ⟪toEuclideanLin T w, w⟫ := by
    rw [inner_toEuclideanLin_self]
    have := hT.re_dotProduct_nonneg (ofLp w)
    simpa using this
  have hkey : toEuclideanLin T w + w = toEuclideanLin M v - v := by
    have e : toEuclideanLin M v = toEuclideanLin T (toEuclideanLin T v) := by
      simp only [toEuclideanLin_apply_eq_toLp, ← hTM, mulVec_mulVec]
    rw [hw, map_sub, e]
    abel
  have h1 : ‖w‖ ^ 2 ≤ ⟪toEuclideanLin T w + w, w⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  have h2 : ⟪toEuclideanLin T w + w, w⟫ ≤ ‖toEuclideanLin T w + w‖ * ‖w‖ :=
    real_inner_le_norm _ _
  rw [hkey] at h1 h2
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- The entrywise distance `∑ᵢⱼ |Mᵢⱼ − δᵢⱼ|` of a `p × p` matrix from the identity. -/
noncomputable def entryDistOne (M : Matrix (Fin p) (Fin p) ℝ) : ℝ := ∑ i, ∑ j, |(M - 1) i j|

theorem entryDistOne_nonneg (M : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ entryDistOne M := by
  unfold entryDistOne; positivity

/-- If `T` is positive semidefinite with `T² = M` and `T y = u`, then
`‖u − y‖ ≤ K ‖y‖` for the entrywise distance `K` of `M` from the identity. -/
theorem norm_sub_le_of_toEuclideanLin_eq {T M : Matrix (Fin p) (Fin p) ℝ} (hT : T.PosSemidef)
    (hTM : T * T = M) {y u : EuclideanSpace ℝ (Fin p)} (h : toEuclideanLin T y = u) :
    ‖u - y‖ ≤ entryDistOne M * ‖y‖ := by
  rw [← h]
  refine (norm_toEuclideanLin_sub_le_of_mul_self hT hTM y).trans ?_
  have e : toEuclideanLin M y - y = toEuclideanLin (M - 1) y := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_apply_eq_toLp 1, one_mulVec]
  rw [e]
  exact norm_toEuclideanLin_le _ _

/-- The reverse bound: under the hypotheses of `norm_sub_le_of_toEuclideanLin_eq`,
`(1 − K) ‖y − u‖ ≤ K ‖u‖`. -/
theorem mul_norm_sub_le_of_toEuclideanLin_eq {T M : Matrix (Fin p) (Fin p) ℝ}
    (hT : T.PosSemidef) (hTM : T * T = M) {y u : EuclideanSpace ℝ (Fin p)}
    (h : toEuclideanLin T y = u) :
    (1 - entryDistOne M) * ‖y - u‖ ≤ entryDistOne M * ‖u‖ := by
  have h1 := norm_sub_le_of_toEuclideanLin_eq hT hTM h
  have h2 : ‖y‖ ≤ ‖u‖ + ‖y - u‖ := by
    calc ‖y‖ = ‖u + (y - u)‖ := by rw [add_sub_cancel]
      _ ≤ ‖u‖ + ‖y - u‖ := norm_add_le _ _
  rw [norm_sub_rev] at h1
  have hK := entryDistOne_nonneg M
  nlinarith

/-- A positive semidefinite square root `T` of a matrix `M` within entrywise distance `< 1` of
the identity is invertible. -/
theorem det_ne_zero_of_entryDistOne_lt_one {T M : Matrix (Fin p) (Fin p) ℝ}
    (hT : T.PosSemidef) (hTM : T * T = M) (hK : entryDistOne M < 1) : T.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hTv⟩ := (exists_mulVec_eq_zero_iff (M := T)).2 h0
  have hzero : toEuclideanLin T (toLp 2 v) = 0 := by
    rw [toEuclideanLin_apply_eq_toLp, ofLp_toLp, hTv]
    rfl
  have h1 := norm_sub_le_of_toEuclideanLin_eq hT hTM hzero
  rw [zero_sub, norm_neg] at h1
  have hpos : 0 < ‖(toLp 2 v : EuclideanSpace ℝ (Fin p))‖ := by
    rw [norm_pos_iff]
    intro h
    exact hv (by simpa using congrArg ofLp h)
  nlinarith

end Bounds

/-! ### The coordinates `(ZᵗZ)^{−1/2} Zᵗ x` -/

section Coordinates

variable {p : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The vector `Zᵗ x = (⟨z_i, x⟩)_{i ≤ p}` for the columns `z = (z₁, …, z_p)` of `Z`. -/
noncomputable def innerVec (z : Fin p → F) (x : F) : EuclideanSpace ℝ (Fin p) :=
  toLp 2 fun i => ⟪z i, x⟫

/-- The matrix `(ZᵗZ)^{−1/2}`: the inverse of the positive semidefinite square root of the Gram
matrix `ZᵗZ = (⟨z_i, z_j⟩)_{i,j}` (with Mathlib's convention `A⁻¹ = 0` for singular `A`). -/
noncomputable def gramInvSqrt (z : Fin p → F) : Matrix (Fin p) (Fin p) ℝ :=
  (CFC.sqrt (gram ℝ z))⁻¹

/-- The coordinates `(ZᵗZ)^{−1/2} Zᵗ x` of the orthogonal projection of `x` onto the column
space of `Z`, relative to the orthonormal basis given by the columns of `Z (ZᵗZ)^{−1/2}`. -/
noncomputable def projCoordVec (z : Fin p → F) (x : F) : EuclideanSpace ℝ (Fin p) :=
  toEuclideanLin (gramInvSqrt z) (innerVec z x)

/-- **The columns of `Z (ZᵗZ)^{−1/2}` are orthonormal** when `ZᵗZ` is invertible (Example 1.13.5,
p. 80: "the matrix `Zₙ(ZₙᵗZₙ)^{−1/2}` has the same column space, but has `p` orthonormal
columns"): `(ZᵗZ)^{−1/2} (ZᵗZ) (ZᵗZ)^{−1/2} = I_p`. -/
theorem gramInvSqrt_mul_gram_mul_gramInvSqrt (z : Fin p → F) (h : (gram ℝ z).det ≠ 0) :
    gramInvSqrt z * gram ℝ z * gramInvSqrt z = 1 := by
  set S := CFC.sqrt (gram ℝ z)
  have hSS : S * S = gram ℝ z := CFC.sqrt_mul_sqrt_self _ (posSemidef_gram ℝ z).nonneg
  have hdet : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply h
    rw [← hSS, det_mul, h0, zero_mul]
  change S⁻¹ * gram ℝ z * S⁻¹ = 1
  calc S⁻¹ * gram ℝ z * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSS]
    _ = 1 := by rw [← mul_assoc, nonsing_inv_mul _ hdet, one_mul, mul_nonsing_inv _ hdet]

/-- **The coordinates are a small perturbation of `d^{−1/2} Zᵗ x`**: for `d > 0`, if the
entrywise distance `K` of `d⁻¹ ZᵗZ` from the identity is `< 1`, then for
`Y = (ZᵗZ)^{−1/2} Zᵗ x` and `U = d^{−1/2} Zᵗ x`, `‖U − Y‖ ≤ K ‖Y‖` and
`(1 − K) ‖Y − U‖ ≤ K ‖U‖`. -/
theorem norm_projCoordVec_sub_le {d : ℝ} (hd : 0 < d) (z : Fin p → F)
    (hK : entryDistOne (d⁻¹ • gram ℝ z) < 1) (x : F) :
    ‖(√d)⁻¹ • innerVec z x - projCoordVec z x‖ ≤
        entryDistOne (d⁻¹ • gram ℝ z) * ‖projCoordVec z x‖ ∧
      (1 - entryDistOne (d⁻¹ • gram ℝ z)) * ‖projCoordVec z x - (√d)⁻¹ • innerVec z x‖ ≤
        entryDistOne (d⁻¹ • gram ℝ z) * ‖(√d)⁻¹ • innerVec z x‖ := by
  set S := CFC.sqrt (gram ℝ z)
  set T : Matrix (Fin p) (Fin p) ℝ := (√d)⁻¹ • S
  have hS : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hT : T.PosSemidef := hS.smul (inv_nonneg.2 (Real.sqrt_nonneg d))
  have hSS : S * S = gram ℝ z := CFC.sqrt_mul_sqrt_self _ (posSemidef_gram ℝ z).nonneg
  have hTT : T * T = d⁻¹ • gram ℝ z := by
    simp only [T, smul_mul_smul_comm, hSS, ← mul_inv, Real.mul_self_sqrt hd.le]
  have hdetT := det_ne_zero_of_entryDistOne_lt_one hT hTT hK
  have hdetS : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    exact hdetT (by simp [T, h0])
  have hTy : toEuclideanLin T (projCoordVec z x) = (√d)⁻¹ • innerVec z x := by
    simp only [projCoordVec, gramInvSqrt, toEuclideanLin_apply_eq_toLp, mulVec_mulVec, T,
      smul_mul_assoc]
    rw [show S * (CFC.sqrt (gram ℝ z))⁻¹ = 1 from mul_nonsing_inv S hdetS, smul_mulVec,
      one_mulVec, toLp_smul, toLp_ofLp]
  exact ⟨norm_sub_le_of_toEuclideanLin_eq hT hTT hTy,
    mul_norm_sub_le_of_toEuclideanLin_eq hT hTT hTy⟩

theorem continuous_gram : Continuous fun z : Fin p → F => gram ℝ z := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [gram, of_apply]
  fun_prop

open scoped Matrix.Norms.L2Operator in
theorem continuous_sqrt_gram : Continuous fun z : Fin p → F => CFC.sqrt (gram ℝ z) :=
  CFC.continuousOn_sqrt.comp_continuous continuous_gram fun z => (posSemidef_gram ℝ z).nonneg

theorem measurable_gramInvSqrt [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] :
    Measurable (gramInvSqrt (p := p) (F := F)) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [gramInvSqrt, inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hc := continuous_sqrt_gram (p := p) (F := F)
  exact (measurable_inv.comp (hc.matrix_det.measurable)).mul
    ((continuous_apply j).comp ((continuous_apply i).comp hc.matrix_adjugate)).measurable

theorem measurable_projCoordVec [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] :
    Measurable fun q : (Fin p → F) × F => projCoordVec q.1 q.2 := by
  have e : (fun q : (Fin p → F) × F => projCoordVec q.1 q.2) =
      fun q => toLp 2 fun i => ∑ j, gramInvSqrt q.1 i j * ⟪q.1 j, q.2⟫ := rfl
  rw [e]
  refine (MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_gramInvSqrt.comp measurable_fst).eval_matrix.mul (by fun_prop)

end Coordinates

/-! ### The law of large numbers for the Gram matrix, entrywise distance form -/

section LLN

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

theorem smul_gram_sub_one_apply {p : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (d : ℝ) (z : Fin p → F) (i j : Fin p) :
    (d⁻¹ • gram ℝ z - 1) i j = ⟪z i, z j⟫ / d - if i = j then 1 else 0 := by
  rw [Matrix.sub_apply, Matrix.one_apply]
  simp [gram, div_eq_inv_mul, real_inner_comm]

/-- **`dₙ⁻¹ Zₙᵗ Zₙ → I_p` in probability**, in the entrywise distance: for independent standard
Gaussian columns `z₁, …, z_p` in `Eₙ` with `dₙ = dim Eₙ → ∞`, the entrywise distance of
`dₙ⁻¹ ZₙᵗZₙ` from `I_p` tends to zero in probability. -/
theorem tendsto_measure_entryDistOne_gram {p : ℕ}
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (Measure.pi fun _ : Fin p => stdGaussian (E n))
      {z | c < entryDistOne ((Module.finrank ℝ (E n) : ℝ)⁻¹ • gram ℝ z)}) atTop (𝓝 0) := by
  set ε : ℝ := c / ((p : ℝ) * p + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hlim : Tendsto (fun n => ∑ i : Fin p, ∑ j : Fin p,
      (Measure.pi fun _ : Fin p => stdGaussian (E n))
        {z | ε < |⟪z i, z j⟫ / Module.finrank ℝ (E n) - if i = j then 1 else 0|}) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin p)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin p)) fun j _ =>
        tendsto_measure_gram_stdGaussian (E := E) hd i j hε0
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    fun n => ?_
  refine (measure_mono fun z hz => ?_).trans (measure_biUnion_finset_le Finset.univ _ |>.trans
    (Finset.sum_le_sum fun i _ => measure_biUnion_finset_le Finset.univ _))
  simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left] at hz ⊢
  by_contra hno
  push Not at hno
  have hsum : entryDistOne ((Module.finrank ℝ (E n) : ℝ)⁻¹ • gram ℝ z) ≤ (p : ℝ) * p * ε := by
    unfold entryDistOne
    calc ∑ i, ∑ j, |((Module.finrank ℝ (E n) : ℝ)⁻¹ • gram ℝ z - 1) i j|
        ≤ ∑ _i : Fin p, ∑ _j : Fin p, ε := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [smul_gram_sub_one_apply]
          exact hno i j
      _ = (p : ℝ) * p * ε := by simp [Finset.sum_const]; ring
  have : (p : ℝ) * p * ε < c := by
    rw [hε, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end LLN

end EmpiricalProcess
