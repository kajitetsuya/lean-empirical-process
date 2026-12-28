/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.SequentialDonsker
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# Tests for a structural break

A sample path `z(s, f)` of the sequential empirical process at time `s` is compared with its value at the end of the
sample. The process `(s, f) ↦ n^(-1/2) (∑ i < ⌊n s⌋, f (X i) - (⌊n s⌋ / n) ∑ i < n, f (X i))` does not use the unknown
mean of `f`, and its supremum is the statistic of Kolmogorov, Smirnov, and Kiefer for a change in the distribution.

* `bridgeLInf`, `cusumLInf`: the maps `z ↦ z(s, t) - s z(1, t)` and `z ↦ z(s, t) - (⌊N s⌋ / N) z(1, t)`.
* `weakConv_cusumLInf`: if the sequential process converges weakly, then so does the cumulative sum process.
* `map_coordVec_map_bridgeLInf`: the finite-dimensional distributions of the limit are normal, with the covariances
  `min s t - s t` times those of the class.
* `exists_weakConv_cusumLInf_seqEmpProcLInfOf`: Donsker classes of strictly stationary strongly mixing sequences.
* `EmpiricalProcess.WeakConv.norm`: the supremum statistic converges weakly to the supremum of the limit.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess LongRunVariance StrongMixing
open scoped ENNReal Matrix

namespace DependentEmpiricalProcess

section Maps

variable {T : Type*}

/-- The process `z(s, t) - c(s) z(1, t)`, for weights `c(s)` in `[0, 1]`. -/
noncomputable def subWeightedLInf (c : Icc (0 : ℝ) 1 → ℝ) (hc : ∀ s, |c s| ≤ 1) (z : LInf (Icc (0 : ℝ) 1 × T)) :
    LInf (Icc (0 : ℝ) 1 × T) :=
  ⟨fun p => z p - c p.1 * z (1, p.2), memℓp_infty_iff.2 ⟨2 * ‖z‖, by
    rintro _ ⟨p, rfl⟩
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero z p
    have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero z (1, p.2)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs (c _)]
    nlinarith [hc p.1, norm_nonneg (z (1, p.2)), abs_nonneg (c p.1)]⟩⟩

theorem subWeightedLInf_apply (c : Icc (0 : ℝ) 1 → ℝ) (hc : ∀ s, |c s| ≤ 1) (z : LInf (Icc (0 : ℝ) 1 × T))
    (p : Icc (0 : ℝ) 1 × T) : subWeightedLInf c hc z p = z p - c p.1 * z (1, p.2) := rfl

/-- The map `z ↦ z(s, t) - s z(1, t)`, which takes a Brownian motion to a Brownian bridge. -/
noncomputable def bridgeLInf : LInf (Icc (0 : ℝ) 1 × T) → LInf (Icc (0 : ℝ) 1 × T) :=
  subWeightedLInf (fun s => s) fun s => abs_le.2 ⟨by linarith [s.2.1], s.2.2⟩

@[simp]
theorem bridgeLInf_apply (z : LInf (Icc (0 : ℝ) 1 × T)) (p : Icc (0 : ℝ) 1 × T) :
    bridgeLInf z p = z p - p.1 * z (1, p.2) := rfl

theorem abs_floor_div_le_one (N : ℕ) (s : Icc (0 : ℝ) 1) : |(⌊(N : ℝ) * s⌋₊ : ℝ) / N| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by exact_mod_cast natFloor_mul_le_self s.2.2) (Nat.cast_nonneg _)

/-- The map `z ↦ z(s, t) - (⌊N s⌋ / N) z(1, t)`, which takes partial sums to centered partial sums. -/
noncomputable def cusumLInf (N : ℕ) : LInf (Icc (0 : ℝ) 1 × T) → LInf (Icc (0 : ℝ) 1 × T) :=
  subWeightedLInf (fun s => (⌊(N : ℝ) * s⌋₊ : ℝ) / N) (abs_floor_div_le_one N)

@[simp]
theorem cusumLInf_apply (N : ℕ) (z : LInf (Icc (0 : ℝ) 1 × T)) (p : Icc (0 : ℝ) 1 × T) :
    cusumLInf N z p = z p - (⌊(N : ℝ) * p.1⌋₊ : ℝ) / N * z (1, p.2) := rfl

theorem lipschitzWith_bridgeLInf : LipschitzWith 2 (bridgeLInf (T := T)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun p => ?_
  have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) p
  have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) (1, p.2)
  have h3 : (bridgeLInf z - bridgeLInf w) p = (z - w) p - p.1 * (z - w) (1, p.2) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, bridgeLInf_apply]; ring
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_eq_abs (p.1 : ℝ), abs_of_nonneg p.1.2.1, NNReal.coe_ofNat]
  nlinarith [p.1.2.2, p.1.2.1, norm_nonneg ((z - w) (1, p.2))]

theorem dist_bridgeLInf_cusumLInf_le (N : ℕ) (z : LInf (Icc (0 : ℝ) 1 × T)) (hN : 0 < N) :
    dist (bridgeLInf z) (cusumLInf N z) ≤ (N : ℝ)⁻¹ * ‖z‖ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun p => ?_
  have h3 : (bridgeLInf z - cusumLInf N z) p = ((⌊(N : ℝ) * p.1⌋₊ : ℝ) / N - p.1) * z (1, p.2) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, bridgeLInf_apply, cusumLInf_apply]; ring
  rw [h3, norm_mul]
  refine mul_le_mul ?_ (lp.norm_apply_le_norm ENNReal.top_ne_zero z _) (norm_nonneg _) (by positivity)
  have h4 := Nat.floor_le (mul_nonneg hN'.le p.1.2.1)
  have h5 := Nat.lt_floor_add_one ((N : ℝ) * p.1)
  rw [Real.norm_eq_abs, inv_eq_one_div, show (⌊(N : ℝ) * p.1⌋₊ : ℝ) / N - p.1 = (⌊(N : ℝ) * p.1⌋₊ - N * p.1) / N by field_simp,
    abs_div, abs_of_pos hN']
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The cumulative sum process does not depend on the centering. -/
theorem cusumLInf_seqEmpProcLInfOf_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ} (hn : 0 < n) (x : ℕ → 𝒳) (p : Icc (0 : ℝ) 1 × 𝓕) :
    cusumLInf n (seqEmpProcLInfOf P hB n x) p = (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range ⌊(n : ℝ) * p.1⌋₊, p.2.1 (x i) -
      (⌊(n : ℝ) * p.1⌋₊ : ℝ) / n * ∑ i ∈ Finset.range n, p.2.1 (x i)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ⌊(n : ℝ) * ((1 : Icc (0 : ℝ) 1) : ℝ)⌋₊ = n := by simp
  rw [cusumLInf_apply, seqEmpProcLInfOf_apply, seqEmpProcLInfOf_apply, seqEmpProc, seqEmpProc, h1, centeredPartialSum,
    centeredPartialSum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

end Maps

section Limit

variable {ι T : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **The cumulative sum process.** If the sequential processes converge weakly, then so do the cumulative sum
processes, and the limit is the image of the limit under `z ↦ z(s, t) - s z(1, t)`. -/
theorem weakConv_cusumLInf {Z : ∀ n, Ω n → LInf (Icc (0 : ℝ) 1 × T)} {ν : Measure (LInf (Icc (0 : ℝ) 1 × T))}
    [IsProbabilityMeasure ν] (hw : WeakConv μ Z l ν) {N : ι → ℕ} (hN : Tendsto N l atTop) :
    WeakConv μ (fun n ω => cusumLInf (N n) (Z n ω)) l (ν.map bridgeLInf) := by
  have hc := (lipschitzWith_bridgeLInf (T := T)).continuous
  have : IsProbabilityMeasure (ν.map bridgeLInf) :=
    (Measure.isProbabilityMeasure_map_iff (μ := ν) hc.measurable.aemeasurable).2 inferInstance
  refine (hw.map hc).of_distTendstoOuterProb fun ε hε => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ν {w | (R : ℝ) + 1 ≤ ‖w‖} < η := by
    have hanti : Antitone fun R : ℕ => {w : LInf (Icc (0 : ℝ) 1 × T) | (R : ℝ) + 1 ≤ ‖w‖} := fun a b hab w hw => by
      have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
      have h2 : (b : ℝ) + 1 ≤ ‖w‖ := hw
      exact (by linarith : (a : ℝ) + 1 ≤ ‖w‖)
    have hempty : ⋂ R : ℕ, {w : LInf (Icc (0 : ℝ) 1 × T) | (R : ℝ) + 1 ≤ ‖w‖} = ∅ :=
      eq_empty_of_forall_notMem fun w hw => by
        obtain ⟨R, hR⟩ := exists_nat_gt ‖w‖
        have h2 : (R : ℝ) + 1 ≤ ‖w‖ := mem_iInter.1 hw R
        linarith
    have hlim := tendsto_measure_iInter_atTop (μ := ν)
      (fun R => (measurableSet_le measurable_const measurable_norm).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at hlim
    exact (hlim.eventually (gt_mem_nhds hη)).exists
  have hF : IsClosed {w : LInf (Icc (0 : ℝ) 1 × T) | (R : ℝ) + 1 ≤ ‖w‖} := isClosed_le continuous_const continuous_norm
  have h1 := eventually_lt_of_limsup_lt ((hw.limsup_measure_le_of_isClosed hF).trans_lt hR)
  have h2 : Tendsto (fun n => ((N n : ℝ))⁻¹ * (R + 1)) l (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hN).mul_const ((R : ℝ) + 1)
  filter_upwards [h1, h2.eventually (gt_mem_nhds hε), hN.eventually_gt_atTop 0] with n h3 h4 h5
  refine (measure_mono fun ω hω => ?_).trans h3.le
  by_contra h
  have h6 : ‖Z n ω‖ < R + 1 := not_le.1 h
  have h7 := dist_bridgeLInf_cusumLInf_le (N n) (Z n ω) h5
  have h8 : ((N n : ℝ))⁻¹ * ‖Z n ω‖ ≤ ((N n : ℝ))⁻¹ * (R + 1) := by gcongr
  have h9 : ε < dist (bridgeLInf (Z n ω)) (cusumLInf (N n) (Z n ω)) := hω
  linarith

/-- A linear image of a centered normal vector. -/
theorem map_mulVec_multivariateGaussian {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    {C : Matrix κ' κ' ℝ} (hC : C.PosSemidef) (A : Matrix κ κ' ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ κ') C).map
        (fun v => (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ)) = multivariateGaussian 0 (A * C * Aᵀ) := by
  have hC' : (A * C * Aᵀ).PosSemidef := by
    have := hC.mul_mul_conjTranspose_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hm : Continuous fun v : EuclideanSpace ℝ κ' => (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hC', charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have hin : ∀ v : EuclideanSpace ℝ κ', inner ℝ (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ κ) t =
      inner ℝ v (WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp) : EuclideanSpace ℝ κ') := fun v => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  simp_rw [hin]
  rw [← charFun_apply, charFun_multivariateGaussian hC]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec t.ofLp A]

/-- **The covariances of the bridge.** If the finite-dimensional distributions of `ν` are centered normal with the
covariances `min s t K(f, g)`, those of its image under `z ↦ z(s, f) - s z(1, f)` are centered normal with the
covariances `(min s t - s t) K(f, g)`. -/
theorem map_coordVec_map_bridgeLInf {ν : Measure (LInf (Icc (0 : ℝ) 1 × T))} {K : T → T → ℝ}
    (hC : ∀ k (φ : Fin k → Icc (0 : ℝ) 1 × T),
      (Matrix.of fun i j => min ((φ i).1 : ℝ) (φ j).1 * K (φ i).2 (φ j).2).PosSemidef)
    (hν : ∀ k (φ : Fin k → Icc (0 : ℝ) 1 × T), ν.map (coordVec φ) =
      multivariateGaussian 0 (Matrix.of fun i j => min ((φ i).1 : ℝ) (φ j).1 * K (φ i).2 (φ j).2))
    (k : ℕ) (φ : Fin k → Icc (0 : ℝ) 1 × T) : (ν.map bridgeLInf).map (coordVec φ) = multivariateGaussian 0
      (Matrix.of fun i j => (min ((φ i).1 : ℝ) (φ j).1 - (φ i).1 * (φ j).1) * K (φ i).2 (φ j).2) := by
  set ψ : Fin (k + k) → Icc (0 : ℝ) 1 × T := Fin.append φ fun j => (1, (φ j).2) with hψ
  set A : Matrix (Fin k) (Fin (k + k)) ℝ :=
    Matrix.of fun i => Fin.append (Pi.single i 1) (Pi.single i (-((φ i).1 : ℝ))) with hA
  have h1 : (coordVec φ ∘ bridgeLInf : LInf (Icc (0 : ℝ) 1 × T) → _) =
      (fun v => (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin k))) ∘ coordVec ψ := by
    funext z
    refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
    simp only [Matrix.mulVec, dotProduct, coordVec, hA, hψ, Matrix.of_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Pi.single_apply, ite_mul, zero_mul, one_mul, bridgeLInf_apply]
    simp [sub_eq_add_neg]
  have hm : Continuous fun v : EuclideanSpace ℝ (Fin (k + k)) => (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin k)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
  rw [Measure.map_map (continuous_coordVec φ).measurable lipschitzWith_bridgeLInf.continuous.measurable, h1,
    ← Measure.map_map hm.measurable (continuous_coordVec ψ).measurable, hν, map_mulVec_multivariateGaussian (hC _ ψ)]
  congr 1
  ext i j
  have hi := (φ i).1.2
  have hj := (φ j).1.2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hA, hψ, Matrix.of_apply, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Pi.single_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Set.Icc.coe_one, min_self, min_eq_left hi.2, min_eq_right hj.2]
  ring

/-- **Statistics of the form of a supremum.** The norm of a weakly convergent process converges weakly to the norm of the
limit. -/
theorem _root_.EmpiricalProcess.WeakConv.norm {Z : ∀ n, Ω n → LInf T} {ν : Measure (LInf T)} (hw : WeakConv μ Z l ν) :
    WeakConv μ (fun n ω => ‖Z n ω‖) l (ν.map fun z => ‖z‖) := hw.map continuous_norm

/-- The image of a tight law under a continuous map is tight. -/
theorem exists_isCompact_map {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace E']
    [T2Space E'] [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E} {g : E → E'} (hg : Continuous g)
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set E', IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν.map g K := by
  obtain ⟨K, hK, h⟩ := hν ε hε
  refine ⟨g '' K, hK.image hg, h.trans ?_⟩
  rw [Measure.map_apply hg.measurable (hK.image hg).measurableSet]
  exact measure_mono (subset_preimage_image _ _)

end Limit

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}

/-- **Structural break tests.** Under the conditions of `exists_weakConv_seqEmpProcLInfOf`, the process
`(s, f) ↦ n^(-1/2) (∑ i < ⌊n s⌋, f (X i) - (⌊n s⌋ / n) ∑ i < n, f (X i))` converges weakly in `ℓ^∞([0, 1] × 𝓕)` to a tight
limit with centered normal finite-dimensional distributions, with the covariances `min s t - s t` times the long-run
covariances. By `cusumLInf_seqEmpProcLInfOf_apply`, this process is the one written with `cusumLInf`. -/
theorem exists_weakConv_cusumLInf_seqEmpProcLInfOf [Nonempty 𝓕] (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (h𝓕 : IsPointwiseMeasurable 𝓕) (hF : Measurable F)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFb : betaNormSq (μ.map (X 0)) b F ≠ ∞)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν) :
    ∃ ν' : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν' ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν' K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => cusumLInf n (seqEmpProcLInfOf (μ.map (X 0)) hB n fun i => X i ω)) atTop ν' ∧
      ∀ k (φ : Fin k → Icc (0 : ℝ) 1 × 𝓕), ν'.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        (min ((φ i).1 : ℝ) (φ j).1 - (φ i).1 * (φ j).1) *
          longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i).2 (φ j).2) := by
  obtain ⟨ν', hν'p, hν', hw', hm⟩ := exists_weakConv_seqEmpProcLInfOf hX hst hb h𝓕 hF hfF hFb hB hν hw
  have hc := (lipschitzWith_bridgeLInf (T := 𝓕)).continuous
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF _ (Classical.arbitrary 𝓕).2 x)
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hE : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F := isUniformEnvelope_of_betaNormSq_ne_top hF hF0 hFb
  refine ⟨ν'.map bridgeLInf, (Measure.isProbabilityMeasure_map_iff (μ := ν') hc.measurable.aemeasurable).2 inferInstance,
    exists_isCompact_map hc hν', weakConv_cusumLInf hw' tendsto_id, map_coordVec_map_bridgeLInf (fun k φ => ?_) hm⟩
  exact posSemidef_min_mul_longRunCovariance (l := atTop) (N := fun n : ℕ => n) (μ := fun _ => μ) (𝒢 := fun _ => 𝒢)
    (ℱ := fun _ => ℱ) (X := fun _ => X) (h := fun j => ((φ j).2 : 𝒳 → ℝ))
    (Γ := fun r => Matrix.of fun i j => lagCovariance μ X (fun f : 𝓕 => (f : 𝒳 → ℝ)) r (φ i).2 (φ j).2)
    tendsto_id (fun _ => hX) (fun _ => hst.isPairwiseStationary hX.measurable) hb hE (fun j => h𝓕.1 _ (φ j).2.2)
    (fun j => hfF _ (φ j).2.2) (fun r i j => tendsto_const_nhds) fun j => (φ j).1.2

end DependentEmpiricalProcess
