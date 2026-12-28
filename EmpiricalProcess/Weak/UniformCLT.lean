/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.LindebergFeller
import EmpiricalProcess.Bootstrap.BL
import Mathlib.Analysis.Matrix.Order

/-!
# The central limit theorem uniformly in the underlying distribution

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Appendix A.5, Proposition A.5.2 (p. 627), in the form used in the proof of Theorem 2.8.2
(§2.8.2, p. 261): a multivariate central limit theorem that holds uniformly over a family of
underlying laws, measured in the bounded Lipschitz distance `dBL`.

## Main results

* `tendsto_multivariateGaussian_zero`: `N(0, Sₙ) → N(0, S₀)` weakly when `Sₙ → S₀` (positive
  semidefinite), by Lévy's continuity theorem.
* `eventually_dBL_sum_multivariateGaussian_le_of_lindeberg`: the **uniform Lindeberg–Feller
  theorem**. For triangular arrays indexed by `a` (along a countably generated filter) and by
  `i ∈ ι` (the underlying laws), with independent centered rows, covariance sums converging to
  `S_i` uniformly in `i`, `sup_i ‖S_i‖ < ∞` and the Lindeberg condition uniformly in `i`,
  `sup_i d_BL(law(∑_m Y_{a,i,m}), N(0, S_i)) → 0`.
* `eventually_dBL_inv_sqrt_smul_sum_le_of_identDistrib`: **Proposition A.5.2, qualitative
  form**, for i.i.d. rows: if `sup_i E‖Z_i‖² 1{‖Z_i‖ > M} → 0` as `M → ∞`, then
  `sup_i d_BL(law(n^{-1/2} ∑_{k<n} X_{n,i,k}), N(0, E Z_i Z_iᵀ)) → 0` for i.i.d. copies
  `X_{n,i,k}` of the centered vector `Z_i`; `eventually_dBL_inv_sqrt_smul_sum_le_uniform` is the
  case of one i.i.d. sequence per law.

## Method and deviations (the library's own)

The book states Proposition A.5.2 as an explicit bound on the Prohorov distance (through
Strassen's theorem, Yurinskii's coupling as corrected by Dehling, and a comparison of normal
laws), and remarks that it "can easily be converted into a central limit theorem uniformly in
`P`". That quantitative bound is not formalized. The uniform statement is proved instead by
compactness: if uniformity failed, there would be a sequence `(a_m, i_m)` with `a_m` tending
along the filter and distance bounded below; a subsequence has convergent covariance limits
`S_{i_m} → S₀`, and along it the library's Lindeberg–Feller theorem
(`tendstoInDistribution_sum_multivariateGaussian_of_lindeberg`) and the continuity of
`N(0, ·)` give a contradiction. The bounded Lipschitz distance replaces the Prohorov distance
`π`: `d_BL ≤ 3π` for `BL₁ = {|h| ≤ 1, Lip(h) ≤ 1}` (`dBL_le_of_levyProkhorovEDist_lt`), so
convergence in `π` implies convergence in `d_BL`. The uniform integrability hypothesis is the
condition under which the book's bound tends to zero uniformly.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Continuity of the Gaussian law in its covariance matrix -/

section Gaussian

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- `N(0, Sₙ) → N(0, S₀)` weakly when `Sₙ → S₀` (all positive semidefinite). -/
theorem tendsto_multivariateGaussian_zero {S : ℕ → Matrix ι' ι' ℝ} {S₀ : Matrix ι' ι' ℝ}
    (hS : ∀ n, (S n).PosSemidef) (hS₀ : S₀.PosSemidef) (h : Tendsto S atTop (𝓝 S₀)) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι'))
      (fun n => ⟨multivariateGaussian 0 (S n), inferInstance⟩) atTop
      (𝓝 ⟨multivariateGaussian 0 S₀, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk]
  rw [charFun_multivariateGaussian hS₀]
  simp_rw [charFun_multivariateGaussian (hS _)]
  have hq : Tendsto (fun n => t ⬝ᵥ S n *ᵥ t) atTop (𝓝 (t ⬝ᵥ S₀ *ᵥ t)) := by
    have hc : Continuous fun M : Matrix ι' ι' ℝ => t ⬝ᵥ M *ᵥ t := by fun_prop
    exact hc.continuousAt.tendsto.comp h
  refine (Complex.continuous_exp.continuousAt.tendsto).comp ?_
  refine tendsto_const_nhds.sub ?_
  exact ((Complex.continuous_ofReal.continuousAt.tendsto).comp hq).div_const _

end Gaussian

/-! ### The uniform Lindeberg–Feller theorem -/

section Uniform

variable {α ι ι' : Type*} [Fintype ι'] [DecidableEq ι'] {l : Filter α}
  {Ω : α → ι → Type*} [∀ a i, MeasurableSpace (Ω a i)] {μ : ∀ a i, Measure (Ω a i)}
  [∀ a i, IsProbabilityMeasure (μ a i)] {κ : α → ι → Type*} [∀ a i, Fintype (κ a i)]
  {Y : ∀ a i, κ a i → Ω a i → EuclideanSpace ℝ ι'}

private lemma exists_close_of_tendsto_dBL {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : ℕ → Measure E} {L : Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure L]
    (h1 : Tendsto (fun n => dBL (μ n) L) atTop (𝓝 0))
    (h2 : Tendsto (fun n => dBL (ν n) L) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, dBL (μ m) (ν m) ≤ ε := by
  have e1 := (Metric.tendsto_nhds.1 h1) (ε / 2) (by positivity)
  have e2 := (Metric.tendsto_nhds.1 h2) (ε / 2) (by positivity)
  obtain ⟨m, hm1, hm2⟩ := (e1.and e2).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)] at hm1 hm2
  have htri := dBL_triangle (μ m) L (ν m)
  rw [dBL_comm L] at htri
  exact ⟨m, htri.trans ((add_le_add hm1.le hm2.le).trans_eq (add_halves ε))⟩

private lemma exists_close_of_dist_tendsto {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    {P : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, W n → E} (G : ℕ → Measure E) (L : Measure E)
    [∀ n, IsProbabilityMeasure (G n)] [IsProbabilityMeasure L]
    (hm : ∀ n, AEMeasurable (Z n) (P n))
    (hT : TendstoInDistribution Z atTop id P L)
    (hG : Tendsto (β := ProbabilityMeasure E) (fun m => ⟨G m, inferInstance⟩) atTop
      (𝓝 ⟨L, inferInstance⟩)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, dBL ((P m).map (Z m)) (G m) ≤ ε := by
  have h1 := tendsto_dBL_of_tendsto hT.tendsto
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h1
  have h2 := tendsto_dBL_of_tendsto hG
  simp only [ProbabilityMeasure.coe_mk] at h2
  have : ∀ n, IsProbabilityMeasure ((P n).map (Z n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hm n)).2 inferInstance
  exact exists_close_of_tendsto_dBL (μ := fun m => (P m).map (Z m))
    (ν := G) (L := L) h1 h2 hε

private lemma exists_dBL_close_gaussian {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
    {P : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, W n → EuclideanSpace ℝ ι'} {S : ℕ → Matrix ι' ι' ℝ} {S₀ : Matrix ι' ι' ℝ}
    (hm : ∀ n, AEMeasurable (Z n) (P n))
    (hT : TendstoInDistribution Z atTop id P (multivariateGaussian 0 S₀))
    (hSpd : ∀ m, (S m).PosSemidef) (hS₀ : S₀.PosSemidef)
    (hSφ : Tendsto S atTop (𝓝 S₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, dBL ((P m).map (Z m)) (multivariateGaussian 0 (S m)) ≤ ε := by
  exact exists_close_of_dist_tendsto (fun m => multivariateGaussian 0 (S m))
    (multivariateGaussian 0 S₀) hm hT (tendsto_multivariateGaussian_zero hSpd hS₀ hSφ) hε

private lemma subseq_dBL_close
    (hind : ∀ a i, iIndepFun (Y a i) (μ a i))
    (h2 : ∀ a i m, MemLp (Y a i m) 2 (μ a i)) (h0 : ∀ a i m, ∫ ω, Y a i m ω ∂μ a i = 0)
    {S : ι → Matrix ι' ι' ℝ} (hSpd : ∀ i, (S i).PosSemidef)
    (hS : ∀ j k, ∀ η > 0, ∀ᶠ a in l, ∀ i,
      |∑ m, ∫ ω, Y a i m ω j * Y a i m ω k ∂μ a i - S i j k| ≤ η)
    (hL : ∀ ε > 0, ∀ η > 0, ∀ᶠ a in l, ∀ i, ∑ m,
      ∫ ω, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) ‖Y a i m ω‖ ∂μ a i ≤ η)
    (as : ℕ → α) (is : ℕ → ι) (φ : ℕ → ℕ) (hasφ : Tendsto (fun m => as (φ m)) atTop l)
    (S₀ : Matrix ι' ι' ℝ) (hS₀ : S₀.PosSemidef)
    (hSφ : Tendsto (fun n => S (is (φ n))) atTop (𝓝 S₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, dBL ((μ (as i) (is i)).map fun ω => ∑ r, Y (as i) (is i) r ω)
      (multivariateGaussian 0 (S (is i))) ≤ ε := by
  have hm : ∀ a i, AEMeasurable (fun ω => ∑ m, Y a i m ω) (μ a i) := fun a i =>
    Finset.aemeasurable_fun_sum _ fun m _ => (h2 a i m).aestronglyMeasurable.aemeasurable
  -- the subsequence as a triangular array indexed by `ℕ`
  have hT := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (Ω := fun m => Ω (as (φ m)) (is (φ m))) (P := fun m => μ (as (φ m)) (is (φ m)))
    (κ := fun m => κ (as (φ m)) (is (φ m))) (Y := fun m => Y (as (φ m)) (is (φ m)))
    (fun m => hind _ _) (fun m => h2 _ _) (fun m => h0 _ _) (S := S₀) (fun j k => ?_)
    (fun η hη => ?_)
  rotate_left
  · have h1 : Tendsto (fun m => ∑ r, ∫ ω, Y (as (φ m)) (is (φ m)) r ω j *
        Y (as (φ m)) (is (φ m)) r ω k ∂μ (as (φ m)) (is (φ m)) - S (is (φ m)) j k)
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun η hη => ?_
      filter_upwards [hasφ.eventually (hS j k (η / 2) (by positivity))] with m hm
      rw [Real.dist_eq, sub_zero]
      exact (hm _).trans_lt (by linarith)
    have h3 : Tendsto (fun m => S (is (φ m)) j k) atTop (𝓝 (S₀ j k)) :=
      (hSφ.apply_nhds j).apply_nhds k
    simpa using h1.add h3
  · refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [hasφ.eventually (hL η hη (δ / 2) (by positivity))] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun r _ =>
      integral_nonneg fun ω => indicator_nonneg (fun x _ => sq_nonneg x) _)]
    exact (hm _).trans_lt (by linarith)
  obtain ⟨m, hm'⟩ := exists_dBL_close_gaussian
    (fun m => hm (as (φ m)) (is (φ m))) hT (fun m => hSpd (is (φ m))) hS₀ hSφ hε
  exact ⟨φ m, hm'⟩

/-- **The uniform Lindeberg–Feller theorem** (a library generalization of Proposition A.5.2,
p. 627, to triangular arrays in Lindeberg form; Proposition A.5.2 is its i.i.d. case,
`eventually_dBL_inv_sqrt_smul_sum_le_of_identDistrib`). For each `a` (along a countably
generated filter `l`, e.g. `n → ∞`) and each `i ∈ ι` (the underlying laws), let `Y_{a,i,m}`
(`m ∈ κ a i`, a finite type) be independent centered square-integrable random vectors in
`ℝ^ι'`. Let `S_i` be positive
semidefinite matrices with uniformly bounded entries (`hSb`), and assume that, uniformly in `i`,
`∑_m E Y_{a,i,m} Y_{a,i,m}ᵀ − S_i → 0` entrywise (`hS`) and the Lindeberg condition
`∑_m E‖Y_{a,i,m}‖² 1{‖Y_{a,i,m}‖ > ε} → 0` holds for every `ε > 0` (`hL`). Then
`sup_i d_BL(law(∑_m Y_{a,i,m}), N(0, S_i)) → 0` along `l`.

The proof is by compactness of `{S : |S_{jk}| ≤ C}` and the Lindeberg–Feller theorem along a
subsequence, not by an explicit rate. -/
theorem eventually_dBL_sum_multivariateGaussian_le_of_lindeberg [l.IsCountablyGenerated]
    (hind : ∀ a i, iIndepFun (Y a i) (μ a i))
    (h2 : ∀ a i m, MemLp (Y a i m) 2 (μ a i)) (h0 : ∀ a i m, ∫ ω, Y a i m ω ∂μ a i = 0)
    {S : ι → Matrix ι' ι' ℝ} (hSpd : ∀ i, (S i).PosSemidef) {C : ℝ}
    (hSb : ∀ i j k, |S i j k| ≤ C)
    (hS : ∀ j k, ∀ η > 0, ∀ᶠ a in l, ∀ i,
      |∑ m, ∫ ω, Y a i m ω j * Y a i m ω k ∂μ a i - S i j k| ≤ η)
    (hL : ∀ ε > 0, ∀ η > 0, ∀ᶠ a in l, ∀ i, ∑ m,
      ∫ ω, {x : ℝ | ε < x}.indicator (fun x => x ^ 2) ‖Y a i m ω‖ ∂μ a i ≤ η) :
    ∀ ε > 0, ∀ᶠ a in l, ∀ i,
      dBL ((μ a i).map fun ω => ∑ m, Y a i m ω) (multivariateGaussian 0 (S i)) ≤ ε := by
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨as, has, hfr⟩ := exists_seq_forall_of_frequently hcon
  choose is his using hfr
  set K : Set (ι' → ι' → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc (-C) C with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨S₁, -, φ, hφ, hSφ'⟩ := IsCompact.tendsto_subseq (X := ι' → ι' → ℝ) hK
    (x := fun n j k => S (is n) j k) fun n => by
    simp only [hKdef, Set.mem_pi]
    exact fun j _ k _ => abs_le.1 (hSb _ j k)
  set S₀ : Matrix ι' ι' ℝ := Matrix.of S₁
  have hSφ : Tendsto (fun n => S (is (φ n))) atTop (𝓝 S₀) := hSφ'
  have hS₀ : S₀.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hSφ (Eventually.of_forall fun m => hSpd _)
  have hasφ : Tendsto (fun m => as (φ m)) atTop l := has.comp hφ.tendsto_atTop
  obtain ⟨i, hi⟩ := subseq_dBL_close hind h2 h0 hSpd hS hL as is φ hasφ S₀ hS₀ hSφ hε
  exact (his i).not_ge hi

end Uniform

/-! ### The i.i.d. case: Proposition A.5.2 in qualitative form -/

section IID

/-- Scaling the norm-Lindeberg function: `(cy)² 1{cy > ε} = c² y² 1{y > ε/c}` for `c > 0`. -/
theorem indicator_lt_sq_const_mul {c : ℝ} (hc : 0 < c) (ε y : ℝ) :
    {x : ℝ | ε < x}.indicator (fun x => x ^ 2) (c * y) =
      c ^ 2 * {x : ℝ | ε / c < x}.indicator (fun x => x ^ 2) y := by
  have hiff : ε < c * y ↔ ε / c < y := by rw [div_lt_iff₀ hc, mul_comm]
  by_cases h : ε / c < y
  · rw [indicator_of_mem (show c * y ∈ {x : ℝ | ε < x} from hiff.2 h),
      indicator_of_mem (by exact h)]
    ring
  · rw [indicator_of_notMem (show c * y ∉ {x : ℝ | ε < x} from fun h' => h (hiff.1 h')),
      indicator_of_notMem (by exact h), mul_zero]

/-- The tail function `y² 1{y > M}` is antitone in the threshold. -/
theorem indicator_lt_sq_anti {M M' : ℝ} (h : M ≤ M') (y : ℝ) :
    {x : ℝ | M' < x}.indicator (fun x => x ^ 2) y ≤
      {x : ℝ | M < x}.indicator (fun x => x ^ 2) y := by
  by_cases h' : M' < y
  · rw [indicator_of_mem (by exact h'), indicator_of_mem (show y ∈ {x : ℝ | M < x} from
      h.trans_lt h')]
  · rw [indicator_of_notMem (by exact h')]
    exact indicator_nonneg (fun x _ => sq_nonneg x) _

/-- `y² ≤ M² + y² 1{y > M}` for `y ≥ 0`. -/
theorem sq_le_sq_add_indicator_lt {y : ℝ} (hy : 0 ≤ y) (M : ℝ) :
    y ^ 2 ≤ M ^ 2 + {x : ℝ | M < x}.indicator (fun x => x ^ 2) y := by
  by_cases h : M < y
  · rw [indicator_of_mem (by exact h)]; nlinarith [sq_nonneg M]
  · rw [indicator_of_notMem (by exact h), add_zero]
    exact pow_le_pow_left₀ hy (not_lt.1 h) 2

/-- The second-moment matrix `E Z Zᵀ` of a square-integrable random vector is positive
semidefinite. -/
theorem posSemidef_secondMoment {ι' : Type*} [Fintype ι'] {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ ι'} (h2 : MemLp Z 2 ν) :
    (Matrix.of fun j k => ∫ ω, Z ω j * Z ω k ∂ν).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · ext j k
    simp [mul_comm]
  · have h := sum_integral_inner_sq_eq (Ω := fun _ : ℕ => Ω') (P := fun _ => ν)
      (κ := fun _ => Unit) (Y := fun _ _ => Z) (fun _ _ => h2) 0 (WithLp.toLp 2 t)
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    have hnn : 0 ≤ ∫ ω, ⟪Z ω, WithLp.toLp 2 t⟫ ^ 2 ∂ν := integral_nonneg fun ω => sq_nonneg _
    rw [h] at hnn
    convert hnn using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

variable {ι ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {Ω₀ : ι → Type*} [∀ i, MeasurableSpace (Ω₀ i)] {ν : ∀ i, Measure (Ω₀ i)}
  [∀ i, IsProbabilityMeasure (ν i)] {Z : ∀ i, Ω₀ i → EuclideanSpace ℝ ι'}

/-- **Proposition A.5.2 (uniform central limit theorem), qualitative form, for i.i.d. rows**
(van der Vaart and Wellner, 2023, Appendix A.5, p. 627). For each `i ∈ ι` (the book's
`P ∈ 𝒫`) let `Z i` be a centered random vector in `ℝ^ι'` with second-moment matrix
`Σ_i = E Z Zᵀ`, and assume the second moments are uniformly integrable:
`sup_i E‖Z_i‖² 1{‖Z_i‖ > M} → 0` as `M → ∞`. For each `n` and `i`, let `X n i 0, …, X n i (n−1)`
be independent copies of `Z i` on some probability space `(Ω n i, μ n i)`. Then
`n^{-1/2} ∑_{k<n} X n i k ⇝ N(0, Σ_i)` uniformly in `i` in the bounded Lipschitz distance:
for every `ε > 0`, eventually `sup_i d_BL(law(n^{-1/2} ∑_{k<n} X n i k), N(0, Σ_i)) ≤ ε`.

The book states an explicit Prohorov bound in terms of `g(ε) = E‖X‖² 1{‖X‖ ≥ ε}` (via
Yurinskii's coupling) and says it "can easily be converted into a central limit theorem
uniformly in `P`" (p. 626); under the uniform integrability assumed here that bound tends to
zero uniformly, and the result above is the uniform conclusion. The explicit bound is not
formalized; the proof is the compactness argument of
`eventually_dBL_sum_multivariateGaussian_le_of_lindeberg`. The bounded Lipschitz distance
replaces the Prohorov distance `π`: `d_BL ≤ 3π` for `BL₁ = {|h| ≤ 1, Lip(h) ≤ 1}`, so
convergence in `π` implies convergence in `d_BL`. Allowing the probability space to change
with `n` (rows rather than one sequence) is the library's generalization; it covers the coordinate
projections of `(𝒳ⁿ, Pⁿ)` used for the empirical process. -/
theorem eventually_dBL_inv_sqrt_smul_sum_le_of_identDistrib {Ω : ℕ → ι → Type*}
    [∀ n i, MeasurableSpace (Ω n i)] {μ : ∀ n i, Measure (Ω n i)}
    [∀ n i, IsProbabilityMeasure (μ n i)] {X : ∀ n i, Fin n → Ω n i → EuclideanSpace ℝ ι'}
    (hind : ∀ n i, iIndepFun (X n i) (μ n i))
    (hid : ∀ n i k, IdentDistrib (X n i k) (Z i) (μ n i) (ν i))
    (h2 : ∀ i, MemLp (Z i) 2 (ν i)) (h0 : ∀ i, ∫ ω, Z i ω ∂ν i = 0)
    (hUI : ∀ η > 0, ∃ M : ℝ, ∀ i,
      ∫ ω, {x : ℝ | M < x}.indicator (fun x => x ^ 2) ‖Z i ω‖ ∂ν i ≤ η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i,
      dBL ((μ n i).map fun ω => (√(n : ℝ))⁻¹ • ∑ k, X n i k ω)
        (multivariateGaussian 0 (Matrix.of fun j k => ∫ ω, Z i ω j * Z i ω k ∂ν i)) ≤ ε := by
  have hX2 : ∀ n i k, MemLp (X n i k) 2 (μ n i) := fun n i k => (hid n i k).memLp_iff.2 (h2 i)
  set c : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ with hc
  obtain ⟨M₁, hM₁⟩ := hUI 1 one_pos
  have hbound : ∀ i j k, |∫ ω, Z i ω j * Z i ω k ∂ν i| ≤ M₁ ^ 2 + 1 := by
    intro i j k
    have hj := (h2 i).eval_piLp j
    have hk := (h2 i).eval_piLp k
    have hn2 := (h2 i).norm.integrable_sq
    have hind' := integrable_indicator_lt_sq (h2 i).norm M₁
    calc |∫ ω, Z i ω j * Z i ω k ∂ν i| ≤ ∫ ω, |Z i ω j * Z i ω k| ∂ν i :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, ‖Z i ω‖ ^ 2 ∂ν i := by
          refine integral_mono (hj.integrable_mul hk).abs hn2 fun ω => ?_
          have hj' : |Z i ω j| ≤ ‖Z i ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z i ω) j
          have hk' : |Z i ω k| ≤ ‖Z i ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z i ω) k
          show |Z i ω j * Z i ω k| ≤ ‖Z i ω‖ ^ 2
          rw [abs_mul]
          nlinarith [abs_nonneg (Z i ω j), abs_nonneg (Z i ω k)]
      _ ≤ ∫ ω, (M₁ ^ 2 + {x : ℝ | M₁ < x}.indicator (fun x => x ^ 2) ‖Z i ω‖) ∂ν i :=
          integral_mono hn2 ((integrable_const _).add hind') fun ω =>
            sq_le_sq_add_indicator_lt (norm_nonneg _) M₁
      _ ≤ M₁ ^ 2 + 1 := by
          rw [integral_add (integrable_const _) hind']
          simpa using hM₁ i
  have hY2 : ∀ (n : ℕ) i (k : Fin n), MemLp (fun ω => c n • X n i k ω) 2 (μ n i) :=
    fun n i k => (hX2 n i k).const_smul (c n)
  have hY0 : ∀ (n : ℕ) i (k : Fin n), ∫ ω, c n • X n i k ω ∂μ n i = 0 := fun n i k => by
    rw [integral_smul, (hid n i k).integral_eq, h0 i, smul_zero]
  have hYind : ∀ (n : ℕ) i, iIndepFun (fun (k : Fin n) ω => c n • X n i k ω) (μ n i) :=
    fun n i => (hind n i).comp (fun _ x => c n • x) fun _ => measurable_const_smul _
  have hmain := eventually_dBL_sum_multivariateGaussian_le_of_lindeberg (l := atTop)
    (Ω := Ω) (μ := μ) (κ := fun n (_ : ι) => Fin n)
    (Y := fun n i k ω => c n • X n i k ω)
    (S := fun i => Matrix.of fun j k => ∫ ω, Z i ω j * Z i ω k ∂ν i)
    hYind hY2 hY0 (fun i => posSemidef_secondMoment (h2 i)) (C := M₁ ^ 2 + 1)
    (fun i j k => hbound i j k) ?_ ?_
  · intro ε hε
    filter_upwards [hmain ε hε] with n hn i
    convert hn i using 3
    funext ω
    rw [Finset.smul_sum]
  · intro j k η hη
    filter_upwards [eventually_ge_atTop 1] with n hn i
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hterm : ∀ r : Fin n, ∫ ω, (c n • X n i r ω) j * (c n • X n i r ω) k ∂μ n i =
        c n ^ 2 * ∫ ω, Z i ω j * Z i ω k ∂ν i := fun r => by
      have h := ((hid n i r).comp (show Measurable fun x : EuclideanSpace ℝ ι' => x j * x k by
        fun_prop)).integral_eq
      simp only [Function.comp_def] at h
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← h, ← integral_const_mul]
      congr 1; funext ω; ring
    simp only [Matrix.of_apply]
    rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hc, inv_pow, Real.sq_sqrt hn'.le,
      mul_inv_cancel₀ hn'.ne', one_mul, sub_self, abs_zero]
    exact hη.le
  · intro ε hε η hη
    obtain ⟨M, hM⟩ := hUI η hη
    have hs : Tendsto (fun n : ℕ => ε * √(n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
    filter_upwards [eventually_ge_atTop 1, hs.eventually (eventually_ge_atTop M)] with n hn hnM i
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcpos : 0 < c n := inv_pos.2 (Real.sqrt_pos.2 hn')
    have hterm : ∀ r : Fin n, ∫ ω, {x : ℝ | ε < x}.indicator (fun x => x ^ 2)
        ‖c n • X n i r ω‖ ∂μ n i = c n ^ 2 * ∫ ω, {x : ℝ | ε * √(n : ℝ) < x}.indicator
          (fun x => x ^ 2) ‖Z i ω‖ ∂ν i := fun r => by
      have h := ((hid n i r).comp ((measurable_indicator_lt_sq (ε * √(n : ℝ))).comp
        measurable_norm)).integral_eq
      simp only [Function.comp_def] at h
      rw [← h, ← integral_const_mul]
      congr 1; funext ω
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, indicator_lt_sq_const_mul hcpos,
        hc, div_inv_eq_mul]
    rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hc, inv_pow, Real.sq_sqrt hn'.le,
      mul_inv_cancel₀ hn'.ne', one_mul]
    exact le_trans (integral_mono (integrable_indicator_lt_sq (h2 i).norm _)
      (integrable_indicator_lt_sq (h2 i).norm _) fun ω => indicator_lt_sq_anti hnM _) (hM i)

/-- **Proposition A.5.2, qualitative form, for one i.i.d. sequence per law** (p. 627): for each
`i`, let `X i 0, X i 1, …` be i.i.d. centered random vectors in `ℝ^ι'` on `(Ω i, μ i)` with
`sup_i E‖X i 0‖² 1{‖X i 0‖ > M} → 0` as `M → ∞`. Then
`sup_i d_BL(law(n^{-1/2} ∑_{k<n} X i k), N(0, E X_{i0} X_{i0}ᵀ)) → 0`. This is the case
`Ω n i = Ω i`, `Z i = X i 0` of `eventually_dBL_inv_sqrt_smul_sum_le_of_identDistrib`. -/
theorem eventually_dBL_inv_sqrt_smul_sum_le_uniform {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, ℕ → Ω i → EuclideanSpace ℝ ι'} (hind : ∀ i, iIndepFun (X i) (μ i))
    (hid : ∀ i k, IdentDistrib (X i k) (X i 0) (μ i) (μ i)) (h2 : ∀ i, MemLp (X i 0) 2 (μ i))
    (h0 : ∀ i, ∫ ω, X i 0 ω ∂μ i = 0)
    (hUI : ∀ η > 0, ∃ M : ℝ, ∀ i,
      ∫ ω, {x : ℝ | M < x}.indicator (fun x => x ^ 2) ‖X i 0 ω‖ ∂μ i ≤ η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i,
      dBL ((μ i).map fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X i k ω)
        (multivariateGaussian 0 (Matrix.of fun j k => ∫ ω, X i 0 ω j * X i 0 ω k ∂μ i)) ≤
        ε := by
  intro ε hε
  have h := eventually_dBL_inv_sqrt_smul_sum_le_of_identDistrib (Ω := fun _ i => Ω i)
    (μ := fun _ i => μ i) (X := fun n i (k : Fin n) => X i k) (Z := fun i => X i 0)
    (fun n i => (hind i).precomp Fin.val_injective) (fun n i k => hid i k) h2 h0 hUI ε hε
  filter_upwards [h] with n hn i
  convert hn i using 3
  funext ω
  rw [Finset.sum_range (fun k => X i k ω)]

end IID

end EmpiricalProcess
