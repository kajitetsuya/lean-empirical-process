/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosProjection
import EmpiricalProcess.Weak.MeasurableProjection

/-!
# Fang and Santos (2019): Examples 4.2 and 4.3 (shape tests in `L²`)

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Section 4.1.1, Examples 4.2 and 4.3 (pp. 399–400), with Proposition 4.1
(p. 400). Proposition 4.2 (p. 401, convexity of `φ'`) is not reproved here; it is
`convexOn_infDist_convexTangentCone` in `Literature/FangSantosProjection.lean`, cited by pointer.

## Setting

Example 4.2: the quantile treatment effect `β₀(τ)`, `τ ∈ [ε, 1 − ε]`, is estimated by a
quantile regression process `β̂_n` that converges in `ℓ^∞([ε, 1 − ε])` (Angrist et al. (2006));
shape restrictions (constancy, monotonicity) are tested in the Hilbert space
`H = L²([ε, 1 − ε])` with the statistic `r_n‖θ̂_n − Π_Λ θ̂_n‖_H` of Section 4.2. Example 4.3: a
function `θ₀ : T → ℝ^d` estimated in `H = L²(T, w(τ)dτ; ℝ^d)` (Escanciano and Zhu (2013)),
with inner product `∫ θ₁(τ)'θ₂(τ) w(τ) dτ`.

Here `T` is any measurable space with a finite measure `ν` (the paper: Lebesgue measure on
`[ε, 1 − ε]`, resp. `w(τ)dτ`), `H = L²(T, ν; E)` is Mathlib's `Lp E 2 ν`, and

* `constLpSubmodule ν E` — the constant functions (closed subspace for finite-dimensional `E`);
* `monotoneLp ν` — for a preordered `T`, the classes `θ` with `θ(s) ≤ θ(t)` for
  `(ν ⊗ ν)`-almost every pair `s ≤ t` (a closed convex cone containing every class with a
  nondecreasing representative); the paper does not define its monotone set formally. The
  converse (every member has a nondecreasing representative) is not formalized, so the formal
  set is only known to contain the classes of nondecreasing functions; for Lebesgue measure on
  an interval the converse holds, but that is not proved here.

## Main results

* `WeakConv.map_linfToLp` — **the step from `ℓ^∞(T)` to `L²(T, ν)`** that Example 4.2 uses
  implicitly: maps with bounded measurable sample paths converging weakly in `ℓ^∞(T)` have
  classes converging weakly in `L²(T, ν)` (`linfToLp`, continuous on the closed subspace
  `ℓ^∞_m(T)`; the limit charges only `ℓ^∞_m(T)`). `exists_isCompact_le_map_linfToLp` —
  tightness transfers.
* `weakConv_mul_infDist_linfToLp` — **Example 4.2 with Proposition 4.1**: for any convex
  `Λ ⊆ L²` and `[β₀] ∈ Λ`, `r_n d([β̂_n], Λ) ⇝ d([G], T_{[β₀]})`, from convergence in `ℓ^∞`.
  `weakConv_mul_infDist_monotoneLp_linfToLp`, `weakConv_mul_infDist_constLpSubmodule_linfToLp`
  — the tests of monotonicity and of constancy at a constant `β₀`, where the tangent cone is the
  null set itself (`convexTangentCone_monotoneLp_const`, `convexTangentCone_constLpSubmodule`).
* `inner_lp_withDensity` — the weighted inner product of Example 4.3;
  `weakConv_mul_infDist_constLpSubmodule` — **Example 4.3 with Proposition 4.1**, test of
  constancy in `L²(T, ν; E)`.
* `not_isLinearOn_infDist_constLpSubmodule`, `not_isLinearOn_infDist_monotoneLp`,
  `not_isLinearOn_shapeTests_Icc` — the derivatives are not linear (so, by Theorem 3.1, not
  applied here, the standard bootstrap is inconsistent under its conditions), in particular on
  `[ε, 1 − ε]` for `ε < 1/2`.
* Non-vacuity: `weakConv_mul_infDist_monotoneLp_linfToLp_example` (monotonicity test on
  `[1/4, 3/4]`, every hypothesis discharged, non-degenerate limit `max{x, 0} d([u], Λ_mon)`).

## Generality and deviations

* The weak convergence in `ℓ^∞` of the quantile regression process (Angrist et al. (2006)) and
  in `H` of the estimator of Escanciano and Zhu (2013) are the inputs of the examples; they are
  hypotheses of the theorems (Assumption 2), not literature `Prop`s, since the theorems are
  conditional on them. The paper's remaining claims in Examples 4.2–4.3 are that these settings
  are special cases of (38); this is what is formalized.
* `ν` is any finite measure; `E` any real inner product space (finite-dimensional for the
  constancy set to be closed). Local size control and the bootstrap critical value apply through
  `limsup_rejection_local_le_projection` and `derivEstConsistent_projDerivEst` with `D = H`;
  convexity of `φ'` is `convexOn_infDist_convexTangentCone`.
* The tests at a non-constant `β₀` in the monotone set are covered by
  `weakConv_mul_infDist_linfToLp`, with the tangent cone `T_{[β₀]}` left in the form (40).
* Monotonicity restrictions on some coordinates of a vector-valued function (Example 4.3) are in
  `Literature/FangSantosMonotoneVector.lean`.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal Pointwise

section Cone

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {Λ : Set D} {θ : D}

/-- The tangent cone (40) of a convex cone at a point of its lineality space: if `Λ` is closed
under addition and nonnegative scaling and `θ, −θ ∈ Λ`, then `T_θ = closure Λ`. -/
theorem convexTangentCone_eq_closure_of_cone (hadd : ∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ)
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ Λ, a • x ∈ Λ) (hθ : θ ∈ Λ) (hneg : -θ ∈ Λ) :
    convexTangentCone Λ θ = closure Λ := by
  unfold convexTangentCone
  congr 1
  ext h
  constructor
  · rintro ⟨α, hα, x, hx, rfl⟩
    rw [sub_eq_add_neg]
    exact hsmul α hα _ (hadd x hx _ hneg)
  · intro hh
    exact ⟨1, zero_le_one, h + θ, hadd h hh θ hθ, by simp⟩

/-- The distance to a closed nonempty set `S` is not linear unless `S` is the whole space:
`d(u, S) + d(−u, S) = d(0, S) = 0` would force `u ∈ S`. -/
theorem not_isLinearOn_infDist {S : Set D} (hS : IsClosed S) (hne : S.Nonempty) {u : D}
    (hu : u ∉ S) : ¬ IsLinearOn (fun h => infDist h S) univ := by
  intro hlin
  have h1 := hlin.1 u trivial (-u) trivial
  have h0 := hlin.2 0 0 trivial
  simp only [add_neg_cancel, zero_smul, smul_eq_mul, zero_mul] at h1 h0
  have hpos := (hS.notMem_iff_infDist_pos hne).1 hu
  have hnn := infDist_nonneg (x := -u) (s := S)
  linarith

/-- For a cone `Λ` (closed under nonnegative scaling), `d(a v, Λ) = a d(v, Λ)` for `a ≥ 0`. -/
theorem infDist_smul_of_cone (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ Λ, a • x ∈ Λ) {a : ℝ}
    (ha : 0 < a) (v : D) : infDist (a • v) Λ = a * infDist v Λ := by
  have hΛ : a • Λ = Λ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hsmul a ha.le y hy
    · intro hx
      exact ⟨a⁻¹ • x, hsmul _ (inv_nonneg.2 ha.le) x hx, by simp [smul_inv_smul₀ ha.ne']⟩
  conv_lhs => rw [← hΛ]
  rw [infDist_smul₀ a Λ v, Real.norm_of_nonneg ha.le]

end Cone

section Sets

variable {T : Type*} [MeasurableSpace T] {ν : Measure T}

/-- A property holding `ν`-a.e. holds at both coordinates `(ν ⊗ ν)`-a.e. -/
theorem ae_prod_fst_and_snd [SFinite ν] {P : T → Prop} (h : ∀ᵐ s ∂ν, P s) :
    ∀ᵐ q ∂(ν.prod ν), P q.1 ∧ P q.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

variable (ν) in
/-- The constant functions in `L²(T, ν; E)` (Fang and Santos (2019), Example 4.2, p. 399: "we
may test for its constancy"), as the range of `c ↦ (τ ↦ c)`. -/
noncomputable def constLpSubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure ν] : Submodule ℝ (Lp E 2 ν) :=
  LinearMap.range (Lp.constL 2 ν ℝ : E →L[ℝ] Lp E 2 ν).toLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_constLpSubmodule [IsFiniteMeasure ν] (c : E) :
    Lp.const 2 ν c ∈ constLpSubmodule ν E :=
  ⟨c, Lp.constL_apply 2 ν ℝ c⟩

/-- For finite-dimensional `E` the constant functions form a closed subspace of `L²`. -/
theorem isClosed_constLpSubmodule [IsFiniteMeasure ν] [FiniteDimensional ℝ E] :
    IsClosed (constLpSubmodule ν E : Set (Lp E 2 ν)) := by
  have : FiniteDimensional ℝ (constLpSubmodule ν E) := LinearMap.finiteDimensional_range _
  exact Submodule.isClosed_of_finiteDimensional _

/-- The tangent cone (40) of the constant functions at any constant function is the closure of
the constant functions (the space itself, for finite-dimensional `E`). -/
theorem convexTangentCone_constLpSubmodule [IsFiniteMeasure ν] {θ : Lp E 2 ν}
    (hθ : θ ∈ constLpSubmodule ν E) :
    convexTangentCone (constLpSubmodule ν E : Set (Lp E 2 ν)) θ =
      closure (constLpSubmodule ν E : Set (Lp E 2 ν)) :=
  convexTangentCone_eq_closure_of_cone (fun _ hx _ hy => Submodule.add_mem _ hx hy)
    (fun a _ _ hx => Submodule.smul_mem _ a hx) hθ (Submodule.neg_mem _ hθ)

/-- A non-constant witness: for a measurable `A` with `ν A ≠ 0`, `ν Aᶜ ≠ 0` and `e ≠ 0`, the
class of `e 1_A` is not constant. -/
theorem indicatorConstLp_notMem_constLpSubmodule [IsFiniteMeasure ν] {A : Set T}
    (hA : MeasurableSet A) (hA0 : ν A ≠ 0) (hAc : ν Aᶜ ≠ 0) {e : E} (he : e ≠ 0) :
    indicatorConstLp 2 hA (measure_ne_top ν A) e ∉ constLpSubmodule ν E := by
  rintro ⟨c, hc⟩
  have hc' : Lp.const 2 ν c = indicatorConstLp 2 hA (measure_ne_top ν A) e := by
    rw [← hc]; exact (Lp.constL_apply 2 ν ℝ c).symm
  have hae : ∀ᵐ s ∂ν, c = A.indicator (fun _ => e) s := by
    have h1 := Lp.coeFn_const 2 ν c
    have h2 := indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top ν A) (c := e)
    rw [← hc'] at h2
    filter_upwards [h1, h2] with s hs1 hs2
    rw [← hs2, hs1]; rfl
  by_cases hce : c = e
  · refine hAc (measure_mono_null (fun s hs => ?_) (ae_iff.1 hae))
    show ¬ c = A.indicator (fun _ => e) s
    rw [indicator_of_notMem hs, hce]
    exact he
  · refine hA0 (measure_mono_null (fun s hs => ?_) (ae_iff.1 hae))
    show ¬ c = A.indicator (fun _ => e) s
    rw [indicator_of_mem hs]
    exact hce

variable [Preorder T]

variable (ν) in
/-- The nondecreasing elements of `L²(T, ν)` (Fang and Santos (2019), Example 4.2, p. 399: "we
may test for its ... monotonicity"; as motivation, Example 4.3, p. 400, mentions increasing
returns across quantiles): the classes `θ` with `θ(s) ≤ θ(t)` for `(ν ⊗ ν)`-almost every pair
`s ≤ t`. Every class with a nondecreasing representative belongs to it
(`mem_monotoneLp_of_ae_eq`); the converse is not formalized, so this set is only known to contain
the classes of nondecreasing functions (for Lebesgue measure on an interval the converse holds). -/
def monotoneLp : Set (Lp ℝ 2 ν) :=
  {θ | ∀ᵐ q ∂(ν.prod ν), q.1 ≤ q.2 → θ q.1 ≤ θ q.2}

theorem mem_monotoneLp_of_ae_eq [SFinite ν] {θ : Lp ℝ 2 ν} {g : T → ℝ} (hg : Monotone g)
    (h : θ =ᵐ[ν] g) : θ ∈ monotoneLp ν := by
  filter_upwards [ae_prod_fst_and_snd h] with q hq hle
  rw [hq.1, hq.2]
  exact hg hle

theorem const_mem_monotoneLp [SFinite ν] [IsFiniteMeasure ν] (c : ℝ) :
    Lp.const 2 ν c ∈ monotoneLp ν :=
  mem_monotoneLp_of_ae_eq (g := fun _ => c) monotone_const (Lp.coeFn_const 2 ν c)

theorem add_mem_monotoneLp [SFinite ν] {θ₁ θ₂ : Lp ℝ 2 ν} (h₁ : θ₁ ∈ monotoneLp ν)
    (h₂ : θ₂ ∈ monotoneLp ν) : θ₁ + θ₂ ∈ monotoneLp ν := by
  filter_upwards [h₁, h₂, ae_prod_fst_and_snd (Lp.coeFn_add θ₁ θ₂)] with q hq₁ hq₂ hq hle
  rw [hq.1, hq.2]
  exact add_le_add (hq₁ hle) (hq₂ hle)

theorem smul_mem_monotoneLp [SFinite ν] {a : ℝ} (ha : 0 ≤ a) {θ : Lp ℝ 2 ν}
    (h : θ ∈ monotoneLp ν) : a • θ ∈ monotoneLp ν := by
  filter_upwards [h, ae_prod_fst_and_snd (Lp.coeFn_smul a θ)] with q hq hq' hle
  rw [hq'.1, hq'.2]
  exact mul_le_mul_of_nonneg_left (hq hle) ha

theorem convex_monotoneLp [SFinite ν] : Convex ℝ (monotoneLp ν) :=
  fun _ hx _ hy _ _ ha hb _ =>
    add_mem_monotoneLp (smul_mem_monotoneLp ha hx) (smul_mem_monotoneLp hb hy)

/-- The nondecreasing classes form a closed subset of `L²`: an `L²`-limit has an a.e.
convergent subsequence. -/
theorem isClosed_monotoneLp [SFinite ν] : IsClosed (monotoneLp ν) := by
  refine IsSeqClosed.isClosed fun θs θ hθs hlim => ?_
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ q ∂(ν.prod ν), ∀ i, q.1 ≤ q.2 → θs (ns i) q.1 ≤ θs (ns i) q.2 :=
    ae_all_iff.2 fun i => hθs (ns i)
  filter_upwards [hall, ae_prod_fst_and_snd hns] with q hq hq' hle
  exact le_of_tendsto_of_tendsto' hq'.1 hq'.2 fun i => hq i hle

/-- The tangent cone (40) of the nondecreasing classes at a constant function is the set of
nondecreasing classes itself. -/
theorem convexTangentCone_monotoneLp_const [SFinite ν] [IsFiniteMeasure ν] (c : ℝ) :
    convexTangentCone (monotoneLp ν) (Lp.const 2 ν c) = monotoneLp ν := by
  rw [convexTangentCone_eq_closure_of_cone (fun _ hx _ hy => add_mem_monotoneLp hx hy)
    (fun a ha _ hx => smul_mem_monotoneLp ha hx) (const_mem_monotoneLp c)
    (by rw [← map_neg]; exact const_mem_monotoneLp (-c)), isClosed_monotoneLp.closure_eq]

/-- For a lower set `A`, the class of `−1_A` is nondecreasing. -/
theorem neg_indicatorConstLp_mem_monotoneLp [SFinite ν] {A : Set T} (hA : MeasurableSet A)
    (hAf : ν A ≠ ∞) (hlow : IsLowerSet A) :
    -indicatorConstLp 2 hA hAf (1 : ℝ) ∈ monotoneLp ν := by
  refine mem_monotoneLp_of_ae_eq (g := fun s => -A.indicator (fun _ => (1 : ℝ)) s) ?_ ?_
  · intro s t hst
    simp only
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht, indicator_of_mem (hlow hst ht)]
    · rw [indicator_of_notMem ht]
      by_cases hs : s ∈ A
      · rw [indicator_of_mem hs]; norm_num
      · rw [indicator_of_notMem hs]
  · filter_upwards [Lp.coeFn_neg (indicatorConstLp 2 hA hAf (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hA) (hμs := hAf) (c := (1 : ℝ))]
      with s hs hs'
    rw [hs, Pi.neg_apply, hs']

/-- For a lower set `A` of a linearly ordered `T` with `ν A ≠ 0` and `ν Aᶜ ≠ 0`, the class of
`1_A` is not nondecreasing. -/
theorem indicatorConstLp_notMem_monotoneLp {T : Type*} [MeasurableSpace T] [LinearOrder T]
    {ν : Measure T} [SFinite ν] {A : Set T} (hA : MeasurableSet A) (hAf : ν A ≠ ∞)
    (hlow : IsLowerSet A) (hA0 : ν A ≠ 0) (hAc : ν Aᶜ ≠ 0) :
    indicatorConstLp 2 hA hAf (1 : ℝ) ∉ monotoneLp ν := by
  intro hmem
  have hcoe := ae_prod_fst_and_snd
    (indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hA) (hμs := hAf) (c := (1 : ℝ)))
  have hbad : ∀ᵐ q ∂(ν.prod ν), q ∉ A ×ˢ Aᶜ := by
    filter_upwards [hmem, hcoe] with q hq hq' hqA
    obtain ⟨h1, h2⟩ := hqA
    have hle : q.1 ≤ q.2 := by
      by_contra hlt
      exact h2 (hlow (le_of_not_ge hlt) h1)
    have := hq hle
    rw [hq'.1, hq'.2, indicator_of_mem h1, indicator_of_notMem h2] at this
    norm_num at this
  have h0 : (ν.prod ν) (A ×ˢ Aᶜ) = 0 := measure_eq_zero_iff_ae_notMem.2 hbad
  rw [Measure.prod_prod] at h0
  exact (mul_ne_zero hA0 hAc) h0

end Sets

section Bridge

variable {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]

/-- A bounded measurable function is in `L²(ν)` for finite `ν`. -/
theorem memLp_two_of_mem_measurableLInf {z : LInf T} (hz : z ∈ measurableLInf T) :
    MemLp (fun t => z t) 2 ν :=
  (memLp_top_of_bound (hz : Measurable fun t => z t).aestronglyMeasurable ‖z‖
    (Eventually.of_forall fun t => lp.norm_apply_le_norm ENNReal.top_ne_zero z t)).mono_exponent
    le_top

/-- The map `ℓ^∞(T) ⊇ ℓ^∞_m(T) → L²(T, ν)` sending a bounded measurable function to its class
(and every non-measurable element to `0`); it is linear and Lipschitz on the closed subspace
`ℓ^∞_m(T)` of bounded measurable functions. -/
@[irreducible] noncomputable def linfToLp (z : LInf T) : Lp ℝ 2 ν :=
  open scoped Classical in
  if hz : z ∈ measurableLInf T then (memLp_two_of_mem_measurableLInf ν hz).toLp _ else 0

variable {ν}

theorem coeFn_linfToLp {z : LInf T} (hz : z ∈ measurableLInf T) :
    linfToLp ν z =ᵐ[ν] fun t => z t := by
  unfold linfToLp
  simp only [hz, dite_true]
  exact MemLp.coeFn_toLp _

theorem sub_mem_measurableLInf {z w : LInf T} (hz : z ∈ measurableLInf T)
    (hw : w ∈ measurableLInf T) : z - w ∈ measurableLInf T := by
  show Measurable fun t => (z - w) t
  simp only [FunLike.coe_sub, Pi.sub_apply]
  exact (hz : Measurable fun t => z t).sub hw

theorem smul_mem_measurableLInf (a : ℝ) {z : LInf T} (hz : z ∈ measurableLInf T) :
    a • z ∈ measurableLInf T := by
  show Measurable fun t => (a • z) t
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact (hz : Measurable fun t => z t).const_mul a

theorem linfToLp_sub {z w : LInf T} (hz : z ∈ measurableLInf T) (hw : w ∈ measurableLInf T) :
    linfToLp ν (z - w) = linfToLp ν z - linfToLp ν w := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linfToLp (ν := ν) (sub_mem_measurableLInf hz hw),
    coeFn_linfToLp (ν := ν) hz, coeFn_linfToLp (ν := ν) hw,
    Lp.coeFn_sub (linfToLp ν z) (linfToLp ν w)] with t h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]
  rfl

theorem linfToLp_smul (a : ℝ) {z : LInf T} (hz : z ∈ measurableLInf T) :
    linfToLp ν (a • z) = a • linfToLp ν z := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linfToLp (ν := ν) (smul_mem_measurableLInf a hz),
    coeFn_linfToLp (ν := ν) hz, Lp.coeFn_smul a (linfToLp ν z)] with t h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  rfl

/-- `‖[z]‖_{L²(ν)} ≤ ν(T)^{1/2} ‖z‖_∞` for bounded measurable `z`. -/
theorem norm_linfToLp_le {z : LInf T} (hz : z ∈ measurableLInf T) :
    ‖linfToLp ν z‖ ≤ (measureUnivNNReal ν : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ‖z‖ := by
  refine Lp.norm_le_of_ae_bound (norm_nonneg z) ?_
  filter_upwards [coeFn_linfToLp (ν := ν) hz] with t ht
  rw [ht]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero z t

/-- `ℓ^∞_m(T)` is closed in `ℓ^∞(T)`: uniform limits of measurable functions are measurable. -/
theorem isClosed_measurableLInf : IsClosed (measurableLInf T) := by
  refine IsSeqClosed.isClosed fun zs z hzs hlim => ?_
  exact measurable_of_tendsto_metrizable (f := fun k t => zs k t) (fun k => hzs k)
    (tendsto_pi_nhds.2 fun t => ((continuous_apply_linf t).tendsto z).comp hlim)

/-- `linfToLp` is continuous on `ℓ^∞_m(T)`. -/
theorem continuousOn_linfToLp : ContinuousOn (linfToLp ν) (measurableLInf T) := by
  set C := (measureUnivNNReal ν : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hC : 0 ≤ C := by positivity
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨C, hC⟩) fun z hz w hw => ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm, ← linfToLp_sub hz hw]
  exact norm_linfToLp_le (sub_mem_measurableLInf hz hw)

/-- `linfToLp` is Borel measurable. -/
theorem measurable_linfToLp [MeasurableSpace (LInf T)] [BorelSpace (LInf T)]
    [MeasurableSpace (Lp ℝ 2 ν)] [BorelSpace (Lp ℝ 2 ν)] : Measurable (linfToLp ν) := by
  classical
  have hM : MeasurableSet (measurableLInf T) := isClosed_measurableLInf.measurableSet
  have heq : linfToLp ν = (measurableLInf T).piecewise (linfToLp ν) fun _ => 0 := by
    funext z
    by_cases hz : z ∈ measurableLInf T
    · rw [piecewise_eq_of_mem _ _ _ hz]
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      unfold linfToLp
      simp only [hz, dite_false]
  rw [heq]
  exact continuousOn_linfToLp.measurable_piecewise continuousOn_const hM

end Bridge

section Transfer

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]
  [MeasurableSpace (LInf T)] [BorelSpace (LInf T)]
  [MeasurableSpace (Lp ℝ 2 ν)] [BorelSpace (Lp ℝ 2 ν)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- A weak limit in `ℓ^∞(T)` of maps with bounded measurable sample paths is concentrated on the
closed subspace `ℓ^∞_m(T)` (portmanteau theorem for closed sets). -/
theorem WeakConv.measure_compl_measurableLInf [l.NeBot] {X : ∀ i, Ω i → LInf T}
    (hX : ∀ i ω, X i ω ∈ measurableLInf T) {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) : L (measurableLInf T)ᶜ = 0 := by
  have hle := h.limsup_measure_le_of_isClosed isClosed_measurableLInf
  have e : ∀ i, μ i {ω | X i ω ∈ measurableLInf T} = 1 := fun i => by
    rw [show {ω | X i ω ∈ measurableLInf T} = univ from eq_univ_of_forall (hX i), measure_univ]
  simp only [e, limsup_const] at hle
  rw [prob_compl_eq_zero_iff isClosed_measurableLInf.measurableSet]
  exact le_antisymm prob_le_one hle

/-- **The passage from `ℓ^∞(T)` to `L²(T, ν)`** behind Example 4.2 of Fang and Santos (2019)
(p. 399: the quantile regression process converges in `ℓ^∞([ε, 1 − ε])`, and the test is
carried out in the Hilbert space `L²([ε, 1 − ε])`): for any finite measure `ν` on `T`, if maps
`Xᵢ` with bounded measurable sample paths converge weakly in `ℓ^∞(T)` to a Borel law `L`, their
classes converge weakly in `L²(T, ν)` to the image of `L` under `z ↦ [z]`. -/
theorem WeakConv.map_linfToLp [l.NeBot] {X : ∀ i, Ω i → LInf T}
    (hX : ∀ i ω, X i ω ∈ measurableLInf T) {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) :
    WeakConv μ (fun i ω => linfToLp ν (X i ω)) l (L.map (linfToLp ν)) := by
  set M := measurableLInf T
  have hMm : MeasurableSet M := isClosed_measurableLInf.measurableSet
  have hL0 : L Mᶜ = 0 := h.measure_compl_measurableLInf hX
  have emb := MeasurableEmbedding.subtypeVal hMm
  set LM : Measure M := L.comap Subtype.val
  have hmap : LM.map Subtype.val = L := by
    rw [emb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hL0 |>.mono
      fun x hx => not_not.1 hx)
  have : IsProbabilityMeasure LM := ⟨by
    rw [emb.comap_apply, image_univ, Subtype.range_coe, ← prob_compl_eq_zero_iff hMm]
    exact hL0⟩
  set Y : ∀ i, Ω i → M := fun i ω => ⟨X i ω, hX i ω⟩
  have hY : WeakConv μ Y l LM := weakConv_subtype_iff.2 (by rw [hmap]; exact h)
  have hcont : Continuous fun z : M => linfToLp ν (z : LInf T) :=
    (continuousOn_linfToLp (ν := ν)).domRestrict
  have hYm := hY.map hcont
  have hlaw : LM.map (fun z : M => linfToLp ν (z : LInf T)) = L.map (linfToLp ν) := by
    have hgm : AEMeasurable (linfToLp ν) (LM.map Subtype.val) := by
      rw [hmap]; exact measurable_linfToLp.aemeasurable
    rw [← hmap, AEMeasurable.map_map_of_aemeasurable hgm measurable_subtypeVal.aemeasurable]
    rfl
  rw [hlaw] at hYm
  exact hYm

/-- Tightness passes from `ℓ^∞(T)` to `L²(T, ν)`: if `L` is tight and concentrated on
`ℓ^∞_m(T)`, its image under `z ↦ [z]` is tight. -/
theorem exists_isCompact_le_map_linfToLp {L : Measure (LInf T)}
    (hL0 : L (measurableLInf T)ᶜ = 0) {ε : ℝ} {K : Set (LInf T)} (hK : IsCompact K)
    (hKε : ENNReal.ofReal (1 - ε) ≤ L K) :
    ∃ K' : Set (Lp ℝ 2 ν), IsCompact K' ∧ ENNReal.ofReal (1 - ε) ≤ L.map (linfToLp ν) K' := by
  have hKM : IsCompact (K ∩ measurableLInf T) := hK.inter_right isClosed_measurableLInf
  refine ⟨linfToLp ν '' (K ∩ measurableLInf T),
    hKM.image_of_continuousOn (continuousOn_linfToLp.mono inter_subset_right), ?_⟩
  calc ENNReal.ofReal (1 - ε) ≤ L K := hKε
    _ = L (K ∩ measurableLInf T) := (measure_inter_conull hL0).symm
    _ ≤ L (linfToLp ν ⁻¹' (linfToLp ν '' (K ∩ measurableLInf T))) :=
        measure_mono (subset_preimage_image _ _)
    _ ≤ L.map (linfToLp ν) (linfToLp ν '' (K ∩ measurableLInf T)) :=
        Measure.le_map_apply measurable_linfToLp.aemeasurable _

end Transfer

section Example42

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]
  [MeasurableSpace (LInf T)] [BorelSpace (LInf T)]
  [MeasurableSpace (Lp ℝ 2 ν)] [BorelSpace (Lp ℝ 2 ν)]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Example 4.2 with Proposition 4.1** (Fang and Santos (2019), pp. 399–400, display (42)):
let `β̂_n` be an estimator of a function `β₀` on `T` (in the paper the quantile treatment effect
`β₀(τ)`, `τ ∈ [ε, 1 − ε]`) with bounded measurable sample paths, such that
`r_n(β̂_n − β₀) ⇝ G` in `ℓ^∞(T)` with a tight Borel law `L` (Angrist et al. (2006) give
conditions for the quantile regression process). For any finite measure `ν` on `T` (the paper:
Lebesgue measure on `[ε, 1 − ε]`), any convex `Λ ⊆ L²(T, ν)` and `[β₀] ∈ Λ`, the statistic
`r_n d([β̂_n], Λ)` (the paper's `r_n‖[β̂_n] − Π_Λ[β̂_n]‖`, with the projection onto the closure
of `Λ`) converges weakly to `d([G], T_{[β₀]})`.
The weak convergence in `L²` is derived (`WeakConv.map_linfToLp`), not assumed. -/
theorem weakConv_mul_infDist_linfToLp {Λ : Set (Lp ℝ 2 ν)} (hΛ : Convex ℝ Λ) {β₀ : LInf T}
    (hβ₀ : β₀ ∈ measurableLInf T) (hθ₀ : linfToLp ν β₀ ∈ Λ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {βh : ∀ n, Ω n → LInf T}
    (hβh : ∀ n ω, βh n ω ∈ measurableLInf T) {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (βh n ω - β₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    WeakConv μ (fun n ω => r n * infDist (linfToLp ν (βh n ω)) Λ) atTop
      ((L.map (linfToLp ν)).map fun h => infDist h (convexTangentCone Λ (linfToLp ν β₀))) := by
  have hXm : ∀ n ω, r n • (βh n ω - β₀) ∈ measurableLInf T := fun n ω =>
    smul_mem_measurableLInf _ (sub_mem_measurableLInf (hβh n ω) hβ₀)
  have h2 := hconv.map_linfToLp (ν := ν) hXm
  have e : ∀ n ω, linfToLp ν (r n • (βh n ω - β₀)) =
      r n • (linfToLp ν (βh n ω) - linfToLp ν β₀) := fun n ω => by
    rw [linfToLp_smul _ (sub_mem_measurableLInf (hβh n ω) hβ₀), linfToLp_sub (hβh n ω) hβ₀]
  simp_rw [e] at h2
  have hL0 := hconv.measure_compl_measurableLInf hXm
  have : IsProbabilityMeasure (L.map (linfToLp ν)) := inferInstance
  exact (weakConv_mul_infDist hΛ hθ₀ hr h2 fun ε hε =>
    let ⟨_, hK, hKε⟩ := hLt ε hε
    exists_isCompact_le_map_linfToLp hL0 hK hKε).2

/-- **Example 4.2, test of monotonicity at a constant** (Fang and Santos (2019), p. 399): when
`[β₀]` is constant (no heterogeneity: the boundary point of the null "nondecreasing" that is
least favourable), `T_{[β₀]}` is the set of nondecreasing classes itself, and
`r_n d([β̂_n], Λ_mon) ⇝ d([G], Λ_mon)`. -/
theorem weakConv_mul_infDist_monotoneLp_linfToLp [Preorder T] {β₀ : LInf T}
    (hβ₀ : β₀ ∈ measurableLInf T) {c : ℝ} (hc : linfToLp ν β₀ = Lp.const 2 ν c) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {βh : ∀ n, Ω n → LInf T}
    (hβh : ∀ n ω, βh n ω ∈ measurableLInf T) {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (βh n ω - β₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    WeakConv μ (fun n ω => r n * infDist (linfToLp ν (βh n ω)) (monotoneLp ν)) atTop
      ((L.map (linfToLp ν)).map fun h => infDist h (monotoneLp ν)) := by
  have h := weakConv_mul_infDist_linfToLp convex_monotoneLp hβ₀
    (by rw [hc]; exact const_mem_monotoneLp c) hr hβh hconv hLt
  rwa [hc, convexTangentCone_monotoneLp_const] at h

/-- **Example 4.2, test of constancy** (Fang and Santos (2019), p. 399): when `[β₀]` is
constant, `T_{[β₀]}` is the space of constant classes, and
`r_n d([β̂_n], Λ_const) ⇝ d([G], Λ_const)`. -/
theorem weakConv_mul_infDist_constLpSubmodule_linfToLp {β₀ : LInf T}
    (hβ₀ : β₀ ∈ measurableLInf T) (hc : linfToLp ν β₀ ∈ constLpSubmodule ν ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {βh : ∀ n, Ω n → LInf T}
    (hβh : ∀ n ω, βh n ω ∈ measurableLInf T) {L : Measure (LInf T)} [IsProbabilityMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (βh n ω - β₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    WeakConv μ (fun n ω =>
        r n * infDist (linfToLp ν (βh n ω)) (constLpSubmodule ν ℝ : Set (Lp ℝ 2 ν))) atTop
      ((L.map (linfToLp ν)).map fun h =>
        infDist h (constLpSubmodule ν ℝ : Set (Lp ℝ 2 ν))) := by
  have h := weakConv_mul_infDist_linfToLp (Submodule.convex _) hβ₀ hc hr hβh hconv hLt
  rwa [convexTangentCone_constLpSubmodule hc, isClosed_constLpSubmodule.closure_eq] at h

end Example42

section Example43

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- The inner product of Example 4.3 (Fang and Santos (2019), p. 400):
`⟨θ₁, θ₂⟩_H = ∫_T θ₁(τ)'θ₂(τ) w(τ) dτ` on `L²(T, w dτ; ℝ^d)`; in general, for a measurable
weight `w` that is a.e. finite, the `L²(w · μ₀)` inner product is
`∫ w(τ) ⟨θ₁(τ), θ₂(τ)⟩ dμ₀(τ)`. -/
theorem inner_lp_withDensity {μ₀ : Measure T} {w : T → ℝ≥0∞} (hw : Measurable w)
    (hwt : ∀ᵐ τ ∂μ₀, w τ < ∞) (θ₁ θ₂ : Lp E 2 (μ₀.withDensity w)) :
    inner ℝ θ₁ θ₂ = ∫ τ, (w τ).toReal * inner ℝ (θ₁ τ) (θ₂ τ) ∂μ₀ := by
  rw [MeasureTheory.L2.inner_def, integral_withDensity_eq_integral_toReal_smul hw hwt]
  rfl

/-- **Example 4.3 with Proposition 4.1** (Fang and Santos (2019), p. 400), test of constancy.
The paper motivates Example 4.3 by testing whether the model is identified (Arellano et al.
(2012)); when the identified set is the curve `{θ₀(τ) : τ ∈ T}`, point identification means
that `θ₀` is constant in `τ`, which is the null tested here.
For `H = L²(T, ν; E)` with `ν` finite and `E` finite-dimensional (the paper: `ν = w(τ)dτ`,
`E = ℝ^d`, with the convergence in `H` of the estimator of Escanciano and Zhu (2013)), if
`r_n(θ̂_n − θ₀) ⇝ G` in `H` with a tight law and `θ₀` is constant in `τ`, then
`r_n d(θ̂_n, Λ_const) ⇝ d(G, Λ_const)`; the derivative `d(·, Λ_const)` is convex and, when `ν`
splits `T` into two sets of positive measure, not linear
(`not_isLinearOn_infDist_constLpSubmodule`). -/
theorem weakConv_mul_infDist_constLpSubmodule [MeasurableSpace (Lp E 2 ν)]
    [BorelSpace (Lp E 2 ν)] [FiniteDimensional ℝ E] {θ₀ : Lp E 2 ν}
    (hθ₀ : θ₀ ∈ constLpSubmodule ν E) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θh : ∀ n, Ω n → Lp E 2 ν} {L : Measure (Lp E 2 ν)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (Lp E 2 ν), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    WeakConv μ (fun n ω => r n * infDist (θh n ω) (constLpSubmodule ν E : Set (Lp E 2 ν)))
      atTop (L.map fun h => infDist h (constLpSubmodule ν E : Set (Lp E 2 ν))) := by
  have h := (weakConv_mul_infDist (Submodule.convex _) hθ₀ hr hconv hLt).2
  rwa [convexTangentCone_constLpSubmodule hθ₀, isClosed_constLpSubmodule.closure_eq] at h

/-- The derivative `d(·, Λ_const)` of the constancy test is not linear as soon as `E ≠ 0` and
some measurable `A` has `ν A ≠ 0` and `ν Aᶜ ≠ 0`. -/
theorem not_isLinearOn_infDist_constLpSubmodule [FiniteDimensional ℝ E] {A : Set T}
    (hA : MeasurableSet A) (hA0 : ν A ≠ 0) (hAc : ν Aᶜ ≠ 0) {e : E} (he : e ≠ 0) :
    ¬ IsLinearOn (fun h => infDist h (constLpSubmodule ν E : Set (Lp E 2 ν))) univ :=
  not_isLinearOn_infDist isClosed_constLpSubmodule ⟨0, Submodule.zero_mem _⟩
    (indicatorConstLp_notMem_constLpSubmodule hA hA0 hAc he)

/-- The derivative `d(·, Λ_mon)` of the monotonicity test at a constant is not linear as soon as
some measurable lower set `A` has `ν A ≠ 0` and `ν Aᶜ ≠ 0`. -/
theorem not_isLinearOn_infDist_monotoneLp {T : Type*} [MeasurableSpace T] [LinearOrder T]
    {ν : Measure T} [IsFiniteMeasure ν] {A : Set T} (hA : MeasurableSet A)
    (hlow : IsLowerSet A) (hA0 : ν A ≠ 0) (hAc : ν Aᶜ ≠ 0) :
    ¬ IsLinearOn (fun h => infDist h (monotoneLp ν)) univ :=
  not_isLinearOn_infDist isClosed_monotoneLp ⟨_, const_mem_monotoneLp 0⟩
    (indicatorConstLp_notMem_monotoneLp hA (measure_ne_top ν A) hlow hA0 hAc)

end Example43

section Lebesgue

/-- Lebesgue measure on `[a, b]` (the restriction of `volume` through the inclusion) is finite. -/
instance isFiniteMeasure_comap_val_Icc (a b : ℝ) :
    IsFiniteMeasure (Measure.comap (Subtype.val : Icc a b → ℝ) volume) :=
  ⟨by
    rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe]
    exact measure_Icc_lt_top⟩

/-- Lebesgue measure on `[ε, 1 − ε]`, as a measure on the subtype. -/
noncomputable abbrev lebesgueIcc (ε : ℝ) : Measure (Icc ε (1 - ε)) :=
  Measure.comap Subtype.val volume

/-- The lower half `{τ ∈ [ε, 1 − ε] : τ ≤ 1/2}`. -/
def lowerHalfIcc (ε : ℝ) : Set (Icc ε (1 - ε)) := {τ | (τ : ℝ) ≤ 1 / 2}

theorem measurableSet_lowerHalfIcc (ε : ℝ) : MeasurableSet (lowerHalfIcc ε) :=
  measurable_subtypeVal measurableSet_Iic

theorem isLowerSet_lowerHalfIcc (ε : ℝ) : IsLowerSet (lowerHalfIcc ε) :=
  fun a b hba (ha : (a : ℝ) ≤ 1 / 2) => show (b : ℝ) ≤ 1 / 2 from le_trans hba ha

/-- For `0 < ε < 1/2` both halves of `[ε, 1 − ε]` have positive Lebesgue measure. -/
theorem comap_val_lowerHalfIcc_ne_zero {ε : ℝ} (hε : ε < 1 / 2) :
    lebesgueIcc ε (lowerHalfIcc ε) ≠ 0 ∧
      lebesgueIcc ε (lowerHalfIcc ε)ᶜ ≠ 0 := by
  have emb := MeasurableEmbedding.subtypeVal (measurableSet_Icc (a := ε) (b := 1 - ε))
  constructor
  · rw [emb.comap_apply]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := Ioo ε (1 / 2)) fun t ht =>
      ⟨⟨t, ht.1.le, by linarith [ht.2]⟩, (ht.2.le : t ≤ 1 / 2), rfl⟩))
    rw [Real.volume_Ioo]; simpa using hε
  · rw [emb.comap_apply]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := Ioo (1 / 2) (1 - ε)) fun t ht =>
      ⟨⟨t, by linarith [ht.1], ht.2.le⟩, (not_le.2 ht.1 : ¬ t ≤ 1 / 2), rfl⟩))
    rw [Real.volume_Ioo]; simp; linarith

/-- **Example 4.2: the derivatives of the shape tests are not linear** (Fang and Santos (2019),
p. 399, with `H = L²([ε, 1 − ε])`, `0 < ε < 1/2`): at a constant `θ₀`, neither
`d(·, Λ_const)` nor `d(·, Λ_mon)` is linear, so `φ` is not fully Hadamard differentiable there;
by Theorem 3.1 (not applied here), the standard bootstrap is then inconsistent under its
conditions. -/
theorem not_isLinearOn_shapeTests_Icc {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsLinearOn (fun h => infDist h (constLpSubmodule
      (lebesgueIcc ε) ℝ :
        Set (Lp ℝ 2 (lebesgueIcc ε)))) univ ∧
    ¬ IsLinearOn (fun h => infDist h
      (monotoneLp (lebesgueIcc ε))) univ :=
  ⟨not_isLinearOn_infDist_constLpSubmodule (measurableSet_lowerHalfIcc ε)
      (comap_val_lowerHalfIcc_ne_zero hε).1 (comap_val_lowerHalfIcc_ne_zero hε).2 one_ne_zero,
    not_isLinearOn_infDist_monotoneLp (measurableSet_lowerHalfIcc ε)
      (isLowerSet_lowerHalfIcc ε) (comap_val_lowerHalfIcc_ne_zero hε).1
      (comap_val_lowerHalfIcc_ne_zero hε).2⟩

/-- The indicator of the lower half as a bounded function on `[ε, 1 − ε]`. -/
noncomputable def lowerHalfIndicator (ε : ℝ) : LInf (Icc ε (1 - ε)) :=
  ⟨(lowerHalfIcc ε).indicator fun _ => 1, memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨τ, rfl⟩
    by_cases h : τ ∈ lowerHalfIcc ε
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]⟩⟩

theorem lowerHalfIndicator_mem (ε : ℝ) : lowerHalfIndicator ε ∈ measurableLInf (Icc ε (1 - ε)) :=
  (measurable_const.indicator (measurableSet_lowerHalfIcc ε) :
    Measurable ((lowerHalfIcc ε).indicator fun _ => (1 : ℝ)))

theorem linfToLp_lowerHalfIndicator (ε : ℝ) :
    linfToLp (lebesgueIcc ε) (lowerHalfIndicator ε) =
      indicatorConstLp 2 (measurableSet_lowerHalfIcc ε) (measure_ne_top _ _) (1 : ℝ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linfToLp (ν := lebesgueIcc ε)
    (lowerHalfIndicator_mem ε), indicatorConstLp_coeFn (p := 2)
    (μ := lebesgueIcc ε)
    (hs := measurableSet_lowerHalfIcc ε) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
    with t h1 h2
  rw [h1, h2]
  rfl

/-- **Non-vacuity of `weakConv_mul_infDist_monotoneLp_linfToLp`** (Example 4.2, test of
monotonicity, `ε = 1/4`): data `x ∼ N(0, 1)`, `β₀ = 0` (no treatment effect),
`β̂_n = (n + 1)⁻¹ x u` with `u = 1{τ ≤ 1/2}` (a nonincreasing path), `r_n = n + 1`. Every
hypothesis is discharged, and the statistic converges to `max{x, 0} · d([u], Λ_mon)` with
`d([u], Λ_mon) > 0`: a non-degenerate limit with an atom of mass `1/2` at `0`. -/
theorem weakConv_mul_infDist_monotoneLp_linfToLp_example
    [MeasurableSpace (LInf (Icc (1 / 4 : ℝ) (1 - 1 / 4)))]
    [BorelSpace (LInf (Icc (1 / 4 : ℝ) (1 - 1 / 4)))]
    [MeasurableSpace (Lp ℝ 2 (lebesgueIcc (1 / 4)))]
    [BorelSpace (Lp ℝ 2 (lebesgueIcc (1 / 4)))] :
    WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) * infDist (linfToLp
        (lebesgueIcc (1 / 4))
        (((n : ℝ) + 1)⁻¹ • (x • lowerHalfIndicator (1 / 4))))
        (monotoneLp (lebesgueIcc (1 / 4))))
      atTop ((gaussianReal 0 1).map fun x => max x 0 * infDist (linfToLp
        (lebesgueIcc (1 / 4))
        (lowerHalfIndicator (1 / 4)))
        (monotoneLp (lebesgueIcc (1 / 4)))) ∧
    0 < infDist (linfToLp (lebesgueIcc (1 / 4)) (lowerHalfIndicator (1 / 4)))
      (monotoneLp (lebesgueIcc (1 / 4))) := by
  set u := lowerHalfIndicator (1 / 4) with hu
  have hum := lowerHalfIndicator_mem (1 / 4)
  have hA := comap_val_lowerHalfIcc_ne_zero (ε := 1 / 4) (by norm_num)
  set f : ℝ → LInf (Icc (1 / 4 : ℝ) (1 - 1 / 4)) := fun x => x • u with hf
  have hfc : Continuous f := continuous_id.smul continuous_const
  have hgu : linfToLp (lebesgueIcc (1 / 4)) u =
      indicatorConstLp 2 (measurableSet_lowerHalfIcc (1 / 4))
      (measure_ne_top _ _) (1 : ℝ) := linfToLp_lowerHalfIndicator _
  have hpos :
      0 < infDist (linfToLp (lebesgueIcc (1 / 4)) u) (monotoneLp (lebesgueIcc (1 / 4))) := by
    rw [hgu]
    exact (isClosed_monotoneLp.notMem_iff_infDist_pos ⟨_, const_mem_monotoneLp 0⟩).1
      (indicatorConstLp_notMem_monotoneLp _ _ (isLowerSet_lowerHalfIcc _) hA.1 hA.2)
  refine ⟨?_, hpos⟩
  have h0 : (0 : LInf (Icc (1 / 4 : ℝ) (1 - 1 / 4))) ∈ measurableLInf _ :=
    (measurable_const : Measurable fun _ : Icc (1 / 4 : ℝ) (1 - 1 / 4) => (0 : ℝ))
  have hc0 : linfToLp (lebesgueIcc (1 / 4)) 0 = Lp.const 2 (lebesgueIcc (1 / 4)) 0 := by
    rw [map_zero, ← zero_smul ℝ (0 : LInf (Icc (1 / 4 : ℝ) (1 - 1 / 4))),
      linfToLp_smul _ h0, zero_smul]
  have hβh : ∀ (n : ℕ) (x : ℝ), ((n : ℝ) + 1)⁻¹ • (x • u) ∈ measurableLInf _ := fun n x =>
    smul_mem_measurableLInf _ (smul_mem_measurableLInf _ hum)
  have hX : ∀ (n : ℕ) (x : ℝ), ((n : ℝ) + 1) • (((n : ℝ) + 1)⁻¹ • (x • u) - 0) = f x := by
    intro n x
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [sub_zero, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hconv : WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) • (((n : ℝ) + 1)⁻¹ • (x • u) - 0)) atTop
      ((gaussianReal 0 1).map f) := by
    simp_rw [hX]
    exact weakConv_const_map hfc.measurable
  have : IsProbabilityMeasure ((gaussianReal 0 1).map f) := inferInstance
  have hLt : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ (gaussianReal 0 1).map f K := by
    intro ε hε
    obtain ⟨K, hK, hKε⟩ := gaussianReal_exists_isCompact_le_measure ε hε
    exact ⟨f '' K, hK.image hfc, hKε.trans ((measure_mono (subset_preimage_image f K)).trans
      (Measure.le_map_apply hfc.measurable.aemeasurable _))⟩
  have h := weakConv_mul_infDist_monotoneLp_linfToLp (ν := lebesgueIcc (1 / 4))
    (μ := fun _ : ℕ => gaussianReal 0 1)
    h0 hc0 (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hβh hconv hLt
  have hlaw : (((gaussianReal 0 1).map f).map (linfToLp (lebesgueIcc (1 / 4)))).map
      (fun h => infDist h (monotoneLp (lebesgueIcc (1 / 4)))) = (gaussianReal 0 1).map fun x =>
        max x 0 * infDist (linfToLp (lebesgueIcc (1 / 4)) u)
          (monotoneLp (lebesgueIcc (1 / 4))) := by
    rw [Measure.map_map measurable_linfToLp hfc.measurable,
      Measure.map_map (continuous_infDist_pt _).measurable
        (measurable_linfToLp.comp hfc.measurable)]
    congr 1
    funext x
    simp only [Function.comp_apply, hf]
    rw [linfToLp_smul _ hum]
    rcases lt_or_ge 0 x with hx | hx
    · rw [infDist_smul_of_cone (fun a ha _ h => smul_mem_monotoneLp ha h) hx,
        max_eq_left hx.le]
    · rw [max_eq_right hx, zero_mul]
      refine infDist_zero_of_mem ?_
      have e : x • linfToLp (lebesgueIcc (1 / 4)) u = (-x) • -linfToLp (lebesgueIcc (1 / 4)) u := by
        rw [smul_neg, neg_smul, neg_neg]
      rw [e, hgu]
      exact smul_mem_monotoneLp (by linarith)
        (neg_indicatorConstLp_mem_monotoneLp _ _ (isLowerSet_lowerHalfIcc _))
  rwa [hlaw] at h

end Lebesgue

end EmpiricalProcess
