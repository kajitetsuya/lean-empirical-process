/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosShapeTests

/-!
# Fang and Santos (2019), Example 4.3: monotonicity tests for vector-valued functions

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Section 4.1.1, Example 4.3 (pp. 399–400), with Proposition 4.1 (p. 400),
Proposition 4.2 (p. 401) and the critical value of Section 4.2.2 (pp. 401–402).

## Setting

In Example 4.3 a function `θ₀ : T → ℝ^d` is estimated in `H = L²(T, w(τ)dτ; ℝ^d)` with inner
product `∫ θ₁(τ)'θ₂(τ) w(τ) dτ`, and the paper proposes to test, for instance, "whether the
identified set ... is consistent with increasing returns to education across quantiles". The
paper does not define the null set. `Λ_S` below is one closed convex cone in this setting:
monotonicity along given linear functionals, for example some coordinates nondecreasing and the
others free. The returns-to-education null read as "some nondecreasing function lies between the
lower and upper bound" is a different cone and is not formalized here.

Here `T` is a preordered measurable space with a finite measure `ν` (the paper: `w(τ)dτ` on
`T ⊆ ℝ^{d_τ}`), `E` is a real inner product space (the paper: `ℝ^d`), `H = L²(T, ν; E)`, and
for any set `S` of continuous linear functionals on `E`

  `Λ_S = {θ ∈ H : for every ℓ ∈ S, ℓ(θ(s)) ≤ ℓ(θ(t)) for (ν ⊗ ν)-a.e. pair s ≤ t}`
  (`monotoneLpAlong`).

With `E = ℝ^d` and `S` the coordinate functionals of a set `J` of coordinates,
`Λ_S = coordMonotoneLp ν J` is the set of functions whose coordinates in `J` are nondecreasing;
`S` may also contain, for example, the difference of two coordinates. For `E = ℝ` and `S = {id}`
this is the set `monotoneLp` of `Literature/FangSantosShapeTests.lean`.

## Main results

* `convex_monotoneLpAlong`, `isClosed_monotoneLpAlong` — `Λ_S` is a closed convex cone (any `S`,
  no countability), so Propositions 4.1–4.2 apply in `H`.
* `convexTangentCone_monotoneLpAlong` — the tangent cone (40) at a point `θ₀` of the lineality
  space of `Λ_S` (`θ₀, −θ₀ ∈ Λ_S`; for instance every `θ₀` with `ℓ ∘ θ₀` constant for `ℓ ∈ S`,
  `mem_and_neg_mem_monotoneLpAlong_of_ae_eq`) is `Λ_S` itself. For coordinatewise monotonicity
  these are the functions whose restricted coordinates are flat, the unrestricted ones being
  arbitrary: the least favourable points of the null (`d(h, T_{θ₀}) ≤ d(h, Λ_S)` for a cone,
  `infDist_convexTangentCone_le_of_cone`).
* `weakConv_mul_infDist_monotoneLpAlong` — **Example 4.3 with Proposition 4.1** (display (42)):
  at such `θ₀`, `r_n d(θ̂_n, Λ_S) ⇝ d(G₀, Λ_S)`; at a general `θ₀ ∈ Λ_S` the limit is
  `d(G₀, T_{θ₀})` (`weakConv_mul_infDist`, with `convex_monotoneLpAlong`).
* `not_isLinearOn_infDist_monotoneLpAlong` — (`T` linearly ordered) the derivative `d(·, Λ_S)`
  is not linear as soon as some `ℓ ∈ S` is nonzero and `ν` charges both a lower set and its
  complement.
* `limsup_rejection_local_le_monotoneLpAlong` — local size control of the test with the
  bootstrap critical value built from (43) (Section 4.2.2), from
  `limsup_rejection_local_le_projection`, with the law of `d(G₀, Λ_S)` at a lineality point; at
  a general `θ₀ ∈ Λ_S` the result is `limsup_rejection_local_le_projection` with
  `convex_monotoneLpAlong`, with the law of `d(G₀, T_{θ₀})`. A vector-valued non-vacuity
  instance with every hypothesis discharged (`L²([1/4, 3/4]; ℝ²)`, a Gaussian sample with
  one-dimensional noise along a single direction `u`, the Efron bootstrap, a local null path) is
  `limsup_rejection_local_coordMonotoneLp_efron` in
  `Literature/FangSantosMonotoneVectorLocal.lean`; along `u` the test coincides with the scalar
  problem, so it does not exhibit a genuinely multivariate limit.
* Non-vacuity: `weakConv_mul_infDist_coordMonotoneLp_example` — `T = [1/4, 3/4]` with Lebesgue
  measure, `E = ℝ²`, the first coordinate restricted to be nondecreasing and the second
  unrestricted, `θ₀ = (0, 1{τ ≤ 1/2})` (a non-constant function in the lineality space),
  `θ̂_n = θ₀ + (n + 1)⁻¹ x (1{τ ≤ 1/2}, 0)` with `x ∼ N(0, 1)`: every hypothesis is discharged,
  the limit `max{x, 0} · d(u, Λ)` is non-degenerate with an atom of mass `1/2` at `0`, and the
  derivative is not linear.

## Generality and deviations

* `ν` is any finite measure (`SFinite` suffices for the set-theoretic results) and `E` any real
  inner product space; `S` is arbitrary. As for `monotoneLp`, membership is defined through
  almost every ordered pair; every class with a representative `g` such that `ℓ ∘ g` is
  nondecreasing for `ℓ ∈ S` belongs to `Λ_S` (`mem_monotoneLpAlong_of_ae_eq`); the converse is
  not formalized.
* The weak convergence in `H` of the estimator (Escanciano and Zhu (2013) in the paper) is the
  hypothesis Assumption 2 of the theorems, not a literature `Prop`.
* Probabilities are outer probabilities; no measurability of the estimators is assumed.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

section Sets

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [Preorder T]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set (StrongDual ℝ E)}

variable (ν) in
/-- The classes in `L²(T, ν; E)` that are nondecreasing along every functional `ℓ ∈ S`:
`ℓ(θ(s)) ≤ ℓ(θ(t))` for `(ν ⊗ ν)`-almost every pair `s ≤ t` (a monotonicity null in the
setting of Fang and Santos (2019), Example 4.3, p. 400). -/
def monotoneLpAlong (S : Set (StrongDual ℝ E)) : Set (Lp E 2 ν) :=
  {θ | ∀ ℓ ∈ S, ∀ᵐ q ∂(ν.prod ν), q.1 ≤ q.2 → ℓ (θ q.1) ≤ ℓ (θ q.2)}

/-- A class with a representative `g` such that every `ℓ ∘ g`, `ℓ ∈ S`, is nondecreasing belongs
to `Λ_S`. -/
theorem mem_monotoneLpAlong_of_ae_eq [SFinite ν] {θ : Lp E 2 ν} {g : T → E}
    (hg : ∀ ℓ ∈ S, Monotone fun t => ℓ (g t)) (h : θ =ᵐ[ν] g) : θ ∈ monotoneLpAlong ν S := by
  intro ℓ hℓ
  filter_upwards [ae_prod_fst_and_snd h] with q hq hle
  rw [hq.1, hq.2]
  exact hg ℓ hℓ hle

theorem const_mem_monotoneLpAlong [SFinite ν] [IsFiniteMeasure ν] (c : E) :
    Lp.const 2 ν c ∈ monotoneLpAlong ν S :=
  mem_monotoneLpAlong_of_ae_eq (g := fun _ => c) (fun _ _ => monotone_const)
    (Lp.coeFn_const 2 ν c)

theorem add_mem_monotoneLpAlong [SFinite ν] {θ₁ θ₂ : Lp E 2 ν}
    (h₁ : θ₁ ∈ monotoneLpAlong ν S) (h₂ : θ₂ ∈ monotoneLpAlong ν S) :
    θ₁ + θ₂ ∈ monotoneLpAlong ν S := by
  intro ℓ hℓ
  filter_upwards [h₁ ℓ hℓ, h₂ ℓ hℓ, ae_prod_fst_and_snd (Lp.coeFn_add θ₁ θ₂)]
    with q hq₁ hq₂ hq hle
  rw [hq.1, hq.2, Pi.add_apply, Pi.add_apply, map_add, map_add]
  exact add_le_add (hq₁ hle) (hq₂ hle)

theorem smul_mem_monotoneLpAlong [SFinite ν] {a : ℝ} (ha : 0 ≤ a) {θ : Lp E 2 ν}
    (h : θ ∈ monotoneLpAlong ν S) : a • θ ∈ monotoneLpAlong ν S := by
  intro ℓ hℓ
  filter_upwards [h ℓ hℓ, ae_prod_fst_and_snd (Lp.coeFn_smul a θ)] with q hq hq' hle
  rw [hq'.1, hq'.2, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hq hle) ha

theorem convex_monotoneLpAlong [SFinite ν] : Convex ℝ (monotoneLpAlong ν S) :=
  fun _ hx _ hy _ _ ha hb _ =>
    add_mem_monotoneLpAlong (smul_mem_monotoneLpAlong ha hx) (smul_mem_monotoneLpAlong hb hy)

/-- `Λ_S` is closed in `L²` for every set `S` of functionals: an `L²`-limit has an a.e.
convergent subsequence, and each `ℓ` is continuous. -/
theorem isClosed_monotoneLpAlong [SFinite ν] : IsClosed (monotoneLpAlong ν S) := by
  refine IsSeqClosed.isClosed fun θs θ hθs hlim => ?_
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  intro ℓ hℓ
  have hall : ∀ᵐ q ∂(ν.prod ν), ∀ i, q.1 ≤ q.2 → ℓ (θs (ns i) q.1) ≤ ℓ (θs (ns i) q.2) :=
    ae_all_iff.2 fun i => hθs (ns i) ℓ hℓ
  filter_upwards [hall, ae_prod_fst_and_snd hns] with q hq hq' hle
  exact le_of_tendsto_of_tendsto' ((ℓ.continuous.tendsto _).comp hq'.1)
    ((ℓ.continuous.tendsto _).comp hq'.2) fun i => hq i hle

/-- **The tangent cone (40) at a lineality point**: if `θ₀` and `−θ₀` belong to `Λ_S`, then
`T_{θ₀} = Λ_S`. -/
theorem convexTangentCone_monotoneLpAlong [SFinite ν] {θ₀ : Lp E 2 ν}
    (hθ₀ : θ₀ ∈ monotoneLpAlong ν S) (hneg : -θ₀ ∈ monotoneLpAlong ν S) :
    convexTangentCone (monotoneLpAlong ν S) θ₀ = monotoneLpAlong ν S := by
  have hadd : ∀ x ∈ monotoneLpAlong ν S, ∀ y ∈ monotoneLpAlong ν S,
      x + y ∈ monotoneLpAlong ν S := fun _ hx _ hy => add_mem_monotoneLpAlong hx hy
  have hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ monotoneLpAlong ν S, a • x ∈ monotoneLpAlong ν S :=
    fun _ ha _ hx => smul_mem_monotoneLpAlong ha hx
  have h := convexTangentCone_eq_closure_of_cone hadd hsmul hθ₀ hneg
  rw [h, isClosed_monotoneLpAlong.closure_eq]

/-- A class with a representative `g` such that every `ℓ ∘ g`, `ℓ ∈ S`, is constant lies in the
lineality space of `Λ_S`: both `θ` and `−θ` belong to `Λ_S`. -/
theorem mem_and_neg_mem_monotoneLpAlong_of_ae_eq [SFinite ν] {θ : Lp E 2 ν} {g : T → E}
    (hg : ∀ ℓ ∈ S, ∀ s t, ℓ (g s) = ℓ (g t)) (h : θ =ᵐ[ν] g) :
    θ ∈ monotoneLpAlong ν S ∧ -θ ∈ monotoneLpAlong ν S := by
  refine ⟨mem_monotoneLpAlong_of_ae_eq (fun ℓ hℓ s t _ => (hg ℓ hℓ s t).le) h, ?_⟩
  refine mem_monotoneLpAlong_of_ae_eq (g := -g) (fun ℓ hℓ s t _ => ?_) ?_
  · simp only [Pi.neg_apply, map_neg, neg_le_neg_iff]
    exact (hg ℓ hℓ t s).le
  · filter_upwards [Lp.coeFn_neg θ, h] with s hs hs'
    rw [hs, Pi.neg_apply, Pi.neg_apply, hs']

/-- For a lower set `A` and a vector `e` with `ℓ e ≥ 0` for all `ℓ ∈ S`, the class of
`−e 1_A` belongs to `Λ_S`. -/
theorem neg_indicatorConstLp_mem_monotoneLpAlong [SFinite ν] {A : Set T} (hA : MeasurableSet A)
    (hAf : ν A ≠ ∞) (hlow : IsLowerSet A) {e : E} (he : ∀ ℓ ∈ S, 0 ≤ ℓ e) :
    -indicatorConstLp 2 hA hAf e ∈ monotoneLpAlong ν S := by
  refine mem_monotoneLpAlong_of_ae_eq (g := fun s => -A.indicator (fun _ => e) s)
    (fun ℓ hℓ s t hst => ?_) ?_
  · simp only [map_neg, neg_le_neg_iff]
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht, indicator_of_mem (hlow hst ht)]
    · rw [indicator_of_notMem ht, map_zero]
      by_cases hs : s ∈ A
      · rw [indicator_of_mem hs]; exact he ℓ hℓ
      · rw [indicator_of_notMem hs, map_zero]
  · filter_upwards [Lp.coeFn_neg (indicatorConstLp 2 hA hAf e),
      indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hA) (hμs := hAf) (c := e)]
      with s hs hs'
    rw [hs, Pi.neg_apply, hs']

/-- For a lower set `A` of a linearly ordered `T` with `ν A ≠ 0` and `ν Aᶜ ≠ 0`, and a vector
`e` with `ℓ e > 0` for some `ℓ ∈ S`, the class of `e 1_A` does not belong to `Λ_S`. -/
theorem indicatorConstLp_notMem_monotoneLpAlong {T : Type*} [MeasurableSpace T] [LinearOrder T]
    {ν : Measure T} [SFinite ν] {A : Set T} (hA : MeasurableSet A) (hAf : ν A ≠ ∞)
    (hlow : IsLowerSet A) (hA0 : ν A ≠ 0) (hAc : ν Aᶜ ≠ 0) {e : E} {ℓ : StrongDual ℝ E}
    (hℓ : ℓ ∈ S) (he : 0 < ℓ e) :
    indicatorConstLp 2 hA hAf e ∉ monotoneLpAlong ν S := by
  intro hmem
  have hcoe := ae_prod_fst_and_snd
    (indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hA) (hμs := hAf) (c := e))
  have hbad : ∀ᵐ q ∂(ν.prod ν), q ∉ A ×ˢ Aᶜ := by
    filter_upwards [hmem ℓ hℓ, hcoe] with q hq hq' hqA
    obtain ⟨h1, h2⟩ := hqA
    have hle : q.1 ≤ q.2 := by
      by_contra hlt
      exact h2 (hlow (le_of_not_ge hlt) h1)
    have := hq hle
    rw [hq'.1, hq'.2, indicator_of_mem h1, indicator_of_notMem h2, map_zero] at this
    linarith
  have h0 : (ν.prod ν) (A ×ˢ Aᶜ) = 0 := measure_eq_zero_iff_ae_notMem.2 hbad
  rw [Measure.prod_prod] at h0
  exact (mul_ne_zero hA0 hAc) h0

/-- The derivative `d(·, Λ_S)` of the test at a lineality point is not linear as soon as some
`ℓ ∈ S` is positive at some `e` and `ν` charges a lower set and its complement. -/
theorem not_isLinearOn_infDist_monotoneLpAlong {T : Type*} [MeasurableSpace T] [LinearOrder T]
    {ν : Measure T} [IsFiniteMeasure ν] {A : Set T} (hA : MeasurableSet A)
    (hlow : IsLowerSet A) (hA0 : ν A ≠ 0) (hAc : ν Aᶜ ≠ 0) {e : E} {ℓ : StrongDual ℝ E}
    (hℓ : ℓ ∈ S) (he : 0 < ℓ e) :
    ¬ IsLinearOn (fun h => infDist h (monotoneLpAlong ν S)) univ :=
  not_isLinearOn_infDist isClosed_monotoneLpAlong ⟨_, const_mem_monotoneLpAlong 0⟩
    (indicatorConstLp_notMem_monotoneLpAlong hA (measure_ne_top ν A) hlow hA0 hAc hℓ he)

end Sets

section Coordinates

variable {T : Type*} [MeasurableSpace T] [Preorder T] {d : ℕ}

variable (ν : Measure T) in
/-- The classes in `L²(T, ν; ℝ^d)` whose coordinates in `J` are nondecreasing (in the setting of
Example 4.3 of Fang and Santos (2019); the remaining coordinates are unrestricted). -/
noncomputable def coordMonotoneLp (J : Set (Fin d)) : Set (Lp (EuclideanSpace ℝ (Fin d)) 2 ν) :=
  monotoneLpAlong ν ((fun j => (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))))
    '' J)

theorem mem_coordMonotoneLp_iff {ν : Measure T} {J : Set (Fin d)}
    {θ : Lp (EuclideanSpace ℝ (Fin d)) 2 ν} :
    θ ∈ coordMonotoneLp ν J ↔
      ∀ j ∈ J, ∀ᵐ q ∂(ν.prod ν), q.1 ≤ q.2 → θ q.1 j ≤ θ q.2 j := by
  simp only [coordMonotoneLp, monotoneLpAlong, mem_ofPred_eq, forall_mem_image]
  rfl

end Coordinates

section Tests

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν] [Preorder T]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set (StrongDual ℝ E)}
  [MeasurableSpace (Lp E 2 ν)] [BorelSpace (Lp E 2 ν)]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Example 4.3 with Proposition 4.1** (Fang and Santos (2019), p. 400, display (42)), test of
monotonicity of a vector-valued function along the functionals `S`: if `θ₀` lies in the
lineality space of `Λ_S` (`θ₀, −θ₀ ∈ Λ_S`; the least favourable null points, e.g. the restricted
coordinates flat), `r_n → ∞` and `r_n(θ̂_n − θ₀) ⇝ G₀ ∼ L` in `H = L²(T, ν; E)` with `L` tight
(Assumption 2), then `r_n d(θ̂_n, Λ_S) ⇝ d(G₀, Λ_S)`. -/
theorem weakConv_mul_infDist_monotoneLpAlong {θ₀ : Lp E 2 ν}
    (hθ₀ : θ₀ ∈ monotoneLpAlong ν S) (hneg : -θ₀ ∈ monotoneLpAlong ν S) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → Lp E 2 ν} {L : Measure (Lp E 2 ν)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (Lp E 2 ν), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    WeakConv μ (fun n ω => r n * infDist (θh n ω) (monotoneLpAlong ν S)) atTop
      (L.map fun h => infDist h (monotoneLpAlong ν S)) := by
  have h := (weakConv_mul_infDist (D := Lp E 2 ν) (Λ := monotoneLpAlong ν S) (μ := μ)
    convex_monotoneLpAlong hθ₀ hr hconv hLt).2
  rwa [convexTangentCone_monotoneLpAlong hθ₀ hneg] at h

/-- **Local size control of the vector-valued monotonicity test** (Fang and Santos (2019),
Example 4.3 with Section 4.2.2, pp. 400–402): at a lineality point `θ₀` of `Λ_S`, under local
laws `μ_n` with local parameters `θ_n ∈ Λ_S` (the null), `r_n(θ_n − θ₀) → θ'` and
`r_n(θ̂_n − θ_n) ⇝ G₀ ∼ L` with `L` tight, bootstrap draws `G*_n` consistent for `L`
(Assumption 3 (ii)) and the critical value `ĉ_n`, the conditional `1 − α` quantile of
`φ̂'_n(G*_n)` with the estimator (43) centred at any `θ̃_n` with
`‖θ̂_n − θ̃_n‖ ≤ ‖θ̂_n − θ₀‖` (e.g. `Π_Λ θ̂_n`) and `κ_n → ∞`, `κ_n/r_n → 0`, the rejection
probability satisfies `limsup P*(r_n d(θ̂_n, Λ_S) > ĉ_n) ≤ α`, provided the cdf of
`d(G₀, Λ_S)` is continuous at, and strictly increasing through `1 − α` at, `c`. At a general
`θ₀ ∈ Λ_S` (not a lineality point) use `limsup_rejection_local_le_projection` with
`convex_monotoneLpAlong`; the law is then that of `d(G₀, T_{θ₀})`. -/
theorem limsup_rejection_local_le_monotoneLpAlong {θ₀ : Lp E 2 ν}
    (hθ₀ : θ₀ ∈ monotoneLpAlong ν S) (hneg : -θ₀ ∈ monotoneLpAlong ν S) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θs : ℕ → Lp E 2 ν}
    (hnull : ∀ᶠ n in atTop, θs n ∈ monotoneLpAlong ν S)
    {θ' : Lp E 2 ν} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → Lp E 2 ν} {L : Measure (Lp E 2 ν)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hLt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {θc : ∀ n, Ω n → Lp E 2 ν} (hnear : ∀ n ω, ‖θh n ω - θc n ω‖ ≤ ‖θh n ω - θ₀‖)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0))
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → Lp E 2 ν}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0)) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε →
      (L.map fun h => infDist h (monotoneLpAlong ν S)).real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map fun h => infDist h (monotoneLpAlong ν S)).real (Iic (c + ε)))
    (hcont : (L.map fun h => infDist h (monotoneLpAlong ν S)) {c} = 0) :
    limsup (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w =>
        projDerivEst (monotoneLpAlong ν S) (r n) (κ n) (θc n ω) (Gs n ω w)).real (Iic x))
        (1 - α) < r n * infDist (θh n ω) (monotoneLpAlong ν S)}) atTop ≤ ENNReal.ofReal α := by
  have hT := convexTangentCone_monotoneLpAlong hθ₀ hneg
  refine limsup_rejection_local_le_projection (D := Lp E 2 ν) (Λ := monotoneLpAlong ν S)
    (μ := μ) (α := α) (c := c) convex_monotoneLpAlong hθ₀ hr
    (hnull.mono fun _ hn => subset_closure hn) hlim hconv hLt hnear hκ hκr hGm hboot ?_ ?_
  · rw [hT]; exact hq
  · rw [hT]; exact hcont

end Tests

section Example

/-- The restriction set of the example: the first coordinate is nondecreasing. -/
private noncomputable abbrev cmExSet : Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (fun j => (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) '' {0}

private theorem proj_e2_zero_nonneg :
    ∀ ℓ ∈ cmExSet, 0 ≤ ℓ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rintro ℓ ⟨j, hj, rfl⟩
  rw [mem_singleton_iff] at hj
  subst hj
  simp

private theorem proj_e2_zero_pos : 0 < (EuclideanSpace.proj (0 : Fin 2) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  simp

/-- The limit computation behind the example, in any normed space: for a convex cone `M`, a
point `θ₀ ∈ M` with `T_{θ₀} = M` and a direction `u` with `−u ∈ M`, the statistic
`(n + 1) d(θ₀ + (n + 1)⁻¹ x u, M)` with `x ∼ N(0, 1)` converges to `max{x, 0} d(u, M)`. -/
private theorem weakConv_mul_infDist_smul_aux {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D] {M : Set D} (hM : Convex ℝ M)
    (hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ M, a • x ∈ M) {θ₀ u : D} (hθ₀ : θ₀ ∈ M)
    (hT : convexTangentCone M θ₀ = M) (hneg : -u ∈ M) :
    WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) * infDist (θ₀ + ((n : ℝ) + 1)⁻¹ • (x • u)) M) atTop
      ((gaussianReal 0 1).map fun x => max x 0 * infDist u M) := by
  set f : ℝ → D := fun x => x • u with hf
  have hfc : Continuous f := continuous_id.smul continuous_const
  have hX : ∀ (n : ℕ) (x : ℝ), ((n : ℝ) + 1) • ((θ₀ + ((n : ℝ) + 1)⁻¹ • (x • u)) - θ₀) = f x := by
    intro n x
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hconv : WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) • ((θ₀ + ((n : ℝ) + 1)⁻¹ • (x • u)) - θ₀)) atTop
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
  have h := (weakConv_mul_infDist (μ := fun _ : ℕ => gaussianReal 0 1) hM hθ₀
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hconv hLt).2
  rw [hT] at h
  have hlaw : ((gaussianReal 0 1).map f).map (fun h => infDist h M) =
      (gaussianReal 0 1).map fun x => max x 0 * infDist u M := by
    rw [Measure.map_map (continuous_infDist_pt _).measurable hfc.measurable]
    congr 1
    funext x
    simp only [Function.comp_apply, hf]
    rcases lt_or_ge 0 x with hx | hx
    · rw [infDist_smul_of_cone hsm hx, max_eq_left hx.le]
    · rw [max_eq_right hx, zero_mul]
      refine infDist_zero_of_mem ?_
      have e : x • u = (-x) • -u := by rw [smul_neg, neg_smul, neg_neg]
      rw [e]
      exact hsm _ (by linarith) _ hneg
  rwa [hlaw] at h

/-- The direction `u = (1{τ ≤ 1/2}, 0)` of the example, in `L²([1/4, 3/4]; ℝ²)`. -/
noncomputable def coordMonoExampleDir : Lp (EuclideanSpace ℝ (Fin 2)) 2 (lebesgueIcc (1 / 4)) :=
  indicatorConstLp 2 (measurableSet_lowerHalfIcc (1 / 4)) (measure_ne_top _ _)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- The true function `θ₀ = (0, 1{τ ≤ 1/2})` of the example, in `L²([1/4, 3/4]; ℝ²)`. -/
noncomputable def coordMonoExampleCentre :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 (lebesgueIcc (1 / 4)) :=
  indicatorConstLp 2 (measurableSet_lowerHalfIcc (1 / 4)) (measure_ne_top _ _)
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- **Non-vacuity of `weakConv_mul_infDist_monotoneLpAlong`** (Example 4.3, `T = [1/4, 3/4]`
with Lebesgue measure, `E = ℝ²`): the null "the first coordinate is nondecreasing", the second
coordinate unrestricted (`coordMonotoneLp _ {0}`). Data `x ∼ N(0, 1)`; the true function
`θ₀ = (0, 1{τ ≤ 1/2})` (`coordMonoExampleCentre`) is not constant but lies in the lineality
space of the null set; `θ̂_n = θ₀ + (n + 1)⁻¹ x u` with `u = (1{τ ≤ 1/2}, 0)`
(`coordMonoExampleDir`, decreasing first coordinate); `r_n = n + 1`. Every hypothesis is
discharged, and `(n + 1) d(θ̂_n, Λ) ⇝ max{x, 0} d(u, Λ)` with `d(u, Λ) > 0`, a non-degenerate
limit with an atom of mass `1/2` at `0`; the derivative `d(·, Λ)` is not linear, and `θ₀` is
not constant. -/
theorem weakConv_mul_infDist_coordMonotoneLp_example
    [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (lebesgueIcc (1 / 4)))]
    [BorelSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (lebesgueIcc (1 / 4)))] :
    WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) * infDist
        (coordMonoExampleCentre + ((n : ℝ) + 1)⁻¹ • (x • coordMonoExampleDir))
        (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2))))
      atTop ((gaussianReal 0 1).map fun x => max x 0 * infDist coordMonoExampleDir
        (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)))) ∧
    0 < infDist coordMonoExampleDir
        (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2))) ∧
    ¬ IsLinearOn (fun h => infDist h
      (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)))) univ ∧
    coordMonoExampleCentre ∉
      constLpSubmodule (lebesgueIcc (1 / 4)) (EuclideanSpace ℝ (Fin 2)) := by
  rw [show coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)) =
    monotoneLpAlong (lebesgueIcc (1 / 4)) cmExSet from rfl]
  have hAm : MeasurableSet (lowerHalfIcc (1 / 4)) := measurableSet_lowerHalfIcc _
  have hA := comap_val_lowerHalfIcc_ne_zero (ε := 1 / 4) (by norm_num)
  have hlow := isLowerSet_lowerHalfIcc (1 / 4)
  have hfin : lebesgueIcc (1 / 4) (lowerHalfIcc (1 / 4)) ≠ ∞ := measure_ne_top _ _
  have hℓ0 :
      (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∈ cmExSet :=
    mem_image_of_mem _ (mem_singleton 0)
  have hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ monotoneLpAlong (lebesgueIcc (1 / 4)) cmExSet,
      a • x ∈ monotoneLpAlong (lebesgueIcc (1 / 4)) cmExSet :=
    fun _ ha _ hx => smul_mem_monotoneLpAlong ha hx
  -- `θ₀` is in the lineality space: its first coordinate is identically `0`
  have hlin := mem_and_neg_mem_monotoneLpAlong_of_ae_eq (ν := lebesgueIcc (1 / 4)) (S := cmExSet)
    (θ := coordMonoExampleCentre)
    (g := (lowerHalfIcc (1 / 4)).indicator fun _ => EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    (fun ℓ hℓ s t => by
      obtain ⟨j, hj, rfl⟩ := hℓ
      rw [mem_singleton_iff] at hj
      subst hj
      by_cases hs : s ∈ lowerHalfIcc (1 / 4) <;> by_cases ht : t ∈ lowerHalfIcc (1 / 4) <;>
        simp [hs, ht])
    (indicatorConstLp_coeFn (p := 2) (μ := lebesgueIcc (1 / 4)) (hs := hAm) (hμs := hfin)
      (c := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hnotmem : coordMonoExampleDir ∉ monotoneLpAlong (lebesgueIcc (1 / 4)) cmExSet :=
    indicatorConstLp_notMem_monotoneLpAlong (ν := lebesgueIcc (1 / 4)) (S := cmExSet)
      hAm hfin hlow hA.1 hA.2 hℓ0 proj_e2_zero_pos
  have hpos := (isClosed_monotoneLpAlong.notMem_iff_infDist_pos
    ⟨_, const_mem_monotoneLpAlong 0⟩).1 hnotmem
  have hnl := not_isLinearOn_infDist_monotoneLpAlong (ν := lebesgueIcc (1 / 4)) (S := cmExSet)
    hAm hlow hA.1 hA.2 hℓ0 proj_e2_zero_pos
  have hnc : coordMonoExampleCentre ∉
      constLpSubmodule (lebesgueIcc (1 / 4)) (EuclideanSpace ℝ (Fin 2)) :=
    indicatorConstLp_notMem_constLpSubmodule hAm hA.1 hA.2 (by simp)
  refine ⟨?_, hpos, hnl, hnc⟩
  have hneg : -coordMonoExampleDir ∈ monotoneLpAlong (lebesgueIcc (1 / 4)) cmExSet :=
    neg_indicatorConstLp_mem_monotoneLpAlong (ν := lebesgueIcc (1 / 4)) (S := cmExSet)
      hAm hfin hlow proj_e2_zero_nonneg
  have key := weakConv_mul_infDist_smul_aux
    (D := Lp (EuclideanSpace ℝ (Fin 2)) 2 (lebesgueIcc (1 / 4)))
    (M := monotoneLpAlong (lebesgueIcc (1 / 4)) cmExSet) (θ₀ := coordMonoExampleCentre)
    (u := coordMonoExampleDir) convex_monotoneLpAlong hsm hlin.1
    (convexTangentCone_monotoneLpAlong hlin.1 hlin.2) hneg
  exact key

end Example

end EmpiricalProcess
