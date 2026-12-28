/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.PermanenceGlivenkoCantelli
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.VC.HullsEntropy
import EmpiricalProcess.Bracketing.Monotone

/-!
# Symmetric convex hulls of Donsker classes (Theorem 2.10.3 (ii)) and the `ℓ¹` series class

van der Vaart and Wellner (2023), §2.10.1, Theorem 2.10.3 (ii) (p. 281), and §2.13.2, the class
`{∑ᵢ cᵢ fᵢ : ∑ᵢ |cᵢ| ≤ 1}` before Theorem 2.13.2 (p. 324).

## Main results

* `IsDonsker.of_seriesRep`: the library's general form. If `𝓗` is `P`-Donsker and every member
  `c` of `𝓒` is a pointwise convergent series `c = ∑ᵢ a(c, i) h(c, i)` with `h(c, i) ∈ 𝓗`,
  `∑ᵢ |a(c, i)| ≤ M` uniformly in `c`, and `Pc = ∑ᵢ a(c, i) P h(c, i)`, then `𝓒` is
  `P`-Donsker. Neither measurability nor integrability is used.
* `IsDonsker.seriesHullClass`: **Theorem 2.10.3 (ii)**: if `𝓕` is `P`-Donsker with integrable
  members, then `sconv_r 𝓕` (`seriesHullClass r P 𝓕`) is `P`-Donsker for every `r ≥ 1` (the book:
  `r = 2`). On a probability space `sconv_r 𝓕 ⊆ sconv₁ 𝓕` for `r ≥ 1`, so `r = 1` is the
  strongest case. `IsDonsker.sconv`: finite symmetric convex hulls.
  `IsDonsker.lpPointwiseClosure_sconv`: the closure `𝓕̄₂` of `sconv 𝓕` (Theorems 2.10.2 (ii) and
  2.10.3 (ii) combined), under the library's additional hypotheses of
  `IsDonsker.lpPointwiseClosure`: measurable `L₂(P)` members and an integrable envelope.
* `IsDonskerL2.seriesHullClass`, `IsDonskerL2.sconv`: the same for the `L₂(P)` form, with the
  library's additional hypotheses of measurable members and an integrable envelope (needed for
  the bridges between `IsDonskerL2` and `IsDonsker`).
* `pointwiseSeriesHull`, `IsDonsker.pointwiseSeriesHull`: series `∑ᵢ cᵢ fᵢ` with `∑ |cᵢ| ≤ 1`
  that converge only pointwise; the `L₁(P)` convergence required by `sconv₁ 𝓕` is automatic when
  `sup_{f ∈ 𝓕} P|f| < ∞` (`pointwiseSeriesHull_subset_seriesHullClass`).
* `l1SeriesClass`, `isDonsker_l1SeriesClass`: **the `ℓ¹` series class of §2.13.2** (p. 324):
  `{∑ᵢ cᵢ fᵢ : ∑ᵢ |cᵢ| ≤ 1, pointwise convergent}` is `P`-Donsker for measurable `fᵢ` with
  `∑ᵢ P fᵢ² < ∞` (Theorem 2.13.1 combined with Theorem 2.10.3). Non-vacuity:
  `isDonsker_l1SeriesClass_geometric` (`fᵢ = rⁱ g`, `|r| < 1`, a one-dimensional segment) and
  `isDonsker_l1SeriesClass_dyadic` (`fᵢ = 2⁻ⁱ 1_{Aᵢ}` for measurable sets `Aᵢ`).
* `signedCdfClass`, `isDonsker_signedCdfClass`: **Example 2.10.4** (p. 282) for `k = 1`: the
  distribution functions `x ↦ μ(−∞, x]` of signed measures with `|μ|(ℝ) ≤ 1` form a universally
  Donsker class; they lie in `sconv monotoneUnitClass` (nondecreasing or nonincreasing functions
  `ℝ → [0, 1]`; `signedCdfClass_subset_sconv`).

## Proof (deviation from the book)

The book's proof of Theorem 2.10.3 (ii) constructs the limit on `sconv 𝓕` from a series
representation of the Brownian bridge (Problem 2.10.1) and transfers the convergence through the
almost sure representation theorem (Theorem 1.10.4). The library uses only the continuous
mapping theorem: a representation `c = ∑ᵢ a(c, i) h(c, i)` is chosen for each member `c`, and
`z ↦ (c ↦ ∑ᵢ a(c, i) z(h(c, i)))` is a Lipschitz map `ℓ^∞(𝓗) → ℓ^∞(𝓒)` (`lInfSeriesComb`) that
sends `𝔾ₙ` on `𝓗` to `𝔾ₙ` on `𝓒` at every sample, because `𝔾ₙ` is linear and passes through
pointwise convergent series whose means converge. The image of the limit is the limit on `𝓒`.
No Gaussian process, separability or measurability argument is needed.

## Deviations from the book (the library's own)

* `sconv_r 𝓕` is defined for every `r` (`seriesHullClass`); the result holds for every `r ≥ 1`,
  and only the convergence of the means is used. Integrability of the members of `𝓕` is
  assumed: the Bochner integral of a non-integrable function is `0`, and the book's `Pf` is then
  undefined.
* The `ℓ¹` series class: the book requires `∑ᵢ P fᵢ² < ∞`; pointwise finiteness of `{fᵢ}` (part of
  the definition of a Donsker class, p. 130) is an explicit hypothesis, as in the library's
  Theorem 2.13.1 (`isDonsker_range_of_summable`), where a counterexample shows it is not implied.
  Measurability of the `fᵢ` is inherited from that theorem.
* Example 2.10.4 is proved here for `k = 1`, with the Donsker property of the monotone class
  from bracketing (Theorem 2.7.9 and Theorem 2.5.6) in place of the book's closure of the convex
  hull of finitely discrete distribution functions and the VC class of cells. Every dimension is
  `isDonsker_signedDistributionClass` in `EmpiricalProcess.Statistics.SignedDistributionDonsker`.

## Not formalized

For the open items of §2.10 and §2.13 see
`EmpiricalProcess.Donsker.PermanenceGlivenkoCantelli` and `EmpiricalProcess.Donsker.Elliptical`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### A Lipschitz map `ℓ^∞(S) → ℓ^∞(T)` given by series -/

section SeriesMap

variable {S T : Type*}

/-- Bounded partial sums of `|aᵢ|` give summability of `|aᵢ|`. -/
theorem summable_abs_of_sum_range_abs_le {a : ℕ → ℝ} {M : ℝ}
    (hM : ∀ m, ∑ i ∈ Finset.range m, |a i| ≤ M) : Summable fun i => |a i| :=
  summable_of_sum_range_le (fun i => abs_nonneg (a i)) hM

/-- If `∑_{i<m} |aᵢ| ≤ M` for every `m` and `|bᵢ| ≤ B`, then `∑ᵢ aᵢ bᵢ` is summable. -/
theorem summable_mul_of_sum_range_abs_le {a b : ℕ → ℝ} {M B : ℝ}
    (hM : ∀ m, ∑ i ∈ Finset.range m, |a i| ≤ M) (hb : ∀ i, |b i| ≤ B) :
    Summable fun i => a i * b i :=
  Summable.of_norm_bounded ((summable_abs_of_sum_range_abs_le hM).mul_right B) fun i => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

/-- If `∑_{i<m} |aᵢ| ≤ M` for every `m` and `|bᵢ| ≤ B`, then `|∑ᵢ aᵢ bᵢ| ≤ M B`. -/
theorem abs_tsum_mul_le_of_sum_range_abs_le {a b : ℕ → ℝ} {M B : ℝ}
    (hM : ∀ m, ∑ i ∈ Finset.range m, |a i| ≤ M) (hb : ∀ i, |b i| ≤ B) :
    |∑' i, a i * b i| ≤ M * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hle : ∑' i, |a i| ≤ M := Real.tsum_le_of_sum_range_le (fun i => abs_nonneg _) hM
  have h := tsum_of_norm_bounded ((summable_abs_of_sum_range_abs_le hM).hasSum.mul_right B)
    (f := fun i => a i * b i) fun i => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right hle hB)

/-- The map `ℓ^∞(S) → ℓ^∞(T)`, `z ↦ (t ↦ ∑ᵢ a(t, i) z(h(t, i)))`, for coefficients with
`∑_{i<m} |a(t, i)| ≤ M` for every `t` and `m`. -/
noncomputable def lInfSeriesComb (a : T → ℕ → ℝ) (h : T → ℕ → S) {M : ℝ}
    (hM : ∀ t m, ∑ i ∈ Finset.range m, |a t i| ≤ M) (z : LInf S) : LInf T :=
  ⟨fun t => ∑' i, a t i * z (h t i), memℓp_infty_iff.2 ⟨M * ‖z‖, by
    rintro _ ⟨t, rfl⟩
    exact (Real.norm_eq_abs _).trans_le
      (abs_tsum_mul_le_of_sum_range_abs_le (hM t) fun i => abs_apply_le_norm z _)⟩⟩

@[simp] theorem lInfSeriesComb_apply (a : T → ℕ → ℝ) (h : T → ℕ → S) {M : ℝ}
    (hM : ∀ t m, ∑ i ∈ Finset.range m, |a t i| ≤ M) (z : LInf S) (t : T) :
    lInfSeriesComb a h hM z t = ∑' i, a t i * z (h t i) := rfl

/-- `lInfSeriesComb` is Lipschitz with constant `max(M, 0)`. -/
theorem lipschitzWith_lInfSeriesComb (a : T → ℕ → ℝ) (h : T → ℕ → S) {M : ℝ}
    (hM : ∀ t m, ∑ i ∈ Finset.range m, |a t i| ≤ M) :
    LipschitzWith (Real.toNNReal M) (lInfSeriesComb a h hM) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
    refine lp.norm_le_of_forall_le (mul_nonneg (le_max_right _ _) (norm_nonneg _)) fun t => ?_
    have hz := summable_mul_of_sum_range_abs_le (hM t) fun i => abs_apply_le_norm z (h t i)
    have hw := summable_mul_of_sum_range_abs_le (hM t) fun i => abs_apply_le_norm w (h t i)
    have heq : (lInfSeriesComb a h hM z - lInfSeriesComb a h hM w) t =
        ∑' i, a t i * (z - w) (h t i) := by
      simp only [FunLike.coe_sub, Pi.sub_apply, lInfSeriesComb_apply, mul_sub]
      exact (hz.tsum_sub hw).symm
    rw [heq, Real.norm_eq_abs]
    exact (abs_tsum_mul_le_of_sum_range_abs_le (hM t) fun i =>
      abs_apply_le_norm (z - w) (h t i)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end SeriesMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### Donsker classes of series -/

/-- **Series of members of a Donsker class** (the library's general form behind Theorem 2.10.3
(ii), p. 281). Let `𝓗` be `P`-Donsker and let every member `c` of `𝓒` be the pointwise sum
`c(x) = ∑ᵢ a(c, i) h(c, i)(x)` (partial sums) of a series with `h(c, i) ∈ 𝓗` and
`∑_{i<m} |a(c, i)| ≤ M` for all `c` and `m`, whose means converge:
`Pc = ∑ᵢ a(c, i) P h(c, i)`. Then `𝓒` is `P`-Donsker. Proof: the continuous mapping theorem for
the Lipschitz map `lInfSeriesComb` (`IsDonsker.of_continuous_map`), which sends `𝔾ₙ` on `𝓗` to
`𝔾ₙ` on `𝓒` at every sample. -/
theorem IsDonsker.of_seriesRep {𝓗 𝓒 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓗)
    (a : 𝓒 → ℕ → ℝ) (h : 𝓒 → ℕ → 𝓗) {M : ℝ}
    (hM : ∀ c m, ∑ i ∈ Finset.range m, |a c i| ≤ M)
    (hpt : ∀ (c : 𝓒) x, Tendsto (fun m => ∑ i ∈ Finset.range m, a c i * (h c i : 𝒳 → ℝ) x)
      atTop (𝓝 ((c : 𝒳 → ℝ) x)))
    (hmean : ∀ c : 𝓒, Tendsto
      (fun m => ∑ i ∈ Finset.range m, a c i * ∫ x, (h c i : 𝒳 → ℝ) x ∂P) atTop
      (𝓝 (∫ x, (c : 𝒳 → ℝ) x ∂P))) :
    IsDonsker P 𝓒 := by
  refine hD.of_continuous_map (lipschitzWith_lInfSeriesComb a h hM).continuous
    fun n y z hz c => ?_
  rw [lInfSeriesComb_apply]
  have hs : Summable fun i => a c i * z (h c i) :=
    summable_mul_of_sum_range_abs_le (hM c) fun i => abs_apply_le_norm z _
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
  have hrw : ∀ m, ∑ i ∈ Finset.range m, a c i * z (h c i) =
      (Real.sqrt n)⁻¹ * ∑ j, ((∑ i ∈ Finset.range m, a c i * (h c i : 𝒳 → ℝ) (y j)) -
        ∑ i ∈ Finset.range m, a c i * ∫ x, (h c i : 𝒳 → ℝ) x ∂P) := by
    intro m
    simp only [hz, empProc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hrw]
  exact ((tendsto_finsetSum _ fun j _ => (hpt c (y j)).sub (hmean c)).const_mul _)

omit [IsProbabilityMeasure P] in
/-- Finiteness of the homogeneous seminorm passes to limits, even for `p = 0` on
infinite measure spaces. In that case it only expresses a.e. strong measurability. -/
theorem eLpNorm_lt_top_of_tendsto_eLpNorm_sub {p : ℝ≥0∞} {F : ℕ → 𝒳 → ℝ} {g : 𝒳 → ℝ}
    (hF : ∀ m, eLpNorm (F m) p P < ∞)
    (hL : Tendsto (fun m => eLpNorm (F m - g) p P) atTop (𝓝 0)) : eLpNorm g p P < ∞ := by
  obtain ⟨m, hm⟩ := (hL.eventually (gt_mem_nhds zero_lt_one)).exists
  have hd : eLpNorm (F m - g) p P < ∞ := hm.trans ENNReal.one_lt_top
  have h := (eLpNorm_sub_le' (μ := P) (f := F m) (g := F m - g) p).trans_lt
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p) (ENNReal.add_lt_top.2 ⟨hF m, hd⟩))
  rwa [sub_sub_cancel] at h

omit [IsProbabilityMeasure P] in
/-- Convergence of the inhomogeneous seminorm preserves `MemLp` for every exponent
and measure, including the finite-support-measure condition at `p = 0`. -/
theorem memLp_of_tendsto_inhmgELpNorm_sub {p : ℝ≥0∞} {F : ℕ → 𝒳 → ℝ} {g : 𝒳 → ℝ}
    (hF : ∀ m, MemLp (F m) p P)
    (hL : Tendsto (fun m => inhmgELpNorm (F m - g) p P) atTop (𝓝 0)) : MemLp g p P := by
  obtain ⟨m, hm⟩ := (hL.eventually (gt_mem_nhds zero_lt_one)).exists
  have hd : MemLp (F m - g) p P := memLp_iff.2 (hm.trans ENNReal.one_lt_top)
  have := (hF m).sub hd
  rwa [sub_sub_cancel] at this

omit [IsProbabilityMeasure P] in
/-- On a finite measure space, if `‖F_m − g‖_{P,p} → 0` with `F_m ∈ L_p(P)`,
then `g ∈ L_p(P)` for any `p`, including zero. -/
theorem memLp_of_tendsto_eLpNorm_sub [IsFiniteMeasure P] {p : ℝ≥0∞} {F : ℕ → 𝒳 → ℝ}
    {g : 𝒳 → ℝ} (hF : ∀ m, MemLp (F m) p P)
    (hL : Tendsto (fun m => eLpNorm (F m - g) p P) atTop (𝓝 0)) : MemLp g p P :=
  memLp_iff_eLpNorm_of_isFiniteMeasure.2
    (eLpNorm_lt_top_of_tendsto_eLpNorm_sub (fun m => (hF m).eLpNorm_lt_top) hL)

/-- `L_r(P)` convergence with `r ≥ 1` of integrable `F_m` to `g` gives
`∫ F_m dP → ∫ g dP` (and `g` is integrable, by `memLp_of_tendsto_eLpNorm_sub`). -/
theorem tendsto_integral_of_tendsto_eLpNorm_sub {r : ℝ≥0∞} (hr : 1 ≤ r)
    {F : ℕ → 𝒳 → ℝ} {g : 𝒳 → ℝ} (hF : ∀ m, Integrable (F m) P)
    (hL : Tendsto (fun m => eLpNorm (F m - g) r P) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, F m x ∂P) atTop (𝓝 (∫ x, g x ∂P)) := by
  have hL1 : Tendsto (fun m => eLpNorm (F m - g) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ => bot_le)
      fun m => eLpNorm_le_eLpNorm_of_exponent_le hr
  exact tendsto_integral_of_L1' g (Eventually.of_forall hF) hL1

/-! ### Theorem 2.10.3 (ii) -/

section ConvexHull

/-- **Theorem 2.10.3 (ii)** (vdV&W (2023), p. 281), for every `r ≥ 1` (the book: `r = 2`): if `𝓕`
is `P`-Donsker with integrable members, then `sconv_r 𝓕` (`seriesHullClass r P 𝓕`: sums
`∑ᵢ λᵢ fᵢ`, `fᵢ ∈ 𝓕`, `∑ |λᵢ| ≤ 1`, converging pointwise and in `L_r(P)`) is `P`-Donsker. Since
`sconv_r 𝓕 ⊆ sconv₁ 𝓕` on a probability space for `r ≥ 1`, the case `r = 1` is the strongest.
Integrability of the members is a library addition (the book's `Pf` must exist). The
proof is the continuous mapping theorem (`IsDonsker.of_seriesRep`), not the book's
Gaussian-series and almost-sure-representation argument. -/
theorem IsDonsker.seriesHullClass {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hint : ∀ f ∈ 𝓕, Integrable f P) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    IsDonsker P (seriesHullClass r P 𝓕) := by
  have hrep : ∀ g : EmpiricalProcess.seriesHullClass r P 𝓕, ∃ c : ℕ → ℝ, ∃ f : ℕ → 𝓕,
      (∀ m, ∑ i ∈ Finset.range m, |c i| ≤ 1) ∧
      (∀ x, Tendsto (fun m => ∑ i ∈ Finset.range m, c i * (f i : 𝒳 → ℝ) x) atTop
        (𝓝 ((g : 𝒳 → ℝ) x))) ∧
      Tendsto (fun m => eLpNorm ((fun x => ∑ i ∈ Finset.range m, c i * (f i : 𝒳 → ℝ) x) -
        (g : 𝒳 → ℝ)) r P) atTop (𝓝 0) := by
    rintro ⟨g, c, f, hf, hc, hpt, hL⟩
    exact ⟨c, fun i => ⟨f i, hf i⟩, hc, hpt, hL⟩
  choose c f hc hpt hL using hrep
  refine hD.of_seriesRep c f (M := 1) hc hpt fun g => ?_
  have hFi : ∀ m, Integrable (fun x => ∑ i ∈ Finset.range m, c g i * (f g i : 𝒳 → ℝ) x) P :=
    fun m => integrable_finsetSum _ fun i _ => (hint _ (f g i).2).const_mul _
  refine (tendsto_integral_of_tendsto_eLpNorm_sub hr hFi (hL g)).congr fun m => ?_
  rw [integral_finsetSum _ fun i _ => (hint _ (f g i).2).const_mul _]
  simp_rw [integral_const_mul]

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
/-- For a nonempty `𝓕`, finite symmetric convex combinations are series with eventually
vanishing terms, so `sconv 𝓕 ⊆ sconv_r 𝓕` for every `r`. -/
theorem sconv_subset_seriesHullClass [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} (hne : 𝓕.Nonempty)
    (r : ℝ≥0∞) (P : Measure 𝒳) : sconv 𝓕 ⊆ EmpiricalProcess.seriesHullClass r P 𝓕 := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne
  rintro _ ⟨m, a, f, hf, ha, rfl⟩
  set c : ℕ → ℝ := fun i => if h : i < m then a ⟨i, h⟩ else 0 with hcdef
  set f' : ℕ → 𝒳 → ℝ := fun i => if h : i < m then f ⟨i, h⟩ else f₀ with hf'def
  have hhead : ∀ x, ∑ i ∈ Finset.range m, c i * f' i x = ∑ i, (a i • f i) x := by
    intro x
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hcdef, hf'def, i.2]
  have heq : ∀ N, m ≤ N → ∀ x,
      ∑ i ∈ Finset.range N, c i * f' i x = (∑ i, a i • f i) x := by
    intro N hN x
    rw [← Finset.sum_range_add_sum_Ico _ hN, hhead, Finset.sum_apply]
    rw [Finset.sum_eq_zero (s := Finset.Ico m N) fun i hi => by
      simp [hcdef, not_lt.2 (Finset.mem_Ico.1 hi).1], add_zero]
  have hev : ∀ x, ∀ᶠ N in atTop,
      ∑ i ∈ Finset.range N, c i * f' i x = (∑ i, a i • f i) x := fun x =>
    eventually_atTop.2 ⟨m, fun N hN => heq N hN x⟩
  refine ⟨c, f', fun i => ?_, fun N => ?_, fun x => ?_, ?_⟩
  · by_cases h : i < m
    · simp [hf'def, h, hf]
    · simp [hf'def, h, hf₀]
  · calc ∑ i ∈ Finset.range N, |c i| ≤ ∑ i ∈ Finset.range (m + N), |c i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun i _ _ => abs_nonneg _
      _ = ∑ i, |a i| := by
          rw [Finset.sum_range_add, Finset.sum_range]
          rw [Finset.sum_eq_zero (s := Finset.range N) fun i _ => by simp [hcdef], add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hcdef, i.2]
      _ ≤ 1 := ha
  · exact tendsto_nhds_of_eventually_eq (hev x)
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    have : (fun x => ∑ i ∈ Finset.range N, c i * f' i x) - ∑ i, a i • f i = 0 := by
      funext x; simp only [Pi.sub_apply, Pi.zero_apply, heq N hN x, sub_self]
    rw [this, eLpNorm_zero]

/-- **Finite symmetric convex hulls of Donsker classes** (the finite-combination case of
Theorem 2.10.3 (ii), p. 281): if `𝓕` is `P`-Donsker with integrable members, so is `sconv 𝓕`. -/
theorem IsDonsker.sconv {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hint : ∀ f ∈ 𝓕, Integrable f P) : IsDonsker P (EmpiricalProcess.sconv 𝓕) := by
  rcases 𝓕.eq_empty_or_nonempty with h0 | hne
  · rw [h0, sconv_empty]
    exact isDonsker_singleton measurable_const (memLp_const 0)
  · exact (hD.seriesHullClass hint le_rfl).mono (sconv_subset_seriesHullClass hne 1 P)

omit [IsProbabilityMeasure P] in
/-- Members of `sconv 𝓕` are in `L_p(P)` when those of `𝓕` are. -/
theorem memLp_of_mem_sconv {p : ℝ≥0∞} {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : ∀ f ∈ 𝓕, MemLp f p P)
    {h : 𝒳 → ℝ} (hh : h ∈ sconv 𝓕) : MemLp h p P := by
  obtain ⟨m, a, f, hf, -, rfl⟩ := hh
  exact memLp_finsetSum' _ fun i _ => (h𝓕 _ (hf i)).const_smul (a i)

/-- **Theorems 2.10.2 (ii) and 2.10.3 (ii) combined** (p. 281): if `𝓕` is a `P`-Donsker class of
measurable `L₂(P)` functions with an integrable envelope, then the closure `𝓕̄₂` (pointwise and
`L₂(P)` limits of sequences) of `sconv 𝓕` is `P`-Donsker. It contains the book's `sconv₂ 𝓕`
(`seriesHullClass_subset_lpPointwiseClosure`). Measurability, `L₂(P)` members and the integrable
envelope are library additions, inherited from the library's Theorem 2.10.2 (ii) for `IsDonsker`
(`IsDonsker.lpPointwiseClosure`); the book assumes only that `𝓕` is Donsker. -/
theorem IsDonsker.lpPointwiseClosure_sconv {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonsker P (EmpiricalProcess.lpPointwiseClosure 2 P (EmpiricalProcess.sconv 𝓕)) := by
  have hne : Nonempty (EmpiricalProcess.sconv 𝓕) :=
    ⟨⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, by simp⟩⟩
  exact (hD.sconv fun f hf => (hf2 f hf).integrable one_le_two).lpPointwiseClosure
    (fun h hh => measurable_of_mem_sconv hFm hh) (fun h hh => memLp_of_mem_sconv hf2 hh)
    hGi.abs fun h hh z => abs_le_of_mem_sconv (fun x => abs_nonneg (G x))
      (fun g hg x => (hG g hg x).trans (le_abs_self _)) hh z

end ConvexHull

/-! ### Series that converge pointwise -/

section PointwiseSeries

omit [MeasurableSpace 𝒳] in
/-- The class of pointwise sums `∑ᵢ cᵢ fᵢ` (partial sums converging at every argument) with
`fᵢ ∈ 𝓕` and `∑ᵢ |cᵢ| ≤ 1`: `sconv_r 𝓕` (`seriesHullClass`) without the `L_r(P)` convergence. -/
def pointwiseSeriesHull (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  {g | ∃ c : ℕ → ℝ, ∃ f : ℕ → 𝒳 → ℝ, (∀ i, f i ∈ 𝓕) ∧
    (∀ m, ∑ i ∈ Finset.range m, |c i| ≤ 1) ∧
    ∀ x, Tendsto (fun m => ∑ i ∈ Finset.range m, c i * f i x) atTop (𝓝 (g x))}

omit [IsProbabilityMeasure P] in
theorem seriesHullClass_subset_pointwiseSeriesHull (r : ℝ≥0∞) (𝓕 : Set (𝒳 → ℝ)) :
    EmpiricalProcess.seriesHullClass r P 𝓕 ⊆ pointwiseSeriesHull 𝓕 := by
  rintro g ⟨c, f, hf, hc, hpt, -⟩
  exact ⟨c, f, hf, hc, hpt⟩

omit [MeasurableSpace 𝒳] in
/-- Members of `pointwiseSeriesHull 𝓕` are bounded by `|G|` for any envelope `G` of `𝓕`. -/
theorem abs_le_of_mem_pointwiseSeriesHull {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {g : 𝒳 → ℝ} (hg : g ∈ pointwiseSeriesHull 𝓕) (x : 𝒳) :
    |g x| ≤ |G x| := by
  obtain ⟨c, f, hf, hc, hpt⟩ := hg
  refine le_of_tendsto' ((continuous_abs.tendsto _).comp (hpt x)) fun m => ?_
  calc |∑ i ∈ Finset.range m, c i * f i x| ≤ ∑ i ∈ Finset.range m, |c i| * |G x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((hG _ (hf i) x).trans (le_abs_self _))
            (abs_nonneg _))
    _ = (∑ i ∈ Finset.range m, |c i|) * |G x| := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * |G x| := mul_le_mul_of_nonneg_right (hc m) (abs_nonneg _)
    _ = |G x| := one_mul _

omit [IsProbabilityMeasure P] in
/-- **Pointwise series of an `L₁(P)`-bounded class converge in `L₁(P)`**: if the members of `𝓕`
are almost everywhere strongly measurable with `P|f| ≤ B < ∞`, every pointwise convergent series
`∑ᵢ cᵢ fᵢ` with `∑ᵢ |cᵢ| ≤ 1` converges in `L₁(P)`, with tail bound `B ∑_{i ≥ m} |cᵢ|`. Hence
`pointwiseSeriesHull 𝓕 ⊆ sconv₁ 𝓕`. -/
theorem pointwiseSeriesHull_subset_seriesHullClass {𝓕 : Set (𝒳 → ℝ)}
    (hm : ∀ f ∈ 𝓕, AEStronglyMeasurable f P) {B : ℝ≥0∞} (hBt : B ≠ ∞)
    (hB : ∀ f ∈ 𝓕, eLpNorm f 1 P ≤ B) :
    pointwiseSeriesHull 𝓕 ⊆ EmpiricalProcess.seriesHullClass 1 P 𝓕 := by
  rintro g ⟨c, f, hf, hc, hpt⟩
  refine ⟨c, f, hf, hc, hpt, ?_⟩
  set e : ℕ → ℝ≥0∞ := fun i => ‖c i‖ₑ with hedef
  have he : ∑' i, e i ≠ ∞ := by
    have hs := summable_abs_of_sum_range_abs_le hc
    simp only [hedef, Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  -- the tail bound at every point
  have htail : ∀ m x, ‖(∑ i ∈ Finset.range m, c i * f i x) - g x‖ₑ ≤
      ∑' k, e (k + m) * ‖f (k + m) x‖ₑ := by
    intro m x
    have hlim : Tendsto (fun N => ‖(∑ i ∈ Finset.range m, c i * f i x) -
        ∑ i ∈ Finset.range (m + N), c i * f i x‖ₑ) atTop
        (𝓝 ‖(∑ i ∈ Finset.range m, c i * f i x) - g x‖ₑ) :=
      (continuous_eNorm.tendsto _).comp
        (tendsto_const_nhds.sub ((hpt x).comp
          (tendsto_atTop_mono (fun N => Nat.le_add_left N m) tendsto_id)))
    refine le_of_tendsto' hlim fun N => ?_
    rw [Finset.sum_range_add, sub_add_cancel_left (a := ∑ i ∈ Finset.range m, c i * f i x),
      eNorm_neg]
    calc ‖∑ k ∈ Finset.range N, c (m + k) * f (m + k) x‖ₑ
        ≤ ∑ k ∈ Finset.range N, ‖c (m + k) * f (m + k) x‖ₑ := eNorm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, e (k + m) * ‖f (k + m) x‖ₑ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [eNorm_mul, add_comm k m]
      _ ≤ ∑' k, e (k + m) * ‖f (k + m) x‖ₑ := sum_le_tsum _
  have hbound : ∀ m, eLpNorm ((fun x => ∑ i ∈ Finset.range m, c i * f i x) - g) 1 P ≤
      (∑' k, e (k + m)) * B := by
    intro m
    have hgm : AEStronglyMeasurable g P :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun m => Finset.aestronglyMeasurable_fun_sum _
        fun i _ => (hm (f i) (hf i)).const_mul (c i)) (ae_of_all _ hpt)
    rw [eLpNorm_one_eq_lintegral_eNorm ((Finset.aestronglyMeasurable_fun_sum _
      fun i _ => (hm (f i) (hf i)).const_mul (c i)).sub hgm)]
    calc ∫⁻ x, ‖((fun x => ∑ i ∈ Finset.range m, c i * f i x) - g) x‖ₑ ∂P
        ≤ ∫⁻ x, ∑' k, e (k + m) * ‖f (k + m) x‖ₑ ∂P := lintegral_mono fun x => htail m x
      _ = ∑' k, ∫⁻ x, e (k + m) * ‖f (k + m) x‖ₑ ∂P :=
          lintegral_tsum fun k => (hm (f (k + m)) (hf (k + m))).aemeasurable.eNorm.const_mul _
      _ = ∑' k, e (k + m) * ∫⁻ x, ‖f (k + m) x‖ₑ ∂P := by
          congr 1; funext k
          exact lintegral_const_mul'' _ (hm (f (k + m)) (hf (k + m))).aemeasurable.eNorm
      _ ≤ ∑' k, e (k + m) * B := tsum_le_tsum fun k => by
          gcongr
          rw [← eLpNorm_one_eq_lintegral_eNorm (hm (f (k + m)) (hf (k + m)))]
          exact hB _ (hf _)
      _ = (∑' k, e (k + m)) * B := ENNReal.tsum_mul_right
  have hlim : Tendsto (fun m => (∑' k, e (k + m)) * B) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_sum_nat_add e he) (Or.inr hBt)
    rwa [zero_mul] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    hbound

/-- **Pointwise series hull of a Donsker class**: if `𝓕` is `P`-Donsker with integrable members
and `sup_{f ∈ 𝓕} P|f| < ∞`, then the pointwise sums `∑ᵢ cᵢ fᵢ` with `fᵢ ∈ 𝓕`, `∑ᵢ |cᵢ| ≤ 1`, form a
`P`-Donsker class (Theorem 2.10.3 (ii), p. 281, with `pointwiseSeriesHull_subset_seriesHullClass`;
no `L_r(P)` convergence of the series is assumed). -/
theorem IsDonsker.pointwiseSeriesHull {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hint : ∀ f ∈ 𝓕, Integrable f P) {B : ℝ≥0∞} (hBt : B ≠ ∞)
    (hB : ∀ f ∈ 𝓕, eLpNorm f 1 P ≤ B) : IsDonsker P (EmpiricalProcess.pointwiseSeriesHull 𝓕) :=
  (hD.seriesHullClass hint le_rfl).mono
    (pointwiseSeriesHull_subset_seriesHullClass (fun f hf => (hint f hf).aestronglyMeasurable)
      hBt hB)

end PointwiseSeries

/-! ### The `L₂(P)` form -/

section L2Form

/-- **Theorem 2.10.3 (ii)** (p. 281) for the `L₂(P)` form: if `𝓕` satisfies `IsDonskerL2`, has
measurable members and an integrable envelope `G`, then `sconv₂ 𝓕` satisfies `IsDonskerL2`. The
measurability and the envelope are library additions, needed by the bridges between
`IsDonskerL2` and `IsDonsker`. Proof:
`IsDonskerL2.isDonsker`, `IsDonsker.seriesHullClass` and `IsDonsker.isDonskerL2` (members of
`sconv₂ 𝓕` are measurable, in `L₂(P)`, and bounded by `|G|`). -/
theorem IsDonskerL2.seriesHullClass {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonskerL2 P (EmpiricalProcess.seriesHullClass 2 P 𝓕) := by
  rcases 𝓕.eq_empty_or_nonempty with h0 | hne
  · have : EmpiricalProcess.seriesHullClass 2 P 𝓕 = ∅ := by
      ext g
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨c, f, hf, -⟩
      have := hf 0
      rw [h0] at this
      exact this
    rw [this]; exact isDonskerL2_empty
  have : Nonempty 𝓕 := hne.to_subtype
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := hD.1
  have hD' := (hD.isDonsker hFm hGi hG).seriesHullClass
    (fun f hf => (hf2 f hf).integrable one_le_two) one_le_two
  refine hD'.isDonskerL2 (fun g hg => ?_) (fun g hg => ?_) (M := ∫ x, |G x| ∂P) fun g hg => ?_
  · obtain ⟨c, f, hf, -, hpt, -⟩ := hg
    exact measurable_of_tendsto_metrizable
      (fun m => Finset.measurable_sum _ fun i _ => (hFm _ (hf i)).const_mul _)
      (tendsto_pi_nhds.2 hpt)
  · obtain ⟨c, f, hf, -, hpt, hL⟩ := hg
    have hF2 : ∀ m, MemLp (fun x => ∑ i ∈ Finset.range m, c i * f i x) 2 P := fun m =>
      memLp_finsetSum _ fun i _ => (hf2 _ (hf i)).const_mul _
    exact memLp_of_tendsto_eLpNorm_sub hF2 hL
  · have hle := abs_le_of_mem_pointwiseSeriesHull hG
      (seriesHullClass_subset_pointwiseSeriesHull 2 𝓕 hg)
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hGi.abs (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hle x)

/-- **Finite symmetric convex hulls in the `L₂(P)` form**: if `𝓕` satisfies `IsDonskerL2`, has
measurable members and an integrable envelope, then `sconv 𝓕` satisfies `IsDonskerL2`. The
measurability and the envelope are library additions, as in `IsDonskerL2.seriesHullClass`. -/
theorem IsDonskerL2.sconv {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) : IsDonskerL2 P (EmpiricalProcess.sconv 𝓕) := by
  rcases 𝓕.eq_empty_or_nonempty with h0 | hne
  · rw [h0, sconv_empty]
    exact isDonskerL2_of_finite (finite_singleton 0) fun g hg => by
      rw [mem_singleton_iff.1 hg]; exact memLp_const 0
  · exact (hD.seriesHullClass hFm hGi hG).mono (sconv_subset_seriesHullClass hne 2 P)

end L2Form

/-! ### §2.13.2: the `ℓ¹` series class of a square-summable sequence -/

section L1Series

omit [MeasurableSpace 𝒳] in
/-- **The `ℓ¹` series class** of a sequence `fᵢ` (§2.13.2, p. 324): the pointwise limits `h` of
partial sums `∑_{i<N} cᵢ fᵢ` with `∑ᵢ |cᵢ| ≤ 1`. As in `ellipticalClass`, convergence of the series
is ordinary (partial sums). -/
def l1SeriesClass (f : ℕ → 𝒳 → ℝ) : Set (𝒳 → ℝ) :=
  {h | ∃ c : ℕ → ℝ, Summable (fun i => |c i|) ∧ ∑' i, |c i| ≤ 1 ∧
    ∀ x, Tendsto (fun N => ∑ i ∈ Finset.range N, c i * f i x) atTop (𝓝 (h x))}

omit [MeasurableSpace 𝒳] in
theorem l1SeriesClass_subset_pointwiseSeriesHull (f : ℕ → 𝒳 → ℝ) :
    l1SeriesClass f ⊆ pointwiseSeriesHull (range f) := by
  rintro h ⟨c, hs, hc, hpt⟩
  exact ⟨c, f, fun i => mem_range_self i,
    fun m => (hs.sum_le_tsum _ fun i _ => abs_nonneg _).trans hc, hpt⟩

/-- **The `ℓ¹` series class is Donsker** (§2.13.2, p. 324: Theorem 2.13.1 combined with
Theorem 2.10.3): for measurable `fᵢ ∈ L₂(P)` with `∑ᵢ P fᵢ² < ∞`, the class
`{∑ᵢ cᵢ fᵢ : ∑ᵢ |cᵢ| ≤ 1, pointwise convergent}` is `P`-Donsker. Pointwise finiteness of `{fᵢ}`
(`hB`, part of the definition of a Donsker class, p. 130) is assumed as in Theorem 2.13.1
(`isDonsker_range_of_summable`). -/
theorem isDonsker_l1SeriesClass {f : ℕ → 𝒳 → ℝ} (hm : ∀ i, Measurable (f i))
    (h2 : ∀ i, MemLp (f i) 2 P) (hs : Summable fun i => ∫ x, f i x ^ 2 ∂P)
    (hB : IsPointwiseCenteredBounded P (range f)) : IsDonsker P (l1SeriesClass f) := by
  have hcs : Summable fun i => ∫ x, (f i x - ∫ z, f i z ∂P) ^ 2 ∂P := by
    refine hs.of_nonneg_of_le (fun i => integral_nonneg fun x => sq_nonneg _) fun i => ?_
    have h1 := variance_le_expectation_sq (μ := P) (h2 i).aestronglyMeasurable
    rw [variance_eq_integral (h2 i).aestronglyMeasurable.aemeasurable] at h1
    simpa using h1
  have hD := isDonsker_range_of_summable hm h2 hcs hB
  set B : ℝ := √(∑' i, ∫ x, f i x ^ 2 ∂P) with hBdef
  have hL1 : ∀ g ∈ range f, eLpNorm g 1 P ≤ ENNReal.ofReal B := by
    rintro _ ⟨i, rfl⟩
    refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt (h2 i)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (hs.le_tsum i fun j _ => integral_nonneg fun x => sq_nonneg _))
  exact (hD.pointwiseSeriesHull (by rintro _ ⟨i, rfl⟩; exact (h2 i).integrable one_le_two)
    ENNReal.ofReal_ne_top hL1).mono (l1SeriesClass_subset_pointwiseSeriesHull f)

/-- **Non-vacuity of `isDonsker_l1SeriesClass`** (a one-dimensional segment `{t g}`; see
`isDonsker_l1SeriesClass_dyadic` for an infinite-dimensional class): for measurable
`g ∈ L₂(P)` and `|r| < 1`, the `ℓ¹` series class of `fᵢ = rⁱ g` is `P`-Donsker. -/
theorem isDonsker_l1SeriesClass_geometric {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg2 : MemLp g 2 P) {r : ℝ} (hr : |r| < 1) :
    IsDonsker P (l1SeriesClass fun i : ℕ => fun x => r ^ i * g x) := by
  set c := ∫ z, g z ∂P with hc
  have hmean : ∀ i : ℕ, ∫ z, r ^ i * g z ∂P = r ^ i * c := fun i => integral_const_mul _ _
  refine isDonsker_l1SeriesClass (fun i => measurable_const.mul hgm)
    (fun i => hg2.const_mul _) ?_ ?_
  · have heq : ∀ i : ℕ, ∫ x, (r ^ i * g x) ^ 2 ∂P = (r ^ 2) ^ i * ∫ x, g x ^ 2 ∂P := by
      intro i
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← pow_mul, mul_comm 2 i, pow_mul]
      ring
    simp_rw [heq]
    refine (summable_geometric_of_lt_one (sq_nonneg r) ?_).mul_right _
    rw [← sq_abs]
    nlinarith [abs_nonneg r]
  · intro x
    refine ⟨|g x - c|, ?_⟩
    rintro _ ⟨⟨_, ⟨i, rfl⟩⟩, rfl⟩
    show |r ^ i * g x - ∫ z, r ^ i * g z ∂P| ≤ |g x - c|
    rw [hmean, ← mul_sub, abs_mul, abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg r) hr.le)

/-- **Non-vacuity of `isDonsker_l1SeriesClass`, infinite-dimensional**: for any measurable sets
`Aᵢ`, the `ℓ¹` series class of `fᵢ = 2⁻ⁱ 1_{Aᵢ}` is `P`-Donsker. -/
theorem isDonsker_l1SeriesClass_dyadic {A : ℕ → Set 𝒳} (hA : ∀ i, MeasurableSet (A i)) :
    IsDonsker P (l1SeriesClass fun i : ℕ => fun x => (1 / 2 : ℝ) ^ i * (A i).indicator 1 x) := by
  set f : ℕ → 𝒳 → ℝ := fun i x => (1 / 2 : ℝ) ^ i * (A i).indicator (1 : 𝒳 → ℝ) x with hfdef
  have hm : ∀ i, Measurable (f i) := fun i =>
    measurable_const.mul ((measurable_const.indicator (hA i)))
  have hb : ∀ i x, |f i x| ≤ (1 / 2 : ℝ) ^ i := by
    intro i x
    have hI : |(A i).indicator (1 : 𝒳 → ℝ) x| ≤ 1 := by
      by_cases hx : x ∈ A i <;> simp [hx]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
    simp only [hfdef, abs_mul, abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp hI
  have h2 : ∀ i, MemLp (f i) 2 P := fun i =>
    MemLp.of_bound (hm i).aestronglyMeasurable _
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb i x)
  refine isDonsker_l1SeriesClass hm h2 ?_ ?_
  · refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).of_nonneg_of_le
      (fun i => integral_nonneg fun x => sq_nonneg _) fun i => ?_
    have hle : ∀ x, f i x ^ 2 ≤ (1 / 4 : ℝ) ^ i := fun x => by
      have := pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2
      rw [sq_abs, ← pow_mul, mul_comm, pow_mul] at this
      norm_num at this ⊢
      exact this
    calc ∫ x, f i x ^ 2 ∂P ≤ ∫ _x, (1 / 4 : ℝ) ^ i ∂P :=
          integral_mono (h2 i).integrable_sq (integrable_const _) hle
      _ = (1 / 4 : ℝ) ^ i := by simp
  · intro x
    refine ⟨2, ?_⟩
    rintro _ ⟨⟨_, ⟨i, rfl⟩⟩, rfl⟩
    have h1 : |∫ z, f i z ∂P| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z => ?_)).trans
        (by simp)
      rw [Real.norm_eq_abs]
      exact (hb i z).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have h0 : |f i x| ≤ 1 := (hb i x).trans (pow_le_one₀ (by norm_num) (by norm_num))
    exact (abs_sub _ _).trans (by linarith)

end L1Series

/-! ### Example 2.10.4 on the line -/

section SignedCdf

/-- The class of Example 2.10.4 (p. 282) on `ℝ`: the functions `x ↦ μ(−∞, x]` for signed measures
`μ` on `ℝ` with total variation `|μ|(ℝ) ≤ 1`. -/
def signedCdfClass : Set (ℝ → ℝ) :=
  {F | ∃ μ : SignedMeasure ℝ, μ.totalVariation univ ≤ 1 ∧ ∀ x, F x = μ (Iic x)}

/-- `μ(A) = μ⁺(A) − μ⁻(A)` for the Jordan decomposition and measurable `A`. -/
theorem signedMeasure_apply_eq_posPart_sub_negPart {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) {A : Set α} (hA : MeasurableSet A) :
    μ A = (μ.toJordanDecomposition.posPart A).toReal -
      (μ.toJordanDecomposition.negPart A).toReal := by
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA]
  simp [measureReal_def]

/-- The normalized distribution function `x ↦ ν(−∞, x] / ν(ℝ)` of a finite measure (`0` if
`ν = 0`) lies in `monotoneUnitClass`, and `ν(−∞, x] = ν(ℝ) · (that function)`. -/
theorem exists_mem_monotoneUnitClass_cdf (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ u ∈ monotoneUnitClass, ∀ x, (ν (Iic x)).toReal = (ν univ).toReal * u x := by
  set a := (ν univ).toReal with ha
  by_cases h0 : a = 0
  · refine ⟨0, ⟨Or.inl monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun x => ?_⟩
    have hle : (ν (Iic x)).toReal ≤ a :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (subset_univ _))
    have h0' : 0 ≤ (ν (Iic x)).toReal := ENNReal.toReal_nonneg
    rw [h0] at hle ⊢
    simp only [Pi.zero_apply, mul_zero]
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    refine ⟨fun x => (ν (Iic x)).toReal / a, ⟨Or.inl fun x y hxy => ?_, fun x => ⟨?_, ?_⟩⟩,
      fun x => ?_⟩
    · exact div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.2 hxy)))
        hapos.le
    · exact div_nonneg ENNReal.toReal_nonneg hapos.le
    · exact (div_le_one hapos).2
        (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (subset_univ _)))
    · field_simp

/-- Members of `signedCdfClass` lie in the symmetric convex hull of `monotoneUnitClass`:
`μ(−∞, x] = μ⁺(ℝ) u(x) − μ⁻(ℝ) v(x)` with normalized distribution functions `u`, `v`. -/
theorem signedCdfClass_subset_sconv : signedCdfClass ⊆ sconv monotoneUnitClass := by
  rintro F ⟨μ, hμ, hF⟩
  set j := μ.toJordanDecomposition
  obtain ⟨u, hu, hu'⟩ := exists_mem_monotoneUnitClass_cdf j.posPart
  obtain ⟨v, hv, hv'⟩ := exists_mem_monotoneUnitClass_cdf j.negPart
  refine ⟨2, ![(j.posPart univ).toReal, -(j.negPart univ).toReal], ![u, v],
    fun i => by fin_cases i <;> assumption, ?_, ?_⟩
  · have htv : (μ.totalVariation univ).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hμ
      simpa using this
    rw [SignedMeasure.totalVariation, _root_.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htv
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact htv
  · funext x
    rw [hF x, signedMeasure_apply_eq_posPart_sub_negPart μ measurableSet_Iic, hu' x, hv' x]
    simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- **Example 2.10.4** (p. 282) for `k = 1`: the class of all `x ↦ μ(−∞, x]`, `μ` a signed
measure on `ℝ` with total variation at most `1`, is `P`-Donsker for every probability measure
`P` on `ℝ` (universally Donsker). As in the book it is obtained from Theorem 2.10.3
(`IsDonsker.sconv`): the class lies in `sconv monotoneUnitClass`, the symmetric convex hull of
the functions `ℝ → [0, 1]` that are nondecreasing or nonincreasing (this class contains the
normalized distribution functions and `0`). Its Donsker property is taken from the bracketing
bound for monotone functions (Theorem 2.7.9 with Theorem 2.5.6), where the book uses the
Glivenko–Cantelli approximation by finitely discrete distribution functions, the closure
Theorem 2.10.2 and the VC class of cells; every dimension `k` is
`isDonsker_signedDistributionClass` (`EmpiricalProcess.Statistics.SignedDistributionDonsker`). -/
theorem isDonsker_signedCdfClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P signedCdfClass := by
  have hm : ∀ f ∈ monotoneUnitClass, Measurable f := fun f hf =>
    measurable_of_mem_monotoneUnitClass hf
  have hne : Nonempty monotoneUnitClass :=
    ⟨⟨0, Or.inl monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩
  have hb : ∀ f ∈ monotoneUnitClass, ∀ z, |f z| ≤ 1 := fun f hf z => by
    rw [abs_le]; constructor <;> linarith [(hf.2 z).1, (hf.2 z).2]
  have hD : IsDonsker P monotoneUnitClass :=
    (isDonskerL2_of_l2Bracketing hm l2BracketingIntegral_monotoneUnitClass_ne_top).isDonsker hm
      (integrable_const (1 : ℝ)) hb
  refine (hD.sconv fun f hf => ?_).mono signedCdfClass_subset_sconv
  exact (integrable_const (1 : ℝ)).mono' (hm f hf).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb f hf z)

end SignedCdf

end EmpiricalProcess
