/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLinePolish
import EmpiricalProcess.Weak.SkorokhodDenseMarginals
import EmpiricalProcess.Weak.SkorokhodAldousCondition
import EmpiricalProcess.Weak.BallHilbertCriteria

/-!
# Tightness and weak convergence in `D[0, ∞)`

van der Vaart and Wellner (2023), §1.14.2 (pp. 95–97): **Theorem 1.14.15** (weak convergence in
`D[0, ∞)` through tightness and marginals on a dense set), and the tightness criteria of
**Theorem 1.14.17** and **Corollary 1.14.19** in the form "through the restrictions to
`[0, Tₘ]`". The book's form of Theorem 1.14.17 is in
`EmpiricalProcess.Weak.SkorokhodHalfLineCriteria`; Theorem 1.14.18 and Corollary 1.14.19
without end point conditions, under an additional bound on `sup_{t ≤ T} ‖X(t)‖`, are in
`EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria`, and without it in
`EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness`.

## Main declarations

* `AsymptoticallyTight.of_isClosedEmbedding_pi`: a net in a metric space is asymptotically tight
  if its images under the coordinates of a closed embedding into a countable product of metric
  spaces are (with `exists_forall_mem_thickening_of_isClosedEmbedding_pi`, the compactness step).
* `asymptoticallyTight_skorokhodHalfLine_of_restrict`: `Xα` is asymptotically tight in `D[0, ∞)`
  if its restrictions to `[0, Tₙ]` are asymptotically tight in `D[0, Tₙ]` for a sequence
  `Tₙ → ∞`; `asymptoticallyTight_skorokhodHalfLine_iff_taperRestrict`: for normed values,
  asymptotic tightness is that of the tapered restrictions `(Xα g_m)|[0, m]` (the reduction in
  the proof of Theorem 1.14.17).
* `asymptoticallyTight_skorokhodHalfLine_of_skorokhodModulus`: Theorem 1.14.17, sufficiency,
  with the modulus of the restrictions to `[0, Tₙ]`;
  `asymptoticallyTight_skorokhodHalfLine_of_aldous`: a variant of Corollary 1.14.19 (Aldous's
  condition) on the restrictions to `[0, Tₘ]`, with the end point condition at the `Tₘ`.
  Theorem 1.14.18 (the two-sided increment condition) is in
  `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria` (under an additional bound on
  `sup_{t ≤ T} ‖X(t)‖`), and without it in
  `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness`.
* `WeakConv.tendsto_marginal_limits_skorokhodHalfLine`, `tendsto_map_apply_skorokhodHalfLine`,
  `eq_of_weakConv_of_marginals_dense_skorokhodHalfLine`: limit points of a net in `D[0, ∞)` are
  determined by the marginal limits on any dense set.
* `asymptoticallyMeasurable_skorokhodHalfLine_of_marginals`: asymptotic measurability from the
  marginals.
* `exists_weakConv_skorokhodHalfLine_of_marginals_dense`,
  `weakConv_skorokhodHalfLine_iff_dense`, `exists_weakConv_skorokhodHalfLine_iff_dense`:
  **Theorem 1.14.15** (the last in the book's form, with unnamed limits).
* Non-vacuity: the moving jumps `1{1 + 1/(n + 1) ≤ ·}` are asymptotically tight by their
  restrictions and converge weakly to `1{1 ≤ ·}` by Theorem 1.14.15 with marginal convergence at
  the times other than the fixed jump time `1`; constant nets satisfy the hypotheses of the
  modulus and Aldous criteria.

## Conventions and deviations

* Theorem 1.14.15: the values lie in a separable real normed space (the book: `ℝ`), complete for
  the "only if" direction, which uses the Polish property of `D[0, ∞)`
  (`EmpiricalProcess.Weak.SkorokhodHalfLinePolish`). The linear structure is used to derive
  asymptotic measurability from the marginals through the tapered restrictions. The book gives
  no proof of Theorem 1.14.15. Its uniqueness step needs, as for Theorem 1.14.2, the
  identification of the marginals of a limit point at times of `S` where the limit has a fixed
  jump; this is done by restricting to `D[0, T]` at a continuity time `T` of the limit point
  (Theorem 1.14.13) and approaching the times from the right.
* Tightness criteria: the restriction theorems hold for values in a complete metric space (the
  book: `ℝ`). The book's Theorems 1.14.17 and 1.14.18 use the infinite-time modulus `w'_{∞, T}`
  and stopping-time conditions on all of `[0, ∞)` without end point conditions; their proofs go
  through the tapered processes `X g_T` and two deterministic inequalities, the first of which
  is false as stated in the book. The inequalities (the first in corrected form) and the book's
  form of Theorem 1.14.17, with its necessity half and last sentence, are in
  `EmpiricalProcess.Weak.SkorokhodHalfLineModulus` and
  `EmpiricalProcess.Weak.SkorokhodHalfLineCriteria`; Theorem 1.14.18 and Corollary 1.14.19
  without end point conditions, under an additional bound on `sup_{t ≤ T} ‖X(t)‖`, are in
  `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria`, and without it in
  `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness`. The criteria here apply the
  `D[0, T]` theorems (Theorem 1.14.5, Aldous's condition for Theorem 1.14.8) at a sequence of
  times `Tₘ ∈ S` and keep their end point conditions.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Tightness through a closed embedding into a countable product -/

section ClosedEmbedding

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {D : Type*} [MetricSpace D] {Y : ℕ → Type*} [∀ m, MetricSpace (Y m)]

/-- The uniform approximation behind `AsymptoticallyTight.of_isClosedEmbedding_pi`: for a
closed embedding `Φ` into `∏_m Y_m` and compacts `K_m ⊆ Y_m`, a point whose first `M`
coordinates are `η`-close to the `K_m` is `δ`-close to the compact `Φ⁻¹(∏_m K_m)`, for some `M`
and `η` depending on `δ`. -/
theorem exists_forall_mem_thickening_of_isClosedEmbedding_pi {Φ : D → ∀ m, Y m}
    (hΦ : IsClosedEmbedding Φ) {K : ∀ m, Set (Y m)} (hK : ∀ m, IsCompact (K m)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ M : ℕ, ∃ η > 0, ∀ z : D, (∀ m ≤ M, Φ z m ∈ thickening η (K m)) →
      z ∈ thickening δ (Φ ⁻¹' Set.pi univ K) := by
  by_contra hcon
  push Not at hcon
  choose z hzK hzC using fun k : ℕ => hcon k (1 / ((k : ℝ) + 1)) (by positivity)
  set U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hcoord : ∀ m, ∃ y ∈ K m, Tendsto (fun k => Φ (z k) m) U (𝓝 y) := by
    intro m
    have hne : (K m).Nonempty := by
      obtain ⟨p, hp, -⟩ := mem_thickening_iff.1 (hzK m m le_rfl)
      exact ⟨p, hp⟩
    have hp : ∀ k, ∃ p ∈ K m, m ≤ k → dist (Φ (z k) m) p < 1 / ((k : ℝ) + 1) := by
      intro k
      by_cases hk : m ≤ k
      · obtain ⟨p, hp, hd⟩ := mem_thickening_iff.1 (hzK k m hk)
        exact ⟨p, hp, fun _ => hd⟩
      · exact ⟨hne.some, hne.some_mem, fun h => absurd h hk⟩
    choose p hpK hpd using hp
    obtain ⟨y, hyK, hyU⟩ := (hK m).ultrafilter_le_nhds (U.map p)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact mem_map.2 (univ_mem' hpK))
    refine ⟨y, hyK, ?_⟩
    have hpy : Tendsto p U (𝓝 y) := by rwa [Ultrafilter.coe_map] at hyU
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => dist_triangle _ (p k) y) ?_)
    rw [← add_zero (0 : ℝ)]
    refine Tendsto.add ?_ (tendsto_iff_dist_tendsto_zero.1 hpy)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (((eventually_ge_atTop m).filter_mono hU).mono fun k hk => (hpd k hk).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hU)
  choose y hyK hyU using hcoord
  have hΦz : Tendsto (fun k => Φ (z k)) U (𝓝 y) := tendsto_pi_nhds.2 hyU
  obtain ⟨w, rfl⟩ : y ∈ range Φ :=
    hΦ.isClosed_range.mem_of_tendsto hΦz (Eventually.of_forall fun k => mem_range_self _)
  have hzw : Tendsto z U (𝓝 w) := hΦ.isInducing.tendsto_nhds_iff.2 hΦz
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hzw δ hδ).exists
  exact hzC k (mem_thickening_iff.2 ⟨w, fun m _ => hyK m, hk⟩)

/-- **Asymptotic tightness through a closed embedding into a countable product**: if
`Φ : D → ∏_m Y_m` is a closed embedding and every coordinate net `Φ(Xα)_m` is asymptotically
tight in `Y_m`, then `Xα` is asymptotically tight in `D`. (Used in the proof of Theorem 1.14.17,
p. 95, with the tapered restrictions of Lemma 1.14.12 (iv) and Theorem 1.3.14; here in
topological form.) -/
theorem AsymptoticallyTight.of_isClosedEmbedding_pi {X : ∀ i, Ω i → D} {Φ : D → ∀ m, Y m}
    (hΦ : IsClosedEmbedding Φ) (h : ∀ m, AsymptoticallyTight μ (fun i ω => Φ (X i ω) m) l) :
    AsymptoticallyTight μ X l := by
  intro ε hε
  have hεm : ∀ m : ℕ, 0 < ε * (1 / 2) ^ (m + 3) := fun m => by positivity
  choose K hK hKl using fun m => h m _ (hεm m)
  refine ⟨Φ ⁻¹' Set.pi univ K, hΦ.isCompact_preimage (isCompact_univ_pi hK), fun δ hδ => ?_⟩
  obtain ⟨M, η, hη, hMη⟩ := exists_forall_mem_thickening_of_isClosedEmbedding_pi hΦ hK hδ
  have hev : ∀ m ∈ Finset.range (M + 1), ∀ᶠ i in l,
      μ i {ω | Φ (X i ω) m ∉ thickening η (K m)} < ENNReal.ofReal (ε * (1 / 2) ^ (m + 2)) := by
    intro m _
    refine eventually_lt_of_limsup_lt ((hKl m η hη).trans_lt ?_)
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have : (1 / 2 : ℝ) ^ (m + 3) < (1 / 2) ^ (m + 2) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact mul_lt_mul_of_pos_left this hε
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [(eventually_all_finset _).2 hev] with i hi
  calc μ i {ω | X i ω ∉ thickening δ (Φ ⁻¹' Set.pi univ K)}
      ≤ μ i (⋃ m ∈ Finset.range (M + 1), {ω | Φ (X i ω) m ∉ thickening η (K m)}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists, not_not] at hcon
        exact hω (hMη _ fun m hm => hcon m (Nat.lt_succ_of_le hm))
    _ ≤ ∑ m ∈ Finset.range (M + 1), μ i {ω | Φ (X i ω) m ∉ thickening η (K m)} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.range (M + 1), ENNReal.ofReal (ε * (1 / 2) ^ (m + 2)) :=
        Finset.sum_le_sum fun m hm => (hi m hm).le
    _ = ENNReal.ofReal (∑ m ∈ Finset.range (M + 1), ε * (1 / 2) ^ (m + 2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity).symm
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum := sum_geometric_two_le (M + 1)
        calc ∑ m ∈ Finset.range (M + 1), ε * (1 / 2) ^ (m + 2)
            = ε / 4 * ∑ m ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [pow_add]; ring
          _ ≤ ε / 4 * 2 := by gcongr
          _ ≤ ε := by linarith

end ClosedEmbedding

/-! ### Dense sets of times -/

section DenseTimes

/-- A dense set of times in `[0, ∞)` gives a dense set of times in `[0, T]`, `T > 0`. -/
theorem dense_setOf_mk_mem {S : Set ℝ≥0} (hS : Dense S) {T : ℝ} (hT : 0 < T) :
    Dense {t : Icc (0 : ℝ) T | (⟨t, t.2.1⟩ : ℝ≥0) ∈ S} := by
  have : Nontrivial (Icc (0 : ℝ) T) :=
    ⟨⟨⟨0, le_rfl, hT.le⟩, ⟨T, hT.le, le_rfl⟩, fun h => hT.ne (congrArg Subtype.val h)⟩⟩
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨c, hcS, hc⟩ := hS.exists_between (x := ⟨a, a.2.1⟩) (y := ⟨b, b.2.1⟩) hab
  exact ⟨⟨c, c.2, ((NNReal.coe_le_coe.2 hc.2.le).trans b.2.2 : (c : ℝ) ≤ T)⟩, hcS, hc⟩

end DenseTimes

/-! ### Tightness through restrictions -/

section Restrictions

variable {E : Type*} [MetricSpace E] {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} {l : Filter ι}

namespace SkorokhodHalfLine

/-- The path stopped at `T` agrees with the path on `[0, T]`. -/
theorem extendConst_restrict_apply_of_le {T : ℝ} (hT : 0 ≤ T) (z : SkorokhodHalfLine E)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) : extendConst T hT (restrict T z) t = z t := by
  change z ⟨(projIcc 0 T hT t : ℝ), _⟩ = z t
  refine congrArg z (NNReal.eq ?_)
  show ((projIcc 0 T hT t.1 : Icc (0 : ℝ) T) : ℝ) = t.1
  rw [projIcc_of_mem hT (x := t.1) ⟨t.2, ht⟩]

/-- The tapered restrictions of the isometric image of a path in `D([0, ∞), E →ᵇ ℝ)`:
a closed embedding of `D([0, ∞), E)` into `∏_m D([0, m], E →ᵇ ℝ)` for complete `E`. -/
noncomputable def embedTaper (e₀ : E) (z : SkorokhodHalfLine E) :
    ∀ m : ℕ, SkorokhodSpace (Icc (0 : ℝ) m) (E →ᵇ ℝ) :=
  taperRestrictAll (map (distEmbedding e₀) (isometry_distEmbedding e₀).continuous z)

theorem isClosedEmbedding_embedTaper [CompleteSpace E] (e₀ : E) :
    IsClosedEmbedding (embedTaper e₀) :=
  isClosedEmbedding_taperRestrictAll.comp (isClosedEmbedding_map (isometry_distEmbedding e₀))

/-- The `m`-th tapered restriction depends only on the path on `[0, T]`, for `m ≤ T + 1`. -/
theorem embedTaper_extendConst_restrict (e₀ : E) {T : ℝ} (hT : 0 ≤ T) (z : SkorokhodHalfLine E)
    {m : ℕ} (hm : (m : ℝ) ≤ T + 1) :
    embedTaper e₀ (extendConst T hT (restrict T z)) m = embedTaper e₀ z m := by
  refine SkorokhodSpace.ext fun t => ?_
  change halfLineTaper m t • distEmbedding e₀ (extendConst T hT (restrict T z) ⟨t, t.2.1⟩) =
    halfLineTaper m t • distEmbedding e₀ (z ⟨t, t.2.1⟩)
  by_cases ht : (t : ℝ) ≤ T
  · rw [extendConst_restrict_apply_of_le hT z (t := ⟨t, t.2.1⟩) ht]
  · rw [halfLineTaper_of_ge (by linarith), zero_smul, zero_smul]

theorem continuous_embedTaper_extendConst [CompleteSpace E] (e₀ : E) {T : ℝ} (hT : 0 ≤ T)
    (m : ℕ) : Continuous fun w : SkorokhodSpace (Icc (0 : ℝ) T) E =>
      embedTaper e₀ (extendConst T hT w) m :=
  ((continuous_apply m).comp (isClosedEmbedding_embedTaper e₀).continuous).comp
    (continuous_extendConst hT)

end SkorokhodHalfLine

open SkorokhodHalfLine in
/-- **Tightness from the restrictions** (Theorem 1.14.17, p. 95, sufficiency in the form
"tightness in `D[0, T]` for arbitrarily large `T`"): if the restrictions `Xα|[0, Tₙ]` are
asymptotically tight in `D[0, Tₙ]` for a sequence `Tₙ → ∞`, then `Xα` is asymptotically tight in
`D[0, ∞)`. The values lie in a complete metric space (the book: `ℝ`). The `Tₙ` need not be
continuity times. Any criterion for asymptotic tightness in `D[0, T]` (Theorem 1.14.5,
Theorem 1.14.8, Aldous's condition) applied at the times `Tₙ` thus gives asymptotic tightness in
`D[0, ∞)`; the book's criteria for `D[0, ∞)` (Theorems 1.14.17 and 1.14.18) avoid the end point
conditions at the `Tₙ` that these criteria contain. The proof embeds `D[0, ∞)` as a closed
subspace of `∏_m D[0, m]` through the tapered restrictions (`embedTaper`), whose coordinates are
continuous functions of the restrictions to `[0, T]` for `T ≥ m − 1`. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_restrict [CompleteSpace E]
    {X : ∀ i, Ω i → SkorokhodHalfLine E} {T : ℕ → ℝ} (hT0 : ∀ n, 0 ≤ T n)
    (hT : Tendsto T atTop atTop)
    (h : ∀ n, AsymptoticallyTight μ (fun i ω => restrict (T n) (X i ω)) l) :
    AsymptoticallyTight μ X l := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · intro ε hε
    refine ⟨∅, isCompact_empty, fun δ hδ => ?_⟩
    have : ∀ i, {ω | X i ω ∉ thickening δ (∅ : Set (SkorokhodHalfLine E))} = ∅ :=
      fun i => eq_empty_of_forall_notMem fun ω _ => isEmptyElim ((X i ω) 0)
    exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun i => by rw [this i, measure_empty]; exact zero_le)
  refine AsymptoticallyTight.of_isClosedEmbedding_pi (isClosedEmbedding_embedTaper e₀)
    fun m => ?_
  obtain ⟨n, hn⟩ := (hT.eventually_ge_atTop (m : ℝ)).exists
  have := (h n).comp_continuous (continuous_embedTaper_extendConst e₀ (hT0 n) m)
  have heq : (fun i ω => embedTaper e₀ (extendConst (T n) (hT0 n) (restrict (T n) (X i ω))) m) =
      fun i ω => embedTaper e₀ (X i ω) m := by
    funext i ω
    exact embedTaper_extendConst_restrict e₀ (hT0 n) _ (by linarith)
  rwa [heq] at this

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open SkorokhodHalfLine in
/-- **Tightness through the tapered restrictions** (the reduction in the proof of
Theorem 1.14.17, p. 95, by Lemma 1.14.12 (iv) and Theorem 1.3.14): a net `Xα` in `D[0, ∞)` with
values in a real normed space (the book: `ℝ`) is asymptotically tight if and only if the tapered
restrictions `(Xα g_m)|[0, m]` are asymptotically tight in `D[0, m]` for every `m ∈ ℕ`. -/
theorem asymptoticallyTight_skorokhodHalfLine_iff_taperRestrict
    {X : ∀ i, Ω i → SkorokhodHalfLine B} :
    AsymptoticallyTight μ X l ↔
      ∀ m : ℕ, AsymptoticallyTight μ (fun i ω => taperRestrict m (X i ω)) l :=
  ⟨fun h m => h.comp_continuous (continuous_taperRestrict m), fun h =>
    AsymptoticallyTight.of_isClosedEmbedding_pi isClosedEmbedding_taperRestrictAll h⟩

open SkorokhodHalfLine in
/-- **A modulus criterion for tightness in `D[0, ∞)`** (Theorem 1.14.17, p. 95, sufficiency,
with the modulus of the restrictions): a net `Xα` in `D[0, ∞)`, with values in a complete metric
space (the book: `ℝ`), is asymptotically tight if `Xα(t)` is asymptotically tight for every `t` in
a dense set `S ⊆ [0, ∞)` and, for a sequence `Tₙ → ∞` of positive times in `S`, the Skorokhod
moduli of the restrictions satisfy: for all `ε, η > 0` there is `δ > 0` with
`limsup P*(w'(Xα|[0, Tₙ], δ) > ε) < η`. This is Theorem 1.14.5 on each `D[0, Tₙ]` combined with
`asymptoticallyTight_skorokhodHalfLine_of_restrict`. The book's condition uses the modulus
`w'_{∞, T}`, which allows the last partition point beyond `T`; the modulus of the restriction
used here is larger, so the criterion here is weaker than the book's. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_skorokhodModulus [CompleteSpace E]
    {X : ∀ i, Ω i → SkorokhodHalfLine E} {S : Set ℝ≥0} (hS : Dense S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun i ω => X i ω t) l) {T : ℕ → ℝ≥0}
    (hTS : ∀ n, T n ∈ S) (hT0 : ∀ n, 0 < T n) (hT : Tendsto T atTop atTop)
    (hw : ∀ n, ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0, limsup (fun i =>
      μ i {ω | ENNReal.ofReal ε < skorokhodModulus (restrictIcc (X i ω) (T n)) δ}) l <
        ENNReal.ofReal η) :
    AsymptoticallyTight μ X l := by
  refine asymptoticallyTight_skorokhodHalfLine_of_restrict (T := fun n => (T n : ℝ))
    (fun n => (T n).2) (NNReal.tendsto_coe_atTop.2 hT) fun n => ?_
  exact asymptoticallyTight_skorokhodSpace_of_skorokhodModulus (hT0 n)
    (dense_setOf_mk_mem hS (hT0 n)) (hTS n) (fun t ht => hmarg _ ht) (hw n)

end Restrictions

/-! ### Theorem 1.14.15: identification of limit points -/

section Identification

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
  [MeasurableSpace (SkorokhodHalfLine E)] [BorelSpace (SkorokhodHalfLine E)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)]

omit [SeparableSpace E] in
/-- The finite-dimensional projections of `D[0, ∞)` are Borel measurable. -/
theorem measurable_skorokhodHalfLine_apply_fin {k : ℕ} (t : Fin k → ℝ≥0) :
    Measurable fun (z : SkorokhodHalfLine E) (j : Fin k) => z (t j) :=
  Measurable.of_eval fun j =>
    (measurable_skorokhodHalfLine_apply (E := E) (t j)).mono BorelSpace.measurable_eq.ge le_rfl

omit [MeasurableSpace E] [BorelSpace E] [SeparableSpace E] [MeasurableSpace (SkorokhodHalfLine E)]
  [BorelSpace (SkorokhodHalfLine E)] in
/-- Points of a dense set `S ⊆ [0, ∞)` approach every tuple of times strictly from the right. -/
theorem exists_seq_fin_mem_dense_nnreal {S : Set ℝ≥0} (hS : Dense S) {k : ℕ}
    (t : Fin k → ℝ≥0) : ∃ s : ℕ → Fin k → ℝ≥0, (∀ n j, s n j ∈ S) ∧
      (∀ j, Tendsto (fun n => s n j) atTop (𝓝 (t j))) ∧ ∀ n j, t j < s n j := by
  have h1 : ∀ j, ∃ u : ℕ → ℝ≥0, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 (t j)) ∧
      ∀ n, t j < u n := by
    intro j
    obtain ⟨u, huS, hu⟩ := exists_seq_mem_tendsto_nhdsGT_nnreal hS (t j)
    obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 hu2
    exact ⟨fun n => u (n + N), fun n => huS _, hu1.comp (tendsto_add_atTop_nat N),
      fun n => hN _ (Nat.le_add_left N n)⟩
  choose u huS hu hlt using h1
  exact ⟨fun n j => u j n, fun n j => huS j n, hu, fun n j => hlt j n⟩

/-- **The marginals of a limit point are limits of marginal limits from the right**, in
`D[0, ∞)` (the identification step of Theorem 1.14.15, p. 95, which the book presents as the
analogue of Theorem 1.14.2). If `Xα ⇝ ν` in `D[0, ∞)` along a filter and
`(Xα(sⁿ₁), …, Xα(sⁿ_k)) ⇝ Pₙ` along the same filter, with `sⁿ_j ↓ t_j` strictly, then `Pₙ`
converges weakly to the marginal `ν ∘ (π_{t₁}, …, π_{t_k})⁻¹`. The times need not be continuity
times of `ν`. The proof restricts to `D[0, T]` at a continuity time `T` of `ν` beyond the `t_j`
(Theorem 1.14.13) and applies the corresponding statement there. -/
theorem WeakConv.tendsto_marginal_limits_skorokhodHalfLine {U : Filter ι} [U.NeBot]
    {X : ∀ i, Ω i → SkorokhodHalfLine E} {ν : Measure (SkorokhodHalfLine E)}
    [IsProbabilityMeasure ν] (hν : WeakConv μ X U ν) {k : ℕ} {t : Fin k → ℝ≥0}
    {s : ℕ → Fin k → ℝ≥0} (hlim : ∀ j, Tendsto (fun n => s n j) atTop (𝓝 (t j)))
    (hlt : ∀ n j, t j < s n j) {P : ℕ → ProbabilityMeasure (Fin k → E)}
    (hP : ∀ n, WeakConv μ (fun i ω j => X i ω (s n j)) U (P n))
    {Q : ProbabilityMeasure (Fin k → E)}
    (hQ : (Q : Measure (Fin k → E)) = ν.map fun z j => z (t j)) :
    Tendsto P atTop (𝓝 Q) := by
  let : ∀ T : ℝ, MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) T) E) := fun _ => borel _
  have : ∀ T : ℝ, BorelSpace (SkorokhodSpace (Icc (0 : ℝ) T) E) := fun _ => ⟨rfl⟩
  obtain ⟨T, hTC, hTge⟩ := exists_mem_continuityTimesHalfLine_ge ν (∑ j, (t j : ℝ) + 1)
  have hT0 : 0 ≤ T := hTC.1
  have htT : ∀ j, (t j : ℝ) < T := fun j => by
    have : (t j : ℝ) ≤ ∑ j, (t j : ℝ) :=
      Finset.single_le_sum (f := fun j => (t j : ℝ)) (fun j _ => (t j).2) (Finset.mem_univ j)
    linarith
  have hev : ∀ᶠ n in atTop, ∀ j, (s n j : ℝ) < T := by
    refine eventually_all.2 fun j => ?_
    exact ((NNReal.continuous_coe.tendsto _).comp (hlim j)).eventually (gt_mem_nhds (htT j))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  set t' : Fin k → Icc (0 : ℝ) T := fun j => ⟨t j, (t j).2, (htT j).le⟩
  set s' : ℕ → Fin k → Icc (0 : ℝ) T :=
    fun n j => ⟨s (n + N) j, (s (n + N) j).2, (hN (n + N) (Nat.le_add_left N n) j).le⟩
  have hν' := hν.restrict_skorokhodHalfLine hT0 hTC.2
  refine hν'.tendsto_marginal_limits (t := t') (s := s') (fun j => ?_)
    (fun n j => Or.inl ?_) (fun n => hP (n + N)) ?_
  · exact tendsto_subtype_rng.2 ((NNReal.continuous_coe.tendsto _).comp
      ((hlim j).comp (tendsto_add_atTop_nat N)))
  · exact (NNReal.coe_lt_coe.2 (hlt (n + N) j) : (t j : ℝ) < s (n + N) j)
  · rw [hQ, Measure.map_map (measurable_skorokhodSpace_apply_fin t')
      (SkorokhodHalfLine.measurable_restrict T)]
    rfl

/-- **The marginals of a law converge from the right**: for a Borel probability measure `L` on
`D[0, ∞)` and times `sⁿ_j ↓ t_j` strictly, `L ∘ (π_{sⁿ})⁻¹ → L ∘ (π_t)⁻¹` weakly, by
right-continuity of the paths and dominated convergence. -/
theorem tendsto_map_apply_skorokhodHalfLine (L : Measure (SkorokhodHalfLine E))
    [IsProbabilityMeasure L] {k : ℕ} {t : Fin k → ℝ≥0} {s : ℕ → Fin k → ℝ≥0}
    (hlim : ∀ j, Tendsto (fun n => s n j) atTop (𝓝 (t j))) (hlt : ∀ n j, t j < s n j) :
    Tendsto (β := ProbabilityMeasure (Fin k → E))
      (fun n => (⟨L.map fun z j => z (s n j), inferInstance⟩ : ProbabilityMeasure (Fin k → E)))
      atTop
      (𝓝 (⟨L.map fun z j => z (t j), inferInstance⟩ : ProbabilityMeasure (Fin k → E))) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map (measurable_skorokhodHalfLine_apply_fin t).aemeasurable
    f.continuous.aestronglyMeasurable]
  have hint : ∀ n, ∫ x, f x ∂(L.map fun z j => z (s n j)) = ∫ z, f fun j => z (s n j) ∂L :=
    fun n => integral_map (measurable_skorokhodHalfLine_apply_fin (s n)).aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [hint]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp
      (measurable_skorokhodHalfLine_apply_fin (s n))).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun z => f.norm_coe_le_norm _)
    (Eventually.of_forall fun z => ?_)
  refine (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
  exact (z.isCadlag.isRightContinuous (t j)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim j, Eventually.of_forall fun n => hlt n j⟩)

/-- **Limit points are determined by the marginal limits on a dense set**, in `D[0, ∞)` (the
uniqueness step of Theorem 1.14.15, p. 95): if the marginals `(Xα(t₁), …, Xα(t_k))` converge
weakly along `l` for all `t₁, …, t_k` in a dense set `S ⊆ [0, ∞)`, then any two weak limits of
`Xα` along filters `l₁, l₂ ≤ l` are equal. Neither tightness nor continuity of the limits at the
times of `S` is needed. -/
theorem eq_of_weakConv_of_marginals_dense_skorokhodHalfLine {S : Set ℝ≥0} (hS : Dense S)
    {l : Filter ι} {X : ∀ i, Ω i → SkorokhodHalfLine E}
    (hmarg : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ∈ S) → ∃ P : Measure (Fin k → E),
      IsProbabilityMeasure P ∧ WeakConv μ (fun i ω j => X i ω (t j)) l P)
    {l₁ l₂ : Filter ι} [l₁.NeBot] [l₂.NeBot] (h₁ : l₁ ≤ l) (h₂ : l₂ ≤ l)
    {ν₁ ν₂ : Measure (SkorokhodHalfLine E)} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁ : WeakConv μ X l₁ ν₁) (hν₂ : WeakConv μ X l₂ ν₂) :
    ν₁ = ν₂ := by
  refine measure_eq_of_map_apply_eq_skorokhodHalfLine dense_univ fun k t _ => ?_
  obtain ⟨s, hsS, hlim, hlt⟩ := exists_seq_fin_mem_dense_nnreal hS t
  choose P hP hXP using fun n => hmarg k (s n) (hsS n)
  have hm := measurable_skorokhodHalfLine_apply_fin (E := E) t
  have t1 := hν₁.tendsto_marginal_limits_skorokhodHalfLine hlim hlt
    (P := fun n => (⟨P n, hP n⟩ : ProbabilityMeasure (Fin k → E)))
    (fun n f => (hXP n f).mono_left h₁)
    (Q := (⟨ν₁.map fun z j => z (t j), inferInstance⟩ : ProbabilityMeasure (Fin k → E))) rfl
  have t2 := hν₂.tendsto_marginal_limits_skorokhodHalfLine hlim hlt
    (P := fun n => (⟨P n, hP n⟩ : ProbabilityMeasure (Fin k → E)))
    (fun n f => (hXP n f).mono_left h₂)
    (Q := (⟨ν₂.map fun z j => z (t j), inferInstance⟩ : ProbabilityMeasure (Fin k → E))) rfl
  exact congrArg (fun Q : ProbabilityMeasure (Fin k → E) => (Q : Measure (Fin k → E)))
    (tendsto_nhds_unique t1 t2)

end Identification

/-! ### Theorem 1.14.15 -/

section Measurability

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {ι : Type*} {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {l : Filter ι}

open SkorokhodHalfLine in
/-- **Asymptotic measurability from the marginals in `D[0, ∞)`** (needed for Prohorov's theorem
in Theorem 1.14.15, p. 95; not stated in the book): an asymptotically tight net in `D[0, ∞)`,
with values in a real normed space, whose marginals on a dense set `S ⊆ [0, ∞)` are
asymptotically measurable is asymptotically measurable. The tapered restrictions
`(Xα g_m)|[0, m]` are asymptotically measurable in `D[0, m]` by the corresponding statement for
`D[a, b]` (their marginals are those of `Xα` times a constant, or `0` near `m`), and the
functions `z ↦ min (1, d((z g_m)|[0, m], w))` separate the points of `D[0, ∞)`. -/
theorem asymptoticallyMeasurable_skorokhodHalfLine_of_marginals {S : Set ℝ≥0} (hS : Dense S)
    {X : ∀ i, Ω i → SkorokhodHalfLine B} (htight : AsymptoticallyTight μ X l)
    (hmarg : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ∈ S) →
      AsymptoticallyMeasurable μ (fun i ω j => X i ω (t j)) l) :
    AsymptoticallyMeasurable μ X l := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  -- the tapered restrictions are asymptotically measurable
  have hm : ∀ m : ℕ, 0 < m → AsymptoticallyMeasurable μ (fun i ω => taperRestrict m (X i ω)) l := by
    intro m hm0
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm0
    set S' : Set (Icc (0 : ℝ) m) := {t | iccToNNReal m t ∈ S ∨ (m : ℝ) - 1 ≤ t}
    refine asymptoticallyMeasurable_skorokhodSpace_of_marginals hmpos (S := S')
      ((dense_setOf_mk_mem hS hmpos).mono fun t ht => Or.inl ht) (Or.inr (by simp))
      (htight.comp_continuous (continuous_taperRestrict m)) fun k t ht => ?_
    set u : Fin k → ℝ≥0 := fun j => if iccToNNReal m (t j) ∈ S then iccToNNReal m (t j) else s₀
    have hu : ∀ j, u j ∈ S := fun j => by
      simp only [u]
      by_cases h : iccToNNReal m (t j) ∈ S
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact hs₀
    set F : (Fin k → B) → (Fin k → B) := fun v j =>
      if iccToNNReal m (t j) ∈ S then halfLineTaper m (t j) • v j else 0
    have hF : Continuous F := continuous_pi fun j => by
      simp only [F]
      split_ifs
      · exact continuous_const.smul (continuous_apply j)
      · exact continuous_const
    have heq : (fun i ω j => taperRestrict m (X i ω) (t j)) =
        fun i ω => F fun j => X i ω (u j) := by
      funext i ω j
      simp only [F, u, taperRestrict_apply]
      by_cases h : iccToNNReal m (t j) ∈ S
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]
        rw [halfLineTaper_of_ge ((ht j).resolve_left h), zero_smul]
    rw [heq]
    exact (hmarg k u hu).comp_continuous hF
  refine AsymptoticallyTight.asymptoticallyMeasurable_of_separating htight
    (J := Σ m : ℕ, SkorokhodSpace (Icc (0 : ℝ) (m + 1 : ℕ)) B)
    (fun j z => min 1 (dist (taperRestrict (j.1 + 1) z) j.2))
    (fun j => continuous_const.min ((continuous_taperRestrict _).dist continuous_const))
    (fun x y hxy => ?_) fun j => ?_
  · obtain ⟨m, hmxy⟩ := Function.ne_iff.1 (injective_taperRestrictAll.ne hxy)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
      refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h0 => hmxy ?_)
      subst h0
      refine SkorokhodSpace.ext fun t => ?_
      change halfLineTaper ((0 : ℕ) : ℝ) t • _ = halfLineTaper ((0 : ℕ) : ℝ) t • _
      rw [halfLineTaper_of_ge (by simp; linarith [t.2.1]), zero_smul, zero_smul]
    refine ⟨⟨m', taperRestrictAll x (m' + 1)⟩, ?_⟩
    change min 1 (dist (taperRestrict (m' + 1) x) (taperRestrict (m' + 1) x)) ≠
      min 1 (dist (taperRestrict (m' + 1) y) (taperRestrict (m' + 1) x))
    rw [dist_self, min_eq_right zero_le_one]
    exact (lt_min one_pos (dist_pos.2 fun h => hmxy h.symm)).ne
  · exact (hm (j.1 + 1) (Nat.succ_pos _)).comp_continuous (g := fun w => min 1 (dist w j.2))
      (continuous_const.min (continuous_id.dist continuous_const))

end Measurability

section WeakConvergence

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [SeparableSpace B]
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace (SkorokhodHalfLine B)] [BorelSpace (SkorokhodHalfLine B)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- **Theorem 1.14.15, "if" direction** (p. 95): an asymptotically tight net of arbitrary maps
`Xα` into `D[0, ∞)` whose marginals `(Xα(t₁), …, Xα(t_k))` converge weakly to Borel probability
measures for all `t₁, …, t_k` in a dense set `S ⊆ [0, ∞)` converges weakly, for the Skorokhod
topology, to a Borel probability measure. The values lie in a separable real normed space (the
book: `ℝ`). Asymptotic measurability, which Prohorov's theorem needs and the book does not
discuss, comes from `asymptoticallyMeasurable_skorokhodHalfLine_of_marginals`; uniqueness of
limit points from `eq_of_weakConv_of_marginals_dense_skorokhodHalfLine`. The book gives no proof
and presents the theorem as the analogue of Theorem 1.14.2. -/
theorem exists_weakConv_skorokhodHalfLine_of_marginals_dense [l.NeBot] {S : Set ℝ≥0}
    (hS : Dense S) {X : ∀ i, Ω i → SkorokhodHalfLine B} (htight : AsymptoticallyTight μ X l)
    (hmarg : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ∈ S) → ∃ P : Measure (Fin k → B),
      IsProbabilityMeasure P ∧ WeakConv μ (fun i ω j => X i ω (t j)) l P) :
    ∃ L : Measure (SkorokhodHalfLine B), IsProbabilityMeasure L ∧ WeakConv μ X l L := by
  have hmeas : AsymptoticallyMeasurable μ X l :=
    asymptoticallyMeasurable_skorokhodHalfLine_of_marginals hS htight fun k t ht =>
      let ⟨_, _, hP⟩ := hmarg k t ht
      hP.asymptoticallyMeasurable
  obtain ⟨L, hL, -, hLc⟩ := exists_weakConv_of_ultrafilter htight hmeas (Ultrafilter.of l)
    (Ultrafilter.of_le l)
  refine ⟨L, hL, weakConv_of_forall_ultrafilter_eq htight hmeas fun U hU ν hν _ hνc => ?_⟩
  exact eq_of_weakConv_of_marginals_dense_skorokhodHalfLine hS hmarg hU (Ultrafilter.of_le l)
    hνc hLc

/-- **Theorem 1.14.15** (p. 95), with named marginal limits: a net of arbitrary maps `Xα` into
`D[0, ∞)` converges weakly, for the Skorokhod topology, to a Borel probability measure `L` if and
only if it is asymptotically tight and its marginals `(Xα(t₁), …, Xα(t_k))` converge weakly to the
marginals `L ∘ (π_{t₁}, …, π_{t_k})⁻¹` for all `t₁, …, t_k` in some dense set `S ⊆ [0, ∞)`. The
values lie in a separable real Banach space (the book: `ℝ`; completeness is used only for the "only
if" direction, through the Polish property of `D[0, ∞)`, Problem 1.14.24). In the "only if"
direction `S` can be taken to be the set of `t` with `z(t) = z(t−)` for `L`-almost every `z`
(Addendum 1.14.16). The book states the marginal convergence "in `ℝ^k`" without naming the limit;
the limit is necessarily the marginal of `L` on the set of the addendum, and in the "if" direction
the theorem here assumes it on `S` (see `exists_weakConv_skorokhodHalfLine_iff_dense` for the book's
form with unnamed limits). -/
theorem weakConv_skorokhodHalfLine_iff_dense [CompleteSpace B] [l.NeBot]
    {X : ∀ i, Ω i → SkorokhodHalfLine B} {L : Measure (SkorokhodHalfLine B)}
    [IsProbabilityMeasure L] :
    WeakConv μ X l L ↔ AsymptoticallyTight μ X l ∧ ∃ S : Set ℝ≥0, Dense S ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ∈ S) →
        WeakConv μ (fun i ω j => X i ω (t j)) l (L.map fun z j => z (t j)) := by
  constructor
  · intro h
    refine ⟨h.asymptoticallyTight_of_isTight (isTight_of_polishSpace L),
      {t | ∀ᵐ z : SkorokhodHalfLine B ∂L, ContinuousAt (⇑z) t}, ?_,
      fun k t ht => h.apply_skorokhodHalfLine t ht⟩
    have hN := countable_setOf_measure_ne_leftLim_skorokhodHalfLine L
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨c, hc, hcN⟩ := exists_mem_Ioo_notMem_of_countable hN hab
    refine ⟨c, ?_, hc⟩
    have h0 : L {z : SkorokhodHalfLine B | z c ≠ leftLim (z : ℝ≥0 → B) c} = 0 := not_not.1 hcN
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
    exact (IsCadlag.leftLim_eq_iff_continuousAt z.isCadlag).1 (not_not.1 hz).symm
  · rintro ⟨htight, S, hS, hmarg⟩
    obtain ⟨L', hL', hL'c⟩ := exists_weakConv_skorokhodHalfLine_of_marginals_dense hS htight
      fun k t ht => ⟨_, inferInstance, hmarg k t ht⟩
    suffices L' = L by rwa [← this]
    refine measure_eq_of_map_apply_eq_skorokhodHalfLine dense_univ fun k t _ => ?_
    obtain ⟨s, hsS, hlim, hlt⟩ := exists_seq_fin_mem_dense_nnreal hS t
    have t1 := hL'c.tendsto_marginal_limits_skorokhodHalfLine hlim hlt
      (P := fun n => (⟨L.map fun (z : SkorokhodHalfLine B) j => z (s n j), inferInstance⟩ :
        ProbabilityMeasure (Fin k → B)))
      (fun n => hmarg k (s n) (hsS n))
      (Q := (⟨L'.map fun z j => z (t j), inferInstance⟩ : ProbabilityMeasure (Fin k → B))) rfl
    exact congrArg (fun Q : ProbabilityMeasure (Fin k → B) => (Q : Measure (Fin k → B)))
      (tendsto_nhds_unique t1 (tendsto_map_apply_skorokhodHalfLine L hlim hlt))

/-- **Theorem 1.14.15** (p. 95), in the book's form: a net of arbitrary maps `Xα` into
`D[0, ∞)`, with values in a separable real Banach space (the book: `ℝ`), converges weakly to some
Borel probability measure if and only if it is asymptotically tight and, for some dense set
`S ⊆ [0, ∞)`, its marginals `(Xα(t₁), …, Xα(t_k))` converge weakly (to some Borel probability
measure) for all `t₁, …, t_k ∈ S`. -/
theorem exists_weakConv_skorokhodHalfLine_iff_dense [CompleteSpace B] [l.NeBot]
    {X : ∀ i, Ω i → SkorokhodHalfLine B} :
    (∃ L : Measure (SkorokhodHalfLine B), IsProbabilityMeasure L ∧ WeakConv μ X l L) ↔
      AsymptoticallyTight μ X l ∧ ∃ S : Set ℝ≥0, Dense S ∧
        ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ∈ S) → ∃ P : Measure (Fin k → B),
          IsProbabilityMeasure P ∧ WeakConv μ (fun i ω j => X i ω (t j)) l P := by
  constructor
  · rintro ⟨L, hL, h⟩
    obtain ⟨ht, S, hS, hm⟩ := weakConv_skorokhodHalfLine_iff_dense.1 h
    exact ⟨ht, S, hS, fun k t hj => ⟨_, inferInstance, hm k t hj⟩⟩
  · rintro ⟨ht, S, hS, hm⟩
    exact exists_weakConv_skorokhodHalfLine_of_marginals_dense hS ht hm

end WeakConvergence

/-! ### Aldous's condition on the restrictions -/

section Aldous

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)}

/-- **Tightness under Aldous's condition on the restrictions** (a variant of Corollary 1.14.19,
p. 97, in the form "Theorem 1.14.8 with Aldous's condition (1.14.11) on `D[0, Tₘ]` for a sequence
`Tₘ → ∞`"; Theorem 1.14.18 and Corollary 1.14.19 without end point conditions, under an
additional bound on `sup_{t ≤ T} ‖Xₙ(t)‖`, are in
`EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria`, and without it in
`EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness`): a sequence of maps `Xₙ` into
`D[0, ∞)` with measurable coordinates and values in a complete separable metric space (the
book: `ℝ`) is asymptotically tight if `Xₙ(t)` is asymptotically tight for every `t` in a dense
set `S ⊆ [0, ∞)` and, for a sequence `Tₘ → ∞` of positive times in `S`, the restrictions
`Xₙ|[0, Tₘ]` satisfy
* the end point condition `Xₙ(Tₘ − δₙ) − Xₙ(Tₘ−) → 0` in probability for every `δₙ ↓ 0`, and
* Aldous's condition: `Xₙ((τₙ + δₙ) ∧ Tₘ) − Xₙ(τₙ) → 0` in probability for every sequence of
  finitely discrete stopping times `τₙ` of the natural filtration of `Xₙ|[0, Tₘ]` with values in
  `[0, Tₘ]` and every `δₙ ↓ 0`.
This is `asymptoticallyTight_skorokhodSpace_of_aldous` on each `D[0, Tₘ]` combined with
`asymptoticallyTight_skorokhodHalfLine_of_restrict`. Deviations from Corollary 1.14.19: the end
point condition at the `Tₘ` is an additional hypothesis; Aldous's condition is imposed on the
restrictions, with the increment truncated at `Tₘ` (`IccExtend`, so `Xₙ((τₙ + δₙ) ∧ Tₘ)`) and
stopping times of the natural filtration of `Xₙ|[0, Tₘ]`, and these hypotheses are not shown to
be implied by the book's; the maps need only have measurable coordinates (`hX`) and the measures
need only be s-finite (the book: Borel measurable `Xₙ`, probability measures). -/
theorem asymptoticallyTight_skorokhodHalfLine_of_aldous [CompleteSpace E] [∀ n, SFinite (μ n)]
    {X : ∀ n, Ω n → SkorokhodHalfLine E} (hX : ∀ n t, Measurable fun ω => X n ω t)
    {S : Set ℝ≥0} (hS : Dense S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop) {T : ℕ → ℝ≥0}
    (hTS : ∀ m, T m ∈ S) (hT0 : ∀ m, (0 : ℝ) < T m) (hT : Tendsto T atTop atTop)
    (hend : ∀ m, ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (SkorokhodHalfLine.restrict (T m : ℝ) (X n ω)
          (projIcc 0 (T m : ℝ) (hT0 m).le ((T m : ℝ) - δ n)))
        (leftLim (SkorokhodHalfLine.restrict (T m : ℝ) (X n ω))
          ⟨(T m : ℝ), (T m).2, le_rfl⟩)}) atTop (𝓝 0))
    (haldous : ∀ m, ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration (hT0 m).le
        (fun ω => SkorokhodHalfLine.restrict (T m : ℝ) (X n ω)) fun t => hX n ⟨t, t.2.1⟩) 0
          (T m : ℝ) (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r <
        dist (IccExtend (hT0 m).le (SkorokhodHalfLine.restrict (T m : ℝ) (X n ω)) (τ n ω + δ n))
          (IccExtend (hT0 m).le (SkorokhodHalfLine.restrict (T m : ℝ) (X n ω)) (τ n ω))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_restrict (T := fun m => (T m : ℝ))
    (fun m => (T m).2) (NNReal.tendsto_coe_atTop.2 hT) fun m => ?_
  exact asymptoticallyTight_skorokhodSpace_of_aldous (hT0 m) (fun n t => hX n ⟨t, t.2.1⟩)
    (dense_setOf_mk_mem hS (hT0 m)) (hTS m) (fun t ht => hmarg _ ht) (hend m) (haldous m)

end Aldous


/-! ### Non-vacuity -/

section Examples

/-- The Borel σ-field on `D[0, ∞)` with real values, a local instance for the examples. -/
private noncomputable abbrev measurableSpaceHalfLineTight :
    MeasurableSpace (SkorokhodHalfLine ℝ) := borel _

attribute [local instance] measurableSpaceHalfLineTight

private theorem borelSpaceHalfLineTight : BorelSpace (SkorokhodHalfLine ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceHalfLineTight

/-- The Borel σ-fields on the real `D[0, T]`, local instances for the examples. -/
private noncomputable abbrev measurableSpaceIccTight (T : ℝ) :
    MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) T) ℝ) := borel _

attribute [local instance] measurableSpaceIccTight

private theorem borelSpaceIccTight (T : ℝ) :
    BorelSpace (SkorokhodSpace (Icc (0 : ℝ) T) ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceIccTight

/-- The moving jumps `1{1 + 1/(n + 1) ≤ ·}` on a one-point probability space. -/
private noncomputable def movingJump (n : ℕ) (_ : Unit) : SkorokhodHalfLine ℝ :=
  halfLineJump (1 + 1 / (n + 1))

/-- The restrictions of the moving jumps to `[0, n + 2]` are asymptotically tight (they converge
weakly, by Theorem 1.14.13, and `D[0, n + 2]` is Polish). -/
private theorem asymptoticallyTight_restrict_movingJump (n : ℕ) :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
      (fun k ω => SkorokhodHalfLine.restrict ((n : ℝ) + 2) (movingJump k ω)) atTop := by
  have hc : ∀ᵐ z : SkorokhodHalfLine ℝ ∂Measure.dirac (halfLineJump 1),
      ContinuousAt (⇑z) (Real.toNNReal ((n : ℝ) + 2)) := by
    rw [ae_dirac_eq, eventually_pure]
    refine continuousAt_halfLineJump_of_lt ?_
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (weakConv_halfLineJump.restrict_skorokhodHalfLine (by positivity) hc
    ).asymptoticallyTight_skorokhodSpace_Icc (by positivity)

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_restrict`**: the moving jumps are
asymptotically tight in `D[0, ∞)`, from the tightness of their restrictions to `[0, n + 2]`. -/
private theorem asymptoticallyTight_movingJump :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) movingJump atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_restrict (T := fun n => (n : ℝ) + 2)
    (fun n => by positivity) (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    asymptoticallyTight_restrict_movingJump

/-- The marginals of the moving jumps at times other than `1` converge to those of the jump at
`1`. -/
private theorem weakConv_movingJump_marginal {k : ℕ} (t : Fin k → ℝ≥0) (ht : ∀ j, t j ≠ 1) :
    WeakConv (fun _ : ℕ => Measure.dirac ()) (fun n ω j => movingJump n ω (t j)) atTop
      ((Measure.dirac (halfLineJump 1)).map fun z j => z (t j)) := by
  have hb : Tendsto (fun n : ℕ => ((1 + 1 / (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℝ)
    rw [add_zero] at this
    refine this.congr fun n => ?_
    push_cast
    ring
  have hev : ∀ᶠ n : ℕ in atTop, (fun j => halfLineJump (1 + 1 / (n + 1)) (t j)) =
      fun j => halfLineJump 1 (t j) := by
    have : ∀ j, ∀ᶠ n : ℕ in atTop,
        halfLineJump (1 + 1 / (n + 1)) (t j) = halfLineJump 1 (t j) := by
      intro j
      rcases lt_or_gt_of_ne (ht j) with h | h
      · refine Eventually.of_forall fun n => ?_
        have h1 : t j < 1 + 1 / (n + 1) := h.trans_le le_self_add
        simp only [halfLineJump_apply, not_le.2 h1, not_le.2 h, ↓reduceIte]
      · have hlt : (1 : ℝ) < t j := by exact_mod_cast h
        filter_upwards [hb.eventually (gt_mem_nhds hlt)] with n hn
        have h1 : (1 + 1 / (n + 1) : ℝ≥0) ≤ t j := by exact_mod_cast hn.le
        simp only [halfLineJump_apply, h1, h.le, ↓reduceIte]
    filter_upwards [eventually_all.2 this] with n hn
    funext j
    exact hn j
  rw [Measure.map_dirac' (measurable_skorokhodHalfLine_apply_fin t) (halfLineJump 1)]
  intro f
  rw [integral_dirac]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  simp only [movingJump, outerExp_const]
  rw [hn]

/-- **Non-vacuity of `weakConv_skorokhodHalfLine_iff_dense`, "if" direction**: the moving jumps
converge weakly to the jump at `1`, from their tightness and the convergence of their marginals at
the times other than `1`; the marginal set misses the fixed jump time `1` of the limit, where the
marginals of the net (all `0`) do not converge to the marginal of the limit (`1`). -/
example : WeakConv (fun _ : ℕ => Measure.dirac ()) movingJump atTop
    (Measure.dirac (halfLineJump 1)) :=
  weakConv_skorokhodHalfLine_iff_dense.2 ⟨asymptoticallyTight_movingJump, {1}ᶜ,
    dense_compl_singleton 1, fun _ t ht => weakConv_movingJump_marginal t ht⟩

/-- **Non-vacuity of `exists_weakConv_skorokhodHalfLine_of_marginals_dense`**, with the marginal
set of times other than `1`. -/
example : ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧
    WeakConv (fun _ : ℕ => Measure.dirac ()) movingJump atTop L :=
  exists_weakConv_skorokhodHalfLine_of_marginals_dense (dense_compl_singleton 1)
    asymptoticallyTight_movingJump fun _ t ht =>
      ⟨_, inferInstance, weakConv_movingJump_marginal t ht⟩

/-- **Non-vacuity of `weakConv_skorokhodHalfLine_iff_dense`, "only if" direction** and of
`asymptoticallyTight_skorokhodHalfLine_iff_taperRestrict`: the weak convergence of the moving
jumps gives their asymptotic tightness, hence that of their tapered restrictions. -/
example (m : ℕ) : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
    (fun n ω => SkorokhodHalfLine.taperRestrict m (movingJump n ω)) atTop :=
  asymptoticallyTight_skorokhodHalfLine_iff_taperRestrict.1
    (weakConv_skorokhodHalfLine_iff_dense.1 weakConv_halfLineJump).1 m

/-- **Non-vacuity of `eq_of_weakConv_of_marginals_dense_skorokhodHalfLine`**: every weak limit of
the moving jumps is the jump at `1`, from the marginal limits at the times other than `1`. -/
example {ν : Measure (SkorokhodHalfLine ℝ)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun _ : ℕ => Measure.dirac ()) movingJump atTop ν) :
    ν = Measure.dirac (halfLineJump 1) :=
  eq_of_weakConv_of_marginals_dense_skorokhodHalfLine (dense_compl_singleton 1)
    (fun _ t ht => ⟨_, inferInstance, weakConv_movingJump_marginal t ht⟩) le_rfl le_rfl hν
    weakConv_halfLineJump

/-- A constant net is asymptotically tight. -/
private theorem asymptoticallyTight_const_unit {D : Type*} [PseudoMetricSpace D] (c : D) :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ()) (fun _ (_ : Unit) => c) atTop :=
  fun _ _ => ⟨{c}, isCompact_singleton, fun δ hδ => by
    have : {_ω : Unit | c ∉ thickening δ ({c} : Set D)} = ∅ :=
      eq_empty_of_forall_notMem fun _ h => h (self_subset_thickening hδ _ rfl)
    show limsup (fun _ => (Measure.dirac () : Measure Unit)
      {_ω : Unit | c ∉ thickening δ ({c} : Set D)}) atTop ≤ _
    simp only [this, measure_empty, limsup_const, zero_le]⟩

/-- The zero path. -/
private noncomputable def zeroPath : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun _ => 0) IsCadlag.const

private theorem leftLim_restrict_zeroPath (T : ℝ) (t : Icc (0 : ℝ) T) :
    leftLim (SkorokhodHalfLine.restrict T zeroPath) t = 0 := by
  rcases eq_or_ne (𝓝[<] t) ⊥ with h | h
  · rw [leftLim_eq_of_eq_bot _ h]; rfl
  · have : (𝓝[<] t).NeBot := ⟨h⟩
    exact leftLim_eq_of_tendsto tendsto_const_nhds

/-- The times `m + 1`. -/
private noncomputable def succTimes (m : ℕ) : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0)

private theorem succTimes_pos (m : ℕ) : (0 : ℝ) < succTimes m := by
  simp only [succTimes, NNReal.coe_natCast]; exact_mod_cast Nat.succ_pos m

private theorem tendsto_succTimes : Tendsto succTimes atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_aldous`**: the hypotheses hold
for the constant zero path, with `S = [0, ∞)` and `Tₘ = m + 1`. -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
    (fun _ (_ : Unit) => zeroPath) atTop := by
  have hzero : ∀ r : ℝ, 0 < r → ∀ n : ℕ, (Measure.dirac () : Measure Unit)
      {_ω : Unit | r < (0 : ℝ)} = 0 := fun r hr n => by simp [not_lt.2 hr.le]
  have hX : ∀ (n : ℕ) (t : ℝ≥0), Measurable fun ω : Unit => (fun _ (_ : Unit) => zeroPath) n ω t :=
    fun _ _ => measurable_const
  refine asymptoticallyTight_skorokhodHalfLine_of_aldous (μ := fun _ => Measure.dirac ()) hX
    dense_univ (fun t _ => asymptoticallyTight_const_unit (zeroPath t)) (T := succTimes)
    (fun _ => mem_univ _) succTimes_pos tendsto_succTimes
    (fun m ε hε δ _ _ _ => ?_) fun m τ _ δ _ _ _ r hr => ?_
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [leftLim_restrict_zeroPath]
    change (0 : ℝ≥0∞) = (Measure.dirac () : Measure Unit) {_ω : Unit | ε < dist (0 : ℝ) 0}
    rw [dist_self]
    exact (hzero ε hε n).symm
  · refine tendsto_const_nhds.congr fun n => ?_
    change (0 : ℝ≥0∞) = (Measure.dirac () : Measure Unit) {_ω : Unit | r < dist (0 : ℝ) 0}
    rw [dist_self]
    exact (hzero r hr n).symm

/-- **Non-vacuity of `asymptoticallyTight_skorokhodHalfLine_of_skorokhodModulus`**: the hypotheses
hold for the constant net at the jump `1{1 ≤ ·}`, with `S = [0, ∞)` and `Tₙ = n + 1`. -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
    (fun _ (_ : Unit) => halfLineJump 1) atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_skorokhodModulus
    (μ := fun _ => Measure.dirac ()) (X := fun _ (_ : Unit) => halfLineJump 1) dense_univ
    (fun t _ => asymptoticallyTight_const_unit (halfLineJump 1 t)) (T := succTimes)
    (fun _ => mem_univ _) succTimes_pos tendsto_succTimes fun n ε η hε hη => ?_
  have : Nonempty (Icc (0 : ℝ) (succTimes n)) := ⟨⟨0, le_rfl, (succTimes_pos n).le⟩⟩
  obtain ⟨δ, hδ, hw⟩ := IsCadlag.exists_skorokhodModulus_le
    (isCadlag_restrictIcc (halfLineJump 1).isCadlag (succTimes n : ℝ)) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  have : {_ω : Unit | ENNReal.ofReal ε < skorokhodModulus
      (restrictIcc (halfLineJump 1) (succTimes n : ℝ)) δ} = ∅ :=
    eq_empty_of_forall_notMem fun _ h => absurd (h.trans_le hw)
      (not_lt.2 (ENNReal.ofReal_le_ofReal (half_le_self hε.le)))
  show limsup (fun _ => (Measure.dirac () : Measure Unit) {_ω : Unit | ENNReal.ofReal ε <
    skorokhodModulus (restrictIcc (halfLineJump 1) (succTimes n : ℝ)) δ}) atTop < _
  simp only [this, measure_empty, limsup_const]
  exact ENNReal.ofReal_pos.2 hη

end Examples

end EmpiricalProcess
