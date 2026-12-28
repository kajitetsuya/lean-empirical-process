/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Weak.BoundedFunctions
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Donsker.Permanence
import Mathlib.Probability.CentralLimitTheorem

/-!
# Donsker classes: the necessity half of the characterization

van der Vaart and Wellner (2023): Theorem 1.5.7 (necessity) and Addendum 1.5.8 (p. 36),
Lemma 1.5.9 (p. 38), Problem 1.5.2 (p. 40), the characterization of Donsker classes on p. 139
and Problem 2.1.2 (p. 142).

A `P`-Donsker class (`IsDonsker`, the book's definition) of measurable functions in `L₂(P)` is
totally bounded for the variance semimetric `ρ_P(f, g) = sd_P(f − g)` and `𝔾ₙ` is
asymptotically `ρ_P`-equicontinuous; if moreover `sup_f |Pf| < ∞`, the same holds in `L₂(P)`,
i.e. `IsDonskerL2`. This is the converse of the library's `IsDonskerL2.isDonsker`.

## Main results

* `totallyBounded_and_ae_uniformContinuous_truncDist`: **Lemma 1.5.9 / Problem 1.5.2** for the
  truncated `L₁` semimetric `ρ₀(s, t) = ∫ min(|z(s) − z(t)|, 1) dν(z)` of a tight Borel
  probability measure `ν` on `ℓ^∞(T)` (general `T`): `T` is `ρ₀`-totally bounded and almost all
  paths are uniformly `ρ₀`-continuous.
* `asymptoticallyEquicontinuous_truncDist_of_weakConv`: **Addendum 1.5.8 with `ρ₀`**: a net
  converging weakly to a tight limit is asymptotically uniformly `ρ₀`-equicontinuous.
* `map_sub_eq_gaussianReal_of_weakConv`: the increments `z(f) − z(g)` of a Donsker limit are
  `N(0, Var_P(f − g))` (central limit theorem and uniqueness of weak limits).
* `IsDonsker.variance_net_and_equicontinuous`: the characterization on p. 139, necessity, in
  `ρ_P` (no condition on the means).
* `IsDonsker.equicontinuous_of_variance_lt`: Problem 2.1.3 (p. 142), necessity, for any `d`
  uniformly stronger than `ρ_P`.
* `IsDonsker.isDonskerL2`: **Problem 2.1.2, converse direction**, under `sup_f |Pf| ≤ M`
  (with Problem 2.1.1 for the total boundedness).
* `isDonsker_iff_isDonskerL2`: Problem 2.1.2, both directions, under an integrable envelope.
* `IsDonsker.isDonskerL2_union`, `IsDonskerL2.add`, `IsDonsker.isDonskerL2_add`: unions and sums
  of two classes in the `L₂(P)` form.
* `IsDonsker.union`, `IsDonsker.add`, `IsDonsker.lpPointwiseClosure`: unions and sums of two
  classes (Example 2.10.9 and the remark after it, p. 284) and Theorem 2.10.2 (ii) (p. 281) for
  the book's predicate, through the `L₂(P)` form, under an integrable envelope.
* `isDonsker_singleton`: non-vacuity (a single `L₂(P)` function is `P`-Donsker).

## Deviations and conventions (the library's own)

* The book's `ρ₀ = E arctan|X(s) − X(t)|` (Problem 1.5.2) is replaced by
  `E min(|X(s) − X(t)|, 1)`; the two are uniformly equivalent. The book's route for Gaussian
  limits uses `ρ_2` (Lemma 1.5.9 (i), Example 1.5.10); here `ρ₀` is used for the limit, and the
  Gaussian increments give `min(ρ_P, 1) Ψ(1) ≤ ρ₀ ≤ a + ρ_P²/a` (`a > 0`) with
  `Ψ(v) = E min(|N(0, v)|, 1)` (`gaussTrunc`), so `ρ₀` and `ρ_P` are uniformly equivalent on
  `𝓕`.
* The proof of Lemma 1.5.9 (iii) ⇒ (i) passes to the completion of `(T, ρ)`; the book's step
  "`X(s) = X(t)` almost surely" for limit points chosen path by path is made precise by a
  countable dense set of limit pairs (`zeroPairs`), each handled by dominated convergence.
* The variance semimetric appears through its square: `Var_P(f − g) < ε` for `ρ_P < √ε`.
* Members are assumed measurable and in `L₂(P)` (the book's `ρ_P` presupposes `L₂(P)`;
  measurability is used for the central limit theorem of each increment).
* `IsDonsker.union`, `IsDonsker.add` and `IsDonsker.lpPointwiseClosure` assume an integrable
  envelope, which the book does not: it supplies the bounded means and the library's
  sufficiency bridge `IsDonskerL2.isDonsker`, which is stated under an envelope.

See also `Donsker.CharacterizationMore` for the sufficiency halves without an envelope
(`IsDonskerL2.isDonsker_of_pointwiseCenteredBounded`, Problem 2.1.2;
`isDonsker_of_net_equicontinuous`, Problem 2.1.3; `isDonsker_iff_variance_net_and_equicontinuous`,
the `ρ_P` form on p. 139) and `Donsker.CharacterizationMean` for Corollary 2.3.12.

## Not formalized

* The equivalence (i)–(iii) of Lemma 1.5.9 for general `ρ_p`, and Example 1.5.10 in general.
* Unions of more than two `IsDonsker` classes are not stated here (iterate `IsDonsker.union`).
* Membership in `L₂(P)` is assumed here. For measurable members it is implied by `IsDonsker`
  (the converse of the central limit theorem: tightness of `𝔾ₙ f` forces `Pf² < ∞`), proved in
  `EmpiricalProcess.Probability.ConverseCLT` (`IsDonsker.memLp_two`), which also states the
  theorems of this file without that hypothesis (`IsDonsker.isDonskerL2'`,
  `isDonsker_iff_isDonskerL2'`, `IsDonsker.union'`, `IsDonsker.add'`,
  `IsDonsker.lpPointwiseClosure'`).
* `isDonsker_iff_isDonskerL2` assumes `𝓕` nonempty; nonemptiness serves only the sufficiency
  bridge `IsDonskerL2.isDonsker`. The empty class is `P`-Donsker by `isDonsker_of_isEmpty`, and
  `isDonsker_iff_isDonskerL2_and_pointwiseCenteredBounded` needs neither an envelope nor
  nonemptiness (both in `Donsker.CharacterizationMore`).
* Example: the constants show that `sup_f |Pf| < ∞` cannot be dropped in
  `IsDonsker.isDonskerL2` (module docstring of `Donsker.Predicates`); this counterexample is not
  formalized.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

section TruncDist

variable {T : Type*}

/-- The truncated `L₁` semimetric `ρ₀(s, t) = E min(|X(s) − X(t)|, 1)` of a Borel probability
measure on `ℓ^∞(T)` (the library's variant of the semimetric `E arctan|X(s) − X(t)|` of
Problem 1.5.2, p. 40 of van der Vaart and Wellner (2023)). -/
noncomputable def truncDist (ν : Measure (LInf T)) (s t : T) : ℝ :=
  ∫ z, min |z s - z t| 1 ∂ν

theorem continuous_min_abs_sub_one (s t : T) :
    Continuous fun z : LInf T => min |z s - z t| 1 :=
  ((continuous_apply_linf s).sub (continuous_apply_linf t)).abs.min continuous_const

theorem integrable_min_abs_sub_one (ν : Measure (LInf T)) [IsFiniteMeasure ν] (s t : T) :
    Integrable (fun z : LInf T => min |z s - z t| 1) ν :=
  (integrable_const (1 : ℝ)).mono' (continuous_min_abs_sub_one s t).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _)

theorem min_abs_add_one_le (a b : ℝ) : min |a + b| 1 ≤ min |a| 1 + min |b| 1 := by
  rcases le_total |a| 1 with ha | ha <;> rcases le_total |b| 1 with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
    exact (min_le_left _ _).trans (abs_add_le a b)
  · rw [min_eq_left ha, min_eq_right hb]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (abs_nonneg a))
  · rw [min_eq_right ha, min_eq_left hb]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (abs_nonneg b))
  · rw [min_eq_right ha, min_eq_right hb]
    exact (min_le_right _ _).trans (by norm_num)

theorem truncDist_nonneg (ν : Measure (LInf T)) (s t : T) : 0 ≤ truncDist ν s t :=
  integral_nonneg fun _ => le_min (abs_nonneg _) zero_le_one

theorem truncDist_triangle (ν : Measure (LInf T)) [IsFiniteMeasure ν] (s t u : T) :
    truncDist ν s u ≤ truncDist ν s t + truncDist ν t u := by
  unfold truncDist
  rw [← integral_add (integrable_min_abs_sub_one ν s t) (integrable_min_abs_sub_one ν t u)]
  refine integral_mono (integrable_min_abs_sub_one ν s u)
    ((integrable_min_abs_sub_one ν s t).add (integrable_min_abs_sub_one ν t u)) fun z => ?_
  have := min_abs_add_one_le (z s - z t) (z t - z u)
  rwa [sub_add_sub_cancel] at this

/-- `ρ₀` as a `PseudoMetricSpace` structure on `T` (to be used with `letI`). -/
noncomputable abbrev truncPseudoMetric (ν : Measure (LInf T)) [IsFiniteMeasure ν] :
    PseudoMetricSpace T where
  dist := truncDist ν
  dist_self s := by simp [truncDist]
  dist_comm s t := by
    unfold truncDist
    congr 1; funext z; rw [abs_sub_comm]
  dist_triangle := truncDist_triangle ν

end TruncDist

/-! ### Uniform continuity through the completion -/

section Completion

open UniformSpace

variable {T : Type*} [PseudoMetricSpace T]

/-- The pairs of points of the completion `T̂` that are limits of pairs `(s, t)` of `T` with
`d(s, t) → 0`. -/
def zeroPairs (d : T → T → ℝ) : Set (Completion T × Completion T) :=
  {p | ∀ δ : ℝ, 0 < δ → ∃ s t : T, dist (s : Completion T) p.1 < δ ∧
    dist (t : Completion T) p.2 < δ ∧ d s t < δ}

theorem isClosed_zeroPairs (d : T → T → ℝ) : IsClosed (zeroPairs d) := by
  refine isClosed_of_closure_subset fun p hp δ hδ => ?_
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 hp (δ / 2) (half_pos hδ)
  obtain ⟨s, t, hs, ht, hd⟩ := hq (δ / 2) (half_pos hδ)
  rw [Prod.dist_eq] at hpq
  have h1 := (le_max_left _ _).trans_lt hpq
  have h2 := (le_max_right _ _).trans_lt hpq
  refine ⟨s, t, ?_, ?_, hd.trans (half_lt_self hδ)⟩
  · calc dist (s : Completion T) p.1 ≤ dist (s : Completion T) q.1 + dist q.1 p.1 :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hs (by rw [dist_comm]; exact h1)
      _ = δ := add_halves δ
  · calc dist (t : Completion T) p.2 ≤ dist (t : Completion T) q.2 + dist q.2 p.2 :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add ht (by rw [dist_comm]; exact h2)
      _ = δ := add_halves δ

/-- The completion of a totally bounded semimetric space is compact. -/
theorem isCompact_univ_completion (htb : TotallyBounded (univ : Set T)) :
    IsCompact (univ : Set (Completion T)) := by
  have h1 : TotallyBounded (range ((↑) : T → Completion T)) := by
    rw [← image_univ]; exact htb.image (Completion.uniformContinuous_coe T)
  have h2 := h1.closure
  rw [Completion.denseRange_coe.closure_range] at h2
  exact h2.isCompact_of_isClosed isClosed_univ

theorem tendsto_coe_of_dist_lt {a : Completion T} {s : ℕ → T}
    (hs : ∀ n, dist (s n : Completion T) a < 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => (s n : Completion T)) atTop (𝓝 a) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hs n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

/-- **The deterministic step of Lemma 1.5.9, (iii) ⇒ (i)** (p. 38): if `T` is totally bounded,
`z` is uniformly continuous, and the continuous extension `ẑ` of `z` to the completion satisfies
`ẑ(a) = ẑ(b)` on a set `C` whose closure contains every limit pair `(a, b)` of pairs with
`d(s, t) → 0`, then `z` is uniformly continuous for `d`. -/
theorem forall_exists_abs_sub_lt_of_zeroPairs {d : T → T → ℝ}
    (htb : TotallyBounded (univ : Set T)) {z : T → ℝ} (hz : UniformContinuous z)
    {C : Set (Completion T × Completion T)} (hCZ : zeroPairs d ⊆ closure C)
    (hC : ∀ p ∈ C, Completion.extension z p.1 = Completion.extension z p.2) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, d s t < δ → |z s - z t| < ε := by
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, h⟩ := hne
  choose s t hst hge using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  set g := Completion.extension z
  have hg : Continuous g := Completion.continuous_extension
  have hK : IsCompact (univ : Set (Completion T × Completion T)) := by
    rw [← univ_prod_univ]
    exact (isCompact_univ_completion htb).prod (isCompact_univ_completion htb)
  obtain ⟨p, -, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun n => ((s n : Completion T), (t n : Completion T))) (fun n => mem_univ _)
  have hpZ : p ∈ zeroPairs d := by
    intro δ hδ
    have hd := (tendsto_iff_dist_tendsto_zero.1 hlim).eventually (gt_mem_nhds hδ)
    have hn := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds hδ)
    obtain ⟨n, hn1, hn2⟩ := (hd.and hn).exists
    simp only [Function.comp_apply, Prod.dist_eq] at hn1 hn2
    exact ⟨s (φ n), t (φ n), (le_max_left _ _).trans_lt hn1, (le_max_right _ _).trans_lt hn1,
      (hst (φ n)).trans hn2⟩
  have hF : Continuous fun q : Completion T × Completion T => g q.1 - g q.2 :=
    (hg.comp continuous_fst).sub (hg.comp continuous_snd)
  have hzero : g p.1 - g p.2 = 0 := by
    have hsub : closure C ⊆ {q | g q.1 - g q.2 = 0} :=
      closure_minimal (fun q hq => by simp [g, hC q hq]) (isClosed_eq hF continuous_const)
    exact hsub (hCZ hpZ)
  have hlim2 : Tendsto (fun n => |z (s (φ n)) - z (t (φ n))|) atTop (𝓝 |g p.1 - g p.2|) := by
    refine (continuous_abs.tendsto _).comp (((hF.tendsto p).comp hlim).congr fun n => ?_)
    simp [g, Completion.extension_coe hz]
  have := ge_of_tendsto' hlim2 fun n => hge (φ n)
  rw [hzero, abs_zero] at this
  linarith

end Completion

/-! ### Lemma 1.5.9 for the truncated `L₁` semimetric -/

section TightPaths

open UniformSpace

variable {T : Type*}

/-- For a limit pair `(a, b)` of pairs `(s, t)` with `ρ₀(s, t) → 0`, the continuous extensions
of almost all uniformly continuous paths agree at `a` and `b` (dominated convergence). -/
theorem ae_extension_eq_of_mem_zeroPairs [PseudoMetricSpace T] {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν] (hU : ∀ᵐ z ∂ν, UniformContinuous fun t => z t)
    {p : Completion T × Completion T} (hp : p ∈ zeroPairs (truncDist ν)) :
    ∀ᵐ z ∂ν, Completion.extension (fun t => z t) p.1 =
      Completion.extension (fun t => z t) p.2 := by
  choose s t hs ht hd using fun n : ℕ => hp (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  set G : LInf T → ℝ := fun z =>
    min |Completion.extension (fun t => z t) p.1 - Completion.extension (fun t => z t) p.2| 1
  have hlim : ∀ᵐ z ∂ν, Tendsto (fun n => min |z (s n) - z (t n)| 1) atTop (𝓝 (G z)) := by
    filter_upwards [hU] with z hz
    have h1 := ((Completion.continuous_extension (f := fun t => z t)).tendsto p.1).comp
      (tendsto_coe_of_dist_lt hs)
    have h2 := ((Completion.continuous_extension (f := fun t => z t)).tendsto p.2).comp
      (tendsto_coe_of_dist_lt ht)
    have h3 := ((continuous_abs.tendsto _).comp (h1.sub h2)).min
      (tendsto_const_nhds (x := (1 : ℝ)))
    refine h3.congr fun n => ?_
    simp [Completion.extension_coe hz]
  have hFm : ∀ n, AEStronglyMeasurable (fun z : LInf T => min |z (s n) - z (t n)| 1) ν :=
    fun n => (continuous_min_abs_sub_one (s n) (t n)).aestronglyMeasurable
  have hbd : ∀ n, ∀ᵐ z ∂ν, ‖min |z (s n) - z (t n)| 1‖ ≤ (1 : ℝ) := fun n =>
    Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hFm
    (integrable_const _) hbd hlim
  have hzero : Tendsto (fun n => ∫ z, min |z (s n) - z (t n)| 1 ∂ν) atTop (𝓝 0) :=
    squeeze_zero (fun n => truncDist_nonneg ν _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hint0 : ∫ z, G z ∂ν = 0 := tendsto_nhds_unique hconv hzero
  have hGm : AEStronglyMeasurable G ν := aestronglyMeasurable_of_tendsto_ae _ hFm hlim
  have hGi : Integrable G ν := (integrable_const (1 : ℝ)).mono' hGm
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _)
  have hG0 := (integral_eq_zero_iff_of_nonneg (fun z => le_min (abs_nonneg _) zero_le_one)
    hGi).1 hint0
  filter_upwards [hG0] with z hz
  have hz' : min |Completion.extension (fun t => z t) p.1 -
      Completion.extension (fun t => z t) p.2| 1 = 0 := hz
  rcases min_eq_iff.1 hz' with ⟨h, -⟩ | ⟨h, -⟩
  · exact sub_eq_zero.1 (abs_eq_zero.1 h)
  · exact absurd h one_ne_zero

/-- `ρ₀` is uniformly continuous with respect to any semimetric for which almost all paths of
the tight measure `ν` are uniformly continuous. -/
theorem exists_delta_truncDist_lt [PseudoMetricSpace T] {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hU : ∀ᵐ z ∂ν, UniformContinuous fun t => z t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → truncDist ν s t < ε := by
  obtain ⟨K, hK, hKν⟩ := hν (ε / 4) (by positivity)
  set U := {z : LInf T | UniformContinuous fun t => z t}
  have hUc : ν Uᶜ = 0 := ae_iff.1 hU
  have hK' : IsCompact (K ∩ U) := hK.inter_right isClosed_setOf_uniformContinuous
  have hK'ν : ENNReal.ofReal (1 - ε / 4) ≤ ν (K ∩ U) := by rwa [measure_inter_conull hUc]
  have hcompl := measure_compl_le_of_ofReal_one_sub_le hK'.isClosed.measurableSet hK'ν
  have hcr : ν.real (K ∩ U)ᶜ ≤ ε / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hcompl
  obtain ⟨δ, hδ, hδK⟩ := exists_delta_of_isCompact hK' (fun z hz => hz.2)
    (show 0 < ε / 2 by positivity)
  refine ⟨δ, hδ, fun s t hst => ?_⟩
  have hm : MeasurableSet (K ∩ U)ᶜ := hK'.isClosed.measurableSet.compl
  have hint : Integrable (fun z => ε / 2 + (K ∩ U)ᶜ.indicator (fun _ => (1 : ℝ)) z) ν :=
    (integrable_const _).add ((integrable_const _).indicator hm)
  have hle : truncDist ν s t ≤ ∫ z, (ε / 2 + (K ∩ U)ᶜ.indicator (fun _ => (1 : ℝ)) z) ∂ν := by
    refine integral_mono (integrable_min_abs_sub_one ν s t) hint fun z => ?_
    by_cases hz : z ∈ K ∩ U
    · rw [indicator_of_notMem (show z ∉ (K ∩ U)ᶜ from fun h => h hz), add_zero]
      exact (min_le_left _ _).trans (hδK z hz s t hst).le
    · rw [indicator_of_mem (show z ∈ (K ∩ U)ᶜ from hz)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (by positivity))
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm), integral_const,
    integral_indicator_const _ hm, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul,
    mul_one] at hle
  linarith

/-- **Lemma 1.5.9 for `ρ₀`, and Problem 1.5.2** (pp. 38, 40): for a tight Borel probability
measure `ν` on `ℓ^∞(T)`, the truncated `L₁` semimetric `ρ₀(s, t) = ∫ min(|z(s) − z(t)|, 1) dν(z)`
makes `T` totally bounded, and almost all paths are uniformly `ρ₀`-continuous. The book states
this for `ρ₀(s, t) = E arctan|X(s) − X(t)|` (Problem 1.5.2) and, in Lemma 1.5.9 (i), for `ρ_p`
under conditions; `min(|·|, 1)` in place of `arctan|·|` is the library's choice (the two are
uniformly equivalent). The proof follows the book's proof of (iii) ⇒ (i), with the semimetric `ρ`
of the first statement of Lemma 1.5.9 (`exists_pseudoMetric_of_isTight`), through the completion
of `(T, ρ)`; the book's step "`X(s) = X(t)` almost surely" for limit points chosen path by path is
made precise by fixing a countable dense set of limit pairs. -/
theorem totallyBounded_and_ae_uniformContinuous_truncDist {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) :
    (letI := truncPseudoMetric ν; TotallyBounded (univ : Set T)) ∧
      ∀ᵐ z ∂ν, (letI := truncPseudoMetric ν; UniformContinuous fun t => z t) := by
  obtain ⟨m, htb, hU⟩ := exists_pseudoMetric_of_isTight hν
  let _ := m
  -- total boundedness: a `ρ`-net of small mesh is a `ρ₀`-net
  have hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Set T, S.Finite ∧ ∀ t, ∃ s ∈ S, truncDist ν s t < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_delta_truncDist_lt hν hU hε
    obtain ⟨S, hSf, hS⟩ := Metric.totallyBounded_iff.1 htb δ hδ
    refine ⟨S, hSf, fun t => ?_⟩
    obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hS (mem_univ t))
    exact ⟨s, hs, hδε s t (by rw [dist_comm]; exact hts)⟩
  -- almost sure uniform continuity
  obtain ⟨C, hCZ, hCc, hZC⟩ := (((isCompact_univ_completion htb).prod
    (isCompact_univ_completion htb)).of_isClosed_subset (isClosed_zeroPairs (truncDist ν))
    (by rw [univ_prod_univ]; exact subset_univ _)).exists_countable_dense_subset
  have hae : ∀ᵐ z ∂ν, ∀ p ∈ C, Completion.extension (fun t => z t) p.1 =
      Completion.extension (fun t => z t) p.2 :=
    (ae_ball_iff hCc).2 fun p hp => ae_extension_eq_of_mem_zeroPairs hU (hCZ hp)
  have hUC : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s t, truncDist ν s t < δ → |z s - z t| < ε := by
    filter_upwards [hU, hae] with z hz hzC
    exact forall_exists_abs_sub_lt_of_zeroPairs htb hz hZC hzC
  let _ := truncPseudoMetric ν
  refine ⟨Metric.totallyBounded_iff.2 fun ε hε => ?_, ?_⟩
  · obtain ⟨S, hSf, hS⟩ := hnet ε hε
    refine ⟨S, hSf, fun t _ => mem_iUnion₂.2 ?_⟩
    obtain ⟨s, hs, hst⟩ := hS t
    refine ⟨s, hs, ?_⟩
    rw [Metric.mem_ball, dist_comm]
    exact hst
  · filter_upwards [hUC] with z hz
    refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hz ε hε
    exact ⟨δ, hδ, fun {s t} hst => by rw [Real.dist_eq]; exact h s t hst⟩

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {X : ∀ i, Ω i → LInf T}

/-- **Addendum 1.5.8 with `ρ₀`** (p. 36, and Problem 1.5.2, p. 40): if `Xα ⇝ ν` with `ν` tight,
then `T` is totally bounded for the truncated `L₁` semimetric `ρ₀` of `ν` and `Xα` is
asymptotically uniformly `ρ₀`-equicontinuous in probability. -/
theorem asymptoticallyEquicontinuous_truncDist_of_weakConv {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : WeakConv μ X l ν) :
    (letI := truncPseudoMetric ν; TotallyBounded (univ : Set T)) ∧
      (letI := truncPseudoMetric ν; AsymptoticallyEquicontinuous μ X l) := by
  obtain ⟨htb, hU⟩ := totallyBounded_and_ae_uniformContinuous_truncDist hν
  let _ := truncPseudoMetric ν
  exact ⟨htb, asymptoticallyEquicontinuous_of_weakConv hν h hU⟩

end TightPaths

/-! ### Gaussian truncated moments -/

section GaussTrunc

open scoped NNReal

/-- `Ψ(v) = E min(|Z|, 1)` for `Z ~ N(0, v)` (the library's auxiliary function). -/
noncomputable def gaussTrunc (v : ℝ≥0) : ℝ := ∫ y, min |y| 1 ∂gaussianReal 0 v

theorem integrable_min_abs_one_comp {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Measurable g) : Integrable (fun y => min |g y| 1) μ :=
  (integrable_const (1 : ℝ)).mono'
    ((continuous_abs.min continuous_const).measurable.comp hg).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _)

theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ y, y ^ 2 ∂gaussianReal 0 v = v := by
  have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by norm_num)
  have := variance_eq_sub h2
  have h1 : ∫ y, id y ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  rw [variance_id_gaussianReal, h1] at this
  simpa using this.symm

/-- `Ψ(v) ≤ a + v/a` for every `a > 0` (from `min(|y|, 1) ≤ a + y²/a`). -/
theorem gaussTrunc_le (v : ℝ≥0) {a : ℝ} (ha : 0 < a) : gaussTrunc v ≤ a + v / a := by
  have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by norm_num)
  have hi : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v) := h2.integrable_sq
  have hle : gaussTrunc v ≤ ∫ y, (a + y ^ 2 / a) ∂gaussianReal 0 v := by
    refine integral_mono (integrable_min_abs_one_comp measurable_id)
      ((integrable_const a).add (hi.div_const a)) fun y => ?_
    simp only
    by_cases hy : |y| ≤ a
    · exact (min_le_left _ _).trans (hy.trans (le_add_of_nonneg_right (by positivity)))
    · push Not at hy
      refine (min_le_left _ _).trans ((le_div_iff₀ ha).2 ?_ |>.trans
        (le_add_of_nonneg_left ha.le))
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
  rwa [integral_add (integrable_const a) (hi.div_const a), integral_const, integral_div,
    integral_sq_gaussianReal, probReal_univ, one_smul] at hle

/-- `Ψ(v) = E min(√v |Z|, 1)` for `Z ~ N(0, 1)`. -/
theorem gaussTrunc_eq (v : ℝ≥0) :
    gaussTrunc v = ∫ y, min |√(v : ℝ) * y| 1 ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map (fun y => √(v : ℝ) * y) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp
  rw [gaussTrunc, ← hmap, integral_map (measurable_const_mul _).aemeasurable
    (continuous_abs.min continuous_const).aestronglyMeasurable]

/-- `Ψ(1) > 0`. -/
theorem gaussTrunc_one_pos : 0 < gaussTrunc 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [gaussTrunc, integral_pos_iff_support_of_nonneg (fun y => le_min (abs_nonneg y) zero_le_one)
    (integrable_min_abs_one_comp measurable_id)]
  have hsub : ({0}ᶜ : Set ℝ) ⊆ Function.support fun y : ℝ => min |y| 1 := fun y hy =>
    (lt_min (abs_pos.2 hy) one_pos).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_singleton,
    measure_univ, tsub_zero]
  exact one_pos

/-- `min(√v, 1) Ψ(1) ≤ Ψ(v)`. -/
theorem min_sqrt_one_mul_gaussTrunc_one_le (v : ℝ≥0) :
    min √(v : ℝ) 1 * gaussTrunc 1 ≤ gaussTrunc v := by
  rw [gaussTrunc_eq v, gaussTrunc, ← integral_const_mul]
  refine integral_mono ((integrable_min_abs_one_comp measurable_id).const_mul _)
    (integrable_min_abs_one_comp (measurable_const_mul _)) fun y => ?_
  have hc0 : 0 ≤ min √(v : ℝ) 1 := le_min (Real.sqrt_nonneg _) zero_le_one
  have hm0 : 0 ≤ min |y| 1 := le_min (abs_nonneg _) zero_le_one
  refine le_min ?_ ((mul_le_mul (min_le_right _ _) (min_le_right _ _) hm0 zero_le_one).trans
    (by norm_num))
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hm0 (Real.sqrt_nonneg _)

end GaussTrunc

/-! ### The empirical process: the limit has Gaussian increments -/

section Empirical

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The increments of a Donsker limit are Gaussian** (the marginal statement behind the
characterization on p. 139, through the central limit theorem): if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)`, then for
measurable `f, g ∈ 𝓕 ∩ L₂(P)` the law of `z ↦ z(f) − z(g)` under `ν` is `N(0, Var_P(f − g))`. -/
theorem map_sub_eq_gaussianReal_of_weakConv {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    {f g : 𝓕} (hfm : Measurable (f : 𝒳 → ℝ)) (hgm : Measurable (g : 𝒳 → ℝ))
    (hf2 : MemLp (f : 𝒳 → ℝ) 2 P) (hg2 : MemLp (g : 𝒳 → ℝ) 2 P) :
    ν.map (fun z => z f - z g) = gaussianReal 0 (Var[(f : 𝒳 → ℝ) - (g : 𝒳 → ℝ); P]).toNNReal := by
  set h : 𝒳 → ℝ := (f : 𝒳 → ℝ) - (g : 𝒳 → ℝ) with hh
  have hhm : Measurable h := hfm.sub hgm
  have hh2 : MemLp h 2 P := hf2.sub hg2
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun k ω => h (ω k) with hY
  have hY2 : MemLp (Y 0) 2 (canonLaw P) := by
    have : MemLp h 2 ((canonLaw P).map (canonSample 0)) := by rw [map_canonSample]; exact hh2
    exact this.comp_of_map (measurable_canonSample 0).aemeasurable
  have hind : iIndepFun Y (canonLaw P) :=
    (iIndepFun_canonSample P).comp (fun _ => h) (fun _ => hhm)
  have hid : ∀ k, IdentDistrib (Y k) (Y 0) (canonLaw P) (canonLaw P) := fun k =>
    (identDistrib_canonSample P k).comp hhm
  have hvar : Var[Y 0; canonLaw P] = Var[h; P] := by
    have := variance_map (μ := canonLaw P) (Y := canonSample 0) hhm.aemeasurable
      (measurable_canonSample 0).aemeasurable
    rw [map_canonSample] at this
    exact this.symm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id)
    (P' := gaussianReal 0 Var[Y 0; canonLaw P].toNNReal) HasLaw.id hY2 hind hid
  have hmeas : ∀ n : ℕ, Measurable fun ω : ℕ → 𝒳 =>
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * (canonLaw P)[Y 0]) := fun n =>
    ((Finset.measurable_sum _ fun k _ => hhm.comp (measurable_pi_apply k)).sub_const _).const_mul _
  have hw1 := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => canonLaw P) hmeas
    measurable_id).2 hclt
  rw [Measure.map_id, hvar] at hw1
  have hw2 := hw.map (g := fun z : LInf 𝓕 => z f - z g)
    ((continuous_apply_linf f).sub (continuous_apply_linf g))
  have hint : (canonLaw P)[Y 0] = ∫ x, h x ∂P := by
    have := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
      hhm.aestronglyMeasurable
    rw [map_canonSample] at this
    exact this.symm
  have heq : (fun (n : ℕ) (ω : ℕ → 𝒳) => (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) f -
      (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) g) =
      fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * (canonLaw P)[Y 0]) := by
    funext n ω
    rw [empProcLInfOf_apply, empProcLInfOf_apply,
      ← empProc_sub (hf2.integrable one_le_two) (hg2.integrable one_le_two), hint, empProc,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_range]
    rfl
  rw [heq] at hw2
  exact WeakConv.unique hw2 hw1

/-- Under a Donsker limit `ν`, the truncated `L₁` semimetric of `ν` is `Ψ(Var_P(f − g))`. -/
theorem truncDist_eq_gaussTrunc_of_weakConv {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    {f g : 𝓕} (hfm : Measurable (f : 𝒳 → ℝ)) (hgm : Measurable (g : 𝒳 → ℝ))
    (hf2 : MemLp (f : 𝒳 → ℝ) 2 P) (hg2 : MemLp (g : 𝒳 → ℝ) 2 P) :
    truncDist ν f g = gaussTrunc (Var[(f : 𝒳 → ℝ) - (g : 𝒳 → ℝ); P]).toNNReal := by
  rw [gaussTrunc, ← map_sub_eq_gaussianReal_of_weakConv hB hw hfm hgm hf2 hg2,
    integral_map (φ := fun z : LInf 𝓕 => z f - z g)
      ((continuous_apply_linf f).sub (continuous_apply_linf g)).aemeasurable
      (continuous_abs.min continuous_const).aestronglyMeasurable]
  rfl

end Empirical

/-! ### Donsker classes: the necessity half of the characterization -/

section Necessity

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- A product of totally bounded sets of semimetric spaces is totally bounded (max metric). -/
theorem totallyBounded_prod_metric {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} {t : Set β} (hs : TotallyBounded s) (ht : TotallyBounded t) :
    TotallyBounded (s ×ˢ t) := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨a, ha, hsa⟩ := Metric.totallyBounded_iff.1 hs ε hε
  obtain ⟨b, hb, htb⟩ := Metric.totallyBounded_iff.1 ht ε hε
  refine ⟨a ×ˢ b, ha.prod hb, fun p hp => ?_⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (hsa hp.1)
  obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (htb hp.2)
  refine mem_iUnion₂.2 ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt hpx hpy

/-- Finite nets inside a subset of a product of totally bounded sets (max metric). -/
theorem exists_finite_net_of_subset_prod {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {s : Set α} {t : Set β} (hs : TotallyBounded s) (ht : TotallyBounded t)
    {A : Set (α × β)} (hA : A ⊆ s ×ˢ t) {r : ℝ} (hr : 0 < r) :
    ∃ u ⊆ A, u.Finite ∧ ∀ p ∈ A, ∃ q ∈ u, dist p q < r := by
  obtain ⟨u, hu, huf, hcov⟩ := totallyBounded_iff_subset.1
    ((totallyBounded_prod_metric hs ht).subset hA) _ (Metric.dist_mem_uniformity hr)
  refine ⟨u, hu, huf, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcov hp)
  exact ⟨q, hq, hpq⟩

/-- If `Ψ(v) < Ψ(1) min(√ε, 1)`, then `v < ε`. -/
theorem lt_of_gaussTrunc_lt {v ε : ℝ} (hv : 0 ≤ v)
    (h : gaussTrunc v.toNNReal < gaussTrunc 1 * min √ε 1) : v < ε := by
  have hlow := min_sqrt_one_mul_gaussTrunc_one_le v.toNNReal
  rw [Real.coe_toNNReal _ hv] at hlow
  have hmin : min √v 1 < min √ε 1 := by
    have := hlow.trans_lt h
    rw [mul_comm (gaussTrunc 1)] at this
    exact lt_of_mul_lt_mul_right this gaussTrunc_one_pos.le
  have hs : √v < √ε := by
    by_contra hcon
    push Not at hcon
    exact absurd hmin (not_lt.2 (min_le_min_right 1 hcon))
  exact (Real.sqrt_lt_sqrt_iff hv).1 hs

/-- If `v < (δ/2)²`, then `Ψ(v) < δ`. -/
theorem gaussTrunc_lt_of_lt {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 < δ) (h : v < (δ / 2) ^ 2) :
    gaussTrunc v.toNNReal < δ := by
  refine (gaussTrunc_le v.toNNReal (half_pos hδ)).trans_lt ?_
  rw [Real.coe_toNNReal _ hv]
  have : v / (δ / 2) < δ / 2 := by
    rw [div_lt_iff₀ (half_pos hδ)]; nlinarith
  linarith

omit [IsProbabilityMeasure P] in
/-- `‖g‖_{P,2} < ε` when `P g² < ε²`. -/
theorem eLpNorm_two_lt_of_integral_sq_lt_sq {g : 𝒳 → ℝ} (hg : MemLp g 2 P) {ε : ℝ}
    (hε : 0 < ε) (hlt : ∫ x, g x ^ 2 ∂P < ε ^ 2) : eLpNorm g 2 P < ENNReal.ofReal ε := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.ofReal_lt_ofReal_iff hε]
  have heq : ∫ x, ‖g x‖ ^ (ENNReal.toReal 2) ∂P = ∫ x, g x ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_lt' hε).2 hlt

/-- `P g² = Var_P g + (P g)²` for `g ∈ L₂(P)`. -/
theorem integral_sq_eq_variance_add_sq {g : 𝒳 → ℝ} (hg : MemLp g 2 P) :
    ∫ x, g x ^ 2 ∂P = Var[g; P] + (∫ x, g x ∂P) ^ 2 := by
  rw [variance_eq_sub hg]
  simp only [Pi.pow_apply]
  ring

/-- **Theorem 1.5.7 (necessity) and Addendum 1.5.8 for the empirical process, with the variance
semimetric `ρ_P`** (p. 139; Problem 2.1.2, p. 142). Let `𝓕` be a `P`-Donsker class
(`IsDonsker`, the book's definition, p. 130) of measurable functions in `L₂(P)`. Then `𝓕` is
totally bounded for `ρ_P(f, g) = sd_P(f − g)` (finite nets inside `𝓕`), and `𝔾ₙ` is
asymptotically `ρ_P`-equicontinuous in probability. The semimetric appears through its square:
`Var_P(f − g) < ε` stands for `ρ_P(f, g) < √ε`.

Proof (the book's route through Addendum 1.5.8 and Example 1.5.10, made explicit). By
`asymptoticallyEquicontinuous_truncDist_of_weakConv` (Lemma 1.5.9 and Addendum 1.5.8 for the
truncated `L₁` semimetric `ρ₀` of the limit), `𝓕` is `ρ₀`-totally bounded and `𝔾ₙ` is
`ρ₀`-equicontinuous. By the central limit theorem the increments of the limit are normal
(`map_sub_eq_gaussianReal_of_weakConv`), so `ρ₀(f, g) = Ψ(ρ_P(f, g)²)` with
`Ψ(v) = E min(|N(0, v)|, 1)`, and `min(√v, 1) Ψ(1) ≤ Ψ(v) ≤ a + v/a` (`a > 0`) makes `ρ₀` and
`ρ_P` uniformly equivalent. The membership `𝓕 ⊆ L₂(P)` is a hypothesis (the book's
`ρ_P` presupposes it); `sup_f |Pf| < ∞` is not needed for this form. -/
theorem IsDonsker.variance_net_and_equicontinuous {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) :
    (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε) ∧
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η := by
  classical
  obtain ⟨hB, ν, hν, htight, hw⟩ := hD
  obtain ⟨htb, haec⟩ := asymptoticallyEquicontinuous_truncDist_of_weakConv htight hw
  have hρ : ∀ f g : 𝓕, truncDist ν f g =
      gaussTrunc (Var[(f : 𝒳 → ℝ) - (g : 𝒳 → ℝ); P]).toNNReal := fun f g =>
    truncDist_eq_gaussTrunc_of_weakConv hB hw (hFm f f.2) (hFm g g.2) (hf2 f f.2) (hf2 g g.2)
  let _ := truncPseudoMetric ν
  refine ⟨fun ε hε => ?_, fun x hx η hη => ?_⟩
  · obtain ⟨t, htf, hts⟩ := Metric.totallyBounded_iff.1 htb (gaussTrunc 1 * min √ε 1)
      (mul_pos gaussTrunc_one_pos (lt_min (Real.sqrt_pos.2 hε) one_pos))
    refine ⟨htf.toFinset.image Subtype.val, fun g hg => ?_, fun f hf => ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hg
      obtain ⟨y, -, rfl⟩ := hg
      exact y.2
    · obtain ⟨y, hy, hfy⟩ := mem_iUnion₂.1 (hts (mem_univ ⟨f, hf⟩))
      refine ⟨y, Finset.mem_image_of_mem _ (htf.mem_toFinset.2 hy), ?_⟩
      have hd : truncDist ν ⟨f, hf⟩ y < gaussTrunc 1 * min √ε 1 := hfy
      rw [hρ] at hd
      exact lt_of_gaussTrunc_lt (variance_nonneg _ _) hd
  · have hη1 : min η 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hη' : 0 < (min η 1).toReal := ENNReal.toReal_pos (lt_min hη one_pos).ne' hη1
    have hηle : ENNReal.ofReal (min η 1).toReal ≤ η := by
      rw [ENNReal.ofReal_toReal hη1]; exact min_le_left _ _
    obtain ⟨δ₀, hδ₀, hlim⟩ := haec x (min η 1).toReal hx hη'
    refine ⟨(δ₀ / 2) ^ 2, by positivity, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hlim] with n hn
    refine (measure_mono ?_).trans (hn.le.trans hηle)
    rintro ω ⟨f, hf, g, hg, hv, hgt⟩
    refine ⟨⟨f, hf⟩, ⟨g, hg⟩, ?_, ?_⟩
    · show truncDist ν ⟨f, hf⟩ ⟨g, hg⟩ < δ₀
      rw [hρ]
      exact gaussTrunc_lt_of_lt (variance_nonneg _ _) hδ₀ hv
    · rw [empProcLInfOf_apply, empProcLInfOf_apply,
        ← empProc_sub ((hf2 f hf).integrable one_le_two) ((hf2 g hg).integrable one_le_two)]
      exact hgt

/-- **Problem 2.1.3, necessity** (p. 142): for any `d` on `𝓕` that is uniformly stronger than
`ρ_P` (`d(f, g) < τ(ε)` forces `Var_P(f − g) < ε`), a `P`-Donsker class of measurable functions
in `L₂(P)` has `𝔾ₙ` asymptotically `d`-equicontinuous in probability. (`d` need not be a
semimetric; the book's total boundedness under `ρ` is not needed for this direction.) -/
theorem IsDonsker.equicontinuous_of_variance_lt {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (d : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, d f g < τ → Var[f - g; P] < ε) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, d f g < δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η := by
  intro x hx η hη
  obtain ⟨δ, hδ, hev⟩ := (hD.variance_net_and_equicontinuous hFm hf2).2 x hx η hη
  obtain ⟨τ, hτ, hdτ⟩ := hd δ hδ
  refine ⟨τ, hτ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
  rintro ω ⟨f, hf, g, hg, h1, h2⟩
  exact ⟨f, hf, g, hg, hdτ f hf g hg h1, h2⟩

/-- **Problem 2.1.2, the converse direction** (p. 142, with Theorem 1.5.7 necessity, p. 36, and
the characterization on p. 139): a `P`-Donsker class (`IsDonsker`) of measurable functions in
`L₂(P)` with `sup_{f ∈ 𝓕} |Pf| ≤ M < ∞` satisfies the library's `L₂(P)` form `IsDonskerL2`:
`𝓕` is totally bounded in `L₂(P)` and `𝔾ₙ` is asymptotically `L₂(P)`-equicontinuous.

From `IsDonsker.variance_net_and_equicontinuous`: equicontinuity transfers because
`ρ_P ≤ ‖·‖_{P,2}`; total boundedness as in Problem 2.1.1 (p. 142), because
`‖f − g‖²_{P,2} = ρ_P(f, g)² + (Pf − Pg)²` and the means range over the bounded interval
`[−M, M]` (the net is taken in the product of `(𝓕, ρ₀)`
with `ℝ`). The hypothesis on the means cannot be dropped: the constants are `P`-Donsker but not
totally bounded in `L₂(P)` (see the module docstring of `Donsker.Predicates`). -/
theorem IsDonsker.isDonskerL2 {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) : IsDonskerL2 P 𝓕 := by
  classical
  obtain ⟨-, haecV⟩ := hD.variance_net_and_equicontinuous hFm hf2
  refine ⟨hf2, fun ε hε => ?_, fun x hx η hη => ?_⟩
  · obtain ⟨hB, ν, hν, htight, hw⟩ := hD
    obtain ⟨htb, -⟩ := asymptoticallyEquicontinuous_truncDist_of_weakConv htight hw
    have hρ : ∀ f g : 𝓕, truncDist ν f g =
        gaussTrunc (Var[(f : 𝒳 → ℝ) - (g : 𝒳 → ℝ); P]).toNNReal := fun f g =>
      truncDist_eq_gaussTrunc_of_weakConv hB hw (hFm f f.2) (hFm g g.2) (hf2 f f.2) (hf2 g g.2)
    let _ := truncPseudoMetric ν
    set Φ : 𝓕 → 𝓕 × ℝ := fun f => (f, ∫ x, (f : 𝒳 → ℝ) x ∂P) with hΦ
    have hΦi : Function.Injective Φ := fun f g h => congrArg Prod.fst h
    have hsub : range Φ ⊆ univ ×ˢ Icc (-M) M := by
      rintro _ ⟨f, rfl⟩
      exact ⟨mem_univ _, abs_le.1 (hM f f.2)⟩
    set r : ℝ := min (gaussTrunc 1 * min √(ε ^ 2 / 2) 1) (ε / 2) with hr
    have hr0 : 0 < r := lt_min (mul_pos gaussTrunc_one_pos
      (lt_min (Real.sqrt_pos.2 (by positivity)) one_pos)) (half_pos hε)
    obtain ⟨t, hts, htf, hcov⟩ := exists_finite_net_of_subset_prod htb
      (isCompact_Icc (a := -M) (b := M)).totallyBounded hsub hr0
    have hpf : (Φ ⁻¹' t).Finite := htf.preimage hΦi.injOn
    refine ⟨hpf.toFinset.image Subtype.val, fun g hg => ?_, fun f hf => ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hg
      obtain ⟨y, -, rfl⟩ := hg
      exact y.2
    · obtain ⟨y, hy, hfy⟩ := hcov _ (mem_range_self (⟨f, hf⟩ : 𝓕))
      obtain ⟨g, rfl⟩ := hts hy
      refine ⟨g, Finset.mem_image_of_mem _ (hpf.mem_toFinset.2 hy), ?_⟩
      have hd : dist (Φ ⟨f, hf⟩) (Φ g) < r := hfy
      rw [Prod.dist_eq] at hd
      have h1 : truncDist ν ⟨f, hf⟩ g < gaussTrunc 1 * min √(ε ^ 2 / 2) 1 :=
        ((le_max_left _ _).trans_lt hd).trans_le (min_le_left _ _)
      have h2 : |∫ x, f x ∂P - ∫ x, (g : 𝒳 → ℝ) x ∂P| < ε / 2 := by
        have := ((le_max_right _ _).trans_lt hd).trans_le (min_le_right _ _)
        rwa [Real.dist_eq] at this
      rw [hρ] at h1
      have hv := lt_of_gaussTrunc_lt (variance_nonneg _ _) h1
      have hfg2 : MemLp (f - (g : 𝒳 → ℝ)) 2 P := (hf2 f hf).sub (hf2 g g.2)
      refine eLpNorm_two_lt_of_integral_sq_lt_sq hfg2 hε ?_
      have hsq := integral_sq_eq_variance_add_sq hfg2
      have hv' : Var[f - (g : 𝒳 → ℝ); P] < ε ^ 2 / 2 := hv
      simp only [Pi.sub_apply] at hsq ⊢
      rw [hsq, integral_sub ((hf2 f hf).integrable one_le_two)
        ((hf2 g g.2).integrable one_le_two)]
      have : (∫ x, f x ∂P - ∫ x, (g : 𝒳 → ℝ) x ∂P) ^ 2 < (ε / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
      nlinarith
  · obtain ⟨δ, hδ, hev⟩ := haecV x hx η hη
    refine ⟨√δ, Real.sqrt_pos.2 hδ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
    rintro ω ⟨f, hf, g, hg, hfg, hgt⟩
    refine ⟨f, hf, g, hg, ?_, hgt⟩
    have hfg2 : MemLp (f - g) 2 P := (hf2 f hf).sub (hf2 g hg)
    have hsq := integral_sq_lt_of_eLpNorm_lt hfg2 (Real.sqrt_pos.2 hδ) hfg
    rw [Real.sq_sqrt hδ.le] at hsq
    refine (variance_le_expectation_sq hfg2.aestronglyMeasurable).trans_lt ?_
    simpa only [Pi.pow_apply] using hsq

end Necessity

/-! ### Consequences -/

section Consequences

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- An integrable envelope bounds the means: `|Pf| ≤ PG`. -/
theorem abs_integral_le_integral_of_envelope {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) :
    |∫ x, f x ∂P| ≤ ∫ x, G x ∂P := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hGi (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hG f hf z)

/-- **Problem 2.1.2** (p. 142), both directions, for a nonempty class of measurable functions in
`L₂(P)` with an integrable envelope: `𝓕` is `P`-Donsker (`IsDonsker`, p. 130) if and only if it
is totally bounded in `L₂(P)` and `𝔾ₙ` is asymptotically `L₂(P)`-equicontinuous
(`IsDonskerL2`). The envelope gives `sup_f |Pf| ≤ PG < ∞` (the book's hypothesis) and the
pointwise finiteness in `IsDonsker`; it is needed by the library's sufficiency bridge
`IsDonskerL2.isDonsker`, not by the necessity `IsDonsker.isDonskerL2`. Nonemptiness of `𝓕`
likewise serves only the sufficiency bridge. -/
theorem isDonsker_iff_isDonskerL2 {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonsker P 𝓕 ↔ IsDonskerL2 P 𝓕 :=
  ⟨fun h => h.isDonskerL2 hFm hf2 fun _ hf => abs_integral_le_integral_of_envelope hGi hG hf,
    fun h => h.isDonsker hFm hGi hG⟩

/-- **The union of two Donsker classes** for the book's predicate (remark after
Example 2.10.9, p. 284): if `𝓕` and `𝓖` are `P`-Donsker classes of measurable functions in
`L₂(P)` whose union has an integrable envelope, then `𝓕 ∪ 𝓖` is `P`-Donsker. The book assumes
only `‖P‖_{𝓕 ∪ 𝓖} < ∞`. Through `IsDonsker.isDonskerL2`, `IsDonskerL2.union` and
`IsDonskerL2.isDonsker`; the envelope, measurability and `L₂(P)` membership are the library's
hypotheses (the envelope supplies the bounded means and the sufficiency bridge). Without the
envelope, `IsDonsker.isDonskerL2_union` gives the `L₂(P)` form of the union. -/
theorem IsDonsker.union {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty ↥(𝓕 ∪ 𝓖)] (h𝓕 : IsDonsker P 𝓕)
    (h𝓖 : IsDonsker P 𝓖) (hFm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f) (hf2 : ∀ f ∈ 𝓕 ∪ 𝓖, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕 ∪ 𝓖, ∀ z, |f z| ≤ G z) :
    IsDonsker P (𝓕 ∪ 𝓖) := by
  have hM : ∀ f ∈ 𝓕 ∪ 𝓖, |∫ x, f x ∂P| ≤ ∫ x, G x ∂P := fun f hf =>
    abs_integral_le_integral_of_envelope hGi hG hf
  have hF := h𝓕.isDonskerL2 (fun f hf => hFm f (Or.inl hf)) (fun f hf => hf2 f (Or.inl hf))
    fun f hf => hM f (Or.inl hf)
  have hG' := h𝓖.isDonskerL2 (fun f hf => hFm f (Or.inr hf)) (fun f hf => hf2 f (Or.inr hf))
    fun f hf => hM f (Or.inr hf)
  exact (hF.union hG').isDonsker hFm hGi hG

/-- **Pairwise sums of Donsker classes** for the book's predicate (Example 2.10.9, p. 284): if
`𝓕` and `𝓖` are `P`-Donsker classes of measurable functions in `L₂(P)` whose union has an
integrable envelope, then `𝓕 + 𝓖 = {f + g}` is `P`-Donsker (`IsDonsker.union` and
`IsDonsker.add_of_union`). The envelope is the library's hypothesis; the book assumes
`‖P‖_{𝓕 ∪ 𝓖} < ∞` only. -/
theorem IsDonsker.add {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty ↥(𝓕 ∪ 𝓖)] (h𝓕 : IsDonsker P 𝓕)
    (h𝓖 : IsDonsker P 𝓖) (hFm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f) (hf2 : ∀ f ∈ 𝓕 ∪ 𝓖, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕 ∪ 𝓖, ∀ z, |f z| ≤ G z) :
    IsDonsker P (image2 (· + ·) 𝓕 𝓖) :=
  (h𝓕.union h𝓖 hFm hf2 hGi hG).add_of_union fun f hf => (hf2 f hf).integrable one_le_two

/-- **The union of two Donsker classes in the `L₂(P)` form**: if `𝓕` and `𝓖` are `P`-Donsker
classes of measurable functions in `L₂(P)` with bounded means, then `𝓕 ∪ 𝓖` satisfies
`IsDonskerL2` (`IsDonsker.isDonskerL2` and `IsDonskerL2.union`); no envelope is needed. -/
theorem IsDonsker.isDonskerL2_union {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓕 : IsDonsker P 𝓕)
    (h𝓖 : IsDonsker P 𝓖) (hFm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f) (hf2 : ∀ f ∈ 𝓕 ∪ 𝓖, MemLp f 2 P)
    {M : ℝ} (hM : ∀ f ∈ 𝓕 ∪ 𝓖, |∫ x, f x ∂P| ≤ M) : IsDonskerL2 P (𝓕 ∪ 𝓖) :=
  (h𝓕.isDonskerL2 (fun f hf => hFm f (Or.inl hf)) (fun f hf => hf2 f (Or.inl hf))
    fun f hf => hM f (Or.inl hf)).union
    (h𝓖.isDonskerL2 (fun f hf => hFm f (Or.inr hf)) (fun f hf => hf2 f (Or.inr hf))
      fun f hf => hM f (Or.inr hf))

/-- **Pairwise sums in the `L₂(P)` form** (Example 2.10.9, p. 284, for `IsDonskerL2`): if `𝓕`
and `𝓖` satisfy `IsDonskerL2`, their members are measurable, and their union has an integrable
envelope `G`, then `𝓕 + 𝓖 = {f + g}` satisfies `IsDonskerL2`. Route: `𝓕 ∪ 𝓖` is
`IsDonskerL2` (`IsDonskerL2.union`), hence `P`-Donsker (`IsDonskerL2.isDonsker`), so `𝓕 + 𝓖`
is `P`-Donsker (`IsDonsker.add_of_union`), and `IsDonsker.isDonskerL2` applies with the envelope
`2G` bounding the means by `2PG`. The envelope and nonemptiness are the library's hypotheses. -/
theorem IsDonskerL2.add {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty ↥(𝓕 ∪ 𝓖)] (h𝓕 : IsDonskerL2 P 𝓕)
    (h𝓖 : IsDonskerL2 P 𝓖) (hFm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕 ∪ 𝓖, ∀ z, |f z| ≤ G z) :
    IsDonskerL2 P (image2 (· + ·) 𝓕 𝓖) := by
  have hU := h𝓕.union h𝓖
  have hf2 : ∀ f ∈ 𝓕 ∪ 𝓖, MemLp f 2 P := hU.1
  have hD := (hU.isDonsker hFm hGi hG).add_of_union fun f hf => (hf2 f hf).integrable one_le_two
  refine hD.isDonskerL2 ?_ ?_ (M := 2 * ∫ x, G x ∂P) ?_
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    exact (hFm f (Or.inl hf)).add (hFm g (Or.inr hg))
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    exact (hf2 f (Or.inl hf)).add (hf2 g (Or.inr hg))
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    have h1 := abs_integral_le_integral_of_envelope hGi hG (Or.inl hf : f ∈ 𝓕 ∪ 𝓖)
    have h2 := abs_integral_le_integral_of_envelope hGi hG (Or.inr hg : g ∈ 𝓕 ∪ 𝓖)
    simp only [Pi.add_apply]
    rw [integral_add ((hf2 f (Or.inl hf)).integrable one_le_two)
      ((hf2 g (Or.inr hg)).integrable one_le_two)]
    linarith [abs_add_le (∫ x, f x ∂P) (∫ x, g x ∂P)]

/-- **Pairwise sums of Donsker classes in the `L₂(P)` form**, from the book's predicate:
`IsDonsker.isDonskerL2` on `𝓕` and `𝓖`, then `IsDonskerL2.add`. -/
theorem IsDonsker.isDonskerL2_add {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty ↥(𝓕 ∪ 𝓖)]
    (h𝓕 : IsDonsker P 𝓕) (h𝓖 : IsDonsker P 𝓖) (hFm : ∀ f ∈ 𝓕 ∪ 𝓖, Measurable f)
    (hf2 : ∀ f ∈ 𝓕 ∪ 𝓖, MemLp f 2 P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕 ∪ 𝓖, ∀ z, |f z| ≤ G z) : IsDonskerL2 P (image2 (· + ·) 𝓕 𝓖) := by
  have hM : ∀ f ∈ 𝓕 ∪ 𝓖, |∫ x, f x ∂P| ≤ ∫ x, G x ∂P := fun f hf =>
    abs_integral_le_integral_of_envelope hGi hG hf
  exact (h𝓕.isDonskerL2 (fun f hf => hFm f (Or.inl hf)) (fun f hf => hf2 f (Or.inl hf))
    fun f hf => hM f (Or.inl hf)).add
    (h𝓖.isDonskerL2 (fun f hf => hFm f (Or.inr hf)) (fun f hf => hf2 f (Or.inr hf))
      fun f hf => hM f (Or.inr hf)) hFm hGi hG

/-- **Theorem 2.10.2 (ii)** (p. 281) for the book's predicate `IsDonsker`: if `𝓕` is a nonempty
`P`-Donsker class of measurable functions in `L₂(P)` with an integrable envelope `G`, then so is
its closure `𝓕̄₂` under simultaneous pointwise and `L₂(P)` convergence
(`lpPointwiseClosure`). The members of `𝓕̄₂` are measurable (pointwise limits), in `L₂(P)`, and
bounded by `G`. The envelope, measurability, `L₂(P)` membership and nonemptiness are the
library's hypotheses; the book needs none of them. -/
theorem IsDonsker.lpPointwiseClosure {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonsker P (EmpiricalProcess.lpPointwiseClosure 2 P 𝓕) := by
  have hL2 := (hD.isDonskerL2 hFm hf2 fun _ hf =>
    abs_integral_le_integral_of_envelope hGi hG hf).lpPointwiseClosure
  have hne : Nonempty ↥(EmpiricalProcess.lpPointwiseClosure 2 P 𝓕) := by
    obtain ⟨f, hf⟩ := ‹Nonempty 𝓕›
    exact ⟨⟨f, subset_lpPointwiseClosure 2 P 𝓕 hf⟩⟩
  refine hL2.isDonsker (fun f hf => ?_) hGi fun f hf z => ?_
  · obtain ⟨u, hu, hconv, -⟩ := hf
    exact measurable_of_tendsto_metrizable (fun m => hFm _ (hu m)) (tendsto_pi_nhds.2 hconv)
  · obtain ⟨u, hu, hconv, -⟩ := hf
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp (hconv z)) fun m => hG _ (hu m) z

/-- **Non-vacuity**: a single measurable function in `L₂(P)` forms a `P`-Donsker class
(`isDonskerL2_of_finite` and `IsDonskerL2.isDonsker` with envelope `|f|`), so the hypotheses of
`IsDonsker.isDonskerL2` are met, and it returns the `L₂(P)` form. -/
theorem isDonsker_singleton {f : 𝒳 → ℝ} (hfm : Measurable f) (hf2 : MemLp f 2 P) :
    IsDonsker P ({f} : Set (𝒳 → ℝ)) := by
  have h2 : ∀ g ∈ ({f} : Set (𝒳 → ℝ)), MemLp g 2 P := fun g hg => by
    rw [mem_singleton_iff.1 hg]; exact hf2
  exact (isDonskerL2_of_finite (finite_singleton f) h2).isDonsker
    (fun g hg => by rw [mem_singleton_iff.1 hg]; exact hfm) (hf2.integrable one_le_two).abs
    fun g hg z => by rw [mem_singleton_iff.1 hg]

example {f : 𝒳 → ℝ} (hfm : Measurable f) (hf2 : MemLp f 2 P) :
    IsDonskerL2 P ({f} : Set (𝒳 → ℝ)) :=
  (isDonsker_singleton hfm hf2).isDonskerL2 (fun g hg => by rw [mem_singleton_iff.1 hg]; exact hfm)
    (fun g hg => by rw [mem_singleton_iff.1 hg]; exact hf2) (M := |∫ x, f x ∂P|)
    fun g hg => by rw [mem_singleton_iff.1 hg]

end Consequences

end EmpiricalProcess
