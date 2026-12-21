/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosCriticalEstimate

/-!
# Fang and Santos (2019): the critical value `c⋆` over an infinite family of sets

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Section 3.4.2 (pp. 395–397), Example 2.2 (cont.) (p. 397: "any `c⋆` satisfying
`P(G_ψ(b₀) + G_b'E[Z(Y_l + (Y_u − Y_l)(1{b₀'Z > 0} + 1{Z ∈ A}))] < c⋆) ≤ α` for all sets
`A ⊆ {z : z'b₀ = 0}` can be used as a critical value"); Supplementary Appendix pp. 30–31,
(S.144)–(S.147), and "a consistent estimator for `c⋆` may be obtained by appropriately
modifying `φ̂'_n`".

## Setting

As in `Literature/FangSantosCriticalEstimate.lean`, a lower-tailed test of `H₀ : φ(θ) ≥ c₀`
rejects when `r_n(φ(θ̂_n) − c₀)` is below a critical value, and the local limit increment
`φ'(G₀ + θ') − φ'(θ')` is bounded below by one of a family of functionals `W_v`, `v ∈ V` (one for
each candidate set `A`); the relevant `v` is unknown. Each `W_v` is estimated by `Ŵ_{n,v}`, its
`α`-quantile by the bootstrap quantile `q̂_{n,v}`, and `c⋆ = inf_{v ∈ V} q_v` by
`ĉ_n = inf_{v ∈ V} q̂_{n,v}`. Here the index set `V` is arbitrary (in Example 2.2 it can be the
set of all directions `v`, so that every half-space set `A_v = {z : b₀'z = 0, v'z > 0}` is
included); `Literature/FangSantosCriticalEstimate.lean` treats a finite `V`.

## Main results

* `HadamardDirDiff.limsup_lowerRejection_local_le_of_forall_le_genInv` — **local size with an
  infinite family, pointwise hypotheses only**: if each `q̂_{n,v}` is consistent (Theorem 3.2
  for each `v` separately) and the critical value `ĉ_n` is at most every `q̂_{n,v}`, then
  `limsup P*(reject) ≤ P(W(G₀) ≤ c)` for every `c ≥ inf_{v ∈ V} q_v`. Only the upper half of
  the consistency of `ĉ_n` is needed for size, and it needs no uniformity in `v`.
* `HadamardDirDiff.limsup_lowerRejection_local_le_sInf_genInv` — the same with
  `ĉ_n = inf_{v ∈ V} q̂_{n,v}` and `c⋆ = inf_{v ∈ V} q_v` (as `sInf` of the image), assuming the
  family of bootstrap quantiles bounded below.
* `tendsto_measure_abs_sInf_genInv_sub` — **consistency of `ĉ_n` for an infinite family**:
  `ĉ_n → c⋆` in outer probability under a uniform quantile margin (the cdf of each `W_v(G₀)`
  crosses `α` at `q_v` with a gap `δ(ε)` not depending on `v`) and uniform bootstrap
  consistency (`P*(sup_{v ∈ V} d_BL > ε) → 0`). For finite `V` both hold as soon as they hold
  for each `v`; this extends `tendsto_measure_abs_inf'_genInv_sub`.
* `intervalRegression_limsup_lowerRejection_local_le_sInf_genInv` and its `_le_ofReal` form —
  **Example 2.2 with any set `V` of directions** (no finiteness, no representation hypothesis):
  with `V = F` all half-space sets of (S.146) are used, as in the paper's requirement over the
  sets `A`.
* `intervalRegression_limsup_lowerRejection_sInf_genInv_example` — non-vacuity with `V = ℝ`
  (uncountably many directions) in the one-point kink design of
  `intervalRegression_limsup_lowerRejection_inf'_genInv_example`. Since `F = ℝ`, the sets `A_v`
  take only two distinct values (`v > 0`, `v ≤ 0`): the example exercises the infimum over an
  infinite index set, not infinitely many distinct functionals `W_v`.
* `tendsto_measure_abs_sInf_genInv_sub_example` — non-vacuity of the consistency theorem with
  `V = ℕ` and infinitely many distinct limit laws; its conditional laws are Dirac masses, not
  tied to a bootstrap.

## Relation to the paper

* The paper requires `P(W_A(G₀) < c⋆) ≤ α` for all `A ⊆ {z : z'b₀ = 0}`; here the sets are the
  half-spaces `A_v` (as in `intervalRegression_limsup_lowerRejection_local_le_inf'_genInv`), which
  include the set `{b₀'z = 0, Δ'z > 0}` used by the paper's argument; with `V = F` all of them
  are used. The size bound is `P(W_{v₀}(G₀) ≤ c⋆)` (`≤` rather than `<`), at most `α` when no
  `q_v = c⋆` is an atom (see the `_le_ofReal` theorem).
* The paper does not state how `c⋆` is estimated. Consistency of `ĉ_n` over an infinite family
  is proved under explicit uniformity hypotheses, which are not derived for Example 2.2.
* Each `q̂_{n,v}` is the generalized inverse of the conditional cdf at `α`; `ĉ_n` is the `sInf`
  of the set `{q̂_{n,v} : v ∈ V}`, which is the infimum when that set is bounded below.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem)
open scoped ENNReal NNReal

section Uniform

/-- If `|a_v − b_v| ≤ ε` on a nonempty `V` and `b` is bounded below on `V`, the infima differ by
at most `ε`. -/
private theorem abs_sInf_image_sub_le {ι : Type*} {V : Set ι} (hV : V.Nonempty) {a b : ι → ℝ}
    (hb : BddBelow (b '' V)) {ε : ℝ} (h : ∀ v ∈ V, |a v - b v| ≤ ε) :
    |sInf (a '' V) - sInf (b '' V)| ≤ ε := by
  have hb' : ∀ v ∈ V, sInf (b '' V) ≤ b v := fun v hv => csInf_le hb (mem_image_of_mem b hv)
  have ha : BddBelow (a '' V) := ⟨sInf (b '' V) - ε, by
    rintro _ ⟨v, hv, rfl⟩
    have := (abs_le.1 (h v hv)).1
    linarith [hb' v hv]⟩
  have h1 : sInf (b '' V) - ε ≤ sInf (a '' V) := le_csInf (hV.image a) (by
    rintro _ ⟨v, hv, rfl⟩
    have := (abs_le.1 (h v hv)).1
    linarith [hb' v hv])
  have h2 : sInf (a '' V) - ε ≤ sInf (b '' V) := le_csInf (hV.image b) (by
    rintro _ ⟨v, hv, rfl⟩
    have := (abs_le.1 (h v hv)).2
    linarith [csInf_le ha (mem_image_of_mem a hv)])
  rw [abs_le]
  constructor <;> linarith

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Consistency of the estimated critical value over an infinite family**: for any nonempty
index set `V`, conditional laws `ν_{v,n}(ω)` consistent for `M_v` uniformly in `v`
(`P*(∃ v ∈ V, d_BL(ν_{v,n}, M_v) > ε) → 0`), and a uniform quantile margin
(`F_v(q_v − ε) + δ ≤ p ≤ F_v(q_v + ε) − δ` for all `v ∈ V`, with `δ = δ(ε) > 0`; `F_v` the cdf of
`M_v`), and `q` bounded below on `V`, the infimum over `V` of the `p`-quantiles of `ν_{v,n}(ω)`
converges in outer probability to `c⋆ = inf_{v ∈ V} q_v`. This is the estimator of `c⋆` of
Fang and Santos (2019), p. 397, for an infinite family of sets `A`. -/
theorem tendsto_measure_abs_sInf_genInv_sub {ι : Type*} {V : Set ι} (hV : V.Nonempty)
    {ν : ι → ∀ n, Ω n → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∀ ω, ∀ v ∈ V, IsProbabilityMeasure (ν v n ω)) {M : ι → Measure ℝ}
    [∀ v, IsProbabilityMeasure (M v)] {p : ℝ} {q : ι → ℝ} (hqb : BddBelow (q '' V))
    (hq : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V,
      (M v).real (Iic (q v - ε)) + δ ≤ p ∧ p + δ ≤ (M v).real (Iic (q v + ε)))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ∃ v ∈ V, ε < dBL (ν v n ω) (M v)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |sInf ((fun v =>
      genInv (fun x => (ν v n ω).real (Iic x)) p) '' V) - sInf (q '' V)|}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hqδ⟩ := hq (ε / 2 / 2) (by positivity)
  set η : ℝ := min (ε / 2 / 2) 1 * δ with hηdef
  have hη : 0 < η := mul_pos (lt_min (by positivity) one_pos) hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hboot (η / 2) (by positivity)) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hν] with n hn
  refine measure_mono fun ω hω => ?_
  by_contra hcon
  have hcon' : ∀ v ∈ V, dBL (ν v n ω) (M v) ≤ η / 2 := fun v hv =>
    not_lt.1 fun h => hcon ⟨v, hv, h⟩
  have hv : ∀ v ∈ V, |genInv (fun x => (ν v n ω).real (Iic x)) p - q v| ≤ ε / 2 := by
    intro v hv
    have := hn ω v hv
    obtain ⟨h1, h2⟩ := hqδ v hv
    refine abs_genInv_measureReal_Iic_sub_le (ν := ν v n ω) (M := M v) (by positivity) ?_
    have hmin : δ ≤ min (p - (M v).real (Iic (q v - ε / 2 / 2)))
        ((M v).real (Iic (q v + ε / 2 / 2)) - p) := le_min (by linarith) (by linarith)
    calc dBL (ν v n ω) (M v) ≤ η / 2 := hcon' v hv
      _ < η := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin (le_min (by positivity) zero_le_one)
  have := abs_sInf_image_sub_le hV hqb hv
  have hω' : ε < |sInf ((fun v => genInv (fun x => (ν v n ω).real (Iic x)) p) '' V) -
    sInf (q '' V)| := hω
  linarith

end Uniform

section LowerTestInfinite

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {φ : D → ℝ} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → ℝ}

/-- **Local size with an estimated critical value over an infinite family** (Fang and Santos
(2019), Section 3.4.2, pp. 395–397; Example 2.2 (cont.), p. 397; Supplementary Appendix
pp. 30–31). Setting as in `HadamardDirDiff.limsup_lowerRejection_local_le_inf'_genInv`, but with an
arbitrary index set `V` of functionals `W_v` and pointwise (in `v`) hypotheses: continuity of
`W_v`, measurability and Assumption 4 for `Ŵ_{·,v}`, and a unique `α`-quantile `q_v` of the law
of `W_v(G₀)`, for each `v ∈ V`. Let the critical value `ĉ_n` be at most every bootstrap
quantile `q̂_{n,v}`, `v ∈ V` (e.g. their infimum), and let `c ≥ inf_{v ∈ V} q_v` (for every
`ε > 0` some `q_v < c + ε`). Then for every measurable `W` with
`W ≤ φ'(· + θ') − φ'(θ')` `L`-a.e. (e.g. `W = W_{v₀}`, `v₀` unknown and not necessarily in `V`),
`limsup P*(r_n(φ(θ̂_n) − c₀) < ĉ_n) ≤ L{W ≤ c}`. No uniformity in `v` is needed. -/
theorem HadamardDirDiff.limsup_lowerRejection_local_le_of_forall_le_genInv
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ φ (θs n))
    {ι : Type*} (V : Set ι) {Wf : ι → D → ℝ}
    (hWc : ∀ v ∈ V, Continuous (Wf v)) {D₁ : Set D}
    (hcptL : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₁ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {Wt : ℕ → Type*} [∀ n, MeasurableSpace (Wt n)] {ξ : ∀ n, Measure (Wt n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → Wt n → D}
    {Wh : ι → ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hWhm : ∀ v ∈ V, ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => Wh v n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : ∀ v ∈ V, DerivEstConsistent μ (Wh v) (Wf v) D₁) {α : ℝ} {q : ι → ℝ}
    (hq : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → (L.map (Wf v)).real (Iic (q v - ε)) < α ∧
      α < (L.map (Wf v)).real (Iic (q v + ε)))
    {c : ℝ} (hc : ∀ ε : ℝ, 0 < ε → ∃ v ∈ V, q v < c + ε) {ch : ∀ n, Ω n → ℝ}
    (hch : ∀ᶠ n in atTop, ∀ ω, ∀ v ∈ V, ch n ω ≤
      genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α)
    {W : D → ℝ} (hWm : Measurable W) (hW : ∀ᵐ h ∂L, W h ≤ φ' (h + θ') - φ' θ') :
    limsup (fun n => μ n {ω | r n * (φ (θh n ω) - c₀) < ch n ω}) atTop ≤ L {h | W h ≤ c} := by
  have := WeakConv.isProbabilityMeasure hconv
  refine hφ.limsup_lowerRejection_local_le_of_tendsto hφ' hr hθs hθ' hlim hθh hconv hcpt hnull
    hWm hW fun ε hε => ?_
  obtain ⟨v, hv, hqv⟩ := hc (ε / 2) (by positivity)
  have hb := tendsto_measure_dBL_derivBootstrap_weights (hWc v hv) hGm (hWhm v hv) hcptL hboot
    (hA4 v hv)
  have hcons := tendsto_measure_abs_genInv_sub (μ := μ)
    (ν := fun n ω => (ξ n).map fun w => Wh v n ω (Gs n ω w)) (M := L.map (Wf v))
    (Eventually.of_forall fun _ _ => inferInstance) (hq v hv) hb (ε / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcons
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hch] with n hn
  refine measure_mono ?_
  intro ω hω
  change c + ε < ch n ω at hω
  have h1 := hn ω v hv
  show ε / 2 < |genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α - q v|
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- **The infimum critical value over an infinite family** (Fang and Santos (2019), p. 397):
`HadamardDirDiff.limsup_lowerRejection_local_le_of_forall_le_genInv` with
`ĉ_n = inf_{v ∈ V} q̂_{n,v}` and `c⋆ = inf_{v ∈ V} q_v` (as `sInf` of the images), for a
nonempty `V`, when for all large `n` and every data point the bootstrap quantiles are bounded
below on `V` (so that `ĉ_n` is their infimum). If `q` is not bounded below on `V` the bound holds
for every level, in particular for the value `sInf (q '' V) = 0` of the convention. -/
theorem HadamardDirDiff.limsup_lowerRejection_local_le_sInf_genInv
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧
      L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ φ (θs n))
    {ι : Type*} {V : Set ι} (hV : V.Nonempty) {Wf : ι → D → ℝ}
    (hWc : ∀ v ∈ V, Continuous (Wf v)) {D₁ : Set D}
    (hcptL : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₁ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {Wt : ℕ → Type*} [∀ n, MeasurableSpace (Wt n)] {ξ : ∀ n, Measure (Wt n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → Wt n → D}
    {Wh : ι → ∀ n, Ω n → D → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hWhm : ∀ v ∈ V, ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => Wh v n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : ∀ v ∈ V, DerivEstConsistent μ (Wh v) (Wf v) D₁) {α : ℝ} {q : ι → ℝ}
    (hq : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → (L.map (Wf v)).real (Iic (q v - ε)) < α ∧
      α < (L.map (Wf v)).real (Iic (q v + ε)))
    (hbdd : ∀ᶠ n in atTop, ∀ ω, BddBelow ((fun v =>
      genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α) '' V))
    {W : D → ℝ} (hWm : Measurable W) (hW : ∀ᵐ h ∂L, W h ≤ φ' (h + θ') - φ' θ') :
    limsup (fun n => μ n {ω | r n * (φ (θh n ω) - c₀) < sInf ((fun v =>
      genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α) '' V)})
      atTop ≤ L {h | W h ≤ sInf (q '' V)} := by
  refine hφ.limsup_lowerRejection_local_le_of_forall_le_genInv hφ' hr hθs hθ' hlim hθh hconv
    hcpt hnull V hWc hcptL hGm hWhm hboot hA4 hq (fun ε hε => ?_) ?_ hWm hW
  · obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hV.image q)
      (show sInf (q '' V) < sInf (q '' V) + ε by linarith)
    exact ⟨v, hv, hlt⟩
  · filter_upwards [hbdd] with n hn ω v hv
    exact csInf_le (hn ω) (mem_image_of_mem _ hv)

end LowerTestInfinite

section IntervalRegressionInfinite

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → F} {Yl Yu : Ω → ℝ}
  (hZ : AEStronglyMeasurable Z P) (hYl : AEStronglyMeasurable Yl P)
  (hYu : AEStronglyMeasurable Yu P) (hw : Integrable (intervalRegEnvelope Z Yl Yu) P)
include hZ hYl hYu hw

/-- **Example 2.2 (cont.), the test of (37) with the critical value estimated over any set of
directions** (Fang and Santos (2019), p. 397; Supplementary Appendix pp. 30–31). As
`intervalRegression_limsup_lowerRejection_local_le_inf'_genInv`, but `V` is any nonempty set of
directions (for instance all of `F`, so that every half-space set
`A_v = {z : b₀'z = 0, v'z > 0}` of (S.146) is used) and no representation hypothesis is made:
`ĉ_n = inf_{v ∈ V} q̂_{n,v}`, `c⋆ = inf_{v ∈ V} q_v`. If `P(W_u(G₀) ≤ c⋆) ≤ β` at the direction
`u = θ'_b` (unknown in practice, so in applications one checks it for every `u ∈ F`, as in the
`_le_ofReal` corollary), the asymptotic local size is
at most `β`. Assumed in addition: the bootstrap quantiles are bounded below on `V` for all large
`n`. -/
theorem intervalRegression_limsup_lowerRejection_local_le_sInf_genInv
    (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω)
    {B : Set F} [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)]
    (hB : Bornology.IsBounded B) {b₀ : F} (hb₀ : b₀ ∈ B)
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → F × LInf B} (hθs : ∀ᶠ n in atTop, (θs n).1 ∈ B) {θ' : F × LInf B}
    (hθ' : θ'.2 ∈ evalContSubmodule (linfEval ℝ B) B b₀)
    (hlim : Tendsto (fun n => r n • (θs n - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop (𝓝 θ'))
    {θh : ∀ n, Ωn n → F × LInf B} (hθh : ∀ n ω, (θh n ω).1 ∈ B) {L : Measure (F × LInf B)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ linfEval ℝ B (θs n).1 (θs n).2)
    {V : Set F} (hV : V.Nonempty) {D₁ : Set (F × LInf B)}
    (hcptL : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₁ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {Wt : ℕ → Type*} [∀ n, MeasurableSpace (Wt n)] {ξ : ∀ n, Measure (Wt n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ωn n → Wt n → F × LInf B}
    {Wh : F → ∀ n, Ωn n → F × LInf B → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hWhm : ∀ v ∈ V, ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => Wh v n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : ∀ v ∈ V, DerivEstConsistent μ (Wh v) (intervalRegLowerDeriv P Z Yl Yu B b₀ v) D₁)
    {α : ℝ} {q : F → ℝ}
    (hq : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε →
      (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)).real (Iic (q v - ε)) < α ∧
      α < (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)).real (Iic (q v + ε)))
    (hbdd : ∀ᶠ n in atTop, ∀ ω, BddBelow ((fun v =>
      genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α) '' V))
    {β : ℝ≥0∞}
    (hsize : L {h | intervalRegLowerDeriv P Z Yl Yu B b₀ θ'.1 h ≤ sInf (q '' V)} ≤ β) :
    limsup (fun n => μ n {ω | r n * (linfEval ℝ B (θh n ω).1 (θh n ω).2 - c₀) <
      sInf ((fun v =>
        genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α) '' V)})
      atTop ≤ β := by
  have hdd := hadamardDirDiff_intervalRegression hZ hYl hYu hw hB hb₀
  have hmem : θ' ∈ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
      Set (F × LInf B)) := ⟨Submodule.mem_top, hθ'⟩
  refine le_trans ?_ hsize
  exact HadamardDirDiff.limsup_lowerRejection_local_le_sInf_genInv
    (φ' := intervalRegFullDeriv P Z Yl Yu B b₀) hdd
    (continuous_intervalRegFullDeriv hZ hYl hYu hw B b₀) hr hθs hmem hlim hθh hconv hcpt hnull
    hV (fun v _ => continuous_intervalRegLowerDeriv hZ hYl hYu hw B b₀ v) hcptL hGm hWhm
    hboot hA4 hq hbdd (continuous_intervalRegLowerDeriv hZ hYl hYu hw B b₀ θ'.1).measurable
    (ae_of_all _ fun h => intervalRegLowerDeriv_le_sub hZ hYl hYu hw hle b₀ h θ')

/-- **Example 2.2 with all directions: local size `α`** (Fang and Santos (2019), p. 397). With
`V = F` (every half-space set `A_v` of (S.146)), under the hypotheses of
`intervalRegression_limsup_lowerRejection_local_le_sInf_genInv`, if for every `u` with
`q_u = c⋆ = inf_v q_v` the point `q_u` is not an atom of the law of `W_u(G₀)`, then
`limsup P*(r_n(φ(θ̂_n) − c₀) < ĉ_n) ≤ α`. -/
theorem intervalRegression_limsup_lowerRejection_local_le_sInf_genInv_le_ofReal
    (hle : ∀ᵐ ω ∂P, Yl ω ≤ Yu ω)
    {B : Set F} [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)]
    (hB : Bornology.IsBounded B) {b₀ : F} (hb₀ : b₀ ∈ B)
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θs : ℕ → F × LInf B} (hθs : ∀ᶠ n in atTop, (θs n).1 ∈ B) {θ' : F × LInf B}
    (hθ' : θ'.2 ∈ evalContSubmodule (linfEval ℝ B) B b₀)
    (hlim : Tendsto (fun n => r n • (θs n - (b₀, intervalRegCritLInf P Z Yl Yu B hB hw)))
      atTop (𝓝 θ'))
    {θh : ∀ n, Ωn n → F × LInf B} (hθh : ∀ n ω, (θh n ω).1 ∈ B) {L : Measure (F × LInf B)}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L.map (fun h => h + θ') Kᶜ ≤ ENNReal.ofReal η)
    {c₀ : ℝ} (hnull : ∀ᶠ n in atTop, c₀ ≤ linfEval ℝ B (θs n).1 (θs n).2)
    {D₁ : Set (F × LInf B)}
    (hcptL : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₁ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {Wt : ℕ → Type*} [∀ n, MeasurableSpace (Wt n)] {ξ : ∀ n, Measure (Wt n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ωn n → Wt n → F × LInf B}
    {Wh : F → ∀ n, Ωn n → F × LInf B → ℝ}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hWhm : ∀ v, ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => Wh v n ω (Gs n ω w)) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0))
    (hA4 : ∀ v, DerivEstConsistent μ (Wh v) (intervalRegLowerDeriv P Z Yl Yu B b₀ v) D₁)
    {α : ℝ} {q : F → ℝ}
    (hq : ∀ v, ∀ ε : ℝ, 0 < ε →
      (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)).real (Iic (q v - ε)) < α ∧
      α < (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ v)).real (Iic (q v + ε)))
    (hqb : BddBelow (range q))
    (hbdd : ∀ᶠ n in atTop, ∀ ω, BddBelow (range fun v =>
      genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α))
    (hatom : ∀ u, q u = sInf (range q) →
      (L.map (intervalRegLowerDeriv P Z Yl Yu B b₀ u)) {q u} = 0) :
    limsup (fun n => μ n {ω | r n * (linfEval ℝ B (θh n ω).1 (θh n ω).2 - c₀) <
      sInf (range fun v =>
        genInv (fun x => ((ξ n).map fun w => Wh v n ω (Gs n ω w)).real (Iic x)) α)})
      atTop ≤ ENNReal.ofReal α := by
  have := WeakConv.isProbabilityMeasure hconv
  simp only [← image_univ] at hqb hbdd hatom ⊢
  refine intervalRegression_limsup_lowerRejection_local_le_sInf_genInv hZ hYl hYu hw hle hB hb₀
    hr hθs hθ' hlim hθh hconv hcpt hnull univ_nonempty hcptL hGm (fun v _ => hWhm v) hboot
    (fun v _ => hA4 v) (fun v _ => hq v) hbdd ?_
  generalize θ'.1 = u
  have hm := (continuous_intervalRegLowerDeriv hZ hYl hYu hw B b₀ u).measurable
  refine le_of_eq_of_le (Measure.map_apply hm (measurableSet_Iic (a := sInf (q '' univ)))).symm ?_
  refine measure_Iic_le_ofReal_of_forall_sub_lt (fun ε hε => (hq u ε hε).1) ?_
  rcases (csInf_le hqb (mem_image_of_mem q (mem_univ u))).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hatom u h.symm⟩

end IntervalRegressionInfinite

section InfiniteExample

/-- For `y < 1`, `max{−1, min{x, 1}} ≤ y` forces `x ≤ y`. -/
private theorem clamp_le_subset_Iic_aux {y : ℝ} (hy : y < 1) :
    {x : ℝ | max (-1) (min x 1) ≤ y} ⊆ Iic y := by
  intro x hx
  by_contra hxy
  have h1 : y < x := lt_of_not_ge hxy
  have : y < min x 1 := lt_min h1 hy
  exact absurd hx (not_le.2 (lt_of_lt_of_le this (le_max_right _ _)))

/-- For `−1 ≤ y`, `x ≤ y` implies `max{−1, min{x, 1}} ≤ y`. -/
private theorem Iic_subset_clamp_le_aux {y : ℝ} (hy : -1 ≤ y) :
    Iic y ⊆ {x : ℝ | max (-1) (min x 1) ≤ y} :=
  fun x (hx : x ≤ y) => max_le hy ((min_le_left x 1).trans hx)

/-- The law of `s · max{−1, min{N, 1}}`, `N ∼ N(0, 1)`, `s > 0`, has the unique `Φ(a)`-quantile
`a s` for `−1 < a < 1`. -/
private theorem measureReal_map_clamp_mul_Iic_aux {a s : ℝ} (ha1 : -1 < a) (ha2 : a < 1)
    (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ((gaussianReal 0 1).map fun x => max (-1) (min x 1) * s).real (Iic (a * s - ε)) <
        (gaussianReal 0 1).real (Iic a) ∧
      (gaussianReal 0 1).real (Iic a) <
        ((gaussianReal 0 1).map fun x => max (-1) (min x 1) * s).real (Iic (a * s + ε)) := by
  have hm : Measurable fun x : ℝ => max (-1) (min x 1) * s :=
    ((measurable_const.max (measurable_id.min measurable_const)).mul_const s)
  have e : ∀ t, ((gaussianReal 0 1).map fun x => max (-1) (min x 1) * s).real (Iic t) =
      (gaussianReal 0 1).real ((fun x => max (-1) (min x 1) * s) ⁻¹' Iic t) := fun t => by
    rw [measureReal_def, Measure.map_apply hm measurableSet_Iic]; rfl
  rw [e, e]
  have hεs : 0 < ε / s := div_pos hε hs
  constructor
  · refine lt_of_le_of_lt (measureReal_mono ?_) (measureReal_gaussianReal_Iic_lt
      (show a - ε / s < a by linarith))
    refine fun x (hx : max (-1) (min x 1) * s ≤ a * s - ε) =>
      clamp_le_subset_Iic_aux (by linarith) ?_
    show max (-1) (min x 1) ≤ a - ε / s
    have h := (le_div_iff₀ hs).2 hx
    rwa [sub_div, mul_div_assoc, div_self hs.ne', mul_one] at h
  · set m := min (a + ε / s) ((a + 1) / 2)
    have ham : a < m := lt_min (by linarith) (by linarith)
    refine lt_of_lt_of_le (measureReal_gaussianReal_Iic_lt ham) (measureReal_mono ?_)
    intro x hx
    have h1 : max (-1) (min x 1) ≤ m := Iic_subset_clamp_le_aux (by linarith) hx
    have h2 : m ≤ a + ε / s := min_le_left _ _
    show max (-1) (min x 1) * s ≤ a * s + ε
    have := mul_le_mul_of_nonneg_right (h1.trans h2) hs.le
    rwa [add_mul, div_mul_cancel₀ _ hs.ne'] at this

variable [MeasurableSpace (ℝ × LInf (Icc (-1 : ℝ) 1))] [BorelSpace (ℝ × LInf (Icc (-1 : ℝ) 1))]

/-- **Non-vacuity of `intervalRegression_limsup_lowerRejection_local_le_sInf_genInv` with
uncountably many directions** (`V = ℝ`, every half-space set `A_v`), with the estimators `Ŵ_{n,v}`
and every hypothesis discharged. The design is that of
`intervalRegression_limsup_lowerRejection_inf'_genInv_example`: `Z = 1`, `Y_l = 1`, `Y_u = 2`,
`b₀ = 0`, `B = [−1, 1]` (a kink: `P(b₀'Z = 0) = 1`, nonlinear derivative (15)); data
`x ∼ N(0, 1)`, `r_n = (n + 1)²`, `θ̂_n = θ₀ + r_n⁻¹ (c(x), g)`, `c(x) = max{−1, min{x, 1}}`,
`g(b) = b`, `θ_n = θ₀`, `c₀ = 0`, exact bootstrap draws, `Ŵ_{n,v} = intervalRegLowerDerivEst`
with `b̂_n = θ̂_{n,b}` and `κ_n = n + 1`. The critical value is the infimum over all `v ∈ ℝ` of
the bootstrap quantiles; no finite representative family is supplied. For `−1 < a < 1` and
`α = Φ(a)` the asymptotic size is at most `Φ(a)`.

Limits of the example. Since `F = ℝ`, the sets `A_v` take only two distinct values (`v > 0`,
`v ≤ 0`), so the functionals `W_v` take only two distinct values: the example exercises the
infimum over an infinite index set, not infinitely many distinct functionals `W_v` (the two
values are used in the proof only to show that the bootstrap quantiles are bounded below).
Further degeneracies: `θ_n = θ₀` and `θ' = 0`, so there is no local alternative; the bootstrap
is exact, its draw independent of the data; `r_n = (n + 1)²` is an artefact of the construction;
the pre-test never errs; and `Z`, `Y_l`, `Y_u` are constant. -/
theorem intervalRegression_limsup_lowerRejection_sInf_genInv_example {a : ℝ} (ha1 : -1 < a)
    (ha2 : a < 1) :
    let g : LInf (Icc (-1 : ℝ) 1) := linfOfFun fun t => (t : ℝ)
    let θ₀ : ℝ × LInf (Icc (-1 : ℝ) 1) := ((0 : ℝ), intervalRegCritLInf (gaussianReal 0 1)
      (fun _ : ℝ => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1) 1)
      (Metric.isBounded_Icc _ _) (integrable_const _))
    let X : ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun x =>
      fstLineMap _ (max (-1) (min x 1)) + ((0 : ℝ), g)
    let θh : ℕ → ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) := fun n x => θ₀ + (((n : ℝ) + 1) ^ 2)⁻¹ • X x
    let Wh : ℝ → ℕ → ℝ → ℝ × LInf (Icc (-1 : ℝ) 1) → ℝ := fun v n x h =>
      intervalRegLowerDerivEst (fun _ => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) n
        ((n : ℝ) + 1) (((n : ℝ) + 1) ^ 2) (θh n x).1 v h
    limsup (fun n : ℕ => gaussianReal 0 1 {x | ((n : ℝ) + 1) ^ 2 *
      (linfEval ℝ (Icc (-1 : ℝ) 1) (θh n x).1 (θh n x).2 - 0) <
        sInf ((fun v =>
          genInv (fun y => ((gaussianReal 0 1).map fun w => Wh v n x (X w)).real (Iic y))
            ((gaussianReal 0 1).real (Iic a))) '' univ)}) atTop ≤
      gaussianReal 0 1 (Iic a) := by
  intro g θ₀ X θh Wh
  have hg : ∀ t : Icc (-1 : ℝ) 1, g t = t := linfOfFun_apply (M := 1) fun t =>
    abs_le.2 ⟨t.2.1, t.2.2⟩
  have hg0 : linfEval ℝ (Icc (-1 : ℝ) 1) 0 g = 0 := by
    rw [linfEval_apply_of_mem (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1), hg]
  have hgmem : g ∈ evalContSubmodule (linfEval ℝ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) 0 := by
    rw [ZEstimator.mem_evalContSubmodule_linfEval_iff (by norm_num)]
    have : ⇑g = Subtype.val := funext hg
    rw [this]
    exact continuous_subtypeVal.continuousAt
  have hXc : Continuous X :=
    ((fstLineMap _).continuous.comp (continuous_const.max (continuous_id.min
      continuous_const))).add continuous_const
  have hclamp : ∀ x : ℝ, max (-1) (min x 1) ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Set (ℝ × LInf (Icc (-1 : ℝ) 1)),
      K = (fun t => fstLineMap (Icc (-1 : ℝ) 1) t + ((0 : ℝ), g)) '' Icc (-1) 1 := ⟨_, rfl⟩
  have hXK : ∀ x, X x ∈ K := fun x => hKdef ▸ ⟨_, hclamp x, rfl⟩
  have hK : IsCompact K :=
    hKdef ▸ isCompact_Icc.image ((fstLineMap _).continuous.add continuous_const)
  have hKD : K ⊆ ((⊤ : Submodule ℝ ℝ).prod
      (evalContSubmodule (linfEval ℝ (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) 0) :
        Set (ℝ × LInf (Icc (-1 : ℝ) 1))) := by
    rw [hKdef]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.add_mem _
      (SetLike.coe_subset_coe.2 (fstLineSubmodule_le 0) (mem_fstLineSubmodule.2 ⟨x, rfl⟩))
      (Submodule.mem_prod.2 ⟨Submodule.mem_top, hgmem⟩)
  have hLK : (gaussianReal 0 1).map X Kᶜ = 0 := by
    rw [Measure.map_apply hXc.measurable hK.isClosed.measurableSet.compl,
      preimage_compl, preimage_eq_univ_iff.2 (range_subset_iff.2 hXK), compl_univ,
      measure_empty]
  have hr2 : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := fun n => by positivity
  have hconv : WeakConv (fun _ : ℕ => gaussianReal 0 1)
      (fun n x => ((n : ℝ) + 1) ^ 2 • (θh n x - θ₀)) atTop ((gaussianReal 0 1).map X) := by
    have : (fun (n : ℕ) (x : ℝ) => ((n : ℝ) + 1) ^ 2 • (θh n x - θ₀)) = fun _ => X := by
      funext n x
      simp only [θh]
      rw [add_sub_cancel_left, smul_inv_smul₀ (hr2 n).ne']
    rw [this]
    exact weakConv_const_map hXc.measurable
  -- the functionals `W_v` along `X`
  have hWX : ∀ v x, intervalRegLowerDeriv (gaussianReal 0 1) (fun _ : ℝ => (1 : ℝ))
      (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v (X x) =
        max (-1) (min x 1) * (1 + if 0 < v then 1 else 0) := by
    intro v x
    rw [intervalRegLowerDeriv_const_design]
    simp [X, fstLineMap_apply, hg0]
  have hWc : ∀ v, Continuous (intervalRegLowerDeriv (gaussianReal 0 1) (fun _ : ℝ => (1 : ℝ))
      (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v) := fun v =>
    continuous_intervalRegLowerDeriv aestronglyMeasurable_const aestronglyMeasurable_const
      aestronglyMeasurable_const (integrable_const _) (Icc (-1 : ℝ) 1) 0 v
  have hlaw : ∀ v, ((gaussianReal 0 1).map X).map (intervalRegLowerDeriv (gaussianReal 0 1)
      (fun _ : ℝ => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 v) =
        (gaussianReal 0 1).map fun x => max (-1) (min x 1) *
          (1 + if 0 < v then (1 : ℝ) else 0) := by
    intro v
    rw [Measure.map_map (hWc v).measurable hXc.measurable]
    congr 1
    funext x
    exact hWX v x
  have hs : ∀ v : ℝ, (0 : ℝ) < 1 + if 0 < v then 1 else 0 := fun v => by
    split_ifs <;> norm_num
  have h := intervalRegression_limsup_lowerRejection_local_le_sInf_genInv
    (P := gaussianReal 0 1) (Z := fun _ : ℝ => (1 : ℝ)) (Yl := fun _ => 1) (Yu := fun _ => 2)
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (integrable_const _) (Eventually.of_forall fun _ => by norm_num)
    (Metric.isBounded_Icc _ _) (b₀ := 0) (by norm_num) (μ := fun _ : ℕ => gaussianReal 0 1)
    (r := fun n : ℕ => ((n : ℝ) + 1) ^ 2)
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    (θs := fun _ => θ₀) (Eventually.of_forall fun _ => by simp [θ₀]) (θ' := 0) (zero_mem _)
    (by simp only [θ₀, sub_self, smul_zero]; exact tendsto_const_nhds) (θh := θh)
    (fun n x => ?_) hconv
    (fun η hη => ⟨_, hK, hKD, ?_⟩) (c₀ := 0) (Eventually.of_forall fun _ => ?_)
    (V := univ) univ_nonempty
    (fun η hη => ⟨_, hK, hKD, ?_⟩) (ξ := fun _ => gaussianReal 0 1) (Gs := fun _ _ => X)
    (Wh := Wh) (Eventually.of_forall fun _ _ => hXc.aemeasurable)
    (fun v _ => Eventually.of_forall fun n x =>
      ((continuous_intervalRegLowerDerivEst _ _ _ _ _ _ _ _ _).comp hXc).aemeasurable)
    (fun ε hε => ?_) (fun v _ => ?_) (α := (gaussianReal 0 1).real (Iic a))
    (q := fun v => a * (1 + if 0 < v then 1 else 0)) (fun v _ ε hε => ?_)
    (Eventually.of_forall fun n x => ?_) (β := gaussianReal 0 1 (Iic a)) ?_
  · exact h
  · -- `θ̂_n ∈ B × ℓ^∞(B)`
    have hle : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [n.cast_nonneg' (α := ℝ)])
    have h0 : 0 ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by positivity
    obtain ⟨h1, h2⟩ := hclamp x
    simp only [θh, θ₀, X, Prod.fst_add, Prod.smul_fst, fstLineMap_apply, smul_eq_mul, zero_add,
      add_zero]
    constructor <;> nlinarith
  · have e : (fun h : ℝ × LInf (Icc (-1 : ℝ) 1) => h + 0) = id := funext fun h => add_zero h
    rw [e, Measure.map_id, hLK]
    exact zero_le
  · show (0 : ℝ) ≤ linfEval ℝ (Icc (-1 : ℝ) 1) θ₀.1 θ₀.2
    rw [linfEval_intervalRegCritLInf (Metric.isBounded_Icc _ _) (integrable_const _)
      (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    simp [intervalRegCrit, intervalRegIntegrand]
  · rw [hLK]; exact zero_le
  · -- the bootstrap is exact
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
    symm
    refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun x hx => ?_)
    have hx' : ε < dBL ((gaussianReal 0 1).map X) ((gaussianReal 0 1).map X) := hx
    rw [(dBL_eq_zero_iff _ _).2 rfl] at hx'
    linarith
  · -- Assumption 4 for `Ŵ_{n,v}`
    refine derivEstConsistent_intervalRegLowerDerivEst (P := gaussianReal 0 1)
      (zf := fun _ : Unit => (1 : ℝ)) (ylf := fun _ => 1) (yuf := fun _ => 2)
      (X := fun _ (_ : ℝ) => ()) measurable_const measurable_const measurable_const
      (fun _ => measurable_const) (fun _ _ _ => indepFun_const_left () _)
      (fun _ => IdentDistrib.refl aemeasurable_const) (integrable_const _)
      (B := Icc (-1 : ℝ) 1) (b₀ := 0) (by rw [interior_Icc]; constructor <;> norm_num)
      (r := fun n : ℕ => ((n : ℝ) + 1) ^ 2) (κ := fun n : ℕ => (n : ℝ) + 1)
      (bh := fun n x => (θh n x).1) (fun η hη => ⟨1, Eventually.of_forall fun n => ?_⟩)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      (Eventually.of_forall hr2) ?_ v
    · refine le_of_eq_of_le ?_ zero_le
      refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun x hx => ?_)
      have hx' : 1 < ((n : ℝ) + 1) ^ 2 * ‖(θh n x).1 - 0‖ := hx
      simp only [θh, θ₀, X, Prod.fst_add, Prod.smul_fst, fstLineMap_apply, smul_eq_mul,
        zero_add, add_zero, sub_zero, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.2 (hr2 n)), ← mul_assoc, mul_inv_cancel₀ (hr2 n).ne', one_mul]
        at hx'
      exact absurd (abs_le.2 ⟨(hclamp x).1, (hclamp x).2⟩) (not_le.2 hx')
    · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  · -- the quantile condition
    rw [hlaw]
    exact measureReal_map_clamp_mul_Iic_aux ha1 ha2 (hs v) hε
  · -- the bootstrap quantiles take two values, so they are bounded below
    have hWh : ∀ v, Wh v = Wh (if 0 < v then 1 else -1) := by
      intro v
      funext m z h
      simp only [Wh, intervalRegLowerDerivEst]
      by_cases hv : 0 < v <;>
        simp [hv, show ¬ (0 : ℝ) < -1 by norm_num]
    refine ⟨min (genInv (fun y => ((gaussianReal 0 1).map fun w => Wh 1 n x (X w)).real (Iic y))
      ((gaussianReal 0 1).real (Iic a))) (genInv (fun y => ((gaussianReal 0 1).map fun w =>
        Wh (-1) n x (X w)).real (Iic y)) ((gaussianReal 0 1).real (Iic a))), ?_⟩
    rintro _ ⟨v, -, rfl⟩
    simp only
    rw [hWh v]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  · -- the size bound, at the direction `θ'_b = 0` (the argument works for every `u`)
    generalize ((0 : ℝ × LInf (Icc (-1 : ℝ) 1)).1) = u
    have hqb : BddBelow ((fun v : ℝ => a * (1 + if 0 < v then (1 : ℝ) else 0)) '' univ) := by
      refine ⟨min a (2 * a), ?_⟩
      rintro _ ⟨v, -, rfl⟩
      show min a (2 * a) ≤ a * (1 + if 0 < v then 1 else 0)
      split_ifs
      · linarith [min_le_right a (2 * a)]
      · linarith [min_le_left a (2 * a)]
    have hcl : IsClosed {h : ℝ × LInf (Icc (-1 : ℝ) 1) | intervalRegLowerDeriv (gaussianReal 0 1)
        (fun _ : ℝ => (1 : ℝ)) (fun _ => 1) (fun _ => 2) (Icc (-1 : ℝ) 1) 0 u h ≤
          sInf ((fun v : ℝ => a * (1 + if 0 < v then (1 : ℝ) else 0)) '' univ)} :=
      isClosed_le (hWc u) continuous_const
    refine (Measure.map_apply hXc.measurable hcl.measurableSet).trans_le ?_
    refine measure_mono fun x hx => ?_
    simp only [mem_preimage, mem_ofPred_eq, hWX] at hx
    have hle := csInf_le hqb (mem_image_of_mem _ (mem_univ u))
    have h1 : max (-1) (min x 1) ≤ a := by
      have := hx.trans hle
      exact le_of_mul_le_mul_right (by linarith) (hs u)
    exact clamp_le_subset_Iic_aux (by linarith) h1

end InfiniteExample

section UniformExample

/-- `d_BL(δ_a, δ_b) ≤ |a − b|` on `ℝ`. -/
private theorem dBL_dirac_le_abs (a b : ℝ) :
    dBL (Measure.dirac a) (Measure.dirac b) ≤ |a - b| := by
  have h := dBL_map_le_integral_dist (Measure.dirac ()) (F := fun _ : Unit => a)
    (F' := fun _ => b) measurable_const measurable_const (integrable_const _)
  simpa [Measure.map_const, Real.dist_eq] using h

private theorem measureReal_dirac_Iic (a b : ℝ) :
    (Measure.dirac a).real (Iic b) = if a ≤ b then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]

/-- **Non-vacuity of `tendsto_measure_abs_sInf_genInv_sub`** with an infinite family `V = ℕ`:
`M_v = δ_v` (unique median `q_v = v`, uniform margin `δ = 1/4` at `p = 1/2`), conditional laws
`ν_{v,n}(x) = δ_{v + c(x)/(n + 1)}` with `c(x) = max{−1, min{x, 1}}`, data `x ∼ N(0, 1)`. The
infimum over `v ∈ ℕ` of the medians of `ν_{v,n}(x)` converges in probability to
`inf_v q_v = 0`. -/
theorem tendsto_measure_abs_sInf_genInv_sub_example :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => gaussianReal 0 1 {x | ε < |sInf ((fun v : ℕ =>
      genInv (fun y => (Measure.dirac ((v : ℝ) + max (-1) (min x 1) / ((n : ℝ) + 1))).real
        (Iic y)) (1 / 2)) '' univ)|}) atTop (𝓝 0) := by
  have hinf : sInf ((fun v : ℕ => (v : ℝ)) '' univ) = 0 := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨0, mem_univ _, Nat.cast_zero⟩)
      (le_csInf ⟨0, 0, mem_univ _, Nat.cast_zero⟩ ?_)
    · rintro _ ⟨v, -, rfl⟩; exact Nat.cast_nonneg v
    · rintro _ ⟨v, -, rfl⟩; exact Nat.cast_nonneg v
  have h := tendsto_measure_abs_sInf_genInv_sub (μ := fun _ : ℕ => gaussianReal 0 1)
    (V := (univ : Set ℕ)) univ_nonempty
    (ν := fun v n x => Measure.dirac ((v : ℝ) + max (-1) (min x 1) / ((n : ℝ) + 1)))
    (Eventually.of_forall fun _ _ _ _ => inferInstance) (M := fun v => Measure.dirac (v : ℝ))
    (p := 1 / 2) (q := fun v => (v : ℝ))
    ⟨0, by rintro _ ⟨v, -, rfl⟩; exact Nat.cast_nonneg v⟩ (fun ε hε => ⟨1 / 4, by norm_num,
      fun v _ => by
        rw [measureReal_dirac_Iic, measureReal_dirac_Iic]
        split_ifs <;> first | (exfalso; linarith) | norm_num⟩) (fun ε hε => ?_)
  · intro ε hε
    simpa only [hinf, sub_zero] using h ε hε
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun x hx => ?_)
    obtain ⟨v, -, hv⟩ := hx
    have hd := dBL_dirac_le_abs ((v : ℝ) + max (-1) (min x 1) / ((n : ℝ) + 1)) v
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hc : |max (-1) (min x 1)| ≤ 1 :=
      abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    have hle : |(v : ℝ) + max (-1) (min x 1) / ((n : ℝ) + 1) - v| ≤ 1 / ((n : ℝ) + 1) := by
      rw [add_sub_cancel_left, abs_div, abs_of_pos hn1]
      exact div_le_div_of_nonneg_right hc hn1.le
    have hNn : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      Nat.one_div_le_one_div hn
    linarith

end UniformExample

end EmpiricalProcess
