/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodUniform

/-!
# Laws of the iterated logarithm through the delta method (§3.10.3)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10.3,
p. 525: the discussion of display (3.10.14) before Theorem 3.10.15, which obtains
`limsup_n r_n ‖P_n − P‖* / b_n ≤ 1` almost surely from a law of the iterated logarithm for the
input (for the empirical distribution indexed by a class `F`, `r_n = √n` and
`b_n = √(2 log log n) · sup_{f ∈ F} (P(f − Pf)²)^{1/2}`). Here a law of the
iterated logarithm for the input is a hypothesis on the data, and it is transferred to `φ(P_n)`
for a map `φ` that is Fréchet differentiable at `P` (within a domain `D_φ`), as in the
deterministic part of the delta method.

## The model

`D`, `E` are real normed spaces, `φ : D → E` has the Fréchet derivative `φ'` at `P` within `D_φ`
(Mathlib's `HasFDerivWithinAt`; only the little-o remainder is used, no rate function), the data
`P_n(ω)` live on a measure space `(Ω, μ)` (no measurability is used: all statements are pointwise
along almost every data sequence), and `r_n, b_n > 0` eventually with `b_n / r_n → 0` (the book:
`r_n = √n`, `b_n → ∞` slowly). The normalized input is `Z_n = (r_n / b_n)(P_n − P)`.

## Main declarations

* `tendsto_smul_sub_fderiv_of_isBigO`: the deterministic core: if `P_n ∈ D_φ` eventually and
  `‖P_n − P‖ ≤ C t_n` eventually with `t_n → 0`, `t_n > 0`, then
  `t_n⁻¹(φ(P_n) − φ(P)) − φ'(t_n⁻¹(P_n − P)) → 0`.
* `mapClusterPt_iff_of_tendsto_dist`, `clusterSet_image_of_isCompact`: cluster sets of sequences
  at vanishing distance agree, and continuous maps carry the cluster set of an eventually
  compact-valued sequence onto the cluster set of its image.
* **The transfer of the law of the iterated logarithm**: `lil_transfer_ae` (bounded form: if
  almost surely `limsup r_n ‖P_n − P‖ / b_n ≤ σ`, then almost surely
  `(r_n/b_n)(φ(P_n) − φ(P)) − φ'(Z_n) → 0` and `limsup r_n ‖φ(P_n) − φ(P)‖ / b_n ≤ ‖φ'‖ σ`;
  the hypothesis is implied by (3.10.14) when `σ = 1`, and the conclusion is the unstarred
  (almost sure) form of (3.10.14) for `φ(P_n)` when `‖φ'‖ σ ≤ 1`), `lil_transfer_outer` (the
  starred form, with measurable majorants, which feeds
  `condAsymptoticallyMeasurableAS_of_frechetRate`; tool `HasFDerivWithinAt.exists_norm_sub_le`),
  and `lil_clusterSet_transfer_ae`
  (Strassen form: if almost surely `Z_n` is eventually in a compact set and has cluster set `K`,
  then almost surely the normalized output `(r_n/b_n)(φ(P_n) − φ(P))` has cluster set `φ'(K)`).
* A non-vacuity example on `ℝ` (the square map).

## Deviations

* The book's discussion verifies (3.10.14) for the empirical distribution from the law of the
  iterated logarithm for Donsker classes with square-integrable envelope (cited there to Dudley
  and Philipp (1983) and Kuelbs (1976)). That law is not formalized; its conclusion enters here as
  a hypothesis on the data (`limsup r_n ‖P_n − P‖ / b_n ≤ σ`, respectively the cluster set), and
  the statement proved is its transfer through a differentiable map, which the book does not
  state.
* In `lil_transfer_ae` "almost surely" is `∀ᵐ` on the data space, with no measurability of
  `P_n`; its hypothesis is the unstarred form, implied by the book's starred (3.10.14) and strictly
  weaker for non-measurable `P_n`. `lil_transfer_outer` keeps the starred form throughout.

## Not formalized

* The law of the iterated logarithm for the empirical process itself and the identification of
  `σ_F` and of the cluster set (the unit ball of the reproducing kernel Hilbert space of the
  Brownian bridge).
* (The remark that, for `r_n = √n` and `b_n ≍ √(log log n)`, the condition
  `r_n q(c b_n / r_n) → 0` of Theorem 3.10.15 holds for `q(t) = t / (log log(1/t))^α`,
  `α > 1/2`, is `tendsto_sqrt_mul_lilRate` in `Statistics/DeltaMethodRemarks.lean`.)
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric Asymptotics
open scoped ENNReal

section Deterministic

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **The deterministic core**: for `φ` Fréchet differentiable at `P` within `D_φ` with derivative
`φ'`, points `x_n ∈ D_φ` with `‖x_n − P‖ ≤ C t_n` eventually, `t_n > 0` eventually and `t_n → 0`,
`t_n⁻¹(φ(x_n) − φ(P)) − φ'(t_n⁻¹(x_n − P)) → 0`. -/
theorem tendsto_smul_sub_fderiv_of_isBigO {φ : D → E} {Dφ : Set D} {P : D} {φ' : D →L[ℝ] E}
    (hφ : HasFDerivWithinAt φ φ' Dφ P) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (ht0 : ∀ᶠ n in atTop, 0 < t n) {x : ℕ → D} (hx : ∀ᶠ n in atTop, x n ∈ Dφ) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ‖x n - P‖ ≤ C * t n) :
    Tendsto (fun n => (t n)⁻¹ • (φ (x n) - φ P) - φ' ((t n)⁻¹ • (x n - P))) atTop (𝓝 0) := by
  have hxP : Tendsto x atTop (𝓝[Dφ] P) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hx⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hC ?_
    simpa using ht.const_mul C
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C' : ℝ := max C 1 with hC'
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb := (isLittleO_iff.1 hφ.isLittleO) (show 0 < ε / (2 * C') by positivity)
  filter_upwards [hxP.eventually hb, ht0, hC] with n hn htn hCn
  rw [dist_zero_right]
  have e : (t n)⁻¹ • (φ (x n) - φ P) - φ' ((t n)⁻¹ • (x n - P)) =
      (t n)⁻¹ • (φ (x n) - φ P - φ' (x n - P)) := by
    rw [map_smul, smul_sub, smul_sub, smul_sub]
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htn.le)]
  calc (t n)⁻¹ * ‖φ (x n) - φ P - φ' (x n - P)‖ ≤ (t n)⁻¹ * (ε / (2 * C') * ‖x n - P‖) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.2 htn.le)
    _ ≤ (t n)⁻¹ * (ε / (2 * C') * (C' * t n)) := by
        gcongr
        exact hCn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htn.le)
    _ = ε / 2 * (C' / C') * (t n / t n) := by ring
    _ = ε / 2 := by rw [div_self hC'0.ne', div_self htn.ne']; ring
    _ < ε := half_lt_self hε

end Deterministic

section ClusterSets

variable {X : Type*} [PseudoMetricSpace X]

/-- Sequences at vanishing distance have the same cluster points. -/
theorem mapClusterPt_iff_of_tendsto_dist {u v : ℕ → X}
    (huv : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)) (y : X) :
    MapClusterPt y atTop u ↔ MapClusterPt y atTop v := by
  have key : ∀ {u v : ℕ → X}, Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) →
      MapClusterPt y atTop u → MapClusterPt y atTop v := by
    intro u v huv hu
    rw [mapClusterPt_iff_frequently] at hu ⊢
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
    have hfr := hu (ball y (ε / 2)) (ball_mem_nhds y (by positivity))
    have hev := (Metric.tendsto_nhds.1 huv) (ε / 2) (by positivity)
    refine (hfr.and_eventually hev).mono fun n ⟨h1, h2⟩ => hball ?_
    rw [mem_ball] at h1 ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
    calc dist (v n) y ≤ dist (v n) (u n) + dist (u n) y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm]; exact add_lt_add h2 h1
      _ = ε := by ring
  exact ⟨key huv, key (by simpa [dist_comm] using huv)⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- **Continuous images of cluster sets**: if `u_n` lies eventually in a compact set, the cluster
points of `f(u_n)` for a continuous `f` are exactly the images of the cluster points of `u_n`. -/
theorem clusterSet_image_of_isCompact {u : ℕ → X} {K' : Set X} (hK' : IsCompact K')
    (huK : ∀ᶠ n in atTop, u n ∈ K') {f : X → Y} (hf : Continuous f) :
    {y | MapClusterPt y atTop (f ∘ u)} = f '' {x | MapClusterPt x atTop u} := by
  ext y
  constructor
  · intro hy
    set G : Filter X := map u atTop ⊓ comap f (𝓝 y) with hG
    have hGne : G.NeBot := by
      rw [← map_neBot_iff (f := f), hG, Filter.push_pull, map_map, inf_comm]
      exact hy
    have hGK : G ≤ 𝓟 K' := inf_le_left.trans (le_principal_iff.2 (mem_map.2 huK))
    obtain ⟨x, -, hx⟩ := hK'.exists_clusterPt hGK
    refine ⟨x, hx.mono inf_le_left, ?_⟩
    have hfx : ClusterPt (f x) (𝓝 y) :=
      hx.map hf.continuousAt (tendsto_comap.mono_left inf_le_right)
    exact eq_of_nhds_neBot hfx
  · rintro ⟨x, hx, rfl⟩
    exact MapClusterPt.continuousAt_comp hf.continuousAt hx

end ClusterSets

/-! ### The law of the iterated logarithm through a differentiable map -/

section LIL

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Transfer of the law of the iterated logarithm, bounded form** (van der Vaart and Wellner
(2023), p. 525, display (3.10.14) and the discussion before Theorem 3.10.15). Let `φ` be Fréchet
differentiable at `P` within `D_φ` with derivative `φ'`, `r_n, b_n > 0` eventually and
`b_n / r_n → 0`. If almost surely `P_n ∈ D_φ` eventually and the input satisfies the law of the
iterated logarithm bound `limsup r_n ‖P_n − P‖ / b_n ≤ σ` (encoded: for every `c > σ`,
eventually `r_n ‖P_n − P‖ ≤ c b_n`), then almost surely
`(r_n/b_n)(φ(P_n) − φ(P)) − φ'((r_n/b_n)(P_n − P)) → 0` and
`limsup r_n ‖φ(P_n) − φ(P)‖ / b_n ≤ ‖φ'‖ σ`. For `σ = 1` the hypothesis is implied by
(3.10.14) (which is starred); the conclusion is the unstarred (almost sure) form of (3.10.14) for
`φ(P_n)` with `b_n` replaced by `‖φ'‖ b_n` (degenerate when `φ' = 0`: the conclusion then says
only `‖φ(P_n) − φ(P)‖ = o(b_n / r_n)`). For the starred form see `lil_transfer_outer`. -/
theorem lil_transfer_ae {φ : D → E} {Dφ : Set D} {P : D} {φ' : D →L[ℝ] E}
    (hφ : HasFDerivWithinAt φ φ' Dφ P) {r b : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (hb : ∀ᶠ n in atTop, 0 < b n) (hbr : Tendsto (fun n => b n / r n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Pn : ℕ → Ω → D}
    (hdom : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Pn n ω ∈ Dφ) {σ : ℝ}
    (hLIL : ∀ᵐ ω ∂μ, ∀ c : ℝ, σ < c → ∀ᶠ n in atTop, r n * ‖Pn n ω - P‖ ≤ c * b n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (r n / b n) • (φ (Pn n ω) - φ P) -
        φ' ((r n / b n) • (Pn n ω - P))) atTop (𝓝 0) ∧
      ∀ c : ℝ, ‖φ'‖ * σ < c → ∀ᶠ n in atTop, r n * ‖φ (Pn n ω) - φ P‖ ≤ c * b n := by
  filter_upwards [hdom, hLIL] with ω hd hL
  have hlim : Tendsto (fun n => (r n / b n) • (φ (Pn n ω) - φ P) -
      φ' ((r n / b n) • (Pn n ω - P))) atTop (𝓝 0) := by
    have := tendsto_smul_sub_fderiv_of_isBigO hφ hbr
      (by filter_upwards [hr, hb] with n h1 h2; positivity) hd (C := σ + 1) (by
        filter_upwards [hL (σ + 1) (by linarith), hr] with n hn hrn
        rw [mul_div_assoc', le_div_iff₀ hrn, mul_comm]; exact hn)
    simpa only [inv_div] using this
  refine ⟨hlim, fun c hc => ?_⟩
  set δ : ℝ := c - ‖φ'‖ * σ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hk : 0 < ‖φ'‖ + 1 := by positivity
  set c₀ : ℝ := σ + δ / (2 * (‖φ'‖ + 1)) with hc₀
  have hc₀σ : σ < c₀ := by rw [hc₀]; linarith [show 0 < δ / (2 * (‖φ'‖ + 1)) by positivity]
  have hkc₀ : ‖φ'‖ * c₀ ≤ ‖φ'‖ * σ + δ / 2 := by
    rw [hc₀, mul_add]
    have : ‖φ'‖ * (δ / (2 * (‖φ'‖ + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg φ']
    linarith
  filter_upwards [(Metric.tendsto_nhds.1 hlim) (δ / 2) (by positivity), hL c₀ hc₀σ, hr, hb]
    with n hn hc₀n hrn hbn
  rw [dist_zero_right] at hn
  have hZ : ‖(r n / b n) • (Pn n ω - P)‖ ≤ c₀ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hbn]
    linarith
  have hφZ : ‖φ' ((r n / b n) • (Pn n ω - P))‖ ≤ ‖φ'‖ * c₀ :=
    (φ'.le_opNorm _).trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg _))
  have htot : ‖(r n / b n) • (φ (Pn n ω) - φ P)‖ ≤ c := by
    have := norm_le_insert' ((r n / b n) • (φ (Pn n ω) - φ P))
      (φ' ((r n / b n) • (Pn n ω - P)))
    linarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hbn]
    at htot
  linarith

/-- **Transfer of the law of the iterated logarithm, cluster-set (Strassen) form.** Under the
hypotheses of `lil_transfer_ae` on `φ`, `r_n`, `b_n` and `D_φ`, if almost surely the normalized
input `Z_n = (r_n/b_n)(P_n − P)` lies eventually in a compact set and its set of cluster points is
`K`, then almost surely the set of cluster points of the normalized output
`(r_n/b_n)(φ(P_n) − φ(P))` is `φ'(K)`. -/
theorem lil_clusterSet_transfer_ae {φ : D → E} {Dφ : Set D} {P : D} {φ' : D →L[ℝ] E}
    (hφ : HasFDerivWithinAt φ φ' Dφ P) {r b : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (hb : ∀ᶠ n in atTop, 0 < b n) (hbr : Tendsto (fun n => b n / r n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Pn : ℕ → Ω → D}
    (hdom : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Pn n ω ∈ Dφ) {K : Set D}
    (hK : ∀ᵐ ω ∂μ, (∃ K' : Set D, IsCompact K' ∧
        ∀ᶠ n in atTop, (r n / b n) • (Pn n ω - P) ∈ K') ∧
      {x | MapClusterPt x atTop fun n => (r n / b n) • (Pn n ω - P)} = K) :
    ∀ᵐ ω ∂μ, {y | MapClusterPt y atTop fun n => (r n / b n) • (φ (Pn n ω) - φ P)} =
      φ' '' K := by
  filter_upwards [hdom, hK] with ω hd ⟨⟨K', hK', hZK⟩, hcl⟩
  obtain ⟨C, hC⟩ := hK'.isBounded.exists_norm_le
  have hlim : Tendsto (fun n => (r n / b n) • (φ (Pn n ω) - φ P) -
      φ' ((r n / b n) • (Pn n ω - P))) atTop (𝓝 0) := by
    have := tendsto_smul_sub_fderiv_of_isBigO hφ hbr
      (by filter_upwards [hr, hb] with n h1 h2; positivity) hd (C := C) (by
        filter_upwards [hZK, hr, hb] with n hn hrn hbn
        have h1 := hC _ hn
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
        rw [mul_div_assoc', le_div_iff₀ hrn]
        rw [div_mul_eq_mul_div, div_le_iff₀ hbn] at h1
        linarith)
    simpa only [inv_div] using this
  have hd' : Tendsto (fun n => dist ((r n / b n) • (φ (Pn n ω) - φ P))
      (φ' ((r n / b n) • (Pn n ω - P)))) atTop (𝓝 0) := by
    exact (tendsto_norm_zero.comp hlim).congr fun n => by
      simp only [Function.comp_apply, dist_eq_norm]
  ext y
  rw [mem_ofPred_eq, mapClusterPt_iff_of_tendsto_dist hd' y, ← hcl]
  have := clusterSet_image_of_isCompact hK' hZK φ'.continuous
  rw [Set.ext_iff] at this
  exact this y

/-- A local Lipschitz bound at `P` from Fréchet differentiability: for every `e > 0` there is
`η > 0` with `‖φ(x) − φ(P)‖ ≤ (‖φ'‖ + e) ‖x − P‖` for `x ∈ D_φ`, `‖x − P‖ ≤ η`. -/
theorem HasFDerivWithinAt.exists_norm_sub_le {φ : D → E} {Dφ : Set D} {P : D} {φ' : D →L[ℝ] E}
    (hφ : HasFDerivWithinAt φ φ' Dφ P) {e : ℝ} (he : 0 < e) :
    ∃ η > 0, ∀ x ∈ Dφ, ‖x - P‖ ≤ η → ‖φ x - φ P‖ ≤ (‖φ'‖ + e) * ‖x - P‖ := by
  have h := (isLittleO_iff.1 hφ.isLittleO) he
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  refine ⟨ε / 2, by positivity, fun x hx hxP => ?_⟩
  have h1 := hball (show dist x P < ε by rw [dist_eq_norm]; linarith) hx
  have h2 : ‖φ' (x - P)‖ ≤ ‖φ'‖ * ‖x - P‖ := φ'.le_opNorm _
  have h3 := norm_le_insert' (φ x - φ P) (φ' (x - P))
  linarith

/-- **Transfer of the law of the iterated logarithm, outer form** (feeding
`condAsymptoticallyMeasurableAS_of_frechetRate`). If `P_n ∈ D_φ` for all `ω` and all large `n`,
`σ ≥ 0`, and the input satisfies the starred bound `limsup r_n ‖P_n − P‖* / b_n ≤ σ` almost
surely (measurable majorants `V_n ≥ ‖P_n − P‖` with, almost surely, for every `c > σ`,
eventually `V_n ≤ c b_n / r_n`), then the output has measurable majorants
`W_n ≥ ‖φ(P_n) − φ(P)‖` with, almost surely, for every `c > ‖φ'‖ σ`, eventually
`W_n ≤ c b_n / r_n`: the starred bound `limsup r_n ‖φ(P_n) − φ(P)‖* / b_n ≤ ‖φ'‖ σ`. With
`‖φ'‖ σ ≤ 1` this is (3.10.14) for `φ(P_n)`. -/
theorem lil_transfer_outer {φ : D → E} {Dφ : Set D} {P : D} {φ' : D →L[ℝ] E}
    (hφ : HasFDerivWithinAt φ φ' Dφ P) {r b : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (hb : ∀ᶠ n in atTop, 0 < b n) (hbr : Tendsto (fun n => b n / r n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Pn : ℕ → Ω → D}
    (hdom : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hV : ∃ V : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (V n) ∧ ∀ ω, edist (Pn n ω) P ≤ V n ω) ∧
      ∀ᵐ ω ∂μ, ∀ c : ℝ, σ < c → ∀ᶠ n in atTop, V n ω ≤ ENNReal.ofReal (c * b n / r n)) :
    ∃ W : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (W n) ∧ ∀ ω, edist (φ (Pn n ω)) (φ P) ≤ W n ω) ∧
      ∀ᵐ ω ∂μ, ∀ c : ℝ, ‖φ'‖ * σ < c → ∀ᶠ n in atTop,
        W n ω ≤ ENNReal.ofReal (c * b n / r n) := by
  obtain ⟨V, hVm, hVa⟩ := hV
  choose η hη0 hηb using fun k : ℕ =>
    HasFDerivWithinAt.exists_norm_sub_le hφ (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdom
  set K : ℕ → ℝ := fun k => ‖φ'‖ + 1 / ((k : ℝ) + 1) with hK
  set term : ℕ → ℕ → Ω → ℝ≥0∞ := fun n k ω =>
    if V n ω ≤ ENNReal.ofReal (η k) then ENNReal.ofReal (K k) * V n ω else ⊤ with hterm
  refine ⟨fun n ω => if N ≤ n then ⨅ k, term n k ω else ⊤, fun n => ⟨?_, fun ω => ?_⟩, ?_⟩
  · by_cases hn : N ≤ n
    · simp only [hn, ite_true]
      exact Measurable.iInf fun k => Measurable.ite
        (measurableSet_le (hVm n).1 measurable_const) ((hVm n).1.const_mul _) measurable_const
    · simp only [hn, ite_false]; exact measurable_const
  · by_cases hn : N ≤ n
    · simp only [hn, ite_true]
      refine le_iInf fun k => ?_
      simp only [hterm]
      split_ifs with hk
      · have hd : ‖Pn n ω - P‖ ≤ η k := by
          rw [← dist_eq_norm]
          exact (edist_le_ofReal (hη0 k).le).1 (((hVm n).2 ω).trans hk)
        have h1 := hηb k (Pn n ω) (hN n hn ω) hd
        rw [edist_dist, dist_eq_norm]
        calc ENNReal.ofReal ‖φ (Pn n ω) - φ P‖ ≤ ENNReal.ofReal (K k * ‖Pn n ω - P‖) :=
              ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal (K k) * ENNReal.ofReal ‖Pn n ω - P‖ :=
              ENNReal.ofReal_mul (by positivity)
          _ ≤ ENNReal.ofReal (K k) * V n ω := by
              gcongr
              rw [← dist_eq_norm, ← edist_dist]; exact (hVm n).2 ω
      · exact le_top
    · simp only [hn, ite_false]; exact le_top
  · filter_upwards [hVa] with ω hω
    intro c hc
    set δ : ℝ := c - ‖φ'‖ * σ with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    set c₀ : ℝ := σ + δ / (2 * (‖φ'‖ + 1)) with hc₀
    have hdpos : 0 < δ / (2 * (‖φ'‖ + 1)) := by positivity
    have hc₀σ : σ < c₀ := by rw [hc₀]; linarith
    have hc₀0 : 0 ≤ c₀ := by linarith
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / (2 * (c₀ + 1)) by positivity)
    have hKc : K k * c₀ ≤ c := by
      have h1 : ‖φ'‖ * (δ / (2 * (‖φ'‖ + 1))) ≤ δ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg φ']
      have h2 : 1 / ((k : ℝ) + 1) * c₀ ≤ δ / 2 := by
        calc 1 / ((k : ℝ) + 1) * c₀ ≤ δ / (2 * (c₀ + 1)) * c₀ :=
              mul_le_mul_of_nonneg_right hk.le hc₀0
          _ ≤ δ / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      simp only [hK]
      rw [hc₀] at h2 ⊢
      nlinarith
    have hsmall : Tendsto (fun n => c₀ * (b n / r n)) atTop (𝓝 0) := by
      simpa using hbr.const_mul c₀
    filter_upwards [eventually_ge_atTop N, hω c₀ hc₀σ, hr, hb,
      hsmall.eventually (ge_mem_nhds (hη0 k))] with n hnN hVn hrn hbn hsn
    simp only [hnN, ite_true]
    have hle : V n ω ≤ ENNReal.ofReal (η k) :=
      hVn.trans (ENNReal.ofReal_le_ofReal (by rw [mul_div_assoc]; exact hsn))
    refine (iInf_le _ k).trans ?_
    simp only [hterm, hle, ite_true]
    have ht : 0 ≤ b n / r n := by positivity
    calc ENNReal.ofReal (K k) * V n ω ≤ ENNReal.ofReal (K k) *
          ENNReal.ofReal (c₀ * b n / r n) := by gcongr
      _ = ENNReal.ofReal (K k * (c₀ * (b n / r n))) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_div_assoc]
      _ ≤ ENNReal.ofReal (c * b n / r n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hKc ht

/-- Non-vacuity of `lil_transfer_ae` and `lil_clusterSet_transfer_ae`: the square map on `ℝ` at
`P = 1` (derivative `h ↦ 2h`), `r_n = n + 1`, `b_n = 1`, and the input `P_n = 1 + 1/(n + 1)` on a
one-point data space, for which `r_n(P_n − P)/b_n = 1` (so `σ = 1` and the cluster set is `{1}`).
The output satisfies `limsup r_n |φ(P_n) − φ(P)| / b_n ≤ 2` and has cluster set `{2}`. -/
example : (∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun n : ℕ =>
      (((n : ℝ) + 1) / 1) • ((1 + 1 / ((n : ℝ) + 1)) ^ 2 - (1 : ℝ) ^ 2) -
        (2 : ℝ) * ((((n : ℝ) + 1) / 1) • ((1 + 1 / ((n : ℝ) + 1)) - 1))) atTop (𝓝 0) ∧
      ∀ c : ℝ, 2 * 1 < c → ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) + 1) * ‖(1 + 1 / ((n : ℝ) + 1)) ^ 2 - (1 : ℝ) ^ 2‖ ≤ c * 1) ∧
    ∀ᵐ _ω ∂(Measure.dirac ()), {y : ℝ | MapClusterPt y atTop fun n : ℕ =>
      (((n : ℝ) + 1) / 1) • ((1 + 1 / ((n : ℝ) + 1)) ^ 2 - (1 : ℝ) ^ 2)} = {2} := by
  have hφ : HasFDerivWithinAt (fun x : ℝ => x ^ 2) ((1 : ℝ →L[ℝ] ℝ).smulRight (2 : ℝ)) univ 1 :=
    (by simpa using hasDerivAt_pow 2 (1 : ℝ) :
      HasDerivAt (fun x : ℝ => x ^ 2) 2 1).hasFDerivAt.hasFDerivWithinAt
  have hnorm : ‖(1 : ℝ →L[ℝ] ℝ).smulRight (2 : ℝ)‖ = 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul, Real.norm_two]
  have hr : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) + 1 := Eventually.of_forall fun n => by
    positivity
  have hbr : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hZ : ∀ n : ℕ, (((n : ℝ) + 1) / 1) • ((1 + 1 / ((n : ℝ) + 1)) - 1) = 1 := fun n => by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [smul_eq_mul]; field_simp; ring
  have hcl1 : {x : ℝ | MapClusterPt x atTop fun n : ℕ =>
      (((n : ℝ) + 1) / 1) • ((1 + 1 / ((n : ℝ) + 1)) - 1)} = {1} := by
    simp only [hZ]
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hx
      have hx' : ClusterPt x (map (fun _ : ℕ => (1 : ℝ)) atTop) := hx
      exact eq_of_nhds_neBot (ClusterPt.mono hx' (by rw [Filter.map_const]; exact pure_le_nhds 1))
    · rintro rfl
      exact (tendsto_const_nhds (x := (1 : ℝ))).mapClusterPt
  have h1 := lil_transfer_ae (μ := Measure.dirac ()) (Pn := fun (n : ℕ) (_ : Unit) =>
    1 + 1 / ((n : ℝ) + 1)) (σ := 1) hφ hr (Eventually.of_forall fun _ => one_pos) hbr
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => mem_univ _)
    (Eventually.of_forall fun _ c hc => Eventually.of_forall fun n => by
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show (1 : ℝ) + 1 / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) by ring, Real.norm_eq_abs,
        abs_of_pos (by positivity), mul_one_div_cancel hn0.ne']
      linarith)
  have h2 := lil_clusterSet_transfer_ae (μ := Measure.dirac ()) (Pn := fun (n : ℕ) (_ : Unit) =>
    1 + 1 / ((n : ℝ) + 1)) (K := {1}) hφ hr (Eventually.of_forall fun _ => one_pos) hbr
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => mem_univ _)
    (Eventually.of_forall fun _ => ⟨⟨{1}, isCompact_singleton, Eventually.of_forall fun n => by
      simp only [mem_singleton_iff]; exact hZ n⟩, hcl1⟩)
  refine ⟨?_, ?_⟩
  · filter_upwards [h1] with ω ⟨hω1, hω2⟩
    refine ⟨by simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using hω1, fun c hc => ?_⟩
    rw [hnorm] at hω2
    exact hω2 c hc
  · filter_upwards [h2] with ω hω
    rw [hω]
    simp [ContinuousLinearMap.smulRight_apply]

/-- Non-vacuity of `lil_transfer_outer`: the data of the previous example, with the majorants
`V_n = |P_n − 1|` (measurable on a one-point space). -/
example : ∃ W : ℕ → Unit → ℝ≥0∞, (∀ n, Measurable (W n) ∧
      ∀ ω, edist ((fun x : ℝ => x ^ 2) (1 + 1 / ((n : ℝ) + 1))) ((fun x : ℝ => x ^ 2) 1) ≤
        W n ω) ∧
    ∀ᵐ ω ∂(Measure.dirac ()), ∀ c : ℝ, ‖(1 : ℝ →L[ℝ] ℝ).smulRight (2 : ℝ)‖ * 1 < c →
      ∀ᶠ n : ℕ in atTop, W n ω ≤ ENNReal.ofReal (c * 1 / ((n : ℝ) + 1)) := by
  have hφ : HasFDerivWithinAt (fun x : ℝ => x ^ 2) ((1 : ℝ →L[ℝ] ℝ).smulRight (2 : ℝ)) univ 1 :=
    (by simpa using hasDerivAt_pow 2 (1 : ℝ) :
      HasDerivAt (fun x : ℝ => x ^ 2) 2 1).hasFDerivAt.hasFDerivWithinAt
  refine lil_transfer_outer (μ := Measure.dirac ()) (Pn := fun (n : ℕ) (_ : Unit) =>
    1 + 1 / ((n : ℝ) + 1)) (σ := 1) hφ (Eventually.of_forall fun n => by positivity)
    (Eventually.of_forall fun _ => one_pos) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun _ _ => mem_univ _) zero_le_one
    ⟨fun n _ => edist (1 + 1 / ((n : ℝ) + 1)) 1, fun _ => ⟨measurable_const, fun _ => le_rfl⟩,
      Eventually.of_forall fun _ c hc => Eventually.of_forall fun n => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change edist (1 + 1 / ((n : ℝ) + 1)) (1 : ℝ) ≤ _
  rw [edist_dist, Real.dist_eq, show (1 : ℝ) + 1 / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) by ring,
    abs_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff_of_pos_right hn0]
  linarith

end LIL

end EmpiricalProcess
