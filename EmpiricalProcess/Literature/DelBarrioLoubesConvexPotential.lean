/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# del Barrio and Loubes (2019), Lemma 2.1: convex functions with a.e. equal gradients

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Lemma 2.1 (p. 931): if `ψ₁, ψ₂` are finite convex functions on a nonempty open convex set
`A ⊆ ℝᵈ` with `∇ψ₁ = ∇ψ₂` almost everywhere in `A`, then `ψ₁ = ψ₂ + C` on `A`. It is the
analytic step of Corollary 2.2 (uniqueness of the optimal transport potential up to a
constant), formalized in `EmpiricalProcess.Literature.DelBarrioLoubesPotential`.

## Main declarations

* `IsSubgradientOn A ψ x p` — `ψ x + p (z − x) ≤ ψ z` for every `z ∈ A`.
* `abs_sub_sub_le_of_chain` — the chain estimate: along an arithmetic progression
  `z₀, z₀ + Δ, …, z₀ + NΔ` of points at which `ψ₁` and `ψ₂` have a common subgradient, the
  increments of both functions between consecutive points are squeezed between the same two
  numbers, so `|(ψ₁ − ψ₂)(z₀ + NΔ) − (ψ₁ − ψ₂)(z₀)|` is bounded by the two end increments of `ψ₁`
  (a telescoping sum).
* `exists_const_of_ae_isSubgradientOn` — **Lemma 2.1, core form**: `ψ₁, ψ₂` continuous on an
  open convex `A`, with a common subgradient relative to `A` at almost every point of `A`
  (for any additive Haar measure `μ`). Then `ψ₁ − ψ₂` is constant on `A`.
* `isSubgradientOn_fderiv_of_convexOn`, `fderiv_eq_of_isSubgradientOn` — at a point of
  differentiability the derivative of a convex function is a subgradient, and it is the only
  subgradient relative to a neighbourhood.
* `ae_differentiableAt_of_convexOn` — Rademacher's theorem for convex functions on open sets
  (convex functions are locally Lipschitz there).
* `exists_const_of_ae_fderiv_eq` — **Lemma 2.1** as stated in the paper, on a
  finite-dimensional real normed space with an additive Haar measure.

## Method and deviations

* The proof is not the paper's. The paper shows that the sets of limits of gradients agree at
  every point, invokes Rockafellar (1970), *Convex Analysis*, Theorem 25.6 (the subdifferential
  is the closed convex hull of these limits) to get equal subdifferentials everywhere, and
  concludes by Theorem 24.9 there. Here, for `x, y ∈ A`, translation invariance of `μ` gives a
  translate `x + w, x + w + Δ, …, y + w` (`Δ = (y − x)/N`, `‖w‖` small) of the equally spaced
  points of the segment all of which have common subgradients; the chain estimate and
  continuity at `x` and `y` give `(ψ₁ − ψ₂)(y) = (ψ₁ − ψ₂)(x)` as `N → ∞`.
* The core form needs neither convexity of `ψᵢ` (only continuity on `A`) nor differentiability:
  a common subgradient almost everywhere suffices. Convexity enters the paper's form only
  through continuity, Rademacher's theorem and the subgradient property of the derivative.
  The gradient hypothesis is stated with `fderiv`, which is `0` at points of
  non-differentiability; by `ae_differentiableAt_of_convexOn` both functions are differentiable
  almost everywhere in `A`, so this agrees with the paper's statement.
* Nonemptiness of `A` is not needed. `A` must be convex (as in the paper): the chain uses
  segments in `A`.
* Paper typos (p. 931, proof of Lemma 2.1): the proof writes `φᵢ` for the functions `ψᵢ` of the
  statement, and "`lim_{n→∞} xᵢ = x`" for `lim_{n→∞} xₙ = x` in the definition of `Sᵢ(x)`.
* Non-vacuity: the lemma is used, with two potentials not known in advance to be related, in
  `uniformIcc01_isQuadDualMinimizer_and_unique`
  (`EmpiricalProcess.Literature.DelBarrioLoubesPotential`).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory Filter Metric Set
open scoped Topology

/-! ### A telescoping bound -/

/-- If the increments of `a` and of `b` between `k` and `k + 1` both lie in `[q k, q (k + 1)]`
for every `k < N`, then `|(a N − a 0) − (b N − b 0)| ≤ q N − q 0`. -/
theorem abs_sub_sub_le_of_increments {a b q : ℕ → ℝ} {N : ℕ}
    (ha : ∀ k < N, q k ≤ a (k + 1) - a k ∧ a (k + 1) - a k ≤ q (k + 1))
    (hb : ∀ k < N, q k ≤ b (k + 1) - b k ∧ b (k + 1) - b k ≤ q (k + 1)) :
    |(a N - a 0) - (b N - b 0)| ≤ q N - q 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih := ih (fun k hk => ha k (Nat.lt_succ_of_lt hk))
      (fun k hk => hb k (Nat.lt_succ_of_lt hk))
    obtain ⟨ha1, ha2⟩ := ha N (Nat.lt_succ_self N)
    obtain ⟨hb1, hb2⟩ := hb N (Nat.lt_succ_self N)
    rw [abs_le] at ih ⊢
    constructor <;> linarith [ih.1, ih.2]

/-! ### The core: a common subgradient almost everywhere -/

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `p` is a subgradient of `ψ` at `x` relative to `A`: `ψ x + p (z − x) ≤ ψ z` for `z ∈ A`. -/
def IsSubgradientOn (A : Set E) (ψ : E → ℝ) (x : E) (p : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ z ∈ A, ψ x + p (z - x) ≤ ψ z

/-- The chain estimate behind Lemma 2.1: along an arithmetic progression
`z k = z₀ + k • Δ`, `k = 0, …, N`, of points with common subgradients of `ψ₁` and `ψ₂`, the
difference `ψ₁ − ψ₂` changes by at most the two end increments of `ψ₁`. -/
theorem abs_sub_sub_le_of_chain {A : Set E} {ψ₁ ψ₂ : E → ℝ} {z₀ Δ : E} {N : ℕ}
    (p : ℕ → E →ₗ[ℝ] ℝ)
    (hmem : ∀ k ≤ N, z₀ + (k : ℝ) • Δ ∈ A)
    (hsub₁ : ∀ k ≤ N, IsSubgradientOn A ψ₁ (z₀ + (k : ℝ) • Δ) (p k))
    (hsub₂ : ∀ k ≤ N, IsSubgradientOn A ψ₂ (z₀ + (k : ℝ) • Δ) (p k))
    (hlo : z₀ - Δ ∈ A) (hhi : z₀ + ((N : ℝ) + 1) • Δ ∈ A) :
    |(ψ₁ (z₀ + (N : ℝ) • Δ) - ψ₁ z₀) - (ψ₂ (z₀ + (N : ℝ) • Δ) - ψ₂ z₀)| ≤
      (ψ₁ (z₀ + ((N : ℝ) + 1) • Δ) - ψ₁ (z₀ + (N : ℝ) • Δ)) + (ψ₁ (z₀ - Δ) - ψ₁ z₀) := by
  set z : ℕ → E := fun k => z₀ + (k : ℝ) • Δ with hz
  have hstep : ∀ k, z (k + 1) - z k = Δ := fun k => by
    simp only [hz, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
  have hinc : ∀ ψ : E → ℝ, (∀ k ≤ N, IsSubgradientOn A ψ (z k) (p k)) →
      ∀ k < N, p k Δ ≤ ψ (z (k + 1)) - ψ (z k) ∧ ψ (z (k + 1)) - ψ (z k) ≤ p (k + 1) Δ := by
    intro ψ hψ k hk
    constructor
    · have := hψ k hk.le (z (k + 1)) (hmem (k + 1) hk)
      rw [hstep] at this
      linarith
    · have := hψ (k + 1) hk (z k) (hmem k (Nat.le_of_lt hk))
      have h' : z k - z (k + 1) = -Δ := by rw [← hstep k]; abel
      rw [h', map_neg] at this
      linarith
  have key := abs_sub_sub_le_of_increments (a := fun k => ψ₁ (z k)) (b := fun k => ψ₂ (z k))
    (q := fun k => p k Δ) (hinc ψ₁ hsub₁) (hinc ψ₂ hsub₂)
  have hz0 : z 0 = z₀ := by simp [hz]
  simp only [hz0] at key
  have hN := hsub₁ N le_rfl _ hhi
  have h0 := hsub₁ 0 (Nat.zero_le N) _ hlo
  simp only [Nat.cast_zero, zero_smul, add_zero] at h0
  have e1 : z₀ + ((N : ℝ) + 1) • Δ - (z₀ + (N : ℝ) • Δ) = Δ := by
    rw [add_smul, one_smul]; abel
  have e2 : z₀ - Δ - z₀ = -Δ := by abel
  rw [e1] at hN
  rw [e2, map_neg] at h0
  simp only [hz] at key
  refine key.trans ?_
  linarith

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- **Lemma 2.1, core form.** Let `A` be an open convex set and let `ψ₁, ψ₂` be continuous on
`A`. If for `μ`-almost every `x ∈ A` the two functions have a common subgradient at `x`
relative to `A`, then `ψ₁ − ψ₂` is constant on `A`. -/
theorem exists_const_of_ae_isSubgradientOn {A : Set E} (hAo : IsOpen A) (hAc : Convex ℝ A)
    {ψ₁ ψ₂ : E → ℝ} (hc₁ : ContinuousOn ψ₁ A) (hc₂ : ContinuousOn ψ₂ A)
    (h : ∀ᵐ x ∂μ, x ∈ A →
      ∃ p : E →ₗ[ℝ] ℝ, IsSubgradientOn A ψ₁ x p ∧ IsSubgradientOn A ψ₂ x p) :
    ∃ C, ∀ x ∈ A, ψ₁ x = ψ₂ x + C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  refine ⟨ψ₁ x₀ - ψ₂ x₀, fun y hy => ?_⟩
  set x := x₀
  -- it suffices to show `|g y − g x| ≤ 8 η` for every `η > 0`
  suffices H : ∀ η > 0, |(ψ₁ y - ψ₂ y) - (ψ₁ x - ψ₂ x)| ≤ 8 * η by
    have : |(ψ₁ y - ψ₂ y) - (ψ₁ x - ψ₂ x)| = 0 := by
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (abs_nonneg _)
      have := H (ε / 16) (by positivity)
      linarith
    rw [abs_eq_zero] at this
    linarith
  intro η hη
  -- continuity at `x` and `y`
  have hcont : ∀ ψ : E → ℝ, ContinuousOn ψ A → ∀ w ∈ A,
      ∃ δ > 0, ∀ v, ‖v‖ < δ → |ψ (w + v) - ψ w| < η ∧ w + v ∈ A := by
    intro ψ hψ w hw
    have hca : ContinuousAt ψ w := hψ.continuousAt (hAo.mem_nhds hw)
    rw [Metric.continuousAt_iff] at hca
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hca η hη
    obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.isOpen_iff.1 hAo w hw
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv => ⟨?_, ?_⟩⟩
    · have := hδ₁' (x := w + v) (by
        rw [dist_eq_norm, add_sub_cancel_left]; exact hv.trans_le (min_le_left _ _))
      rwa [Real.dist_eq] at this
    · apply hδ₂'
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv.trans_le (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, hx₁⟩ := hcont ψ₁ hc₁ x hx₀
  obtain ⟨δ₂, hδ₂, hx₂⟩ := hcont ψ₂ hc₂ x hx₀
  obtain ⟨δ₃, hδ₃, hy₁⟩ := hcont ψ₁ hc₁ y hy
  obtain ⟨δ₄, hδ₄, hy₂⟩ := hcont ψ₂ hc₂ y hy
  set δ := min (min δ₁ δ₂) (min δ₃ δ₄) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  have hδle : δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- a step size below `δ / 2`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖y - x‖ / (N + 1 : ℝ) < δ / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖y - x‖ / (δ / 2))
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith [norm_nonneg (y - x)]
  set M : ℕ := N + 1
  set Δ : E := ((M : ℝ)⁻¹) • (y - x) with hΔ
  have hΔn : ‖Δ‖ < δ / 2 := by
    rw [hΔ, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, ← div_eq_inv_mul]
    simpa [M] using hN
  have hMΔ : (M : ℝ) • Δ = y - x := by
    rw [hΔ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  -- a translate on which all points of the progression have common subgradients
  have hgood : ∀ k : ℕ, ∀ᵐ w ∂μ, x + w + (k : ℝ) • Δ ∈ A →
      ∃ p : E →ₗ[ℝ] ℝ, IsSubgradientOn A ψ₁ (x + w + (k : ℝ) • Δ) p ∧
        IsSubgradientOn A ψ₂ (x + w + (k : ℝ) • Δ) p := by
    intro k
    have hmp := (measurePreserving_add_left μ (x + (k : ℝ) • Δ)).quasiMeasurePreserving.ae h
    filter_upwards [hmp] with w hw
    have e : x + (k : ℝ) • Δ + w = x + w + (k : ℝ) • Δ := by abel
    rw [e] at hw
    exact hw
  have hall := ae_all_iff.2 hgood
  have hball : μ (ball (0 : E) (δ / 2)) ≠ 0 :=
    (measure_ball_pos μ 0 (by positivity)).ne'
  obtain ⟨w, hw, hwgood⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hball (ae_restrict_of_ae hall)
  rw [mem_ball_zero_iff] at hw
  -- membership of the progression in `A`
  have hxw : x + w ∈ A := (hx₁ w (hw.trans_le (by linarith [hδle.1]))).2
  have hyw : y + w ∈ A := (hy₁ w (hw.trans_le (by linarith [hδle.2.2.1]))).2
  have hmem : ∀ k ≤ M, x + w + (k : ℝ) • Δ ∈ A := by
    intro k hk
    have hM : (0 : ℝ) < M := by positivity
    set t : ℝ := (k : ℝ) / M
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [div_le_one hM]; exact_mod_cast hk
    have e : x + w + (k : ℝ) • Δ = (1 - t) • (x + w) + t • (y + w) := by
      rw [hΔ, smul_smul]
      have : (k : ℝ) * (M : ℝ)⁻¹ = t := (div_eq_mul_inv _ _).symm
      rw [this, smul_sub, sub_smul, one_smul, smul_add, smul_add]
      abel
    rw [e]
    exact hAc hxw hyw (by linarith) ht0 (by ring)
  choose! p hp using fun k (hk : k ≤ M) => hwgood k (hmem k hk)
  have hlo : x + w - Δ ∈ A := by
    have := (hx₁ (w - Δ) ?_).2
    · rwa [← add_sub_assoc] at this
    · calc ‖w - Δ‖ ≤ ‖w‖ + ‖Δ‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hw hΔn
        _ ≤ δ₁ := by linarith [hδle.1]
  have hend : x + w + (M : ℝ) • Δ = y + w := by rw [hMΔ]; abel
  have hhi : x + w + ((M : ℝ) + 1) • Δ ∈ A := by
    have e : x + w + ((M : ℝ) + 1) • Δ = y + (w + Δ) := by
      rw [add_smul, one_smul, ← add_assoc, hend]; abel
    rw [e]
    refine (hy₁ (w + Δ) ?_).2
    calc ‖w + Δ‖ ≤ ‖w‖ + ‖Δ‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hw hΔn
      _ ≤ δ₃ := by linarith [hδle.2.2.1]
  have hchain := abs_sub_sub_le_of_chain (A := A) (ψ₁ := ψ₁) (ψ₂ := ψ₂) (z₀ := x + w)
    (Δ := Δ) (N := M) p hmem (fun k hk => (hp k hk).1) (fun k hk => (hp k hk).2) hlo hhi
  rw [hend] at hchain
  have ehi : x + w + ((M : ℝ) + 1) • Δ = y + (w + Δ) := by
    rw [add_smul, one_smul, ← add_assoc, hend]; abel
  rw [ehi] at hchain
  -- the continuity estimates
  have hwΔ : ‖w + Δ‖ < δ := by
    calc ‖w + Δ‖ ≤ ‖w‖ + ‖Δ‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hw hΔn
      _ = δ := by ring
  have hwmΔ : ‖w - Δ‖ < δ := by
    calc ‖w - Δ‖ ≤ ‖w‖ + ‖Δ‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hw hΔn
      _ = δ := by ring
  have hwδ : ‖w‖ < δ := hw.trans (by linarith)
  have a1 := (hy₁ (w + Δ) (hwΔ.trans_le hδle.2.2.1)).1
  have a2 := (hy₁ w (hwδ.trans_le hδle.2.2.1)).1
  have a3 := (hx₁ (w - Δ) (hwmΔ.trans_le hδle.1)).1
  have a4 := (hx₁ w (hwδ.trans_le hδle.1)).1
  have a5 := (hy₂ w (hwδ.trans_le hδle.2.2.2)).1
  have a6 := (hx₂ w (hwδ.trans_le hδle.2.1)).1
  have e3 : x + w - Δ = x + (w - Δ) := by abel
  rw [e3] at hchain
  rw [abs_lt] at a1 a2 a3 a4 a5 a6
  rw [abs_le] at hchain ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2,
    a6.1, a6.2, hchain.1, hchain.2]

end Core

/-! ### Gradients of convex functions -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point of differentiability, the derivative of a convex function is a subgradient:
`ψ x + ψ'(x)(z − x) ≤ ψ z` for `z ∈ A`. -/
theorem isSubgradientOn_fderiv_of_convexOn {A : Set E} {ψ : E → ℝ} (hψ : ConvexOn ℝ A ψ) {x : E}
    (hx : x ∈ A) (hd : DifferentiableAt ℝ ψ x) :
    IsSubgradientOn A ψ x (fderiv ℝ ψ x : E →L[ℝ] ℝ).toLinearMap := by
  intro z hz
  set v := z - x
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa only [id, one_smul] using this
  have hφ : HasDerivAt (ψ ∘ fun t : ℝ => x + t • v) (fderiv ℝ ψ x v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hd.hasFDerivAt hl (by simp)
  have hslope := hφ.tendsto_slope_zero_right
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • ((ψ ∘ fun t : ℝ => x + t • v) (0 + t) -
      (ψ ∘ fun t : ℝ => x + t • v) 0) ≤ ψ z - ψ x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hc := hψ.2 hx hz (show (0 : ℝ) ≤ 1 - t by linarith) ht0.le (by ring : 1 - t + t = 1)
    have e : (1 - t) • x + t • z = x + t • v := by
      simp only [v, smul_sub, sub_smul, one_smul]; abel
    rw [e, smul_eq_mul, smul_eq_mul] at hc
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht0]
    linarith
  have := le_of_tendsto hslope hbound
  simp only [ContinuousLinearMap.coe_coe]
  linarith

/-- A subgradient relative to a neighbourhood at a point of differentiability is the
derivative. -/
theorem fderiv_eq_of_isSubgradientOn {A : Set E} {ψ : E → ℝ} {x : E} (hA : A ∈ 𝓝 x)
    (hd : DifferentiableAt ℝ ψ x) {p : E →L[ℝ] ℝ} (hp : IsSubgradientOn A ψ x p.toLinearMap) :
    fderiv ℝ ψ x = p := by
  have hmin : IsLocalMin (fun z => ψ z - p z) x := by
    filter_upwards [hA] with z hz
    have := hp z hz
    simp only [ContinuousLinearMap.coe_coe, map_sub] at this
    linarith
  have hder : HasFDerivAt (fun z => ψ z - p z) (fderiv ℝ ψ x - p) x :=
    hd.hasFDerivAt.sub p.hasFDerivAt
  exact sub_eq_zero.1 (hmin.hasFDerivAt_eq_zero hder)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- *Rademacher's theorem for convex functions*: a convex function on an open set of a
finite-dimensional space is differentiable at almost every point of the set. -/
theorem ae_differentiableAt_of_convexOn {A : Set E} (hAo : IsOpen A) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ A ψ) : ∀ᵐ x ∂μ, x ∈ A → DifferentiableAt ℝ ψ x := by
  have hL := hψ.locallyLipschitzOn hAo
  rw [ae_iff]
  apply measure_null_of_locally_null
  intro x hx
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨K, t, ht, hK⟩ := hL hx.1
  have ht' : t ∈ 𝓝 x := by rwa [nhdsWithin_eq_nhds.2 (hAo.mem_nhds hx.1)] at ht
  refine ⟨{z | ¬(z ∈ A → DifferentiableAt ℝ ψ z)} ∩ interior t,
    inter_mem_nhdsWithin _ (interior_mem_nhds.2 ht'), ?_⟩
  have hR := hK.ae_differentiableWithinAt_of_mem (μ := μ)
  rw [ae_iff] at hR
  refine measure_mono_null (fun z hz => ?_) hR
  simp only [mem_ofPred_eq, Classical.not_imp, mem_inter_iff] at hz ⊢
  obtain ⟨⟨-, hzd⟩, hzt⟩ := hz
  exact ⟨interior_subset hzt,
    fun hw => hzd (hw.differentiableAt (mem_interior_iff_mem_nhds.1 hzt))⟩

/-- **Lemma 2.1** (p. 931). Let `A` be an open convex set and `ψ₁, ψ₂` convex functions on `A`
with `∇ψ₁ = ∇ψ₂` almost everywhere in `A`. Then `ψ₁ = ψ₂ + C` on `A` for a constant `C`. -/
theorem exists_const_of_ae_fderiv_eq {A : Set E} (hAo : IsOpen A) (hAc : Convex ℝ A)
    {ψ₁ ψ₂ : E → ℝ} (h₁ : ConvexOn ℝ A ψ₁) (h₂ : ConvexOn ℝ A ψ₂)
    (h : ∀ᵐ x ∂μ, x ∈ A → fderiv ℝ ψ₁ x = fderiv ℝ ψ₂ x) :
    ∃ C, ∀ x ∈ A, ψ₁ x = ψ₂ x + C := by
  refine exists_const_of_ae_isSubgradientOn μ hAo hAc (h₁.continuousOn hAo)
    (h₂.continuousOn hAo) ?_
  filter_upwards [h, ae_differentiableAt_of_convexOn μ hAo h₁,
    ae_differentiableAt_of_convexOn μ hAo h₂]
    with x hx hd₁ hd₂ hxA
  refine ⟨(fderiv ℝ ψ₁ x : E →L[ℝ] ℝ).toLinearMap,
    isSubgradientOn_fderiv_of_convexOn h₁ hxA (hd₁ hxA), ?_⟩
  rw [hx hxA]
  exact isSubgradientOn_fderiv_of_convexOn h₂ hxA (hd₂ hxA)

end Gradient

end EmpiricalProcess.DelBarrioLoubes
