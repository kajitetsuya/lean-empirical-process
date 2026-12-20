/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegressionEntropy
import Mathlib.MeasureTheory.Function.Floor

/-!
# Kur, Gao, Guntuboyina and Sen (2024): bracketing of bounded convex functions

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. On p. 2806, before their
Theorem 4.5, the authors quote the bound of F. Gao and J. A. Wellner (*Entropy of convex
functions on ℝ^d*, Constr. Approx. 46 (2017), 565–592) for the bracketing entropy of the class
`C^Γ(Ω)` of convex functions bounded by `Γ`, *without* a Lipschitz constraint:
`log N_[](ε, C^Γ(Ω), L_p) ≲ (Γ/ε)^{d/2}`, for the `L_p` metric on a union of simplices, the
setting of Theorem 4.5. For the ball, Table 3 (p. 2793) lists a larger exponent
(`ε^{−(d−1)}` in `L_2`, `d ≥ 2`). Such functions need not be Lipschitz near the boundary of `Ω`,
so the Lipschitz bound of `Literature/ConvexRegressionEntropy.lean` does not apply directly.
This file proves the `L_1` case on convex bodies, with exponent `d/2` up to logarithmic factors,
by a layering argument of the kind used by Gao and Wellner (2017).

## Main results

* `sub_le_of_closedBall_subset`, `mem_boundedLipschitzConvexClass_closedInnerParallel`: a convex
  function bounded by `Γ` on a convex `Ω` is `(2Γ/δ)`-Lipschitz on the inner parallel set
  `Ω_δ = {x : B̄(x, δ) ⊆ Ω}`.
* `lpBracketingNumber_le_prod_of_layerNets`: brackets glued along a finite measurable partition,
  `N_[](η) ≤ ∏_k #S_k` for `η > 2 ∑_k ε_k Q(A_k)^{1/p}` (`p ≥ 1`, any finite measure `Q`); a
  weaker, triangle-inequality form of the gluing in the proof of Theorem 4.5 (Supplement,
  Appendix B.5, p. 17), sufficient for `p = 1`.
* `lpBracketingNumber_boundedConvexClass_le_dyadic`: for compact convex `Ω ⊆ B(0, R) ⊆ ℝ^d`,
  any finite measure `Q` on `Ω` and any `p ≥ 1`, the bracketing number of `C^Γ(Ω)` in `L_p(Q)`
  is at most `N`, with `log N ≤ ∑_k bronsteinBound d (max(D_k, ε_k)/ε_k)`, using dyadic layers
  `{Δ/2^{k+1} < dist(·, Ωᶜ) ≤ Δ/2^k}`, accuracies `ε_k` and the bracket `[−Γ, Γ]` on the
  boundary strip `{dist(·, Ωᶜ) ≤ Δ/2^K}`.
* `l1BracketingNumber_boundedConvexClass_le`: for `p = 1` and `Q` with thin boundary strips,
  `Q(dist(·, Ωᶜ) ≤ t) ≤ M t`, an explicit bound with free parameters; the parameter choice in
  its docstring gives `log N_[](η, C^Γ(Ω), L_1(Q)) ≲ η^{−d/2} (log(1/η))^{2 + d/2}` (this
  asymptotic form is not a separate theorem).
* `volume_boundaryStrip_le`: Lebesgue measure on a convex body containing `B̄(x₀, r)` has thin
  boundary strips, `λ(Ω ∩ {dist(·, Ωᶜ) ≤ t}) ≤ (2dt/r) λ(Ω)`; hence
  `l1BracketingNumber_boundedConvexClass_volume_le`, the `L_1(λ)` bound on a convex body.

## Method

On the dyadic layer at depth `≈ Δ/2^k` every `f ∈ C^Γ(Ω)` is `(4Γ 2^k/Δ)`-Lipschitz, so the
library's form of Bronštein's bound (`exists_supNet_boundedLipschitzConvexClass`) gives a
uniform net of accuracy `ε_k = 2^k θ` there with `log #S_k ≲ (D/θ)^{d/2} log(D/θ)`, uniformly in
`k`; the boundary strip of depth `Δ/2^K` gets the bracket `[−Γ, Γ]`. For `p = 1` the layer
masses `≲ Δ/2^k` balance the accuracies `2^k θ`, so each of the `K ≍ log(1/η)` layers costs
`L_1` size `≍ θ`.

## Deviations and what is not covered

* **Logarithms and `Γ`.** The bound carries the factor `(log(1/η))^{2 + d/2}` and depends on
  `Γ` through `D = 2(1 + 4Γ/Δ)(R + Γ)` rather than through `Γ/η` alone.
* **Only `p = 1` at the exponent `d/2`.** For `p > 1`, a calculation, not formalized here,
  shows the same layering gives only the exponent `p d/2`. Sharper `L_p` bounds on polytopes
  need a finer subdivision of the layers near the faces, which is not formalized. Table 3 of
  Kur, Gao, Guntuboyina and Sen (2024) (p. 2793), citing Gao and Wellner, lists `ε^{−d/2}` on
  polytopes and `ε^{−(d−1)}` on the ball in `L_2`; Theorem 4.5 takes `Ω` a convex body and
  measures brackets in the `L_p` metric on a union of simplices on which `f̃` is affine
  (p. 2806, (43)), where the exponent `d/2` is consistent with that table.
* **Not proved here.** Theorem 4.5 (bracketing in an `L_p` ball around a piecewise affine
  function, with only logarithmic dependence on `Γ`) is in
  `Literature/ConvexRegressionLocalized.lean`, conditional on the Gao–Wellner bound
  `GaoWellnerPolytopeBracketing`. Theorem 4.11 (discrete metric entropy on a polytope grid) is
  in `Literature/ConvexRegressionDiscrete.lean` only on a user-chosen interior core `⋃ S_i`
  (strictly inside the paper's `Ω₀` in general), under counting hypotheses on the pieces;
  unconditional versions of Theorems 3.3–3.6 are not proved.
-/

namespace EmpiricalProcess.ConvexRegression

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Brackets glued along a finite partition -/

section Glue

variable {X : Type*} [MeasurableSpace X]

/-- The function equal to `σ k` on the `k`-th piece `ℓ⁻¹{k}` of a finite partition. -/
def glueLayers {m : ℕ} (ℓ : X → Fin m) (σ : Fin m → X → ℝ) : X → ℝ :=
  fun x => σ (ℓ x) x

omit [MeasurableSpace X] in
theorem glueLayers_eq_sum {m : ℕ} (ℓ : X → Fin m) (σ : Fin m → X → ℝ) :
    glueLayers ℓ σ = ∑ k, (ℓ ⁻¹' {k}).indicator (σ k) := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single (ℓ x)]
  · simp [glueLayers]
  · intro k _ hk
    exact indicator_of_notMem (show x ∉ ℓ ⁻¹' {k} from fun h => hk (Eq.symm h)) _
  · simp

theorem measurable_glueLayers {m : ℕ} {ℓ : X → Fin m} (hℓ : ∀ k, MeasurableSet (ℓ ⁻¹' {k}))
    {σ : Fin m → X → ℝ} (hσ : ∀ k, Measurable (σ k)) : Measurable (glueLayers ℓ σ) := by
  rw [glueLayers_eq_sum, Finset.sum_fn]
  exact Finset.measurable_sum _ fun k _ => (hσ k).indicator (hℓ k)

theorem memLp_glueLayers {Q : Measure X} {p : ℝ≥0∞} {m : ℕ} {ℓ : X → Fin m}
    (hℓ : ∀ k, MeasurableSet (ℓ ⁻¹' {k})) {σ : Fin m → X → ℝ} (hσ : ∀ k, MemLp (σ k) p Q) :
    MemLp (glueLayers ℓ σ) p Q := by
  rw [glueLayers_eq_sum]
  exact memLp_finsetSum' _ fun k _ => (hσ k).indicator (hℓ k).nullMeasurableSet

theorem eLpNorm_glueLayers_const_le {Q : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p) {m : ℕ}
    {ℓ : X → Fin m} (hℓ : ∀ k, MeasurableSet (ℓ ⁻¹' {k})) {ε : Fin m → ℝ}
    (hε : ∀ k, 0 ≤ ε k) :
    eLpNorm (glueLayers ℓ fun k _ => ε k) p Q ≤
      ∑ k, ENNReal.ofReal (ε k) * Q (ℓ ⁻¹' {k}) ^ (1 / p.toReal) := by
  rw [glueLayers_eq_sum]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (eLpNorm_indicator_const_le _ p (hℓ k).nullMeasurableSet).trans_eq ?_
  rw [Real.eNorm_eq_ofReal (hε k)]

/-- **Brackets glued along a finite measurable partition.** Let `ℓ : X → Fin m` have
measurable fibres `A_k = ℓ⁻¹{k}`, and for each `k` let `S k` be a finite set of measurable
functions in `L_p(Q)` that is an `ε_k`-net of `F` uniformly on `A_k`. Then the glued functions
`x ↦ σ_{ℓ(x)}(x)`, `σ ∈ ∏_k S k`, with widths `x ↦ ε_{ℓ(x)}`, give
`N_[](η, F, L_p(Q)) ≤ ∏_k #(S k)` for every `p ≥ 1` and every
`η > 2 ∑_k ε_k Q(A_k)^{1/p}`. This is a weaker, triangle-inequality form of the gluing in the
proof of Theorem 4.5 of Kur, Gao, Guntuboyina and Sen (2024) (Supplement, Appendix B.5, p. 17,
where brackets on simplices are glued), sufficient for `p = 1`, in the form of the
net-to-bracket device of van der Vaart and Wellner (2023), *Weak Convergence and Empirical
Processes*, 2nd ed., Corollary 2.7.2 (p. 225). The size is the sum `∑_k ε_k Q(A_k)^{1/p}`
rather than `(∑_k ε_k^p Q(A_k))^{1/p}`; for `p = 1` they agree. -/
theorem lpBracketingNumber_le_prod_of_layerNets {Q : Measure X} [IsFiniteMeasure Q]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Set (X → ℝ)} {m : ℕ} (ℓ : X → Fin m)
    (hℓ : ∀ k, MeasurableSet (ℓ ⁻¹' {k})) (S : Fin m → Finset (X → ℝ))
    (hSm : ∀ k, ∀ g ∈ S k, Measurable g) (hSL : ∀ k, ∀ g ∈ S k, MemLp g p Q)
    (ε : Fin m → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (hnet : ∀ k, ∀ f ∈ F, ∃ g ∈ S k, ∀ x, ℓ x = k → |f x - g x| ≤ ε k) {η : ℝ≥0∞}
    (hη : 2 * ∑ k, ENNReal.ofReal (ε k) * Q (ℓ ⁻¹' {k}) ^ (1 / p.toReal) < η) :
    lpBracketingNumber Q p η F ≤ ∏ k, (S k).card := by
  classical
  have h := lpBracketingNumber_le_of_net (Q := Q) (F := F) (Fintype.piFinset S)
    (g := glueLayers ℓ) (w := glueLayers ℓ fun k _ => ε k)
    (fun σ hσ => measurable_glueLayers hℓ fun k => hSm k _ (Fintype.mem_piFinset.1 hσ k))
    (fun σ hσ => (memLp_glueLayers hℓ fun k => hSL k _
      (Fintype.mem_piFinset.1 hσ k)).eLpNorm_lt_top)
    (measurable_glueLayers hℓ fun _ => measurable_const)
    (memLp_glueLayers hℓ fun _ => memLp_const _).eLpNorm_lt_top (fun x => hε _)
    (fun f hf => ?_) (lt_of_le_of_lt (by gcongr; exact eLpNorm_glueLayers_const_le hp hℓ hε) hη)
  · rw [Fintype.card_piFinset] at h
    exact_mod_cast h
  · choose g hgS hg using fun k => hnet k f hf
    exact ⟨g, Fintype.mem_piFinset.2 hgS, fun x => hg (ℓ x) x rfl⟩

end Glue

/-! ### Lipschitz control on inner parallel sets -/

section Inner

variable {E : Type*} [NormedAddCommGroup E]

/-- The closed inner parallel set `{x : B̄(x, δ) ⊆ Ω}`; it contains the open inner parallel set
`innerParallel δ Ω = {x : d(x, Ωᶜ) > δ}` (`innerParallel_subset_closedInnerParallel`). -/
def closedInnerParallel (δ : ℝ) (Ω : Set E) : Set E := {x | closedBall x δ ⊆ Ω}

theorem innerParallel_subset_closedInnerParallel (δ : ℝ) (Ω : Set E) :
    innerParallel δ Ω ⊆ closedInnerParallel δ Ω := by
  intro x hx y hy
  by_contra hyΩ
  have h1 : infEDist x Ωᶜ ≤ edist x y := infEDist_le_edist_of_mem hyΩ
  have h2 : edist x y ≤ ENNReal.ofReal δ := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact hy)
  exact absurd (lt_of_lt_of_le hx (h1.trans h2)) (lt_irrefl _)

theorem closedInnerParallel_subset {Ω : Set E} {δ : ℝ} (hδ : 0 ≤ δ) : closedInnerParallel δ Ω ⊆ Ω :=
  fun _ hx => hx (mem_closedBall_self hδ)

theorem convex_closedInnerParallel [NormedSpace ℝ E] {Ω : Set E} (hΩ : Convex ℝ Ω) (δ : ℝ) :
    Convex ℝ (closedInnerParallel δ Ω) := by
  intro x hx y hy a b ha hb hab z hz
  set v := z - (a • x + b • y)
  have hv : ‖v‖ ≤ δ := by rw [← dist_eq_norm]; exact hz
  have hxv : x + v ∈ Ω := hx (by rw [mem_closedBall, dist_eq_norm]; simpa using hv)
  have hyv : y + v ∈ Ω := hy (by rw [mem_closedBall, dist_eq_norm]; simpa using hv)
  have e : z = a • (x + v) + b • (y + v) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    simp [v]
  rw [e]
  exact hΩ hxv hyv ha hb hab

theorem closedInnerParallel_eq_iInter (δ : ℝ) (Ω : Set E) :
    closedInnerParallel δ Ω = ⋂ v ∈ closedBall (0 : E) δ, (fun x => x + v) ⁻¹' Ω := by
  ext x
  simp only [closedInnerParallel, mem_ofPred_eq, mem_iInter, mem_preimage, mem_closedBall_zero_iff]
  constructor
  · intro h v hv
    exact h (by rw [mem_closedBall, dist_eq_norm]; simpa using hv)
  · intro h z hz
    have := h (z - x) (by rw [← dist_eq_norm]; exact hz)
    simpa using this

theorem isClosed_closedInnerParallel {Ω : Set E} (hΩ : IsClosed Ω) (δ : ℝ) :
    IsClosed (closedInnerParallel δ Ω) := by
  rw [closedInnerParallel_eq_iInter]
  exact isClosed_biInter fun v _ => hΩ.preimage (continuous_id.add continuous_const)

/-- Points farther than `δ` from the complement lie in the inner parallel set. -/
theorem mem_closedInnerParallel_of_lt_infDist {Ω : Set E} {δ : ℝ} {x : E}
    (h : δ < infDist x Ωᶜ) : x ∈ closedInnerParallel δ Ω := by
  intro y hy
  by_contra hyΩ
  have := infDist_le_dist_of_mem (x := x) (show y ∈ Ωᶜ from hyΩ)
  rw [mem_closedBall, dist_comm] at hy
  linarith

/-- **Lipschitz control of a bounded convex function away from the boundary.** If `f` is
convex on `Ω`, `|f| ≤ Γ` on `Ω`, `B̄(x, δ) ⊆ Ω` (`δ > 0`) and `y ∈ Ω`, then
`f(x) − f(y) ≤ (2Γ/δ) ‖x − y‖`: extend the segment from `y` through `x` by `δ`. -/
theorem sub_le_of_closedBall_subset [NormedSpace ℝ E] {Ω : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ Ω f) {Γ : ℝ} (hfΓ : ∀ z ∈ Ω, |f z| ≤ Γ) {δ : ℝ} (hδ : 0 < δ) {x y : E}
    (hx : closedBall x δ ⊆ Ω)
    (hy : y ∈ Ω) : f x - f y ≤ 2 * Γ / δ * dist x y := by
  have hΓ : 0 ≤ Γ := (abs_nonneg _).trans (hfΓ y hy)
  obtain ⟨t, ht⟩ : ∃ t, dist x y = t := ⟨_, rfl⟩
  rw [ht]
  rcases (show 0 ≤ t from ht ▸ dist_nonneg).eq_or_lt with h0 | htpos
  · rw [← h0, mul_zero, dist_eq_zero.1 (ht.trans h0.symm), sub_self]
  set z := x + (δ / t) • (x - y)
  have hz : z ∈ Ω := hx (by
    rw [mem_closedBall, dist_eq_norm]
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hδ, ← dist_eq_norm, ht, abs_of_pos htpos]
    rw [div_mul_cancel₀ _ htpos.ne'])
  set a := δ / (t + δ)
  set b := t / (t + δ)
  have hpos : 0 < t + δ := by linarith
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hbc : b * (δ / t) = a := by simp only [a, b]; field_simp
  have hcomb : a • y + b • z = x := by
    calc a • y + b • z = a • y + (b • x + ((b * (δ / t)) • x - (b * (δ / t)) • y)) := by
          simp only [z, smul_add, smul_sub, smul_smul]
      _ = (a + b) • x := by rw [hbc]; module
      _ = x := by rw [hab, one_smul]
  have hconv := hf.2 hy hz (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hfz := (abs_le.1 (hfΓ z hz)).2
  have hfy := (abs_le.1 (hfΓ y hy)).1
  have h1 : f x - f y ≤ b * (2 * Γ) := by
    have : f x - f y ≤ b * (f z - f y) := by
      have : a = 1 - b := by linarith
      rw [this] at hconv; linarith
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine h1.trans ?_
  have hb : b ≤ t / δ := div_le_div_of_nonneg_left htpos.le hδ (by linarith)
  calc b * (2 * Γ) ≤ t / δ * (2 * Γ) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = 2 * Γ / δ * t := by ring

/-- A convex function bounded by `Γ` on a convex `Ω` is `(2Γ/δ)`-Lipschitz on the inner parallel
set `Ω_δ = {x : B̄(x, δ) ⊆ Ω}`; the standard estimate behind the layering arguments of Gao and
Wellner (2017). Non-vacuity: `f = 0` satisfies the hypotheses for `Γ = 0`, and every affine
function bounded by `Γ` on `Ω` does for that `Γ`. -/
theorem mem_boundedLipschitzConvexClass_closedInnerParallel [NormedSpace ℝ E] {Ω : Set E}
    {Γ δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} (hf : f ∈ boundedConvexClass Ω Γ) :
    f ∈ boundedLipschitzConvexClass (closedInnerParallel δ Ω) Γ (2 * Γ / δ) := by
  have hsub := closedInnerParallel_subset (Ω := Ω) hδ.le
  have hco : ConvexOn ℝ (closedInnerParallel δ Ω) f :=
    hf.1.subset hsub (convex_closedInnerParallel hf.1.1 δ)
  refine ⟨⟨hco, fun z hz => hf.2 z (hsub hz)⟩, hco, fun y hy z hz => abs_le.2 ⟨?_, ?_⟩⟩
  · have := sub_le_of_closedBall_subset hf.1 hf.2 hδ hz (hsub hy)
    rw [dist_comm] at this
    linarith
  · exact sub_le_of_closedBall_subset hf.1 hf.2 hδ hy (hsub hz)

end Inner

/-! ### The per-layer net -/

section LayerNet

/-- The right-hand side of the library's form of Bronštein's bound at ratio `r = D/ε`:
`3(d + 1)² (6√(d + 1))^d r^{d/2} log(10√(d + 1) r)`. -/
noncomputable def bronsteinBound (d : ℕ) (r : ℝ) : ℝ :=
  3 * (d + 1) ^ 2 * (6 * Real.sqrt (d + 1)) ^ d * Real.sqrt r ^ d *
    Real.log (10 * Real.sqrt (d + 1) * r)

private theorem one_le_ten_mul_sqrt_mul (d : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ 10 * Real.sqrt (d + 1) * r := by
  have h1 : 1 ≤ Real.sqrt (d + 1) := by
    exact Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  nlinarith

theorem bronsteinBound_nonneg (d : ℕ) {r : ℝ} (hr : 1 ≤ r) : 0 ≤ bronsteinBound d r := by
  unfold bronsteinBound
  have := Real.log_nonneg (one_le_ten_mul_sqrt_mul d hr)
  positivity

theorem bronsteinBound_mono (d : ℕ) {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    bronsteinBound d r ≤ bronsteinBound d s := by
  unfold bronsteinBound
  have h0 := Real.log_nonneg (one_le_ten_mul_sqrt_mul d hr)
  have hl : Real.log (10 * Real.sqrt (d + 1) * r) ≤ Real.log (10 * Real.sqrt (d + 1) * s) :=
    Real.log_le_log (by linarith [one_le_ten_mul_sqrt_mul d hr])
      (mul_le_mul_of_nonneg_left hrs (by positivity))
  have hs : Real.sqrt r ^ d ≤ Real.sqrt s ^ d :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hrs) d
  gcongr

/-- `log ∏ cₖ ≤ ∑ log cₖ` for natural numbers (with equality unless some `cₖ = 0`). -/
private theorem log_prod_natCast_le {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    Real.log ((∏ k ∈ s, c k : ℕ) : ℝ) ≤ ∑ k ∈ s, Real.log (c k) := by
  by_cases h : ∃ k ∈ s, c k = 0
  · obtain ⟨k, hk, h0⟩ := h
    rw [Finset.prod_eq_zero hk h0, Nat.cast_zero, Real.log_zero]
    exact Finset.sum_nonneg fun k _ => Real.log_natCast_nonneg _
  · push Not at h
    rw [Nat.cast_prod, Real.log_prod fun k hk => by exact_mod_cast h k hk]

variable {d : ℕ}

/-- **One layer.** Let `Ω ⊆ B(0, R) ⊆ ℝ^d` be compact, `Γ ≥ 0`, `δ > 0`, `ε > 0`
and `D = 2(1 + 2Γ/δ)(R + Γ)`. There is a finite set `S` of measurable functions on `Ω`, bounded
by `Γ`, such that every convex `f` with `|f| ≤ Γ` on `Ω` is within `ε` of some `g ∈ S` at every
point of `Ω` at distance more than `δ` from `Ωᶜ`, and
`log #S ≤ bronsteinBound d (max D ε / ε)`. For `ε ≤ D` this is Bronštein's bound for the
`(2Γ/δ)`-Lipschitz class on the inner parallel set `Ω_δ`
(`mem_boundedLipschitzConvexClass_closedInnerParallel`,
`exists_supNet_boundedLipschitzConvexClass`);
for `ε > D ≥ Γ` the single function `0` suffices. -/
theorem exists_innerLayerNet {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {R Γ δ ε : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ S : Finset (Ω → ℝ), (∀ g ∈ S, Measurable g ∧ ∀ y, |g y| ≤ Γ) ∧
      (∀ f ∈ boundedConvexClass Ω Γ, ∃ g ∈ S, ∀ y : Ω,
        δ < infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ → |f y - g y| ≤ ε) ∧
      Real.log S.card ≤ bronsteinBound d (max (2 * (1 + 2 * Γ / δ) * (R + Γ)) ε / ε) := by
  classical
  set D := 2 * (1 + 2 * Γ / δ) * (R + Γ) with hD
  have hL : 0 ≤ 2 * Γ / δ := by positivity
  have hΓD : Γ ≤ D := by
    have : 1 ≤ 1 + 2 * Γ / δ := by linarith
    nlinarith
  by_cases hεD : ε ≤ D
  · set Ω' := closedInnerParallel δ Ω
    have hΩ'c : IsClosed Ω' := isClosed_closedInnerParallel hΩ.isClosed δ
    have hΩ'Ω : Ω' ⊆ Ω := closedInnerParallel_subset hδ.le
    obtain ⟨S0, hS0F, hnet0, hcard0⟩ := exists_supNet_boundedLipschitzConvexClass
      (hΩ.of_isClosed_subset hΩ'c hΩ'Ω) (hΩ'Ω.trans hΩR) hL hε hεD (B := Γ)
    set A : Set Ω := {y | (y : EuclideanSpace ℝ (Fin d)) ∈ Ω'}
    have hA : MeasurableSet A := (hΩ'c.preimage continuous_subtypeVal).measurableSet
    let cut : (EuclideanSpace ℝ (Fin d) → ℝ) → Ω → ℝ := fun g => A.piecewise (fun y => g y) 0
    refine ⟨S0.image cut, ?_, ?_, ?_⟩
    · intro g' hg'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
      have hgF := hS0F hg
      refine ⟨ContinuousOn.measurable_piecewise ?_ continuousOn_const hA, fun y => ?_⟩
      · refine (LipschitzOnWith.of_dist_le_mul (K := (2 * Γ / δ).toNNReal)
          fun y hy z hz => ?_).continuousOn
        rw [Real.coe_toNNReal _ hL, Real.dist_eq, Subtype.dist_eq]
        exact hgF.2.2 y hy z hz
      · by_cases hy : y ∈ A
        · simp only [cut, piecewise_eq_of_mem _ _ _ hy]
          exact hgF.1.2 y hy
        · simp only [cut, piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply, abs_zero]
          exact hΓ
    · intro f hf
      obtain ⟨g, hg, hfg⟩ := hnet0 f (mem_boundedLipschitzConvexClass_closedInnerParallel hδ hf)
      refine ⟨cut g, Finset.mem_image_of_mem _ hg, fun y hy => ?_⟩
      have hyA : y ∈ A := mem_closedInnerParallel_of_lt_infDist hy
      simp only [cut, piecewise_eq_of_mem _ _ _ hyA]
      exact hfg y hyA
    · have hmax : max D ε = D := max_eq_left hεD
      rw [hmax]
      have hb : bronsteinBound d (D / ε) = 3 * (d + 1) ^ 2 * (6 * Real.sqrt (d + 1)) ^ d *
          Real.sqrt (2 * (1 + 2 * Γ / δ) * (R + Γ) / ε) ^ d *
          Real.log (10 * Real.sqrt (d + 1) * (2 * (1 + 2 * Γ / δ) * (R + Γ)) / ε) := by
        rw [bronsteinBound, mul_div_assoc (10 * Real.sqrt _)]
      rw [hb]
      refine le_trans ?_ hcard0
      rcases Nat.eq_zero_or_pos (S0.image cut).card with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Finset.card_image_le)
  · push Not at hεD
    refine ⟨{0}, fun g hg => ?_, fun f hf => ⟨0, Finset.mem_singleton_self _, fun y _ => ?_⟩, ?_⟩
    · rw [Finset.mem_singleton.1 hg]
      exact ⟨measurable_const, fun _ => by simpa using hΓ⟩
    · simp only [Pi.zero_apply, sub_zero]
      linarith [hf.2 y y.2]
    · rw [Finset.card_singleton, Nat.cast_one, Real.log_one]
      exact bronsteinBound_nonneg d (by rw [le_div_iff₀ hε, one_mul]; exact le_max_right _ _)

end LayerNet

/-! ### Dyadic layers by distance to the boundary -/

section Dyadic

variable {X : Type*}

/-- The dyadic layer of a point at depth `ρ(y)`: `K` (the boundary strip) if
`ρ(y) ≤ Δ/2^K`, and otherwise the `k < K` with `Δ/2^{k+1} < ρ(y) ≤ Δ/2^k` (`k = 0` also
containing every point of depth `> Δ`). -/
noncomputable def dyadicLayer (ρ : X → ℝ) (Δ : ℝ) (K : ℕ) (y : X) : Fin (K + 1) :=
  if ρ y ≤ Δ / 2 ^ K then Fin.last K
  else ⟨min (Nat.log 2 ⌊Δ / ρ y⌋₊) K, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem measurable_dyadicLayer [MeasurableSpace X] {ρ : X → ℝ} (hρ : Measurable ρ) (Δ : ℝ)
    (K : ℕ) : Measurable (dyadicLayer ρ Δ K) :=
  Measurable.ite (measurableSet_le hρ measurable_const) measurable_const
    ((measurable_from_nat (f := fun n : ℕ => (⟨min (Nat.log 2 n) K,
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (K + 1)))).comp
      (Measurable.nat_floor (f := fun y => Δ / ρ y) (by fun_prop)))

private theorem log_floor_lt_of_not_le {ρ Δ : ℝ} {K : ℕ} (hK : 0 < K) (hΔ : 0 < Δ)
    (h : ¬ρ ≤ Δ / 2 ^ K) : Nat.log 2 ⌊Δ / ρ⌋₊ < K := by
  push Not at h
  have hρ : 0 < ρ := lt_trans (by positivity) h
  have h1 : Δ / ρ < 2 ^ K := by
    rw [div_lt_iff₀ hρ]
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  have h2 : ⌊Δ / ρ⌋₊ < 2 ^ K := by
    have := Nat.floor_le (div_nonneg hΔ.le hρ.le)
    exact_mod_cast this.trans_lt h1
  rcases Nat.eq_zero_or_pos ⌊Δ / ρ⌋₊ with h0 | h0
  · rw [h0, Nat.log_zero_right]; exact hK
  · exact Nat.log_lt_of_lt_pow h0.ne' h2

theorem dyadicLayer_val_of_not_le {ρ : X → ℝ} {Δ : ℝ} {K : ℕ} (hK : 0 < K) (hΔ : 0 < Δ)
    {y : X} (h : ¬ρ y ≤ Δ / 2 ^ K) :
    (dyadicLayer ρ Δ K y : ℕ) = Nat.log 2 ⌊Δ / ρ y⌋₊ := by
  simp only [dyadicLayer, h, ↓reduceIte]
  exact min_eq_left (log_floor_lt_of_not_le hK hΔ h).le

theorem le_of_dyadicLayer_eq_last {ρ : X → ℝ} {Δ : ℝ} {K : ℕ} (hK : 0 < K) (hΔ : 0 < Δ)
    {y : X} (h : dyadicLayer ρ Δ K y = Fin.last K) : ρ y ≤ Δ / 2 ^ K := by
  by_contra hc
  have h1 := dyadicLayer_val_of_not_le hK hΔ hc
  rw [h, Fin.val_last] at h1
  exact (log_floor_lt_of_not_le hK hΔ hc).ne h1.symm

theorem lt_of_dyadicLayer_eq {ρ : X → ℝ} {Δ : ℝ} {K : ℕ} (hK : 0 < K) (hΔ : 0 < Δ) {y : X}
    {k : ℕ} (hk : k < K) (h : (dyadicLayer ρ Δ K y : ℕ) = k) : Δ / 2 ^ (k + 1) < ρ y := by
  have hc : ¬ρ y ≤ Δ / 2 ^ K := by
    intro hc
    simp only [dyadicLayer, hc, ↓reduceIte, Fin.val_last] at h
    omega
  have h1 := dyadicLayer_val_of_not_le hK hΔ hc
  have hρ : 0 < ρ y := lt_trans (by positivity) (not_le.1 hc)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) one_lt_two ⌊Δ / ρ y⌋₊
  rw [← h1, h] at h2
  have h3 : Δ / ρ y < 2 ^ (k + 1) := by
    have := Nat.lt_floor_add_one (Δ / ρ y)
    have h4 : ((⌊Δ / ρ y⌋₊ : ℕ) : ℝ) + 1 ≤ 2 ^ (k + 1) := by exact_mod_cast h2
    linarith
  rw [div_lt_iff₀ hρ] at h3
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem le_of_dyadicLayer_eq {ρ : X → ℝ} {Δ : ℝ} {K : ℕ} (hK : 0 < K) (hΔ : 0 < Δ) {y : X}
    {k : ℕ} (hk0 : 1 ≤ k) (hk : k < K) (h : (dyadicLayer ρ Δ K y : ℕ) = k) :
    ρ y ≤ Δ / 2 ^ k := by
  have hc : ¬ρ y ≤ Δ / 2 ^ K := by
    intro hc
    simp only [dyadicLayer, hc, ↓reduceIte, Fin.val_last] at h
    omega
  have h1 := dyadicLayer_val_of_not_le hK hΔ hc
  have hρ : 0 < ρ y := lt_trans (by positivity) (not_le.1 hc)
  rw [h] at h1
  have hn : ⌊Δ / ρ y⌋₊ ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_right] at h1
    omega
  have h2 := Nat.pow_log_le_self 2 hn
  rw [← h1] at h2
  have h3 : (2 : ℝ) ^ k ≤ Δ / ρ y :=
    le_trans (by exact_mod_cast h2) (Nat.floor_le (div_nonneg hΔ.le hρ.le))
  rw [le_div_iff₀ hρ] at h3
  rw [le_div_iff₀ (by positivity)]
  linarith

end Dyadic

/-! ### Bracketing of bounded convex functions -/

section Main

variable {d : ℕ}

/-- **`L_p` bracketing of bounded convex functions without a Lipschitz bound, dyadic form.**
Let `Ω ⊆ B(0, R) ⊆ ℝ^d` be compact (the class is empty unless `Ω` is convex), `Γ ≥ 0`,
`Δ > 0`, `K ≥ 1`, and let
`ε_0, …, ε_{K−1} > 0` be accuracies. Write `ρ(y) = dist(y, Ωᶜ)` and split `Ω` into the dyadic
layers `{Δ/2^{k+1} < ρ ≤ Δ/2^k}` (`k < K`, layer `0` containing all of `{ρ > Δ/2}`) and the
boundary strip `{ρ ≤ Δ/2^K}`. On layer `k` every convex `f` with `|f| ≤ Γ` is
`(4Γ 2^k/Δ)`-Lipschitz (`mem_boundedLipschitzConvexClass_closedInnerParallel`), so
Bronštein's bound gives a uniform `ε_k`-net there (`exists_innerLayerNet`); on the strip the
bracket `[−Γ, Γ]` is used. For every finite measure `Q` on `Ω`, every `p ≥ 1` and every `η` with
`η > 2 (∑_{k<K} ε_k Q(A_k)^{1/p} + Γ Q(ρ ≤ Δ/2^K)^{1/p})`, where `A_0 = Ω` and
`A_k = {ρ ≤ Δ/2^k}` for `k ≥ 1`, the class `C^Γ(Ω)` of convex functions bounded by `Γ`
(restricted to `Ω`) has `N_[](η, C^Γ(Ω), L_p(Q)) ≤ N` with
`log N ≤ ∑_{k<K} bronsteinBound d (max(D_k, ε_k)/ε_k)`, `D_k = 2(1 + 4Γ 2^k/Δ)(R + Γ)`.

This is a layering argument of the kind used by Gao and Wellner (2017) (F. Gao and J. A.
Wellner, *Entropy of convex functions on ℝ^d*, Constr. Approx. 46, 565–592) for the bracketing
entropy of bounded convex functions that Kur, Gao, Guntuboyina and Sen (2024), p. 2806, quote
before Theorem 4.5, with one layer per dyadic depth and no further subdivision of the layers.
No condition on `Q` is needed here; the masses of the boundary layers enter the size, so rates
follow from bounds on `Q(ρ ≤ t)` (`l1BracketingNumber_boundedConvexClass_le`). -/
theorem lpBracketingNumber_boundedConvexClass_le_dyadic
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {R Γ Δ : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ)
    {K : ℕ} (hK : 0 < K) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    {Q : Measure Ω} [IsFiniteMeasure Q] {p : ℝ≥0∞} (hp : 1 ≤ p) {η : ℝ≥0∞}
    (hη : 2 * (∑ k ∈ Finset.range K, ENNReal.ofReal (ε k) *
        Q (if k = 0 then univ
          else {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ k})
          ^ (1 / p.toReal) +
      ENNReal.ofReal Γ * Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ K}
          ^ (1 / p.toReal)) < η) :
    ∃ N : ℕ, Real.log N ≤ ∑ k ∈ Finset.range K,
        bronsteinBound d (max (2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ)) (ε k) / ε k) ∧
      lpBracketingNumber Q p η ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N := by
  classical
  set ρ : Ω → ℝ := fun y => infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ with hρdef
  have hρ : Measurable ρ :=
    ((continuous_infDist_pt _).comp continuous_subtypeVal).measurable
  set ℓ := dyadicLayer ρ Δ K
  have hℓ : ∀ k, MeasurableSet (ℓ ⁻¹' {k}) := fun k =>
    measurable_dyadicLayer hρ Δ K (measurableSet_singleton k)
  have hnetN : ∀ n : ℕ, ∃ S : Finset (Ω → ℝ), (∀ g ∈ S, Measurable g ∧ ∀ y, |g y| ≤ Γ) ∧
      (∀ f ∈ boundedConvexClass Ω Γ, ∃ g ∈ S, ∀ y : Ω,
        Δ / 2 ^ (n + 1) < ρ y → |f y - g y| ≤ ε n) ∧
      Real.log S.card ≤
        bronsteinBound d (max (2 * (1 + 4 * Γ * 2 ^ n / Δ) * (R + Γ)) (ε n) / ε n) := by
    intro n
    have e : 2 * Γ / (Δ / 2 ^ (n + 1)) = 4 * Γ * 2 ^ n / Δ := by
      field_simp; ring
    have := exists_innerLayerNet hΩ hΩR hR hΓ (δ := Δ / 2 ^ (n + 1)) (by positivity)
      (hε n)
    rwa [e] at this
  choose S hSb hSnet hScard using hnetN
  let S' : Fin (K + 1) → Finset (Ω → ℝ) := fun k => if (k : ℕ) < K then S k else {0}
  let ε' : Fin (K + 1) → ℝ := fun k => if (k : ℕ) < K then ε k else Γ
  have hS'b : ∀ k, ∀ g ∈ S' k, Measurable g ∧ ∀ y, |g y| ≤ Γ := by
    intro k g hg
    by_cases hk : (k : ℕ) < K
    · simp only [S', hk, ↓reduceIte] at hg
      exact hSb k g hg
    · simp only [S', hk, ↓reduceIte, Finset.mem_singleton] at hg
      rw [hg]
      exact ⟨measurable_const, fun _ => by simpa using hΓ⟩
  have hnet : ∀ k, ∀ f ∈ (fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ,
      ∃ g ∈ S' k, ∀ y, ℓ y = k → |f y - g y| ≤ ε' k := by
    rintro k _ ⟨f, hf, rfl⟩
    by_cases hk : (k : ℕ) < K
    · obtain ⟨g, hg, hfg⟩ := hSnet k f hf
      refine ⟨g, by simpa [S', hk] using hg, fun y hy => ?_⟩
      simp only [ε', hk, ↓reduceIte]
      exact hfg y (lt_of_dyadicLayer_eq hK hΔ hk (congrArg Fin.val hy))
    · refine ⟨0, by simp [S', hk], fun y _ => ?_⟩
      simp only [ε', hk, ↓reduceIte, Pi.zero_apply, sub_zero]
      exact hf.2 y y.2
  have hsize : ∑ k, ENNReal.ofReal (ε' k) * Q (ℓ ⁻¹' {k}) ^ (1 / p.toReal) ≤
      ∑ k ∈ Finset.range K, ENNReal.ofReal (ε k) *
        Q (if k = 0 then univ
          else {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ k})
          ^ (1 / p.toReal) +
      ENNReal.ofReal Γ * Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ K}
          ^ (1 / p.toReal) := by
    have hexp : 0 ≤ 1 / p.toReal := by positivity
    rw [Fin.sum_univ_castSucc, Finset.sum_range]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
    · simp only [ε', Fin.val_castSucc, i.is_lt, ↓reduceIte]
      refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono fun y hy => ?_) hexp)
      by_cases hi : (i : ℕ) = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, mem_ofPred_eq]
        exact le_of_dyadicLayer_eq (ρ := ρ) (y := y) hK hΔ (Nat.one_le_iff_ne_zero.2 hi) i.is_lt
          ((congrArg Fin.val hy).trans (Fin.val_castSucc i))
    · simp only [ε', Fin.val_last, lt_irrefl, ↓reduceIte]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono fun y hy =>
        le_of_dyadicLayer_eq_last hK hΔ hy) hexp)
  have h := lpBracketingNumber_le_prod_of_layerNets (Q := Q) hp ℓ hℓ S'
    (fun k g hg => (hS'b k g hg).1)
    (fun k g hg => MemLp.of_bound (hS'b k g hg).1.aestronglyMeasurable Γ
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact (hS'b k g hg).2 y))
    ε' (fun k => by by_cases hk : (k : ℕ) < K <;> simp [ε', hk, (hε k).le, hΓ])
    hnet (lt_of_le_of_lt (by gcongr) hη)
  refine ⟨∏ k, (S' k).card, ?_, h⟩
  refine (log_prod_natCast_le _ _).trans ?_
  rw [Fin.sum_univ_castSucc, Finset.sum_range]
  simp only [S', Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_irrefl,
    Finset.card_singleton, Nat.cast_one, Real.log_one, add_zero]
  exact Finset.sum_le_sum fun k _ => hScard k

end Main

/-! ### The `L_1` rate -/

section Rate

variable {d : ℕ}

private theorem div_le_of_dyadic {Γ Δ R θ : ℝ} (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ) (hR : 0 ≤ R) (hθ : 0 < θ)
    (k : ℕ) : 2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ) / (2 ^ k * θ) ≤
      2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ := by
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have key : 2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ) ≤ 2 * (1 + 4 * Γ / Δ) * (R + Γ) * 2 ^ k := by
    have e : 2 * (1 + 4 * Γ / Δ) * (R + Γ) * 2 ^ k =
        2 * (2 ^ k + 4 * Γ * 2 ^ k / Δ) * (R + Γ) := by ring
    rw [e]
    gcongr
  calc 2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ) / (2 ^ k * θ)
      ≤ 2 * (1 + 4 * Γ / Δ) * (R + Γ) * 2 ^ k / (2 ^ k * θ) := by gcongr
    _ = 2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ := by field_simp

/-- **`L_1` bracketing entropy of bounded convex functions without a Lipschitz bound.**
Let `Ω ⊆ B(0, R) ⊆ ℝ^d` be compact, `Γ ≥ 0`, and let `Q` be a finite measure on `Ω`
with `Q(Ω) ≤ V` whose boundary strips are thin: `Q(dist(·, Ωᶜ) ≤ t) ≤ M t` for all `t > 0`
(Lebesgue measure on a convex body is an example: `volume_boundaryStrip_le`). Then for every
`Δ > 0`, `K ≥ 1` and `θ > 0`, and every `η > 2(θ(V + K M Δ) + Γ M Δ/2^K)`,
`log N_[](η, C^Γ(Ω), L_1(Q)) ≤ K · bronsteinBound d (max(D/θ, 1))` with
`D = 2(1 + 4Γ/Δ)(R + Γ)`.

**Rate.** Fix `Δ`. Taking `K ≍ log₂(Γ M Δ/η)` and `θ ≍ η/(V + K M Δ)` gives
`log N_[](η, C^Γ(Ω), L_1(Q)) ≲ η^{−d/2} (log(1/η))^{2 + d/2}` as `η → 0`: the exponent `d/2`
quoted by Kur, Gao, Guntuboyina and Sen (2024), p. 2806, with a polylogarithmic loss. This
asymptotic form follows from the theorem by that parameter choice; it is not stated as a
separate theorem.

Deviations from the quoted Gao–Wellner bound `(Γ/ε)^{d/2}`: (i) logarithmic factors, one from
the number `K` of layers, `d/2` from the accuracy `θ ≍ η/K` per layer and one from the
library's form of Bronštein's bound; (ii) the dependence on `Γ` is through `D` and the layer
count, not through the ratio `Γ/η` alone; (iii) only `p = 1`. For `p > 1`, a calculation, not
formalized here, shows the same layering (`lpBracketingNumber_boundedConvexClass_le_dyadic`)
gives only the exponent `p d/2`; sharper `L_p` bounds on polytopes need a finer subdivision of
the layers near the faces, which is not formalized. -/
theorem l1BracketingNumber_boundedConvexClass_le
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {R Γ Δ : ℝ} (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ)
    {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) {Q : Measure Ω} [IsFiniteMeasure Q] {V M : ℝ}
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hQV : Q univ ≤ ENNReal.ofReal V)
    (hQM : ∀ t, 0 < t →
      Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ t} ≤ ENNReal.ofReal (M * t))
    {η : ℝ} (hη : 2 * (θ * (V + K * M * Δ) + Γ * M * Δ / 2 ^ K) < η) :
    ∃ N : ℕ, Real.log N ≤ K * bronsteinBound d (max (2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ) 1) ∧
      lpBracketingNumber Q 1 (ENNReal.ofReal η)
        ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N := by
  set b : ℕ → ℝ := fun k => (if k = 0 then θ * V else 0) + θ * M * Δ
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    by_cases hk : k = 0 <;> simp only [b, hk, ↓reduceIte] <;> positivity
  have hterm : ∀ k ∈ Finset.range K, ENNReal.ofReal (2 ^ k * θ) *
      Q (if k = 0 then univ
        else {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ k}) ^
        (1 / (1 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal (b k) := by
    intro k _
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, pow_zero, one_mul]
      calc ENNReal.ofReal θ * Q univ ≤ ENNReal.ofReal θ * ENNReal.ofReal V :=
            mul_le_mul' le_rfl hQV
        _ = ENNReal.ofReal (θ * V) := (ENNReal.ofReal_mul hθ.le).symm
        _ ≤ ENNReal.ofReal (b 0) := ENNReal.ofReal_le_ofReal (by simp [b]; positivity)
    · simp only [hk, ↓reduceIte]
      calc ENNReal.ofReal (2 ^ k * θ) * Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤
            Δ / 2 ^ k} ≤ ENNReal.ofReal (2 ^ k * θ) * ENNReal.ofReal (M * (Δ / 2 ^ k)) :=
            mul_le_mul' le_rfl (hQM _ (by positivity))
        _ = ENNReal.ofReal (2 ^ k * θ * (M * (Δ / 2 ^ k))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (b k) := by
            congr 1
            simp only [b, hk, ↓reduceIte, zero_add]
            field_simp
  have hsum : ∑ k ∈ Finset.range K, b k = θ * V + K * (θ * M * Δ) := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hK,
      ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hres : ENNReal.ofReal Γ *
      Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ K} ^
        (1 / (1 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal (Γ * M * Δ / 2 ^ K) := by
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    calc ENNReal.ofReal Γ * Q {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ Δ / 2 ^ K}
        ≤ ENNReal.ofReal Γ * ENNReal.ofReal (M * (Δ / 2 ^ K)) :=
          mul_le_mul' le_rfl (hQM _ (by positivity))
      _ = ENNReal.ofReal (Γ * M * Δ / 2 ^ K) := by
          rw [← ENNReal.ofReal_mul hΓ]
          congr 1
          ring
  have hη0 : 0 ≤ θ * (V + K * M * Δ) + Γ * M * Δ / 2 ^ K := by positivity
  obtain ⟨N, hN, hbr⟩ := lpBracketingNumber_boundedConvexClass_le_dyadic hΩ hΩR hR hΓ hΔ hK
    (fun k => 2 ^ k * θ) (fun k => by positivity) (Q := Q) (p := 1) le_rfl
    (η := ENNReal.ofReal η) (by
      refine lt_of_le_of_lt (b := ENNReal.ofReal (2 * (θ * (V + K * M * Δ) +
        Γ * M * Δ / 2 ^ K))) ?_ ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hη)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      refine mul_le_mul' le_rfl ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ?_ hres
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hb0 k, hsum]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  refine ⟨N, hN.trans ?_, hbr⟩
  have hc : ∀ k ∈ Finset.range K,
      bronsteinBound d (max (2 * (1 + 4 * Γ * 2 ^ k / Δ) * (R + Γ)) (2 ^ k * θ) / (2 ^ k * θ)) ≤
        bronsteinBound d (max (2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ) 1) := by
    intro k _
    have hpos : 0 < (2 : ℝ) ^ k * θ := by positivity
    rw [← max_div_div_right hpos.le, div_self hpos.ne']
    exact bronsteinBound_mono d (le_max_right _ _)
      (max_le_max (div_le_of_dyadic hΓ hΔ hR hθ k) le_rfl)
  refine (Finset.sum_le_sum hc).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Rate

/-! ### Lebesgue measure on a convex body has thin boundary strips -/

section Lebesgue

variable {d : ℕ}

/-- If `Ω` is convex, `B̄(x₀, r) ⊆ Ω` and `0 < s < r`, the homothety of ratio `1 − s/r` about
`x₀` maps `Ω` into the inner parallel set `Ω_s`: `B̄(h(y), s) ⊆ Ω` for every `y ∈ Ω`. -/
theorem closedBall_homothety_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩc : Convex ℝ Ω) {x₀ : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s < r)
    (hball : closedBall x₀ r ⊆ Ω) {y : E} (hy : y ∈ Ω) :
    closedBall (AffineMap.homothety x₀ (1 - s / r) y) s ⊆ Ω := by
  intro w hw
  set c := 1 - s / r
  have hc1 : 0 < 1 - c := by
    have e : 1 - c = s / r := by simp only [c]; ring
    rw [e]; positivity
  have hc0 : 0 ≤ c := by
    simp only [c, sub_nonneg]
    exact (div_le_one hr).2 hsr.le
  set z := AffineMap.homothety x₀ c y
  have hz : z = c • y + (1 - c) • x₀ := by
    simp only [z, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul,
      one_smul]
    abel
  set u := x₀ + (1 - c)⁻¹ • (w - z)
  have hu : u ∈ Ω := hball (by
    rw [mem_closedBall, dist_eq_norm]
    simp only [u, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hc1, ← dist_eq_norm]
    rw [inv_mul_le_iff₀ hc1]
    have : (1 - c) * r = s := by simp only [c]; field_simp; ring
    rw [this]
    exact hw)
  have hw' : w = c • y + (1 - c) • u := by
    simp only [u, smul_add, smul_smul, mul_inv_cancel₀ hc1.ne', one_smul, hz]
    abel
  rw [hw']
  exact hΩc hy hu hc0 hc1.le (by ring)

/-- **Thin boundary strips of a convex body.** If `Ω ⊆ ℝ^d` (`d ≥ 1`) is compact and convex
and contains a ball `B̄(x₀, r)` (`r > 0`), then for every `t > 0`,
`λ({x ∈ Ω : dist(x, Ωᶜ) ≤ t}) ≤ (2 d t/r) λ(Ω)` (`λ` Lebesgue measure). Proof: the homothety
of ratio `c = 1 − 2t/r` about `x₀` maps `Ω` into `{dist(·, Ωᶜ) ≥ 2t}`, and
`λ(cΩ) = c^d λ(Ω) ≥ (1 − 2dt/r) λ(Ω)` (Bernoulli). This verifies the strip hypothesis of
`l1BracketingNumber_boundedConvexClass_le` for Lebesgue measure. -/
theorem volume_boundaryStrip_le (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (hΩc : Convex ℝ Ω) {x₀ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hball : closedBall x₀ r ⊆ Ω) {t : ℝ} (ht : 0 < t) :
    volume {x | x ∈ Ω ∧ infDist x Ωᶜ ≤ t} ≤ ENNReal.ofReal (2 * d * t / r) * volume Ω := by
  have hΩne : Ωᶜ.Nonempty := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact nonempty_compl.2 hΩ.ne_univ
  have hstrip : {x | x ∈ Ω ∧ infDist x Ωᶜ ≤ t} ⊆ Ω := fun x hx => hx.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases h2t : r ≤ 2 * t
  · refine (measure_mono hstrip).trans ?_
    conv_lhs => rw [← one_mul (volume Ω)]
    refine mul_le_mul' (ENNReal.one_le_ofReal.2 ?_) le_rfl
    rw [le_div_iff₀ hr]
    nlinarith
  push Not at h2t
  set c := 1 - 2 * t / r
  set A := AffineMap.homothety x₀ c '' Ω
  have hAΩ : ∀ y ∈ Ω, closedBall (AffineMap.homothety x₀ c y) (2 * t) ⊆ Ω := fun y hy =>
    closedBall_homothety_subset hΩc hr (by positivity) h2t hball hy
  have hAsub : A ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact hAΩ y hy (mem_closedBall_self (by positivity))
  have hAc : IsCompact A :=
    hΩ.image (AffineMap.homothety x₀ c).continuous_of_finiteDimensional
  have hAm : MeasurableSet A := hAc.isClosed.measurableSet
  have hdisj : {x | x ∈ Ω ∧ infDist x Ωᶜ ≤ t} ⊆ Ω \ A := by
    rintro x ⟨hx, hxt⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, rfl⟩
    have : 2 * t ≤ infDist (AffineMap.homothety x₀ c y) Ωᶜ := by
      refine (le_infDist hΩne).2 fun w hw => ?_
      by_contra hlt
      push Not at hlt
      exact hw (hAΩ y hy (by rw [mem_closedBall, dist_comm]; exact hlt.le))
    linarith
  have hvolA : volume A = ENNReal.ofReal (c ^ d) * volume Ω := by
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin, abs_of_nonneg]
    have : 0 ≤ c := by
      simp only [c, sub_nonneg]
      exact (div_le_one hr).2 (by linarith)
    positivity
  have hAfin : volume A ≠ ⊤ := hAc.measure_lt_top.ne
  have hsplit := measure_sdiff_add_inter (μ := volume) Ω hAm
  rw [inter_eq_right.2 hAsub] at hsplit
  have hbern : 1 ≤ 2 * d * t / r + c ^ d := by
    have := one_add_mul_le_pow (a := -(2 * t / r)) (by
      have : 2 * t / r ≤ 1 := (div_le_one hr).2 h2t.le
      linarith) d
    have e : 2 * d * t / r = d * (2 * t / r) := by ring
    simp only [c, sub_eq_add_neg] at this ⊢
    rw [e]
    linarith
  refine (measure_mono hdisj).trans ((ENNReal.add_le_add_iff_right hAfin).1 ?_)
  rw [hsplit, hvolA, ← add_mul, ← ENNReal.ofReal_add (by positivity)
    (pow_nonneg (by simp only [c, sub_nonneg]; exact (div_le_one hr).2 (by linarith)) _)]
  conv_lhs => rw [← one_mul (volume Ω)]
  exact mul_le_mul' (ENNReal.one_le_ofReal.2 hbern) le_rfl

/-- For compact `Ω`, Lebesgue measure pulled back to the subtype `Ω` is finite. -/
theorem isFiniteMeasure_volume_comap_subtype {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) :
    IsFiniteMeasure (volume.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin d))) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe hΩ.isClosed.measurableSet).comap_apply, image_univ,
    Subtype.range_coe]
  exact hΩ.measure_lt_top

/-- **`L_1(λ)` bracketing entropy of bounded convex functions on a convex body, without a
Lipschitz bound.** Let `Ω ⊆ B(0, R) ⊆ ℝ^d` (`d ≥ 1`) be compact and convex with
`B̄(x₀, r) ⊆ Ω` (`r > 0`), `λ` Lebesgue measure on `Ω`, `V = λ(Ω)` and `M = 2dV/r`. For every
`Γ ≥ 0`, `Δ > 0`, `K ≥ 1`, `θ > 0` and `η > 2(θ(V + KMΔ) + ΓMΔ/2^K)`,
`log N_[](η, C^Γ(Ω), L_1(λ)) ≤ K · bronsteinBound d (max(2(1 + 4Γ/Δ)(R + Γ)/θ, 1))`.
With `K ≍ log(1/η)` and `θ ≍ η/log(1/η)` this is
`log N_[](η, C^Γ(Ω), L_1(λ)) ≲ η^{−d/2} (log(1/η))^{2 + d/2}` (by that parameter choice; not a
separate theorem), the exponent `d/2` quoted by Kur, Gao, Guntuboyina and Sen (2024), p. 2806,
for `p = 1`, up to logarithmic factors (see `l1BracketingNumber_boundedConvexClass_le` for the
deviations). -/
theorem l1BracketingNumber_boundedConvexClass_volume_le (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩc : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r R Γ Δ : ℝ} (hr : 0 < r) (hball : closedBall x₀ r ⊆ Ω)
    (hΩR : Ω ⊆ closedBall 0 R) (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hΔ : 0 < Δ) {K : ℕ} (hK : 0 < K)
    {θ : ℝ} (hθ : 0 < θ) {η : ℝ}
    (hη : 2 * (θ * ((volume Ω).toReal + K * (2 * d * (volume Ω).toReal / r) * Δ) +
      Γ * (2 * d * (volume Ω).toReal / r) * Δ / 2 ^ K) < η) :
    ∃ N : ℕ, Real.log N ≤ K * bronsteinBound d (max (2 * (1 + 4 * Γ / Δ) * (R + Γ) / θ) 1) ∧
      @lpBracketingNumber Ω _ (volume.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin d))) 1
        (ENNReal.ofReal η) ((fun f (y : Ω) => f y) '' boundedConvexClass Ω Γ) ≤ N := by
  have := isFiniteMeasure_volume_comap_subtype hΩ
  have hemb := MeasurableEmbedding.subtype_coe hΩ.isClosed.measurableSet
  have hfin : volume Ω ≠ ⊤ := hΩ.measure_lt_top.ne
  set V := (volume Ω).toReal
  refine l1BracketingNumber_boundedConvexClass_le hΩ hΩR hR hΓ hΔ hK hθ
    (V := V) (M := 2 * d * V / r) ENNReal.toReal_nonneg (by positivity) ?_ ?_ hη
  · rw [hemb.comap_apply, image_univ, Subtype.range_coe, ENNReal.ofReal_toReal hfin]
  · intro t ht
    rw [hemb.comap_apply]
    have e : Subtype.val '' {y : Ω | infDist (y : EuclideanSpace ℝ (Fin d)) Ωᶜ ≤ t} =
        {x | x ∈ Ω ∧ infDist x Ωᶜ ≤ t} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, h⟩
    rw [e]
    refine (volume_boundaryStrip_le hd hΩ hΩc hr hball ht).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end Lebesgue

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `l1BracketingNumber_boundedConvexClass_volume_le`** (and hence of
`l1BracketingNumber_boundedConvexClass_le`, which it applies): on the closed unit disc with
Lebesgue measure, the class of convex functions bounded by `1`, with no Lipschitz bound, has a
finite `L_1` bracketing number at every size `η > 0` (`Γ = Δ = 1`, `M = 4V`, `2^K > 32V/η`,
`θ = η/(4(V + KM) + 1)`). -/
example (η : ℝ) (hη : 0 < η) :
    @lpBracketingNumber (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) _
      (volume.comap (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        EuclideanSpace ℝ (Fin 2))) 1 (ENNReal.ofReal η)
      ((fun f (y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) => f y) ''
        boundedConvexClass (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1) < ⊤ := by
  set V := (volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (32 * V / η) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨K, hK0, hK2⟩ : ∃ K : ℕ, 0 < K ∧ 32 * V / η < 2 ^ K :=
    ⟨n + 1, Nat.succ_pos n, hn.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n))⟩
  set A := V + (K : ℝ) * (2 * ((2 : ℕ) : ℝ) * V / 1) * 1
  have hA : 0 ≤ A := by positivity
  set θ := η / (4 * A + 1)
  have hθ : 0 < θ := by positivity
  have h1 : θ * A ≤ η / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : 1 * (2 * ((2 : ℕ) : ℝ) * V / 1) * 1 / 2 ^ K < η / 8 := by
    have e : 1 * (2 * ((2 : ℕ) : ℝ) * V / 1) * 1 / 2 ^ K = 4 * V / 2 ^ K := by
      push_cast; ring
    rw [e, div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hη] at hK2
    linarith
  obtain ⟨N, -, hN⟩ := l1BracketingNumber_boundedConvexClass_volume_le (d := 2) two_pos
    (isCompact_closedBall _ _) (convex_closedBall _ _) one_pos subset_rfl subset_rfl
    zero_le_one zero_le_one one_pos hK0 hθ (η := η) (by
      change 2 * (θ * A + 1 * (2 * ((2 : ℕ) : ℝ) * V / 1) * 1 / 2 ^ K) < η
      linarith)
  exact hN.trans_lt (ENat.natCast_lt_top N)

/-- **Non-vacuity of `lpBracketingNumber_boundedConvexClass_le_dyadic` for `p = 2`**: on the
closed unit disc with the point mass `Q` at the centre, `Δ = 1/2` and `K = 1`, the boundary strip
`{dist(·, Ωᶜ) ≤ 1/4}` has `Q`-mass `0`, so with `ε₀ = η/4` the class of convex functions bounded
by `1` has a finite `L_2(Q)` bracketing number at every size `η > 0`. -/
example (η : ℝ) (hη : 0 < η) :
    lpBracketingNumber (Measure.dirac (⟨0, mem_closedBall_self zero_le_one⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) 2 (ENNReal.ofReal η)
      ((fun f (y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) => f y) ''
        boundedConvexClass (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1) < ⊤ := by
  set Ω := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  set c : Ω := ⟨0, mem_closedBall_self zero_le_one⟩
  have hne : Ωᶜ.Nonempty := by
    have : Nonempty (Fin 2) := ⟨0⟩
    exact nonempty_compl.2 (isCompact_closedBall _ _).ne_univ
  have hc : 1 ≤ infDist (c : EuclideanSpace ℝ (Fin 2)) Ωᶜ := by
    refine (le_infDist hne).2 fun w hw => ?_
    have hw' : 1 < dist w 0 := by simpa [Ω] using hw
    show 1 ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) w
    rw [dist_comm]
    exact hw'.le
  have hmeas : MeasurableSet
      {y : Ω | infDist (y : EuclideanSpace ℝ (Fin 2)) Ωᶜ ≤ 1 / 2 / 2 ^ 1} :=
    measurableSet_le ((continuous_infDist_pt _).comp continuous_subtypeVal).measurable
      measurable_const
  have hstrip : Measure.dirac c
      {y : Ω | infDist (y : EuclideanSpace ℝ (Fin 2)) Ωᶜ ≤ 1 / 2 / 2 ^ 1} = 0 := by
    rw [Measure.dirac_apply' _ hmeas]
    refine indicator_of_notMem (fun h => ?_) _
    have h' : infDist (c : EuclideanSpace ℝ (Fin 2)) Ωᶜ ≤ 1 / 2 / 2 ^ 1 := h
    norm_num at h'
    linarith
  obtain ⟨N, -, hN⟩ := lpBracketingNumber_boundedConvexClass_le_dyadic (d := 2)
    (isCompact_closedBall _ _) (R := 1) subset_rfl zero_le_one zero_le_one (Δ := 1 / 2)
    (by norm_num) (K := 1) one_pos (fun _ => η / 4) (fun _ => by positivity)
    (Q := Measure.dirac c) (p := 2) (by norm_num) (η := ENNReal.ofReal η) (by
      simp only [Finset.sum_range_one, ↓reduceIte]
      rw [hstrip, measure_univ, ENNReal.one_rpow, ENNReal.zero_rpow_of_pos (by norm_num),
        mul_one, mul_zero, add_zero, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith))
  exact hN.trans_lt (ENat.natCast_lt_top N)

end Examples

end EmpiricalProcess.ConvexRegression
