/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Measurable least squares selections over bounded convex classes

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The least squares estimator
over a class `𝓕` is any minimizer of `∑ᵢ (Yᵢ − f(Xᵢ))²` over `f ∈ 𝓕` (display (2), p. 2791),
and the random-design risk `E_f ℓ²_P(f̂ₙ, f)` (p. 2793) integrates the estimator over the
design, the responses and the point. The paper takes the existence of a measurable least squares
estimator for granted. This file constructs one over `C^B(Ω)` and over `C^B_L(Ω)` for a compact
convex `Ω`, as a map of (design, responses, point) jointly Borel measurable, which is a least
squares estimator for every design and every response (`IsLSESelection`). Hence the hypotheses
`IsLSESelection` of `ExistsBoundedLSELowerBound` and of the first conjunct of
`ExistsLipschitzLSELowerBound` can be met.

## Construction

1. *Off `Ω`.* A class determined by values on `Ω` leaves the values at design points outside
   `Ω` free; the estimator there is the mean of the responses at the design points equal to the
   point (`pointMean`, optimal by `sum_mul_sub_pointMean_sq_le`).
2. *On `Ω`: an extension operator.* For a parameter `θ ∈ ℝⁿ`, `maskedEnvelope` is
   `max(−B, sup_{ℓ ∈ G} min(B, ℓ(z) + c_ℓ))`, the supremum of the affine functions with slope
   in `G` that are at most `B` on `Ω` and at most `θⱼ` at the design points in `Ω`, capped and
   floored. It is convex and bounded by `B` on `Ω` (and `L`-Lipschitz when `G` is the closed
   `L`-ball of the dual), `1`-Lipschitz in `θ`, and jointly measurable in (design, `θ`, point)
   as a lower semicontinuous supremum (`measurable_maskedEnvelope`).
3. *Interpolation*, `exists_affine_lt_of_convexOn`: for a convex `f ≤ B` on a compact convex
   `Ω` and a design point `xᵢ ∈ Ω`, possibly on the boundary where `f` need not have a
   subgradient, a Hahn–Banach separation in `E × ℝ` of `(xᵢ, f(xᵢ) − ε)` from the closed convex
   set `conv(Ω × {B} ∪ {(xⱼ, f(xⱼ))}) + K` gives the affine functions that make the envelope
   reproduce `f` at the design points in `Ω` (`isFitExtension_boundedConvexClass`, with
   `K = {0} × [0, ∞)`; `isFitExtension_boundedLipschitzConvexClass`, with the Lipschitz cone
   `K = {(v, t) : L‖v‖ ≤ t}` and the slope bound `opNorm_le_of_affine_lt`).
4. *Selection*, `IsFitExtension.exists_isLSESelection`: for any convex class `F` with such an
   extension operator `U` (`IsFitExtension`), the criterion over the design points in `Ω` has a
   minimizing parameter `θ̂` fixed by refitting (`IsFitExtension.exists_min`, by compactness of
   a box), and the fitted values are unique by the projection inequality
   (`IsFitExtension.insideCrit_add_le`, which uses the convexity of `F`). Uniqueness makes
   `θ̂` measurable without a measurable selection theorem: the event `θ̂ᵢ ≤ q` is a countable
   combination of events about rational parameters (`IsFitExtension.measurable_param`). The
   estimator is `U(x, θ̂(x, Y))` on `Ω` and `pointMean` off `Ω`.

## Main results

* `exists_isLSESelection_boundedConvexClass`, `exists_isLSESelection_boundedLipschitzConvexClass`:
  measurable least squares selections over `C^B(Ω)` (`B ≥ 0`) and `C^B_L(Ω)` (`B, L ≥ 0`), for
  a compact convex `Ω` in any second countable real normed space with its Borel σ-algebra.
* `exists_isLSESelection_of_isNormalizedBody`: the same for a normalized body `Ω ⊆ ℝᵈ`
  (display (3), p. 2792), the setting of Theorem 3.1 (p. 2800).
* `ExistsBoundedLSELowerBound.exists_selection`: under `ExistsBoundedLSELowerBound`, some measurable
  least squares selection attains the lower bound (20).
* The general tools `IsFitExtension.exists_isLSESelection` and `exists_affine_lt_of_convexOn`.

## Scope and deviations

* The selection is the library's own construction; the paper does not discuss measurability.
  Every design is allowed, including designs with repeated points and points outside `Ω` (the
  random-design risks integrate over all designs, though under the uniform law on `Ω` the
  design lies in `Ω` almost surely).
* `Ω` must be compact (for `C^B(Ω)` the cap `B` on `Ω` enters through `sup_Ω ℓ`). The paper's
  normalized bodies are compact (`IsNormalizedBody.isCompact`).
* The class `C_L(Ω)` (second conjunct of `ExistsLipschitzLSELowerBound`) and the unrestricted class
  `C(Ω)` are not treated by the envelope directly (it is capped by `B`, and for `C(Ω)` the
  supremum of affine minorants is infinite off the convex hull of the design). They are
  reduced to the bounded classes with a data-dependent integer cap (`C_L(Ω)`,
  `ConvexRegression/LipschitzSelection.lean`) and with the least criterion-minimizing index `N`
  over `C^N_N(Ω)` (`C(Ω)`, `ConvexRegression/ConvexSelection.lean`).
* The fixed-design statements of the library (Theorems 3.3–3.5) need no measurability of the
  selection, since their risks involve only the fitted vector.
-/

namespace EmpiricalProcess.ConvexRegression

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Pointwise

/-! ### Affine minorants through the epigraph -/

section Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex join of two compact sets is compact. -/
theorem isCompact_convexJoin {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  have : convexJoin ℝ s t = (fun q : E × E × ℝ => (1 - q.2.2) • q.1 + q.2.2 • q.2.1) ''
      (s ×ˢ t ×ˢ Icc 0 1) := by
    ext z
    simp only [mem_convexJoin, segment_eq_image, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, θ, hθ, rfl⟩
      exact ⟨a, b, θ, ⟨ha, hb, hθ⟩, rfl⟩
    · rintro ⟨a, b, θ, ⟨ha, hb, hθ⟩, rfl⟩
      exact ⟨a, ha, b, hb, θ, hθ, rfl⟩
  rw [this]
  exact (hs.prod (ht.prod isCompact_Icc)).image (by fun_prop)

/-- **An affine function below a bounded convex function on a finite design, nearly touching
at one design point.** Let `Ω` be compact, `f` convex on `Ω` with `f ≤ B` on `Ω`, and
`x_j ∈ Ω` for `j ∈ S`. Let `K ⊆ E × ℝ` be closed and convex with `0 ∈ K` and
`f(w + v) ≤ f(w) + t` whenever `w, w + v ∈ Ω` and `(v, t) ∈ K`. Then for `i ∈ S` and `ε > 0`
there is an affine `a = c + ℓ` with `a < B` on `Ω`, `a(x_j) < f(x_j)` for `j ∈ S`,
`a(x_i + v) < f(x_i) + t` for `(v, t) ∈ K`, and `a(x_i) > f(x_i) − ε`. The point `x_i` may lie
on the boundary of `Ω`, where `f` need not have a subgradient: the proof separates
`(x_i, f(x_i) − ε)` from the closed convex set `conv(Ω × {B} ∪ {(x_j, f(x_j))}) + K`, which lies
in the epigraph of `f` over `Ω` shifted by `K`. -/
theorem exists_affine_lt_of_convexOn {Ω : Set E} (hΩ : IsCompact Ω) {f : E → ℝ}
    (hf : ConvexOn ℝ Ω f) {B : ℝ} (hfB : ∀ w ∈ Ω, f w ≤ B) {n : ℕ} {x : Fin n → E}
    {S : Finset (Fin n)} (hS : ∀ j ∈ S, x j ∈ Ω) {i : Fin n} (hi : i ∈ S) {ε : ℝ}
    {K : Set (E × ℝ)} (hKc : Convex ℝ K) (hKcl : IsClosed K) (hK0 : (0 : E × ℝ) ∈ K)
    (hK : ∀ w ∈ Ω, ∀ p ∈ K, w + p.1 ∈ Ω → f (w + p.1) ≤ f w + p.2) (hε : 0 < ε) :
    ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), f (x i) - ε < c + ℓ (x i) ∧ (∀ w ∈ Ω, c + ℓ w < B) ∧
      (∀ j ∈ S, c + ℓ (x j) < f (x j)) ∧ ∀ p ∈ K, c + ℓ (x i + p.1) < f (x i) + p.2 := by
  set P : Set (E × ℝ) := (fun j => (x j, f (x j))) '' (S : Set (Fin n)) with hP
  set A : Set (E × ℝ) := Ω ×ˢ {B} with hA
  set J := convexJoin ℝ A (convexHull ℝ P) with hJ
  set T := J + K with hT
  set epi : Set (E × ℝ) := {p | p.1 ∈ Ω ∧ f p.1 ≤ p.2} with hepi_def
  have hepi : Convex ℝ epi := hf.convex_epigraph
  have hAe : A ⊆ epi := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    simp only [mem_singleton_iff] at hs
    exact ⟨hw, hs ▸ hfB w hw⟩
  have hPe : P ⊆ epi := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨hS j hj, le_rfl⟩
  have hJe : J ⊆ epi := by
    intro q hq
    obtain ⟨a, ha, b, hb, hq⟩ := mem_convexJoin.1 hq
    exact hepi.segment_subset (hAe ha) (convexHull_min hPe hepi hb) hq
  have hPfin : P.Finite := (S.finite_toSet).image _
  have hJc : IsCompact J :=
    isCompact_convexJoin (hΩ.prod isCompact_singleton) (hPfin.isCompact_convexHull ℝ)
  have hTcl : IsClosed T := hKcl.add_left_of_isCompact hJc
  have hTc : Convex ℝ T :=
    ((hf.1.prod (convex_singleton B)).convexJoin (convex_convexHull ℝ P)).add hKc
  have hJT : ∀ q ∈ J, q ∈ T := fun q hq => ⟨q, hq, 0, hK0, add_zero q⟩
  have hPJ : ∀ j ∈ S, (x j, f (x j)) ∈ J := fun j hj =>
    mem_convexJoin.2 ⟨(x i, B), ⟨hS i hi, rfl⟩, (x j, f (x j)),
      subset_convexHull ℝ P ⟨j, hj, rfl⟩, right_mem_segment ℝ _ _⟩
  have hAJ : ∀ w ∈ Ω, (w, B) ∈ J := fun w hw =>
    mem_convexJoin.2 ⟨(w, B), ⟨hw, rfl⟩, (x i, f (x i)),
      subset_convexHull ℝ P ⟨i, hi, rfl⟩, left_mem_segment ℝ _ _⟩
  have hnot : (x i, f (x i) - ε) ∉ T := by
    rintro ⟨q, hq, p, hp, hqp⟩
    have hqe := hJe hq
    have h1 : q.1 + p.1 = x i := congrArg Prod.fst hqp
    have h2 : q.2 + p.2 = f (x i) - ε := congrArg Prod.snd hqp
    have h3 := hK q.1 hqe.1 p hp (h1 ▸ hS i hi)
    rw [h1] at h3
    linarith [hqe.2]
  obtain ⟨φ, u, hφx, hφT⟩ := geometric_hahn_banach_point_closed hTc hTcl hnot
  set α : ℝ := φ ((0 : E), (1 : ℝ)) with hα_def
  set ℓ₀ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ) with hℓ₀
  have hdec : ∀ p : E × ℝ, φ p = ℓ₀ p.1 + p.2 * α := by
    intro p
    have hp : p = ContinuousLinearMap.inl ℝ E ℝ p.1 + p.2 • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, smul_eq_mul]
    rfl
  have hxiT : (x i, f (x i)) ∈ T := hJT _ (hPJ i hi)
  have hαpos : 0 < α := by
    have h1 := hφT _ hxiT
    rw [hdec] at h1 hφx
    simp only at h1 hφx
    nlinarith
  have hsm : ∀ y, u / α + (-(α⁻¹) • ℓ₀) y = (u - ℓ₀ y) / α := fun y => by
    show u / α + -(α⁻¹) * ℓ₀ y = (u - ℓ₀ y) / α
    ring
  have key : ∀ p ∈ T, u / α + (-(α⁻¹) • ℓ₀) p.1 < p.2 := by
    intro p hp
    have h := hφT p hp
    rw [hdec] at h
    rw [hsm, div_lt_iff₀ hαpos]
    linarith
  refine ⟨-(α⁻¹) • ℓ₀, u / α, ?_, ?_, ?_, ?_⟩
  · rw [hdec] at hφx
    simp only at hφx
    rw [hsm, lt_div_iff₀ hαpos]
    linarith
  · exact fun w hw => key _ (hJT _ (hAJ w hw))
  · exact fun j hj => key _ (hJT _ (hPJ j hj))
  · intro p hp
    exact key ((x i, f (x i)) + p) ⟨_, hPJ i hi, p, hp, rfl⟩

/-- **A slope bound from an affine minorant of a Lipschitz cone.** If `c + ℓ(x₀ + v) <
s₀ + L ‖v‖` for every `v` and `s₀ − ε < c + ℓ(x₀)`, then `‖ℓ‖ ≤ L`. -/
theorem opNorm_le_of_affine_lt {ℓ : E →L[ℝ] ℝ} {c s₀ ε L : ℝ} {x₀ : E} (hL : 0 ≤ L)
    (h : ∀ v, c + ℓ (x₀ + v) < s₀ + L * ‖v‖) (h₀ : s₀ - ε < c + ℓ x₀) : ‖ℓ‖ ≤ L := by
  have hone : ∀ v, ℓ v ≤ L * ‖v‖ := by
    intro v
    by_contra hlt
    push Not at hlt
    set δ := ℓ v - L * ‖v‖ with hδ
    have hδpos : 0 < δ := by linarith
    have hεpos : 0 < ε := by
      have := h 0
      simp only [add_zero, norm_zero, mul_zero] at this
      linarith
    set t := ε / δ with ht
    have htpos : 0 < t := div_pos hεpos hδpos
    have h1 := h (t • v)
    rw [map_add, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg htpos.le] at h1
    have h2 : t * δ = ε := div_mul_cancel₀ ε hδpos.ne'
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound ℓ hL fun v => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have := hone (-v)
    rw [map_neg, norm_neg] at this
    linarith
  · exact hone v

end Separation

/-! ### The capped upper envelope of affine minorants -/

section Envelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The largest intercept `c` for the slope `ℓ` such that `c + ℓ ≤ B` on `Ω` and
`c + ℓ(x_j) ≤ θ_j` for the indices `j` with `b j = true`:
`min(B − sup_Ω ℓ, min_{b j} (θ_j − ℓ(x_j)))`. -/
noncomputable def envOffset (Ω : Set E) (B : ℝ) (b : Fin n → Bool) (x : Fin n → E)
    (θ : Fin n → ℝ) (ℓ : E →L[ℝ] ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun o : Option (Fin n) =>
    o.elim (B - sSup (ℓ '' Ω)) fun j => if b j then θ j - ℓ (x j) else B - sSup (ℓ '' Ω)

theorem envOffset_le_sub (Ω : Set E) (B : ℝ) (b : Fin n → Bool) (x : Fin n → E)
    (θ : Fin n → ℝ) (ℓ : E →L[ℝ] ℝ) : envOffset Ω B b x θ ℓ ≤ B - sSup (ℓ '' Ω) :=
  Finset.inf'_le _ (Finset.mem_univ none)

theorem envOffset_le_of_mask (Ω : Set E) (B : ℝ) {b : Fin n → Bool} (x : Fin n → E)
    (θ : Fin n → ℝ) (ℓ : E →L[ℝ] ℝ) {j : Fin n} (hj : b j = true) :
    envOffset Ω B b x θ ℓ ≤ θ j - ℓ (x j) := by
  refine (Finset.inf'_le _ (Finset.mem_univ (some j))).trans_eq ?_
  show (if b j then θ j - ℓ (x j) else B - sSup (ℓ '' Ω)) = θ j - ℓ (x j)
  simp only [hj, ↓reduceIte]

theorem le_envOffset {Ω : Set E} {B : ℝ} {b : Fin n → Bool} {x : Fin n → E} {θ : Fin n → ℝ}
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (h0 : c ≤ B - sSup (ℓ '' Ω))
    (h : ∀ j, b j = true → c ≤ θ j - ℓ (x j)) : c ≤ envOffset Ω B b x θ ℓ := by
  refine Finset.le_inf' _ _ fun o _ => ?_
  cases o with
  | none => exact h0
  | some j =>
    show c ≤ if b j then θ j - ℓ (x j) else B - sSup (ℓ '' Ω)
    split_ifs with hj
    · exact h j hj
    · exact h0

theorem envOffset_congr {Ω : Set E} {B : ℝ} {b : Fin n → Bool} {x : Fin n → E}
    {θ θ' : Fin n → ℝ} (h : ∀ j, b j = true → θ j = θ' j) :
    envOffset Ω B b x θ = envOffset Ω B b x θ' := by
  funext ℓ
  unfold envOffset
  congr 1
  funext o
  cases o with
  | none => rfl
  | some j =>
    show (if b j then θ j - ℓ (x j) else B - sSup (ℓ '' Ω)) =
      if b j then θ' j - ℓ (x j) else B - sSup (ℓ '' Ω)
    split_ifs with hj
    · rw [h j hj]
    · rfl

theorem envOffset_le_add_dist (Ω : Set E) (B : ℝ) (b : Fin n → Bool) (x : Fin n → E)
    (θ θ' : Fin n → ℝ) (ℓ : E →L[ℝ] ℝ) :
    envOffset Ω B b x θ ℓ ≤ envOffset Ω B b x θ' ℓ + dist θ θ' := by
  have hd : 0 ≤ dist θ θ' := dist_nonneg
  have : envOffset Ω B b x θ ℓ - dist θ θ' ≤ envOffset Ω B b x θ' ℓ := by
    refine le_envOffset ?_ fun j hj => ?_
    · linarith [envOffset_le_sub Ω B b x θ ℓ]
    · have h1 := envOffset_le_of_mask Ω B x θ ℓ hj
      have h2 : θ j - θ' j ≤ dist θ θ' :=
        (le_abs_self _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist θ θ' j)
      linarith
  linarith

theorem continuous_envOffset (Ω : Set E) (B : ℝ) (b : Fin n → Bool) (ℓ : E →L[ℝ] ℝ) :
    Continuous fun q : (Fin n → E) × (Fin n → ℝ) => envOffset Ω B b q.1 q.2 ℓ := by
  unfold envOffset
  refine Continuous.finset_inf'_apply (f := fun (o : Option (Fin n))
    (q : (Fin n → E) × (Fin n → ℝ)) => o.elim (B - sSup (ℓ '' Ω)) fun j =>
      if b j then q.2 j - ℓ (q.1 j) else B - sSup (ℓ '' Ω)) _ fun o _ => ?_
  cases o with
  | none => exact continuous_const
  | some j =>
    show Continuous fun q : (Fin n → E) × (Fin n → ℝ) =>
      if b j then q.2 j - ℓ (q.1 j) else B - sSup (ℓ '' Ω)
    split_ifs
    · exact ((continuous_apply j).comp continuous_snd).sub
        (ℓ.continuous.comp ((continuous_apply j).comp continuous_fst))
    · exact continuous_const

/-- **The capped upper envelope** `max(−B, sup_{ℓ ∈ G} min(B, ℓ(z) + c_ℓ))`, where `c_ℓ` is
`envOffset`: the supremum of the affine functions with slope in `G`, at most `B` on `Ω` and at
most `θ_j` at the masked design points, capped at `B` and floored at `−B`. -/
noncomputable def maskedEnvelope (Ω : Set E) (B : ℝ) (G : Set (E →L[ℝ] ℝ)) (b : Fin n → Bool)
    (x : Fin n → E) (θ : Fin n → ℝ) (z : E) : ℝ :=
  max (-B) (⨆ ℓ : G, min B ((ℓ : E →L[ℝ] ℝ) z + envOffset Ω B b x θ ℓ))

variable {Ω : Set E} {B : ℝ} {G : Set (E →L[ℝ] ℝ)}

theorem bddAbove_envTerm (b : Fin n → Bool) (x : Fin n → E) (θ : Fin n → ℝ) (z : E) :
    BddAbove (range fun ℓ : G => min B ((ℓ : E →L[ℝ] ℝ) z + envOffset Ω B b x θ ℓ)) :=
  ⟨B, by rintro _ ⟨ℓ, rfl⟩; exact min_le_left _ _⟩

theorem le_maskedEnvelope {b : Fin n → Bool} {x : Fin n → E} {θ : Fin n → ℝ} {z : E}
    {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ∈ G) {v : ℝ} (hv : v ≤ min B (ℓ z + envOffset Ω B b x θ ℓ)) :
    v ≤ maskedEnvelope Ω B G b x θ z :=
  hv.trans ((le_ciSup (bddAbove_envTerm b x θ z) (⟨ℓ, hℓ⟩ : G)).trans (le_max_right _ _))

theorem neg_le_maskedEnvelope (b : Fin n → Bool) (x : Fin n → E) (θ : Fin n → ℝ) (z : E) :
    -B ≤ maskedEnvelope Ω B G b x θ z :=
  le_max_left _ _

theorem maskedEnvelope_le (hB : 0 ≤ B) (hG : G.Nonempty) (b : Fin n → Bool) (x : Fin n → E)
    (θ : Fin n → ℝ) (z : E) : maskedEnvelope Ω B G b x θ z ≤ B := by
  have := hG.to_subtype
  exact max_le (by linarith) (ciSup_le fun ℓ => min_le_left _ _)

theorem maskedEnvelope_le_of_mask (hG : G.Nonempty) {b : Fin n → Bool} (x : Fin n → E)
    {θ : Fin n → ℝ} {j : Fin n} (hj : b j = true) (hθ : -B ≤ θ j) :
    maskedEnvelope Ω B G b x θ (x j) ≤ θ j := by
  have := hG.to_subtype
  refine max_le hθ (ciSup_le fun ℓ => (min_le_right _ _).trans ?_)
  linarith [envOffset_le_of_mask Ω B x θ (ℓ : E →L[ℝ] ℝ) hj]

theorem envTerm_le_of_mem (hΩ : IsCompact Ω) (b : Fin n → Bool) (x : Fin n → E)
    (θ : Fin n → ℝ) (ℓ : E →L[ℝ] ℝ) {z : E} (hz : z ∈ Ω) :
    ℓ z + envOffset Ω B b x θ ℓ ≤ B := by
  have h1 : ℓ z ≤ sSup (ℓ '' Ω) :=
    le_csSup (hΩ.image ℓ.continuous).bddAbove (mem_image_of_mem ℓ hz)
  linarith [envOffset_le_sub Ω B b x θ ℓ]

theorem convexOn_maskedEnvelope (hΩc : Convex ℝ Ω) (hΩ : IsCompact Ω) (hG : G.Nonempty)
    (b : Fin n → Bool) (x : Fin n → E) (θ : Fin n → ℝ) :
    ConvexOn ℝ Ω (maskedEnvelope Ω B G b x θ) := by
  have := hG.to_subtype
  refine ⟨hΩc, fun y hy z hz a c ha hc hac => ?_⟩
  simp only [smul_eq_mul]
  have hUy := neg_le_maskedEnvelope (Ω := Ω) (B := B) (G := G) b x θ y
  have hUz := neg_le_maskedEnvelope (Ω := Ω) (B := B) (G := G) b x θ z
  refine max_le ?_ (ciSup_le fun ℓ => ?_)
  · have h1 := mul_le_mul_of_nonneg_left hUy ha
    have h2 := mul_le_mul_of_nonneg_left hUz hc
    have h3 : a * (-B) + c * (-B) = -B := by linear_combination (-B) * hac
    linarith
  · set off := envOffset Ω B b x θ (ℓ : E →L[ℝ] ℝ)
    have hy' : (ℓ : E →L[ℝ] ℝ) y + off ≤ maskedEnvelope Ω B G b x θ y :=
      le_maskedEnvelope ℓ.2 (le_min (envTerm_le_of_mem hΩ b x θ _ hy) le_rfl)
    have hz' : (ℓ : E →L[ℝ] ℝ) z + off ≤ maskedEnvelope Ω B G b x θ z :=
      le_maskedEnvelope ℓ.2 (le_min (envTerm_le_of_mem hΩ b x θ _ hz) le_rfl)
    calc min B ((ℓ : E →L[ℝ] ℝ) (a • y + c • z) + off)
        ≤ (ℓ : E →L[ℝ] ℝ) (a • y + c • z) + off := min_le_right _ _
      _ = a * ((ℓ : E →L[ℝ] ℝ) y + off) + c * ((ℓ : E →L[ℝ] ℝ) z + off) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          linear_combination (-off) * hac
      _ ≤ a * maskedEnvelope Ω B G b x θ y + c * maskedEnvelope Ω B G b x θ z := by
          gcongr

theorem maskedEnvelope_le_add_mul_dist {L : ℝ} (hL : 0 ≤ L) (hG : G.Nonempty)
    (hGL : ∀ ℓ ∈ G, ‖ℓ‖ ≤ L) (b : Fin n → Bool) (x : Fin n → E) (θ : Fin n → ℝ) (y z : E) :
    maskedEnvelope Ω B G b x θ y ≤ maskedEnvelope Ω B G b x θ z + L * dist y z := by
  have := hG.to_subtype
  have hd : 0 ≤ L * dist y z := by positivity
  refine max_le ((neg_le_maskedEnvelope b x θ z).trans (le_add_of_nonneg_right hd))
    (ciSup_le fun ℓ => ?_)
  set off := envOffset Ω B b x θ (ℓ : E →L[ℝ] ℝ)
  have h1 : (ℓ : E →L[ℝ] ℝ) y ≤ (ℓ : E →L[ℝ] ℝ) z + L * dist y z := by
    have h2 := (ℓ : E →L[ℝ] ℝ).le_opNorm (y - z)
    rw [map_sub] at h2
    have h3 : (ℓ : E →L[ℝ] ℝ) y - (ℓ : E →L[ℝ] ℝ) z ≤
        ‖(ℓ : E →L[ℝ] ℝ) y - (ℓ : E →L[ℝ] ℝ) z‖ := Real.le_norm_self _
    have h4 := hGL ℓ ℓ.2
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (y - z)]
  have h5 : min B ((ℓ : E →L[ℝ] ℝ) y + off) ≤
      min B ((ℓ : E →L[ℝ] ℝ) z + off) + L * dist y z := by
    rcases le_total B ((ℓ : E →L[ℝ] ℝ) z + off) with h | h
    · rw [min_eq_left h]; linarith [min_le_left B ((ℓ : E →L[ℝ] ℝ) y + off)]
    · rw [min_eq_right h]; linarith [min_le_right B ((ℓ : E →L[ℝ] ℝ) y + off)]
  exact h5.trans (add_le_add_left (le_maskedEnvelope ℓ.2 le_rfl) _)

theorem maskedEnvelope_le_add_dist (hG : G.Nonempty) (b : Fin n → Bool) (x : Fin n → E)
    (θ θ' : Fin n → ℝ) (z : E) :
    maskedEnvelope Ω B G b x θ z ≤ maskedEnvelope Ω B G b x θ' z + dist θ θ' := by
  have := hG.to_subtype
  have hd : 0 ≤ dist θ θ' := dist_nonneg
  refine max_le ((neg_le_maskedEnvelope b x θ' z).trans (le_add_of_nonneg_right hd))
    (ciSup_le fun ℓ => ?_)
  have h1 := envOffset_le_add_dist Ω B b x θ θ' (ℓ : E →L[ℝ] ℝ)
  set o := envOffset Ω B b x θ (ℓ : E →L[ℝ] ℝ)
  set o' := envOffset Ω B b x θ' (ℓ : E →L[ℝ] ℝ)
  have h5 : min B ((ℓ : E →L[ℝ] ℝ) z + o) ≤ min B ((ℓ : E →L[ℝ] ℝ) z + o') + dist θ θ' := by
    rcases le_total B ((ℓ : E →L[ℝ] ℝ) z + o') with h | h
    · rw [min_eq_left h]; linarith [min_le_left B ((ℓ : E →L[ℝ] ℝ) z + o)]
    · rw [min_eq_right h]; linarith [min_le_right B ((ℓ : E →L[ℝ] ℝ) z + o)]
  exact h5.trans (add_le_add_left (le_maskedEnvelope ℓ.2 le_rfl) _)

theorem continuous_maskedEnvelope_param (hG : G.Nonempty) (b : Fin n → Bool) (x : Fin n → E)
    (z : E) : Continuous fun θ => maskedEnvelope Ω B G b x θ z :=
  (LipschitzWith.of_le_add fun θ θ' => maskedEnvelope_le_add_dist hG b x θ θ' z).continuous

theorem measurable_maskedEnvelope [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hG : G.Nonempty) (b : Fin n → Bool) :
    Measurable fun p : (Fin n → E) × (Fin n → ℝ) × E =>
      maskedEnvelope Ω B G b p.1 p.2.1 p.2.2 := by
  have := hG.to_subtype
  have hlsc : LowerSemicontinuous fun p : (Fin n → E) × (Fin n → ℝ) × E =>
      ⨆ ℓ : G, min B ((ℓ : E →L[ℝ] ℝ) p.2.2 + envOffset Ω B b p.1 p.2.1 ℓ) :=
    lowerSemicontinuous_ciSup (fun p => bddAbove_envTerm b p.1 p.2.1 p.2.2) fun ℓ =>
      (continuous_const.min (((ℓ : E →L[ℝ] ℝ).continuous.comp
        (continuous_snd.comp continuous_snd)).add ((continuous_envOffset Ω B b ℓ).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))).lowerSemicontinuous
  exact measurable_const.max hlsc.measurable

/-- **Interpolation by the envelope**: if for every `ε > 0` some affine `c + ℓ` with `ℓ ∈ G`
lies below `B` on `Ω` and below `θ` at the masked design points, and above `θ_i − ε` at
`x_i`, then the envelope takes the value `θ_i` at `x_i`. -/
theorem maskedEnvelope_eq_of_affine (hG : G.Nonempty) {b : Fin n → Bool} {x : Fin n → E}
    {θ : Fin n → ℝ} {i : Fin n} (hi : b i = true) (hΩi : x i ∈ Ω) (hθl : -B ≤ θ i)
    (hθu : θ i ≤ B)
    (h : ∀ ε > 0, ∃ ℓ ∈ G, ∃ c : ℝ, θ i - ε < c + ℓ (x i) ∧ (∀ w ∈ Ω, c + ℓ w < B) ∧
      ∀ j, b j = true → c + ℓ (x j) ≤ θ j) :
    maskedEnvelope Ω B G b x θ (x i) = θ i := by
  refine le_antisymm (maskedEnvelope_le_of_mask hG x hi hθl)
    (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨ℓ, hℓ, c, h1, h2, h3⟩ := h ε hε
  have hc0 : c ≤ B - sSup (ℓ '' Ω) := by
    have : sSup (ℓ '' Ω) ≤ B - c :=
      csSup_le (⟨ℓ (x i), mem_image_of_mem ℓ hΩi⟩) (by
        rintro _ ⟨w, hw, rfl⟩
        linarith [h2 w hw])
    linarith
  have hc : c ≤ envOffset Ω B b x θ ℓ :=
    le_envOffset hc0 fun j hj => by linarith [h3 j hj]
  have : θ i - ε < maskedEnvelope Ω B G b x θ (x i) := by
    refine lt_of_lt_of_le ?_ (le_maskedEnvelope hℓ le_rfl)
    exact lt_min (by linarith) (by linarith)
  linarith

end Envelope

/-! ### Off the domain: means of the responses at repeated design points -/

section PointMean

variable {𝒳 : Type*} {n : ℕ}

open Classical in
/-- The mean of the responses `Yⱼ` over the design points `xⱼ = z` (`0` if there are none). -/
noncomputable def pointMean (x : Fin n → 𝒳) (Y : Fin n → ℝ) (z : 𝒳) : ℝ :=
  (∑ j, if x j = z then Y j else 0) / ∑ j, if x j = z then (1 : ℝ) else 0

open Classical in
theorem sum_mul_pointMean (x : Fin n → 𝒳) (Y : Fin n → ℝ) (φ : 𝒳 → ℝ) :
    ∑ i, φ (x i) * pointMean x Y (x i) = ∑ i, φ (x i) * Y i := by
  set N : 𝒳 → ℝ := fun z => ∑ j, if x j = z then (1 : ℝ) else 0 with hN_def
  have hN : ∀ i, N (x i) ≠ 0 := by
    intro i
    have h1 : (if x i = x i then (1 : ℝ) else 0) ≤ N (x i) :=
      Finset.single_le_sum (f := fun j => if x j = x i then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    simp only [↓reduceIte] at h1
    linarith
  calc ∑ i, φ (x i) * pointMean x Y (x i)
      = ∑ i, ∑ j, (if x j = x i then φ (x i) * Y j / N (x i) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pointMean, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rfl
        · simp
    _ = ∑ j, ∑ i, (if x j = x i then φ (x i) * Y j / N (x i) else 0) := Finset.sum_comm
    _ = ∑ j, φ (x j) * Y j / N (x j) * N (x j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hN_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : x j = x i
        · simp only [h, ↓reduceIte, mul_one]
        · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
    _ = ∑ j, φ (x j) * Y j := Finset.sum_congr rfl fun j _ => div_mul_cancel₀ _ (hN j)

/-- **Means minimize sums of squares at repeated points**: for weights `ν ≥ 0` depending only
on the point, `∑ ν(xᵢ)(Yᵢ − m(xᵢ))² ≤ ∑ ν(xᵢ)(Yᵢ − c(xᵢ))²` for every `c`, where `m` is
`pointMean`. -/
theorem sum_mul_sub_pointMean_sq_le (x : Fin n → 𝒳) (Y : Fin n → ℝ) {ν : 𝒳 → ℝ}
    (hν : ∀ z, 0 ≤ ν z) (c : 𝒳 → ℝ) :
    ∑ i, ν (x i) * (Y i - pointMean x Y (x i)) ^ 2 ≤ ∑ i, ν (x i) * (Y i - c (x i)) ^ 2 := by
  set φ : 𝒳 → ℝ := fun z => ν z * (pointMean x Y z - c z) with hφ
  have hcross : ∑ i, φ (x i) * (Y i - pointMean x Y (x i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_pointMean, sub_self]
  have key : ∑ i, ν (x i) * (Y i - c (x i)) ^ 2 =
      ∑ i, ν (x i) * (Y i - pointMean x Y (x i)) ^ 2 +
        2 * ∑ i, φ (x i) * (Y i - pointMean x Y (x i)) +
        ∑ i, ν (x i) * (pointMean x Y (x i) - c (x i)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hφ]
    ring
  have hpos : 0 ≤ ∑ i, ν (x i) * (pointMean x Y (x i) - c (x i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hν _) (sq_nonneg _)
  rw [key, hcross]
  linarith

end PointMean

/-! ### A measurable selection from a continuous extension operator -/

section Selection

variable {E : Type*} {n : ℕ} {Ω : Set E}

open Classical in
/-- The least squares criterion restricted to the design points in `Ω`. -/
noncomputable def insideCrit (Ω : Set E) (x : Fin n → E) (Y : Fin n → ℝ) (g : E → ℝ) : ℝ :=
  ∑ i, (if x i ∈ Ω then (1 : ℝ) else 0) * (Y i - g (x i)) ^ 2

open Classical in
/-- The values of `g` at the design points in `Ω`, and `0` at the others. -/
noncomputable def insideFit (Ω : Set E) (x : Fin n → E) (g : E → ℝ) : Fin n → ℝ :=
  fun j => if x j ∈ Ω then g (x j) else 0

/-- The hypotheses on an extension operator `U`: `U x θ` is a member of `F` built from the
values `θⱼ` at the design points in `Ω`, depending continuously on `θ` and jointly measurably on
`(x, θ, z)`, which reproduces the values at the design points in `Ω` of any member of `F`. -/
structure IsFitExtension [MeasurableSpace E] (Ω : Set E) (F : Set (E → ℝ))
    (U : (Fin n → E) → (Fin n → ℝ) → E → ℝ) : Prop where
  measurable : Measurable fun p : (Fin n → E) × (Fin n → ℝ) × E => U p.1 p.2.1 p.2.2
  continuous : ∀ x z, Continuous fun θ => U x θ z
  mem : ∀ x θ, U x θ ∈ F
  congr : ∀ x θ θ', (∀ j, x j ∈ Ω → θ j = θ' j) → U x θ = U x θ'
  fit : ∀ f ∈ F, ∀ x i, x i ∈ Ω → U x (fun j => f (x j)) (x i) = f (x i)

variable [MeasurableSpace E] {F : Set (E → ℝ)} {U : (Fin n → E) → (Fin n → ℝ) → E → ℝ}

theorem IsFitExtension.apply_insideFit (hU : IsFitExtension Ω F U) {g : E → ℝ} (hg : g ∈ F)
    (x : Fin n → E) {i : Fin n} (hi : x i ∈ Ω) : U x (insideFit Ω x g) (x i) = g (x i) := by
  rw [hU.congr x (insideFit Ω x g) (fun j => g (x j)) (fun j hj => by simp [insideFit, hj])]
  exact hU.fit g hg x i hi

theorem IsFitExtension.insideCrit_insideFit (hU : IsFitExtension Ω F U) {g : E → ℝ}
    (hg : g ∈ F) (x : Fin n → E) (Y : Fin n → ℝ) :
    insideCrit Ω x Y (U x (insideFit Ω x g)) = insideCrit Ω x Y g := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x i ∈ Ω
  · rw [hU.apply_insideFit hg x hi]
  · simp [hi]

theorem IsFitExtension.continuous_insideCrit (hU : IsFitExtension Ω F U) (x : Fin n → E)
    (Y : Fin n → ℝ) : Continuous fun θ => insideCrit Ω x Y (U x θ) :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_const.sub (hU.continuous x (x i))).pow 2)

/-- A minimizer of the inside criterion over the parameters, fixed by refitting. -/
theorem IsFitExtension.exists_min (hU : IsFitExtension Ω F U) (x : Fin n → E)
    (Y : Fin n → ℝ) : ∃ θ : Fin n → ℝ, (∀ θ', insideCrit Ω x Y (U x θ) ≤
      insideCrit Ω x Y (U x θ')) ∧ insideFit Ω x (U x θ) = θ := by
  classical
  set Ψ := fun θ => insideCrit Ω x Y (U x θ) with hΨ
  have hΨc : Continuous Ψ := hU.continuous_insideCrit x Y
  have hΨfit : ∀ θ, Ψ (insideFit Ω x (U x θ)) = Ψ θ := fun θ =>
    hU.insideCrit_insideFit (hU.mem x θ) x Y
  set R := ‖Y‖ + √(Ψ 0) with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨θ₀, -, hmin⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR0⟩ hΨc.continuousOn
  have hglob : ∀ θ, Ψ θ₀ ≤ Ψ θ := by
    intro θ
    by_cases h : Ψ θ ≤ Ψ 0
    · have hv : insideFit Ω x (U x θ) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
        intro j
        by_cases hj : x j ∈ Ω
        · have hterm : (Y j - U x θ (x j)) ^ 2 ≤ Ψ θ := by
            show _ ≤ insideCrit Ω x Y (U x θ)
            unfold insideCrit
            refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg
              (by split_ifs <;> norm_num) (sq_nonneg _)) (Finset.mem_univ j))
            simp [hj]
          have h1 := Real.abs_le_sqrt (hterm.trans h)
          have h2 : |Y j| ≤ ‖Y‖ := by
            rw [← Real.norm_eq_abs]; exact norm_le_pi_norm Y j
          simp only [insideFit, hj, ↓reduceIte, Real.norm_eq_abs]
          calc |U x θ (x j)| = |Y j - (Y j - U x θ (x j))| := by ring_nf
            _ ≤ |Y j| + |Y j - U x θ (x j)| := abs_sub _ _
            _ ≤ R := by rw [hR]; linarith
        · simpa [insideFit, hj] using hR0
      have := hmin hv
      simp only [mem_ofPred_eq] at this
      rw [hΨfit] at this
      exact this
    · push Not at h
      have := hmin (Metric.mem_closedBall_self hR0)
      simp only [mem_ofPred_eq] at this
      linarith
  refine ⟨insideFit Ω x (U x θ₀), fun θ' => ?_, ?_⟩
  · show Ψ (insideFit Ω x (U x θ₀)) ≤ Ψ θ'
    rw [hΨfit]
    exact hglob θ'
  · funext j
    by_cases hj : x j ∈ Ω
    · simp only [insideFit, hj, ↓reduceIte]
      exact hU.apply_insideFit (hU.mem x θ₀) x hj
    · simp [insideFit, hj]

open Classical in
/-- **The projection inequality**: at a minimizer `θ̂` fixed by refitting, every `g ∈ F` has
`insideCrit(U θ̂) + ∑_{xᵢ ∈ Ω} (g(xᵢ) − θ̂ᵢ)² ≤ insideCrit(g)`. This is where the convexity of
`F` enters; it makes the fitted values of the restricted least squares problem unique. -/
theorem IsFitExtension.insideCrit_add_le (hU : IsFitExtension Ω F U) (hFc : Convex ℝ F)
    {x : Fin n → E} {Y : Fin n → ℝ} {θ : Fin n → ℝ}
    (hmin : ∀ θ', insideCrit Ω x Y (U x θ) ≤ insideCrit Ω x Y (U x θ'))
    (hfix : insideFit Ω x (U x θ) = θ) {g : E → ℝ} (hg : g ∈ F) :
    insideCrit Ω x Y (U x θ) +
        ∑ i, (if x i ∈ Ω then (1 : ℝ) else 0) * (g (x i) - θ i) ^ 2 ≤
      insideCrit Ω x Y g := by
  classical
  set ω : Fin n → ℝ := fun i => if x i ∈ Ω then (1 : ℝ) else 0 with hω
  have hUθ : ∀ i, x i ∈ Ω → U x θ (x i) = θ i := fun i hi => by
    conv_rhs => rw [← hfix]
    simp [insideFit, hi]
  set s := ∑ i, ω i * (Y i - θ i) ^ 2 with hs
  set a := ∑ i, ω i * ((Y i - θ i) * (g (x i) - θ i)) with ha
  set c := ∑ i, ω i * (g (x i) - θ i) ^ 2 with hc
  have hs' : insideCrit Ω x Y (U x θ) = s := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ Ω
    · rw [hUθ i hi]
    · simp [hω, hi]
  have hcrit : ∀ t : ℝ,
      insideCrit Ω x Y ((1 - t) • U x θ + t • g) = s - 2 * t * a + t ^ 2 * c := by
    intro t
    rw [hs, ha, hc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ Ω
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hUθ i hi, hω, hi, ↓reduceIte]
      ring
    · simp [hω, hi]
  have hlow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → s ≤ s - 2 * t * a + t ^ 2 * c := by
    intro t ht0 ht1
    have hmem : (1 - t) • U x θ + t • g ∈ F :=
      hFc (hU.mem x θ) hg (by linarith) ht0 (by ring)
    rw [← hcrit, ← hs', ← hU.insideCrit_insideFit hmem x Y]
    exact hmin _
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by simp only [hω]; split_ifs <;> norm_num) (sq_nonneg _)
  have ha0 : a ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set t := a / (a + c) with ht
    have hac : 0 < a + c := by linarith
    have ht0 : 0 < t := div_pos hpos hac
    have ht1 : t ≤ 1 := (div_le_one hac).2 (by linarith)
    have h1 := hlow t ht0.le ht1
    have h2 : t * (a + c) = a := div_mul_cancel₀ a hac.ne'
    nlinarith
  have hg' : insideCrit Ω x Y g = s - 2 * a + c := by
    rw [hs, ha, hc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hω]
    ring
  rw [hs', hg']
  linarith

end Selection

/-! ### Measurability of the selected parameter and the selection theorem -/

section MeasurableSelection

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {n : ℕ} {Ω : Set E}
  {F : Set (E → ℝ)} {U : (Fin n → E) → (Fin n → ℝ) → E → ℝ}

omit [TopologicalSpace E] in
/-- **The selected parameter is measurable.** Let `θ̂(x, Y)` minimize the inside criterion
and be fixed by refitting, for every design and response. Since the fitted values of the
restricted least squares problem are unique (`IsFitExtension.insideCrit_add_le`), the event
`θ̂ᵢ ≤ q` is described through countably many rational parameters: for every `k` some rational
`r` is `1/(k+1)`-optimal with `U(r)(xᵢ) < q + 1/(k+1)`. No choice of `θ̂` is needed. -/
theorem IsFitExtension.measurable_param (hU : IsFitExtension Ω F U) (hFc : Convex ℝ F)
    (hΩm : MeasurableSet Ω) (θh : (Fin n → E) × (Fin n → ℝ) → Fin n → ℝ)
    (hmin : ∀ w θ', insideCrit Ω w.1 w.2 (U w.1 (θh w)) ≤ insideCrit Ω w.1 w.2 (U w.1 θ'))
    (hfix : ∀ w, insideFit Ω w.1 (U w.1 (θh w)) = θh w) : Measurable θh := by
  classical
  set Ψ : (Fin n → E) × (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun w θ => insideCrit Ω w.1 w.2 (U w.1 θ) with hΨ
  have hUm : ∀ θ (j : Fin n), Measurable fun w : (Fin n → E) × (Fin n → ℝ) => U w.1 θ (w.1 j) :=
    fun θ j => hU.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk
      ((measurable_pi_apply j).comp measurable_fst)))
  have hin : ∀ j : Fin n, MeasurableSet {w : (Fin n → E) × (Fin n → ℝ) | w.1 j ∈ Ω} :=
    fun j => hΩm.preimage ((measurable_pi_apply j).comp measurable_fst)
  have hΨm : ∀ θ, Measurable fun w => Ψ w θ := by
    intro θ
    simp only [hΨ, insideCrit]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (Measurable.ite (hin j) measurable_const measurable_const).mul
      ((((measurable_pi_apply j).comp measurable_snd).sub (hUm θ j)).pow_const 2)
  set ι : (Fin n → ℚ) → Fin n → ℝ := fun r j => (r j : ℝ) with hι
  have hD : DenseRange ι := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine measurable_pi_iff.2 fun i => measurable_of_Iic fun q => ?_
  set A : Set ((Fin n → E) × (Fin n → ℝ)) := ⋂ k : ℕ, ⋃ r : Fin n → ℚ,
    ({w | ∀ r' : Fin n → ℚ, Ψ w (ι r) ≤ Ψ w (ι r') + 1 / ((k : ℝ) + 1)} ∩
      {w | U w.1 (ι r) (w.1 i) < q + 1 / ((k : ℝ) + 1)}) with hA_def
  have hA : MeasurableSet A := by
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun r => ?_
    refine MeasurableSet.inter ?_ (measurableSet_lt (hUm _ i) measurable_const)
    have : {w | ∀ r' : Fin n → ℚ, Ψ w (ι r) ≤ Ψ w (ι r') + 1 / ((k : ℝ) + 1)} =
        ⋂ r' : Fin n → ℚ, {w | Ψ w (ι r) ≤ Ψ w (ι r') + 1 / ((k : ℝ) + 1)} := by
      ext w; simp
    rw [this]
    exact MeasurableSet.iInter fun r' => measurableSet_le (hΨm _) ((hΨm _).add_const _)
  -- the parameter vanishes off `Ω` and is fitted on `Ω`
  have hoff : ∀ w, w.1 i ∉ Ω → θh w i = 0 := fun w hw => by
    rw [← hfix w]; simp [insideFit, hw]
  have hon : ∀ w, w.1 i ∈ Ω → U w.1 (θh w) (w.1 i) = θh w i := fun w hw => by
    conv_rhs => rw [← hfix w]
    simp [insideFit, hw]
  -- rational approximation of the minimizer
  have happrox : ∀ w, w.1 i ∈ Ω → ∀ ε > 0, ∃ r : Fin n → ℚ,
      Ψ w (ι r) < Ψ w (θh w) + ε ∧ U w.1 (ι r) (w.1 i) < θh w i + ε := by
    intro w hw ε hε
    have hO : IsOpen ({θ | Ψ w θ < Ψ w (θh w) + ε} ∩ {θ | U w.1 θ (w.1 i) < θh w i + ε}) :=
      (isOpen_lt (hU.continuous_insideCrit w.1 w.2) continuous_const).inter
        (isOpen_lt (hU.continuous w.1 (w.1 i)) continuous_const)
    obtain ⟨r, hr⟩ := hD.exists_mem_open hO ⟨θh w, by
      refine ⟨?_, ?_⟩
      · show Ψ w (θh w) < Ψ w (θh w) + ε
        linarith
      · show U w.1 (θh w) (w.1 i) < θh w i + ε
        rw [hon w hw]; linarith⟩
    exact ⟨r, hr.1, hr.2⟩
  have hchar : ∀ w, w.1 i ∈ Ω → (θh w i ≤ q ↔ w ∈ A) := by
    intro w hw
    constructor
    · intro hq
      refine mem_iInter.2 fun k => mem_iUnion.2 ?_
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨r, hr1, hr2⟩ := happrox w hw _ hε
      refine ⟨r, fun r' => ?_, ?_⟩
      · linarith [hmin w (ι r')]
      · show U w.1 (ι r) (w.1 i) < q + 1 / ((k : ℝ) + 1)
        linarith
    · intro hwA
      by_contra hq
      push Not at hq
      set η := θh w i - q with hη
      have hηpos : 0 < η := by linarith
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (half_pos hηpos)
        (by positivity : (0 : ℝ) < η ^ 2 / 8))
      set ε : ℝ := 1 / ((k : ℝ) + 1) with hε_def
      have hε : 0 < ε := by positivity
      obtain ⟨r, hr1, hr2⟩ := mem_iUnion.1 (mem_iInter.1 hwA k)
      have hr1' : ∀ r' : Fin n → ℚ, Ψ w (ι r) ≤ Ψ w (ι r') + ε := hr1
      have hr2' : U w.1 (ι r) (w.1 i) < q + ε := hr2
      obtain ⟨r', hr'1, -⟩ := happrox w hw ε hε
      have hclose : Ψ w (ι r) < Ψ w (θh w) + 2 * ε := by linarith [hr1' r']
      have hproj := hU.insideCrit_add_le hFc (hmin w) (hfix w) (hU.mem w.1 (ι r))
      have hterm : (U w.1 (ι r) (w.1 i) - θh w i) ^ 2 ≤
          ∑ j, (if w.1 j ∈ Ω then (1 : ℝ) else 0) * (U w.1 (ι r) (w.1 j) - θh w j) ^ 2 := by
        refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg
          (by split_ifs <;> norm_num) (sq_nonneg _)) (Finset.mem_univ i))
        simp [hw]
      have h1 : (θh w i - U w.1 (ι r) (w.1 i)) ^ 2 < 2 * ε := by
        have : Ψ w (θh w) + (U w.1 (ι r) (w.1 i) - θh w i) ^ 2 ≤ Ψ w (ι r) := by
          have := hproj
          simp only [hΨ] at this ⊢
          linarith
        nlinarith
      have hk1 : ε < η / 2 := lt_of_lt_of_le hk (min_le_left _ _)
      have hk2 : ε < η ^ 2 / 8 := lt_of_lt_of_le hk (min_le_right _ _)
      have h2 : η / 2 < θh w i - U w.1 (ι r) (w.1 i) := by linarith
      nlinarith
  have hset : (fun w => θh w i) ⁻¹' Iic q =
      ({w | w.1 i ∈ Ω} ∩ A) ∪ ({w | w.1 i ∈ Ω}ᶜ ∩ {_w | 0 ≤ q}) := by
    ext w
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases hw : w.1 i ∈ Ω
    · rw [hchar w hw]
      simp [hw]
    · rw [hoff w hw]
      simp [hw]
  rw [hset]
  exact ((hin i).inter hA).union ((hin i).compl.inter (MeasurableSet.const _))

variable [T2Space E] [SecondCountableTopology E] [OpensMeasurableSpace E]

/-- **A measurable least squares selection from an extension operator.** Let `F` be convex
and determined by values on a measurable set `Ω` (members may be changed freely off `Ω`), and
let `U` be an extension operator as in `IsFitExtension`. Then there is an estimator
`(x, Y, z) ↦ f̂(x, Y)(z)`, jointly measurable, that is a least squares estimator over `F` for
every design `x` (design points off `Ω` allowed) and every response `Y`: on `Ω` it is
`U(x, θ̂(x, Y))`, with `θ̂` minimizing the criterion over the design points in `Ω`, and off `Ω`
it is the mean of the responses at the design points equal to `z` (`pointMean`). -/
theorem IsFitExtension.exists_isLSESelection (hU : IsFitExtension Ω F U) (hFc : Convex ℝ F)
    (hFloc : ∀ f ∈ F, ∀ g : E → ℝ, EqOn f g Ω → g ∈ F) (hΩm : MeasurableSet Ω) :
    ∃ est : (Fin n → E) → (Fin n → ℝ) → E → ℝ, IsLSESelection F est := by
  classical
  choose θh hmin hfix using fun w : (Fin n → E) × (Fin n → ℝ) => hU.exists_min w.1 w.2
  have hθm := hU.measurable_param hFc hΩm θh hmin hfix
  refine ⟨fun x Y z => if z ∈ Ω then U x (θh (x, Y)) z else pointMean x Y z, ?_,
    fun x Y => ⟨?_, fun g hg => ?_⟩⟩
  · have heq : ∀ j : Fin n,
        MeasurableSet {p : (Fin n → E) × (Fin n → ℝ) × E | p.1 j = p.2.2} := fun j =>
      (isClosed_eq ((continuous_apply j).comp continuous_fst)
        (continuous_snd.comp continuous_snd)).measurableSet
    have hpm : Measurable fun p : (Fin n → E) × (Fin n → ℝ) × E => pointMean p.1 p.2.1 p.2.2 := by
      unfold pointMean
      refine Measurable.div
        (f := fun p : (Fin n → E) × (Fin n → ℝ) × E =>
          ∑ j, if p.1 j = p.2.2 then p.2.1 j else 0)
        (g := fun p : (Fin n → E) × (Fin n → ℝ) × E =>
          ∑ j, if p.1 j = p.2.2 then (1 : ℝ) else 0)
        (Finset.measurable_fun_sum _ fun j _ => ?_)
        (Finset.measurable_fun_sum _ fun j _ => ?_)
      · exact Measurable.ite (heq j)
          ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) measurable_const
      · exact Measurable.ite (heq j) measurable_const measurable_const
    exact Measurable.ite (hΩm.preimage (measurable_snd.comp measurable_snd))
      (hU.measurable.comp (measurable_fst.prodMk ((hθm.comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))))
      hpm
  · exact hFloc _ (hU.mem x (θh (x, Y))) _ fun z hz => by simp [hz]
  · set est := fun z => if z ∈ Ω then U x (θh (x, Y)) z else pointMean x Y z with hest
    set ν : E → ℝ := fun z => if z ∈ Ω then 0 else 1 with hν
    have hsplit : ∀ h : E → ℝ, sumSq x Y h =
        insideCrit Ω x Y h + ∑ i, ν (x i) * (Y i - h (x i)) ^ 2 := by
      intro h
      unfold sumSq insideCrit
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : x i ∈ Ω <;> simp [hν, hi]
    have hin : insideCrit Ω x Y est = insideCrit Ω x Y (U x (θh (x, Y))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : x i ∈ Ω <;> simp [hest, hi]
    have hout : ∑ i, ν (x i) * (Y i - est (x i)) ^ 2 =
        ∑ i, ν (x i) * (Y i - pointMean x Y (x i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : x i ∈ Ω <;> simp [hest, hν, hi]
    have h1 : insideCrit Ω x Y est ≤ insideCrit Ω x Y g := by
      rw [hin, ← hU.insideCrit_insideFit hg x Y]
      exact hmin (x, Y) _
    have h2 := sum_mul_sub_pointMean_sq_le x Y (ν := ν)
      (fun z => by simp only [hν]; split_ifs <;> norm_num) g
    rw [hsplit est, hsplit g, hout]
    linarith

end MeasurableSelection

/-! ### The bounded convex classes -/

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {Ω : Set E} {B L : ℝ}

open Classical in
/-- The envelope extension with the mask of the design points lying in `Ω`. -/
noncomputable def envelopeExt (Ω : Set E) (B : ℝ) (G : Set (E →L[ℝ] ℝ)) (x : Fin n → E)
    (θ : Fin n → ℝ) : E → ℝ :=
  maskedEnvelope Ω B G (fun j => decide (x j ∈ Ω)) x θ

omit [NormedSpace ℝ E] in
open Classical in
private theorem measurable_design_mask [MeasurableSpace E] [BorelSpace E]
    (hΩm : MeasurableSet Ω) (n : ℕ) :
    Measurable fun x : Fin n → E => fun j => decide (x j ∈ Ω) := by
  refine measurable_pi_iff.2 fun j => measurable_to_bool ?_
  have : (fun x : Fin n → E => decide (x j ∈ Ω)) ⁻¹' {true} = (fun x => x j) ⁻¹' Ω := by
    ext; simp
  rw [this]
  exact hΩm.preimage (measurable_pi_apply j)

private lemma measurable_select_mask {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] (f : I → X → ℝ) (h : ∀ b, Measurable (f b))
    {g : X → I} (hg : Measurable g) : Measurable fun x => f (g x) x := by
  have hf : Measurable fun p : I × X => f p.1 p.2 :=
    measurable_from_prod_countable_right h
  exact hf.comp (hg.prodMk measurable_id)

open Classical in
theorem measurable_envelopeExt [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hΩm : MeasurableSet Ω) {G : Set (E →L[ℝ] ℝ)} (hG : G.Nonempty) :
    Measurable fun p : (Fin n → E) × (Fin n → ℝ) × E => envelopeExt Ω B G p.1 p.2.1 p.2.2 := by
  have hmask := measurable_design_mask hΩm n
  exact measurable_select_mask
    (fun b (p : (Fin n → E) × (Fin n → ℝ) × E) => maskedEnvelope Ω B G b p.1 p.2.1 p.2.2)
    (fun b => measurable_maskedEnvelope hG b)
    (g := fun p => fun j => decide (p.1 j ∈ Ω)) (hmask.comp measurable_fst)

open Classical in
theorem envelopeExt_congr {G : Set (E →L[ℝ] ℝ)} (x : Fin n → E) (θ θ' : Fin n → ℝ)
    (h : ∀ j, x j ∈ Ω → θ j = θ' j) : envelopeExt Ω B G x θ = envelopeExt Ω B G x θ' := by
  unfold envelopeExt maskedEnvelope
  rw [envOffset_congr fun j hj => h j (of_decide_eq_true hj)]

open Classical in
/-- `envelopeExt Ω B univ` is an extension operator for `C^B(Ω)` on a compact convex `Ω`
(`B ≥ 0`): it reproduces the values at the design points in `Ω` of every member, including at
points of the boundary of `Ω`, by `exists_affine_lt_of_convexOn` with the cone
`{0} × [0, ∞)`. -/
theorem isFitExtension_boundedConvexClass [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hΩc : Convex ℝ Ω) (hΩ : IsCompact Ω) (hB : 0 ≤ B) :
    IsFitExtension (n := n) Ω (boundedConvexClass Ω B) (envelopeExt Ω B univ) where
  measurable := measurable_envelopeExt hΩ.isClosed.measurableSet univ_nonempty
  continuous x z := continuous_maskedEnvelope_param univ_nonempty _ x z
  mem x θ := ⟨convexOn_maskedEnvelope hΩc hΩ univ_nonempty _ x θ, fun z _ =>
    abs_le.2 ⟨neg_le_maskedEnvelope _ x θ z, maskedEnvelope_le hB univ_nonempty _ x θ z⟩⟩
  congr x θ θ' h := envelopeExt_congr x θ θ' h
  fit f hf x i hi := by
    unfold envelopeExt
    refine maskedEnvelope_eq_of_affine univ_nonempty (by simpa using hi) hi
      (abs_le.1 (hf.2 _ hi)).1 (abs_le.1 (hf.2 _ hi)).2 fun ε hε => ?_
    obtain ⟨ℓ, c, h1, h2, h3, -⟩ := exists_affine_lt_of_convexOn hΩ hf.1
      (fun w hw => (abs_le.1 (hf.2 w hw)).2) (S := Finset.univ.filter fun j => x j ∈ Ω)
      (fun j hj => (Finset.mem_filter.1 hj).2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      (K := ({0} : Set E) ×ˢ Ici (0 : ℝ)) ((convex_singleton 0).prod (convex_Ici 0))
      (isClosed_singleton.prod isClosed_Ici) (by simp) (fun w _ p hp _ => by
        obtain ⟨hp1, hp2⟩ := hp
        rw [mem_singleton_iff.1 hp1, add_zero]
        linarith [show (0 : ℝ) ≤ p.2 from hp2]) hε
    exact ⟨ℓ, mem_univ _, c, h1, h2, fun j hj =>
      (h3 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, of_decide_eq_true hj⟩)).le⟩

theorem nonempty_closedBall_dual (hL : 0 ≤ L) :
    (Metric.closedBall (0 : E →L[ℝ] ℝ) L).Nonempty :=
  Metric.nonempty_closedBall.2 hL

/-- The Lipschitz cone `{(v, t) : L ‖v‖ ≤ t}` is convex. -/
theorem convex_lipschitzCone (hL : 0 ≤ L) : Convex ℝ {p : E × ℝ | L * ‖p.1‖ ≤ p.2} := by
  intro p hp q hq a b ha hb _
  simp only [mem_ofPred_eq] at hp hq ⊢
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  calc L * ‖a • p.1 + b • q.1‖ ≤ L * (a * ‖p.1‖ + b * ‖q.1‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) hL
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a * (L * ‖p.1‖) + b * (L * ‖q.1‖) := by ring
    _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

open Classical in
/-- `envelopeExt Ω B (closedBall 0 L)` is an extension operator for `C^B_L(Ω)` on a compact
convex `Ω` (`B, L ≥ 0`), by `exists_affine_lt_of_convexOn` with the cone
`{(v, t) : L ‖v‖ ≤ t}` and the slope bound `opNorm_le_of_affine_lt`. -/
theorem isFitExtension_boundedLipschitzConvexClass [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hΩc : Convex ℝ Ω) (hΩ : IsCompact Ω) (hB : 0 ≤ B)
    (hL : 0 ≤ L) :
    IsFitExtension (n := n) Ω (boundedLipschitzConvexClass Ω B L)
      (envelopeExt Ω B (Metric.closedBall 0 L)) where
  measurable := measurable_envelopeExt hΩ.isClosed.measurableSet
    (nonempty_closedBall_dual (E := E) hL)
  continuous x z := continuous_maskedEnvelope_param (nonempty_closedBall_dual (E := E) hL) _ x z
  mem x θ := by
    unfold envelopeExt
    have hG := nonempty_closedBall_dual (E := E) hL
    have hGL : ∀ ℓ ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) L, ‖ℓ‖ ≤ L :=
      fun ℓ hℓ => mem_closedBall_zero_iff.1 hℓ
    have hcv := convexOn_maskedEnvelope (B := B) hΩc hΩ hG (fun j => decide (x j ∈ Ω)) x θ
    refine ⟨⟨hcv, fun z _ => abs_le.2 ⟨neg_le_maskedEnvelope _ x θ z,
      maskedEnvelope_le hB hG _ x θ z⟩⟩, hcv, fun y _ z _ => abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
    · linarith [maskedEnvelope_le_add_mul_dist (Ω := Ω) (B := B) hL hG hGL
        (fun j => decide (x j ∈ Ω)) x θ y z]
    · have := maskedEnvelope_le_add_mul_dist (Ω := Ω) (B := B) hL hG hGL
        (fun j => decide (x j ∈ Ω)) x θ z y
      rw [dist_comm] at this
      linarith
  congr x θ θ' h := envelopeExt_congr x θ θ' h
  fit f hf x i hi := by
    unfold envelopeExt
    have hG := nonempty_closedBall_dual (E := E) hL
    refine maskedEnvelope_eq_of_affine hG (by simpa using hi) hi
      (abs_le.1 (hf.1.2 _ hi)).1 (abs_le.1 (hf.1.2 _ hi)).2 fun ε hε => ?_
    obtain ⟨ℓ, c, h1, h2, h3, h4⟩ := exists_affine_lt_of_convexOn hΩ hf.1.1
      (fun w hw => (abs_le.1 (hf.1.2 w hw)).2) (S := Finset.univ.filter fun j => x j ∈ Ω)
      (fun j hj => (Finset.mem_filter.1 hj).2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      (K := {p : E × ℝ | L * ‖p.1‖ ≤ p.2}) (convex_lipschitzCone hL)
      (isClosed_le (continuous_const.mul (continuous_norm.comp continuous_fst))
        continuous_snd) (by simp) (fun w hw p hp hwp => by
        have h := hf.2.2 (w + p.1) hwp w hw
        rw [dist_eq_norm, add_sub_cancel_left] at h
        have hp' : L * ‖p.1‖ ≤ p.2 := hp
        linarith [(abs_le.1 h).2]) hε
    have hℓ : ‖ℓ‖ ≤ L := opNorm_le_of_affine_lt hL
      (fun v => h4 (v, L * ‖v‖) (show L * ‖v‖ ≤ L * ‖v‖ from le_rfl)) h1
    exact ⟨ℓ, mem_closedBall_zero_iff.2 hℓ, c, h1, h2, fun j hj =>
      (h3 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, of_decide_eq_true hj⟩)).le⟩

/-- **A measurable least squares selection over `C^B(Ω)`** (display (2), p. 2791, with the
measurability that the random-design risks of p. 2793 need): for a compact convex `Ω` in a
second countable real normed space and `B ≥ 0`, some estimator
`(x, Y, z) ↦ f̂(x, Y)(z)` jointly measurable in (design, responses, point) is a least squares
estimator over `C^B(Ω)` for every design and every response (`IsLSESelection`). Design points
outside `Ω` are allowed. -/
theorem exists_isLSESelection_boundedConvexClass [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hΩc : Convex ℝ Ω) (hΩ : IsCompact Ω) (hB : 0 ≤ B) :
    ∃ est : (Fin n → E) → (Fin n → ℝ) → E → ℝ, IsLSESelection (boundedConvexClass Ω B) est :=
  (isFitExtension_boundedConvexClass hΩc hΩ hB).exists_isLSESelection
    (convex_boundedConvexClass Ω B)
    (fun f hf g hfg => ⟨hf.1.congr hfg, fun z hz => by rw [← hfg hz]; exact hf.2 z hz⟩)
    hΩ.isClosed.measurableSet

/-- **A measurable least squares selection over `C^B_L(Ω)`** (display (2), p. 2791): for a
compact convex `Ω` in a second countable real normed space and `B, L ≥ 0`, some jointly
measurable estimator is a least squares estimator over `C^B_L(Ω)` for every design and every
response (`IsLSESelection`). -/
theorem exists_isLSESelection_boundedLipschitzConvexClass [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hΩc : Convex ℝ Ω) (hΩ : IsCompact Ω) (hB : 0 ≤ B)
    (hL : 0 ≤ L) :
    ∃ est : (Fin n → E) → (Fin n → ℝ) → E → ℝ,
      IsLSESelection (boundedLipschitzConvexClass Ω B L) est :=
  (isFitExtension_boundedLipschitzConvexClass hΩc hΩ hB hL).exists_isLSESelection
    (convex_boundedLipschitzConvexClass Ω B L)
    (fun f hf g hfg => ⟨⟨hf.1.1.congr hfg, fun z hz => by rw [← hfg hz]; exact hf.1.2 z hz⟩,
      hf.2.1.congr hfg, fun y hy z hz => by rw [← hfg hy, ← hfg hz]; exact hf.2.2 y hy z hz⟩)
    hΩ.isClosed.measurableSet

end Classes

/-! ### The paper's random-design setting -/

section Paper

variable {d : ℕ} {r : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- A normalized body (display (3), p. 2792) is compact. -/
theorem IsNormalizedBody.isCompact (h : IsNormalizedBody r Ω) : IsCompact Ω :=
  (isCompact_closedBall 0 1).of_isClosed_subset h.2.1 h.2.2.2

/-- **Measurable least squares selections exist in the setting of Theorem 3.1** (p. 2800):
on a normalized body `Ω ⊆ ℝᵈ` (display (3)), for every sample size, `C^B(Ω)` (`B ≥ 0`) and
`C^B_L(Ω)` (`B, L ≥ 0`) have least squares selections jointly measurable in (design,
responses, point). The hypotheses `IsLSESelection` of `ExistsBoundedLSELowerBound` and of the first
conjunct of `ExistsLipschitzLSELowerBound` are therefore satisfiable. The class `C_L(Ω)` of the
second conjunct is treated in `ConvexRegression/LipschitzSelection.lean`. -/
theorem exists_isLSESelection_of_isNormalizedBody (h : IsNormalizedBody r Ω) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    (∃ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLSESelection (boundedConvexClass Ω B) est) ∧
    ∀ L : ℝ, 0 ≤ L →
      ∃ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        IsLSESelection (boundedLipschitzConvexClass Ω B L) est :=
  ⟨exists_isLSESelection_boundedConvexClass h.1 h.isCompact hB, fun _ hL =>
    exists_isLSESelection_boundedLipschitzConvexClass h.1 h.isCompact hB hL⟩

/-- **`ExistsBoundedLSELowerBound` is not vacuous in its selection**: if the statement holds, then
in its setting (`d ≥ 5`, normalized polytope `Ω`, `n ≥ N(σ/B)`) some measurable least squares
selection over `C^B(Ω)` exists and satisfies the lower bound of display (20); the hypothesis
`IsLSESelection` of `ExistsBoundedLSELowerBound` is therefore never empty. -/
theorem ExistsBoundedLSELowerBound.exists_selection (h31 : ExistsBoundedLSELowerBound) {d : ℕ}
    (hd : 5 ≤ d)
    {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℝ → ℕ, ∀ σ B : ℝ, 0 < σ → 0 < B → ∀ n : ℕ, N (σ / B) ≤ n →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsPolytopeAtMost m Ω →
      ∃ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        IsLSESelection (boundedConvexClass Ω B) est ∧
        ENNReal.ofReal (c * σ * B * lowerRate d n) ≤
          ⨆ f ∈ boundedConvexClass Ω B, randomDesignRisk (volume[|Ω]) σ est f := by
  obtain ⟨c, hc, N, hN⟩ := h31 d hd r hr m
  refine ⟨c, hc, N, fun σ B hσ hB n hn Ω hΩ hpoly => ?_⟩
  obtain ⟨est, hest⟩ := (exists_isLSESelection_of_isNormalizedBody hΩ n hB.le).1
  exact ⟨est, hest, hN σ B hσ hB n hn Ω hΩ hpoly est hest⟩

/-- **The first conjunct of `ExistsLipschitzLSELowerBound` is not vacuous in its selection**: if the
statement holds, then in its setting (`d ≥ 5`, normalized body `Ω`, `n ≥ N(σ/L)`, `B ≥ L`)
some measurable least squares selection over `C^B_L(Ω)` exists and satisfies the lower bound of
display (19); the hypothesis `IsLSESelection` of that conjunct is therefore never empty. -/
theorem ExistsLipschitzLSELowerBound.exists_selection (h31 : ExistsLipschitzLSELowerBound) {d : ℕ}
    (hd : 5 ≤ d)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℝ → ℕ, ∀ σ L : ℝ, 0 < σ → 0 < L → ∀ n : ℕ, N (σ / L) ≤ n →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → ∀ B : ℝ, L ≤ B →
      ∃ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        IsLSESelection (boundedLipschitzConvexClass Ω B L) est ∧
        ENNReal.ofReal (c * σ * L * lowerRate d n) ≤
          ⨆ f ∈ boundedLipschitzConvexClass Ω B L, randomDesignRisk (volume[|Ω]) σ est f := by
  obtain ⟨c, hc, N, hN⟩ := h31 d hd r hr
  refine ⟨c, hc, N, fun σ L hσ hL n hn Ω hΩ B hLB => ?_⟩
  obtain ⟨est, hest⟩ :=
    (exists_isLSESelection_of_isNormalizedBody hΩ n (hL.le.trans hLB)).2 L hL.le
  exact ⟨est, hest, (hN σ L hσ hL n hn Ω hΩ).1 B hLB est hest⟩

/-- A concrete instance: the closed unit disc in `ℝ²` with three design points has a measurable
least squares selection over `C^B(Ω)` with `B = 1` and over `C^B_L(Ω)` with `B = L = 1`. -/
example :
    (∃ est : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsLSESelection (boundedConvexClass (Metric.closedBall 0 1) 1) est) ∧
    ∃ est : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsLSESelection (boundedLipschitzConvexClass (Metric.closedBall 0 1) 1 1) est :=
  ⟨exists_isLSESelection_boundedConvexClass (convex_closedBall 0 1) (isCompact_closedBall 0 1)
      zero_le_one,
    exists_isLSESelection_boundedLipschitzConvexClass (convex_closedBall 0 1)
      (isCompact_closedBall 0 1) zero_le_one zero_le_one⟩

end Paper

end EmpiricalProcess.ConvexRegression
