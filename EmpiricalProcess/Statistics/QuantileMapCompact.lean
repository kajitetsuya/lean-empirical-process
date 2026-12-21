/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuantileMap

/-!
# The inverse map for compactly supported distributions (Lemma 3.10.24 (ii))

van der Vaart and Wellner (2023), §3.10.5.2, Lemma 3.10.24 (ii) (printed pp. 532–533): if `F` has
compact support `[a, b]` and is continuously differentiable on it with strictly positive
derivative `f`, then the inverse map `G ↦ G⁻¹`, from the distribution functions concentrated on
`(a, b]` into `ℓ^∞(0, 1)`, is Hadamard differentiable at `F` tangentially to `C[a, b]`, with
derivative `α ↦ −(α/f) ∘ F⁻¹`.

## Encoding

* Functions live in `ℓ^∞(ℝ)` (`LInf ℝ`); the domain `D₂` is `cdfSupportedOn a b`: the
  nondecreasing `G` with `G = 0` on `(−∞, a]` and `G = 1` on `[b, ∞)` (the book: restrictions to
  `[a, b]` of distribution functions of measures concentrated on `(a, b]`; right-continuity is not
  needed). The inverse is `genInv G p = inf {x : p ≤ G(x)}` and the output is
  `genInvLInf (Ioo 0 1) G ∈ ℓ^∞((0, 1))`.
* The tangent set is `continuousOnSubmodule (Icc a b)`: bounded functions whose restriction to
  `[a, b]` is continuous (the book's `C[a, b]`; values off `[a, b]` are unrestricted).

## Main results

* `genInv_bracket`, `exists_genInv_bracket_points`: for `G ∈ D₂` and `p ∈ (0, 1)`,
  `a ≤ G⁻¹(p) ≤ b` and `G < p` left of `G⁻¹(p)`, `G ≥ p` right of it.
* `hadamardDirDiff_genInvLInf_Ioo`, `hadamardDiff_genInvLInf_Ioo`: **Lemma 3.10.24 (ii)** under a
  uniform differentiability condition on `[a, b]` with slope `f ≥ f₀ > 0`.
* `uniformDeriv_of_hasDerivWithinAt`, `hadamardDiff_genInvLInf_Ioo_of_deriv`: the book's
  hypotheses (`F` continuously differentiable on `[a, b]` with `f > 0`).
* Non-vacuity: the uniform distribution on `[0, 1]`.

## Relation to the book

* The hypothesis on `F` is the uniform differentiability
  `|F(x) − F(y) − f(y)(x − y)| ≤ η|x − y|` for `x, y ∈ [a, b]`, `|x − y| < δ(η)`, with
  `f ≥ f₀ > 0` on `[a, b]`; continuity of `f` is not needed (it is implied by this condition).
  The book's hypotheses imply it (`uniformDeriv_of_hasDerivWithinAt`).
* The book proves (ii) by bracketing `G⁻¹(p)` with `(F + tα_t)(ξ_{pt} − ε_{pt}) ≤ p ≤
  (F + tα_t)(ξ_{pt})`, which uses right-continuity of the perturbed distribution functions; here
  the bracket `[max(Q − t², a), min(Q + t², b)]` around `Q = G⁻¹(p)` uses monotonicity only.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric

section Compact

/-- The domain `D₂` of Lemma 3.10.24 (ii): nondecreasing bounded functions equal to `0` on
`(−∞, a]` and to `1` on `[b, ∞)` (distribution functions of laws concentrated on `(a, b]`). -/
def cdfSupportedOn (a b : ℝ) : Set (LInf ℝ) :=
  {G | Monotone (fun x => G x) ∧ (∀ x ≤ a, G x = 0) ∧ ∀ x, b ≤ x → G x = 1}

/-- The bounded functions continuous on `S` (in the subspace sense). -/
def continuousOnSubmodule (S : Set ℝ) : Submodule ℝ (LInf ℝ) where
  carrier := {h | ContinuousOn (fun x => h x) S}
  add_mem' := by
    intro h g hh hg
    show ContinuousOn (fun x => (h + g) x) S
    simp only [FunLike.coe_add, Pi.add_apply]
    exact hh.add hg
  zero_mem' := by
    show ContinuousOn (fun x => (0 : LInf ℝ) x) S
    simp only [FunLike.coe_zero, Pi.zero_apply]
    exact continuousOn_const
  smul_mem' := by
    intro c h hh
    show ContinuousOn (fun x => (c • h) x) S
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact continuousOn_const.mul hh

/-- The generalized inverse of a function in `D₂` at a level `p ∈ (0, 1)`: it lies in `[a, b]`,
`G < p` to its left and `G ≥ p` to its right. -/
theorem genInv_bracket {G : ℝ → ℝ} {a b p : ℝ} (hG : Monotone G) (h0 : ∀ x ≤ a, G x = 0)
    (h1 : ∀ x, b ≤ x → G x = 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    a ≤ genInv G p ∧ genInv G p ≤ b ∧ (∀ x, x < genInv G p → G x < p) ∧
      ∀ x, genInv G p < x → p ≤ G x := by
  have hb : p ≤ G b := by rw [h1 b le_rfl]; exact hp.2.le
  have hlt : ∀ x, x ≤ a → G x < p := fun x hx => by rw [h0 x hx]; exact hp.1
  have hbdd : BddBelow {x | p ≤ G x} :=
    ⟨a, fun x hx => le_of_not_gt fun hxa => absurd hx (not_le.2 (hlt x hxa.le))⟩
  have hne : {x | p ≤ G x}.Nonempty := ⟨b, hb⟩
  refine ⟨le_genInv hne fun x hx => hlt x hx.le, genInv_le hbdd hb,
    fun x hx => lt_of_lt_genInv hbdd hx, fun x hx => ?_⟩
  obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
  exact le_trans hs (hG hsx.le)

/-- A bracket of `G⁻¹(p)` inside `[a, b]` of half-width at most `s`, for `G ∈ D₂`. -/
theorem exists_genInv_bracket_points {G : ℝ → ℝ} {a b p s : ℝ} (hG : Monotone G)
    (h0 : ∀ x ≤ a, G x = 0) (h1 : ∀ x, b ≤ x → G x = 1) (hp : p ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) :
    ∃ x₁ x₂, a ≤ x₁ ∧ x₁ ≤ genInv G p ∧ genInv G p - x₁ ≤ s ∧ G x₁ < p ∧
      genInv G p ≤ x₂ ∧ x₂ ≤ b ∧ x₂ - genInv G p ≤ s ∧ p ≤ G x₂ := by
  obtain ⟨hQa, hQb, hl, hr⟩ := genInv_bracket hG h0 h1 hp
  set Q := genInv G p with hQ
  obtain ⟨x₁, hx₁a, hx₁Q, hx₁s, hx₁p⟩ : ∃ x₁, a ≤ x₁ ∧ x₁ ≤ Q ∧ Q - x₁ ≤ s ∧ G x₁ < p := by
    by_cases h : Q - s < a
    · exact ⟨a, le_rfl, hQa, by linarith, by rw [h0 a le_rfl]; exact hp.1⟩
    · exact ⟨Q - s, not_lt.1 h, by linarith, by linarith, hl _ (by linarith)⟩
  obtain ⟨x₂, hx₂Q, hx₂b, hx₂s, hx₂p⟩ : ∃ x₂, Q ≤ x₂ ∧ x₂ ≤ b ∧ x₂ - Q ≤ s ∧ p ≤ G x₂ := by
    by_cases h : b < Q + s
    · exact ⟨b, hQb, le_rfl, by linarith, by rw [h1 b le_rfl]; exact hp.2.le⟩
    · exact ⟨Q + s, by linarith, not_lt.1 h, by linarith, hr _ (by linarith)⟩
  exact ⟨x₁, x₂, hx₁a, hx₁Q, hx₁s, hx₁p, hx₂Q, hx₂b, hx₂s, hx₂p⟩

variable {a b : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ} {f₀ : ℝ}

/-- Growth of `F` on `[a, b]` from uniform differentiability with slopes `f ≥ f₀ > 0` and
monotonicity: `F(x) − F(y) ≥ κ min(x − y, δ₀)` for `y ≤ x` in `[a, b]`. -/
theorem exists_growth_of_uniformDeriv (hmono : Monotone F) (hf₀ : 0 < f₀)
    (hf : ∀ y ∈ Icc a b, f₀ ≤ f y)
    (hud : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ →
      |F x - F y - f y * (x - y)| ≤ η * |x - y|) :
    ∃ κ > 0, ∃ δ₀ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, y ≤ x →
      κ * min (x - y) δ₀ ≤ F x - F y := by
  obtain ⟨δ, hδ, hd⟩ := hud (f₀ / 2) (by positivity)
  have hnear : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, y ≤ x → x - y < δ →
      f₀ / 2 * (x - y) ≤ F x - F y := fun x hx y hy hyx hxy => by
    have h1 := hd x hx y hy (by rw [abs_of_nonneg (by linarith)]; exact hxy)
    rw [abs_of_nonneg (by linarith : 0 ≤ x - y)] at h1
    have h2 := (abs_le.1 h1).1
    have h3 := hf y hy
    nlinarith
  refine ⟨f₀ / 2, by positivity, δ / 2, by positivity, fun x hx y hy hyx => ?_⟩
  rcases lt_or_ge (x - y) δ with h | h
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      (hnear x hx y hy hyx h)
  · have hz : y + δ / 2 ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hx.2]⟩
    have h1 := hnear (y + δ / 2) hz y hy (by linarith) (by linarith)
    have h2 := hmono (show y + δ / 2 ≤ x by linarith)
    calc f₀ / 2 * min (x - y) (δ / 2) ≤ f₀ / 2 * (δ / 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ F x - F y := by simp only [add_sub_cancel_left] at h1; linarith

/-- `F(F⁻¹(p)) = p` for `p ∈ (0, 1)`, `F ∈ D₂` uniformly differentiable on `[a, b]`. -/
theorem apply_genInv_eq_of_uniformDeriv (hmono : Monotone F) (h0 : ∀ x ≤ a, F x = 0)
    (h1 : ∀ x, b ≤ x → F x = 1)
    (hud : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ →
      |F x - F y - f y * (x - y)| ≤ η * |x - y|) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    F (genInv F p) = p := by
  obtain ⟨hQa, hQb, -, -⟩ := genInv_bracket hmono h0 h1 hp
  set ξ := genInv F p with hξ
  obtain ⟨δ, hδ, hd⟩ := hud 1 one_pos
  have hξI : ξ ∈ Icc a b := ⟨hQa, hQb⟩
  set K := |f ξ| + 1 with hK
  have hloc : ∀ x ∈ Icc a b, |x - ξ| < δ → |F x - F ξ| ≤ K * |x - ξ| := fun x hx hxξ => by
    have := hd x hx ξ hξI hxξ
    calc |F x - F ξ| = |(F x - F ξ - f ξ * (x - ξ)) + f ξ * (x - ξ)| := by ring_nf
      _ ≤ |F x - F ξ - f ξ * (x - ξ)| + |f ξ * (x - ξ)| := abs_add_le _ _
      _ ≤ 1 * |x - ξ| + |f ξ| * |x - ξ| := by rw [abs_mul]; linarith
      _ = K * |x - ξ| := by rw [hK]; ring
  refine eq_of_forall_dist_le fun ε hε => ?_
  set s := min (δ / 2) (ε / (2 * K)) with hs
  have hK0 : 0 < K := by positivity
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  obtain ⟨x₁, x₂, hx₁a, hx₁Q, hx₁s, hx₁p, hx₂Q, hx₂b, hx₂s, hx₂p⟩ :=
    exists_genInv_bracket_points hmono h0 h1 hp hs0
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsK : K * s ≤ ε / 2 := by
    have := min_le_right (δ / 2) (ε / (2 * K))
    rw [← hs, le_div_iff₀ (by positivity)] at this
    linarith
  rw [← hξ] at hx₁Q hx₁s hx₂Q hx₂s
  have e1 := hloc x₁ ⟨hx₁a, hx₁Q.trans hQb⟩ (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ξ - x₁)]; linarith)
  have e2 := hloc x₂ ⟨hQa.trans hx₂Q, hx₂b⟩ (by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x₂ - ξ)]; linarith)
  rw [abs_sub_comm x₁, abs_of_nonneg (by linarith : 0 ≤ ξ - x₁)] at e1
  rw [abs_of_nonneg (by linarith : 0 ≤ x₂ - ξ)] at e2
  have m1 := hmono hx₁Q
  have m2 := hmono hx₂Q
  have k1 : K * (ξ - x₁) ≤ K * s := mul_le_mul_of_nonneg_left hx₁s hK0.le
  have k2 : K * (x₂ - ξ) ≤ K * s := mul_le_mul_of_nonneg_left hx₂s hK0.le
  rw [Real.dist_eq, abs_le]
  constructor
  · have := (abs_le.1 e2).2; linarith
  · have := (abs_le.1 e1).1; linarith

/-- **Lemma 3.10.24 (ii)** (vdV&W (2023), pp. 532–533), directional form. Let `a, b ∈ ℝ` and
`F ∈ D₂` (nondecreasing, `0` on `(−∞, a]`, `1` on `[b, ∞)`) be uniformly
differentiable on `[a, b]` with slope `f ≥ f₀ > 0`:
`|F(x) − F(y) − f(y)(x − y)| ≤ η|x − y|` for `x, y ∈ [a, b]`, `|x − y| < δ(η)`. Then
`G ↦ G⁻¹ : D₂ → ℓ^∞((0, 1))` is Hadamard directionally differentiable at `F` tangentially to
the bounded functions continuous on `[a, b]`, with derivative `α ↦ −α(F⁻¹(p))/f(F⁻¹(p))`. -/
theorem hadamardDirDiff_genInvLInf_Ioo {F : LInf ℝ} (hF : F ∈ cdfSupportedOn a b)
    (hf₀ : 0 < f₀) (hf : ∀ y ∈ Icc a b, f₀ ≤ f y)
    (hud : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ →
      |F x - F y - f y * (x - y)| ≤ η * |x - y|) :
    HadamardDirDiff (genInvLInf (Ioo 0 1)) (cdfSupportedOn a b) F
      (continuousOnSubmodule (Icc a b))
      (genInvDeriv (Ioo 0 1) (genInv F) fun p => f (genInv F p)) := by
  obtain ⟨hmono, h0, h1⟩ := hF
  set ξ : ℝ → ℝ := genInv F with hξ
  have hξI : ∀ p ∈ Ioo (0 : ℝ) 1, ξ p ∈ Icc a b := fun p hp =>
    ⟨(genInv_bracket hmono h0 h1 hp).1, (genInv_bracket hmono h0 h1 hp).2.1⟩
  have hFξ : ∀ p ∈ Ioo (0 : ℝ) 1, F (ξ p) = p := fun p hp =>
    apply_genInv_eq_of_uniformDeriv hmono h0 h1 hud hp
  have ha : ∀ p ∈ Ioo (0 : ℝ) 1, f₀ ≤ f (ξ p) := fun p hp => hf _ (hξI p hp)
  refine ⟨(continuous_genInvDeriv hf₀ ha).continuousOn, fun t h h₀ hh₀ ht ht0 hh hdom => ?_⟩
  obtain ⟨κ, hκ, δ₀, hδ₀, hgrow⟩ := exists_growth_of_uniformDeriv hmono hf₀ hf hud
  -- uniform continuity of `h₀` on `[a, b]`
  have huc : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ →
      |h₀ x - h₀ y| ≤ η := fun η hη => by
    have hU := isCompact_Icc.uniformContinuousOn_of_continuous (show ContinuousOn
      (fun x => h₀ x) (Icc a b) from hh₀)
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hU η hη
    exact ⟨δ, hδ, fun x hx y hy hxy => by
      have := hd x hx y hy (by rwa [Real.dist_eq]); rw [Real.dist_eq] at this; exact this.le⟩
  have hg : ∀ ε > 0, ∀ᶠ n in atTop, ‖h n - h₀‖ ≤ ε := fun ε hε =>
    (Metric.tendsto_nhds.1 hh ε hε).mono fun n hn => by rw [dist_eq_norm] at hn; exact hn.le
  set M := ‖h₀‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  -- the core estimate
  have core : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ Ioo (0 : ℝ) 1,
      |genInv (fun x => F x + t n * h n x) p - ξ p + t n * h₀ (ξ p) / f (ξ p)| ≤
        t n * ε := by
    intro ε hε
    set η₁ := f₀ * ε * κ / (4 * (M + κ)) with hη₁
    set η₂ := f₀ * ε / 8 with hη₂
    have hη₁0 : 0 < η₁ := by positivity
    have hη₂0 : 0 < η₂ := by positivity
    obtain ⟨δ₁, hδ₁, hd₁⟩ := hud η₁ hη₁0
    obtain ⟨δ₂, hδ₂, hd₂⟩ := huc η₂ hη₂0
    set δ := min δ₁ δ₂ with hδ
    have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
    have ev1 : ∀ᶠ n in atTop, t n ≤ min (1 / 2) (ε / 4) :=
      ht0.eventually (ge_mem_nhds (lt_min (by norm_num) (by positivity)))
    have ev2 : ∀ᶠ n in atTop, t n * M < κ * δ₀ :=
      (ht0.mul_const M).eventually (gt_mem_nhds (by simpa using mul_pos hκ hδ₀))
    have ev3 : ∀ᶠ n in atTop, t n * (M / κ + 2 * t n) < δ := by
      have : Tendsto (fun n => t n * (M / κ + 2 * t n)) atTop (𝓝 (0 * (M / κ + 2 * 0))) :=
        ht0.mul (tendsto_const_nhds.add (ht0.const_mul 2))
      exact this.eventually (gt_mem_nhds (by simpa using hδ0))
    filter_upwards [ev1, ev2, ev3, hg (min 1 η₂) (lt_min one_pos hη₂0)] with n hn1 hn2 hn3 hn4
      p hp
    have htn := ht n
    have ht12 : t n ≤ 1 / 2 := hn1.trans (min_le_left _ _)
    have htε : t n ≤ ε / 4 := hn1.trans (min_le_right _ _)
    have hgh : ∀ x, |h n x - h₀ x| ≤ η₂ := fun x =>
      (abs_apply_sub_le _ _ x).trans (hn4.trans (min_le_right _ _))
    have hgM : ∀ x, |h n x| ≤ M := fun x => by
      have := (abs_apply_sub_le (h n) h₀ x).trans (hn4.trans (min_le_left _ _))
      have := abs_apply_le_norm h₀ x
      calc |h n x| = |(h n x - h₀ x) + h₀ x| := by ring_nf
        _ ≤ |h n x - h₀ x| + |h₀ x| := abs_add_le _ _
        _ ≤ M := by rw [hM]; linarith
    -- the perturbed function is in `D₂`
    obtain ⟨hGm, hG0, hG1⟩ := hdom n
    have hfun : (fun x => (F + t n • h n) x) = fun x => F x + t n * h n x :=
      funext fun x => linf_add_smul_apply F (h n) (t n) x
    rw [hfun] at hGm
    have hG0' : ∀ x ≤ a, F x + t n * h n x = 0 := fun x hx => by
      rw [← linf_add_smul_apply]; exact hG0 x hx
    have hG1' : ∀ x, b ≤ x → F x + t n * h n x = 1 := fun x hx => by
      rw [← linf_add_smul_apply]; exact hG1 x hx
    obtain ⟨x₁, x₂, hx₁a, hx₁Q, hx₁s, hx₁p, hx₂Q, hx₂b, hx₂s, hx₂p⟩ :=
      exists_genInv_bracket_points hGm hG0' hG1' hp (mul_pos htn htn)
    obtain ⟨hQa, hQb, -, -⟩ := genInv_bracket hGm hG0' hG1' hp
    set Q := genInv (fun x => F x + t n * h n x) p with hQ
    have hξp := hξI p hp
    have hFp := hFξ p hp
    have hx₁I : x₁ ∈ Icc a b := ⟨hx₁a, hx₁Q.trans hQb⟩
    have hx₂I : x₂ ∈ Icc a b := ⟨hQa.trans hx₂Q, hx₂b⟩
    have g1 := hgM x₁
    have g2 := hgM x₂
    -- consistency: `|xᵢ − ξ| ≤ t (M/κ + 2t)`
    have hMk : 0 ≤ t n * M / κ := by positivity
    have hA : ξ p - x₂ ≤ t n * M / κ := by
      rcases le_or_gt x₂ (ξ p) with h2 | h2
      · have hgr := hgrow (ξ p) hξp x₂ hx₂I h2
        have hlt : κ * min (ξ p - x₂) δ₀ ≤ t n * M := by
          have := (abs_le.1 g2).2; nlinarith
        have hmin : min (ξ p - x₂) δ₀ = ξ p - x₂ := by
          refine min_eq_left (le_of_not_gt fun hc => ?_)
          rw [min_eq_right hc.le] at hlt; linarith
        rw [hmin] at hlt
        rw [le_div_iff₀ hκ]; linarith
      · linarith
    have hB : x₁ - ξ p ≤ t n * M / κ := by
      rcases le_or_gt (ξ p) x₁ with h1' | h1'
      · have hgr := hgrow x₁ hx₁I (ξ p) hξp h1'
        have hlt : κ * min (x₁ - ξ p) δ₀ ≤ t n * M := by
          have := (abs_le.1 g1).1; nlinarith
        have hmin : min (x₁ - ξ p) δ₀ = x₁ - ξ p := by
          refine min_eq_left (le_of_not_gt fun hc => ?_)
          rw [min_eq_right hc.le] at hlt; linarith
        rw [hmin] at hlt
        rw [le_div_iff₀ hκ]; linarith
      · linarith
    have hRe : t n * (M / κ + 2 * t n) = t n * M / κ + 2 * (t n * t n) := by ring
    have htt : 0 ≤ t n * t n := by positivity
    have hR1 : |x₁ - ξ p| ≤ t n * (M / κ + 2 * t n) := by
      rw [hRe, abs_le]; constructor <;> linarith
    have hR2 : |x₂ - ξ p| ≤ t n * (M / κ + 2 * t n) := by
      rw [hRe, abs_le]; constructor <;> linarith
    set R := t n * (M / κ + 2 * t n) with hRdef
    have hRδ : R < δ := hn3
    have hRδ₁ : R < δ₁ := lt_of_lt_of_le hRδ (min_le_left _ _)
    have hRδ₂ : R < δ₂ := lt_of_lt_of_le hRδ (min_le_right _ _)
    set φ := f (ξ p) with hφ
    have hφ0 : f₀ ≤ φ := ha p hp
    have hφpos : 0 < φ := lt_of_lt_of_le hf₀ hφ0
    set E := t n * (2 * η₂) + η₁ * R with hE
    have hE0 : 0 ≤ E := by positivity
    -- `h(xᵢ) ≈ h₀(ξ)`
    have hc1 : |h n x₁ - h₀ (ξ p)| ≤ 2 * η₂ := by
      have := hd₂ x₁ hx₁I (ξ p) hξp (lt_of_le_of_lt hR1 hRδ₂)
      calc |h n x₁ - h₀ (ξ p)| = |(h n x₁ - h₀ x₁) + (h₀ x₁ - h₀ (ξ p))| := by ring_nf
        _ ≤ |h n x₁ - h₀ x₁| + |h₀ x₁ - h₀ (ξ p)| := abs_add_le _ _
        _ ≤ 2 * η₂ := by linarith [hgh x₁]
    have hc2 : |h n x₂ - h₀ (ξ p)| ≤ 2 * η₂ := by
      have := hd₂ x₂ hx₂I (ξ p) hξp (lt_of_le_of_lt hR2 hRδ₂)
      calc |h n x₂ - h₀ (ξ p)| = |(h n x₂ - h₀ x₂) + (h₀ x₂ - h₀ (ξ p))| := by ring_nf
        _ ≤ |h n x₂ - h₀ x₂| + |h₀ x₂ - h₀ (ξ p)| := abs_add_le _ _
        _ ≤ 2 * η₂ := by linarith [hgh x₂]
    -- expansions of `F` at `ξ`
    have d1 := hd₁ x₁ hx₁I (ξ p) hξp (lt_of_le_of_lt hR1 hRδ₁)
    have d2 := hd₁ x₂ hx₂I (ξ p) hξp (lt_of_le_of_lt hR2 hRδ₁)
    rw [hFp] at d1 d2
    have r1 : η₁ * |x₁ - ξ p| ≤ η₁ * R := mul_le_mul_of_nonneg_left hR1 hη₁0.le
    have r2 : η₁ * |x₂ - ξ p| ≤ η₁ * R := mul_le_mul_of_nonneg_left hR2 hη₁0.le
    have tc1 : -(t n * h n x₁) ≤ -(t n * h₀ (ξ p)) + t n * (2 * η₂) := by
      have := mul_le_mul_of_nonneg_left (abs_le.1 hc1).1 htn.le; linarith
    have tc2 : -(t n * h₀ (ξ p)) - t n * (2 * η₂) ≤ -(t n * h n x₂) := by
      have := mul_le_mul_of_nonneg_left (abs_le.1 hc2).2 htn.le; linarith
    have up : φ * (x₁ - ξ p) ≤ -(t n * h₀ (ξ p)) + E := by
      have := (abs_le.1 d1).1; linarith
    have lo : -(t n * h₀ (ξ p)) - E ≤ φ * (x₂ - ξ p) := by
      have := (abs_le.1 d2).2; linarith
    have up' : x₁ - ξ p ≤ -(t n * h₀ (ξ p)) / φ + E / φ := by
      rw [← add_div, le_div_iff₀ hφpos]; linarith
    have lo' : -(t n * h₀ (ξ p)) / φ - E / φ ≤ x₂ - ξ p := by
      rw [← sub_div, div_le_iff₀ hφpos]; linarith
    have hEφ : E / φ ≤ E / f₀ := div_le_div_of_nonneg_left hE0 hf₀ hφ0
    have hEf : E / f₀ ≤ t n * (3 * ε / 4) := by
      rw [div_le_iff₀ hf₀, hE]
      have hRb : R ≤ t n * ((M + κ) / κ) := by
        rw [hRdef]
        apply mul_le_mul_of_nonneg_left _ htn.le
        have : (M + κ) / κ = M / κ + 1 := by field_simp
        rw [this]
        linarith
      have h1 : η₁ * R ≤ η₁ * (t n * ((M + κ) / κ)) := mul_le_mul_of_nonneg_left hRb hη₁0.le
      have h2 : η₁ * (t n * ((M + κ) / κ)) = t n * (f₀ * ε / 4) := by
        rw [hη₁]; field_simp
      have h3 : t n * (2 * η₂) = t n * (f₀ * ε / 4) := by rw [hη₂]; ring
      have h4 : t n * (3 * ε / 4) * f₀ = 3 * (t n * (f₀ * ε / 4)) := by ring
      have h5 : 0 ≤ t n * (f₀ * ε / 4) := by positivity
      rw [h4]
      linarith only [h1, h2, h3, h5]
    have hdiv : t n * h₀ (ξ p) / φ = -(-(t n * h₀ (ξ p)) / φ) := by ring
    have htt' : t n * t n ≤ t n * (ε / 4) := mul_le_mul_of_nonneg_left htε htn.le
    rw [abs_le]
    constructor
    · linarith only [lo', hx₂s, hEφ, hEf, hdiv, htt']
    · linarith only [up', hx₁s, hEφ, hEf, hdiv, htt']
  -- conclusion
  have hFval : ∀ p : Ioo (0 : ℝ) 1, genInvLInf (Ioo 0 1) F p = ξ p := fun p => by
    rw [genInvLInf, linfOfFun_apply (M := |a| + |b|)]
    intro q
    have := hξI q q.2
    exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, this.1],
      by linarith [le_abs_self b, abs_nonneg a, this.2]⟩
  have hGval : ∀ n, ∀ p : Ioo (0 : ℝ) 1, genInvLInf (Ioo 0 1) (F + t n • h n) p =
      genInv (fun x => F x + t n * h n x) p := fun n p => by
    have hfun : (fun x => (F + t n • h n) x) = fun x => F x + t n * h n x :=
      funext fun x => linf_add_smul_apply F (h n) (t n) x
    obtain ⟨hGm, hG0, hG1⟩ := hdom n
    rw [genInvLInf, linfOfFun_apply (M := |a| + |b|)]
    · show genInv (fun x => (F + t n • h n) x) p = _
      rw [hfun]
    · intro q
      obtain ⟨hQa, hQb, -, -⟩ := genInv_bracket hGm hG0 hG1 q.2
      exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b],
        by linarith [le_abs_self b, abs_nonneg a]⟩
  refine Metric.tendsto_nhds.2 fun ε hε => (core (ε / 2) (by positivity)).mono fun n hn => ?_
  have htn := ht n
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity) fun p => ?_) (half_lt_self hε)
  rw [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
    hGval, hFval, genInvDeriv_apply hf₀ ha, smul_eq_mul, Real.norm_eq_abs]
  have e1 := hn p p.2
  have : (t n)⁻¹ * (genInv (fun x => F x + t n * h n x) p - ξ p) - -h₀ (ξ p) / f (ξ p) =
      (t n)⁻¹ * (genInv (fun x => F x + t n * h n x) p - ξ p + t n * h₀ (ξ p) / f (ξ p)) := by
    field_simp
    ring
  rw [this, abs_mul, abs_inv, abs_of_pos htn, inv_mul_le_iff₀ htn]
  exact e1

/-- **Lemma 3.10.24 (ii)** (vdV&W (2023), pp. 532–533): Hadamard differentiability (two-sided,
linear derivative) of `G ↦ G⁻¹ : D₂ → ℓ^∞((0, 1))` at `F` tangentially to the functions
continuous on `[a, b]`, under the hypotheses of `hadamardDirDiff_genInvLInf_Ioo`. -/
theorem hadamardDiff_genInvLInf_Ioo {F : LInf ℝ} (hF : F ∈ cdfSupportedOn a b)
    (hf₀ : 0 < f₀) (hf : ∀ y ∈ Icc a b, f₀ ≤ f y)
    (hud : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ →
      |F x - F y - f y * (x - y)| ≤ η * |x - y|) :
    HadamardDiff (genInvLInf (Ioo 0 1)) (cdfSupportedOn a b) F
      (continuousOnSubmodule (Icc a b))
      (genInvDeriv (Ioo 0 1) (genInv F) fun p => f (genInv F p)) := by
  have ha : ∀ p ∈ Ioo (0 : ℝ) 1, f₀ ≤ f (genInv F p) := fun p hp =>
    hf _ ⟨(genInv_bracket hF.1 hF.2.1 hF.2.2 hp).1, (genInv_bracket hF.1 hF.2.1 hF.2.2 hp).2.1⟩
  exact (hadamardDirDiff_and_isLinearOn_iff (continuousOnSubmodule (Icc a b))).1
    ⟨hadamardDirDiff_genInvLInf_Ioo hF hf₀ hf hud, isLinearOn_genInvDeriv hf₀ ha _⟩

/-- A continuous derivative on `[a, b]` gives the uniform differentiability used in
Lemma 3.10.24 (ii). -/
theorem uniformDeriv_of_hasDerivWithinAt (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x)
    (hf : ContinuousOn f (Icc a b)) :
    ∀ η > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ →
      |F x - F y - f y * (x - y)| ≤ η * |x - y| := by
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  -- the segment between `x` and `y`
  set s := Icc (min x y) (max x y) with hs
  have hsI : s ⊆ Icc a b := Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  have hconv : Convex ℝ s := convex_Icc _ _
  have hG : ∀ z ∈ s, HasDerivWithinAt (fun z => F z - f y * z) (f z - f y) s z := fun z hz =>
    (((hF z (hsI hz)).mono hsI).sub
      ((hasDerivAt_id z).const_mul (f y)).hasDerivWithinAt).congr_deriv (by ring)
  have hbound : ∀ z ∈ s, ‖f z - f y‖ ≤ η := fun z hz => by
    have hzy : |z - y| < δ := by
      have h1 := hz.1; have h2 := hz.2
      rw [abs_lt]; constructor
      · rcases le_total x y with hxy' | hxy'
        · rw [min_eq_left hxy'] at h1; have := (abs_lt.1 hxy).1; linarith
        · rw [min_eq_right hxy'] at h1; linarith [hδ]
      · rcases le_total x y with hxy' | hxy'
        · rw [max_eq_right hxy'] at h2; linarith [hδ]
        · rw [max_eq_left hxy'] at h2; have := (abs_lt.1 hxy).2; linarith
    have := hd z (hsI hz) y hy (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs]; exact this.le
  have hxs : x ∈ s := ⟨min_le_left _ _, le_max_left _ _⟩
  have hys : y ∈ s := ⟨min_le_right _ _, le_max_right _ _⟩
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hG hbound hys hxs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |F x - F y - f y * (x - y)| = |F x - f y * x - (F y - f y * y)| := by ring_nf
    _ ≤ η * |x - y| := this

/-- **Lemma 3.10.24 (ii)** in the book's setting (vdV&W (2023), p. 532): `F ∈ D₂`
continuously differentiable on `[a, b]` with strictly positive derivative `f`. -/
theorem hadamardDiff_genInvLInf_Ioo_of_deriv {F : LInf ℝ} (hF : F ∈ cdfSupportedOn a b)
    (hab : a ≤ b) (hFd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => F x) (f x) (Icc a b) x)
    (hf : ContinuousOn f (Icc a b)) (hfpos : ∀ x ∈ Icc a b, 0 < f x) :
    HadamardDiff (genInvLInf (Ioo 0 1)) (cdfSupportedOn a b) F
      (continuousOnSubmodule (Icc a b))
      (genInvDeriv (Ioo 0 1) (genInv F) fun p => f (genInv F p)) := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hf
  exact hadamardDiff_genInvLInf_Ioo hF (hfpos x₀ hx₀) (fun y hy => hmin hy)
    (uniformDeriv_of_hasDerivWithinAt hFd hf)

end Compact

/-! ### Non-vacuity -/

/-- Non-vacuity of Lemma 3.10.24 (ii): the uniform distribution function on `[0, 1]`
satisfies all hypotheses of `hadamardDiff_genInvLInf_Ioo` (`f = 1`). -/
example : HadamardDiff (genInvLInf (Ioo 0 1)) (cdfSupportedOn 0 1)
    (linfOfFun fun x => max 0 (min x 1)) (continuousOnSubmodule (Icc 0 1))
    (genInvDeriv (Ioo 0 1) (genInv (linfOfFun fun x => max 0 (min x 1))) fun _ => 1) := by
  have hval : ∀ x, (linfOfFun fun x : ℝ => max 0 (min x 1)) x = max 0 (min x 1) :=
    linfOfFun_apply (M := 1) fun x => abs_le.2 ⟨by
      linarith [le_max_left 0 (min x 1)], max_le (by norm_num) (min_le_right _ _)⟩
  refine hadamardDiff_genInvLInf_Ioo (f := fun _ => 1) (f₀ := 1) ⟨?_, ?_, ?_⟩ one_pos
    (fun _ _ => le_rfl) fun η hη => ⟨1, one_pos, fun x hx y hy _ => ?_⟩
  · intro x y hxy
    simp only [hval]
    exact max_le_max le_rfl (min_le_min hxy le_rfl)
  · intro x hx
    rw [hval]; exact max_eq_left (min_le_left _ _ |>.trans hx)
  · intro x hx
    rw [hval, min_eq_right hx]; norm_num
  · rw [hval, hval, min_eq_left hx.2, min_eq_left hy.2, max_eq_right hx.1, max_eq_right hy.1]
    simp only [one_mul, sub_self, abs_zero]
    positivity

end EmpiricalProcess
