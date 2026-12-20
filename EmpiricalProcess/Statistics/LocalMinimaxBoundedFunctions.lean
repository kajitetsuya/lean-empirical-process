/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LocalMinimaxAsymptotic
import EmpiricalProcess.Weak.BoundedFunctionsMore

/-!
# The minimax theorem in `ℓ^∞(𝓕)`

van der Vaart and Wellner (2023), Example 3.12.8 (p. 566), in `ℓ^∞(𝓕)` (`LInf 𝓕`), with
`B'` the span of the coordinate projections `z ↦ z(f)`.

## Main results

* `weakSubconvex_comp_weightedSupNorm`: **Example 3.12.8**, subconvexity. For `ℓ₀`
  nondecreasing, left-continuous and `ℓ₀(0) ≥ 0`, and `q` bounded below by a positive constant,
  the loss `z ↦ ℓ₀(‖z/q‖_𝓕)` is `τ(B')`-subconvex for every `B'` containing the coordinate
  projections.
* `minimax_of_measurable_eval`: **Example 3.12.8**, "the minimax theorem is valid for any
  estimator sequence `Tₙ` that is coordinatewise measurable and any loss function of this type".
* `minimax_of_asymptoticallyTight_of_measurable_eval`: **Example 3.12.8**, last paragraph: for
  estimator sequences with measurable coordinates and `rₙ(Tₙ − κₙ(0))` asymptotically tight
  under `Pₙ,₀`, the minimax theorem holds for every subconvex loss (via Lemma 1.5.2 and
  `minimax_of_asymptoticallyMeasurableFor`).

## Deviations from the book

* Imprecision in the book: it allows "an arbitrary map `q : 𝓕 → ℝ`". The map `q` must be read
  as nonvanishing, with `|q(f)|` in place of `q(f)` in the identity
  `{‖z/q‖_𝓕 ≤ d} = ⋂_f {|z(f)| ≤ d q(f)}` (if `q(f) < 0` and `d > 0` the right side is empty,
  the left side is not). When `inf |q| = 0`, `‖z/q‖_𝓕` can be `+∞` and `ℓ₀` must be extended
  to `[0, ∞]`. Here `q ≥ δ` for some `δ > 0` is assumed; this excludes weights tending to zero,
  such as `(t(1 − t))^{1/2 − ε}`.
* `𝓕` is nonempty (for empty `𝓕` the space is `{0}` and the statement is trivial).
* `ℓ₀(0) ≥ 0` is assumed so that the loss is nonnegative, as subconvex maps are (p. 562).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

open Minimax

section Subconvex

variable {𝓕 : Type*}

/-- The coordinate projection `z ↦ z(f)` of `ℓ^∞(𝓕)` as a continuous linear functional
(library notation). -/
noncomputable def coordCLM (f : 𝓕) : LInf 𝓕 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : 𝓕 => ℝ) ∞ f

@[simp]
theorem coordCLM_apply (f : 𝓕) (z : LInf 𝓕) : coordCLM f z = z f := rfl

/-- The weighted supremum norm `‖z/q‖_𝓕 = sup_f |z(f)|/q(f)` (library notation). -/
noncomputable def weightedSupNorm (q : 𝓕 → ℝ) (z : LInf 𝓕) : ℝ := ⨆ f, |z f| / q f

theorem bddAbove_range_abs_div_of_le {q : 𝓕 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hq : ∀ f, δ ≤ q f)
    (z : LInf 𝓕) : BddAbove (range fun f => |z f| / q f) := by
  refine ⟨‖z‖ / δ, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hz : |z f| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z f
  calc |z f| / q f ≤ ‖z‖ / q f := div_le_div_of_nonneg_right hz (hδ.trans_le (hq f)).le
    _ ≤ ‖z‖ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ (hq f)

/-- A left-continuous nondecreasing `ℓ₀` has closed sublevel sets, in the form
`ℓ₀(s) ≤ c ↔ ∀ y, c < ℓ₀(y) → s ≤ y`. -/
theorem apply_le_iff_of_monotone_of_leftContinuous {ℓ₀ : ℝ → ℝ} (hmono : Monotone ℓ₀)
    (hlc : ∀ x, Tendsto ℓ₀ (𝓝[<] x) (𝓝 (ℓ₀ x))) (c s : ℝ) :
    ℓ₀ s ≤ c ↔ ∀ y, c < ℓ₀ y → s ≤ y := by
  constructor
  · intro hs y hy
    by_contra hsy
    exact absurd (hmono (le_of_lt (not_le.1 hsy))) (not_le.2 (hs.trans_lt hy))
  · intro h
    by_contra hs
    rw [not_le] at hs
    have hev : ∀ᶠ y in 𝓝[<] s, c < ℓ₀ y := (hlc s).eventually (lt_mem_nhds hs)
    obtain ⟨y, hy, hys⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd (h y hy) (not_le.2 hys)

/-- **Example 3.12.8, subconvexity** (p. 566): on `ℓ^∞(𝓕)`, for `ℓ₀ : ℝ → ℝ` nondecreasing and
left-continuous with `ℓ₀(0) ≥ 0`, and `q ≥ δ > 0`, the loss `z ↦ ℓ₀(‖z/q‖_𝓕)` is
`τ(B')`-subconvex for every subspace `B'` of the dual containing the coordinate projections.
The sublevel sets are `⋂_{y : ℓ₀(y) > c} ⋂_f {z : |z(f)| ≤ y q(f)}`. See the module docstring
for the conditions on `q`. -/
theorem weakSubconvex_comp_weightedSupNorm [Nonempty 𝓕] (B' : Submodule ℝ (LInf 𝓕 →L[ℝ] ℝ))
    (hB' : ∀ f, coordCLM f ∈ B') {q : 𝓕 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hq : ∀ f, δ ≤ q f)
    {ℓ₀ : ℝ → ℝ} (hmono : Monotone ℓ₀) (hlc : ∀ x, Tendsto ℓ₀ (𝓝[<] x) (𝓝 (ℓ₀ x)))
    (h0 : 0 ≤ ℓ₀ 0) :
    WeakSubconvex B' fun z => ℓ₀ (weightedSupNorm q z) := by
  have hqpos : ∀ f, 0 < q f := fun f => hδ.trans_le (hq f)
  have hcont : ∀ f, Continuous[weakTopology B', _] (coordCLM f : LInf 𝓕 → ℝ) := fun f =>
    continuous_iInf_dom (i := coordCLM f) (continuous_iInf_dom (i := hB' f) continuous_induced_dom)
  have hset : ∀ c : ℝ, {z : LInf 𝓕 | ℓ₀ (weightedSupNorm q z) ≤ c} =
      ⋂ (y : {y : ℝ // c < ℓ₀ y}) (f : 𝓕),
        (coordCLM f : LInf 𝓕 → ℝ) ⁻¹' Icc (-(y * q f)) (y * q f) := by
    intro c
    ext z
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, coordCLM_apply, mem_Icc, ← abs_le,
      Subtype.forall]
    rw [apply_le_iff_of_monotone_of_leftContinuous hmono hlc]
    refine forall₂_congr fun y _ => ?_
    rw [weightedSupNorm, ciSup_le_iff (bddAbove_range_abs_div_of_le hδ hq z)]
    exact forall_congr' fun f => div_le_iff₀ (hqpos f)
  refine ⟨fun z => h0.trans (hmono (Real.iSup_nonneg fun f =>
    div_nonneg (abs_nonneg _) (hqpos f).le)), fun c => ⟨?_, ?_, fun z hz => ?_⟩⟩
  · rw [hset]
    exact @isClosed_iInter _ _ (weakTopology B') _ fun y => @isClosed_iInter _ _ (weakTopology B')
      _ fun f => @IsClosed.preimage _ _ (weakTopology B') _ _ (hcont f) _ isClosed_Icc
  · rw [hset]
    exact convex_iInter fun y => convex_iInter fun f =>
      (convex_Icc _ _).linear_preimage (coordCLM f).toLinearMap
  · have : weightedSupNorm q (-z) = weightedSupNorm q z := by
      simp only [weightedSupNorm, lp.coeFn_neg, Pi.neg_apply, abs_neg]
    simpa only [this] using hz

end Subconvex

section Minimax

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {𝓕 : Type*} {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- Measurability of the coordinates gives measurability of every functional in their span. -/
theorem measurable_comp_of_mem_span_coord {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → LInf 𝓕}
    (hZ : ∀ f, Measurable fun x => Z x f) {b : LInf 𝓕 →L[ℝ] ℝ}
    (hb : b ∈ Submodule.span ℝ (range fun f => (coordCLM f : LInf 𝓕 →L[ℝ] ℝ))) :
    Measurable fun x => b (Z x) := by
  refine Submodule.span_induction (p := fun b _ => Measurable fun x => b (Z x)) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨f, rfl⟩
    exact hZ f
  · simp only [zero_apply]
    exact measurable_const
  · intro b₁ b₂ _ _ h₁ h₂
    simp only [add_apply]
    exact h₁.add h₂
  · intro a b _ h
    simp only [smul_apply, smul_eq_mul]
    exact h.const_mul a

/-- **Example 3.12.8** (p. 566): the minimax theorem (Theorem 3.12.5) in `ℓ^∞(𝓕)` for every
estimator sequence whose coordinates `rₙ(Tₙ − κₙ(0))(f)` are measurable and every loss
`z ↦ ℓ₀(‖z/q‖_𝓕)` with `ℓ₀` nondecreasing, left-continuous, `ℓ₀(0) ≥ 0` and `q ≥ δ > 0`:
`E ℓ₀(‖G/q‖_𝓕) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ₀(‖rₙ(Tₙ − κₙ(h))/q‖_𝓕)`. Here `B'` is
the span of the coordinate projections, on which every `b(rₙ(Tₙ − κₙ(0)))` is measurable; the
result is `minimax_of_isTight` with `weakSubconvex_comp_weightedSupNorm`. -/
theorem minimax_of_measurable_eval [Nonempty 𝓕] {P : ∀ n, H → Measure (𝒳 n)}
    (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → LInf 𝓕} {κdot : H →L[ℝ] LInf 𝓕} {r : ℕ → LInf 𝓕 →ₗ[ℝ] LInf 𝓕}
    {T : ∀ n, 𝒳 n → LInf 𝓕} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → LInf 𝓕} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hG : IsKappaGaussian κdot G μ)
    (hZ : ∀ n f, Measurable fun x => r n (T n x - κ n 0) f)
    {q : 𝓕 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hq : ∀ f, δ ≤ q f) {ℓ₀ : ℝ → ℝ} (hmono : Monotone ℓ₀)
    (hlc : ∀ x, Tendsto ℓ₀ (𝓝[<] x) (𝓝 (ℓ₀ x))) (h0 : 0 ≤ ℓ₀ 0) :
    ∫⁻ ω, ENNReal.ofReal (ℓ₀ (weightedSupNorm q (G ω))) ∂μ ≤ ⨆ I : Finset H,
      liminf (fun n => ⨆ h ∈ I, ∫⁻ x, ENNReal.ofReal
        (ℓ₀ (weightedSupNorm q (r n (T n x - κ n h)))) ∂P n h) atTop := by
  let B' : Submodule ℝ (LInf 𝓕 →L[ℝ] ℝ) :=
    Submodule.span ℝ (range fun f => (coordCLM f : LInf 𝓕 →L[ℝ] ℝ))
  have hmem : ∀ f, coordCLM f ∈ B' := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hsc : WeakSubconvex B' fun z => ℓ₀ (weightedSupNorm q z) :=
    weakSubconvex_comp_weightedSupNorm B' hmem hδ hq hmono hlc h0
  have hZ' : ∀ n, ∀ b ∈ B', Measurable fun x => b (r n (T n x - κ n 0)) := fun n b hb =>
    measurable_comp_of_mem_span_coord (Z := fun x => r n (T n x - κ n 0)) (hZ n) hb
  have key := minimax_of_isTight (B := LInf 𝓕) (ℓ := fun z => ℓ₀ (weightedSupNorm q z)) hP hAN
    hRP hG hZ' hsc
  refine le_trans (le_of_eq ?_) (le_trans key (le_of_eq ?_)) <;> rfl

/-- Asymptotic measurability gives asymptotic `B'`-measurability for every `B'` (p. 563:
"every (asymptotically) measurable sequence is asymptotically `B'`-measurable"): the functions
`y ↦ g(b'₁y, …, b'ₖy)` are bounded and continuous. -/
theorem AsymptoticallyMeasurable.asymptoticallyMeasurableFor {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {μ : ∀ n, Measure (𝒳 n)} {Z : ∀ n, 𝒳 n → B}
    (h : AsymptoticallyMeasurable μ Z atTop) (B' : Submodule ℝ (B →L[ℝ] ℝ)) :
    AsymptoticallyMeasurableFor B' μ Z := fun _ b _ g =>
  h (g.compContinuous ⟨fun y j => b j y, continuous_pi fun j => (b j).continuous⟩)

/-- **Example 3.12.8**, last paragraph (p. 566): in `ℓ^∞(𝓕)`, if every coordinate
`rₙ(Tₙ − κₙ(0))(f)` is measurable and `rₙ(Tₙ − κₙ(0))` is asymptotically tight under `Pₙ,₀`,
then the minimax theorem holds for every subconvex loss `ℓ`:
`E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`. By Lemma 1.5.2
(`asymptoticallyMeasurable_of_coord`) the sequence is asymptotically measurable, hence
asymptotically `ℓ^∞(𝓕)*`-measurable, and `minimax_of_asymptoticallyMeasurableFor` applies with
`B' = ℓ^∞(𝓕)*`. -/
theorem minimax_of_asymptoticallyTight_of_measurable_eval {P : ∀ n, H → Measure (𝒳 n)}
    (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → LInf 𝓕} {κdot : H →L[ℝ] LInf 𝓕} {r : ℕ → LInf 𝓕 →ₗ[ℝ] LInf 𝓕}
    {T : ∀ n, 𝒳 n → LInf 𝓕} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → LInf 𝓕} {ℓ : LInf 𝓕 → ℝ} (hAN : AsymptoticallyNormal P)
    (hRP : RegularParameter κ κdot r) (hG : IsKappaGaussian κdot G μ)
    (hZ : ∀ n f, Measurable fun x => r n (T n x - κ n 0) f)
    (htight : AsymptoticallyTight (fun n => P n 0) (fun n x => r n (T n x - κ n 0)) atTop)
    (hℓ : Subconvex ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop := by
  have := hP
  have hcoord : ∀ f, AsymptoticallyMeasurable (fun n => P n 0)
      (fun n x => r n (T n x - κ n 0) f) atTop := fun f g => by
    refine tendsto_const_nhds.congr fun n => ?_
    have hm : Measurable fun x => g (r n (T n x - κ n 0) f) := g.continuous.measurable.comp (hZ n f)
    rw [outerExp_eq_integral (isBoundedMap_comp g _) hm,
      innerExp_eq_integral (isBoundedMap_comp g _) hm, sub_self]
  have hAM := (asymptoticallyMeasurable_of_coord htight hcoord).asymptoticallyMeasurableFor ⊤
  exact minimax_of_asymptoticallyMeasurableFor hP hAN hRP hG hAM
    (weakSubconvex_top_iff_subconvex.2 hℓ)

end Minimax

section Example

/-- Non-vacuity of `minimax_of_measurable_eval`: in `ℓ^∞(ℕ)`, in the Gaussian shift
`Pₙ,ₕ = N(h, 1)` with `κₙ(h) = h e`, `e = 1`, `rₙ = id`, `Tₙ(x) = x e`, `G = ω e`
(`ω ~ N(0, 1)`), `q = 1` and `ℓ₀(t) = t ∨ 0`, the local minimax risk for the loss
`z ↦ ‖z‖ ∨ 0` is at least `E sup_f |G(f)| = E|N(0, 1)| > 0`. -/
example :
    0 < ∫⁻ ω, ENNReal.ofReal (max (weightedSupNorm (fun _ : ℕ => (1 : ℝ))
      (ω • (1 : LInf ℕ))) 0) ∂gaussianReal 0 1 ∧
    ∫⁻ ω, ENNReal.ofReal (max (weightedSupNorm (fun _ : ℕ => (1 : ℝ))
      (ω • (1 : LInf ℕ))) 0) ∂gaussianReal 0 1 ≤
      ⨆ I : Finset ℝ, liminf (fun _n : ℕ => ⨆ h ∈ I, ∫⁻ x, ENNReal.ofReal
        (max (weightedSupNorm (fun _ : ℕ => (1 : ℝ))
          ((LinearMap.id : LInf ℕ →ₗ[ℝ] LInf ℕ) (x • (1 : LInf ℕ) - h • 1))) 0)
          ∂gaussianReal h 1) atTop := by
  have hsup : ∀ ω : ℝ, weightedSupNorm (fun _ : ℕ => (1 : ℝ)) (ω • (1 : LInf ℕ)) = |ω| := by
    intro ω
    simp [weightedSupNorm, lp.coeFn_smul, lp.infty_coeFn_one]
  refine ⟨?_, ?_⟩
  · have hmax : ∀ ω : ℝ, max |ω| 0 = |ω| := fun ω => max_eq_left (abs_nonneg ω)
    simp only [hsup, hmax]
    have hm : Measurable fun ω : ℝ => ENNReal.ofReal |ω| :=
      ENNReal.measurable_ofReal.comp continuous_abs.measurable
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun ω : ℝ => ENNReal.ofReal |ω|) = {0}ᶜ := by
      ext ω
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos,
        mem_compl_iff, mem_singleton_iff]
    rw [hsupp]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
    rw [measure_compl (measurableSet_singleton 0) (by simp), Real.volume_singleton,
      Real.volume_univ] at this
    simp at this
  · exact minimax_of_measurable_eval (𝒳 := fun _ => ℝ) (μ := gaussianReal 0 1)
      (q := fun _ : ℕ => (1 : ℝ)) (ℓ₀ := fun t => max t 0)
      (P := fun (_ : ℕ) (h : ℝ) => gaussianReal h 1)
      (κ := fun _ h => h • (1 : LInf ℕ)) (r := fun _ => LinearMap.id)
      (T := fun _ x => x • (1 : LInf ℕ)) (G := fun ω : ℝ => ω • (1 : LInf ℕ))
      (fun _ _ => inferInstance) asymptoticallyNormal_gaussianShift
      (fun h => by simp) (isKappaGaussian_smul_gaussianReal 1)
      (fun _ f => by
        have : (fun x : ℝ => (LinearMap.id : LInf ℕ →ₗ[ℝ] LInf ℕ)
            (x • (1 : LInf ℕ) - (0 : ℝ) • 1) f) = fun x => x := by
          funext x
          simp [lp.coeFn_smul, lp.infty_coeFn_one]
        rw [this]
        exact measurable_id)
      one_pos (fun _ => le_rfl) (fun a b hab => max_le_max hab le_rfl)
      (fun x => (continuous_id.max continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) (by simp)

/-- Non-vacuity of `minimax_of_asymptoticallyTight_of_measurable_eval`: in `ℓ^∞(ℕ)`, in the
Gaussian shift `Pₙ,ₕ = N(h, 1)` with `κₙ(h) = h e`, `e = 1`, `rₙ = id`, `Tₙ(x) = x e` (measurable
coordinates, asymptotically tight) and `G = ω e`, the local minimax risk for the norm is at
least `E‖G‖ = E|N(0, 1)|`. -/
example :
    ∫⁻ ω, ENNReal.ofReal ‖ω • (1 : LInf ℕ)‖ ∂gaussianReal 0 1 ≤
      ⨆ I : Finset ℝ, liminf (fun _n : ℕ => ⨆ h ∈ I, ∫⁻ x, ENNReal.ofReal
        ‖(LinearMap.id : LInf ℕ →ₗ[ℝ] LInf ℕ) (x • (1 : LInf ℕ) - h • 1)‖
          ∂gaussianReal h 1) atTop := by
  have hc : Continuous fun x : ℝ => x • (1 : LInf ℕ) := continuous_id.smul continuous_const
  have hid : ∀ x : ℝ, (LinearMap.id : LInf ℕ →ₗ[ℝ] LInf ℕ) (x • (1 : LInf ℕ) - (0 : ℝ) • 1) =
      x • 1 := fun x => by simp
  have htight : AsymptoticallyTight (fun _ : ℕ => gaussianReal 0 1)
      (fun _ x => (LinearMap.id : LInf ℕ →ₗ[ℝ] LInf ℕ) (x • (1 : LInf ℕ) - (0 : ℝ) • 1))
      atTop := by
    intro ε hε
    obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1)) (ENNReal.ofReal ε)
      (by simpa using hε)
    refine ⟨(fun x : ℝ => x • (1 : LInf ℕ)) '' K, hK.image hc, fun δ hδ => ?_⟩
    refine limsup_le_of_le (h := Eventually.of_forall fun _ => ?_)
    refine (measure_mono fun x hx => ?_).trans (hle _ rfl)
    intro hxK
    refine hx ?_
    show (LinearMap.id : LInf ℕ →ₗ[ℝ] LInf ℕ) (x • (1 : LInf ℕ) - (0 : ℝ) • 1) ∈ _
    rw [hid]
    exact Metric.self_subset_thickening hδ _ ⟨x, hxK, rfl⟩
  exact minimax_of_asymptoticallyTight_of_measurable_eval
    (P := fun (_ : ℕ) (h : ℝ) => gaussianReal h 1)
    (κ := fun _ h => h • (1 : LInf ℕ)) (r := fun _ => LinearMap.id)
    (T := fun _ x => x • (1 : LInf ℕ)) (G := fun ω : ℝ => ω • (1 : LInf ℕ))
    (fun _ _ => inferInstance) asymptoticallyNormal_gaussianShift
    (fun h => by simp) (isKappaGaussian_smul_gaussianReal 1)
    (fun _ f => by
      have : (fun x : ℝ => (LinearMap.id : LInf ℕ →ₗ[ℝ] LInf ℕ)
          (x • (1 : LInf ℕ) - (0 : ℝ) • 1) f) = fun x => x := by
        funext x
        simp [lp.coeFn_smul, lp.infty_coeFn_one]
      rw [this]
      exact measurable_id)
    htight subconvex_norm

end Example

end EmpiricalProcess
