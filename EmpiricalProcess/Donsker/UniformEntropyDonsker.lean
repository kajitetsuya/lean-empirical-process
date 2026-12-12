/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Maximal.UniformEntropy
import EmpiricalProcess.VC.HullEntropy

/-!
# Classes with small uniform entropy integral are Donsker (Theorem 2.5.2)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.5.1,
Theorem 2.5.2 (p. 192, proof pp. 192–194), in the library's general form: a class `𝓕` of
measurable functions with a measurable envelope `F`, `P F² < ∞`, whose uniform entropy integral
`J(τ, 𝓕 | F)` tends to `0` as `τ ↓ 0`, and which is pointwise separable, is `P`-Donsker.

## Main results

* `isDonskerL2_of_uniformEntropy`, `isDonsker_of_uniformEntropy`: Theorem 2.5.2 (the library's
  `L₂(P)` form `IsDonskerL2`, and the book's `IsDonsker` through `IsDonskerL2.isDonsker`).
* `eventually_measure_empProc_le_of_uniformEntropy`: asymptotic `L₂(P)`-equicontinuity for an
  i.i.d. sequence on a general probability space;
  `eventually_measure_empModulus_le_of_uniformEntropy` for a countable class on the product
  space.
* `exists_finite_net_of_uniformEntropy`: total boundedness in `L₂(P)` (p. 194); only
  `J(1, 𝓕 | F) < ∞` is used.
* `tendsto_lintegral_sqDev_of_uniformEntropy`: the uniform law of large numbers for
  `{(f − g)² : f, g ∈ 𝓖}` in `L¹` (p. 193), under `J(1, 𝓖 | F) < ∞` only.
* `tendsto_uniformEntropyIntegral_of_integrand`: the book's condition (2.5.1) (supremum inside
  the integral) implies the hypothesis `J(τ) → 0`.
* `tendsto_uniformEntropyIntegral_of_isVCClass`: VC-subgraph classes satisfy the hypothesis, so
  `isDonskerL2_of_vc` (`Donsker/Predicates.lean`) is a corollary of
  `isDonskerL2_of_uniformEntropy` under the same hypotheses (an `example` below). The existing
  VC proof (`Donsker/Equicontinuity.lean`, `Donsker/ULLN.lean`) is not changed.
* Beyond VC: `uniformEntropyIntegral_convexHull_le_of_vcSubgraph` (Theorem 2.6.9 at the
  empirical measures gives `J(θ, conv 𝓕 | F) ≤ A θ + B θ^q`, `q = 2/(W + 2)`, `W = 2(V + 1)`),
  `tendsto_uniformEntropyIntegral_convexHull_of_vcSubgraph` and
  `isDonskerL2_convexHull_of_vcSubgraph` (convex hulls of VC-subgraph classes, given pointwise
  separability of the hull); `isPointwiseSeparable_convexHull` (pointwise separability of
  `𝓕` passes to `conv 𝓕` through the rational convex combinations `ratConvexHull`); and the
  concrete instance `isDonskerL2_convexHull_ratHalfLine` (the hull of the rational half-line
  indicators on `ℝ`, for every `P`).

## The hypothesis compared with the book's (library's conventions)

* `uniformEntropyIntegral 𝓕 F δ` (`Maximal/UniformEntropy.lean`) is
  `sup_ℙₙ ∫₀^δ ψ₂⁻¹(D(u ‖F‖ₙ, 𝓕, L₂(ℙₙ))) du`, with packing numbers `D`, `ψ₂⁻¹(m) = √log(1 + m)`
  and the supremum over the empirical measures of samples of every size with `‖F‖ₙ > 0`
  (a subfamily of the book's finitely discrete `Q`, with the same supremum:
  `EmpiricalProcess.Donsker.UniformEntropyDiscrete`), taken **outside** the integral, as in the
  book's `J(δ, 𝓕 | F, L₂)` of §2.14.1 (p. 330).
* The book's (2.5.1) (p. 192) puts the supremum **inside** the integral. Its integrand vanishes
  for `ε ≥ 1` (`‖f‖_Q ≤ ‖F‖_Q`), and since `D(ε) ≤ N(ε/2)` and `√log(1 + m) ≤ √log 2 + √log m`
  (`m ≥ 1`), (2.5.1) gives `∫₀^{δ₀} uniformEntropyIntegrand 𝓕 F u du < ∞` for every `δ₀ > 0`.
  `tendsto_uniformEntropyIntegral_of_integrand` then gives `J(τ) → 0`, the hypothesis used here.
  The implication from the literal (2.5.1), with covering numbers, to `J(τ) → 0` is proved as
  `EmpiricalProcess.tendsto_uniformEntropyIntegral_of_sourceInsideCovering`
  (`EmpiricalProcess.Statistics.UniformEntropyInsideCovering`).
  This hypothesis is weaker than (2.5.1); whether `J(1) < ∞` alone (supremum outside) suffices
  for the Donsker property is not settled here: the asymptotic equicontinuity uses `J(τ) → 0`,
  whereas total boundedness and the uniform law of large numbers use only `J(1) < ∞`.
* `J(τ) → 0` implies `J(δ) < ∞` for every `δ` (`uniformEntropyIntegral_ne_top_of_tendsto`,
  through `J(a δ) ≤ a J(δ)` for `a ≥ 1`).
* The envelope `F` is measurable with `P F² < ∞` (the book: `P* F² < ∞`); its sign is
  irrelevant (`uniformEntropyIntegral_abs`).
* Measurability: the book assumes that `𝓕_δ` and `𝓕²_∞` are `P`-measurable; here `𝓕` is
  pointwise separable (`IsPointwiseSeparable`, §2.3.3, p. 180), which reduces every supremum to a
  countable class. The `P`-measurable version of this theorem is not formalized; Theorem 2.8.3
  is proved under `P`-measurability in `EmpiricalProcess.Statistics.UniformPMeasurableDonsker`.

## Proof (deviations from the book)

As in the book: symmetrization (Lemma 2.3.1), Hoeffding and the chaining bound for the
Rademacher process at a fixed sample (Corollary 2.2.9), the change of variables `ε = u ‖F‖ₙ`, the
uniform law of large numbers for `𝓕²_∞`, and total boundedness from a good sample.
* The per-sample bound (`exists_lintegral_rademacher_pairs_le_uniformEntropy`) chains the
  increments over pairs directly, with a universal constant `K` (not computed), and is made
  affine by splitting at a level `τ`: `K (J(τ) ‖F‖ₙ + J(2) θ/τ)`, where `θ` bounds the
  `L₂(ℙₙ)` distances of the pairs. The book bounds `E_ε` by `J(θₙ/‖F‖ₙ) ‖F‖ₙ` and argues by
  dominated convergence; the split replaces that step.
* The uniform law of large numbers is proved directly in `L¹` (truncation, symmetrization, the
  covering integral of the truncated squares through the Lipschitz map `sqTruncVec`), rather
  than through Theorem 2.4.3 (whose sufficiency part, in
  `EmpiricalProcess.Donsker.GlivenkoCantelliEntropy`, is a later module); convergence in mean
  suffices for the proof.
* Expectations are Lebesgue integrals over the product space for countable subclasses; the
  probability in the conclusion is the outer measure, as `P*` in the book.

## Not formalized

The `P`-measurable version of this theorem; whether finiteness of `J(1)` with the supremum
outside suffices; the
weak second moment refinement (Theorem 2.6.8 with `P*(F > x) = o(x⁻²)`); that the convex hull of
a VC-subgraph class (in particular of the half-line indicators) is in general not VC, so the
concrete instance is not proved to lie outside the VC case; `sconv 𝓕` and its sequential closure
(VC-hull classes, Corollary 2.6.12).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Elementary properties of the uniform entropy integral -/

/-- The integrand `u ↦ ψ₂⁻¹(D(u ‖F‖ₙ, 𝓕, L₂(ℙₙ)))` of `sampleEntropyIntegral` is nonincreasing. -/
theorem antitone_sampleEntropyIntegrand (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {n : ℕ}
    (y : Fin n → 𝒳) :
    Antitone fun u : ℝ => youngInv (psiExp 2) (lpPackingNumber 2 (empiricalMeasure y)
      ((u * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) 𝓕) := by
  intro u v huv
  refine youngInv_mono _ (ENat.toENNReal_le.2 (lpPackingNumber_anti ?_))
  exact_mod_cast Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right huv ENNReal.toReal_nonneg)

/-- `J_y(a δ) ≤ a J_y(δ)` for `a ≥ 1`, since the integrand is nonincreasing. -/
theorem sampleEntropyIntegral_mul_le (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {n : ℕ} (y : Fin n → 𝒳)
    {a : ℝ} (ha : 1 ≤ a) (δ : ℝ) :
    sampleEntropyIntegral 𝓕 F y (a * δ) ≤ ENNReal.ofReal a * sampleEntropyIntegral 𝓕 F y δ := by
  unfold sampleEntropyIntegral
  rw [setLIntegral_Ioc_mul_left (by linarith : (0 : ℝ) < a)]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_) _
  exact antitone_sampleEntropyIntegrand 𝓕 F y (le_mul_of_one_le_left hu.1.le ha)

/-- `J(a δ, 𝓕 | F) ≤ a J(δ, 𝓕 | F)` for `a ≥ 1`. -/
theorem uniformEntropyIntegral_mul_le (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {a : ℝ} (ha : 1 ≤ a)
    (δ : ℝ) :
    uniformEntropyIntegral 𝓕 F (a * δ) ≤ ENNReal.ofReal a * uniformEntropyIntegral 𝓕 F δ :=
  iSup_le fun _ => iSup_le fun y => iSup_le fun hy =>
    (sampleEntropyIntegral_mul_le 𝓕 F y ha δ).trans
      (mul_le_mul_right (sampleEntropyIntegral_le_uniform 𝓕 F y hy δ) _)

theorem uniformEntropyIntegral_mono (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) {δ δ' : ℝ} (h : δ ≤ δ') :
    uniformEntropyIntegral 𝓕 F δ ≤ uniformEntropyIntegral 𝓕 F δ' :=
  iSup_mono fun _ => iSup_mono fun y => iSup_mono fun _ => sampleEntropyIntegral_mono 𝓕 F y h

/-- The uniform entropy integral is monotone in the class. -/
theorem uniformEntropyIntegral_mono_set {𝓖 𝓕 : Set (𝒳 → ℝ)} (h : 𝓖 ⊆ 𝓕) (F : 𝒳 → ℝ) (δ : ℝ) :
    uniformEntropyIntegral 𝓖 F δ ≤ uniformEntropyIntegral 𝓕 F δ :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    lintegral_mono fun _ => youngInv_mono _ (ENat.toENNReal_le.2 (lpPackingNumber_mono h))

/-- The uniform entropy integral depends on the envelope only through `‖F‖ₙ`, so `F` and `|F|`
give the same integral. -/
theorem uniformEntropyIntegral_abs (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ} (hF : Measurable F) (δ : ℝ) :
    uniformEntropyIntegral 𝓕 (fun z => |F z|) δ = uniformEntropyIntegral 𝓕 F δ := by
  have h : ∀ {n : ℕ} (y : Fin n → 𝒳), eLpNorm (fun z => |F z|) 2 (empiricalMeasure y) =
      eLpNorm F 2 (empiricalMeasure y) := fun y =>
    eLpNorm_norm (μ := empiricalMeasure y) (p := 2) F hF.aestronglyMeasurable
  simp only [uniformEntropyIntegral, sampleEntropyIntegral, h]

/-- If `J(τ, 𝓕 | F) → 0` as `τ ↓ 0`, then `J(δ, 𝓕 | F) < ∞` for every `δ`. -/
theorem uniformEntropyIntegral_ne_top_of_tendsto {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hJ : Tendsto (uniformEntropyIntegral 𝓕 F) (𝓝[>] 0) (𝓝 0)) (δ : ℝ) :
    uniformEntropyIntegral 𝓕 F δ ≠ ⊤ := by
  obtain ⟨τ, hτ1, hτ0⟩ :=
    ((hJ.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
  have hτ0' : (0 : ℝ) < τ := hτ0
  have ha : 1 ≤ max δ τ / τ := (one_le_div hτ0').2 (le_max_right _ _)
  have h := uniformEntropyIntegral_mul_le 𝓕 F ha τ
  rw [div_mul_cancel₀ _ hτ0'.ne'] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hτ1.trans ENNReal.one_lt_top).ne) ((uniformEntropyIntegral_mono 𝓕 F (le_max_left δ τ)).trans h)

/-! ### The Rademacher bound at a fixed sample -/

/-- **The per-sample bound** in the proof of Theorem 2.5.2 (p. 193, display (2.5.3) and the
change of variables that follows it), with a universal constant `K`: at a sample `y`, for any
set `S` of pairs from a class `𝓖` with envelope `F` whose sample vectors are within `θ`, and any
`0 < τ ≤ 2`,
`E_ε sup_{(f,g) ∈ S} |∑ εᵢ (f − g)(yᵢ)/√n| ≤ K (J(τ) ‖F‖ₙ + J(2) θ/τ)`,
with `J = uniformEntropyIntegral 𝓖 F`. The book bounds the integral by `J(θₙ/‖F‖ₙ) ‖F‖ₙ`; the
split at `τ` (if `θ/‖F‖ₙ ≤ τ` use `J(τ)`, otherwise `‖F‖ₙ < θ/τ`) is the library's way of making
the bound affine in `θ` and `‖F‖ₙ`. The increments are chained directly (the book passes to the
class `𝓕_δ` and the covering numbers `N²(ε/2, 𝓕)` of `𝓕_∞`). -/
theorem exists_lintegral_rademacher_pairs_le_uniformEntropy :
    ∃ K : ℝ≥0, ∀ {n : ℕ} (y : Fin n → 𝒳) (𝓖 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ), Measurable F →
      (∀ f ∈ 𝓖, Measurable f) → (∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) →
      ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))), (∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖) →
      ∀ θ : ℝ≥0∞, (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∀ {τ : ℝ}, 0 < τ → τ ≤ 2 →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n) ≤
        K * (uniformEntropyIntegral 𝓖 F τ * eLpNorm F 2 (empiricalMeasure y) +
          uniformEntropyIntegral 𝓖 F 2 * (θ / ENNReal.ofReal τ)) := by
  obtain ⟨K, hK⟩ := exists_lintegral_rademacher_increment_le
  refine ⟨K, fun {n} y 𝓖 F hFm h𝓖m hF S hS θ hθS τ hτ hτ2 => ?_⟩
  set Q := empiricalMeasure y
  set N := eLpNorm F 2 Q with hNdef
  set A := evalVec y '' 𝓖
  have hNt : N ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hnorm : ∀ f ∈ 𝓖, ‖evalVec y f‖ₑ ≤ N := fun f hf => by
    rw [enorm_evalVec y (h𝓖m f hf)]
    exact eLpNorm_mono_real (h𝓖m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact hF f hf z
  have h2N : ∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ 2 * N := fun p hp => by
    calc edist (evalVec y p.1) (evalVec y p.2)
        ≤ edist (evalVec y p.1) 0 + edist 0 (evalVec y p.2) := edist_triangle _ _ _
      _ = ‖evalVec y p.1‖ₑ + ‖evalVec y p.2‖ₑ := by rw [edist_zero_right, edist_zero_left]; rfl
      _ ≤ N + N := add_le_add (hnorm _ (hS p hp).1) (hnorm _ (hS p hp).2)
      _ = 2 * N := (two_mul N).symm
  set θ' := min θ (2 * N) with hθ'
  have hθ't : θ' ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hNt) (min_le_right _ _)
  have hθ'S : ∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ' := fun p hp =>
    le_min (hθS p hp) (h2N p hp)
  rcases eq_or_ne θ' 0 with h0 | h0
  · -- all increments vanish
    have hz : ∀ e : Fin n → Bool,
        (⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ) = 0 := by
      intro e
      refine le_antisymm (iSup₂_le fun p hp => ?_) bot_le
      have h := hθ'S p hp
      rw [h0, nonpos_iff_eq_zero, edist_eq_zero] at h
      simp [h]
    rw [lintegral_congr hz, lintegral_zero]
    exact bot_le
  set θ'' : ℝ≥0 := θ'.toNNReal with hθ''def
  have hθ''eq : (θ'' : ℝ≥0∞) = θ' := ENNReal.coe_toNNReal hθ't
  have hθ''pos : 0 < θ'' := by
    rw [← ENNReal.coe_lt_coe, hθ''eq, ENNReal.coe_zero]; exact pos_iff_ne_zero.2 h0
  have hN0 : N ≠ 0 := by
    intro hN
    apply h0
    rw [hθ', hN, mul_zero]
    exact min_eq_right bot_le
  have hpt : ∀ e : Fin n → Bool,
      (⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ) ≤
        ⨆ a ∈ A, ⨆ b ∈ A, ⨆ (_ : edist a b ≤ θ''), ‖∑ i, boolSign (e i) * (a i - b i)‖ₑ :=
    fun e => iSup₂_le fun p hp =>
      le_iSup₂_of_le (evalVec y p.1) ⟨p.1, (hS p hp).1, rfl⟩
        (le_iSup₂_of_le (evalVec y p.2) ⟨p.2, (hS p hp).2, rfl⟩
          (le_iSup_of_le (by rw [hθ''eq]; exact hθ'S p hp) le_rfl))
  refine (lintegral_mono hpt).trans ((hK n A θ'' hθ''pos).trans (mul_le_mul_right ?_ _))
  -- the change of variables `ε = u ‖F‖ₙ`
  set c := N.toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos hN0 hNt
  set s := (θ'' : ℝ) / c with hsdef
  have hθc : ((θ'' : ℝ≥0) : ℝ) = c * s := by rw [hsdef]; field_simp
  have hcov : coveringIntegral (psiExp 2) A θ'' ≤ N * sampleEntropyIntegral 𝓖 F y s := by
    unfold coveringIntegral
    rw [hθc, setLIntegral_Ioc_mul_left hc, hcdef, ENNReal.ofReal_toReal hNt]
    unfold sampleEntropyIntegral
    refine mul_le_mul_right (lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2 ?_)) _
    rw [mul_comm u]
    exact packingNumber_image_evalVec_le y h𝓖m _
  refine hcov.trans ?_
  have hθ''le : (θ'' : ℝ) ≤ 2 * c := by
    have h1 : θ' ≤ 2 * N := min_le_right _ _
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hNt) h1
    rw [ENNReal.toReal_mul] at h2
    have h3 : (θ'' : ℝ) = θ'.toReal := rfl
    rw [h3]
    simpa using h2
  have hs2 : s ≤ 2 := by rw [hsdef, div_le_iff₀ hc]; linarith
  have hJs2 : sampleEntropyIntegral 𝓖 F y s ≤ uniformEntropyIntegral 𝓖 F 2 :=
    (sampleEntropyIntegral_mono 𝓖 F y hs2).trans (sampleEntropyIntegral_le_uniform 𝓖 F y hN0 2)
  rcases le_or_gt s τ with hsτ | hsτ
  · calc N * sampleEntropyIntegral 𝓖 F y s ≤ uniformEntropyIntegral 𝓖 F τ * N := by
          rw [mul_comm]
          exact mul_le_mul_left ((sampleEntropyIntegral_mono 𝓖 F y hsτ).trans
            (sampleEntropyIntegral_le_uniform 𝓖 F y hN0 τ)) _
      _ ≤ _ := le_self_add
  · have hcτ : c * τ < θ'' := by
      rw [hsdef, lt_div_iff₀ hc] at hsτ; linarith
    have hNθ : N ≤ θ / ENNReal.ofReal τ := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hτ).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      calc N * ENNReal.ofReal τ = ENNReal.ofReal (c * τ) := by
            rw [ENNReal.ofReal_mul hc.le, hcdef, ENNReal.ofReal_toReal hNt]
        _ ≤ ENNReal.ofReal θ'' := ENNReal.ofReal_le_ofReal hcτ.le
        _ = θ' := by rw [ENNReal.ofReal_coe_nnreal, hθ''eq]
        _ ≤ θ := min_le_left _ _
    calc N * sampleEntropyIntegral 𝓖 F y s
        ≤ (θ / ENNReal.ofReal τ) * uniformEntropyIntegral 𝓖 F 2 := mul_le_mul' hNθ hJs2
      _ ≤ _ := by rw [mul_comm]; exact le_add_self

/-! ### The modulus at a fixed sample and in expectation -/

/-- **The bound at a fixed sample** (proof of Theorem 2.5.2, p. 193), for an affine per-sample
Rademacher bound `A ‖F‖ₙ + B θ` over pairs within `θ` (supplied by
`exists_lintegral_rademacher_pairs_le_uniformEntropy`): for `δ > 0`,
`√n E_ε ‖ℙₙ°‖_{𝓖_δ} ≤ A ‖F‖ₙ + B (δ + (Dₙ/δ + δ)/2)`, with `Dₙ = sqDev P 𝓖 y` the uniform
deviation of the squared differences. -/
theorem ofReal_sqrt_mul_lintegral_closeDiffs_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (hmem : ∀ f ∈ 𝓖, ∀ g ∈ 𝓖, MemLp (f - g) 2 P) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) {F : 𝒳 → ℝ} {A B : ℝ≥0∞}
    (hper : ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))), (∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖) →
      ∀ θ : ℝ≥0∞, (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n) ≤ A * eLpNorm F 2 (empiricalMeasure y) + B * θ)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (Real.sqrt n) *
        ∫⁻ e, symmetrizedSup (closeDiffs P 𝓖 δ) n (y, e) ∂(rademacherMeasure n) ≤
      A * eLpNorm F 2 (empiricalMeasure y) + B * (ENNReal.ofReal δ +
        (sqDev P 𝓖 y / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2) := by
  set S := closePairs P 𝓖 δ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono fun e => ofReal_sqrt_mul_symmetrizedSup_le hn S y e).trans ?_
  set θy := ⨆ p ∈ S, edist (evalVec y p.1) (evalVec y p.2)
  have hθyD : θy ≤ ENNReal.ofReal δ + sqDev P 𝓖 y ^ (1 / 2 : ℝ) := by
    refine iSup₂_le fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := hp
    refine (edist_evalVec_le_of_eLpNorm_lt y (hmem _ h1 _ h2) hδ h3).trans
      (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    exact le_iSup₂_of_le p.1 h1 (le_iSup₂_of_le p.2 h2 le_rfl)
  refine (hper S (fun p hp => ⟨hp.1, hp.2.1⟩) θy fun p hp => le_iSup₂_of_le p hp le_rfl).trans ?_
  gcongr
  exact hθyD.trans (add_le_add le_rfl (ennreal_rpow_half_le _ hδ))

/-- **The expected modulus** (proof of Theorem 2.5.2, pp. 192–193), for a countable class, an
affine per-sample Rademacher bound `A ‖F‖ₙ + B θ`, and `n ≥ 1`: by symmetrization (Lemma 2.3.1),
Fubini, the bound at a fixed sample and `E ‖F‖ₙ ≤ ‖F‖_{P,2}`,
`E sup_{‖f − g‖_{P,2} < δ} |𝔾ₙ(f − g)| ≤ 2 (A ‖F‖_{P,2} + B (δ + (E Dₙ/δ + δ)/2))`. -/
theorem lintegral_empModulus_le_of_affine {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P) {A B : ℝ≥0∞}
    (hper : ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n → ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))),
      (∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖) →
      ∀ θ : ℝ≥0∞, (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n) ≤ A * eLpNorm F 2 (empiricalMeasure y) + B * θ)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    ∫⁻ y, empModulus P 𝓖 δ y ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * (A * eLpNorm F 2 P + B * (ENNReal.ofReal δ +
        ((∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)) / ENNReal.ofReal δ +
          ENNReal.ofReal δ) / 2)) := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set ρ := rademacherMeasure n
  set 𝓗 := closeDiffs P 𝓖 δ
  have hmemL2 : ∀ f ∈ 𝓖, MemLp f 2 P := fun f hf =>
    hF2.of_le (h𝓖m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f hf z).trans (le_abs_self _))
  have hmem : ∀ f ∈ 𝓖, ∀ g ∈ 𝓖, MemLp (f - g) 2 P := fun f hf g hg =>
    (hmemL2 f hf).sub (hmemL2 g hg)
  have h𝓗m : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h𝓖m _ hp.1).sub (h𝓖m _ hp.2.1)
  have h𝓗i : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hmem _ hp.1 _ hp.2.1).integrable one_le_two
  have h𝓗c := closeDiffs_countable P h𝓖c δ
  have hsym := outerLIntegral_empiricalSup_le P h𝓗m h𝓗i n
  have hsymm : Measurable (symmetrizedSup 𝓗 n) := measurable_symmetrizedSup h𝓗c h𝓗m n
  set c := ENNReal.ofReal δ
  set D := fun y : Fin n → 𝒳 => sqDev P 𝓖 y
  set N := fun y : Fin n → 𝒳 => eLpNorm F 2 (empiricalMeasure y)
  have hDm : Measurable D := measurable_sqDev P h𝓖c h𝓖m n
  have hNm : Measurable N := measurable_eLpNorm_empiricalMeasure hFm n
  calc ∫⁻ y, empModulus P 𝓖 δ y ∂Pn
      ≤ ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * empiricalSup P 𝓗 n y ∂Pn :=
        lintegral_mono fun y => empModulus_le P 𝓖 δ y
    _ = ENNReal.ofReal (Real.sqrt n) * ∫⁻ y, empiricalSup P 𝓗 n y ∂Pn :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt n) * (2 * outerLIntegral (Pn.prod ρ) (symmetrizedSup 𝓗 n)) :=
        mul_le_mul_of_nonneg_left ((lintegral_le_outerLIntegral _ _).trans hsym) zero_le
    _ = 2 * ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * ∫⁻ e, symmetrizedSup 𝓗 n (y, e) ∂ρ ∂Pn := by
        rw [outerLIntegral_of_measurable hsymm, lintegral_prod _ hsymm.aemeasurable,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ 2 * ∫⁻ y, (A * N y + B * (c + (D y / c + c) / 2)) ∂Pn := by
        gcongr with y
        exact ofReal_sqrt_mul_lintegral_closeDiffs_le hmem hn y (hper y hn) hδ
    _ = 2 * (A * ∫⁻ y, N y ∂Pn + B * (c + ((∫⁻ y, D y ∂Pn) / c + c) / 2)) := by
        have hpt : ∀ y, A * N y + B * (c + (D y / c + c) / 2) =
            (B * c + B * (c * 2⁻¹)) + B * (c⁻¹ * 2⁻¹) * D y + A * N y := by
          intro y
          simp only [div_eq_mul_inv]
          ring
        rw [lintegral_congr hpt, lintegral_add_right _ (hNm.const_mul _),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hDm, lintegral_const_mul _ hNm]
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := by
        gcongr
        exact lintegral_eLpNorm_empiricalMeasure_le P hFm hn

/-! ### The uniform law of large numbers for the squared differences -/

/-- **The conditional bound for the truncated squared differences under uniform entropy** (proof
of Theorem 2.5.2, p. 193: the covering numbers of `𝓕²_∞` in `L₁(ℙₙ)` are bounded by those of
`𝓕_∞` in `L₂(ℙₙ)`; here in `L₂(ℙₙ)` through the Lipschitz map `sqTruncVec`): at a sample `y` of
size `n ≥ 1`, for a class `𝓖` with envelope `F` and `M > 0`,
`E_ε ‖ℙₙ°‖_{trunc} ≤ n^{-1/2} K · 2 · 16 M · J(1, 𝓖 | F) ‖F‖ₙ`, with `K = rademacherConst`. The
truncated class is `{(f − g)² 1{F ≤ M} : f, g ∈ 𝓖}` (`sqTruncClass`); the factor `2` comes from
`ψ₂⁻¹(m²) ≤ 2 ψ₂⁻¹(m)`. -/
theorem lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy {𝓖 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hFm : Measurable F) (h𝓖m : ∀ f ∈ 𝓖, Measurable f)
    (h𝓖F : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) :
    ∫⁻ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ∂(rademacherMeasure n) ≤
      ENNReal.ofReal (Real.sqrt n)⁻¹ * (rademacherConst * (2 * ENNReal.ofReal (16 * M) *
        uniformEntropyIntegral 𝓖 F 1 * eLpNorm F 2 (empiricalMeasure y))) := by
  rcases 𝓖.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [symmetrizedSup, sqTruncClass]
  set Q := empiricalMeasure y with hQ
  set ν := eLpNorm F 2 Q with hνdef
  set S := evalVec y '' 𝓖 with hS
  set Φ := sqTruncVec y F M with hΦ
  set B := image2 Φ S S with hB
  set Y : (Fin n → Bool) → ℝ≥0∞ := fun e => ⨆ b ∈ B, ‖∑ i, boolSign (e i) * b i‖ₑ with hY
  have hpt : ∀ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ≤
      ENNReal.ofReal (Real.sqrt n)⁻¹ * Y e := by
    intro e
    simp only [symmetrizedSup, sqTruncClass]
    rw [iSup_image2]
    refine iSup₂_le fun f hf => iSup₂_le fun g hg => ?_
    rw [mul_sum_boolSign_sqTrunc hn, enorm_mul,
      Real.enorm_eq_ofReal (inv_nonneg.2 (Real.sqrt_nonneg _))]
    gcongr
    exact le_iSup₂_of_le (f := fun b (_ : b ∈ B) => ‖∑ i, boolSign (e i) * b i‖ₑ)
      (Φ (evalVec y f) (evalVec y g))
      (mem_image2_of_mem (mem_image_of_mem _ hf) (mem_image_of_mem _ hg)) le_rfl
  have hYint : ∫⁻ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ∂(rademacherMeasure n) ≤
      ENNReal.ofReal (Real.sqrt n)⁻¹ * ∫⁻ e, Y e ∂(rademacherMeasure n) :=
    (lintegral_mono hpt).trans_eq (lintegral_const_mul _ (measurable_of_countable _))
  refine hYint.trans (mul_le_mul_right ?_ _)
  have hνt : ν ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hnorm : ∀ f ∈ 𝓖, ‖evalVec y f‖ₑ ≤ ν := fun f hf => by
    rw [enorm_evalVec y (h𝓖m f hf)]
    exact eLpNorm_mono_real (h𝓖m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact h𝓖F f hf z
  have hSdist : ∀ p ∈ S, ∀ q ∈ S, edist p q ≤ 2 * ν := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    calc edist (evalVec y f) (evalVec y g)
        ≤ edist (evalVec y f) 0 + edist 0 (evalVec y g) := edist_triangle _ _ _
      _ = ‖evalVec y f‖ₑ + ‖evalVec y g‖ₑ := by rw [edist_zero_right, edist_zero_left]; rfl
      _ ≤ ν + ν := add_le_add (hnorm f hf) (hnorm g hg)
      _ = 2 * ν := (two_mul ν).symm
  rcases eq_or_ne ν 0 with hν0 | hν0
  · -- every sample vector vanishes
    have hz : ∀ e, Y e = 0 := by
      intro e
      refine le_antisymm (iSup₂_le fun b hb => ?_) bot_le
      obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩ := hb
      have h1 : evalVec y f = 0 :=
        enorm_eq_zero.1 (le_antisymm ((hnorm f hf).trans hν0.le) bot_le)
      have h2 : evalVec y g = 0 :=
        enorm_eq_zero.1 (le_antisymm ((hnorm g hg).trans hν0.le) bot_le)
      rw [h1, h2, hΦ, sqTruncVec_self]
      simp
    rw [lintegral_congr hz, lintegral_zero]
    exact bot_le
  set c := ν.toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos hν0 hνt
  have hνc : ν = ENNReal.ofReal c := (ENNReal.ofReal_toReal hνt).symm
  set θ : ℝ≥0 := (16 * M * c).toNNReal with hθdef
  have hθreal : (θ : ℝ) = 16 * M * c := Real.coe_toNNReal _ (by positivity)
  have hθpos : 0 < θ := Real.toNNReal_pos.2 (by positivity)
  have hLip : ∀ p ∈ S, ∀ q ∈ S, ∀ p' ∈ S, ∀ q' ∈ S,
      edist (Φ p q) (Φ p' q') ≤ ((4 * M).toNNReal : ℝ≥0∞) * (edist p p' + edist q q') := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ _ ⟨f', hf', rfl⟩ _ ⟨g', hg', rfl⟩
    exact edist_sqTruncVec_le hn y hFm hM.le (h𝓖m f hf) (h𝓖m g hg) (h𝓖m f' hf')
      (h𝓖m g' hg') (h𝓖F f hf) (h𝓖F g hg) (h𝓖F f' hf') (h𝓖F g' hg')
  have hdiam : ediam B ≤ θ := by
    refine ediam_le fun b hb b' hb' => ?_
    obtain ⟨p, hp, q, hq, rfl⟩ := hb
    obtain ⟨p', hp', q', hq', rfl⟩ := hb'
    calc edist (Φ p q) (Φ p' q')
        ≤ ENNReal.ofReal (4 * M) * (edist p p' + edist q q') := hLip p hp q hq p' hp' q' hq'
      _ ≤ ENNReal.ofReal (4 * M) * (2 * ν + 2 * ν) := by
          gcongr
          · exact hSdist p hp p' hp'
          · exact hSdist q hq q' hq'
      _ = ENNReal.ofReal (4 * M) * ENNReal.ofReal (4 * c) := by
          rw [hνc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
          ring
      _ = θ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          show ENNReal.ofReal _ = ENNReal.ofReal (16 * M * c)
          congr 1
          ring
  have hb₀ : Φ (evalVec y f₀) (evalVec y f₀) ∈ B :=
    mem_image2_of_mem (mem_image_of_mem _ hf₀) (mem_image_of_mem _ hf₀)
  have hR := rademacherConst_spec n B θ hθpos hdiam _ hb₀
  rw [hΦ, sqTruncVec_self, enorm_zero, zero_add] at hR
  have hcov : coveringIntegral (psiExp 2) B θ ≤
      ENNReal.ofReal (16 * M) * ν * (2 * uniformEntropyIntegral 𝓖 F 1) := by
    unfold coveringIntegral
    have hθ1 : ((θ : ℝ≥0) : ℝ) = (16 * M * c) * 1 := by rw [hθreal, mul_one]
    rw [hθ1, setLIntegral_Ioc_mul_left (by positivity),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 16 * M), hcdef, ENNReal.ofReal_toReal hνt]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ u in Ioc (0 : ℝ) 1, youngInv (psiExp 2) (packingNumber (16 * M * c * u).toNNReal B)
        ≤ ∫⁻ u in Ioc (0 : ℝ) 1, 2 * youngInv (psiExp 2)
            (lpPackingNumber 2 Q ((u * c).toNNReal : ℝ≥0∞) 𝓖) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
          have h1 : packingNumber (16 * M * c * u).toNNReal B ≤
              packingNumber (u * c).toNNReal S ^ 2 := by
            refine packingNumber_image2_le_of_mul_le hLip ?_
            rw [← NNReal.coe_le_coe]
            push_cast
            have e1 : ((4 * M).toNNReal : ℝ) = 4 * M := Real.coe_toNNReal _ (by linarith)
            have e2 : ((u * c).toNNReal : ℝ) = u * c :=
              Real.coe_toNNReal _ (mul_nonneg hu.1.le hc.le)
            have e3 : ((16 * M * c * u).toNNReal : ℝ) = 16 * M * c * u :=
              Real.coe_toNNReal _ (mul_nonneg (by positivity) hu.1.le)
            rw [e1, e2, e3]
            exact le_of_eq (by ring)
          have h2 : packingNumber (u * c).toNNReal S ≤
              lpPackingNumber 2 Q ((u * c).toNNReal : ℝ≥0∞) 𝓖 :=
            packingNumber_image_evalVec_le y h𝓖m _
          calc youngInv (psiExp 2) (packingNumber (16 * M * c * u).toNNReal B)
              ≤ youngInv (psiExp 2) ((packingNumber (u * c).toNNReal S : ℝ≥0∞) ^ 2) :=
                youngInv_mono _ (by rw [← ENat.toENNReal_pow]; exact ENat.toENNReal_le.2 h1)
            _ ≤ 2 * youngInv (psiExp 2) (packingNumber (u * c).toNNReal S) :=
                youngInv_psiExp_two_sq_le _
            _ ≤ _ := mul_le_mul_right (youngInv_mono _ (ENat.toENNReal_le.2 h2)) _
      _ = 2 * sampleEntropyIntegral 𝓖 F y 1 := by
          rw [lintegral_const_mul' _ _ (by norm_num)]
          rfl
      _ ≤ 2 * uniformEntropyIntegral 𝓖 F 1 :=
          mul_le_mul_right (sampleEntropyIntegral_le_uniform 𝓖 F y hν0 1) _
  calc ∫⁻ e, Y e ∂(rademacherMeasure n) ≤ rademacherConst * coveringIntegral (psiExp 2) B θ := hR
    _ ≤ rademacherConst * (ENNReal.ofReal (16 * M) * ν * (2 * uniformEntropyIntegral 𝓖 F 1)) :=
        mul_le_mul_right hcov _
    _ = _ := by ring

/-- `‖F‖ₙ ≤ 1 + ℙₙ(F + 1)²` for `F ≥ 0`. -/
theorem eLpNorm_empiricalMeasure_le_one_add {n : ℕ} (y : Fin n → 𝒳) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) :
    eLpNorm F 2 (empiricalMeasure y) ≤
      1 + (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2) := by
  rw [eLpNorm_empiricalMeasure_eq y hFm]
  set s := (n : ℝ≥0∞)⁻¹ * ∑ i, ‖F (y i)‖ₑ ^ (2 : ℝ)
  have hs : s ≤ (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2) := by
    show (n : ℝ≥0∞)⁻¹ * ∑ i, ‖F (y i)‖ₑ ^ (2 : ℝ) ≤ _
    gcongr with i
    rw [Real.enorm_eq_ofReal (hF0 _), ENNReal.ofReal_rpow_of_nonneg (hF0 _) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]
    nlinarith [hF0 (y i)]
  refine le_trans ?_ (add_le_add le_rfl hs)
  rcases le_total s 1 with h | h
  · exact (ENNReal.rpow_le_one h (by norm_num)).trans le_self_add
  · calc s ^ (1 / 2 : ℝ) ≤ s ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h (by norm_num)
      _ = s := ENNReal.rpow_one s
      _ ≤ 1 + s := le_add_self

/-- **Uniform law of large numbers for squared differences under uniform entropy** (proof of
Theorem 2.5.2, p. 193, where it is obtained from Theorem 2.4.3): for a countable class `𝓖` of
measurable functions with measurable envelope `F ≥ 0`, `P F² < ∞` and `J(1, 𝓖 | F) < ∞`,
`E sup_{f, g ∈ 𝓖} |ℙₙ(f − g)² − P(f − g)²| → 0`. The proof is that of
`tendsto_lintegral_sup_sq_sub` (truncation, symmetrization, the covering integral at a fixed
sample) with the entropy bound `lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy` in place
of the VC bound. Only finiteness of `J(1)` (supremum over samples outside the integral) is used
here; the book needs only that the entropy at each fixed level is bounded. -/
theorem tendsto_lintegral_sqDev_of_uniformEntropy (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (h𝓖F : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 P) (hJ : uniformEntropyIntegral 𝓖 F 1 ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < ε / 2 / 2 := ENNReal.half_pos hε2.ne'
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.1 (tendsto_lintegral_sqTail P hFm hF2))
    (ε / 2 / 2) hε4).exists
  set M : ℝ := (m : ℝ) + 1 with hM_def
  have hM : 0 < M := by positivity
  set C' : ℝ≥0∞ := rademacherConst * (2 * ENNReal.ofReal (16 * M) *
    uniformEntropyIntegral 𝓖 F 1) with hC'
  have hC'fin : C' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hJ)
  have hG2 : MemLp (fun z => F z + 1) 2 P := hF2.add (memLp_const 1)
  have hGfin : ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P ≠ ⊤ :=
    hG2.integrable_sq.lintegral_lt_top.ne
  set C := C' + C' * ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P with hC_def
  have hCfin : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC'fin, ENNReal.mul_ne_top hC'fin hGfin⟩
  have hrate : Tendsto (fun n : ℕ => 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ * C)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h1 (Or.inr hCfin))
      (a := 2) (Or.inr ENNReal.ofNat_ne_top)
    simpa using h2
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hrate) (ε / 2) hε2, eventually_gt_atTop 0]
    with n hn1 hn
  have hCy : ∀ y : Fin n → 𝒳,
      ∫⁻ e, symmetrizedSup (sqTruncClass 𝓖 F M) n (y, e) ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C' + C' * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) := by
    intro y
    calc _ ≤ _ := lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy hFm h𝓖m h𝓖F hM hn y
      _ = ENNReal.ofReal (Real.sqrt n)⁻¹ * (C' * eLpNorm F 2 (empiricalMeasure y)) := by
          rw [hC']; ring
      _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (C' * (1 + (n : ℝ≥0∞)⁻¹ *
            ∑ i, ENNReal.ofReal ((F (y i) + 1) ^ 2))) := by
          gcongr
          exact eLpNorm_empiricalMeasure_le_one_add y hFm hF0
      _ = _ := by ring
  calc ∫⁻ y, sqDev P 𝓖 y ∂(Measure.pi fun _ : Fin n => P)
      ≤ 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ * C) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P :=
        lintegral_sup_sq_sub_le P h𝓖c h𝓖m hFm hF2 h𝓖F hn hCy
    _ ≤ ε / 2 + 2 * (ε / 2 / 2) := by gcongr
    _ = ε := by rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.add_halves]

/-! ### Asymptotic equicontinuity for a countable class -/

/-- **Asymptotic equicontinuity of a countable class with small uniform entropy integral**
(proof of Theorem 2.5.2, pp. 192–193, on the product space): let `𝓖` be a countable class of
measurable functions with measurable envelope `F ≥ 0`, `P F² < ∞`, and
`J(τ, 𝓖 | F) → 0` as `τ ↓ 0`. Then for every `x > 0` and `η > 0` there is `δ > 0` such that
eventually `Pⁿ(sup_{f, g ∈ 𝓖, ‖f − g‖_{P,2} < δ} |𝔾ₙ(f − g)| > x) ≤ η`.

Proof: Markov's inequality and `lintegral_empModulus_le_of_affine` with the per-sample bound
`exists_lintegral_rademacher_pairs_le_uniformEntropy`; `τ` is chosen first (so that
`2 K J(τ) ‖F‖_{P,2}` is small), then `δ`, then `n` through the uniform law of large numbers
`tendsto_lintegral_sqDev_of_uniformEntropy`. -/
theorem eventually_measure_empModulus_le_of_uniformEntropy {P : Measure 𝒳}
    [IsProbabilityMeasure P] {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    (hJ : Tendsto (uniformEntropyIntegral 𝓖 F) (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal x < empModulus P 𝓖 δ y} ≤ η := by
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n => hηt ▸ le_top⟩
  set ε : ℝ≥0∞ := η * ENNReal.ofReal x with hε
  have hε0 : 0 < ε := ENNReal.mul_pos hη.ne' (ENNReal.ofReal_pos.2 hx).ne'
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε0.ne' (by norm_num)
  have hFt : eLpNorm F 2 P ≠ ⊤ := hF2.eLpNorm_ne_top
  have hULLN := tendsto_lintegral_sqDev_of_uniformEntropy P h𝓖c h𝓖m hFm hF0 hF hF2
    (uniformEntropyIntegral_ne_top_of_tendsto hJ 1)
  obtain ⟨K, hK⟩ := exists_lintegral_rademacher_pairs_le_uniformEntropy (𝒳 := 𝒳)
  -- the choice of `τ`
  have h1 : Tendsto (fun τ => 2 * ((K : ℝ≥0∞) * uniformEntropyIntegral 𝓖 F τ) *
      eLpNorm F 2 P) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := eLpNorm F 2 P) (ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) hJ (Or.inr ENNReal.coe_ne_top))
      (Or.inr ENNReal.ofNat_ne_top)) (Or.inr hFt)
    simpa using this
  obtain ⟨τ, hτε, hτ01⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h1) (ε / 3) hε3).and (Ioo_mem_nhdsGT one_pos)).exists
  have hτ : 0 < τ := hτ01.1
  have hJ2 : uniformEntropyIntegral 𝓖 F 2 ≠ ⊤ := uniformEntropyIntegral_ne_top_of_tendsto hJ 2
  set B : ℝ≥0∞ := K * uniformEntropyIntegral 𝓖 F 2 * (ENNReal.ofReal τ)⁻¹ with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hJ2)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hτ).ne')
  have hper : ∀ {n : ℕ} (y : Fin n → 𝒳), 0 < n → ∀ (S : Set ((𝒳 → ℝ) × (𝒳 → ℝ))),
      (∀ p ∈ S, p.1 ∈ 𝓖 ∧ p.2 ∈ 𝓖) →
      ∀ θ : ℝ≥0∞, (∀ p ∈ S, edist (evalVec y p.1) (evalVec y p.2) ≤ θ) →
      ∫⁻ e, ⨆ p ∈ S, ‖∑ i, boolSign (e i) * (evalVec y p.1 i - evalVec y p.2 i)‖ₑ
          ∂(rademacherMeasure n) ≤
        (K * uniformEntropyIntegral 𝓖 F τ) * eLpNorm F 2 (empiricalMeasure y) + B * θ :=
    fun y _ S hS θ hθ => (hK y 𝓖 F hFm h𝓖m hF S hS θ hθ hτ (by linarith [hτ01.2])).trans
      (le_of_eq (by rw [hB]; simp only [div_eq_mul_inv]; ring))
  -- the choice of `δ`
  have h2 : Tendsto (fun δ : ℝ => 2 * (B * (ENNReal.ofReal δ + ENNReal.ofReal δ / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hδ0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := B)
      (hδ0.add (ENNReal.Tendsto.div_const (b := 2) hδ0 (Or.inr two_ne_zero))) (Or.inr hBt))
      (Or.inr ENNReal.ofNat_ne_top)
    simpa using this
  obtain ⟨δ, hδε, hδ0⟩ :=
    (((ENNReal.tendsto_nhds_zero.1 h2) (ε / 3) hε3).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ0
  refine ⟨δ, hδ, ?_⟩
  -- the choice of `n`
  have h3 : Tendsto (fun n : ℕ => 2 * (B * ((∫⁻ y, sqDev P 𝓖 y
      ∂(Measure.pi fun _ : Fin n => P)) / ENNReal.ofReal δ / 2))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := B)
      (ENNReal.Tendsto.div_const (b := 2) (ENNReal.Tendsto.div_const (b := ENNReal.ofReal δ)
        hULLN (Or.inr (ENNReal.ofReal_pos.2 hδ).ne')) (Or.inr two_ne_zero)) (Or.inr hBt))
      (Or.inr ENNReal.ofNat_ne_top)
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h3) (ε / 3) hε3, eventually_gt_atTop 0]
    with n hn hn0
  set Pn := Measure.pi fun _ : Fin n => P
  set E := ∫⁻ y, sqDev P 𝓖 y ∂Pn
  have hint : ∫⁻ y, empModulus P 𝓖 δ y ∂Pn ≤ ε := by
    calc ∫⁻ y, empModulus P 𝓖 δ y ∂Pn
        ≤ 2 * ((K * uniformEntropyIntegral 𝓖 F τ) * eLpNorm F 2 P + B * (ENNReal.ofReal δ +
            (E / ENNReal.ofReal δ + ENNReal.ofReal δ) / 2)) :=
          lintegral_empModulus_le_of_affine h𝓖c h𝓖m hFm hF hF2 hper hδ hn0
      _ = 2 * ((K : ℝ≥0∞) * uniformEntropyIntegral 𝓖 F τ) * eLpNorm F 2 P +
            2 * (B * (ENNReal.ofReal δ + ENNReal.ofReal δ / 2)) +
            2 * (B * (E / ENNReal.ofReal δ / 2)) := by
          rw [ENNReal.add_div]
          ring
      _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hτε hδε) hn
      _ = ε := ENNReal.add_thirds ε
  -- Markov's inequality
  have hZm := measurable_empModulus P h𝓖c h𝓖m δ n
  calc Pn {y | ENNReal.ofReal x < empModulus P 𝓖 δ y}
      ≤ Pn {y | ENNReal.ofReal x ≤ empModulus P 𝓖 δ y} :=
        measure_mono fun y (hy : ENNReal.ofReal x < empModulus P 𝓖 δ y) =>
          show ENNReal.ofReal x ≤ empModulus P 𝓖 δ y from hy.le
    _ ≤ (∫⁻ y, empModulus P 𝓖 δ y ∂Pn) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hZm.aemeasurable (ENNReal.ofReal_pos.2 hx).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ε / ENNReal.ofReal x := by gcongr
    _ = η := ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top

/-! ### Total boundedness -/

/-- The `L₂(P)` distance is at most the `L₂(ℙₙ)` distance of the sample vectors plus the square
root of the deviation `|ℙₙ(f − g)² − P(f − g)²|` (the comparison on p. 194). -/
theorem eLpNorm_sub_le_edist_evalVec_add {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}
    (y : Fin n → 𝒳) {f g : 𝒳 → ℝ} (hfg : MemLp (f - g) 2 P) :
    eLpNorm (f - g) 2 P ≤ edist (evalVec y f) (evalVec y g) +
      ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ ^ (1 / 2 : ℝ) := by
  set m := (n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2
  set I := ∫ z, (f z - g z) ^ 2 ∂P
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have hI' : ∫ z, |f z - g z| ^ (2 : ℝ) ∂P = I := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Real.rpow_two, sq_abs]
  have hE : eLpNorm (f - g) 2 P = ENNReal.ofReal (Real.sqrt I) := by
    rw [hfg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat]
    rw [hI', Real.sqrt_eq_rpow, one_div]
  have hdist : dist (evalVec y f) (evalVec y g) = Real.sqrt m := by
    rw [EuclideanSpace.dist_eq]
    congr 1
    simp only [evalVec_apply, Real.dist_eq, sq_abs, m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      exact (Fin.elim0 i)
    rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hm : I ≤ m + |m - I| := by
    have := neg_abs_le (m - I)
    linarith
  have hsqrt : Real.sqrt I ≤ Real.sqrt m + Real.sqrt |m - I| := by
    have hm0 : 0 ≤ m := by
      have : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
      rw [← hdist] at this
      positivity
    calc Real.sqrt I ≤ Real.sqrt (m + |m - I|) := Real.sqrt_le_sqrt hm
      _ ≤ Real.sqrt m + Real.sqrt |m - I| := sqrt_add_le_add_sqrt hm0 (abs_nonneg _)
  rw [hE, edist_dist, hdist]
  calc ENNReal.ofReal (Real.sqrt I) ≤ ENNReal.ofReal (Real.sqrt m + Real.sqrt |m - I|) :=
        ENNReal.ofReal_le_ofReal hsqrt
    _ = ENNReal.ofReal (Real.sqrt m) + ‖m - I‖ₑ ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.enorm_eq_ofReal_abs]

/-- A finite net at a fixed sample: if `J(1, 𝓖 | F) < ∞`, then for every `r > 0` there is a
finite `S ⊆ 𝓖` whose sample vectors form an `r`-net of those of `𝓖` (in `L₂(ℙₙ)`). -/
theorem exists_finset_edist_evalVec_le {n : ℕ} (y : Fin n → 𝒳) {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z) (hJ : uniformEntropyIntegral 𝓖 F 1 ≠ ⊤) {r : ℝ}
    (hr : 0 < r) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, edist (evalVec y f) (evalVec y g) ≤ ENNReal.ofReal r := by
  classical
  set Q := empiricalMeasure y with hQ
  set ν := eLpNorm F 2 Q with hνdef
  have hνt : ν ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hnorm : ∀ f ∈ 𝓖, ‖evalVec y f‖ₑ ≤ ν := fun f hf => by
    rw [enorm_evalVec y (h𝓖m f hf)]
    exact eLpNorm_mono_real (h𝓖m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact hF f hf z
  rcases eq_or_ne ν 0 with hν0 | hν0
  · rcases 𝓖.eq_empty_or_nonempty with h | ⟨f₀, hf₀⟩
    · exact ⟨∅, by simp, fun f hf => by simp [h] at hf⟩
    refine ⟨{f₀}, by simpa using hf₀, fun f hf => ⟨f₀, Finset.mem_singleton_self _, ?_⟩⟩
    have h1 : evalVec y f = 0 :=
      enorm_eq_zero.1 (le_antisymm ((hnorm f hf).trans hν0.le) bot_le)
    have h2 : evalVec y f₀ = 0 :=
      enorm_eq_zero.1 (le_antisymm ((hnorm f₀ hf₀).trans hν0.le) bot_le)
    rw [h1, h2, edist_self]
    exact bot_le
  have hJy : sampleEntropyIntegral 𝓖 F y 1 ≠ ⊤ :=
    ne_top_of_le_ne_top hJ (sampleEntropyIntegral_le_uniform 𝓖 F y hν0 1)
  set c := ν.toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos hν0 hνt
  set u := min 1 (r / c) with hu
  have hu0 : 0 < u := lt_min one_pos (div_pos hr hc)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hfin : lpPackingNumber 2 Q ((u * c).toNNReal : ℝ≥0∞) 𝓖 ≠ ⊤ := by
    intro htop
    apply hJy
    refine eq_top_iff.2 ?_
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioc (0 : ℝ) u, (⊤ : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ENNReal.top_mul (ENNReal.ofReal_pos.2 hu0).ne']
      _ ≤ ∫⁻ v in Ioc (0 : ℝ) u, youngInv (psiExp 2)
            (lpPackingNumber 2 Q ((v * c).toNNReal : ℝ≥0∞) 𝓖) := by
          refine setLIntegral_mono' measurableSet_Ioc fun v hv => ?_
          refine le_trans ?_ (antitone_sampleEntropyIntegrand 𝓖 F y hv.2)
          have htop' : lpPackingNumber 2 (empiricalMeasure y)
              (((u * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞)) 𝓖 = ⊤ := htop
          dsimp only
          rw [htop']
          simp
      _ ≤ sampleEntropyIntegral 𝓖 F y 1 := lintegral_mono_set (Ioc_subset_Ioc_right hu1)
  obtain ⟨S, hS, hnet⟩ := exists_finite_net_of_lpPackingNumber_ne_top hfin
  refine ⟨S, hS, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hnet f hf
  refine ⟨g, hg, ?_⟩
  rw [edist_evalVec y (h𝓖m f hf) (h𝓖m g (hS hg))]
  refine hfg.trans ?_
  show ENNReal.ofReal (u * c) ≤ ENNReal.ofReal r
  refine ENNReal.ofReal_le_ofReal ?_
  calc u * c ≤ (r / c) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
    _ = r := div_mul_cancel₀ r hc.ne'

/-- **Total boundedness of a countable class with finite uniform entropy integral** (last
paragraph of the proof of Theorem 2.5.2, p. 194): for a countable class `𝓖` of measurable
functions with measurable envelope `F ≥ 0`, `P F² < ∞` and `J(1, 𝓖 | F) < ∞`, for every `ε > 0`
there is a finite `ε`-net of `𝓖` in `L₂(P)` consisting of members of `𝓖`. As in the book, a
sample `y` with `sup_{f,g} |(ℙₙ − P)(f − g)²|` small is taken from the uniform law of large
numbers, and a net in `L₂(ℙₙ)` (finite because the entropy integral at `y` is finite) is a net in
`L₂(P)`. -/
theorem exists_finite_net_of_uniformEntropy_countable {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ F z)
    (hF2 : MemLp F 2 P) (hJ : uniformEntropyIntegral 𝓖 F 1 ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓖 ∧
      ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε := by
  set r := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  have hU := tendsto_lintegral_sqDev_of_uniformEntropy P h𝓖c h𝓖m hFm hF0 hF hF2 hJ
  obtain ⟨n, hn, -⟩ := ((hU.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (pow_pos hr0 2)))).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨y, hy⟩ := exists_le_lintegral (μ := Measure.pi fun _ : Fin n => P)
    (measurable_sqDev P h𝓖c h𝓖m n).aemeasurable
  have hyD : sqDev P 𝓖 y < ENNReal.ofReal (r ^ 2) := hy.trans_lt hn
  have hmemL2 : ∀ f ∈ 𝓖, MemLp f 2 P := fun f hf =>
    hF2.of_le (h𝓖m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f hf z).trans (le_abs_self _))
  obtain ⟨S, hS, hnet⟩ := exists_finset_edist_evalVec_le y h𝓖m hFm hF hJ hr0
  refine ⟨S, hS, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hnet f hf
  refine ⟨g, hg, ?_⟩
  have hD : ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ ≤
      sqDev P 𝓖 y := by
    unfold sqDev
    exact le_iSup₂_of_le f hf (le_iSup₂_of_le g (hS hg) le_rfl)
  calc eLpNorm (f - g) 2 P
      ≤ edist (evalVec y f) (evalVec y g) +
        ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ ^ (1 / 2 : ℝ) :=
        eLpNorm_sub_le_edist_evalVec_add y ((hmemL2 f hf).sub (hmemL2 g (hS hg)))
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal (r ^ 2) ^ (1 / 2 : ℝ) :=
        add_le_add hfg (ENNReal.rpow_le_rpow (hD.trans hyD.le) (by norm_num))
    _ = ENNReal.ofReal (2 * r) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hr0.le, ← ENNReal.ofReal_add hr0.le hr0.le, two_mul]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by rw [hr]; linarith)

/-- **Total boundedness in `L₂(P)` under uniform entropy** (proof of Theorem 2.5.2, p. 194), for
a class `𝓕` with a pointwise separable (in particular `L₂(P)`-dense) countable subclass `𝓖`:
for every `ε > 0` there is a finite `ε`-net of `𝓕` in `L₂(P)` inside `𝓕`. Only
`J(1, 𝓕 | F) < ∞` is needed. -/
theorem exists_finite_net_of_uniformEntropy {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    (hJ : uniformEntropyIntegral 𝓕 F 1 ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε := by
  obtain ⟨h𝓖𝓕, h𝓖c, hnull⟩ := hsep
  have hJ𝓖 : uniformEntropyIntegral 𝓖 (fun z => |F z|) 1 ≠ ⊤ := by
    rw [uniformEntropyIntegral_abs 𝓖 hFm]
    exact ne_top_of_le_ne_top hJ (uniformEntropyIntegral_mono_set h𝓖𝓕 F 1)
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨S, hS, hnet⟩ := exists_finite_net_of_uniformEntropy_countable h𝓖c
    (fun f hf => h𝓕m f (h𝓖𝓕 hf)) (continuous_abs.measurable.comp hFm) (fun z => abs_nonneg _)
    (fun f hf z => (hF f (h𝓖𝓕 hf) z).trans (le_abs_self _)) hF2.abs hJ𝓖 hε2
  refine ⟨S, hS.trans h𝓖𝓕, fun f hf => ?_⟩
  -- `𝓖` is dense in `𝓕` for `L₂(P)`
  obtain ⟨N, hN0, hN⟩ := hnull 0
  obtain ⟨y, hy⟩ : ∃ y : Fin 0 → 𝒳, y ∉ N := by
    by_contra h
    push Not at h
    have hNu : N = univ := eq_univ_of_forall h
    rw [hNu, measure_univ] at hN0
    exact one_ne_zero hN0
  obtain ⟨a, ha𝓖, haL, -⟩ := hN y hy f hf
  obtain ⟨m, hm⟩ := (haL.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε2))).exists
  obtain ⟨g, hgS, hg⟩ := hnet (a m) (ha𝓖 m)
  refine ⟨g, hgS, ?_⟩
  calc eLpNorm (f - g) 2 P = eLpNorm ((f - a m) + (a m - g)) 2 P := by
        congr 1; abel
    _ ≤ eLpNorm (f - a m) 2 P + eLpNorm (a m - g) 2 P := eLpNorm_add_le one_le_two
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [eLpNorm_sub_comm]
        exact ENNReal.add_lt_add hm hg
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

/-! ### Theorem 2.5.2 -/

/-- **Asymptotic equicontinuity under uniform entropy** (the asymptotic-equicontinuity part of
the proof of Theorem 2.5.2 of van der Vaart and Wellner 2023, p. 192, proof pp. 192–193), for
an i.i.d. sequence on a general probability space: if `𝓕` is a class of measurable functions
with measurable envelope `F`, `P F² < ∞`, `J(τ, 𝓕 | F) → 0` as `τ ↓ 0`, and `𝓕` is pointwise
separable, then for every `x > 0` and `η > 0` there is `δ > 0` such that, for all large `n`,
`μ*(∃ f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ, |𝔾ₙ(f − g)| > x) ≤ η`, where `P = μ ∘ X₀⁻¹`. -/
theorem eventually_measure_empProc_le_of_uniformEntropy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 (μ.map (X 0)))
    (hJ : Tendsto (uniformEntropyIntegral 𝓕 F) (𝓝[>] 0) (𝓝 0))
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable (μ.map (X 0)) 𝓕 𝓖)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η := by
  set P := μ.map (X 0)
  obtain ⟨h𝓖𝓕, h𝓖c, hnull⟩ := hsep
  have : IsProbabilityMeasure P := inferInstance
  have hF' : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ |F z| := fun f hf z => (hF f hf z).trans (le_abs_self _)
  have hF2' : MemLp (fun z => |F z|) 2 P := hF2.abs
  have hmem : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hF2.of_le (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hF' f hf z)
  have hJ𝓖 : Tendsto (uniformEntropyIntegral 𝓖 fun z => |F z|) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ (fun _ => zero_le)
      fun τ => ?_
    rw [uniformEntropyIntegral_abs 𝓖 hFm]
    exact uniformEntropyIntegral_mono_set h𝓖𝓕 F τ
  obtain ⟨δ, hδ, hev⟩ := eventually_measure_empModulus_le_of_uniformEntropy h𝓖c
    (fun f hf => h𝓕m f (h𝓖𝓕 hf)) (continuous_abs.measurable.comp hFm) (fun z => abs_nonneg _)
    (fun f hf => hF' f (h𝓖𝓕 hf)) hF2' hJ𝓖 hx hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨N, hN0, hN⟩ := hnull n
  set A := {y : Fin n → 𝒳 | ENNReal.ofReal x < empModulus P 𝓖 δ y}
  have hAN : (Measure.pi fun _ : Fin n => P) (A ∪ N) ≤ η :=
    (measure_union_le A N).trans (by rw [hN0, add_zero]; exact hn)
  refine le_trans (measure_mono ?_)
    ((measure_sample_preimage_le μ X hX hind hid n (A ∪ N)).trans hAN)
  rintro ω ⟨f, hf, g, hg, hfg, hxfg⟩
  by_cases hyN : (fun i : Fin n => X i ω) ∈ N
  · exact Or.inr hyN
  refine Or.inl ?_
  obtain ⟨f', hf', g', hg', hfg', hx'⟩ :=
    exists_mem_of_pointwiseSeparable h𝓖𝓕 hmem (hN _ hyN) hf hg hfg hxfg
  show ENNReal.ofReal x < empModulus P 𝓖 δ (fun i : Fin n => X i ω)
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le f' hf' (le_iSup₂_of_le g' hg' (le_iSup_of_le hfg'
    le_rfl)))
  rw [Real.enorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff (hx.trans hx')).2 hx'

/-- **Theorem 2.5.2** (van der Vaart and Wellner 2023, p. 192), `L₂(P)` form, in the library's
general version: a pointwise separable class `𝓕` of measurable functions with a measurable
envelope `F`, `P F² < ∞`, and uniform entropy integral `J(τ, 𝓕 | F) → 0` as `τ ↓ 0` satisfies
`IsDonskerL2`. See the module docstring for the relation of the hypotheses to the book's. -/
theorem isDonskerL2_of_uniformEntropy {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    (hJ : Tendsto (uniformEntropyIntegral 𝓕 F) (𝓝[>] 0) (𝓝 0)) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonskerL2 P 𝓕 := by
  have hmap := map_canonSample P 0
  refine ⟨fun f hf => hF2.of_le (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hF f hf z).trans (le_abs_self _)),
    fun ε hε => exists_finite_net_of_uniformEntropy hsep h𝓕m hFm hF hF2
      (uniformEntropyIntegral_ne_top_of_tendsto hJ 1) hε, fun x hx η hη => ?_⟩
  have := eventually_measure_empProc_le_of_uniformEntropy (canonLaw P) canonSample
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) h𝓕m hFm hF
    (by rw [hmap]; exact hF2) hJ (by rw [hmap]; exact hsep) hx hη
  rwa [hmap] at this

/-- **Theorem 2.5.2** (van der Vaart and Wellner 2023, p. 192), in the library's general version:
a nonempty pointwise separable class `𝓕` of measurable functions with a measurable envelope `F`,
`P F² < ∞`, and `J(τ, 𝓕 | F) → 0` as `τ ↓ 0` is `P`-Donsker. -/
theorem isDonsker_of_uniformEntropy {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    (hJ : Tendsto (uniformEntropyIntegral 𝓕 F) (𝓝[>] 0) (𝓝 0)) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonsker P 𝓕 :=
  (isDonskerL2_of_uniformEntropy h𝓕m hFm hF hF2 hJ hsep).isDonsker h𝓕m
    (hF2.integrable one_le_two) hF

/-! ### The book's uniform entropy condition (2.5.1) -/

/-- The integrand of the uniform entropy condition (2.5.1) (p. 192) with the supremum inside the
integral, in the library's packing / `ψ₂⁻¹` form:
`u ↦ sup_{ℙₙ : ‖F‖ₙ > 0} ψ₂⁻¹(D(u ‖F‖ₙ, 𝓕, L₂(ℙₙ)))`, the supremum over empirical measures of
samples of every size (as in `uniformEntropyIntegral`). -/
noncomputable def uniformEntropyIntegrand (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (y : Fin n → 𝒳) (_ : eLpNorm F 2 (empiricalMeasure y) ≠ 0),
    youngInv (psiExp 2) (lpPackingNumber 2 (empiricalMeasure y)
      ((u * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) 𝓕)

/-- `J(δ, 𝓕 | F) ≤ ∫₀^δ sup_Q (…) du`: the supremum may be moved inside the integral. -/
theorem uniformEntropyIntegral_le_lintegral_integrand (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (δ : ℝ) :
    uniformEntropyIntegral 𝓕 F δ ≤ ∫⁻ u in Ioc (0 : ℝ) δ, uniformEntropyIntegrand 𝓕 F u :=
  iSup_le fun n => iSup_le fun y => iSup_le fun hy => lintegral_mono fun _ =>
    le_iSup_of_le n (le_iSup_of_le y (le_iSup_of_le hy le_rfl))

/-- **The uniform entropy condition (2.5.1) in the library's packing form implies the hypothesis
of `isDonskerL2_of_uniformEntropy`** (p. 192; the passage from the book's covering-number form
is `EmpiricalProcess.tendsto_uniformEntropyIntegral_of_sourceInsideCovering`): if
`∫₀^{δ₀} sup_Q ψ₂⁻¹(D(u ‖F‖_Q, 𝓕, L₂(Q))) du < ∞`
for some `δ₀ > 0` (the supremum over empirical measures `Q` with `‖F‖_Q > 0`), then
`J(τ, 𝓕 | F) → 0` as `τ ↓ 0`. -/
theorem tendsto_uniformEntropyIntegral_of_integrand {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (h : ∫⁻ u in Ioc (0 : ℝ) δ₀, uniformEntropyIntegrand 𝓕 F u ≠ ⊤) :
    Tendsto (uniformEntropyIntegral 𝓕 F) (𝓝[>] 0) (𝓝 0) := by
  set μ := (volume : Measure ℝ).restrict (Ioc 0 δ₀) with hμ
  have hτ0 : Tendsto (fun τ : ℝ => ENNReal.ofReal τ) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun τ : ℝ => ∫⁻ u in Ioc (0 : ℝ) τ, uniformEntropyIntegrand 𝓕 F u ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_setLIntegral_zero h ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτ0 (fun _ => zero_le)
      fun τ => ?_
    calc μ (Ioc 0 τ) ≤ volume (Ioc (0 : ℝ) τ) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal τ := by rw [Real.volume_Ioc, sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with τ hτ
  refine (uniformEntropyIntegral_le_lintegral_integrand 𝓕 F τ).trans (le_of_eq ?_)
  rw [hμ, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 (Ioc_subset_Ioc_right hτ.2.le)]

/-! ### VC-subgraph classes -/

/-- **A uniform bound for the uniform entropy integral of a VC-subgraph class** (from Theorem
2.6.7 with the exponent of Problem 2.6.4, as in `uniformEntropyIntegral_lt_top_of_vcSubgraph`,
whose proof is followed): there are `a, b ≥ 0` depending only on `V` such that
`J(θ, 𝓕 | F) ≤ a θ + b √θ` for every class `𝓕` of measurable functions whose subgraphs shatter
no set of more than `V` points, every measurable envelope `F ≥ 0` and every `θ ≥ 0`. -/
theorem uniformEntropyIntegral_le_of_vcSubgraph (V : ℕ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}, Measurable F →
      (∀ x, 0 ≤ F x) → (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) →
      (∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) → ∀ θ : ℝ≥0,
        uniformEntropyIntegral 𝓕 F θ ≤ ENNReal.ofReal (a * θ + b * Real.sqrt θ) := by
  obtain ⟨K, hK0, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos (r := 2) one_le_two
  set c : ℝ := 2 * (V + 1)
  have hc : 0 ≤ c := by positivity
  refine ⟨Real.sqrt (Real.log (1 + K) + 2 * c), 2 * Real.sqrt (c * 1), Real.sqrt_nonneg _,
    by positivity, fun {𝓕} {F} hF hF0 h𝓕m h𝓕F hV θ => ?_⟩
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hint : Integrable (fun x => F x ^ (2 : ℝ)) Q :=
    integrable_empiricalMeasure y (hF.pow_const _)
  have hmem : MemLp F 2 Q := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
    (by simpa [Real.rpow_two] using hint)
  have hceq : eLpNorm F 2 Q = ENNReal.ofReal ((∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) := by
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hF0 _), one_div]
  have hI0 : 0 ≤ ∫ x, F x ^ (2 : ℝ) ∂Q :=
    integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have hIpos : 0 < ∫ x, F x ^ (2 : ℝ) ∂Q := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hy
      rw [hceq, ← h, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
  have hctr : (eLpNorm F 2 Q).toReal = (∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
    rw [hceq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  set D : ℝ → ℝ≥0∞ := fun u => (lpPackingNumber 2 Q
    ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞)
  have hanti : ∀ u v : ℝ, 0 < u → u ≤ v → D v ≤ D u := by
    intro u v _ huv
    refine ENat.toENNReal_le.2 (lpPackingNumber_anti ?_)
    exact_mod_cast Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right huv ENNReal.toReal_nonneg)
  have hD : ∀ u : ℝ, 0 < u → u < 1 → D u ≤ ENNReal.ofReal (K * (1 / u) ^ c) := by
    intro u hu0 hu1
    have h := hK Q 𝓕 F hF hF0 h𝓕m h𝓕F hV hint hIpos u hu0 hu1
    simp only [ENNReal.ofReal_ofNat] at h
    simp only [D, hctr]
    convert h using 4
    norm_cast
  exact setLIntegral_youngInv_psiExp_two_le hanti hK0.le hc hD θ

/-- **VC-subgraph classes satisfy the hypothesis of `isDonskerL2_of_uniformEntropy`**: for a
VC-subgraph class of measurable functions with a measurable envelope `F` (of any sign),
`J(τ, 𝓕 | F) → 0` as `τ ↓ 0` (at the rate `O(√τ)`, by
`uniformEntropyIntegral_le_of_vcSubgraph`). -/
theorem tendsto_uniformEntropyIntegral_of_isVCClass {𝓕 : Set (𝒳 → ℝ)}
    (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    Tendsto (uniformEntropyIntegral 𝓕 F) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨V, hV⟩ := hVC
  obtain ⟨a, b, -, -, h⟩ := uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := 𝒳) V
  have hc : Tendsto (fun θ : ℝ => ENNReal.ofReal (a * θ + b * Real.sqrt θ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun θ : ℝ => a * θ + b * Real.sqrt θ) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun θ : ℝ => a * θ + b * Real.sqrt θ := by fun_prop
      simpa using hcont.tendsto (0 : ℝ)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.tendsto_ofReal h1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have h2 := h (F := fun z => |F z|) (continuous_abs.measurable.comp hFm)
    (fun _ => abs_nonneg _) h𝓕m
    (fun f hf z => (hF f hf z).trans (le_abs_self _)) hV θ.toNNReal
  rw [Real.coe_toNNReal _ hθ.le, uniformEntropyIntegral_abs 𝓕 hFm] at h2
  exact h2

/-- The VC case (`isDonskerL2_of_vc`, Theorem 2.5.2 for the classes of Theorem 2.6.8 with
`P F² < ∞`) is a corollary of `isDonskerL2_of_uniformEntropy`, under the same hypotheses. -/
example {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}
    (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) : IsDonskerL2 P 𝓕 :=
  isDonskerL2_of_uniformEntropy h𝓕m hFm hF hF2
    (tendsto_uniformEntropyIntegral_of_isVCClass hVC h𝓕m hFm hF) hsep

/-! ### Non-vacuity beyond VC: convex hulls of VC-subgraph classes

The entropy bound below holds for every VC-subgraph class; the Donsker conclusion needs in
addition pointwise separability of the hull, which follows from that of `𝓕`
(`isPointwiseSeparable_convexHull`, through rational convex combinations). The concrete instance
`isDonskerL2_convexHull_ratHalfLine` is the hull of the half-line indicators at rational points.
-/

/-- `∫₀^θ u^{-s} du = θ^{1-s}/(1-s)` for `s < 1` and `θ ≥ 0`. -/
theorem lintegral_Ioc_rpow_neg {s : ℝ} (hs : s < 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ u in Ioc (0 : ℝ) θ, ENNReal.ofReal (u ^ (-s)) =
      ENNReal.ofReal (θ ^ (1 - s) / (1 - s)) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (-s)) (Ioc 0 θ) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := θ) (by linarith)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          using Real.rpow_nonneg hu.1.le _),
    ← intervalIntegral.integral_of_le hθ, integral_rpow (Or.inl (by linarith))]
  have h1 : -s + 1 = 1 - s := by ring
  rw [h1, Real.zero_rpow (by linarith), sub_zero]

/-- **The uniform entropy integral of the convex hull of a VC-subgraph class** (Theorem 2.6.9 for
`r = 2`, `convexHull_lpPackingNumber_le_of_envelope`, combined with Theorem 2.6.7 at the empirical
measures): there are constants `A, B ≥ 0` and `q > 0` depending only on `V` such that
`J(θ, conv 𝓕 | F) ≤ A θ + B θ^q` for `0 ≤ θ ≤ 1`, for every class `𝓕` of measurable functions
whose subgraphs shatter no set of more than `V` points and every measurable envelope `F ≥ 0` of
`𝓕`. Here `q = 2/(W + 2)` with `W = 2(V + δ)`, `δ = 1` (the exponent of Problem 2.6.4 used by
`exists_lpPackingNumber_le_of_vcSubgraph`, not the sharp `2V` of Theorem 2.6.7; the rate is not
sharp): the entropy `log D(u ‖F‖_Q, conv 𝓕, L₂(Q))` grows like `u^{-2W/(W+2)}`, whose exponent
is below `2`, so `ψ₂⁻¹` of it is integrable at `0`. -/
theorem uniformEntropyIntegral_convexHull_le_of_vcSubgraph (V : ℕ) :
    ∃ A B q : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < q ∧ ∀ {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}, Measurable F →
      (∀ x, 0 ≤ F x) → (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) →
      (∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) → ∀ θ : ℝ, 0 ≤ θ →
        θ ≤ 1 →
          uniformEntropyIntegral (convexHull ℝ 𝓕) F θ ≤ ENNReal.ofReal (A * θ + B * θ ^ q) := by
  obtain ⟨K, hK0, hK⟩ := exists_lpPackingNumber_le_of_vcSubgraph V one_pos (r := 2) one_le_two
  set W : ℝ := 2 * ((V : ℝ) + 1) with hWdef
  have hW : 0 < W := by positivity
  set C : ℝ := max K 1 with hCdef
  set p : ℝ := 2 * W / (W + 2) with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp2 : p / 2 < 1 := by
    rw [hpdef, div_div, div_lt_one (by positivity)]
    linarith
  set L : ℝ := hullEntropyConst W * (2 * C ^ (1 / W)) ^ p with hLdef
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ hullEntropyConst W := by
      unfold hullEntropyConst
      have := hullCost_nonneg hW
      have := (one_lt_hullScale hW).le
      positivity
    have h2 : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
    positivity
  set q : ℝ := 1 - p / 2 with hqdef
  have hq : 0 < q := by linarith
  refine ⟨Real.sqrt (Real.log 2), Real.sqrt L / q, q, Real.sqrt_nonneg _, by positivity, hq,
    fun {𝓕} {F} hF hF0 h𝓕m h𝓕F hV θ hθ0 hθ1 => ?_⟩
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hint : Integrable (fun x => F x ^ (2 : ℝ)) Q :=
    integrable_empiricalMeasure y (hF.pow_const _)
  have hmem : MemLp F 2 Q := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
    (by simpa [Real.rpow_two] using hint)
  have hceq : eLpNorm F 2 Q = ENNReal.ofReal ((∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ)) := by
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hF0 _), one_div]
  have hI0 : 0 ≤ ∫ x, F x ^ (2 : ℝ) ∂Q :=
    integral_nonneg fun x => Real.rpow_nonneg (hF0 x) _
  have hIpos : 0 < ∫ x, F x ^ (2 : ℝ) ∂Q := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hy
      rw [hceq, ← h, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
  have hctr : (eLpNorm F 2 Q).toReal = (∫ x, F x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
    rw [hceq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  -- the packing hypothesis of Theorem 2.6.9 from Theorem 2.6.7
  have hpack : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, C * ε ^ (-W) ≤ N →
      lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) 𝓕 ≤ N := by
    intro ε hε0 hε1 N hN
    have h := hK Q 𝓕 F hF hF0 h𝓕m h𝓕F hV hint hIpos ε hε0 hε1
    rw [ENNReal.ofReal_ofNat, ← hctr] at h
    have h' : (lpPackingNumber 2 Q (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) 𝓕 : ℝ≥0∞) ≤
        ((N : ℕ∞) : ℝ≥0∞) := by
      refine h.trans ?_
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hN)
      have he : (1 / ε) ^ (2 * ((V : ℝ) + 1)) = ε ^ (-W) := by
        rw [hWdef, one_div, Real.inv_rpow hε0.le, Real.rpow_neg hε0.le]
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε0.le _)
    exact ENat.toENNReal_le.1 h'
  -- the pointwise bound on the integrand
  have hpt : ∀ u ∈ Ioc (0 : ℝ) θ, youngInv (psiExp 2) (lpPackingNumber 2 Q
      ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞) (convexHull ℝ 𝓕)) ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2)) +
        ENNReal.ofReal (Real.sqrt L) * ENNReal.ofReal (u ^ (-(p / 2))) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2.trans hθ1
    obtain ⟨M, hM, hlog⟩ := convexHull_lpPackingNumber_le_of_envelope
      (fun f hf => (h𝓕m f hf).aemeasurable) hmem h𝓕F (le_max_right K 1) hW hpack hu0 hu1
    have hM' : (lpPackingNumber 2 Q ((u * (eLpNorm F 2 Q).toReal).toNNReal : ℝ≥0∞)
        (convexHull ℝ 𝓕) : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
      have h := ENat.toENNReal_le.2 hM
      rw [ENat.toENNReal_coe] at h
      exact h
    refine (youngInv_mono _ hM').trans ?_
    rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top M), ENNReal.toReal_natCast,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hupow : u ^ (-(p / 2)) = Real.sqrt (u ^ (-p)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
      congr 1
      ring
    have hupow' : (1 / u) ^ p = u ^ (-p) := by
      rw [one_div, Real.inv_rpow hu0.le, Real.rpow_neg hu0.le]
    rw [hupow, ← Real.sqrt_mul hL0, ← Real.sqrt_eq_rpow]
    rw [hupow'] at hlog
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hLu : 0 ≤ L * u ^ (-p) := mul_nonneg hL0 (Real.rpow_nonneg hu0.le _)
    have hkey : Real.log (1 + (M : ℝ)) ≤ Real.log 2 + L * u ^ (-p) := by
      rcases Nat.eq_zero_or_pos M with hM0 | hM0
      · rw [hM0]
        simp only [Nat.cast_zero, add_zero, Real.log_one]
        linarith
      · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
        have h1 : Real.log (1 + (M : ℝ)) ≤ Real.log (2 * M) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        linarith
    calc Real.sqrt (Real.log (1 + (M : ℝ))) ≤ Real.sqrt (Real.log 2 + L * u ^ (-p)) :=
          Real.sqrt_le_sqrt hkey
      _ ≤ Real.sqrt (Real.log 2) + Real.sqrt (L * u ^ (-p)) :=
          sqrt_add_le_add_sqrt hlog2 hLu
  -- integration
  have hmeas : Measurable fun u : ℝ => ENNReal.ofReal (u ^ (-(p / 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc sampleEntropyIntegral (convexHull ℝ 𝓕) F y θ
      ≤ ∫⁻ u in Ioc (0 : ℝ) θ, (ENNReal.ofReal (Real.sqrt (Real.log 2)) +
          ENNReal.ofReal (Real.sqrt L) * ENNReal.ofReal (u ^ (-(p / 2)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (Real.sqrt (Real.log 2)) * ENNReal.ofReal θ +
          ENNReal.ofReal (Real.sqrt L) * ENNReal.ofReal (θ ^ q / q) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ hmeas, lintegral_Ioc_rpow_neg hp2 hθ0]
    _ = ENNReal.ofReal (Real.sqrt (Real.log 2) * θ + Real.sqrt L / q * θ ^ q) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The convex hull of a VC-subgraph class satisfies the hypothesis of
`isDonskerL2_of_uniformEntropy`** (non-vacuity beyond VC; cf. the introduction of §2.6.3,
p. 207, on VC-hull classes, and Corollary 2.6.12, which concerns the sequentially closed
symmetric hull, of which the plain `convexHull` is a subset): for a class `𝓕` of measurable
functions whose subgraphs shatter no set of more than `V` points, with a measurable envelope
`F ≥ 0`, `J(τ, conv 𝓕 | F) → 0` as `τ ↓ 0`. The convex hull is in general not a VC-subgraph
class (this is not formalized). -/
theorem tendsto_uniformEntropyIntegral_convexHull_of_vcSubgraph (V : ℕ) {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) :
    Tendsto (uniformEntropyIntegral (convexHull ℝ 𝓕) F) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, B, q, -, -, hq, h⟩ := uniformEntropyIntegral_convexHull_le_of_vcSubgraph (𝒳 := 𝒳) V
  have hc : Tendsto (fun θ : ℝ => ENNReal.ofReal (A * θ + B * θ ^ q)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun θ : ℝ => A * θ + B * θ ^ q) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun θ : ℝ => A * θ + B * θ ^ q :=
        (continuous_const.mul continuous_id).add
          (continuous_const.mul (Real.continuous_rpow_const hq.le))
      simpa [Real.zero_rpow hq.ne'] using hcont.tendsto (0 : ℝ)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.tendsto_ofReal h1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
  exact h hF hF0 h𝓕m h𝓕F hV θ hθ.1.le hθ.2.le

/-- **Theorem 2.5.2 for the convex hull of a VC-subgraph class** (with Theorem 2.6.9): if
`conv 𝓕` is pointwise separable, it satisfies `IsDonskerL2`, for `𝓕` a VC-subgraph class of
measurable functions with a measurable envelope `F ≥ 0`, `P F² < ∞`. -/
theorem isDonskerL2_convexHull_of_vcSubgraph {P : Measure 𝒳} [IsProbabilityMeasure P] (V : ℕ)
    {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓕) s → s.card ≤ V) (hF2 : MemLp F 2 P)
    {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P (convexHull ℝ 𝓕) 𝓖) : IsDonskerL2 P (convexHull ℝ 𝓕) := by
  have hconvm : ∀ f ∈ convexHull ℝ 𝓕, Measurable f := by
    have hS : convexHull ℝ 𝓕 ⊆ {g : 𝒳 → ℝ | Measurable g} := by
      refine convexHull_min (fun g hg => h𝓕m g hg) ?_
      intro g hg g' hg' a b _ _ _
      exact (Measurable.const_smul hg a).add (Measurable.const_smul hg' b)
    exact fun f hf => hS hf
  refine isDonskerL2_of_uniformEntropy hconvm hF ?_ hF2
    (tendsto_uniformEntropyIntegral_convexHull_of_vcSubgraph V hF hF0 h𝓕m h𝓕F hV) hsep
  intro f hf z
  -- the envelope passes to the convex hull
  have hS : convexHull ℝ 𝓕 ⊆ {g : 𝒳 → ℝ | |g z| ≤ F z} := by
    refine convexHull_min (fun g hg => h𝓕F g hg z) ?_
    intro g hg g' hg' a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hg hg' ⊢
    calc |a * g z + b * g' z| ≤ a * |g z| + b * |g' z| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * F z + b * F z := by gcongr
      _ = F z := by rw [← add_mul, hab, one_mul]
  exact hS hf

/-- The convex combinations of members of `𝓖` with rational weights; countable if `𝓖` is. -/
def ratConvexHull (𝓖 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  {h | ∃ (k : ℕ) (w : Fin k → ℚ) (g : Fin k → 𝒳 → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (∀ i, g i ∈ 𝓖) ∧ ∑ i, ((w i : ℚ) : ℝ) • g i = h}

omit [MeasurableSpace 𝒳] in
theorem ratConvexHull_countable {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable) :
    (ratConvexHull 𝓖).Countable := by
  have := h𝓖c.to_subtype
  refine (Set.countable_range fun p : Σ k : ℕ, (Fin k → ℚ) × (Fin k → 𝓖) =>
    ∑ i, ((p.2.1 i : ℚ) : ℝ) • ((p.2.2 i : 𝓖) : 𝒳 → ℝ)).mono ?_
  rintro _ ⟨k, w, g, -, -, hg, rfl⟩
  exact ⟨⟨k, w, fun i => ⟨g i, hg i⟩⟩, rfl⟩

omit [MeasurableSpace 𝒳] in
theorem ratConvexHull_subset {𝓕 𝓖 : Set (𝒳 → ℝ)} (h : 𝓖 ⊆ 𝓕) :
    ratConvexHull 𝓖 ⊆ convexHull ℝ 𝓕 := by
  rintro _ ⟨k, w, g, hw0, hw1, hg, rfl⟩
  refine mem_convexHull_of_exists_fintype (fun i => ((w i : ℚ) : ℝ)) g
    (fun i => by exact_mod_cast hw0 i) ?_ (fun i => h (hg i)) rfl
  exact_mod_cast hw1

omit [MeasurableSpace 𝒳] in
/-- Membership in `ratConvexHull` for a combination indexed by any finite type. -/
theorem sum_mem_ratConvexHull {𝓖 : Set (𝒳 → ℝ)} {ι : Type*} [Fintype ι] (w : ι → ℚ)
    (g : ι → 𝒳 → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hg : ∀ i, g i ∈ 𝓖) :
    ∑ i, ((w i : ℚ) : ℝ) • g i ∈ ratConvexHull 𝓖 := by
  set e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => w (e.symm j), fun j => g (e.symm j), fun j => hw0 _, ?_,
    fun j => hg _, ?_⟩
  · rw [e.symm.sum_comp (fun i => w i)]; exact hw1
  · exact e.symm.sum_comp (fun i => ((w i : ℚ) : ℝ) • g i)

/-- **Pointwise separability passes to the convex hull**: if `𝓖` makes `𝓕` pointwise separable
and the members of `𝓕` are in `L₂(P)`, the rational convex combinations of `𝓖` make
`conv 𝓕` pointwise separable, with the same null sets. For `h = ∑ aᵢ fᵢ`, each `fᵢ` is
approximated by its sequence in `𝓖` and each `aᵢ` by rational weights summing to one. -/
theorem isPointwiseSeparable_convexHull {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P 𝓕 𝓖) (hmem : ∀ f ∈ 𝓕, MemLp f 2 P) :
    IsPointwiseSeparable P (convexHull ℝ 𝓕) (ratConvexHull 𝓖) := by
  classical
  obtain ⟨h𝓖𝓕, h𝓖c, hnull⟩ := hsep
  refine ⟨ratConvexHull_subset h𝓖𝓕, ratConvexHull_countable h𝓖c, fun n => ?_⟩
  obtain ⟨N, hN0, hN⟩ := hnull n
  refine ⟨N, hN0, fun y hy h hh => ?_⟩
  obtain ⟨ι, _, a, f, ha0, ha1, hf, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hh
  -- rational weights
  have hq : ∀ (m : ℕ) (i : ι), ∃ q : ℚ, a i < q ∧ (q : ℝ) < a i + 1 / ((m : ℝ) + 1) :=
    fun m i => exists_rat_btwn (by have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                                   linarith)
  choose q hq1 hq2 using hq
  have hqpos : ∀ m i, (0 : ℝ) < q m i := fun m i => lt_of_le_of_lt (ha0 i) (hq1 m i)
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at ha1
  have hsum : ∀ m, (0 : ℝ) < ∑ j, (q m j : ℝ) :=
    fun m => Finset.sum_pos (fun j _ => hqpos m j) Finset.univ_nonempty
  set w : ℕ → ι → ℚ := fun m i => q m i / ∑ j, q m j with hwdef
  have hwcast : ∀ m i, ((w m i : ℚ) : ℝ) = (q m i : ℝ) / ∑ j, (q m j : ℝ) := by
    intro m i; simp [hwdef]
  have hw0 : ∀ m i, 0 ≤ w m i := by
    intro m i
    have : (0 : ℝ) ≤ ((w m i : ℚ) : ℝ) := by rw [hwcast]; exact (div_pos (hqpos m i) (hsum m)).le
    exact_mod_cast this
  have hw1 : ∀ m, ∑ i, w m i = 1 := by
    intro m
    have : ∑ i, ((w m i : ℚ) : ℝ) = 1 := by
      simp_rw [hwcast]
      rw [← Finset.sum_div, div_self (hsum m).ne']
    exact_mod_cast this
  have hqlim : ∀ i, Tendsto (fun m : ℕ => (q m i : ℝ)) atTop (𝓝 (a i)) := by
    intro i
    have hu : Tendsto (fun m : ℕ => a i + 1 / ((m : ℝ) + 1)) atTop (𝓝 (a i)) := by
      have := (tendsto_const_nhds (x := a i)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun m => (hq1 m i).le) (fun m => (hq2 m i).le)
  have hw : ∀ i, Tendsto (fun m : ℕ => ((w m i : ℚ) : ℝ)) atTop (𝓝 (a i)) := by
    intro i
    have hden : Tendsto (fun m : ℕ => ∑ j, (q m j : ℝ)) atTop (𝓝 1) := by
      rw [← ha1]; exact tendsto_finsetSum _ fun j _ => hqlim j
    simp_rw [hwcast]
    have := (hqlim i).div hden one_ne_zero
    rw [div_one] at this
    exact this
  -- the approximating sequences of the `fᵢ`
  choose g hg𝓖 hgL hgp using fun i => hN y hy (f i) (hf i)
  refine ⟨fun m => ∑ i, ((w m i : ℚ) : ℝ) • g i m,
    fun m => sum_mem_ratConvexHull (w m) (fun i => g i m) (hw0 m) (hw1 m) (fun i => hg𝓖 i m),
    ?_, fun j => ?_⟩
  · -- `L₂(P)` convergence
    have hid : ∀ m, (∑ i, ((w m i : ℚ) : ℝ) • g i m) - ∑ i, a i • f i =
        ∑ i, (((w m i : ℚ) : ℝ) • (g i m - f i) + (((w m i : ℚ) : ℝ) - a i) • f i) := by
      intro m
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_sub, sub_smul]
      abel
    have hbound : ∀ m, eLpNorm ((∑ i, ((w m i : ℚ) : ℝ) • g i m) - ∑ i, a i • f i) 2 P ≤
        ∑ i, (‖((w m i : ℚ) : ℝ)‖ₑ * eLpNorm (g i m - f i) 2 P +
          ‖((w m i : ℚ) : ℝ) - a i‖ₑ * eLpNorm (f i) 2 P) := by
      intro m
      rw [hid m]
      refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (eLpNorm_add_le one_le_two).trans (le_of_eq ?_)
      rw [eLpNorm_const_smul, eLpNorm_const_smul]
    have hB : Tendsto (fun m => ∑ i, (‖((w m i : ℚ) : ℝ)‖ₑ * eLpNorm (g i m - f i) 2 P +
        ‖((w m i : ℚ) : ℝ) - a i‖ₑ * eLpNorm (f i) 2 P)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∑ _i : ι, (0 : ℝ≥0∞) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun i _ => ?_
      have h1 : Tendsto (fun m : ℕ => ‖((w m i : ℚ) : ℝ)‖ₑ) atTop (𝓝 ‖a i‖ₑ) :=
        (continuous_enorm.tendsto _).comp (hw i)
      have h2 : Tendsto (fun m : ℕ => ‖((w m i : ℚ) : ℝ) - a i‖ₑ) atTop (𝓝 0) := by
        have := (continuous_enorm.tendsto _).comp ((hw i).sub_const (a i))
        rw [sub_self, enorm_zero] at this
        exact this
      have h3 := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) (hgL i)
        (Or.inr enorm_ne_top)
      have h4 := ENNReal.Tendsto.mul_const h2 (Or.inr (hmem (f i) (hf i)).eLpNorm_ne_top)
      simpa using h3.add h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le)
      hbound
  · -- convergence at the sample points
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact tendsto_finsetSum _ fun i _ => (hw i).mul (hgp i j)

/-- **A concrete instance beyond VC**: for every probability `P` on `ℝ`, the convex hull of the
half-line indicators `1{x ≤ q}` at rational `q` (finite mixtures of such indicators with real
weights) satisfies `IsDonskerL2`. The half-line indicators form a VC-subgraph class (their
subgraphs are linearly ordered by inclusion), the hull satisfies the uniform entropy hypothesis by
`tendsto_uniformEntropyIntegral_convexHull_of_vcSubgraph`, and it is pointwise separable by
`isPointwiseSeparable_convexHull`. That this hull has infinite VC-subgraph dimension is not
formalized. -/
theorem isDonskerL2_convexHull_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P
      (convexHull ℝ (Set.range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ))) := by
  set 𝓕 : Set (ℝ → ℝ) := Set.range fun q : ℚ => (Iic (q : ℝ)).indicator fun _ => (1 : ℝ)
  have hm : ∀ f ∈ 𝓕, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  have hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ (fun _ => (1 : ℝ)) x := by
    rintro _ ⟨q, rfl⟩ x
    by_cases hx : x ∈ Iic (q : ℝ) <;> simp [hx]
  have hchain : IsChain (· ⊆ ·) (subgraph '' 𝓕) := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ _ ⟨_, ⟨q', rfl⟩, rfl⟩ -
    have hmono : ∀ r r' : ℚ, r ≤ r' → ∀ x : ℝ, (Iic (r : ℝ)).indicator (fun _ => (1 : ℝ)) x ≤
        (Iic (r' : ℝ)).indicator (fun _ => (1 : ℝ)) x := fun r r' h x =>
      Set.indicator_le_indicator_of_subset (Iic_subset_Iic.2 (by exact_mod_cast h))
        (fun _ => zero_le_one) x
    rcases le_total q q' with h | h
    · exact Or.inl fun p hp => lt_of_lt_of_le hp (hmono q q' h p.1)
    · exact Or.inr fun p hp => lt_of_lt_of_le hp (hmono q' q h p.1)
  have hsep : IsPointwiseSeparable P 𝓕 𝓕 :=
    isPointwiseSeparable_of_forall subset_rfl (Set.countable_range _) fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩
  have hmem : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    (memLp_const (1 : ℝ)).of_le (hm f hf).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one]; exact hF f hf x)
  exact isDonskerL2_convexHull_of_vcSubgraph 1 measurable_const (fun _ => zero_le_one) hm hF
    (fun s hs => card_le_one_of_isChain hchain hs) (memLp_const 1)
    (isPointwiseSeparable_convexHull hsep hmem)

end EmpiricalProcess
