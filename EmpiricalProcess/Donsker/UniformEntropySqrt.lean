/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyPermanence

/-!
# Square roots of uniform-entropy classes for every Hölder order `α ∈ [1/2, 1]`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.4,
Example 2.10.24 (p. 291). Let the functions of `𝓕` be nonnegative with envelope `F` and lower
envelope `F̲ > 0`. For `1/2 ≤ α ≤ 1`,
`|√f − √g| / |f − g|^α = |√f − √g|^{1−α} / (√f + √g)^α ≤ (2√F̲)^{1−2α}`,
so the square-root map satisfies the Hölder–Lipschitz condition (2.10.21) of order `α` with
`L_α = (2√F̲)^{1−2α}`, and Theorem 2.10.22 gives: `√𝓕` is Donsker if it is suitably measurable,
`P F^{2α} F̲^{1−2α} < ∞` and
`∫₀^∞ sup_Q √log N(ε‖F‖_{Q,2α}, 𝓕, L_{2α}(Q)) dε/ε^{1−α} < ∞`.

The cases `α = 1` and `α = 1/2` are `isDonskerL2_sqrt_of_uniformEntropy_lowerEnvelope` and
`isDonskerL2_sqrt_of_l1UniformEntropy` (`EmpiricalProcess.Donsker.UniformEntropyPermanence`).
This file treats `α ∈ [1/2, 1]` with one statement, always under a positive lower envelope; its
new content is the open range `α ∈ (1/2, 1)`. At `α = 1/2` it is strictly weaker than
`isDonskerL2_sqrt_of_l1UniformEntropy`, which needs no lower envelope (see the deviations).

## Main results

* `sq_sqrt_sub_sqrt_le_rpow`: the display of the example, squared:
  `(√a − √b)² ≤ (4c)^{1−2α} |a − b|^{2α}` for `a, b ≥ c > 0` and `1/2 ≤ α ≤ 1`
  (`(4c)^{1−2α} = ((2√c)^{1−2α})²`).
* `isDonskerL2_sqrt_of_uniformEntropy_holder`: **Example 2.10.24 for `α ∈ [1/2, 1]`**.
* `isDonskerL2_sqrt_one_add_ratIndicatorIic_holder`: non-vacuity, for every law on `ℝ` and every
  `α ∈ [1/2, 1]` (in particular `α ∈ (1/2, 1)`), with the functions `1 + 1{x ≤ q}`, `q ∈ ℚ`.

## Deviations (the library's own)

* `F̲ > 0` everywhere is assumed (the book divides by `F̲`), together with `F̲ ≤ f` for all
  `f ∈ 𝓕` at every point. For `α > 1/2` the book's `P* F^{2α} F̲^{1−2α} < ∞` forces `F̲ > 0`
  only `P`-almost everywhere; positivity at every point is the library's strengthening. At
  `α = 1/2` the lower envelope is not needed at all (the book's `α = 1/2` case,
  `isDonskerL2_sqrt_of_l1UniformEntropy`), so there this theorem is strictly weaker.
* The Hölder–Lipschitz condition (2.10.21) is used at every `x` (as in the library's
  Theorem 2.10.22), not only `P`-almost everywhere; envelopes are measurable, and
  "suitably measurable" is pointwise separability (`IsPointwiseSeparable`) with measurable
  members, as in Theorem 2.10.22 of the library. The moment condition is
  `F^{2α} F̲^{1−2α} ∈ L₁(P)` (the book's `P* F^{2α} F̲^{1−2α} < ∞` with a measurable envelope).
* The entropy integral is the library's packing / `ψ₂⁻¹` form of the book's, with the supremum
  over finitely discrete probability measures (`finitelyDiscreteUniformEntropyIntegrand`), over
  some interval `(0, δ₀]`.
* The envelope of `√𝓕` used in the proof is `2 (4F̲)^{(1−2α)/2} F^α + √F`; its square
  integrability follows from `P F^{2α} F̲^{1−2α} < ∞` because `F ≤ F^{2α} F̲^{1−2α}`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The Hölder bound of Example 2.10.24** (p. 291), squared: for `1/2 ≤ α ≤ 1` and
`a, b ≥ c > 0`, `(√a − √b)² ≤ (4c)^{1−2α} |a − b|^{2α}`. The book's form is
`|√a − √b| ≤ (2√c)^{1−2α} |a − b|^α`. -/
theorem sq_sqrt_sub_sqrt_le_rpow {a b c α : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) (hc : 0 < c)
    (ha : c ≤ a) (hb : c ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (4 * c) ^ (1 - 2 * α) * |a - b| ^ (2 * α) := by
  set s := Real.sqrt a
  set t := Real.sqrt b
  have hs : Real.sqrt c ≤ s := Real.sqrt_le_sqrt ha
  have ht : Real.sqrt c ≤ t := Real.sqrt_le_sqrt hb
  have hc0 : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  set S := s + t with hSdef
  set d := |s - t| with hddef
  have hS0 : 0 < S := by linarith
  have hd0 : 0 ≤ d := abs_nonneg _
  have hdS : d ≤ S := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hab : |a - b| = d * S := by
    have : a - b = (s - t) * (s + t) := by
      rw [show (s - t) * (s + t) = s ^ 2 - t ^ 2 by ring, Real.sq_sqrt (hc.le.trans ha),
        Real.sq_sqrt (hc.le.trans hb)]
    rw [this, abs_mul, abs_of_pos hS0]
  have h4c : 4 * c ≤ S ^ 2 := by
    have h1 : 2 * Real.sqrt c ≤ S := by linarith
    have h2 : (2 * Real.sqrt c) ^ 2 = 4 * c := by rw [mul_pow, Real.sq_sqrt hc.le]; norm_num
    nlinarith
  rw [hab, ← sq_abs (s - t)]
  change d ^ 2 ≤ (4 * c) ^ (1 - 2 * α) * (d * S) ^ (2 * α)
  rcases hd0.lt_or_eq with hdpos | hdz
  swap
  · rw [← hdz]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    rw [Real.zero_rpow (by linarith)]; simp
  -- `d² = d^{2α} d^{2−2α} ≤ d^{2α} S^{2−2α} = d^{2α} S^{2α} (S²)^{1−2α}`
  have e1 : d ^ 2 = d ^ (2 * α) * d ^ (2 - 2 * α) := by
    rw [← Real.rpow_add hdpos]; norm_num
  have h2 : d ^ (2 - 2 * α) ≤ S ^ (2 - 2 * α) :=
    Real.rpow_le_rpow hd0 hdS (by linarith)
  have e2 : S ^ (2 - 2 * α) = S ^ (2 * α) * (S ^ 2) ^ (1 - 2 * α) := by
    rw [← Real.rpow_natCast S 2, ← Real.rpow_mul hS0.le, ← Real.rpow_add hS0]
    congr 1; push_cast; ring
  have h3 : (S ^ 2) ^ (1 - 2 * α) ≤ (4 * c) ^ (1 - 2 * α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h4c (by linarith)
  rw [e1, Real.mul_rpow hd0 hS0.le]
  calc d ^ (2 * α) * d ^ (2 - 2 * α) ≤ d ^ (2 * α) * (S ^ (2 * α) * (S ^ 2) ^ (1 - 2 * α)) := by
        rw [← e2]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ d ^ (2 * α) * (S ^ (2 * α) * (4 * c) ^ (1 - 2 * α)) := by gcongr
    _ = (4 * c) ^ (1 - 2 * α) * (d ^ (2 * α) * S ^ (2 * α)) := by ring

/-- For `0 < l ≤ F` and `1/2 ≤ α`, `F ≤ F^{2α} l^{1−2α}`: the moment `P F^{2α} F̲^{1−2α}` of
Example 2.10.24 dominates `P F`. -/
theorem le_rpow_mul_rpow_of_le {F l α : ℝ} (hα1 : 1 / 2 ≤ α) (hl : 0 < l) (hlF : l ≤ F) :
    F ≤ F ^ (2 * α) * l ^ (1 - 2 * α) := by
  have hF : 0 < F := hl.trans_le hlF
  calc F = F ^ (2 * α) * F ^ (1 - 2 * α) := by
        rw [← Real.rpow_add hF]; norm_num
    _ ≤ F ^ (2 * α) * l ^ (1 - 2 * α) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl hlF (by linarith))
          (by positivity)

/-- **Example 2.10.24 for every `α ∈ [1/2, 1]`** (p. 291): let the functions of `𝓕` be
nonnegative, with a measurable envelope `F` and a measurable lower envelope `F̲ > 0`
(`F̲ ≤ f ≤ F` for `f ∈ 𝓕`). If `P F^{2α} F̲^{1−2α} < ∞`,
`∫₀^{δ₀} sup_Q ψ₂⁻¹(D(ε ‖F‖_{Q,2α}, 𝓕, L_{2α}(Q))) dε/ε^{1−α} < ∞` (supremum over finitely discrete
probability measures; the library's form of the book's integral) and `√𝓕` is pointwise separable,
then `√𝓕 = {√f : f ∈ 𝓕}` is `P`-Donsker. Through Theorem 2.10.22 for one class
(`isDonskerL2_image_comp_of_uniformEntropy`) with `p = 2α` and `L = (4F̲)^{1−2α}`
(`sq_sqrt_sub_sqrt_le_rpow`), which needs (2.10.21) at every `x`. Deviations: `F̲ > 0` and
`F̲ ≤ f` at every point (the book's moment condition gives `F̲ > 0` only `P`-a.e. for
`α > 1/2`); measurable envelopes. At `α = 1/2` this is strictly weaker than
`isDonskerL2_sqrt_of_l1UniformEntropy`, which needs no lower envelope. -/
theorem isDonskerL2_sqrt_of_uniformEntropy_holder {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : ∀ f ∈ 𝓕, Measurable f) {F Fl : 𝒳 → ℝ}
    (hFm : Measurable F) (hFlm : Measurable Fl) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hFl : ∀ f ∈ 𝓕, ∀ x, Fl x ≤ f x) (hFl0 : ∀ x, 0 < Fl x) {α : ℝ} (hα1 : 1 / 2 ≤ α)
    (hα2 : α ≤ 1) (hFFl : Integrable (fun x => F x ^ (2 * α) * Fl x ^ (1 - 2 * α)) P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hent : ∫⁻ ε in Ioc (0 : ℝ) δ₀, ENNReal.ofReal (ε ^ (α - 1)) *
      finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal (2 * α)) 𝓕 F ε ≠ ⊤)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P ((fun f x => Real.sqrt (f x)) '' 𝓕) 𝓖) :
    IsDonskerL2 P ((fun f x => Real.sqrt (f x)) '' 𝓕) := by
  -- `F ≥ F̲ > 0` wherever `𝓕` is nonempty; in general we only use `|F|`.
  by_cases hne : 𝓕.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, image_empty]
    exact ⟨fun _ hf => hf.elim, fun _ _ => ⟨∅, by simp, fun _ hf => hf.elim⟩,
      fun _ _ _ _ => ⟨1, one_pos, Eventually.of_forall fun _ => by simp⟩⟩
  obtain ⟨f₀, hf₀⟩ := hne
  have hFlF : ∀ x, Fl x ≤ F x := fun x =>
    (hFl f₀ hf₀ x).trans ((le_abs_self _).trans (hF f₀ hf₀ x))
  have hFpos : ∀ x, 0 < F x := fun x => (hFl0 x).trans_le (hFlF x)
  set Lr : 𝒳 → ℝ := fun x => (4 * Fl x) ^ (1 - 2 * α) with hLr
  have hLr0 : ∀ x, 0 ≤ Lr x := fun x => Real.rpow_nonneg (by linarith [hFl0 x]) _
  have hLrm : Measurable Lr := (measurable_const.mul hFlm).pow_const _
  set g : 𝒳 → ℝ := fun x => Lr x * F x ^ (2 * α) with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (hLr0 x) (Real.rpow_nonneg (hFpos x).le _)
  have hgm : Measurable g := hLrm.mul (hFm.pow_const _)
  have hgint : Integrable g P := by
    have e : ∀ x, g x = (4 : ℝ) ^ (1 - 2 * α) * (F x ^ (2 * α) * Fl x ^ (1 - 2 * α)) := by
      intro x
      simp only [hg, hLr]
      rw [Real.mul_rpow (by norm_num) (hFl0 x).le]; ring
    exact (hFFl.const_mul ((4 : ℝ) ^ (1 - 2 * α))).congr (Eventually.of_forall fun x => (e x).symm)
  have hFint : Integrable F P := by
    refine hFFl.mono hFm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hFpos x),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hFpos x).le _)
        (Real.rpow_nonneg (hFl0 x).le _))]
    exact le_rpow_mul_rpow_of_le hα1 (hFl0 x) (hFlF x)
  set H : 𝒳 → ℝ := fun x => 2 * Real.sqrt (g x) + Real.sqrt (F x) with hH
  have hHm : Measurable H := (measurable_const.mul hgm.sqrt).add hFm.sqrt
  have hp : 0 < 2 * α := by linarith
  refine isDonskerL2_image_comp_of_uniformEntropy (φ := Real.sqrt)
    (L := fun x => (Lr x).toNNReal) (p := 2 * α) (H := H) h𝓕 hFm hF
    hLrm.real_toNNReal hp ?_ (fun f hf => (h𝓕 f hf).sqrt) hHm ?_ ?_ ?_ hδ₀ ?_ hsep
  · -- the Hölder condition
    intro f hf f' hf' x
    show _ ≤ ENNReal.ofReal (Lr x) * _
    rw [enorm_rpow_two_eq_ofReal_sq, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← ENNReal.ofReal_mul (hLr0 x)]
    exact ENNReal.ofReal_le_ofReal
      (sq_sqrt_sub_sqrt_le_rpow hα1 hα2 (hFl0 x) (hFl f hf x) (hFl f' hf' x))
  · -- the envelope of `√𝓕`
    intro f hf x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (f x) ≤ Real.sqrt (F x) :=
      Real.sqrt_le_sqrt ((le_abs_self _).trans (hF f hf x))
    have h2 : 0 ≤ Real.sqrt (g x) := Real.sqrt_nonneg _
    simp only [hH]
    linarith
  · -- `4 L F^p ≤ H²`
    intro x
    show 4 * (ENNReal.ofReal (Lr x) * _) ≤ _
    rw [enorm_rpow_two_eq_ofReal_sq, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← ENNReal.ofReal_mul (hLr0 x),
      ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_pos (hFpos x)]
    have hs := Real.sq_sqrt (hg0 x)
    have h1 : 0 ≤ Real.sqrt (g x) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (F x) := Real.sqrt_nonneg _
    change 4 * g x ≤ (2 * Real.sqrt (g x) + Real.sqrt (F x)) ^ 2
    nlinarith
  · -- `H ∈ L₂(P)`
    have hsg : MemLp (fun x => Real.sqrt (g x)) 2 P :=
      (memLp_two_iff_integrable_sq hgm.sqrt.aestronglyMeasurable).2
        (hgint.congr (Eventually.of_forall fun x => (Real.sq_sqrt (hg0 x)).symm))
    have hsF : MemLp (fun x => Real.sqrt (F x)) 2 P :=
      (memLp_two_iff_integrable_sq hFm.sqrt.aestronglyMeasurable).2
        (hFint.congr (Eventually.of_forall fun x => (Real.sq_sqrt (hFpos x).le).symm))
    exact (hsg.const_mul 2).add hsF
  · -- the entropy condition, `2α/2 − 1 = α − 1`
    have e : 2 * α / 2 - 1 = α - 1 := by ring
    rw [e]
    exact hent

/-- **Non-vacuity of Example 2.10.24 for every `α ∈ [1/2, 1]`**: for every law `P` on `ℝ`, the
square roots of the functions `1 + 1{x ≤ q}` (`q ∈ ℚ`; lower envelope `1`, envelope `2`) form a
Donsker class, derived from `isDonskerL2_sqrt_of_uniformEntropy_holder`; the weighted
`L_{2α}` entropy condition holds for this VC-subgraph class
(`lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph` with `r = 2α ≥ 1` and the
substitution `setLIntegral_comp_rpow_inv`). -/
theorem isDonskerL2_sqrt_one_add_ratIndicatorIic_holder (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) :
    IsDonskerL2 P ((fun f x => Real.sqrt (f x)) ''
      range fun q : ℚ => fun x => 1 + (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) x) := by
  set g : ℚ → ℝ → ℝ := fun q x => 1 + (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) x
  have hg : Monotone g := fun q q' h x => by
    simp only [g]
    linarith [monotone_ratIndicatorIic h x]
  have hind : ∀ (q : ℚ) (x : ℝ), 0 ≤ (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) x ∧
      (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) x ≤ 1 := fun q x => by
    by_cases hx : x ∈ Iic (q : ℝ) <;> simp [hx]
  have hm : ∀ f ∈ range g, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.add (measurable_const.indicator measurableSet_Iic)
  have hF : ∀ f ∈ range g, ∀ x, |f x| ≤ (fun _ => (2 : ℝ)) x := by
    rintro _ ⟨q, rfl⟩ x
    obtain ⟨h0, h1⟩ := hind q x
    rw [abs_of_nonneg (by simp only [g]; linarith)]
    simp only [g]
    linarith
  have hFl : ∀ f ∈ range g, ∀ x, (fun _ => (1 : ℝ)) x ≤ f x := by
    rintro _ ⟨q, rfl⟩ x
    simp only [g]
    linarith [(hind q x).1]
  have hα0 : 0 < α := by linarith
  have hr : (1 : ℝ) ≤ 2 * α := by linarith
  -- the weighted `L_{2α}` entropy integral is finite
  have hvc := lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph measurable_const
    (fun _ => zero_le_two) hm hF (card_le_one_of_shatters_subgraph_monotone hg) hr
    (by positivity : (0 : ℝ) < 1 / α) 1
  have hsub := setLIntegral_comp_rpow_inv hα0 zero_le_one
    (lpUniformEntropyIntegrand (ENNReal.ofReal (2 * α)) (range g) fun _ => (2 : ℝ))
  rw [hsub, Real.one_rpow] at hvc
  have hent : ∫⁻ ε in Ioc (0 : ℝ) 1, ENNReal.ofReal (ε ^ (α - 1)) *
      finitelyDiscreteUniformEntropyIntegrand (ENNReal.ofReal (2 * α)) (range g)
        (fun _ => (2 : ℝ)) ε ≠ ⊤ := by
    simp_rw [ENNReal.ofReal_mul hα0.le, mul_assoc] at hvc
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hvc
    have hne : ENNReal.ofReal α ≠ 0 := by simpa using hα0
    have hI : ∫⁻ ε in Ioc (0 : ℝ) 1, ENNReal.ofReal (ε ^ (α - 1)) *
        lpUniformEntropyIntegrand (ENNReal.ofReal (2 * α)) (range g) (fun _ => (2 : ℝ)) ε
          ≠ ⊤ :=
      fun htop => hvc (by rw [htop, ENNReal.mul_top hne])
    simpa only [finitelyDiscreteUniformEntropyIntegrand_eq] using hI
  have hc : ((fun f x => Real.sqrt (f x)) '' range g).Countable := (countable_range _).image _
  exact isDonskerL2_sqrt_of_uniformEntropy_holder hm measurable_const measurable_const hF hFl
    (fun _ => one_pos) hα1 hα2 (integrable_const _) one_pos hent
    (isPointwiseSeparable_of_forall subset_rfl hc fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩)

end EmpiricalProcess
