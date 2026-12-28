/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.IndependentProcesses

/-!
# Theorem 2.11.1 with the random entropy condition in probability

van der Vaart and Wellner (2023), §2.11.1, Theorem 2.11.1 (random entropy CLT, p. 297; proof
pp. 297–298), for sums `∑ᵢ (Z_{ni} − E Z_{ni})` of independent, not identically distributed
processes on `(𝒳ₙ^{m_n}, ⊗ᵢ P_{ni})`, in the setting of
`EmpiricalProcess.Donsker.IndependentProcesses` (`Z_{ni}(t) = Z n i (xᵢ, t)`, p. 296).
That file proves the equicontinuity part under a random entropy condition in mean and leaves
marginal convergence as a hypothesis. Here the entropy condition is the book's, in outer
probability, and the marginals come from the Lindeberg–Feller theorem
(`Probability/LindebergFeller.lean`).

## Main declarations

* `measure_iSup_enorm_sum_sub_lt_le`, `measure_indepCenteredSup_lt_le`: **Lemma 2.3.7**
  (symmetrization in probability, p. 176) for independent, non-identically distributed processes
  indexed by an arbitrary set, with arbitrary or Bochner centrings and no measurability
  hypothesis; `outerLIntegral_comp_indepDiffSup_le` is the common sign-swap step
  for monotone transforms.
* `measure_le_abs_sum_sub_integral_le`: Chebyshev's inequality for independent sums.
* `exists_pos_eventually_le_of_forall_antitone`: hypotheses "for every `δₙ ↓ 0`" imply their
  `ε`-`δ` forms.
* `asymptoticallyEquicontinuous_of_entropyModulus_prob`: equicontinuity from the `L₂`
  hypothesis and the random entropy modulus in outer probability.
* `asymptoticallyEquicontinuous_of_randomEntropy`: **Theorem 2.11.1, equicontinuity, with
  `θₙ → 0` assumed**, under the `L₂` hypothesis, (2.11.2) in outer probability, and `θₙ → 0`
  in outer probability, all for every `δₙ ↓ 0` as in the book.
* `exists_weakConv_of_randomEntropy`: **Theorem 2.11.1 with `θₙ → 0` assumed**: weak
  convergence in `ℓ^∞(T)` to a tight Gaussian limit `N(0, K)` with uniformly continuous paths, under
  the Lindeberg condition on norms (through an envelope) and convergence of covariances;
  `exists_weakConv_of_randomEntropy_of_marginals` allows arbitrary marginal limits.
* `exists_weakConv_of_entropyModulus_of_lindeberg`: the mean-entropy form of
  `asymptoticallyEquicontinuous_of_entropyModulus` with Gaussian marginals from the
  Lindeberg–Feller theorem.
* `exists_weakConv_of_lipschitz_of_randomEntropy`: Example 2.11.13 (p. 304) derived from the
  in-probability theorem: Lipschitz processes with `∑ᵢ E M_{ni}² = O(1)` satisfy all its
  hypotheses (`tendsto_iSup_sum_integral_sq_of_lipschitz`,
  `tendsto_measure_coveringIntegral_range_of_lipschitz`,
  `tendsto_measure_dist_pathVec_of_lipschitz`).
* Non-vacuity: `exists_weakConv_unitInterval_randomEntropy_example` (`T = [0, 1]`,
  `Z_{ni}(x, t) = n^{-1/2} xᵢ t`, `xᵢ` i.i.d. with `E x² < ∞`; Gaussian limit `t ↦ σ t ξ`).

## Conventions and deviations (the library's own)

* Entropy integrals are `coveringIntegral (psiExp 2)`: packing numbers and
  `ψ₂⁻¹(m) = √(log(1 + m))`. The packing numbers of `(T, dₙ)` are those of the range of
  `x ↦ (Z_{ni}(xᵢ, t))ᵢ ∈ ℝ^{m_n}` (`pathVec`). The book's (2.11.2), with covering numbers and
  `√(log N)`, implies this form (`D(ε) ≤ N(ε/2)`, `√(log(1 + N)) ≤ √(log 2) + √(log N)`); the
  comparison is not formalized.
* "In outer probability" is the outer measure `Measure.pi (P n) {…}` of the event; sequences
  `δₙ ↓ 0` are nonincreasing sequences of positive reals tending to `0`; the `L₂` hypothesis
  takes its supremum in `[0, ∞]`.
* The Lindeberg condition on norms is stated through a measurable envelope `G_{ni} ≥ |Z_{ni}(·, t)|`
  with `E G_{ni}² < ∞`, e.g. a measurable cover of `‖Z_{ni}‖_T`, as in
  `exists_weakConv_of_lipschitz_of_lindeberg_envelope`.
* The measurability hypothesis of p. 296 is used for sign vectors in `{±1}^{m_n}` only, as in
  `outerLIntegral_closePairSup_le`.
* **Main deviation.** The book derives `θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in probability from
  the Lindeberg condition, the `L₂` hypothesis and (2.11.2) (second half of the proof, p. 298:
  a truncation, a second symmetrization, the finite-net bound for `‖∑ εᵢ aᵢ²‖_{Aₙ}`,
  Hoffmann-Jørgensen's inequality (Proposition A.1.5) and Lemma 2.3.6). This step is **not
  formalized** in general: `θₙ → 0` in outer probability is a hypothesis of
  `asymptoticallyEquicontinuous_of_randomEntropy` and `exists_weakConv_of_randomEntropy`. It is
  a substantial hypothesis: in the i.i.d. case `Z_{ni} = n^{-1/2} f(Xᵢ)` it amounts to a uniform
  law of large numbers for the squared increments `{(f − g)² : ρ(f, g) < δₙ}`. Formalizing the
  book's derivation would also need the measurability of the maps
  `x ↦ sup_{ρ<δ} |∑ eᵢ (Z_{ni}(s) − Z_{ni}(t))²|` for `e ∈ {−1, 0, 1}^{m_n}` (the book's
  measurability hypothesis applied to squared increments), and a version of the library's
  Hoffmann-Jørgensen inequality (`hoffmannJorgensen_moment`, which needs measurable processes
  with a countable index set) for the book's arbitrary index set and outer
  probabilities. In return, the Lindeberg condition is not used for equicontinuity. For i.i.d.
  changing classes `Z_{ni} = n^{-1/2} f_{n,t}(Xᵢ)` under the Lindeberg condition and a uniform
  entropy condition, `θₙ → 0` is derived (through a uniform law of large numbers for the squared
  classes, without Hoffmann-Jørgensen's inequality) in `EmpiricalProcess.Donsker.ChangingClasses`
  (`tendsto_measure_dist_pathVec_changingClassArray`), which gives Theorem 2.11.24 without this
  hypothesis. For a countable index set `T`, `θₙ → 0` is derived from the hypotheses of
  Theorem 2.11.1 in `tendsto_measure_dist_pathVec_of_randomEntropy`.

## Not formalized

* The derivation of `θₙ → 0` described above is not in this file. It is in
  `EmpiricalProcess.Donsker.ChangingClasses` (i.i.d. changing classes),
  `tendsto_measure_dist_pathVec_of_randomEntropy` (countable `T`),
  `tendsto_measure_dist_pathVec_of_randomEntropy_of_separant` (countable path separant) and
  `tendsto_measure_dist_pathVec_of_randomEntropy_of_measurable` (arbitrary `T` under the
  book's measurability hypotheses, `EmpiricalProcess.Donsker.RandomEntropyMeasurable`).
* The equivalence of the book's (2.11.2) with the library's form of the entropy integral.
* Example 2.11.4 beyond the truncation bound `measure_sum_ne_sum_truncation_le` (Example 2.11.3
  is `exists_weakConv_iid_of_randomEntropy`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Sequences `δₙ ↓ 0` and the `ε`-`δ` form -/

-- Overlap: `exists_pos_eventually_of_forall_tendsto_zero` (`Statistics/RandomEmpirical.lean`)
-- is the analogous diagonal argument for eventual properties over all positive `δₙ → 0`; the
-- version here quantifies over nonincreasing sequences only, as in Theorem 2.11.1.
/-- **From "for every `δₙ ↓ 0`" to an `ε`-`δ` statement.** If `uₙ(δₙ) → 0` for every
nonincreasing sequence of positive numbers `δₙ → 0`, then for every `η > 0` there is `δ > 0`
with `uₙ(δ) ≤ η` eventually. No monotonicity of `uₙ` in `δ` is needed. This converts the
hypotheses of Theorem 2.11.1 (van der Vaart and Wellner (2023), p. 297), stated "for every
`δₙ ↓ 0`", into the forms used in the proofs. -/
theorem exists_pos_eventually_le_of_forall_antitone {u : ℕ → ℝ≥0 → ℝ≥0∞}
    (h : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => u n (δ n)) atTop (𝓝 0))
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n in atTop, u n δ ≤ η := by
  by_contra hcon
  push Not at hcon
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, η < u n ((k + 1 : ℕ) : ℝ≥0)⁻¹ := fun k => by
    have := hcon ((k + 1 : ℕ) : ℝ≥0)⁻¹ (by positivity)
    simpa [not_le] using this
  obtain ⟨φ, hφ, hφu⟩ := extraction_forall_of_frequently hfreq
  set K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => φ k ≤ n) n with hKdef
  have hKmono : Monotone K := fun a b hab =>
    Nat.findGreatest_mono (fun k (hk : φ k ≤ a) => hk.trans hab) hab
  have hKφ : ∀ k, K (φ k) = k := fun k => by
    refine le_antisymm ?_ (Nat.le_findGreatest (hφ.id_le k) le_rfl)
    have := Nat.findGreatest_spec (P := fun j => φ j ≤ φ k) (hφ.id_le k) le_rfl
    exact hφ.le_iff_le.1 this
  set δ : ℕ → ℝ≥0 := fun n => ((K n + 1 : ℕ) : ℝ≥0)⁻¹ with hδdef
  have hδanti : Antitone δ := fun a b hab => by
    simp only [hδdef]
    gcongr
    exact_mod_cast hKmono hab
  have hKtop : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (φ k)] with n hn
    exact (hKφ k).symm.le.trans (hKmono hn)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp
      ((tendsto_add_atTop_nat 1).comp hKtop)
  have hlim := (h δ hδanti (fun n => by positivity) hδ0).comp hφ.tendsto_atTop
  have hev := (hlim.eventually (gt_mem_nhds hη))
  obtain ⟨k, hk⟩ := hev.exists
  have := hφu k
  simp only [Function.comp_apply, hδdef, hKφ] at hk
  exact absurd hk (not_lt.2 this.le)

/-! ### Symmetrization in probability for independent processes -/

section SymmetrizationProb

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ} {ι : Type*}

omit [MeasurableSpace 𝒳] in
/-- `sup_k |∑ eᵢ (gᵢ(xᵢ, k) − gᵢ(yᵢ, k))| ≤ sup_k |∑ eᵢ gᵢ(xᵢ, k)| + sup_k |∑ eᵢ gᵢ(yᵢ, k)|`. -/
theorem indepDiffSup_le_add (g : Fin m → 𝒳 → ι → ℝ) (e : Fin m → Bool) (x y : Fin m → 𝒳) :
    indepDiffSup g e (x, y) ≤ indepSignedSup g (x, e) + indepSignedSup g (y, e) := by
  refine iSup_le fun k => ?_
  calc ‖∑ i, boolSign (e i) * (g i (x i) k - g i (y i) k)‖ₑ
      = ‖∑ i, boolSign (e i) * g i (x i) k - ∑ i, boolSign (e i) * g i (y i) k‖ₑ := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        simp only [mul_sub]
    _ ≤ ‖∑ i, boolSign (e i) * g i (x i) k‖ₑ + ‖∑ i, boolSign (e i) * g i (y i) k‖ₑ :=
        eNorm_sub_le
    _ ≤ indepSignedSup g (x, e) + indepSignedSup g (y, e) :=
        add_le_add (le_iSup_of_le k le_rfl) (le_iSup_of_le k le_rfl)

/-- **The sign-swap step of symmetrization, for monotone transforms**: if `Φ` is nondecreasing
and `Φ(a + b) ≤ Ψ(a) + Ψ(b)`, then for an independent copy `y` of `x`,
`E* Φ(‖∑ᵢ (Zᵢ(xᵢ) − Zᵢ(yᵢ))‖_ι) ≤ 2 E* Ψ(‖∑ᵢ εᵢ Zᵢ(xᵢ)‖_ι)`.
This is the sign-swap step shared by Lemmas 2.3.1, 2.3.6 and 2.3.7 (van der Vaart and Wellner
(2023), pp. 172–176) for independent, non-identically distributed coordinates. The first step,
from the centered process to the difference `Zᵢ(xᵢ) − Zᵢ(yᵢ)`, differs: for the mean form
(`outerLIntegral_indepCenteredSup_le`, proved separately with `Φ = Ψ = id` in effect) it is
Jensen's inequality, and for the probability form (`measure_iSup_enorm_sum_sub_lt_le`, which
uses `Φ = 1{· > c/2}`, `Ψ = 1{· > c/4}`) it is a conditioning argument. -/
theorem outerLIntegral_comp_indepDiffSup_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] (g : Fin m → 𝒳 → ι → ℝ) {Φ Ψ : ℝ≥0∞ → ℝ≥0∞}
    (hΦ : Monotone Φ) (hΦΨ : ∀ a b, Φ (a + b) ≤ Ψ a + Ψ b) :
    outerLIntegral ((Measure.pi P).prod (Measure.pi P))
        (fun p => Φ (indepDiffSup g (fun _ => true) p)) ≤
      2 * outerLIntegral ((Measure.pi P).prod (rademacherMeasure m))
        (fun p => Ψ (indepSignedSup g p)) := by
  set Pn := Measure.pi P with hPn
  set ρ := rademacherMeasure m
  set μ₂ := Pn.prod Pn
  set S : (Fin m → 𝒳) × (Fin m → Bool) → ℝ≥0∞ := fun p => Ψ (indepSignedSup g p) with hS
  have h2 : ∀ e : Fin m → Bool,
      outerLIntegral μ₂ (fun p => Φ (indepDiffSup g (fun _ => true) p)) =
        outerLIntegral μ₂ (fun p => Φ (indepDiffSup g e p)) := fun e => by
    have : (fun p => Φ (indepDiffSup g e p)) =
        (fun p => Φ (indepDiffSup g (fun _ => true) p)) ∘ swapBySign e := by
      funext p
      simp only [Function.comp_apply]
      rw [← congrFun (indepDiffSup_comp_swapBySign g e) p]
      rfl
    rw [this, outerLIntegral_comp_involutive (measurePreserving_swapBySign_pi P e)
      (swapBySign_involutive e)]
  have h3 : outerLIntegral μ₂ (fun p => Φ (indepDiffSup g (fun _ => true) p)) ≤
      outerLIntegral (ρ.prod μ₂) fun q => Φ (indepDiffSup g q.1 q.2) := by
    calc outerLIntegral μ₂ (fun p => Φ (indepDiffSup g (fun _ => true) p))
        = ∫⁻ e, outerLIntegral μ₂ (fun p => Φ (indepDiffSup g (fun _ => true) p)) ∂ρ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ e, outerLIntegral μ₂ (fun p => Φ (indepDiffSup g e p)) ∂ρ := lintegral_congr h2
      _ ≤ outerLIntegral ρ (fun e => outerLIntegral μ₂ (fun p => Φ (indepDiffSup g e p))) :=
          lintegral_le_outerLIntegral _ _
      _ ≤ _ := outer_outer_le_outerLIntegral_prod (fun q => Φ (indepDiffSup g q.1 q.2))
  have h4 : ∀ q : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)),
      Φ (indepDiffSup g q.1 q.2) ≤ S (q.2.1, q.1) + S (q.2.2, q.1) := by
    rintro ⟨e, x, y⟩
    exact (hΦ (indepDiffSup_le_add g e x y)).trans (hΦΨ _ _)
  set E₁ : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) ≃ᵐ
      ((Fin m → 𝒳) × (Fin m → Bool)) × (Fin m → 𝒳) :=
    MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)) with hE₁
  have hE₁ : MeasurePreserving E₁ (ρ.prod μ₂) ((Pn.prod ρ).prod Pn) :=
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id Pn))).comp
      (measurePreserving_prodAssoc ρ Pn Pn).symm
  set E₀ : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) ≃ᵐ
      (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm with hE₀
  have hE₀ : MeasurePreserving E₀ (ρ.prod μ₂) (ρ.prod μ₂) :=
    (MeasurePreserving.id ρ).prod Measure.measurePreserving_swap
  have hX : outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1)) =
      outerLIntegral (Pn.prod ρ) S := by
    have : (fun q : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) => S (q.2.1, q.1)) =
        (S ∘ Prod.fst) ∘ E₁ := by
      funext q
      rfl
    rw [this, outerLIntegral_comp_measurableEquiv E₁ hE₁, outerLIntegral_comp_fst]
  have hY : outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.2, q.1)) =
      outerLIntegral (Pn.prod ρ) S := by
    have : (fun q : (Fin m → Bool) × ((Fin m → 𝒳) × (Fin m → 𝒳)) => S (q.2.2, q.1)) =
        (fun q => S (q.2.1, q.1)) ∘ E₀ := by
      funext q
      rfl
    rw [this, outerLIntegral_comp_measurableEquiv E₀ hE₀, hX]
  calc outerLIntegral μ₂ (fun p => Φ (indepDiffSup g (fun _ => true) p))
      ≤ outerLIntegral (ρ.prod μ₂) fun q => Φ (indepDiffSup g q.1 q.2) := h3
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1) + S (q.2.2, q.1)) :=
        outerLIntegral_mono h4
    _ ≤ outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.1, q.1)) +
          outerLIntegral (ρ.prod μ₂) (fun q => S (q.2.2, q.1)) := outerLIntegral_add_le _ _
    _ = 2 * outerLIntegral (Pn.prod ρ) S := by rw [hX, hY, two_mul]

/-- **Symmetrization in probability for independent processes** (van der Vaart and Wellner
(2023), Lemma 2.3.7, p. 176, with `μᵢ = aᵢ`, applied to the processes `Zᵢ − aᵢ`; the setting
of §2.11, p. 296): for independent coordinates `x₁, …, x_m` with laws `P₁, …, P_m`, processes
`Zᵢ(k) = gᵢ(xᵢ, k)` indexed by an arbitrary set `ι`, arbitrary centerings `aᵢ : ι → ℝ`, and
`β ≤ inf_k P(|∑ᵢ (Zᵢ(k) − aᵢ(k))| ≤ c/2)`,
`β P*(‖∑ᵢ (Zᵢ − aᵢ)‖_ι > c) ≤ 2 P*(‖∑ᵢ εᵢ Zᵢ‖_ι > c/4)`,
the right side on `(𝒳^m, ⊗ Pᵢ) × ({±1}^m, uniform)`. No measurability or integrability is
needed. The book's `β` has `P(… < c/2)`; the non-strict inequality here gives a larger `β`.
The case `aᵢ = E Zᵢ` is `measure_indepCenteredSup_lt_le`. -/
theorem measure_iSup_enorm_sum_sub_lt_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] (g : Fin m → 𝒳 → ι → ℝ) (a : Fin m → ι → ℝ)
    {c β : ℝ≥0∞} (hβ : ∀ k, β ≤ Measure.pi P {y | ‖∑ i, (g i (y i) k - a i k)‖ₑ ≤ c / 2}) :
    β * Measure.pi P {x | c < ⨆ k, ‖∑ i, (g i (x i) k - a i k)‖ₑ} ≤
      2 * ((Measure.pi P).prod (rademacherMeasure m)) {p | c / 4 < indepSignedSup g p} := by
  set Pn := Measure.pi P with hPn
  set A := {x : Fin m → 𝒳 | c < ⨆ k, ‖∑ i, (g i (x i) k - a i k)‖ₑ} with hA
  rcases A.eq_empty_or_nonempty with hAe | ⟨x₀, hx₀⟩
  · rw [hAe, measure_empty, mul_zero]
    exact zero_le
  have hβ1 : β ≠ ⊤ := by
    obtain ⟨k, -⟩ := lt_iSup_iff.1 (show c < ⨆ k, ‖∑ i, (g i (x₀ i) k - a i k)‖ₑ from hx₀)
    exact (((hβ k).trans prob_le_one).trans_lt ENNReal.one_lt_top).ne
  have h4 : c / 4 + c / 4 = c / 2 := by
    rw [ENNReal.div_add_div_same, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
  set Φ : ℝ≥0∞ → ℝ≥0∞ := (Ioi (c / 2)).indicator fun _ => 1 with hΦ
  set Ψ : ℝ≥0∞ → ℝ≥0∞ := (Ioi (c / 4)).indicator fun _ => 1 with hΨ
  have hΦm : Monotone Φ := fun a b hab => by
    simp only [hΦ, indicator_apply, mem_Ioi]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le hab) h2
    · exact zero_le
    · exact le_rfl
  have hΦΨ : ∀ a b, Φ (a + b) ≤ Ψ a + Ψ b := fun a b => by
    simp only [hΦ, hΨ, indicator_apply, mem_Ioi]
    split_ifs with h1 h2 h3 h3
    · exact le_add_right le_rfl
    · exact le_add_right le_rfl
    · exact le_add_left le_rfl
    · exact absurd ((add_le_add (not_lt.1 h2) (not_lt.1 h3)).trans
        h4.le) (not_le.2 h1)
    all_goals exact zero_le
  set D := indepDiffSup g (fun _ => true)
  have hpt : ∀ x, β * A.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
      outerLIntegral Pn (fun y => Φ (D (x, y))) := fun x => by
    by_cases hx : x ∈ A
    swap
    · rw [indicator_of_notMem hx, mul_zero]
      exact zero_le
    rw [indicator_of_mem hx, mul_one]
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 (show c < ⨆ k, ‖∑ i, (g i (x i) k - a i k)‖ₑ from hx)
    calc β ≤ Pn {y | ‖∑ i, (g i (y i) k - a i k)‖ₑ ≤ c / 2} := hβ k
      _ ≤ Pn {y | c / 2 < D (x, y)} := by
          refine measure_mono fun y (hy : _ ≤ c / 2) => ?_
          show c / 2 < D (x, y)
          by_contra hD
          push Not at hD
          have hsum : ∑ i, (g i (x i) k - a i k) =
              ∑ i, boolSign true * (g i (x i) k - g i (y i) k) +
                ∑ i, (g i (y i) k - a i k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [boolSign_true, one_mul]
            ring
          have hle : ‖∑ i, boolSign true * (g i (x i) k - g i (y i) k)‖ₑ ≤ D (x, y) :=
            le_iSup_of_le k le_rfl
          refine absurd hk (not_lt.2 ?_)
          calc ‖∑ i, (g i (x i) k - a i k)‖ₑ
              = ‖∑ i, boolSign true * (g i (x i) k - g i (y i) k) +
                  ∑ i, (g i (y i) k - a i k)‖ₑ := by rw [hsum]
            _ ≤ _ := eNorm_add_le _ _
            _ ≤ c / 2 + c / 2 := add_le_add (hle.trans hD) hy
            _ = c := ENNReal.add_halves c
      _ = outerLIntegral Pn (fun y => Φ (D (x, y))) := by
          rw [measure_eq_outerLIntegral_indicator]
          congr 1
  have hβc : β = ((β.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hβ1).symm
  calc β * Pn A = β * outerLIntegral Pn (A.indicator fun _ => 1) := by
        rw [measure_eq_outerLIntegral_indicator]
    _ = outerLIntegral Pn (fun x => β * A.indicator (fun _ => (1 : ℝ≥0∞)) x) := by
        rw [hβc, outerLIntegral_const_mul]
    _ ≤ outerLIntegral Pn (fun x => outerLIntegral Pn (fun y => Φ (D (x, y)))) :=
        outerLIntegral_mono hpt
    _ ≤ outerLIntegral (Pn.prod Pn) (fun p => Φ (D p)) :=
        outer_outer_le_outerLIntegral_prod (fun p => Φ (D p))
    _ ≤ 2 * outerLIntegral (Pn.prod (rademacherMeasure m)) (fun p => Ψ (indepSignedSup g p)) :=
        outerLIntegral_comp_indepDiffSup_le P g hΦm hΦΨ
    _ = 2 * (Pn.prod (rademacherMeasure m)) {p | c / 4 < indepSignedSup g p} := by
        rw [measure_eq_outerLIntegral_indicator]
        congr 2

/-- **Lemma 2.3.7 for independent processes with Bochner centring** (van der Vaart and Wellner
(2023), p. 176): `measure_iSup_enorm_sum_sub_lt_le` with `aᵢ = E Zᵢ`,
`β P*(‖∑ᵢ (Zᵢ − E Zᵢ)‖_ι > c) ≤ 2 P*(‖∑ᵢ εᵢ Zᵢ‖_ι > c/4)` whenever
`β ≤ inf_k P(|∑ᵢ (Zᵢ(k) − E Zᵢ(k))| ≤ c/2)`. `E Zᵢ(k)` is the Bochner integral (`0` if
undefined); no integrability is needed. -/
theorem measure_indepCenteredSup_lt_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] (g : Fin m → 𝒳 → ι → ℝ) {c β : ℝ≥0∞}
    (hβ : ∀ k, β ≤ Measure.pi P {y | ‖∑ i, (g i (y i) k - ∫ z, g i z k ∂P i)‖ₑ ≤ c / 2}) :
    β * Measure.pi P {x | c < indepCenteredSup P g x} ≤
      2 * ((Measure.pi P).prod (rademacherMeasure m)) {p | c / 4 < indepSignedSup g p} :=
  measure_iSup_enorm_sum_sub_lt_le P g (fun i k => ∫ z, g i z k ∂P i) hβ

-- Overlap: `measure_le_abs_sum_le_of_iIndepFun` (`Donsker/Sequential.lean`) is the same bound
-- for centered variables indexed by `ℕ` on one probability space; this is the product-space form.
/-- **Chebyshev's inequality for sums of independent variables**: for independent coordinates
with laws `Pᵢ` and `fᵢ ∈ L₂(Pᵢ)`,
`P(|∑ᵢ (fᵢ(yᵢ) − E fᵢ)| ≥ c) ≤ ∑ᵢ Var fᵢ / c²`. -/
theorem measure_le_abs_sum_sub_integral_le (P : Fin m → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {f : Fin m → 𝒳 → ℝ} (hf : ∀ i, MemLp (f i) 2 (P i))
    {c : ℝ} (hc : 0 < c) :
    Measure.pi P {y | c ≤ |∑ i, (f i (y i) - ∫ z, f i z ∂P i)|} ≤
      ENNReal.ofReal ((∑ i, variance (f i) (P i)) / c ^ 2) := by
  set Pn := Measure.pi P
  set Y : Fin m → (Fin m → 𝒳) → ℝ := fun i y => f i (y i) with hYdef
  have hYm : ∀ i, MemLp (Y i) 2 Pn := fun i =>
    (hf i).comp_measurePreserving (measurePreserving_eval P i)
  have hind : iIndepFun Y Pn := iIndepFun_pi fun i => (hf i).aestronglyMeasurable.aemeasurable
  have hsum : MemLp (∑ i, Y i) 2 Pn := memLp_finsetSum' _ fun i _ => hYm i
  have hYint : ∀ i, ∫ y, Y i y ∂Pn = ∫ z, f i z ∂P i := fun i =>
    integral_comp_eval (hf i).aestronglyMeasurable
  have hmean : Pn[∑ i, Y i] = ∑ i, ∫ z, f i z ∂P i := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hYm i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ => hYint i
  have hvar : variance (∑ i, Y i) Pn = ∑ i, variance (Y i) Pn :=
    IndepFun.variance_sum (fun i _ => hYm i) fun i _ j _ hij => hind.indepFun hij
  have hvle : ∀ i, variance (Y i) Pn ≤ variance (f i) (P i) := fun i => by
    have hmap := (measurePreserving_eval P i).map_eq
    refine le_of_eq ?_
    calc variance (Y i) Pn = variance (f i) ((Measure.pi P).map fun y => y i) :=
          (variance_map (by rw [hmap]; exact (hf i).aestronglyMeasurable.aemeasurable)
            (measurable_pi_apply i).aemeasurable).symm
      _ = variance (f i) (P i) := by rw [hmap]
  calc Pn {y | c ≤ |∑ i, (f i (y i) - ∫ z, f i z ∂P i)|}
      = Pn {y | c ≤ |(∑ i, Y i) y - Pn[∑ i, Y i]|} := by
        congr 1
        ext y
        simp only [mem_ofPred_eq]
        rw [hmean, Finset.sum_apply, Finset.sum_sub_distrib]
    _ ≤ ENNReal.ofReal (variance (∑ i, Y i) Pn / c ^ 2) := meas_ge_le_variance_div_sq hsum hc
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
        rw [hvar]
        exact Finset.sum_le_sum fun i _ => hvle i

end SymmetrizationProb

/-! ### Asymptotic equicontinuity under a random entropy condition in probability -/

section RandomEntropyProb

variable {T : Type*} [PseudoMetricSpace T]

/-- The random entropy modulus is nondecreasing in `δ`. -/
theorem entropyModulus_mono {k : ℕ} (v : T → EuclideanSpace ℝ (Fin k)) {δ δ' : ℝ}
    (h : δ ≤ δ') : entropyModulus v δ ≤ entropyModulus v δ' := by
  unfold entropyModulus
  exact iInf_mono fun θ => iInf_mono fun _ => iInf_mono' fun hadm =>
    ⟨fun s t hst => hadm s t (hst.trans_le h), le_rfl⟩

/-- On the event `θₙ = sup_{ρ(s,t)<δ} dₙ(s, t) ≤ θ`, the random entropy modulus is at most the
entropy integral `∫₀^θ ψ₂⁻¹(D(ε, T, dₙ)) dε` (proof of Theorem 2.11.1, p. 298: "for `ε > θₙ`
… the integrand vanishes"). -/
theorem entropyModulus_le_coveringIntegral {k : ℕ} (v : T → EuclideanSpace ℝ (Fin k)) {δ : ℝ}
    {θ : ℝ≥0} (hθ : 0 < θ) (h : ∀ s t, dist s t < δ → dist (v s) (v t) ≤ θ) :
    entropyModulus v δ ≤ coveringIntegral (psiExp 2) (range v) θ :=
  iInf_le_of_le θ (iInf_le_of_le hθ (iInf_le_of_le (fun s t hst => by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h s t hst)) le_rfl))

variable {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **Theorem 2.11.1, asymptotic equicontinuity, with the random entropy modulus in
probability** (van der Vaart and Wellner (2023), p. 297, proof pp. 297–298). Let `Z_{ni}` be
independent processes on `(𝒳ₙ^{m_n}, ⊗ P_{ni})` with `Z_{ni}(·, t) ∈ L₂`, centered sums
`Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})`, the measurability hypothesis of p. 296 (sign vectors in
`{±1}^{m_n}`), and
* (`L₂`-equicontinuity, the second hypothesis of the theorem, in `ε`-`δ` form) for every
  `γ > 0` there is `δ > 0` with `∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² ≤ γ` whenever `ρ(s, t) < δ`,
  eventually;
* (random entropy modulus in outer probability) for every `η > 0` there is `δ > 0` with
  `P*(entropyModulus(Zₙ, δ) > η) ≤ η` eventually.
Then `Xₙ` is asymptotically uniformly `ρ`-equicontinuous in probability.

The proof is the book's: Chebyshev's inequality and the `L₂` condition make
`P(|Xₙ(s) − Xₙ(t)| > ε/2) ≤ 1/2` for `ρ(s, t) < δ`, symmetrization in probability
(`measure_indepCenteredSup_lt_le`, Lemma 2.3.7) bounds `P*(sup_{ρ<δ} |Xₙ(s) − Xₙ(t)| > ε)` by
`4 P(sup_{ρ<δ} |∑ εᵢ (Z_{ni}(s) − Z_{ni}(t))| > ε/4)`, and conditionally on the data the chaining
bound `lintegral_closePairSup_le_entropyModulus` and Markov's inequality apply on the event where
the entropy modulus is small. The entropy modulus combines the book's entropy integral (2.11.2)
and the radius `θₙ`; `asymptoticallyEquicontinuous_of_randomEntropy` derives this hypothesis
from (2.11.2) and `θₙ → 0` in probability. No moment beyond `L₂` and no Lindeberg condition is
used. -/
theorem asymptoticallyEquicontinuous_of_entropyModulus_prob
    (hZ2 : ∀ n i t, MemLp (fun y => Z n i y t) 2 (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (hvar : ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s t, dist s t < δ →
      ∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i ≤ γ)
    (hent : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      Measure.pi (P n) {x | ENNReal.ofReal η < entropyModulus (pathVec (Z n) x) δ} ≤
        ENNReal.ofReal η) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop := by
  intro ε η hε hη
  set K : ℝ := (incrementRademacherConst : ℝ) with hKdef
  have hK : 0 < K := incrementRademacherConst_pos
  set η' : ℝ := η * ε / (8 * (ε + 4 * K)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨δ₁, hδ₁, hev₁⟩ := hvar (ε ^ 2 / 8) (by positivity)
  obtain ⟨δ₂, hδ₂, hev₂⟩ := hent η' hη'0
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨min δ₁ δ₂, hδ, lt_of_le_of_lt (limsup_le_of_le (h := ?_)
    (a := ENNReal.ofReal (η / 2))) ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))⟩
  filter_upwards [hev₁, hev₂] with n hn₁ hn₂
  set δ := min δ₁ δ₂ with hδdef
  set Pn := Measure.pi (P n) with hPn
  set ρ := rademacherMeasure (m n)
  set g := closePairIncr (Z n) δ with hg
  set c : ℝ≥0∞ := ENNReal.ofReal ε with hc
  have hc2 : c / 2 = ENNReal.ofReal (ε / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hc4 : c / 4 = ENNReal.ofReal (ε / 4) := by
    rw [ENNReal.ofReal_div_of_pos four_pos, ENNReal.ofReal_ofNat]
  have hZi : ∀ i t, Integrable (fun y => Z n i y t) (P n i) := fun i t =>
    (hZ2 n i t).integrable one_le_two
  -- the event lies in a level set of the centered supremum
  have hA : Pn {x | ∃ s t, dist s t < δ ∧ ε < |X n x s - X n x t|} ≤
      Pn {x | c < indepCenteredSup (P n) g x} :=
    measure_mono (setOf_dist_lt_subset_indepCenteredSup (P n) (Z n) hZi (X n) (hX n) δ hε.le)
  -- Chebyshev: `P(|∑ᵢ (gᵢ(k) − E gᵢ(k))| ≤ ε/2) ≥ 1/2` for every pair `k`
  have hβ : ∀ k, (2 : ℝ≥0∞)⁻¹ ≤
      Pn {y | ‖∑ i, (g i (y i) k - ∫ z, g i z k ∂P n i)‖ₑ ≤ c / 2} := by
    intro k
    have hg2 : ∀ i, MemLp (fun y => g i y k) 2 (P n i) := fun i =>
      (hZ2 n i k.1.1).sub (hZ2 n i k.1.2)
    have hsm : ∑ i, variance (fun y => g i y k) (P n i) ≤ ε ^ 2 / 8 :=
      (Finset.sum_le_sum fun i _ =>
        variance_le_expectation_sq (hg2 i).aestronglyMeasurable).trans
        (hn₁ _ _ (k.2.trans_le (min_le_left _ _)))
    have hcheb := measure_le_abs_sum_sub_integral_le (P n) hg2 (c := ε / 2) (by positivity)
    have hb : Pn {y | ε / 2 ≤ |∑ i, (g i (y i) k - ∫ z, g i z k ∂P n i)|} ≤ 2⁻¹ := by
      refine hcheb.trans ?_
      calc ENNReal.ofReal ((∑ i, variance (fun y => g i y k) (P n i)) / (ε / 2) ^ 2)
          ≤ ENNReal.ofReal ((ε ^ 2 / 8) / (ε / 2) ^ 2) := by gcongr
        _ = 2⁻¹ := by
            rw [show (ε ^ 2 / 8) / (ε / 2) ^ 2 = 2⁻¹ by field_simp; norm_num,
              ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    set S := {y : Fin (m n) → 𝒳 n | ε / 2 ≤ |∑ i, (g i (y i) k - ∫ z, g i z k ∂P n i)|}
    have hsub : 1 ≤ Pn S + Pn Sᶜ := by
      rw [← measure_univ (μ := Pn), ← union_compl_self S]
      exact measure_union_le _ _
    calc (2 : ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - Pn S := tsub_le_tsub_left hb 1
      _ ≤ Pn Sᶜ := tsub_le_iff_left.2 hsub
      _ ≤ _ := by
          refine measure_mono fun y hy => ?_
          have hy' : |∑ i, (g i (y i) k - ∫ z, g i z k ∂P n i)| < ε / 2 :=
            not_le.1 fun h => hy h
          show _ ≤ c / 2
          rw [hc2, ← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal hy'.le
  -- symmetrization in probability
  have hB : Pn {x | c < indepCenteredSup (P n) g x} ≤
      4 * (Pn.prod ρ) {p | c / 4 < indepSignedSup g p} := by
    have h := measure_indepCenteredSup_lt_le (P n) g hβ
    calc Pn {x | c < indepCenteredSup (P n) g x}
        = 2 * (2⁻¹ * Pn {x | c < indepCenteredSup (P n) g x}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (2 * (Pn.prod ρ) {p | c / 4 < indepSignedSup g p}) := by gcongr
      _ = 4 * (Pn.prod ρ) {p | c / 4 < indepSignedSup g p} := by
          rw [← mul_assoc]
          norm_num
  -- conditionally on the data: Markov's inequality and the chaining bound
  set E : (Fin (m n) → 𝒳 n) → ℝ≥0∞ := fun x => entropyModulus (pathVec (Z n) x) δ with hE
  set Kη : ℝ≥0∞ := ENNReal.ofReal (K * η' / (ε / 4)) with hKη
  have hSm : Measurable (indepSignedSup g) :=
    measurable_from_prod_countable_left (hmeas n δ hδ)
  have hC : (Pn.prod ρ) {p | c / 4 < indepSignedSup g p} ≤
      Pn {x | ENNReal.ofReal η' < E x} + Kη := by
    rw [Measure.prod_apply (measurableSet_lt measurable_const hSm)]
    have hpt : ∀ x, ρ (Prod.mk x ⁻¹' {p | c / 4 < indepSignedSup g p}) ≤
        {x | ENNReal.ofReal η' < E x}.indicator (fun _ => (1 : ℝ≥0∞)) x + Kη := fun x => by
      by_cases hx : ENNReal.ofReal η' < E x
      · rw [indicator_of_mem (show x ∈ {x | ENNReal.ofReal η' < E x} from hx)]
        exact prob_le_one.trans le_self_add
      rw [indicator_of_notMem (show x ∉ {x | ENNReal.ofReal η' < E x} from hx), zero_add]
      push Not at hx
      have hc40 : c / 4 ≠ 0 := by
        rw [hc4]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have hcond : ∫⁻ e, indepSignedSup g (x, e) ∂ρ ≤ incrementRademacherConst * E x :=
        lintegral_closePairSup_le_entropyModulus (pathVec (Z n) x) δ
      calc ρ (Prod.mk x ⁻¹' {p | c / 4 < indepSignedSup g p})
          ≤ ρ {e | c / 4 ≤ indepSignedSup g (x, e)} :=
            measure_mono fun e (he : c / 4 < _) => show c / 4 ≤ _ from he.le
        _ ≤ (∫⁻ e, indepSignedSup g (x, e) ∂ρ) / (c / 4) :=
            meas_ge_le_lintegral_div (hSm.comp measurable_prodMk_left).aemeasurable hc40
              (by rw [hc4]; exact ENNReal.ofReal_ne_top)
        _ ≤ (incrementRademacherConst * ENNReal.ofReal η') / (c / 4) := by
            gcongr
            exact hcond.trans (by gcongr)
        _ = Kη := by
            rw [hKη, hc4, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_div_of_pos (by positivity)]
    calc ∫⁻ x, ρ (Prod.mk x ⁻¹' {p | c / 4 < indepSignedSup g p}) ∂Pn
        ≤ ∫⁻ x, ({x | ENNReal.ofReal η' < E x}.indicator (fun _ => (1 : ℝ≥0∞)) x + Kη) ∂Pn :=
          lintegral_mono hpt
      _ ≤ outerLIntegral Pn
          (fun x => {x | ENNReal.ofReal η' < E x}.indicator (fun _ => (1 : ℝ≥0∞)) x + Kη) :=
          lintegral_le_outerLIntegral _ _
      _ ≤ outerLIntegral Pn ({x | ENNReal.ofReal η' < E x}.indicator fun _ => (1 : ℝ≥0∞)) +
          outerLIntegral Pn (fun _ => Kη) := outerLIntegral_add_le _ _
      _ = Pn {x | ENNReal.ofReal η' < E x} + Kη := by
          rw [← measure_eq_outerLIntegral_indicator,
            outerLIntegral_of_measurable measurable_const, lintegral_const, measure_univ,
            mul_one]
  have hD : Pn {x | ENNReal.ofReal η' < E x} ≤ ENNReal.ofReal η' :=
    by
      refine le_trans (measure_mono ?_) hn₂
      intro x hx
      change ENNReal.ofReal η' < E x at hx
      exact hx.trans_le (entropyModulus_mono (pathVec (Z n) x) (min_le_right δ₁ δ₂))
  have hfin : (Pn.prod ρ) {p | c / 4 < indepSignedSup g p} ≤ ENNReal.ofReal η' + Kη :=
    hC.trans (add_le_add hD le_rfl)
  calc Pn {x | ∃ s t, dist s t < δ ∧ ε < |X n x s - X n x t|}
      ≤ 4 * (ENNReal.ofReal η' + Kη) := hA.trans (hB.trans (by gcongr))
    _ = ENNReal.ofReal (η / 2) := by
        rw [hKη, ← ENNReal.ofReal_add hη'0.le (by positivity),
          show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by rw [ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [hη']
        field_simp
        ring

/-- **Theorem 2.11.1, asymptotic equicontinuity, with `θₙ → 0` in probability assumed**
(van der Vaart and Wellner (2023), p. 297), under the book's entropy condition. Let `Z_{ni}`
be independent processes on `(𝒳ₙ^{m_n}, ⊗ P_{ni})`, indexed by a semimetric space `(T, ρ)`, with
`Z_{ni}(·, t) ∈ L₂`, centered sums `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` and the measurability hypothesis of
p. 296. Assume, for every nonincreasing sequence of positive numbers `δₙ → 0`:
* `sup_{ρ(s,t)<δₙ} ∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² → 0` (the book's second hypothesis);
* `∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε → 0` in outer probability (the book's (2.11.2), in the library's
  convention: packing numbers of the range of `x ↦ (Z_{ni}(xᵢ, t))ᵢ ∈ ℝ^{m_n}`, which are those
  of `(T, dₙ)`, and `ψ₂⁻¹(m) = √(log(1 + m))`);
* `θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in outer probability.
Then `Xₙ` is asymptotically uniformly `ρ`-equicontinuous in probability.

**Deviation.** The book derives `θₙ → 0` from the Lindeberg condition on norms, the `L₂`
hypothesis and (2.11.2) (p. 298, through Hoffmann-Jørgensen's inequality, Proposition A.1.5,
and Lemma 2.3.6). A derivation is
`tendsto_measure_dist_pathVec_of_randomEntropy_of_measurable` (under the book's measurability
hypotheses); `θₙ → 0` is a hypothesis here.
In turn the Lindeberg condition is not used for equicontinuity. For i.i.d. changing classes it is
derived in `tendsto_measure_dist_pathVec_changingClassArray` (`Donsker/ChangingClasses.lean`).
The book's (2.11.2), with covering numbers and `√(log N)`, implies the library's form, since
`D(ε) ≤ N(ε/2)` and `√(log(1 + N)) ≤ √(log 2) + √(log N)` for `N ≥ 1`; that comparison is not
formalized. -/
theorem asymptoticallyEquicontinuous_of_randomEntropy
    (hZ2 : ∀ n i t, MemLp (fun y => Z n i y t) 2 (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    (hθ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
        η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}) atTop (𝓝 0)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop := by
  refine asymptoticallyEquicontinuous_of_entropyModulus_prob hZ2 hX hmeas ?_ ?_
  · intro γ hγ
    obtain ⟨δ, hδ, hev⟩ := exists_pos_eventually_le_of_forall_antitone
      (u := fun n δ => ⨆ (s : T) (t : T) (_ : dist s t < (δ : ℝ)),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) hL2
      (ENNReal.ofReal_pos.2 hγ)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev] with n hn s t hst
    have := (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))).trans hn
    exact (ENNReal.ofReal_le_ofReal_iff hγ.le).1 this
  · intro η hη
    obtain ⟨θ, hθ0, hevθ⟩ := exists_pos_eventually_le_of_forall_antitone
      (u := fun n θ => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) θ})
      (fun δ h1 h2 h3 => hJ δ h1 h2 h3 η hη) (ENNReal.ofReal_pos.2 (half_pos hη))
    obtain ⟨δ, hδ, hevδ⟩ := exists_pos_eventually_le_of_forall_antitone
      (u := fun n δ => Measure.pi (P n) {x | ∃ s t, dist s t < δ ∧
        (θ : ℝ) < dist (pathVec (Z n) x s) (pathVec (Z n) x t)})
      (fun δ h1 h2 h3 => hθ δ h1 h2 h3 θ hθ0) (ENNReal.ofReal_pos.2 (half_pos hη))
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hevθ, hevδ] with n hn1 hn2
    calc Measure.pi (P n) {x | ENNReal.ofReal η < entropyModulus (pathVec (Z n) x) δ}
        ≤ Measure.pi (P n) ({x | ENNReal.ofReal η <
            coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) θ} ∪
          {x | ∃ s t, dist s t < δ ∧
            (θ : ℝ) < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}) := by
          refine measure_mono fun x hx => ?_
          have hx' : ENNReal.ofReal η < entropyModulus (pathVec (Z n) x) δ := hx
          by_contra hcon
          simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hcon
          exact absurd hx' (not_lt.2 ((entropyModulus_le_coveringIntegral _ hθ0
            fun s t hst => hcon.2 s t hst).trans hcon.1))
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
          (measure_union_le _ _).trans (add_le_add hn1 hn2)
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

end RandomEntropyProb

/-! ### Theorem 2.11.1: weak convergence -/

section WeakConvergence

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

omit [PseudoMetricSpace T] in
/-- A square-integrable envelope `G ≥ |W(·, t)|` makes every `W(·, t)` square integrable. -/
theorem memLp_two_of_abs_le_envelope {𝒳' : Type*} [MeasurableSpace 𝒳'] {Q : Measure 𝒳'}
    {W : 𝒳' → T → ℝ} {G : 𝒳' → ℝ} (hWm : ∀ t, Measurable fun y => W y t) (hG2 : MemLp G 2 Q)
    (hG : ∀ y t, |W y t| ≤ G y) (t : T) : MemLp (fun y => W y t) 2 Q :=
  hG2.of_le (hWm t).aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hG y t).trans (le_abs_self _))

/-- **Theorem 2.11.1 with the random entropy condition in probability, arbitrary marginal
limits** (van der Vaart and Wellner (2023), p. 297). Under the hypotheses of
`asymptoticallyEquicontinuous_of_randomEntropy` on a totally bounded `(T, ρ)`, if the
finite-dimensional marginals of `Xₙ` converge weakly to laws `Lm k c`, then `Xₙ` converges
weakly in `ℓ^∞(T)` to a tight Borel law with these marginals, and almost all of its paths are
uniformly `ρ`-continuous (Theorems 1.5.4, 1.5.7, Addendum 1.5.8). The Gaussian form, with the
marginals from the Lindeberg condition, is `exists_weakConv_of_randomEntropy`. -/
theorem exists_weakConv_of_randomEntropy_of_marginals [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (hZ2 : ∀ n i t, MemLp (fun y => Z n i y t) 2 (P n i))
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    (hθ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
        η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}) atTop (𝓝 0))
    (Lm : ∀ k, (Fin k → T) → Measure (EuclideanSpace ℝ (Fin k)))
    (hmarg : ∀ k (c : Fin k → T), WeakConv (fun n => Measure.pi (P n))
      (fun n x => coordVec c (X n x)) atTop (Lm k c)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(Lm k c)) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_equicontinuous hT
    (asymptoticallyEquicontinuous_of_randomEntropy hZ2 hX hmeas hL2 hJ hθ) Lm hmarg

/-- **Theorem 2.11.1 (random entropy CLT) with `θₙ → 0` in probability assumed** (van der
Vaart and Wellner (2023), p. 297), with the entropy condition (2.11.2) in outer probability.
For each `n` let `Z_{n1}, …, Z_{n m_n}` be independent processes indexed by a totally bounded
semimetric space `(T, ρ)`, on `(𝒳ₙ^{m_n}, ⊗ P_{ni})` (`Z_{ni}(t) = Z n i (xᵢ, t)`, p. 296), with the
measurability hypothesis of p. 296, and assume:
* the Lindeberg condition on norms, through a measurable envelope `G_{ni} ≥ |Z_{ni}(·, t)|`
  (e.g. a measurable cover of `‖Z_{ni}‖_T`) with `E G_{ni}² < ∞` and
  `∑ᵢ E G_{ni}² 1{G_{ni} > η} → 0` for every `η > 0`;
* `sup_{ρ(s,t)<δₙ} ∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² → 0` for every `δₙ ↓ 0`;
* (2.11.2): `∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε → 0` in outer probability for every `δₙ ↓ 0`;
* `θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in outer probability for every `δₙ ↓ 0`;
* the covariance functions converge pointwise to `K`.
Then `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` converges weakly in `ℓ^∞(T)` to a tight Borel law whose
marginals are the centered Gaussian laws `N(0, (K(tⱼ, tₗ))ⱼₗ)`, and almost all of its paths are
uniformly `ρ`-continuous.

**Deviations** (see `asymptoticallyEquicontinuous_of_randomEntropy`): the convergence `θₙ → 0`,
which the book proves from the other hypotheses with Hoffmann-Jørgensen's inequality, is a
hypothesis; entropy integrals use the library's convention; the Lindeberg condition is stated
through a measurable envelope. The marginal convergence is the book's Lindeberg–Feller step
(`weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope`). -/
theorem exists_weakConv_of_randomEntropy [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hG2 : ∀ n i, MemLp (G n i) 2 (P n i))
    (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    (hθ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
        η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_randomEntropy_of_marginals hT
    (fun n i => memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i)) hX hmeas hL2 hJ hθ _
    fun k c => weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope hZm hX G hG2 hG hGL
      hK k c

/-- **Theorem 2.11.1 with the random entropy condition in mean and Gaussian marginals**: the
equicontinuity of `asymptoticallyEquicontinuous_of_entropyModulus` (for every `η > 0` there is
`δ > 0` with `E* entropyModulus(Zₙ, δ) ≤ η` eventually) on a totally bounded `(T, ρ)`, combined
with the book's marginal step (p. 297: the Lindeberg condition on norms, through a measurable
envelope, and convergence of the covariance functions, via the Lindeberg–Feller theorem). Then
`Xₙ` converges weakly in `ℓ^∞(T)` to a tight Borel law with marginals `N(0, (K(tⱼ, tₗ))ⱼₗ)` and
almost all paths uniformly `ρ`-continuous. Here no `L₂`-equicontinuity hypothesis is needed. -/
theorem exists_weakConv_of_entropyModulus_of_lindeberg [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin (m n) → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (Z n) δ) (x, e))
    (hent : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (Measure.pi (P n)) (fun x => entropyModulus (pathVec (Z n) x) δ) ≤
        ENNReal.ofReal η)
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hG2 : ∀ n i, MemLp (G n i) 2 (P n i))
    (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_equicontinuous hT
    (asymptoticallyEquicontinuous_of_entropyModulus hZm
      (fun n i t => (memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i) t).integrable
        one_le_two) hX hmeas hent) _
    fun k c => weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope hZm hX G hG2 hG hGL
      hK k c

end WeakConvergence

/-! ### Lipschitz processes satisfy the hypotheses of Theorem 2.11.1 -/

section Lipschitz

variable {T : Type*} [PseudoMetricSpace T]

/-- The entropy integral `∫₀^δ ψ⁻¹(D(ε, A)) dε` is nondecreasing in the radius `δ`. -/
theorem coveringIntegral_mono_radius {Y : Type*} [PseudoEMetricSpace Y] (ψ : ℝ → ℝ) (A : Set Y)
    {a b : ℝ≥0} (h : a ≤ b) : coveringIntegral ψ A a ≤ coveringIntegral ψ A b :=
  lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast h))

/-- **The random entropy integral of Lipschitz processes**: if `|Zᵢ(s) − Zᵢ(t)| ≤ Mᵢ ρ(s, t)`,
then with `L = (∑ᵢ Mᵢ²)^{1/2}`,
`∫₀^δ ψ₂⁻¹(D(ε, T, dₙ)) dε ≤ (L + 1) ∫₀^δ ψ₂⁻¹(D(ε, T, ρ)) dε`
(cf. `entropyModulus_pathVec_le`). -/
theorem coveringIntegral_range_pathVec_le {𝒳' : Type*} {k : ℕ} {W : Fin k → 𝒳' → T → ℝ}
    {M : Fin k → 𝒳' → ℝ} (hM : ∀ i y s t, |W i y s - W i y t| ≤ M i y * dist s t)
    (x : Fin k → 𝒳') (δ : ℝ≥0) :
    coveringIntegral (psiExp 2) (range (pathVec W x)) δ ≤
      ENNReal.ofReal (√(∑ i, M i (x i) ^ 2) + 1) *
        coveringIntegral (psiExp 2) (univ : Set T) δ := by
  set L : ℝ≥0 := (√(∑ i, M i (x i) ^ 2)).toNNReal + 1 with hLdef
  have hL : 0 < L := add_pos_of_nonneg_of_pos zero_le one_pos
  have hL1 : 1 ≤ L := le_add_of_nonneg_left zero_le
  have hLc : (L : ℝ) = √(∑ i, M i (x i) ^ 2) + 1 := by
    rw [hLdef, NNReal.coe_add, Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_one]
  have hLr : ENNReal.ofReal (√(∑ i, M i (x i) ^ 2) + 1) = L := by
    rw [← hLc, ENNReal.ofReal_coe_nnreal]
  have hlip : ∀ s t, edist (pathVec W x s) (pathVec W x t) ≤ L * edist s t := fun s t => by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ((dist_pathVec_le hM x s t).trans ?_)
    rw [hLc]
    nlinarith [dist_nonneg (x := s) (y := t)]
  rw [hLr]
  calc coveringIntegral (psiExp 2) (range (pathVec W x)) δ
      ≤ coveringIntegral (psiExp 2) (range (pathVec W x)) (L * δ) :=
        coveringIntegral_mono_radius _ _ (le_mul_of_one_le_left zero_le hL1)
    _ ≤ L * coveringIntegral (psiExp 2) (univ : Set T) δ := by
        rw [← image_univ]
        exact coveringIntegral_image_le_of_lipschitz hL hlip univ δ

variable {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

omit [∀ n i, IsProbabilityMeasure (P n i)] in
/-- **`L₂`-equicontinuity of Lipschitz processes**: if `|Z_{ni}(s) − Z_{ni}(t)| ≤ M_{ni} ρ(s, t)`
and `∑ᵢ E M_{ni}² ≤ C` eventually, then `sup_{ρ(s,t)<δₙ} ∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² → 0` for every
`δₙ → 0` (the second hypothesis of Theorem 2.11.1 in the setting of Example 2.11.13, p. 304). -/
theorem tendsto_iSup_sum_integral_sq_of_lipschitz
    (hZ2 : ∀ n i t, MemLp (fun y => Z n i y t) 2 (P n i)) (M : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hMC : ∀ᶠ n in atTop, ∑ i, ∫⁻ y, ENNReal.ofReal (M n i y ^ 2) ∂P n i ≤ C)
    {δ : ℕ → ℝ≥0} (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
      ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => C * ENNReal.ofReal ((δ n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal ((δ n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have := ((NNReal.continuous_coe.tendsto 0).comp hδ0).pow 2
      convert (ENNReal.continuous_ofReal.tendsto _).comp this using 2
      all_goals first | rfl | (rw [NNReal.coe_zero]; norm_num)
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hMC] with n hn
  refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
  have hint : ∀ i, Integrable (fun y => (Z n i y s - Z n i y t) ^ 2) (P n i) := fun i =>
    ((hZ2 n i s).sub (hZ2 n i t)).integrable_sq
  have hpt : ∀ i y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ≤
      ENNReal.ofReal (M n i y ^ 2) * ENNReal.ofReal ((δ n : ℝ) ^ 2) := fun i y => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hM n i y s t
    have h0 : 0 ≤ M n i y * dist s t := (abs_nonneg _).trans h1
    calc (Z n i y s - Z n i y t) ^ 2 = |Z n i y s - Z n i y t| ^ 2 := (sq_abs _).symm
      _ ≤ (M n i y * dist s t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M n i y ^ 2 * dist s t ^ 2 := mul_pow _ _ _
      _ ≤ M n i y ^ 2 * (δ n : ℝ) ^ 2 := by
          gcongr
  calc ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)
      = ∑ i, ∫⁻ y, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ∂P n i := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ fun y => sq_nonneg _)
    _ ≤ ∑ i, ∫⁻ y, ENNReal.ofReal (M n i y ^ 2) * ENNReal.ofReal ((δ n : ℝ) ^ 2) ∂P n i :=
        Finset.sum_le_sum fun i _ => lintegral_mono fun y => hpt i y
    _ = (∑ i, ∫⁻ y, ENNReal.ofReal (M n i y ^ 2) ∂P n i) * ENNReal.ofReal ((δ n : ℝ) ^ 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ C * ENNReal.ofReal ((δ n : ℝ) ^ 2) := by gcongr

/-- **`θₙ → 0` for Lipschitz processes**: if `|Z_{ni}(s) − Z_{ni}(t)| ≤ M_{ni} ρ(s, t)` and
`E*(∑ᵢ M_{ni}²)^{1/2} ≤ C` eventually (implied by the book's `∑ᵢ E M_{ni}² = O(1)` for
measurable `M_{ni}`, `outerLIntegral_sqrt_sum_sq_le`), then
`θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in outer probability for every `δₙ → 0`, since
`θₙ ≤ (∑ᵢ M_{ni}²)^{1/2} δₙ`. -/
theorem tendsto_measure_dist_pathVec_of_lipschitz (M : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hMC : ∀ᶠ n in atTop, outerLIntegral (Measure.pi (P n))
      (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) ≤ C)
    {δ : ℕ → ℝ≥0} (hδpos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => C * ENNReal.ofReal ((δ n : ℝ) / η)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal ((δ n : ℝ) / η)) atTop (𝓝 0) := by
      have := ((NNReal.continuous_coe.tendsto 0).comp hδ0).div_const η
      convert (ENNReal.continuous_ofReal.tendsto _).comp this using 2
      all_goals first | rfl | (rw [NNReal.coe_zero]; norm_num)
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hMC] with n hn
  have hδn : (0 : ℝ) < δ n := hδpos n
  have hc0 : ENNReal.ofReal (η / δ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
        η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}
      ≤ Measure.pi (P n) {x | ENNReal.ofReal (η / δ n) <
          ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))} := by
        refine measure_mono fun x ⟨s, t, hst, hd⟩ => ?_
        show ENNReal.ofReal (η / δ n) < ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))
        have h1 := dist_pathVec_le (hM n) x s t
        have h2 : η < √(∑ i, M n i (x i) ^ 2) * δ n :=
          hd.trans_le (h1.trans (mul_le_mul_of_nonneg_left hst.le (Real.sqrt_nonneg _)))
        refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_
        rwa [div_lt_iff₀ hδn]
    _ ≤ outerLIntegral (Measure.pi (P n))
          (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) / ENNReal.ofReal (η / δ n) :=
        measure_lt_le_outerLIntegral_div _ _ hc0 ENNReal.ofReal_ne_top
    _ ≤ C / ENNReal.ofReal (η / δ n) := by gcongr
    _ = C * ENNReal.ofReal ((δ n : ℝ) / η) := by
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]

/-- **The entropy condition (2.11.2) for Lipschitz processes**: if
`|Z_{ni}(s) − Z_{ni}(t)| ≤ M_{ni} ρ(s, t)`, `E*(∑ᵢ M_{ni}²)^{1/2} ≤ C` eventually, and
`∫₀^{δ₀} ψ₂⁻¹(D(ε, T, ρ)) dε < ∞` for some `δ₀ > 0`, then
`∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε → 0` in outer probability for every `δₙ → 0`
(`coveringIntegral_range_pathVec_le`). -/
theorem tendsto_measure_coveringIntegral_range_of_lipschitz (M : ∀ n, Fin (m n) → 𝒳 n → ℝ)
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hMC : ∀ᶠ n in atTop, outerLIntegral (Measure.pi (P n))
      (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) ≤ C)
    {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (hJ : coveringIntegral (psiExp 2) (univ : Set T) δ₀ ≠ ⊤)
    {δ : ℕ → ℝ≥0} (hδ0 : Tendsto δ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
      coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0) := by
  have hR : Tendsto (fun k : ℕ => C * (k : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨k, hkε, hk1⟩ := ((ENNReal.tendsto_nhds_zero.1 hR ε hε).and
    (eventually_ge_atTop 1)).exists
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk1)
  set j : ℝ≥0∞ := ENNReal.ofReal η / ((k : ℝ≥0∞) + 1) with hj
  have hj0 : j ≠ 0 := (ENNReal.div_pos (ENNReal.ofReal_pos.2 hη).ne' (by simp)).ne'
  obtain ⟨δ', hδ', -, hJδ'⟩ := exists_coveringIntegral_le hδ₀ hJ hj0
  filter_upwards [hMC, hδ0.eventually (ge_mem_nhds hδ')] with n hn hδn
  have hJn : coveringIntegral (psiExp 2) (univ : Set T) (δ n) ≤ j :=
    (coveringIntegral_mono_radius _ _ hδn).trans hJδ'
  calc Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}
      ≤ Measure.pi (P n) {x | (k : ℝ≥0∞) < ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))} := by
        refine measure_mono fun x hx => ?_
        replace hx : ENNReal.ofReal η <
            coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n) := hx
        show (k : ℝ≥0∞) < _
        by_contra hL
        push Not at hL
        refine absurd hx (not_lt.2 ?_)
        calc coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)
            ≤ ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2) + 1) *
                coveringIntegral (psiExp 2) (univ : Set T) (δ n) :=
              coveringIntegral_range_pathVec_le (hM n) x (δ n)
          _ ≤ ((k : ℝ≥0∞) + 1) * j := by
              gcongr
              rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) zero_le_one, ENNReal.ofReal_one]
              gcongr
          _ = ENNReal.ofReal η := by
              rw [hj, ENNReal.mul_div_cancel (by simp) (by simp)]
    _ ≤ outerLIntegral (Measure.pi (P n))
          (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) / (k : ℝ≥0∞) :=
        measure_lt_le_outerLIntegral_div _ _ hk0 (ENNReal.natCast_ne_top k)
    _ ≤ C / (k : ℝ≥0∞) := by gcongr
    _ ≤ ε := by rw [div_eq_mul_inv]; exact hkε

/-- **Example 2.11.13 (the Jain–Marcus theorem) through Theorem 2.11.1 with the entropy
condition in probability** (van der Vaart and Wellner (2023), p. 304). Let
`|Z_{ni}(s) − Z_{ni}(t)| ≤ M_{ni} ρ(s, t)` with measurable `M_{ni}`, `∑ᵢ E M_{ni}² ≤ C`
eventually (the book's `O(1)`), `∫₀^{δ₀} ψ₂⁻¹(D(ε, T, ρ)) dε < ∞`, the Lindeberg condition on
a square-integrable envelope `G_{ni} ≥ |Z_{ni}(·, t)|`, and convergent covariance functions.
Then `Xₙ` converges weakly in `ℓ^∞(T)` to a tight Gaussian limit with a.s. uniformly
`ρ`-continuous paths. All hypotheses of `exists_weakConv_of_randomEntropy` are verified here,
so this is also its non-vacuity in the general Lipschitz setting. (The same conclusion under
weaker hypotheses is `exists_weakConv_of_lipschitz_of_lindeberg_envelope`, via the mean form.)
The route differs from the book's, which derives Example 2.11.13 from the bracketing
Theorems 2.11.9 and 2.11.11; here it goes through Theorem 2.11.1. -/
theorem exists_weakConv_of_lipschitz_of_randomEntropy [Nonempty T]
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (M : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hMm : ∀ n i, Measurable (M n i))
    (hM : ∀ n i y s t, |Z n i y s - Z n i y t| ≤ M n i y * dist s t)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hMC : ∀ᶠ n in atTop, ∑ i, ∫⁻ y, ENNReal.ofReal (M n i y ^ 2) ∂P n i ≤ C)
    {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) (hJ : coveringIntegral (psiExp 2) (univ : Set T) δ₀ ≠ ⊤)
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hG2 : ∀ n i, MemLp (G n i) 2 (P n i))
    (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have hT := totallyBounded_of_coveringIntegral_ne_top hδ₀ hJ
  have hZ2 : ∀ n i t, MemLp (fun y => Z n i y t) 2 (P n i) := fun n i =>
    memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i)
  have hC' : C ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  have hMC' : ∀ᶠ n in atTop, outerLIntegral (Measure.pi (P n))
      (fun x => ENNReal.ofReal (√(∑ i, M n i (x i) ^ 2))) ≤ C ^ (1 / 2 : ℝ) := by
    filter_upwards [hMC] with n hn
    exact (outerLIntegral_sqrt_sum_sq_le (P n) (hMm n)).trans
      (ENNReal.rpow_le_rpow hn (by norm_num))
  exact exists_weakConv_of_randomEntropy hT hZm hX
    (fun n δ _ e => measurable_indepSignedSup_of_lipschitz (hZm n) (hM n) hT.isSeparable δ e)
    G hG2 hG hGL
    (fun δ _ _ hδ0 => tendsto_iSup_sum_integral_sq_of_lipschitz hZ2 M hM hC hMC hδ0)
    (fun δ _ _ hδ0 η hη =>
      tendsto_measure_coveringIntegral_range_of_lipschitz M hM hC' hMC' hδ₀ hJ hδ0 hη)
    (fun δ _ hδpos hδ0 η hη =>
      tendsto_measure_dist_pathVec_of_lipschitz M hM hC' hMC' hδpos hδ0 hη) hK

end Lipschitz

/-! ### Non-vacuity on `[0, 1]` -/

section UnitInterval

/-- **Non-vacuity of `exists_weakConv_of_randomEntropy`** (through
`exists_weakConv_of_lipschitz_of_randomEntropy`) on `T = [0, 1]` with `ρ(s, t) = |s − t|`: for
i.i.d. real `x₁, x₂, …` with law `Q`, mean `a`, `σ² = E (x − a)²` and `E x² < ∞`, the processes
`Z_{ni}(x, t) = n^{-1/2} xᵢ t` (`i < n`) satisfy every hypothesis of Theorem 2.11.1 in the form
formalized here (Lindeberg condition for the envelopes `G_{ni} = n^{-1/2} |xᵢ|`,
`L₂`-equicontinuity, (2.11.2) and `θₙ → 0` in probability, covariances `s t σ²`). Hence
`Xₙ(t) = t n^{-1/2} ∑ᵢ (xᵢ − a)` converges weakly in `ℓ^∞([0, 1])` to a tight law with marginals
`N(0, (tⱼ tₗ σ²)ⱼₗ)`. The example is rank one (every `Xₙ` is a random multiple of `t ↦ t`), so it
only shows that the hypotheses are jointly satisfiable with a non-degenerate limit. -/
theorem exists_weakConv_unitInterval_randomEntropy_example (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ2 : MemLp (fun y : ℝ => y) 2 Q) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n x => unitLinearPath ((√(n : ℝ))⁻¹ * ∑ i, (x i - ∫ y, y ∂Q))) atTop ν ∧
      ∀ k (c : Fin k → Icc (0 : ℝ) 1) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun j l => (c j : ℝ) * c l * ∫ y, (y - ∫ y', y' ∂Q) ^ 2 ∂Q)) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  set a : ℝ := ∫ y, y ∂Q with ha
  set σ2 : ℝ := ∫ y, (y - a) ^ 2 ∂Q with hσ2
  set c : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ with hcdef
  have hQl : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q ≠ ⊤ := hQ2.integrable_sq.lintegral_lt_top.ne
  have hMm : ∀ (n : ℕ) (i : Fin n), Measurable fun y : ℝ => |c n * y| :=
    fun n i => continuous_abs.measurable.comp (measurable_id.const_mul _)
  have hZm : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1), Measurable fun y : ℝ => c n * y * t :=
    fun n i t => (measurable_id.const_mul _).mul_const _
  have hZint : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1), ∫ y, c n * y * t ∂Q = c n * a * t := by
    intro n t; rw [integral_mul_const, integral_const_mul]
  refine Exists.imp (fun ν h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
    (exists_weakConv_of_lipschitz_of_randomEntropy
    (T := Icc (0 : ℝ) 1) (m := fun n => n) (𝒳 := fun _ => ℝ) (P := fun _ _ => Q)
    (Z := fun n _ y t => c n * y * t)
    (X := fun n x => unitLinearPath (c n * ∑ i, (x i - a))) hZm ?_
    (fun n _ y => |c n * y|) hMm (fun n i y s t => abs_mul_sub_mul_le_unit _ _ s t)
    (C := ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q) hQl (Eventually.of_forall fun n => ?_)
    one_pos (coveringIntegral_Icc_ne_top 1)
    (fun n _ y => |c n * y|) (fun n i => (hQ2.const_mul (c n)).abs) ?_ ?_
    (K := fun s t => (s : ℝ) * t * σ2) ?_)
  · intro n x t
    simp only [unitLinearPath_apply, hZint]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hsq : ∀ y : ℝ, ENNReal.ofReal (|c n * y| ^ 2) =
        ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (y ^ 2) := fun y => by
      rw [sq_abs, mul_pow, hcdef, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    calc (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q
        ≤ 1 * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q := by
          gcongr
          exact natCast_mul_ofReal_inv_le_one n
      _ = _ := one_mul _
  · intro n i y t
    have ht : |(t : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  · intro ε hε
    refine (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul hQ2 hε).congr fun n => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hcdef]
    by_cases h : ε < |(√(n : ℝ))⁻¹ * y|
    · rw [indicator_of_mem (show (√(n : ℝ))⁻¹ * y ∈ {y : ℝ | ε < |y|} from h),
        indicator_of_mem (show |(√(n : ℝ))⁻¹ * y| ∈ {x : ℝ | ε < x} from h), sq_abs]
    · rw [indicator_of_notMem (show (√(n : ℝ))⁻¹ * y ∉ {y : ℝ | ε < |y|} from h),
        indicator_of_notMem (show |(√(n : ℝ))⁻¹ * y| ∉ {x : ℝ | ε < x} from h)]
  · intro s t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hZint]
    have hpt : ∀ y : ℝ, (c n * y * s - c n * a * s) * (c n * y * t - c n * a * t) =
        (n : ℝ)⁻¹ * ((s : ℝ) * t) * (y - a) ^ 2 := fun y => by
      have : c n ^ 2 = (n : ℝ)⁻¹ := by rw [hcdef, inv_pow, Real.sq_sqrt hn'.le]
      rw [← this]; ring
    simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    rfl

end UnitInterval

end EmpiricalProcess
