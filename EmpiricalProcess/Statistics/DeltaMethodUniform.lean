/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethod

/-!
# Uniform differentiability and the conditional delta method with a rate (§3.10)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10:
Lemma 3.10.7 (p. 521) and Theorem 3.10.15 (p. 525, proof pp. 525–526). `D`, `E` are real
normed spaces; maps on subsets, derivatives and bootstrap laws follow the encodings of
`Statistics/DeltaMethod.lean` (`UniformHadamardDirDiff` is display (3.10.12); bootstrap weights
`ξ_n` on measurable spaces `W_n`, conditional laws as push-forwards, `d_BL` for (3.10.9)).

## Main declarations

* **Lemma 3.10.7**: `uniformHadamardDirDiff_of_dirDeriv` (general form), with the corollaries
  `uniformHadamardDirDiff_of_hadamardDirDiff` (derivatives in Hadamard form, as in the book) and
  `uniformHadamardDirDiff_of_hasFDerivWithinAt` (the remark before the lemma, p. 521: continuous
  Fréchet differentiability near `θ` suffices). Tools: `add_smul_mem_of_convex`,
  `norm_sub_smul_le_of_dirDeriv` (the mean-value step).
* **Theorem 3.10.15**: `conditionalDeltaMethod_ae_of_remainderRate` (general form) and
  `conditionalDeltaMethod_ae_of_frechetRate` (the book's hypotheses: a rate function `q`,
  display (3.10.14) with `b_n → ∞`, `b_n = o(r_n)` and `r_n q(c b_n / r_n) → 0` for some
  `c > 1`). Tool: `exists_measure_compl_closedBall_le`.
* Non-vacuity examples for Lemma 3.10.7 (the square map on `ℝ`, and on the proper convex domain
  `[0, ∞)` at its boundary point `0` for both corollaries) and for both forms of Theorem 3.10.15
  (the square map at `0`, a one-point bootstrap (law `δ₁`) whose transformed law
  `δ_{1/(n+1)}`, respectively `δ_{(n+1)⁻³}`, converges nontrivially).

## Deviations and generality

* Lemma 3.10.7. The book assumes Hadamard differentiability tangentially to `D₀` at every
  `ϑ ∈ D_φ` near `θ` and both lines of (3.10.6). Here only *right directional (Gâteaux)
  derivatives* `ψ(ϑ, k)` of `s ↦ φ(ϑ + s k)` at `s = 0⁺` are assumed, at points `ϑ ∈ D_φ` near
  `θ` and in feasible directions (`ϑ + τ k ∈ D_φ` for some `τ > 0`); no continuity of `φ` is
  assumed (it follows along segments from derivatives in both directions). The first line of
  (3.10.6) is not needed: the proof uses the mean value inequality
  (`norm_image_sub_le_of_norm_deriv_right_le_segment`) instead of the fundamental theorem of
  calculus with dual functionals. The second line of (3.10.6) is replaced by continuity of
  `(ϑ, k) ↦ ψ(ϑ, k)` at `(θ, h)`, `h ∈ D₀`, along feasible pairs only (`ϑ ∈ D_φ`,
  `ϑ + τ k ∈ D_φ` for some `τ > 0`), the only pairs at which `ψ` is evaluated; feasible directions
  lie in `lin D_φ`, so this follows from the book's uniform convergence on totally bounded
  subsets of `lin D_φ` together with continuity of `φ'_θ` at `h` along `lin D_φ` (that
  implication is not formalized). No linearity of the derivatives is used. The book's proof
  differentiates `t ↦ φ(θ_n + t h)` in the direction `h_n`, which need not lie in `D₀`, so Hadamard
  differentiability tangentially to `D₀` alone does not justify it; the book's (3.10.6), stated
  on `lin D_φ`, implicitly asks for derivatives along `lin D_φ`. The Hadamard-form corollary
  therefore assumes tangency to a subspace containing `D_φ − D_φ`. The conclusion is (3.10.12)
  (`UniformHadamardDirDiff`), which contains the book's "uniformly differentiable along every
  sequence `θ_n → θ`" (the hypothesis of Theorem 3.10.5 for every `θ_n → θ`).
* Theorem 3.10.15. The general form replaces (3.10.14) and the condition on `b_n` by a
  deterministic `a_n → 0` with `‖P_n − P‖ ≤ a_n` eventually, almost surely, and
  `limsup r_n q(a_n + M/r_n) ≤ 0` for every `M > 0`; the constant of `O(q(‖h‖))` is absorbed into
  `q`. `q` need only be monotone on `[0, ∞)` (the book's `q(t) = o(t)` is not used). The rate
  `r_n → ∞` is general (the book: `√n`), the bootstrap weights are general, no completion of
  `E` is needed (`φ'` is defined on all of `D`, so the book's embedding step, Problem 3.10.18, is
  skipped), and the limit `L` need only be concentrated on a separable set (no tightness; the
  book: values in a separable subspace). The hypothesis `√n(P_n − P) ⇝ G` is not used by the
  book's proof for this theorem and is omitted. As in `Statistics/DeltaMethod.lean`: "almost
  surely" is `∀ᵐ` (not outer almost surely), this file proves the first line of (3.10.10) (the
  second line is in `Statistics/DeltaMethodRateMeasurable.lean`), and the measurability of
  `w ↦ P̂_n(ω, w)`, `w ↦ φ(P̂_n(ω, w))` is assumed for almost every `ω` eventually. In the
  book-form corollary, (3.10.14) is encoded unstarred as "for every `c₁ > 1`, eventually
  `r_n ‖P_n − P‖ ≤ c₁ b_n`" almost surely, i.e. `limsup r_n ‖P_n − P‖ / b_n ≤ 1` for `b_n > 0`;
  the book's starred form `limsup r_n ‖P_n − P‖* / b_n ≤ 1` implies it, so this is a weakening
  of the hypothesis. The hypothesis `b_n → ∞` is stated on p. 525 before the theorem.

## Not formalized

* The equivalence of the book's second line of (3.10.6) with the joint continuity used here.
* The law of the iterated logarithm for the empirical distribution, which the book uses before
  Theorem 3.10.15 (p. 525) to verify (3.10.14); its transfer through a differentiable map, with
  the input law as a hypothesis, is in `Statistics/DeltaMethodLIL.lean`. Outer almost sure
  convergence in the first line of (3.10.10). (The second line of (3.10.10) is in
  `Statistics/DeltaMethodRateMeasurable.lean`.)
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open TopologicalSpace (IsSeparable)

section UniformDiff

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Points `Q + s h`, `0 ≤ s ≤ t`, of a segment with endpoints in a convex set lie in it. -/
theorem add_smul_mem_of_convex {Dφ : Set D} (hconv : Convex ℝ Dφ) {Q h : D} {t s : ℝ}
    (ht : 0 < t) (hQ : Q ∈ Dφ) (hQt : Q + t • h ∈ Dφ) (hs : s ∈ Icc (0 : ℝ) t) :
    Q + s • h ∈ Dφ := by
  have h1 : Q + s • h = (1 - s / t) • Q + (s / t) • (Q + t • h) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ ht.ne', sub_smul, one_smul]; abel
  rw [h1]
  exact hconv hQ hQt (by rw [sub_nonneg, div_le_one ht]; exact hs.2)
    (div_nonneg hs.1 ht.le) (by ring)

/-- Mean-value step: along the segment from `Q` to `Q + t h` inside a convex `D_φ`, with right
directional derivatives `ψ(ϑ, h)` in every feasible direction, the increment is within
`C t` of `t c` whenever `‖ψ(ϑ, h) − c‖ ≤ C` at all points `ϑ` of the segment. -/
theorem norm_sub_smul_le_of_dirDeriv {φ : D → E} {Dφ : Set D} {ψ : D → D → E}
    (hconv : Convex ℝ Dφ) {Q h : D} {t : ℝ} (ht : 0 < t) (hQ : Q ∈ Dφ)
    (hQt : Q + t • h ∈ Dφ) (P : Set D)
    (hderiv : ∀ ϑ ∈ Dφ ∩ P, ∀ k : D, ∀ τ : ℝ, 0 < τ → ϑ + τ • k ∈ Dφ →
      HasDerivWithinAt (fun s : ℝ => φ (ϑ + s • k)) (ψ ϑ k) (Ici 0) 0)
    (hP : ∀ s ∈ Icc (0 : ℝ) t, Q + s • h ∈ P) {c : E} {C : ℝ}
    (hC : ∀ s ∈ Ico (0 : ℝ) t, ‖ψ (Q + s • h) h - c‖ ≤ C) :
    ‖φ (Q + t • h) - φ Q - t • c‖ ≤ C * t := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) t, Q + s • h ∈ Dφ := fun s hs =>
    add_smul_mem_of_convex hconv ht hQ hQt hs
  set F : ℝ → E := fun s => φ (Q + s • h) - s • c with hF
  -- right derivative of `F`
  have hR : ∀ x ∈ Ico (0 : ℝ) t, HasDerivWithinAt F (ψ (Q + x • h) h - c) (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) t := Ico_subset_Icc_self hx
    have hϑ : Q + x • h ∈ Dφ ∩ P := ⟨hmem x hxI, hP x hxI⟩
    have hfeas : (Q + x • h) + (t - x) • h ∈ Dφ := by
      rw [add_assoc, ← add_smul, add_sub_cancel]; exact hQt
    have hg := hderiv _ hϑ h (t - x) (sub_pos.2 hx.2) hfeas
    have hsub : HasDerivWithinAt (fun s : ℝ => s - x) 1 (Ici x) x :=
      (hasDerivWithinAt_id x _).sub_const x
    have hmaps : MapsTo (fun s : ℝ => s - x) (Ici x) (Ici 0) := fun s hs =>
      show (0 : ℝ) ≤ s - x from sub_nonneg.2 hs
    have hcomp := hg.scomp_of_eq x hsub hmaps (by simp)
    have hlin : HasDerivWithinAt (fun s : ℝ => s • c) c (Ici x) x := by
      simpa using (hasDerivWithinAt_id x (Ici x)).smul_const c
    have := hcomp.sub hlin
    rw [one_smul] at this
    refine this.congr_of_mem (fun s _ => ?_) self_mem_Ici
    simp only [hF]
    congr 2
    rw [add_assoc, ← add_smul, add_sub_cancel]
  -- left continuity of `s ↦ φ (Q + s h)`
  have hL : ∀ x ∈ Ioc (0 : ℝ) t,
      ContinuousWithinAt (fun s : ℝ => φ (Q + s • h)) (Iic x) x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) t := Ioc_subset_Icc_self hx
    have hϑ : Q + x • h ∈ Dφ ∩ P := ⟨hmem x hxI, hP x hxI⟩
    have hfeas : (Q + x • h) + x • (-h) ∈ Dφ := by
      rw [smul_neg, add_neg_cancel_right]; exact hQ
    have hg := (hderiv _ hϑ (-h) x hx.1 hfeas).continuousWithinAt
    have hsub : ContinuousWithinAt (fun s : ℝ => x - s) (Iic x) x :=
      (continuous_const.sub continuous_id).continuousWithinAt
    have hmaps : MapsTo (fun s : ℝ => x - s) (Iic x) (Ici 0) := fun s hs =>
      show (0 : ℝ) ≤ x - s from sub_nonneg.2 hs
    have hcomp := hg.comp_of_eq hsub hmaps (by simp)
    refine hcomp.congr (fun s _ => ?_) ?_
    · simp only [Function.comp_apply]
      congr 1
      rw [smul_neg, ← neg_smul, add_assoc, ← add_smul]; congr 2; ring
    · simp
  have hcont : ContinuousOn F (Icc 0 t) := by
    intro x hx
    have hR' : x < t → ContinuousWithinAt F (Ici x) x := fun hxt =>
      (hR x ⟨hx.1, hxt⟩).continuousWithinAt
    have hL' : 0 < x → ContinuousWithinAt F (Iic x) x := fun hx0 =>
      (hL x ⟨hx0, hx.2⟩).sub ((continuous_id.smul continuous_const).continuousWithinAt)
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      exact (hR' ht).mono fun s hs => hs.1
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · subst h1
      exact (hL' h0).mono fun s hs => hs.2
    · have := (hL' h0).union (hR' h1)
      rw [Iic_union_Ici] at this
      exact this.mono (subset_univ _)
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hR hC t
    (right_mem_Icc.2 ht.le)
  simp only [hF, zero_smul, add_zero, sub_zero] at hmv
  calc ‖φ (Q + t • h) - φ Q - t • c‖ = ‖φ (Q + t • h) - t • c - φ Q‖ := by
        congr 1; abel
    _ ≤ C * t := hmv

/-- **Lemma 3.10.7** (p. 521), general form: let `D_φ` be convex and suppose that at every
`ϑ ∈ D_φ` with `‖ϑ − θ‖ < ρ` and in every feasible direction `k` (`ϑ + τ k ∈ D_φ` for some
`τ > 0`) the map `s ↦ φ(ϑ + s k)` has right derivative `ψ(ϑ, k)` at `s = 0`, and that
`(ϑ, k) ↦ ψ(ϑ, k)` is continuous at `(θ, h)` along feasible pairs (`ϑ ∈ D_φ`,
`ϑ + τ k ∈ D_φ` for some `τ > 0`) for every `h ∈ D₀`. Then `φ` is uniformly Hadamard
(directionally) differentiable at `θ` tangentially to `D₀` in the sense of (3.10.12), with
derivative `ψ(θ, ·)`. See the module docstring for how this weakens the book's hypotheses
(Hadamard differentiability near `θ` and display (3.10.6)), read with derivatives along
`lin D_φ` as (3.10.6) presupposes. -/
theorem uniformHadamardDirDiff_of_dirDeriv {φ : D → E} {Dφ : Set D} {θ : D} {D₀ : Set D}
    {ψ : D → D → E} (hconv : Convex ℝ Dφ) {ρ : ℝ} (hρ : 0 < ρ)
    (hderiv : ∀ ϑ ∈ Dφ ∩ ball θ ρ, ∀ k : D, ∀ τ : ℝ, 0 < τ → ϑ + τ • k ∈ Dφ →
      HasDerivWithinAt (fun s : ℝ => φ (ϑ + s • k)) (ψ ϑ k) (Ici 0) 0)
    (hcont : ∀ h ∈ D₀, Tendsto (fun p : D × D => ψ p.1 p.2)
      (𝓝[{p : D × D | p.1 ∈ Dφ ∧ ∃ τ : ℝ, 0 < τ ∧ p.1 + τ • p.2 ∈ Dφ}] (θ, h)) (𝓝 (ψ θ h))) :
    UniformHadamardDirDiff φ Dφ θ D₀ (ψ θ) := by
  intro t Q h h₀ hh₀ ht ht0 hQ hh hQD hQtD
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hcont h₀ hh₀) (ε / 2)
    (by positivity)
  set η : ℝ := min δ ρ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hth : Tendsto (fun n => t n • h n) atTop (𝓝 0) := by
    simpa using ht0.smul hh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((Metric.tendsto_nhds.1 hQ) η hη0).and
    (((Metric.tendsto_nhds.1 hth) η hη0).and ((Metric.tendsto_nhds.1 hh) δ hδ)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  rw [dist_zero_right] at h2
  have hseg : ∀ s ∈ Icc (0 : ℝ) (t n), dist (Q n + s • h n) θ < min δ ρ := by
    intro s hs
    have hsh : ‖s • h n‖ ≤ ‖t n • h n‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (ht n).le]
      exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    calc dist (Q n + s • h n) θ ≤ dist (Q n) θ + ‖s • h n‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖Q n + s • h n - θ‖ = ‖(Q n - θ) + s • h n‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < η + η := add_lt_add_of_lt_of_le h1 (hsh.trans h2.le)
      _ = min δ ρ := by rw [hη]; ring
  have hstep := norm_sub_smul_le_of_dirDeriv hconv (ht n) (hQD n) (hQtD n) (ball θ ρ) hderiv
    (fun s hs => mem_ball.2 ((hseg s hs).trans_le (min_le_right _ _))) (c := ψ θ h₀)
    (C := ε / 2) (fun s hs => by
      rw [← dist_eq_norm]
      refine (hδ' (x := (Q n + s • h n, h n)) ⟨add_smul_mem_of_convex hconv (ht n) (hQD n)
        (hQtD n) (Ico_subset_Icc_self hs), t n - s, sub_pos.2 hs.2, by
          rw [add_assoc, ← add_smul, add_sub_cancel]; exact hQtD n⟩ ?_).le
      rw [Prod.dist_eq]
      exact max_lt ((hseg s (Ico_subset_Icc_self hs)).trans_le (min_le_left _ _)) h3)
  rw [dist_eq_norm]
  have e : (t n)⁻¹ • (φ (Q n + t n • h n) - φ (Q n)) - ψ θ h₀ =
      (t n)⁻¹ • (φ (Q n + t n • h n) - φ (Q n) - t n • ψ θ h₀) := by
    rw [smul_sub (t n)⁻¹ _ (t n • ψ θ h₀), smul_smul, inv_mul_cancel₀ (ht n).ne', one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht n).le)]
  calc (t n)⁻¹ * ‖φ (Q n + t n • h n) - φ (Q n) - t n • ψ θ h₀‖ ≤ (t n)⁻¹ * (ε / 2 * t n) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 (ht n).le)
    _ = ε / 2 := by field_simp [(ht n).ne']
    _ < ε := by linarith

/-- **Lemma 3.10.7** with derivatives in Hadamard form (p. 521): if `φ` is Hadamard directionally
differentiable at every `ϑ ∈ D_φ` near `θ` tangentially to a subspace `D₁` containing the
differences of `D_φ` (for instance `lin D_φ`), with derivatives `ψ(ϑ, ·)`, and `ψ` satisfies the
continuity condition of `uniformHadamardDirDiff_of_dirDeriv` at `θ` along `D₀`, then `φ` is
uniformly Hadamard (directionally) differentiable at `θ` tangentially to `D₀`. Tangency to a
subspace `D₁ ⊇ D_φ − D_φ` at the points near `θ` is stronger than the book's literal "tangentially
to `D₀`"; it is what the book's proof uses (see the module docstring). -/
theorem uniformHadamardDirDiff_of_hadamardDirDiff {φ : D → E} {Dφ : Set D} {θ : D}
    {D₀ : Set D} {ψ : D → D → E} (hconv : Convex ℝ Dφ) {ρ : ℝ} (hρ : 0 < ρ)
    {D₁ : Submodule ℝ D} (hD₁ : ∀ x ∈ Dφ, ∀ y ∈ Dφ, y - x ∈ D₁)
    (hφ : ∀ ϑ ∈ Dφ ∩ ball θ ρ, HadamardDirDiff φ Dφ ϑ D₁ (ψ ϑ))
    (hcont : ∀ h ∈ D₀, Tendsto (fun p : D × D => ψ p.1 p.2)
      (𝓝[{p : D × D | p.1 ∈ Dφ ∧ ∃ τ : ℝ, 0 < τ ∧ p.1 + τ • p.2 ∈ Dφ}] (θ, h)) (𝓝 (ψ θ h))) :
    UniformHadamardDirDiff φ Dφ θ D₀ (ψ θ) := by
  refine uniformHadamardDirDiff_of_dirDeriv hconv hρ (fun ϑ hϑ k τ hτ hϑτ => ?_) hcont
  have hk : k ∈ D₁ := by
    have := D₁.smul_mem τ⁻¹ (hD₁ ϑ hϑ.1 _ hϑτ)
    rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul] at this
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici (0 : ℝ) \ {0} = Ioi 0 by
    ext x; simp [lt_iff_le_and_ne, ne_comm],
    tendsto_iff_seq_tendsto]
  intro s hs
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_nhdsWithin_iff.1 hs |>.1
  have hspos : ∀ᶠ n in atTop, 0 < s n := tendsto_nhdsWithin_iff.1 hs |>.2
  have hdom : ∀ᶠ n in atTop, ϑ + s n • k ∈ Dφ := by
    filter_upwards [hspos, hs0.eventually (Iio_mem_nhds hτ)] with n hn hn'
    exact add_smul_mem_of_convex hconv hτ hϑ.1 hϑτ ⟨hn.le, hn'.le⟩
  have := (hφ ϑ hϑ).tendsto_of_eventually (h := fun _ => k) hk hspos hs0 tendsto_const_nhds hdom
  refine this.congr fun n => ?_
  simp [slope_def_module]

/-- **Continuous Fréchet differentiability suffices** (p. 521, "A sufficient condition for
uniform differentiability is continuous differentiability in a neighborhood of `θ`"): if `D_φ`
is convex, `φ` has a Fréchet derivative `Φ(ϑ)` within `D_φ` at every `ϑ ∈ D_φ` near `θ`, and
`ϑ ↦ Φ(ϑ)` is continuous at `θ` within `D_φ` in operator norm, then `φ` satisfies (3.10.12) at
`θ` tangentially to all of `D`, with derivative `Φ(θ)`. -/
theorem uniformHadamardDirDiff_of_hasFDerivWithinAt {φ : D → E} {Dφ : Set D} {θ : D}
    {Φ : D → D →L[ℝ] E} (hconv : Convex ℝ Dφ) {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : ∀ ϑ ∈ Dφ ∩ ball θ ρ, HasFDerivWithinAt φ (Φ ϑ) Dφ ϑ)
    (hΦ : ContinuousWithinAt Φ Dφ θ) :
    UniformHadamardDirDiff φ Dφ θ univ fun h => Φ θ h := by
  refine uniformHadamardDirDiff_of_dirDeriv (ψ := fun ϑ h => Φ ϑ h) hconv hρ
    (fun ϑ hϑ k τ hτ hϑτ => ?_) (fun h _ => ?_)
  · have hline : HasDerivWithinAt (fun s : ℝ => ϑ + s • k) k (Icc 0 τ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add ϑ |>.hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ => ϑ + s • k) (Icc 0 τ) Dφ := fun s hs =>
      add_smul_mem_of_convex hconv hτ hϑ.1 hϑτ hs
    have := (hφ ϑ hϑ).comp_hasDerivWithinAt_of_eq (0 : ℝ) hline hmaps (by simp)
    rw [← Ici_inter_Iic] at this
    exact (hasDerivWithinAt_inter (Iic_mem_nhds hτ)).1 this
  · have h1 : Tendsto (fun p : D × D => Φ p.1)
        (𝓝[{p : D × D | p.1 ∈ Dφ ∧ ∃ τ : ℝ, 0 < τ ∧ p.1 + τ • p.2 ∈ Dφ}] (θ, h)) (𝓝 (Φ θ)) := by
      refine hΦ.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun p hp => hp.1
    have h2 : Tendsto (fun p : D × D => p.2)
        (𝓝[{p : D × D | p.1 ∈ Dφ ∧ ∃ τ : ℝ, 0 < τ ∧ p.1 + τ • p.2 ∈ Dφ}] (θ, h)) (𝓝 h) :=
      (continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds
    exact (isBoundedBilinearMap_apply.continuous.tendsto (Φ θ, h)).comp (h1.prodMk_nhds h2)

/-- Non-vacuity of `uniformHadamardDirDiff_of_dirDeriv`: the square map on `ℝ`, with right
directional derivatives `ψ(ϑ, h) = 2ϑh`, satisfies (3.10.12) at `θ = 1` on all of `ℝ`. -/
example : UniformHadamardDirDiff (fun x : ℝ => x ^ 2) univ 1 univ (fun h => 2 * 1 * h) := by
  refine uniformHadamardDirDiff_of_dirDeriv (ψ := fun ϑ h => 2 * ϑ * h) convex_univ one_pos
    (fun ϑ _ k τ _ _ => ?_) (fun h _ => ?_)
  · have h1 : HasDerivAt (fun s : ℝ => ϑ + s * k) k 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add ϑ
    have := h1.pow 2
    simp only [smul_eq_mul]
    convert this.hasDerivWithinAt using 1
    simp
  · exact ((show Continuous fun p : ℝ × ℝ => 2 * p.1 * p.2 by fun_prop).tendsto (1, h)).mono_left
      nhdsWithin_le_nhds

/-- The square map on `ℝ` has Fréchet derivative `h ↦ 2ϑh` at `ϑ`, in the form produced by
`HasDerivAt.hasFDerivAt`. -/
private theorem hasFDerivAt_sq_smulRight (ϑ : ℝ) :
    HasFDerivAt (fun x : ℝ => x ^ 2) ((1 : ℝ →L[ℝ] ℝ).smulRight (2 * ϑ)) ϑ :=
  (by simpa using hasDerivAt_pow 2 ϑ : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ϑ) ϑ).hasFDerivAt

private theorem continuous_sq_smulRight_apply :
    Continuous fun p : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight (2 * p.1) p.2 := by
  have e : (fun p : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight (2 * p.1) p.2) =
      fun p => p.2 * (2 * p.1) := by
    funext p; simp
  rw [e]
  fun_prop

/-- Non-vacuity of `uniformHadamardDirDiff_of_hasFDerivWithinAt` on a proper convex domain: the
square map on `D_φ = [0, ∞)` at the boundary point `θ = 0`. -/
example : UniformHadamardDirDiff (fun x : ℝ => x ^ 2) (Ici 0) 0 univ
    fun h => (1 : ℝ →L[ℝ] ℝ).smulRight (2 * 0 : ℝ) h :=
  uniformHadamardDirDiff_of_hasFDerivWithinAt
    (Φ := fun ϑ => (1 : ℝ →L[ℝ] ℝ).smulRight (2 * ϑ)) (convex_Ici 0) one_pos
    (fun ϑ _ => (hasFDerivAt_sq_smulRight ϑ).hasFDerivWithinAt)
    (Continuous.continuousWithinAt (by
      have : Continuous fun ϑ : ℝ => (2 * ϑ) • (1 : ℝ →L[ℝ] ℝ) := by fun_prop
      convert this using 2 with ϑ
      ext; simp [mul_comm]))

/-- Non-vacuity of `uniformHadamardDirDiff_of_hadamardDirDiff` on a proper convex domain: the
square map on `D_φ = [0, ∞)` at `θ = 0`, Hadamard differentiable tangentially to `D₁ = ℝ`. -/
example : UniformHadamardDirDiff (fun x : ℝ => x ^ 2) (Ici 0) 0 univ
    fun h => (1 : ℝ →L[ℝ] ℝ).smulRight (2 * 0 : ℝ) h :=
  uniformHadamardDirDiff_of_hadamardDirDiff
    (ψ := fun ϑ h => (1 : ℝ →L[ℝ] ℝ).smulRight (2 * ϑ) h) (convex_Ici 0) one_pos
    (D₁ := ⊤) (fun _ _ _ _ => Submodule.mem_top)
    (fun ϑ _ => (HasFDerivWithinAt.hadamardDiff (hasFDerivAt_sq_smulRight ϑ).hasFDerivWithinAt
      _).hadamardDirDiff)
    (fun h _ => (continuous_sq_smulRight_apply.tendsto (0, h)).mono_left nhdsWithin_le_nhds)

end UniformDiff

section Rate

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ D] in
/-- A probability measure on a normed space gives small mass to the complement of a large
closed ball. -/
theorem exists_measure_compl_closedBall_le (L : Measure D) [IsProbabilityMeasure L] {η : ℝ}
    (hη : 0 < η) : ∃ M : ℝ, 0 < M ∧ L (closedBall (0 : D) M)ᶜ ≤ ENNReal.ofReal η := by
  have hanti : Antitone fun n : ℕ => (closedBall (0 : D) ((n : ℝ) + 1))ᶜ := by
    intro m n hmn
    have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    exact compl_subset_compl.2 (closedBall_subset_closedBall this)
  have hinter : (⋂ n : ℕ, (closedBall (0 : D) ((n : ℝ) + 1))ᶜ) = ∅ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
      mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, by linarith⟩
  have ht := tendsto_measure_iInter_atTop (μ := L)
    (fun n => measurableSet_closedBall.compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (ENNReal.tendsto_nhds_zero.1 tendsto_id _
    (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- **Theorem 3.10.15** (conditional delta method almost surely, Fréchet differentiability with
a rate, p. 525; proof pp. 525–526), general form. Let `φ'` be continuous linear with remainder
`‖φ(P + h) − φ(P) − φ'(h)‖ ≤ q(‖h‖)` for `‖h‖ ≤ η₀`, `P + h ∈ D_φ`, `q` monotone on `[0, ∞)`.
Let `r_n → ∞`, `a_n → 0` with `‖P_n − P‖ ≤ a_n` eventually, almost surely, and
`limsup r_n q(a_n + M/r_n) ≤ 0` for every `M > 0`. If the bootstrap converges conditionally almost
surely, `d_BL(ξ_n ∘ (r_n(P̂_n − P_n))⁻¹, L) → 0`, with `L` concentrated on a separable set, and
the domain and measurability conditions hold eventually along almost every data sequence, then
`d_BL(ξ_n ∘ (r_n(φ(P̂_n) − φ(P_n)))⁻¹, L ∘ φ'⁻¹) → 0` almost surely. Proof (adapting the
book's): the difference `r_n(φ(P̂_n) − φ(P_n)) − φ'(r_n(P̂_n − P_n))` is
`r_n(rem(P̂_n − P) − rem(P_n − P))`,
bounded on `{‖r_n(P̂_n − P_n)‖ < M + 1}` by `2 r_n q(a_n + (M + 1)/r_n)`. -/
theorem conditionalDeltaMethod_ae_of_remainderRate {φ : D → E} {Dφ : Set D} {P : D}
    (φ' : D →L[ℝ] E) {q : ℝ → ℝ} (hq : MonotoneOn q (Ici 0)) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hrem : ∀ h : D, ‖h‖ ≤ η₀ → P + h ∈ Dφ → ‖φ (P + h) - φ P - φ' h‖ ≤ q ‖h‖)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hrate : ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n * q (a n + M / r n) ≤ ε)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ℕ → Ω → D} {Ph : ∀ n, Ω → W n → D}
    (hreg : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Pn n ω ∈ Dφ ∧ (∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ) ∧
      AEMeasurable (Ph n ω) (ξ n) ∧ AEMeasurable (fun w => φ (Ph n ω w)) (ξ n))
    {L : Measure D} [IsProbabilityMeasure L] (hsep : ∃ S : Set D, IsSeparable S ∧ L Sᶜ = 0)
    (hPn : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ‖Pn n ω - P‖ ≤ a n)
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      (L.map φ')) atTop (𝓝 0) := by
  obtain ⟨S, hS, hLS⟩ := hsep
  filter_upwards [hPn, hboot, hreg] with ω h1 h2 h3
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set η : ℝ := ε₀ / 16 with hηdef
  have hη0 : 0 < η := by positivity
  obtain ⟨M, hM0, hLK⟩ := exists_measure_compl_closedBall_le L hη0
  set K : Set D := closedBall 0 M with hKdef
  have hKne : K.Nonempty := ⟨0, mem_closedBall_self hM0.le⟩
  obtain ⟨δ₂, hδ₂, hCL⟩ := exists_pos_dBL_map_lt hS hLS φ'.continuous (ε := ε₀ / 4)
    (by positivity)
  set c' : ℝ := min η (δ₂ / 2) with hc'def
  have hc'0 : 0 < c' := lt_min hη0 (by positivity)
  have hsmall : Tendsto (fun n => a n + (M + 1) / r n) atTop (𝓝 0) := by
    simpa using ha.add (tendsto_const_nhds.div_atTop hr)
  filter_upwards [hsmall.eventually (gt_mem_nhds hη₀), hrate (M + 1) (by positivity) (ε₀ / 8)
    (by positivity), (Metric.tendsto_nhds.1 h2) c' hc'0, hr.eventually_gt_atTop 0, h3, h1]
    with n hn1 hn2 hn3 hrn hn4 hn5
  obtain ⟨hPn', hPh', hPhm', hφm'⟩ := hn4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)] at hn3 ⊢
  have hV : AEMeasurable (fun w => r n • (Ph n ω w - Pn n ω)) (ξ n) :=
    (show Continuous fun x : D => r n • (x - Pn n ω) by fun_prop).measurable.comp_aemeasurable
      hPhm'
  have hA : AEMeasurable (fun w => r n • (φ (Ph n ω w) - φ (Pn n ω))) (ξ n) :=
    (show Continuous fun y : E => r n • (y - φ (Pn n ω)) by
      fun_prop).measurable.comp_aemeasurable hφm'
  have hA' : AEMeasurable (fun w => φ' (r n • (Ph n ω w - Pn n ω))) (ξ n) :=
    φ'.continuous.measurable.comp_aemeasurable hV
  have hT1 := dBL_map_le_of_close_on (ξ n) hA hA' hV L hKne isClosed_closedBall one_pos le_rfl
    (ε := ε₀ / 4) (by positivity) ?_
  · have hT2 : dBL ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) (L.map φ') < ε₀ / 4 := by
      rw [show ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) =
        ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)).map φ' from
        (AEMeasurable.map_map_of_aemeasurable φ'.continuous.measurable.aemeasurable hV).symm]
      exact hCL _ inferInstance (hn3.trans_le ((min_le_right _ _).trans (by linarith)))
    have htri := dBL_triangle ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      ((ξ n).map fun w => φ' (r n • (Ph n ω w - Pn n ω))) (L.map φ')
    have hLr : (L Kᶜ).toReal ≤ η := ENNReal.toReal_le_of_le_ofReal hη0.le hLK
    have hc'η : c' ≤ η := min_le_left _ _
    rw [div_one] at hT1
    nlinarith
  · filter_upwards [hPh'] with w hPw hZ
    obtain ⟨z, hzK, hdz⟩ := mem_thickening_iff.1 hZ
    have hzM : ‖z‖ ≤ M := by simpa [hKdef] using hzK
    have hZM : ‖r n • (Ph n ω w - Pn n ω)‖ < M + 1 := by
      have := norm_le_norm_add_norm_sub' (r n • (Ph n ω w - Pn n ω)) z
      rw [← dist_eq_norm] at this
      linarith
    have hdiff : ‖Ph n ω w - Pn n ω‖ < (M + 1) / r n := by
      rw [norm_smul, Real.norm_of_nonneg hrn.le] at hZM
      rw [lt_div_iff₀ hrn]; linarith
    set h₁ := Ph n ω w - P
    set h₂ := Pn n ω - P
    have ha0 : 0 ≤ a n := (norm_nonneg _).trans hn5
    have hb0 : 0 ≤ a n + (M + 1) / r n := by positivity
    have hh₁ : ‖h₁‖ ≤ a n + (M + 1) / r n := by
      calc ‖h₁‖ = ‖(Ph n ω w - Pn n ω) + h₂‖ := by congr 1; simp [h₁, h₂]
        _ ≤ ‖Ph n ω w - Pn n ω‖ + ‖h₂‖ := norm_add_le _ _
        _ ≤ a n + (M + 1) / r n := by linarith
    have hh₂ : ‖h₂‖ ≤ a n + (M + 1) / r n := by
      have : 0 ≤ (M + 1) / r n := by positivity
      linarith
    have hq₁ : ‖φ (P + h₁) - φ P - φ' h₁‖ ≤ q (a n + (M + 1) / r n) :=
      (hrem h₁ (hh₁.trans hn1.le) (by simpa [h₁] using hPw)).trans
        (hq (norm_nonneg _) hb0 hh₁)
    have hq₂ : ‖φ (P + h₂) - φ P - φ' h₂‖ ≤ q (a n + (M + 1) / r n) :=
      (hrem h₂ (hh₂.trans hn1.le) (by simpa [h₂] using hPn')).trans
        (hq (norm_nonneg _) hb0 hh₂)
    have e : r n • (φ (Ph n ω w) - φ (Pn n ω)) - φ' (r n • (Ph n ω w - Pn n ω)) =
        r n • ((φ (P + h₁) - φ P - φ' h₁) - (φ (P + h₂) - φ P - φ' h₂)) := by
      have e1 : P + h₁ = Ph n ω w := by simp [h₁]
      have e2 : P + h₂ = Pn n ω := by simp [h₂]
      have e3 : Ph n ω w - Pn n ω = h₁ - h₂ := by simp [h₁, h₂]
      rw [e1, e2, e3, map_smul, map_sub, ← smul_sub]
      congr 1; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hrn.le]
    calc r n * ‖(φ (P + h₁) - φ P - φ' h₁) - (φ (P + h₂) - φ P - φ' h₂)‖
        ≤ r n * (q (a n + (M + 1) / r n) + q (a n + (M + 1) / r n)) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hq₁ hq₂)) hrn.le
      _ = 2 * (r n * q (a n + (M + 1) / r n)) := by ring
      _ ≤ ε₀ / 4 := by linarith

/-- **Theorem 3.10.15** (p. 525) with the book's hypotheses: `φ` Fréchet differentiable at `P`
with rate function `q` (`‖rem(h)‖ ≤ K₀ q(‖h‖)` for `‖h‖ ≤ η₀`, `q` monotone), display (3.10.14)
(`limsup r_n ‖P_n − P‖ / b_n ≤ 1` almost surely, encoded as "for every `c₁ > 1`, eventually
`r_n ‖P_n − P‖ ≤ c₁ b_n`") for `b_n → ∞` with `b_n = o(r_n)` and `r_n q(c b_n / r_n) → 0` for
some `c > 1`. Derived from `conditionalDeltaMethod_ae_of_remainderRate` with
`a_n = c₁ b_n / r_n`, `c₁ = (1 + c)/2`. The rate `r_n` is general (the book: `√n`). -/
theorem conditionalDeltaMethod_ae_of_frechetRate {φ : D → E} {Dφ : Set D} {P : D}
    (φ' : D →L[ℝ] E) {q : ℝ → ℝ} (hq : MonotoneOn q (Ici 0)) {K₀ η₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hη₀ : 0 < η₀)
    (hrem : ∀ h : D, ‖h‖ ≤ η₀ → P + h ∈ Dφ → ‖φ (P + h) - φ P - φ' h‖ ≤ K₀ * q ‖h‖)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    (hbr : Tendsto (fun n => b n / r n) atTop (𝓝 0)) {c : ℝ} (hc : 1 < c)
    (hqc : Tendsto (fun n => r n * q (c * b n / r n)) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ℕ → Ω → D} {Ph : ∀ n, Ω → W n → D}
    (hreg : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Pn n ω ∈ Dφ ∧ (∀ᵐ w ∂ξ n, Ph n ω w ∈ Dφ) ∧
      AEMeasurable (Ph n ω) (ξ n) ∧ AEMeasurable (fun w => φ (Ph n ω w)) (ξ n))
    {L : Measure D} [IsProbabilityMeasure L] (hsep : ∃ S : Set D, IsSeparable S ∧ L Sᶜ = 0)
    (hLIL : ∀ᵐ ω ∂μ, ∀ c₁ : ℝ, 1 < c₁ → ∀ᶠ n in atTop, r n * ‖Pn n ω - P‖ ≤ c₁ * b n)
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      (L.map φ')) atTop (𝓝 0) := by
  set c₁ : ℝ := (1 + c) / 2 with hc₁
  have hc₁1 : 1 < c₁ := by rw [hc₁]; linarith
  have hc₁c : c₁ < c := by rw [hc₁]; linarith
  refine conditionalDeltaMethod_ae_of_remainderRate (q := fun t => K₀ * q t)
    (a := fun n => c₁ * b n / r n) φ'
    (fun x hx y hy hxy => mul_le_mul_of_nonneg_left (hq hx hy hxy) hK₀) hη₀ hrem hr ?_ ?_
    hreg hsep ?_ hboot
  · simpa [mul_div_assoc] using hbr.const_mul c₁
  · intro M hM ε hε
    have hK : Tendsto (fun n => K₀ * (r n * q (c * b n / r n))) atTop (𝓝 0) := by
      simpa using hqc.const_mul K₀
    filter_upwards [hK.eventually (gt_mem_nhds hε), hr.eventually_gt_atTop 0,
      hb.eventually_ge_atTop (M / (c - c₁)), hb.eventually_ge_atTop 0] with n hn hrn hbn hb0
    have hMb : M ≤ (c - c₁) * b n := by
      rwa [div_le_iff₀' (by linarith)] at hbn
    have harg : c₁ * b n / r n + M / r n ≤ c * b n / r n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hrn.le
    have h0 : 0 ≤ c₁ * b n / r n + M / r n := by positivity
    have := hq h0 (h0.trans harg) harg
    calc r n * (K₀ * q (c₁ * b n / r n + M / r n)) ≤ r n * (K₀ * q (c * b n / r n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hK₀) hrn.le
      _ = K₀ * (r n * q (c * b n / r n)) := by ring
      _ ≤ ε := hn.le
  · filter_upwards [hLIL] with ω hω
    filter_upwards [hω c₁ hc₁1, hr.eventually_gt_atTop 0] with n hn hrn
    rw [le_div_iff₀ hrn]; linarith

/-- Non-vacuity of `conditionalDeltaMethod_ae_of_remainderRate`: the square map on `ℝ` at
`P = 0` (derivative `0`, remainder `h²`, rate function `q(t) = t²`), with `r_n = n + 1`,
`P_n = 0` and the bootstrap value `P̂_n = r_n⁻¹`, so that `r_n(P̂_n − P_n) = 1` has law
`δ₁`; the conclusion is `d_BL(law r_n(φ(P̂_n) − φ(P_n)), δ₀) → 0`. -/
example : ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun n : ℕ => dBL ((Measure.dirac ()).map
    fun _ : Unit => ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2) ((n : ℝ) + 1)⁻¹ -
      (fun x : ℝ => x ^ 2) 0)) ((Measure.dirac (1 : ℝ)).map (0 : ℝ →L[ℝ] ℝ))) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hrate : ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * (0 + M / ((n : ℝ) + 1)) ^ 2 ≤ ε := by
    intro M _ ε hε
    have h : Tendsto (fun n : ℕ => M ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hr
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ((n : ℝ) + 1) * (0 + M / ((n : ℝ) + 1)) ^ 2 = M ^ 2 / ((n : ℝ) + 1) := by
          field_simp; ring
      _ ≤ ε := hn.le
  have hboot : ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun n : ℕ => dBL ((Measure.dirac ()).map
      fun _ : Unit => ((n : ℝ) + 1) • (((n : ℝ) + 1)⁻¹ - 0)) (Measure.dirac (1 : ℝ)))
      atTop (𝓝 0) := by
    have e : ∀ n : ℕ, ((Measure.dirac ()).map fun _ : Unit => ((n : ℝ) + 1) •
        (((n : ℝ) + 1)⁻¹ - 0)) = Measure.dirac (1 : ℝ) := by
      intro n
      rw [Measure.map_const, measure_univ, one_smul]
      congr 1
      have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp [hn0]
    have h0 : dBL (Measure.dirac (1 : ℝ)) (Measure.dirac 1) = 0 := by
      simp [dBL, Real.iSup_const_zero]
    refine Eventually.of_forall fun _ => ?_
    simp only [e, h0]
    exact tendsto_const_nhds
  have hsep : ∃ S : Set ℝ, IsSeparable S ∧ Measure.dirac (1 : ℝ) Sᶜ = 0 :=
    ⟨{1}, (countable_singleton 1).isSeparable, by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 1).compl]; simp⟩
  have hreg : ∀ᵐ _ω ∂(Measure.dirac ()), ∀ᶠ n : ℕ in atTop, (0 : ℝ) ∈ (univ : Set ℝ) ∧
      (∀ᵐ _w ∂(Measure.dirac ()), ((n : ℝ) + 1)⁻¹ ∈ (univ : Set ℝ)) ∧
      AEMeasurable (fun _ : Unit => ((n : ℝ) + 1)⁻¹) (Measure.dirac ()) ∧
      AEMeasurable (fun _ : Unit => (fun x : ℝ => x ^ 2) ((n : ℝ) + 1)⁻¹) (Measure.dirac ()) :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      ⟨mem_univ _, Eventually.of_forall fun _ => mem_univ _,
        Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable⟩
  have hPn : ∀ᵐ _ω ∂(Measure.dirac ()), ∀ᶠ n : ℕ in atTop, ‖(0 : ℝ) - 0‖ ≤ 0 :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp
  exact conditionalDeltaMethod_ae_of_remainderRate (φ := fun x : ℝ => x ^ 2) (Dφ := univ)
    (P := 0) (0 : ℝ →L[ℝ] ℝ) (q := fun t => t ^ 2)
    (fun x hx y _ hxy => pow_le_pow_left₀ hx hxy 2) one_pos (fun h _ _ => by simp) hr
    (a := fun _ => 0) tendsto_const_nhds hrate (Ω := Unit) (μ := Measure.dirac ())
    (W := fun _ => Unit) (ξ := fun _ => Measure.dirac ()) (Pn := fun _ _ => 0)
    (Ph := fun n _ _ => ((n : ℝ) + 1)⁻¹) hreg hsep hPn hboot

/-- Non-vacuity of `conditionalDeltaMethod_ae_of_frechetRate`: the square map at `P = 0`
(derivative `0`, `K₀ = 1`, `q(t) = t²`) with `r_n = (n + 1)³`, `b_n = n + 1`, `c = 2`, `P_n = 0`
and the one-point bootstrap `P̂_n = r_n⁻¹` (law of `r_n(P̂_n − P_n)` equal to `δ₁`). -/
example : ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun n : ℕ => dBL ((Measure.dirac ()).map
    fun _ : Unit => (((n : ℝ) + 1) ^ 3) • ((fun x : ℝ => x ^ 2) (((n : ℝ) + 1) ^ 3)⁻¹ -
      (fun x : ℝ => x ^ 2) 0)) ((Measure.dirac (1 : ℝ)).map (0 : ℝ →L[ℝ] ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp h1
  have hbr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h1)).congr fun n => ?_
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp
  have hqc : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3 * (2 * ((n : ℝ) + 1) /
      ((n : ℝ) + 1) ^ 3) ^ 2) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop h1).congr fun n => ?_
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hboot : ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun n : ℕ => dBL ((Measure.dirac ()).map
      fun _ : Unit => (((n : ℝ) + 1) ^ 3) • ((((n : ℝ) + 1) ^ 3)⁻¹ - 0))
      (Measure.dirac (1 : ℝ))) atTop (𝓝 0) := by
    have e : ∀ n : ℕ, ((Measure.dirac ()).map fun _ : Unit => (((n : ℝ) + 1) ^ 3) •
        ((((n : ℝ) + 1) ^ 3)⁻¹ - 0)) = Measure.dirac (1 : ℝ) := by
      intro n
      rw [Measure.map_const, measure_univ, one_smul]
      congr 1
      have hn0 : (((n : ℝ) + 1) ^ 3) ≠ 0 := by positivity
      simp [hn0]
    have h0 : dBL (Measure.dirac (1 : ℝ)) (Measure.dirac 1) = 0 := by
      simp [dBL, Real.iSup_const_zero]
    refine Eventually.of_forall fun _ => ?_
    simp only [e, h0]
    exact tendsto_const_nhds
  have hsep : ∃ S : Set ℝ, IsSeparable S ∧ Measure.dirac (1 : ℝ) Sᶜ = 0 :=
    ⟨{1}, (countable_singleton 1).isSeparable, by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 1).compl]; simp⟩
  have hreg : ∀ᵐ _ω ∂(Measure.dirac ()), ∀ᶠ n : ℕ in atTop, (0 : ℝ) ∈ (univ : Set ℝ) ∧
      (∀ᵐ _w ∂(Measure.dirac ()), (((n : ℝ) + 1) ^ 3)⁻¹ ∈ (univ : Set ℝ)) ∧
      AEMeasurable (fun _ : Unit => (((n : ℝ) + 1) ^ 3)⁻¹) (Measure.dirac ()) ∧
      AEMeasurable (fun _ : Unit => (fun x : ℝ => x ^ 2) (((n : ℝ) + 1) ^ 3)⁻¹)
        (Measure.dirac ()) :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      ⟨mem_univ _, Eventually.of_forall fun _ => mem_univ _,
        Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable⟩
  have hLIL : ∀ᵐ _ω ∂(Measure.dirac ()), ∀ c₁ : ℝ, 1 < c₁ →
      ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ 3 * ‖(0 : ℝ) - 0‖ ≤ c₁ * ((n : ℝ) + 1) :=
    Eventually.of_forall fun _ c₁ hc₁ => Eventually.of_forall fun n => by
      rw [sub_self, norm_zero, mul_zero]
      have : (0 : ℝ) < c₁ := by linarith
      positivity
  exact conditionalDeltaMethod_ae_of_frechetRate (φ := fun x : ℝ => x ^ 2) (Dφ := univ)
    (P := 0) (0 : ℝ →L[ℝ] ℝ) (q := fun t => t ^ 2)
    (fun x hx y _ hxy => pow_le_pow_left₀ hx hxy 2) zero_le_one one_pos
    (fun h _ _ => by simp [Real.norm_eq_abs, sq_abs]) hr h1 hbr (c := 2) one_lt_two hqc
    (Ω := Unit) (μ := Measure.dirac ()) (W := fun _ => Unit) (ξ := fun _ => Measure.dirac ())
    (Pn := fun _ _ => 0) (Ph := fun n _ _ => (((n : ℝ) + 1) ^ 3)⁻¹) hreg hsep hLIL hboot

end Rate

end EmpiricalProcess
