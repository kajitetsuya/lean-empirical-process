/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.Contiguity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Contiguity for sequences: Theorem 3.11.5

van der Vaart and Wellner (2023), Theorem 3.11.5 (p. 551): for sequences of probability
measures `Pₙ`, `Qₙ`, the statements of Theorem 3.11.2 may be read along subsequences instead
of subnets. The book's proof: "in every metric space a limit point of a sequence (possibly
along a subnet) is always also the limit of a subsequence". Here this is
`WeakConv.exists_strictMono_of_le_atTop`: for
measurable maps into a separable pseudometric space with its Borel σ-algebra, under probability
measures and with a probability limit, weak convergence along a nontrivial filter
`l ≤ atTop` (the library's encoding of a subnet) yields a subsequence along which the laws
converge, since convergence in distribution is pseudo-metrizable (Lévy–Prokhorov, Mathlib).

## Main declarations

* `WeakConv.exists_strictMono_of_le_atTop`: a weak limit along a subnet of a sequence of
  measurable maps into a separable Borel space (probability laws) is a weak limit along a
  subsequence.
* `contiguous_atTop_iff_subseq_measure_Ioi`: **Theorem 3.11.5, (i) ⇔ (ii)**.
* `contiguous_atTop_iff_subseq_lintegral_eq_one`: **Theorem 3.11.5, (i) ⇔ (iii)**.
* `contiguous_atTop_iff_outerProb`: **Theorem 3.11.5, (i) ⇔ (iv)**.
* `contiguous_atTop_tfae`: **Theorem 3.11.5**, (i)–(v) equivalent.

## Conventions

As in `Statistics.Contiguity`: `dQ/dP` is `likelihoodRatio Q P`, (ii) is read as `L (0, ∞) = 1`
and (iii) as `∫⁻ x⁺ dV = 1` for the limit law; subsequences are strictly monotone `φ : ℕ → ℕ`;
(iv) is for arbitrary maps with outer probabilities.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction

section Subsequence

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {D : Type*} [PseudoMetricSpace D] [SeparableSpace D]
  [MeasurableSpace D] [BorelSpace D] {X : ∀ n, Ω n → D}

/-- **A weak limit along a subnet is a weak limit along a subsequence** (vdV&W (2023), proof of
Theorem 3.11.5, p. 551): if the maps `Xₙ` into a separable pseudometric Borel space are measurable
(under probability measures `μₙ`) and `Xₙ ⇝ L` for a probability measure `L` along a
nontrivial filter `l ≤ atTop`, then `X_{φ(n)} ⇝ L` for some strictly increasing `φ`. -/
theorem WeakConv.exists_strictMono_of_le_atTop (hX : ∀ n, Measurable (X n)) {L : Measure D}
    [IsProbabilityMeasure L] {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (h : WeakConv μ X l L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakConv (fun n => μ (φ n)) (fun n => X (φ n)) atTop L := by
  have hint : ∀ (f : D →ᵇ ℝ) n,
      outerExp (μ n) (fun ω => f (X n ω)) = ∫ x, f x ∂((μ n).map (X n)) := fun f n => by
    rw [outerExp_eq_integral (isBoundedMap_comp f (X n)) (f.continuous.measurable.comp (hX n)),
      integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable]
  let ν : ℕ → ProbabilityMeasure D := fun n =>
    ⟨(μ n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).2 inferInstance⟩
  let L' : ProbabilityMeasure D := ⟨L, inferInstance⟩
  have hν : Tendsto ν l (𝓝 L') := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    simpa only [ν, L', ProbabilityMeasure.coe_mk, hint] using h f
  have hc : MapClusterPt L' atTop ν := ClusterPt.mono hν.mapClusterPt (map_mono hl)
  obtain ⟨φ, hφ, hφt⟩ := hc.tendsto_subseq
  refine ⟨φ, hφ, fun f => ?_⟩
  have h2 : Tendsto (fun n => ∫ x, f x ∂(ν (φ n) : Measure D)) atTop
      (𝓝 (∫ x, f x ∂(L' : Measure D))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hφt f
  simpa only [ν, L', ProbabilityMeasure.coe_mk, hint] using h2

end Subsequence

section Theorem3115

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]

/-- **Theorem 3.11.5, (i) ⇔ (ii)** (p. 551): `Qₙ ◁ Pₙ` if and only if every weak limit `L` of
`dPₙ/dQₙ` under `Qₙ` along a subsequence has `L (0, ∞) = 1`. -/
theorem contiguous_atTop_iff_subseq_measure_Ioi :
    Contiguous Q P atTop ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure ℝ, IsProbabilityMeasure L →
      WeakConv (fun n => Q (φ n)) (fun n => likelihoodRatio (P (φ n)) (Q (φ n))) atTop L →
        L (Ioi 0) = 1 := by
  rw [contiguous_iff_measure_Ioi]
  constructor
  · intro h φ hφ L hL hconv
    exact h (map φ atTop) hφ.tendsto_atTop inferInstance L hL fun f =>
      tendsto_map'_iff.2 (hconv f)
  · intro h l hl hne L hL hconv
    have := hne
    have := hL
    obtain ⟨φ, hφ, hφc⟩ :=
      hconv.exists_strictMono_of_le_atTop (fun n => measurable_likelihoodRatio _ _) hl
    exact h φ hφ L hL hφc

/-- **Theorem 3.11.5, (i) ⇔ (iii)** (p. 551): `Qₙ ◁ Pₙ` if and only if every weak limit `V` of
`dQₙ/dPₙ` under `Pₙ` along a subsequence has `EV = 1`. -/
theorem contiguous_atTop_iff_subseq_lintegral_eq_one :
    Contiguous Q P atTop ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      WeakConv (fun n => P (φ n)) (fun n => likelihoodRatio (Q (φ n)) (P (φ n))) atTop ν →
        ∫⁻ x, ENNReal.ofReal x ∂ν = 1 := by
  rw [contiguous_iff_lintegral_eq_one]
  constructor
  · intro h φ hφ ν hν hconv
    exact h (map φ atTop) hφ.tendsto_atTop inferInstance ν hν fun f =>
      tendsto_map'_iff.2 (hconv f)
  · intro h l hl hne ν hν hconv
    have := hne
    have := hν
    obtain ⟨φ, hφ, hφc⟩ :=
      hconv.exists_strictMono_of_le_atTop (fun n => measurable_likelihoodRatio _ _) hl
    exact h φ hφ ν hν hφc

/-- **Theorem 3.11.5, (i) ⇔ (iv)** (p. 551): `Qₙ ◁ Pₙ` if and only if `Tₙ → 0` in outer
`Pₙ`-probability implies `Tₙ → 0` in outer `Qₙ`-probability, for arbitrary maps `Tₙ`. -/
theorem contiguous_atTop_iff_outerProb :
    Contiguous Q P atTop ↔ ∀ T : ∀ n, Ω n → ℝ,
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε < |T n ω|}) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {ω | ε < |T n ω|}) atTop (𝓝 0) := by
  constructor
  · intro h T hT ε hε
    exact contiguous_iff_outerProb.1 h atTop le_rfl T hT ε hε
  · intro h
    rw [contiguous_atTop_iff]
    intro A _ hPA
    set T : ∀ n, Ω n → ℝ := fun n => (A n).indicator fun _ => (1 : ℝ) with hTdef
    have hsub : ∀ n (ε : ℝ), 0 < ε → {ω | ε < |T n ω|} ⊆ A n := by
      intro n ε hε ω hω
      by_contra hn
      have hω' : ε < |T n ω| := hω
      simp only [hTdef, indicator_of_notMem hn, abs_zero] at hω'
      linarith
    have heq : ∀ n, {ω | (1 / 2 : ℝ) < |T n ω|} = A n := by
      intro n
      refine Subset.antisymm (hsub n _ (by norm_num)) fun ω hω => ?_
      show (1 / 2 : ℝ) < |T n ω|
      simp only [hTdef, indicator_of_mem hω, abs_one]
      norm_num
    have hT : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε < |T n ω|}) atTop (𝓝 0) :=
      fun ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPA
        (fun _ => zero_le) fun n => measure_mono (hsub n ε hε)
    simpa only [heq] using h T hT (1 / 2) (by norm_num)

/-- **Theorem 3.11.5** (p. 551): for sequences of probability measures, the following are
equivalent: (i) `Qₙ ◁ Pₙ`; (ii) every subsequential weak limit `L` of `dPₙ/dQₙ` under `Qₙ` has
`L (0, ∞) = 1`; (iii) every subsequential weak limit `V` of `dQₙ/dPₙ` under `Pₙ` has `EV = 1`;
(iv) for arbitrary maps `Tₙ`, `Tₙ → 0` in outer `Pₙ`-probability implies `Tₙ → 0` in outer
`Qₙ`-probability; (v) `Pₙ(Aₙ) → 0` implies
`Qₙ(Aₙ) → 0`. -/
theorem contiguous_atTop_tfae : List.TFAE
    [Contiguous Q P atTop,
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure ℝ, IsProbabilityMeasure L →
        WeakConv (fun n => Q (φ n)) (fun n => likelihoodRatio (P (φ n)) (Q (φ n))) atTop L →
          L (Ioi 0) = 1,
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
        WeakConv (fun n => P (φ n)) (fun n => likelihoodRatio (Q (φ n)) (P (φ n))) atTop ν →
          ∫⁻ x, ENNReal.ofReal x ∂ν = 1,
      ∀ T : ∀ n, Ω n → ℝ,
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε < |T n ω|}) atTop (𝓝 0)) →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q n {ω | ε < |T n ω|}) atTop (𝓝 0),
      ∀ A : ∀ n, Set (Ω n), (∀ n, MeasurableSet (A n)) →
        Tendsto (fun n => P n (A n)) atTop (𝓝 0) → Tendsto (fun n => Q n (A n)) atTop (𝓝 0)] := by
  tfae_have 1 ↔ 2 := contiguous_atTop_iff_subseq_measure_Ioi
  tfae_have 1 ↔ 3 := contiguous_atTop_iff_subseq_lintegral_eq_one
  tfae_have 1 ↔ 4 := contiguous_atTop_iff_outerProb
  tfae_have 1 ↔ 5 := contiguous_atTop_iff
  tfae_finish

end Theorem3115

end EmpiricalProcess
