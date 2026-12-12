/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Measurability
import Mathlib.Topology.Sequences

/-!
# Pointwise approximation inside a uniformly Lipschitz class

For Lemma 3.13.15 of van der Vaart and Wellner (2023), p. 576, uniform Lipschitzness
on a separable metric input space supplies a countable subfamily of the ORIGINAL class
approximating every member at every input. No bounded envelope, entropy or measurability
assumption is needed for this structural fact. The input is nonempty, as every normed
input space in the composition application is. The function class may be empty.

The topology on the class is induced by evaluations on a countable dense input grid.
Convergence on that grid extends to every input by the common Lipschitz bound.
-/

namespace EmpiricalProcess

open Filter Topology Set TopologicalSpace
open scoped NNReal

private theorem tendsto_of_lipschitz_dense_grid {V : Type*} [PseudoMetricSpace V]
    {q : ℕ → V} (hq : DenseRange q) {K : NNReal} {f : V → ℝ} {g : ℕ → V → ℝ}
    (hf : LipschitzWith K f) (hg : ∀ n, LipschitzWith K (g n))
    (hgrid : ∀ i, Tendsto (fun n => g n (q i)) atTop (𝓝 (f (q i)))) (v : V) :
    Tendsto (fun n => g n v) atTop (𝓝 (f v)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  let δ : ℝ := ε / (4 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨i, hi⟩ := hq.exists_dist_lt v hδ
  have hKp : (K : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hnear : (K : ℝ) * dist v (q i) < ε / 4 := by
    calc (K : ℝ) * dist v (q i) ≤ ((K : ℝ) + 1) * dist v (q i) := by
          nlinarith [show 0 ≤ dist v (q i) from dist_nonneg]
      _ < ((K : ℝ) + 1) * δ :=
          mul_lt_mul_of_pos_left hi (by positivity)
      _ = ε / 4 := by dsimp [δ]; field_simp [hKp]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hgrid i) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hgn := (hg n).dist_le_mul v (q i)
  have hfn := hf.dist_le_mul (q i) v
  calc dist (g n v) (f v) ≤ dist (g n v) (g n (q i)) + dist (g n (q i)) (f v) :=
        dist_triangle _ _ _
    _ ≤ dist (g n v) (g n (q i)) +
        (dist (g n (q i)) (f (q i)) + dist (f (q i)) (f v)) :=
        add_le_add (le_refl _) (dist_triangle _ _ _)
    _ ≤ (K : ℝ) * dist v (q i) +
        (dist (g n (q i)) (f (q i)) + (K : ℝ) * dist (q i) v) :=
        add_le_add hgn (add_le_add (le_refl _) hfn)
    _ < ε := by rw [dist_comm (q i) v]; linarith [hN n hn]

/-- A uniformly Lipschitz class on a nonempty separable input space contains a countable
subfamily approximating every original member pointwise everywhere. This derives the
approximation used in the bounded composition setting of Lemma 3.13.15 (p. 576);
neither countability of the original class nor a supplied separability premise is required. -/
theorem exists_countable_subset_pointwise_of_lipschitz {V : Type*}
    [PseudoMetricSpace V] [SeparableSpace V] [Nonempty V]
    {Θ : Set (V → ℝ)} {K : NNReal} (hΘ : ∀ f ∈ Θ, LipschitzWith K f) :
    ∃ G ⊆ Θ, G.Countable ∧ ∀ f ∈ Θ, ∃ g : ℕ → V → ℝ,
      (∀ n, g n ∈ G) ∧ ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (f v)) := by
  classical
  let q : ℕ → V := TopologicalSpace.denseSeq V
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq V
  let e : Θ → ℕ → ℝ := fun f i => f.1 (q i)
  let : TopologicalSpace Θ := TopologicalSpace.induced e inferInstance
  let : SecondCountableTopology Θ := secondCountableTopology_induced Θ (ℕ → ℝ) e
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Θ
  refine ⟨Subtype.val '' D, ?_, hDc.image _, ?_⟩
  · rintro f ⟨g, _, rfl⟩
    exact g.2
  · intro f hf
    let f' : Θ := ⟨f, hf⟩
    obtain ⟨g, hgD, hgf⟩ := mem_closure_iff_seq_limit.1 (hDd f')
    refine ⟨fun n => (g n).1, fun n => ⟨g n, hgD n, rfl⟩, ?_⟩
    have he : Continuous e := continuous_induced_dom
    have hgrid : ∀ i, Tendsto (fun n => (g n).1 (q i)) atTop (𝓝 (f (q i))) := by
      intro i
      exact (((continuous_apply i).comp he).tendsto f').comp hgf
    exact tendsto_of_lipschitz_dense_grid hq (hΘ f hf) (fun n => hΘ _ (g n).2) hgrid

/-- Uniform Lipschitzness on a separable Borel input derives pointwise measurability of
the original class, with a countable subfamily lying inside that class. -/
theorem isPointwiseMeasurable_of_lipschitz {V : Type*}
    [PseudoMetricSpace V] [SeparableSpace V] [Nonempty V]
    [MeasurableSpace V] [BorelSpace V] {Θ : Set (V → ℝ)} {K : ℝ≥0}
    (hΘ : ∀ f ∈ Θ, LipschitzWith K f) : IsPointwiseMeasurable Θ := by
  refine ⟨fun f hf => (hΘ f hf).continuous.measurable, ?_⟩
  exact exists_countable_subset_pointwise_of_lipschitz hΘ

/-- For two fixed measurable input maps, the SAME original Lipschitz-class approximants
give pointwise measurability of the actual composed differences and their squares.
No generic subtraction, correlated-composition or square closure for P-measurability
is used. These are the auxiliary classes in Lemma 3.13.14, p. 575. -/
theorem isPointwiseMeasurable_comp_sub_sq_of_lipschitz {V X : Type*}
    [PseudoMetricSpace V] [SeparableSpace V] [Nonempty V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X]
    {Θ : Set (V → ℝ)} {K : ℝ≥0} (hΘ : ∀ f ∈ Θ, LipschitzWith K f)
    {g₀ g₁ : X → V} (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    IsPointwiseMeasurable ((fun f => f ∘ g₁ - f ∘ g₀) '' Θ) ∧
    IsPointwiseMeasurable
      ((fun f z => f z ^ 2) '' ((fun f => f ∘ g₁ - f ∘ g₀) '' Θ)) := by
  classical
  obtain ⟨G, hGΘ, hGc, hGa⟩ := exists_countable_subset_pointwise_of_lipschitz hΘ
  let d : (V → ℝ) → X → ℝ := fun f z => f (g₁ z) - f (g₀ z)
  have hdm : ∀ f ∈ Θ, Measurable (d f) := by
    intro f hf
    exact ((hΘ f hf).continuous.measurable.comp hg₁).sub
      ((hΘ f hf).continuous.measurable.comp hg₀)
  have hda : ∀ f ∈ Θ, ∃ u : ℕ → V → ℝ, (∀ n, u n ∈ G) ∧
      ∀ z, Tendsto (fun n => d (u n) z) atTop (𝓝 (d f z)) := by
    intro f hf
    obtain ⟨u, hu, huf⟩ := hGa f hf
    exact ⟨u, hu, fun z => (huf (g₁ z)).sub (huf (g₀ z))⟩
  constructor
  · refine ⟨?_, d '' G, image_mono hGΘ, hGc.image _, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact hdm f hf
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨u, hu, huf⟩ := hda f hf
      exact ⟨fun n => d (u n), fun n => ⟨u n, hu n, rfl⟩, huf⟩
  · refine ⟨?_, (fun f z => d f z ^ 2) '' G, ?_, hGc.image _, ?_⟩
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact (hdm f hf).pow_const 2
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨d f, ⟨f, hGΘ hf, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      obtain ⟨u, hu, huf⟩ := hda f hf
      exact ⟨fun n z => d (u n) z ^ 2, fun n => ⟨u n, hu n, rfl⟩,
        fun z => (huf z).pow 2⟩

end EmpiricalProcess
