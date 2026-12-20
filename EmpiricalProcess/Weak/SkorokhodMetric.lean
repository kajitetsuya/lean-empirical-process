/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Cadlag
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Sort

/-!
# The Skorokhod metric

van der Vaart and Wellner (2023), §1.14.1 (pp. 83–87) and Problems 1.14.2–1.14.7 and 1.14.11
(pp. 107–109): the Skorokhod (J₁) distance on cadlag functions, the bounds (1.14.7), and
separability.

For functions `z, w : T → E` on a linearly ordered time set `T`, the Skorokhod distance (p. 83) is
`d(z, w) = inf_φ max (sup_t d(φ(t), t), sup_t d(z(φ(t)), w(t)))`, the infimum over increasing
bijections `φ : T ≃o T` (time changes). The book's metric uses the sum of the two suprema instead
of their maximum; the two metrics satisfy `d_max ≤ d_sum ≤ 2 d_max`, so they have the same
topology, the same Cauchy sequences and the same totally bounded sets.

## Main declarations

* `skorokhodEDist`, `timeChangeEDist`: the Skorokhod distance and the size of a time change,
  with values in `[0, ∞]`; `skorokhodEDist_le_iSup_edist`: it is at most the uniform distance
  (p. 83).
* `skorokhodEDist_comm`, `skorokhodEDist_triangle`, `eq_of_skorokhodEDist_eq_zero`:
  **Problem 1.14.2** (p. 107), the metric axioms; distance zero forces equality for
  right-continuous functions.
* `SkorokhodSpace T E`: the cadlag functions `T → E`; `SkorokhodSpace.instMetricSpace`: the
  Skorokhod metric on it, for a compact time set (p. 83).
* `exists_pos_forall_skorokhodEDist_lt_edist_apply_lt` and `edist_apply_le_skorokhodEDist`:
  **Problem 1.14.4** (p. 108), the coordinate projection at `t` is continuous at every `z`
  continuous at `t` ((i), "if" part), and `1`-Lipschitz at the endpoints ((ii)).
* `tendstoUniformly_of_tendsto_skorokhodEDist`,
  `tendstoUniformly_of_tendsto_skorokhodEDist_of_continuous`: **Problem 1.14.3** (p. 107).
* `piecewiseLinear`, `piecewiseLinearTimeChange`, `timeChangeEDist_piecewiseLinearTimeChange_le`:
  piecewise-linear time changes of `[a, b]` through prescribed nodes, which move points by at most
  the largest node displacement (the device of p. 86).
* `skorokhodEDist_unitJump_le`, `exists_dist_unitJump_eq_one`: non-vacuity. The jumps
  `1{u ≤ ·}` and `1{v ≤ ·}` on `[0, 1]` are at Skorokhod distance at most `|u − v|` and at uniform
  distance `1` (p. 83).
* `gridDiscretization`: the discretization `z_δ` of p. 86 along a grid;
  `skorokhodEDist_gridDiscretization_le` and
  `skorokhodEDist_gridDiscretization_le_skorokhodModulus`: the first bound of **(1.14.7)**
  (p. 86), `d(z, z_δ) ≤ max (δ, 2 w'(z, δ))`; `dist_le_of_skorokhodModulus_lt`: the second
  bound of (1.14.7).
* `gridStep`, `isCadlag_gridStep`, `skorokhodEDist_gridStep_le`: step functions on a grid are
  cadlag and approximate `z` in the Skorokhod distance.
* `separableSpace_skorokhodSpace_Icc`: **Problem 1.14.6** (p. 108), `D[a, b]` is separable.
* `exists_pos_forall_skorokhodEDist_lt_skorokhodModulus_lt`: **Problem 1.14.11 (ii)** (p. 109),
  upper semicontinuity of `w'(·, δ)` for the Skorokhod distance.

## Conventions and deviations

* The time set is any linear order `T`; for the metric axioms it carries an extended metric
  whose topology is the order topology, and for the metric space `SkorokhodSpace T E` it is
  moreover compact (the book: `[0, 1]`). `T = [a, b]` is the subtype `Set.Icc a b`. The values
  lie in any (extended, pseudo)metric space (the book: `ℝ`). Problems 1.14.3, 1.14.4 and
  1.14.11 (ii) are stated for any time set with an extended metric.
* The Skorokhod distance is the infimum of the maximum of the two suprema, not of their sum as
  in the book (p. 83). Since `d_max ≤ d_sum ≤ 2 d_max`, the two metrics are uniformly
  equivalent: same topology, Cauchy sequences and totally bounded sets. The fit term compares
  `z ∘ φ` with `w`; the book writes `|x − y ∘ λ|`, which is the same after replacing `φ` by its
  inverse (`skorokhodEDist_comm`).
* Distances are extended reals; `SkorokhodSpace.dist_eq` relates the real metric to
  `skorokhodEDist`.
* The discretization bounds, the piecewise-linear time changes and separability are for
  `T = [a, b]` with `a < b`. The grid `a = g 0 < ⋯ < g l = b` replaces the book's grid
  `0 = s₀ < ⋯ < s_l = 1`. The first bound of (1.14.7) reads `max (δ, 2 w'(z, δ))`: this is
  the book's `2 w'(z, δ) + δ` with the sum replaced by the maximum, matching the change from sum
  to maximum in the metric (not a sharpening); the second is stated with distances to any
  centre `c ∈ E` (the book: `‖z‖` for real `z`). Neither needs `z` to be cadlag.
* Problem 1.14.4 (i) is proved in the "if" direction only.

## Not formalized

* Nothing among the results this file covers; the remaining parts of §1.14 are formalized in the
  files listed below or recorded there as not formalized.

See also `EmpiricalProcess.Weak.SkorokhodTightness` (Problem 1.14.7, compactness through `w'`),
`EmpiricalProcess.Weak.SkorokhodComplete` (Problems 1.14.8 and 1.14.9),
`EmpiricalProcess.Weak.SkorokhodCompactness` (Lemma 1.14.1) and
`EmpiricalProcess.Weak.SkorokhodWeakConvergence` (the "only if" part of Problem 1.14.4 (i) and
Problem 1.14.5).
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric
open scoped ENNReal

section EDist

variable {T E : Type*} [LinearOrder T] [PseudoEMetricSpace T] [PseudoEMetricSpace E]

/-- The size `sup_t d(φ(t), t)` of a time change. -/
noncomputable def timeChangeEDist (φ : T ≃o T) : ℝ≥0∞ := ⨆ t, edist (φ t) t

/-- **The Skorokhod distance** of p. 83: the infimum over increasing bijections `φ` of the time
set of `max (sup_t d(φ(t), t), sup_t d(z(φ(t)), w(t)))`. The book takes the sum of the two
suprema; the maximum gives a uniformly equivalent metric (`d_max ≤ d_sum ≤ 2 d_max`), with the
same topology, Cauchy sequences and totally bounded sets. -/
noncomputable def skorokhodEDist (z w : T → E) : ℝ≥0∞ :=
  ⨅ φ : T ≃o T, max (timeChangeEDist φ) (⨆ t, edist (z (φ t)) (w t))

theorem skorokhodEDist_le (z w : T → E) (φ : T ≃o T) :
    skorokhodEDist z w ≤ max (timeChangeEDist φ) (⨆ t, edist (z (φ t)) (w t)) :=
  iInf_le _ φ

theorem timeChangeEDist_refl : timeChangeEDist (OrderIso.refl T) = 0 := by
  simp [timeChangeEDist]

theorem timeChangeEDist_symm (φ : T ≃o T) : timeChangeEDist φ.symm = timeChangeEDist φ := by
  unfold timeChangeEDist
  rw [← φ.toEquiv.iSup_comp]
  simp [edist_comm]

theorem timeChangeEDist_trans (φ ψ : T ≃o T) :
    timeChangeEDist (ψ.trans φ) ≤ timeChangeEDist φ + timeChangeEDist ψ := by
  refine iSup_le fun t => ?_
  calc edist (φ (ψ t)) t ≤ edist (φ (ψ t)) (ψ t) + edist (ψ t) t := edist_triangle _ _ _
    _ ≤ timeChangeEDist φ + timeChangeEDist ψ :=
      add_le_add (le_iSup (fun s => edist (φ s) s) (ψ t)) (le_iSup (fun s => edist (ψ s) s) t)

/-- **The Skorokhod distance is at most the uniform distance** (p. 83: `id` is a time change). -/
theorem skorokhodEDist_le_iSup_edist (z w : T → E) :
    skorokhodEDist z w ≤ ⨆ t, edist (z t) (w t) :=
  (skorokhodEDist_le z w (OrderIso.refl T)).trans (by simp [timeChangeEDist_refl])

theorem skorokhodEDist_self (z : T → E) : skorokhodEDist z z = 0 :=
  le_antisymm ((skorokhodEDist_le_iSup_edist z z).trans (by simp)) bot_le

/-- **Symmetry** of the Skorokhod distance (Problem 1.14.2, p. 107). -/
theorem skorokhodEDist_comm (z w : T → E) : skorokhodEDist z w = skorokhodEDist w z := by
  have key : ∀ z w : T → E, skorokhodEDist w z ≤ skorokhodEDist z w := by
    intro z w
    refine le_iInf fun φ => (skorokhodEDist_le w z φ.symm).trans (le_of_eq ?_)
    rw [timeChangeEDist_symm]
    congr 1
    rw [← φ.toEquiv.iSup_comp]
    simp [edist_comm]
  exact le_antisymm (key w z) (key z w)

/-- **Triangle inequality** for the Skorokhod distance (Problem 1.14.2, p. 107). -/
theorem skorokhodEDist_triangle (z w u : T → E) :
    skorokhodEDist z u ≤ skorokhodEDist z w + skorokhodEDist w u := by
  refine ENNReal.le_iInf_add_iInf fun φ ψ => ?_
  refine (skorokhodEDist_le z u (ψ.trans φ)).trans (max_le ?_ ?_)
  · exact (timeChangeEDist_trans φ ψ).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine iSup_le fun t => ?_
    calc edist (z (φ (ψ t))) (u t) ≤ edist (z (φ (ψ t))) (w (ψ t)) + edist (w (ψ t)) (u t) :=
          edist_triangle _ _ _
      _ ≤ max (timeChangeEDist φ) (⨆ s, edist (z (φ s)) (w s)) +
          max (timeChangeEDist ψ) (⨆ s, edist (w (ψ s)) (u s)) :=
        add_le_add ((le_iSup (fun s => edist (z (φ s)) (w s)) (ψ t)).trans (le_max_right _ _))
          ((le_iSup (fun s => edist (w (ψ s)) (u s)) t).trans (le_max_right _ _))

/-- A Skorokhod distance below `ε` is witnessed by a time change. -/
theorem exists_of_skorokhodEDist_lt {z w : T → E} {ε : ℝ≥0∞} (h : skorokhodEDist z w < ε) :
    ∃ φ : T ≃o T, timeChangeEDist φ < ε ∧ ∀ t, edist (z (φ t)) (w t) < ε := by
  obtain ⟨φ, hφ⟩ := iInf_lt_iff.1 h
  rw [max_lt_iff] at hφ
  exact ⟨φ, hφ.1, fun t => (le_iSup (fun s => edist (z (φ s)) (w s)) t).trans_lt hφ.2⟩

end EDist

section Zero

variable {T E : Type*} [LinearOrder T] [PseudoEMetricSpace T] [OrderTopology T]
  [PseudoEMetricSpace E]

omit [OrderTopology T] in
/-- A time change of small size moves a point of an open set only inside the set. -/
theorem exists_pos_forall_timeChangeEDist_lt_mem {O : Set T} (hO : IsOpen O) {s : T}
    (hs : s ∈ O) : ∃ r > 0, ∀ φ : T ≃o T, timeChangeEDist φ < r → φ s ∈ O := by
  obtain ⟨r, hr, hsub⟩ := EMetric.isOpen_iff.1 hO s hs
  exact ⟨r, hr, fun φ hφ => hsub ((le_iSup (fun t => edist (φ t) t) s).trans_lt hφ)⟩

/-- If `t` has an immediate successor `u` (no point strictly between them), a small time change
fixes `t`. -/
private theorem exists_pos_forall_timeChangeEDist_lt_eq_of_succ {t u : T} (htu : t < u)
    (hgap : Ioo t u = ∅) : ∃ r > 0, ∀ φ : T ≃o T, timeChangeEDist φ < r → φ t = t := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_pos_forall_timeChangeEDist_lt_mem isOpen_Iio (show t ∈ Iio u
    from htu)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_pos_forall_timeChangeEDist_lt_mem isOpen_Ioi (show u ∈ Ioi t
    from htu)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun φ hφ => ?_⟩
  have hφ₁ : φ t < u := h₁ φ (hφ.trans_le (min_le_left _ _))
  have hφ₂ : t < φ u := h₂ φ (hφ.trans_le (min_le_right _ _))
  have hle : t ≤ φ t := by
    by_contra hlt
    push Not at hlt
    have hm : φ.symm t ∈ Ioo t u := by
      constructor
      · rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact hlt
      · rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact hφ₂
    rw [hgap] at hm
    exact hm
  rcases eq_or_lt_of_le hle with h | h
  · exact h.symm
  · have : φ t ∈ Ioo t u := ⟨h, hφ₁⟩
    rw [hgap] at this
    exact absurd this (notMem_empty _)

omit [PseudoEMetricSpace T] [OrderTopology T] in
/-- At the greatest point every time change is the identity. -/
private theorem orderIso_apply_eq_of_isMax (φ : T ≃o T) {t : T} (ht : ∀ u, u ≤ t) : φ t = t :=
  le_antisymm (ht _) (by
    have := ht (φ.symm t)
    rwa [← φ.le_iff_le, φ.apply_symm_apply] at this)

/-- **Distance zero forces equality** (Problem 1.14.2, p. 107): two right-continuous functions
at Skorokhod distance zero coincide. Only right-continuity is used; the time set is any linear
order whose topology (the order topology) comes from an extended metric. -/
theorem eq_of_skorokhodEDist_eq_zero {E : Type*} [EMetricSpace E] {z w : T → E}
    (hz : IsRightContinuous z) (hw : IsRightContinuous w) (h : skorokhodEDist z w = 0) :
    z = w := by
  funext t
  refine edist_eq_zero.1 (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    bot_le)
  rw [zero_add]
  set η : ℝ≥0∞ := (ε : ℝ≥0∞) / 3 with hη
  have hη0 : 0 < η := ENNReal.div_pos (by exact_mod_cast hε.ne') ENNReal.ofNat_ne_top
  have h3 : η + η + η = ε := ENNReal.add_thirds _
  -- `φ` fixing `t` with a good fit gives the bound directly
  have hfix : (∃ r > 0, ∀ φ : T ≃o T, timeChangeEDist φ < r → φ t = t) →
      edist (z t) (w t) ≤ ε := by
    rintro ⟨r, hr, hφ⟩
    obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodEDist_lt (h.trans_lt (lt_min hr hη0))
    have := hφ2 t
    rw [hφ φ (hφ1.trans_le (min_le_left _ _))] at this
    have hηε : η ≤ ε := by
      rw [← h3, add_assoc]
      exact le_self_add
    exact (this.trans_le (min_le_right _ _)).le.trans hηε
  by_cases htop : ∀ u, u ≤ t
  · exact hfix ⟨1, one_pos, fun φ _ => orderIso_apply_eq_of_isMax φ htop⟩
  push Not at htop
  obtain ⟨u, hu⟩ := htop
  have hU : {s | edist (z s) (z t) < η ∧ edist (w s) (w t) < η} ∈ 𝓝[>] t :=
    Filter.Eventually.and (p := fun s => edist (z s) (z t) < η)
      (q := fun s => edist (w s) (w t) < η)
      (hz t (Metric.eball_mem_nhds _ hη0)) (hw t (Metric.eball_mem_nhds _ hη0))
  obtain ⟨u', hu', hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hu).1 hU
  rcases (Ioo t u').eq_empty_or_nonempty with hgap | ⟨s, hs⟩
  · exact hfix (exists_pos_forall_timeChangeEDist_lt_eq_of_succ hu' hgap)
  obtain ⟨r, hr, hφ⟩ := exists_pos_forall_timeChangeEDist_lt_mem isOpen_Ioo hs
  obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodEDist_lt (h.trans_lt (lt_min hr hη0))
  have hφs := hsub (hφ φ (hφ1.trans_le (min_le_left _ _)))
  have hs' := hsub hs
  calc edist (z t) (w t) ≤ edist (z t) (z (φ s)) + edist (z (φ s)) (w s) + edist (w s) (w t) :=
        edist_triangle4 _ _ _ _
    _ ≤ η + η + η := by
        gcongr
        · rw [edist_comm]; exact hφs.1.le
        · exact ((hφ2 s).trans_le (min_le_right _ _)).le
        · exact hs'.2.le
    _ = ε := h3

end Zero

/-! ### The Skorokhod space -/

section SpaceDef

variable (T E : Type*) [LinearOrder T] [TopologicalSpace T] [TopologicalSpace E]

/-- **The Skorokhod space `D(T, E)`**: cadlag functions on a linearly ordered time set `T` with
values in `E` (p. 46 and §1.14). For `T = [a, b]` and `E = ℝ` this is `D[a, b]`. With a compact
time set carrying an (extended) metric that induces its order topology and a metric space `E`, it
carries the Skorokhod metric (`SkorokhodSpace.instMetricSpace`). -/
def SkorokhodSpace : Type _ := {z : T → E // IsCadlag z}

variable {T E}

namespace SkorokhodSpace

instance : CoeFun (SkorokhodSpace T E) fun _ => T → E := ⟨Subtype.val⟩

theorem isCadlag (z : SkorokhodSpace T E) : IsCadlag (z : T → E) := z.2

/-- A cadlag function as an element of the Skorokhod space. -/
def mk (z : T → E) (hz : IsCadlag z) : SkorokhodSpace T E := ⟨z, hz⟩

@[simp] theorem coe_mk (z : T → E) (hz : IsCadlag z) : ⇑(mk z hz) = z := rfl

@[ext] theorem ext {z w : SkorokhodSpace T E} (h : ∀ t, z t = w t) : z = w :=
  Subtype.ext (funext h)

end SkorokhodSpace

end SpaceDef

section SpaceMetric

variable {T E : Type*} [LinearOrder T] [PseudoEMetricSpace T] [OrderTopology T] [CompactSpace T]
  [MetricSpace E]

namespace SkorokhodSpace

omit [OrderTopology T] in
/-- On a compact time set the Skorokhod distance between cadlag functions is finite. -/
theorem skorokhodEDist_ne_top (z w : SkorokhodSpace T E) :
    skorokhodEDist (z : T → E) w ≠ ⊤ := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1
    ((IsCadlag.isBounded_range z.isCadlag).union (IsCadlag.isBounded_range w.isCadlag))
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
    ((skorokhodEDist_le_iSup_edist _ _).trans (iSup_le fun t => ?_))
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hC (Or.inl ⟨t, rfl⟩) (Or.inr ⟨t, rfl⟩))

/-- The extended metric structure given by the Skorokhod distance. -/
private noncomputable abbrev eMetric : EMetricSpace (SkorokhodSpace T E) where
  edist z w := skorokhodEDist (z : T → E) w
  edist_self z := skorokhodEDist_self _
  edist_comm z w := skorokhodEDist_comm _ _
  edist_triangle z w u := skorokhodEDist_triangle _ _ _
  eq_of_edist_eq_zero {z w} h :=
    Subtype.ext (eq_of_skorokhodEDist_eq_zero z.isCadlag.1 w.isCadlag.1 h)

/-- **The Skorokhod metric on `D(T, E)`** (p. 83; that it is a metric is Problem 1.14.2,
p. 107). The time set `T` is any compact linear order whose topology is the order topology and
comes from an extended metric; `E` is any metric space. The book's case is `T = [0, 1]`,
`E = ℝ`. The distance uses the maximum of the two suprema where the book uses their sum; the
two metrics satisfy `d_max ≤ d_sum ≤ 2 d_max` and so have the same topology, Cauchy sequences
and totally bounded sets. -/
noncomputable instance instMetricSpace : MetricSpace (SkorokhodSpace T E) :=
  @EMetricSpace.toMetricSpace _ eMetric skorokhodEDist_ne_top

theorem edist_eq (z w : SkorokhodSpace T E) : edist z w = skorokhodEDist (z : T → E) w := rfl

theorem dist_eq (z w : SkorokhodSpace T E) :
    dist z w = (skorokhodEDist (z : T → E) w).toReal := rfl

/-- **The Skorokhod distance is at most the uniform distance** (p. 83). -/
theorem dist_le_of_forall_dist_le {z w : SkorokhodSpace T E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, dist (z t) (w t) ≤ C) : dist z w ≤ C := by
  rw [dist_eq]
  refine ENNReal.toReal_le_of_le_ofReal hC ((skorokhodEDist_le_iSup_edist _ _).trans
    (iSup_le fun t => ?_))
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h t)

end SkorokhodSpace

end SpaceMetric

/-! ### Uniform convergence to continuous limits and the coordinate projections -/

section Continuous

variable {T E : Type*} [LinearOrder T] [PseudoEMetricSpace T] [PseudoEMetricSpace E]

/-- **Continuity of a coordinate projection at a continuity point** (Problem 1.14.4 (i), "if"
part, p. 108): if `z` is continuous at `t`, then `w(t)` is close to `z(t)` whenever `w` is
Skorokhod-close to `z`. The time set and the values may be any (extended) metric spaces. -/
theorem exists_pos_forall_skorokhodEDist_lt_edist_apply_lt {z : T → E} {t : T}
    (hz : ContinuousAt z t) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r > 0, ∀ w : T → E, skorokhodEDist z w < r → edist (z t) (w t) < ε := by
  obtain ⟨r, hr, hzr⟩ := EMetric.tendsto_nhds_nhds.1 hz (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨min r (ε / 2), lt_min hr (ENNReal.half_pos hε.ne'), fun w hw => ?_⟩
  obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodEDist_lt hw
  have h1 : edist (φ t) t < r :=
    ((le_iSup (fun s => edist (φ s) s) t).trans_lt hφ1).trans_le (min_le_left _ _)
  calc edist (z t) (w t) ≤ edist (z t) (z (φ t)) + edist (z (φ t)) (w t) := edist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        gcongr
        · rw [edist_comm]; exact hzr h1
        · exact (hφ2 t).trans_le (min_le_right _ _)
    _ = ε := ENNReal.add_halves ε

/-- **Problem 1.14.3** (p. 107): if `z_α → z` for the Skorokhod distance and `z` is uniformly
continuous (for instance continuous on a compact time set), then `z_α → z` uniformly. The time
set may be any linear order with an extended metric. -/
theorem tendstoUniformly_of_tendsto_skorokhodEDist {ι : Type*} {l : Filter ι} {z : ι → T → E}
    {z₀ : T → E} (hz₀ : UniformContinuous z₀)
    (h : Tendsto (fun i => skorokhodEDist (z i) z₀) l (𝓝 0)) : TendstoUniformly z z₀ l := by
  rw [EMetric.tendstoUniformly_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨r, hr, hzr⟩ := EMetric.uniformContinuous_iff.1 hz₀ (ε / 2) hε2
  filter_upwards [h.eventually (gt_mem_nhds (lt_min hr hε2))] with i hi s
  obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodEDist_lt hi
  set t := φ.symm s
  have hs : φ t = s := φ.apply_symm_apply s
  have h1 : edist (φ t) t < r :=
    ((le_iSup (fun s => edist (φ s) s) t).trans_lt hφ1).trans_le (min_le_left _ _)
  rw [← hs]
  calc edist (z₀ (φ t)) (z i (φ t)) ≤ edist (z₀ (φ t)) (z₀ t) + edist (z₀ t) (z i (φ t)) :=
        edist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        gcongr
        · exact hzr h1
        · rw [edist_comm]; exact (hφ2 t).trans_le (min_le_right _ _)
    _ = ε := ENNReal.add_halves ε

/-- Problem 1.14.3 for a continuous limit on a compact time set. -/
theorem tendstoUniformly_of_tendsto_skorokhodEDist_of_continuous [CompactSpace T] {ι : Type*}
    {l : Filter ι} {z : ι → T → E} {z₀ : T → E} (hz₀ : Continuous z₀)
    (h : Tendsto (fun i => skorokhodEDist (z i) z₀) l (𝓝 0)) : TendstoUniformly z z₀ l :=
  tendstoUniformly_of_tendsto_skorokhodEDist (CompactSpace.uniformContinuous_of_continuous hz₀) h

omit [PseudoEMetricSpace T] in
private theorem orderIso_apply_eq_of_isMin (φ : T ≃o T) {t : T} (ht : ∀ u, t ≤ u) : φ t = t :=
  le_antisymm (by
    have := ht (φ.symm t)
    rwa [← φ.le_iff_le, φ.apply_symm_apply] at this) (ht _)

/-- **The coordinate projections at the greatest and least points are `1`-Lipschitz** for the
Skorokhod distance (Problem 1.14.4 (ii), p. 108: `π₀` and `π₁` are continuous everywhere):
every time change fixes these points. -/
theorem edist_apply_le_skorokhodEDist {t : T} (ht : (∀ u, u ≤ t) ∨ ∀ u, t ≤ u)
    (z w : T → E) : edist (z t) (w t) ≤ skorokhodEDist z w :=
  le_iInf fun φ => by
    have h : edist (z (φ t)) (w t) ≤ ⨆ s, edist (z (φ s)) (w s) :=
      le_iSup (fun s => edist (z (φ s)) (w s)) t
    rcases ht with ht | ht
    · rw [orderIso_apply_eq_of_isMax φ ht] at h
      exact h.trans (le_max_right _ _)
    · rw [orderIso_apply_eq_of_isMin φ ht] at h
      exact h.trans (le_max_right _ _)

end Continuous

/-! ### Piecewise-linear time changes of `[a, b]` -/

section PiecewiseLinear

/-- **Piecewise-linear interpolation** of the nodes `(s i, t i)`, `0 ≤ i ≤ k`: on
`[s i, s (i + 1)]` it is the affine map from `s i ↦ t i` to `s (i + 1) ↦ t (i + 1)`; it is
written as `t 0 + ∑_{i < k} slopeᵢ · (clamp_{[s i, s (i+1)]}(x) − s i)`. -/
noncomputable def piecewiseLinear (s t : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  t 0 + ∑ i ∈ Finset.range k, (t (i + 1) - t i) / (s (i + 1) - s i) *
    (max (s i) (min x (s (i + 1))) - s i)

variable {s t : ℕ → ℝ} {k : ℕ}

theorem continuous_piecewiseLinear : Continuous (piecewiseLinear s t k) :=
  continuous_const.add (continuous_finsetSum (Finset.range k) fun _ _ => continuous_const.mul
    ((continuous_const.max (continuous_id.min continuous_const)).sub continuous_const))

private theorem le_of_le_of_succ_lt {u : ℕ → ℝ} (hu : ∀ i < k, u i < u (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ k) : u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hu j (by omega)).le

private theorem lt_of_lt_of_succ_lt {u : ℕ → ℝ} (hu : ∀ i < k, u i < u (i + 1)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ k) : u i < u j :=
  (hu i (by omega)).trans_le (le_of_le_of_succ_lt hu (Nat.succ_le_of_lt hij) hj)

/-- Every point of `[s 0, s k)` lies in some block `[s i, s (i + 1))`. -/
theorem exists_block_of_mem_Ico (hs : ∀ i < k, s i < s (i + 1)) {x : ℝ}
    (hx : x ∈ Ico (s 0) (s k)) : ∃ i < k, s i ≤ x ∧ x < s (i + 1) := by
  induction k with
  | zero => exact absurd (hx.1.trans_lt hx.2) (lt_irrefl _)
  | succ k ih =>
    by_cases h : x < s k
    · obtain ⟨i, hi, h1, h2⟩ := ih (fun i hi => hs i (by omega)) ⟨hx.1, h⟩
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨k, by omega, not_lt.1 h, hx.2⟩

private theorem slope_pos (hs : ∀ i < k, s i < s (i + 1)) (ht : ∀ i < k, t i < t (i + 1))
    {i : ℕ} (hi : i < k) : 0 < (t (i + 1) - t i) / (s (i + 1) - s i) :=
  div_pos (sub_pos.2 (ht i hi)) (sub_pos.2 (hs i hi))

/-- The interpolation passes through the nodes. -/
theorem piecewiseLinear_node (hs : ∀ i < k, s i < s (i + 1)) {j : ℕ} (hj : j ≤ k) :
    piecewiseLinear s t k (s j) = t j := by
  unfold piecewiseLinear
  rw [← Finset.sum_range_add_sum_Ico _ hj]
  have h1 : ∀ m ∈ Finset.range j, (t (m + 1) - t m) / (s (m + 1) - s m) *
      (max (s m) (min (s j) (s (m + 1))) - s m) = t (m + 1) - t m := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hle : s (m + 1) ≤ s j := le_of_le_of_succ_lt hs (by omega) hj
    rw [min_eq_right hle, max_eq_right (hs m (by omega)).le,
      div_mul_cancel₀ _ (sub_pos.2 (hs m (by omega))).ne']
  have h2 : ∀ m ∈ Finset.Ico j k, (t (m + 1) - t m) / (s (m + 1) - s m) *
      (max (s m) (min (s j) (s (m + 1))) - s m) = 0 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hle : s j ≤ s m := le_of_le_of_succ_lt hs hm.1 hm.2.le
    rw [min_eq_left (hle.trans (hs m hm.2).le), max_eq_left hle, sub_self, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero,
    Finset.sum_range_sub]
  ring

/-- On a block the interpolation is affine. -/
theorem piecewiseLinear_of_mem_Icc (hs : ∀ i < k, s i < s (i + 1)) {i : ℕ} (hi : i < k)
    {x : ℝ} (hx : x ∈ Icc (s i) (s (i + 1))) :
    piecewiseLinear s t k x =
      t i + (t (i + 1) - t i) / (s (i + 1) - s i) * (x - s i) := by
  have hnode := piecewiseLinear_node (t := t) hs hi.le
  have : piecewiseLinear s t k x - piecewiseLinear s t k (s i) =
      (t (i + 1) - t i) / (s (i + 1) - s i) * (x - s i) := by
    unfold piecewiseLinear
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · rw [← mul_sub]
      congr 1
      rw [min_eq_left hx.2, max_eq_right hx.1, min_eq_left (hs i hi).le,
        max_eq_left le_rfl]
      ring
    · intro m hm hmi
      rw [Finset.mem_range] at hm
      rw [← mul_sub]
      rcases lt_or_gt_of_ne hmi with hlt | hgt
      · have h1 : s (m + 1) ≤ s i := le_of_le_of_succ_lt hs (by omega) hi.le
        rw [min_eq_right (h1.trans hx.1), min_eq_right h1]
        ring
      · have h1 : s (i + 1) ≤ s m := le_of_le_of_succ_lt hs (by omega) hm.le
        have h2 : s m ≤ s (m + 1) := (hs m hm).le
        rw [min_eq_left (hx.2.trans (h1.trans h2)),
          min_eq_left ((le_of_le_of_succ_lt hs (by omega) hi.le).trans
            ((hs i hi).le.trans (h1.trans h2))),
          max_eq_left (hx.2.trans h1), max_eq_left ((le_of_le_of_succ_lt hs le_rfl hi.le).trans
            ((hs i hi).le.trans h1))]
        ring
    · intro h
      exact absurd (Finset.mem_range.2 hi) h
  linarith

/-- The interpolation of increasing node values is strictly increasing on `[s 0, s k]`. -/
theorem strictMonoOn_piecewiseLinear (hs : ∀ i < k, s i < s (i + 1))
    (ht : ∀ i < k, t i < t (i + 1)) : StrictMonoOn (piecewiseLinear s t k) (Icc (s 0) (s k)) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, hxi, hxi'⟩ := exists_block_of_mem_Ico hs ⟨hx.1, hxy.trans_le hy.2⟩
  unfold piecewiseLinear
  refine add_lt_add_right (Finset.sum_lt_sum (fun m hm => ?_) ⟨i, Finset.mem_range.2 hi, ?_⟩) _
  · rw [Finset.mem_range] at hm
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (max_le_max le_rfl
      (min_le_min_right _ hxy.le)) _) (slope_pos hs ht hm).le
  · refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ _) (slope_pos hs ht hi)
    rw [max_eq_right (le_min hxi (hs i hi).le), min_eq_left hxi'.le]
    exact lt_max_of_lt_right (lt_min hxy hxi')

/-- **The interpolation moves points by at most the largest node displacement**: if
`|t j − s j| ≤ δ` for all nodes, then `|λ(x) − x| ≤ δ` on `[s 0, s k]`. -/
theorem abs_piecewiseLinear_sub_le (hs : ∀ i < k, s i < s (i + 1)) {δ : ℝ}
    (hδ : ∀ j ≤ k, |t j - s j| ≤ δ) {x : ℝ} (hx : x ∈ Icc (s 0) (s k)) :
    |piecewiseLinear s t k x - x| ≤ δ := by
  rcases eq_or_lt_of_le hx.2 with hxk | hxk
  · rw [hxk, piecewiseLinear_node hs le_rfl]
    exact hδ k le_rfl
  obtain ⟨i, hi, hxi, hxi'⟩ := exists_block_of_mem_Ico hs ⟨hx.1, hxk⟩
  rw [piecewiseLinear_of_mem_Icc hs hi ⟨hxi, hxi'.le⟩]
  have hD : 0 < s (i + 1) - s i := sub_pos.2 (hs i hi)
  set θ := (x - s i) / (s (i + 1) - s i) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hxi) hD.le
  have hθ1 : θ ≤ 1 := (div_le_one hD).2 (by linarith)
  have key : t i + (t (i + 1) - t i) / (s (i + 1) - s i) * (x - s i) - x =
      (1 - θ) * (t i - s i) + θ * (t (i + 1) - s (i + 1)) := by
    rw [hθ]
    field_simp
    ring
  rw [key]
  have hA := abs_le.1 (hδ i (by omega))
  have hB := abs_le.1 (hδ (i + 1) (by omega))
  rw [abs_le]
  constructor <;> nlinarith

end PiecewiseLinear

section IccTimeChange

variable {a b : ℝ}

/-- A strictly increasing continuous map fixing `a` and `b` is an increasing bijection of
`[a, b]` (a time change). -/
noncomputable def orderIsoIccOfStrictMonoOn (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : StrictMonoOn f (Icc a b)) (hc : ContinuousOn f (Icc a b)) (ha : f a = a)
    (hb : f b = b) : Icc a b ≃o Icc a b :=
  StrictMono.orderIsoOfSurjective
    (fun x => ⟨f x, by
      have h1 := hf.monotoneOn ⟨le_rfl, hab⟩ x.2 x.2.1
      have h2 := hf.monotoneOn x.2 ⟨hab, le_rfl⟩ x.2.2
      rw [ha] at h1
      rw [hb] at h2
      exact ⟨h1, h2⟩⟩)
    (fun x y h => hf x.2 y.2 h)
    (fun y => by
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hc
        (show (y : ℝ) ∈ Icc (f a) (f b) by rw [ha, hb]; exact y.2)
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩)

@[simp] theorem coe_orderIsoIccOfStrictMonoOn_apply (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : StrictMonoOn f (Icc a b)) (hc : ContinuousOn f (Icc a b)) (ha : f a = a)
    (hb : f b = b) (x : Icc a b) :
    (orderIsoIccOfStrictMonoOn hab f hf hc ha hb x : ℝ) = f x := rfl

/-- The size of a time change of `[a, b]` is at most `δ` if it moves no point by more than
`δ`. -/
theorem timeChangeEDist_le_ofReal {φ : Icc a b ≃o Icc a b} {δ : ℝ}
    (h : ∀ x, |(φ x : ℝ) - x| ≤ δ) : timeChangeEDist φ ≤ ENNReal.ofReal δ :=
  iSup_le fun x => by
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x)

/-- **The piecewise-linear time change** of `[a, b]` with nodes `s i ↦ t i`, `0 ≤ i ≤ k`, where
`a = s 0 < ⋯ < s k = b` and `a = t 0 < ⋯ < t k = b` (the device used in the proof of (1.14.7),
p. 86, and in Problems 1.14.4, 1.14.7 and 1.14.9). -/
noncomputable def piecewiseLinearTimeChange (s t : ℕ → ℝ) (k : ℕ)
    (hs : ∀ i < k, s i < s (i + 1)) (ht : ∀ i < k, t i < t (i + 1)) (hs0 : s 0 = a)
    (hsk : s k = b) (ht0 : t 0 = a) (htk : t k = b) : Icc a b ≃o Icc a b :=
  orderIsoIccOfStrictMonoOn
    (by rw [← hs0, ← hsk]; exact le_of_le_of_succ_lt hs (Nat.zero_le _) le_rfl)
    (piecewiseLinear s t k) (by rw [← hs0, ← hsk]; exact strictMonoOn_piecewiseLinear hs ht)
    continuous_piecewiseLinear.continuousOn
    (by rw [← hs0, piecewiseLinear_node hs (Nat.zero_le _)]; exact ht0.trans hs0.symm)
    (by rw [← hsk, piecewiseLinear_node hs le_rfl]; exact htk.trans hsk.symm)

variable {s t : ℕ → ℝ} {k : ℕ} {hs : ∀ i < k, s i < s (i + 1)} {ht : ∀ i < k, t i < t (i + 1)}
  {hs0 : s 0 = a} {hsk : s k = b} {ht0 : t 0 = a} {htk : t k = b}

@[simp] theorem coe_piecewiseLinearTimeChange_apply (x : Icc a b) :
    (piecewiseLinearTimeChange s t k hs ht hs0 hsk ht0 htk x : ℝ) = piecewiseLinear s t k x :=
  rfl

theorem piecewiseLinearTimeChange_node {j : ℕ} (hj : j ≤ k) (hx : s j ∈ Icc a b) :
    (piecewiseLinearTimeChange s t k hs ht hs0 hsk ht0 htk ⟨s j, hx⟩ : ℝ) = t j :=
  piecewiseLinear_node hs hj

/-- The piecewise-linear time change moves points by at most the largest node displacement. -/
theorem timeChangeEDist_piecewiseLinearTimeChange_le {δ : ℝ}
    (hδ : ∀ j ≤ k, |t j - s j| ≤ δ) :
    timeChangeEDist (piecewiseLinearTimeChange s t k hs ht hs0 hsk ht0 htk) ≤
      ENNReal.ofReal δ :=
  timeChangeEDist_le_ofReal fun x => abs_piecewiseLinear_sub_le hs hδ (by
    rw [hs0, hsk]; exact x.2)

end IccTimeChange

/-! ### Non-vacuity: Skorokhod distance below the uniform distance -/

section Example

/-- Three nodes `0 < c < 1`. -/
private noncomputable def threeNodes (c : ℝ) : ℕ → ℝ := fun i =>
  if i = 0 then 0 else if i = 1 then c else 1

private theorem threeNodes_succ_lt {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∀ i < 2, threeNodes c i < threeNodes c (i + 1) := by
  intro i hi
  interval_cases i <;> simp [threeNodes, hc.1, hc.2]

/-- The jump function `x ↦ 1{c ≤ x}` on `[0, 1]`. -/
noncomputable def unitJump (c : ℝ) : Icc (0 : ℝ) 1 → ℝ :=
  {x : Icc (0 : ℝ) 1 | c ≤ (x : ℝ)}.indicator fun _ => 1

theorem isCadlag_unitJump (c : ℝ) : IsCadlag (unitJump c) :=
  isCadlag_indicator_of_isUpperSet (U := {x : Icc (0 : ℝ) 1 | c ≤ (x : ℝ)})
    (fun _ _ hxy hx => le_trans (show c ≤ _ from hx) (Subtype.coe_le_coe.2 hxy))
    (isClosed_le continuous_const (continuous_subtypeVal (p := fun x : ℝ => x ∈ Icc 0 1))) 1

/-- **Non-vacuity of the Skorokhod metric** (p. 83): for `0 < u, v < 1` the jump functions
`1{u ≤ ·}` and `1{v ≤ ·}` on `[0, 1]` are at Skorokhod distance at most `|u − v|`; the time
change is piecewise linear with `v ↦ u`. Their uniform distance is `1` when `u ≠ v`
(`exists_dist_unitJump_eq_one`). -/
theorem skorokhodEDist_unitJump_le {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    skorokhodEDist (unitJump u) (unitJump v) ≤ ENNReal.ofReal |u - v| := by
  set φ := piecewiseLinearTimeChange (a := 0) (b := 1) (threeNodes v) (threeNodes u) 2
    (threeNodes_succ_lt hv) (threeNodes_succ_lt hu) (by simp [threeNodes])
    (by simp [threeNodes]) (by simp [threeNodes]) (by simp [threeNodes]) with hφ
  have hvI : v ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hv
  have hφv : (φ ⟨v, hvI⟩ : ℝ) = u :=
    piecewiseLinearTimeChange_node (s := threeNodes v) (j := 1) (by norm_num) hvI
  refine (skorokhodEDist_le _ _ φ).trans (max_le ?_ (iSup_le fun x => ?_))
  · refine timeChangeEDist_piecewiseLinearTimeChange_le fun j hj => ?_
    interval_cases j <;> simp [threeNodes, abs_nonneg]
  · have : unitJump u (φ x) = unitJump v x := by
      unfold unitJump
      have hiff : u ≤ (φ x : ℝ) ↔ v ≤ (x : ℝ) := by
        rw [← hφv, Subtype.coe_le_coe, φ.le_iff_le, ← Subtype.coe_le_coe]
      by_cases h : v ≤ (x : ℝ)
      · rw [indicator_of_mem (show φ x ∈ {y : Icc (0 : ℝ) 1 | u ≤ (y : ℝ)} from hiff.2 h),
          indicator_of_mem (show x ∈ {y : Icc (0 : ℝ) 1 | v ≤ (y : ℝ)} from h)]
      · rw [indicator_of_notMem (show φ x ∉ {y : Icc (0 : ℝ) 1 | u ≤ (y : ℝ)} from
          fun h' => h (hiff.1 h')),
          indicator_of_notMem (show x ∉ {y : Icc (0 : ℝ) 1 | v ≤ (y : ℝ)} from h)]
    rw [this, edist_self]
    exact bot_le

/-- The jump functions `1{u ≤ ·}` and `1{v ≤ ·}`, `u ≠ v`, are at uniform distance `1`: some point
is at distance `1`, and no point is farther since the values lie in `{0, 1}`. -/
theorem exists_dist_unitJump_eq_one {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≠ v) :
    ∃ x, dist (unitJump u x) (unitJump v x) = 1 := by
  rcases lt_or_gt_of_ne huv with h | h
  · refine ⟨⟨u, hu⟩, ?_⟩
    simp [unitJump, h.not_ge, Real.dist_eq]
  · refine ⟨⟨v, hv⟩, ?_⟩
    simp [unitJump, h.not_ge, Real.dist_eq]

end Example

/-! ### The discretization bounds (1.14.7) -/

section Discretization

variable {a b : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- A partition witnessing `w'(z, δ) < η`, listed in increasing order. -/
private theorem exists_nodes_of_skorokhodModulus_lt (hab : a < b) {z : Icc a b → E}
    {δ η : ℝ} (hη : skorokhodModulus z δ < ENNReal.ofReal η) :
    ∃ (k : ℕ) (u : ℕ → ℝ), u 0 = a ∧ u k = b ∧ (∀ i < k, u i < u (i + 1)) ∧
      (∀ i < k, u i + δ < u (i + 1)) ∧
      ∀ i < k, ∀ x y : Icc a b, (y : ℝ) = u i → u i ≤ x → (x : ℝ) < u (i + 1) →
        dist (z x) (z y) < η := by
  classical
  obtain ⟨P, hP⟩ := iInf_lt_iff.1 hη
  obtain ⟨⟨hP1, hP2, hP3⟩, hP⟩ := iInf_lt_iff.1 hP
  have hosc : ∀ p ∈ P, ∀ t : Icc a b, p ≤ t → (∀ q ∈ P, p < q → t < q) →
      dist (z t) (z p) < η := by
    intro p hp t h1 h2
    rw [← edist_lt_ofReal]
    have h := le_iSup₂ (f := fun (t : Icc a b) (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q) =>
      edist (z t) (z p)) t ⟨h1, h2⟩
    have h' := le_iSup₂ (f := fun p' (_ : p' ∈ P) =>
      ⨆ t, ⨆ (_ : p' ≤ t ∧ ∀ q ∈ P, p' < q → t < q), edist (z t) (z p')) p hp
    exact (h.trans h').trans_lt hP
  set A : Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩
  set B : Icc a b := ⟨b, right_mem_Icc.2 hab.le⟩
  have hA : A ∈ P := by
    obtain ⟨p, hp, hpA⟩ := hP1 A
    rwa [le_antisymm hpA (Subtype.coe_le_coe.1 p.2.1)] at hp
  have hB : B ∈ P := by
    obtain ⟨p, hp, hpB⟩ := hP2 B
    have hpB' : p = B := Subtype.ext (le_antisymm p.2.2 (Subtype.coe_le_coe.2 hpB))
    rwa [hpB'] at hp
  set K := P.card with hK
  set e := P.orderEmbOfFin hK.symm
  have hK2 : 1 < K := Finset.one_lt_card.2 ⟨A, hA, B, hB, fun h => by
    have := congrArg Subtype.val h
    simp [A, B] at this
    exact hab.ne this⟩
  have hrange : ∀ q ∈ P, ∃ m : Fin K, e m = q := fun q hq => by
    have : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hq
    exact this
  set u : ℕ → ℝ := fun i => if h : i < K then (e ⟨i, h⟩ : ℝ) else b with hu
  have hu_of : ∀ i (h : i < K), u i = e ⟨i, h⟩ := fun i h => by simp [hu, h]
  refine ⟨K - 1, u, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu_of 0 (by omega)]
    obtain ⟨m, hm⟩ := hrange A hA
    have : e ⟨0, by omega⟩ ≤ e m := e.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
    rw [hm] at this
    exact le_antisymm this (e ⟨0, by omega⟩).2.1
  · rw [hu_of (K - 1) (by omega)]
    obtain ⟨m, hm⟩ := hrange B hB
    have : e m ≤ e ⟨K - 1, by omega⟩ := e.monotone (Fin.mk_le_mk.2 (by omega))
    rw [hm] at this
    exact le_antisymm (e ⟨K - 1, by omega⟩).2.2 this
  · intro i hi
    rw [hu_of i (by omega), hu_of (i + 1) (by omega)]
    exact Subtype.coe_lt_coe.2 (e.strictMono (show (⟨i, by omega⟩ : Fin K) < ⟨i + 1, by omega⟩
      from Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
  · intro i hi
    rw [hu_of i (by omega), hu_of (i + 1) (by omega)]
    have hlt := e.strictMono (show (⟨i, by omega⟩ : Fin K) < ⟨i + 1, by omega⟩
      from Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    have := hP3 _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _) hlt
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.2 (Subtype.coe_lt_coe.2 hlt))] at this
    linarith
  · intro i hi x y hy hx1 hx2
    rw [hu_of i (by omega)] at hy hx1
    rw [hu_of (i + 1) (by omega)] at hx2
    have hy' : y = e ⟨i, by omega⟩ := Subtype.ext hy
    subst hy'
    refine hosc _ (Finset.orderEmbOfFin_mem _ _ _) x hx1 fun q hq hpq => ?_
    obtain ⟨m, rfl⟩ := hrange q hq
    have him : i < (m : ℕ) := Fin.mk_lt_mk.1 (e.lt_iff_lt.1 hpq)
    exact lt_of_lt_of_le (Subtype.coe_lt_coe.1 (show (x : ℝ) < (e ⟨i + 1, by omega⟩ : ℝ)
      from hx2)) (e.monotone (Fin.mk_le_mk.2 (by omega)))

/-- The index of the last grid point `g j ≤ x`, `j ≤ l`. -/
noncomputable def gridIndex (g : ℕ → ℝ) (l : ℕ) (x : ℝ) : ℕ :=
  Nat.findGreatest (fun j => g j ≤ x) l

/-- **The discretization** `z_δ = ∑_j z(g (j − 1)) 1_{[g (j − 1), g j)} + z(b) 1_{b}` of
`z : [a, b] → E` along a grid `a = g 0 < ⋯ < g l = b` (p. 86). -/
noncomputable def gridDiscretization {F : Type*} (hab : a ≤ b) (g : ℕ → ℝ) (l : ℕ)
    (z : Icc a b → F) (x : Icc a b) : F :=
  z (projIcc a b hab (g (gridIndex g l x)))

section Grid

variable {g : ℕ → ℝ} {l : ℕ}

theorem gridIndex_le (x : ℝ) : gridIndex g l x ≤ l := Nat.findGreatest_le l

theorem grid_gridIndex_le {x : ℝ} (hx : g 0 ≤ x) : g (gridIndex g l x) ≤ x :=
  Nat.findGreatest_spec (P := fun j => g j ≤ x) (Nat.zero_le l) hx

theorem le_gridIndex {x : ℝ} {j : ℕ} (hj : j ≤ l) (h : g j ≤ x) : j ≤ gridIndex g l x :=
  Nat.le_findGreatest hj h

theorem lt_grid_gridIndex_succ {x : ℝ} (hx0 : g 0 ≤ x) (hx : x < g l) :
    x < g (gridIndex g l x + 1) := by
  by_cases h : gridIndex g l x + 1 ≤ l
  · exact not_le.1 (Nat.findGreatest_is_greatest (P := fun j => g j ≤ x) (Nat.lt_succ_self _) h)
  · have : gridIndex g l x = l := le_antisymm (gridIndex_le x) (by omega)
    have h2 := grid_gridIndex_le (l := l) hx0
    rw [this] at h2
    exact absurd hx (not_lt.2 h2)

/-- The first grid point at or after `p`: it lies in `[p, p + δ]` when the grid has gaps at most
`δ` and `p ∈ [a, b]`. -/
private theorem exists_grid_ge (hg0 : g 0 = a) (hgl : g l = b) {δ : ℝ}
    (hgap : ∀ j < l, g (j + 1) - g j ≤ δ) (hδ : 0 ≤ δ) {p : ℝ} (hp : p ∈ Icc a b) :
    ∃ j ≤ l, p ≤ g j ∧ g j ≤ p + δ ∧ ∀ m < j, g m < p := by
  classical
  have hex : ∃ j, l ≤ j ∨ p ≤ g j := ⟨l, Or.inl le_rfl⟩
  have hjl : Nat.find hex ≤ l := Nat.find_min' hex (Or.inl le_rfl)
  have hmin : ∀ m < Nat.find hex, g m < p := fun m hm => by
    have := Nat.find_min hex hm
    push Not at this
    exact this.2
  have hpj : p ≤ g (Nat.find hex) := by
    rcases Nat.find_spec hex with h | h
    · rw [le_antisymm hjl h, hgl]; exact hp.2
    · exact h
  refine ⟨Nat.find hex, hjl, hpj, ?_, hmin⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, hg0]
    linarith [hp.1]
  · have hm := hmin (Nat.find hex - 1) (by omega)
    have hgp := hgap (Nat.find hex - 1) (by omega)
    rw [Nat.sub_add_cancel hpos] at hgp
    linarith

end Grid

/-- **The first bound in (1.14.7)** (p. 86): for a grid `a = g 0 < ⋯ < g l = b` with gaps at
most `δ` and any `η` with `w'(z, δ) < η`, the Skorokhod distance between `z` and its
discretization `z_δ` is at most `max (δ, 2η)`. The book states `2 w'(z, δ) + δ`; the maximum
in place of the sum corresponds to the maximum in the definition of the metric. No regularity of
`z` is needed. -/
theorem skorokhodEDist_gridDiscretization_le (hab : a < b) {g : ℕ → ℝ} {l : ℕ}
    (hg : ∀ j < l, g j < g (j + 1)) (hg0 : g 0 = a) (hgl : g l = b) {δ : ℝ}
    (hgap : ∀ j < l, g (j + 1) - g j ≤ δ) (z : Icc a b → E) {η : ℝ}
    (hη : skorokhodModulus z δ < ENNReal.ofReal η) :
    skorokhodEDist z (gridDiscretization hab.le g l z) ≤ ENNReal.ofReal (max δ (2 * η)) := by
  obtain ⟨k, u, hu0, huk, hu, huδ, hosc⟩ := exists_nodes_of_skorokhodModulus_lt hab hη
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 (bot_le.trans_lt hη)
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, hg0] at hgl; exact absurd hgl hab.ne
    · exact h
  have hδ : 0 ≤ δ := by linarith [hg 0 hl, hgap 0 hl]
  have gmono : ∀ i j, i ≤ j → j ≤ l → g i ≤ g j := fun i j => le_of_le_of_succ_lt hg
  have gmem : ∀ j ≤ l, g j ∈ Icc a b := fun j hj =>
    ⟨hg0 ▸ gmono 0 j (Nat.zero_le _) hj, hgl ▸ gmono j l hj le_rfl⟩
  have umem : ∀ i ≤ k, u i ∈ Icc a b := fun i hi =>
    ⟨hu0 ▸ le_of_le_of_succ_lt hu (Nat.zero_le _) hi, huk ▸ le_of_le_of_succ_lt hu hi le_rfl⟩
  have hex : ∀ i, ∃ j, i ≤ k → j ≤ l ∧ u i ≤ g j ∧ g j ≤ u i + δ ∧ ∀ m < j, g m < u i := by
    intro i
    by_cases hi : i ≤ k
    · obtain ⟨j, h1, h2, h3, h4⟩ := exists_grid_ge hg0 hgl hgap hδ (umem i hi)
      exact ⟨j, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose σ hσ using hex
  set S : ℕ → ℝ := fun i => g (σ i) with hSdef
  have hS0 : S 0 = a := by
    have h := (hσ 0 (Nat.zero_le _))
    have : σ 0 = 0 := by
      by_contra hne
      have := h.2.2.2 0 (Nat.pos_of_ne_zero hne)
      rw [hg0, hu0] at this
      exact lt_irrefl _ this
    simp [hSdef, this, hg0]
  have hSk : S k = b := le_antisymm (gmem _ (hσ k le_rfl).1).2 (huk ▸ (hσ k le_rfl).2.1)
  have hS : ∀ i < k, S i < S (i + 1) := fun i hi =>
    ((hσ i hi.le).2.2.1.trans_lt (huδ i hi)).trans_le (hσ (i + 1) hi).2.1
  set φ := piecewiseLinearTimeChange S u k hS hu hS0 hSk hu0 huk with hφ
  refine (skorokhodEDist_le _ _ φ).trans (max_le ?_ (iSup_le fun x => ?_))
  · refine (timeChangeEDist_piecewiseLinearTimeChange_le fun j hj => ?_).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h := hσ j hj
    rw [abs_le]
    constructor <;> simp only [hSdef] <;> linarith [h.2.1, h.2.2.1]
  refine (edist_le_ofReal (by positivity)).2 ((?_ : _ ≤ 2 * η).trans (le_max_right _ _))
  rcases eq_or_lt_of_le x.2.2 with hxb | hxb
  · -- the right endpoint is fixed and the discretization is exact there
    have htop : ∀ y : Icc a b, y ≤ x := fun y => Subtype.coe_le_coe.1 (by rw [hxb]; exact y.2.2)
    have hgi : gridIndex g l x = l := Nat.findGreatest_eq (P := fun j => g j ≤ (x : ℝ))
      (by rw [hgl, hxb])
    have hdisc : gridDiscretization hab.le g l z x = z x := by
      unfold gridDiscretization
      rw [hgi, hgl, projIcc_right]
      congr 1
      exact Subtype.ext hxb.symm
    rw [orderIso_apply_eq_of_isMax φ htop, hdisc, dist_self]
    positivity
  · obtain ⟨i, hi, hxi, hxi'⟩ := exists_block_of_mem_Ico hS (x := x)
      ⟨hS0 ▸ x.2.1, hSk ▸ hxb⟩
    have hSmem : ∀ j ≤ k, S j ∈ Icc (S 0) (S k) := fun j hj =>
      ⟨le_of_le_of_succ_lt hS (Nat.zero_le _) hj, le_of_le_of_succ_lt hS hj le_rfl⟩
    have hxmem : (x : ℝ) ∈ Icc (S 0) (S k) := ⟨hS0 ▸ x.2.1, hSk ▸ x.2.2⟩
    have hφx : (φ x : ℝ) = piecewiseLinear S u k x := rfl
    have hlo : u i ≤ (φ x : ℝ) := by
      rw [hφx, ← piecewiseLinear_node (t := u) hS hi.le]
      exact (strictMonoOn_piecewiseLinear hS hu).monotoneOn (hSmem i hi.le) hxmem hxi
    have hhi : (φ x : ℝ) < u (i + 1) := by
      rw [hφx, ← piecewiseLinear_node (t := u) hS hi]
      exact strictMonoOn_piecewiseLinear hS hu hxmem (hSmem (i + 1) hi) hxi'
    set y : Icc a b := ⟨u i, umem i hi.le⟩
    have h1 : dist (z (φ x)) (z y) < η := hosc i hi _ y rfl hlo hhi
    set j := gridIndex g l x with hjdef
    have hjl : j ≤ l := gridIndex_le _
    have hgj : g j ≤ x := grid_gridIndex_le (hg0 ▸ x.2.1)
    have hσj : σ i ≤ j := le_gridIndex (hσ i hi.le).1 hxi
    have hgj1 : u i ≤ g j := (hσ i hi.le).2.1.trans (gmono _ _ hσj hjl)
    have hgj2 : g j < u (i + 1) := by
      have hjσ : j < σ (i + 1) := by
        by_contra hcon
        push Not at hcon
        have := gmono _ _ hcon hjl
        exact absurd (hgj.trans_lt hxi') (not_lt.2 this)
      exact (hσ (i + 1) hi).2.2.2 j hjσ
    have hdisc : gridDiscretization hab.le g l z x = z ⟨g j, gmem j hjl⟩ := by
      unfold gridDiscretization
      rw [← hjdef, projIcc_of_mem]
    have h2 : dist (z ⟨g j, gmem j hjl⟩) (z y) < η := hosc i hi _ y rfl hgj1 hgj2
    rw [hdisc]
    calc dist (z (φ x)) (z ⟨g j, gmem j hjl⟩) ≤ dist (z (φ x)) (z y) +
          dist (z ⟨g j, gmem j hjl⟩) (z y) := dist_triangle_right _ _ _
      _ ≤ 2 * η := by linarith

/-- **The first bound in (1.14.7)** with the modulus itself (p. 86):
`d(z, z_δ) ≤ max (δ, 2 w'(z, δ))` for a grid with gaps at most `δ` (the book: `2 w'(z, δ) + δ`,
with the sum where this file's metric has a maximum). -/
theorem skorokhodEDist_gridDiscretization_le_skorokhodModulus (hab : a < b) {g : ℕ → ℝ}
    {l : ℕ} (hg : ∀ j < l, g j < g (j + 1)) (hg0 : g 0 = a) (hgl : g l = b) {δ : ℝ}
    (hgap : ∀ j < l, g (j + 1) - g j ≤ δ) (z : Icc a b → E) :
    skorokhodEDist z (gridDiscretization hab.le g l z) ≤
      max (ENNReal.ofReal δ) (2 * skorokhodModulus z δ) := by
  rcases eq_or_ne (skorokhodModulus z δ) ⊤ with htop | hne
  · rw [htop, ENNReal.mul_top two_ne_zero, max_top_right]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set w := (skorokhodModulus z δ).toReal
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hw : skorokhodModulus z δ < ENNReal.ofReal (w + ε / 2) := by
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by have : (0 : ℝ) < ε := hε; linarith,
      by have : (0 : ℝ) < ε := hε; linarith⟩
  refine (skorokhodEDist_gridDiscretization_le hab hg hg0 hgl hgap z hw).trans ?_
  rw [ENNReal.ofReal_max]
  refine max_le ((le_max_left _ _).trans le_self_add) ?_
  have h2 : ENNReal.ofReal (2 * (w + ε / 2)) = 2 * ENNReal.ofReal w + (ε : ℝ≥0∞) := by
    rw [show 2 * (w + ε / 2) = 2 * w + ε by ring, ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_coe_nnreal]
  rw [h2, ENNReal.ofReal_toReal hne]
  exact add_le_add_left (le_max_right _ _) _

/-- **The second bound in (1.14.7)** (p. 86): if `w'(z, δ) < η` and the grid has gaps at most `δ`,
then every value of `z` is within `M + 2η` of a centre `c` whenever the grid values
`z(g j)`, `1 ≤ j ≤ l`, are within `M` of `c`. For a normed space and `c = 0` this is
`‖z‖ ≤ max_{j ≥ 1} ‖z(s_j)‖ + 2 w'(z, δ)`. -/
theorem dist_le_of_skorokhodModulus_lt (hab : a < b) {g : ℕ → ℝ} {l : ℕ}
    (hg : ∀ j < l, g j < g (j + 1)) (hg0 : g 0 = a) (hgl : g l = b) {δ : ℝ}
    (hgap : ∀ j < l, g (j + 1) - g j ≤ δ) (z : Icc a b → E) {η : ℝ}
    (hη : skorokhodModulus z δ < ENNReal.ofReal η) (c : E) {M : ℝ}
    (hM : ∀ j, 1 ≤ j → j ≤ l → dist (z (projIcc a b hab.le (g j))) c ≤ M) (x : Icc a b) :
    dist (z x) c ≤ M + 2 * η := by
  obtain ⟨k, u, hu0, huk, hu, huδ, hosc⟩ := exists_nodes_of_skorokhodModulus_lt hab hη
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 (bot_le.trans_lt hη)
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, hg0] at hgl; exact absurd hgl hab.ne
    · exact h
  have hδ : 0 ≤ δ := by linarith [hg 0 hl, hgap 0 hl]
  have gmono : ∀ i j, i ≤ j → j ≤ l → g i ≤ g j := fun i j => le_of_le_of_succ_lt hg
  have gmem : ∀ j ≤ l, g j ∈ Icc a b := fun j hj =>
    ⟨hg0 ▸ gmono 0 j (Nat.zero_le _) hj, hgl ▸ gmono j l hj le_rfl⟩
  have umem : ∀ i ≤ k, u i ∈ Icc a b := fun i hi =>
    ⟨hu0 ▸ le_of_le_of_succ_lt hu (Nat.zero_le _) hi, huk ▸ le_of_le_of_succ_lt hu hi le_rfl⟩
  rcases eq_or_lt_of_le x.2.2 with hxb | hxb
  · have hx : x = projIcc a b hab.le (g l) := by
      rw [hgl, projIcc_right]; exact Subtype.ext hxb
    rw [hx]
    linarith [hM l hl le_rfl]
  obtain ⟨i, hi, hxi, hxi'⟩ := exists_block_of_mem_Ico hu (x := x) ⟨hu0 ▸ x.2.1, huk ▸ hxb⟩
  obtain ⟨j₀, hj₀l, hj₀1, hj₀2, -⟩ := exists_grid_ge hg0 hgl hgap hδ (umem i hi.le)
  obtain ⟨j, hj1, hjl, hgj1, hgj2⟩ : ∃ j, 1 ≤ j ∧ j ≤ l ∧ u i ≤ g j ∧ g j ≤ u i + δ := by
    rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
    · rw [h0, hg0] at hj₀1
      have hui : u i = a := le_antisymm hj₀1 (umem i hi.le).1
      refine ⟨1, le_rfl, hl, ?_, ?_⟩
      · rw [hui, ← hg0]; exact (hg 0 hl).le
      · have := hgap 0 hl
        rw [hui, ← hg0]
        linarith
    · exact ⟨j₀, hpos, hj₀l, hj₀1, hj₀2⟩
  set y : Icc a b := ⟨u i, umem i hi.le⟩
  have h1 : dist (z x) (z y) < η := hosc i hi x y rfl hxi hxi'
  have h2 : dist (z ⟨g j, gmem j hjl⟩) (z y) < η :=
    hosc i hi _ y rfl hgj1 (hgj2.trans_lt (huδ i hi))
  have h3 : dist (z ⟨g j, gmem j hjl⟩) c ≤ M := by
    have := hM j hj1 hjl
    rwa [projIcc_of_mem] at this
  calc dist (z x) c ≤ dist (z x) (z y) + dist (z ⟨g j, gmem j hjl⟩) (z y) +
        dist (z ⟨g j, gmem j hjl⟩) c := by
        have := dist_triangle (z x) (z y) c
        have := dist_triangle_left (z y) c (z ⟨g j, gmem j hjl⟩)
        linarith
    _ ≤ M + 2 * η := by linarith

end Discretization

/-! ### Step functions on a grid and separability -/

section Step

variable {a b : ℝ}

/-- The step function `x ↦ c j` on the block `[g j, g (j + 1))` of a grid, and `c l` at the right
endpoint. The discretization `z_δ` is the step function with `c j = z(g j)`. -/
noncomputable def gridStep {F : Type*} (g : ℕ → ℝ) (l : ℕ) (c : ℕ → F) (x : Icc a b) : F :=
  c (gridIndex g l x)

theorem gridIndex_mono {g : ℕ → ℝ} {l : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    gridIndex g l x ≤ gridIndex g l y :=
  Nat.findGreatest_mono_left (fun _ h => h.trans hxy) l

/-- **Step functions on a grid are cadlag.** -/
theorem isCadlag_gridStep {F : Type*} [TopologicalSpace F] {g : ℕ → ℝ} {l : ℕ}
    (hg : ∀ j < l, g j < g (j + 1)) (hg0 : g 0 = a) (hgl : g l = b) (c : ℕ → F) :
    IsCadlag (gridStep (a := a) (b := b) g l c) := by
  have gmono : ∀ i j, i ≤ j → j ≤ l → g i ≤ g j := fun i j => le_of_le_of_succ_lt hg
  have gmem : ∀ j ≤ l, g j ∈ Icc a b := fun j hj =>
    ⟨hg0 ▸ gmono 0 j (Nat.zero_le _) hj, hgl ▸ gmono j l hj le_rfl⟩
  constructor
  · intro x
    rcases eq_or_lt_of_le x.2.2 with hxb | hxb
    · have : Ioi x = ∅ := by
        ext y
        simp only [mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
        exact Subtype.coe_le_coe.1 (by rw [hxb]; exact y.2.2)
      rw [ContinuousWithinAt, this, nhdsWithin_empty]
      exact tendsto_bot
    · have hx0 : g 0 ≤ x := hg0 ▸ x.2.1
      have hlt := lt_grid_gridIndex_succ hx0 (show (x : ℝ) < g l by rw [hgl]; exact hxb)
      refine tendsto_const_nhds.congr' ?_
      have hU : {y : Icc a b | (y : ℝ) < g (gridIndex g l x + 1)} ∈ 𝓝 x :=
        (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds hlt
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with y hy hyU
      unfold gridStep
      congr 1
      have hy' : x ≤ y := le_of_lt hy
      refine le_antisymm (gridIndex_mono (Subtype.coe_le_coe.2 hy')) ?_
      by_contra hcon
      push Not at hcon
      have h1 := grid_gridIndex_le (l := l) (hx0.trans (Subtype.coe_le_coe.2 hy'))
      have h2 := gmono _ _ hcon (gridIndex_le (l := l) (g := g) (y : ℝ))
      exact absurd (h2.trans h1) (not_le.2 hyU)
  · intro x
    have hx0 : g 0 ≤ x := hg0 ▸ x.2.1
    set j := gridIndex g l x with hj
    have hjl : j ≤ l := gridIndex_le _
    have hgj : g j ≤ x := grid_gridIndex_le hx0
    rcases eq_or_lt_of_le hgj with hgjx | hgjx
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · -- `x = a`: nothing to the left
        have hxa : (x : ℝ) = a := by rw [← hgjx, h0, hg0]
        have : Iio x = ∅ := by
          ext y
          simp only [mem_Iio, mem_empty_iff_false, iff_false, not_lt]
          exact Subtype.coe_le_coe.1 (by rw [hxa]; exact y.2.1)
        refine ⟨c 0, ?_⟩
        rw [this, nhdsWithin_empty]
        exact tendsto_bot
      · -- `x = g j` with `j ≥ 1`: constant on `[g (j - 1), x)`
        refine ⟨c (j - 1), tendsto_const_nhds.congr' ?_⟩
        have hlt : (⟨g (j - 1), gmem _ (by omega)⟩ : Icc a b) < x := by
          rw [← Subtype.coe_lt_coe, Subtype.coe_mk, ← hgjx]
          have := hg (j - 1) (by omega)
          rwa [Nat.sub_add_cancel hpos] at this
        filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
        unfold gridStep
        congr 1
        refine le_antisymm (le_gridIndex (by omega) (Subtype.coe_le_coe.2 hy.1.le)) ?_
        by_contra hcon
        push Not at hcon
        have h1 := grid_gridIndex_le (l := l) (g := g) (show g 0 ≤ (y : ℝ) from hg0 ▸ y.2.1)
        have h2 := gmono j _ (by omega) (gridIndex_le (l := l) (g := g) (y : ℝ))
        have h3 : (y : ℝ) < g j := hgjx ▸ Subtype.coe_lt_coe.2 hy.2
        exact absurd (h2.trans h1) (not_le.2 h3)
    · -- `g j < x`: constant on `(g j, x)`
      refine ⟨c j, tendsto_const_nhds.congr' ?_⟩
      have hlt : (⟨g j, gmem _ hjl⟩ : Icc a b) < x := by
        rw [← Subtype.coe_lt_coe]; exact hgjx
      filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
      unfold gridStep
      congr 1
      exact le_antisymm (le_gridIndex hjl (Subtype.coe_le_coe.2 hy.1.le))
        (hj ▸ gridIndex_mono (Subtype.coe_le_coe.2 hy.2.le))

/-- **Approximation by a step function on a grid**: if `w'(z, δ) < η`, the grid has gaps at most
`δ`, and the values `c j` are within `θ` of `z(g j)`, then the step function with values `c j` is
within `max (δ, 2η) + θ` of `z` in the Skorokhod distance (from (1.14.7), p. 86). -/
theorem skorokhodEDist_gridStep_le {E : Type*} [PseudoMetricSpace E] (hab : a < b)
    {g : ℕ → ℝ} {l : ℕ} (hg : ∀ j < l, g j < g (j + 1)) (hg0 : g 0 = a) (hgl : g l = b)
    {δ : ℝ} (hgap : ∀ j < l, g (j + 1) - g j ≤ δ) (z : Icc a b → E) {η : ℝ}
    (hη : skorokhodModulus z δ < ENNReal.ofReal η) {c : ℕ → E} {θ : ℝ} (hθ : 0 ≤ θ)
    (hc : ∀ j ≤ l, dist (z (projIcc a b hab.le (g j))) (c j) ≤ θ) :
    skorokhodEDist z (gridStep (a := a) (b := b) g l c) ≤
      ENNReal.ofReal (max δ (2 * η) + θ) := by
  have hη0 : 0 < η := ENNReal.ofReal_pos.1 (bot_le.trans_lt hη)
  have h1 := skorokhodEDist_gridDiscretization_le hab hg hg0 hgl hgap z hη
  have h2 : skorokhodEDist (gridDiscretization hab.le g l z) (gridStep (a := a) (b := b) g l c) ≤
      ENNReal.ofReal θ := by
    refine (skorokhodEDist_le_iSup_edist _ _).trans (iSup_le fun x => ?_)
    rw [edist_le_ofReal hθ]
    exact hc _ (gridIndex_le _)
  refine (skorokhodEDist_triangle _ _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← ENNReal.ofReal_add (le_max_of_le_right (by positivity)) hθ]

/-- The uniform grid `a + (b − a) j / n`. -/
noncomputable def uniformGrid (a b : ℝ) (n : ℕ) (j : ℕ) : ℝ := a + (b - a) * j / n

theorem uniformGrid_lt (hab : a < b) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    uniformGrid a b n j < uniformGrid a b n (j + 1) := by
  unfold uniformGrid
  have : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rw [add_lt_add_iff_left, div_lt_div_iff_of_pos_right this]
  nlinarith

theorem uniformGrid_zero (a b : ℝ) (n : ℕ) : uniformGrid a b n 0 = a := by
  simp [uniformGrid]

theorem uniformGrid_self (a b : ℝ) {n : ℕ} (hn : 0 < n) : uniformGrid a b n n = b := by
  unfold uniformGrid
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem uniformGrid_gap (a b : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    uniformGrid a b n (j + 1) - uniformGrid a b n j = (b - a) / n := by
  unfold uniformGrid
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  push_cast
  ring

end Step

section Separable

variable {a b : ℝ} {E : Type*} [MetricSpace E]

/-- **Problem 1.14.6** (p. 108): `D[a, b]` is separable for the Skorokhod metric, for values in
any separable metric space (the book: real values). A countable dense set is formed by the step
functions on the uniform grids with values in a countable dense subset of `E`. -/
theorem separableSpace_skorokhodSpace_Icc [TopologicalSpace.SeparableSpace E] (hab : a < b) :
    TopologicalSpace.SeparableSpace (SkorokhodSpace (Icc a b) E) := by
  classical
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · have : IsEmpty (SkorokhodSpace (Icc a b) E) :=
      ⟨fun z => hE.false (z ⟨a, left_mem_Icc.2 hab.le⟩)⟩
    infer_instance
  obtain ⟨C, hCc, hCd⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable C := hCc.to_subtype
  set ext : (n : ℕ) → (Fin (n + 2) → C) → ℕ → E := fun n c j =>
    if h : j < n + 2 then (c ⟨j, h⟩ : E) else e₀ with hext
  set step : (n : ℕ) → (Fin (n + 2) → C) → SkorokhodSpace (Icc a b) E := fun n c =>
    SkorokhodSpace.mk (gridStep (uniformGrid a b (n + 1)) (n + 1) (ext n c))
      (isCadlag_gridStep (fun j _ => uniformGrid_lt hab (Nat.succ_pos n) j)
        (uniformGrid_zero a b _) (uniformGrid_self a b (Nat.succ_pos n)) _) with hstep
  refine ⟨⟨⋃ n, Set.range (step n), Set.countable_iUnion fun n => Set.countable_range _, ?_⟩⟩
  refine Metric.dense_iff.2 fun z r hr => ?_
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  obtain ⟨δ, hδ, hzδ⟩ := IsCadlag.exists_skorokhodModulus_le z.isCadlag (ε := r / 8) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min δ (r / 4))
  have hm : 0 < min δ (r / 4) := lt_min hδ (by positivity)
  set N := n + 1
  have hN : (0 : ℝ) < N := by positivity
  have hgap_le : (b - a) / N ≤ min δ (r / 4) := by
    rw [div_le_iff₀ hN]
    rw [div_lt_iff₀ hm] at hn
    have : (n : ℝ) ≤ N := by simp [N]
    nlinarith [hm]
  set h := (b - a) / N
  have hw : skorokhodModulus (z : Icc a b → E) h < ENNReal.ofReal (r / 4) :=
    ((skorokhodModulus_mono _ (hgap_le.trans (min_le_left _ _))).trans hzδ).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by positivity⟩)
  have hd1 := skorokhodEDist_gridDiscretization_le hab (g := uniformGrid a b N) (l := N)
    (fun j _ => uniformGrid_lt hab (Nat.succ_pos n) j) (uniformGrid_zero a b _)
    (uniformGrid_self a b (Nat.succ_pos n)) (fun j _ => (uniformGrid_gap a b (Nat.succ_pos n) j).le)
    z hw
  have hval : ∀ j : Fin (n + 2), ∃ y ∈ C,
      dist (z (projIcc a b hab.le (uniformGrid a b N j))) y < r / 4 :=
    fun j => hCd.exists_dist_lt _ (by positivity)
  choose c hcC hc using hval
  refine ⟨step n fun j => ⟨c j, hcC j⟩, ?_,
    Set.mem_iUnion.2 ⟨n, Set.mem_range.2 ⟨fun j => ⟨c j, hcC j⟩, rfl⟩⟩⟩
  rw [Metric.mem_ball, dist_comm, SkorokhodSpace.dist_eq]
  have hd2 : skorokhodEDist (gridDiscretization hab.le (uniformGrid a b N) N (z : Icc a b → E))
      (step n fun j => ⟨c j, hcC j⟩) ≤ ENNReal.ofReal (r / 4) := by
    refine (skorokhodEDist_le_iSup_edist _ _).trans (iSup_le fun x => ?_)
    have hjN : gridIndex (uniformGrid a b N) N x < n + 2 := by
      have := gridIndex_le (g := uniformGrid a b N) (l := N) (x : ℝ); omega
    change edist (z (projIcc a b hab.le (uniformGrid a b N (gridIndex (uniformGrid a b N) N x))))
      (ext n (fun j => ⟨c j, hcC j⟩) (gridIndex (uniformGrid a b N) N x)) ≤ _
    rw [hext]
    simp only [hjN, ↓reduceDIte]
    exact (edist_lt_ofReal.2 (hc ⟨_, hjN⟩)).le
  have hmax : max ((b - a) / (N : ℝ)) (2 * (r / 4)) ≤ 2 * (r / 4) :=
    max_le (by linarith [hgap_le, min_le_right δ (r / 4)]) le_rfl
  have htot := (skorokhodEDist_triangle _ _ _).trans (add_le_add (hd1.trans
    (ENNReal.ofReal_le_ofReal hmax)) hd2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at htot
  have hlt : ENNReal.ofReal (2 * (r / 4) + r / 4) < ENNReal.ofReal r :=
    ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, hr⟩
  exact ENNReal.toReal_lt_of_lt_ofReal (htot.trans_lt hlt)

end Separable

/-! ### Upper semicontinuity of the modulus `w'` -/

section ModulusUSC

variable {T E : Type*} [LinearOrder T] [PseudoMetricSpace T] [PseudoMetricSpace E]

/-- Pairs of points of a finite set exceed a strict lower bound on their distances by a uniform
margin. -/
private theorem exists_pos_forall_add_lt_dist (P : Finset T) {δ : ℝ}
    (h : ∀ p ∈ P, ∀ q ∈ P, p < q → δ < dist p q) :
    ∃ γ > 0, ∀ p ∈ P, ∀ q ∈ P, p < q → δ + γ < dist p q := by
  classical
  set D := ((P ×ˢ P).filter fun pq => pq.1 < pq.2).image fun pq => dist pq.1 pq.2 - δ with hD
  have hmem : ∀ p ∈ P, ∀ q ∈ P, p < q → dist p q - δ ∈ D := fun p hp q hq hpq =>
    Finset.mem_image.2 ⟨(p, q), by simp [hp, hq, hpq], rfl⟩
  rcases D.eq_empty_or_nonempty with hDe | hDn
  · refine ⟨1, one_pos, fun p hp q hq hpq => ?_⟩
    have := hmem p hp q hq hpq
    rw [hDe] at this
    simp at this
  · have hpos : 0 < D.min' hDn := by
      obtain ⟨⟨p, q⟩, hpq, he⟩ := Finset.mem_image.1 (D.min'_mem hDn)
      simp only [Finset.mem_filter, Finset.mem_product] at hpq
      rw [← he]
      linarith [h p hpq.1.1 q hpq.1.2 hpq.2]
    refine ⟨D.min' hDn / 2, half_pos hpos, fun p hp q hq hpq => ?_⟩
    have := D.min'_le _ (hmem p hp q hq hpq)
    linarith

/-- **Upper semicontinuity of `w'(·, δ)`** (Problem 1.14.11 (ii), p. 109): if `w'(z, δ) < η`, then
`w'(w, δ) < η` for every `w` Skorokhod-close to `z`. The time set is any linearly ordered
pseudometric space; the values lie in any pseudometric space. -/
theorem exists_pos_forall_skorokhodEDist_lt_skorokhodModulus_lt {z : T → E} {δ : ℝ}
    {η : ℝ≥0∞} (h : skorokhodModulus z δ < η) :
    ∃ r > 0, ∀ w : T → E, skorokhodEDist w z < r → skorokhodModulus w δ < η := by
  classical
  obtain ⟨P, hP⟩ := iInf_lt_iff.1 h
  obtain ⟨⟨hP1, hP2, hP3⟩, hP⟩ := iInf_lt_iff.1 hP
  set S := ⨆ p ∈ P, ⨆ (t : T) (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q), edist (z t) (z p) with hS
  obtain ⟨ε, hε, hSε⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hP
  obtain ⟨γ, hγ, hγP⟩ := exists_pos_forall_add_lt_dist P hP3
  set r : ℝ≥0∞ := min ((ε : ℝ≥0∞) / 2) (ENNReal.ofReal (γ / 2)) with hr
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
  refine ⟨r, lt_min hε2 (ENNReal.ofReal_pos.2 (half_pos hγ)), fun w hw => ?_⟩
  obtain ⟨φ, hφ1, hφ2⟩ := exists_of_skorokhodEDist_lt hw
  have hφd : ∀ t, dist (φ t) t < γ / 2 := fun t => edist_lt_ofReal.1
    (((le_iSup (fun s => edist (φ s) s) t).trans_lt hφ1).trans_le (min_le_right _ _))
  have hfit : ∀ t, edist (w (φ t)) (z t) ≤ (ε : ℝ≥0∞) / 2 := fun t =>
    ((hφ2 t).trans_le (min_le_left _ _)).le
  have hosc : ∀ p ∈ P, ∀ t : T, p ≤ t → (∀ q ∈ P, p < q → t < q) →
      edist (z t) (z p) ≤ S := fun p hp t h1 h2 => by
    have h := le_iSup₂ (f := fun (t : T) (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q) =>
      edist (z t) (z p)) t ⟨h1, h2⟩
    have h' := le_iSup₂ (f := fun p' (_ : p' ∈ P) =>
      ⨆ t, ⨆ (_ : p' ≤ t ∧ ∀ q ∈ P, p' < q → t < q), edist (z t) (z p')) p hp
    exact h.trans h'
  refine lt_of_le_of_lt (iInf₂_le (P.image φ) ⟨?_, ?_, ?_⟩) (lt_of_le_of_lt ?_ hSε)
  · refine iSup₂_le fun p' hp' => iSup₂_le fun t ht => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    set s := φ.symm t
    have hts : φ s = t := φ.apply_symm_apply t
    have hs1 : p ≤ s := φ.le_symm_apply.2 ht.1
    have hs2 : ∀ q ∈ P, p < q → s < q := fun q hq hpq =>
      φ.symm_apply_lt.2 (ht.2 (φ q) (Finset.mem_image_of_mem _ hq) (φ.lt_iff_lt.2 hpq))
    calc edist (w t) (w (φ p)) ≤ edist (w (φ s)) (z s) + edist (z s) (z p) +
          edist (z p) (w (φ p)) := by rw [← hts]; exact edist_triangle4 _ _ _ _
      _ ≤ (ε : ℝ≥0∞) / 2 + S + (ε : ℝ≥0∞) / 2 := by
          gcongr
          · exact hfit s
          · exact hosc p hp s hs1 hs2
          · rw [edist_comm]; exact hfit p
      _ = S + ε := by
          rw [add_comm ((ε : ℝ≥0∞) / 2) S, add_assoc, ENNReal.add_halves]
  · intro t
    obtain ⟨p, hp, hpt⟩ := hP1 (φ.symm t)
    exact ⟨φ p, Finset.mem_image_of_mem _ hp, φ.le_symm_apply.1 hpt⟩
  · intro t
    obtain ⟨p, hp, hpt⟩ := hP2 (φ.symm t)
    exact ⟨φ p, Finset.mem_image_of_mem _ hp, φ.symm_apply_le.1 hpt⟩
  · intro p' hp' q' hq' hpq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    have hpq' : p < q := φ.lt_iff_lt.1 hpq
    have h1 := hγP p hp q hq hpq'
    have h2 := dist_triangle4 p (φ p) (φ q) q
    have h3 := hφd p
    have h4 := hφd q
    rw [dist_comm p (φ p)] at h2
    linarith

end ModulusUSC

end EmpiricalProcess
