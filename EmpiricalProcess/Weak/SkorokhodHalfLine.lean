/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMetric
import EmpiricalProcess.Weak.SkorokhodCompactness
import EmpiricalProcess.Weak.WeakConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The Skorokhod space `D[0, ∞)`

van der Vaart and Wellner (2023), §1.14.2 (pp. 92–94): the Skorokhod space `D[0, ∞)` of cadlag
functions on `[0, ∞)`, the metric `d∞` built from the Skorokhod metrics on the spaces `D[0, u]`,
**Lemma 1.14.12** (convergence through restrictions, (i) ⇔ (ii)) and **Theorem 1.14.13** (weak
convergence through restrictions).

## Main declarations

* `SkorokhodHalfLine E`: the space `D[0, ∞)` of cadlag functions `ℝ≥0 → E`;
  `SkorokhodHalfLine.restrict T`: the restriction map `z ↦ z|[0, T]` into `D[0, T]`, the library's
  `SkorokhodSpace (Icc 0 T) E`; `restrictIcc`: restriction of an arbitrary function.
* `skorokhodHalfLineEDist`: the metric of p. 93,
  `d∞(z, w) = ∫_0^∞ e^{-u} (d_u(z|[0, u], w|[0, u]) ∧ 1) du`;
  `SkorokhodHalfLine.instMetricSpace`: it is a metric on `D[0, ∞)` with values in `[0, 1]`.
* `measurable_skorokhodEDist_restrictIcc`, `continuousAt_skorokhodEDist_restrictIcc`: the
  integrand is Borel measurable, because `u ↦ d_u(z|[0, u], w|[0, u])` is continuous at every
  `u > 0` where both paths are continuous (`IsCadlag.countable_setOf_not_continuousAt`: a cadlag
  path has countably many discontinuities). The comparison of `[0, u]` with `[0, u₀]` uses the
  linear change of scale (`skorokhodEDist_comp_orderIso_le`,
  `tendsto_skorokhodEDist_scaledRestrict`).
* `exists_pos_forall_skorokhodEDist_restrictIcc_lt`: the restriction from `[0, u]` to `[0, T]`,
  `T ≤ u`, is continuous at paths continuous at `T`, uniformly in `u` (the device of p. 94 and
  Problem 1.14.18, p. 111); `continuousAt_restrict`: `z ↦ z|[0, T]` is continuous from
  `D[0, ∞)` to `D[0, T]` at every `z` continuous at `T`.
* `tendsto_skorokhodEDist_restrictIcc_of_tendsto` (for nets),
  `tendsto_of_tendsto_skorokhodEDist_restrictIcc` (along countably generated filters) and
  `tendsto_skorokhodHalfLine_iff`: **Lemma 1.14.12, (i) ⇔ (ii)** (p. 93).
* `extendConst`, `continuous_extendConst`, `dist_extendConst_restrict_le`: stopping a path of
  `D[0, T]` at `T` gives a continuous map `D[0, T] → D[0, ∞)`, and `d∞(z, z(· ∧ T)) ≤ e^{-T}`.
* `WeakConv.restrict_skorokhodHalfLine`, `weakConv_skorokhodHalfLine_of_restrict`,
  `weakConv_skorokhodHalfLine_iff`: **Theorem 1.14.13** (p. 94).
* Non-vacuity: `tendsto_halfLineJump` (the jumps `1{1 + 1/(n + 1) ≤ ·}` converge in `D[0, ∞)` to
  `1{1 ≤ ·}`), `weakConv_halfLineJump`, and examples for both directions of Theorem 1.14.13.

## Conventions and deviations

* The time set is `ℝ≥0`; `D[0, u]` is `SkorokhodSpace (Icc (0 : ℝ) u) E`, with `[0, u] ⊆ ℝ`. The
  values lie in a metric space `E` (the book: `ℝ`).
* The metric `d_u` on `D[0, u]` is the library's maximum form of the Skorokhod distance (the
  book: the sum of the two suprema; the two are within a factor `2`, so `d∞` changes by at most a
  factor `2` and keeps its topology and Cauchy sequences). The integral is the `[0, ∞]`-valued
  Lebesgue integral over `(0, ∞)`. The book uses the measurability of the integrand without
  comment; it is proved here.
* Lemma 1.14.12: the continuity points `T` of `z` are those with `ContinuousAt z T` on
  `[0, ∞)`; `T = 0` is always one. (i) ⇒ (ii) is proved for nets, directly from the integral
  (a small `d∞` forces a small `d_u` for some `u ∈ (T, T + 1)`), instead of through the
  discrepancies `d'_u` of the book. (ii) ⇒ (i) is the book's dominated-convergence argument and
  needs a countably generated filter (for instance sequences, as in the book).
* Theorem 1.14.13: in the "if" direction the sequence `Tₙ → ∞` is arbitrary (not necessarily
  continuity times), and the restriction maps are assumed `L`-a.e. measurable so that the image
  laws `L ∘ (z ↦ z|[0, Tₙ])⁻¹` are the intended ones (automatic at continuity times). For
  separable `E` the restriction maps are Borel measurable for every `T`, and the hypothesis is
  removed in `weakConv_skorokhodHalfLine_of_forall_restrict`
  (`EmpiricalProcess.Weak.SkorokhodHalfLineMeasurable`). This direction covers the book's "or
  equivalently, for every `T` in some sequence `Tᵢ ↑ ∞`". The proof
  replaces the book's Theorem 1.3.14 and tapering functions `g_T` by stopping at `Tₙ`
  (`extendConst`) and the Lipschitz portmanteau criterion. The equivalence
  `weakConv_skorokhodHalfLine_iff` assumes that the continuity times of `L` are unbounded (the
  hypothesis `hC`), which follows from Addendum 1.14.16 (p. 95): the non-continuity times of a
  Borel law on `D[0, ∞)` form an at most countable set. For separable `E` (the book: `E = ℝ`)
  this is proved, with Lemma 1.14.14, in `EmpiricalProcess.Weak.SkorokhodHalfLineMeasurable`,
  where `weakConv_skorokhodHalfLine_iff_restrict` is the theorem without `hC`.
* The "if" half of Problem 1.14.18 (continuity of the restriction at paths continuous at the
  endpoint) is proved, in the quantitative form above, for restrictions of paths on `[0, ∞)`
  (equivalently, of paths on `[0, u]` extended beyond `u`).

## Not formalized

* Lemma 1.14.12 (iii) (deformations of `[0, ∞)`) is in
  `EmpiricalProcess.Weak.SkorokhodHalfLineTimeChange`. Lemma 1.14.12 (iv) is in
  `EmpiricalProcess.Weak.SkorokhodHalfLinePolish` in embedding form (`continuous_taperRestrict`,
  `isInducing_taperRestrictAll`, with the shifted taper `g_{m−1}` and `m ∈ ℕ`); its form "for
  every `T` in an arbitrary sequence `Tᵢ ↑ ∞`, and then for every `T ≥ 1`", with the book's
  `g_T`, is in `EmpiricalProcess.Weak.SkorokhodHalfLineMore`
  (`SkorokhodHalfLine.tendsto_iff_endTaperRestrict`).
* The "only if" half of Problem 1.14.18 (discontinuity of the restriction at paths that jump at
  the endpoint) is in `EmpiricalProcess.Weak.SkorokhodHalfLineTimeChange`.
* §1.14.2.1–§1.14.2.4. Separability, Lemma 1.14.14 and Addendum 1.14.16 are in
  `EmpiricalProcess.Weak.SkorokhodHalfLineMeasurable`; the Polish property (Problem 1.14.24) in
  `EmpiricalProcess.Weak.SkorokhodHalfLinePolish`; Theorem 1.14.15 and tightness criteria in the
  spirit of Theorems 1.14.17 and 1.14.18 and Corollary 1.14.19 (through the restrictions to
  `[0, Tₘ]`) in `EmpiricalProcess.Weak.SkorokhodHalfLineTight`; the book's form of
  Theorem 1.14.17 in `EmpiricalProcess.Weak.SkorokhodHalfLineCriteria`, and Theorem 1.14.18 and
  Corollary 1.14.19 without end point conditions, under an additional bound on
  `sup_{t ≤ T} ‖X(t)‖`, in `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria`, and in
  the book's forms, without that bound, in `EmpiricalProcess.Weak.SkorokhodHalfLineStoppingBook`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Cadlag functions: composition and countably many discontinuities -/

section CadlagGeneral

variable {S T : Type*} [LinearOrder S] [TopologicalSpace S] [OrderTopology S]
  [LinearOrder T] [TopologicalSpace T] [OrderTopology T]

omit [OrderTopology T] in
/-- A cadlag function composed with a monotone continuous change of time is cadlag. -/
theorem IsCadlag.comp_monotone {E : Type*} [TopologicalSpace E] {z : T → E} (hz : IsCadlag z)
    {g : S → T} (hg : Monotone g)
    (hgc : Continuous g) : IsCadlag (z ∘ g) := by
  constructor
  · intro a
    have h1 : ContinuousWithinAt z (Ici (g a)) (g a) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hz.1 (g a))
    exact (h1.comp hgc.continuousWithinAt (show MapsTo g (Ici a) (Ici (g a)) from fun _ hs => hg hs)).mono
      Ioi_subset_Ici_self
  · intro a
    by_cases h : ∃ s < a, g s = g a
    · obtain ⟨s, hs, hsa⟩ := h
      refine ⟨z (g a), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hs] with r hr
      have : g r = g a := le_antisymm (hg hr.2.le) (hsa ▸ hg hr.1.le)
      simp [this]
    · push Not at h
      obtain ⟨l, hl⟩ := hz.2 (g a)
      exact ⟨l, hl.comp (hgc.continuousWithinAt.tendsto_nhdsWithin fun s (hs : s < a) =>
        lt_of_le_of_ne (hg hs.le) (h s hs))⟩

omit [OrderTopology T] in
/-- If a property holds eventually in `𝓝[S] t` for an open set `S`, then eventually in `𝓝[S] t`
it holds just to the left of the point. -/
private theorem eventually_eventually_nhdsLT_of_isOpen' {U : Set T} (hU : IsOpen U)
    {t : T} {p : T → Prop} (h : ∀ᶠ s in 𝓝[U] t, p s) :
    ∀ᶠ s in 𝓝[U] t, ∀ᶠ r in 𝓝[<] s, p r := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with s hs hsS
  rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hsS)] at hs
  exact nhdsWithin_le_nhds hs

/-- For every `ε > 0`, a cadlag function has at most finitely many jumps `d(z(t), z(t−))` bigger
than `ε` in a compact set (Problem 1.14.1, p. 107, for a compact subset of a general time set). -/
theorem IsCadlag.finite_inter_setOf_lt_dist_leftLim {E : Type*} [PseudoMetricSpace E] {z : T → E}
    (hz : IsCadlag z) {K : Set T} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    (K ∩ {t | ε < dist (z t) (leftLim z t)}).Finite := by
  have key : ∀ t, insert t {s | dist (z s) (leftLim z s) ≤ ε} ∈ 𝓝 t := by
    intro t
    rw [insert_mem_nhds_iff, ← nhdsLT_sup_nhdsGT, mem_sup]
    have h2 : ε / 2 + ε / 2 = ε := by ring
    constructor
    · obtain ⟨L, hL⟩ := hz.tendsto_nhdsLT t
      have hH : ∀ᶠ s in 𝓝[<] t, dist (z s) L ≤ ε / 2 :=
        hL (closedBall_mem_nhds L (half_pos hε))
      filter_upwards [hH, eventually_eventually_nhdsLT_of_isOpen' isOpen_Iio hH] with s hs hs2
      calc dist (z s) (leftLim z s) ≤ dist (z s) L + dist (leftLim z s) L :=
            dist_triangle_right _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hs (IsCadlag.dist_leftLim_le hz hs2 hs)
        _ = ε := h2
    · have hG : ∀ᶠ s in 𝓝[>] t, dist (z s) (z t) ≤ ε / 2 :=
        hz.isRightContinuous t (closedBall_mem_nhds (z t) (half_pos hε))
      filter_upwards [hG, eventually_eventually_nhdsLT_of_isOpen' isOpen_Ioi hG] with s hs hs2
      calc dist (z s) (leftLim z s) ≤ dist (z s) (z t) + dist (leftLim z s) (z t) :=
            dist_triangle_right _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hs (IsCadlag.dist_leftLim_le hz hs2 hs)
        _ = ε := h2
  obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover _ fun t _ => key t
  refine F.finite_toSet.subset fun s hs => ?_
  obtain ⟨t, htF, hst⟩ := mem_iUnion₂.1 (hF hs.1)
  rcases hst with rfl | h
  · exact htF
  · exact absurd (show ε < dist (z s) (leftLim z s) from hs.2) (not_lt.2 h)

/-- **A cadlag function has at most countably many discontinuities** on a σ-compact time set
(for instance `[0, ∞)`); used on p. 93 ("any `z` has at most countably many points of
discontinuity"). -/
theorem IsCadlag.countable_setOf_not_continuousAt {E : Type*} [SigmaCompactSpace T]
    [MetricSpace E]
    {z : T → E} (hz : IsCadlag z) : {t | ¬ContinuousAt z t}.Countable := by
  refine (countable_iUnion fun n : ℕ => countable_iUnion fun k : ℕ =>
    (IsCadlag.finite_inter_setOf_lt_dist_leftLim hz (isCompact_compactCovering T n)
      (Nat.one_div_pos_of_nat (n := k))).countable).mono fun t ht => ?_
  have hne : leftLim z t ≠ z t := fun h => ht (IsCadlag.continuousAt_of_leftLim_eq hz h)
  have hpos : 0 < dist (z t) (leftLim z t) := dist_pos.2 hne.symm
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering T).symm ▸ mem_univ t)
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, hn, hk⟩⟩

end CadlagGeneral

/-- A function into a topological space with a countable set of discontinuities is
Borel measurable: the preimage of an open set is the interior of the preimage together with a
countable set. -/
theorem measurable_of_countable_setOf_not_continuousAt {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSingletonClass α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {f : α → β}
    (hf : {x | ¬ContinuousAt f x}.Countable) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  have heq : f ⁻¹' U = interior (f ⁻¹' U) ∪ (f ⁻¹' U ∩ {x | ¬ContinuousAt f x}) := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset interior_subset inter_subset_left)
    by_cases hc : ContinuousAt f x
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hc.preimage_mem_nhds (hU.mem_nhds hx)))
    · exact Or.inr ⟨hx, hc⟩
  rw [heq]
  exact isOpen_interior.measurableSet.union
    ((hf.mono inter_subset_right).measurableSet)


/-! ### Restrictions to `[0, u]` -/

section Restrict

variable {E : Type*}

/-- The inclusion `[0, u] → [0, ∞)`. -/
def iccToNNReal (u : ℝ) (t : Icc (0 : ℝ) u) : ℝ≥0 := ⟨t, t.2.1⟩

@[simp] theorem coe_iccToNNReal (u : ℝ) (t : Icc (0 : ℝ) u) : (iccToNNReal u t : ℝ) = t := rfl

theorem strictMono_iccToNNReal (u : ℝ) : StrictMono (iccToNNReal u) := fun _ _ h => h

theorem continuous_iccToNNReal (u : ℝ) : Continuous (iccToNNReal u) :=
  NNReal.isEmbedding_coe.continuous_iff.2 continuous_subtypeVal

/-- **The restriction `z|[0, u]`** of a function on `[0, ∞)` to `[0, u]` (p. 92), an element of
`D[0, u]` when `z` is cadlag (`isCadlag_restrictIcc`). -/
def restrictIcc (z : ℝ≥0 → E) (u : ℝ) : Icc (0 : ℝ) u → E := z ∘ iccToNNReal u

@[simp] theorem restrictIcc_apply (z : ℝ≥0 → E) (u : ℝ) (t : Icc (0 : ℝ) u) :
    restrictIcc z u t = z ⟨t, t.2.1⟩ := rfl

theorem isCadlag_restrictIcc [TopologicalSpace E] {z : ℝ≥0 → E} (hz : IsCadlag z) (u : ℝ) :
    IsCadlag (restrictIcc z u) :=
  IsCadlag.comp_monotone hz (strictMono_iccToNNReal u).monotone (continuous_iccToNNReal u)

/-- The restrictions of two cadlag functions are at finite Skorokhod distance. -/
theorem skorokhodEDist_restrictIcc_ne_top [MetricSpace E] {z w : ℝ≥0 → E} (hz : IsCadlag z)
    (hw : IsCadlag w) (u : ℝ) : skorokhodEDist (restrictIcc z u) (restrictIcc w u) ≠ ⊤ :=
  SkorokhodSpace.skorokhodEDist_ne_top (T := Icc (0 : ℝ) u)
    (SkorokhodSpace.mk _ (isCadlag_restrictIcc hz u))
    (SkorokhodSpace.mk _ (isCadlag_restrictIcc hw u))

/-- On the empty interval `[0, u]`, `u < 0`, the distance vanishes. -/
theorem skorokhodEDist_restrictIcc_of_neg [PseudoEMetricSpace E] (z w : ℝ≥0 → E) {u : ℝ}
    (hu : u < 0) : skorokhodEDist (restrictIcc z u) (restrictIcc w u) = 0 := by
  have : IsEmpty (Icc (0 : ℝ) u) := ⟨fun t => absurd (t.2.1.trans t.2.2) (not_le.2 hu)⟩
  exact le_antisymm ((skorokhodEDist_le_iSup_edist _ _).trans (by simp)) bot_le

end Restrict

/-! ### Gluing a time change to a linear piece -/

section Glue

/-- Follow `h` on `[0, a]`, then interpolate linearly from `(a, h a)` to `(T, T)`. This is the
device of p. 94 (proof of (iii) ⇒ (iv) of Lemma 1.14.12), which turns a time change of a
larger interval into one of `[0, T]`. -/
noncomputable def glueLinear (h : ℝ → ℝ) (a T : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then h t else h a + (T - h a) * (t - a) / (T - a)

variable {h : ℝ → ℝ} {a T : ℝ}

theorem glueLinear_of_le {t : ℝ} (ht : t ≤ a) : glueLinear h a T t = h t := by
  simp only [glueLinear, ht, ↓reduceIte]

theorem glueLinear_sub_of_le (hat : a < T) {t : ℝ} (ht : a ≤ t) :
    glueLinear h a T t - t = (h a - a) * (T - t) / (T - a) := by
  have hTa : T - a ≠ 0 := (sub_pos.2 hat).ne'
  unfold glueLinear
  split_ifs with h1
  · obtain rfl : t = a := le_antisymm h1 ht
    field_simp
  · field_simp
    ring

theorem glueLinear_mem_Ioc (hat : a < T) (haT : h a < T) {t : ℝ} (ht : a < t) (htT : t ≤ T) :
    glueLinear h a T t ∈ Ioc (h a) T := by
  have hTa : 0 < T - a := sub_pos.2 hat
  have hnt : ¬t ≤ a := not_le.2 ht
  simp only [glueLinear, hnt, ↓reduceIte]
  have h1 : 0 < (t - a) / (T - a) := div_pos (sub_pos.2 ht) hTa
  have h2 : (t - a) / (T - a) ≤ 1 := (div_le_one hTa).2 (by linarith)
  have hk : 0 < T - h a := sub_pos.2 haT
  rw [mul_div_assoc]
  constructor
  · nlinarith
  · nlinarith

theorem continuous_glueLinear (hh : Continuous h) : Continuous (glueLinear h a T) := by
  unfold glueLinear
  refine Continuous.if_le hh ?_ continuous_id continuous_const ?_
  · fun_prop
  · intro x hx
    simp [hx]

theorem strictMonoOn_glueLinear (ha : 0 ≤ a) (hat : a < T) (hh : StrictMonoOn h (Icc 0 a))
    (haT : h a < T) : StrictMonoOn (glueLinear h a T) (Icc 0 T) := by
  intro x hx y hy hxy
  have hTa : 0 < T - a := sub_pos.2 hat
  unfold glueLinear
  split_ifs with h1 h2 h2
  · exact hh ⟨hx.1, h1⟩ ⟨hy.1, h2⟩ hxy
  · have hxa : h x ≤ h a := hh.monotoneOn ⟨hx.1, h1⟩ ⟨ha, le_rfl⟩ h1
    have : 0 < (T - h a) * (y - a) / (T - a) :=
      div_pos (mul_pos (sub_pos.2 haT) (sub_pos.2 (not_le.1 h2))) hTa
    linarith
  · exact absurd (hxy.le.trans h2) h1
  · have : (T - h a) * (x - a) / (T - a) < (T - h a) * (y - a) / (T - a) :=
      (div_lt_div_iff_of_pos_right hTa).2
        (mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 haT))
    linarith

/-- A glued map moves no point by more than `h` moves the points of `[0, a]`. -/
theorem abs_glueLinear_sub_le (ha : 0 ≤ a) (hat : a < T) {δ : ℝ}
    (hδ : ∀ t ∈ Icc 0 a, |h t - t| ≤ δ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |glueLinear h a T t - t| ≤ δ := by
  rcases le_or_gt t a with hta | hta
  · rw [glueLinear_of_le hta]
    exact hδ t ⟨ht.1, hta⟩
  · have hTa : 0 < T - a := sub_pos.2 hat
    rw [glueLinear_sub_of_le hat hta.le, mul_div_assoc, abs_mul]
    have h1 : 0 ≤ (T - t) / (T - a) := div_nonneg (by linarith [ht.2]) hTa.le
    have h2 : (T - t) / (T - a) ≤ 1 := (div_le_one hTa).2 (by linarith)
    rw [abs_of_nonneg h1]
    calc |h a - a| * ((T - t) / (T - a)) ≤ |h a - a| * 1 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ δ := by rw [mul_one]; exact hδ a ⟨ha, le_rfl⟩

/-- **The glued time change** of `[0, T]`: `h` on `[0, a]`, then linear up to `(T, T)`. -/
noncomputable def glueTimeChange (h : ℝ → ℝ) (a T : ℝ) (ha : 0 ≤ a) (hat : a < T)
    (hc : Continuous h) (hm : StrictMonoOn h (Icc 0 a)) (h0 : h 0 = 0) (haT : h a < T) :
    Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T :=
  orderIsoIccOfStrictMonoOn (ha.trans hat.le) (glueLinear h a T)
    (strictMonoOn_glueLinear ha hat hm haT) (continuous_glueLinear hc).continuousOn
    (by rw [glueLinear_of_le ha, h0])
    (by
      have hTa : T - a ≠ 0 := (sub_pos.2 hat).ne'
      have hnt : ¬T ≤ a := not_le.2 hat
      simp only [glueLinear, hnt, ↓reduceIte]
      rw [mul_div_assoc, div_self hTa]
      ring)

@[simp] theorem coe_glueTimeChange_apply {ha : 0 ≤ a} {hat : a < T} {hc : Continuous h}
    {hm : StrictMonoOn h (Icc 0 a)} {h0 : h 0 = 0} {haT : h a < T} (t : Icc (0 : ℝ) T) :
    (glueTimeChange h a T ha hat hc hm h0 haT t : ℝ) = glueLinear h a T t := rfl

end Glue

/-! ### Changes of time scale -/

section Scaling

/-- **Skorokhod distance under a change of time**: if `α : S ≃o T` has a `K`-Lipschitz inverse,
then `d(f ∘ α, g ∘ α) ≤ max(1, K) d(f, g)`. -/
theorem skorokhodEDist_comp_orderIso_le {S T E : Type*} [LinearOrder S] [PseudoEMetricSpace S]
    [LinearOrder T] [PseudoEMetricSpace T] [PseudoEMetricSpace E] (α : S ≃o T) {K : ℝ≥0}
    (hK : LipschitzWith K α.symm) (f g : T → E) :
    skorokhodEDist (f ∘ α) (g ∘ α) ≤ max 1 (K : ℝ≥0∞) * skorokhodEDist f g := by
  have hM0 : max 1 (K : ℝ≥0∞) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have hMt : max 1 (K : ℝ≥0∞) ≠ ⊤ := max_ne_top ENNReal.one_ne_top ENNReal.coe_ne_top
  conv_rhs => rw [skorokhodEDist, ENNReal.mul_iInf_of_ne hM0 hMt]
  refine le_iInf fun φ => (skorokhodEDist_le _ _ (α.trans (φ.trans α.symm))).trans ?_
  refine max_le (iSup_le fun s => ?_) (iSup_le fun s => ?_)
  · have h1 : edist (α.symm (φ (α s))) s ≤ K * edist (φ (α s)) (α s) := by
      simpa using hK.edist_le_mul (φ (α s)) (α s)
    calc edist ((α.trans (φ.trans α.symm)) s) s = edist (α.symm (φ (α s))) s := rfl
      _ ≤ K * edist (φ (α s)) (α s) := h1
      _ ≤ max 1 (K : ℝ≥0∞) * max (timeChangeEDist φ) (⨆ t, edist (f (φ t)) (g t)) := by
        gcongr
        · exact le_max_right _ _
        · exact (le_iSup (fun t => edist (φ t) t) (α s)).trans (le_max_left _ _)
  · calc edist ((f ∘ α) ((α.trans (φ.trans α.symm)) s)) ((g ∘ α) s)
        = edist (f (φ (α s))) (g (α s)) := by simp
      _ ≤ ⨆ t, edist (f (φ t)) (g t) := le_iSup (fun t => edist (f (φ t)) (g t)) (α s)
      _ ≤ max (timeChangeEDist φ) (⨆ t, edist (f (φ t)) (g t)) := le_max_right _ _
      _ ≤ max 1 (K : ℝ≥0∞) * max (timeChangeEDist φ) (⨆ t, edist (f (φ t)) (g t)) :=
        le_mul_of_one_le_left bot_le (le_max_left _ _)

variable {c u v : ℝ}

/-- The linear change of scale `t ↦ c t` from `[0, u]` onto `[0, v]`, `v = c u`. -/
noncomputable def scaleIcc (hc : 0 < c) (hv : c * u = v) : Icc (0 : ℝ) u ≃o Icc (0 : ℝ) v where
  toFun t := ⟨c * t, mul_nonneg hc.le t.2.1, by
    rw [← hv]; exact mul_le_mul_of_nonneg_left t.2.2 hc.le⟩
  invFun s := ⟨s / c, div_nonneg s.2.1 hc.le, (div_le_iff₀ hc).2 (by
    rw [mul_comm, hv]; exact s.2.2)⟩
  left_inv t := Subtype.ext (by simp only; field_simp)
  right_inv s := Subtype.ext (by simp only; field_simp)
  map_rel_iff' {s t} := by
    change c * (s : ℝ) ≤ c * t ↔ (s : ℝ) ≤ t
    exact ⟨fun h => le_of_mul_le_mul_left h hc, fun h => mul_le_mul_of_nonneg_left h hc.le⟩

@[simp] theorem coe_scaleIcc_apply (hc : 0 < c) (hv : c * u = v) (t : Icc (0 : ℝ) u) :
    (scaleIcc hc hv t : ℝ) = c * t := rfl

@[simp] theorem coe_scaleIcc_symm_apply (hc : 0 < c) (hv : c * u = v) (s : Icc (0 : ℝ) v) :
    ((scaleIcc hc hv).symm s : ℝ) = s / c := rfl

theorem lipschitzWith_scaleIcc_symm (hc : 0 < c) (hv : c * u = v) :
    LipschitzWith (Real.toNNReal c⁻¹) (scaleIcc hc hv).symm := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_scaleIcc_symm_apply, coe_scaleIcc_symm_apply,
    Real.coe_toNNReal _ (inv_nonneg.2 hc.le), Real.dist_eq, Real.dist_eq, ← sub_div,
    abs_div, abs_of_pos hc, div_eq_inv_mul]

theorem lipschitzWith_scaleIcc (hc : 0 < c) (hv : c * u = v) :
    LipschitzWith (Real.toNNReal c) (scaleIcc hc hv) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_scaleIcc_apply, coe_scaleIcc_apply,
    Real.coe_toNNReal _ hc.le, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]

variable {E : Type*}

/-- The restriction of `t ↦ x((u / u₀) t)` to `[0, u₀]`: the path on `[0, u]` read at the time
scale of `[0, u₀]`. -/
noncomputable def scaledRestrict (x : ℝ≥0 → E) (u₀ u : ℝ) (t : Icc (0 : ℝ) u₀) : E :=
  x (Real.toNNReal (u / u₀ * t))

theorem restrictIcc_comp_scaleIcc (x : ℝ≥0 → E) {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : 0 < u)
    (hv : u / u₀ * u₀ = u) :
    restrictIcc x u ∘ scaleIcc (div_pos hu hu₀) hv = scaledRestrict x u₀ u := by
  funext t
  simp only [comp_apply, restrictIcc_apply, scaledRestrict, coe_scaleIcc_apply]
  congr 1
  exact (Real.toNNReal_of_nonneg (mul_nonneg (div_pos hu hu₀).le t.2.1)).symm

/-- **Continuity of the change of scale at a continuity point**: if `x` is continuous at
`u₀ > 0`, the path `t ↦ x((u / u₀) t)` on `[0, u₀]` tends to `x|[0, u₀]` in the Skorokhod
distance as `u → u₀`. The time change follows `t ↦ (u / u₀) t` up to a point just below `u₀`
and then runs linearly to `u₀`. -/
theorem tendsto_skorokhodEDist_scaledRestrict [PseudoMetricSpace E] {x : ℝ≥0 → E} {u₀ : ℝ}
    (hu₀ : 0 < u₀) (hx : ContinuousAt x (Real.toNNReal u₀)) :
    Tendsto (fun u => skorokhodEDist (restrictIcc x u₀) (scaledRestrict x u₀ u)) (𝓝 u₀)
      (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, (ENNReal.ofReal_toReal h).le⟩
  obtain ⟨ρ, hρ, hρx⟩ := Metric.continuousAt_iff.1 hx (r / 2) (half_pos hr)
  have hxρ : ∀ s : ℝ, 0 ≤ s → |s - u₀| < ρ → dist (x (Real.toNNReal s))
      (x (Real.toNNReal u₀)) < r / 2 := by
    intro s hs hsu
    refine hρx ?_
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hu₀.le]
    exact hsu
  set θ := min ρ u₀ / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθρ : 2 * θ ≤ ρ := by rw [hθ]; linarith [min_le_left ρ u₀]
  have hθu : 2 * θ ≤ u₀ := by rw [hθ]; linarith [min_le_right ρ u₀]
  have hm : 0 < min θ r := lt_min hθ0 hr
  filter_upwards [Ioo_mem_nhds (show u₀ - min θ r < u₀ by linarith)
    (show u₀ < u₀ + min θ r by linarith)] with u hu
  have hu1 : u₀ - θ < u := by linarith [hu.1, min_le_left θ r]
  have hu2 : u < u₀ + θ := by linarith [hu.2, min_le_left θ r]
  have hur : |u - u₀| < r := abs_sub_lt_iff.2 ⟨by linarith [hu.2, min_le_right θ r],
    by linarith [hu.1, min_le_right θ r]⟩
  have hupos : 0 < u := by linarith
  set c := u / u₀ with hcdef
  have hc : 0 < c := div_pos hupos hu₀
  set a := u₀ - θ with hadef
  have ha0 : 0 ≤ a := by linarith
  have hau : a < u₀ := by linarith
  have hcu : c * u₀ = u := by rw [hcdef]; field_simp
  have hca : c * a < u₀ := by
    have : c * a = u * a / u₀ := by rw [hcdef]; ring
    rw [this, div_lt_iff₀ hu₀]
    nlinarith
  have hca' : u₀ - ρ < c * a := by
    have : c * a = u * a / u₀ := by rw [hcdef]; ring
    rw [this, lt_div_iff₀ hu₀]
    nlinarith
  have hmono : StrictMonoOn (fun t => c * t) (Icc 0 a) := fun s _ t _ h =>
    mul_lt_mul_of_pos_left h hc
  set ψ := glueTimeChange (fun t => c * t) a u₀ ha0 hau (continuous_const.mul continuous_id)
    hmono (mul_zero c) hca with hψ
  refine (skorokhodEDist_le _ _ ψ).trans (max_le ?_ ?_)
  · refine (timeChangeEDist_le_ofReal fun t => ?_).trans ((ENNReal.ofReal_le_ofReal hur.le).trans
      hrε)
    refine abs_glueLinear_sub_le ha0 hau (fun s hs => ?_) t.2
    have : c * s - s = (u - u₀) / u₀ * s := by rw [hcdef]; field_simp
    rw [this, abs_mul, abs_div, abs_of_pos hu₀, abs_of_nonneg hs.1]
    calc |u - u₀| / u₀ * s ≤ |u - u₀| / u₀ * u₀ :=
          mul_le_mul_of_nonneg_left (hs.2.trans hau.le) (by positivity)
      _ = |u - u₀| := by field_simp
  · refine iSup_le fun t => ?_
    refine le_trans ?_ hrε
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [restrictIcc_apply, hψ, coe_glueTimeChange_apply, scaledRestrict]
    have hx0 : x ⟨glueLinear (fun t => c * t) a u₀ t, (ψ t).2.1⟩ =
        x (Real.toNNReal (glueLinear (fun t => c * t) a u₀ t)) := by
      congr 1
      exact (Real.toNNReal_of_nonneg (ψ t).2.1).symm
    change dist (x ⟨glueLinear (fun t => c * t) a u₀ t, (ψ t).2.1⟩)
      (x (Real.toNNReal (c * t))) ≤ r
    rw [hx0]
    rcases le_or_gt (t : ℝ) a with hta | hta
    · rw [glueLinear_of_le hta, dist_self]
      exact hr.le
    · have hmem := glueLinear_mem_Ioc (h := fun t => c * t) hau hca hta t.2.2
      have h1 : |glueLinear (fun t => c * t) a u₀ t - u₀| < ρ := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith [hmem.1, hmem.2]
      have hct1 : c * a ≤ c * t := mul_le_mul_of_nonneg_left hta.le hc.le
      have hct2 : c * t ≤ u := by rw [← hcu]; exact mul_le_mul_of_nonneg_left t.2.2 hc.le
      have h2 : |c * t - u₀| < ρ := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith
      calc dist (x (Real.toNNReal (glueLinear (fun t => c * t) a u₀ t)))
            (x (Real.toNNReal (c * t)))
          ≤ dist (x (Real.toNNReal (glueLinear (fun t => c * t) a u₀ t)))
              (x (Real.toNNReal u₀)) + dist (x (Real.toNNReal (c * t))) (x (Real.toNNReal u₀)) :=
            dist_triangle_right _ _ _
        _ ≤ r / 2 + r / 2 := add_le_add
            (hxρ _ (by linarith [hmem.1, mul_nonneg hc.le ha0]) h1).le
            (hxρ _ (mul_nonneg hc.le t.2.1) h2).le
        _ = r := by ring

end Scaling

/-! ### The distance on `[0, u]` as a function of `u` -/

section DistanceInU

variable {E : Type*} [MetricSpace E]

/-- **The map `u ↦ d_u(x|[0, u], y|[0, u])` is continuous at every `u > 0` at which both `x`
and `y` are continuous.** The comparison between `[0, u]` and `[0, u₀]` goes through the linear
change of scale `t ↦ (u / u₀) t` (`skorokhodEDist_comp_orderIso_le`) and
`tendsto_skorokhodEDist_scaledRestrict`. -/
theorem continuousAt_skorokhodEDist_restrictIcc {x y : ℝ≥0 → E} (hx : IsCadlag x)
    (hy : IsCadlag y) {u₀ : ℝ} (hu₀ : 0 < u₀) (hxc : ContinuousAt x (Real.toNNReal u₀))
    (hyc : ContinuousAt y (Real.toNNReal u₀)) :
    ContinuousAt (fun u => skorokhodEDist (restrictIcc x u) (restrictIcc y u)) u₀ := by
  set f : ℝ → ℝ≥0∞ := fun u => skorokhodEDist (restrictIcc x u) (restrictIcc y u) with hf
  set ex : ℝ → ℝ≥0∞ := fun u => skorokhodEDist (restrictIcc x u₀) (scaledRestrict x u₀ u)
  set ey : ℝ → ℝ≥0∞ := fun u => skorokhodEDist (restrictIcc y u₀) (scaledRestrict y u₀ u)
  have hex : Tendsto ex (𝓝 u₀) (𝓝 0) := tendsto_skorokhodEDist_scaledRestrict hu₀ hxc
  have hey : Tendsto ey (𝓝 u₀) (𝓝 0) := tendsto_skorokhodEDist_scaledRestrict hu₀ hyc
  have hfin : f u₀ ≠ ⊤ := skorokhodEDist_restrictIcc_ne_top hx hy u₀
  -- the two comparison inequalities, for `u > 0`
  have key : ∀ u, 0 < u →
      skorokhodEDist (scaledRestrict x u₀ u) (scaledRestrict y u₀ u) ≤
        max 1 (ENNReal.ofReal (u / u₀)⁻¹) * f u ∧
      f u ≤ max 1 (ENNReal.ofReal (u / u₀)) *
        skorokhodEDist (scaledRestrict x u₀ u) (scaledRestrict y u₀ u) := by
    intro u hu
    have hc : 0 < u / u₀ := div_pos hu hu₀
    have hv : u / u₀ * u₀ = u := by field_simp
    have hX := restrictIcc_comp_scaleIcc x hu₀ hu hv
    have hY := restrictIcc_comp_scaleIcc y hu₀ hu hv
    constructor
    · rw [← hX, ← hY]
      exact skorokhodEDist_comp_orderIso_le _ (lipschitzWith_scaleIcc_symm hc hv) _ _
    · have h := skorokhodEDist_comp_orderIso_le (scaleIcc hc hv).symm
        (K := Real.toNNReal (u / u₀)) (by
          rw [OrderIso.symm_symm]; exact lipschitzWith_scaleIcc hc hv)
        (scaledRestrict x u₀ u) (scaledRestrict y u₀ u)
      rw [← hX, ← hY] at h ⊢
      have hc1 : ∀ z : ℝ≥0 → E, (restrictIcc z u ∘ scaleIcc hc hv) ∘ (scaleIcc hc hv).symm =
          restrictIcc z u := fun z => by
        funext s; simp
      rw [hc1, hc1] at h
      exact h
  have hpos : ∀ᶠ u in 𝓝 u₀, 0 < u := Ioi_mem_nhds hu₀
  -- upper bound
  have hup : ∀ᶠ u in 𝓝 u₀, f u ≤ max 1 (ENNReal.ofReal (u / u₀)) * (ex u + f u₀ + ey u) := by
    filter_upwards [hpos] with u hu
    refine (key u hu).2.trans (mul_le_mul_right ?_ _)
    calc skorokhodEDist (scaledRestrict x u₀ u) (scaledRestrict y u₀ u)
        ≤ skorokhodEDist (scaledRestrict x u₀ u) (restrictIcc x u₀) +
          skorokhodEDist (restrictIcc x u₀) (scaledRestrict y u₀ u) :=
          skorokhodEDist_triangle _ _ _
      _ ≤ ex u + (f u₀ + ey u) := by
          gcongr
          · exact (skorokhodEDist_comm _ _).le
          · exact skorokhodEDist_triangle _ _ _
      _ = ex u + f u₀ + ey u := (add_assoc _ _ _).symm
  -- lower bound
  have hlow : ∀ᶠ u in 𝓝 u₀,
      (f u₀ - ex u - ey u) / max 1 (ENNReal.ofReal (u / u₀)⁻¹) ≤ f u := by
    filter_upwards [hpos] with u hu
    refine ENNReal.div_le_of_le_mul ?_
    rw [tsub_le_iff_right, tsub_le_iff_right, mul_comm]
    calc f u₀ ≤ ex u + skorokhodEDist (scaledRestrict x u₀ u) (restrictIcc y u₀) :=
          skorokhodEDist_triangle _ _ _
      _ ≤ ex u + (skorokhodEDist (scaledRestrict x u₀ u) (scaledRestrict y u₀ u) + ey u) := by
          gcongr
          refine (skorokhodEDist_triangle _ (scaledRestrict y u₀ u) _).trans (le_of_eq ?_)
          rw [skorokhodEDist_comm (scaledRestrict y u₀ u)]
      _ ≤ ex u + (max 1 (ENNReal.ofReal (u / u₀)⁻¹) * f u + ey u) := by
          gcongr
          exact (key u hu).1
      _ = max 1 (ENNReal.ofReal (u / u₀)⁻¹) * f u + ey u + ex u := by ring
  have hc1 : Tendsto (fun u => max 1 (ENNReal.ofReal (u / u₀))) (𝓝 u₀) (𝓝 1) := by
    have : Tendsto (fun u => ENNReal.ofReal (u / u₀)) (𝓝 u₀) (𝓝 (ENNReal.ofReal (u₀ / u₀))) :=
      ENNReal.tendsto_ofReal ((continuous_id.div_const u₀).tendsto u₀)
    rw [div_self hu₀.ne', ENNReal.ofReal_one] at this
    simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).max this
  have hc2 : Tendsto (fun u => max 1 (ENNReal.ofReal (u / u₀)⁻¹)) (𝓝 u₀) (𝓝 1) := by
    have hcont : ContinuousAt (fun u : ℝ => (u / u₀)⁻¹) u₀ :=
      ((continuous_id.div_const u₀).continuousAt).inv₀ (by simp [hu₀.ne'])
    have : Tendsto (fun u => ENNReal.ofReal (u / u₀)⁻¹) (𝓝 u₀)
        (𝓝 (ENNReal.ofReal (u₀ / u₀)⁻¹)) := ENNReal.tendsto_ofReal hcont.tendsto
    rw [div_self hu₀.ne', inv_one, ENNReal.ofReal_one] at this
    simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).max this
  have hU : Tendsto (fun u => max 1 (ENNReal.ofReal (u / u₀)) * (ex u + f u₀ + ey u)) (𝓝 u₀)
      (𝓝 (f u₀)) := by
    have h3 : Tendsto (fun u => ex u + f u₀ + ey u) (𝓝 u₀) (𝓝 (0 + f u₀ + 0)) :=
      (hex.add tendsto_const_nhds).add hey
    rw [zero_add, add_zero] at h3
    have := ENNReal.Tendsto.mul hc1 (Or.inl one_ne_zero) h3 (Or.inr ENNReal.one_ne_top)
    rwa [one_mul] at this
  have hL : Tendsto (fun u => (f u₀ - ex u - ey u) / max 1 (ENNReal.ofReal (u / u₀)⁻¹))
      (𝓝 u₀) (𝓝 (f u₀)) := by
    have h3 : Tendsto (fun u => f u₀ - ex u - ey u) (𝓝 u₀) (𝓝 (f u₀ - 0 - 0)) :=
      ENNReal.Tendsto.sub (ENNReal.Tendsto.sub tendsto_const_nhds hex (Or.inl hfin)) hey
        (Or.inl (by simpa using hfin))
    rw [tsub_zero, tsub_zero] at h3
    have := ENNReal.Tendsto.div h3 (Or.inr one_ne_zero) hc2 (Or.inl ENNReal.one_ne_top)
    rwa [div_one] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU hlow hup

/-- The map `u ↦ d_u(x|[0, u], y|[0, u])` is continuous off a countable set, hence Borel
measurable; this makes the integral defining `d∞` (p. 93) a genuine Lebesgue integral. -/
theorem measurable_skorokhodEDist_restrictIcc {x y : ℝ≥0 → E} (hx : IsCadlag x)
    (hy : IsCadlag y) :
    Measurable fun u => skorokhodEDist (restrictIcc x u) (restrictIcc y u) := by
  refine measurable_of_countable_setOf_not_continuousAt ?_
  have hX := IsCadlag.countable_setOf_not_continuousAt hx
  have hY := IsCadlag.countable_setOf_not_continuousAt hy
  refine ((countable_singleton (0 : ℝ)).union ((hX.image ((↑) : ℝ≥0 → ℝ)).union
    (hY.image ((↑) : ℝ≥0 → ℝ)))).mono fun u hu => ?_
  simp only [mem_ofPred_eq] at hu
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · exfalso
    refine hu ((continuousAt_const (y := (0 : ℝ≥0∞))).congr ?_)
    filter_upwards [Iio_mem_nhds hneg] with v hv
    exact (skorokhodEDist_restrictIcc_of_neg x y hv).symm
  · exact Or.inl rfl
  · by_contra hcon
    simp only [mem_union, mem_singleton_iff, mem_image, mem_ofPred_eq, not_or] at hcon
    refine hu (continuousAt_skorokhodEDist_restrictIcc hx hy hpos ?_ ?_)
    · by_contra h
      exact hcon.2.1 ⟨_, h, Real.coe_toNNReal _ hpos.le⟩
    · by_contra h
      exact hcon.2.2 ⟨_, h, Real.coe_toNNReal _ hpos.le⟩

end DistanceInU


/-! ### The space `D[0, ∞)` and the metric `d∞` -/

section SpaceDef

variable (E : Type*) [TopologicalSpace E]

/-- **The Skorokhod space `D[0, ∞)`** (§1.14.2, p. 92): cadlag functions `[0, ∞) → E`, with time
set `ℝ≥0`. For a metric space `E` it carries the metric `d∞` of p. 93
(`SkorokhodHalfLine.instMetricSpace`). -/
def SkorokhodHalfLine : Type _ := SkorokhodSpace ℝ≥0 E

variable {E}

namespace SkorokhodHalfLine

instance : CoeFun (SkorokhodHalfLine E) fun _ => ℝ≥0 → E := ⟨Subtype.val⟩

theorem isCadlag (z : SkorokhodHalfLine E) : IsCadlag (z : ℝ≥0 → E) := z.2

/-- A cadlag function as an element of `D[0, ∞)`. -/
def mk (z : ℝ≥0 → E) (hz : IsCadlag z) : SkorokhodHalfLine E := ⟨z, hz⟩

@[simp] theorem coe_mk (z : ℝ≥0 → E) (hz : IsCadlag z) : ⇑(mk z hz) = z := rfl

@[ext] theorem ext {z w : SkorokhodHalfLine E} (h : ∀ t, z t = w t) : z = w :=
  Subtype.ext (funext h)

/-- **The restriction map `D[0, ∞) → D[0, T]`**, `z ↦ z|[0, T]` (p. 92). -/
noncomputable def restrict (T : ℝ) (z : SkorokhodHalfLine E) : SkorokhodSpace (Icc (0 : ℝ) T) E :=
  SkorokhodSpace.mk (restrictIcc z T) (isCadlag_restrictIcc z.isCadlag T)

@[simp] theorem coe_restrict (T : ℝ) (z : SkorokhodHalfLine E) :
    ⇑(restrict T z) = restrictIcc z T := rfl

end SkorokhodHalfLine

end SpaceDef

section MetricDef

variable {E : Type*}

/-- The integrand `e^{-u} (d_u(z|[0, u], w|[0, u]) ∧ 1)` of the metric `d∞` (p. 93). -/
noncomputable def skorokhodHalfLineIntegrand [PseudoEMetricSpace E] (z w : ℝ≥0 → E) (u : ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-u)) * min 1 (skorokhodEDist (restrictIcc z u) (restrictIcc w u))

/-- **The metric `d∞` on `D[0, ∞)`** (p. 93):
`d∞(z, w) = ∫_0^∞ e^{-u} (d_u(z|[0, u], w|[0, u]) ∧ 1) du`, with `d_u` the Skorokhod distance
on `D[0, u]` (`skorokhodEDist`, the maximum form of the library; see the module docstring). -/
noncomputable def skorokhodHalfLineEDist [PseudoEMetricSpace E] (z w : ℝ≥0 → E) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), skorokhodHalfLineIntegrand z w u

variable [MetricSpace E]

theorem measurable_skorokhodHalfLineIntegrand {z w : ℝ≥0 → E} (hz : IsCadlag z)
    (hw : IsCadlag w) : Measurable (skorokhodHalfLineIntegrand z w) :=
  (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)).mul
    (measurable_const.min (measurable_skorokhodEDist_restrictIcc hz hw))

theorem skorokhodHalfLineIntegrand_le (z w : ℝ≥0 → E) (u : ℝ) :
    skorokhodHalfLineIntegrand z w u ≤ ENNReal.ofReal (Real.exp (-u)) :=
  (mul_le_mul_right (min_le_left _ _) _).trans (by rw [mul_one])

theorem lintegral_ofReal_exp_neg_Ioi :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (ae_of_all _ fun u => (Real.exp_pos (-u)).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- `d∞ ≤ 1`. -/
theorem skorokhodHalfLineEDist_le_one (z w : ℝ≥0 → E) : skorokhodHalfLineEDist z w ≤ 1 :=
  (lintegral_mono fun u => skorokhodHalfLineIntegrand_le z w u).trans
    lintegral_ofReal_exp_neg_Ioi.le

private theorem min_one_le_add {a b c : ℝ≥0∞} (h : a ≤ b + c) :
    min 1 a ≤ min 1 b + min 1 c := by
  rcases le_total 1 b with hb | hb
  · rw [min_eq_left hb]; exact (min_le_left _ _).trans le_self_add
  rcases le_total 1 c with hc | hc
  · rw [min_eq_left hc]; exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right hb, min_eq_right hc]
  exact (min_le_right _ _).trans h

theorem skorokhodHalfLineEDist_self (z : ℝ≥0 → E) : skorokhodHalfLineEDist z z = 0 := by
  simp [skorokhodHalfLineEDist, skorokhodHalfLineIntegrand, skorokhodEDist_self]

theorem skorokhodHalfLineEDist_comm (z w : ℝ≥0 → E) :
    skorokhodHalfLineEDist z w = skorokhodHalfLineEDist w z := by
  simp only [skorokhodHalfLineEDist, skorokhodHalfLineIntegrand,
    skorokhodEDist_comm (restrictIcc z _)]

theorem skorokhodHalfLineEDist_triangle {z w v : ℝ≥0 → E} (hz : IsCadlag z) (hw : IsCadlag w) :
    skorokhodHalfLineEDist z v ≤ skorokhodHalfLineEDist z w + skorokhodHalfLineEDist w v := by
  unfold skorokhodHalfLineEDist
  rw [← lintegral_add_left (measurable_skorokhodHalfLineIntegrand hz hw)]
  refine lintegral_mono fun u => ?_
  unfold skorokhodHalfLineIntegrand
  rw [← mul_add]
  exact mul_le_mul_right (min_one_le_add (skorokhodEDist_triangle _ _ _)) _

/-- **`d∞` separates points of `D[0, ∞)`**: if `d∞(z, w) = 0`, then `z|[0, u] = w|[0, u]` for
almost every `u`, hence `z = w`. -/
theorem eq_of_skorokhodHalfLineEDist_eq_zero {z w : ℝ≥0 → E} (hz : IsCadlag z)
    (hw : IsCadlag w) (h : skorokhodHalfLineEDist z w = 0) : z = w := by
  funext t
  have hae := (lintegral_eq_zero_iff (measurable_skorokhodHalfLineIntegrand hz hw)).1 h
  have hae' : ∀ᵐ u ∂(volume.restrict (Ioo (t : ℝ) (t + 1))),
      skorokhodHalfLineIntegrand z w u = 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun u hu => lt_of_le_of_lt t.2 hu.1) hae
  have hvol : volume (Ioo (t : ℝ) (t + 1)) ≠ 0 := by simp
  obtain ⟨u, hu, hu0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol hae'
  have hexp : ENNReal.ofReal (Real.exp (-u)) ≠ 0 := by
    simp [Real.exp_pos]
  have hd : skorokhodEDist (restrictIcc z u) (restrictIcc w u) = 0 := by
    have := (mul_eq_zero.1 hu0).resolve_left hexp
    rcases min_eq_bot.1 this with h1 | h1
    · exact absurd h1 one_ne_zero
    · exact h1
  have := congrFun (eq_of_skorokhodEDist_eq_zero (isCadlag_restrictIcc hz u).1
    (isCadlag_restrictIcc hw u).1 hd) ⟨t, t.2, hu.1.le⟩
  exact this

namespace SkorokhodHalfLine

/-- The extended metric structure given by `d∞`. -/
private noncomputable abbrev eMetric : EMetricSpace (SkorokhodHalfLine E) where
  edist z w := skorokhodHalfLineEDist (z : ℝ≥0 → E) w
  edist_self z := skorokhodHalfLineEDist_self _
  edist_comm z w := skorokhodHalfLineEDist_comm _ _
  edist_triangle z w v := skorokhodHalfLineEDist_triangle z.isCadlag w.isCadlag
  eq_of_edist_eq_zero {z w} h :=
    Subtype.ext (eq_of_skorokhodHalfLineEDist_eq_zero z.isCadlag w.isCadlag h)

/-- **The metric `d∞` on `D[0, ∞)`** (p. 93), with values in `[0, 1]`. -/
noncomputable instance instMetricSpace : MetricSpace (SkorokhodHalfLine E) :=
  @EMetricSpace.toMetricSpace _ eMetric fun z w =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (skorokhodHalfLineEDist_le_one z w)

theorem edist_eq (z w : SkorokhodHalfLine E) :
    edist z w = skorokhodHalfLineEDist (z : ℝ≥0 → E) w := rfl

theorem dist_le_one (z w : SkorokhodHalfLine E) : dist z w ≤ 1 := by
  rw [dist_edist, edist_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    ((skorokhodHalfLineEDist_le_one _ _).trans ENNReal.ofReal_one.ge)

end SkorokhodHalfLine

end MetricDef

/-! ### Lemma 1.14.12: convergence through restrictions -/

section Restriction

variable {E : Type*} [MetricSpace E]

omit [MetricSpace E] in
theorem restrictIcc_apply_eq (z : ℝ≥0 → E) (u : ℝ) (t : Icc (0 : ℝ) u) :
    restrictIcc z u t = z (Real.toNNReal t) := by
  rw [restrictIcc_apply]
  congr 1
  exact (Real.toNNReal_of_nonneg t.2.1).symm

/-- A time change of `[0, u]` fixes `0`. -/
theorem coe_orderIso_Icc_zero {u : ℝ} (φ : Icc (0 : ℝ) u ≃o Icc (0 : ℝ) u) (hu : 0 ≤ u) :
    (φ ⟨0, le_rfl, hu⟩ : ℝ) = 0 := by
  refine le_antisymm ?_ (φ _).2.1
  have h : (⟨0, le_rfl, hu⟩ : Icc (0 : ℝ) u) ≤ φ.symm ⟨0, le_rfl, hu⟩ := (φ.symm _).2.1
  have := φ.monotone h
  rw [φ.apply_symm_apply] at this
  exact this

/-- **Continuity of the restriction at a continuity point** (the device of p. 94 and
Problem 1.14.18, p. 111, in quantitative form): if `z` is continuous at `T`, then for every
`ε > 0` there is `δ > 0` such that `d_u(y|[0, u], z|[0, u]) < δ` for some `u ≥ T` forces
`d_T(y|[0, T], z|[0, T]) < ε`. A near-optimal time change of `[0, u]` is followed up to a point
just below `T` and then glued linearly to `T`. -/
theorem exists_pos_forall_skorokhodEDist_restrictIcc_lt {z : ℝ≥0 → E} {T : ℝ} (hT : 0 ≤ T)
    (hz : ContinuousAt z (Real.toNNReal T)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u, T ≤ u → ∀ y : ℝ≥0 → E,
      skorokhodEDist (restrictIcc y u) (restrictIcc z u) < δ →
        skorokhodEDist (restrictIcc y T) (restrictIcc z T) < ε := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · -- `T = 0`: the distance on `[0, 0]` is the distance of the values at `0`
    refine ⟨ε, hε, fun u hu y hy => lt_of_le_of_lt ?_ hy⟩
    refine (skorokhodEDist_le_iSup_edist _ _).trans (iSup_le fun t => ?_)
    have ht : t = ⟨0, le_rfl, le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    subst ht
    have := edist_apply_le_skorokhodEDist (T := Icc (0 : ℝ) u)
      (t := ⟨0, le_rfl, hu⟩) (Or.inr fun s => s.2.1) (restrictIcc y u) (restrictIcc z u)
    simpa using this
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' h), ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (half_pos (ENNReal.toReal_pos hε.ne' h)).le h]
      exact half_lt_self (ENNReal.toReal_pos hε.ne' h)
  obtain ⟨ρ, hρ, hρz⟩ := Metric.continuousAt_iff.1 hz (r / 4) (by positivity)
  have hzρ : ∀ s : ℝ, 0 ≤ s → |s - T| < ρ → dist (z (Real.toNNReal s))
      (z (Real.toNNReal T)) < r / 4 := by
    intro s hs hsu
    refine hρz ?_
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hT]
    exact hsu
  set η := min ρ T / 2 with hη
  have hη0 : 0 < η := by positivity
  have hηρ : η < ρ := by rw [hη]; linarith [min_le_left ρ T]
  have hηT : 2 * η ≤ T := by rw [hη]; linarith [min_le_right ρ T]
  set δr := min (η / 2) (r / 4) with hδr
  have hδr0 : 0 < δr := by positivity
  have hδη : δr ≤ η / 2 := min_le_left _ _
  have hδr4 : δr ≤ r / 4 := min_le_right _ _
  refine ⟨ENNReal.ofReal δr, ENNReal.ofReal_pos.2 hδr0, fun u hu y hy => ?_⟩
  have hu0 : 0 ≤ u := hT.trans hu
  obtain ⟨φ, hφt, hφf⟩ := exists_of_skorokhodEDist_lt hy
  have hφt' : ∀ s, |(φ s : ℝ) - s| < δr := fun s => by
    have := (le_iSup (fun t => edist (φ t) t) s).trans_lt hφt
    rwa [edist_lt_ofReal, Subtype.dist_eq, Real.dist_eq] at this
  have hφf' : ∀ s, dist (y (Real.toNNReal (φ s))) (z (Real.toNNReal s)) < δr := fun s => by
    have := hφf s
    rwa [edist_lt_ofReal, restrictIcc_apply_eq, restrictIcc_apply_eq] at this
  set h : ℝ → ℝ := fun t => (φ (projIcc 0 u hu0 t) : ℝ) with hhdef
  have hh : ∀ t (ht : t ∈ Icc (0 : ℝ) u), h t = φ ⟨t, ht⟩ := fun t ht => by
    simp only [hhdef, projIcc_of_mem hu0 ht]
  have hc : Continuous h := continuous_subtypeVal.comp (φ.continuous.comp continuous_projIcc)
  set a := T - η with hadef
  have ha0 : 0 ≤ a := by linarith
  have haT : a < T := by linarith
  have hamem : a ∈ Icc (0 : ℝ) u := ⟨ha0, haT.le.trans hu⟩
  have hm : StrictMonoOn h (Icc 0 a) := fun s hs t ht hst => by
    rw [hh s ⟨hs.1, hs.2.trans hamem.2⟩, hh t ⟨ht.1, ht.2.trans hamem.2⟩]
    exact φ.strictMono (show (⟨s, _⟩ : Icc (0 : ℝ) u) < ⟨t, _⟩ from hst)
  have h0 : h 0 = 0 := by
    rw [hh 0 ⟨le_rfl, hu0⟩]; exact coe_orderIso_Icc_zero φ hu0
  have hha : h a < T := by
    rw [hh a hamem]
    have := hφt' ⟨a, hamem⟩
    rw [abs_lt] at this
    simp only at this
    linarith [this.2]
  set ψ := glueTimeChange h a T ha0 haT hc hm h0 hha with hψ
  have hbound : max (timeChangeEDist ψ)
      (⨆ t, edist (restrictIcc y T (ψ t)) (restrictIcc z T t)) ≤ ENNReal.ofReal r := by
    refine max_le ((timeChangeEDist_le_ofReal fun t => ?_).trans
      (ENNReal.ofReal_le_ofReal (hδr4.trans (by linarith)))) (iSup_le fun t => ?_)
    · refine abs_glueLinear_sub_le ha0 haT (fun s hs => ?_) t.2
      rw [hh s ⟨hs.1, hs.2.trans hamem.2⟩]
      exact (hφt' _).le
    · rw [edist_dist, restrictIcc_apply_eq, restrictIcc_apply_eq, hψ,
        coe_glueTimeChange_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt (t : ℝ) a with hta | hta
      · rw [glueLinear_of_le hta, hh t ⟨t.2.1, t.2.2.trans hu⟩]
        exact (hφf' _).le.trans (hδr4.trans (by linarith))
      · have hmem := glueLinear_mem_Ioc (h := h) haT hha hta t.2.2
        set g := glueLinear h a T t with hg
        have hg0 : 0 ≤ g := le_trans (by rw [hh a hamem]; exact (φ _).2.1) hmem.1.le
        have hgu : g ∈ Icc (0 : ℝ) u := ⟨hg0, hmem.2.trans hu⟩
        set s := φ.symm ⟨g, hgu⟩ with hs
        have hφs : (φ s : ℝ) = g := by rw [hs, φ.apply_symm_apply]
        have has : a < (s : ℝ) := by
          have : φ ⟨a, hamem⟩ < φ s := by
            show (φ ⟨a, hamem⟩ : ℝ) < φ s
            rw [hφs, ← hh a hamem]; exact hmem.1
          exact φ.lt_iff_lt.1 this
        have hsT : (s : ℝ) < T + δr := by
          have := hφt' s
          rw [hφs, abs_lt] at this
          linarith [hmem.2, this.1]
        have h1 : |(s : ℝ) - T| < ρ := by
          rw [abs_lt]; constructor <;> linarith
        have h2 : |(t : ℝ) - T| < ρ := by
          rw [abs_lt]; constructor <;> linarith [t.2.2]
        have h3 := hφf' s
        rw [hφs] at h3
        calc dist (y (Real.toNNReal g)) (z (Real.toNNReal t))
            ≤ dist (y (Real.toNNReal g)) (z (Real.toNNReal s)) +
              dist (z (Real.toNNReal s)) (z (Real.toNNReal T)) +
              dist (z (Real.toNNReal T)) (z (Real.toNNReal t)) := dist_triangle4 _ _ _ _
          _ ≤ r / 4 + r / 4 + r / 4 := by
              gcongr
              · exact h3.le.trans hδr4
              · exact (hzρ _ s.2.1 h1).le
              · rw [dist_comm]; exact (hzρ _ t.2.1 h2).le
          _ ≤ r := by linarith
  exact ((skorokhodEDist_le _ _ ψ).trans hbound).trans_lt hrε

/-- **Lemma 1.14.12, (i) ⇒ (ii)** (p. 93): if `zα → z` in `D[0, ∞)`, then
`d_T(zα|[0, T], z|[0, T]) → 0` for every continuity point `T` of `z`. Proved for nets: a small
`d∞` forces `d_u` to be small for some `u ∈ (T, T + 1)`, and
`exists_pos_forall_skorokhodEDist_restrictIcc_lt` passes from `u` down to `T`. (The book argues
through the monotone discrepancies `d'_u` instead.) -/
theorem tendsto_skorokhodEDist_restrictIcc_of_tendsto {ι : Type*} {l : Filter ι}
    {z : ι → SkorokhodHalfLine E} {w : SkorokhodHalfLine E} (h : Tendsto z l (𝓝 w)) {T : ℝ}
    (hT : 0 ≤ T) (hc : ContinuousAt w (Real.toNNReal T)) :
    Tendsto (fun i => skorokhodEDist (restrictIcc (z i) T) (restrictIcc w T)) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδT⟩ := exists_pos_forall_skorokhodEDist_restrictIcc_lt hT hc hε
  set κ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(T + 1))) * min 1 δ with hκ
  have hκ0 : 0 < κ := ENNReal.mul_pos (by simp [Real.exp_pos]) (lt_min one_pos hδ).ne'
  filter_upwards [EMetric.tendsto_nhds.1 h κ hκ0] with i hi
  refine le_of_lt ?_
  by_contra hcon
  have hall : ∀ u ∈ Ioo T (T + 1),
      δ ≤ skorokhodEDist (restrictIcc (z i) u) (restrictIcc w u) := by
    intro u hu
    by_contra hlt
    exact hcon (hδT u hu.1.le (z i) (not_le.1 hlt))
  refine absurd hi (not_lt.2 ?_)
  rw [SkorokhodHalfLine.edist_eq]
  calc κ = ∫⁻ _ in Ioo T (T + 1), κ := by simp
    _ ≤ ∫⁻ u in Ioo T (T + 1), skorokhodHalfLineIntegrand (z i) w u := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        rw [hκ, skorokhodHalfLineIntegrand]
        gcongr
        · linarith [hu.2]
        · exact hall u hu
    _ ≤ skorokhodHalfLineEDist (z i : ℝ≥0 → E) w :=
        lintegral_mono' (Measure.restrict_mono (show Ioo T (T + 1) ⊆ Ioi 0 from fun u hu => lt_of_le_of_lt hT hu.1) le_rfl)
          le_rfl

/-- **Lemma 1.14.12, (ii) ⇒ (i)** (p. 93): if `d_T(zₙ|[0, T], z|[0, T]) → 0` for every
continuity point `T > 0` of `z`, then `zₙ → z` in `D[0, ∞)`, by dominated convergence (for
sequences, and more generally along countably generated filters). -/
theorem tendsto_of_tendsto_skorokhodEDist_restrictIcc {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {z : ι → SkorokhodHalfLine E} {w : SkorokhodHalfLine E}
    (h : ∀ T : ℝ, 0 < T → ContinuousAt w (Real.toNNReal T) →
      Tendsto (fun i => skorokhodEDist (restrictIcc (z i) T) (restrictIcc w T)) l (𝓝 0)) :
    Tendsto z l (𝓝 w) := by
  have hlim : Tendsto (fun i => edist (z i) w) l (𝓝 0) := by
    simp only [SkorokhodHalfLine.edist_eq, skorokhodHalfLineEDist]
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ in Ioi (0 : ℝ), 0 := by simp
    rw [h0]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun u => ENNReal.ofReal (Real.exp (-u)))
      (Eventually.of_forall fun i => measurable_skorokhodHalfLineIntegrand (z i).isCadlag
        w.isCadlag)
      (Eventually.of_forall fun i => ae_of_all _ fun u => skorokhodHalfLineIntegrand_le _ _ u)
      (by rw [lintegral_ofReal_exp_neg_Ioi]; exact ENNReal.one_ne_top) ?_
    have hS := ((IsCadlag.countable_setOf_not_continuousAt w.isCadlag).image
      ((↑) : ℝ≥0 → ℝ)).ae_notMem volume
    filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem measurableSet_Ioi] with u hu hu0
    have hcu : ContinuousAt w (Real.toNNReal u) := by
      by_contra hn
      exact hu ⟨_, hn, Real.coe_toNNReal _ (le_of_lt hu0)⟩
    have := ENNReal.Tendsto.const_mul ((h u hu0 hcu).min (tendsto_const_nhds (x := 1)) |>.congr
      (fun i => min_comm _ _)) (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp (-u))))
    simpa [skorokhodHalfLineIntegrand] using this
  exact EMetric.tendsto_nhds.2 fun ε hε => (tendsto_order.1 hlim).2 ε hε

/-- **Lemma 1.14.12, (i) ⇔ (ii)** (p. 93): a sequence (more generally, a net along a
countably generated filter) `zₙ` converges to `z` in `D[0, ∞)` if and only if
`zₙ|[0, T] → z|[0, T]` in `D[0, T]` for every continuity point `T` of `z`. The point `T = 0` is
a continuity point by convention of `ContinuousAt` on `[0, ∞)`; there the condition is
convergence of the values at `0`. -/
theorem tendsto_skorokhodHalfLine_iff {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {z : ι → SkorokhodHalfLine E} {w : SkorokhodHalfLine E} :
    Tendsto z l (𝓝 w) ↔ ∀ T : ℝ, 0 ≤ T → ContinuousAt w (Real.toNNReal T) →
      Tendsto (fun i => SkorokhodHalfLine.restrict T (z i)) l
        (𝓝 (SkorokhodHalfLine.restrict T w)) := by
  simp only [EMetric.tendsto_nhds, SkorokhodSpace.edist_eq, SkorokhodHalfLine.coe_restrict]
  constructor
  · intro h T hT hc ε hε
    exact (tendsto_order.1 (tendsto_skorokhodEDist_restrictIcc_of_tendsto
      (EMetric.tendsto_nhds.2 h) hT hc)).2 ε hε
  · intro h
    refine EMetric.tendsto_nhds.1 (tendsto_of_tendsto_skorokhodEDist_restrictIcc
      fun T hT hc => ?_)
    rw [ENNReal.tendsto_nhds_zero]
    exact fun ε hε => (h T hT.le hc ε hε).mono fun i hi => hi.le

/-- **Continuity of the restriction map** `D[0, ∞) → D[0, T]` at every `z` continuous at `T`
(used in the proof of Theorem 1.14.13, p. 94, there via Problem 1.14.18). -/
theorem continuousAt_restrict {T : ℝ} (hT : 0 ≤ T) {w : SkorokhodHalfLine E}
    (hc : ContinuousAt w (Real.toNNReal T)) :
    ContinuousAt (SkorokhodHalfLine.restrict T) w := by
  have := tendsto_skorokhodEDist_restrictIcc_of_tendsto (l := 𝓝 w) (z := id) tendsto_id hT hc
  refine EMetric.tendsto_nhds.2 fun ε hε => ?_
  simpa [SkorokhodSpace.edist_eq] using (tendsto_order.1 this).2 ε hε

end Restriction


/-! ### Extension by a constant and Theorem 1.14.13 -/

section Extension

variable {E : Type*} [MetricSpace E]

/-- A time change of `[0, u]` fixes `u`. -/
theorem coe_orderIso_Icc_right {u : ℝ} (φ : Icc (0 : ℝ) u ≃o Icc (0 : ℝ) u) (hu : 0 ≤ u) :
    (φ ⟨u, hu, le_rfl⟩ : ℝ) = u := by
  refine le_antisymm (φ _).2.2 ?_
  have h : φ.symm ⟨u, hu, le_rfl⟩ ≤ (⟨u, hu, le_rfl⟩ : Icc (0 : ℝ) u) := (φ.symm _).2.2
  have := φ.monotone h
  rw [φ.apply_symm_apply] at this
  exact this

/-- **Functions that are constant after `T`**: passing from `[0, T]` to a longer interval
`[0, U]` does not increase the Skorokhod distance (a time change of `[0, T]` is extended by the
identity). -/
theorem skorokhodEDist_restrictIcc_le_of_const {f g : ℝ≥0 → E} {T U : ℝ} (hT : 0 ≤ T)
    (hTU : T ≤ U) (hf : ∀ t : ℝ≥0, T ≤ t → f t = f (Real.toNNReal T))
    (hg : ∀ t : ℝ≥0, T ≤ t → g t = g (Real.toNNReal T)) :
    skorokhodEDist (restrictIcc f U) (restrictIcc g U) ≤
      skorokhodEDist (restrictIcc f T) (restrictIcc g T) := by
  have hU : 0 ≤ U := hT.trans hTU
  conv_rhs => rw [skorokhodEDist]
  refine le_iInf fun φ => ?_
  set h : ℝ → ℝ := fun t => if t ≤ T then (φ (projIcc 0 T hT t) : ℝ) else t with hhdef
  have hφT := coe_orderIso_Icc_right φ hT
  have hcont : Continuous h := by
    refine Continuous.if_le (continuous_subtypeVal.comp (φ.continuous.comp continuous_projIcc))
      continuous_id continuous_id continuous_const fun t ht => ?_
    simp only [ht, projIcc_right]
    exact hφT
  have hle : ∀ t (ht : t ∈ Icc (0 : ℝ) T), h t = φ ⟨t, ht⟩ := by
    intro t ht
    simp only [hhdef, ht.2, ↓reduceIte, projIcc_of_mem hT ht]
  have hgt : ∀ t, T < t → h t = t := fun t ht => by
    simp only [hhdef, not_le.2 ht, ↓reduceIte]
  have hmono : StrictMonoOn h (Icc 0 U) := by
    intro s hs t ht hst
    rcases le_or_gt t T with htT | htT
    · rw [hle s ⟨hs.1, hst.le.trans htT⟩, hle t ⟨ht.1, htT⟩]
      exact φ.strictMono (show (⟨s, _⟩ : Icc (0 : ℝ) T) < ⟨t, _⟩ from hst)
    · rw [hgt t htT]
      rcases le_or_gt s T with hsT | hsT
      · rw [hle s ⟨hs.1, hsT⟩]; exact lt_of_le_of_lt (φ _).2.2 htT
      · rw [hgt s hsT]; exact hst
  have h0 : h 0 = 0 := by
    rw [hle 0 ⟨le_rfl, hT⟩]; exact coe_orderIso_Icc_zero φ hT
  have hUU : h U = U := by
    rcases eq_or_lt_of_le hTU with rfl | hlt
    · rw [hle T ⟨hT, le_rfl⟩]; exact hφT
    · exact hgt U hlt
  set ψ := orderIsoIccOfStrictMonoOn hU h hmono hcont.continuousOn h0 hUU with hψ
  refine (skorokhodEDist_le _ _ ψ).trans (max_le_max (iSup_le fun t => ?_) (iSup_le fun t => ?_))
  · rcases le_or_gt (t : ℝ) T with htT | htT
    · have : edist (ψ t) t = edist (φ ⟨t, t.2.1, htT⟩) ⟨t, t.2.1, htT⟩ := by
        rw [Subtype.edist_eq, Subtype.edist_eq, hψ, coe_orderIsoIccOfStrictMonoOn_apply,
          hle t ⟨t.2.1, htT⟩]
      rw [this]
      exact le_iSup (fun s => edist (φ s) s) _
    · have : edist (ψ t) t = 0 := by
        rw [Subtype.edist_eq, hψ, coe_orderIsoIccOfStrictMonoOn_apply, hgt t htT, edist_self]
      rw [this]; exact bot_le
  · rcases le_or_gt (t : ℝ) T with htT | htT
    · have h1 : restrictIcc f U (ψ t) = restrictIcc f T (φ ⟨t, t.2.1, htT⟩) := by
        rw [restrictIcc_apply_eq, restrictIcc_apply_eq, hψ, coe_orderIsoIccOfStrictMonoOn_apply,
          hle t ⟨t.2.1, htT⟩]
      have h2 : restrictIcc g U t = restrictIcc g T ⟨t, t.2.1, htT⟩ := by
        rw [restrictIcc_apply_eq, restrictIcc_apply_eq]
      rw [h1, h2]
      exact le_iSup (fun s => edist (restrictIcc f T (φ s)) (restrictIcc g T s)) _
    · have hTt : T ≤ ((⟨t, t.2.1⟩ : ℝ≥0) : ℝ) := htT.le
      have h1 : restrictIcc f U (ψ t) = restrictIcc f T (φ ⟨T, hT, le_rfl⟩) := by
        rw [restrictIcc_apply, restrictIcc_apply_eq]
        have hψt : ((ψ t : Icc (0 : ℝ) U) : ℝ) = t := by
          rw [hψ, coe_orderIsoIccOfStrictMonoOn_apply, hgt t htT]
        have : (⟨(ψ t : ℝ), (ψ t).2.1⟩ : ℝ≥0) = ⟨t, t.2.1⟩ := NNReal.eq hψt
        rw [this, hf _ hTt, hφT]
      have h2 : restrictIcc g U t = restrictIcc g T ⟨T, hT, le_rfl⟩ := by
        rw [restrictIcc_apply, restrictIcc_apply_eq, hg _ hTt]
      rw [h1, h2]
      exact le_iSup (fun s => edist (restrictIcc f T (φ s)) (restrictIcc g T s)) _

/-- **The extension `D[0, T] → D[0, ∞)`**, `z ↦ z(· ∧ T)`: the path stopped at `T`. -/
noncomputable def extendConst (T : ℝ) (hT : 0 ≤ T) (z : SkorokhodSpace (Icc (0 : ℝ) T) E) :
    SkorokhodHalfLine E :=
  SkorokhodHalfLine.mk (fun t => z (projIcc 0 T hT t))
    (IsCadlag.comp_monotone z.isCadlag ((monotone_projIcc hT).comp NNReal.coe_mono)
      (continuous_projIcc.comp NNReal.continuous_coe))

theorem extendConst_apply_of_ge {T : ℝ} (hT : 0 ≤ T) (z : SkorokhodSpace (Icc (0 : ℝ) T) E)
    (t : ℝ≥0) (ht : T ≤ t) : extendConst T hT z t = extendConst T hT z (Real.toNNReal T) := by
  simp only [extendConst, SkorokhodHalfLine.coe_mk, Real.coe_toNNReal _ hT, projIcc_right]
  rw [projIcc_of_right_le _ ht]

theorem restrictIcc_extendConst {T : ℝ} (hT : 0 ≤ T) (z : SkorokhodSpace (Icc (0 : ℝ) T) E) :
    restrictIcc (extendConst T hT z) T = z := by
  funext t
  show z (projIcc 0 T hT (t : ℝ)) = z t
  rw [projIcc_of_mem hT t.2]

/-- `d_u` between two stopped paths, `u ≥ T`, is at most `d_T` of the paths. -/
theorem skorokhodEDist_restrictIcc_extendConst_le {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (z w : SkorokhodSpace (Icc (0 : ℝ) T) E) :
    skorokhodEDist (restrictIcc (extendConst T hT z) U) (restrictIcc (extendConst T hT w) U) ≤
      skorokhodEDist (z : Icc (0 : ℝ) T → E) w := by
  have := skorokhodEDist_restrictIcc_le_of_const (f := extendConst T hT z)
    (g := extendConst T hT w) hT hTU (extendConst_apply_of_ge hT z)
    (extendConst_apply_of_ge hT w)
  rwa [restrictIcc_extendConst, restrictIcc_extendConst] at this

/-- **The extension `D[0, T] → D[0, ∞)` is continuous** (by Lemma 1.14.12 (ii) ⇒ (i)). -/
theorem continuous_extendConst {T : ℝ} (hT : 0 ≤ T) : Continuous (extendConst (E := E) T hT) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  refine tendsto_of_tendsto_skorokhodEDist_restrictIcc fun U hU hc => ?_
  have hT0 : Tendsto (fun z : SkorokhodSpace (Icc (0 : ℝ) T) E =>
      skorokhodEDist (z : Icc (0 : ℝ) T → E) z₀) (𝓝 z₀) (𝓝 0) := by
    have := (tendsto_id (x := 𝓝 z₀)).edist (tendsto_const_nhds (x := z₀))
    simpa [SkorokhodSpace.edist_eq] using this
  rcases le_total T U with hTU | hUT
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT0 (fun _ => bot_le)
      fun z => skorokhodEDist_restrictIcc_extendConst_le hT hTU z z₀
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_skorokhodEDist_restrictIcc_lt hU.le hc hε
    filter_upwards [(tendsto_order.1 hT0).2 δ hδ] with z hz
    refine (hδU T hUT _ ?_).le
    rwa [restrictIcc_extendConst, restrictIcc_extendConst]

/-- **Stopping at `T` moves a path by at most `e^{-T}` in `d∞`**: the restrictions to `[0, u]`
agree for `u ≤ T`. -/
theorem dist_extendConst_restrict_le {T : ℝ} (hT : 0 ≤ T) (z : SkorokhodHalfLine E) :
    dist z (extendConst T hT (SkorokhodHalfLine.restrict T z)) ≤ Real.exp (-T) := by
  set w := extendConst T hT (SkorokhodHalfLine.restrict T z)
  have hle : ∀ u, skorokhodHalfLineIntegrand (z : ℝ≥0 → E) w u ≤
      (Ioi T).indicator (fun u => ENNReal.ofReal (Real.exp (-u))) u := by
    intro u
    by_cases hu : u ∈ Ioi T
    · rw [indicator_of_mem hu]; exact skorokhodHalfLineIntegrand_le _ _ u
    · have hres : restrictIcc (w : ℝ≥0 → E) u = restrictIcc z u := by
        funext t
        change (z : ℝ≥0 → E) (iccToNNReal T (projIcc 0 T hT ((iccToNNReal u t : ℝ≥0) : ℝ))) =
          z (iccToNNReal u t)
        refine congrArg z (NNReal.eq ?_)
        simp only [coe_iccToNNReal]
        rw [projIcc_of_mem hT ⟨t.2.1, t.2.2.trans (not_lt.1 hu)⟩]
      simp [skorokhodHalfLineIntegrand, hres, skorokhodEDist_self]
  have hint : skorokhodHalfLineEDist (z : ℝ≥0 → E) w ≤ ENNReal.ofReal (Real.exp (-T)) := by
    calc skorokhodHalfLineEDist (z : ℝ≥0 → E) w
        ≤ ∫⁻ u in Ioi (0 : ℝ), (Ioi T).indicator (fun u => ENNReal.ofReal (Real.exp (-u))) u :=
          lintegral_mono hle
      _ ≤ ∫⁻ u, (Ioi T).indicator (fun u => ENNReal.ofReal (Real.exp (-u))) u :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ u in Ioi T, ENNReal.ofReal (Real.exp (-u)) := lintegral_indicator measurableSet_Ioi _
      _ = ENNReal.ofReal (Real.exp (-T)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi T)
            (ae_of_all _ fun u => (Real.exp_pos (-u)).le), integral_exp_neg_Ioi]
  rw [dist_edist, SkorokhodHalfLine.edist_eq]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hint

end Extension

section WeakConvergence

variable {E : Type*} [MetricSpace E] [MeasurableSpace (SkorokhodHalfLine E)]
  [BorelSpace (SkorokhodHalfLine E)] [∀ T : ℝ, MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) T) E)]
  [∀ T : ℝ, BorelSpace (SkorokhodSpace (Icc (0 : ℝ) T) E)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {X : ∀ i, Ω i → SkorokhodHalfLine E} {L : Measure (SkorokhodHalfLine E)}

/-- **Theorem 1.14.13, "only if"** (p. 94): if `Xα ⇝ L` in `D[0, ∞)` and `L`-almost every path
is continuous at `T`, then `Xα|[0, T] ⇝ L ∘ (z ↦ z|[0, T])⁻¹` in `D[0, T]`, by the continuous
mapping theorem and the continuity of the restriction at paths continuous at `T`
(`continuousAt_restrict`). -/
theorem WeakConv.restrict_skorokhodHalfLine [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    {T : ℝ} (hT : 0 ≤ T) (hc : ∀ᵐ z : SkorokhodHalfLine E ∂L, ContinuousAt (⇑z) (Real.toNNReal T)) :
    WeakConv μ (fun i ω => SkorokhodHalfLine.restrict T (X i ω)) l
      (L.map (SkorokhodHalfLine.restrict T)) := by
  have : Nonempty (SkorokhodHalfLine E) := by
    have hne : L univ ≠ 0 := by simp
    exact ⟨(nonempty_of_measure_ne_zero hne).some⟩
  have : Nonempty (SkorokhodSpace (Icc (0 : ℝ) T) E) :=
    ⟨SkorokhodHalfLine.restrict T (Classical.arbitrary _)⟩
  exact h.map_of_ae_continuousAt'' (hc.mono fun z hz => continuousAt_restrict hT hz)

private theorem innerExp_sub_const {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {S : Ω' → ℝ} (hS : IsBoundedMap S) (b : ℝ) :
    innerExp ν (fun ω => S ω - b) = innerExp ν S - b := by
  unfold innerExp
  have : (fun ω => -(S ω - b)) = fun ω => -S ω + b := by funext ω; ring
  rw [this, outerExp_add_const hS.neg b]
  ring

/-- **Theorem 1.14.13, "if"** (p. 94): if for a sequence `Tₙ → ∞` the restrictions converge,
`Xα|[0, Tₙ] ⇝ L ∘ (z ↦ z|[0, Tₙ])⁻¹` in `D[0, Tₙ]`, then `Xα ⇝ L` in `D[0, ∞)`. The restriction
maps are assumed `L`-a.e. measurable (so that the image laws are the intended ones); this holds
when `L`-almost every path is continuous at `Tₙ`. The proof differs from the book's: instead of
Theorem 1.3.14 and the tapering functions `g_T`, it stops paths at `Tₙ` (`extendConst`), a
continuous map `D[0, Tₙ] → D[0, ∞)` that moves every path by at most `e^{-Tₙ}`
(`dist_extendConst_restrict_le`), and concludes with the Lipschitz portmanteau criterion. The
points `Tₙ` need not be continuity points; this covers the book's "or equivalently, for every `T`
in some sequence `Tᵢ ↑ ∞`". The hypothesis `hm` is a technical side condition: for separable
`E` the restriction maps are Borel measurable for every `T`, and
`weakConv_skorokhodHalfLine_of_forall_restrict` is the theorem without it. -/
theorem weakConv_skorokhodHalfLine_of_restrict [IsProbabilityMeasure L] {T : ℕ → ℝ}
    (hT0 : ∀ n, 0 ≤ T n) (hT : Tendsto T atTop atTop)
    (hm : ∀ n, AEMeasurable (SkorokhodHalfLine.restrict (T n)) L)
    (h : ∀ n, WeakConv μ (fun i ω => SkorokhodHalfLine.restrict (T n) (X i ω)) l
      (L.map (SkorokhodHalfLine.restrict (T n)))) :
    WeakConv μ X l L := by
  refine weakConv_of_lipschitz fun f ⟨K, hK⟩ _ c hc => ?_
  set gap := ∫ x, f x ∂L - c with hgap
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  have hexp : Tendsto (fun n => 2 * (K : ℝ) * Real.exp (-T n)) atTop (𝓝 (2 * K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hT).const_mul _
  rw [mul_zero] at hexp
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hexp).2 gap hgap0).exists
  set β := (K : ℝ) * Real.exp (-T n) with hβ
  have hβ0 : 0 ≤ β := mul_nonneg K.2 (Real.exp_pos _).le
  have h2β : 2 * β < gap := by rw [hβ, ← mul_assoc]; exact hn
  set P : SkorokhodSpace (Icc (0 : ℝ) (T n)) E → SkorokhodHalfLine E :=
    extendConst (T n) (hT0 n) with hP
  set g : SkorokhodSpace (Icc (0 : ℝ) (T n)) E →ᵇ ℝ :=
    f.compContinuous ⟨P, continuous_extendConst (hT0 n)⟩ with hg
  have hgx : ∀ z, g z = f (P z) := fun z => rfl
  -- `f` and `g ∘ restrict` are uniformly `β`-close
  have hclose : ∀ z : SkorokhodHalfLine E,
      |f z - g (SkorokhodHalfLine.restrict (T n) z)| ≤ β := by
    intro z
    rw [hgx, ← Real.dist_eq]
    exact (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (dist_extendConst_restrict_le (hT0 n) z) K.2)
  -- the integral of `g` for the image law
  have hmap : ∫ y, g y ∂(L.map (SkorokhodHalfLine.restrict (T n))) =
      ∫ z, g (SkorokhodHalfLine.restrict (T n) z) ∂L :=
    integral_map (hm n) g.continuous.aestronglyMeasurable
  have hgi : Integrable (fun z => g (SkorokhodHalfLine.restrict (T n) z)) L :=
    (integrable_map_measure g.continuous.aestronglyMeasurable (hm n)).1 (g.integrable _)
  have hint : ∫ x, f x ∂L - β ≤ ∫ z, g (SkorokhodHalfLine.restrict (T n) z) ∂L := by
    have := integral_mono (f := fun z => f z - β) ((f.integrable L).sub (integrable_const β))
      hgi fun z => by
        have := (abs_le.1 (hclose z)).2
        simp only
        linarith
    rwa [integral_sub (f.integrable L) (integrable_const β), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at this
  -- inner expectations of `g` converge
  have hinner : Tendsto (fun i => innerExp (μ i)
      fun ω => g (SkorokhodHalfLine.restrict (T n) (X i ω))) l
      (𝓝 (∫ y, g y ∂(L.map (SkorokhodHalfLine.restrict (T n))))) := by
    have h1 := h n (-g)
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at h1
    have h2 := h1.neg
    rw [neg_neg] at h2
    refine h2.congr fun i => ?_
    simp [innerExp]
  have hev := (tendsto_order.1 hinner).1 (c + β) (by rw [hmap]; linarith)
  filter_upwards [hev] with i hi
  have hb1 : IsBoundedMap fun ω => g (SkorokhodHalfLine.restrict (T n) (X i ω)) :=
    isBoundedMap_comp g _
  calc c < innerExp (μ i) (fun ω => g (SkorokhodHalfLine.restrict (T n) (X i ω))) - β := by
        linarith
    _ = innerExp (μ i) (fun ω => g (SkorokhodHalfLine.restrict (T n) (X i ω)) - β) :=
        (innerExp_sub_const hb1 β).symm
    _ ≤ innerExp (μ i) fun ω => f (X i ω) := by
        have hb2 : IsBoundedMap fun ω => g (SkorokhodHalfLine.restrict (T n) (X i ω)) - β := by
          simpa only [sub_eq_add_neg] using IsBoundedMap.add_const hb1 (-β)
        refine innerExp_mono hb2 (isBoundedMap_comp f _) fun ω => ?_
        have := (abs_le.1 (hclose (X i ω))).1
        simp only
        linarith

/-- The set of continuity times of a law `L` on `D[0, ∞)`: the `T ≥ 0` such that `L`-almost
every path is continuous at `T` (p. 92). -/
def continuityTimesHalfLine (L : Measure (SkorokhodHalfLine E)) : Set ℝ :=
  {T | 0 ≤ T ∧ ∀ᵐ z : SkorokhodHalfLine E ∂L, ContinuousAt (⇑z) (Real.toNNReal T)}

/-- **Theorem 1.14.13** (p. 94): `Xα ⇝ L` in `D[0, ∞)` if and only if
`Xα|[0, T] ⇝ L ∘ (z ↦ z|[0, T])⁻¹` in `D[0, T]` for every continuity time `T` of `L`, provided
the continuity times are unbounded (the hypothesis `hC`). This follows from Addendum 1.14.16
(p. 95): the non-continuity times of a Borel law on `D[0, ∞)` form an at most countable set. For
separable `E` (the book: `E = ℝ`) that fact is `countable_diff_continuityTimesHalfLine`, and
`weakConv_skorokhodHalfLine_iff_restrict` is the theorem without `hC`. -/
theorem weakConv_skorokhodHalfLine_iff [IsProbabilityMeasure L]
    (hC : ∀ S : ℝ, ∃ T ∈ continuityTimesHalfLine L, S ≤ T) :
    WeakConv μ X l L ↔ ∀ T ∈ continuityTimesHalfLine L,
      WeakConv μ (fun i ω => SkorokhodHalfLine.restrict T (X i ω)) l
        (L.map (SkorokhodHalfLine.restrict T)) := by
  constructor
  · rintro h T ⟨hT, hc⟩
    exact h.restrict_skorokhodHalfLine hT hc
  · intro h
    choose T hTC hTn using fun n : ℕ => hC n
    have hT : Tendsto T atTop atTop :=
      tendsto_atTop_mono hTn tendsto_natCast_atTop_atTop
    refine weakConv_skorokhodHalfLine_of_restrict (fun n => (hTC n).1) hT (fun n => ?_)
      fun n => h _ (hTC n)
    have : Nonempty (SkorokhodHalfLine E) := by
      have hne : L univ ≠ 0 := by simp
      exact ⟨(nonempty_of_measure_ne_zero hne).some⟩
    have : Nonempty (SkorokhodSpace (Icc (0 : ℝ) (T n)) E) :=
      ⟨SkorokhodHalfLine.restrict (T n) (Classical.arbitrary _)⟩
    exact aemeasurable_of_ae_continuousAt_of_pseudoMetrizable
      ((hTC n).2.mono fun z hz => continuousAt_restrict (hTC n).1 hz)

end WeakConvergence


/-! ### Non-vacuity: moving jumps -/

section Examples

/-- The unit jump `1{b ≤ ·}` as an element of `D[0, ∞)`. -/
noncomputable def halfLineJump (b : ℝ≥0) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk ((Ici b).indicator fun _ => 1) (isCadlag_indicator_Ici b 1)

theorem halfLineJump_apply (b t : ℝ≥0) : halfLineJump b t = if b ≤ t then 1 else 0 := by
  simp [halfLineJump, indicator, mem_Ici]

theorem restrictIcc_halfLineJump_of_lt {b : ℝ≥0} {T : ℝ} (hT : T < b) :
    restrictIcc (halfLineJump b) T = fun _ => 0 := by
  funext t
  show (Ici b).indicator (fun _ => (1 : ℝ)) ⟨t, t.2.1⟩ = 0
  refine indicator_of_notMem (fun h => ?_) _
  have : (b : ℝ) ≤ t := NNReal.coe_le_coe.2 h
  linarith [t.2.2]

/-- Two jumps at `a ≤ b` are within `b − a` on `[0, T]`, `b < T`: the piecewise-linear time
change sending `a` to `b` matches them exactly. -/
theorem skorokhodEDist_halfLineJump_le {a b : ℝ≥0} {T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbT : (b : ℝ) < T) :
    skorokhodEDist (restrictIcc (halfLineJump b) T) (restrictIcc (halfLineJump a) T) ≤
      ENNReal.ofReal (b - a) := by
  have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
  have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab
  set s : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then (a : ℝ) else T with hs
  set t : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then (b : ℝ) else T with ht
  have hsm : ∀ i < 2, s i < s (i + 1) := by
    intro i hi
    interval_cases i <;> simp [hs] <;> first | exact ha | linarith
  have htm : ∀ i < 2, t i < t (i + 1) := by
    intro i hi
    interval_cases i <;> simp [ht] <;> first | exact lt_of_lt_of_le ha hab | linarith
  set φ := piecewiseLinearTimeChange (a := 0) (b := T) s t 2 hsm htm (by simp [hs]) (by simp [hs])
    (by simp [ht])
    (by simp [ht]) with hφ
  have haT : (a : ℝ) ∈ Icc (0 : ℝ) T := ⟨ha'.le, by linarith⟩
  have hφa : (φ ⟨a, haT⟩ : ℝ) = b := by
    have h1 := piecewiseLinear_node (s := s) (t := t) (k := 2) hsm (j := 1) (by norm_num)
    rw [hφ, coe_piecewiseLinearTimeChange_apply]
    simpa [hs, ht] using h1
  refine (skorokhodEDist_le _ _ φ).trans (max_le ?_ (iSup_le fun x => ?_))
  · refine timeChangeEDist_piecewiseLinearTimeChange_le fun j hj => ?_
    interval_cases j <;> simp [hs, ht, abs_of_nonneg (sub_nonneg.2 hab')] <;> exact hab
  · have hiff : b ≤ (⟨(φ x : ℝ), (φ x).2.1⟩ : ℝ≥0) ↔ a ≤ (⟨(x : ℝ), x.2.1⟩ : ℝ≥0) := by
      change (b : ℝ) ≤ (φ x : ℝ) ↔ (a : ℝ) ≤ (x : ℝ)
      rw [← hφa]
      exact φ.le_iff_le
    show edist ((Ici b).indicator (fun _ => (1 : ℝ)) ⟨(φ x : ℝ), (φ x).2.1⟩)
      ((Ici a).indicator (fun _ => (1 : ℝ)) ⟨(x : ℝ), x.2.1⟩) ≤ ENNReal.ofReal (b - a)
    by_cases hx : a ≤ (⟨(x : ℝ), x.2.1⟩ : ℝ≥0)
    · rw [indicator_of_mem (show _ ∈ Ici b from hiff.2 hx),
        indicator_of_mem (show _ ∈ Ici a from hx), edist_self]
      exact bot_le
    · rw [indicator_of_notMem (show _ ∉ Ici b from mt hiff.1 hx),
        indicator_of_notMem (show _ ∉ Ici a from hx), edist_self]
      exact bot_le

/-- The jump `1{b ≤ ·}` is continuous at every `t > b`. -/
theorem continuousAt_halfLineJump_of_lt {b t : ℝ≥0} (h : b < t) :
    ContinuousAt (halfLineJump b) t := by
  refine (continuousAt_const (y := (1 : ℝ))).congr ?_
  filter_upwards [Ioi_mem_nhds h] with s (hs : b < s)
  simp [halfLineJump_apply, hs.le]

/-- The jump `1{b ≤ ·}`, `b > 0`, is not continuous at `b`. -/
theorem not_continuousAt_halfLineJump {b : ℝ≥0} (hb : 0 < b) :
    ¬ContinuousAt (halfLineJump b) b := by
  intro hc
  have : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hb⟩
  have h1 : Tendsto (halfLineJump b) (𝓝[<] b) (𝓝 1) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))
    simpa [halfLineJump_apply] using this
  have h0 : Tendsto (halfLineJump b) (𝓝[<] b) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < b)
    simp [halfLineJump_apply, not_le.2 hs]
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- **Non-vacuity of Lemma 1.14.12** (`tendsto_skorokhodHalfLine_iff`,
`tendsto_of_tendsto_skorokhodEDist_restrictIcc`): the jumps `1{1 + 1/(n + 1) ≤ ·}` converge in
`D[0, ∞)` to the jump `1{1 ≤ ·}`, although their values at `1` stay `0` while the limit has value
`1` there (so the convergence is not uniform on `[0, 1]`). -/
theorem tendsto_halfLineJump :
    Tendsto (fun n : ℕ => halfLineJump (1 + 1 / (n + 1))) atTop (𝓝 (halfLineJump 1)) := by
  refine tendsto_of_tendsto_skorokhodEDist_restrictIcc fun T hT hc => ?_
  have hcoe : ∀ n : ℕ, ((1 + 1 / (n + 1) : ℝ≥0) : ℝ) = 1 + 1 / ((n : ℝ) + 1) := by
    intro n; push_cast; ring
  rcases lt_trichotomy T 1 with hT1 | rfl | hT1
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [restrictIcc_halfLineJump_of_lt (b := 1) (by simpa using hT1),
      restrictIcc_halfLineJump_of_lt (by
        rw [hcoe]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith), skorokhodEDist_self]
  · exact absurd (by simpa using hc) (not_continuousAt_halfLineJump one_pos)
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have hev : ∀ᶠ n : ℕ in atTop, 1 + 1 / ((n : ℝ) + 1) < T := by
      have := (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat)).2 (T - 1)
        (by linarith)
      filter_upwards [this] with n hn
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev] with n hn
    refine (skorokhodEDist_halfLineJump_le one_pos ?_ (by rw [hcoe]; exact hn)).trans
      (le_of_eq ?_)
    · exact le_self_add
    · rw [hcoe, NNReal.coe_one]
      congr 1
      ring

/-- The Borel σ-field on `D[0, ∞)` with real values, a local instance for the examples. -/
private noncomputable abbrev measurableSpaceHalfLineExample :
    MeasurableSpace (SkorokhodHalfLine ℝ) := borel _

attribute [local instance] measurableSpaceHalfLineExample

private theorem borelSpaceHalfLineExample : BorelSpace (SkorokhodHalfLine ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceHalfLineExample

/-- The Borel σ-fields on the real `D[0, T]`, local instances for the examples. -/
private noncomputable abbrev measurableSpaceIccExample (T : ℝ) :
    MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) T) ℝ) := borel _

attribute [local instance] measurableSpaceIccExample

private theorem borelSpaceIccExample (T : ℝ) :
    BorelSpace (SkorokhodSpace (Icc (0 : ℝ) T) ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceIccExample

/-- The moving jumps, as constant random elements, converge weakly in `D[0, ∞)` to the Dirac law
at `1{1 ≤ ·}`. -/
theorem weakConv_halfLineJump :
    WeakConv (fun _ : ℕ => Measure.dirac ()) (fun n (_ : Unit) => halfLineJump (1 + 1 / (n + 1)))
      atTop (Measure.dirac (halfLineJump 1)) := by
  intro f
  have h : ∀ n : ℕ, outerExp (Measure.dirac ())
      (fun _ : Unit => f (halfLineJump (1 + 1 / (n + 1)))) = f (halfLineJump (1 + 1 / (n + 1))) :=
    fun n => outerExp_const _
  simp only [h, integral_dirac]
  exact (f.continuous.tendsto _).comp tendsto_halfLineJump

/-- **Non-vacuity of Theorem 1.14.13, "only if"** (`WeakConv.restrict_skorokhodHalfLine`): the
restrictions of the moving jumps to `[0, 2]` converge weakly in `D[0, 2]`; almost every path of
the limit (the only one) is continuous at `2`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => SkorokhodHalfLine.restrict 2 (halfLineJump (1 + 1 / (n + 1)))) atTop
    ((Measure.dirac (halfLineJump 1)).map (SkorokhodHalfLine.restrict 2)) :=
  weakConv_halfLineJump.restrict_skorokhodHalfLine (by norm_num) (by
    rw [ae_dirac_eq, eventually_pure]
    exact continuousAt_halfLineJump_of_lt (by
      rw [show Real.toNNReal 2 = 2 by simp]; norm_num))

/-- **Non-vacuity of Theorem 1.14.13, "if"** (`weakConv_skorokhodHalfLine_iff`): the continuity
times of the Dirac law at `1{1 ≤ ·}` are unbounded (every `T ≥ 2` is one), so the theorem applies
to it. -/
example (S : ℝ) : ∃ T ∈ continuityTimesHalfLine (Measure.dirac (halfLineJump 1)), S ≤ T := by
  refine ⟨max S 2, ⟨by positivity, ?_⟩, le_max_left _ _⟩
  rw [ae_dirac_eq, eventually_pure]
  refine continuousAt_halfLineJump_of_lt ?_
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
  linarith [le_max_right S 2]


/-- **Non-vacuity of Theorem 1.14.13, "if"** (`weakConv_skorokhodHalfLine_of_restrict`): with
`Tₙ = n + 2`, the restrictions of the moving jumps converge weakly in every `D[0, Tₙ]`, and the
theorem gives their weak convergence in `D[0, ∞)`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => halfLineJump (1 + 1 / (n + 1))) atTop
    (Measure.dirac (halfLineJump 1)) := by
  have hc : ∀ n : ℕ, ∀ᵐ z : SkorokhodHalfLine ℝ ∂Measure.dirac (halfLineJump 1),
      ContinuousAt (⇑z) (Real.toNNReal ((n : ℝ) + 2)) := by
    intro n
    rw [ae_dirac_eq, eventually_pure]
    refine continuousAt_halfLineJump_of_lt ?_
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  refine weakConv_skorokhodHalfLine_of_restrict (T := fun n : ℕ => (n : ℝ) + 2)
    (fun n => by positivity) (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    (fun n => by
      have : Nonempty (SkorokhodSpace (Icc (0 : ℝ) ((n : ℝ) + 2)) ℝ) :=
        ⟨SkorokhodSpace.mk (fun _ => 0) IsCadlag.const⟩
      exact aemeasurable_of_ae_continuousAt_of_pseudoMetrizable
        ((hc n).mono fun z hz => continuousAt_restrict (by positivity) hz))
    fun n => weakConv_halfLineJump.restrict_skorokhodHalfLine (by positivity) (hc n)

end Examples

end EmpiricalProcess
