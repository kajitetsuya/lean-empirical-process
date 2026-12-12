/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLineTimeChange
import EmpiricalProcess.Weak.SkorokhodHalfLineCriteria
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# Lemma 1.14.12 (iv), Problems 1.14.12, 1.14.13, 1.14.16, 1.14.20; Theorem 1.14.25 refuted

van der Vaart and Wellner (2023), §1.14.2, p. 93, and the problems of §1.14 on pp. 109–111:
convergence in `D[0, ∞)` through the tapered restrictions `(z g_T)|[0, T]` with the book's
tapering function `g_T`, the infinite-time Skorokhod modulus `w'_{∞, T}` compared with the modulus
of `D[0, T]`, and the behaviour of convergent sequences near the origin.

## Main declarations

* `endTaper T`: the tapering function `g_T` of p. 93, equal to `1` on `[0, T − 1]`, to `0` on
  `[T, ∞)` and linear on `[T − 1, T]`; `SkorokhodHalfLine.endTaperRestrict T`: the map
  `z ↦ (z g_T)|[0, T]` from `D[0, ∞)` into `D[0, T]`.
* `SkorokhodHalfLine.continuous_taper`: multiplication by a tapering function is continuous on
  `D[0, ∞)`; `SkorokhodHalfLine.continuous_endTaperRestrict`: the map `z ↦ (z g_T)|[0, T]` is
  continuous for every `T ≥ 0`.
* `SkorokhodHalfLine.tendsto_of_tendsto_endTaperRestrict`,
  `SkorokhodHalfLine.tendsto_iff_endTaperRestrict`,
  `SkorokhodHalfLine.tendsto_iff_forall_endTaperRestrict`: **Lemma 1.14.12 (iv)** (p. 93),
  `zₙ → z` in `D[0, ∞)` if and only if `(zₙ g_T)|[0, T] → (z g_T)|[0, T]` in `D[0, T]` for every
  `T` in a sequence `Tᵢ ↑ ∞`, and then for every `T`.
* `halfLineModulus_le_skorokhodModulus_restrictIcc`: **Problem 1.14.12** (p. 109),
  `w'_{∞, T}(z, δ) ≤ w'_T(z, δ)`; `tendsto_halfLineModulus`: **Problem 1.14.13 (i)** (p. 110).
* `eventually_halfLineModulus_halfLineJump_eq_zero`: the counterexample printed in the hint to
  Problem 1.14.13 is not one (see below).
* `SkorokhodHalfLine.exists_forall_dist_apply_lt_of_tendsto`,
  `SkorokhodHalfLine.tendsto_apply_of_tendsto_of_tendsto_zero`,
  `SkorokhodHalfLine.eventually_forall_dist_apply_zero_lt_of_tendsto`: **Problem 1.14.20**
  (p. 111) for `D[0, ∞)`: `zₙ(δₙ) → z(0)` for every `δₙ → 0`, and
  `sup_{0 ≤ t < δₙ} d(zₙ(t), zₙ(0)) → 0`.
* `dist_start_lt_of_skorokhodModulus_lt`, `AsymptoticallyTight.skorokhodSpace_endPoints`:
  **Problem 1.14.16** (p. 111), the necessity of conditions (i) and (ii) of Theorem 1.14.8.
* `IsCountingPath`, `halfLineConst`, `weakConv_marginals_halfLineJump_inv`,
  `not_weakConv_halfLineJump_inv`, `counting_marginals_Ioi_and_not_weakConv_halfLineJump_inv`: the
  counterexample to **Theorem 1.14.25** (p. 102) as printed (see below).

## Conventions and deviations

* Values in a real normed space for the tapering (the book: `ℝ`), in a metric space otherwise.
* The book defines `g_T` for `T > 1` and states (iv) for `1 ≤ Tᵢ ↑ ∞`. The tapered restriction is
  defined here for every real `T`; the convergence of the tapered restrictions follows from
  `zₙ → z` for every `T ≥ 0` and for nets, and conversely `zₙ → z` follows from the convergence
  for every `T` in any family of times that is unbounded above (no monotonicity, no lower bound),
  along any countably generated filter (sequences in the book).
* The book proves (iii) ⇒ (iv) through time changes. Here (i) ⇒ (iv) is proved directly:
  multiplication by `g_T` is continuous on `D[0, ∞)` (the tapering is Lipschitz on every
  `D[0, u]`, and the restriction from `[0, u]` to `[0, T]` is continuous at paths continuous at
  `T`), and `z g_T` is continuous at `T` because it vanishes there and `z` is bounded near `T`.
  The converse uses that `z g_T = z` on `[0, T − 1]`, as the book's (iv) ⇒ (ii). The same tools
  give the embedding form of (iv) with the shifted tapers `g_{m − 1}`, `m ∈ ℕ`
  (`SkorokhodHalfLine.isInducing_taperRestrictAll`).
* Problem 1.14.12 holds for every real `T` (for `T < 0` both moduli vanish).
* **Book error (hint to Problem 1.14.13, p. 110).** The hint claims that `zₙ = 1[T − 1/n, ∞)`,
  `z = 1[T, ∞)` satisfy `w'_{∞, T}(zₙ, δ) = 1` for every `n`, as a counterexample to
  `lim sup w'_{∞, T}(zₙ, δ) ≤ w'_{∞, T}(z, δ)`. This is false: for `0 ≤ δ < T − 1/n` the partition
  `{0, T − 1/n, t}` with `t ≥ T` and `t > T − 1/n + δ` has constant blocks, so
  `w'_{∞, T}(zₙ, δ) = 0` for all large `n` (`eventually_halfLineModulus_halfLineJump_eq_zero`).
  (The hint's statement `w'_T(zₙ, δ) = 1` for the modulus of `D[0, T]` holds once `1/n < δ`, as
  the last point of a partition of `[0, T]` must be `T`, so the jump at `T − 1/n` lies inside the
  last block.) The claim that statement (ii) cannot be strengthened to
  `T' = T` is nevertheless true: `z = 1[T, ∞) + 1[T + δ/2, ∞)` has `w'_{∞, T}(z, δ) = 0` (partition
  `{0, T}` for `T > δ`), while `zₙ = 1[T − 1/n, ∞) + 1[T + δ/2, ∞) → z` has
  `w'_{∞, T}(zₙ, δ) ≥ 1` for `1/n < δ/2`: the jump at `T − 1/n` must be the point `t_{k−1}`, and
  then the last block `[T − 1/n, t_k)` with `t_k > T − 1/n + δ` contains the jump at `T + δ/2`.
  This corrected counterexample is not formalized.
* Problem 1.14.20 is proved for sequences (the book: sequences) through the time changes of
  Lemma 1.14.12 (iii), and in the uniform form: for every `ε > 0` there are `η > 0` and `N` with
  `d(zₙ(t), z(0)) < ε` for `n ≥ N` and `t ≤ η`. The `D[0, 1]` half of Problem 1.14.20 is not
  formalized here.

* **Book error (Theorem 1.14.25, p. 102).** The theorem asserts that random elements `Xₙ`, `X` of
  `D[0, ∞)` with nondecreasing paths that increase only by jumps of size `1` satisfy `Xₙ ⇝ X` as
  soon as the marginals converge on a dense subset of `[0, ∞)`. With `Xₙ = 1[1/(n + 1), ∞)` and
  `X ≡ 1` (deterministic counting paths; `X` has no jumps) the marginals converge on the dense set
  `(0, ∞)`, since `Xₙ(t) = 1` once `1/(n + 1) ≤ t`, but `Xₙ` does not converge weakly to `X`: the
  evaluation at `0` is continuous (Problem 1.14.20) and `Xₙ(0) = 0 ≠ 1 = X(0)`. The proof on
  p. 102 fails on the first interval, where `zₙ = z` on `[0, u₁]` needs `zₙ(0) = z(0)`. The theorem
  holds when the dense set contains `0` (or all paths start at `0`, as counting processes
  usually do); these corrected forms are in `EmpiricalProcess.Weak.SkorokhodCounting`.

## Not formalized

Problem 1.14.13 (ii); the `D[0, 1]` half of Problem 1.14.20.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### The tapering function of p. 93 -/

section EndTaper

/-- **The tapering function `g_T`** of p. 93: equal to `1` on `(−∞, T − 1]`, to `0` on `[T, ∞)`
and linear on `[T − 1, T]`. (The book defines it for `T > 1` on `[0, ∞)`.) -/
noncomputable def endTaper (T t : ℝ) : ℝ := max 0 (min 1 (T - t))

theorem endTaper_eq_halfLineTaper (T t : ℝ) : endTaper T t = halfLineTaper (T + 1) t := by
  simp only [endTaper, halfLineTaper, add_sub_cancel_right]

theorem endTaper_of_le {T t : ℝ} (h : t ≤ T - 1) : endTaper T t = 1 := by
  rw [endTaper_eq_halfLineTaper]; exact halfLineTaper_of_le (by linarith)

theorem endTaper_of_ge {T t : ℝ} (h : T ≤ t) : endTaper T t = 0 := by
  rw [endTaper_eq_halfLineTaper]; exact halfLineTaper_of_ge (by linarith)

theorem lipschitzWith_endTaper (T : ℝ) : LipschitzWith 1 (endTaper T) := by
  have : endTaper T = halfLineTaper (T + 1) := funext (endTaper_eq_halfLineTaper T)
  rw [this]; exact lipschitzWith_halfLineTaper _

end EndTaper

/-! ### Continuity of tapering on `D[0, ∞)` -/

section Taper

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

namespace SkorokhodHalfLine

/-- **Tapering is continuous on `D[0, ∞)`**: `z ↦ z g` is continuous for the tapering functions
`g = halfLineTaper m` (in particular for the book's `g_T = halfLineTaper (T + 1)`). At a
continuity time `u > 0` of `z g`, a continuity time `u' ∈ [u + 1, u + 2]` of `z` is chosen; the
restrictions to `[0, u']` converge (Lemma 1.14.12 (i) ⇒ (ii)), tapering is Lipschitz on `D[0, u']`,
and the restriction from `[0, u']` to `[0, u]` is continuous at `z g`. -/
theorem continuous_taper (m : ℝ) : Continuous (taper (B := B) m) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  refine tendsto_of_tendsto_skorokhodEDist_restrictIcc (l := 𝓝 z) (z := fun w => taper m w)
    fun u hu hc => ?_
  obtain ⟨u', hu'0, hu'1, -, hc'⟩ := IsCadlag.exists_continuousAt_mem_Icc z.isCadlag
    (m := u + 2) (by linarith)
  obtain ⟨C, hC⟩ := exists_forall_norm_restrictIcc_le z.isCadlag u'
  have hlim := tendsto_skorokhodEDist_restrictIcc_of_tendsto (tendsto_id (x := 𝓝 z)) hu'0 hc'
  have hlim' : Tendsto (fun w : SkorokhodHalfLine B => skorokhodEDist
      (restrictIcc (taperPath m w) u') (restrictIcc (taperPath m z) u')) (𝓝 z) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (by simp : 1 + (C : ℝ≥0∞) ≠ ⊤)))
      (fun _ => zero_le) fun w => skorokhodEDist_restrictIcc_taperPath_le m u' w z hC
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδT⟩ := exists_pos_forall_skorokhodEDist_restrictIcc_lt hu.le hc hε
  filter_upwards [(tendsto_order.1 hlim').2 δ hδ] with w hw
  exact (hδT u' (by linarith) (taperPath m w) hw).le

/-- The tapered path `z g_T` is continuous at `T ≥ 0`: it vanishes at `T`, and
`‖(z g_T)(t)‖ ≤ ‖z‖_{[0, T + 1]} |t − T|` near `T`. -/
theorem continuousAt_taperPath_endTaper {T : ℝ} (hT : 0 ≤ T) (z : SkorokhodHalfLine B) :
    ContinuousAt (taperPath (T + 1) z) (Real.toNNReal T) := by
  obtain ⟨C, hC⟩ := exists_forall_norm_restrictIcc_le z.isCadlag (T + 1)
  have hTT : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT
  have hval : taperPath (T + 1) z (Real.toNNReal T) = 0 := by
    simp only [taperPath]
    rw [halfLineTaper_of_ge (by rw [hTT]; linarith), zero_smul]
  rw [ContinuousAt, hval, tendsto_zero_iff_norm_tendsto_zero]
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝 (Real.toNNReal T), (t : ℝ) < T + 1 :=
    (NNReal.continuous_coe.tendsto _).eventually (gt_mem_nhds (by rw [hTT]; linarith))
  have hbound : ∀ᶠ t : ℝ≥0 in 𝓝 (Real.toNNReal T),
      ‖taperPath (T + 1) z t‖ ≤ C * dist t (Real.toNNReal T) := by
    filter_upwards [hev] with t ht
    have hz : ‖z t‖ ≤ C := hC ⟨t, t.2, ht.le⟩
    have hg : |halfLineTaper (T + 1) t| ≤ dist t (Real.toNNReal T) := by
      have := (lipschitzWith_halfLineTaper (T + 1)).dist_le_mul (t : ℝ) (Real.toNNReal T)
      rw [NNReal.coe_one, one_mul, Real.dist_eq,
        halfLineTaper_of_ge (t := ((Real.toNNReal T : ℝ≥0) : ℝ)) (by rw [hTT]; linarith),
        sub_zero] at this
      rwa [NNReal.dist_eq]
    simp only [taperPath, norm_smul, Real.norm_eq_abs]
    calc |halfLineTaper (T + 1) t| * ‖z t‖ ≤ dist t (Real.toNNReal T) * C :=
          mul_le_mul hg hz (norm_nonneg _) dist_nonneg
      _ = C * dist t (Real.toNNReal T) := mul_comm _ _
  have hlim : Tendsto (fun t : ℝ≥0 => (C : ℝ) * dist t (Real.toNNReal T))
      (𝓝 (Real.toNNReal T)) (𝓝 0) := by
    have := (((continuous_id.dist (continuous_const (y := Real.toNNReal T))).const_mul
      (C : ℝ)).tendsto (Real.toNNReal T))
    simpa using this
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-- **The tapered restriction with the book's taper** `z ↦ (z g_T)|[0, T]`, from `D[0, ∞)` into
`D[0, T]` (p. 93). -/
noncomputable def endTaperRestrict (T : ℝ) (z : SkorokhodHalfLine B) :
    SkorokhodSpace (Icc (0 : ℝ) T) B :=
  restrict T (taper (T + 1) z)

theorem endTaperRestrict_apply (T : ℝ) (z : SkorokhodHalfLine B) (t : Icc (0 : ℝ) T) :
    endTaperRestrict T z t = endTaper T t • z ⟨t, t.2.1⟩ := by
  rw [endTaper_eq_halfLineTaper]; rfl

/-- **The tapered restriction `z ↦ (z g_T)|[0, T]` is continuous** for every `T ≥ 0` (the book's
(i) ⇒ (iv) of Lemma 1.14.12, p. 93, for nets). -/
theorem continuous_endTaperRestrict {T : ℝ} (hT : 0 ≤ T) :
    Continuous (endTaperRestrict (B := B) T) :=
  continuous_iff_continuousAt.2 fun z =>
    (continuousAt_restrict hT (w := taper (T + 1) z) (continuousAt_taperPath_endTaper hT z)).comp
      (continuous_taper (T + 1)).continuousAt

/-- **Lemma 1.14.12, (i) ⇒ (iv)** (p. 93), for nets: if `zα → z` in `D[0, ∞)`, then
`(zα g_T)|[0, T] → (z g_T)|[0, T]` in `D[0, T]` for every `T ≥ 0`. -/
theorem tendsto_endTaperRestrict_of_tendsto {ι : Type*} {l : Filter ι}
    {z : ι → SkorokhodHalfLine B} {w : SkorokhodHalfLine B} (h : Tendsto z l (𝓝 w)) {T : ℝ}
    (hT : 0 ≤ T) :
    Tendsto (fun i => endTaperRestrict T (z i)) l (𝓝 (endTaperRestrict T w)) :=
  ((continuous_endTaperRestrict hT).tendsto w).comp h

/-- **Lemma 1.14.12, (iv) ⇒ (i)** (p. 93): if `(zα g_T)|[0, T] → (z g_T)|[0, T]` in `D[0, T]`
for every `T` in a family of times that is unbounded above, then `zα → z` in `D[0, ∞)`, along
any countably generated filter. At a continuity time `S > 0` of `z`, a time `T ≥ S + 1` of the
family is chosen: `z g_T = z` on `[0, S]`, and the restriction from `[0, T]` to `[0, S]` is
continuous at `z g_T` (Problem 1.14.18). The book takes a sequence `1 ≤ Tᵢ ↑ ∞`. -/
theorem tendsto_of_tendsto_endTaperRestrict {ι κ : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {z : ι → SkorokhodHalfLine B} {w : SkorokhodHalfLine B}
    {T : κ → ℝ} (hT : ∀ S : ℝ, ∃ i, S ≤ T i)
    (h : ∀ i, Tendsto (fun j => endTaperRestrict (T i) (z j)) l
      (𝓝 (endTaperRestrict (T i) w))) :
    Tendsto z l (𝓝 w) := by
  refine tendsto_of_tendsto_skorokhodEDist_restrictIcc fun S hS hc => ?_
  obtain ⟨i, hi⟩ := hT (S + 1)
  have hlim := h i
  rw [tendsto_iff_edist_tendsto_0] at hlim
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδT⟩ := exists_pos_forall_skorokhodEDist_restrictIcc_lt hS.le
    (continuousAt_taperPath (T i + 1) hc) hε
  filter_upwards [(tendsto_order.1 hlim).2 δ hδ] with j hj
  have := hδT (T i) (by linarith) (taperPath (T i + 1) (z j)) hj
  rw [restrictIcc_taperPath_of_le (by linarith), restrictIcc_taperPath_of_le (by linarith)]
    at this
  exact this.le

/-- **Lemma 1.14.12, (i) ⇔ (iv)** (p. 93): for a family of times `Tᵢ ≥ 0` that is unbounded
above (the book: a sequence `1 ≤ Tᵢ ↑ ∞`), `zₙ → z` in `D[0, ∞)` if and only if
`(zₙ g_{Tᵢ})|[0, Tᵢ] → (z g_{Tᵢ})|[0, Tᵢ]` in `D[0, Tᵢ]` for every `i`; along any countably
generated filter (the book: sequences). -/
theorem tendsto_iff_endTaperRestrict {ι κ : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {z : ι → SkorokhodHalfLine B} {w : SkorokhodHalfLine B} {T : κ → ℝ} (hT0 : ∀ i, 0 ≤ T i)
    (hT : ∀ S : ℝ, ∃ i, S ≤ T i) :
    Tendsto z l (𝓝 w) ↔ ∀ i, Tendsto (fun j => endTaperRestrict (T i) (z j)) l
      (𝓝 (endTaperRestrict (T i) w)) :=
  ⟨fun h i => tendsto_endTaperRestrict_of_tendsto h (hT0 i),
    tendsto_of_tendsto_endTaperRestrict hT⟩

/-- **Lemma 1.14.12 (iv), "and then for every `T ≥ 1`"** (p. 93): `zₙ → z` in `D[0, ∞)` if and
only if `(zₙ g_T)|[0, T] → (z g_T)|[0, T]` in `D[0, T]` for every `T ≥ 0` (the book: `T ≥ 1`).
-/
theorem tendsto_iff_forall_endTaperRestrict {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {z : ι → SkorokhodHalfLine B} {w : SkorokhodHalfLine B} :
    Tendsto z l (𝓝 w) ↔ ∀ T : ℝ, 0 ≤ T → Tendsto (fun j => endTaperRestrict T (z j)) l
      (𝓝 (endTaperRestrict T w)) := by
  refine ⟨fun h T hT => tendsto_endTaperRestrict_of_tendsto h hT, fun h => ?_⟩
  exact tendsto_of_tendsto_endTaperRestrict (T := fun T : Ici (0 : ℝ) => (T : ℝ))
    (fun S => ⟨⟨max S 0, mem_Ici.2 (le_max_right _ _)⟩, le_max_left _ _⟩) fun i => h i i.2

end SkorokhodHalfLine

/-- **Non-vacuity of Lemma 1.14.12 (iv)** (`SkorokhodHalfLine.tendsto_iff_endTaperRestrict`):
the tapered restrictions `(1{1 + 1/(n + 1) ≤ ·} g_T)|[0, T]` of the moving jumps converge in
`D[0, T]`, for every `T ≥ 0`, to the tapered restriction of `1{1 ≤ ·}`, and conversely the
convergence at the times `Tᵢ = i` gives back the convergence of the jumps in `D[0, ∞)`. -/
example : (∀ T : ℝ, 0 ≤ T → Tendsto (fun n : ℕ => SkorokhodHalfLine.endTaperRestrict T
      (halfLineJump (1 + 1 / (n + 1)))) atTop
      (𝓝 (SkorokhodHalfLine.endTaperRestrict T (halfLineJump 1)))) ∧
    Tendsto (fun n : ℕ => halfLineJump (1 + 1 / (n + 1))) atTop (𝓝 (halfLineJump 1)) := by
  have h := SkorokhodHalfLine.tendsto_iff_endTaperRestrict (l := atTop)
    (z := fun n : ℕ => halfLineJump (1 + 1 / (n + 1))) (w := halfLineJump 1)
    (T := fun i : ℕ => (i : ℝ)) (fun i => Nat.cast_nonneg i)
    (fun S => ⟨⌈S⌉₊, Nat.le_ceil S⟩)
  exact ⟨fun T hT => SkorokhodHalfLine.tendsto_endTaperRestrict_of_tendsto tendsto_halfLineJump hT,
    h.2 (h.1 tendsto_halfLineJump)⟩

end Taper

/-! ### Problems 1.14.12 and 1.14.13 -/

section Modulus

variable {E : Type*} [PseudoMetricSpace E]

/-- The block oscillation over the one-point partition `{0}` vanishes (it has no blocks). -/
theorem halfLineBlockOsc_singleton_zero (z : ℝ≥0 → E) : halfLineBlockOsc z {0} = 0 := by
  refine le_antisymm (iSup₂_le fun p hp => iSup₂_le fun t ht => ?_) zero_le
  obtain ⟨q, hq, htq⟩ := ht.2.2
  rw [Finset.mem_singleton] at hq
  exact absurd (hq ▸ htq) (not_lt.2 zero_le)

/-- For `T ≤ 0` the infinite-time modulus vanishes: `{0}` is a partition. -/
theorem halfLineModulus_of_nonpos (z : ℝ≥0 → E) {T : ℝ} (hT : T ≤ 0) (δ : ℝ) :
    halfLineModulus z T δ = 0 := by
  refine le_antisymm ((halfLineModulus_le (P := {0}) ⟨Finset.mem_singleton_self 0,
    ⟨0, Finset.mem_singleton_self 0, by simpa using hT⟩, fun p hp q hq _ _ => ?_,
    fun p hp q hq hpq => ?_⟩).trans (halfLineBlockOsc_singleton_zero z).le) zero_le
  · rw [Finset.mem_singleton] at hp hq; rw [hp, hq]
  · rw [Finset.mem_singleton] at hp hq; rw [hp, hq] at hpq; exact absurd hpq (lt_irrefl _)

/-- **Problem 1.14.12** (p. 109): the infinite-time modulus is at most the Skorokhod modulus of
the restriction to `[0, T]`, `w'_{∞, T}(z, δ) ≤ w'_T(z|[0, T], δ)`, for every function `z` on
`[0, ∞)` (the book: cadlag `z`, `T, δ > 0`) and all real `T, δ`. A partition of `[0, T]` with
spacings bigger than `δ` is a partition for `w'_{∞, T}` (its last point is `T`), with the same
blocks except the degenerate last one. -/
theorem halfLineModulus_le_skorokhodModulus_restrictIcc (z : ℝ≥0 → E) (T δ : ℝ) :
    halfLineModulus z T δ ≤ skorokhodModulus (restrictIcc z T) δ := by
  classical
  rcases lt_or_ge T 0 with hT | hT
  · rw [halfLineModulus_of_nonpos z hT.le]; exact zero_le
  refine le_iInf₂ fun Q hQ => ?_
  obtain ⟨hQ1, hQ2, hQ3⟩ := hQ
  set P : Finset ℝ≥0 := Q.image (iccToNNReal T) with hPdef
  have hcoe : ∀ q : Icc (0 : ℝ) T, ((iccToNNReal T q : ℝ≥0) : ℝ) = q := fun _ => rfl
  have hP : IsHalfLinePartition T δ P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨p, hp, hp0⟩ := hQ1 ⟨0, le_rfl, hT⟩
      refine Finset.mem_image.2 ⟨p, hp, ?_⟩
      have : (p : ℝ) = 0 := le_antisymm (Subtype.coe_le_coe.2 hp0) p.2.1
      exact NNReal.eq (by rw [hcoe, this]; rfl)
    · obtain ⟨p, hp, hpT⟩ := hQ2 ⟨T, hT, le_rfl⟩
      exact ⟨_, Finset.mem_image_of_mem _ hp, by rw [hcoe]; exact Subtype.coe_le_coe.2 hpT⟩
    · intro p hp q hq hTp hTq
      obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hq
      rw [hcoe] at hTp hTq
      exact NNReal.eq (by rw [hcoe, hcoe, le_antisymm p'.2.2 hTp, le_antisymm q'.2.2 hTq])
    · intro p hp q hq hpq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      have hpq' : p' < q' := by
        rw [← Subtype.coe_lt_coe, ← hcoe, ← hcoe]; exact hpq
      have := hQ3 p' hp' q' hq' hpq'
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by
        rw [sub_neg]; exact Subtype.coe_lt_coe.2 hpq')] at this
      rw [hcoe, hcoe]; linarith
  refine (halfLineModulus_le hP).trans (iSup₂_le fun p hp => iSup₂_le fun t ht => ?_)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨ht1, ht2, r, hr, htr⟩ := ht
  obtain ⟨r', -, rfl⟩ := Finset.mem_image.1 hr
  have htT : (t : ℝ) ≤ T := (NNReal.coe_lt_coe.2 htr).le.trans r'.2.2
  set s : Icc (0 : ℝ) T := ⟨t, t.2, htT⟩
  have hblock : q ≤ s ∧ ∀ q' ∈ Q, q < q' → s < q' := by
    refine ⟨Subtype.coe_le_coe.1 (NNReal.coe_le_coe.2 ht1), fun q' hq' hqq' => ?_⟩
    have := ht2 _ (Finset.mem_image_of_mem _ hq') (by
      rw [← NNReal.coe_lt_coe, hcoe, hcoe]; exact Subtype.coe_lt_coe.2 hqq')
    exact Subtype.coe_lt_coe.1 (NNReal.coe_lt_coe.2 this)
  exact le_iSup₂_of_le (f := fun p (_ : p ∈ Q) => ⨆ (t : Icc (0 : ℝ) T)
    (_ : p ≤ t ∧ ∀ q ∈ Q, p < q → t < q), edist (restrictIcc z T t) (restrictIcc z T p)) q hq
    (le_iSup₂_of_le (f := fun (t : Icc (0 : ℝ) T)
      (_ : q ≤ t ∧ ∀ q' ∈ Q, q < q' → t < q') => edist (restrictIcc z T t) (restrictIcc z T q))
      s hblock le_rfl)

/-- **Problem 1.14.13 (i)** (p. 110): `w'_{∞, T}(z, δ) → 0` as `δ ↓ 0`, for every cadlag `z` on
`[0, ∞)` and every real `T`, from Problem 1.14.12 and Problem 1.14.11 (i) on `[0, T]`. -/
theorem tendsto_halfLineModulus {z : ℝ≥0 → E} (hz : IsCadlag z) (T : ℝ) :
    Tendsto (halfLineModulus z T) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_ge T 0 with hT | hT
  · have h0 : halfLineModulus z T = fun _ => 0 := funext (halfLineModulus_of_nonpos z hT.le)
    rw [h0]; exact tendsto_const_nhds
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (IsCadlag.tendsto_skorokhodModulus (isCadlag_restrictIcc hz T)) (fun _ => zero_le)
    fun δ => halfLineModulus_le_skorokhodModulus_restrictIcc z T δ

end Modulus

/-- **The counterexample in the hint to Problem 1.14.13 fails** (p. 110). The hint asserts
`w'_{∞, T}(1[T − 1/n, ∞), δ) = 1` for every `n`. In fact, for `0 ≤ δ < T`, the infinite-time
modulus of the jump `1[T − 1/(n + 1), ∞)` vanishes for all large `n`: once `δ < T − 1/(n + 1)`,
the partition `{0, T − 1/(n + 1), t}` with `t ≥ T` has constant blocks
(`halfLineModulus_halfLineJump_eq_zero`). -/
theorem eventually_halfLineModulus_halfLineJump_eq_zero {T δ : ℝ} (hδ : 0 ≤ δ) (hδT : δ < T) :
    ∀ᶠ n : ℕ in atTop,
      halfLineModulus (halfLineJump (Real.toNNReal (T - 1 / ((n : ℝ) + 1)))) T δ = 0 := by
  have hlim : Tendsto (fun n : ℕ => T - 1 / ((n : ℝ) + 1)) atTop (𝓝 (T - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hδT)] with n hn
  refine halfLineModulus_halfLineJump_eq_zero hδ ?_ hδT
  rw [Real.coe_toNNReal _ (hδ.trans hn.le)]
  exact hn

/-! ### Problem 1.14.20 on `D[0, ∞)` -/

section Origin

variable {E : Type*} [MetricSpace E]

namespace SkorokhodHalfLine

/-- **Problem 1.14.20** (p. 111) for `D[0, ∞)`, uniform form: if `zₙ → z` in `D[0, ∞)`, then for
every `ε > 0` there is `η > 0` with `d(zₙ(t), z(0)) < ε` for all `t ≤ η` and all large `n`.
Through time changes `λₙ → id` with `zₙ ∘ λₙ → z` uniformly on `[0, 1]` (Lemma 1.14.12 (iii)):
`zₙ(t) = (zₙ ∘ λₙ)(λₙ⁻¹(t))` and `λₙ⁻¹(t)` is uniformly close to `t`. -/
theorem exists_forall_dist_apply_lt_of_tendsto {z : ℕ → SkorokhodHalfLine E}
    {w : SkorokhodHalfLine E} (h : Tendsto z atTop (𝓝 w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ η → dist (z n t) (w 0) < ε := by
  obtain ⟨φ, hφ, hz⟩ := exists_timeChange_of_tendsto_skorokhodHalfLine h
  obtain ⟨η₀, hη₀, hw⟩ := Metric.continuousAt_iff.1
    (IsCadlag.continuousAt_zero_nnreal w.isCadlag) (ε / 2) (half_pos hε)
  set η : ℝ := min (η₀ / 2) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (half_pos hη₀) one_half_pos
  refine ⟨η, hη, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 hφ η hη,
    Metric.tendstoUniformlyOn_iff.1 (hz 1) (ε / 2) (half_pos hε)] with n hn1 hn2 t ht
  set s : ℝ≥0 := (φ n).symm t with hs
  have hφs : φ n s = t := (φ n).apply_symm_apply t
  have hst : dist s t < η := by have := hn1 s; rwa [hφs] at this
  have hs_le : (s : ℝ) < 2 * η := by
    rw [NNReal.dist_eq] at hst
    have := (abs_lt.1 hst).2
    linarith
  have hs1 : s ∈ Iic (1 : ℝ≥0) := by
    rw [mem_Iic, ← NNReal.coe_le_coe, NNReal.coe_one]
    have : η ≤ 1 / 2 := min_le_right _ _
    linarith
  have hs0 : dist s 0 < η₀ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
    have : η ≤ η₀ / 2 := min_le_left _ _
    linarith
  have h1 := hn2 s hs1
  rw [hφs] at h1
  calc dist (z n t) (w 0) ≤ dist (z n t) (w s) + dist (w s) (w 0) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h1) (hw hs0)
    _ = ε := add_halves ε

/-- **Problem 1.14.20** (p. 111) for `D[0, ∞)`: if `zₙ → z` in `D[0, ∞)` and `tₙ → 0`, then
`zₙ(tₙ) → z(0)`. -/
theorem tendsto_apply_of_tendsto_of_tendsto_zero {z : ℕ → SkorokhodHalfLine E}
    {w : SkorokhodHalfLine E}
    (h : Tendsto z atTop (𝓝 w)) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => z n (t n)) atTop (𝓝 (w 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hev⟩ := exists_forall_dist_apply_lt_of_tendsto h hε
  have ht' : ∀ᶠ n in atTop, ((t n : ℝ≥0) : ℝ) ≤ η := by
    have := (NNReal.continuous_coe.tendsto 0).comp ht
    rw [NNReal.coe_zero] at this
    exact this.eventually (ge_mem_nhds hη)
  filter_upwards [hev, ht'] with n hn hn' using hn (t n) hn'

/-- **Problem 1.14.20, second statement** (p. 111) for `D[0, ∞)`: if `zₙ → z` in `D[0, ∞)` and
`δₙ → 0`, then `sup_{0 ≤ t < δₙ} d(zₙ(t), zₙ(0)) → 0`, in the form: for every `ε > 0`, eventually
`d(zₙ(t), zₙ(0)) < ε` for all `t < δₙ`. -/
theorem eventually_forall_dist_apply_zero_lt_of_tendsto {z : ℕ → SkorokhodHalfLine E}
    {w : SkorokhodHalfLine E} (h : Tendsto z atTop (𝓝 w)) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) < δ n → dist (z n t) (z n 0) < ε := by
  obtain ⟨η, hη, hev⟩ := exists_forall_dist_apply_lt_of_tendsto h (half_pos hε)
  filter_upwards [hev, hδ.eventually (gt_mem_nhds hη)] with n hn hδn t ht
  calc dist (z n t) (z n 0) ≤ dist (z n t) (w 0) + dist (z n 0) (w 0) :=
        dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hn t (ht.trans hδn).le) (hn 0 (by simpa using hη.le))
    _ = ε := add_halves ε

end SkorokhodHalfLine

/-- **Non-vacuity of Problem 1.14.20**
(`SkorokhodHalfLine.tendsto_apply_of_tendsto_of_tendsto_zero`): the
moving jumps `1{1 + 1/(n + 1) ≤ ·}` converge in `D[0, ∞)`, and their values at `1/(n + 1) → 0`
converge to the value `0` of the limit at `0`. -/
example : Tendsto (fun n : ℕ => halfLineJump (1 + 1 / (n + 1)) (1 / (n + 1))) atTop (𝓝 0) := by
  have h := SkorokhodHalfLine.tendsto_apply_of_tendsto_of_tendsto_zero tendsto_halfLineJump
    (t := fun n : ℕ => (1 / (n + 1) : ℝ≥0)) (by
      rw [← NNReal.tendsto_coe]
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine this.congr fun n => ?_
      push_cast; rfl)
  have h0 : halfLineJump 1 0 = 0 := by simp [halfLineJump_apply]
  rwa [h0] at h

end Origin

/-! ### Theorem 1.14.25: a counterexample -/

section CountingCounterexample

/-- The Borel σ-field on `D[0, ∞)` with real values, a local instance for this file. -/
private noncomputable abbrev measurableSpaceHalfLineCounting :
    MeasurableSpace (SkorokhodHalfLine ℝ) := borel _

attribute [local instance] measurableSpaceHalfLineCounting

private theorem borelSpaceHalfLineCounting : BorelSpace (SkorokhodHalfLine ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceHalfLineCounting

/-- The constant path `t ↦ c` in `D[0, ∞)`. -/
noncomputable def halfLineConst (c : ℝ) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun _ => c) continuous_const.isCadlag

/-- **A counting path**: nondecreasing, with values in `ℕ`, and `z(t) − z(s) ≤ 1` whenever `z`
equals `z(s)` on `(s, t)`. For an integer-valued nondecreasing cadlag path the left limit at `t`
is attained on some `(s, t)`, so the last condition says that every jump has size at most `1`
(the paths of Theorem 1.14.25 "increase only by jumps of size `1`"). -/
def IsCountingPath (z : SkorokhodHalfLine ℝ) : Prop :=
  Monotone (z : ℝ≥0 → ℝ) ∧ (∀ t, ∃ m : ℕ, z t = m) ∧
    ∀ s t : ℝ≥0, s ≤ t → (∀ u, s < u → u < t → z u = z s) → z t - z s ≤ 1

theorem halfLineJump_isCountingPath (b : ℝ≥0) : IsCountingPath (halfLineJump b) := by
  refine ⟨fun s t hst => ?_, fun t => ?_, fun s t _ _ => ?_⟩
  · simp only [halfLineJump_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans hst) h2
    · norm_num
    · exact le_rfl
  · simp only [halfLineJump_apply]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · simp only [halfLineJump_apply]
    split_ifs <;> norm_num

theorem halfLineConst_one_isCountingPath : IsCountingPath (halfLineConst 1) :=
  ⟨fun _ _ _ => le_rfl, fun _ => ⟨1, by simp [halfLineConst]⟩, fun s t _ _ => by
    simp [halfLineConst]⟩

/-- The marginals of `1[1/(n + 1), ∞)` at times in `(0, ∞)` converge to those of the constant
path `1`: they are eventually equal. -/
theorem weakConv_marginals_halfLineJump_inv (k : ℕ) (t : Fin k → ℝ≥0) (ht : ∀ j, 0 < t j) :
    WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) j => halfLineJump (1 / ((n : ℝ≥0) + 1)) (t j)) atTop
      (Measure.dirac fun j => halfLineConst 1 (t j)) := by
  refine (weakConv_dirac_iff _).2 fun ε hε => tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, ∀ j, 1 / ((n : ℝ≥0) + 1) ≤ t j := by
    refine eventually_all.2 fun j => ?_
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n => ?_
      push_cast; rfl
    exact hlim.eventually (ge_mem_nhds (ht j))
  filter_upwards [hev] with n hn
  refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
  have heq : (fun j => halfLineJump (1 / ((n : ℝ≥0) + 1)) (t j)) =
      fun j => halfLineConst 1 (t j) := by
    funext j
    simp only [halfLineJump_apply, hn j, ↓reduceIte]
    rfl
  simp only [mem_ofPred_eq, heq, dist_self] at hω
  exact absurd hω (not_lt.2 hε.le)

/-- **Counterexample to Theorem 1.14.25** (p. 102): the counting paths `1[1/(n + 1), ∞)` (on a
one-point probability space) do not converge weakly in `D[0, ∞)` to the constant counting path
`1`, although their marginals at all times of the dense set `(0, ∞)` converge
(`weakConv_marginals_halfLineJump_inv`). -/
theorem not_weakConv_halfLineJump_inv :
    ¬ WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) => halfLineJump (1 / ((n : ℝ≥0) + 1))) atTop
      (Measure.dirac (halfLineConst 1)) := by
  intro h
  have hp := (weakConv_dirac_iff _).1 h
  have hlim : Tendsto (fun n : ℕ => halfLineJump (1 / ((n : ℝ≥0) + 1))) atTop
      (𝓝 (halfLineConst 1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.1 (hp (ε / 2) (half_pos hε))).2 1 one_pos] with n hn
    by_contra hc
    have : {ω : Unit | ε / 2 < dist (halfLineJump (1 / ((n : ℝ≥0) + 1))) (halfLineConst 1)} =
        univ := eq_univ_of_forall fun _ => by
      simp only [mem_ofPred_eq]; linarith [not_lt.1 hc]
    rw [this, measure_univ] at hn
    exact lt_irrefl _ hn
  have h0 := SkorokhodHalfLine.tendsto_apply_of_tendsto_of_tendsto_zero hlim (t := fun _ => 0)
    tendsto_const_nhds
  have hval : ∀ n : ℕ, halfLineJump (1 / ((n : ℝ≥0) + 1)) 0 = 0 := fun n => by
    simp [halfLineJump_apply]
  simp only [hval] at h0
  have h1 : halfLineConst 1 0 = 1 := rfl
  rw [h1] at h0
  exact one_ne_zero (tendsto_nhds_unique h0 tendsto_const_nhds)

/-- **Counterexample to Theorem 1.14.25** (p. 102), in the form of the book's statement: the
paths `Xₙ = 1[1/(n + 1), ∞)` and `X ≡ 1` are counting paths, the set `(0, ∞)` is dense in
`[0, ∞)`, the marginals `(Xₙ(t₁), …, Xₙ(t_k))` converge weakly to `(X(t₁), …, X(t_k))` for all
`tᵢ ∈ (0, ∞)`, and yet `Xₙ` does not converge weakly to `X` in `D[0, ∞)`. -/
theorem counting_marginals_Ioi_and_not_weakConv_halfLineJump_inv :
    (∀ n : ℕ, IsCountingPath (halfLineJump (1 / ((n : ℝ≥0) + 1)))) ∧
    IsCountingPath (halfLineConst 1) ∧ Dense (Ioi (0 : ℝ≥0)) ∧
    (∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ∈ Ioi 0) →
      WeakConv (fun _ : ℕ => Measure.dirac ())
        (fun (n : ℕ) (_ : Unit) j => halfLineJump (1 / ((n : ℝ≥0) + 1)) (t j)) atTop
        (Measure.dirac fun j => halfLineConst 1 (t j))) ∧
    ¬ WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) => halfLineJump (1 / ((n : ℝ≥0) + 1))) atTop
      (Measure.dirac (halfLineConst 1)) := by
  refine ⟨fun n => halfLineJump_isCountingPath _, halfLineConst_one_isCountingPath, ?_,
    fun k t ht => weakConv_marginals_halfLineJump_inv k t ht, not_weakConv_halfLineJump_inv⟩
  rw [dense_iff_closure_eq, closure_Ioi' ⟨1, one_pos⟩]
  exact eq_univ_of_forall fun x => mem_Ici.2 zero_le

end CountingCounterexample

/-! ### Problem 1.14.16 -/

section EndPoints

/-- **The start of the path is controlled by the modulus** (the hint to Problem 1.14.16,
p. 111): for a path `z` on `[a, b]` and real `δ`, if `w'(z, δ) < η` then `d(z(a + δ), z(a)) < η`,
since `[a, a + δ]` lies in the first block of a partition of mesh width bigger than `δ`. -/
theorem dist_start_lt_of_skorokhodModulus_lt {a b : ℝ} {E : Type*} [PseudoMetricSpace E]
    (hab : a < b) {z : Icc a b → E} {δ η : ℝ} (h : skorokhodModulus z δ < ENNReal.ofReal η) :
    dist (z (projIcc a b hab.le (a + δ))) (z ⟨a, left_mem_Icc.2 hab.le⟩) < η := by
  classical
  rcases lt_or_ge δ 0 with hneg | hδ
  · have hη : 0 < η := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le h)
    rw [projIcc_of_le_left hab.le (by linarith), dist_self]
    exact hη
  unfold skorokhodModulus at h
  obtain ⟨P, h'⟩ := iInf_lt_iff.1 h
  obtain ⟨hP, hlt⟩ := iInf_lt_iff.1 h'
  set A : Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩ with hA
  set B : Icc a b := ⟨b, right_mem_Icc.2 hab.le⟩ with hB
  have hAP : A ∈ P := by
    obtain ⟨r, hr, hrA⟩ := hP.1 A
    have : r = A := le_antisymm hrA (show a ≤ (r : ℝ) from r.2.1)
    rwa [this] at hr
  have hBP : B ∈ P := by
    obtain ⟨r, hr, hBr⟩ := hP.2.1 B
    have : r = B := le_antisymm (show (r : ℝ) ≤ b from r.2.2) hBr
    rwa [this] at hr
  have hgap : ∀ r ∈ P, A < r → a + δ < r := by
    intro r hr hAr
    have := hP.2.2 A hAP r hr hAr
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hAr.le))] at this
    show a + δ < (r : ℝ)
    simp only [hA] at this
    linarith
  have hδb : a + δ < b := hgap B hBP (show a < b from hab)
  have hmem : a + δ ∈ Icc a b := ⟨by linarith, hδb.le⟩
  have hproj : projIcc a b hab.le (a + δ) = ⟨a + δ, hmem⟩ := projIcc_of_mem hab.le hmem
  rw [hproj]
  have hblock : A ≤ (⟨a + δ, hmem⟩ : Icc a b) ∧
      ∀ r ∈ P, A < r → (⟨a + δ, hmem⟩ : Icc a b) < r :=
    ⟨Subtype.coe_le_coe.1 (show a ≤ a + δ by linarith), fun r hr hAr =>
      Subtype.coe_lt_coe.1 (hgap r hr hAr)⟩
  exact edist_lt_ofReal.1 (lt_of_le_of_lt (le_iSup₂_of_le A hAP
    (le_iSup₂ (f := fun (t : Icc a b) (_ : A ≤ t ∧ ∀ q ∈ P, A < q → t < q) =>
      edist (z t) (z A)) _ hblock)) hlt)

variable {a b : ℝ} {E : Type*} [MetricSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodSpace (Icc a b) E}

/-- **Problem 1.14.16** (p. 111): conditions (i) and (ii) of Theorem 1.14.8 are necessary for
asymptotic tightness. If `Xₙ` is asymptotically tight in `D[a, b]` (the book: `D[0, 1]`), with
values in a complete metric space (the book: `ℝ`), then `Xₙ(t)` is asymptotically tight for
every `t` (the book's (i) asks for a dense set containing `b`), and `Xₙ(a + δₙ) − Xₙ(a) → 0` and
`Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability for every `δₙ ↓ 0` (the first for every
`δₙ ≥ 0` with `δₙ → 0`). As in the book's hint, both increments are bounded by the modulus
`w'(Xₙ, δₙ)`, which tends to zero in outer probability. The maps are arbitrary. -/
theorem AsymptoticallyTight.skorokhodSpace_endPoints [CompleteSpace E] (hab : a < b)
    (h : AsymptoticallyTight μ X atTop) :
    (∀ t, AsymptoticallyTight μ (fun n ω => X n ω t) atTop) ∧
    (∀ ε > 0, ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (a + δ n)))
        (X n ω ⟨a, left_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0)) := by
  refine ⟨fun t => h.apply_skorokhodSpace t, fun ε hε δ hδ => ?_,
    fun ε hε δ hδ0 hδa hδ => tendsto_measure_dist_leftLim_of_skorokhodModulus hab
      (fun ε hε δ _ _ hδ => tendsto_measure_skorokhodModulus_of_asymptoticallyTight hab h hε hδ)
      hε hδ0 hδa hδ⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_skorokhodModulus_of_asymptoticallyTight hab h (half_pos hε) hδ)
    (fun n => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hle
  have := dist_start_lt_of_skorokhodModulus_lt hab (lt_of_le_of_lt (not_lt.1 hle)
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)))
  exact absurd hω (not_lt.2 this.le)

/-- **Non-vacuity of Problem 1.14.16** (`AsymptoticallyTight.skorokhodSpace_endPoints`): a
constant sequence in `D[0, 1]` is asymptotically tight, so its increments at the end points
tend to zero (here they are deterministic). -/
example (z : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => Measure.dirac () {_ω : Unit | (1 : ℝ) <
      dist (z (projIcc 0 1 zero_le_one (0 + δ n))) (z ⟨0, left_mem_Icc.2 zero_le_one⟩)})
      atTop (𝓝 0) :=
  ((asymptoticallyTight_const (μ := fun _ : ℕ => Measure.dirac ()) (l := atTop) z
    ).skorokhodSpace_endPoints zero_lt_one).2.1 1 one_pos δ hδ

end EndPoints

end EmpiricalProcess
