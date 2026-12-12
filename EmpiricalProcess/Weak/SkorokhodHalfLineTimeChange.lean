/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLinePolish

/-!
# Lemma 1.14.12 (iii) and Problem 1.14.18 on `D[0, ∞)`

van der Vaart and Wellner (2023), §1.14.2, pp. 93–94: **Lemma 1.14.12, (i) ⇔ (iii)**:
`zₙ → z` in `D[0, ∞)` if and only if there are strictly increasing bijections `λₙ` of `[0, ∞)`
with `λₙ → id` uniformly on `[0, ∞)` and `zₙ ∘ λₙ → z` uniformly on compacta; and the "only if"
half of **Problem 1.14.18** (p. 111): the restriction `z ↦ z|[0, T]` is continuous at `z` only if
`z` is continuous at `T`.

## Main declarations

* `tendsto_skorokhodEDist_restrictIcc_of_timeChange`: under (iii), `zₙ|[0, T] → z|[0, T]` in
  `D[0, T]` at every continuity point `T > 0` of `z` (the device of p. 94, in the proof of
  (iii) ⇒ (iv): the time change is followed up to a point just below `T` and then glued
  linearly to `T`).
* `tendsto_skorokhodHalfLine_of_timeChange`: **(iii) ⇒ (i)**, along any countably generated
  filter.
* `extendTimeChange`: a time change of `[0, T]` continued by the identity, a time change of
  `[0, ∞)`.
* `exists_timeChange_of_tendsto_skorokhodHalfLine`: **(i) ⇒ (iii)** for sequences;
  `tendsto_skorokhodHalfLine_iff_exists_timeChange`: **Lemma 1.14.12, (i) ⇔ (iii)**.
* `continuousAt_of_continuousAt_restrict`: the "only if" half of **Problem 1.14.18**;
  `continuousAt_restrict_iff`: the problem as an equivalence, for the restrictions of paths on
  `[0, ∞)`.
* Non-vacuity: the moving jumps `1{1 + 1/(n + 1) ≤ ·}` satisfy (iii); the jump `1{1 ≤ ·}` has a
  discontinuous restriction to `[0, 1]`.

## Conventions and deviations

* Values in a metric space (the book: `ℝ`). A strictly increasing bijection of `[0, ∞)` is an
  order isomorphism `ℝ≥0 ≃o ℝ≥0`; "uniformly on compacta" is uniform convergence on every
  `[0, u]`.
* (iii) ⇒ (i) is proved directly through (ii) (Lemma 1.14.12 (ii) ⇒ (i),
  `tendsto_of_tendsto_skorokhodEDist_restrictIcc`); (i) ⇒ (iii) is proved from (i) ⇒ (ii) at
  continuity times `Tₖ ∈ [k, k + 1]` and a diagonal choice `kₙ → ∞`, continuing the time
  changes of `[0, T_{kₙ}]` by the identity. The book's proof goes through the discrepancies
  `d'_u` instead.
* Problem 1.14.18 is stated in the book for the restriction `D[0, T] → D[0, S]`, `S < T`; here
  for `D[0, ∞) → D[0, T]` (the restriction of paths on `[0, ∞)`, as for the "if" half,
  `continuousAt_restrict`). The proof follows a variant of the book's hint: `zₙ = z ∘ λₙ` with
  `λₙ(T) ↑ T` converges to `z` by (iii) ⇒ (i), while `zₙ(T) → z(T−)`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric
open scoped ENNReal NNReal

variable {E : Type*} [MetricSpace E]

/-! ### (iii) ⇒ (i) -/

section TimeChangeToConvergence

private theorem orderIso_nnreal_zero (φ : ℝ≥0 ≃o ℝ≥0) : φ 0 = 0 := by
  have := φ.map_bot
  rwa [bot_eq_zero] at this

/-- **Lemma 1.14.12, (iii) ⇒ (ii)** (p. 93): if `λα` are strictly increasing bijections of
`[0, ∞)` with `λα → id` uniformly and `zα ∘ λα → z` uniformly on every `[0, u]`, then
`d_T(zα|[0, T], z|[0, T]) → 0` at every continuity point `T > 0` of `z`. As on p. 94, the time
change `λα` is followed up to `T − η` and then glued linearly to `(T, T)`. -/
theorem tendsto_skorokhodEDist_restrictIcc_of_timeChange {ι : Type*} {l : Filter ι}
    {z : ι → SkorokhodHalfLine E} {w : SkorokhodHalfLine E} (φ : ι → ℝ≥0 ≃o ℝ≥0)
    (hφ : TendstoUniformly (fun i => ⇑(φ i)) id l)
    (hz : ∀ u : ℝ≥0, TendstoUniformlyOn (fun i t => z i (φ i t)) (fun t => w t) l (Iic u))
    {T : ℝ} (hT : 0 < T) (hc : ContinuousAt w (Real.toNNReal T)) :
    Tendsto (fun i => skorokhodEDist (restrictIcc (z i) T) (restrictIcc w T)) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' h), ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (half_pos (ENNReal.toReal_pos hε.ne' h)).le h]
      exact half_lt_self (ENNReal.toReal_pos hε.ne' h)
  obtain ⟨ρ, hρ, hρz⟩ := Metric.continuousAt_iff.1 hc (r / 4) (by positivity)
  have hzρ : ∀ s : ℝ, 0 ≤ s → |s - T| < ρ → dist (w (Real.toNNReal s))
      (w (Real.toNNReal T)) < r / 4 := by
    intro s hs hsu
    refine hρz ?_
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hT.le]
    exact hsu
  set η := min ρ T / 2 with hη
  have hη0 : 0 < η := by positivity
  have hηρ : η < ρ := by rw [hη]; linarith [min_le_left ρ T]
  have hηT : 2 * η ≤ T := by rw [hη]; linarith [min_le_right ρ T]
  set δr := min (η / 2) (r / 4) with hδr
  have hδr0 : 0 < δr := by positivity
  have hδη : δr ≤ η / 2 := min_le_left _ _
  have hδr4 : δr ≤ r / 4 := min_le_right _ _
  have e1 := Metric.tendstoUniformly_iff.1 hφ δr hδr0
  have e2 := Metric.tendstoUniformlyOn_iff.1 (hz (Real.toNNReal (2 * T))) δr hδr0
  filter_upwards [e1, e2] with i h1 h2
  refine le_of_lt ?_
  have hφt' : ∀ s : ℝ≥0, |(φ i s : ℝ) - s| < δr := fun s => by
    have := h1 s
    rwa [NNReal.dist_eq, abs_sub_comm] at this
  have hφf' : ∀ s : ℝ≥0, (s : ℝ) ≤ 2 * T → dist (z i (φ i s)) (w s) < δr := fun s hs => by
    rw [dist_comm]
    refine h2 s ?_
    rw [mem_Iic, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    exact hs
  set h : ℝ → ℝ := fun t => (φ i (Real.toNNReal t) : ℝ) with hhdef
  have hc' : Continuous h :=
    NNReal.continuous_coe.comp ((φ i).continuous.comp continuous_real_toNNReal)
  set a := T - η with hadef
  have ha0 : 0 ≤ a := by linarith
  have haT : a < T := by linarith
  have hm : StrictMonoOn h (Icc 0 a) := fun s hs t ht hst => by
    show (φ i (Real.toNNReal s) : ℝ) < φ i (Real.toNNReal t)
    exact NNReal.coe_lt_coe.2 ((φ i).strictMono
      ((Real.toNNReal_lt_toNNReal_iff_of_nonneg hs.1).2 hst))
  have h0 : h 0 = 0 := by
    simp only [hhdef, Real.toNNReal_zero, orderIso_nnreal_zero, NNReal.coe_zero]
  have hha' : |h a - a| < δr := by
    have := hφt' (Real.toNNReal a)
    rwa [Real.coe_toNNReal _ ha0] at this
  have hha : h a < T := by
    rw [abs_lt] at hha'
    linarith [hha'.2]
  set ψ := glueTimeChange h a T ha0 haT hc' hm h0 hha with hψ
  have hbound : max (timeChangeEDist ψ)
      (⨆ t, edist (restrictIcc (z i) T (ψ t)) (restrictIcc w T t)) ≤ ENNReal.ofReal r := by
    refine max_le ((timeChangeEDist_le_ofReal fun t => ?_).trans
      (ENNReal.ofReal_le_ofReal (hδr4.trans (by linarith)))) (iSup_le fun t => ?_)
    · refine abs_glueLinear_sub_le ha0 haT (fun s hs => ?_) t.2
      have := hφt' (Real.toNNReal s)
      rw [Real.coe_toNNReal _ hs.1] at this
      exact this.le
    · rw [edist_dist, restrictIcc_apply_eq, restrictIcc_apply_eq, hψ,
        coe_glueTimeChange_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt (t : ℝ) a with hta | hta
      · rw [glueLinear_of_le hta]
        have : Real.toNNReal (h t) = φ i (Real.toNNReal t) := by
          simp only [hhdef, Real.toNNReal_coe]
        rw [this]
        refine (hφf' _ ?_).le.trans (hδr4.trans (by linarith))
        rw [Real.coe_toNNReal _ t.2.1]
        linarith [t.2.2]
      · have hmem := glueLinear_mem_Ioc (h := h) haT hha hta t.2.2
        set g := glueLinear h a T t with hg
        have hg0 : 0 ≤ g := le_trans (NNReal.coe_nonneg _) hmem.1.le
        set s := (φ i).symm (Real.toNNReal g) with hs
        have hφs : φ i s = Real.toNNReal g := by rw [hs, OrderIso.apply_symm_apply]
        have hφs' : (φ i s : ℝ) = g := by rw [hφs, Real.coe_toNNReal _ hg0]
        have has : a < (s : ℝ) := by
          have h1 : φ i (Real.toNNReal a) < φ i s := by
            rw [← NNReal.coe_lt_coe, hφs']
            exact hmem.1
          have := (φ i).lt_iff_lt.1 h1
          rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ha0] at this
        have hsT : (s : ℝ) < T + δr := by
          have := hφt' s
          rw [hφs', abs_lt] at this
          linarith [hmem.2, this.1]
        have h1 : |(s : ℝ) - T| < ρ := by
          rw [abs_lt]; constructor <;> linarith
        have h2 : |(t : ℝ) - T| < ρ := by
          rw [abs_lt]; constructor <;> linarith [t.2.2]
        have h3 := hφf' s (by linarith)
        rw [hφs] at h3
        have h4 := hzρ (s : ℝ) s.coe_nonneg h1
        rw [Real.toNNReal_coe] at h4
        calc dist (z i (Real.toNNReal g)) (w (Real.toNNReal t))
            ≤ dist (z i (Real.toNNReal g)) (w s) +
              dist (w s) (w (Real.toNNReal T)) +
              dist (w (Real.toNNReal T)) (w (Real.toNNReal t)) := dist_triangle4 _ _ _ _
          _ ≤ r / 4 + r / 4 + r / 4 :=
              add_le_add (add_le_add (h3.le.trans hδr4) h4.le)
                (by rw [dist_comm]; exact (hzρ _ t.2.1 h2).le)
          _ ≤ r := by linarith
  exact ((skorokhodEDist_le _ _ ψ).trans hbound).trans_lt hrε

/-- **Lemma 1.14.12, (iii) ⇒ (i)** (p. 93): if `λα` are strictly increasing bijections of
`[0, ∞)` with `λα → id` uniformly on `[0, ∞)` and `zα ∘ λα → z` uniformly on every `[0, u]`,
then `zα → z` in `D[0, ∞)`. Along countably generated filters (for instance sequences, as in
the book), through (ii) ⇒ (i) (`tendsto_of_tendsto_skorokhodEDist_restrictIcc`). -/
theorem tendsto_skorokhodHalfLine_of_timeChange {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {z : ι → SkorokhodHalfLine E} {w : SkorokhodHalfLine E}
    (φ : ι → ℝ≥0 ≃o ℝ≥0) (hφ : TendstoUniformly (fun i => ⇑(φ i)) id l)
    (hz : ∀ u : ℝ≥0, TendstoUniformlyOn (fun i t => z i (φ i t)) (fun t => w t) l (Iic u)) :
    Tendsto z l (𝓝 w) :=
  tendsto_of_tendsto_skorokhodEDist_restrictIcc fun _ hT hc =>
    tendsto_skorokhodEDist_restrictIcc_of_timeChange φ hφ hz hT hc

end TimeChangeToConvergence

/-! ### Continuing a time change of `[0, T]` by the identity -/

section Extend

variable {T : ℝ}

/-- The map `t ↦ λ(t)` for `t ≤ T` and `t ↦ t` for `t > T`, for a time change `λ` of
`[0, T]`. -/
private noncomputable def extendTimeChangeFun (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T)
    (t : ℝ≥0) : ℝ≥0 :=
  if h : (t : ℝ) ≤ T then iccToNNReal T (φ ⟨t, t.2, h⟩) else t

private theorem extendTimeChangeFun_of_le (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) {t : ℝ≥0}
    (h : (t : ℝ) ≤ T) : extendTimeChangeFun φ t = iccToNNReal T (φ ⟨t, t.2, h⟩) := by
  simp only [extendTimeChangeFun, h, ↓reduceDIte]

private theorem extendTimeChangeFun_of_lt (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) {t : ℝ≥0}
    (h : T < t) : extendTimeChangeFun φ t = t := by
  simp only [extendTimeChangeFun, not_le.2 h, ↓reduceDIte]

private theorem strictMono_extendTimeChangeFun (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) :
    StrictMono (extendTimeChangeFun φ) := by
  intro s t hst
  have hst' : (s : ℝ) < t := hst
  by_cases ht : (t : ℝ) ≤ T
  · have hs : (s : ℝ) ≤ T := hst'.le.trans ht
    rw [extendTimeChangeFun_of_le φ hs, extendTimeChangeFun_of_le φ ht]
    exact strictMono_iccToNNReal T (φ.strictMono (show (⟨s, _⟩ : Icc (0 : ℝ) T) < ⟨t, _⟩ from
      hst'))
  · push Not at ht
    rw [extendTimeChangeFun_of_lt φ ht]
    by_cases hs : (s : ℝ) ≤ T
    · rw [extendTimeChangeFun_of_le φ hs, ← NNReal.coe_lt_coe, coe_iccToNNReal]
      exact lt_of_le_of_lt (φ _).2.2 ht
    · push Not at hs
      rw [extendTimeChangeFun_of_lt φ hs]
      exact hst

private theorem surjective_extendTimeChangeFun (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) :
    Surjective (extendTimeChangeFun φ) := by
  intro y
  by_cases hy : (y : ℝ) ≤ T
  · set s := φ.symm ⟨y, y.2, hy⟩ with hs
    refine ⟨iccToNNReal T s, ?_⟩
    rw [extendTimeChangeFun_of_le φ (t := iccToNNReal T s) s.2.2]
    apply NNReal.eq
    have : (⟨(iccToNNReal T s : ℝ), (iccToNNReal T s).2, s.2.2⟩ : Icc (0 : ℝ) T) = s :=
      Subtype.ext rfl
    rw [coe_iccToNNReal, this, hs, OrderIso.apply_symm_apply]
  · push Not at hy
    exact ⟨y, extendTimeChangeFun_of_lt φ hy⟩

/-- **A time change of `[0, T]` continued by the identity**: the strictly increasing bijection of
`[0, ∞)` equal to `λ` on `[0, T]` and to the identity on `(T, ∞)`. -/
noncomputable def extendTimeChange (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) : ℝ≥0 ≃o ℝ≥0 :=
  StrictMono.orderIsoOfSurjective (extendTimeChangeFun φ) (strictMono_extendTimeChangeFun φ)
    (surjective_extendTimeChangeFun φ)

theorem extendTimeChange_apply_of_le (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) {t : ℝ≥0}
    (h : (t : ℝ) ≤ T) : extendTimeChange φ t = iccToNNReal T (φ ⟨t, t.2, h⟩) :=
  extendTimeChangeFun_of_le φ h

theorem extendTimeChange_apply_of_lt (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) {t : ℝ≥0}
    (h : T < t) : extendTimeChange φ t = t :=
  extendTimeChangeFun_of_lt φ h

/-- The continued time change moves no point by more than `λ` does. -/
theorem edist_extendTimeChange_le (φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) (t : ℝ≥0) :
    edist (extendTimeChange φ t) t ≤ timeChangeEDist φ := by
  by_cases h : (t : ℝ) ≤ T
  · rw [extendTimeChange_apply_of_le φ h]
    refine le_trans (le_of_eq ?_) (le_iSup (fun s => edist (φ s) s) ⟨t, t.2, h⟩)
    rw [edist_dist, edist_dist, NNReal.dist_eq, Subtype.dist_eq, Real.dist_eq, coe_iccToNNReal]
  · rw [extendTimeChange_apply_of_lt φ (not_le.1 h), edist_self]
    exact zero_le

end Extend

/-! ### (i) ⇒ (iii) -/

section ConvergenceToTimeChange

/-- **Lemma 1.14.12, (i) ⇒ (iii)** (p. 93): if `zₙ → z` in `D[0, ∞)`, there are strictly
increasing bijections `λₙ` of `[0, ∞)` with `λₙ → id` uniformly on `[0, ∞)` and `zₙ ∘ λₙ → z`
uniformly on every `[0, u]`. The proof takes continuity times `Tₖ ∈ [k, k + 1]` of `z`, near
optimal time changes of `[0, T_k]` for `zₙ|[0, T_k]` and `z|[0, T_k]` (Lemma 1.14.12
(i) ⇒ (ii)), a diagonal choice `kₙ → ∞`, and continues the time changes by the identity
(`extendTimeChange`). The book argues through the discrepancies `d'_u`. -/
theorem exists_timeChange_of_tendsto_skorokhodHalfLine {z : ℕ → SkorokhodHalfLine E}
    {w : SkorokhodHalfLine E} (h : Tendsto z atTop (𝓝 w)) :
    ∃ φ : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n => ⇑(φ n)) id atTop ∧
      ∀ u : ℝ≥0, TendstoUniformlyOn (fun n t => z n (φ n t)) (fun t => w t) atTop (Iic u) := by
  classical
  choose T hT0 hT1 hT2 hTc using fun k : ℕ =>
    IsCadlag.exists_continuousAt_mem_Icc w.isCadlag (m := (k : ℝ) + 1) (by positivity)
  have hTk : ∀ k : ℕ, (k : ℝ) ≤ T k := fun k => by linarith [hT1 k]
  have hlim := fun k => tendsto_skorokhodEDist_restrictIcc_of_tendsto h (hT0 k) (hTc k)
  have hN : ∀ k : ℕ, ∃ N, ∀ n ≥ N, skorokhodEDist (restrictIcc (z n) (T k))
      (restrictIcc w (T k)) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k =>
    eventually_atTop.1 ((tendsto_order.1 (hlim k)).2 _ (ENNReal.ofReal_pos.2 (by positivity)))
  choose N hN using hN
  set K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => N k ≤ n) n with hKdef
  have hK : ∀ n, N 0 ≤ n → N (K n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn
  have hKge : ∀ k n, N k ≤ n → k ≤ n → k ≤ K n := fun k n h1 h2 =>
    Nat.le_findGreatest (P := fun k => N k ≤ n) h2 h1
  have hex : ∀ n, ∃ ψ : Icc (0 : ℝ) (T (K n)) ≃o Icc (0 : ℝ) (T (K n)), N 0 ≤ n →
      timeChangeEDist ψ < ENNReal.ofReal (1 / ((K n : ℝ) + 1)) ∧
      ∀ t, edist (restrictIcc (z n) (T (K n)) (ψ t)) (restrictIcc w (T (K n)) t) <
        ENNReal.ofReal (1 / ((K n : ℝ) + 1)) := by
    intro n
    by_cases hn : N 0 ≤ n
    · obtain ⟨ψ, h1, h2⟩ := exists_of_skorokhodEDist_lt (hN (K n) n (hK n hn))
      exact ⟨ψ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨OrderIso.refl _, fun h => absurd h hn⟩
  choose ψ hψ using hex
  -- eventually the accuracy `1/(Kₙ + 1)` is below any `ε` and `T_{Kₙ}` exceeds any `u`
  have hev : ∀ ε > 0, ∀ u : ℝ, ∀ᶠ n in atTop, N 0 ≤ n ∧ 1 / ((K n : ℝ) + 1) < ε ∧
      u ≤ T (K n) := by
    intro ε hε u
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hε
    set k := max k₁ ⌈u⌉₊ with hk
    filter_upwards [eventually_ge_atTop (N 0), eventually_ge_atTop (N k),
      eventually_ge_atTop k] with n hn0 hnk hnk'
    have hkK := hKge k n hnk hnk'
    refine ⟨hn0, lt_of_le_of_lt ?_ hk₁, ?_⟩
    · gcongr
      exact_mod_cast (le_max_left k₁ _).trans hkK
    · calc u ≤ ⌈u⌉₊ := Nat.le_ceil u
        _ ≤ k := by exact_mod_cast le_max_right _ _
        _ ≤ K n := by exact_mod_cast hkK
        _ ≤ T (K n) := hTk _
  refine ⟨fun n => extendTimeChange (ψ n), ?_, fun u => ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hev ε hε 0] with n ⟨hn0, hnε, _⟩ t
    have h1 := (edist_extendTimeChange_le (ψ n) t).trans_lt (hψ n hn0).1
    rw [edist_comm, edist_lt_ofReal] at h1
    exact h1.trans hnε
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hev ε hε u] with n ⟨hn0, hnε, huT⟩ t ht
    have htT : (t : ℝ) ≤ T (K n) := (NNReal.coe_le_coe.2 ht).trans huT
    have h2 := (hψ n hn0).2 ⟨t, t.2, htT⟩
    rw [edist_comm, edist_lt_ofReal] at h2
    show dist (w t) (z n (extendTimeChange (ψ n) t)) < ε
    rw [extendTimeChange_apply_of_le (ψ n) htT]
    exact h2.trans hnε

/-- **Lemma 1.14.12, (i) ⇔ (iii)** (p. 93): a sequence `zₙ` converges to `z` in `D[0, ∞)` if and
only if there are strictly increasing bijections `λₙ` of `[0, ∞)` with `λₙ → id` uniformly on
`[0, ∞)` and `zₙ ∘ λₙ → z` uniformly on compacta. -/
theorem tendsto_skorokhodHalfLine_iff_exists_timeChange {z : ℕ → SkorokhodHalfLine E}
    {w : SkorokhodHalfLine E} :
    Tendsto z atTop (𝓝 w) ↔ ∃ φ : ℕ → ℝ≥0 ≃o ℝ≥0,
      TendstoUniformly (fun n => ⇑(φ n)) id atTop ∧
      ∀ u : ℝ≥0, TendstoUniformlyOn (fun n t => z n (φ n t)) (fun t => w t) atTop (Iic u) :=
  ⟨exists_timeChange_of_tendsto_skorokhodHalfLine, fun ⟨φ, hφ, hz⟩ =>
    tendsto_skorokhodHalfLine_of_timeChange φ hφ hz⟩

end ConvergenceToTimeChange

/-! ### Problem 1.14.18: the "only if" half -/

section Restriction

/-- The piecewise linear map `t ↦ max(c t, t − (1 − c) T)`: slope `c` on `[0, T]`, slope `1`
after `T`. -/
private noncomputable def slowDown (c T t : ℝ) : ℝ := max (c * t) (t - (1 - c) * T)

private theorem slowDown_nonneg {c T t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : 0 ≤ slowDown c T t :=
  le_max_of_le_left (by positivity)

private theorem strictMono_slowDown {c T : ℝ} (hc : 0 < c) : StrictMono (slowDown c T) :=
  fun s t hst => max_lt (lt_max_of_lt_left (by nlinarith))
    (lt_max_of_lt_right (by linarith))

private theorem continuous_slowDown (c T : ℝ) : Continuous (slowDown c T) := by
  unfold slowDown; fun_prop

private theorem abs_slowDown_sub_le {c T t : ℝ} (hc1 : c ≤ 1) (hT : 0 ≤ T) (ht : 0 ≤ t) :
    |slowDown c T t - t| ≤ (1 - c) * T := by
  have h1 : c * t ≤ t := by nlinarith
  have h2 : 0 ≤ (1 - c) * T := mul_nonneg (by linarith) hT
  rw [abs_le]
  constructor
  · have := le_max_right (c * t) (t - (1 - c) * T)
    unfold slowDown; linarith
  · unfold slowDown; linarith [max_le h1 (by linarith : t - (1 - c) * T ≤ t)]

private theorem slowDown_self {c T : ℝ} : slowDown c T T = c * T := by
  unfold slowDown
  rw [show T - (1 - c) * T = c * T by ring, max_self]

/-- `slowDown c T` as a map of `[0, ∞)`. -/
private noncomputable def slowDownNN {c : ℝ} (T : ℝ) (hc : 0 < c) (t : ℝ≥0) : ℝ≥0 :=
  ⟨slowDown c T t, slowDown_nonneg hc t.2⟩

private theorem surjective_slowDownNN {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hT : 0 ≤ T) :
    Surjective (slowDownNN T hc) := by
  intro y
  set b := (y : ℝ) + (1 - c) * T with hb
  have hb0 : 0 ≤ b := by
    have := y.coe_nonneg
    have : 0 ≤ (1 - c) * T := mul_nonneg (by linarith) hT
    linarith
  have hy : (y : ℝ) ∈ Icc (slowDown c T 0) (slowDown c T b) := by
    constructor
    · unfold slowDown
      have : (0 : ℝ) - (1 - c) * T ≤ 0 := by nlinarith
      rw [mul_zero, max_eq_left this]
      exact y.2
    · unfold slowDown
      exact le_max_of_le_right (by rw [hb]; linarith)
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hb0 (continuous_slowDown c T).continuousOn hy
  exact ⟨⟨t, ht.1⟩, NNReal.eq hty⟩

/-- The time change `t ↦ max(c t, t − (1 − c) T)` of `[0, ∞)`, for `0 < c ≤ 1`. -/
private noncomputable def slowDownIso {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hT : 0 ≤ T) :
    ℝ≥0 ≃o ℝ≥0 :=
  StrictMono.orderIsoOfSurjective (slowDownNN T hc)
    (fun s t hst => (strictMono_slowDown (T := T) hc) (show (s : ℝ) < t from hst))
    (surjective_slowDownNN hc hc1 hT)

private theorem coe_slowDownIso_apply {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hT : 0 ≤ T)
    (t : ℝ≥0) : (slowDownIso hc hc1 hT t : ℝ) = slowDown c T t := rfl

/-- **Problem 1.14.18, "only if"** (p. 111): if the restriction `z ↦ z|[0, T]`, `T > 0`, from
`D[0, ∞)` to `D[0, T]` is continuous at `w`, then `w` is continuous at `T`. In a variant of the
book's hint, `zₙ = w ∘ λₙ` with `λₙ(t) = max(cₙ t, t − (1 − cₙ) T)`, `cₙ ↑ 1`, converges to `w`
(Lemma 1.14.12 (iii) ⇒ (i)), so `zₙ(T) = w(cₙ T) → w(T)` by continuity of the restriction and
of the evaluation at the end point of `[0, T]`; but `w(cₙ T) → w(T−)`. The book states the
problem for `D[0, S] → D[0, T]`, `T < S`. -/
theorem continuousAt_of_continuousAt_restrict {T : ℝ} (hT : 0 < T) {w : SkorokhodHalfLine E}
    (h : ContinuousAt (SkorokhodHalfLine.restrict T) w) : ContinuousAt w (Real.toNNReal T) := by
  set c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with hcdef
  have hc0 : ∀ n, 0 < c n := fun n => by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hcdef]; linarith
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
    simp only [hcdef]; linarith
  have hclt : ∀ n, c n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hcdef]; linarith
  have hctend : Tendsto c atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n => by simp only [comp_apply]; push_cast; ring_nf
    simpa [hcdef] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  set g : ℕ → ℝ≥0 ≃o ℝ≥0 := fun n => slowDownIso (hc0 n) (hc1 n) hT.le with hgdef
  set z : ℕ → SkorokhodHalfLine E := fun n =>
    SkorokhodHalfLine.mk (w ∘ g n) (IsCadlag.comp_orderIso w.isCadlag (g n)) with hzdef
  -- `zₙ → w` by (iii) ⇒ (i), with the time changes `λₙ⁻¹`
  have hzw : Tendsto z atTop (𝓝 w) := by
    refine tendsto_skorokhodHalfLine_of_timeChange (fun n => (g n).symm) ?_ fun u => ?_
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hlim : Tendsto (fun n => (1 - c n) * T) atTop (𝓝 0) := by
        have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hctend).mul_const T
        simpa using this
      filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn t
      set s := (g n).symm t with hs
      have hgs : g n s = t := by rw [hs, OrderIso.apply_symm_apply]
      rw [id, ← hgs, NNReal.dist_eq, coe_slowDownIso_apply]
      exact (abs_slowDown_sub_le (hc1 n) hT.le s.2).trans_lt hn
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine Eventually.of_forall fun n t _ => ?_
      show dist (w t) (w (g n ((g n).symm t))) < ε
      rw [OrderIso.apply_symm_apply, dist_self]
      exact hε
  -- the values at the end point converge to `w(T)`
  have hend : Tendsto (fun n => z n (Real.toNNReal T)) atTop (𝓝 (w (Real.toNNReal T))) := by
    have h1 := (h.tendsto).comp hzw
    rw [EMetric.tendsto_nhds] at h1
    refine EMetric.tendsto_nhds.2 fun ε hε => (h1 ε hε).mono fun n hn => ?_
    simp only [comp_apply, SkorokhodSpace.edist_eq, SkorokhodHalfLine.coe_restrict] at hn
    refine lt_of_le_of_lt ?_ hn
    have := edist_apply_le_skorokhodEDist (t := (⟨T, hT.le, le_rfl⟩ : Icc (0 : ℝ) T))
      (Or.inl fun s => s.2.2) (restrictIcc (z n : ℝ≥0 → E) T) (restrictIcc (w : ℝ≥0 → E) T)
    rwa [restrictIcc_apply_eq, restrictIcc_apply_eq] at this
  -- and to `w(T−)`
  have hgT : ∀ n, g n (Real.toNNReal T) = Real.toNNReal (c n * T) := fun n => by
    apply NNReal.eq
    rw [coe_slowDownIso_apply, Real.coe_toNNReal _ hT.le, slowDown_self,
      Real.coe_toNNReal _ (mul_nonneg (hc0 n).le hT.le)]
  have hleft : Tendsto (fun n => g n (Real.toNNReal T)) atTop (𝓝[<] (Real.toNNReal T)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n => Real.toNNReal (c n * T)) atTop (𝓝 (Real.toNNReal T)) := by
        have := (continuous_real_toNNReal.tendsto _).comp (hctend.mul_const T)
        rw [one_mul] at this
        exact this
      simpa only [hgT] using this
    · rw [hgT, mem_Iio, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT.le,
        Real.coe_toNNReal _ (mul_nonneg (hc0 n).le hT.le)]
      nlinarith [hclt n]
  have hL := (w.isCadlag.tendsto_nhdsLT_leftLim (Real.toNNReal T)).comp hleft
  have heq : leftLim (w : ℝ≥0 → E) (Real.toNNReal T) = w (Real.toNNReal T) :=
    tendsto_nhds_unique hL hend
  exact IsCadlag.continuousAt_of_leftLim_eq w.isCadlag heq

/-- **Problem 1.14.18** (p. 111) for the restrictions of paths on `[0, ∞)`: the restriction
`z ↦ z|[0, T]` from `D[0, ∞)` to `D[0, T]`, `T ≥ 0`, is continuous at `w` if and only if `w` is
continuous at `T` (at `T = 0` both hold). The "if" half is `continuousAt_restrict`. -/
theorem continuousAt_restrict_iff {T : ℝ} (hT : 0 ≤ T) {w : SkorokhodHalfLine E} :
    ContinuousAt (SkorokhodHalfLine.restrict T) w ↔ ContinuousAt w (Real.toNNReal T) := by
  refine ⟨fun h => ?_, continuousAt_restrict hT⟩
  rcases hT.eq_or_lt with rfl | hT'
  · simpa using IsCadlag.continuousAt_zero_nnreal w.isCadlag
  · exact continuousAt_of_continuousAt_restrict hT' h

end Restriction

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of `tendsto_skorokhodHalfLine_iff_exists_timeChange`**: the moving jumps
`1{1 + 1/(n + 1) ≤ ·}` converge to `1{1 ≤ ·}` in `D[0, ∞)` (`tendsto_halfLineJump`), so time
changes as in (iii) exist for them. -/
example : ∃ φ : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n => ⇑(φ n)) id atTop ∧
    ∀ u : ℝ≥0, TendstoUniformlyOn (fun (n : ℕ) t => halfLineJump (1 + 1 / (n + 1)) (φ n t))
      (fun t => halfLineJump 1 t) atTop (Iic u) :=
  exists_timeChange_of_tendsto_skorokhodHalfLine tendsto_halfLineJump

/-- **Non-vacuity of `continuousAt_of_continuousAt_restrict`**: the restriction to `[0, 1]` is
discontinuous at the jump `1{1 ≤ ·}`. -/
example : ¬ ContinuousAt (SkorokhodHalfLine.restrict 1) (halfLineJump 1) := fun h => by
  have := continuousAt_of_continuousAt_restrict one_pos h
  rw [Real.toNNReal_one] at this
  exact not_continuousAt_halfLineJump one_pos this

end Examples

end EmpiricalProcess
