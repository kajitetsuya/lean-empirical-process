/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodAldous

/-!
# Aldous's condition and the oscillation-time characterization of tightness in `D[a, b]`

van der Vaart and Wellner (2023), §1.14.1, pp. 88 and 92, and Problem 1.14.15 (p. 110):

* **Aldous's condition (1.14.11)** (p. 92): `Xₙ(τₙ + δₙ) − Xₙ(τₙ) → 0` in probability for
  stopping times `τₙ` and deterministic `δₙ ↓ 0`. It implies condition (iii) and the first half
  of condition (ii) of Theorem 1.14.8, hence asymptotic tightness under condition (i) and the
  second half of (ii).
* **Problem 1.14.15** (p. 110): `w'(Xₙ, δₙ) → 0` in outer probability for every `δₙ ↓ 0` if
  and only if `P*(min_{i : τ_{n,i} < b} (τ_{n,i} − σ_{n,i−1}) ≤ δₙ) → 0` for every `ε > 0` and
  `Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability, for the `ε`-oscillation times `τ_{n,i}`,
  `σ_{n,i}` of p. 87.
* The characterization of asymptotic tightness stated on p. 88: `Xₙ` is asymptotically tight if
  and only if it is marginally asymptotically tight and the two conditions of Problem 1.14.15
  hold.

## Main declarations

* `asymptoticallyTight_skorokhodSpace_of_aldous`: tightness under Aldous's condition (1.14.11)
  (with marginal tightness on a dense set containing `b` and `Xₙ(b − δₙ) − Xₙ(b−) → 0`);
  `asymptoticallyTight_skorokhodSpace_of_aldous'` for Borel measurable maps.
* `ofReal_half_le_skorokhodModulus_of_oscillationGap`: the deterministic step of the hint to
  Problem 1.14.15: a gap `τᵢ₊₁ − σᵢ ≤ δ` with `τᵢ₊₁ < b` forces `w'(z, δ) ≥ ε/2`.
* `dist_leftLim_le_of_skorokhodModulus_lt`: `d(z(b − δ), z(b−)) ≤ 2η` when `w'(z, δ) < η` (the
  hint to Problem 1.14.16, for the last interval of a partition).
* `tendsto_measure_skorokhodModulus_of_asymptoticallyTight`: tightness gives
  `w'(Xₙ, δₙ) → 0` in outer probability for every `δₙ → 0` ((1.14.6) in sequence form).
* `tendsto_skorokhodModulus_iff_oscillationTimes`: **Problem 1.14.15**.
* `asymptoticallyTight_skorokhodSpace_iff_oscillationTimes`: the characterization of p. 88.
  `asymptoticallyTight_skorokhodSpace_iff_iSup_oscillationTimes`: the same in the book's form,
  with `supᵢ P*(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < b) → 0`.

## Conventions and deviations

* The time set is `[a, b]` with `a < b` (the book: `[0, 1]`), the values lie in a metric space
  (the book: `ℝ`), the maps `Xₙ` are arbitrary in Problem 1.14.15 and in the characterization of
  p. 88 (the book: Borel measurable), all probabilities are outer probabilities, and the
  measures need not be probability measures. Paths are evaluated at real times through the
  projection onto `[a, b]` (`IccExtend`), so `Xₙ(τₙ + δₙ)` is `Xₙ((τₙ + δₙ) ∧ b)`, as in
  `EmpiricalProcess.Weak.SkorokhodAldous`.
* The indices of the oscillation times are shifted as in
  `EmpiricalProcess.Weak.SkorokhodStoppingTimesTight`: the book's `τᵢ − σᵢ₋₁` is
  `τ (i + 1) − σ i`, and the event `min_{i : τᵢ < 1} (τᵢ − σᵢ₋₁) ≤ δ` is
  `∃ i, τ (i + 1) < b ∧ τ (i + 1) − σ i ≤ δ`. The modulus `w(z, δ)` of (1.14.4) is
  `skorokhodModulus` (written `w'` in the library).
* "`δₙ ↓ 0`" is read as positive, nonincreasing and tending to zero.
* In Aldous's condition the stopping times are the finitely discrete stopping times of the
  natural filtration (`IsFinitelyDiscreteStoppingTime`), the class used in condition (iii) of
  Theorem 1.14.8; the book states (1.14.11) for arbitrary `Xₙ`-stopping times, so the hypothesis
  here is weaker. Aldous's condition gives the first half of (ii) with the constant stopping
  time `a`, as remarked on p. 92; the second half of (ii) remains a hypothesis, as in the book.
* The hint to Problem 1.14.15 contains a misprint. The hint's case split is printed as
  `t_{j−1} ≤ τ_i < t_j`, under which its alternative `τ_i < t_j` holds trivially; the argument
  needs the block containing `τ_{i−1}` (book indexing), which is the split used. The hint
  asserts `w > ε/2`; its argument gives `≥ ε/2`, which is what is proved and suffices.

## Not formalized

The space `D[0, ∞)`, its metric `d∞`, Lemma 1.14.12 ((i) ⇔ (ii)) and Theorem 1.14.13 are in
`EmpiricalProcess.Weak.SkorokhodHalfLine`, Lemma 1.14.14 and Addendum 1.14.16 in
`EmpiricalProcess.Weak.SkorokhodHalfLineMeasurable`, and Theorem 1.14.15 with tightness criteria
through the restrictions to `[0, Tₘ]` (including Aldous's condition on the restrictions) in
`EmpiricalProcess.Weak.SkorokhodHalfLineTight`. Theorem 1.14.17 in the book's form is in
`EmpiricalProcess.Weak.SkorokhodHalfLineCriteria`; Theorem 1.14.18 and Corollary 1.14.19 without
end point conditions, under an additional bound on `sup_{t ≤ T} ‖Xₙ(t)‖`, are in
`EmpiricalProcess.Weak.SkorokhodHalfLineStoppingCriteria`, and without it in
`EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness`. Not formalized: the applications in
§1.14.2.1–§1.14.2.4.
-/

namespace EmpiricalProcess

open Filter Topology Set Function MeasureTheory
open scoped ENNReal

/-! ### Deterministic bounds on the modulus -/

section Deterministic

variable {a b : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- Two points `s, t` of the block `[p, q)` of a partition `P` (with `q` the successor of `p`)
at distance at least `ε` force the oscillation of the partition to be at least `ε/2`. -/
private theorem ofReal_half_le_iSup_block {z : Icc a b → E} {P : Finset (Icc a b)}
    {p q : Icc a b} (hp : p ∈ P) (hnext : ∀ r ∈ P, p < r → q ≤ r) {s t : Icc a b}
    (hps : p ≤ s) (hsq : s < q) (hpt : p ≤ t) (htq : t < q) {ε : ℝ}
    (hst : ε ≤ dist (z s) (z t)) :
    ENNReal.ofReal (ε / 2) ≤
      ⨆ p ∈ P, ⨆ (t : Icc a b) (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q), edist (z t) (z p) := by
  by_contra h
  push Not at h
  have hcs : p ≤ s ∧ ∀ r ∈ P, p < r → s < r :=
    ⟨hps, fun r hr hpr => hsq.trans_le (hnext r hr hpr)⟩
  have hct : p ≤ t ∧ ∀ r ∈ P, p < r → t < r :=
    ⟨hpt, fun r hr hpr => htq.trans_le (hnext r hr hpr)⟩
  have hs : edist (z s) (z p) < ENNReal.ofReal (ε / 2) :=
    lt_of_le_of_lt (le_iSup₂_of_le p hp (le_iSup₂ (f := fun (t : Icc a b)
      (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q) => edist (z t) (z p)) s hcs)) h
  have ht : edist (z t) (z p) < ENNReal.ofReal (ε / 2) :=
    lt_of_le_of_lt (le_iSup₂_of_le p hp (le_iSup₂ (f := fun (t : Icc a b)
      (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q) => edist (z t) (z p)) t hct)) h
  rw [edist_lt_ofReal] at hs ht
  linarith [dist_triangle_right (z s) (z t) (z p)]

/-- **A short oscillation gap forces a large modulus** (the deterministic step of the hint to
Problem 1.14.15, p. 110): for a cadlag path `z` on `[a, b]`, if the `ε`-oscillation times satisfy
`τᵢ₊₁ < b` and `τᵢ₊₁ − σᵢ ≤ δ`, then `w'(z, δ) ≥ ε/2`. Every partition of mesh width bigger
than `δ` has a block containing either both `τᵢ` and `τᵢ₊₁` (at distance at least `ε` in
values) or both `τᵢ` and a point of `(p, σᵢ]` at distance at least `ε` from `z(τᵢ)`, where `p`
is the left end of the block. The hint bounds the symmetric modulus from below by `ε` and then
`w` by `ε/2` up to an arbitrary `η > 0`; here `w'(z, δ) ≥ ε/2` is proved directly. The hint's
case split is printed as `t_{j−1} ≤ τ_i < t_j`, under which its alternative `τ_i < t_j` holds
trivially; the argument needs the block containing `τ_{i−1}` (book indexing), which is the
split used. The hint asserts `w > ε/2`; its argument gives `≥ ε/2`, which is what is proved and
suffices. -/
theorem ofReal_half_le_skorokhodModulus_of_oscillationGap (hab : a < b) {z : Icc a b → E}
    (hz : IsCadlag z) {ε δ : ℝ} {i : ℕ}
    (hib : forwardOscillationTime (IccExtend hab.le z) a b ε (i + 1) < b)
    (hgap : forwardOscillationTime (IccExtend hab.le z) a b ε (i + 1) -
      backwardOscillationTime (IccExtend hab.le z) a b ε i ≤ δ) :
    ENNReal.ofReal (ε / 2) ≤ skorokhodModulus z δ := by
  classical
  rcases le_or_gt ε 0 with hε | hε
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
  set x := IccExtend hab.le z with hxdef
  have hx : ∀ t ∈ Ico a b, ContinuousWithinAt x (Ioi t) t := fun t _ =>
    continuousWithinAt_Ioi_IccExtend hab.le hz.isRightContinuous t
  set τ := forwardOscillationTime x a b ε with hτ
  set σ := backwardOscillationTime x a b ε with hσ
  have hτi := forwardOscillationTime_mem_Icc (x := x) (ε := ε) hab.le i
  have hτi1 := forwardOscillationTime_mem_Icc (x := x) (ε := ε) hab.le (i + 1)
  have hjump : ε ≤ dist (x (τ (i + 1))) (x (τ i)) :=
    le_dist_forwardOscillationTime_succ hab.le hx hib
  have hlt : τ i < τ (i + 1) := forwardOscillationTime_lt_succ hab.le hx hε hib
  set T0 : Icc a b := ⟨τ i, hτi⟩ with hT0
  set T1 : Icc a b := ⟨τ (i + 1), hτi1⟩ with hT1
  have hxT0 : x (τ i) = z T0 := IccExtend_val hab.le z T0
  have hxT1 : x (τ (i + 1)) = z T1 := IccExtend_val hab.le z T1
  unfold skorokhodModulus
  refine le_iInf₂ fun P hP => ?_
  -- the block `[p, q)` of `P` containing `τᵢ`
  have hLne : (P.filter (· ≤ T0)).Nonempty := by
    obtain ⟨r, hr, hrT⟩ := hP.1 T0
    exact ⟨r, Finset.mem_filter.2 ⟨hr, hrT⟩⟩
  set p := (P.filter (· ≤ T0)).max' hLne with hpdef
  have hpmem := Finset.mem_filter.1 ((P.filter (· ≤ T0)).max'_mem hLne)
  have hpmax : ∀ r ∈ P, r ≤ T0 → r ≤ p := fun r hr hrT =>
    (P.filter (· ≤ T0)).le_max' r (Finset.mem_filter.2 ⟨hr, hrT⟩)
  have hUne : (P.filter (T0 < ·)).Nonempty := by
    obtain ⟨r, hr, hrT⟩ := hP.2.1 T1
    exact ⟨r, Finset.mem_filter.2 ⟨hr, lt_of_lt_of_le (show T0 < T1 from hlt) hrT⟩⟩
  set q := (P.filter (T0 < ·)).min' hUne with hqdef
  have hqmem := Finset.mem_filter.1 ((P.filter (T0 < ·)).min'_mem hUne)
  have hqmin : ∀ r ∈ P, T0 < r → q ≤ r := fun r hr hrT =>
    (P.filter (T0 < ·)).min'_le r (Finset.mem_filter.2 ⟨hr, hrT⟩)
  have hnext : ∀ r ∈ P, p < r → q ≤ r := fun r hr hpr => by
    refine hqmin r hr ?_
    by_contra hrT
    exact absurd (hpmax r hr (not_lt.1 hrT)) (not_le.2 hpr)
  have hpq : p < q := lt_of_le_of_lt hpmem.2 hqmem.2
  have hmesh : δ < (q : ℝ) - p := by
    have := hP.2.2 p hpmem.1 q hqmem.1 hpq
    rwa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hpq.le))] at this
  by_cases hcase : T1 < q
  · -- the block contains both `τᵢ` and `τᵢ₊₁`
    refine ofReal_half_le_iSup_block hpmem.1 hnext (s := T1) (t := T0)
      (hpmem.2.trans (show T0 ≤ T1 from hlt.le)) hcase hpmem.2 hqmem.2 ?_
    rw [← hxT0, ← hxT1]; exact hjump
  · -- the block starts before `σᵢ`
    have hqT1 : (q : ℝ) ≤ τ (i + 1) := Subtype.coe_le_coe.2 (not_lt.1 hcase : q ≤ T1)
    have hpσ : (p : ℝ) < sSup (insert a {t | a ≤ t ∧ t ≤ τ i ∧ ε ≤ dist (x t) (x (τ i))}) := by
      change (p : ℝ) < σ i
      linarith
    obtain ⟨t, ht, hpt⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) hpσ
    rcases ht with rfl | ht
    · exact absurd p.2.1 (not_le.2 hpt)
    obtain ⟨hat, htτ, htd⟩ := ht
    set S : Icc a b := ⟨t, hat, htτ.trans hτi.2⟩ with hS
    have hxS : x t = z S := IccExtend_val hab.le z S
    refine ofReal_half_le_iSup_block hpmem.1 hnext (s := S) (t := T0)
      (Subtype.coe_le_coe.1 hpt.le) (lt_of_le_of_lt (Subtype.coe_le_coe.1 htτ) hqmem.2)
      hpmem.2 hqmem.2 ?_
    rw [← hxS, ← hxT0]; exact htd

/-- **The end of the path is controlled by the modulus** (the hint to Problem 1.14.16,
p. 111): for a cadlag path `z` on `[a, b]` and `δ > 0`, if `w'(z, δ) < η` then
`d(z(b − δ), z(b−)) ≤ 2η`, since `b − δ` and the left limit at `b` both belong to the last block
of a partition of mesh width bigger than `δ`. (For `δ ≥ b − a` there is no such partition and
the hypothesis fails.) -/
theorem dist_leftLim_le_of_skorokhodModulus_lt (hab : a < b) {z : Icc a b → E}
    (hz : IsCadlag z) {δ η : ℝ} (hδ : 0 < δ) (h : skorokhodModulus z δ < ENNReal.ofReal η) :
    dist (z (projIcc a b hab.le (b - δ))) (leftLim z ⟨b, right_mem_Icc.2 hab.le⟩) ≤ 2 * η := by
  classical
  unfold skorokhodModulus at h
  obtain ⟨P, h'⟩ := iInf_lt_iff.1 h
  obtain ⟨hP, hlt⟩ := iInf_lt_iff.1 h'
  set B : Icc a b := ⟨b, right_mem_Icc.2 hab.le⟩ with hB
  set A : Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩ with hA
  have hLne : (P.filter (· < B)).Nonempty := by
    obtain ⟨r, hr, hrA⟩ := hP.1 A
    exact ⟨r, Finset.mem_filter.2 ⟨hr, lt_of_le_of_lt hrA (show A < B from hab)⟩⟩
  set p := (P.filter (· < B)).max' hLne with hpdef
  have hpmem := Finset.mem_filter.1 ((P.filter (· < B)).max'_mem hLne)
  have hpmax : ∀ r ∈ P, r < B → r ≤ p := fun r hr hrB =>
    (P.filter (· < B)).le_max' r (Finset.mem_filter.2 ⟨hr, hrB⟩)
  have hBP : B ∈ P := by
    obtain ⟨r, hr, hBr⟩ := hP.2.1 B
    have : r = B := le_antisymm (show (r : ℝ) ≤ b from r.2.2) hBr
    rwa [this] at hr
  have hmesh : δ < b - p := by
    have := hP.2.2 p hpmem.1 B hBP hpmem.2
    rwa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hpmem.2.le))] at this
  have hblock : ∀ t : Icc a b, p ≤ t → t < B → dist (z t) (z p) < η := fun t hpt htB => by
    have hct : p ≤ t ∧ ∀ r ∈ P, p < r → t < r := ⟨hpt, fun r hr hpr => by
      by_contra hrt
      exact absurd (hpmax r hr (lt_of_le_of_lt (not_lt.1 hrt) htB)) (not_le.2 hpr)⟩
    exact edist_lt_ofReal.1 (lt_of_le_of_lt (le_iSup₂_of_le p hpmem.1
      (le_iSup₂ (f := fun (t : Icc a b) (_ : p ≤ t ∧ ∀ q ∈ P, p < q → t < q) =>
      edist (z t) (z p)) t hct)) hlt)
  have hpa : a ≤ (p : ℝ) := p.2.1
  have hmem : b - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hproj : projIcc a b hab.le (b - δ) = ⟨b - δ, hmem⟩ := projIcc_of_mem hab.le hmem
  have h1 : dist (z (projIcc a b hab.le (b - δ))) (z p) < η := by
    rw [hproj]
    exact hblock _ (Subtype.coe_le_coe.1 (show (p : ℝ) ≤ b - δ by linarith))
      (Subtype.coe_lt_coe.1 (show b - δ < b by linarith))
  have h2 : dist (leftLim z B) (z p) ≤ η := by
    refine le_of_tendsto ((IsCadlag.tendsto_IccExtend_nhdsLT hab.le hz
      ⟨hab, le_rfl⟩).dist tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (p : ℝ) < b from hpmem.2)] with t ht
    have htI : t ∈ Icc a b := ⟨hpa.trans ht.1.le, ht.2.le⟩
    rw [IccExtend_of_mem hab.le z htI]
    exact (hblock ⟨t, htI⟩ (Subtype.coe_le_coe.1 ht.1.le) (Subtype.coe_lt_coe.1 ht.2)).le
  linarith [dist_triangle_right (z (projIcc a b hab.le (b - δ))) (leftLim z B) (z p)]

end Deterministic

/-! ### Problem 1.14.15 and the characterization of p. 88 -/

section Sequences

variable {a b : ℝ} {E : Type*} [MetricSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodSpace (Icc a b) E}

/-- **Tightness gives `w'(Xₙ, δₙ) → 0` in outer probability** for every `δₙ → 0` (display
(1.14.6) in sequence form; cf. the remark on p. 87 citing Problem 2.1.5): if `Xₙ` is
asymptotically tight in `D[a, b]`, then `P*(w'(Xₙ, δₙ) > ε) → 0` for every `ε > 0` and every
sequence `δₙ → 0`. -/
theorem tendsto_measure_skorokhodModulus_of_asymptoticallyTight (hab : a < b)
    (h : AsymptoticallyTight μ X atTop) {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ENNReal.ofReal ε <
      skorokhodModulus (X n ω : Icc a b → E) (δ n)}) atTop (𝓝 0) := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hne
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨δ₀, hδ₀, hlim⟩ := h.limsup_skorokhodModulus_lt hε (ENNReal.toReal_pos hη.ne' hne)
  rw [ENNReal.ofReal_toReal hne] at hlim
  filter_upwards [eventually_lt_of_limsup_lt hlim (by isBoundedDefault),
    hδ.eventually (ge_mem_nhds hδ₀)] with n hn hδn
  refine (measure_mono fun ω hω => ?_).trans hn.le
  exact lt_of_lt_of_le hω (skorokhodModulus_mono _ hδn)

/-- **Problem 1.14.15, necessity of the oscillation-time condition** (p. 110): if
`w'(Xₙ, δₙ) → 0` in outer probability for every `δₙ ↓ 0`, then for every `ε > 0` and every
`δₙ ↓ 0`, `P*(min_{i : τ_{n,i} < b} (τ_{n,i} − σ_{n,i−1}) ≤ δₙ) → 0`, for the
`ε`-oscillation times of `Xₙ`. -/
theorem tendsto_measure_oscillationGap_of_skorokhodModulus (hab : a < b)
    (hw : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ENNReal.ofReal ε <
        skorokhodModulus (X n ω : Icc a b → E) (δ n)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n) (hδa : Antitone δ)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ∃ i,
      forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
      forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
        backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i ≤ δ n}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hw (ε / 4) (by linarith) δ hδ0 hδa hδ) (fun n => zero_le) fun n => measure_mono ?_
  rintro ω ⟨i, hib, hgap⟩
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    (ofReal_half_le_skorokhodModulus_of_oscillationGap hab (X n ω).isCadlag hib hgap)

/-- **Problem 1.14.15, necessity of the condition at `b`** (p. 110, with the hint to
Problem 1.14.16): if `w'(Xₙ, δₙ) → 0` in outer probability for every `δₙ ↓ 0`, then
`Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability for every `δₙ ↓ 0`. -/
theorem tendsto_measure_dist_leftLim_of_skorokhodModulus (hab : a < b)
    (hw : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ENNReal.ofReal ε <
        skorokhodModulus (X n ω : Icc a b → E) (δ n)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n) (hδa : Antitone δ)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
      (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hw (ε / 4) (by linarith) δ hδ0 hδa hδ) (fun n => zero_le) fun n => measure_mono ?_
  intro ω hω
  by_contra hle
  have h := dist_leftLim_le_of_skorokhodModulus_lt hab (X n ω).isCadlag (hδ0 n)
    (lt_of_le_of_lt (not_lt.1 hle) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
      (show ε / 4 < ε / 2 by linarith)))
  have hω' : ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
    (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩) := hω
  linarith

/-- **Problem 1.14.15, sufficiency** (p. 110; proved within the proof of Theorem 1.14.8,
p. 89): if `P*(min_{i : τ_{n,i} < b} (τ_{n,i} − σ_{n,i−1}) ≤ δₙ) → 0` for every `ε > 0` and
every `δₙ ↓ 0`, and `Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability for every `δₙ ↓ 0`, then
`w'(Xₙ, δₙ) → 0` in outer probability for every `δₙ ↓ 0`. The proof applies the deterministic
bound `skorokhodModulus_half_le_of_oscillationTimes` at `2δₙ` (constant `6ε` in place of the
book's `8ε`). -/
theorem tendsto_measure_skorokhodModulus_of_oscillationTimes (hab : a < b)
    (hend : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0))
    (hgap : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ i,
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
          backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i ≤ δ n}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n) (hδa : Antitone δ)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ENNReal.ofReal ε <
      skorokhodModulus (X n ω : Icc a b → E) (δ n)}) atTop (𝓝 0) := by
  set ε' := ε / 12 with hε'
  have hε'0 : 0 < ε' := by positivity
  have h2δ : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul 2
  have h4δ : Tendsto (fun n => 4 * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul 4
  have h1 := hgap ε' hε'0 (fun n => 4 * δ n) (fun n => by linarith [hδ0 n])
    (fun m n hmn => by have := hδa hmn; simp only; linarith) h4δ
  have h2 := hend (ε / 2) (by linarith) (fun n => 2 * δ n) (fun n => by linarith [hδ0 n])
    (fun m n hmn => by have := hδa hmn; simp only; linarith) h2δ
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [h2δ.eventually (gt_mem_nhds (sub_pos.2 hab))] with n hn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hnot
  have hg1 : ∀ i, forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' (i + 1) < b →
      2 * (2 * δ n) < forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' (i + 1) -
        backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε' i := fun i hi => by
    by_contra h
    exact hnot (Or.inl ⟨i, hi, by linarith [not_lt.1 h]⟩)
  have hg2 : dist (X n ω (projIcc a b hab.le (b - 2 * δ n)))
      (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩) ≤ ε / 2 := by
    by_contra h
    exact hnot (Or.inr (not_le.1 h))
  have hw := skorokhodModulus_half_le_of_oscillationTimes hab (X n ω).isCadlag hε'0
    (by linarith [hδ0 n] : 0 < 2 * δ n) hn hg1
  rw [show 2 * δ n / 2 = δ n by ring] at hw
  have : skorokhodModulus (X n ω : Icc a b → E) (δ n) ≤ ENNReal.ofReal ε :=
    hw.trans (ENNReal.ofReal_le_ofReal (by linarith))
  exact absurd hω (not_lt.2 this)

/-- **Problem 1.14.15** (p. 110): for maps `Xₙ` into `D[a, b]`, `w'(Xₙ, δₙ) → 0` in outer
probability for every `δₙ ↓ 0` if and only if both
* `P*(min_{i : τ_{n,i} < b} (τ_{n,i} − σ_{n,i−1}) ≤ δₙ) → 0` for every `ε > 0` and `δₙ ↓ 0`,
  for the `ε`-oscillation times `τ_{n,i}`, `σ_{n,i}` of `Xₙ` (p. 87), and
* `Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability for every `δₙ ↓ 0`.

Deviations (generalizations): `[a, b]` and values in a metric space (the book: `[0, 1]`, `ℝ`);
arbitrary maps with outer probabilities and arbitrary measures (the book: Borel measurable maps
and probability measures). -/
theorem tendsto_skorokhodModulus_iff_oscillationTimes (hab : a < b) :
    (∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ENNReal.ofReal ε <
        skorokhodModulus (X n ω : Icc a b → E) (δ n)}) atTop (𝓝 0)) ↔
    (∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ i,
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
          backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i ≤ δ n}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0)) :=
  ⟨fun hw => ⟨fun _ hε _ hδ0 hδa hδ =>
      tendsto_measure_oscillationGap_of_skorokhodModulus hab hw hε hδ0 hδa hδ,
    fun _ hε _ hδ0 hδa hδ => tendsto_measure_dist_leftLim_of_skorokhodModulus hab hw hε hδ0 hδa hδ⟩,
    fun h _ hε _ hδ0 hδa hδ =>
      tendsto_measure_skorokhodModulus_of_oscillationTimes hab h.2 h.1 hε hδ0 hδa hδ⟩

/-- **Tightness through oscillation times, as a characterization** (the statement on p. 88,
"if and only if"): a sequence of maps `Xₙ` into `D[a, b]` is asymptotically tight for the
Skorokhod topology if and only if
* `Xₙ(t)` is asymptotically tight for every `t` in some dense subset of `[a, b]` containing `b`,
* `Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability for every `δₙ ↓ 0`, and
* `P*(min_{i : τ_{n,i} < b} (τ_{n,i} − σ_{n,i−1}) ≤ δₙ) → 0` for every `ε > 0` and `δₙ ↓ 0`.

The book states the last condition as `supᵢ P(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < 1) → 0`; that
form of the characterization is
`asymptoticallyTight_skorokhodSpace_iff_iSup_oscillationTimes`. The "if" direction is
`asymptoticallyTight_skorokhodSpace_of_min_oscillationTimes`; the "only if" direction combines
Theorem 1.14.5 (`tendsto_measure_skorokhodModulus_of_asymptoticallyTight`) with Problem 1.14.15.
By `AsymptoticallyTight.apply_skorokhodSpace` the dense set can be all of `[a, b]` in the "only
if" direction. Deviations: values in a complete metric space and `[a, b]` (the book: `ℝ`,
`[0, 1]`); arbitrary maps with outer probabilities and arbitrary measures. -/
theorem asymptoticallyTight_skorokhodSpace_iff_oscillationTimes [CompleteSpace E] (hab : a < b) :
    AsymptoticallyTight μ X atTop ↔ (∃ S : Set (Icc a b), Dense S ∧
      (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S ∧
        ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop) ∧
    (∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ i,
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
          backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i ≤ δ n}) atTop (𝓝 0)) := by
  constructor
  · intro h
    have hw : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
        Tendsto (fun n => μ n {ω | ENNReal.ofReal ε <
          skorokhodModulus (X n ω : Icc a b → E) (δ n)}) atTop (𝓝 0) :=
      fun _ hε _ _ _ hδ => tendsto_measure_skorokhodModulus_of_asymptoticallyTight hab h hε hδ
    exact ⟨⟨univ, dense_univ, mem_univ _, fun t _ => h.apply_skorokhodSpace t⟩,
      ((tendsto_skorokhodModulus_iff_oscillationTimes hab).1 hw).2,
      ((tendsto_skorokhodModulus_iff_oscillationTimes hab).1 hw).1⟩
  · rintro ⟨⟨S, hS, hbS, hmarg⟩, hend, hgap⟩
    refine asymptoticallyTight_skorokhodSpace_of_min_oscillationTimes hab hS hbS hmarg hend
      fun ε hε δ hδ0 hδa hδ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hgap ε hε δ hδ0 hδa hδ) (fun n => zero_le) fun n => measure_mono ?_
    rintro ω ⟨i, hib, hlt⟩
    exact ⟨i, hib, hlt.le⟩

/-- **Tightness through oscillation times, the book's form** (p. 88, "if and only if"): a
sequence of maps `Xₙ` into `D[a, b]` is asymptotically tight for the Skorokhod topology if and
only if
* `Xₙ(t)` is asymptotically tight for every `t` in some dense subset of `[a, b]` containing `b`,
* `Xₙ(b − δₙ) − Xₙ(b−) → 0` in outer probability for every `δₙ ↓ 0`, and
* `supᵢ P*(τ_{n,i} − σ_{n,i−1} < δₙ, τ_{n,i} < b) → 0` for every `ε > 0` and `δₙ ↓ 0`.

The "only if" direction bounds each term of the supremum by the minimum form of
`asymptoticallyTight_skorokhodSpace_iff_oscillationTimes`; the "if" direction is
`asymptoticallyTight_skorokhodSpace_of_oscillationTimes`. Deviations: values in a complete
metric space and `[a, b]` (the book: `ℝ`, `[0, 1]`); arbitrary maps with outer probabilities
and arbitrary measures. -/
theorem asymptoticallyTight_skorokhodSpace_iff_iSup_oscillationTimes [CompleteSpace E]
    (hab : a < b) :
    AsymptoticallyTight μ X atTop ↔ (∃ S : Set (Icc a b), Dense S ∧
      (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S ∧
        ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop) ∧
    (∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ i, μ n {ω |
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) < b ∧
        forwardOscillationTime (IccExtend hab.le (X n ω)) a b ε (i + 1) -
          backwardOscillationTime (IccExtend hab.le (X n ω)) a b ε i < δ n}) atTop (𝓝 0)) := by
  constructor
  · intro h
    obtain ⟨hmarg, hend, hgap⟩ := (asymptoticallyTight_skorokhodSpace_iff_oscillationTimes hab).1 h
    refine ⟨hmarg, hend, fun ε hε δ hδ0 hδa hδ => ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgap ε hε δ hδ0 hδa hδ)
      (fun n => zero_le) fun n => iSup_le fun i => measure_mono ?_
    rintro ω ⟨hib, hlt⟩
    exact ⟨i, hib, hlt.le⟩
  · rintro ⟨⟨S, hS, hbS, hmarg⟩, hend, hsup⟩
    exact asymptoticallyTight_skorokhodSpace_of_oscillationTimes hab hS hbS hmarg hend hsup

/-- **Non-vacuity of Problem 1.14.15** (`tendsto_skorokhodModulus_iff_oscillationTimes`): for a
constant sequence `Xₙ = z` of an arbitrary cadlag path `z` (jumps allowed), `w'(z, δₙ) → 0`
for every `δₙ ↓ 0`, so the left side of the equivalence holds, and with it both conditions of
the right side. -/
example (hab : a < b) (z : SkorokhodSpace (Icc a b) E) :
    ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {_ω | ENNReal.ofReal ε <
        skorokhodModulus (z : Icc a b → E) (δ n)}) atTop (𝓝 0) := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  intro ε hε δ _ _ hδ
  obtain ⟨δ₀, hδ₀, hz⟩ := IsCadlag.exists_skorokhodModulus_le z.isCadlag (half_pos hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hδ.eventually (ge_mem_nhds hδ₀)] with n hn
  have : {_ω : Ω n | ENNReal.ofReal ε < skorokhodModulus (z : Icc a b → E) (δ n)} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ hω => absurd hω (not_lt.2
      ((skorokhodModulus_mono _ hn).trans (hz.trans (ENNReal.ofReal_le_ofReal (by linarith)))))
  exact ((congrArg (μ n) this).trans measure_empty).symm

end Sequences

/-! ### Aldous's condition (1.14.11) -/

section Aldous

variable {a b : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → SkorokhodSpace (Icc a b) E}

/-- **Tightness under Aldous's condition (1.14.11)** (p. 92, the remark after Lemma 1.14.10): a
sequence of maps `Xₙ` into `D[a, b]` with measurable coordinates is asymptotically tight for the
Skorokhod topology if
* `Xₙ(t)` is asymptotically tight for every `t` in a dense subset of `[a, b]` containing `b`
  (condition (i) of Theorem 1.14.8),
* `Xₙ(b − δₙ) − Xₙ(b−) → 0` in probability for every `δₙ ↓ 0` (the second half of (ii)), and
* **Aldous's condition**: `d(Xₙ((τₙ + δₙ) ∧ b), Xₙ(τₙ)) → 0` in probability for every sequence
  of finitely discrete `Xₙ`-stopping times `τₙ` with values in `[a, b]` and every `δₙ ↓ 0`.

As on p. 92, Aldous's condition implies condition (iii) of Theorem 1.14.8 (the minimum of the
two increments is at most the forward one) and the first half of (ii) (take `τₙ = a`).
Deviations (all generalizations, as in `asymptoticallyTight_skorokhodSpace_of_stoppingTimes`):
`[a, b]` and values in a complete separable metric space (the book: `[0, 1]`, `ℝ`); measurable
coordinates and s-finite measures (the book: Borel measurable maps, probability measures);
Aldous's condition only for finitely discrete exact stopping times of the natural filtration
(the book: all `Xₙ`-stopping times). -/
theorem asymptoticallyTight_skorokhodSpace_of_aldous [CompleteSpace E] [∀ n, SFinite (μ n)]
    (hab : a < b) (hX : ∀ n t, Measurable fun ω => X n ω t)
    {S : Set (Icc a b)} (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hend : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0))
    (haldous : ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration hab.le (X n) (hX n)) a b
        (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r <
        dist (IccExtend hab.le (X n ω) (τ n ω + δ n)) (IccExtend hab.le (X n ω) (τ n ω))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  refine asymptoticallyTight_skorokhodSpace_of_stoppingTimes hab hX hS hbS hmarg
    (fun ε hε δ hδ0 hδa hδ => haldous (fun _ _ => a)
      (fun n => isFinitelyDiscreteStoppingTime_const _ ⟨le_rfl, hab.le⟩) δ hδ0 hδa hδ ε hε)
    hend fun τ hτ δ hδ0 hδa hδ v _ _ r hr => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (haldous τ hτ δ hδ0 hδa hδ r hr) (fun n => zero_le) fun n => measure_mono fun ω hω => ?_
  change r < min _ _ at hω
  change r < _
  exact lt_of_lt_of_le hω (min_le_left _ _)

/-- **Tightness under Aldous's condition for Borel measurable maps** (p. 92), the book's form:
the maps `Xₙ` are Borel measurable for the Skorokhod topology (their coordinates are then
measurable by Lemma 1.14.1), the other hypotheses as in
`asymptoticallyTight_skorokhodSpace_of_aldous`. -/
theorem asymptoticallyTight_skorokhodSpace_of_aldous' [CompleteSpace E]
    [MeasurableSpace (SkorokhodSpace (Icc a b) E)] [BorelSpace (SkorokhodSpace (Icc a b) E)]
    [∀ n, SFinite (μ n)] (hab : a < b) (hXm : ∀ n, Measurable (X n))
    {S : Set (Icc a b)} (hS : Dense S) (hbS : (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b) ∈ S)
    (hmarg : ∀ t ∈ S, AsymptoticallyTight μ (fun n ω => X n ω t) atTop)
    (hend : ∀ ε > 0, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ε < dist (X n ω (projIcc a b hab.le (b - δ n)))
        (leftLim (X n ω) ⟨b, right_mem_Icc.2 hab.le⟩)}) atTop (𝓝 0))
    (haldous : ∀ τ : ∀ n, Ω n → ℝ,
      (∀ n, IsFinitelyDiscreteStoppingTime (skorokhodNaturalFiltration hab.le (X n)
        (measurable_apply_of_measurable_skorokhodSpace (hXm n))) a b (τ n)) →
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ → Tendsto δ atTop (𝓝 0) →
      ∀ r > 0, Tendsto (fun n => μ n {ω | r <
        dist (IccExtend hab.le (X n ω) (τ n ω + δ n)) (IccExtend hab.le (X n ω) (τ n ω))})
        atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodSpace_of_aldous hab
    (fun n => measurable_apply_of_measurable_skorokhodSpace (hXm n)) hS hbS hmarg hend haldous

end Aldous

/-! ### A non-vacuity example for Aldous's condition -/

section AldousExample

/-- The path `t ↦ t + u` on `[0, 1]`. -/
private noncomputable def shiftPath (u : ℝ) : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ :=
  SkorokhodSpace.mk (fun t : Icc (0 : ℝ) 1 => (t : ℝ) + u)
    (continuous_subtypeVal.add continuous_const).isCadlag

private theorem IccExtend_shiftPath (u s : ℝ) :
    IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath u) s =
      (projIcc 0 1 zero_le_one s : ℝ) + u := rfl

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Non-vacuity of `asymptoticallyTight_skorokhodSpace_of_aldous`**: the randomly shifted
paths `Xₙ(t) = t + Uₙ` on `[0, 1]`, for measurable `Uₙ` with values in `[0, 1]`, satisfy all its
hypotheses: the marginals lie in `[t, t + 1]`, the increment at `b` is at most `δₙ`, and
Aldous's condition holds pathwise, `|Xₙ((τₙ + δₙ) ∧ 1) − Xₙ(τₙ)| ≤ δₙ`. (A path with a jump at a
deterministic time violates Aldous's condition: take `τₙ` just before the jump.) -/
example [∀ n, SFinite (μ n)] {U : ∀ n, Ω n → ℝ} (hU : ∀ n, Measurable (U n))
    (hUI : ∀ n ω, U n ω ∈ Icc (0 : ℝ) 1) :
    AsymptoticallyTight μ (fun n ω => shiftPath (U n ω)) atTop := by
  have hlip : ∀ u s t : ℝ, dist (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath u) s)
      (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath u) t) ≤ |s - t| := fun u s t => by
    rw [IccExtend_shiftPath, IccExtend_shiftPath, Real.dist_eq, add_sub_add_right_eq_sub]
    exact abs_projIcc_sub_projIcc (zero_le_one : (0 : ℝ) ≤ 1)
  have hleft : ∀ u, leftLim (shiftPath u : Icc (0 : ℝ) 1 → ℝ) ⟨1, right_mem_Icc.2 zero_le_one⟩ =
      IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath u) 1 := fun u => by
    rw [IccExtend_right]
    exact ((continuous_subtypeVal.add continuous_const :
      Continuous fun t : Icc (0 : ℝ) 1 => (t : ℝ) + u).continuousAt.continuousWithinAt).leftLim_eq
  refine asymptoticallyTight_skorokhodSpace_of_aldous (a := 0) (b := 1)
    (X := fun n ω => shiftPath (U n ω)) zero_lt_one (fun n t => ?_) dense_univ (mem_univ _)
    (fun t _ => ?_) (fun ε hε δ hδ0 _ hδ => ?_) (fun τ hτ δ hδ0 _ hδ r hr => ?_)
  · exact measurable_const.add (hU n)
  · intro ε _
    refine ⟨Icc (t : ℝ) (t + 1), isCompact_Icc, fun r hr => ?_⟩
    have : ∀ n, {ω : Ω n | (shiftPath (U n ω)) t ∉ Metric.thickening r (Icc (t : ℝ) (t + 1))} =
        ∅ := fun n => eq_empty_iff_forall_notMem.2 fun ω hω => hω
      (Metric.self_subset_thickening hr _ (show (t : ℝ) + U n ω ∈ Icc (t : ℝ) (t + 1) from
        ⟨by linarith [(hUI n ω).1], by linarith [(hUI n ω).2]⟩))
    simp only [this, measure_empty, limsup_const]
    exact zero_le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ.eventually (gt_mem_nhds hε)] with n hn
    have : {ω : Ω n | ε < dist ((shiftPath (U n ω)) (projIcc 0 1 zero_le_one (1 - δ n)))
        (leftLim (shiftPath (U n ω) : Icc (0 : ℝ) 1 → ℝ) ⟨1, right_mem_Icc.2 zero_le_one⟩)} =
        ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have h : ε < dist ((shiftPath (U n ω)) (projIcc 0 1 zero_le_one (1 - δ n)))
          (leftLim (shiftPath (U n ω) : Icc (0 : ℝ) 1 → ℝ) ⟨1, right_mem_Icc.2 zero_le_one⟩) :=
          hω
        have h' : ε < dist (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath (U n ω)) (1 - δ n))
            (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath (U n ω)) 1) := by
          rw [← hleft]; exact h
        have := hlip (U n ω) (1 - δ n) 1
        rw [show 1 - δ n - 1 = -δ n by ring, abs_neg, abs_of_pos (hδ0 n)] at this
        linarith
    exact ((congrArg (μ n) this).trans measure_empty).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ.eventually (gt_mem_nhds hr)] with n hn
    have : {ω : Ω n | r <
        dist (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath (U n ω)) (τ n ω + δ n))
        (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath (U n ω)) (τ n ω))} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have h : r < dist (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath (U n ω)) (τ n ω + δ n))
          (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (shiftPath (U n ω)) (τ n ω)) := hω
        have := hlip (U n ω) (τ n ω + δ n) (τ n ω)
        rw [add_sub_cancel_left, abs_of_pos (hδ0 n)] at this
        linarith
    exact ((congrArg (μ n) this).trans measure_empty).symm

/-- The scaled jump path `c · 1{u ≤ ·}` on `[0, 1]`. -/
private noncomputable def scaledJump (c u : ℝ) : SkorokhodSpace (Icc (0 : ℝ) 1) ℝ :=
  SkorokhodSpace.mk (fun t => c * unitJump u t)
    ((isCadlag_unitJump u).continuous_comp (continuous_const_mul c))

private theorem scaledJump_mem (c u : ℝ) (hc : 0 ≤ c) (t : Icc (0 : ℝ) 1) :
    scaledJump c u t ∈ Icc 0 c := by
  change c * unitJump u t ∈ Icc 0 c
  simp only [unitJump, indicator_apply, mem_ofPred_eq]
  split_ifs <;> simp [hc]

/-- **A random non-vacuity example for `asymptoticallyTight_skorokhodSpace_of_aldous` with
jumps**: `Xₙ = (n + 1)⁻¹ · 1{Uₙ ≤ ·}` on `[0, 1]`, for arbitrary measurable random jump times
`Uₙ`. All values lie in `[0, (n + 1)⁻¹]`, so every increment in Aldous's condition and at `b`
is at most `(n + 1)⁻¹`, and the marginals lie in `[0, 1]`. (A jump of fixed size at a
deterministic time would violate Aldous's condition.) -/
example [∀ n, SFinite (μ n)] {U : ∀ n, Ω n → ℝ} (hU : ∀ n, Measurable (U n)) :
    AsymptoticallyTight μ (fun n ω => scaledJump (1 / ((n : ℝ) + 1)) (U n ω)) atTop := by
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hct : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hext : ∀ n u s, IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (scaledJump (c n) u) s ∈
      Icc 0 (c n) := fun n u s => scaledJump_mem _ _ (hc0 n) _
  have hleft : ∀ n u, leftLim (scaledJump (c n) u : Icc (0 : ℝ) 1 → ℝ)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ ∈ Icc 0 (c n) := fun n u =>
    isClosed_Icc.mem_of_tendsto (IsCadlag.tendsto_IccExtend_nhdsLT zero_le_one
      (scaledJump (c n) u).isCadlag (t := 1) ⟨zero_lt_one, le_rfl⟩)
      (Eventually.of_forall fun s => hext n u s)
  have hdist : ∀ n {x y : ℝ}, x ∈ Icc 0 (c n) → y ∈ Icc 0 (c n) → dist x y ≤ c n :=
    fun n x y hx hy => by
      rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hevent : ∀ r > 0, ∀ᶠ n in atTop, c n < r := fun r hr => hct.eventually (gt_mem_nhds hr)
  refine asymptoticallyTight_skorokhodSpace_of_aldous (a := 0) (b := 1)
    (X := fun n ω => scaledJump (c n) (U n ω)) zero_lt_one (fun n t => ?_) dense_univ
    (mem_univ _) (fun t _ => ?_) (fun ε hε δ _ _ _ => ?_) (fun τ _ δ _ _ _ r hr => ?_)
  · change Measurable fun ω => c n * unitJump (U n ω) t
    simp only [unitJump, indicator_apply, mem_ofPred_eq]
    exact (Measurable.ite (measurableSet_le (hU n) measurable_const) measurable_const
      measurable_const).const_mul _
  · intro ε _
    refine ⟨Icc 0 1, isCompact_Icc, fun r hr => ?_⟩
    have : ∀ n, {ω : Ω n | (scaledJump (c n) (U n ω)) t ∉
        Metric.thickening r (Icc (0 : ℝ) 1)} = ∅ := fun n =>
      eq_empty_iff_forall_notMem.2 fun ω hω => hω (Metric.self_subset_thickening hr _ (by
        have h := scaledJump_mem (c n) (U n ω) (hc0 n) t
        have hc1 : c n ≤ 1 := by
          rw [hc]; exact (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
        exact ⟨h.1, h.2.trans hc1⟩))
    simp only [this, measure_empty, limsup_const]
    exact zero_le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hevent ε hε] with n hn
    have : {ω : Ω n | ε < dist ((scaledJump (c n) (U n ω)) (projIcc 0 1 zero_le_one (1 - δ n)))
        (leftLim (scaledJump (c n) (U n ω) : Icc (0 : ℝ) 1 → ℝ)
          ⟨1, right_mem_Icc.2 zero_le_one⟩)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have h := hdist n (scaledJump_mem (c n) (U n ω) (hc0 n)
          (projIcc 0 1 zero_le_one (1 - δ n))) (hleft n (U n ω))
        exact absurd hω (not_lt.2 (h.trans hn.le))
    exact ((congrArg (μ n) this).trans measure_empty).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hevent r hr] with n hn
    have : {ω : Ω n | r <
        dist (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (scaledJump (c n) (U n ω)) (τ n ω + δ n))
        (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (scaledJump (c n) (U n ω)) (τ n ω))} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω hω => by
        have h := hdist n (hext n (U n ω) (τ n ω + δ n)) (hext n (U n ω) (τ n ω))
        exact absurd hω (not_lt.2 (h.trans hn.le))
    exact ((congrArg (μ n) this).trans measure_empty).symm

end AldousExample

end EmpiricalProcess
