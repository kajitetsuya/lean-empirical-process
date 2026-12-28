/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Bracketing.Defs
import EmpiricalProcess.Entropy.Packing
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Chapter 2.1: limits along sequences, total boundedness, entropy comparisons

van der Vaart and Wellner (2023), §2.1, pp. 129–143.

## Main results

* Problems 2.1.5 and 2.1.6 (p. 143), for functions `aₙ : ℝ → [0, ∞]` of which only the values at
  `δ > 0` matter (the book takes `aₙ : (0, 1] → [0, ∞)`). With
  (i) `aₙ(δₙ) → 0` for every nonincreasing `δₙ → 0`, `δₙ > 0` (the book's `δₙ ↓ 0`);
  (ii) `lim_{δ ↓ 0} limsup_n aₙ(δ) = 0`;
  (iii) `aₙ(δₙ) → 0` for some nonincreasing `δₙ → 0`, `δₙ > 0`:
  `tendsto_limsup_of_forall_antitone_tendsto` ((i) ⇒ (ii) for arbitrary `aₙ`),
  `tendsto_limsup_of_forall_tendsto` (the same from all sequences `δₙ → 0⁺`, the "if" direction
  of Problem 2.1.5), `exists_tendsto_of_tendsto_limsup` ((ii) ⇒ (iii)),
  `forall_tendsto_of_tendsto_limsup` ((ii) ⇒ (i) for nondecreasing `aₙ`, along every
  `δₙ → 0⁺`), `exists_antitone_limsup_eq` (the first statement of Problem 2.1.5), and the
  counterexamples `not_tendsto_limsup_indicatorInvSuccLt` ((iii) ⇏ (ii) even for nondecreasing
  `aₙ`) and `not_forall_tendsto_indicatorLeInvSucc` ((ii) ⇏ (i)). The diagonal sequences of
  the book's hint are `exists_monotone_tendsto_frequently` and
  `exists_monotone_tendsto_eventually`.
* `asymptoticEquicontinuity_iff_forall_tendsto` (p. 139 with Problem 2.1.5): condition (2.1.8)
  holds if and only if `‖Zₙ‖_{T_{δₙ}} → 0` in outer probability for every `δₙ ↓ 0`, for
  arbitrary processes `Zₙ` on a set `T` and any `d` in place of the semimetric (each `Zₙ` on its
  own measure); `forall_exists_eventually_measure_le_iff` for monotone families of events;
  `isDonskerL2_iff_forall_tendsto`: the library's `L₂(P)` Donsker predicate in this form.
* Problem 2.1.1 (p. 142): `variance_net_of_eLpNorm_net`, `eLpNorm_net_of_variance_net`,
  `eLpNorm_net_iff_variance_net` (total boundedness in `L₂(P)` and for `ρ_P`, with nets inside
  the class; `ρ_P` through `Var_P(f − g)` as elsewhere in the library).
* The comparison of covering and bracketing numbers (p. 132):
  `eLpNorm_sub_midpoint_lt_of_isBracketCover` (`N(ε, 𝓕, L_r(Q)) ≤ N_[](2ε, 𝓕, L_r(Q))`,
  stated as the existence of a cover by balls around the bracket midpoints, since the library
  has no `L_r(Q)` covering-number definition) and `lpPackingNumber_le_bracketingNumber`
  (`D(ε) ≤ N_[](ε)`, derived from the argument on p. 132), for every `r` and any bracketing
  structure whose sizes dominate the `L_r(Q)` size.
* Problem 2.1.7 (p. 143): `packingNumber_closedBall_le` (`D(ε, B(x, R)) ≤ ((2R + ε)/ε)^d` for
  every `ε > 0`) and `packingNumber_closedBall_le_three_mul` (`≤ (3R/ε)^d` for `ε ≤ R`), in any
  finite-dimensional real normed space.

## Deviations and conventions

* Problems 2.1.5–2.1.6 are stated in `[0, ∞]`. The counterexamples are essentially the book's
  `1{n > m}` construction, shifted by one index: `1{δ > 1/(n + 1)}` and `1{δ ≤ 1/(n + 1)}`.
* The comparisons of entropy numbers assume the members of the class (and, for the midpoints,
  the bracket endpoints) a.e. strongly measurable, because Mathlib's `eLpNorm` is `∞` for other
  functions; the book's classes consist of measurable functions.

## Not formalized here

* The rest of §2.1 is an overview of later chapters. Definition 2.1.6 and Example 2.1.3 are
  elsewhere in the library; Definition 2.1.5 corresponds to Mathlib's covering numbers and the
  library's `lpPackingNumber`, and Example 2.1.4 (classes of sets as indicator classes) is
  definitional; neither is cited by number in the library. Problem 2.1.4 (Brownian motion
  `𝔾(f) + ξ Pf`), Examples 2.1.9–2.1.10 (central limit theorems in Banach spaces as Donsker
  statements) and Proposition 2.1.11 (cited by the book from the Banach-space literature, not
  proved there) are not formalized. The sufficiency halves of Problems 2.1.2–2.1.3 and the
  `ρ_P` form of the characterization on p. 139 are in
  `EmpiricalProcess.Donsker.CharacterizationSufficiency`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Diagonal sequences -/

section Diagonal

/-- The diagonal index `k(n) = max {m ≤ n : N m ≤ n}` of a sequence of thresholds `N`. -/
noncomputable def diagIndex (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => N m ≤ n) n

theorem diagIndex_monotone (N : ℕ → ℕ) : Monotone (diagIndex N) := fun _ _ h =>
  Nat.findGreatest_mono (fun _ hm => hm.trans h) h

theorem le_diagIndex {N : ℕ → ℕ} (hN : StrictMono N) {m n : ℕ} (h : N m ≤ n) :
    m ≤ diagIndex N n :=
  Nat.le_findGreatest ((hN.id_le m).trans h) h

theorem apply_diagIndex_le {N : ℕ → ℕ} {n : ℕ} (h : N 0 ≤ n) : N (diagIndex N n) ≤ n :=
  Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) h

theorem diagIndex_apply {N : ℕ → ℕ} (hN : StrictMono N) (m : ℕ) : diagIndex N (N m) = m :=
  le_antisymm (hN.le_iff_le.1 (apply_diagIndex_le (hN.monotone (Nat.zero_le m))))
    (le_diagIndex hN le_rfl)

theorem tendsto_diagIndex {N : ℕ → ℕ} (hN : StrictMono N) : Tendsto (diagIndex N) atTop atTop :=
  tendsto_atTop.2 fun m => eventually_atTop.2 ⟨N m, fun _ hn => le_diagIndex hN hn⟩

/-- **Diagonal selection, frequent form** (the construction in the hint to Problem 2.1.6,
p. 143): if for every `m` the property `p m n` holds for infinitely many `n`, there is a
nondecreasing `k(n) → ∞` with `p (k n) n` for infinitely many `n`. -/
theorem exists_monotone_tendsto_frequently {p : ℕ → ℕ → Prop}
    (h : ∀ m, ∃ᶠ n in atTop, p m n) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ ∃ᶠ n in atTop, p (k n) n := by
  choose g hg hpg using fun m a => frequently_atTop.1 (h m) a
  let N : ℕ → ℕ := fun m => Nat.rec (g 0 0) (fun m Nm => g (m + 1) (Nm + 1)) m
  have hN0 : N 0 = g 0 0 := rfl
  have hNs : ∀ m, N (m + 1) = g (m + 1) (N m + 1) := fun _ => rfl
  have hNp : ∀ m, p m (N m) := by
    intro m; cases m with
    | zero => rw [hN0]; exact hpg 0 0
    | succ m => rw [hNs]; exact hpg _ _
  have hNm : StrictMono N := strictMono_nat_of_lt_succ fun m => by
    rw [hNs]; exact Nat.lt_of_succ_le (hg _ _)
  refine ⟨diagIndex N, diagIndex_monotone N, tendsto_diagIndex hNm, ?_⟩
  refine frequently_atTop.2 fun a => ⟨N a, hNm.id_le a, ?_⟩
  rw [diagIndex_apply hNm]; exact hNp a

/-- **Diagonal selection, eventual form** (the construction in the hint to Problem 2.1.6,
(ii) ⇒ (iii), p. 143): if for every `m` the property `q m n` holds for all large `n`, there is
a nondecreasing `k(n) → ∞` with `q (k n) n` for all large `n`. -/
theorem exists_monotone_tendsto_eventually {q : ℕ → ℕ → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, q m n) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, q (k n) n := by
  choose M hM using fun m => eventually_atTop.1 (h m)
  let N : ℕ → ℕ := fun m => Nat.rec (M 0) (fun m Nm => max (M (m + 1)) (Nm + 1)) m
  have hN0 : N 0 = M 0 := rfl
  have hNs : ∀ m, N (m + 1) = max (M (m + 1)) (N m + 1) := fun _ => rfl
  have hNM : ∀ m, M m ≤ N m := by
    intro m; cases m with
    | zero => rw [hN0]
    | succ m => rw [hNs]; exact le_max_left _ _
  have hNm : StrictMono N := strictMono_nat_of_lt_succ fun m => by
    rw [hNs]; exact Nat.lt_of_succ_le (le_max_right _ _)
  refine ⟨diagIndex N, diagIndex_monotone N, tendsto_diagIndex hNm,
    eventually_atTop.2 ⟨N 0, fun n hn => hM _ n ((hNM _).trans (apply_diagIndex_le hn))⟩⟩

end Diagonal

/-! ### Problems 2.1.5 and 2.1.6 -/

section Limits

theorem tendsto_one_div_add_one_nhdsGT :
    Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun m => by simp only [mem_Ioi]; positivity⟩

/-- **Problem 2.1.6, (i) ⇒ (ii)** (p. 143): if `aₙ(δₙ) → 0` for every nonincreasing sequence
`δₙ → 0` with `δₙ > 0`, then `lim_{δ ↓ 0} limsup_n aₙ(δ) = 0`. No monotonicity of `aₙ` is
needed. The proof is the book's: if (ii) fails, choose `δ_m ↓ 0` with
`limsup_n aₙ(δ_m) > ε` (recursively, so that the sequence decreases) and splice it along a
diagonal `k(n) → ∞`. -/
theorem tendsto_limsup_of_forall_antitone_tendsto {a : ℕ → ℝ → ℝ≥0∞}
    (h : ∀ δ : ℕ → ℝ, Antitone δ → Tendsto δ atTop (𝓝[>] 0) →
      Tendsto (fun n => a n (δ n)) atTop (𝓝 0)) :
    Tendsto (fun δ => limsup (fun n => a n δ) atTop) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hne
  rw [not_eventually] at hne
  simp only [not_le] at hne
  have hsel : ∀ (m : ℕ) (c : ℝ), 0 < c → ∃ δ : ℝ, δ ∈ Ioo 0 (min ((1 : ℝ) / (m + 1)) c) ∧
      ε < limsup (fun n => a n δ) atTop := fun m c hc =>
    (hne.and_eventually (Ioo_mem_nhdsGT (lt_min (by positivity) hc))).exists.imp
      fun _ h => ⟨h.2, h.1⟩
  choose! g hgI hgε using hsel
  let δ : ℕ → ℝ := fun m => Nat.rec (g 0 1) (fun m d => g (m + 1) d) m
  have hδ0 : δ 0 = g 0 1 := rfl
  have hδs : ∀ m, δ (m + 1) = g (m + 1) (δ m) := fun _ => rfl
  have hpos : ∀ m, 0 < δ m ∧ δ m < (1 : ℝ) / (m + 1) ∧ ε < limsup (fun n => a n (δ m)) atTop := by
    intro m
    induction m with
    | zero =>
      rw [hδ0]
      exact ⟨(hgI 0 1 one_pos).1, ((hgI 0 1 one_pos).2.trans_le (min_le_left _ _)),
        hgε 0 1 one_pos⟩
    | succ m ih =>
      rw [hδs]
      have h1 := hgI (m + 1) (δ m) ih.1
      refine ⟨h1.1, ?_, hgε _ _ ih.1⟩
      have := h1.2.trans_le (min_le_left _ _)
      push_cast at this ⊢
      exact this
  have hanti : Antitone δ := antitone_nat_of_succ_le fun m => by
    rw [hδs]; exact ((hgI (m + 1) (δ m) (hpos m).1).2.trans_le (min_le_right _ _)).le
  have hδ : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => (hpos m).1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun m => (hpos m).1.le) fun m => (hpos m).2.1.le
  obtain ⟨k, hkm, hk, hfr⟩ := exists_monotone_tendsto_frequently
    (p := fun m n => ε < a n (δ m)) fun m => frequently_lt_of_lt_limsup (by isBoundedDefault)
      (hpos m).2.2
  have hlim := h _ (hanti.comp_monotone hkm) (hδ.comp hk)
  exact hfr ((ENNReal.tendsto_nhds_zero.1 hlim ε hε).mono fun n hn => not_lt.2 hn)

/-- **Problem 2.1.5, "if" direction, and Problem 2.1.6, (i) ⇒ (ii), for all sequences**
(p. 143): if `aₙ(δₙ) → 0` for every sequence `δₙ → 0` with `δₙ > 0`, then
`lim_{δ ↓ 0} limsup_n aₙ(δ) = 0`. A consequence of `tendsto_limsup_of_forall_antitone_tendsto`;
no monotonicity of `aₙ` is needed. -/
theorem tendsto_limsup_of_forall_tendsto {a : ℕ → ℝ → ℝ≥0∞}
    (h : ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) → Tendsto (fun n => a n (δ n)) atTop (𝓝 0)) :
    Tendsto (fun δ => limsup (fun n => a n δ) atTop) (𝓝[>] 0) (𝓝 0) :=
  tendsto_limsup_of_forall_antitone_tendsto fun δ _ hδ => h δ hδ

/-- **Problem 2.1.6, (ii) ⇒ (i) for nondecreasing functions** (p. 143; the "only if" direction of
Problem 2.1.5): if each `aₙ` is nondecreasing on `(0, ∞)` and `lim_{δ ↓ 0} limsup_n aₙ(δ) = 0`,
then `aₙ(δₙ) → 0` for every `δₙ → 0` with `δₙ > 0`, nonincreasing or not. -/
theorem forall_tendsto_of_tendsto_limsup {a : ℕ → ℝ → ℝ≥0∞}
    (hmono : ∀ n, MonotoneOn (a n) (Ioi 0))
    (h : Tendsto (fun δ => limsup (fun n => a n δ) atTop) (𝓝[>] 0) (𝓝 0))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] 0)) :
    Tendsto (fun n => a n (δ n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ₀, hlt, hδ₀⟩ := ((h.eventually (Iio_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hev := eventually_lt_of_limsup_lt hlt
  filter_upwards [hev, hδ (Ioo_mem_nhdsGT hδ₀)] with n hn hδn
  exact (hmono n hδn.1 hδ₀ hδn.2.le).trans hn.le

/-- **Problem 2.1.6, (ii) ⇒ (iii)** (p. 143): if `lim_{δ ↓ 0} limsup_n aₙ(δ) = 0`, then
`aₙ(δₙ) → 0` for some nonincreasing `δₙ → 0` with `δₙ > 0`. No monotonicity of `aₙ` is
needed. -/
theorem exists_tendsto_of_tendsto_limsup {a : ℕ → ℝ → ℝ≥0∞}
    (h : Tendsto (fun δ => limsup (fun n => a n δ) atTop) (𝓝[>] 0) (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Antitone δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
      Tendsto (fun n => a n (δ n)) atTop (𝓝 0) := by
  set A : ℝ → ℝ≥0∞ := fun δ => limsup (fun n => a n δ) atTop
  set e : ℕ → ℝ := fun m => (1 : ℝ) / (m + 1)
  have he : Tendsto e atTop (𝓝[>] 0) := tendsto_one_div_add_one_nhdsGT
  have heA : Antitone e := fun m m' h => by
    simp only [e]; gcongr
  set c : ℕ → ℝ≥0∞ := fun m => ((m : ℝ≥0∞) + 1)⁻¹
  have hc : Tendsto c atTop (𝓝 0) := by
    refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
    simp [c]
  have hq : ∀ m, ∀ᶠ n in atTop, a n (e m) ≤ A (e m) + c m := by
    intro m
    rcases eq_or_ne (A (e m)) ⊤ with htop | htop
    · exact Eventually.of_forall fun n => by rw [htop, top_add]; exact le_top
    · refine (eventually_lt_of_limsup_lt (ENNReal.lt_add_right htop ?_)).mono fun n hn => hn.le
      simp [c]
  obtain ⟨k, hkm, hk, hev⟩ := exists_monotone_tendsto_eventually hq
  refine ⟨fun n => e (k n), heA.comp_monotone hkm, he.comp hk, ?_⟩
  have hlim : Tendsto (fun n => A (e (k n)) + c (k n)) atTop (𝓝 0) := by
    simpa using (h.comp (he.comp hk)).add (hc.comp hk)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hev

/-- **Problem 2.1.5, first statement** (p. 143): if each `aₙ` is nondecreasing on `(0, ∞)`,
then `L = lim_{δ ↓ 0} limsup_n aₙ(δ)` exists, and there are nonincreasing `δₙ → 0`, `δₙ > 0`,
with `limsup_n aₙ(δₙ) = L`. -/
theorem exists_antitone_limsup_eq {a : ℕ → ℝ → ℝ≥0∞}
    (hmono : ∀ n, MonotoneOn (a n) (Ioi 0)) :
    ∃ L : ℝ≥0∞, Tendsto (fun δ => limsup (fun n => a n δ) atTop) (𝓝[>] 0) (𝓝 L) ∧
      ∃ δ : ℕ → ℝ, Antitone δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
        limsup (fun n => a n (δ n)) atTop = L := by
  set A : ℝ → ℝ≥0∞ := fun δ => limsup (fun n => a n δ) atTop
  have hAm : MonotoneOn A (Ioi 0) := fun x hx y hy hxy =>
    limsup_le_limsup (Eventually.of_forall fun n => hmono n hx hy hxy)
  set L : ℝ≥0∞ := ⨅ δ ∈ Ioi (0 : ℝ), A δ
  have hLA : ∀ δ : ℝ, 0 < δ → L ≤ A δ := fun δ hδ => iInf₂_le δ hδ
  have hlimA : Tendsto A (𝓝[>] 0) (𝓝 L) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · exact eventually_nhdsWithin_of_forall fun δ hδ => hb.trans_le (hLA δ hδ)
    · obtain ⟨δ₀, hδ₀, hlt⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ A δ₀ < b := by
        have := hb
        simp only [L, iInf_lt_iff] at this
        obtain ⟨δ₀, hδ₀, hlt⟩ := this
        exact ⟨δ₀, hδ₀, hlt⟩
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      exact (hAm hδ.1 hδ₀ hδ.2.le).trans_lt hlt
  refine ⟨L, hlimA, ?_⟩
  set e : ℕ → ℝ := fun m => (1 : ℝ) / (m + 1)
  have he : Tendsto e atTop (𝓝[>] 0) := tendsto_one_div_add_one_nhdsGT
  have heA : Antitone e := fun m m' h => by
    simp only [e]; gcongr
  -- the upper bound holds along every sequence
  have hup : ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) → limsup (fun n => a n (δ n)) atTop ≤ L := by
    intro δ hδ
    refine le_of_forall_gt fun b hb => ?_
    obtain ⟨δ₀, hlt, hδ₀⟩ :=
      ((hlimA.eventually (Iio_mem_nhds hb)).and self_mem_nhdsWithin).exists
    refine lt_of_le_of_lt (limsup_le_limsup ?_) hlt
    filter_upwards [hδ (Ioo_mem_nhdsGT hδ₀)] with n hn
    exact hmono n hn.1 hδ₀ hn.2.le
  rcases eq_or_ne L 0 with hL0 | hL0
  · exact ⟨e, heA, he, le_antisymm (hup e he) (by rw [hL0]; exact zero_le)⟩
  obtain ⟨u, -, huI, hu⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 hL0)
  obtain ⟨k, hkm, hk, hfr⟩ := exists_monotone_tendsto_frequently
    (p := fun m n => u m < a n (e m)) fun m => frequently_lt_of_lt_limsup
      (by isBoundedDefault) ((huI m).2.trans_le (hLA (e m) (by positivity)))
  refine ⟨fun n => e (k n), heA.comp_monotone hkm, he.comp hk,
    le_antisymm (hup _ (he.comp hk)) (le_of_forall_lt_imp_le_of_dense fun b hb => ?_)⟩
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  exact (hfr.and_eventually ((hu.comp hk).eventually (Ioi_mem_nhds hb))).mono
    fun n hn => (hn.2.trans hn.1).le


/-! ### The counterexamples of Problem 2.1.6 -/

/-- `aₙ(δ) = 1{δ > 1/(n + 1)}`: nondecreasing in `δ`, with `aₙ(1/(n + 1)) = 0` but
`limsup_n aₙ(δ) = 1` for every `δ > 0` (the first counterexample of Problem 2.1.6, p. 143, in a
form of the book's `1{n > m}` array, shifted by one index). -/
noncomputable def indicatorInvSuccLt (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  if 1 / ((n : ℝ) + 1) < δ then 1 else 0

/-- `aₙ(δ) = 1{δ ≤ 1/(n + 1)}`: `limsup_n aₙ(δ) = 0` for every `δ > 0`, but
`aₙ(1/(n + 1)) = 1` (the second counterexample of Problem 2.1.6, p. 143, in the form of the
book's `1 − 1{n > m}`, shifted by one index). -/
noncomputable def indicatorLeInvSucc (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  if δ ≤ 1 / ((n : ℝ) + 1) then 1 else 0

theorem indicatorInvSuccLt_monotone (n : ℕ) : Monotone (indicatorInvSuccLt n) := by
  intro x y hxy
  unfold indicatorInvSuccLt
  split_ifs with hx hy
  · exact le_rfl
  · exact absurd (hx.trans_le hxy) hy
  · exact zero_le
  · exact le_rfl

theorem eventually_one_div_lt {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
  (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (Iio_mem_nhds hδ)

/-- **Problem 2.1.6, (iii) does not imply (ii), even for nondecreasing functions** (p. 143):
`indicatorInvSuccLt` is nondecreasing and `indicatorInvSuccLt n (1/(n + 1)) = 0` along
`δₙ = 1/(n + 1) ↓ 0`, but
`lim_{δ ↓ 0} limsup_n indicatorInvSuccLt n δ ≠ 0`. -/
theorem not_tendsto_limsup_indicatorInvSuccLt :
    (∀ n, Monotone (indicatorInvSuccLt n)) ∧ Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) ∧
      (∀ n : ℕ, indicatorInvSuccLt n (1 / ((n : ℝ) + 1)) = 0) ∧
      ¬ Tendsto (fun δ => limsup (fun n => indicatorInvSuccLt n δ) atTop) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨indicatorInvSuccLt_monotone, fun m m' h => by dsimp only; gcongr,
    tendsto_one_div_add_one_nhdsGT, fun n => by simp [indicatorInvSuccLt], fun h => ?_⟩
  have h1 : ∀ δ ∈ Ioi (0 : ℝ), limsup (fun n => indicatorInvSuccLt n δ) atTop = 1 := fun δ hδ => by
    rw [limsup_congr ((eventually_one_div_lt hδ).mono fun n hn =>
      show indicatorInvSuccLt n δ = 1 by rw [indicatorInvSuccLt, ite_eq_left hn]), limsup_const]
  have h1' : Tendsto (fun δ => limsup (fun n => indicatorInvSuccLt n δ) atTop) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun δ hδ => (h1 δ hδ).symm)
  exact one_ne_zero (tendsto_nhds_unique h1' h)

/-- **Problem 2.1.6, (ii) does not imply (i)** (p. 143):
`lim_{δ ↓ 0} limsup_n indicatorLeInvSucc n δ = 0`, but `indicatorLeInvSucc n (1/(n + 1)) = 1`
along the nonincreasing `δₙ = 1/(n + 1) ↓ 0`. -/
theorem not_forall_tendsto_indicatorLeInvSucc :
    Tendsto (fun δ => limsup (fun n => indicatorLeInvSucc n δ) atTop) (𝓝[>] 0) (𝓝 0) ∧
      ¬ ∀ δ : ℕ → ℝ, Antitone δ → Tendsto δ atTop (𝓝[>] 0) →
        Tendsto (fun n => indicatorLeInvSucc n (δ n)) atTop (𝓝 0) := by
  refine ⟨?_, fun h => ?_⟩
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun δ hδ => ?_)
    show 0 = limsup _ _
    rw [limsup_congr ((eventually_one_div_lt hδ).mono fun n hn =>
      show indicatorLeInvSucc n δ = 0 by
        rw [indicatorLeInvSucc, ite_eq_right (not_le.2 hn)]), limsup_const]
  · have h1 := h _ (fun m m' hmm => by gcongr) tendsto_one_div_add_one_nhdsGT
    simp only [indicatorLeInvSucc, le_refl, ite_true] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-! ### Asymptotic equicontinuity along sequences -/

/-- An `ε`-`δ` form of `lim_{δ ↓ 0} limsup_n aₙ(δ) = 0` for nondecreasing `aₙ`. -/
theorem forall_exists_eventually_le_iff {a : ℕ → ℝ → ℝ≥0∞}
    (hmono : ∀ n, MonotoneOn (a n) (Ioi 0)) :
    (∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, a n δ ≤ η) ↔
      Tendsto (fun δ => limsup (fun n => a n δ) atTop) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨δ₀, hδ₀, hev⟩ := h η hη
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    refine limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn => ?_)
    exact (hmono n hδ.1 hδ₀ hδ.2.le).trans hn
  · intro h η hη
    obtain ⟨δ₀, hlt, hδ₀⟩ := ((h.eventually (Iio_mem_nhds hη)).and self_mem_nhdsWithin).exists
    exact ⟨δ₀, hδ₀, (eventually_lt_of_limsup_lt hlt).mono fun _ hn => hn.le⟩

/-- **Asymptotic equicontinuity along sequences, for events** (p. 139 and Problem 2.1.5,
p. 143): for events `Eₙ(δ)` nondecreasing in `δ` and measures `μₙ` (outer measures of arbitrary
sets), `∀ η > 0, ∃ δ > 0, μₙ(Eₙ(δ)) ≤ η` for all large `n` if and only if `μₙ(Eₙ(δₙ)) → 0`
for every nonincreasing `δₙ → 0`, `δₙ > 0`. -/
theorem forall_exists_eventually_measure_le_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) {E : ℕ → ℝ → Set Ω} (hE : ∀ n, Monotone (E n)) :
    (∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, μ n (E n δ) ≤ η) ↔
      ∀ δ : ℕ → ℝ, Antitone δ → Tendsto δ atTop (𝓝[>] 0) →
        Tendsto (fun n => μ n (E n (δ n))) atTop (𝓝 0) := by
  have hmono : ∀ n, MonotoneOn (fun δ => μ n (E n δ)) (Ioi 0) := fun n _ _ _ _ hxy =>
    measure_mono (hE n hxy)
  rw [forall_exists_eventually_le_iff (a := fun n δ => μ n (E n δ)) hmono]
  exact ⟨fun h δ _ hδ => forall_tendsto_of_tendsto_limsup hmono h hδ,
    fun h => tendsto_limsup_of_forall_antitone_tendsto (a := fun n δ => μ n (E n δ)) h⟩

/-- **Asymptotic equicontinuity along sequences** (van der Vaart and Wellner (2023), p. 139,
with Problem 2.1.5, p. 143): for processes `Zₙ` indexed by a set `T` and any function `d` on
`T × T` (the book: a semimetric, and `Zₙ = 𝔾ₙ`), the asymptotic equicontinuity condition
(2.1.8) in outer probability, `∀ x, η > 0, ∃ δ > 0`,
`P*(sup_{d(s, t) < δ} |Zₙ(s) − Zₙ(t)| > x) ≤ η` eventually, holds if and only if
`sup_{d(s, t) < δₙ} |Zₙ(s) − Zₙ(t)| → 0` in outer probability for every nonincreasing
`δₙ → 0`, `δₙ > 0`. Each `Zₙ` may live on its own measure `μₙ`. -/
theorem asymptoticEquicontinuity_iff_forall_tendsto {T Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (d : T → T → ℝ) (Z : ℕ → T → Ω → ℝ) :
    (∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ n {ω | ∃ s t, d s t < δ ∧ x < |Z n s ω - Z n t ω|} ≤ η) ↔
    ∀ δ : ℕ → ℝ, Antitone δ → Tendsto δ atTop (𝓝[>] 0) → ∀ x : ℝ, 0 < x →
      Tendsto (fun n => μ n {ω | ∃ s t, d s t < δ n ∧ x < |Z n s ω - Z n t ω|}) atTop
        (𝓝 0) := by
  have hE : ∀ x : ℝ, ∀ n, Monotone fun δ : ℝ =>
      {ω | ∃ s t, d s t < δ ∧ x < |Z n s ω - Z n t ω|} := fun _ _ _ _ h _ ⟨s, t, h1, h2⟩ =>
    ⟨s, t, h1.trans_le h, h2⟩
  simp_rw [fun x => forall_exists_eventually_measure_le_iff μ (hE x)]
  exact ⟨fun h δ ha hδ x hx => h x hx δ ha hδ, fun h x hx δ ha hδ => h δ ha hδ x hx⟩

/-- **The library's `L₂(P)` Donsker predicate along sequences** (p. 139, with Problem 2.1.5,
p. 143): `𝓕` satisfies `IsDonskerL2` if and only if its members are in `L₂(P)`, it is totally
bounded in `L₂(P)`, and `‖𝔾ₙ‖_{𝓕_{δₙ}} → 0` in outer probability for every nonincreasing
`δₙ → 0`, `δₙ > 0`, where `𝓕_δ = {f − g : f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ}`. -/
theorem isDonskerL2_iff_forall_tendsto {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} :
    IsDonskerL2 P 𝓕 ↔ (∀ f ∈ 𝓕, MemLp f 2 P) ∧
      (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε) ∧
      ∀ δ : ℕ → ℝ, Antitone δ → Tendsto δ atTop (𝓝[>] 0) → ∀ x : ℝ, 0 < x →
        Tendsto (fun n => canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
          eLpNorm (f - g) 2 P < ENNReal.ofReal (δ n) ∧
          x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hE : ∀ x : ℝ, ∀ n : ℕ, Monotone fun δ : ℝ => {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
      eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
      x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} :=
    fun _ _ _ _ h _ ⟨f, hf, g, hg, h1, h2⟩ =>
      ⟨f, hf, g, hg, h1.trans_le (ENNReal.ofReal_le_ofReal h), h2⟩
  unfold IsDonskerL2
  simp_rw [fun x => forall_exists_eventually_measure_le_iff (fun _ => canonLaw P) (hE x)]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h δ ha hδ x hx => h x hx δ ha hδ, fun h x hx δ ha hδ => h δ ha hδ x hx⟩

end Limits

/-! ### Problem 2.1.1: total boundedness in `L₂(P)` and for `ρ_P` -/

section TotalBoundedness

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Problem 2.1.1, first statement** (p. 142): a class of `L₂(P)` functions that is totally
bounded in `L₂(P)` (finite nets inside the class) is totally bounded for the variance
semimetric `ρ_P(f, g) = sd_P(f − g)`, written through its square: `Var_P(f − g) < ε` stands for
`ρ_P(f, g) < √ε`. -/
theorem variance_net_of_eLpNorm_net {𝓕 : Set (𝒳 → ℝ)} (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε := by
  intro ε hε
  obtain ⟨S, hS, hcov⟩ := hnet √ε (Real.sqrt_pos.2 hε)
  refine ⟨S, hS, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hcov f hf
  have hfg2 : MemLp (f - g) 2 P := (hf2 f hf).sub (hf2 g (hS hg))
  have hsq := integral_sq_lt_of_eLpNorm_lt hfg2 (Real.sqrt_pos.2 hε) hfg
  rw [Real.sq_sqrt hε.le] at hsq
  refine ⟨g, hg, (variance_le_expectation_sq hfg2.aestronglyMeasurable).trans_lt ?_⟩
  simpa only [Pi.pow_apply] using hsq

/-- `‖h − Ph‖_{P,2} < δ` when `Var_P h < δ²`. -/
theorem eLpNorm_sub_integral_lt_of_variance_lt {h : 𝒳 → ℝ} (hh : MemLp h 2 P) {δ : ℝ}
    (hδ : 0 < δ) (hv : Var[h; P] < δ ^ 2) :
    eLpNorm (fun x => h x - ∫ y, h y ∂P) 2 P < ENNReal.ofReal δ := by
  refine eLpNorm_two_lt_of_integral_sq_lt_sq (hh.sub (memLp_const _)) hδ ?_
  show ∫ x, (h x - ∫ y, h y ∂P) ^ 2 ∂P < δ ^ 2
  rwa [← variance_eq_integral hh.aestronglyMeasurable.aemeasurable]

/-- **Problem 2.1.1, second statement** (p. 142): a class of `L₂(P)` functions that is totally
bounded for `ρ_P` (written through `Var_P(f − g) < ε`, finite nets inside the class) and has
bounded means, `sup_f |Pf| ≤ M`, is totally bounded in `L₂(P)`, with finite nets inside the
class. As in the book's hint, the net consists of one member of the class for each pair of a
`ρ_P`-net point and a cell of a grid of `[−M, M]`. -/
theorem eLpNorm_net_of_variance_net {𝓕 : Set (𝒳 → ℝ)} (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε)
    {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε := by
  classical
  intro ε hε
  set δ : ℝ := ε / 3 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨S, hS, hcov⟩ := hnet (δ ^ 2) (by positivity)
  choose! s hsS hsv using hcov
  -- the key of a member: its net point and the cell of its mean
  let key : 𝓕 → (𝒳 → ℝ) × ℤ := fun f => (s f, ⌊(∫ x, (f : 𝒳 → ℝ) x ∂P) / δ⌋)
  have hkey : range key ⊆ (S : Set (𝒳 → ℝ)) ×ˢ (Icc ⌊-M / δ⌋ ⌊M / δ⌋) := by
    rintro _ ⟨f, rfl⟩
    have hb := abs_le.1 (hM f f.2)
    refine ⟨hsS f f.2, Int.floor_mono ?_, Int.floor_mono ?_⟩
    · exact div_le_div_of_nonneg_right hb.1 hδ.le
    · exact div_le_div_of_nonneg_right hb.2 hδ.le
  have hfin : (range key).Finite :=
    (S.finite_toSet.prod (Set.finite_Icc _ _)).subset hkey
  let rep : (𝒳 → ℝ) × ℤ → 𝒳 → ℝ := fun k =>
    if h : ∃ f : 𝓕, key f = k then (h.choose : 𝒳 → ℝ) else 0
  refine ⟨hfin.toFinset.image rep, fun g hg => ?_, fun f hf => ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    obtain ⟨f, rfl⟩ := hfin.mem_toFinset.1 hk
    have h : ∃ f' : 𝓕, key f' = key f := ⟨f, rfl⟩
    simp only [rep, h, ↓reduceDIte]
    exact h.choose.2
  · set k := key ⟨f, hf⟩
    have h : ∃ f' : 𝓕, key f' = k := ⟨⟨f, hf⟩, rfl⟩
    refine ⟨rep k, Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨⟨f, hf⟩, rfl⟩), ?_⟩
    set g : 𝓕 := h.choose
    have hgk : key g = k := h.choose_spec
    have hrep : rep k = g := by simp only [rep, h, ↓reduceDIte]; rfl
    rw [hrep]
    have hs : s g = s f := congrArg Prod.fst hgk
    have hfl : ⌊(∫ x, (g : 𝒳 → ℝ) x ∂P) / δ⌋ = ⌊(∫ x, f x ∂P) / δ⌋ := congrArg Prod.snd hgk
    set t := s f
    have ht2 : MemLp t 2 P := hf2 t (hS (hsS f hf))
    have hg2 : MemLp (g : 𝒳 → ℝ) 2 P := hf2 g g.2
    have hfm : |∫ x, f x ∂P - ∫ x, (g : 𝒳 → ℝ) x ∂P| < δ := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor hfl.symm
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
      exact this
    have h1 := eLpNorm_sub_integral_lt_of_variance_lt ((hf2 f hf).sub ht2) hδ (hsv f hf)
    have h2 := eLpNorm_sub_integral_lt_of_variance_lt (hg2.sub ht2) hδ (by
      rw [← hs]; exact hsv g g.2)
    -- `f − g = [(f − t) − P(f − t)] − [(g − t) − P(g − t)] + (Pf − Pg)`
    set A : 𝒳 → ℝ := fun x => (f - t) x - ∫ y, (f - t) y ∂P
    set B : 𝒳 → ℝ := fun x => ((g : 𝒳 → ℝ) - t) x - ∫ y, ((g : 𝒳 → ℝ) - t) y ∂P
    set c : ℝ := ∫ x, f x ∂P - ∫ x, (g : 𝒳 → ℝ) x ∂P
    have hdec : f - (g : 𝒳 → ℝ) = A - B + fun _ => c := by
      funext x
      simp only [A, B, c, Pi.sub_apply, Pi.add_apply]
      rw [integral_sub ((hf2 f hf).integrable one_le_two) (ht2.integrable one_le_two),
        integral_sub (hg2.integrable one_le_two) (ht2.integrable one_le_two)]
      ring
    have hc : eLpNorm (fun _ : 𝒳 => c) 2 P < ENNReal.ofReal δ := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 hfm
    rw [hdec]
    calc eLpNorm (A - B + fun _ => c) 2 P
        ≤ eLpNorm (A - B) 2 P + eLpNorm (fun _ : 𝒳 => c) 2 P :=
          eLpNorm_add_le one_le_two
      _ ≤ eLpNorm A 2 P + eLpNorm B 2 P + eLpNorm (fun _ : 𝒳 => c) 2 P := by
          gcongr; exact eLpNorm_sub_le one_le_two
      _ < ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
          gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
          congr 1; simp only [δ]; ring

/-- **Problem 2.1.1** (p. 142), both statements: for a class of `L₂(P)` functions with bounded
means, total boundedness in `L₂(P)` and for `ρ_P` (finite nets inside the class) are
equivalent. -/
theorem eLpNorm_net_iff_variance_net {𝓕 : Set (𝒳 → ℝ)} (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε) ↔
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε :=
  ⟨variance_net_of_eLpNorm_net hf2, fun h => eLpNorm_net_of_variance_net hf2 h hM⟩

end TotalBoundedness

/-! ### Covering and bracketing numbers (p. 132) -/

section Bracketing

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop}
  {size : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ≥0∞} {r : ℝ≥0∞} {Q : Measure 𝒳}

omit [MeasurableSpace 𝒳] in
/-- Two members of a bracket `[l, u]` are within `|u − l|` of each other pointwise. -/
theorem abs_sub_le_of_mem_bracket {l u f g : 𝒳 → ℝ} (hlf : l ≤ f) (hfu : f ≤ u) (hlg : l ≤ g)
    (hgu : g ≤ u) (x : 𝒳) : ‖(f - g) x‖ ≤ ‖(u - l) x‖ := by
  have h1 := hlf x; have h2 := hfu x; have h3 := hlg x; have h4 := hgu x
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith : 0 ≤ u x - l x), abs_le]
  constructor <;> linarith

/-- **Covering numbers are bounded by bracketing numbers** (van der Vaart and Wellner (2023),
p. 132, `N(ε, 𝓕, ‖·‖) ≤ N_[](2ε, 𝓕, ‖·‖)` for the `L_r(Q)` seminorm, which has the Riesz
property): every member of an `ε`-bracket `[l, u]` (with bracket size at least `‖u − l‖_{Q,r}`)
lies within `ε/2` of the midpoint `(l + u)/2`. The library has no `L_r(Q)` covering-number
definition, so the inequality is stated as the existence of a cover: for a bracket cover of
size `< 2ε`, the `L_r(Q)`-balls of radius `ε` around the midpoints cover `𝓕`. No condition on
`r` is needed. Members of `𝓕` and bracket
endpoints are assumed `Q`-a.e. strongly measurable (Mathlib's `eLpNorm` is `∞` otherwise). -/
theorem eLpNorm_sub_midpoint_lt_of_isBracketCover
    (hsize : ∀ l u, adm l u → l ≤ u → eLpNorm (u - l) r Q ≤ size l u)
    (hadmm : ∀ l u, adm l u → AEStronglyMeasurable l Q ∧ AEStronglyMeasurable u Q) {ε : ℝ≥0∞}
    {F : Set (𝒳 → ℝ)} (hF : ∀ f ∈ F, AEStronglyMeasurable f Q) {n : ℕ}
    {b : Fin n → (𝒳 → ℝ) × (𝒳 → ℝ)}
    (hb : IsBracketCover adm size (2 * ε) F b) :
    ∀ f ∈ F, ∃ i, eLpNorm (f - (2 : ℝ)⁻¹ • ((b i).1 + (b i).2)) r Q < ε := by
  intro f hf
  obtain ⟨i, hli, hui⟩ := hb.2 f hf
  obtain ⟨hadm, hlu, hsz⟩ := hb.1 i
  refine ⟨i, ?_⟩
  set l := (b i).1; set u := (b i).2
  have hpt : ∀ x, ‖(f - (2 : ℝ)⁻¹ • (l + u)) x‖ ≤ ‖((2 : ℝ)⁻¹ • (u - l)) x‖ := fun x => by
    have h1 := hli x; have h2 := hui x
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith : 0 ≤ 2⁻¹ * (u x - l x)), abs_le]
    constructor <;> linarith
  calc eLpNorm (f - (2 : ℝ)⁻¹ • (l + u)) r Q ≤ eLpNorm ((2 : ℝ)⁻¹ • (u - l)) r Q :=
        eLpNorm_mono ((hF f hf).sub (((hadmm l u hadm).1.add (hadmm l u hadm).2).const_smul
          _)) hpt
    _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (u - l) r Q := eLpNorm_const_smul_le
    _ < ‖(2 : ℝ)⁻¹‖ₑ * (2 * ε) := by
        refine ENNReal.mul_lt_mul_right (by simp) (by simp) ((hsize l u hadm hlu).trans_lt hsz)
    _ = ε := by
        rw [Real.eNorm_eq_ofReal (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat, ← mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Packing numbers are bounded by bracketing numbers**: `D(ε, 𝓕, L_r(Q)) ≤ N_[](ε, 𝓕)`.
This is not stated in the book; it is derived from the argument on p. 132 (the Riesz property of
the `L_r(Q)` seminorm). For bracket sizes at least `‖u − l‖_{Q,r}`, two members of one bracket
of size `< ε` are within `ε` of each other, so an `ε`-separated set (pairwise distances `> ε`)
meets each bracket at most once. No condition on `r` is needed. Members of `𝓕` are assumed
`Q`-a.e. strongly measurable (as in the book, a class of measurable functions; Mathlib's
`eLpNorm` is `∞` for functions that are not, which would make every pair of them separated). -/
theorem lpPackingNumber_le_bracketingNumber
    (hsize : ∀ l u, adm l u → l ≤ u → eLpNorm (u - l) r Q ≤ size l u) (ε : ℝ≥0∞)
    {F : Set (𝒳 → ℝ)} (hF : ∀ f ∈ F, AEStronglyMeasurable f Q) :
    lpPackingNumber r Q ε F ≤ bracketingNumber adm size ε F := by
  classical
  refine le_iInf₂ fun n ⟨b, hb⟩ => iSup₂_le fun S hSF => iSup_le fun hsep => ?_
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have : S = ∅ := Set.eq_empty_of_forall_notMem fun f hf => by
      obtain ⟨i, -⟩ := hb.2 f (hSF hf)
      exact hn.elim i
    simp [this]
  have hidx : ∀ f ∈ S, ∃ i, (b i).1 ≤ f ∧ f ≤ (b i).2 := fun f hf => hb.2 f (hSF hf)
  choose! idx hidx using hidx
  have hinj : InjOn idx S := by
    intro f hf g hg hfg
    by_contra hne
    obtain ⟨hadm, hlu, hsz⟩ := hb.1 (idx f)
    have h1 := hidx f hf
    have h2 := hidx g hg
    rw [hfg] at h1
    have hle : eLpNorm (f - g) r Q ≤ eLpNorm ((b (idx g)).2 - (b (idx g)).1) r Q :=
      eLpNorm_mono ((hF f (hSF hf)).sub (hF g (hSF hg)))
        (abs_sub_le_of_mem_bracket h1.1 h1.2 h2.1 h2.2)
    rw [hfg] at hadm hlu hsz
    exact absurd ((hsep hf hg hne).trans_le (hle.trans (hsize _ _ hadm hlu))) (not_lt.2 hsz.le)
  calc S.encard ≤ (univ : Set (Fin n)).encard :=
        encard_le_encard_of_injOn (fun _ _ => mem_univ _) hinj
    _ = n := by simp

end Bracketing

/-! ### Problem 2.1.7: packing numbers of balls in finite-dimensional spaces -/

section Packing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Volume bound for separated sets** (the hint to Problem 2.1.7, p. 143): a finite set of
points of the ball `B(x, R)` with pairwise distances `> ε` has at most
`((2R + ε)/ε)^d` elements, `d = dim E`, for any norm on `E`. -/
theorem card_le_of_isSeparated_closedBall [Nontrivial E] {ε : ℝ≥0} (hε : 0 < ε) {x : E}
    {R : ℝ} (hR : 0 ≤ R) {t : Finset E} (ht : (t : Set E) ⊆ Metric.closedBall x R)
    (hsep : Metric.IsSeparated (ε : ℝ≥0∞) (t : Set E)) :
    (t.card : ℝ) ≤ ((2 * R + ε) / ε) ^ Module.finrank ℝ E := by
  borelize E
  set μ : Measure E := Measure.addHaar
  set d := Module.finrank ℝ E
  have hε' : (0 : ℝ) < ε := hε
  have hdisj : (t : Set E).PairwiseDisjoint fun y => Metric.ball y ((ε : ℝ) / 2) := by
    intro y hy z hz hyz
    refine Set.disjoint_left.2 fun w hwy hwz => ?_
    have h1 : (ε : ℝ≥0∞) < edist y z := hsep hy hz hyz
    rw [edist_dist, ENNReal.coe_nnreal_eq] at h1
    replace h1 := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    have : dist y z < ε := by
      calc dist y z ≤ dist y w + dist w z := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hwy) hwz
        _ = ε := add_halves _
    exact absurd h1 (not_lt.2 this.le)
  have hsub : (⋃ y ∈ t, Metric.ball y ((ε : ℝ) / 2)) ⊆ Metric.ball x (R + ε / 2) := by
    refine iUnion₂_subset fun y hy w hw => ?_
    have := ht hy
    rw [Metric.mem_closedBall] at this
    rw [Metric.mem_ball] at hw ⊢
    calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
      _ < ε / 2 + R := add_lt_add_of_lt_of_le hw this
      _ = R + ε / 2 := add_comm _ _
  have hmeas := measure_biUnion_finset (μ := μ) hdisj fun y _ => (Metric.isOpen_ball).measurableSet
  have hle : ∑ y ∈ t, μ (Metric.ball y ((ε : ℝ) / 2)) ≤ μ (Metric.ball x (R + ε / 2)) :=
    hmeas ▸ measure_mono hsub
  simp only [μ, Measure.addHaar_ball _ _ (by positivity : (0 : ℝ) ≤ ε / 2),
    Measure.addHaar_ball _ _ (by positivity : (0 : ℝ) ≤ R + ε / 2), Finset.sum_const,
    nsmul_eq_mul] at hle
  set B := (Measure.addHaar : Measure E) (Metric.ball 0 1)
  have hB0 : B ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hBt : B ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hle
  have hle' := (ENNReal.mul_le_mul_iff_left hB0 hBt).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
  have hpos : 0 < ((ε : ℝ) / 2) ^ d := by positivity
  calc (t.card : ℝ) = t.card * ((ε : ℝ) / 2) ^ d / ((ε : ℝ) / 2) ^ d := by
        field_simp
    _ ≤ (R + ε / 2) ^ d / ((ε : ℝ) / 2) ^ d := by gcongr
    _ = ((2 * R + ε) / ε) ^ d := by
        rw [← div_pow]; congr 1; field_simp

/-- **Problem 2.1.7** (p. 143), general form: in a finite-dimensional real normed space `E` of
dimension `d`, with any norm, the packing number of a closed ball of radius `R ≥ 0` satisfies
`D(ε, B(x, R)) ≤ ((2R + ε)/ε)^d` for every `ε > 0`. -/
theorem packingNumber_closedBall_le {ε : ℝ≥0} (hε : 0 < ε) (x : E) {R : ℝ} (hR : 0 ≤ R) :
    (Metric.packingNumber ε (Metric.closedBall x R) : ℝ≥0∞) ≤
      ENNReal.ofReal (((2 * R + ε) / ε) ^ Module.finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h1 : Metric.packingNumber ε (Metric.closedBall x R) ≤ 1 :=
      (Metric.packingNumber_le_encard_self _).trans
        (Set.encard_le_one_iff.2 fun a b _ _ => Subsingleton.elim a b)
    calc (Metric.packingNumber ε (Metric.closedBall x R) : ℝ≥0∞) ≤ ((1 : ℕ∞) : ℝ≥0∞) :=
          ENat.toENNReal_le.2 h1
      _ = _ := by simp [Module.finrank_zero_of_subsingleton]
  set B : ℝ := ((2 * R + ε) / ε) ^ Module.finrank ℝ E
  have hB : 0 ≤ B := by positivity
  have key : Metric.packingNumber ε (Metric.closedBall x R) ≤ (⌊B⌋₊ : ℕ∞) := by
    refine iSup₂_le fun C hC => iSup_le fun hsep => ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, htC, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htc' : t.encard = ((⌊B⌋₊ + 1 : ℕ) : ℕ∞) := by rw [htc]; push_cast; rfl
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc'
    have hcard : htf.toFinset.card = ⌊B⌋₊ + 1 := by
      rw [htf.encard_eq_coe_toFinset_card] at htc'
      exact_mod_cast htc'
    have h := card_le_of_isSeparated_closedBall hε hR (t := htf.toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact htC.trans hC)
      (by rw [Set.Finite.coe_toFinset]; exact hsep.subset htC)
    rw [hcard] at h
    push_cast at h
    exact absurd h (not_le.2 (Nat.lt_floor_add_one B))
  calc (Metric.packingNumber ε (Metric.closedBall x R) : ℝ≥0∞) ≤ ((⌊B⌋₊ : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 key
    _ = ENNReal.ofReal (⌊B⌋₊ : ℝ) := by rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (Nat.floor_le hB)

/-- **Problem 2.1.7** (p. 143): in a finite-dimensional real normed space of dimension `d`, with
any norm, `D(ε, B(x, R)) ≤ (3R/ε)^d` for `0 < ε ≤ R`. -/
theorem packingNumber_closedBall_le_three_mul {ε : ℝ≥0} (hε : 0 < ε) (x : E) {R : ℝ}
    (hεR : (ε : ℝ) ≤ R) :
    (Metric.packingNumber ε (Metric.closedBall x R) : ℝ≥0∞) ≤
      ENNReal.ofReal ((3 * R / ε) ^ Module.finrank ℝ E) := by
  have hε' : (0 : ℝ) < ε := hε
  refine (packingNumber_closedBall_le hε x (hε'.le.trans hεR)).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (div_nonneg (by linarith) hε'.le) ?_ _))
  gcongr
  linarith

/-- Non-vacuity of Problem 2.1.7: at most three points of `[−1, 1]` are pairwise more than `1`
apart (`d = 1`, `R = ε = 1`). -/
example : (Metric.packingNumber 1 (Metric.closedBall (0 : ℝ) 1) : ℝ≥0∞) ≤ 3 := by
  have h := packingNumber_closedBall_le_three_mul (E := ℝ) (ε := 1) one_pos 0 (R := 1)
    (by norm_num)
  norm_num at h
  exact h

end Packing

end EmpiricalProcess
