/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Liftings of `L_∞`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.3.3
(pp. 181–182): liftings, consistent liftings (Proposition 2.3.17), and Problem 2.3.8 (p. 184).

A *lifting* of `L_∞(𝒳, 𝒜, P)` assigns to each class of essentially bounded functions a
representative, in a way that is positive, linear and multiplicative and sends `1` to `1`
(p. 181, properties (i)–(iv)). Here a lifting is a map `ρ : (α → ℝ) → α → ℝ` on functions that
is constant on almost-everywhere classes of essentially bounded functions (`IsLifting`). Its
values on functions that are not essentially bounded are irrelevant.

## Main definitions

* `IsLifting μ ρ`: `ρ` is a lifting of `L_∞(μ)`.
* `IsConsistentLifting P ρ ρn`: `ρ` is a lifting of `L_∞(P)` and each `ρn n` is a lifting of
  `L_∞(Pⁿ)` with `ρn n (f ∘ πᵢ) = (ρ f) ∘ πᵢ` for every coordinate projection `πᵢ`
  (Proposition 2.3.17, p. 182).
* `HasConsistentLifting P`: some consistent lifting exists.
* `LiftingExistence`, `ConsistentLiftingExistence`: the existence theorems for liftings
  (von Neumann–Maharam) and for consistent liftings (Talagrand), as `Prop`s. They are not
  proved here; see their docstrings.

## Main results

* `IsLifting.mono`, `IsLifting.map_const`, `IsLifting.abs_apply_le`: monotonicity, constants,
  and **Problem 2.3.8 (i)**: `|ρ f| ≤ C` everywhere when `|f| ≤ C` almost everywhere.
* `IsLifting.map_indicator`: **Problem 2.3.8 (iv)**: the image of an indicator is the
  indicator of a set that agrees with the original one almost everywhere.
* `IsLifting.apply_indicator_comp_eq_one`: if `(ρ g₁(x), …, ρ gₙ(x))` lies in an open set `O`,
  then `ρ (1_O ∘ (g₁, …, gₙ))(x) = 1`.
* `IsLifting.le_apply_comp_of_lowerSemicontinuous`: **Problem 2.3.8 (iii)** (property (vi),
  p. 181): `h(ρ g₁, …, ρ gₙ) ≤ ρ h(g₁, …, gₙ)` for lower semicontinuous `h`.
* `IsLifting.apply_comp_of_continuous`: **Problem 2.3.8 (ii)**:
  `ρ h(g₁, …, gₙ) = h(ρ g₁, …, ρ gₙ)` for continuous `h`.
* `hasConsistentLifting_of_measure_singleton_ne_zero`: if every point has positive mass, the
  identity is a consistent lifting (a non-vacuity example).

## Deviations from the book

* The book defines liftings for a complete probability space, with `ρ f` measurable. Here the
  domain is the class of `μ`-essentially bounded, `μ`-almost everywhere strongly measurable
  functions and `ρ f` is only required to agree with `f` almost everywhere, so that liftings of
  the (incomplete) product measures `Pⁿ` are liftings of their completions. For a complete
  measure, `ρ f` is automatically measurable (`IsLifting.measurable_apply`).
* Problem 2.3.8 (iii) is proved for lower semicontinuous `h : ℝ^ι → ℝ` with `h(g₁, …, gₙ)`
  essentially bounded, which is what is needed for `ρ h(g₁, …, gₙ)` to be meaningful (a lower
  semicontinuous `h` need not be bounded above on the essential range). For (ii), `h` continuous,
  this holds automatically (`memLp_top_comp_of_continuous`) and is not assumed. The hint's
  Stone–Weierstrass argument is not used: (iii) is proved from the open-set case and (ii)
  follows from (iii) applied to `h` and `-h`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal

universe u

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- An essentially bounded function is bounded almost everywhere by a real constant. -/
theorem exists_ae_abs_le_of_memLp_top {f : α → ℝ} (hf : MemLp f ∞ μ) :
    ∃ C : ℝ, ∀ᵐ z ∂μ, |f z| ≤ C := by
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  have hfin : eLpNormEssSup f μ ≠ ∞ := by
    have : eLpNorm f ∞ μ < ∞ := hf
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at this
    exact this.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with z hz
  have := ENNReal.toReal_mono hfin hz
  rwa [toReal_enorm, Real.norm_eq_abs] at this

/-- A product of essentially bounded functions is essentially bounded. -/
theorem memLp_top_mul {f g : α → ℝ} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) :
    MemLp (f * g) ∞ μ :=
  hf.mul hg

/-- The indicator of a null measurable set is essentially bounded. -/
theorem memLp_top_indicator_one {s : Set α} (hs : NullMeasurableSet s μ) :
    MemLp (s.indicator (1 : α → ℝ)) ∞ μ := by
  refine memLp_top_of_bound ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ hs) 1
    (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ s <;> simp [hz]

/-- The indicator of a measurable set `O ⊆ ℝ^ι` composed with almost everywhere measurable
`g₁, …, gₙ` is essentially bounded. -/
theorem memLp_top_indicator_comp {ι : Type*} [Countable ι] {g : ι → α → ℝ}
    (hg : ∀ i, AEMeasurable (g i) μ) {O : Set (ι → ℝ)} (hO : MeasurableSet O) :
    MemLp (fun z => O.indicator (1 : (ι → ℝ) → ℝ) (fun i => g i z)) ∞ μ :=
  memLp_top_of_bound ((measurable_one.indicator hO).comp_aemeasurable
    (AEMeasurable.of_eval hg)).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      by_cases h : (fun i => g i z) ∈ O <;> simp [h])

/-- **Lifting** of `L_∞(μ)` (van der Vaart and Wellner 2023, §2.3.3, p. 181): a map `ρ` that
assigns to each essentially bounded function `f` a function `ρ f` with `ρ f = f` almost
everywhere, depending only on the almost-everywhere class of `f`, such that
(i) `ρ 1 = 1`, (ii) `ρ f ≥ 0` everywhere if `f ≥ 0` almost everywhere, (iii) `ρ` is linear and
(iv) `ρ` is multiplicative. The book requires `ρ f` to be measurable; see the module docstring
for why only almost-everywhere agreement is required here. -/
structure IsLifting (μ : Measure α) (ρ : (α → ℝ) → α → ℝ) : Prop where
  ae_eq : ∀ ⦃f : α → ℝ⦄, MemLp f ∞ μ → ρ f =ᵐ[μ] f
  congr : ∀ ⦃f g : α → ℝ⦄, MemLp f ∞ μ → f =ᵐ[μ] g → ρ f = ρ g
  map_one : ρ 1 = 1
  nonneg : ∀ ⦃f : α → ℝ⦄, MemLp f ∞ μ → 0 ≤ᵐ[μ] f → 0 ≤ ρ f
  map_add : ∀ ⦃f g : α → ℝ⦄, MemLp f ∞ μ → MemLp g ∞ μ → ρ (f + g) = ρ f + ρ g
  map_smul : ∀ (c : ℝ) ⦃f : α → ℝ⦄, MemLp f ∞ μ → ρ (c • f) = c • ρ f
  map_mul : ∀ ⦃f g : α → ℝ⦄, MemLp f ∞ μ → MemLp g ∞ μ → ρ (f * g) = ρ f * ρ g

namespace IsLifting

variable {ρ : (α → ℝ) → α → ℝ}

theorem map_zero (hρ : IsLifting μ ρ) : ρ 0 = 0 := by
  have := hρ.map_smul 0 (MemLp.zero (p := ∞) (μ := μ) (ε := ℝ))
  simpa using this

theorem map_neg (hρ : IsLifting μ ρ) {f : α → ℝ} (hf : MemLp f ∞ μ) : ρ (-f) = -ρ f := by
  have := hρ.map_smul (-1) hf
  simpa [neg_one_smul] using this

theorem map_sub (hρ : IsLifting μ ρ) {f g : α → ℝ} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) :
    ρ (f - g) = ρ f - ρ g := by
  rw [sub_eq_add_neg, hρ.map_add hf hg.neg, hρ.map_neg hg, ← sub_eq_add_neg]

theorem map_const (hρ : IsLifting μ ρ) (c : ℝ) : ρ (fun _ => c) = fun _ => c := by
  have h := hρ.map_smul c (memLp_top_const (μ := μ) (1 : ℝ))
  have h1 : (c • fun _ : α => (1 : ℝ)) = fun _ => c := by
    funext z; simp
  rw [h1] at h
  rw [h, show (fun _ : α => (1 : ℝ)) = 1 from rfl, hρ.map_one]
  funext z; simp

/-- A lifting is monotone: `f ≤ g` almost everywhere implies `ρ f ≤ ρ g` everywhere. -/
theorem mono (hρ : IsLifting μ ρ) {f g : α → ℝ} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ)
    (h : f ≤ᵐ[μ] g) : ρ f ≤ ρ g := by
  have h0 : 0 ≤ ρ (g - f) := hρ.nonneg (hg.sub hf) (h.mono fun z hz => by simpa using hz)
  rw [hρ.map_sub hg hf] at h0
  intro z
  have := h0 z
  simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg] at this
  exact this

theorem apply_le_of_ae_le (hρ : IsLifting μ ρ) {f : α → ℝ} (hf : MemLp f ∞ μ) {c : ℝ}
    (h : ∀ᵐ z ∂μ, f z ≤ c) (x : α) : ρ f x ≤ c := by
  have := hρ.mono hf (memLp_top_const c) h x
  rwa [hρ.map_const] at this

theorem le_apply_of_ae_le (hρ : IsLifting μ ρ) {f : α → ℝ} (hf : MemLp f ∞ μ) {c : ℝ}
    (h : ∀ᵐ z ∂μ, c ≤ f z) (x : α) : c ≤ ρ f x := by
  have := hρ.mono (memLp_top_const c) hf h x
  rwa [hρ.map_const] at this

/-- **Problem 2.3.8 (i)** (p. 184): if `|f| ≤ C` almost everywhere, then `|ρ f| ≤ C`
everywhere. -/
theorem abs_apply_le (hρ : IsLifting μ ρ) {f : α → ℝ} (hf : MemLp f ∞ μ) {C : ℝ}
    (h : ∀ᵐ z ∂μ, |f z| ≤ C) (x : α) : |ρ f x| ≤ C :=
  abs_le.2 ⟨hρ.le_apply_of_ae_le hf (h.mono fun _ hz => (abs_le.1 hz).1) x,
    hρ.apply_le_of_ae_le hf (h.mono fun _ hz => (abs_le.1 hz).2) x⟩

/-- A lifting maps a finite product to the product of the images. -/
theorem map_prod (hρ : IsLifting μ ρ) {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) ∞ μ) :
    MemLp (∏ i ∈ s, f i) ∞ μ ∧ ρ (∏ i ∈ s, f i) = ∏ i ∈ s, ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨memLp_top_const 1, hρ.map_one⟩
  | insert a s ha ih =>
    obtain ⟨hm, he⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨memLp_top_mul ha' hm, by rw [hρ.map_mul ha' hm, he]⟩

/-- The image of an idempotent takes only the values `0` and `1`. -/
theorem apply_indicator_eq_zero_or_one (hρ : IsLifting μ ρ) {s : Set α}
    (hs : NullMeasurableSet s μ) (x : α) :
    ρ (s.indicator 1) x = 0 ∨ ρ (s.indicator 1) x = 1 := by
  have hm := memLp_top_indicator_one hs
  have hidem : s.indicator (1 : α → ℝ) * s.indicator 1 = s.indicator 1 := by
    funext z; by_cases hz : z ∈ s <;> simp [hz]
  have h := congrFun (hρ.map_mul hm hm) x
  rw [hidem, Pi.mul_apply] at h
  have : ρ (s.indicator 1) x * (ρ (s.indicator 1) x - 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- **Problem 2.3.8 (iv)** (p. 184): the image under a lifting of the indicator of a null
measurable set `s` is the indicator of a set `t` with `t = s` almost everywhere. -/
theorem map_indicator (hρ : IsLifting μ ρ) {s : Set α} (hs : NullMeasurableSet s μ) :
    ∃ t : Set α, ρ (s.indicator 1) = t.indicator 1 ∧ t =ᵐ[μ] s := by
  refine ⟨{x | ρ (s.indicator 1) x = 1}, ?_, ?_⟩
  · funext x
    rcases hρ.apply_indicator_eq_zero_or_one hs x with h | h
    · rw [h, indicator_of_notMem (by simp [h])]
    · rw [h, indicator_of_mem (by simpa using h)]; rfl
  · filter_upwards [hρ.ae_eq (memLp_top_indicator_one hs)] with x hx
    apply propext
    simp only [hx]
    by_cases hxs : x ∈ s <;> simp [hxs]

/-- The key step behind Problem 2.3.8 (iii), for the indicator of an open set: if
`(ρ g₁(x), …, ρ gₙ(x))` lies in an open set `O ⊆ ℝ^ι`, then `ρ (1_O ∘ (g₁, …, gₙ))(x) = 1`.
Proof: for a ball of radius `r` around the point inside `O` and `eᵢ = 1{|gᵢ − ρ gᵢ(x)| < r}`,
the inequality `(1 − eᵢ)(gᵢ − ρ gᵢ(x))² ≥ r²(1 − eᵢ)` and multiplicativity give
`ρ eᵢ(x) = 1`, and `∏ eᵢ ≤ 1_O ∘ g`. -/
theorem apply_indicator_comp_eq_one (hρ : IsLifting μ ρ) {ι : Type*} [Fintype ι]
    {g : ι → α → ℝ} (hg : ∀ i, MemLp (g i) ∞ μ) {O : Set (ι → ℝ)} (hO : IsOpen O) {x : α}
    (hx : (fun i => ρ (g i) x) ∈ O) :
    ρ (fun z => O.indicator 1 (fun i => g i z)) x = 1 := by
  classical
  set y : ι → ℝ := fun i => ρ (g i) x with hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO y hx
  have hgm : AEMeasurable (fun z i => g i z) μ :=
    AEMeasurable.of_eval fun i => (hg i).aestronglyMeasurable.aemeasurable
  set e : ι → α → ℝ := fun i z => (Metric.ball (y i) r).indicator 1 (g i z) with he
  have he_le : ∀ i z, e i z ≤ 1 := fun i z => by
    simp only [e]; by_cases h : g i z ∈ Metric.ball (y i) r <;> simp [h]
  have he_m : ∀ i, MemLp (e i) ∞ μ := fun i =>
    memLp_top_of_bound
      ((measurable_one.indicator Metric.isOpen_ball.measurableSet).comp_aemeasurable
        (hg i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        simp only [e]; by_cases h : g i z ∈ Metric.ball (y i) r <;> simp [h])
  -- each `ρ eᵢ(x) = 1`
  have hA : ∀ i, ρ (e i) x = 1 := by
    intro i
    set w : α → ℝ := g i - fun _ => y i with hw_def
    have hw : MemLp w ∞ μ := (hg i).sub (memLp_top_const _)
    have hwx : ρ w x = 0 := by
      rw [hw_def, hρ.map_sub (hg i) (memLp_top_const _), hρ.map_const]
      simp [y]
    have h1 : MemLp (1 : α → ℝ) ∞ μ := memLp_top_const 1
    have h1e : MemLp (1 - e i) ∞ μ := h1.sub (he_m i)
    have hle : (r ^ 2) • (1 - e i) ≤ᵐ[μ] (1 - e i) * (w * w) :=
      Eventually.of_forall fun z => by
        simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, e, w]
        by_cases h : g i z ∈ Metric.ball (y i) r
        · simp [h]
        · simp only [h, not_false_eq_true, indicator_of_notMem, sub_zero, mul_one, one_mul]
          rw [Metric.mem_ball, Real.dist_eq, not_lt] at h
          nlinarith [abs_mul_abs_self (g i z - y i), sq_nonneg (g i z - y i)]
    have key := hρ.mono (h1e.const_smul _) (memLp_top_mul h1e (memLp_top_mul hw hw)) hle x
    rw [hρ.map_smul _ h1e, hρ.map_mul h1e (memLp_top_mul hw hw), hρ.map_mul hw hw,
      hρ.map_sub h1 (he_m i), hρ.map_one] at key
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, hwx,
      mul_zero] at key
    have hle1 : ρ (e i) x ≤ 1 := hρ.apply_le_of_ae_le (he_m i)
      (Eventually.of_forall fun z => he_le i z) x
    have hr2 : 0 < r ^ 2 := by positivity
    have : 1 - ρ (e i) x ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hr2 hc
      linarith
    linarith
  -- the product of the `eᵢ` lies below `1_O ∘ g`
  set H : α → ℝ := fun z => O.indicator 1 (fun i => g i z) with hH_def
  have hHm : MemLp H ∞ μ :=
    memLp_top_of_bound ((measurable_one.indicator hO.measurableSet).comp_aemeasurable
      hgm).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
        simp only [H]; by_cases h : (fun i => g i z) ∈ O <;> simp [h])
  have hC : ∀ z, (∏ i, e i) z ≤ H z := by
    intro z
    rw [Finset.prod_apply]
    by_cases h : ∀ i, g i z ∈ Metric.ball (y i) r
    · have hmem : (fun i => g i z) ∈ O := hball (by
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        exact fun i => h i)
      simp [e, H, h, hmem]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e, hi])]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨hpm, hpe⟩ := hρ.map_prod Finset.univ (fun i _ => he_m i)
  have h1 : ρ (∏ i, e i) x = 1 := by
    rw [hpe, Finset.prod_apply]
    exact Finset.prod_eq_one fun i _ => hA i
  have hlow := hρ.mono hpm hHm (Eventually.of_forall hC) x
  have hup : ρ H x ≤ 1 := hρ.apply_le_of_ae_le hHm (Eventually.of_forall fun z => by
    simp only [H]; by_cases h : (fun i => g i z) ∈ O <;> simp [h]) x
  rw [h1] at hlow
  exact le_antisymm hup hlow

/-- **Problem 2.3.8 (iii)** (p. 184; property (vi), p. 181): for a lower semicontinuous
`h : ℝ^ι → ℝ` with `h(g₁, …, gₙ)` essentially bounded, `h(ρ g₁, …, ρ gₙ) ≤ ρ h(g₁, …, gₙ)`
everywhere. -/
theorem le_apply_comp_of_lowerSemicontinuous (hρ : IsLifting μ ρ) {ι : Type*} [Fintype ι]
    {g : ι → α → ℝ} (hg : ∀ i, MemLp (g i) ∞ μ) {h : (ι → ℝ) → ℝ}
    (hh : LowerSemicontinuous h) (hH : MemLp (fun z => h (fun i => g i z)) ∞ μ) (x : α) :
    h (fun i => ρ (g i) x) ≤ ρ (fun z => h (fun i => g i z)) x := by
  classical
  obtain ⟨C, hC⟩ := exists_ae_abs_le_of_memLp_top hH
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  set O : Set (ι → ℝ) := h ⁻¹' Ioi c
  have hO : IsOpen O := hh.isOpen_preimage c
  have hxO : (fun i => ρ (g i) x) ∈ O := hc
  set m : ℝ := min c (-C)
  have hgm : AEMeasurable (fun z i => g i z) μ :=
    AEMeasurable.of_eval fun i => (hg i).aestronglyMeasurable.aemeasurable
  set I : α → ℝ := fun z => O.indicator 1 (fun i => g i z)
  have hIm : MemLp I ∞ μ :=
    memLp_top_of_bound ((measurable_one.indicator hO.measurableSet).comp_aemeasurable
      hgm).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
        simp only [I]; by_cases h : (fun i => g i z) ∈ O <;> simp [h])
  have hL : MemLp ((fun _ => m) + (c - m) • I) ∞ μ := (memLp_top_const m).add (hIm.const_smul _)
  have hle : (fun _ => m) + (c - m) • I ≤ᵐ[μ] fun z => h (fun i => g i z) := by
    filter_upwards [hC] with z hz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, I]
    by_cases hzO : (fun i => g i z) ∈ O
    · rw [indicator_of_mem hzO]
      have : c < h (fun i => g i z) := hzO
      simp only [Pi.one_apply, mul_one]
      linarith
    · rw [indicator_of_notMem hzO]
      have := (abs_le.1 hz).1
      simp only [mul_zero, add_zero]
      exact (min_le_right _ _).trans this
  have key := hρ.mono hL hH hle x
  rw [hρ.map_add (memLp_top_const m) (hIm.const_smul _), hρ.map_smul _ hIm, hρ.map_const,
    Pi.add_apply, Pi.smul_apply, hρ.apply_indicator_comp_eq_one hg hO hxO] at key
  simpa using key

/-- A continuous function of finitely many essentially bounded functions is essentially
bounded: almost everywhere `(g₁, …, gₙ)` lies in a compact box, on which `h` is bounded. -/
theorem _root_.EmpiricalProcess.memLp_top_comp_of_continuous {ι : Type*} [Fintype ι]
    {g : ι → α → ℝ}
    (hg : ∀ i, MemLp (g i) ∞ μ) {h : (ι → ℝ) → ℝ} (hh : Continuous h) :
    MemLp (fun z => h (fun i => g i z)) ∞ μ := by
  choose C hC using fun i => exists_ae_abs_le_of_memLp_top (hg i)
  set K : Set (ι → ℝ) := Set.univ.pi fun i => Icc (-C i) (C i)
  have hK : IsCompact K := isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  have hgm : AEMeasurable (fun z i => g i z) μ :=
    AEMeasurable.of_eval fun i => (hg i).aestronglyMeasurable.aemeasurable
  refine memLp_top_of_bound (hh.comp_aestronglyMeasurable hgm.aestronglyMeasurable) M ?_
  filter_upwards [ae_all_iff.2 hC] with z hz
  exact hM _ fun i _ => abs_le.1 (hz i)

/-- **Problem 2.3.8 (ii)** (p. 184): for a continuous `h : ℝ^ι → ℝ` and essentially bounded
`g₁, …, gₙ`, `ρ h(g₁, …, gₙ) = h(ρ g₁, …, ρ gₙ)` everywhere (`h(g₁, …, gₙ)` is then essentially
bounded, `memLp_top_comp_of_continuous`). -/
theorem apply_comp_of_continuous (hρ : IsLifting μ ρ) {ι : Type*} [Fintype ι]
    {g : ι → α → ℝ} (hg : ∀ i, MemLp (g i) ∞ μ) {h : (ι → ℝ) → ℝ} (hh : Continuous h)
    (x : α) :
    ρ (fun z => h (fun i => g i z)) x = h (fun i => ρ (g i) x) := by
  have hH := memLp_top_comp_of_continuous hg hh
  refine le_antisymm ?_ (hρ.le_apply_comp_of_lowerSemicontinuous hg
    hh.lowerSemicontinuous hH x)
  have h2 := hρ.le_apply_comp_of_lowerSemicontinuous hg (h := fun v => -h v)
    hh.neg.lowerSemicontinuous hH.neg x
  have h3 : ρ (fun z => -h (fun i => g i z)) = -ρ (fun z => h (fun i => g i z)) :=
    hρ.map_neg hH
  rw [h3, Pi.neg_apply] at h2
  linarith

/-- The image of an essentially bounded function is almost everywhere measurable. -/
theorem aemeasurable_apply (hρ : IsLifting μ ρ) {f : α → ℝ} (hf : MemLp f ∞ μ) :
    AEMeasurable (ρ f) μ :=
  hf.aestronglyMeasurable.aemeasurable.congr (hρ.ae_eq hf).symm

/-- For a complete measure, the image of an essentially bounded function is measurable, as
in the book's definition. -/
theorem measurable_apply (hρ : IsLifting μ ρ) [μ.IsComplete] {f : α → ℝ} (hf : MemLp f ∞ μ) :
    Measurable (ρ f) :=
  (hρ.aemeasurable_apply hf).nullMeasurable.measurable_of_complete

end IsLifting

/-- **Consistent lifting** (van der Vaart and Wellner 2023, Proposition 2.3.17, p. 182;
Talagrand 1982): `ρ` is a lifting of `L_∞(P)` and, for each `n`, `ρn n` is a lifting of
`L_∞(Pⁿ)` whose restriction to functions of one coordinate, `(x₁, …, xₙ) ↦ f(xᵢ)`, is `ρ`
applied coordinatewise: `ρn n (f ∘ πᵢ) = (ρ f) ∘ πᵢ`. -/
structure IsConsistentLifting (P : Measure α) (ρ : (α → ℝ) → α → ℝ)
    (ρn : ∀ n : ℕ, ((Fin n → α) → ℝ) → (Fin n → α) → ℝ) : Prop where
  isLifting : IsLifting P ρ
  isLifting_pi : ∀ n, IsLifting (Measure.pi fun _ : Fin n => P) (ρn n)
  comp_eval : ∀ (n : ℕ) (i : Fin n) ⦃f : α → ℝ⦄, MemLp f ∞ P →
    ρn n (fun x => f (x i)) = fun x => ρ f (x i)

/-- `P` admits a consistent lifting (Proposition 2.3.17, p. 182). -/
def HasConsistentLifting (P : Measure α) : Prop :=
  ∃ ρ ρn, IsConsistentLifting P ρ ρn

/-- **Existence of liftings** (von Neumann 1931 for Lebesgue measure; Maharam 1958 in general;
see Ionescu Tulcea and Ionescu Tulcea, *Topics in the Theory of Lifting*, 1969, Ch. IV, and the
remark on p. 181 of van der Vaart and Wellner 2023): every probability measure admits a lifting
of `L_∞`. The classical statement is for complete probability spaces; with the definition
`IsLifting` (domain the almost everywhere strongly measurable essentially bounded functions,
values agreeing almost everywhere) a lifting of the completion of `P` is a lifting of `P`, so
the statement holds for every probability measure. Not proved here; used only as an explicit
hypothesis. -/
def LiftingExistence : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P],
    ∃ ρ, IsLifting P ρ

/-- **Existence of consistent liftings** (Talagrand 1982, *Ann. Inst. Fourier* 32, 39–69;
van der Vaart and Wellner 2023, Proposition 2.3.17, p. 182; see also Fremlin, *Measure Theory*,
Vol. 3, §346): every probability measure admits a consistent lifting. As for
`LiftingExistence`, the classical statement is for complete probability spaces and transfers to
every probability measure through completions (the completion of `Pⁿ` is the completion of the
product of the completions). Not proved here; used only as an explicit hypothesis. -/
def ConsistentLiftingExistence : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P],
    HasConsistentLifting P

/-- Consistent liftings are liftings. -/
theorem ConsistentLiftingExistence.liftingExistence
    (h : ConsistentLiftingExistence.{u}) : LiftingExistence.{u} := by
  intro X _ P _
  obtain ⟨ρ, ρn, hρ⟩ := h X P
  exact ⟨ρ, hρ.isLifting⟩

/-! ### Non-vacuity: measures charging every point -/

/-- If every point has positive mass, almost everywhere equality is equality. -/
theorem eq_of_ae_eq_of_measure_singleton_ne_zero (h : ∀ x, μ {x} ≠ 0) {β : Type*}
    {f g : α → β} (hfg : f =ᵐ[μ] g) : f = g := by
  funext x
  by_contra hx
  exact h x (measure_mono_null (singleton_subset_iff.2 hx) (ae_iff.1 hfg))

/-- If every point has positive mass, the identity is a lifting. -/
theorem isLifting_id_of_measure_singleton_ne_zero (h : ∀ x, μ {x} ≠ 0) :
    IsLifting μ id where
  ae_eq _ _ := EventuallyEq.rfl
  congr _ _ _ hfg := eq_of_ae_eq_of_measure_singleton_ne_zero h hfg
  map_one := rfl
  nonneg f _ hf := by
    intro x
    by_contra hx
    exact h x (measure_mono_null (singleton_subset_iff.2 hx) (ae_iff.1 hf))
  map_add _ _ _ _ := rfl
  map_smul _ _ _ := rfl
  map_mul _ _ _ _ := rfl

/-- **Non-vacuity of `HasConsistentLifting`**: for a probability measure charging every
point, the identity maps form a consistent lifting (the product measures also charge every
point). On atomless spaces no explicit lifting exists in general; there the existence of a
consistent lifting is `ConsistentLiftingExistence`. -/
theorem hasConsistentLifting_of_measure_singleton_ne_zero {P : Measure α}
    [IsProbabilityMeasure P] (h : ∀ x, P {x} ≠ 0) : HasConsistentLifting P := by
  refine ⟨id, fun _ => id, isLifting_id_of_measure_singleton_ne_zero h, fun n => ?_,
    fun _ _ _ _ => rfl⟩
  refine isLifting_id_of_measure_singleton_ne_zero fun x => ?_
  rw [Measure.pi_singleton]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h (x i)

end EmpiricalProcess
