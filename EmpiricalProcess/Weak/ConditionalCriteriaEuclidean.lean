/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.DeterminingClassesTransforms
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Theorem 1.13.1 (iii)–(vi): conditional weak convergence in `ℝᵏ`

van der Vaart and Wellner (2023), Theorem 1.13.1 (iii)–(vi) (pp. 76–77; proof pp. 77–78).

For `D = ℝᵏ`, conditional weak convergence `d_BL(L(Xₙ | 𝓑ₙ), L) →P* 0` (statement (i)) is
implied by convergence in probability of the conditional distribution functions at continuity
points of `L` (iii), of the conditional characteristic functions (iv), of the conditional moment
generating functions on a neighbourhood of `0` (v), or, for nonnegative `Xₙ`, of the conditional
Laplace transforms (vi).

## The library's setting

As in `EmpiricalProcess.Weak.ConditionalWeakConvergence`, the conditional laws are random laws
`κₙ : Ω → Measure D` (one sample space). Here they are moreover Markov kernels
(`Measurable (κ n)`), as conditional distributions on a Polish space are (p. 78). This gives the
measurability of `ω ↦ d_BL(κₙ(ω), L)` (`measurable_dBL_of_measurable`) that the book's passage
from almost sure to outer almost sure convergence uses implicitly, and the joint measurability
needed for (iv). The book's statements in terms of conditional expectations `E(f(Xₙ) | 𝓑ₙ)` are
the case where `κₙ` is a version of the conditional law of `Xₙ` given `𝓑ₙ` (as in
`condWeakConvOuterProb_iff_condExp`); the hypotheses below are written with `κₙ` directly.
Statements (iii) and (vi) are for `ℝᵏ = EuclideanSpace ℝ ι`, statements (iv) and (v) for any
finite-dimensional real inner product space.

## Main declarations

* `measurable_dBL_of_measurable`: `ω ↦ d_BL(κ(ω), L)` is measurable for a Markov kernel on a
  locally compact second countable metric space (through `exists_countable_BL1_seq_dense`, a
  countable subset of `BL₁` that is sequentially dense for pointwise convergence).
* `condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae`: the reduction of the proof
  (Lemma 1.9.2, a diagonal subsequence, a deterministic criterion), for a countable family of
  functionals and an almost sure side condition.
* `condWeakConvOuterProb_of_tendstoOuterProb_distribFun`: **Theorem 1.13.1, (iii) ⇒ (i)**;
  `condWeakConvOuterProb_of_tendstoOuterProb_condExp_distribFun` in conditional-expectation
  notation.
* `condWeakConvOuterProb_of_tendstoOuterProb_charFun`: **Theorem 1.13.1, (iv) ⇒ (i)**.
* `condWeakConvOuterProb_of_tendstoOuterProb_mgf`: **Theorem 1.13.1, (v) ⇒ (i)**.
* `condWeakConvOuterProb_of_tendstoOuterProb_laplace`: **Theorem 1.13.1, (vi) ⇒ (i)** under
  `L([0, ∞)ᵏ) = 1`; the book's form (integrability only) is
  `condWeakConvOuterProb_of_tendstoOuterProb_laplace_of_integrable` in
  `Weak.ConditionalLaplaceOrthant`.

## Deviations

* Markov kernels instead of arbitrary random laws (see above); one sample space for all `n`.
* (iv) is proved through countably many functionals (characteristic functions on a countable
  dense set and the Lévy tail functionals, whose convergence in probability follows by Fubini's
  theorem) instead of the book's uniform convergence on compacta.
* (vi) is proved here under `L([0, ∞)ᵏ) = 1`. The book assumes only `∫ e^{⟨t, x⟩} dL < ∞` for
  `t ≤ 0`, which together with the other hypotheses implies `L([0, ∞)ᵏ) = 1`; the book's form
  is `condWeakConvOuterProb_of_tendstoOuterProb_laplace_of_integrable` in
  `Weak.ConditionalLaplaceOrthant`. In (v) and (vi) the conditional moment generating function
  and Laplace transform are Bochner integrals.

## Elsewhere

* **Example 1.13.5** (random projection, p. 80) is in `Weak.RandomProjectionLimit` (`p = 1`) and
  `Weak.RandomProjectionGeneral` (every `p`); Hoeffding's trick itself is
  `condWeakConvOuterProb_iff_weakConv_prod`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### Measurability of `ω ↦ d_BL(κ(ω), L)` -/

section Measurability

variable {D : Type*} [MetricSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]

/-- On a locally compact second countable metric space, `BL₁` contains a countable subset `S`
such that every member of `BL₁` is a pointwise limit of a sequence from `S` (compact-open
separability of `C(D, ℝ)`). -/
theorem exists_countable_BL1_seq_dense : ∃ S : Set (D → ℝ), S.Countable ∧ S ⊆ BL1 D ∧
    ∀ f ∈ BL1 D, ∃ g : ℕ → D → ℝ, (∀ m, g m ∈ S) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)) := by
  set T : Set C(D, ℝ) := {f | ⇑f ∈ BL1 D}
  obtain ⟨t, htT, htc, hTt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace T).exists_countable_dense_subset
  refine ⟨(fun f : C(D, ℝ) => ⇑f) '' t, htc.image _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact htT hg
  · set F : C(D, ℝ) := ⟨f, hf.2.continuous⟩
    obtain ⟨g, hgt, hg⟩ := mem_closure_iff_seq_limit.1 (hTt (show F ∈ T from hf))
    exact ⟨fun m => ⇑(g m), fun m => ⟨g m, hgt m, rfl⟩,
      fun x => ((continuous_eval_const x).tendsto F).comp hg⟩

variable [MeasurableSpace D] [BorelSpace D]

omit [SecondCountableTopology D] [LocallyCompactSpace D] in
/-- `d_BL(ρ, L)` is the supremum over the countable family `S` of
`exists_countable_BL1_seq_dense`. -/
theorem dBL_eq_iSup_countable {S : Set (D → ℝ)} (hSB : S ⊆ BL1 D)
    (hS : ∀ f ∈ BL1 D, ∃ g : ℕ → D → ℝ, (∀ m, g m ∈ S) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (ρ L : Measure D) [IsProbabilityMeasure ρ] [IsProbabilityMeasure L] :
    dBL ρ L = ⨆ g : S, |∫ x, (g : D → ℝ) x ∂ρ - ∫ x, (g : D → ℝ) x ∂L| := by
  have hne : Nonempty S := by
    obtain ⟨g, hgS, -⟩ :=
      hS 0 ⟨fun x => by simp, (LipschitzWith.const (α := D) (0 : ℝ)).weaken zero_le_one⟩
    exact ⟨⟨g 0, hgS 0⟩⟩
  have hbdd : BddAbove (range fun g : S => |∫ x, (g : D → ℝ) x ∂ρ - ∫ x, (g : D → ℝ) x ∂L|) :=
    ⟨2, by rintro _ ⟨g, rfl⟩; exact abs_integral_sub_BL1_le_two (hSB g.2)⟩
  refine le_antisymm (Real.iSup_le (fun f => ?_) ?_) (ciSup_le fun g => ?_)
  · obtain ⟨g, hgS, hg⟩ := hS f f.2
    have hint : ∀ π : Measure D, IsProbabilityMeasure π →
        Tendsto (fun m => ∫ x, g m x ∂π) atTop (𝓝 (∫ x, (f : D → ℝ) x ∂π)) := fun π _ =>
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun m => (hSB (hgS m)).2.continuous.aestronglyMeasurable) (integrable_const 1)
        (fun m => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact (hSB (hgS m)).1 x) (Eventually.of_forall hg)
    have hlim := ((hint ρ inferInstance).sub (hint L inferInstance)).abs
    refine le_of_tendsto hlim (Eventually.of_forall fun m => ?_)
    exact le_ciSup (f := fun g : S => |∫ x, (g : D → ℝ) x ∂ρ - ∫ x, (g : D → ℝ) x ∂L|) hbdd
      ⟨g m, hgS m⟩
  · exact (abs_nonneg _).trans (le_ciSup hbdd (Classical.arbitrary S))
  · exact abs_integral_sub_le_dBL (hSB g.2)

/-- For a measurable random law `κ : Ω → Measure D` (a Markov kernel) on a locally compact
second countable metric space, `ω ↦ d_BL(κ(ω), L)` is measurable. This discharges the
measurability hypothesis of the reduction in the proof of Theorem 1.13.1 (pp. 77–78). -/
theorem measurable_dBL_of_measurable {Ω : Type*} [MeasurableSpace Ω] {κ : Ω → Measure D}
    (hκ : Measurable κ) [∀ ω, IsProbabilityMeasure (κ ω)] (L : Measure D)
    [IsProbabilityMeasure L] : Measurable fun ω => dBL (κ ω) L := by
  obtain ⟨S, hSc, hSB, hS⟩ := exists_countable_BL1_seq_dense (D := D)
  have : Countable S := hSc.to_subtype
  simp_rw [dBL_eq_iSup_countable hSB hS]
  refine Measurable.iSup fun g => ?_
  have hg : StronglyMeasurable (g : D → ℝ) :=
    (hSB g.2).2.continuous.measurable.stronglyMeasurable
  have := StronglyMeasurable.integral_kernel (κ := (⟨κ, hκ⟩ : Kernel Ω D)) hg
  exact continuous_abs.measurable.comp (this.measurable.sub_const _)

end Measurability

/-! ### The reduction with an almost sure side condition -/

section Reduction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Type*} [PseudoMetricSpace F]
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]

/-- **The reduction in the proof of Theorem 1.13.1, (iii)–(vi) ⇒ (i)** (pp. 77–78), with a
countable index set `J` and a side condition `P` that the random laws satisfy almost surely
(for (vi): concentration on `[0, ∞)ᵏ`). If `Tⱼ(κₙ) → Tⱼ(L)` in outer probability for every
`j ∈ J`, `P(κₙ(ω))` holds almost surely for every `n`, and for deterministic sequences of
probability measures satisfying `P`, convergence of all `Tⱼ` gives `d_BL(νₙ, L) → 0`, then
`κₙ → L` conditionally in outer probability (given measurability of `ω ↦ d_BL(κₙ(ω), L)`, which
`measurable_dBL_of_measurable` provides for Markov kernels). This generalizes
`condWeakConvOuterProb_of_tendstoOuterProb_functionals` (index set `ℕ`, no side condition). -/
theorem condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae [IsFiniteMeasure μ]
    {J : Type*} [Countable J] [Nonempty J] {κ : ℕ → Ω → Measure D} {L : Measure D}
    (P : Measure D → Prop) (T : J → Measure D → F)
    (hT : ∀ j, TendstoOuterProb μ (fun n ω => T j (κ n ω)) atTop fun _ => T j L)
    (hP : ∀ n, ∀ᵐ ω ∂μ, P (κ n ω))
    (hdet : ∀ ν : ℕ → Measure D, (∀ n, IsProbabilityMeasure (ν n)) → (∀ n, P (ν n)) →
      (∀ j, Tendsto (fun n => T j (ν n)) atTop (𝓝 (T j L))) →
      Tendsto (fun n => dBL (ν n) L) atTop (𝓝 0))
    [∀ n ω, IsProbabilityMeasure (κ n ω)] (hm : ∀ n, Measurable fun ω => dBL (κ n ω) L) :
    CondWeakConvOuterProb μ κ atTop L := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  have hG := tendstoOuterProb_geomDist (μ := μ) (X := fun n ω m => T (e m) (κ n ω))
    (X₀ := fun _ m => T (e m) L) fun m => hT (e m)
  rw [condWeakConvOuterProb_iff_subseq]
  intro φ hφ
  have hGφ : TendstoOuterProb μ
      (fun n ω => geomDist (fun m => T (e m) (κ (φ n) ω)) fun m => T (e m) L)
      atTop fun _ => 0 := fun ε hε => (hG ε hε).comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hψas⟩ := (tendstoOuterProb_iff_subseq.1 hGφ) id strictMono_id
  refine ⟨ψ, hψ, condWeakConvOuterAS_of_ae_tendsto ?_ fun n => hm _⟩
  filter_upwards [hψas.tendstoAS, ae_all_iff.2 hP] with ω hω hPω
  refine hdet (fun n => κ (φ (ψ n)) ω) (fun n => inferInstance) (fun n => hPω _) fun j => ?_
  obtain ⟨m, rfl⟩ := he j
  exact tendsto_of_tendsto_geomDist (x := fun n m => T (e m) (κ (φ (ψ n)) ω)) hω m

end Reduction

/-! ### Theorem 1.13.1 (iii) and (vi) -/

section Euclidean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem ofReal_distribFun (ρ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ρ]
    (x : EuclideanSpace ℝ ι) : ENNReal.ofReal (distribFun ρ x) = ρ (euclidLowerOrthant x) := by
  rw [distribFun, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The deterministic criterion of Example 1.3.5 (viii) in bounded Lipschitz form. -/
theorem tendsto_dBL_of_tendsto_distribFun {Q : Set (EuclideanSpace ℝ ι)}
    (hQ : ∀ x : EuclideanSpace ℝ ι, ∀ δ > 0, ∃ q ∈ Q, ∀ i, x i < q i ∧ q i < x i + δ)
    {ν : ℕ → Measure (EuclideanSpace ℝ ι)} (hν : ∀ n, IsProbabilityMeasure (ν n))
    {L : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure L]
    (h : ∀ q ∈ Q, Tendsto (fun n => distribFun (ν n) q) atTop (𝓝 (distribFun L q))) :
    Tendsto (fun n => dBL (ν n) L) atTop (𝓝 0) := by
  have hw := tendsto_of_tendsto_measure_euclidLowerOrthant (ν := fun n => ⟨ν n, hν n⟩)
    (L := ⟨L, inferInstance⟩) hQ fun q hq => by
      have h1 := ENNReal.tendsto_ofReal (h q hq)
      simp only [ofReal_distribFun] at h1
      exact h1
  exact tendsto_dBL_of_tendsto (μs := fun n => ⟨ν n, hν n⟩) (μ := ⟨L, inferInstance⟩) hw

/-- **Theorem 1.13.1, (iii) ⇒ (i)** (p. 76; proof pp. 77–78), for `D = ℝᵏ`: if
`P(Xₙ ≤ x | 𝓑ₙ) → L(x)` in outer probability at every continuity point `x` of the distribution
function of `L`, then `d_BL(L(Xₙ | 𝓑ₙ), L) → 0` in outer probability. Stated for random laws
`κₙ(ω)` (versions of the conditional laws) that are Markov kernels (`hκ`), which makes
`ω ↦ d_BL(κₙ(ω), L)` measurable; the book leaves this implicit. The proof is the book's:
countably many continuity points (`exists_countable_euclidLowerOrthant_continuity`), a diagonal
subsequence along which the conditional distribution functions converge almost surely, and the
deterministic criterion `tendsto_of_tendsto_measure_euclidLowerOrthant`. -/
theorem condWeakConvOuterProb_of_tendstoOuterProb_distribFun [IsFiniteMeasure μ]
    {κ : ℕ → Ω → Measure (EuclideanSpace ℝ ι)} (hκ : ∀ n, Measurable (κ n))
    [∀ n ω, IsProbabilityMeasure (κ n ω)] {L : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure L]
    (h : ∀ x, ContinuousAt (distribFun L) x →
      TendstoOuterProb μ (fun n ω => distribFun (κ n ω) x) atTop fun _ => distribFun L x) :
    CondWeakConvOuterProb μ κ atTop L := by
  obtain ⟨Q, hQc, hQ, hQL⟩ := exists_countable_euclidLowerOrthant_continuity L
  have : Countable Q := hQc.to_subtype
  have : Nonempty Q := by
    obtain ⟨q, hq, -⟩ := hQ 0 1 one_pos
    exact ⟨⟨q, hq⟩⟩
  refine condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae (F := ℝ) (fun _ => True)
    (fun (q : Q) ν => distribFun ν q) (fun q => h q (continuousAt_distribFun L (hQL q q.2)))
    (fun n => Eventually.of_forall fun _ => trivial) (fun ν hν _ hconv => ?_)
    fun n => measurable_dBL_of_measurable (hκ n) L
  exact tendsto_dBL_of_tendsto_distribFun hQ (ν := ν) (hν := hν) fun q hq => hconv ⟨q, hq⟩

/-- **Theorem 1.13.1, (iii) ⇒ (i)** in the book's notation: if `κₙ` is a version of the
conditional law of `Xₙ` given `𝓑ₙ` (tested on the indicators of the orthants `(−∞, x]`, so that
`P(Xₙ ≤ x | 𝓑ₙ) = κₙ(−∞, x]` almost surely) and `P(Xₙ ≤ x | 𝓑ₙ) → L(x)` in outer probability at
every continuity point `x` of `L`, then `d_BL(L(Xₙ | 𝓑ₙ), L) → 0` in outer probability. The
other statements (iv)–(vi) translate in the same way through `tendstoOuterProb_congr_ae`. -/
theorem condWeakConvOuterProb_of_tendstoOuterProb_condExp_distribFun [IsFiniteMeasure μ]
    {κ : ℕ → Ω → Measure (EuclideanSpace ℝ ι)} (hκ : ∀ n, Measurable (κ n))
    [∀ n ω, IsProbabilityMeasure (κ n ω)] {L : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure L] {m : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hκX : ∀ n x, (fun ω => distribFun (κ n ω) x) =ᵐ[μ]
      μ[(euclidLowerOrthant x).indicator (fun _ => (1 : ℝ)) ∘ X n | m n])
    (h : ∀ x, ContinuousAt (distribFun L) x →
      TendstoOuterProb μ (fun n => μ[(euclidLowerOrthant x).indicator (fun _ => (1 : ℝ)) ∘ X n |
        m n]) atTop fun _ => distribFun L x) :
    CondWeakConvOuterProb μ κ atTop L :=
  condWeakConvOuterProb_of_tendstoOuterProb_distribFun hκ fun x hx =>
    (tendstoOuterProb_congr_ae fun n => hκX n x).2 (h x hx)

omit [Fintype ι] in
private theorem inner_neg_natCast (m : ι → ℕ) [Fintype ι] (x : EuclideanSpace ℝ ι) :
    inner ℝ (WithLp.toLp 2 fun i => -(m i : ℝ)) x = -∑ i, (m i : ℝ) * x i := by
  simp [PiLp.inner_apply, Finset.sum_neg_distrib, mul_comm]

/-- **Theorem 1.13.1, (vi) ⇒ (i)** (p. 77; proof pp. 77–78), for `D = ℝᵏ`: if `Xₙ ≥ 0` (here: the
random laws `κₙ(ω)` are concentrated on `[0, ∞)ᵏ` almost surely), `L` lives on `[0, ∞)ᵏ`, and
`E(e^{⟨t, Xₙ⟩} | 𝓑ₙ) → ∫ e^{⟨t, x⟩} dL(x)` in outer probability for every `t ≤ 0`, then
`d_BL(L(Xₙ | 𝓑ₙ), L) → 0` in outer probability. Only `t` with nonpositive integer coordinates
are used (p. 78). As in `condWeakConvOuterProb_of_tendstoOuterProb_distribFun`, the random laws
are Markov kernels. The book assumes only `∫ e^{⟨t, x⟩} dL(x) < ∞` for `t ≤ 0`, which with the
other hypotheses implies `L([0, ∞)ᵏ) = 1`; here `L([0, ∞)ᵏ) = 1` (`hL`) is assumed instead (for
`t ≤ 0` it implies the book's finiteness condition). The book's form is
`condWeakConvOuterProb_of_tendstoOuterProb_laplace_of_integrable`
(`Weak.ConditionalLaplaceOrthant`). -/
theorem condWeakConvOuterProb_of_tendstoOuterProb_laplace [IsFiniteMeasure μ]
    {κ : ℕ → Ω → Measure (EuclideanSpace ℝ ι)} (hκ : ∀ n, Measurable (κ n))
    [∀ n ω, IsProbabilityMeasure (κ n ω)] {L : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure L] (hX : ∀ n, ∀ᵐ ω ∂μ, κ n ω nonnegOrthantᶜ = 0)
    (hL : L nonnegOrthantᶜ = 0)
    (h : ∀ t : EuclideanSpace ℝ ι, (∀ i, t i ≤ 0) →
      TendstoOuterProb μ (fun n ω => ∫ x, Real.exp (inner ℝ t x) ∂κ n ω) atTop
        fun _ => ∫ x, Real.exp (inner ℝ t x) ∂L) :
    CondWeakConvOuterProb μ κ atTop L := by
  refine condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae (F := ℝ)
    (J := ι → ℕ) (fun ν => ν nonnegOrthantᶜ = 0) (fun m ν => ∫ x, expNegPos m x ∂ν)
    (fun m => ?_) hX (fun ν hν hνO hconv => ?_) fun n => measurable_dBL_of_measurable (hκ n) L
  · have ht := h (WithLp.toLp 2 fun i => -(m i : ℝ)) fun i => by simp
    simp_rw [inner_neg_natCast] at ht
    show TendstoOuterProb μ (fun n ω => ∫ x, expNegPos m x ∂κ n ω) atTop
      fun _ => ∫ x, expNegPos m x ∂L
    rw [integral_expNegPos_eq hL]
    refine (tendstoOuterProb_congr_ae fun n => ?_).2 ht
    filter_upwards [hX n] with ω hω using integral_expNegPos_eq hω m
  · exact tendsto_dBL_of_tendsto (μs := fun n => ⟨ν n, hν n⟩) (μ := ⟨L, inferInstance⟩)
      (tendsto_of_tendsto_integral_expNegPos (ν := fun n => ⟨ν n, hν n⟩)
        (L := ⟨L, inferInstance⟩) hνO hL hconv)

end Euclidean

/-! ### Theorem 1.13.1 (iv) and (v) -/

section InnerProduct

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open scoped RealInnerProductSpace

/-- For a Markov kernel `κ`, `(ω, s) ↦ φ_{κ(ω)}(s z)` is jointly measurable. -/
theorem measurable_charFun_smul_of_measurable {κ : Ω → Measure E} (hκ : Measurable κ)
    [∀ ω, IsProbabilityMeasure (κ ω)] (z : E) :
    Measurable fun p : Ω × ℝ => charFun (κ p.1) (p.2 • z) := by
  let K₀ : Kernel Ω E := ⟨κ, hκ⟩
  have : IsMarkovKernel K₀ := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (κ ω))⟩
  let K : Kernel (Ω × ℝ) E := K₀.comap Prod.fst measurable_fst
  have hc : Continuous fun q : ℝ × E => Complex.exp (↑⟪q.2, q.1 • z⟫ * Complex.I) := by
    fun_prop
  have hf : StronglyMeasurable fun q : (Ω × ℝ) × E =>
      Complex.exp (↑⟪q.2, q.1.2 • z⟫ * Complex.I) :=
    (hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).stronglyMeasurable
  have := hf.integral_kernel_prod_right' (κ := K)
  simpa [charFun_apply, K, K₀] using this.measurable

/-- The Lévy tail functionals of the random laws converge in probability when the conditional
characteristic functions do (Fubini and dominated convergence). This is the step that replaces
the uniform convergence on compacta of the book's proof of (iv) ⇒ (i). -/
theorem tendstoOuterProb_charFunTail [IsFiniteMeasure μ] {κ : ℕ → Ω → Measure E}
    (hκ : ∀ n, Measurable (κ n)) [∀ n ω, IsProbabilityMeasure (κ n ω)] {L : Measure E}
    [IsProbabilityMeasure L]
    (h : ∀ t, TendstoOuterProb μ (fun n ω => charFun (κ n ω) t) atTop fun _ => charFun L t)
    (z : E) (m : ℕ) :
    TendstoOuterProb μ (fun n ω => charFunTail (κ n ω) z m) atTop
      fun _ => charFunTail L z m := by
  set a : ℝ := 1 / ((m : ℝ) + 1)
  have ha : 0 < a := by positivity
  set g : ℕ → Ω × ℝ → ℝ := fun n p => ‖charFun (κ n p.1) (p.2 • z) - charFun L (p.2 • z)‖
  have hgm : ∀ n, Measurable (g n) := fun n =>
    ((measurable_charFun_smul_of_measurable (hκ n) z).sub
      ((continuous_charFun.comp (continuous_id.smul continuous_const)).measurable.comp
        measurable_snd)).norm
  have hg0 : ∀ n p, 0 ≤ g n p := fun n p => norm_nonneg _
  have hg2 : ∀ n p, g n p ≤ 2 := fun n p => by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_charFun_le_one (μ := κ n p.1) (p.2 • z), norm_charFun_le_one (μ := L) (p.2 • z)]
  -- for each `s`, the expected distance tends to zero
  have h1 : ∀ s : ℝ, Tendsto (fun n => ∫ ω, g n (ω, s) ∂μ) atTop (𝓝 0) := by
    intro s
    have := TendstoOuterProb.tendsto_integral (μ := μ) (U := fun n ω => g n (ω, s))
      (U₀ := fun _ => 0) (C := 2) (fun ε hε => ?_)
      (fun n => ((hgm n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun n ω => by rw [abs_of_nonneg (hg0 n _)]; exact hg2 n _)
    · simpa using this
    · refine (h (s • z) ε hε).congr fun n => ?_
      congr 1
      ext ω
      simp [g, dist_eq_norm]
  set I : ℕ → ℝ := fun n => ∫ s in Ioc (-a) a, ∫ ω, g n (ω, s) ∂μ
  have hI : Tendsto I atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _s in Ioc (-a) a, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * μ.real univ)
      (fun n => ((hgm n).stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun s => ?_)
      (Eventually.of_forall h1)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => hg0 n _)]
    calc ∫ ω, g n (ω, s) ∂μ ≤ ∫ _ω, (2 : ℝ) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => hg0 n _) (integrable_const 2)
            (Eventually.of_forall fun ω => hg2 n _)
      _ = 2 * μ.real univ := by simp [mul_comm]
  -- the distance of the tail functionals is bounded by the integral of `g`
  set Y : ℕ → Ω → ℝ := fun n ω => ∫ s in Ioc (-a) a, g n (ω, s)
  have hY : ∀ n ω, ‖charFunTail (κ n ω) z m - charFunTail L z m‖ ≤ Y n ω := by
    intro n ω
    have hint : ∀ ρ : Measure E, IsProbabilityMeasure ρ →
        IntervalIntegrable (fun s : ℝ => charFun ρ (s • z)) volume (-a) a := fun ρ _ =>
      (continuous_charFun.comp (continuous_id.smul continuous_const)).intervalIntegrable _ _
    rw [charFunTail, charFunTail, ← intervalIntegral.integral_sub (hint _ inferInstance)
      (hint _ inferInstance), intervalIntegral.integral_of_le (by linarith)]
    exact norm_integral_le_integral_norm _
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    ((hgm n).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc (-a) a))).measurable
  have hY0 : ∀ n ω, 0 ≤ Y n ω := fun n ω => setIntegral_nonneg measurableSet_Ioc
    fun s _ => hg0 n _
  have hYint : ∀ n, Integrable (Y n) μ := fun n =>
    Integrable.of_bound (hYm n).aestronglyMeasurable (2 * (2 * a))
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY0 n ω)]
        calc Y n ω ≤ ∫ _s in Ioc (-a) a, (2 : ℝ) :=
              setIntegral_mono_on ((integrable_const 2).mono' ((hgm n).comp
                (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                (Eventually.of_forall fun s => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n _)]; exact hg2 n _))
                (integrable_const 2) measurableSet_Ioc fun s _ => hg2 n _
          _ = 2 * (2 * a) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
              simp only [smul_eq_mul]; ring)
  have hEY : ∀ n, ∫ ω, Y n ω ∂μ = I n := fun n => by
    refine integral_integral_swap (f := fun ω s => g n (ω, s)) ?_
    refine Integrable.of_bound (hgm n).aestronglyMeasurable 2
      (Eventually.of_forall fun p => ?_)
    show ‖g n (p.1, p.2)‖ ≤ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n _)]
    exact hg2 n _
  -- Markov's inequality
  intro ε hε
  have hbound : ∀ n, μ {ω | ε < dist (charFunTail (κ n ω) z m) (charFunTail L z m)} ≤
      ENNReal.ofReal (I n / ε) := by
    intro n
    have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hY0 n)) (hYint n) ε
    rw [hEY] at hM
    calc μ {ω | ε < dist (charFunTail (κ n ω) z m) (charFunTail L z m)}
        ≤ μ {ω | ε ≤ Y n ω} := measure_mono fun ω hω => by
          have : ε < ‖charFunTail (κ n ω) z m - charFunTail L z m‖ := by
            simpa [dist_eq_norm] using hω
          exact (this.trans_le (hY n ω)).le
      _ = ENNReal.ofReal (μ.real {ω | ε ≤ Y n ω}) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (I n / ε) := ENNReal.ofReal_le_ofReal (by
          rw [le_div_iff₀ hε]; linarith)
  have hlim : Tendsto (fun n => ENNReal.ofReal (I n / ε)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hI.div_const ε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le) hbound

/-- **Theorem 1.13.1, (iv) ⇒ (i)** (p. 77; proof p. 78), for `D = ℝᵏ` (here any
finite-dimensional real inner product space): if `E(e^{i⟨t, Xₙ⟩} | 𝓑ₙ) → ∫ e^{i⟨t, x⟩} dL(x)` in
outer probability for every `t`, then `d_BL(L(Xₙ | 𝓑ₙ), L) → 0` in outer probability. Stated for
random laws `κₙ(ω)` that are Markov kernels (`hκ`). The proof differs from the book's: instead of
upgrading to convergence uniformly on compacta (Theorem 1.5.7, Lemma 1.10.2 (iii)), it adds to
the characteristic functions at a countable dense set the countably many Lévy tail functionals
`charFunTail`, whose convergence in probability follows by Fubini's theorem
(`tendstoOuterProb_charFunTail`), and applies the countable criterion
`tendsto_of_tendsto_charFun_dense`. -/
theorem condWeakConvOuterProb_of_tendstoOuterProb_charFun [IsFiniteMeasure μ]
    {κ : ℕ → Ω → Measure E} (hκ : ∀ n, Measurable (κ n)) [∀ n ω, IsProbabilityMeasure (κ n ω)]
    {L : Measure E} [IsProbabilityMeasure L]
    (h : ∀ t, TendstoOuterProb μ (fun n ω => charFun (κ n ω) t) atTop fun _ => charFun L t) :
    CondWeakConvOuterProb μ κ atTop L := by
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable Q := hQc.to_subtype
  have : Nonempty (Q ⊕ (Fin (Module.finrank ℝ E) × ℕ)) := by
    obtain ⟨q, hq⟩ := hQd.nonempty
    exact ⟨Sum.inl ⟨q, hq⟩⟩
  refine condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae (F := ℂ)
    (J := Q ⊕ (Fin (Module.finrank ℝ E) × ℕ)) (fun _ => True)
    (fun j ν => Sum.elim (fun t : Q => charFun ν t) (fun p => charFunTail ν (b p.1) p.2) j)
    ?_ (fun n => Eventually.of_forall fun _ => trivial) (fun ν hν _ hconv => ?_)
    fun n => measurable_dBL_of_measurable (hκ n) L
  · rintro (t | ⟨j, m⟩)
    · exact h t
    · exact tendstoOuterProb_charFunTail hκ h (b j) m
  · exact tendsto_dBL_of_tendsto (μs := fun n => ⟨ν n, hν n⟩) (μ := ⟨L, inferInstance⟩)
      (tendsto_of_tendsto_charFun_dense b hQd (ν := fun n => ⟨ν n, hν n⟩)
        (L := ⟨L, inferInstance⟩) (fun t ht => hconv (Sum.inl ⟨t, ht⟩))
        fun j m => hconv (Sum.inr (j, m)))

/-- **Theorem 1.13.1, (v) ⇒ (i)** (p. 77; proof pp. 77–78), for `D = ℝᵏ` (here any
finite-dimensional real inner product space): if `∫ e^{⟨t, x⟩} dL(x) < ∞` and
`E(e^{⟨t, Xₙ⟩} | 𝓑ₙ) → ∫ e^{⟨t, x⟩} dL(x)` in outer probability for every `t` in a
neighbourhood `G` of `0`, then `d_BL(L(Xₙ | 𝓑ₙ), L) → 0` in outer probability. Stated for random
laws `κₙ(ω)` that are Markov kernels (`hκ`); the conditional moment generating function is the
Bochner integral, which is `0` where `e^{⟨t, ·⟩}` is not `κₙ(ω)`-integrable (on that event the
book's value is `+∞`, and both are far from the positive finite limit). The proof is the book's,
through a countable dense subset of `G` and `tendsto_of_tendsto_integral_exp_inner`. -/
theorem condWeakConvOuterProb_of_tendstoOuterProb_mgf [IsFiniteMeasure μ]
    {κ : ℕ → Ω → Measure E} (hκ : ∀ n, Measurable (κ n)) [∀ n ω, IsProbabilityMeasure (κ n ω)]
    {L : Measure E} [IsProbabilityMeasure L] {G : Set E} (hG : G ∈ 𝓝 0)
    (hL : ∀ t ∈ G, Integrable (fun x => Real.exp ⟪t, x⟫) L)
    (h : ∀ t ∈ G, TendstoOuterProb μ (fun n ω => ∫ x, Real.exp ⟪t, x⟫ ∂κ n ω) atTop
      fun _ => ∫ x, Real.exp ⟪t, x⟫ ∂L) :
    CondWeakConvOuterProb μ κ atTop L := by
  obtain ⟨T, hTG, hTc, hGT⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace G).exists_countable_dense_subset
  have : Countable T := hTc.to_subtype
  have : Nonempty T := by
    have h0 : (0 : E) ∈ closure T := hGT (mem_of_mem_nhds hG)
    obtain ⟨t, ht⟩ := (mem_closure_iff.1 h0) univ isOpen_univ (mem_univ _)
    exact ⟨⟨t, ht.2⟩⟩
  refine condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae (F := ℝ) (J := T)
    (fun _ => True) (fun t ν => ∫ x, Real.exp ⟪(t : E), x⟫ ∂ν) (fun t => h t (hTG t.2))
    (fun n => Eventually.of_forall fun _ => trivial) (fun ν hν _ hconv => ?_)
    fun n => measurable_dBL_of_measurable (hκ n) L
  exact tendsto_dBL_of_tendsto (μs := fun n => ⟨ν n, hν n⟩) (μ := ⟨L, inferInstance⟩)
    (tendsto_of_tendsto_integral_exp_inner hG hTG hGT (ν := fun n => ⟨ν n, hν n⟩)
      (L := ⟨L, inferInstance⟩) hL fun t ht => hconv ⟨t, ht⟩)

end InnerProduct

/-! ### Non-vacuity

Random laws `κₙ(ω) = δ_{aₙ}` with deterministic `aₙ → 0`, `aₙ ≠ 0`, satisfy the hypotheses of
each of the four theorems with the limit `L = δ₀`, and the conclusion is not trivial
(`κₙ ≠ L`). They also exercise `condWeakConvOuterProb_of_tendstoOuterProb_functionals_of_ae`. -/

section Examples

open scoped RealInnerProductSpace

/-- A deterministic convergent sequence converges in outer probability. -/
theorem tendstoOuterProb_of_tendsto_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [PseudoMetricSpace F] {c : ℕ → F} {c₀ : F} (h : Tendsto c atTop (𝓝 c₀)) :
    TendstoOuterProb μ (fun n (_ : Ω) => c n) atTop fun _ => c₀ := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.1 h) ε hε] with n hn
  have : {_ω : Ω | ε < dist (c n) c₀} = ∅ := by
    ext ω; simp [not_lt.2 hn.le]
  simp [this]

theorem distribFun_dirac {ι : Type*} [Fintype ι] (a x : EuclideanSpace ℝ ι) :
    distribFun (Measure.dirac a) x = (euclidLowerOrthant x).indicator (fun _ => (1 : ℝ)) a := by
  rw [distribFun, measureReal_def, Measure.dirac_apply' a (measurableSet_euclidLowerOrthant x)]
  by_cases h : a ∈ euclidLowerOrthant x <;> simp [h]

private theorem tendsto_one_div_smul (v : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 0) := by
  have h := Tendsto.smul_const (f := fun n : ℕ => 1 / ((n : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat v
  simpa using h

/-- The diagonal vector `(1, 1) ∈ ℝ²`. -/
private noncomputable def diagTwo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => 1

/-- The distribution functions of `δ_{−(n+1)⁻¹ (1, 1)}` converge to that of `δ₀` at every
point. -/
private theorem tendsto_distribFun_dirac_neg_diagTwo (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ => distribFun (Measure.dirac (-((1 / ((n : ℝ) + 1)) • diagTwo))) x)
      atTop (𝓝 (distribFun (Measure.dirac 0) x)) := by
  simp only [distribFun_dirac]
  by_cases hx : (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclidLowerOrthant x
  · rw [indicator_of_mem hx]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have hmem : -((1 / ((n : ℝ) + 1)) • diagTwo) ∈ euclidLowerOrthant x := fun i => by
      have h0 := hx i
      have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      simp only [PiLp.zero_apply] at h0
      simp [diagTwo]
      linarith
    exact (indicator_of_mem hmem (fun _ => (1 : ℝ))).symm
  · rw [indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x i < 0 := by
      by_contra hno
      push Not at hno
      exact hx fun i => by simpa using hno i
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (neg_pos.2 hi)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [indicator_of_notMem fun hmem => ?_]
    have h1 := hmem i
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    simp [diagTwo] at h1
    simp only [one_div] at h2 hN
    linarith

/-- Non-vacuity of Theorem 1.13.1 (iii): `δ_{−(n+1)⁻¹ (1, 1)} → δ₀`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    CondWeakConvOuterProb μ
      (fun (n : ℕ) (_ : Ω) => Measure.dirac (-((1 / ((n : ℝ) + 1)) • diagTwo))) atTop
      (Measure.dirac 0) :=
  condWeakConvOuterProb_of_tendstoOuterProb_distribFun (fun _ => measurable_const)
    fun x _ => tendstoOuterProb_of_tendsto_const (tendsto_distribFun_dirac_neg_diagTwo x)

/-- Non-vacuity of the conditional-expectation form of Theorem 1.13.1 (iii): the ambient
σ-field, `Xₙ ≡ −(n+1)⁻¹ (1, 1)` and `κₙ = δ_{Xₙ}`. -/
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    CondWeakConvOuterProb μ
      (fun (n : ℕ) (_ : Ω) => Measure.dirac (-((1 / ((n : ℝ) + 1)) • diagTwo))) atTop
      (Measure.dirac 0) := by
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n _ => -((1 / ((n : ℝ) + 1)) • diagTwo)
  have hce : ∀ n x, μ[(euclidLowerOrthant x).indicator (fun _ => (1 : ℝ)) ∘ X n | mΩ] =
      fun ω => distribFun (Measure.dirac (X n ω)) x := fun n x => by
    have hconst : (euclidLowerOrthant x).indicator (fun _ => (1 : ℝ)) ∘ X n = fun _ =>
        (euclidLowerOrthant x).indicator (fun _ => (1 : ℝ)) (-((1 / ((n : ℝ) + 1)) • diagTwo)) :=
      rfl
    rw [hconst, condExp_const le_rfl]
    ext ω
    simp [distribFun_dirac, X]
  refine condWeakConvOuterProb_of_tendstoOuterProb_condExp_distribFun (m := fun _ => mΩ) (X := X)
    (fun _ => measurable_const) (fun n x => by rw [hce]) fun x _ => ?_
  simp only [hce, X]
  exact tendstoOuterProb_of_tendsto_const (tendsto_distribFun_dirac_neg_diagTwo x)

/-- Non-vacuity of Theorem 1.13.1 (iv): `δ_{(n+1)⁻¹ v} → δ₀`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : EuclideanSpace ℝ (Fin 2)) :
    CondWeakConvOuterProb μ (fun (n : ℕ) (_ : Ω) => Measure.dirac ((1 / ((n : ℝ) + 1)) • v))
      atTop (Measure.dirac 0) := by
  refine condWeakConvOuterProb_of_tendstoOuterProb_charFun (fun _ => measurable_const)
    fun t => tendstoOuterProb_of_tendsto_const ?_
  simp only [charFun_dirac]
  have hc : Continuous fun a : EuclideanSpace ℝ (Fin 2) => Complex.exp (↑⟪a, t⟫ * Complex.I) := by
    fun_prop
  exact (hc.tendsto 0).comp (tendsto_one_div_smul v)

/-- Non-vacuity of Theorem 1.13.1 (v): `δ_{(n+1)⁻¹ v} → δ₀`, with `G = ℝ²`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : EuclideanSpace ℝ (Fin 2)) :
    CondWeakConvOuterProb μ (fun (n : ℕ) (_ : Ω) => Measure.dirac ((1 / ((n : ℝ) + 1)) • v))
      atTop (Measure.dirac 0) := by
  refine condWeakConvOuterProb_of_tendstoOuterProb_mgf (fun _ => measurable_const)
    (G := univ) univ_mem (fun t _ => integrable_dirac (by simp)) fun t _ =>
      tendstoOuterProb_of_tendsto_const ?_
  simp only [integral_dirac]
  have hc : Continuous fun a : EuclideanSpace ℝ (Fin 2) => Real.exp ⟪t, a⟫ := by fun_prop
  exact (hc.tendsto 0).comp (tendsto_one_div_smul v)

/-- Non-vacuity of Theorem 1.13.1 (vi): `δ_{(n+1)⁻¹ (1, 1)} → δ₀` on `[0, ∞)²`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    CondWeakConvOuterProb μ
      (fun (n : ℕ) (_ : Ω) => Measure.dirac ((1 / ((n : ℝ) + 1)) • diagTwo)) atTop
      (Measure.dirac 0) := by
  have hO : ∀ a : EuclideanSpace ℝ (Fin 2), a ∈ nonnegOrthant →
      Measure.dirac a nonnegOrthantᶜ = 0 := fun a ha => by
    rw [Measure.dirac_apply' a isClosed_nonnegOrthant.isOpen_compl.measurableSet]
    simp [ha]
  refine condWeakConvOuterProb_of_tendstoOuterProb_laplace (fun _ => measurable_const)
    (fun n => Eventually.of_forall fun _ => hO _ fun i => ?_) (hO 0 fun i => le_rfl)
    fun t _ => tendstoOuterProb_of_tendsto_const ?_
  · simp only [diagTwo, PiLp.smul_apply, smul_eq_mul, mul_one]
    positivity
  · simp only [integral_dirac]
    have hc : Continuous fun a : EuclideanSpace ℝ (Fin 2) => Real.exp ⟪t, a⟫ := by fun_prop
    exact (hc.tendsto 0).comp (tendsto_one_div_smul diagTwo)

end Examples

end EmpiricalProcess
