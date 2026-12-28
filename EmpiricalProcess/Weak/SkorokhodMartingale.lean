/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodLenglart
import EmpiricalProcess.Weak.SkorokhodHalfLineStoppingTightness
import EmpiricalProcess.Weak.BallHilbertCriteria

/-!
# Theorem 1.14.27: tightness of martingales through the predictable quadratic variation

van der Vaart and Wellner (2023), §1.14.2.4, p. 104: **Theorem 1.14.27** (tightness through
predictable variation) and the first half of **Example 1.14.28**, for martingales that are
constant between the times of a deterministic grid ("step martingales"): `Xₙ(t) = Mₙ(Nₙ(t))` for a
square-integrable discrete-time martingale `Mₙ` and a nondecreasing clock `Nₙ : [0, ∞) → ℕ`.

## Main declarations

* `halfLineNaturalFiltration_le_of_apply_eq_comp`: the natural filtration of `Xₙ` at time `v`
  is contained in `ℱₙ(Nₙ(v))`.
* `isStoppingTime_comp_add_of_isFinitelyDiscreteStoppingTime`: a finitely discrete stopping time
  `τ` of `Xₙ` gives the discrete stopping times `Nₙ(τ + d)`, `d ≥ 0`.
* `asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar`: **Theorem 1.14.27** for step
  martingales, with the limit-point condition on `⟨Xₙ⟩` in its modulus form;
  `asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar'` takes `⟨Xₙ⟩` as maps into
  `D[0, ∞)` that are asymptotically tight, as in the book.
* `asymptoticallyTight_skorokhodHalfLine_of_tendsto_predictableQuadVar`: **Example 1.14.28**,
  first assertion, in corrected form: `⟨Xₙ⟩(t) → C(t)` in probability for every `t ≥ 0`, with
  `C` continuous and deterministic, implies asymptotic tightness of `Xₙ`
  (`abs_sub_le_of_monotone_of_grid` is the deterministic step).
* `exists_not_asymptoticallyTight_of_tendsto_predictableQuadVar_pos`: **Example 1.14.28 is false
  as printed** (convergence only for `t > 0`): a fair sign revealed at time `1/(n + 1)`.
* Non-vacuity: the step martingales `Xₙ = (n + 1)^{-1/2} ξ 1{1 ≤ ·}`, with a fair sign `ξ`,
  satisfy the hypotheses of both theorems with a nonzero martingale.

## Conventions and deviations

* **Step martingales.** The book's `Xₙ` is a locally square-integrable cadlag martingale for a
  filtration satisfying the usual conditions, with its continuous-time predictable quadratic
  variation `⟨Xₙ⟩`. Continuous-time stochastic calculus (predictable projections, the
  Doob–Meyer decomposition, localization) is not available, so the theorem is proved for
  `Xₙ(t) = Mₙ(Nₙ(t))` with `Mₙ` a square-integrable martingale for a discrete filtration
  `(ℱₙ,ₖ)ₖ` and `Nₙ` nondecreasing. The hypotheses are stated for the discrete predictable
  quadratic variation `⟨Mₙ⟩ ∘ Nₙ` (`predictableQuadVar`). It is the continuous-time predictable
  quadratic variation `⟨Xₙ⟩` (for the filtration `t ↦ ℱₙ,Nₙ(t)`) when `Nₙ(0) = 0` and `Nₙ`
  increases by unit jumps, for instance `Nₙ(t) = ⌊nt⌋` (martingale difference arrays observed on
  a grid, the setting of the martingale central limit theorem); in general it is not: if `Nₙ`
  jumps by `2` or more, `⟨Mₙ⟩ ∘ Nₙ` is not predictable for `t ↦ ℱₙ,Nₙ(t)`, and if `Nₙ(0) > 0`,
  `⟨Mₙ⟩(Nₙ(0)) ≠ 0 = ⟨Xₙ⟩(0)` in general. The theorem holds for any nondecreasing `Nₙ` with
  `⟨Mₙ⟩ ∘ Nₙ` in the hypotheses. This process may be given as any `Aₙ` with
  `Aₙ(t) = ⟨Mₙ⟩(Nₙ(t))` almost surely for each `t`.
* **The limit-point condition.** The book assumes that `⟨Xₙ⟩` is asymptotically tight in
  `D[0, ∞)` with continuous weak limit points, and uses only its consequence (through
  Theorem 1.5.7 and its addendum) that the modulus of continuity
  `sup_{s, t ≤ T, |s − t| ≤ δₙ} |⟨Xₙ⟩(s) − ⟨Xₙ⟩(t)|` tends to zero in probability for every
  `δₙ → 0`, together with the tightness of the marginals `⟨Xₙ⟩(t)`. These two consequences are
  the hypotheses here (`hAc`, `hAt`). The passage from the book's formulation is
  `tendsto_measure_halfLineModulus_of_continuous_limitPoints` in
  `EmpiricalProcess.Weak.SkorokhodMartingaleLimitPoints`, which also states the theorem in the
  book's form (`asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar_limitPoints`).
  `hAc` uses `|s − t| ≤ δₙ` (the book: `< δₙ`, which suffices for its cadlag `⟨Xₙ⟩` by right
  continuity) because `Aₙ` is not assumed right-continuous.
* `Xₙ(0) = 0` is weakened to `Mₙ(0) = 0` almost surely (so `Xₙ(0) = Mₙ(Nₙ(0))` need not vanish).
  The proof is the book's: Lenglart's inequality at the stopping times `Nₙ(τₙ)` and
  `Nₙ(τₙ + δₙ)` (`measure_sq_sub_le_of_martingale`) gives Aldous's condition (1.14.11) and the
  tightness of the marginals, and Corollary 1.14.19
  (`asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes`) concludes.
* Example 1.14.28: convergence in probability is `P(|Aₙ(t) − C(t)| > ε) → 0`; `C : [0, ∞) → ℝ`
  is continuous. The book's "pointwise convergence to the continuous function `C` implies
  uniform convergence on compacta" uses that `⟨Xₙ⟩` is nondecreasing; this holds almost surely
  for the discrete predictable quadratic variation (`monotone_predictableQuadVar`).
* **Book error (Example 1.14.28, p. 104).** The book assumes convergence for every `t > 0`.
  This does not suffice: with `Xₙ(0) = 0` one has `⟨Xₙ⟩(0) = 0`, and a limit with `C(0) ≠ 0` can
  be approached by jumps of `⟨Xₙ⟩` at times tending to `0`. For a fair sign `ξ` revealed at time
  `1/(n + 1)`, `Xₙ = ξ 1{1/(n + 1) ≤ ·}` is a square-integrable martingale with
  `⟨Xₙ⟩ = 1{1/(n + 1) ≤ ·} → 1` at every `t > 0`, but `Xₙ` is not asymptotically tight in
  `D[0, ∞)` (`exists_not_asymptoticallyTight_of_tendsto_predictableQuadVar_pos`). The theorem
  here assumes convergence at every `t ≥ 0`; under the book's `Xₙ(0) = 0` (here: `Nₙ(0) = 0`, so
  that `⟨Mₙ⟩(Nₙ(0)) = 0`) this forces `C(0) = 0`.

## Not formalized

* Predictability of `⟨Xₙ⟩` in continuous time. Cadlag square-integrable martingales with
  continuous compensators are treated in `EmpiricalProcess.Weak.SkorokhodMartingaleContinuous`;
  cadlag locally square-integrable martingales with compensators that may jump are treated in
  `EmpiricalProcess.Weak.SkorokhodMartingaleJumps`, with predictability entering as the
  stopping-time property `IsLevelAnnounceable` used by Lenglart's inequality.
* The second half of Example 1.14.28 (convergence to a Gaussian martingale), which the book
  refers to Jacod and Shiryaev (1987), Theorem VIII.3.12, is proved for step martingales in
  `EmpiricalProcess.Weak.SkorokhodMartingaleGaussian`, in corrected form (the conditional
  Lindeberg condition added, convergence at every `t ≥ 0`), with the martingale central limit
  theorem for the finite-dimensional marginals as an explicit hypothesis, which is proved in
  `EmpiricalProcess.Weak.SkorokhodMartingaleFidiCLT`; for cadlag square-integrable martingales
  in continuous time, with the conditional Lindeberg condition along deterministic skeletons, in
  `EmpiricalProcess.Weak.SkorokhodMartingaleGaussianContinuous` (for random compensators the
  convergence of the conditional variances of the skeletons is an additional hypothesis). The
  printed form is refuted in `EmpiricalProcess.Weak.SkorokhodExponentialJump`.
* Theorem 1.14.29 (semimartingales through their characteristic triplets) is proved in
  `EmpiricalProcess.Weak.SkorokhodSemimartingale` in the form of its proof (a decomposition into
  a locally square-integrable martingale, a dominated drift and a big-jump remainder); jump
  measures, their compensators, the canonical decomposition of a semimartingale and the
  modified second characteristic are not formalized.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Stopping times of step processes -/

section Single

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
  {N : ℝ≥0 → ℕ} {X : Ω → SkorokhodHalfLine ℝ}

/-- **The natural filtration of a step process** `X(t) = M(N(t))` at time `v` is contained in
`ℱ(N(v))`, for an adapted `M` and a nondecreasing clock `N`. -/
theorem halfLineNaturalFiltration_le_of_apply_eq_comp (hM : StronglyAdapted ℱ M)
    (hN : Monotone N) (hXM : ∀ ω t, X ω t = M (N t) ω) (hX : ∀ t, Measurable fun ω => X ω t)
    (v : ℝ) : halfLineNaturalFiltration X hX v ≤ ℱ (N (Real.toNNReal v)) := by
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  have hm : Measurable[ℱ (N (Real.toNNReal v))] (M (N (Real.toNNReal j))) :=
    ((hM _).mono (ℱ.mono (hN (Real.toNNReal_le_toNNReal hj)))).measurable
  convert hm using 1
  exact funext fun ω => hXM ω _

/-- **Discrete stopping times from a finitely discrete stopping time** of a step process
`X(t) = M(N(t))`: if `τ` is a finitely discrete stopping time of the natural filtration of `X`
and `d ≥ 0`, then `N(τ + d)` is a stopping time of `ℱ`. -/
theorem isStoppingTime_comp_add_of_isFinitelyDiscreteStoppingTime (hM : StronglyAdapted ℱ M)
    (hN : Monotone N) (hXM : ∀ ω t, X ω t = M (N t) ω) (hX : ∀ t, Measurable fun ω => X ω t)
    {a b : ℝ} {τ : Ω → ℝ} (hτ : IsFinitelyDiscreteStoppingTime (halfLineNaturalFiltration X hX)
      a b τ) {d : ℝ} (hd : 0 ≤ d) :
    IsStoppingTime ℱ (fun ω => (N (Real.toNNReal (τ ω + d)) : WithTop ℕ)) := by
  refine isStoppingTime_natCast_iff.2 fun k => ?_
  have hS : {ω | N (Real.toNNReal (τ ω + d)) ≤ k} =
      ⋃ v ∈ {v ∈ range τ | N (Real.toNNReal (v + d)) ≤ k}, {ω | τ ω ≤ v} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_range, exists_prop]
    constructor
    · intro h
      exact ⟨τ ω, ⟨⟨ω, rfl⟩, h⟩, le_rfl⟩
    · rintro ⟨v, ⟨-, hv⟩, hτv⟩
      exact (hN (Real.toNNReal_le_toNNReal (by linarith))).trans hv
  rw [hS]
  refine MeasurableSet.biUnion (hτ.2.1.subset (sep_subset _ _)).countable fun v hv => ?_
  refine ℱ.mono hv.2 _ (ℱ.mono (hN (Real.toNNReal_le_toNNReal (by linarith))) _ ?_)
  exact halfLineNaturalFiltration_le_of_apply_eq_comp hM hN hXM hX v _ (hτ.measurableSet_le v)

end Single

/-! ### Theorem 1.14.27 -/

section Theorem

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
  {N : ℕ → ℝ≥0 → ℕ} {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
private theorem lt_abs_subset_sq_le {Ω' : Type*} {a b : Ω' → ℝ} {r : ℝ} (hr : 0 < r) :
    {ω | r < |a ω - b ω|} ⊆ {ω | r ^ 2 ≤ (a ω - b ω) ^ 2} := fun ω hω => by
  simp only [mem_ofPred_eq] at hω ⊢
  rw [← sq_abs (a ω - b ω)]
  exact pow_le_pow_left₀ hr.le hω.le 2

/-- **Theorem 1.14.27** (p. 104) for step martingales: let `Mₙ` be a square-integrable martingale
for a filtration `(ℱₙ,ₖ)ₖ` with `Mₙ(0) = 0`, `Nₙ : [0, ∞) → ℕ` nondecreasing, and `Xₙ` the
process in `D[0, ∞)` with `Xₙ(t) = Mₙ(Nₙ(t))`. If `Aₙ` is a version of the discrete predictable
quadratic variation `⟨Mₙ⟩ ∘ Nₙ` (which is `⟨Xₙ⟩` when `Nₙ(0) = 0` and `Nₙ` has unit jumps, as
for `Nₙ(t) = ⌊nt⌋`; see the module docstring) whose marginals are asymptotically tight and
whose modulus of continuity on
every `[0, T]` tends to zero in probability along every `δₙ → 0` (the content of "asymptotically
tight in `D[0, ∞)` with continuous weak limit points" used in the book's proof), then `Xₙ` is
asymptotically tight in `D[0, ∞)`.

Deviations: the martingales are step martingales (see the module docstring), and the
limit-point hypothesis enters in its modulus form `hAc` with marginal tightness `hAt`.
The proof is the book's: Lenglart's inequality at stopping times gives Aldous's condition and
the tightness of the marginals of `Xₙ`, and Corollary 1.14.19 applies. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (hM2 : ∀ n k, MemLp (M n k) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) (hN : ∀ n, Monotone (N n))
    (hXM : ∀ n ω t, X n ω t = M n (N n t) ω) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hAM : ∀ n t, ∀ᵐ ω ∂μ n, A n ω t = predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω)
    (hAt : ∀ t, AsymptoticallyTight μ (fun n ω => A n ω t) atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  set Q : ∀ n, ℕ → Ω n → ℝ := fun n => predictableQuadVar (M n) (ℱ n) (μ n) with hQ
  have hXmeas : ∀ n t, Measurable fun ω => X n ω t := fun n t => by
    have heq : (fun ω => X n ω t) = M n (N n t) := funext fun ω => hXM n ω t
    rw [heq]
    exact ((hM n).stronglyAdapted _).measurable.mono ((ℱ n).le _) le_rfl
  -- Lenglart's inequality for increments between bounded stopping times
  have hkey : ∀ n (κ κ' : Ω n → ℕ), IsStoppingTime (ℱ n) (fun ω => (κ ω : WithTop ℕ)) →
      IsStoppingTime (ℱ n) (fun ω => (κ' ω : WithTop ℕ)) → (∀ ω, κ ω ≤ κ' ω) →
      ∀ K : ℕ, (∀ ω, κ' ω ≤ K) → ∀ r η : ℝ, 0 < r → 0 ≤ η →
      μ n {ω | r < |M n (κ' ω) ω - M n (κ ω) ω|} ≤ ENNReal.ofReal (η / r ^ 2) +
        μ n {ω | η ≤ Q n (κ' ω) ω - Q n (κ ω) ω} :=
    fun n κ κ' hκ hκ' hle K hK r η hr hη =>
      (measure_mono (lt_abs_subset_sq_le hr)).trans
        (measure_sq_sub_le_of_martingale (hM n) (hM2 n) hκ hκ' hle hK (by positivity) hη)
  refine asymptoticallyTight_skorokhodHalfLine_of_aldousStoppingTimes hXmeas dense_univ
    (fun t _ => ?_) fun c τ hτ δ hδ0 hδa hδ r hr => ?_
  · -- tightness of the marginals
    refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ?_
    obtain ⟨R, hR⟩ := (hAt t).exists_limsup_norm_gt_le (half_pos hε)
    set η : ℝ := max R 0 + 1 with hη
    have hη0 : 0 < η := by positivity
    set r : ℝ := Real.sqrt (2 * η / ε) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hηr : η / r ^ 2 = ε / 2 := by
      rw [hr, Real.sq_sqrt (by positivity)]
      field_simp
    refine ⟨r, ?_⟩
    have hbound : ∀ n, μ n {ω | r < |X n ω t|} ≤
        ENNReal.ofReal (ε / 2) + μ n {ω | R < ‖A n ω t‖} := fun n => by
      have h := hkey n (fun _ => 0) (fun _ => N n t)
        (isStoppingTime_natCast_iff.2 fun k => MeasurableSet.const _)
        (isStoppingTime_natCast_iff.2 fun k => MeasurableSet.const _) (fun _ => Nat.zero_le _)
        (N n t) (fun _ => le_rfl) r η hr0 hη0.le
      rw [hηr] at h
      refine le_trans (measure_mono_ae ?_) (h.trans (add_le_add le_rfl (measure_mono_ae ?_)))
      · filter_upwards [hM0 n] with ω hω hmem
        simp only [hXM] at hmem ⊢
        rwa [hω, sub_zero]
      · filter_upwards [hAM n t] with ω hω hmem
        simp only [hQ, predictableQuadVar_zero, Pi.zero_apply, sub_zero] at hmem
        simp only [Real.norm_eq_abs, hω]
        exact lt_of_lt_of_le (by rw [hη]; linarith [le_max_left R 0]) (hmem.trans (le_abs_self _))
    calc limsup (fun n => μ n {ω | r < |X n ω t|}) atTop
        ≤ limsup (fun n => ENNReal.ofReal (ε / 2) + μ n {ω | R < ‖A n ω t‖}) atTop :=
          limsup_mono_ennreal hbound
      _ = ENNReal.ofReal (ε / 2) + limsup (fun n => μ n {ω | R < ‖A n ω t‖}) atTop :=
          limsup_const_add atTop _ _ (by isBoundedDefault) (by isBoundedDefault)
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add le_rfl hR
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · -- Aldous's condition
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with hεt | hεt
    · exact Eventually.of_forall fun _ => hεt ▸ le_top
    have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    set e := ε.toReal with he_def
    set η : ℝ := r ^ 2 * e / 2 with hη
    have hη0 : 0 < η := by positivity
    have hηr : η / r ^ 2 = e / 2 := by rw [hη]; field_simp
    set T : ℝ≥0 := Real.toNNReal (c + δ 0) with hT
    have hev := ENNReal.tendsto_nhds_zero.1 (hAc T (η / 2) (by positivity) δ hδ)
      (ENNReal.ofReal (e / 2)) (ENNReal.ofReal_pos.2 (by positivity))
    filter_upwards [hev] with n hn
    have hτ0 : ∀ ω, 0 ≤ τ n ω := fun ω => ((hτ n).1 ω).1
    have hτc : ∀ ω, τ n ω ≤ c := fun ω => ((hτ n).1 ω).2
    have hδn : δ n ≤ δ 0 := hδa (Nat.zero_le n)
    set κ : Ω n → ℕ := fun ω => N n (Real.toNNReal (τ n ω + 0)) with hκ
    set κ' : Ω n → ℕ := fun ω => N n (Real.toNNReal (τ n ω + δ n)) with hκ'
    have hκst := isStoppingTime_comp_add_of_isFinitelyDiscreteStoppingTime
      ((hM n).stronglyAdapted) (hN n) (hXM n) (hXmeas n) (hτ n) le_rfl
    have hκ'st := isStoppingTime_comp_add_of_isFinitelyDiscreteStoppingTime
      ((hM n).stronglyAdapted) (hN n) (hXM n) (hXmeas n) (hτ n) (hδ0 n).le
    have hle : ∀ ω, κ ω ≤ κ' ω := fun ω =>
      hN n (Real.toNNReal_le_toNNReal (by linarith [hδ0 n]))
    have hK : ∀ ω, κ' ω ≤ N n (Real.toNNReal (c + δ n)) := fun ω =>
      hN n (Real.toNNReal_le_toNNReal (by linarith [hτc ω]))
    have h := hkey n κ κ' hκst hκ'st hle _ hK r η hr hη0.le
    rw [hηr] at h
    -- the versions `Aₙ` agree with `⟨Mₙ⟩ ∘ Nₙ` at the finitely many relevant times
    have hcount : (range (τ n)).Countable := (hτ n).2.1.countable
    have hgood : ∀ᵐ ω ∂μ n, ∀ v ∈ range (τ n),
        A n ω (Real.toNNReal (v + 0)) = Q n (N n (Real.toNNReal (v + 0))) ω ∧
        A n ω (Real.toNNReal (v + δ n)) = Q n (N n (Real.toNNReal (v + δ n))) ω :=
      (ae_ball_iff hcount).2 fun v _ => (hAM n _).and (hAM n _)
    calc μ n {ω | r < dist (X n ω (Real.toNNReal (τ n ω + δ n)))
            (X n ω (Real.toNNReal (τ n ω)))}
        ≤ μ n {ω | r < |M n (κ' ω) ω - M n (κ ω) ω|} := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq, Real.dist_eq, hXM, hκ, hκ', add_zero] at hω ⊢
          exact hω
      _ ≤ ENNReal.ofReal (e / 2) + μ n {ω | η ≤ Q n (κ' ω) ω - Q n (κ ω) ω} := h
      _ ≤ ENNReal.ofReal (e / 2) + μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧
            |(s : ℝ) - t| ≤ δ n ∧ η / 2 < |A n ω s - A n ω t|} := by
          refine add_le_add le_rfl (measure_mono_ae ?_)
          filter_upwards [hgood] with ω hω hmem
          obtain ⟨h1, -⟩ := hω (τ n ω) ⟨ω, rfl⟩
          obtain ⟨-, h2⟩ := hω (τ n ω) ⟨ω, rfl⟩
          refine ⟨Real.toNNReal (τ n ω + δ n), Real.toNNReal (τ n ω + 0), ?_, ?_, ?_, ?_⟩
          · exact Real.toNNReal_le_toNNReal (by linarith [hτc ω])
          · exact Real.toNNReal_le_toNNReal (by linarith [hτc ω, hδ0 0])
          · rw [Real.coe_toNNReal _ (by linarith [hτ0 ω, hδ0 n]),
              Real.coe_toNNReal _ (by linarith [hτ0 ω]), add_zero, add_sub_cancel_left,
              abs_of_pos (hδ0 n)]
          · rw [h1, h2]
            exact lt_of_lt_of_le (half_lt_self hη0) (hmem.trans (le_abs_self _))
      _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := add_le_add le_rfl hn
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            ENNReal.ofReal_toReal hεt]

/-- **Theorem 1.14.27** (p. 104) for step martingales, with `⟨Xₙ⟩` given as maps `Aₙ` into
`D[0, ∞)` that are asymptotically tight, as in the book; the continuity of the limit points
enters in its modulus form `hAc` (see `asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar`
and the module docstring). -/
theorem asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar'
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (hM2 : ∀ n k, MemLp (M n k) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) (hN : ∀ n, Monotone (N n))
    (hXM : ∀ n ω t, X n ω t = M n (N n t) ω) {A : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hAM : ∀ n t, ∀ᵐ ω ∂μ n, A n ω t = predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω)
    (hA : AsymptoticallyTight μ A atTop)
    (hAc : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
        ε < |A n ω s - A n ω t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar (A := fun n ω t => A n ω t) hM hM2
    hM0 hN hXM hAM (fun t => hA.apply_skorokhodHalfLine t) hAc

end Theorem

/-! ### Example 1.14.28 -/

section Example

/-- **Pointwise convergence of monotone functions to a continuous limit is uniform on compacta**
(the deterministic step of Example 1.14.28, p. 104): if `C` is uniformly continuous to within `e`
at scale `h` on `[0, T + 2]`, `g` is nondecreasing and `|g − C| ≤ e` on the grid
`{ih : 0 ≤ i ≤ ⌈T / h⌉ + 1}`, then `|g − C| ≤ 2e` on `[0, T]`. -/
theorem abs_sub_le_of_monotone_of_grid {g C : ℝ≥0 → ℝ} (hg : Monotone g) {T : ℝ≥0} {h e : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : ∀ s t : ℝ≥0, s ≤ T + 2 → t ≤ T + 2 → |(s : ℝ) - t| ≤ h → |C s - C t| ≤ e)
    (hgrid : ∀ i ∈ Finset.range (⌈(T : ℝ) / h⌉₊ + 2),
      |g (Real.toNNReal (i * h)) - C (Real.toNNReal (i * h))| ≤ e)
    {s : ℝ≥0} (hs : s ≤ T) : |g s - C s| ≤ 2 * e := by
  set i : ℕ := ⌊(s : ℝ) / h⌋₊ with hi
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hih : (i : ℝ) * h ≤ s := by
    have := Nat.floor_le (div_nonneg hs0 hh.le)
    rw [← hi] at this
    calc (i : ℝ) * h ≤ (s : ℝ) / h * h := by gcongr
      _ = s := by field_simp
  have hsi : (s : ℝ) < (i + 1) * h := by
    have := Nat.lt_floor_add_one ((s : ℝ) / h)
    rw [← hi] at this
    calc (s : ℝ) = (s : ℝ) / h * h := by field_simp
      _ < (i + 1) * h := by gcongr
  have hiT : i ≤ ⌈(T : ℝ) / h⌉₊ :=
    (Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hs) hh.le)).trans
      (Nat.floor_le_ceil _)
  have hceil : (⌈(T : ℝ) / h⌉₊ : ℝ) < (T : ℝ) / h + 1 :=
    Nat.ceil_lt_add_one (div_nonneg T.2 hh.le)
  have hgridle : ∀ j : ℕ, j ≤ ⌈(T : ℝ) / h⌉₊ + 1 → Real.toNNReal (j * h) ≤ T + 2 := by
    intro j hj
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    have hj' : (j : ℝ) ≤ ⌈(T : ℝ) / h⌉₊ + 1 := by exact_mod_cast hj
    have : (j : ℝ) * h ≤ ((T : ℝ) / h + 2) * h := by gcongr; linarith
    rw [add_mul, div_mul_cancel₀ _ hh.ne'] at this
    push_cast
    nlinarith
  set a := Real.toNNReal (i * h)
  set b := Real.toNNReal ((i + 1 : ℕ) * h)
  have ha : (a : ℝ) = i * h := Real.coe_toNNReal _ (by positivity)
  have hb : (b : ℝ) = (i + 1) * h := by
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  have has : a ≤ s := by rw [← NNReal.coe_le_coe, ha]; exact hih
  have hsb : s ≤ b := by rw [← NNReal.coe_le_coe, hb]; exact hsi.le
  have hsT2 : s ≤ T + 2 := hs.trans le_self_add
  have haT2 : a ≤ T + 2 := hgridle i (by omega)
  have hbT2 : b ≤ T + 2 := hgridle (i + 1) (by omega)
  have hCa := hC s a hsT2 haT2 (by rw [ha, abs_of_nonneg (by linarith)]; linarith)
  have hCb := hC b s hbT2 hsT2 (by rw [hb, abs_of_nonneg (by linarith)]; linarith)
  have hga := hgrid i (Finset.mem_range.2 (by omega))
  have hgb := hgrid (i + 1) (Finset.mem_range.2 (by omega))
  rw [abs_le] at hCa hCb hga hgb ⊢
  have h1 := hg has
  have h2 := hg hsb
  constructor <;> linarith

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
  {N : ℕ → ℝ≥0 → ℕ} {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}

/-- **Example 1.14.28** (p. 104), first assertion, for step martingales: if `Mₙ` are
square-integrable martingales with `Mₙ(0) = 0`, `Xₙ(t) = Mₙ(Nₙ(t))` with nondecreasing clocks
`Nₙ`, and `⟨Xₙ⟩(t) → C(t)` in probability for every `t ≥ 0` and a continuous deterministic
function `C`, then `Xₙ` is asymptotically tight in `D[0, ∞)`.

As in the book, the pointwise convergence of the nondecreasing processes `⟨Xₙ⟩` to the continuous
`C` is upgraded to uniform convergence on compacta (`abs_sub_le_of_monotone_of_grid`), which
gives the hypotheses of `asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar`. `⟨Xₙ⟩`
may be given as any process `Aₙ` with `Aₙ(t) = ⟨Mₙ⟩(Nₙ(t))` almost surely for each `t`; no
monotonicity of `Aₙ` is assumed (the version `⟨Mₙ⟩ ∘ Nₙ` is used in the proof). -/
theorem asymptoticallyTight_skorokhodHalfLine_of_tendsto_predictableQuadVar
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (hM2 : ∀ n k, MemLp (M n k) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) (hN : ∀ n, Monotone (N n))
    (hXM : ∀ n ω t, X n ω t = M n (N n t) ω) {A : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hAM : ∀ n t, ∀ᵐ ω ∂μ n, A n ω t = predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω)
    {C : ℝ≥0 → ℝ} (hC : Continuous C)
    (hconv : ∀ t (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ n {ω | ε < |A n ω t - C t|}) atTop (𝓝 0)) :
    AsymptoticallyTight μ X atTop := by
  set B : ∀ n, Ω n → ℝ≥0 → ℝ :=
    fun n ω t => predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω with hB
  have hconvB : ∀ t (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ n {ω | ε < |B n ω t - C t|}) atTop (𝓝 0) := by
    intro t ε hε
    refine (hconv t ε hε).congr fun n => measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hAM n t] with ω hω
    simp only [hω, hB]
  have hmonoB : ∀ n, ∀ᵐ ω ∂μ n, Monotone (B n ω) := fun n => by
    filter_upwards [monotone_predictableQuadVar (hM n) (hM2 n)] with ω hω
    exact hω.comp (hN n)
  refine asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar hM hM2 hM0 hN hXM (A := B)
    (fun n t => ae_of_all _ fun ω => rfl) (fun t => ?_) ?_
  · refine asymptoticallyTight_of_forall_limsup_lt_abs_le fun ε hε => ⟨|C t| + 1, ?_⟩
    calc limsup (fun n => μ n {ω | |C t| + 1 < |B n ω t|}) atTop
        ≤ limsup (fun n => μ n {ω | 1 < |B n ω t - C t|}) atTop :=
          limsup_mono_ennreal fun n => measure_mono fun ω hω => by
            simp only [mem_ofPred_eq] at hω ⊢
            have := abs_sub_abs_le_abs_sub (B n ω t) (C t)
            linarith
      _ = 0 := (hconvB t 1 one_pos).limsup_eq
      _ ≤ _ := zero_le
  · intro T ε hε δ hδ
    set e : ℝ := ε / 5 with he
    have he0 : 0 < e := by positivity
    have hUC := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 2)).uniformContinuousOn_of_continuous
      hC.continuousOn
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1 hUC e he0
    set h : ℝ := min (d / 2) 1 with hh
    have hh0 : 0 < h := lt_min (half_pos hd) one_pos
    have hh1 : h ≤ 1 := min_le_right _ _
    have hhd : h < d := (min_le_left _ _).trans_lt (half_lt_self hd)
    have hCunif : ∀ s t : ℝ≥0, s ≤ T + 2 → t ≤ T + 2 → |(s : ℝ) - t| ≤ h →
        |C s - C t| ≤ e := fun s t hs ht hst => by
      have := hd' s ⟨zero_le, hs⟩ t ⟨zero_le, ht⟩
        (by rw [NNReal.dist_eq]; exact hst.trans_lt hhd)
      rw [Real.dist_eq] at this
      exact this.le
    set I := Finset.range (⌈(T : ℝ) / h⌉₊ + 2) with hI
    have hsum : Tendsto (fun n => ∑ i ∈ I,
        μ n {ω | e < |B n ω (Real.toNNReal (i * h)) - C (Real.toNNReal (i * h))|})
        atTop (𝓝 0) := by
      have := tendsto_finsetSum I fun i _ => hconvB (Real.toNNReal (i * h)) e he0
      simpa only [Finset.sum_const_zero] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hδ.eventually (gt_mem_nhds hh0)] with n hn
    refine (measure_mono_ae ?_).trans (measure_biUnion_finset_le I _)
    filter_upwards [hmonoB n] with ω hω hmem
    obtain ⟨s, t, hs, ht, hst, hlt⟩ := hmem
    by_contra hcon
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and, not_lt] at hcon
    have h1 := abs_sub_le_of_monotone_of_grid hω hh0 hh1 hCunif hcon hs
    have h2 := abs_sub_le_of_monotone_of_grid hω hh0 hh1 hCunif hcon ht
    have h3 := hCunif s t (hs.trans le_self_add) (ht.trans le_self_add) (hst.trans hn.le)
    have : |B n ω s - B n ω t| ≤ ε := by
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith
    linarith

end Example

/-! ### Non-vacuity and a counterexample: a fair sign revealed at a deterministic time -/

section Examples

/-- The fair coin on `Bool`. -/
private noncomputable def coinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩

private theorem integral_coinMeasure (g : Bool → ℝ) :
    ∫ ω, g ω ∂coinMeasure = (g true + g false) / 2 := by
  rw [coinMeasure, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The filtration `ℱ₀ = {∅, Bool}`, `ℱₖ = 2^Bool` for `k ≥ 1`: the coin is revealed at
step `1`. -/
private noncomputable def revealFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact bot_le
    · have hj : j ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte, le_refl]
  le' i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact bot_le
    · simp only [hi, ↓reduceIte, le_refl]

private theorem revealFiltration_zero : revealFiltration 0 = ⊥ := rfl

private theorem revealFiltration_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    revealFiltration k = (inferInstance : MeasurableSpace Bool) := by
  change (if k = 0 then (⊥ : MeasurableSpace Bool) else inferInstance) = _
  simp [hk]

/-- The fair sign `ξ = ±1`. -/
private def coinSign (ω : Bool) : ℝ := if ω then 1 else -1

private theorem coinSign_sq (ω : Bool) : coinSign ω ^ 2 = 1 := by
  cases ω <;> simp [coinSign]

private theorem abs_coinSign (ω : Bool) : |coinSign ω| = 1 := by
  cases ω <;> simp [coinSign]

/-- The martingale `Mₙ(k) = aₙ ξ 1{k ≥ 1}`. -/
private noncomputable def signMart (a : ℕ → ℝ) (n k : ℕ) (ω : Bool) : ℝ :=
  if k = 0 then 0 else coinSign ω * a n

private theorem signMart_martingale (a : ℕ → ℝ) (n : ℕ) :
    Martingale (signMart a n) revealFiltration coinMeasure := by
  refine ⟨fun k => ?_, fun {i j} hij => ?_⟩
  · by_cases hk : k = 0
    · have : signMart a n k = fun _ => 0 := funext fun ω => by simp [signMart, hk]
      rw [this]
      exact stronglyMeasurable_const
    · rw [revealFiltration_of_ne_zero hk]
      exact (measurable_of_countable _).stronglyMeasurable
  · by_cases hi : i = 0
    · subst hi
      rw [revealFiltration_zero, condExp_bot, integral_coinMeasure]
      refine Eventually.of_forall fun ω => ?_
      by_cases hj : j = 0
      · simp [signMart, hj]
      · simp only [signMart, hj, ↓reduceIte, coinSign, Bool.false_eq_true]
        ring
    · have hj : j ≠ 0 := by omega
      rw [revealFiltration_of_ne_zero hi, condExp_of_stronglyMeasurable le_rfl
        (measurable_of_countable _).stronglyMeasurable Integrable.of_finite]
      refine Eventually.of_forall fun ω => ?_
      simp [signMart, hi, hj]

private theorem signMart_memLp (a : ℕ → ℝ) (n k : ℕ) : MemLp (signMart a n k) 2 coinMeasure :=
  MemLp.of_discrete

private theorem signMart_quadVar_one (a : ℕ → ℝ) (n : ℕ) :
    predictableQuadVar (signMart a n) revealFiltration coinMeasure 1 = fun _ => a n ^ 2 := by
  have hsq : ∀ ω, signMart a n 1 ω ^ 2 = a n ^ 2 := fun ω => by
    simp only [signMart, Nat.one_ne_zero, ↓reduceIte]
    rw [mul_pow, coinSign_sq, one_mul]
  have h0 : ∀ ω, signMart a n 0 ω = 0 := fun ω => by simp [signMart]
  simp only [predictableQuadVar, predictablePart, Finset.range_one, Finset.sum_singleton]
  rw [revealFiltration_zero, condExp_bot]
  funext ω
  rw [integral_coinMeasure]
  simp only [Pi.sub_apply, zero_add, hsq, h0]
  ring

/-- The clock `1{bₙ ≤ t}`. -/
private noncomputable def jumpClock (b : ℕ → ℝ≥0) (n : ℕ) (t : ℝ≥0) : ℕ :=
  if b n ≤ t then 1 else 0

private theorem jumpClock_mono (b : ℕ → ℝ≥0) (n : ℕ) : Monotone (jumpClock b n) :=
  fun s t hst => by
    simp only [jumpClock]
    split_ifs with h1 h2 <;> first | exact le_rfl | omega | exact absurd (h1.trans hst) h2

/-- The step martingale `Xₙ = aₙ ξ 1{bₙ ≤ ·}` in `D[0, ∞)`. -/
private noncomputable def signJump (a : ℕ → ℝ) (b : ℕ → ℝ≥0) (n : ℕ) (ω : Bool) :
    SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk ((Ici (b n)).indicator fun _ => coinSign ω * a n)
    (isCadlag_indicator_Ici (b n) _)

private theorem signJump_apply (a : ℕ → ℝ) (b : ℕ → ℝ≥0) (n : ℕ) (ω : Bool) (t : ℝ≥0) :
    signJump a b n ω t = signMart a n (jumpClock b n t) ω := by
  simp only [signJump, SkorokhodHalfLine.coe_mk, indicator, mem_Ici, signMart, jumpClock]
  split_ifs <;> simp_all

/-- The predictable quadratic variation of `signJump`: `⟨Xₙ⟩(t) = aₙ² 1{bₙ ≤ t}`. -/
private theorem signMart_quadVar_clock (a : ℕ → ℝ) (b : ℕ → ℝ≥0) (n : ℕ) (ω : Bool)
    (t : ℝ≥0) :
    predictableQuadVar (signMart a n) revealFiltration coinMeasure (jumpClock b n t) ω =
      if b n ≤ t then a n ^ 2 else 0 := by
  simp only [jumpClock]
  split_ifs
  · rw [signMart_quadVar_one]
  · simp

private theorem abs_signMart_quadVar_sub_le (a : ℕ → ℝ) (b : ℕ → ℝ≥0) (n : ℕ) (ω : Bool)
    (s t : ℝ≥0) :
    |predictableQuadVar (signMart a n) revealFiltration coinMeasure (jumpClock b n s) ω -
      predictableQuadVar (signMart a n) revealFiltration coinMeasure (jumpClock b n t) ω| ≤
      a n ^ 2 := by
  have h0 : 0 ≤ a n ^ 2 := sq_nonneg _
  rw [signMart_quadVar_clock, signMart_quadVar_clock]
  split_ifs
  · rw [sub_self, abs_zero]; exact h0
  · rw [sub_zero, abs_of_nonneg h0]
  · rw [zero_sub, abs_neg, abs_of_nonneg h0]
  · rw [sub_self, abs_zero]; exact h0

/-- The scale `aₙ = (n + 1)^{-1/2}`, with `aₙ² = 1/(n + 1)`. -/
private noncomputable def invSqrtScale (n : ℕ) : ℝ := 1 / Real.sqrt (n + 1)

private theorem invSqrtScale_sq (n : ℕ) : invSqrtScale n ^ 2 = 1 / (n + 1) := by
  rw [invSqrtScale, div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- `1/(n + 1) < ε` eventually. -/
private theorem eventually_one_div_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)

/-- **Non-vacuity of Theorem 1.14.27**
(`asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar`): the step martingales
`Xₙ = (n + 1)^{-1/2} ξ 1{1 ≤ ·}`, with a fair sign `ξ` and `⟨Xₙ⟩ = (n + 1)⁻¹ 1{1 ≤ ·}`, satisfy
its hypotheses. -/
example : AsymptoticallyTight (fun _ : ℕ => coinMeasure)
    (signJump invSqrtScale fun _ => 1) atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar
    (ℱ := fun _ => revealFiltration) (M := signMart invSqrtScale) (N := jumpClock fun _ => 1)
    (signMart_martingale _) (signMart_memLp _)
    (fun n => Eventually.of_forall fun ω => by simp [signMart]) (jumpClock_mono _)
    (signJump_apply _ _) (A := fun n ω t => predictableQuadVar (signMart invSqrtScale n)
      revealFiltration coinMeasure (jumpClock (fun _ => 1) n t) ω)
    (fun n t => Eventually.of_forall fun ω => rfl)
    (fun t => asymptoticallyTight_of_forall_mem (K := Icc 0 1) isCompact_Icc fun n ω => ?_)
    fun T ε hε δ _ => ?_
  · rw [signMart_quadVar_clock, invSqrtScale_sq]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    split_ifs
    · exact ⟨by positivity, h1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_one_div_lt hε] with n hn
    refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
    obtain ⟨s, t, -, -, -, hlt⟩ := hω
    have h1 := abs_signMart_quadVar_sub_le invSqrtScale (fun _ => 1) n ω s t
    rw [invSqrtScale_sq] at h1
    exact absurd (hlt.trans_le (h1.trans hn.le)) (lt_irrefl _)

/-- **Non-vacuity of Example 1.14.28**
(`asymptoticallyTight_skorokhodHalfLine_of_tendsto_predictableQuadVar`): for the step
martingales `Xₙ = (n + 1)^{-1/2} ξ 1{1 ≤ ·}`, `⟨Xₙ⟩(t) → 0` for every `t ≥ 0`, with the
continuous limit `C = 0`. -/
example : AsymptoticallyTight (fun _ : ℕ => coinMeasure)
    (signJump invSqrtScale fun _ => 1) atTop := by
  refine asymptoticallyTight_skorokhodHalfLine_of_tendsto_predictableQuadVar
    (ℱ := fun _ => revealFiltration) (M := signMart invSqrtScale) (N := jumpClock fun _ => 1)
    (signMart_martingale _) (signMart_memLp _)
    (fun n => Eventually.of_forall fun ω => by simp [signMart]) (jumpClock_mono _)
    (signJump_apply _ _) (A := fun n ω t => predictableQuadVar (signMart invSqrtScale n)
      revealFiltration coinMeasure (jumpClock (fun _ => 1) n t) ω)
    (fun n t => Eventually.of_forall fun ω => rfl) (C := fun _ => 0) continuous_const
    fun t ε hε => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_one_div_lt hε] with n hn
  refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
  have hlt : ε < |predictableQuadVar (signMart invSqrtScale n) revealFiltration coinMeasure
      (jumpClock (fun _ => 1) n t) ω| := by
    simpa only [mem_ofPred_eq, sub_zero] using hω
  have h1 : |predictableQuadVar (signMart invSqrtScale n) revealFiltration coinMeasure
      (jumpClock (fun _ => 1) n t) ω| ≤ 1 / ((n : ℝ) + 1) := by
    rw [signMart_quadVar_clock, invSqrtScale_sq]
    have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    split_ifs
    · rw [abs_of_nonneg h0]
    · rw [abs_zero]; exact h0
  exact absurd (hlt.trans_le (h1.trans hn.le)) (lt_irrefl _)

/-- The block of `0` in a partition for `w'_{∞, T}` contains the jump of `±1{b ≤ ·}` when
`0 < b ≤ δ` and `b < T`. -/
private theorem one_le_halfLineModulus_signJump {b : ℕ → ℝ≥0} {n : ℕ} {ω : Bool} {T δ : ℝ}
    (hbδ : (b n : ℝ) ≤ δ) (hbT : (b n : ℝ) < T) (hb : 0 < b n) :
    1 ≤ halfLineModulus (signJump (fun _ => 1) b n ω) T δ := by
  refine le_iInf₂ fun P hP => ?_
  obtain ⟨h0, ⟨q, hq, hTq⟩, -, hsp⟩ := hP
  have hval : edist (signJump (fun _ => 1) b n ω (b n)) (signJump (fun _ => 1) b n ω 0) = 1 := by
    rw [signJump_apply, signJump_apply]
    simp only [signMart, jumpClock, le_refl, ↓reduceIte, not_le.2 hb, one_ne_zero, mul_one]
    rw [edist_dist, Real.dist_eq, sub_zero, abs_coinSign, ENNReal.ofReal_one]
  rw [← hval]
  refine edist_le_halfLineBlockOsc h0 zero_le (fun q' hq' h0q' => ?_) ⟨q, hq, ?_⟩
  · have := hsp 0 h0 q' hq' h0q'
    rw [NNReal.coe_zero, zero_add] at this
    exact NNReal.coe_lt_coe.1 (hbδ.trans_lt this)
  · exact NNReal.coe_lt_coe.1 (hbT.trans_le hTq)

/-- **Example 1.14.28 (p. 104) is false as printed.** The book assumes `⟨Xₙ⟩(t) → C(t)` in
probability only for `t > 0`. The step martingales `Xₙ = ξ 1{1/(n + 1) ≤ ·}`, with a fair sign
`ξ` revealed at time `1/(n + 1)`, have `Xₙ(0) = 0` and `⟨Xₙ⟩ = 1{1/(n + 1) ≤ ·}`, so
`⟨Xₙ⟩(t) → 1` for every `t > 0`, with the continuous deterministic limit `C = 1`; but `Xₙ` is
not asymptotically tight in `D[0, ∞)`: the infinite-time modulus `w'_{∞, 1}(Xₙ, δ)` is `1` as soon
as `1/(n + 1) ≤ δ`, against Theorem 1.14.17. The book's step "pointwise convergence to the
continuous `C` implies uniform convergence on compacta" fails at `0`, where `⟨Xₙ⟩(0) = 0` while
`C(0) = 1`. The convergence must also hold at `t = 0` (given `Xₙ(0) = 0`, equivalently
`C(0) = 0`), as in `asymptoticallyTight_skorokhodHalfLine_of_tendsto_predictableQuadVar`. Here
`Nₙ(0) = 0` and `Nₙ` jumps once, from `0` to `1`, so `⟨Mₙ⟩ ∘ Nₙ` is the continuous-time
predictable quadratic variation `⟨Xₙ⟩` (the jump time `1/(n + 1)` is deterministic). -/
theorem exists_not_asymptoticallyTight_of_tendsto_predictableQuadVar_pos :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (M : ℕ → ℕ → Bool → ℝ)
      (N : ℕ → ℝ≥0 → ℕ) (X : ℕ → Bool → SkorokhodHalfLine ℝ),
      (∀ n, Martingale (M n) ℱ μ) ∧ (∀ n k, MemLp (M n k) 2 μ) ∧ (∀ n ω, M n 0 ω = 0) ∧
      (∀ n, Monotone (N n)) ∧ (∀ n, N n 0 = 0) ∧ (∀ n ω, X n ω 0 = 0) ∧
      (∀ n ω t, X n ω t = M n (N n t) ω) ∧
      (∀ t : ℝ≥0, 0 < t → ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        μ {ω | ε < |predictableQuadVar (M n) ℱ μ (N n t) ω - 1|}) atTop (𝓝 0)) ∧
      ¬ AsymptoticallyTight (fun _ : ℕ => μ) X atTop := by
  set b : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1) with hb
  have hbcoe : ∀ n, (b n : ℝ) = 1 / ((n : ℝ) + 1) := fun n => by
    rw [hb]
    push_cast
    rfl
  refine ⟨coinMeasure, inferInstance, revealFiltration, signMart fun _ => 1, jumpClock b,
    signJump (fun _ => 1) b, signMart_martingale _, signMart_memLp _,
    fun n ω => by simp [signMart], jumpClock_mono b, fun n => ?_, fun n ω => ?_,
    signJump_apply _ b, ?_, fun h => ?_⟩
  · have hpos : 0 < b n := by rw [hb]; positivity
    simp [jumpClock, not_le.2 hpos]
  · have hpos : 0 < b n := by rw [hb]; positivity
    rw [signJump_apply]
    simp [jumpClock, signMart, not_le.2 hpos]
  · intro t ht ε hε
    refine tendsto_const_nhds.congr' ?_
    have ht' : (0 : ℝ) < t := ht
    filter_upwards [eventually_one_div_lt ht'] with n hn
    refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
    have hbt : b n ≤ t := by
      rw [← NNReal.coe_le_coe, hbcoe]
      exact hn.le
    simp only [mem_ofPred_eq, signMart_quadVar_clock, hbt, ↓reduceIte, one_pow, sub_self,
      abs_zero] at hω
    exact absurd hω (not_lt.2 hε.le)
  · obtain ⟨δ, hδ, hlt⟩ := h.limsup_halfLineModulus_lt zero_le_one one_half_pos one_half_pos
    have hev : ∀ᶠ n : ℕ in atTop, coinMeasure {ω | ENNReal.ofReal (1 / 2) <
        halfLineModulus (signJump (fun _ => 1) b n ω) 1 δ} = 1 := by
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds hδ), eventually_ge_atTop 1] with n hn hn1
      have hpos : 0 < b n := by rw [hb]; positivity
      have h1 : 1 / ((n : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      have hall : ∀ ω, ENNReal.ofReal (1 / 2) <
          halfLineModulus (signJump (fun _ => 1) b n ω) 1 δ := fun ω =>
        lt_of_lt_of_le (by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num))
          (one_le_halfLineModulus_signJump (by rw [hbcoe]; exact hn) (by rw [hbcoe]; exact h1)
            hpos)
      rw [show {ω : Bool | ENNReal.ofReal (1 / 2) <
          halfLineModulus (signJump (fun _ => 1) b n ω) 1 δ} = univ from
        eq_univ_of_forall hall, measure_univ]
    rw [limsup_congr hev, limsup_const] at hlt
    have : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
    exact absurd hlt (not_lt.2 this.le)

end Examples

end EmpiricalProcess
