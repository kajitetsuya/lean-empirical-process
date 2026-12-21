/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMartingale
import EmpiricalProcess.Weak.SkorokhodHalfLineTimeChange
import EmpiricalProcess.Weak.SkorokhodHalfLineTight
import EmpiricalProcess.Weak.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

/-!
# Example 1.14.28, second assertion: a Gaussian limit for martingales

van der Vaart and Wellner (2023), §1.14.2.4, p. 104: **Example 1.14.28**, second assertion: if
`Xₙ` are martingales with `Xₙ(0) = 0`, `⟨Xₙ⟩(t) → C(t)` in probability for a continuous
deterministic `C`, and the jumps of `Xₙ` tend to zero in probability, then `Xₙ ⇝ X`, a continuous
Gaussian martingale with independent increments and `var X(t) = C(t)`. The book refers to Jacod
and Shiryaev (1987), Section VIII.3b, for a proof.

## Main declarations

* `gaussianFidi C t`: the centered Gaussian law on `ℝᵏ` with covariance matrix
  `(C(tᵢ ∧ tⱼ))ᵢⱼ`, the finite-dimensional law at `t₁, …, t_k` of a continuous Gaussian
  martingale with variance function `C`.
* `StepMartingaleFidiCLT`: the martingale central limit theorem for the finite-dimensional
  marginals of step martingales under the conditional Lindeberg condition (Hall and Heyde (1980),
  Corollary 3.1 and the Remarks after it; Jacod and Shiryaev (1987), Theorem VIII.3.33), as an
  explicit hypothesis.
* `SkorokhodHalfLine.dist_leftLim_le_of_tendsto`: jumps bounded by `ε` on `[0, T]` along a
  convergent sequence in `D[0, ∞)` remain bounded by `ε` on `[0, T)` in the limit.
* `ae_continuous_of_weakConv_of_tendsto_jump`: a weak limit of processes whose jumps on compacta
  tend to zero in probability is concentrated on continuous paths.
* `exists_weakConv_gaussian_of_tendsto_predictableQuadVar`: **Example 1.14.28, second
  assertion**, corrected, for step martingales: tightness from Theorem 1.14.27 (in the form of
  `asymptoticallyTight_skorokhodHalfLine_of_tendsto_predictableQuadVar`), finite-dimensional
  convergence from the cited central limit theorem, continuity of the limit from the vanishing
  jumps.

## Conventions and deviations

* **Book error (second assertion of Example 1.14.28, p. 104).** The hypotheses "`⟨Xₙ⟩(t) → C(t)`
  and `sup_{s ≤ t} |ΔXₙ(s)| → 0` in probability" do not imply `Xₙ ⇝ X`: a rare jump of size
  `√(n + 1)` at an exponential time with rate `1/(n + 1)` carries the whole predictable quadratic
  variation, and the compensated process tends to zero
  (`exists_not_gaussian_of_tendsto_compensator_of_continuousOn` in
  `EmpiricalProcess.Weak.SkorokhodExponentialJump`). The cited theorem of Jacod and Shiryaev
  needs, for the predictable quadratic variation, the conditional Lindeberg condition (their
  3.23, Theorem VIII.3.22 and Corollary VIII.3.24, p. 435; Theorem VIII.3.12, pp. 432–433,
  cited by the book, is stated for the quadratic variation `[Xₙ]` or the truncated
  characteristic under their condition 3.13). The theorem here assumes the conditional
  Lindeberg condition. As in the first assertion, convergence of `⟨Xₙ⟩(t)` is required at
  every `t ≥ 0`, not only `t > 0`.
* **Step martingales.** As in `EmpiricalProcess.Weak.SkorokhodMartingale`, `Xₙ(t) = Mₙ(Nₙ(t))`
  for discrete martingales `Mₙ` and nondecreasing clocks `Nₙ`, with the discrete predictable
  quadratic variation `⟨Mₙ⟩ ∘ Nₙ`.
* **The martingale central limit theorem** enters this file as the explicit hypothesis
  `StepMartingaleFidiCLT`. It is proved in `EmpiricalProcess.Weak.SkorokhodMartingaleFidiCLT`
  (`stepMartingaleFidiCLT`), where `exists_weakConv_gaussian_of_condLindeberg` is the theorem
  below without it. The book's contribution, the passage from finite-dimensional
  convergence to convergence in `D[0, ∞)`, is proved: tightness through the predictable quadratic
  variation (Theorem 1.14.27) and Theorem 1.14.15.
* **Non-vacuity**: the scaled simple random walk `(n + 1)^{-1/2} ∑_{j < ⌊(n + 1) t⌋} ξⱼ`
  satisfies all hypotheses other than `StepMartingaleFidiCLT` with `C(t) = t` (an `example` at
  the end of the file); with the central limit theorem its limit has the finite-dimensional laws
  of Brownian motion.
* **The jumps.** The book's condition `sup_{s ≤ t} |ΔXₙ(s)| → 0` in probability is kept, in the
  form `P(∃ s ≤ T, |Xₙ(s) − Xₙ(s−)| > ε) → 0`; it gives the continuity of the limit. It is kept
  as a separate hypothesis; whether it can be derived from the conditional Lindeberg condition
  (for instance when the clocks `Nₙ` increase by unit jumps) is not proved here.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The Gaussian finite-dimensional laws -/

section Gaussian

/-- **The finite-dimensional law of a continuous Gaussian martingale** with variance function
`C` at the times `t₁, …, t_k`: the centered Gaussian law on `ℝᵏ` with covariance matrix
`(C(tᵢ ∧ tⱼ))ᵢⱼ`. This matrix is positive semidefinite when `C` is nonnegative and
nondecreasing (the increments `X(tᵢ) − X(tᵢ₋₁)` are independent with variances
`C(tᵢ) − C(tᵢ₋₁)`). -/
noncomputable def gaussianFidi (C : ℝ≥0 → ℝ) {k : ℕ} (t : Fin k → ℝ≥0) : Measure (Fin k → ℝ) :=
  (multivariateGaussian 0 (Matrix.of fun i j => C (min (t i) (t j)))).map WithLp.ofLp

instance (C : ℝ≥0 → ℝ) {k : ℕ} (t : Fin k → ℝ≥0) : IsProbabilityMeasure (gaussianFidi C t) := by
  unfold gaussianFidi; infer_instance

end Gaussian

/-! ### The martingale central limit theorem as a hypothesis -/

/-- **The martingale central limit theorem for step martingales** (finite-dimensional form):
for every sequence of square-integrable martingales `Mₙ` for discrete filtrations `ℱₙ` with
`Mₙ(0) = 0`, nondecreasing clocks `Nₙ : [0, ∞) → ℕ` and a continuous `C`, if
`⟨Mₙ⟩(Nₙ(t)) → C(t)` in probability for every `t ≥ 0` and the conditional Lindeberg condition
`∑_{j < Nₙ(t)} E[(ΔMₙ(j+1))² 1{|ΔMₙ(j+1)| > ε} | ℱₙ,ⱼ] → 0` in probability holds for every `t`
and `ε > 0`, then `(Mₙ(Nₙ(t₁)), …, Mₙ(Nₙ(t_k))) ⇝ N(0, (C(tᵢ ∧ tⱼ))ᵢⱼ)` for all times.

This is true, and it is proved as `stepMartingaleFidiCLT` in
`EmpiricalProcess.Weak.SkorokhodMartingaleFidiCLT` (the continuity of `C` is not needed there).
For one time it is Hall and Heyde (1980), Corollary 3.1 (pp. 58–59), with the
remark following it that the nesting condition (3.21) can be dropped when the limit `η² = C(t)`
of the conditional variances is constant (their array, of length `kₙ ↑ ∞`, is obtained by padding
with zero differences). For several times it follows by the Cramér–Wold device: a linear
combination `∑ⱼ aⱼ Mₙ(Nₙ(tⱼ))` is the terminal value at `Nₙ(max tⱼ)` of the martingale transform
of `Mₙ` by the deterministic coefficients `cₙ,ᵢ = ∑_{j : i < Nₙ(tⱼ)} aⱼ`, whose conditional
variance is `∑_{i,j} aᵢ aⱼ ⟨Mₙ⟩(Nₙ(tᵢ ∧ tⱼ)) → ∑_{i,j} aᵢ aⱼ C(tᵢ ∧ tⱼ)` (using
`cₙ,ᵢ² = ∑_{j,l} aⱼ aₗ 1{i < Nₙ(tⱼ ∧ tₗ)}` and the monotonicity of `Nₙ`), and which satisfies the
conditional Lindeberg condition with `ε / ∑ |aⱼ|`. When `Nₙ(0) = 0` and `Nₙ` is
right-continuous it is also contained in Jacod and Shiryaev (1987), Theorem VIII.3.33 (p. 437),
which gives convergence in `D[0, ∞)` to a continuous Gaussian martingale with characteristics
`(0, C, 0)`. -/
def StepMartingaleFidiCLT.{u} : Prop :=
  ∀ (Ω : ℕ → Type u) (m : ∀ n, MeasurableSpace (Ω n)) (μ : ∀ n, Measure (Ω n)),
    (∀ n, IsProbabilityMeasure (μ n)) → ∀ (ℱ : ∀ n, Filtration ℕ (m n))
    (M : ∀ n, ℕ → Ω n → ℝ) (N : ℕ → ℝ≥0 → ℕ) (C : ℝ≥0 → ℝ),
    (∀ n, Martingale (M n) (ℱ n) (μ n)) → (∀ n k, MemLp (M n k) 2 (μ n)) →
    (∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) → (∀ n, Monotone (N n)) → Continuous C →
    (∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n =>
      μ n {ω | ε < |predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω - C t|}) atTop (𝓝 0)) →
    (∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |M n (j + 1) ω' - M n j ω'| then
        (M n (j + 1) ω' - M n j ω') ^ 2 else 0 | ℱ n j] ω}) atTop (𝓝 0)) →
    ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      WeakConv μ (fun n ω j => M n (N n (t j)) ω) atTop (gaussianFidi C t)

/-! ### Jumps of limits in `D[0, ∞)` -/

section Jumps

variable {E : Type*} [MetricSpace E]

/-- **Jumps of limits in `D[0, ∞)`**: if `zₖ → w` in `D[0, ∞)` and every `zₖ` has jumps at most
`ε` on `[0, T]`, then `w` has jumps at most `ε` on `[0, T)`: `d(w(s), w(s−)) ≤ ε` for `s < T`.
Through the time changes `λₖ → id` of Lemma 1.14.12 (iii), the jump of `w` at `s` is the limit of
the jumps of `zₖ` at `λₖ(s)`. -/
theorem SkorokhodHalfLine.dist_leftLim_le_of_tendsto {z : ℕ → SkorokhodHalfLine E}
    {w : SkorokhodHalfLine E} (hz : Tendsto z atTop (𝓝 w)) {T : ℝ≥0} {ε : ℝ}
    (hε : ∀ k, ∀ s ≤ T, dist (z k s) (leftLim (z k : ℝ≥0 → E) s) ≤ ε) {s : ℝ≥0}
    (hs : s < T) : dist (w s) (leftLim (w : ℝ≥0 → E) s) ≤ ε := by
  have hε0 : 0 ≤ ε := dist_nonneg.trans (hε 0 0 zero_le)
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs0
  · have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      have : Iio (0 : ℝ≥0) = ∅ :=
        Set.eq_empty_of_forall_notMem fun u (hu : u < 0) => absurd hu (not_lt.2 zero_le)
      rw [this, nhdsWithin_empty]
    rw [leftLim_eq_of_eq_bot _ hbot, dist_self]
    exact hε0
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  obtain ⟨φ, hφ, hzφ⟩ := tendsto_skorokhodHalfLine_iff_exists_timeChange.1 hz
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hev1 := Metric.tendstoUniformlyOn_iff.1 (hzφ T) (η / 2) (by positivity)
  have hev2 : ∀ᶠ k in atTop, φ k s ≤ T :=
    ((hφ.tendsto_at s).eventually (Iio_mem_nhds hs)).mono fun _ h => le_of_lt h
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hφc : Tendsto (φ k) (𝓝[<] s) (𝓝[<] (φ k s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((φ k).continuous.tendsto s).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u (hu : u < s) => (φ k).strictMono hu)
  have hlim1 : Tendsto (fun u => z k (φ k u)) (𝓝[<] s)
      (𝓝 (leftLim (z k : ℝ≥0 → E) (φ k s))) :=
    ((z k).isCadlag.tendsto_nhdsLT_leftLim (φ k s)).comp hφc
  have hlim2 : Tendsto (fun u => w u) (𝓝[<] s) (𝓝 (leftLim (w : ℝ≥0 → E) s)) :=
    w.isCadlag.tendsto_nhdsLT_leftLim s
  have hd : dist (leftLim (w : ℝ≥0 → E) s) (leftLim (z k : ℝ≥0 → E) (φ k s)) ≤ η / 2 := by
    refine le_of_tendsto (hlim2.dist hlim1) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < s)
    exact (hk1 u (show u ≤ T from (hu.trans hs).le)).le
  have hd2 : dist (w s) (z k (φ k s)) < η / 2 := hk1 s hs.le
  have hd3 := hε k (φ k s) hk2
  calc dist (w s) (leftLim (w : ℝ≥0 → E) s)
      ≤ dist (w s) (z k (φ k s)) + dist (z k (φ k s)) (leftLim (z k : ℝ≥0 → E) (φ k s)) +
          dist (leftLim (z k : ℝ≥0 → E) (φ k s)) (leftLim (w : ℝ≥0 → E) s) :=
        dist_triangle4 _ _ _ _
    _ ≤ η / 2 + ε + η / 2 := by
        rw [dist_comm (leftLim _ _)]
        exact add_le_add (add_le_add hd2.le hd3) hd
    _ = ε + η := by ring

/-- A path of `D[0, ∞)` without jumps is continuous. -/
theorem SkorokhodHalfLine.continuous_of_forall_leftLim_eq (z : SkorokhodHalfLine E)
    (hz : ∀ s, leftLim (z : ℝ≥0 → E) s = z s) : Continuous (z : ℝ≥0 → E) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, z.isCadlag.isRightContinuous s⟩
  have := z.isCadlag.tendsto_nhdsLT_leftLim s
  rwa [hz s] at this

variable [MeasurableSpace (SkorokhodHalfLine E)] [BorelSpace (SkorokhodHalfLine E)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} [l.NeBot]

/-- **Weak limits of processes with vanishing jumps are continuous**: if `Xᵢ ⇝ L` in `D[0, ∞)`
and `P*(∃ s ≤ T, d(Xᵢ(s), Xᵢ(s−)) > ε) → 0` for every `T` and `ε > 0`, then `L`-almost every path
is continuous. The paths with jumps at most `ε` on `[0, T]` have a closure in which all jumps on
`[0, T)` are at most `ε` (`SkorokhodHalfLine.dist_leftLim_le_of_tendsto`), and the portmanteau
theorem gives it `L`-probability one. -/
theorem ae_continuous_of_weakConv_of_tendsto_jump {X : ∀ i, Ω i → SkorokhodHalfLine E}
    {L : Measure (SkorokhodHalfLine E)} [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    (hjump : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun i => μ i {ω | ∃ s ≤ T,
      ε < dist (X i ω s) (leftLim (X i ω : ℝ≥0 → E) s)}) l (𝓝 0)) :
    ∀ᵐ (z : SkorokhodHalfLine E) ∂L, Continuous (⇑z) := by
  set J : ℝ≥0 → ℝ → Set (SkorokhodHalfLine E) :=
    fun T ε => {w | ∀ s ≤ T, dist (w s) (leftLim (w : ℝ≥0 → E) s) ≤ ε} with hJ
  have hF : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → L (closure (J T ε)) = 1 := by
    intro T ε hε
    refine le_antisymm prob_le_one (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_)
    have hδ' : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.2 hδ
    have hlim : (1 : ℝ≥0∞) - δ ≤ limsup (fun i => μ i {ω | X i ω ∈ closure (J T ε)}) l := by
      refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      refine (((ENNReal.tendsto_nhds_zero.1 (hjump T ε hε)) δ hδ').mono fun i hi => ?_).frequently
      rw [tsub_le_iff_right]
      calc (1 : ℝ≥0∞) = μ i univ := measure_univ.symm
        _ ≤ μ i ({ω | X i ω ∈ closure (J T ε)} ∪ {ω | ∃ s ≤ T,
            ε < dist (X i ω s) (leftLim (X i ω : ℝ≥0 → E) s)}) := by
          refine measure_mono fun ω _ => ?_
          by_cases hω : X i ω ∈ J T ε
          · exact Or.inl (subset_closure hω)
          · right
            simp only [hJ, mem_ofPred_eq, not_forall, not_le] at hω
            obtain ⟨s, hs, hlt⟩ := hω
            exact ⟨s, hs, hlt⟩
        _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl hi)
    have := hlim.trans (h.limsup_measure_le_of_isClosed isClosed_closure)
    rw [tsub_le_iff_right] at this
    exact this
  have hae : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ᵐ z ∂L, z ∈ closure (J T ε) := fun T ε hε => by
    rw [ae_iff, ← compl_def, prob_compl_eq_zero_iff isClosed_closure.measurableSet]
    exact hF T ε hε
  have hall : ∀ᵐ z ∂L, ∀ m : ℕ, z ∈ closure (J (m : ℝ≥0) (1 / ((m : ℝ) + 1))) :=
    ae_all_iff.2 fun m => hae _ _ Nat.one_div_pos_of_nat
  filter_upwards [hall] with z hz
  refine SkorokhodHalfLine.continuous_of_forall_leftLim_eq z fun s => ?_
  have hle : ∀ m : ℕ, s < (m : ℝ≥0) →
      dist (z s) (leftLim (z : ℝ≥0 → E) s) ≤ 1 / ((m : ℝ) + 1) := fun m hm => by
    obtain ⟨x, hxJ, hx⟩ := mem_closure_iff_seq_limit.1 (hz m)
    exact SkorokhodHalfLine.dist_leftLim_le_of_tendsto hx (fun k => hxJ k) hm
  refine (dist_eq_zero.1 (le_antisymm ?_ dist_nonneg)).symm
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max (s : ℝ) (1 / η))
  have hsm : s < (m : ℝ≥0) := by
    have : (s : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast this
  have h1 : 1 / ((m : ℝ) + 1) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 1 / η < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ hη] at h2
    nlinarith
  linarith [hle m hsm]

end Jumps

/-! ### Example 1.14.28, second assertion -/

section Main

universe u

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]

/-- **Example 1.14.28** (p. 104), second assertion, corrected, for step martingales: let `Mₙ` be
square-integrable martingales for discrete filtrations `ℱₙ` with `Mₙ(0) = 0`, let
`Xₙ(t) = Mₙ(Nₙ(t))` for nondecreasing clocks `Nₙ`, and let `C` be continuous. Suppose that
`⟨Xₙ⟩(t) = ⟨Mₙ⟩(Nₙ(t)) → C(t)` in probability for every `t ≥ 0`, that the conditional Lindeberg
condition holds, and that the jumps of `Xₙ` on every `[0, T]` tend to zero in probability. Then,
given the martingale central limit theorem `StepMartingaleFidiCLT` (Hall and Heyde (1980),
Corollary 3.1; Jacod and Shiryaev (1987), Theorem VIII.3.33), `Xₙ` converges weakly in
`D[0, ∞)` to a Borel probability measure `L` concentrated on continuous paths, with the
finite-dimensional laws `gaussianFidi C t` of a centered Gaussian process with covariance
`C(s ∧ t)`: a continuous Gaussian martingale with independent increments and
`var X(t) = C(t)`.

Deviations from the book: the conditional Lindeberg condition is added, without which the
assertion is false (`exists_not_gaussian_of_tendsto_compensator_of_continuousOn`); convergence
of `⟨Xₙ⟩(t)` is assumed at every `t ≥ 0` (with `Nₙ(0) = 0` this forces `C(0) = 0`, the book's
`Xₙ(0) = 0`); `Xₙ(0) = 0` is weakened to `Mₙ(0) = 0`; the martingales are step martingales; the
central limit theorem for the finite-dimensional marginals is an explicit hypothesis. The proof
is the book's route: asymptotic tightness from Theorem 1.14.27
(`asymptoticallyTight_skorokhodHalfLine_of_tendsto_predictableQuadVar`), convergence of the
marginals, and Theorem 1.14.15 (`exists_weakConv_skorokhodHalfLine_of_marginals_dense`); the
limit is continuous by `ae_continuous_of_weakConv_of_tendsto_jump`, so all times are continuity
times and the marginals of `L` are the Gaussian limits. -/
theorem exists_weakConv_gaussian_of_tendsto_predictableQuadVar
    (hCLT : StepMartingaleFidiCLT.{u})
    {Ω : ℕ → Type u} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [hμ : ∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)}
    {M : ∀ n, ℕ → Ω n → ℝ} {N : ℕ → ℝ≥0 → ℕ} {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (hM2 : ∀ n k, MemLp (M n k) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) (hN : ∀ n, Monotone (N n))
    (hXM : ∀ n ω t, X n ω t = M n (N n t) ω) {C : ℝ≥0 → ℝ} (hC : Continuous C)
    (hconv : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n =>
      μ n {ω | ε < |predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω - C t|}) atTop (𝓝 0))
    (hLind : ∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |M n (j + 1) ω' - M n j ω'| then
        (M n (j + 1) ω' - M n j ω') ^ 2 else 0 | ℱ n j] ω}) atTop (𝓝 0))
    (hjump : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ∃ s ≤ T,
      ε < dist (X n ω s) (leftLim (X n ω : ℝ≥0 → ℝ) s)}) atTop (𝓝 0)) :
    ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧ WeakConv μ X atTop L ∧
      (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0), L.map (fun z j => z (t j)) = gaussianFidi C t := by
  have htight := asymptoticallyTight_skorokhodHalfLine_of_tendsto_predictableQuadVar hM hM2 hM0
    hN hXM (A := fun n ω t => predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω)
    (fun n t => ae_of_all _ fun _ => rfl) hC hconv
  have hfidi : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      WeakConv μ (fun n ω j => X n ω (t j)) atTop (gaussianFidi C t) := fun k t => by
    have heq : (fun n ω (j : Fin k) => X n ω (t j)) = fun n ω j => M n (N n (t j)) ω := by
      funext n ω j
      exact hXM n ω (t j)
    rw [heq]
    exact hCLT Ω m μ hμ ℱ M N C hM hM2 hM0 hN hC hconv hLind k t
  obtain ⟨L, hL, hXL⟩ := exists_weakConv_skorokhodHalfLine_of_marginals_dense dense_univ htight
    fun k t _ => ⟨gaussianFidi C t, inferInstance, hfidi k t⟩
  have hcont := ae_continuous_of_weakConv_of_tendsto_jump hXL hjump
  refine ⟨L, hL, hXL, hcont, fun k t => ?_⟩
  exact WeakConv.unique (hXL.apply_skorokhodHalfLine t fun _ => hcont.mono fun z hz =>
    hz.continuousAt) (hfidi k t)

end Main

/-! ### Non-vacuity: a scaled random walk -/

section Floor

variable {E : Type*} [MetricSpace E]

/-- Paths `t ↦ h(⌊c t⌋)` are cadlag (`c > 0`). -/
theorem isCadlag_comp_natFloor (h : ℕ → E) {c : ℝ≥0} (hc : 0 < c) :
    IsCadlag fun t : ℝ≥0 => h ⌊c * t⌋₊ := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · set k := ⌊c * t⌋₊
    have hlt : t < ((k : ℝ≥0) + 1) / c := by
      rw [lt_div_iff₀ hc, mul_comm]
      exact Nat.lt_floor_add_one _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
    have h1 : ⌊c * u⌋₊ = k := by
      refine le_antisymm ?_ (Nat.floor_mono (mul_le_mul_of_nonneg_left hu.1.le zero_le))
      have : c * u < (k : ℝ≥0) + 1 := by
        have := hu.2
        rw [lt_div_iff₀ hc, mul_comm] at this
        exact this
      exact Nat.lt_succ_iff.1 ((Nat.floor_lt' (Nat.succ_ne_zero k)).2 (by exact_mod_cast this))
    rw [h1]
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · refine ⟨h 0, ?_⟩
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        have : Iio (0 : ℝ≥0) = ∅ :=
          Set.eq_empty_of_forall_notMem fun u (hu : u < 0) => absurd hu (not_lt.2 zero_le)
        rw [this, nhdsWithin_empty]
      rw [hbot]
      exact tendsto_bot
    · set k := ⌈c * t⌉₊ - 1
      have hct : 0 < c * t := mul_pos hc ht
      have hk1 : k + 1 = ⌈c * t⌉₊ := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hct)))
      have hlt : (k : ℝ≥0) / c < t := by
        rw [div_lt_iff₀ hc, mul_comm]
        have := Nat.ceil_lt_add_one hct.le
        have h2 : ((k : ℝ≥0) + 1 : ℝ≥0) = (⌈c * t⌉₊ : ℝ≥0) := by exact_mod_cast hk1
        rw [← h2] at this
        exact lt_of_add_lt_add_right this
      refine ⟨h k, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
      have h1 : ⌊c * u⌋₊ = k := by
        refine le_antisymm ?_ ?_
        · have : c * u < (k : ℝ≥0) + 1 := by
            have h3 : c * u < c * t := mul_lt_mul_of_pos_left hu.2 hc
            have h4 : c * t ≤ (⌈c * t⌉₊ : ℝ≥0) := Nat.le_ceil _
            have h2 : ((k : ℝ≥0) + 1 : ℝ≥0) = (⌈c * t⌉₊ : ℝ≥0) := by exact_mod_cast hk1
            rw [h2]; exact h3.trans_le h4
          exact Nat.lt_succ_iff.1 ((Nat.floor_lt' (Nat.succ_ne_zero k)).2 (by exact_mod_cast this))
        · refine Nat.le_floor ?_
          have := hu.1
          rw [div_lt_iff₀ hc, mul_comm] at this
          exact this.le
      rw [h1]

/-- The jumps of `t ↦ h(⌊c t⌋)` are bounded by the increments of `h`. -/
theorem dist_leftLim_comp_natFloor_le (h : ℕ → E) {c : ℝ≥0} (hc : 0 < c) {b : ℝ}
    (hb : ∀ k, dist (h (k + 1)) (h k) ≤ b) (hb0 : 0 ≤ b) (s : ℝ≥0) :
    dist (h ⌊c * s⌋₊) (leftLim (fun t : ℝ≥0 => h ⌊c * t⌋₊) s) ≤ b := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs
  · have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      have : Iio (0 : ℝ≥0) = ∅ :=
        Set.eq_empty_of_forall_notMem fun u (hu : u < 0) => absurd hu (not_lt.2 zero_le)
      rw [this, nhdsWithin_empty]
    rw [leftLim_eq_of_eq_bot _ hbot, dist_self]
    exact hb0
  set k := ⌈c * s⌉₊ - 1
  have hcs : 0 < c * s := mul_pos hc hs
  have hk1 : k + 1 = ⌈c * s⌉₊ := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hcs)))
  have hlt : (k : ℝ≥0) / c < s := by
    rw [div_lt_iff₀ hc, mul_comm]
    have := Nat.ceil_lt_add_one hcs.le
    have h2 : ((k : ℝ≥0) + 1 : ℝ≥0) = (⌈c * s⌉₊ : ℝ≥0) := by exact_mod_cast hk1
    rw [← h2] at this
    exact lt_of_add_lt_add_right this
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hleft : leftLim (fun t : ℝ≥0 => h ⌊c * t⌋₊) s = h k := by
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
    have h1 : ⌊c * u⌋₊ = k := by
      refine le_antisymm ?_ ?_
      · have : c * u < (k : ℝ≥0) + 1 := by
          have h3 : c * u < c * s := mul_lt_mul_of_pos_left hu.2 hc
          have h4 : c * s ≤ (⌈c * s⌉₊ : ℝ≥0) := Nat.le_ceil _
          have h2 : ((k : ℝ≥0) + 1 : ℝ≥0) = (⌈c * s⌉₊ : ℝ≥0) := by exact_mod_cast hk1
          rw [h2]; exact h3.trans_le h4
        exact Nat.lt_succ_iff.1 ((Nat.floor_lt' (Nat.succ_ne_zero k)).2 (by exact_mod_cast this))
      · refine Nat.le_floor ?_
        have := hu.1
        rw [div_lt_iff₀ hc, mul_comm] at this
        exact this.le
    rw [h1]
  rw [hleft]
  have hfl : ⌊c * s⌋₊ = k ∨ ⌊c * s⌋₊ = k + 1 := by
    have h1 : ⌊c * s⌋₊ ≤ k + 1 := hk1 ▸ Nat.floor_le_ceil _
    have h2 : k ≤ ⌊c * s⌋₊ := by
      have := Nat.ceil_le_floor_add_one (c * s)
      omega
    omega
  rcases hfl with h1 | h1
  · rw [h1, dist_self]; exact hb0
  · rw [h1]; exact hb k

end Floor

section RandomWalk

/-- The fair coin on `Bool`. -/
private noncomputable def coinG : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coinG :=
  ⟨by simp [coinG, ENNReal.inv_two_add_inv_two]⟩

/-- The fair sign `±1`. -/
private def signG (b : Bool) : ℝ := if b then 1 else -1

private theorem integral_signG : ∫ b, signG b ∂coinG = 0 := by
  rw [coinG, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  simp [signG]

private theorem sq_signG (b : Bool) : signG b ^ 2 = 1 := by cases b <;> norm_num [signG]

private theorem abs_signG (b : Bool) : |signG b| = 1 := by cases b <;> norm_num [signG]

/-- The product of fair coins. -/
private noncomputable def coinsG : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coinG

private instance : IsProbabilityMeasure coinsG := by unfold coinsG; infer_instance

/-- The signs `ξⱼ(ω) = ±1`. -/
private def stepG (j : ℕ) (ω : ℕ → Bool) : ℝ := signG (ω j)

private theorem measurable_stepG (j : ℕ) : Measurable (stepG j) :=
  (measurable_of_countable signG).comp (measurable_pi_apply j)

private theorem iIndepFun_stepG : iIndepFun stepG coinsG :=
  iIndepFun_infinitePi (X := fun _ => signG) fun _ => measurable_of_countable _

private theorem integral_stepG (j : ℕ) : ∫ ω, stepG j ω ∂coinsG = 0 := by
  have h := Measure.infinitePi_map_eval (μ := fun _ : ℕ => coinG) j
  show ∫ ω, signG (ω j) ∂coinsG = 0
  rw [← integral_signG, ← h, integral_map (measurable_pi_apply j).aemeasurable
    (measurable_of_countable signG).aestronglyMeasurable]
  rfl

/-- The natural filtration of the signs. -/
private noncomputable def filtrationG : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  Filtration.natural stepG fun j => (measurable_stepG j).stronglyMeasurable

/-- The scale `aₙ = (n + 1)^{-1/2}`. -/
private noncomputable def scaleG (n : ℕ) : ℝ := 1 / Real.sqrt ((n : ℝ) + 1)

private theorem scaleG_pos (n : ℕ) : 0 < scaleG n := by unfold scaleG; positivity

private theorem scaleG_sq (n : ℕ) : scaleG n ^ 2 = 1 / ((n : ℝ) + 1) := by
  unfold scaleG
  rw [div_pow, Real.sq_sqrt (by positivity), one_pow]

/-- The scaled random walk `Mₙ(k) = aₙ ∑_{j < k} ξ_{j+1}`. -/
private noncomputable def walkG (n k : ℕ) (ω : ℕ → Bool) : ℝ :=
  scaleG n * ∑ j ∈ Finset.range k, stepG (j + 1) ω

private theorem walkG_succ_sub (n k : ℕ) (ω : ℕ → Bool) :
    walkG n (k + 1) ω - walkG n k ω = scaleG n * stepG (k + 1) ω := by
  simp only [walkG, Finset.sum_range_succ]; ring

private theorem abs_walkG_le (n k : ℕ) (ω : ℕ → Bool) : |walkG n k ω| ≤ scaleG n * k := by
  unfold walkG
  rw [abs_mul, abs_of_pos (scaleG_pos n)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (scaleG_pos n).le
  simp [stepG, abs_signG]

private theorem measurable_walkG (n k : ℕ) : Measurable (walkG n k) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range k) fun j _ => measurable_stepG (j + 1))

private theorem martingale_walkG (n : ℕ) : Martingale (walkG n) filtrationG coinsG := by
  have hadp : StronglyAdapted filtrationG (walkG n) := fun k => by
    refine (stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum
      (Finset.range k) (f := fun j => stepG (j + 1)) fun j hj => ?_))
    exact (Filtration.stronglyAdapted_natural (u := stepG)
      (fun j => (measurable_stepG j).stronglyMeasurable) (j + 1)).mono
      (filtrationG.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))
  refine martingale_of_condExp_sub_eq_zero_nat hadp (fun k => ?_) fun k => ?_
  · exact (MemLp.of_bound (C := scaleG n * k) (measurable_walkG n k).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_walkG_le n k ω)).integrable le_rfl
  · have heq : walkG n (k + 1) - walkG n k = scaleG n • stepG (k + 1) := by
      funext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, walkG_succ_sub]
    rw [heq]
    change coinsG[scaleG n • stepG (k + 1) | Filtration.natural stepG
      (fun j => (measurable_stepG j).stronglyMeasurable) k] =ᵐ[coinsG] 0
    filter_upwards [condExp_smul (μ := coinsG) (scaleG n) (stepG (k + 1))
      (Filtration.natural stepG (fun j => (measurable_stepG j).stronglyMeasurable) k),
      iIndepFun_stepG.condExp_natural_ae_eq_of_lt
        (fun j => (measurable_stepG j).stronglyMeasurable) (Nat.lt_succ_self k)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, integral_stepG, smul_zero]
    rfl

private theorem memLp_walkG (n k : ℕ) : MemLp (walkG n k) 2 coinsG :=
  MemLp.of_bound (C := scaleG n * k) (measurable_walkG n k).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_walkG_le n k ω)

private theorem predictableQuadVar_walkG (n k : ℕ) :
    predictableQuadVar (walkG n) filtrationG coinsG k =ᵐ[coinsG]
      fun _ => (k : ℝ) * scaleG n ^ 2 := by
  induction k with
  | zero => exact Eventually.of_forall fun ω => by simp
  | succ k ih =>
    have hstep := predictableQuadVar_add_one_sub (f := walkG n) (ℱ := filtrationG)
      (μ := coinsG) k
    have hsq : (walkG n (k + 1) - walkG n k) ^ 2 = fun _ => scaleG n ^ 2 := by
      funext ω
      rw [Pi.pow_apply, Pi.sub_apply, walkG_succ_sub, mul_pow, stepG, sq_signG, mul_one]
    have hc := condExp_sq_sub_ae_eq_of_martingale (martingale_walkG n) (memLp_walkG n) k
    rw [hsq, condExp_const (filtrationG.le k)] at hc
    filter_upwards [ih, hc] with ω h1 h2
    have := congrFun hstep ω
    simp only [Pi.sub_apply] at this
    rw [← h2] at this
    push_cast
    linarith

/-- The clocks `Nₙ(t) = ⌊(n + 1) t⌋`. -/
private noncomputable def clockG (n : ℕ) (t : ℝ≥0) : ℕ := ⌊((n : ℝ≥0) + 1) * t⌋₊

private theorem monotone_clockG (n : ℕ) : Monotone (clockG n) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left h zero_le)

/-- The scaled random walk `t ↦ Mₙ(⌊(n + 1) t⌋)` in `D[0, ∞)`. -/
private noncomputable def walkPathG (n : ℕ) (ω : ℕ → Bool) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun t => walkG n (clockG n t) ω)
    (isCadlag_comp_natFloor (fun k => walkG n k ω) (by positivity))

private theorem abs_clockG_div_sub_le (n : ℕ) (t : ℝ≥0) :
    |(clockG n t : ℝ) * (1 / ((n : ℝ) + 1)) - t| ≤ 1 / ((n : ℝ) + 1) := by
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (clockG n t : ℝ) ≤ ((n : ℝ) + 1) * t := by
    unfold clockG
    exact_mod_cast Nat.floor_le (a := ((n : ℝ≥0) + 1) * t) zero_le
  have h2 : ((n : ℝ) + 1) * t < (clockG n t : ℝ) + 1 := by
    unfold clockG
    exact_mod_cast Nat.lt_floor_add_one (((n : ℝ≥0) + 1) * t)
  have key : (clockG n t : ℝ) * (1 / ((n : ℝ) + 1)) - t =
      ((clockG n t : ℝ) - ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) := by
    field_simp
  rw [key, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [abs_le]
  constructor <;> linarith

/-- **Non-vacuity of `exists_weakConv_gaussian_of_tendsto_predictableQuadVar`**: the scaled
simple random walk `Xₙ(t) = (n + 1)^{-1/2} ∑_{j < ⌊(n + 1) t⌋} ξⱼ` satisfies the hypotheses with
`C(t) = t`, so (given the martingale central limit theorem) it converges in `D[0, ∞)` to a law
with the finite-dimensional distributions of Brownian motion, concentrated on continuous
paths (Donsker's invariance principle). -/
example [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]
    (hCLT : StepMartingaleFidiCLT.{0}) :
    ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => coinsG) walkPathG atTop L ∧
      (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0),
        L.map (fun z j => z (t j)) = gaussianFidi (fun s : ℝ≥0 => (s : ℝ)) t := by
  have hscale : Tendsto scaleG atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.inv_tendsto_atTop.congr fun n => ?_
    simp [scaleG]
  refine exists_weakConv_gaussian_of_tendsto_predictableQuadVar hCLT (ℱ := fun _ => filtrationG)
    (M := walkG) (N := clockG) martingale_walkG (fun n k => memLp_walkG n k)
    (fun n => Eventually.of_forall fun ω => by simp [walkG]) monotone_clockG
    (fun n ω t => rfl) NNReal.continuous_coe (fun t ε hε => ?_) (fun t ε η hε hη => ?_)
    fun T ε hε => ?_
  · -- `⟨Xₙ⟩(t) = ⌊(n + 1) t⌋ / (n + 1) → t`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n hn
    refine (measure_mono_null_ae ?_ measure_empty).symm
    filter_upwards [predictableQuadVar_walkG n (clockG n t)] with ω hω hmem
    simp only [hω, scaleG_sq] at hmem
    exact absurd ((abs_clockG_div_sub_le n t).trans_lt hn) (not_lt.2 hmem.le)
  · -- the conditional Lindeberg condition: the summands vanish once `aₙ ≤ ε`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale.eventually (ge_mem_nhds hε)] with n hn
    refine (measure_mono_null_ae ?_ measure_empty).symm
    have hzero : ∀ j, (fun ω' => if ε < |walkG n (j + 1) ω' - walkG n j ω'| then
        (walkG n (j + 1) ω' - walkG n j ω') ^ 2 else 0) = fun _ => (0 : ℝ) := fun j => by
      funext ω'
      rw [walkG_succ_sub, abs_mul, abs_of_pos (scaleG_pos n), stepG, abs_signG, mul_one,
        ite_eq_right (not_lt.2 hn)]
    have hae : ∀ᵐ ω ∂coinsG, ∀ j, coinsG[fun ω' => if ε < |walkG n (j + 1) ω' - walkG n j ω'|
        then (walkG n (j + 1) ω' - walkG n j ω') ^ 2 else 0 | filtrationG j] ω = 0 := by
      refine ae_all_iff.2 fun j => ?_
      rw [hzero j]
      exact Eventually.of_forall fun ω => by simp
    filter_upwards [hae] with ω hω hmem
    simp only [hω, Finset.sum_const_zero] at hmem
    exact absurd hmem (not_lt.2 hη.le)
  · -- the jumps are `aₙ → 0`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale.eventually (gt_mem_nhds hε)] with n hn
    refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
    obtain ⟨s, -, hs⟩ := hω
    have := dist_leftLim_comp_natFloor_le (fun k => walkG n k ω) (c := (n : ℝ≥0) + 1)
      (by positivity) (b := scaleG n) (fun k => by
        rw [Real.dist_eq, walkG_succ_sub, abs_mul, abs_of_pos (scaleG_pos n), stepG, abs_signG,
          mul_one]) (scaleG_pos n).le s
    exact absurd hn (not_lt.2 (hs.trans_le this).le)

end RandomWalk

end EmpiricalProcess
