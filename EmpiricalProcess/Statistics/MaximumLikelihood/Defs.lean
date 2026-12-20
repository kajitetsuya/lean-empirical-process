/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.Statistics.MEstimators

/-!
# Maximum likelihood: densities, Hellinger brackets, shells

Objects for the rate theory of (sieved, nonparametric) maximum likelihood estimators in the
Hellinger distance: van der Vaart and Wellner (2023), §3.4.4 "Maximum Likelihood"
(pp. 440–443), Lemma 3.4.10 and Theorem 3.4.12, and its refinement by a peeling argument over
Hellinger annuli.

## Conventions (the library's own)

* **Densities.** One arbitrary reference measure `μ` on `𝒳` (no σ-finiteness). Densities are
  measurable `𝒳 → ℝ≥0`; `IsProbDensity μ p` means mass one; `law μ p = p · μ`. Pointwise
  representatives are kept: brackets, likelihoods and empirical suprema evaluate them pointwise.
* **Hellinger distance.** `hdist μ f g = (∫ (√f − √g)² dμ)^{1/2}` in `[0, ∞]`, *without* the
  factor `1/2`, as in the book (p. 441). Between probability densities `hdist ≤ √2`.
* **Brackets.** The package's generic `bracketingNumber`/`bracketingIntegral` are used. Hellinger
  brackets have measurable nonnegative endpoints of finite `μ`-mass, ordered pointwise, of size
  `hdist μ l u < ε`; `hBracketingIntegral μ δ F = J̃_[](δ, F, h)` (p. 441).
* **Bernstein "norm".** The package's `bernsteinFun`, `‖f‖²_{P,B} = 2 P(e^{|f|} − 1 − |f|)`.
* **Likelihood comparison.** The near-maximization `ℙₙ log p̂ₙ ≥ ℙₙ log pₙ − O_P(·)` is stated
  through the deficit `logLikDeficit x p q = (ℙₙ log p − ℙₙ log q)⁺` with `log 0 = −∞`.
* **Stochastic order.** `OuterBigO Pr Z b` is `Zₙ = O*_P(bₙ)` for `[0, ∞]`-valued `Zₙ` and a
  deterministic rate `bₙ` (outer probability = measure of an arbitrary set). It is used for
  quantities that may be infinite (the likelihood deficit); final results are also stated with
  the package's `MEstimators.BoundedOuterProb`.
* **Shells.** For a rate `a > 0` the shell radii are `s_j = (√2)^j a` (`shellScale`); the
  annulus `{p ∈ S : s < h(p₀, p) ≤ √2 s}` has a strict lower and weak upper endpoint;
  `K_j = J̃_[](√2 s_j, annulus, h)` (`0` for an empty annulus); `u_j = K_j / (√n s_j²)`;
  `shellSum … k = Σ_{j ≥ k, s_j < √2} u_j` in `[0, ∞]`.
* **Rates.** Everything is stated for an arbitrary rate sequence `a : ℕ → ℝ`. The standard choice
  `aₙ = max(δₙ, n^{-1/2})` is `mleRate δ`.
-/

namespace EmpiricalProcess.MaximumLikelihood

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Densities and the Hellinger distance -/

/-- A probability density with respect to `μ`: a measurable `ℝ≥0`-valued function of mass one. -/
structure IsProbDensity (μ : Measure 𝒳) (p : 𝒳 → ℝ≥0) : Prop where
  measurable : Measurable p
  lintegral_eq_one : ∫⁻ x, (p x : ℝ≥0∞) ∂μ = 1

/-- The law `p · μ` of a density. -/
noncomputable def law (μ : Measure 𝒳) (p : 𝒳 → ℝ≥0) : Measure 𝒳 :=
  μ.withDensity fun x ↦ (p x : ℝ≥0∞)

/-- Squared Hellinger distance `∫ (√f − √g)² dμ` between nonnegative functions (book p. 441;
no factor `1/2`). The functions need not be normalized. -/
noncomputable def hellingerFunSq (μ : Measure 𝒳) (f g : 𝒳 → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) ∂μ

/-- The Hellinger distance `h(f, g)` (book p. 441), the square root of `hellingerFunSq`. -/
noncomputable def hdist (μ : Measure 𝒳) (f g : 𝒳 → ℝ≥0) : ℝ≥0∞ :=
  hellingerFunSq μ f g ^ (1 / 2 : ℝ)

/-- Hellinger brackets: measurable nonnegative endpoints of finite `μ`-mass. For classes of
probability densities the finite-mass requirement costs nothing: if `l ≤ p ≤ u`, `∫ p = 1` and
`h(l, u) < ε`, then `∫ u ≤ (1 + ε)²` (since `‖√u‖₂ ≤ ‖√p‖₂ + ‖√u − √l‖₂`). -/
def HellingerAdmissible (μ : Measure 𝒳) (l u : 𝒳 → ℝ≥0) : Prop :=
  Measurable l ∧ Measurable u ∧ ∫⁻ x, (l x : ℝ≥0∞) ∂μ < ∞ ∧ ∫⁻ x, (u x : ℝ≥0∞) ∂μ < ∞

/-- `N_[](ε, F, h)`, Hellinger bracketing numbers (Definition 2.1.6, p. 132, for `h`). -/
noncomputable def hBracketingNumber (μ : Measure 𝒳) (ε : ℝ≥0∞) (F : Set (𝒳 → ℝ≥0)) : ℕ∞ :=
  bracketingNumber (HellingerAdmissible μ) (hdist μ) ε F

/-- `J̃_[](δ, F, h) = ∫₀^δ √(1 + log N_[](ε, F, h)) dε` (book p. 441), in `[0, ∞]`. -/
noncomputable def hBracketingIntegral (μ : Measure 𝒳) (δ : ℝ) (F : Set (𝒳 → ℝ≥0)) : ℝ≥0∞ :=
  bracketingIntegral (HellingerAdmissible μ) (hdist μ) δ F

/-! ### The mixture criterion -/

/-- `m_f = log((p₀ + f)/(2 p₀))` on `{p₀ > 0}` and `0` on `{p₀ = 0}`: the book's criterion
`m_{n,p} = log((p + pₙ)/(2pₙ))` of §3.4.4 (p. 441) centred at `p₀` instead of `pₙ`. Defined for
every nonnegative `f`, so that bracket endpoints transform too. -/
noncomputable def mixLog (p₀ f : 𝒳 → ℝ≥0) (x : 𝒳) : ℝ :=
  if p₀ x = 0 then 0 else Real.log (((p₀ x : ℝ) + f x) / (2 * p₀ x))

/-- The transformed class `{m_p : p ∈ F}`. -/
noncomputable def mixLogClass (p₀ : 𝒳 → ℝ≥0) (F : Set (𝒳 → ℝ≥0)) : Set (𝒳 → ℝ) := mixLog p₀ '' F

/-- The mixture `(p₀ + f)/2`. -/
noncomputable def mixDensity (p₀ f : 𝒳 → ℝ≥0) : 𝒳 → ℝ≥0 := fun x ↦ (p₀ x + f x) / 2

/-- The log-ratio `log(p₀/q)` of real values (Lean's `log 0 = 0`, `x / 0 = 0`); used only where
both values are positive. -/
noncomputable def logRatio (p₀ q : 𝒳 → ℝ≥0) (x : 𝒳) : ℝ := Real.log ((p₀ x : ℝ) / q x)

/-! ### Sample quantities -/

section Sample

variable {Ω : Type*}

/-- The sample mean `ℙₙ f = n⁻¹ Σ_{i<n} f(Xᵢ)` of the first `n` observations. -/
noncomputable def sampleMean (X : ℕ → Ω → 𝒳) (n : ℕ) (f : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω)

/-- The likelihood `∏ p(xᵢ)`. -/
noncomputable def likelihood {n : ℕ} (x : Fin n → 𝒳) (p : 𝒳 → ℝ≥0) : ℝ≥0 := ∏ i, p (x i)

/-- The optimization deficit `(ℙₙ log p − ℙₙ log q)⁺` of `q` relative to `p`, with
`log 0 = −∞`: a zero likelihood for `q` against a positive one for `p` gives `⊤`; two zero
likelihoods give `0`. -/
noncomputable def logLikDeficit {n : ℕ} (x : Fin n → 𝒳) (p q : 𝒳 → ℝ≥0) : ℝ≥0∞ :=
  if likelihood x p = 0 then 0
  else if likelihood x q = 0 then ⊤
  else ENNReal.ofReal ((Real.log (likelihood x p : ℝ) - Real.log (likelihood x q : ℝ)) / n)

/-- `Zₙ = O*_P(bₙ)` for `[0, ∞]`-valued maps `Zₙ` on one probability space and a deterministic
rate `bₙ` (the library's encoding): for every `ε > 0` there are `K > 0` and `N` with
`Pr*(Zₙ > K bₙ) ≤ ε` for `n ≥ N`; outer probability is the measure of an arbitrary set. -/
def OuterBigO [MeasurableSpace Ω] (Pr : Measure Ω) (Z : ℕ → Ω → ℝ≥0∞) (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
    Pr {ω | ENNReal.ofReal (K * b n) < Z n ω} ≤ ENNReal.ofReal ε

end Sample

/-! ### Rates, shells and entropy conditions -/

/-- The standard rate `aₙ = max(δₙ, n^{-1/2})`, positive for `n ≥ 1`. -/
noncomputable def mleRate (δ : ℕ → ℝ) (n : ℕ) : ℝ := max (δ n) (Real.sqrt n)⁻¹

/-- Shell radii `s_j = (√2)^j a = 2^{j/2} a`. -/
noncomputable def shellScale (a : ℝ) (j : ℕ) : ℝ := Real.sqrt 2 ^ j * a

/-- The Hellinger ball `{p ∈ S : h(p₀, p) ≤ r}`. -/
def hBall (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : Set (𝒳 → ℝ≥0)) (r : ℝ) : Set (𝒳 → ℝ≥0) :=
  {p ∈ S | hdist μ p₀ p ≤ ENNReal.ofReal r}

/-- The annulus `{p ∈ S : s < h(p₀, p) ≤ √2 s}`. -/
def annulus (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : Set (𝒳 → ℝ≥0)) (s : ℝ) : Set (𝒳 → ℝ≥0) :=
  {p ∈ S | ENNReal.ofReal s < hdist μ p₀ p ∧ hdist μ p₀ p ≤ ENNReal.ofReal (Real.sqrt 2 * s)}

/-- The annular entropy: `0` on an empty annulus, else `J̃_[](√2 s, annulus, h)`. -/
noncomputable def annulusEntropy (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : Set (𝒳 → ℝ≥0))
    (s : ℝ) : ℝ≥0∞ := by
  classical
  exact if annulus μ p₀ S s = ∅ then 0
    else hBracketingIntegral μ (Real.sqrt 2 * s) (annulus μ p₀ S s)

/-- The normalized shell term `u_j = K_j / (√n s_j²)`. -/
noncomputable def shellTerm (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : Set (𝒳 → ℝ≥0))
    (n : ℕ) (a : ℝ) (j : ℕ) : ℝ≥0∞ :=
  annulusEntropy μ p₀ S (shellScale a j) / ENNReal.ofReal (Real.sqrt n * shellScale a j ^ 2)

/-- `Σ_{j ≥ k, s_j < √2} u_j` for one class `S`, sample size `n` and rate `a`. For `a > 0` only
finitely many terms are present; the extended sum presupposes no finiteness. -/
noncomputable def shellSum (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : Set (𝒳 → ℝ≥0)) (n : ℕ)
    (a : ℝ) (k : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' j, if k ≤ j ∧ shellScale a j < Real.sqrt 2 then shellTerm μ p₀ S n a j else 0

/-- The shell tail `Tₙ(k)` of a sequence of models `Sₙ` at the rates `aₙ`. -/
noncomputable def shellTail (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : ℕ → Set (𝒳 → ℝ≥0))
    (a : ℕ → ℝ) (n k : ℕ) : ℝ≥0∞ :=
  shellSum μ p₀ (S n) n (a n) k

/-- The annular entropy-tail condition (D): `lim_k limsup_n Tₙ(k) = 0`, in the form "for every
`ε > 0` there are `k` and `N` with `Tₙ(k) ≤ ε` for `n ≥ N`". -/
def AnnularTailCondition (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : ℕ → Set (𝒳 → ℝ≥0))
    (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k N : ℕ, ∀ n ≥ N, shellTail μ p₀ S a n k ≤ ENNReal.ofReal ε

/-- The power envelope (H): for some `C > 0`, `β < 2` and `n₀`,
`J̃_[](r, Sₙ ∩ {h(p₀, ·) ≤ r}, h) ≤ C √n aₙ^{2-β} r^β` for `n ≥ n₀` and `aₙ ≤ r ≤ 2`. Radii
above `2` are never needed, since `h ≤ √2` between probability densities; restricting to
`r ≤ 2` keeps every `β < 2` meaningful (for `r ≥ aₙ` unrestricted, `J̃_[](r, ·) ≥ r` would rule
out `β < 1`). Since `J̃_[](r, ·) ≥ r`, taking `r = 2` shows that for `β < 1` (and `aₙ ≤ 2`) the
condition forces `2^{1-β} ≤ C √n aₙ^{2-β}`, i.e. `aₙ ≳ n^{-1/(2(2-β))}`; an example with `β = 0`
is `powerEnvelope_beta_zero_nonvacuous`. -/
def PowerEnvelopeCondition (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : ℕ → Set (𝒳 → ℝ≥0))
    (a : ℕ → ℝ) : Prop :=
  ∃ C β : ℝ, 0 < C ∧ β < 2 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℝ, a n ≤ r → r ≤ 2 →
    hBracketingIntegral μ r (hBall μ p₀ (S n) r) ≤
      ENNReal.ofReal (C * Real.sqrt n * a n ^ (2 - β) * r ^ β)

/-- The whole-model bound (G): `J̃_[](aₙ, Sₙ, h) ≤ C √n aₙ²` eventually; with `aₙ = δₙ` this is
the book's condition (3.4.11), p. 442. -/
def WholeSieveCondition (μ : Measure 𝒳) (S : ℕ → Set (𝒳 → ℝ≥0)) (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    hBracketingIntegral μ (a n) (S n) ≤ ENNReal.ofReal (C * Real.sqrt n * a n ^ 2)

/-! ### Elementary facts -/

theorem law_apply (μ : Measure 𝒳) (p : 𝒳 → ℝ≥0) {s : Set 𝒳} (hs : MeasurableSet s) :
    law μ p s = ∫⁻ x in s, (p x : ℝ≥0∞) ∂μ :=
  withDensity_apply _ hs

theorem isProbabilityMeasure_law {μ : Measure 𝒳} {p : 𝒳 → ℝ≥0} (h : IsProbDensity μ p) :
    IsProbabilityMeasure (law μ p) :=
  ⟨by rw [law_apply μ p MeasurableSet.univ, Measure.restrict_univ, h.lintegral_eq_one]⟩

/-- `law μ p`-almost every point has positive density. -/
theorem ae_law_pos {μ : Measure 𝒳} {p : 𝒳 → ℝ≥0} (hp : Measurable p) :
    ∀ᵐ x ∂law μ p, 0 < p x := by
  unfold law
  rw [ae_withDensity_iff hp.coe_nnreal_ennreal]
  exact Filter.Eventually.of_forall fun x hx ↦ pos_iff_ne_zero.2 (by exact_mod_cast hx)

/-- Integrals against `p₀ · μ` as `μ`-integrals with the factor `p₀` (measurable integrand). -/
theorem lintegral_law {μ : Measure 𝒳} {p₀ : 𝒳 → ℝ≥0} (hp₀ : Measurable p₀) {g : 𝒳 → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, g x ∂(law μ p₀) = ∫⁻ x, (p₀ x : ℝ≥0∞) * g x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul μ hp₀.coe_nnreal_ennreal hg

/-- Integrals against `p₀ · μ` are dominated by `∫ p₀ · (·) dμ`, for any integrand. -/
theorem lintegral_law_le (μ : Measure 𝒳) {p₀ : 𝒳 → ℝ≥0} (hp₀ : Measurable p₀)
    (g : 𝒳 → ℝ≥0∞) : ∫⁻ x, g x ∂law μ p₀ ≤ ∫⁻ x, (p₀ x : ℝ≥0∞) * g x ∂μ :=
  lintegral_withDensity_le_lintegral_mul μ hp₀.coe_nnreal_ennreal g

theorem rate_pos_of_le {δ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < mleRate δ n :=
  lt_max_of_lt_right (inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)))

theorem shellScale_sq (a : ℝ) (j : ℕ) : shellScale a j ^ 2 = 2 ^ j * a ^ 2 := by
  rw [shellScale, mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]

theorem shellScale_succ (a : ℝ) (j : ℕ) :
    shellScale a (j + 1) = Real.sqrt 2 * shellScale a j := by
  rw [shellScale, shellScale, pow_succ]; ring

theorem shellScale_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < shellScale a j :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) j) ha

theorem one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)

theorem one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem le_shellScale {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : a ≤ shellScale a j :=
  le_mul_of_one_le_left ha (one_le_pow₀ one_le_sqrt_two)

theorem hBracketingIntegral_mono_set (μ : Measure 𝒳) {δ : ℝ} {F G : Set (𝒳 → ℝ≥0)}
    (h : F ⊆ G) : hBracketingIntegral μ δ F ≤ hBracketingIntegral μ δ G :=
  bracketingIntegral_mono_set h

theorem annulus_subset_hBall (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : Set (𝒳 → ℝ≥0)) (s : ℝ) :
    annulus μ p₀ S s ⊆ hBall μ p₀ S (Real.sqrt 2 * s) := fun _ hp ↦ ⟨hp.1, hp.2.2⟩

/-- `K_j ≤ J̃_[](√2 s, S ∩ {h(p₀, ·) ≤ √2 s}, h)`, including the empty-annulus convention. -/
theorem annulusEntropy_le (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : Set (𝒳 → ℝ≥0)) (s : ℝ) :
    annulusEntropy μ p₀ S s ≤
      hBracketingIntegral μ (Real.sqrt 2 * s) (hBall μ p₀ S (Real.sqrt 2 * s)) := by
  unfold annulusEntropy
  split_ifs
  · exact zero_le
  · exact hBracketingIntegral_mono_set μ (annulus_subset_hBall μ p₀ S s)

/-- The shell sum is nonincreasing in the cutoff `k`. -/
theorem shellSum_antitone (μ : Measure 𝒳) (p₀ : 𝒳 → ℝ≥0) (S : Set (𝒳 → ℝ≥0)) (n : ℕ)
    (a : ℝ) : Antitone (shellSum μ p₀ S n a) := by
  intro k k' hk
  unfold shellSum
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd ⟨hk.trans h₁.1, h₁.2⟩ h₂
  · exact zero_le
  · exact le_rfl

/-- (D) gives the uniform tail bound at every larger cutoff. -/
theorem AnnularTailCondition.eventually_le {μ : Measure 𝒳} {p₀ : 𝒳 → ℝ≥0}
    {S : ℕ → Set (𝒳 → ℝ≥0)} {a : ℕ → ℝ} (hD : AnnularTailCondition μ p₀ S a) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k N : ℕ, ∀ k' ≥ k, ∀ n ≥ N, shellTail μ p₀ S a n k' ≤ ENNReal.ofReal ε := by
  obtain ⟨k, N, h⟩ := hD ε hε
  exact ⟨k, N, fun k' hk' n hn ↦ (shellSum_antitone μ p₀ (S n) n (a n) hk').trans (h n hn)⟩

end EmpiricalProcess.MaximumLikelihood
