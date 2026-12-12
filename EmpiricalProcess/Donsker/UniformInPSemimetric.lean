/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import EmpiricalProcess.Donsker.Reduction

/-!
# Converging standard-deviation semimetrics: Problem 2.8.1 and (2.8.5)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.8.3
(pp. 263–265): display (2.8.5), the remark on covariances (p. 264), and Problems and
Complements 2.8.1 (p. 265).

For laws `Pₙ`, `P₀` on `𝒳` the standard-deviation semimetric is
`ρ_P(f, g) = σ_P(f − g) = (Var_P(f − g))^{1/2}`. Display (2.8.5) is
`sup_{f, g ∈ 𝓕} |ρ_{Pₙ}(f, g) − ρ_{P₀}(f, g)| → 0`.

## Main results

* `tfae_totallyBounded_of_tendsto_uniformly`: **Problem 2.8.1** for arbitrary functions
  `dₙ, d₀ : α → α → ℝ` with `dₙ → d₀` uniformly on `𝓕 × 𝓕`: `𝓕` is totally bounded for `d₀`
  if and only if for every `ε > 0` the `ε`-covering numbers for `dₙ` are bounded for all large
  `n`, and if and only if for every `ε > 0` some finite `ε`-net for `dₙ` exists for infinitely
  many `n`. `tfae_totallyBounded_sd_of_tendsto_uniformly` is the case `dₙ = ρ_{Pₙ}`.
* `abs_sqrt_sub_sqrt_le_sqrt_abs_sub`, `abs_sub_le_of_abs_sqrt_sub_sqrt` and
  `tendsto_sqrt_uniformly_iff`: uniform convergence of nonnegative functions bounded at the
  limit is equivalent to uniform convergence of their square roots.
  `tendsto_sd_uniformly_iff_variance`: **(2.8.5) in the standard-deviation form is equivalent
  to its variance form** `sup_{f,g} |Var_{Pₙ}(f − g) − Var_{P₀}(f − g)| → 0` when
  `sup_{f,g ∈ 𝓕} Var_{P₀}(f − g) < ∞` (for instance when `𝓕` is totally bounded for `ρ_{P₀}`).
* `tendsto_covariance_of_tendsto_sd`: pointwise convergence of `ρ_{Pₙ}` on `𝓕 × 𝓕` gives
  convergence of the covariance functions `cov_{Pₙ}(f, g) = Pₙfg − PₙfPₙg` of `𝔾_{n,Pₙ}` **when
  `𝓕` contains a constant function**, by polarization.
* `not_tendsto_covariance_of_sd_counterexample`: without such a condition the remark on p. 264
  fails, and `variance_empProc_id_gaussianReal` shows that the same example contradicts the
  conclusions of Lemmas 2.8.7–2.8.8 and Theorems 2.8.9–2.8.10 (see below).

## Book error

The book (p. 264) states: "Pointwise convergence of `ρ_{Pₙ}` to `ρ_{P₀}` means exactly that the
covariance functions of the `𝔾_{n,Pₙ}` converge to the desired limit." The semimetric only sees
differences `f − g` of members of `𝓕`, so it does not determine `Var_P f`. Counterexample: on
`𝒳 = ℝ` take `𝓕 = {id}`, `Pₙ = N(0, 1)` for every `n` and `P₀ = N(0, 0) = δ₀`. Then
`ρ_{Pₙ}(id, id) = ρ_{P₀}(id, id) = 0` for all `n`, so even the uniform form (2.8.5) holds, but
`cov_{Pₙ}(id, id) = 1` does not converge to `cov_{P₀}(id, id) = 0`
(`not_tendsto_covariance_of_sd_counterexample`). The remark is correct when `𝓕` contains a
constant function (`tendsto_covariance_of_tendsto_sd`): then `ρ_P(f, c) = σ_P(f)`.

The same example contradicts Lemmas 2.8.7–2.8.8 and Theorems 2.8.9–2.8.10 (p. 264–265) as
stated, with `ρ_P(f, g) = ‖f − g − P(f − g)‖_{P,2}` the standard-deviation semimetric of §2.8
(p. 259) in (2.8.5). For `𝓕 = {id}` with envelope `F = |x|`: `𝓕` is Donsker and pre-Gaussian
uniformly in the single law `N(0, 1)`, (2.8.5) holds, the Lindeberg condition (2.8.6)
`Pₙ F² 1{F ≥ ε√n} → 0` holds, `PₙF² = 1`, a one-element class satisfies the uniform entropy and
bracketing conditions, and `𝓕` is totally bounded for `ρ_{P₀}`. Yet `𝔾_{n,Pₙ}(id)` has the law
`N(0, 1)` for every `n` (its variance is `1`: `variance_empProc_id_gaussianReal`), and so do the
`𝔾_{Pₙ}(id)`, while `𝔾_{P₀}(id) = 0`; the conclusions `𝔾_{n,Pₙ} ⇝ 𝔾_{P₀}` and
`𝔾_{Pₙ} ⇝ 𝔾_{P₀}` fail. The missing hypothesis is convergence of the covariance functions
(which follows from (2.8.5) when `𝓕` contains a constant). The library's §2.8.3 results
(`EmpiricalProcess.Donsker.UniformInP`) assume that convergence explicitly and are unaffected.

## Deviations from the book

* Problem 2.8.1 uses the book's covering numbers `N(ε, 𝓕, ρ_{Pₙ})`, with centres anywhere. Here
  the nets lie inside `𝓕` (internal covering numbers). For semimetrics the two kinds of covering
  numbers satisfy `N(ε) ≤ N_int(ε) ≤ N(ε/2)`, so the statements are equivalent; that comparison
  is not formalized here. With internal nets no semimetric axiom is needed, and `dₙ`, `d₀` are
  arbitrary real functions.
* The third equivalent condition ("for infinitely many `n`") is an addition: a single large `n`
  with a finite net suffices for total boundedness for `ρ_{P₀}`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### Problem 2.8.1 -/

section Problem281

variable {α : Type*} {𝓕 : Set α} {d : ℕ → α → α → ℝ} {d₀ : α → α → ℝ}

/-- **Problem 2.8.1** (p. 265), for arbitrary functions `dₙ, d₀ : α → α → ℝ` with `dₙ → d₀`
uniformly on `𝓕 × 𝓕`. The following are equivalent:
(1) `𝓕` is totally bounded for `d₀` (finite `ε`-nets inside `𝓕` for every `ε > 0`);
(2) for every `ε > 0` there are `K` and `N` such that `N_int(ε, 𝓕, dₙ) ≤ K` for every `n ≥ N`
(the book's `sup_{n ≥ N} N(ε, 𝓕, ρ_{Pₙ}) < ∞`);
(3) for every `ε > 0` there is a finite `ε`-net of `𝓕` for `dₙ` for infinitely many `n`.
The nets lie inside `𝓕` (internal covering numbers); see the module docstring. -/
theorem tfae_totallyBounded_of_tendsto_uniformly
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, |d n f g - d₀ f g| < ε) :
    [∀ ε : ℝ, 0 < ε → ∃ S : Finset α, (S : Set α) ⊆ 𝓕 ∧ ∀ f ∈ 𝓕, ∃ g ∈ S, d₀ f g < ε,
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ n in atTop, ∃ S : Finset α, (S : Set α) ⊆ 𝓕 ∧
        S.card ≤ K ∧ ∀ f ∈ 𝓕, ∃ g ∈ S, d n f g < ε,
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ S : Finset α, (S : Set α) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, d n f g < ε].TFAE := by
  tfae_have 1 → 2 := by
    intro h ε hε
    obtain ⟨S, hS, hSf⟩ := h (ε / 2) (half_pos hε)
    refine ⟨S.card, (hd (ε / 2) (half_pos hε)).mono fun n hn =>
      ⟨S, hS, le_rfl, fun f hf => ?_⟩⟩
    obtain ⟨g, hgS, hg⟩ := hSf f hf
    refine ⟨g, hgS, ?_⟩
    have := hn f hf g (hS hgS)
    rw [abs_lt] at this
    linarith
  tfae_have 2 → 3 := by
    intro h ε hε
    obtain ⟨K, hK⟩ := h ε hε
    exact (hK.mono fun n ⟨S, hS, _, hSf⟩ => ⟨S, hS, hSf⟩).frequently
  tfae_have 3 → 1 := by
    intro h ε hε
    obtain ⟨n, ⟨S, hS, hSf⟩, hn⟩ :=
      ((h (ε / 2) (half_pos hε)).and_eventually (hd (ε / 2) (half_pos hε))).exists
    refine ⟨S, hS, fun f hf => ?_⟩
    obtain ⟨g, hgS, hg⟩ := hSf f hf
    refine ⟨g, hgS, ?_⟩
    have := hn f hf g (hS hgS)
    rw [abs_lt] at this
    linarith
  tfae_finish

/-- **Problem 2.8.1** (p. 265) for the standard-deviation semimetrics
`ρ_P(f, g) = (Var_P(f − g))^{1/2}`: if `ρ_{Pₙ} → ρ_{P₀}` uniformly on `𝓕 × 𝓕` (display (2.8.5)),
then `𝓕` is totally bounded for `ρ_{P₀}` if and only if for every `ε > 0` the internal
`ε`-covering numbers of `𝓕` for `ρ_{Pₙ}` are bounded for all large `n`. -/
theorem tfae_totallyBounded_sd_of_tendsto_uniformly {𝒳 : Type*} [MeasurableSpace 𝒳]
    {𝓕 : Set (𝒳 → ℝ)} {P : ℕ → Measure 𝒳} {P₀ : Measure 𝒳}
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ 𝓕, ∀ g ∈ 𝓕,
      |√Var[f - g; P n] - √Var[f - g; P₀]| < ε) :
    [∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, √Var[f - g; P₀] < ε,
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ n in atTop, ∃ S : Finset (𝒳 → ℝ),
        (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧ S.card ≤ K ∧ ∀ f ∈ 𝓕, ∃ g ∈ S, √Var[f - g; P n] < ε,
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, √Var[f - g; P n] < ε].TFAE :=
  tfae_totallyBounded_of_tendsto_uniformly (d := fun n f g => √Var[f - g; P n])
    (d₀ := fun f g => √Var[f - g; P₀]) hd

end Problem281

/-! ### Standard-deviation and variance forms of (2.8.5) -/

section SqrtForm

/-- `|√a − √b| ≤ √|a − b|` for `a, b ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |√a - √b| ≤ √|a - b| := by
  wlog hba : b ≤ a generalizing a b
  · have := this hb ha (le_of_not_ge hba)
    rwa [abs_sub_comm, abs_sub_comm b a] at this
  have hsq : √a ≤ √(a - b) + √b := by
    have h1 : a ≤ (√(a - b) + √b) ^ 2 := by
      have h2 := Real.sq_sqrt (sub_nonneg.2 hba)
      have h3 := Real.sq_sqrt hb
      nlinarith [Real.sqrt_nonneg (a - b), Real.sqrt_nonneg b]
    calc √a ≤ √((√(a - b) + √b) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √(a - b) + √b := Real.sqrt_sq (by positivity)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hba)), abs_of_nonneg (sub_nonneg.2 hba)]
  linarith

/-- `|a − b| ≤ |√a − √b| (2√M + |√a − √b|)` for `a, b ≥ 0` and `b ≤ M`. -/
theorem abs_sub_le_of_abs_sqrt_sub_sqrt {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbM : b ≤ M) :
    |a - b| ≤ |√a - √b| * (2 * √M + |√a - √b|) := by
  have hab : a - b = (√a - √b) * (√a + √b) := by
    rw [show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring, Real.sq_sqrt ha,
      Real.sq_sqrt hb]
  rw [hab, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity)]
  have h1 : √b ≤ √M := Real.sqrt_le_sqrt hbM
  have h2 : √a ≤ √b + |√a - √b| := by
    have := le_abs_self (√a - √b)
    linarith
  linarith

/-- **Uniform convergence of square roots.** For nonnegative `aₙ, a₀` on a set `S` with
`a₀ ≤ M` on `S`, `√aₙ → √a₀` uniformly on `S` if and only if `aₙ → a₀` uniformly on `S`.
The direction "if" holds without the bound `M`. -/
theorem tendsto_sqrt_uniformly_iff {β : Type*} {S : Set β} {a : ℕ → β → ℝ} {a₀ : β → ℝ}
    (ha : ∀ n x, 0 ≤ a n x) (ha₀ : ∀ x, 0 ≤ a₀ x) {M : ℝ} (hM : ∀ x ∈ S, a₀ x ≤ M) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ S, |√(a n x) - √(a₀ x)| < ε) ↔
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ S, |a n x - a₀ x| < ε) := by
  constructor
  · intro h ε hε
    set C : ℝ := 2 * √M + 1 with hC
    have hC0 : 0 < C := by positivity
    set η : ℝ := min 1 (ε / C) with hη
    have hη0 : 0 < η := lt_min one_pos (div_pos hε hC0)
    refine (h η hη0).mono fun n hn x hx => ?_
    have hd := hn x hx
    have h1 := abs_sub_le_of_abs_sqrt_sub_sqrt (ha n x) (ha₀ x) (hM x hx)
    have h2 : |√(a n x) - √(a₀ x)| < 1 := hd.trans_le (min_le_left _ _)
    have h3 : η * C ≤ ε := by
      calc η * C ≤ ε / C * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0.le
        _ = ε := div_mul_cancel₀ ε hC0.ne'
    calc |a n x - a₀ x| ≤ |√(a n x) - √(a₀ x)| * (2 * √M + |√(a n x) - √(a₀ x)|) := h1
      _ ≤ |√(a n x) - √(a₀ x)| * C := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [hC]
          linarith
      _ < η * C := mul_lt_mul_of_pos_right hd hC0
      _ ≤ ε := h3
  · intro h ε hε
    refine (h (ε ^ 2) (by positivity)).mono fun n hn x hx => ?_
    calc |√(a n x) - √(a₀ x)| ≤ √|a n x - a₀ x| :=
          abs_sqrt_sub_sqrt_le_sqrt_abs_sub (ha n x) (ha₀ x)
      _ < √(ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) (hn x hx)
      _ = ε := Real.sqrt_sq hε.le

/-- **The standard-deviation and variance forms of (2.8.5)** (p. 264): if
`Var_{P₀}(f − g) ≤ M` for all `f, g ∈ 𝓕`, then
`sup_{f,g} |ρ_{Pₙ}(f, g) − ρ_{P₀}(f, g)| → 0` if and only if
`sup_{f,g} |Var_{Pₙ}(f − g) − Var_{P₀}(f − g)| → 0`. The bound holds when `𝓕` is totally
bounded for `ρ_{P₀}`. -/
theorem tendsto_sd_uniformly_iff_variance {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)}
    {P : ℕ → Measure 𝒳} {P₀ : Measure 𝒳} {M : ℝ}
    (hM : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, Var[f - g; P₀] ≤ M) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ 𝓕, ∀ g ∈ 𝓕,
      |√Var[f - g; P n] - √Var[f - g; P₀]| < ε) ↔
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ 𝓕, ∀ g ∈ 𝓕,
        |Var[f - g; P n] - Var[f - g; P₀]| < ε) := by
  have key := tendsto_sqrt_uniformly_iff (S := 𝓕 ×ˢ 𝓕)
    (a := fun n x => Var[x.1 - x.2; P n]) (a₀ := fun x => Var[x.1 - x.2; P₀])
    (fun _ _ => variance_nonneg _ _) (fun _ => variance_nonneg _ _)
    (fun x hx => hM x.1 hx.1 x.2 hx.2)
  constructor
  · intro h ε hε
    refine (key.1 (fun ε hε => (h ε hε).mono fun n hn x hx => hn x.1 hx.1 x.2 hx.2) ε hε).mono
      fun n hn f hf g hg => hn (f, g) ⟨hf, hg⟩
  · intro h ε hε
    refine (key.2 (fun ε hε => (h ε hε).mono fun n hn x hx => hn x.1 hx.1 x.2 hx.2) ε hε).mono
      fun n hn f hf g hg => hn (f, g) ⟨hf, hg⟩

end SqrtForm

/-! ### Covariances from the semimetrics -/

section Covariance

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Convergence of the covariance functions from pointwise convergence of `ρ_{Pₙ}`**
(p. 264), when `𝓕` contains a constant function `c`: then `ρ_P(f, c) = σ_P(f)`, and the
covariance is recovered by polarization,
`cov_P(f, g) = (Var_P f + Var_P g − Var_P(f − g)) / 2`. The members are in `L₂(Pₙ)` and
`L₂(P₀)`. Without a constant in `𝓕` the conclusion can fail
(`not_tendsto_covariance_of_sd_counterexample`). The hypotheses hold trivially for a constant
sequence `Pₙ = P₀` and any class of `L₂(P₀)` functions containing a constant; an example with
`Pₙ ≠ P₀` is not formalized. -/
theorem tendsto_covariance_of_tendsto_sd {P : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure 𝒳} [IsProbabilityMeasure P₀] {𝓕 : Set (𝒳 → ℝ)} {c : ℝ}
    (hc : (fun _ => c) ∈ 𝓕) (hF : ∀ f ∈ 𝓕, (∀ n, MemLp f 2 (P n)) ∧ MemLp f 2 P₀)
    (hd : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕,
      Tendsto (fun n => √Var[f - g; P n]) atTop (𝓝 √Var[f - g; P₀])) :
    ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, Tendsto (fun n => cov[f, g; P n]) atTop (𝓝 cov[f, g; P₀]) := by
  have hvar : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕,
      Tendsto (fun n => Var[f - g; P n]) atTop (𝓝 Var[f - g; P₀]) := by
    intro f hf g hg
    have := (hd f hf g hg).pow 2
    simp only [Real.sq_sqrt (variance_nonneg _ _)] at this
    exact this
  have hvar1 : ∀ f ∈ 𝓕, Tendsto (fun n => Var[f; P n]) atTop (𝓝 Var[f; P₀]) := by
    intro f hf
    have h := hvar f hf _ hc
    have e : ∀ Q : Measure 𝒳, [IsProbabilityMeasure Q] → MemLp f 2 Q →
        Var[f - fun _ => c; Q] = Var[f; Q] := fun Q _ hfQ =>
      variance_sub_const hfQ.aestronglyMeasurable c
    simp only [e _ ((hF f hf).1 _), e _ (hF f hf).2] at h
    exact h
  intro f hf g hg
  have hpol : ∀ Q : Measure 𝒳, [IsProbabilityMeasure Q] → MemLp f 2 Q → MemLp g 2 Q →
      cov[f, g; Q] = (Var[f; Q] + Var[g; Q] - Var[f - g; Q]) / 2 := by
    intro Q _ hfQ hgQ
    rw [variance_sub hfQ hgQ]
    ring
  simp only [hpol _ ((hF f hf).1 _) ((hF g hg).1 _), hpol _ (hF f hf).2 (hF g hg).2]
  exact (((hvar1 f hf).add (hvar1 g hg)).sub (hvar f hf g hg)).div_const 2

/-- **The remark on p. 264 fails without a constant in `𝓕`.** On `𝒳 = ℝ` with `𝓕 = {id}`,
`Pₙ = N(0, 1)` for every `n` and `P₀ = N(0, 0)` (the point mass at `0`): the semimetrics agree,
`ρ_{Pₙ}(f, g) = ρ_{P₀}(f, g) = 0` for all `f, g ∈ 𝓕`, so (2.8.5) holds, but the covariance
`cov_{Pₙ}(id, id) = 1` does not converge to `cov_{P₀}(id, id) = 0`. -/
theorem not_tendsto_covariance_of_sd_counterexample :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ _n : ℕ in atTop, ∀ f ∈ ({id} : Set (ℝ → ℝ)),
      ∀ g ∈ ({id} : Set (ℝ → ℝ)),
        |√Var[f - g; gaussianReal 0 1] - √Var[f - g; gaussianReal 0 0]| < ε) ∧
      ¬ Tendsto (fun _ : ℕ => cov[id, id; gaussianReal 0 1]) atTop
        (𝓝 cov[(id : ℝ → ℝ), id; gaussianReal 0 0]) := by
  refine ⟨fun ε hε => Eventually.of_forall fun _ f hf g hg => ?_, ?_⟩
  · rw [Set.mem_singleton_iff.1 hf, Set.mem_singleton_iff.1 hg, sub_self, variance_zero,
      variance_zero, sub_self, abs_zero]
    exact hε
  · rw [tendsto_const_nhds_iff, covariance_self measurable_id.aemeasurable,
      covariance_self measurable_id.aemeasurable, variance_id_gaussianReal,
      variance_id_gaussianReal]
    norm_num

/-- **The empirical process of the counterexample has variance one** (§2.8.3): for `n ≥ 1`
i.i.d. `N(0, 1)` observations, `𝔾_{n,Pₙ}(id) = n^{-1/2} ∑ᵢ Xᵢ` has variance `1` (and law
`N(0, 1)`, not formalized), so it cannot converge to `𝔾_{P₀}(id) = 0` for `P₀ = δ₀`, although
(2.8.5) holds (`not_tendsto_covariance_of_sd_counterexample`). -/
theorem variance_empProc_id_gaussianReal {n : ℕ} (hn : n ≠ 0) :
    Var[fun y : Fin n → ℝ => empProc (gaussianReal 0 1) id y;
      Measure.pi fun _ => gaussianReal 0 1] = 1 := by
  have hfun : (fun y : Fin n → ℝ => empProc (gaussianReal 0 1) id y) =
      fun y => (Real.sqrt n)⁻¹ * (∑ i : Fin n, fun y : Fin n → ℝ => y i) y := by
    funext y
    simp [empProc, integral_id_gaussianReal, Finset.sum_apply]
  have hmem : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ => y i) 2
      (Measure.pi fun _ => gaussianReal 0 1) := fun i =>
    (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
  have hind := iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (X := fun _ => (id : ℝ → ℝ)) fun _ => measurable_id.aemeasurable
  have hvar : ∀ i : Fin n,
      Var[fun y : Fin n → ℝ => y i; Measure.pi fun _ => gaussianReal 0 1] = 1 := fun i => by
    have h := variance_map (X := (id : ℝ → ℝ)) (μ := Measure.pi fun _ => gaussianReal 0 1)
      (Y := fun y : Fin n → ℝ => y i) measurable_id.aemeasurable
      (measurable_pi_apply i).aemeasurable
    rw [(measurePreserving_eval _ i).map_eq, variance_id_gaussianReal] at h
    rw [show (fun y : Fin n → ℝ => y i) = id ∘ fun y : Fin n → ℝ => y i from rfl, ← h]
    simp
  rw [hfun, variance_const_mul, IndepFun.variance_sum (fun i _ => hmem i)
    (fun i _ j _ hij => hind.indepFun hij)]
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn)

end Covariance

end EmpiricalProcess
