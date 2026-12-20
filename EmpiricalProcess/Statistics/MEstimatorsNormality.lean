/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimators
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Probability.ConverseCLT

/-!
# Asymptotic normality of i.i.d. M-estimators through a Donsker class (Theorem 3.2.20)

van der Vaart and Wellner (2023), §3.2.4.1 "I.i.d. observations" (pp. 410–411): the stochastic
differentiability condition (3.2.19) and Theorem 3.2.20.

## Setting and encodings

* Observations: the canonical i.i.d. sequence `(𝒳^∞, P^∞)` (`canonLaw`, `canonSample`), on
  which the library's Donsker predicates `IsDonsker` and `IsDonskerL2` are stated. Estimators
  and the sequences `θ̃ₙ` are arbitrary maps `ℕ → 𝒳^∞ → E`; no measurability is assumed.
* Parameter space: a real inner product space `E`; `(θ − θ₀)'ṁ` is `⟪θ − θ₀, ṁ(x)⟫` for a
  vector-valued `ṁ : 𝒳 → E`. For the asymptotic normality statement `E` is finite-dimensional.
* `linDiff m ṁ θ₀ θ = m_θ − m_θ₀ − (θ − θ₀)'ṁ` and `linQuot m ṁ θ₀ θ = linDiff/‖θ − θ₀‖`; the
  book's class `{linQuot θ : ‖θ − θ₀‖ < δ}` is `linQuotClass`, **without** the point `θ = θ₀`,
  where the book's quotient is `0/0` (the library's convention would make it the zero
  function). Excluding it makes the Donsker hypothesis weaker.
* (3.2.19) is proved in the stronger form `𝔾ₙ(m_θ̃ₙ − m_θ₀) − (θ̃ₙ − θ₀)'𝔾ₙṁ = o*_P(‖θ̃ₙ − θ₀‖)`,
  which the book's proof gives; the book's displayed rate `‖θ̃ₙ − θ₀‖ + √n‖θ̃ₙ − θ₀‖² + n^{-1/2}`
  is larger.
* The vector empirical process `𝔾ₙṁ = n^{-1/2} ∑ (ṁ(Xᵢ) − Pṁ)` is `empProcVec` (Bochner integral).

## Main results

* `measure_lt_abs_empProc_le`, `canonLaw_lt_abs_empProc_le`: Chebyshev's inequality
  `P*(|𝔾ₙ g| > x) ≤ P g²/x²` on `(𝒳ⁿ, Pⁿ)` and on `(𝒳^∞, P^∞)`.
* `littleO_empProc_linDiff`: **(3.2.19) from asymptotic `L₂(P)`-equicontinuity** of `𝔾ₙ` on
  `linQuotClass` and `P(linDiff θ)² = o(‖θ − θ₀‖²)`; `littleO_empProc_linDiff_of_isDonskerL2`
  and `littleO_empProc_linDiff_of_isDonsker`: **Theorem 3.2.20, first assertion**, for the
  library's `L₂(P)` Donsker predicate and for the book's predicate.
* `tendstoZero_sqrt_mul_sub_add_of_isDonsker`: **Theorem 3.2.20, second assertion**
  (`√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ + o*_P(1)`), through Theorem 3.2.16
  (`MEstimators.tendstoZero_linearization`); `…_of_isDonskerL2` for the `L₂(P)` predicate.

## Hypotheses compared with the book

* The book's proof goes through weak convergence of `Zₙ(θ) = 𝔾ₙ linQuot θ` in `ℓ^∞(Θ_δ)`,
  Slutsky's lemma and the continuous mapping theorem at a continuity point. Here the asymptotic
  `L₂(P)`-equicontinuity of a Donsker class is used directly, together with Chebyshev's
  inequality at one anchor point of small `L₂(P)` norm; this avoids the extension of `Zₙ` to
  `θ₀`.
* For the book's predicate `IsDonsker`, the members `m_θ` (`‖θ − θ₀‖ < δ`) and `ṁ` are assumed
  measurable (used for the central limit theorem behind `IsDonsker.equicontinuous_of_variance_lt`
  and for `IsDonsker.memLp_two`).
* Second assertion: as in Theorem 3.2.16 (`MEstimators.lean`), twice continuous
  differentiability is replaced by the two-term expansion (the footnote on p. 410), `V` is
  symmetric and coercive with a right inverse `V⁻¹`, and near-maximization is
  `P*(∃ θ ∈ Θ, ℙₙ m_θ̂ₙ + η/n < ℙₙ m_θ) → 0` for every `η > 0`. The functions `m_θ` are assumed
  `P`-integrable (so that `P m_θ` is defined) and `ṁ ∈ L₂(P)` (needed for `𝔾ₙṁ = O_P(1)`, which
  the book uses implicitly); `θ̂ₙ` is assumed consistent, as in the book's hypothesis
  `θ̂ₙ = θ₀ + o*_P(1)`.
-/

namespace EmpiricalProcess.MEstimators

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-! ### Chebyshev's inequality for the empirical process -/

section Chebyshev

/-- **Chebyshev's inequality for `𝔾ₙ`** on `(𝒳ⁿ, Pⁿ)`: `Pⁿ(|𝔾ₙ g| > x) ≤ P g²/x²` for
`g ∈ L₂(P)` (from `E(𝔾ₙ g)² ≤ P g²`, `integral_empProc_sq_le`). -/
theorem measure_lt_abs_empProc_le {g : 𝒳 → ℝ} (hg : MemLp g 2 P) (n : ℕ) {x : ℝ}
    (hx : 0 < x) :
    Measure.pi (fun _ : Fin n => P) {y | x < |empProc P g y|} ≤
      ENNReal.ofReal ((∫ z, g z ^ 2 ∂P) / x ^ 2) := by
  set μ := Measure.pi (fun _ : Fin n => P)
  have hm : AEMeasurable (fun y => ENNReal.ofReal (empProc P g y ^ 2)) μ :=
    ((memLp_empProc_two hg n).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
  have hsub : {y : Fin n → 𝒳 | x < |empProc P g y|} ⊆
      {y : Fin n → 𝒳 | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (empProc P g y ^ 2)} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (empProc P g y)]
    exact pow_le_pow_left₀ hx.le hy.le 2
  have hM := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (x ^ 2))
  have hx2 : 0 < x ^ 2 := by positivity
  have hle : ENNReal.ofReal (x ^ 2) *
      μ {y : Fin n → 𝒳 | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (empProc P g y ^ 2)} ≤
        ENNReal.ofReal (∫ z, g z ^ 2 ∂P) :=
    hM.trans (lintegral_ofReal_empProc_sq_le hg n)
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.ofReal_div_of_pos hx2, ENNReal.le_div_iff_mul_le (Or.inl
    (ENNReal.ofReal_pos.2 hx2).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hle

/-- **Chebyshev's inequality for `𝔾ₙ`** on the canonical space `(𝒳^∞, P^∞)`. -/
theorem canonLaw_lt_abs_empProc_le {g : 𝒳 → ℝ} (hg : MemLp g 2 P) (n : ℕ) {x : ℝ}
    (hx : 0 < x) :
    canonLaw P {ω | x < |empProc P g (fun i : Fin n => canonSample i ω)|} ≤
      ENNReal.ofReal ((∫ z, g z ^ 2 ∂P) / x ^ 2) := by
  have h := measure_sample_preimage_le (canonLaw P) canonSample measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) n
    {y : Fin n → 𝒳 | x < |empProc P g y|}
  rw [map_canonSample] at h
  exact h.trans (measure_lt_abs_empProc_le hg n hx)

end Chebyshev

/-! ### Order symbols: two elementary facts -/

section OrderFacts

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- `o*_P(aₙ)` is preserved when the rate is enlarged. -/
theorem LittleOOuterProb.mono_rate {X a b : ∀ n, Ω n → ℝ} (h : LittleOOuterProb μ X a)
    (hab : ∀ n ω, a n ω ≤ b n ω) : LittleOOuterProb μ X b := by
  intro η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h η hη)
    (fun _ => zero_le) fun n => measure_mono fun ω (hω : η * b n ω < |X n ω|) => ?_
  show η * a n ω < |X n ω|
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hab n ω) hη.le) hω

/-- `o*_P(aₙ)` depends only on the values for large `n`. -/
theorem LittleOOuterProb.congr_eventually {X Y a : ∀ n, Ω n → ℝ}
    (h : LittleOOuterProb μ X a) (hXY : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) :
    LittleOOuterProb μ Y a := by
  intro η hη
  refine (h η hη).congr' ?_
  filter_upwards [hXY] with n hn
  simp_rw [hn]

/-- Convergence to zero in outer probability depends only on the values for large `n`. -/
theorem TendstoZeroOuterProb.congr_eventually {X Y : ∀ n, Ω n → ℝ}
    (h : TendstoZeroOuterProb μ X) (hXY : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) :
    TendstoZeroOuterProb μ Y := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hXY] with n hn
  simp_rw [hn]

/-- **A Chebyshev-type bound gives `O*_P(1)`**: if `P*(|Xₙ| > K) ≤ B/K²` for every `K > 0` and
all large `n`, then `Xₙ = O*_P(1)`. -/
theorem boundedOuterProb_of_le_div_sq {X : ∀ n, Ω n → ℝ} {B : ℝ}
    (h : ∀ᶠ n in atTop, ∀ K : ℝ, 0 < K → μ n {ω | K < |X n ω|} ≤ ENNReal.ofReal (B / K ^ 2)) :
    BoundedOuterProb μ X := by
  intro ε hε
  set K : ℝ := Real.sqrt (|B| / ε) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, h.mono fun n hn => (hn K hK0).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hK2 : |B| / ε < K ^ 2 := by
    have h1 : Real.sqrt (|B| / ε) < K := by rw [hK]; linarith
    have h2 := (Real.sqrt_lt' hK0).1 h1
    exact h2
  rw [div_le_iff₀ (by positivity)]
  have : |B| < ε * K ^ 2 := by
    rw [div_lt_iff₀ hε] at hK2; linarith
  linarith [le_abs_self B]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Norms from coordinates**: if `⟪bᵢ, Zₙ⟫ = O*_P(1)` for every vector of an orthonormal basis
`b` of a finite-dimensional space, then `‖Zₙ‖ = O*_P(1)`. -/
theorem boundedOuterProb_norm_of_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {Z : ∀ n, Ω n → E} (h : ∀ i, BoundedOuterProb μ fun n ω => ⟪b i, Z n ω⟫) :
    BoundedOuterProb μ fun n ω => ‖Z n ω‖ := by
  classical
  intro ε hε
  set c : ℝ := Fintype.card ι + 1 with hc
  have hc0 : 0 < c := by positivity
  choose K hK using fun i => h i (ε / c) (div_pos hε hc0)
  refine ⟨∑ i, max (K i) 0, ?_⟩
  filter_upwards [Filter.eventually_all.2 hK] with n hn
  have hsub : {ω | ∑ i, max (K i) 0 < |‖Z n ω‖|} ⊆ ⋃ i, {ω | K i < |⟪b i, Z n ω⟫|} := by
    intro ω hω
    simp only [mem_ofPred_eq, abs_norm] at hω
    by_contra hne
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hne
    have hnorm : ‖Z n ω‖ ≤ ∑ i, |⟪b i, Z n ω⟫| := by
      conv_lhs => rw [← b.sum_repr' (Z n ω)]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
    have : ∑ i, |⟪b i, Z n ω⟫| ≤ ∑ i, max (K i) 0 :=
      Finset.sum_le_sum fun i _ => (hne i).trans (le_max_left _ _)
    linarith
  calc μ n {ω | ∑ i, max (K i) 0 < |‖Z n ω‖|}
      ≤ ∑ i, μ n {ω | K i < |⟪b i, Z n ω⟫|} := (measure_mono hsub).trans
        (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : ι, ENNReal.ofReal (ε / c) := Finset.sum_le_sum fun i _ => hn i
    _ = ENNReal.ofReal (Fintype.card ι * (ε / c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul
          (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ hc0, hc]
        nlinarith

end OrderFacts

/-! ### The stochastic differentiability condition (3.2.19) -/

section LinDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linearization remainder `m_θ − m_θ₀ − (θ − θ₀)'ṁ` of §3.2.4.1 (p. 410). -/
def linDiff (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) (θ0 θ : E) : 𝒳 → ℝ :=
  fun x => m θ x - m θ0 x - ⟪θ - θ0, mdot x⟫

/-- The normalized remainder `(m_θ − m_θ₀ − (θ − θ₀)'ṁ)/‖θ − θ₀‖` of Theorem 3.2.20 (p. 410). -/
noncomputable def linQuot (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) (θ0 θ : E) : 𝒳 → ℝ :=
  fun x => linDiff m mdot θ0 θ x / ‖θ - θ0‖

/-- The class `{(m_θ − m_θ₀ − (θ − θ₀)'ṁ)/‖θ − θ₀‖ : 0 < ‖θ − θ₀‖ < δ}` of Theorem 3.2.20
(p. 410). The book writes `‖θ − θ₀‖ < δ`; its quotient is undefined at `θ = θ₀`, which is
excluded here. -/
noncomputable def linQuotClass (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) (θ0 : E) (δ : ℝ) : Set (𝒳 → ℝ) :=
  linQuot m mdot θ0 '' {θ | 0 < ‖θ - θ0‖ ∧ ‖θ - θ0‖ < δ}

omit [MeasurableSpace 𝒳] in
theorem linDiff_self (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) (θ0 : E) : linDiff m mdot θ0 θ0 = 0 := by
  funext x
  simp [linDiff]

omit [MeasurableSpace 𝒳] in
theorem linDiff_eq_mul_linQuot (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) {θ0 θ : E}
    (h : 0 < ‖θ - θ0‖) :
    linDiff m mdot θ0 θ = fun x => ‖θ - θ0‖ * linQuot m mdot θ0 θ x := by
  funext x
  simp only [linQuot]
  field_simp

omit [IsProbabilityMeasure P] in
theorem integral_linQuot_sq (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) (θ0 θ : E) :
    ∫ x, linQuot m mdot θ0 θ x ^ 2 ∂P = (∫ x, linDiff m mdot θ0 θ x ^ 2 ∂P) / ‖θ - θ0‖ ^ 2 := by
  simp only [linQuot, div_pow]
  exact integral_div _ _

/-- **(3.2.19) from asymptotic `L₂(P)`-equicontinuity** (the core of Theorem 3.2.20, p. 410).
Let `𝔾ₙ` be asymptotically `L₂(P)`-equicontinuous in outer probability on the class
`linQuotClass m ṁ θ₀ δ` (`δ > 0`) of `L₂(P)` functions, and let
`P(m_θ − m_θ₀ − (θ − θ₀)'ṁ)² = o(‖θ − θ₀‖²)`. Then for every `θ̃ₙ = θ₀ + o*_P(1)`,
`𝔾ₙ(m_θ̃ₙ − m_θ₀ − (θ̃ₙ − θ₀)'ṁ) = o*_P(‖θ̃ₙ − θ₀‖)`.

The equicontinuity hypothesis is the third clause of `IsDonskerL2`; for the book's predicate
`IsDonsker` it follows from `IsDonsker.equicontinuous_of_variance_lt`
(`littleO_empProc_linDiff_of_isDonsker`). Proof: on `{0 < ‖θ̃ₙ − θ₀‖ < ρ}` compare
`𝔾ₙ linQuot θ̃ₙ` with `𝔾ₙ linQuot θ₁` for one fixed `θ₁` in the `ρ`-ball, using
equicontinuity for the difference and Chebyshev's inequality for `𝔾ₙ linQuot θ₁`; for small `ρ`
both quotients have small `L₂(P)` norm. -/
theorem littleO_empProc_linDiff (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) (θ0 : E) {δ : ℝ}
    (hδ : 0 < δ) (h2 : ∀ f ∈ linQuotClass m mdot θ0 δ, MemLp f 2 P)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ, ‖θ - θ0‖ < ρ →
      ∫ x, linDiff m mdot θ0 θ x ^ 2 ∂P ≤ ε * ‖θ - θ0‖ ^ 2)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ linQuotClass m mdot θ0 δ, ∃ g ∈ linQuotClass m mdot θ0 δ,
        eLpNorm (f - g) 2 P < ENNReal.ofReal τ ∧
          x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η)
    (θt : ℕ → (ℕ → 𝒳) → E)
    (hθt : TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω => ‖θt n ω - θ0‖) :
    LittleOOuterProb (fun _ => canonLaw P)
      (fun n ω => empProc P (linDiff m mdot θ0 (θt n ω)) (fun i : Fin n => canonSample i ω))
      (fun n ω => ‖θt n ω - θ0‖) := by
  intro η hη
  refine tendsto_of_forall_eventually_le fun e he => ?_
  have he3 : 0 < e / 3 := by positivity
  obtain ⟨τ, hτ, hA⟩ := haec (η / 2) (by positivity) (ENNReal.ofReal (e / 3))
    (ENNReal.ofReal_pos.2 he3)
  set κ : ℝ := min ((τ / 2) ^ 2) (e / 3 * (η / 2) ^ 2) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  obtain ⟨ρ, hρ, hsm⟩ := hsmall (κ / 2) (by positivity)
  set ρ' : ℝ := min ρ δ with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ hδ
  have hB := eventually_le_ofReal_of_tendsto (hθt (ρ' / 2) (by positivity)) he3
  have hQ : ∀ θ, 0 < ‖θ - θ0‖ → ‖θ - θ0‖ < ρ' →
      linQuot m mdot θ0 θ ∈ linQuotClass m mdot θ0 δ ∧ MemLp (linQuot m mdot θ0 θ) 2 P ∧
        ∫ x, linQuot m mdot θ0 θ x ^ 2 ∂P ≤ κ / 2 := by
    intro θ hpos hlt
    have hmem : linQuot m mdot θ0 θ ∈ linQuotClass m mdot θ0 δ :=
      ⟨θ, ⟨hpos, lt_of_lt_of_le hlt (min_le_right _ _)⟩, rfl⟩
    refine ⟨hmem, h2 _ hmem, ?_⟩
    rw [integral_linQuot_sq, div_le_iff₀ (by positivity)]
    exact hsm θ (lt_of_lt_of_le hlt (min_le_left _ _))
  have hnorm : ∀ θ, 0 < ‖θ - θ0‖ → ‖θ - θ0‖ < ρ' →
      eLpNorm (linQuot m mdot θ0 θ) 2 P < ENNReal.ofReal (τ / 2) := by
    intro θ hpos hlt
    obtain ⟨-, hm, hi⟩ := hQ θ hpos hlt
    refine eLpNorm_lt_of_integral_sq_lt hm (by positivity) ?_
    calc ∫ x, linQuot m mdot θ0 θ x ^ 2 ∂P ≤ κ / 2 := hi
      _ < κ := by linarith
      _ ≤ (τ / 2) ^ 2 := min_le_left _ _
  -- the main event, by cases on `‖θ̃ₙ − θ₀‖`
  have hkey : ∀ n ω, η * ‖θt n ω - θ0‖ <
      |empProc P (linDiff m mdot θ0 (θt n ω)) (fun i : Fin n => canonSample i ω)| →
      ρ' / 2 < |‖θt n ω - θ0‖| ∨ (0 < ‖θt n ω - θ0‖ ∧ ‖θt n ω - θ0‖ < ρ' ∧
        η < |empProc P (linQuot m mdot θ0 (θt n ω)) (fun i : Fin n => canonSample i ω)|) := by
    intro n ω hω
    set θ := θt n ω
    rcases (norm_nonneg (θ - θ0)).eq_or_lt with h0 | hpos
    · exfalso
      have hθ : θ = θ0 := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
      rw [hθ, linDiff_self, empProc_zero] at hω
      simp at hω
    by_cases hbig : ρ' / 2 < |‖θ - θ0‖|
    · exact Or.inl hbig
    right
    rw [abs_norm, not_lt] at hbig
    refine ⟨hpos, by linarith, ?_⟩
    rw [linDiff_eq_mul_linQuot m mdot hpos, empProc_const_mul, abs_mul, abs_norm] at hω
    rw [mul_comm] at hω
    exact lt_of_mul_lt_mul_left hω (norm_nonneg _)
  by_cases hex : ∃ θ1, 0 < ‖θ1 - θ0‖ ∧ ‖θ1 - θ0‖ < ρ'
  · obtain ⟨θ1, h1pos, h1lt⟩ := hex
    obtain ⟨h1mem, h1m, h1i⟩ := hQ θ1 h1pos h1lt
    have hC : ∀ n, canonLaw P {ω | η / 2 <
        |empProc P (linQuot m mdot θ0 θ1) (fun i : Fin n => canonSample i ω)|} ≤
          ENNReal.ofReal (e / 3) := fun n =>
      (canonLaw_lt_abs_empProc_le h1m n (by positivity)).trans (ENNReal.ofReal_le_ofReal (by
        rw [div_le_iff₀ (by positivity)]
        calc ∫ x, linQuot m mdot θ0 θ1 x ^ 2 ∂P ≤ κ / 2 := h1i
          _ ≤ κ := by linarith
          _ ≤ e / 3 * (η / 2) ^ 2 := min_le_right _ _))
    filter_upwards [hA, hB] with n hAn hBn
    set A := {ω : ℕ → 𝒳 | ∃ f ∈ linQuotClass m mdot θ0 δ, ∃ g ∈ linQuotClass m mdot θ0 δ,
        eLpNorm (f - g) 2 P < ENNReal.ofReal τ ∧
          η / 2 < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|}
    set B := {ω : ℕ → 𝒳 | ρ' / 2 < |‖θt n ω - θ0‖|}
    set C := {ω : ℕ → 𝒳 | η / 2 <
        |empProc P (linQuot m mdot θ0 θ1) (fun i : Fin n => canonSample i ω)|}
    have hsub : {ω | η * ‖θt n ω - θ0‖ <
        |empProc P (linDiff m mdot θ0 (θt n ω)) (fun i : Fin n => canonSample i ω)|} ⊆
          A ∪ B ∪ C := by
      intro ω hω
      rcases hkey n ω hω with hb | ⟨hpos, hlt, hgt⟩
      · exact Or.inl (Or.inr hb)
      by_cases hc : ω ∈ C
      · exact Or.inr hc
      refine Or.inl (Or.inl ?_)
      simp only [C, mem_ofPred_eq, not_lt] at hc
      obtain ⟨hmem, hm, -⟩ := hQ (θt n ω) hpos hlt
      refine ⟨_, hmem, _, h1mem, ?_, ?_⟩
      · calc eLpNorm (linQuot m mdot θ0 (θt n ω) - linQuot m mdot θ0 θ1) 2 P
            ≤ eLpNorm (linQuot m mdot θ0 (θt n ω)) 2 P + eLpNorm (linQuot m mdot θ0 θ1) 2 P :=
              eLpNorm_sub_le one_le_two
          _ < ENNReal.ofReal (τ / 2) + ENNReal.ofReal (τ / 2) :=
              ENNReal.add_lt_add (hnorm _ hpos hlt) (hnorm _ h1pos h1lt)
          _ = ENNReal.ofReal τ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              ring_nf
      · rw [empProc_sub (hm.integrable one_le_two) (h1m.integrable one_le_two)]
        have := abs_sub_abs_le_abs_sub
          (empProc P (linQuot m mdot θ0 (θt n ω)) (fun i : Fin n => canonSample i ω))
          (empProc P (linQuot m mdot θ0 θ1) (fun i : Fin n => canonSample i ω))
        linarith
    calc canonLaw P _ ≤ canonLaw P (A ∪ B ∪ C) := measure_mono hsub
      _ ≤ canonLaw P A + canonLaw P B + canonLaw P C :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) := by
          gcongr
          exact hC n
      _ = ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_add he3.le he3.le, ← ENNReal.ofReal_add (by positivity) he3.le]
          ring_nf
  · filter_upwards [hB] with n hBn
    refine le_trans (measure_mono fun ω hω => ?_) (hBn.trans (ENNReal.ofReal_le_ofReal
      (by linarith)))
    rcases hkey n ω hω with hb | ⟨hpos, hlt, -⟩
    · exact hb
    · exact absurd ⟨θt n ω, hpos, hlt⟩ hex

end LinDiff

/-! ### Theorem 3.2.20 -/

section Theorem3220

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 3.2.20, first assertion, `L₂(P)` Donsker form** (p. 410): if
`linQuotClass m ṁ θ₀ δ = {(m_θ − m_θ₀ − (θ − θ₀)'ṁ)/‖θ − θ₀‖ : 0 < ‖θ − θ₀‖ < δ}` satisfies the
library's `IsDonskerL2` and `P(m_θ − m_θ₀ − (θ − θ₀)'ṁ)² = o(‖θ − θ₀‖²)`, then (3.2.19) holds
for every `θ̃ₙ = θ₀ + o*_P(1)`, in the stronger form
`𝔾ₙ(m_θ̃ₙ − m_θ₀) − (θ̃ₙ − θ₀)'𝔾ₙṁ = o*_P(‖θ̃ₙ − θ₀‖)` (the remainder of the book's proof). No
measurability is assumed. -/
theorem littleO_empProc_linDiff_of_isDonskerL2 (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) (θ0 : E)
    {δ : ℝ} (hδ : 0 < δ) (hD : IsDonskerL2 P (linQuotClass m mdot θ0 δ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ, ‖θ - θ0‖ < ρ →
      ∫ x, linDiff m mdot θ0 θ x ^ 2 ∂P ≤ ε * ‖θ - θ0‖ ^ 2)
    (θt : ℕ → (ℕ → 𝒳) → E)
    (hθt : TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω => ‖θt n ω - θ0‖) :
    LittleOOuterProb (fun _ => canonLaw P)
      (fun n ω => empProc P (linDiff m mdot θ0 (θt n ω)) (fun i : Fin n => canonSample i ω))
      (fun n ω => ‖θt n ω - θ0‖) :=
  littleO_empProc_linDiff m mdot θ0 hδ hD.1 hsmall hD.2.2 θt hθt

/-- The variance is at most the squared `L₂(P)` norm: `Var_P(f) < ε` when `‖f‖_{P,2} < √ε`. -/
theorem variance_lt_of_toReal_eLpNorm_lt {f : 𝒳 → ℝ} (hf : MemLp f 2 P) {ε : ℝ}
    (h : (eLpNorm f 2 P).toReal < Real.sqrt ε) : Var[f; P] < ε := by
  have hv := variance_le_expectation_sq (μ := P) hf.aestronglyMeasurable
  have hI : (eLpNorm f 2 P).toReal = Real.sqrt (∫ x, f x ^ 2 ∂P) := by
    rw [eLpNorm_two_eq_ofReal_sqrt hf, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [hI, Real.sqrt_lt_sqrt_iff (integral_nonneg fun x => sq_nonneg (f x))] at h
  refine lt_of_le_of_lt hv ?_
  simpa only [Pi.pow_apply] using h

/-- **Theorem 3.2.20, first assertion** (p. 410), for the book's Donsker predicate: if the
class `linQuotClass m ṁ θ₀ δ` is `P`-Donsker (`IsDonsker`) and
`P(m_θ − m_θ₀ − (θ − θ₀)'ṁ)² = o(‖θ − θ₀‖²)`, then (3.2.19) holds for every
`θ̃ₙ = θ₀ + o*_P(1)`, in the stronger form `o*_P(‖θ̃ₙ − θ₀‖)`. The functions `m_θ`
(`‖θ − θ₀‖ < δ`) and `ṁ` are assumed measurable, as is implicit in the book's use of the
limiting Gaussian process; membership of the class in `L₂(P)` is then automatic
(`IsDonsker.memLp_two`). -/
theorem littleO_empProc_linDiff_of_isDonsker [MeasurableSpace E] [BorelSpace E]
    (m : E → 𝒳 → ℝ) (mdot : 𝒳 → E) (θ0 : E) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ θ, ‖θ - θ0‖ < δ → Measurable (m θ)) (hm0 : Measurable (m θ0))
    (hmdot : Measurable mdot) (hD : IsDonsker P (linQuotClass m mdot θ0 δ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ, ‖θ - θ0‖ < ρ →
      ∫ x, linDiff m mdot θ0 θ x ^ 2 ∂P ≤ ε * ‖θ - θ0‖ ^ 2)
    (θt : ℕ → (ℕ → 𝒳) → E)
    (hθt : TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω => ‖θt n ω - θ0‖) :
    LittleOOuterProb (fun _ => canonLaw P)
      (fun n ω => empProc P (linDiff m mdot θ0 (θt n ω)) (fun i : Fin n => canonSample i ω))
      (fun n ω => ‖θt n ω - θ0‖) := by
  have hFm : ∀ f ∈ linQuotClass m mdot θ0 δ, Measurable f := by
    rintro _ ⟨θ, ⟨-, hlt⟩, rfl⟩
    exact ((((hm θ hlt).sub hm0).sub
      ((continuous_const.inner continuous_id).measurable.comp hmdot)).div_const _)
  have hf2 : ∀ f ∈ linQuotClass m mdot θ0 δ, MemLp f 2 P := fun f hf =>
    hD.memLp_two hf (hFm f hf)
  refine littleO_empProc_linDiff m mdot θ0 hδ hf2 hsmall (fun x hx η hη => ?_) θt hθt
  obtain ⟨τ, hτ, hev⟩ := hD.equicontinuous_of_variance_lt hFm hf2
    (fun f g => (eLpNorm (f - g) 2 P).toReal)
    (fun ε hε => ⟨Real.sqrt ε, Real.sqrt_pos.2 hε, fun f hf g hg h =>
      variance_lt_of_toReal_eLpNorm_lt ((hf2 f hf).sub (hf2 g hg)) h⟩) x hx η hη
  refine ⟨τ, hτ, hev.mono fun n hn => le_trans (measure_mono ?_) hn⟩
  rintro ω ⟨f, hf, g, hg, h1, h2⟩
  exact ⟨f, hf, g, hg, ENNReal.toReal_lt_of_lt_ofReal h1, h2⟩

/-- The vector-valued empirical process `𝔾ₙṁ = n^{-1/2} ∑ᵢ (ṁ(yᵢ) − Pṁ)` (p. 410), with `Pṁ`
the Bochner integral. -/
noncomputable def empProcVec (P : Measure 𝒳) {n : ℕ} (g : 𝒳 → E) (y : Fin n → 𝒳) : E :=
  (Real.sqrt n)⁻¹ • ∑ i, (g (y i) - ∫ z, g z ∂P)

omit [IsProbabilityMeasure P] in
/-- `v'𝔾ₙṁ = 𝔾ₙ(v'ṁ)` for integrable `ṁ`. -/
theorem inner_empProcVec [CompleteSpace E] {g : 𝒳 → E} (hg : Integrable g P) (v : E) {n : ℕ}
    (y : Fin n → 𝒳) : ⟪v, empProcVec P g y⟫ = empProc P (fun x => ⟪v, g x⟫) y := by
  simp only [empProcVec, empProc, real_inner_smul_right, inner_sum, inner_sub_right,
    integral_inner hg]

omit [IsProbabilityMeasure P] in
/-- **The criterion of §3.2.4.1** (p. 410): with `Mₙ(θ) = ℙₙ m_θ`, `M(θ) = P m_θ`, `rₙ = √n` and
`Zₙ = 𝔾ₙṁ`, the remainder `linRem` of Theorem 3.2.16 is `𝔾ₙ(m_θ − m_θ₀ − (θ − θ₀)'ṁ)`. -/
theorem linRem_empirical_eq [CompleteSpace E] {m : E → 𝒳 → ℝ} (hint : ∀ θ, Integrable (m θ) P)
    {mdot : 𝒳 → E} (hmdot : Integrable mdot P) {n : ℕ} (y : Fin n → 𝒳) (θ0 θ : E) :
    linRem (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (fun θ => ∫ x, m θ x ∂P) θ0
        (empProcVec P mdot y) (Real.sqrt n) θ = empProc P (linDiff m mdot θ0 θ) y := by
  have hlin : linDiff m mdot θ0 θ = (m θ - m θ0) - fun x => ⟪θ - θ0, mdot x⟫ := rfl
  rw [linRem, inner_empProcVec hmdot, hlin, empProc_sub ((hint θ).sub (hint θ0))
    (hmdot.const_inner _), empProc_eq_sqrt_mul (f := m θ - m θ0)]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, integral_sub (hint θ) (hint θ0)]
  ring

/-- `√(max n 1) → ∞`: the positive normalizing sequence that agrees with `√n` for `n ≥ 1`. -/
theorem tendsto_sqrt_max_one : Tendsto (fun n : ℕ => Real.sqrt (max (n : ℝ) 1)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun _ => le_max_left _ _)
    tendsto_natCast_atTop_atTop)

/-- **Theorem 3.2.20, second assertion, from (3.2.19)** (p. 410), through Theorem 3.2.16
(`tendstoZero_linearization`). For the canonical i.i.d. sample, `Θ ⊆ E` (finite-dimensional)
with `θ₀` interior, `P`-integrable `m_θ`, `ṁ ∈ L₂(P)` and the two-term expansion
`P m_{θ₀+h} = P m_θ₀ + ½ h'Vh + o(‖h‖²)` (`V` symmetric, `h'Vh ≤ −c‖h‖²`, `V⁻¹` a right
inverse): if (3.2.19) holds for every `θ̃ₙ = θ₀ + o*_P(1)` in the form
`𝔾ₙ(m_θ̃ₙ − m_θ₀ − (θ̃ₙ − θ₀)'ṁ) = o*_P(‖θ̃ₙ − θ₀‖)`, then every consistent `θ̂ₙ ∈ Θ` with
`ℙₙ m_θ̂ₙ ≥ sup_Θ ℙₙ m_θ − o_P(n⁻¹)` satisfies `√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ + o*_P(1)`. -/
theorem tendstoZero_sqrt_mul_sub_add_of_littleO [FiniteDimensional ℝ E] (Θ : Set E) (θ0 : E)
    (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ) (hint : ∀ θ, Integrable (m θ) P) (mdot : 𝒳 → E)
    (hmdot : MemLp mdot 2 P)
    (hdiff : ∀ θt : ℕ → (ℕ → 𝒳) → E,
      TendstoZeroOuterProb (fun _ => canonLaw P) (fun n ω => ‖θt n ω - θ0‖) →
      LittleOOuterProb (fun _ => canonLaw P)
        (fun n ω => empProc P (linDiff m mdot θ0 (θt n ω)) (fun i : Fin n => canonSample i ω))
        (fun n ω => ‖θt n ω - θ0‖))
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E) (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ℕ → (ℕ → 𝒳) → E) (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω => ‖θh n ω - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => canonLaw P {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, m (θh n ω) (canonSample i ω) + η / n <
        (n : ℝ)⁻¹ * ∑ i : Fin n, m θ (canonSample i ω)}) atTop (𝓝 0)) :
    TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω =>
      ‖Real.sqrt n • (θh n ω - θ0) +
        Vinv (empProcVec P mdot (fun i : Fin n => canonSample i ω))‖ := by
  set r : ℕ → ℝ := fun n => Real.sqrt (max (n : ℝ) 1) with hrdef
  have hr : ∀ n, 0 < r n := fun n => Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hreq : ∀ n : ℕ, 1 ≤ n → r n = Real.sqrt n := fun n hn => by
    simp only [hrdef, max_eq_left (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  have hmi : Integrable mdot P := hmdot.integrable one_le_two
  set Z : ℕ → (ℕ → 𝒳) → E := fun n ω => empProcVec P mdot (fun i : Fin n => canonSample i ω)
  have hZ : BoundedOuterProb (fun _ => canonLaw P) fun n ω => ‖Z n ω‖ := by
    set b := stdOrthonormalBasis ℝ E
    refine boundedOuterProb_norm_of_inner b fun i => boundedOuterProb_of_le_div_sq
      (B := ∫ x, ⟪b i, mdot x⟫ ^ 2 ∂P) (Eventually.of_forall fun n K hK => ?_)
    simp only [Z, inner_empProcVec hmi]
    exact canonLaw_lt_abs_empProc_le (hmdot.const_inner (b i)) n hK
  have h := tendstoZero_linearization (μ := fun _ => canonLaw P) Θ θ0 hΘ
    (fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m θ (canonSample i ω)) (fun θ => ∫ x, m θ x ∂P)
    V hV hc hVneg Vinv hVinv hTaylor r hr tendsto_sqrt_max_one Z hZ ?_ θh hθhΘ hcons ?_
  · refine h.congr_eventually ?_
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    rw [hreq n hn]
  · intro θt _ hθt
    refine ((hdiff θt hθt).mono_rate fun n ω => ?_).congr_eventually ?_
    · simp only [linRate]
      have := hr n
      have : 0 ≤ r n * ‖θt n ω - θ0‖ ^ 2 := by positivity
      have : 0 ≤ (r n)⁻¹ := by positivity
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn ω
      rw [hreq n hn]
      exact (linRem_empirical_eq hint hmi _ θ0 (θt n ω)).symm
  · intro η hη
    refine (hnear η hη).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hreq n hn, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Theorem 3.2.20** (M-estimator — asymptotic normality, p. 410), for the library's `L₂(P)`
Donsker predicate. Let `X₁, X₂, …` be i.i.d. `P` (canonical space), `Θ ⊆ E` finite-dimensional
with `θ₀` interior, `m_θ ∈ L₁(P)`, `ṁ ∈ L₂(P)`. Suppose that for some `δ > 0` the class
`{(m_θ − m_θ₀ − (θ − θ₀)'ṁ)/‖θ − θ₀‖ : 0 < ‖θ − θ₀‖ < δ}` satisfies `IsDonskerL2` and
`P(m_θ − m_θ₀ − (θ − θ₀)'ṁ)² = o(‖θ − θ₀‖²)`. If `θ ↦ P m_θ` has the two-term expansion
`P m_{θ₀+h} = P m_θ₀ + ½ h'Vh + o(‖h‖²)` with `V` symmetric and negative definite
(`h'Vh ≤ −c‖h‖²`, right inverse `V⁻¹`), then every `θ̂ₙ ∈ Θ` with `θ̂ₙ = θ₀ + o*_P(1)` and
`ℙₙ m_θ̂ₙ ≥ sup_Θ ℙₙ m_θ − o_P(n⁻¹)` satisfies `√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ + o*_P(1)`. -/
theorem tendstoZero_sqrt_mul_sub_add_of_isDonskerL2 [FiniteDimensional ℝ E] (Θ : Set E)
    (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ) (hint : ∀ θ, Integrable (m θ) P)
    (mdot : 𝒳 → E) (hmdot : MemLp mdot 2 P) {δ : ℝ} (hδ : 0 < δ)
    (hD : IsDonskerL2 P (linQuotClass m mdot θ0 δ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ, ‖θ - θ0‖ < ρ →
      ∫ x, linDiff m mdot θ0 θ x ^ 2 ∂P ≤ ε * ‖θ - θ0‖ ^ 2)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E) (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ℕ → (ℕ → 𝒳) → E) (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω => ‖θh n ω - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => canonLaw P {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, m (θh n ω) (canonSample i ω) + η / n <
        (n : ℝ)⁻¹ * ∑ i : Fin n, m θ (canonSample i ω)}) atTop (𝓝 0)) :
    TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω =>
      ‖Real.sqrt n • (θh n ω - θ0) +
        Vinv (empProcVec P mdot (fun i : Fin n => canonSample i ω))‖ :=
  tendstoZero_sqrt_mul_sub_add_of_littleO Θ θ0 hΘ m hint mdot hmdot
    (littleO_empProc_linDiff_of_isDonskerL2 m mdot θ0 hδ hD hsmall) V hV hc hVneg Vinv hVinv
    hTaylor θh hθhΘ hcons hnear

/-- **Theorem 3.2.20** (M-estimator — asymptotic normality, p. 410), for the book's Donsker
predicate `IsDonsker`: as `tendstoZero_sqrt_mul_sub_add_of_isDonskerL2`, with the class
`{(m_θ − m_θ₀ − (θ − θ₀)'ṁ)/‖θ − θ₀‖ : 0 < ‖θ − θ₀‖ < δ}` `P`-Donsker, `m_θ` (`‖θ − θ₀‖ < δ`)
and `ṁ` measurable. Conclusion: `√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ + o*_P(1)`. -/
theorem tendstoZero_sqrt_mul_sub_add_of_isDonsker [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ)
    (hint : ∀ θ, Integrable (m θ) P) (mdot : 𝒳 → E) (hmdot : MemLp mdot 2 P) {δ : ℝ}
    (hδ : 0 < δ) (hm : ∀ θ, ‖θ - θ0‖ < δ → Measurable (m θ)) (hmdotm : Measurable mdot)
    (hD : IsDonsker P (linQuotClass m mdot θ0 δ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ, ‖θ - θ0‖ < ρ →
      ∫ x, linDiff m mdot θ0 θ x ^ 2 ∂P ≤ ε * ‖θ - θ0‖ ^ 2)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E) (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ℕ → (ℕ → 𝒳) → E) (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω => ‖θh n ω - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => canonLaw P {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, m (θh n ω) (canonSample i ω) + η / n <
        (n : ℝ)⁻¹ * ∑ i : Fin n, m θ (canonSample i ω)}) atTop (𝓝 0)) :
    TendstoZeroOuterProb (fun _ => canonLaw P) fun n ω =>
      ‖Real.sqrt n • (θh n ω - θ0) +
        Vinv (empProcVec P mdot (fun i : Fin n => canonSample i ω))‖ :=
  tendstoZero_sqrt_mul_sub_add_of_littleO Θ θ0 hΘ m hint mdot hmdot
    (littleO_empProc_linDiff_of_isDonsker m mdot θ0 hδ hm (hm θ0 (by simpa using hδ)) hmdotm hD
      hsmall) V hV hc hVneg Vinv hVinv hTaylor θh hθhΘ hcons hnear

end Theorem3220

end EmpiricalProcess.MEstimators
