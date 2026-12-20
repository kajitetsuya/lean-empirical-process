/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Argmax

/-!
# Cattaneo, Jansson and Nagasawa (2020): the reshaped bootstrap for cube-root M-estimators

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, and its Supplemental Material (online appendix,
pages numbered 1–26; the proofs of Theorem 1 are Lemmas A.1–A.10, pp. 1–9).

## The paper's result

`θ̂ₙ` approximately maximizes `M̂ₙ(θ) = n⁻¹ ∑ᵢ mₙ(zᵢ, θ)` over `Θ ⊆ ℝᵈ`, and
`rₙ(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) + Q₀(s)}` with `Q₀(s) = −½ s′H₀s` (display (9), p. 2210). The
nonparametric bootstrap is inconsistent because `Q̂ₙ(s) = rₙ²(M̂ₙ(θ̂ₙ + s/rₙ) − M̂ₙ(θ̂ₙ))` does not
converge to `Q₀` (p. 2207). The paper reshapes the loss (p. 2207 and p. 2210),
`m̃ₙ(z, θ) = mₙ(z, θ) − M̂ₙ(θ) − ½ (θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)`, and lets `θ̃*ₙ` approximately maximize
`M̃*ₙ(θ) = n⁻¹ ∑ᵢ m̃ₙ(z*ᵢₙ, θ)` over a bootstrap sample. Theorem 1 (p. 2210) states that under
Condition CRA (p. 2209), `H̃ₙ →_P H₀` and near maximization at rate `o_P(rₙ⁻²)`,
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) + Q₀(s)}` (display (10)), conditional weak convergence in
probability. Its proof (Section 7, pp. 2216–2217) applies the argmax continuous mapping theorem
to `G̃*ₙ + Q̃ₙ` after Lemmas A.1–A.10 verify its conditions.

## What is formalized

1. **The reshaping algebra.** `reshape`, `quadDrift`, `reshapedLoss`, `sampleMean`, `localize`.
   `sampleMean_reshapedLoss`: the bootstrap mean of `m̃ₙ` is
   `M̃*ₙ = M̂*ₙ − M̂ₙ − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (appendix p. 6, proof of Lemma A.6).
   `sampleMean_reshapedLoss_self`: `M̃ₙ(θ) = −½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (appendix p. 6, before
   Lemma A.7). `localize_reshape_sub_reshape`: `G̃*ₙ = Ĝ*ₙ` (p. 2207; appendix p. 7, proof of
   Lemma A.8). `localize_quadDrift`: `Q̃ₙ(s) = −½ s′H̃ₙs 1{θ̂ₙ + s/rₙ ∈ Θ}` (p. 2217).
   `localize_reshape`: `r²(M̃*ₙ(θ̂ₙ + s/rₙ) − M̃*ₙ(θ̂ₙ)) 1{·} = G̃*ₙ(s) + Q̃ₙ(s)`.
   `localize_le_localize_add`, `exists_lt_of_exists_localize_lt`: near maximization of `M̃*ₙ` at
   rate `rₙ⁻²` is near maximization of `G̃*ₙ + Q̃ₙ` at rate `1` (first displays of the proofs of
   (9) and (10), pp. 2216–2217).
2. **Lemma A.7** (appendix p. 6): `abs_localize_quadDrift_sub_le` (deterministic core),
   `eventually_abs_localize_quadDrift_sub_le` (along a fixed sequence) and
   `tendsto_measure_localize_quadDrift` (in outer probability, as stated).
3. **The argmax step.** `weakConv_argmax_add_drift`: process plus deterministic drift, from
   `weakConv_argmax` (van der Vaart and Wellner (2023), Theorem 3.2.2, p. 394) and
   `weakConv_of_eventually_dist_le`. Then **Theorem 1**:
   * `weakConv_estimator_argmax`: display (9);
   * `weakConv_reshapedBootstrap_argmax_of_fixedSample`: display (10) for a fixed sample
     sequence.
   The conclusion of (9), and the conclusion of (10) in the fixed-sample form below, are proved;
   the paper's `⇝_P` statement of (10) is not (see "The gap"). The inputs that the paper
   derives from Condition CRA in Lemmas A.1–A.6 and A.8–A.10 (weak convergence of `Ĝₙ` and
   `Ĝ*ₙ` in `ℓ^∞(K)`, the rates
   `rₙ(θ̂ₙ − θ₀) = O_P(1)` and `rₙ(θ̃*ₙ − θ̂ₙ) = O_P(1)`, Lemma A.2) are explicit hypotheses.
   `ArgmaxLimits.weakConv_argmax_add_drift_of_uniform` (`Statistics/ArgmaxLimits.lean`)
   generalizes `weakConv_argmax_add_drift` by dropping the boundedness of each drift `qₙ` on
   compacta, and `ArgmaxLimits.localCrit` generalizes `localize` to separate criterion and
   parameter scales (`ArgmaxLimits.localize_eq_localCrit`);
   `ArgmaxLimits.weakConv_localCrit_argmax_add_drift` is the general form of the argmax step of
   (9) (van der Vaart and Wellner (2023), Theorem 3.2.10).

## Encodings and deviations (the library's own conventions)

* `Θ` is a subset of a real normed space `E` (the paper: `ℝᵈ`), and a symmetric matrix `H` is a
  continuous bilinear form `H : E →L[ℝ] E →L[ℝ] ℝ`, with `s′Hs = H s s` and `H̃ₙ →_P H` read in
  the operator norm. Symmetry and positive definiteness of `H₀` (Condition CRA (ii)) are never
  used here; they enter the paper only through Lemmas A.6, A.8 and the uniqueness of the
  maximum, which are hypotheses.
* Processes indexed by `s ∈ E` are restricted to compact `K` as in `EmpiricalProcess.Weak.Argmax`
  (restrictions given as data, agreeing on compacta). `toLInf` turns a bounded function into an
  element of `ℓ^∞(K)` (`0` if unbounded). Near maximization and tightness are written as there.
* The rate `rₙ` is any sequence with `rₙ → ∞` (the paper: `rₙ = (nqₙ)^{1/3}`); `ε rₙ⁻²` in
  `hnear` encodes `o_P(rₙ⁻²)`.
* The conditions of the argmax theorem that the paper calls "easily verified" (p. 2216): almost
  all paths of `G₀ + Q₀` upper semicontinuous with a unique, measurable, tight maximizer, are
  hypotheses (`hpath`, `hltight`).
* Misprints in the paper: in the display defining `G̃*ₙ` on p. 2217 the last term
  `M̃*ₙ(θ̂ₙ)` should be `M̃ₙ(θ̂ₙ)` (compare p. 2207 and `localize_reshape_sub_reshape`), and in the
  paragraph of the proof of (10) beginning "Next, because `Q₀` is non-random", the condition
  "`Ĝₙ ⇝ G₀`" should read "`G̃*ₙ ⇝_P G₀`". The first misprint does not affect the argmax: the
  printed sum differs from the correct one by a constant in `s`.

## The gap: conditional weak convergence in probability

Display (10) is `⇝_P`, conditional weak convergence in probability (the paper refers to van der
Vaart and Wellner (1996), Section 2.9): `sup_{h ∈ BL₁} |E* h(rₙ(θ̃*ₙ − θ̂ₙ)) − E h(ŝ)| → 0` in outer
probability over the data. `weakConv_reshapedBootstrap_argmax_of_fixedSample` is the
fixed-sample statement: along any one sequence of data for which its hypotheses hold (in
particular almost surely, if they hold for almost every sample sequence), the conditional laws
converge. Passing to the in-probability statement needs (a) an in-probability form of the
hypotheses, conditional weak convergence of `Ĝ*ₙ` in `ℓ^∞(K)` in probability (the paper states
`hntight` and `hnear`, that is `O_P(1)` and `o_P(rₙ⁻²)`, under the joint law of data and
resampling; passing them to the conditional-in-probability form needs a Markov/Fubini step,
and since `hconv` ranges over all compact `K` the subsequence argument needs a countable
cofinal family, e.g. closed balls), and (b) the subsequence argument that every subsequence
has a further subsequence along which the hypotheses hold almost surely, which in
`ℓ^∞(K)` requires the bounded-Lipschitz characterization of weak convergence to a separable
limit (van der Vaart and Wellner (2023), §1.12) and measurability of the bounded-Lipschitz
distance as a function of the data. Neither is formalized here, so (10) is proved only in the
fixed-sample form (the conditional form is in
`EmpiricalProcess.Literature.CubeRootBootstrapConditional`). Lemmas A.1–A.3 and A.6 are
derived from Condition CRA in `EmpiricalProcess.Literature.CubeRootBootstrapCRA`, with
Pollard (1989), Theorem 4.2, as hypotheses on the model; Lemmas A.4–A.5, and display (9) with
Lemmas A.1–A.5 proved, are in `EmpiricalProcess.Literature.CubeRootBootstrapFidi`; Lemma A.8
is in `EmpiricalProcess.Literature.CubeRootBootstrapA8`. Only Lemmas A.9–A.10 remain
unformalized.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### Elements of `ℓ^∞(T)` from bounded functions -/

/-- A real function on `T` as an element of `ℓ^∞(T)` when it is bounded, and `0` otherwise
(the library's own device). -/
noncomputable def toLInf {T : Type*} (f : T → ℝ) : LInf T := by
  classical
  exact if h : BddAbove (range fun t => ‖f t‖) then ⟨f, memℓp_infty_iff.2 h⟩ else 0

theorem toLInf_apply {T : Type*} {f : T → ℝ} (h : BddAbove (range fun t => ‖f t‖)) (t : T) :
    toLInf f t = f t := by
  unfold toLInf
  split_ifs
  rfl

theorem norm_toLInf_sub_le {T : Type*} {f g : T → ℝ} (hf : BddAbove (range fun t => ‖f t‖))
    (hg : BddAbove (range fun t => ‖g t‖)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, |f t - g t| ≤ C) :
    ‖toLInf f - toLInf g‖ ≤ C := by
  refine lp.norm_le_of_forall_le hC fun t => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, toLInf_apply hf, toLInf_apply hg, Real.norm_eq_abs]
  exact h t

/-! ### The reshaped criterion -/

section Reshape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic `θ ↦ −½ (θ − θ̂)′ H̃ (θ − θ̂)`, with the matrix `H̃` encoded as a continuous
bilinear form. -/
noncomputable def quadDrift (θh : E) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) : ℝ :=
  -(1 / 2) * Ht (θ - θh) (θ - θh)

/-- The reshaping `F(θ) − M̂ₙ(θ) − ½ (θ − θ̂)′ H̃ (θ − θ̂)` of a criterion `F`. -/
noncomputable def reshape (F Mn : E → ℝ) (θh : E) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) : ℝ :=
  F θ - Mn θ + quadDrift θh Ht θ

theorem reshape_sub_reshape (F G Mn : E → ℝ) (θh : E) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) :
    reshape F Mn θh Ht θ - reshape G Mn θh Ht θ = F θ - G θ := by
  unfold reshape
  ring

theorem reshape_self (Mn : E → ℝ) (θh : E) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) :
    reshape Mn Mn θh Ht θ = quadDrift θh Ht θ := by
  unfold reshape
  ring

variable {Z : Type*}

/-- The sample mean `θ ↦ n⁻¹ ∑ᵢ m(zᵢ, θ)`. -/
noncomputable def sampleMean {n : ℕ} (m : Z → E → ℝ) (z : Fin n → Z) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, m (z i) θ

/-- The reshaped loss `m̃ₙ(z, θ) = mₙ(z, θ) − M̂ₙ(θ) − ½ (θ − θ̂)′ H̃ (θ − θ̂)`. -/
noncomputable def reshapedLoss {n : ℕ} (m : Z → E → ℝ) (z : Fin n → Z) (θh : E)
    (Ht : E →L[ℝ] E →L[ℝ] ℝ) (z₀ : Z) (θ : E) : ℝ :=
  reshape (m z₀) (sampleMean m z) θh Ht θ

/-- The sample mean of the reshaped loss over any sample `w` of size `n ≥ 1` is the reshaping
of the sample mean. -/
theorem sampleMean_reshapedLoss {n : ℕ} (hn : n ≠ 0) (m : Z → E → ℝ) (z w : Fin n → Z)
    (θh : E) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) :
    sampleMean (reshapedLoss m z θh Ht) w θ =
      reshape (sampleMean m w) (sampleMean m z) θh Ht θ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [sampleMean, reshapedLoss, reshape]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  field_simp

/-- Over the original sample, the reshaped criterion is the quadratic. -/
theorem sampleMean_reshapedLoss_self {n : ℕ} (hn : n ≠ 0) (m : Z → E → ℝ) (z : Fin n → Z)
    (θh : E) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) :
    sampleMean (reshapedLoss m z θh Ht) z θ = quadDrift θh Ht θ := by
  rw [sampleMean_reshapedLoss hn, reshape_self]

/-! ### Localization -/

/-- The localized increment `s ↦ r² (f(θ̂ + s/r) − f(θ̂)) 1{θ̂ + s/r ∈ Θ}`. -/
noncomputable def localize (Θ : Set E) (r : ℝ) (θh : E) (f : E → ℝ) (s : E) : ℝ :=
  Θ.indicator (fun θ => r ^ 2 * (f θ - f θh)) (θh + r⁻¹ • s)

variable {Θ : Set E} {r : ℝ} {θh : E}

theorem localize_add (f g : E → ℝ) (s : E) :
    localize Θ r θh (f + g) s = localize Θ r θh f s + localize Θ r θh g s := by
  unfold localize
  by_cases h : θh + r⁻¹ • s ∈ Θ
  · simp only [indicator_of_mem h, Pi.add_apply]
    ring
  · simp [indicator_of_notMem h]

theorem localize_sub (f g : E → ℝ) (s : E) :
    localize Θ r θh (f - g) s = localize Θ r θh f s - localize Θ r θh g s := by
  unfold localize
  by_cases h : θh + r⁻¹ • s ∈ Θ
  · simp only [indicator_of_mem h, Pi.sub_apply]
    ring
  · simp [indicator_of_notMem h]

/-- **The centred bootstrap process is unchanged by reshaping** (p. 2207, "by construction,
`G̃*ₙ(s) = Ĝ*ₙ(s)`"): the localized difference of the reshaped criteria `M̃*ₙ − M̃ₙ` is that
of `M̂*ₙ − M̂ₙ`. -/
theorem localize_reshape_sub_reshape (F Mn : E → ℝ) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (s : E) :
    localize Θ r θh (reshape F Mn θh Ht - reshape Mn Mn θh Ht) s =
      localize Θ r θh (F - Mn) s := by
  congr 1
  funext θ
  exact reshape_sub_reshape F Mn Mn θh Ht θ

/-- The localized reshaped criterion is the sum of the localized centred criterion and the
localized quadratic: `r²(M̃*ₙ(θ̂ + s/r) − M̃*ₙ(θ̂)) 1{·} = G̃*ₙ(s) + Q̃ₙ(s)`. -/
theorem localize_reshape (F Mn : E → ℝ) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (s : E) :
    localize Θ r θh (reshape F Mn θh Ht) s =
      localize Θ r θh (F - Mn) s + localize Θ r θh (quadDrift θh Ht) s := by
  rw [← localize_add]
  rfl

/-- **The localized reshaped mean is quadratic** (p. 2217):
`Q̃ₙ(s) = −½ s′H̃ₙs 1{θ̂ₙ + s/rₙ ∈ Θ}`. -/
theorem localize_quadDrift (hr : r ≠ 0) (Ht : E →L[ℝ] E →L[ℝ] ℝ) (s : E) :
    localize Θ r θh (quadDrift θh Ht) s =
      Θ.indicator (fun _ => -(1 / 2) * Ht s s) (θh + r⁻¹ • s) := by
  unfold localize
  by_cases h : θh + r⁻¹ • s ∈ Θ
  · simp only [indicator_of_mem h, quadDrift, add_sub_cancel_left, sub_self, map_zero,
      map_smul, smul_apply, smul_eq_mul, mul_zero, sub_zero]
    field_simp
  · simp [indicator_of_notMem h]

theorem abs_quad_le (H : E →L[ℝ] E →L[ℝ] ℝ) (s : E) :
    |-(1 / 2) * H s s| ≤ 1 / 2 * ‖H‖ * ‖s‖ ^ 2 := by
  have h1 : |H s s| ≤ ‖H‖ * ‖s‖ * ‖s‖ := (Real.norm_eq_abs _).symm.le.trans (H.le_opNorm₂ s s)
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
  linarith

theorem abs_localize_quadDrift_le (Ht : E →L[ℝ] E →L[ℝ] ℝ) (s : E) :
    |localize Θ r θh (quadDrift θh Ht) s| ≤ 1 / 2 * ‖Ht‖ * ‖s‖ ^ 2 := by
  by_cases hr : r = 0
  · subst hr
    simp [localize]
    positivity
  rw [localize_quadDrift hr]
  by_cases h : θh + r⁻¹ • s ∈ Θ
  · rw [indicator_of_mem h]
    exact abs_quad_le Ht s
  · rw [indicator_of_notMem h, abs_zero]
    positivity

omit [NormedSpace ℝ E] in
/-- On a compact set the quadratic is bounded. -/
theorem bddAbove_quad_of_isCompact {K : Set E} (hK : IsCompact K) {c : ℝ} {q : E → ℝ}
    (hq : ∀ s, |q s| ≤ c * ‖s‖ ^ 2) : BddAbove (range fun s : K => ‖q s‖) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨|c| * R ^ 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  show ‖q s‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (hq s).trans ((mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR s s.2) 2)
    (abs_nonneg c)

/-! ### Lemma A.7 -/

/-- The deterministic core of **Lemma A.7** (online appendix, p. 6): if `r > 0`,
`K/r < δ/2`, `‖θ̂ − θ₀‖ ≤ δ/2`, the ball of radius `δ` about `θ₀` lies in `Θ`, and
`‖H̃ − H‖ ≤ 2ε/(K² + 1)`, then `|Q̃(s) − (−½ s′Hs)| ≤ ε` for `‖s‖ ≤ K`. -/
theorem abs_localize_quadDrift_sub_le {θ0 : E} {δ : ℝ} (hint : ball θ0 δ ⊆ Θ) (hr : 0 < r)
    {K : ℝ} (hKr : K / r < δ / 2) (hθ : dist θh θ0 ≤ δ / 2) {Ht H : E →L[ℝ] E →L[ℝ] ℝ}
    {ε : ℝ} (hε : 0 < ε) (hH : ‖Ht - H‖ ≤ 2 * ε / (K ^ 2 + 1)) {s : E} (hs : ‖s‖ ≤ K) :
    |localize Θ r θh (quadDrift θh Ht) s - (-(1 / 2) * H s s)| ≤ ε := by
  have hmem : θh + r⁻¹ • s ∈ Θ := by
    refine hint ?_
    rw [mem_ball]
    calc dist (θh + r⁻¹ • s) θ0 ≤ dist (θh + r⁻¹ • s) θh + dist θh θ0 := dist_triangle _ _ _
      _ ≤ K / r + δ / 2 := by
          refine add_le_add ?_ hθ
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hr, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hr.le)
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := add_halves δ
  rw [localize_quadDrift hr.ne', indicator_of_mem hmem,
    show -(1 / 2) * Ht s s - -(1 / 2) * H s s = -(1 / 2) * (Ht - H) s s by
      simp only [sub_apply]; ring]
  refine (abs_quad_le _ s).trans ?_
  have hs2 : ‖s‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hη : 2 * ε / (K ^ 2 + 1) * K ^ 2 ≤ 2 * ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg K]
  calc 1 / 2 * ‖Ht - H‖ * ‖s‖ ^ 2 ≤ 1 / 2 * (2 * ε / (K ^ 2 + 1)) * K ^ 2 := by gcongr
    _ ≤ ε := by linarith

/-- **Lemma A.7** (online appendix, p. 6), deterministic form: if `rₙ → ∞`, `θ̂ₙ → θ₀` with `θ₀`
interior to `Θ`, and `‖H̃ₙ − H‖ → 0`, then `Q̃ₙ → Q` uniformly on `{‖s‖ ≤ K}`, where
`Q(s) = −½ s′Hs`. -/
theorem eventually_abs_localize_quadDrift_sub_le {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l atTop) {θh : ι → E} {θ0 : E} (hθ : Tendsto θh l (𝓝 θ0)) {δ : ℝ}
    (hδ : 0 < δ) (hint : ball θ0 δ ⊆ Θ) {Ht : ι → E →L[ℝ] E →L[ℝ] ℝ}
    {H : E →L[ℝ] E →L[ℝ] ℝ} (hH : Tendsto (fun i => ‖Ht i - H‖) l (𝓝 0)) (K : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ s, ‖s‖ ≤ K →
      |localize Θ (r i) (θh i) (quadDrift (θh i) (Ht i)) s - (-(1 / 2) * H s s)| ≤ ε := by
  have hKr : Tendsto (fun i => K / r i) l (𝓝 0) := tendsto_const_nhds.div_atTop hr
  filter_upwards [hr.eventually_gt_atTop 0, hKr.eventually (gt_mem_nhds (half_pos hδ)),
    hθ.eventually (closedBall_mem_nhds θ0 (half_pos hδ)),
    hH.eventually (ge_mem_nhds (show 0 < 2 * ε / (K ^ 2 + 1) by positivity))]
    with i hri hKi hθi hHi s hs
  exact abs_localize_quadDrift_sub_le hint hri hKi (mem_closedBall.1 hθi) hε hHi hs

/-- **Lemma A.7** (online appendix, p. 6): if `rₙ → ∞`, `θ̂ₙ → θ₀` in outer probability with the
ball of radius `δ > 0` about `θ₀` inside `Θ`, and `‖H̃ₙ − H‖ → 0` in outer probability, then
`sup_{‖s‖ ≤ K} |Q̃ₙ(s) − Q(s)| → 0` in outer probability, `Q(s) = −½ s′Hs`. The supremum is
written through the event `∃ s, ‖s‖ ≤ K ∧ ε < |Q̃ₙ(s) − Q(s)|`. -/
theorem tendsto_measure_localize_quadDrift {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θh : ∀ i, Ω i → E} {θ0 : E} {δ : ℝ} (hδ : 0 < δ) (hint : ball θ0 δ ⊆ Θ)
    (hθ : ∀ η : ℝ, 0 < η → Tendsto (fun i => μ i {ω | η < dist (θh i ω) θ0}) l (𝓝 0))
    {Ht : ∀ i, Ω i → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : ∀ η : ℝ, 0 < η → Tendsto (fun i => μ i {ω | η < ‖Ht i ω - H‖}) l (𝓝 0))
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | ∃ s, ‖s‖ ≤ K ∧
      ε < |localize Θ (r i) (θh i ω) (quadDrift (θh i ω) (Ht i ω)) s - (-(1 / 2) * H s s)|})
      l (𝓝 0) := by
  have hKr : Tendsto (fun i => K / r i) l (𝓝 0) := tendsto_const_nhds.div_atTop hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hθ _ (half_pos hδ)).add (hH (2 * ε / (K ^ 2 + 1)) (by positivity)))
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hr.eventually_gt_atTop 0, hKr.eventually (gt_mem_nhds (half_pos hδ))]
    with i hri hKi
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  obtain ⟨s, hs, hlt⟩ := hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  exact absurd (abs_localize_quadDrift_sub_le hint hri hKi hcon.1 hε hcon.2 hs) (not_le.2 hlt)

/-! ### Near maximization under localization -/

/-- If `θ̃ ∈ Θ` maximizes `F` over `Θ` up to `η` and `θ̂ ∈ Θ`, then `s̃ = r(θ̃ − θ̂)` maximizes the
localized increment of `F` over all `s` up to `r²η` (outside the localized parameter set the
increment is `0`, its value at `s = 0`). -/
theorem localize_le_localize_add (hr : r ≠ 0) (hθh : θh ∈ Θ) {θt : E} (hθt : θt ∈ Θ)
    {F : E → ℝ} {η : ℝ} (hmax : ∀ θ ∈ Θ, F θ ≤ F θt + η) (s : E) :
    localize Θ r θh F s ≤ localize Θ r θh F (r • (θt - θh)) + r ^ 2 * η := by
  have hst : θh + r⁻¹ • r • (θt - θh) = θt := by
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul, add_sub_cancel]
  unfold localize
  rw [hst, indicator_of_mem hθt]
  have h0 := hmax θh hθh
  by_cases h : θh + r⁻¹ • s ∈ Θ
  · rw [indicator_of_mem h]
    have h1 := hmax _ h
    nlinarith [sq_nonneg r]
  · rw [indicator_of_notMem h]
    nlinarith [sq_nonneg r]

/-- The event form of `localize_le_localize_add`: near maximization of the localized increment
fails by `ε` only if near maximization of `F` over `Θ` fails by `ε / r²` (the rescaling in the
proofs of (9) and (10), p. 2216 and p. 2217). -/
theorem exists_lt_of_exists_localize_lt (hr : r ≠ 0) (hθh : θh ∈ Θ) {θt : E} (hθt : θt ∈ Θ)
    {F : E → ℝ} {ε : ℝ}
    (h : ∃ s, localize Θ r θh F (r • (θt - θh)) + ε < localize Θ r θh F s) :
    ∃ θ ∈ Θ, F θt + ε / r ^ 2 < F θ := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  obtain ⟨s, hs⟩ := h
  have := localize_le_localize_add hr hθh hθt hcon s
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hr)] at this
  linarith

end Reshape

/-! ### A deterministic perturbation of a weakly convergent net -/

section Perturb

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- If `Xα ⇝ L` and `Yα` is uniformly within `δ` of `Xα` eventually, for every `δ > 0`, then
`Yα ⇝ L` (a deterministic special case of Slutsky's lemma, van der Vaart and Wellner (2023),
Example 1.4.7, p. 32; proved here directly from the portmanteau theorem). -/
theorem weakConv_of_eventually_dist_le {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {X Y : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ ω, dist (Y i ω) (X i ω) ≤ δ) :
    WeakConv μ Y l L := by
  refine weakConv_of_forall_isClosed fun F hF => ?_
  have hstep : ∀ δ : ℝ, 0 < δ →
      limsup (fun i => μ i {ω | Y i ω ∈ F}) l ≤ L (cthickening δ F) := by
    intro δ hδ
    refine (limsup_le_limsup ?_).trans (h.limsup_measure_le_of_isClosed isClosed_cthickening)
    filter_upwards [hd δ hδ] with i hi
    exact measure_mono fun ω hω => mem_cthickening_of_dist_le _ _ δ F hω
      ((dist_comm _ _).le.trans (hi ω))
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := L)
    ⟨1, one_pos, measure_ne_top _ _⟩ hF
  exact ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (eventually_nhdsWithin_of_forall fun δ (hδ : δ ∈ Ioi 0) => hstep δ hδ)

end Perturb

/-! ### The argmax theorem for a process plus a deterministic drift -/

section Argmax

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **The argmax step of the proofs of (9) and (10)** (pp. 2216–2217): if `Gₙ ⇝ G` in `ℓ^∞(K)`
for every compact `K`, the deterministic drifts `qₙ` converge to `q` uniformly on compacta, almost
all paths of `G + q` are upper semicontinuous with a unique maximum at `ŝ` (Borel measurable and
tight), and `ŝₙ` is tight (`limsup` form) and maximizes `Gₙ + qₙ` up to `o_P(1)`, then `ŝₙ ⇝ ŝ`.
This is `weakConv_argmax` (van der Vaart and Wellner (2023), Theorem 3.2.2, p. 394) applied to
`Gₙ + qₙ`, whose convergence `Gₙ + qₙ ⇝ G + q` in `ℓ^∞(K)` (stated in the paper without proof
as "because `Qₙ` is non-random …") is `WeakConv.map` followed by
`weakConv_of_eventually_dist_le`. The `qₙ` are required to be bounded on compacta for every `n`
so that their restrictions are elements of `ℓ^∞(K)`. -/
theorem weakConv_argmax_add_drift {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T]
    {G : ∀ i, Ω i → T → ℝ} {GK : ∀ K : Set T, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set T, IsCompact K → ∀ i ω (t : K), GK K i ω t = G i ω t)
    {G' : Ω' → T → ℝ} {GK' : ∀ K : Set T, Ω' → LInf K}
    (hGK' : ∀ K : Set T, IsCompact K → ∀ ω (t : K), GK' K ω t = G' ω t)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {q : ι → T → ℝ} {q' : T → ℝ}
    (hqb : ∀ K : Set T, IsCompact K → ∀ i, BddAbove (range fun t : K => ‖q i t‖))
    (hq'b : ∀ K : Set T, IsCompact K → BddAbove (range fun t : K => ‖q' t‖))
    (hq : ∀ K : Set T, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ t ∈ K, |q i t - q' t| ≤ ε)
    {sn : ∀ i, Ω i → T} {sl : Ω' → T} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun t => G' ω t + q' t) ∧
      ∀ t, t ≠ sl ω → G' ω t + q' t < G' ω (sl ω) + q' (sl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε)
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | sn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ t,
      G i ω (sn i ω) + q i (sn i ω) + ε < G i ω t + q i t}) l (𝓝 0)) :
    WeakConv μ sn l (P.map sl) := by
  refine weakConv_argmax (M := fun i ω t => G i ω t + q i t) (M' := fun ω t => G' ω t + q' t)
    (MK := fun K i ω => GK K i ω + toLInf (fun t : K => q i t))
    (MK' := fun K ω => GK' K ω + toLInf (fun t : K => q' t)) ?_ ?_ ?_ ?_ hslm hpath hltight
    hntight hnear
  · intro K hK i ω t
    rw [FunLike.coe_add, Pi.add_apply, hGK K hK, toLInf_apply (hqb K hK i)]
  · intro K hK ω t
    rw [FunLike.coe_add, Pi.add_apply, hGK' K hK, toLInf_apply (hq'b K hK)]
  · intro K hK
    exact (continuous_id.add continuous_const).measurable.comp_aemeasurable (hGK'm K hK)
  · intro K hK
    set c' : LInf K := toLInf fun t : K => q' t
    have hc : Continuous fun x : LInf K => x + c' := continuous_id.add continuous_const
    have h1 := (hconv K hK).map hc
    rw [AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable (hGK'm K hK)] at h1
    have : IsProbabilityMeasure (P.map ((fun x => x + c') ∘ GK' K)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hc.measurable.comp_aemeasurable (hGK'm K hK))).2 inferInstance
    refine weakConv_of_eventually_dist_le h1 fun δ hδ => ?_
    filter_upwards [hq K hK δ hδ] with i hi ω
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    exact norm_toLInf_sub_le (hqb K hK i) (hq'b K hK) hδ.le fun t => hi t t.2

end Argmax

/-! ### Theorem 1 -/

section Theorem1

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **Theorem 1, display (9)** (p. 2210), from the high-level conditions of its proof (p. 2216):
`rₙ(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) + Q₀(s)}`, `Q₀(s) = −½ s′H₀s`. The hypotheses are those the proof
reduces (9) to:
* `hconv`: `Ĝₙ ⇝ G₀` in `ℓ^∞(K)` for compact `K`, where
  `Ĝₙ(s) = rₙ²(M̂ₙ(θ₀ + s/rₙ) − M̂ₙ(θ₀) − Mₙ(θ₀ + s/rₙ) + Mₙ(θ₀)) 1{θ₀ + s/rₙ ∈ Θ}`
  (Lemmas A.4 and A.5, from Condition CRA (ii)–(v));
* `hQ`: `Qₙ(s) = rₙ²(Mₙ(θ₀ + s/rₙ) − Mₙ(θ₀)) 1{·}` converges to `Q₀` uniformly on compacta
  (Lemma A.2, from Condition CRA (ii)), and each `Qₙ` is bounded on compacta (`hQb`);
* `hntight`: `rₙ(θ̂ₙ − θ₀) = O_P(1)` (Lemmas A.1 and A.3, from Condition CRA (i)–(iii));
* `hnear`: `M̂ₙ(θ̂ₙ) ≥ sup_Θ M̂ₙ − o_P(rₙ⁻²)`, a hypothesis of Theorem 1, written as
  `P*(∃ θ ∈ Θ, M̂ₙ(θ̂ₙ) + ε/rₙ² < M̂ₙ(θ)) → 0` for every `ε > 0`;
* `hpath`, `hltight`: almost all paths of `G₀ + Q₀` are upper semicontinuous with a unique maximum
  at a measurable, tight `ŝ`. The paper does not list these; they are the remaining conditions
  of the argmax theorem ("easily verified", p. 2216), usually obtained from continuity of the
  paths of `G₀` and Kim and Pollard (1990), Lemma 2.6.
`G₀` is arbitrary here; the paper's (9) names `G₀` a zero-mean Gaussian process with covariance
kernel `C₀` (from Lemma A.4), which is outside the formal statement.
The proof is `weakConv_argmax_add_drift` with the identity `Ĝₙ + Qₙ = r²(M̂ₙ(θ₀ + s/rₙ) −
M̂ₙ(θ₀)) 1{·}` and `exists_lt_of_exists_localize_lt`. -/
theorem weakConv_estimator_argmax {Θ : Set E} {θ0 : E} (hθ0 : θ0 ∈ Θ) {r : ι → ℝ}
    (hr : ∀ᶠ i in l, r i ≠ 0) {H : E →L[ℝ] E →L[ℝ] ℝ}
    {Mhat : ∀ i, Ω i → E → ℝ} {Mn : ι → E → ℝ}
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (s : K),
      GK K i ω s = localize Θ (r i) θ0 (Mhat i ω - Mn i) s)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (G0K K)))
    (hQb : ∀ K : Set E, IsCompact K → ∀ i,
      BddAbove (range fun s : K => ‖localize Θ (r i) θ0 (Mn i) s‖))
    (hQ : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ s ∈ K,
      |localize Θ (r i) θ0 (Mn i) s - (-(1 / 2) * H s s)| ≤ ε)
    {θhat : ∀ i, Ω i → E} (hθhatΘ : ∀ i ω, θhat i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      Mhat i ω (θhat i ω) + ε / r i ^ 2 < Mhat i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θhat i ω - θ0) ∉ K}) l ≤ ENNReal.ofReal ε)
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * H s s < G0 ω (sl ω) + -(1 / 2) * H (sl ω) (sl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θhat i ω - θ0)) l (P.map sl) := by
  refine weakConv_argmax_add_drift (G := fun i ω => localize Θ (r i) θ0 (Mhat i ω - Mn i))
    (q := fun i => localize Θ (r i) θ0 (Mn i)) (q' := fun s => -(1 / 2) * H s s)
    hGK hG0K hG0Km hconv hQb
    (fun K hK => bddAbove_quad_of_isCompact hK (abs_quad_le H)) hQ hslm hpath hltight hntight
    fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnear ε hε)
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hr] with i hri
  refine measure_mono fun ω hω => ?_
  obtain ⟨s, hs⟩ := hω
  have hsum : ∀ t, localize Θ (r i) θ0 (Mhat i ω - Mn i) t + localize Θ (r i) θ0 (Mn i) t =
      localize Θ (r i) θ0 (Mhat i ω) t := fun t => by
    rw [← localize_add, sub_add_cancel]
  simp only [hsum] at hs
  exact exists_lt_of_exists_localize_lt hri hθ0 (hθhatΘ i ω) ⟨s, hs⟩

/-- **Theorem 1, display (10)** (p. 2210) **for a fixed sample sequence**, from the high-level
conditions of its proof (p. 2217): the reshaped bootstrap estimator satisfies
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝ argmax_s {G₀(s) + Q₀(s)}`, `Q₀(s) = −½ s′H₀s`.

Here the data are fixed: `θ̂ₙ`, `H̃ₙ`, `M̂ₙ` are deterministic sequences (their values along one
realization of the sample), `μ n` is the bootstrap distribution given that sample, and the
conclusion is weak convergence of the conditional laws along this sample sequence. See the
module docstring for how this relates to the paper's convergence `⇝_P` in probability.
The hypotheses:
* `hconv`: the bootstrap process `Ĝ*ₙ(s) = rₙ²(M̂*ₙ(θ̂ₙ + s/rₙ) − M̂*ₙ(θ̂ₙ) − M̂ₙ(θ̂ₙ + s/rₙ) +
  M̂ₙ(θ̂ₙ)) 1{·}` converges to `G₀` in `ℓ^∞(K)` for every compact `K` (indicator form as on
  p. 2217; Lemmas A.9 and A.10). By `localize_reshape_sub_reshape` this is the reshaped
  process `G̃*ₙ`;
* `hθhat`, `hint`: `θ̂ₙ → θ₀`, an interior point of `Θ` (Condition CRA (ii) and (9));
* `hH`: `‖H̃ₙ − H₀‖ → 0`, the hypothesis `H̃ₙ →_P H₀` of Theorem 1; with `hr : rₙ → ∞` it gives
  `Q̃ₙ → Q₀` uniformly on compacta (Lemma A.7, `eventually_abs_localize_quadDrift_sub_le`);
* `hntight`: `rₙ(θ̃*ₙ − θ̂ₙ) = O_P(1)` (Lemmas A.6 and A.8);
* `hnear`: `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(rₙ⁻²)`, a hypothesis of Theorem 1, where
  `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (p. 2210; `sampleMean_reshapedLoss`);
* `hpath`, `hltight`: as in `weakConv_estimator_argmax`.

`Mstar` is any process; the bootstrap case is `Mstar i ω = sampleMean m (z ∘ ω)` with `μ i`
uniform resampling, and then `hnear` is the paper's condition by `sampleMean_reshapedLoss`. -/
theorem weakConv_reshapedBootstrap_argmax_of_fixedSample {Θ : Set E} {θ0 : E} {δ : ℝ} (hδ : 0 < δ)
    (hint : ball θ0 δ ⊆ Θ) {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θhat : ι → E} (hθhat : Tendsto θhat l (𝓝 θ0)) (hθhatΘ : ∀ i, θhat i ∈ Θ)
    {Ht : ι → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : Tendsto (fun i => ‖Ht i - H‖) l (𝓝 0))
    {Mhat : ι → E → ℝ} {Mstar : ∀ i, Ω i → E → ℝ}
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (s : K),
      GK K i ω s = localize Θ (r i) (θhat i) (Mstar i ω - Mhat i) s)
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω (s : K), G0K K ω s = G0 ω s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (G0K K)))
    {θt : ∀ i, Ω i → E} (hθtΘ : ∀ i ω, θt i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      reshape (Mstar i ω) (Mhat i) (θhat i) (Ht i) (θt i ω) + ε / r i ^ 2 <
        reshape (Mstar i ω) (Mhat i) (θhat i) (Ht i) θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θt i ω - θhat i) ∉ K}) l ≤ ENNReal.ofReal ε)
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * H s s < G0 ω (sl ω) + -(1 / 2) * H (sl ω) (sl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv μ (fun i ω => r i • (θt i ω - θhat i)) l (P.map sl) := by
  refine weakConv_argmax_add_drift (G := fun i ω => localize Θ (r i) (θhat i) (Mstar i ω - Mhat i))
    (q := fun i => localize Θ (r i) (θhat i) (quadDrift (θhat i) (Ht i)))
    (q' := fun s => -(1 / 2) * H s s) hGK hG0K hG0Km hconv
    (fun K hK i => bddAbove_quad_of_isCompact hK (abs_localize_quadDrift_le (Ht i)))
    (fun K hK => bddAbove_quad_of_isCompact hK (abs_quad_le H)) (fun K hK ε hε => ?_)
    hslm hpath hltight hntight fun ε hε => ?_
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    filter_upwards [eventually_abs_localize_quadDrift_sub_le hr hθhat hδ hint hH R hε]
      with i hi s hs
    exact hi s (hR s hs)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnear ε hε)
      (Eventually.of_forall fun i => zero_le) ?_
    filter_upwards [hr.eventually_gt_atTop 0] with i hri
    refine measure_mono fun ω hω => ?_
    obtain ⟨s, hs⟩ := hω
    simp only [← localize_reshape] at hs
    exact exists_lt_of_exists_localize_lt hri.ne' (hθhatΘ i) (hθtΘ i ω) ⟨s, hs⟩

end Theorem1

end CubeRoot

end EmpiricalProcess
