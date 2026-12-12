/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.EntropyVariational

/-!
# The lower tail for sums of nonnegative increments (p. 371)

van der Vaart and Wellner (2023), §2.15.2, the remark after the proof of Proposition 2.15.12
(printed p. 371), attributed there to Boucheron, Lugosi and Massart (2000). Under the hypotheses
of Proposition 2.15.12 with every `Sᵢ = 0`, that is, for `T = T(X₁, …, Xₙ)` and `Tᵢ` not
depending on `Xᵢ` with `0 ≤ T − Tᵢ ≤ 1` and `∑ᵢ (T − Tᵢ) ≤ T`, "for nonnegative and bounded
variables `T`" and for `0 < t ≤ ET`, `P(T − ET ≤ −t) ≤ exp(−ET h(1 − t/ET))`,
`h(x) = x(log x − 1) + 1` as in (2.15.4). (Nonnegativity of `T` follows from the other
hypotheses, `SelfBounding.nonneg`.) The book's reference to "Theorem 2.15.12" in this remark is a
misprint for Proposition 2.15.12.

The book states this without proof. It is proved here by the entropy method.

## Main results

* `SelfBounding`: the hypotheses (on a finite product of probability spaces).
* `SelfBounding.entropy_le`: the modified logarithmic Sobolev inequality
  `Ent(e^{θT}) ≤ (e^{−θ} − 1 + θ) E T e^{θT}`, for every real `θ`. It combines tensorization
  (Problem 2.15.5), Problem 2.15.3(ii) with `r = e^{θTᵢ}` in each coordinate, and the convexity
  bound `ψ(ad) ≤ dψ(a)`, `ψ(x) = eˣ − 1 − x`, `d ∈ [0, 1]`.
* `SelfBounding.log_mgf_le`, `SelfBounding.mgf_sub_le`: `log E e^{θT} ≤ ET(e^θ − 1)`, i.e.
  `E e^{θ(T − ET)} ≤ exp(ET ψ(θ))`, for every real `θ` (both signs), by the integrating factor
  `1/(e^θ − 1)`.
* `SelfBounding.measureReal_le_sub_le`: the **lower tail bound** for `0 ≤ t ≤ ET`.
* `SelfBounding.measureReal_le_sub_eq_zero`: for `t > ET` the probability is `0` (as `T ≥ 0`).
* `SelfBounding.toSelfBoundingHyp`: these are the hypotheses of Proposition 2.15.12 with
  `Sᵢ = 0`, `u = σ² = 0`.
* `selfBounding_count`, `integral_count_true`, `measureReal_count_le_sub_le`: a non-degenerate
  example, the number of successes in `n` independent trials with success probability `q`
  (`ET = nq`), for which the bound is a Poisson-type lower tail bound for the binomial count;
  `exists_measureReal_count_le_sub_le` instantiates it with `q = 1/2`.

## Conventions

As for Proposition 2.15.12 in this library, `T` and `Tᵢ` are bounded measurable, and the
conditions are required at every point. The source of Boucheron, Lugosi and Massart (2000) was not
consulted; the statement formalized is the book's.
-/

namespace EmpiricalProcess.EntropyMethod

open MeasureTheory ProbabilityTheory Real Set Filter Topology

universe u

/-- `ψ(ad) ≤ dψ(a)` for `d ∈ [0, 1]`, `ψ(x) = eˣ − 1 − x` (convexity, `ψ(0) = 0`). -/
theorem exp_mul_sub_one_sub_le {a d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    exp (a * d) - 1 - a * d ≤ d * (exp a - 1 - a) := by
  have := convexOn_exp.2 (mem_univ 0) (mem_univ a) (sub_nonneg.2 hd1) hd0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at this
  rw [mul_comm a d]
  nlinarith

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]

/-- The hypotheses of the lower tail bound on p. 371 (Proposition 2.15.12 with every `Sᵢ = 0`):
`T` and `Tᵢ` are bounded measurable functions on `∏ᵢ Eᵢ`, `Tᵢ` does not depend on the `i`-th
coordinate, `0 ≤ T − Tᵢ ≤ 1` and `∑ᵢ (T − Tᵢ) ≤ T`. -/
structure SelfBounding (T : (∀ i, E i) → ℝ) (Ti : Fin n → (∀ i, E i) → ℝ) : Prop where
  bm_T : IsBoundedMeasurable T
  bm_Ti : ∀ i, IsBoundedMeasurable (Ti i)
  Ti_update : ∀ i x a, Ti i (Function.update x i a) = Ti i x
  sub_nonneg : ∀ i x, 0 ≤ T x - Ti i x
  sub_le_one : ∀ i x, T x - Ti i x ≤ 1
  sum_le : ∀ x, ∑ i, (T x - Ti i x) ≤ T x

variable {T : (∀ i, E i) → ℝ} {Ti : Fin n → (∀ i, E i) → ℝ}

/-- These are the hypotheses of Proposition 2.15.12 with `Sᵢ = 0`, `u = σ² = 0`. -/
theorem SelfBounding.toSelfBoundingHyp (h : SelfBounding T Ti) (P : ∀ i, Measure (E i)) :
    SelfBoundingHyp P T Ti (fun _ _ => 0) 0 0 where
  bm_T := h.bm_T
  bm_Ti := h.bm_Ti
  bm_S := fun _ => IsBoundedMeasurable.const 0
  Ti_update := h.Ti_update
  S_le := h.sub_nonneg
  sub_le_one := h.sub_le_one
  coordInt_S_nonneg := fun i x => by simp [coordInt]
  S_le_u := fun _ _ => le_rfl
  u_nonneg := le_rfl
  sum_le := h.sum_le
  sum_coordInt_sq_le := fun x => by simp [coordInt]

/-- Under `SelfBounding`, `T ≥ 0`. -/
theorem SelfBounding.nonneg (h : SelfBounding T Ti) (x : ∀ i, E i) : 0 ≤ T x :=
  (Finset.sum_nonneg fun i _ => h.sub_nonneg i x).trans (h.sum_le x)

variable {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]

/-- The modified logarithmic Sobolev inequality under `SelfBounding`: for every real `θ`,
`Ent(e^{θT}) ≤ (e^{−θ} − 1 + θ) E T e^{θT}`. -/
theorem SelfBounding.entropy_le (h : SelfBounding T Ti) (θ : ℝ) :
    entropy (Measure.pi P) (fun x => exp (θ * T x)) ≤
      (exp (-θ) - 1 + θ) * ∫ x, T x * exp (θ * T x) ∂Measure.pi P := by
  classical
  set μ := Measure.pi P with hμ
  obtain ⟨hTm, B, hB⟩ := h.bm_T
  obtain ⟨Z, hZ⟩ : ∃ Z : (∀ i, E i) → ℝ, Z = fun x => exp (θ * T x) := ⟨_, rfl⟩
  obtain ⟨ei, hei⟩ : ∃ ei : Fin n → (∀ i, E i) → ℝ, ∀ i, ei i = fun x => exp (θ * Ti i x) :=
    ⟨_, fun _ => rfl⟩
  have hZbm : IsBoundedMeasurable Z := hZ ▸ ((IsBoundedMeasurable.const θ).mul h.bm_T).exp
  have heibm : ∀ i, IsBoundedMeasurable (ei i) := fun i =>
    (hei i) ▸ ((IsBoundedMeasurable.const θ).mul (h.bm_Ti i)).exp
  have hZc : ∀ x, Z x ∈ Icc (exp (-(|θ| * B))) (exp (|θ| * B)) := fun x => by
    rw [hZ]
    have : |θ * T x| ≤ |θ| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg θ)
    obtain ⟨h1, h2⟩ := abs_le.1 this
    exact ⟨exp_le_exp.2 h1, exp_le_exp.2 h2⟩
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => by rw [hZ]; exact (exp_pos _).le
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin n → (∀ i, E i) → ℝ,
      ∀ i, Q i = fun x => ei i x - Z x + θ * ((T x - Ti i x) * Z x) := ⟨_, fun _ => rfl⟩
  have hTZbm : ∀ i, IsBoundedMeasurable fun x => (T x - Ti i x) * Z x := fun i =>
    (h.bm_T.sub (h.bm_Ti i)).mul hZbm
  have hQbm : ∀ i, IsBoundedMeasurable (Q i) := fun i => (hQ i) ▸
    (((heibm i).sub hZbm).add ((IsBoundedMeasurable.const θ).mul (hTZbm i)))
  -- tensorization and Problem 2.15.3(ii) with `r = e^{θTᵢ}` in each coordinate
  have hent_coord : ∀ i x, coordEntropy P i Z x ≤ coordInt P i (Q i) x := by
    intro i x
    unfold coordEntropy coordInt
    refine (entropy_le_integral (hZbm.1.comp (measurable_update x)) (exp_pos _)
      (fun a => hZc _) (exp_pos (θ * Ti i x))).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [hQ, hZ, hei, Function.comp_apply, log_exp, h.Ti_update]
    ring
  have hIV : entropy μ Z ≤ ∑ i, ∫ x, Q i x ∂μ := by
    refine (entropy_pi_le P hZbm.1 (exp_pos _) hZc).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← integral_coordInt_of_isBoundedMeasurable P i (hQbm i)]
    exact integral_mono (integrable_coordEntropy P i hZbm.1 (exp_pos _) hZc)
      (isBoundedMeasurable_coordInt P i (hQbm i)).integrable (hent_coord i)
  -- the pointwise convexity bound
  set c := exp (-θ) - 1 + θ with hc
  have hc0 : 0 ≤ c := by have := Real.add_one_le_exp (-θ); rw [hc]; linarith
  have hpt : ∀ i x, Q i x ≤ c * ((T x - Ti i x) * Z x) := fun i x => by
    have key := exp_mul_sub_one_sub_le (a := -θ) (h.sub_nonneg i x) (h.sub_le_one i x)
    have hei' : ei i x = Z x * exp (-θ * (T x - Ti i x)) := by
      simp only [hZ, hei i]
      rw [← exp_add]; congr 1; ring
    have e1 : Q i x = Z x * (exp (-θ * (T x - Ti i x)) - 1 - -θ * (T x - Ti i x)) := by
      rw [hQ i]; simp only; rw [hei']; ring
    have e2 : c * ((T x - Ti i x) * Z x) =
        Z x * ((T x - Ti i x) * (exp (-θ) - 1 - -θ)) := by rw [hc]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left key (hZ0 x)
  have hsum : ∑ i, ∫ x, Q i x ∂μ ≤ c * ∫ x, T x * Z x ∂μ := by
    calc ∑ i, ∫ x, Q i x ∂μ ≤ ∑ i, ∫ x, c * ((T x - Ti i x) * Z x) ∂μ :=
          Finset.sum_le_sum fun i _ => integral_mono (hQbm i).integrable
            ((hTZbm i).integrable.const_mul c) (hpt i)
      _ = ∫ x, ∑ i, c * ((T x - Ti i x) * Z x) ∂μ :=
          (integral_finsetSum _ fun i _ => (hTZbm i).integrable.const_mul c).symm
      _ ≤ ∫ x, c * (T x * Z x) ∂μ := by
          refine integral_mono (integrable_finsetSum _ fun i _ =>
            (hTZbm i).integrable.const_mul c) ((h.bm_T.mul hZbm).integrable.const_mul c)
            fun x => ?_
          simp only
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.sum_le x) (hZ0 x)) hc0
      _ = c * ∫ x, T x * Z x ∂μ := integral_const_mul _ _
  have := hIV.trans hsum
  subst hZ
  exact this

/-- The Laplace transform bound under `SelfBounding`: for every real `θ`,
`log E e^{θT} ≤ ET(e^θ − 1)`. The modified logarithmic Sobolev inequality gives
`(e^θ − 1)L' ≤ e^θ L` for `L = log E e^{θT}`, so `L/(e^θ − 1)` is nonincreasing on `(−∞, 0)` and
on `(0, ∞)`, with limit `L'(0) = ET` at `0`. -/
theorem SelfBounding.log_mgf_le (h : SelfBounding T Ti) (θ : ℝ) :
    log (mgf T (Measure.pi P) θ) ≤ (∫ x, T x ∂Measure.pi P) * (exp θ - 1) := by
  classical
  set μ := Measure.pi P with hμ
  set m := ∫ x, T x ∂μ with hm
  have hexpT : ∀ t : ℝ, IsBoundedMeasurable fun x => exp (t * T x) := fun t =>
    ((IsBoundedMeasurable.const t).mul h.bm_T).exp
  have hint : ∀ t : ℝ, Integrable (fun x => exp (t * T x)) μ := fun t => (hexpT t).integrable
  have hset : integrableExpSet T μ = univ := by
    ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]; exact hint t
  have hF : ∀ t, HasDerivAt (mgf T μ) (∫ x, T x * exp (t * T x) ∂μ) t := fun t =>
    hasDerivAt_mgf (by rw [hset, interior_univ]; exact mem_univ t)
  have hFpos : ∀ t, 0 < mgf T μ t := fun t => mgf_pos (hint t)
  set G : ℝ → ℝ := fun t => ∫ x, T x * exp (t * T x) ∂μ with hG
  -- the differential inequality `(e^t − 1) L'(t) ≤ e^t L(t)`
  have hstar : ∀ t, (exp t - 1) * (G t / mgf T μ t) ≤ exp t * log (mgf T μ t) := by
    intro t
    have hE := h.entropy_le (P := P) t
    have hEnt : entropy μ (fun x => exp (t * T x)) = t * G t - mgf T μ t * log (mgf T μ t) := by
      unfold entropy
      simp only [log_exp]
      have : ∀ x, exp (t * T x) * (t * T x) = t * (T x * exp (t * T x)) := fun x => by ring
      simp_rw [this]
      rw [integral_const_mul]
      rfl
    rw [hEnt] at hE
    set F := mgf T μ t with hFdef
    have hF0 := hFpos t
    have he : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have h1 : (1 - exp (-t)) * G t ≤ F * log F := by linarith
    have h2 : (exp t - 1) * G t ≤ exp t * (F * log F) := by
      have := mul_le_mul_of_nonneg_left h1 (exp_pos t).le
      have e : exp t * ((1 - exp (-t)) * G t) = (exp t - 1) * G t := by
        rw [show exp t * ((1 - exp (-t)) * G t) = (exp t - exp t * exp (-t)) * G t by ring, he]
      linarith
    rw [mul_div_assoc', div_le_iff₀ hF0]
    have e : exp t * log F * F = exp t * (F * log F) := by ring
    linarith
  -- `Φ = L/(e^t − 1)` is nonincreasing on each side of `0`
  have hden : ∀ t : ℝ, t ≠ 0 → exp t - 1 ≠ 0 := fun t ht h0 =>
    ht (Real.exp_eq_one_iff t |>.1 (by linarith))
  set Φ : ℝ → ℝ := fun t => log (mgf T μ t) / (exp t - 1) with hΦ
  set Φ' : ℝ → ℝ := fun t =>
    (G t / mgf T μ t * (exp t - 1) - log (mgf T μ t) * exp t) / (exp t - 1) ^ 2 with hΦ'
  have hΦd : ∀ t, t ≠ 0 → HasDerivAt Φ (Φ' t) t := fun t ht => by
    have hL : HasDerivAt (fun t => log (mgf T μ t)) (G t / mgf T μ t) t :=
      (hF t).log (hFpos t).ne'
    have hD : HasDerivAt (fun t : ℝ => exp t - 1) (exp t) t :=
      (hasDerivAt_exp t).sub_const 1
    exact hL.div hD (hden t ht)
  have hΦ'np : ∀ t, t ≠ 0 → Φ' t ≤ 0 := fun t _ => by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have := hstar t
    have e1 : G t / mgf T μ t * (exp t - 1) = (exp t - 1) * (G t / mgf T μ t) := mul_comm _ _
    have e2 : log (mgf T μ t) * exp t = exp t * log (mgf T μ t) := mul_comm _ _
    linarith
  have hanti_neg : AntitoneOn Φ (Iio 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := Φ') (convex_Iio 0) ?_ ?_ ?_
    · intro t ht; exact (hΦd t (mem_Iio.1 ht).ne).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Iio] at ht; exact (hΦd t (mem_Iio.1 ht).ne).hasDerivWithinAt
    · intro t ht; rw [interior_Iio] at ht; exact hΦ'np t (mem_Iio.1 ht).ne
  have hanti_pos : AntitoneOn Φ (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := Φ') (convex_Ioi 0) ?_ ?_ ?_
    · intro t ht; exact (hΦd t (mem_Ioi.1 ht).ne').continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht; exact (hΦd t (mem_Ioi.1 ht).ne').hasDerivWithinAt
    · intro t ht; rw [interior_Ioi] at ht; exact hΦ'np t (mem_Ioi.1 ht).ne'
  -- the limit at `0`
  have hF0 : mgf T μ 0 = 1 := by simp [mgf]
  have hL0 : log (mgf T μ 0) = 0 := by rw [hF0, log_one]
  have hLd : HasDerivAt (fun t => log (mgf T μ t)) m 0 := by
    have := (hF 0).log (hFpos 0).ne'
    convert this using 1
    rw [hF0]
    simp [hm]
  have hlim : Tendsto Φ (𝓝[≠] 0) (𝓝 m) := by
    have h1 := hLd.tendsto_slope_zero
    have h2 := (hasDerivAt_exp 0).tendsto_slope_zero
    have h3 := h1.div h2 (by simp)
    simp only [zero_add, hL0, sub_zero, exp_zero, smul_eq_mul, div_one] at h3
    refine h3.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    show t⁻¹ * log (mgf T μ t) / (t⁻¹ * (exp t - 1)) = log (mgf T μ t) / (exp t - 1)
    rw [mul_div_mul_left _ _ (inv_ne_zero (mem_compl_singleton_iff.1 ht))]
  -- conclude
  rcases lt_trichotomy θ 0 with hθ | rfl | hθ
  · have hle : m ≤ Φ θ := by
      refine le_of_tendsto (hlim.mono_left (nhdsLT_le_nhdsNE 0)) ?_
      filter_upwards [Ioo_mem_nhdsLT hθ] with s hs
      exact hanti_neg (mem_Iio.2 hθ) (mem_Iio.2 hs.2) hs.1.le
    have hneg : exp θ - 1 < 0 := by have := exp_lt_one_iff.2 hθ; linarith
    simp only [hΦ] at hle
    exact (le_div_iff_of_neg hneg).1 hle
  · simp
  · have hle : Φ θ ≤ m := by
      refine ge_of_tendsto (hlim.mono_left (nhdsGT_le_nhdsNE 0)) ?_
      filter_upwards [Ioo_mem_nhdsGT hθ] with s hs
      exact hanti_pos (mem_Ioi.2 hs.1) (mem_Ioi.2 hθ) hs.2.le
    have hpos : 0 < exp θ - 1 := by have := one_lt_exp_iff.2 hθ; linarith
    simp only [hΦ] at hle
    exact (div_le_iff₀ hpos).1 hle

/-- The Laplace transform bound under `SelfBounding`: for every real `θ`,
`E e^{θ(T − ET)} ≤ exp(ET ψ(θ))`, `ψ(θ) = e^θ − 1 − θ`. (For `θ ≥ 0` this is also the case
`Sᵢ = 0` of `SelfBoundingHyp.mgf_le`.) -/
theorem SelfBounding.mgf_sub_le (h : SelfBounding T Ti) (θ : ℝ) :
    mgf (fun x => T x - ∫ y, T y ∂Measure.pi P) (Measure.pi P) θ ≤
      exp ((∫ y, T y ∂Measure.pi P) * (exp θ - 1 - θ)) := by
  set μ := Measure.pi P
  set m := ∫ y, T y ∂μ
  have hint : Integrable (fun x => exp (θ * T x)) μ :=
    ((IsBoundedMeasurable.const θ).mul h.bm_T).exp.integrable
  have hsplit : mgf (fun x => T x - m) μ θ = exp (-(θ * m)) * mgf T μ θ := by
    unfold mgf
    rw [← integral_const_mul]
    congr 1; funext x; rw [← exp_add]; ring_nf
  rw [hsplit, ← exp_log (mgf_pos hint), ← exp_add]
  refine exp_le_exp.2 ?_
  have := h.log_mgf_le (P := P) θ
  linarith

/-- The **lower tail bound** of p. 371 (Boucheron, Lugosi and Massart (2000), as stated in the
book): under `SelfBounding`, for `0 ≤ t ≤ ET`,
`P(T ≤ ET − t) ≤ exp(−ET h(1 − t/ET))`, `h(x) = x(log x − 1) + 1`. At `t = ET` the bound is
`e^{−ET}` (`h(0) = 1`); for `ET = 0` it reads `1`. -/
theorem SelfBounding.measureReal_le_sub_le (h : SelfBounding T Ti) {t : ℝ} (ht : 0 ≤ t)
    (htm : t ≤ ∫ y, T y ∂Measure.pi P) :
    (Measure.pi P).real {x | T x ≤ (∫ y, T y ∂Measure.pi P) - t} ≤
      exp (-(∫ y, T y ∂Measure.pi P) *
        Talagrand.bennettH (1 - t / ∫ y, T y ∂Measure.pi P)) := by
  set μ := Measure.pi P with hμ
  set m := ∫ y, T y ∂μ with hm
  have hint : ∀ θ : ℝ, Integrable (fun x => exp (θ * T x)) μ := fun θ =>
    ((IsBoundedMeasurable.const θ).mul h.bm_T).exp.integrable
  -- the Chernoff step for `θ < 0`
  have hchern : ∀ θ : ℝ, θ < 0 →
      μ.real {x | T x ≤ m - t} ≤ exp (-θ * (m - t) + m * (exp θ - 1)) := fun θ hθ => by
    refine (measure_le_le_exp_mul_mgf (m - t) hθ.le (hint θ)).trans ?_
    rw [exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [← exp_log (mgf_pos (hint θ))]
    exact exp_le_exp.2 (h.log_mgf_le (P := P) θ)
  rcases ht.eq_or_lt with rfl | ht
  · simp only [zero_div, sub_zero, Talagrand.bennettH, log_one, mul_neg, mul_one, zero_sub,
      neg_add_cancel, mul_zero, exp_zero]
    exact measureReal_le_one
  rcases htm.eq_or_lt with htm | htm
  · -- `t = ET`: let `θ → −∞`
    have hm0 : 0 < m := ht.trans_le htm.le
    rw [htm, div_self hm0.ne', sub_self (1 : ℝ)]
    have hlim : Tendsto (fun θ : ℝ => exp (-θ * (m - m) + m * (exp θ - 1))) atBot
        (𝓝 (exp (-m * Talagrand.bennettH 0))) := by
      have hc : Continuous fun y : ℝ => exp (m * (y - 1)) := by fun_prop
      have := (hc.tendsto 0).comp tendsto_exp_atBot
      simp only [Function.comp_def] at this
      convert this using 2
      · simp
      · simp [Talagrand.bennettH]
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_lt_atBot 0] with θ hθ
    rw [htm] at hchern
    exact hchern θ hθ
  · -- `0 < t < ET`: `θ = log(1 − t/ET)`
    have hm0 : 0 < m := ht.trans htm
    have hu : 0 < 1 - t / m := by rw [sub_pos, div_lt_one hm0]; exact htm
    have hu1 : 1 - t / m < 1 := by have := div_pos ht hm0; linarith
    set θ := log (1 - t / m) with hθ
    have hθ0 : θ < 0 := log_neg hu hu1
    refine (hchern θ hθ0).trans (le_of_eq ?_)
    congr 1
    rw [exp_log hu, Talagrand.bennettH, ← hθ]
    field_simp
    ring

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- Under `SelfBounding`, `P(T ≤ ET − t) = 0` for `t > ET`, since `T ≥ 0`. -/
theorem SelfBounding.measureReal_le_sub_eq_zero (h : SelfBounding T Ti) {t : ℝ}
    (ht : ∫ y, T y ∂Measure.pi P < t) :
    (Measure.pi P).real {x | T x ≤ (∫ y, T y ∂Measure.pi P) - t} = 0 := by
  have : {x | T x ≤ (∫ y, T y ∂Measure.pi P) - t} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have := h.nonneg x
    linarith
  rw [this]
  simp

/-! ### Non-vacuity -/

/-- A non-degenerate example: the number of `true` coordinates `T(x) = #{i : xᵢ}` on `Boolⁿ`,
with `Tᵢ(x) = #{j ≠ i : xⱼ}`, satisfies `SelfBounding`. With independent Bernoulli coordinates
the lower tail bound is a Poisson-type bound for a binomial count. -/
theorem selfBounding_count (n : ℕ) :
    SelfBounding (E := fun _ : Fin n => Bool)
      (fun x => ∑ j, if x j then (1 : ℝ) else 0)
      (fun i x => ∑ j ∈ Finset.univ.erase i, if x j then (1 : ℝ) else 0) := by
  classical
  have hind : ∀ x : Fin n → Bool, ∀ j, |(if x j then (1 : ℝ) else 0)| ≤ 1 := fun x j => by
    split_ifs <;> simp
  have hdiff : ∀ (i : Fin n) (x : Fin n → Bool), (∑ j, if x j then (1 : ℝ) else 0) -
      ∑ j ∈ Finset.univ.erase i, (if x j then (1 : ℝ) else 0) = if x i then 1 else 0 :=
    fun i x => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  refine ⟨⟨measurable_of_countable _, n, fun x => ?_⟩, fun i => ⟨measurable_of_countable _, n,
    fun x => ?_⟩, fun i x a => ?_, fun i x => ?_, fun i x => ?_, fun x => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hind x j).trans ?_
    simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hind x j).trans ?_
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    exact this
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [hdiff]; split_ifs <;> simp
  · rw [hdiff]; split_ifs <;> simp
  · simp_rw [hdiff]
    exact le_rfl

/-- `ET = n Q{true}` for the count `T(x) = #{j : xⱼ}` under the product of `n` copies of `Q`. -/
theorem integral_count_true (n : ℕ) (Q : Measure Bool) [IsProbabilityMeasure Q] :
    ∫ x, (∑ j : Fin n, if x j then (1 : ℝ) else 0) ∂Measure.pi (fun _ : Fin n => Q) =
      n * Q.real {true} := by
  rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
  have : ∀ j : Fin n, ∫ x, (if x j then (1 : ℝ) else 0) ∂Measure.pi (fun _ : Fin n => Q) =
      Q.real {true} := fun j => by
    have h := integral_comp_eval (μ := fun _ : Fin n => Q) (i := j)
      (f := fun b : Bool => if b then (1 : ℝ) else 0)
      (measurable_of_countable _).aestronglyMeasurable
    rw [h, integral_fintype Integrable.of_finite]
    simp
  simp [this]

/-- Non-vacuity of the lower tail bound: for the number of successes `T` in `n` independent
trials with `Q{true} = q`, `P(T ≤ nq − t) ≤ exp(−nq h(1 − t/(nq)))` for `0 ≤ t ≤ nq`. -/
theorem measureReal_count_le_sub_le (n : ℕ) (Q : Measure Bool) [IsProbabilityMeasure Q]
    {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ n * Q.real {true}) :
    (Measure.pi fun _ : Fin n => Q).real
        {x | (∑ j, if x j then (1 : ℝ) else 0) ≤ n * Q.real {true} - t} ≤
      exp (-(n * Q.real {true}) * Talagrand.bennettH (1 - t / (n * Q.real {true}))) := by
  have hE := integral_count_true n Q
  have := (selfBounding_count n).measureReal_le_sub_le (P := fun _ => Q) ht (by rw [hE]; exact htn)
  rw [hE] at this
  exact this

/-- The example with a fair coin: there is a probability measure `Q` on `Bool` with
`Q{true} = Q{false} = 1/2`, and then `P(T ≤ n/2 − t) ≤ exp(−(n/2) h(1 − 2t/n))` for
`0 ≤ t ≤ n/2`. -/
theorem exists_measureReal_count_le_sub_le (n : ℕ) :
    ∃ Q : Measure Bool, IsProbabilityMeasure Q ∧ Q.real {true} = 1 / 2 ∧
      Q.real {false} = 1 / 2 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ n / 2 →
        (Measure.pi fun _ : Fin n => Q).real
            {x | (∑ j, if x j then (1 : ℝ) else 0) ≤ n / 2 - t} ≤
          exp (-(n / 2) * Talagrand.bennettH (1 - t / (n / 2))) := by
  obtain ⟨Q, hQ, ht, hf⟩ := exists_isProbabilityMeasure_bool (q := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨Q, hQ, ht, by rw [hf]; norm_num, fun t h0 h1 => ?_⟩
  have h := measureReal_count_le_sub_le n Q h0 (by rw [ht]; linarith)
  rw [ht] at h
  have e : (n : ℝ) * (1 / 2) = n / 2 := by ring
  rw [e] at h
  exact h

end EmpiricalProcess.EntropyMethod
