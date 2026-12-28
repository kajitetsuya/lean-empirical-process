/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ChangePointSequential

/-!
# The sequential empirical process centered at the alternatives

van der Vaart and Wellner (2023), §3.11.2, Theorem 3.11.17, second assertion (p. 557). Under
the null the observations `Xₙ₁, …, Xₙₙ` are i.i.d. `P`; under the alternative they are
independent with laws `Pₙᵢ`. The second assertion says that if, in addition to the hypotheses
of the first assertion, `‖P̄ₙf²‖_𝓕 = O(1)` for `P̄ₙ = n⁻¹ ∑ᵢ Pₙᵢ`, then
`n^{-1/2} ∑_{i ≤ ns} (δ_{Xₙᵢ} − Pₙᵢ)f` converges under `⊗ᵢ Pₙᵢ` in `ℓ^∞([0, 1] × 𝓕)` to the
Kiefer–Müller process `ℤ`. The proof reduces to the uniform convergence of the drift
`n^{-1/2} ∑_{i ≤ ns} (Pₙᵢ − P)f → (P × λ) f h 1_{[0, s]}` and Slutsky's lemma.

## Main results

* `abs_integral_sub_sub_integral_mul_le`: the expansion of `(Q − P)f − P(fg)` for one pair of
  laws, with explicit bounds (the singular part of `Q` is allowed).
* `TriangularDQM.eventually_forall_abs_sum_integral_sub_sub_le`: for general triangular scores,
  `n^{-1/2} ∑ᵢ wᵢ ((Qₙᵢ − P)f − P(f gₙᵢ)) → 0` uniformly in `f ∈ 𝓕` and `|wᵢ| ≤ 1`.
* `eventually_forall_abs_sum_integral_arrayScore_sub_le`: the covariance sums of the book's
  scores converge to `(P × λ) f h 1_{[0, s]}` uniformly on `[0, 1] × 𝓕`;
  `exists_forall_sum_integral_sq_ite_arrayScore_le`: the book's scores are uniformly square
  integrable off `{|f| ≤ M}`.
* `weakConv_seqEmpProcPi_centered_alt`: **Theorem 3.11.17, second assertion, for general
  triangular scores**.
* `weakConv_seqEmpProcPi_centered_changePoint`: **Theorem 3.11.17, second assertion**, under
  (3.11.14)–(3.11.15); `IsDonskerL2.weakConv_seqEmpProcPi_centered_changePoint` gives both
  assertions for `IsDonskerL2` classes with the Kiefer–Müller limit.
* `weakConv_seqEmpProcPi_centered_changePointArray`: the second assertion for the change-point
  alternatives of Example 3.11.18;
  `exists_weakConv_seqEmpProcPi_centered_changePointArray_ratHalfLine` is the non-vacuity example
  (rational half-line indicators, a nonzero drift).

## Deviations from the book

* As for the first assertion (`weakConv_seqEmpProcPi_changePoint`), the null convergence of the
  sequential process to a tight limit replaces the book's Donsker hypothesis, and the class has
  an integrable envelope.
* The book's `‖P‖_𝓕 < ∞` is replaced by `sup_𝓕 Pf² < ∞` (implied for `P`-Donsker classes with
  `‖P‖_𝓕 < ∞`; derived for `IsDonskerL2` classes). `‖P̄ₙf²‖_𝓕 = O(1)` is stated as
  `∑ᵢ ∫⁻ (f²)⁺ dPₙᵢ ≤ n C` for all large `n`, with `[0,∞]`-valued integrals, so that the
  integrability of `f` under `Pₙᵢ` is a consequence rather than a presupposition. The `Pₙᵢ`
  may have `P`-singular parts.
* The book's proof of the drift bound truncates at the envelope of `𝓕` and bounds the
  covariance sums by `(1/n) P sup_i |h(·, i/n) f| + (P × λ)|f hₙ − f h|`; the proof here takes a
  different route to the same bounds: it truncates `f` at `|f| ≤ M` and uses Chebyshev's
  inequality, the convergence `hₙ → h` in `L₂(P × λ)` of (3.11.15) and the absolute continuity
  of `∫ h² d(P × λ)`.
* The process in the statements is `ℤₙ − seqAlternativeShift`: the drift is set to `0` for the
  finitely many `n` at which it is unbounded on `[0, 1] × 𝓕`, and for all large `n` the
  coordinates are `n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf)`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### One pair of laws -/

section Pair

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳) [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

/-- **The expansion of `(Q − P)f − P(fg)` for one pair of laws.** With `ρ = √(dQ/dP) − 1`,
`Q^⊥` the `P`-singular part of `Q` and any truncation level `M`,
`(Q − P)f − P(fg) = P[(ρ − g/2)(ρ + 2)f] + P[ρ (g/2) f 1{|f| ≤ M}]
  + P[(g/2) 1{|f| > M} ρ f] + Q^⊥ f`, and the arithmetic–geometric mean inequality with weights
`η₁, …, η₄ > 0` bounds the four terms. -/
theorem abs_integral_sub_sub_integral_mul_le {g f : 𝒳 → ℝ} (hgm : Measurable g)
    (hg2 : MemLp g 2 P) (hfm : Measurable f) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q) (M : ℝ)
    {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hη₄ : 0 < η₄) :
    |∫ x, f x ∂Q - ∫ x, f x ∂P - ∫ x, f x * g x ∂P| ≤
      (∫ x, (rootLRDev Q P x - g x / 2) ^ 2 ∂P) / (2 * η₁) +
        η₁ * (∫ x, f x ^ 2 ∂Q + ∫ x, f x ^ 2 ∂P) +
      ((∫ x, rootLRDev Q P x ^ 2 ∂P) / (2 * η₂) + η₂ / 2 * (M ^ 2 * ∫ x, (g x / 2) ^ 2 ∂P)) +
      ((∫ x, (if |f x| ≤ M then 0 else g x / 2) ^ 2 ∂P) / (2 * η₃) +
        η₃ * (∫ x, f x ^ 2 ∂Q + ∫ x, f x ^ 2 ∂P)) +
      ((∫ x, f x ^ 2 ∂Q) / (2 * η₄) + η₄ / 2 * (Q.singularPart P).real univ) := by
  set r := likelihoodRatio Q P with hrdef
  set sr : 𝒳 → ℝ := fun x => Real.sqrt (r x) with hsrdef
  set ρ := rootLRDev Q P with hρdef
  have hsrsq : ∀ x, sr x ^ 2 = r x := fun x => Real.sq_sqrt (likelihoodRatio_nonneg _ _ x)
  have hρsr : ∀ x, ρ x = sr x - 1 := fun x => rfl
  have hs2 : MemLp sr 2 P := memLp_sqrt_likelihoodRatio Q
  have hρ2 : MemLp ρ 2 P := memLp_rootLRDev P Q
  have hg2' : MemLp (fun x => g x / 2) 2 P := memLp_div_two hg2
  have hd2 : MemLp (fun x => ρ x - g x / 2) 2 P := hρ2.sub hg2'
  -- `f √(dQ/dP) ∈ L₂(P)` with `P(f √(dQ/dP))² ≤ Qf²`
  have hfQi : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q = ENNReal.ofReal (∫ x, f x ^ 2 ∂Q) :=
    (ofReal_integral_eq_lintegral_ofReal hfQ.integrable_sq
      (ae_of_all _ fun x => sq_nonneg _)).symm
  obtain ⟨hw, hwle⟩ := memLp_two_and_integral_sq_le (μ := P)
    (hfm.mul (measurable_likelihoodRatio Q P).sqrt)
    ((lintegral_sq_mul_sqrt_likelihoodRatio_le Q P hfm).trans hfQi.le)
  rw [max_eq_left (integral_nonneg fun x => sq_nonneg _)] at hwle
  have hwle' : ∫ x, (f x * sr x) ^ 2 ∂P ≤ ∫ x, f x ^ 2 ∂Q := hwle
  have hw' : MemLp (fun x => f x * sr x) 2 P := hw
  -- the four products
  set vA : 𝒳 → ℝ := fun x => f x * sr x + f x with hvA
  set v1 : 𝒳 → ℝ := fun x => g x / 2 * (if |f x| ≤ M then f x else 0) with hv1
  set u3 : 𝒳 → ℝ := fun x => if |f x| ≤ M then 0 else g x / 2 with hu3
  set v3 : 𝒳 → ℝ := fun x => f x * sr x - f x with hv3
  have hAm : Measurable fun x => |f x| ≤ M := by
    exact (measurableSet_le (continuous_abs.measurable.comp hfm) measurable_const).mem
  have hvA2 : MemLp vA 2 P := hw'.add hfP
  have hv32 : MemLp v3 2 P := hw'.sub hfP
  have hv1m : Measurable v1 :=
    (hgm.div_const 2).mul (Measurable.ite
      (measurableSet_le (continuous_abs.measurable.comp hfm) measurable_const) hfm
      measurable_const)
  have hu3m : Measurable u3 :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hfm) measurable_const)
      measurable_const (hgm.div_const 2)
  have hv1le : ∀ x, |v1 x| ≤ |M| * |g x / 2| := fun x => by
    simp only [hv1]
    split_ifs with hx
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (abs_nonneg _)
    · simp only [mul_zero, abs_zero]; positivity
  have hv12 : MemLp v1 2 P := (hg2'.const_mul |M|).of_le hv1m.aestronglyMeasurable
    (ae_of_all _ fun x => by
      calc ‖v1 x‖ = |v1 x| := Real.norm_eq_abs _
        _ ≤ |M| * |g x / 2| := hv1le x
        _ = ‖|M| * (g x / 2)‖ := by rw [Real.norm_eq_abs, abs_mul, abs_abs])
  have hu32 : MemLp u3 2 P := hg2'.of_le hu3m.aestronglyMeasurable (ae_of_all _ fun x => by
    simp only [hu3, Real.norm_eq_abs]; split_ifs <;> simp)
  -- the singular part
  set S := Q.singularPart P with hSdef
  have hfS : MemLp f 2 S := hfQ.mono_measure (Measure.singularPart_le _ _)
  have hfSle : ∫ x, f x ^ 2 ∂S ≤ ∫ x, f x ^ 2 ∂Q :=
    integral_mono_measure (Measure.singularPart_le _ _) (ae_of_all _ fun x => sq_nonneg _)
      hfQ.integrable_sq
  have hdec := integral_eq_likelihoodRatio_add_singularPart Q P (hfQ.integrable one_le_two)
  -- integrability
  have hrf : Integrable (fun x => r x * f x) P := by
    refine (hs2.integrable_mul hw').congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply]
    rw [← hsrsq x]; ring
  have hf1 : Integrable f P := hfP.integrable one_le_two
  have hfg : Integrable (fun x => f x * g x) P := hfP.integrable_mul hg2
  have I1 : Integrable (fun x => (ρ x - g x / 2) * vA x) P := hd2.integrable_mul hvA2
  have I2 : Integrable (fun x => ρ x * v1 x) P := hρ2.integrable_mul hv12
  have I3 : Integrable (fun x => u3 x * v3 x) P := hu32.integrable_mul hv32
  -- the identity
  have hid : ∫ x, r x * f x ∂P - ∫ x, f x ∂P - ∫ x, f x * g x ∂P =
      ∫ x, (ρ x - g x / 2) * vA x ∂P + ∫ x, ρ x * v1 x ∂P + ∫ x, u3 x * v3 x ∂P := by
    have hrf1 : Integrable (fun x => r x * f x - f x) P := hrf.sub hf1
    have I12 : Integrable (fun x => (ρ x - g x / 2) * vA x + ρ x * v1 x) P := I1.add I2
    rw [← integral_add I1 I2, ← integral_add I12 I3, ← integral_sub hrf hf1,
      ← integral_sub hrf1 hfg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hvA, hv1, hu3, hv3, hρsr]
    split_ifs
    · linear_combination (-(f x)) * hsrsq x
    · linear_combination (-(f x)) * hsrsq x
  have hkey : ∫ x, f x ∂Q - ∫ x, f x ∂P - ∫ x, f x * g x ∂P =
      (∫ x, (ρ x - g x / 2) * vA x ∂P + ∫ x, ρ x * v1 x ∂P + ∫ x, u3 x * v3 x ∂P) +
        ∫ x, f x * (fun _ => (1 : ℝ)) x ∂S := by
    rw [← hid, hdec]; simp only [mul_one]; ring
  -- the bounds
  have e1 := abs_integral_mul_le_amgm hd2 hvA2 hη₁
  have e2 := abs_integral_mul_le_amgm hρ2 hv12 hη₂
  have e3 := abs_integral_mul_le_amgm hu32 hv32 hη₃
  have e4 := abs_integral_mul_le_amgm hfS (memLp_const (1 : ℝ)) hη₄
  have hvAle : ∫ x, vA x ^ 2 ∂P ≤ 2 * (∫ x, f x ^ 2 ∂Q + ∫ x, f x ^ 2 ∂P) :=
    (integral_sq_add_le hw' hfP).trans (by linarith)
  have hv3le : ∫ x, v3 x ^ 2 ∂P ≤ 2 * (∫ x, f x ^ 2 ∂Q + ∫ x, f x ^ 2 ∂P) :=
    (integral_sq_sub_le hw' hfP).trans (by linarith)
  have hv1le2 : ∫ x, v1 x ^ 2 ∂P ≤ M ^ 2 * ∫ x, (g x / 2) ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono hv12.integrable_sq (hg2'.integrable_sq.const_mul _) fun x => ?_
    have := hv1le x
    have h0 : 0 ≤ |v1 x| := abs_nonneg _
    calc v1 x ^ 2 = |v1 x| ^ 2 := (sq_abs _).symm
      _ ≤ (|M| * |g x / 2|) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = M ^ 2 * (g x / 2) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
  have hS1 : ∫ x, (fun _ => (1 : ℝ)) x ^ 2 ∂S = S.real univ := by simp
  rw [hS1] at e4
  rw [hkey]
  have t1 : η₁ / 2 * ∫ x, vA x ^ 2 ∂P ≤ η₁ * (∫ x, f x ^ 2 ∂Q + ∫ x, f x ^ 2 ∂P) := by
    nlinarith
  have t2 : η₂ / 2 * ∫ x, v1 x ^ 2 ∂P ≤ η₂ / 2 * (M ^ 2 * ∫ x, (g x / 2) ^ 2 ∂P) := by
    gcongr
  have t3 : η₃ / 2 * ∫ x, v3 x ^ 2 ∂P ≤ η₃ * (∫ x, f x ^ 2 ∂Q + ∫ x, f x ^ 2 ∂P) := by
    nlinarith
  have t4 : (∫ x, f x ^ 2 ∂S) / (2 * η₄) ≤ (∫ x, f x ^ 2 ∂Q) / (2 * η₄) := by gcongr
  set A := ∫ x, (ρ x - g x / 2) * vA x ∂P
  set B := ∫ x, ρ x * v1 x ∂P
  set D := ∫ x, u3 x * v3 x ∂P
  set E := ∫ x, f x * (fun _ => (1 : ℝ)) x ∂S
  have := abs_add_le A B
  have := abs_add_le (A + B) D
  have := abs_add_le (A + B + D) E
  linarith

end Pair

/-! ### The drift for triangular arrays -/

section Drift

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Q : ∀ n, Fin n → Measure 𝒳} [∀ n i, IsProbabilityMeasure (Q n i)] {g : ∀ n, Fin n → 𝒳 → ℝ}
  {σ2 : ℝ}

/-- **The drift of a triangular array, uniformly** (the deterministic step of the second
assertion of Theorem 3.11.17, van der Vaart and Wellner (2023), p. 557, for general scores).
Let `TriangularDQM P Q g σ²` hold with i.i.d. null laws `P`. Let `𝓕` be a class of measurable
functions with `sup_𝓕 Pf² ≤ C` and, eventually, `sup_𝓕 P̄ₙf² ≤ C` for the average
`P̄ₙ = n⁻¹ ∑ᵢ Qₙᵢ` (both as `[0,∞]`-valued integrals `∫⁻ (f²)⁺`), and suppose the scores are
uniformly square integrable off the sets `{|f| ≤ M}`: for every `δ > 0` there is `M` with
`∑ᵢ P gₙᵢ² 1{|f| > M} ≤ δ` for all `f ∈ 𝓕` and all large `n`. Then
`n^{-1/2} ∑ᵢ wᵢ ((Qₙᵢ − P)f − P(f gₙᵢ)) → 0` uniformly over `f ∈ 𝓕` and weights `|wᵢ| ≤ 1`
(in particular over the partial sums `i < ⌊ns⌋`).

The proof expands `(Qₙᵢ − P)f − P(f gₙᵢ)` as in `abs_integral_sub_sub_integral_mul_le` (the
book's proof of Theorem 3.11.12 extended to the array); the `P`-singular parts of the `Qₙᵢ` are
allowed and contribute at most `(P̄ₙf²)^{1/2} (∑ᵢ Qₙᵢ^⊥(𝒳))^{1/2}`. For the book's scores
`n^{-1/2} h(·, i/n)` the uniform square integrability follows from (3.11.15)
(`exists_forall_sum_integral_sq_ite_arrayScore_le`). -/
theorem TriangularDQM.eventually_forall_abs_sum_integral_sub_sub_le
    (hT : TriangularDQM (fun n (_ : Fin n) => P) Q g σ2) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {C : ℝ}
    (hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hQ2 : ∀ᶠ n : ℕ in atTop, ∀ f ∈ 𝓕,
      ∑ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q n i ≤ n * ENNReal.ofReal C)
    (hui : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop, ∀ f ∈ 𝓕,
      ∑ i, ∫ x, (if |f x| ≤ M then 0 else g n i x) ^ 2 ∂P ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f ∈ 𝓕, ∀ w : Fin n → ℝ, (∀ i, |w i| ≤ 1) →
      |(√(n : ℝ))⁻¹ * ∑ i, w i *
        (∫ x, f x ∂Q n i - ∫ x, f x ∂P - ∫ x, f x * g n i x ∂P)| ≤ ε := by
  set C₀ := max C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have hσ := hT.nonneg_variance
  set θ : ℝ := ε / (25 * (C₀ + 1)) with hθdef
  have hθ : 0 < θ := by positivity
  have hθC : 5 * θ * C₀ ≤ ε / 5 := by
    have h1 : θ * (25 * (C₀ + 1)) = ε := by rw [hθdef]; field_simp
    nlinarith
  -- the vanishing sums
  have ha := hT.tendsto_sum_integral_sq_rootLRDev_sub
  have hS : Tendsto (fun n => ∑ i, ((Q n i).singularPart P).real univ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hT.tendsto_sum_toReal_dqmDefect
      (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => measureReal_nonneg) ?_
    filter_upwards [hT.eventually_dqmDefect_ne_top] with n hn
    exact Finset.sum_le_sum fun i _ => ENNReal.toReal_mono (hn i)
      (singularPart_univ_le_dqmDefect P (Q n i) (g n i))
  obtain ⟨M, hM⟩ := hui (8 * θ * (ε / 5)) (by positivity)
  set K : ℝ := 1 + (σ2 + 1) / 4 + M ^ 2 * (σ2 + 1) / 8 with hKdef
  have hK : 0 ≤ K := by positivity
  have hsq : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * K) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const K
  filter_upwards [(tendsto_order.1 ha).2 _ (by positivity : (0 : ℝ) < 2 * θ * (ε / 5)),
    (tendsto_order.1 ha).2 _ one_pos,
    (tendsto_order.1 hS).2 _ (by positivity : (0 : ℝ) < 2 * θ * (ε / 5)),
    (tendsto_order.1 hT.tendsto_variance).2 _ (lt_add_one σ2),
    (tendsto_order.1 hsq).2 _ (by positivity : (0 : ℝ) < ε / 5), hM, hQ2,
    eventually_ge_atTop 1] with n hA hA1 hSn hV hKn hMn hQn hn f hf w hw
  have hfm := hFm f hf
  set q : ℝ := √(n : ℝ) with hqdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < q := Real.sqrt_pos.2 hn0
  have hnq : (n : ℝ) = q ^ 2 := (Real.sq_sqrt hn0.le).symm
  obtain ⟨hfP, hPF⟩ := memLp_two_and_integral_sq_le hfm (hP2 f hf)
  have hQle : (n : ℝ≥0∞) * ENNReal.ofReal C ≤ ENNReal.ofReal (n * C₀) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr
    exact le_max_left _ _
  have hQi : ∀ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q n i ≤ ENNReal.ofReal (n * C₀) := by
    intro i
    exact (Finset.single_le_sum (f := fun i => ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q n i)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans ((hQn f hf).trans hQle)
  have hfQ : ∀ i, MemLp f 2 (Q n i) := fun i => (memLp_two_and_integral_sq_le hfm (hQi i)).1
  have hSQ : ∑ i, ∫ x, f x ^ 2 ∂Q n i ≤ q ^ 2 * C₀ := by
    have hfin : ∀ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q n i ≠ ∞ := fun i =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQi i)
    have he : ∀ i, ∫ x, f x ^ 2 ∂Q n i = (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q n i).toReal :=
      fun i => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
        (hfm.pow_const 2).aestronglyMeasurable
    simp_rw [he]
    rw [← ENNReal.toReal_sum fun i _ => hfin i, ← hnq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((hQn f hf).trans hQle)
  -- the bound for each `i`
  have hb := fun i => abs_integral_sub_sub_integral_mul_le P (Q n i) (hT.measurable n i)
    (hT.memLp n i) hfm hfP (hfQ i) M (η₁ := θ / q) (η₂ := 1) (η₃ := θ / q) (η₄ := q / θ)
    (by positivity) one_pos (by positivity) (by positivity)
  set a : Fin n → ℝ := fun i => ∫ x, (rootLRDev (Q n i) P x - g n i x / 2) ^ 2 ∂P
  set ρ2 : Fin n → ℝ := fun i => ∫ x, rootLRDev (Q n i) P x ^ 2 ∂P
  set G4 : Fin n → ℝ := fun i => ∫ x, (g n i x / 2) ^ 2 ∂P
  set U : Fin n → ℝ := fun i => ∫ x, (if |f x| ≤ M then 0 else g n i x / 2) ^ 2 ∂P
  set QF : Fin n → ℝ := fun i => ∫ x, f x ^ 2 ∂Q n i
  set SS : Fin n → ℝ := fun i => ((Q n i).singularPart P).real univ
  set PF := ∫ x, f x ^ 2 ∂P
  -- the summed pieces
  have hU : ∑ i, U i = (∑ i, ∫ x, (if |f x| ≤ M then 0 else g n i x) ^ 2 ∂P) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    split_ifs <;> ring
  have hG4 : ∑ i, G4 i = (∑ i, ∫ x, g n i x ^ 2 ∂P) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  have hρ2 : ∑ i, ρ2 i ≤ 2 * (∑ i, a i) + 2 * ∑ i, G4 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := integral_sq_add_le (hT.memLp_rootLRDev_sub n i) (memLp_div_two (hT.memLp n i))
    simpa only [sub_add_cancel] using this
  have hK' : (∑ i, ρ2 i) / 2 + 1 / 2 * (M ^ 2 * ∑ i, G4 i) ≤ K := by
    have hsa : ∑ i, a i ≤ 1 := hA1.le
    have hg : ∑ i, G4 i ≤ (σ2 + 1) / 4 := by rw [hG4]; linarith
    have hg0 : 0 ≤ ∑ i, G4 i := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
    have : M ^ 2 * ∑ i, G4 i ≤ M ^ 2 * ((σ2 + 1) / 4) := by gcongr
    rw [hKdef]
    linarith
  have hsum : ∑ i, (a i / (2 * (θ / q)) + θ / q * (QF i + PF) +
      (ρ2 i / (2 * 1) + 1 / 2 * (M ^ 2 * G4 i)) +
      (U i / (2 * (θ / q)) + θ / q * (QF i + PF)) +
      (QF i / (2 * (q / θ)) + q / θ / 2 * SS i)) =
      (∑ i, a i) / (2 * (θ / q)) + θ / q * ((∑ i, QF i) + q ^ 2 * PF) +
      ((∑ i, ρ2 i) / 2 + 1 / 2 * (M ^ 2 * ∑ i, G4 i)) +
      ((∑ i, U i) / (2 * (θ / q)) + θ / q * ((∑ i, QF i) + q ^ 2 * PF)) +
      ((∑ i, QF i) / (2 * (q / θ)) + q / θ / 2 * ∑ i, SS i) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hnq]
  have hle : |q⁻¹ * ∑ i, w i * (∫ x, f x ∂Q n i - ∫ x, f x ∂P - ∫ x, f x * g n i x ∂P)| ≤
      q⁻¹ * ∑ i, (a i / (2 * (θ / q)) + θ / q * (QF i + PF) +
        (ρ2 i / (2 * 1) + 1 / 2 * (M ^ 2 * G4 i)) +
        (U i / (2 * (θ / q)) + θ / q * (QF i + PF)) +
        (QF i / (2 * (q / θ)) + q / θ / 2 * SS i)) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hq)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (inv_nonneg.2 hq.le)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw i)).trans (hb i)
  rw [hsum] at hle
  refine hle.trans ?_
  have hQF : ∑ i, QF i ≤ q ^ 2 * C₀ := hSQ
  have hQF0 : 0 ≤ ∑ i, QF i := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  have hPF0 : 0 ≤ PF := integral_nonneg fun x => sq_nonneg _
  have hUle : ∑ i, U i ≤ 2 * θ * (ε / 5) := by rw [hU]; linarith [hMn f hf]
  have hexp : q⁻¹ * ((∑ i, a i) / (2 * (θ / q)) + θ / q * ((∑ i, QF i) + q ^ 2 * PF) +
      ((∑ i, ρ2 i) / 2 + 1 / 2 * (M ^ 2 * ∑ i, G4 i)) +
      ((∑ i, U i) / (2 * (θ / q)) + θ / q * ((∑ i, QF i) + q ^ 2 * PF)) +
      ((∑ i, QF i) / (2 * (q / θ)) + q / θ / 2 * ∑ i, SS i)) =
      (∑ i, a i) / (2 * θ) + 2 * (θ * ((∑ i, QF i) + q ^ 2 * PF) / q ^ 2) +
      q⁻¹ * ((∑ i, ρ2 i) / 2 + 1 / 2 * (M ^ 2 * ∑ i, G4 i)) + (∑ i, U i) / (2 * θ) +
      θ * (∑ i, QF i) / (2 * q ^ 2) + (∑ i, SS i) / (2 * θ) := by
    field_simp
    ring
  rw [hexp]
  have b1 : (∑ i, a i) / (2 * θ) ≤ ε / 5 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have b2 : θ * ((∑ i, QF i) + q ^ 2 * PF) / q ^ 2 ≤ 2 * θ * C₀ := by
    rw [div_le_iff₀ (by positivity)]
    have : θ * ((∑ i, QF i) + q ^ 2 * PF) ≤ θ * (q ^ 2 * C₀ + q ^ 2 * C₀) := by gcongr
    linarith
  have b3 : q⁻¹ * ((∑ i, ρ2 i) / 2 + 1 / 2 * (M ^ 2 * ∑ i, G4 i)) ≤ ε / 5 :=
    (mul_le_mul_of_nonneg_left hK' (inv_nonneg.2 hq.le)).trans hKn.le
  have b4 : (∑ i, U i) / (2 * θ) ≤ ε / 5 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have b5 : θ * (∑ i, QF i) / (2 * q ^ 2) ≤ θ * C₀ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : θ * (∑ i, QF i) ≤ θ * (q ^ 2 * C₀) := by gcongr
    linarith
  have b6 : (∑ i, SS i) / (2 * θ) ≤ ε / 5 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hθC0 : 0 ≤ θ * C₀ := by positivity
  linarith

end Drift

/-! ### The book's scores `n^{-1/2} h(·, i/n)` -/

section BookDrift

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {h : 𝒳 → ℝ → ℝ}

/-- **The covariance limit of Theorem 3.11.17, uniformly** (van der Vaart and Wellner (2023),
p. 557, second part of the proof of the second assertion): under (3.11.15) with `h ∈ L₂(P × λ)`
jointly measurable with `L₂(P)` slices, and for a class of measurable functions with
`sup_𝓕 Pf² ≤ C`,
`n⁻¹ ∑_{i < ⌊ns⌋} P f h(·, (i+1)/n) → (P × λ) f h 1_{[0, s]}` uniformly in `(s, f) ∈ [0, 1] × 𝓕`
(the pointwise form is `tendsto_cov_arrayScore`). The book bounds the difference by
`(1/n) P sup_i |h(·, i/n) f| + (P × λ)|f hₙ − f h|`; the proof here takes a different route to
the same bound, through `(P × λ) f (hₙ − h) 1_{[0, ⌊ns⌋/n]}` and `(P × λ) f h 1_{(⌊ns⌋/n, s]}`
with the Cauchy–Schwarz inequality. -/
theorem eventually_forall_abs_sum_integral_arrayScore_sub_le
    (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (h15 : TendstoStepApprox P h) {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f) {C : ℝ}
    (hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ f ∈ 𝓕,
      |(√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) *
          ∫ x, f x * arrayScore h n i x ∂P -
        ∫ z, f z.1 * h z.1 z.2 * (if z.2 ≤ s then (1 : ℝ) else 0)
          ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))| ≤ ε := by
  set lam : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hlam
  have : IsProbabilityMeasure lam := ⟨by simp [hlam]⟩
  set ν₂ := P.prod lam with hν₂
  set C₀ := max C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  set K2 : ℝ := ∫ z, h z.1 z.2 ^ 2 ∂ν₂ with hK2def
  have hK2 : 0 ≤ K2 := integral_nonneg fun z => sq_nonneg _
  have hh2' : MemLp (fun z : 𝒳 × ℝ => h z.1 z.2) 2 ν₂ := hh2
  have hD := eventually_memLp_sub_and_tendsto_integral_sq
    (f := fun n => Function.uncurry (stepApprox h n)) (measurable_stepApprox hhm) hh2 h15
  set η : ℝ := ε / (2 * (K2 + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηK : η / 2 * K2 ≤ ε / 4 := by
    have h1 : η * (2 * (K2 + 1)) = ε := by rw [hηdef]; field_simp
    nlinarith
  have hE1 := eventually_forall_abs_integral_mul_le hD.1 hD.2 hC₀0 (half_pos hε)
  have hN : ∀ᶠ n : ℕ in atTop, C₀ * (1 / (n : ℝ)) / (2 * η) ≤ ε / 4 := by
    have : Tendsto (fun n : ℕ => C₀ * (1 / (n : ℝ)) / (2 * η)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul C₀).div_const (2 * η)
    exact (tendsto_order.1 this).2 _ (by positivity) |>.mono fun n hn => hn.le
  filter_upwards [hE1, hD.1, hN, eventually_ge_atTop 1] with n h1 h3 hNn h4 s hs f hf
  have hfm := hFm f hf
  obtain ⟨hf2, hPF⟩ := memLp_two_and_integral_sq_le hfm (hP2 f hf)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
  -- `f 1_{[0, r]} ∈ L₂(P × λ)` with `(P × λ)(f 1_{[0, r]})² ≤ Pf²`
  have hfw : ∀ r : ℝ, MemLp (fun z : 𝒳 × ℝ => f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0)) 2 ν₂ := by
    intro r
    refine (hf2.comp_fst lam).of_le ((hfm.comp measurable_fst).mul
      ((measurable_const.ite measurableSet_Iic measurable_const).comp
        measurable_snd)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> simp)
  have hfst : ∫ z, f z.1 ^ 2 ∂ν₂ = ∫ x, f x ^ 2 ∂P := by
    have := integral_prod_mul (μ := P) (ν := lam) (fun x => f x ^ 2) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, smul_eq_mul, probReal_univ] at this
    exact this
  have hfwsq : ∀ r : ℝ, ∫ z, (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0)) ^ 2 ∂ν₂ ≤ C₀ :=
    fun r => (integral_mono (hfw r).integrable_sq (hf2.comp_fst lam).integrable_sq fun z => by
      simp only; split_ifs <;> simp [sq_nonneg]).trans (hfst ▸ hPF)
  set r : ℝ := (⌊(n : ℝ) * s⌋₊ : ℝ) / n with hr
  have hrs : r ≤ s ∧ s - r ≤ 1 / n := by
    refine ⟨?_, ?_⟩
    · rw [hr, div_le_iff₀ hn0]
      have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hs.1)
      linarith [mul_comm (n : ℝ) s]
    · have := Nat.lt_floor_add_one ((n : ℝ) * s)
      rw [hr, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0, mul_comm]
      linarith
  set U2 : 𝒳 × ℝ → ℝ := fun z => f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0) -
    f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0) with hU2
  have hU2m : MemLp U2 2 ν₂ := (hfw r).sub (hfw s)
  have hU2le : ∫ z, U2 z ^ 2 ∂ν₂ ≤ C₀ * (1 / n) :=
    (integral_sq_mul_indicator_sub_le hrs.1).trans (mul_le_mul hPF hrs.2
      (by linarith [hrs.1]) hC₀0)
  rw [sum_integral_arrayScore_eq hhm hslice2 hfm hf2 h4]
  have b1 := h1 _ (hfw r) (hfwsq r)
  have b2 := abs_integral_mul_le_amgm hU2m hh2' hη
  have i1 : Integrable (fun z : 𝒳 × ℝ => (stepApprox h n z.1 z.2 - h z.1 z.2) *
      (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0))) ν₂ := h3.integrable_mul (hfw _)
  have i2 : Integrable (fun z : 𝒳 × ℝ => h z.1 z.2 *
      (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0))) ν₂ := hh2'.integrable_mul (hfw _)
  have i3 : Integrable (fun z : 𝒳 × ℝ => h z.1 z.2 *
      (f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0))) ν₂ := hh2'.integrable_mul (hfw s)
  have hdec : ∫ z, f z.1 * stepApprox h n z.1 z.2 * (if z.2 ≤ r then (1 : ℝ) else 0) ∂ν₂ -
      ∫ z, f z.1 * h z.1 z.2 * (if z.2 ≤ s then (1 : ℝ) else 0) ∂ν₂ =
      ∫ z, (stepApprox h n z.1 z.2 - h z.1 z.2) *
        (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0)) ∂ν₂ +
        ∫ z, U2 z * h z.1 z.2 ∂ν₂ := by
    have e1 : ∫ z, f z.1 * stepApprox h n z.1 z.2 * (if z.2 ≤ r then (1 : ℝ) else 0) ∂ν₂ =
        ∫ z, ((stepApprox h n z.1 z.2 - h z.1 z.2) *
          (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0)) +
          h z.1 z.2 * (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0))) ∂ν₂ :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    have e2 : ∫ z, f z.1 * h z.1 z.2 * (if z.2 ≤ s then (1 : ℝ) else 0) ∂ν₂ =
        ∫ z, h z.1 z.2 * (f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0)) ∂ν₂ :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    have e3 : ∫ z, U2 z * h z.1 z.2 ∂ν₂ =
        ∫ z, (h z.1 z.2 * (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0)) -
          h z.1 z.2 * (f z.1 * (if z.2 ≤ s then (1 : ℝ) else 0))) ∂ν₂ :=
      integral_congr_ae (ae_of_all _ fun z => by simp only [hU2]; ring)
    rw [e1, e2, e3, integral_add i1 i2, integral_sub i2 i3]
    ring
  rw [hdec]
  have b3 : (∫ z, U2 z ^ 2 ∂ν₂) / (2 * η) ≤ ε / 4 :=
    (div_le_div_of_nonneg_right hU2le (by positivity)).trans hNn
  have b4 : η / 2 * ∫ z, h z.1 z.2 ^ 2 ∂ν₂ ≤ ε / 4 := hηK
  calc _ ≤ |∫ z, (stepApprox h n z.1 z.2 - h z.1 z.2) *
          (f z.1 * (if z.2 ≤ r then (1 : ℝ) else 0)) ∂ν₂| +
        |∫ z, U2 z * h z.1 z.2 ∂ν₂| := abs_add_le _ _
    _ ≤ ε / 2 + (ε / 4 + ε / 4) := add_le_add b1 (b2.trans (add_le_add b3 b4))
    _ = ε := by ring

omit [IsProbabilityMeasure P] in
/-- **The scores `n^{-1/2} h(·, i/n)` are uniformly square integrable off `{|f| ≤ M}`**: under
(3.11.15) with `h ∈ L₂(P × λ)` jointly measurable with `L₂(P)` slices, and for a class of
measurable functions with `sup_𝓕 Pf² ≤ C`, for every `δ > 0` there is `M` such that
`n⁻¹ ∑ᵢ P h(·, (i+1)/n)² 1{|f| > M} ≤ δ` for all `f ∈ 𝓕` and all large `n`. This is the
hypothesis `hui` of `TriangularDQM.eventually_forall_abs_sum_integral_sub_sub_le`; the proof
uses `hₙ → h` in `L₂(P × λ)`, Chebyshev's inequality `P(|f| > M) ≤ C/M²` and the absolute
continuity of `∫ h² d(P × λ)`. -/
theorem exists_forall_sum_integral_sq_ite_arrayScore_le
    (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (h15 : TendstoStepApprox P h) {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f) {C : ℝ}
    (hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f ∈ 𝓕,
      ∑ i : Fin n, ∫ x, (if |f x| ≤ M then 0 else arrayScore h n i x) ^ 2 ∂P ≤ δ := by
  set lam : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hlam
  have hlam1 : lam univ = 1 := by simp [hlam]
  have : IsProbabilityMeasure lam := ⟨hlam1⟩
  set ν₂ := P.prod lam with hν₂
  set C₀ := max C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have hh2' : MemLp (fun z : 𝒳 × ℝ => h z.1 z.2) 2 ν₂ := hh2
  -- absolute continuity of `∫ h² d(P × λ)`
  have hfin : ∫⁻ z, ENNReal.ofReal (h z.1 z.2 ^ 2) ∂ν₂ ≠ ∞ :=
    hh2'.integrable_sq.lintegral_lt_top.ne
  obtain ⟨δ', hδ', hac⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ε := ENNReal.ofReal (δ / 4)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨τ, hτ0, hτpos, hτlt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ'
  have hτ : 0 < τ := ENNReal.ofReal_pos.1 hτpos
  set M : ℝ := Real.sqrt ((C₀ + 1) / τ) with hMdef
  have hM2 : M ^ 2 = (C₀ + 1) / τ := Real.sq_sqrt (by positivity)
  have hM2pos : 0 < M ^ 2 := by rw [hM2]; positivity
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨M, ?_⟩
  have hD := eventually_memLp_sub_and_tendsto_integral_sq
    (f := fun n => Function.uncurry (stepApprox h n)) (measurable_stepApprox hhm) hh2 h15
  filter_upwards [hD.1, (tendsto_order.1 hD.2).2 (δ / 4) (by positivity),
    eventually_ge_atTop 1] with n h1 h2 hn f hf
  have hfm := hFm f hf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the set `{|f| > M}` has small measure
  set A : Set 𝒳 := {x | M < |f x|} with hA
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hfm)
  have hPA : P A ≤ ENNReal.ofReal τ := by
    have hsub : A ⊆ {x | ENNReal.ofReal (M ^ 2) ≤ ENNReal.ofReal (f x ^ 2)} := fun x hx => by
      refine ENNReal.ofReal_le_ofReal ?_
      have : M < |f x| := hx
      rw [← sq_abs (f x)]
      exact pow_le_pow_left₀ hM0 this.le 2
    calc P A ≤ P {x | ENNReal.ofReal (M ^ 2) ≤ ENNReal.ofReal (f x ^ 2)} := measure_mono hsub
      _ ≤ (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P) / ENNReal.ofReal (M ^ 2) :=
          meas_ge_le_lintegral_div
            (ENNReal.measurable_ofReal.comp (hfm.pow_const 2)).aemeasurable
            (ENNReal.ofReal_pos.2 hM2pos).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C₀ / ENNReal.ofReal (M ^ 2) :=
          ENNReal.div_le_div_right ((hP2 f hf).trans
            (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
      _ = ENNReal.ofReal (C₀ / M ^ 2) := (ENNReal.ofReal_div_of_pos hM2pos).symm
      _ ≤ ENNReal.ofReal τ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hM2, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  set B : Set (𝒳 × ℝ) := A ×ˢ univ with hB
  have hBm : MeasurableSet B := hAm.prod MeasurableSet.univ
  have hνB : ν₂ B < δ' := by
    rw [hB, hν₂, Measure.prod_prod, hlam1, mul_one]
    exact hPA.trans_lt hτlt
  have htail : ∫ z, (if |f z.1| ≤ M then 0 else h z.1 z.2) ^ 2 ∂ν₂ ≤ δ / 4 := by
    have hpt : ∀ z : 𝒳 × ℝ, ENNReal.ofReal ((if |f z.1| ≤ M then 0 else h z.1 z.2) ^ 2) =
        B.indicator (fun z => ENNReal.ofReal (h z.1 z.2 ^ 2)) z := fun z => by
      by_cases hz : |f z.1| ≤ M
      · have : z ∉ B := fun hzB => absurd hz (not_le.2 hzB.1)
        simp [hz, this]
      · have : z ∈ B := ⟨not_le.1 hz, trivial⟩
        simp [hz, this]
    have hm : Measurable fun z : 𝒳 × ℝ => (if |f z.1| ≤ M then 0 else h z.1 z.2) ^ 2 :=
      (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
        (hfm.comp measurable_fst)) measurable_const) measurable_const hhm).pow_const 2
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _)
      hm.aestronglyMeasurable]
    simp_rw [hpt]
    rw [lintegral_indicator hBm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hac B hνB).le
  -- the sum as an integral over `P × λ`
  have hGm : Measurable (Function.uncurry fun x t => (if |f x| ≤ M then 0 else h x t) ^ 2) :=
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (hfm.comp measurable_fst)) measurable_const) measurable_const hhm).pow_const 2
  have hGi : ∀ i : Fin n, Integrable
      (fun x => (if |f x| ≤ M then 0 else h x ((((i : ℕ) : ℝ) + 1) / n)) ^ 2) P := fun i =>
    (hslice2 _ (mem_Icc_succ_div i)).integrable_sq.mono
      (hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs]
        split_ifs <;> simp [sq_nonneg])
  have hsum : ∑ i : Fin n, ∫ x, (if |f x| ≤ M then 0 else arrayScore h n i x) ^ 2 ∂P =
      ∫ z, (if |f z.1| ≤ M then 0 else stepApprox h n z.1 z.2) ^ 2 ∂ν₂ := by
    have := integral_prod_natCeil_eq (P := P) hn
      (G := fun x t => (if |f x| ≤ M then 0 else h x t) ^ 2) hGm
      (fun x t => sq_nonneg _) hGi
    refine Eq.trans ?_ this.symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [arrayScore]
    split_ifs
    · simp
    · rw [div_pow, Real.sq_sqrt hn0.le]; ring
  rw [hsum]
  -- `(if c then 0 else a)² ≤ 2(a − b)² + 2(if c then 0 else b)²`
  have hm2 : MemLp (fun z : 𝒳 × ℝ => if |f z.1| ≤ M then 0 else h z.1 z.2) 2 ν₂ :=
    hh2'.of_le (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (hfm.comp measurable_fst)) measurable_const) measurable_const hhm).aestronglyMeasurable
      (ae_of_all _ fun z => by simp only [Real.norm_eq_abs]; split_ifs <;> simp)
  have hm1 : Measurable fun z : 𝒳 × ℝ => (if |f z.1| ≤ M then 0 else stepApprox h n z.1 z.2) ^ 2 :=
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (hfm.comp measurable_fst)) measurable_const) measurable_const
      (measurable_stepApprox hhm n)).pow_const 2
  have hI1 : Integrable (fun z : 𝒳 × ℝ => (stepApprox h n z.1 z.2 - h z.1 z.2) ^ 2) ν₂ :=
    h1.integrable_sq
  have hI2 : Integrable (fun z : 𝒳 × ℝ => (if |f z.1| ≤ M then 0 else h z.1 z.2) ^ 2) ν₂ :=
    hm2.integrable_sq
  have h2' : ∫ z, (stepApprox h n z.1 z.2 - h z.1 z.2) ^ 2 ∂ν₂ ≤ δ / 4 := h2.le
  have hint : Integrable (fun z : 𝒳 × ℝ => 2 * (stepApprox h n z.1 z.2 - h z.1 z.2) ^ 2 +
      2 * (if |f z.1| ≤ M then 0 else h z.1 z.2) ^ 2) ν₂ :=
    (hI1.const_mul 2).add (hI2.const_mul 2)
  calc ∫ z, (if |f z.1| ≤ M then 0 else stepApprox h n z.1 z.2) ^ 2 ∂ν₂
      ≤ ∫ z, (2 * (stepApprox h n z.1 z.2 - h z.1 z.2) ^ 2 +
          2 * (if |f z.1| ≤ M then 0 else h z.1 z.2) ^ 2) ∂ν₂ :=
        integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hint
          (ae_of_all _ fun z => by
            simp only
            split_ifs
            · nlinarith [sq_nonneg (stepApprox h n z.1 z.2 - h z.1 z.2)]
            · nlinarith [sq_nonneg (stepApprox h n z.1 z.2 - 2 * h z.1 z.2)])
    _ = 2 * ∫ z, (stepApprox h n z.1 z.2 - h z.1 z.2) ^ 2 ∂ν₂ +
          2 * ∫ z, (if |f z.1| ≤ M then 0 else h z.1 z.2) ^ 2 ∂ν₂ := by
        rw [integral_add (hI1.const_mul 2) (hI2.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (δ / 4) + 2 * (δ / 4) := by linarith
    _ = δ := by ring

end BookDrift

/-! ### The process centered at the alternatives -/

section Process

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Q : ∀ n, Fin n → Measure 𝒳} [∀ n i, IsProbabilityMeasure (Q n i)] {g : ∀ n, Fin n → 𝒳 → ℝ}
  {σ2 : ℝ} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

variable (P Q) in
/-- **The drift of the sequential empirical process under the alternatives**:
`(s, f) ↦ n^{-1/2} ∑_{i < ⌊ns⌋} (Qₙᵢ − P)f` as an element of `ℓ^∞([0, 1] × 𝓕)` when it is
bounded, and `0` otherwise (the library's `i ∈ Fin n` is the book's `i + 1`). Under the
hypotheses of `weakConv_seqEmpProcPi_centered_alt` it is bounded for all large `n`. -/
noncomputable def seqAlternativeShift (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) :
    LInf (Set.Icc (0 : ℝ) 1 × 𝓕) := by
  classical
  exact if hb : BddAbove (range fun p : Set.Icc (0 : ℝ) 1 × 𝓕 =>
      ‖(√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)‖) then
    ⟨fun p => (√(n : ℝ))⁻¹ * ∑ i : Fin n,
      (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P), memℓp_infty_iff.2 hb⟩
  else 0

omit [IsProbabilityMeasure P] [∀ n i, IsProbabilityMeasure (Q n i)] in
/-- On the event that the drift is bounded, `seqAlternativeShift` is the drift. -/
theorem seqAlternativeShift_apply {n : ℕ}
    (hb : BddAbove (range fun p : Set.Icc (0 : ℝ) 1 × 𝓕 =>
      ‖(√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)‖))
    (p : Set.Icc (0 : ℝ) 1 × 𝓕) :
    seqAlternativeShift P Q 𝓕 n p = (√(n : ℝ))⁻¹ * ∑ i : Fin n,
      (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P) := by
  unfold seqAlternativeShift
  split_ifs
  rfl

omit [IsProbabilityMeasure P] [∀ n i, IsProbabilityMeasure (Q n i)] in
/-- `ℤₙ − n^{-1/2} ∑_{i < ⌊ns⌋} (Qₙᵢ − P)f = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xₙᵢ) − Qₙᵢf)`. -/
theorem seqEmpProcPi_sub_seqAlternativeShift_apply (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ}
    (hb : BddAbove (range fun p : Set.Icc (0 : ℝ) 1 × 𝓕 =>
      ‖(√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)‖))
    (y : Fin n → 𝒳) (p : Set.Icc (0 : ℝ) 1 × 𝓕) :
    (seqEmpProcPi P hGi hG n y - seqAlternativeShift P Q 𝓕 n) p = (√(n : ℝ))⁻¹ * ∑ i : Fin n,
      (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        ((p.2 : 𝒳 → ℝ) (y i) - ∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i) := by
  rw [FunLike.coe_sub, Pi.sub_apply, seqEmpProcPi_apply, seqAlternativeShift_apply hb, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Theorem 3.11.17, second assertion, for general triangular scores** (van der Vaart and
Wellner (2023), p. 557). Under the hypotheses of the first assertion
(`weakConv_seqEmpProcPi_alt`: `TriangularDQM P Q g σ²` with i.i.d. null laws `P`, `ℤₙ ⇝ ν`
under `Pⁿ` with `ν` tight), suppose in addition that `sup_𝓕 Pf² ≤ C`, that eventually
`sup_𝓕 P̄ₙf² ≤ C` for `P̄ₙ = n⁻¹ ∑ᵢ Qₙᵢ` (the book's `‖P̄ₙf²‖_𝓕 = O(1)`), that the scores are
uniformly square integrable off `{|f| ≤ M}` (`hui`), and that the covariance sums converge
uniformly: `n^{-1/2} ∑_{i < ⌊ns⌋} P f gₙᵢ → c(s, f)` uniformly on `[0, 1] × 𝓕`. Then the drift
`n^{-1/2} ∑_{i < ⌊ns⌋} (Qₙᵢ − P)f` converges to `c` in `ℓ^∞([0, 1] × 𝓕)`, and under
`⊗ᵢ Qₙᵢ` the process `n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xₙᵢ) − Qₙᵢf)` (that is,
`ℤₙ − seqAlternativeShift`, whose coordinates have this form for all large `n`) converges in
`ℓ^∞([0, 1] × 𝓕)` to the null limit `ν`.

The book's form, with `gₙᵢ = n^{-1/2} h(·, i/n)` under (3.11.14)–(3.11.15), is
`weakConv_seqEmpProcPi_centered_changePoint`, where `hui` and the uniform covariance convergence
are proved. -/
theorem weakConv_seqEmpProcPi_centered_alt (hT : TriangularDQM (fun n (_ : Fin n) => P) Q g σ2)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {C : ℝ}
    (hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hQ2 : ∀ᶠ n : ℕ in atTop, ∀ f ∈ 𝓕,
      ∑ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q n i ≤ n * ENNReal.ofReal C)
    (hui : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop, ∀ f ∈ 𝓕,
      ∑ i, ∫ x, (if |f x| ≤ M then 0 else g n i x) ^ 2 ∂P ≤ δ)
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {c : ℝ → (𝒳 → ℝ) → ℝ}
    (hcu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ 𝓕,
      |(√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) *
        ∫ x, f x * g n i x ∂P - c s f| ≤ ε)
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hν : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (seqEmpProcPi P hGi hG) atTop ν)
    {cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)} (hcv : ∀ p, cv p = c p.1 p.2) :
    Tendsto (seqAlternativeShift P Q 𝓕) atTop (𝓝 cv) ∧
    (∀ᶠ n in atTop, ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕, seqAlternativeShift P Q 𝓕 n p =
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)) ∧
    (∀ᶠ n in atTop, ∀ (y : Fin n → 𝒳) (p : Set.Icc (0 : ℝ) 1 × 𝓕),
      (seqEmpProcPi P hGi hG n y - seqAlternativeShift P Q 𝓕 n) p = (√(n : ℝ))⁻¹ *
        ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          ((p.2 : 𝒳 → ℝ) (y i) - ∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i)) ∧
    WeakConv (fun n => Measure.pi (Q n))
      (fun n y => seqEmpProcPi P hGi hG n y - seqAlternativeShift P Q 𝓕 n) atTop ν := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    (memLp_two_and_integral_sq_le (hFm f hf) (hP2 f hf)).1
  have hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ 𝓕, Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ *
      ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * s⌋₊ then (1 : ℝ) else 0) *
        ∫ x, f x * g n i x ∂P) atTop (𝓝 (c s f)) := by
    intro s hs f hf
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcu (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact (hn s hs f hf).trans_lt (half_lt_self hε)
  have halt := (weakConv_seqEmpProcPi_alt hT hFm hf2 hGi hG hc hνt hν hcv).2
  -- the drift converges uniformly
  have hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕,
      |(√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P) - cv p| ≤ ε := by
    intro ε hε
    filter_upwards [hT.eventually_forall_abs_sum_integral_sub_sub_le hFm hP2 hQ2 hui
      (half_pos hε), hcu (ε / 2) (half_pos hε)] with n h1 h2 p
    have b1 := h1 p.2 p.2.2 (fun i => if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then 1 else 0)
      (fun i => by split_ifs <;> simp)
    have b2 := h2 p.1 p.1.2 p.2 p.2.2
    have hsplit : (√(n : ℝ))⁻¹ * ∑ i : Fin n,
        (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P) - cv p =
        (√(n : ℝ))⁻¹ * ∑ i : Fin n,
          (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
            (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P -
              ∫ x, (p.2 : 𝒳 → ℝ) x * g n i x ∂P) +
        ((√(n : ℝ))⁻¹ * ∑ i : Fin n,
          (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
            ∫ x, (p.2 : 𝒳 → ℝ) x * g n i x ∂P - c p.1 p.2) := by
      rw [hcv p, add_sub_assoc', ← mul_add, ← Finset.sum_add_distrib]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have hbdd : ∀ᶠ n : ℕ in atTop, BddAbove (range fun p : Set.Icc (0 : ℝ) 1 × 𝓕 =>
      ‖(√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)‖) := by
    filter_upwards [hdet 1 one_pos] with n hn
    refine ⟨‖cv‖ + 1, ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := hn p
    have h2 : |cv p| ≤ ‖cv‖ := abs_apply_le_norm cv p
    simp only [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub ((√(n : ℝ))⁻¹ * ∑ i : Fin n,
      (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Q n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)) (cv p)
    linarith
  have hconv : Tendsto (seqAlternativeShift P Q 𝓕) atTop (𝓝 cv) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hdet (ε / 2) (half_pos hε), hbdd] with n hn hb
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun p => ?_)
      (half_lt_self hε)
    rw [FunLike.coe_sub, Pi.sub_apply, seqAlternativeShift_apply hb, Real.norm_eq_abs]
    exact hn p
  refine ⟨hconv, ?_, ?_, ?_⟩
  · filter_upwards [hbdd] with n hb p
    exact seqAlternativeShift_apply hb p
  · filter_upwards [hbdd] with n hb y p
    exact seqEmpProcPi_sub_seqAlternativeShift_apply hGi hG hb y p
  · have hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi (Q n))
        {y | ε < dist (-seqAlternativeShift P Q 𝓕 n) (-cv)}) atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(Metric.tendsto_nhds.1 hconv) ε hε] with n hn
      have : {y : Fin n → 𝒳 | ε < dist (-seqAlternativeShift P Q 𝓕 n) (-cv)} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, dist_neg_neg]
        exact hn.le
      rw [this, measure_empty]
    have := weakConv_add_const halt hY
    have hmap : (ν.map (· + cv)).map (· + -cv) = ν := by
      have hm : ∀ c : LInf (Set.Icc (0 : ℝ) 1 × 𝓕),
          Measurable fun x : LInf (Set.Icc (0 : ℝ) 1 × 𝓕) => x + c := fun c =>
        (continuous_id.add continuous_const).measurable
      rw [Measure.map_map (hm _) (hm _)]
      simp [Function.comp_def]
    rw [hmap] at this
    simpa only [sub_eq_add_neg] using this

end Process

/-! ### Theorem 3.11.17, second assertion, in the book's form -/

section BookTheorem

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {Pn : ∀ n, Fin n → Measure 𝒳}
  [∀ n i, IsProbabilityMeasure (Pn n i)] {h : 𝒳 → ℝ → ℝ}

/-- **Theorem 3.11.17, second assertion** (van der Vaart and Wellner (2023), p. 557). Let
`Pₙ = ⊗ᵢ Pₙᵢ` satisfy (3.11.14) and (3.11.15) with `h` as in
`weakConv_seqEmpProcPi_changePoint` (jointly measurable, in `L₂(P × λ)`, with centered `L₂(P)`
slices), and let `𝓕` be a class of measurable functions with an integrable envelope such that
`ℤₙ ⇝ ν` under `Pⁿ` with `ν` tight. If `sup_𝓕 Pf² ≤ C` and, for all large `n`,
`sup_𝓕 P̄ₙf² ≤ C` with `P̄ₙ = n⁻¹ ∑ᵢ Pₙᵢ` (the book's `‖P̄ₙf²‖_𝓕 = O(1)`), then
`n^{-1/2} ∑_{i ≤ ns} (Pₙᵢ − P)f → (P × λ) f h 1_{[0, s]}` uniformly on `[0, 1] × 𝓕`, and under
`Pₙ` the process `n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf)` converges in `ℓ^∞([0, 1] × 𝓕)` to the
null limit `ν` (the Kiefer–Müller process for `IsDonskerL2` classes,
`IsDonskerL2.weakConv_seqEmpProcPi_centered_changePoint`).

Deviations from the book: as in the first assertion, the null convergence of `ℤₙ` replaces the
book's Donsker hypothesis, and `cv` is any element of `ℓ^∞([0, 1] × 𝓕)` with the stated values.
The book's `‖P‖_𝓕 < ∞` is replaced by `sup_𝓕 Pf² < ∞` (which a `P`-Donsker class with
`‖P‖_𝓕 < ∞` satisfies), used for the uniform bounds of the proof. The bounds are written for
`[0,∞]`-valued integrals `∫⁻ (f²)⁺`, so that no integrability under `Pₙᵢ` is presupposed; the
`Pₙᵢ` may have `P`-singular parts. The process in the statement is `ℤₙ` minus the drift
`seqAlternativeShift`, whose coordinates are `n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf)` for all large
`n` (when the drift is unbounded on `[0, 1] × 𝓕`, which happens for finitely many `n` only, the
shift is set to `0`). A drift `cv` always exists: `|c(s, f)| ≤ (Pf²)^{1/2} ‖h‖_{L₂(P × λ)}`, so
`c` is bounded on `[0, 1] × 𝓕` under `sup_𝓕 Pf² ≤ C`. The library's `i ∈ Fin n` is the book's
`i + 1`. -/
theorem weakConv_seqEmpProcPi_centered_changePoint (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (hslice0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ∂P = 0)
    (h14 : ArrayDifferentiableInQuadraticMean P Pn h) (h15 : TendstoStepApprox P h)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {C : ℝ}
    (hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hQ2 : ∀ᶠ n : ℕ in atTop, ∀ f ∈ 𝓕,
      ∑ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Pn n i ≤ n * ENNReal.ofReal C)
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hν : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (seqEmpProcPi P hGi hG) atTop ν)
    {cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)}
    (hcv : ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕, cv p = ∫ z, (p.2 : 𝒳 → ℝ) z.1 * h z.1 z.2 *
      (if z.2 ≤ (p.1 : ℝ) then (1 : ℝ) else 0) ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    Tendsto (seqAlternativeShift P Pn 𝓕) atTop (𝓝 cv) ∧
    (∀ᶠ n in atTop, ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕, seqAlternativeShift P Pn 𝓕 n p =
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
        (∫ x, (p.2 : 𝒳 → ℝ) x ∂Pn n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)) ∧
    (∀ᶠ n in atTop, ∀ (y : Fin n → 𝒳) (p : Set.Icc (0 : ℝ) 1 × 𝓕),
      (seqEmpProcPi P hGi hG n y - seqAlternativeShift P Pn 𝓕 n) p = (√(n : ℝ))⁻¹ *
        ∑ i : Fin n, (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          ((p.2 : 𝒳 → ℝ) (y i) - ∫ x, (p.2 : 𝒳 → ℝ) x ∂Pn n i)) ∧
    WeakConv (fun n => Measure.pi (Pn n))
      (fun n y => seqEmpProcPi P hGi hG n y - seqAlternativeShift P Pn 𝓕 n) atTop ν :=
  weakConv_seqEmpProcPi_centered_alt (c := fun s f => ∫ z, f z.1 * h z.1 z.2 *
      (if z.2 ≤ s then (1 : ℝ) else 0) ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (triangularDQM_of_arrayDifferentiableInQuadraticMean hhm hh2 hslice2 hslice0 h14 h15)
    hFm hP2 hQ2
    (fun _ hδ => exists_forall_sum_integral_sq_ite_arrayScore_le hhm hh2 hslice2 h15 hFm hP2 hδ)
    hGi hG
    (fun _ hε => eventually_forall_abs_sum_integral_arrayScore_sub_le hhm hh2 hslice2 h15 hFm
      hP2 hε)
    hνt hν hcv

/-- **Theorem 3.11.17, both assertions, for `IsDonskerL2` classes** (van der Vaart and Wellner
(2023), p. 557, with Theorem 2.12.1, p. 317): under (3.11.14)–(3.11.15) as in
`weakConv_seqEmpProcPi_centered_changePoint`, for a nonempty pointwise separable `IsDonskerL2`
class of measurable functions with a square-integrable envelope and with
`sup_𝓕 P̄ₙf² ≤ C` for all large `n`, there are a tight law `ν` with the Kiefer–Müller marginals
and a drift `c ∈ ℓ^∞([0, 1] × 𝓕)`, `c(s, f) = (P × λ) f h 1_{[0, s]}`, such that `ℤₙ ⇝ ν` under
`Pⁿ`, `ℤₙ ⇝ ν ∘ (· + c)⁻¹` under `Pₙ`, the drift `n^{-1/2} ∑_{i ≤ ns} (Pₙᵢ − P)f` converges
to `c` uniformly, and `n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf) ⇝ ν` under `Pₙ`. The bound
`sup_𝓕 Pf² < ∞` follows from total boundedness in `L₂(P)`.
The process is `ℤₙ − seqAlternativeShift`, whose coordinates are
`n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf)` for all large `n`; for all large `n` the shift is the
drift itself. -/
theorem IsDonskerL2.weakConv_seqEmpProcPi_centered_changePoint [Nonempty 𝓕]
    (hD : IsDonskerL2 P 𝓕) (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (hslice0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, h x t ∂P = 0)
    (h14 : ArrayDifferentiableInQuadraticMean P Pn h) (h15 : TendstoStepApprox P h)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓖) {C : ℝ}
    (hQ2 : ∀ᶠ n : ℕ in atTop, ∀ f ∈ 𝓕,
      ∑ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Pn n i ≤ n * ENNReal.ofReal C) :
    ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕), ν.map (coordVec c) = multivariateGaussian 0
          (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (seqEmpProcPi P (hG2.integrable one_le_two) hG) atTop ν ∧
      ∃ cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕), (∀ p : Set.Icc (0 : ℝ) 1 × 𝓕,
        cv p = ∫ z, (p.2 : 𝒳 → ℝ) z.1 * h z.1 z.2 * (if z.2 ≤ (p.1 : ℝ) then (1 : ℝ) else 0)
          ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1)))) ∧
        WeakConv (fun n => Measure.pi (Pn n)) (seqEmpProcPi P (hG2.integrable one_le_two) hG)
          atTop (ν.map (· + cv)) ∧
        Tendsto (seqAlternativeShift P Pn 𝓕) atTop (𝓝 cv) ∧
        (∀ᶠ n in atTop, ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕, seqAlternativeShift P Pn 𝓕 n p =
          (√(n : ℝ))⁻¹ * ∑ i : Fin n,
            (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
              (∫ x, (p.2 : 𝒳 → ℝ) x ∂Pn n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)) ∧
        (∀ᶠ n in atTop, ∀ (y : Fin n → 𝒳) (p : Set.Icc (0 : ℝ) 1 × 𝓕),
          (seqEmpProcPi P (hG2.integrable one_le_two) hG n y - seqAlternativeShift P Pn 𝓕 n) p =
            (√(n : ℝ))⁻¹ * ∑ i : Fin n,
              (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
                ((p.2 : 𝒳 → ℝ) (y i) - ∫ x, (p.2 : 𝒳 → ℝ) x ∂Pn n i)) ∧
        WeakConv (fun n => Measure.pi (Pn n)) (fun n y =>
          seqEmpProcPi P (hG2.integrable one_le_two) hG n y - seqAlternativeShift P Pn 𝓕 n)
          atTop ν := by
  obtain ⟨ν, hνp, hνt, hνm, hνw, -, cv, hcv, halt⟩ :=
    hD.weakConv_seqEmpProcPi_changePoint hhm hh2 hslice2 hslice0 h14 h15 hFm hG2 hG hsep
  obtain ⟨C₁, hC₁⟩ := exists_lintegral_sq_le_of_isDonskerL2 hD
  set C' := max C₁ C
  have hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C' := fun f hf =>
    (hC₁ f hf).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hQ2' : ∀ᶠ n : ℕ in atTop, ∀ f ∈ 𝓕,
      ∑ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Pn n i ≤ n * ENNReal.ofReal C' :=
    hQ2.mono fun n hn f hf => (hn f hf).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  have := EmpiricalProcess.weakConv_seqEmpProcPi_centered_changePoint hhm hh2 hslice2 hslice0
    h14 h15 hFm hP2 hQ2' (hG2.integrable one_le_two) hG hνt hνw hcv
  exact ⟨ν, hνp, hνt, hνm, hνw, cv, hcv, halt, this⟩

end BookTheorem

/-! ### Example 3.11.18 -/

section ChangePointExample

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)]
  {g : 𝒳 → ℝ} {t₀ : ℝ}

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
/-- For the change-point array, `sup_𝓕 Pf² ≤ C` and `sup_𝓕 Pₙf² ≤ C` give
`sup_𝓕 P̄ₙf² ≤ C`. -/
theorem sum_lintegral_sq_changePointArray_le {C : ℝ}
    (hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C) {n : ℕ}
    (hPn2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Pn n ≤ ENNReal.ofReal C) :
    ∀ f ∈ 𝓕, ∑ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂changePointArray P Pn t₀ n i ≤
      n * ENNReal.ofReal C := by
  intro f hf
  calc ∑ i, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂changePointArray P Pn t₀ n i
      ≤ ∑ _i : Fin n, ENNReal.ofReal C := Finset.sum_le_sum fun i _ => by
        unfold changePointArray
        split_ifs
        · exact hP2 f hf
        · exact hPn2 f hf
    _ = n * ENNReal.ofReal C := by simp

/-- **Theorem 3.11.17, second assertion, for the change-point alternatives of
Example 3.11.18** (van der Vaart and Wellner (2023), pp. 557–558). If `Pₙ` satisfies (3.11.10)
with a measurable score `g`, `t₀ ∈ (0, 1]` (the book takes `t₀ ∈ (0, 1)`), and `sup_𝓕 Pf² ≤ C`
and eventually `sup_𝓕 Pₙf² ≤ C` (which give the book's `‖P̄ₙf²‖_𝓕 = O(1)` for the array
`Pₙᵢ = P` (`i ≤ ⌊nt₀⌋`), `Pₙᵢ = Pₙ` (`i > ⌊nt₀⌋`); given `sup_𝓕 Pf² < ∞`, the condition
`sup_𝓕 Pₙf² = O(1)` is equivalent to the book's when `t₀ < 1`), then for a class `𝓕` as in
`weakConv_seqEmpProcPi_centered_changePoint` the drift `n^{-1/2} ∑_{i ≤ ns} (Pₙᵢ − P)f`
converges uniformly to `(s − t₀)⁺ P(fg)` and the process `n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf)`
converges under the alternatives to the null limit `ν`.
The process is `ℤₙ − seqAlternativeShift`, whose coordinates are
`n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf)` for all large `n`; for all large `n` the shift is the
drift itself. -/
theorem weakConv_seqEmpProcPi_centered_changePointArray (hgm : Measurable g)
    (hdqm : DifferentiableInQuadraticMean P Pn g) (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {C : ℝ}
    (hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hPn2 : ∀ᶠ n in atTop, ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Pn n ≤ ENNReal.ofReal C)
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hν : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (seqEmpProcPi P hGi hG) atTop ν)
    {cv : LInf (Set.Icc (0 : ℝ) 1 × 𝓕)}
    (hcv : ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕,
      cv p = max ((p.1 : ℝ) - t₀) 0 * ∫ x, (p.2 : 𝒳 → ℝ) x * g x ∂P) :
    Tendsto (seqAlternativeShift P (changePointArray P Pn t₀) 𝓕) atTop (𝓝 cv) ∧
    (∀ᶠ n in atTop, ∀ p : Set.Icc (0 : ℝ) 1 × 𝓕,
      seqAlternativeShift P (changePointArray P Pn t₀) 𝓕 n p = (√(n : ℝ))⁻¹ * ∑ i : Fin n,
        (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
          (∫ x, (p.2 : 𝒳 → ℝ) x ∂changePointArray P Pn t₀ n i - ∫ x, (p.2 : 𝒳 → ℝ) x ∂P)) ∧
    (∀ᶠ n in atTop, ∀ (y : Fin n → 𝒳) (p : Set.Icc (0 : ℝ) 1 × 𝓕),
      (seqEmpProcPi P hGi hG n y - seqAlternativeShift P (changePointArray P Pn t₀) 𝓕 n) p =
        (√(n : ℝ))⁻¹ * ∑ i : Fin n,
          (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
            ((p.2 : 𝒳 → ℝ) (y i) - ∫ x, (p.2 : 𝒳 → ℝ) x ∂changePointArray P Pn t₀ n i)) ∧
    WeakConv (fun n => Measure.pi (changePointArray P Pn t₀ n)) (fun n y =>
      seqEmpProcPi P hGi hG n y - seqAlternativeShift P (changePointArray P Pn t₀) 𝓕 n)
      atTop ν := by
  have hg2 := memLp_two_of_differentiableInQuadraticMean hgm hdqm
  have hg0 := integral_eq_zero_of_differentiableInQuadraticMean hgm hdqm
  have hhm : Measurable (Function.uncurry (changePointScore g t₀)) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hgm.comp measurable_fst) measurable_const
  have := weakConv_seqEmpProcPi_centered_changePoint hhm (memLp_changePointScore hgm hg2)
    (fun t _ => ?_) (fun t _ => ?_) (arrayDifferentiableInQuadraticMean_changePoint hdqm)
    (tendstoStepApprox_changePointScore hgm hg2 ht₀.1) hFm hP2
    (hPn2.mono fun n hn => sum_lintegral_sq_changePointArray_le hP2 hn) hGi hG hνt hν
    (cv := cv) fun p => ?_
  · exact this
  · by_cases ht : t₀ < t
    · simpa only [changePointScore, ht, ↓reduceIte] using hg2
    · simpa only [changePointScore, ht, ↓reduceIte] using memLp_const (0 : ℝ)
  · by_cases ht : t₀ < t
    · simpa only [changePointScore, ht, ↓reduceIte] using hg0
    · simp only [changePointScore, ht, ↓reduceIte, integral_zero]
  · rw [hcv, integral_mul_changePointScore_eq ht₀.1.le p.1.2.2]

omit [IsProbabilityMeasure P] in
/-- `∫⁻ (f²)⁺ ≤ 1` for a probability measure and `|f| ≤ 1`. -/
theorem lintegral_ofReal_sq_le_one_of_abs_le_one {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {f : 𝒳 → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal 1 := by
  calc ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ∫⁻ _x, ENNReal.ofReal 1 ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
          rw [← sq_abs]; nlinarith [hf x, abs_nonneg (f x)])
    _ = ENNReal.ofReal 1 := by simp

/-- **Non-vacuity of the second assertion of Theorem 3.11.17 (Example 3.11.18)**: for
`P = ½(δ₀ + δ₁)` on `ℝ`, a path `Pₙ` satisfying (3.11.10) with score `g`, the change point
`t₀ = 1/2` and the rational half-line indicators `𝓕 = {1{x ≥ q} : q ∈ ℚ}` (envelope `1`), the
drift `n^{-1/2} ∑_{i ≤ ns} (Pₙᵢ − P)f` of the change-point array converges in
`ℓ^∞([0, 1] × 𝓕)` to the nonzero `(s − ½)⁺ P(fg)`, and the centered process
`n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf)` converges under the alternatives to the tight
Kiefer–Müller limit `ν` of `ℤₙ` under `Pⁿ`.
The process is `ℤₙ − seqAlternativeShift`, whose coordinates are
`n^{-1/2} ∑_{i ≤ ns} (f(Xₙᵢ) − Pₙᵢf)` for all large `n`; for all large `n` the shift is the
drift itself. -/
theorem exists_weakConv_seqEmpProcPi_centered_changePointArray_ratHalfLine :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (Pn : ℕ → Measure ℝ)
      (_ : ∀ n, IsProbabilityMeasure (Pn n)) (g : ℝ → ℝ),
      Measurable g ∧ DifferentiableInQuadraticMean P Pn g ∧
      ∃ ν : Measure (LInf (Set.Icc (0 : ℝ) 1 × ratHalfLineClass)), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Set.Icc (0 : ℝ) 1 × ratHalfLineClass)),
          IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        (∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × ratHalfLineClass), ν.map (coordVec c) =
          multivariateGaussian 0
            (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) ∧
        WeakConv (fun n => Measure.pi fun _ : Fin n => P)
          (seqEmpProcPi P ((memLp_const (1 : ℝ)).integrable one_le_two)
            ratHalfLineClass_le_one) atTop ν ∧
        ∃ cv : LInf (Set.Icc (0 : ℝ) 1 × ratHalfLineClass), cv ≠ 0 ∧
          (∀ p : Set.Icc (0 : ℝ) 1 × ratHalfLineClass,
            cv p = max ((p.1 : ℝ) - 1 / 2) 0 * ∫ x, (p.2 : ℝ → ℝ) x * g x ∂P) ∧
          Tendsto (seqAlternativeShift P (changePointArray P Pn (1 / 2)) ratHalfLineClass)
            atTop (𝓝 cv) ∧
          (∀ᶠ n in atTop, ∀ p : Set.Icc (0 : ℝ) 1 × ratHalfLineClass,
            seqAlternativeShift P (changePointArray P Pn (1 / 2)) ratHalfLineClass n p =
              (√(n : ℝ))⁻¹ * ∑ i : Fin n,
                (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
                  (∫ x, (p.2 : ℝ → ℝ) x ∂changePointArray P Pn (1 / 2) n i -
                    ∫ x, (p.2 : ℝ → ℝ) x ∂P)) ∧
          (∀ᶠ n in atTop, ∀ (y : Fin n → ℝ) (p : Set.Icc (0 : ℝ) 1 × ratHalfLineClass),
            (seqEmpProcPi P ((memLp_const (1 : ℝ)).integrable one_le_two)
              ratHalfLineClass_le_one n y -
              seqAlternativeShift P (changePointArray P Pn (1 / 2)) ratHalfLineClass n) p =
              (√(n : ℝ))⁻¹ * ∑ i : Fin n,
                (if (i : ℕ) < ⌊(n : ℝ) * (p.1 : ℝ)⌋₊ then (1 : ℝ) else 0) *
                  ((p.2 : ℝ → ℝ) (y i) - ∫ x, (p.2 : ℝ → ℝ) x ∂changePointArray P Pn (1 / 2) n i)) ∧
          WeakConv (fun n => Measure.pi (changePointArray P Pn (1 / 2) n)) (fun n y =>
            seqEmpProcPi P ((memLp_const (1 : ℝ)).integrable one_le_two)
              ratHalfLineClass_le_one n y -
              seqAlternativeShift P (changePointArray P Pn (1 / 2)) ratHalfLineClass n)
            atTop ν := by
  obtain ⟨P, hP, Pn, hPn, g, hgm, hdqm, ν, hνp, hνt, hνm, hνw, cv, hcv0, hcv, -⟩ :=
    exists_weakConv_seqEmpProcPi_changePointArray_ratHalfLine
  have hFm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hres := weakConv_seqEmpProcPi_centered_changePointArray (t₀ := 1 / 2) (C := 1) hgm hdqm
    ⟨by norm_num, by norm_num⟩ hFm
    (fun f hf => lintegral_ofReal_sq_le_one_of_abs_le_one (ratHalfLineClass_le_one f hf))
    (Eventually.of_forall fun n f hf =>
      lintegral_ofReal_sq_le_one_of_abs_le_one (ratHalfLineClass_le_one f hf))
    _ _ hνt hνw hcv
  exact ⟨P, hP, Pn, hPn, g, hgm, hdqm, ν, hνp, hνt, hνm, hνw, cv, hcv0, hcv, hres⟩

end ChangePointExample

end EmpiricalProcess
