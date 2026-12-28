/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SievedMEstimators
import EmpiricalProcess.Bracketing.ShiftedChaining

/-!
# Rates of sieved M-estimators under a shifted bracketing integral

van der Vaart and Wellner (2023), §3.4.2 "Continuity Modulus", p. 433, last paragraph: if the
bracketing entropy integral diverges at zero, Lemma 2.14.19 (statement p. 339, proof
pp. 339–340) is used with a positive `γ = cδ² ∧ δ/3`; it bounds the empirical process indexed by
`𝓜ₙ,δ`, shifted downward by deterministic `eₙ` with `‖eₙ‖ ≤ 8γ√n`, and the quadratic shift is
absorbed by Addendum 3.4.3 (p. 432). The entropy integrals in the rate condition can then be
replaced by `∫_{cδ² ∧ δ/3}^δ √(1 + log N_[](ε, 𝓕, ‖·‖)) dε`.

Lemma 2.14.19 is the library's `outerLIntegral_sample_shiftedEmpProcSup_le`
(`EmpiricalProcess.Bracketing.ShiftedChaining`): for an i.i.d. sample and a class `𝓕` of
measurable functions with `‖f‖_{P,B} ≤ δ`, and `0 ≤ γ`, `2γ < δ`, there are deterministic
`eₙ` (defined on all functions) with `|eₙ(f)| ≤ 8γ√n` on `𝓕` and
`E* sup_{f ∈ 𝓕} (𝔾ₙ f − eₙ(f))⁺ ≤ 336 J̃_γ(δ) (1 + J̃_γ(δ)/(δ²√n))`,
`J̃_γ(δ) = ∫_γ^δ √(1 + log N_[](ε, 𝓕, ‖·‖_{P,B})) dε`.

## Main declarations

* `bShiftedBracketingIntegral`: `∫_γ^δ √(1 + log N_[](ε, 𝓕, ‖·‖_{P,B})) dε`, the integral
  `bracketingIntegralFrom` in the Bernstein "norm".
* `ofReal_mul_bracketing_bound_le`, `shiftedModulus_scaling`, `shiftedModulus_rate`: the
  arithmetic of the modulus `K ψ(δ) (1 + ψ(δ)/((K_B δ)² s))`.
* `boundedOuterProb_sieve_rate_shiftedBracketing`: **the rate of a sieved M-estimator under the
  shifted rate condition** `J̃_{γ(δₙ)}(K_B δₙ, 𝓜ₙ,δₙ) ≲ √n δₙ²` (p. 433) for an i.i.d. sample,
  through Lemma 2.14.19 and Addendum 3.4.3 (`boundedOuterProb_sieve_rate_of_shift`).

## Deviations

* Lemma 2.14.19 enters in its Bernstein form with `p = 1`, the remainder terms bounded as in
  Theorem 2.14.18′ (p. 339), and the explicit constant `336` for the book's `≲`. It needs only
  `2γ < δ` (the book: `δ > 3γ`), so the book's cut-off `δ/3` is admissible.
* The classes have radius `K_B δ` in `‖·‖_{P,B}`: the cut-off is `γ(δ) = cδ² ∧ K_B δ/3` and the
  integral is over `(γ(δ), K_B δ]`; for `K_B = 1` this is the book's integral. The shift
  `8γ√n ≤ 8c√n δ²` is absorbed by Addendum 3.4.3 with constant `8c`, so `8c < 1` is required
  (the book: "a small positive constant `c`").
* The classes are centered at the comparison point `θₙ` (`θ1`), not at `θₙ,₀`:
  `𝓜ₙ,δ = {m_{n,θ} − m_{n,θₙ} : θ ∈ Sₙ, dₙ(θ) < δ}`, and the Bernstein bound is assumed as
  `‖m_{n,θ} − m_{n,θₙ}‖_{P,B} ≤ K_B δ` for `dₙ(θ) < δ`, `δ > δₙ`. Addendum 3.4.3 uses the
  one-sided modulus at `θₙ`; for `θₙ = θₙ,₀` this is the book's class and follows from
  `‖m_{n,θ} − m_{n,θₙ,₀}‖_{P,B} ≤ K_B dₙ(θ)`. For `θₙ ≠ θₙ,₀` it does not follow from that
  bound (the Bernstein "norm" has no triangle inequality). Lemma 2.14.19 itself needs no size
  bound; `hB` enters only to bound its remainder terms in the Theorem 2.14.18′ form.
* As in `boundedOuterProb_sieve_rate_bracketing`, the book's `≲` in the rate condition is a
  constant `C₀`, the scaling bound `ψₙ(tδₙ) ≤ t^β ψₙ(δₙ)`, `β < 2`, replaces the footnote ‡ on
  p. 433, and the rate constant is `336 C₀ (1 + C₀)`.
-/

namespace EmpiricalProcess.SievedMEstimators

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MEstimators (BoundedOuterProb)

variable {Θ : Type*}

/-! ### The shifted bracketing integral in the Bernstein "norm" -/

/-- `∫_γ^δ √(1 + log N_[](ε, F, ‖·‖_{P,B})) dε` (§3.4.2, p. 433, and Lemma 2.14.19, p. 339), the
shifted bracketing integral `bracketingIntegralFrom` in the Bernstein "norm". -/
noncomputable def bShiftedBracketingIntegral {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    (γ δ : ℝ) (F : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  bracketingIntegralFrom (BernsteinAdmissible P) (bernsteinBracketSize P) γ δ F

/-! ### The rate theorem -/

/-- `K J̃ (1 + J̃/D) ≤ K ψ (1 + ψ/D)` for `J̃ ≤ ψ`, in real form. -/
theorem ofReal_mul_bracketing_bound_le {Jt : ℝ≥0∞} {K ψ D : ℝ} (hK : 0 ≤ K) (hψ : 0 ≤ ψ)
    (hD : 0 < D) (hJ : Jt ≤ ENNReal.ofReal ψ) :
    ENNReal.ofReal K * (Jt * (1 + Jt / ENNReal.ofReal D)) ≤
      ENNReal.ofReal (K * ψ * (1 + ψ / D)) := by
  calc ENNReal.ofReal K * (Jt * (1 + Jt / ENNReal.ofReal D))
      ≤ ENNReal.ofReal K * (ENNReal.ofReal ψ * (1 + ENNReal.ofReal ψ / ENNReal.ofReal D)) := by
        gcongr
    _ = ENNReal.ofReal (K * ψ * (1 + ψ / D)) := by
        rw [← ENNReal.ofReal_div_of_pos hD, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul hψ,
          ← ENNReal.ofReal_mul hK, mul_assoc]

/-- The scaling bound for the modulus `K ψ(δ) (1 + ψ(δ)/((K_B δ)² s))` from
`ψ(tδ) ≤ t^β ψ(δ)`, `β < 2` (as in `boundedOuterProb_sieve_rate_bracketing`). -/
theorem shiftedModulus_scaling {K p p' K_B δ t β s : ℝ} (hK : 0 ≤ K) (hKB : 0 < K_B)
    (hδ : 0 < δ) (hs : 0 < s) (ht : 1 < t) (hβ : β < 2) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hpp : p' ≤ t ^ β * p) :
    K * p' * (1 + p' / ((K_B * (t * δ)) ^ 2 * s)) ≤
      t ^ β * (K * p * (1 + p / ((K_B * δ) ^ 2 * s))) := by
  set D := (K_B * δ) ^ 2 * s with hD
  have hDpos : 0 < D := by positivity
  have ht0 : 0 < t := by linarith
  set T := t ^ β with hT
  have hTpos : 0 < T := by positivity
  have hTt : T ≤ t ^ 2 := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num; linarith)
  have hD' : (K_B * (t * δ)) ^ 2 * s = t ^ 2 * D := by rw [hD]; ring
  rw [hD']
  have ht2 : 0 < t ^ 2 := by positivity
  have hsq : p' ^ 2 ≤ T ^ 2 * p ^ 2 := by
    have := mul_le_mul hpp hpp hp' (by positivity)
    nlinarith
  have key : p' ^ 2 / (t ^ 2 * D) ≤ T * (p ^ 2 / D) := by
    rw [div_le_iff₀ (by positivity)]
    have : T * (p ^ 2 / D) * (t ^ 2 * D) = T * t ^ 2 * p ^ 2 := by field_simp
    rw [this]
    have h3 : T ^ 2 * p ^ 2 ≤ T * t ^ 2 * p ^ 2 := by
      have : T * T ≤ T * t ^ 2 := mul_le_mul_of_nonneg_left hTt hTpos.le
      nlinarith [sq_nonneg p]
    linarith
  have e1 : K * p' * (1 + p' / (t ^ 2 * D)) = K * p' + K * (p' ^ 2 / (t ^ 2 * D)) := by ring
  have e2 : T * (K * p * (1 + p / D)) = K * (T * p) + K * (T * (p ^ 2 / D)) := by ring
  rw [e1, e2]
  have h4 := mul_le_mul_of_nonneg_left hpp hK
  have h5 := mul_le_mul_of_nonneg_left key hK
  linarith

/-- The rate condition for the modulus `K ψ(δ) (1 + ψ(δ)/((K_B δ)² s))` from
`ψ(δ) ≤ C₀ s δ²`, `K_B ≥ 1`. -/
theorem shiftedModulus_rate {K p K_B δ s C₀ : ℝ} (hK : 0 ≤ K) (hKB : 1 ≤ K_B)
    (hδ : 0 < δ) (hs : 0 < s) (hp : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hr : p ≤ C₀ * s * δ ^ 2) :
    K * p * (1 + p / ((K_B * δ) ^ 2 * s)) ≤ K * C₀ * (1 + C₀) * s * δ ^ 2 := by
  have hD : 0 < (K_B * δ) ^ 2 * s := by positivity
  have hKD : δ ^ 2 * s ≤ (K_B * δ) ^ 2 * s := by
    have : δ ^ 2 ≤ (K_B * δ) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg δ, one_le_pow₀ (n := 2) hKB]
    exact mul_le_mul_of_nonneg_right this hs.le
  have h1 : p / ((K_B * δ) ^ 2 * s) ≤ C₀ := by
    rw [div_le_iff₀ hD]; nlinarith
  have h2 : K * p * (1 + p / ((K_B * δ) ^ 2 * s)) ≤ K * p * (1 + C₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : K * p * (1 + C₀) ≤ K * (C₀ * s * δ ^ 2) * (1 + C₀) := by gcongr
  nlinarith

/-- **The rate of a sieved M-estimator under the shifted bracketing integral** (§3.4.2, p. 433,
last paragraph: Lemma 2.14.19 with `γ = cδ² ∧ δ/3`, combined with Addendum 3.4.3, p. 432).
Let `X₀, X₁, …` be i.i.d. with law `P`, `Mₙ(θ) = ℙₙ m_{n,θ}` (the first `n` observations),
`M̄ₙ(θ) = P m_{n,θ}`, `Sₙ` sieves, `θ̂ₙ ∈ Sₙ` arbitrary, `θₙ` the comparison point, `dₙ ≥ 0`.
Let `0 ≤ c`, `8c < 1`, `γ(δ) = cδ² ∧ K_B δ/3`, and
`𝓜ₙ,δ = {m_{n,θ} − m_{n,θₙ} : θ ∈ Sₙ, dₙ(θ) < δ}` with `‖f‖_{P,B} ≤ K_B δ` on `𝓜ₙ,δ`
(`K_B ≥ 1`, `δ > δₙ`). If for `δ > δₙ`
`∫_{γ(δ)}^{K_B δ} √(1 + log N_[](ε, 𝓜ₙ,δ, ‖·‖_{P,B})) dε ≤ ψₙ(δ)` with `ψₙ ≥ 0`,
`ψₙ(tδₙ) ≤ t^β ψₙ(δₙ)` (`t > 1`, `β < 2`) and `ψₙ(δₙ) ≤ C₀ √n δₙ²`, together with the drift
and discrepancy conditions of Theorem 3.4.1 and `ℙₙ m_{n,θ̂ₙ} ≥ ℙₙ m_{n,θₙ} − O*_P(δₙ²)`, then
`dₙ(θ̂ₙ, θₙ,₀) = O*_P(δₙ)`.

By Lemma 2.14.19 (`outerLIntegral_sample_shiftedEmpProcSup_le`) the modulus is
`φₙ(δ) = 336 ψₙ(δ)(1 + ψₙ(δ)/((K_B δ)²√n))`, the shift `8γ(δ)√n ≤ 8c√n δ²` is absorbed by
Addendum 3.4.3 with constant `8c`, and the rate constant is `336 C₀ (1 + C₀)`.
Integrability of `m_{n,θ}` is assumed, for large `n`, on `Sₙ` and at `θₙ`. -/
theorem boundedOuterProb_sieve_rate_shiftedBracketing {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X Pr) (hlaw : ∀ i, Pr.map (X i) = P)
    (m : ℕ → Θ → 𝒳 → ℝ) (S : ℕ → Set Θ) (θ0 θ1 : ℕ → Θ)
    (hint : ∀ᶠ n in atTop, (∀ θ ∈ S n, Integrable (m n θ) P) ∧ Integrable (m n (θ1 n)) P)
    (θh : ℕ → Ω → Θ) (hθh : ∀ n ω, θh n ω ∈ S n) (d : ℕ → Θ → ℝ) (hd : ∀ n θ, 0 ≤ d n θ)
    (δbar δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ')
    {c β K_B C₀ : ℝ} (hc0 : 0 ≤ c) (hc1 : 8 * c < 1) (hβ : β < 2) (hKB : 1 ≤ K_B)
    (hC₀ : 0 ≤ C₀)
    (hB : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → ∀ θ ∈ S n, d n θ < δ' →
      Measurable (fun z => m n θ z - m n (θ1 n) z) ∧
        bernsteinFun P (fun z => m n θ z - m n (θ1 n) z) ≤ ENNReal.ofReal (K_B * δ'))
    (hbr : ∀ᶠ n in atTop, ∀ δ', δ n < δ' →
      bShiftedBracketingIntegral P (min (c * δ' ^ 2) (K_B * δ' / 3)) (K_B * δ')
        ((fun θ z => m n θ z - m n (θ1 n) z) '' {θ | θ ∈ S n ∧ d n θ < δ'}) ≤
          ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (hdrift : ∀ᶠ n in atTop, ∀ θ ∈ S n, δbar n < d n θ →
      ∫ z, m n θ z ∂P - ∫ z, m n (θ0 n) z ∂P ≤ -d n θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∫ z, m n (θ0 n) z ∂P - ∫ z, m n (θ1 n) z ∂P ≤ δ n ^ 2)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, m n (θ1 n) (X i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, m n (θh n ω) (X i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω => d n (θh n ω) / δ n := by
  have hKB0 : 0 < K_B := by linarith
  have hK : (0 : ℝ) ≤ 336 := by norm_num
  refine boundedOuterProb_sieve_rate_of_shift (fun _ => Pr) S θ0 θ1 θh hθh
    (fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω)) (fun n _ θ => ∫ z, m n θ z ∂P)
    (fun n _ θ => d n θ) (fun n _ θ => hd n θ) (fun _ => univ) δbar δ (fun n => Real.sqrt n)
    (fun n δ' => 336 * ψ n δ' * (1 + ψ n δ' / ((K_B * δ') ^ 2 * Real.sqrt n)))
    (c := 8 * c) (C := 336 * C₀ * (1 + C₀)) (by positivity) hc1 hβ (by positivity) hδ ?_ hδbar
    (hdrift.mono fun n h _ => h) (hdisc.mono fun n h _ => h) ?_ ?_ ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · simp only [compl_univ, measure_empty]
    exact tendsto_const_nhds
  · filter_upwards [hbr, hδ, hB, hint, eventually_ge_atTop 1] with n hbn hδn hBn hin hn
    intro δ' hδ'
    have hδ'0 : 0 < δ' := hδn.trans hδ'
    have hn0 : 0 < n := hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    set F := (fun θ z => m n θ z - m n (θ1 n) z) '' {θ | θ ∈ S n ∧ d n θ < δ'} with hF
    set γ := min (c * δ' ^ 2) (K_B * δ' / 3) with hγ
    have hγ0 : 0 ≤ γ := le_min (by positivity) (by positivity)
    have hγ2 : 2 * γ < K_B * δ' := by
      have : γ ≤ K_B * δ' / 3 := min_le_right _ _
      have : 0 < K_B * δ' := by positivity
      linarith
    have hγc : γ ≤ c * δ' ^ 2 := min_le_left _ _
    have hFB : ∀ f ∈ F, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal (K_B * δ') := by
      rintro f ⟨θ, ⟨hθS, hθd⟩, rfl⟩
      exact hBn δ' hδ' θ hθS hθd
    obtain ⟨e, he, hE⟩ := outerLIntegral_sample_shiftedEmpProcSup_le hX hind hlaw hn0 hγ0 hγ2 hFB
    rw [indicator_univ]
    refine le_trans (outerLIntegral_mono fun ω => ?_) (hE.trans
      (ofReal_mul_bracketing_bound_le hK (hψ0 n δ') (by positivity) (hbn δ' hδ')))
    unfold shiftModSup
    refine iSup₂_le fun θ hθ => ?_
    have hfF : (fun z => m n θ z - m n (θ1 n) z) ∈ F := ⟨θ, ⟨hθ.1, hθ.2.1⟩, rfl⟩
    refine le_iSup₂_of_le (f := fun f (_ : f ∈ F) =>
      ENNReal.ofReal (empProc P f (fun i : Fin n => X i ω) - e f)) _ hfF
      (ENNReal.ofReal_le_ofReal ?_)
    have hemp : empProc P (fun z => m n θ z - m n (θ1 n) z) (fun i : Fin n => X i ω) =
        Real.sqrt n * (((n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω) - ∫ z, m n θ z ∂P) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, m n (θ1 n) (X i ω) - ∫ z, m n (θ1 n) z ∂P)) := by
      rw [empProc_eq_sqrt_mul, Finset.sum_sub_distrib, integral_sub (hin.1 θ hθ.1) hin.2]
      ring
    have he' : e (fun z => m n θ z - m n (θ1 n) z) ≤ 8 * c * δ' ^ 2 * Real.sqrt n := by
      refine (le_abs_self _).trans ((he _ hfF).trans ?_)
      have := mul_le_mul_of_nonneg_left hγc (by norm_num : (0 : ℝ) ≤ 8)
      have := mul_le_mul_of_nonneg_right this hsn.le
      linarith
    dsimp only
    rw [hemp]
    nlinarith
  · filter_upwards [hψ, hδ, eventually_ge_atTop 1] with n hψn hδn hn
    intro t ht
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    exact shiftedModulus_scaling hK hKB0 hδn hsn ht hβ (hψ0 _ _) (hψ0 _ _) (hψn t ht)
  · filter_upwards [hrate, hδ, eventually_ge_atTop 1] with n hrn hδn hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    exact shiftedModulus_rate hK hKB hδn hsn (hψ0 _ _) hC₀ hrn

end EmpiricalProcess.SievedMEstimators
