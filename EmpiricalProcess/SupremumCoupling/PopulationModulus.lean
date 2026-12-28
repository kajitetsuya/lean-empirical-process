/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.BootstrapModulus
import EmpiricalProcess.SupremumCoupling.PopulationNet

/-!
# The Gaussian modulus along a net: [CCK16], display (11)

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: display (11) in Step 2 of the proof of
  Theorem 2.1 (p. 3639), obtained from the Borell–Sudakov–Tsirel'son inequality and Dudley's
  maximal inequality.

## Main results

Let `f : T → S → ℝ` be a countable class in `L₂(μ)` and `G` a centered Gaussian process on `T`
with `Var(G s − G t) ≤ ‖f s − f t‖²_{μ,2}` (for instance the `μ`-Brownian bridge). For a net
`τ : Fin p → T` with projection `pr` and `‖f t − f (τ (pr t))‖_{μ,2} ≤ η`:

1. `measureReal_gaussModulus_gt_le`: if the `L₂(μ)` packing numbers satisfy
   `D(u) ≤ K (σ/u)^c` for `0 < u ≤ σ`, `η ≤ σ`, then
   `P(sup_t |G t − G (τ (pr t))| > K₀ I + x) ≤ exp(−x²/(2η²))`,
   `I = η (√(log (1 + K)) + √(c log (σ/η)) + 2√c)`, `K₀ = subGaussianConst`.
2. `IsVCType.lpPackingNumber_le_of_le`, `measureReal_gaussModulus_gt_le_of_isVCType`: for a
   VC-type class (`A ≥ 1`, `v ≥ 0`) with envelope `F`, `‖F‖_{μ,2} ≤ σ`, the packing bound holds
   with `K = A^v`, `c = v`.
3. `measureReal_gaussModulus_gt_vcComplexity_le` ((11)): for `η = b/√n`, `‖F‖_{μ,2} ≤ b`, `A ≥ e`,
   `v ≥ 1`, `0 < σ ≤ b`, `n ≥ 1`,
   `P(sup_t |G t − G (τ (pr t))| > (5 K₀ + 2) b √(Kₙ/n)) ≤ 1/n`.

The index set carries the pseudo-metric `‖f s − f t‖_{μ,2}` through the type synonym `PopIndex`.

## Relation to [CCK16]

[CCK16] state `P(‖G_P‖_{𝓕_δ} > C σ √(Kₙ/n)) ≤ 2/n` for the increments of `G_P` at `e_P`-distance
at most `σ/√n`. Here the increments are those along a net of radius `b/√n` (the net of
`SupremumCoupling.exists_supremumNet`), the scale is `b ≥ σ` in place of `σ`, the constant is
explicit in terms of the library's Dudley constant, and the probability bound is `1/n`.
-/

namespace EmpiricalProcess
namespace SupremumCoupling

open MeasureTheory ProbabilityTheory Real Set Metric SupremumCoupling
open scoped ENNReal NNReal

universe u w

section PopIndex

variable {S : Type*} [MeasurableSpace S] {T : Type w}

/-- The parameter set `T` with the pseudo-metric `d(s, t) = ‖f s − f t‖_{μ,2}`. -/
def PopIndex (_μ : Measure S) (_f : T → S → ℝ) : Type w := T

noncomputable instance (μ : Measure S) (f : T → S → ℝ) : PseudoEMetricSpace (PopIndex μ f) where
  edist s t := eLpNorm (f s - f t) 2 μ
  edist_self t := by simp
  edist_comm s t := eLpNorm_sub_comm _ _ _ _
  edist_triangle s t u := by
    calc eLpNorm (f s - f u) 2 μ = eLpNorm ((f s - f t) + (f t - f u)) 2 μ := by
          congr 1; abel
      _ ≤ eLpNorm (f s - f t) 2 μ + eLpNorm (f t - f u) 2 μ := eLpNorm_add_le one_le_two

instance [Countable T] (μ : Measure S) (f : T → S → ℝ) : Countable (PopIndex μ f) :=
  inferInstanceAs (Countable T)

lemma edist_popIndex (μ : Measure S) (f : T → S → ℝ) (s t : PopIndex μ f) :
    edist s t = eLpNorm (f s - f t) 2 μ := rfl

/-- Packing numbers of `PopIndex μ f` are the `L₂(μ)` packing numbers of the class. -/
lemma packingNumber_popIndex_le (μ : Measure S) (f : T → S → ℝ) (ε : ℝ≥0) :
    packingNumber ε (univ : Set (PopIndex μ f))
      ≤ lpPackingNumber 2 μ (ε : ℝ≥0∞) (range f) := by
  refine iSup_le fun C => iSup_le fun _ => iSup_le fun hC => ?_
  have hinj : InjOn (fun t : PopIndex μ f => f t) C := by
    intro s hs t ht hst
    by_contra hne
    have h1 : (ε : ℝ≥0∞) < edist s t := hC hs ht hne
    have h2 : f s = f t := hst
    rw [edist_popIndex, h2, sub_self, eLpNorm_zero] at h1
    exact not_lt_zero h1
  have hsep : ((fun t : PopIndex μ f => f t) '' C).Pairwise
      fun g h => (ε : ℝ≥0∞) < eLpNorm (g - h) 2 μ := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
    have hst : s ≠ t := fun h => hne (by rw [h])
    exact hC hs ht hst
  rw [← hinj.encard_image]
  exact le_iSup_of_le _ (le_iSup_of_le (by rintro _ ⟨t, -, rfl⟩; exact mem_range_self t)
    (le_iSup_of_le hsep le_rfl))

end PopIndex

section SubGaussian

/-- A centered Gaussian process whose increments have variance at most the square of a finite
pseudo-metric is sub-Gaussian for that pseudo-metric. -/
private lemma isSubGaussianProcess_of_variance_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {X : Type*} [PseudoEMetricSpace X] {G : Ω' → X → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hfin : ∀ s t : X, edist s t ≠ ⊤)
    (hvar : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤ (edist s t).toReal ^ 2) :
    IsSubGaussianProcess (fun t ω => G ω t) Q := by
  intro s t x hx
  show Q {ω | x < |G ω s - G ω t|} ≤ _
  set Y : Ω' → ℝ := fun ω => G ω s - G ω t with hY
  have hYg : HasGaussianLaw Y Q :=
    (isGaussianProcess_sub_comp hG (fun _ => t)).hasGaussianLaw_eval s
  have hY0 : ∫ ω, Y ω ∂Q = 0 := by
    rw [hY, integral_sub ((hG.hasGaussianLaw_eval s).integrable)
      ((hG.hasGaussianLaw_eval t).integrable), h0, h0, sub_zero]
  have hsub := HighDimCLTGaussian.hasSubgaussianMGF_of_hasGaussianLaw hYg hY0
  have hvY : Var[Y; Q] ≤ (edist s t).toReal ^ 2 := hvar s t
  have hset : {ω | x < |Y ω|} ⊆ {ω | x ≤ Y ω} ∪ {ω | x ≤ (-Y) ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, Pi.neg_apply] at hω ⊢
    rcases abs_cases (Y ω) with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; linarith
  by_cases hd00 : edist s t = 0
  · have hv : Var[Y; Q] ≤ 0 := by
      rw [hd00, ENNReal.toReal_zero] at hvY; simpa using hvY
    have hz : (Var[Y; Q]).toNNReal = 0 := Real.toNNReal_eq_zero.2 hv
    rw [hz] at hsub
    have hae := hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
    have h1 : Q {ω | x < |Y ω|} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
      simp only [mem_ofPred_eq, Pi.zero_apply] at hω ⊢
      intro h; rw [h, abs_zero] at hω; linarith
    exact h1.le.trans bot_le
  · set d := (edist s t).toReal with hd
    have hdpos : 0 < d := ENNReal.toReal_pos hd00 (hfin s t)
    have hsub' : HasSubgaussianMGF Y (d ^ 2).toNNReal Q := by
      refine ⟨hsub.integrable_exp_mul, fun u => (hsub.mgf_le u).trans
        (Real.exp_le_exp.2 ?_)⟩
      rw [Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ (by positivity)]
      have := mul_le_mul_of_nonneg_right hvY (sq_nonneg u)
      linarith
    have hcoef : ((d ^ 2).toNNReal : ℝ) = d ^ 2 := Real.coe_toNNReal _ (by positivity)
    have e1 := hsub'.measure_ge_le hx.le
    have e2 := hsub'.neg.measure_ge_le hx.le
    rw [hcoef] at e1 e2
    have htail : subGaussianTail (edist s t) x
        = ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * d ^ 2))) := by
      simp [subGaussianTail, hd00, hd]
    rw [htail]
    calc Q {ω | x < |Y ω|} ≤ Q ({ω | x ≤ Y ω} ∪ {ω | x ≤ (-Y) ω}) := measure_mono hset
      _ ≤ Q {ω | x ≤ Y ω} + Q {ω | x ≤ (-Y) ω} := measure_union_le _ _
      _ = ENNReal.ofReal (Q.real {ω | x ≤ Y ω}) + ENNReal.ofReal (Q.real {ω | x ≤ (-Y) ω}) := by
          rw [ofReal_measureReal, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * d ^ 2)))
          + ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * d ^ 2))) := by
          gcongr
      _ = ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * d ^ 2))) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
          ring_nf

end SubGaussian

section Modulus

variable {S : Type*} [MeasurableSpace S] {T : Type w} {p : ℕ}

/-- **The Gaussian modulus along a net** (the population analogue of Dudley's maximal inequality
combined with the Borell–Sudakov–Tsirel'son inequality, as in [CCK16], proof of Theorem 2.1,
Step 2, (11), p. 3639). Let `f : T → S → ℝ` be a countable class in `L₂(μ)`, `G` a centered
Gaussian process on `T` with `Var(G s − G t) ≤ ‖f s − f t‖²_{μ,2}`, and `τ : Fin p → T` a net
with projection `pr` and `‖f t − f (τ (pr t))‖_{μ,2} ≤ η` (`η > 0`). If the `L₂(μ)` packing
numbers satisfy `D(u) ≤ K (σ/u)^c` for `0 < u ≤ σ`, `σ ≥ η`, then for `x ≥ 0`, with
`I = η (√(log (1 + K)) + √(c log (σ/η)) + 2√c)`,
`P(sup_t |G t − G (τ (pr t))| > K₀ I + x) ≤ exp(−x²/(2η²))`, `K₀ = subGaussianConst`. -/
theorem measureReal_gaussModulus_gt_le [Countable T] [NeZero p] (μ : Measure S)
    {f : T → S → ℝ} (hf2 : ∀ t, MemLp (f t) 2 μ) {Ω' : Type u} [MeasurableSpace Ω']
    {Q : Measure Ω'} {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hvar : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ)
    {τ : Fin p → T} {pr : T → Fin p} {η : ℝ} (hη : 0 < η)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η)
    {K c σ : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hησ : η ≤ σ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ σ →
      (lpPackingNumber 2 μ (ENNReal.ofReal u) (range f) : ℝ≥0∞)
        ≤ ENNReal.ofReal (K * (σ / u) ^ c))
    {x : ℝ} (hx : 0 ≤ x) :
    Q.real {ω | (subGaussianConst.{u, w} : ℝ)
        * (η * (√(Real.log (1 + K)) + √(c * Real.log (σ / η)) + 2 * √c)) + x
        < ⨆ t, |G ω t - G ω (τ (pr t))|}
      ≤ Real.exp (-(x ^ 2 / (2 * η ^ 2))) := by
  have := hG.isProbabilityMeasure
  set I := η * (√(Real.log (1 + K)) + √(c * Real.log (σ / η)) + 2 * √c) with hI_def
  have hI0 : 0 ≤ I := by positivity
  let Ti := PopIndex μ f
  have : Nonempty Ti := ⟨τ 0⟩
  let τ' : Fin p → Ti := τ
  let G' : Ω' → Ti → ℝ := G
  have hG' : IsGaussianProcess (fun t ω => G' ω t) Q := hG
  have hfin : ∀ s t : Ti, edist s t ≠ ⊤ := fun s t =>
    ((hf2 s).sub (hf2 t)).eLpNorm_ne_top
  have hsq : ∀ s t : Ti, (edist s t).toReal ^ 2 = ∫ x, (f s x - f t x) ^ 2 ∂μ := by
    intro s t
    rw [edist_popIndex, eLpNorm_two_eq_ofReal_sqrt ((hf2 s).sub (hf2 t)),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    rfl
  have hsg : IsSubGaussianProcess (fun t ω => G' ω t) Q :=
    isSubGaussianProcess_of_variance_le hG' h0 hfin fun s t => (hvar s t).trans (hsq s t).ge
  have hGm : ∀ t, AEMeasurable (fun ω => G' ω t) Q := fun t => hG'.aemeasurable t
  have hηn : (0 : ℝ≥0) < η.toNNReal := Real.toNNReal_pos.2 hη
  have hnet' : ∀ t : Ti, edist t (τ' (pr t)) ≤ (η.toNNReal : ℝ≥0∞) := by
    intro t
    rw [edist_popIndex]
    exact (hnet t).trans_eq rfl
  have hD : ∀ u : ℝ, 0 < u → u ≤ σ →
      (packingNumber u.toNNReal (univ : Set Ti) : ℝ≥0∞) ≤ ENNReal.ofReal (K * (σ / u) ^ c) :=
    fun u hu hus => (ENat.toENNReal_le.2 (packingNumber_popIndex_le μ f _)).trans
      (hpack u hu hus)
  have hcov := coveringIntegral_le_of_packingNumber_le (T := Ti) hK hc hηn
    (by rw [Real.coe_toNNReal _ hη.le]; exact hησ) hD
  rw [Real.coe_toNNReal _ hη.le] at hcov
  have hE := lintegral_netModulus_le_of_isSubGaussianProcess Q hGm hsg hηn hnet'
  have hE' : ∫⁻ ω, ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ ∂Q
      ≤ ENNReal.ofReal ((subGaussianConst.{u, w} : ℝ) * I) := by
    refine hE.trans ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    gcongr
  have hm : ∫ ω, ⨆ t, |G' ω t - G' ω (τ' (pr t))| ∂Q
      ≤ (subGaussianConst.{u, w} : ℝ) * I :=
    integral_iSup_abs_le_of_lintegral_le (X := fun t ω => G' ω t - G' ω (τ' (pr t)))
      (fun t => (hGm t).sub (hGm _)) (by positivity) hE'
  have hvar' : ∀ t : Ti, Var[fun ω => G' ω t - G' ω (τ' (pr t)); Q] ≤ η ^ 2 := by
    intro t
    refine (hvar t (τ (pr t))).trans ?_
    rw [← hsq t (τ' (pr t))]
    have h := hnet' t
    have h1 : (edist t (τ' (pr t))).toReal ≤ η := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top h
      rwa [ENNReal.coe_toReal, Real.coe_toNNReal _ hη.le] at this
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  have hmeas : AEMeasurable (fun ω => ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ) Q :=
    AEMeasurable.iSup fun t => ((hGm t).sub (hGm _)).eNorm
  have hfinE : ∫⁻ ω, ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ ∂Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE'
  have hbdd : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G' ω t - G' ω (τ' (pr t))|) := by
    filter_upwards [ae_lt_top' hmeas hfinE] with ω hω
    refine ⟨(⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ).toReal, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 : ‖G' ω t - G' ω (τ' (pr t))‖ₑ ≤ ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ :=
      le_iSup (fun t => ‖G' ω t - G' ω (τ' (pr t))‖ₑ) t
    have h2 := ENNReal.toReal_mono hω.ne h1
    rwa [toReal_eNorm, Real.norm_eq_abs] at h2
  have hB := SupremumCoupling.measureReal_netModulus_gt_le_sharp hG'
    (fun t => τ' (pr t)) hη hvar' hbdd hm (r := x / η) (div_nonneg hx hη.le)
  have he1 : x / η * η = x := div_mul_cancel₀ x hη.ne'
  have he2 : (x / η) ^ 2 / 2 = x ^ 2 / (2 * η ^ 2) := by field_simp
  rw [he1, he2] at hB
  exact hB

end Modulus

section VCType

variable {S : Type*} [MeasurableSpace S]

/-- **Population packing numbers of a VC-type class in the form needed by Dudley's bound**: if
`𝓕` is VC type with envelope `F` and constants `A ≥ 1`, `v ≥ 0` (`SupremumCoupling.IsVCType`), `μ`
is a probability measure, `F ∈ L₂(μ)`, `|f| ≤ F` for `f ∈ 𝓕`, and `‖F‖_{μ,2} ≤ σ`, then
`D(u, 𝓕, L₂(μ)) ≤ A^v (σ/u)^v` for `0 < u ≤ σ`. -/
theorem IsVCType.lpPackingNumber_le_of_le {𝓕 : Set (S → ℝ)} {F : S → ℝ} {A v : ℝ}
    (hVC : IsVCType 𝓕 F A v) (hA : 1 ≤ A) (hv : 0 ≤ v) (μ : Measure S) [IsProbabilityMeasure μ]
    (hFm : Measurable F) (hF2 : MemLp F 2 μ) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hfF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {σ : ℝ} (hFσ : (eLpNorm F 2 μ).toReal ≤ σ) {u : ℝ}
    (hu : 0 < u) (hus : u ≤ σ) :
    (lpPackingNumber 2 μ (ENNReal.ofReal u) 𝓕 : ℝ≥0∞) ≤ ENNReal.ofReal (A ^ v * (σ / u) ^ v) := by
  have hσ0 : 0 < σ := hu.trans_le hus
  have hAv : 1 ≤ A ^ v := Real.one_le_rpow hA hv
  have hsu : 1 ≤ σ / u := (one_le_div hu).2 hus
  have hsuv : 1 ≤ (σ / u) ^ v := Real.one_le_rpow hsu hv
  have h𝓕2 : ∀ f ∈ 𝓕, MemLp f 2 μ := fun f hf =>
    hF2.of_le (h𝓕m f hf).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hfF f hf x).trans (le_abs_self _))
  set φ := (eLpNorm F 2 μ).toReal with hφ
  by_cases hF0 : eLpNorm F 2 μ = 0
  · have h1 := lpPackingNumber_le_one_of_envelope_eLpNorm_eq_zero one_le_two h𝓕m hfF hF0
      (ENNReal.ofReal u)
    refine (ENat.toENNReal_le.2 h1).trans ?_
    rw [ENat.toENNReal_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hφ0 : 0 < φ := ENNReal.toReal_pos hF0 hF2.eLpNorm_ne_top
  rcases le_or_gt u φ with huφ | hφu
  · have hε0 : 0 < u / φ := div_pos hu hφ0
    have hε1 : u / φ ≤ 1 := (div_le_one hφ0).2 huφ
    have h := IsVCType.lpPackingNumber_le_of_memLp hVC (zero_le_one.trans hA) μ hFm hF2 hF0
      h𝓕m h𝓕2 hε0 hε1
    rw [← hφ, div_mul_cancel₀ u hφ0.ne'] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.mul_rpow (by linarith) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hv
    rw [div_div_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hFσ hu.le) (by linarith)
  · have h := IsVCType.lpPackingNumber_le_of_memLp hVC (zero_le_one.trans hA) μ hFm hF2 hF0
      h𝓕m h𝓕2 one_pos le_rfl
    rw [one_mul, div_one] at h
    have hanti : lpPackingNumber 2 μ (ENNReal.ofReal u) 𝓕
        ≤ lpPackingNumber 2 μ (φ.toNNReal : ℝ≥0∞) 𝓕 :=
      lpPackingNumber_anti (ENNReal.ofReal_le_ofReal hφu.le)
    refine (ENat.toENNReal_le.2 hanti).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith

end VCType

section CCKEleven

variable {S : Type*} [MeasurableSpace S] {T : Type w} {p : ℕ}

/-- **The Gaussian modulus along a net for VC-type classes**: under the hypotheses of
`measureReal_gaussModulus_gt_le` with the class `VC` type with envelope `F` and constants
`A ≥ 1`, `v ≥ 0`, and `‖F‖_{μ,2} ≤ σ`, `η ≤ σ`,
`P(sup_t |G t − G (τ (pr t))| > K₀ η (√(log (1 + A^v)) + √(v log (σ/η)) + 2√v) + x)`
`≤ exp(−x²/(2η²))`. -/
theorem measureReal_gaussModulus_gt_le_of_isVCType [Countable T] [NeZero p] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hfF : ∀ t z, |f t z| ≤ F z) (hF2 : MemLp F 2 μ) {A v : ℝ}
    (hVC : IsVCType (range f) F A v) (hA : 1 ≤ A) (hv : 0 ≤ v) {Ω' : Type u}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {G : Ω' → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hvar : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ)
    {τ : Fin p → T} {pr : T → Fin p} {η : ℝ} (hη : 0 < η)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η) {σ : ℝ}
    (hFσ : (eLpNorm F 2 μ).toReal ≤ σ) (hησ : η ≤ σ) {x : ℝ} (hx : 0 ≤ x) :
    Q.real {ω | (subGaussianConst.{u, w} : ℝ)
        * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (σ / η)) + 2 * √v)) + x
        < ⨆ t, |G ω t - G ω (τ (pr t))|}
      ≤ Real.exp (-(x ^ 2 / (2 * η ^ 2))) := by
  have hrm : ∀ g ∈ range f, Measurable g := by rintro _ ⟨t, rfl⟩; exact hfm t
  have hrF : ∀ g ∈ range f, ∀ z, |g z| ≤ F z := by rintro _ ⟨t, rfl⟩; exact hfF t
  have hf2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hfF t x).trans (le_abs_self _))
  exact measureReal_gaussModulus_gt_le μ hf2 hG h0 hvar hη hnet
    (Real.rpow_nonneg (zero_le_one.trans hA) _) hv hησ
    (fun u hu hus => IsVCType.lpPackingNumber_le_of_le hVC hA hv μ hFm hF2 hrm hrF hFσ hu hus)
    hx

/-- The deviation of `measureReal_gaussModulus_gt_le_of_isVCType` at radius `η = b/√n`,
`σ = b` and `x = η √(2 log n)` is at most `(5 K₀ + 2) η √Kₙ`. -/
lemma gaussModulus_threshold_le {m n : ℕ} (hn : 0 < n) {A b sig v K₀ : ℝ}
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b) (hK₀ : 0 ≤ K₀) :
    K₀ * (b * (√(n : ℝ))⁻¹ * (√(Real.log (1 + A ^ v))
        + √(v * Real.log (b / (b * (√(n : ℝ))⁻¹))) + 2 * √v))
        + b * (√(n : ℝ))⁻¹ * √(2 * Real.log n)
      ≤ (5 * K₀ + 2) * (b * (√(n : ℝ))⁻¹) * √(SupremumCoupling.vcComplexity m n A b sig v) := by
  set k := SupremumCoupling.vcComplexity m n A b sig v with hk
  have hb : 0 < b := hsig.trans_le hsigb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 1) hA
  have ha : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hA
  have hv0 : 0 ≤ v := by linarith
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hbs : 1 ≤ b / sig := (one_le_div hsig).2 hsigb
  have hlog : Real.log (A * b / sig) = Real.log A + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (by positivity)]
  have hbs0 : 0 ≤ Real.log (b / sig) := Real.log_nonneg hbs
  set M := max (Real.log n) (Real.log (A * b / sig)) with hM
  have hMa : Real.log A ≤ M := le_max_of_le_right (by rw [hlog]; linarith)
  have hMl : Real.log n ≤ M := le_max_left _ _
  have hkdef : k = Real.log m + v * M := rfl
  have hva : v * Real.log A ≤ k := by
    rw [hkdef]; nlinarith [mul_le_mul_of_nonneg_left hMa hv0]
  have hvl : v * Real.log n ≤ k := by
    rw [hkdef]; nlinarith [mul_le_mul_of_nonneg_left hMl hv0]
  have hvk : v ≤ k := by nlinarith
  have hlk : Real.log n ≤ k := by nlinarith
  have hk0 : 0 ≤ k := by linarith
  have hAv : 1 ≤ A ^ v := Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ)]) hv0
  have h1 : Real.log (1 + A ^ v) ≤ 4 * k := by
    have e1 : Real.log (1 + A ^ v) ≤ Real.log (2 * A ^ v) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow hA0] at e1
    have := Real.log_two_lt_d9
    nlinarith
  have hsq4 : √(4 * k) = 2 * √k := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq2 : √(2 * k) ≤ 2 * √k := by
    rw [← hsq4]; exact Real.sqrt_le_sqrt (by linarith)
  have e1 : √(Real.log (1 + A ^ v)) ≤ 2 * √k := hsq4 ▸ Real.sqrt_le_sqrt h1
  have hratio : b / (b * (√(n : ℝ))⁻¹) = √(n : ℝ) := by field_simp
  have e2 : √(v * Real.log (b / (b * (√(n : ℝ))⁻¹))) ≤ √k := by
    rw [hratio]
    refine Real.sqrt_le_sqrt ?_
    have : Real.log √(n : ℝ) ≤ Real.log n :=
      Real.log_le_log hs (Real.sqrt_le_iff.2 ⟨hn'.le, by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith⟩)
    nlinarith [mul_le_mul_of_nonneg_left this hv0]
  have e3 : 2 * √v ≤ 2 * √k := by gcongr
  have e4 : √(2 * Real.log n) ≤ 2 * √k :=
    (Real.sqrt_le_sqrt (by linarith)).trans hsq2
  have hη0 : 0 ≤ b * (√(n : ℝ))⁻¹ := by positivity
  have hsum : √(Real.log (1 + A ^ v)) + √(v * Real.log (b / (b * (√(n : ℝ))⁻¹))) + 2 * √v
      ≤ 5 * √k := by linarith
  calc _ ≤ K₀ * (b * (√(n : ℝ))⁻¹ * (5 * √k)) + b * (√(n : ℝ))⁻¹ * (2 * √k) := by
        gcongr
    _ = _ := by ring

/-- **[CCK16], (11), with explicit constants**: let `f : T → S → ℝ` be a countable class of
measurable functions, VC type (`SupremumCoupling.IsVCType`) with measurable envelope `F ∈ L₂(μ)` and
constants `A ≥ e`, `v ≥ 1`, `‖F‖_{μ,2} ≤ b`, `0 < σ ≤ b`, and let `G` be a centered Gaussian
process with `Var(G s − G t) ≤ ‖f s − f t‖²_{μ,2}` (for instance the `μ`-Brownian bridge,
`Var(G s − G t) = Var_μ(f s − f t)`). For a net `τ` with projection `pr` and
`‖f t − f (τ (pr t))‖_{μ,2} ≤ b/√n`, every `n ≥ 1` and every `m`,
`P(sup_t |G t − G (τ (pr t))| > (5 K₀ + 2) (b/√n) √Kₙ) ≤ 1/n`, where
`Kₙ = log m + v (log n ∨ log (A b/σ))` (`SupremumCoupling.vcComplexity`) and
`K₀ = subGaussianConst`.

[CCK16] state `P(‖G_P‖_{𝓕_δ} > C σ √(Kₙ/n)) ≤ 2/n` for the increments over the
`σ/√n`-neighbourhoods; here the radius is `b/√n` (the radius of the net of
`SupremumCoupling.exists_supremumNet`), the scale `b` replaces `σ`, and the probability is `1/n`. -/
theorem measureReal_gaussModulus_gt_vcComplexity_le [Countable T] [NeZero p] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hfF : ∀ t z, |f t z| ≤ F z) (hF2 : MemLp F 2 μ) {A v : ℝ}
    (hVC : IsVCType (range f) F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) {Ω' : Type u}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {G : Ω' → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hvar : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ)
    {b sig : ℝ} (hsig : 0 < sig) (hsigb : sig ≤ b) (hFb : (eLpNorm F 2 μ).toReal ≤ b)
    {n : ℕ} (hn : 0 < n) {τ : Fin p → T} {pr : T → Fin p}
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (b * (√(n : ℝ))⁻¹))
    (m : ℕ) :
    Q.real {ω | (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (b * (√(n : ℝ))⁻¹)
        * √(SupremumCoupling.vcComplexity m n A b sig v) < ⨆ t, |G ω t - G ω (τ (pr t))|}
      ≤ (n : ℝ)⁻¹ := by
  have := hG.isProbabilityMeasure
  have hb : 0 < b := hsig.trans_le hsigb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hη : 0 < b * (√(n : ℝ))⁻¹ := by positivity
  have hησ : b * (√(n : ℝ))⁻¹ ≤ b :=
    mul_le_of_le_one_right hb.le (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.2 (by exact_mod_cast hn)))
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hx : 0 ≤ b * (√(n : ℝ))⁻¹ * √(2 * Real.log n) := by positivity
  have h := measureReal_gaussModulus_gt_le_of_isVCType μ hfm hFm hfF hF2 hVC hA1
    (by linarith) hG h0 hvar hη hnet hFb hησ hx
  have hexp : Real.exp (-((b * (√(n : ℝ))⁻¹ * √(2 * Real.log n)) ^ 2
      / (2 * (b * (√(n : ℝ))⁻¹) ^ 2))) = (n : ℝ)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt (by have := Real.log_natCast_nonneg n; positivity)]
    rw [show (b * (√(n : ℝ))⁻¹) ^ 2 * (2 * Real.log n) / (2 * (b * (√(n : ℝ))⁻¹) ^ 2)
      = Real.log n by field_simp]
    rw [Real.exp_neg, Real.exp_log hn']
  rw [hexp] at h
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans h
  simp only [mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt (gaussModulus_threshold_le hn hA hv hsig hsigb
    (NNReal.coe_nonneg _)) hω

end CCKEleven

end SupremumCoupling
end EmpiricalProcess
