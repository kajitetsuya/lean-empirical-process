/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKModuli
import EmpiricalProcess.Donsker.UniformEntropyDiscrete

/-!
# Native covering and moment inputs for CCK approximation

Chernozhukov, Chetverikov and Kato (2016), Definition 2.1 and conditions
(B)–(C), p. 3635, use internal open covers over finitely discrete probability
laws and an envelope Lq norm. Internal open covers at half the packing radius
give the library packing constant `2A`. A zero empirical envelope norm does
not require a covering convention, because the library VC predicate guards it.
-/

namespace EmpiricalProcess.CCKSourceInputs

noncomputable section

open MeasureTheory ProbabilityTheory Set CCKModuli
open scoped ENNReal NNReal

variable {S : Type*} [MeasurableSpace S]

/-- The internal open L2 covering number in CCK (2016), Definition 2.1,
p. 3635. Centers belong to the class, and the distance is strictly less than
the radius. This extended-valued definition also specifies radii zero and
infinity; for measurable envelopes the guarded source condition below uses
only positive finite radii, by finite-discrete norm eligibility. -/
def internalOpenCoveringNumber (Q : Measure S) (𝓕 : Set (S → ℝ)) (r : ℝ≥0∞) : ℕ∞ :=
  ⨅ (C : Set (S → ℝ)) (_ : C ⊆ 𝓕)
    (_ : ∀ f ∈ 𝓕, ∃ g ∈ C, eLpNorm (f - g) 2 Q < r), C.encard

/-- The source VC-type covering condition of CCK (2016), Definition 2.1,
p. 3635: all finitely discrete probability laws and internal open covers.
The positive-normalizer guard leaves the source's unused zero-radius
convention unspecified. No positivity of the envelope norm for all laws is
imposed. Member and envelope measurability are separate downstream inputs. -/
def HasSourceVCType (𝓕 : Set (S → ℝ)) (F : S → ℝ) (A v : ℝ) : Prop :=
  ∀ (Q : Measure S), IsFinitelyDiscrete Q → IsProbabilityMeasure Q →
    eLpNorm F 2 Q ≠ 0 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (internalOpenCoveringNumber Q 𝓕
        (ENNReal.ofReal (ε * (eLpNorm F 2 Q).toReal)) : ℝ≥0∞) ≤
          ENNReal.ofReal ((A / ε) ^ v)

private theorem packing_two_mul_le_internalOpenCoveringNumber
    (Q : Measure S) (𝓕 : Set (S → ℝ)) (r : ℝ≥0∞) :
    lpPackingNumber 2 Q (2 * r) 𝓕 ≤ internalOpenCoveringNumber Q 𝓕 r := by
  classical
  refine le_iInf fun C => le_iInf fun _ => le_iInf fun hC => ?_
  refine iSup_le fun P => iSup_le fun hP => iSup_le fun hsep => ?_
  have hex : ∀ f ∈ P, ∃ g ∈ C, eLpNorm (f - g) 2 Q < r :=
    fun f hf => hC f (hP hf)
  let a : (S → ℝ) → (S → ℝ) := fun f => if h : f ∈ P then (hex f h).choose else f
  have ha : ∀ f (hf : f ∈ P), a f ∈ C ∧ eLpNorm (f - a f) 2 Q < r := by
    intro f hf
    simpa only [a, dite_eq_left hf] using (hex f hf).choose_spec
  apply Set.encard_le_encard_of_injOn (fun f hf => (ha f hf).1)
  intro f hf g hg hfg
  by_contra hne
  have hs := hsep hf hg hne
  have hd : eLpNorm (f - g) 2 Q ≤ r + r := by
    calc eLpNorm (f - g) 2 Q = eLpNorm ((f - a f) - (g - a g)) 2 Q := by
          congr 1
          rw [hfg]
          abel
      _ ≤ eLpNorm (f - a f) 2 Q + eLpNorm (g - a g) 2 Q :=
        eLpNorm_sub_le one_le_two
      _ ≤ r + r := add_le_add (ha f hf).2.le (ha g hg).2.le
  exact (not_lt_of_ge (by simpa only [two_mul] using hd)) hs

/-- CCK (2016), Definition 2.1, p. 3635, in the library packing convention:
native internal open covering constants `(A,v)` imply packing constants
`(2A,v)`. Only finitely discrete probability laws are used; the zero empirical
normalizer branch is vacuous. The empty class is included. -/
theorem HasSourceVCType.isVCType {𝓕 : Set (S → ℝ)} {F : S → ℝ} {A v : ℝ}
    (h : HasSourceVCType 𝓕 F A v) : IsVCType 𝓕 F (2 * A) v := by
  intro n y hy ε hε hε1
  have hn : 0 < n := pos_of_eLpNorm_empiricalMeasure_ne_zero hy
  have hQ := isProbabilityMeasure_empiricalMeasure y hn
  have hc := h (empiricalMeasure y) (isFinitelyDiscrete_empiricalMeasure y) hQ hy
    (ε / 2) (by positivity) (by linarith)
  have hp := packing_two_mul_le_internalOpenCoveringNumber (empiricalMeasure y) 𝓕
    (ENNReal.ofReal (ε / 2 * (eLpNorm F 2 (empiricalMeasure y)).toReal))
  have hr : (2 : ℝ≥0∞) * ENNReal.ofReal
      (ε / 2 * (eLpNorm F 2 (empiricalMeasure y)).toReal) =
      ((ε * (eLpNorm F 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [hr] at hp
  have he : A / (ε / 2) = 2 * A / ε := by ring
  exact (ENat.toENNReal_le.2 hp).trans (by simpa only [he] using hc)

private theorem memLp_of_sourceEnvelopeNorm (μ : Measure S) {F : S → ℝ} {q b : ℝ} (hq : 0 < q)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b) :
    MemLp F (ENNReal.ofReal q) μ :=
  (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq)).2 (hFb.trans_lt ENNReal.ofReal_lt_top)

/-- The genuine envelope-norm input of CCK (2016), condition (C), p. 3635,
implies lower L2, L3 and L4 membership and the same L2 norm bound when q≥4.
The separate member second, third and fourth moment bounds of (C) are not
deduced from an upper variance bound and remain separate downstream inputs. -/
theorem lowerMoments_of_sourceEnvelopeNorm (μ : Measure S) [IsProbabilityMeasure μ]
    {F : S → ℝ} {q b : ℝ} (hq : 4 ≤ q)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b) :
    MemLp F 2 μ ∧ MemLp F 3 μ ∧ MemLp F 4 μ ∧
      eLpNorm F 2 μ ≤ ENNReal.ofReal b := by
  have hm := memLp_of_sourceEnvelopeNorm μ (q := q) (by linarith) hFb
  have hk : ∀ k : ℕ, (k : ℝ) ≤ q → (k : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    intro k hk
    exact_mod_cast ENNReal.ofReal_le_ofReal hk
  exact ⟨hm.mono_exponent (hk 2 (by norm_num; linarith)),
    hm.mono_exponent (hk 3 (by norm_num; linarith)), hm.mono_exponent (hk 4 hq),
    (eLpNorm_le_eLpNorm_of_exponent_le (hk 2 (by norm_num; linarith))).trans hFb⟩

/-- CCK (2016), condition (C), p. 3635: an Lq envelope norm with q≥4
ensures integrability of every member's fourth power. This supplies actual
integrability before the separate fourth-moment upper bound is used; it does
not exploit the total Bochner integral's convention on nonintegrable functions. -/
theorem integrable_pow_four_of_sourceEnvelopeNorm
    (μ : Measure S) [IsProbabilityMeasure μ] {F g : S → ℝ}
    (hgm : Measurable g) (hgF : ∀ x, |g x| ≤ F x)
    {q b : ℝ} (hq : 4 ≤ q)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b) :
    Integrable (fun x => g x ^ 4) μ := by
  have hF4 := (lowerMoments_of_sourceEnvelopeNorm μ hq hFb).2.2.1
  have hg4 : MemLp g 4 μ := hF4.mono' hgm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hgF x)
  have habs : ∀ x, |g x| ^ (4 : ℕ) = g x ^ (4 : ℕ) := fun x => by
    rw [pow_abs, abs_of_nonneg (by positivity)]
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, habs] using
    hg4.integrable_norm_rpow (by norm_num) (by norm_num)

/-- CCK (2016), condition (C), p. 3635: the Lq envelope norm gives the
integrable absolute qth moment and its upper bound b^q. The exponent q is
real and at least four; b is nonnegative. This is the norm-to-moment direction,
not an additional moment premise. -/
theorem integral_abs_rpow_le_of_sourceEnvelopeNorm
    (μ : Measure S) {F : S → ℝ}
    {q b : ℝ} (hq : 4 ≤ q) (hb : 0 ≤ b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b) :
    Integrable (fun x => |F x| ^ q) μ ∧ (∫ x, |F x| ^ q ∂μ) ≤ b ^ q := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := by positivity
  have hm := memLp_of_sourceEnvelopeNorm μ (q := q) (by linarith) hFb
  have hi : Integrable (fun x => |F x| ^ q) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      hm.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  refine ⟨hi, ?_⟩
  have hI : 0 ≤ ∫ x, |F x| ^ q ∂μ := integral_nonneg fun x => by positivity
  have he := hm.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] at he
  rw [he] at hFb
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFb
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
    ENNReal.toReal_ofReal hb] at hr
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI _) hr hq0.le
  rwa [← Real.rpow_mul hI, inv_mul_cancel₀ hq0.ne', Real.rpow_one] at hpow

end

end EmpiricalProcess.CCKSourceInputs
