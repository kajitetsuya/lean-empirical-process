/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableComposition
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableSpikes

/-!
# A non-pointwise measurable general composition example

Lemma 3.13.14 (van der Vaart and Wellner (2023), p. 575) applies to singleton
indicators composed with a translation and the identity. The actual differences
and their squares have finite coefficient formulas even when sampled labels
coincide. Their P-measurability is proved directly under the input law.
-/

namespace EmpiricalProcess.TranslatedSpikes

open MeasureTheory ProbabilityTheory Set Filter Topology
open SingletonSpikes
open scoped ENNReal NNReal

/-- A composed difference in the non-pointwise measurable instance of
Lemma 3.13.14 (p. 575), with a fixed translation c. -/
noncomputable def translatedSpike (c a x : ℝ) : ℝ := spike a (x + c) - spike a x

private noncomputable def label {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (j : Bool × Fin n) : ℝ :=
  if j.1 then x j.2 + c else x j.2

private theorem coefficient_sup_pow (c : ℝ) {k : ℕ} (hk : 0 < k) (n : ℕ)
    (e : Fin n → ℝ) (x : Fin n → ℝ) :
    (⨆ f ∈ range (fun a x => translatedSpike c a x ^ k), ‖∑ i, e i * f (x i)‖ₑ) =
      ⨆ j : Bool × Fin n, ‖∑ i, e i * translatedSpike c (label c x j) (x i) ^ k‖ₑ := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup_le fun j => ?_)
  · obtain ⟨a, rfl⟩ := hf
    by_cases ha : ∃ j : Bool × Fin n, label c x j = a
    · obtain ⟨j, hj⟩ := ha
      rw [← hj]
      exact le_iSup (fun j : Bool × Fin n =>
        ‖∑ i, e i * translatedSpike c (label c x j) (x i) ^ k‖ₑ) j
    · have h0 : ∀ i : Fin n, x i ≠ a := fun i hi => ha ⟨(false, i), hi⟩
      have h1 : ∀ i : Fin n, x i + c ≠ a := fun i hi => ha ⟨(true, i), hi⟩
      simp only [translatedSpike, spike, indicator_apply, mem_singleton_iff,
        Pi.one_apply, h0, h1, ite_false, sub_self, zero_pow hk.ne', mul_zero,
        Finset.sum_const_zero, enorm_zero]
      exact bot_le
  · exact le_iSup₂ (f := fun f (_ : f ∈ range (fun a x => translatedSpike c a x ^ k)) =>
      ‖∑ i, e i * f (x i)‖ₑ) (fun z => translatedSpike c (label c x j) z ^ k)
        ⟨label c x j, rfl⟩

private theorem isPMeasurableClass_pow (P : Measure ℝ) (c : ℝ) {k : ℕ} (hk : 0 < k) :
    IsPMeasurableClass P (range (fun a x => translatedSpike c a x ^ k)) := by
  classical
  refine ⟨?_, fun n e => ?_⟩
  · rintro f ⟨a, rfl⟩
    have hm := (isPMeasurableClass_spikes P).1 (spike a) ⟨a, rfl⟩
    exact ((hm.comp (measurable_id.add_const c)).sub hm).pow_const k
  have hlabel : ∀ j : Bool × Fin n, Measurable (fun x : Fin n → ℝ => label c x j) := by
    intro j
    cases hj : j.1 <;> simp only [label, hj, Bool.false_eq_true, ite_false, ite_true]
    · exact measurable_pi_apply j.2
    · exact (show Measurable (fun x : Fin n → ℝ => x j.2) from
        measurable_pi_apply j.2).add_const c
  have hm : Measurable fun x : Fin n → ℝ =>
      ⨆ j : Bool × Fin n, ‖∑ i, e i * translatedSpike c (label c x j) (x i) ^ k‖ₑ := by
    refine Measurable.iSup fun j => (Finset.measurable_sum _ fun i _ => ?_).eNorm
    have hpi : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
    have h1 : Measurable (fun x : Fin n → ℝ =>
        if x i + c = label c x j then (1 : ℝ) else 0) := Measurable.ite (measurableSet_eq_fun
      (hpi.add_const c) (hlabel j))
      (measurable_const : Measurable (fun _ : Fin n → ℝ => (1 : ℝ)))
      (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))
    have h0 : Measurable (fun x : Fin n → ℝ =>
        if x i = label c x j then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun hpi (hlabel j))
      (measurable_const : Measurable (fun _ : Fin n → ℝ => (1 : ℝ)))
      (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))
    simpa only [translatedSpike, spike, indicator_apply, mem_singleton_iff, Pi.one_apply,
      Pi.sub_apply] using ((h1.sub h0).pow_const k).const_mul (e i)
  simpa only [coefficient_sup_pow c hk n e] using hm.aemeasurable

/-- The actual composed-difference auxiliary condition of Lemma 3.13.14
(p. 575) holds for every input law, by its finite coefficient formula. -/
theorem isPMeasurableClass_translatedSpikes (P : Measure ℝ) (c : ℝ) :
    IsPMeasurableClass P (range (translatedSpike c)) := by
  simpa only [pow_one] using isPMeasurableClass_pow P c (by norm_num : 0 < 1)

/-- The separate squared-class auxiliary condition of Lemma 3.13.14 (p. 575)
holds directly for the translated differences. Coincident labels are included. -/
theorem isPMeasurableClass_sq_translatedSpikes (P : Measure ℝ) (c : ℝ) :
    IsPMeasurableClass P ((fun f x => f x ^ 2) '' range (translatedSpike c)) := by
  have he : (fun f x => f x ^ 2) '' range (translatedSpike c) =
      range (fun a x => translatedSpike c a x ^ 2) := by
    ext f
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨translatedSpike c a, ⟨a, rfl⟩, rfl⟩
  rw [he]
  exact isPMeasurableClass_pow P c (by norm_num : 0 < 2)

/-- Population L2 nullity in the Lemma 3.13.14 (p. 575) translated-spike example:
each fixed composed difference is supported on at most two population-null points. -/
theorem eLpNorm_translatedSpike_eq_zero (P : Measure ℝ) [NullSingletonClass P]
    (c a : ℝ) : eLpNorm (translatedSpike c a) 2 P = 0 := by
  have he : translatedSpike c a =ᵐ[P] (0 : ℝ → ℝ) := by
    filter_upwards [P.ae_ne a, P.ae_ne (a - c)] with x hx hx'
    have hxc : x + c ≠ a := by intro h; apply hx'; linarith
    simp [translatedSpike, spike, hx, hxc]
  rw [eLpNorm_congr_ae he]
  simp

private theorem translatedSpike_self {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    translatedSpike c a a = -1 := by
  have h : a + c ≠ a := by intro h; apply hc; linarith
  simp [translatedSpike, spike, h]

private theorem translatedSpike_nonneg {c a b : ℝ} (hab : a ≠ b) :
    0 ≤ translatedSpike c b a := by
  simp only [translatedSpike, spike, indicator_apply, mem_singleton_iff,
    Pi.one_apply, hab, ite_false, sub_zero]
  split_ifs <;> norm_num

/-- The actual difference class in the Lemma 3.13.14 (p. 575) example has no
countable pointwise approximating subclass at any nonzero translation. -/
theorem not_isPointwiseMeasurable_translatedSpikes {c : ℝ} (hc : c ≠ 0) :
    ¬ IsPointwiseMeasurable (range (translatedSpike c)) := by
  intro hp
  obtain ⟨hm, G, hG, hGc, happ⟩ := hp
  have hinj : Function.Injective (translatedSpike c) := by
    intro a b hab
    by_contra hne
    have h := congrFun hab a
    rw [translatedSpike_self hc] at h
    have h0 := translatedSpike_nonneg (c := c) hne
    linarith
  have hall : ∀ a : ℝ, translatedSpike c a ∈ G := by
    intro a
    obtain ⟨g, hg, hlim⟩ := happ (translatedSpike c a) ⟨a, rfl⟩
    have h : Tendsto (fun m => g m a) atTop (𝓝 (-1 : ℝ)) := by
      simpa only [translatedSpike_self hc] using hlim a
    obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2))).exists
    obtain ⟨b, hb⟩ := hG (hg m)
    by_cases hab : a = b
    · exact (hab ▸ hb) ▸ hg m
    · have h0 := translatedSpike_nonneg (c := c) hab
      rw [hb] at h0
      linarith
  have hcount : (translatedSpike c ⁻¹' G).Countable := hGc.preimage hinj
  have he : translatedSpike c ⁻¹' G = univ := eq_univ_of_forall hall
  rw [he] at hcount
  exact not_countable_univ hcount

private theorem composedClass_eq (c : ℝ) :
    ((fun φ : ℝ → ℝ => φ ∘ (fun x => x + c) - φ ∘ id) '' spikes) =
      range (translatedSpike c) := by
  ext f
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨spike a, ⟨a, rfl⟩, rfl⟩

/-- A fully discharged non-pointwise measurable instance of Lemma 3.13.14
(van der Vaart and Wellner (2023), p. 575): singleton indicators are composed
with the identity and translations of size one over sqrt(n+1). Both actual
auxiliary classes are P-measurable, their population radii vanish, and the
literal centered supremum converges in outer probability on the canonical iid sample. -/
theorem tendsto_measure_sup_empProc_translatedSpikes {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw uniformLaw {ω | ∃ a : ℝ,
      x < |empProc uniformLaw (translatedSpike ((Real.sqrt (n + 1))⁻¹) a)
        (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hΦm := (isPMeasurableClass_spikes uniformLaw).1
  have hbound : ∀ f ∈ spikes, ∀ z, |f z| ≤ (1 : ℝ) := by
    rintro f ⟨a, rfl⟩ z
    by_cases hz : z = a <;> simp [spike, hz]
  have hJ : uniformEntropyIntegral spikes (fun _ => 1) 1 ≠ ⊤ :=
    uniformEntropyIntegral_ne_top_of_tendsto
      (tendsto_uniformEntropyIntegral_of_isVCClass isVCSubgraph_spikes hΦm
        measurable_const hbound) 1
  have hD : ∀ n : ℕ, IsPMeasurableClass uniformLaw
      ((fun φ : ℝ → ℝ => φ ∘ (fun z => z + (Real.sqrt (n + 1))⁻¹) - φ ∘ id) '' spikes) := by
    intro n
    rw [composedClass_eq]
    exact isPMeasurableClass_translatedSpikes uniformLaw _
  have hSq : ∀ n : ℕ, IsPMeasurableClass uniformLaw ((fun f z => f z ^ 2) ''
      ((fun φ : ℝ → ℝ => φ ∘ (fun z => z + (Real.sqrt (n + 1))⁻¹) - φ ∘ id) '' spikes)) := by
    intro n
    rw [composedClass_eq]
    exact isPMeasurableClass_sq_translatedSpikes uniformLaw _
  have hL2 : Tendsto (fun n : ℕ => ⨆ φ ∈ spikes,
      eLpNorm (φ ∘ (fun z => z + (Real.sqrt (n + 1))⁻¹) - φ ∘ id) 2 uniformLaw)
        atTop (𝓝 0) := by
    have he : ∀ n : ℕ, (⨆ φ ∈ spikes,
        eLpNorm (φ ∘ (fun z => z + (Real.sqrt (n + 1))⁻¹) - φ ∘ id) 2 uniformLaw) = 0 := by
      intro n
      refine le_antisymm (iSup₂_le fun f hf => ?_) bot_le
      obtain ⟨a, rfl⟩ := hf
      exact (eLpNorm_translatedSpike_eq_zero uniformLaw _ a).le
    simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have h := tendsto_measure_sup_empProc_comp_of_pMeasurable_uniformEntropy uniformLaw
    (canonLaw uniformLaw) measurable_canonSample (iIndepFun_canonSample uniformLaw)
    (map_canonSample uniformLaw) hΦm measurable_const (fun _ => zero_le_one) hbound hJ
    measurable_id (fun _ => measurable_id.add_const _) hD hSq
    (by simp [RandomEmpirical.eLpNorm_one_two_eq_one]) (C := 1)
    (by intro n; change eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 uniformLaw ≤ ENNReal.ofReal 1
        rw [RandomEmpirical.eLpNorm_one_two_eq_one, ENNReal.ofReal_one])
    (fun ε hε => RandomEmpirical.tendsto_lindeberg_of_le (G := fun _ => (1 : ℝ))
      measurable_const (by simp) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hε) hL2 hx
  convert h using 1
  funext n
  congr 1
  ext ω
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨spike a, ⟨a, rfl⟩, ha⟩
  · rintro ⟨φ, ⟨a, rfl⟩, ha⟩
    exact ⟨a, ha⟩

end EmpiricalProcess.TranslatedSpikes
