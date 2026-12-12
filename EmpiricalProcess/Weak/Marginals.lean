/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.EmpiricalDonsker
import EmpiricalProcess.Weak.Portmanteau

/-!
# Weak limits as probability measures; marginal laws

* `WeakConv.isProbabilityMeasure`: along a nontrivial filter, a weak limit of maps on probability
  spaces has total mass one (apply Definition 1.3.3 to `f = 1`).
* `map_coordVec_eq`: the marginals of the limit in Theorem 1.5.4 are the given limit laws, as
  measures on `ℝ^k`.
* `weakConv_tight_iff`: **Theorem 1.5.4, first sentence** (p. 34), both directions: a net in
  `ℓ^∞(T)` converges weakly to a tight Borel probability measure iff it is asymptotically tight
  and its finite-dimensional marginals converge weakly;
* `ae_uniformContinuous_of_weakConv`: **Addendum 1.5.8** (p. 36), first statement, for a given
  semimetric; `ae_uniformContinuous_empProcLInf_limit`: the Donsker limit has `L₂(P)`-uniformly
  continuous paths almost surely;
* `exists_weakConv_empProcLInf_of_l2Bracketing'`: the bracketing Donsker theorem with the
  envelope supplied by the bracketing condition itself (Theorem 2.5.6, p. 194, needs no separate
  envelope hypothesis).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

section Limit

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [TopologicalSpace D]
  [MeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}

/-- **A weak limit is a probability measure** (along a nontrivial filter). -/
theorem WeakConv.isProbabilityMeasure [l.NeBot] (h : WeakConv μ X l L) :
    IsProbabilityMeasure L := by
  have h1 := h 1
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, outerExp_const] at h1
  have heq : ∫ _x, (1 : ℝ) ∂L = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at heq
  refine ⟨?_⟩
  by_contra hne
  rcases eq_top_or_lt_top (L univ) with htop | hlt
  · rw [htop, ENNReal.toReal_top] at heq; exact zero_ne_one heq
  · exact hne ((ENNReal.toReal_eq_one_iff _).1 heq)

end Limit

/-- **Marginal laws as measures**: if a finite Borel measure `ν` on `ℓ^∞(T)` has
`∫ g ∘ coordVec c dν = ∫ g dL` for every bounded continuous `g` on `ℝ^k`, and `L` is finite, then
the law of the coordinates `(z(c 1), …, z(c k))` under `ν` is `L`. -/
theorem map_coordVec_eq {T : Type*} {ν : Measure (LInf T)} [IsFiniteMeasure ν] {k : ℕ}
    {c : Fin k → T} {L : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure L]
    (h : ∀ g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ, ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂L) :
    ν.map (coordVec c) = L := by
  have hm : Measurable (coordVec c) := (continuous_coordVec c).measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hm.aemeasurable g.continuous.aestronglyMeasurable]
  exact h g

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The bracketing Donsker theorem** (Theorem 2.5.6, p. 194) with the envelope obtained from
the bracketing condition: there is a square-integrable envelope `G` for which `𝔾ₙ` converges
weakly in `ℓ^∞(𝓕)` to a tight Borel probability measure with centred normal marginals of
covariance `cov(f(X₀), g(X₀))`. The class is assumed nonempty (the empty class is trivially
Donsker). (The law of the limit does not depend on the envelope, which
only certifies that the sample paths are bounded.) -/
theorem exists_weakConv_empProcLInf_of_l2Bracketing' (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤) :
    ∃ (G : 𝒳 → ℝ) (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z),
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => empProcLInf (μ.map (X 0)) (hG2.integrable one_le_two) hG
          (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕),
        ν.map (coordVec φ) =
          multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) := by
  obtain ⟨G, -, -, hG2, hG⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJ
  obtain ⟨ν, hν, htν, hw, hmarg⟩ :=
    exists_weakConv_empProcLInf_of_l2Bracketing hX hind hid h𝓕m hJ hG2 hG
  exact ⟨G, hG2, hG, ν, hν, htν, hw, fun k φ => map_coordVec_eq (hmarg k φ)⟩

section Iff

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- **The converse half of Theorem 1.5.4** (p. 34): a net converging weakly to a tight Borel
probability measure on `ℓ^∞(T)` is asymptotically tight (Lemma 1.3.8 (ii)) and its marginals
converge weakly (continuous mapping). -/
theorem asymptoticallyTight_and_marginals_of_weakConv {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : WeakConv μ X l ν) :
    AsymptoticallyTight μ X l ∧ ∀ k (c : Fin k → T),
      WeakConv μ (fun i ω => coordVec c (X i ω)) l (ν.map (coordVec c)) :=
  ⟨h.asymptoticallyTight_of_isTight hν, fun _ c => h.map (continuous_coordVec c)⟩

/-- **Theorem 1.5.4, first sentence** (p. 34): a net `Xα : Ωα → ℓ^∞(T)` converges weakly to a
tight Borel probability measure iff it is asymptotically tight and its finite-dimensional
marginals converge weakly. (The second clause of the theorem, on versions of a given limit
process, is not formalized. The index set is assumed nonempty; for `T = ∅` both sides hold
trivially.) -/
theorem weakConv_tight_iff [l.NeBot] [Nonempty T] :
    (∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ X l ν) ↔
    AsymptoticallyTight μ X l ∧ ∀ k (c : Fin k → T), ∃ L : Measure (EuclideanSpace ℝ (Fin k)),
      WeakConv μ (fun i ω => coordVec c (X i ω)) l L := by
  constructor
  · rintro ⟨ν, hν, htν, h⟩
    obtain ⟨ht, hm⟩ := asymptoticallyTight_and_marginals_of_weakConv htν h
    exact ⟨ht, fun k c => ⟨_, hm k c⟩⟩
  · rintro ⟨ht, hm⟩
    choose Lm hLm using hm
    obtain ⟨ν, hν, htν, h, -⟩ := exists_weakConv_of_asymptoticallyTight Lm ht hLm
    exact ⟨ν, hν, htν, h⟩

end Iff

section Addendum

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

theorem continuous_apply_linf (t : T) : Continuous fun z : LInf T => z t :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs]
    exact abs_apply_sub_le z w t)

/-- **Addendum 1.5.8** (p. 36), first statement: if `Xα ⇝ ν` and the net is asymptotically
uniformly `ρ`-equicontinuous in probability, then almost all paths of the limit are uniformly
`ρ`-continuous. Here `ρ : T → T → ℝ` is arbitrary (no semimetric axioms or total boundedness are
needed; the proof uses only the open-set portmanteau bound), which makes the statement more
general. The second statement of the Addendum (the choice of `ρ`) is
`asymptoticallyEquicontinuous_of_weakConv` in `Weak.BoundedFunctions`. -/
theorem ae_uniformContinuous_of_weakConv [l.NeBot] {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν] (h : WeakConv μ X l ν) (ρ : T → T → ℝ)
    (haec : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      limsup (fun i => μ i {ω | ∃ s t, ρ s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
        ENNReal.ofReal η) :
    ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, ρ s t < δ → |z s - z t| ≤ ε := by
  set G : ℝ → ℝ → Set (LInf T) := fun ε δ => {z | ∃ s t, ρ s t < δ ∧ ε < |z s - z t|}
  have hGo : ∀ ε δ, IsOpen (G ε δ) := by
    intro ε δ
    have : G ε δ = ⋃ s, ⋃ t, ⋃ (_ : ρ s t < δ), {z : LInf T | ε < |z s - z t|} := by
      ext z; simp [G]
    rw [this]
    refine isOpen_iUnion fun s => isOpen_iUnion fun t => isOpen_iUnion fun _ => ?_
    exact isOpen_lt continuous_const
      (((continuous_apply_linf s).sub (continuous_apply_linf t)).abs)
  -- the limit gives small mass to each `G ε δ`
  have hsmall : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ν (G ε δ) ≤ ENNReal.ofReal η := by
    intro ε η hε hη
    obtain ⟨δ, hδ, hlim⟩ := haec ε η hε hη
    refine ⟨δ, hδ, ((h.le_liminf_one_sub_measure_of_isOpen (hGo ε δ)).trans ?_).trans hlim.le⟩
    refine (liminf_le_liminf (Eventually.of_forall fun i => ?_)).trans liminf_le_limsup
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = μ i univ := measure_univ.symm
      _ ≤ μ i ({ω | X i ω ∈ G ε δ} ∪ {ω | X i ω ∉ G ε δ}) := measure_mono fun ω _ => by
          by_cases hω : X i ω ∈ G ε δ
          · exact Or.inl hω
          · exact Or.inr hω
      _ ≤ μ i {ω | X i ω ∈ G ε δ} + μ i {ω | X i ω ∉ G ε δ} := measure_union_le _ _
  -- the bad sets are null
  set e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hedef
  have he : ∀ m, 0 < e m := fun m => by positivity
  set B : ℕ → Set (LInf T) := fun m => {z | ∀ δ : ℝ, 0 < δ → z ∈ G (e m) δ}
  have hB : ∀ m, ν (B m) = 0 := by
    intro m
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) zero_le
    obtain ⟨δ, hδ, hν⟩ := hsmall (e m) η (he m) (by exact_mod_cast hη)
    rw [zero_add]
    refine (measure_mono fun z hz =>
      (show ∀ δ : ℝ, 0 < δ → z ∈ G (e m) δ from hz) δ hδ).trans (hν.trans (le_of_eq ?_))
    exact ENNReal.ofReal_coe_nnreal
  have hnull : ν (⋃ m, B m) = 0 := measure_iUnion_null hB
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hzm : z ∉ B m := fun hzB => hz (mem_iUnion.2 ⟨m, hzB⟩)
  simp only [B, mem_ofPred_eq, not_forall] at hzm
  obtain ⟨δ, hδ, hzG⟩ := hzm
  refine ⟨δ, hδ, fun s t hst => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hzG ⟨s, t, hst, lt_trans (by exact hm) hlt⟩

end Addendum

section DonskerPaths

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The Donsker limit has uniformly continuous paths** (Addendum 1.5.8, p. 36, for the
`L₂(P)` seminorm): for members in `L₂(P)` and asymptotic `L₂(P)`-equicontinuity (`haec`), any
weak limit `ν` of `𝔾ₙ` in `ℓ^∞(𝓕)` concentrates on paths that are uniformly continuous for
`‖f − g‖_{P,2}`. No independence or entropy condition is used here beyond `haec`. -/
theorem ae_uniformContinuous_empProcLInf_limit
    {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) atTop ν) :
    ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ → |z s - z t| ≤ ε := by
  set P := μ.map (X 0)
  set ρ : 𝓕 → 𝓕 → ℝ := fun s t => (eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P).toReal
  have hρ : ∀ s t : 𝓕, eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P ≠ ⊤ := fun s t =>
    ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top
  have key := ae_uniformContinuous_of_weakConv (Ω := fun _ : ℕ => Ω) h ρ fun ε η hε hη => by
    obtain ⟨δ, hδ, hev⟩ := haec ε hε (ENNReal.ofReal (η / 2))
      (ENNReal.ofReal_pos.2 (half_pos hη))
    refine ⟨δ, hδ, lt_of_le_of_lt (limsup_le_of_le (h := hev.mono fun n hn =>
      (measure_mono fun ω hω => ?_).trans hn)) ((ENNReal.ofReal_lt_ofReal_iff hη).2
        (half_lt_self hη))⟩
    obtain ⟨s, t, hst, hgt⟩ := hω
    refine ⟨s, s.2, t, t.2, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal (hρ s t)]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 hst
    · rw [empProc_sub ((hf2 s s.2).integrable one_le_two) ((hf2 t t.2).integrable one_le_two)]
      simpa using hgt
  filter_upwards [key] with z hz ε hε
  obtain ⟨δ, hδ, hzδ⟩ := hz ε hε
  exact ⟨δ, hδ, fun s t hst => hzδ s t (ENNReal.toReal_lt_of_lt_ofReal hst)⟩

end DonskerPaths

end EmpiricalProcess
