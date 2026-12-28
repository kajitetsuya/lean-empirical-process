/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.LInfty
import EmpiricalProcess.Weak.FiniteDimCLT
import EmpiricalProcess.Bracketing.L2Donsker
import EmpiricalProcess.Donsker.VCDonsker

/-!
# The empirical process in `ℓ^∞(𝓕)`

van der Vaart and Wellner (2023), §2.1 and Theorem 1.5.4 (p. 34). For a class `𝓕` with an
integrable envelope `G`, every sample path `f ↦ 𝔾ₙ f` is bounded by
`n^{-1/2} ∑ᵢ (G(Xᵢ) + P G)`, so `𝔾ₙ` is a map into `ℓ^∞(𝓕)` (`empProcLInf`). For an i.i.d.
sequence:

* each coordinate `𝔾ₙ f`, `f ∈ L₂(P)`, is asymptotically tight, by Chebyshev's inequality,
  `E 𝔾ₙ f = 0` and `Var 𝔾ₙ f ≤ Var f` (with equality for `n ≥ 1`) (`asymptoticallyTight_empProc`);
* finite `L₂(P)`-nets of `𝓕` together with asymptotic equicontinuity in the `L₂(P)` form give
  the finite-approximation condition (1.5.5), hence asymptotic tightness of `𝔾ₙ` in `ℓ^∞(𝓕)`
  by Theorem 1.5.6 (`asymptoticallyTight_empProcLInf`);
* the marginals `(𝔾ₙ f₁, …, 𝔾ₙ f_k)` converge to the centered normal law with the covariance
  matrix of the `fⱼ` (`tendstoInDistribution_empProcLInf_marginal`).

These are the hypotheses of Theorem 1.5.4 (tightness plus marginal convergence for every finite
set of indices), and they are verified for VC-subgraph classes and for classes with a finite
`L₂(P)` bracketing integral. Asymptotic measurability is not a hypothesis there: Lemma 1.5.2
derives it from asymptotic tightness and measurable coordinates, and each `𝔾ₙ f` is measurable.
The Gaussian marginals come from one covariance kernel, so they are consistent, and the second
clause of Theorem 1.5.4 would give `𝔾ₙ ⇝` a tight Gaussian process in `ℓ^∞(𝓕)`. Theorem 1.5.4
itself is not formalized. A square-integrable envelope is a sufficient condition used here, not
the general one (Theorem 2.6.8 allows `P*(F > x) = o(x⁻²)`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Bounded sample paths -/

/-- The envelope bound `|𝔾ₙ f| ≤ n^{-1/2} ∑ᵢ (G(yᵢ) + P G)`. -/
theorem abs_empProc_le_envelope {P : Measure 𝒳} {G : 𝒳 → ℝ} (hGi : Integrable G P) {f : 𝒳 → ℝ}
    (hf : ∀ z, |f z| ≤ G z) {n : ℕ} (y : Fin n → 𝒳) :
    |empProc P f y| ≤ (Real.sqrt n)⁻¹ * ∑ i, (G (y i) + ∫ z, G z ∂P) := by
  have hint : |∫ z, f z ∂P| ≤ ∫ z, G z ∂P :=
    (abs_integral_le_integral_abs).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hGi
        (Eventually.of_forall hf))
  rw [empProc, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (inv_nonneg.2 (Real.sqrt_nonneg _))
  exact (abs_sub _ _).trans (add_le_add (hf _) hint)

/-- **The empirical process as a map into `ℓ^∞(𝓕)`**: `f ↦ 𝔾ₙ f` at the sample `y`, for a class
with an integrable envelope `G`. -/
noncomputable def empProcLInf (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (y : Fin n → 𝒳) :
    LInf 𝓕 :=
  ⟨fun f => empProc P f y, memℓp_infty_iff.2 ⟨(Real.sqrt n)⁻¹ * ∑ i, (G (y i) + ∫ z, G z ∂P), by
    rintro _ ⟨f, rfl⟩
    show ‖empProc P f y‖ ≤ _
    rw [Real.norm_eq_abs]
    exact abs_empProc_le_envelope hGi (hG f f.2) y⟩⟩

@[simp]
theorem empProcLInf_apply (P : Measure 𝒳) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (y : Fin n → 𝒳) (f : 𝓕) :
    empProcLInf P hGi hG y f = empProc P f y := rfl

/-! ### Coordinates: Chebyshev's inequality -/

section Coordinates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- Mean and variance of a coordinate: `E 𝔾ₙ f = 0` and `Var 𝔾ₙ f ≤ Var f(X₀)`. -/
theorem integral_variance_empProc (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hf2 : MemLp (f ∘ X 0) 2 μ) (n : ℕ) :
    MemLp (fun ω => empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)) 2 μ ∧
      μ[fun ω => empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)] = 0 ∧
      Var[fun ω => empProc (μ.map (X 0)) f (fun i : Fin n => X i ω); μ] ≤ Var[f ∘ X 0; μ] := by
  set m := ∫ z, f z ∂(μ.map (X 0)) with hm
  set Y : Fin n → Ω → ℝ := fun i ω => f (X i ω) - m with hY
  have hYm : ∀ i, MemLp (Y i) 2 μ := fun i =>
    ((hid i).comp hfm).memLp_iff.2 hf2 |>.sub (memLp_const m)
  have hYint : ∀ i, μ[Y i] = 0 := fun i => by
    have h1 : μ[f ∘ X i] = μ[f ∘ X 0] := ((hid i).comp hfm).integral_eq
    have h2 : μ[f ∘ X 0] = m := by
      rw [hm, integral_map (hX 0).aemeasurable hfm.aestronglyMeasurable]; rfl
    simp only [hY]
    have hfi : Integrable (fun ω => f (X i ω)) μ :=
      (((hid i).comp hfm).memLp_iff.2 hf2).integrable one_le_two
    rw [integral_sub hfi (integrable_const m)]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have : ∫ ω, f (X i ω) ∂μ = μ[f ∘ X i] := rfl
      rw [this, h1, h2, sub_self]
  have heq : (fun ω => empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)) =
      fun ω => (Real.sqrt n)⁻¹ * (∑ i, Y i) ω := by
    funext ω; simp only [empProc, hY, Finset.sum_apply, hm]
  rw [heq]
  have hSm : MemLp (∑ i, Y i) 2 μ := memLp_finsetSum' _ fun i _ => hYm i
  refine ⟨hSm.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    have : ∫ ω, (∑ i, Y i) ω ∂μ = ∑ i, μ[Y i] := by
      simp only [Finset.sum_apply]
      exact integral_finsetSum _ fun i _ => (hYm i).integrable one_le_two
    rw [this]
    simp [hYint]
  · rw [variance_const_mul]
    have hpair : Set.Pairwise ↑(Finset.univ : Finset (Fin n)) fun i j => Y i ⟂ᵢ[μ] Y j := by
      intro i _ j _ hij
      exact (hind.indepFun (Fin.val_injective.ne hij)).comp (hfm.sub_const m) (hfm.sub_const m)
    rw [IndepFun.variance_sum (fun i _ => hYm i) hpair]
    have hvar : ∀ i, Var[Y i; μ] = Var[f ∘ X 0; μ] := fun i => by
      rw [show Y i = fun ω => (f ∘ X i) ω - m from rfl,
        variance_sub_const ((hid i).comp hfm).aemeasurable_fst.aestronglyMeasurable,
        ((hid i).comp hfm).variance_eq]
    simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [variance_nonneg]
    have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [inv_pow, hs, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

/-- **Coordinates are asymptotically tight** (Chebyshev): for `f ∈ L₂(P)` measurable, the real
sequence `𝔾ₙ f` is asymptotically tight. -/
theorem asymptoticallyTight_empProc (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hf2 : MemLp (f ∘ X 0) 2 μ) :
    AsymptoticallyTight (fun _ : ℕ => μ)
      (fun n ω => empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)) atTop := by
  intro ε hε
  set V := Var[f ∘ X 0; μ]
  have hV : 0 ≤ V := variance_nonneg _ _
  set M : ℝ := Real.sqrt (V / ε) + 1 with hMdef
  have hM : 0 < M := by positivity
  refine ⟨Icc (-M) M, isCompact_Icc, fun δ hδ => ?_⟩
  refine limsup_le_of_le (h := Eventually.of_forall fun n => ?_)
  obtain ⟨hmem, hmean, hvar⟩ := integral_variance_empProc hX hind hid hfm hf2 n
  set Z := fun ω => empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)
  calc μ {ω | Z ω ∉ Metric.thickening δ (Icc (-M) M)}
      ≤ μ {ω | M ≤ |Z ω - μ[Z]|} := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq] at hω ⊢
        rw [hmean, sub_zero]
        by_contra hlt
        push Not at hlt
        exact hω (Metric.self_subset_thickening hδ _ (abs_le.1 hlt.le))
    _ ≤ ENNReal.ofReal (Var[Z; μ] / M ^ 2) := meas_ge_le_variance_div_sq hmem hM
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity)]
        have h1 : V / ε ≤ M ^ 2 := by
          have := Real.sq_sqrt (div_nonneg hV hε.le)
          nlinarith [Real.sqrt_nonneg (V / ε)]
        have h2 : V ≤ ε * M ^ 2 := by rwa [div_le_iff₀ hε, mul_comm] at h1
        linarith

end Coordinates

/-! ### Asymptotic tightness in `ℓ^∞(𝓕)` -/

/-- `𝔾ₙ` is linear: `𝔾ₙ(g − h) = 𝔾ₙ g − 𝔾ₙ h` for integrable `g, h`. -/
theorem empProc_sub {P : Measure 𝒳} {g h : 𝒳 → ℝ} (hg : Integrable g P) (hh : Integrable h P)
    {n : ℕ} (x : Fin n → 𝒳) : empProc P (g - h) x = empProc P g x - empProc P h x := by
  simp only [empProc, Pi.sub_apply, integral_sub hg hh, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

section Tightness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

omit [IsProbabilityMeasure μ] in
/-- Members of a class with a square-integrable envelope are in `L₂(P)`, and so are their
compositions with `X₀` in `L₂(μ)`. -/
theorem memLp_comp_of_envelope (hX0 : Measurable (X 0)) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 (μ.map (X 0))) {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : ∀ z, |f z| ≤ G z) :
    MemLp f 2 (μ.map (X 0)) ∧ MemLp (f ∘ X 0) 2 μ := by
  have h1 : MemLp f 2 (μ.map (X 0)) :=
    hG2.of_le hfm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hf z).trans (le_abs_self _))
  exact ⟨h1, (memLp_map_measure_iff hfm.aestronglyMeasurable hX0.aemeasurable).1 h1⟩

/-- **Asymptotic tightness of `𝔾ₙ` in `ℓ^∞(𝓕)`** (Theorem 1.5.6 applied to the empirical process):
for an i.i.d. sequence, a class of measurable functions in `L₂(P)` with an integrable envelope,
finite `L₂(P)`-nets in `𝓕` at every radius (equivalently, total boundedness in `L₂(P)`), and
asymptotic equicontinuity in the `L₂(P)` form, the empirical process is asymptotically tight in
`ℓ^∞(𝓕)`. The equicontinuity hypothesis, `∀ η, eventually P*(…) ≤ η` for some `δ`, is the book's
`lim_{δ ↓ 0} limsup P*(sup_{ρ < δ} |𝔾ₙ(f − g)| > x) = 0`, since the event shrinks with `δ`; the
measure of a set that need not be measurable is its outer measure. -/
theorem asymptoticallyTight_empProcLInf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    AsymptoticallyTight (fun _ : ℕ => μ)
      (fun n ω => empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) atTop := by
  classical
  set P := μ.map (X 0) with hPdef
  have hmem : ∀ f ∈ 𝓕, MemLp f 2 P ∧ MemLp (f ∘ X 0) 2 μ := fun f hf =>
    ⟨hf2 f hf, (memLp_map_measure_iff (hFm f hf).aestronglyMeasurable
      (hX 0).aemeasurable).1 (hf2 f hf)⟩
  refine asymptoticallyTight_of_partition (fun t => ?_) fun ε η hε hη => ?_
  · exact asymptoticallyTight_empProc hX hind hid (hFm t t.2) (hmem t t.2).2
  -- the cover
  obtain ⟨δ, hδ, hev⟩ := haec ε hε (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.2 (half_pos hη))
  obtain ⟨S, hS𝓕, hSnet⟩ := hnet (δ / 2) (half_pos hδ)
  let e := S.equivFin
  let Pc : Fin S.card → Set 𝓕 := fun j =>
    {f | eLpNorm ((f : 𝒳 → ℝ) - (e.symm j : 𝒳 → ℝ)) 2 P < ENNReal.ofReal (δ / 2)}
  refine ⟨S.card, Pc, fun t => ?_, lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_ofReal_iff hη |>.2
    (half_lt_self hη))⟩
  · obtain ⟨g, hgS, hg⟩ := hSnet t t.2
    exact ⟨e ⟨g, hgS⟩, by simpa [Pc] using hg⟩
  · refine limsup_le_of_le (h := hev.mono fun n hn => (measure_mono fun ω hω => ?_).trans hn)
    obtain ⟨j, s, hs, t, ht, hst⟩ := hω
    refine ⟨s, s.2, t, t.2, ?_, ?_⟩
    · set g : 𝒳 → ℝ := ((e.symm j : S) : 𝒳 → ℝ) with hgdef
      have hs' : eLpNorm ((s : 𝒳 → ℝ) - g) 2 P < ENNReal.ofReal (δ / 2) := hs
      have ht' : eLpNorm ((t : 𝒳 → ℝ) - g) 2 P < ENNReal.ofReal (δ / 2) := ht
      have hsub : (s : 𝒳 → ℝ) - t = ((s : 𝒳 → ℝ) - g) - ((t : 𝒳 → ℝ) - g) := by
        abel
      rw [hsub]
      calc eLpNorm (((s : 𝒳 → ℝ) - g) - ((t : 𝒳 → ℝ) - g)) 2 P
          ≤ eLpNorm ((s : 𝒳 → ℝ) - g) 2 P + eLpNorm ((t : 𝒳 → ℝ) - g) 2 P :=
            eLpNorm_sub_le one_le_two
        _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hs' ht'
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
    · rw [empProc_sub ((hmem s s.2).1.integrable one_le_two) ((hmem t t.2).1.integrable one_le_two)]
      simpa using hst

/-- **The marginals of `𝔾ₙ` in `ℓ^∞(𝓕)` converge** to the centered normal law with the covariance
matrix of the chosen functions (the second hypothesis of Theorem 1.5.4, p. 34). -/
theorem tendstoInDistribution_empProcLInf_marginal (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0))) {k : ℕ}
    (φ : Fin k → 𝓕) :
    TendstoInDistribution
      (fun n ω => (WithLp.toLp 2 fun j => empProcLInf (μ.map (X 0)) hGi
        hG (fun i : Fin n => X i ω) (φ j) : EuclideanSpace ℝ (Fin k)))
      atTop id (fun _ => μ)
      (multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) := by
  have hmem : ∀ j, MemLp ((φ j : 𝒳 → ℝ) ∘ X 0) 2 μ := fun j =>
    (memLp_map_measure_iff (hFm _ (φ j).2).aestronglyMeasurable (hX 0).aemeasurable).1
      (hf2 _ (φ j).2)
  have heq : (fun n ω => (WithLp.toLp 2 fun j => empProcLInf (μ.map (X 0))
      hGi hG (fun i : Fin n => X i ω) (φ j) :
        EuclideanSpace ℝ (Fin k))) = empiricalVec μ X fun j => (φ j : 𝒳 → ℝ) := by
    funext n ω
    simp only [empProcLInf_apply, empiricalVec, empProc]
    congr 1
    funext j
    rw [integral_map (hX 0).aemeasurable (hFm _ (φ j).2).aestronglyMeasurable,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun i => (φ j : 𝒳 → ℝ) (X i ω))]
    rfl
  rw [heq]
  exact tendstoInDistribution_empiricalVec (fun j => hFm _ (φ j).2) hmem hind hid

end Tightness

/-! ### VC-subgraph and bracketing classes -/

section Classes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- **Asymptotic tightness of `𝔾ₙ` in `ℓ^∞(𝓕)` for a VC-subgraph class** (through the proof of
Theorem 2.5.2 with Theorem 2.6.7, pointwise separability serving as the measurability device of
Theorem 2.6.8, under a square-integrable envelope): for a pointwise separable VC-subgraph class
of measurable functions with a measurable,
square-integrable envelope `F`, the empirical process is asymptotically tight in `ℓ^∞(𝓕)`. Its
marginals converge by `tendstoInDistribution_empProcLInf_marginal`. -/
theorem asymptoticallyTight_empProcLInf_of_vc (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hVC : IsVCClass (subgraph '' 𝓕)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 (μ.map (X 0)))
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable (μ.map (X 0)) 𝓕 𝓖) :
    AsymptoticallyTight (fun _ : ℕ => μ)
      (fun n ω => empProcLInf (μ.map (X 0)) (hF2.integrable one_le_two) hF
        (fun i : Fin n => X i ω)) atTop :=
  asymptoticallyTight_empProcLInf hX hind hid h𝓕m (hF2.integrable one_le_two) hF
    (fun f hf => (memLp_comp_of_envelope (hX 0) hF2 (h𝓕m f hf) (hF f hf)).1)
    (fun _ hε => exists_finite_net_of_vc hVC h𝓕m hFm hF hF2 hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_vc μ X hX hind hid hVC h𝓕m hFm hF hF2
      hsep hx hη)

/-- **Asymptotic tightness of `𝔾ₙ` in `ℓ^∞(𝓕)` for a class with a finite `L₂(P)` bracketing
integral** (with Theorem 2.5.6): for a class of measurable functions with
`J_[](1, 𝓕, L₂(P)) < ∞` and any
square-integrable envelope `G` (one exists, `exists_envelope_of_l2BracketingIntegral_ne_top`),
the empirical process is asymptotically tight in `ℓ^∞(𝓕)`. Its marginals converge by
`tendstoInDistribution_empProcLInf_marginal`. -/
theorem asymptoticallyTight_empProcLInf_of_l2Bracketing (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    AsymptoticallyTight (fun _ : ℕ => μ)
      (fun n ω => empProcLInf (μ.map (X 0)) (hG2.integrable one_le_two) hG
        (fun i : Fin n => X i ω)) atTop :=
  asymptoticallyTight_empProcLInf hX hind hid h𝓕m (hG2.integrable one_le_two) hG
    (fun f hf => (memLp_comp_of_envelope (hX 0) hG2 (h𝓕m f hf) (hG f hf)).1)
    (fun _ hε => exists_finite_net_of_l2BracketingIntegral_ne_top h𝓕m hJ hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hind hid h𝓕m
      hJ hx hη)

end Classes

end EmpiricalProcess
