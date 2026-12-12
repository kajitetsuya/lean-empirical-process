/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.GlivenkoCantelli
import EmpiricalProcess.Bracketing.L2Donsker
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Classes Lipschitz in a parameter

van der Vaart and Wellner (2023), §2.7.6, Theorem 2.7.17 (p. 246): if
`|f_s(x) − f_t(x)| ≤ d(s, t) F(x)` for every `s, t ∈ T` and `x`, then a finite `ε`-net
`t₁, …, t_p` of `(T, d)` gives the brackets `[f_{tᵢ} − εF, f_{tᵢ} + εF]`, of size `2ε‖F‖`, which
cover `{f_t : t ∈ T}`. Hence `N_[](2ε‖F‖, 𝓕, ‖·‖) ≤ N(ε, T, d)`.

Brackets here have size strictly below the radius (Definition 2.1.6, p. 132), and the brackets
above have size exactly `2ε‖F‖`; the bound is therefore stated at every radius `η > 2ε‖F‖`.
It is proved for `L₁(P)` and `L₂(P)` brackets, with `L_p` membership assumed for a single
`f_{t₀}` (it propagates along the family, `memLp_of_lipschitz`). Consequences:

* for a totally bounded parameter set and `P F < ∞`, the class is Glivenko–Cantelli
  (Theorem 2.4.1);
* if `(T, d)` has `ε`-nets of size at most `(K/ε)^V` for `0 < ε ≤ 1` and `P F² < ∞`, the
  `L₂(P)` bracketing integral is finite, so the formalized ingredients of Theorem 2.5.6
  (`Bracketing.L2Donsker`) apply.

The proof of the integral bound uses `log x ≤ x`, which is crude but enough for finiteness.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {T : Type*} [PseudoMetricSpace T]

omit [MeasurableSpace 𝒳] in
/-- The bracket `[f_s − εF, f_s + εF]` covers every `f_t` with `d(t, s) ≤ ε`. -/
theorem mem_bracket_of_lipschitz {f : T → 𝒳 → ℝ} {F : 𝒳 → ℝ}
    (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) {ε : ℝ} {s t : T}
    (hst : dist t s ≤ ε) (hF0 : ∀ x, 0 ≤ F x) :
    (fun x => f s x - ε * F x) ≤ f t ∧ f t ≤ fun x => f s x + ε * F x := by
  have h : ∀ x, |f t x - f s x| ≤ ε * F x := fun x =>
    (hlip t s x).trans (mul_le_mul_of_nonneg_right hst (hF0 x))
  refine ⟨fun x => ?_, fun x => ?_⟩ <;> have := abs_le.1 (h x) <;> simp only <;>
    linarith [this.1, this.2]

/-- Membership in `L_p(P)` propagates along a Lipschitz family: if `f_{t₀} ∈ L_p(P)` and
`F ∈ L_p(P)`, then every `f_t ∈ L_p(P)`, since `|f_t| ≤ |f_{t₀}| + d(t, t₀) F`. -/
theorem memLp_of_lipschitz {p : ℝ≥0∞} {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : 𝒳 → ℝ} (hF : MemLp F p P) (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x)
    {t₀ : T} (ht₀ : MemLp (f t₀) p P) (t : T) : MemLp (f t) p P := by
  refine ((ht₀.abs).add (hF.const_mul (dist t t₀))).of_le (hfm t).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h := hlip t t₀ x
  have h2 := abs_sub_abs_le_abs_sub (f t x) (f t₀ x)
  show ‖f t x‖ ≤ ‖|f t₀ x| + dist t t₀ * F x‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (by linarith : |f t x| ≤ |f t₀ x| + dist t t₀ * F x).trans (le_abs_self _)

/-- **Theorem 2.7.17 for `L_p(P)` brackets** (`p = 1, 2`), the core: a finite `ε`-net `S` of
`T` gives a cover of `{f_t}` by `|S|` brackets of `L_p(P)` size `2ε‖F‖_{P,p}`. -/
theorem lipschitz_bracket_cover {p : ℝ≥0∞} {f : T → 𝒳 → ℝ} {F : 𝒳 → ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x)
    {ε : ℝ} (hε : 0 ≤ ε) {S : Finset T} (hS : ∀ t, ∃ s ∈ S, dist t s ≤ ε) :
    ∀ t, ∃ s ∈ S, ((fun x => f s x - ε * F x) ≤ f t ∧ f t ≤ fun x => f s x + ε * F x) ∧
      eLpNorm ((fun x => f s x + ε * F x) - fun x => f s x - ε * F x) p P =
        ENNReal.ofReal (2 * ε) * eLpNorm F p P := by
  intro t
  obtain ⟨s, hs, hst⟩ := hS t
  refine ⟨s, hs, mem_bracket_of_lipschitz hlip hst hF0, ?_⟩
  have : ((fun x => f s x + ε * F x) - fun x => f s x - ε * F x) = (2 * ε) • F := by
    funext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]

/-- **Theorem 2.7.17, `L₂(P)` brackets** (p. 246): `N_[](η, {f_t}, L₂(P)) ≤ |S|` for a finite
`ε`-net `S` of `T` and every `η` with `2ε‖F‖_{P,2} < η`. -/
theorem l2BracketingNumber_le_of_lipschitz {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t))
    {t₀ : T} (hft₀ : MemLp (f t₀) 2 P) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF2 : MemLp F 2 P) (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) {ε : ℝ}
    (hε : 0 ≤ ε) {S : Finset T} (hS : ∀ t, ∃ s ∈ S, dist t s ≤ ε) {η : ℝ}
    (hη : ENNReal.ofReal (2 * ε) * eLpNorm F 2 P < ENNReal.ofReal η) :
    l2BracketingNumber P (ENNReal.ofReal η) (range f) ≤ S.card := by
  classical
  have hfL : ∀ t, MemLp (f t) 2 P := memLp_of_lipschitz hfm hF2 hlip hft₀
  let e := S.equivFin
  let b : Fin S.card → (𝒳 → ℝ) × (𝒳 → ℝ) := fun i =>
    ((fun x => f (e.symm i) x - ε * F x), (fun x => f (e.symm i) x + ε * F x))
  have hcov := lipschitz_bracket_cover (P := P) (p := 2) hF0 hlip hε hS
  refine iInf₂_le_of_le S.card ⟨b, fun i => ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ le_rfl
  · exact (hfm _).sub (hFm.const_mul ε)
  · exact (hfm _).add (hFm.const_mul ε)
  · exact (hfL _).sub (hF2.const_mul ε)
  · exact (hfL _).add (hF2.const_mul ε)
  · intro x
    have := hF0 x
    simp only [b]
    nlinarith
  · have hsz : eLpNorm ((fun x => f (e.symm i) x + ε * F x) - fun x => f (e.symm i) x - ε * F x)
        2 P = ENNReal.ofReal (2 * ε) * eLpNorm F 2 P := by
      have : ((fun x => f (e.symm i) x + ε * F x) - fun x => f (e.symm i) x - ε * F x) =
          (2 * ε) • F := by
        funext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
    show l2BracketSize P (b i).1 (b i).2 < _
    simp only [l2BracketSize, b]
    rw [hsz]
    exact hη
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, hbr, -⟩ := hcov t
    refine ⟨e ⟨s, hs⟩, ?_⟩
    simp only [b, Equiv.symm_apply_apply]
    exact hbr

/-- **Theorem 2.7.17, `L₁(P)` brackets** (p. 246). -/
theorem l1BracketingNumber_le_of_lipschitz {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t))
    {t₀ : T} (hft₀ : Integrable (f t₀) P) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : Integrable F P) (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) {ε : ℝ}
    (hε : 0 ≤ ε) {S : Finset T} (hS : ∀ t, ∃ s ∈ S, dist t s ≤ ε) {η : ℝ}
    (hη : ENNReal.ofReal (2 * ε) * eLpNorm F 1 P < ENNReal.ofReal η) :
    l1BracketingNumber P (ENNReal.ofReal η) (range f) ≤ S.card := by
  classical
  have hfL : ∀ t, Integrable (f t) P := fun t => memLp_one_iff_integrable.1
    (memLp_of_lipschitz hfm (memLp_one_iff_integrable.2 hF1) hlip
      (memLp_one_iff_integrable.2 hft₀) t)
  let e := S.equivFin
  let b : Fin S.card → (𝒳 → ℝ) × (𝒳 → ℝ) := fun i =>
    ((fun x => f (e.symm i) x - ε * F x), (fun x => f (e.symm i) x + ε * F x))
  have hcov := lipschitz_bracket_cover (P := P) (p := 1) hF0 hlip hε hS
  refine iInf₂_le_of_le S.card ⟨b, fun i => ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ le_rfl
  · exact (hfm _).sub (hFm.const_mul ε)
  · exact (hfm _).add (hFm.const_mul ε)
  · exact (hfL _).sub (hF1.const_mul ε)
  · exact (hfL _).add (hF1.const_mul ε)
  · intro x
    have := hF0 x
    simp only [b]
    nlinarith
  · have hsz : eLpNorm ((fun x => f (e.symm i) x + ε * F x) - fun x => f (e.symm i) x - ε * F x)
        1 P = ENNReal.ofReal (2 * ε) * eLpNorm F 1 P := by
      have : ((fun x => f (e.symm i) x + ε * F x) - fun x => f (e.symm i) x - ε * F x) =
          (2 * ε) • F := by
        funext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
    show l1BracketSize P (b i).1 (b i).2 < _
    simp only [l1BracketSize, b]
    rw [hsz]
    exact hη
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, hbr, -⟩ := hcov t
    refine ⟨e ⟨s, hs⟩, ?_⟩
    simp only [b, Equiv.symm_apply_apply]
    exact hbr

/-- A finite `ε`-net of a totally bounded pseudometric space. -/
theorem exists_finset_net_of_totallyBounded (hT : TotallyBounded (univ : Set T)) {ε : ℝ}
    (hε : 0 < ε) : ∃ S : Finset T, ∀ t, ∃ s ∈ S, dist t s ≤ ε := by
  obtain ⟨u, hu, hcov⟩ := Metric.totallyBounded_iff.1 hT ε hε
  refine ⟨hu.toFinset, fun t => ?_⟩
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hcov (mem_univ t))
  exact ⟨s, hu.mem_toFinset.2 hs, (Metric.mem_ball.1 hts).le⟩

/-- Choosing the net radius: for `c < ∞` and `η > 0`, the radius `ε = η / (2(c + 1))` satisfies
`ofReal (2ε) · c < ofReal η`. -/
theorem exists_radius_lt {c : ℝ≥0∞} (hc : c ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (2 * (η / (2 * (c.toReal + 1)))) * c < ENNReal.ofReal η := by
  have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have key : ENNReal.ofReal (2 * (η / (2 * (c.toReal + 1)))) * c =
      ENNReal.ofReal (2 * (η / (2 * (c.toReal + 1))) * c.toReal) := by
    rw [ENNReal.ofReal_mul (p := 2 * (η / (2 * (c.toReal + 1)))) (by positivity),
      ENNReal.ofReal_toReal hc]
  rw [key]
  refine (ENNReal.ofReal_lt_ofReal_iff hη).2 ?_
  have : 2 * (η / (2 * (c.toReal + 1))) * c.toReal = η * (c.toReal / (c.toReal + 1)) := by
    field_simp
  rw [this]
  have : c.toReal / (c.toReal + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  nlinarith

/-- Finite `L₁(P)` bracketing numbers for a class Lipschitz in a totally bounded parameter
(Theorem 2.7.17). -/
theorem l1BracketingNumber_ne_top_of_lipschitz {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t))
    {t₀ : T} (hft₀ : Integrable (f t₀) P) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : Integrable F P)
    (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) (hT : TotallyBounded (univ : Set T))
    {η : ℝ} (hη : 0 < η) : l1BracketingNumber P (ENNReal.ofReal η) (range f) ≠ ⊤ := by
  have hc : eLpNorm F 1 P ≠ ⊤ := (memLp_one_iff_integrable.2 hF1).eLpNorm_ne_top
  set ε := η / (2 * ((eLpNorm F 1 P).toReal + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨S, hS⟩ := exists_finset_net_of_totallyBounded hT hε
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top S.card)
    (l1BracketingNumber_le_of_lipschitz hfm hft₀ hFm hF0 hF1 hlip hε.le hS
      (exists_radius_lt hc hη))

/-- **Glivenko–Cantelli for classes Lipschitz in a totally bounded parameter** (Theorems 2.7.17
and 2.4.1), outer almost sure form: if `|f_s − f_t| ≤ d(s, t) F` with `F ≥ 0`, `P F < ∞`, each
`f_t` is measurable, some `f_{t₀}` is integrable, and `(T, d)` is totally bounded, then there
are measurable `Δₙ ≥ ‖ℙₙ − P‖_{f_t : t ∈ T}` with `Δₙ → 0` almost surely. (`F ≥ 0` is no
restriction: `max F 0` satisfies the same Lipschitz condition.) -/
theorem exists_measurable_majorant_tendsto_of_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t))
    {t₀ : T} (hft₀ : Integrable (f t₀) (μ.map (X 0))) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : Integrable F (μ.map (X 0)))
    (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) (hT : TotallyBounded (univ : Set T)) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ g ∈ range f, ENNReal.ofReal |empDev (μ.map (X 0)) X n g ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) :=
  exists_measurable_majorant_tendsto_of_l1Bracketing μ X hX hind hid
    (by rintro _ ⟨t, rfl⟩; exact hfm t)
    fun _ hη => l1BracketingNumber_ne_top_of_lipschitz hfm hft₀ hFm hF0 hF1 hlip hT hη

/-- The pointwise form of `exists_measurable_majorant_tendsto_of_lipschitz`: outside a null set,
`‖ℙₙ − P‖_{f_t : t ∈ T} → 0`. This is weaker than outer almost sure convergence. -/
theorem ae_tendsto_sup_empDev_of_lipschitz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t))
    {t₀ : T} (hft₀ : Integrable (f t₀) (μ.map (X 0))) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : Integrable F (μ.map (X 0)))
    (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) (hT : TotallyBounded (univ : Set T)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ⨆ g ∈ range f,
      ENNReal.ofReal |empDev (μ.map (X 0)) X n g ω|) atTop (𝓝 0) :=
  ae_tendsto_sup_empDev_of_l1Bracketing μ X hX hind hid (by rintro _ ⟨t, rfl⟩; exact hfm t)
    fun _ hη => l1BracketingNumber_ne_top_of_lipschitz hfm hft₀ hFm hF0 hF1 hlip hT hη

/-- **Finite bracketing integral for classes Lipschitz in a parameter with polynomial covering
numbers** (Theorem 2.7.17): if `(T, d)` has `ε`-nets of size at most `(K/ε)^V` for
`0 < ε ≤ 1` and `P F² < ∞`, then `J_[](1, {f_t}, L₂(P)) < ∞`. Taking `K > 0` and `V ∈ ℕ` loses
nothing, since `K` may be enlarged and `V` rounded up for `ε ≤ 1`. -/
theorem l2BracketingIntegral_ne_top_of_lipschitz {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t))
    {t₀ : T} (hft₀ : MemLp (f t₀) 2 P) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF2 : MemLp F 2 P) (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x) {K : ℝ} {V : ℕ}
    (hK : 0 < K)
    (hnet : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ S : Finset T, (S.card : ℝ) ≤ (K / ε) ^ V ∧
      ∀ t, ∃ s ∈ S, dist t s ≤ ε) :
    l2BracketingIntegral P 1 (range f) ≠ ⊤ := by
  have hc : eLpNorm F 2 P ≠ ⊤ := hF2.eLpNorm_ne_top
  set c := (eLpNorm F 2 P).toReal with hcdef
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  set B : ℝ := V * K * (2 * (c + 1)) with hBdef
  have hB : 0 ≤ B := by positivity
  -- the integrand at `η ∈ (0, 1]`
  have hpt : ∀ η ∈ Ioc (0 : ℝ) 1,
      entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal η) (range f)) ≤
        1 + ENNReal.ofReal (Real.sqrt B) * ENNReal.ofReal (η ^ (-(1 / 2 : ℝ))) := by
    rintro η ⟨hη0, hη1⟩
    set ε := η / (2 * (c + 1)) with hεdef
    have hε : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by positivity)]
      nlinarith
    obtain ⟨S, hSc, hS⟩ := hnet ε hε hε1
    have hN := l2BracketingNumber_le_of_lipschitz (P := P) hfm hft₀ hFm hF0 hF2 hlip hε.le hS
      (exists_radius_lt hc hη0)
    refine (entropyIntegrand_mono hN).trans ?_
    simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
    have hlog : Real.log (S.card : ℝ) ≤ V * (K / ε) := by
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      have hKε : 0 < K / ε := by positivity
      calc Real.log (S.card : ℝ) ≤ Real.log ((K / ε) ^ V) :=
            Real.log_le_log (by exact_mod_cast hpos) hSc
        _ = V * Real.log (K / ε) := Real.log_pow _ _
        _ ≤ V * (K / ε) := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos hKε).trans (by linarith)) (by positivity)
    have hVK : (V : ℝ) * (K / ε) = B / η := by
      rw [hεdef, hBdef]; field_simp
    rw [hVK] at hlog
    have hrpow : η ^ (-(1 / 2 : ℝ)) = (Real.sqrt η)⁻¹ := by
      rw [Real.rpow_neg hη0.le, ← Real.sqrt_eq_rpow]
    rw [hrpow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsη : 0 < Real.sqrt η := Real.sqrt_pos.2 hη0
    have hBη : Real.sqrt B * (Real.sqrt η)⁻¹ = Real.sqrt (B / η) := by
      rw [Real.sqrt_div' _ hη0.le, div_eq_mul_inv]
    rw [hBη]
    calc Real.sqrt (1 + Real.log (S.card : ℝ)) ≤ Real.sqrt (1 + B / η) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt 1 + Real.sqrt (B / η) :=
          sqrt_add_le_add_sqrt zero_le_one (by positivity)
      _ = 1 + Real.sqrt (B / η) := by rw [Real.sqrt_one]
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hpt)
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioc_rpow_neg_half zero_le_one]
  simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, Real.sqrt_one, mul_one,
    ENNReal.ofReal_one]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

/-- **Asymptotic equicontinuity for classes Lipschitz in a parameter with polynomial covering
numbers** (Theorems 2.7.17 and 2.5.6): under the hypotheses of
`l2BracketingIntegral_ne_top_of_lipschitz`, the conclusion of
`eventually_measure_empProc_le_of_l2Bracketing` holds for `{f_t : t ∈ T}`; total boundedness
is `exists_finite_net_of_l2BracketingIntegral_ne_top`. -/
theorem eventually_measure_empProc_le_of_lipschitz [IsProbabilityMeasure P] {f : T → 𝒳 → ℝ}
    (hfm : ∀ t, Measurable (f t)) {t₀ : T} (hft₀ : MemLp (f t₀) 2 P) {F : 𝒳 → ℝ}
    (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF2 : MemLp F 2 P) (hlip : ∀ s t x, |f s x - f t x| ≤ dist s t * F x)
    {K : ℝ} {V : ℕ} (hK : 0 < K)
    (hnet : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ S : Finset T, (S.card : ℝ) ≤ (K / ε) ^ V ∧
      ∀ t, ∃ s ∈ S, dist t s ≤ ε)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ∃ g ∈ range f, ∃ h ∈ range f,
        eLpNorm (g - h) 2 P < ENNReal.ofReal δ ∧ x < |empProc P (g - h) y|} ≤ η :=
  eventually_measure_empProc_le_of_l2Bracketing P (by rintro _ ⟨t, rfl⟩; exact hfm t)
    (l2BracketingIntegral_ne_top_of_lipschitz hfm hft₀ hFm hF0 hF2 hlip hK hnet) hx hη

end EmpiricalProcess
