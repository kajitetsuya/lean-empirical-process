/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpirical
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableLocal
import EmpiricalProcess.Statistics.SourceUniformEntropy
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Bootstrap.Bracketing
import EmpiricalProcess.VC.Hulls
import EmpiricalProcess.Literature.FangSantosDonskerBootstrap

/-!
# Literal source inputs for shrinking random empirical classes

Lemma 3.13.12 of van der Vaart and Wellner (2023), p. 574, assumes that the
ORIGINAL union of classes is Donsker and their population second moments vanish.
Zero membership and a global bound on their means are not source hypotheses.

Restricting to the unit L2 ball derives bounded means and L2 properness, so the
existing Donsker characterization and finite-class union adjoin zero. The original
shrinking classes equal their restrictions eventually. Second moments below are
extended NONNEGATIVE integrals; finite early suprema are not required.
-/

namespace EmpiricalProcess.RandomEmpiricalSourceInputs

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

private theorem eLpNorm_lt_of_squareMoment_lt {P : Measure X} {f : X → ℝ}
    (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (h : (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P) < ENNReal.ofReal (ε ^ 2)) :
    eLpNorm f 2 P < ENNReal.ofReal ε := by
  have hs : eLpNorm f 2 P ^ 2 < (ENNReal.ofReal ε) ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable,
      ← ENNReal.ofReal_pow hε.le]
    exact h
  by_contra hne
  have hle : ENNReal.ofReal ε ≤ eLpNorm f 2 P := not_lt.1 hne
  have hp : (ENNReal.ofReal ε) ^ 2 ≤ eLpNorm f 2 P ^ 2 := by gcongr
  exact (not_lt_of_ge hp) hs

/-- A Donsker class gives an L2-Donsker unit restriction with zero adjoined.
L2 membership and bounded means are DERIVED on this restriction, not imposed on
the original class. No countability, envelope or zero-member hypothesis is used. -/
theorem isDonskerL2_insert_zero_unitL2 (P : Measure X) [IsProbabilityMeasure P]
    {F : Set (X → ℝ)} (hD : IsDonsker P F) (hm : ∀ f ∈ F, Measurable f) :
    IsDonskerL2 P (insert 0 {f | f ∈ F ∧ eLpNorm f 2 P ≤ 1}) := by
  let G : Set (X → ℝ) := {f | f ∈ F ∧ eLpNorm f 2 P ≤ 1}
  have hGm : ∀ f ∈ G, Measurable f := fun f hf => hm f hf.1
  have hG2 : ∀ f ∈ G, MemLp f 2 P := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hf.2.trans_lt ENNReal.one_lt_top)
  have hM : ∀ f ∈ G, |∫ z, f z ∂P| ≤ 1 := by
    intro f hf
    have hb := (ofReal_abs_integral_le_eLpNorm_two P (hGm f hf).aestronglyMeasurable).trans hf.2
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hb
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_one] using hreal
  have hDG : IsDonsker P G := hD.mono fun f hf => hf.1
  have hDL2 : IsDonskerL2 P G := hDG.isDonskerL2 hGm hG2 hM
  have h0 : IsDonskerL2 P ({0} : Set (X → ℝ)) :=
    isDonskerL2_of_finite (finite_singleton _) (by
      intro f hf
      rw [mem_singleton_iff.1 hf]
      exact memLp_const (0 : ℝ))
  simpa only [union_singleton] using hDL2.union h0

/-- Literal Lemma 3.13.12 (van der Vaart and Wellner (2023), p. 574), on the
canonical sample. The Donsker premise is on the ORIGINAL union. The primitive
second-moment supremum is extended, so infinite finite-prefix values are allowed. -/
theorem tendsto_measure_sup_empProc_of_isDonsker_union (P : Measure X)
    [IsProbabilityMeasure P] {F : ℕ → Set (X → ℝ)}
    (hm : ∀ n, ∀ f ∈ F n, Measurable f) (hD : IsDonsker P (⋃ n, F n))
    (hSq : Tendsto (fun n => ⨆ f ∈ F n, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P)
      atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => canonLaw P {ω | ∃ f ∈ F n,
      x < |empProc P f (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ F n,
      eLpNorm f 2 P < ENNReal.ofReal ε := by
    intro ε hε
    have hp : 0 < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.2 (sq_pos_of_pos hε)
    filter_upwards [hSq.eventually (gt_mem_nhds hp)] with n hn f hf
    have hv : (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P) ≤
        ⨆ g ∈ F n, ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂P := le_iSup₂_of_le f hf le_rfl
    exact eLpNorm_lt_of_squareMoment_lt (hm n f hf) hε (hv.trans_lt hn)
  let G : Set (X → ℝ) := {f | f ∈ ⋃ n, F n ∧ eLpNorm f 2 P ≤ 1}
  let D : ℕ → Set (X → ℝ) := fun n => F n ∩ G
  have hmU : ∀ f ∈ ⋃ n, F n, Measurable f := by
    intro f hf
    obtain ⟨n, hn⟩ := mem_iUnion.1 hf
    exact hm n f hn
  have hG : IsDonskerL2 P (insert 0 G) := isDonskerL2_insert_zero_unitL2 P hD hmU
  have hmain := RandomEmpirical.tendsto_measure_sup_empProc_of_subset
    (RandomEmpirical.asympL2Equicont_of_isDonskerL2 hG) (mem_insert _ _)
    (D := D) (fun n f hf => Or.inr hf.2)
    (fun ε hε => (hsmall ε hε).mono fun n hn f hf => hn f hf.1) hx
  refine hmain.congr' ?_
  filter_upwards [hsmall 1 zero_lt_one] with n hn
  congr 1
  ext ω
  constructor
  · rintro ⟨f, ⟨hf, _⟩, hfx⟩
    exact ⟨f, hf, hfx⟩
  · rintro ⟨f, hf, hfx⟩
    have hfg : f ∈ G := ⟨mem_iUnion.2 ⟨n, hf⟩,
      by simpa only [ENNReal.ofReal_one] using (hn f hf).le⟩
    exact ⟨f, ⟨hf, hfg⟩, hfx⟩

/-- Literal Lemma 3.13.12 for ANY measurable independent sample of law P on an
arbitrary probability space. The actual finite joint law is derived; only outer
domination and the proved perfect CANONICAL projection are used. -/
theorem tendsto_measure_sup_empProc_of_isDonsker_union_iid
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure X) [IsProbabilityMeasure P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : ℕ → Ω → X}
    (hobs : ∀ i, Measurable (obs i)) (hind : iIndepFun obs μ)
    (hlaw : ∀ i, μ.map (obs i) = P) {F : ℕ → Set (X → ℝ)}
    (hm : ∀ n, ∀ f ∈ F n, Measurable f) (hD : IsDonsker P (⋃ n, F n))
    (hSq : Tendsto (fun n => ⨆ f ∈ F n, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P)
      atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ F n,
      x < |empProc P f (fun i : Fin n => obs i ω)|}) atTop (𝓝 0) := by
  have hcan := tendsto_measure_sup_empProc_of_isDonsker_union P hm hD hSq hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcan
    (fun _ => zero_le) fun n => ?_
  let A : Set (Fin n → X) := {y | ∃ f ∈ F n, x < |empProc P f y|}
  have hY : Measurable fun ω (i : Fin n) => obs i ω :=
    measurable_pi_iff.2 fun i => hobs i
  calc
    μ {ω | ∃ f ∈ F n, x < |empProc P f (fun i : Fin n => obs i ω)|}
        ≤ μ.map (fun ω (i : Fin n) => obs i ω) A := Measure.le_map_apply hY.aemeasurable A
    _ = (Measure.pi fun _ : Fin n => P) A := by rw [map_sample_eq_pi hobs hind hlaw n]
    _ = canonLaw P {ω | ∃ f ∈ F n,
          x < |empProc P f (fun i : Fin n => canonSample i ω)|} :=
      (canonLaw_preimage_seqTake P n A).symm

/-- Testing every positive ANTITONE null path suffices to test every positive null
path. A bad subsequence is filled by a decreasing step path; Q need not be monotone
in its radius. This is the source downward-arrow adapter for pp. 572–574. -/
theorem eventually_of_forall_antitone_null {Q : ℕ → ℝ → Prop}
    (h : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Antitone a → Tendsto a atTop (𝓝 0) →
      ∀ᶠ n in atTop, Q n (a n)) (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n)
    (ha : Tendsto a atTop (𝓝 0)) : ∀ᶠ n in atTop, Q n (a n) := by
  classical
  by_contra hnot
  have hbad : ∃ᶠ n in atTop, ¬ Q n (a n) := Filter.not_eventually.1 hnot
  obtain ⟨n₀, hn₀⟩ := hbad.exists
  have hnext : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ¬ Q n (a n) ∧ a n < a N := by
    intro N
    obtain ⟨n, hnQ, hnA, hnN⟩ := (hbad.and_eventually
      ((ha.eventually (gt_mem_nhds (hpos N))).and (eventually_gt_atTop N))).exists
    exact ⟨n, hnN, hnQ, hnA⟩
  choose next hnextN hnextQ hnextA using hnext
  let φ : ℕ → ℕ := Nat.rec n₀ (fun _ m => next m)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => hnextN (φ k)
  have hφQ : ∀ k, ¬ Q (φ k) (a (φ k)) := by
    intro k
    cases k with
    | zero => exact hn₀
    | succ k => exact hnextQ (φ k)
  have hφA : StrictAnti (fun k => a (φ k)) :=
    strictAnti_nat_of_succ_lt fun k => hnextA (φ k)
  let dec (m : ℕ) : DecidablePred (fun (k : ℕ) => φ k ≤ m) :=
    fun k => Nat.decLe (φ k) m
  let g : ℕ → ℕ := fun (m : ℕ) => @Nat.findGreatest (fun k => φ k ≤ m) (dec m) m
  have hgφ : ∀ k, g (φ k) = k := by
    intro k
    have hk : k ≤ g (φ k) :=
      @Nat.le_findGreatest (m := k) (n := φ k) (P := fun j : ℕ => φ j ≤ φ k)
        (dec (φ k)) (hφ.id_le k) le_rfl
    refine le_antisymm ?_ hk
    have hs : φ (g (φ k)) ≤ φ k :=
      @Nat.findGreatest_spec (m := k) (n := φ k) (P := fun j : ℕ => φ j ≤ φ k)
        (dec (φ k)) (hφ.id_le k) le_rfl
    exact hφ.le_iff_le.1 hs
  have hgm : Monotone g := by
    intro m m' hmm'
    exact @Nat.findGreatest_mono (m := m) (n := m')
      (P := fun j : ℕ => φ j ≤ m) (Q := fun j : ℕ => φ j ≤ m')
      (dec m) (dec m') (fun k hk => hk.trans hmm') hmm'
  have hgtop : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_ge_atTop (φ K)] with m hm
    exact @Nat.le_findGreatest (m := K) (n := m) (P := fun j : ℕ => φ j ≤ m)
      (dec m) ((hφ.id_le K).trans hm) hm
  let z : ℕ → ℝ := fun m => a (φ (g m))
  have hzpos : ∀ m, 0 < z m := fun m => hpos _
  have hzanti : Antitone z := fun m m' hmm' => hφA.antitone (hgm hmm')
  have hzlim : Tendsto z atTop (𝓝 0) := (ha.comp hφ.tendsto_atTop).comp hgtop
  have hzφ : ∀ k, z (φ k) = a (φ k) := fun k => by simp only [z, hgφ]
  obtain ⟨k, hk⟩ := (hφ.tendsto_atTop.eventually (h z hzpos hzanti hzlim)).exists
  rw [hzφ k] at hk
  exact hφQ k hk

/-- The source antitone-path condition gives a fixed positive radius with eventual
control, without any monotonicity of the chosen envelope in that radius. -/
theorem exists_pos_eventually_of_antitone_null {Q : ℕ → ℝ → Prop}
    (h : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Antitone a → Tendsto a atTop (𝓝 0) →
      ∀ᶠ n in atTop, Q n (a n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, Q n δ :=
  RandomEmpirical.exists_pos_eventually_of_forall_tendsto_zero
    (eventually_of_forall_antitone_null h)

/-- The printed decreasing-sequence entropy hypothesis gives the ALL-sequence
interface of the existing shrinking-class cores. This needs no radius monotonicity
of J; in particular no new monotone-envelope hypothesis is imposed. -/
theorem tendsto_of_forall_antitone_null {J : ℕ → ℝ → ℝ≥0∞}
    (hJ : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Antitone a → Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => J n (a n)) atTop (𝓝 0))
    (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => J n (a n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  exact eventually_of_forall_antitone_null (Q := fun n δ => J n δ ≤ ε)
    (fun z hzpos hzanti hzlim => ENNReal.tendsto_nhds_zero.1
      (hJ z hzpos hzanti hzlim) ε hε) a hpos ha

/-- Theorem 3.13.9 with Addendum 3.13.10 (van der Vaart and Wellner (2023),
pp. 572–573), retaining the printed ANTITONE-path input for condition (iii).
That input is written in its uniform epsilon form. The actual original estimator
and sample remain in the conclusion; no monotonicity of F in delta is assumed. -/
theorem tendsto_measure_sup_empProc_of_weakConv_antitone
    {Ω T H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [OpensMeasurableSpace H] (P : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {obs : ℕ → Ω → X} {f : T → H → X → ℝ}
    (hfi : ∀ θ η, Integrable (f θ η) P) {η₀ : H} {ηh : ℕ → Ω → H}
    {L : Measure H} [IsProbabilityMeasure L]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => Real.sqrt n • (ηh n ω - η₀)) atTop L)
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ENNReal.ofReal (1 - ε) ≤ L K)
    {F : ℕ → T → H → ℝ → X → ℝ}
    (hF : ∀ (n : ℕ) θ, ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ h, ‖h - h₀‖ < δ → ∀ z,
      |f θ (η₀ + (Real.sqrt n)⁻¹ • h) z -
        f θ (η₀ + (Real.sqrt n)⁻¹ • h₀) z| ≤ F n θ h₀ δ z)
    (hFi : ∀ n θ, ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ, Integrable (F n θ h₀ δ) P)
    (hi : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => μ {ω | ∃ θ,
      x < |empProc P (f θ (η₀ + (Real.sqrt n)⁻¹ • h₀) - f θ η₀)
        (fun i : Fin n => obs i ω)|}) atTop (𝓝 0))
    (hii : ∀ h₀ ∈ ⋃₀ 𝒦, ∀ δ : ℝ, 0 < δ → ∀ x : ℝ, 0 < x →
      Tendsto (fun n => μ {ω | ∃ θ,
        x < |empProc P (F n θ h₀ δ) (fun i : Fin n => obs i ω)|}) atTop (𝓝 0))
    (hiii : ∀ K ∈ 𝒦, ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℝ,
      (∀ n, 0 < a n) → Antitone a → Tendsto a atTop (𝓝 0) →
        ∀ᶠ (n : ℕ) in atTop, ∀ θ, ∀ h₀ ∈ K, Real.sqrt n * ∫ z, F n θ h₀ (a n) z ∂P ≤ ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ,
      x < |empProc P (f θ (ηh n ω) - f θ η₀) (fun i : Fin n => obs i ω)|})
      atTop (𝓝 0) := by
  apply RandomEmpirical.tendsto_measure_sup_empProc_of_weakConv (P := P) (X := obs)
    hfi hw h𝒦 hL hF hFi hi hii ?_ hx
  intro K hK ε hε
  exact exists_pos_eventually_of_antitone_null
    (Q := fun (n : ℕ) δ => ∀ θ, ∀ h₀ ∈ K, Real.sqrt n * ∫ z, F n θ h₀ δ z ∂P ≤ ε)
    (hiii K hK ε hε)

private theorem radius_null_of_squareMoment_null (P : Measure X)
    {D : ℕ → Set (X → ℝ)} (hm : ∀ n, ∀ f ∈ D n, Measurable f)
    (hM : Tendsto (fun n => ⨆ f ∈ D n, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ f ∈ D n, eLpNorm f 2 P) atTop (𝓝 0) := by
  have hb : ∀ n, (⨆ f ∈ D n, eLpNorm f 2 P) ≤
      (⨆ f ∈ D n, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P) ^ (2 : ℝ)⁻¹ := by
    intro n
    refine iSup₂_le fun f hf => (ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2 : ℝ))).2 ?_
    rw [ENNReal.rpow_two, eLpNorm_two_sq_eq_lintegral (hm n f hf).aestronglyMeasurable]
    exact le_iSup₂_of_le f hf le_rfl
  have hr := hM.ennrpow_const (2 : ℝ)⁻¹
  simp only [show (0 : ℝ≥0∞) ^ (2 : ℝ)⁻¹ = 0 by norm_num] at hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => bot_le) hb

private theorem outerMean_null_of_antitone_uniformEntropy (P : Measure X)
    [IsProbabilityMeasure P] {D : ℕ → Set (X → ℝ)} {E : ℕ → X → ℝ}
    (hD : ∀ n, IsPMeasurableClass P (D n))
    (hSq : ∀ n, IsPMeasurableClass P ((fun f z => f z ^ 2) '' D n))
    (hEm : ∀ n, Measurable (E n)) (hE0 : ∀ n z, 0 ≤ E n z)
    (hDE : ∀ n, ∀ f ∈ D n, ∀ z, |f z| ≤ E n z)
    (hE2 : ∃ C : ℝ, ∀ᶠ n in atTop, eLpNorm (E n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < E n z}.indicator
        (fun z => ENNReal.ofReal (E n z ^ 2)) z ∂P) atTop (𝓝 0))
    (hJ : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Antitone a → Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (D n) (E n) (a n)) atTop (𝓝 0))
    (hM : Tendsto (fun n => ⨆ f ∈ D n, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => empProcSup P (D n) y)) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := hE2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let A : ℕ → Set (X → ℝ) := fun n => if N ≤ n then D n else ∅
  let B : ℕ → X → ℝ := fun n => if N ≤ n then E n else fun _ => 1
  have hEmpty : IsPMeasurableClass P (∅ : Set (X → ℝ)) :=
    isPointwiseMeasurable_empty.isPMeasurableClass P
  have hA : ∀ n, IsPMeasurableClass P (A n) := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [A, ite_eq_left hn] using hD n
    · simpa only [A, ite_eq_right hn] using hEmpty
  have hASq : ∀ n, IsPMeasurableClass P ((fun f z => f z ^ 2) '' A n) := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [A, ite_eq_left hn] using hSq n
    · simpa only [A, ite_eq_right hn, image_empty] using hEmpty
  have hBm : ∀ n, Measurable (B n) := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [B, ite_eq_left hn] using hEm n
    · simpa only [B, ite_eq_right hn] using (measurable_const : Measurable (fun _ : X => (1 : ℝ)))
  have hB0 : ∀ n z, 0 ≤ B n z := by
    intro n z
    by_cases hn : N ≤ n
    · simpa only [B, ite_eq_left hn] using hE0 n z
    · simp only [B, ite_eq_right hn, zero_le_one]
  have hAB : ∀ n, ∀ f ∈ A n, ∀ z, |f z| ≤ B n z := by
    intro n f hf z
    by_cases hn : N ≤ n
    · simp only [A, ite_eq_left hn] at hf
      simpa only [B, ite_eq_left hn] using hDE n f hf z
    · simp only [A, ite_eq_right hn, mem_empty_iff_false] at hf
  have hB2 : ∀ n, eLpNorm (B n) 2 P ≤ ENNReal.ofReal (max C 1) := by
    intro n
    by_cases hn : N ≤ n
    · simp only [B, ite_eq_left hn]
      exact (hN n hn).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · simp only [B, ite_eq_right hn, RandomEmpirical.eLpNorm_one_two_eq_one P]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_right C 1)
  have hBLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < B n z}.indicator
        (fun z => ENNReal.ofReal (B n z ^ 2)) z ∂P) atTop (𝓝 0) := by
    intro ε hε
    refine (hLind ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [B, ite_eq_left hn]
  have hAJ : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (A n) (B n) (a n)) atTop (𝓝 0) := by
    intro a hpos ha
    refine (tendsto_of_forall_antitone_null hJ a hpos ha).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [A, B, ite_eq_left hn]
  have hAr : Tendsto (fun n => ⨆ f ∈ A n, eLpNorm f 2 P) atTop (𝓝 0) := by
    refine (radius_null_of_squareMoment_null P (fun n => (hD n).1) hM).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [A, ite_eq_left hn]
  have key := tendsto_outerLIntegral_empProcSup_of_pMeasurable_uniformEntropy P
    (fun _ => Subset.rfl) hA (fun n => (hA n).1) hASq hBm hB0 hAB hB2 hBLind hAJ hAr
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [A, ite_eq_left hn]

/-- Lemma 3.13.13 (van der Vaart and Wellner (2023), p. 574), uniform-entropy
branch with native source covering entropy along positive ANTITONE null paths.
The envelope L2 bound is only EVENTUAL. Finite prefixes, including infinite early
moments, are repaired internally and the ORIGINAL class outer mean is returned.
Actual class/squared-class P-measurability is explicit, not a closure inference. -/
theorem outerMean_null_of_antitone_coveringEntropy (P : Measure X)
    [IsProbabilityMeasure P] {D : ℕ → Set (X → ℝ)} {E : ℕ → X → ℝ}
    (hD : ∀ n, IsPMeasurableClass P (D n))
    (hSq : ∀ n, IsPMeasurableClass P ((fun f z => f z ^ 2) '' D n))
    (hEm : ∀ n, Measurable (E n)) (hE0 : ∀ n z, 0 ≤ E n z)
    (hDE : ∀ n, ∀ f ∈ D n, ∀ z, |f z| ≤ E n z)
    (hE2 : ∃ C : ℝ, ∀ᶠ n in atTop, eLpNorm (E n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < E n z}.indicator
        (fun z => ENNReal.ofReal (E n z ^ 2)) z ∂P) atTop (𝓝 0))
    (hJ : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Antitone a → Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => finitelyDiscreteCoveringEntropyIntegral (D n) (hD n).1
        (E n) (hEm n) (a n)) atTop (𝓝 0))
    (hM : Tendsto (fun n => ⨆ f ∈ D n, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => empProcSup P (D n) y)) atTop (𝓝 0) := by
  apply outerMean_null_of_antitone_uniformEntropy P hD hSq hEm hE0 hDE hE2 hLind ?_ hM
  intro a hpos hanti ha
  have hhalf : ∀ n, 0 < a n / 2 := fun n => half_pos (hpos n)
  have hhanti : Antitone (fun n => a n / 2) := fun m n hmn =>
    div_le_div_of_nonneg_right (hanti hmn) (by norm_num)
  have hhlim : Tendsto (fun n => a n / 2) atTop (𝓝 0) := by
    simpa only [zero_div] using ha.div_const 2
  have hc := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
    (hJ (fun n => a n / 2) hhalf hhanti hhlim) (Or.inr (by norm_num))
  simp only [mul_zero] at hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le)
    fun n => uniformEntropyIntegral_le_covering (D n) (hD n).1 (hEm n) (a n)

private theorem probability_null_of_outerMean_null (P : Measure X)
    [IsProbabilityMeasure P] {D : ℕ → Set (X → ℝ)}
    (hM : Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => empProcSup P (D n) y)) atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ D n, x < |empProc P f y|}) atTop (𝓝 0) := by
  have hc : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
  have hb : Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => empProcSup P (D n) y) / ENNReal.ofReal x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using ENNReal.Tendsto.mul_const
      (b := (ENNReal.ofReal x)⁻¹) hM (Or.inr (ENNReal.inv_ne_top.2 hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) hb
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono fun y hy => ?_).trans
    (measure_lt_le_outerLIntegral_div _ _ hc ENNReal.ofReal_ne_top)
  obtain ⟨f, hf, hfx⟩ := hy
  exact ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hfx)).2 hfx).trans_le
    (le_iSup₂ (f := fun f (_ : f ∈ D n) => ENNReal.ofReal |empProc P f y|) f hf)

/-- The ORIGINAL strict-exceedance conclusion of the uniform branch of Lemma
3.13.13, on ANY measurable iid sample. No early-moment bound or supplied modulus. -/
theorem tendsto_measure_sup_empProc_of_antitone_coveringEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure X) [IsProbabilityMeasure P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : ℕ → Ω → X}
    (hobs : ∀ i, Measurable (obs i)) (hind : iIndepFun obs μ)
    (hlaw : ∀ i, μ.map (obs i) = P) {D : ℕ → Set (X → ℝ)} {E : ℕ → X → ℝ}
    (hD : ∀ n, IsPMeasurableClass P (D n))
    (hSq : ∀ n, IsPMeasurableClass P ((fun f z => f z ^ 2) '' D n))
    (hEm : ∀ n, Measurable (E n)) (hE0 : ∀ n z, 0 ≤ E n z)
    (hDE : ∀ n, ∀ f ∈ D n, ∀ z, |f z| ≤ E n z)
    (hE2 : ∃ C : ℝ, ∀ᶠ n in atTop, eLpNorm (E n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < E n z}.indicator
        (fun z => ENNReal.ofReal (E n z ^ 2)) z ∂P) atTop (𝓝 0))
    (hJ : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Antitone a → Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => finitelyDiscreteCoveringEntropyIntegral (D n) (hD n).1
        (E n) (hEm n) (a n)) atTop (𝓝 0))
    (hM : Tendsto (fun n => ⨆ f ∈ D n, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P)
      atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ D n,
      x < |empProc P f (fun i : Fin n => obs i ω)|}) atTop (𝓝 0) := by
  have hm := outerMean_null_of_antitone_coveringEntropy P hD hSq hEm hE0 hDE hE2 hLind hJ hM
  have hp := probability_null_of_outerMean_null P hm hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => bot_le) fun n => ?_
  let A : Set (Fin n → X) := {y | ∃ f ∈ D n, x < |empProc P f y|}
  have hY : Measurable fun ω (i : Fin n) => obs i ω := measurable_pi_iff.2 fun i => hobs i
  have h := Measure.le_map_apply (μ := μ) hY.aemeasurable A
  rw [map_sample_eq_pi hobs hind hlaw n] at h
  exact h

/-- The bracketing branch of Lemma 3.13.13 (van der Vaart and Wellner (2023),
p. 574), with its native standardized entropy and printed decreasing-path input.
Only EVENTUAL envelope L2 bounds are needed; the internal finite-prefix repair
does not change the ORIGINAL class event eventually. No P-measurability premise
is introduced in this branch. The actual iid sample is kept. -/
theorem tendsto_measure_sup_empProc_of_antitone_bracketingEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure X) [IsProbabilityMeasure P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {obs : ℕ → Ω → X}
    (hobs : ∀ i, Measurable (obs i)) (hind : iIndepFun obs μ)
    (hlaw : ∀ i, μ.map (obs i) = P) {D : ℕ → Set (X → ℝ)} {E : ℕ → X → ℝ}
    (hEm : ∀ n, Measurable (E n))
    (hD : ∀ n, ∀ f ∈ D n, Measurable f ∧ ∀ z, |f z| ≤ E n z)
    (hE2 : ∃ C : ℝ, ∀ᶠ n in atTop, eLpNorm (E n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < E n z}.indicator
        (fun z => ENNReal.ofReal (E n z ^ 2)) z ∂P) atTop (𝓝 0))
    (hJ : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Antitone a → Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => stdBracketingIntegral (L2Admissible P) (l2BracketSize P)
        (eLpNorm (E n) 2 P).toReal (a n) (D n)) atTop (𝓝 0))
    (hM : Tendsto (fun n => ⨆ f ∈ D n, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P)
      atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ D n,
      x < |empProc P f (fun i : Fin n => obs i ω)|}) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := hE2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let A : ℕ → Set (X → ℝ) := fun n => if N ≤ n then D n else ∅
  let B : ℕ → X → ℝ := fun n => if N ≤ n then E n else fun _ => 1
  have hBm : ∀ n, Measurable (B n) := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [B, ite_eq_left hn] using hEm n
    · simpa only [B, ite_eq_right hn] using (measurable_const : Measurable (fun _ : X => (1 : ℝ)))
  have hAB : ∀ n, ∀ f ∈ A n, Measurable f ∧ ∀ z, |f z| ≤ B n z := by
    intro n f hf
    by_cases hn : N ≤ n
    · simp only [A, ite_eq_left hn] at hf
      simpa only [B, ite_eq_left hn] using hD n f hf
    · simp only [A, ite_eq_right hn, mem_empty_iff_false] at hf
  have hB2 : ∀ n, eLpNorm (B n) 2 P ≤ ENNReal.ofReal (max C 1) := by
    intro n
    by_cases hn : N ≤ n
    · simp only [B, ite_eq_left hn]
      exact (hN n hn).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · simp only [B, ite_eq_right hn, RandomEmpirical.eLpNorm_one_two_eq_one P]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_right C 1)
  have hBLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < B n z}.indicator
        (fun z => ENNReal.ofReal (B n z ^ 2)) z ∂P) atTop (𝓝 0) := by
    intro ε hε
    refine (hLind ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [B, ite_eq_left hn]
  have hAJ : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => stdBracketingIntegral (L2Admissible P) (l2BracketSize P)
        (eLpNorm (B n) 2 P).toReal (a n) (A n)) atTop (𝓝 0) := by
    intro a hpos ha
    refine (tendsto_of_forall_antitone_null
      (J := fun (n : ℕ) (δ : ℝ) => stdBracketingIntegral (L2Admissible P)
        (l2BracketSize P) (eLpNorm (E n) 2 P).toReal δ (D n)) hJ a hpos ha).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [A, B, ite_eq_left hn]
  have hAr : Tendsto (fun n => ⨆ f ∈ A n, eLpNorm f 2 P) atTop (𝓝 0) := by
    refine (radius_null_of_squareMoment_null P (fun n f hf => (hD n f hf).1) hM).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [A, ite_eq_left hn]
  have hid : ∀ i, IdentDistrib (obs i) (obs 0) μ μ := fun i =>
    ⟨(hobs i).aemeasurable, (hobs 0).aemeasurable, (hlaw i).trans (hlaw 0).symm⟩
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ A n,
      eLpNorm f 2 P < ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hAr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn f hf
    exact (le_iSup₂_of_le f hf le_rfl).trans_lt hn
  have key := RandomEmpirical.tendsto_measure_sup_empProc_of_l2Bracketing_envelope
    hobs hind hid hBm hAB (by simpa only [hlaw 0] using hB2)
    (by simpa only [hlaw 0] using hBLind) (by simpa only [hlaw 0] using hAJ)
    (by simpa only [hlaw 0] using hsmall) hx
  have key' : Tendsto (fun n => μ {ω | ∃ f ∈ A n,
      x < |empProc P f (fun i : Fin n => obs i ω)|}) atTop (𝓝 0) := by
    simpa only [hlaw 0] using key
  refine key'.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [A, ite_eq_left hn]

end EmpiricalProcess.RandomEmpiricalSourceInputs
