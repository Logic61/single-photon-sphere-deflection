import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff

noncomputable section
namespace Deflection

def potential (f : ℝ → ℝ) (r : ℝ) := f r / r^2
def mass (f : ℝ → ℝ) (r : ℝ) := r * (1 - f r) / 2
def impact (U : ℝ → ℝ) (p : ℝ) := 1 / Real.sqrt (U p)
def kernel (U : ℝ → ℝ) (p r : ℝ) := 2 / (r^2 * Real.sqrt (U p - U r))
def angle (U : ℝ → ℝ) (p : ℝ) := ∫ r in p..10, kernel U p r

/-- All radial exterior conditions for the metric in area-radius coordinates.
The DEC in this gauge is r |m''| ≤ 2 m', with radial pressure equal to -density. -/
structure Exterior (f : ℝ → ℝ) (h ph : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Ioi 0)
  radii : 0 < h ∧ h < ph ∧ ph < 10
  horizon : f h = 0 ∧ 0 < deriv f h
  interior : ∀ r ∈ Ioo 0 h, f r < 0
  exterior : ∀ r ∈ Ioi h, 0 < f r
  asymptotic : Tendsto f atTop (𝓝 1)
  finiteMass : ∃ M : ℝ, Tendsto (mass f) atTop (𝓝 M)
  energy : ∀ r ∈ Ioi h, r * |deriv (deriv (mass f)) r| ≤ 2 * deriv (mass f) r
  circular : deriv (potential f) ph = 0
  nondegenerate : deriv (deriv (potential f)) ph < 0
  increasing : ∀ r ∈ Ioo h ph, 0 < deriv (potential f) r
  decreasing : ∀ r ∈ Ioi ph, deriv (potential f) r < 0

/-- Graph-based strict local maximum in the impact coordinate, over all returning rays. -/
def ImpactPeak (U : ℝ → ℝ) (ph p : ℝ) : Prop :=
  p ∈ Ioo ph 10 ∧ ∃ W ∈ 𝓝 (impact U p), ∀ r ∈ Ioo ph 10,
    impact U r ∈ W → impact U r ≠ impact U p → angle U r < angle U p

/-- The requested unconditional proposition. -/
def ArbitrarilyManyPeaks : Prop :=
  ∀ N : ℕ, ∃ (f : ℝ → ℝ) (h ph : ℝ), Exterior f h ph ∧
    (∀ p ∈ Ioo ph 10, IntervalIntegrable (kernel (potential f) p) volume p 10) ∧
    ∃ p : Fin N → ℝ, Function.Injective (impact (potential f) ∘ p) ∧
      ∀ i, ImpactPeak (potential f) ph (p i)

theorem peak_in_impact {U : ℝ → ℝ} {ph x : ℝ} (hx : x ∈ Ioo ph 10)
    (hb : StrictMonoOn (impact U) (Ioo ph 10))
    (h : ∀ᶠ y in 𝓝[≠] x, angle U y < angle U x) : ImpactPeak U ph x := by
  have H := eventually_nhdsWithin_iff.mp h
  obtain ⟨l, u, hxu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) H)
  let L := (l+x)/2
  let T := (x+u)/2
  have hL : L ∈ Ioo l u := by dsimp [L]; constructor <;> linarith [hxu.1, hxu.2]
  have hT : T ∈ Ioo l u := by dsimp [T]; constructor <;> linarith [hxu.1, hxu.2]
  have hLx : L < x := by dsimp [L]; linarith [hxu.1]
  have hxT : x < T := by dsimp [T]; linarith [hxu.2]
  have hLD := (hsub hL).1
  have hTD := (hsub hT).1
  refine ⟨hx, Ioo (impact U L) (impact U T),
    Ioo_mem_nhds (hb hLD hx hLx) (hb hx hTD hxT), ?_⟩
  intro r hr hb' hne
  have hLr := (hb.lt_iff_lt hLD hr).mp hb'.1
  have hrT := (hb.lt_iff_lt hr hTD).mp hb'.2
  exact (hsub ⟨hL.1.trans hLr, hrT.trans hT.2⟩).2 (by
    intro e
    apply hne
    exact congrArg (impact U) e)

theorem flat_interval_gain {U : ℝ → ℝ} {p d K : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hK : 0 < K) (hend : p + 2*d^2 ≤ 10)
    (hint : IntervalIntegrable (kernel U p) volume p 10)
    (hgap : ∀ r ∈ Icc (p+d^2) (p+2*d^2),
      0 < U p - U r ∧ U p - U r ≤ (K*d^3)^2) :
    2 / (100*K*d) ≤ angle U p := by
  have hs : p ≤ p+d^2 := by nlinarith [sq_nonneg d]
  have hab : p+d^2 ≤ p+2*d^2 := by nlinarith [sq_nonneg d]
  have hsub : IntervalIntegrable (kernel U p) volume (p+d^2) (p+2*d^2) := by
    apply hint.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (hs.trans (hab.trans hend))]
    exact Icc_subset_Icc hs hend
  have hK3 : 0 < K*d^3 := by positivity
  have point : ∀ r ∈ Icc (p+d^2) (p+2*d^2),
      2 / (100*(K*d^3)) ≤ kernel U p r := by
    intro r hr
    obtain ⟨hpos, hle⟩ := hgap r hr
    have hrp : 0 < r := hp.trans_le (hs.trans hr.1)
    have hr10 : r ≤ 10 := hr.2.trans hend
    have hsqrt : Real.sqrt (U p-U r) ≤ K*d^3 := by
      simpa [Real.sqrt_sq hK3.le] using Real.sqrt_le_sqrt hle
    have hr2 : r^2 ≤ 100 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr10) (by linarith : 0 ≤ 10+r)]
    unfold kernel
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_pos hrp) (Real.sqrt_pos.2 hpos))
    exact mul_le_mul hr2 hsqrt (Real.sqrt_nonneg _) (by norm_num)
  have hcut := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const hsub point
  rw [intervalIntegral.integral_const, smul_eq_mul] at hcut
  have hid : (p+2*d^2-(p+d^2))*(2/(100*(K*d^3))) = 2/(100*K*d) := by
    field_simp; ring
  rw [hid] at hcut
  apply hcut.trans
  apply intervalIntegral.integral_mono_interval hs hab hend _ hint
  exact Filter.Eventually.of_forall fun r => by
    change 0 ≤ 2 / (r^2 * Real.sqrt (U p-U r))
    positivity

theorem cubic_gap_bound {C L d t : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : 0 < d)
    (ht : t ∈ Icc (d^2) (2*d^2)) :
    C*t^3 + d^4*L*t ≤ (8*C+2*L)*d^6 := by
  have ht0 := (sq_nonneg d).trans ht.1
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht.2 3) hC
  have hl := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (pow_nonneg hd.le 4) hL)
  nlinarith only [hc, hl]



theorem secant_lower_bound {V : ℝ → ℝ} {p : ℝ} (hp : p < 10)
    (hc : ContinuousOn V (Icc p 10)) (hd : deriv V p < 0)
    (hfall : ∀ r ∈ Ioc p 10, V r < V p) :
    ∃ c > 0, ∀ r ∈ Ioc p 10, c*(r-p) ≤ V p - V r := by
  have hdif := differentiableAt_of_deriv_ne_zero hd.ne
  have hcont : ContinuousOn (dslope V p) (Icc p 10) := by
    intro x hx
    rcases eq_or_ne x p with rfl | hn
    · exact (continuousAt_dslope_same.mpr hdif).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hn).mpr (hc x hx)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨p, left_mem_Icc.mpr hp.le⟩ hcont.neg
  have hpos (x : ℝ) (hx : x ∈ Icc p 10) : 0 < -(dslope V p x) := by
    rcases eq_or_ne x p with rfl | hn
    · simpa using hd
    · have hlt : p < x := lt_of_le_of_ne hx.1 hn.symm
      rw [dslope_of_ne _ hn, slope_def_field]
      exact neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr (hfall x ⟨hlt,hx.2⟩)) (sub_pos.mpr hlt))
  refine ⟨-(dslope V p m), hpos m hm, ?_⟩
  intro r hr
  have h := isMinOn_iff.mp hmin r ⟨hr.1.le,hr.2⟩
  change -(dslope V p m) ≤ -(dslope V p r) at h
  rw [dslope_of_ne _ hr.1.ne', slope_def_field, ← neg_div] at h
  have h' := (le_div_iff₀ (sub_pos.mpr hr.1)).mp h
  linarith

def envelope (p c r : ℝ) := (2/(p^2 * Real.sqrt c)) * (r-p)^(-(1/2) : ℝ)

theorem linear_gap_to {T : ℝ} {U : ℝ → ℝ} {p c : ℝ} (hp : 0 < p) (hp10 : p < T)
    (hc : 0 < c) (hU : ContinuousOn U (Icc p T))
    (hgap : ∀ r ∈ Ioc p T, c*(r-p) ≤ U p - U r) :
    IntervalIntegrable (kernel U p) volume p T ∧
      (∫ r in p..T, kernel U p r) ≤ ∫ r in p..T, envelope p c r := by
  have hpow := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T-p)
    (r := -(1/2 : ℝ)) (by norm_num)).comp_sub_right p
  have Hpow : IntervalIntegrable (fun r : ℝ => (r-p)^(-(1/2) : ℝ)) volume p T := by
    simpa only [zero_add, sub_add_cancel] using hpow
  have henv : IntervalIntegrable (envelope p c) volume p T :=
    Hpow.const_mul (2/(p^2 * Real.sqrt c))
  have hker (r : ℝ) (hr : r ∈ Ioc p T) : kernel U p r ≤ envelope p c r := by
    have ht := sub_pos.mpr hr.1
    have hs := Real.sqrt_le_sqrt (hgap r hr)
    rw [Real.sqrt_mul hc.le] at hs
    have hpp : p^2 ≤ r^2 := pow_le_pow_left₀ hp.le hr.1.le 2
    have hbot : 0 < p^2*(Real.sqrt c * Real.sqrt (r-p)) :=
      mul_pos (sq_pos_of_pos hp) (mul_pos (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 ht))
    unfold kernel envelope
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    calc
      _ ≤ 2/(p^2*(Real.sqrt c*Real.sqrt (r-p))) := by
        apply div_le_div_of_nonneg_left (by norm_num) hbot
        exact mul_le_mul hpp hs (by positivity) (sq_nonneg _)
      _ = _ := by simp [div_eq_mul_inv, mul_inv_rev]; ring
  have hmeas : AEStronglyMeasurable (kernel U p) (volume.restrict (Ι p T)) := by
    rw [uIoc_of_le hp10.le]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    apply continuousOn_const.div
    · exact (continuousOn_id.pow 2).mul ((continuousOn_const.sub (hU.mono Ioc_subset_Icc_self)).sqrt)
    · intro r hr
      have hpos := (mul_pos hc (sub_pos.mpr hr.1)).trans_le (hgap r hr)
      exact mul_ne_zero (pow_ne_zero 2 (hp.trans hr.1).ne') (Real.sqrt_pos.2 hpos).ne'
  have hint : IntervalIntegrable (kernel U p) volume p T := by
    apply henv.mono_fun' hmeas
    rw [uIoc_of_le hp10.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hn : 0 ≤ kernel U p r := by unfold kernel; positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hker r hr
  exact ⟨hint, intervalIntegral.integral_mono_on_of_le_Ioo hp10.le hint henv
    (fun r hr => hker r ⟨hr.1,hr.2.le⟩)⟩

theorem linear_gap_estimate {U : ℝ → ℝ} {p c : ℝ} (hp : 0 < p) (hp10 : p < 10)
    (hc : 0 < c) (hU : ContinuousOn U (Icc p 10))
    (hgap : ∀ r ∈ Ioc p 10, c*(r-p) ≤ U p - U r) :
    IntervalIntegrable (kernel U p) volume p 10 ∧
      angle U p ≤ ∫ r in p..10, envelope p c r := linear_gap_to hp hp10 hc hU hgap

theorem exterior_ray_properties {f : ℝ → ℝ} {h ph : ℝ} (g : Exterior f h ph) :
    StrictMonoOn (impact (potential f)) (Ioo ph 10) ∧
    ∀ p ∈ Ioo ph 10, IntervalIntegrable (kernel (potential f) p) volume p 10 := by
  have hcont : ContinuousOn (potential f) (Ioi ph) := fun r hr =>
    (differentiableAt_of_deriv_ne_zero (g.decreasing r hr).ne).continuousAt.continuousWithinAt
  have hs := strictAntiOn_of_deriv_neg (convex_Ioi ph) hcont
    (fun r hr => g.decreasing r (interior_subset hr))
  have hpos (r : ℝ) (hr : ph < r) : 0 < potential f r := by
    exact div_pos (g.exterior r (g.radii.2.1.trans hr))
      (sq_pos_of_pos ((g.radii.1.trans g.radii.2.1).trans hr))
  constructor
  · intro a ha b hb hab
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (hpos b hb.1))
      (Real.sqrt_lt_sqrt (hpos b hb.1).le (hs ha.1 hb.1 hab))
  · intro p hp
    have hc := hcont.mono (show Icc p 10 ⊆ Ioi ph from fun r hr => hp.1.trans_le hr.1)
    obtain ⟨c,hc',hgap⟩ := secant_lower_bound hp.2 hc (g.decreasing p hp.1)
      (fun r hr => hs hp.1 (hp.1.trans hr.1) hr.1)
    exact (linear_gap_estimate ((g.radii.1.trans g.radii.2.1).trans hp.1)
      hp.2 hc' hc hgap).1



/-- Uniform bounds on the optical potential; all parameters refer to the same family. -/
structure OpticalData (N : ℕ) where
  metric : ℝ → ℝ → ℝ
  horizon : ℝ → ℝ
  sphere : ℝ → ℝ
  left : Fin N → ℝ
  sample : Fin N → ℝ
  right : Fin N → ℝ
  bracket : ∀ i, sample i ∈ Ioo (left i) (right i)
  disjoint : Pairwise fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))
  exterior : ∀ᶠ d in 𝓝[>] (0:ℝ), Exterior (metric d) (horizon d) (sphere d)
  accessible : ∀ i, ∀ᶠ d in 𝓝[>] (0:ℝ), sphere d < left i ∧ right i < 10
  flat : ∀ i, ∃ K > 0, ∀ᶠ d in 𝓝[>] (0:ℝ),
    sample i + 2*d^2 ≤ 10 ∧ ∀ r ∈ Icc (sample i + d^2) (sample i + 2*d^2),
      0 < potential (metric d) (sample i) - potential (metric d) r ∧
      potential (metric d) (sample i) - potential (metric d) r ≤ (K*d^3)^2
  slopes : ∀ i, ∀ y ∈ ({left i, right i} : Set ℝ), ∃ c > 0,
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ r ∈ Ioc y 10, c*(r-y) ≤ potential (metric d) y - potential (metric d) r

theorem OpticalData.sample_high {N : ℕ} (G : OpticalData N) (i : Fin N) (B : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), B < angle (potential (G.metric d)) (G.sample i) := by
  let U := fun d => potential (G.metric d)
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), G.sample i ∈ Ioo (G.sphere d) 10 := by
    filter_upwards [G.accessible i] with d h
    exact ⟨h.1.trans (G.bracket i).1, (G.bracket i).2.trans h.2⟩
  obtain ⟨K,hK,hflat⟩ := G.flat i
  have A : 0 < 2/(100*K) := by positivity
  have lim : Tendsto (fun d : ℝ => (2/(100*K))*d⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop A
  filter_upwards [G.exterior, hp, hflat, self_mem_nhdsWithin, (tendsto_atTop.1 lim (B+1))]
    with d g hsi hf hd hb
  have hsp := ((g.radii.1.trans g.radii.2.1).trans hsi.1)
  have h := flat_interval_gain hsp hd hK hf.1 ((exterior_ray_properties g).2 _ hsi) hf.2
  change B+1 ≤ (2/(100*K))*d⁻¹ at hb
  rw [div_mul_eq_div_div, div_eq_mul_inv (2/(100*K)) d] at h
  linarith

theorem OpticalData.endpoint_low {N : ℕ} (G : OpticalData N) (i : Fin N) (y : ℝ)
    (hy : y ∈ ({G.left i, G.right i} : Set ℝ)) :
    ∃ B : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), angle (potential (G.metric d)) y ≤ B := by
  let U := fun d => potential (G.metric d)
  obtain ⟨c,hc,hslope⟩ := G.slopes i y hy
  refine ⟨∫ r in y..10, envelope y c r, ?_⟩
  filter_upwards [G.exterior, G.accessible i, hslope] with d g ha hgap
  have hyD : y ∈ Ioo (G.sphere d) 10 := by
    rcases hy with h | h
    · subst y; exact ⟨ha.1, ((G.bracket i).1.trans (G.bracket i).2).trans ha.2⟩
    · have e : y = G.right i := h; subst y; exact ⟨(ha.1.trans (G.bracket i).1).trans (G.bracket i).2, ha.2⟩
  have hcont : ContinuousOn (U d) (Icc y 10) := fun r hr =>
    (differentiableAt_of_deriv_ne_zero (g.decreasing r (hyD.1.trans_le hr.1)).ne).continuousAt.continuousWithinAt
  exact (linear_gap_estimate ((g.radii.1.trans g.radii.2.1).trans hyD.1) hyD.2 hc hcont hgap).2

theorem sample_witness {N : ℕ} (G : OpticalData N) {P : ℝ → Prop} (extra : ∀ᶠ d in 𝓝[>] (0:ℝ), P d) :
    ∃ d, P d ∧ Exterior (G.metric d) (G.horizon d) (G.sphere d) ∧
      (∀ i, angle (potential (G.metric d)) (G.left i) < angle (potential (G.metric d)) (G.sample i) ∧
        angle (potential (G.metric d)) (G.right i) < angle (potential (G.metric d)) (G.sample i)) ∧
      ∀ i, G.sphere d < G.left i ∧ G.right i < 10 := by
  let U := fun d => potential (G.metric d)
  have hbr i : ∀ᶠ d in 𝓝[>] (0:ℝ),
      angle (U d) (G.left i) < angle (U d) (G.sample i) ∧
      angle (U d) (G.right i) < angle (U d) (G.sample i) := by
    obtain ⟨L,hL⟩ := G.endpoint_low i (G.left i) (by simp)
    obtain ⟨R,hR⟩ := G.endpoint_low i (G.right i) (by simp)
    filter_upwards [hL,hR,G.sample_high i L,G.sample_high i R] with d h1 h2 h3 h4
    exact ⟨h1.trans_lt h3,h2.trans_lt h4⟩
  exact (extra.and (G.exterior.and ((eventually_all.mpr hbr).and (eventually_all.mpr G.accessible)))).exists

end Deflection
