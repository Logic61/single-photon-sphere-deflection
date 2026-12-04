import Observer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
noncomputable section
namespace Deflection.Scattering
open Observer

/-- Total azimuth from past to future infinity minus the flat-space value. -/
def angleInf (U : ℝ → ℝ) (p : ℝ) := (∫ r in Ioi p, kernel U p r) - Real.pi

set_option maxHeartbeats 1000000 in
private theorem kernel_cont {f : ℝ → ℝ} {h ph p r : ℝ} (g : Exterior f h ph)
    (hp : ph < p) (hr : p < r) : ContinuousAt (fun z : ℝ × ℝ => kernel (potential f) z.1 z.2) (p,r) := by
  have hp0 := (g.radii.1.trans g.radii.2.1).trans hp
  have hc (x : ℝ) (hx : 0 < x) : ContinuousAt (potential f) x := (optical_smooth g).continuousOn.continuousAt (lt_mem_nhds hx)
  have c1 : ContinuousAt (fun z : ℝ × ℝ => potential f z.1) (p,r) :=
    ContinuousAt.comp (f := Prod.fst) (g := potential f) (x := (p,r)) (hc p hp0) continuousAt_fst
  have c2 : ContinuousAt (fun z : ℝ × ℝ => potential f z.2) (p,r) :=
    ContinuousAt.comp (f := Prod.snd) (g := potential f) (x := (p,r)) (hc r (hp0.trans hr)) continuousAt_snd
  unfold kernel
  apply ContinuousAt.div continuousAt_const
  · exact (continuousAt_snd.pow 2).mul (c1.sub c2).sqrt
  · exact mul_ne_zero (pow_ne_zero 2 (hp0.trans hr).ne')
      (Real.sqrt_pos.2 (sub_pos.mpr (optical_anti g hp (hp.trans hr) hr))).ne'

def majorant (a r : ℝ) := (2 / Real.sqrt a) * r ^ (-2 : ℝ)

theorem majorant_int {T : ℝ} (hT : 0 < T) (a : ℝ) : IntegrableOn (majorant a) (Ioi T) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hT).const_mul _

theorem tail_bound {U : ℝ → ℝ} {p r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hd : a ≤ U p - U r) : ‖kernel U p r‖ ≤ majorant a r := by
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ kernel U p r by unfold kernel; positivity)]
  unfold majorant kernel
  rw [show (-2:ℝ) = -(2:ℕ) by norm_num, Real.rpow_neg hr.le,Real.rpow_natCast]
  calc
    _ ≤ 2 / (r^2 * Real.sqrt a) := div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (sq_pos_of_pos hr) (Real.sqrt_pos.2 ha))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (sq_nonneg _))
    _ = _ := by ring

theorem tail_int {f : ℝ → ℝ} {h ph p T : ℝ} (g : Exterior f h ph) (hp : ph < p) (ht : p < T) :
    IntegrableOn (kernel (potential f) p) (Ioi T) := by
  let U := potential f
  have hT := hp.trans ht
  have ht0 := (g.radii.1.trans g.radii.2.1).trans hT
  apply (majorant_int ht0 (U p-U T)).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro r hr
    exact ((kernel_cont g hp (ht.trans hr)).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with r hr
    exact tail_bound (ht0.trans hr) (sub_pos.mpr (optical_anti g hp hT ht))
      (sub_le_sub_left (optical_anti g hT (hT.trans hr) hr).le _)

theorem near_int {f : ℝ → ℝ} {h ph p T : ℝ} (g : Exterior f h ph) (hp : ph < p) (ht : p < T) :
    IntervalIntegrable (kernel (potential f) p) volume p T := by
  obtain ⟨c,hc,H⟩ := uniform_gap g hp ht.le
  have hp0 := (g.radii.1.trans g.radii.2.1).trans hp
  exact (linear_gap_to hp0 ht hc ((optical_smooth g).continuousOn.mono
    (fun r hr => hp0.trans_le hr.1)) (fun r hr => H p (left_mem_Icc.mpr ht.le) r ⟨hr.1.le,hr.2⟩)).1

theorem ray_integrable {f : ℝ → ℝ} {h ph p : ℝ} (g : Exterior f h ph) (hp : ph < p) :
    IntegrableOn (kernel (potential f) p) (Ioi p) := by
  have ht : p < p+1 := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi ht.le,integrableOn_union]
  exact ⟨(near_int g hp ht).1,tail_int g hp ht⟩

theorem split_angle {f : ℝ → ℝ} {h ph p T : ℝ} (g : Exterior f h ph) (hp : ph < p) (ht : p < T) :
    angleInf (potential f) p = angleTo (potential f) T p +
      (∫ r in Ioi T, kernel (potential f) p r) - Real.pi := by
  unfold angleInf angleTo
  rw [← Ioc_union_Ioi_eq_Ioi ht.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (near_int g hp ht).1 (tail_int g hp ht),intervalIntegral.integral_of_le ht.le]

theorem continuous_inf {f : ℝ → ℝ} {h ph p : ℝ} (g : Exterior f h ph) (hp : ph < p) :
    ContinuousAt (angleInf (potential f)) p := by
  let U := potential f
  let T := p+2
  let q := p+1
  have hpq : p < q := by dsimp [q]; linarith
  have hqt : q < T := by dsimp [q,T]; linarith
  have hT := (hp.trans hpq).trans hqt
  have ht0 := (g.radii.1.trans g.radii.2.1).trans hT
  have ha := optical_anti g
  let a := U q - U T
  have ha0 : 0 < a := sub_pos.mpr (ha (hp.trans hpq) hT hqt)
  have loc := Ioo_mem_nhds hp hpq
  have ct : ContinuousAt (fun y => ∫ r in Ioi T, kernel U y r) p := by
    apply continuousAt_of_dominated (bound := majorant a)
    · filter_upwards [loc] with y hy
      exact (tail_int g hy.1 (hy.2.trans hqt)).aestronglyMeasurable
    · filter_upwards [loc] with y hy
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with r hr
      exact tail_bound (ht0.trans hr) ha0 (sub_le_sub (ha hy.1 (hp.trans hpq) hy.2).le
        (ha hT (hT.trans hr) hr).le)
    · exact majorant_int ht0 a
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with r hr
      exact (kernel_cont g hp ((hpq.trans hqt).trans hr)).comp (f := fun y : ℝ => (y,r))
        (continuousAt_id.prodMk continuousAt_const)
  apply (((continuous_turn g ⟨hp,hpq.trans hqt⟩).add ct).sub continuousAt_const).congr
  filter_upwards [loc] with y hy
  exact (split_angle g hy.1 (hy.2.trans hqt)).symm

theorem brackets_inf {N : ℕ} (G : OpticalData N) (i : Fin N) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),
      angleInf (potential (G.metric d)) (G.left i) < angle (potential (G.metric d)) (G.sample i) - Real.pi ∧
      angleInf (potential (G.metric d)) (G.right i) < angle (potential (G.metric d)) (G.sample i) - Real.pi := by
  let U := fun d => potential (G.metric d)
  have sep (y : ℝ) (hy : y ∈ ({G.left i,G.right i} : Set ℝ)) :
      ∀ᶠ d in 𝓝[>] (0:ℝ), angleInf (U d) y < angle (U d) (G.sample i) - Real.pi := by
    obtain ⟨B,low⟩ := G.endpoint_low i y hy
    obtain ⟨c,hc,sl⟩ := G.slopes i y hy
    let a := c*(10-y)
    let M := ∫ r in Ioi (10:ℝ), majorant a r
    filter_upwards [G.exterior,G.accessible i,sl,low,G.sample_high i (B+M)] with d g acc slope small high
    have hsam : G.sample i ∈ Ioo (G.sphere d) 10 :=
      ⟨acc.1.trans (G.bracket i).1,(G.bracket i).2.trans acc.2⟩
    have hyD : y ∈ Ioo (G.sphere d) 10 := by
      rcases hy with hl | hr
      · subst y; exact ⟨acc.1,(G.bracket i).1.trans hsam.2⟩
      · have e : y = G.right i := hr
        exact e ▸ ⟨hsam.1.trans (G.bracket i).2,acc.2⟩
    have top := hyD.1.trans hyD.2
    have ha : 0 < a := mul_pos hc (sub_pos.mpr hyD.2)
    have bound : (∫ r in Ioi (10:ℝ), kernel (U d) y r) ≤ M := by
      apply integral_mono_ae (tail_int g hyD.1 hyD.2) (majorant_int (by norm_num) a)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (10:ℝ)))] with r hr
      apply (le_abs_self _).trans
      exact tail_bound (lt_trans (by norm_num : (0:ℝ)<10) hr) ha
        ((slope 10 ⟨hyD.2,le_rfl⟩).trans (sub_le_sub_left (optical_anti g top (top.trans hr) hr).le _))
    rw [split_angle g hyD.1 hyD.2]
    change angle (U d) y + _ - _ < angle (U d) (G.sample i) - _
    change angle (U d) y ≤ B at small
    change B+M < angle (U d) (G.sample i) at high
    linarith
  exact (sep _ (by simp)).and (sep _ (by simp))

/-- Equal endpoint radii tending to infinity give the scattering observable. -/
theorem tendsto_scattering {f : ℝ → ℝ} {h ph p : ℝ} (g : Exterior f h ph) (hp : ph < p) :
    Tendsto (fun T => angleTo (potential f) T p - Real.pi) atTop (𝓝 (angleInf (potential f) p)) :=
  (intervalIntegral_tendsto_integral_Ioi p (ray_integrable g hp) tendsto_id).sub_const _

end Deflection.Scattering
