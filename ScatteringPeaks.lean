import ScatteringPerturb

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
noncomputable section
namespace Deflection.Scattering
open Observer Annulus

def tailKernel (U : ℝ → ℝ) (t p r : ℝ) := 2 / (r^2 * Real.sqrt (U p - pert U t r))

theorem bump_nonneg (r : ℝ) : 0 ≤ bump r := Profile.cutoff.nonneg

private theorem gap {f : ℝ → ℝ} {h ph p r t : ℝ} (g : Exterior f h ph)
    (hp : p ∈ Ioo ph 10) (hr : 10 ≤ r) (ht : t ≤ 0) :
    0 < potential f p - pert (potential f) t r := by
  have hpr := hp.2.trans_le hr
  have ha := optical_anti g hp.1 (hp.1.trans hpr) hpr
  unfold pert
  linarith [mul_nonpos_of_nonpos_of_nonneg ht (bump_nonneg r)]

private theorem tail_cont {f : ℝ → ℝ} {h ph p t : ℝ} (g : Exterior f h ph)
    (hp : p ∈ Ioo ph 10) (ht : t ≤ 0) :
    ContinuousOn (tailKernel (potential f) t p) (Icc 10 15) := by
  intro r hr
  have hr0 : 0 < r := by linarith [hr.1]
  have c := (optical_smooth g).continuousOn.continuousAt (lt_mem_nhds hr0)
  exact (continuousAt_const.div ((continuousAt_id.pow 2).mul
    (continuousAt_const.sub (c.add (continuousAt_const.mul bump_smooth.continuous.continuousAt))).sqrt)
    (mul_ne_zero (pow_ne_zero 2 hr0.ne') (Real.sqrt_pos.mpr (gap g hp hr.1 ht)).ne')).continuousWithinAt

private theorem form {f : ℝ → ℝ} {h ph p t : ℝ}
    (G : Exterior (lapse (pert (potential f) t)) h ph) (hp : p ∈ Ioo ph 10) :
    angleInf (pert (potential f) t) p = angle (potential f) p +
      (∫ r in (10:ℝ)..15, tailKernel (potential f) t p r) +
      (∫ r in Ioi (15:ℝ), kernel (potential f) p r) - Real.pi := by
  let U := potential f
  have ep : pert U t p = U p := by simp [pert,bump_zero (Or.inl (by linarith [hp.2] : p ≤ 12))]
  have h15 : p < 15 := by linarith [hp.2]
  have S := split_angle G hp.1 h15
  rw [potential_pert] at S
  rw [S]; unfold angleTo angle
  have i1 := near_int G hp.1 hp.2
  have i2 := near_int G hp.1 h15
  rw [potential_pert] at i1 i2
  have i3 : IntervalIntegrable (kernel (pert U t) p) volume 10 15 :=
    i2.mono_set (by rw [uIcc_of_le (by norm_num : (10:ℝ)≤15),uIcc_of_le h15.le]; exact Icc_subset_Icc_left hp.2.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i3]
  have a : (∫ r in p..10, kernel (pert U t) p r) = ∫ r in p..10, kernel U p r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp.2.le]
    intro r hr; simp [kernel,ep,pert,bump_zero (Or.inl (by linarith [hr.2] : r ≤ 12)),bump_zero (Or.inl (by linarith [hp.2] : p ≤ 12))]
  have b : kernel (pert U t) p = tailKernel U t p := by funext r; simp only [kernel,tailKernel,ep]
  have c : (∫ r in Ioi (15:ℝ), kernel (pert U t) p r) = ∫ r in Ioi (15:ℝ), kernel U p r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    rw [b]; unfold tailKernel kernel
    rw [show pert U t r = U r by simp [pert,bump_zero (Or.inr (by change 15 < r at hr; linarith : 14 ≤ r))] ]
  change (∫ r in p..10, kernel (pert U t) p r) + _ + _ - _ = _
  rw [a,c,b]

private theorem sandwiches {f : ℝ → ℝ} {h ph p t : ℝ} (g : Exterior f h ph)
    (G : Exterior (lapse (pert (potential f) t)) h ph) (hp : p ∈ Ioo ph 10) (ht : t ≤ 0) :
    angle (potential f) p - Real.pi ≤ angleInf (pert (potential f) t) p ∧
    angleInf (pert (potential f) t) p ≤ angleInf (potential f) p := by
  have S := split_angle G hp.1 hp.2
  rw [potential_pert] at S
  let U := potential f
  have ep : pert U t p = U p := by simp [pert,bump_zero (Or.inl (by linarith [hp.2] : p ≤ 12))]
  have near : angleTo (pert U t) 10 p = angle U p := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp.2.le]; intro r hr
    unfold kernel; rw [ep,show pert U t r = U r by simp [pert,bump_zero (Or.inl (by linarith [hr.2] : r ≤ 12))] ]
  rw [near] at S
  rw [S,split_angle g hp.1 hp.2]
  have pos : 0 ≤ ∫ r in Ioi (10:ℝ), kernel (pert U t) p r := by apply integral_nonneg; intro; unfold kernel; positivity
  have i1 := tail_int G hp.1 hp.2
  rw [potential_pert] at i1
  have bound : (∫ r in Ioi (10:ℝ), kernel (pert U t) p r) ≤ ∫ r in Ioi (10:ℝ), kernel U p r := by
    apply integral_mono_ae i1 (tail_int g hp.1 hp.2)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (10:ℝ)))] with r hr
    have hr0 : 0 < r := lt_trans (by norm_num : (0:ℝ)<10) hr
    have pr := hp.2.trans hr
    have d := sub_pos.mpr (optical_anti g hp.1 (hp.1.trans pr) pr)
    unfold kernel; rw [ep]
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_pos hr0) (Real.sqrt_pos.mpr d))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.sqrt_le_sqrt
    unfold pert; linarith [mul_nonpos_of_nonpos_of_nonneg ht (bump_nonneg r)]
  change angle U p - _ ≤ _ ∧ _ ≤ angle U p + _ - _
  constructor <;> linarith

private theorem kernel_gain {f : ℝ → ℝ} {h ph x y t u r : ℝ} (g : Exterior f h ph)
    (hx : x ∈ Ioo ph 10) (hy : y ∈ Ioo ph 10) (hxy : x < y) (hr : 10 ≤ r)
    (htu : t < u) (hu : u ≤ 0) (hw : 0 < bump r) :
    tailKernel (potential f) u x r - tailKernel (potential f) t x r <
    tailKernel (potential f) u y r - tailKernel (potential f) t y r := by
  let U := potential f
  let a := U x-pert U u r
  let b := U y-pert U u r
  let e := (u-t)*bump r
  have h := inv_sqrt_gain (a := a) (b := b) (e := e) (gap g hy hr hu)
    (sub_lt_sub_right (optical_anti g hx.1 hy.1 hxy) _) (mul_pos (sub_pos.mpr htu) hw)
  have eq (p : ℝ) : U p-pert U t r = U p-pert U u r+e := by unfold pert e; ring
  have hr0 : 0 < r := by linarith
  have H := mul_lt_mul_of_pos_left h (div_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos hr0))
  unfold tailKernel
  rw [eq x,eq y]
  dsimp [a,b] at H
  convert H using 1 <;> ring

theorem parameter_differences {f : ℝ → ℝ} {h ph x y t u : ℝ} (g : Exterior f h ph)
    (Gt : Exterior (lapse (pert (potential f) t)) h ph)
    (Gu : Exterior (lapse (pert (potential f) u)) h ph)
    (hx : x ∈ Ioo ph 10) (hy : y ∈ Ioo ph 10) (hxy : x < y) (htu : t < u) (hu : u ≤ 0) :
    angleInf (pert (potential f) u) x - angleInf (pert (potential f) t) x <
    angleInf (pert (potential f) u) y - angleInf (pert (potential f) t) y := by
  let K := tailKernel (potential f)
  have c (v p : ℝ) (hv : v ≤ 0) (hp : p ∈ Ioo ph 10) := tail_cont g hp hv
  have ht := htu.le.trans hu
  have diff (p : ℝ) (hp : p ∈ Ioo ph 10) :
      angleInf (pert (potential f) u) p-angleInf (pert (potential f) t) p =
        ∫ r in (10:ℝ)..15, K u p r-K t p r := by
    rw [form Gu hp,form Gt hp,intervalIntegral.integral_sub]
    · ring
    all_goals apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by norm_num : (10:ℝ)≤15)]
    · exact c _ _ hu hp
    · exact c _ _ ht hp
  rw [diff x hx,diff y hy]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    ((c _ _ hu hx).sub (c _ _ ht hx)) ((c _ _ hu hy).sub (c _ _ ht hy))
  · intro r hr
    rcases (bump_nonneg r).eq_or_lt with hz | hw
    · simp [K,tailKernel,pert,← hz]
    · exact (kernel_gain g hx hy hxy hr.1.le htu hu hw).le
  · refine ⟨13,by constructor <;> norm_num,kernel_gain g hx hy hxy (by norm_num) htu hu ?_⟩
    norm_num [bump,Profile.cutoff_core]

/-- Strict peak over the complete branch of returning rays, parametrized by impact. -/
def ImpactPeakInf (U : ℝ → ℝ) (ph p : ℝ) : Prop :=
  ph < p ∧ ∃ W ∈ 𝓝 (impact U p), ∀ r ∈ Ioi ph, impact U r ∈ W →
    impact U r ≠ impact U p → angleInf U r < angleInf U p

def ArbitrarilyManyScatteringPeaks : Prop :=
  ∀ N : ℕ, ∃ (f : ℝ → ℝ) (h ph : ℝ), Exterior f h ph ∧
    (∀ p ∈ Ioi ph, IntegrableOn (kernel (potential f) p) (Ioi p)) ∧
    ∃ p : Fin N → ℝ, Function.Injective (impact (potential f) ∘ p) ∧
      ∀ i, ImpactPeakInf (potential f) ph (p i)

theorem arbitrarily_many_scattering_peaks : ArbitrarilyManyScatteringPeaks := by
  classical
  intro N
  obtain ⟨D,outerMargin⟩ := Samples.construct_data_with_outer_margin N
  obtain ⟨d,g,dec,acc,br⟩ := (D.exterior.and (outerMargin.and
    ((eventually_all.mpr D.accessible).and (eventually_all.mpr (brackets_inf D))))).exists
  let f := D.metric d
  let U := potential f
  let ph := D.sphere d
  let F := fun t => lapse (pert U t)
  let A := fun t => angleInf (pert U t)
  let I := fun i => Icc (D.left i) (D.right i)
  obtain ⟨l,u,hlu,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp (pert_exterior g dec)
  let J := Ioo l 0
  have ok (t : ℝ) (ht : t ∈ J) : Exterior (F t) (D.horizon d) ph :=
    H ⟨ht.1,ht.2.trans hlu.2⟩
  have domain (i : Fin N) {x : ℝ} (hx : x ∈ I i) : x ∈ Ioo ph 10 :=
    ⟨(acc i).1.trans_le hx.1,hx.2.trans_lt (acc i).2⟩
  have cb (i : Fin N) : (bad A J (I i)).Countable := by
    apply countable_bad
    intro t ht u hu htu x hx y hy hxy
    exact parameter_differences g (ok t ht) (ok u hu) (domain i hx) (domain i hy) hxy htu hu.2.le
  have hn : ¬ J ⊆ ⋃ i, bad A J (I i) := by
    intro sub
    exact (not_le_of_gt ((Measure.measure_Ioo_pos volume).mpr hlu.1))
      ((measure_mono (μ := volume) sub).trans (le_of_eq ((Set.countable_iUnion cb).measure_zero volume)))
  obtain ⟨t,ht,unique⟩ := Set.not_subset.mp hn
  have G := ok t ht
  have eq : potential (F t) = pert U t := potential_pert f t
  have pick (i : Fin N) : ∃ x ∈ Ioo (D.left i) (D.right i),
      ∀ y ∈ I i, y ≠ x → A t y < A t x := by
    have ci : ContinuousOn (A t) (I i) := by
      intro r hr
      change ContinuousWithinAt (angleInf (pert U t)) _ _
      rw [← eq]; exact (continuous_inf G (domain i hr).1).continuousWithinAt
    have sam := D.bracket i
    have hsam := Ioo_subset_Icc_self sam
    obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hsam⟩ ci
    have high := (sandwiches g G (domain i hsam) ht.2.le).1
    have lr := sam.1.trans sam.2
    have lowL := (sandwiches g G (domain i (left_mem_Icc.mpr lr.le)) ht.2.le).2
    have lowR := (sandwiches g G (domain i (right_mem_Icc.mpr lr.le)) ht.2.le).2
    have maxS := isMaxOn_iff.mp hm _ hsam
    have ltx : A t (D.left i) < A t x := ((lowL.trans_lt (br i).1).trans_le high).trans_le maxS
    have rtx : A t (D.right i) < A t x := ((lowR.trans_lt (br i).2).trans_le high).trans_le maxS
    refine ⟨x,⟨lt_of_le_of_ne hx.1 (fun e => (ne_of_lt ltx) (congrArg (A t) e)),
      lt_of_le_of_ne hx.2 (fun e => (ne_of_lt rtx) (congrArg (A t) e.symm))⟩,?_⟩
    intro y hy hne
    apply lt_of_le_of_ne (isMaxOn_iff.mp hm _ hy)
    intro he
    have hym : IsMaxOn (A t) (I i) y := isMaxOn_iff.mpr fun q hq => (isMaxOn_iff.mp hm q hq).trans_eq he.symm
    apply unique (mem_iUnion.mpr ⟨i,ht,?_⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨y,hy,x,hx,h,hym,hm⟩
    · exact ⟨x,hx,y,hy,h,hm,hym⟩
  choose p hp peaks using pick
  let V := potential (F t)
  have pos (r : ℝ) (hr : ph < r) : 0 < V r := div_pos (G.exterior r (G.radii.2.1.trans hr))
    (sq_pos_of_pos ((G.radii.1.trans G.radii.2.1).trans hr))
  have mono : StrictMonoOn (impact V) (Ioi ph) := by
    intro x hx y hy hxy
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (pos y hy))
      (Real.sqrt_lt_sqrt (pos y hy).le (optical_anti G hx hy hxy))
  have pd (i : Fin N) := (domain i (Ioo_subset_Icc_self (hp i))).1
  refine ⟨F t,D.horizon d,ph,G,fun p hr => ray_integrable G hr,p,?_,?_⟩
  · intro i j e
    have ep := mono.injOn (pd i) (pd j) e
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint hne) (hp i) (ep ▸ hp j)
  · intro i
    have L := (acc i).1
    have R := (pd i).trans (hp i).2
    refine ⟨pd i,Ioo (impact V (D.left i)) (impact V (D.right i)),
      Ioo_mem_nhds (mono L (pd i) (hp i).1) (mono (pd i) R (hp i).2),?_⟩
    intro r hr hb hne
    have inside : r ∈ I i := ⟨((mono.lt_iff_lt L hr).mp hb.1).le,((mono.lt_iff_lt hr R).mp hb.2).le⟩
    change angleInf (potential (F t)) r < angleInf (potential (F t)) (p i)
    rw [eq]; exact peaks i _ inside (fun e => hne (congrArg (impact V) e))

#print axioms arbitrarily_many_scattering_peaks

end Deflection.Scattering
