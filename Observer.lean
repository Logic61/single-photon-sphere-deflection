import Samples
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
noncomputable section
namespace Deflection.Observer

def angleTo (U : ℝ → ℝ) (T p : ℝ) := ∫ r in p..T, kernel U p r

theorem optical_smooth {f : ℝ → ℝ} {h ph : ℝ} (g : Exterior f h ph) :
    ContDiffOn ℝ ∞ (potential f) (Ioi 0) := by
  exact g.smooth.div (contDiffOn_id.pow 2) (fun r hr => pow_ne_zero 2 (ne_of_gt hr))

theorem optical_anti {f : ℝ → ℝ} {h ph : ℝ} (g : Exterior f h ph) :
    StrictAntiOn (potential f) (Ioi ph) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    ((optical_smooth g).continuousOn.mono (fun r hr => (g.radii.1.trans g.radii.2.1).trans hr))
  exact fun _ hr => g.decreasing _ (interior_subset hr)

theorem uniform_gap {f : ℝ → ℝ} {h ph L T : ℝ} (g : Exterior f h ph) (hL : ph < L) (hLT : L ≤ T) :
    ∃ c > 0, ∀ y ∈ Icc L T, ∀ r ∈ Icc y T, c*(r-y) ≤ potential f y - potential f r := by
  let U := potential f
  have hsub : Icc L T ⊆ Ioi 0 := fun x hx => ((g.radii.1.trans g.radii.2.1).trans hL).trans_le hx.1
  have hd := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp (optical_smooth g)).2.continuousOn.mono hsub
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨L,left_mem_Icc.mpr hLT⟩ hd
  refine ⟨-deriv U m,neg_pos.mpr (g.decreasing m (hL.trans_le hm.1)),?_⟩
  intro y hy r hr
  have H := (convex_Icc L T).image_sub_le_mul_sub_of_deriv_le
    ((optical_smooth g).continuousOn.mono hsub)
    (((optical_smooth g).differentiableOn (by simp)).mono (interior_subset.trans hsub))
    (fun x hx => isMaxOn_iff.mp hmax x (interior_subset hx))
    y hy r ⟨hy.1.trans hr.1,hr.2⟩ hr.1
  change U r - U y ≤ deriv U m * (r-y) at H
  change -deriv U m*(r-y) ≤ U y - U r
  linarith

set_option maxHeartbeats 800000 in
theorem continuous_turn {f : ℝ → ℝ} {h ph T p : ℝ} (g : Exterior f h ph) (hp : p ∈ Ioo ph T) :
    ContinuousAt (angleTo (potential f) T) p := by
  let U := potential f
  let L := (ph+p)/2
  let R := (p+T)/2
  have hpl : ph < L := by dsimp [L]; linarith [hp.1]
  have hlp : L < p := by dsimp [L]; linarith [hp.1]
  have hpr : p < R := by dsimp [R]; linarith [hp.2]
  have hrt : R < T := by dsimp [R]; linarith [hp.2]
  have hlt := hlp.trans hp.2
  have hl0 := (g.radii.1.trans g.radii.2.1).trans hpl
  obtain ⟨c,hc,H⟩ := uniform_gap g hpl hlt.le
  let z := fun (y t : ℝ) => (T-y)*t+y
  let K := fun (y t : ℝ) => kernel U y (z y t)
  let B := 2/(L^2 * Real.sqrt (c*(T-R)))
  have hloc : Ioo L R ∈ 𝓝 p := Ioo_mem_nhds hlp hpr
  have bounds (y t : ℝ) (hy : y ∈ Ioo L R) (ht : t ∈ Ioc (0:ℝ) 1) :
      y < z y t ∧ z y t ≤ T := by
    have h := sub_pos.mpr (hy.2.trans hrt)
    unfold z
    constructor
    · linarith [mul_pos h ht.1]
    · linarith [mul_le_mul_of_nonneg_left ht.2 h.le]
  have hdiff (y t : ℝ) (hy : y ∈ Ioo L R) (ht : t ∈ Ioc (0:ℝ) 1) :
      c*(T-R)*t ≤ U y-U (z y t) := by
    have hb := bounds _ _ hy ht
    have hh := H y ⟨hy.1.le,(hy.2.trans hrt).le⟩ (z y t) ⟨hb.1.le,hb.2⟩
    change c*(z y t-y) ≤ U y-U (z y t) at hh
    unfold z at *
    nlinarith [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hy.2.le)) ht.1.le]
  have D := optical_anti g
  have hgap (y t : ℝ) (hy : y ∈ Ioo L R) (ht : t ∈ Ioc (0:ℝ) 1) : 0 < U y-U (z y t) :=
    sub_pos.mpr (D (hpl.trans hy.1) ((hpl.trans hy.1).trans (bounds _ _ hy ht).1) (bounds _ _ hy ht).1)
  have cc (x : ℝ) (hx : 0 < x) : ContinuousAt U x :=
    (optical_smooth g).continuousOn.continuousAt (lt_mem_nhds hx)
  have hcK {y t : ℝ} (hy : y ∈ Ioo L R) (ht : t ∈ Ioc (0:ℝ) 1) :
      ContinuousAt (fun s : ℝ × ℝ => K s.1 s.2) (y,t) := by
    have hz : Continuous (fun s : ℝ × ℝ => z s.1 s.2) :=
      ((continuous_const.sub continuous_fst).mul continuous_snd).add continuous_fst
    have hy0 := hl0.trans hy.1
    have hz0 := hy0.trans (bounds _ _ hy ht).1
    have hUa : ContinuousAt (fun s : ℝ × ℝ => U s.1) (y,t) :=
      ContinuousAt.comp (f := Prod.fst) (g := U) (x := (y,t)) (cc y hy0) continuousAt_fst
    have hUb : ContinuousAt (fun s : ℝ × ℝ => U (z s.1 s.2)) (y,t) :=
      ContinuousAt.comp (f := fun s : ℝ × ℝ => z s.1 s.2) (g := U) (x := (y,t))
        (cc (z y t) hz0) hz.continuousAt
    exact continuousAt_const.div ((hz.continuousAt.pow 2).mul (hUa.sub hUb).sqrt)
      (mul_ne_zero (pow_ne_zero 2 hz0.ne') (Real.sqrt_pos.2 (hgap _ _ hy ht)).ne')
  have hi : ContinuousAt (fun y => ∫ t in (0:ℝ)..1, K y t) p := by
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun t : ℝ => B*t^(-(1/2):ℝ))
    · filter_upwards [hloc] with y hy
      rw [uIoc_of_le zero_le_one]
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
      intro t ht
      exact ((hcK hy ht).comp (f := fun t : ℝ => (y,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · filter_upwards [hloc] with y hy
      apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have Hsqrt := Real.sqrt_le_sqrt (hdiff y t hy ht)
      have hh := mul_pos hc (sub_pos.mpr hrt)
      rw [Real.sqrt_mul hh.le] at Hsqrt
      have hz0 := (hl0.trans hy.1).trans (bounds _ _ hy ht).1
      have hpos : 0 ≤ K y t := div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      rw [Real.norm_eq_abs,abs_of_nonneg hpos,Real.rpow_neg ht.1.le,← Real.sqrt_eq_rpow]
      unfold K kernel B
      calc
        _ ≤ 2/(L^2*(Real.sqrt (c*(T-R))*Real.sqrt t)) := by
          apply div_le_div_of_nonneg_left (by norm_num)
            (mul_pos (sq_pos_of_pos hl0) (mul_pos (Real.sqrt_pos.2 hh) (Real.sqrt_pos.2 ht.1)))
          exact mul_le_mul (pow_le_pow_left₀ hl0.le (hy.1.trans (bounds _ _ hy ht).1).le 2) Hsqrt (by positivity) (sq_nonneg _)
        _ = _ := by simp [div_eq_mul_inv,mul_inv_rev]; ring
    · exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2:ℝ))).const_mul B
    · apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact (hcK ⟨hlp,hpr⟩ ht).comp (f := fun p : ℝ => (p,t)) (continuousAt_id.prodMk continuousAt_const)
  have eqn (y : ℝ) : (T-y)*(∫ t in (0:ℝ)..1, K y t) = angleTo U T y := by
    have eq := intervalIntegral.smul_integral_comp_mul_add (kernel U y) (a := 0) (b := 1) (T-y) y
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at eq
    exact eq
  exact ((continuousAt_const.sub continuousAt_id).mul hi).congr (Eventually.of_forall eqn)

def bad (F : ℝ → ℝ → ℝ) (J I : Set ℝ) := {t ∈ J | ∃ x ∈ I, ∃ y ∈ I,
  x < y ∧ IsMaxOn (F t) I x ∧ IsMaxOn (F t) I y}

theorem countable_bad {F : ℝ → ℝ → ℝ} {J I : Set ℝ}
    (diff : ∀ t ∈ J, ∀ u ∈ J, t < u → ∀ x ∈ I, ∀ y ∈ I, x < y →
      F u x - F t x < F u y - F t y) : (bad F J I).Countable := by
  classical
  let B := bad F J I
  have hs (t : B) := t.property.2
  choose x hx y hy hxy hxm hym using hs
  have ord (t u : B) (ht : t.val < u.val) : y t ≤ x u := by
    by_contra! H
    have D := diff t t.property.1 u u.property.1 ht (x u) (hx u) (y t) (hy t) H
    have A := isMaxOn_iff.mp (hym t) _ (hx u)
    have C := isMaxOn_iff.mp (hxm u) _ (hy t)
    linarith
  have HD : Pairwise (fun t u : B => Disjoint (Ioo (x t) (y t)) (Ioo (x u) (y u))) := by
    intro t u hne; apply Set.disjoint_left.mpr; intro q ht hu
    rcases lt_or_gt_of_ne (show t.val ≠ u.val from fun eq => hne (Subtype.ext eq)) with h | h
    · exact (not_lt_of_ge (ord t u h)) (hu.1.trans ht.2)
    · exact (not_lt_of_ge (ord u t h)) (ht.1.trans hu.2)
  exact HD.countable_of_isOpen_disjoint (fun _ => isOpen_Ioo) (fun t => nonempty_Ioo.mpr (hxy t))


theorem increasing_differences {f : ℝ → ℝ} {h ph x y t u : ℝ} (g : Exterior f h ph)
    (hx : ph < x) (hxy : x < y) (hyt : y < t) (htu : t < u) (hu : u ≤ 10) :
    angleTo (potential f) u x-angleTo (potential f) t x <
    angleTo (potential f) u y-angleTo (potential f) t y := by
  let U := potential f
  have ha := optical_anti g
  have hex := (exterior_ray_properties g).2
  have split (p : ℝ) (hph : ph < p) (hp : p < t) :
      angleTo U u p-angleTo U t p = ∫ r in t..u, kernel U p r := by
    have hp10 := hp.trans_le (htu.le.trans hu)
    have H := hex p ⟨hph,hp10⟩
    have Hpt : IntervalIntegrable (kernel U p) volume p t :=
      H.mono_set (by rw [uIcc_of_le hp.le,uIcc_of_le hp10.le]; exact Icc_subset_Icc_right (htu.le.trans hu))
    have Htu : IntervalIntegrable (kernel U p) volume t u :=
      H.mono_set (by rw [uIcc_of_le htu.le,uIcc_of_le hp10.le]; exact Icc_subset_Icc hp.le hu)
    have he := intervalIntegral.integral_add_adjacent_intervals Hpt Htu
    unfold angleTo; linarith
  rw [split x hx (hxy.trans hyt),split y (hx.trans hxy) hyt]
  have cont (p : ℝ) (hph : ph < p) (hp : p < t) : ContinuousOn (kernel U p) (Icc t u) := by
    intro r hr
    have hpr := hp.trans_le hr.1
    have hr0 := (((g.radii.1.trans g.radii.2.1).trans hph).trans hpr)
    exact (continuousAt_const.div ((continuousAt_id.pow 2).mul
      ((continuousAt_const.sub ((optical_smooth g).continuousOn.continuousAt (lt_mem_nhds hr0))).sqrt))
      (mul_ne_zero (pow_ne_zero 2 hr0.ne') (Real.sqrt_pos.2 (sub_pos.mpr (ha hph (hph.trans hpr) hpr))).ne')).continuousWithinAt
  have point (r : ℝ) (hr : t ≤ r) : kernel U x r < kernel U y r := by
    have hyr := hyt.trans_le hr
    have hy := hx.trans hxy
    have hy0 := (g.radii.1.trans g.radii.2.1).trans hy
    have Hpos := sub_pos.mpr (ha hy (hy.trans hyr) hyr)
    have Hlt : U y-U r < U x-U r := sub_lt_sub_right (ha hx hy hxy) _
    exact div_lt_div_of_pos_left (by norm_num)
      (mul_pos (sq_pos_of_pos (hy0.trans hyr)) (Real.sqrt_pos.2 Hpos))
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt Hpos.le Hlt) (sq_pos_of_pos (hy0.trans hyr)))
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt htu
    (cont x hx (hxy.trans hyt)) (cont y (hx.trans hxy) hyt)
    (fun r hr => (point r hr.1.le).le) ⟨t,left_mem_Icc.mpr htu.le,point t le_rfl⟩

theorem selected_observer (N : ℕ) : ∃ (f : ℝ → ℝ) (h ph T : ℝ),
    Exterior f h ph ∧ ph < T ∧ 0 < T ∧ T < 10 ∧
    ∃ p : Fin N → ℝ, Function.Injective p ∧ ∀ i, p i ∈ Ioo ph T ∧
      ∀ᶠ r in 𝓝[≠] (p i), angleTo (potential f) T r < angleTo (potential f) T (p i) := by
  classical
  obtain ⟨D⟩ := Samples.construct_data N
  obtain ⟨d,_,g,high,acc⟩ := sample_witness D (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  let U := potential (D.metric d)
  let ph := D.sphere d
  have H (r : ℝ) (hr : r ∈ Ioo ph 10) :
      Tendsto (fun t => angleTo U t r) (𝓝[<] 10) (𝓝 (angle U r)) := by
    have hi := (exterior_ray_properties g).2 r hr
    have hc := intervalIntegral.continuousOn_primitive_interval' hi (a := r) left_mem_uIcc
    have hT := hc 10 right_mem_uIcc
    change Tendsto _ (𝓝[<] 10) _
    apply hT.mono_left
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    rw [uIcc_of_le hr.2.le]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hr.2)] with t (ht : t < 10) ht'
    exact ⟨ht'.le,ht.le⟩
  have cond (i : Fin N) : ∀ᶠ t in 𝓝[<] (10:ℝ), D.right i < t ∧
      angleTo U t (D.left i) < angleTo U t (D.sample i) ∧
      angleTo U t (D.right i) < angleTo U t (D.sample i) := by
    obtain ⟨hal,hb⟩ := acc i
    obtain ⟨ha,hs⟩ := D.bracket i
    have hS := H _ ⟨hal.trans ha,hs.trans hb⟩
    have hL := H _ ⟨hal,ha.trans (hs.trans hb)⟩
    have hR := H _ ⟨(hal.trans ha).trans hs,hb⟩
    exact (show ∀ᶠ t in 𝓝[<] (10:ℝ), D.right i < t from nhdsWithin_le_nhds (lt_mem_nhds hb)).and
      ((hL.eventually_lt hS (high i).1).and (hR.eventually_lt hS (high i).2))
  have ep : ∀ᶠ t in 𝓝[<] (10:ℝ), ph < t := nhdsWithin_le_nhds (lt_mem_nhds g.radii.2.2)
  have allc := ep.and (eventually_all.mpr cond)
  obtain ⟨V,hV,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp allc
  obtain ⟨l,u,hlu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let J := Ioo l 10
  have ok (t : ℝ) (ht : t ∈ J) := sub (show t ∈ V ∩ Iio 10 from ⟨hs ⟨ht.1,ht.2.trans hlu.2⟩,ht.2⟩)
  let A := angleTo U
  let I := fun i => Icc (D.left i) (D.right i)
  have cb (i : Fin N) : (bad A J (I i)).Countable := by
    apply countable_bad
    intro t ht u hu htu x hx y hy hxy
    exact increasing_differences g ((acc i).1.trans_le hx.1) hxy (hy.2.trans_lt ((ok t ht).2 i).1) htu hu.2.le
  have small := Set.countable_iUnion cb
  have hn : ¬ J ⊆ ⋃ i, bad A J (I i) := by
    intro hsub
    have zz := small.measure_zero volume
    have le := measure_mono (μ := volume) hsub
    exact (not_le_of_gt ((Measure.measure_Ioo_pos volume).mpr hlu.1)) (le.trans (le_of_eq zz))
  obtain ⟨T,hT,hgood⟩ := Set.not_subset.mp hn
  have hgood' (i : Fin N) : T ∉ bad A J (I i) := fun hi => hgood (mem_iUnion.mpr ⟨i,hi⟩)
  have hpt := (ok T hT).1
  have pick (i : Fin N) : ∃ x ∈ Ioo (D.left i) (D.right i),
      ∀ᶠ r in 𝓝[≠] x, A T r < A T x := by
    have hL := (acc i).1
    obtain ⟨hr,ha,hb⟩ := (ok T hT).2 i
    have hI : ContinuousOn (A T) (I i) := fun r h => (continuous_turn g ⟨hL.trans_le h.1,h.2.trans_lt hr⟩).continuousWithinAt
    have hsam : D.sample i ∈ I i := ⟨(D.bracket i).1.le,(D.bracket i).2.le⟩
    obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hsam⟩ hI
    have hge := isMaxOn_iff.mp hmax _ hsam
    have hx' : x ∈ Ioo (D.left i) (D.right i) := by
      refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
      · intro he; rw [← he] at hge; exact (not_lt_of_ge hge) ha
      · intro he; rw [he] at hge; exact (not_lt_of_ge hge) hb
    refine ⟨x,hx',?_⟩
    have hv : Ioo (D.left i) (D.right i) ∈ 𝓝[≠] x := nhdsWithin_le_nhds (Ioo_mem_nhds hx'.1 hx'.2)
    filter_upwards [hv,self_mem_nhdsWithin] with y hy (hne : y ≠ x)
    have hyI := Ioo_subset_Icc_self hy
    have hle := isMaxOn_iff.mp hmax y hyI
    apply lt_of_le_of_ne hle
    intro heq
    have hym : IsMaxOn (A T) (I i) y := isMaxOn_iff.mpr fun q hq => (isMaxOn_iff.mp hmax q hq).trans_eq heq.symm
    apply hgood' i
    refine ⟨hT,?_⟩
    rcases lt_or_gt_of_ne hne with hn | hn
    · exact ⟨y,hyI,x,hx,hn,hym,hmax⟩
    · exact ⟨x,hx,y,hyI,hn,hmax,hym⟩
  choose p hp hpeak using pick
  refine ⟨D.metric d,D.horizon d,ph,T,g,hpt,(g.radii.1.trans g.radii.2.1).trans hpt,hT.2,p,?_,?_⟩
  · intro i j hij
    by_contra hneij
    exact Set.disjoint_left.mp (D.disjoint hneij) (hp i) (hij ▸ hp j)
  · intro i
    exact ⟨⟨(acc i).1.trans (hp i).1,(hp i).2.trans ((ok T hT).2 i).1⟩,hpeak i⟩


end Deflection.Observer
