import Deflection
import Profile

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Deflection.Background

def crit : ℝ := 81/32
def V (v r : ℝ) := 1/r^2 - 1/(3*r^3) - 2*v/(1+r)^3
def F (v r : ℝ) := r^2 * V v r
def H (v r : ℝ) := r-1/2-3*v*(r/(r+1))^4
def M (v r : ℝ) := 1/6 + v*(r/(1+r))^3
def horizonPoly (v r : ℝ) := 48*r^4-115*r^3+96*r^2-16+96*(crit-v)*r^3

theorem potential_eq (v : ℝ) {r : ℝ} (hr : r ≠ 0) : potential (F v) r = V v r := by
  unfold potential F; field_simp

theorem mass_eq (v : ℝ) {r : ℝ} (hr : 0 < r) : mass (F v) r = M v r := by
  unfold mass F V M
  field_simp [hr.ne', (by linarith : 1+r ≠ 0)]; ring

theorem horizon_eq (v : ℝ) {r : ℝ} (hr : 0 < r) :
    F v r = horizonPoly v r /(48*r*(1+r)^3) := by
  unfold F V horizonPoly crit
  field_simp [hr.ne',(by linarith : 1+r ≠ 0)]; ring

theorem dV (v : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (V v) (-2*H v r/r^4) r := by
  have h := (((hasDerivAt_const r 1).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr.ne')).sub
    ((hasDerivAt_const r 1).div (((hasDerivAt_id r).pow 3).const_mul 3) (by simp; positivity))).sub
    ((hasDerivAt_const r (2*v)).div (((hasDerivAt_id r).const_add 1).pow 3) (by simp; positivity))
  convert h using 1
  unfold H; simp only [id_eq, Nat.cast_ofNat]; field_simp [hr.ne',(by linarith : 1+r ≠ 0),(by linarith : r+1 ≠ 0)]; ring

theorem dH (v : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (H v) (1-12*v*r^3/(r+1)^5) r := by
  have hh := ((hasDerivAt_id r).sub_const (1/2)).sub
    (((((hasDerivAt_id r).div ((hasDerivAt_id r).add_const 1) (by simp; linarith)).pow 4)).const_mul (3*v))
  convert hh using 1
  simp only [id_eq, Nat.cast_ofNat]; field_simp [(by linarith : r+1 ≠ 0)]; ring

theorem hfactor {r : ℝ} (hr : 0 < r) :
    H crit r = (r-2)^2 * (32*r^3-3*r^2-12*r-4)/(32*(r+1)^4) := by
  unfold H crit; field_simp [(by linarith : r+1 ≠ 0)]; ring

theorem hpos_outer {v r : ℝ} (hv : v < crit) (hr : 1 ≤ r) : 0 < H v r := by
  have h := hfactor (show 0 < r by linarith)
  have hc : 0 < 32*r^3-3*r^2-12*r-4 := by
    have ht : 0 ≤ r-1 := by linarith
    nlinarith [sq_nonneg (r-1), pow_nonneg ht 3]
  have h0 : 0 ≤ H crit r := h ▸ div_nonneg (mul_nonneg (sq_nonneg _) hc.le) (by positivity)
  have hr' : 0 < (r/(r+1))^4 := by apply pow_pos; apply div_pos <;> linarith
  unfold H at *
  nlinarith [mul_pos (sub_pos.mpr hv) hr']

theorem horizon_increasing {v : ℝ} (hv : v ≤ crit) :
    StrictMonoOn (horizonPoly v) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · unfold horizonPoly; fun_prop
  · intro r hr
    rw [interior_Ici] at hr
    change 0 < r at hr
    have h := ((((((hasDerivAt_id r).pow 4).const_mul 48).sub
      (((hasDerivAt_id r).pow 3).const_mul 115)).add
      (((hasDerivAt_id r).pow 2).const_mul 96)).sub_const 16).add
      (((hasDerivAt_id r).pow 3).const_mul (96*(crit-v)))
    have hd : HasDerivAt (horizonPoly v)
        (3*r*(64*(r-1)^2+13*r) + 288*(crit-v)*r^2) r := by convert h using 1; simp; ring
    rw [hd.deriv]
    have ha : 0 < 64*(r-1)^2+13*r := by positivity
    have hv' := sub_nonneg.mpr hv
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

theorem dh_pos {v r : ℝ} (hv : v ≤ crit) (hr : r ∈ Icc (0:ℝ) 1) :
    0 < 1-12*v*r^3/(r+1)^5 := by
  have hr0 := hr.1
  have hr1 := hr.2
  have hd : 0 < (r+1)^5 := by positivity
  have hw : 32*r^3 ≤ (r+1)^5 := by
    have hid : (r+1)^5-32*r^3 =
      (1-r)*(1+6*r+16*r^2-6*r^3-r^4) := by ring
    have h2 : r^3 ≤ r^2 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)
    have h3 : r^4 ≤ r^3 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 3)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1)
      (by nlinarith [sq_nonneg r] : 0 ≤ 1+6*r+16*r^2-6*r^3-r^4)]
  have hv' : 12*v < 32 := by unfold crit at hv; linarith
  have he : 12*v*r^3 < (r+1)^5 := by
    rcases eq_or_lt_of_le hr0 with he | he
    · subst r; norm_num
    · exact (mul_lt_mul_of_pos_right hv' (pow_pos he 3)).trans_le hw
  exact sub_pos.mpr ((div_lt_one hd).mpr he)


theorem roots {v : ℝ} (hv : v ∈ Ico (5 / 2 : ℝ) crit) :
    ∃ h p : ℝ, h ∈ Ioo 0 (3/4) ∧ p ∈ Ioo (3/4) 1 ∧
      horizonPoly v h = 0 ∧ H v p = 0 ∧
      (∀ r ∈ Ioo 0 p, H v r < 0) ∧ (∀ r ∈ Ioi p, 0 < H v r) := by
  have hinc : StrictMonoOn (H v) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x hx => (dH v hx.1).continuousAt.continuousWithinAt
    · intro x hx
      have hi := interior_subset hx
      rw [(dH v hi.1).deriv]; exact dh_pos hv.2.le hi
  have h0 : horizonPoly v 0 < 0 := by norm_num [horizonPoly]
  have h3 : 0 < horizonPoly v (3/4) := by
    have := hv.2; unfold horizonPoly crit at *; linarith
  have o3 : H v (3/4) < 0 := by
    have := hv.1; unfold H; norm_num; linarith
  have o1 : 0 < H v 1 := hpos_outer hv.2 le_rfl
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 3/4)
    (show ContinuousOn (horizonPoly v) _ by unfold horizonPoly; fun_prop)
    (show (0:ℝ) ∈ Icc _ _ from ⟨h0.le,h3.le⟩)
  obtain ⟨p,hp,pe⟩ := intermediate_value_Icc (by norm_num : (3/4:ℝ) ≤ 1)
    (show ContinuousOn (H v) _ from fun r hr => (dH v (by linarith [hr.1])).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc _ _ from ⟨o3.le,o1.le⟩)
  have hh' : h ∈ Ioo 0 (3/4:ℝ) := by
    refine ⟨lt_of_le_of_ne hh.1 ?_,lt_of_le_of_ne hh.2 ?_⟩ <;> rintro rfl <;> linarith
  have hp' : p ∈ Ioo (3/4:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hp.1 ?_,lt_of_le_of_ne hp.2 ?_⟩ <;> rintro rfl <;> linarith
  have hp0 : 0 < p := by linarith [hp'.1]
  refine ⟨h,p,hh',hp',he,pe,?_,?_⟩
  · intro r hr; rw [← pe]
    exact hinc ⟨hr.1.le,hr.2.le.trans hp.2⟩ ⟨hp0.le,hp.2⟩ hr.2
  · intro r hr
    by_cases hr1 : 1 ≤ r
    · exact hpos_outer hv.2 hr1
    · rw [← pe]; exact hinc ⟨hp0.le,hp.2⟩ ⟨hp0.le.trans hr.le,le_of_not_ge hr1⟩ hr

theorem dM (v : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (M v) (3*v*r^2/(1+r)^4) r := by
  have hd := (((((hasDerivAt_id r).div ((hasDerivAt_id r).const_add 1) (by simp; linarith)).pow 3).const_mul v).const_add (1/6))
  convert hd using 1
  simp only [id_eq, Nat.cast_ofNat]; field_simp [(by linarith : 1+r ≠ 0)]; ring

theorem dM' (v : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => 3*v*x^2/(1+x)^4) (6*v*r*(1-r)/(1+r)^5) r := by
  have hd := (((hasDerivAt_id r).pow 2).const_mul (3*v)).div
    (((hasDerivAt_id r).const_add 1).pow 4) (by simp; positivity)
  convert hd using 1
  simp only [id_eq, Nat.cast_ofNat]; field_simp [(by linarith : 1+r ≠ 0)]; ring

theorem stress {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    r * |deriv (deriv (mass (F v))) r| < 2 * deriv (mass (F v)) r := by
  have hm (x : ℝ) (hx : 0 < x) : deriv (mass (F v)) x = 3*v*x^2/(1+x)^4 := by
    have he : mass (F v) =ᶠ[𝓝 x] M v :=
      (lt_mem_nhds hx).mono (fun t ht => mass_eq v ht)
    exact he.deriv_eq.trans (dM v hx).deriv
  have he : deriv (mass (F v)) =ᶠ[𝓝 r] (fun x => 3*v*x^2/(1+x)^4) :=
    (lt_mem_nhds hr).mono hm
  rw [he.deriv_eq, (dM' v hr).deriv, hm r hr, abs_div, abs_of_pos (by positivity : 0 < (1+r)^5),
    abs_mul, abs_of_pos (by positivity : 0 < 6*v*r)]
  have hlt : |1-r| < 1+r := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hx := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 6*v*r^2)
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  convert mul_lt_mul_of_pos_right hx (by positivity : 0 < (1+r)^4) using 1 <;> ring

theorem V_smooth (v : ℝ) {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ (V v) r := by
  apply ((contDiffAt_const.div ((contDiffAt_id).pow 2) (by simp; positivity)).sub
    (contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 3)) (by simp; positivity))).sub
    (contDiffAt_const.div ((contDiffAt_const.add contDiffAt_id).pow 3) (by simp; positivity))



theorem background_exterior {v : ℝ} (hv : v ∈ Ico (5/2:ℝ) crit) :
    ∃ h ph, Exterior (F v) h ph ∧ h < 3/4 ∧ ph < 1 := by
  obtain ⟨h,p,hh,hp,hzero,pzero,hneg,hpos⟩ := roots hv
  have hp0 : 0 < p := hh.1.trans (hh.2.trans hp.1)
  have hhp := hh.2.trans hp.1
  have posden (r : ℝ) (hr : 0 < r) : 0 < 48*r*(1+r)^3 := by positivity
  have hzerof : F v h = 0 := by rw [horizon_eq v hh.1,hzero,zero_div]
  have hdpot (r : ℝ) (hr : 0 < r) : HasDerivAt (potential (F v)) (-2*H v r/r^4) r :=
    (dV v hr).congr_of_eventuallyEq ((lt_mem_nhds hr).mono fun t ht => potential_eq v ht.ne')
  have HD : deriv (potential (F v)) =ᶠ[𝓝 p] (fun r => -2*H v r/r^4) :=
    (lt_mem_nhds hp0).mono fun r hr => (hdpot r hr).deriv
  have hsmooth : ContDiffOn ℝ ∞ (F v) (Ioi 0) :=
    fun r hr => ((contDiffAt_id.pow 2).mul (V_smooth v hr)).contDiffWithinAt
  have hzv : V v h = 0 := by
    change h^2 * V v h = 0 at hzerof
    exact (mul_eq_zero.mp hzerof).resolve_left (pow_ne_zero 2 hh.1.ne')
  have hdF := (((hasDerivAt_id h).pow 2).mul (dV v hh.1))
  simp only [id_eq] at hdF
  have hratio : Tendsto (fun r : ℝ => r/(1+r)) atTop (𝓝 1) := by
    have hx : Tendsto (fun r:ℝ => 1+r) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have hz := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hx
    have hlim : Tendsto (fun r : ℝ => 1-1/(1+r)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hz
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp [(by linarith : 1+r ≠ 0)]
  have hM : Tendsto (M v) atTop (𝓝 (1/6+v)) := by
    unfold M
    simpa using (tendsto_const_nhds (x := (1/6:ℝ))).add
      ((tendsto_const_nhds (x := v)).mul (hratio.pow 3))
  have hmass : Tendsto (mass (F v)) atTop (𝓝 (1/6+v)) :=
    hM.congr' ((eventually_gt_atTop (0:ℝ)).mono fun r hr => (mass_eq v hr).symm)
  have hlim : Tendsto (F v) atTop (𝓝 1) := by
    have hlim' := (tendsto_const_nhds (x := (1:ℝ))).sub
      (((tendsto_const_nhds (x := (2:ℝ))).mul hmass).div_atTop tendsto_id)
    apply (show Tendsto (fun r => 1-2*mass (F v) r/r) atTop (𝓝 1) by simpa using hlim').congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    unfold mass; field_simp [hr.ne']
  refine ⟨h,p,⟨hsmooth,⟨hh.1,hhp,by linarith [hp.2]⟩,⟨hzerof,?_⟩,?_,?_,hlim,
    ⟨_,hmass⟩,?_,?_,?_,?_,?_⟩,hh.2,hp.2⟩
  · change 0 < deriv (fun r : ℝ => r^2*V v r) h
    rw [hdF.deriv,hzv,mul_zero,zero_add]
    have := hneg h ⟨hh.1,hhp⟩
    exact mul_pos (sq_pos_of_pos hh.1) (div_pos (by linarith) (pow_pos hh.1 4))
  · intro r hr
    rw [horizon_eq v hr.1]
    apply div_neg_of_neg_of_pos _ (posden _ hr.1)
    rw [← hzero]
    exact horizon_increasing hv.2.le hr.1.le hh.1.le hr.2
  · intro r hr
    have hr0 := hh.1.trans hr
    rw [horizon_eq v hr0]
    apply div_pos _ (posden _ hr0)
    rw [← hzero]
    exact horizon_increasing hv.2.le hh.1.le hr0.le hr
  · intro r hr
    exact (stress (by linarith [hv.1] : 0<v) (hh.1.trans hr)).le
  · rw [(hdpot p hp0).deriv,pzero]; ring
  · have hdiff := ((dH v hp0.le).const_mul (-2)).div ((hasDerivAt_id p).pow 4)
        (pow_ne_zero 4 hp0.ne')
    simp only [id_eq] at hdiff
    rw [HD.deriv_eq, hdiff.deriv, pzero]
    simp only [id_eq, mul_zero, zero_mul, sub_zero]
    have hd := dh_pos hv.2.le ⟨hp0.le,hp.2.le⟩
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (pow_pos hp0 4)) (by positivity)
  · intro r hr
    have hr0 := hh.1.trans hr.1
    rw [(hdpot r hr0).deriv]
    have := hneg r ⟨hr0,hr.2⟩
    exact div_pos (by linarith) (by positivity)
  · intro r hr
    rw [(hdpot r (hp0.trans hr)).deriv]
    have := hpos r hr
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos (hp0.trans hr) 4)


end Deflection.Background
