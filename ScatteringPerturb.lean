import Scattering

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
noncomputable section
namespace Deflection.Scattering
open Observer Annulus

def bump (r : ℝ) : ℝ := Profile.cutoff (r-13)
def pert (U : ℝ → ℝ) (t r : ℝ) := U r + t*bump r

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Profile.cutoff.contDiff.comp (contDiff_id.sub contDiff_const)

theorem bump_zero {r : ℝ} (h : r ≤ 12 ∨ 14 ≤ r) : bump r = 0 := by
  apply Profile.cutoff_outside
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem pert_eq {U : ℝ → ℝ} {r : ℝ} (t : ℝ) (hr : r < 12 ∨ 14 < r) :
    pert U t =ᶠ[𝓝 r] U := by
  rcases hr with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    simp [pert,bump_zero (Or.inl hy.le)]
  · filter_upwards [lt_mem_nhds h] with y hy
    simp [pert,bump_zero (Or.inr hy.le)]

theorem lapse_eq {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    lapse (potential f) =ᶠ[𝓝 r] f := by
  filter_upwards [lt_mem_nhds hr] with y (hy : 0<y)
  dsimp [lapse,potential]; field_simp

private theorem outside {r : ℝ} (hr : r ∉ Icc (11:ℝ) 15) : r < 12 ∨ 14 < r := by
  by_cases hl : r < 11
  · exact Or.inl (hl.trans (by norm_num))
  · have hu : ¬ r ≤ 15 := fun hh => hr ⟨le_of_not_gt hl,hh⟩
    exact Or.inr ((by norm_num : (14:ℝ)<15).trans (lt_of_not_ge hu))

theorem pert_exterior {f : ℝ → ℝ} {h ph : ℝ} (g : Exterior f h ph)
    (strict : ∀ r ∈ Icc (11:ℝ) 15, r*|deriv (deriv (mass f)) r| < 2*deriv (mass f) r) :
    ∀ᶠ t in 𝓝 (0:ℝ), Exterior (lapse (pert (potential f) t)) h ph := by
  let U := potential f
  have sm := optical_smooth g
  have dsm := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp sm
  have ddsm := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp dsm.2
  have bs := contDiff_infty_iff_deriv.mp bump_smooth
  have bbs := contDiff_infty_iff_deriv.mp bs.2
  let P := fun (t : ℝ) r => deriv U r+t*deriv bump r
  let Q := fun (t : ℝ) r => deriv (deriv U) r+t*deriv (deriv bump) r
  have ps (t : ℝ) : ContDiffOn ℝ ∞ (pert U t) (Ioi 0) :=
    sm.add (contDiffOn_const.mul bump_smooth.contDiffOn)
  have jets (t r : ℝ) (hr : 0 < r) :
      deriv (pert U t) r = P t r ∧ deriv (deriv (pert U t)) r = Q t r := by
    have first (x : ℝ) (hx : 0 < x) : HasDerivAt (pert U t) (P t x) x :=
      ((sm.contDiffAt (lt_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt.add
        ((bump_smooth.differentiable (by simp) x).hasDerivAt.const_mul t)
    have eq : deriv (pert U t) =ᶠ[𝓝 r] P t :=
      (lt_mem_nhds hr).mono fun x hx => (first x hx).deriv
    exact ⟨(first r hr).deriv,eq.deriv_eq.trans
      (((dsm.2.contDiffAt (lt_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt.add
        ((bs.2.differentiable (by simp) r).hasDerivAt.const_mul t)).deriv⟩
  have good : ∀ᶠ t in 𝓝 (0:ℝ), ∀ r ∈ Icc (11:ℝ) 15,
      0 < pert U t r ∧ P t r < 0 ∧ 0 < margin r (pert U t r) (P t r) (Q t r) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hp : ph < r := by linarith [hr.1,g.radii.2.2]
    have CU : ContinuousAt (fun z : ℝ × ℝ => pert U z.1 z.2) (0,r) :=
      ((sm.continuousOn.continuousAt (lt_mem_nhds hr0)).comp (f := Prod.snd) (x := ((0:ℝ),r)) continuousAt_snd).add
        (continuousAt_fst.mul (bump_smooth.continuous.continuousAt.comp (f := Prod.snd) (x := ((0:ℝ),r)) continuousAt_snd))
    have CP : ContinuousAt (fun z : ℝ × ℝ => P z.1 z.2) (0,r) :=
      ((dsm.2.continuousOn.continuousAt (lt_mem_nhds hr0)).comp (f := Prod.snd) (x := ((0:ℝ),r)) continuousAt_snd).add
        (continuousAt_fst.mul (bs.2.continuous.continuousAt.comp (f := Prod.snd) (x := ((0:ℝ),r)) continuousAt_snd))
    have CQ : ContinuousAt (fun z : ℝ × ℝ => Q z.1 z.2) (0,r) :=
      ((ddsm.2.continuousOn.continuousAt (lt_mem_nhds hr0)).comp (f := Prod.snd) (x := ((0:ℝ),r)) continuousAt_snd).add
        (continuousAt_fst.mul (bbs.2.continuous.continuousAt.comp (f := Prod.snd) (x := ((0:ℝ),r)) continuousAt_snd))
    have CM : ContinuousAt (fun z : ℝ × ℝ => margin z.2 (pert U z.1 z.2) (P z.1 z.2) (Q z.1 z.2)) (0,r) := by
      unfold margin; fun_prop
    have eq : mass (lapse U) =ᶠ[𝓝 r] mass f := (lapse_eq (f := f) hr0).mono fun x hx => by change mass (lapse (potential f)) x = mass f x; simp [mass,hx]
    have M := stress_formula hr0 sm
    rw [eq.deriv.deriv_eq,eq.deriv_eq] at M
    have pos : 0 < U r := div_pos (g.exterior r (g.radii.2.1.trans hp)) (sq_pos_of_pos hr0)
    have h1 : 0 < pert U 0 r := by simpa [pert] using pos
    have h2 : P 0 r < 0 := by simpa [P,U] using g.decreasing r hp
    have h3 : 0 < margin r (pert U 0 r) (P 0 r) (Q 0 r) := by
      simp only [pert,P,Q,zero_mul,add_zero]; rw [← M]; exact sub_pos.mpr (strict r hr)
    exact Filter.Eventually.and (CU (lt_mem_nhds h1)) (Filter.Eventually.and (CP (gt_mem_nhds h2)) (CM (lt_mem_nhds h3)))
  filter_upwards [good] with t good
  let F := lapse (pert U t)
  have off (r : ℝ) (hr : 0 < r) (ho : r < 12 ∨ 14 < r) : F =ᶠ[𝓝 r] f := by
    filter_upwards [pert_eq (U := U) t ho,lapse_eq (f := f) hr] with x hx hfx
    exact (congrArg (fun a => x^2*a) hx).trans hfx
  have opt (r : ℝ) (hr : 0 < r) : potential F =ᶠ[𝓝 r] pert U t :=
    (lt_mem_nhds hr).mono fun x hx => opt_lapse _ (ne_of_gt hx)
  have hph := g.radii.1.trans g.radii.2.1
  have H := off h g.radii.1 (Or.inl (by linarith [g.radii.2.1,g.radii.2.2]))
  have Ph := (opt ph hph).trans (pert_eq t (Or.inl (by linarith [g.radii.2.2])))
  have far : F =ᶠ[atTop] f := (eventually_gt_atTop (15:ℝ)).mono fun x hx =>
    (off x (by linarith) (Or.inr (by linarith))).self_of_nhds
  obtain ⟨m,hm⟩ := g.finiteMass
  refine ⟨(contDiffOn_id.pow 2).mul (ps t),g.radii,⟨H.self_of_nhds.trans g.horizon.1,
    H.deriv_eq ▸ g.horizon.2⟩,?_,?_,g.asymptotic.congr' far.symm,
    ⟨m,hm.congr' (far.symm.mono fun x hx => by change mass f x = mass F x; unfold mass; rw [hx])⟩,?_,
    Ph.deriv_eq.trans g.circular,Ph.deriv.deriv_eq ▸ g.nondegenerate,?_,?_⟩
  · intro r hr; change F r < 0; rw [(off r hr.1 (Or.inl (by linarith [hr.2,g.radii.2.1,g.radii.2.2]))).self_of_nhds]
    exact g.interior r hr
  · intro r hr
    by_cases hin : r ∈ Icc (11:ℝ) 15
    · exact mul_pos (sq_pos_of_pos (g.radii.1.trans hr)) (good r hin).1
    · have ho : r < 12 ∨ 14 < r := outside hin
      change 0 < F r
      rw [(off r (g.radii.1.trans hr) ho).self_of_nhds]; exact g.exterior r hr
  · intro r hr
    have hr0 := g.radii.1.trans hr
    by_cases hin : r ∈ Icc (11:ℝ) 15
    · apply le_of_lt; apply sub_pos.mp
      rw [stress_formula hr0 (ps t),(jets t r hr0).1,(jets t r hr0).2]
      exact (good r hin).2.2
    · have ho : r < 12 ∨ 14 < r := outside hin
      have eq : mass F =ᶠ[𝓝 r] mass f := (off r hr0 ho).mono fun x hx => by simp [mass,hx]
      rw [eq.deriv.deriv_eq,eq.deriv_eq]; exact g.energy r hr
  · intro r hr
    rw [((opt r (g.radii.1.trans hr.1)).trans (pert_eq t (Or.inl (by linarith [hr.2,g.radii.2.2])))).deriv_eq]
    exact g.increasing r hr
  · intro r hr
    rw [(opt r (hph.trans hr)).deriv_eq]
    by_cases hin : r ∈ Icc (11:ℝ) 15
    · rw [(jets t r (hph.trans hr)).1]; exact (good r hin).2.1
    · have ho : r < 12 ∨ 14 < r := outside hin
      rw [(pert_eq t ho).deriv_eq]; exact g.decreasing r hr

theorem potential_pert (f : ℝ → ℝ) (t : ℝ) :
    potential (lapse (pert (potential f) t)) = pert (potential f) t := by
  funext r
  by_cases hz : r = 0
  · subst r; simp [potential,lapse,pert,bump_zero (show (0:ℝ) ≤ 12 ∨ 14 ≤ 0 from Or.inl (by norm_num))]
  · exact opt_lapse _ hz

theorem inv_sqrt_gain {a b e : ℝ} (hb : 0 < b) (hab : b < a) (he : 0 < e) :
    1/Real.sqrt a - 1/Real.sqrt (a+e) < 1/Real.sqrt b - 1/Real.sqrt (b+e) := by
  have form (x : ℝ) (hx : 0 < x) :
      1/Real.sqrt x - 1/Real.sqrt (x+e) =
        e / ((Real.sqrt x * Real.sqrt (x+e))*(Real.sqrt (x+e)+Real.sqrt x)) := by
    have h := Real.sqrt_pos.mpr hx
    have k := Real.sqrt_pos.mpr (add_pos hx he)
    field_simp [h.ne',k.ne',(add_pos k h).ne']
    have id : (Real.sqrt (x+e))^2 - (Real.sqrt x)^2 = e := by rw [Real.sq_sqrt (add_pos hx he).le,Real.sq_sqrt hx.le]; ring
    linear_combination -(Real.sqrt x * Real.sqrt (x+e)) * (id.symm)
  rw [form a (hb.trans hab),form b hb]
  apply div_lt_div_of_pos_left he (by positivity)
  have h1 := Real.sqrt_lt_sqrt hb.le hab
  have h2 := Real.sqrt_lt_sqrt (add_pos hb he).le (add_lt_add_right hab e)
  gcongr

end Deflection.Scattering
