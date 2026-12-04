import Background

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Deflection.Annulus
open Background

def center (δ x : ℝ) := 2 + δ*x
def coord (δ r : ℝ) := (r-2)/δ
def moved (H : ℝ → ℝ) (δ r : ℝ) := center δ (H (coord δ r))
def bent (H : ℝ → ℝ) (δ r : ℝ) := V crit (moved H δ r)
def mixed (H : ℝ → ℝ) (δ e r : ℝ) := (1-e)*bent H δ r + e*V (5/2) r

theorem coord_center {δ : ℝ} (hd : δ ≠ 0) (x : ℝ) : coord δ (center δ x) = x := by
  unfold center coord; field_simp
theorem center_coord {δ : ℝ} (hd : δ ≠ 0) (r : ℝ) : center δ (coord δ r) = r := by
  unfold center coord; field_simp

theorem outside (H : ℝ → ℝ) (hout : ∀ x, 1 ≤ |x| → H x = x) {δ r : ℝ}
    (hd : 0 < δ) (hr : δ ≤ |r-2|) : moved H δ r = r := by
  have hx : 1 ≤ |coord δ r| := by
    rw [coord,abs_div,abs_of_pos hd, le_div_iff₀ hd]; simpa using hr
  exact (congrArg (center δ) (hout _ hx)).trans (center_coord hd.ne' r)

theorem moved_strict {H : ℝ → ℝ} (hm : StrictMono H) {δ : ℝ} (hd : 0 < δ) :
    StrictMono (moved H δ) := by
  intro x y h
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (hm (div_lt_div_of_pos_right (sub_lt_sub_right h 2) hd)) hd) 2

theorem moved_smooth {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H) (δ : ℝ) :
    ContDiff ℝ ∞ (moved H δ) := by
  exact contDiff_const.add (contDiff_const.mul
    (hs.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)))

theorem dmove {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H) {δ : ℝ} (hd : δ ≠ 0) (r : ℝ) :
    HasDerivAt (moved H δ) (deriv H (coord δ r)) r := by
  have hc := ((hasDerivAt_id r).sub_const 2).div_const δ
  have hi := ((hs.differentiable (by simp) _).hasDerivAt.comp r hc)
  convert (hi.const_mul δ).const_add 2 using 1
  unfold coord; simp only [id_eq]; field_simp

theorem d2move {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H) {δ : ℝ} (hd : δ ≠ 0) (r : ℝ) :
    HasDerivAt (deriv (moved H δ)) (deriv (deriv H) (coord δ r)/δ) r := by
  rw [show deriv (moved H δ) = fun x => deriv H (coord δ x) from funext fun x => (dmove hs hd x).deriv]
  have hc := ((hasDerivAt_id r).sub_const 2).div_const δ
  have hi := ((((contDiff_infty_iff_deriv.mp hs).2).differentiable (by simp) _).hasDerivAt.comp r hc)
  convert hi using 1
  unfold coord; simp only [id_eq]; ring

def J (r : ℝ) := -(32*r^3-3*r^2-12*r-4)/(16*r^4*(r+1)^4)

theorem factor_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt (V crit) ((r-2)^2*J r) r := by
  convert dV crit hr using 1
  rw [hfactor hr]; unfold J; field_simp [hr.ne',(by linarith : r+1 ≠ 0)]; ring

theorem j_smooth {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ J r := by
  unfold J
  apply ContDiffAt.div
  · exact ((((contDiffAt_const.mul (contDiffAt_id.pow 3)).sub
      (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub (contDiffAt_const.mul contDiffAt_id)).sub contDiffAt_const).neg
  · exact (contDiffAt_const.mul (contDiffAt_id.pow 4)).mul ((contDiffAt_id.add contDiffAt_const).pow 4)
  · dsimp; positivity

def firstJet (H : ℝ → ℝ) (d x : ℝ) :=
  d^2 * (H x)^2 * J (center d (H x)) * deriv H x
def secondJet (H : ℝ → ℝ) (d x : ℝ) :=
  d * ((2 * H x * J (center d (H x)) + d * (H x)^2 * deriv J (center d (H x))) * (deriv H x)^2
       + (H x)^2 * J (center d (H x)) * deriv (deriv H) x)

theorem jets {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H) {d x : ℝ} (hd : d ≠ 0)
    (hpos : 0 < center d (H x)) :
    deriv (bent H d) (center d x) = firstJet H d x ∧
    deriv (deriv (bent H d)) (center d x) = secondJet H d x := by
  have hval : moved H d (center d x) = center d (H x) := by simp [moved,coord_center hd]
  have hp : 0 < moved H d (center d x) := hval ▸ hpos
  have hc := (moved_smooth hs d).continuous
  have loc : ∀ᶠ t in 𝓝 (center d x), 0 < moved H d t := hc.continuousAt (lt_mem_nhds hp)
  have hd1 (r : ℝ) (hr : 0 < moved H d r) :
      deriv (bent H d) r = ((moved H d r-2)^2 * J (moved H d r)) * deriv (moved H d) r :=
    ((factor_deriv hr).comp r ((dmove hs hd r).differentiableAt.hasDerivAt)).deriv
  have hD := dmove hs hd (center d x)
  have hD2 := d2move hs hd (center d x)
  have hj := ((j_smooth hp).differentiableAt (by simp)).hasDerivAt
  have hess := ((((hD.sub_const 2).pow 2).mul (hj.comp _ hD)).mul hD2).deriv
  simp only [Function.comp_apply] at hess
  have heq : deriv (bent H d) =ᶠ[𝓝 (center d x)]
      fun r => ((moved H d r-2)^2*J (moved H d r))*deriv (moved H d) r := loc.mono hd1
  constructor
  · rw [hd1 _ hp,hval,hD.deriv,coord_center hd]
    unfold firstJet center; ring
  · rw [heq.deriv_eq,hess,hD.deriv,hval,coord_center hd]
    unfold secondJet center; field_simp [hd]; ring

/-- Both the lapse and the DEC margin on the scaled compact annulus remain positive.
The first and second radial derivatives extend continuously in scaled coordinates at d=0. -/
def margin (r u u' u'' : ℝ) :=
  1-3*r^2*u-r^3*u' - r * |-(6*r*u+6*r^2*u'+r^3*u'')/2|

theorem uniform_margins {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ x ∈ Icc (-1:ℝ) 1,
      0 < V crit (center d (H x)) ∧ 0 < margin (center d x) (V crit (center d (H x)))
        (firstJet H d x) (secondJet H d x) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x _
  let Z := fun t : ℝ × ℝ => center t.1 (H t.2)
  have hZ : Continuous Z := continuous_const.add (continuous_fst.mul (hs.continuous.comp continuous_snd))
  have h0 : 0 < Z (0,x) := by norm_num [Z,center]
  have hJ : ContinuousAt (fun t => J (Z t)) (0,x) := (j_smooth h0).continuousAt.comp hZ.continuousAt
  have hJs : ContDiffOn ℝ ∞ J (Ioi 0) := fun t ht => (j_smooth ht).contDiffWithinAt
  have hJ' : ContinuousAt (fun t => deriv J (Z t)) (0,x) :=
    ((hJs.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).continuousAt (lt_mem_nhds h0)).comp hZ.continuousAt
  have hV : ContinuousAt (fun t => V crit (Z t)) (0,x) := (V_smooth crit h0).continuousAt.comp hZ.continuousAt
  have hH := hs.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have hH' := (contDiff_infty_iff_deriv.mp hs).2.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have hH'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hs).2).2.continuous.comp
    (continuous_snd (X := ℝ) (Y := ℝ))
  have h1 : ContinuousAt (fun t : ℝ × ℝ => firstJet H t.1 t.2) (0,x) := by
    unfold firstJet; exact (((continuousAt_fst.pow 2).mul (hH.continuousAt.pow 2)).mul hJ).mul hH'.continuousAt
  have h2 : ContinuousAt (fun t : ℝ × ℝ => secondJet H t.1 t.2) (0,x) := by
    unfold secondJet
    exact continuousAt_fst.mul (((((continuousAt_const.mul hH.continuousAt).mul hJ).add
      ((continuousAt_fst.mul (hH.continuousAt.pow 2)).mul hJ')).mul (hH'.continuousAt.pow 2)).add
      (((hH.continuousAt.pow 2).mul hJ).mul hH''.continuousAt))
  have hR : ContinuousAt (fun t : ℝ × ℝ => center t.1 t.2) (0,x) :=
    continuousAt_const.add (continuousAt_fst.mul continuousAt_snd)
  have hQ : ContinuousAt (fun t : ℝ × ℝ => margin (center t.1 t.2) (V crit (Z t))
      (firstJet H t.1 t.2) (secondJet H t.1 t.2)) (0,x) := by
    unfold margin
    fun_prop (disch := assumption)
  have hv0 : 0 < V crit (Z (0,x)) := by norm_num [Z,center,V,crit]
  have hq0 : 0 < margin (center 0 x) (V crit (Z (0,x))) (firstJet H 0 x) (secondJet H 0 x) := by
    norm_num [margin,Z,center,V,crit,firstJet,secondJet,abs_of_nonpos]
  exact Filter.Eventually.and (hV (lt_mem_nhds hv0)) (hQ (lt_mem_nhds hq0))


def lapse (U : ℝ → ℝ) (r : ℝ) := r^2 * U r
def blend (e v w : ℝ) := (1-e)*v+e*w

theorem opt_lapse (U : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) : potential (lapse U) r = U r := by
  unfold potential lapse; field_simp

theorem affine_V (v w e r : ℝ) : V (blend e v w) r = (1-e)*V v r+e*V w r := by
  unfold V blend; ring

theorem off_eq {H : ℝ → ℝ} (hout : ∀ x, 1 ≤ |x| → H x = x) {d r : ℝ} (hd : 0 < d)
    (hr : d < |r-2|) (e : ℝ) :
    lapse (mixed H d e) =ᶠ[𝓝 r] F (blend e crit (5/2)) := by
  have hh : Continuous (fun r : ℝ => |r-2|) := (continuous_id.sub continuous_const).abs
  have hl : ∀ᶠ t in 𝓝 r, d < |t-2| := hh.continuousAt (lt_mem_nhds hr)
  filter_upwards [hl] with t ht
  simp only [lapse,F,mixed,bent,outside H hout hd ht.le,affine_V]

theorem margin_blend (r v v' v'' w w' w'' e : ℝ) (hr : 0 ≤ r) (he : e ∈ Icc (0:ℝ) 1)
    (hv : 0 < margin r v v' v'') (hw : 0 < margin r w w' w'') :
    0 < margin r (blend e v w) (blend e v' w') (blend e v'' w'') := by
  let B (u s t : ℝ) := -(6*r*u+6*r^2*s+r^3*t)/2
  have hB : B (blend e v w) (blend e v' w') (blend e v'' w'') =
    (1-e)*B v v' v''+e*B w w' w'' := by unfold B blend; ring
  have hle := abs_add_le ((1-e)*B v v' v'') (e*B w w' w'')
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr he.2), abs_mul,abs_of_nonneg he.1] at hle
  have hwgt : 0 < (1-e)*margin r v v' v''+e*margin r w w' w'' := by
    rcases lt_or_eq_of_le he.2 with he' | eq
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he') hv) (mul_nonneg he.1 hw.le)
    · subst e; simpa using hw
  change 0 < 1 - 3*r^2*blend e v w - r^3*blend e v' w' -
    r * |B (blend e v w) (blend e v' w') (blend e v'' w'')|
  rw [hB]
  unfold margin at hwgt
  have bound := mul_le_mul_of_nonneg_left hle hr
  unfold B at *
  unfold blend
  linarith only [hwgt,bound]

theorem stress_formula {U : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : ContDiffOn ℝ ∞ U (Ioi 0)) :
    2*deriv (mass (lapse U)) r - r*|deriv (deriv (mass (lapse U))) r| =
      margin r (U r) (deriv U r) (deriv (deriv U) r) := by
  have H (x : ℝ) (hx : 0 < x) := (hs.contDiffAt (lt_mem_nhds hx)).differentiableAt (by simp)
  have hD (x : ℝ) (hx : 0 < x) : deriv (mass (lapse U)) x = (1-3*x^2*U x-x^3*deriv U x)/2 := by
    have hd := (((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub
      (((hasDerivAt_id x).pow 2).mul (H x hx).hasDerivAt))).div_const 2).deriv
    simp only [id_eq] at hd
    rw [show mass (lapse U) = (fun t => t*(1-t^2*U t)/2) from rfl,hd]; ring
  have hdu := (((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hs).2.contDiffAt
    (lt_mem_nhds hr)).differentiableAt (by simp)
  have hh := ((((hasDerivAt_const r 1).sub ((((hasDerivAt_id r).pow 2).const_mul 3).mul
    (H r hr).hasDerivAt)).sub (((hasDerivAt_id r).pow 3).mul hdu.hasDerivAt)).div_const 2).deriv
  simp only [id_eq] at hh
  have heq : deriv (mass (lapse U)) =ᶠ[𝓝 r] fun x => (1-3*x^2*U x-x^3*deriv U x)/2 :=
    (lt_mem_nhds hr).mono hD
  rw [heq.deriv_eq,hh,hD r hr]
  unfold margin
  congr 2 <;> ring_nf

theorem moved_positive {H : ℝ → ℝ} (hm : StrictMono H) (hout : ∀ x, 1 ≤ |x| → H x = x)
    {d r : ℝ} (hd : d ∈ Ioo (0:ℝ) (1/4)) (hr : 0 < r) : 0 < moved H d r := by
  have hz : moved H d 0 = 0 := outside _ hout hd.1 (by norm_num; linarith [hd.2])
  rw [← hz]; exact moved_strict hm hd.1 hr

theorem bent_smooth {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H) (hm : StrictMono H)
    (hout : ∀ x, 1 ≤ |x| → H x = x) {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (1/4)) :
    ContDiffOn ℝ ∞ (bent H d) (Ioi 0) := fun r hr =>
  ((V_smooth crit (moved_positive hm hout hd hr)).comp r (moved_smooth hs d).contDiffAt).contDiffWithinAt

theorem mixed_smooth {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H) (hm : StrictMono H)
    (hout : ∀ x, 1 ≤ |x| → H x = x) {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (1/4)) (e : ℝ) :
    ContDiffOn ℝ ∞ (mixed H d e) (Ioi 0) :=
  (contDiffOn_const.mul (bent_smooth hs hm hout hd)).add
    (contDiffOn_const.mul (fun _ hr => (V_smooth (5/2) hr).contDiffWithinAt))

theorem convex_jets {A B : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ A (Ioi 0)) (hb : ContDiffOn ℝ ∞ B (Ioi 0))
    (e : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (fun t => blend e (A t) (B t)) r = blend e (deriv A r) (deriv B r) ∧
    deriv (deriv (fun t => blend e (A t) (B t))) r = blend e (deriv (deriv A) r) (deriv (deriv B) r) := by
  have D {P Q : ℝ → ℝ} (hP : ContDiffOn ℝ ∞ P (Ioi 0)) (hQ : ContDiffOn ℝ ∞ Q (Ioi 0)) (x : ℝ) (hx : 0 < x) :
      deriv (fun t => blend e (P t) (Q t)) x = blend e (deriv P x) (deriv Q x) :=
    ((((hP.contDiffAt (lt_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt.const_mul (1-e)).add
      (((hQ.contDiffAt (lt_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt.const_mul e)).deriv
  have he : deriv (fun t => blend e (A t) (B t)) =ᶠ[𝓝 r] fun t => blend e (deriv A t) (deriv B t) :=
    (lt_mem_nhds hr).mono (D ha hb)
  exact ⟨D ha hb r hr,he.deriv_eq.trans (D ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp ha).2
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hb).2 r hr)⟩



theorem critical_orbit_nonneg {r : ℝ} (hr : 1 ≤ r) : 0 ≤ Background.H crit r := by
  rw [hfactor (by linarith)]
  have hc : 0 < 32*r^3-3*r^2-12*r-4 := by
    nlinarith [sq_nonneg (r-1),pow_nonneg (sub_nonneg.mpr hr) 3]
  positivity

theorem critical_decreases {r : ℝ} (hr : 1 ≤ r) (h2 : r ≠ 2) : deriv (V crit) r < 0 := by
  have hc : 0 < 32*r^3-3*r^2-12*r-4 := by nlinarith [sq_nonneg (r-1),pow_nonneg (sub_nonneg.mpr hr) 3]
  rw [(dV crit (by linarith)).deriv,hfactor (by linarith)]
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
  have hpos : 0 < (r-2)^2*(32*r^3-3*r^2-12*r-4)/(32*(r+1)^4) := by positivity
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem base_strictAnti : StrictAntiOn (V crit) (Ici 1) := by
  have hc : ContinuousOn (V crit) (Ici 1) := fun x hx =>
    (V_smooth crit (by change 1 ≤ x at hx; linarith)).continuousAt.continuousWithinAt
  have hl : StrictAntiOn (V crit) (Icc 1 2) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 1 2) (hc.mono (fun _ hx => hx.1))
    intro t ht; rw [interior_Icc] at ht
    exact critical_decreases ht.1.le ht.2.ne
  have hr : StrictAntiOn (V crit) (Ici 2) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 2) (hc.mono (fun t ht => by change 1 ≤ t; change 2 ≤ t at ht; linarith))
    intro t ht; rw [interior_Ici] at ht
    exact critical_decreases (by change 2 < t at ht; linarith) (ne_of_gt ht)
  intro x hx y hy hxy
  by_cases h : y ≤ 2
  · exact hl ⟨hx,hxy.le.trans h⟩ ⟨hy,h⟩ hxy
  by_cases h' : 2 ≤ x
  · exact hr h' (h'.trans hxy.le) hxy
  exact (hr (show (2:ℝ) ≤ 2 by rfl) (le_of_not_ge h) (lt_of_not_ge h)).trans
    (hl ⟨hx,le_of_not_ge h'⟩ ⟨by norm_num,le_rfl⟩ (lt_of_not_ge h'))

theorem bent_decreases {H : ℝ → ℝ} (hm : StrictMono H) (hout : ∀ x, 1 ≤ |x| → H x = x)
    {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (1/4)) : StrictAntiOn (bent H d) (Ici 1) := by
  have h1 : moved H d 1 = 1 := outside _ hout hd.1 (by norm_num; linarith [hd.2])
  have hmap (r : ℝ) (hr : 1 ≤ r) : 1 ≤ moved H d r := h1 ▸ (moved_strict hm hd.1).monotone hr
  exact fun x hx y hy h => base_strictAnti (hmap x hx) (hmap y hy) (moved_strict hm hd.1 h)

theorem metric_family_exterior {W : ℝ → ℝ} (hs : ContDiff ℝ ∞ W) (hm : StrictMono W)
    (hout : ∀ x, 1 ≤ |x| → W x = x) :
    ∃ d ∈ Ioo (0:ℝ) (1/4), ∀ e ∈ Ioo (0:ℝ) 1, ∃ h ph,
      Exterior (lapse (mixed W d e)) h ph ∧ ph < 1 := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1/4 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨d,hmargin,hd0,hd1⟩ := ((uniform_margins hs).filter_mono nhdsWithin_le_nhds).and
    (Filter.Eventually.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0) hsmall) |>.exists
  have hd : d ∈ Ioo (0:ℝ) (1/4) := ⟨hd0,hd1⟩
  refine ⟨d,hd,?_⟩
  intro e he
  let v := blend e crit (5/2)
  have hv : v ∈ Ico (5/2:ℝ) crit := by
    unfold v blend crit; constructor <;> nlinarith [he.1,he.2]
  obtain ⟨h,ph,g,hh,hph⟩ := background_exterior hv
  let U := mixed W d e
  let f := lapse U
  have smoothU := mixed_smooth hs hm hout hd e
  have off (r : ℝ) (hr : d < |r-2|) : f =ᶠ[𝓝 r] F v := off_eq hout hd.1 hr e
  have far (r : ℝ) (hr : r ≤ 1) : d < |r-2| := by
    rw [abs_of_nonpos (by linarith)]; linarith [hd.2]
  have op (r : ℝ) (hr : d < |r-2|) : potential f =ᶠ[𝓝 r] potential (F v) :=
    (off r hr).mono fun _ eq => congrArg₂ (· / ·) eq rfl
  have mp (r : ℝ) (hr : d < |r-2|) : mass f =ᶠ[𝓝 r] mass (F v) := by
    filter_upwards [off r hr] with t ht; simp [mass,ht]
  have hat : f =ᶠ[atTop] F v := by
    filter_upwards [eventually_gt_atTop (3:ℝ)] with t ht
    exact (off t (by rw [abs_of_pos (by linarith)]; linarith [hd.2])).self_of_nhds
  have mat : mass f =ᶠ[atTop] mass (F v) := by
    filter_upwards [hat] with t ht; simp [mass,ht]
  have nearh := off h (far h (by linarith))
  have nearp := op ph (far ph hph.le)
  have hVsm (w : ℝ) : ContDiffOn ℝ ∞ (V w) (Ioi 0) := fun r hr => (V_smooth w hr).contDiffWithinAt
  have cj {r : ℝ} (hr : 0 < r) := convex_jets (bent_smooth hs hm hout hd) (hVsm (5/2)) e hr
  change ∀ {r : ℝ}, 0 < r → deriv U r = _ ∧ deriv (deriv U) r = _ at cj
  have base := background_exterior (show (5/2:ℝ) ∈ Ico (5/2:ℝ) crit by norm_num [crit])
  obtain ⟨h₁,p₁,g₁,hh₁,_⟩ := base
  have energy1 (r : ℝ) (hr : 0 < r) :
      0 < margin r (V (5/2) r) (deriv (V (5/2)) r) (deriv (deriv (V (5/2))) r) := by
    rw [← stress_formula hr (hVsm (5/2))]
    exact sub_pos.mpr (stress (by norm_num : 0 < (5/2:ℝ)) hr)
  obtain ⟨M,hM⟩ := g.finiteMass
  refine ⟨h,ph,⟨(contDiffOn_id.pow 2).mul smoothU,g.radii,⟨nearh.self_of_nhds.trans g.horizon.1,
    nearh.deriv_eq ▸ g.horizon.2⟩,?_,?_,g.asymptotic.congr' hat.symm,⟨M,hM.congr' mat.symm⟩,
    ?_,nearp.deriv_eq.trans g.circular,nearp.deriv.deriv_eq ▸ g.nondegenerate,?_,?_⟩,hph⟩
  · intro r hr; change f r < 0; rw [(off r (far r (by linarith [hr.2]))).self_of_nhds]; exact g.interior r hr
  · intro r hr
    by_cases ha : d < |r-2|
    · change 0 < f r; rw [(off r ha).self_of_nhds]; exact g.exterior r hr
    · have hr0 := g.radii.1.trans hr
      have hco : coord d r ∈ Icc (-1:ℝ) 1 := by
        apply abs_le.mp; rw [coord,abs_div,abs_of_pos hd.1,div_le_iff₀ hd.1,one_mul]; exact le_of_not_gt ha
      have hi := (hmargin _ hco).1
      have hV1 : 0 < V (5/2) r := by
        have hr1 : h₁ < r := by have ht := abs_le.mp (le_of_not_gt ha); linarith [ht.1,hd.2]
        have hf1 := g₁.exterior r hr1
        exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hr0)).mp hf1
      exact mul_pos (sq_pos_of_pos hr0) (add_pos (mul_pos (sub_pos.mpr he.2) hi) (mul_pos he.1 hV1))
  · intro r hr
    by_cases ha : d < |r-2|
    · rw [(mp r ha).deriv_eq,(mp r ha).deriv.deriv_eq]; exact g.energy r hr
    · have hr0 := g.radii.1.trans hr
      let x := coord d r
      have hco : x ∈ Icc (-1:ℝ) 1 := by
        apply abs_le.mp; rw [show x = (r-2)/d from rfl,abs_div,abs_of_pos hd.1,div_le_iff₀ hd.1,one_mul]
        exact le_of_not_gt ha
      have hcx : center d x = r := center_coord hd.1.ne' r
      have hp : 0 < center d (W x) := moved_positive hm hout hd hr0
      obtain ⟨j1,j2⟩ := jets hs hd.1.ne' hp
      rw [hcx] at j1 j2
      have hgood := (hmargin x hco).2
      rw [hcx,← j1,← j2] at hgood
      have hblend := margin_blend r _ _ _ _ _ _ e hr0.le ⟨he.1.le,he.2.le⟩ hgood (energy1 r hr0)
      apply le_of_lt; apply sub_pos.mp
      rw [stress_formula hr0 smoothU]
      change 0 < margin r (U r) (deriv U r) (deriv (deriv U) r)
      rw [(cj hr0).1,(cj hr0).2]
      exact hblend
  · intro r hr; rw [(op r (far r (hr.2.trans hph).le)).deriv_eq]; exact g.increasing r hr
  · intro r hr
    by_cases hr1 : r ≤ 1
    · rw [(op r (far r hr1)).deriv_eq]; exact g.decreasing r hr
    have h1 : 1 < r := lt_of_not_ge hr1
    have hr0 : 0 < r := by linarith
    have eqU : potential f =ᶠ[𝓝 r] U := (lt_mem_nhds hr0).mono fun _ ht => opt_lapse U ht.ne'
    have hder : deriv (bent W d) r ≤ 0 := by
      have hdiff := ((bent_smooth hs hm hout hd).contDiffAt (lt_mem_nhds hr0)).differentiableAt (by simp)
      have hh := (continuousAt_dslope_same.mpr hdiff).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] r ≤ 𝓝 r)
      rw [dslope_same] at hh
      apply le_of_tendsto hh
      filter_upwards [self_mem_nhdsWithin] with t (ht : r < t)
      rw [dslope_of_ne _ ht.ne',slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((bent_decreases hm hout hd) h1.le (h1.trans ht).le ht).le) (sub_nonneg.mpr ht.le)
    have dv := (dV (5/2) hr0).deriv
    have hn : -2*Background.H (5/2) r/r^4 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (hpos_outer (by norm_num [crit]) h1.le)) (by positivity)
    rw [eqU.deriv_eq,(cj hr0).1,dv]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr he.2).le hder) (mul_neg_of_pos_of_neg he.1 hn)


end Deflection.Annulus
