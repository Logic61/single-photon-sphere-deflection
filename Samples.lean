import Annulus
import Mathlib.Analysis.Calculus.Taylor

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
noncomputable section
namespace Deflection.Samples
open Background Annulus Profile

theorem taylor_flat {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hs : ContDiffOn ℝ ∞ f (Ioi 0))
    (h1 : deriv f p = 0) (h2 : deriv (deriv f) p = 0) :
    ∃ C ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, |f (p+t)-f p| ≤ C*t^3 := by
  let S := Icc p (p+1)
  have htt : p < p+1 := by linarith
  have hx : p ∈ S := ⟨le_rfl,htt.le⟩
  have hu := uniqueDiffOn_Icc htt
  have hsub : S ⊆ Ioi 0 := fun _ hr => hp.trans_le hr.1
  have hd : ∀ x ∈ S, DifferentiableAt ℝ f x := fun x h => (hs.contDiffAt (lt_mem_nhds (hsub h))).differentiableAt (by simp)
  have hd' := ((((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hs).2).contDiffAt
    (lt_mem_nhds hp)).differentiableAt (by simp)
  have d1 : ∀ x ∈ S, derivWithin f S x = deriv f x := fun x h => (hd x h).derivWithin (hu x h)
  have d2 : iteratedDerivWithin 2 f S p = deriv (deriv f) p := by
    rw [show 2 = 1 + 1 by rfl,iteratedDerivWithin_succ]
    exact (derivWithin_congr (fun x h => (iteratedDerivWithin_one).trans (d1 x h))
      ((iteratedDerivWithin_one).trans (d1 p hx))).trans (hd'.derivWithin (hu p hx))
  obtain ⟨C,H⟩ := exists_taylor_mean_remainder_bound (n := 2) htt.le
    ((hs.mono hsub).of_le (show ((2:WithTop ℕ∞)+1) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht
  have HB := H (p+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have he : taylorWithinEval f 2 S p (p+t) = f p := by
    rw [show 2 = 1+1 by rfl,taylorWithinEval_succ,taylorWithinEval_succ]
    simp [d2, d1 p hx, h1, h2]
  change ‖f (p+t)-taylorWithinEval f 2 S p (p+t)‖ ≤ _ at HB
  rw [he, Real.norm_eq_abs,add_sub_cancel_left] at HB
  exact HB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1 3))

theorem taylor_linear {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hs : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ∃ L ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, |f (p+t)-f p| ≤ L*t := by
  have hsub : Icc p (p+1) ⊆ Ioi 0 := fun _ hr => hp.trans_le hr.1
  obtain ⟨L,H⟩ := exists_taylor_mean_remainder_bound (n := 0) (by linarith : p ≤ p+1)
    ((hs.mono hsub).of_le (by simp))
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro t ht
  have HB := H (p+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simp only [taylor_within_zero_eval,Real.norm_eq_abs,add_sub_cancel_left,Nat.zero_add,pow_one] at HB
  exact HB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1)

theorem sample_brackets (N : ℕ) :
    ∃ a b : Fin N → ℝ, (∀ i, nodes N i ∈ Ioo (a i) (b i)) ∧
    (∀ i, ∀ y ∈ ({a i,b i} : Set ℝ), |y| < 1 ∧ y ∉ range (nodes N) ∧ warp (nodes N) y ≠ 0) ∧
    Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := by
  let z := nodes N
  let w : ℝ := 1/(16*((N:ℝ)+1))
  have hw : 0 < w := by dsimp [w]; positivity
  have hw1 : w < 1/3 := by unfold w; rw [div_lt_iff₀ (by positivity)]; have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hs (i j : Fin N) (h : i < j) : z i+2*w < z j := by
    have hij : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    dsimp [z,nodes,w]
    calc
      _ = ((i.val:ℝ)+1/2)/(4*((N:ℝ)+1)) := by
        field_simp [show ((N:ℝ)+1) ≠ 0 by positivity]; ring
      _ < _ := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  have hm := warp_strictMono z (nodes_small N)
  have hfin : (range z ∪ (warp z ⁻¹' {0})).Finite :=
    (finite_range z).union ((finite_singleton 0).preimage hm.injective.injOn)
  have pick (s t : ℝ) (hst : s < t) :
      ∃ y ∈ Ioo s t, y ∉ range z ∧ warp z y ≠ 0 := by
    obtain ⟨y,hy,hyo⟩ := Set.not_subset.mp (show ¬ Ioo s t ⊆ _ from fun h =>
      (Ioo_infinite hst) (hfin.subset h))
    exact ⟨y,hy,fun h => hyo (Or.inl h),fun h => hyo (Or.inr h)⟩
  choose a ha hao using fun i => pick (z i-w) (z i) (by linarith)
  choose b hb hbo using fun i => pick (z i) (z i+w) (by linarith)
  refine ⟨a,b,fun i => ⟨(ha i).2,(hb i).1⟩,?_,?_⟩
  · intro i y hy
    have hn := abs_lt.mp (nodes_small N i)
    change -(1/3) < z i ∧ z i < 1/3 at hn
    rcases hy with h | h
    · subst y; exact ⟨abs_lt.mpr ⟨by linarith [(ha i).1],by linarith [(ha i).2]⟩,hao i⟩
    · have he : y = b i := h; subst y
      exact ⟨abs_lt.mpr ⟨by linarith [(hb i).1],by linarith [(hb i).2]⟩,hbo i⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hij with H | H
    · linarith [hs i j H,(hb i).2,(ha j).1,ht1.2,ht2.1]
    · linarith [hs j i H,(hb j).2,(ha i).1,ht2.2,ht1.1]


theorem construct_data_with_outer_margin (N : ℕ) : ∃ G : OpticalData N,
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (11:ℝ) 15,
      r * |deriv (deriv (mass (G.metric d))) r| < 2 * deriv (mass (G.metric d)) r := by
  classical
  let z := nodes N
  let W := warp z
  have hs := warp_smooth z
  have hm := warp_strictMono z (nodes_small N)
  have hout (x : ℝ) (h : 1 ≤ |x|) := warp_identity z (nodes_small N) h
  obtain ⟨D,hD,hG⟩ := metric_family_exterior hs hm hout
  obtain ⟨a,b,hbr,hval,hdis⟩ := sample_brackets N
  let S := center D
  let Q := bent W D
  let U := fun (t : ℝ) => mixed W D (t^4)
  let f := fun t => lapse (U t)
  have smQ : ContDiffOn ℝ ∞ Q (Ioi 0) := bent_smooth hs hm hout hD
  have smV : ContDiffOn ℝ ∞ (V (5/2)) (Ioi 0) := fun _ hr => (V_smooth _ hr).contDiffWithinAt
  have Smono : StrictMono S := fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h hD.1) _
  have Srange (x : ℝ) (hx : |x| < 1) : S x ∈ Ioo (1:ℝ) 3 := by
    have hh := abs_lt.mp hx
    dsimp [S,Annulus.center]
    constructor <;> nlinarith [mul_pos hD.1 (sub_pos.mpr hh.2),mul_pos hD.1 (by linarith [hh.1] : 0 < x+1),hD.2]
  have pr (i : Fin N) := Srange (z i) ((nodes_small N i).trans (by norm_num))
  have pr0 (i : Fin N) : 0 < S (z i) := by linarith [(pr i).1]
  have ok : ∀ᶠ t : ℝ in 𝓝[>] 0, t^4 ∈ Ioo (0:ℝ) 1 ∧ 2*t^2 ≤ 1 ∧ t^4 ≤ 1/2 := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin,hsmall] with t (ht : 0<t) ht'
    have h2 := pow_le_pow_left₀ ht.le ht'.le 2
    have h4 := pow_le_pow_left₀ ht.le ht'.le 4
    norm_num at h2 h4
    exact ⟨⟨pow_pos ht _,by linarith⟩,by linarith,by linarith⟩
  have chooseG (t : ℝ) : ∃ h ph : ℝ, t^4 ∈ Ioo (0:ℝ) 1 → Exterior (f t) h ph ∧ ph < 1 := by
    by_cases ho : t^4 ∈ Ioo (0:ℝ) 1
    · obtain ⟨h,ph,g,hl⟩ := hG _ ho; exact ⟨h,ph,fun _ => ⟨g,hl⟩⟩
    · exact ⟨0,0,fun h => (ho h).elim⟩
  choose h ph G using chooseG
  have gpos (t r : ℝ) (hr : 0 < r) : potential (f t) r = U t r := opt_lapse _ hr.ne'
  have dd := bent_decreases hm hout hD
  have dd1 : StrictAntiOn (V (5/2)) (Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 1) (fun x hx => (V_smooth _ (by change 1 ≤ x at hx; linarith)).continuousAt.continuousWithinAt)
    intro r hr; rw [interior_Ici] at hr; change 1 < r at hr
    rw [(dV (5/2) (by linarith)).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (hpos_outer (by norm_num [crit]) hr.le)) (by positivity)
  have hj (i : Fin N) : deriv Q (S (z i)) = 0 ∧ deriv (deriv Q) (S (z i)) = 0 := by
    have eq : center D (W (z i)) = moved W D (S (z i)) := by simp [moved,S,coord_center hD.1.ne']
    have hp := eq ▸ moved_positive hm hout hD (pr0 i)
    obtain ⟨j1,j2⟩ := jets hs hD.1.ne' (show 0 < center D (W (z i)) from hp)
    have zz := warp_jets z (nodes_small N) i
    exact ⟨j1.trans (by simp [firstJet,W,zz.1]),j2.trans (by simp [secondJet,W,zz.1,zz.2])⟩
  have valley (y : ℝ) (hy : |y| < 1 ∧ y ∉ range z ∧ W y ≠ 0) :
      deriv Q (S y) < 0 := by
    have hi : moved W D 1 = 1 := outside _ hout hD.1 (by norm_num; linarith [hD.2])
    have hr := (moved_strict hm hD.1) (Srange y hy.1).1
    rw [hi] at hr
    have hx : moved W D (S y) ≠ 2 := by
      change Annulus.center D (W (coord D (Annulus.center D y))) ≠ 2
      rw [coord_center hD.1.ne']
      unfold Annulus.center
      intro hh; apply hy.2.2; apply (mul_eq_zero.mp (by linarith : D*W y=0)).resolve_left hD.1.ne'
    have hu := critical_decreases hr.le hx
    have hg := dmove hs hD.1.ne' (S y)
    rw [show coord D (S y) = y from coord_center hD.1.ne' y] at hg
    have hp' : 0 < deriv W y := (warp_hasDeriv z y).deriv ▸ weight_pos z (nodes_small N) hy.2.1
    exact ((V_smooth crit (by linarith : 0 < moved W D (S y))).differentiableAt (by simp)).hasDerivAt.comp (S y) hg |>.deriv ▸ mul_neg_of_neg_of_pos hu hp'
  have outerMargin : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (11:ℝ) 15,
      r * |deriv (deriv (mass (f t))) r| < 2 * deriv (mass (f t)) r := by
    filter_upwards [ok] with t ho
    intro r hr
    let v := blend (t^4) crit (5/2)
    have off : f t =ᶠ[𝓝 r] F v := off_eq hout hD.1 (by
      rw [abs_of_nonneg (by linarith [hr.1] : 0 ≤ r-2)]; linarith [hr.1,hD.2]) _
    have eq : mass (f t) =ᶠ[𝓝 r] mass (F v) := off.mono fun x hx => by simp [mass,hx]
    rw [eq.deriv.deriv_eq,eq.deriv_eq]
    apply stress _ (by linarith [hr.1])
    dsimp [v,blend,crit]
    nlinarith [ho.1.2]
  refine ⟨{
    metric := f
    horizon := h
    sphere := ph
    left := S ∘ a
    sample := S ∘ z
    right := S ∘ b
    bracket := fun i => ⟨Smono (hbr i).1,Smono (hbr i).2⟩
    disjoint := ?_
    exterior := ok.mono fun t ho => (G t ho.1).1
    accessible := ?_
    flat := ?_
    slopes := ?_ },outerMargin⟩
  · intro i j hij
    apply Set.disjoint_left.mpr; intro t hi hj'
    have inv (x : ℝ) : S (coord D x) = x := center_coord hD.1.ne' x
    have inside (k : Fin N) (hk : t ∈ Ioo ((S ∘ a) k) ((S ∘ b) k)) : coord D t ∈ Ioo (a k) (b k) := by
      exact ⟨Smono.lt_iff_lt.mp ((inv t).symm ▸ hk.1),Smono.lt_iff_lt.mp ((inv t).symm ▸ hk.2)⟩
    exact Set.disjoint_left.mp (hdis hij) (inside i hi) (inside j hj')

  · intro i
    filter_upwards [ok] with t ho
    exact ⟨(G t ho.1).2.trans (Srange _ (hval i (a i) (by simp)).1).1,
      (Srange _ (hval i (b i) (by simp)).1).2.trans (by norm_num)⟩
  · intro i
    let p := S (z i)
    obtain ⟨C,hC,hc⟩ := taylor_flat (pr0 i) smQ (hj i).1 (hj i).2
    obtain ⟨L,hL,hl⟩ := taylor_linear (pr0 i) smV
    let K := 1+8*C+2*L
    have hK : 0 < K := by dsimp [K]; linarith
    refine ⟨K,hK,?_⟩
    filter_upwards [ok,self_mem_nhdsWithin] with t ho (ht : 0<t)
    refine ⟨by change p+2*t^2 ≤ 10; linarith [(pr i).2,ho.2.1],?_⟩
    intro r hr
    change p+t^2 ≤ r ∧ r ≤ p+2*t^2 at hr
    have htime : r-p ∈ Icc (t^2) (2*t^2) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have ht1 : r-p ∈ Icc (0:ℝ) 1 := ⟨(sq_nonneg t).trans htime.1,htime.2.trans ho.2.1⟩
    have hpr : p < r := by nlinarith [sq_pos_of_pos ht,hr.1]
    have hp1 : 1 < p := (pr i).1
    have hav := abs_le.mp (hc _ ht1)
    have hbv := abs_le.mp (hl _ ht1)
    rw [show S (z i)+(r-p) = r by change p+(r-p)=r; ring] at hav hbv
    have hq : 0 < Q p-Q r := sub_pos.mpr (dd hp1.le (hp1.trans hpr).le hpr)
    have hv0 : 0 < V (5/2) p-V (5/2) r := sub_pos.mpr (dd1 hp1.le (hp1.trans hpr).le hpr)
    change 0 < potential (f t) p - potential (f t) r ∧ potential (f t) p - potential (f t) r ≤ _
    rw [gpos t p (pr0 i),gpos t r ((pr0 i).trans hpr)]
    change 0 < (1-t^4)*Q p+t^4*V (5/2) p-((1-t^4)*Q r+t^4*V (5/2) r) ∧ _
    have bound := cubic_gap_bound hC hL ht htime
    have hq' : Q p-Q r ≤ C*(r-p)^3 := by linarith [hav.1]
    have hv' : V (5/2) p-V (5/2) r ≤ L*(r-p) := by linarith [hbv.1]
    have hK2 : 8*C+2*L ≤ K^2 := by dsimp [K]; nlinarith [sq_nonneg (8*C+2*L)]
    have hsimp : U t p-U t r = (1-t^4)*(Q p-Q r)+t^4*(V (5/2) p-V (5/2) r) := by unfold U mixed Q; ring
    constructor
    · change 0 < U t p-U t r; rw [hsimp]
      exact add_pos (mul_pos (sub_pos.mpr ho.1.2) hq) (mul_pos ho.1.1 hv0)
    · change U t p-U t r ≤ _; rw [hsimp]
      have A := mul_le_mul_of_nonneg_left hv' ho.1.1.le
      have B := mul_nonneg ho.1.1.le hq.le
      have C' := mul_le_mul_of_nonneg_right hK2 (pow_nonneg ht.le 6)
      calc
        _ ≤ C*(r-p)^3 + t^4*(L*(r-p)) := add_le_add (le_trans (by nlinarith only [B] : (1-t^4)*(Q p-Q r) ≤ Q p-Q r) hq') A
        _ ≤ (8*C+2*L)*t^6 := by simpa only [mul_assoc] using bound
        _ ≤ K^2*t^6 := C'
        _ = (K*t^3)^2 := by ring
  · intro i Y hY
    have pre : ∃ y ∈ ({a i,b i}:Set ℝ), S y = Y := by
      rcases hY with H | H
      · exact ⟨a i,by simp,H.symm⟩
      · exact ⟨b i,by simp,(show Y = S (b i) from H).symm⟩
    obtain ⟨y,hy,rfl⟩ := pre
    have hy' := hval i y hy
    have h1 := (Srange y hy'.1).1
    have hy0 : 0 < S y := by linarith
    have h10 : S y < 10 := (Srange y hy'.1).2.trans (by norm_num)
    obtain ⟨c,hc,hgap⟩ := secant_lower_bound h10 (smQ.continuousOn.mono (fun t ht => hy0.trans_le ht.1))
      (valley y hy') (fun t ht => dd h1.le (h1.trans ht.1).le ht.1)
    refine ⟨c/2,by positivity,?_⟩
    filter_upwards [ok] with t ho
    intro r hr
    rw [gpos _ _ hy0,gpos _ _ (hy0.trans hr.1)]
    have ha := hgap r hr
    have hq := dd h1.le (h1.trans hr.1).le hr.1
    have hv' := dd1 h1.le (h1.trans hr.1).le hr.1
    change Q r < Q (S y) at hq
    change c*(r-S y) ≤ Q (S y)-Q r at ha
    change c/2*(r-S y) ≤ (1-t^4)*Q (S y)+t^4*V (5/2) (S y)-((1-t^4)*Q r+t^4*V (5/2) r)
    nlinarith only [ha,mul_nonneg (sub_nonneg.mpr ho.2.2) (sub_nonneg.mpr hq.le),
      mul_nonneg ho.1.1.le (sub_nonneg.mpr hv'.le)]


theorem construct_data (N : ℕ) : Nonempty (OpticalData N) := by
  obtain ⟨G,_⟩ := construct_data_with_outer_margin N
  exact ⟨G⟩

end Deflection.Samples
