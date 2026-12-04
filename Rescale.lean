import Observer

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
noncomputable section
namespace Deflection.Rescale
open Observer

def scaled (f : ℝ → ℝ) (c r : ℝ) := f (c*r)

theorem opt_eq (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    potential (scaled f c) r = c^2 * potential f (c*r) := by
  unfold scaled potential; rw [mul_pow]; by_cases hr : r = 0
  · simp [hr]
  · field_simp; ring

theorem mass_eq (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    mass (scaled f c) r = (1/c) * mass f (c*r) := by
  unfold scaled mass; field_simp; ring

theorem scaled_jet {P : ℝ → ℝ} (c k : ℝ) (hc : 0 < c) (hs : ContDiffOn ℝ ∞ P (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    deriv (fun x => k * P (c*x)) r = k*c*deriv P (c*r) ∧
    deriv (deriv (fun x => k * P (c*x))) r = k*c^2*deriv (deriv P) (c*r) := by
  have DX {Q : ℝ → ℝ} (q : ℝ) (hQ : ContDiffOn ℝ ∞ Q (Ioi 0)) (y : ℝ) (hy : 0 < y) :
      deriv (fun t => q * Q (c*t)) y = q*c*deriv Q (c*y) := by
    have dq := ((hQ.contDiffAt (lt_mem_nhds (mul_pos hc hy))).differentiableAt (by simp)).hasDerivAt
    have hh := ((dq.comp y ((hasDerivAt_id y).const_mul c)).const_mul q).deriv
    simp only [id_eq,Function.comp_apply] at hh
    rw [hh]; ring
  have eq : deriv (fun x => k * P (c*x)) =ᶠ[𝓝 r] fun x => (k*c)*deriv P (c*x) :=
    (lt_mem_nhds hr).mono (DX k hs)
  refine ⟨DX k hs r hr,?_⟩
  rw [eq.deriv_eq, DX (k*c) ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hs).2 r hr]
  ring

theorem exterior {f : ℝ → ℝ} {h ph c : ℝ} (g : Exterior f h ph) (hc : 0 < c) (hobs : ph < c*10) :
    Exterior (scaled f c) (h/c) (ph/c) := by
  let F := scaled f c
  have hM (r : ℝ) (hr : 0 < r) : deriv (mass F) r = deriv (mass f) (c*r) ∧
      deriv (deriv (mass F)) r = c*deriv (deriv (mass f)) (c*r) := by
    have hs : ContDiffOn ℝ ∞ (mass f) (Ioi 0) :=
      (contDiffOn_id.mul (contDiffOn_const.sub g.smooth)).div_const 2
    have H := scaled_jet c (1/c) hc hs hr
    rw [show mass F = _ from funext (mass_eq f hc.ne')]
    simpa only [div_mul_cancel₀ _ hc.ne',one_mul,show 1/c*c^2=c by field_simp; ring] using H
  have hU (r : ℝ) (hr : 0 < r) : deriv (potential F) r = c^3*deriv (potential f) (c*r) ∧
      deriv (deriv (potential F)) r = c^4*deriv (deriv (potential f)) (c*r) := by
    have H := scaled_jet c (c^2) hc (optical_smooth g) hr
    rw [show potential F = _ from funext (opt_eq f hc.ne')]
    simpa only [show c^2*c=c^3 by ring,show c^2*c^2=c^4 by ring] using H
  have ch : c*(h/c)=h := by field_simp
  have cp : c*(ph/c)=ph := by field_simp
  have rel (x y : ℝ) : x/c < y ↔ x < c*y := by rw [div_lt_iff₀ hc,mul_comm]
  have rel' (x y : ℝ) : y < x/c ↔ c*y < x := by rw [lt_div_iff₀ hc,mul_comm]
  have htop : Tendsto (fun r : ℝ => c*r) atTop atTop := tendsto_id.const_mul_atTop hc
  have hph0 := g.radii.1.trans g.radii.2.1
  obtain ⟨M,hlim⟩ := g.finiteMass
  refine ⟨g.smooth.comp (contDiffOn_const.mul contDiffOn_id) (fun r hr => mul_pos hc hr),
    ⟨div_pos g.radii.1 hc,(div_lt_div_iff_of_pos_right hc).mpr g.radii.2.1,(rel _ _).mpr hobs⟩,
    ⟨by simpa [scaled,ch] using g.horizon.1,?_⟩,?_,?_,g.asymptotic.comp htop,
    ⟨(1/c)*M,?_⟩,?_,?_,?_,?_,?_⟩
  · have hf := ((g.smooth.contDiffAt (lt_mem_nhds g.radii.1)).differentiableAt (by simp)).hasDerivAt
    rw [← ch] at hf
    have H := (hf.comp (h/c) ((hasDerivAt_id (h/c)).const_mul c)).deriv
    simp only [Function.comp_apply,id_eq,ch,mul_one] at H
    change 0 < deriv (f ∘ HMul.hMul c) (h/c)
    rw [H]; exact mul_pos g.horizon.2 hc
  · intro r hr; exact g.interior (c*r) ⟨mul_pos hc hr.1,(rel' _ _).mp hr.2⟩
  · intro r hr; exact g.exterior (c*r) ((rel _ _).mp hr)
  · rw [show mass (scaled f c) = _ from funext (mass_eq f hc.ne')]
    exact tendsto_const_nhds.mul (hlim.comp htop)
  · intro r hr
    have hr0 := (div_pos g.radii.1 hc).trans hr
    change r * |deriv (deriv (mass F)) r| ≤ 2 * deriv (mass F) r
    rw [(hM r hr0).1,(hM r hr0).2,abs_mul,abs_of_pos hc]
    linarith only [g.energy _ ((rel _ _).mp hr)]
  · change deriv (potential F) _ = _
    rw [(hU _ (div_pos hph0 hc)).1,cp,g.circular,mul_zero]
  · change deriv (deriv (potential F)) _ < 0
    rw [(hU _ (div_pos hph0 hc)).2,cp]
    exact mul_neg_of_pos_of_neg (pow_pos hc _) g.nondegenerate
  · intro r hr
    change 0 < deriv (potential F) r
    rw [(hU _ ((div_pos g.radii.1 hc).trans hr.1)).1]
    exact mul_pos (pow_pos hc _) (g.increasing _ ⟨(rel _ _).mp hr.1,(rel' _ _).mp hr.2⟩)
  · intro r hr
    change deriv (potential F) r < 0
    rw [(hU _ ((div_pos hph0 hc).trans hr)).1]
    exact mul_neg_of_pos_of_neg (pow_pos hc _) (g.decreasing _ ((rel _ _).mp hr))

theorem angle_scaled (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ) :
    angle (potential (scaled f c)) p = angleTo (potential f) (c*10) (c*p) := by
  have hk (r : ℝ) : kernel (potential (scaled f c)) p r =
      c * kernel (potential f) (c*p) (c*r) := by
    unfold kernel
    rw [opt_eq f hc.ne',opt_eq f hc.ne',← mul_sub,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
    have hh : c*c⁻¹^2=c⁻¹ := by rw [pow_two,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
    linear_combination -2 * r⁻¹^2 * (Real.sqrt (potential f (c*p)-potential f (c*r)))⁻¹ * hh
  unfold angle angleTo
  simp_rw [hk]
  rw [intervalIntegral.integral_const_mul]
  exact intervalIntegral.smul_integral_comp_mul_left _ _

end Deflection.Rescale
