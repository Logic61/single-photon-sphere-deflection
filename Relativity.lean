import Rescale

open Set Filter
open scoped Topology
namespace Deflection

/-- In this exterior the only circular null radius is ph. -/
theorem Exterior.unique_photon_radius {f : ℝ → ℝ} {h ph r : ℝ} (g : Exterior f h ph) (hr : h < r) :
    deriv (potential f) r = 0 ↔ r = ph := by
  constructor
  · intro hz
    rcases lt_trichotomy r ph with lt | eq | gt
    · exact ((g.increasing r ⟨hr,lt⟩).ne' hz).elim
    · exact eq
    · exact ((g.decreasing r gt).ne hz).elim
  · rintro rfl; exact g.circular

/-- Equatorial null constraint for the outward radial branch with angular momentum
one and energy sqrt(U(p)). Taking dφ/dr gives half the round-trip kernel. -/
theorem null_branch {f : ℝ → ℝ} {p r : ℝ} (hr : 0 < r) (hf : 0 < f r)
    (hu : 0 ≤ potential f p) (gap : 0 < potential f p - potential f r) :
    -(f r)*(Real.sqrt (potential f p)/f r)^2 +
      (Real.sqrt (potential f p-potential f r))^2/f r + r^2*(1/r^2)^2 = 0 ∧
    2*((1/r^2)/Real.sqrt (potential f p-potential f r)) = kernel (potential f) p r := by
  constructor
  · rw [div_pow, Real.sq_sqrt hu, Real.sq_sqrt gap.le]
    rw [show potential f r = f r / r^2 from rfl]
    have cancel : f r * ((f r)^2)⁻¹ = (f r)⁻¹ := by
      rw [pow_two,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hf.ne',one_mul]
    calc
      _ = -(potential f p)*(f r*((f r)^2)⁻¹) + potential f p*(f r)⁻¹ +
          (r^2)⁻¹*(r^2*(r^2)⁻¹-f r*(f r)⁻¹) := by simp only [div_eq_mul_inv,one_mul]; ring
      _ = 0 := by rw [cancel,mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'),mul_inv_cancel₀ hf.ne']; ring
  · unfold kernel; ring

/-- For every N there is one smooth DEC exterior with a single nondegenerate photon
sphere and N distinct strict local maxima of the total azimuth at endpoint radius 10. -/
theorem arbitrarily_many_deflection_peaks : ArbitrarilyManyPeaks := by
  intro N
  obtain ⟨f,h,ph,T,g,hT,hT0,_,p,hinj,hpeak⟩ := Observer.selected_observer N
  let c := T / 10
  have hc : 0 < c := div_pos hT0 (by norm_num)
  have hcT : c*10 = T := by dsimp [c]; ring
  let F := Rescale.scaled f c
  have G : Exterior F (h/c) (ph/c) := Rescale.exterior g hc (hcT ▸ hT)
  obtain ⟨hb, integrable⟩ := exterior_ray_properties G
  let q := fun i => p i / c
  have hq i : q i ∈ Ioo (ph/c) 10 := by
    refine ⟨(div_lt_div_iff_of_pos_right hc).mpr (hpeak i).1.1,(div_lt_iff₀ hc).mpr ?_⟩
    rw [mul_comm,hcT]; exact (hpeak i).1.2
  have hci i : c * q i = p i := by dsimp [q]; field_simp
  refine ⟨F,h/c,ph/c,G,integrable,q,?_,?_⟩
  · intro i j he
    exact hinj ((div_left_inj' hc.ne').mp (hb.injOn (hq i) (hq j) he))
  · intro i
    apply peak_in_impact (hq i) hb
    have H := eventually_nhdsWithin_iff.mp (hpeak i).2
    have lim : Tendsto (fun r : ℝ => c*r) (𝓝 (q i)) (𝓝 (p i)) := by
      rw [← hci i]; exact (continuousAt_const.mul continuousAt_id)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [lim.eventually H] with r hr
    intro hne
    have unequal : c*r ≠ p i := by
      rw [← hci i]; exact fun heq => hne ((mul_right_inj' hc.ne').mp heq)
    have hp' := hr unequal
    change angle (potential (Rescale.scaled f c)) r < angle (potential (Rescale.scaled f c)) (q i)
    rw [Rescale.angle_scaled f hc,Rescale.angle_scaled f hc,hcT,hci]
    exact hp'

#print axioms arbitrarily_many_deflection_peaks

end Deflection
