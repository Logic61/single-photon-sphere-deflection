import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators
noncomputable section
namespace Deflection.Profile

def cutoff : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
theorem cutoff_core {x : ℝ} (hx : |x| ≤ 1/2) : cutoff x = 1 := by
  apply cutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, cutoff] using hx
theorem cutoff_outside {x : ℝ} (hx : 1 ≤ |x|) : cutoff x = 0 := by
  apply cutoff.zero_of_le_dist
  simpa [Real.dist_eq,cutoff] using hx

variable {N : ℕ} (z : Fin N → ℝ)
def prodSq (x : ℝ) := ∏ i, (x-z i)^2

theorem prodSq_smooth : ContDiff ℝ ∞ (prodSq z) := by
  have H (s : Finset (Fin N)) : ContDiff ℝ ∞ (fun x : ℝ => ∏ i ∈ s, (x-z i)^2) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1:ℝ)))
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((contDiff_id.sub contDiff_const).pow 2).mul ih
  exact H Finset.univ
theorem prodSq_nonneg (x : ℝ) : 0 ≤ prodSq z x := Finset.prod_nonneg fun _ _ => sq_nonneg _
theorem prodSq_at (i : Fin N) : prodSq z (z i) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
theorem prodSq_pos {x : ℝ} (hx : x ∉ range z) : 0 < prodSq z x := by
  exact Finset.prod_pos fun i _ => sq_pos_of_ne_zero (sub_ne_zero.mpr (fun e => hx ⟨i,e.symm⟩))

def scale := (∫ x in (-1:ℝ)..1, cutoff x) / (∫ x in (-1:ℝ)..1, cutoff x * prodSq z x)
def weight (x : ℝ) := 1 - cutoff x + scale z * (cutoff x * prodSq z x)
def warp (x : ℝ) := -1 + ∫ t in (-1:ℝ)..x, weight z t

theorem scale_pos (hz : ∀ i, |z i| < 1/3) : 0 < scale z := by
  apply div_pos
  · exact intervalIntegral.integral_pos (by norm_num) cutoff.continuous.continuousOn
      (fun _ _ => cutoff.nonneg) ⟨0,by constructor <;> norm_num,by rw [cutoff_core (by norm_num)]; norm_num⟩
  · apply intervalIntegral.integral_pos (by norm_num)
      (cutoff.continuous.mul (prodSq_smooth z).continuous).continuousOn
      (fun x _ => mul_nonneg cutoff.nonneg (prodSq_nonneg z x))
    refine ⟨1/2, by constructor <;> norm_num, ?_⟩
    rw [cutoff_core (by rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]), one_mul]
    apply prodSq_pos
    rintro ⟨i,hi⟩
    have := hz i
    rw [hi] at this
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))] at this
    linarith

theorem weight_smooth : ContDiff ℝ ∞ (weight z) :=
  (contDiff_const.sub cutoff.contDiff).add
    (contDiff_const.mul (cutoff.contDiff.mul (prodSq_smooth z)))

theorem weight_nonneg (hz : ∀ i, |z i| < 1/3) (x : ℝ) : 0 ≤ weight z x := by
  exact add_nonneg (sub_nonneg.mpr cutoff.le_one)
    (mul_nonneg (scale_pos z hz).le (mul_nonneg cutoff.nonneg (prodSq_nonneg z x)))

theorem weight_pos (hz : ∀ i, |z i| < 1/3) {x : ℝ} (hx : x ∉ range z) : 0 < weight z x := by
  by_cases h : cutoff x = 0
  · simp [weight,h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr cutoff.le_one)
      (mul_pos (scale_pos z hz) (mul_pos (lt_of_le_of_ne cutoff.nonneg (Ne.symm h)) (prodSq_pos z hx)))

theorem weight_at (hz : ∀ i, |z i| < 1/3) (i : Fin N) : weight z (z i) = 0 := by
  have h : |z i| ≤ 1/2 := by linarith [hz i]
  simp [weight, cutoff_core h, prodSq_at]

theorem warp_hasDeriv (x : ℝ) : HasDerivAt (warp z) (weight z x) x :=
  ((weight_smooth z).continuous.integral_hasStrictDerivAt (-1) x).hasDerivAt.const_add (-1)

theorem warp_smooth : ContDiff ℝ ∞ (warp z) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (warp_hasDeriv z x).differentiableAt, ?_⟩
  simpa only [show deriv (warp z) = weight z from funext fun x => (warp_hasDeriv z x).deriv] using weight_smooth z

theorem warp_jets (hz : ∀ i, |z i| < 1/3) (i : Fin N) :
    deriv (warp z) (z i) = 0 ∧ deriv (deriv (warp z)) (z i) = 0 := by
  have eq := funext fun x => (warp_hasDeriv z x).deriv
  rw [eq]
  refine ⟨weight_at z hz i, IsLocalMin.deriv_eq_zero ?_⟩
  exact Filter.Eventually.of_forall fun x => (weight_at z hz i) ▸ weight_nonneg z hz x

theorem warp_strictMono (hz : ∀ i, |z i| < 1/3) : StrictMono (warp z) := by
  intro a b hab
  have outside : ¬ Ioo a b ⊆ range z := fun sub => (Ioo_infinite hab) ((finite_range z).subset sub)
  obtain ⟨x,hx,hz'⟩ := Set.not_subset.mp outside
  have hi := intervalIntegral.integral_pos hab (weight_smooth z).continuous.continuousOn
    (fun x _ => weight_nonneg z hz x) ⟨x,⟨hx.1.le,hx.2.le⟩,weight_pos z hz hz'⟩
  have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((weight_smooth z).continuous.intervalIntegrable (-1) a)
    ((weight_smooth z).continuous.intervalIntegrable a b)
  unfold warp
  linarith


theorem warp_identity (hz : ∀ i, |z i| < 1/3) {x : ℝ} (hx : 1 ≤ |x|) : warp z x = x := by
  have one (t : ℝ) (ht : 1 ≤ |t|) : weight z t = 1 := by simp [weight,cutoff_outside ht]
  have hW := (weight_smooth z).continuous
  have A := cutoff.continuous
  have B := A.mul (prodSq_smooth z).continuous
  have hscale := scale_pos z hz
  have hden : (∫ t in (-1:ℝ)..1, cutoff t * prodSq z t) ≠ 0 := by
    intro he
    simp [scale,he] at hscale
  have full : (∫ t in (-1:ℝ)..1, weight z t) = 2 := by
    unfold weight
    rw [intervalIntegral.integral_add ((continuous_const.sub A).intervalIntegrable _ _)
      ((continuous_const.mul B).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const (A.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, scale, div_mul_cancel₀ _ hden]
    ring
  rcases le_abs.mp hx with h | h
  · have H : (∫ t in (1:ℝ)..x, weight z t) = x-1 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
        rw [uIcc_of_le h]
        exact fun t ht => one t (ht.1.trans (le_abs_self _))), intervalIntegral.integral_const,smul_eq_mul,mul_one]
    have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hW.intervalIntegrable (-1) 1) (hW.intervalIntegrable 1 x)
    unfold warp
    linarith
  · unfold warp
    have hx' : x ≤ -1 := by linarith
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
      rw [uIcc_of_ge hx']
      intro t ht
      exact one t ((show 1 ≤ -t by linarith [ht.2]).trans (neg_le_abs _))),
      intervalIntegral.integral_const, smul_eq_mul]
    ring

def nodes (N : ℕ) (i : Fin N) : ℝ := (i.val : ℝ)/(4*((N:ℝ)+1))
theorem nodes_small (N : ℕ) (i : Fin N) : |nodes N i| < 1/3 := by
  have h : (i.val : ℝ) < (N:ℝ) := by exact_mod_cast i.isLt
  unfold nodes
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  linarith
theorem nodes_injective (N : ℕ) : Function.Injective (nodes N) := by
  intro i j h
  apply Fin.ext
  have hd : (4*((N:ℝ)+1)) ≠ 0 := by positivity
  have he := (div_left_inj' hd).mp h
  exact_mod_cast he

/-- A compactly supported change of the identity, with arbitrarily many prescribed flat jets. -/
theorem arbitrary_flat_warp (N : ℕ) : ∃ (H : ℝ → ℝ) (p : Fin N → ℝ),
    ContDiff ℝ ∞ H ∧ StrictMono H ∧ (∀ x, 1 ≤ |x| → H x = x) ∧
    Function.Injective p ∧ ∀ i, |p i| < 1/3 ∧ deriv H (p i) = 0 ∧ deriv (deriv H) (p i) = 0 := by
  exact ⟨warp (nodes N), nodes N, warp_smooth _, warp_strictMono _ (nodes_small _),
    fun _ => warp_identity _ (nodes_small _), nodes_injective _,
    fun i => ⟨nodes_small _ i, warp_jets _ (nodes_small _) i⟩⟩


end Deflection.Profile
