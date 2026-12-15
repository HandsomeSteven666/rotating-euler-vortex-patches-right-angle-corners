import VortexM2.FlatHull

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem fee_int (hne : x ≠ 0) (hx : |x| ≤ 2*R) (ha : a ∈ Icc (-2) (5*R))
    (hb : b ∈ Icc (-2) (5*R)) :
    |∫ v in a..b, logN x v| ≤ fee x * |b-a| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  have hh := uIcc_subset_Icc ha hb (uIoc_subset_uIcc hv)
  rw [Real.norm_eq_abs]
  exact log_fee hne hx (abs_le.mpr ⟨by linarith only [hh.1,big],hh.2⟩)

def moving (x p b : ℝ) := ∫ v in (0:ℝ)..b, logN x (v-p)

theorem moving_diff (hne : x ≠ 0) (hx : |x| ≤ 2*R)
    (hp : p ∈ Icc (0:ℝ) 2) (ht : t ∈ Icc (0:ℝ) 2) (hb : b ∈ Icc 0 (5*R)) :
    |moving x p b - moving x t b| ≤ 2*fee x * |p-t| := by
  have hi := (logNc hne).intervalIntegrable (μ:=volume)
  unfold moving
  rw [intervalIntegral.integral_comp_sub_right (logN x),
    intervalIntegral.integral_comp_sub_right (logN x),
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)]
  have bound (y : ℝ) (hy : y ∈ Icc 0 (5*R)) :
      |∫ v in (y-p)..(y-t), logN x v| ≤ fee x * |p-t| := by
    refine (fee_int hne hx ⟨by linarith [hy.1,hp.2],by linarith [hy.2,hp.1]⟩
      ⟨by linarith [hy.1,ht.2],by linarith [hy.2,ht.1]⟩).trans_eq ?_
    rw [show y-t-(y-p)=p-t by ring]
  exact ((abs_sub _ _).trans (add_le_add (bound 0 ⟨le_rfl,by linarith [big]⟩) (bound b hb))).trans_eq
    (by ring)

theorem part_eq (hu : 0 < u) (hn : u ≠ 1) (p b : ℝ) :
    (∫ v in (0:ℝ)..b, M2Tail.euclidean p u v) =
      2*(∫ v in (0:ℝ)..b, logN u v) - moving (u-1) p b - moving (u+1) p b -
      p*(∫ v in (0:ℝ)..b, radial u v) := by
  have hv : Continuous (fun v : ℝ => v-p) := continuous_id'.sub continuous_const
  have ha := ((logNc hu.ne').intervalIntegrable (μ:=volume) 0 b).const_mul (2:ℝ)
  have hb := ((logNc (sub_ne_zero.mpr hn)).comp hv).intervalIntegrable (μ:=volume) 0 b
  have hc := ((logNc (add_pos hu zero_lt_one).ne').comp hv).intervalIntegrable (μ:=volume) 0 b
  have hd := ((radial_cont hu).intervalIntegrable (μ:=volume) 0 b).const_mul p
  simp_rw [rewrite_e]
  simp only [Function.comp_def] at hb hc
  rw [intervalIntegral.integral_sub ((ha.sub hb).sub hc) hd,intervalIntegral.integral_sub (ha.sub hb) hc,
    intervalIntegral.integral_sub ha hb,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    moving,moving]

end
end VortexM2.Flat
