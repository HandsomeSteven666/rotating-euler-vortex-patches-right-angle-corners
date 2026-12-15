import VortexM2.FlatCost

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def column (d t s b : ℝ) := ∫ y in (0:ℝ)..b, plain d t s y

theorem norm_pos (h : x ≠ 0) (y : ℝ) : 0 < norm2 x y :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem plain_cont (hd : 0 < d) (hs : 0 < s) (hne : s ≠ d) (t : ℝ) :
    Continuous (plain d t s) := by
  have ha : Continuous (fun y => Real.log (norm2 s y)) :=
    Continuous.log (by unfold norm2;fun_prop) (fun _ => (norm_pos hs.ne' _).ne')
  have hb : Continuous (fun y => Real.log (norm2 (s-d) (t-y))) :=
    Continuous.log (by unfold norm2;fun_prop) (fun _ => (norm_pos (sub_ne_zero.mpr hne) _).ne')
  have hc : Continuous (fun y => Real.log (norm2 (s+d) (t-y))) :=
    Continuous.log (by unfold norm2;fun_prop) (fun _ => (norm_pos (add_pos hs hd).ne' _).ne')
  have hu : Continuous (fun y => mellinC (y/s)) := by
    unfold mellinC
    exact (continuous_const.mul (continuous_id'.div_const _)).div
      (continuous_const.add ((continuous_id'.div_const _).pow 2)) (fun _ => by positivity)
  exact (((continuous_const.mul ha).sub hb).sub hc).sub (continuous_const.mul hu)

theorem column_le (hm : 2 ≤ m) (h : Tiny d) (ht : t ∈ Icc 0 (2*d))
    (hs : Regular d s) (hr : s ≤ start d) (hb : b ∈ Icc 0 (5*s)) :
    |Sector.inner m d s b t - column d t s b| ≤ cost d s := by
  obtain ⟨a,c,e⟩ := regular_cos_angles (Ioc_subset_Icc_self h.angle) hs.1 hs.2.1 hs.2.2
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt a y)
      (kernelN_ne_of_cos_lt c (t-y)) (kernelN_ne_of_cos_lt e (t-y))).continuousAt
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hK : Continuous (K m d t s) := hW.sub (continuous_const.mul hU)
  rw [Sector.inner,column,← intervalIntegral.integral_sub
    (((weight_cont m).mul hK).intervalIntegrable _ _)
    ((plain_cont h.angle.1 hs.1.1 hs.2.1 t).intervalIntegrable _ _)]
  have hp := hs.1.1
  have he := integrated (s:=5*s) (κ:=1) hb.1 (by linarith only [hb.2]) (by positivity)
    (fun y => weight m y*K m d t s y - plain d t s y)
    (cost_nn h s) (fun _ hy => point ⟨h,ht,⟨hp,hr⟩,⟨hy.1.le,hy.2.trans hb.2⟩,hs.2.1⟩ hm)
  rwa [one_mul,Real.norm_eq_abs] at he

end
end VortexM2.Flat
