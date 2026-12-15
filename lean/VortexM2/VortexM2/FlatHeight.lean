import VortexM2.FlatSlope

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem shift_close (h : Tiny d) (hs : s ∈ Ioc 0 R) :
    |centerZ (d*s) - shift (centerZ d) (Real.log s)| ≤ 2*start d := by
  have hp := h.angle.1
  have hu : d*s ≤ start d :=
    (mul_le_mul_of_nonneg_left hs.2 hp.le).trans (by rw [mul_comm];exact le_rfl)
  have hx : d*s ∈ Ioc 0 Real.pi := ⟨mul_pos hp hs.1,hu.trans h.rng.2⟩
  have hz := Real.log_le_log hs.1 hs.2
  have hr := shift_range h.zsmall hz
  have hv : |ell d - Real.log s - ell (d*s)| ≤ 2*start d := by
    rw [split h.angle,split hx,Real.log_mul hp.ne' hs.1.ne',abs_le]
    have ha := abs_le.mp (fac_log h.angle)
    have hb := abs_le.mp (fac_log hx)
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h.below,hu]
  have he : centerZ (d*s) - shift (centerZ d) (Real.log s) =
      centerZ (d*s) * shift (centerZ d) (Real.log s) * (ell d - Real.log s - ell (d*s)) := by
    have ha : 0 < ell d := by linarith only [h.ell_low]
    have hb := (centerZ_range hx.1 hx.2).1
    rw [z_eq hx,inv_pos] at hb
    have hc : 0 < 1-centerZ d*Real.log s := by linarith only [denom h.zsmall hz]
    rw [z_eq h.angle] at hc
    have hh : 0 < ell d - Real.log s := by linarith only [h.ell_low,hz,logR]
    have ht : shift (centerZ d) (Real.log s) = (ell d - Real.log s)⁻¹ := by
      rw [shift,z_eq h.angle,← one_div (ell d - _),div_eq_div_iff hc.ne' hh.ne']
      field_simp
    rw [ht,z_eq hx]
    field_simp
  rw [he,abs_mul,abs_of_pos (mul_pos (centerZ_range hx.1 hx.2).1 hr.1)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (mul_le_one₀ (zmem hx).2 hr.1.le (hr.2.trans (by norm_num)))).trans hv

def profile (P : ℝ → ℝ) (z u : ℝ) := mellinQ P (shift z (Real.log u))

theorem q_bound (hg : Frame P G Y) (hz : z ∈ Ioc 0 (1/80)) : mellinQ P z ∈ Icc 0 2 := by
  have hp := abs_le.mp (hg.bound _ ⟨hz.1.le,hz.2.trans (by norm_num)⟩)
  rw [mellinQ]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hp.1 hz.1.le,
    mul_le_mul_of_nonneg_left hp.2 hz.1.le,hz.2]

theorem actual_z (h : Tiny d) (hu : u ∈ Ioc 0 R) : centerZ (d*u) ∈ Ioo (0:ℝ) 1 := by
  have hh : d*u ≤ start d := (mul_le_mul_of_nonneg_left hu.2 h.angle.1.le).trans_eq (mul_comm _ _)
  have hx : d*u ∈ Ioc 0 Real.pi := ⟨mul_pos h.angle.1 hu.1,hh.trans h.rng.2⟩
  have ht := shift_range h.zsmall (Real.log_le_log hu.1 hu.2)
  have he := (abs_le.mp (shift_close h hu)).2
  refine ⟨(centerZ_range hx.1 hx.2).1,?_⟩
  linarith only [ht.2,he,h.mem.2.trans (by norm_num [Tail.cut] : Tail.cut ≤ (1:ℝ)/10)]

theorem height_error (hg : Frame P G Y) (hl : Lip P) (h : Tiny d) (hu : u ∈ Ioc 0 R) :
    |G (d*u)/(d*u) - profile P (centerZ d) u| ≤ 8*start d := by
  have hd := h.angle.1
  have hp := h.mem.1
  have hh : d*u ≤ start d := (mul_le_mul_of_nonneg_left hu.2 hd.le).trans_eq (mul_comm _ _)
  have hx : d*u ∈ Ioc 0 Real.pi := ⟨mul_pos hd hu.1,hh.trans h.rng.2⟩
  have hz := shift_range h.zsmall (Real.log_le_log hu.1 hu.2)
  have he := shift_close h hu
  have hs := (hl _ ⟨hz.1,hz.2.trans_lt (by norm_num)⟩ _ (actual_z h hu)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  have ha := mul_le_mul he (hg.bound _ (zmem hx)) (abs_nonneg _) (by positivity)
  have hb := mul_le_mul (show |shift (centerZ d) (Real.log u)| ≤ 1/80 by
    rw [abs_of_pos hz.1];exact hz.2) hs (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ha hb
  have hf := (hg.ratio hx).trans hh
  rw [mellinQ] at hf
  rw [profile,mellinQ,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
    (abs_le.mp hb).2,(abs_le.mp hf).1,(abs_le.mp hf).2,hp]

end
end VortexM2.Flat
