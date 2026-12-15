import VortexM2.BridgeScale

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

def shift (z v : ℝ) := z/(1-z*v)

theorem Tiny.zsmall (h : Tiny d) : centerZ d ∈ Ioc 0 (1/127) := by
  have hp : 0 < ell d := by linarith only [h.ell_low]
  rw [z_eq h.angle,← one_div]
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h.ell_low⟩

theorem logR : Real.log R ≤ 42 := by
  rw [R,Real.log_pow,Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

theorem denom (hz : z ∈ Ioc 0 (1/127)) (hv : v ≤ Real.log R) : 2/3 ≤ 1-z*v := by
  linarith only [mul_le_mul_of_nonneg_left (hv.trans logR) hz.1.le,hz.2]

theorem shift_range (hz : z ∈ Ioc 0 (1/127)) (hv : v ≤ Real.log R) :
    shift z v ∈ Ioc 0 (1/80) := by
  have hp := hz.1
  have h1 := denom hz hv
  have hh : 0 < 1-z*v := by linarith only [h1]
  rw [shift]
  exact ⟨by positivity,(div_le_iff₀ hh).mpr (by linarith only [h1,hz.2])⟩

theorem shift_diff (h : Tiny d) (hs : s ∈ Ioc 0 R) :
    |centerZ (d*s) - shift (centerZ d) (Real.log s)| ≤ 2*Tail.cut := by
  have hp := h.angle.1
  have hu : d*s ≤ Tail.cut :=
    (mul_le_mul_of_nonneg_left hs.2 hp.le).trans (by rw [mul_comm];exact h.mem.2)
  have hx : d*s ∈ Ioc 0 Real.pi := ⟨mul_pos hp hs.1,hu.trans near_pi⟩
  have hz := Real.log_le_log hs.1 hs.2
  have hr := shift_range h.zsmall hz
  have hv : |ell d - Real.log s - ell (d*s)| ≤ 2*Tail.cut := by
    rw [split h.angle,split hx,Real.log_mul hp.ne' hs.1.ne',abs_le]
    have ha := abs_le.mp (fac_log h.angle)
    have hb := abs_le.mp (fac_log hx)
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h.low,hu]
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

end
end VortexM2.Bridge
