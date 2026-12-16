import VortexM2.MomentSumTotal
import VortexM2.FastQAccum

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

open GlobalQ (index arg)
open FastQ (accumulate size)
variable {H : Wall.Poly}

def zInt := 2*index (2^320)
def atCut := (zInt:ℝ)/scale
def acc (H : Wall.Poly) := accumulate (88*(zInt:ℤ)-scale) H 0

set_option exponentiation.threshold 512 in
set_option maxRecDepth 12000 in
theorem cut_mem : atCut ∈ Icc (0:ℝ) (1/44) := by
  have h : 44*zInt ≤ scale := by decide +kernel
  rw [atCut]
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ scale_pos (by norm_num),one_mul,mul_comm]
  exact_mod_cast h

theorem cut_cost : |centerZ Tail.cut - atCut| ≤ 1/2^200 := by
  have h : GlobalQ.Close Tail.cut (2^320) := by
    norm_num [GlobalQ.Close,Tail.cut,scale,GlobalQ.tol]
  rw [abs_sub_comm,atCut,zInt,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  exact GlobalQ.z_error Bridge.cp h

theorem acc_eq (hm : H.length ≤ 32) :
    (acc H:ℝ) = Density.endpoint H atCut * (size:ℝ) := by
  rw [acc,FastQ.accum_eq _ (by omega),Density.endpoint]
  have he : (((88*(zInt:ℤ)-scale:ℤ):ℝ)/scale) = Density.coord atCut := by
    unfold Density.coord atCut
    push_cast
    rw [sub_div,div_self scale_pos.ne',mul_div_assoc]
  rw [he,size]
  push_cast
  have hs : (0:ℝ) < Density.unit := by norm_num [Density.unit]
  field_simp
  ring

def endpoint (H : Wall.Poly) := acc H * scale / size

theorem endpoint_cost (hm : H.length ≤ 32) (hh : Hol.short H) :
    |Density.endpoint H (centerZ Tail.cut) - (endpoint H:ℝ)/scale| ≤ 1/2^198 := by
  have he := GlobalQ.floor_cost (i:=acc H*scale) FastQ.norm_size
  rw [Int.cast_mul,Int.cast_natCast,acc_eq hm,mul_right_comm,
    mul_div_cancel_right₀ _ FastQ.norm_size.ne'] at he
  have hr := div_le_div_of_nonneg_right he scale_pos.le
  rw [← abs_of_pos scale_pos,← abs_div,sub_div,abs_of_pos scale_pos,
    mul_div_cancel_right₀ _ scale_pos.ne'] at hr
  have hc := (PlaneFit.endpoint_diff hh Density.start_mem cut_mem).trans
    (mul_le_mul_of_nonneg_left cut_cost (by norm_num))
  exact (abs_sub_le _ _ _).trans ((add_le_add hc hr).trans (by norm_num [scale]))

end
end VortexM2.MomentSum
