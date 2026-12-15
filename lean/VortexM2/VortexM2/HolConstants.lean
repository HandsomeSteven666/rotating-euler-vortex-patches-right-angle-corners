import VortexM2.HolEndpoint

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

variable {G P : ℝ → ℝ} {Y : ℝ}

theorem bound_a (hg : Frame P G Y) (hm : 2 ≤ m) : |Density.constA m G| ≤ 280 := by
  have hd : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hb : 0 < (m:ℝ) := by linarith only [hd]
  have hr : |Tail.rate m| ≤ 1 := by
    rw [Tail.rate,abs_of_nonneg (by positivity),div_le_iff₀ hb,one_mul]
    exact hd
  rw [Density.constA,← Primitive.area_eq (by omega : 1 ≤ m) cp,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (Tail.bounds m hg.meas hg.cap cp).1

theorem bound_b (hg : Frame P G Y) (hh : short H) (m : ℕ) :
    |Density.constEdge m G H| ≤ 10^22 := by
  have hb := (Tail.bounds m hg.meas hg.cap cp).2
  have hn : |Tail.momentB m G Tail.cut| ≤ 2*10^21 := hb.trans (by norm_num [Tail.cut])
  have ht : Real.log Tail.cut = -64*Real.log 2 := by
    rw [Tail.cut,Real.log_zpow]
    push_cast
    rfl
  have hl := Real.log_nonneg (by linarith only [big] : 1 ≤ R)
  have hp := Real.log_nonneg (by linarith only [Real.pi_gt_three] : 1 ≤ Real.pi)
  rw [Density.constEdge,ht,abs_le]
  constructor <;> linarith only [(abs_le.mp hn).1,(abs_le.mp hn).2,
    (abs_le.mp (endpoint_cut hh)).1,(abs_le.mp (endpoint_cut hh)).2,
    Real.log_two_lt_d9,Real.log_two_gt_d9,hl,logR,hp,
    Real.log_le_sub_one_of_pos Real.pi_pos,Real.pi_lt_four]

theorem log_r : ‖(Real.log R:ℂ)‖ ≤ 48 :=
  Disk.log_range ⟨by norm_num [Window.gap,R],le_rfl⟩

end
end VortexM2.Hol
