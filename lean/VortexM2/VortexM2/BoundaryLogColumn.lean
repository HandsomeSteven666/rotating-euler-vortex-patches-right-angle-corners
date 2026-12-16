import VortexM2.BoundaryLogReduction

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

def common (c : ℂ) (r : ℝ) := (c^2*Complex.log ((r:ℂ)-c)).re

def column (m : ℕ) (s r : ℝ) :=
  2*∑ k ∈ Finset.range m, common (polarUnit (Orbit.angle m k s)) r

theorem difference (m : ℕ) (s r : ℝ) :
    column m s r = 2*(sweep m s 0 r 0 - sweep m s 0 r 1) := by
  rw [column,sweep,sweep,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Orbit.center_eq,value,value,Complex.ofReal_one,Complex.ofReal_zero,zero_mul,
    sub_zero,one_mul,← Complex.sub_re,← sub_mul,sub_sub_cancel]
  rfl

theorem column_eq (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (y : ℝ) :
    column m s (rad m y) =
      weight m y*Primitive.poly s 0 y-2*sweep m s 0 (rad m y) 1 := by
  rw [difference,sweep_split hm (Orbit.cosine_lt hs) y 0,Primitive.rad_sq]
  ring

theorem endpoint (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) :
    column m s 1 = Primitive.poly s 0 0 - 2*sweep m s 0 1 1 := by
  have h := column_eq hm hs 0
  rwa [← Primitive.rad_sq,Orbit.rad_zero,one_pow,one_mul] at h

theorem column_zero (hm : 1 ≤ m) : Vanishes (fun s => column m s 1) := by
  refine (base_zero.sub ((anchor hm 1).scale 2)).replace ?_
  exact fun _ hs => (endpoint hm hs).symm

theorem common_eq (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (y : ℝ) :
    column m s (rad m y) = Tail.base m s y + column m s 1 := by
  have h : 1 ≤ m := by omega
  rw [Primitive.flux_col h (Orbit.cosine_lt hs),flux_eq hm,shell,column_eq h hs,endpoint h hs]
  ring

end
end VortexM2.BoundaryLog
