import VortexM2.MapleShape

open Filter Set
namespace VortexM2.Maple
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem base_size (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) (k : ℕ) :
    ‖base m k F d x‖ ≤ if k = 0 then 6*x else 2 := by
  have hs := Clover.within hd hx
  by_cases hk : k = 0
  · subst k
    have hp := Clover.floor_pos.trans_le hx.1
    rw [base_zero hp,norm_mul,norm_mul,Clover.direction,polarUnit_norm,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp,mul_one,if_pos rfl,mul_comm]
    exact mul_le_mul_of_nonneg_right (vector_size hm hg hs) hp.le
  rw [base_other hm hk hd.1,if_neg hk]
  refine (norm_sub_le _ _).trans ?_
  rw [Clover.direction,polarUnit_norm,Complex.norm_real,Real.norm_eq_abs,rad,
    abs_of_pos (Real.exp_pos _)]
  have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (hg.cap _ hs).1 (Nat.cast_nonneg m)))
  linarith only [hh]

theorem accurate (hp : Pollen.Profile m F) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖vector m F (Grove.angle t)-Petal.vector m i t‖ ≤ 1/2^77 := by
  have hh := Pollen.accurate (L:=t+1) hp hi (by rwa [add_sub_cancel_right])
  rw [Grove.point,Pollen.switch,add_sub_cancel_right] at hh
  have hx := (Bud.extent hp.order hi ht).1
  have he : (↑(Bud.angle m t):ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [← Complex.norm_conj, map_sub,starRingEnd_self_apply,Petal.model] at hh
  rw [vector,← Bud.angle,div_sub' he,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hx,div_le_iff₀ hx]
  rw [sub_sub]
  exact hh.trans_eq (by ring)

theorem pick_sub (p : Bool) (U V : ℂ) :
    pick p U-pick p V = pick p (U-V) := by cases p <;> simp [pick]

theorem gap_bound (hp : Pollen.Profile m F) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) (p : Bool) (k : ℕ) (x : ℝ) :
    ‖gap m k F (Grove.angle t) x p-
      (-(pick p (Petal.vector m i t))*Clover.direction m k (Grove.angle t*x))‖ ≤ 1/2^77 := by
  rw [gap_eq,← sub_mul,← neg_sub',pick_sub,norm_mul,norm_neg,pick_norm,
    Clover.direction,polarUnit_norm,mul_one]
  exact accurate hp hi ht

theorem base_bound (hp : Pollen.Profile m F) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) (hx : 0 < x) (hs : d*x = Grove.angle t) :
    ‖base m 0 F d x-(x:ℂ)*Clover.direction m 0 (d*x)*Petal.vector m i t‖ ≤ x/2^77 := by
  rw [base_zero hx,← mul_sub,hs,norm_mul,norm_mul,Clover.direction,polarUnit_norm,
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  exact (mul_le_mul_of_nonneg_left (accurate hp hi ht) hx.le).trans_eq (by ring)

end
end VortexM2.Maple
