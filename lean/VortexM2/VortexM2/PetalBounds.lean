import VortexM2.PetalProducts

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Frond (data pole)

def algebra (x : ℝ) (U W V : ℂ) := (x:ℂ)*(U*V-W/4)-(W-1)*V

theorem main (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖algebra (angle m t) (vector m i t) (Lens.root m 0)
      (pole (data m i) 0 (position i t))‖ ≤ angle m t*(13/16)/2^75 := by
  have hh := slot_test hm hi (show 0 < m by have := hm.1;omega)
  rw [slot,if_pos rfl] at hh
  have he := packed (core_ok m i 0) (by positivity) hh (Frond.position_mem ht)
  rw [defect,Frond.time_eq,zero] at he
  push_cast at he
  have hx := (Bud.extent hm hi ht).1
  rw [algebra,root_zero,sub_self,zero_mul,sub_zero,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) hx.le

theorem off (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1)))
    (hj : j < m) (hn : j ≠ 0) :
    ‖algebra (frequency i t/m) (vector m i t) (anchor m j)
      (pole (data m i) j (position i t))‖ ≤ (13/16:ℝ)/2^75 := by
  have hh := slot_test hm hi hj
  rw [slot,if_neg hn] at hh
  have he := packed (away_ok m i j) (by positivity) hh (Frond.position_mem ht)
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have heq : branch m i j (position i t) =
      (m:ℂ)*algebra (frequency i t/m) (vector m i t) (anchor m j)
        (pole (data m i) j (position i t)) := by
    rw [branch,defect,Frond.time_eq,algebra]
    push_cast
    field_simp
    ring
  rw [heq,norm_mul,Complex.norm_natCast] at he
  push_cast at he
  have hs := mul_le_mul_of_nonneg_right hp (norm_nonneg (algebra (frequency i t/m)
    (vector m i t) (anchor m j) (pole (data m i) j (position i t))))
  linarith only [he,hs]

theorem change_root (hx : x ∈ Ioc (0:ℝ) 2) (hw : ‖W-Z‖ ≤ 1/2^120)
    (hv : ‖V‖ ≤ 1) (U : ℂ) :
    ‖algebra x U W V-algebra x U Z V‖ ≤ 1/2^119 := by
  rw [show algebra x U W V-algebra x U Z V =
      -(W-Z)*((x:ℂ)/4+V) by unfold algebra; ring,norm_mul,norm_neg]
  have hh : ‖(x:ℂ)/4+V‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    norm_num
    linarith only [hx.2,hv]
  exact (mul_le_mul hw hh (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem change_angle (hh : |x-y| ≤ 1/2^101) (hu : ‖U‖ ≤ 4)
    (hw : ‖W‖ ≤ 2) (hv : ‖V‖ ≤ 1) :
    ‖algebra x U W V-algebra y U W V‖ ≤ 1/2^98 := by
  rw [algebra,algebra,sub_sub_sub_cancel_right,← sub_mul,norm_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have he : ‖U*V-W/4‖ ≤ 8 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_div]
    norm_num
    linarith only [(mul_le_of_le_one_right (norm_nonneg _) hv).trans hu,hw]
  exact (mul_le_mul hh he (norm_nonneg _) (by norm_num)).trans (by norm_num)

end
end VortexM2.Petal
