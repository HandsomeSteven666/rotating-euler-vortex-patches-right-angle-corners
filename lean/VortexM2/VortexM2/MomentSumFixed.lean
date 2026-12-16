import VortexM2.MomentSumCheck

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

open FastQ (reduced)
variable {H : Wall.Poly} {D : ℕ → ℤ} {α β : ℤ}

theorem second_cost (hc : Accurate (Moments.edge m F) D)
    (hm : H.length ≤ 32) (hh : Hol.short H)
    (ht : check den (corrected H (total D)) β = true) :
    |Moments.fixedB m F H - reduced β| ≤ (1/2^43 + 1/2^196) + 5000/10^16 := by
  have he : Moments.fixedB m F H = Moments.total (Moments.edge m F) + constant H := by
    rw [Moments.fixedB,constant]
    ring
  rw [he]
  refine (abs_sub_le _ (value (corrected H (total D))) _).trans
    (add_le_add ?_ (precision den_pos ht))
  rw [corrected_value,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (total_cost hc) (offset_cost hm hh))

theorem sufficient (hc : Accurate (Moments.area m F) C)
    (hd : Accurate (Moments.edge m F) D) (h : 2 ≤ m)
    (hm : H.length ≤ 32) (hh : Hol.short H) (hp : residualCap ≤ p)
    (ht : passes m H α β (total C) (total D) = true) :
    PlaneFit.Fixed m F H p (reduced α) (reduced β) := by
  rw [passes,Bool.and_eq_true] at ht
  exact ⟨(first_cost hc h ht.1).trans (le_trans (by norm_num [residualCap] :
    (1:ℝ)/2^43 + 5000/10^16 ≤ 4*residualCap) (mul_le_mul_of_nonneg_left hp (by norm_num))),
    (second_cost hd hm hh ht.2).trans (le_trans (by norm_num [residualCap] :
      (1:ℝ)/2^43 + 1/2^196 + 5000/10^16 ≤ 10*residualCap)
      (mul_le_mul_of_nonneg_left hp (by norm_num)))⟩

end
end VortexM2.MomentSum
