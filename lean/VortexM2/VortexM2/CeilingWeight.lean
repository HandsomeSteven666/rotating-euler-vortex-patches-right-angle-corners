import VortexM2.CeilingGraph

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def massPrice (s : ℝ) := 1+s+s^2/3

def expPoly : Wall.Poly :=
  [27065547008,525202138880,302663513600,-94745376000,-91359900000,
    5212350000,8181000000,-1670625000,94921875]

theorem weight_short (hs : s ∈ Ioc 0 (4/5)) :
    weight 2 (old s)*massPrice s ≤ 1 := by
  have h := Real.sum_le_exp_of_nonneg hs.1.le 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [weight_two,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  unfold massPrice
  linarith only [h,sq_nonneg s,Real.exp_le_exp.mpr (short hs)]

theorem long_exp (hs : s ∈ Ioc 0 Real.pi) (hl : 4/5 ≤ s) :
    massPrice s ≤ 3/5*Real.exp (old s) := by
  let a := 18/10*(s-s^2/6)
  have h : a ≤ old s := (mul_le_mul_of_nonneg_left (quad hs.1) (by norm_num)).trans (tall hs hl)
  have hp : 0 ≤ a := by
    unfold a
    linarith only [hs.1,mul_le_mul_of_nonneg_right
      (hs.2.trans (by linarith [Real.pi_lt_d2] : Real.pi ≤ 6)) hs.1.le]
  have he := Real.sum_le_exp_of_nonneg hp 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hv : Wall.scan expPoly 0 5 12 = true := by decide +kernel
  have hh := Wall.scan_ok hv (by decide) (by decide) (z := s-4/5)
    ⟨by linarith,by norm_num;linarith [hs.2,Real.pi_lt_d2]⟩
  have hx : Wall.val expPoly (s-4/5) =
      281250000000*(1+a+a^2/2+a^3/6+a^4/24-5/3*massPrice s) := by
    unfold a massPrice
    norm_num [expPoly,Wall.val]
    ring
  rw [hx,Int.cast_zero] at hh
  linarith only [hh,he,Real.exp_le_exp.mpr h]

theorem weight_long (hs : s ∈ Ioc 0 Real.pi) (hl : 4/5 ≤ s) :
    weight 2 (old s)*massPrice s ≤ 3/5 := by
  rw [weight_two,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm (Real.exp _)]
  exact long_exp hs hl

theorem weight_all (hs : s ∈ Ioc 0 Real.pi) : weight 2 (old s)*massPrice s ≤ 1 := by
  rcases le_or_gt s (4/5) with h|h
  · exact weight_short ⟨hs.1,h⟩
  exact (weight_long hs h.le).trans (by norm_num)

end
end VortexM2.Ceiling
