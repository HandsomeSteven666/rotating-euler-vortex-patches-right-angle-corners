import VortexM2.FlowPrice

open Set MeasureTheory Filter
namespace VortexM2.Flow
open Sector Band
noncomputable section
variable {m : ℕ} {D H s x y z a b J T : ℝ}

variable {q : ℚ} {j : ℕ} {r : Slot}

theorem z_ok (hs : s ∈ Ioc 0 Real.pi) (ha : centerArg s = (arg q:ℝ))
    (hz : zOK q j = true) :
    centerZ s ∈ Icc (leftZ j:ℝ) (rightZ j:ℝ) := by
  simp only [zOK,decide_eq_true_eq] at hz
  obtain ⟨hl,hu,a1,a2,b1,b2,he,hh⟩ := hz
  have hp : 0 < (arg q:ℝ) := ha ▸ centerArg_pos hs.1 hs.2
  have h0 : (arg q:ℝ) ≤ 1 := by
    rw [← ha,centerArg,div_le_iff₀ Real.pi_pos,centerA]
    have he : 2*(s*(1-s/(2*Real.pi))) ≤ 1*Real.pi := by
      field_simp
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s-Real.pi)]
    exact he
  have hx := sub_pos.mpr (show Real.log (arg q:ℝ) < 1 from
    (Real.log_nonpos hp.le h0).trans_lt zero_lt_one)
  have hL : 0 < (leftZ j:ℝ) := by exact_mod_cast hl
  have hU : 0 < (rightZ j:ℝ) := by exact_mod_cast hu
  constructor
  · have he' := (Rat.cast_le (K := ℝ)).mpr he
    rw [Rat.cast_mul,Rat.cast_one] at he'
    have he0 := he'.trans (mul_le_mul_of_nonneg_left (Panels.sound a1 a2).1 hp.le)
    have he1 := (Real.one_le_exp_iff).mp (show
        1 ≤ Real.exp (Real.log (arg q:ℝ)+((1/leftZ j-1:ℚ):ℝ)) by
      rw [Real.exp_add,Real.exp_log hp]; exact he0)
    push_cast at he1
    rw [centerZ,if_neg hs.1.ne',ha,← one_div,le_div_iff₀ hx,mul_comm,← le_div_iff₀ hL]
    linarith only [he1]
  rcases hh with h|h
  · rw [h,Rat.cast_one]; exact (centerZ_range hs.1 hs.2).2
  have he' := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_mul,Rat.cast_one] at he'
  have he0 := (mul_le_mul_of_nonneg_left (Panels.sound b1 b2).2 hp.le).trans he'
  have he1 := (Real.exp_le_one_iff).mp (show
      Real.exp (Real.log (arg q:ℝ)+((1/rightZ j-1:ℚ):ℝ)) ≤ 1 by
    rw [Real.exp_add,Real.exp_log hp]; exact he0)
  push_cast at he1
  rw [centerZ,if_neg hs.1.ne',ha,← one_div,div_le_iff₀ hx,mul_comm,← div_le_iff₀ hU]
  linarith only [he1]

theorem p_ok (hz : centerZ s ∈ Icc (leftZ r.z:ℝ) (rightZ r.z:ℝ)) (h : pOK m r = true) :
    Wall.P (Wall.config m).high (centerZ s) ≤ (high r.p:ℝ) := by
  unfold leftZ rightZ at hz
  push_cast at hz
  have he := Wall.test_ok h (by decide) (z := centerZ s) (by norm_num at hz ⊢; exact hz)
  rw [Wall.mul_val] at he
  unfold Wall.P high
  push_cast at he ⊢
  rw [div_le_iff₀ Wall.pos_unit]
  norm_num [Wall.unit] at he ⊢
  linarith

def posX (q : ℚ) := Real.pi * (q:ℝ)
theorem phase (hq : (q:ℝ) ∈ Ioc 0 1) : posX q ∈ Ioc 0 Real.pi :=
  ⟨mul_pos Real.pi_pos hq.1,mul_le_of_le_one_right Real.pi_pos.le hq.2⟩

theorem wall_ok (hq : (q:ℝ) ∈ Ioc 0 1) (hz : zOK q r.z = true)
    (hp : pOK m r = true) : Cell.top m (posX q) ≤ (liftH q r.p:ℝ) := by
  have hs := phase hq
  have hd : posX q ∈ Icc 0 Real.pi := ⟨hs.1.le,hs.2⟩
  have ha : centerArg (posX q) = (arg q:ℝ) := by
    unfold centerArg centerA posX arg
    push_cast
    field_simp
    ring
  have he := p_ok (z_ok hs ha hz) hp
  have hb : 0 ≤ centerA (posX q) := by linarith [(Wall.qrange hd).1,hs.1]
  have hc : centerA (posX q) ≤ 31416/10000*(arg q:ℝ)/2 := by
    have hx : 0 < (arg q:ℝ) := ha ▸ centerArg_pos hs.1 hs.2
    rw [centerArg,div_eq_iff Real.pi_pos.ne'] at ha
    linarith only [ha,mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_lt_d4] : Real.pi ≤ 31416/10000) hx.le]
  rw [Cell.top,Wall.evalU _ hd,Wall.base,Wall.bump,liftH]
  push_cast
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left he hb).trans
    apply mul_le_mul_of_nonneg_right hc
    unfold high
    positivity
  apply le_min
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_lt_d4] : Real.pi ≤ 31416/10000) hq.1.le)
  exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 5)).trans
    (by linarith [(Wall.bounds m).range.2])
#print axioms wall_ok

end
end VortexM2.Flow
