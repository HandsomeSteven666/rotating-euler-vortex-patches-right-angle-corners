import VortexM2.RimLast

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem wHigh : weight 4 high ∈ Icc (29/50) (3/5) := by
  rw [weight,show -(2/((4:ℕ):ℝ))*high = -(8/15) by norm_num [high],Real.exp_neg,← one_div,
    mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [exp6.1,exp6.2]

theorem wRoof : weight 4 roof ∈ Icc (3/10) (31/100) := by
  rw [weight,show -(2/((4:ℕ):ℝ))*roof = -(6/5) by norm_num [roof],Real.exp_neg,← one_div,
    mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [bexp.1,bexp.2]

theorem wLine (hy : y ∈ Icc high roof) :
    weight 4 y ≤ 31/100+11/50*(roof-y) := by
  let t := 3/4*(roof-y)
  have hp : 0 ≤ t := mul_nonneg (by norm_num) (sub_nonneg.mpr hy.2)
  have hq : 0 ≤ 1-t := by
    have h := hy.1
    unfold t roof
    unfold high at h
    linarith
  have hc := convexOn_exp.2 (mem_univ (-(2/((4:ℕ):ℝ))*roof))
    (mem_univ (-(2/((4:ℕ):ℝ))*high)) hq hp (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1-t)* (-(2/((4:ℕ):ℝ))*roof) + t * (-(2/((4:ℕ):ℝ))*high) = -(2/((4:ℕ):ℝ))*y by
      unfold t roof high;ring] at hc
  apply hc.trans
  have h := add_le_add (mul_le_mul_of_nonneg_left wRoof.2 hq) (mul_le_mul_of_nonneg_left wHigh.2 hp)
  change (1-t)*weight 4 roof + t*weight 4 high ≤ _
  unfold t at *
  linarith only [h,hp]

theorem xlog (hx : 0 < x) : -(2/5) ≤ x*Real.log x := by
  have h := Arch.log_line (Real.exp_pos (-1)) hx
  rw [Real.log_exp] at h
  have hl : Real.exp (-1) ≤ 2/5 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_gt_d9]
  linarith only [h,hl]

def loss (y : ℝ) := 21/50 - 31/50*Real.log (roof-y)

theorem loss_pos (hy : high ≤ y) (h : y < roof) : 0 ≤ loss y := by
  have hx := Real.log_le_sub_one_of_pos (sub_pos.mpr h)
  unfold loss
  unfold roof at *
  unfold high at hy
  linarith

theorem wLoss (hy : high ≤ y) (h : y < roof) :
    weight 4 y * (2/5-2*Real.log (roof-y)) ≤ loss y := by
  have ha := wRoof.1.trans (Vertical.wanti (by decide : 1 ≤ 4) h.le)
  have hb := (Vertical.wanti (by decide : 1 ≤ 4) hy).trans wHigh.2
  have hx := sub_pos.mpr h
  unfold loss
  rcases le_total (Real.log (roof-y)) 0 with hz|hz
  · linarith only [mul_le_mul_of_nonpos_right (wLine ⟨hy,h.le⟩) hz,xlog hx,hb]
  have hq : Real.log (roof-y) ≤ 1/3 := by
    have hh := Real.log_le_sub_one_of_pos hx
    unfold roof at *
    unfold high at hy
    linarith
  linarith only [mul_le_mul_of_nonneg_right ha hz,hb,hq]

end
end VortexM2.Rim
