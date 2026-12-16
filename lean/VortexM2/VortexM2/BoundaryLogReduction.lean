import VortexM2.BoundaryLogIntegral

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {P : ℝ → ℝ} {n : ℕ} {ε η L : ℝ}

def CutBands (m n : ℕ) (F : ℝ → ℝ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ u ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*u
    |approximation m n F (Limit.angle L)| ≤ η*(4*Real.pi*L)

theorem expense (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hl : 1 ≤ L)
    (hb : price m n ≤ 12*(ε-η)) :
    |Primitive.total m F (Limit.angle L)-approximation m n F (Limit.angle L)| ≤
      (ε-η)*(4*Real.pi*L) := by
  have h := (integral_bound hm hf (Limit.angle_phase hl) n).2
  have he : Real.log (Real.pi/Limit.angle L) = L-1 := by
    rw [Limit.angle,Real.log_div Real.pi_pos.ne' (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [he] at h
  have hp : 0 ≤ price m n := by unfold price;positivity
  have ha : 0 ≤ ε-η := by linarith only [hp,hb]
  refine h.trans ((mul_le_mul (le_refl (price m n)) (sub_le_self L zero_le_one)
    (sub_nonneg.mpr hl) hp).trans ?_)
  have ht := mul_le_mul_of_nonneg_left Real.pi_gt_three.le ha
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht,hb]) (by linarith only [hl])

theorem reduce (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hb : price m n ≤ 12*(ε-η))
    (h : CutBands m n F η) : Primitive.Bands m F ε := by
  intro i u hu
  have he := expense hm hf (Limit.angle_ge i.val hu) hb
  have hu' := h i u hu
  dsimp only at hu' ⊢
  have hh := abs_add_le (Primitive.total m F (Limit.angle (2^i.val*u))-
    approximation m n F (Limit.angle (2^i.val*u))) (approximation m n F (Limit.angle (2^i.val*u)))
  rw [sub_add_cancel] at hh
  exact hh.trans ((add_le_add he hu').trans_eq (by ring))

theorem two (h : CutBands 2 29 initialNewtonProfile (239/1000000000000000)) :
    Primitive.Bands 2 initialNewtonProfile residualCap :=
  reduce le_rfl Bridge.frame2 (by norm_num [price,residualCap]) h

theorem three (h : CutBands 3 24 Solo.F (239/1000000000000)) :
    Primitive.Bands 3 Solo.F (24/100000000000) :=
  reduce (by decide) Bridge.frame3 (by norm_num [price]) h

end
end VortexM2.BoundaryLog
