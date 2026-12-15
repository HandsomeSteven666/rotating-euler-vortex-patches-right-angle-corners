import VortexM2.ArchBase

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

def Pair (p q : ℝ → ℝ) : Prop :=
  ∀ x, ∃ v, HasDerivAt p v x ∧ p x/4+x*v = q x

def discounted (q : ℝ → ℝ) (y : ℝ) := weight 8 y * q (Real.exp (-y))

theorem anti_deriv {p q : ℝ → ℝ} (hp : Pair p q) (y : ℝ) :
    HasDerivAt (fun z => -discounted p z) (discounted q y) y := by
  obtain ⟨v,hv,he⟩ := hp (Real.exp (-y))
  have h := ((dw 8 y).mul (hv.comp y (hasDerivAt_id' y).neg.exp)).neg
  unfold discounted
  convert h using 1
  rw [← he]
  simp only [Function.comp_apply]
  push_cast
  ring

theorem pay {p q : ℝ → ℝ} (hp : Pair p q) (hq : Continuous q) (x : ℝ) :
    IntervalIntegrable (discounted q) volume 0 x ∧
    (∫ y in (0:ℝ)..x, discounted q y) = p 1-discounted p x := by
  have h : Continuous (discounted q) := (weight_cont 8).mul
    (hq.comp (Real.continuous_exp.comp continuous_id'.neg))
  have i := h.intervalIntegrable (μ := volume) 0 x
  refine ⟨i,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => anti_deriv hp z) i,
    show discounted p 0 = p 1 by simp [discounted,weight]]
  ring

theorem w8 (y : ℝ) : weight 8 y = Real.exp (-(y/4)) := by
  rw [weight]
  push_cast
  congr 1
  ring

theorem end_weights : Real.exp (-roof) ≤ 1/90 ∧ weight 8 roof ≤ 13/40 := by
  constructor
  · rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num),
      show roof = (4:ℕ)*(9/8:ℝ) by norm_num [roof],Real.exp_nat_mul]
    linarith only [pow_le_pow_left₀ (by norm_num) e9.1 4]
  rw [w8,show roof/4 = 9/8 by norm_num [roof]]
  linarith only [drop.2]

end
end VortexM2.Arch
