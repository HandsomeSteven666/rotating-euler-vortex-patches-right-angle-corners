import VortexM2.SixBack

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

variable {f g : ℝ → ℝ}

structure Rule (z : ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  int : IntervalIntegrable (weighted f) volume 0 z
  sum : (∫ y in (0:ℝ)..z, weighted f y) = a

theorem Rule.add (i : Rule z f a) (j : Rule z g b) :
    Rule z (fun y => f y + g y) (a+b) := by
  have h : weighted (fun y => f y + g y) = fun y => weighted f y + weighted g y := by
    funext y; exact mul_add _ _ _
  constructor
  · rw [h]
    exact i.int.add j.int
  rw [h,intervalIntegral.integral_add i.int j.int,i.sum,j.sum]

theorem Rule.sub (i : Rule z f a) (j : Rule z g b) :
    Rule z (fun y => f y - g y) (a-b) := by
  have h : weighted (fun y => f y - g y) = fun y => weighted f y - weighted g y := by
    funext y; exact mul_sub _ _ _
  constructor
  · rw [h]
    exact i.int.sub j.int
  rw [h,intervalIntegral.integral_sub i.int j.int,i.sum,j.sum]

theorem Rule.scale (i : Rule z f a) (k : ℝ) :
    Rule z (fun y => k * f y) (k*a) := by
  have h : weighted (fun y => k * f y) = fun y => k * weighted f y := by
    funext y; exact mul_left_comm _ _ _
  constructor
  · rw [h]
    exact i.int.const_mul _
  rw [h,intervalIntegral.integral_const_mul,i.sum]

theorem Positive.rule (h : Positive f) (z : ℝ) : Rule z f (area f z) := ⟨h.wi _ _,rfl⟩

theorem calm_rule (z : ℝ) : Rule z calm (area calm z) := ⟨calm_int _ _,rfl⟩

theorem zero_rule (z : ℝ) : Rule z (fun _ => 0) 0 := by
  have h : weighted (fun _ => 0) = fun _ => 0 := by funext; simp [weighted]
  constructor <;> rw [h]
  · exact continuous_const.intervalIntegrable _ _
  exact intervalIntegral.integral_zero

theorem mid_rule (z c : ℝ) :
    Rule z (fun y => midSum c (calm y) (mark y) (wave y))
      (midSum c (area calm z) (area mark z) (area wave z)) :=
  ((calm_rule z).sub ((mark_ok.rule z).scale (1+c))).sub ((wave_ok.rule z).scale (c^2))

theorem end_rule (hz : z ∈ Icc 0 roof) (k x : ℝ) :
    Rule z (fun y => endSum k x (price true y) (calm y) (crest y) (mark y) (wave y) (bend y))
      (endSum k x (cost true z) (area calm z) (area crest z) (area mark z)
        (area wave z) (area bend z)) := by
  have ha : Rule z (price true) (cost true z) := ⟨(parts (full true).1 hz).1,rfl⟩
  have hb := (ha.scale (x^2)).add ((calm_rule z).scale (1-x^2))
  have hc := hb.add ((crest_ok.rule z).scale (x*(1-x)))
  have hd := hc.sub ((mark_ok.rule z).scale (1-x))
  exact (hd.add ((wave_ok.rule z).scale (k*x))).sub ((bend_ok.rule z).scale (3/10*Q k x))

end
end VortexM2.Six
