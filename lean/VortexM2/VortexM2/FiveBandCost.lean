import VortexM2.FiveError

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

variable {L : ℝ}

structure Inputs (l u L p q : ℝ) : Prop where
  low : Side l u level
  high : Side l u roof
  cost : mass l u liftCost ≤ L
  flux : p ≤ mass l u (kernelU Real.pi)
  grad : q ≤ mass l u tilt

def cost (l u L p q x z : ℝ) :=
  base L p q z + trunc l u roof 0 z - trunc l u level x z

theorem mass_le (hb : Inputs l u L p q) (hz : 0 ≤ z) (x : ℝ) :
    mass l u (slabCost x z) ≤ cost l u L p q x z + 2*err z := by
  have ha := abs_le.mp (cut_error hb.high hz 0)
  have hc := abs_le.mp (cut_error hb.low hz x)
  have he := mul_le_mul_of_nonneg_left hb.grad (sub_nonneg.mpr (Real.sin_le hz))
  have hv := mul_le_mul_of_nonneg_left hb.flux hz
  have hl := mul_le_mul_of_nonneg_left hb.cost hz
  rw [slab_total,cost,base,base]
  unfold delta
  linarith only [ha.2,hc.1,he,hv,hl]

theorem box_le (hb : Inputs l u L p q) (d : ℝ) (ha : a ≤ Real.pi)
    (hi : IntervalIntegrable (row d a) volume l u)
    (hc : ∀ y ∈ Ioo l u, y ≠ level ∧ y < roof) :
    box d a l u ≤ 2*(cost l u L p q (Real.pi-d) (Real.pi-a) + 2*err (Real.pi-a)) := by
  have hj := mass_int (slab_cont (Real.pi-d) (Real.pi-a)) l u
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hb.low.2.1 hi (hj.const_mul 2)
    (fun y hy => row_le d ha (hb.low.1.trans_lt hy.1) (hc _ hy).1.symm (hc _ hy).2.ne')
  rw [intervalIntegral.integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (mass_le hb (sub_nonneg.mpr ha) _) two_pos.le)

abbrev p₀ : ℝ := 1102/1000
abbrev p₁ : ℝ := 1384/1000
abbrev q₀ : ℝ := 90/1000
abbrev q₁ : ℝ := 126/1000
abbrev rise : ℝ := 1255/1000

def score (x z : ℝ) := cost 0 level 0 p₀ q₀ x x + cost level roof rise p₁ q₁ x z

def ScoreBound : Prop := ∀ x ∈ Icc 0 Real.pi, ∀ z ∈ Icc 0 x, score x z + 4*err x ≤ 0

theorem boxes_of_score (hl : Inputs 0 level 0 p₀ q₀) (hu : Inputs level roof rise p₁ q₁)
    (h : ScoreBound) : Rectangles := by
  intro d hd r hr
  have hp : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2.le⟩
  have hx : r ∈ Icc 0 Real.pi := ⟨hp.1.trans hr.1,hr.2⟩
  have ha := box_le hl d hp.2 (row_int hp hp inside.1.le)
    (fun y hy => ⟨hy.2.ne,hy.2.trans inside.2⟩)
  have hb := box_le hu d hr.2 (box_int hp hx)
    (fun y hy => ⟨hy.1.ne',hy.2⟩)
  have hz := sub_le_sub_left hr.1 Real.pi
  have hs := h (Real.pi-d) ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
    (Real.pi-r) ⟨sub_nonneg.mpr hr.2,hz⟩
  rw [score] at hs
  linarith only [ha,hb,hs,err_mono hz]

end
end VortexM2.Five
