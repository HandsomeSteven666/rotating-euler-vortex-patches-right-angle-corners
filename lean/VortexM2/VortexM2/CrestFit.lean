import VortexM2.CrestParams

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

variable {v : BInt} {n r : ℕ}

def Fits (x : ℝ) (n r : ℕ) := (n:ℝ)-r ≤ x ∧ x ≤ (n:ℝ)+r

theorem near_ok (hv : v.Encloses x) (h : near v n r = true) : Fits (P*x) n r := by
  simp only [near,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [encloses_iff] at hv
  have hl := Nat.cast_le (α:=ℝ) |>.mpr h.1
  have hu := Nat.cast_le (α:=ℝ) |>.mpr h.2
  simp only [Nat.cast_mul,Nat.cast_add] at hl hu
  constructor
  · apply le_of_mul_le_mul_right _ BScale_pos
    linarith only [hl,mul_le_mul_of_nonneg_right hv.1 pp.le]
  apply le_of_mul_le_mul_right _ BScale_pos
  linarith only [hu,mul_le_mul_of_nonneg_right hv.2 pp.le]

theorem trig_ok (h : trig i = true) : Fits (coord (node i)) (angle i) 100 := by
  simp only [trig,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  exact near_ok (encloses_sub_of_true encloses_one (encloses_cosB_of_range (point_ok a) b) c) d

theorem expo_ok (hv : v.Encloses y) (h : expo v n = true) :
    Fits (val y) n 300000000 := by
  simp only [expo,Bool.and_eq_true] at h
  exact near_ok (encloses_expB_of_range (encloses_neg_of_true hv h.1.1) h.1.2).1 h.2

end
end VortexM2.Crest
