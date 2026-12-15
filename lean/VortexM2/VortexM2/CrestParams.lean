import VortexM2.CrestCheck
import VortexM2.RidgeNodes
import VortexM2.ShortLeaves

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

def f (i : ℕ) : ℝ := (i:ℝ)^3 / 128^3

theorem frac_ok (i : ℕ) : (frac i).Encloses (f i) := by
  rw [encloses_iff]
  unfold frac mkPoint f
  norm_num [BScale]
  constructor <;> linarith

theorem point_ok (h : mulSafeB piB (frac i) = true) : (point i).Encloses (node i) := by
  rw [show node i = Real.pi * f i by unfold node tick f; ring]
  exact encloses_mul_of_true piB_sound (frac_ok i) h

theorem arg_eq (i : ℕ) : centerArg (node i) = f i * (2-f i) := by
  rw [centerArg,centerA,show node i = Real.pi * f i by unfold node tick f; ring]
  field_simp
  ring

structure Params (i : ℕ) : Prop where
  height : (amp i).Encloses (centerA (node i))
  inner : (zi i).Encloses (centerZ (node i))
  basis : (zm i).Encloses (2*centerZ (node i)-1)

theorem params_ok (hi : 0 < i) (h : setup i = true) : Params i := by
  simp only [setup,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := h
  have ha : (arg i).Encloses (centerArg (node i)) := by
    rw [arg_eq]
    exact encloses_mul_of_true (frac_ok i) (encloses_sub_of_true encloses_twoB (frac_ok i) h1) h2
  have hl := encloses_evalLogScaled ha (yRed:=logBox i) (k:=shift i) h5
  have hz : (zi i).Encloses (centerZ (node i)) := by
    rw [centerZ,if_neg (node_pos hi).ne']
    exact encloses_invPos_of_true (encloses_sub_of_true encloses_one hl h6) h7
  refine ⟨?_,hz,encloses_sub_of_true (encloses_mul_of_true encloses_twoB hz h8) encloses_one h9⟩
  have he := encloses_divNat_of_true (encloses_mul_of_true piB_sound ha h3) h4
  rw [Nat.cast_ofNat,centerArg,show Real.pi * (2*centerA (node i) / Real.pi)/2 =
    centerA (node i) by field_simp] at he
  exact he

end
end VortexM2.Crest
