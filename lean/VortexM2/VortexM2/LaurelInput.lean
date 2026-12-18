import VortexM2.LaurelSteps

open Filter Set
namespace VortexM2.Laurel
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
variable {q w : State} {r₀ : Region}
def Xval (j : ℕ) (x : ℝ) : ℂ := if j = 7 then 1 else estimate j x
def Yval (j : ℕ) (x : ℝ) : ℂ := if j = 7 then estimate j x else 1

theorem norm_point (j : ℕ) (x : ℝ) : ‖(point j x:ℂ)‖ = point j x := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < point j x from Real.exp_pos _)]

theorem step_max (j : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) (hh : point j x ≤ 96) :
    ‖(point j x:ℂ)‖ ≤ (region j).step := by
  rw [norm_point,region]
  split
  · exact short (by assumption) hx
  split
  · exact (middle (by assumption) hx).trans (by norm_num [Region.step])
  exact hh

theorem low_factor (hj : j < 7) (hx : x ∈ Icc (-1:ℝ) 1) :
    Close (point j x) (Xval j x) (region j).factor (1/2^76) ∧
    Close 1 (Yval j x) 1 (1/2^76) := by
  rw [Xval,Yval,if_neg hj.ne,if_neg hj.ne]
  have hh : ‖(point j x:ℂ)-estimate j x‖ ≤ 1/2^76 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact low hj hx
  refine ⟨?_,by constructor <;> norm_num⟩
  rw [region,if_pos hj]
  split
  · exact Willow.close ((norm_point j x).le.trans (short (by assumption) hx)) hh
      (by norm_num [Region.factor])
  exact Willow.close ((norm_point j x).le.trans (middle hj hx)) hh
    (by norm_num [Region.factor])

theorem high_factor (hx : x ∈ Icc (-1:ℝ) 1) :
    Close 1 (Xval 7 x) (region 7).factor (1/2^76) ∧
    Close (↑((point 7 x)⁻¹:ℝ)) (Yval 7 x) 1 (1/2^76) := by
  rw [Xval,Yval,if_pos rfl,if_pos rfl,seven,← Real.exp_neg]
  refine ⟨by constructor <;> norm_num [region,Region.factor],Willow.close (α:=1/2) ?_ ?_
    (by norm_num)⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [(Rowan.box hx).1,Real.add_one_le_exp (Rowan.inner x)]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact (Rowan.decay_error hx).trans (by norm_num)

end
end VortexM2.Laurel
