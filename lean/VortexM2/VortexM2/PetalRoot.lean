import VortexM2.PetalReverse

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def wr (m j : ℕ) : ℤ := if j = 0 then 2^121 else if m = 2 then -(2^121) else -(2^120)
def wi (m j : ℕ) : ℤ := if j = 0 ∨ m = 2 then 0 else
  if j = 1 then 2*Stem.sineCode else -(2*Stem.sineCode)

def anchor (m j : ℕ) : ℂ := ⟨(wr m j:ℝ)/2^121,(wi m j:ℝ)/2^121⟩

theorem zero (m : ℕ) : anchor m 0 = 1 := by
  apply Complex.ext <;> norm_num [anchor,wr,wi]

theorem root_zero (m : ℕ) : Lens.root m 0 = 1 := by
  rw [Lens.root_eq]
  apply Complex.ext <;> simp [polarUnit,Orbit.angle]

theorem anchor_close (hm : m ∈ Icc 2 3) (hj : j < m) :
    ‖anchor m j-Lens.root m j‖ ≤ 1/2^120 := by
  by_cases he : j = 0
  · rw [he,zero,root_zero,sub_self,norm_zero]
    norm_num
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Lens.root_eq]
  simp only [anchor,Complex.sub_re,Complex.sub_im,polarUnit,Orbit.angle,add_zero]
  obtain ⟨hl,hu⟩ := hm
  have hp : 1 ≤ j := by omega
  interval_cases m <;> interval_cases j
  · norm_num [wr,wi,show 2*Real.pi*↑(1:ℕ)/↑(2:ℕ) = Real.pi by push_cast;ring]
  · rw [show 2*Real.pi*↑(1:ℕ)/↑(3:ℕ) = Real.pi-Real.pi/3 by push_cast;ring,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
    simp [wr,wi]
    norm_num
    convert Stem.root3 using 2
    congr 1
    ring
    norm_num
  · rw [show 2*Real.pi*↑(2:ℕ)/↑(3:ℕ) = Real.pi/3+Real.pi by push_cast;ring,
      Real.cos_add_pi,Real.sin_add_pi,Real.cos_pi_div_three,Real.sin_pi_div_three]
    simp [wr,wi]
    norm_num
    rw [← abs_neg]
    convert Stem.root3 using 2
    ring
    norm_num

def anchorCode (m j : ℕ) : Pair := ⟨scalar (wr m j),scalar (wi m j)⟩

theorem anchor_ok (m j : ℕ) : Represents (anchorCode m j) (2^121) (fun _ => anchor m j) := by
  constructor
  · apply (scalar_ok _ _).congr
    intro x
    rw [anchor]
    ring
  · apply (scalar_ok _ _).congr
    intro x
    rw [anchor]
    ring

end
end VortexM2.Petal
