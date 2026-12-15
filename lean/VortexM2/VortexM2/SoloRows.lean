import VortexM2.SoloCancel

open Set MeasureTheory
namespace VortexM2.Solo
open Rank Scalar Low
noncomputable section
variable {d s : ℝ}

def Bound : Prop := ∀ d ∈ Ioc 0 Real.pi,
  (∫ s, |defect d s| ∂phaseMeasure) ≤ |d * B d| * (17/20)

theorem error_bound (e : Low.e3) (h : Bound) : Mass (correction.error R) (17/20) := by
  intro x
  rcases x.2.1.eq_or_lt with hz|hp
  · have hx : x = zeroPhase := Subtype.ext hz.symm
    rw [hx]
    norm_num [error_zero]
  have hx : (x:ℝ) ∈ Ioc 0 Real.pi := ⟨hp,x.2.2⟩
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (dne e hx))
  rw [← integral_const_mul]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h x hx)
  filter_upwards [error_eq e x hp] with s hs
  rw [← hs,abs_mul (-(x.val * B x)),abs_neg]

abbrev Center := LongArc.Exterior 3 c3 (88/1000) (24/100000000000)

theorem rows (hc : Center) (hs : Size) (hz : Bound) : Rank.ThreeRows :=
  ⟨hc,7/2,17/20,by norm_num,by norm_num,1,correction,size_bound hs,
    error_bound (thirdCenter hc) hz⟩

theorem three (hc : Center) (hs : Size) (hz : Bound) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 3 G Ω :=
  Rank.three (rows hc hs hz).full

#print axioms three

end
end VortexM2.Solo
