import VortexM2.FlaxGrowth

open Filter Set
namespace VortexM2.Flax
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

open Stem (finish first poly)

def link (p q : Range) := (finish p.digits-first q.digits).natAbs ≤ 8

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false


theorem base : Juniper.check (-(3*2^109)) 0 (lift Larch.exp0) [finish band3.digits]
    120 1 = true := by decide +kernel

theorem box0 : Box band0 := by
  constructor <;> norm_num [lo,hi,tau,band0]
theorem rate0 : residual band0 = true := by decide +kernel
theorem short0 : Graded.unpack 49 band0.digits = lift band0.digits := by decide +kernel
theorem box1 : Box band1 := by
  constructor <;> norm_num [lo,hi,tau,band1]
theorem rate1 : residual band1 = true := by decide +kernel
theorem short1 : Graded.unpack 49 band1.digits = lift band1.digits := by decide +kernel
theorem box2 : Box band2 := by
  constructor <;> norm_num [lo,hi,tau,band2]
theorem rate2 : residual band2 = true := by decide +kernel
theorem short2 : Graded.unpack 49 band2.digits = lift band2.digits := by decide +kernel
theorem box3 : Box band3 := by
  constructor <;> norm_num [lo,hi,tau,band3]
theorem rate3 : residual band3 = true := by decide +kernel
theorem short3 : Graded.unpack 49 band3.digits = lift band3.digits := by decide +kernel

theorem end0 : hi band0 = lo band1 := by
  norm_num [hi,lo,tau,band0,band1]
theorem link0 : link band0 band1 := by unfold link;decide +kernel
theorem end1 : hi band1 = lo band2 := by
  norm_num [hi,lo,tau,band1,band2]
theorem link1 : link band1 band2 := by unfold link;decide +kernel
theorem end2 : hi band2 = lo band3 := by
  norm_num [hi,lo,tau,band2,band3]
theorem link2 : link band2 band3 := by unfold link;decide +kernel

theorem top : |(finish band3.digits:ℝ)/2^120-Real.exp (hi band3)| ≤ 9/2^80 := by
  have ht := Juniper.sound base (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1)
  have ha : Calyx.arg (-(3*2^109)) 0 0 = -3/8 := by norm_num [Calyx.arg]
  have hl : Calyx.value [finish band3.digits] 120 0 = (finish band3.digits:ℝ)/2^120 := by
    simp [Calyx.value,terms]
  rw [ha,hl,Int.cast_one,one_mul,abs_sub_comm] at ht
  have hh := Larch.step_error false (show -3/8 ∈ Icc (-1:ℝ) 1 by norm_num)
  rw [Larch.coeff,if_neg (by decide),Larch.step,show Larch.tau false (-3/8) = hi band3 by
    norm_num [Larch.tau,Larch.base,Alder.inner,hi,tau,band3]] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add ht hh).trans (by norm_num))

theorem join {p q : Range} (ha : hi p = lo q) (hl : link p q) (hg : Good q e) :
    |(finish p.digits:ℝ)/2^120-Real.exp (hi p)| ≤ 1/2^117+e := by
  have hh := hg (-1) (by norm_num)
  rw [Rowan.left_eq,step,← show hi p = tau q (-1) from ha] at hh
  exact (abs_sub_le _ _ _).trans (add_le_add (Stem.distance hl) hh)

theorem exp3 : Good band3 (9/2^80) := good box3 rate3 (by norm_num) top
theorem exp2 : Good band2 (10/2^80) :=
  good box2 rate2 (by norm_num) ((join end2 link2 exp3).trans (by norm_num))
theorem exp1 : Good band1 (11/2^80) :=
  good box1 rate1 (by norm_num) ((join end1 link1 exp2).trans (by norm_num))
theorem exp0 : Good band0 (12/2^80) :=
  good box0 rate0 (by norm_num) ((join end0 link0 exp1).trans (by norm_num))

end
end VortexM2.Flax
