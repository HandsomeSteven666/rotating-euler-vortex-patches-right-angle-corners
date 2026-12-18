import VortexM2.RowanSurface

open Filter Set
namespace VortexM2.Rowan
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

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
open Stem (first poly code)

def coord (t : ℝ) := (16*t-53)/21
def step (x : ℝ) := Real.exp (inner x)
def inv (x : ℝ) := poly digits x

theorem box (hx : x ∈ Icc (-1:ℝ) 1) : inner x ∈ Icc (2:ℝ) (37/8) := by
  unfold inner
  constructor <;> linarith only [hx.1,hx.2]

theorem inverse (t : ℝ) : inner (coord t) = t := by rw [inner,coord];ring
theorem coordinate (x : ℝ) : coord (inner x) = x := by rw [inner,coord];ring

theorem inside (ht : t ∈ Icc (2:ℝ) (37/8)) : coord t ∈ Icc (-1:ℝ) 1 := by
  rw [coord]
  constructor <;> linarith only [ht.1,ht.2]

def gradY (x : ℝ) := (terms 0 (lift digits)).derivative.eval x * (16/21)/2^120

def residual (w : ℕ) :=
  Block.test field 129 (2^18) (Block.plus field
    ((Frond.derivBlock field 64 (lift w)).scale 32) ((code w).scale 21))

set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000

theorem valid : residual digits = true := by decide +kernel
theorem link : (first digits*2^120-(first Larch.exp0)^2).natAbs ≤ 2^126 := by decide +kernel
theorem short : Graded.unpack 29 digits = lift digits := by decide +kernel

theorem motion (hx : x ∈ Icc (-1:ℝ) 1) : |gradY x+inv x| ≤ 1/2^98 := by
  have h := ((Frond.exact_deriv (k:=field) (D:=64) (by decide)
    (Frond.length 65 digits)).scale 32).plus ((Stem.code_ok digits).scale 21)
  have hh := h.bound valid hx
  push_cast at hh
  rw [abs_le] at hh
  rw [abs_le,gradY,inv,poly,lift]
  unfold poly lift at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem left_eq (w : ℕ) : poly w (-1) = (first w:ℝ)/2^120 := by
  rw [poly,Sap.ends_left,Nat.cast_zero,Polynomial.Chebyshev.T_zero,Polynomial.eval_one,one_mul]
  rfl

theorem bottom : |inv (-1)-Real.exp (-2)| ≤ 1/2^96 := by
  have he := Larch.step_error false (show (-1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  rw [Larch.coeff,if_neg (by decide),Larch.step,show Larch.tau false (-1) = -1 by
    norm_num [Larch.tau,Larch.base,Alder.inner]] at he
  have h₂ : |poly Larch.exp0 (-1)+Real.exp (-1)| ≤ 3 := by
    have h := abs_le.mp he
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,Real.exp_pos (-1),
      Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)]
  have hm := mul_le_mul he h₂ (abs_nonneg _) (by norm_num)
  rw [← abs_mul,show ∀ a b : ℝ, (a-b)*(a+b) = a^2-b^2 by intros;ring,
    show (Real.exp (-1))^2 = Real.exp (-2) by
      rw [sq,← Real.exp_add];norm_num] at hm
  have hh : |(first digits:ℝ)*2^120-(first Larch.exp0:ℝ)^2| ≤ 2^126 := by
    exact_mod_cast (show |first digits*2^120-(first Larch.exp0)^2| ≤ 2^126 by
      rw [← Int.natCast_natAbs];exact_mod_cast link)
  rw [inv,left_eq,abs_le]
  rw [left_eq,abs_le] at hm
  rw [abs_le] at hh
  constructor <;> linarith only [hm.1,hm.2,hh.1,hh.2]

theorem decay_error (hx : x ∈ Icc (-1:ℝ) 1) :
    |inv x-Real.exp (-inner x)| ≤ 1/2^96 := by
  have hf (t : ℝ) : HasDerivAt (fun s => inv (coord s)) (gradY (coord t)) t := by
    have hd : HasDerivAt coord (16/21) t := by
      simpa using ((((hasDerivAt_id' t).const_mul 16).sub_const 53).div_const 21)
    exact (((terms 0 (lift digits)).hasDerivAt _).comp t hd).div_const _
  have hi : |inv (coord 2)-1*Real.exp (-2)| ≤ 1/2^96 := by
    rw [one_mul,show coord 2 = -1 by norm_num [coord]];exact bottom
  have hh := Stem.compare hf (box hx).1 hi (fun u hu => (motion (inside
    ⟨hu.1,hu.2.trans (box hx).2⟩)).trans (by norm_num))
  rw [coordinate,one_mul] at hh
  exact hh

end
end VortexM2.Rowan
