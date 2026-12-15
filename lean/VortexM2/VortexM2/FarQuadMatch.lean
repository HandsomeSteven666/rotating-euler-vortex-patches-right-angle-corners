import VortexM2.FarQuadFactor
import VortexM2.FarQuadLayer

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

theorem cancel (P Y D : ℂ) : core P Y D =
    -Complex.log (1+delta P Y D (-2)) - Complex.log (1+delta P Y D 2) -
      4*P*Y*D/(1+Y^2) := by
  unfold core rem delta alpha
  ring

theorem core_real (hu : 1 < u) (p y : ℝ) :
    core p y (u:ℂ)⁻¹ = (M2Tail.euclidean p u (u*y):ℂ) := by
  have hp := zero_lt_one.trans hu
  have ha := log_factor (v:= -1) hp (by norm_num) (by linarith only [hu]) p y
  have hb := log_factor (v:=1) hp (by norm_num) (by linarith only [hu]) p y
  rw [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,← sub_eq_add_neg] at ha
  rw [Complex.ofReal_one,mul_one] at hb
  rw [cancel,ha,hb,radial hp,M2Tail.euclidean]
  push_cast
  ring

theorem away (hh : Band h) (ht : t ∈ Icc (1:ℝ) 2) : 1 < h*t :=
  (by linarith only [hh.1] : 1 < h).trans_le (le_mul_of_one_le_right hh.pos.le ht.1)

def realLayer (A : Poly) (z h t ξ : ℝ) :=
  let P := Hol.source A
  let q := Flat.profile P z (h*t)
  h*(h*t)*q*M2Tail.euclidean (mellinQ P z) (h*t) (h*t*(ξ*q))

theorem layer_real (A : Poly) (hh : Band h) (ht : t ∈ Icc (1:ℝ) 2) (z ξ : ℝ) :
    layer A z h ξ t = (realLayer A z h t ξ:ℂ) := by
  rw [layer,Disk.q_real,source_real A hh ht,← Complex.ofReal_mul h t,
    ← Complex.ofReal_mul ξ,core_real (away hh ht)]
  unfold realLayer Hol.source
  push_cast
  rfl

end
end VortexM2.FarQuad
