import VortexM2.AshPhase

open Filter Set
namespace VortexM2.Ash
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Complex (I)
open Maple (scale)
open Lens (root)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def rate (e : ℝ) (D dD : ℂ) := dD+2*I*(e:ℂ)*D

def leading (k : ℕ) (e g : ℝ) (B T D dD : ℂ) :=
  let R := anchor k e B
  let A := B+(scale k e:ℂ)*T
  let L := (scale k e:ℂ)*R*((g:ℂ)+I)*D
  2*R-(ratio k e:ℂ)*A+(2*B+A)*L-A*B*rate e D dD

def trailing (k : ℕ) (e g : ℝ) (B T D C dC : ℂ) :=
  let R := anchor k e B
  let A := B+(scale k e:ℂ)*T
  let L := (scale k e:ℂ)*R*((g:ℂ)+I)*D
  (-T)*(R+1+A*L)-rate e C dC

theorem leading_eq {c : ℂ} (hc : c ≠ 0) (hr : (r:ℂ) = c*anchor k e B)
    (g : ℝ) (T D dD : ℂ) :
    Maple.coeff e (scale k e) r g c (c*B) (c*T) (D/c) ((dD-I*(e:ℂ)*D)/c) =
      c*leading k e g B T D dD := by
  have hh : (e:ℂ) = (scale k e:ℂ)*(ratio k e:ℂ) := by
    rw [← Complex.ofReal_mul,scale_eq]
  simp only [Maple.coeff,leading,rate,hr,anchor,hh]
  apply mul_right_cancel₀ hc
  rw [sub_mul,add_mul (_*_*_),mul_assoc _ (D/c) c,div_mul_cancel₀ _ hc,
    mul_assoc _ ((_ - _)/c) c,div_mul_cancel₀ _ hc]
  ring

theorem trailing_eq {c : ℂ} (hc : c ≠ 0) (hr : (r:ℂ) = c*anchor k e B)
    (g : ℝ) (T D C dC : ℂ) :
    Maple.rest (scale k e) r g c (c*B) (c*T) (D/c) (c^2*rate e C dC) =
      c^2*trailing k e g B T D C dC := by
  simp only [Maple.rest,trailing,hr]
  field_simp only [hc]
  ring

theorem direction_norm (m k : ℕ) (s : ℝ) : ‖Clover.direction m k s‖ = 1 :=
  polarUnit_norm _

theorem direction_ne (m k : ℕ) (s : ℝ) : Clover.direction m k s ≠ 0 :=
  norm_pos_iff.mp (by rw [direction_norm];exact zero_lt_one)

end
end VortexM2.Ash
