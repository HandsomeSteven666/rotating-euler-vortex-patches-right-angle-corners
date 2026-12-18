import VortexM2.UlmusRelation

open Filter Set
namespace VortexM2.Ulmus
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

open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}
open Acer (quotient denom phase)
def inner (m : ℕ) (F : ℝ → ℝ) (s : ℝ) : ℂ :=
  1+(↑(s/m:ℝ):ℂ)*Maple.vector m F s

def amplitude (m k : ℕ) (F : ℝ → ℝ) (s : ℝ) (n : ℕ) :=
  Clover.direction m k s^2*quotient m k F s^n

def powerSum (m : ℕ) (F : ℝ → ℝ) (s : ℝ) (n : ℕ) :=
  if m = 2 then amplitude m 1 F s n
  else amplitude m 1 F s n+amplitude m 2 F s n

theorem amplitude_eq (m k : ℕ) (F : ℝ → ℝ) (s : ℝ) (n : ℕ) :
    amplitude m k F s n = root m k^2*Acer.phase (s/m)*quotient m k F s^n := by
  rw [amplitude,Ash.direction_eq,mul_pow,Acer.phase]

theorem two_start (F : ℝ → ℝ) (s : ℝ) : powerSum 2 F s 0 = Acer.phase (s/2) := by
  simp [powerSum,amplitude_eq,Acer.two]

theorem two_step (hp : Profile 2 F M) (hs : range s) (n : ℕ) :
    (inner 2 F s+1)*powerSum 2 F s (n+1) = -powerSum 2 F s n := by
  have hh := (relation hp hs (show 1 ∈ Ico 1 2 by decide)).1
  change (conj (root 2 1)*inner 2 F s-1)*quotient 2 1 F s = 1 at hh
  rw [Acer.two,map_neg,map_one] at hh
  simp only [powerSum,if_true,amplitude,pow_succ (quotient 2 1 F s)]
  linear_combination -(Clover.direction 2 1 s^2*quotient 2 1 F s^n)*hh

def D₃ (a : ℂ) := a^2+a+1

theorem algebra {a r t q v : ℂ} (hr : r+t = -1) (hm : r*t = 1)
    (hq : (t*a-1)*q = 1) (hv : (r*a-1)*v = 1) :
    r^2+t^2 = -1 ∧ D₃ a*(r^2*q+t^2*v) = 2*a+1 ∧
    D₃ a*(q+v) = -(a+2) ∧ D₃ a*(q*v) = 1 := by
  have h₁ : r^2+t^2 = -1 := by linear_combination (r+t-1)*hr - 2*hm
  have h₂ : r^3+t^3 = 2 := by
    linear_combination (r^2-r*t+t^2)*hr - h₁ + hm
  have ha : D₃ a = (t*a-1)*(r*a-1) := by
    unfold D₃
    linear_combination a*hr-a^2*hm
  rw [ha]
  refine ⟨h₁,?_,?_,?_⟩
  · linear_combination r^2*(r*a-1)*hq + t^2*(t*a-1)*hv + a*h₂ - h₁
  · linear_combination (r*a-1)*hq + (t*a-1)*hv + a*hr
  rw [show (t*a-1)*(r*a-1)*(q*v) = ((t*a-1)*q)*((r*a-1)*v) by ring,hq,hv,mul_one]

theorem recurrence {a q v X Y : ℂ} (hu : D₃ a*(q+v) = -(a+2))
    (ht : D₃ a*(q*v) = 1) (n : ℕ) :
    D₃ a*(X*q^(n+2)+Y*v^(n+2)) =
      -(a+2)*(X*q^(n+1)+Y*v^(n+1))-(X*q^n+Y*v^n) := by
  rw [← hu,show X*q^n+Y*v^n = D₃ a*(q*v)*(X*q^n+Y*v^n) by rw [ht,one_mul]]
  simp only [pow_succ]
  ring

end
end VortexM2.Ulmus
