import VortexM2.GinkgoInputs

open Set hiding prod
namespace VortexM2.Ginkgo
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

def pair (m j : ℕ) (p : Bool) (A B : Code j) :=
  (A.real (axis j)).plus ((shift m j p).times B)

def firstMul (m j : ℕ) (p : Bool) :=
  let v := Myrtle.data m j
  pair m j p (((input j v.vg).scale 3).sub (input j v.vu).rot)
    ((input j v.g).sub (input j v.u).rot)

def motion (m j : ℕ) (p : Bool) :=
  let v := Myrtle.data m j
  pair m j p (input j v.sq) (input j v.v)

def secondMul (m j : ℕ) (p : Bool) :=
  let v := Myrtle.data m j
  pair m j p (input j v.vg) (input j v.g)

def core (m j : ℕ) := (two j).plus (input j (Myrtle.data m j).u)
def start (m j : ℕ) (p : Bool) :=
  ((core m j).lift 110).sub ((fixed m j p).real (angle m j))

def change (j : ℕ) (p : Pair) :=
  ((rate j p).scale 32).sub ((packed j p).scale (if j = 7 then weight j else 0))

def last (m j : ℕ) (p : Pair) :=
  let z := packed j p
  let sum := ((z.scale (weight j)).plus ((rate j p).scale 32)).lift 112
  sum.plus (((realOnly j (Myrtle.data m j).e).rot.times z).scale (weight j))

def first (m j : ℕ) (p : Bool) (c : Tile) :=
  let z := ((start m j p).lift (score j-222)).plus ((firstMul m j p).times (packed j c.d))
  (z.scale (weight j)).sub ((motion m j p).times (change j c.d))

def second (m j : ℕ) (p : Bool) (c : Tile) :=
  let z := ((core m j).lift (score j-112)).plus ((secondMul m j p).times (packed j c.d))
  (z.scale (weight j)).sub ((last m j c.h).lift (score j-208))

theorem pair_ok {A B : Code j} {f g : ℝ → ℝ → ℂ}
    (m : ℕ) (p : Bool) (ha : Rep A 112 f) (hb : Rep B 112 g) :
    Rep (pair m j p A B) (bumpSize j+112)
      (fun x y => Laurel.Xval j x*f x y+Laurel.Yval j x*Laurel.turn m p y*g x y) :=
  (axis_ok ha).plus ((shift_ok m j p).times hb)

def value (m j : ℕ) := (Myrtle.data m j).val

theorem firstMul_ok (m j : ℕ) (p : Bool) :
    Rep (firstMul m j p) (bumpSize j+112) (fun x y =>
      let v := value m j x y
      Laurel.Xval j x*(3*v.vg-2*Complex.I*v.vu) +
        Laurel.Yval j x*Laurel.turn m p y*(v.g-2*Complex.I*v.u)) := by
  let v := Myrtle.data m j
  have hh := (input_ok j v.vg).scale 3
  rw [Int.cast_ofNat] at hh
  exact pair_ok m p (hh.sub (input_ok j v.vu).rot) ((input_ok j v.g).sub (input_ok j v.u).rot)

theorem motion_ok (m j : ℕ) (p : Bool) :
    Rep (motion m j p) (bumpSize j+112) (fun x y =>
      let v := value m j x y
      Laurel.Xval j x*v.sq+Laurel.Yval j x*Laurel.turn m p y*v.v) :=
  pair_ok m p (input_ok j (Myrtle.data m j).sq) (input_ok j (Myrtle.data m j).v)

theorem secondMul_ok (m j : ℕ) (p : Bool) :
    Rep (secondMul m j p) (bumpSize j+112) (fun x y =>
      let v := value m j x y
      Laurel.Xval j x*v.vg+Laurel.Yval j x*Laurel.turn m p y*v.g) :=
  pair_ok m p (input_ok j (Myrtle.data m j).vg) (input_ok j (Myrtle.data m j).g)

end
end VortexM2.Ginkgo
