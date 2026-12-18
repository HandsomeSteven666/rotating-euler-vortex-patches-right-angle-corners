import VortexM2.GinkgoCombine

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

def velocity (j : ℕ) (p : Pair) (x y : ℝ) := (16:ℂ)/(weight j:ℂ)*p.grad x y

theorem nonzero (j : ℕ) : (weight j:ℂ) ≠ 0 := by
  have h : 0 < ((weight j):ℝ) := Laurel.pos j
  exact_mod_cast (show weight j ≠ 0 by exact_mod_cast h.ne')

theorem core_ok (m j : ℕ) :
    Rep (core m j) 112 (fun x y => 2+(value m j x y).u) :=
  (two_ok j).plus (input_ok j (Myrtle.data m j).u)

theorem start_ok (m j : ℕ) (p : Bool) :
    Rep (start m j p) 222 (fun x y => 2+(value m j x y).u-
      (Laurel.theta m y:ℂ)*Laurel.turn m p y) := by
  have hc := offset_ok j (Laurel.column m).e
  have h : Rep ((fixed m j p).real (angle m j)) 222
      (fun x y => (Laurel.theta m y:ℂ)*Laurel.turn m p y) := by
    constructor
    · apply (hc.times (fixed_ok m j p).re).congr
      intro x y
      rw [Complex.re_ofReal_mul,Laurel.theta]
      ring
    apply (hc.times (fixed_ok m j p).im).congr
    intro x y
    rw [Complex.im_ofReal_mul,Laurel.theta]
    ring
  exact ((core_ok m j).raise 110).sub h

theorem rate32_ok (j : ℕ) (p : Pair) :
    Rep ((rate j p).scale 32) 96 (fun x y => (weight j:ℂ)*velocity j p x y) := by
  constructor
  · apply ((rate_ok j p).re.scale 32).congr
    intro x y
    rw [velocity,← mul_assoc (weight j:ℂ),mul_div_cancel₀ _ (nonzero j)]
    norm_num [Complex.mul_re]
    ring
  apply ((rate_ok j p).im.scale 32).congr
  intro x y
  rw [velocity,← mul_assoc (weight j:ℂ),mul_div_cancel₀ _ (nonzero j)]
  norm_num [Complex.mul_im]
  ring

theorem change_ok (j : ℕ) (p : Pair) :
    Rep (change j p) 96 (fun x y =>
      (weight j:ℂ)*Laurel.diff j (p.val x y) (velocity j p x y)) := by
  apply ((rate32_ok j p).sub ((packed_ok j p).scale (if j = 7 then weight j else 0))).congr
  intro x y
  simp only [Laurel.diff]
  split <;> push_cast <;> ring

theorem last_ok (m j : ℕ) (p : Pair) :
    Rep (last m j p) 208 (fun x y =>
      (weight j:ℂ)*(p.val x y+velocity j p x y+
        2*Complex.I*(value m j x y).e*p.val x y)) := by
  have h := (((packed_ok j p).scale (weight j)).plus (rate32_ok j p)).raise 112
  have e := ((realOnly_ok j (Myrtle.data m j).e).rot.times (packed_ok j p)).scale (weight j)
  apply (h.plus e).congr
  intro x y
  simp only [value,Myrtle.Panel.val]
  ring

end
end VortexM2.Ginkgo
