import VortexM2.GinkgoSmooth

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

theorem linkN_ok (m j : ℕ) (z a : Tile) :
    Rep (linkN m j z a) 208 (fun x y =>
      nPart (value m j x y) (z.d.val x y)-a.d.val x y) :=
  ((input_ok 8 (Myrtle.data m j).g).times (packed_ok 8 z.d)).sub
    ((packed_ok 8 a.d).raise 112)

theorem delta_ok (j n : ℕ) (p : Pair) :
    Rep (((rate n p).scale 32).sub ((packed n p).scale (if j = 7 then weight j else 0)))
      96 (fun x y => (weight j:ℂ)*Laurel.diff j (p.val x y) (velocity j p x y)) := by
  have hh := rate32_ok n p
  apply (hh.sub ((packed_ok n p).scale (if j = 7 then weight j else 0))).congr
  intro x y
  simp only [Laurel.diff,velocity,← mul_assoc (weight n:ℂ),mul_div_cancel₀ _ (nonzero n)]
  split <;> simp only [mul_sub,← mul_assoc (weight j:ℂ),mul_div_cancel₀ _ (nonzero j),
    Int.cast_zero,zero_mul,sub_zero]

theorem linkM_ok (m j : ℕ) (z a : Tile) :
    Rep (linkM m j z a) 208 (fun x y =>
      (weight j:ℂ)*(mPart (value m j x y) (z.d.val x y)
        (Laurel.diff j (z.d.val x y) (velocity j z.d x y))-a.h.val x y)) := by
  have hh := ((input_ok 8 (Myrtle.data m j).u).rot.times (packed_ok 8 z.d)).sub
    ((packed_ok 8 a.h).raise 112)
  have hv := (input_ok 8 (Myrtle.data m j).v).times (delta_ok j 8 z.d)
  apply (hv.plus (hh.scale (weight j))).congr
  intro x y
  simp only [value,Myrtle.Panel.val,mPart]
  ring

theorem xp_ok (j : ℕ) : Exact (bits (idx j)) (width (idx j)) (xp j)
    (fun x _ => 2^121*(Laurel.Xval j x).re) := by
  by_cases hj : j = 7
  · simp only [xp,idx,Laurel.Xval,if_pos hj]
    apply (Cedar.scalar_ok _ _ _).congr
    intro x y
    norm_num
  simp only [xp,idx,Laurel.Xval,if_neg hj,Complex.ofReal_re]
  exact growth_ok j

theorem vpart_ok (m j : ℕ) : Rep (vpart m j) 233
    (fun x y => Laurel.Xval j x*(value m j x y).v) := by
  have h := (input_ok (idx j) (Myrtle.data m j).v).real
    (h₀:=fun x => (Laurel.Xval j x).re) (b:=121) (xp_ok j)
  apply h.congr
  intro x y
  unfold Laurel.Xval
  split <;> simp [value,Myrtle.Panel.val]

theorem basis_ok (m j : ℕ) (p : Bool) : Rep (basis m j p) 233
    (fun x y => Laurel.Yval j x*Laurel.turn m p y) := by
  by_cases hj : j = 7
  · have hh : Exact (bits (idx j)) (width (idx j))
        (Cedar.horizontal (Frond.cheb (bits (idx j)) ((digits j).length-1) (digits j)))
        (fun x _ => 2^121*Laurel.estimate j x) := by
      apply (Cedar.along_x _ _ (show (digits j).length ≤ (digits j).length-1+1 by omega)).congr
      intro x y
      rw [Laurel.estimate,Stem.poly,digits]
      ring
    simp only [basis,yp,Laurel.Yval,if_pos hj]
    exact ((fixed_ok m (idx j) p).real hh).raise 1
  simp only [basis,yp,Laurel.Yval,if_neg hj,one_mul]
  exact ((fixed_ok m (idx j) p).raise 121).raise 1

end
end VortexM2.Ginkgo
