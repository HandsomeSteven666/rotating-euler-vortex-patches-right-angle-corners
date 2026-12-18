import VortexM2.GinkgoLinks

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

theorem base_ok (m j : ℕ) :
    Rep (base m j) 112 (fun x y => 2+(value m j x y).u) :=
  (two_ok _).plus (input_ok _ (Myrtle.data m j).u)

theorem origin_ok (m j : ℕ) (p : Bool) :
    Rep (origin m j p) 222 (fun x y => 2+(value m j x y).u-
      (Laurel.theta m y:ℂ)*Laurel.turn m p y) := by
  have hc := offset_ok (idx j) (Laurel.column m).e
  have h : Rep ((fixed m (idx j) p).real (angle m (idx j))) 222
      (fun x y => (Laurel.theta m y:ℂ)*Laurel.turn m p y) := by
    constructor
    · apply (hc.times (fixed_ok m (idx j) p).re).congr
      intro x y
      rw [Complex.re_ofReal_mul,Laurel.theta]
      ring
    apply (hc.times (fixed_ok m (idx j) p).im).congr
    intro x y
    rw [Complex.im_ofReal_mul,Laurel.theta]
    ring
  exact ((base_ok m j).raise 110).sub h

theorem middle_ok (m j : ℕ) (p : Bool) (a : Tile) :
    Rep (middle m j p a) 329 (fun x y =>
      smooth (value m j x y) (Laurel.Xval j x) (Laurel.Yval j x)
        (Laurel.theta m y) (Laurel.turn m p y) (a.d.val x y) (a.h.val x y)) := by
  have h := (vpart_ok m j).scale 3
  rw [Int.cast_ofNat] at h
  exact (((origin_ok m j p).raise 107).plus
    ((h.plus (basis_ok m j p)).times (packed_ok _ a.d))).sub
      (((vpart_ok m j).plus (basis_ok m j p)).times (packed_ok _ a.h))

theorem exchange_rate (j n : ℕ) (p : Pair) : Rep ((rate n p).scale 32) 96
    (fun x y => (weight j:ℂ)*velocity j p x y) := by
  apply (rate32_ok n p).congr
  intro x y
  simp only [velocity,← mul_assoc,mul_div_cancel₀ _ (nonzero n),mul_div_cancel₀ _ (nonzero j)]

theorem lower_ok (m j : ℕ) (p : Bool) (z a : Tile) :
    Rep (lower m j p z a) 329 (fun x y => (weight j:ℂ)*
      tail (value m j x y) (Laurel.Xval j x) (Laurel.Yval j x) (Laurel.turn m p y)
        (a.d.val x y) (z.h.val x y) (velocity j z.h x y)) := by
  let d := idx j
  have h := ((base_ok m j).raise 217).plus
    (((vpart_ok m j).plus (basis_ok m j p)).times (packed_ok d a.d))
  have hh := (((packed_ok d z.h).scale (weight j)).plus (exchange_rate j d z.h)).raise 112
  have e := ((realOnly_ok d (Myrtle.data m j).e).rot.times (packed_ok d z.h)).scale (weight j)
  apply ((h.scale (weight j)).sub ((hh.plus e).raise 121)).congr
  intro x y
  simp only [tail,value,Myrtle.Panel.val]
  ring

end
end VortexM2.Ginkgo
