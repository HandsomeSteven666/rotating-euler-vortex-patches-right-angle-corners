import VortexM2.ReedBounds
import VortexM2.ReedInputs

open Set hiding prod
namespace VortexM2.Reed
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

open Flax (band)
variable {tile : Tile}

def velocity (j : ℕ) (q : Pair) (x y : ℝ) :=
  (16:ℂ)/((band j).span:ℂ)*q.grad x y

def mainAt (m j : ℕ) (p : Bool) (z : Tile) (x y : ℝ) :=
  Willow.first (Stem.poly (band j).digits x) (Flax.vector m j x y) (Willow.shiftAt m p y)
    (Flax.factor m j x y) (z.d.val x y) (velocity j z.d x y)

def auxAt (m j : ℕ) (p : Bool) (z : Tile) (x y : ℝ) :=
  Hazel.reduced (Stem.poly (band j).digits x) (Flax.vector m j x y) (Willow.shiftAt m p y)
    (Flax.factor m j x y) (z.d.val x y) (z.h.val x y) (velocity j z.h x y)

theorem span_ne (hj : j < 4) : ((band j).span:ℂ) ≠ 0 := by
  have hh := (Flax.verified hj).1.pos
  exact_mod_cast (show (band j).span ≠ 0 by exact_mod_cast hh.ne')

theorem first_ok (hm : m ∈ Icc 2 3) (hj : j < 4) (p : Bool) (hd : valid 4 tile.d = true) :
    Rep (first m j p tile) 441 (fun x y => ((band j).span:ℂ)*mainAt m j p tile x y) := by
  have hV := vector_ok hm hj
  have hB := hV.real (growth_ok hj)
  have hA := hB.plus ((fixed_ok hm p).raise 121)
  have hS := (hB.scale 2).plus hA
  have hL := (slope_ok hm hj).times (packed_ok hd)
  have hK := hV.times (rate_ok hd)
  apply (((twice_ok.plus (hS.times hL)).scale (band j).span).plus
    ((hA.times hK).scale (-16))).congr
  intro x y
  simp only [mainAt,Willow.first,velocity,Int.cast_ofNat,Int.cast_neg]
  have hn := span_ne hj
  field_simp
  ring

theorem second_ok (hm : m ∈ Icc 2 3) (hj : j < 4) (p : Bool) (hd : valid 4 tile.d = true)
    (hh : valid 2 tile.h = true) :
    Rep (second m j p tile) 441 (fun x y => ((band j).span:ℂ)*auxAt m j p tile x y) := by
  have hB := (vector_ok hm hj).real (growth_ok hj)
  have hA := hB.plus ((fixed_ok hm p).raise 121)
  have hL := (slope_ok hm hj).times (packed_ok hd)
  have hH := (((packed_ok hh).scale (band j).span).plus ((rate_ok hh).scale 16)).minus 345
  apply (((twice_ok.plus (hA.times hL)).scale (band j).span).plus hH).congr
  intro x y
  simp only [auxAt,Hazel.reduced,velocity,Int.cast_ofNat]
  have hn := span_ne hj
  field_simp
  ring

set_option exponentiation.threshold 2048 in
theorem sharp {z : Code} {f : ℝ → ℝ → ℂ} (hj : j < 4)
    (hu : Rep z 441 (fun x y => ((band j).span:ℂ)*f x y)) (hc : check z = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ 1/2^61 := by
  rw [check,Bool.and_eq_true] at hc
  have hr := hu.re.bound hc.1 hx hy
  have hi := hu.im.bound hc.2 hx hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^441)] at hr hi
  push_cast at hr hi
  have hh := Complex.norm_le_abs_re_add_abs_im (((band j).span:ℂ)*f x y)
  rw [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Flax.verified hj).1.pos] at hh
  push_cast at hh
  linarith only [hr,hi,hh,mul_le_mul_of_nonneg_right (Flax.verified hj).1.span
    (norm_nonneg (f x y))]

end
end VortexM2.Reed
