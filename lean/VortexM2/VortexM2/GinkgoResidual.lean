import VortexM2.GinkgoBridge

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

def mainAt (m j : ℕ) (p : Bool) (z : Tile) (x y : ℝ) :=
  Laurel.leading (value m j x y) (Laurel.Xval j x) (Laurel.Yval j x)
    (Laurel.theta m y) (Laurel.turn m p y) (z.d.val x y)
    (Laurel.diff j (z.d.val x y) (velocity j z.d x y))

def auxAt (m j : ℕ) (p : Bool) (z : Tile) (x y : ℝ) :=
  Laurel.trailing (value m j x y) (Laurel.Xval j x) (Laurel.Yval j x)
    (Laurel.turn m p y) (z.d.val x y) (z.h.val x y) (velocity j z.h x y)

theorem scales (j : ℕ) :
    score j-222+222 = score j ∧ score j-112+112 = score j ∧
    score j-208+208 = score j ∧ bumpSize j+112+96 = score j := by
  unfold score bumpSize
  split <;> decide

theorem first_ok (m j : ℕ) (p : Bool) (z : Tile) :
    Rep (first m j p z) (score j)
      (fun x y => (weight j:ℂ)*mainAt m j p z x y) := by
  obtain ⟨ha,_,_,hd⟩ := scales j
  have h := (start_ok m j p).raise (score j-222)
  have u := (firstMul_ok m j p).times (packed_ok j z.d)
  have v := (motion_ok m j p).times (change_ok j z.d)
  rw [ha] at h
  rw [hd] at u v
  apply (((h.plus u).scale (weight j)).sub v).congr
  intro x y
  simp only [mainAt,Laurel.leading]
  ring

theorem second_ok (m j : ℕ) (p : Bool) (z : Tile) :
    Rep (second m j p z) (score j)
      (fun x y => (weight j:ℂ)*auxAt m j p z x y) := by
  obtain ⟨_,hb,hc,hd⟩ := scales j
  have h := (core_ok m j).raise (score j-112)
  have u := (secondMul_ok m j p).times (packed_ok j z.d)
  have v := (last_ok m j z.h).raise (score j-208)
  rw [hb] at h
  rw [hd] at u
  rw [hc] at v
  apply (((h.plus u).scale (weight j)).sub v).congr
  intro x y
  simp only [auxAt,Laurel.trailing]
  ring

set_option exponentiation.threshold 2048

theorem budget (hj : j < 8) :
    2*(slots j:ℝ)*2^(threshold j) ≤ 2^(score j)*(weight j:ℝ)*(Laurel.region j).tol ∧
    2*(slots j:ℝ)*2^(score j-75) ≤ 2^(score j)*(weight j:ℝ)*(1/2^62) := by
  interval_cases j <;> norm_num [slots,width,threshold,score,weight,Laurel.region,
    Laurel.Region.tol,Laurel.band,Flax.band,Flax.band0,Flax.band1,Flax.band2,Flax.band3]

theorem bound {z : Code j} {f : ℝ → ℝ → ℂ} {ε : ℝ} {b : ℕ}
    (hu : Rep z (score j) (fun x y => (weight j:ℂ)*f x y))
    (hr : Cedar.test (bits j) (width j) (slots j) (2^b) z.r = true)
    (hi : Cedar.test (bits j) (width j) (slots j) (2^b) z.i = true)
    (hm : 2*(slots j:ℝ)*2^b ≤ 2^(score j)*(weight j:ℝ)*ε)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ ε := by
  have ha := hu.re.bound hr hx hy
  have hb := hu.im.bound hi hx hy
  have h : (0:ℝ) < 2^(score j) := by positivity
  rw [abs_mul,abs_of_pos h] at ha hb
  push_cast at ha hb
  have ht : 0 < (weight j:ℝ) := Laurel.pos j
  have hh := Complex.norm_le_abs_re_add_abs_im ((weight j:ℂ)*f x y)
  rw [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hh
  push_cast at hh
  apply le_of_mul_le_mul_left _ (mul_pos h ht)
  linarith only [ha,hb,hm,mul_le_mul_of_nonneg_left hh h.le]

end
end VortexM2.Ginkgo
