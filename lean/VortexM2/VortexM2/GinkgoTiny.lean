import VortexM2.GinkgoSums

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

set_option exponentiation.threshold 2048
variable {f : ℝ → ℝ → ℂ} {z : Code j} {b c : ℕ}

theorem tiny_bound (hu : Rep z c f) (ht : tiny b z = true)
    (hm : 2*(slots j:ℝ)*2^b ≤ 2^c*ε)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ ε := by
  rw [tiny,Bool.and_eq_true] at ht
  have ha := hu.re.bound ht.1 hx hy
  have hb := hu.im.bound ht.2 hx hy
  have h : (0:ℝ) < 2^c := by positivity
  rw [abs_mul,abs_of_pos h] at ha hb
  push_cast at ha hb
  have hi := Complex.norm_le_abs_re_add_abs_im (f x y)
  apply le_of_mul_le_mul_left _ h
  linarith only [ha,hb,hm,mul_le_mul_of_nonneg_left hi h.le]

theorem charged {i : ℕ} (hu : Rep z c (fun x y => (weight i:ℂ)*f x y))
    (ht : tiny b z = true)
    (hm : 2*(slots j:ℝ)*2^b ≤ 2^c*((weight i:ℝ)*ε))
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ ε := by
  have hh := tiny_bound hu ht hm hx hy
  have hl : 0 < (weight i:ℝ) := Laurel.pos i
  rw [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at hh
  exact le_of_mul_le_mul_left hh hl

theorem limits (hj : j < 8) :
    2*(slots (idx j):ℝ)*2^(tol j) ≤ 2^329*(Laurel.region j).tol ∧
    2*(slots (idx j):ℝ)*2^254 ≤ 2^329*((weight j:ℝ)*(1/2^62)) ∧
    2*(slots 8:ℝ)*2^121 ≤ 2^208*((weight j:ℝ)*(1/2^74)) := by
  interval_cases j <;> norm_num [slots,width,idx,tol,weight,Laurel.region,
    Laurel.Region.tol,Laurel.band,Flax.band,Flax.band0,Flax.band1,Flax.band2,Flax.band3]

end
end VortexM2.Ginkgo
