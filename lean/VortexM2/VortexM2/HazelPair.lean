import VortexM2.HazelCode

open Set hiding prod
namespace VortexM2.Hazel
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

structure Rep (z : Code) (n : ℕ) (f : ℝ → ℝ → ℂ) : Prop where
  re : Exact bits width z.r (fun x y => 2^n*(f x y).re)
  im : Exact bits width z.i (fun x y => 2^n*(f x y).im)

variable {u₁ u₂ : Code} {f g : ℝ → ℝ → ℂ}

theorem Rep.congr (hu : Rep u₁ n f) (he : ∀ x y, f x y = g x y) : Rep u₁ n g :=
  (funext (fun x => funext (he x)) : f = g) ▸ hu

theorem Rep.plus (hu : Rep u₁ a f) (hv : Rep u₂ a g) :
    Rep (u₁.plus u₂) a (fun x y => f x y+g x y) := by
  constructor
  · apply (hu.re.plus hv.re).congr
    intro x y
    rw [Complex.add_re,mul_add]
  · apply (hu.im.plus hv.im).congr
    intro x y
    rw [Complex.add_im,mul_add]

theorem Rep.scale (hu : Rep u₁ a f) (l : ℤ) :
    Rep (u₁.scale l) a (fun x y => (l:ℂ)*f x y) := by
  constructor
  · apply (hu.re.scale l).congr
    intro x y
    simp [Complex.mul_re]
    ring
  · apply (hu.im.scale l).congr
    intro x y
    simp [Complex.mul_im]
    ring

theorem Rep.raise (hu : Rep u₁ a f) (b : ℕ) : Rep (u₁.scale (2^b)) (b+a) f := by
  constructor
  · apply (hu.re.scale (2^b)).congr
    intro x y
    push_cast
    rw [pow_add,mul_assoc]
  · apply (hu.im.scale (2^b)).congr
    intro x y
    push_cast
    rw [pow_add,mul_assoc]

theorem Rep.minus (hu : Rep u₁ a f) (b : ℕ) :
    Rep (u₁.scale (-(2^b))) (b+a) (fun x y => -f x y) := by
  constructor
  · apply (hu.re.scale (-(2^b))).congr
    intro x y
    push_cast
    rw [Complex.neg_re,pow_add];ring
  · apply (hu.im.scale (-(2^b))).congr
    intro x y
    push_cast
    rw [Complex.neg_im,pow_add];ring

theorem Rep.times (hu : Rep u₁ a f) (hv : Rep u₂ b g) :
    Rep (u₁.times u₂) (a+b) (fun x y => f x y*g x y) := by
  constructor
  · apply ((hu.re.times hv.re).plus ((hu.im.times hv.im).scale (-1))).congr
    intro x y
    rw [Complex.mul_re,pow_add]
    push_cast
    ring
  · apply ((hu.re.times hv.im).plus (hu.im.times hv.re)).congr
    intro x y
    rw [Complex.mul_im,pow_add]
    ring

theorem Rep.real {u : Block} {h₀ : ℝ → ℝ}
    (hu : Rep u₁ a f) (hv : Exact bits width u (fun x _ => 2^b*h₀ x)) :
    Rep (u₁.real u) (b+a) (fun x y => (h₀ x:ℂ)*f x y) := by
  constructor
  · apply (hv.times hu.re).congr
    intro x y
    rw [Complex.re_ofReal_mul,pow_add]
    ring
  · apply (hv.times hu.im).congr
    intro x y
    rw [Complex.im_ofReal_mul,pow_add]
    ring

theorem twice_ok : Rep twice 449 (fun _ _ => 2) := by
  constructor
  · apply (Cedar.scalar_ok bits width (2^450)).congr
    intro x y
    norm_num
  · apply (Cedar.scalar_ok bits width 0).congr
    intro x y
    norm_num

set_option exponentiation.threshold 2048 in
theorem Rep.small (hu : Rep u₁ 449 f) (hc : check u₁ = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖f x y‖ ≤ 1/2^62 := by
  rw [check,Bool.and_eq_true] at hc
  have hr := hu.re.bound hc.1 hx hy
  have hi := hu.im.bound hc.2 hx hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^449)] at hr hi
  push_cast at hr hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hr,hi])

end
end VortexM2.Hazel
