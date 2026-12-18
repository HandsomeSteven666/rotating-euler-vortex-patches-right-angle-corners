import VortexM2.GinkgoCode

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

structure Rep (z : Code j) (n : ℕ) (f : ℝ → ℝ → ℂ) : Prop where
  re : Exact (bits j) (width j) z.r (fun x y => 2^n*(f x y).re)
  im : Exact (bits j) (width j) z.i (fun x y => 2^n*(f x y).im)

variable {u₁ u₂ : Code j} {f g : ℝ → ℝ → ℂ}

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
    (hu : Rep u₁ a f) (hv : Exact (bits j) (width j) u (fun x _ => 2^b*h₀ x)) :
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

theorem Rep.neg (hu : Rep u₁ a f) : Rep u₁.neg a (fun x y => -f x y) := by
  have hh := hu.scale (-1)
  apply hh.congr
  intro x y
  simp

theorem Rep.sub (hu : Rep u₁ a f) (hv : Rep u₂ a g) :
    Rep (u₁.sub u₂) a (fun x y => f x y-g x y) := by
  apply (hu.plus hv.neg).congr
  intro x y
  rw [sub_eq_add_neg]

theorem Rep.rot (hu : Rep u₁ a f) :
    Rep u₁.rot a (fun x y => 2*Complex.I*f x y) := by
  constructor
  · apply (hu.im.scale (-2)).congr
    intro x y
    norm_num [Complex.mul_re,Complex.mul_im]
    ring
  · apply (hu.re.scale 2).congr
    intro x y
    norm_num [Complex.mul_im,Complex.mul_re]
    ring

theorem two_ok (j : ℕ) : Rep (two j) 112 (fun _ _ => 2) := by
  constructor
  · apply (Cedar.scalar_ok (bits j) (width j) (2^113)).congr
    intro x y
    norm_num
  · apply (Cedar.scalar_ok (bits j) (width j) 0).congr
    intro x y
    norm_num

end
end VortexM2.Ginkgo
