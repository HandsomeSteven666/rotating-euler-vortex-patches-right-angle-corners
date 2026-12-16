import VortexM2.GlobalQGraph

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

structure Word where
  re : ℤ
  im : ℤ

def decode (X : Word) : ℂ := ⟨(X.re:ℝ)/scale, (X.im:ℝ)/scale⟩
def unit : Word := ⟨scale,0⟩
def plus (X : Word) : Word := ⟨(scale:ℤ)+X.re,X.im⟩

def part (a : ℤ) (d : ℕ) := a / ((scale:ℤ)*d)

def mulDiv (X Y : Word) (d : ℕ) : Word :=
  ⟨part (X.re*Y.re-X.im*Y.im) d,part (X.re*Y.im+X.im*Y.re) d⟩

theorem unit_eq : decode unit = 1 := by
  apply Complex.ext <;> simp [decode,unit,div_self scale_pos.ne']

theorem plus_eq (X : Word) : decode (plus X) = 1+decode X := by
  apply Complex.ext <;> simp [decode,plus,add_div,div_self scale_pos.ne']

theorem part_cost (a : ℤ) (hd : 0 < d) :
    |(a:ℝ)/(scale*d:ℝ)/scale - (part a d:ℝ)/scale| ≤ 1/scale := by
  have hs := scale_pos
  have hp : (0:ℝ) < (((scale:ℤ)*d:ℤ):ℝ) := by push_cast; positivity
  have he := GlobalQ.floor_cost (i:=a) hp
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at he
  rw [← sub_div,abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right he hs.le

theorem mul_cost (X Y : Word) (hd : 0 < d) :
    ‖decode X*decode Y/d - decode (mulDiv X Y d)‖ ≤ 2/scale := by
  have he := add_le_add (part_cost (X.re*Y.re-X.im*Y.im) hd)
    (part_cost (X.re*Y.im+X.im*Y.re) hd)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.div_natCast_re,Complex.div_natCast_im,
    Complex.mul_re,Complex.mul_im,decode,mulDiv]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_add] at he
  rw [show (2:ℝ)/scale = 1/scale+1/scale by ring]
  convert he using 4 <;> ring

end
end VortexM2.ScaleExp
