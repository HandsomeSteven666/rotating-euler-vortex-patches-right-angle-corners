import VortexM2.TangentBranch

open Set MeasureTheory Filter
namespace VortexM2.Tangent
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Primitive (rad)

open Complex (exp log)

theorem homogeneous (ha : 0 < a) (h₁ : X-Y ≠ 0) (h₂ : X-B ≠ 0) :
    flat (a*X) (a*Y) (a*B) = a*flat X Y B := by
  simp only [flat,slope,← mul_sub,Complex.log_ofReal_mul ha h₁,Complex.log_ofReal_mul ha h₂,
    add_sub_add_left_eq_sub]
  ring

def vector (s t : ℝ) := (s:ℂ)*Complex.I-t

def scaled (s x y t : ℝ) := flat (vector 0 y) (vector x t) (vector s 0)

theorem rescale (hm : 2 ≤ m) (hd : 0 < d) (x t : ℝ) :
    ((m/d:ℝ):ℂ)*ray m x t = vector (x/d) (t/d) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have h₁ : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h₂ : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ray,vector]
  push_cast
  field_simp [h₁,h₂]
  ring

theorem distinct (hm : m ∈ Icc 2 3) (hs : s ≠ 0) (t y : ℝ) :
    ray m 0 y-ray m s t ≠ 0 := by
  have he := imag hm s t y
  intro hz
  rw [hz,Complex.zero_im,abs_zero] at he
  exact (not_lt.mpr he) (div_pos (abs_pos.mpr hs) (by norm_num))

theorem scale_half (hm : m ∈ Icc 2 3) (hd : 0 < d) (hs : 0 < s) (hx : x ≠ 0) (y t : ℝ) :
    ((m/d:ℝ):ℂ)*half m s x y t = scaled (s/d) (x/d) (y/d) (t/d) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm.1)
  rw [half,← homogeneous (div_pos hp hd) (distinct hm hx t y) (distinct hm hs.ne' 0 y),
    rescale hm.1 hd,rescale hm.1 hd,rescale hm.1 hd,zero_div,scaled]

def localValue (s y t : ℝ) := (scaled s (s+1) y t + scaled s (s-1) y t).re

def planar (F : ℝ → ℝ) (d s : ℝ) := localValue (s/d) (F s/d) (F d/d)/d

theorem plane_eq (hm : m ∈ Icc 2 3) (hs : Retained d s) (hd : 0 < d) (F : ℝ → ℝ) :
    planar F d s = (m:ℝ)/d^2*(half m s (s+d) (F s) (F d) +
      half m s (s-d) (F s) (F d)).re := by
  have hn := abs_pos.mp ((pad_pos hd).trans_le hs.center)
  rw [planar,localValue,show s/d+1 = (s+d)/d by rw [add_div,div_self hd.ne'],
    show s/d-1 = (s-d)/d by rw [sub_div,div_self hd.ne'],
    ← scale_half hm hd hs.phase.1 (add_pos hs.phase.1 hd).ne',← scale_half hm hd hs.phase.1 hn,
    ← mul_add,Complex.re_ofReal_mul]
  ring

end
end VortexM2.Tangent
