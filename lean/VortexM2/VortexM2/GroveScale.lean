import VortexM2.GroveBands

open Set MeasureTheory Filter
namespace VortexM2.Grove
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
variable {g : ℝ} {f v : ℕ → ℝ}

/-- No division by the small angle appears in this combination. -/
def coeff (z : ℂ) (n : ℕ) :=
  (-1:ℂ)^(n+2+1)*z^(n+2)/((n+2:ℕ):ℂ)

def scaled (m : ℕ) (z u : ℂ) (f v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 4608*(z^2*(1+u)).re*v 0
  | n+1 => scaled m z u f v n + 1152/m*(coeff z n).re*f n +
    9216*(coeff z n).re*v n + 4608*(coeff z n*z*(1+u)).re*v (n+1)

theorem square (hg : 0 < g) (u : ℂ) :
    1-u^2 = (g:ℂ)*(unitStep g u*(1+u)) := by
  have hn : (g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [← mul_assoc,unitStep,mul_div_cancel₀ _ hn]
  ring

theorem begin_eq (hg : 0 < g) (u : ℂ) :
    (start g u).re = g*((unitStep g u)^2*(1+u)).re := by
  rw [start,square hg,show (g:ℂ)*(unitStep g u*(1+u))*unitStep g u =
    (g:ℂ)*(unitStep g u^2*(1+u)) by ring,Complex.re_ofReal_mul]

theorem lower_eq (g : ℝ) (u : ℂ) (n : ℕ) :
    (lead g u n).re = g^2*(coeff (unitStep g u) n).re := by
  rw [lead,← Complex.ofReal_pow,Complex.re_mul_ofReal,mul_comm]
  rfl

theorem middle_eq (g : ℝ) (u : ℂ) (n : ℕ) :
    (middle g u n).re = (2*g)*(coeff (unitStep g u) n).re := by
  rw [middle,show (2:ℂ)*g = ((2*g:ℝ):ℂ) by push_cast;rfl,Complex.re_mul_ofReal,mul_comm]
  rfl

theorem upper_eq (hg : 0 < g) (u : ℂ) (n : ℕ) :
    (last g u n).re = g*(coeff (unitStep g u) n*unitStep g u*(1+u)).re := by
  rw [last,square hg,mul_left_comm,← mul_assoc (term g u (n+2)),Complex.re_ofReal_mul]
  rfl

theorem gain_eq (hm : 2 ≤ m) (hd : 0 < d) (t : ℝ) :
    gain m d t = 576*(unitStep (width m (96*d)) (mfoldPolarPoint m d t)).im^2 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [gain,unitStep,Complex.div_ofReal_im,Complex.sub_im,Complex.one_im,width]
  field_simp
  ring

end
end VortexM2.Grove
