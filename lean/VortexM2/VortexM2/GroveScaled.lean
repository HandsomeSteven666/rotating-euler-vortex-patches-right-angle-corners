import VortexM2.GroveScale

open Set MeasureTheory Filter
namespace VortexM2.Grove
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
variable {f v : ℕ → ℝ}

theorem scaled_eq (hm : 2 ≤ m) (hd : 0 < d) (hf : ∀ j, f (j+1) = 96*d*v j)
    (u : ℂ) (n : ℕ) :
    (m:ℝ)/d^2 * combine (width m (96*d)) u f n =
      scaled m (unitStep (width m (96*d)) u) u f v n := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hg := width_pos (le_trans (by decide : 1 ≤ 2) hm) (show 0 < 96*d by positivity)
  have h1 (x y : ℝ) : (m:ℝ)/d^2 * (2*(width m (96*d)*x)*(96*d*y)) = 4608*x*y := by
    rw [width]
    field_simp
    ring
  have h2 (a b : ℝ) :
      (m:ℝ)/d^2 * (2*((width m (96*d))^2*a)*b) = 1152/m*a*b := by
    rw [width]
    field_simp
    ring
  have h3 (a b : ℝ) :
      (m:ℝ)/d^2 * (2*(2*width m (96*d)*a)*(96*d*b)) = 9216*a*b := by
    rw [width]
    field_simp
    ring
  induction n with
  | zero =>
    rw [combine,scaled,begin_eq hg,hf 0]
    exact h1 _ _
  | succ n ih =>
    rw [combine,scaled,mul_add,mul_add,mul_add,ih,lower_eq,middle_eq,
      upper_eq hg,hf (n+1),hf n,h1,h2,h3]

theorem short_series (hv : ∀ j, 10 ≤ j → v j = 0) (hf : ∀ j, 11 ≤ j → f j = 0)
    (m : ℕ) (z u : ℂ) (hn : 11 ≤ n) :
    scaled m z u f v n = scaled m z u f v 11 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [scaled,ih,hf n hn,hv n (by omega),hv (n+1) (by omega)]
    ring

def vec (m k : ℕ) (t : ℝ) (j : ℕ) := if j < 10 then Sap.curve m j k t else 0

def seq (m : ℕ) (h : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => Sap.zero m h
  | j+1 => h*v j

def far (m k : ℕ) (t h : ℝ) (z u : ℂ) :=
  scaled m z u (seq m h (vec m k t)) (vec m k t) 11

theorem trim (m k : ℕ) (t h : ℝ) (z u : ℂ) :
    scaled m z u (seq m h (vec m k t)) (vec m k t) 24 = far m k t h z u := by
  have hv : ∀ j, 10 ≤ j → vec m k t j = 0 := fun j hj => if_neg (not_lt.mpr hj)
  refine short_series hv ?_ _ _ _ (by decide)
  rintro (_|j) hj
  · omega
  rw [seq,hv j (by omega),mul_zero]

end
end VortexM2.Grove
