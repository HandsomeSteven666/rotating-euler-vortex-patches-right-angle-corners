import VortexM2.PolarGrid

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

def index (a b : ℕ) := 256*a/b

def rem (a b : ℕ) := 256*a - index a b * b

def logDen (a b : ℕ) := 512*b + 256*a + index a b*b

def angDen (a b : ℕ) := 256*b + index a b*a

def logUnit (a b : ℕ) := logBase (index a b) + logStep (rem a b) (logDen a b)

def angUnit (a b : ℕ) := angBase (index a b) + angle (rem a b) (angDen a b)

theorem index_le (hb : 0 < b') (hab : a' ≤ b') : index a' b' ≤ 256 :=
  Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (256*a') b').trans (Nat.mul_le_mul_left _ hab)) hb

theorem rem_bound (a : ℕ) (hb : 0 < b') : rem a b' < b' := by
  rw [rem,index]
  have ht : 256*a < 256*a/b'*b' + b' := Nat.lt_div_mul_add hb
  omega

theorem rem_real (a b : ℕ) :
    (rem a b:ℝ) = 256*(a:ℝ) - index a b*(b:ℝ) := by
  rw [rem,Nat.cast_sub (show index a b * b ≤ 256*a from Nat.div_mul_le_self (256*a) b)]
  push_cast
  rfl

theorem interval (hb : 0 < b') (hd : 256*b' ≤ n) :
    (rem a' b':ℝ) / n ∈ Icc (0:ℝ) (1/256) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hn (by norm_num),one_mul,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left 256 (rem_bound a' hb).le).trans hd

theorem accumulate_bound {u v : ℕ} (hx : |x - (u:ℝ)/scale| ≤ gap)
    (hy : |y - x - (v:ℝ)/scale| ≤ 1/2^222) :
    |y - ((u+v:ℕ):ℝ)/scale| ≤ 1/2^213 := by
  rw [Nat.cast_add,show y - ((u:ℝ)+v)/scale = (x-(u:ℝ)/scale)+(y-x-(v:ℝ)/scale) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans (by norm_num [gap]))

end
end VortexM2.Polar
