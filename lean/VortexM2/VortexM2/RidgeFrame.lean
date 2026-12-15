import VortexM2.RidgeLog

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem pp : 0 < P := by norm_num [prec]
theorem up : 0 < U := by norm_num [unit]
theorem lp : 0 < L := by norm_num [base]

def sq (x : ℝ) := x * (2*P-x)
def N (x a : ℝ) := (P-a)^2 + 2*a*x
def cross (x y : ℝ) := P*(x+y)-x*y
def H (x a y b : ℝ) := P^2*(a-b)^2 + 2*a*b*cross x y

structure Frame (D : Box) (c a : ℝ) : Prop where
  angle : c ∈ Icc (D.u:ℝ) D.v
  expo : a ∈ Icc (D.a:ℝ) D.b
  pos : 0 < a
  hi : (D.b:ℝ) ≤ P
  edge : (D.v:ℝ) ≤ 2*P

theorem Frame.angle_pos (h : Frame D c a) : 0 ≤ c := (Nat.cast_nonneg _).trans h.angle.1
theorem Frame.angle_le (h : Frame D c a) : c ≤ 2*P := h.angle.2.trans h.edge
theorem Frame.expo_le (h : Frame D c a) : a ≤ P := h.expo.2.trans h.hi

theorem Frame.low (h : Frame D c a) : (bottom D:ℝ) ≤ N c a := by
  have hb : D.b ≤ prec := by exact_mod_cast h.hi
  rw [bottom,N]
  push_cast [Nat.cast_sub hb]
  have hp := sub_nonneg.mpr h.hi
  exact add_le_add (pow_le_pow_left₀ hp (sub_le_sub_left h.expo.2 _) _)
    (mul_le_mul (mul_le_mul_of_nonneg_left h.expo.1 (by norm_num)) h.angle.1
      (Nat.cast_nonneg _) (mul_nonneg two_pos.le h.pos.le))

theorem Frame.high (h : Frame D c a) : N c a ≤ top D := by
  have ha : D.a ≤ prec := by exact_mod_cast h.expo.1.trans h.expo_le
  rw [top,N]
  push_cast [Nat.cast_sub ha]
  exact add_le_add (pow_le_pow_left₀ (sub_nonneg.mpr h.expo_le) (sub_le_sub_left h.expo.1 _) _)
    (mul_le_mul (mul_le_mul_of_nonneg_left h.expo.2 (by norm_num)) h.angle.2
      h.angle_pos (by positivity))

theorem Frame.sine_le (h : Frame D c a) : (sine D:ℝ) ≤ sq c := by
  let n := min D.u (2*prec-D.v)
  have he : D.v ≤ 2*prec := by exact_mod_cast h.edge
  have hl : (n:ℝ) ≤ c := (Nat.cast_le.mpr (min_le_left _ _)).trans h.angle.1
  have hu : (n:ℝ) ≤ 2*P-c := by
    refine (Nat.cast_le.mpr (min_le_right _ _)).trans ?_
    rw [Nat.cast_sub he]
    push_cast
    exact sub_le_sub_left h.angle.2 _
  have hn : n ≤ 2*prec := (min_le_right _ _).trans (Nat.sub_le _ _)
  change ((n * (2*prec-n) : ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_mul,Nat.cast_ofNat,sq]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

end
end VortexM2.Ridge
