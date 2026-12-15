import VortexM2.RidgeFrame

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem le_trunc (n m : ℕ) : (n:ℝ) - m ≤ ↑(n-m) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show n ≤ n-m+m by omega)

theorem cos_le (g : Frame S k b) : b * (P-k) ≤ (S.b:ℝ) * ↑(prec-S.u) := by
  refine (mul_le_mul_of_nonneg_left
    ((sub_le_sub_left g.angle.1 P).trans (le_trunc _ _)) g.pos.le).trans ?_
  exact mul_le_mul_of_nonneg_right g.expo.2 (Nat.cast_nonneg _)

theorem plus_le (h : Frame D c a) (g : Frame S k b) :
    2*a*(b*(P-k))*c + P^2*(P-a)^2 ≤ addend D S := by
  have hm : 0 ≤ 2*a := mul_nonneg two_pos.le h.pos.le
  have he := (mul_le_mul_of_nonneg_left (cos_le g) hm).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.expo.2 two_pos.le)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hf := (mul_le_mul_of_nonneg_right he h.angle_pos).trans
    (mul_le_mul_of_nonneg_left h.angle.2 (by positivity))
  have hh := (sub_le_sub_left h.expo.1 P).trans (le_trunc _ _)
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h.expo_le) hh 2) (sq_nonneg P)
  rw [addend,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact add_le_add (hf.trans_eq (by ring)) hx

theorem minus_le (h : Frame D c a) (g : Frame S k b) :
    (subtrahend D S:ℝ) ≤ 2 * P * (P-a) * (P^2-b*(P-k)) := by
  have hb : D.b ≤ prec := by exact_mod_cast h.hi
  have hs : S.b ≤ prec := by exact_mod_cast g.hi
  have hg : S.b*(prec-S.u) ≤ prec^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hs (Nat.sub_le _ _)
  rw [subtrahend,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hb,
    Nat.cast_sub hg,Nat.cast_pow,Nat.cast_mul]
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left h.expo.2 P) (mul_nonneg two_pos.le pp.le)
  have h2 := sub_le_sub_left (cos_le g) (P^2)
  have hn : 0 ≤ P^2 - (S.b:ℝ) * ↑(prec-S.u) := sub_nonneg.mpr (by exact_mod_cast hg)
  exact mul_le_mul h1 h2 hn (mul_nonneg (mul_nonneg two_pos.le pp.le) (sub_nonneg.mpr h.expo_le))

theorem difference (h : Frame D c a) (g : Frame S k b) :
    H c a k b - P^2 * N k b ≤ (addend D S:ℝ) - subtrahend D S := by
  refine le_trans (le_of_eq ?_) (sub_le_sub (plus_le h g) (minus_le h g))
  unfold H cross N
  ring

end
end VortexM2.Ridge
