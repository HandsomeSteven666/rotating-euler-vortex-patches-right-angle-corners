import VortexM2.ShelfLedger

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box tick node bottom box pp Frame Enclosed Weigh)
local notation "R" => (prec:ℝ)
variable {S : Box} {i j : ℕ}

open Ridge (val coord N)

def flux (m : ℕ) (s y : ℝ) :=
  weight m y*(29/25*kernelU s y+(4/25)/kernelN s y)

def correction (y : ℝ) := 29*(R^2-val y^2)+8*R*val y

theorem radial (y : ℝ) : R^2-val y^2 = 2*val y*R*Real.sinh y := by
  rw [val,Real.sinh_eq,Real.exp_neg]
  field_simp
  ring

theorem flux_eq (hn : 0 < kernelN s y) (m : ℕ) :
    flux m s y = (R*weight m y)*(29+correction y/N (coord s) (val y))/(R*25) := by
  have hh := Ridge.val_pos y
  have hp := pp
  rw [flux,kernelU,correction,Ridge.N_id,radial]
  field_simp
  ring

theorem correction_le (he : Enclosed S s y) :
    correction y ≤ addend S := by
  have ha : S.a ≤ prec := by exact_mod_cast he.expo.1.trans he.expo_le
  rw [correction,addend,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left ha 2)]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ (Nat.cast_nonneg _) he.expo.1 2) _) (by norm_num))
      (mul_le_mul_of_nonneg_left he.expo.2 (by positivity))

theorem flux_nonneg (hy : 0 ≤ y) (hn : 0 < kernelN s y) :
    0 ≤ flux m s y := by
  have hh : 0 ≤ kernelU s y :=
    add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy) hn.le)
  have hp : 0 < weight m y := Real.exp_pos _
  unfold flux
  positivity

theorem flux_bound (he : Enclosed S s y) (hw : Weigh m S y) (hb : 0 < bottom S)
    (hn : 0 < kernelN s y) : flux m s y ≤ (rate S:ℝ)/scale := by
  have hp := pp
  have hj : (0:ℝ) < bottom S := by exact_mod_cast hb
  have hc := div_le_div₀ (Nat.cast_nonneg _) (correction_le he) hj he.low
  have hh : 0 < weight m y := Real.exp_pos _
  rw [flux_eq hn]
  refine le_trans (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (mul_pos hp hh).le).trans
      (mul_le_mul_of_nonneg_right hw.2 (by positivity))) (by positivity : 0 ≤ R*25)) ?_
  refine le_trans ?_ (rate_le hb)
  rw [num,den]
  push_cast
  exact le_of_eq (by field_simp; ring_nf; simp)

end
end VortexM2.Shelf
