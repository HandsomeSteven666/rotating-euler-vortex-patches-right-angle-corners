import VortexM2.OffsetBasis
import VortexM2.ShelfControl

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

open Margin (w)

theorem base_bound (m : ℕ) (s : ℝ) (hy : y ∈ Icc (0:ℝ) (16/5)) :
    |Real.log (max (kernelN s y) (Clip.limit (cut m)))| ≤ 21 := by
  have hl : (1:ℝ)/2^29 ≤ Clip.limit (cut m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Prism.lo_radius (sq_nonneg _))
    unfold cut
    split <;> norm_num
  have hu : Clip.limit (cut m) ≤ 2*Real.exp y := by
    have hc := cut_mem m
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hy.1) two_pos.le)
    unfold Clip.limit
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.1.le hc.2 2) two_pos.le
  have he := hl.trans (le_max_right (kernelN s y) _)
  rw [abs_le]
  refine ⟨?_,(Prism.log_hi (lt_of_lt_of_le (by positivity) he) hy
    (max_le (Prism.raw_hi _ hy) hu)).trans (by norm_num)⟩
  have hh := Prism.log_lo he
  push_cast at hh
  linarith only [hh,Real.log_two_lt_d9]


structure RowData where
  W : ℝ
  J : ℝ
  B : ℝ
  H : ℝ

def reference (m : ℕ) (F P : ℝ → ℝ) : RowData :=
  ⟨mass (w m F),mass (radial m F),moment P F,moment P (vertical m F)⟩

def evaluate (m : ℕ) (F P : ℝ → ℝ) (s A : ℝ) (D : RowData) :=
  linear m F P s A D.W D.J D.B D.H

def Close (D E : RowData) (x y : ℝ) : Prop :=
  |D.W-E.W| ≤ x ∧ |D.J-E.J| ≤ x ∧ |D.B-E.B| ≤ y ∧ |D.H-E.H| ≤ y

theorem stability (h : Prism.Order m F) (hs : s ∈ Ioc 0 Real.pi) (hu : |s*P s| ≤ u)
    (hk : |w m F s*(s*kernelU s (F s))| ≤ 3) (A : ℝ)
    {D E : RowData} (hc : Close D E x y) :
    |evaluate m F P s A D - evaluate m F P s A E| ≤ 52*u*x+14*y := by
  have hp : 0 ≤ u := (abs_nonneg _).trans hu
  have ht : 0 ≤ x := (abs_nonneg _).trans hc.1
  have hv : 0 ≤ y := (abs_nonneg _).trans hc.2.2.1
  have h1 : |2*(s*P s)| ≤ 2*u := by
    rw [abs_mul,abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left hu two_pos.le
  have h2 : |F s-baseLog m F s| ≤ 25 := (abs_sub _ _).trans <|
    (add_le_add (Prism.bounded (h.hf.range _ hs)) (base_bound m s (h.hf.range _ hs))).trans
      (by norm_num)
  have h3 : |-2*w m F s*s| ≤ 8 := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos two_pos,abs_of_pos hs.1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (h.weight hs) two_pos.le)
      (hs.2.trans Real.pi_lt_four.le) hs.1.le (by norm_num)).trans_eq (by norm_num)
  have h4 : |2*w m F s*(s*kernelU s (F s))| ≤ 6 := by
    rw [mul_assoc 2,abs_mul,abs_of_pos two_pos]
    linarith only [hk]
  unfold evaluate linear
  rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,sub_self,zero_add,
    ← mul_sub,← mul_sub,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  rw [abs_mul,abs_mul (2*(s*P s)),abs_mul (-2*w m F s*s),
    abs_mul (2*w m F s*(s*kernelU s (F s))),abs_mul (2*(s*P s))]
  have hh := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul hh hc.1 (abs_nonneg _) (by positivity),
    mul_le_mul h1 hc.2.1 (abs_nonneg _) (by positivity),
    mul_le_mul h3 hc.2.2.1 (abs_nonneg _) (by norm_num),
    mul_le_mul h4 hc.2.2.2 (abs_nonneg _) (by norm_num)]

end
end VortexM2.Offset
