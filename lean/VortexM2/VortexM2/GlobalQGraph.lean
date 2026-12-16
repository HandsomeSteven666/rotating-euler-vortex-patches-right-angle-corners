import VortexM2.GlobalQShape

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def num (A : Poly) (n : ℕ) : ℤ := (n:ℤ)*other n*code A (index n)
def divi : ℤ := 2*(pic:ℤ)*scale
def gr (A : Poly) (n : ℕ) : ℤ := num A n / divi
def height (A : Poly) (n : ℕ) : ℝ := (gr A n:ℝ)/scale

theorem gr_floor (A : Poly) (n : ℕ) :
    |(n:ℝ)/scale*slope A n - height A n| ≤ 1/scale := by
  have hp := pi_pos
  have hs := scale_pos
  have h : (0:ℝ) < divi := by unfold divi; push_cast; positivity
  have he := div_le_div_of_nonneg_right (floor_cost (i:=num A n) h) scale_pos.le
  rw [← abs_of_pos scale_pos,← abs_div,sub_div,abs_of_pos scale_pos] at he
  have hh : (num A n:ℝ)/divi/scale = (n:ℝ)/scale*slope A n := by
    unfold num divi slope evaluate factor
    push_cast
    ring
  rw [hh] at he
  exact he

theorem height_error {P : ℝ → ℝ} (hg : Bridge.Frame P F y) (hs : s ∈ Ioc 0 Real.pi)
    (hn : Close s n) (he : |mellinQ P (centerZ s) - evaluate A (index n)| ≤ 1/2^197) :
    |F s - height A n| ≤ 1/2^192 := by
  refine (abs_sub_le _ _ _).trans ((add_le_add (graph hg hs hn he) (gr_floor _ _)).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_right (hs.2.trans Real.pi_lt_four.le)
    (by positivity)) le_rfl).trans (by norm_num [scale])

theorem heights (hs : s ∈ Ioc 0 Real.pi) (hn : Close s n) :
    |initialNewtonProfile s - height Density.a2 n| ≤ 1/2^192 ∧
    |Solo.F s - height Density.a3 n| ≤ 1/2^192 :=
  ⟨height_error Bridge.frame2 hs hn (center_values hs hn).1,
   height_error Bridge.frame3 hs hn (center_values hs hn).2⟩

end
end VortexM2.GlobalQ
