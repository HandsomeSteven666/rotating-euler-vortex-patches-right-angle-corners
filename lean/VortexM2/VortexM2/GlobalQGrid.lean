import VortexM2.GlobalQGraph
import VortexM2.MomentsPartition

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

variable {i w : ℕ} {h : ℝ}
def point (a h : ℝ) (i : ℕ) (l : Fin 32) :=
  Moments.arg (a+i*h) h (1+gauss32Node l)

def place (k w m i : ℕ) (l : Fin 32) :=
  k + w * (scale*i+Fine.xi l) / (m*scale)

structure Grid (a h : ℝ) (m k w : ℕ) : Prop where
  start : Tail.cut ≤ a
  stop : a + m*h ≤ Real.pi
  step : 0 < h
  short : h ≤ 1
  base : (k:ℝ)/scale = a
  width : |(m:ℝ)*h - (w:ℝ)/scale| ≤ tol*a/2

theorem point_eq (a h : ℝ) (i : ℕ) (l : Fin 32) :
    point a h i l = a + h*(i+gauss32Node l) := by unfold point Moments.arg; ring

theorem point_range (hw : Grid a h m k w) (hi : i < m) (l : Fin 32) :
    point a h i l ∈ Icc a Real.pi := by
  have hl := gauss32Node_interior l
  have iu : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  rw [point_eq]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hw.step.le (add_nonneg (Nat.cast_nonneg _) hl.1.le)),?_⟩
  refine le_trans (add_le_add le_rfl ?_) hw.stop
  rw [mul_comm (m:ℝ)]
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hl.2.le).trans iu) hw.step.le

theorem rounding (k w : ℕ) (hi : i < m) (l : Fin 32) :
    |(k:ℝ)/scale + (w:ℝ)/scale/m*(i+Fine.node l) - (place k w m i l:ℝ)/scale| ≤
      1/scale := by
  have hm : 0 < m := Nat.zero_lt_of_lt hi
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  have hp := scale_pos
  have h₀ : 0 < scale := by exact_mod_cast hp
  have he := div_le_div_of_nonneg_right (LogFit.div_error (w*(scale*i+Fine.xi l))
    (mul_pos hm h₀)) hp.le
  rw [← abs_of_pos hp,← abs_div,sub_div,abs_of_pos hp] at he
  rw [place,Nat.cast_add,add_div,add_sub_add_left_eq_sub,Fine.node]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at he
  convert he using 3
  field_simp
  ring

end
end VortexM2.GlobalQ
