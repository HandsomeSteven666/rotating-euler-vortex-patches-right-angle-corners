import VortexM2.ShelfLogs
import VortexM2.ShelfSolo

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Exchange (cut corner)
open Margin (w)
variable {M A B H L : ℝ}

structure Control (m : ℕ) (F P : ℝ → ℝ) (M A B H L : ℝ) : Prop where
  order : Prism.Order m F
  source : ∀ s ∈ Ioc 0 Real.pi, Axis.Source m s (F s)
  size : Fold.Size P A
  size0 : Span.Size P
  integral : (∫ t, |P t| ∂phaseMeasure) ≤ B
  point : ∀ t ∈ Ioc 0 Real.pi, |P t| ≤ M
  norm : ∀ s ∈ Ioc 0 Real.pi, (∫ t, |Prism.kernel m F s t| ∂phaseMeasure) ≤ H
  front : ∀ t ∈ Ioc 0 Real.pi, |Real.log (max (kernelN t (F t)) (Clip.limit (corner m)))| ≤ L
  positive : 0 ≤ M ∧ 0 ≤ H ∧ 0 ≤ L

theorem control2 : Control 2 Scalar.old (Dozen.ratio 0) 12615 (102/5) 364 13 32 :=
  ⟨Prism.two,Axis.source2,Fold.size2 0,Span.size2,Span.size2.bound,
    fun _ ht => (Exchange.ratio_cap 0 ht).1,fun _ hs => Prism.absolute_two hs,
    fun _ ht => Prism.front_log _ _ (Ridge.data2.range _ ht),by norm_num⟩

theorem control3 : Control 3 Solo.F Solo.ratio 10 (21/10) 3 10 21 :=
  ⟨Prism.three,Axis.source3,Fold.size3,Span.size3,ratio_int,fun _ ht => Prism.solo_ratio ht,
    fun _ hs => Prism.absolute_three hs,fun _ ht => narrow_log _ (Ridge.data3.range _ ht),
    by norm_num⟩

variable (h : Control m F P M A B H L)
include h

theorem Control.weighted_flux (hs : s ∈ Ioc 0 Real.pi) :
    |w m F s*(s*kernelU s (F s))| ≤ 3 := by
  have g := h.source _ hs
  have hp : 0 ≤ w m F s := (Real.exp_pos _).le
  have hu : 0 ≤ kernelU s (F s) := add_nonneg zero_le_one
    (div_nonneg (Real.sinh_nonneg_iff.mpr g.pos) g.npos.le)
  rw [abs_of_nonneg (mul_nonneg hp (mul_nonneg hs.1.le hu)),← mul_assoc,mul_comm (w m F s) s]
  exact Span.weight3 g

theorem Control.height_le (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |2*(P t*height m (F t))*(w m F s*(s*kernelU s (F s)))| ≤ 12*Fold.major P t := by
  have hp := ht.1
  rw [Fold.major,abs_mul (P t) t,abs_of_pos hp]
  rw [abs_mul,abs_mul,abs_mul (P t),abs_of_pos two_pos]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.order.height ht) (abs_nonneg _)) two_pos.le) (h.weighted_flux hs) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)

end
end VortexM2.Shelf
