import VortexM2.ShelfControl

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Exchange (cut corner)
open Margin (w)
variable {M A B H L : ℝ}

def guard (m : ℕ) (F P : ℝ → ℝ) (M L s t : ℝ) :=
  2*Fold.major P s*(4+L) + (8*s+8*Real.pi)*|P t| + 12*Fold.major P t +
  (Fold.major P s + s*M)*|Prism.kernel m F s t|

variable (h : Control m F P M A B H L)
include h

theorem Control.head (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |Prism.head m F P s t| ≤ 2*Fold.major P s*(4+L) := by
  rw [Prism.head,abs_mul,abs_mul,abs_mul,abs_of_pos two_pos,mul_comm s (P s)]
  have he := (abs_add_le _ _).trans
    (add_le_add (Prism.bounded (h.order.hf.range s hs)) (h.front t ht))
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (h.order.weight ht)) he
    (abs_nonneg _) (by unfold Fold.major;positivity)

theorem Control.side (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |Prism.side m F P s t| ≤ (8*s+8*Real.pi)*|P t| := by
  rw [Prism.side,abs_mul,abs_mul,abs_mul,abs_of_pos two_pos]
  have hv : |s*F t| ≤ s*4 := by
    rw [abs_mul,abs_of_pos hs.1]
    exact mul_le_mul_of_nonneg_left (Prism.bounded (h.order.hf.range t ht)) hs.1.le
  have he := (abs_add_le _ _).trans (add_le_add hv (weighted hs (h.order.hf.range s hs)))
  exact (mul_le_mul (mul_le_of_le_one_right (by positivity) (h.order.weight hs))
    he (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Control.diff (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |Exchange.changeWeight m F P s t| ≤ Fold.major P s + s*M := by
  have ha : |P s*w m F t| ≤ |P s| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h.order.weight ht)
  have hb : |P t*w m F s| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.order.weight hs)).trans (h.point t ht)
  rw [Exchange.changeWeight,abs_mul,abs_of_pos hs.1,Fold.major,abs_mul,abs_of_pos hs.1]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ha hb))
    hs.1.le).trans_eq (by ring)

theorem Control.le (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |Exchange.kernel m F P (cut m) (corner m) s t| ≤ guard m F P M L s t := by
  have he : Exchange.kernel m F P (cut m) (corner m) s t =
      Prism.head m F P s t - Prism.side m F P s t +
      2*(P t*height m (F t))*(w m F s*(s*kernelU s (F s))) -
      Exchange.changeWeight m F P s t*Prism.kernel m F s t := by
    unfold Exchange.kernel Prism.kernel Prism.head Prism.side
    ring
  rw [he,guard]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (h.head hs ht) (h.side hs ht)))
      (h.height_le hs ht))) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.diff hs ht) (abs_nonneg _)

end
end VortexM2.Shelf
