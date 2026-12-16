import VortexM2.BoxesNear

namespace VortexM2.Boxes
noncomputable section
open MomentSum (block corrected den total passes check)
variable {m n k w i j q : ℕ} {a b c d x y : ℤ} {C D : ℕ → ℤ}

def guard (m : ℕ) (H : Wall.Poly) (α β a b : ℤ) :=
  fits (m*den) (2*(a*stride)) α (2*(7840*stride)) &&
    fits den (corrected H (b*stride)) β (7840*stride)

theorem enclosed {H : Wall.Poly} {α β : ℤ} (ha : Near 7840 x a) (hb : Near 7840 y b)
    (ht : guard m H α β a b = true) : passes m H α β x y = true := by
  rw [guard,Bool.and_eq_true] at ht
  rw [passes,Bool.and_eq_true]
  refine ⟨within ?_ ht.1,within ?_ ht.2⟩
  · rw [← mul_sub,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    unfold Near at ha
    rw [Nat.cast_ofNat] at ha
    exact mul_le_mul_of_nonneg_left ha (by decide)
  · rw [corrected,corrected,add_sub_add_right_eq_sub]
    unfold Near at hb
    rwa [Nat.cast_ofNat] at hb

def u2 : ℤ := 338626967003127419799141496569
def v2 : ℤ := 3209803215276494696266515595503
def u3 : ℤ := 296813707145124293376679528879
def v3 : ℤ := 3400202892883516763057392619699

set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 0

theorem guard2 : guard 2 Density.h2 FastQ.a2 FastQ.b2 u2 v2 = true := by decide +kernel
theorem guard3 : guard 3 Density.h3 FastQ.a3 FastQ.b3 u3 v3 = true := by decide +kernel

def Covered (C D : ℕ → ℤ) (a b : ℤ) : Prop :=
  Near 7840 (total C) a ∧ Near 7840 (total D) b

abbrev Second := Covered (ScaleExp.area Density.a2 2) (ScaleExp.edge Density.a2 2) u2 v2
abbrev Third := Covered (ScaleExp.area Density.a3 3) (ScaleExp.edge Density.a3 3) u3 v3

theorem test2 (h : Second) : ScaleExp.test2 = true :=
  enclosed h.1 h.2 guard2

theorem test3 (h : Third) : ScaleExp.test3 = true :=
  enclosed h.1 h.2 guard3

end
end VortexM2.Boxes
