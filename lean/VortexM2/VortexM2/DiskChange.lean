import VortexM2.DiskProfile

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

theorem q_error (ht : audit A = true) (hz : region Z) : ‖q A Z - 1‖ ≤ 1/40 := by
  rw [q,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul]
  exact (mul_le_mul hz.1 (poly_le ht hz) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem q_diff (ht : audit A = true) (hx : region X) (hz : region Z) :
    ‖q A X - q A Z‖ ≤ 2*‖X-Z‖ := by
  rw [q,q,show (1:ℂ)-X*poly A X-(1-Z*poly A Z) =
    -((X-Z)*poly A X+Z*(poly A X - poly A Z)) by ring,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (poly_le ht hx) (norm_nonneg _))
    (mul_le_mul hz.1 (poly_diff ht hx hz) (norm_nonneg _) (by norm_num))).trans ?_
  linarith only [norm_nonneg (X-Z)]

def parameter (Z : ℂ) : Prop := ‖254*Z-1‖ ≤ 5/4
def shift (Z V : ℂ) := Z / (1-Z*V)

theorem small (hz : parameter Z) : ‖Z‖ ≤ 1/112 := by
  have he := norm_add_le (254*Z-1) 1
  rw [sub_add_cancel,norm_mul,Complex.norm_ofNat,norm_one] at he
  unfold parameter at hz
  linarith only [he,hz]

theorem near (hz : parameter Z) : ‖88*Z-1‖ ≤ 11/10 := by
  have he := norm_sub_le (88*(254*Z-1)) (166:ℂ)
  rw [show 88*(254*Z-1)-166 = 254*(88*Z-1) by ring,norm_mul,norm_mul,
    Complex.norm_ofNat,Complex.norm_ofNat,Complex.norm_ofNat] at he
  unfold parameter at hz
  linarith only [he,hz]

theorem in_region (hz : parameter Z) : region Z :=
  ⟨(small hz).trans (by norm_num),(near hz).trans (by norm_num)⟩

end
end VortexM2.Disk
