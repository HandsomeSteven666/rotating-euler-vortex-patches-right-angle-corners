import VortexM2.FastQAccum

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}
open Fine (scale scale_pos)
variable {H : Poly} {j : ℕ} {α β : ℤ} {e : List ℕ}

def reduced (n : ℤ) := (n:ℝ) / ten

def out (e : List ℕ) (j : ℕ) := (edge e j:ℝ) / 2^96

theorem ten_pos : (0:ℝ) < ten := by norm_num [ten]

theorem unit_pos : (0:ℝ) < unit := by unfold unit; positivity

theorem zi_pos (hj : j < 176) : (0:ℝ) < Fine.zi j := by
  have ht : 0 < Fine.zi j := (Fine.gridCheck ⟨j,hj⟩).1
  exact_mod_cast ht

theorem denom_pos (hj : j < 176) : (0:ℝ) < denom j := by
  unfold denom
  push_cast
  have ha := ten_pos
  have hb := unit_pos
  have hc := zi_pos hj
  have hd := norm_size
  positivity

theorem num_eq (hm : H.length ≤ 32) (hj : j < 176)
    (he : midpoint e j = run c (Fine.zi j)) :
    (num H α β e j:ℝ) =
      PlaneFit.correction (q c) H (reduced α) (reduced β) j * (denom j:ℝ) := by
  unfold num denom
  push_cast
  rw [acc_eq hm, he, PlaneFit.correction, PlaneFit.factor, q, reduced, reduced, Fine.param]
  have ha := ten_pos
  have hb := unit_pos
  have hc := zi_pos hj
  have hs := scale_pos
  field_simp
  ring

theorem edge_error (hm : H.length ≤ 32) (hj : j < 176)
    (ht : passes c H α β e j = true) :
    |PlaneFit.correction (q c) H (reduced α) (reduced β) j - out e j| ≤ 1/2^96 := by
  rw [passes,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ht
  have he : |(num H α β e j:ℝ)*2^96 - (edge e j:ℝ) * (denom j:ℝ)| ≤ (denom j:ℝ) :=
    by exact_mod_cast ht.2
  rw [num_eq hm hj ht.1, mul_right_comm, ← sub_mul,abs_mul,abs_of_pos (denom_pos hj)] at he
  have hh := le_of_mul_le_mul_right (he.trans_eq (one_mul _).symm) (denom_pos hj)
  rw [out, ← mul_div_cancel_right₀ (PlaneFit.correction (q c) H (reduced α) (reduced β) j)
    (by positivity : (2:ℝ)^96 ≠ 0), ← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^96)]
  exact div_le_div_of_nonneg_right hh (by positivity)

end
end VortexM2.FastQ
