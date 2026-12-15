import VortexM2.SoloDensity

open Set MeasureTheory
namespace VortexM2.Solo
open Rank Scalar Low
noncomputable section
variable {d s : ℝ}

def u (d : ℝ) := d / (d + 1/8)

def basis : WeightedBanach :=
  ⟨⟨fun d => u d,by
    apply continuous_subtype_val.div (continuous_subtype_val.add continuous_const)
    intro t
    exact (add_pos_of_nonneg_of_pos t.2.1 (by norm_num : (0:ℝ) < 1/8)).ne'⟩,by
      change u 0 = 0
      simp [u]⟩

def correction : Factors 1 := ⟨fun _ => basis,fun _ => v,fun _ => v_int⟩

theorem kernel (d : PhaseInterval) (s : ℝ) :
    correction.kernel d s = u d * v s := by
  rw [Factors.kernel,Fin.sum_univ_one]
  rfl

def Size : Prop := (∫ s, |v s| ∂phaseMeasure) ≤ 5/2

theorem size_bound (h : Size) : Mass correction.kernel (7/2-1) := by
  intro x
  have hd : 0 < (x:ℝ)+1/8 := add_pos_of_nonneg_of_pos x.2.1 (by norm_num)
  have hu : |u x| ≤ 1 := by
    rw [u,abs_of_nonneg (div_nonneg x.2.1 hd.le),div_le_iff₀ hd,one_mul]
    exact le_add_of_nonneg_right (by norm_num)
  simp_rw [kernel,abs_mul,integral_const_mul]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _) hu).trans
    (le_trans h (by norm_num : (5:ℝ)/2 ≤ 7/2-1))

theorem dne (e : Low.e3) (hd : d ∈ Ioc 0 Real.pi) : d * B d ≠ 0 := by
  have ha : 0 < |diag 3 F d| := lt_of_lt_of_le (by norm_num : (0:ℝ)<88/1000)
    (e.lower ⟨d,hd.1.le,hd.2⟩)
  rw [B_eq (show d ∈ Icc 0 Real.pi from ⟨hd.1.le,hd.2⟩)]
  exact mul_ne_zero (mul_ne_zero (by positivity) (den_pos hd).ne') (abs_pos.mp ha)

end
end VortexM2.Solo
