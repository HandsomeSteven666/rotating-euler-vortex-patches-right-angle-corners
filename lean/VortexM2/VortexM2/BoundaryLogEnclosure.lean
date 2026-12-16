import VortexM2.BoundaryLogArea
import VortexM2.BoxesGuard

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

open MomentSum (den)
variable {A : Wall.Poly} {C : ℕ → ℤ} {α : ℤ}

theorem scaled (m : ℕ) (hm : 2 ≤ m) : |Tail.rate m| ≤ 1 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hv := two_pos.trans_le hp
  rw [Tail.rate,abs_of_pos (by positivity),div_le_iff₀ hv,one_mul]
  exact hp

set_option exponentiation.threshold 2048 in
theorem offset_cost {x : ℤ} (h : Boxes.Near 7840 x α) :
    |MomentSum.value x - (α:ℝ)/2^96| ≤ 1/10^20 := by
  have hp : (0:ℝ) < den := MomentSum.den_pos
  have he : (den:ℝ) = (Boxes.stride:ℝ)*2^96 := by
    norm_num [den,Fine.scale,Boxes.stride]
  have hj : (0:ℝ) < Boxes.stride := by norm_num [Boxes.stride]
  have hb : |(x:ℝ)-(α:ℝ)*(Boxes.stride:ℝ)| ≤ 7840*(Boxes.stride:ℝ) := by
    unfold Boxes.Near at h
    exact_mod_cast h
  have hk : 0 < (Boxes.stride:ℝ)*2^96 := he ▸ hp
  rw [MomentSum.value,he,show (α:ℝ)/2^96 = (α:ℝ)*Boxes.stride/(Boxes.stride*2^96:ℝ) by
    rw [mul_comm (α:ℝ),mul_div_mul_left _ _ hj.ne'],← sub_div,abs_div,
    abs_of_pos hk,div_le_iff₀ hk]
  refine hb.trans ?_
  rw [mul_left_comm]
  rw [mul_comm (7840:ℝ)]
  exact mul_le_mul_of_nonneg_left (by norm_num) hj.le

def target (m : ℕ) (a : ℤ) : ℝ := Tail.rate m * ((a:ℝ)/2^96)

abbrev slack : ℝ := 32/10^14

theorem enclosure (hm : 2 ≤ m) (ht : Atlas.test A = true)
    (hf : Bridge.Frame (Hol.source A) F y)
    (hc : MomentSum.Accurate (Moments.area m F) C) (h : Boxes.Near 7840 (MomentSum.total C) α) :
    |areaMean m F-target m α| ≤ slack := by
  have hi : |areaMean m F-Density.constA m F| ≤ 70*Tail.cut := by
    rw [areaMean,Density.constA,← Primitive.area_eq (by omega : 1 ≤ m) Bridge.cp,
      ← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (scaled m hm)).trans (initial m hf)
  have hj : |Moments.fixedA m F-target m α| ≤ 1/2^43 + 1/10^20 := by
    rw [Moments.fixedA,target,← mul_sub,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (scaled m hm)).trans ?_
    exact (abs_sub_le _ (MomentSum.value (MomentSum.total C)) _).trans (add_le_add (MomentSum.total_cost hc) (offset_cost h))
  refine (abs_sub_le _ (Density.constA m F) _).trans ((add_le_add hi
    ((abs_sub_le _ (Moments.fixedA m F) _).trans
    (add_le_add (Moments.fixedA_bound ht hf hm) hj))).trans ?_)
  norm_num [slack,Tail.cut]

end
end VortexM2.BoundaryLog
