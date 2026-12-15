import VortexM2.SoloProxy

open Set MeasureTheory
namespace VortexM2.Solo
open Rank Scalar Low
noncomputable section
variable {d s : ℝ}

theorem near (hd : d ∈ Ioc 0 Real.pi) (s : ℝ) :
    |defect d s| ≤ |flat d s| + |d * B d| * |q s - proxy s| := by
  have ha : 0 < d+1/8 := add_pos hd.1 (by norm_num)
  have hu : |u d| ≤ 1 := by
    rw [u,abs_of_pos (div_pos hd.1 ha),div_le_iff₀ ha,one_mul]
    exact le_add_of_nonneg_right (by norm_num)
  have he : defect d s = flat d s - d * B d * u d * (q s - proxy s) := by
    unfold defect flat
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_mul (d * B d)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hu) (abs_nonneg _)

theorem combine (e : Low.e3) (hg : Gap) (hf : Flat) : Bound := by
  intro d hd
  have hi : Integrable (fun s => |defect d s|) phaseMeasure :=
    ((raw_int hd).sub ((q_int e).const_mul (d * B d * u d))).abs
  have hj : Integrable (fun s => |flat d s|) phaseMeasure :=
    ((raw_int hd).sub (proxy_int.const_mul (d * B d * u d))).abs
  have hk : Integrable (fun s => |d * B d| * |q s - proxy s|) phaseMeasure :=
    ((q_int e).sub proxy_int).abs.const_mul _
  refine (integral_mono hi (hj.add'' hk) (near hd)).trans ?_
  rw [integral_add hj hk,integral_const_mul]
  exact (add_le_add (hf d hd) (mul_le_mul_of_nonneg_left hg (abs_nonneg _))).trans_eq (by ring)

theorem scalar (hc : Center) (hs : Size) (hg : Gap) (hf : Flat) : Rank.ThreeRows :=
  rows hc hs (combine (thirdCenter hc) hg hf)

#print axioms scalar

end
end VortexM2.Solo
