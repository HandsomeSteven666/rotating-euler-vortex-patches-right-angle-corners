import VortexM2.TangentScale
import VortexM2.TangentPair

open Set MeasureTheory Filter
namespace VortexM2.Tangent
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Primitive (rad)

theorem primary_error (hm : m ∈ Icc 2 3) (hg : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hl : d ≤ 1/2^108) (hf : 1/2^300 ≤ d/2^100) (hs : Retained d s) (hw : s ≤ 96*d) :
    |Wing.principal m F d s-planar F d s| ≤ 3*2^32 := by
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hp := hd.1
  rw [Wing.principal,plane_eq hm hs hp,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/d^2)]
  refine (mul_le_mul_of_nonneg_left (paired hm hg hd hl hf hs hw) (by positivity)).trans ?_
  rw [show (m:ℝ)/d^2*(2^32*d^2) = m*2^32 by field_simp;ring]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem total_error (hm : m ∈ Icc 2 3) (hg : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hl : d ≤ 1/2^108) (hf : 1/2^300 ≤ d/2^100) (hs : Retained d s) (hw : s ≤ 96*d) :
    |shortDensity m F d s-planar F d s| ≤ 2^34 := by
  have h0 : d ≤ 1/2^80 := hl.trans (by norm_num)
  have h1 : d ≤ 1/16 := h0.trans (by norm_num)
  have he := Wing.replacement_error hm hg hd hs.phase h1 0
  have hi := Wing.only_main hm.1 h0 F
  rw [Wing.density,if_pos h1,Wing.order,if_pos h0] at hi
  rw [hi,Wing.cost,pow_zero,mul_one] at he
  exact (abs_sub_le _ _ _).trans
    ((add_le_add he (primary_error hm hg hd hl hf hs hw)).trans (by norm_num))

def density (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  if d ≤ 1/2^108 then planar F d else Wing.fast m F d

theorem error (hm : m ∈ Icc 2 3) (hg : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hf : 1/2^300 ≤ d/2^100) (q : Grids d) :
    |q.eval (shortDensity m F d)-q.eval (density m F d)| ≤ logCost := by
  unfold density
  split
  · next hl =>
    refine le_trans (b:=96*d*2^34) ?_ (by unfold logCost;linarith only [hl])
    apply interval_cost hd (by positivity)
    · exact q.first.change fun _ _ hs => total_error hm hg hd hl hf (before hd hs)
        (hs.2.trans ((trim hd).left.le.trans (by linarith only [hd.1])))
    exact q.second.change fun h _ hs => total_error hm hg hd hl hf (after hd h hs)
      (hs.2.trans (min_le_left _ _))
  exact Wing.fast_error hm hg hd q

end
end VortexM2.Tangent
