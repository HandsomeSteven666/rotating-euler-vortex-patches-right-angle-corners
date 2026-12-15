import VortexM2.PoleProfile
import VortexM2.AngleResidual

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem difference (hs : s ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 Real.pi) (hsd : s ≤ d) :
    graph c4 0 d - graph c4 0 s ≤ 106/100*(centerA d-centerA s) := by
  have ac : Continuous centerA := continuous_iff_continuousAt.mpr fun x => (centerA_deriv x).continuousAt
  have gc := (Low.profile Arc.shape4.small mem).cont
  have hh (x : ℝ) (hx : x ∈ interior (Icc 0 Real.pi)) :
      HasDerivAt (graph c4 0) ((1-x/Real.pi)*monoExpr c4 (centerZ x)) x ∧
      0 ≤ 1-x/Real.pi ∧ monoExpr c4 (centerZ x) ≤ 106/100 := by
    rw [interior_Icc] at hx
    exact ⟨Arc.actual_deriv c4 hx,sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hx.2.le),
      LongArc.deriv4 ⟨(centerZ_range hx.1 hx.2.le).1,centerZ_lt_one_interior hx.1 hx.2⟩⟩
  have h : MonotoneOn (fun x => 106/100*centerA x-graph c4 0 x) (Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuous_const.mul ac).sub gc).continuousOn
    · exact fun x hx => (((centerA_deriv x).const_mul _).sub (hh x hx).1).differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨hf,ha,he⟩ := hh x hx
    rw [(((centerA_deriv x).const_mul (106/100)).sub hf).deriv]
    linarith only [mul_le_mul_of_nonneg_left he ha]
  linarith only [h hs hd hsd]

def Bound (c s d : ℝ) :=
  (center d-center s)^2 ≤ Real.pi^2/4 * c^2 * (coord s-coord d)^2 * (coord s+coord d)^2

theorem bound_of_abs (h : |center d-center s| ≤ k*|centerA d-centerA s|) : Bound k s d := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_abs,base,base] at he
  unfold Bound
  linarith only [he]

theorem near (hs : s ∈ Ioc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi) :
    Bound (106/100) s d := by
  have hx : s ∈ Icc 0 Real.pi := ⟨hs.1.le,hs.2⟩
  have hy : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  apply bound_of_abs
  have h : Monotone center := Angle.graph_mono Arc.shape4
  rcases le_total s d with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (h he))]
    exact (difference hx hy he).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h he)),abs_sub_comm (centerA d)]
  exact (difference hy hx he).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end
end VortexM2.Pole
