import VortexM2.CornerKnots

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

/-- Explicit knot evaluation avoids subtracting nearly equal numbers
in the inverse of the parabolic map. The input is a positive knot. -/
def invArg (u : ℝ) := Real.exp (1-((Real.sin (u*Real.pi/2))^2)⁻¹)
def angle (u : ℝ) := Real.pi*invArg u/(1+Real.sqrt (1-invArg u))

theorem invArg_coord (hs : s ∈ Ioc 0 Real.pi) : invArg (hatCoord s) = centerArg s := by
  obtain ⟨hz,h1⟩ := centerZ_range hs.1 hs.2
  have he : hatCoord s*Real.pi/2 = Real.arcsin (Real.sqrt (centerZ s)) := by
    unfold hatCoord
    field_simp
  rw [invArg,he,Real.sin_arcsin (by linarith [Real.sqrt_nonneg (centerZ s)])
    (Real.sqrt_le_one.mpr h1),Real.sq_sqrt hz.le,centerZ,if_neg hs.1.ne',inv_inv,
    sub_sub_cancel,Real.exp_log (centerArg_pos hs.1 hs.2)]

theorem angle_coord (hs : s ∈ Ioc 0 Real.pi) : angle (hatCoord s) = s := by
  have ha : 0 ≤ 1-s/Real.pi := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hs.2)
  rw [angle,invArg_coord hs,centerArg_comp_square,Real.sqrt_sq ha,
    div_eq_iff (by linarith : 1+(1-s/Real.pi) ≠ 0),centerArg,centerA]
  field_simp
  ring

theorem explicit_point (g : HatMesh) (i : FiniteCert.Idx) :
    (g.point i : ℝ) = angle (g.knot (i.val+1)) := by
  rw [← g.at_point,angle_coord ⟨point_pos g i,(g.point i).2.2⟩]

#print axioms explicit_point

end
end VortexM2.Corner
