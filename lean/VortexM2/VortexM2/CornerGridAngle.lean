import VortexM2.CornerGridLog

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

private theorem increasing_zero {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt)
      (fun t ht => hd t (le_of_lt (by simpa [interior_Ici] using ht)))
  exact h0.trans (hmono left_mem_Ici hx hx)

theorem sine_upper (hx : 0 ≤ x) :
    Real.sin x ≤ x - x^3/6 + x^5/120 := by
  have hc (u : ℝ) (hu : 0 ≤ u) : 0 ≤ 1-u^2/2+u^4/24-Real.cos u := by
    refine increasing_zero (f := fun t => 1-t^2/2+t^4/24-Real.cos t)
      (f' := fun t => Real.sin t-(t-t^3/6)) ?_ (by norm_num)
      (fun t ht => sub_nonneg.mpr (sin_cubic_lower ht)) hu
    intro t
    convert (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t) using 1
    norm_num
    ring
  apply sub_nonneg.mp
  refine increasing_zero (f := fun t => t-t^3/6+t^5/120-Real.sin t)
    (f' := fun t => 1-t^2/2+t^4/24-Real.cos t) ?_ (by norm_num) hc hx
  intro t
  convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
    ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t) using 1
  norm_num
  ring

theorem limits {a b L U : ℝ} (hz : centerZ d ∈ Icc a b)
    (hl : x ∈ Icc (0:ℝ) (Real.pi/2)) (hu : y ∈ Icc (0:ℝ) (Real.pi/2))
    (h1 : Real.sin x ≤ Real.sqrt a) (h2 : Real.sqrt b ≤ Real.sin y)
    (hL : L*Real.pi < 2*x) (hU : 2*y < U*Real.pi) : hatCoord d ∈ Ioo L U := by
  have l := Real.arcsin_le_arcsin (h1.trans (Real.sqrt_le_sqrt hz.1))
  have r := Real.arcsin_le_arcsin ((Real.sqrt_le_sqrt hz.2).trans h2)
  rw [Real.arcsin_sin (by linarith [hl.1,Real.pi_pos]) hl.2] at l
  rw [Real.arcsin_sin (by linarith [hu.1,Real.pi_pos]) hu.2] at r
  exact ⟨(lt_div_iff₀ Real.pi_pos).mpr (by linarith only [l,hL]),
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith only [r,hU])⟩

theorem range2 : hatCoord stop ∈ Ioo (933/10000) (1/10) := by
  apply limits (x := 147/1000) (y := 155/1000) log_two_phase
  · constructor <;> linarith [Real.pi_gt_three]
  · constructor <;> linarith [Real.pi_gt_three]
  · exact (Real.sin_le (by norm_num : (0:ℝ) ≤ 147/1000)).trans
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
  · exact le_trans ((Real.sqrt_le_iff).mpr (by constructor <;> norm_num))
      (sin_cubic_lower (by norm_num : (0:ℝ) ≤ 155/1000))
  · linarith [Real.pi_lt_d2]
  linarith [Real.pi_gt_d2]

theorem range34 : hatCoord (1/10000) ∈ Ioo (19756/100000) (1/5) := by
  apply limits (x := 3104/10000) (y := 314/1000) log_two_other
  · constructor <;> linarith [Real.pi_gt_three]
  · constructor <;> linarith [Real.pi_gt_three]
  · exact (sine_upper (by norm_num : (0:ℝ) ≤ 3104/10000)).trans
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
  · exact le_trans ((Real.sqrt_le_iff).mpr (by constructor <;> norm_num))
      (sin_cubic_lower (by norm_num : (0:ℝ) ≤ 314/1000))
  · linarith [Real.pi_lt_d4]
  linarith [Real.pi_gt_d2]

end
end VortexM2.Corner
