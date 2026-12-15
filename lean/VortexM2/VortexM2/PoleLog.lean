import VortexM2.PoleNumerator

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def bound (u : ℝ) := u-3*u^2/(12+4*u)

theorem log_bound (hu : 0 ≤ u) : 2*Real.log (1+u/2) ≤ bound u := by
  have h := Edge.growth (f := fun x => 2*Real.log (1+x/2)) (g := bound) hu (by
    intro x hx
    have hp := hx.1
    have he : 0 < 1+x/2 := by positivity
    have ht : 0 < 12+4*x := by positivity
    refine ⟨_,_,((((hasDerivAt_id' x).div_const 2).const_add 1).log he.ne').const_mul 2,
      (hasDerivAt_id' x).sub (((hasDerivAt_pow 2 x).const_mul 3).div
        (((hasDerivAt_id' x).const_mul 4).const_add 12) ht.ne'),?_⟩
    norm_num
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_nonneg hp 3])
  simpa [bound] using h

theorem log_two (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ u) :
    Real.log (1+a)+Real.log (1+b) ≤ bound u := by
  have hp : 0 ≤ u := by linarith
  apply le_trans _ (log_bound hp)
  rw [← Real.log_mul (by positivity) (by positivity),
    ← show (↑(2:ℕ):ℝ)=2 by norm_num,← Real.log_pow]
  apply Real.log_le_log (by positivity)
  push_cast
  linarith only [sq_nonneg (a-b),h,pow_le_pow_left₀ (add_nonneg ha hb) h 2]

theorem log_one (ha : 0 < gap s) (y : ℝ) :
    Real.log (kernelN s y) - Real.log (kernelN s 0) =
      Real.log (1+(Real.cosh y-1)/gap s) := by
  have he : 0 < kernelN s y :=
    (by rw [Ceiling.radial]; linarith only [ha,Real.one_le_cosh y])
  rw [show kernelN s 0 = gap s by simp [kernelN,gap],← Real.log_div he.ne' ha.ne',
    Ceiling.radial,add_div,div_self ha.ne']

end
end VortexM2.Pole
