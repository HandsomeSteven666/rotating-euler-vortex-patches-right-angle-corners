import VortexM2.StemPhase

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem root3 :
    |(sineCode:ℝ)/2^120-Real.sqrt 3/2| ≤ 1/2^120 := by
  have hh : (Real.sqrt 3/2)^2 = (3:ℝ)/4 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply le_of_sq_le_sq _ (by norm_num [sineCode])
    rw [hh]
    norm_num [sineCode]
  · rw [sub_le_iff_le_add,← sub_le_iff_le_add']
    apply le_of_sq_le_sq _ (by positivity)
    rw [hh]
    norm_num [sineCode]

def seed (m j : ℕ) : ℂ := ⟨(realInit m j:ℝ)/2^120,(imagInit m j:ℝ)/2^120⟩

theorem phase_zero (m j : ℕ) :
    phase m j 0 = 2*((2*Real.pi*j+Real.pi)/m) := by
  simp [phase,Orbit.angle,Grove.angle]

theorem start_correct (hm : m ∈ Icc 2 3) (hj : j < m) :
    ‖seed m j-trueValue m j 0‖ ≤ 1/2^120 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [seed,trueValue,phase_zero,Complex.sub_re,Complex.sub_im,polarUnit]
  obtain ⟨hl,hu⟩ := hm
  interval_cases m <;> interval_cases j
  · norm_num [realInit,imagInit,unit,show 2*(Real.pi/2)=Real.pi by ring]
  · rw [show 2*((2*Real.pi*(↑(1:ℕ):ℝ)+Real.pi)/↑(2:ℕ)) = Real.pi+2*Real.pi by push_cast;ring,
      Real.cos_add_two_pi,Real.sin_add_two_pi]
    norm_num [realInit,imagInit,unit]
  · rw [show 2*((2*Real.pi*(↑(0:ℕ):ℝ)+Real.pi)/↑(3:ℕ)) = Real.pi-Real.pi/3 by push_cast;ring,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
    norm_num [realInit,imagInit]
    convert root3 using 3 <;> norm_num
  · rw [show 2*((2*Real.pi*(↑(1:ℕ):ℝ)+Real.pi)/↑(3:ℕ)) = 2*Real.pi by push_cast;ring,
      Real.cos_two_pi,Real.sin_two_pi]
    norm_num [realInit,imagInit,unit]
  · rw [show 2*((2*Real.pi*(↑(2:ℕ):ℝ)+Real.pi)/↑(3:ℕ)) = Real.pi/3+Real.pi+2*Real.pi
        by push_cast;ring,
      Real.cos_add_two_pi,Real.sin_add_two_pi,Real.cos_add_pi,Real.sin_add_pi,
      Real.cos_pi_div_three,Real.sin_pi_div_three]
    norm_num [realInit,imagInit]
    rw [neg_div,neg_add_eq_sub,abs_sub_comm]
    convert root3 using 3 <;> norm_num

end
end VortexM2.Stem
