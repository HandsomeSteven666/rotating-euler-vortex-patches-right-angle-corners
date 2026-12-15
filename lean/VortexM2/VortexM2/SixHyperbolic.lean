import VortexM2.SixMoment

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem expT : Real.exp level ∈ Icc (4480/1000) (4482/1000) := by
  have he := Arch.exp_bounds (arg := (3/2))
    (l := 4480/1000) (h := 4482/1000) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  simpa [level,Probe.level,roof] using he

theorem expT2 : Real.exp (2*level) ∈ Icc (2008/100) (201/10) := by
  have he := Arch.exp_bounds (arg := (2*(3/2)))
    (l := 2008/100) (h := 201/10) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  simpa [level,Probe.level,roof] using he

theorem expR : Real.exp roof ∈ Icc (29) (30) := by
  have he := Arch.exp_bounds (arg := (17/5))
    (l := 29) (h := 30) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  simpa [level,Probe.level,roof] using he

theorem expR2 : Real.exp (2*roof) ∈ Icc (897) (899) := by
  have he := Arch.exp_bounds (arg := (2*(17/5)))
    (l := 897) (h := 899) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  simpa [level,Probe.level,roof] using he


def sec (x : ℝ) := 1/Real.cosh x
def wave (y : ℝ) := sec (y-level)
def bend (y : ℝ) := (wave y)^2
def crest (y : ℝ) := sec (roof-y)
def mark (y : ℝ) := shift * (Real.sinh y / (kernelN Real.pi y)^2)

theorem sec_pos (x : ℝ) : 0 < sec x := by unfold sec; positivity
theorem sec_le (x : ℝ) : sec x ≤ 1 := (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh x)

theorem sec_id (x y : ℝ) : sec (y-x) =
    2*Real.exp x*(1-coord y)^3 / (1+Real.exp (2*x)*((1-coord y)^3)^2) := by
  rw [← e_coord,sec,Real.cosh_eq,neg_sub,Real.exp_sub,Real.exp_sub,Real.exp_neg,
    two_mul x,Real.exp_add]
  field_simp
  ring

theorem mark_id (y : ℝ) : mark y =
    2*shift*(1-coord y)^3*(1-(1-coord y)^3)/(1+(1-coord y)^3)^3 := by
  have he : kernelN Real.pi y = (1+Real.exp (-y))^2/(Real.exp (-y)*2) := by
    rw [← Barrier.N_form,kernelN,kernelN,Real.cosh_neg]
  have hh : Real.sinh y = (1-Real.exp (-y)^2)/(2*Real.exp (-y)) := by
    rw [Real.sinh_eq,Real.exp_neg]
    field_simp
    ring
  rw [← e_coord,mark,he,hh]
  field_simp
  ring

end
end VortexM2.Six
