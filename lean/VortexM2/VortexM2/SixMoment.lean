import VortexM2.SixPrefixes

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def coord (y : ℝ) := 1-weight 6 y
def gain (f : ℝ → ℝ) (y : ℝ) := weight 6 y*f (coord y)

theorem coord_ok (hy : y ∈ Icc 0 roof) : coord y ∈ Icc 0 (17/25) := by
  have h := wR.1.trans (Vertical.wanti (by decide : 1 ≤ 6) hy.2)
  exact ⟨sub_nonneg.mpr (weight_le 6 hy.1),by unfold coord; linarith only [h]⟩

theorem e_coord (y : ℝ) : Real.exp (-y) = (1-coord y)^3 := by
  rw [coord,sub_sub_cancel,weight,← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem int_gain {f g : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ x, HasDerivAt g (3*f x) x) (hg : g 0 = 0) (z : ℝ) :
    IntervalIntegrable (gain f) volume 0 z ∧
    (∫ y in (0:ℝ)..z, gain f y) = g (coord z) := by
  have i : Continuous (gain f) := (weight_cont _).mul
    (hf.comp (continuous_const.sub (weight_cont _)))
  have h (y : ℝ) : HasDerivAt (fun y => g (coord y)) (gain f y) y := by
    unfold gain coord
    convert (hd _).comp y ((dw 6 y).const_sub 1) using 1
    push_cast
    ring
  have j := i.intervalIntegrable (μ := volume) 0 z
  exact ⟨j,by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y) j,
    show coord 0 = 0 by simp [coord,weight],hg,sub_zero]⟩

theorem rangeT : coord level ∈ Icc (39346/100000) (39347/100000) := by
  unfold coord
  constructor <;> linarith only [wT.1,wT.2]

theorem rangeP : coord seam ∈ Icc (60015/100000) (60016/100000) := by
  unfold coord
  constructor <;> linarith only [wP.1,wP.2]

theorem rangeR : coord roof ∈ Icc (67804/100000) (67805/100000) := by
  unfold coord
  constructor <;> linarith only [wR.1,wR.2]

end
end VortexM2.Six
