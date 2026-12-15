import VortexM2.GramThreeCap

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}
variable {r : ℕ} {A T : Op} {C D Z : ℝ}

open Low
def A3 (e : Low.e3) : Op := (V Solo.correction).comp (E3 e)

theorem three_op (h : Solo.Center) (hb : Solo.Bound) :
    let e := thirdCenter h
    Function.Injective (A3 e) ∧
    ‖identity - (A3 e).comp (J (by decide : 2 ≤ 3) c3_sum)‖ ≤ 17/20 := by
  intro e
  have hm := Solo.profile_F.cont.measurable
  have hr := physical_int (m := 3) (by decide) hm Solo.cap_F
  have he : ∀ f x, (T3 e f).1 x = pair (Solo.R x) f := fun f x => physical_row 3 Solo.F x f
  have hz := defect Solo.correction (joint_physical 3 hm) hr he (Solo.error_bound e hb)
  obtain ⟨hl,hr',_⟩ := Low.diagonal (m := 3) (c := c3) (a := 88/1000) (Y := 24/100000000000)
    (C := 700) (by decide) c3_sum (by norm_num) e
  constructor
  · have hv : Function.Injective (V Solo.correction) :=
      Rank.inject Solo.correction.U Solo.correction.W (Rank.onto (hz.trans_lt (by norm_num)))
    apply hv.comp
    intro x y hxy
    exact (DFunLike.congr_fun hr' x).symm.trans
      ((congrArg (Low.D (by decide : 2 ≤ 3) c3_sum) hxy).trans (DFunLike.congr_fun hr' y))
  have hf : (E3 e).comp (J (by decide : 2 ≤ 3) c3_sum) = identity + T3 e := by
    apply ContinuousLinearMap.ext
    intro x
    change E3 e (Low.D (by decide : 2 ≤ 3) c3_sum x + integralOp (by decide : 2 ≤ 3) c3_sum x) =
      x + E3 e (integralOp (by decide : 2 ≤ 3) c3_sum x)
    rw [map_add]
    exact congrArg (· + _) (DFunLike.congr_fun hl x)
  rw [A3,ContinuousLinearMap.comp_assoc,hf]
  exact hz

end
end VortexM2.Gram
