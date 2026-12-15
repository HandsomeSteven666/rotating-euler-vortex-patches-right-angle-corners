import VortexM2.MarginThreeCap

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

open Gram (V)
open Low
def A3 (e : Est) : Op := (V Solo.correction).comp (E3 e)

theorem three_op (h : Center) (hb : Solo.Bound) :
    let e := estimates h
    Function.Injective (A3 e) ∧
    ‖identity - (A3 e).comp (J (by decide : 2 ≤ 3) c3_sum)‖ ≤ 17/20 := by
  intro e
  have hm := Solo.profile_F.cont.measurable
  have hr := physical_int (m := 3) (by decide) hm Solo.cap_F
  have he : ∀ f x, (T3' e f).1 x = pair (Solo.R x) f := fun f x => physical_row 3 Solo.F x f
  have hz : ‖identity - (V Solo.correction).comp (identity + T3' e)‖ ≤ 17/20 := by
    refine defect Solo.correction (fun _ => Solo.ratio) (regular3 e) hm hr
      (fun _ _ => rfl) (fun _ _ hs => Solo.scale_int hs) he (by norm_num) ?_
    intro x hp
    have heq (s : ℝ) : residual Solo.correction (fun _ => Solo.ratio) 3 Solo.F x s =
        Solo.defect x s := by
      rw [residual,Fin.sum_univ_one,Solo.defect,mul_assoc (x.val * Solo.B x)]
      rfl
    simp_rw [heq]
    exact hb x ⟨hp,x.2.2⟩
  obtain ⟨hl,hr',_⟩ := Low.diagonal (m := 3) (c := c3) (a := 1/27) (Y := 24/100000000000)
    (C := 330) (by decide) c3_sum (by norm_num) e
  constructor
  · have hv : Function.Injective (V Solo.correction) :=
      Rank.inject Solo.correction.U Solo.correction.W (Rank.onto (hz.trans_lt (by norm_num)))
    apply hv.comp
    intro x y hxy
    exact (DFunLike.congr_fun hr' x).symm.trans
      ((congrArg (Low.D (by decide : 2 ≤ 3) c3_sum) hxy).trans (DFunLike.congr_fun hr' y))
  have hf : (E3 e).comp (J (by decide : 2 ≤ 3) c3_sum) = identity + T3' e := by
    apply ContinuousLinearMap.ext
    intro x
    change E3 e (Low.D (by decide : 2 ≤ 3) c3_sum x + integralOp (by decide : 2 ≤ 3) c3_sum x) =
      x + E3 e (integralOp (by decide : 2 ≤ 3) c3_sum x)
    rw [map_add]
    exact congrArg (· + _) (DFunLike.congr_fun hl x)
  rw [A3,ContinuousLinearMap.comp_assoc,hf]
  exact hz

end
end VortexM2.Margin
