import VortexM2.RankInverse
import VortexM2.Stage15

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}

open Low

theorem three_budget :
    SingleBudget (88/1000) 24 0 (24/100000000000) (2/((3:ℕ):ℝ))
      700 273 (33/100) (148/100000000000) := by
  have h := radius34_log_upper
  unfold radius34 at h
  norm_num [SingleBudget,radius34]
  constructor <;> linarith only [h,Real.pi_lt_d2]

theorem three_estimate (e : Low.e3) (h : Approx (T3 e) S Z)
    (hz : Z < 1) (hk : S ≤ 24*(1-Z)) :
    ∃! x : Low.E, Low.Certified 3 c3 x := by
  obtain ⟨B,hb⟩ := h.inverse hz hk
  refine Low.cert (by decide) c3_sum (by norm_num) (by norm_num) (by norm_num) e
    ⟨?_,?_⟩ three_budget hb
  · have hr : 0 ≤ radius34 := by norm_num [radius34]
    have hx : 0 ≤ 1 - Real.log radius34 :=
      sub_nonneg.mpr ((Real.log_nonpos hr (by norm_num [radius34])).trans zero_le_one)
    unfold loss; positivity
  have hl := radius34_log_upper
  unfold radius34 at hl
  norm_num [loss,radius34]
  linarith [Real.pi_lt_d2]

def thirdCenter (h : LongArc.Exterior 3 c3 (88/1000) (24/100000000000)) : Low.e3 :=
  Motion.three_estimates (Arc.center3 (h.full (fun _ => LongArc.lower3)))

structure Three : Prop where
  center : LongArc.Exterior 3 c3 (88/1000) (24/100000000000)
  bound : ∃ S Z, Z < 1 ∧ S ≤ 24*(1-Z) ∧ Approx (T3 (thirdCenter center)) S Z

theorem three (h : Three) : ∃ G Ω, CertifiedMfoldRightAnglePatch 3 G Ω := by
  obtain ⟨S,Z,hz,hk,hh⟩ := h.bound
  obtain ⟨x,hx,_⟩ := three_estimate _ hh hz hk
  exact ⟨_,_,hx.2.2⟩

#print axioms three

end
end VortexM2.Rank
