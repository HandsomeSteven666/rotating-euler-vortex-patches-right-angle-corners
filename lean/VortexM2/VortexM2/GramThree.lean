import VortexM2.GramRoot
import VortexM2.GramThreeOp

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}
variable {r : ℕ} {A T : Op} {C D Z : ℝ}

open Low

theorem three_loss :
    loss 3 (24/100000000000) 700 ∈ Icc 0 (1/800) := by
  constructor
  · have hr : 0 ≤ radius34 := by norm_num [radius34]
    have hx : 0 ≤ 1 - Real.log radius34 :=
      sub_nonneg.mpr ((Real.log_nonpos hr (by norm_num [radius34])).trans zero_le_one)
    unfold loss
    positivity
  have hl := radius34_log_upper
  unfold radius34 at hl
  norm_num [loss,radius34]
  linarith only [hl,Real.pi_lt_d2]

theorem three (h : Solo.Center) (hb : Solo.Bound) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 3 G Ω := by
  let e := thirdCenter h
  have hm : 2 ≤ 3 := by decide
  obtain ⟨hi,hz⟩ := three_op h hb
  have hl := three_loss
  obtain ⟨x,hx,h0⟩ := root (m := 3) (c := c3) (a := 88/1000) (q := 9/10)
    (Y := 24/100000000000) (C := 700) hm c3_sum e (by norm_num) hl.1 hi (cap_three e) hz
    (by constructor <;> norm_num) (by linarith only [hl.2]) (by norm_num [radius34])
  have he (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) :
      Sector.H 3 (graph c3 x) s (graph c3 x s) = 0 := by
    let d : PhaseInterval := ⟨s,hs.1.le,hs.2⟩
    have ht : traceF 3 (graph c3 x) s = 0 := by
      rw [show s = (d:ℝ) from rfl,← evalF hm c3_sum hx d,h0]
      rfl
    exact (div_eq_zero_iff.mp ht).resolve_right (den_pos hs).ne'
  have hu : loss 3 (24/100000000000) 700 < 88/1000 := hl.2.trans_lt (by norm_num)
  exact ⟨_,_,Sector.strict hm (profile c3_sum hx) he (transversal hm c3_sum e hu hx he)⟩

#print axioms three

end
end VortexM2.Gram
