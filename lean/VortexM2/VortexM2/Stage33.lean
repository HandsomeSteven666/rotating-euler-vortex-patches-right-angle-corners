import VortexM2.Stage32
import VortexM2.RidgeFloor
import VortexM2.ArcBounds

open Set
namespace VortexM2
namespace Ridge

theorem data2 : Data Scalar.old := by
  refine ⟨(clampedCandidate_continuous oldCoefficients).measurable,?_⟩
  intro s hs
  obtain ⟨a,_,b⟩ := oldCenter_wide_cone hs
  exact ⟨a,b⟩

theorem data3 : Data Solo.F := by
  refine ⟨Solo.profile_F.cont.measurable,?_⟩
  intro s hs
  obtain ⟨a,b,_⟩ := Arc.box Arc.shape3 hs
  exact ⟨a,b.trans (by norm_num)⟩

theorem floor2 (h : Covers 2 Scalar.old) : Margin.Floor2 := by
  intro d hd
  simpa only [divider,if_pos rfl,Nat.cast_ofNat] using floor data2 h (fun _ => pass2) hd

theorem floor3 (h : Covers 3 Solo.F) (d : ℝ) (hd : d ∈ Ioc (1/100) Real.pi) :
    1/27 ≤ Low.diag 3 Solo.F d := by
  simpa only [divider,if_neg (by decide : (3:ℕ) ≠ 2),Nat.cast_ofNat] using
    floor data3 h (fun _ => pass3) hd

def Trace3 : Prop := ∀ d ∈ Ioc 0 Real.pi, |Low.traceF 3 Solo.F d| ≤ 24/100000000000

end Ridge

theorem strict_all_of_ridge (h : Ridge.Covers 2 Scalar.old) (g : Ridge.Covers 3 Solo.F)
    (hr : Dozen.Trace) (hb : Dozen.Bound) (ht : Ridge.Trace3) (hz : Solo.Bound)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_margins (Ridge.floor2 h) hr hb
    ⟨fun d hd => (Ridge.floor3 g d hd).trans (le_abs_self _),ht⟩ hz m hm

#check strict_ge_four
#check strict_all_of_ridge
#check Ridge.pass2
#check Ridge.pass3
#check Ridge.score_le
#check Ridge.first_bound
#check Ridge.row
#check Ridge.norm_le
#check Ridge.floor
#check Ridge.floor2
#check Ridge.floor3
#print Ridge.Covers
#print Ridge.Trace3
#print Dozen.Trace
#print Dozen.Bound
#print Solo.Bound
#print axioms Ridge.floor2
#print axioms Ridge.floor3
#print axioms strict_ge_four
#print axioms strict_all_of_ridge

end VortexM2
