import VortexM2.Stage33
import VortexM2.CrestCover
import VortexM2.CrestMono

open Set
namespace VortexM2
namespace Crest

theorem covers2 : Ridge.Covers 2 Scalar.old := by
  exact cover (cs:=newCoefficients) (G:=initialNewtonProfile) pos2
    (fun hi hy => sample2 hi hy) (fun _ hs => plain newCoefficients hs) mono2
    (fun _ hs => (Ridge.data2.range _ hs).1) (fun _ hs => diff2 hs)

theorem covers3 : Ridge.Covers 3 Solo.F := by
  exact cover (cs:=Low.c3) (G:=Solo.F) pos3
    (fun hi hy => sample3 hi hy) (fun _ hs => plain Low.c3 hs)
    ((Angle.graph_mono Arc.shape3).monotoneOn _)
    (fun _ hs => (Ridge.data3.range _ hs).1) (by intro s _; rw [sub_self,abs_zero];norm_num)

theorem lower2 : Margin.Floor2 := Ridge.floor2 covers2

theorem lower3 (d : ℝ) (hd : d ∈ Ioc (1/100) Real.pi) :
    1/27 ≤ Low.diag 3 Solo.F d := Ridge.floor3 covers3 d hd

end Crest

theorem strict_all_of_four_bounds (hr : Dozen.Trace) (hb : Dozen.Bound)
    (ht : Ridge.Trace3) (hz : Solo.Bound) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_ridge Crest.covers2 Crest.covers3 hr hb ht hz m hm

#check strict_ge_four
#check strict_all_of_four_bounds
#check Crest.verified
#check Crest.params_ok
#check Crest.series_ok
#check Crest.tail_error
#check Crest.diff2
#check Crest.cover
#check Crest.covers2
#check Crest.covers3
#check Crest.lower2
#check Crest.lower3
#print Margin.Floor2
#print Dozen.Trace
#print Dozen.Bound
#print Ridge.Trace3
#print Solo.Bound
#print axioms Crest.covers2
#print axioms Crest.covers3
#print axioms Crest.lower2
#print axioms Crest.lower3
#print axioms strict_ge_four
#print axioms strict_all_of_four_bounds

end VortexM2
