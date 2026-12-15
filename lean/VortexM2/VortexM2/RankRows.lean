import VortexM2.RankTest
import VortexM2.RankDual
import VortexM2.RankTwo
import VortexM2.RankThree
import VortexM2.ScalarTwo

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}

structure TwoRows : Prop where
  lower : Ceiling.Exterior
  mass : Mass (physical 2 old) 3
  test : Test (physical 2 old) (43/2) (107/125)

theorem TwoRows.full (h : TwoRows) : Two := by
  have he : ∀ f x, (m2T (multiplier h.lower) f).1 x = pair (physical 2 old x) f :=
    fun f x => (Slice.raw_eq _ f x).trans (raw_two x f)
  exact ⟨h.lower,h.mass.op old_valid he,h.test.approx
    (joint_physical 2 (clampedCandidate_continuous oldCoefficients).measurable) old_valid h.mass he⟩

open Low

structure ThreeRows : Prop where
  center : LongArc.Exterior 3 c3 (88/1000) (24/100000000000)
  test : ∃ S Z, Z < 1 ∧ S ≤ 24*(1-Z) ∧ Test (physical 3 (graph c3 0)) S Z

theorem ThreeRows.full (h : ThreeRows) : Rank.Three := by
  obtain ⟨S,Z,hz,hk,ht⟩ := h.test
  have hg := profile c3_sum Low.mem
  have hm := hg.cont.measurable
  have hi := physical_int (m := 3) (by decide) hm (cap hg (tight c3_sum Low.mem))
  have he : ∀ f x, (T3 (thirdCenter h.center) f).1 x = pair (physical 3 (graph c3 0) x) f :=
    fun f x => physical_row 3 (graph c3 0) x f
  exact ⟨h.center,S,Z,hz,hk,ht.approx (joint_physical _ hm) hi (dual_mass hi he) he⟩

#print axioms TwoRows.full
#print axioms ThreeRows.full

end
end VortexM2.Rank
