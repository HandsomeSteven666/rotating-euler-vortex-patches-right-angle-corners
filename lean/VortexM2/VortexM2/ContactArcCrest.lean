import VortexM2.ContactArcBelow
import VortexM2.EdgeComplete

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def saving (d v : ℝ) := 2*d*(Real.log (d/4)-Real.log v)-15/2*(d/4-v)
def crest (d v : ℝ) := major d v - (Ioc 0 (d/4)).indicator (saving d) v

theorem crest_bound (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Arc.Inner) (hv : 0 < v) :
    gainA r v d ≤ crest d v := by
  unfold crest
  by_cases h : v ∈ Ioc 0 (d/4)
  · rw [indicator_of_mem h]
    have hp : 0 < d/4 := hv.trans_le h.2
    have ha := lower_change (d := 0) hr hv h.2 (D := 0)
      (fun z hz => (jbound hr _ (hv.trans_le hz.1)).1)
    have hb := growth (f := F r d) (g := fun z => 63/10*z) h.2 (by
      intro z hz
      have hz' := hv.trans_le hz.1
      refine ⟨_,_,dF d hr hz',(hasDerivAt_id' z).const_mul _,?_⟩
      linarith only [(jbound hr d hz').2,Real.pi_lt_d2])
    have hc := rough hr (Arc.phase hd) hp
    unfold major saving gainA at *
    linarith only [ha,hb,hc]
  rw [indicator_of_not_mem h,sub_zero]
  exact rough hr (Arc.phase hd) hv

theorem capped_gain (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Arc.Inner) (hv : 0 < v)
    (hy : 0 ≤ y) : weight m y * gainA r v d ≤ crest d v :=
  (mul_le_of_le_one_left (sub_nonneg.mpr
    (maximum hr ⟨hd.1.le,(Arc.phase hd).2⟩ hv)) (weight_le m hy)).trans
      (crest_bound hr hd hv)

end
end VortexM2.ContactArc
