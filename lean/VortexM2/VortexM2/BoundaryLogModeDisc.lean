import VortexM2.BoundaryLogAnalyticMode

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


open Moments (mid)

def groupMode (A : Wall.Poly) (m : ℕ) (h : ℝ) (j : ℕ) (Z : ℂ) :=
  ∑ k ∈ Finset.range m, analyticMode A m k h j Z

theorem groupMode_real (hg : Bridge.Frame (Hol.source A) F M) (hs : s ∈ Ioc 0 Real.pi)
    (m : ℕ) (h : ℝ) (j : ℕ) :
    (groupMode A m h j s).re = modes m F h s j := by
  simp only [groupMode,Complex.re_sum,modes,analyticMode_real hg hs]

theorem groupMode_bound (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hz : Atlas.Region s Z) (hm : m ∈ Icc 2 3) (hh : 0 < h) (hl : h ≤ s) (hj : j ≤ 30) :
    AnalyticAt ℂ (groupMode A m h j) Z ∧ ‖groupMode A m h j Z‖ ≤ 2^42 := by
  have he := analyticMode_bound ht hg hz hm.1 hh hl hj
  refine ⟨Finset.analyticAt_sum (Finset.range m) (fun k _ => (he k).1),?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => (he k).2)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  linarith only [hu]

theorem mode_disc (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hh : 0 < h) (ha : h ≤ a) (he : a+w ≤ Real.pi)
    (hw : 0 < w) (hj : j ≤ 30)
    (hc : w*((R+1)/4)*aperture (mid a w) ≤ mid a w) :
    Disc (fun s => modes m F h s j) a w R (2^42) := by
  have hl := hh.trans_le ha
  have hs : mid a w ∈ Ioc 0 Real.pi :=
    ⟨hl.trans_le (midpoint hw.le).1,(midpoint hw.le).2.trans he⟩
  refine ⟨groupMode A m h j,?_,fun x hx =>
    groupMode_real hg ⟨hl.trans_le hx.1,hx.2.trans he⟩ m h j⟩
  intro Z hz
  have hp : 0 < aperture (mid a w) := by linarith only [(aperture_range (mid a w)).1]
  have hu := local_region hs (hz.trans ((le_div_iff₀ hp).mpr hc))
  exact groupMode_bound ht hg hu hm hh (ha.trans (midpoint hw.le).1) hj

end
end VortexM2.BoundaryLog
