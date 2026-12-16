import VortexM2.PanelTraceRay

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem kernel_holo {f g : ℂ → ℂ} (m : ℕ)
    (hf : AnalyticAt ℂ f Z) (hg : AnalyticAt ℂ g Z) (hn : 1-g Z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun W => kernel m (f W) (g W)) Z := by
  have hu : AnalyticAt ℂ (fun W => f W / m) Z := by
    simp only [div_eq_mul_inv]
    exact hf.mul analyticAt_const
  have hv : AnalyticAt ℂ (fun W => 1-g W) Z := analyticAt_const.sub hg
  exact ((hu.neg.cexp.pow 2).mul (analyticAt_const.add hg)).mul
    (hv.mul (((analyticAt_clog hn).comp (f:=fun W => 1-g W) hv).sub hu))

theorem ray_holo (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : 1 ≤ m) (hz : ‖Z-d‖ ≤ tube d) (k : ℕ) :
    AnalyticAt ℂ (ray A m k a x) Z := by
  have hp : AnalyticAt ℂ (point a x) Z :=
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).add analyticAt_const
  have hf := (h.moving ht hg hz).1.comp hp
  have hu := (upper_graph ht hg h.angle (hz.trans_lt (tube_small h.angle.1))).1
  exact kernel_holo m hf (turn_holo (hp.sub analyticAt_id) (hu.sub hf) m k)
    (h.slit ht hg hm hz k)

def field (A : Wall.Poly) (m : ℕ) (a : ℝ) (Z : ℂ) (x : ℝ) :=
  ∑ k ∈ Finset.range m, ray A m k a x Z

theorem field_bound (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hz : ‖Z-d‖ ≤ tube d) :
    AnalyticAt ℂ (fun W => field A m a W x) Z ∧ ‖field A m a Z x‖ ≤ 2^29 := by
  have hn : 1 ≤ m := le_trans (by decide) hm.1
  refine ⟨Finset.analyticAt_sum (Finset.range m) (fun k _ => ray_holo h ht hg hn hz k),?_⟩
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun k _ => ray_le h ht hg hm.1 hz k)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hv : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  linarith only [hv]

theorem field_real (h : Arc a x d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : 1 ≤ m) :
    (field A m a d x).re = row m (evenProfile F) (-d) (F d) ((d-a)*x+a) := by
  simp only [field,Complex.re_sum,ray_real h ht hg hm,row,sweep,centerPoint,sub_eq_add_neg]

end
end VortexM2.PanelTrace
