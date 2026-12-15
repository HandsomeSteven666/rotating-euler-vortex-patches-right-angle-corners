import VortexM2.FarQuadRemainder

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

theorem core_holo (w : Input P (f T) (g T)) (hf : AnalyticAt ℂ f T)
    (hg : AnalyticAt ℂ g T) :
    AnalyticAt ℂ (fun x => core P (f x) (g x)) T := by
  have hd : AnalyticAt ℂ (fun x => 1+f x^2) T := analyticAt_const.add (hf.pow 2)
  have hb : AnalyticAt ℂ (fun x => beta P (f x)) T :=
    analyticAt_const.div hd w.denom
  have ha (V : ℂ) : AnalyticAt ℂ (fun x => alpha P (f x) V) T :=
    (analyticAt_const.sub (analyticAt_const.mul hf)).div hd w.denom
  have ht (V : ℂ) : AnalyticAt ℂ (fun x => delta P (f x) (g x) V) T :=
    hg.mul ((ha V).add (hg.mul hb))
  have hh (V : ℂ) (hv : ‖V‖ ≤ 2) :
      AnalyticAt ℂ (fun x => rem (delta P (f x) (g x) V)) T :=
    (rem_holo (w.small hv)).comp (f:=fun x => delta P (f x) (g x) V) (ht V)
  exact (((hh (-2) (by norm_num)).neg).sub (hh 2 (by norm_num))).sub
    ((analyticAt_const.mul (hg.pow 2)).mul hb)

def layer (A : Poly) (Z : ℂ) (h ξ : ℝ) (T : ℂ) :=
  h*(h*T)*source A Z h T*core (Disk.q A Z) (ξ*source A Z h T) (h*T)⁻¹

theorem layer_holo (ha : Disk.audit A = true) (hz : Disk.parameter Z)
    (hh : Band h) (hξ : ξ ∈ Icc (0:ℝ) 1) (ht : circle T) :
    AnalyticAt ℂ (layer A Z h ξ) T := by
  have hf := source_holo A hz hh ht
  have hu : AnalyticAt ℂ (fun x : ℂ => h*x) T := analyticAt_const.mul analyticAt_id
  have hn : (h:ℂ)*T ≠ 0 := norm_pos_iff.mp
    ((by norm_num : (0:ℝ) < 7).trans_le (scale hh ht).1)
  have hc := core_holo (f:=fun x => ξ*source A Z h x) (g:=fun x : ℂ => (h*x)⁻¹)
    (input ha hz hh ht hξ) (analyticAt_const.mul hf) (hu.inv hn)
  exact ((analyticAt_const.mul hu).mul hf).mul hc

end
end VortexM2.FarQuad
