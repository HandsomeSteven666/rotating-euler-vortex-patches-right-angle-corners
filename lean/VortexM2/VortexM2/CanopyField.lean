import VortexM2.CanopyLog
import VortexM2.CanopyReal

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

open Tangent (flat slope)

def leaf (A : Wall.Poly) (x p : ℝ) (Z : ℂ) :=
  flat (-lift A x Z) (axis p-lift A 1 Z) (axis x)

def total (A : Wall.Poly) (x : ℝ) (Z : ℂ) := leaf A x (x+1) Z + leaf A x (x-1) Z

structure Site (x : ℝ) : Prop where
  range : Range x
  start : pad 1 ≤ x
  diff : pad 1 ≤ |x-1|

theorem flat_holo {f g b : ℂ → ℂ} (h1 : AnalyticAt ℂ f Z) (h2 : AnalyticAt ℂ g Z)
    (h3 : AnalyticAt ℂ b Z) (hl : Good (f Z-g Z)) (hr : Good (f Z-b Z)) :
    AnalyticAt ℂ (fun W => flat (f W) (g W) (b W)) Z := by
  have hi := (analyticAt_clog hl.slit).comp (f:=f-g) (h1.sub h2)
  have hj := (analyticAt_clog hr.slit).comp (f:=f-b) (h1.sub h3)
  have hc : AnalyticAt ℂ (fun _ : ℂ => (2:ℂ)) Z := analyticAt_const
  exact ((hc.mul (h1.sub h2)).mul (hi.sub hj)).sub (hc.mul (h3.sub h2))

theorem leaf_bound (ht : Disk.audit A = true) (hx : Site x) (hz : 71 ≤ Z.re)
    (ha : |x-1| ≤ |p|) (hb : |p| ≤ 97) :
    AnalyticAt ℂ (leaf A x p) Z ∧ ‖leaf A x p Z‖ ≤ 2^21 := by
  have hl := side_log ht hx.range hz (hx.diff.trans ha) ha hb
  have hr := base_log ht hx.range hz hx.start
  have h1 : AnalyticAt ℂ (fun W => -lift A x W) Z := (analytic hx.range hz A).neg
  have h2 : AnalyticAt ℂ (fun W => axis p-lift A 1 W) Z :=
    analyticAt_const.sub (analytic one hz A)
  have h3 : AnalyticAt ℂ (fun _ : ℂ => axis x) Z := analyticAt_const
  constructor
  · exact flat_holo h1 h2 h3 hl hr
  have hw : ‖axis x-(axis p-lift A 1 Z)‖ ≤ 512 := by
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_sub_le _ _)).trans ?_)
    rw [axis_size,axis_size,abs_of_pos hx.range.1]
    linarith only [hx.range.2,hb,lift_size ht one hz]
  have hv : ‖slope (-lift A x Z) (axis p-lift A 1 Z) (axis x)‖ ≤ 1040 :=
    (norm_sub_le _ _).trans ((add_le_add hl.log_size hr.log_size).trans (by norm_num))
  rw [leaf,flat]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_mul,Complex.norm_ofNat]
  have he := hl.2
  calc
    _ ≤ (2:ℝ)*512*1040 + 2*512 := by gcongr
    _ ≤ _ := by norm_num

theorem total_bound (ht : Disk.audit A = true) (hx : Site x) (hz : 71 ≤ Z.re) :
    AnalyticAt ℂ (total A x) Z ∧ ‖total A x Z‖ ≤ 2^22 := by
  have hp : |x-1| ≤ |x+1| := by
    rw [abs_of_pos (add_pos hx.range.1 zero_lt_one),abs_le]
    constructor <;> linarith only [hx.range.1]
  have hu : |x+1| ≤ 97 := by
    rw [abs_of_pos (add_pos hx.range.1 zero_lt_one)]
    linarith only [hx.range.2]
  have h1 := leaf_bound ht hx hz hp hu
  have h2 := leaf_bound ht hx hz le_rfl (hp.trans hu)
  exact ⟨h1.1.add h2.1,(norm_add_le _ _).trans ((add_le_add h1.2 h2.2).trans (by norm_num))⟩

theorem total_real (hg : Frame (Hol.source A) F M) (hx : Range x)
    (hl : 1 ≤ L) (hu : x*Limit.angle L ∈ Ioc 0 Real.pi) :
    (total A x L).re =
      Tangent.localValue x (F (x*Limit.angle L)/Limit.angle L) (F (Limit.angle L)/Limit.angle L) := by
  have h1 := lift_real hg zero_lt_one (show 1*Limit.angle L ∈ Ioc 0 Real.pi by
    rw [one_mul];exact Limit.angle_phase hl)
  rw [one_mul] at h1
  simp only [total,leaf,axis,h1,lift_real hg hx.1 hu,Tangent.localValue,Tangent.scaled,
    Tangent.vector,Complex.ofReal_zero,zero_mul,zero_sub,sub_zero]

end
end VortexM2.Canopy
