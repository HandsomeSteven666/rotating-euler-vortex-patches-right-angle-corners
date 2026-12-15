import VortexM2.HolAccum

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

def short (H : Poly) : Prop := Disk.weight H ≤ 2*Density.unit

theorem short2 : short Density.h2 := by unfold short;decide +kernel
theorem short3 : short Density.h3 := by unfold short;decide +kernel

def endpoint (H : Poly) (Z : ℂ) :=
  accum H 0 (88*Z-1)/(88*(Density.unit:ℂ))

theorem endpoint_real (H : Poly) (z : ℝ) :
    endpoint H z = (Density.endpoint H z:ℂ) := by
  rw [endpoint,Density.endpoint,show (88:ℂ)*z-1 = (Density.coord z:ℂ) by simp [Density.coord],
    accum_real]
  push_cast
  rfl

theorem endpoint_holo (H : Poly) (Z : ℂ) : AnalyticAt ℂ (endpoint H) Z := by
  have hp : 88*(Density.unit:ℂ) ≠ 0 := by norm_num [Density.unit]
  have ha : AnalyticAt ℂ (fun X : ℂ => 88*X-1) Z :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact ((accum_holo H 0 _).comp (f:=fun X : ℂ => 88*X-1) ha).div analyticAt_const hp

theorem endpoint_le (hh : short H) (hz : ‖88*Z-1‖ ≤ 2) : ‖endpoint H Z‖ ≤ 1 := by
  have hw : (Disk.weight H:ℝ) ≤ 2*(Density.unit:ℝ) := by
    unfold short at hh
    exact_mod_cast hh
  have hu : 0 < (Density.unit:ℝ) := by norm_num [Density.unit]
  rw [endpoint,norm_div,norm_mul,Complex.norm_ofNat,← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,div_le_iff₀ (by positivity)]
  exact (accum_le H 0 hz).trans (by norm_num;linarith only [hw,hu])

theorem endpoint_cut (hh : short H) : |Density.endpoint H (centerZ Tail.cut)| ≤ 1 := by
  have hi := Density.coords Density.start_mem
  have he : ‖88*(centerZ Tail.cut:ℂ)-1‖ ≤ 2 := by
    rw [show 88*(centerZ Tail.cut:ℂ)-1 = (Density.coord (centerZ Tail.cut):ℂ) by
      simp [Density.coord],Complex.norm_real,Real.norm_eq_abs]
    exact hi.trans (by norm_num)
  have ht := endpoint_le hh he
  rwa [endpoint_real,Complex.norm_real,Real.norm_eq_abs] at ht

end
end VortexM2.Hol
