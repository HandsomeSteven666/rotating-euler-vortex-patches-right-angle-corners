import VortexM2.AtlasSeries

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

open scoped Topology

theorem identity (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ x : ℝ, f x = g x) : f = g := by
  have hv : ∃ᶠ z in 𝓝[≠] (0:ℂ), f z = g z := by
    intro h
    obtain ⟨r,hr,hh⟩ := Metric.mem_nhdsWithin_iff.mp h
    have hx : ((r/2:ℝ):ℂ) ∈ Metric.ball (0:ℂ) r := by
      rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ)<r/2)]
      linarith
    have hn : ((r/2:ℝ):ℂ) ∉ ({0} : Set ℂ) := by
      rw [mem_singleton_iff]
      exact_mod_cast (by positivity : (r/2:ℝ) ≠ 0)
    exact hh ⟨hx,hn⟩ (he _)
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf z) (fun z _ => hg z) hv

def coord (i : ℕ) (Z : ℂ) := (96*Z-(center i:ℂ))/(radius i:ℂ)

theorem coord_real (i : ℕ) (z : ℝ) : coord i z = (point i z:ℂ) := by
  rw [coord,point]
  push_cast
  rfl

theorem coord_holo (i : ℕ) (Z : ℂ) : AnalyticAt ℂ (coord i) Z :=
  ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).div analyticAt_const
    (by exact_mod_cast (radius_pos i).ne' : (radius i:ℂ) ≠ 0)

theorem vector_complex (i : ℕ) (A : Poly) (Z : ℂ) :
    Disk.value (vector A i) (coord i Z) = 96*(base A:ℂ)*Disk.q A Z := by
  refine congrFun (identity (f:=fun X => Disk.value (vector A i) (coord i X))
    (g:=fun X => 96*(base A:ℂ)*Disk.q A X) ?_ ?_ ?_) Z
  · exact fun X => (Disk.value_holo _ _).comp (f:=coord i) (coord_holo i X)
  · exact fun X => analyticAt_const.mul (Disk.q_holo A X)
  intro x
  dsimp only
  rw [coord_real,Disk.value_real,vector_val,Disk.q_real,Hol.source]
  push_cast
  rfl

end
end VortexM2.Atlas
