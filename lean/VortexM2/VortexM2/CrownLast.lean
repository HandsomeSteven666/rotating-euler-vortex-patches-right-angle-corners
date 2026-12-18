import VortexM2.CrownEnds
import VortexM2.CrownEllipse
import VortexM2.GradedShared

open Set MeasureTheory Filter
namespace VortexM2.Crown
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u : ℂ}

open PanelTrace Graded

theorem place_nine (x : ℝ) : place 9 x = locate 78 50 x := by
  have he : windows.width 9 = 50 := by norm_num [Grid.width,windows,Graded.edge]
  rw [place,he]
  rfl

/-- Compare the actual untrimmed integral directly to the analytic stencil,
without any assumption on the numerical values at its nodes. -/
theorem compare (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1) :
    |actual m F 9 x - Canopy.samples F x| ≤ 42/10^21 := by
  have hl := locate_range (a:=78) (by norm_num : (0:ℝ) ≤ 50) hx
  have hd := Limit.angle_phase (show 1 ≤ locate 78 50 x by linarith only [hl.1])
  have ha := height_floor (show locate 78 50 x ≤ 128 by linarith only [hl.2])
  have hh := Tangent.after_78 hl.1
  have hr := Grids.rule_error _ hm.1 hg hd (Reach.grid_cover ht hg hm hd ha)
  have hv := Canopy.carry hm hg hd hh ha
  rw [actual,place_nine,Canopy.samples]
  exact (abs_sub_le _ _ _).trans ((add_le_add (removed_cost hm hg hd)
    ((abs_sub_le _ _ _).trans (add_le_add hr hv))).trans
      (by unfold ruleCost;linarith only [hh]))

open RootGrid

theorem transfer {f g : ℝ → ℝ}
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, |f x-g x| ≤ 42/10^21)
    (hp : ∀ x ∈ Icc (-1:ℝ) 1, |g x-interp 64 g x| ≤ 1/10^21) :
    Remainder f := by
  intro x hx
  have he : interp 64 f x-interp 64 g x = interp 64 (fun y => f y-g y) x := by
    rw [Hol.weights,Hol.weights,Hol.weights,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  have hi : |interp 64 g x-interp 64 f x| ≤ 48/10^20 := by
    rw [abs_sub_comm,he]
    apply le_of_sq_le_sq _ (by positivity)
    exact (Hol.interpolation_bound (by decide : 0 < 64) hx (F:=fun y => f y-g y)
      (b:=42/10^21) (fun j _ => hc _ (node_mem 64 j))).trans (by norm_num)
  exact (abs_sub_le _ _ _).trans ((add_le_add (hc x hx)
    ((abs_sub_le _ _ _).trans (add_le_add (hp x hx) hi))).trans (by norm_num))

theorem last (ht : Atlas.test A = true) (hu : Disk.audit A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) :
    Remainder (actual m F 9) :=
  transfer (fun _ hx => compare ht hg hm hx) (fun _ hx => stencil_bound hu hg hx)

theorem last_two : Remainder (actual 2 initialNewtonProfile 9) := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact last (M:=5*Real.pi) Atlas.test2 Disk.audit2 (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩

theorem last_three : Remainder (actual 3 Solo.F 9) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact last (M:=2*Real.pi) Atlas.test3 Disk.audit3 (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩

def Before (m : ℕ) (F : ℝ → ℝ) := ∀ i < 9, Remainder (actual m F i)

theorem smooth (hs : Before m F) (ht : Remainder (actual m F 9)) : Smooth m F := by
  intro i hi
  change i < 10 at hi
  rcases (show i ≤ 9 by omega).eq_or_lt with he|he
  · subst i;exact ht
  exact hs i he

end
end VortexM2.Crown
