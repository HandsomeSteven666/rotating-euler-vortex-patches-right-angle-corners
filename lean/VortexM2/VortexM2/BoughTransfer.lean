import VortexM2.BoughDensity
import VortexM2.BoughEllipse
import VortexM2.CrownLast

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog PanelTrace Graded

theorem aligned (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/3072) (G : ℝ → ℝ) :
    (Reach.grid hd).eval G = Canopy.stencil (fun x => d*G (x*d)) := by
  let H := fun x => d*G (x*d)
  have he : G = fun s => H (s/d)/d := by
    funext s
    dsimp only [H]
    rw [div_mul_cancel₀ _ hd.1.ne',mul_div_cancel_left₀ _ hd.1.ne']
  change (Reach.grid hd).eval G = Canopy.stencil H
  conv_lhs => rw [he,Reach.grid,if_pos hl,Grids.eval,
    Canopy.aligned_eval hd.1 (Canopy.align_first hd),
    Canopy.aligned_eval hd.1 (Canopy.align_second hd hl)]
  rfl

theorem samples_eq (ht : audit A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hl : 20 ≤ locate a h t)
    (hd : Limit.angle (locate a h t) ∈ Ioc 0 Real.pi) :
    samples A m a h t = (Reach.grid hd).eval (shortDensity m F (Limit.angle (locate a h t))) := by
  rw [samples,aligned hd (Reach.after_eleven (by linarith only [hl]))]
  have hv := Canopy.stencil_change (F:=fun x => table A m a h x t)
    (G:=fun x => Limit.angle (locate a h t) * shortDensity m F
      (Limit.angle (locate a h t)) (x*Limit.angle (locate a h t)))
    (le_rfl : (0:ℝ) ≤ 0) (fun x hx => by
      change |(total A m x (locate a h t)).re - _| ≤ 0
      rw [total_real ht hg hm hx hl,sub_self,abs_zero])
  rw [mul_zero] at hv
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hv)

theorem compare (ht : Atlas.test A = true) (hu : audit A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (ha : Window a h)
    (hx : x ∈ Icc (-1:ℝ) 1) :
    |short m F (Limit.angle (locate a h x)) - samples A m a h x| ≤ 36/10^21 := by
  have hl := locate_range (a:=a) ha.width hx
  have he := ha.lo.trans hl.1
  have hd := Limit.angle_phase (show 1 ≤ locate a h x by linarith only [he])
  have hb := height_floor (hl.2.trans ha.hi)
  have hr := Grids.rule_error _ hm.1 hg hd (Reach.grid_cover ht hg hm hd hb)
  rw [samples_eq hu hg hm he hd]
  exact (abs_sub_le _ _ _).trans ((add_le_add (Crown.removed_cost hm hg hd) hr).trans
    (by norm_num [ruleCost]))

open RootGrid

theorem transfer {f g : ℝ → ℝ}
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, |f x-g x| ≤ 36/10^21)
    (hp : ∀ x ∈ Icc (-1:ℝ) 1, |g x-interp 64 g x| ≤ 96/10^21) :
    Remainder f := by
  intro x hx
  have he : interp 64 f x-interp 64 g x = interp 64 (fun y => f y-g y) x := by
    rw [Hol.weights,Hol.weights,Hol.weights,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  have hi : |interp 64 g x-interp 64 f x| ≤ 48/10^20 := by
    rw [abs_sub_comm,he]
    apply le_of_sq_le_sq _ (by positivity)
    exact (Hol.interpolation_bound (by decide : 0 < 64) hx (F:=fun y => f y-g y)
      (b:=36/10^21) (fun j _ => hc _ (node_mem 64 j))).trans (by norm_num)
  exact (abs_sub_le _ _ _).trans ((add_le_add (hc x hx)
    ((abs_sub_le _ _ _).trans (add_le_add (hp x hx) hi))).trans (by norm_num))

theorem window (ht : Atlas.test A = true) (hu : audit A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (ha : Window a h)
    (he : ∀ x, place i x = locate a h x) : Remainder (actual m F i) := by
  apply transfer (g:=samples A m a h) _ (fun _ hx => stencil_bound hu hm ha hx)
  intro x hx
  rw [actual,he]
  exact compare ht hu hg hm ha hx

end
end VortexM2.Bough
