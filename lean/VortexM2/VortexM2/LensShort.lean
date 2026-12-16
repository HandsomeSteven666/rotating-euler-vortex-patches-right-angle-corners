import VortexM2.LensDensity

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
open Moments (mid)

def closeGrid (hd : d ∈ Ioc 0 Real.pi) : BoundaryLog.Grids d :=
  ⟨reflected (lowerGrid hd.1 (show 0 < 34 by decide)),
    upperGrid hd.1 (show 0 < 34 by decide)⟩

def grid (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) : Grids d :=
  if d ≤ 1/2^24 then closeGrid hd else adaptive hd ha

theorem count_small (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) (hl : d ≤ 1/2^24) :
    (grid hd ha).first.count + (grid hd ha).second.count = 8330 := by
  rw [grid,if_pos hl]
  rfl

variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
  (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/2^24)
  (ha : 1/2^300 ≤ d/2^100)
include ht hg hm hd hl ha

theorem cover_grid (q : Grid a b) (hb : b ≤ top d)
    (hs : a < b → ∀ x ∈ Icc a b, Retained d x)
    (hw : ∀ j < q.count, 0 < q.width j →
       34*q.width j ≤ room d (mid (q.edge j) (q.width j))) :
    q.Cover (shortDensity m F d) d := by
  intro i hi hh
  refine ⟨13/4,2^28/d,by norm_num,
    small_disc ht hg hm hd hl ha hh ?_ ?_ (hw i hi hh),density_budget hd.1⟩
  · intro x hx
    rw [q.last] at hx
    exact hs ((q.left i).trans_lt ((sub_pos.mp hh).trans_le (q.right hi))) x
      ⟨(q.left i).trans hx.1,hx.2.trans (q.right hi)⟩
  have hv := (midpoint (a:=q.edge i) hh.le).2
  rw [q.last] at hv
  exact hv.trans ((q.right hi).trans hb)

theorem small_cover : (closeGrid hd).Cover (shortDensity m F d) := by
  have hn : 0 < 34 := by decide
  have hs := trim hd
  constructor
  · let q := lowerGrid hd.1 hn
    have hv : q.Rate 0 34 := rise_rate hd.1 hn (half_start hd.1) (half_end hn d)
    exact cover_grid ht hg hm hd hl ha (reflected q) (hs.left.le.trans (hs.right.trans hs.inside))
      (fun _ _ => before hd) (fun _ hi hh => reflect_width q hv hi hh)
  let q := upperGrid hd.1 hn
  have hv : q.Rate d 34 := rise_rate hd.1 hn (upper_start hd.1) (upper_end hd.1 hn)
  apply cover_grid ht hg hm hd hl ha q le_rfl (fun h _ => after hd h)
  intro i hi hh
  have hx := midpoint (a:=q.edge i) hh.le
  have he := hv i hi hh
  norm_num only [Nat.cast_ofNat] at he
  apply le_min
  · linarith only [he,hd.1,hx.1]
  exact le_trans (he.trans (sub_le_sub hx.1 le_rfl)) (le_abs_self _)

omit hl in
theorem grid_cover : (grid hd ha).Cover (shortDensity m F d) := by
  unfold grid
  split
  · rename_i hu
    exact small_cover ht hg hm hd hu ha
  exact Grids.cover_of_fits _ ht hg hm hd ha (adaptive_fits hd ha)

end
end VortexM2.Lens
