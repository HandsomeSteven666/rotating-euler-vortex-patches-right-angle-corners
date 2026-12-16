import VortexM2.BoundaryLogReflectGrid

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

open Moments (mid)

theorem reflect_width (q : Grid (pad d) (d/2)) (hr : q.Rate 0 n)
    (hi : j < (reflected q).count) (hh : 0 < (reflected q).width j) :
    (n:ℝ)*(reflected q).width j ≤ room d (mid ((reflected q).edge j) ((reflected q).width j)) := by
  change j < 2*q.count at hi
  change 0 < reflectNode q (j+1) - reflectNode q j at hh
  simp only [Grid.width,reflected,room,mid]
  by_cases h : j < q.count
  · rw [reflect_first q h,reflect_first q h.le] at hh ⊢
    have hb := hr j h hh
    rw [Grid.width] at hb
    have hc := q.right h
    exact le_min (by linarith only [hh,hb]) (le_trans (by linarith only [hc,hh,hb])
      (neg_le_abs _))
  have hk : q.count ≤ j := by omega
  let i := 2*q.count-(j+1)
  have he : 2*q.count-j = i+1 := by unfold i;omega
  have hl : i < q.count := by unfold i;omega
  rw [reflect_second q (by omega : q.count ≤ j+1),reflect_second q hk,he] at hh ⊢
  have hx : d-q.edge i-(d-q.edge (i+1)) = q.width i := by unfold Grid.width;ring
  rw [hx] at hh ⊢
  have hb := hr i hl hh
  have hc := q.right hl
  have hv := q.last i
  exact le_min (by linarith only [hh,hb,hc,hv]) (le_trans (by linarith only [hb,hv,hh])
    (neg_le_abs _))

theorem lower_fits (hd : d ∈ Ioc 0 Real.pi) (hr : FitsRate d n) :
    (reflected (lowerGrid hd.1 hr.1)).Fits d := by
  let q := lowerGrid hd.1 hr.1
  have hs := trim hd
  have hg : q.Rate 0 n := rise_rate hd.1 hr.1 (half_start hd.1) (half_end hr.1 d)
  intro i hi hh
  apply hr.2 _ _ hh _ (reflect_width q hg hi hh)
  have hl := (midpoint (a:=(reflected q).edge i) hh.le).2
  rw [Grid.last] at hl
  exact hl.trans (((reflected q).right hi).trans (hs.left.le.trans (hs.right.trans hs.inside)))

theorem upper_fits (hd : d ∈ Ioc 0 Real.pi) (hr : FitsRate d n) :
    (upperGrid hd.1 hr.1).Fits d := by
  let q := upperGrid hd.1 hr.1
  have hg : q.Rate d n := rise_rate hd.1 hr.1 (upper_start hd.1) (upper_end hd.1 hr.1)
  intro i hi hh
  have hl := midpoint (a:=q.edge i) hh.le
  rw [Grid.last] at hl
  refine hr.2 _ _ hh (hl.2.trans (q.right hi)) ?_
  have he := hg i hi hh
  apply le_min
  · linarith only [he,hd.1,hl.1]
  exact le_trans (he.trans (sub_le_sub hl.1 le_rfl)) (le_abs_self _)

end
end VortexM2.BoundaryLog
