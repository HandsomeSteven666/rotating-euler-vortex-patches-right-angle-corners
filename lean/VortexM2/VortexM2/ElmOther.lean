import VortexM2.ElmQuadratic

open Filter Set
namespace VortexM2.Elm
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem branch (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc start 96)
    (hk : k ∈ Ico 1 m) (p : Bool) :
    ‖Clover.branch m k F d (vertex m F d p) x‖ ≤ 45*(d/m) := by
  have hm := hp.order
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have ht : x ∈ Icc Clover.floor (ceiling d) := by
    rw [hd.ceiling_eq]
    exact ⟨Lime.begins.trans hx.1,hx.2⟩
  have hs := Clover.within hd.phase ht
  have hl : d*x ≤ Real.pi/2 := by
    linarith only [mul_le_mul_of_nonneg_left hx.2 hd.1.le,hd.2,Real.pi_gt_three]
  have he : d/m ∈ Ioc (0:ℝ) (1/12) := by
    have hn : 0 < (m:ℝ) := by linarith only [hm']
    exact ⟨div_pos hd.1 hn,(div_le_iff₀ hn).mpr (by linarith only [hm',hd.2])⟩
  have hr : rad m (F (d*x)) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans
      (BoundaryLog.radius m (hp.graph.frame.cap _ hs).1)⟩
  exact price (Ash.direction_norm _ _ _) (other_side hm hk ⟨hs.1.le,hl⟩)
    (Lime.vertex_norm hp hd.phase p) hr he (Lime.near hp hd.phase p)

theorem other (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc start 96)
    (hk : k ∈ Ico 1 m) : |pieceAt m F d k x| ≤ 90*(d/m) := by
  change |(Clover.branch m k F d (vertex m F d false) x+
    Clover.branch m k F d (vertex m F d true) x).re| ≤ _
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    ((add_le_add (branch hp hd hx hk false) (branch hp hd hx hk true)).trans_eq (by ring)))

def main (m : ℕ) (F : ℝ → ℝ) (d : ℝ) := pieceAt m F d 0

theorem deficit (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc start 96) :
    |ray m F d x-main m F d x| ≤ 60*d := by
  have hm := hp.order
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hn : 0 < (m:ℝ) := by linarith only [hm']
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hs : m-1+1 = m := Nat.sub_add_cancel (le_trans (by decide) hm.1)
  change |(∑ k ∈ Finset.range m, pieceAt m F d k x)-pieceAt m F d 0 x| ≤ _
  conv => lhs;arg 1;lhs;arg 1;rw [← hs]
  rw [Finset.sum_range_succ',add_sub_cancel_right]
  have hh (j : ℕ) (hj : j ∈ Finset.range (m-1)) :
      |pieceAt m F d (j+1) x| ≤ 90*(d/m) := by
    rw [Finset.mem_range] at hj
    exact other hp hd hx ⟨by omega,by omega⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hh).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub
    (le_trans (by decide : 1 ≤ 2) hm.1),Nat.cast_one,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_right hu hd.1.le]

end
end VortexM2.Elm
