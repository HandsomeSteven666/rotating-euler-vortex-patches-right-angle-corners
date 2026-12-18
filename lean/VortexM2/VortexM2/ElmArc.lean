import VortexM2.LimeCertify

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

def late (d : ℝ) := d ∈ Ioc 0 (4/10^17)

theorem small (hl : 40 ≤ L) : late (Limit.angle L) := by
  have hp : (2718/1000:ℝ)^39 ≤ Real.exp 39 := by
    rw [show (39:ℝ) = (39:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  refine ⟨(Limit.angle_phase (by linarith only [hl] : 1 ≤ L)).1,?_⟩
  rw [Limit.angle,← neg_sub,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := hp.trans (Real.exp_le_exp.mpr (by linarith only [hl] : 39 ≤ L-1))
  linarith only [Real.pi_lt_d2,h]

theorem later (hi : 8 ≤ i) (hx : x ∈ Icc (-1:ℝ) 1) : late (Limit.angle (place i x)) := by
  have hh := (PanelTrace.locate_range (a:=Graded.windows.edge i) (Graded.windows.step i) hx).1
  exact small ((show 40 ≤ Graded.edge 8 by norm_num [Graded.edge]).trans
    ((Graded.edge_order hi).trans hh))

theorem late.phase (hd : late d) : d ∈ Ioc 0 Real.pi :=
  ⟨hd.1,by linarith only [hd.2,Real.pi_gt_three]⟩

theorem late.ceiling_eq (hd : late d) : ceiling d = 96 := by
  rw [Clover.ceiling,BoundaryLog.top,min_eq_left (by linarith only [hd.2,Real.pi_gt_three]),
    mul_div_cancel_right₀ _ hd.1.ne']

theorem other_side (hm : m ∈ Icc 2 3) (hk : k ∈ Ico 1 m)
    (hs : s ∈ Icc (0:ℝ) (Real.pi/2)) : (Clover.direction m k s).re ≤ 0 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hl : 3*(m:ℝ) ≥ 4*k+1 := by
    exact_mod_cast (show 3*m ≥ 4*k+1 by obtain ⟨_,_⟩ := hm; obtain ⟨_,_⟩ := hk;omega)
  have hu : (m:ℝ) ≤ 4*k := by
    exact_mod_cast (show m ≤ 4*k by obtain ⟨_,_⟩ := hm; obtain ⟨_,_⟩ := hk;omega)
  change Real.cos (Orbit.angle m k s) ≤ 0
  apply Lens.re_nonpos
  have hn : 0 < (m:ℝ) := by linarith only [hp]
  rw [Orbit.angle]
  constructor
  · rw [le_div_iff₀ hn]
    linarith only [hs.1,mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  rw [div_le_iff₀ hn]
  linarith only [hs.2,mul_le_mul_of_nonneg_left hl Real.pi_pos.le]

theorem separated {c : ℂ} (hc : ‖c‖ = 1) (hl : c.re ≤ 0) (hr : 0 ≤ r) :
    1 ≤ ‖(r:ℂ)-c‖ := by
  have he := BoundaryLog.norm_sq c 0
  rw [Complex.ofReal_zero,zero_sub,norm_neg,hc] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [BoundaryLog.norm_sq]
  linarith only [he,sq_nonneg r,mul_nonpos_of_nonneg_of_nonpos hr hl]

end
end VortexM2.Elm
