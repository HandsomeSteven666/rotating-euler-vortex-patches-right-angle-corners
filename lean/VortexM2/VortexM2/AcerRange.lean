import VortexM2.RedwoodWindow

open Filter Set
namespace VortexM2.Acer
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}
def tiny (d : ℝ) := d ∈ Ioc 0 (18/10^9)

theorem small (hl : 20 ≤ L) : tiny (Limit.angle L) := by
  have hp : (2718/1000:ℝ)^19 ≤ Real.exp 19 := by
    rw [show (19:ℝ) = (19:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  refine ⟨(Limit.angle_phase (by linarith only [hl] : 1 ≤ L)).1,?_⟩
  rw [Limit.angle,← neg_sub,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := hp.trans (Real.exp_le_exp.mpr (by linarith only [hl] : 19 ≤ L-1))
  linarith only [Real.pi_lt_d2,h]

theorem later (hi : 7 ≤ i) (hx : x ∈ Icc (-1:ℝ) 1) : tiny (Limit.angle (place i x)) := by
  have hh := (PanelTrace.locate_range (a:=Graded.windows.edge i) (Graded.windows.step i) hx).1
  exact small ((show 20 ≤ Graded.edge 7 by norm_num [Graded.edge]).trans
    ((Graded.edge_order hi).trans hh))

theorem tiny.phase (hd : tiny d) : d ∈ Ioc 0 Real.pi :=
  ⟨hd.1,by linarith only [hd.2,Real.pi_gt_three]⟩

theorem tiny.ceiling_eq (hd : tiny d) : ceiling d = 96 := by
  rw [Clover.ceiling,BoundaryLog.top,min_eq_left (by linarith only [hd.2,Real.pi_gt_three]),
    mul_div_cancel_right₀ _ hd.1.ne']


def band (s : ℝ) := s ∈ Ioc 0 (2/10^6)
theorem band.phase (hs : band s) : s ∈ Ioc 0 Real.pi :=
  ⟨hs.1,by linarith only [hs.2,Real.pi_gt_three]⟩

theorem tiny.sub (hd : tiny d) : band d :=
  ⟨hd.1,hd.2.trans (by norm_num)⟩

theorem tiny.inner (hd : tiny d) (hx : x ∈ Icc start 96) : band (d*x) := by
  have hu := lt_of_lt_of_le (by norm_num [Lime.start] : 0 < start) hx.1
  exact ⟨mul_pos hd.1 hu,(mul_le_mul hd.2 hx.2 hu.le (by norm_num)).trans (by norm_num)⟩

theorem tiny.ratio (hd : tiny d) (hm : 2 ≤ m) : d/m ∈ Ioc (0:ℝ) (9/10^9) := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := by linarith only [hp]
  exact ⟨div_pos hd.1 hn,(div_le_iff₀ hn).mpr (by linarith only [hd.2,hp])⟩

end
end VortexM2.Acer
