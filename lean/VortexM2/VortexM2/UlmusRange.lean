import VortexM2.CatalpaPaths
import VortexM2.AcerWindow

open Filter Set
namespace VortexM2.Ulmus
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

open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

def window (d : ℝ) := d ∈ Ioc 0 (1/2500)
def range (s : ℝ) := s ∈ Ioc 0 (1/25)

theorem small (hl : 10 ≤ L) : window (Limit.angle L) := by
  have hp : (2718/1000:ℝ)^9 ≤ Real.exp 9 := by
    rw [show (9:ℝ) = (9:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  refine ⟨(Limit.angle_phase (by linarith only [hl] : 1 ≤ L)).1,?_⟩
  rw [Limit.angle,← neg_sub,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := hp.trans (Real.exp_le_exp.mpr (by linarith only [hl] : 9 ≤ L-1))
  linarith only [Real.pi_lt_d2,h]

theorem later (hi : 6 ≤ i) (hx : x ∈ Icc (-1:ℝ) 1) : window (Limit.angle (place i x)) := by
  have hh := (PanelTrace.locate_range (a:=Graded.windows.edge i) (Graded.windows.step i) hx).1
  exact small ((show 10 ≤ Graded.edge 6 by norm_num [Graded.edge]).trans
    ((Graded.edge_order hi).trans hh))

theorem window.full (hd : window d) : Catalpa.Full d :=
  ⟨⟨hd.1,by linarith only [hd.2,Real.pi_gt_three]⟩,by linarith only [hd.2,Real.pi_gt_three]⟩

theorem range.phase (hs : range s) : s ∈ Ioc 0 Real.pi :=
  ⟨hs.1,by linarith only [hs.2,Real.pi_gt_three]⟩

theorem window.inner (hd : window d) (hx : x ∈ Icc start 96) : range (d*x) := by
  have hu := lt_of_lt_of_le (by norm_num [Lime.start] : 0 < start) hx.1
  exact ⟨mul_pos hd.1 hu,(mul_le_mul hd.2 hx.2 hu.le (by norm_num)).trans (by norm_num)⟩

theorem window.ratio (hd : window d) (hm : 2 ≤ m) : d/m ∈ Ioc (0:ℝ) (1/5000) := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := by linarith only [hp]
  exact ⟨div_pos hd.1 hn,(div_le_iff₀ hn).mpr (by linarith only [hd.2,hp])⟩

theorem gap (hp : Profile m F M) (hd : window d) (p : Bool) :
    1-vertex m F d p = (↑(d/m:ℝ):ℂ)*shift m F d p := by
  have hn : (↑(d/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (hd.ratio hp.order.1).1.ne'
  have he : (1-vertex m F d p)/(↑(d/m:ℝ):ℂ) = shift m F d p := by
    cases p <;> simp [shift,Maple.pick,Maple.vector,vertex,← neg_div,neg_sub]
  rw [← he,mul_div_cancel₀ _ hn]

end
end VortexM2.Ulmus
