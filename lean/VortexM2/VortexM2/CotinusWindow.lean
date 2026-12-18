import VortexM2.AzaleaWindow

open Filter Set
namespace VortexM2.Cotinus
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
open Ulmus (amplitude powerSum)
open Acer (quotient moment)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

def window (d : ℝ) := d ∈ Ioc 0 (Real.pi/96)

theorem small (hl : 1+Real.log 96 ≤ L) : window (Limit.angle L) := by
  have h : 0 ≤ Real.log 96 := Real.log_nonneg (by norm_num)
  refine ⟨(Limit.angle_phase (by linarith only [hl,h] : 1 ≤ L)).1,?_⟩
  rw [Limit.angle,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  rw [← Real.exp_log (by norm_num : (0:ℝ)<96),← Real.exp_neg,Real.exp_le_exp]
  linarith only [hl]

theorem later (hi : 3 ≤ i) (hx : x ∈ Icc (-1:ℝ) 1) : window (Limit.angle (place i x)) := by
  have hh := (PanelTrace.locate_range (a:=Graded.windows.edge i) (Graded.windows.step i) hx).1
  exact small ((show 1+Real.log 96 ≤ Graded.edge 3 from le_rfl).trans
    ((Graded.edge_order hi).trans hh))

theorem window.full (hd : window d) : Catalpa.Full d :=
  ⟨⟨hd.1,by linarith only [hd.2,Real.pi_pos]⟩,by linarith only [hd.2]⟩

theorem window.inner (hd : window d) (hx : x ∈ Icc start 96) : d*x ∈ Ioc 0 Real.pi := by
  have hu := lt_of_lt_of_le (by norm_num [Lime.start] : 0 < start) hx.1
  exact ⟨mul_pos hd.1 hu,(mul_le_mul_of_nonneg_left hx.2 hd.1.le).trans
    (by linarith only [hd.2])⟩

theorem window.ratio (hd : window d) (hm : 2 ≤ m) : d/m ∈ Ioc (0:ℝ) (1/60) := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := by linarith only [hp]
  exact ⟨div_pos hd.1 hn,(div_le_iff₀ hn).mpr (by linarith only [hd.2,hp,Real.pi_lt_d2])⟩

theorem gap (hp : Profile m F M) (hd : window d) (p : Bool) :
    1-vertex m F d p = (↑(d/m:ℝ):ℂ)*shift m F d p := by
  have hn : (↑(d/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (hd.ratio hp.order.1).1.ne'
  have he : (1-vertex m F d p)/(↑(d/m:ℝ):ℂ) = shift m F d p := by
    cases p <;> simp [shift,Maple.pick,Maple.vector,vertex,← neg_div,neg_sub]
  rw [← he,mul_div_cancel₀ _ hn]

end
end VortexM2.Cotinus
