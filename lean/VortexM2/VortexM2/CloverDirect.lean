import VortexM2.CloverPacket

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open MeasureTheory

theorem integrable (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi) :
    IntervalIntegrable (ray m F d) volume floor (ceiling d) := by
  have hf := trim hd
  have hl := hf.apart.le.trans (hf.left.le.trans (hf.right.trans hf.inside))
  have hj := (short_i hm hg hd hf.first.le hl le_rfl).comp_mul_left d
  rw [show pad d/d = floor from (div_eq_iff hd.1.ne').mpr (by
      rw [mul_comm];exact (endpoints hd).1.symm)] at hj
  apply (hj.const_mul d).congr
  change (fun x => d*shortDensity m F d (d*x)) =ᵐ[volume.restrict (Set.uIoc floor (ceiling d))]
    ray m F d
  rw [uIoc_of_le (floor_le.trans (height hd))]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact scaled hm hd (Ioc_subset_Icc_self hx) F

def Target (m : ℕ) (F : ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  let d := Limit.angle (place i x)
  Track (ray m F d) floor (ceiling d) (table m i x) (9/10^13)

def Direct (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ x ∈ Icc (-1:ℝ) 1, Target m F i x

theorem close_at (hm : m ∈ Icc 2 3) (hg : Bridge.Frame P F M)
    (hi : i < 10) (hx : x ∈ Icc (-1:ℝ) 1) (ht : Target m F i x) :
    |Graded.actual m F i x-table m i x| ≤ 1/10^12 := by
  have hd := Limit.angle_phase (PanelTrace.locate_mem Graded.windows hi hx).1
  have he := Track.sound ht (integrable hm.1 hg hd)
  exact (abs_sub_le _ _ _).trans ((add_le_add (strip_error hm hg hd) he).trans (by norm_num))

theorem direct (hm : m ∈ Icc 2 3) (hg : Bridge.Frame P F M) (ht : Direct m F) :
    Grove.Close m F := fun i hi x hx => close_at hm hg hi hx (ht i hi x hx)

theorem close2 (ht : Direct 2 initialNewtonProfile) : Grove.Close 2 initialNewtonProfile :=
  direct ⟨le_rfl,by decide⟩ Bridge.frame2 ht

theorem close3 (ht : Direct 3 Solo.F) : Grove.Close 3 Solo.F :=
  direct ⟨by decide,le_rfl⟩ Bridge.frame3 ht

end
end VortexM2.Clover
