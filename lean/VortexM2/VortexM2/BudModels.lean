import VortexM2.BudChange

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def Test (m : ℕ) : Prop :=
  ∀ i < 10, ∀ t ∈ Icc (knot i) (knot (i+1)), ∀ j < m,
    ‖Sepal.defectAt (angle m t) (approx m i t) (Lens.root m j)
      (Frond.pole (Frond.data m i) j (position i t))‖ ≤ Sepal.scale j (angle m t)/2^75

theorem transfer (hm : m ∈ Icc 2 3) (he : Test m) : Sepal.Test m (Sepal.source m) := by
  intro i hi t ht j hj
  have hv := Mask.near (Sepal.time_domain hi ht)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh := div_pos hv.pos hm'
  have hl : Mask.angle t/m ≤ angle m t := div_le_div_of_nonneg_right hv.le hm'.le
  have hg : angle m t-Mask.angle t/m ≤ angle m t/2^146 := by
    rw [angle,← sub_div,div_right_comm (Grove.angle t)]
    exact div_le_div_of_nonneg_right hv.gap hm'.le
  exact compare (extent hm hi ht) hh hl hg (range hm hi ht) (height hm hi ht)
    (Lens.root_norm _ _) (Sepal.pole_bound hm hi hj ht) (he i hi t ht j hj)

structure Models (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop where
  nodes : Grove.Nodes m F
  before : Grove.Before m F
  remote : Test m
  fit : Grove.Fit m F α c

theorem two (h : Models 2 initialNewtonProfile Boxes.u2 c) :
    Sepal.Models 2 initialNewtonProfile Boxes.u2 c :=
  ⟨h.nodes,h.before,transfer ⟨le_rfl,by decide⟩ h.remote,h.fit⟩

theorem three (h : Models 3 Solo.F Boxes.u3 c) :
    Sepal.Models 3 Solo.F Boxes.u3 c :=
  ⟨h.nodes,h.before,transfer ⟨by decide,le_rfl⟩ h.remote,h.fit⟩

end
end VortexM2.Bud
