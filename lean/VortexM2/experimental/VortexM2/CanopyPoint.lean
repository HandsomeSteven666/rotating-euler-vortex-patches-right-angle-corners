import VortexM2.CanopyEllipse
import VortexM2.CanopyField

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

open PanelTrace RootGrid

def trace (A : Wall.Poly) (x L : ℝ) := (total A x L).re
def table (A : Wall.Poly) (x : ℝ) := trace A x ∘ locate 78 50

theorem extension (ht : Disk.audit A = true) (hx : Site x) :
    TracePanel.Extension unitAnnulus (2^22) (table A x) := by
  let f := total A x
  have he : joukowskiPull (f ∘ affine 78 50) = f ∘ panelJoukowski 103 25 := by
    funext W
    simp only [joukowskiPull,Function.comp_apply,affine,panelJoukowski]
    exact congrArg f (by push_cast;ring)
  refine ⟨f ∘ affine 78 50,?_,?_,?_⟩
  · rw [he]
    intro W hw
    have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (Disk.radii hw).1)
    exact (total_bound ht hx (ellipse hw)).1.comp (panelJoukowski_analyticAt hn)
  · rw [he]
    exact fun W hw => (total_bound ht hx (ellipse hw)).2
  intro w _
  rw [Function.comp_apply,affine_real]
  rfl

theorem point_error (ht : Disk.audit A = true) (hx : Site x) (hl : L ∈ Icc (78:ℝ) 128) :
    |trace A x L-interp 112 (table A x) (parameter L)| ≤ 1/2^87 := by
  obtain ⟨f,hf,hb,hr⟩ := extension ht hx
  have hv := inside hl
  have he := analytic_error hf hb (by decide : 0 < 112) hv
  rw [hr _ hv,TracePanel.interp_match hr] at he
  have hi : table A x (parameter L) = trace A x L := by rw [table,Function.comp_apply,invert]
  rw [hi] at he
  exact he.trans (by norm_num)

end
end VortexM2.Canopy
