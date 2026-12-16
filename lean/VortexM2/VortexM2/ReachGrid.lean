import VortexM2.ReachMirror
import VortexM2.ReachNarrow

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

open Moments (mid)

def upper (hd : 0 < d) : Grid (high d) (top d) :=
  panelGrid hd 77 10 (upper_start hd)
    (by rw [pad];exact le_trans (min_le_left _ _) (by linarith only [hd]))

theorem upper_step (hd : 0 < d) : Step (upper hd) d (d/8) := by
  rw [show d/8 = pad d*2^77 by rw [pad];ring,upper]
  apply rate

theorem upper_fine (hd : 0 < d) (q : Grid (high d) (top d)) (hr : Step q d (d/8)) :
    Fine d q := by
  intro i _ hh
  have hu := (midpoint (a:=q.edge i) hh.le).1
  have hl := q.last i
  rcases hr i hh with ⟨he,hf⟩|he
  · right
    exact ⟨by linarith only [hu,he,hf,hl,hh],le_min (by linarith only [he,hu,hd])
      (le_trans (by linarith only [he,hu]) (le_abs_self _))⟩
  exact through hh (le_min (by linarith only [he,hd,hu])
    (le_trans (by linarith only [he,hu]) (le_abs_self _)))

def wide (hd : d ∈ Ioc 0 Real.pi) : Grids d :=
  ⟨reflected (lower hd.1),upper hd.1⟩

theorem wide_size (hd : d ∈ Ioc 0 Real.pi) :
    (wide hd).first.count+(wide hd).second.count = 7210 := rfl

def grid (hd : d ∈ Ioc 0 Real.pi) : Grids d :=
  if d ≤ 1/3072 then narrow hd else wide hd

theorem grid_size (hd : d ∈ Ioc 0 Real.pi) :
    (grid hd).first.count+(grid hd).second.count = if d ≤ 1/3072 then 2450 else 7210 := by
  unfold grid
  split
  · exact narrow_size hd
  exact wide_size hd

theorem grid_cover (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) :
    (grid hd).Cover (shortDensity m F d) := by
  unfold grid
  split
  · next hs =>
    have he := narrow_fine hd hs
    exact covers ht hg hm hd ha _ he.1 he.2
  exact covers ht hg hm hd ha (wide hd) (mirror hd _ (low_step hd.1))
    (upper_fine hd.1 _ (upper_step hd.1))

end
end VortexM2.Reach
