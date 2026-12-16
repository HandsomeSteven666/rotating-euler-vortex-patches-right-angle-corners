import VortexM2.BoundaryLogWidth

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


def Grid.Fits (q : Grid a b) (d : ℝ) :=
  ∀ i < q.count, 0 < q.width i → Width d (q.edge i) (q.width i)

def Grids.Fits (p : Grids d) := p.first.Fits d ∧ p.second.Fits d

theorem Grid.cover_of_fits (q : Grid a b) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) (hs : a < b → ∀ x ∈ Icc a b, Retained d x)
    (hw : q.Fits d) : q.Cover (shortDensity m F d) d := by
  intro i hi hh
  obtain ⟨R,hr,hl,hc⟩ := hw i hi hh
  refine ⟨R,_,hr,density_disc ht hg hm hd ha hh.le ?_ hr hl,hc⟩
  intro x hx
  rw [q.last] at hx
  exact hs ((q.left i).trans_lt ((sub_pos.mp hh).trans_le (q.right hi))) x
    ⟨(q.left i).trans hx.1,hx.2.trans (q.right hi)⟩

theorem Grids.cover_of_fits (p : Grids d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) (hw : p.Fits) : p.Cover (shortDensity m F d) :=
  ⟨p.first.cover_of_fits ht hg hm hd ha (fun _ _ => before hd) hw.1,
   p.second.cover_of_fits ht hg hm hd ha (fun h _ => after hd h) hw.2⟩

theorem Grids.accuracy (p : Grids d) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) (hw : p.Fits) :
    |short m F d - p.eval (evalDensity snapped m F d)| ≤ trimCost + (ruleCost + logCost) := by
  have hr := p.rule_error hm.1 hg hd (p.cover_of_fits ht hg hm hd ha hw)
  have hl := p.rounding snapped_ok hm hg hd ha
  rw [abs_sub_comm] at hl
  exact (abs_sub_le _ _ _).trans (add_le_add (removed hm hg hd)
    ((abs_sub_le _ _ _).trans (add_le_add hr hl)))

end
end VortexM2.BoundaryLog
