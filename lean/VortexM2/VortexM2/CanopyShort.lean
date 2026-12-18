import VortexM2.CanopyCodes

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

open Reach (grid)
variable {r₀ : ℕ → ℤ}

def shortValue (r₀ : ℕ → ℤ) (m : ℕ) (F : ℝ → ℝ) (L : ℝ) (hl : 1 ≤ L) :=
  if 78 ≤ L then lookup r₀ L else
    (grid (Limit.angle_phase hl)).eval (Wing.fast m F (Limit.angle L))

theorem carry (hm : m ∈ Icc 2 3) (hg : Frame (Hol.source A) F M)
    (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/2^108) (ha : 1/2^300 ≤ d/2^100) :
    |(grid hd).eval (shortDensity m F d)-stencil (payload F d)| ≤ 96*d*2^34 := by
  have hx : d ≤ 1/3072 := hl.trans (by norm_num)
  rw [grid,if_pos hx,← scaled_sum hd hx]
  apply interval_cost hd (by positivity)
  · exact (Reach.narrow hd).first.change fun _ _ hs => Tangent.total_error hm hg hd hl ha
      (before hd hs) (hs.2.trans ((trim hd).left.le.trans (by linarith only [hd.1])))
  exact (Reach.narrow hd).second.change fun h _ hs => Tangent.total_error hm hg hd hl ha
    (after hd h hs) (hs.2.trans (min_le_left _ _))

theorem short_error (ht : Disk.audit A = true) (hg : Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checked F r₀) (hl : L ∈ Icc (1:ℝ) 128)
    (ha : 1/2^300 ≤ Limit.angle L/2^100) :
    |(grid (Limit.angle_phase hl.1)).eval (shortDensity m F (Limit.angle L)) -
      shortValue r₀ m F L hl.1| ≤ logCost := by
  rw [shortValue]
  split
  · next hv =>
    have hn : L ∈ Icc (78:ℝ) 128 := ⟨hv,hl.2⟩
    have hh := Tangent.after_78 hv
    have he := carry hm hg (Limit.angle_phase hl.1) hh ha
    exact (abs_sub_le _ _ _).trans ((add_le_add he
      ((abs_sub_le _ _ _).trans (add_le_add (table_error ht hg hn) (table_round hc hn)))).trans
        (by unfold logCost;linarith only [hh]))
  exact Wing.fast_error hm hg (Limit.angle_phase hl.1) _

end
end VortexM2.Canopy
