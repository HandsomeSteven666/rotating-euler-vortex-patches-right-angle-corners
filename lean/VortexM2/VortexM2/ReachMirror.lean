import VortexM2.ReachDisc
import VortexM2.ReachSplice

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

open Moments (mid)

def lower (hd : 0 < d) : Grid (pad d) (d/2) :=
  panelGrid hd 73 6 (half_start hd) (by rw [pad];exact le_of_eq (by ring))

theorem low_step (hd : 0 < d) : Step (lower hd) 0 (d/128) := by
  rw [show d/128 = pad d*2^73 by rw [pad];ring,lower]
  apply rate

theorem through (hh : 0 < h) (he : 125*h ≤ room d s) : Allowed d s (h*(5/4)) := by
  have hl : room d s ≤ s := min_le_left _ _
  exact Or.inr ⟨by linarith only [he,hl],by linarith only [he,hh]⟩

theorem mirror (hd : d ∈ Ioc 0 Real.pi) (q : Grid (pad d) (d/2)) (hr : Step q 0 (d/128)) :
    Fine d (reflected q) := by
  intro j hi hh
  change j < 2*q.count at hi
  change 0 < reflectNode q (j+1) - reflectNode q j at hh
  simp only [Grid.width,reflected,mid]
  by_cases h : j < q.count
  · rw [reflect_first q h,reflect_first q h.le] at hh ⊢
    have hb := hr j hh
    rw [Grid.width] at hb
    have hc := q.right h
    rcases hb with ⟨he,hf⟩|he
    · left
      exact ⟨by linarith only [hh,hf,hd.2,Real.pi_lt_four],
        le_min (by linarith only [he,hh]) (le_trans (by linarith only [hc,hh,he])
          (neg_le_abs _))⟩
    exact through hh (le_min (by linarith only [he,hh]) (le_trans
      (by linarith only [hc,hh,he]) (neg_le_abs _)))
  have hk : q.count ≤ j := by omega
  let i := 2*q.count-(j+1)
  have he : 2*q.count-j = i+1 := by unfold i;omega
  have hl : i < q.count := by unfold i;omega
  rw [reflect_second q (by omega : q.count ≤ j+1),reflect_second q hk,he] at hh ⊢
  have hx : d-q.edge i-(d-q.edge (i+1)) = q.width i := by unfold Grid.width;ring
  rw [hx] at hh ⊢
  have hc := q.right hl
  have hv := q.last i
  rcases hr i hh with ⟨hb,hf⟩|hb
  · right
    exact ⟨by linarith only [hh,hb,hf,hv],le_min (by linarith only [hh,hb,hc,hv])
      (le_trans (by linarith only [hb,hv,hh]) (neg_le_abs _))⟩
  exact through hh (le_min (by linarith only [hh,hb,hc,hv]) (le_trans
    (by linarith only [hb,hv,hh]) (neg_le_abs _)))

end
end VortexM2.Reach
