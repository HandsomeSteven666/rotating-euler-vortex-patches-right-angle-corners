import VortexM2.ReachSmall

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

open Moments (mid)

def Fine (d : ℝ) (q : Grid a b) : Prop :=
  ∀ i < q.count, 0 < q.width i → Allowed d (mid (q.edge i) (q.width i)) (q.width i*(5/4))

variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100)
include ht hg hm hd ha

theorem cover (q : Grid a b) (hb : b ≤ top d) (hf : Fine d q)
    (hs : a < b → ∀ x ∈ Icc a b, Retained d x) :
    q.Cover (shortDensity m F d) d := by
  intro i hi hh
  have hx (x : ℝ) (h : x ∈ Icc (q.edge i) (q.edge i+q.width i)) : Retained d x := by
    rw [q.last] at h
    exact hs ((q.left i).trans_lt ((sub_pos.mp hh).trans_le (q.right hi))) x
      ⟨(q.left i).trans h.1,h.2.trans (q.right hi)⟩
  have hu := (midpoint (a:=q.edge i) hh.le).2
  rw [q.last] at hu
  have hz (Z : ℂ) (hw : ‖Z-mid (q.edge i) (q.width i)‖ ≤ q.width i*((4+1)/4)) :
      Tube d (mid (q.edge i) (q.width i)) Z :=
    ⟨hx _ (midpoint hh.le),(hf i hi hh).mono (by linarith only [hw])⟩
  have hr (x : ℝ) (h : x ∈ Icc (q.edge i) (q.edge i+q.width i)) :=
    at_real ht hg hm hd ha (hx x h)
  rcases le_total (1/2^24) d with hl|hl
  · exact ⟨4,_,by norm_num,⟨analyticDensity A m d (F d),
      fun Z hw => analyticDensity_bound (hz Z hw) ht hg hm hd ha,hr⟩,budget4 hl⟩
  have he : mid (q.edge i) (q.width i) ≤ 96*d := hu.trans
    ((q.right hi).trans (hb.trans (min_le_left _ _)))
  have hbudget : 8/(4:ℝ)^64*(2^28/d) ≤ densityCost d :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : 8/(4:ℝ)^64 ≤ 8/(13/4)^64)
      (by have := hd.1;positivity)) (VortexM2.Lens.density_budget hd.1)
  exact ⟨4,_,by norm_num,⟨analyticDensity A m d (F d),
    fun Z hw => normalized_bound ht hg (hz Z hw) he hm hd hl ha,hr⟩,hbudget⟩

theorem covers (q : Grids d) (h₁ : Fine d q.first) (h₂ : Fine d q.second) :
    q.Cover (shortDensity m F d) := by
  have hs := trim hd
  exact ⟨cover ht hg hm hd ha q.first (hs.left.le.trans (hs.right.trans hs.inside)) h₁
      (fun _ _ => before hd),
    cover ht hg hm hd ha q.second le_rfl h₂ (fun hh _ => after hd hh)⟩

end
end VortexM2.Reach
