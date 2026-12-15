import VortexM2.PlaneFitTerm

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}
variable {Q : ℕ → ℝ}

open Block
variable {U V : Block → ℕ → Fin 32 → ℝ}

theorem area_dist (c : Block) (he : ∀ k < count c, ∀ i, |U c k i - V c k i| ≤ d) :
    |area U c - area V c| ≤ count c * (32*d) := by
  rw [area,area,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (k : ℕ) (hk : k ∈ Finset.range (count c)) :
      |(∑ i, U c k i) - ∑ i, V c k i| ≤ 32*d := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => he k (Finset.mem_range.mp hk) i)).trans_eq
      (by simp)
  exact (Finset.sum_le_sum h).trans_eq (by simp)

theorem total_dist (he : ∀ c, ∀ k < count c, ∀ i, |U c k i - V c k i| ≤ d) :
    |total U - total V| ≤ 6432*d := by
  have h (c : Block) := area_dist c (he c)
  unfold total
  rw [add_sub_add_comm, add_sub_add_comm (area U small + area U left),
    add_sub_add_comm (area U small), add_sub_add_comm (area U right)]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h small) (h left)))
      ((abs_add_le _ _).trans (add_le_add (h right) (h middle)))))
    (h far)).trans_eq ?_)
  norm_num [count]
  ring

def assembled (Q : ℕ → ℝ) (j : ℕ) := total (contribution Q j)

theorem assembled_error (hg : Frame P G Y) (hl : Flat.Lip P) (hq : Accurate P Q)
    (hj : j < 176) :
    |NearQuad.localSum (Primitive.sectionAt P (zeta j)) - assembled Q j| ≤ 1/2^78 := by
  rw [local_eq,assembled]
  exact (total_dist (fun _ _ hk i => term_error hg hl hq hj hk i)).trans (by norm_num)

end
end VortexM2.PlaneFit
