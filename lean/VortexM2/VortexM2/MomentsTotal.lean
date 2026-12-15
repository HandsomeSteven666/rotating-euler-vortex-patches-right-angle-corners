import VortexM2.MomentsPartition

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

def total (F : ℝ → ℝ) :=
  chain F Tail.cut 10 61 + chain F (1/8) 80 4 + group F 2 ((Real.pi-2)/50) 50

theorem total_error (ht : Test F) : |(∫ s in Tail.cut..Real.pi, F s) - total F| ≤ 2/10^13 := by
  have hl : Tail.cut ≤ 1/8 := by norm_num [Tail.cut]
  have hm : (1:ℝ)/8 ≤ 2 := by norm_num
  have hr : 2 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have h1 := chain_bound (k:=61) (n:=10) ht le_rfl (hm.trans hr)
    (by norm_num [Window.node,Tail.cut]) (fun _ hx hy => by simpa using small_block hx hy)
  have h2 := chain_bound (k:=4) (n:=80) ht hl hr (by norm_num [Window.node])
    (fun _ hx hy => by simpa using wide_block hx hy)
  have h3 := group_bound ht end_block
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (ht.sub le_rfl (hl.trans hm) hr) (ht.sub (hl.trans hm) hr le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (ht.sub le_rfl hl (hm.trans hr)) (ht.sub hl hm hr),total,
    add_sub_add_comm,add_sub_add_comm (∫ s in Tail.cut..(1:ℝ)/8, F s)]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans
    (by norm_num [unit]))

end
end VortexM2.Moments
