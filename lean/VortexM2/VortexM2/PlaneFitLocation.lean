import VortexM2.PlaneFitPair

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

def site (c : Block) (k : ℕ) (i : Fin 32) := atNode c k (Fine.node i)

theorem site_mem (hk : k < count c) (i : Fin 32) : Hol.Regular (site c k i) :=
  regular hk (Fine.node_mem i)

theorem move_diff (c : Block) (x y : ℝ) : |move c x - move c y| = |x-y| := by
  cases c <;> simp only [move]
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
  · rw [add_sub_add_left_eq_sub]

theorem step_abs (hk : k < count c) : |step c k| ≤ 2^59 := by
  obtain ⟨hl,hu⟩ := heights hk
  rw [abs_of_pos (gi.trans_le hl)]
  exact hu.trans (by norm_num [R])

theorem nearby (hk : k < count c) (i : Fin 32) :
    |point c k i - site c k i| ≤ 1/2^320 := by
  rw [site,atNode,point,move_diff, ← mul_sub,add_sub_add_left_eq_sub,abs_mul]
  exact (mul_le_mul (step_abs hk) (Fine.node_error i) (abs_nonneg _) (by positivity)).trans
    (by norm_num [Fine.scale])

theorem mass (i : Fin 32) : |gauss32Weight i| ≤ 1 := by
  rw [abs_of_nonneg (gauss32Weight_nonnegative i), ← gauss32Weight_mass]
  exact Finset.single_le_sum (f := gauss32Weight)
    (fun j _ => gauss32Weight_nonnegative j) (Finset.mem_univ i)

end
end VortexM2.PlaneFit
