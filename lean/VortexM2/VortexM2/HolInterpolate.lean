import VortexM2.HolInterval

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

open RootGrid
variable {G : ℝ → ℝ} {Y : ℝ} {n : ℕ}

theorem add_rule (n : ℕ) (F G : ℝ → ℝ) (x : ℝ) :
    interp n (fun t => F t + G t) x = interp n F x + interp n G x := by
  simp only [weights,mul_add,Finset.sum_add_distrib]

theorem local_error (ht : Disk.audit A = true) (hg : Frame (source A) G Y)
    (hn : 0 < n) (hx : x ∈ Ioc (-1:ℝ) 1) :
    |localTerm A x - interp n (localTerm A) x| ≤ 8*(3000*R)/2^n * R := by
  let L := area A Window.gap (1-Window.gap)
  let U := area A (1+Window.gap) R
  have ha := interval_error ht hg
    (by norm_num [Window.gap] : Window.gap ≤ 1-Window.gap) (fun _ h => left h) hn hx
  have hb := interval_error ht hg
    (by norm_num [Window.gap,R] : 1+Window.gap ≤ R) (fun _ h => right h) hn hx
  have he : localTerm A = fun y => L y + U y := by rfl
  rw [he,add_rule,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [← mul_add]
  have hp := rp
  exact mul_le_mul_of_nonneg_left (by linarith only [Window.gi]) (by positivity)

theorem local_176 (ht : Disk.audit A = true) (hg : Frame (source A) G Y)
    (hx : x ∈ Ioc (-1:ℝ) 1) :
    |localTerm A x - interp 176 (localTerm A) x| ≤ 2*residualCap :=
  (local_error ht hg (by decide : 0 < 176) hx).trans (by norm_num [R,residualCap])

end
end VortexM2.Hol
