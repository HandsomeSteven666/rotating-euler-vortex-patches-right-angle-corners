import VortexM2.BridgeIntegral

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

theorem pc : 0 < Tail.cut := by unfold Tail.cut;positivity
theorem cp : Tail.cut ∈ Ioc 0 Real.pi := ⟨pc,near_pi⟩

theorem change_A (h : Frame P G Y) (m : ℕ) (hr : r ∈ Ioc 0 Tail.cut) :
    |Tail.momentA m G r - Tail.momentA m G Tail.cut| ≤ 70*Tail.cut := by
  have hi : IntervalIntegrable (fun s => Tail.base m s (G s)) volume r Tail.cut := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2]
    exact (Tail.base_i m h.meas h.cap ⟨hr.1,hr.2.trans near_pi⟩).1.mono_set
      (Ioc_subset_Ioc_right near_pi)
  unfold Tail.momentA
  rw [← intervalIntegral.integral_add_adjacent_intervals hi (Tail.base_i m h.meas h.cap cp),
    add_sub_cancel_right,← Real.norm_eq_abs]
  have hh : ∀ s ∈ uIoc r Tail.cut, ‖Tail.base m s (G s)‖ ≤ 70 := by
    rw [uIoc_of_le hr.2]
    intro s hs
    have hx : s ∈ Ioc 0 Real.pi := ⟨hr.1.trans hs.1,hs.2.trans near_pi⟩
    rw [Real.norm_eq_abs]
    exact Tail.base_bound m hx ⟨(h.cap _ hx).1,(h.cap _ hx).2.2⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
  linarith only [hr.1]

def primitive0 (P : ℝ → ℝ) (z : ℝ) := ∫ u in (0:ℝ)..z, mellinF0 P u

def edgePart (m : ℕ) (P G : ℝ → ℝ) (r : ℝ) :=
  Tail.momentB m G Tail.cut + Real.log (Tail.cut/r) -
    primitive0 P (centerZ Tail.cut) + primitive0 P (centerZ r)

theorem change_B (h : Frame P G Y) (hm : 2 ≤ m) (hr : r ∈ Ioc 0 Tail.cut) :
    |Tail.momentB m G r - edgePart m P G r| ≤ 610*Tail.cut := by
  have hi : IntervalIntegrable (fun s => Tail.edge m s (G s)) volume r Tail.cut := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2]
    exact (Tail.edge_i m h.meas h.cap ⟨hr.1,hr.2.trans near_pi⟩).1.mono_set
      (Ioc_subset_Ioc_right near_pi)
  have hf (a b : ℝ) := (f0_cont h).intervalIntegrable (μ:=volume) a b
  rw [edgePart,Tail.momentB,← intervalIntegral.integral_add_adjacent_intervals hi
    (Tail.edge_i m h.meas h.cap cp),Tail.momentB,primitive0,primitive0,
    ← intervalIntegral.integral_add_adjacent_intervals (hf 0 (centerZ r))
      (hf _ (centerZ Tail.cut))]
  convert integrated_edge h hm hr using 2
  ring

theorem ratio_sq (h : Frame P G Y) (hd : d ∈ Ioc 0 Real.pi) :
    |(G d/d)^2 - (mellinQ P (centerZ d))^2| ≤ 9*d := by
  have hu := h.q (zmem hd)
  have hv : |G d/d| ≤ 5 := by
    rw [abs_of_nonneg (div_nonneg (h.cap _ hd).1 hd.1.le),div_le_iff₀ hd.1]
    exact (h.cap _ hd).2.2
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith only [hu,hv])) (h.ratio hd)
    (abs_nonneg _) (by norm_num)

end
end VortexM2.Bridge
