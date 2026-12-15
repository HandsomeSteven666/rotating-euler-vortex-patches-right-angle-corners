import VortexM2.ArchPatch

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Panels Barrier

def path (b : ℚ) : Node → List Node → Bool
  | p, [] => vertex (9/2) (270139/10^5) p && checkW 8 p.x && decide (p.x = b)
  | p, q::qs => vertex (9/2) (270139/10^5) p && checkW 8 p.x && decide (p.x < q.x) &&
      path b q qs

def cert (b c : ℚ) (p : Node) (ps : List Node) :=
  path b p ps && decide (p.x = 0 ∧ bill 8 p ps ≤ c)

variable {p q : Node} {b c : ℚ} {ps : List Node}

theorem head (h : path b p ps = true) :
    vertex (9/2) (270139/10^5) p = true ∧ checkW 8 p.x = true := by
  cases ps <;> simp only [path,Bool.and_eq_true] at h
  · exact h.1
  exact h.1.1

theorem val_ok : 0 ≤ (270139/10^5:ℚ) ∧
    ((270139/10^5:ℚ):ℝ) ≤ height 8 ((9/2:ℚ):ℝ) :=
  a_ok (by decide) (by decide +kernel)

abbrev baseline := Barrier.P 8 roof

theorem sum (hb : (b:ℝ) < roof) (h : path b p ps = true) :
    (∫ t in (p.x:ℝ)..(b:ℝ), baseline t) ≤ (bill 8 p ps:ℝ) := by
  have hr : ((9/2:ℚ):ℝ) = roof := by norm_num [roof]
  obtain ⟨ha,hA⟩ := val_ok
  induction ps generalizing p with
  | nil =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [bill,h.2]
  | cons q qs ih =>
    have hp := Arch.head h
    rw [path,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have hq := Arch.head h.2
    have hx := (vertex_ok _ ha hA hp.1).1.2
    have hy := (vertex_ok _ ha hA hq.1).1.2
    have hs := Panels.step (by decide : 1 ≤ 8) ha hA hp hq h.1.2
    rw [hr] at hx hy hs
    rw [baseline,← intervalIntegral.integral_add_adjacent_intervals
      (before 8 hx hy) (before 8 hy hb),bill,Rat.cast_add]
    exact add_le_add hs (ih h.2)

theorem cert_ok (hb : (b:ℝ) < roof) (h : cert b c p ps = true) :
    (∫ t in (0:ℝ)..(b:ℝ), baseline t) ≤ (c:ℝ) := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu := Arch.sum hb h.1
  rw [h.2.1,Rat.cast_zero] at hu
  exact hu.trans (Rat.cast_le.mpr h.2.2)

end
end VortexM2.Arch
