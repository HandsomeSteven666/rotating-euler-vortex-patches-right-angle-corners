import VortexM2.ProbeVertex

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Panels

theorem inside (flag : Bool) (hx : x < roof) (hy : y < roof) :
    IntervalIntegrable (value flag) volume x y := by
  apply ContinuousOn.intervalIntegrable
  intro u hu
  rw [uIcc] at hu
  have h : u < roof := hu.2.trans_lt (max_lt hx hy)
  exact ((weight_cont 7).continuousAt.mul (d_price flag h).continuousAt).continuousWithinAt

theorem chord_le (flag : Bool) (hx : x ∈ Ico 0 roof) (hy : y ∈ Ico 0 roof) (hxy : x < y)
    (hu : Probe.price flag x ≤ u) (hv : Probe.price flag y ≤ v) {t : ℝ} (ht : t ∈ Icc x y) :
    Probe.price flag t ≤ u+(t-x)*((v-u)/(y-x)) := by
  have hd := sub_pos.mpr hxy
  have hl := div_nonneg (sub_nonneg.mpr ht.2) hd.le
  have hr := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have h1 : (y-t)/(y-x)+(t-x)/(y-x) = 1 := by field_simp
  have he := (Probe.convex flag).2 hx hy hl hr h1
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (y-t)/(y-x)*x + (t-x)/(y-x)*y = t by field_simp; ring] at he
  refine (he.trans (add_le_add (mul_le_mul_of_nonneg_left hu hl)
    (mul_le_mul_of_nonneg_left hv hr))).trans_eq ?_
  field_simp
  ring

def path (flag : Bool) (b : ℚ) : Node → List Node → Bool
  | p, [] => Probe.vertex flag p && checkW 7 p.x && decide (p.x = b)
  | p, q::qs => Probe.vertex flag p && checkW 7 p.x && decide (p.x < q.x) &&
      path flag b q qs

def cert (flag : Bool) (b c : ℚ) (p : Node) (ps : List Node) :=
  path flag b p ps && decide (p.x = 0 ∧ bill 7 p ps ≤ c)

variable {flag : Bool} {p q : Node} {b c : ℚ} {ps : List Node}

theorem head (h : path flag b p ps = true) :
    Probe.vertex flag p = true ∧ checkW 7 p.x = true := by
  cases ps <;> simp only [path,Bool.and_eq_true] at h
  · exact h.1
  exact h.1.1

theorem step
    (hp : Probe.vertex flag p = true ∧ checkW 7 p.x = true)
    (hq : Probe.vertex flag q = true ∧ checkW 7 q.x = true) (h : p.x < q.x) :
    (∫ t in (p.x:ℝ)..q.x, value flag t) ≤ (up (Panels.price 7 p q) : ℝ) := by
  obtain ⟨hx,hu⟩ := Probe.vertex_ok hp.1
  obtain ⟨hy,hv⟩ := Probe.vertex_ok hq.1
  have hxy : (p.x:ℝ) < q.x := by exact_mod_cast h
  have hc : Continuous (chord 7 p.x p.c (rise p q)) := (weight_cont 7).mul
    (continuous_const.add ((continuous_id'.sub continuous_const).mul continuous_const))
  refine le_trans (intervalIntegral.integral_mono_on hxy.le (inside flag hx.2 hy.2)
    (hc.intervalIntegrable _ _) ?_) (panel (by decide) h hp.2 hq.2)
  intro t ht
  have hp' := Probe.chord_le flag hx hy hxy hu hv ht
  unfold chord rise
  push_cast
  exact mul_le_mul_of_nonneg_left hp' (Vertical.wpos _ _).le

theorem sum (hb : (b:ℝ) < roof) (h : path flag b p ps = true) :
    (∫ t in (p.x:ℝ)..(b:ℝ), value flag t) ≤ (bill 7 p ps:ℝ) := by
  induction ps generalizing p with
  | nil =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [bill,h.2]
  | cons q qs ih =>
    have hp := Probe.head h
    rw [path,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have hq := Probe.head h.2
    have hx := (Probe.vertex_ok hp.1).1.2
    have hy := (Probe.vertex_ok hq.1).1.2
    have hs := Probe.step hp hq h.1.2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (inside flag hx hy) (inside flag hy hb),bill,Rat.cast_add]
    exact add_le_add hs (ih h.2)

theorem cert_ok (hb : (b:ℝ) < roof) (h : cert flag b c p ps = true) :
    (∫ t in (0:ℝ)..(b:ℝ), value flag t) ≤ (c:ℝ) := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu := Probe.sum hb h.1
  rw [h.2.1,Rat.cast_zero] at hu
  exact hu.trans (Rat.cast_le.mpr h.2.2)

end
end VortexM2.Probe
