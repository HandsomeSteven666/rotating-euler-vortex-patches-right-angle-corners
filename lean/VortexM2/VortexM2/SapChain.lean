import VortexM2.SapLocal

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
variable {Q D : ℝ → ℝ}

/-- Each segment may use its own polynomial. Only the values need to
match at the two joins. -/
structure Segment (m : ℕ) (F : ℝ → ℝ) (n : ℕ) (e : ℝ) (Q : ℝ → ℝ)
    (a b : ℝ) (P D : ℝ → ℝ) : Prop where
  pos : 0 < a
  order : a ≤ b
  last : b ≤ Real.pi
  coeff : Continuous P
  slope : Continuous D
  deriv : ∀ t, HasDerivAt P (D t) t
  values : ∀ s ∈ Icc a b, Q s = P (time s)
  error : ∀ s ∈ Icc a b, |modes m F s s (n+1)-(D (time s)+n*P (time s))| ≤ e

inductive Chain (m : ℕ) (F : ℝ → ℝ) (n : ℕ) (e : ℝ) (Q : ℝ → ℝ) : ℝ → Prop
  | top (ht : Q Real.pi = 0) : Chain m F n e Q Real.pi
  | step {a b : ℝ} {P D : ℝ → ℝ}
    (hs : Segment m F n e Q a b P D) (hc : Chain m F n e Q b) : Chain m F n e Q a

def defect (m : ℕ) (F : ℝ → ℝ) (n : ℕ) (Q : ℝ → ℝ) (h a : ℝ) :=
  (∫ s in a..Real.pi, modes m F h s (n+1)) - h*(h/a)^n*Q a

theorem Segment.add (hs : Segment m F n e Q a b P D) (hm : 1 ≤ m) (hf : Measurable F)
    (hh : 0 < h) (ha : h ≤ x) (hx : x ∈ Icc a b)
    (hb : |defect m F n Q h b| ≤ e*h*time b) :
    |defect m F n Q h x| ≤ e*h*time x := by
  have he := local_error hm hf hh ha hx.2 hs.last hs.coeff hs.slope hs.deriv
    (fun s hv => hs.error s ⟨hx.1.trans hv.1,hv.2⟩)
  have hi := mode_interval hm hf hh ha hx.2 hs.last (n+1)
  have hr := mode_interval hm hf hh (ha.trans hx.2) hs.last le_rfl (n+1)
  have hu := (abs_add_le _ _).trans (add_le_add he hb)
  rw [defect,hs.values b ⟨hs.order,le_rfl⟩] at hu
  rw [defect,hs.values x hx,← intervalIntegral.integral_add_adjacent_intervals hi hr]
  unfold weighted at hu
  convert hu using 1
  · congr 1
    ring
  · ring

theorem Chain.bound (hc : Chain m F n e Q a) (hm : 1 ≤ m) (hf : Measurable F)
    (hh : 0 < h) (ha : h ≤ x) (hx : x ∈ Icc a Real.pi) :
    |defect m F n Q h x| ≤ e*h*time x := by
  induction hc generalizing x with
  | top ht =>
    have hx' := le_antisymm hx.2 hx.1
    rw [hx',defect,ht,intervalIntegral.integral_same,time_pi,mul_zero,sub_zero,
      abs_zero,mul_zero]
  | @step a b P D hs _ ih =>
    rcases le_total b x with hb|hb
    · exact ih ha ⟨hb,hx.2⟩
    · exact hs.add hm hf hh ha ⟨hx.1,hb⟩ (ih (ha.trans hb) ⟨le_rfl,hs.last⟩)

theorem Chain.approx (hc : Chain m F n e Q floorAngle) (hm : 1 ≤ m) (hf : Measurable F)
    (he : 0 ≤ e) (hh : h ∈ Icc floorAngle Real.pi) :
    |moment m F h (n+1) - h*Q h| ≤ e*h*128 := by
  have hp := floor_pos.trans_le hh.1
  have hq := hc.bound hm hf hp le_rfl hh
  rw [defect,← moment_interval hp hh.2,div_self hp.ne',one_pow,mul_one] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left (time_bound hh.1) (by positivity))

end
end VortexM2.Sap
