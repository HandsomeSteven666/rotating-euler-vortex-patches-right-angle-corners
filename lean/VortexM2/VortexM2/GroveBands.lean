import VortexM2.GroveShort

open Set MeasureTheory Filter
namespace VortexM2.Grove
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog PanelTrace
open Graded (actual windows table place)
variable {α : ℤ} {ε : ℝ}

def raw (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (i : ℕ) (x : ℝ) :=
  let d := Limit.angle (place i x)
  table m i x + longValue m F d + gain m d (F d)*target m α

theorem compare (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (hs : Close m F) (hc : Test m F)
    (hi : i < 10) (hx : x ∈ Icc (-1:ℝ) 1) :
    |Primitive.total m F (Limit.angle (place i x))-raw m F α i x| ≤
      22/10^13 * place i x := by
  let L := place i x
  let d := Limit.angle L
  have hl : L ∈ Icc (1:ℝ) 128 := locate_mem windows hi hx
  have hd : d ∈ Ioc 0 Real.pi := Limit.angle_phase hl.1
  have h1 := correct_cap hm.1 hg hd ha
  have h2 := integral8 hm.1 hg hd (Atlas.graph_bound ht hg hd) 24
  have hh : Real.log (Real.pi/d) = L-1 := by
    rw [show d = Real.pi*Real.exp (1-L) from rfl,
      Real.log_div Real.pi_pos.ne' (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hh,← mul_assoc,← correct_diff hm.1 hg hd 24 α] at h2
  have h3 := long_error ht hg hm hc.tested hd (Sap.angle_lower hl.2)
  have hv : |adjusted m 24 F α d-raw m F α i x| ≤ 1/10^12+8/10^13 := by
    change |adjusted m 24 F α d-(table m i x+longValue m F d+gain m d (F d)*target m α)| ≤ _
    rw [BoundaryLog.separated hm.1 hg hd,add_sub_add_right_eq_sub,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hs i hi x hx) h3)
  have hu := noise_bound hm.2 hl.1
  have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (zero_le_one.trans hl.1)
  change |Primitive.total m F d-raw m F α i x| ≤ 22/10^13*L
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 ((abs_sub_le _ _ _).trans
    (add_le_add h2 hv))).trans ?_)
  unfold noise at hu
  unfold slack
  linarith only [hu,hp,hl.1]

def Direct (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (c : ℝ) : Prop :=
  ∀ i < 10, ∀ x ∈ Icc (-1:ℝ) 1, |raw m F α i x| ≤ c*place i x

theorem bands (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (hs : Close m F) (hc : Test m F) (hf : Direct m F α c)
    (hp : 0 ≤ ε) (he : 22/10^13+c ≤ 12*ε) : Primitive.Bands m F ε := by
  intro j y hy
  have hl := panel_range j hy
  obtain ⟨i,hi,x,hx,heq⟩ := Graded.coverage hl
  have hu := compare ht hg hm ha hs hc hi hx
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hu
  have hv := hf i hi x hx
  have ht' := zero_le_one.trans hl.1
  dsimp only
  rw [← heq] at ht' ⊢
  linarith only [hh,hv,mul_le_mul_of_nonneg_right he ht',
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_gt_three.le hp) ht']

end
end VortexM2.Grove
