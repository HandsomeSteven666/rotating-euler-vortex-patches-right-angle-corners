import VortexM2.LensShort

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable {α : ℤ}

def nodeValue (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  if h : L ∈ Icc (1:ℝ) 128 then
    let d := Limit.angle L
    let q := grid (Limit.angle_phase h.1) (height_floor h.2)
    (q.eval (shortDensity m F d) + sampledLong m 24 F d + gain m d (F d)*target m α) /
      (4*Real.pi*L)
  else 0

theorem approximation_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (α : ℤ) (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) :
    |adjusted m 24 F α d - ((grid hd ha).eval (shortDensity m F d) + sampledLong m 24 F d +
      gain m d (F d)*target m α)| ≤ 2101/10^21 := by
  have hr := Grids.rule_error _ hm.1 hg hd (grid_cover ht hg hm hd ha)
  have hl := sampled_long_error ht hg hm hd ha (by decide : 24 ≤ 29)
  rw [separated hm.1 hg hd,add_sub_add_right_eq_sub,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (removed hm hg hd) hr)) hl).trans
      (by norm_num [farCost,trimCost,ruleCost]))

theorem node_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (α : ℤ) (hl : L ∈ Icc (1:ℝ) 128) :
    |normalized m F α L - nodeValue m F α L| ≤ noise := by
  have hv : 0 < L := zero_lt_one.trans_le hl.1
  have hd := Limit.angle_phase hl.1
  have he := integral8 hm.1 hg hd (Atlas.graph_bound ht hg hd) 24
  have hh : Real.log (Real.pi/Limit.angle L) = L-1 := by
    rw [Limit.angle,Real.log_div Real.pi_pos.ne' (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hh,← mul_assoc,← correct_diff hm.1 hg hd 24 α] at he
  rw [normalized,nodeValue,dif_pos hl]
  dsimp only
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*L),div_le_iff₀ (by positivity)]
  exact (abs_sub_le _ _ _).trans ((add_le_add he
    (approximation_error ht hg hm α hd (height_floor hl.2))).trans (noise_bound hm.2 hl.1))

end
end VortexM2.Lens
