import VortexM2.RelayCache
import VortexM2.LensShort

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

open PanelTrace
open VortexM2.Lens
variable {C : Cache}

def longValue (C : Cache) (m n : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  if 96*d < Real.pi then
    (m:ℝ)/d^2 * combine (width m (96*d)) (mfoldPolarPoint m d (F d)) (cachedMoment C m F (96*d)) n
  else 0

theorem long_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checked m F C) (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) (hn : n ≤ 24) :
    |long m n F d - longValue C m n F d| ≤ farCost := by
  have hi : 1/2^200 ≤ d := by linarith only [ha]
  rw [longValue]
  split
  · rename_i hh
    have hv : 1/2^200 ≤ 96*d := by linarith only [hi]
    have hy := hg.cap d hd
    exact change_long hm.1 hi hh.le ⟨hy.1,hy.2.2⟩ (show n ≤ 29 by omega)
      (fun _ hj => moment_error ht hg hm hc hv hh.le (by omega))
  rename_i hh
  rw [long_end _ _ _ (le_of_not_gt hh),sub_self,abs_zero]
  unfold farCost
  positivity

def nodeValue (C : Cache) (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  if h : L ∈ Icc (1:ℝ) 128 then
    let d := Limit.angle L
    let q := grid (Limit.angle_phase h.1) (height_floor h.2)
    (q.eval (shortDensity m F d) + longValue C m 24 F d + gain m d (F d)*target m α) /
      (4*Real.pi*L)
  else 0

theorem approximation_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checked m F C) (α : ℤ) (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) :
    |adjusted m 24 F α d - ((grid hd ha).eval (shortDensity m F d) + longValue C m 24 F d +
      gain m d (F d)*target m α)| ≤ 2101/10^21 := by
  have hr := Grids.rule_error _ hm.1 hg hd (grid_cover ht hg hm hd ha)
  have hl := long_error ht hg hm hc hd ha (le_rfl : 24 ≤ 24)
  rw [separated hm.1 hg hd,add_sub_add_right_eq_sub,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (removed hm hg hd) hr)) hl).trans
      (by norm_num [farCost,trimCost,ruleCost]))

theorem node_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checked m F C) (α : ℤ) (hl : L ∈ Icc (1:ℝ) 128) :
    |normalized m F α L - nodeValue C m F α L| ≤ noise := by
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
    (approximation_error ht hg hm hc α hd (height_floor hl.2))).trans (noise_bound hm.2 hl.1))

end
end VortexM2.Relay
