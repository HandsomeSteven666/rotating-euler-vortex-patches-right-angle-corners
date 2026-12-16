import VortexM2.RelayScale
import VortexM2.RelayCells

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

def tick : ℝ := 1/2^292
def decode (v : ℤ) : ℝ := v*tick
def code (x : ℝ) : ℤ := ⌊x/tick⌋

theorem tick_pos : 0 < tick := by unfold tick; positivity

theorem code_ok (x : ℝ) : |x-decode (code x)| ≤ tick := by
  have hlo := (le_div_iff₀ tick_pos).mp (Int.floor_le (x/tick))
  have hhi := (div_lt_iff₀ tick_pos).mp (Int.lt_floor_add_one (x/tick))
  rw [add_mul,one_mul] at hhi
  unfold decode code
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact (sub_lt_iff_lt_add'.mpr hhi).le

def Accurate (m : ℕ) (F : ℝ → ℝ) (j : ℕ) (h x : ℝ) (n : ℕ) : Prop :=
  |moment m F h j - x| ≤ (Real.pi-h)*modeUnit + n*tick

theorem Accurate.start (m j : ℕ) (F : ℝ → ℝ) : Accurate m F j Real.pi (decode 0) 0 := by
  simp [Accurate,moment_end m F le_rfl,decode]

theorem Accurate.round (hx : Accurate m F j h x n) (hy : |x-y| ≤ tick) :
    Accurate m F j h y (n+1) := by
  unfold Accurate at *
  refine (abs_sub_le _ x _).trans ((add_le_add hx hy).trans_eq ?_)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]

set_option exponentiation.threshold 512 in
theorem accurate_limit (hx : Accurate m F j h x n) (hh : 0 ≤ h) (hn : n ≤ 31284) :
    |moment m F h j - x| ≤ 4*modeUnit := by
  have hu : modeUnit = 131072*tick := by norm_num [modeUnit,tick]
  have hi : (n:ℝ) ≤ 31284 := by exact_mod_cast hn
  apply le_trans hx
  rw [hu,← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hi,hh,Real.pi_lt_d2]) tick_pos.le

variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
  (hm : m ∈ Icc 2 3) (hj : j ≤ 30)
include ht hg hm hj

theorem Accurate.next (hx : Accurate m F j b x n) (hh : 0 < h)
    (hl : h ≤ b) (hb : b ≤ Real.pi) (hc : Room h b) :
    Accurate m F j h (advance m F j h b x) n := by
  have he := panel_error ht hg hm hj hh hl hb hc
  unfold Accurate at *
  rw [split (le_trans (by decide : 1 ≤ 2) hm.1) hg.meas hh hl hb j,advance,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add he ((contract hh hl j _ _).trans hx)).trans_eq ?_)
  ring

end
end VortexM2.Relay
