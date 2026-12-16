import VortexM2.ExchangeChart
import VortexM2.FoldSizes

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Dozen (coord)

theorem coord_range (hs : s ∈ Ioc 0 Real.pi) : coord s ∈ Icc (0:ℝ) 1 := by
  have hp := hs.1
  unfold coord
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem coord_gap (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    s*|coord s-coord t| ≤ |t-s| := by
  have hp := hs.1
  have hq := ht.1
  have he : coord s-coord t = (s-t)/((s+1/4)*(4*t+1)) := by
    unfold coord
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (s+1/4)*(4*t+1)),← mul_div_assoc,
    div_le_iff₀ (by positivity),abs_sub_comm t s,mul_comm s]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_pos hp hq,hq]) (abs_nonneg _)

def short (x : ℝ) := (-119*x^2+224*x-104)/11

theorem solo_coord (hs : s ∈ Ioc 0 Real.pi) : Solo.ratio s = short (coord s) := by
  have hp := hs.1
  unfold short coord Solo.ratio
  field_simp
  ring

theorem solo_motion (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |s*(Solo.ratio s-Solo.ratio t)| ≤ 21*|t-s| := by
  have hn : |(224-119*(coord s+coord t))/11| ≤ 21 := by
    have hh := coord_range hs
    have hu := coord_range ht
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,hu.1,hu.2]
  rw [solo_coord hs,solo_coord ht,show s*(short (coord s)-short (coord t)) =
    (224-119*(coord s+coord t))/11*(s*(coord s-coord t)) by unfold short;ring,
    abs_mul,abs_mul,abs_of_pos hs.1]
  exact mul_le_mul hn (coord_gap hs ht) (mul_nonneg hs.1.le (abs_nonneg _)) (by norm_num)

end
end VortexM2.Exchange
