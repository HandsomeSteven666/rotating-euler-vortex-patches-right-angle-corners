import VortexM2.PrismValue
import VortexM2.RidgeNodes

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box tick node bottom box pp Frame Enclosed Weigh)
local notation "R" => (prec:ℝ)
variable {S : Box} {i j : ℕ}

def addend (S : Box) := 29*(prec^2-S.a^2) + 8*prec*S.b
def den (S : Box) := prec*25*bottom S
def num (S : Box) := S.hi*(29*bottom S+addend S)
abbrev scale : ℕ := 1000000

def rate (S : Box) := 1+scale*num S/den S
def item (m i : ℕ) := ((i+1)^3-i^3)*(i+1)^3*rate (box m i)
def bill (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bill m n + item m (n+18)

def cost (m : ℕ) := if m = 2 then 210 else 575
def Pass (m : ℕ) := 3142^2*bill m 110*100 ≤ cost m*(1000*128^3)^2*scale
instance (m : ℕ) : Decidable (Pass m) := by unfold Pass;infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem pass2 : Pass 2 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem pass3 : Pass 3 := by decide +kernel

theorem up : (0:ℝ) < scale := by norm_num [scale]

theorem rate_le (h : 0 < bottom S) :
    (num S:ℝ)/den S ≤ (rate S:ℝ)/scale := by
  have he : 0 < den S := by unfold den prec;positivity
  rw [le_div_iff₀ up,mul_comm,← mul_div_assoc,← Nat.cast_mul]
  exact Prism.ceil_div _ he

theorem exact_bill (h : Pass m) :
    tick^2*((bill m 110:ℝ)/scale) ≤ (cost m:ℝ)/100 := by
  have hh : (3142:ℝ)^2*bill m 110*100 ≤ cost m*((1000:ℝ)*128^3)^2*scale :=
    by unfold Pass at h;exact_mod_cast h
  have hu : tick ≤ 3142/(1000*128^3) := by
    unfold tick
    linarith only [Real.pi_lt_d4]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Ridge.tick_pos.le hu 2)
    (by positivity : 0 ≤ (bill m 110:ℝ)/scale)).trans ?_
  rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hh]

end
end VortexM2.Shelf
