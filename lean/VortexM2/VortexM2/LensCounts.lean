import VortexM2.LensGrid
import VortexM2.PanelTraceLayout
import VortexM2.LensExtension

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

/-- Upper bound on the base-two loss from exp(1-L) at the right endpoint. -/
def loss (i : ℕ) : ℕ :=
  if i < 566 then (15000*(i+1)+784475)/784476
  else (1000*(11430+239*(i-565))+1056131)/1056132

theorem loss_le (hi : i < schedule.count) : loss i ≤ 184 := by
  change i < 1328 at hi
  unfold loss
  split <;> omega

theorem loss_fit (i : ℕ) :
    schedule.edge i + schedule.width i - 1 ≤ loss i * (693/1000:ℝ) := by
  rw [schedule.last]
  change edge (i+1)-1 ≤ _
  rcases lt_or_ge i 566 with h|h
  · have hv : (15000:ℝ)*((i:ℝ)+1) ≤ 784476*loss i := by
      exact_mod_cast (show 15000*(i+1) ≤ 784476*loss i by rw [loss,if_pos h];omega)
    rw [edge,if_pos (by omega)]
    push_cast
    linarith only [hv]
  have hv : (1000:ℝ)*(11430+239*↑(i-565)) ≤ 1056132*loss i := by
    exact_mod_cast (show 1000*(11430+239*(i-565)) ≤ 1056132*loss i by
      rw [loss,if_neg (by omega)];omega)
  rw [Nat.cast_sub (by omega)] at hv
  rw [later (by omega)]
  push_cast at hv ⊢
  linarith only [hv]

def bits (m : ℕ) : ℕ := if m = 2 then 51 else 40
def count (m i : ℕ) := 34+2*loss i+bits m

theorem count_range (m : ℕ) (hi : i < schedule.count) :
    count m i ∈ Ioc 0 512 := by
  have hh := loss_le hi
  unfold count bits
  split <;> constructor <;> omega

theorem fit_error (m i : ℕ) :
    8*bound (loss i)/2^count m i = 1/2^bits m := by
  unfold bound count
  rw [show (8:ℝ)=2^3 by norm_num,← pow_add,
    show 34+2*loss i+bits m = 3+(31+2*loss i)+bits m by omega,
    pow_add (2:ℝ) (3+(31+2*loss i))]
  field_simp

def size (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => size m n + count m n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem nodes : size 2 schedule.count = 268416 ∧ size 3 schedule.count = 253808 ∧
    2*(size 2 schedule.count+size 3 schedule.count) < 2*layoutNodes layout.count := by
  decide +kernel

end
end VortexM2.Lens
