import VortexM2.BoundaryLogAdaptiveRate

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def ramp (d : ℝ) (n i : ℕ) : ℝ := pad d*2^(i/n)*(1+((i%n:ℕ):ℝ)/n)

theorem ramp_zero (d : ℝ) (n : ℕ) : ramp d n 0 = pad d := by simp [ramp]

theorem ramp_node (hn : 0 < n) (d : ℝ) (j : ℕ) : ramp d n (j*n) = pad d*2^j := by
  simp [ramp,Nat.mul_div_cancel _ hn]

theorem ramp_step (hn : 0 < n) (d : ℝ) (i : ℕ) :
    ramp d n (i+1) - ramp d n i = pad d*2^(i/n)/n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 := Nat.mod_add_div i n
  have h1 := Nat.mod_add_div (i+1) n
  unfold ramp
  by_cases h : (i+1)%n = 0
  · have hd := Nat.succ_div_of_mod_eq_zero h
    rw [hd,Nat.mul_add,mul_one] at h1
    have hu : ((i%n:ℕ):ℝ)+1 = n := by exact_mod_cast (show i%n+1=n by omega)
    rw [h,hd,pow_succ]
    push_cast
    field_simp
    rw [← hu]
    ring
  have hd := Nat.succ_div_of_mod_ne_zero h
  rw [hd] at h1
  have hu : (i+1)%n = i%n+1 := by omega
  rw [hd,hu]
  push_cast
  ring

theorem ramp_mono (hd : 0 < d) (hn : 0 < n) : Monotone (ramp d n) := by
  apply monotone_nat_of_le_succ
  intro i
  apply sub_nonneg.mp
  rw [ramp_step hn]
  have hp := pad_pos hd
  positivity

theorem ramp_rate (hd : 0 < d) (hn : 0 < n) (i : ℕ) :
    (n:ℝ)*(ramp d n (i+1)-ramp d n i) ≤ ramp d n i := by
  have hp := pad_pos hd
  have hs : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [ramp_step hn,mul_div_cancel₀ _ hs.ne',ramp]
  exact le_mul_of_one_le_right (by positivity) (by simpa using
    (show 0 ≤ ((i%n:ℕ):ℝ)/n by positivity))

end
end VortexM2.BoundaryLog
