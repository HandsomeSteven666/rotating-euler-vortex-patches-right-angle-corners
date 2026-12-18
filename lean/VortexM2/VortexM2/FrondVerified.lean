import VortexM2.FrondSlope
import VortexM2.FrondData2
import VortexM2.FrondData3

open Filter
namespace VortexM2.Frond
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (prod mass mass_pos)
open Disk (value)
open Mask (pack radix)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {p₀ : List ℕ}

theorem factor_eq (hn : n < 10) :
    (factor n:ℝ)*costScale n = (2^87:ℝ)^(n+2) := by
  rw [factor,costScale]
  push_cast
  rw [← pow_add,Nat.sub_add_cancel (by omega),pow_mul]

theorem encoded (hi : i < 10) (hn : n < 10) (hp : (Sap.coeffs m n i).length ≤ 65)
    (p : List ℕ) :
    Exact field (diff p m n i)
      (fun x => (2^87:ℝ)^(n+2)*(trace p m n x-Grove.lhs m n i (time i x))) := by
  apply ((trace_ok p m n).plus ((left_ok hi hn hp).scale (-factor n))).congr
  intro x
  rw [Int.cast_neg,neg_mul,← mul_assoc (factor n:ℝ),factor_eq hn]
  ring

theorem budget (hn : n < 10) :
    (slots n:ℝ)*margin n ≤ (2^87:ℝ)^(n+2)*(8^n/2^64) := by
  have hs : (slots n:ℝ) ≤ 2^11 := by exact_mod_cast (show slots n ≤ 2^11 by unfold slots;omega)
  have he : (margin n:ℝ)*2^75 = (2^87:ℝ)^(n+2)*8^n := by
    rw [margin]
    push_cast
    rw [← pow_add,Nat.sub_add_cancel (by omega),pow_add,pow_mul,pow_mul]
    norm_num
  rw [← mul_div_assoc,← he]
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by ring)

theorem residual (hc : check p₀ m n i = true) (hi : i < 10) (hn : n < 10)
    (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |trace p₀ m n x-Grove.lhs m n i (time i x)| ≤ 8^n/2^64 := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ht := ((encoded hi hn hc.1 p₀).bound hc.2 hx).trans (budget hn)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < (2^87:ℝ)^(n+2) by positivity)] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

def data (m : ℕ) := if m = 2 then data2 else data3

theorem verified (hm : m ∈ Set.Icc 2 3) (hi : i < 10) (hn : n < 10)
    (ht : t ∈ Set.Icc (Sap.knot i) (Sap.knot (i+1))) :
    |trace (data m i) m n (position i t)-Grove.lhs m n i t| ≤ 8^n/2^64 := by
  have he : panel (data m i) m i = true := by
    obtain ⟨h1,h2⟩ := hm
    interval_cases m
    · exact panels2 hi
    · exact panels3 hi
  rw [panel,List.all_eq_true] at he
  have hh := residual (he n (List.mem_range.mpr hn)) hi hn (position_mem ht)
  rwa [time_eq] at hh

end
end VortexM2.Frond
