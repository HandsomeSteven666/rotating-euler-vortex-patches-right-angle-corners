import VortexM2.StemBase

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def start (i : ℕ) := if i = 0 then piCode else finish (coeff (i-1))
def delta (w i : ℕ) := Block.plus field (rate w i) ((code w).scale 16)

def angleCheck (i : ℕ) :=
  decide ((first (coeff i)-start i).natAbs ≤ 8) &&
  Block.test field 129 4096 (delta (coeff i) i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 2048 in
theorem angle_valid : (List.range 10).all angleCheck = true := by decide +kernel

def frequency (i : ℕ) := evaluated (coeff i) i

theorem angle_at (hi : i < 10) : angleCheck i = true :=
  List.all_eq_true.mp angle_valid _ (List.mem_range.mpr hi)

theorem distance {a b : ℤ} (he : (a-b).natAbs ≤ 8) :
    |(a:ℝ)/2^120-(b:ℝ)/2^120| ≤ 1/2^117 := by
  have hh : |(a:ℝ)-b| ≤ 8 := by
    exact_mod_cast (show |a-b| ≤ 8 by rw [← Int.natCast_natAbs];exact_mod_cast he)
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^120)]
  linarith only [hh]

theorem freq_join (hi : i < 10) :
    |frequency i (knot i)-(start i:ℝ)/2^120| ≤ 1/2^117 := by
  have ht := angle_at hi
  rw [angleCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw [frequency,left]
  exact distance ht.1

theorem angle_residual (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |slope (coeff i) i t + frequency i t| ≤ 1/2^105 := by
  have hc := angle_at hi
  rw [angleCheck,Bool.and_eq_true] at hc
  have he := (rate_ok (coeff i) hi).plus ((code_ok (coeff i)).scale 16)
  have hh := he.bound hc.2 (Frond.position_mem ht)
  rw [Frond.time_eq] at hh
  push_cast at hh
  rw [frequency,evaluated,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

end
end VortexM2.Stem
