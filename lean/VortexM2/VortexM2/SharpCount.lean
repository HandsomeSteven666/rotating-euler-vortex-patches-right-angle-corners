import VortexM2.SharpSigns

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

open Contact

theorem divisor_range (m : ℕ) : 1000 ≤ divisor m ∧ divisor m ≤ 10000 := by
  unfold divisor
  split_ifs <;> decide

theorem after {j : ℕ} (hd : 1/(divisor m:ℝ) < d) (he : d ≤ last (mesh m) j) :
    (mesh m).scale < divisor m * right j := by
  have hs : (0:ℝ) < (mesh m).scale := by exact_mod_cast (verified m).1
  have hp : (0:ℝ) < divisor m := by exact_mod_cast (show 0 < divisor m by
    linarith [(divisor_range m).1])
  have h := (div_lt_div_iff₀ hp hs).mp (hd.trans_le (he.trans (min_le_right _ _)))
  rw [one_mul,mul_comm] at h
  exact_mod_cast h

theorem extends_old (m : ℕ) : 1/10000 ≤ 1/(divisor m:ℝ) := by
  have hp : (0:ℝ) < divisor m := by exact_mod_cast (show 0 < divisor m by
    linarith [(divisor_range m).1])
  exact one_div_le_one_div_of_le hp (by exact_mod_cast (divisor_range m).2)

def chunk (s u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, q =>
    (if s < u*right (q % radix s) then 1 else 0) +
      chunk s u n (q / radix s)

def count (m : ℕ) : ℕ :=
  let v := mesh m
  (v.chunks.map fun p => chunk v.scale (divisor m) p.count p.data).sum

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem rows5 : count 5 = 488 := by decide +kernel
theorem rows6 : count 6 = 2365 := by decide +kernel
theorem rows7 : count 7 = 1770 := by decide +kernel
theorem rows8 : count 8 = 1201 := by decide +kernel

theorem outstanding : count 5 + count 6 + count 7 + count 8 = 5824 := by
  rw [rows5,rows6,rows7,rows8]

theorem removed :
    count 5 + count 6 + count 7 + count 8 + 29 =
    ContactArc.countPending (mesh 5) + ContactArc.countPending (mesh 6) + ContactArc.countPending (mesh 7) + ContactArc.countPending (mesh 8) := by
  rw [outstanding,ContactArc.outstanding]

#print axioms outstanding
#print axioms removed

end
end VortexM2.Sharp
